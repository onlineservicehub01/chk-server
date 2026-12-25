#!/usr/bin/env python3
"""CHK Server FAST - CHK app + /api/info + /api/download (yt-dlp).

Speed design (free hosting):
- yt-dlp imported once as a library (no python startup per request).
- One extraction per link, cached 30 min, shared by info + download
  (old version extracted twice before downloading even started).
- Single-file (progressive) formats are STREAMED straight through:
  bytes flow to the phone while the server fetches them, instead of
  the old download-everything-then-send (which doubled the wait).
- Split video+audio (720p/1080p) downloads 16 fragments in parallel.
- App HTML is gzipped + cached in memory; HTTP/1.1 keep-alive.
"""
import collections, gzip, hashlib, hmac, ipaddress, json, os, re, socket, subprocess, tempfile, threading, time, uuid
import urllib.request, urllib.error
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "8080"))
ADMIN_EMAIL = os.environ.get("ADMIN_EMAIL", "")  # set in Render env, never in code/repo
GOOGLE_CLIENT_ID = os.environ.get("GOOGLE_CLIENT_ID", "")  # OAuth web client ID (not a secret)
# --- Server login records (privacy-safe) ---
# Only login events are recorded: time, event, role, device type and, for a
# Google login inside CHK, the account name/email the user signed in with
# (the app shows a notice before Google login). Passwords, Google tokens,
# Doc contents, download links and history are NEVER recorded or stored.
# Records are readable only by the admin: either a Google token whose
# verified email matches ADMIN_EMAIL, or the admin gate password verified
# here on the server (only its salted hash is kept, same hash as the app
# gate; override via env to rotate). Storage is a small JSON file; on
# free hosting the filesystem is ephemeral, so records reset on
# redeploy/restart -- a permanent record needs an external database.
RECORDS_FILE = os.environ.get("RECORDS_FILE") or os.path.join(
    tempfile.gettempdir(), "chk-records.json")
CHK_ADMIN_SALT = os.environ.get("CHK_ADMIN_SALT", "CHK-FullAdmin-v1")
CHK_ADMIN_HASH = os.environ.get(
    "CHK_ADMIN_HASH",
    "f3d6e3843417eb55658158fa311bd2333d2e1ced8cb1c4142ab897fb9fe8e407")
RECORDS_MAX = 1000
RECORDS_KEEP_DAYS = 90
_records_lock = threading.Lock()

# --- Gmail subscriptions (NO code) ---
# Customer buys e.g. Premium 1 month for Rs 500 and gives only their
# Gmail. There is no activation code: the customer logs in with that
# same Gmail inside CHK (Google login), the server verifies the
# Google token with Google (token never stored) and the plan stays
# active until expiry. Admin adds / extends / removes Gmail
# subscriptions from the Admin Panel; those rows live in a small
# JSON file (ephemeral on free hosting, like login records).
# The first sold subscription (Premium, 1 month, Rs 500, ordered
# 2026-12-25) is built in with ONLY a salted hash of the customer
# Gmail, so the plain Gmail never sits in the public repo; it
# survives redeploys and expires automatically after 30 days.
SUBSCRIPTIONS_FILE = os.environ.get("SUBSCRIPTIONS_FILE") or os.path.join(
    tempfile.gettempdir(), "chk-subscriptions.json")
_subscriptions_lock = threading.Lock()
BUILTIN_SUBSCRIPTIONS = [{
    "email_hash": "d444b3101a31bca1b845dabbb810a29110a74046dfc102f26384a04964663507",
    "plan": "Premium", "price_rs": 500,
    "start_ts": 1798233180,      # 2026-12-25 (order day)
    "expires_ts": 1800825180,    # start + 30 days = 1 month
}]

try:
    import yt_dlp
except Exception:  # pragma: no cover
    yt_dlp = None

_cache = {}            # url -> (ts, full yt-dlp dict)
_cache_lock = threading.Lock()
_inflight = {}         # url -> threading.Event (singleflight)
_app_cache = {}        # path -> (mtime, raw, gzipped)

# --- Security hardening (2026-12-25) ---
MAX_URL_LEN = 2048
MAX_PATH_LEN = 4096
# Per-IP sliding-window rate limits: (max requests, window seconds)
RATE_LIMITS = {"api": (120, 60), "download": (30, 60),
               "record": (20, 60), "admin": (10, 60),
               "subscription": (20, 60)}
_rate = collections.defaultdict(list)
_rate_lock = threading.Lock()
_download_sem = threading.BoundedSemaphore(4)   # max concurrent heavy downloads
_BLOCKED_HOSTS = {"localhost", "metadata.google.internal", "instance-data"}

def _ip_is_public(ip_str):
    try:
        ip = ipaddress.ip_address(ip_str)
    except ValueError:
        return False
    return not (ip.is_private or ip.is_loopback or ip.is_link_local
                or ip.is_multicast or ip.is_reserved or ip.is_unspecified)

def host_resolves_public(host):
    """SSRF guard: every DNS answer for host must be a public IP."""
    try:
        infos = socket.getaddrinfo(host, None, proto=socket.IPPROTO_TCP)
    except Exception:
        return False
    ips = {i[4][0] for i in infos}
    return bool(ips) and all(_ip_is_public(i) for i in ips)

def rate_ok(key, bucket):
    limit, window = RATE_LIMITS[bucket]
    now = time.time()
    with _rate_lock:
        hits = [t for t in _rate[key] if now - t < window]
        if len(hits) >= limit:
            _rate[key] = hits
            return False
        hits.append(now)
        _rate[key] = hits
        if len(_rate) > 5000:      # bound memory
            _rate.clear()
        return True

class _SafeRedirect(urllib.request.HTTPRedirectHandler):
    """Block redirects to private/local addresses (SSRF via redirect)."""
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not valid_url(newurl):
            raise urllib.error.HTTPError(newurl, 403, "Blocked redirect", headers, fp)
        return super().redirect_request(req, fp, code, msg, headers, newurl)

_SAFE_OPENER = urllib.request.build_opener(_SafeRedirect)
def safe_urlopen(req, timeout=30):
    url = req.full_url if hasattr(req, "full_url") else req
    if not valid_url(url):
        raise ValueError("Blocked URL")
    return _SAFE_OPENER.open(req, timeout=timeout)


def valid_url(u):
    """Only public http(s) URLs on standard ports, no embedded
    credentials, no private/loopback/link-local/metadata targets.
    Hostnames are DNS-checked so a public name cannot point inside."""
    try:
        if not u or len(u) > MAX_URL_LEN:
            return False
        p = urlparse(u)
        if p.scheme not in ("http", "https") or not p.hostname:
            return False
        if p.username or p.password:
            return False
        if p.port not in (None, 80, 443):
            return False
        host = p.hostname.lower().rstrip(".")
        if host in _BLOCKED_HOSTS or host.endswith((".local", ".internal", ".lan", ".home")):
            return False
        try:
            ipaddress.ip_address(host)
            return _ip_is_public(host)
        except ValueError:
            pass
        return host_resolves_public(host)
    except Exception:
        return False


def _extract(url, client=None):
    opts = {
        "quiet": True, "no_warnings": True, "noplaylist": True,
        "skip_download": True, "socket_timeout": 20, "retries": 3,
        "extractor_retries": 2,
    }
    if client:
        opts["extractor_args"] = {"youtube": {"player_client": [client]}}
    with yt_dlp.YoutubeDL(opts) as ydl:
        return ydl.extract_info(url, download=False)


def get_full(url):
    """Cached single extraction; concurrent requests share one run."""
    now = time.time()
    with _cache_lock:
        c = _cache.get(url)
        if c and now - c[0] < 1800:
            return c[1]
        ev = _inflight.get(url)
        if ev is None:
            ev = threading.Event()
            _inflight[url] = ev
            owner = True
        else:
            owner = False
    if not owner:
        ev.wait(120)
        with _cache_lock:
            c = _cache.get(url)
            if c:
                return c[1]
        return get_full(url)
    try:
        last = None
        for client in (None, "visionos", "android_vr"):
            try:
                d = _extract(url, client)
                break
            except Exception as e:  # retry next client only on failure
                last = e
        else:
            raise RuntimeError("Could not read this link")
        with _cache_lock:
            if len(_cache) > 200:
                _cache.clear()
            _cache[url] = (time.time(), d)
        return d
    finally:
        with _cache_lock:
            _inflight.pop(url, None)
        ev.set()


def public_info(d):
    return {
        "title": d.get("title") or "CHK Video",
        "description": d.get("description") or "",
        "author": d.get("uploader") or d.get("channel") or "",
        "thumbnail": d.get("thumbnail") or "",
        "duration": d.get("duration"),
        "extractor": d.get("extractor_key") or "",
    }


def pick_progressive(d, q, kind):
    """Best single-file format we can stream immediately, or None.

    Video: must contain audio+video, https, mp4 preferred.
    Quality rule: honour the chosen height when a single file reaches
    it; for 144p/360p the usual progressive file qualifies. For
    Original/Best, stream single-file only if it is (near) the best
    height available, otherwise fall through to parallel merge.
    """
    fmts = [f for f in (d.get("formats") or []) if f.get("url")
            and str(f.get("protocol", "")).startswith("http")]
    if not fmts and d.get("url"):
        fmts = [d]
    if kind == "audio":
        aud = [f for f in fmts if f.get("acodec") not in (None, "none")
               and f.get("vcodec") in (None, "none")]
        if aud:
            return max(aud, key=lambda f: f.get("abr") or f.get("tbr") or 0)
        return None
    both = [f for f in fmts if f.get("acodec") not in (None, "none")
            and f.get("vcodec") not in (None, "none")]
    if not both:
        return None
    def score(f):
        return ((f.get("height") or 0), 1 if f.get("ext") == "mp4" else 0,
                f.get("tbr") or 0)
    best = max(both, key=score)
    if q and q.isdigit():
        h = int(q)
        under = [f for f in both if (f.get("height") or 0) <= h]
        if under:
            cand = max(under, key=score)
            # Stream it if it reaches the asked quality (or 360p tier).
            if (cand.get("height") or 0) >= min(h, 360):
                return cand
        return None
    # Original/Best: stream if single file is close to best height.
    all_h = max([(f.get("height") or 0) for f in fmts] + [0])
    if (best.get("height") or 0) >= all_h - 10:
        return best
    return None


def fmt_selector(q, kind):
    if kind == "audio":
        return "bestaudio[ext=m4a]/bestaudio/best"
    if q and q.isdigit():
        h = int(q)
        return (f"bv*[height<={h}][ext=mp4][vcodec^=avc1]+ba[ext=m4a]/"
                f"bv*[height<={h}][ext=mp4]+ba[ext=m4a]/"
                f"bv*[height<={h}]+ba/b[height<={h}]/bv*+ba/b")
    return "bv*[ext=mp4][vcodec^=avc1]+ba[ext=m4a]/bv*[ext=mp4]+ba[ext=m4a]/bv*+ba/b"


def ffmpeg_location():
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return None




def google_doc_links(url):
    """Load links from a public ("Anyone with the link") Google Doc.
    Private Docs are read in the browser after Google login inside CHK;
    the server never sees the user's Google password or token."""
    m = re.search(r"docs\.google\.com/document/d/([A-Za-z0-9_-]+)", url or "")
    if not m:
        return None, "Ye Google Doc ka link nahi hai."
    doc_id = m.group(1)
    export = f"https://docs.google.com/document/d/{doc_id}/export?format=txt"
    if not valid_url(export):
        return None, "Doc load nahi hua."
    req = urllib.request.Request(export, headers={"User-Agent": "Mozilla/5.0"})
    try:
        with safe_urlopen(req, timeout=25) as r:
            ctype = (r.headers.get("Content-Type") or "").lower()
            raw = r.read(5 * 1024 * 1024 + 1)
    except urllib.error.HTTPError as e:
        if e.code in (401, 403, 404):
            return None, ("Ye Doc private hai. CHK ke andar Google login karke "
                          "Doc select karein, ya Doc ko Anyone with the link karein.")
        return None, "Doc load nahi hua, dobara try karein."
    except Exception:
        return None, "Doc load nahi hua, dobara try karein."
    if len(raw) > 5 * 1024 * 1024:
        return None, "Doc bohat bara hai."
    text = raw.decode("utf-8", "ignore")
    if "text/html" in ctype or text.lstrip().lower().startswith(("<!doctype", "<html")):
        return None, ("Ye Doc private hai. CHK ke andar Google login karke "
                      "Doc select karein, ya Doc ko Anyone with the link karein.")
    links, seen = [], set()
    for u in re.findall(r"https?://[^\s<>\"']+", text):
        u = u.rstrip(".,;!?")
        while u.endswith(")") and "(" not in u:
            u = u[:-1]
        while u.endswith("]") and "[" not in u:
            u = u[:-1]
        if not u or u in seen or "docs.google.com/document/" in u:
            continue
        seen.add(u); links.append(u)
        if len(links) >= 10000:
            break
    return links, ""



# --- Server login records helpers ---
def _clean_text(v, limit):
    v = re.sub(r"[\x00-\x1f\x7f<>]", "", str(v or "")).strip()
    return v[:limit]

def _load_records():
    try:
        with open(RECORDS_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
        return data if isinstance(data, list) else []
    except Exception:
        return []

def _ensure_record_ids(records):
    """Give every record a stable id so the admin can remove one
    single login record (older records were saved without an id)."""
    for r in records:
        if not r.get("id"):
            r["id"] = uuid.uuid4().hex[:16]
    return records

def _save_records(records):
    cutoff = time.time() - RECORDS_KEEP_DAYS * 86400
    records = [r for r in records if (r.get("ts") or 0) >= cutoff]
    records = records[-RECORDS_MAX:]
    tmp = RECORDS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(records, fh)
    os.replace(tmp, RECORDS_FILE)
    return records

def _coarse_agent(ua):
    ua = (ua or "").lower()
    browser = ("Edge" if "edg/" in ua else "Chrome" if "chrome" in ua
               else "Firefox" if "firefox" in ua
               else "Safari" if "safari" in ua else "Browser")
    system = ("Android" if "android" in ua else "iPhone/iPad" if
              ("iphone" in ua or "ipad" in ua) else "Windows" if
              "windows" in ua else "Mac" if "mac os" in ua
              else "Linux" if "linux" in ua else "Device")
    return browser + " / " + system

def add_login_record(body, client_ip, user_agent):
    event = body.get("event")
    if event not in ("gate", "google"):
        return False
    role = body.get("role") if body.get("role") in ("admin", "user", "subscriber") else "user"
    device = body.get("device") if body.get("device") in (
        "mobile", "tablet", "pc") else "device"
    account, name = "", ""
    if event == "google":
        account = _clean_text(body.get("account"), 120).lower()
        if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", account):
            account = ""
        name = _clean_text(body.get("name"), 80)
    record = {
        "id": uuid.uuid4().hex[:16],
        "ts": int(time.time()),
        "event": event,          # gate = password unlock, google = Google login
        "role": role,
        "account": account,      # Google email only; empty for gate unlocks
        "name": name,
        "device": device,
        "agent": _coarse_agent(user_agent),
        # Raw IP is never stored: only a short salted hash, so repeat
        # logins from one connection can be grouped without keeping the IP.
        "ip_hash": hashlib.sha256(
            ("CHK-record-ip-v1" + (client_ip or "")).encode()
        ).hexdigest()[:12],
    }
    with _records_lock:
        records = _load_records()
        records.append(record)
        _save_records(records)
    return True

def google_userinfo(token):
    """Verify a Google access token with Google once; never stored.
    Returns (email, name), or ("", "") when not verified."""
    try:
        req = urllib.request.Request(
            "https://www.googleapis.com/oauth2/v3/userinfo",
            headers={"Authorization": "Bearer " + str(token)[:512]})
        with safe_urlopen(req, timeout=10) as r:
            info = json.loads(r.read(65536).decode("utf-8", "ignore"))
    except Exception:
        return "", ""
    email = str(info.get("email") or "").strip().lower()
    verified = info.get("email_verified") in (True, "true")
    if not verified or not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        return "", ""
    return email, _clean_text(info.get("name"), 80)

def verify_admin(body):
    """Admin proof for reading records. Returns (ok, method, message).
    Google path: the access token is checked with Google once and never
    stored; its verified email must match ADMIN_EMAIL. Password path:
    the admin gate password is checked against its salted hash here and
    never stored or logged."""
    token = body.get("google_token")
    if token:
        if not ADMIN_EMAIL:
            return False, "", "Admin Gmail server par set nahi hai."
        email, _name = google_userinfo(token)
        if not email:
            return False, "", "Google login verify nahi hua."
        if hmac.compare_digest(email, ADMIN_EMAIL.strip().lower()):
            return True, "google", ""
        return False, "", "Ye admin Gmail nahi hai."
    password = body.get("password")
    if password:
        digest = hashlib.sha256(
            (CHK_ADMIN_SALT + str(password)[:200]).encode()).hexdigest()
        if hmac.compare_digest(digest, CHK_ADMIN_HASH):
            return True, "password", ""
        return False, "", "Admin password ghalat hai."
    return False, "", "Admin Gmail login ya admin password chahiye."

def records_summary(records):
    accounts = {}
    for r in records:
        key = r.get("account") or ("gate:" + (r.get("role") or "user"))
        row = accounts.setdefault(key, {
            "key": key,
            "account": r.get("account") or "",
            "name": r.get("name") or "",
            "role": r.get("role") or "user",
            "logins": 0, "last_ts": 0})
        row["logins"] += 1
        row["last_ts"] = max(row["last_ts"], r.get("ts") or 0)
        if r.get("name"):
            row["name"] = r["name"]
    return {
        "total": len(records),
        "google_logins": sum(1 for r in records if r.get("event") == "google"),
        "gate_logins": sum(1 for r in records if r.get("event") == "gate"),
        "admin_logins": sum(1 for r in records if r.get("role") == "admin"),
        "accounts": sorted(accounts.values(),
                           key=lambda x: -x["last_ts"]),
    }

def remove_account_records(body):
    """Admin-only removal (caller must verify_admin first).
    Removes either one single login record (record_id) or every
    record of one account (remove_key = Google email, or
    "gate:admin" / "gate:user" for password-gate unlocks).
    This only deletes the server login record; it does not delete
    or block the Google account, and a fresh login records again.
    Returns (removed_count, remaining_records)."""
    record_id = _clean_text(body.get("record_id"), 64)
    remove_key = _clean_text(body.get("remove_key"), 160).lower()
    with _records_lock:
        records = _ensure_record_ids(_load_records())
        if record_id:
            kept = [r for r in records if r.get("id") != record_id]
        elif remove_key in ("gate:admin", "gate:user", "gate:subscriber"):
            role = remove_key.split(":", 1)[1]
            kept = [r for r in records if not (
                r.get("event") == "gate" and not r.get("account")
                and (r.get("role") or "user") == role)]
        elif re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", remove_key):
            kept = [r for r in records
                    if (r.get("account") or "").lower() != remove_key]
        else:
            return -1, records
        removed = len(records) - len(kept)
        kept = _save_records(kept)
        return removed, kept


# --- Gmail subscription helpers (no code) ---
def _email_hash(email):
    return hashlib.sha256(
        ("CHK-subscription-v1" + (email or "").strip().lower()).encode()
    ).hexdigest()

def _load_subscriptions():
    try:
        with open(SUBSCRIPTIONS_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            return {"subs": data.get("subs") or [],
                    "revoked": data.get("revoked") or []}
    except Exception:
        pass
    return {"subs": [], "revoked": []}

def _save_subscriptions(store):
    tmp = SUBSCRIPTIONS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(store, fh)
    os.replace(tmp, SUBSCRIPTIONS_FILE)
    return store

def _sub_public(row, email, source):
    now = int(time.time())
    expires = int(row.get("expires_ts") or 0)
    return {"active": expires > now, "email": email,
            "plan": row.get("plan") or "Premium",
            "price_rs": row.get("price_rs") or 500,
            "start_ts": int(row.get("start_ts") or 0),
            "expires_ts": expires,
            "days_left": max(0, (expires - now + 86399) // 86400),
            "source": source}

def subscription_for_email(email):
    """Subscription for a Google-verified Gmail, or None."""
    email = (email or "").strip().lower()
    if not email:
        return None
    digest = _email_hash(email)
    with _subscriptions_lock:
        store = _load_subscriptions()
    if digest in store["revoked"]:
        return None
    best = None
    for row in store["subs"]:
        if (row.get("email") or "").lower() == email:
            cand = _sub_public(row, email, "admin")
            if best is None or cand["expires_ts"] > best["expires_ts"]:
                best = cand
    for row in BUILTIN_SUBSCRIPTIONS:
        if hmac.compare_digest(digest, row["email_hash"]):
            cand = _sub_public(row, email, "builtin")
            if best is None or cand["expires_ts"] > best["expires_ts"]:
                best = cand
    return best

def list_subscriptions():
    """Admin list: admin-added rows plus built-in rows shown
    without the customer Gmail (only its hash is in the code)."""
    with _subscriptions_lock:
        store = _load_subscriptions()
    rows = [_sub_public(r, r.get("email") or "", "admin")
            for r in store["subs"]]
    for row in BUILTIN_SUBSCRIPTIONS:
        if row["email_hash"] not in store["revoked"]:
            rows.append(_sub_public(row, "", "builtin"))
    return sorted(rows, key=lambda x: -x["expires_ts"])

def add_subscription(body):
    """Admin-only (caller verifies admin first): add or extend a
    Gmail subscription. Default Premium, 1 month, Rs 500.
    Extending continues from the current expiry if still active,
    including the built-in first subscription."""
    email = _clean_text(body.get("email"), 120).lower()
    if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        return None, "Sahi Gmail likhein."
    try:
        months = float(body.get("months") or 1)
    except Exception:
        months = 1
    months = min(120, max(0.1, months))
    plan = body.get("plan") if body.get("plan") in (
        "Basic", "Premium", "Unlimited") else "Premium"
    try:
        price = int(body.get("price_rs") or 500)
    except Exception:
        price = 500
    now = int(time.time())
    with _subscriptions_lock:
        store = _load_subscriptions()
        digest = _email_hash(email)
        if digest in store["revoked"]:
            store["revoked"].remove(digest)
        base, existing = now, None
        for row in store["subs"]:
            if (row.get("email") or "").lower() == email:
                existing = row
                base = max(base, int(row.get("expires_ts") or 0))
        for row in BUILTIN_SUBSCRIPTIONS:
            if hmac.compare_digest(digest, row["email_hash"]):
                base = max(base, int(row.get("expires_ts") or 0))
        if existing is None:
            existing = {"email": email, "start_ts": now}
            store["subs"].append(existing)
        existing.update({"plan": plan, "price_rs": price,
                         "expires_ts": base + int(months * 30 * 86400)})
        _save_subscriptions(store)
    return subscription_for_email(email), ""

def remove_subscription(body):
    """Admin-only: remove a Gmail subscription (built-in rows are
    revoked by hash). The Google account itself is untouched."""
    email = _clean_text(body.get("email"), 120).lower()
    if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        return False
    with _subscriptions_lock:
        store = _load_subscriptions()
        before = len(store["subs"])
        store["subs"] = [r for r in store["subs"]
                         if (r.get("email") or "").lower() != email]
        digest = _email_hash(email)
        revoked_builtin = any(
            hmac.compare_digest(digest, r["email_hash"])
            for r in BUILTIN_SUBSCRIPTIONS)
        if revoked_builtin and digest not in store["revoked"]:
            store["revoked"].append(digest)
        _save_subscriptions(store)
    return len(store["subs"]) != before or revoked_builtin


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "CHK"
    sys_version = ""
    timeout = 60

    def log_message(self, *a):
        pass

    def setup(self):
        super().setup()
        try:
            self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except Exception:
            pass

    def client_key(self):
        # Render sits behind a proxy: use first X-Forwarded-For hop,
        # combined with socket peer so spoofing alone cannot rotate keys.
        xff = (self.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
        return (xff or self.client_address[0])[:64]

    def security_headers(self):
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Permissions-Policy",
                         "camera=(), microphone=(), geolocation=(), payment=()")
        self.send_header("Cross-Origin-Opener-Policy", "same-origin-allow-popups")
        if (self.headers.get("X-Forwarded-Proto") or "").lower() == "https":
            self.send_header("Strict-Transport-Security",
                             "max-age=31536000; includeSubDomains")

    def end_headers(self):
        self.security_headers()
        super().end_headers()

    def cors(self):
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, HEAD, OPTIONS, POST")
        self.send_header("Access-Control-Allow-Headers", "*")
        self.send_header("Access-Control-Expose-Headers",
                         "Content-Length, Content-Disposition, Content-Range")

    def do_OPTIONS(self):
        self.send_response(204); self.cors()
        self.send_header("Content-Length", "0"); self.end_headers()

    def send_json(self, obj, code=200):
        b = json.dumps(obj).encode()
        self.send_response(code); self.cors()
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b))); self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(b)

    def serve_app(self):
        fp = os.path.join(ROOT, "CHK-App.html")
        mtime = os.path.getmtime(fp)
        ent = _app_cache.get(fp)
        if not ent or ent[0] != mtime:
            raw = open(fp, "rb").read()
            ent = (mtime, raw, gzip.compress(raw, 9),
                   hashlib.sha256(raw).hexdigest()[:16])
            _app_cache[fp] = ent
        _, raw, gz, build = ent
        if self.headers.get("If-None-Match") == f'"{build}"':
            self.send_response(304); self.cors()
            self.send_header("ETag", f'"{build}"')
            self.send_header("Cache-Control", "no-cache, must-revalidate")
            self.send_header("Content-Length", "0"); self.end_headers(); return
        use_gz = "gzip" in (self.headers.get("Accept-Encoding") or "")
        data = gz if use_gz else raw
        self.send_response(200); self.cors()
        self.send_header("Content-Security-Policy",
            "default-src 'self'; script-src 'self' 'unsafe-inline' "
            "https://translate.googleapis.com https://translate.google.com https://accounts.google.com; "
            "style-src 'self' 'unsafe-inline' https://www.gstatic.com; "
            "img-src 'self' data: blob: https:; media-src 'self' blob: https:; "
            "connect-src 'self' https:; font-src 'self' data: https://fonts.gstatic.com; "
            "frame-src https://translate.google.com https://accounts.google.com; object-src 'none'; "
            "base-uri 'self'; form-action 'self' https://wa.me; frame-ancestors 'none'")
        self.send_header("Content-Type", "text/html; charset=utf-8")
        if use_gz:
            self.send_header("Content-Encoding", "gzip")
        self.send_header("Cache-Control", "no-cache, must-revalidate")
        self.send_header("ETag", f'"{build}"')
        self.send_header("Content-Length", str(len(data))); self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    def stream_url(self, src, headers, title, ext, kind):
        """Proxy-stream a direct file URL immediately (no full wait)."""
        if not valid_url(src):
            raise ValueError("Blocked file URL")
        req = urllib.request.Request(src, headers={
            "User-Agent": headers.get("User-Agent", "Mozilla/5.0"),
            **({"Range": self.headers["Range"]} if self.headers.get("Range") else {}),
        })
        with safe_urlopen(req, timeout=30) as r:
            length = r.headers.get("Content-Length")
            self.send_response(r.status); self.cors()
            self.send_header("Content-Type",
                             "audio/mp4" if kind == "audio" else "video/mp4")
            if length:
                self.send_header("Content-Length", length)
            if r.headers.get("Content-Range"):
                self.send_header("Content-Range", r.headers["Content-Range"])
            self.send_header("Accept-Ranges", "bytes")
            ascii_title = title.encode("ascii", "ignore").decode().strip() or "CHK-Video"
            self.send_header("Content-Disposition",
                             f'attachment; filename="{ascii_title}.{ext}"; '
                             f"filename*=UTF-8''{quote(title)}.{ext}")
            self.end_headers()
            self._sent = True
            if self.command == "HEAD":
                return
            while True:
                chunk = r.read(1024 * 1024)
                if not chunk:
                    break
                self.wfile.write(chunk)

    def stream_dash(self, d, q, kind, title, ext):
        """Stream split video+audio through ffmpeg copy-mux: bytes flow
        to the phone immediately instead of waiting for a full merge."""
        fmts = [f for f in (d.get("formats") or []) if f.get("url")
                and str(f.get("protocol", "")).startswith("http")]
        vids = [f for f in fmts if f.get("vcodec") not in (None, "none")
                and f.get("acodec") in (None, "none")]
        auds = [f for f in fmts if f.get("acodec") not in (None, "none")
                and f.get("vcodec") in (None, "none")]
        if kind == "audio" or not vids or not auds:
            return False
        if q and q.isdigit():
            under = [f for f in vids if (f.get("height") or 0) <= int(q)]
            if under:
                vids = under
        v = max(vids, key=lambda f: ((f.get("height") or 0),
                1 if f.get("ext") == "mp4" else 0,
                1 if str(f.get("vcodec", "")).startswith("avc1") else 0,
                f.get("tbr") or 0))
        a = max(auds, key=lambda f: (1 if f.get("ext") == "m4a" else 0,
                                     f.get("abr") or f.get("tbr") or 0))
        if not (valid_url(v["url"]) and valid_url(a["url"])):
            return False
        ff = ffmpeg_location() or "ffmpeg"
        cmd = [ff, "-v", "error", "-reconnect", "1", "-reconnect_streamed", "1",
               "-reconnect_delay_max", "5", "-i", v["url"],
               "-reconnect", "1", "-reconnect_streamed", "1",
               "-reconnect_delay_max", "5", "-i", a["url"],
               "-map", "0:v:0", "-map", "1:a:0", "-c", "copy", "-f", "mp4",
               "-movflags", "frag_keyframe+empty_moov+default_base_moof",
               "pipe:1"]
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL)
        try:
            first = proc.stdout.read(262144)
            if not first:
                proc.kill(); return False
            self.send_response(200); self.cors()
            self.send_header("Content-Type", "video/mp4")
            self.send_header("Connection", "close")
            ascii_title = title.encode("ascii", "ignore").decode().strip() or "CHK-Video"
            self.send_header("Content-Disposition",
                             f'attachment; filename="{ascii_title}.{ext}"; '
                             f"filename*=UTF-8''{quote(title)}.{ext}")
            self.end_headers()
            self._sent = True
            self.close_connection = True
            if self.command == "HEAD":
                proc.kill(); return True
            self.wfile.write(first)
            while True:
                chunk = proc.stdout.read(262144)
                if not chunk:
                    break
                self.wfile.write(chunk)
            proc.wait(timeout=10)
            return True
        except (BrokenPipeError, ConnectionResetError):
            proc.kill(); raise
        except Exception:
            proc.kill()
            if getattr(self, "_sent", False):
                raise
            return False

    def merged_download(self, url, q, kind, title, ext):
        """720p/1080p split formats: parallel fragments, then stream out."""
        import glob, tempfile
        with tempfile.TemporaryDirectory() as td:
            out = os.path.join(td, "file.%(ext)s")
            base = {
                "quiet": True, "no_warnings": True, "noplaylist": True,
                "format": fmt_selector(q, kind),
                "merge_output_format": "mp4", "outtmpl": out,
                "concurrent_fragment_downloads": 16,
                "retries": 3, "fragment_retries": 3,
                "http_chunk_size": 10 * 1024 * 1024,
                "buffersize": 1024 * 1024, "socket_timeout": 20,
            }
            ff = ffmpeg_location()
            if ff:
                base["ffmpeg_location"] = ff
            last = None
            for client in (None, "visionos", "android_vr"):
                opts = dict(base)
                if client:
                    opts["extractor_args"] = {"youtube": {"player_client": [client]}}
                try:
                    with yt_dlp.YoutubeDL(opts) as ydl:
                        ydl.download([url])
                    last = None
                    break
                except Exception as e:
                    last = e
                    for f in glob.glob(os.path.join(td, "file.*")):
                        try:
                            os.remove(f)
                        except Exception:
                            pass
            files = [f for f in glob.glob(os.path.join(td, "file.*"))
                     if not f.endswith((".part", ".ytdl"))]
            if last is not None or not files:
                self.send_json({"error": "Download failed, please try again"}, 502)
                return
            fp = max(files, key=os.path.getsize)
            size = os.path.getsize(fp)
            self.send_response(200); self.cors()
            self.send_header("Content-Type",
                             "audio/mp4" if kind == "audio" else "video/mp4")
            self.send_header("Content-Length", str(size))
            ascii_title = title.encode("ascii", "ignore").decode().strip() or "CHK-Video"
            self.send_header("Content-Disposition",
                             f'attachment; filename="{ascii_title}.{ext}"; '
                             f"filename*=UTF-8''{quote(title)}.{ext}")
            self.end_headers()
            if self.command == "HEAD":
                return
            with open(fp, "rb") as fh:
                while True:
                    chunk = fh.read(1024 * 1024)
                    if not chunk:
                        break
                    self.wfile.write(chunk)

    def _download(self, qs):
            url = (qs.get("url") or [""])[0]
            q = (qs.get("q") or [""])[0]
            kind = (qs.get("kind") or ["video"])[0]
            if kind not in ("video","audio"): kind="video"
            if q and not (q.isdigit() and int(q)<=4320): q=""
            if not valid_url(url):
                self.send_json({"error": "Invalid link"}, 400); return
            d = get_full(url)  # one extraction, reused from /api/info cache
            title = re.sub(r'[\\/:*?"<>|]+', " ",
                           d.get("title") or "CHK-Video").strip()[:80] or "CHK-Video"
            ext = "m4a" if kind == "audio" else "mp4"
            prog = pick_progressive(d, q, kind)
            if prog and prog.get("url"):
                try:
                    self.stream_url(prog["url"], prog.get("http_headers") or {},
                                    title, ext, kind)
                    return
                except Exception:
                    if getattr(self, "_sent", False) or self.headers.get("Range"):
                        raise
                    # stream failed before headers: fall through to merge
            if not self.headers.get("Range") and self.stream_dash(d, q, kind, title, ext):
                return
            self.merged_download(url, q, kind, title, ext)
            return

    def do_POST(self):
        # Only the login-record endpoints accept POST; everything else 405.
        if len(self.path) > MAX_PATH_LEN:
            self.send_json({"error": "Link too long"}, 414); return
        p = urlparse(self.path)
        if p.path not in ("/api/record/login", "/api/admin/records",
                          "/api/admin/records/clear",
                          "/api/admin/records/remove",
                          "/api/subscription/check",
                          "/api/admin/subscriptions",
                          "/api/admin/subscriptions/add",
                          "/api/admin/subscriptions/remove"):
            self.send_json({"error": "Method not allowed"}, 405); return
        bucket = ("record" if p.path == "/api/record/login" else
                  "subscription" if p.path == "/api/subscription/check"
                  else "admin")
        if not rate_ok(self.client_key() + ":" + bucket, bucket):
            self.send_json({"error": "Too many requests, please wait a little"}, 429)
            return
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except Exception:
            length = 0
        if length <= 0 or length > 8192:
            self.send_json({"error": "Bad request"}, 400); return
        try:
            body = json.loads(self.rfile.read(length).decode("utf-8", "ignore"))
            if not isinstance(body, dict):
                raise ValueError
        except Exception:
            self.send_json({"error": "Bad request"}, 400); return
        try:
            if p.path == "/api/record/login":
                ok = add_login_record(body, self.client_key(),
                                      self.headers.get("User-Agent") or "")
                self.send_json({"ok": bool(ok)}, 200 if ok else 400); return
            if p.path == "/api/subscription/check":
                # No code: customer logs in with their Gmail, Google
                # verifies it, server answers plan + expiry only.
                email, name = google_userinfo(body.get("google_token"))
                if not email:
                    self.send_json({"ok": False, "active": False,
                                    "error": "Google login verify nahi hua."}, 401); return
                sub = subscription_for_email(email)
                if not sub:
                    self.send_json({"ok": True, "active": False,
                                    "email": email, "name": name,
                                    "plan": "Free"}); return
                sub.update({"ok": True, "name": name})
                if not sub["active"]:
                    sub["plan"] = "Free"
                self.send_json(sub); return
            ok, method, message = verify_admin(body)
            if not ok:
                self.send_json({"ok": False, "error": message}, 401); return
            if p.path == "/api/admin/subscriptions":
                self.send_json({"ok": True, "method": method,
                                "subscriptions": list_subscriptions()}); return
            if p.path == "/api/admin/subscriptions/add":
                sub, err = add_subscription(body)
                if not sub:
                    self.send_json({"ok": False, "error": err}, 400); return
                self.send_json({"ok": True, "method": method,
                                "subscription": sub,
                                "subscriptions": list_subscriptions()}); return
            if p.path == "/api/admin/subscriptions/remove":
                removed = remove_subscription(body)
                self.send_json({"ok": True, "method": method,
                                "removed": bool(removed),
                                "subscriptions": list_subscriptions()}); return
            if p.path == "/api/admin/records/clear":
                with _records_lock:
                    _save_records([])
                self.send_json({"ok": True, "cleared": True,
                                "method": method}); return
            if p.path == "/api/admin/records/remove":
                removed, records = remove_account_records(body)
                if removed < 0:
                    self.send_json({"ok": False,
                                    "error": "Remove karne ke liye account select karein."}, 400); return
                self.send_json({"ok": True, "removed": removed,
                                "method": method,
                                "summary": records_summary(records),
                                "records": list(reversed(records[-200:]))}); return
            with _records_lock:
                records = _save_records(_ensure_record_ids(_load_records()))
            self.send_json({"ok": True, "method": method,
                            "summary": records_summary(records),
                            "records": list(reversed(records[-200:]))})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception:
            try:
                self.send_json({"error": "Something went wrong, please try again"}, 502)
            except Exception:
                pass

    def _method_not_allowed(self):
        self.send_json({"error": "Method not allowed"}, 405)
    do_PUT = _method_not_allowed
    do_DELETE = _method_not_allowed
    do_PATCH = _method_not_allowed

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        if len(self.path) > MAX_PATH_LEN:
            self.send_json({"error": "Link too long"}, 414); return
        p = urlparse(self.path)
        qs = parse_qs(p.query)
        if p.path.startswith("/api/") and p.path not in ("/api/health", "/api/version"):
            bucket = "download" if p.path == "/api/download" else "api"
            if not rate_ok(self.client_key() + ":" + bucket, bucket):
                self.send_json({"error": "Too many requests, please wait a little"}, 429)
                return
        try:
            if p.path in ("/", "/index.html", "/CHK-App.html", "/CHK-Biggest-Version.html"):
                self.serve_app(); return
            _static = {"/manifest.webmanifest": "application/manifest+json",
                       "/sw.js": "text/javascript; charset=utf-8",
                       "/icon-192.png": "image/png", "/icon-512.png": "image/png",
                       "/icon-maskable-512.png": "image/png",
                       "/apple-touch-icon.png": "image/png"}
            if p.path in _static:
                fp = os.path.join(ROOT, p.path.lstrip("/"))
                data = open(fp, "rb").read()
                self.send_response(200); self.cors()
                self.send_header("Content-Type", _static[p.path])
                if p.path == "/sw.js":
                    self.send_header("Cache-Control", "no-cache, must-revalidate")
                    self.send_header("Service-Worker-Allowed", "/")
                else:
                    self.send_header("Cache-Control", "public, max-age=86400")
                self.send_header("Content-Length", str(len(data))); self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(data)
                return
            if p.path == "/api/version":
                fp = os.path.join(ROOT, "CHK-App.html")
                try:
                    mt = os.path.getmtime(fp)
                    ent = _app_cache.get(fp)
                    build = ent[3] if ent and ent[0] == mt else hashlib.sha256(open(fp,"rb").read()).hexdigest()[:16]
                except Exception:
                    mt, build = 0, "unknown"
                self.send_json({"ok": True, "version": "5.1", "build": build,
                                "app_mtime": int(mt)}); return
            if p.path == "/api/health":
                self.send_json({"ok": True, "app": "CHK Server FAST",
                                "engine": "yt-dlp", "version": "5.1"}); return
            if p.path == "/api/google-config":
                self.send_json({"ok": True, "clientId": GOOGLE_CLIENT_ID,
                                "docsLogin": bool(GOOGLE_CLIENT_ID)}); return
            if p.path == "/api/gdoc":
                url = (qs.get("url") or [""])[0]
                links, err = google_doc_links(url)
                if links is None:
                    self.send_json({"ok": False, "error": err}, 400); return
                self.send_json({"ok": True, "title": "Google Doc",
                                "count": len(links), "links": links}); return
            if p.path == "/api/info":
                url = (qs.get("url") or [""])[0]
                if not valid_url(url):
                    self.send_json({"error": "Invalid link"}, 400); return
                self.send_json(public_info(get_full(url))); return
            if p.path == "/api/download":
                if not _download_sem.acquire(timeout=10):
                    self.send_json({"error": "Server busy, please try again"}, 503); return
                try:
                    self._download(qs)
                finally:
                    _download_sem.release()
                return
            self.send_json({"error": "Not found"}, 404)
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as e:
            try:
                self.send_json({"error": "Something went wrong, please try again"}, 502)
            except Exception:
                pass


if __name__ == "__main__":
    print(f"CHK Server FAST on port {PORT}", flush=True)
    srv = ThreadingHTTPServer(("0.0.0.0", PORT), H)
    srv.daemon_threads = True
    srv.request_queue_size = 128
    srv.serve_forever()
