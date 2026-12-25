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
import base64, collections, gzip, hashlib, hmac, ipaddress, json, os, re, secrets, socket, subprocess, tempfile, threading, time, uuid
import urllib.request, urllib.error
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "8080"))
ADMIN_EMAIL = os.environ.get("ADMIN_EMAIL", "")  # legacy single admin, Render env
ADMIN_EMAILS = [e.strip().lower() for e in
                (os.environ.get("ADMIN_EMAILS", "") + "," + ADMIN_EMAIL).split(",")
                if e.strip()]  # Render env only, never in code/repo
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
# No customer Gmail is built in. The initial record contains only
# the two permanent Admin Gmails (salted hashes below); every other
# Gmail opens CHK only after Admin adds it from the Admin Board.
SUBSCRIPTIONS_FILE = os.environ.get("SUBSCRIPTIONS_FILE") or os.path.join(
    tempfile.gettempdir(), "chk-subscriptions.json")
_subscriptions_lock = threading.Lock()
BUILTIN_SUBSCRIPTIONS = []  # initial record: only the two Admin Gmails
# The owner Admin Gmail is always Full Admin and can never be removed.
# Only its salted hash is in code; ADMIN_EMAIL env may also name it.
BUILTIN_ADMIN_EMAIL_HASHES = {
    "6f056df9b25785f1923d89cee5cb98fe27e0c3e875ecd480531bf9769bcfaa90",
    "a7c8d99e915b3f3ceb90f68eb1edff9bf203b5857348066bf09702b52e257f75",
}
# Signed CHK sessions: persistent device login. Gmail/password is
# entered once per device; the signed session is saved in that
# device/browser and silently renewed (sliding) on every server
# check, so refresh/reopen/auto-refresh never asks again. Only
# logout, member expiry/removal, or a member login on another
# device locks it. Set CHK_SESSION_SECRET on Render so saved
# sessions also survive server restarts/redeploys; otherwise a
# fresh random secret per process means one fresh login after a
# restart. Passwords/Google tokens are never stored in the session.
SESSION_SECRET = (os.environ.get("CHK_SESSION_SECRET") or "").encode() or secrets.token_bytes(32)
SESSION_TTL = 400 * 24 * 3600  # 400 days, sliding-renewed on check
# Reopen password: after the first Gmail/admin login on a device,
# every refresh/reopen asks ONLY this one password (same for admin
# and member) — no Gmail again. It never opens CHK by itself: a
# saved, still-valid Gmail session on that device is required, and
# expiry/removal/other-device login blocks even with the password.
# Only the salted hash lives here; plain password is never stored.
CHK_REOPEN_SALT = os.environ.get("CHK_REOPEN_SALT", "CHK-Reopen-v1")
CHK_REOPEN_HASH = os.environ.get(
    "CHK_REOPEN_HASH",
    "aeb0aaeea73430d72398517bbd74d19f67c242ed0daad6de819e9ad8fac78983")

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
               "record": (20, 60), "admin": (600, 60),
               "subscription": (60, 60), "auth": (300, 60)}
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
        return None, "This is not a Google Doc link."
    doc_id = m.group(1)
    export = f"https://docs.google.com/document/d/{doc_id}/export?format=txt"
    if not valid_url(export):
        return None, "The Doc could not be loaded."
    req = urllib.request.Request(export, headers={"User-Agent": "Mozilla/5.0"})
    try:
        with safe_urlopen(req, timeout=25) as r:
            ctype = (r.headers.get("Content-Type") or "").lower()
            raw = r.read(5 * 1024 * 1024 + 1)
    except urllib.error.HTTPError as e:
        if e.code in (401, 403, 404):
            return None, ("This Doc is private. Log in with Google inside CHK and "
                          "select the Doc, or share it as Anyone with the link.")
        return None, "The Doc could not be loaded. Please try again."
    except Exception:
        return None, "The Doc could not be loaded. Please try again."
    if len(raw) > 5 * 1024 * 1024:
        return None, "This Doc is too large."
    text = raw.decode("utf-8", "ignore")
    if "text/html" in ctype or text.lstrip().lower().startswith(("<!doctype", "<html")):
        return None, ("This Doc is private. Log in with Google inside CHK and "
                      "select the Doc, or share it as Anyone with the link.")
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
    stored; its verified email must be the Admin Gmail. Password path:
    the admin password is checked against its salted hash here and
    never stored or logged. A valid admin CHK session also proves it."""
    session, state = validate_session(body.get("session") or body.get("chk_session"))
    if session and session.get("role") == "admin":
        is_main = session.get("method") == "password" or is_main_admin_email(session.get("email"))
        return True, "session", "", bool(is_main)
    token = body.get("google_token")
    if token:
        email, _name = google_userinfo(token)
        if not email:
            return False, "", "Google login could not be verified.", False
        if is_admin_email(email):
            return True, "google", "", is_main_admin_email(email)
        return False, "", "This is not an Admin Gmail.", False
    password = body.get("password")
    if password:
        digest = hashlib.sha256(
            (CHK_ADMIN_SALT + str(password)[:200]).encode()).hexdigest()
        if hmac.compare_digest(digest, CHK_ADMIN_HASH):
            return True, "password", "", True
        return False, "", "The admin password is incorrect.", False
    return False, "", "Admin Gmail login or the admin password is required.", False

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
            try:
                limit = int(data.get("admin_limit") or 100)
            except Exception:
                limit = 100
            return {"subs": data.get("subs") or [],
                    "revoked": data.get("revoked") or [],
                    "admins": data.get("admins") or [],
                    "member_sessions": data.get("member_sessions") or {},
                    "revoked_sessions": data.get("revoked_sessions") or [],
                    "locked_sessions": data.get("locked_sessions") or [],
                    "admin_limit": min(100000, max(2, limit))}
    except Exception:
        pass
    return {"subs": [], "revoked": [], "admins": [], "member_sessions": {},
            "revoked_sessions": [], "locked_sessions": [], "admin_limit": 100}

def _save_subscriptions(store):
    tmp = SUBSCRIPTIONS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(store, fh)
    os.replace(tmp, SUBSCRIPTIONS_FILE)
    return store

def _sub_public(row, email, source):
    now = int(time.time())
    lifetime = bool(row.get("lifetime"))
    expires = 0 if lifetime else int(row.get("expires_ts") or 0)
    return {"active": lifetime or expires > now, "email": email,
            "email_hash": row.get("email_hash") or (_email_hash(email) if email else ""),
            "plan": row.get("plan") or "Premium",
            "price_rs": row.get("price_rs") if row.get("price_rs") is not None else 500,
            "note": row.get("note") or "",
            "start_ts": int(row.get("start_ts") or row.get("added_ts") or 0),
            "added_ts": int(row.get("added_ts") or row.get("start_ts") or 0),
            "expires_ts": None if lifetime else expires,
            "lifetime": lifetime,
            "days_left": None if lifetime else max(0, (expires - now + 86399) // 86400),
            "status": "lifetime" if lifetime else ("active" if expires > now else "expired"),
            "protected": bool(row.get("protected")),
            "source": source}

def is_main_admin_email(email):
    """Only the two permanent main Admin Gmails (hash-seeded)."""
    email = (email or "").strip().lower()
    if not email:
        return False
    digest = hashlib.sha256(("CHK-admin-v1" + email).encode()).hexdigest()
    return any(hmac.compare_digest(digest, h) for h in BUILTIN_ADMIN_EMAIL_HASHES)

def _is_main_admin_hash(digest):
    return any(hmac.compare_digest(digest or "", h)
               for h in BUILTIN_ADMIN_EMAIL_HASHES)

def _added_admins():
    with _subscriptions_lock:
        return list(_load_subscriptions().get("admins") or [])

def is_admin_email(email):
    """Main admins, env admins, or Admin-Board-added admins."""
    email = (email or "").strip().lower()
    if not email:
        return False
    if is_main_admin_email(email):
        return True
    if any(hmac.compare_digest(email, e) for e in ADMIN_EMAILS):
        return True
    return any((r.get("email") or "").lower() == email for r in _added_admins())

def _is_admin_hash(digest):
    if _is_main_admin_hash(digest):
        return True
    if any(hmac.compare_digest(
            digest or "", hashlib.sha256(("CHK-admin-v1" + e).encode()).hexdigest())
            for e in ADMIN_EMAILS):
        return True
    return any(hmac.compare_digest(
        digest or "", r.get("email_hash") or _email_hash(r.get("email") or ""))
        for r in _added_admins())

def admin_limit_and_count(store=None):
    if store is None:
        with _subscriptions_lock:
            store = _load_subscriptions()
    limit = min(100000, max(2, int(store.get("admin_limit") or 100)))
    count = len(BUILTIN_ADMIN_EMAIL_HASHES) + len(store.get("admins") or [])
    return limit, count

def list_admins():
    with _subscriptions_lock:
        store = _load_subscriptions()
    limit, count = admin_limit_and_count(store)
    rows = [{"email": "", "email_hash": h, "main": True, "protected": True,
             "added_ts": 0, "lifetime": True, "status": "main_admin"}
            for h in sorted(BUILTIN_ADMIN_EMAIL_HASHES)]
    rows += [{"email": r.get("email") or "",
              "email_hash": r.get("email_hash") or _email_hash(r.get("email") or ""),
              "main": False, "protected": False,
              "added_ts": int(r.get("added_ts") or 0),
              "lifetime": True, "status": "admin"}
             for r in (store.get("admins") or [])]
    return {"admins": rows, "count": count, "limit": limit,
            "remaining": max(0, limit - count)}

def add_admin(body):
    email = _clean_text(body.get("email"), 120).lower()
    if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        return None, "Please enter a valid Gmail."
    if is_main_admin_email(email):
        return None, "This is a main Admin Gmail and already has Full Adminship."
    with _subscriptions_lock:
        store = _load_subscriptions()
        if any((r.get("email") or "").lower() == email for r in store["admins"]):
            return None, "This Gmail is already an Admin."
        limit, count = admin_limit_and_count(store)
        if count >= limit:
            return None, ("The admin limit is full (%d/%d). "
                          "More admins can be added after the main admin increases the limit."
                          % (count, limit))
        store["admins"].append({"email": email, "email_hash": _email_hash(email),
                                 "added_ts": int(time.time())})
        _save_subscriptions(store)
    return list_admins(), ""

def remove_admin(body):
    email = _clean_text(body.get("email"), 120).lower()
    email_hash = _clean_text(body.get("email_hash"), 64).lower()
    if is_main_admin_email(email) or _is_main_admin_hash(email_hash):
        return None, "A main Admin Gmail cannot be removed."
    digest = _email_hash(email) if email else email_hash
    with _subscriptions_lock:
        store = _load_subscriptions()
        before = len(store["admins"])
        store["admins"] = [r for r in store["admins"]
                           if not hmac.compare_digest(
                               r.get("email_hash") or _email_hash(r.get("email") or ""), digest)]
        _save_subscriptions(store)
        removed = len(store["admins"]) != before
    if not removed:
        return None, "This Gmail was not found in the added admins list."
    return list_admins(), ""

def set_admin_limit(body):
    """Main admin only (caller checks). Lowering below the current
    count never removes existing admins; new adds just pause."""
    try:
        limit = int(float(body.get("limit")))
    except Exception:
        return None, "Enter an admin limit number, for example 200 or 500."
    if limit < 2 or limit > 100000:
        return None, "Set the admin limit from 2 to 100,000."
    with _subscriptions_lock:
        store = _load_subscriptions()
        store["admin_limit"] = limit
        _save_subscriptions(store)
    return list_admins(), ""

def subscription_for_hash(digest, email=""):
    """(subscription_or_None, state) for an email hash.
    state: admin / active / expired / removed / not_added."""
    if _is_admin_hash(digest) or (email and is_admin_email(email)):
        return {"active": True, "email": email, "email_hash": digest,
                "plan": "Unlimited", "price_rs": 0, "note": "Full Admin",
                "start_ts": 0, "added_ts": 0, "expires_ts": None,
                "lifetime": True, "days_left": None, "status": "lifetime",
                "protected": True, "source": "admin"}, "admin"
    with _subscriptions_lock:
        store = _load_subscriptions()
    if digest in store["revoked"]:
        return None, "removed"
    best = None
    for row in store["subs"]:
        row_hash = row.get("email_hash") or _email_hash(row.get("email") or "")
        if hmac.compare_digest(row_hash, digest):
            cand = _sub_public(row, email or row.get("email") or "", "admin")
            if best is None or cand["lifetime"] or (
                    not best["lifetime"] and (cand["expires_ts"] or 0) > (best["expires_ts"] or 0)):
                best = cand
    for row in BUILTIN_SUBSCRIPTIONS:
        if hmac.compare_digest(digest, row["email_hash"]):
            cand = _sub_public(row, email, "builtin")
            if best is None or cand["lifetime"] or (
                    not best["lifetime"] and (cand["expires_ts"] or 0) > (best["expires_ts"] or 0)):
                best = cand
    if best is None:
        return None, "not_added"
    return best, ("active" if best["active"] else "expired")

def subscription_for_email(email):
    email = (email or "").strip().lower()
    if not email:
        return None
    sub, _state = subscription_for_hash(_email_hash(email), email)
    return sub

def list_subscriptions():
    """Admin Board list: protected Admin row, admin-added rows and
    built-in rows (customer Gmail shown only if admin added it)."""
    with _subscriptions_lock:
        store = _load_subscriptions()
    rows = [{"active": True, "email": "",
             "email_hash": h, "plan": "Unlimited",
             "price_rs": 0, "note": "Full Admin Gmail — Lifetime, cannot be removed",
             "start_ts": 0, "added_ts": 0, "expires_ts": None,
             "lifetime": True, "days_left": None, "status": "lifetime",
             "protected": True, "source": "admin"}
            for h in sorted(BUILTIN_ADMIN_EMAIL_HASHES)]
    _admin_hashes = {r.get("email_hash") or _email_hash(r.get("email") or "")
                     for r in (store.get("admins") or [])}
    rows += [_sub_public(r, r.get("email") or "", "admin")
             for r in store["subs"]
             if (r.get("email_hash") or _email_hash(r.get("email") or "")) not in _admin_hashes]
    for row in BUILTIN_SUBSCRIPTIONS:
        if row["email_hash"] not in store["revoked"]:
            # Skip duplicate display if admin extended this Gmail by name.
            if any((r.get("email_hash") or _email_hash(r.get("email") or "")) == row["email_hash"]
                   for r in store["subs"]):
                continue
            rows.append(_sub_public(row, "", "builtin"))
    return sorted(rows, key=lambda x: (0 if x.get("protected") else 1,
                                       0 if x.get("lifetime") else 1,
                                       -(x.get("expires_ts") or 0)))

def add_subscription(body):
    """Admin-only: add / extend / convert-to-lifetime a Gmail.
    Duration is custom days (quick 1/7/30/90/365 in UI) or Lifetime.
    Extending an active Gmail continues from its current expiry;
    an expired Gmail restarts from now. Re-adding a removed Gmail
    restores access. The protected Admin Gmail is never changed."""
    email = _clean_text(body.get("email"), 120).lower()
    email_hash = _clean_text(body.get("email_hash"), 64).lower()
    if email and not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        return None, "Please enter a valid Gmail."
    if not email and not re.fullmatch(r"[0-9a-f]{64}", email_hash):
        return None, "Please enter a valid Gmail."
    digest = _email_hash(email) if email else email_hash
    if is_admin_email(email) or _is_admin_hash(digest):
        return None, "An Admin Gmail always has Full Adminship and does not need to be added or removed here."
    lifetime = body.get("lifetime") in (True, "true", "1", 1) or str(body.get("duration") or "").lower() == "lifetime"
    days = None
    if not lifetime:
        try:
            days = int(float(body.get("days") if body.get("days") is not None
                             else float(body.get("months") or 1) * 30))
        except Exception:
            days = 30
        if days < 1 or days > 36500:
            return None, "Enter 1 to 36,500 days, or select Lifetime."
    plan = body.get("plan") if body.get("plan") in ("Premium", "Unlimited") else "Premium"
    try:
        price = max(0, int(body.get("price_rs") or 0))
    except Exception:
        price = 0
    note = _clean_text(body.get("note"), 120)
    now = int(time.time())
    with _subscriptions_lock:
        store = _load_subscriptions()
        if digest in store["revoked"]:
            store["revoked"].remove(digest)
        existing = None
        for row in store["subs"]:
            row_hash = row.get("email_hash") or _email_hash(row.get("email") or "")
            if hmac.compare_digest(row_hash, digest):
                existing = row
                break
        base = now
        was_lifetime = bool(existing and existing.get("lifetime"))
        if existing is not None and not was_lifetime:
            base = max(base, int(existing.get("expires_ts") or 0))
        for row in BUILTIN_SUBSCRIPTIONS:
            if hmac.compare_digest(digest, row["email_hash"]):
                base = max(base, int(row.get("expires_ts") or 0))
                if existing is None:
                    existing = {"email": email, "email_hash": digest,
                                "start_ts": int(row.get("start_ts") or now),
                                "added_ts": int(row.get("start_ts") or now),
                                "plan": row.get("plan") or "Premium",
                                "price_rs": row.get("price_rs") or 500}
                    store["subs"].append(existing)
        if existing is None:
            existing = {"email": email, "email_hash": digest,
                        "start_ts": now, "added_ts": now}
            store["subs"].append(existing)
        if email:
            existing["email"] = email
        existing["email_hash"] = digest
        existing.setdefault("added_ts", existing.get("start_ts") or now)
        existing.setdefault("start_ts", existing["added_ts"])
        existing.update({"plan": plan, "price_rs": price, "note": note})
        if lifetime or was_lifetime:
            existing["lifetime"] = True
            existing["expires_ts"] = 0
        else:
            existing["lifetime"] = False
            existing["expires_ts"] = base + days * 86400
        _save_subscriptions(store)
    sub, _state = subscription_for_hash(digest, email)
    return sub, ""

def remove_subscription(body):
    """Admin-only: remove a Gmail's access immediately (built-in rows
    are revoked by hash). Admin Gmail can never be removed.
    Returns (removed, error)."""
    email = _clean_text(body.get("email"), 120).lower()
    email_hash = _clean_text(body.get("email_hash"), 64).lower()
    if email and not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        return False, "Please enter a valid Gmail."
    if not email and not re.fullmatch(r"[0-9a-f]{64}", email_hash):
        return False, "Select a Gmail to remove."
    digest = _email_hash(email) if email else email_hash
    if is_admin_email(email) or _is_admin_hash(digest):
        return False, "An Admin Gmail cannot be removed because it always has Full Adminship."
    with _subscriptions_lock:
        store = _load_subscriptions()
        before = len(store["subs"])
        store["subs"] = [r for r in store["subs"]
                         if not hmac.compare_digest(
                             r.get("email_hash") or _email_hash(r.get("email") or ""), digest)]
        revoked_builtin = any(
            hmac.compare_digest(digest, r["email_hash"])
            for r in BUILTIN_SUBSCRIPTIONS)
        if digest not in store["revoked"]:
            store["revoked"].append(digest)
        (store.get("member_sessions") or {}).pop(digest, None)
        _save_subscriptions(store)
    return True, ""

# --- Signed CHK sessions (server-side access enforcement) ---
def _b64e(raw):
    return base64.urlsafe_b64encode(raw).decode().rstrip("=")

def _b64d(text):
    return base64.urlsafe_b64decode(text + "=" * (-len(text) % 4))

def issue_session(role, email, plan, method, jti="", expires_cap=None):
    now = int(time.time())
    exp = now + SESSION_TTL
    if expires_cap:  # custom member: session never outlives the access duration
        exp = min(exp, int(expires_cap))
    payload = {"v": 1, "role": role, "method": method,
               "email": (email or "").strip().lower(),
               "email_hash": _email_hash(email) if email else "",
               "plan": plan or ("Unlimited" if role == "admin" else "Premium"),
               "jti": jti or uuid.uuid4().hex,
               "iat": now, "exp": exp}
    body = _b64e(json.dumps(payload, separators=(",", ":")).encode())
    sig = _b64e(hmac.new(SESSION_SECRET, body.encode(), hashlib.sha256).digest())
    return body + "." + sig, payload

def validate_session(token, allow_locked=False):
    """Returns (session_dict, state). Every call re-checks the
    whitelist, so expiry/removal locks an active session at once."""
    try:
        body, sig = str(token or "").split(".", 1)
        expected = _b64e(hmac.new(SESSION_SECRET, body.encode(), hashlib.sha256).digest())
        if not hmac.compare_digest(sig, expected):
            return None, "invalid"
        payload = json.loads(_b64d(body).decode())
    except Exception:
        return None, "invalid"
    # Logout revokes that one device session server-side (admins on
    # other devices stay logged in). Only the jti hash is stored.
    jti = str(payload.get("jti") or "")
    if jti:
        with _subscriptions_lock:
            _store = _load_subscriptions()
            revoked = _store.get("revoked_sessions") or []
            locked = _store.get("locked_sessions") or []
        jti_hash = hashlib.sha256(("CHK-session-v1" + jti).encode()).hexdigest()
        if any(hmac.compare_digest(jti_hash, r) for r in revoked):
            return None, "logged_out"
        if not allow_locked and any(
                hmac.compare_digest(jti_hash, r) for r in locked):
            # Refresh/reopen happened: only the reopen password
            # (with this saved session) unlocks it again.
            return None, "reopen_locked"
    if payload.get("role") == "admin":
        if payload.get("method") == "password" or is_admin_email(payload.get("email")):
            if int(payload.get("exp") or 0) <= int(time.time()):
                return None, "session_expired"
            return {"role": "admin", "email": payload.get("email") or "",
                    "plan": "Unlimited", "lifetime": True,
                    "expires_ts": None, "days_left": None, "jti": jti,
                    "method": payload.get("method") or ""}, "admin"
        return None, "invalid"
    sub, state = subscription_for_hash(payload.get("email_hash") or "",
                                       payload.get("email") or "")
    if state != "active" or not sub:
        # Expiry/removal wins over session age: clear reason, gate now.
        return None, state
    if int(payload.get("exp") or 0) <= int(time.time()):
        return None, "session_expired"
    # Members: single active device. A newer login replaces the
    # stored session id, so the old device locks on its next check.
    # Admins have no such limit and may use every device at once.
    with _subscriptions_lock:
        current = (_load_subscriptions().get("member_sessions") or {}).get(
            payload.get("email_hash") or "")
    if not current or not payload.get("jti") or not hmac.compare_digest(
            str(current), str(payload.get("jti"))):
        return None, "other_device"
    return {"role": "user", "email": payload.get("email") or sub.get("email") or "",
            "plan": sub.get("plan") or "Premium",
            "lifetime": bool(sub.get("lifetime")),
            "expires_ts": sub.get("expires_ts"),
            "days_left": sub.get("days_left"),
            "price_rs": sub.get("price_rs"), "note": sub.get("note") or "",
            "jti": jti, "method": "google"}, "active"

def lock_session_jti(jti):
    if not jti:
        return
    jti_hash = hashlib.sha256(("CHK-session-v1" + str(jti)).encode()).hexdigest()
    with _subscriptions_lock:
        store = _load_subscriptions()
        locked = store.setdefault("locked_sessions", [])
        if jti_hash not in locked:
            locked.append(jti_hash)
        store["locked_sessions"] = locked[-2000:]
        _save_subscriptions(store)

def renew_session(session):
    """Sliding renewal: fresh signed token for the same device
    session (same jti, so member single-device rule is unchanged).
    Custom members stay capped at their subscription expiry;
    Lifetime members and admins slide forward on every check."""
    cap = None if session.get("lifetime") else session.get("expires_ts")
    token, _payload = issue_session(
        session.get("role"), session.get("email"), session.get("plan"),
        session.get("method") or "google", session.get("jti") or "", cap)
    return token

def access_error(state, email=""):
    if state == "expired":
        msg = "Access for this Gmail has expired, so the website is closed. Contact the Admin on WhatsApp at 03704984676, or log in with another added Gmail."
    elif state == "removed":
        msg = "The Admin removed access for this Gmail, so the website is closed. Contact the Admin on WhatsApp at 03704984676, or log in with another added Gmail."
    elif state == "other_device":
        msg = "This Gmail was logged in on another device, so this device has been logged out. A member can use the website on only one device."
    elif state == "reopen_locked":
        msg = "The website is locked. Enter the reopen password only; you do not need to log in with Gmail again."
    elif state == "logged_out":
        msg = "You have logged out, so access is closed. Please log in again with your added Gmail."
    elif state == "session_expired":
        msg = "Your login session has ended. Please log in again with your added Gmail."
    else:
        msg = "This Gmail has not been added by the Admin. The website works only with a Gmail added by the Admin. Contact the Admin on WhatsApp at 03704984676, or log in with another added Gmail."
    return {"ok": False, "active": False, "code": state or "not_added",
            "email": email, "error": msg,
            "whatsapp": "03704984676"}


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

    def request_session(self, qs=None):
        auth = self.headers.get("Authorization") or ""
        token = auth[7:].strip() if auth.lower().startswith("bearer ") else ""
        if not token:
            token = self.headers.get("X-CHK-Session") or ""
        if not token and qs:
            token = (qs.get("session") or [""])[0]
        return validate_session(token)

    def require_access(self, qs=None):
        session, state = self.request_session(qs)
        if not session:
            self.send_json(access_error(state), 403)
            return None
        return session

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
        if p.path not in ("/api/auth/google", "/api/auth/admin",
                          "/api/auth/check", "/api/auth/logout",
                          "/api/auth/reopen", "/api/auth/lock",
                          "/api/admin/records",
                          "/api/admin/records/clear",
                          "/api/admin/records/remove",
                          "/api/subscription/check",
                          "/api/admin/subscriptions",
                          "/api/admin/subscriptions/add",
                          "/api/admin/subscriptions/extend",
                          "/api/admin/subscriptions/remove",
                          "/api/admin/admins", "/api/admin/admins/add",
                          "/api/admin/admins/remove", "/api/admin/admins/limit"):
            self.send_json({"error": "Method not allowed"}, 405); return
        bucket = ("auth" if p.path.startswith("/api/auth/") else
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
            if p.path == "/api/auth/logout":
                # Verify signature, then revoke only this device
                # session (jti hash stored, never the token itself).
                try:
                    _b, _sig = str(body.get("session") or "").split(".", 1)
                    _expected = _b64e(hmac.new(
                        SESSION_SECRET, _b.encode(), hashlib.sha256).digest())
                    if hmac.compare_digest(_sig, _expected):
                        _pl = json.loads(_b64d(_b).decode())
                        with _subscriptions_lock:
                            store = _load_subscriptions()
                            if _pl.get("role") == "user":
                                cur = (store.get("member_sessions") or {}).get(
                                    _pl.get("email_hash") or "")
                                if cur and hmac.compare_digest(
                                        str(cur), str(_pl.get("jti") or "")):
                                    store["member_sessions"].pop(
                                        _pl.get("email_hash"), None)
                            if _pl.get("jti"):
                                jti_hash = hashlib.sha256(
                                    ("CHK-session-v1" + str(_pl["jti"])).encode()
                                ).hexdigest()
                                revoked = store.setdefault("revoked_sessions", [])
                                if jti_hash not in revoked:
                                    revoked.append(jti_hash)
                                store["revoked_sessions"] = revoked[-2000:]
                                store["locked_sessions"] = [
                                    r for r in (store.get("locked_sessions") or [])
                                    if not hmac.compare_digest(jti_hash, r)]
                            _save_subscriptions(store)
                except Exception:
                    pass
                self.send_json({"ok": True}); return
            if p.path == "/api/auth/lock":
                # Refresh/reopen lock (sendBeacon on pagehide): this
                # device session now needs the reopen password.
                try:
                    _b, _sig = str(body.get("session") or "").split(".", 1)
                    _expected = _b64e(hmac.new(
                        SESSION_SECRET, _b.encode(), hashlib.sha256).digest())
                    if hmac.compare_digest(_sig, _expected):
                        _pl = json.loads(_b64d(_b).decode())
                        if _pl.get("jti"):
                            jti_hash = hashlib.sha256(
                                ("CHK-session-v1" + str(_pl["jti"])).encode()
                            ).hexdigest()
                            with _subscriptions_lock:
                                store = _load_subscriptions()
                                locked = store.setdefault("locked_sessions", [])
                                if jti_hash not in locked:
                                    locked.append(jti_hash)
                                store["locked_sessions"] = locked[-2000:]
                                _save_subscriptions(store)
                except Exception:
                    pass
                self.send_json({"ok": True, "locked": True}); return
            if p.path == "/api/auth/reopen":
                # Refresh/reopen unlock: reopen password + saved
                # valid Gmail session on THIS device. Password alone
                # (new device / no saved session) never opens CHK,
                # and expiry/removal/other-device blocks it too.
                pw_hash = hashlib.sha256(
                    (CHK_REOPEN_SALT + str(body.get("password") or "")).encode()
                ).hexdigest()
                if not hmac.compare_digest(pw_hash, CHK_REOPEN_HASH):
                    self.send_json({"ok": False, "active": False,
                                    "code": "wrong_reopen_password",
                                    "error": "Wrong password. The website will stay locked. Please enter the correct reopen password."}, 401); return
                session, state = validate_session(
                    body.get("session") or "", allow_locked=True)
                if not session:
                    self.send_json(access_error(state), 403); return
                if session.get("jti"):
                    jti_hash = hashlib.sha256(
                        ("CHK-session-v1" + str(session["jti"])).encode()
                    ).hexdigest()
                    with _subscriptions_lock:
                        store = _load_subscriptions()
                        store["locked_sessions"] = [
                            r for r in (store.get("locked_sessions") or [])
                            if not hmac.compare_digest(jti_hash, r)]
                        _save_subscriptions(store)
                renewed = renew_session(session)
                session.pop("jti", None)
                session.update({"ok": True, "active": True,
                                "session": renewed, "persistent": True})
                self.send_json(session); return
            if p.path == "/api/auth/check":
                token = body.get("session") or ""
                if not token:
                    auth = self.headers.get("Authorization") or ""
                    token = auth[7:].strip() if auth.lower().startswith("bearer ") else ""
                session, state = validate_session(token)
                if not session:
                    self.send_json(access_error(state), 403); return
                renewed = renew_session(session)
                session.pop("jti", None)
                session.update({"ok": True, "active": True,
                                "session": renewed, "persistent": True})
                self.send_json(session); return
            if p.path == "/api/auth/admin":
                ok, method, message, _is_main = verify_admin({"password": body.get("password")})
                if not ok:
                    self.send_json({"ok": False, "error": "The admin password is incorrect."}, 401); return
                token, _payload = issue_session("admin", "", "Unlimited", "password")
                lock_session_jti(_payload.get("jti"))  # then common password
                add_login_record({"event": "gate", "role": "admin",
                                  "device": body.get("device")},
                                 self.client_key(), self.headers.get("User-Agent") or "")
                self.send_json({"ok": True, "active": True, "role": "admin",
                                "plan": "Unlimited", "lifetime": True,
                                "expires_ts": None, "days_left": None,
                                "locked": True, "code": "reopen_locked",
                                "session": token}); return
            if p.path == "/api/auth/google":
                email, name = google_userinfo(body.get("google_token"))
                if not email:
                    self.send_json({"ok": False, "active": False,
                                    "error": "Google login could not be verified. Please click Login with Gmail again."}, 401); return
                # Admin already signed in (password/Admin Gmail) may open
                # Google Docs with another Gmail without losing adminship;
                # the login is still recorded for the Admin Board.
                existing, _st = validate_session(body.get("session") or "")
                if existing and existing.get("role") == "admin":
                    add_login_record({"event": "google", "role": "admin",
                                      "account": email, "name": name,
                                      "device": body.get("device")},
                                     self.client_key(), self.headers.get("User-Agent") or "")
                    renewed = renew_session(existing)
                    existing.pop("jti", None)
                    existing.update({"ok": True, "active": True,
                                     "email": existing.get("email") or email,
                                     "name": name, "session": renewed,
                                     "persistent": True})
                    self.send_json(existing); return
                if is_admin_email(email):
                    token, _payload = issue_session("admin", email, "Unlimited", "google")
                    lock_session_jti(_payload.get("jti"))  # then common password
                    add_login_record({"event": "google", "role": "admin",
                                      "account": email, "name": name,
                                      "device": body.get("device")},
                                     self.client_key(), self.headers.get("User-Agent") or "")
                    self.send_json({"ok": True, "active": True, "role": "admin",
                                    "email": email, "name": name,
                                    "plan": "Unlimited", "lifetime": True,
                                    "expires_ts": None, "days_left": None,
                                    "locked": True, "code": "reopen_locked",
                                    "session": token}); return
                sub, state = subscription_for_hash(_email_hash(email), email)
                if state != "active" or not sub:
                    self.send_json(access_error(state, email), 403); return
                jti = uuid.uuid4().hex
                with _subscriptions_lock:
                    store = _load_subscriptions()
                    store.setdefault("member_sessions", {})[_email_hash(email)] = jti
                    _save_subscriptions(store)
                token, _payload = issue_session(
                    "user", email, sub.get("plan"), "google", jti,
                    None if sub.get("lifetime") else sub.get("expires_ts"))
                _already_open = bool(
                    existing and existing.get("role") == "user"
                    and (existing.get("email") or "").lower() == email)
                if not _already_open:
                    lock_session_jti(jti)  # Gmail done, now common password
                add_login_record({"event": "google", "role": "user",
                                  "account": email, "name": name,
                                  "device": body.get("device")},
                                 self.client_key(), self.headers.get("User-Agent") or "")
                self.send_json({"ok": True, "active": True, "role": "user",
                                "email": email, "name": name,
                                "plan": sub.get("plan") or "Premium",
                                "price_rs": sub.get("price_rs"),
                                "lifetime": bool(sub.get("lifetime")),
                                "expires_ts": sub.get("expires_ts"),
                                "days_left": sub.get("days_left"),
                                "locked": not _already_open,
                                "code": "reopen_locked" if not _already_open else "active",
                                "session": token}); return
            if p.path == "/api/subscription/check":
                email, name = google_userinfo(body.get("google_token"))
                if not email:
                    self.send_json({"ok": False, "active": False,
                                    "error": "Google login could not be verified."}, 401); return
                if is_admin_email(email):
                    self.send_json({"ok": True, "active": True, "role": "admin",
                                    "email": email, "name": name,
                                    "plan": "Unlimited", "lifetime": True,
                                    "expires_ts": None, "days_left": None}); return
                sub, state = subscription_for_hash(_email_hash(email), email)
                if state != "active" or not sub:
                    err = access_error(state, email); err["name"] = name
                    self.send_json(err, 403); return
                sub.update({"ok": True, "name": name, "role": "user"})
                self.send_json(sub); return
            if not body.get("session"):
                auth = self.headers.get("Authorization") or ""
                if auth.lower().startswith("bearer "):
                    body["session"] = auth[7:].strip()
            ok, method, message, is_main = verify_admin(body)
            if not ok:
                self.send_json({"ok": False, "error": message}, 401); return
            if p.path == "/api/admin/admins":
                out = list_admins(); out.update({"ok": True, "method": method, "is_main": is_main})
                self.send_json(out); return
            if p.path == "/api/admin/admins/add":
                out, err = add_admin(body)
                if err:
                    self.send_json({"ok": False, "error": err, **list_admins()}, 400); return
                out.update({"ok": True, "method": method, "is_main": is_main})
                self.send_json(out); return
            if p.path == "/api/admin/admins/remove":
                out, err = remove_admin(body)
                if err:
                    self.send_json({"ok": False, "error": err, **list_admins()}, 400); return
                out.update({"ok": True, "method": method, "is_main": is_main})
                self.send_json(out); return
            if p.path == "/api/admin/admins/limit":
                if not is_main:
                    self.send_json({"ok": False,
                                    "error": "Only the main admin can increase the admin limit. An added admin cannot change the limit.",
                                    **list_admins()}, 403); return
                out, err = set_admin_limit(body)
                if err:
                    self.send_json({"ok": False, "error": err, **list_admins()}, 400); return
                out.update({"ok": True, "method": method, "is_main": is_main})
                self.send_json(out); return
            if p.path == "/api/admin/subscriptions":
                self.send_json({"ok": True, "method": method,
                                "subscriptions": list_subscriptions()}); return
            if p.path in ("/api/admin/subscriptions/add",
                          "/api/admin/subscriptions/extend"):
                sub, err = add_subscription(body)
                if not sub:
                    self.send_json({"ok": False, "error": err}, 400); return
                self.send_json({"ok": True, "method": method,
                                "subscription": sub,
                                "subscriptions": list_subscriptions()}); return
            if p.path == "/api/admin/subscriptions/remove":
                removed, err = remove_subscription(body)
                if err:
                    self.send_json({"ok": False, "error": err,
                                    "subscriptions": list_subscriptions()}, 400); return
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
                                    "error": "Select an account to remove."}, 400); return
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
                                "docsLogin": bool(GOOGLE_CLIENT_ID),
                                "gmailLogin": bool(GOOGLE_CLIENT_ID),
                                "adminLogin": True,
                                "whatsapp": "03704984676"}); return
            if p.path == "/api/gdoc":
                if not self.require_access(qs): return
                url = (qs.get("url") or [""])[0]
                links, err = google_doc_links(url)
                if links is None:
                    self.send_json({"ok": False, "error": err}, 400); return
                self.send_json({"ok": True, "title": "Google Doc",
                                "count": len(links), "links": links}); return
            if p.path == "/api/info":
                if not self.require_access(qs): return
                url = (qs.get("url") or [""])[0]
                if not valid_url(url):
                    self.send_json({"error": "Invalid link"}, 400); return
                self.send_json(public_info(get_full(url))); return
            if p.path == "/api/download":
                if not self.require_access(qs): return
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
