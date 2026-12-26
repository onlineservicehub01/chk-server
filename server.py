#!/usr/bin/env python3
"""CHK - Fast Multi-Platform Downloader (new website server).

Fresh server for the new CHK website. Design goals:
- Only a Gmail added by an Admin can run the website (server-enforced).
- First login on a device: Gmail (or Admin password) + common password.
  Refresh / reopen / auto-refresh: common password only.
  After logout: Gmail + password again.
- Fast downloads: yt-dlp extraction cached and shared, media streamed
  straight through, split video+audio muxed with an ffmpeg pipe.
- Security: SSRF checks on every outbound URL (including redirects and
  media URLs), rate limits, security headers, clean error messages.

Storage note: members / admins / login records live in one JSON file.
On free hosting the filesystem is ephemeral, so admin-added rows and
records can reset on redeploy/restart. The two main Admin Gmails are
seeded by salted hash and always survive. Set CHK_SESSION_SECRET so
saved device logins also survive restarts.
"""
import base64
import collections
import gzip
import hashlib
import hmac
import ipaddress
import json
import os
import re
import secrets
import socket
import subprocess
import tempfile
import threading
import time
import urllib.error
import urllib.request
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, quote, urlparse

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "8080"))
GOOGLE_CLIENT_ID = os.environ.get("GOOGLE_CLIENT_ID", "").strip()
GOOGLE_PICKER_API_KEY = os.environ.get("GOOGLE_PICKER_API_KEY", "").strip()
ADMIN_EMAILS_ENV = [e.strip().lower() for e in
                    os.environ.get("ADMIN_EMAILS", "").split(",") if e.strip()]

# --- Access seeds (salted hashes only; plain values never in code) ---
MAIN_ADMIN_HASHES = {
    "6f056df9b25785f1923d89cee5cb98fe27e0c3e875ecd480531bf9769bcfaa90",
    "a7c8d99e915b3f3ceb90f68eb1edff9bf203b5857348066bf09702b52e257f75",
}
ADMIN_PW_SALT = os.environ.get("CHK_ADMIN_SALT", "CHK-FullAdmin-v1")
ADMIN_PW_HASH = os.environ.get(
    "CHK_ADMIN_HASH",
    "f3d6e3843417eb55658158fa311bd2333d2e1ced8cb1c4142ab897fb9fe8e407")
REOPEN_SALT = os.environ.get("CHK_REOPEN_SALT", "CHK-Reopen-v1")
REOPEN_HASH = os.environ.get(
    "CHK_REOPEN_HASH",
    "aeb0aaeea73430d72398517bbd74d19f67c242ed0daad6de819e9ad8fac78983")
SESSION_SECRET = (os.environ.get("CHK_SESSION_SECRET") or secrets.token_hex(32)).encode()
SESSION_TTL = 400 * 24 * 3600
DEFAULT_ADMIN_LIMIT = 100
RECORDS_MAX = 1000
RECORDS_KEEP_DAYS = 90

DATA_FILE = os.environ.get("CHK_DATA_FILE") or os.path.join(
    tempfile.gettempdir(), "chk-new-data.json")
# Permanent storage: set DATABASE_URL (Postgres, e.g. a free Neon/Supabase
# database) in the host environment. The URL/secret is never in code.
# Members, Admins, Admin limit, device sessions and login records then
# survive redeploy/restart. Without DATABASE_URL the local JSON file is
# used as fallback (ephemeral on free hosting).
DATABASE_URL = os.environ.get("DATABASE_URL", "").strip()
_data_lock = threading.Lock()
_db_ready = False


def _db_conn():
    import psycopg
    return psycopg.connect(DATABASE_URL, connect_timeout=10)


def _db_init(conn):
    global _db_ready
    if _db_ready:
        return
    with conn.cursor() as cur:
        cur.execute("CREATE TABLE IF NOT EXISTS chk_state "
                    "(id INTEGER PRIMARY KEY, data JSONB NOT NULL)")
        cur.execute("INSERT INTO chk_state (id, data) VALUES (1, '{}'::jsonb) "
                    "ON CONFLICT (id) DO NOTHING")
    conn.commit()
    _db_ready = True


def _defaults(data):
    data.setdefault("members", {})
    data.setdefault("admins", {})
    data.setdefault("admin_limit", DEFAULT_ADMIN_LIMIT)
    data.setdefault("records", [])
    data.setdefault("revoked", {})
    data.setdefault("locked", {})
    return data


def _load_data():
    if DATABASE_URL:
        try:
            with _db_conn() as conn:
                _db_init(conn)
                with conn.cursor() as cur:
                    cur.execute("SELECT data FROM chk_state WHERE id = 1")
                    row = cur.fetchone()
                return _defaults(row[0] if row and isinstance(row[0], dict) else {})
        except Exception:
            pass  # fall through to local file so CHK keeps running
    try:
        with open(DATA_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
    except Exception:
        data = {}
    return _defaults(data)


def _save_data(data):
    if DATABASE_URL:
        try:
            with _db_conn() as conn:
                _db_init(conn)
                with conn.cursor() as cur:
                    cur.execute("UPDATE chk_state SET data = %s::jsonb WHERE id = 1",
                                (json.dumps(data),))
                conn.commit()
                return
        except Exception:
            pass  # fall through to local file
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh)
    os.replace(tmp, DATA_FILE)


def data_update(fn):
    with _data_lock:
        data = _load_data()
        result = fn(data)
        _save_data(data)
        return result


def data_read(fn):
    with _data_lock:
        return fn(_load_data())


# --- Rate limits / concurrency ---
RATE_LIMITS = {"api": (180, 60), "download": (40, 60), "auth": (60, 60),
               "admin": (300, 60)}
_rate = collections.defaultdict(list)
_rate_lock = threading.Lock()
_download_sem = threading.BoundedSemaphore(8)


def rate_ok(bucket, ip):
    limit, window = RATE_LIMITS[bucket]
    now = time.time()
    with _rate_lock:
        hits = [t for t in _rate[(bucket, ip)] if now - t < window]
        if len(hits) >= limit:
            _rate[(bucket, ip)] = hits
            return False
        hits.append(now)
        _rate[(bucket, ip)] = hits
        return True


# --- SSRF-safe URL validation ---
BLOCKED_HOSTS = {"localhost", "metadata.google.internal", "instance-data"}


def validate_public_url(url):
    """Return the URL if it is a public http(s) URL, else raise ValueError."""
    if not url or len(url) > 2048:
        raise ValueError("Invalid link.")
    parsed = urlparse(url.strip())
    if parsed.scheme not in ("http", "https"):
        raise ValueError("Only http and https links are supported.")
    if parsed.username or parsed.password:
        raise ValueError("Links with embedded credentials are not supported.")
    host = (parsed.hostname or "").lower()
    if not host or host in BLOCKED_HOSTS or host.endswith(".local"):
        raise ValueError("This link cannot be opened.")
    if parsed.port and parsed.port not in (80, 443):
        raise ValueError("This link cannot be opened.")
    try:
        infos = socket.getaddrinfo(host, parsed.port or (443 if parsed.scheme == "https" else 80),
                                   proto=socket.IPPROTO_TCP)
    except Exception:
        raise ValueError("This link cannot be reached.")
    for info in infos:
        ip = ipaddress.ip_address(info[4][0])
        if (ip.is_private or ip.is_loopback or ip.is_link_local or
                ip.is_multicast or ip.is_reserved or ip.is_unspecified):
            raise ValueError("This link cannot be opened.")
    return url.strip()


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def open_public(url, headers=None, timeout=30, max_redirects=5):
    """Open a public URL, re-validating every redirect hop."""
    current = validate_public_url(url)
    opener = urllib.request.build_opener(_NoRedirect)
    for _ in range(max_redirects + 1):
        req = urllib.request.Request(current, headers={
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) CHK",
            **(headers or {})})
        try:
            return opener.open(req, timeout=timeout)
        except urllib.error.HTTPError as err:
            if err.code in (301, 302, 303, 307, 308):
                location = err.headers.get("Location")
                if not location:
                    raise
                from urllib.parse import urljoin
                current = validate_public_url(urljoin(current, location))
                continue
            raise
    raise ValueError("Too many redirects.")


# --- Sessions ---
def _b64e(raw):
    return base64.urlsafe_b64encode(raw).rstrip(b"=").decode()


def _b64d(text):
    return base64.urlsafe_b64decode(text + "=" * (-len(text) % 4))


def make_token(payload):
    body = _b64e(json.dumps(payload, separators=(",", ":")).encode())
    sig = _b64e(hmac.new(SESSION_SECRET, body.encode(), hashlib.sha256).digest())
    return body + "." + sig


def read_token(token):
    try:
        body, sig = token.split(".", 1)
        expected = _b64e(hmac.new(SESSION_SECRET, body.encode(), hashlib.sha256).digest())
        if not hmac.compare_digest(sig, expected):
            return None
        payload = json.loads(_b64d(body))
        if payload.get("exp", 0) < time.time():
            return None
        return payload
    except Exception:
        return None


def email_hash(email):
    return hashlib.sha256(("CHK-admin-v1" + email.strip().lower()).encode()).hexdigest()


def is_main_admin(email):
    if not email:
        return False
    email = email.strip().lower()
    if email in ADMIN_EMAILS_ENV:
        return True
    digest = email_hash(email)
    return any(hmac.compare_digest(digest, h) for h in MAIN_ADMIN_HASHES)


def access_for_email(email):
    """Return (role, member_row) or (None, None). Role: admin/member."""
    email = (email or "").strip().lower()
    if is_main_admin(email):
        return "admin", {"main": True, "plan": "Unlimited", "expires": None}
    def lookup(data):
        if email in data["admins"]:
            return "admin", {"plan": "Unlimited", "expires": None,
                             "added": data["admins"][email].get("added")}
        row = data["members"].get(email)
        if row:
            return "member", row
        return None, None
    return data_read(lookup)


def member_active(row):
    if not row:
        return False
    expires = row.get("expires")
    return expires is None or expires > time.time()


# Structured limits matching the PLANS feature lists below. None means
# unlimited for Unlimited, or not part of that plan (Free clips).
PLAN_LIMITS = {
    "Free": {"videos_per_day": 5, "profiles": 1, "quality": "Up to 720p",
             "clips_per_video": None, "unlimited": False},
    "Basic": {"videos_per_day": 50, "profiles": 5, "quality": "Up to 1080p",
              "clips_per_video": 2, "unlimited": False},
    "Premium": {"videos_per_day": 500, "profiles": 25,
                "quality": "Best quality", "clips_per_video": 10,
                "unlimited": False},
    "Unlimited": {"videos_per_day": None, "profiles": None,
                  "quality": "Best quality", "clips_per_video": None,
                  "unlimited": True},
}


def plan_status(role, row):
    """The signed-in user's OWN plan status only: plan, amount paid as
    entered by the Admin, start/expiry, remaining seconds from server
    time, and plan limits. Never includes any other member's data."""
    row = row or {}
    plan = row.get("plan") or ("Unlimited" if role == "admin" else "")
    expires = row.get("expires")
    now = int(time.time())
    known = next((p for p in PLANS if p["name"].lower() == plan.lower()), None)
    return {
        "plan": plan,
        "role": role,
        "amount_paid": str(row.get("price") or "") if role == "member" else "",
        "added": row.get("added"),
        "expires": expires,
        "lifetime": expires is None,
        "server_time": now,
        "remaining_seconds": (None if expires is None
                              else max(0, int(expires) - now)),
        "limits": PLAN_LIMITS.get(known["name"]) if known else None,
        "features": known["features"] if known else [],
    }


def session_state(payload):
    """Validate a session payload against current access. Returns
    (ok, error_message, info_dict)."""
    if not payload:
        return False, "Please log in first.", {}
    jti = payload.get("jti", "")
    def check(data):
        if jti in data["revoked"]:
            return "revoked"
        return "locked" if jti in data["locked"] else "open"
    state = data_read(check)
    if state == "revoked":
        return False, "You have been logged out. Please log in again.", {}
    role = payload.get("role")
    email = payload.get("email", "")
    info = {"role": role, "email": email, "name": payload.get("name", ""),
            "main_admin": bool(payload.get("main")), "plan": payload.get("plan", ""),
            "expires": payload.get("expires"), "locked": state == "locked"
            or not payload.get("unlocked")}
    if role == "admin" and payload.get("via") == "password":
        info["plan_status"] = plan_status("admin", {"plan": "Unlimited",
                                                    "expires": None})
        return True, "", info
    current_role, row = access_for_email(email)
    if current_role is None:
        return False, ("Your Gmail is not added. If you have not purchased a plan, "
                       "please contact us on WhatsApp."), info
    if current_role != role:
        return False, "Your access has changed. Please log in again.", info
    info["plan"] = (row or {}).get("plan", info["plan"])
    info["expires"] = (row or {}).get("expires")
    info["plan_status"] = plan_status(role, row)
    if role == "member":
        if not member_active(row):
            return False, ("Your plan has expired. Please contact us on WhatsApp "
                           "to renew."), info
        if row.get("device_jti") and row["device_jti"] != jti:
            return False, ("This Gmail was logged in on another device, so this "
                           "device has been logged out."), info
        info["plan"] = row.get("plan", "")
        info["expires"] = row.get("expires")
    return True, "", info


def new_session(email, name, role, via, main=False, plan="", expires=None):
    payload = {"email": email, "name": name, "role": role, "via": via,
               "main": main, "plan": plan, "expires": expires,
               "jti": uuid.uuid4().hex, "iat": int(time.time()),
               "exp": int(time.time()) + SESSION_TTL, "unlocked": False}
    return payload, make_token(payload)


def renew_token(payload):
    payload = dict(payload)
    payload["exp"] = int(time.time()) + SESSION_TTL
    return make_token(payload)


# --- Login records (privacy-safe) ---
def record_login(event, role, name, email, user_agent, ip):
    ua = user_agent or ""
    device = "Mobile" if re.search(r"Mobi|Android|iPhone", ua) else (
        "Tablet" if re.search(r"Tablet|iPad", ua) else "Computer")
    browser = ("Edge" if "Edg/" in ua else "Chrome" if "Chrome/" in ua else
               "Firefox" if "Firefox/" in ua else "Safari" if "Safari/" in ua else "Browser")
    system = ("Android" if "Android" in ua else "iOS" if re.search(r"iPhone|iPad", ua)
              else "Windows" if "Windows" in ua else "macOS" if "Mac OS" in ua
              else "Linux" if "Linux" in ua else "Unknown")
    entry = {"id": uuid.uuid4().hex, "time": int(time.time()), "event": event,
             "role": role, "name": name or "", "email": email or "",
             "device": device, "browser": browser, "os": system,
             "ip_hash": hashlib.sha256(
                 ("CHK-ip-v1" + (ip or "")).encode()).hexdigest()[:16]}
    def add(data):
        cutoff = time.time() - RECORDS_KEEP_DAYS * 86400
        data["records"] = [r for r in data["records"] if r["time"] > cutoff]
        data["records"].append(entry)
        data["records"] = data["records"][-RECORDS_MAX:]
    data_update(add)


# --- Google sign-in verification ---
def verify_google_credential(credential):
    """Verify a Google ID token with Google. Returns (email, name)."""
    if not GOOGLE_CLIENT_ID:
        raise ValueError("Gmail login is not configured yet. "
                         "Please contact us on WhatsApp.")
    url = "https://oauth2.googleapis.com/tokeninfo?id_token=" + quote(credential)
    with urllib.request.urlopen(url, timeout=15) as resp:
        info = json.loads(resp.read().decode("utf-8"))
    if info.get("aud") != GOOGLE_CLIENT_ID:
        raise ValueError("Gmail login could not be verified. Please try again.")
    if str(info.get("email_verified")).lower() != "true" or not info.get("email"):
        raise ValueError("Please use a verified Gmail account.")
    return info["email"].strip().lower(), info.get("name", "")


# --- Download engine ---
try:
    import yt_dlp
except Exception:  # pragma: no cover
    yt_dlp = None
try:
    from curl_cffi import requests as _curl_requests
except Exception:  # pragma: no cover - optional browser-TLS client
    _curl_requests = None

_extract_cache = {}
_extract_lock = threading.Lock()
_inflight = {}


def is_tiktok_url(url):
    host = (urlparse(url or "").hostname or "").lower()
    return host == "tiktok.com" or host.endswith(".tiktok.com")


def tiktok_headers(headers=None, page_url=None):
    """Headers TikTok's CDN expects on media requests."""
    merged = dict(headers or {})
    merged.setdefault(
        "User-Agent",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36")
    merged["Referer"] = page_url or merged.get("Referer") or "https://www.tiktok.com/"
    merged.setdefault("Accept", "*/*")
    merged.setdefault("Accept-Language", "en-us,en;q=0.5")
    return merged


def extract_info(url, force=False, impersonate=False):
    """One cached yt-dlp extraction per link (30 minutes, singleflight)."""
    url = validate_public_url(url)
    now = time.time()
    with _extract_lock:
        if force:
            _extract_cache.pop(url, None)
        hit = _extract_cache.get(url)
        if hit and now - hit[0] < 1800 and not force:
            return hit[1]
        event = _inflight.get(url)
        if event is None:
            event = threading.Event()
            _inflight[url] = event
            owner = True
        else:
            owner = False
    if not owner:
        event.wait(120)
        with _extract_lock:
            hit = _extract_cache.get(url)
            if hit:
                return hit[1]
        raise ValueError("This link could not be loaded. Please try again.")
    try:
        if yt_dlp is None:
            raise ValueError("The download engine is not available right now.")
        opts = {"quiet": True, "no_warnings": True, "skip_download": True,
                "noplaylist": True, "socket_timeout": 30,
                "extractor_retries": 2}
        if impersonate and _curl_requests is not None:
            try:
                opts["impersonate"] = \
                    yt_dlp.networking.impersonate.ImpersonateTarget.from_str("chrome")
            except Exception:
                pass
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(url, download=False)
        if info and info.get("_type") == "playlist" and info.get("entries"):
            entries = [e for e in info["entries"] if e]
            if entries:
                info = entries[0]
        if not info:
            raise ValueError("No downloadable media was found at this link.")
        info["_chk_extracted_at"] = time.time()
        with _extract_lock:
            _extract_cache[url] = (time.time(), info)
        return info
    except ValueError:
        raise
    except Exception:
        if is_tiktok_url(url) and not impersonate and _curl_requests is not None:
            return extract_info(url, force=True, impersonate=True)
        raise ValueError("This link could not be loaded. It may be private, "
                         "removed, or the platform is blocking the server.")
    finally:
        with _extract_lock:
            _inflight.pop(url, None)
        event.set()


_resolver_cache = {}
_resolver_lock = threading.Lock()
_resolver_last = [0.0]
_TIKTOK_MEDIA_SUFFIXES = (".tiktokcdn-us.com", ".tiktokcdn.com",
                          ".tiktok.com", ".tiktokv.com", ".muscdn.com")


def _allowed_tiktok_media(url):
    host = (urlparse(url or "").hostname or "").lower()
    return bool(host) and any(host == suf[1:] or host.endswith(suf)
                              for suf in _TIKTOK_MEDIA_SUFFIXES)


def tikwm_resolve(url):
    """Resolve a TikTok link through the public tikwm resolver.

    Fallback only: TikTok's own CDN rejects the signed format URLs
    yt-dlp returns when they are fetched from many server IPs (403 on
    every format, even with browser TLS impersonation), while the
    resolver returns differently-signed no-watermark / HD media URLs
    that stream normally. Results are cached and requests are spaced
    out so batch downloads do not hammer the resolver.
    """
    now = time.time()
    with _resolver_lock:
        hit = _resolver_cache.get(url)
        if hit and now - hit[0] < 1800:
            return hit[1]
        wait = _resolver_last[0] + 0.35 - now
        if wait > 0:
            time.sleep(wait)
        _resolver_last[0] = time.time()
    payload = None
    if _curl_requests is not None:
        try:
            resp = _curl_requests.post(
                "https://www.tikwm.com/api/",
                data={"url": url, "hd": "1"},
                impersonate="chrome", timeout=25)
            if resp.status_code == 200:
                payload = resp.json()
        except Exception:
            payload = None
    if not payload or payload.get("code") != 0:
        from urllib.parse import urlencode
        for attempt in range(3):
            try:
                req = urllib.request.Request(
                    "https://www.tikwm.com/api/",
                    data=urlencode({"url": url, "hd": "1"}).encode(),
                    headers={"User-Agent": tiktok_headers()["User-Agent"],
                             "Content-Type": "application/x-www-form-urlencoded",
                             "Accept-Encoding": "identity",
                             "Referer": "https://www.tikwm.com/"})
                with urllib.request.urlopen(req, timeout=25) as resp:
                    payload = json.loads(resp.read().decode("utf-8"))
                if payload.get("code") == 0:
                    break
            except Exception:
                payload = None
            time.sleep(0.6 * (attempt + 1))
    data = (payload or {}).get("data") or {}
    if (payload or {}).get("code") != 0 or not (
            data.get("play") or data.get("hdplay") or data.get("images")
            or data.get("cover") or data.get("music")):
        raise ValueError("The platform is blocking this download right "
                         "now. Please try again in a moment or choose "
                         "another quality.")
    with _resolver_lock:
        _resolver_cache[url] = (time.time(), data)
    return data


def _height_for_size(info, size, fallback=None):
    """Match a resolver file size to a known format to report the
    actual height honestly."""
    if size:
        for fmt in (info or {}).get("formats") or []:
            if _fmt_size(fmt) == size and fmt.get("height"):
                return fmt["height"]
    return fallback


def extract_profile_links(url, limit=200):
    """List video links from a profile/channel/playlist page (flat)."""
    url = validate_public_url(url)
    if yt_dlp is None:
        raise ValueError("The download engine is not available right now.")
    opts = {"quiet": True, "no_warnings": True, "skip_download": True,
            "extract_flat": "in_playlist", "playlistend": limit,
            "socket_timeout": 30}
    try:
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(url, download=False)
    except Exception:
        raise ValueError("This profile could not be loaded. Please check the link.")
    links = []
    for entry in (info or {}).get("entries") or []:
        if not entry:
            continue
        link = entry.get("url") or entry.get("webpage_url")
        if link and link.startswith("http"):
            links.append({"url": link, "title": entry.get("title") or ""})
        elif entry.get("id") and "youtube" in url:
            links.append({"url": "https://www.youtube.com/watch?v=" + entry["id"],
                          "title": entry.get("title") or ""})
    if not links and info and info.get("webpage_url"):
        links = [{"url": info["webpage_url"], "title": info.get("title") or ""}]
    return {"title": (info or {}).get("title") or "",
            "uploader": (info or {}).get("uploader") or "",
            "links": links[:limit]}


def public_info(info):
    formats = []
    seen = set()
    for fmt in info.get("formats") or []:
        height = fmt.get("height")
        if height and fmt.get("vcodec") not in (None, "none"):
            key = height
            if key not in seen:
                seen.add(key)
                formats.append({"height": height,
                                "filesize": fmt.get("filesize") or fmt.get("filesize_approx")})
    formats.sort(key=lambda f: -f["height"])
    subs = sorted(set(list((info.get("subtitles") or {}).keys()) +
                      list((info.get("automatic_captions") or {}).keys())))
    return {"title": info.get("title") or "CHK Download",
            "author": info.get("uploader") or info.get("channel") or "",
            "description": (info.get("description") or "")[:10000],
            "thumbnail": info.get("thumbnail") or "",
            "duration": info.get("duration"),
            "platform": info.get("extractor_key") or "",
            "formats": formats, "caption_languages": subs[:40]}


def _fmt_size(fmt):
    return fmt.get("filesize") or fmt.get("filesize_approx") or 0


def choose_streams(info, quality):
    """Pick (video_fmt, audio_fmt) or (progressive_fmt, None)."""
    cap = {"best": 100000, "17280": 17280, "8640": 8640, "4320": 4320,
           "2160": 2160, "1080": 1080, "720": 720,
           "480": 480, "360": 360, "144": 144}.get(str(quality), 100000)
    formats = [f for f in (info.get("formats") or []) if f.get("url")]
    progressive = [f for f in formats
                   if f.get("vcodec") not in (None, "none")
                   and f.get("acodec") not in (None, "none")
                   and (f.get("height") or 0) <= cap]
    videos = [f for f in formats
              if f.get("vcodec") not in (None, "none")
              and f.get("acodec") in (None, "none")
              and (f.get("height") or 0) <= cap]
    audios = [f for f in formats
              if f.get("acodec") not in (None, "none")
              and f.get("vcodec") in (None, "none")]
    def vkey(f):
        return ((f.get("height") or 0), f.get("tbr") or 0)
    if (info.get("extractor_key") or "").lower() == "tiktok":
        # Progressive TikTok formats already include audio; prefer them
        # over split h265+audio muxing, and never pick the watermarked
        # "download" format.
        pool = [f for f in progressive
                if f.get("format_id") not in ("download", "wm")]
        if pool:
            return max(pool, key=lambda f: (
                (f.get("height") or 0),
                1 if str(f.get("vcodec") or "").startswith(("h264", "avc")) else 0,
                f.get("tbr") or 0)), None
    if videos and audios:
        best_v = max(videos, key=vkey)
        best_prog = max(progressive, key=vkey) if progressive else None
        # Prefer split streams when they give clearly better height.
        if not best_prog or (best_v.get("height") or 0) > (best_prog.get("height") or 0):
            best_a = max(audios, key=lambda f: f.get("abr") or f.get("tbr") or 0)
            return best_v, best_a
    if progressive:
        return max(progressive, key=vkey), None
    if videos:
        return max(videos, key=vkey), None
    # Nothing at or below the requested quality (e.g. 144p asked, source
    # starts at 240p): take the closest video above it, never audio-only.
    any_video = [f for f in formats if f.get("vcodec") not in (None, "none")]
    if any_video:
        with_audio = [f for f in any_video if f.get("acodec") not in (None, "none")]
        pool = with_audio or any_video
        return min(pool, key=lambda f: ((f.get("height") or 0) or 99999,
                                        -(f.get("tbr") or 0))), None
    if formats:
        return max(formats, key=lambda f: f.get("tbr") or 0), None
    if info.get("url"):
        return {"url": info["url"], "ext": info.get("ext") or "mp4"}, None
    raise ValueError("No downloadable format was found for this link.")


def choose_audio(info):
    formats = [f for f in (info.get("formats") or []) if f.get("url")]
    audios = [f for f in formats if f.get("acodec") not in (None, "none")
              and f.get("vcodec") in (None, "none")]
    if audios:
        return max(audios, key=lambda f: f.get("abr") or f.get("tbr") or 0)
    if formats:
        return max(formats, key=lambda f: f.get("tbr") or 0)
    raise ValueError("No audio format was found for this link.")


def caption_url(info, prefer=("en", "ur"), source_pref="platform"):
    subs = info.get("subtitles") or {}
    auto = info.get("automatic_captions") or {}
    ordered = (auto, subs) if source_pref == "auto" else (subs, auto)
    for source in ordered:
        for lang in list(prefer) + sorted(source.keys()):
            for track in source.get(lang) or []:
                if track.get("url") and track.get("ext") in ("srt", "vtt"):
                    return track["url"], track["ext"], lang
    return None, None, None


def safe_filename(title, ext):
    name = re.sub(r"[\\/:*?\"<>|]+", " ", title or "CHK Download")
    name = re.sub(r"\s+", " ", name).strip()[:90] or "CHK Download"
    return name + "." + ext


def ffmpeg_path():
    import shutil
    found = shutil.which("ffmpeg")
    if found:
        return found
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return None


STATIC_FILES = {
    "/": ("index.html", "text/html; charset=utf-8"),
    "/index.html": ("index.html", "text/html; charset=utf-8"),
    "/manifest.webmanifest": ("manifest.webmanifest", "application/manifest+json"),
    "/sw.js": ("sw.js", "text/javascript; charset=utf-8"),
    "/icon-192.png": ("icon-192.png", "image/png"),
    "/icon-512.png": ("icon-512.png", "image/png"),
    "/icon-maskable-512.png": ("icon-maskable-512.png", "image/png"),
    "/apple-touch-icon.png": ("apple-touch-icon.png", "image/png"),
    "/logo.png": ("chk-logo.png", "image/png"),
    "/chk-logo.png": ("chk-logo.png", "image/png"),
    "/osh-logo.png": ("osh-logo.png", "image/png"),
    "/admin-photo.jpg": ("admin-photo.jpg", "image/jpeg"),
}
_static_cache = {}


def build_id():
    try:
        stamp = os.path.getmtime(os.path.join(ROOT, "index.html"))
    except OSError:
        stamp = 0
    return hashlib.sha256(str(stamp).encode()).hexdigest()[:12]


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "CHK"

    def log_message(self, *args):
        pass

    # ---------- helpers ----------
    def client_ip(self):
        forwarded = self.headers.get("X-Forwarded-For", "")
        if forwarded:
            return forwarded.split(",")[0].strip()
        return self.client_address[0]

    def send_bytes(self, body, content_type, status=200, extra=None):
        self._response_started = True
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.security_headers()
        for key, value in (extra or {}).items():
            self.send_header(key, value)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def send_json(self, obj, status=200):
        self.send_bytes(json.dumps(obj).encode(),
                        "application/json; charset=utf-8", status,
                        {"Cache-Control": "no-store"})

    def security_headers(self):
        # Bearer-token API (no cookies), so a permissive CORS origin is
        # safe and lets the Chrome extension / other clients call it.
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Permissions-Policy",
                         "camera=(), microphone=(), geolocation=(), payment=()")
        self.send_header("Cross-Origin-Opener-Policy", "same-origin-allow-popups")
        self.send_header("Content-Security-Policy",
                         "default-src 'self'; script-src 'self' 'unsafe-inline' "
                         "https://accounts.google.com https://apis.google.com "
                         "https://translate.google.com "
                         "https://translate.googleapis.com; "
                         "style-src 'self' 'unsafe-inline' https://www.gstatic.com "
                         "https://docs.google.com https://apis.google.com; "
                         "img-src 'self' data: blob: https:; media-src 'self' blob:; "
                         "connect-src 'self' https://accounts.google.com "
                         "https://www.googleapis.com https://openidconnect.googleapis.com "
                         "https://translate.googleapis.com; "
                         "frame-src https://accounts.google.com "
                         "https://docs.google.com https://drive.google.com; "
                         "object-src 'none'; frame-ancestors 'none'; base-uri 'self'")
        headers = getattr(self, "headers", None)
        if headers is not None and headers.get("X-Forwarded-Proto") == "https":
            self.send_header("Strict-Transport-Security",
                             "max-age=31536000; includeSubDomains")

    def _consume_body(self):
        """Read the whole request body once, before any response.

        HTTP/1.1 keep-alive: if a handler replies without reading the
        body (e.g. logout/relock POSTs with body "{}"), the leftover
        bytes prefix the next request line on the same connection and
        turn "GET /" into "{}GET /", which BaseHTTPRequestHandler
        rejects with a raw 501 page. Consuming the body up front for
        every request makes that desync impossible.
        """
        if getattr(self, "_raw_body", None) is not None:
            return self._raw_body
        self._raw_body = b""
        if (self.headers.get("Transfer-Encoding") or "").lower() == "chunked":
            # Browsers/fetch never send chunked requests here; close the
            # connection rather than risk stream desync.
            self.close_connection = True
            raise ValueError("Invalid request.")
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except (TypeError, ValueError):
            self.close_connection = True
            raise ValueError("Invalid request.")
        if length < 0:
            self.close_connection = True
            raise ValueError("Invalid request.")
        if length > 3_000_000:
            self.close_connection = True
            raise ValueError("Request is too large.")
        if length:
            self._raw_body = self.rfile.read(length)
        return self._raw_body

    def read_json(self):
        raw = self._consume_body() or b"{}"
        try:
            return json.loads(raw.decode("utf-8") or "{}")
        except Exception:
            raise ValueError("Invalid request.")

    def bearer_payload(self):
        auth = self.headers.get("Authorization", "")
        if auth.startswith("Bearer "):
            return read_token(auth[7:].strip())
        return None

    def require_session(self, admin=False):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            self.send_json({"error": message}, 403)
            return None, None
        if info["locked"]:
            self.send_json({"error": "Please enter the password to open CHK.",
                            "locked": True}, 403)
            return None, None
        if admin and info["role"] != "admin":
            self.send_json({"error": "This section is for Admins only."}, 403)
            return None, None
        return payload, info

    # ---------- routing ----------
    def do_GET(self):
        self.route()

    def do_HEAD(self):
        self.route()

    def do_POST(self):
        self.route()

    def do_OPTIONS(self):
        # Clean CORS preflight answer.
        self._response_started = False
        try:
            self._consume_body()
        except ValueError:
            pass
        self._response_started = True
        self.send_response(204)
        self.send_header("Content-Length", "0")
        self.send_header("Allow", "GET, HEAD, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Methods",
                         "GET, HEAD, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers",
                         "Authorization, Content-Type")
        self.send_header("Access-Control-Max-Age", "86400")
        self.security_headers()
        self.end_headers()

    def _method_not_allowed(self):
        self._response_started = False
        try:
            self._consume_body()
        except ValueError:
            pass
        try:
            self.send_json({"error": "Method not allowed."}, 405)
        except Exception:
            pass

    do_PUT = _method_not_allowed
    do_DELETE = _method_not_allowed
    do_PATCH = _method_not_allowed
    do_TRACE = _method_not_allowed
    do_CONNECT = _method_not_allowed

    def send_error(self, code, message=None, explain=None):
        """Never show the raw Python error page.

        BaseHTTPRequestHandler calls this with 501 for any method
        without a do_<METHOD> handler, including desynced request
        lines like "{}GET". Normalize such a method back to the real
        one and serve it; anything truly unknown gets a clean JSON
        error (or a redirect home for browser navigation).
        """
        command = getattr(self, "command", "") or ""
        if code == 501:
            normalized = re.sub(r"^[^A-Za-z]+", "", command).upper()
            if normalized in ("GET", "HEAD", "POST", "OPTIONS"):
                self.command = normalized
                self._raw_body = None
                if normalized == "OPTIONS":
                    return self.do_OPTIONS()
                return self.route()
        headers = getattr(self, "headers", None)
        accept = ""
        if headers is not None:
            try:
                accept = headers.get("Accept") or ""
            except Exception:
                accept = ""
        status = code if isinstance(code, int) and 400 <= code <= 599 else 400
        if status == 501:
            status = 405
        # Malformed request lines reach here before the HTTP version is
        # parsed; without this the reply would have no status line.
        if not str(getattr(self, "request_version", "")).startswith("HTTP/1."):
            self.request_version = "HTTP/1.1"
            self.close_connection = True
        try:
            if "text/html" in accept and status in (400, 404, 405, 501):
                self._response_started = True
                self.send_response(302)
                self.send_header("Location", "/")
                self.send_header("Content-Length", "0")
                self.security_headers()
                self.end_headers()
                return
            self.send_json(
                {"error": "Invalid request. Please try again."}, status)
        except Exception:
            self.close_connection = True

    def route(self):
        self._response_started = False
        self._raw_body = None
        try:
            # Always consume the request body first so no leftover
            # bytes can desync the next keep-alive request.
            self._consume_body()
            parsed = urlparse(self.path)
            path = parsed.path
            if len(self.path) > 4096:
                return self.send_json({"error": "Invalid request."}, 400)
            if path in STATIC_FILES and self.command in ("GET", "HEAD"):
                return self.serve_static(path)
            if path.startswith("/api/"):
                bucket = "download" if path == "/api/download" else (
                    "auth" if path.startswith("/api/auth") else (
                        "admin" if path.startswith("/api/admin") else "api"))
                if not rate_ok(bucket, self.client_ip()):
                    return self.send_json(
                        {"error": "Too many requests. Please wait a moment."}, 429)
                return self.api(path, parse_qs(parsed.query))
            return self.send_json({"error": "Not found."}, 404)
        except (BrokenPipeError, ConnectionResetError):
            pass
        except ValueError as err:
            try:
                self.send_json({"error": str(err)}, 400)
            except Exception:
                pass
        except Exception:
            try:
                self.send_json({"error": "Something went wrong. Please try again."}, 500)
            except Exception:
                pass

    def serve_static(self, path):
        filename, content_type = STATIC_FILES[path]
        full = os.path.join(ROOT, filename)
        try:
            mtime = os.path.getmtime(full)
        except OSError:
            return self.send_json({"error": "Not found."}, 404)
        cached = _static_cache.get(filename)
        if not cached or cached[0] != mtime:
            with open(full, "rb") as fh:
                raw = fh.read()
            cached = (mtime, raw, gzip.compress(raw, 9))
            _static_cache[filename] = cached
        etag = '"' + hashlib.sha256(cached[1]).hexdigest()[:16] + '"'
        if self.headers.get("If-None-Match") == etag:
            self.send_response(304)
            self.send_header("ETag", etag)
            self.security_headers()
            self.end_headers()
            return
        cache = ("no-cache" if filename in ("index.html", "sw.js")
                 else "public, max-age=604800, immutable")
        extra = {"ETag": etag, "Cache-Control": cache,
                 "Vary": "Accept-Encoding"}
        if "gzip" in (self.headers.get("Accept-Encoding") or ""):
            extra["Content-Encoding"] = "gzip"
            return self.send_bytes(cached[2], content_type, extra=extra)
        return self.send_bytes(cached[1], content_type, extra=extra)

    def api(self, path, query):
        method = self.command
        # Public endpoints
        if path == "/api/health" and method == "GET":
            return self.send_json({"ok": True, "app": "CHK",
                                   "permanent_storage": bool(DATABASE_URL),
                                   "google_configured": bool(GOOGLE_CLIENT_ID)})
        if path == "/api/version" and method == "GET":
            return self.send_json({"build": build_id()})
        if path == "/api/google-config" and method == "GET":
            return self.send_json({"client_id": GOOGLE_CLIENT_ID,
                                   "picker_api_key": GOOGLE_PICKER_API_KEY,
                                   "configured": bool(GOOGLE_CLIENT_ID)})
        # Auth
        if path == "/api/auth/google" and method == "POST":
            return self.auth_google()
        if path == "/api/auth/admin" and method == "POST":
            return self.auth_admin()
        if path == "/api/auth/unlock" and method == "POST":
            return self.auth_unlock()
        if path == "/api/auth/relock" and method == "POST":
            return self.auth_relock()
        if path == "/api/auth/logout" and method == "POST":
            return self.auth_logout()
        if path == "/api/auth/check" and method == "GET":
            return self.auth_check()
        # Work endpoints (unlocked session required)
        if path == "/api/my-plan" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            return self.send_json({"plan_status": info["plan_status"],
                                   "role": info["role"],
                                   "plan": info["plan"],
                                   "expires": info["expires"]})
        if path == "/api/info" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            url = (query.get("url") or [""])[0]
            return self.send_json(public_info(extract_info(url)))
        if path == "/api/profile" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            url = (query.get("url") or [""])[0]
            return self.send_json(extract_profile_links(url))
        if path == "/api/gdoc" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            return self.google_doc((query.get("url") or [""])[0])
        if path == "/api/gsheet" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            return self.google_sheet((query.get("url") or [""])[0])
        if path == "/api/download" and method == "POST":
            payload, info = self.require_session()
            if not payload:
                return
            return self.download(self.read_json())
        if path == "/api/plans" and method == "GET":
            payload, info = self.require_session(admin=True)
            if not payload:
                return
            return self.send_json({"plans": PLANS})
        if path.startswith("/api/admin/"):
            payload, info = self.require_session(admin=True)
            if not payload:
                return
            return self.admin_api(path, payload, info)
        return self.send_json({"error": "Not found."}, 404)

    # ---------- auth endpoints ----------
    def finish_login(self, payload, token, info):
        self.send_json({"token": token, "require_password": True, **info})

    def auth_google(self):
        body = self.read_json()
        credential = str(body.get("credential") or "")
        if not credential:
            raise ValueError("Gmail login could not be verified. Please try again.")
        email, name = verify_google_credential(credential)
        role, row = access_for_email(email)
        if role is None:
            return self.send_json(
                {"error": "Your Gmail is not added. If you have not purchased a "
                          "plan, please contact us on WhatsApp."}, 403)
        if role == "member" and not member_active(row):
            return self.send_json(
                {"error": "Your plan has expired. Please contact us on WhatsApp "
                          "to renew."}, 403)
        main = is_main_admin(email)
        plan = (row or {}).get("plan", "Unlimited" if role == "admin" else "")
        expires = (row or {}).get("expires")
        payload, token = new_session(email, name, role, "gmail", main, plan, expires)
        if role == "member":
            jti = payload["jti"]
            def bind(data):
                if email in data["members"]:
                    data["members"][email]["device_jti"] = jti
            data_update(bind)
        record_login("gmail", role, name, email,
                     self.headers.get("User-Agent", ""), self.client_ip())
        self.finish_login(payload, token,
                          {"role": role, "name": name, "plan": plan,
                           "expires": expires, "main_admin": main,
                           "plan_status": plan_status(role, row)})

    def auth_admin(self):
        body = self.read_json()
        password = str(body.get("password") or "")
        digest = hashlib.sha256((ADMIN_PW_SALT + password).encode()).hexdigest()
        if not hmac.compare_digest(digest, ADMIN_PW_HASH):
            return self.send_json({"error": "Wrong admin password."}, 401)
        payload, token = new_session("", "Admin", "admin", "password",
                                     main=True, plan="Unlimited")
        record_login("admin-password", "admin", "Admin", "",
                     self.headers.get("User-Agent", ""), self.client_ip())
        self.finish_login(payload, token,
                          {"role": "admin", "name": "Admin", "plan": "Unlimited",
                           "expires": None, "main_admin": True,
                           "plan_status": plan_status(
                               "admin", {"plan": "Unlimited",
                                         "expires": None})})

    def auth_unlock(self):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            return self.send_json({"error": message}, 403)
        body = self.read_json()
        digest = hashlib.sha256(
            (REOPEN_SALT + str(body.get("password") or "")).encode()).hexdigest()
        if not hmac.compare_digest(digest, REOPEN_HASH):
            return self.send_json(
                {"error": "Wrong password. Please enter the correct password."}, 401)
        jti = payload["jti"]
        data_update(lambda data: data["locked"].pop(jti, None))
        payload = dict(payload, unlocked=True)
        self.send_json({"token": renew_token(payload), "unlocked": True, **info,
                        "locked": False})

    def auth_relock(self):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            return self.send_json({"error": message}, 403)
        jti = payload["jti"]
        data_update(lambda data: data["locked"].__setitem__(jti, int(time.time())))
        self.send_json({**info, "locked": True})

    def auth_logout(self):
        payload = self.bearer_payload()
        if payload:
            jti = payload.get("jti", "")
            email = payload.get("email", "")
            def revoke(data):
                data["revoked"][jti] = int(time.time())
                data["locked"].pop(jti, None)
                row = data["members"].get(email)
                if row and row.get("device_jti") == jti:
                    row["device_jti"] = None
            data_update(revoke)
        self.send_json({"ok": True})

    def auth_check(self):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            return self.send_json({"error": message}, 403)
        self.send_json({"token": renew_token(payload), **info})

    # ---------- Google Doc / Sheet (public link) ----------
    def _extract_links(self, text):
        found = re.findall(r"https?://[^\s\"'<>\)\]]+", text or "")
        links, seen = [], set()
        for link in found:
            link = link.rstrip(".,;")
            if "docs.google.com" in link or "drive.google.com" in link:
                continue
            if link not in seen:
                seen.add(link)
                links.append(link)
        return links

    def google_doc(self, url):
        match = re.search(r"docs\.google\.com/document/d/([\w-]+)", url or "")
        if not match:
            raise ValueError("Please paste a valid Google Docs link.")
        export = ("https://docs.google.com/document/d/" + match.group(1) +
                  "/export?format=txt")
        try:
            with open_public(export, timeout=30) as resp:
                text = resp.read(5_000_000).decode("utf-8", "replace")
        except Exception:
            raise ValueError("This Doc could not be opened. Make it public "
                             "(\"Anyone with the link\") or log in with Google "
                             "inside CHK to open private Docs.")
        if "<html" in text[:200].lower():
            raise ValueError("This Doc is private. Log in with Google inside CHK "
                             "to open it.")
        self.send_json({"links": self._extract_links(text)})

    def google_sheet(self, url):
        match = re.search(r"docs\.google\.com/spreadsheets/d/([\w-]+)", url or "")
        if not match:
            raise ValueError("Please paste a valid Google Sheets link.")
        export = ("https://docs.google.com/spreadsheets/d/" + match.group(1) +
                  "/export?format=csv")
        try:
            with open_public(export, timeout=30) as resp:
                text = resp.read(5_000_000).decode("utf-8", "replace")
        except Exception:
            raise ValueError("This Sheet could not be opened. Make it public "
                             "(\"Anyone with the link\") or connect Google "
                             "inside CHK.")
        self.send_json({"links": self._extract_links(text)})

    # ---------- Admin Board ----------
    def admin_api(self, path, payload, info):
        method = self.command
        if path == "/api/admin/state" and method == "GET":
            def build(data):
                members = []
                for email, row in sorted(data["members"].items()):
                    members.append({
                        "email": email, "plan": row.get("plan", ""),
                        "added": row.get("added"), "expires": row.get("expires"),
                        "price": row.get("price", ""), "note": row.get("note", ""),
                        "active": member_active(row)})
                admins = [{"email": None, "main": True, "label": "Main Admin 1"},
                          {"email": None, "main": True, "label": "Main Admin 2"}]
                for email, row in sorted(data["admins"].items()):
                    admins.append({"email": email, "main": False,
                                   "added": row.get("added")})
                return {"members": members, "admins": admins,
                        "admin_count": 2 + len(data["admins"]),
                        "admin_limit": data["admin_limit"],
                        "member_count": len(members),
                        "can_change_limit": bool(info["main_admin"])}
            return self.send_json(data_read(build))
        if path == "/api/admin/members" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
                raise ValueError("Please enter a valid Gmail address.")
            if is_main_admin(email):
                raise ValueError("This Gmail is already a Main Admin.")
            expires = self._expiry_from(body)
            def add(data):
                if email in data["admins"]:
                    raise ValueError("This Gmail is already an Admin.")
                data["members"][email] = {
                    "plan": str(body.get("plan") or "Premium")[:40],
                    "added": int(time.time()), "expires": expires,
                    "price": str(body.get("price") or "")[:60],
                    "note": str(body.get("note") or "")[:200],
                    "device_jti": None}
                return {"ok": True, "member_count": len(data["members"])}
            return self.send_json(data_update(add))
        if path == "/api/admin/members/extend" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            def extend(data):
                row = data["members"].get(email)
                if not row:
                    raise ValueError("This member was not found.")
                if body.get("lifetime"):
                    row["expires"] = None
                else:
                    days = self._days_from(body)
                    base = max(row.get("expires") or 0, time.time())
                    row["expires"] = int(base + days * 86400)
                if body.get("plan"):
                    row["plan"] = str(body["plan"])[:40]
                if str(body.get("price") or "").strip():
                    row["price"] = str(body["price"]).strip()[:60]
                if str(body.get("note") or "").strip():
                    row["note"] = str(body["note"]).strip()[:200]
                return {"ok": True, "expires": row["expires"],
                        "price": row.get("price", "")}
            return self.send_json(data_update(extend))
        if path == "/api/admin/members/remove" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            def remove(data):
                if email not in data["members"]:
                    raise ValueError("This member was not found.")
                del data["members"][email]
                return {"ok": True, "member_count": len(data["members"])}
            return self.send_json(data_update(remove))
        if path == "/api/admin/admins" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
                raise ValueError("Please enter a valid Gmail address.")
            if is_main_admin(email):
                raise ValueError("This Gmail is already a Main Admin.")
            def add_admin(data):
                if email in data["admins"]:
                    raise ValueError("This Gmail is already an Admin.")
                if 2 + len(data["admins"]) >= data["admin_limit"]:
                    raise ValueError("The Admin limit is full. A Main Admin can "
                                     "increase the limit first.")
                data["admins"][email] = {"added": int(time.time()),
                                         "added_by": info["email"] or "Admin"}
                data["members"].pop(email, None)
                return {"ok": True, "admin_count": 2 + len(data["admins"]),
                        "admin_limit": data["admin_limit"]}
            return self.send_json(data_update(add_admin))
        if path == "/api/admin/admins/remove" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if is_main_admin(email):
                return self.send_json(
                    {"error": "A Main Admin cannot be removed."}, 403)
            def remove_admin(data):
                if email not in data["admins"]:
                    raise ValueError("This Admin was not found.")
                del data["admins"][email]
                return {"ok": True, "admin_count": 2 + len(data["admins"])}
            return self.send_json(data_update(remove_admin))
        if path == "/api/admin/limit" and method == "POST":
            if not info["main_admin"]:
                return self.send_json(
                    {"error": "Only a Main Admin can change the Admin limit."}, 403)
            body = self.read_json()
            try:
                limit = int(body.get("limit"))
            except Exception:
                raise ValueError("Please enter a valid Admin limit.")
            if limit < 2 or limit > 100000:
                raise ValueError("The Admin limit must be at least 2.")
            def set_limit(data):
                data["admin_limit"] = limit
                return {"ok": True, "admin_limit": limit,
                        "admin_count": 2 + len(data["admins"])}
            return self.send_json(data_update(set_limit))
        if path == "/api/admin/records" and method == "GET":
            def build_records(data):
                records = list(reversed(data["records"]))
                accounts = {}
                for rec in data["records"]:
                    key = rec["email"] or rec["event"]
                    acc = accounts.setdefault(key, {
                        "key": key, "email": rec["email"], "name": rec["name"],
                        "role": rec["role"], "count": 0, "last": 0})
                    acc["count"] += 1
                    acc["last"] = max(acc["last"], rec["time"])
                    if rec["name"]:
                        acc["name"] = rec["name"]
                return {"total": len(records), "records": records[:300],
                        "accounts": sorted(accounts.values(),
                                           key=lambda a: -a["last"])}
            return self.send_json(data_read(build_records))
        if path == "/api/admin/records/remove" and method == "POST":
            body = self.read_json()
            record_id = str(body.get("id") or "")
            key = str(body.get("key") or "")
            def remove_records(data):
                before = len(data["records"])
                if record_id:
                    data["records"] = [r for r in data["records"]
                                       if r["id"] != record_id]
                elif key:
                    data["records"] = [r for r in data["records"]
                                       if (r["email"] or r["event"]) != key]
                else:
                    raise ValueError("Nothing was selected to remove.")
                return {"ok": True, "removed": before - len(data["records"])}
            return self.send_json(data_update(remove_records))
        if path == "/api/admin/records/clear" and method == "POST":
            data_update(lambda data: data.__setitem__("records", []))
            return self.send_json({"ok": True, "total": 0})
        return self.send_json({"error": "Not found."}, 404)

    def _days_from(self, body):
        try:
            days = int(body.get("days"))
        except Exception:
            raise ValueError("Please enter how many days this Gmail is given for.")
        if days < 1 or days > 36500:
            raise ValueError("Please enter a valid number of days.")
        return days

    def _expiry_from(self, body):
        if body.get("lifetime"):
            return None
        return int(time.time() + self._days_from(body) * 86400)

    # ---------- Download ----------
    def stream_response(self, filename, content_type, length=None, height=None):
        self._response_started = True
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        if height:
            self.send_header("X-CHK-Height", str(int(height)))
        self.send_header("Content-Disposition",
                         "attachment; filename*=UTF-8''" + quote(filename))
        if length:
            self.send_header("Content-Length", str(length))
        self.security_headers()
        self.end_headers()

    def pipe_stream(self, source, chunk=262144):
        sent = 0
        while True:
            data = source.read(chunk)
            if not data:
                break
            self.wfile.write(data)
            sent += len(data)
        return sent

    def download(self, body):
        if not _download_sem.acquire(blocking=False):
            return self.send_json(
                {"error": "The server is busy. Please try again in a moment."}, 503)
        try:
            try:
                self._download(body)
                return
            except Exception as err:
                if getattr(self, "_response_started", False):
                    return  # bytes already flowing; nothing to fall back to
                url = str(body.get("url") or "").strip()
                kind = str(body.get("kind") or "video")
                if is_tiktok_url(url) and kind in (
                        "video", "original", "audio", "photo",
                        "thumbnail", "profile"):
                    # TikTok CDN 403s yt-dlp format URLs from server IPs:
                    # resolver fallback, then impersonated fresh extraction.
                    try:
                        self._tiktok_fallback(body, url, kind)
                        return
                    except Exception:
                        if getattr(self, "_response_started", False):
                            return
                    try:
                        info = extract_info(url, force=True, impersonate=True)
                        title = info.get("title") or "CHK Download"
                        if kind == "audio":
                            self.stream_audio(choose_audio(info), title, body)
                        elif kind in ("photo", "thumbnail", "profile"):
                            raise ValueError("No photo was found for this link.")
                        else:
                            video_fmt, audio_fmt = choose_streams(
                                info, str(body.get("quality") or "best"))
                            self.stream_video(video_fmt, audio_fmt, title,
                                              body, info)
                        return
                    except Exception:
                        if getattr(self, "_response_started", False):
                            return
                if isinstance(err, urllib.error.HTTPError):
                    with _extract_lock:  # fresh signature on next try
                        _extract_cache.pop(url, None)
                    raise ValueError(
                        "The platform is blocking this download right "
                        "now. Please try again in a moment or choose "
                        "another quality.")
                if isinstance(err, urllib.error.URLError):
                    raise ValueError("This link could not be reached. "
                                     "Please try again.")
                raise
        finally:
            _download_sem.release()

    def _tiktok_fallback(self, body, url, kind):
        data = tikwm_resolve(url)
        try:
            info = extract_info(url)
        except Exception:
            info = {}
        title = info.get("title") or data.get("title") or "CHK Download"
        quality = str(body.get("quality") or "best")
        # hdplay is the true HD (1080-wide) no-watermark file; play is
        # the standard no-watermark file. Watermarked wmplay is only a
        # last resort if both no-watermark URLs fail.
        hd = data.get("hdplay")
        play = data.get("play")
        if quality in ("best", "1080", "2160", "4320", "8640", "17280"):
            ordered = [(hd, data.get("hd_size"), 1920),
                       (play, data.get("size"), 1024),
                       (data.get("wmplay"), data.get("wm_size"), None)]
        else:
            ordered = [(play, data.get("size"), 1024),
                       (hd, data.get("hd_size"), 1920),
                       (data.get("wmplay"), data.get("wm_size"), None)]
        ordered = [(u, sz, h) for u, sz, h in ordered
                   if u and _allowed_tiktok_media(u)]
        if kind in ("photo", "thumbnail", "profile"):
            images = [u for u in (data.get("images") or [])
                      if _allowed_tiktok_media(u)]
            image = images[0] if images else (
                data.get("cover") if _allowed_tiktok_media(
                    data.get("cover") or "") else None)
            if not image:
                raise ValueError("No photo was found for this link.")
            with open_public(image, headers=tiktok_headers(page_url=url),
                             timeout=60) as resp:
                length = resp.headers.get("Content-Length")
                ctype = resp.headers.get("Content-Type") or "image/jpeg"
                ext = "png" if "png" in ctype else "jpg"
                self.stream_response(safe_filename(title, ext), ctype,
                                     int(length) if length else None)
                self.pipe_stream(resp)
            return
        if not ordered:
            raise ValueError("The platform is blocking this download right "
                             "now. Please try again in a moment or choose "
                             "another quality.")
        media_url, size, fallback_height = ordered[0]
        height = _height_for_size(info, size, fallback_height)
        fmt = {"url": media_url, "ext": "mp4", "height": height,
               "http_headers": tiktok_headers(page_url=url)}
        if kind == "audio":
            try:
                return self.stream_audio(fmt, title, body)
            except Exception:
                if getattr(self, "_response_started", False):
                    raise
                music = data.get("music")
                if music and _allowed_tiktok_media(music):
                    with open_public(music,
                                     headers=tiktok_headers(page_url=url),
                                     timeout=60) as resp:
                        length = resp.headers.get("Content-Length")
                        self.stream_response(
                            safe_filename(title, "mp3"), "audio/mpeg",
                            int(length) if length else None)
                        self.pipe_stream(resp)
                    return
                raise
        clip = body.get("clip") or {}
        needs_processing = bool(
            clip.get("duration") or body.get("logo_data")
            or (body.get("captions") or {}).get("burn")
            or str(body.get("output_format") or "mp4").lower()
            in ("webm", "mkv")
            or self.build_video_filter(body, info))
        if needs_processing:
            try:
                return self.stream_video(fmt, None, title, body, info)
            except Exception:
                if getattr(self, "_response_started", False):
                    raise
                # Processing failed: plain download beats no download.
        last_err = None
        for media_url, size, fallback_height in ordered:
            try:
                resp = open_public(media_url,
                                   headers=tiktok_headers(page_url=url),
                                   timeout=60)
            except Exception as err:
                last_err = err
                continue
            with resp:
                length = resp.headers.get("Content-Length")
                self.stream_response(
                    safe_filename(title, "mp4"), "video/mp4",
                    int(length) if length else (size or None),
                    height=_height_for_size(info, size, fallback_height))
                self.pipe_stream(resp)
            return
        if last_err:
            raise last_err
        raise ValueError("The platform is blocking this download right "
                         "now. Please try again in a moment or choose "
                         "another quality.")

    def _download(self, body):
        url = validate_public_url(str(body.get("url") or ""))
        kind = str(body.get("kind") or "video")
        quality = str(body.get("quality") or "best")
        # Direct media file link: stream it straight through.
        direct_ext = re.search(r"\.(mp4|webm|mov|mkv|mp3|m4a|jpg|jpeg|png|webp|gif)(\?|$)",
                               url, re.I)
        clip_req = bool((body.get("clip") or {}).get("duration"))
        if direct_ext and not clip_req and (
                kind in ("video", "photo", "original")
                or (kind == "audio" and direct_ext.group(1).lower()
                    in ("mp3", "m4a"))):
            ext = direct_ext.group(1).lower()
            with open_public(url, timeout=60) as resp:
                length = resp.headers.get("Content-Length")
                ctype = resp.headers.get("Content-Type") or "application/octet-stream"
                self.stream_response(safe_filename("CHK Download", ext), ctype,
                                     int(length) if length else None)
                self.pipe_stream(resp)
            return
        info = extract_info(url)
        title = info.get("title") or "CHK Download"
        if kind in ("photo", "thumbnail", "profile"):
            thumb = info.get("thumbnail") or ""
            if not thumb:
                raise ValueError("No photo was found for this link.")
            with open_public(thumb, headers=info.get("http_headers"),
                             timeout=60) as resp:
                length = resp.headers.get("Content-Length")
                ctype = resp.headers.get("Content-Type") or "image/jpeg"
                ext = "png" if "png" in ctype else "jpg"
                self.stream_response(safe_filename(title, ext), ctype,
                                     int(length) if length else None)
                self.pipe_stream(resp)
            return
        if kind == "captions":
            sub_url, ext, lang = caption_url(info)
            if not sub_url:
                raise ValueError("No captions are available for this video.")
            with open_public(sub_url, headers=info.get("http_headers"),
                             timeout=60) as resp:
                data = resp.read(10_000_000)
            return self.send_bytes(data, "text/plain; charset=utf-8", extra={
                "Content-Disposition": "attachment; filename*=UTF-8''" +
                quote(safe_filename(title + " captions", ext))})
        if kind == "audio":
            fmt = choose_audio(info)
            return self.stream_audio(fmt, title, body)
        # Video / original
        video_fmt, audio_fmt = choose_streams(info, quality)
        self.stream_video(video_fmt, audio_fmt, title, body, info)

    def _ffmpeg_input_args(self, fmt):
        args = ["-reconnect", "1",
                "-reconnect_streamed", "1", "-reconnect_delay_max", "5"]
        headers = fmt.get("http_headers") or {}
        if "tiktok" in (fmt.get("url") or ""):
            headers = tiktok_headers(headers)
        if headers:
            args += ["-headers", "".join(f"{k}: {v}\r\n" for k, v in headers.items())]
        args += ["-i", validate_public_url(fmt["url"])]
        return args

    def stream_audio(self, fmt, title, body):
        ffmpeg = ffmpeg_path()
        clip = body.get("clip") or {}
        if not ffmpeg:
            with open_public(fmt["url"], headers=fmt.get("http_headers"),
                             timeout=60) as resp:
                length = resp.headers.get("Content-Length")
                self.stream_response(safe_filename(title, fmt.get("ext") or "m4a"),
                                     "audio/mp4",
                                     int(length) if length else None)
                self.pipe_stream(resp)
            return
        cmd = [ffmpeg, "-v", "error"]
        cmd += self._ffmpeg_input_args(fmt)
        if clip.get("start"):
            cmd += ["-ss", str(float(clip["start"]))]
        if clip.get("duration"):
            cmd += ["-t", str(float(clip["duration"]))]
        cmd += ["-vn", "-map_metadata", "-1", "-map_chapters", "-1",
                "-c:a", "libmp3lame", "-b:a", "192k", "-f", "mp3", "pipe:1"]
        self.run_ffmpeg(cmd, safe_filename(title, "mp3"), "audio/mpeg")

    def build_video_filter(self, body, info):
        """Return (filter_chain, needs_reencode)."""
        fx = body.get("fx") or {}
        brand = body.get("brand") or {}
        filters = []
        brightness = float(fx.get("brightness") or 0)
        contrast = float(fx.get("contrast") or 1)
        saturation = float(fx.get("saturation") or 1)
        if brightness or contrast != 1 or saturation != 1:
            filters.append(f"eq=brightness={brightness}:contrast={contrast}"
                           f":saturation={saturation}")
        if fx.get("flip_h"):
            filters.append("hflip")
        if fx.get("flip_v"):
            filters.append("vflip")
        rotate = int(fx.get("rotate") or 0)
        if rotate == 90:
            filters.append("transpose=1")
        elif rotate == 180:
            filters.append("hflip,vflip")
        elif rotate == 270:
            filters.append("transpose=2")
        crop = fx.get("crop") or {}
        if crop.get("enabled") and int(crop.get("width") or 0) > 0 \
                and int(crop.get("height") or 0) > 0:
            filters.append("crop=%d:%d:%d:%d" % (
                int(crop["width"]), int(crop["height"]),
                int(crop.get("x") or 0), int(crop.get("y") or 0)))
        ratio = str((body.get("clip") or {}).get("ratio") or "")
        if ratio in ("9:16", "16:9", "1:1", "4:5"):
            rw, rh = (int(x) for x in ratio.split(":"))
            filters.append(
                f"crop='min(iw,ih*{rw}/{rh})':'min(ih,iw*{rh}/{rw})'")
        text = str(brand.get("text") or "").strip()[:80]
        if brand.get("enabled") and text:
            safe = text.replace("\\", "").replace(":", "").replace("'", "")
            position = str(brand.get("position") or "bottom-right")
            pos = {"bottom-right": "x=w-tw-24:y=h-th-24",
                   "bottom-left": "x=24:y=h-th-24",
                   "top-right": "x=w-tw-24:y=24",
                   "top-left": "x=24:y=24",
                   "bottom-center": "x=(w-tw)/2:y=h-th-24"}.get(
                       position, "x=w-tw-24:y=h-th-24")
            opacity = min(1.0, max(0.1, float(brand.get("opacity") or 0.85)))
            size = int(brand.get("size") or 36)
            filters.append(
                f"drawtext=text='{safe}':fontsize={size}:fontcolor=white@{opacity}"
                f":borderw=2:bordercolor=black@0.6:{pos}")
        return filters

    def stream_video(self, video_fmt, audio_fmt, title, body, info):
        ffmpeg = ffmpeg_path()
        filters = self.build_video_filter(body, info)
        clip = body.get("clip") or {}
        output_format = str(body.get("output_format") or "mp4").lower()
        logo_data = str(body.get("logo_data") or "")
        captions_burn = bool((body.get("captions") or {}).get("burn"))
        needs_ffmpeg = bool(audio_fmt or filters or clip.get("duration")
                            or logo_data or captions_burn
                            or output_format in ("webm", "mkv"))
        if not needs_ffmpeg or not ffmpeg:
            if audio_fmt and not ffmpeg:
                raise ValueError("This video needs processing that is not "
                                 "available right now. Please try a lower quality.")
            # Try the chosen format first, then other progressive formats
            # (a platform CDN sometimes rejects one format URL).
            candidates = [video_fmt]
            seen_paths = {urlparse(video_fmt.get("url") or "").path}
            for fmt in sorted(
                    (f for f in (info.get("formats") or [])
                     if f.get("url") and f.get("vcodec") not in (None, "none")
                     and f.get("acodec") not in (None, "none")
                     and f.get("format_id") not in ("download", "wm")),
                    key=lambda f: -((f.get("height") or 0))):
                path_key = urlparse(fmt["url"]).path
                if fmt["url"] != video_fmt.get("url") \
                        and path_key not in seen_paths:
                    seen_paths.add(path_key)
                    candidates.append(fmt)
            last_err = None
            for fmt in candidates[:6]:
                headers = fmt.get("http_headers")
                if "tiktok" in (fmt.get("url") or ""):
                    headers = tiktok_headers(
                        headers, page_url=info.get("webpage_url"))
                try:
                    resp = open_public(fmt["url"], headers=headers,
                                       timeout=60)
                except Exception as err:  # try next format
                    last_err = err
                    continue
                with resp:
                    length = resp.headers.get("Content-Length")
                    ext = fmt.get("ext") or "mp4"
                    self.stream_response(safe_filename(title, ext), "video/mp4",
                                         int(length) if length else None,
                                         height=fmt.get("height"))
                    self.pipe_stream(resp)
                return
            if last_err:
                raise last_err
            raise ValueError("No downloadable format was found for this link.")
        temp_files = []
        try:
            cmd = [ffmpeg, "-v", "error"]
            cmd += self._ffmpeg_input_args(video_fmt)
            audio_index = None
            if audio_fmt:
                cmd += self._ffmpeg_input_args(audio_fmt)
                audio_index = 1
            logo_index = None
            if logo_data.startswith("data:image/") and len(logo_data) < 2_000_000:
                raw = base64.b64decode(logo_data.split(",", 1)[1])
                fd, logo_path = tempfile.mkstemp(suffix=".png")
                with os.fdopen(fd, "wb") as fh:
                    fh.write(raw)
                temp_files.append(logo_path)
                cmd += ["-i", logo_path]
                logo_index = 2 if audio_fmt else 1
            if clip.get("start"):
                cmd += ["-ss", str(float(clip["start"]))]
            if clip.get("duration"):
                cmd += ["-t", str(float(clip["duration"]))]
            chain = list(filters)
            if captions_burn:
                cap_pref = str((body.get("captions") or {}).get("source") or "platform")
                sub_url, ext, lang = caption_url(info, source_pref=cap_pref)
                if sub_url:
                    with open_public(sub_url, timeout=30) as resp:
                        sub_data = resp.read(5_000_000)
                    fd, sub_path = tempfile.mkstemp(suffix="." + ext)
                    with os.fdopen(fd, "wb") as fh:
                        fh.write(sub_data)
                    temp_files.append(sub_path)
                    cap = body.get("captions") or {}
                    color = str(cap.get("text_color") or "#FFFFFF").lstrip("#")
                    outline = str(cap.get("outline_color") or "#000000").lstrip("#")
                    size = int(cap.get("font_size") or 18)
                    align = {"bottom": 2, "top": 8, "middle": 5}.get(
                        str(cap.get("position") or "bottom"), 2)
                    font = str(cap.get("font") or "Arial Bold")
                    if font not in ("Arial Bold", "Arial", "Verdana", "Tahoma"):
                        font = "Arial Bold"
                    style = (f"FontName={font},FontSize={size},PrimaryColour=&H{color[4:6]}"
                             f"{color[2:4]}{color[0:2]},OutlineColour=&H"
                             f"{outline[4:6]}{outline[2:4]}{outline[0:2]},"
                             f"BorderStyle=1,Outline=2,Alignment={align}")
                    chain.append(f"subtitles={sub_path}:force_style='{style}'")
            # Clips re-encode for accurate cuts, except above 4K where
            # decode+encode exhausts small-server memory: stream-copy
            # there instead (cut lands near the requested time).
            clip_reencode = bool(clip.get("duration")) and \
                (video_fmt.get("height") or 0) <= 2160
            reencode = bool(chain or logo_index is not None
                            or output_format == "webm"
                            or clip_reencode)
            if logo_index is not None:
                brand = body.get("brand") or {}
                opacity = min(1.0, max(0.1, float(brand.get("opacity") or 0.85)))
                scale = float(brand.get("logo_scale") or 0.18)
                base = ",".join(chain) if chain else "null"
                position = str(brand.get("position") or "bottom-right")
                overlay_pos = {"bottom-right": "W-w-24:H-h-24",
                               "bottom-left": "24:H-h-24",
                               "top-right": "W-w-24:24",
                               "top-left": "24:24",
                               "bottom-center": "(W-w)/2:H-h-24"}.get(
                                   position, "W-w-24:H-h-24")
                graph = (f"[0:v]{base}[base];"
                         f"[{logo_index}:v]scale=iw*{scale}:-1,"
                         f"format=rgba,colorchannelmixer=aa={opacity}[logo];"
                         f"[base][logo]overlay={overlay_pos}[vout]")
                cmd += ["-filter_complex", graph, "-map", "[vout]"]
            else:
                if chain:
                    cmd += ["-vf", ",".join(chain)]
                cmd += ["-map", "0:v:0"]
            if audio_index is not None:
                cmd += ["-map", f"{audio_index}:a:0"]
            else:
                cmd += ["-map", "0:a?"]
            if output_format == "webm":
                cmd += ["-c:v", "libvpx-vp9", "-b:v", "0", "-crf", "32",
                        "-c:a", "libopus", "-f", "webm"]
                ext, ctype = "webm", "video/webm"
            elif reencode:
                cmd += ["-c:v", "libx264", "-preset", "veryfast", "-crf", "23",
                        "-c:a", "aac", "-b:a", "160k",
                        "-movflags", "frag_keyframe+empty_moov", "-f", "mp4"]
                ext, ctype = "mp4", "video/mp4"
            else:
                cmd += ["-c", "copy", "-movflags", "frag_keyframe+empty_moov",
                        "-f", "mp4"]
                ext, ctype = "mp4", "video/mp4"
            cmd += ["-map_metadata", "-1", "-map_chapters", "-1", "pipe:1"]
            self.run_ffmpeg(cmd, safe_filename(title, ext), ctype,
                        height=video_fmt.get("height"))
        finally:
            for path in temp_files:
                try:
                    os.unlink(path)
                except OSError:
                    pass

    def run_ffmpeg(self, cmd, filename, content_type, height=None):
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL)
        try:
            first = proc.stdout.read(65536)
            if not first:
                proc.wait(timeout=10)
                raise ValueError("This download could not be processed. "
                                 "Please try another quality or link.")
            self.stream_response(filename, content_type, height=height)
            self.wfile.write(first)
            self.pipe_stream(proc.stdout)
        finally:
            try:
                proc.stdout.close()
            except Exception:
                pass
            if proc.poll() is None:
                proc.kill()
            proc.wait()


PLANS = [
    {"name": "Free", "price": "Free", "features": [
        "5 videos per day", "1 profile", "Up to 720p",
        "Single and batch download"]},
    {"name": "Basic", "price": "Ask Admin", "features": [
        "50 videos per day", "5 profiles", "Up to 1080p",
        "Clips: 2 per video", "Google Docs links"]},
    {"name": "Premium", "price": "Ask Admin", "features": [
        "500 videos per day", "25 profiles", "Best quality",
        "Clips: 10 per video", "Bulk Profiles and daily download"]},
    {"name": "Unlimited", "price": "Ask Admin", "features": [
        "Unlimited videos", "Unlimited profiles", "Unlimited clips",
        "Best quality", "Everything unlocked"]},
]


def main():
    server = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    server.daemon_threads = True
    print(f"CHK new website server listening on port {PORT}", flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
