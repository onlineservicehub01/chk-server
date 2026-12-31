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
import copy
import os
import queue
import re
import secrets
import shutil
import socket
import subprocess
import tempfile
import threading
import time
import urllib.error
import urllib.request
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, quote, unquote, urlparse

import hammad_assets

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
    "b5531a565d392ff067dd5e4ca98affc097aa06429829fea592316ecb2bcf1b94",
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
def verify_reopen_password(password):
    """Common app-open password check (hash only). Used for unlock and
    for password-gated removals (admin/member/device record)."""
    digest = hashlib.sha256(
        (REOPEN_SALT + str(password or "")).encode()).hexdigest()
    return hmac.compare_digest(digest, REOPEN_HASH)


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
_db_init_lock = threading.Lock()
# Scale hardening (2026-12-26): members/admins/records live in indexed
# Postgres tables, NOT one giant JSONB row. The old design loaded and
# rewrote the ENTIRE member list on every login/check under one global
# lock with a fresh DB connection per operation; at millions of members
# that collapses. Now: PK lookup by email, connection pool, COUNT(*)
# totals, paginated admin list, bulk insert. The JSON file / chk_state
# row remain only as local fallback + one-time migration source.
DB_POOL_SIZE = max(1, int(os.environ.get("CHK_DB_POOL", "10")))
_db_pool = queue.Queue(maxsize=DB_POOL_SIZE)
_db_pool_count = [0]
_db_pool_lock = threading.Lock()


def _db_new_conn():
    import psycopg
    return psycopg.connect(DATABASE_URL, connect_timeout=10)


def _db_get():
    try:
        conn = _db_pool.get_nowait()
        if conn.closed:
            raise Exception("closed")
        return conn
    except Exception:
        return _db_new_conn()


def _db_put(conn):
    try:
        if conn.closed:
            return
        conn.rollback()
        _db_pool.put_nowait(conn)
    except Exception:
        try:
            conn.close()
        except Exception:
            pass


class _Db:
    """Pooled connection context manager."""
    def __enter__(self):
        self.conn = _db_get()
        _db_init(self.conn)
        return self.conn

    def __exit__(self, *exc):
        if exc[0] is not None:
            try:
                self.conn.rollback()
            except Exception:
                pass
        _db_put(self.conn)
        return False


def _db_init(conn):
    global _db_ready
    if _db_ready:
        return
    with _db_init_lock:
        if _db_ready:
            return
        with conn.cursor() as cur:
            cur.execute("CREATE TABLE IF NOT EXISTS chk_state "
                        "(id INTEGER PRIMARY KEY, data JSONB NOT NULL)")
            cur.execute("INSERT INTO chk_state (id, data) VALUES (1, '{}'::jsonb) "
                        "ON CONFLICT (id) DO NOTHING")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_members ("
                        "email TEXT PRIMARY KEY, plan TEXT DEFAULT '', "
                        "added BIGINT, expires BIGINT, price TEXT DEFAULT '', "
                        "note TEXT DEFAULT '', device_jti TEXT)")
            cur.execute("CREATE INDEX IF NOT EXISTS chk_members_added_idx "
                        "ON chk_members (added DESC)")
            cur.execute("CREATE INDEX IF NOT EXISTS chk_members_expires_idx "
                        "ON chk_members (expires)")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_admins ("
                        "email TEXT PRIMARY KEY, added BIGINT, "
                        "added_by TEXT DEFAULT '', expires BIGINT)")
            # Admin duration (quick/Custom/Lifetime like members):
            # existing admins get expires=NULL = Lifetime, preserved.
            cur.execute("ALTER TABLE chk_admins "
                        "ADD COLUMN IF NOT EXISTS expires BIGINT")
            # Member device limit: 1 default, 0=Unlimited, N=custom.
            cur.execute("ALTER TABLE chk_members "
                        "ADD COLUMN IF NOT EXISTS device_limit "
                        "INTEGER DEFAULT 1")
            # Remove = access band, detail record rehta hai (Delete se
            # alag). removed=TRUE wala member login nahi kar sakta.
            cur.execute("ALTER TABLE chk_members "
                        "ADD COLUMN IF NOT EXISTS removed "
                        "BOOLEAN DEFAULT FALSE")
            # Admin Remove = access band, detail record rehta hai
            # (Delete se alag, members jaisa pattern).
            cur.execute("ALTER TABLE chk_admins "
                        "ADD COLUMN IF NOT EXISTS removed "
                        "BOOLEAN DEFAULT FALSE")
            cur.execute("CREATE TABLE IF NOT EXISTS "
                        "chk_member_sessions (jti TEXT PRIMARY KEY, "
                        "email TEXT, created BIGINT)")
            cur.execute("CREATE INDEX IF NOT EXISTS "
                        "chk_member_sessions_email_idx ON "
                        "chk_member_sessions (email, created)")
            # Device Control (New Year update): har Gmail ki device
            # sessions device/browser/os/last_seen ke saath, taake
            # Admin dekh sakay konsa member kitni devices par hai.
            for _col, _typ in (("role", "TEXT DEFAULT ''"),
                               ("device", "TEXT DEFAULT ''"),
                               ("browser", "TEXT DEFAULT ''"),
                               ("os", "TEXT DEFAULT ''"),
                               ("last_seen", "BIGINT")):
                cur.execute("ALTER TABLE chk_member_sessions "
                            "ADD COLUMN IF NOT EXISTS %s %s"
                            % (_col, _typ))
            cur.execute("CREATE TABLE IF NOT EXISTS chk_meta ("
                        "key TEXT PRIMARY KEY, value TEXT)")
            # Live presence heartbeat: Active sirf tab jab member
            # asal mein app chala raha ho (last_seen ~2 min ke andar).
            cur.execute("CREATE TABLE IF NOT EXISTS chk_presence ("
                        "email TEXT PRIMARY KEY, role TEXT DEFAULT '', "
                        "last_seen BIGINT, online BOOLEAN DEFAULT TRUE)")
            cur.execute("CREATE INDEX IF NOT EXISTS chk_presence_seen_idx "
                        "ON chk_presence (last_seen DESC)")
            # Account-synced Google Docs connection per Gmail:
            # connected flag/name/selected Docs/profile doc links.
            # Google access token is NEVER stored server-side.
            cur.execute("CREATE TABLE IF NOT EXISTS chk_gdocs ("
                        "email TEXT PRIMARY KEY, "
                        "connected BOOLEAN DEFAULT FALSE, "
                        "name TEXT DEFAULT '', docs JSONB DEFAULT '[]', "
                        "profiles JSONB DEFAULT '[]', updated BIGINT)")
            # Google account email (renewal hint only, never a token)
            cur.execute("ALTER TABLE chk_gdocs ADD COLUMN IF NOT EXISTS "
                        "gemail TEXT DEFAULT ''")
            # Account settings sync: one JSON state blob per Gmail
            # (settings + bulk/direct profiles + overrides). The row
            # key is ALWAYS the authenticated session email; a client
            # can never read/write another account's row. Passwords,
            # tokens and Google credentials are never stored here.
            cur.execute("CREATE TABLE IF NOT EXISTS chk_account_state ("
                        "email TEXT PRIMARY KEY, "
                        "state JSONB DEFAULT '{}', updated BIGINT)")
            # Shared settings template: main-admin settings applied to
            # EVERY account (admin + member). Settings only — never
            # profiles, done lists or credentials.
            # Lifetime lock: previous good account state kept as
            # backup so empty/corrupt state can never wipe settings.
            cur.execute("ALTER TABLE chk_account_state ADD COLUMN "
                        "IF NOT EXISTS backup JSONB DEFAULT '{}'")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_settings_template ("
                        "id INTEGER PRIMARY KEY, settings JSONB DEFAULT '{}', "
                        "updated BIGINT, updated_by TEXT DEFAULT '')")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_records ("
                        "id TEXT PRIMARY KEY, time BIGINT, event TEXT, "
                        "role TEXT, name TEXT, email TEXT, device TEXT, "
                        "browser TEXT, os TEXT, ip_hash TEXT)")
            cur.execute("CREATE INDEX IF NOT EXISTS chk_records_time_idx "
                        "ON chk_records (time DESC)")
            cur.execute("CREATE INDEX IF NOT EXISTS chk_records_email_idx "
                        "ON chk_records (email)")
            # Your Record page: per-Gmail activity records (login,
            # logout, Google Docs connect/disconnect/load, downloads).
            # Keyed ONLY by the authenticated session email; passwords,
            # tokens and codes are never stored here.
            cur.execute("CREATE TABLE IF NOT EXISTS chk_user_records ("
                        "id TEXT PRIMARY KEY, email TEXT, ts BIGINT, "
                        "kind TEXT, detail TEXT)")
            cur.execute("CREATE INDEX IF NOT EXISTS "
                        "chk_user_records_email_ts_idx "
                        "ON chk_user_records (email, ts DESC)")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_revoked ("
                        "jti TEXT PRIMARY KEY, ts BIGINT)")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_locked ("
                        "jti TEXT PRIMARY KEY, ts BIGINT)")
            try:
                cur.execute("SAVEPOINT chk_trgm")
                cur.execute("CREATE EXTENSION IF NOT EXISTS pg_trgm")
                cur.execute("CREATE INDEX IF NOT EXISTS chk_members_email_trgm "
                            "ON chk_members USING gin (email gin_trgm_ops)")
                cur.execute("RELEASE SAVEPOINT chk_trgm")
            except Exception:
                # Savepoint rollback only: table creation above must
                # never be undone by an optional extension failure.
                cur.execute("ROLLBACK TO SAVEPOINT chk_trgm")
            # One-time migration from the old single JSONB row.
            cur.execute("SELECT value FROM chk_meta WHERE key='migrated_v2'")
            if not cur.fetchone():
                cur.execute("SELECT data FROM chk_state WHERE id = 1")
                row = cur.fetchone()
                old = row[0] if row and isinstance(row[0], dict) else {}
                for email, r in (old.get("members") or {}).items():
                    cur.execute(
                        "INSERT INTO chk_members VALUES (%s,%s,%s,%s,%s,%s,%s) "
                        "ON CONFLICT (email) DO NOTHING",
                        (email, r.get("plan", ""), r.get("added"),
                         r.get("expires"), r.get("price", ""),
                         r.get("note", ""), r.get("device_jti")))
                for email, r in (old.get("admins") or {}).items():
                    cur.execute(
                        "INSERT INTO chk_admins "
                        "(email,added,added_by,expires) "
                        "VALUES (%s,%s,%s,%s) "
                        "ON CONFLICT (email) DO NOTHING",
                        (email, r.get("added"), r.get("added_by", ""),
                         r.get("expires")))
                for r in (old.get("records") or []):
                    cur.execute(
                        "INSERT INTO chk_records VALUES "
                        "(%s,%s,%s,%s,%s,%s,%s,%s,%s,%s) "
                        "ON CONFLICT (id) DO NOTHING",
                        (r.get("id"), r.get("time"), r.get("event"),
                         r.get("role"), r.get("name"), r.get("email"),
                         r.get("device"), r.get("browser"), r.get("os"),
                         r.get("ip_hash")))
                for jti, ts in (old.get("revoked") or {}).items():
                    cur.execute("INSERT INTO chk_revoked VALUES (%s,%s) "
                                "ON CONFLICT DO NOTHING", (jti, ts))
                for jti, ts in (old.get("locked") or {}).items():
                    cur.execute("INSERT INTO chk_locked VALUES (%s,%s) "
                                "ON CONFLICT DO NOTHING", (jti, ts))
                cur.execute(
                    "INSERT INTO chk_meta VALUES ('admin_limit', %s) "
                    "ON CONFLICT (key) DO NOTHING",
                    (str(old.get("admin_limit") or DEFAULT_ADMIN_LIMIT),))
                cur.execute("INSERT INTO chk_meta VALUES ('migrated_v2','1') "
                            "ON CONFLICT (key) DO NOTHING")
            # Owner order: mudasirsaeedgg786@gmail.com Lifetime Full
            # Access Admin (removable by main admin; seed sirf ek
            # dafa, remove honay par dobara auto-add nahi hoga).
            cur.execute("SELECT value FROM chk_meta "
                        "WHERE key='seed_admin_mudasir'")
            if not cur.fetchone():
                cur.execute(
                    "INSERT INTO chk_admins "
                    "(email,added,added_by,expires) "
                    "VALUES (%s,%s,%s,NULL) "
                    "ON CONFLICT (email) DO UPDATE SET expires=NULL",
                    ("mudasirsaeedgg786@gmail.com", time.time(),
                     "owner"))
                cur.execute(
                    "INSERT INTO chk_meta VALUES ('seed_admin_mudasir','1') "
                    "ON CONFLICT (key) DO NOTHING")
        conn.commit()
        _db_ready = True


def _defaults(data):
    data.setdefault("members", {})
    data.setdefault("admins", {})
    data.setdefault("admin_limit", DEFAULT_ADMIN_LIMIT)
    data.setdefault("records", [])
    data.setdefault("user_records", [])
    data.setdefault("revoked", {})
    data.setdefault("locked", {})
    data.setdefault("presence", {})
    data.setdefault("gdocs", {})
    data.setdefault("account_state", {})
    data.setdefault("settings_template", None)
    data.setdefault("member_sessions", {})
    if not data.get("seed_admin_mudasir"):
        data["seed_admin_mudasir"] = True
        data["admins"]["mudasirsaeedgg786@gmail.com"] = {
            "added": time.time(), "added_by": "owner", "expires": None}
    return data


def _load_file():
    try:
        with open(DATA_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
    except Exception:
        data = {}
    return _defaults(data)


def _save_file(data):
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh)
    os.replace(tmp, DATA_FILE)


def data_update(fn):
    """Local-file fallback only (no DATABASE_URL)."""
    with _data_lock:
        data = _load_file()
        result = fn(data)
        _save_file(data)
        return result


def data_read(fn):
    with _data_lock:
        return fn(_load_file())


# Session-validation short cache: at massive scale every API call must
# not hit the DB. 5s TTL; cleared instantly on any local access change
# (remove/extend/lock/revoke/device bind). Removal therefore applies
# at the next check, at most 5s later on another instance.
SESSION_CACHE_TTL = float(os.environ.get("CHK_SESSION_CACHE_TTL", "5"))
_session_cache = {}
_session_cache_lock = threading.Lock()


def _session_cache_clear():
    with _session_cache_lock:
        _session_cache.clear()


def _member_row(r):
    return {"plan": r[0] or "", "added": r[1], "expires": r[2],
            "price": r[3] or "", "note": r[4] or "", "device_jti": r[5],
            "device_limit": r[6] if len(r) > 6 and r[6] is not None else 1,
            "removed": bool(r[7]) if len(r) > 7 else False}


def store_access(email):
    """(role, row) by indexed PK lookup, or (None, None)."""
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT added,expires,removed FROM chk_admins "
                        "WHERE email=%s", (email,))
            row = cur.fetchone()
            if row and not row[2]:
                return "admin", {"plan": "Unlimited", "expires": row[1],
                                 "added": row[0]}
            cur.execute("SELECT plan,added,expires,price,note,device_jti,device_limit,removed "
                        "FROM chk_members WHERE email=%s", (email,))
            row = cur.fetchone()
            if row and not row[7]:
                return "member", _member_row(row)
            return None, None
    def lookup(data):
        if email in data["admins"] and not data["admins"][email].get("removed"):
            return "admin", {"plan": "Unlimited",
                             "expires": data["admins"][email].get("expires"),
                             "added": data["admins"][email].get("added")}
        row = data["members"].get(email)
        if row and not row.get("removed"):
            return "member", row
        return None, None
    return data_read(lookup)


def store_session_flags(jti):
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT 1 FROM chk_revoked WHERE jti=%s", (jti,))
            if cur.fetchone():
                return "revoked"
            cur.execute("SELECT 1 FROM chk_locked WHERE jti=%s", (jti,))
            return "locked" if cur.fetchone() else "open"
    def check(data):
        if jti in data["revoked"]:
            return "revoked"
        return "locked" if jti in data["locked"] else "open"
    return data_read(check)


def store_bind_device(email, jti):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("UPDATE chk_members SET device_jti=%s WHERE email=%s",
                        (jti, email))
            conn.commit()
        return
    def bind(data):
        if email in data["members"]:
            data["members"][email]["device_jti"] = jti
    data_update(bind)


def _clean_device_limit(value, default=1):
    try:
        n = int(value)
    except Exception:
        return default
    return max(0, min(10000, n))


def device_info_from_ua(user_agent):
    ua = user_agent or ""
    device = "Mobile" if re.search(r"Mobi|Android|iPhone", ua) else (
        "Tablet" if re.search(r"Tablet|iPad", ua) else "Computer")
    browser = ("Edge" if "Edg/" in ua else "Chrome" if "Chrome/" in ua else
               "Firefox" if "Firefox/" in ua else
               "Safari" if "Safari/" in ua else "Browser")
    system = ("Android" if "Android" in ua else
              "iOS" if re.search(r"iPhone|iPad", ua)
              else "Windows" if "Windows" in ua else
              "macOS" if "Mac OS" in ua
              else "Linux" if "Linux" in ua else "Unknown")
    return device, browser, system


def store_register_device_session(email, jti, role, user_agent, limit):
    """Device Control: har Gmail login ki device session record.
    Member par device limit waisa hi (zyada hon to sab se purani
    automatic logout); Admin/Main Admin par limit nahi. Revoke
    sirf Admin Board se, Main Admin kabhi revoke nahi hoti."""
    email = (email or "").strip().lower()
    if not email or not jti:
        return []
    if role != "member":
        limit = 0
    limit = _clean_device_limit(limit)
    now = int(time.time())
    device, browser, system = device_info_from_ua(user_agent)
    revoked = []
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_member_sessions "
                "(jti,email,created,role,device,browser,os,last_seen) "
                "VALUES (%s,%s,%s,%s,%s,%s,%s,%s) "
                "ON CONFLICT (jti) DO UPDATE SET email=EXCLUDED.email,"
                "role=EXCLUDED.role,device=EXCLUDED.device,"
                "browser=EXCLUDED.browser,os=EXCLUDED.os,"
                "last_seen=EXCLUDED.last_seen",
                (jti, email, now, role or "", device, browser, system, now))
            if limit:
                cur.execute("SELECT jti FROM chk_member_sessions "
                            "WHERE email=%s ORDER BY created ASC, jti",
                            (email,))
                rows = [r[0] for r in cur.fetchall()]
                excess = rows[:-limit] if len(rows) > limit else []
                for old in excess:
                    cur.execute("DELETE FROM chk_member_sessions "
                                "WHERE jti=%s", (old,))
                    revoked.append(old)
            conn.commit()
    else:
        def reg(data):
            lst = data["member_sessions"].setdefault(email, [])
            entry = {"jti": jti, "created": now, "role": role or "",
                     "device": device, "browser": browser, "os": system,
                     "last_seen": now}
            for i, x in enumerate(lst):
                if x["jti"] == jti:
                    lst[i] = {**x, **entry}
                    break
            else:
                lst.append(entry)
            if limit and len(lst) > limit:
                excess = lst[:-limit]
                revoked.extend(x["jti"] for x in excess)
                data["member_sessions"][email] = lst[-limit:]
        data_update(reg)
    for old in revoked:
        if old != jti:
            store_revoke(old, email)
    return revoked


def store_list_device_sessions():
    """Admin Device Control list: har Gmail + uski devices.
    jti sirf Admin API mein jata hai (revoke ke liye), member ko
    kabhi nahi milta."""
    rows = []
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "SELECT jti,email,created,COALESCE(role,''),"
                "COALESCE(device,''),COALESCE(browser,''),"
                "COALESCE(os,''),last_seen FROM chk_member_sessions "
                "ORDER BY email, created DESC")
            rows = [{"jti": r[0], "email": r[1] or "", "created": r[2],
                     "role": r[3], "device": r[4], "browser": r[5],
                     "os": r[6], "last_seen": r[7] or r[2]}
                    for r in cur.fetchall()]
    else:
        def read(data):
            out = []
            for email, lst in (data.get("member_sessions") or {}).items():
                for x in lst:
                    out.append({"jti": x.get("jti", ""), "email": email,
                                "created": x.get("created"),
                                "role": x.get("role", "member"),
                                "device": x.get("device", ""),
                                "browser": x.get("browser", ""),
                                "os": x.get("os", ""),
                                "last_seen": x.get("last_seen")
                                or x.get("created")})
            return sorted(out, key=lambda r: (r["email"],
                                              -(r["created"] or 0)))
        rows = data_read(read)
    grouped = {}
    for r in rows:
        if not r["email"]:
            continue
        g = grouped.setdefault(r["email"], {
            "email": r["email"], "role": r["role"] or "member",
            "main_admin": is_main_admin(r["email"]), "devices": []})
        if r["role"]:
            g["role"] = r["role"]
        g["devices"].append(r)
    out = sorted(grouped.values(),
                 key=lambda g: (-len(g["devices"]), g["email"]))
    for g in out:
        g["device_count"] = len(g["devices"])
    return out


def store_revoke_device_session(jti, current_jti):
    """Ek device logout. Main Admin 1/2 aur apni current device
    kabhi revoke nahi — lock out mumkin nahi."""
    jti = str(jti or "")
    if not jti:
        return False, "Device not found."
    if jti == current_jti:
        return False, "This is your current device — it cannot be logged out here."
    target = None
    for g in store_list_device_sessions():
        for d in g["devices"]:
            if d["jti"] == jti:
                target = (g["email"], g["main_admin"])
                break
    if not target:
        return False, "Device not found."
    email, main_admin = target
    if main_admin or is_main_admin(email):
        return False, "Main Admin devices cannot be logged out."
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("DELETE FROM chk_member_sessions WHERE jti=%s",
                        (jti,))
            conn.commit()
    else:
        def drop(data):
            lst = data["member_sessions"].get(email) or []
            data["member_sessions"][email] = [
                x for x in lst if x.get("jti") != jti]
        data_update(drop)
    store_revoke(jti, email)
    return True, ""


def store_touch_device(jti):
    if not jti:
        return
    now = int(time.time())
    try:
        if DATABASE_URL:
            with _Db() as conn, conn.cursor() as cur:
                cur.execute("UPDATE chk_member_sessions SET last_seen=%s "
                            "WHERE jti=%s", (now, jti))
                conn.commit()
        else:
            def touch(data):
                for lst in (data.get("member_sessions") or {}).values():
                    for x in lst:
                        if x.get("jti") == jti:
                            x["last_seen"] = now
            data_update(touch)
    except Exception:
        pass


def store_register_member_session(email, jti, limit):
    """Nayi device login: session register; limit se zyada hon to
    sab se purani session automatic logout (revoke). 0=Unlimited."""
    limit = _clean_device_limit(limit)
    now = int(time.time())
    revoked = []
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("INSERT INTO chk_member_sessions VALUES "
                        "(%s,%s,%s) ON CONFLICT (jti) DO NOTHING",
                        (jti, email, now))
            if limit:
                cur.execute("SELECT jti FROM chk_member_sessions "
                            "WHERE email=%s ORDER BY created ASC, jti",
                            (email,))
                rows = [r[0] for r in cur.fetchall()]
                excess = rows[:-limit] if len(rows) > limit else []
                for old in excess:
                    cur.execute("DELETE FROM chk_member_sessions "
                                "WHERE jti=%s", (old,))
                    revoked.append(old)
            conn.commit()
    else:
        def reg(data):
            lst = data["member_sessions"].setdefault(email, [])
            if not any(x["jti"] == jti for x in lst):
                lst.append({"jti": jti, "created": now})
            if limit and len(lst) > limit:
                excess = lst[:-limit]
                revoked.extend(x["jti"] for x in excess)
                data["member_sessions"][email] = lst[-limit:]
        data_update(reg)
    for old in revoked:
        if old != jti:
            store_revoke(old, email)
    return revoked


def store_member_session_ok(email, jti, limit):
    if not _clean_device_limit(limit):
        return True
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT COUNT(*) FROM chk_member_sessions "
                        "WHERE email=%s", (email,))
            if not cur.fetchone()[0]:
                return True  # legacy session, agli login par register
            cur.execute("SELECT 1 FROM chk_member_sessions "
                        "WHERE jti=%s AND email=%s", (jti, email))
            return bool(cur.fetchone())
    def check(data):
        lst = data["member_sessions"].get(email) or []
        if not lst:
            return True
        return any(x["jti"] == jti for x in lst)
    return data_read(check)


_recent_unlock={}
def store_unlock(jti):
    _recent_unlock[jti]=time.time()
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("DELETE FROM chk_locked WHERE jti=%s", (jti,))
            conn.commit()
        return
    data_update(lambda d: d["locked"].pop(jti, None))


def store_lock(jti):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("INSERT INTO chk_locked VALUES (%s,%s) "
                        "ON CONFLICT (jti) DO UPDATE SET ts=EXCLUDED.ts",
                        (jti, int(time.time())))
            conn.commit()
        return
    data_update(lambda d: d["locked"].__setitem__(jti, int(time.time())))


def store_revoke(jti, email):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("INSERT INTO chk_revoked VALUES (%s,%s) "
                        "ON CONFLICT DO NOTHING", (jti, int(time.time())))
            cur.execute("DELETE FROM chk_locked WHERE jti=%s", (jti,))
            cur.execute("UPDATE chk_members SET device_jti=NULL "
                        "WHERE email=%s AND device_jti=%s", (email, jti))
            cur.execute("DELETE FROM chk_member_sessions WHERE jti=%s",
                        (jti,))
            conn.commit()
        return
    def revoke(data):
        if email:
            lst = data.get("member_sessions", {}).get(email) or []
            data["member_sessions"][email] = [
                x for x in lst if x.get("jti") != jti]
        data["revoked"][jti] = int(time.time())
        data["locked"].pop(jti, None)
        row = data["members"].get(email)
        if row and row.get("device_jti") == jti:
            row["device_jti"] = None
    data_update(revoke)


def store_add_record(entry):
    if DATABASE_URL:
        cutoff = int(time.time() - RECORDS_KEEP_DAYS * 86400)
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_records VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s) "
                "ON CONFLICT (id) DO NOTHING",
                (entry["id"], entry["time"], entry["event"], entry["role"],
                 entry["name"], entry["email"], entry["device"],
                 entry["browser"], entry["os"], entry["ip_hash"]))
            cur.execute("DELETE FROM chk_records WHERE time <= %s", (cutoff,))
            cur.execute("DELETE FROM chk_records WHERE id IN "
                        "(SELECT id FROM chk_records ORDER BY time DESC "
                        "OFFSET %s)", (RECORDS_MAX,))
            conn.commit()
        return
    def add(data):
        cutoff = time.time() - RECORDS_KEEP_DAYS * 86400
        data["records"] = [r for r in data["records"] if r["time"] > cutoff]
        data["records"].append(entry)
        data["records"] = data["records"][-RECORDS_MAX:]
    data_update(add)


PRESENCE_ONLINE_SECONDS = 120


def store_presence(email, role, online=True):
    """Heartbeat: app open + periodic ping. last_seen server time."""
    email = (email or "").strip().lower()
    if not email:
        return
    now = int(time.time())
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_presence VALUES (%s,%s,%s,%s) "
                "ON CONFLICT (email) DO UPDATE SET role=EXCLUDED.role, "
                "last_seen=EXCLUDED.last_seen, online=EXCLUDED.online",
                (email, role or "", now, bool(online)))
            conn.commit()
        return
    def beat(data):
        data["presence"][email] = {"role": role or "", "last_seen": now,
                                   "online": bool(online)}
    data_update(beat)


def _clean_gdocs_state(body):
    docs = []
    for d in (body.get("docs") or [])[:200]:
        if isinstance(d, dict) and d.get("id"):
            docs.append({"id": str(d["id"])[:200],
                         "name": str(d.get("name") or "")[:300],
                         "mimeType": str(d.get("mimeType") or "")[:120]})
    profiles = []
    for pr in (body.get("profiles") or [])[:500]:
        if isinstance(pr, dict) and pr.get("docId"):
            profiles.append({
                "name": str(pr.get("name") or "")[:120],
                "docId": str(pr["docId"])[:200],
                "docName": str(pr.get("docName") or "")[:300],
                "docMime": str(pr.get("docMime") or "")[:120],
                "daily": max(1, min(1000, int(pr.get("daily") or 3)))})
    return {"connected": bool(body.get("connected")),
            "name": str(body.get("name") or "")[:200],
            "email": str(body.get("email") or "")[:200],
            "docs": docs, "profiles": profiles,
            "updated": int(time.time())}


def store_gdocs_get(email):
    email = (email or "").strip().lower()
    if not email:
        return None
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT connected,name,docs,profiles,updated,gemail "
                        "FROM chk_gdocs WHERE email=%s", (email,))
            row = cur.fetchone()
            if not row:
                return None
            return {"connected": bool(row[0]), "name": row[1] or "",
                    "docs": row[2] or [], "profiles": row[3] or [],
                    "updated": row[4] or 0, "email": row[5] or ""}
    return data_read(lambda d: d["gdocs"].get(email))


def store_gdocs_set(email, body):
    email = (email or "").strip().lower()
    state = _clean_gdocs_state(body or {})
    if not state["connected"]:
        state["docs"], state["profiles"], state["name"], state["email"] = [], [], "", ""
    if DATABASE_URL:
        import json as _json
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_gdocs (email,connected,name,docs,"
                "profiles,updated,gemail) VALUES (%s,%s,%s,%s::jsonb,"
                "%s::jsonb,%s,%s) ON CONFLICT (email) DO UPDATE SET "
                "connected=EXCLUDED.connected,name=EXCLUDED.name,"
                "docs=EXCLUDED.docs,profiles=EXCLUDED.profiles,"
                "updated=EXCLUDED.updated,gemail=EXCLUDED.gemail",
                (email, state["connected"], state["name"],
                 _json.dumps(state["docs"]),
                 _json.dumps(state["profiles"]), state["updated"],
                 state["email"]))
            conn.commit()
        return state
    def save(data):
        data["gdocs"][email] = state
        return state
    return data_update(save)


ACCOUNT_STATE_MAX_BYTES = 2_000_000
_ACCOUNT_STATE_SECRET_KEYS = ("password", "passwd", "token", "credential",
                              "secret", "authorization", "cookie")


def _strip_state_secrets(value):
    """Recursively drop any password/token/credential-like key so the
    synced blob can never carry secrets, whatever the client sends."""
    if isinstance(value, dict):
        return {k: _strip_state_secrets(v) for k, v in value.items()
                if not any(w in str(k).lower()
                           for w in _ACCOUNT_STATE_SECRET_KEYS)}
    if isinstance(value, list):
        return [_strip_state_secrets(v) for v in value]
    return value


def _clean_account_state(body):
    body = body if isinstance(body, dict) else {}
    raw = body.get("state") if isinstance(body.get("state"), dict) else {}
    state = {
        "settings": raw.get("settings")
        if isinstance(raw.get("settings"), dict) else {},
        "settingsUpdatedAt": int(raw.get("settingsUpdatedAt") or 0),
        "bulkProfiles": [p for p in (raw.get("bulkProfiles") or [])
                         if isinstance(p, dict) and p.get("name")][:2000],
        "directProfiles": [p for p in (raw.get("directProfiles") or [])
                           if isinstance(p, dict) and p.get("name")][:2000],
        "overrides": raw.get("overrides")
        if isinstance(raw.get("overrides"), dict) else {},
        "overridesMeta": raw.get("overridesMeta")
        if isinstance(raw.get("overridesMeta"), dict) else {},
        # Lifetime lock: EVERY synced field is kept server-side —
        # dropping these lost language, tombstones (deleted profiles
        # resurrected), doc archive, usage and history on other
        # devices.
        "settingsMeta": raw.get("settingsMeta")
        if isinstance(raw.get("settingsMeta"), dict) else {},
        "language": str(raw.get("language") or "")[:20],
        "languageUpdatedAt": int(raw.get("languageUpdatedAt") or 0),
        "profileTombstones": [t for t in
                              (raw.get("profileTombstones") or [])
                              if isinstance(t, dict)][:2000],
        "overridesDeleted": raw.get("overridesDeleted")
        if isinstance(raw.get("overridesDeleted"), dict) else {},
        "docTombstones": [t for t in (raw.get("docTombstones") or [])
                          if isinstance(t, dict)][:2000],
        "docArchive": [t for t in (raw.get("docArchive") or [])
                       if isinstance(t, dict)][:2000],
        "usage": raw.get("usage")
        if isinstance(raw.get("usage"), dict) else {},
        "history": [h for h in (raw.get("history") or [])
                    if isinstance(h, dict)][-500:],
    }
    state = _strip_state_secrets(state)
    updated = int(body.get("updatedAt") or raw.get("updatedAt") or 0)
    state["updatedAt"] = updated
    if len(json.dumps(state).encode("utf-8")) > ACCOUNT_STATE_MAX_BYTES:
        raise ValueError("Account state is too large.")
    return state


def _account_state_meaningful(state):
    if not isinstance(state, dict):
        return False
    return bool(state.get("bulkProfiles") or state.get("directProfiles")
                or state.get("overrides") or state.get("history")
                or state.get("docArchive")
                or int(state.get("settingsUpdatedAt") or 0) > 0
                or int(state.get("languageUpdatedAt") or 0) > 0)


def store_account_state_get(email):
    """Only ever the authenticated session's own row (email comes from
    the session server-side, never from the request body)."""
    email = (email or "").strip().lower()
    if not email:
        return None
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT state,updated,backup "
                        "FROM chk_account_state WHERE email=%s", (email,))
            row = cur.fetchone()
            if not row:
                return None
            state = row[0] if isinstance(row[0], dict) else {}
            # Lifetime lock: empty/corrupt main state restores the
            # last-good backup instead of wiping the account.
            if not _account_state_meaningful(state) and \
                    isinstance(row[2], dict) and \
                    _account_state_meaningful(row[2]):
                state = row[2]
            state.setdefault("updatedAt", row[1] or 0)
            return state
    def read(data):
        state = data["account_state"].get(email)
        if not _account_state_meaningful(state):
            backup = (data.get("account_state_backup") or {}).get(email)
            if _account_state_meaningful(backup):
                return backup
        return state
    return data_read(read)


def store_account_state_set(email, body):
    email = (email or "").strip().lower()
    if not email:
        raise ValueError("No account.")
    state = _clean_account_state(body or {})
    existing = store_account_state_get(email)
    # An empty/fresh device must never wipe the account's saved state,
    # and a stale push must never overwrite a newer merged state.
    if _account_state_meaningful(existing) and (
            not _account_state_meaningful(state)
            or int(state.get("updatedAt") or 0)
            < int(existing.get("updatedAt") or 0)):
        return {"ok": True, "ignored": True, "state": existing}
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_account_state "
                "(email,state,updated,backup) "
                "VALUES (%s,%s::jsonb,%s,%s::jsonb) "
                "ON CONFLICT (email) DO UPDATE SET "
                "backup=CASE WHEN chk_account_state.state "
                "IS DISTINCT FROM EXCLUDED.state "
                "THEN chk_account_state.state "
                "ELSE chk_account_state.backup END, "
                "state=EXCLUDED.state,updated=EXCLUDED.updated",
                (email, json.dumps(state), state["updatedAt"],
                 json.dumps(existing or {})))
            conn.commit()
        return {"ok": True, "ignored": False, "state": state}
    def save(data):
        if _account_state_meaningful(existing) and existing != state:
            data.setdefault("account_state_backup", {})[email] = existing
        data["account_state"][email] = state
        return {"ok": True, "ignored": False, "state": state}
    return data_update(save)


def store_settings_template_get():
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT settings,updated,updated_by "
                        "FROM chk_settings_template WHERE id=1")
            row = cur.fetchone()
            if not row:
                return None
            return {"settings": row[0] or {}, "updatedAt": row[1] or 0,
                    "updatedBy": row[2] or ""}
    return data_read(lambda d: d.get("settings_template"))


def store_settings_template_set(email, body):
    """Write is main/permanent-admin only (enforced in the route via
    the authenticated session). Settings only: any profile/credential
    keys in the body are dropped."""
    body = body if isinstance(body, dict) else {}
    raw = body.get("settings") if isinstance(body.get("settings"), dict) else {}
    settings = _strip_state_secrets(raw)
    for key in ("bulkProfiles", "directProfiles", "overrides", "done",
                "links", "history", "usage", "errors"):
        settings.pop(key, None)
    if len(json.dumps(settings).encode("utf-8")) > ACCOUNT_STATE_MAX_BYTES:
        raise ValueError("Settings template is too large.")
    existing_tpl = store_settings_template_get()
    if existing_tpl and existing_tpl.get("settings") and (
            not settings
            or int(body.get("updatedAt") or 0)
            < int(existing_tpl.get("updatedAt") or 0)):
        # Lifetime lock: empty/stale template never wipes settings.
        return existing_tpl
    template = {"settings": settings,
                "updatedAt": int(body.get("updatedAt") or 0)
                or int(time.time() * 1000),
                "updatedBy": (email or "").strip().lower()}
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_settings_template VALUES (1,%s::jsonb,%s,%s) "
                "ON CONFLICT (id) DO UPDATE SET "
                "settings=EXCLUDED.settings,updated=EXCLUDED.updated,"
                "updated_by=EXCLUDED.updated_by",
                (json.dumps(settings), template["updatedAt"],
                 template["updatedBy"]))
            conn.commit()
        return template
    def save(data):
        data["settings_template"] = template
        return template
    return data_update(save)


def _presence_view(row, now=None):
    now = now or time.time()
    if not row:
        return {"online": False, "last_seen": None}
    last = row.get("last_seen")
    return {"online": bool(row.get("online", True)) and bool(last)
            and (now - last) <= PRESENCE_ONLINE_SECONDS,
            "last_seen": last}


def store_presence_map(emails):
    """{email: {online,last_seen}} for the listed page only."""
    emails = [e for e in dict.fromkeys(emails) if e]
    if not emails:
        return {}
    now = time.time()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT email,last_seen,online FROM chk_presence "
                        "WHERE email = ANY(%s)", (emails,))
            return {r[0]: _presence_view(
                        {"last_seen": r[1], "online": r[2]}, now)
                    for r in cur.fetchall()}
    def build(data):
        return {e: _presence_view(data["presence"].get(e), now)
                for e in emails if e in data["presence"]}
    return data_read(build)


def store_main_presence():
    """Aggregate presence for the 2 main admins (emails never shown)."""
    now = time.time()
    rows = []
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT email,last_seen,online FROM chk_presence "
                        "WHERE role='admin'")
            rows = [{"email": r[0], "last_seen": r[1], "online": r[2]}
                    for r in cur.fetchall()]
    else:
        def build(data):
            return [{"email": e, **r}
                    for e, r in data["presence"].items()
                    if r.get("role") == "admin"]
        rows = data_read(build)
    mains = [r for r in rows if is_main_admin(r["email"])]
    if not mains:
        return {"online": False, "last_seen": None}
    last = max((r.get("last_seen") or 0) for r in mains) or None
    online = any(_presence_view(r, now)["online"] for r in mains)
    return {"online": online, "last_seen": last}


_sweep_at = [0]
_sweep_lock = threading.Lock()


def sweep_expired(force=False):
    """Muddat khatam = member/admin Gmail/record automatic remove.
    Lifetime + permanent main admins kabhi nahi. Sirf audit count
    rehta hai, Gmail record nahi rehta. Sessions revoke."""
    now = time.time()
    with _sweep_lock:
        if not force and now - _sweep_at[0] < 60:
            return 0
        _sweep_at[0] = now
    removed = []
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT email FROM chk_members "
                        "WHERE expires IS NOT NULL AND expires<=%s "
                        "AND COALESCE(removed,FALSE)=FALSE",
                        (int(now),))
            members = [r[0] for r in cur.fetchall()]
            cur.execute("SELECT email FROM chk_admins "
                        "WHERE expires IS NOT NULL AND expires<=%s "
                        "AND COALESCE(removed,FALSE)=FALSE",
                        (int(now),))
            admins = [r[0] for r in cur.fetchall()]
            removed = members + admins
            for email in removed:
                cur.execute("SELECT jti FROM chk_member_sessions "
                            "WHERE email=%s", (email,))
                for (jti,) in cur.fetchall():
                    cur.execute("INSERT INTO chk_revoked VALUES "
                                "(%s,%s) ON CONFLICT DO NOTHING",
                                (jti, int(now)))
                cur.execute("DELETE FROM chk_member_sessions "
                            "WHERE email=%s", (email,))
                cur.execute("DELETE FROM chk_presence WHERE email=%s",
                            (email,))
                cur.execute("DELETE FROM chk_gdocs WHERE email=%s",
                            (email,))
                cur.execute("DELETE FROM chk_records WHERE email=%s",
                            (email,))
            if members:
                cur.execute("DELETE FROM chk_members WHERE email "
                            "= ANY(%s)", (members,))
            if admins:
                cur.execute("DELETE FROM chk_admins WHERE email "
                            "= ANY(%s)", (admins,))
            if removed:
                cur.execute("INSERT INTO chk_meta VALUES "
                            "('expired_removed_total',%s) "
                            "ON CONFLICT (key) DO UPDATE SET value="
                            "(COALESCE(NULLIF(chk_meta.value,'')::bigint,0)"
                            "+%s)::text",
                            (str(len(removed)), len(removed)))
            conn.commit()
    else:
        def sweep(data):
            out = []
            for email, row in list(data["members"].items()):
                if (row.get("expires") and row["expires"] <= now
                        and not row.get("removed")):
                    out.append(email)
                    del data["members"][email]
            for email, row in list(data["admins"].items()):
                if (row.get("expires") and row["expires"] <= now
                        and not row.get("removed")):
                    out.append(email)
                    del data["admins"][email]
            for email in out:
                for sess in data["member_sessions"].pop(email, []):
                    data["revoked"][sess["jti"]] = int(now)
                data["presence"].pop(email, None)
                data["gdocs"].pop(email, None)
                data["records"] = [r for r in data["records"]
                                    if r.get("email") != email]
            data["expired_removed_total"] = (
                data.get("expired_removed_total", 0) + len(out))
            return out
        removed = data_update(sweep)
    if removed:
        _session_cache_clear()
    return len(removed)


def store_admin_state(search="", page=1, per_page=50):
    sweep_expired()
    page = max(1, page)
    per_page = min(200, max(1, per_page))
    offset = (page - 1) * per_page
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
            now_ts = time.time()
            cur.execute("SELECT COUNT(*) FILTER (WHERE expires IS NULL OR expires > %s),"
                        " COUNT(*) FILTER (WHERE expires IS NULL),"
                        " COUNT(*) FILTER (WHERE expires > %s AND expires <= %s)"
                        " FROM chk_members", (now_ts, now_ts, now_ts + 7 * 86400))
            _st = cur.fetchone()
            stats = {"active": _st[0], "lifetime": _st[1], "expiring_7d": _st[2],
                     "expired": total - _st[0]}
            cur.execute("SELECT plan, COUNT(*) FROM chk_members GROUP BY plan")
            stats["plans"] = {r[0] or "—": r[1] for r in cur.fetchall()}
            cur.execute("SELECT price FROM chk_members WHERE price IS NOT NULL AND price <> ''")
            import re as _re
            stats["revenue"] = sum(float(_re.sub(r"[^0-9.]", "", r[0]) or 0) for r in cur.fetchall())
            if search:
                cur.execute("SELECT COUNT(*) FROM chk_members "
                            "WHERE email ILIKE %s", ("%" + search + "%",))
                filtered = cur.fetchone()[0]
                cur.execute(
                    "SELECT email,plan,added,expires,price,note,device_limit,removed "
                    "FROM chk_members WHERE email ILIKE %s "
                    "ORDER BY email LIMIT %s OFFSET %s",
                    ("%" + search + "%", per_page, offset))
            else:
                filtered = total
                cur.execute(
                    "SELECT email,plan,added,expires,price,note,device_limit,removed "
                    "FROM chk_members ORDER BY added DESC NULLS LAST, email "
                    "LIMIT %s OFFSET %s", (per_page, offset))
            members = [{"email": r[0], "plan": r[1] or "", "added": r[2],
                        "expires": r[3], "price": r[4] or "",
                        "note": r[5] or "", "device_limit": r[6] if len(r)>6 and r[6] is not None else 1,
                        "removed": bool(r[7]) if len(r) > 7 else False,
                        "active": (r[3] is None or r[3] > time.time())
                        and not (len(r) > 7 and r[7])}
                       for r in cur.fetchall()]
            cur.execute("SELECT email,added,expires,removed FROM chk_admins ORDER BY email")
            added_admins = cur.fetchall()
            cur.execute("SELECT value FROM chk_meta WHERE key='admin_limit'")
            row = cur.fetchone()
            limit = int(row[0]) if row else DEFAULT_ADMIN_LIMIT
    else:
        def build(data):
            items = sorted(data["members"].items(),
                           key=lambda kv: -(kv[1].get("added") or 0))
            total = len(items)
            if search:
                items = [(e, r) for e, r in items if search in e]
            filtered = len(items)
            members = [{"email": e, "plan": r.get("plan", ""),
                        "added": r.get("added"), "expires": r.get("expires"),
                        "price": r.get("price", ""), "note": r.get("note", ""),
                        "device_limit": r.get("device_limit", 1),
                        "removed": bool(r.get("removed")),
                        "active": member_active(r)
                        and not r.get("removed")}
                       for e, r in items[offset:offset + per_page]]
            added_admins = [(e, r.get("added"), r.get("expires"),
                             bool(r.get("removed")))
                            for e, r in sorted(data["admins"].items())]
            now_ts = time.time()
            allr = [r for e, r in data["members"].items()]
            stats = {"active": sum(1 for r in allr if member_active(r)),
                     "lifetime": sum(1 for r in allr if not r.get("expires")),
                     "expiring_7d": sum(1 for r in allr if r.get("expires") and now_ts < r["expires"] <= now_ts + 7 * 86400)}
            stats["expired"] = len(allr) - stats["active"]
            import re as _re
            stats["revenue"] = sum(float(_re.sub(r"[^0-9.]", "", str(r.get("price") or "")) or 0) for r in allr)
            stats["plans"] = {}
            for r in allr:
                stats["plans"][r.get("plan") or "—"] = stats["plans"].get(r.get("plan") or "—", 0) + 1
            return total, filtered, members, added_admins, data["admin_limit"], stats
        total, filtered, members, added_admins, limit, stats = data_read(build)
    presence = store_presence_map(
        [m["email"] for m in members] + [e for e, a, x, _r in added_admins])
    for m in members:
        view = presence.get(m["email"], {"online": False, "last_seen": None})
        m["plan_active"] = m["active"]
        m["online"] = bool(view["online"] and m["active"])
        m["last_seen"] = view["last_seen"]
    main_presence = store_main_presence()
    admins = [{"email": None, "main": True, "label": "Main Admin 1",
               "online": main_presence["online"],
               "last_seen": main_presence["last_seen"]},
              {"email": None, "main": True, "label": "Main Admin 2",
               "online": main_presence["online"],
               "last_seen": main_presence["last_seen"]}]
    admins += [{"email": e, "main": False, "added": a, "expires": x,
                "removed": bool(rm),
                "active": (x is None or x > time.time()) and not rm,
                "plan_active": (x is None or x > time.time()) and not rm,
                "online": bool(presence.get(e, {}).get("online")
                               and (x is None or x > time.time())
                               and not rm),
                "last_seen": presence.get(e, {}).get("last_seen")}
               for e, a, x, rm in added_admins]
    return {"members": members, "admins": admins,
            "admin_count": 2 + len(added_admins), "admin_limit": limit,
            "member_count": total, "filtered_count": filtered,
            "page": page, "per_page": per_page, "stats": stats,
            "pages": max(1, -(-filtered // per_page))}


def store_member_add(email, plan, expires, price, note, device_limit=1):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT 1 FROM chk_admins WHERE email=%s", (email,))
            if cur.fetchone():
                raise ValueError("This Gmail is already an Admin.")
            cur.execute(
                "INSERT INTO chk_members (email,plan,added,expires,price,note,device_jti,device_limit) VALUES (%s,%s,%s,%s,%s,%s,NULL,%s) "
                "ON CONFLICT (email) DO UPDATE SET plan=EXCLUDED.plan, "
                "added=EXCLUDED.added, expires=EXCLUDED.expires, "
                "price=EXCLUDED.price, note=EXCLUDED.note, device_jti=NULL, "
                "device_limit=EXCLUDED.device_limit",
                (email, plan, int(time.time()), expires, price, note,
                 _clean_device_limit(device_limit)))
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
            now_ts = time.time()
            cur.execute("SELECT COUNT(*) FILTER (WHERE expires IS NULL OR expires > %s),"
                        " COUNT(*) FILTER (WHERE expires IS NULL),"
                        " COUNT(*) FILTER (WHERE expires > %s AND expires <= %s)"
                        " FROM chk_members", (now_ts, now_ts, now_ts + 7 * 86400))
            _st = cur.fetchone()
            stats = {"active": _st[0], "lifetime": _st[1], "expiring_7d": _st[2],
                     "expired": total - _st[0]}
            cur.execute("SELECT plan, COUNT(*) FROM chk_members GROUP BY plan")
            stats["plans"] = {r[0] or "—": r[1] for r in cur.fetchall()}
            cur.execute("SELECT price FROM chk_members WHERE price IS NOT NULL AND price <> ''")
            import re as _re
            stats["revenue"] = sum(float(_re.sub(r"[^0-9.]", "", r[0]) or 0) for r in cur.fetchall())
            conn.commit()
            return {"ok": True, "member_count": total}
    def add(data):
        if email in data["admins"]:
            raise ValueError("This Gmail is already an Admin.")
        data["members"][email] = {"plan": plan, "added": int(time.time()),
                                  "expires": expires, "price": price,
                                  "note": note, "device_jti": None,
                                  "device_limit": _clean_device_limit(
                                      device_limit)}
        return {"ok": True, "member_count": len(data["members"])}
    return data_update(add)


def store_members_bulk(emails, plan, expires, price, note):
    """Bulk add (CSV / many Gmails). Duplicates skipped, never overwrite
    an existing member's remaining time. Returns honest counts."""
    _session_cache_clear()
    now = int(time.time())
    if DATABASE_URL:
        added = 0
        with _Db() as conn, conn.cursor() as cur:
            for i in range(0, len(emails), 1000):
                chunk = emails[i:i + 1000]
                cur.executemany(
                    "INSERT INTO chk_members (email,plan,added,expires,price,note,device_jti,device_limit) VALUES (%s,%s,%s,%s,%s,%s,NULL,%s) "
                    "ON CONFLICT (email) DO NOTHING",
                    [(e, plan, now, expires, price, note, 1) for e in chunk])
                added += max(0, cur.rowcount or 0)
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
            now_ts = time.time()
            cur.execute("SELECT COUNT(*) FILTER (WHERE expires IS NULL OR expires > %s),"
                        " COUNT(*) FILTER (WHERE expires IS NULL),"
                        " COUNT(*) FILTER (WHERE expires > %s AND expires <= %s)"
                        " FROM chk_members", (now_ts, now_ts, now_ts + 7 * 86400))
            _st = cur.fetchone()
            stats = {"active": _st[0], "lifetime": _st[1], "expiring_7d": _st[2],
                     "expired": total - _st[0]}
            cur.execute("SELECT plan, COUNT(*) FROM chk_members GROUP BY plan")
            stats["plans"] = {r[0] or "—": r[1] for r in cur.fetchall()}
            cur.execute("SELECT price FROM chk_members WHERE price IS NOT NULL AND price <> ''")
            import re as _re
            stats["revenue"] = sum(float(_re.sub(r"[^0-9.]", "", r[0]) or 0) for r in cur.fetchall())
            conn.commit()
        return added, total
    def add(data):
        added = 0
        for e in emails:
            if e not in data["members"] and e not in data["admins"]:
                data["members"][e] = {"plan": plan, "added": now,
                                      "expires": expires, "price": price,
                                      "note": note, "device_jti": None}
                added += 1
        return added, len(data["members"])
    return data_update(add)


def store_member_extend(email, body, days_fn):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT expires,price FROM chk_members WHERE email=%s "
                        "FOR UPDATE", (email,))
            row = cur.fetchone()
            if not row:
                raise ValueError("This member was not found.")
            if body.get("lifetime"):
                expires = None
            elif "days" in body:
                base = max(row[0] or 0, time.time())
                expires = int(base + days_fn(body) * 86400)
            else:
                expires = row[0]
            price = (str(body["price"]).strip()[:60]
                     if str(body.get("price") or "").strip() else row[1])
            if "device_limit" in body:
                cur.execute(
                    "UPDATE chk_members SET expires=%s, "
                    "plan=COALESCE(NULLIF(%s,''),plan), price=%s, "
                    "note=COALESCE(NULLIF(%s,''),note), "
                    "device_limit=%s WHERE email=%s",
                    (expires, str(body.get("plan") or "")[:40], price,
                     str(body.get("note") or "").strip()[:200],
                     _clean_device_limit(body.get("device_limit")), email))
            else:
                cur.execute(
                    "UPDATE chk_members SET expires=%s, "
                    "plan=COALESCE(NULLIF(%s,''),plan), price=%s, "
                    "note=COALESCE(NULLIF(%s,''),note) WHERE email=%s",
                    (expires, str(body.get("plan") or "")[:40], price,
                     str(body.get("note") or "").strip()[:200], email))
            conn.commit()
            return {"ok": True, "expires": expires, "price": price or ""}
    def extend(data):
        row = data["members"].get(email)
        if not row:
            raise ValueError("This member was not found.")
        if body.get("lifetime"):
            row["expires"] = None
        elif "days" in body:
            base = max(row.get("expires") or 0, time.time())
            row["expires"] = int(base + days_fn(body) * 86400)
        if "device_limit" in body:
            row["device_limit"] = _clean_device_limit(
                body.get("device_limit"))
        if body.get("plan"):
            row["plan"] = str(body["plan"])[:40]
        if str(body.get("price") or "").strip():
            row["price"] = str(body["price"]).strip()[:60]
        if str(body.get("note") or "").strip():
            row["note"] = str(body["note"]).strip()[:200]
        return {"ok": True, "expires": row["expires"],
                "price": row.get("price", "")}
    return data_update(extend)


def store_member_remove(email):
    """Remove = sirf access band. Detail record rehta hai, Edit se
    access wapas ON ho sakta hai. Delete record hamesha ke liye
    khatam karta hai (store_member_delete)."""
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("UPDATE chk_members SET removed=TRUE, "
                        "device_jti=NULL WHERE email=%s", (email,))
            if not cur.rowcount:
                raise ValueError("This member was not found.")
            conn.commit()
            return {"ok": True, "removed": True}
    def remove(data):
        if email not in data["members"]:
            raise ValueError("This member was not found.")
        data["members"][email]["removed"] = True
        data["members"][email]["device_jti"] = None
        return {"ok": True, "removed": True}
    return data_update(remove)


def store_member_edit(email, body):
    """Admin Edit: saved detail jo marzi badlo — Gmail, note, plan,
    Amount Paid, device limit, expiry (Lifetime ya date), access
    ON/OFF. Khali note/price bhi save hota hai (clear ho sakta hai)."""
    _session_cache_clear()
    new_email = str(body.get("new_email") or email).strip().lower()
    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", new_email):
        raise ValueError("Please enter a valid Gmail address.")
    if is_main_admin(new_email):
        raise ValueError("This Gmail is already a Main Admin.")
    plan = str(body.get("plan") or "Premium")[:40]
    price = str(body.get("price") or "")[:60]
    note = str(body.get("note") or "")[:200]
    device_limit = _clean_device_limit(body.get("device_limit", 1))
    removed = not bool(body.get("access_on", True))
    if body.get("lifetime"):
        expires = None
    elif body.get("expires"):
        expires = int(body["expires"])
    else:
        expires = "keep"
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT expires FROM chk_members WHERE email=%s "
                        "FOR UPDATE", (email,))
            row = cur.fetchone()
            if not row:
                raise ValueError("This member was not found.")
            if new_email != email:
                cur.execute("SELECT 1 FROM chk_members WHERE email=%s",
                            (new_email,))
                if cur.fetchone():
                    raise ValueError("This Gmail is already a Member.")
                cur.execute("SELECT 1 FROM chk_admins WHERE email=%s",
                            (new_email,))
                if cur.fetchone():
                    raise ValueError("This Gmail is already an Admin.")
            cur.execute(
                "UPDATE chk_members SET email=%s, plan=%s, price=%s, "
                "note=%s, device_limit=%s, removed=%s, expires=%s, "
                "device_jti=CASE WHEN %s THEN NULL ELSE device_jti END "
                "WHERE email=%s",
                (new_email, plan, price, note, device_limit, removed,
                 row[0] if expires == "keep" else expires,
                 removed or new_email != email, email))
            conn.commit()
            return {"ok": True, "email": new_email}
    def edit(data):
        row = data["members"].get(email)
        if not row:
            raise ValueError("This member was not found.")
        if new_email != email:
            if new_email in data["members"]:
                raise ValueError("This Gmail is already a Member.")
            if new_email in data["admins"]:
                raise ValueError("This Gmail is already an Admin.")
            data["members"][new_email] = data["members"].pop(email)
            row = data["members"][new_email]
        row.update({"plan": plan, "price": price, "note": note,
                    "device_limit": device_limit, "removed": removed})
        if expires != "keep":
            row["expires"] = expires
        if removed or new_email != email:
            row["device_jti"] = None
        return {"ok": True, "email": new_email}
    return data_update(edit)


def store_member_delete(email):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("DELETE FROM chk_members WHERE email=%s", (email,))
            if not cur.rowcount:
                raise ValueError("This member was not found.")
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
            now_ts = time.time()
            cur.execute("SELECT COUNT(*) FILTER (WHERE expires IS NULL OR expires > %s),"
                        " COUNT(*) FILTER (WHERE expires IS NULL),"
                        " COUNT(*) FILTER (WHERE expires > %s AND expires <= %s)"
                        " FROM chk_members", (now_ts, now_ts, now_ts + 7 * 86400))
            _st = cur.fetchone()
            stats = {"active": _st[0], "lifetime": _st[1], "expiring_7d": _st[2],
                     "expired": total - _st[0]}
            cur.execute("SELECT plan, COUNT(*) FROM chk_members GROUP BY plan")
            stats["plans"] = {r[0] or "—": r[1] for r in cur.fetchall()}
            cur.execute("SELECT price FROM chk_members WHERE price IS NOT NULL AND price <> ''")
            import re as _re
            stats["revenue"] = sum(float(_re.sub(r"[^0-9.]", "", r[0]) or 0) for r in cur.fetchall())
            conn.commit()
            return {"ok": True, "member_count": total}
    def remove(data):
        if email not in data["members"]:
            raise ValueError("This member was not found.")
        del data["members"][email]
        return {"ok": True, "member_count": len(data["members"])}
    return data_update(remove)


def store_admin_add(email, added_by, expires=None):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT pg_advisory_xact_lock(424242)")
            cur.execute("SELECT expires,removed FROM chk_admins "
                        "WHERE email=%s", (email,))
            existing = cur.fetchone()
            if existing and not existing[1] and (existing[0] is None
                             or existing[0] > time.time()):
                raise ValueError("This Gmail is already an Admin.")
            cur.execute("SELECT COUNT(*) FROM chk_admins")
            count = cur.fetchone()[0]
            cur.execute("SELECT value FROM chk_meta WHERE key='admin_limit'")
            row = cur.fetchone()
            limit = int(row[0]) if row else DEFAULT_ADMIN_LIMIT
            if not existing and 2 + count >= limit:
                raise ValueError("The Admin limit is full. A Main Admin can "
                                 "increase the limit first.")
            cur.execute(
                "INSERT INTO chk_admins "
                "(email,added,added_by,expires,removed) "
                "VALUES (%s,%s,%s,%s,FALSE) "
                "ON CONFLICT (email) DO UPDATE SET added=EXCLUDED.added, "
                "added_by=EXCLUDED.added_by, expires=EXCLUDED.expires, "
                "removed=FALSE",
                (email, int(time.time()), added_by, expires))
            cur.execute("DELETE FROM chk_members WHERE email=%s", (email,))
            conn.commit()
            return {"ok": True, "expires": expires,
                    "admin_count": 2 + count + (0 if existing else 1),
                    "admin_limit": limit}
    def add_admin(data):
        existing = data["admins"].get(email)
        if existing and not existing.get("removed") and (
                existing.get("expires") is None
                or existing.get("expires") > time.time()):
            raise ValueError("This Gmail is already an Admin.")
        if not existing and 2 + len(data["admins"]) >= data["admin_limit"]:
            raise ValueError("The Admin limit is full. A Main Admin can "
                             "increase the limit first.")
        data["admins"][email] = {"added": int(time.time()),
                                 "added_by": added_by,
                                 "expires": expires, "removed": False}
        data["members"].pop(email, None)
        return {"ok": True, "expires": expires,
                "admin_count": 2 + len(data["admins"]),
                "admin_limit": data["admin_limit"]}
    return data_update(add_admin)


def store_admin_extend(email, body, days_fn):
    """Extend an added Admin or make Lifetime (main admins permanent)."""
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT expires FROM chk_admins WHERE email=%s "
                        "FOR UPDATE", (email,))
            row = cur.fetchone()
            if not row:
                raise ValueError("This Admin was not found.")
            if body.get("lifetime"):
                expires = None
            else:
                base = max(row[0] or 0, time.time())
                expires = int(base + days_fn(body) * 86400)
            cur.execute("UPDATE chk_admins SET expires=%s WHERE email=%s",
                        (expires, email))
            conn.commit()
            return {"ok": True, "expires": expires}
    def extend(data):
        row = data["admins"].get(email)
        if not row:
            raise ValueError("This Admin was not found.")
        if body.get("lifetime"):
            row["expires"] = None
        else:
            base = max(row.get("expires") or 0, time.time())
            row["expires"] = int(base + days_fn(body) * 86400)
        return {"ok": True, "expires": row["expires"]}
    return data_update(extend)


def store_admin_remove(email):
    """Remove = sirf admin access band. Detail record rehta hai,
    Edit se access wapas ON ho sakta hai. Delete record hamesha
    ke liye khatam karta hai (store_admin_delete)."""
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("UPDATE chk_admins SET removed=TRUE "
                        "WHERE email=%s", (email,))
            if not cur.rowcount:
                raise ValueError("This Admin was not found.")
            cur.execute("SELECT COUNT(*) FROM chk_admins")
            count = cur.fetchone()[0]
            conn.commit()
            return {"ok": True, "removed": True,
                    "admin_count": 2 + count}
    def remove_admin(data):
        if email not in data["admins"]:
            raise ValueError("This Admin was not found.")
        data["admins"][email]["removed"] = True
        return {"ok": True, "removed": True,
                "admin_count": 2 + len(data["admins"])}
    return data_update(remove_admin)


def store_admin_edit(email, body):
    """Admin Edit: saved detail jo marzi badlo — Gmail, expiry
    (Lifetime ya date), access ON/OFF. Main Admins yahan kabhi
    nahi aatay (endpoint par bhi roka jata hai)."""
    _session_cache_clear()
    if is_main_admin(email):
        raise ValueError("A Main Admin cannot be edited.")
    new_email = str(body.get("new_email") or email).strip().lower()
    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", new_email):
        raise ValueError("Please enter a valid Gmail address.")
    if is_main_admin(new_email):
        raise ValueError("This Gmail is already a Main Admin.")
    removed = not bool(body.get("access_on", True))
    if body.get("lifetime"):
        expires = None
    elif body.get("expires"):
        expires = int(body["expires"])
    else:
        expires = "keep"
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT expires FROM chk_admins WHERE email=%s "
                        "FOR UPDATE", (email,))
            row = cur.fetchone()
            if not row:
                raise ValueError("This Admin was not found.")
            if new_email != email:
                cur.execute("SELECT 1 FROM chk_admins WHERE email=%s",
                            (new_email,))
                if cur.fetchone():
                    raise ValueError("This Gmail is already an Admin.")
                cur.execute("SELECT 1 FROM chk_members WHERE email=%s",
                            (new_email,))
                if cur.fetchone():
                    raise ValueError("This Gmail is already a Member.")
            cur.execute(
                "UPDATE chk_admins SET email=%s, removed=%s, "
                "expires=%s WHERE email=%s",
                (new_email, removed,
                 row[0] if expires == "keep" else expires, email))
            conn.commit()
            return {"ok": True, "email": new_email}
    def edit(data):
        row = data["admins"].get(email)
        if not row:
            raise ValueError("This Admin was not found.")
        if new_email != email:
            if new_email in data["admins"]:
                raise ValueError("This Gmail is already an Admin.")
            if new_email in data["members"]:
                raise ValueError("This Gmail is already a Member.")
            data["admins"][new_email] = data["admins"].pop(email)
            row = data["admins"][new_email]
        row["removed"] = removed
        if expires != "keep":
            row["expires"] = expires
        return {"ok": True, "email": new_email}
    return data_update(edit)


def store_admin_delete(email):
    """Delete = admin record/detail hamesha ke liye khatam."""
    _session_cache_clear()
    if is_main_admin(email):
        raise ValueError("A Main Admin cannot be deleted.")
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("DELETE FROM chk_admins WHERE email=%s", (email,))
            if not cur.rowcount:
                raise ValueError("This Admin was not found.")
            cur.execute("SELECT COUNT(*) FROM chk_admins")
            count = cur.fetchone()[0]
            conn.commit()
            return {"ok": True, "admin_count": 2 + count}
    def delete_admin(data):
        if email not in data["admins"]:
            raise ValueError("This Admin was not found.")
        del data["admins"][email]
        return {"ok": True, "admin_count": 2 + len(data["admins"])}
    return data_update(delete_admin)


def store_set_limit(limit):
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("INSERT INTO chk_meta VALUES ('admin_limit',%s) "
                        "ON CONFLICT (key) DO UPDATE SET value=EXCLUDED.value",
                        (str(limit),))
            cur.execute("SELECT COUNT(*) FROM chk_admins")
            count = cur.fetchone()[0]
            conn.commit()
            return {"ok": True, "admin_limit": limit,
                    "admin_count": 2 + count}
    def set_limit(data):
        data["admin_limit"] = limit
        return {"ok": True, "admin_limit": limit,
                "admin_count": 2 + len(data["admins"])}
    return data_update(set_limit)


def store_records():
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT COUNT(*) FROM chk_records")
            total = cur.fetchone()[0]
            cur.execute("SELECT id,time,event,role,name,email,device,"
                        "browser,os FROM chk_records ORDER BY time DESC "
                        "LIMIT 300")
            records = [{"id": r[0], "time": r[1], "event": r[2],
                        "role": r[3], "name": r[4], "email": r[5],
                        "device": r[6], "browser": r[7], "os": r[8]}
                       for r in cur.fetchall()]
            cur.execute(
                "SELECT COALESCE(NULLIF(email,''),event), MAX(email), "
                "MAX(name), MAX(role), COUNT(*), MAX(time) "
                "FROM chk_records GROUP BY 1 ORDER BY 6 DESC LIMIT 300")
            accounts = [{"key": r[0], "email": r[1] or "", "name": r[2] or "",
                         "role": r[3], "count": r[4], "last": r[5]}
                        for r in cur.fetchall()]
            return {"total": total, "records": records, "accounts": accounts}
    def build(data):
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
                                   key=lambda a: -a["last"])[:300]}
    return data_read(build)


def store_records_remove(record_id, key):
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            if record_id:
                cur.execute("DELETE FROM chk_records WHERE id=%s",
                            (record_id,))
            elif key:
                cur.execute("DELETE FROM chk_records WHERE "
                            "COALESCE(NULLIF(email,''),event)=%s", (key,))
            else:
                raise ValueError("Nothing was selected to remove.")
            removed = cur.rowcount
            conn.commit()
            return {"ok": True, "removed": removed}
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
    return data_update(remove_records)


def store_records_clear():
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("DELETE FROM chk_records")
            conn.commit()
        return
    data_update(lambda d: d.__setitem__("records", []))


# --- Your Record: per-Gmail activity records ---
USER_RECORDS_MAX = 1000  # per Gmail, newest kept
USER_RECORD_KINDS = {"login", "logout", "google_connect",
                     "google_disconnect", "docs_loaded",
                     "download_started", "download_completed",
                     "app_open", "settings_changed",
                     "profile_added", "profile_removed"}


def _clean_record_detail(detail):
    text = re.sub(r"[\x00-\x1f\x7f]+", " ", str(detail or ""))
    # Never store secrets, even if a client sends them by mistake.
    text = re.sub(r"(?i)(password|passwd|token|secret|otp|code)"
                  r"\s*[:=]\s*\S+", r"\1: [hidden]", text)
    return text.strip()[:1000]


def store_user_record_add(email, kind, detail):
    """Add one record for THIS Gmail only. Returns the entry or None."""
    email = str(email or "").strip().lower()
    kind = str(kind or "").strip().lower()
    if not email or kind not in USER_RECORD_KINDS:
        return None
    entry = {"id": uuid.uuid4().hex, "email": email,
             "ts": int(time.time() * 1000000), "kind": kind,
             "detail": _clean_record_detail(detail)}
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_user_records VALUES (%s,%s,%s,%s,%s) "
                "ON CONFLICT (id) DO NOTHING",
                (entry["id"], email, entry["ts"], kind, entry["detail"]))
            cur.execute(
                "DELETE FROM chk_user_records WHERE email=%s AND id IN "
                "(SELECT id FROM chk_user_records WHERE email=%s "
                "ORDER BY ts DESC, id DESC OFFSET %s)",
                (email, email, USER_RECORDS_MAX))
            conn.commit()
        return entry

    def add(data):
        rows = [r for r in data.get("user_records", [])
                if isinstance(r, dict)]
        rows.append(entry)
        mine = [r for r in rows if r.get("email") == email]
        if len(mine) > USER_RECORDS_MAX:
            drop = {r["id"] for r in
                    sorted(mine, key=lambda r: r.get("ts") or 0)
                    [:len(mine) - USER_RECORDS_MAX]}
            rows = [r for r in rows if r.get("id") not in drop]
        data["user_records"] = rows
        return entry
    return data_update(add)


def store_user_records_list(email, limit=USER_RECORDS_MAX):
    email = str(email or "").strip().lower()
    if not email:
        return []
    limit = max(1, min(USER_RECORDS_MAX, int(limit or USER_RECORDS_MAX)))
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "SELECT id,ts,kind,detail FROM chk_user_records "
                "WHERE email=%s ORDER BY ts DESC, id DESC LIMIT %s",
                (email, limit))
            return [{"id": r[0], "ts": r[1], "kind": r[2],
                     "detail": r[3] or ""} for r in cur.fetchall()]

    def build(data):
        rows = [r for r in data.get("user_records", [])
                if isinstance(r, dict) and r.get("email") == email]
        rows.sort(key=lambda r: r.get("ts") or 0, reverse=True)
        return [{"id": r.get("id"), "ts": r.get("ts"),
                 "kind": r.get("kind"), "detail": r.get("detail") or ""}
                for r in rows[:limit]]
    return data_read(build)


def store_user_records_delete(email, ids=None, clear_all=False):
    """Delete own records only: selected ids, or all. Returns count."""
    email = str(email or "").strip().lower()
    if not email:
        return 0
    ids = [str(i)[:64] for i in (ids or [])
           if isinstance(i, (str, int)) and str(i).strip()][:USER_RECORDS_MAX]
    if not clear_all and not ids:
        return 0
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            if clear_all:
                cur.execute(
                    "DELETE FROM chk_user_records WHERE email=%s",
                    (email,))
            else:
                marks = ",".join(["%s"] * len(ids))
                cur.execute(
                    "DELETE FROM chk_user_records WHERE email=%s "
                    "AND id IN (" + marks + ")", (email, *ids))
            removed = cur.rowcount
            conn.commit()
            return removed

    def delete(data):
        rows = [r for r in data.get("user_records", [])
                if isinstance(r, dict)]
        if clear_all:
            kept = [r for r in rows if r.get("email") != email]
        else:
            idset = set(ids)
            kept = [r for r in rows
                    if not (r.get("email") == email
                            and r.get("id") in idset)]
        data["user_records"] = kept
        return len(rows) - len(kept)
    return data_update(delete)


# --- Rate limits / concurrency ---
def _env_int(name, default):
    try:
        return max(1, int(os.environ.get(name, str(default))))
    except Exception:
        return default


# All-at-once downloading: a member may start 400 downloads in one
# click, so per-IP download/API limits must never re-impose a small
# gate. Downloads are authenticated; abuse control is the fair queue
# below + auth rate limit. All limits env-tunable per instance.
RATE_LIMITS = {"api": (_env_int("CHK_RATE_API", 6000), 60),
               "download": (_env_int("CHK_RATE_DOWNLOAD", 100000), 60),
               "auth": (_env_int("CHK_RATE_AUTH", 60), 60),
               "admin": (_env_int("CHK_RATE_ADMIN", 6000), 60)}
_rate = collections.defaultdict(list)
_rate_lock = threading.Lock()
class FairDownloadGate:
    """FIFO fair queue for downloads (all-at-once, no small gate).

    Every authenticated download request is ACCEPTED and starts in
    the client immediately; up to `capacity` stream at once on this
    instance and the rest wait their turn in arrival order instead
    of being rejected with a busy error. Capacity is env-tunable;
    add instances/workers to raise total capacity (stateless: the
    gate is per-instance, sessions/members live in the database).
    """

    # Slot jis par itni der se koi activity (byte write) nahi hui,
    # woh dead samjha jata hai aur reclaim ho jata hai — dead
    # connections capacity hamesha ke liye band nahi kar sakteen.
    SLOT_IDLE_SECONDS = _env_int("CHK_DOWNLOAD_SLOT_IDLE_SECONDS", 120)

    def __init__(self, capacity, wait_seconds):
        self.capacity = max(1, capacity)
        self.wait_seconds = max(0, wait_seconds)
        self._active = 0
        self._slots = {}  # ticket -> last activity time
        self._queue = collections.deque()
        self._cond = threading.Condition()

    def _reclaim_dead_locked(self):
        now = time.time()
        dead = [t for t, seen in self._slots.items()
                if now - seen > self.SLOT_IDLE_SECONDS]
        for ticket in dead:
            del self._slots[ticket]
            self._active = max(0, self._active - 1)
        if dead:
            self._cond.notify_all()
        return len(dead)

    def acquire(self, client_gone=None):
        ticket = object()
        deadline = time.time() + self.wait_seconds
        with self._cond:
            self._queue.append(ticket)
            try:
                while True:
                    self._reclaim_dead_locked()
                    if (self._queue[0] is ticket
                            and self._active < self.capacity):
                        self._queue.popleft()
                        self._active += 1
                        self._slots[ticket] = time.time()
                        self._cond.notify_all()
                        return ticket
                    remaining = deadline - time.time()
                    if remaining <= 0:
                        return None
                    self._cond.wait(timeout=min(5.0, remaining))
                    if client_gone is not None and client_gone():
                        return None
            finally:
                try:
                    self._queue.remove(ticket)
                except ValueError:
                    pass
                self._cond.notify_all()

    def touch(self, ticket):
        if ticket is None:
            return
        with self._cond:
            if ticket in self._slots:
                self._slots[ticket] = time.time()

    def release(self, ticket=None):
        with self._cond:
            if ticket is not None:
                if ticket not in self._slots:
                    return  # pehle hi reclaim ho chuka, double count nahi
                del self._slots[ticket]
            self._active = max(0, self._active - 1)
            self._cond.notify_all()

    def stats(self):
        with self._cond:
            return {"active": self._active, "waiting": len(self._queue),
                    "capacity": self.capacity}


_ffmpeg_slots = threading.BoundedSemaphore(
    max(1, _env_int("CHK_FFMPEG_CONCURRENCY", 1)))
# Clips speed (owner 2026-12-31, Doc jitna tez): clean-clip parts
# are light (plain ultrafast cut, <=1280 height, 1 thread), so up
# to 3 parts encode in parallel like Doc/Bulk downloads run 6 at
# once, instead of queueing behind one ffmpeg slot. Weighted
# units keep memory safe on 512MB: total 3 units, a clean clip
# takes 1, every heavy job (enhance/logo/captions/audio) takes
# all 3, so 3 clips OR 1 heavy job run, never both together.
_FFMPEG_UNITS_TOTAL = max(1, _env_int("CHK_CLIP_PARALLEL", 3))
_ffmpeg_units = threading.BoundedSemaphore(_FFMPEG_UNITS_TOTAL)
_download_gate = FairDownloadGate(
    _env_int("CHK_DOWNLOAD_CONCURRENCY", 6),
    _env_int("CHK_DOWNLOAD_WAIT_SECONDS", 900))

# YouTube Clips client-fetch pipeline (v161): Render's IP is
# bot-blocked by YouTube/Invidious/Piped, so the owner's browser
# fetches the source bytes (companion local proxy, CORS *) and
# uploads them here once; the server cuts every exact part with
# the same clean-clip ffmpeg settings and serves parts back to
# the queue items. Entries are per-session-email, temp-dir only,
# and expire; source files are deleted as soon as cutting ends.
_CLIPS_UPLOAD_MAX = max(10, _env_int("CHK_CLIPS_UPLOAD_MAX_MB", 200)) \
    * 1024 * 1024
_CLIPS_JOBS = {}
_CLIPS_JOBS_LOCK = threading.Lock()
_CLIPS_JOB_TTL = 1800


def _clips_jobs_sweep():
    now = time.time()
    dead = []
    with _CLIPS_JOBS_LOCK:
        for jid, job in list(_CLIPS_JOBS.items()):
            if job.get("expires", 0) < now:
                dead.append(_CLIPS_JOBS.pop(jid))
    for job in dead:
        shutil.rmtree(job.get("dir") or "", ignore_errors=True)


def _probe_media_file(path):
    """(duration, height, has_audio) from ffprobe or ffmpeg -i."""
    ffprobe = shutil.which("ffprobe")
    if ffprobe:
        try:
            out = subprocess.run(
                [ffprobe, "-v", "error", "-show_entries",
                 "format=duration:stream=codec_type,height",
                 "-of", "json", path],
                capture_output=True, text=True, timeout=30)
            data = json.loads(out.stdout or "{}")
            dur = float((data.get("format") or {}).get("duration") or 0)
            height = 0
            has_audio = False
            for st in data.get("streams") or []:
                if st.get("codec_type") == "video":
                    height = max(height, int(st.get("height") or 0))
                elif st.get("codec_type") == "audio":
                    has_audio = True
            if dur > 0:
                return dur, height, has_audio
        except Exception:
            pass
    ffmpeg = ffmpeg_path()
    if not ffmpeg:
        return 0.0, 0, False
    try:
        out = subprocess.run([ffmpeg, "-i", path],
                             capture_output=True, text=True, timeout=30)
        text = (out.stderr or "") + (out.stdout or "")
        dur = 0.0
        m = re.search(r"Duration: (\d+):(\d+):([0-9.]+)", text)
        if m:
            dur = int(m.group(1)) * 3600 + int(m.group(2)) * 60 \
                + float(m.group(3))
        height = 0
        m = re.search(r"Video:.*? (\d{2,5})x(\d{2,5})", text)
        if m:
            height = int(m.group(2))
        return dur, height, "Audio:" in text
    except Exception:
        return 0.0, 0, False


def rate_ok(bucket, ip):
    limit, window = RATE_LIMITS[bucket]
    now = time.time()
    with _rate_lock:
        if len(_rate) > 50000:
            for key in [k for k, v in _rate.items()
                        if not v or now - v[-1] >= RATE_LIMITS[k[0]][1]]:
                del _rate[key]
            if len(_rate) > 100000:
                _rate.clear()
        hits = [t for t in _rate[(bucket, ip)] if now - t < window]
        if len(hits) >= limit:
            _rate[(bucket, ip)] = hits
            return False
        hits.append(now)
        _rate[(bucket, ip)] = hits
        return True


# --- SSRF-safe URL validation ---
BLOCKED_HOSTS = {"localhost", "metadata.google.internal", "instance-data"}


def validate_public_url(url, max_length=2048):
    """Return the URL if it is a public http(s) URL, else raise ValueError.

    The 2048 cap is for links a user pastes. Server-extracted media
    URLs are signed CDN/proxy URLs and can legitimately be longer:
    Invidious companion URLs for YFq-ZNLBYUg measured 2049-2191
    chars on 2026-12-27, so validating them with the user-link cap
    made every live download fail with "Invalid link." even though
    extraction had already proved bytes flow. Callers validating an
    extracted media URL pass a larger max_length; every other check
    (scheme, credentials, port, DNS/private-IP) is identical.
    """
    if not url or len(str(url)) > max_length:
        raise ValueError("Invalid link.")
    # Bare YouTube links pasted without a scheme (youtube.com/shorts/..,
    # www.youtube.com/.., youtu.be/..) are valid owner links, not
    # "Invalid link" — give them https:// before any check.
    url = normalize_youtube_url(str(url).strip())
    parsed = urlparse(url)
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
    return url


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def open_public(url, headers=None, timeout=30, max_redirects=5,
                max_length=16384):
    """Open a public URL, re-validating every redirect hop.

    Callers pass server-extracted media/thumbnail/subtitle/export
    URLs (a user-pasted link is validated with the 2048 cap before
    it ever reaches here), so the default length allowance is the
    signed-media-URL one. SSRF checks are unchanged.
    """
    current = validate_public_url(url, max_length=max_length)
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
                current = validate_public_url(urljoin(current, location),
                                              max_length=max_length)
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
    return store_access(email)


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


def _session_state_uncached(payload):
    """Validate a session payload against current access. Returns
    (ok, error_message, info_dict)."""
    if not payload:
        return False, "Please log in first.", {"code": "invalid_token"}
    jti = payload.get("jti", "")
    state = store_session_flags(jti)
    if state == "revoked":
        return False, "You have been logged out. Please log in again.", {"code": "revoked"}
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
        info["code"] = "not_added"
        return False, ("Your Gmail is not added. If you have not purchased a plan, "
                       "please contact us on WhatsApp."), info
    if current_role != role:
        info["code"] = "access_changed"
        return False, "Your access has changed. Please log in again.", info
    info["plan"] = (row or {}).get("plan", info["plan"])
    info["expires"] = (row or {}).get("expires")
    info["plan_status"] = plan_status(role, row)
    if role == "admin" and not info["main_admin"] and not member_active(row):
        info["code"] = "expired"
        return False, ("Your Admin access has expired. Please contact "
                       "the Main Admin to renew."), info
    if role == "member":
        if not member_active(row):
            info["code"] = "expired"
            return False, ("Your plan has expired. Please contact us on WhatsApp "
                           "to renew."), info
        if not store_member_session_ok(
                email, jti, row.get("device_limit", 1)):
            info["code"] = "other_device"
            return False, ("This Gmail was logged in on another device, so this "
                           "device has been logged out."), info
        info["plan"] = row.get("plan", "")
        info["expires"] = row.get("expires")
    return True, "", info


_session_state_impl = _session_state_uncached


def session_state(payload):
    """Validate a session. A temporary store/DB failure returns
    code="temporary" (HTTP 503 at the endpoint) so clients keep the
    saved login and show the password lock with a retry message —
    it must never look like a finished/revoked session. Failures are
    never cached, so recovery and re-added access apply immediately.
    Tokens are stateless HMAC signed with the env secret, so deploys
    and restarts do not invalidate existing sessions; only the
    DB-backed revoked/locked flags can finish a session."""
    if not payload:
        return _session_state_impl(payload)
    key = (payload.get("jti", ""), bool(payload.get("unlocked")),
           payload.get("role"), payload.get("email", ""))
    now = time.time()
    if SESSION_CACHE_TTL > 0:
        with _session_cache_lock:
            hit = _session_cache.get(key)
            if hit and now - hit[0] < SESSION_CACHE_TTL:
                return hit[1], hit[2], copy.deepcopy(hit[3])
    try:
        ok, message, info = _session_state_impl(payload)
    except Exception:
        return False, ("Connection problem. Your login is safe — "
                       "please try again in a moment."), {"code": "temporary"}
    if ok and SESSION_CACHE_TTL > 0:
        with _session_cache_lock:
            if len(_session_cache) > 50000:
                _session_cache.clear()
            _session_cache[key] = (now, ok, message, copy.deepcopy(info))
    return ok, message, info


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
    store_add_record(entry)


_google_cache = {}
_google_cache_lock = threading.Lock()


def verify_google_credential(credential):
    """Verify a Google ID token with Google. Returns (email, name).
    Cached briefly by token hash so login storms do not hammer Google;
    cache never outlives the token itself."""
    cache_key = hashlib.sha256(credential.encode()).hexdigest()
    with _google_cache_lock:
        hit = _google_cache.get(cache_key)
        if hit and hit[0] > time.time():
            return hit[1], hit[2]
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
    email = info["email"].strip().lower()
    name = info.get("name", "")
    try:
        exp = float(info.get("exp") or 0)
    except Exception:
        exp = 0
    ttl_until = min(time.time() + 300, exp) if exp else time.time() + 60
    if ttl_until > time.time():
        with _google_cache_lock:
            if len(_google_cache) > 20000:
                _google_cache.clear()
            _google_cache[cache_key] = (ttl_until, email, name)
    return email, name


# --- Download engine ---
try:
    import yt_dlp
except Exception:  # pragma: no cover
    yt_dlp = None
try:
    from curl_cffi import requests as _curl_requests
except Exception:  # pragma: no cover - optional browser-TLS client
    _curl_requests = None

_extract_cache = collections.OrderedDict()
_extract_lock = threading.Lock()
_inflight = {}


def is_instagram_url(url):
    host = (urlparse(url or "").hostname or "").lower()
    return host == "instagram.com" or host.endswith(".instagram.com")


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


_YOUTUBE_HOSTS = ("youtube.com", "youtu.be", "youtube-nocookie.com")
_YOUTUBE_BARE_RE = re.compile(
    r"^(?:https?://|//)?(?:[A-Za-z0-9-]+\.)*"
    r"(?:youtube\.com|youtu\.be|youtube-nocookie\.com)\.?(/.*)?$",
    re.I)


def _youtube_host(url):
    host = (urlparse(url or "").hostname or "").lower().rstrip(".")
    return host


def is_youtube_url(url):
    """youtube.com (bare/www/m/music/any subdomain), youtu.be and
    youtube-nocookie.com — with or without a scheme."""
    text = str(url or "").strip()
    if "://" not in text and not text.startswith("//"):
        text = "https://" + text
    host = _youtube_host(text)
    return any(host == base or host.endswith("." + base)
               for base in _YOUTUBE_HOSTS)


def normalize_youtube_url(url):
    """Give a bare YouTube link its https:// scheme; anything else
    is returned unchanged. Owner pastes youtube.com/shorts/..?si=..
    and www.youtube.com/shorts/..?si=.. — both must work."""
    text = str(url or "").strip().strip("<>\"\'")
    if text.startswith("//") and _YOUTUBE_BARE_RE.match(text):
        return "https:" + text
    if "://" not in text and _YOUTUBE_BARE_RE.match(text):
        return "https://" + text
    return text


def youtube_video_id(url):
    """Video id from watch/shorts/live/embed/v/youtu.be forms, any
    host variant, tracking params (si/feature/t) ignored."""
    text = normalize_youtube_url(url)
    if not is_youtube_url(text):
        return ""
    parsed = urlparse(text)
    host = _youtube_host(text)
    vid = ""
    if host == "youtu.be" or host.endswith(".youtu.be"):
        vid = parsed.path.strip("/").split("/")[0]
    else:
        parts = [p for p in parsed.path.split("/") if p]
        if parts and parts[0].lower() in ("shorts", "live", "embed", "v") \
                and len(parts) > 1:
            vid = parts[1]
        else:
            vid = (parse_qs(parsed.query).get("v") or [""])[0]
    vid = unquote(vid or "").strip()
    return vid if re.fullmatch(r"[A-Za-z0-9_-]{6,20}", vid) else ""


def canonical_youtube_url(url):
    """Every YouTube variant -> one watch?v= URL: bare/www/m/music
    hosts, youtu.be, shorts/live/embed/v paths, and share/tracking
    params (si, feature...) stripped so extraction and the cache
    never split or trip on the pasted form."""
    vid = youtube_video_id(url)
    if vid:
        return "https://www.youtube.com/watch?v=" + vid
    return normalize_youtube_url(url)


def _fmt_is_media(fmt):
    """Real media format? Some extractors (Telegram embed) return an
    mp4 URL with vcodec/acodec unset (None) — that IS usable media.
    Storyboards (SABR-only YouTube) are images: ext jpg/png/mhtml or
    format_id sb*, and must stay rejected."""
    if not fmt or not fmt.get("url"):
        return False
    if "m3u8" in str(fmt.get("protocol") or "") \
            or "manifest" in str(fmt.get("url") or ""):
        return False
    ext = str(fmt.get("ext") or "").lower()
    if ext in ("jpg", "jpeg", "png", "webp", "mhtml", "gif"):
        return False
    if str(fmt.get("format_id") or "").startswith("sb"):
        return False
    if fmt.get("vcodec") not in (None, "none") \
            or fmt.get("acodec") not in (None, "none"):
        return True
    # Codec fields unset: trust a video/audio container extension or
    # a direct media-file URL (Telegram .mp4?token=... case).
    if ext in ("mp4", "webm", "mov", "m4v", "mkv", "mp3", "m4a", "ogg"):
        return True
    return bool(re.search(r"\.(mp4|webm|mov|m4v|mkv|mp3|m4a)(\?|$)",
                          str(fmt.get("url") or ""), re.I))


def _usable_media(info):
    """True when extraction returned a real stream, not storyboards
    only (SABR-only sessions return images and no media URL)."""
    if not info:
        return False
    if _fmt_is_media(info):
        return True
    return any(_fmt_is_media(fmt) for fmt in info.get("formats") or [])


def _normalize_media(info):
    """Fill codec fields extractors left unset (Telegram) so stream
    selection treats the format as progressive video+audio."""
    if not info:
        return info
    fmts = info.get("formats") or []
    if not fmts and info.get("url") and _fmt_is_media(info):
        fmts = [{"url": info["url"], "ext": info.get("ext") or "mp4",
                 "height": info.get("height"), "width": info.get("width"),
                 "vcodec": info.get("vcodec"), "acodec": info.get("acodec"),
                 "http_headers": info.get("http_headers")}]
        info["formats"] = fmts
    for fmt in fmts:
        if _fmt_is_media(fmt):
            if fmt.get("vcodec") is None:
                fmt["vcodec"] = "avc1"
            if fmt.get("acodec") is None:
                fmt["acodec"] = "mp4a.40.2"
    return info


_extract_diag = {"last_youtube": None}
_INVIDIOUS = ["https://yt.chocolatemoo53.com",
              "https://invidious.darkness.services",
              "https://inv.nadeko.net",
              "https://invidious.nerdvpn.de",
              "https://invidious.privacyredirect.com",
              "https://inv.tux.pizza",
              "https://invidious.reallyaweso.me"]
_PIPED = ["https://pipedapi.ducks.party",
          "https://pipedapi.kavin.rocks",
          "https://api.piped.private.coffee",
          "https://pipedapi.leptons.xyz",
          "https://pipedapi.drgns.space"]


def _http_json(url, timeout=10):
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                      "AppleWebKit/537.36 Chrome/131.0 Safari/537.36",
        "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read(4_000_000).decode("utf-8", "replace"))


def _range_ok(url):
    try:
        req = urllib.request.Request(url, headers={
            "User-Agent": "Mozilla/5.0", "Range": "bytes=0-0"})
        with urllib.request.urlopen(req, timeout=10) as resp:
            return resp.status in (200, 206) and bool(resp.read(1))
    except Exception:
        return False


def _codec_from_type(mime, kind):
    m = re.search(r'codecs="([^"]+)"', mime or "")
    codec = (m.group(1).split(",")[0].strip() if m else "")
    if kind == "video":
        return codec or "avc1"
    return codec or "mp4a.40.2"


def _invidious_info(base, vid, local=True):
    # ?local=true (companion proxy) intermittently hangs >25s on
    # uncached videos — Shorts especially — then answers in ~1s on
    # retry once the instance has warmed its cache. One retry with
    # a bounded timeout beats a single long hang.
    suffix = "?local=true" if local else ""
    last_err = None
    data = None
    for _attempt in range(2):
        try:
            data = _http_json("%s/api/v1/videos/%s%s" % (base, vid, suffix),
                              timeout=12)
            break
        except Exception as err:  # noqa: BLE001
            last_err = err
    if data is None:
        raise last_err
    if data.get("error"):
        raise ValueError("invidious error: %s" % str(data["error"])[:160])
    formats = []
    for f in data.get("formatStreams") or []:
        if f.get("url"):
            formats.append({
                "format_id": str(f.get("itag") or "18"), "url": f["url"],
                "ext": f.get("container") or "mp4",
                "height": int((re.match(r"(\d+)", f.get("qualityLabel")
                                        or "360") or [0, 360])[1]),
                "vcodec": "avc1", "acodec": "mp4a.40.2",
                "tbr": (int(f["bitrate"]) / 1000 if f.get("bitrate")
                        else None)})
    for f in data.get("adaptiveFormats") or []:
        mime = f.get("type") or ""
        if not f.get("url") or ("video" not in mime and "audio" not in mime):
            continue
        is_video = "video" in mime
        formats.append({
            "format_id": str(f.get("itag") or ""),
            "url": f["url"],
            "ext": "mp4" if "mp4" in mime else "webm",
            "height": (int((re.match(r"(\d+)", f.get("qualityLabel")
                                    or "") or [0, 0])[1]) or None)
            if is_video else None,
            "vcodec": _codec_from_type(mime, "video") if is_video else "none",
            "acodec": "none" if is_video else _codec_from_type(mime, "audio"),
            "tbr": (int(f["bitrate"]) / 1000 if f.get("bitrate") else None),
            "abr": (int(f["bitrate"]) / 1000
                    if f.get("bitrate") and not is_video else None),
            "filesize": int(f["clen"]) if str(f.get("clen") or "").isdigit()
            else None})
    if not formats:
        raise ValueError("no formats")
    # Prove bytes flow through the instance proxy (direct googlevideo
    # URLs are IP-bound to the instance and 403 from Render). Probe
    # several candidates in parallel: the companion proxy can hang or
    # fail on the uncached 1080p format while the progressive 360p
    # (or audio) already flows — one dead format must not reject the
    # whole instance (owner video P42h3sRU7qg, 2026-12-27).
    progressive = [f for f in formats
                   if f.get("vcodec") not in (None, "none")
                   and f.get("acodec") not in (None, "none")]
    candidates = []
    if progressive:
        candidates.append(min(progressive,
                              key=lambda f: f.get("height") or 99999))
    highest = max((f for f in formats if f.get("height")),
                  key=lambda f: f["height"], default=None)
    if highest and highest not in candidates:
        candidates.append(highest)
    audios = [f for f in formats if f.get("acodec") not in (None, "none")
              and f.get("vcodec") in (None, "none")]
    if audios:
        candidates.append(audios[0])
    if not candidates:
        candidates = [formats[0]]
    if local:
        probe_results = queue.Queue()
        def _probe(fmt):
            if _range_ok(fmt["url"]):
                probe_results.put(fmt)
        for fmt in candidates:
            threading.Thread(target=_probe, args=(fmt,),
                             daemon=True).start()
        try:
            probe_results.get(timeout=12)
        except queue.Empty:
            raise ValueError("proxy range failed")
    else:
        # Direct googlevideo URLs are IP-bound to the instance;
        # a 1-byte probe can pass where the real download 403s.
        # Demand a real 256KB chunk before trusting this route —
        # from any candidate, smallest progressive first.
        last_err = None
        for probe in candidates:
            try:
                req = urllib.request.Request(probe["url"], headers={
                    "User-Agent": "Mozilla/5.0",
                    "Range": "bytes=0-262143"})
                with urllib.request.urlopen(req, timeout=15) as resp:
                    if len(resp.read(262144)) >= 65536:
                        last_err = None
                        break
                    last_err = ValueError("direct chunk too small")
            except Exception as err:  # noqa: BLE001
                last_err = err
        if last_err is not None:
            raise ValueError("direct chunk failed: %s"
                             % str(last_err)[:120])
    thumbs = data.get("videoThumbnails") or []
    return {"title": data.get("title") or "YouTube Video",
            "uploader": data.get("author") or "",
            "description": data.get("description") or "",
            "duration": data.get("lengthSeconds"),
            "thumbnail": thumbs[0].get("url") if thumbs else "",
            "extractor_key": "Youtube", "formats": formats,
            "_chk_source": "invidious:" + base
            + ("" if local else ":direct")}


def _piped_info(base, vid):
    data = _http_json("%s/streams/%s" % (base, vid))
    formats = []
    for f in data.get("videoStreams") or []:
        if f.get("url") and not f.get("videoOnly"):
            formats.append({"format_id": str(f.get("itag") or ""),
                            "url": f["url"], "ext": "mp4",
                            "height": f.get("height"), "vcodec": "avc1",
                            "acodec": "mp4a.40.2",
                            "tbr": (f.get("bitrate") or 0) / 1000 or None})
        elif f.get("url"):
            formats.append({"format_id": str(f.get("itag") or ""),
                            "url": f["url"],
                            "ext": "mp4" if "mp4" in (f.get("mimeType") or "")
                            else "webm", "height": f.get("height"),
                            "vcodec": _codec_from_type(f.get("mimeType"),
                                                       "video"),
                            "acodec": "none",
                            "tbr": (f.get("bitrate") or 0) / 1000 or None})
    for f in data.get("audioStreams") or []:
        if f.get("url"):
            formats.append({"format_id": str(f.get("itag") or ""),
                            "url": f["url"], "ext": "m4a", "height": None,
                            "vcodec": "none",
                            "acodec": _codec_from_type(f.get("mimeType"),
                                                       "audio"),
                            "abr": (f.get("bitrate") or 0) / 1000 or None,
                            "tbr": (f.get("bitrate") or 0) / 1000 or None})
    if not formats or not _range_ok(formats[0]["url"]):
        raise ValueError("no usable piped stream")
    return {"title": data.get("title") or "YouTube Video",
            "uploader": data.get("uploader") or "",
            "description": data.get("description") or "",
            "duration": data.get("duration"),
            "thumbnail": data.get("thumbnailUrl") or "",
            "extractor_key": "Youtube", "formats": formats,
            "_chk_source": "piped:" + base}


def _youtube_fallback_info(url):
    """Render's datacenter IP can bot-check EVERY yt-dlp client.
    Public Invidious/Piped instances extract from their own IP and
    proxy the bytes; race them, first proven-bytes result wins."""
    vid = youtube_video_id(url)
    if not vid:
        return None
    # (delay, label, fn). Companion-proxy (local=true) routes first;
    # direct googlevideo routes are a delayed rescue only — they are
    # IP-bound to the instance and must not beat a proxy route.
    def race(jobs, timeout):
        results = queue.Queue()
        def run(delay, label, fn):
            if delay:
                time.sleep(delay)
            try:
                results.put(fn())
            except Exception as err:  # noqa: BLE001
                print("[yt-fallback] %s %s" % (label, str(err)[:160]),
                      flush=True)
        for delay, label, fn in jobs:
            threading.Thread(target=run, args=(delay, label, fn),
                             daemon=True).start()
        try:
            return results.get(timeout=timeout)
        except queue.Empty:
            return None
    jobs = [(0, b, (lambda b=b: _invidious_info(b, vid)))
            for b in _INVIDIOUS]
    jobs += [(0, b, (lambda b=b: _piped_info(b, vid))) for b in _PIPED]
    jobs += [(6, b + ":direct",
              (lambda b=b: _invidious_info(b, vid, local=False)))
             for b in _INVIDIOUS[:2]]
    info = race(jobs, 40)
    if info is None:
        # Second round, top instances only: the first round warms
        # each instance's cache for this video (uncached companion
        # proxy hangs >25s, then answers in ~1s), so a retry that
        # used to need a manual owner re-click now happens here.
        print("[yt-fallback] round1 empty, warm-cache round2",
              flush=True)
        retry = [(0, b, (lambda b=b: _invidious_info(b, vid)))
                 for b in _INVIDIOUS[:2]]
        retry += [(0, b + ":direct",
                   (lambda b=b: _invidious_info(b, vid, local=False)))
                  for b in _INVIDIOUS[:2]]
        info = race(retry, 40)
    if info is not None:
        print("[yt-fallback] ok source=%s" % info.get("_chk_source"),
              flush=True)
    return info



def _host_of(url):
    return (urlparse(url or "").hostname or "").lower()


def _x_info(url):
    """X guest extraction often returns no formats from server IPs.
    FxTwitter's public embed API returns the same public tweet media
    (mp4 variants) without login. Public tweets only."""
    m = re.search(r"/status(?:es)?/(\d+)", url or "")
    if not m:
        return None
    # FxTwitter sits behind Cloudflare: plain datacenter requests
    # intermittently 403 / connection-close (verified 2026-12-31,
    # NASA status), browser-TLS impersonation passes. Plain second.
    data = None
    if _curl_requests is not None:
        try:
            resp = _curl_requests.get(
                "https://api.fxtwitter.com/status/" + m.group(1),
                impersonate="chrome", timeout=15)
            if resp.status_code == 200:
                data = resp.json()
        except Exception:
            data = None
    if data is None:
        data = _http_json("https://api.fxtwitter.com/status/" + m.group(1),
                          timeout=12)
    tweet = data.get("tweet") or {}
    media = (tweet.get("media") or {}).get("videos") or []
    if not media:
        media = [x for x in ((tweet.get("media") or {}).get("all") or [])
                 if x.get("type") in ("video", "gif")]
    formats = []
    for item in media:
        for f in item.get("formats") or item.get("variants") or []:
            furl = f.get("url") or ""
            if ".mp4" not in furl:
                continue
            dim = re.search(r"/(\d+)x(\d+)/", furl)
            formats.append({
                "format_id": "fx-%s" % (f.get("bitrate") or len(formats)),
                "url": furl, "ext": "mp4",
                "width": int(dim.group(1)) if dim else item.get("width"),
                "height": int(dim.group(2)) if dim else item.get("height"),
                "vcodec": "avc1", "acodec": "mp4a.40.2",
                "tbr": (f.get("bitrate") or 0) / 1000 or None})
        if not formats and item.get("url"):
            formats.append({"format_id": "fx", "url": item["url"],
                            "ext": "mp4", "width": item.get("width"),
                            "height": item.get("height"),
                            "vcodec": "avc1", "acodec": "mp4a.40.2"})
    if not formats:
        return None
    # Exact filesize per variant (1-byte Range probe, parallel):
    # tbr x duration overestimates X files ~3x (NASA 720p est.
    # 55MB, real 17.9MB), so the client showed no/!wrong total
    # and a near-end stall looked like "17.1 MB of 0.0 MB" live
    # 2026-12-31. Exact total = exact Content-Length downstream.
    def _probe_size(fmt):
        try:
            resp = open_public(fmt["url"],
                               headers={"Range": "bytes=0-0"},
                               timeout=8)
            try:
                match = re.search(r"/(\d+)\s*$",
                                  resp.headers.get("Content-Range")
                                  or "")
                if match:
                    fmt["filesize"] = int(match.group(1))
                elif resp.headers.get("Content-Length"):
                    fmt["filesize"] = int(
                        resp.headers["Content-Length"])
            finally:
                resp.close()
        except Exception:
            pass
    _threads = [threading.Thread(target=_probe_size, args=(f,),
                                 daemon=True) for f in formats]
    for _th in _threads:
        _th.start()
    for _th in _threads:
        _th.join(9)
    author = tweet.get("author") or {}
    return {"title": (tweet.get("text") or "X Video")[:200],
            "uploader": author.get("name") or author.get("screen_name") or "",
            "description": tweet.get("text") or "",
            "duration": media[0].get("duration"),
            "thumbnail": media[0].get("thumbnail_url") or "",
            "extractor_key": "Twitter", "formats": formats,
            "_chk_source": "fxtwitter"}


def _snapchat_info(url):
    """Snapchat 403s plain server requests; browser-TLS impersonation
    gets the public Spotlight page, whose og:video is the exact
    requested video file. Public Spotlight only."""
    if _curl_requests is None:
        return None
    # Spotlight page intermittently 404s the same public link, then
    # 200s with og:video on retry (verified 2026-12-31). Two tries.
    text = None
    for _attempt in range(2):
        resp = _curl_requests.get(url, impersonate="chrome", timeout=20)
        if resp.status_code == 200 and "og:video" in resp.text:
            text = resp.text
            break
        print("[snapchat] status=%s url=%s" % (resp.status_code, url),
              flush=True)
        text = resp.text if resp.status_code == 200 else None
    if not text:
        return None
    import html as _html
    m = re.search(r'property="og:video(?::secure_url)?" content="([^"]+)"',
                  text)
    if not m:
        m = re.search(r'"contentUrl":"(https://[^"]+sc-cdn\.net/[^"]+)"',
                      text.replace("\\u0026", "&"))
    if not m:
        return None
    vurl = _html.unescape(m.group(1)).replace("\\u0026", "&")
    title_m = re.search(r'property="og:description" content="([^"]*)"', text)
    img_m = re.search(r'property="og:image" content="([^"]+)"', text)
    return {"title": (_html.unescape(title_m.group(1))[:200]
                      if title_m else "Snapchat Spotlight"),
            "uploader": "", "description": "", "duration": None,
            "thumbnail": _html.unescape(img_m.group(1)) if img_m else "",
            "extractor_key": "SnapchatSpotlight",
            "formats": [{"format_id": "snap", "url": vurl, "ext": "mp4",
                         "height": 1280, "vcodec": "avc1",
                         "acodec": "mp4a.40.2",
                         "http_headers": {
                             "User-Agent": "Mozilla/5.0 (Windows NT 10.0; "
                             "Win64; x64) AppleWebKit/537.36 Chrome/131.0",
                             "Referer": "https://www.snapchat.com/"}}],
            "_chk_source": "snapchat-og"}


def _facebook_info(url):
    """Public Facebook video/reel page (browser-TLS impersonation)
    carries browser_native_hd_url / browser_native_sd_url direct
    progressive mp4s. yt-dlp guest extraction login-walls/SSL-fails
    from server IPs. Public videos only."""
    if _curl_requests is None:
        return None
    resp = _curl_requests.get(url, impersonate="chrome", timeout=25)
    if resp.status_code != 200:
        print("[facebook] status=%s url=%s" % (resp.status_code, url),
              flush=True)
        return None
    text = resp.text
    import html as _html
    formats = []
    for key, height in (("browser_native_hd_url", 720),
                        ("browser_native_sd_url", 360),
                        ("playable_url_quality_hd", 720),
                        ("playable_url", 360)):
        m = re.search(r'"%s":"([^"]+)"' % key, text)
        if not m:
            continue
        vurl = _html.unescape(m.group(1).replace("\\/", "/")
                              .replace("\\u0026", "&"))
        if ".mp4" not in vurl or any(f["url"] == vurl for f in formats):
            continue
        formats.append({"format_id": "fb-%s" % height, "url": vurl,
                        "ext": "mp4", "height": height,
                        "vcodec": "avc1", "acodec": "mp4a.40.2",
                        "http_headers": {
                            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; "
                            "Win64; x64) AppleWebKit/537.36 Chrome/131.0",
                            "Referer": "https://www.facebook.com/"}})
    if not formats:
        return None
    title_m = re.search(r'property="og:title" content="([^"]*)"', text)
    img_m = re.search(r'property="og:image" content="([^"]+)"', text)
    dur_m = re.search(r'"duration_s":(\d+)', text)
    return {"title": (_html.unescape(title_m.group(1))[:200]
                      if title_m and title_m.group(1)
                      else "Facebook Video"),
            "uploader": "", "description": "",
            "duration": int(dur_m.group(1)) if dur_m else None,
            "thumbnail": _html.unescape(img_m.group(1)) if img_m else "",
            "extractor_key": "Facebook", "formats": formats,
            "_chk_source": "facebook-page"}


def _telegram_info(url):
    """Public channel post embed page carries the direct mp4."""
    m = re.match(r"https?://t\.me/([^/]+)/(\d+)", url or "")
    if not m:
        return None
    embed = "https://t.me/%s/%s?embed=1" % (m.group(1), m.group(2))
    req = urllib.request.Request(embed, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                      "AppleWebKit/537.36 Chrome/131.0 Safari/537.36"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        text = resp.read(2_000_000).decode("utf-8", "replace")
    import html as _html
    vids = re.findall(r'https://[^"\' ]+\.mp4[^"\' ]*', text)
    if not vids:
        return None
    title_m = re.search(r'property="og:description" content="([^"]*)"', text)
    img_m = re.search(r'property="og:image" content="([^"]+)"', text)
    return {"title": (_html.unescape(title_m.group(1))[:200]
                      if title_m else "Telegram Video"),
            "uploader": m.group(1), "description": "", "duration": None,
            "thumbnail": _html.unescape(img_m.group(1)) if img_m else "",
            "extractor_key": "Telegram",
            "formats": [{"format_id": "tg", "url": _html.unescape(vids[0]),
                         "ext": "mp4", "height": None, "vcodec": "avc1",
                         "acodec": "mp4a.40.2"}],
            "_chk_source": "telegram-embed"}


def _platform_fallback_info(url):
    """Fast public-embed fallbacks for platforms whose guest/server
    extraction is blocked. Returns info dict or None; never raises."""
    host = _host_of(url)
    try:
        if host in ("x.com", "www.x.com", "twitter.com", "www.twitter.com",
                    "mobile.twitter.com"):
            return _x_info(url)
        if host.endswith("snapchat.com"):
            return _snapchat_info(url)
        if host in ("facebook.com", "www.facebook.com",
                    "m.facebook.com", "fb.watch", "www.fb.watch",
                    "web.facebook.com"):
            return _facebook_info(url)
        if host in ("t.me", "telegram.me", "www.telegram.me"):
            return _telegram_info(url)
    except Exception as err:  # noqa: BLE001
        print("[fallback] %s err=%s" % (host, str(err)[:200]), flush=True)
    return None


def extract_info(url, force=False, impersonate=False):
    """One cached yt-dlp extraction per link (30 minutes, singleflight)."""
    url = canonical_youtube_url(validate_public_url(url))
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
        # A forced retry (e.g. TikTok impersonate route) must not
        # wait 150s on the previous attempt's singleflight event:
        # that wait alone made parallel Bulk items sit at 0% in
        # "server queue" for minutes (owner 2026-12-29).
        event.wait(5 if force else 150)
        with _extract_lock:
            hit = _extract_cache.get(url)
            if hit and not force:
                return hit[1]
            if not force:
                raise ValueError(
                    "This link could not be loaded. Please try again.")
            event = threading.Event()
            _inflight[url] = event
    try:
        fast = _platform_fallback_info(url)
        if fast and _usable_media(fast):
            fast["_chk_extracted_at"] = time.time()
            with _extract_lock:
                _extract_cache[url] = (time.time(), fast)
                _extract_cache.move_to_end(url)
                while len(_extract_cache) > 512:
                    _extract_cache.popitem(last=False)
            return fast
        if yt_dlp is None:
            if is_youtube_url(url):
                info = _youtube_fallback_info(url)
                if info:
                    info["_chk_extracted_at"] = time.time()
                    with _extract_lock:
                        _extract_cache[url] = (time.time(), info)
                    return info
            raise ValueError("The download engine is not available right now.")
        base_opts = {"quiet": True, "no_warnings": True,
                     "skip_download": True, "noplaylist": True,
                     "socket_timeout": 15, "extractor_retries": 1}
        if is_tiktok_url(url):
            base_opts["socket_timeout"] = 10
            base_opts["extractor_retries"] = 0
            base_opts["retries"] = 0
        # YouTube extraction now wants a JS runtime for full formats;
        # use one when the host provides it (deno preferred by yt-dlp).
        for runtime in ("deno", "node"):
            if shutil.which(runtime):
                base_opts["js_runtimes"] = {runtime: {}}
                break
        if impersonate and _curl_requests is not None:
            try:
                base_opts["impersonate"] = \
                    yt_dlp.networking.impersonate.ImpersonateTarget.from_str("chrome")
            except Exception:
                pass
        # YouTube from datacenter IPs often bot-checks the default
        # web client ("Sign in to confirm you're not a bot") or
        # returns SABR-only storyboards. Fall through alternate
        # player clients before giving up. Verified 2026-12-27 on
        # the owner's failing link: android_embedded/mediaconnect
        # return full heights (1080p there, 2160p on BBB) with
        # streamable bytes; android_vr only 360p and can 403.
        if is_youtube_url(url):
            # Short budgets, best clients first: worst case ~50s,
            # then the Invidious/Piped fallback (~25s) — well under
            # the client's 180s starting watchdog. The old chain
            # could burn 125s before failing.
            attempts = [("android_embedded", 12), ("mediaconnect", 12),
                        (None, 10), ("android_vr", 8), ("tv", 8)]
        elif is_instagram_url(url):
            # Instagram login-walls plain datacenter requests
            # ("empty media response" / require_login, verified
            # 2026-12-31); browser-TLS impersonation passes for
            # public posts. Impersonated first, plain second.
            attempts = [(None, 25), (None, 25)]
        elif is_tiktok_url(url):
            # TikTok extraction must fail fast into the next route;
            # 45s + impersonate retry held gate slots at 0 MB and
            # made parallel Bulk items look stuck in queue.
            attempts = [(None, 20)]
        else:
            attempts = [(None, 45)]
        info = None
        last_error = None
        # YouTube fallback race runs IN PARALLEL with the yt-dlp
        # client chain (6s head start for yt-dlp, which can return
        # higher formats). Sequentially, chain (~50s worst) + race
        # (40s) + warm-cache round (40s) could outlive the client's
        # patience and fail a video the instances serve fine —
        # owner video P42h3sRU7qg failed live exactly this way
        # while both top instances answered locally in ~5s.
        fallback_box = {}
        fallback_cancel = threading.Event()
        fallback_thread = None
        if is_youtube_url(url):
            def _fallback():
                # Speed (owner 2026-12-28): no head-start delay.
                # The race starts at once and its proven-bytes
                # result is taken the moment it lands (below),
                # instead of after the whole yt-dlp client chain.
                if fallback_cancel.wait(0):
                    return
                try:
                    fallback_box["info"] = _youtube_fallback_info(url)
                except Exception as err:  # noqa: BLE001
                    print("[yt-fallback] error %s" % str(err)[:160],
                          flush=True)
            fallback_thread = threading.Thread(target=_fallback,
                                               daemon=True)
            fallback_thread.start()
        for attempt_no, (client, budget) in enumerate(attempts):
            opts = dict(base_opts)
            if is_instagram_url(url) and attempt_no == 0 \
                    and _curl_requests is not None:
                try:
                    opts["impersonate"] = \
                        yt_dlp.networking.impersonate.ImpersonateTarget.from_str("chrome")
                except Exception:
                    pass
            if client:
                opts["extractor_args"] = {
                    "youtube": {"player_client": [client]}}
            # Hard total timeout per attempt: yt-dlp socket timeout
            # ke bawajood extraction latak sakti hai.
            box = {}
            def _extract(opts=opts, box=box):
                try:
                    with yt_dlp.YoutubeDL(opts) as ydl:
                        box["info"] = ydl.extract_info(url, download=False)
                except Exception as err:  # noqa: BLE001
                    box["error"] = err
            worker = threading.Thread(target=_extract, daemon=True)
            worker.start()
            # Poll: a fallback result that lands mid-attempt wins
            # immediately — waiting out every remaining client
            # budget kept owner downloads at Connecting 0% long
            # after Invidious had already answered (~11s vs ~50s).
            deadline = time.time() + budget
            while worker.is_alive() and time.time() < deadline:
                if fallback_box.get("info"):
                    break
                worker.join(0.25)
            if fallback_box.get("info"):
                info = fallback_box["info"]
                break
            if worker.is_alive():
                last_error = TimeoutError(
                    "extraction timed out client=%s" % (client or "default"))
                print("[extract] timeout client=%s url=%s"
                      % (client or "default", url), flush=True)
                continue
            if "error" in box:
                last_error = box["error"]
                print("[extract] fail client=%s url=%s err=%s"
                      % (client or "default", url,
                         str(box["error"])[:300]), flush=True)
                continue
            candidate = box.get("info")
            if candidate and candidate.get("_type") == "playlist" \
                    and candidate.get("entries"):
                entries = [e for e in candidate["entries"] if e]
                if entries:
                    candidate = entries[0]
            if candidate and _usable_media(candidate):
                info = _normalize_media(candidate)
                fallback_cancel.set()
                break
            last_error = ValueError("no usable media client=%s"
                                    % (client or "default"))
            print("[extract] no-media client=%s url=%s"
                  % (client or "default", url), flush=True)
        if info is None and is_youtube_url(url):
            if fallback_thread is not None:
                fallback_thread.join(95)
                info = fallback_box.get("info")
            if info is None and fallback_thread is None:
                info = _youtube_fallback_info(url)
            _extract_diag["last_youtube"] = {
                "at": int(time.time()),
                "ytdlp_error": str(last_error)[:200] if last_error else None,
                "fallback": info.get("_chk_source") if info else "failed"}
        if info is None:
            info = _platform_fallback_info(url)
        if info is None:
            if isinstance(last_error, TimeoutError) \
                    and len(attempts) == 1:
                raise ValueError("This link took too long to load. "
                                 "Please try again.")
            raise RuntimeError(str(last_error) if last_error
                               else "no downloadable media")
        info["_chk_extracted_at"] = time.time()
        with _extract_lock:
            _extract_cache[url] = (time.time(), info)
            _extract_cache.move_to_end(url)
            while len(_extract_cache) > 512:
                _extract_cache.popitem(last=False)
        return info
    except ValueError:
        raise
    except Exception:
        if is_tiktok_url(url) and not impersonate and _curl_requests is not None:
            return extract_info(url, force=True, impersonate=True)
        if is_instagram_url(url):
            raise ValueError("This Instagram link could not be loaded. "
                             "It may be private or login-required, or "
                             "Instagram is blocking the server right now. "
                             "Please try a public post/reel link again "
                             "in a moment.")
        raise ValueError("This link could not be loaded. It may be private, "
                         "removed, or the platform is blocking the server.")
    finally:
        with _extract_lock:
            _inflight.pop(url, None)
        event.set()


_resolver_cache = collections.OrderedDict()
_resolver_lock = threading.Lock()
_resolver_last = [0.0]
_TIKTOK_MEDIA_SUFFIXES = (".tiktokcdn-us.com", ".tiktokcdn.com",
                          ".tiktok.com", ".tiktokv.com", ".muscdn.com")


def _allowed_tiktok_media(url):
    host = (urlparse(url or "").hostname or "").lower()
    return bool(host) and any(host == suf[1:] or host.endswith(suf)
                              for suf in _TIKTOK_MEDIA_SUFFIXES)


def _tikwm_once(url):
    """One resolver request. Returns (data_or_None, limit_hit)."""
    payload = None
    if _curl_requests is not None:
        try:
            resp = _curl_requests.post(
                "https://www.tikwm.com/api/",
                data={"url": url, "hd": "1"},
                impersonate="chrome", timeout=12)
            if resp.status_code == 200:
                payload = resp.json()
        except Exception:
            payload = None
    if payload is None:
        from urllib.parse import urlencode
        try:
            req = urllib.request.Request(
                "https://www.tikwm.com/api/",
                data=urlencode({"url": url, "hd": "1"}).encode(),
                headers={"User-Agent": tiktok_headers()["User-Agent"],
                         "Content-Type": "application/x-www-form-urlencoded",
                         "Accept-Encoding": "identity",
                         "Referer": "https://www.tikwm.com/"})
            with urllib.request.urlopen(req, timeout=12) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
        except Exception:
            payload = None
    if payload is None:
        return None, "net"
    msg = str(payload.get("msg") or "")
    if payload.get("code") != 0:
        low = msg.lower()
        if "parsing is failed" in low or "check url" in low:
            # Resolver cannot parse this link; retrying the same
            # request only burns ~10s per attempt at 0 MB.
            return None, "parse"
        # Daily free limit will not clear in seconds: fail fast so the
        # yt-dlp route runs instead of a 45s resolver grind at 0 MB.
        if "limit" in low and ("day" in low or "10000" in low):
            return None, "daily"
        return None, ("limit" in low)
    data = payload.get("data") or {}
    if not (data.get("play") or data.get("hdplay") or data.get("images")
            or data.get("cover") or data.get("music")):
        return None, False
    return data, False


_resolver_inflight = {}
_resolver_fail_cache = {}  # url -> (time, reason)
_resolver_next_slot = [0.0]
_resolver_sem = threading.Semaphore(1)  # tikwm free: 1 concurrent
# Resolver free tier is 1 request/second (verified live 2026-12-27:
# parallel burst -> "Free Api Limit: 1 request/second" on most).
# Pacing starts at 1.1s keeps every resolve inside the limit; the
# old 0.35s spacing sent ~3/s, so most items failed, fell into the
# yt-dlp 403 grind, held gate slots, and sat at Connecting 0 MB.
_RESOLVER_SPACING = _env_int("CHK_RESOLVER_SPACING_MS", 1100) / 1000.0


def tikwm_resolve(url):
    """Resolve a TikTok link through the public tikwm resolver.

    Fallback only: TikTok's own CDN rejects the signed format URLs
    yt-dlp returns when they are fetched from many server IPs (403 on
    every format, even with browser TLS impersonation), while the
    resolver returns differently-signed no-watermark / HD media URLs
    that stream normally. Results are cached 30 minutes, concurrent
    resolves of the same link are single-flight, and request starts
    are paced to the resolver's 1/second free limit with automatic
    retry when the limit answer still comes back.
    """
    now = time.time()
    with _resolver_lock:
        hit = _resolver_cache.get(url)
        if hit and now - hit[0] < 1800:
            return hit[1]
        event = _resolver_inflight.get(url)
        if event is None:
            event = threading.Event()
            _resolver_inflight[url] = event
            owner = True
        else:
            owner = False
    if not owner:
        event.wait(60)
        with _resolver_lock:
            hit = _resolver_cache.get(url)
            if hit:
                return hit[1]
        return tikwm_resolve(url)
    with _resolver_lock:
        fail_hit = _resolver_fail_cache.get(url)
        if fail_hit and now - fail_hit[0] < 60:
            raise ValueError("The platform is blocking this download "
                             "right now. Please try again in a moment "
                             "or choose another quality.")
    # Serialize resolver calls: tikwm free tier allows ~1 request
    # at a time; parallel bursts (109 bulk) got limit answers and
    # final Failed. Queue here patiently instead of failing.
    _resolver_sem.acquire()
    try:
        deadline = time.time() + 240
        data = None
        attempts = 0
        while time.time() < deadline and attempts < 6:
            with _resolver_lock:
                slot = max(time.time(), _resolver_next_slot[0])
                _resolver_next_slot[0] = slot + _RESOLVER_SPACING
            wait = slot - time.time()
            if wait > 0:
                time.sleep(wait)
            attempts += 1
            data, limit_hit = _tikwm_once(url)
            if data:
                break
            if limit_hit in ("daily", "parse"):
                break  # fail fast into the yt-dlp route
            # limit/net: backoff and retry, never final-fail fast
            time.sleep(min(20, 2 * (2 ** (attempts - 1))))
        if not data:
            with _resolver_lock:
                _resolver_fail_cache[url] = (time.time(), "fail")
                while len(_resolver_fail_cache) > 1024:
                    _resolver_fail_cache.pop(
                        next(iter(_resolver_fail_cache)))
            raise ValueError("The platform is blocking this download "
                             "right now. Please try again in a moment "
                             "or choose another quality.")
        with _resolver_lock:
            _resolver_cache[url] = (time.time(), data)
            _resolver_cache.move_to_end(url)
            while len(_resolver_cache) > 1024:
                _resolver_cache.popitem(last=False)
        return data
    finally:
        try:
            _resolver_sem.release()
        except Exception:
            pass
        with _resolver_lock:
            _resolver_inflight.pop(url, None)
        event.set()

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
        raise ValueError("This profile could not be loaded. It may be private, login-only, or the platform is blocking it. Please check the link and make sure the profile is public.")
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
    # Sectors: Videos / Photos / Posts (URL + extension se pehchan)
    seen, videos, photos, posts = set(), [], [], []
    for item in links:
        u = item["url"]
        if u in seen:
            continue
        seen.add(u)
        low = u.lower()
        if any(x in low for x in ("/photo", "/p/", ".jpg", ".jpeg",
                                  ".png", ".webp", "/images/")) and \
                "instagram.com" not in low:
            photos.append(item)
        elif any(x in low for x in ("/post", "/status/", "/posts/")):
            posts.append(item)
        else:
            videos.append(item)
    return {"title": (info or {}).get("title") or "",
            "uploader": (info or {}).get("uploader") or "",
            "links": links[:limit],
            "videos": videos[:limit], "photos": photos[:limit],
            "posts": posts[:limit],
            "count": len(seen)}



_clips_yt_cache = {}
_clips_yt_lock = threading.Lock()


def clips_info(url):
    """Clips Check only needs duration/title, fast. Full extraction
    (proven-bytes formats) is for downloading and can fail/slow on
    YouTube bot-checks even when metadata answers in seconds, so
    Clips check uses metadata routes first and never caches them
    as download formats. Raises ValueError with a clear message."""
    url = canonical_youtube_url(validate_public_url(url))
    def shape(title, author, desc, thumb, duration, platform):
        return {"title": title or "MS DOWNLOADER Download",
                "author": author or "", "description": (desc or "")[:10000],
                "thumbnail": thumb or "", "duration": duration,
                "platform": platform, "formats": [],
                "caption_languages": []}
    if is_youtube_url(url):
        vid = youtube_video_id(url)
        if not vid:
            raise ValueError("This YouTube link could not be checked "
                             "right now. Please try again in a moment.")
        # v158: live Render check failed ~90s while local passed in
        # 3s — of the old routes only ONE Invidious instance still
        # answers at all and every old Piped instance is dead, so a
        # datacenter-IP block on that single instance killed the
        # whole check, then full extract_info burned ~75s more.
        # Race many INDEPENDENT duration sources in parallel with
        # short timeouts and a hard ~14s cap; any one duration
        # passes the check. No slow full-extraction fallback here
        # (downloading still uses the normal fallback chain).
        now = time.time()
        with _clips_yt_lock:
            hit = _clips_yt_cache.get(vid)
            if hit and now - hit[0] < 21600:
                return dict(hit[1])
        # v159: v158 STILL failed live (sw.js proved v158 deployed)
        # while local passed. v158 fired ~18 threads at once (7
        # Invidious + 5 Piped + innertube x2 + watch x2 + lemnos +
        # discovery + yt-dlp) with 6s timeouts on Render's free
        # tiny CPU: most of those instances are dead anyway
        # (verified 2026-12-31: only yt.chocolatemoo53.com and
        # pipedapi.ducks.party answer; lemnos times out; discovery
        # adds zero api=true instances beyond chocolatemoo), so
        # the storm starved the few live sources past their
        # timeouts and/or the datacenter IP is refused. Fix ONLY
        # this check: race in small WAVES of the sources that
        # actually answer, 10-12s timeouts, yt-dlp last and alone
        # (CPU hog), total worst ~41s (frontend GET cap is 60s).
        # Per-source errors are appended to the failure message
        # so a live failure names exactly what each source said.
        results = queue.Queue()
        errors = []
        def put(source, title, author, desc, thumb, duration):
            try:
                duration = float(duration)
            except Exception:
                return
            if duration > 0:
                print("[clips-yt] ok %s vid=%s dur=%s"
                      % (source, vid, duration), flush=True)
                results.put(shape(title, author, desc, thumb,
                                  duration, "Youtube"))
        def fail(source, err):
            msg = str(err)[:90]
            print("[clips-yt] %s vid=%s err=%s"
                  % (source, vid, msg), flush=True)
            errors.append("%s: %s" % (source, msg))
        def inv(base):
            try:
                d = _http_json("%s/api/v1/videos/%s" % (base, vid),
                               timeout=10)
                thumbs = d.get("videoThumbnails") or []
                put("invidious:" + base, d.get("title"), d.get("author"),
                    d.get("description"),
                    thumbs[0].get("url") if thumbs else "",
                    d.get("lengthSeconds"))
            except Exception as err:  # noqa: BLE001
                fail("invidious:" + base, err)
        def pip(base):
            try:
                d = _http_json("%s/streams/%s" % (base, vid), timeout=10)
                put("piped:" + base, d.get("title"), d.get("uploader"),
                    d.get("description"), d.get("thumbnailUrl"),
                    d.get("duration"))
            except Exception as err:  # noqa: BLE001
                fail("piped:" + base, err)
        def innertube(name, version, client_id, host="www.youtube.com"):
            # Direct youtubei player: videoDetails.lengthSeconds is
            # present even when playability is UNPLAYABLE/bot-checked
            # and no formats are offered (verified 2026-12-31).
            # m.youtube.com host variant verified answering too.
            try:
                payload = json.dumps({
                    "context": {"client": {
                        "clientName": name, "clientVersion": version,
                        "hl": "en", "gl": "US"}},
                    "videoId": vid}).encode()
                req = urllib.request.Request(
                    "https://%s/youtubei/v1/player"
                    "?prettyPrint=false" % host, data=payload, headers={
                        "Content-Type": "application/json",
                        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; "
                                      "Win64; x64) AppleWebKit/537.36 "
                                      "Chrome/131.0 Safari/537.36",
                        "X-YouTube-Client-Name": str(client_id),
                        "X-YouTube-Client-Version": version,
                        "Origin": "https://www.youtube.com"})
                with urllib.request.urlopen(req, timeout=10) as resp:
                    d = json.loads(resp.read(2_000_000).decode(
                        "utf-8", "replace"))
                vd = d.get("videoDetails") or {}
                thumbs = ((vd.get("thumbnail") or {})
                          .get("thumbnails") or [])
                put("innertube:" + name + "@" + host, vd.get("title"),
                    vd.get("author"), vd.get("shortDescription"),
                    thumbs[-1].get("url") if thumbs else "",
                    vd.get("lengthSeconds"))
                if not vd.get("lengthSeconds"):
                    fail("innertube:" + name + "@" + host,
                         (d.get("playabilityStatus") or {}).get("status"))
            except Exception as err:  # noqa: BLE001
                fail("innertube:" + name + "@" + host, err)
        def watch(host):
            # Watch page carries lengthSeconds/approxDurationMs in
            # ytInitialPlayerResponse even on bot-check pages.
            try:
                req = urllib.request.Request(
                    "https://%s/watch?v=%s&hl=en&gl=US" % (host, vid),
                    headers={"User-Agent": "Mozilla/5.0 (Windows NT "
                                           "10.0; Win64; x64) "
                                           "AppleWebKit/537.36 "
                                           "Chrome/131.0 Safari/537.36",
                             "Accept-Language": "en-US"})
                body = b""
                with urllib.request.urlopen(req, timeout=12) as resp:
                    while len(body) < 3_000_000:
                        chunk = resp.read(262144)
                        if not chunk:
                            break
                        body += chunk
                        if b'"lengthSeconds"' in body:
                            break
                m = re.search(rb'"lengthSeconds":"(\d+)"', body)
                if not m:
                    m2 = re.search(rb'"approxDurationMs":"(\d+)"', body)
                    if m2:
                        put("watch:" + host, None, None, None, None,
                            int(m2.group(1)) / 1000.0)
                        return
                    fail("watch:" + host, "no lengthSeconds")
                    return
                t = re.search(rb'<meta property="og:title" '
                              rb'content="([^"]*)"', body)
                put("watch:" + host,
                    t.group(1).decode("utf-8", "replace") if t else None,
                    None, None,
                    "https://i.ytimg.com/vi/%s/hqdefault.jpg" % vid,
                    int(m.group(1)))
            except Exception as err:  # noqa: BLE001
                fail("watch:" + host, err)
        def lemnos():
            # No-key YouTube Data API mirror: ISO8601 duration.
            try:
                d = _http_json(
                    "https://yt.lemnoslife.com/videos"
                    "?part=snippet,contentDetails&id=" + vid, timeout=12)
                items = d.get("items") or []
                if not items:
                    fail("lemnos", "no items")
                    return
                iso = ((items[0].get("contentDetails") or {})
                       .get("duration") or "")
                m = re.match(r"PT(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?",
                             iso)
                if not m:
                    fail("lemnos", "bad duration " + iso)
                    return
                dur = (int(m.group(1) or 0) * 3600
                       + int(m.group(2) or 0) * 60
                       + int(m.group(3) or 0))
                sn = items[0].get("snippet") or {}
                put("lemnos", sn.get("title"), sn.get("channelTitle"),
                    sn.get("description"),
                    "https://i.ytimg.com/vi/%s/hqdefault.jpg" % vid, dur)
            except Exception as err:  # noqa: BLE001
                fail("lemnos", err)
        def fresh_invidious():
            # Instance list goes stale (most old ones are dead);
            # discover current api=true instances and try any not
            # already tried, inside the same wave deadline.
            try:
                data = _http_json("https://api.invidious.io/"
                                  "instances.json", timeout=6)
                for _name, info in data:
                    uri = (info or {}).get("uri") or ""
                    if ((info or {}).get("type") == "https"
                            and (info or {}).get("api")
                            and uri
                            and uri != "https://yt.chocolatemoo53.com"):
                        threading.Thread(target=inv, args=(uri,),
                                         daemon=True).start()
            except Exception as err:  # noqa: BLE001
                fail("invidious-discovery", err)
        def ytdlp_flat():
            # yt-dlp metadata only (android_embedded first, as in
            # the download chain); LAST wave alone: it is the CPU
            # hog that starved the cheap sources in v158.
            if yt_dlp is None:
                fail("yt-dlp", "not available")
                return
            try:
                opts = {"quiet": True, "no_warnings": True,
                        "skip_download": True, "noplaylist": True,
                        "socket_timeout": 8, "extractor_retries": 0,
                        "extractor_args": {"youtube": {
                            "player_client": ["android_embedded"]}}}
                with yt_dlp.YoutubeDL(opts) as ydl:
                    info = ydl.extract_info(url, download=False)
                put("yt-dlp", (info or {}).get("title"),
                    (info or {}).get("uploader"),
                    (info or {}).get("description"),
                    (info or {}).get("thumbnail"),
                    (info or {}).get("duration"))
                if not (info or {}).get("duration"):
                    fail("yt-dlp", "no duration")
            except Exception as err:  # noqa: BLE001
                fail("yt-dlp", err)
        def wave(jobs, wait_seconds):
            threads = []
            for fn, args in jobs:
                th = threading.Thread(target=fn, args=args,
                                      daemon=True)
                th.start()
                threads.append(th)
            deadline = time.time() + wait_seconds
            while True:
                try:
                    return results.get(timeout=0.25)
                except queue.Empty:
                    pass
                if time.time() >= deadline:
                    return None
                # All sources answered (all failed): next wave now,
                # do not burn the rest of the wait for nothing.
                if not any(th.is_alive() for th in threads):
                    try:
                        return results.get(timeout=0.5)
                    except queue.Empty:
                        return None
        # Wave 1: the four sources verified answering 2026-12-31.
        result = wave(
            [(innertube, ("MWEB", "2.20241201.00.00", 2)),
             (innertube, ("WEB", "2.20241201.00.00", 1,
                          "m.youtube.com")),
             (pip, ("https://pipedapi.ducks.party",)),
             (inv, ("https://yt.chocolatemoo53.com",))], 12)
        # Wave 2: watch pages + lemnos + fresh discovery (any
        # wave-1 straggler landing here is still accepted).
        if result is None:
            result = wave(
                [(watch, ("www.youtube.com",)),
                 (watch, ("m.youtube.com",)),
                 (lemnos, ()), (fresh_invidious, ())], 14)
        # Wave 3: yt-dlp alone, nothing competing for CPU.
        if result is None:
            result = wave([(ytdlp_flat, ())], 15)
        if result is None:
            raise ValueError(
                "This YouTube link could not be checked "
                "right now. Please try again in a moment."
                + (" [" + "; ".join(errors[:8]) + "]"
                   if errors else ""))
        with _clips_yt_lock:
            _clips_yt_cache[vid] = (time.time(), dict(result))
            while len(_clips_yt_cache) > 512:
                _clips_yt_cache.pop(next(iter(_clips_yt_cache)))
        return result
    if is_tiktok_url(url):
        try:
            data = tikwm_resolve(url)
            if data.get("duration"):
                return shape(data.get("title"), data.get("author"),
                             "", data.get("cover"),
                             float(data["duration"]), "TikTok")
        except Exception:
            pass
        return public_info(extract_info(url))
    host = _host_of(url)
    if host.endswith("vimeo.com"):
        try:
            d = _http_json("https://vimeo.com/api/oembed.json?url="
                           + quote(url, safe=""), timeout=10)
            if d.get("duration"):
                return shape(d.get("title"), d.get("author_name"), "",
                             d.get("thumbnail_url"),
                             float(d["duration"]), "Vimeo")
        except Exception:
            pass
    if re.search(r"\.(mp4|webm|mov|mkv)(\?|$)", url, re.I):
        ffmpeg = ffmpeg_path()
        if ffmpeg:
            try:
                proc = subprocess.run(
                    [ffmpeg, "-v", "info", "-rw_timeout", "10000000",
                     "-user_agent", "Mozilla/5.0", "-i",
                     validate_public_url(url, max_length=16384),
                     "-frames:v", "1", "-f", "null", "-"],
                    capture_output=True, timeout=15)
                m = re.search(r"Duration:\s*(\d+):(\d+):([\d.]+)",
                              proc.stderr.decode("utf-8", "replace"))
                if m:
                    dur = (int(m.group(1)) * 3600 + int(m.group(2)) * 60
                           + float(m.group(3)))
                    if dur > 0:
                        return shape("MS DOWNLOADER Download", "", "",
                                     "", dur, "Direct")
            except Exception:
                pass
        raise ValueError("This video link could not be checked. "
                         "Please try another link.")
    return public_info(extract_info(url))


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
    return {"title": info.get("title") or "MS DOWNLOADER Download",
            "author": info.get("uploader") or info.get("channel") or "",
            "description": (info.get("description") or "")[:10000],
            "thumbnail": info.get("thumbnail") or "",
            "duration": info.get("duration"),
            "platform": info.get("extractor_key") or "",
            "formats": formats, "caption_languages": subs[:40]}


def _fmt_size(fmt):
    return fmt.get("filesize") or fmt.get("filesize_approx") or 0


def choose_streams(info, quality, prefer_decode=False):
    """Pick (video_fmt, audio_fmt) or (progressive_fmt, None)."""
    cap = {"best": 100000, "17280": 17280, "8640": 8640, "4320": 4320,
           "2160": 2160, "1920": 1920, "1080": 1080, "720": 720,
           "480": 480, "360": 360, "144": 144}.get(str(quality), 100000)
    formats = [f for f in (info.get("formats") or []) if f.get("url")
               and "m3u8" not in str(f.get("protocol") or "")
               and "manifest" not in str(f.get("url") or "")]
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
    if prefer_decode and cap <= 1920:
        # OOM guard: AV1/VP9 decode + re-encode on 512MB Render
        # restarts the server (owner hzFjZwmeHm4: AV1 1440 short
        # side = 2560 long side slipped under the 1920 cap).
        # Processed downloads take AVC only when AVC exists;
        # explicit 2160+ picker and ORIGINAL stay untouched.
        avc = lambda f: str(f.get("vcodec") or "").startswith(
            ("avc", "h264"))
        if any(avc(f) for f in videos + progressive):
            videos = [f for f in videos if avc(f)]
            progressive = [f for f in progressive if avc(f)]
    def vkey(f):
        # SPEED (owner 2026-12-27: sab sab say fast): same height par
        # sab say halka (kam bitrate) format. Pehlay max-tbr chuna
        # jata tha — YouTube par 2160p VP9 premium ~28 Mbps (~2.2GB)
        # jabke usi 2160p ka efficient format ~8.8 Mbps (~0.7GB) hai:
        # wohi resolution, ~3x kam bytes, ~3x tez download. Bulk/
        # Direct/Clips sab isi ek selection se guzartay hain.
        if prefer_decode:
            # Clip/filter re-encode: AVC decode free CPU par tez hai,
            # AV1 decode sust — usi height par AVC pehlay.
            return ((f.get("height") or 0),
                    1 if str(f.get("vcodec") or "").startswith(
                        ("avc", "h264")) else 0,
                    -(f.get("tbr") or 1e9))
        return ((f.get("height") or 0), -(f.get("tbr") or 1e9))
    if (info.get("extractor_key") or "").lower() == "instagram" \
            and (cap < 2160 or cap > 10000):
        # IG progressive formats (h264+aac, height unset, verified
        # 720x1280) stream directly; the taller VP9 dash split
        # forced a heavy decode/re-encode on Render and downloads
        # failed/crawled (v163: 1080/1920 caps also slipped into
        # the split because progressive height is unset, so the
        # 720p dash video looked "taller"). ORIGINAL/best and
        # every cap below an explicit 2160+ upscale pick take the
        # progressive file; explicit 2160+ picks keep the split.
        pool = [f for f in progressive
                if not str(f.get("format_id") or "").startswith("dash-")]
        if pool:
            return max(pool, key=lambda f: (f.get("tbr") or 0)), None
    if (info.get("extractor_key") or "").lower() in ("twitter", "x"):
        # X variants are progressive h264+aac mp4s. ORIGINAL/best
        # caps at 1080 (X's own top variant class; bigger picks
        # only add stall risk on Render), explicit caps respected,
        # never a split/mux. Live 2026-12-31 NASA ORIGINAL stalled
        # 17.1MB of 0.0MB near the end of the 720p file.
        pool = [f for f in progressive
                if (f.get("height") or 0) <= min(cap, 1080)] \
            or [f for f in progressive
                if (f.get("height") or 0) <= cap]
        if not pool:
            pool = progressive
            if pool:
                return min(pool, key=lambda f: (
                    (f.get("height") or 0) or 99999,
                    -(f.get("tbr") or 0))), None
        if pool:
            return max(pool, key=vkey), None
    if (info.get("extractor_key") or "").lower() == "tiktok":
        # Progressive TikTok formats already include audio; prefer them
        # over split h265+audio muxing, and never pick the watermarked
        # "download" format.
        pool = [f for f in progressive
                if f.get("format_id") not in ("download", "wm")]
        if not pool:
            # Cap below every clean format (e.g. 720 vs 1024 source):
            # take clean above-cap, never the watermarked download.
            pool = [f for f in formats
                    if f.get("vcodec") not in (None, "none")
                    and f.get("acodec") not in (None, "none")
                    and f.get("format_id") not in ("download", "wm")]
        if pool:
            # h264 first, then height: the taller bytevc1/h265 CDN
            # format 403s on byte fetch (verified 2026-12-31 Khaby
            # best/1920), h264 1024 serves fine.
            return max(pool, key=lambda f: (
                1 if str(f.get("vcodec") or "").startswith(("h264", "avc")) else 0,
                (f.get("height") or 0),
                f.get("tbr") or 0)), None
    if videos and audios:
        best_v = max(videos, key=vkey)
        best_prog = max(progressive, key=vkey) if progressive else None
        # Split sirf tab jab height waqai zyada ho; barabar height par
        # progressive tez hai (parallel ranges, ffmpeg mux nahi).
        if not best_prog or (best_v.get("height") or 0) > (best_prog.get("height") or 0):
            best_a = max(audios, key=lambda f: (
                0 if str(f.get("format_id") or "").endswith("-drc") else 1,
                1 if str(f.get("acodec") or "").startswith("mp4a") else 0,
                f.get("abr") or f.get("tbr") or 0))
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
    formats = [f for f in (info.get("formats") or []) if f.get("url")
               and "m3u8" not in str(f.get("protocol") or "")
               and "manifest" not in str(f.get("url") or "")]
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
    name = re.sub(r"[\\/:*?\"<>|]+", " ", title or "MS DOWNLOADER Download")
    name = re.sub(r"\s+", " ", name).strip()[:90] or "MS DOWNLOADER Download"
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
    "/babar-photo.jpg": ("babar-photo.jpg", "image/jpeg"),
    "/mudasir-photo.jpg": ("mudasir-photo.jpg", "image/jpeg"),
    "/bh-icon-192.png": ("bh-icon-192.png", "image/png"),
    "/bh-icon-512.png": ("bh-icon-512.png", "image/png"),
    "/bh-icon-maskable-512.png": ("bh-icon-maskable-512.png", "image/png"),
    "/bh-apple-touch-icon.png": ("bh-apple-touch-icon.png", "image/png"),
    "/bh-brother-logo-v2.png": ("bh-brother-logo-v2.png", "image/png"),
    "/bh-logo-icon.png": ("bh-logo-icon.png", "image/png"),
    "/favicon.ico": ("favicon.ico", "image/x-icon"),
}
_static_cache = {}

# Hammad photo assets embedded as base64 (2026-12-28): the composite MS
# logo now carries Hammad's new photo in the center (Mudasir and Babar
# photos unchanged), plus matching icon sizes and Hammad's admin photo.
_EMBEDDED_ASSETS = {
    "chk-logo.png": hammad_assets.LOGO512,
    "icon-512.png": hammad_assets.LOGO512,
    "bh-icon-512.png": hammad_assets.LOGO512,
    "bh-logo-icon.png": hammad_assets.LOGO512,
    "bh-brother-logo-v2.png": hammad_assets.LOGO512,
    "icon-192.png": hammad_assets.ICON192,
    "bh-icon-192.png": hammad_assets.ICON192,
    "apple-touch-icon.png": hammad_assets.APPLE180,
    "bh-apple-touch-icon.png": hammad_assets.APPLE180,
    "icon-maskable-512.png": hammad_assets.MASKABLE512,
    "bh-icon-maskable-512.png": hammad_assets.MASKABLE512,
    "favicon.ico": hammad_assets.FAVICON,
    "admin-photo.jpg": hammad_assets.ADMIN_JPG,
    "babar-photo.jpg": hammad_assets.BABAR_JPG,
    "mudasir-photo.jpg": hammad_assets.MUDASIR_JPG,
}


_build_id_cache = [0.0, ""]


def build_id():
    now = time.time()
    if _build_id_cache[1] and now - _build_id_cache[0] < 30:
        return _build_id_cache[1]
    try:
        stamp = os.path.getmtime(os.path.join(ROOT, "index.html"))
    except OSError:
        stamp = 0
    value = hashlib.sha256(str(stamp).encode()).hexdigest()[:12]
    _build_id_cache[0], _build_id_cache[1] = now, value
    return value


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "MS DOWNLOADER"
    timeout = 60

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

    def send_json(self, obj, status=200, extra=None):
        headers = {"Cache-Control": "no-store"}
        headers.update(extra or {})
        self.send_bytes(json.dumps(obj).encode(),
                        "application/json; charset=utf-8", status, headers)

    def security_headers(self):
        # Bearer-token API (no cookies), so a permissive CORS origin is
        # safe and lets the Chrome extension / other clients call it.
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("X-Content-Type-Options", "nosniff")
        # No X-Frame-Options: CSP frame-ancestors below governs framing
        # (self + Chrome extension side panel for the full-app extension).
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Strict-Transport-Security",
                         "max-age=31536000; includeSubDomains")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("X-Permitted-Cross-Domain-Policies", "none")
        self.send_header("Permissions-Policy",
                         "camera=(), microphone=(), geolocation=(), payment=()")
        self.send_header("Cross-Origin-Opener-Policy", "same-origin-allow-popups")
        self.send_header("Content-Security-Policy",
                         "default-src 'self'; script-src 'self' 'unsafe-inline' "
                         "https://accounts.google.com https://apis.google.com "
                         "https://translate.google.com "
                         "https://translate.googleapis.com https://www.youtube.com "
                         "https://s.ytimg.com; "
                         "style-src 'self' 'unsafe-inline' https://www.gstatic.com "
                         "https://docs.google.com https://apis.google.com; "
                         "img-src 'self' data: blob: https:; media-src 'self' blob:; "
                         "connect-src 'self' https://accounts.google.com "
                         "https://www.googleapis.com https://docs.googleapis.com "
                         "https://sheets.googleapis.com "
                         "https://openidconnect.googleapis.com "
                         "https://translate.googleapis.com https://www.youtube.com "
                         "https://yt.chocolatemoo53.com "
                         "https://*.chocolatemoo53.com "
                         "https://pipedapi.ducks.party "
                         "https://piped-proxy.ducks.party; "
                         "frame-src https://accounts.google.com "
                         "https://docs.google.com https://drive.google.com "
                         "https://www.youtube.com "
                         "https://www.youtube-nocookie.com; "
                         "object-src 'none'; frame-ancestors 'self' chrome-extension:; "
                         "form-action 'self'; upgrade-insecure-requests; "
                         "base-uri 'self'")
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
        limit = (12_000_000 if "/api/admin/members/bulk" in (self.path or "")
                 else 3_000_000)
        if length > limit:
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

    def send_session_error(self, message, info):
        code = (info or {}).get("code", "")
        status = 503 if code == "temporary" else 403
        self.send_json({"error": message, "code": code}, status)

    def require_session(self, admin=False):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            self.send_session_error(message, info)
            return None, None
        if info["locked"]:
            self.send_json({"error": "Please enter the password to open MS DOWNLOADER.",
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
            parsed = urlparse(self.path)
            path = parsed.path
            # Always consume the request body first so no leftover
            # bytes can desync the next keep-alive request. The
            # Clips upload is the one exception: its body (up to
            # 200MB) is streamed to a temp file by its handler
            # AFTER the session check, never buffered in RAM.
            if not (path == "/api/clips-upload"
                    and self.command == "POST"):
                self._consume_body()
            if len(self.path) > 4096:
                return self.send_json({"error": "Invalid request."}, 400)
            if path in STATIC_FILES and self.command in ("GET", "HEAD"):
                return self.serve_static(path)
            if path.startswith("/api/"):
                # Health/version/google-config are tiny + cacheable;
                # rate-limiting them only breaks load balancers and
                # millions of clients polling for silent updates.
                if path not in ("/api/health", "/api/version",
                                "/api/google-config"):
                    bucket = "download" if path in (
                        "/api/download", "/api/clips-upload",
                        "/api/clips-part", "/api/clips-status") else (
                        "auth" if path.startswith("/api/auth") else (
                            "admin" if path.startswith("/api/admin") else "api"))
                    if not rate_ok(bucket, self.client_ip()):
                        return self.send_json(
                            {"error": "Too many requests. Please wait a moment."},
                            429, {"Retry-After": "10"})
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
        cached = _static_cache.get(filename)
        if filename in _EMBEDDED_ASSETS:
            if not cached:
                raw = base64.b64decode(_EMBEDDED_ASSETS[filename])
                etag = '"' + hashlib.sha256(raw).hexdigest()[:16] + '"'
                cached = (0, raw, gzip.compress(raw, 6), etag)
                _static_cache[filename] = cached
        else:
            full = os.path.join(ROOT, filename)
            try:
                mtime = os.path.getmtime(full)
            except OSError:
                return self.send_json({"error": "Not found."}, 404)
            if not cached or cached[0] != mtime:
                with open(full, "rb") as fh:
                    raw = fh.read()
                etag = '"' + hashlib.sha256(raw).hexdigest()[:16] + '"'
                cached = (mtime, raw, gzip.compress(raw, 6), etag)
                _static_cache[filename] = cached
        etag = cached[3]
        if self.headers.get("If-None-Match") == etag and filename not in (
                "index.html", "sw.js", "manifest.webmanifest"):
            self.send_response(304)
            self.send_header("ETag", etag)
            self.send_header("Cache-Control", "public, max-age=604800, immutable")
            self.security_headers()
            self.end_headers()
            return
        cache = ("no-store, no-cache, must-revalidate" if filename in ("index.html", "sw.js", "manifest.webmanifest")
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
            return self.send_json(
                {"ok": True, "app": "MS DOWNLOADER", "api": 1,
                 "permanent_storage": bool(DATABASE_URL),
                 "google_configured": bool(GOOGLE_CLIENT_ID),
                 "downloads": _download_gate.stats(),
                 "youtube_extract": _extract_diag.get("last_youtube"),
                 "js_runtime": next((r for r in ("deno", "node")
                                     if shutil.which(r)), None)},
                extra={"Cache-Control": "public, max-age=2"})
        if path == "/api/version" and method == "GET":
            return self.send_json({"build": build_id(), "api": 1},
                                  extra={"Cache-Control": "no-store"})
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
        if path == "/api/presence" and method == "POST":
            payload, info = self.require_session()
            if not payload:
                return
            body = self.read_json()
            store_presence(info["email"], info["role"],
                           online=body.get("online") is not False)
            return self.send_json({"ok": True,
                                   "server_time": int(time.time())})
        if path == "/api/gdocs-state" and method in ("GET", "POST"):
            payload, info = self.require_session()
            if not payload:
                return
            if method == "GET":
                return self.send_json(
                    {"state": store_gdocs_get(info["email"])})
            state = store_gdocs_set(info["email"], self.read_json())
            return self.send_json({"ok": True, "state": state})
        if path == "/api/account-state" and method in ("GET", "POST"):
            payload, info = self.require_session()
            if not payload:
                return
            # ISOLATION: the account email comes ONLY from the
            # authenticated session. Any email field in the request
            # body is ignored, so one Gmail can never read or write
            # another Gmail's settings/profiles.
            if method == "GET":
                return self.send_json(
                    {"state": store_account_state_get(info["email"])})
            result = store_account_state_set(info["email"],
                                             self.read_json())
            return self.send_json(result)
        if path == "/api/my-records" and method in ("GET", "POST"):
            payload, info = self.require_session()
            if not payload:
                return
            # ISOLATION: records belong to the session Gmail only.
            # Any email field in the body is ignored.
            if method == "GET":
                return self.send_json(
                    {"records": store_user_records_list(info["email"]),
                     "email": info["email"]})
            body = self.read_json()
            kind = str(body.get("kind") or "").strip().lower()
            # Login/logout are server-recorded only, never client-made.
            if kind in ("login", "logout"):
                return self.send_json({"ok": True, "ignored": True})
            entry = store_user_record_add(
                info["email"], kind, body.get("detail"))
            return self.send_json({"ok": bool(entry), "record": entry})
        if path == "/api/my-records/delete" and method == "POST":
            payload, info = self.require_session()
            if not payload:
                return
            body = self.read_json()
            removed = store_user_records_delete(
                info["email"], body.get("ids"),
                clear_all=body.get("all") is True)
            return self.send_json({"ok": True, "removed": removed})
        if path == "/api/settings-template" and method in ("GET", "POST"):
            payload, info = self.require_session()
            if not payload:
                return
            if method == "GET":
                # Every authenticated account (admin + member) reads
                # the template so settings are identical everywhere.
                return self.send_json(
                    {"template": store_settings_template_get()})
            # Write: main/permanent admin session ONLY. Members and
            # added admins can never change everyone's settings.
            pinned = os.environ.get(
                "CHK_TEMPLATE_ADMIN_EMAIL", "").strip().lower()
            if not info.get("main_admin") or (
                    pinned and info["email"] != pinned):
                return self.send_json(
                    {"error": "Only the Main Admin can publish the "
                              "shared settings."}, 403)
            template = store_settings_template_set(info["email"],
                                                   self.read_json())
            return self.send_json({"ok": True, "template": template})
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
            if (query.get("clips") or [""])[0] == "1":
                return self.send_json(clips_info(url))
            return self.send_json(public_info(extract_info(url)))
        if path == "/api/profile" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            url = (query.get("url") or [""])[0]
            try:
                limit = max(1, min(1000, int(
                    (query.get("limit") or ["200"])[0])))
            except Exception:
                limit = 200
            return self.send_json(extract_profile_links(url, limit))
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
        if path == "/api/clips-upload" and method == "POST":
            payload, info = self.require_session()
            if not payload:
                # Body was not consumed; close so leftover upload
                # bytes cannot desync the next request.
                self.close_connection = True
                return
            return self.clips_upload(info)
        if path == "/api/clips-status" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            return self.clips_status(info, query)
        if path == "/api/clips-part" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            return self.clips_part(info, query)
        if path == "/api/plans" and method == "GET":
            payload, info = self.require_session(admin=True)
            if not payload:
                return
            return self.send_json({"plans": PLANS})
        if path == "/api/my-devices" and method == "GET":
            payload, info = self.require_session()
            if not payload:
                return
            mine = [g for g in store_list_device_sessions()
                    if g["email"] == (info.get("email") or "").lower()]
            devices = mine[0]["devices"] if mine else []
            for d in devices:
                d["current"] = d["jti"] == payload.get("jti")
                d.pop("jti", None)
            return self.send_json({"devices": devices,
                                   "device_count": len(devices)})
        if path.startswith("/api/admin/"):
            payload, info = self.require_session(admin=True)
            if not payload:
                return
            return self.admin_api(path, payload, info, query)
        return self.send_json({"error": "Not found."}, 404)

    # ---------- YouTube Clips client-fetch pipeline (v161) ----------
    def _clips_job_for(self, info, query):
        _clips_jobs_sweep()
        jid = (query.get("id") or [""])[0]
        with _CLIPS_JOBS_LOCK:
            job = _CLIPS_JOBS.get(jid)
        if not job or job.get("email") != (info.get("email") or ""):
            return None
        return job

    def clips_status(self, info, query):
        job = self._clips_job_for(info, query)
        if not job:
            return self.send_json(
                {"error": "This clips job has expired. Please try again."},
                404)
        return self.send_json({
            "id": job["id"], "status": job["status"],
            "height": job.get("height") or 0,
            "parts": [{"index": p["index"], "status": p["status"],
                       "size": p.get("size") or 0,
                       "duration": p["duration"],
                       "error": p.get("error") or ""}
                      for p in job["parts"]]})

    def clips_part(self, info, query):
        job = self._clips_job_for(info, query)
        if not job:
            return self.send_json(
                {"error": "This clips job has expired. Please try again."},
                404)
        try:
            index = int((query.get("index") or ["-1"])[0])
        except (TypeError, ValueError):
            index = -1
        part = next((p for p in job["parts"]
                     if p["index"] == index), None)
        if not part or part["status"] != "ready" \
                or not os.path.isfile(part.get("path") or ""):
            return self.send_json(
                {"error": "This part is not ready yet."}, 404)
        size = os.path.getsize(part["path"])
        start, end = 0, size - 1
        range_hdr = self.headers.get("Range") or ""
        m = re.match(r"bytes=(\d*)-(\d*)$", range_hdr.strip())
        status = 200
        if m and (m.group(1) or m.group(2)):
            if m.group(1):
                start = int(m.group(1))
                end = int(m.group(2)) if m.group(2) else size - 1
            else:
                start = max(0, size - int(m.group(2)))
            end = min(end, size - 1)
            if start > end or start >= size:
                self.send_response(416)
                self.send_header("Content-Range", "bytes */%d" % size)
                self.send_header("Content-Length", "0")
                self.security_headers()
                self.end_headers()
                return
            status = 206
        length = end - start + 1
        filename = safe_filename(
            "%s — Part %02d" % (job.get("title") or "MS DOWNLOADER",
                                index + 1), "mp4")
        self._response_started = True
        self.send_response(status)
        self.send_header("Content-Type", "video/mp4")
        self.send_header("Content-Length", str(length))
        self.send_header("Accept-Ranges", "bytes")
        if status == 206:
            self.send_header("Content-Range",
                             "bytes %d-%d/%d" % (start, end, size))
        self.send_header(
            "Content-Disposition",
            "attachment; filename*=UTF-8''" + quote(filename))
        self.send_header("X-CHK-Total", str(size))
        self.send_header("X-CHK-Total-Exact", "1")
        self.send_header("X-CHK-Height", str(job.get("height") or 0))
        self.security_headers()
        self.end_headers()
        if self.command == "HEAD":
            return
        with open(part["path"], "rb") as fh:
            fh.seek(start)
            remaining = length
            while remaining > 0:
                chunk = fh.read(min(1 << 20, remaining))
                if not chunk:
                    break
                self.wfile.write(chunk)
                remaining -= len(chunk)

    def clips_upload(self, info):
        """Receive browser-fetched source, cut exact parts async.

        Multipart fields: plan (JSON {title, ratio, parts:[{start,
        duration}]}), video (file, required), audio (file,
        optional). Streamed to a temp dir; total cap
        _CLIPS_UPLOAD_MAX. Returns {id, totalParts} at once; the
        client polls /api/clips-status and downloads each part
        from /api/clips-part as it becomes ready.
        """
        _clips_jobs_sweep()
        ctype = self.headers.get("Content-Type") or ""
        m = re.search(r"boundary=([^;]+)", ctype)
        if "multipart/form-data" not in ctype or not m:
            self.close_connection = True
            return self.send_json(
                {"error": "Invalid clips upload. Please try again."}, 400)
        boundary = m.group(1).strip().strip('"').encode()
        try:
            total_len = int(self.headers.get("Content-Length") or 0)
        except (TypeError, ValueError):
            total_len = 0
        if total_len <= 0 or total_len > _CLIPS_UPLOAD_MAX + 1_000_000:
            self.close_connection = True
            return self.send_json(
                {"error": "This video is too large for Clips "
                          "(%d MB limit). Please try a shorter video."
                          % (_CLIPS_UPLOAD_MAX // (1024 * 1024))}, 413)
        if not disk_has_room(int(total_len * 2.2 / (1024 * 1024)) + 64):
            self.close_connection = True
            return self.send_json(
                {"error": "The server is busy. Please try again "
                          "in a moment."}, 503)
        job_dir = tempfile.mkdtemp(prefix="chk-clips-")
        fields = {}
        files = {}
        try:
            self._read_multipart(boundary, total_len, job_dir,
                                 fields, files)
        except ValueError as err:
            shutil.rmtree(job_dir, ignore_errors=True)
            self.close_connection = True
            return self.send_json({"error": str(err)}, 400)
        except Exception:
            shutil.rmtree(job_dir, ignore_errors=True)
            self.close_connection = True
            return self.send_json(
                {"error": "The upload did not finish. Please try again."},
                400)
        try:
            plan = json.loads(fields.get("plan") or "{}")
        except Exception:
            plan = {}
        parts_plan = plan.get("parts") if isinstance(plan, dict) else None
        video_path = files.get("video")
        if not video_path or not os.path.getsize(video_path) \
                or not isinstance(parts_plan, list) \
                or not (1 <= len(parts_plan) <= 500):
            shutil.rmtree(job_dir, ignore_errors=True)
            return self.send_json(
                {"error": "Invalid clips plan. Please check the "
                          "video again and try again."}, 400)
        parts = []
        for i, seg in enumerate(parts_plan):
            try:
                start = float(seg.get("start") or 0)
                duration = float(seg.get("duration") or 0)
            except (TypeError, ValueError, AttributeError):
                start, duration = -1, 0
            if start < 0 or duration <= 0 or duration > 86400 \
                    or start > 86400 * 2:
                shutil.rmtree(job_dir, ignore_errors=True)
                return self.send_json(
                    {"error": "Invalid clips plan. Please check the "
                              "video again and try again."}, 400)
            parts.append({"index": i, "start": start,
                          "duration": duration, "status": "pending",
                          "size": 0, "error": "",
                          "path": os.path.join(
                              job_dir, "part-%03d.mp4" % (i + 1))})
        ratio = str(plan.get("ratio") or "")
        if ratio not in ("9:16", "16:9", "1:1", "4:5"):
            ratio = ""
        job = {"id": uuid.uuid4().hex, "dir": job_dir,
               "email": info.get("email") or "",
               "title": str(plan.get("title") or "MS DOWNLOADER")[:120],
               "ratio": ratio, "status": "cutting", "height": 0,
               "parts": parts, "expires": time.time() + _CLIPS_JOB_TTL}
        with _CLIPS_JOBS_LOCK:
            _CLIPS_JOBS[job["id"]] = job
        thread = threading.Thread(
            target=self._clips_cut_job,
            args=(job, video_path, files.get("audio")), daemon=True)
        thread.start()
        return self.send_json({"id": job["id"],
                               "totalParts": len(parts)})

    def _read_multipart(self, boundary, total_len, job_dir,
                        fields, files):
        """Stream-parse multipart/form-data into temp files.

        Only the small plan field is kept in memory; video/audio
        stream straight to disk. Raises ValueError with a clean
        message on any malformed/oversized input.
        """
        delim = b"--" + boundary
        buf = b""
        remaining = total_len
        received = 0

        def fill():
            nonlocal buf, remaining, received
            if remaining <= 0:
                return False
            chunk = self.rfile.read(min(1 << 18, remaining))
            if not chunk:
                remaining = 0
                return False
            remaining -= len(chunk)
            received += len(chunk)
            if received > _CLIPS_UPLOAD_MAX + 1_000_000:
                raise ValueError(
                    "This video is too large for Clips (%d MB limit)."
                    % (_CLIPS_UPLOAD_MAX // (1024 * 1024)))
            buf += chunk
            return True

        # Skip preamble up to the first delimiter line.
        while True:
            idx = buf.find(delim)
            if idx >= 0 and len(buf) >= idx + len(delim) + 2:
                buf = buf[idx + len(delim):]
                break
            if not fill():
                raise ValueError("Invalid clips upload.")
            # Only trim a preamble with no delimiter in it; the
            # first fill is 256KB and already holds the delimiter
            # plus the first part — trimming that lost the upload.
            if len(buf) > 65536 and delim not in buf:
                buf = buf[-len(delim):]
        while True:
            if buf.startswith(b"--"):
                break  # closing delimiter
            if buf.startswith(b"\r\n"):
                buf = buf[2:]
            # Part headers.
            while b"\r\n\r\n" not in buf:
                if not fill():
                    raise ValueError("Invalid clips upload.")
                if len(buf) > 65536:
                    raise ValueError("Invalid clips upload.")
            header_blob, buf = buf.split(b"\r\n\r\n", 1)
            headers = header_blob.decode("utf-8", "replace")
            name_m = re.search(r'name="([^"]+)"', headers)
            file_m = re.search(r'filename="([^"]*)"', headers)
            name = name_m.group(1) if name_m else ""
            is_file = bool(file_m and file_m.group(1))
            sink = None
            sink_path = None
            field_chunks = []
            if is_file and name in ("video", "audio") \
                    and name not in files:
                ext = os.path.splitext(file_m.group(1))[1].lower()
                if ext not in (".mp4", ".webm", ".mkv", ".mov",
                               ".m4a", ".mp3", ".ogg", ".opus"):
                    ext = ".mp4" if name == "video" else ".m4a"
                sink_path = os.path.join(job_dir, name + ext)
                sink = open(sink_path, "wb")
                files[name] = sink_path
            marker = b"\r\n" + delim
            try:
                while True:
                    idx = buf.find(marker)
                    if idx >= 0:
                        data, buf = buf[:idx], buf[idx + len(marker):]
                        if sink:
                            sink.write(data)
                        elif name and not is_file:
                            field_chunks.append(data)
                        break
                    # Flush all but a possible partial marker tail.
                    keep = len(marker) + 2
                    if len(buf) > keep:
                        data, buf = buf[:-keep], buf[-keep:]
                        if sink:
                            sink.write(data)
                        elif name and not is_file:
                            field_chunks.append(data)
                            if sum(len(c) for c in field_chunks) > 200_000:
                                raise ValueError("Invalid clips upload.")
                    if not fill():
                        raise ValueError("The upload did not finish.")
            finally:
                if sink:
                    sink.close()
            if name and not is_file:
                fields[name] = b"".join(field_chunks).decode(
                    "utf-8", "replace")
            # buf now starts after the delimiter: either "--" (end)
            # or "\r\n" + next part; loop handles both. Make sure
            # at least 2 bytes are available to decide.
            while len(buf) < 2 and fill():
                pass
            if len(buf) < 2:
                break

    def _clips_cut_job(self, job, video_path, audio_path):
        try:
            src_dur, src_h, src_audio = _probe_media_file(video_path)
            job["height"] = min(src_h, 1280) if src_h else 0
            if src_dur <= 0:
                raise ValueError(
                    "This video could not be read. Please try again.")
            ffmpeg = ffmpeg_path()
            if not ffmpeg:
                raise ValueError(
                    "Cutting is not available right now. "
                    "Please try again in a moment.")

            def cut(part):
                start = part["start"]
                duration = part["duration"]
                if start >= src_dur:
                    raise ValueError(
                        "This part is beyond the video length.")
                duration = min(duration, src_dur - start)
                cmd = [ffmpeg, "-v", "error", "-threads", "1",
                       "-filter_threads", "1",
                       "-filter_complex_threads", "1",
                       "-fflags", "+genpts+discardcorrupt"]
                if start:
                    cmd += ["-ss", "%.3f" % start]
                cmd += ["-i", video_path]
                audio_index = None
                if audio_path:
                    if start:
                        cmd += ["-ss", "%.3f" % start]
                    cmd += ["-i", audio_path]
                    audio_index = 1
                cmd += ["-t", "%.3f" % duration]
                chain = []
                ratio = job.get("ratio") or ""
                if ratio in ("9:16", "16:9", "1:1", "4:5"):
                    rw, rh = (int(x) for x in ratio.split(":"))
                    chain.append(
                        "crop='min(iw,ih*%d/%d)':'min(ih,iw*%d/%d)'"
                        % (rw, rh, rh, rw))
                # Same clean-clip finish as stream_video: cap 1280
                # height, yuv420p, PTS rebased, no watermark/logo/
                # captions/enhance anywhere.
                chain += ["scale=-2:min(1280\\,ih)", "format=yuv420p",
                          "setpts=PTS-STARTPTS"]
                cmd += ["-vf", ",".join(chain), "-map", "0:v:0"]
                if audio_index is not None:
                    cmd += ["-map", "%d:a:0" % audio_index]
                elif src_audio:
                    cmd += ["-map", "0:a:0"]
                af = ["aresample=48000:async=1:first_pts=0",
                      "atrim=0:%.3f" % duration,
                      "asetpts=PTS-STARTPTS"]
                cmd += ["-af", ",".join(af),
                        "-c:v", "libx264", "-profile:v", "high",
                        "-preset", "ultrafast", "-crf", "23",
                        "-x264-params",
                        "cabac=0:ref=1:me=dia:subq=0:trellis=0:"
                        "aq-mode=0:mbtree=0:weightp=0:8x8dct=0:"
                        "threads=1:sliced-threads=0:rc-lookahead=0",
                        "-bf", "0", "-g", "250", "-keyint_min", "30",
                        "-sc_threshold", "0",
                        "-c:a", "aac", "-profile:a", "aac_low",
                        "-b:a", "128k", "-ar", "48000", "-ac", "2",
                        "-avoid_negative_ts", "make_zero",
                        "-movflags", "+faststart",
                        "-map_metadata", "-1", "-map_chapters", "-1",
                        "-y", part["path"]]
                # One weighted unit per part, like clean clips in
                # stream_video: up to 3 parts cut in parallel, a
                # heavy job still takes all units.
                if not _ffmpeg_units.acquire(timeout=900):
                    raise ValueError(
                        "The server is busy. Please try again "
                        "in a moment.")
                try:
                    timeout = max(180, min(900, int(duration * 20) + 120))
                    proc = subprocess.run(
                        cmd, capture_output=True, text=True,
                        timeout=timeout)
                finally:
                    _ffmpeg_units.release()
                if proc.returncode != 0 \
                        or not os.path.isfile(part["path"]) \
                        or os.path.getsize(part["path"]) <= 0:
                    raise ValueError(
                        "This part could not be cut. "
                        "Please try again.")
                out_dur, out_h, _ = _probe_media_file(part["path"])
                tol = max(1.0, duration * 0.05 + 0.5)
                if out_dur and abs(out_dur - duration) > tol:
                    raise ValueError(
                        "This part could not be cut exactly. "
                        "Please try again.")
                if out_h:
                    job["height"] = out_h
                part["size"] = os.path.getsize(part["path"])
                part["status"] = "ready"

            # Cut in parallel (ffmpeg units cap real concurrency);
            # each part reports ready/failed on its own so one bad
            # part never blocks the rest.
            threads = []
            for part in job["parts"]:
                def run(p=part):
                    try:
                        cut(p)
                    except Exception as err:
                        p["status"] = "failed"
                        p["error"] = str(err) or "Cut failed."
                th = threading.Thread(target=run, daemon=True)
                th.start()
                threads.append(th)
                if len(threads) >= 6:
                    for t in threads:
                        t.join()
                    threads = []
            for t in threads:
                t.join()
            ready = sum(1 for p in job["parts"]
                        if p["status"] == "ready")
            job["status"] = "done" if ready else "failed"
        except Exception as err:
            job["status"] = "failed"
            for part in job["parts"]:
                if part["status"] == "pending":
                    part["status"] = "failed"
                    part["error"] = str(err) or "Cut failed."
        finally:
            # Source bytes are never kept; parts expire with job.
            for path in (video_path, audio_path):
                if path:
                    try:
                        os.unlink(path)
                    except OSError:
                        pass
            job["expires"] = time.time() + _CLIPS_JOB_TTL

    # ---------- auth endpoints ----------
    def finish_login(self, payload, token, info):
        self.send_json({"token": token, "require_password": True, **info})

    def auth_google(self):
        body = self.read_json()
        credential = str(body.get("credential") or "")
        if not credential:
            raise ValueError("Gmail login could not be verified. Please try again.")
        email, name = verify_google_credential(credential)
        sweep_expired()
        role, row = access_for_email(email)
        if role is None:
            return self.send_json(
                {"error": "Your Gmail is not added. If you have not purchased a "
                          "plan, please contact us on WhatsApp."}, 403)
        if role == "member" and not member_active(row):
            return self.send_json(
                {"error": "Your plan has expired. Please contact us on WhatsApp "
                          "to renew."}, 403)
        if role == "admin" and not is_main_admin(email) \
                and not member_active(row):
            return self.send_json(
                {"error": "Your Admin access has expired. Please contact "
                          "the Main Admin to renew."}, 403)
        main = is_main_admin(email)
        plan = (row or {}).get("plan", "Unlimited" if role == "admin" else "")
        expires = (row or {}).get("expires")
        payload, token = new_session(email, name, role, "gmail", main, plan, expires)
        if role == "member":
            store_bind_device(email, payload["jti"])
        store_register_device_session(
            email, payload["jti"], role,
            self.headers.get("User-Agent", ""),
            (row or {}).get("device_limit", 1) if role == "member" else 0)
        record_login("gmail", role, name, email,
                     self.headers.get("User-Agent", ""), self.client_ip())
        try:
            store_user_record_add(
                email, "login",
                "%s (%s) signed in with Gmail %s"
                % (name or email, role, email))
        except Exception:
            pass
        self.finish_login(payload, token,
                          {"role": role, "name": name, "email": email, "plan": plan,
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
                          {"role": "admin", "name": "Admin", "email": "", "plan": "Unlimited",
                           "expires": None, "main_admin": True,
                           "plan_status": plan_status(
                               "admin", {"plan": "Unlimited",
                                         "expires": None})})

    def auth_unlock(self):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            return self.send_session_error(message, info)
        body = self.read_json()
        if not verify_reopen_password(body.get("password")):
            return self.send_json(
                {"error": "Wrong password. Please enter the correct password."}, 401)
        try:
            store_unlock(payload["jti"])
        except Exception:
            return self.send_session_error(
                "Connection problem. Your login is safe — "
                "please try again in a moment.", {"code": "temporary"})
        payload = dict(payload, unlocked=True)
        self.send_json({"token": renew_token(payload), "unlocked": True, **info,
                        "locked": False})

    def auth_relock(self):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            return self.send_session_error(message, info)
        if payload.get("unlocked") and time.time()-_recent_unlock.get(payload["jti"],0)<1800:
            return self.send_json({**info, "locked": False})
        try:
            store_lock(payload["jti"])
        except Exception:
            return self.send_session_error(
                "Connection problem. Your login is safe — "
                "please try again in a moment.", {"code": "temporary"})
        self.send_json({**info, "locked": True})

    def auth_logout(self):
        payload = self.bearer_payload()
        if payload:
            try:
                store_user_record_add(
                    payload.get("email", ""), "logout",
                    "%s (%s) logged out — Gmail %s"
                    % (payload.get("name") or payload.get("email", ""),
                       payload.get("role", ""),
                       payload.get("email", "")))
            except Exception:
                pass
            store_revoke(payload.get("jti", ""), payload.get("email", ""))
        self.send_json({"ok": True})

    def auth_check(self):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            return self.send_session_error(message, info)
        store_touch_device(payload.get("jti", ""))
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
                             "inside MS DOWNLOADER to open private Docs.")
        if "<html" in text[:200].lower():
            raise ValueError("This Doc is private. Log in with Google inside MS DOWNLOADER "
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
                             "inside MS DOWNLOADER.")
        self.send_json({"links": self._extract_links(text)})

    # ---------- Admin Board ----------
    def admin_api(self, path, payload, info, query=None):
        method = self.command
        query = query or {}
        if path == "/api/admin/devices" and method == "GET":
            groups = store_list_device_sessions()
            for g in groups:
                for d in g["devices"]:
                    d["current"] = d["jti"] == payload.get("jti")
            return self.send_json({
                "accounts": groups,
                "total_devices": sum(g["device_count"] for g in groups)})
        if path == "/api/admin/devices/revoke" and method == "POST":
            body = self.read_json()
            ok, message = store_revoke_device_session(
                body.get("jti"), payload.get("jti"))
            if not ok:
                return self.send_json({"error": message}, 400)
            return self.send_json({"ok": True})
        if path == "/api/admin/platforms" and method == "GET":
            # Sirf Admin ko dikhe ke kaun si platforms connected hain.
            # Members ko bilkul nahi (admin_api pehle hi admin-only).
            off = set(platform_disconnected())
            return self.send_json({
                "platforms": [{"name": n, "connected": n not in off,
                               "domain": PLATFORM_REGISTRY[n]["domain"],
                               "extractor": PLATFORM_REGISTRY[n]["extractor"],
                               "support": PLATFORM_REGISTRY[n]["support"]}
                              for n in CONNECTED_PLATFORMS],
                "count": len(CONNECTED_PLATFORMS),
                "connected_count": len(CONNECTED_PLATFORMS) - len(off)})
        if path == "/api/admin/platforms/toggle" and method == "POST":
            body = self.read_json()
            name = str(body.get("name") or "").strip()
            if name not in CONNECTED_PLATFORMS:
                return self.send_json({"error": "Unknown platform."}, 400)
            off = platform_set_connected(name, bool(body.get("connected")))
            return self.send_json({"ok": True, "name": name,
                                   "connected": name not in off})
        if path == "/api/admin/report-summary" and method == "GET":
            # MS 100 Report System: Admin summary only. admin_api is
            # already admin-only, so members get 403 before this.
            state = store_admin_state("", 1, 1)
            groups = store_list_device_sessions()
            return self.send_json({
                "member_count": state["member_count"],
                "admin_count": state["admin_count"],
                "stats": state["stats"],
                "total_devices": sum(g["device_count"] for g in groups)})
        if path == "/api/admin/state" and method == "GET":
            # Paginated + server-side search: with millions of members
            # the full list must never be loaded or sent.
            try:
                page = int((query.get("page") or ["1"])[0])
                per_page = int((query.get("per_page") or ["50"])[0])
            except Exception:
                page, per_page = 1, 50
            search = ((query.get("q") or [""])[0] or "").strip().lower()[:120]
            state = store_admin_state(search, page, per_page)
            state["can_change_limit"] = bool(info["main_admin"])
            return self.send_json(state)
        if path == "/api/admin/members/bulk" and method == "POST":
            body = self.read_json()
            raw = body.get("emails")
            if isinstance(raw, list):
                text = "\n".join(str(x) for x in raw)
            else:
                text = str(body.get("text") or raw or "")
            found = re.findall(r"[^\s,;<>\"]+@[^\s,;<>\"]+\.[^\s,;<>\"]+",
                               text.lower())
            seen, emails, invalid = set(), [], 0
            skipped_admin = 0
            for email in found:
                email = email.strip().strip(".")
                if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
                    invalid += 1
                    continue
                if email in seen:
                    continue
                seen.add(email)
                if is_main_admin(email):
                    skipped_admin += 1
                    continue
                emails.append(email)
            if not emails:
                raise ValueError("No valid Gmail addresses were found.")
            if len(emails) > 50000:
                raise ValueError("Please add at most 50,000 Gmails at a time.")
            expires = self._expiry_from(body)
            added, total = store_members_bulk(
                emails, str(body.get("plan") or "Premium")[:40], expires,
                str(body.get("price") or "")[:60],
                str(body.get("note") or "")[:200])
            return self.send_json({
                "ok": True, "added": added,
                "duplicates": len(emails) - added,
                "invalid": invalid, "skipped_admin": skipped_admin,
                "member_count": total})
        if path == "/api/admin/members" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
                raise ValueError("Please enter a valid Gmail address.")
            if is_main_admin(email):
                raise ValueError("This Gmail is already a Main Admin.")
            expires = self._expiry_from(body)
            return self.send_json(store_member_add(
                email, str(body.get("plan") or "Premium")[:40], expires,
                str(body.get("price") or "")[:60],
                str(body.get("note") or "")[:200],
                body.get("device_limit", 1)))
        if path == "/api/admin/members/extend" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            return self.send_json(
                store_member_extend(email, body, self._days_from))
        if path == "/api/admin/members/remove" and method == "POST":
            body = self.read_json()
            if not verify_reopen_password(body.get("password")):
                return self.send_json(
                    {"error": "Wrong password. Please enter the correct password.",
                     "code": "wrong_password"}, 401)
            email = str(body.get("email") or "").strip().lower()
            return self.send_json(store_member_remove(email))
        if path == "/api/admin/members/edit" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            return self.send_json(store_member_edit(email, body))
        if path == "/api/admin/members/delete" and method == "POST":
            body = self.read_json()
            if not verify_reopen_password(body.get("password")):
                return self.send_json(
                    {"error": "Wrong password. Please enter the correct password.",
                     "code": "wrong_password"}, 401)
            email = str(body.get("email") or "").strip().lower()
            return self.send_json(store_member_delete(email))
        if path == "/api/admin/admins" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
                raise ValueError("Please enter a valid Gmail address.")
            if is_main_admin(email):
                raise ValueError("This Gmail is already a Main Admin.")
            expires = self._expiry_from(body)
            return self.send_json(store_admin_add(
                email, info["email"] or "Admin", expires))
        if path == "/api/admin/admins/extend" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if is_main_admin(email):
                return self.send_json(
                    {"error": "A Main Admin is already permanent Lifetime."},
                    403)
            return self.send_json(
                store_admin_extend(email, body, self._days_from))
        if path == "/api/admin/admins/remove" and method == "POST":
            body = self.read_json()
            if not verify_reopen_password(body.get("password")):
                return self.send_json(
                    {"error": "Wrong password. Please enter the correct password.",
                     "code": "wrong_password"}, 401)
            email = str(body.get("email") or "").strip().lower()
            if is_main_admin(email):
                return self.send_json(
                    {"error": "A Main Admin cannot be removed."}, 403)
            return self.send_json(store_admin_remove(email))
        if path == "/api/admin/admins/edit" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if is_main_admin(email):
                return self.send_json(
                    {"error": "A Main Admin cannot be edited."}, 403)
            return self.send_json(store_admin_edit(email, body))
        if path == "/api/admin/admins/delete" and method == "POST":
            body = self.read_json()
            if not verify_reopen_password(body.get("password")):
                return self.send_json(
                    {"error": "Wrong password. Please enter the correct password.",
                     "code": "wrong_password"}, 401)
            email = str(body.get("email") or "").strip().lower()
            if is_main_admin(email):
                return self.send_json(
                    {"error": "A Main Admin cannot be deleted."}, 403)
            return self.send_json(store_admin_delete(email))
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
            return self.send_json(store_set_limit(limit))
        if path == "/api/admin/records" and method == "GET":
            return self.send_json(store_records())
        if path == "/api/admin/records/remove" and method == "POST":
            body = self.read_json()
            if not verify_reopen_password(body.get("password")):
                return self.send_json(
                    {"error": "Wrong password. Please enter the correct password.",
                     "code": "wrong_password"}, 401)
            return self.send_json(store_records_remove(
                str(body.get("id") or ""), str(body.get("key") or "")))
        if path == "/api/admin/records/clear" and method == "POST":
            store_records_clear()
            return self.send_json({"ok": True, "total": 0})
        return self.send_json({"error": "Not found."}, 404)

    def _duration_seconds(self, body):
        """Minutes/Hours/Days/Weeks/Months/Years + custom number.
        Purana days field bhi chalta hai (backward compatible)."""
        units = {"minutes": 60, "hours": 3600, "days": 86400,
                 "weeks": 604800, "months": 2592000,
                 "years": 31536000}
        unit = str(body.get("duration_unit") or "days").lower()
        if unit not in units:
            raise ValueError("Please select a valid duration unit.")
        try:
            value = float(body.get("duration_value",
                                   body.get("days")))
        except Exception:
            raise ValueError(
                "Please enter the duration for this Gmail.")
        seconds = value * units[unit]
        if seconds < 60 or seconds > 100 * 31536000:
            raise ValueError("Please enter a valid duration.")
        return seconds

    def _days_from(self, body):
        return self._duration_seconds(body) / 86400

    def _expiry_from(self, body):
        if body.get("lifetime"):
            return None
        return int(time.time() + self._duration_seconds(body))

    # ---------- Download ----------
    def stream_response(self, filename, content_type, length=None,
                        height=None, extra=None):
        self._response_started = True
        try:
            self.connection.settimeout(None)
            self.connection.setsockopt(socket.IPPROTO_TCP,
                                       socket.TCP_NODELAY, 1)
            self.connection.setsockopt(socket.SOL_SOCKET,
                                       socket.SO_SNDBUF, 1 << 20)
        except Exception:
            pass
        self.send_response(200)
        self.send_header("X-Accel-Buffering", "no")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Type", content_type)
        if height:
            self.send_header("X-CHK-Height", str(int(height)))
        self.send_header("Content-Disposition",
                         "attachment; filename*=UTF-8''" + quote(filename))
        if length:
            self.send_header("Content-Length", str(length))
        else:
            # No Content-Length + HTTP/1.1 keep-alive = client body
            # kabhi khatam nahi hoti (server agli request ka, client
            # EOF ka intezaar) — 0.6MB par atak kar Failed. Close hi
            # is stream ka EOF hai.
            self.send_header("Connection", "close")
            self.close_connection = True
        for key, value in (extra or {}).items():
            self.send_header(key, str(value))
        self.security_headers()
        self.end_headers()

    def pipe_stream(self, source, chunk=1 << 20, stall_seconds=30):
        sent = 0
        read = getattr(source, "read1", None) or source.read
        while True:
            # Stall watchdog: source (ffmpeg/upstream) itni der khamosh
            # rahe to error, gate slot hamesha band nahi rehta.
            try:
                import select
                fd = source.fileno()
                ready, _, _ = select.select([fd], [], [], stall_seconds)
                if not ready:
                    raise ConnectionError("stream stalled")
            except (ValueError, OSError, AttributeError):
                pass
            data = read(chunk)
            if not data:
                break
            self.wfile.write(data)
            _download_gate.touch(getattr(self, "_gate_ticket", None))
            sent += len(data)
        return sent

    def stream_url(self, url, headers, filename, content_type,
                   height=None, known_length=None, resume_from=0,
                   single_stream=False):
        """Stream a media URL at full speed.

        Many platform CDNs throttle a single connection, so for files
        >= 8MB this fetches 4MB ranges on 4 parallel connections and
        writes them in order with bounded memory (pause still holds
        the stream: workers block when the write side is paused;
        cancel/disconnect stops the workers). If the CDN ignores
        Range, it falls back to a plain single stream."""
        range_size = 2 << 20
        first_size = (4 << 20) if single_stream else (256 << 10)
        resume_from = max(0, int(resume_from or 0))
        first_headers = dict(headers or {})
        first_headers["Range"] = "bytes=%d-%d" % (
            resume_from, resume_from + first_size - 1)
        try:
            resp = open_public(url, headers=first_headers, timeout=30)
        except urllib.error.HTTPError as http_err:
            if resume_from and (http_err.code == 416 or (
                    http_err.code >= 500 and known_length
                    and resume_from >= known_length * 0.98)):
                # Client ke paas poori file pehle se hai (estimate
                # total ki wajah se resume hua tha): khaali complete
                # jawab, client apne bytes se file bana le ga.
                self.stream_response(
                    filename, content_type, 0, height=height,
                    extra={"X-CHK-Resume": resume_from,
                           "X-CHK-Total": resume_from,
                           "X-CHK-Total-Exact": "1"})
                return
            raise
        total = None
        # Some proxies (Invidious companion) honor Range but send no
        # total (Content-Range: bytes 0-262143/*). The body then ends
        # at first_size and must NOT be treated as the whole file:
        # keep fetching the next ranges until a short/416 answer.
        partial_range = getattr(resp, "status", 200) == 206
        if partial_range:
            match = re.search(r"/(\d+)\s*$",
                              resp.headers.get("Content-Range") or "")
            if match:
                total = int(match.group(1))
        # v163 (Instagram live stall "16.1 MB of 0.0 MB"): a CDN
        # that IGNORES Range answers 200 with an exact
        # Content-Length. That length was ignored, so the client
        # got no total/Content-Length, and a later resume died
        # with "resume not possible" near the end. Take the total
        # from Content-Length and single-stream (skipping any
        # resume offset in the body) instead of parallel ranges
        # the CDN will not serve.
        range_ignored = not partial_range
        if range_ignored and not total:
            try:
                total = int(resp.headers.get("Content-Length")
                            or 0) or None
            except (TypeError, ValueError):
                total = None
        if resume_from and total and resume_from >= total:
            resp.close()
            raise ValueError("resume not possible")
        # No-total proxy (Invidious): resume IS possible by bounded
        # Range; rejecting it made every client retry fail live.
        if single_stream or range_ignored or not total \
                or total - resume_from < (512 << 10):
            # single_stream (X/Twitter v165): parallel 2MB ranges
            # to video.twimg.com stalled near the end live
            # (17.1MB of 0.0MB, 9+ min, no error) while a single
            # connection serves the same file in seconds with an
            # exact Content-Length. Bounded 4MB resume ranges +
            # the 60s no-progress watchdog below give clean
            # fail/resume instead of a silent hang.
            # Single stream, but with an auto-resume watchdog: if the
            # upstream stalls or drops, re-request the remaining
            # bytes by Range from the exact byte reached, within
            # ~3 seconds, repeatedly (backoff capped at 3s).
            sent = 0
            current = resp
            # First-byte guarantee: read the first chunk BEFORE
            # sending headers. Dead/slow route fails fast here so
            # an alternate route is tried; client never sits 0 MB.
            try:
                current.fp.raw._sock.settimeout(8)
            except Exception:
                pass
            if range_ignored and resume_from:
                # Body starts at byte 0: discard what the client
                # already has, then stream the exact remainder.
                skip = resume_from
                while skip > 0:
                    piece = current.read1(min(1 << 20, skip))
                    if not piece:
                        break
                    skip -= len(piece)
                if skip > 0:
                    current.close()
                    raise ConnectionError("resume not possible")
            first_chunk = current.read1(1 << 20)
            if not first_chunk:
                current.close()
                if resume_from:
                    self.stream_response(
                        filename, content_type, 0, height=height,
                        extra={"X-CHK-Resume": resume_from,
                               "X-CHK-Total": resume_from,
                               "X-CHK-Total-Exact": "1"})
                    return
                raise ConnectionError("first byte timeout")
            # known_length may be an estimate (tbr x duration):
            # show it as total for progress, never as Content-Length
            # (a wrong Content-Length truncates/hangs the client).
            self.stream_response(
                filename, content_type,
                (total - resume_from) if total else None,
                height=height,
                extra={"X-CHK-Resume": resume_from,
                       "X-CHK-Total": total or known_length or "",
                       "X-CHK-Total-Exact": "1" if total else "0"})
            self.wfile.write(first_chunk)
            _download_gate.touch(getattr(self, "_gate_ticket", None))
            sent += len(first_chunk)
            if total and resume_from + sent >= total:
                current.close()
                return
            # Bounded ranges only: an open-ended Range to a no-total
            # proxy may never EOF (keep-alive, no Content-Length),
            # hanging the stream until the client watchdog aborts.
            # A short bounded answer is the exact end of file.
            expected = first_size if partial_range else None
            received = len(first_chunk)
            attempt = 0
            last_progress = time.time()
            while True:
                try:
                    try:
                        current.fp.raw._sock.settimeout(5)
                    except Exception:
                        pass
                    while True:
                        data = current.read1(1 << 20)
                        if not data:
                            break
                        self.wfile.write(data)
                        _download_gate.touch(
                            getattr(self, "_gate_ticket", None))
                        sent += len(data)
                        received += len(data)
                        attempt = 0
                        last_progress = time.time()
                    if total and resume_from + sent >= total:
                        current.close()
                        return
                    if not total and not partial_range:
                        current.close()
                        return
                    if expected and received < expected:
                        current.close()
                        return  # short bounded range = exact EOF
                    raise ConnectionError("upstream ended early")
                except (BrokenPipeError, ConnectionResetError):
                    current.close()
                    raise
                except Exception:
                    current.close()
                    # v163: 60 blind retries could hold a stalled
                    # download for 10+ minutes. No new byte for
                    # 60s = fail cleanly so the client retry /
                    # alternate route runs instead of hanging.
                    if attempt >= 60 \
                            or time.time() - last_progress > 60:
                        raise
                    attempt += 1
                    time.sleep(min(1.0, 0.15 * attempt))
                    ranged = dict(headers or {})
                    start = resume_from + sent
                    _chunk = (4 << 20) if single_stream else first_size
                    ranged["Range"] = "bytes=%d-%d" % (
                        start, start + _chunk - 1)
                    expected = _chunk
                    received = 0
                    try:
                        current = open_public(url, headers=ranged,
                                              timeout=15)
                    except urllib.error.HTTPError as http_err:
                        if http_err.code == 416 and sent:
                            return  # exact end reached
                        raise
                    if getattr(current, "status", 200) != 206:
                        # Range ignored on resume too: body starts
                        # at 0, skip to the exact byte reached.
                        try:
                            clen = int(current.headers.get(
                                "Content-Length") or 0) or None
                        except (TypeError, ValueError):
                            clen = None
                        if clen:
                            total = clen
                        skip = start
                        try:
                            current.fp.raw._sock.settimeout(15)
                        except Exception:
                            pass
                        while skip > 0:
                            piece = current.read1(
                                min(1 << 20, skip))
                            if not piece:
                                break
                            skip -= len(piece)
                        if skip > 0:
                            current.close()
                            if sent:
                                return  # exact end reached
                            raise ValueError("resume not possible")
                        expected = None
                        received = 0
                        continue
                    match = re.search(
                        r"/(\d+)\s*$",
                        current.headers.get("Content-Range") or "")
                    if match:
                        total = int(match.group(1))
        ranges = [(resume_from, min(resume_from + first_size, total) - 1)]
        ranges += [(start, min(start + range_size, total) - 1)
                   for start in range(resume_from + first_size, total,
                                      range_size)]
        results = {}
        cond = threading.Condition()
        stop = threading.Event()
        slots = threading.Semaphore(4)  # max 4x2MB buffered per download

        def fetch(index, start, end):
            try:
                data = None
                last_err = None
                for attempt in range(12):
                    if stop.is_set() and attempt:
                        raise ConnectionError("stopped")
                    try:
                        if index == 0 and attempt == 0:
                            with resp:
                                try:
                                    resp.fp.raw._sock.settimeout(5)
                                except Exception:
                                    pass
                                data = resp.read()
                        else:
                            if attempt == 0 and index:
                                slots.acquire()
                            ranged = dict(headers or {})
                            ranged["Range"] = "bytes=%d-%d" % (start, end)
                            with open_public(url, headers=ranged,
                                             timeout=30) as part:
                                if getattr(part, "status", 200) != 206:
                                    raise ValueError("range ignored")
                                try:
                                    part.fp.raw._sock.settimeout(5)
                                except Exception:
                                    pass
                                data = part.read()
                        if len(data) != end - start + 1:
                            raise ConnectionError("short range")
                        break
                    except Exception as err:
                        # Stall/drop: auto-resume the same range
                        # within ~3 seconds, backoff capped at 3s.
                        last_err = err
                        data = None
                        time.sleep(min(1.0, 0.15 * (attempt + 1)))
                if data is None:
                    raise last_err or ConnectionError("range failed")
                with cond:
                    results[index] = data
                    cond.notify_all()
            except Exception as err:
                with cond:
                    results[index] = err
                    cond.notify_all()
                stop.set()

        # Fixed 6 fetchers per download (never a thread per range:
        # a big file would spawn hundreds of threads and OOM the
        # free instance -> 502 for everyone).
        next_index = [0]
        index_lock = threading.Lock()
        def worker():
            while True:
                with index_lock:
                    index = next_index[0]
                    next_index[0] += 1
                if index >= len(ranges) or stop.is_set():
                    return
                fetch(index, *ranges[index])
        for _ in range(min(4, len(ranges))):
            threading.Thread(target=worker, daemon=True).start()
        # First-byte guarantee: headers go out only after the first
        # range actually arrived; a dead route fails here (before
        # any byte) so the caller can try the alternate route
        # instead of the client sitting at 0 MB.
        with cond:
            deadline = time.time() + 25
            while 0 not in results:
                if time.time() > deadline:
                    stop.set()
                    raise ConnectionError("first byte timeout")
                cond.wait(1)
            if isinstance(results[0], Exception):
                err = results.pop(0)
                stop.set()
                raise err
        self.stream_response(filename, content_type, total - resume_from,
                             height=height,
                             extra={"X-CHK-Resume": resume_from,
                                    "X-CHK-Total": total,
                                    "X-CHK-Total-Exact": "1"})
        try:
            range_deadline = time.time() + 300
            last_write = time.time()
            for index in range(len(ranges)):
                with cond:
                    while index not in results:
                        if time.time() > range_deadline \
                                or time.time() - last_write > 90:
                            raise ConnectionError("range download stalled")
                        cond.wait(5)
                    data = results.pop(index)
                if isinstance(data, Exception):
                    raise data
                self.wfile.write(data)
                last_write = time.time()
                _download_gate.touch(getattr(self, "_gate_ticket", None))
                if index:
                    slots.release()
        except Exception:
            stop.set()
            raise


    def _probe_range(self, fmt):
        """First 256KB + total size of a media format, or None.
        Used to feed ffmpeg through parallel range connections
        instead of one throttled connection."""
        headers = dict(fmt.get("http_headers") or {})
        if "tiktok" in (fmt.get("url") or ""):
            headers = tiktok_headers(headers)
        headers["Range"] = "bytes=0-%d" % ((256 << 10) - 1)
        try:
            resp = open_public(fmt["url"], headers=headers, timeout=20)
        except Exception:
            return None
        try:
            if getattr(resp, "status", 200) != 206:
                return None
            match = re.search(r"/(\d+)\s*$",
                              resp.headers.get("Content-Range") or "")
            # No-total proxy (Invidious companion): total None,
            # pump bounded ranges se EOF tak jata hai. Pehle ye
            # None return karta tha aur ffmpeg seedha proxy URL
            # par latak jata tha (brand/clips/captions path).
            total = int(match.group(1)) if match else None
            first = resp.read()
            if not first:
                return None
            # Small file (e.g. 81KB audio): first chunk IS the whole
            # file. Returning None here forced ffmpeg onto the direct
            # URL, which some companion proxies 403 — the pump writes
            # `first` and is done, so keep it as a valid source.
            if total and total < len(first):
                first = first[:total]
            base_headers = dict(fmt.get("http_headers") or {})
            if "tiktok" in (fmt.get("url") or ""):
                base_headers = tiktok_headers(base_headers)
            return {"url": fmt["url"], "headers": base_headers,
                    "total": total, "first": first}
        except Exception:
            return None
        finally:
            try:
                resp.close()
            except Exception:
                pass

    def _range_pump(self, source, out, connections, stop, state=None):
        """Write source bytes to out (ffmpeg pipe) in order, fetched
        on parallel range connections — the same fast path Bulk
        progressive downloads already use. One plain connection to
        googlevideo/TikTok CDN is throttled hard (measured YouTube
        4K mux: first byte 28.7s, 0.16 MB/s); parallel ranges are
        not. Bounded memory: at most `connections` 2MB ranges held."""
        total = source["total"]
        first = source["first"]
        if state is None:
            state = {}
        state.update(written=0, total=total, complete=False)
        if not total:
            # Unknown total: bounded 256KB ranges, short/416 = EOF.
            try:
                out.write(first); out.flush()
                state["written"] += len(first)
                start = len(first)
                while not stop.is_set():
                    ranged = dict(source["headers"])
                    ranged["Range"] = "bytes=%d-%d" % (
                        start, start + (256 << 10) - 1)
                    try:
                        with open_public(source["url"], headers=ranged,
                                         timeout=30) as part:
                            if getattr(part, "status", 200) != 206:
                                return
                            data = part.read()
                    except urllib.error.HTTPError as http_err:
                        if http_err.code == 416:
                            state["complete"] = True
                            return
                        raise
                    if not data:
                        state["complete"] = True
                        return
                    out.write(data); out.flush()
                    state["written"] += len(data)
                    start += len(data)
                    if len(data) < (256 << 10):
                        state["complete"] = True
                        return
            except (BrokenPipeError, ConnectionResetError, OSError,
                    ValueError):
                pass
            finally:
                stop.set()
                try:
                    out.close()
                except Exception:
                    pass
            return
        range_size = 2 << 20
        ranges = [(len(first), min(len(first) + range_size, total) - 1)]
        ranges += [(st, min(st + range_size, total) - 1)
                   for st in range(len(first) + range_size, total,
                                   range_size)]
        ranges = [r for r in ranges if r[0] <= r[1]]
        results = {}
        cond = threading.Condition()
        slots = threading.Semaphore(connections)

        def fetch(index, start, end):
            data = None
            last_err = None
            for attempt in range(10):
                if stop.is_set():
                    break
                try:
                    if attempt == 0:
                        while not slots.acquire(timeout=2):
                            if stop.is_set():
                                raise ConnectionError("stopped")
                    ranged = dict(source["headers"])
                    ranged["Range"] = "bytes=%d-%d" % (start, end)
                    with open_public(source["url"], headers=ranged,
                                     timeout=30) as part:
                        if getattr(part, "status", 200) != 206:
                            raise ValueError("range ignored")
                        try:
                            part.fp.raw._sock.settimeout(8)
                        except Exception:
                            pass
                        data = part.read()
                    if len(data) != end - start + 1:
                        raise ConnectionError("short range")
                    break
                except Exception as err:
                    last_err = err
                    data = None
                    time.sleep(min(1.0, 0.15 * (attempt + 1)))
            with cond:
                results[index] = data if data is not None else (
                    last_err or ConnectionError("range failed"))
                cond.notify_all()

        next_index = [0]
        index_lock = threading.Lock()

        def worker():
            while not stop.is_set():
                with index_lock:
                    index = next_index[0]
                    next_index[0] += 1
                if index >= len(ranges):
                    return
                fetch(index, *ranges[index])

        for _ in range(min(connections, len(ranges))):
            threading.Thread(target=worker, daemon=True).start()
        try:
            out.write(first)
            out.flush()
            state["written"] += len(first)
            for index in range(len(ranges)):
                with cond:
                    while index not in results:
                        if stop.is_set():
                            return
                        cond.wait(2)
                    data = results.pop(index)
                if isinstance(data, Exception):
                    return
                out.write(data)
                out.flush()
                state["written"] += len(data)
                slots.release()
            state["complete"] = (
                state["written"] >= (total or 0))
        except (BrokenPipeError, ConnectionResetError, OSError,
                ValueError):
            pass
        finally:
            stop.set()
            try:
                out.close()
            except Exception:
                pass

    def _client_gone(self):
        try:
            import select
            ready, _, _ = select.select([self.connection], [], [], 0)
            if not ready:
                return False
            return self.connection.recv(1, socket.MSG_PEEK) == b""
        except Exception:
            return False

    def download(self, body):
        _plat = str((body or {}).get("platform") or "").strip() \
            or platform_of_url(str((body or {}).get("url") or ""))
        if _plat and _plat in platform_disconnected():
            return self.send_json(
                {"error": _plat + " is currently unavailable. "
                 "Please try another link or try again later.",
                 "code": "platform_off"}, 403)
        # Accepted immediately; streams when this instance has a free
        # slot, in fair arrival order. Only a wait beyond the (long,
        # env-tunable) limit or a disconnected client gives up.
        ticket = _download_gate.acquire(client_gone=self._client_gone)
        if not ticket:
            return self.send_json(
                {"error": "The server is busy. Please try again in a moment."},
                503, {"Retry-After": "15"})
        self._gate_ticket = ticket
        _hb_stop = threading.Event()
        def _heartbeat():
            while not _hb_stop.wait(20):
                if self._client_gone():
                    break  # dead client: slot reclaims, queue moves
                _download_gate.touch(ticket)
        threading.Thread(target=_heartbeat, daemon=True).start()
        try:
            try:
                self._download(body)
                return
            except Exception as err:
                if getattr(self, "_response_started", False):
                    return  # bytes already flowing; nothing to fall back to
                url = str(body.get("url") or "").strip()
                kind = str(body.get("kind") or "video")
                if (is_tiktok_url(url)
                        and not getattr(self, "_tiktok_tried", False)
                        and kind in ("video", "original", "audio",
                                     "photo", "thumbnail", "profile")):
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
                        title = info.get("title") or "MS DOWNLOADER Download"
                        if kind == "audio":
                            self.stream_audio(choose_audio(info), title, body)
                        elif kind in ("photo", "thumbnail", "profile"):
                            raise ValueError("No photo was found for this link.")
                        else:
                            video_fmt, audio_fmt = choose_streams(
                                info, str(body.get("quality") or "best"),
                                prefer_decode=bool(
                                    (body.get("clip") or {}).get("duration")))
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
            _hb_stop.set()
            _download_gate.release(ticket)
            self._gate_ticket = None

    def _tiktok_fallback(self, body, url, kind):
        data = tikwm_resolve(url)
        # Fast path: never wait on a yt-dlp extraction just for the
        # title/height — the resolver already returns both. Use a
        # cached extraction only if one is already there.
        with _extract_lock:
            hit = _extract_cache.get(url)
        info = hit[1] if hit else {}
        title = info.get("title") or data.get("title") or "MS DOWNLOADER Download"
        quality = str(body.get("quality") or "best")
        # hdplay is the true HD (1080-wide) no-watermark file; play is
        # the standard no-watermark file. Watermarked wmplay is only a
        # last resort if both no-watermark URLs fail.
        hd = data.get("hdplay")
        play = data.get("play")
        _clean_clip = bool((body.get("clip") or {}).get("no_watermark"))
        if _clean_clip and quality not in ("1440", "2160", "4320",
                                           "8640", "17280"):
            # Clips speed: parts were capped at 1280 height anyway;
            # cutting the standard 1024 file fetches fewer bytes
            # and encodes ~1.6x fewer pixels than HD scaled down.
            ordered = [(play, data.get("size"), 1024),
                       (hd, data.get("hd_size"), 1920),
                       (data.get("wmplay"), data.get("wm_size"), None)]
        elif quality in ("best", "1080", "2160", "4320", "8640", "17280"):
            ordered = [(hd, data.get("hd_size"), 1920),
                       (play, data.get("size"), 1024),
                       (data.get("wmplay"), data.get("wm_size"), None)]
        else:
            ordered = [(play, data.get("size"), 1024),
                       (hd, data.get("hd_size"), 1920),
                       (data.get("wmplay"), data.get("wm_size"), None)]
        ordered = [(u, sz, h) for u, sz, h in ordered
                   if u and _allowed_tiktok_media(u)]
        # Alternate route: client retry rotates candidate order so a
        # dead first route is not retried forever at 0 MB.
        route = int(body.get("route_attempt") or 0)
        if ordered and route:
            shift = route % len(ordered)
            ordered = ordered[shift:] + ordered[:shift]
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
        if data.get("duration"):
            info.setdefault("duration", data["duration"])
        for _k in ("width","height"):
            if data.get(_k): info.setdefault(_k, data[_k])
        # TikTok fast path (owner 2026-12-28, Direct Link stuck
        # near 0%): enhance alone must NOT force a slow re-encode
        # of an already-good TikTok file. Process only for a real
        # upscale above source, clip, logo, captions or filters;
        # otherwise stream the original file at full speed.
        _q = str(body.get("quality") or "best")
        _upscale = _q in ("1440", "2160", "4320", "8640", "17280")
        needs_processing = bool(
            _upscale
            or clip.get("duration") or body.get("logo_data")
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
                if clip.get("duration"):
                    # A clip must never silently become the full
                    # video; try the next candidate file as a clip.
                    for alt_url, alt_size, alt_h in ordered[1:]:
                        try:
                            alt_fmt = {
                                "url": alt_url, "ext": "mp4",
                                "height": _height_for_size(
                                    info, alt_size, alt_h),
                                "http_headers": tiktok_headers(
                                    page_url=url)}
                            return self.stream_video(
                                alt_fmt, None, title, body, info)
                        except Exception:
                            if getattr(self, "_response_started",
                                       False):
                                raise
                            continue
                    raise
                # Processed size/faults fix must not silently become
                # the plain original (11.1MB TikTok, owner check):
                # retry processing once on the next candidate at a
                # capped canvas before any plain fallback.
                for alt_url, alt_size, alt_h in ordered[1:]:
                    try:
                        alt_fmt = {
                            "url": alt_url, "ext": "mp4",
                            "height": _height_for_size(
                                info, alt_size, alt_h),
                            "http_headers": tiktok_headers(
                                page_url=url)}
                        alt_body = dict(body)
                        if str(alt_body.get("quality") or "best") in (
                                "best", "17280", "8640", "4320",
                                "2160", "1440", "1080"):
                            alt_body["quality"] = "720"
                        return self.stream_video(
                            alt_fmt, None, title, alt_body, info)
                    except Exception:
                        if getattr(self, "_response_started", False):
                            raise
                        continue
                raise ValueError("Processing could not finish. Please try again.")
        # Owner 2026-12-29: NEVER redirect the browser to the
        # TikTok CDN. The client downloads with fetch() + an
        # Authorization header; following a cross-origin redirect
        # to a CDN response without usable CORS headers makes
        # fetch reject with "Failed to fetch" at 0% (all four
        # @audlifts links). Always proxy-stream through this
        # server (parallel ranges below), trying each candidate.
        last_err = None
        for media_url, size, fallback_height in ordered:
            try:
                self.stream_url(
                    media_url, tiktok_headers(page_url=url),
                    safe_filename(title, "mp4"), "video/mp4",
                    height=_height_for_size(info, size, fallback_height),
                    known_length=size or None,
                    resume_from=body.get("resume_from") or 0)
            except Exception as err:
                if getattr(self, "_response_started", False):
                    raise
                last_err = err
                continue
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
        # Alternate route on 0-byte retries: step quality down so a
        # dead format route is replaced, not repeated forever.
        route = int(body.get("route_attempt") or 0)
        # Processed fallback ladder (v115): a stalled/failed
        # processed attempt retries PROCESSED at a lower canvas
        # (never plain original, never same-size forever).
        # ORIGINAL / enhance-off untouched.
        if self._enhance_enabled(body) and kind == "video":
            if route >= 3 and quality in (
                    "best", "17280", "8640", "4320", "2160",
                    "1440", "1080", "720"):
                quality = "480"
            elif route >= 1 and quality in (
                    "best", "17280", "8640", "4320", "2160",
                    "1440", "1080"):
                quality = "720"
            if quality != str(body.get("quality") or "best"):
                body = dict(body, quality=quality)
        elif route >= 4 and quality in ("best", "17280", "8640", "4320",
                                      "2160", "1080", "720"):
            quality = "480"
        elif route >= 2 and quality in ("best", "17280", "8640",
                                        "4320", "2160", "1080"):
            quality = "720"
        # Direct media file link: stream it straight through.
        direct_ext = re.search(r"\.(mp4|webm|mov|mkv|mp3|m4a|jpg|jpeg|png|webp|gif)(\?|$)",
                               url, re.I)
        clip_req = bool((body.get("clip") or {}).get("duration"))
        if direct_ext and not clip_req and kind == "video" \
                and self._enhance_enabled(body) \
                and direct_ext.group(1).lower() in (
                    "mp4", "webm", "mov", "mkv"):
            fmt = {"url": url, "ext": direct_ext.group(1).lower(),
                   "height": 0}
            return self.stream_video(fmt, None, "MS DOWNLOADER Download", body, {})
        if direct_ext and not clip_req and (
                kind in ("video", "photo", "original")
                or (kind == "audio" and direct_ext.group(1).lower()
                    in ("mp3", "m4a"))):
            ext = direct_ext.group(1).lower()
            ctype = {"mp4": "video/mp4", "webm": "video/webm",
                     "mov": "video/quicktime", "mkv": "video/x-matroska",
                     "mp3": "audio/mpeg", "m4a": "audio/mp4",
                     "jpg": "image/jpeg", "jpeg": "image/jpeg",
                     "png": "image/png", "webp": "image/webp",
                     "gif": "image/gif"}.get(ext, "application/octet-stream")
            self.stream_url(url, None, safe_filename("MS DOWNLOADER Download", ext),
                            ctype,
                            resume_from=body.get("resume_from") or 0)
            return
        if is_tiktok_url(url) and kind in (
                "video", "original", "audio", "photo", "thumbnail",
                "profile"):
            self._tiktok_tried = True
            try:
                return self._tiktok_fallback(body, url, kind)
            except Exception:
                if getattr(self, "_response_started", False):
                    raise
                # Resolver unavailable: fall through to yt-dlp below.
        if direct_ext and clip_req and kind in ("video", "original"):
            fmt = {"url": url, "ext": direct_ext.group(1).lower(),
                   "height": 0}
            return self.stream_video(fmt, None, "MS DOWNLOADER Download", body, {})
        info = extract_info(url)
        title = info.get("title") or "MS DOWNLOADER Download"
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
            return self.stream_audio(fmt, title, body, info)
        # Video / original
        # OOM guard (owner hzFjZwmeHm4, 2026-12-27): enhance +
        # best picked AV1 2560p; AV1 decode + 1440x2560 x264
        # encode OOM-restarted 512MB Render (Connecting 0%,
        # "Server is restarting"). Processed best caps 1920p
        # AVC; explicit 2160+ picker unchanged; ORIGINAL as-is.
        if quality == "best" and self._enhance_enabled(body):
            quality = "1920"
        # TikTok plain fast path (owner 2026-12-29, queue stuck
        # 0%): enhance alone must not force a re-encode. When the
        # resolver is unavailable and yt-dlp serves the file, a
        # plain TikTok download (no upscale/clip/logo/captions/
        # filters) streams the original bytes in parallel ranges
        # instead of serializing 3 videos through the single
        # ffmpeg slot. Same rule as the resolver path above.
        _tt_plain = bool(
            is_tiktok_url(url)
            and quality not in ("1440", "2160", "4320", "8640",
                                "17280")
            and not clip_req and not body.get("logo_data")
            and not (body.get("captions") or {}).get("burn")
            and str(body.get("output_format") or "mp4").lower()
            not in ("webm", "mkv")
            and not self.build_video_filter(body, info))
        if _tt_plain:
            body = dict(body, enhance=False)
        video_fmt, audio_fmt = choose_streams(
            info, quality,
            prefer_decode=bool(not _tt_plain and (
                clip_req or self._enhance_enabled(body)
                or body.get("logo_data")
                or (body.get("brand") or {}).get("enabled")
                or (body.get("captions") or {}).get("burn"))))
        try:
            self.stream_video(video_fmt, audio_fmt, title, body, info)
        except Exception:
            if getattr(self, "_response_started", False) \
                    or not self._enhance_enabled(body) or clip_req:
                raise
            if is_youtube_url(url) \
                    and float(info.get("duration") or 0) > 600:
                # Long YouTube: fast copy retry at 720, never the
                # slow processed ladder (Connecting 0% again).
                v2, a2 = choose_streams(info, "720",
                                        prefer_decode=True)
                fb = dict(body, quality="720", enhance=False)
                return self.stream_video(v2, a2, title, fb, info)
            # Processed retry ladder, never plain (owner 5.4MB):
            for q in ("720", "480"):
                try:
                    v2, a2 = choose_streams(info, q, prefer_decode=True)
                    fb = dict(body); fb["quality"] = q
                    return self.stream_video(v2, a2, title, fb, info)
                except Exception:
                    if getattr(self, "_response_started", False):
                        raise
            raise ValueError("Processing could not finish. Please try again.")

    def _ffmpeg_input_args(self, fmt, clip=False):
        args = ["-reconnect", "1",
                "-reconnect_streamed", "1", "-reconnect_delay_max", "5"]
        if clip:
            # A stalled clip source must fail, never hang the single
            # ffmpeg slot (and every queued part behind it) forever.
            args += ["-rw_timeout", "30000000"]
        headers = fmt.get("http_headers") or {}
        if "tiktok" in (fmt.get("url") or ""):
            headers = tiktok_headers(headers)
        if not any(k.lower() == "user-agent" for k in headers):
            # Some companion proxies 403 ffmpeg's default Lavf
            # User-Agent while serving the same URL to a browser UA
            # (yt.chocolatemoo53.com, verified 2026-12-27).
            args += ["-user_agent",
                     "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                     "AppleWebKit/537.36 (KHTML, like Gecko) "
                     "Chrome/131.0.0.0 Safari/537.36"]
        if headers:
            args += ["-headers", "".join(f"{k}: {v}\r\n" for k, v in headers.items())]
        args += ["-i", validate_public_url(fmt["url"], max_length=16384)]
        return args

    @staticmethod
    def _enhance_enabled(body):
        # Owner faults fix (2026-12-27): black head/tail, non-9:16
        # portrait, clipped loud audio, night noise/blur, gallery
        # 0-second / WhatsApp audio-stop / lip-sync. Default ON for
        # every video download; ORIGINAL (kind=original, Original
        # Mode, Custom Skip) is exactly-as-is and skips it.
        # Retry route >=3: enhance clearly too slow/blocked on this
        # server — fall back to the ORIGINAL stream (bytes flow at
        # once) instead of repeating a 0% processed failure.
        return (body.get("enhance") is not False
                and str(body.get("kind") or "video") != "original")

    def _probe_media(self, fmt, info):
        """(width, height, duration, fps) from extractor data, else
        one quick ffmpeg header probe. Fail-open (None values)."""
        width = fmt.get("width") or (info or {}).get("width")
        height = fmt.get("height") or (info or {}).get("height")
        duration = (info or {}).get("duration") or fmt.get("duration")
        fps = fmt.get("fps") or (info or {}).get("fps")
        if width and height and duration:
            return int(width), int(height), float(duration), fps
        ffmpeg = ffmpeg_path()
        if not ffmpeg or not fmt.get("url"):
            return (int(width) if width else None,
                    int(height) if height else None,
                    float(duration) if duration else None, fps)
        try:
            cmd = [ffmpeg, "-v", "info"] + self._ffmpeg_input_args(fmt) \
                + ["-frames:v", "1", "-f", "null", "-"]
            proc = subprocess.run(cmd, capture_output=True, timeout=12)
            text = proc.stderr.decode("utf-8", "replace")
        except Exception:
            text = ""
        if not duration:
            m = re.search(r"Duration:\s*(\d+):(\d+):([\d.]+)", text)
            if m:
                duration = (int(m.group(1)) * 3600 + int(m.group(2)) * 60
                            + float(m.group(3)))
        m = re.search(r"Video:.*?(\d{2,5})x(\d{2,5})", text)
        if m:
            width, height = int(m.group(1)), int(m.group(2))
        m = re.search(r"([\d.]+)\s*fps", text)
        if m:
            fps = float(m.group(1))
        return (int(width) if width else None,
                int(height) if height else None,
                float(duration) if duration else None, fps)

    def _black_trim(self, fmt, start, duration):
        """Probe only head/tail 4s for black frames (parallel,
        downscaled). Returns (trim_head, trim_tail) seconds.
        Fail-open: any probe error means no trim, never a failed
        download. Middle black (scene cut) is never touched."""
        ffmpeg = ffmpeg_path()
        if not ffmpeg or not fmt.get("url") or not duration \
                or duration < 2:
            return 0.0, 0.0
        span = min(2.0, duration)
        jobs = {"head": (start, span),
                "tail": (start + max(0.0, duration - span), span)}
        found = {}
        def probe(key, offset, length):
            try:
                cmd = [ffmpeg, "-v", "info", "-ss", str(offset)] \
                    + self._ffmpeg_input_args(fmt) \
                    + ["-t", str(length), "-vf",
                       "fps=4,scale=96:-2,blackdetect=d=0.12:pix_th=0.10",
                       "-an", "-f", "null", "-"]
                proc = subprocess.run(cmd, capture_output=True,
                                      timeout=6)
                text = proc.stderr.decode("utf-8", "replace")
                found[key] = [(float(a), float(b)) for a, b in
                              re.findall(r"black_start:([\d.]+)\s+"
                                         r"black_end:([\d.]+)", text)]
            except Exception:
                found[key] = []
        threads = [threading.Thread(target=probe, args=(k, o, l),
                                     daemon=True)
                   for k, (o, l) in jobs.items()]
        for th in threads:
            th.start()
        for th in threads:
            th.join(7)
        head = tail = 0.0
        for b_start, b_end in found.get("head") or []:
            if b_start <= 0.05 and 0.12 <= b_end < duration - 0.5:
                head = min(b_end, 3.0)
        tail_offset = jobs["tail"][0] - start
        for b_start, b_end in found.get("tail") or []:
            # Black running to (near) the very end of the segment.
            if b_end >= span - 0.45 and b_start > 0.05:
                tail = max(0.0, duration - (tail_offset + b_start))
                tail = min(tail, 3.0)
        if head + tail >= duration - 0.5:
            return 0.0, 0.0
        return head, tail

    def stream_audio(self, fmt, title, body, info=None):
        ffmpeg = ffmpeg_path()
        clip = body.get("clip") or {}
        # Dead duplicate audio set guard (same as stream_video):
        # probe chosen + alternates in parallel, use first alive.
        pool = sorted(
            (f for f in ((info or {}).get("formats") or [])
             if f.get("url")
             and f.get("acodec") not in (None, "none")
             and f.get("vcodec") in (None, "none")),
            key=lambda f: (
                0 if str(f.get("acodec") or "").startswith("mp4a")
                else 1, -(f.get("abr") or f.get("tbr") or 0)))
        ordered = [fmt] + [f for f in pool
                           if f["url"] != fmt.get("url")][:5]
        if len(ordered) > 1:
            results = {}
            def _probe(idx, candidate):
                results[idx] = self._probe_range(candidate)
            threads = [threading.Thread(target=_probe, args=(i, f),
                                        daemon=True)
                       for i, f in enumerate(ordered)]
            for th in threads:
                th.start()
            for th in threads:
                th.join(12)
            for i, candidate in enumerate(ordered):
                if results.get(i):
                    fmt = candidate
                    break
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
        # Fault 3: clipped/too-loud audio -> EBU R128 loudnorm
        # I=-16 LUFS, TP=-1.5 (owner target). dynaudnorm+volume
        # measured -11.2 LUFS on the exact TikTok video (still far
        # too loud); loudnorm I=-16 measured -15.63 LUFS. Limiter
        # MUST be level=false: alimiter auto make-up gain undid
        # loudnorm (-14.1 LUFS measured with level on).
        cmd += ["-vn", "-af",
                "dynaudnorm=f=150:g=15:p=0.9:m=5,volume=-6dB,"
                "aresample=48000:async=1:first_pts=0,"
                "alimiter=limit=0.84:level=false,"
                "asetpts=PTS-STARTPTS",
                "-map_metadata", "-1", "-map_chapters", "-1",
                "-c:a", "libmp3lame", "-b:a", "192k",
                "-compression_level", "7", "-threads", "0",
                "-f", "mp3", "pipe:1"]
        self.run_ffmpeg(cmd, safe_filename(title, "mp3"), "audio/mpeg")

    def build_video_filter(self, body, info):
        """Return (filter_chain, needs_reencode)."""
        clean_clip = bool((body.get("clip") or {}).get("no_watermark"))
        fx = {} if clean_clip else (body.get("fx") or {})
        brand = {} if clean_clip else (body.get("brand") or {})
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
        clean_clip = bool(clip.get("no_watermark"))
        logo_data = "" if clean_clip else str(body.get("logo_data") or "")
        captions_burn = False if clean_clip else bool(
            (body.get("captions") or {}).get("burn"))
        # Clean Clips = plain cut only (owner: no watermark/logo/
        # captions). The enhance chain (denoise/canvas/loudnorm at
        # up to 1920p, single ffmpeg slot) made 3 parts sit at 0%
        # for 10+ minutes on Render free; a plain accurate cut is
        # the Clips job and finishes fast. Normal downloads keep
        # enhance exactly as before.
        enhance = self._enhance_enabled(body) and not clean_clip \
            and output_format not in ("webm", "mkv")
        quality_req = str(body.get("quality") or "best")
        # FAST PATH (owner 2026-12-28, exact link etdv4aeQJtw):
        # a 45.75-minute YouTube video through the enhance
        # re-encode (single-thread x264 on Render free) sits at
        # Connecting 0% / crawls far below realtime. Long
        # YouTube downloads with no clip/logo/captions/filters
        # stream-copy mux instead: same chosen quality, bytes
        # flow at network speed, playable MP4. Explicit upscale
        # picks (2160+) keep the enhance path they asked for.
        _dur = float(info.get("duration") or 0)
        _is_yt = bool(str(info.get("_chk_source") or "").startswith(
            ("invidious", "piped"))
            or "youtube" in str(info.get("extractor_key") or "").lower()
            or is_youtube_url(str(info.get("webpage_url") or "")))
        _is_ig = "instagram" in str(
            info.get("extractor_key") or "").lower()
        if _is_ig and not clip.get("duration") and not logo_data \
                and not captions_burn and not filters \
                and output_format not in ("webm", "mkv") \
                and quality_req not in ("2160", "4320",
                                        "8640", "17280"):
            # Progressive IG file is already h264+aac: stream it
            # directly instead of enhance re-encoding on Render.
            # v163: even when a dash split was chosen (audio_fmt
            # set), swap in the progressive file — the VP9+audio
            # ffmpeg mux/re-encode tail-streamed with no total
            # ("16.1 MB of 0.0 MB") and stalled near the end live.
            if audio_fmt:
                _prog = [f for f in (info.get("formats") or [])
                         if f.get("url")
                         and f.get("vcodec") not in (None, "none")
                         and f.get("acodec") not in (None, "none")
                         and not str(f.get("format_id") or "")
                         .startswith("dash-")]
                if _prog:
                    video_fmt = max(
                        _prog, key=lambda f: (f.get("tbr") or 0))
                    audio_fmt = None
            if not audio_fmt:
                enhance = False
        _extractor = str(info.get("extractor_key") or "").lower()
        _is_x = _extractor in ("twitter", "x")
        if _is_x and not clip.get("duration") and not logo_data \
                and not captions_burn and not filters \
                and output_format not in ("webm", "mkv") \
                and quality_req not in ("2160", "4320",
                                        "8640", "17280"):
            # Same completion rule as Instagram v163: progressive
            # X file streams directly, enhance re-encode off, and
            # a split pick swaps to the progressive variant.
            if audio_fmt:
                _prog = [f for f in (info.get("formats") or [])
                         if f.get("url")
                         and f.get("vcodec") not in (None, "none")
                         and f.get("acodec") not in (None, "none")
                         and (f.get("height") or 0) <= 1080]
                if _prog:
                    video_fmt = max(_prog, key=lambda f: (
                        (f.get("height") or 0), f.get("tbr") or 0))
                    audio_fmt = None
            if not audio_fmt:
                enhance = False
        if _extractor in ("twitter", "facebook", "snapchatspotlight",
                          "tiktok") \
                and not clip.get("duration") and not logo_data \
                and not captions_burn and not filters \
                and output_format not in ("webm", "mkv") \
                and quality_req not in ("2160", "4320",
                                        "8640", "17280") \
                and not audio_fmt \
                and video_fmt.get("vcodec") not in (None, "none") \
                and video_fmt.get("acodec") not in (None, "none"):
            # Progressive h264+aac file already: stream directly.
            # Enhance re-encode on Render free made these downloads
            # crawl/stall (same failure as Instagram v162/v163).
            enhance = False
        if enhance and _is_yt and _dur > 600 \
                and not clip.get("duration") and not logo_data \
                and not captions_burn and not filters \
                and quality_req not in ("2160", "4320", "8640",
                                        "17280"):
            enhance = False
        target_height = int(quality_req) if quality_req.isdigit() else 0
        needs_ffmpeg = bool(enhance or audio_fmt or filters
                            or clip.get("duration")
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
            for fmt in candidates[:2 if "tiktok" in (video_fmt.get("url") or "") else 6]:
                headers = fmt.get("http_headers")
                if "tiktok" in (fmt.get("url") or ""):
                    headers = tiktok_headers(
                        headers, page_url=info.get("webpage_url"))
                ext = fmt.get("ext") or "mp4"
                try:
                    est = fmt.get("filesize") or fmt.get("filesize_approx")
                    if not est and fmt.get("tbr") and info.get("duration"):
                        est = int(fmt["tbr"] * 1000 / 8
                                  * float(info["duration"]))
                    self.stream_url(fmt["url"], headers,
                                    safe_filename(title, ext), "video/mp4",
                                    height=fmt.get("height"),
                                    known_length=est or None,
                                    resume_from=body.get("resume_from") or 0,
                                    single_stream=_is_x)
                except Exception as err:  # try next format
                    if getattr(self, "_response_started", False):
                        raise
                    last_err = err
                    continue
                return
            if last_err:
                raise last_err
            raise ValueError("No downloadable format was found for this link.")
        temp_files = []
        try:
            cmd = [ffmpeg, "-v", "error"]
            # FAST FEED (sab downloading: Direct/Doc/Bulk/Clips):
            # ffmpeg ko video/audio parallel range connections se
            # pipe mein do — ek plain connection CDN par throttle
            # hoti hai. Clip seek (start/duration) par purana URL
            # input rehta hai taake ffmpeg range-seek kar sakay.
            feeders = []
            fast_feed = not clip.get("duration") and not clip.get("start")
            video_src = audio_src = None
            # Prove the chosen formats actually serve bytes; swap in
            # an alternate when one is dead. Invidious can return
            # duplicate audio sets where one 403s and the other
            # works (darkness, owner video P42h3sRU7qg) — feeding
            # ffmpeg the dead URL failed every quality/clip/brand
            # combo while progressive 360p worked.
            all_fmts = [f for f in (info.get("formats") or [])
                        if f.get("url")]
            def _alive(chosen, pool):
                if chosen is None:
                    return None, None
                ordered = [chosen] + [f for f in pool
                                      if f["url"] != chosen.get("url")][:5]
                results = {}
                def _probe(idx, fmt):
                    results[idx] = self._probe_range(fmt)
                threads = [threading.Thread(target=_probe,
                                            args=(i, f), daemon=True)
                           for i, f in enumerate(ordered)]
                for th in threads:
                    th.start()
                for th in threads:
                    th.join(10)
                for i, fmt in enumerate(ordered):
                    if results.get(i):
                        return fmt, results[i]
                return chosen, None
            video_pool = sorted(
                (f for f in all_fmts
                 if f.get("vcodec") not in (None, "none")
                 and f.get("acodec") in (None, "none")
                 and (f.get("height") or 0)
                 <= (video_fmt.get("height") or 99999)),
                key=lambda f: (-(f.get("height") or 0),
                               f.get("tbr") or 1e9))
            audio_pool = sorted(
                (f for f in all_fmts
                 if f.get("acodec") not in (None, "none")
                 and f.get("vcodec") in (None, "none")),
                key=lambda f: (
                    0 if str(f.get("acodec") or "").startswith("mp4a")
                    else 1, -(f.get("abr") or f.get("tbr") or 0)))
            alive = {}
            def _check(key, chosen, pool):
                alive[key] = _alive(chosen, pool)
            check_threads = []
            if not clean_clip:
                check_threads = [threading.Thread(
                    target=_check, args=("v", video_fmt, video_pool),
                    daemon=True)]
                if audio_fmt:
                    check_threads.append(threading.Thread(
                        target=_check,
                        args=("a", audio_fmt, audio_pool),
                        daemon=True))
                for th in check_threads:
                    th.start()
                for th in check_threads:
                    th.join(10)
            if clean_clip:
                # Speed: probing up to 6 candidate formats (join up
                # to 10s) before every part only delayed Clips.
                # The chosen format goes straight to ffmpeg; a dead
                # source fails fast (rw_timeout) and the caller
                # tries the next candidate.
                video_src = audio_src = None
            else:
                video_fmt, video_src = alive.get("v", (video_fmt, None))
            if audio_fmt and not clean_clip:
                audio_fmt, audio_src = alive.get("a", (audio_fmt, None))
                if audio_src is None:
                    # No live audio-only format: progressive (video+
                    # audio in one file) beats a silent/failed mux.
                    progressive = [f for f in all_fmts
                                   if f.get("vcodec") not in (None, "none")
                                   and f.get("acodec") not in (None, "none")]
                    if progressive:
                        video_fmt = max(
                            progressive,
                            key=lambda f: f.get("height") or 0)
                        video_src = self._probe_range(video_fmt)
                        audio_fmt = None
                        audio_src = None
            # --- Owner quality fixes probe (faults 1/2/5 + sync) ---
            src_w = src_h = None
            src_duration = src_fps = None
            eff_start = float(clip.get("start") or 0)
            eff_duration = (float(clip["duration"])
                            if clip.get("duration") else None)
            canvas_w = canvas_h = fg_w = fg_h = None
            upscale_h = 0
            if enhance:
                src_w, src_h, src_duration, src_fps = \
                    self._probe_media(video_fmt, info)
                seg_duration = eff_duration or (
                    max(0.0, src_duration - eff_start)
                    if src_duration else None)
                if seg_duration:
                    trim_head, trim_tail = self._black_trim(
                        video_fmt, eff_start, seg_duration)
                    if trim_head or trim_tail:
                        eff_start += trim_head
                        eff_duration = seg_duration - trim_head \
                            - trim_tail
                # 32K/16K/8K selected: actual lanczos upscale.
                # True 17280p is impossible here: H.264 rejects
                # 9720x17280, HEVC 32K OOM-killed in test, and
                # gallery/WhatsApp cannot play it. Cap at 4320p
                # height (2430x4320 for 9:16); Actual header
                # reports the real output height. Upscale never
                # creates source detail that was not there.
                if target_height and src_h \
                        and target_height > src_h:
                    upscale_h = min(target_height, 4320)
                ratio_set = str(clip.get("ratio") or "") in (
                    "9:16", "16:9", "1:1", "4:5")
                if src_w and src_h and src_w <= src_h \
                        and not ratio_set:
                    # Fault 2: portrait/square -> 9:16 blurred pad,
                    # full content preserved (no crop).
                    canvas_h = max(src_h, int(src_w * 16 / 9))
                    if upscale_h > canvas_h:
                        canvas_h = upscale_h
                    # Picker 1080 matlab output height 1080: canvas
                    # ko target par cap karo (1080x1920 encode free
                    # CPU par bohat slow + bari file thi).
                    if target_height and target_height < canvas_h:
                        canvas_h = target_height
                    if not target_height and canvas_h > 1920:
                        canvas_h = 1920  # OOM guard 512MB
                    canvas_h += canvas_h % 2
                    canvas_w = int(canvas_h * 9 / 16)
                    canvas_w += canvas_w % 2
                    if abs(canvas_w - src_w) <= 2 \
                            and abs(canvas_h - src_h) <= 2:
                        canvas_w = canvas_h = None  # already 9:16
                    else:
                        fg_w = min(canvas_w,
                                   int(canvas_h * src_w / src_h))
                        fg_w += fg_w % 2
                        fg_h = int(fg_w * src_h / src_w)
                        fg_h += fg_h % 2
            cmd = [ffmpeg, "-v", "error", "-threads", "1",
                   "-filter_threads", "1",
                   "-filter_complex_threads", "1",
                   "-fflags", "+genpts+discardcorrupt"]
            if fast_feed and video_src and (not audio_fmt or audio_src):
                cmd += ["-i", "pipe:0"]
                feeders.append((video_src, 6, "stdin"))
                audio_index = None
                if audio_fmt:
                    cmd += ["-i", "pipe:3"]
                    feeders.append((audio_src, 2, "fd3"))
                    audio_index = 1
            else:
                feeders = []
                # Clean clip: seek BEFORE the input so ffmpeg range-
                # seeks to the part instead of decoding from 0:00
                # (output seek decoded the whole head of every part).
                _pre_ss = (["-ss", str(eff_start)]
                           if clean_clip and eff_start else [])
                cmd += _pre_ss + self._ffmpeg_input_args(
                    video_fmt, clip=clean_clip)
                audio_index = None
                if audio_fmt:
                    cmd += _pre_ss + self._ffmpeg_input_args(
                        audio_fmt, clip=clean_clip)
                    audio_index = 1
            logo_index = None
            if (logo_data.startswith("data:image/") and len(logo_data) < 2_000_000
                    and disk_has_room()):
                raw = base64.b64decode(logo_data.split(",", 1)[1])
                fd, logo_path = tempfile.mkstemp(prefix="chk-", suffix=".png")
                with os.fdopen(fd, "wb") as fh:
                    fh.write(raw)
                temp_files.append(logo_path)
                cmd += ["-i", logo_path]
                logo_index = 2 if audio_fmt else 1
            if eff_start and not clean_clip:
                cmd += ["-ss", str(eff_start)]
            if eff_duration:
                cmd += ["-t", str(eff_duration)]
            chain = list(filters)
            if captions_burn:
                cap_pref = str((body.get("captions") or {}).get("source") or "platform")
                sub_url, ext, lang = caption_url(info, source_pref=cap_pref)
                if sub_url and disk_has_room():
                    with open_public(sub_url, timeout=30) as resp:
                        sub_data = resp.read(5_000_000)
                    fd, sub_path = tempfile.mkstemp(prefix="chk-", suffix="." + ext)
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
                    if not all(ch.isalnum() or ch == " " for ch in font) or len(font) > 40:
                        font = "Arial Bold"
                    thickness = max(0, min(10, int(cap.get("thickness") or 2)))
                    style = (f"FontName={font},FontSize={size},PrimaryColour=&H{color[4:6]}"
                             f"{color[2:4]}{color[0:2]},OutlineColour=&H"
                             f"{outline[4:6]}{outline[2:4]}{outline[0:2]},"
                             f"BorderStyle=1,Outline={thickness},Bold={1 if thickness >= 4 else 0},Alignment={align}")
                    chain.append(f"subtitles={sub_path}:force_style='{style}'")
            # Clips re-encode for accurate cuts, except above 4K where
            # decode+encode exhausts small-server memory: stream-copy
            # there instead (cut lands near the requested time).
            clip_reencode = bool(clip.get("duration")) and \
                (video_fmt.get("height") or 0) <= 2160
            reencode = bool(enhance or chain or logo_index is not None
                            or output_format == "webm"
                            or clip_reencode)
            if enhance and reencode:
                # Fault 5: mild denoise + sharpen for night/noisy
                # scenes; fps cap 30 for gallery/WhatsApp + speed;
                # setpts + format for exact A/V sync start.
                if src_fps and float(src_fps) > 29.5:
                    chain.append("fps=30")
                if src_w and src_w >= 720:
                    # Denoise at half size (much faster, smoother
                    # night scenes), lanczos back up in fg/canvas
                    # scale below or explicit scale-back here.
                    chain.append("scale=trunc(iw/4)*2:trunc(ih/4)*2")
                    chain.append("hqdn3d=1.0:1.0:3:3")
                    chain.append("unsharp=3:3:0.4:3:3:0.0")
                    if not canvas_w:
                        # Picker cap is real (v115): 1080 choice
                        # must not encode 1920 (3.1x pixels, live
                        # processed fail on Render free).
                        back_h = upscale_h or min(
                            src_h, target_height or 1920)
                        chain.append(
                            f"scale=-2:{back_h}:flags=bilinear")
                else:
                    chain.append("hqdn3d=1.0:1.0:3:3")
                    chain.append("unsharp=3:3:0.4:3:3:0.0")
                    if not canvas_w and (upscale_h or (
                            target_height and src_h
                            and src_h > target_height)):
                        chain.append(
                            "scale=-2:%d:flags=bilinear"
                            % (upscale_h or target_height))
                chain.append("format=yuv420p")
                chain.append("setpts=PTS-STARTPTS")
            elif reencode and output_format != "webm":
                if clean_clip and quality_req in ("best", "original", "") \
                        and (video_fmt.get("height") or 99999) > 1280:
                    # No quality was picked on the Clips page; cap the
                    # plain cut at 1280 height so parts finish on the
                    # free server instead of crawling at 1920p. When
                    # the source is already <=1280 the scale filter
                    # only wasted a full frame pass, so skip it.
                    chain.append("scale=-2:min(1280\\,ih)")
                chain.append("format=yuv420p")
                chain.append("setpts=PTS-STARTPTS")
            if canvas_w and reencode:
                base = ",".join(chain) if chain else "null"
                graph = (
                    f"[0:v]{base},split=2[main][bgsrc];"
                    f"[bgsrc]scale=90:160:"
                    f"force_original_aspect_ratio=increase,"
                    f"crop=90:160,gblur=sigma=8,"
                    f"scale={canvas_w}:{canvas_h}[bg];"
                    f"[main]scale={fg_w}:{fg_h}:flags=bilinear[fg];"
                    f"[bg][fg]overlay=(W-w)/2:(H-h)/2[base]")
                if logo_index is not None:
                    brand = body.get("brand") or {}
                    opacity = min(1.0, max(
                        0.1, float(brand.get("opacity") or 0.85)))
                    scale = float(brand.get("logo_scale") or 0.18)
                    position = str(brand.get("position")
                                   or "bottom-right")
                    overlay_pos = {
                        "bottom-right": "W-w-24:H-h-24",
                        "bottom-left": "24:H-h-24",
                        "top-right": "W-w-24:24",
                        "top-left": "24:24",
                        "bottom-center": "(W-w)/2:H-h-24"}.get(
                            position, "W-w-24:H-h-24")
                    graph += (
                        f";[{logo_index}:v]scale=iw*{scale}:-1,"
                        f"format=rgba,"
                        f"colorchannelmixer=aa={opacity}[logo];"
                        f"[base][logo]overlay={overlay_pos}[vout]")
                else:
                    graph += ";[base]null[vout]"
                cmd += ["-filter_complex", graph, "-map", "[vout]"]
            elif logo_index is not None:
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
            if reencode or output_format == "webm":
                # Fault 3 + WhatsApp audio-stop + lip sync: loudness
                # normalize, limiter, async resample filling gaps,
                # both streams rebased to PTS 0, exact trim length.
                af = []
                if enhance:
                    # Cheap loudness (v115): loudnorm upsamples to
                    # 192kHz internally and stalled/OOM'd Render
                    # free processed downloads. dynaudnorm+
                    # volume=-6dB measured -16.8 LUFS on owner
                    # TikTok, ~9x faster; alimiter level=false.
                    af.append("dynaudnorm=f=150:g=15:p=0.9:m=5,volume=-6dB")
                af.append("aresample=48000:async=1:first_pts=0")
                if enhance:
                    af.append("alimiter=limit=0.84:level=false")
                if eff_duration:
                    af.append("atrim=0:%s" % eff_duration)
                af.append("asetpts=PTS-STARTPTS")
                cmd += ["-af", ",".join(af)]
            if output_format == "webm":
                cmd += ["-c:v", "libvpx-vp9", "-b:v", "0", "-crf", "32",
                        "-c:a", "libopus", "-f", "webm"]
                ext, ctype = "webm", "video/webm"
            elif reencode:
                # Gallery 0-second / WhatsApp fix: H.264 High +
                # AAC-LC, yuv420p, regular MP4 with real duration
                # in moov. Fragmented MP4 (empty_moov, no duration)
                # showed 0 seconds in gallery. Pipe cannot faststart
                # (moov needs seek); moov-at-end regular MP4 is the
                # compatible streaming form, duration correct.
                cmd += ["-c:v", "libx264", "-profile:v", "high",
                        # Ultrafast: Render free CPU par veryfast
                        # 63s video ko ~105s leta tha (proxy timeout,
                        # 0% server-busy). Ultrafast + crf25 qareeb
                        # quality, ~2x tez.
                        "-preset", "ultrafast",
                        "-crf", "25" if enhance else
                        ("23" if clean_clip else "21"),
                        "-x264-params", "cabac=0:ref=1:me=dia:subq=0:trellis=0:"
                        "aq-mode=0:mbtree=0:weightp=0:8x8dct=0:"
                        "threads=1:sliced-threads=0:rc-lookahead=0",
                        # No B-frames: first video PTS = 0 exactly
                        # like audio (lip sync, gallery/WhatsApp).
                        "-bf", "0",
                        "-g", "250" if clean_clip else "60",
                        "-keyint_min", "30",
                        "-sc_threshold", "0",
                        "-c:a", "aac", "-profile:a", "aac_low",
                        "-b:a", "128k" if clean_clip else "160k",
                        "-ar", "48000", "-ac", "2",
                        "-avoid_negative_ts", "make_zero",
                        "-f", "mp4"]
                ext, ctype = "mp4", "video/mp4"
            else:
                cmd += ["-c", "copy",
                        "-avoid_negative_ts", "make_zero",
                        "-f", "mp4"]
                ext, ctype = "mp4", "video/mp4"
            cmd += ["-flush_packets", "1"]
            cmd += ["-max_muxing_queue_size", "256",
                    "-map_metadata", "-1", "-map_chapters", "-1", "pipe:1"]
            out_height = canvas_h or upscale_h \
                or video_fmt.get("height")
            # Expected output duration for client-side validation:
            # a truncated encode (feeder died early) still carries
            # a moov, so moov-presence alone cannot catch it. The
            # client compares mvhd/mdhd durations against this and
            # falls back to the ORIGINAL stream on mismatch.
            if eff_duration:
                expected_duration = eff_duration
            elif src_duration:
                expected_duration = max(0.0, src_duration - eff_start)
            elif info.get("duration"):
                expected_duration = max(
                    0.0, float(info["duration"]) - eff_start)
            else:
                expected_duration = None
            self.run_ffmpeg(cmd, safe_filename(title, ext), ctype,
                        height=out_height,
                        feeders=feeders,
                        expected_duration=expected_duration,
                        clean_clip=clean_clip)
        finally:
            for path in temp_files:
                try:
                    os.unlink(path)
                except OSError:
                    pass

    def run_ffmpeg(self, cmd, filename, content_type, height=None,
                   feeders=None, expected_duration=None,
                   clean_clip=False):
        units = 1 if clean_clip else _FFMPEG_UNITS_TOTAL
        deadline = time.time() + 180
        got = 0
        while got < units:
            if not _ffmpeg_units.acquire(
                    timeout=max(0.1, deadline - time.time())):
                for _ in range(got):
                    _ffmpeg_units.release()
                raise ValueError("The server is busy. Please try "
                                 "again in a moment.")
            got += 1
        try:
            return self._run_ffmpeg_locked(
                cmd, filename, content_type, height, feeders=feeders,
                expected_duration=expected_duration)
        finally:
            for _ in range(got):
                _ffmpeg_units.release()

    def _run_ffmpeg_locked(self, cmd, filename, content_type, height=None,
                           feeders=None, expected_duration=None):
        feeders = feeders or []
        # TRUNCATION FIX (shared stop): each feeder gets its OWN
        # stop event. Before, one shared Event was passed to the
        # video AND audio pumps and each pump's finally set it —
        # whichever feeder finished first (usually the small audio
        # file) aborted the other pump mid-stream, truncating the
        # video (or the audio: lip-sync/audio-stop). Main thread
        # aborts via stop_all() only.
        feeder_stops = []
        feeder_states = []
        def stop_all():
            for ev in feeder_stops:
                ev.set()
        audio_r = audio_w = None
        pass_fds = ()
        if any(kind == "fd3" for _, _, kind in feeders):
            audio_r, audio_w = os.pipe()
            # ffmpeg reads the audio input from this exact fd in the
            # child (cmd says pipe:3 as a placeholder). NEVER dup2
            # onto fd 3 in the server process: fd 3 can be the
            # listening socket or a live client connection, and
            # clobbering it hangs/kills unrelated downloads
            # (reproduced 2026-12-27: second download in a row died
            # with Bad file descriptor).
            os.set_inheritable(audio_r, True)
            cmd = [("pipe:%d" % audio_r) if arg == "pipe:3" else arg
                   for arg in cmd]
            pass_fds = (audio_r,)
        # Gallery 0-second fix: regular MP4 muxer cannot write to a
        # pipe (non-seekable), and fragmented MP4 has no duration.
        # Buffer MP4 to a temp file, faststart-remux (moov first),
        # then stream with exact Content-Length. No disk room ->
        # fragmented pipe fallback (download beats no download).
        buffered_path = fast_path = None
        if content_type == "video/mp4" and cmd[-1] == "pipe:1" \
                and disk_has_room(64):
            fd, buffered_path = tempfile.mkstemp(
                prefix="chk-out-", suffix=".mp4")
            os.close(fd)
            cmd = cmd[:-1] + ["-y", buffered_path]
        elif content_type == "video/mp4" and cmd[-1] == "pipe:1":
            cmd = cmd[:-1] + ["-movflags",
                              "frag_keyframe+empty_moov",
                              "-frag_duration", "1000000", "pipe:1"]
        proc = subprocess.Popen(
            cmd, stdin=subprocess.PIPE if feeders else None,
            stdout=subprocess.DEVNULL if buffered_path
            else subprocess.PIPE,
            stderr=subprocess.PIPE,
            pass_fds=pass_fds)
        if audio_r is not None:
            os.close(audio_r)
        for source, connections, kind in feeders:
            if kind == "stdin":
                out = proc.stdin
            else:
                out = os.fdopen(audio_w, "wb")
                audio_w = None
            feeder_stop = threading.Event()
            feeder_state = {}
            feeder_stops.append(feeder_stop)
            feeder_states.append(feeder_state)
            threading.Thread(
                target=self._range_pump,
                args=(source, out, connections, feeder_stop,
                      feeder_state),
                daemon=True).start()
        if audio_w is not None:
            os.close(audio_w)
        try:
            if buffered_path:
                # STREAM WHILE ENCODING (v107): pehlay poori file
                # temp mein banti thi, phir faststart, phir pehla
                # byte — Render free par 63s video ~105s, proxy
                # timeout, 0% "server busy" attempt 4 Failed.
                # Ab temp file tail-stream hoti hai: bytes encode
                # ke saath saath client ko miltay hain (progress
                # foran), proxy idle timeout nahi hota.
                # Regular MP4 layout: ftyp(32)+free(8)+mdat header(8)
                # = 48 byte prefix; sirf mdat SIZE field (offset 40)
                # aakhir mein patch hoti hai, baqi har byte final hai.
                # Is liye prefix header mein bhej kar body offset 48
                # se stream kartay hain; client aakhir mein sahi mdat
                # size jod kar regular MP4 (moov+duration, gallery/
                # WhatsApp compatible) bana leta hai.
                sent_from = 48
                header = b""
                first_deadline = time.time() + 90
                last_grow_t = time.time(); last_grow_s = 0
                while time.time() < first_deadline:
                    size_now = (os.path.getsize(buffered_path)
                                if os.path.exists(buffered_path) else 0)
                    if size_now > sent_from + (8 << 10):
                        with open(buffered_path, "rb") as fh:
                            header = fh.read(sent_from)
                        break
                    if size_now > last_grow_s:
                        last_grow_s = size_now; last_grow_t = time.time()
                    if time.time() - last_grow_t > 35:
                        break
                    if proc.poll() is not None:
                        break
                    if self._client_gone():
                        proc.kill()
                        raise ConnectionError("client gone")
                    time.sleep(0.15)
                size_now = (os.path.getsize(buffered_path)
                            if os.path.exists(buffered_path) else 0)
                if proc.poll() is not None and size_now < 1024:
                    stop_all()
                    try:
                        tail = proc.stderr.read().decode(
                            "utf-8", "replace")[-500:]
                        if tail.strip():
                            print("ffmpeg failed:", tail.strip(),
                                  flush=True)
                    except Exception:
                        pass
                    raise ValueError(
                        "This download could not be processed. "
                        "Please try another quality or link.")
                if len(header) != sent_from \
                        or header[4:8] != b"ftyp" \
                        or header[44:48] != b"mdat":
                    # Unexpected layout / encode produced nothing in
                    # 25s: headers abhi nahi gaye, caller plain
                    # ORIGINAL stream par fallback kar sakta hai.
                    if proc.poll() is None:
                        proc.kill()
                    raise ValueError(
                        "This download could not be processed. "
                        "Please try another quality or link.")
                self.stream_response(
                    filename, content_type, height=height,
                    extra={"X-CHK-Resume": 0, "X-CHK-Total": "",
                           "X-CHK-Total-Exact": "0",
                           "X-CHK-Expected-Duration":
                               ("%.3f" % expected_duration)
                               if expected_duration else "",
                           "X-CHK-Streamed-MP4": "1",
                           "X-CHK-MP4-Header":
                               base64.b64encode(header).decode()})
                offset = sent_from
                last_growth = time.time()
                last_size = offset
                deadline = time.time() + 1800
                with open(buffered_path, "rb") as fh:
                    while True:
                        size_now = os.path.getsize(buffered_path)
                        if size_now > last_size:
                            last_size = size_now
                            last_growth = time.time()
                        if size_now > offset:
                            fh.seek(offset)
                            data = fh.read(min(256 << 10,
                                               size_now - offset))
                            if data:
                                self.wfile.write(data)
                                self.wfile.flush()
                                offset += len(data)
                                _download_gate.touch(
                                    getattr(self, "_gate_ticket", None))
                                continue
                        if proc.poll() is not None:
                            size_now = os.path.getsize(buffered_path)
                            if offset >= size_now:
                                break
                            continue
                        if self._client_gone():
                            proc.kill()
                            raise ConnectionError("client gone")
                        if time.time() > deadline \
                                or time.time() - last_growth > 45:
                            # Encode atak gaya: response band, client
                            # moov na milnay par retry karay ga aur
                            # route>=3 par ORIGINAL fallback chalega.
                            proc.kill()
                            raise ConnectionError("encode stalled")
                        time.sleep(0.15)
                stop_all()
                if proc.returncode != 0:
                    raise ConnectionError("ffmpeg failed mid-stream")
                truncated = [st for st in feeder_states
                             if not st.get("complete")]
                if truncated:
                    # Feeder died early: output duration is short.
                    # Bytes already streamed, so the client's
                    # duration validation is what triggers the
                    # ORIGINAL fallback; log + abnormal close here.
                    print("feeder truncated:", truncated, flush=True)
                    raise ConnectionError("feeder truncated")
                return
            import select
            ready, _, _ = select.select([proc.stdout], [], [], 30)
            if not ready:
                proc.kill()
                raise ValueError("This download took too long to start. "
                                 "Please try again or choose another quality.")
            first = proc.stdout.read1(256 << 10)
            if not first:
                proc.wait(timeout=10)
                try:
                    tail = proc.stderr.read().decode(
                        "utf-8", "replace")[-500:]
                    if tail.strip():
                        print("ffmpeg failed:", tail.strip(), flush=True)
                except Exception:
                    pass
                raise ValueError("This download could not be processed. "
                                 "Please try another quality or link.")
            self.stream_response(
                filename, content_type, height=height,
                extra={"X-CHK-Resume": 0, "X-CHK-Total": "",
                       "X-CHK-Total-Exact": "0",
                       "X-CHK-Expected-Duration":
                           ("%.3f" % expected_duration)
                           if expected_duration else ""})
            self.wfile.write(first)
            self.pipe_stream(proc.stdout)
        finally:
            stop_all()
            try:
                if proc.stdout:
                    proc.stdout.close()
            except Exception:
                pass
            if proc.poll() is None:
                proc.kill()
            proc.wait()
            for path in (buffered_path, fast_path):
                if path:
                    try:
                        os.unlink(path)
                    except OSError:
                        pass


# 200 social/video platforms (owner 2026-12-27). Honest support:
# extractor set = yt-dlp dedicated extractor exists (public links);
# extractor None = listed/detected only, generic public-page route,
# login/private content cannot be downloaded. No fake claims.
PLATFORM_REGISTRY = {'TikTok': {'domain': 'tiktok.com', 'extractor': 'TikTok', 'support': 'yt-dlp:TikTok'}, 'YouTube': {'domain': 'youtube.com', 'extractor': 'youtube', 'support': 'yt-dlp:youtube'}, 'Instagram': {'domain': 'instagram.com', 'extractor': 'Instagram', 'support': 'yt-dlp:Instagram'}, 'Facebook': {'domain': 'facebook.com', 'extractor': 'facebook', 'support': 'yt-dlp:facebook'}, 'Pinterest': {'domain': 'pinterest.com', 'extractor': 'Pinterest', 'support': 'yt-dlp:Pinterest'}, 'X (Twitter)': {'domain': 'x.com', 'extractor': 'twitter', 'support': 'yt-dlp:twitter'}, 'Snapchat': {'domain': 'snapchat.com', 'extractor': 'SnapchatSpotlight', 'support': 'yt-dlp:SnapchatSpotlight'}, 'Reddit': {'domain': 'reddit.com', 'extractor': 'Reddit', 'support': 'yt-dlp:Reddit'}, 'Vimeo': {'domain': 'vimeo.com', 'extractor': 'vimeo', 'support': 'yt-dlp:vimeo'}, 'Dailymotion': {'domain': 'dailymotion.com', 'extractor': 'dailymotion', 'support': 'yt-dlp:dailymotion'}, 'Twitch': {'domain': 'twitch.tv', 'extractor': 'twitch:vod', 'support': 'yt-dlp:twitch:vod'}, 'Threads': {'domain': 'threads.net', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'LinkedIn': {'domain': 'linkedin.com', 'extractor': 'LinkedIn', 'support': 'yt-dlp:LinkedIn'}, 'Telegram': {'domain': 't.me', 'extractor': 'telegram:embed', 'support': 'yt-dlp:telegram:embed'}, 'Kwai': {'domain': 'kwai.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Likee': {'domain': 'likee.video', 'extractor': 'likee', 'support': 'yt-dlp:likee'}, 'Rumble': {'domain': 'rumble.com', 'extractor': 'Rumble', 'support': 'yt-dlp:Rumble'}, 'Bilibili': {'domain': 'bilibili.com', 'extractor': 'BiliBili', 'support': 'yt-dlp:BiliBili'}, 'SoundCloud': {'domain': 'soundcloud.com', 'extractor': 'soundcloud', 'support': 'yt-dlp:soundcloud'}, 'Spotify': {'domain': 'spotify.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Tumblr': {'domain': 'tumblr.com', 'extractor': 'Tumblr', 'support': 'yt-dlp:Tumblr'}, 'Quora': {'domain': 'quora.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'BeReal': {'domain': 'bereal.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Nextdoor': {'domain': 'nextdoor.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Lemon8': {'domain': 'lemon8-app.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'VK': {'domain': 'vk.com', 'extractor': 'vk', 'support': 'yt-dlp:vk'}, 'OK.ru': {'domain': 'ok.ru', 'extractor': 'Odnoklassniki', 'support': 'yt-dlp:Odnoklassniki'}, 'WhatsApp': {'domain': 'whatsapp.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Discord': {'domain': 'discord.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Messenger': {'domain': 'messenger.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Signal': {'domain': 'signal.org', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'WeChat': {'domain': 'wechat.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Douyin': {'domain': 'douyin.com', 'extractor': 'Douyin', 'support': 'yt-dlp:Douyin'}, 'Kuaishou': {'domain': 'kuaishou.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Kick': {'domain': 'kick.com', 'extractor': 'kick:vod', 'support': 'yt-dlp:kick:vod'}, 'Moj': {'domain': 'mojapp.in', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Josh': {'domain': 'myjosh.in', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Chingari': {'domain': 'chingari.io', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'ShareChat': {'domain': 'sharechat.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Bigo Live': {'domain': 'bigo.tv', 'extractor': 'Bigo', 'support': 'yt-dlp:Bigo'}, 'Bluesky': {'domain': 'bsky.app', 'extractor': 'Bluesky', 'support': 'yt-dlp:Bluesky'}, 'Mastodon': {'domain': 'mastodon.social', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Truth Social': {'domain': 'truthsocial.com', 'extractor': 'Truth', 'support': 'yt-dlp:Truth'}, 'Gab': {'domain': 'gab.com', 'extractor': 'Gab', 'support': 'yt-dlp:Gab'}, 'Weibo': {'domain': 'weibo.com', 'extractor': 'Weibo', 'support': 'yt-dlp:Weibo'}, 'Xiaohongshu': {'domain': 'xiaohongshu.com', 'extractor': 'XiaoHongShu', 'support': 'yt-dlp:XiaoHongShu'}, 'QQ': {'domain': 'qq.com', 'extractor': 'qqmusic', 'support': 'yt-dlp:qqmusic'}, 'Zhihu': {'domain': 'zhihu.com', 'extractor': 'Zhihu', 'support': 'yt-dlp:Zhihu'}, 'Behance': {'domain': 'behance.net', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Dribbble': {'domain': 'dribbble.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Flickr': {'domain': 'flickr.com', 'extractor': 'Flickr', 'support': 'yt-dlp:Flickr'}, '500px': {'domain': '500px.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'VSCO': {'domain': 'vsco.co', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Pixiv': {'domain': 'pixiv.net', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Wattpad': {'domain': 'wattpad.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Medium': {'domain': 'medium.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Substack': {'domain': 'substack.com', 'extractor': 'Substack', 'support': 'yt-dlp:Substack'}, 'Patreon': {'domain': 'patreon.com', 'extractor': 'patreon', 'support': 'yt-dlp:patreon'}, 'Goodreads': {'domain': 'goodreads.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Letterboxd': {'domain': 'letterboxd.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Strava': {'domain': 'strava.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Yelp': {'domain': 'yelp.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Tinder': {'domain': 'tinder.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Bumble': {'domain': 'bumble.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Clubhouse': {'domain': 'clubhouse.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Roblox': {'domain': 'roblox.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'VRChat': {'domain': 'vrchat.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Youku': {'domain': 'youku.com', 'extractor': 'youku', 'support': 'yt-dlp:youku'}, 'iQIYI': {'domain': 'iqiyi.com', 'extractor': 'iqiyi', 'support': 'yt-dlp:iqiyi'}, 'Tencent Video': {'domain': 'v.qq.com', 'extractor': 'vqq:video', 'support': 'yt-dlp:vqq:video'}, 'Mango TV': {'domain': 'mgtv.com', 'extractor': 'MangoTV', 'support': 'yt-dlp:MangoTV'}, 'AcFun': {'domain': 'acfun.cn', 'extractor': 'AcFunVideo', 'support': 'yt-dlp:AcFunVideo'}, 'Xigua Video': {'domain': 'ixigua.com', 'extractor': 'Ixigua', 'support': 'yt-dlp:Ixigua'}, 'Toutiao': {'domain': 'toutiao.com', 'extractor': 'toutiao', 'support': 'yt-dlp:toutiao'}, 'Baidu Tieba': {'domain': 'tieba.baidu.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Douban': {'domain': 'douban.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'NetEase': {'domain': '163.com', 'extractor': 'netease:mv', 'support': 'yt-dlp:netease:mv'}, 'Roposo': {'domain': 'roposo.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'MX TakaTak': {'domain': 'mxtakatak.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Zili': {'domain': 'ziliapp.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Hippo': {'domain': 'hippoapp.io', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Odysee': {'domain': 'odysee.com', 'extractor': 'lbry', 'support': 'yt-dlp:lbry'}, 'Parler': {'domain': 'parler.com', 'extractor': 'Parler', 'support': 'yt-dlp:Parler'}, 'Gettr': {'domain': 'gettr.com', 'extractor': 'Gettr', 'support': 'yt-dlp:Gettr'}, 'MeWe': {'domain': 'mewe.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Minds': {'domain': 'minds.com', 'extractor': 'minds', 'support': 'yt-dlp:minds'}, 'BitChute': {'domain': 'bitchute.com', 'extractor': 'BitChute', 'support': 'yt-dlp:BitChute'}, 'Niconico': {'domain': 'nicovideo.jp', 'extractor': 'niconico', 'support': 'yt-dlp:niconico'}, 'Naver': {'domain': 'naver.com', 'extractor': 'Naver', 'support': 'yt-dlp:Naver'}, 'Kakao': {'domain': 'kakao.com', 'extractor': 'Kakao', 'support': 'yt-dlp:Kakao'}, 'LINE': {'domain': 'line.me', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'ChatGPT': {'domain': 'chatgpt.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Muse AI': {'domain': 'claude.ai', 'extractor': 'MuseAI', 'support': 'yt-dlp:MuseAI'}, 'Gemini': {'domain': 'gemini.google.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Copilot': {'domain': 'copilot.microsoft.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Perplexity': {'domain': 'perplexity.ai', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Poe': {'domain': 'poe.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Character.AI': {'domain': 'character.ai', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'DeepSeek': {'domain': 'deepseek.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Grok': {'domain': 'grok.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Hugging Face': {'domain': 'huggingface.co', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Imgur': {'domain': 'imgur.com', 'extractor': 'Imgur', 'support': 'yt-dlp:Imgur'}, '9GAG': {'domain': '9gag.com', 'extractor': '9gag', 'support': 'yt-dlp:9gag'}, 'Giphy': {'domain': 'giphy.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Tenor': {'domain': 'tenor.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Streamable': {'domain': 'streamable.com', 'extractor': 'Streamable', 'support': 'yt-dlp:Streamable'}, 'Coub': {'domain': 'coub.com', 'extractor': 'Coub', 'support': 'yt-dlp:Coub'}, 'DTube': {'domain': 'd.tube', 'extractor': 'DTube', 'support': 'yt-dlp:DTube'}, 'PeerTube': {'domain': 'joinpeertube.org', 'extractor': 'PeerTube', 'support': 'yt-dlp:PeerTube'}, 'Internet Archive': {'domain': 'archive.org', 'extractor': 'archive.org', 'support': 'yt-dlp:archive.org'}, 'TED': {'domain': 'ted.com', 'extractor': 'TedTalk', 'support': 'yt-dlp:TedTalk'}, 'Khan Academy': {'domain': 'khanacademy.org', 'extractor': 'khanacademy', 'support': 'yt-dlp:khanacademy'}, 'Coursera': {'domain': 'coursera.org', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Udemy': {'domain': 'udemy.com', 'extractor': 'udemy', 'support': 'yt-dlp:udemy'}, 'Bandcamp': {'domain': 'bandcamp.com', 'extractor': 'Bandcamp', 'support': 'yt-dlp:Bandcamp'}, 'Mixcloud': {'domain': 'mixcloud.com', 'extractor': 'mixcloud', 'support': 'yt-dlp:mixcloud'}, 'Audiomack': {'domain': 'audiomack.com', 'extractor': 'audiomack', 'support': 'yt-dlp:audiomack'}, 'Apple Music': {'domain': 'music.apple.com', 'extractor': 'apple:music:connect', 'support': 'yt-dlp:apple:music:connect'}, 'Deezer': {'domain': 'deezer.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Tidal': {'domain': 'tidal.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Pandora': {'domain': 'pandora.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'iHeartRadio': {'domain': 'iheart.com', 'extractor': 'iheartradio', 'support': 'yt-dlp:iheartradio'}, 'TuneIn': {'domain': 'tunein.com', 'extractor': 'tunein:station', 'support': 'yt-dlp:tunein:station'}, 'Boomplay': {'domain': 'boomplay.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Anghami': {'domain': 'anghami.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'JioSaavn': {'domain': 'jiosaavn.com', 'extractor': 'jiosaavn:song', 'support': 'yt-dlp:jiosaavn:song'}, 'Gaana': {'domain': 'gaana.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Hungama': {'domain': 'hungama.com', 'extractor': 'Hungama', 'support': 'yt-dlp:Hungama'}, 'Last.fm': {'domain': 'last.fm', 'extractor': 'LastFM', 'support': 'yt-dlp:LastFM'}, 'Audius': {'domain': 'audius.co', 'extractor': 'Audius', 'support': 'yt-dlp:Audius'}, 'Jamendo': {'domain': 'jamendo.com', 'extractor': 'Jamendo', 'support': 'yt-dlp:Jamendo'}, 'Freesound': {'domain': 'freesound.org', 'extractor': 'Freesound', 'support': 'yt-dlp:Freesound'}, 'DeviantArt': {'domain': 'deviantart.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'ArtStation': {'domain': 'artstation.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Unsplash': {'domain': 'unsplash.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Pexels': {'domain': 'pexels.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Pixabay': {'domain': 'pixabay.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'SmugMug': {'domain': 'smugmug.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'GitHub': {'domain': 'github.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'GitLab': {'domain': 'gitlab.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Stack Overflow': {'domain': 'stackoverflow.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Dev.to': {'domain': 'dev.to', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Hashnode': {'domain': 'hashnode.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Product Hunt': {'domain': 'producthunt.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Hacker News': {'domain': 'news.ycombinator.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Lemmy': {'domain': 'join-lemmy.org', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'WordPress': {'domain': 'wordpress.com', 'extractor': 'wordpress:playlist', 'support': 'yt-dlp:wordpress:playlist'}, 'Blogger': {'domain': 'blogger.com', 'extractor': 'blogger.com', 'support': 'yt-dlp:blogger.com'}, 'Ghost': {'domain': 'ghost.org', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Ko-fi': {'domain': 'ko-fi.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Buy Me a Coffee': {'domain': 'buymeacoffee.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Gumroad': {'domain': 'gumroad.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Flipboard': {'domain': 'flipboard.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Pocket': {'domain': 'getpocket.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'SlideShare': {'domain': 'slideshare.net', 'extractor': 'Slideshare', 'support': 'yt-dlp:Slideshare'}, 'Scribd': {'domain': 'scribd.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'ResearchGate': {'domain': 'researchgate.net', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Academia.edu': {'domain': 'academia.edu', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Duolingo': {'domain': 'duolingo.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Quizlet': {'domain': 'quizlet.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Brainly': {'domain': 'brainly.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'IMDb': {'domain': 'imdb.com', 'extractor': 'imdb', 'support': 'yt-dlp:imdb'}, 'MyAnimeList': {'domain': 'myanimelist.net', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'AniList': {'domain': 'anilist.co', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Crunchyroll': {'domain': 'crunchyroll.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Steam': {'domain': 'store.steampowered.com', 'extractor': 'Steam', 'support': 'yt-dlp:Steam'}, 'Xbox': {'domain': 'xbox.com', 'extractor': 'XboxClips', 'support': 'yt-dlp:XboxClips'}, 'PlayStation': {'domain': 'playstation.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Nintendo': {'domain': 'nintendo.com', 'extractor': 'Nintendo', 'support': 'yt-dlp:Nintendo'}, 'Guilded': {'domain': 'guilded.gg', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Slack': {'domain': 'slack.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Zoom': {'domain': 'zoom.us', 'extractor': 'zoom', 'support': 'yt-dlp:zoom'}, 'Skype': {'domain': 'skype.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Viber': {'domain': 'viber.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'IMO': {'domain': 'imo.im', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Zalo': {'domain': 'zalo.me', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Tango': {'domain': 'tango.me', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Azar': {'domain': 'azarlive.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'LiveMe': {'domain': 'liveme.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Uplive': {'domain': 'upliveapp.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Nimo TV': {'domain': 'nimo.tv', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Trovo': {'domain': 'trovo.live', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'DLive': {'domain': 'dlive.tv', 'extractor': 'dlive:vod', 'support': 'yt-dlp:dlive:vod'}, 'YouNow': {'domain': 'younow.com', 'extractor': 'YouNowLive', 'support': 'yt-dlp:YouNowLive'}, 'Triller': {'domain': 'triller.co', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'SnackVideo': {'domain': 'snackvideo.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Public App': {'domain': 'public.app', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Dailyhunt': {'domain': 'dailyhunt.in', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Inshorts': {'domain': 'inshorts.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Koo': {'domain': 'kooapp.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Rutube': {'domain': 'rutube.ru', 'extractor': 'rutube', 'support': 'yt-dlp:rutube'}, 'Dzen': {'domain': 'dzen.ru', 'extractor': 'dzen.ru', 'support': 'yt-dlp:dzen.ru'}, 'LiveJournal': {'domain': 'livejournal.com', 'extractor': 'LiveJournal', 'support': 'yt-dlp:LiveJournal'}, 'Habr': {'domain': 'habr.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Pikabu': {'domain': 'pikabu.ru', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Douyu': {'domain': 'douyu.com', 'extractor': 'DouyuTV', 'support': 'yt-dlp:DouyuTV'}, 'Huya': {'domain': 'huya.com', 'extractor': 'huya:video', 'support': 'yt-dlp:huya:video'}, 'Momo': {'domain': 'immomo.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'Soul': {'domain': 'soulapp.cn', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}, 'HelloTalk': {'domain': 'hellotalk.com', 'extractor': None, 'support': 'listed-only: public-page/generic only, no dedicated extractor (login/private content cannot download)'}}
CONNECTED_PLATFORMS = list(PLATFORM_REGISTRY)


def platform_of_url(url):
    host = _host_of(url)
    best, best_len = "Other", -1
    for name, meta in PLATFORM_REGISTRY.items():
        d = meta["domain"]
        if (host == d or host.endswith("." + d)) and len(d) > best_len:
            best, best_len = name, len(d)
    return best


def platform_disconnected():
    """Admin ne jin platforms ko disconnect kiya (server-persisted)."""
    try:
        if DATABASE_URL:
            with _Db() as conn, conn.cursor() as cur:
                cur.execute("SELECT value FROM chk_meta "
                            "WHERE key='platforms_off'")
                row = cur.fetchone()
            off = json.loads(row[0]) if row and row[0] else []
        else:
            off = data_read(lambda d: d.get("platforms_off") or [])
        return [str(x) for x in off if str(x) in CONNECTED_PLATFORMS]
    except Exception:
        return []


def platform_set_connected(name, connected):
    off = platform_disconnected()
    if connected:
        off = [x for x in off if x != name]
    elif name not in off:
        off.append(name)
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute(
                "INSERT INTO chk_meta VALUES ('platforms_off',%s) "
                "ON CONFLICT (key) DO UPDATE SET value=EXCLUDED.value",
                (json.dumps(off),))
            conn.commit()
    else:
        def fn(data):
            data["platforms_off"] = off
        data_update(fn)
    return off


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


class ScaleHTTPServer(ThreadingHTTPServer):
    """Bounded threads + deep listen backlog.

    Default request_queue_size=5 drops connection bursts (clients see
    multi-second stalls); unbounded threads let a login storm exhaust
    memory. Here: backlog 4096, at most CHK_MAX_THREADS (default 1024)
    concurrent requests, clean 503 + Retry-After beyond that instead
    of a crash. Downloads have their own fair FIFO gate."""
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = _env_int("CHK_LISTEN_BACKLOG", 1024)
    _slots = threading.BoundedSemaphore(
        max(16, _env_int("CHK_MAX_THREADS", 256)))

    def process_request(self, request, client_address):
        if not self._slots.acquire(blocking=False):
            try:
                body = (b'{"error": "The server is busy. '
                        b'Please try again in a moment."}')
                request.sendall(
                    b"HTTP/1.1 503 Service Unavailable\r\n"
                    b"Content-Type: application/json\r\n"
                    b"Retry-After: 5\r\nContent-Length: " +
                    str(len(body)).encode() +
                    b"\r\nConnection: close\r\n\r\n" + body)
            except Exception:
                pass
            self.shutdown_request(request)
            return
        try:
            super().process_request(request, client_address)
        except Exception:
            self._slots.release()
            raise

    def handle_error(self, request, client_address):
        # A client disconnect / broken pipe must never take the
        # server down or spam-kill threads (local crash report
        # 2026-12-27: server died mid-session after downloads).
        import sys
        err = sys.exc_info()[1]
        if isinstance(err, (BrokenPipeError, ConnectionResetError,
                            ConnectionAbortedError, TimeoutError)):
            return
        print("[server] handler error %s: %s"
              % (client_address, str(err)[:300]), flush=True)

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._slots.release()


def _sweep_temp_files():
    """Downloads stream through; user videos are never stored. Only
    tiny logo/subtitle temp files exist, deleted in finally blocks.
    Sweep any orphans from a crashed process so disk can never fill
    no matter how many GB flow through."""
    try:
        import glob
        cutoff = time.time() - 3600
        for path in glob.glob(os.path.join(tempfile.gettempdir(), "chk-*")):
            try:
                if os.path.isfile(path) and os.path.getmtime(path) < cutoff:
                    os.unlink(path)
            except OSError:
                pass
    except Exception:
        pass


def disk_has_room(min_free_mb=None):
    try:
        import shutil
        need = (min_free_mb if min_free_mb is not None else
                _env_int("CHK_MIN_FREE_DISK_MB", 256)) * 1024 * 1024
        return shutil.disk_usage(tempfile.gettempdir()).free > need
    except Exception:
        return True


def main():
    _sweep_temp_files()
    server = ScaleHTTPServer(("0.0.0.0", PORT), Handler)
    print(f"CHK new website server listening on port {PORT}", flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
