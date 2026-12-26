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
                        "added_by TEXT DEFAULT '')")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_meta ("
                        "key TEXT PRIMARY KEY, value TEXT)")
            cur.execute("CREATE TABLE IF NOT EXISTS chk_records ("
                        "id TEXT PRIMARY KEY, time BIGINT, event TEXT, "
                        "role TEXT, name TEXT, email TEXT, device TEXT, "
                        "browser TEXT, os TEXT, ip_hash TEXT)")
            cur.execute("CREATE INDEX IF NOT EXISTS chk_records_time_idx "
                        "ON chk_records (time DESC)")
            cur.execute("CREATE INDEX IF NOT EXISTS chk_records_email_idx "
                        "ON chk_records (email)")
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
                        "INSERT INTO chk_admins VALUES (%s,%s,%s) "
                        "ON CONFLICT (email) DO NOTHING",
                        (email, r.get("added"), r.get("added_by", "")))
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
            "price": r[3] or "", "note": r[4] or "", "device_jti": r[5]}


def store_access(email):
    """(role, row) by indexed PK lookup, or (None, None)."""
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT added FROM chk_admins WHERE email=%s", (email,))
            row = cur.fetchone()
            if row:
                return "admin", {"plan": "Unlimited", "expires": None,
                                 "added": row[0]}
            cur.execute("SELECT plan,added,expires,price,note,device_jti "
                        "FROM chk_members WHERE email=%s", (email,))
            row = cur.fetchone()
            if row:
                return "member", _member_row(row)
            return None, None
    def lookup(data):
        if email in data["admins"]:
            return "admin", {"plan": "Unlimited", "expires": None,
                             "added": data["admins"][email].get("added")}
        row = data["members"].get(email)
        return ("member", row) if row else (None, None)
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


def store_unlock(jti):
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
            conn.commit()
        return
    def revoke(data):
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


def store_admin_state(search="", page=1, per_page=50):
    page = max(1, page)
    per_page = min(200, max(1, per_page))
    offset = (page - 1) * per_page
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
            if search:
                cur.execute("SELECT COUNT(*) FROM chk_members "
                            "WHERE email ILIKE %s", ("%" + search + "%",))
                filtered = cur.fetchone()[0]
                cur.execute(
                    "SELECT email,plan,added,expires,price,note "
                    "FROM chk_members WHERE email ILIKE %s "
                    "ORDER BY email LIMIT %s OFFSET %s",
                    ("%" + search + "%", per_page, offset))
            else:
                filtered = total
                cur.execute(
                    "SELECT email,plan,added,expires,price,note "
                    "FROM chk_members ORDER BY added DESC NULLS LAST, email "
                    "LIMIT %s OFFSET %s", (per_page, offset))
            members = [{"email": r[0], "plan": r[1] or "", "added": r[2],
                        "expires": r[3], "price": r[4] or "",
                        "note": r[5] or "",
                        "active": r[3] is None or r[3] > time.time()}
                       for r in cur.fetchall()]
            cur.execute("SELECT email,added FROM chk_admins ORDER BY email")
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
                        "active": member_active(r)}
                       for e, r in items[offset:offset + per_page]]
            added_admins = [(e, r.get("added"))
                            for e, r in sorted(data["admins"].items())]
            return total, filtered, members, added_admins, data["admin_limit"]
        total, filtered, members, added_admins, limit = data_read(build)
    admins = [{"email": None, "main": True, "label": "Main Admin 1"},
              {"email": None, "main": True, "label": "Main Admin 2"}]
    admins += [{"email": e, "main": False, "added": a}
               for e, a in added_admins]
    return {"members": members, "admins": admins,
            "admin_count": 2 + len(added_admins), "admin_limit": limit,
            "member_count": total, "filtered_count": filtered,
            "page": page, "per_page": per_page,
            "pages": max(1, -(-filtered // per_page))}


def store_member_add(email, plan, expires, price, note):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT 1 FROM chk_admins WHERE email=%s", (email,))
            if cur.fetchone():
                raise ValueError("This Gmail is already an Admin.")
            cur.execute(
                "INSERT INTO chk_members VALUES (%s,%s,%s,%s,%s,%s,NULL) "
                "ON CONFLICT (email) DO UPDATE SET plan=EXCLUDED.plan, "
                "added=EXCLUDED.added, expires=EXCLUDED.expires, "
                "price=EXCLUDED.price, note=EXCLUDED.note, device_jti=NULL",
                (email, plan, int(time.time()), expires, price, note))
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
            conn.commit()
            return {"ok": True, "member_count": total}
    def add(data):
        if email in data["admins"]:
            raise ValueError("This Gmail is already an Admin.")
        data["members"][email] = {"plan": plan, "added": int(time.time()),
                                  "expires": expires, "price": price,
                                  "note": note, "device_jti": None}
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
                    "INSERT INTO chk_members VALUES (%s,%s,%s,%s,%s,%s,NULL) "
                    "ON CONFLICT (email) DO NOTHING",
                    [(e, plan, now, expires, price, note) for e in chunk])
                added += max(0, cur.rowcount or 0)
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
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
            else:
                base = max(row[0] or 0, time.time())
                expires = int(base + days_fn(body) * 86400)
            price = (str(body["price"]).strip()[:60]
                     if str(body.get("price") or "").strip() else row[1])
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
        else:
            base = max(row.get("expires") or 0, time.time())
            row["expires"] = int(base + days_fn(body) * 86400)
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
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("DELETE FROM chk_members WHERE email=%s", (email,))
            if not cur.rowcount:
                raise ValueError("This member was not found.")
            cur.execute("SELECT COUNT(*) FROM chk_members")
            total = cur.fetchone()[0]
            conn.commit()
            return {"ok": True, "member_count": total}
    def remove(data):
        if email not in data["members"]:
            raise ValueError("This member was not found.")
        del data["members"][email]
        return {"ok": True, "member_count": len(data["members"])}
    return data_update(remove)


def store_admin_add(email, added_by):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("SELECT pg_advisory_xact_lock(424242)")
            cur.execute("SELECT 1 FROM chk_admins WHERE email=%s", (email,))
            if cur.fetchone():
                raise ValueError("This Gmail is already an Admin.")
            cur.execute("SELECT COUNT(*) FROM chk_admins")
            count = cur.fetchone()[0]
            cur.execute("SELECT value FROM chk_meta WHERE key='admin_limit'")
            row = cur.fetchone()
            limit = int(row[0]) if row else DEFAULT_ADMIN_LIMIT
            if 2 + count >= limit:
                raise ValueError("The Admin limit is full. A Main Admin can "
                                 "increase the limit first.")
            cur.execute("INSERT INTO chk_admins VALUES (%s,%s,%s)",
                        (email, int(time.time()), added_by))
            cur.execute("DELETE FROM chk_members WHERE email=%s", (email,))
            conn.commit()
            return {"ok": True, "admin_count": 3 + count,
                    "admin_limit": limit}
    def add_admin(data):
        if email in data["admins"]:
            raise ValueError("This Gmail is already an Admin.")
        if 2 + len(data["admins"]) >= data["admin_limit"]:
            raise ValueError("The Admin limit is full. A Main Admin can "
                             "increase the limit first.")
        data["admins"][email] = {"added": int(time.time()),
                                 "added_by": added_by}
        data["members"].pop(email, None)
        return {"ok": True, "admin_count": 2 + len(data["admins"]),
                "admin_limit": data["admin_limit"]}
    return data_update(add_admin)


def store_admin_remove(email):
    _session_cache_clear()
    if DATABASE_URL:
        with _Db() as conn, conn.cursor() as cur:
            cur.execute("DELETE FROM chk_admins WHERE email=%s", (email,))
            if not cur.rowcount:
                raise ValueError("This Admin was not found.")
            cur.execute("SELECT COUNT(*) FROM chk_admins")
            count = cur.fetchone()[0]
            conn.commit()
            return {"ok": True, "admin_count": 2 + count}
    def remove_admin(data):
        if email not in data["admins"]:
            raise ValueError("This Admin was not found.")
        del data["admins"][email]
        return {"ok": True, "admin_count": 2 + len(data["admins"])}
    return data_update(remove_admin)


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

    def __init__(self, capacity, wait_seconds):
        self.capacity = max(1, capacity)
        self.wait_seconds = max(0, wait_seconds)
        self._active = 0
        self._queue = collections.deque()
        self._cond = threading.Condition()

    def acquire(self, client_gone=None):
        ticket = object()
        deadline = time.time() + self.wait_seconds
        with self._cond:
            self._queue.append(ticket)
            try:
                while True:
                    if (self._queue[0] is ticket
                            and self._active < self.capacity):
                        self._queue.popleft()
                        self._active += 1
                        self._cond.notify_all()
                        return True
                    remaining = deadline - time.time()
                    if remaining <= 0:
                        return False
                    self._cond.wait(timeout=min(5.0, remaining))
                    if client_gone is not None and client_gone():
                        return False
            finally:
                try:
                    self._queue.remove(ticket)
                except ValueError:
                    pass
                self._cond.notify_all()

    def release(self):
        with self._cond:
            self._active = max(0, self._active - 1)
            self._cond.notify_all()

    def stats(self):
        with self._cond:
            return {"active": self._active, "waiting": len(self._queue),
                    "capacity": self.capacity}


_download_gate = FairDownloadGate(
    _env_int("CHK_DOWNLOAD_CONCURRENCY", 128),
    _env_int("CHK_DOWNLOAD_WAIT_SECONDS", 7200))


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
    if role == "member":
        if not member_active(row):
            info["code"] = "expired"
            return False, ("Your plan has expired. Please contact us on WhatsApp "
                           "to renew."), info
        if row.get("device_jti") and row["device_jti"] != jti:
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
                "noplaylist": True, "socket_timeout": 20,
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
            _extract_cache.move_to_end(url)
            while len(_extract_cache) > 512:
                _extract_cache.popitem(last=False)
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


_resolver_cache = collections.OrderedDict()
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
        _resolver_cache.move_to_end(url)
        while len(_resolver_cache) > 1024:
            _resolver_cache.popitem(last=False)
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
    server_version = "CHK"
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
                         "object-src 'none'; frame-ancestors 'self' chrome-extension:; "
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
                # Health/version/google-config are tiny + cacheable;
                # rate-limiting them only breaks load balancers and
                # millions of clients polling for silent updates.
                if path not in ("/api/health", "/api/version",
                                "/api/google-config"):
                    bucket = "download" if path == "/api/download" else (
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
        full = os.path.join(ROOT, filename)
        try:
            mtime = os.path.getmtime(full)
        except OSError:
            return self.send_json({"error": "Not found."}, 404)
        cached = _static_cache.get(filename)
        if not cached or cached[0] != mtime:
            with open(full, "rb") as fh:
                raw = fh.read()
            etag = '"' + hashlib.sha256(raw).hexdigest()[:16] + '"'
            cached = (mtime, raw, gzip.compress(raw, 6), etag)
            _static_cache[filename] = cached
        etag = cached[3]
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
            return self.send_json(
                {"ok": True, "app": "CHK",
                 "permanent_storage": bool(DATABASE_URL),
                 "google_configured": bool(GOOGLE_CLIENT_ID),
                 "downloads": _download_gate.stats()},
                extra={"Cache-Control": "public, max-age=2"})
        if path == "/api/version" and method == "GET":
            return self.send_json({"build": build_id()},
                                  extra={"Cache-Control": "public, max-age=10"})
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
            return self.admin_api(path, payload, info, query)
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
            store_bind_device(email, payload["jti"])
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
            store_revoke(payload.get("jti", ""), payload.get("email", ""))
        self.send_json({"ok": True})

    def auth_check(self):
        payload = self.bearer_payload()
        ok, message, info = session_state(payload)
        if not ok:
            return self.send_session_error(message, info)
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
    def admin_api(self, path, payload, info, query=None):
        method = self.command
        query = query or {}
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
                str(body.get("note") or "")[:200]))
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
        if path == "/api/admin/admins" and method == "POST":
            body = self.read_json()
            email = str(body.get("email") or "").strip().lower()
            if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
                raise ValueError("Please enter a valid Gmail address.")
            if is_main_admin(email):
                raise ValueError("This Gmail is already a Main Admin.")
            return self.send_json(store_admin_add(
                email, info["email"] or "Admin"))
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
        for key, value in (extra or {}).items():
            self.send_header(key, str(value))
        self.security_headers()
        self.end_headers()

    def pipe_stream(self, source, chunk=1 << 20):
        sent = 0
        read = getattr(source, "read1", None) or source.read
        while True:
            data = read(chunk)
            if not data:
                break
            self.wfile.write(data)
            sent += len(data)
        return sent

    def stream_url(self, url, headers, filename, content_type,
                   height=None, known_length=None, resume_from=0):
        """Stream a media URL at full speed.

        Many platform CDNs throttle a single connection, so for files
        >= 8MB this fetches 4MB ranges on 4 parallel connections and
        writes them in order with bounded memory (pause still holds
        the stream: workers block when the write side is paused;
        cancel/disconnect stops the workers). If the CDN ignores
        Range, it falls back to a plain single stream."""
        range_size = 4 << 20
        resume_from = max(0, int(resume_from or 0))
        first_headers = dict(headers or {})
        first_headers["Range"] = "bytes=%d-%d" % (
            resume_from, resume_from + range_size - 1)
        resp = open_public(url, headers=first_headers, timeout=60)
        total = None
        if getattr(resp, "status", 200) == 206:
            match = re.search(r"/(\d+)\s*$",
                              resp.headers.get("Content-Range") or "")
            if match:
                total = int(match.group(1))
        if resume_from and (not total or resume_from >= total):
            resp.close()
            raise ValueError("resume not possible")
        if not total or total - resume_from < (8 << 20):
            # Single stream, but with an auto-resume watchdog: if the
            # upstream stalls or drops, re-request the remaining
            # bytes by Range from the exact byte reached, within
            # ~3 seconds, repeatedly (backoff capped at 3s).
            sent = 0
            current = resp
            self.stream_response(
                filename, content_type,
                (total - resume_from) if total else known_length,
                height=height,
                extra={"X-CHK-Resume": resume_from,
                       "X-CHK-Total": total or ""})
            attempt = 0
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
                        sent += len(data)
                    if not total or resume_from + sent >= total:
                        current.close()
                        return
                    raise ConnectionError("upstream ended early")
                except (BrokenPipeError, ConnectionResetError):
                    current.close()
                    raise
                except Exception:
                    current.close()
                    if not total or attempt >= 60:
                        raise
                    attempt += 1
                    time.sleep(min(3.0, 0.4 * attempt))
                    ranged = dict(headers or {})
                    ranged["Range"] = "bytes=%d-" % (resume_from + sent)
                    current = open_public(url, headers=ranged, timeout=30)
                    if getattr(current, "status", 200) != 206:
                        current.close()
                        raise ValueError("resume not possible")
        ranges = [(start, min(start + range_size, total) - 1)
                  for start in range(resume_from, total, range_size)]
        results = {}
        cond = threading.Condition()
        stop = threading.Event()
        slots = threading.Semaphore(6)  # bounded buffered ranges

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
                        time.sleep(min(3.0, 0.4 * (attempt + 1)))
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

        workers = []
        for index, (start, end) in enumerate(ranges):
            if index and index % 4 == 0:
                pass
            thread = threading.Thread(target=fetch,
                                      args=(index, start, end),
                                      daemon=True)
            workers.append(thread)
        # Start in waves so a 400-video batch does not open thousands
        # of upstream connections at once: 4 fetchers per download.
        gate = threading.Semaphore(4)
        gated = []
        for index, (start, end) in enumerate(ranges):
            def run(i=index, a=start, b=end):
                with gate:
                    fetch(i, a, b)
            gated.append(threading.Thread(target=run, daemon=True))
        for thread in gated:
            thread.start()
        self.stream_response(filename, content_type, total - resume_from,
                             height=height,
                             extra={"X-CHK-Resume": resume_from,
                                    "X-CHK-Total": total})
        try:
            for index in range(len(ranges)):
                with cond:
                    while index not in results:
                        cond.wait(30)
                    data = results.pop(index)
                if isinstance(data, Exception):
                    raise data
                self.wfile.write(data)
                if index:
                    slots.release()
        except Exception:
            stop.set()
            raise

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
        # Accepted immediately; streams when this instance has a free
        # slot, in fair arrival order. Only a wait beyond the (long,
        # env-tunable) limit or a disconnected client gives up.
        if not _download_gate.acquire(client_gone=self._client_gone):
            return self.send_json(
                {"error": "The server is busy. Please try again in a moment."},
                503, {"Retry-After": "15"})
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
            _download_gate.release()

    def _tiktok_fallback(self, body, url, kind):
        data = tikwm_resolve(url)
        # Fast path: never wait on a yt-dlp extraction just for the
        # title/height — the resolver already returns both. Use a
        # cached extraction only if one is already there.
        with _extract_lock:
            hit = _extract_cache.get(url)
        info = hit[1] if hit else {}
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
                if clip.get("duration"):
                    # A clip must never silently become the full video.
                    raise
                # Processing failed: plain download beats no download.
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
        # Direct media file link: stream it straight through.
        direct_ext = re.search(r"\.(mp4|webm|mov|mkv|mp3|m4a|jpg|jpeg|png|webp|gif)(\?|$)",
                               url, re.I)
        clip_req = bool((body.get("clip") or {}).get("duration"))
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
            self.stream_url(url, None, safe_filename("CHK Download", ext),
                            ctype,
                            resume_from=body.get("resume_from") or 0)
            return
        if is_tiktok_url(url) and kind in (
                "video", "original", "audio", "photo", "thumbnail",
                "profile"):
            try:
                return self._tiktok_fallback(body, url, kind)
            except Exception:
                if getattr(self, "_response_started", False):
                    raise
                # Resolver unavailable: fall through to yt-dlp below.
        if direct_ext and clip_req and kind in ("video", "original"):
            fmt = {"url": url, "ext": direct_ext.group(1).lower(),
                   "height": 0}
            return self.stream_video(fmt, None, "CHK Download", body, {})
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
        args = ["-thread_queue_size", "4096", "-reconnect", "1",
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
                ext = fmt.get("ext") or "mp4"
                try:
                    self.stream_url(fmt["url"], headers,
                                    safe_filename(title, ext), "video/mp4",
                                    height=fmt.get("height"),
                                    resume_from=body.get("resume_from") or 0)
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
            cmd += self._ffmpeg_input_args(video_fmt)
            audio_index = None
            if audio_fmt:
                cmd += self._ffmpeg_input_args(audio_fmt)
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
            if clip.get("start"):
                cmd += ["-ss", str(float(clip["start"]))]
            if clip.get("duration"):
                cmd += ["-t", str(float(clip["duration"]))]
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
            if clip.get("duration") and (reencode or output_format == "webm"):
                # Trim audio to the exact part length (AAC priming would
                # otherwise make every part ~0.2s longer than asked).
                cmd += ["-af", "atrim=0:%s,asetpts=PTS-STARTPTS"
                        % float(clip["duration"])]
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
            cmd += ["-max_muxing_queue_size", "8192",
                    "-map_metadata", "-1", "-map_chapters", "-1", "pipe:1"]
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
            first = proc.stdout.read1(65536)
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


class ScaleHTTPServer(ThreadingHTTPServer):
    """Bounded threads + deep listen backlog.

    Default request_queue_size=5 drops connection bursts (clients see
    multi-second stalls); unbounded threads let a login storm exhaust
    memory. Here: backlog 4096, at most CHK_MAX_THREADS (default 1024)
    concurrent requests, clean 503 + Retry-After beyond that instead
    of a crash. Downloads have their own fair FIFO gate."""
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = _env_int("CHK_LISTEN_BACKLOG", 4096)
    _slots = threading.BoundedSemaphore(
        max(16, _env_int("CHK_MAX_THREADS", 1024)))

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
