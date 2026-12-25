#!/usr/bin/env python3
"""CHK Server - permanent backend for CHK app.
Serves CHK app + /api/info + /api/download using yt-dlp engine.
No extra dependencies except yt-dlp (requirements.txt)."""
import json, os, re, subprocess, sys, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote
import ipaddress, socket

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "8080"))
YTDLP = os.environ.get("YTDLP", sys.executable + " -m yt_dlp")
_cache = {}
_lock = threading.Lock()

def ytdlp_cmd():
    return YTDLP.split()

def valid_url(u):
    try:
        p = urlparse(u)
        if p.scheme not in ("http", "https") or not p.hostname:
            return False
        host = p.hostname.lower()
        if host in ("localhost",) or host.endswith(".local"):
            return False
        try:
            ip = ipaddress.ip_address(host)
            if ip.is_private or ip.is_loopback or ip.is_link_local:
                return False
        except ValueError:
            pass
        return True
    except Exception:
        return False

def get_info(url):
    now = time.time()
    with _lock:
        c = _cache.get(url)
        if c and now - c[0] < 1800:
            return c[1]
    cmd = ytdlp_cmd() + ["-J", "--no-playlist", "--no-warnings", url]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        raise RuntimeError((r.stderr or "Could not read this link")[-500:])
    d = json.loads(r.stdout)
    info = {
        "title": d.get("title") or "CHK Video",
        "description": d.get("description") or "",
        "author": d.get("uploader") or d.get("channel") or "",
        "thumbnail": d.get("thumbnail") or "",
        "duration": d.get("duration"),
        "extractor": d.get("extractor_key") or "",
    }
    with _lock:
        _cache[url] = (now, info)
    return info

def fmt_for(q, kind):
    if kind == "audio":
        return "bestaudio[ext=m4a]/bestaudio/best"
    if q and q.isdigit():
        h = int(q)
        return (f"bv*[height<={h}][ext=mp4][vcodec^=avc1][protocol=https]+ba[ext=m4a]/"
                f"bv*[height<={h}][ext=mp4][protocol=https]+ba[ext=m4a]/"
                f"bv*[height<={h}]+ba/b[height<={h}]/bv*+ba/b")
    return "bv*[ext=mp4][vcodec^=avc1][protocol=https]+ba[ext=m4a]/bv*[ext=mp4][protocol=https]+ba[ext=m4a]/bv*+ba/b"

def ffmpeg_args():
    try:
        import imageio_ffmpeg
        return ["--ffmpeg-location", imageio_ffmpeg.get_ffmpeg_exe()]
    except Exception:
        return []

class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass
    def cors(self):
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "*")
        self.send_header("Access-Control-Expose-Headers", "Content-Length, Content-Disposition")
    def do_OPTIONS(self):
        self.send_response(204); self.cors(); self.end_headers()
    def send_json(self, obj, code=200):
        b = json.dumps(obj).encode()
        self.send_response(code); self.cors()
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b))); self.end_headers()
        self.wfile.write(b)
    def do_GET(self):
        p = urlparse(self.path)
        qs = parse_qs(p.query)
        try:
            if p.path in ("/", "/index.html", "/CHK-App.html", "/CHK-Biggest-Version.html"):
                fp = os.path.join(ROOT, "CHK-App.html")
                data = open(fp, "rb").read()
                self.send_response(200); self.cors()
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(data))); self.end_headers()
                self.wfile.write(data); return
            if p.path == "/api/health":
                self.send_json({"ok": True, "app": "CHK Server", "engine": "yt-dlp"}); return
            if p.path == "/api/info":
                url = (qs.get("url") or [""])[0]
                if not valid_url(url):
                    self.send_json({"error": "Invalid link"}, 400); return
                self.send_json(get_info(url)); return
            if p.path == "/api/download":
                url = (qs.get("url") or [""])[0]
                q = (qs.get("q") or [""])[0]
                kind = (qs.get("kind") or ["video"])[0]
                if not valid_url(url):
                    self.send_json({"error": "Invalid link"}, 400); return
                try:
                    info = get_info(url)
                    title = re.sub(r'[\\/:*?"<>|]+', " ", info["title"]).strip()[:80] or "CHK-Video"
                except Exception:
                    title = "CHK-Video"
                ext = "m4a" if kind == "audio" else "mp4"
                import tempfile, glob
                with tempfile.TemporaryDirectory() as td:
                    out = os.path.join(td, "file.%(ext)s")
                    cmd = ytdlp_cmd() + ["--no-playlist", "--no-warnings"] + ffmpeg_args() + [
                        "--retries", "10", "--fragment-retries", "10", "-f", fmt_for(q, kind), "--merge-output-format", "mp4",
                        "-o", out, url]
                    r = None
                    for attempt, client in enumerate(["visionos", "android_vr", "ios", "tv", "web"]):
                        c2 = cmd[:-1] + ["--extractor-args",
                                         f"youtube:player_client={client}"] + cmd[-1:]
                        r = subprocess.run(c2, capture_output=True, text=True, timeout=1800)
                        if r.returncode == 0:
                            break
                        for f in glob.glob(os.path.join(td, "file.*")):
                            try: os.remove(f)
                            except Exception: pass
                    files = [f for f in glob.glob(os.path.join(td, "file.*"))
                             if not f.endswith((".part", ".ytdl"))]
                    if r.returncode != 0 or not files:
                        self.send_json({"error": (r.stderr or "Download failed")[-500:]}, 502); return
                    fp = max(files, key=os.path.getsize)
                    size = os.path.getsize(fp)
                    self.send_response(200); self.cors()
                    self.send_header("Content-Type", "audio/mp4" if kind == "audio" else "video/mp4")
                    self.send_header("Content-Length", str(size))
                    ascii_title = title.encode("ascii", "ignore").decode().strip() or "CHK-Video"
                    self.send_header("Content-Disposition",
                                     f'attachment; filename="{ascii_title}.{ext}"; filename*=UTF-8\'\'{quote(title)}.{ext}')
                    self.end_headers()
                    with open(fp, "rb") as fh:
                        while True:
                            chunk = fh.read(262144)
                            if not chunk:
                                break
                            self.wfile.write(chunk)
                    return
            self.send_json({"error": "Not found"}, 404)
        except Exception as e:
            try:
                self.send_json({"error": str(e)[-500:]}, 502)
            except Exception:
                pass

if __name__ == "__main__":
    print(f"CHK Server on port {PORT}")
    ThreadingHTTPServer(("0.0.0.0", PORT), H).serve_forever()
