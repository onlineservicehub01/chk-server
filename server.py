#!/usr/bin/env python3
"""CHK Server FAST - CHK app + /api/info + /api/download + /api/collect (yt-dlp).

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
import gzip, hashlib, ipaddress, json, os, re, socket, subprocess, threading, time
import urllib.request, urllib.error
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "8080"))
ADMIN_EMAIL = os.environ.get("ADMIN_EMAIL", "")  # set in Render env, never in code/repo

try:
    import yt_dlp
except Exception:  # pragma: no cover
    yt_dlp = None

_cache = {}            # url -> (ts, full yt-dlp dict)
_cache_lock = threading.Lock()
_inflight = {}         # url -> threading.Event (singleflight)
_app_cache = {}        # path -> (mtime, raw, gzipped)


def valid_url(u):
    try:
        p = urlparse(u)
        if p.scheme not in ("http", "https") or not p.hostname:
            return False
        host = p.hostname.lower()
        if host == "localhost" or host.endswith(".local"):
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
            raise RuntimeError(str(last)[-500:] if last else "Could not read this link")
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


def classify_link(url, entry=None):
    """videos / photos / posts classification for LINK COLLECTER."""
    u=(url or "").lower(); e=entry or {}
    ext=str(e.get("ext") or "").lower()
    if ext in ("jpg","jpeg","png","webp","gif","avif") or re.search(r"\.(jpg|jpeg|png|webp|gif|avif)(\?|$)",u):
        return "photos"
    if re.search(r"/photo/|/photos/|/p/[^/]+/?(\?|$)",u) and "instagram.com" in u:
        return "photos"
    if "/photo/" in u or "/photos/" in u or "photo.php" in u:
        return "photos"
    if e.get("duration") is not None or ext in ("mp4","webm","mov","mkv"):
        return "videos"
    if re.search(r"(/video/|/videos/|/reel/|/reels/|/shorts/|/watch|youtu\.be/|/clip/|/live/)",u):
        return "videos"
    return "posts"

def collect_account(url, limit=500):
    """Any social account/page link -> separate videos/photos/posts lists.
    yt-dlp flat extraction first (YouTube/TikTok/etc playlists & channels);
    HTML href scrape fallback for pages yt-dlp cannot list."""
    limit=max(1,min(int(limit or 500),2000))
    items={"videos":[],"photos":[],"posts":[]}; seen=set(); title=""
    def add(link, entry=None):
        if not link: return
        link=str(link).strip()
        if link.startswith("//"): link="https:"+link
        if not link.startswith("http"): return
        # skip assets/nav noise in scrape mode
        if re.search(r"\.(css|js|ico|svg|woff2?)(\?|$)",link.lower()): return
        if re.search(r"(favicon|/icons?/|logo)",link.lower()): return
        if link in seen or sum(len(v) for v in items.values())>=limit: return
        seen.add(link)
        kind=classify_link(link,entry)
        items[kind].append({"url":link,"title":(entry or {}).get("title") or "",
                            "thumbnail":(entry or {}).get("thumbnail") or ""})
    if yt_dlp is not None:
        try:
            opts={"quiet":True,"no_warnings":True,"skip_download":True,
                  "extract_flat":"in_playlist","playlistend":limit,
                  "socket_timeout":25,"retries":2,"extractor_retries":1,
                  "ignoreerrors":True}
            with yt_dlp.YoutubeDL(opts) as ydl:
                d=ydl.extract_info(url,download=False)
            if d:
                title=d.get("title") or d.get("uploader") or d.get("channel") or ""
                entries=d.get("entries")
                if entries:
                    for e in entries:
                        if not e: continue
                        link=e.get("webpage_url") or e.get("url") or e.get("original_url")
                        # flat youtube entries may be bare ids
                        if link and not str(link).startswith("http") and e.get("ie_key")=="Youtube":
                            link="https://www.youtube.com/watch?v="+str(link)
                        add(link,e)
                elif d.get("webpage_url") or d.get("url"):
                    add(d.get("webpage_url") or url,d)
        except Exception:
            pass
    if not any(items.values()):
        # Fallback: fetch page HTML and classify its links
        try:
            req=urllib.request.Request(url,headers={"User-Agent":"Mozilla/5.0"})
            with urllib.request.urlopen(req,timeout=25) as r:
                html=r.read(3000000).decode("utf-8","ignore")
            m=re.search(r"<title[^>]*>(.*?)</title>",html,re.I|re.S)
            if m: title=re.sub(r"\s+"," ",m.group(1)).strip()[:120]
            base=urlparse(url)
            for href in re.findall(r'href=["\']([^"\']+)["\']',html):
                if href.startswith("/"):
                    href=f"{base.scheme}://{base.netloc}{href}"
                href=href.replace("&amp;","&").split("#")[0]
                # only content-looking links, not site navigation
                if classify_link(href)!="posts" or re.search(r"/(posts?|status|p)/",href):
                    add(href)
        except Exception as e:
            raise RuntimeError(str(e)[-300:])
    return {"ok":True,"account":title,"source":url,
            "counts":{k:len(v) for k,v in items.items()},
            "videos":items["videos"],"photos":items["photos"],"posts":items["posts"]}


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "CHK/5.1"

    def log_message(self, *a):
        pass

    def setup(self):
        super().setup()
        try:
            self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except Exception:
            pass

    def cors(self):
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, HEAD, OPTIONS")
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
        req = urllib.request.Request(src, headers={
            "User-Agent": headers.get("User-Agent", "Mozilla/5.0"),
            **({"Range": self.headers["Range"]} if self.headers.get("Range") else {}),
        })
        with urllib.request.urlopen(req, timeout=30) as r:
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
                self.send_json({"error": str(last)[-500:] if last else "Download failed"}, 502)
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

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        p = urlparse(self.path)
        qs = parse_qs(p.query)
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
            if p.path == "/api/info":
                url = (qs.get("url") or [""])[0]
                if not valid_url(url):
                    self.send_json({"error": "Invalid link"}, 400); return
                self.send_json(public_info(get_full(url))); return
            if p.path == "/api/collect":
                url = (qs.get("url") or [""])[0]
                if not valid_url(url):
                    self.send_json({"error": "Invalid link"}, 400); return
                self.send_json(collect_account(url,(qs.get("limit") or ["500"])[0])); return
            if p.path == "/api/download":
                url = (qs.get("url") or [""])[0]
                q = (qs.get("q") or [""])[0]
                kind = (qs.get("kind") or ["video"])[0]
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
            self.send_json({"error": "Not found"}, 404)
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as e:
            try:
                self.send_json({"error": str(e)[-500:]}, 502)
            except Exception:
                pass


if __name__ == "__main__":
    print(f"CHK Server FAST on port {PORT}", flush=True)
    srv = ThreadingHTTPServer(("0.0.0.0", PORT), H)
    srv.daemon_threads = True
    srv.request_queue_size = 128
    srv.serve_forever()
