const CACHE = "chk-shell-ms-downloader-v112";
// NOTE: cache cleanup only deletes old shell caches; localStorage
// (settings, profiles, Google connection) is never touched by updates.
const SHELL = ["/", "/manifest.webmanifest", "/icon-192.png", "/icon-512.png",
  "/icon-maskable-512.png", "/apple-touch-icon.png", "/chk-logo.png"];
self.addEventListener("install", e => {
  // Silent auto-update: activate immediately, no update button/banner.
  self.skipWaiting();
  e.waitUntil(caches.open(CACHE).then(c =>
    // Fail-open per file: one missing shell file must never kill
    // SW install (that also breaks Chrome "Install app").
    Promise.all(SHELL.map(u => c.add(u).catch(() => {})))));
});
self.addEventListener("message", e => {
  if (e.data && e.data.type === "SKIP_WAITING") self.skipWaiting();
});
self.addEventListener("activate", e => {
  e.waitUntil(caches.keys().then(keys =>
    Promise.all(keys.filter(k => k !== CACHE).map(k => caches.delete(k)))
  ).then(() => self.clients.claim()));
});
self.addEventListener("fetch", e => {
  const url = new URL(e.request.url);
  if (e.request.method !== "GET" || url.pathname.startsWith("/api/")) return;
  if (e.request.mode === "navigate" || url.pathname === "/" || url.pathname === "/index.html") {
    e.respondWith(fetch(e.request).then(r => {
      const copy = r.clone();
      caches.open(CACHE).then(c => c.put("/", copy));
      return r;
    }).catch(() => caches.match("/")));
    return;
  }
  e.respondWith(caches.match(e.request).then(hit => hit || fetch(e.request).then(r => {
    const copy = r.clone();
    caches.open(CACHE).then(c => c.put(e.request, copy));
    return r;
  })));
});
