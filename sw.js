/* CHK service worker: installable PWA + auto-update.
   HTML/version/API always network-first so updates reach users;
   icons/manifest cached for install/offline shell. */
const CACHE = "chk-shell-v1";
const SHELL = ["/manifest.webmanifest", "/icon-192.png", "/icon-512.png",
               "/icon-maskable-512.png", "/apple-touch-icon.png"];
self.addEventListener("install", (e) => {
  e.waitUntil(caches.open(CACHE).then((c) => c.addAll(SHELL)).then(() => self.skipWaiting()));
});
self.addEventListener("activate", (e) => {
  e.waitUntil(caches.keys()
    .then((keys) => Promise.all(keys.filter((k) => k !== CACHE).map((k) => caches.delete(k))))
    .then(() => self.clients.claim()));
});
self.addEventListener("fetch", (e) => {
  const url = new URL(e.request.url);
  if (e.request.method !== "GET") return;
  // Never cache API/download/info/version: always live network.
  if (url.pathname.startsWith("/api/")) return;
  // Page/app HTML: network-first (fresh update), cache fallback offline.
  if (e.request.mode === "navigate" || url.pathname === "/" ||
      url.pathname.endsWith(".html")) {
    e.respondWith(fetch(e.request).then((r) => {
      const copy = r.clone();
      caches.open(CACHE).then((c) => c.put("/", copy));
      return r;
    }).catch(() => caches.match("/")));
    return;
  }
  // Static shell assets: cache-first.
  e.respondWith(caches.match(e.request).then((hit) => hit || fetch(e.request)));
});
