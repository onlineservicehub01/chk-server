const CACHE = "chk-shell-ms-downloader-v158";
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
    Promise.all(SHELL.map(u => fetch(u + (u === "/" ? "?v=120" : ""),
      {cache: "no-store"}).then(r => r.ok ? c.put(u, r) : null)
      .catch(() => {})))));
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
    // Cache-bust + no-store: a stale index (old picker / old
    // duplicate logic) must never survive a deploy.
    e.respondWith(fetch("/?v=120&t=" + Date.now(), {cache: "no-store"}).then(r => {
      const copy = r.clone();
      caches.open(CACHE).then(c => c.put("/", copy));
      return r;
    }).catch(() => caches.match("/")));
    return;
  }
  if (url.pathname === "/manifest.webmanifest" || url.pathname === "/sw.js") {
    e.respondWith(fetch(e.request, {cache: "no-store"})
      .catch(() => caches.match(e.request)));
    return;
  }
  e.respondWith(caches.match(e.request).then(hit => hit || fetch(e.request).then(r => {
    const copy = r.clone();
    caches.open(CACHE).then(c => c.put(e.request, copy));
    return r;
  })));
});

/* ---------------- MS BACKGROUND DOWNLOAD (service worker) ----
   Background Fetch complete honay par: file Library
   (IndexedDB, per-Gmail owner) mein save + folder save ke liye
   pending queue; app khultay hi page folder mein save karta
   hai (ijazat na ho to Retry Save). Complete/fail notification
   jahan ijazat ho. Cancel ki hui download kabhi save nahi. */
function bgDbOpen(name,stores){
 return new Promise((resolve,reject)=>{
  const r=indexedDB.open(name,1);
  r.onupgradeneeded=()=>{const db=r.result;
   for(const s of stores)
    if(!db.objectStoreNames.contains(s))
     db.createObjectStore(s,{keyPath:"id"})};
  r.onsuccess=()=>resolve(r.result);
  r.onerror=()=>reject(r.error)})}
function bgIdbReq(req){return new Promise((resolve,reject)=>{
 req.onsuccess=()=>resolve(req.result);
 req.onerror=()=>reject(req.error)})}
async function bgMetaGet(id){
 try{const db=await bgDbOpen("ms-background",["meta","pending"]);
  return await bgIdbReq(db.transaction("meta")
   .objectStore("meta").get(id))||null}catch(e){return null}}
async function bgMetaPut(meta){
 const db=await bgDbOpen("ms-background",["meta","pending"]);
 return bgIdbReq(db.transaction("meta","readwrite")
  .objectStore("meta").put(meta))}
async function bgPendingPut(rec){
 const db=await bgDbOpen("ms-background",["meta","pending"]);
 return bgIdbReq(db.transaction("pending","readwrite")
  .objectStore("pending").put(rec))}
function bgFileNameFrom(resp){
 const disp=resp.headers.get("Content-Disposition")||"";
 const m=disp.match(/filename\*=UTF-8''([^;]+)/);
 if(m){try{return decodeURIComponent(m[1])}catch(e){}}
 const m2=disp.match(/filename="?([^";]+)"?/);
 return m2?m2[1]:"MS DOWNLOADER Download.mp4"}
function bgTypeOf(mime,name,kind){
 mime=String(mime||"").toLowerCase();
 name=String(name||"").toLowerCase();
 if(kind==="photo"||kind==="thumbnail"||kind==="profilePic"||
    mime.startsWith("image/")||
    /\.(jpg|jpeg|png|webp|gif|bmp|avif)$/.test(name))
  return "photo";
 if(kind==="audio"||mime.startsWith("audio/")||
    /\.(mp3|m4a|aac|wav|ogg|opus)$/.test(name))return "audio";
 return "video"}
async function bgFixStreamedMp4(resp,blob){
 /* Server processed MP4 body offset 48 se stream karta hai;
    48-byte prefix header mein aata hai. Foreground jaisa hi
    fix: header jodo, mdat size sahi karo, moov na ho to fail
    (page foreground retry karega, adhoori file save nahi). */
 if(resp.headers.get("X-CHK-Streamed-MP4")!=="1")return blob;
 const hdrB64=resp.headers.get("X-CHK-MP4-Header")||"";
 const hdr=Uint8Array.from(atob(hdrB64),c=>c.charCodeAt(0));
 if(hdr.length!==48)throw new Error("fixup");
 const all=new Uint8Array(await blob.arrayBuffer());
 const bodyLen=all.length;let moovSize=0;
 const scanFrom=Math.max(0,bodyLen-(4<<20));
 for(let i=bodyLen-8;i>=scanFrom;i--){
  if(all[i+4]===0x6d&&all[i+5]===0x6f&&all[i+6]===0x6f&&
     all[i+7]===0x76){
   const sz=((all[i]<<24)|(all[i+1]<<16)|(all[i+2]<<8)|
    all[i+3])>>>0;
   if(sz>=8&&i+sz===bodyLen){moovSize=sz;break}}}
 if(!moovSize)throw new Error("fixup");
 const mdatSize=bodyLen-moovSize+8;
 hdr[40]=(mdatSize>>>24)&255;hdr[41]=(mdatSize>>>16)&255;
 hdr[42]=(mdatSize>>>8)&255;hdr[43]=mdatSize&255;
 return new Blob([hdr,all],{type:blob.type||"video/mp4"})}
async function bgSaveLibrary(meta,blob,filename){
 if(!meta.librarySave)return false;
 try{
  const db=await bgDbOpen("ms-offline-library",
   ["items","folders","play"]);
  const items=await bgIdbReq(db.transaction("items")
   .objectStore("items").getAll())||[];
  const norm=s=>String(s||"").toLowerCase()
   .replace(/\s+/g," ").trim();
  const dup=items.find(i=>i.owner===meta.owner&&
   i.size===blob.size&&norm(i.name)===norm(filename)&&
   (!meta.url||i.sourceUrl===meta.url));
  if(dup)return true;
  const item={id:"lib"+Date.now().toString(36)+
    Math.random().toString(36).slice(2,9),
   owner:meta.owner,name:filename,title:meta.title||filename,
   platform:"",profileFolder:meta.profileName||"",
   folderId:"",type:bgTypeOf(blob.type,filename,meta.kind),
   mime:blob.type||"",size:blob.size,createdAt:Date.now(),
   duration:0,favorite:false,pinned:false,
   sourceUrl:meta.url||"",savedMode:"background",
   savedPath:"",fileName:filename,fileDirHandle:null,blob};
  await bgIdbReq(db.transaction("items","readwrite")
   .objectStore("items").put(item));
  return true;
 }catch(e){return false}}
async function bgNotifySW(title,body){
 try{
  if(typeof Notification!=="undefined"&&
     Notification.permission!=="granted")return;
  await self.registration.showNotification(title,
   {body:body||"",icon:"/icon-192.png",badge:"/icon-192.png",
    tag:"ms-downloader-download"});
 }catch(e){}}
async function bgTellClients(msg){
 try{const clients=await self.clients.matchAll(
   {type:"window",includeUncontrolled:true});
  clients.forEach(c=>c.postMessage(msg))}catch(e){}}
self.addEventListener("backgroundfetchsuccess",e=>{
 e.waitUntil((async()=>{
  const id=e.registration.id;
  const meta=await bgMetaGet(id);
  if(meta&&(meta.status==="canceled"||meta.status==="paused"))
   return;
  try{
   const records=await e.registration.matchAll();
   if(!records.length)throw new Error("empty");
   const resp=await records[0].responseReady;
   if(!resp.ok){
    let msg="Download failed";
    try{const d=await resp.clone().json();
     if(d&&d.error)msg=d.error}catch(x){}
    throw new Error(msg)}
   const filename=bgFileNameFrom(resp);
   let blob=await resp.blob();
   blob=await bgFixStreamedMp4(resp,blob);
   const m=meta||{id,owner:"",url:"",kind:"video",
    profileName:"",title:filename,librarySave:true};
   const libSaved=await bgSaveLibrary(m,blob,filename);
   await bgPendingPut({id,owner:m.owner||"",url:m.url||"",
    kind:m.kind||"video",profileName:m.profileName||"",
    title:m.title||"",author:m.author||"",
    description:m.description||"",thumbnail:m.thumbnail||"",
    seq:m.seq||0,clip:m.clip||null,docId:m.docId||"",
    docName:m.docName||"",docMime:m.docMime||"",
    profileLinks:m.profileLinks||null,filename,blob,
    libSaved,createdAt:Date.now()});
   if(meta){meta.status="complete";meta.filename=filename;
    await bgMetaPut(meta)}
   await bgNotifySW("MS DOWNLOADER — Download complete ✔",
    m.title||filename);
   await bgTellClients({type:"ms-bg-complete",id});
  }catch(err){
   const fixupFailed=err&&err.message==="fixup";
   if(meta){meta.status="failed";meta.fixupFailed=fixupFailed;
    meta.error=fixupFailed
     ?"Background file mukammal nahi bani — dobara try karein."
     :(err.message||"Download failed");
    await bgMetaPut(meta)}
   await bgNotifySW("MS DOWNLOADER — Download failed ✖",
    (meta&&meta.title)||"");
   await bgTellClients({type:"ms-bg-failed",id,
    error:err.message||""});
  }
 })())});
self.addEventListener("backgroundfetchfail",e=>{
 e.waitUntil((async()=>{
  const id=e.registration.id;
  const meta=await bgMetaGet(id);
  if(meta&&(meta.status==="canceled"||meta.status==="paused"))
   return;
  if(meta){meta.status="failed";
   meta.error="Background download fail ho gayi — "+
    "internet check karke dobara try karein.";
   await bgMetaPut(meta)}
  await bgNotifySW("MS DOWNLOADER — Download failed ✖",
   (meta&&meta.title)||"");
  await bgTellClients({type:"ms-bg-failed",id,error:""});
 })())});
self.addEventListener("backgroundfetchabort",e=>{
 /* Pause/Cancel page khud handle karta hai; yahan kuch save
    nahi hota. */
});
self.addEventListener("notificationclick",e=>{
 e.notification.close();
 e.waitUntil((async()=>{
  const clients=await self.clients.matchAll(
   {type:"window",includeUncontrolled:true});
  for(const c of clients){
   if("focus" in c)return c.focus()}
  if(self.clients.openWindow)return self.clients.openWindow("/");
 })())});
