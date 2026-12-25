CHK deploy pack
===============
Upload/replace these files in GitHub repo onlineservicehub01/chk-server (root):
  server.py, CHK-App.html, requirements.txt, render.yaml,
  manifest.webmanifest, sw.js,
  icon-192.png, icon-512.png, icon-maskable-512.png, apple-touch-icon.png
Render auto-deploys from GitHub (free plan). Live: https://chk-server.onrender.com

Access system:
- Website opens only with a Gmail added by Admin in the Admin Board,
  for exactly the custom days or Lifetime Admin set. Expiry/remove
  locks the active session on the next server check.
- Members are unlimited, but each member Gmail has one active device:
  a newer login logs the old device out. Admins may use every device.
- Persistent device login + reopen password: first time on a device
  the user logs in with Gmail (admin may use admin password) AND
  then enters the one common reopen password; the signed session is
  saved in that device/browser, sliding-renewed on every server
  check. Every refresh/reopen then asks ONLY that password (same
  for admin and member) — no Gmail again, however many times they
  refresh. The password alone never opens CHK on a new device: a
  saved, still-valid Gmail session is required, and member
  expiry/removal/other-device login blocks even with the password
  until Admin extends/adds again. Wrong password stays locked.
  Logout is the only case that asks both again: it clears the saved
  session, so next time is Gmail login + the same password, then
  refresh/reopen is password-only again. Custom member
  sessions never outlive the muddat; Lifetime members/admins slide
  forward. Google Docs token expiry only asks Google again for
  Docs, not for CHK login. Only the reopen password's salted hash
  is in server.py (CHK_REOPEN_HASH env may override).
- Admins: default limit 100 including the 2 permanent main Admin
  Gmails (hash-seeded in server.py, never plain in repo/UI/About).
  Main admin (main Gmail or admin password) may raise the limit.
- Plans and Admin Board are admin-only. No ads, no Services,
  no Register/Login, no LINK COLLECTER, no visible version.

Render environment (Dashboard > chk-server > Environment):
- GOOGLE_CLIENT_ID: required for Gmail login. Create a Google OAuth
  Web client and add https://chk-server.onrender.com as an Authorized
  JavaScript origin. Until set, admin password still opens Full
  Adminship and customers see a clear setup message.
- ADMIN_EMAILS: optional comma-separated admin Gmails (the 2 main
  admins already work from salted hashes without this).
- CHK_SESSION_SECRET: set a long random value so saved device
  logins survive restarts/redeploys. Without it, users log in once
  again after a restart (then it stays saved on that device).
- ADMIN_EMAIL: legacy single-admin env, still accepted.

Honest limits: Render free sleeps after idle (first open can take
~50s). Admin-added members/admins, limit, member device sessions and
login records live in a server file that is ephemeral on free
hosting: redeploy/restart can reset them (the 2 main admins never
reset). Permanent records need an external database. Plan download
limits (videos/day etc.) are shown on Plans but are not enforced;
access duration, device, expiry and remove ARE enforced server-side.
