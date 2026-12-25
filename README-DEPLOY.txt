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
- CHK_SESSION_SECRET: optional long random value so sessions survive
  restarts. Without it, users simply log in again after a restart.
- ADMIN_EMAIL: legacy single-admin env, still accepted.

Honest limits: Render free sleeps after idle (first open can take
~50s). Admin-added members/admins, limit, member device sessions and
login records live in a server file that is ephemeral on free
hosting: redeploy/restart can reset them (the 2 main admins never
reset). Permanent records need an external database. Plan download
limits (videos/day etc.) are shown on Plans but are not enforced;
access duration, device, expiry and remove ARE enforced server-side.
