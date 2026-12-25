CHK — Fast Multi-Platform Downloader (Version 100)
CHK by Online Service Hub — Hammad Chaudhry, Founder & Owner of Online Service Hub
WhatsApp: 03704984676

WHAT THIS IS
A completely new CHK website: Grabix-style dark navy/blue layout with a left
sidebar on PC and a drawer on mobile. Pages: Run (Virtual Office), Profiles,
Direct URLs, Output Format, Captions, Video Effects, Brand Overlay, Clips,
Original Download, Bulk Profiles, Settings, Usage Dashboard, Errors, Mobile
Dashboard, About, Google Docs, plus Plans and Admin Board for Admins only.
Languages: English (United States) default, Urdu (RTL), Roman Urdu — stylish
professional cards in Settings, choice saved on the device.
No ads. No Services section. No Register/Login. WhatsApp chat only in About
(plus the plan message button on the login gate).

ACCESS RULES (server-side)
- Only a Gmail added in the Admin Board can run CHK. Non-added, expired, or
  removed Gmails are blocked by the server, not just hidden in the UI.
- Two Main Admin Gmails are permanent Lifetime full Admins (stored only as
  salted hashes; never shown in the app or repo).
- The admin password also gives full adminship (salted hash only).
- First time on a device: Gmail (or Admin Login) + the common password.
  Refresh/reopen/auto-refresh: only the common password.
  After Logout: Gmail + password again. Password alone on a new device does
  not open CHK.
- Admins: default limit 100 total including the 2 Main Admins. Only a Main
  Admin (or admin-password session) can change the limit. Added Admins get
  full adminship but cannot change the limit or remove a Main Admin.
- Members: unlimited. Gmail + custom/quick days or Lifetime + plan +
  optional price/note. Extend, make Lifetime, or remove any time. Expiry or
  removal locks the member at the next server check.
- Device rule: Admins can stay logged in on every device. A Member can use
  one device only; logging in on another device logs the first one out.
- Plans page is Admin-only; non-Admins cannot open it directly either.
  Paid plans show "Ask Admin" (no prices).
- Server Records: login time, account, role, device/browser/OS for the
  Admin, with remove-account and remove-single-record. Passwords, Google
  tokens, Doc contents, download links/history, and raw IP are never stored.

PERMANENT STORAGE (IMPORTANT)
Set DATABASE_URL in the host environment to a free Postgres database
(for example Neon or Supabase free tier). Members, Admins, Admin limit,
device sessions, and login records then survive redeploy/restart.
The database URL/secret must only live in the environment — never in code.
Without DATABASE_URL the server falls back to a local JSON file, which is
ephemeral on free hosting and resets on redeploy/restart.

ENVIRONMENT VARIABLES
- PORT                  supplied by the host (Render sets it automatically)
- GOOGLE_CLIENT_ID      Google OAuth Web client ID (Gmail login + Docs)
- CHK_SESSION_SECRET    long random secret for signing sessions (required
                        in production so sessions survive restarts)
- DATABASE_URL          Postgres URL for permanent storage (recommended)
- ADMIN_EMAILS          optional extra Main Admin Gmails, comma separated
- CHK_ADMIN_HASH / CHK_ADMIN_SALT     optional admin-password hash override
- CHK_REOPEN_HASH / CHK_REOPEN_SALT   optional common-password hash override
- CHK_DATA_FILE         optional local fallback data file path

DEPLOY (Render)
Build command:  pip install -r requirements.txt
Start command:  python server.py
render.yaml in this folder declares the same settings. Keep the existing
GOOGLE_CLIENT_ID and CHK_SESSION_SECRET values, and add DATABASE_URL.
Google OAuth authorized JavaScript origin must be the site origin, e.g.
https://chk-server.onrender.com

HONEST LIMITS
- Download speed depends on the host, the platform, and the user's internet;
  no fixed speed is promised. Extraction results are cached and files are
  streamed for fast starts.
- Resolution cannot exceed what the platform provides. Private, deleted, or
  login-only content cannot be downloaded without authorized access.
- Captions use platform subtitles/auto captions where the platform provides
  them (burn-in or .srt/.vtt file); there is no on-server speech model.
- Automatic daily runs work while CHK stays open on the device; a closed
  browser cannot run downloads.
- Folder choice works on Chrome/Edge PC; phones save to Downloads with the
  profile name first.
- Plan feature lists describe the plans; the enforced controls are Gmail
  access, duration/Lifetime, expiry, removal, role, and the device rule.
- Free hosting may sleep after inactivity, so the first open can be slow.
