#!/usr/bin/env python3
"""
Server Topology Monitor
-----------------------
A small, dependency-free (Python 3.8+ standard library only) monitor that
checks hosts with ICMP ping and TCP connect, and serves a single topology page.

All checks are READ-ONLY: it only sends a ping and opens/closes a TCP
connection. It never logs in to, or changes anything on, the servers.

Run:   python server.py            (then open http://localhost:8080)
Opts:  python server.py --port 8080 --bind 0.0.0.0 --config config.json
"""
import argparse
import json
import os
import platform
import re
import socket
import subprocess
import sys
import threading
import time
import uuid
import calendar
import csv
import io
import zipfile
from urllib.parse import parse_qs
import urllib.request
import urllib.error
from xml.sax.saxutils import escape as xesc
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
APP_VERSION = "1.13.0"          # see CHANGELOG.md
STATIC_DIR = os.path.join(BASE_DIR, "static")
IS_WINDOWS = platform.system().lower() == "windows"

DEFAULT_SETTINGS = {
    "title": "Server Topology Monitor",
    "interval_sec": 15,        # how often every host is checked
    "timeout_ms": 1500,        # ping / TCP timeout
    "slow_ms": 300,            # above this response time = yellow
    "fail_threshold": 2,       # consecutive failures before a service turns red
}

lock = threading.RLock()
config = {"settings": dict(DEFAULT_SETTINGS), "root": {}, "groups": []}
status = {}        # host_id -> status dict
events = []        # recent status changes
CONFIG_PATH = os.path.join(BASE_DIR, "config.json")
INCIDENTS_PATH = os.path.join(BASE_DIR, "incidents.json")
incidents = []       # every outage ever recorded: {id,key,kind,name,ip,group,service,port,start,end,note}
open_inc = {}        # key -> incident that is still ongoing
monitor_since = None



# ------------------------------------------------------ encrypted storage ---
# config.json / incidents.json / alert_state.json are saved encrypted, so opening them shows no readable text.
# Cipher (Python standard library only): keyed BLAKE2b in counter mode as the key stream,
# plus an HMAC-SHA256 tag so a changed or damaged file is detected.
# The 32-byte data key lives in "data.key" next to config.json. On Windows that key is itself locked with
# DPAPI (tied to the Windows account running the program), so the files cannot be read on another PC/account.
# The program still starts and monitors by itself after a reboot: no PIN is needed to read the data.
import hashlib
import hmac
import secrets
import base64

ENC_MAGIC = b"TMENC1\n"
KEY_PATH = os.path.join(BASE_DIR, "data.key")
_data_key = None


def _dpapi(data, protect):
    """Windows DPAPI (CryptProtectData / CryptUnprotectData) through ctypes. Returns None when unavailable."""
    if not IS_WINDOWS:
        return None
    try:
        import ctypes
        from ctypes import wintypes

        class BLOB(ctypes.Structure):
            _fields_ = [("cbData", wintypes.DWORD), ("pbData", ctypes.POINTER(ctypes.c_char))]
        buf = ctypes.create_string_buffer(data, len(data))
        src, out = BLOB(len(data), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char))), BLOB()
        fn = ctypes.windll.crypt32.CryptProtectData if protect else ctypes.windll.crypt32.CryptUnprotectData
        if not fn(ctypes.byref(src), None, None, None, None, 0x1, ctypes.byref(out)):   # 0x1 = UI_FORBIDDEN
            return None
        res = ctypes.string_at(out.pbData, out.cbData)
        ctypes.windll.kernel32.LocalFree(ctypes.cast(out.pbData, ctypes.c_void_p))
        return res
    except Exception:
        return None


class KeyLocked(Exception):
    """data.key was made on another PC / Windows account and this one cannot open it."""


KEY_PIN_ITER = 600_000      # the data key is also locked with the PIN, so the folder can move to a new PC


def _load_keyfile():
    with open(KEY_PATH, "rb") as f:
        raw = f.read().strip()
    if raw.startswith(b"{"):
        return json.loads(raw.decode())
    kind, _, val = raw.partition(b":")          # first format: one line "dpapi:..." or "raw:..."
    return {"v": 2, kind.decode(): val.decode()}


def _save_keyfile(kf):
    tmp = KEY_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(kf, f)
    os.replace(tmp, KEY_PATH)
    try:
        os.chmod(KEY_PATH, 0o600)
    except Exception:
        pass


def _xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


def _pin_kek(pin, salt, it):
    return hashlib.pbkdf2_hmac("sha256", pin.encode(), salt, it, dklen=32)


def _key_check(k):
    return hashlib.sha256(k + b"tm-key-check").hexdigest()[:24]


def _bind_here(kf, k):
    """Lock the key to this PC / Windows account (DPAPI); plain on other systems."""
    kf.pop("dpapi", None)
    kf.pop("raw", None)
    prot = _dpapi(k, True)
    if prot:
        kf["dpapi"] = base64.b64encode(prot).decode()
    else:
        kf["raw"] = base64.b64encode(k).decode()
    return kf


def data_key():
    global _data_key
    if _data_key:
        return _data_key
    if os.path.exists(KEY_PATH):
        kf = _load_keyfile()
        k = None
        if kf.get("dpapi"):
            k = _dpapi(base64.b64decode(kf["dpapi"]), False)
        if k is None and kf.get("raw"):
            k = base64.b64decode(kf["raw"])
        if k is None:
            raise KeyLocked()
    else:
        k = secrets.token_bytes(32)
        _save_keyfile(_bind_here({"v": 2}, k))
    _data_key = k
    return k


def key_has_pin_wrap():
    try:
        return bool(_load_keyfile().get("pin"))
    except Exception:
        return False


def key_wrap_pin(pin):
    """Store a second copy of the data key, locked with the PIN (used only to move to a new PC)."""
    k = data_key()
    kf = _load_keyfile()
    salt = secrets.token_bytes(16)
    kf["pin"] = {"salt": salt.hex(), "iter": KEY_PIN_ITER, "check": _key_check(k),
                 "wrapped": base64.b64encode(_xor(k, _pin_kek(pin, salt, KEY_PIN_ITER))).decode()}
    _save_keyfile(kf)


def key_unlock_with_pin(pin):
    """New PC: open the data key with the old PIN, then lock it to this PC. The old data.key is kept in backup/."""
    global _data_key
    import shutil
    kf = _load_keyfile()
    p = kf.get("pin")
    if not p or not re.fullmatch(r"\d{6}", pin or ""):
        return False
    k = _xor(base64.b64decode(p["wrapped"]), _pin_kek(pin, bytes.fromhex(p["salt"]), int(p["iter"])))
    if not hmac.compare_digest(_key_check(k), p["check"]):
        return False
    dst = os.path.join(os.path.dirname(KEY_PATH), "backup")
    os.makedirs(dst, exist_ok=True)
    shutil.copy2(KEY_PATH, os.path.join(dst, "data.key.before-move-" + time.strftime("%Y%m%d-%H%M%S")))
    _save_keyfile(_bind_here(kf, k))
    _data_key = k
    return True


def _stream(key, nonce, n):
    out = bytearray()
    ctr = 0
    while len(out) < n:
        out += hashlib.blake2b(nonce + ctr.to_bytes(8, "big"), key=key, digest_size=64).digest()
        ctr += 1
    return bytes(out[:n])


def encrypt_bytes(plain):
    k = data_key()
    ek, mk = hashlib.sha256(k + b"enc").digest(), hashlib.sha256(k + b"mac").digest()
    nonce = secrets.token_bytes(16)
    ct = bytes(a ^ b for a, b in zip(plain, _stream(ek, nonce, len(plain))))
    tag = hmac.new(mk, nonce + ct, hashlib.sha256).digest()
    return ENC_MAGIC + base64.b64encode(nonce + ct + tag) + b"\n"


def decrypt_bytes(blob):
    k = data_key()
    ek, mk = hashlib.sha256(k + b"enc").digest(), hashlib.sha256(k + b"mac").digest()
    raw = base64.b64decode(blob[len(ENC_MAGIC):].strip())
    nonce, ct, tag = raw[:16], raw[16:-32], raw[-32:]
    if not hmac.compare_digest(tag, hmac.new(mk, nonce + ct, hashlib.sha256).digest()):
        raise ValueError("ไฟล์ถูกแก้ไขหรือเสียหาย หรือ data.key ไม่ตรงกับไฟล์นี้")
    return bytes(a ^ b for a, b in zip(ct, _stream(ek, nonce, len(ct))))


def read_json(path):
    """Read an encrypted (or older plain) JSON file. Returns (data, was_plain)."""
    with open(path, "rb") as f:
        blob = f.read()
    if blob.startswith(ENC_MAGIC):
        return json.loads(decrypt_bytes(blob).decode("utf-8")), False
    return json.loads(blob.decode("utf-8-sig")), True


def write_json(path, obj):
    data = encrypt_bytes(json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    tmp = path + ".tmp"
    with open(tmp, "wb") as f:
        f.write(data)
    os.replace(tmp, path)


# ----------------------------------------------------------------- backups ---
# Data is never overwritten by an update: the zip ships no config.json / incidents.json.
# - before an old plain-text file is converted to the encrypted format, the original is copied to
#   backup/before-encrypt-<date>/ (readable: delete it once everything looks right)
# - every day the current (encrypted) data files are copied to backup/<date>/ ; the last 30 days are kept
BACKUP_KEEP_DAYS = 30


def backup_dir():
    return os.path.join(os.path.dirname(CONFIG_PATH), "backup")


def backup_plain_before_migrate():
    import shutil
    dst = os.path.join(backup_dir(), "before-encrypt-" + time.strftime("%Y%m%d-%H%M%S"))
    os.makedirs(dst, exist_ok=True)
    for src in (CONFIG_PATH, INCIDENTS_PATH, ALERT_STATE_PATH):
        try:
            if os.path.exists(src) and not open(src, "rb").read(len(ENC_MAGIC)).startswith(ENC_MAGIC):
                shutil.copy2(src, dst)
        except Exception:
            pass
    print("สำรองไฟล์เดิมก่อนเข้ารหัสไว้ที่", dst)


def daily_backup():
    import shutil
    try:
        root = backup_dir()
        dst = os.path.join(root, time.strftime("%Y-%m-%d"))
        if not os.path.isdir(dst):
            os.makedirs(dst, exist_ok=True)
            for src in (CONFIG_PATH, INCIDENTS_PATH, ALERT_STATE_PATH, KEY_PATH):
                if os.path.exists(src):
                    shutil.copy2(src, dst)
        days = sorted(d for d in os.listdir(root) if re.fullmatch(r"\d{4}-\d{2}-\d{2}", d))
        for d in days[:-BACKUP_KEEP_DAYS]:
            shutil.rmtree(os.path.join(root, d), ignore_errors=True)
    except Exception as e:
        print("สำรองข้อมูลรายวันไม่สำเร็จ:", e)


# ------------------------------------------------------------- PIN login ---
# A 6-digit PIN protects every page. Only a salted PBKDF2 hash is stored (inside the encrypted config).
PIN_ITER = 300_000
SESSION_DAYS = 30
fail_log = {}      # ip -> [fail times]


def pin_hash(pin, salt):
    return hashlib.pbkdf2_hmac("sha256", pin.encode(), salt, PIN_ITER).hex()


def auth_cfg():
    return config.setdefault("auth", {"pin": "", "salt": "", "sessions": {}})


def pin_is_set():
    return bool(auth_cfg().get("pin"))


def set_pin(pin):
    a = auth_cfg()
    salt = secrets.token_bytes(16)
    a.update(pin=pin_hash(pin, salt), salt=salt.hex(), sessions={})


def check_pin(pin):
    a = auth_cfg()
    if not (a.get("pin") and re.fullmatch(r"\d{6}", pin or "")):
        return False
    return hmac.compare_digest(a["pin"], pin_hash(pin, bytes.fromhex(a["salt"])))


# Two roles: admin = the main PIN (full control); viewer = a second PIN that can only look (default 123456).
# Viewer sessions live in their own list, so admin sessions from older versions keep working unchanged.
VIEWER_DEFAULT_PIN = "123456"


def viewer_ensure():
    """Give older configs a viewer PIN (123456) the first time this version runs. Returns True if added."""
    a = auth_cfg()
    if a.get("pin") and not a.get("vpin"):
        salt = secrets.token_bytes(16)
        a.update(vpin=pin_hash(VIEWER_DEFAULT_PIN, salt), vsalt=salt.hex(), vsessions={})
        return True
    return False


def set_viewer_pin(pin):
    a = auth_cfg()
    salt = secrets.token_bytes(16)
    a.update(vpin=pin_hash(pin, salt), vsalt=salt.hex(), vsessions={})


def check_viewer_pin(pin):
    a = auth_cfg()
    if not (a.get("vpin") and re.fullmatch(r"\d{6}", pin or "")):
        return False
    return hmac.compare_digest(a["vpin"], pin_hash(pin, bytes.fromhex(a["vsalt"])))


def _skey(role):
    return "vsessions" if role == "viewer" else "sessions"


def new_session(role="admin"):
    tok = secrets.token_urlsafe(32)
    a = auth_cfg()
    now = time.time()
    k = _skey(role)
    a[k] = {x: v for x, v in (a.get(k) or {}).items() if v > now}
    a[k][hashlib.sha256(tok.encode()).hexdigest()] = now + SESSION_DAYS * 86400
    return tok


def session_role(tok):
    """'admin', 'viewer' or None. Valid sessions slide forward: a wall screen used at least once a month stays signed in."""
    if not tok:
        return None
    h = hashlib.sha256(tok.encode()).hexdigest()
    for role in ("admin", "viewer"):
        sess = auth_cfg().get(_skey(role)) or {}
        exp, now = sess.get(h), time.time()
        if exp and exp > now:
            if exp - now < (SESSION_DAYS - 1) * 86400:     # renew at most about once a day
                sess[h] = now + SESSION_DAYS * 86400
                save_config()
            return role
    return None


def session_ok(tok):
    return session_role(tok) is not None


def drop_session(tok):
    h = hashlib.sha256((tok or "").encode()).hexdigest()
    (auth_cfg().get("sessions") or {}).pop(h, None)
    (auth_cfg().get("vsessions") or {}).pop(h, None)


def login_alert(text):
    """LINE message about a sign-in (MOPH Notify group, and MOPH Alert recipients if ticked). Runs in background."""
    def run():
        a = alert_cfg()
        if not a.get("login_notify", True):
            return
        lines = [text, f"เวลา {fmt_ts(time.time())}", f"เครื่อง Monitor: {config['settings'].get('title', '') or 'Server Topology Monitor'}"]
        if a["notify_client_key"] and a["notify_secret_key"]:
            ok, d = notify_send("🔐 แจ้งเตือนการเข้าระบบ Monitor", lines, a)
            log_alert(ok, "[เข้าระบบ→Notify] " + text, d)
        if a.get("login_alert") and a["client_key"]:
            ok, d = moph_send("🔐 แจ้งเตือนการเข้าระบบ Monitor", lines, a)
            log_alert(ok, "[เข้าระบบ→Alert] " + text, d)
    threading.Thread(target=run, daemon=True).start()


def too_many_fails(ip):
    now = time.time()
    lst = [t for t in fail_log.get(ip, []) if now - t < 300]
    fail_log[ip] = lst
    return len(lst) >= 5          # 5 wrong PINs = locked for 5 minutes


# ----------------------------------------------------------------- config ---
def new_id():
    return uuid.uuid4().hex[:8]


def load_config():
    global config
    migrate = False
    seed = os.path.join(BASE_DIR, "config.default.json")
    if os.path.exists(CONFIG_PATH):
        config, migrate = read_json(CONFIG_PATH)
    elif os.path.exists(seed):                    # brand-new install: start from the sample layout
        with open(seed, "r", encoding="utf-8") as f:
            config = json.load(f)
        save_config()
    else:
        config = {
            "settings": dict(DEFAULT_SETTINGS),
            "root": {"name": "Core Switch", "ip": ""},
            "groups": [],
        }
        save_config()
    s = dict(DEFAULT_SETTINGS)
    s.update(config.get("settings", {}))
    config["settings"] = s
    config.setdefault("root", {"name": "Core Switch", "ip": ""})
    config.setdefault("groups", [])
    for g in config["groups"]:
        g.setdefault("id", new_id())
        g.setdefault("hosts", [])
        for h in g["hosts"]:
            h.setdefault("id", new_id())
            h.setdefault("services", [])
    config["settings"].pop("pin", None)           # old edit-PIN (plain text) is replaced by the PIN login
    if migrate:
        save_config()                             # old plain-text file -> encrypted, same data


def save_config():
    write_json(CONFIG_PATH, config)


def find_group(gid):
    for g in config["groups"]:
        if g["id"] == gid:
            return g
    return None


def find_host(hid):
    for g in config["groups"]:
        for h in g["hosts"]:
            if h["id"] == hid:
                return g, h
    return None, None


# -------------------------------------------------------------- incidents ---
def load_incidents():
    global incidents, monitor_since
    if os.path.exists(INCIDENTS_PATH):
        d, _ = read_json(INCIDENTS_PATH)
        incidents = d.get("incidents", [])
        monitor_since = d.get("monitor_since")
    monitor_since = monitor_since or time.time()
    open_inc.clear()
    for inc in incidents:
        if inc.get("end") is None:
            open_inc[inc["key"]] = inc
    save_incidents()


def save_incidents():
    cutoff = time.time() - 800 * 86400          # keep a little over two years
    incidents[:] = [i for i in incidents if (i.get("end") or time.time()) >= cutoff]
    write_json(INCIDENTS_PATH, {"monitor_since": monitor_since, "incidents": incidents})


def sync_incident(key, down, since, info, now):
    """Open an incident when a target goes down, close it when it is back."""
    with lock:
        cur = open_inc.get(key)
        if down and not cur:
            inc = dict(info, id=new_id(), key=key, start=round(since or now), end=None, note="")
            incidents.append(inc)
            open_inc[key] = inc
            save_incidents()
        elif not down and cur:
            cur["end"] = round(now)
            open_inc.pop(key, None)
            save_incidents()


def close_orphans(valid_keys):
    with lock:
        changed = False
        for k in list(open_inc):
            if k not in valid_keys and not (k.startswith("e:") and k[2:] in ewl_states):
                inc = open_inc.pop(k)
                inc["end"] = round(time.time())
                inc["note"] = (inc.get("note") or "") + " [ลบออกจากหน้าจอ]"
                changed = True
        if changed:
            save_incidents()


# ------------------------------------------------------------ MOPH Alert ---
# API Alert Free Form JSON 3.1: POST {base}/alert/v3.1/messages with headers client-key / secret-key,
# body {"cid": [...], "messages": [{"type": "text", "text": ...}], "message_title", "message_html",
# "message_text", "message_type": "HPT"}. Keys and ID numbers live only in config.json on this PC.
MOPH_URL = "https://morpromt2c.moph.go.th/alert/v3.1/messages"
NOTIFY_URL = "https://morpromt2f.moph.go.th/api/notify/send"
ALERT_DEFAULTS = {"enabled": False, "client_key": "", "secret_key": "", "recipients": [],
                  "on_yellow": True, "on_red": True, "on_recovery": True,
                  "confirm_checks": 2, "repeat_min": 60, "url": MOPH_URL,
                  # MOPH Notify: posts into the hospital's LINE group via LINE OA หมอพร้อม (no ID numbers needed)
                  "notify_enabled": False, "notify_client_key": "", "notify_secret_key": "", "notify_url": NOTIFY_URL,
                  "ssl_insecure": False, "login_notify": True, "login_alert": False}
alert_state = {}     # target id -> {"sent": state, "pend": state, "n": count, "last": time, "since": time}
alert_log = []       # recent sends (never holds keys or ID numbers)


def alert_cfg():
    a = dict(ALERT_DEFAULTS)
    a.update(config.get("alert") or {})
    return a


def valid_cid(c):
    if not re.fullmatch(r"\d{13}", c or ""):
        return False
    total = sum(int(c[i]) * (13 - i) for i in range(12))
    return (11 - total % 11) % 10 == int(c[12])


def mask_cid(c):
    return c[0] + "-xxxx-xxxxx-" + c[10:12] + "-" + c[12] if len(c) == 13 else "?"


def mask_key(k):
    return ("•" * 8 + k[-4:]) if k else ""


def log_alert(ok, summary, detail=""):
    with lock:
        alert_log.insert(0, {"t": time.time(), "ok": ok, "summary": summary[:200], "detail": str(detail)[:200]})
        del alert_log[50:]


def moph_send(title, lines, a=None):
    """Send one message to every recipient. Returns (ok, detail)."""
    a = a or alert_cfg()
    cids = [r["cid"] for r in a["recipients"] if valid_cid(r.get("cid", ""))]
    if not (a["client_key"] and a["secret_key"]):
        return False, "ยังไม่ได้ใส่ Client ID / Secret"
    if not cids:
        return False, "ยังไม่มีเลขบัตรประชาชนผู้รับ"
    text = "\n".join(lines)
    if len(text) > 1800:
        text = text[:1790] + "\n…"
    html = "<div><strong>" + xesc(title) + "</strong><br>" + "<br>".join(xesc(x) for x in lines[:40]) + "</div>"
    body = {"cid": cids, "messages": [{"type": "text", "text": title + "\n" + text}],
            "message_title": title[:100], "message_html": html, "message_text": title[:100], "message_type": "HPT"}
    return moph_post(a.get("url") or MOPH_URL, a["client_key"], a["secret_key"], body, "MOPH Alert")


def notify_send(title, lines, a=None):
    """MOPH Notify: one LINE text message to the group set up in CMS MOPH Notify. Returns (ok, detail)."""
    a = a or alert_cfg()
    if not (a["notify_client_key"] and a["notify_secret_key"]):
        return False, "ยังไม่ได้ใส่ client-key / secret-key ของ MOPH Notify"
    text = title + "\n" + "\n".join(lines)
    if len(text) > 4900:                       # LINE text message limit is 5000 characters
        text = text[:4890] + "\n…"
    body = {"messages": [{"type": "text", "text": text}]}
    return moph_post(a.get("notify_url") or NOTIFY_URL, a["notify_client_key"], a["notify_secret_key"], body, "MOPH Notify")


def moph_post(url, ckey, skey, body, label):
    req = urllib.request.Request(url, data=json.dumps(body, ensure_ascii=False).encode("utf-8"), method="POST",
                                 headers={"Content-Type": "application/json", "client-key": ckey, "secret-key": skey})
    http = 0
    try:
        with https_open(req, timeout=20) as r:
            http = r.status
            raw = r.read().decode("utf-8", "ignore")
    except urllib.error.HTTPError as e:
        http = e.code
        raw = e.read().decode("utf-8", "ignore")
    except Exception as e:
        return False, f"เชื่อมต่อ {label} ไม่ได้: {getattr(e, 'reason', e)}"
    try:
        res = json.loads(raw or "{}")
        if not isinstance(res, dict):
            res = {"message": str(res)}
    except Exception:
        res = {"message": raw[:120]}
    code = res.get("message_code", res.get("status", res.get("code")))
    msg = str(res.get("message") or res.get("msg") or "").strip()
    # MOPH answers in more than one shape: {"message_code":200,"message":"Success"} or {"message":"Succesfully"} (sic)
    ok = 200 <= http < 300 and (str(code) in ("200", "None", "") or code is None or code is True) \
        and not re.search(r"error|unauthori|invalid|require|fail", msg, re.I)
    if str(code) in ("200",) or re.search(r"succes", msg, re.I):
        ok = ok or 200 <= http < 300
    return ok, (f"{code} {msg}".strip() if code not in (None, "") else (msg or f"HTTP {http}"))

# ------------------------------------------------------------ HTTPS out ---
# Python checks HTTPS certificates itself. On some Windows PCs it fails with
# "CERTIFICATE_VERIFY_FAILED / unable to get local issuer certificate" even though the browser works:
# the server did not send its intermediate certificate, Windows has not downloaded the root yet,
# or the hospital firewall inspects HTTPS with its own certificate.
# Fix order: 1) certificates in the certs/ folder  2) ask Windows itself to build and trust the chain
# (PowerShell / .NET, the same check the browser does) and keep those certificates in certs/auto-windows.pem
# 3) only if the person ticked it: skip the check (warned in the UI).
import ssl
CERT_DIR = os.path.join(BASE_DIR, "certs")
_ssl_ctx = None
_ssl_tried = set()


def _cert_files():
    out = []
    if os.path.isdir(CERT_DIR):
        for n in sorted(os.listdir(CERT_DIR)):
            if n.lower().endswith((".pem", ".crt", ".cer")):
                out.append(os.path.join(CERT_DIR, n))
    return out


def ssl_ctx():
    global _ssl_ctx
    if _ssl_ctx is None:
        ctx = ssl.create_default_context()          # on Windows this also reads the Windows certificate store
        for f in _cert_files():
            try:
                raw = open(f, "rb").read()
                if b"-----BEGIN CERTIFICATE-----" in raw:
                    ctx.load_verify_locations(cadata=raw.decode("ascii", "ignore"))
                else:
                    ctx.load_verify_locations(cadata=raw)      # DER (.cer exported from Windows)
            except Exception as e:
                print(f"  ! อ่านใบรับรอง {os.path.basename(f)} ไม่ได้: {e}")
        _ssl_ctx = ctx
    return _ssl_ctx


_PS_CHAIN = r"""
$ErrorActionPreference='Stop'
$h='{host}'; $p={port}
$tcp=New-Object Net.Sockets.TcpClient($h,$p)
$cb=[Net.Security.RemoteCertificateValidationCallback]{{ param($a,$b,$c,$d) $true }}
$ssl=New-Object Net.Security.SslStream($tcp.GetStream(),$false,$cb)
$ssl.AuthenticateAsClient($h)
$cert=New-Object Security.Cryptography.X509Certificates.X509Certificate2($ssl.RemoteCertificate)
$ch=New-Object Security.Cryptography.X509Certificates.X509Chain
$ch.ChainPolicy.RevocationMode='NoCheck'
if(-not $ch.Build($cert)){{ $ch.ChainStatus | % {{ [Console]::Error.WriteLine($_.StatusInformation) }}; exit 2 }}
$i=0; foreach($e in $ch.ChainElements){{ if($i -gt 0){{ 'CERT ' + [Convert]::ToBase64String($e.Certificate.RawData) }}; $i++ }}
$tcp.Close()
"""


def windows_fetch_chain(host, port=443):
    """Let Windows build + trust the certificate chain for host, save the issuer certificates. Returns (ok, msg)."""
    if not IS_WINDOWS:
        return False, "ไม่ใช่ Windows"
    if not re.fullmatch(r"[A-Za-z0-9.-]{1,253}", host or ""):
        return False, "ชื่อเครื่องไม่ถูกต้อง"
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-Command",
                            _PS_CHAIN.format(host=host, port=int(port))],
                           capture_output=True, timeout=40, creationflags=0x08000000)
    except Exception as e:
        return False, f"เรียก PowerShell ไม่ได้: {e}"
    out = r.stdout.decode("utf-8", "ignore")
    pems = []
    for line in out.splitlines():
        if line.startswith("CERT "):
            try:
                pems.append(ssl.DER_cert_to_PEM_cert(base64.b64decode(line[5:].strip())))
            except Exception:
                pass
    if r.returncode != 0 or not pems:
        err = (r.stderr.decode("utf-8", "ignore").strip().splitlines() or [""])[-1][:150]
        return False, f"Windows เองก็ไม่เชื่อใบรับรองของ {host} ({err or 'ไม่ทราบสาเหตุ'})"
    os.makedirs(CERT_DIR, exist_ok=True)
    f = os.path.join(CERT_DIR, "auto-windows.pem")
    old = open(f, encoding="ascii", errors="ignore").read() if os.path.exists(f) else ""
    add = [p for p in pems if p.strip() not in old]
    if add:
        with open(f, "a", encoding="ascii") as fh:
            fh.write(f"# {host} ({time.strftime('%Y-%m-%d')}) ใบรับรองที่ Windows ตรวจแล้วว่าเชื่อถือได้\n" + "".join(add))
    return True, f"ดึงใบรับรองของ {host} จาก Windows แล้ว {len(pems)} ใบ"


def _is_cert_error(e):
    r = getattr(e, "reason", e)
    return isinstance(r, ssl.SSLCertVerificationError) or "CERTIFICATE_VERIFY_FAILED" in str(e)


def https_open(req, timeout=20):
    """urllib.urlopen with the certificate fixes above. Raises with a clear Thai message on certificate errors."""
    global _ssl_ctx
    host = urlparse(req.full_url).hostname or ""
    if not req.full_url.lower().startswith("https://"):
        return urllib.request.urlopen(req, timeout=timeout)
    try:
        return urllib.request.urlopen(req, timeout=timeout, context=ssl_ctx())
    except Exception as e:
        if not _is_cert_error(e):
            raise
        first = e
    if IS_WINDOWS and host not in _ssl_tried:
        _ssl_tried.add(host)
        ok, msg = windows_fetch_chain(host, urlparse(req.full_url).port or 443)
        print(f"  [HTTPS] {msg}")
        if ok:
            _ssl_ctx = None
            try:
                return urllib.request.urlopen(req, timeout=timeout, context=ssl_ctx())
            except Exception as e:
                if not _is_cert_error(e):
                    raise
    if (config.get("alert") or {}).get("ssl_insecure"):
        return urllib.request.urlopen(req, timeout=timeout, context=ssl._create_unverified_context())
    raise urllib.error.URLError(
        f"ใบรับรอง HTTPS ของ {host} ตรวจไม่ผ่าน ({getattr(first, 'reason', first)}) · วิธีแก้: "
        f"เปิด https://{host} ด้วย Edge/Chrome บนเครื่องนี้ 1 ครั้ง แล้วลองใหม่ หรือวางไฟล์ใบรับรอง (.cer/.crt/.pem) "
        f"ไว้ในโฟลเดอร์ certs หรือติ๊ก 'ไม่ตรวจใบรับรอง HTTPS' ในหน้าแจ้งเตือน")


STATE_ICON = {"red": "🔴", "yellow": "🟡", "green": "✅"}


def describe(target, st, recovered=False, down_for=None):
    name, ip = target["name"], target["ip"]
    if target.get("env"):
        if recovered:
            return f"✅ 🌡️ {name} กลับมาปกติ" + (f" · ผิดปกติไป {fmt_dur(down_for)}" if down_for else "")
        return f"{STATE_ICON.get(st.get('state'), '🟡')} 🌡️ {name}: {st.get('desc', '')}"
    if recovered:
        return f"✅ {name} ({ip}) กลับมาปกติ" + (f" · ล่มไป {fmt_dur(down_for)}" if down_for else "")
    if st and not st.get("reachable", True):
        return f"🔴 {name} ({ip}) ล่มทั้งเครื่อง (ping/พอร์ตไม่ตอบ)"
    bad = []
    for sv in target.get("services", []):
        r = (st or {}).get("services", {}).get(sv["id"])
        if r and r["state"] != "green":
            bad.append(f"{sv['name']}:{sv['port']} {'หยุด' if r['state'] == 'red' else 'ช้า/เตือน'}")
    if not bad and st and st.get("ping", {}).get("ok") is False:
        bad.append("ping ไม่ตอบ แต่พอร์ตยังเปิด")
    if not bad and st and st.get("ping", {}).get("ms"):
        bad.append(f"ตอบสนองช้า {st['ping']['ms']} ms")
    icon = STATE_ICON.get(st.get("state") if st else "yellow", "🟡")
    return f"{icon} {name} ({ip}) " + (", ".join(bad) if bad else "มีปัญหา")


def evaluate_alerts(snap):
    """Called after every check round. Sends at most one combined message per round."""
    a = alert_cfg()
    now = time.time()
    need = max(1, int(a.get("confirm_checks") or 1))
    repeat = max(0, int(a.get("repeat_min") or 0)) * 60
    targets = []
    for g in snap["groups"]:
        if g.get("ip"):
            targets.append({"id": "grp:" + g["id"], "name": g["name"], "ip": g["ip"], "services": g.get("services", []),
                            "mute_alert": g.get("mute_alert", False), "mute_notify": g.get("mute_notify", False),
                            "mute_recovery": g.get("mute_recovery", False)})
        targets += [dict(h, id=h["id"]) for h in g["hosts"]]
    for did, es in list(ewl_states.items()):
        if es.get("alert", True):
            targets.append({"id": "env:" + did, "name": es["label"], "ip": "", "services": [], "env": True,
                            "mute_recovery": es.get("no_recover", False)})
    lines, worst_seen, changed = [], set(), False
    owner = []        # target of each line, to leave out the ones ticked "ไม่แจ้ง" per channel
    with lock:
        ids = {t["id"] for t in targets}
        for k in list(alert_state):
            if k not in ids:
                alert_state.pop(k)
        for t in targets:
            st = ewl_states.get(t["id"][4:]) if t.get("env") else status.get(t["id"])
            if not st:
                continue
            cur = st["state"]
            a_st = alert_state.setdefault(t["id"], {"sent": "green", "pend": None, "n": 0, "last": 0, "since": None})
            if cur == a_st["sent"]:
                a_st["pend"], a_st["n"] = None, 0
                if cur != "green" and repeat and now - a_st["last"] >= repeat:
                    lines.append(describe(t, st) + f" · ยังไม่กลับมา ({fmt_dur(now - (a_st['since'] or now))})")
                    owner.append(t)
                    worst_seen.add(cur)
                    a_st["last"] = now
                continue
            if a_st["pend"] == cur:
                a_st["n"] += 1
            else:
                a_st["pend"], a_st["n"] = cur, 1
            if a_st["n"] < need:
                continue
            prev = a_st["sent"]
            a_st["sent"], a_st["pend"], a_st["n"] = cur, None, 0
            changed = True
            if cur == "green":
                if a["on_recovery"] and a_st["last"] and not t.get("mute_recovery"):
                    lines.append(describe(t, st, recovered=True, down_for=now - (a_st["since"] or now)))
                    owner.append(t)
                    worst_seen.add("green")
                a_st["since"], a_st["last"] = None, 0
            else:
                if prev == "green":
                    a_st["since"] = now
                if (cur == "red" and a["on_red"]) or (cur == "yellow" and a["on_yellow"]):
                    lines.append(describe(t, st))
                    owner.append(t)
                    worst_seen.add(cur)
                    a_st["last"] = now
    if changed:
        save_alert_state()
    if not lines or not (a["enabled"] or a["notify_enabled"]):
        return
    foot = [f"เวลา {fmt_ts(now)}", (snap["settings"].get("title") or "Server Topology Monitor")]

    def pack(flag):
        sel = [(ln, t) for ln, t in zip(lines, owner) if not t.get(flag)]
        if not sel:
            return None, None
        txt = [ln for ln, _ in sel]
        worst = {"red" if ln.startswith(STATE_ICON["red"]) else "yellow" if ln.startswith(STATE_ICON["yellow"]) else "green" for ln in txt}
        head = "🔴 แจ้งเตือน Server ล่ม" if "red" in worst else "🟡 แจ้งเตือน Server มีปัญหา" if "yellow" in worst else "✅ Server กลับมาปกติ"
        return f"{head} ({len(txt)} รายการ)", txt + foot

    def run():
        if a["enabled"]:
            title, ls = pack("mute_alert")
            if ls:
                ok, detail = moph_send(title, ls, a)
                log_alert(ok, "[Alert] " + title + " · " + "; ".join(ls[:3]), detail)
        if a["notify_enabled"]:
            title, ls = pack("mute_notify")
            if ls:
                ok, detail = notify_send(title, ls, a)
                log_alert(ok, "[Notify] " + title + " · " + "; ".join(ls[:3]), detail)
    threading.Thread(target=run, daemon=True).start()


ALERT_STATE_PATH = os.path.join(BASE_DIR, "alert_state.json")


def load_alert_state():
    global alert_state
    try:
        alert_state, _ = read_json(ALERT_STATE_PATH)
    except Exception:
        alert_state = {}


def save_alert_state():
    try:
        write_json(ALERT_STATE_PATH, alert_state)
    except Exception:
        pass


def alert_public():
    a = alert_cfg()
    return {"enabled": a["enabled"], "client_key": mask_key(a["client_key"]), "secret_set": bool(a["secret_key"]),
            "recipients": [{"name": r.get("name", ""), "cid": mask_cid(r.get("cid", ""))} for r in a["recipients"]],
            "on_yellow": a["on_yellow"], "on_red": a["on_red"], "on_recovery": a["on_recovery"],
            "confirm_checks": a["confirm_checks"], "repeat_min": a["repeat_min"], "url": a["url"],
            "notify_enabled": a["notify_enabled"], "notify_client_key": mask_key(a["notify_client_key"]),
            "notify_secret_set": bool(a["notify_secret_key"]), "notify_url": a["notify_url"], "ssl_insecure": a["ssl_insecure"],
            "login_notify": a["login_notify"], "login_alert": a["login_alert"],
            "cam": {"notify": camalert_cfg()["notify"], "alert": camalert_cfg()["alert"], "public_base": camalert_cfg()["public_base"],
                    "tg_enabled": camalert_cfg()["tg_enabled"], "tg_chat": camalert_cfg()["tg_chat"],
                    "tg_token": mask_key(camalert_cfg()["tg_token"]), "tunnel": camalert_cfg()["tunnel"], "img_fmt": camalert_cfg()["img_fmt"], "shots": camalert_cfg()["shots"], "save": camalert_cfg()["save"],
                    "keep_days": camalert_cfg()["keep_days"], "max_mb": camalert_cfg()["max_mb"],
                    "tunnel_state": tunnel_public()},
            "log": alert_log[:20]}


def alert_update(d):
    a = alert_cfg()
    for k in ("enabled", "on_yellow", "on_red", "on_recovery", "notify_enabled", "ssl_insecure", "login_notify", "login_alert"):
        if k in d:
            a[k] = bool(d[k])
    for k, lo, hi in (("confirm_checks", 1, 20), ("repeat_min", 0, 1440)):
        if k in d:
            try:
                a[k] = max(lo, min(hi, int(d[k])))
            except Exception:
                pass
    if d.get("client_key"):
        a["client_key"] = str(d["client_key"]).strip()[:200]
    if d.get("secret_key"):
        a["secret_key"] = str(d["secret_key"]).strip()[:200]
    for k in ("notify_client_key", "notify_secret_key"):
        if d.get(k):
            a[k] = str(d[k]).strip()[:200]
    if isinstance(d.get("cam"), dict):
        ca = dict(CAMALERT_DEFAULTS)
        ca.update(a.get("cam") or {})
        x = d["cam"]
        for k in ("notify", "alert", "tunnel", "tg_enabled"):
            if k in x:
                ca[k] = bool(x[k])
        if "public_base" in x:
            u = str(x["public_base"] or "").strip()
            ca["public_base"] = u[:200] if (u == "" or u.startswith("https://")) else ca["public_base"]
        if "save" in x:
            ca["save"] = bool(x["save"])
        for k, lo, hi in (("keep_days", 1, 3650), ("max_mb", 50, 1000000)):
            if k in x:
                try:
                    ca[k] = max(lo, min(hi, int(x[k])))
                except Exception:
                    pass
        if x.get("shots") in (1, 3, "1", "3"):
            ca["shots"] = int(x["shots"])
        if x.get("img_fmt") in ("flex", "image"):
            ca["img_fmt"] = x["img_fmt"]
        if "tg_chat" in x:
            ca["tg_chat"] = str(x["tg_chat"] or "").strip()[:40]
        if x.get("tg_token"):
            ca["tg_token"] = str(x["tg_token"]).strip()[:120]
        a["cam"] = ca
    if d.get("url"):
        u = str(d["url"]).strip()
        if u.startswith("https://"):
            a["url"] = u[:300]
    rec = list(a["recipients"])
    for i in sorted({int(x) for x in d.get("remove", []) if str(x).isdigit()}, reverse=True):
        if 0 <= i < len(rec):
            rec.pop(i)
    errors = []
    for r in d.get("add", []):
        cid = re.sub(r"\D", "", str(r.get("cid", "")))
        if not valid_cid(cid):
            errors.append("เลขบัตรประชาชนไม่ถูกต้อง")
            continue
        if any(x["cid"] == cid for x in rec):
            continue
        rec.append({"name": str(r.get("name") or "")[:60], "cid": cid})
    a["recipients"] = rec
    config["alert"] = a
    return errors


# --------------------------------------------------------- eWeLink / Sonoff ---
# eWeLink (CoolKit) Open API v2. Needs an App ID / App Secret from https://dev.ewelink.cc .
#  - signed calls:  Authorization: "Sign " + base64(HMAC-SHA256(app_secret, exact JSON body))  + X-CK-Appid
#  - other calls:   Authorization: "Bearer " + access token
#  - login: OAuth2 page https://c2ccdn.coolkit.cc/oauth/index.html (works for normal developer apps)
#           or POST /v2/user/login with email/phone + password (only if the App ID is allowed to)
#  - devices: GET /v2/device/thing ; control: POST /v2/device/thing/status {"type":1,"id":..,"params":{..}}
# Tokens and keys live only in config.json on this PC. The account password is never stored.
import base64
import hashlib
import hmac
import random
import string
from urllib.parse import urlencode, quote

EWL_DEFAULTS = {"enabled": False, "app_id": "", "app_secret": "", "region": "as", "api_base": "",
                "at": "", "rt": "", "at_time": 0, "account": "", "poll_sec": 60, "devices": {}}
EWL_DEV_DEFAULTS = {"show": False, "role": "sensor", "label": "", "temp_warn": 27.0, "temp_crit": 30.0,
                    "hum_warn": 70.0, "hum_low": 0.0, "alert": True, "no_recover": False, "no_offline": False}
ewl_cache = {"devices": [], "updated": 0, "error": "", "busy": False}
ewl_states = {}        # deviceid -> {"state","desc","since"}  (fed into alerts + incidents)
ewl_oauth_states = {}  # state -> created time
ewl_wake = threading.Event()


def ewl_cfg():
    a = dict(EWL_DEFAULTS)
    a.update(config.get("ewelink") or {})
    return a


def ewl_save(a):
    with lock:
        config["ewelink"] = a
        save_config()


def ewl_base(a):
    if a.get("api_base"):
        return a["api_base"].rstrip("/")
    r = a.get("region") or "as"
    return f"https://{r}-apia.coolkit.{'cn' if r == 'cn' else 'cc'}"


def ewl_sign(data, secret):
    if isinstance(data, str):
        data = data.encode("utf-8")
    return base64.b64encode(hmac.new(secret.encode("utf-8"), data, hashlib.sha256).digest()).decode()


def ewl_req(a, method, path, body=None, params=None, signed=False, base=None):
    url = (base or ewl_base(a)) + path + (("?" + urlencode(params)) if params else "")
    data = None if body is None else json.dumps(body, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    headers = {"Content-Type": "application/json", "X-CK-Appid": a["app_id"],
               "X-CK-Nonce": "".join(random.choice(string.ascii_lowercase + string.digits) for _ in range(8)),
               "Date": str(int(time.time() * 1000))}
    headers["Authorization"] = ("Sign " + ewl_sign(data or b"", a["app_secret"])) if signed else ("Bearer " + a.get("at", ""))
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    try:
        with https_open(req, timeout=20) as r:
            return json.loads(r.read().decode("utf-8", "ignore") or "{}")
    except urllib.error.HTTPError as e:
        try:
            return json.loads(e.read().decode("utf-8", "ignore") or "{}")
        except Exception:
            return {"error": e.code, "msg": str(e.reason)}
    except Exception as e:
        return {"error": -1, "msg": f"เชื่อมต่อ eWeLink ไม่ได้: {e}"}


def ewl_password_login(account, password, cc):
    a = ewl_cfg()
    if not (a["app_id"] and a["app_secret"]):
        return False, "ยังไม่ได้ใส่ App ID / App Secret"
    body = {"countryCode": cc or "+66", "password": password}
    body["email" if "@" in account else "phoneNumber"] = account if "@" in account else (
        account if account.startswith("+") else (cc or "+66") + account.lstrip("0"))
    for _ in range(2):
        res = ewl_req(a, "POST", "/v2/user/login", body, signed=True)
        if res.get("error") == 10004 and (res.get("data") or {}).get("region"):
            a["region"] = res["data"]["region"]          # account lives in another region: retry there
            continue
        break
    if res.get("error") != 0:
        return False, f"{res.get('error')} {res.get('msg', '')}".strip()
    d = res.get("data") or {}
    a.update(at=d.get("at", ""), rt=d.get("rt", ""), at_time=time.time(), account=account,
             region=d.get("region") or a["region"], enabled=True)
    ewl_save(a)
    ewl_wake.set()
    return True, "เข้าสู่ระบบสำเร็จ"


def ewl_oauth_url(redirect_url):
    a = ewl_cfg()
    if not (a["app_id"] and a["app_secret"]):
        return None
    seq = str(int(time.time() * 1000))
    state = new_id() + new_id()
    ewl_oauth_states[state] = time.time()
    params = [("clientId", a["app_id"]), ("redirectUrl", redirect_url), ("grantType", "authorization_code"),
              ("state", state), ("nonce", new_id()), ("seq", seq),
              ("authorization", ewl_sign(f"{a['app_id']}_{seq}", a["app_secret"]))]
    return "https://c2ccdn.coolkit.cc/oauth/index.html?" + "&".join(f"{k}={quote(v, safe='')}" for k, v in params)


def ewl_oauth_callback(code, region, state, redirect_url):
    made = ewl_oauth_states.pop(state, None) if state else None
    if not made or time.time() - made > 900:
        return False, "ลิงก์หมดอายุหรือไม่ตรง (กลับไปกดเชื่อมบัญชี eWeLink ใหม่อีกครั้ง)"
    a = ewl_cfg()
    if region:
        a["region"] = region
    body = {"redirectUrl": redirect_url, "code": code, "grantType": "authorization_code"}
    res = ewl_req(a, "POST", "/v2/user/oauth/token", body, signed=True)
    if res.get("error") != 0:
        return False, f"{res.get('error')} {res.get('msg', '')}".strip()
    d = res.get("data") or {}
    u = d.get("user") or {}
    a.update(at=d.get("accessToken", ""), rt=d.get("refreshToken", ""), at_time=time.time(), enabled=True,
             account=u.get("email") or u.get("phoneNumber") or "eWeLink")
    ewl_save(a)
    ewl_wake.set()
    return True, "เชื่อมบัญชีสำเร็จ"


def ewl_refresh(a):
    res = ewl_req(a, "POST", "/v2/user/refresh", {"rt": a["rt"]}, signed=True)
    if res.get("error") == 0:
        d = res.get("data") or {}
        a.update(at=d.get("at", a["at"]), rt=d.get("rt", a["rt"]), at_time=time.time())
        ewl_save(a)
        return True
    return False


def _num(v):
    try:
        f = float(v)
    except Exception:
        return None
    return f


def ewl_parse(item):
    d = item.get("itemData") or {}
    p = d.get("params") or {}
    extra = d.get("extra") or {}
    temp = _num(p.get("currentTemperature"))
    hum = _num(p.get("currentHumidity"))
    if temp is None and "temperature" in p:          # Zigbee SNZB-02 style: 2690 = 26.90 °C
        temp = _num(p.get("temperature"))
        if temp is not None and abs(temp) >= 100:
            temp = temp / 100
    if hum is None and "humidity" in p:
        hum = _num(p.get("humidity"))
        if hum is not None and hum > 100:
            hum = hum / 100
    if temp is not None and temp <= -1000:
        temp = None
    outlets = None
    if isinstance(p.get("switches"), list):
        outlets = [{"outlet": s.get("outlet", i), "on": s.get("switch") == "on"} for i, s in enumerate(p["switches"])]
    sw = p.get("switch") if p.get("switch") in ("on", "off") else (p.get("power") if p.get("power") in ("on", "off") else None)
    return {"id": d.get("deviceid", ""), "name": d.get("name", ""), "online": bool(d.get("online")),
            "model": extra.get("model") or d.get("productModel") or "", "uiid": extra.get("uiid"),
            "temp": None if temp is None else round(temp, 1), "hum": None if hum is None else round(hum, 1),
            "switch": sw, "power_key": "power" if "power" in p and "switch" not in p else "switch",
            "outlets": outlets, "battery": p.get("battery")}


def ewl_fetch():
    a = ewl_cfg()
    if not a["at"]:
        return
    if a["rt"] and time.time() - a.get("at_time", 0) > 20 * 86400:   # access token lasts 30 days
        ewl_refresh(a)
        a = ewl_cfg()
    things, begin = [], -99999
    for _ in range(20):
        res = ewl_req(a, "GET", "/v2/device/thing", params={"num": 30, "beginIndex": begin})
        if res.get("error") in (401, 402) and a["rt"] and ewl_refresh(a):
            a = ewl_cfg()
            continue
        if res.get("error") != 0:
            ewl_cache["error"] = f"{res.get('error')} {res.get('msg', '')}".strip()
            return
        lst = (res.get("data") or {}).get("thingList") or []
        things += lst
        if not lst or len(things) >= (res.get("data") or {}).get("total", 0):
            break
        begin = lst[-1].get("index", begin)
    devs = [ewl_parse(t) for t in things if t.get("itemType") in (1, 2) and (t.get("itemData") or {}).get("deviceid")]
    with lock:
        ewl_cache.update(devices=devs, updated=time.time(), error="")
        ewl_evaluate()


def ewl_evaluate():
    """Turn sensor readings into green / yellow / red, for incidents and MOPH alerts."""
    a = ewl_cfg()
    now = time.time()
    seen = set()
    for dv in ewl_cache["devices"]:
        s = dict(EWL_DEV_DEFAULTS)
        s.update((a["devices"] or {}).get(dv["id"], {}))
        if not s["show"] or s["role"] == "switch":
            continue
        seen.add(dv["id"])
        label = s["label"] or dv["name"]
        st, why = "green", []
        if not dv["online"] and (s.get("no_offline") or not a.get("offline_alert", True)):
            # offline / back online is not reported for this device: keep the last state, so nothing is sent
            pv = ewl_states.get(dv["id"]) or {}
            prev_st = pv.get("state", "green") if "ออฟไลน์" not in pv.get("desc", "") else "green"
            st, why = prev_st, ["อุปกรณ์ออฟไลน์ (ตั้งไว้ไม่แจ้งเตือน)"]
        elif not dv["online"]:
            st, why = "yellow", ["อุปกรณ์ออฟไลน์"]
        else:
            t, h = dv["temp"], dv["hum"]
            if t is not None and t >= s["temp_crit"]:
                st = "red"; why.append(f"อุณหภูมิ {t}°C (เกิน {s['temp_crit']:g}°C)")
            elif t is not None and t >= s["temp_warn"]:
                st = "yellow"; why.append(f"อุณหภูมิ {t}°C (เกิน {s['temp_warn']:g}°C)")
            if h is not None and s["hum_warn"] and h >= s["hum_warn"]:
                st = "red" if st == "red" else "yellow"; why.append(f"ความชื้น {h}% (เกิน {s['hum_warn']:g}%)")
            if h is not None and s["hum_low"] and h <= s["hum_low"]:
                st = "red" if st == "red" else "yellow"; why.append(f"ความชื้น {h}% (ต่ำกว่า {s['hum_low']:g}%)")
        prev = ewl_states.get(dv["id"], {})
        ewl_states[dv["id"]] = {"state": st, "label": label, "alert": s["alert"], "no_recover": s.get("no_recover", False),
                                "desc": ", ".join(why) or f"อุณหภูมิ {dv['temp']}°C ความชื้น {dv['hum']}%",
                                "since": prev.get("since") if prev.get("state") == st else now}
        sync_incident("e:" + dv["id"], st == "red", ewl_states[dv["id"]]["since"],
                      {"kind": "service", "name": label, "ip": "eWeLink", "group": "ห้อง Server",
                       "service": "อุณหภูมิ/ความชื้น", "port": "", "os": "sensor"}, now)
    for k in list(ewl_states):
        if k not in seen:
            ewl_states.pop(k)


def ewl_control(device_id, on, outlet=None):
    a = ewl_cfg()
    if not a["at"]:
        return False, "ยังไม่ได้เชื่อมบัญชี eWeLink"
    dv = next((x for x in ewl_cache["devices"] if x["id"] == device_id), None)
    if not dv:
        return False, "ไม่พบอุปกรณ์"
    val = "on" if on else "off"
    if dv["outlets"] is not None:
        params = {"switches": [{"switch": val, "outlet": int(outlet or 0)}]}
    else:
        params = {dv["power_key"]: val}
    res = ewl_req(a, "POST", "/v2/device/thing/status", {"type": 1, "id": device_id, "params": params})
    if res.get("error") in (401, 402) and a["rt"] and ewl_refresh(a):
        res = ewl_req(ewl_cfg(), "POST", "/v2/device/thing/status", {"type": 1, "id": device_id, "params": params})
    ok = res.get("error") == 0
    label = ((a["devices"] or {}).get(device_id) or {}).get("label") or dv["name"]
    add_event("green" if ok else "red", f"สั่ง{'เปิด' if on else 'ปิด'} {label} {'สำเร็จ' if ok else 'ไม่สำเร็จ'}")
    if ok:
        if dv["outlets"] is not None:
            for o in dv["outlets"]:
                if o["outlet"] == int(outlet or 0):
                    o["on"] = on
        else:
            dv["switch"] = val
        threading.Timer(3, ewl_wake.set).start()
    return ok, "สำเร็จ" if ok else f"{res.get('error')} {res.get('msg', '')}".strip()


def ewl_loop():
    while True:
        a = ewl_cfg()
        if a["enabled"] and a["at"]:
            try:
                ewl_fetch()
            except Exception as e:
                ewl_cache["error"] = str(e)
        else:
            ewl_states.clear()
        ewl_wake.wait(max(20, int(a.get("poll_sec") or 60)))
        ewl_wake.clear()


def ewl_public():
    a = ewl_cfg()
    devs = []
    for dv in ewl_cache["devices"]:
        s = dict(EWL_DEV_DEFAULTS)
        s.update((a["devices"] or {}).get(dv["id"], {}))
        devs.append(dict(dv, settings=s, state=(ewl_states.get(dv["id"]) or {}).get("state")))
    return {"enabled": a["enabled"], "app_id": mask_key(a["app_id"]), "secret_set": bool(a["app_secret"]),
            "region": a["region"], "connected": bool(a["at"]), "account": a["account"],
            "poll_sec": a["poll_sec"], "offline_alert": a.get("offline_alert", True), "updated": ewl_cache["updated"], "error": ewl_cache["error"], "devices": devs}


def ewl_cards():
    """Small view of the devices chosen for the topology page (no keys, no tokens)."""
    a = ewl_cfg()
    out = []
    for dv in ewl_cache["devices"]:
        s = dict(EWL_DEV_DEFAULTS)
        s.update((a["devices"] or {}).get(dv["id"], {}))
        if not s["show"]:
            continue
        st = (ewl_states.get(dv["id"]) or {})
        out.append({"id": dv["id"], "label": s["label"] or dv["name"], "role": s["role"], "online": dv["online"],
                    "temp": dv["temp"], "hum": dv["hum"], "switch": dv["switch"], "outlets": dv["outlets"],
                    "state": st.get("state") or ("green" if dv["online"] else "yellow"), "desc": st.get("desc", ""),
                    "temp_warn": s["temp_warn"], "temp_crit": s["temp_crit"], "hum_warn": s["hum_warn"]})
    return {"connected": bool(a["enabled"] and a["at"]), "updated": ewl_cache["updated"],
            "error": ewl_cache["error"], "devices": out}


def ewl_update(d):
    a = ewl_cfg()
    if "enabled" in d:
        a["enabled"] = bool(d["enabled"])
    if d.get("app_id"):
        a["app_id"] = str(d["app_id"]).strip()[:100]
    if d.get("app_secret"):
        a["app_secret"] = str(d["app_secret"]).strip()[:200]
    if d.get("region") in ("as", "eu", "us", "cn"):
        a["region"] = d["region"]
    if "offline_alert" in d:
        a["offline_alert"] = bool(d["offline_alert"])
    if "poll_sec" in d:
        try:
            a["poll_sec"] = max(20, min(3600, int(d["poll_sec"])))
        except Exception:
            pass
    devs = dict(a.get("devices") or {})
    for did, s in (d.get("devices") or {}).items():
        cur = dict(EWL_DEV_DEFAULTS)
        cur.update(devs.get(did, {}))
        for k in ("show", "alert", "no_recover", "no_offline"):
            if k in s:
                cur[k] = bool(s[k])
        if s.get("role") in ("sensor", "switch", "both"):
            cur["role"] = s["role"]
        if "label" in s:
            cur["label"] = str(s["label"] or "")[:60]
        for k in ("temp_warn", "temp_crit", "hum_warn", "hum_low"):
            if k in s and _num(s[k]) is not None:
                cur[k] = _num(s[k])
        devs[str(did)[:40]] = cur
    a["devices"] = devs
    if d.get("logout"):
        a.update(at="", rt="", account="", enabled=False)
        ewl_cache.update(devices=[], error="")
        ewl_states.clear()
    config["ewelink"] = a


# ------------------------------------------------------------- IP cameras ---
# View only: nothing is recorded. A camera is a host with os "camera" and a "cam" block:
#   {"brand","port","path","user","pass","detect":{...}}   (stored in the encrypted config only)
# The browser never gets the camera password: pictures go through /api/cam/<id>/snap.jpg on this server.
# People detection uses the camera's OWN analytics through ONVIF events (no extra Python packages):
# turn on "Human / Person / Intrusion / Line crossing" (or Motion) detection in the camera's web page.
import urllib.parse
import xml.etree.ElementTree as ET

CAM_BRANDS = {
    "auto": [],
    "onvif": [],
    "uniview": ["/images/snapshot.jpg", "/LAPI/V1.0/Channels/0/Media/Video/Streams/0/Snapshot"],
    "hikvision": ["/ISAPI/Streaming/channels/101/picture", "/Streaming/channels/1/picture"],
    "dahua": ["/cgi-bin/snapshot.cgi"],
    "axis": ["/axis-cgi/jpg/image.cgi"],
    "custom": [],
}
CAM_DETECT_DEFAULTS = {"enabled": False, "kind": "person", "cooldown_min": 5, "start": "", "end": "",
                       "location": "", "message": "🚶 พบคนเดินที่ {location} ({camera}) เวลา {time}"}
CAMALERT_DEFAULTS = {"notify": True, "alert": False, "tunnel": False, "img_fmt": "flex", "shots": 3, "save": True, "keep_days": 30, "max_mb": 2000, "public_base": "", "tg_enabled": False, "tg_token": "", "tg_chat": ""}
cam_cache = {}        # hid -> {"img": bytes, "t": time, "err": str}
cam_onvif = {}        # hid -> {"media": url, "events": url, "snap": url, "profile": token, "t": time}
cam_last_alert = {}   # hid -> time of last people alert (cooldown)
cam_threads = {}      # hid -> {"stop": Event, "sig": str}
cam_public = {}       # token -> (jpeg bytes, expires)  photos for LINE image messages, memory only
cam_sem = threading.Semaphore(8)
cam_events = []       # recent detections (no pictures kept)
cam_raw = {}          # hid -> last raw events from the camera (diagnostics, memory only)
cam_lastdet = {}      # hid -> {"t", "why"}  what happened with the last detection


def cam_hosts():
    out = []
    for g in config.get("groups", []):
        for h in g.get("hosts", []):
            if h.get("os") == "camera":
                out.append((g, h))
    return out


def cam_cfg(h):
    c = {"brand": "auto", "port": 80, "path": "", "user": "", "pass": ""}
    c.update(h.get("cam") or {})
    d = dict(CAM_DETECT_DEFAULTS)
    d.update(c.get("detect") or {})
    c["detect"] = d
    return c


def camalert_cfg():
    a = dict(CAMALERT_DEFAULTS)
    a.update((config.get("alert") or {}).get("cam") or {})
    return a


def _opener(user, pw, url):
    hs = []
    if user:
        mgr = urllib.request.HTTPPasswordMgrWithDefaultRealm()
        u = urlparse(url)
        mgr.add_password(None, f"{u.scheme}://{u.netloc}/", user, pw)
        hs = [urllib.request.HTTPDigestAuthHandler(mgr), urllib.request.HTTPBasicAuthHandler(mgr)]
    return urllib.request.build_opener(urllib.request.ProxyHandler({}), *hs)   # cameras are on the LAN: never via a proxy


def _base(ip, port):
    ip = ip.strip()
    if ip.startswith("http"):
        return ip.rstrip("/")
    return f"http://{ip}" + ("" if int(port or 80) == 80 else f":{int(port)}")


def http_get(url, user, pw, timeout=6):
    try:
        with _opener(user, pw, url).open(url, timeout=timeout) as r:
            return r.status, r.headers.get("Content-Type", ""), r.read(8 * 1024 * 1024)
    except urllib.error.HTTPError as e:
        return e.code, "", b""
    except Exception as e:
        return 0, str(e), b""


# ---- ONVIF (SOAP + WS-Security UsernameToken digest)
NS = {"s": "http://www.w3.org/2003/05/soap-envelope", "tt": "http://www.onvif.org/ver10/schema",
      "tds": "http://www.onvif.org/ver10/device/wsdl", "trt": "http://www.onvif.org/ver10/media/wsdl",
      "tev": "http://www.onvif.org/ver10/events/wsdl", "wsnt": "http://docs.oasis-open.org/wsn/b-2",
      "wsa": "http://www.w3.org/2005/08/addressing"}


def _wsse(user, pw):
    if not user:
        return ""
    nonce = secrets.token_bytes(16)
    created = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    digest = base64.b64encode(hashlib.sha1(nonce + created.encode() + pw.encode()).digest()).decode()
    return ('<Security s:mustUnderstand="1" xmlns="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-secext-1.0.xsd">'
            f'<UsernameToken><Username>{xesc(user)}</Username>'
            '<Password Type="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-username-token-profile-1.0#PasswordDigest">'
            f'{digest}</Password><Nonce EncodingType="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-soap-message-security-1.0#Base64Binary">'
            f'{base64.b64encode(nonce).decode()}</Nonce>'
            f'<Created xmlns="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-utility-1.0.xsd">{created}</Created>'
            '</UsernameToken></Security>')


def onvif_call(url, user, pw, body, extra_header="", timeout=8):
    env = (f'<?xml version="1.0" encoding="UTF-8"?><s:Envelope xmlns:s="{NS["s"]}" xmlns:wsa="{NS["wsa"]}">'
           f'<s:Header>{_wsse(user, pw)}{extra_header}</s:Header><s:Body>{body}</s:Body></s:Envelope>')
    req = urllib.request.Request(url, data=env.encode(), method="POST",
                                 headers={"Content-Type": "application/soap+xml; charset=utf-8"})
    try:
        with _opener(user, pw, url).open(req, timeout=timeout) as r:
            onvif_err.pop(url, None)
            return ET.fromstring(r.read())
    except urllib.error.HTTPError as e:
        try:
            root = ET.fromstring(e.read())
            onvif_err[url] = _fault_text(root) or f"HTTP {e.code}"
            return root
        except Exception:
            onvif_err[url] = f"HTTP {e.code}"
            return None
    except Exception as e:
        onvif_err[url] = f"ติดต่อกล้องไม่ได้ ({getattr(e, 'reason', e)})"
        return None


onvif_err = {}     # url -> last error text (for the camera diagnostic)


def _fault_text(root):
    """Text of a SOAP Fault (Code/Subcode/Reason), or ''."""
    if root is None:
        return ""
    parts = []
    for el in root.iter():
        tag = el.tag.split("}")[-1]
        if tag in ("Value", "Text", "Reason") and el.text and el.text.strip():
            parts.append(el.text.strip().split(":")[-1])
    return " / ".join(dict.fromkeys(parts))[:160] if any(el.tag.endswith("Fault") for el in root.iter()) else ""


def evt_reason(url, base):
    """Thai explanation for a failed ONVIF event step, with what to do."""
    e = onvif_err.get(url, "")
    if re.search(r"NotAuthorized|Sender|401|auth", e, re.I):
        return (f"{base}: กล้องไม่ยอมรับชื่อผู้ใช้/รหัส ONVIF ({e}) · ตรวจรหัสในโปรแกรมให้ตรงกับผู้ใช้ ONVIF ในกล้อง "
                "และตั้งเวลากล้องให้ตรงกับเครื่องนี้ (System › Date and Time › ซิงก์กับ NTP หรือกับคอมพิวเตอร์) เพราะ ONVIF จะไม่ยอมถ้าเวลาต่างกันมาก")
    if re.search(r"MaxPullPoints|ResourceUnknown|limit|Subscri|Unable", e, re.I):
        return (f"{base}: กล้องมีการสมัครรับเหตุการณ์ค้างอยู่เต็มแล้ว ({e}) · เกิดได้หลังปิด-เปิดโปรแกรมหลายครั้ง "
                "รอ 3-10 นาทีจะว่างเอง หรือรีสตาร์ทกล้อง โปรแกรมจะลองใหม่ให้อัตโนมัติ")
    if e.startswith("ติดต่อกล้องไม่ได้"):
        return f"{base}: {e} · ตรวจว่ากล้องเปิดอยู่และ HTTP Port ถูกต้อง"
    return f"{base}{': ' + e if e else ''} · โปรแกรมจะลองใหม่อัตโนมัติ ถ้าไม่หายให้รีสตาร์ทกล้อง หรือใช้ทางสำรอง HTTP Notification"


def _find(root, path):
    el = root.find(path, NS) if root is not None else None
    return el.text.strip() if el is not None and el.text else ""


def onvif_discover(hid, ip, port, user, pw, force=False):
    info = cam_onvif.get(hid)
    if info and not force and time.time() - info["t"] < 3600:
        return info
    caps = None
    for path in ("/onvif/device_service", "/onvif/services", "/onvif/Device", "/onvif/device"):
        dev = _base(ip, port) + path
        caps = onvif_call(dev, user, pw, '<GetCapabilities xmlns="http://www.onvif.org/ver10/device/wsdl"><Category>All</Category></GetCapabilities>')
        if caps is not None and caps.find(".//tds:GetCapabilitiesResponse", NS) is not None:
            onvif_err.pop(_base(ip, port) + "/onvif/device_service", None)
            break
        if not re.search(r"404|ActionNotSupported", onvif_err.get(dev, "")):
            break
        caps = None
    if caps is None:
        return None
    media = _find(caps, ".//tt:Media/tt:XAddr")
    evts = _find(caps, ".//tt:Events/tt:XAddr")
    info = {"media": media, "events": evts, "snap": "", "profile": "", "t": time.time()}
    if media:
        pr = onvif_call(media, user, pw, '<GetProfiles xmlns="http://www.onvif.org/ver10/media/wsdl"/>')
        prof = pr.find(".//trt:Profiles", NS) if pr is not None else None
        if prof is not None:
            info["profile"] = prof.get("token", "")
            su = onvif_call(media, user, pw, '<GetSnapshotUri xmlns="http://www.onvif.org/ver10/media/wsdl">'
                            f'<ProfileToken>{xesc(info["profile"])}</ProfileToken></GetSnapshotUri>')
            info["snap"] = _find(su, ".//tt:Uri")
    if not (media or evts):
        return None
    cam_onvif[hid] = info
    return info


def cam_snapshot_urls(hid, h):
    c = cam_cfg(h)
    base = _base(h.get("ip", ""), c["port"])
    if c["brand"] == "custom":
        p = c["path"] or "/"
        return [p if p.startswith("http") else base + (p if p.startswith("/") else "/" + p)]
    urls = []
    if c.get("resolved"):
        urls.append(c["resolved"])
    if c["brand"] in ("auto", "onvif"):
        info = onvif_discover(hid, h.get("ip", ""), c["port"], c["user"], c["pass"])
        if info and info.get("snap"):
            urls.append(info["snap"])
    paths = CAM_BRANDS.get(c["brand"]) or ([] if c["brand"] == "onvif" else
                                           sum((v for k, v in CAM_BRANDS.items() if v), []))
    urls += [base + p for p in paths]
    seen, out = set(), []
    for u in urls:
        if u and u not in seen:
            seen.add(u)
            out.append(u)
    return out


def cam_fetch(hid, h, max_age=2.0):
    """Returns (jpeg bytes or None, error text). Cached so many screens do not overload the camera."""
    now = time.time()
    cc = cam_cache.get(hid)
    if cc and cc.get("t"):
        if cc.get("err") and now - cc["t"] < max(max_age, 5):      # failed a moment ago: do not hammer it
            return None, cc["err"]
        if not cc.get("err") and cc.get("img") is not None and now - cc["t"] < max_age:
            return cc["img"], ""
    c = cam_cfg(h)
    err = "ไม่พบ URL ภาพนิ่งของกล้อง"
    with cam_sem:
        for url in cam_snapshot_urls(hid, h):
            code, ctype, data = http_get(url, c["user"], c["pass"])
            if code == 200 and data[:2] == b"\xff\xd8":
                if c.get("resolved") != url:
                    with lock:
                        h.setdefault("cam", {})["resolved"] = url
                        save_config()
                cam_cache[hid] = dict(cam_cache.get(hid) or {}, img=data, t=time.time(), err="")
                return data, ""
            e2 = ("ชื่อผู้ใช้หรือรหัสผ่านกล้องไม่ถูกต้อง (401)" if code == 401 else
                  f"กล้องตอบ {code}" if code else
                  "เชื่อมต่อกล้องไม่ได้ (กล้องปิดอยู่ หรือ IP/Port ไม่ถูกต้อง)" if "refused" in ctype or "unreachable" in ctype.lower() else
                  "กล้องไม่ตอบ (หมดเวลา)" if "timed out" in ctype else f"เชื่อมต่อกล้องไม่ได้: {ctype[:80]}")
            if "401" not in err:
                err = e2
    cam_cache[hid] = dict(cc or {}, img=(cc or {}).get("img"), t=time.time(), err=err)
    return None, err


def cam_public_view(h):
    """Camera settings for the browser: never the password."""
    c = cam_cfg(h)
    return {"brand": c["brand"], "port": c["port"], "path": c["path"], "user": c["user"],
            "pass_set": bool(c["pass"]), "detect": c["detect"], "resolved": bool(c.get("resolved")),
            "hide_viewer": bool(c.get("hide_viewer"))}


def cam_update(h, d):
    if not isinstance(d, dict):
        return
    c = dict(h.get("cam") or {})
    if d.get("brand") in CAM_BRANDS:
        if c.get("brand") != d["brand"]:
            c.pop("resolved", None)
        c["brand"] = d["brand"]
    for k, n in (("path", 300), ("user", 80)):
        if k in d:
            c[k] = str(d[k] or "").strip()[:n]
    if d.get("pass"):
        c["pass"] = str(d["pass"])[:120]
    if "hide_viewer" in d:
        c["hide_viewer"] = bool(d["hide_viewer"])
    if "port" in d:
        try:
            c["port"] = max(1, min(65535, int(d["port"])))
        except Exception:
            pass
    if isinstance(d.get("detect"), dict):
        det = dict(CAM_DETECT_DEFAULTS)
        det.update(c.get("detect") or {})
        x = d["detect"]
        if "enabled" in x:
            det["enabled"] = bool(x["enabled"])
        if x.get("kind") in ("person", "any", "all"):
            det["kind"] = x["kind"]
        if "cooldown_min" in x:
            try:
                det["cooldown_min"] = max(0, min(1440, int(x["cooldown_min"])))
            except Exception:
                pass
        for k in ("start", "end"):
            if k in x:
                v = str(x[k] or "").strip()
                det[k] = v if re.fullmatch(r"([01]\d|2[0-3]):[0-5]\d", v) else ""
        if "location" in x:
            det["location"] = str(x["location"] or "").strip()[:100]
        if "message" in x:
            det["message"] = str(x["message"] or "")[:300] or CAM_DETECT_DEFAULTS["message"]
        c["detect"] = det
    if not c.get("push"):
        c["push"] = secrets.token_urlsafe(12)
    h["cam"] = c
    cam_cache.pop(h["id"], None)
    cam_onvif.pop(h["id"], None)


def hidden_cams():
    """ids of cameras ticked "ซ่อนจากผู้ชม" (viewers never get anything about them)."""
    return {h["id"] for g, h in cam_hosts() if (h.get("cam") or {}).get("hide_viewer")}


def hidden_names():
    return [h.get("name", "") for g, h in cam_hosts() if (h.get("cam") or {}).get("hide_viewer") and h.get("name")]


def public_groups(hide=()):
    """config groups for /api/state with camera passwords removed (and hidden cameras left out for viewers)."""
    out = []
    for g in config["groups"]:
        g2 = dict(g)
        hosts = []
        for h in g["hosts"]:
            if h["id"] in hide:
                continue
            if h.get("cam"):
                h = dict(h)
                h["cam"] = cam_public_view(h)
            hosts.append(h)
        g2["hosts"] = hosts
        if hide and g["hosts"] and not hosts and not g.get("ip"):
            continue                    # a camera group whose cameras are all hidden: viewers don't see it at all
        out.append(g2)
    return out


# ---- people detection through the camera's ONVIF events
PERSON_RE = re.compile(r"human|person|people|pedestrian|intrusion|linecross|line_cross|tripwire|fielddetector|"
                       r"crossline|linedetector|regionentr|objectdetect|objectsinside|smartdetect|"
                       r"fielddetection|linedetection|regionexit|humandetect|targettype=human", re.I)
MOTION_RE = re.compile(r"motion|\bvmd\b", re.I)
TRUE_VALUES = {"true", "1", "on", "active", "yes"}


def _in_window(det):
    if not (det["start"] and det["end"]):
        return True
    now = time.strftime("%H:%M")
    s, e = det["start"], det["end"]
    return s <= now < e if s <= e else (now >= s or now < e)     # e.g. 18:00-06:00 crosses midnight


def event_messages(root):
    """All NotificationMessages in a PullMessages response as (topic, data items, active)."""
    out = []
    if root is None:
        return out
    for msg in root.iter("{%s}NotificationMessage" % NS["wsnt"]):
        topic_el = msg.find("wsnt:Topic", NS)
        topic = (topic_el.text or "").strip() if topic_el is not None else ""
        items, data = {}, {}
        for part in msg.iter():
            tag = part.tag.split("}")[-1]
            if tag in ("Source", "Data", "Key"):
                for it in part.iter():
                    if it.tag.endswith("SimpleItem") and it.get("Name"):
                        items[it.get("Name")] = it.get("Value") or ""
                        if tag == "Data":
                            data[it.get("Name")] = it.get("Value") or ""
        active = any(v.lower() in TRUE_VALUES for v in data.values()) if data else True
        out.append((topic or ",".join(items), data, active))
    return out


def event_matches(topic, data, active, kind):
    if not active:
        return False
    if kind == "all":
        return True
    text = topic + " " + " ".join(data.keys())
    return bool(PERSON_RE.search(text) or (kind == "any" and MOTION_RE.search(text)))


def parse_events(root, kind):
    """Return list of topic strings that mean 'someone was detected' in a PullMessages response."""
    return [t for t, d, a in event_messages(root) if event_matches(t, d, a, kind)]


def cam_raw_add(hid, topic, detail, active, matched):
    with lock:
        buf = cam_raw.setdefault(hid, [])
        buf.insert(0, {"t": time.time(), "topic": str(topic)[-120:], "data": str(detail)[:160],
                       "active": bool(active), "match": bool(matched)})
        del buf[40:]


def cam_on_detect(hid, topic):
    g, h = find_host(hid)
    if not h:
        return
    c = cam_cfg(h)
    det = c["detect"]
    now = time.time()
    if not _in_window(det):
        cam_lastdet[hid] = {"t": now, "why": f"ตรวจพบ แต่ไม่ส่ง: อยู่นอกช่วงเวลาที่ตั้ง ({det['start']}–{det['end']})"}
        return
    wait = det["cooldown_min"] * 60 - (now - cam_last_alert.get(hid, 0))
    if wait > 0:
        cam_lastdet[hid] = {"t": now, "why": f"ตรวจพบ แต่ไม่ส่ง: รอระยะส่งซ้ำอีก {int(wait // 60)} นาที {int(wait % 60)} วินาที"}
        return
    cam_last_alert[hid] = now
    msg = det["message"].replace("{camera}", h.get("name", "")).replace("{time}", time.strftime("%H:%M:%S")) \
                        .replace("{date}", time.strftime("%d/%m/%Y")).replace("{group}", g.get("name", "")) \
                        .replace("{location}", det.get("location") or h.get("note") or h.get("name", ""))
    ev = {"t": now, "hid": hid, "name": h.get("name", ""), "topic": topic[-80:], "send": "กำลังส่ง…"}
    with lock:
        cam_events.insert(0, ev)
        del cam_events[100:]
    cam_lastdet[hid] = {"t": now, "why": "ตรวจพบ กำลังส่งแจ้งเตือน…"}
    add_event("yellow", f"📷 {h.get('name', '')}: ตรวจพบคน")
    def run():
        shots = cam_burst(hid, h)
        ev["files"] = snaps_save(hid, shots, now)
        res = cam_send_alert(h.get("name", ""), msg, shots)
        ev["send"] = res
        cam_lastdet[hid] = {"t": now, "why": "ตรวจพบ → " + res}
    threading.Thread(target=run, daemon=True).start()


def cam_burst(hid, h):
    """1 or 3 pictures, 1 second apart (setting "shots"). Returns a list of JPEG bytes (may be empty)."""
    n = 3 if camalert_cfg().get("shots", 3) == 3 else 1
    out = []
    for i in range(n):
        if i:
            time.sleep(1)
        img, _ = cam_fetch(hid, h, max_age=0.2)
        if img and (not out or img != out[-1]):
            out.append(img)
    return out


# ---- detection pictures kept as files: snapshots/YYYY-MM-DD/HHMMSS_<camera id>_<n>.jpg
SNAP_DIR = os.path.join(BASE_DIR, "snapshots")
SNAP_FILE_RE = re.compile(r"(\d{6})_([0-9a-f]{8}|test[0-9a-f]*)_(\d)\.jpg")


def snaps_save(hid, imgs, t=None):
    """Write the pictures of one detection. Returns the list of saved names ("YYYY-MM-DD/file.jpg")."""
    if not camalert_cfg().get("save", True) or not imgs:
        return []
    t = t or time.time()
    day = time.strftime("%Y-%m-%d", time.localtime(t))
    d = os.path.join(SNAP_DIR, day)
    out = []
    try:
        os.makedirs(d, exist_ok=True)
        hms = time.strftime("%H%M%S", time.localtime(t))
        for i, x in enumerate(imgs[:3], 1):
            name = f"{hms}_{hid}_{i}.jpg"
            with open(os.path.join(d, name), "wb") as f:
                f.write(x)
            out.append(f"{day}/{name}")
    except OSError as e:
        print(f"  ! บันทึกภาพไม่ได้: {e}")
    return out


def snaps_cleanup():
    """Delete days older than keep_days, then the oldest days while the folder is bigger than max_mb."""
    ca = camalert_cfg()
    if not os.path.isdir(SNAP_DIR):
        return
    days = sorted(n for n in os.listdir(SNAP_DIR) if re.fullmatch(r"\d{4}-\d{2}-\d{2}", n))
    limit = time.strftime("%Y-%m-%d", time.localtime(time.time() - max(1, int(ca.get("keep_days", 30))) * 86400))
    import shutil
    for n in [n for n in days if n < limit]:
        shutil.rmtree(os.path.join(SNAP_DIR, n), ignore_errors=True)
        days.remove(n)
    def size(n):
        p = os.path.join(SNAP_DIR, n)
        return sum(os.path.getsize(os.path.join(p, f)) for f in os.listdir(p) if os.path.isfile(os.path.join(p, f)))
    sizes = {n: size(n) for n in days}
    total, cap = sum(sizes.values()), max(50, int(ca.get("max_mb", 2000))) * 1048576
    while days[:-1] and total > cap:          # never deletes today
        n = days.pop(0)
        total -= sizes[n]
        shutil.rmtree(os.path.join(SNAP_DIR, n), ignore_errors=True)


def snaps_list(day, hide=()):
    """Days that have pictures, and the detections of one day grouped by time + camera."""
    days = sorted((n for n in os.listdir(SNAP_DIR) if re.fullmatch(r"\d{4}-\d{2}-\d{2}", n)), reverse=True) \
        if os.path.isdir(SNAP_DIR) else []
    day = day if day in days else (days[0] if days else "")
    names = {h["id"]: (h.get("name", ""), (cam_cfg(h)["detect"].get("location") or "")) for g, h in cam_hosts()}
    groups = {}
    total = 0
    if day:
        for f in sorted(os.listdir(os.path.join(SNAP_DIR, day))):
            m = SNAP_FILE_RE.fullmatch(f)
            if not m or m.group(2).replace("test", "") in hide:
                continue
            total += os.path.getsize(os.path.join(SNAP_DIR, day, f))
            k = (m.group(1), m.group(2))
            g = groups.setdefault(k, {"time": f"{m.group(1)[:2]}:{m.group(1)[2:4]}:{m.group(1)[4:]}", "hid": m.group(2),
                                      "name": names.get(m.group(2), ("ทดสอบส่ง" if m.group(2).startswith("test") else m.group(2), ""))[0],
                                      "location": names.get(m.group(2), ("", ""))[1], "files": []})
            g["files"].append(f"{day}/{f}")
    items = sorted(groups.values(), key=lambda x: x["time"], reverse=True)
    return {"days": days, "day": day, "items": items, "day_mb": round(total / 1048576, 1)}


def cam_channels_text():
    """Empty string when at least one channel can send, else the reason in Thai."""
    a, ca = alert_cfg(), camalert_cfg()
    if ca["notify"] and a["notify_client_key"] and a["notify_secret_key"]:
        return ""
    if ca["alert"] and a["client_key"] and a["secret_key"] and any(valid_cid(r.get("cid", "")) for r in a["recipients"]):
        return ""
    if ca["tg_enabled"] and ca["tg_token"] and ca["tg_chat"]:
        return ""
    why = []
    if ca["notify"] and not a["notify_client_key"]:
        why.append("ติ๊ก MOPH Notify ไว้แต่ยังไม่ได้ใส่คีย์ MOPH Notify")
    if ca["alert"] and not a["client_key"]:
        why.append("ติ๊ก MOPH Alert ไว้แต่ยังไม่ได้ใส่ Client ID/Secret")
    if ca["tg_enabled"] and not (ca["tg_token"] and ca["tg_chat"]):
        why.append("Telegram ยังไม่ครบ (Token/Chat ID)")
    return "ยังไม่ได้ตั้งช่องทางส่งของกล้อง" + (f" ({'; '.join(why)})" if why else "") + \
        " → ไปที่ 🔔 แจ้งเตือน > กล่อง 📷 แจ้งเตือนจากกล้อง"


def cam_send_alert(name, msg, imgs):
    """Send a camera alert on every channel that is set up. imgs: list of JPEG (1-3). Returns a short Thai result line."""
    if isinstance(imgs, (bytes, bytearray)):
        imgs = [imgs]
    imgs = [x for x in (imgs or []) if x][:3]
    img = imgs[0] if imgs else None
    a = alert_cfg()
    ca = camalert_cfg()
    out = []
    none = cam_channels_text()
    if none:
        log_alert(False, f"[กล้อง] {name}: {msg[:80]}", none)
        return "❌ " + none
    if ca["notify"] and a["notify_client_key"]:
        # text and picture go as two separate sends: if LINE refuses the picture, the text still arrives
        nurl = a.get("notify_url") or NOTIFY_URL
        ok, detail = moph_post(nurl, a["notify_client_key"], a["notify_secret_key"],
                               {"messages": [{"type": "text", "text": msg}]}, "MOPH Notify")
        log_alert(ok, f"[กล้อง→Notify ข้อความ] {name}: {msg[:80]}", detail)
        out.append("✅ LINE ข้อความ (MOPH Notify)" if ok else f"❌ MOPH Notify: {detail}")
        base = ca["public_base"] if ca["public_base"].startswith("https://") else \
            (tunnel["url"] if ca["tunnel"] and tunnel["url"] else "")
        if img and base:
            urls = []
            for x in imgs:
                tok = secrets.token_urlsafe(24)
                cam_public[tok] = (x, time.time() + 86400)
                urls.append(base.rstrip("/") + f"/pub/snap/{tok}.jpg")
            url = urls[0]
            if ca.get("img_fmt") == "image":
                pm = {"type": "image", "originalContentUrl": url, "previewImageUrl": url}
            else:   # Flex card: first shot big on top, the next shots smaller side by side, then the text
                def pic(u, ratio="16:9"):
                    return {"type": "image", "url": u, "size": "full", "aspectRatio": ratio, "aspectMode": "cover",
                            "action": {"type": "uri", "uri": u}}
                body = []
                if len(urls) > 1:
                    body.append({"type": "box", "layout": "horizontal", "spacing": "sm",
                                 "contents": [pic(u) for u in urls[1:]]})
                    body.append({"type": "text", "text": f"ภาพต่อเนื่อง {len(urls)} ช็อต ห่างกัน 1 วินาที (แตะเพื่อดูภาพใหญ่)",
                                 "size": "xxs", "color": "#888888", "margin": "sm", "wrap": True})
                body.append({"type": "text", "text": msg[:1000] or name, "wrap": True, "size": "sm", "margin": "md",
                             "weight": "bold"})
                pm = {"type": "flex", "altText": msg[:390] or "ภาพจากกล้อง",
                      "contents": {"type": "bubble", "size": "giga", "hero": pic(url),
                                   "body": {"type": "box", "layout": "vertical", "paddingAll": "12px", "contents": body}}}
            ok2, detail2 = moph_post(nurl, a["notify_client_key"], a["notify_secret_key"], {"messages": [pm]}, "MOPH Notify")
            log_alert(ok2, f"[กล้อง→Notify รูป {pm['type']}] {name}: {url}", detail2)
            out.append(f"✅ รูป {len(urls)} ช็อต" if ok2 else f"❌ รูป: {detail2}")
        elif img:
            out.append("(ไม่มีรูป: " + (tunnel["msg"] if ca["tunnel"] else "ยังไม่ได้เปิด Cloudflare Tunnel หรือใส่ที่อยู่ HTTPS") + ")")
    if ca["alert"] and a["client_key"]:
        ok, detail = moph_send("📷 " + name, [msg], a)
        log_alert(ok, f"[กล้อง→Alert] {name}: {msg[:80]}", detail)
        out.append("✅ หมอพร้อม (MOPH Alert)" if ok else f"❌ MOPH Alert: {detail}")
    if ca["tg_enabled"] and ca["tg_token"] and ca["tg_chat"]:
        ok, detail = telegram_send(ca["tg_token"], ca["tg_chat"], msg, img, ca.get("tg_base") or "https://api.telegram.org")
        log_alert(ok, f"[กล้อง→Telegram] {name}: {msg[:80]}", detail)
        out.append(("✅ Telegram" + (" +รูป" if img else "")) if ok else f"❌ Telegram: {detail}")
    for k in [k for k, (_, exp) in cam_public.items() if exp < time.time()]:
        cam_public.pop(k, None)
    return " · ".join(out)


def telegram_send(token, chat, text, img=None, base="https://api.telegram.org"):
    """Telegram Bot API: sendPhoto uploads the picture itself (no public URL needed)."""
    try:
        if img:
            bnd = "----tm" + secrets.token_hex(8)
            parts = []
            for k, v in (("chat_id", chat), ("caption", text[:1000])):
                parts.append(f'--{bnd}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode())
            parts.append(f'--{bnd}\r\nContent-Disposition: form-data; name="photo"; filename="snap.jpg"\r\n'
                         'Content-Type: image/jpeg\r\n\r\n'.encode() + img + b"\r\n")
            parts.append(f"--{bnd}--\r\n".encode())
            req = urllib.request.Request(f"{base}/bot{token}/sendPhoto", data=b"".join(parts), method="POST",
                                         headers={"Content-Type": f"multipart/form-data; boundary={bnd}"})
        else:
            req = urllib.request.Request(f"{base}/bot{token}/sendMessage", method="POST",
                                         data=json.dumps({"chat_id": chat, "text": text}).encode(),
                                         headers={"Content-Type": "application/json"})
        with https_open(req, timeout=20) as r:
            res = json.loads(r.read() or b"{}")
        return bool(res.get("ok")), "200 OK" if res.get("ok") else str(res.get("description", ""))[:120]
    except urllib.error.HTTPError as e:
        try:
            return False, str(json.loads(e.read()).get("description", e.code))[:120]
        except Exception:
            return False, str(e.code)
    except Exception as e:
        return False, f"เชื่อมต่อ Telegram ไม่ได้: {e}"


# ---- Hikvision: ISAPI alert stream (the camera's own event channel, more reliable than ONVIF on Hikvision)
HIK_IGNORE = {"videoloss"}          # sent every few seconds as a heartbeat
isapi_no = {}                       # hid -> time ISAPI was found missing (retry after an hour)


def _hik_parse(xml_text):
    """One <EventNotificationAlert> -> (topic, data dict, active)."""
    def tag(name):
        m = re.search(rf"<{name}>([^<]*)</{name}>", xml_text, re.I)
        return m.group(1).strip() if m else ""
    et = tag("eventType")
    state = tag("eventState").lower()
    data = {k: v for k, v in (("eventDescription", tag("eventDescription")), ("targetType", tag("targetType")),
                              ("detectionTarget", tag("detectionTarget")), ("channelID", tag("channelID"))) if v}
    tt = (data.get("targetType") or data.get("detectionTarget") or "").lower()
    topic = f"ISAPI:{et}" + (f" targetType={tt}" if tt else "")
    return topic, et.lower(), data, state != "inactive"


def isapi_stream(hid, h, c, stop):
    """Read /ISAPI/Event/notification/alertStream until it closes. Returns 'unsupported', 'auth' or 'closed'."""
    url = _base(h.get("ip", ""), c["port"]) + "/ISAPI/Event/notification/alertStream"
    try:
        r = _opener(c["user"], c["pass"], url).open(url, timeout=70)
    except urllib.error.HTTPError as e:
        onvif_err[url] = f"HTTP {e.code}"
        return "auth" if e.code == 401 else "unsupported"
    except Exception as e:
        onvif_err[url] = f"ติดต่อกล้องไม่ได้ ({getattr(e, 'reason', e)})"
        return "closed"
    cam_cache.setdefault(hid, {})["evt_err"] = ""
    cam_cache[hid]["evt_ok"] = time.time()
    cam_raw_add(hid, "— เชื่อมต่อรับเหตุการณ์จากกล้อง Hikvision สำเร็จ (ISAPI alertStream) —", "", False, False)
    buf = ""
    try:
        with r:
            while not stop.is_set():
                line = r.readline()
                if not line:
                    return "closed"
                buf += line.decode("utf-8", "ignore")
                if "</EventNotificationAlert>" not in buf:
                    if len(buf) > 200000:
                        buf = buf[-20000:]
                    continue
                part, buf = buf.split("</EventNotificationAlert>", 1)
                cam_cache.setdefault(hid, {})["evt_ok"] = time.time()
                topic, et, data, active = _hik_parse(part)
                if et in HIK_IGNORE or not et:
                    continue
                c = cam_cfg(h)
                m = event_matches(topic, data, active, c["detect"]["kind"])
                cam_raw_add(hid, topic, ", ".join(f"{k}={v}" for k, v in data.items()) + (" (active)" if active else " (inactive)"),
                            active, m)
                if m and c["detect"]["enabled"]:
                    cam_on_detect(hid, topic)
    except Exception as e:
        onvif_err[url] = f"การเชื่อมต่อหลุด ({e})"
    return "closed"


def _event_urls(info, ip, port):
    """The event service address the camera reported, then common paths (some firmwares report a wrong one)."""
    base = _base(ip, port)
    out = [info.get("events") or ""]
    for path in ("/onvif/event_service", "/onvif/Events", "/onvif/events_service", "/onvif/services"):
        out.append(base + path)
    seen, res = set(), []
    for u in out:
        if u and u not in seen:
            seen.add(u)
            res.append(u)
    return res


def _subscribe(urls, user, pw):
    """Try each event URL until CreatePullPointSubscription works. Returns (address, url_used, error_text)."""
    errs = []
    for u in urls:
        r = onvif_call(u, user, pw,
                       '<CreatePullPointSubscription xmlns="http://www.onvif.org/ver10/events/wsdl">'
                       '<InitialTerminationTime>PT10M</InitialTerminationTime></CreatePullPointSubscription>')
        addr = _find(r, ".//tev:SubscriptionReference/wsa:Address") if r is not None else ""
        if addr:
            return addr, u, ""
        e = onvif_err.get(u) or (_fault_text(r) if r is not None else "") or "ไม่มีคำตอบ"
        onvif_err[u] = e
        errs.append((u, e))
        if not re.search(r"404|ActionNotSupported|HTTP 405|HTTP 400", e):
            break               # a real answer from the right place (e.g. not authorized, unreachable): stop here
    u, e = errs[0] if errs else ("", "")
    return "", u, e


def cam_event_worker(hid, stop):
    """Subscribe to the camera's ONVIF events (pull point) and wait for people detection."""
    back = 10
    while not stop.is_set():
        g, h = find_host(hid)
        if not h:
            return
        c = cam_cfg(h)
        if c["brand"] in ("hikvision", "auto") and time.time() - isapi_no.get(hid, 0) > 3600:
            res = isapi_stream(hid, h, c, stop)
            url = _base(h.get("ip", ""), c["port"]) + "/ISAPI/Event/notification/alertStream"
            if res == "closed":
                if stop.is_set():
                    return
                if onvif_err.get(url):
                    cam_cache.setdefault(hid, {})["evt_err"] = "รับเหตุการณ์ Hikvision ไม่ได้: " + onvif_err[url] + " · กำลังลองใหม่"
                stop.wait(5)
                continue
            if res == "auth" and c["brand"] == "hikvision":
                cam_cache.setdefault(hid, {})["evt_err"] = ("Hikvision ไม่ยอมรับชื่อผู้ใช้/รหัส (401) · ใช้บัญชี admin หรือผู้ใช้ที่มีสิทธิ์ "
                                                            "'Remote: Notify Surveillance Center' แล้วลองใหม่")
                stop.wait(60)
                continue
            isapi_no[hid] = time.time()          # not a Hikvision (or ISAPI off): use ONVIF below
            cam_raw_add(hid, f"ℹ ไม่พบ ISAPI ({onvif_err.get(url, res)}) ใช้ ONVIF แทน", "", False, False)
        info = onvif_discover(hid, h.get("ip", ""), c["port"], c["user"], c["pass"], force=True)
        dev = _base(h.get("ip", ""), c["port"]) + "/onvif/device_service"
        if not info:
            # the device service did not answer: still try the usual event addresses directly
            cam_raw_add(hid, "ℹ อ่านข้อมูลกล้องทาง ONVIF ไม่ได้ (" + (onvif_err.get(dev) or "ไม่มีคำตอบ") + ") ลองต่อเหตุการณ์โดยตรง", "", False, False)
            info = {"events": ""}
        addr, used, err = _subscribe(_event_urls(info, h.get("ip", ""), c["port"]), c["user"], c["pass"])
        if not addr:
            path = urlparse(used).path if used else ""
            if re.search(r"404|ActionNotSupported", err or ""):
                msg = (f"เชื่อม ONVIF Events ไม่ได้ ({err} ที่ {path}) · ตรวจในกล้องว่าเปิด ONVIF อยู่ (Network › Advanced › Onvif) "
                       "และ HTTP Port ในโปรแกรมตรงกับกล้อง ถ้ายังไม่ได้ ให้ใช้ทางสำรอง HTTP Notification (ดูในปุ่ม 🩺)")
            else:
                msg = evt_reason(used, f"สมัครรับเหตุการณ์จากกล้องไม่สำเร็จ (ที่ {path})") if used else \
                    "กล้องไม่มีบริการเหตุการณ์ ONVIF · ใช้ทางสำรอง HTTP Notification ได้"
            cam_cache.setdefault(hid, {})["evt_err"] = msg
            cam_raw_add(hid, "⚠ " + msg, "", False, False)
            stop.wait(min(back, 120))
            back = min(back * 2, 120)
            continue
        if used != info.get("events"):
            info["events"] = used
        cam_cache.setdefault(hid, {})["evt_err"] = ""
        cam_raw_add(hid, "— เชื่อมต่อรับเหตุการณ์จากกล้องสำเร็จ (ONVIF PullPoint) —", urlparse(addr).path, False, False)
        back = 10
        hdr = f'<wsa:To s:mustUnderstand="1">{xesc(addr)}</wsa:To>'
        renewed = time.time()
        fails = 0
        while not stop.is_set() and fails < 3:
            c = cam_cfg(h)
            res = onvif_call(addr, c["user"], c["pass"],
                             '<PullMessages xmlns="http://www.onvif.org/ver10/events/wsdl">'
                             '<Timeout>PT5S</Timeout><MessageLimit>20</MessageLimit></PullMessages>', hdr, timeout=15)
            if res is None or res.find(".//tev:PullMessagesResponse", NS) is None:
                fails += 1
                stop.wait(1)
                continue
            fails = 0
            hit = None
            for topic, data, active in event_messages(res):
                m = event_matches(topic, data, active, c["detect"]["kind"])
                cam_raw_add(hid, topic, ", ".join(f"{k}={v}" for k, v in data.items()), active, m)
                if m and hit is None:
                    hit = topic
            cam_cache.setdefault(hid, {})["evt_ok"] = time.time()
            if hit and c["detect"]["enabled"]:
                cam_on_detect(hid, hit)
            if time.time() - renewed > 120:
                onvif_call(addr, c["user"], c["pass"],
                           '<Renew xmlns="http://docs.oasis-open.org/wsn/b-2"><TerminationTime>PT10M</TerminationTime></Renew>', hdr)
                renewed = time.time()
        if stop.is_set():
            onvif_call(addr, c["user"], c["pass"], '<Unsubscribe xmlns="http://docs.oasis-open.org/wsn/b-2"/>', hdr, timeout=3)
            return
        # the subscription ended (expired / camera restarted): note it and subscribe again right away
        cam_raw_add(hid, "ℹ การรับเหตุการณ์หมดอายุ กำลังต่อใหม่อัตโนมัติ", onvif_err.get(addr, ""), False, False)
        onvif_call(addr, c["user"], c["pass"], '<Unsubscribe xmlns="http://docs.oasis-open.org/wsn/b-2"/>', hdr, timeout=3)


def cam_detect_loop():
    """Start / stop one event worker per camera that has detection turned on."""
    while True:
        want = {}
        with lock:
            for g, h in cam_hosts():
                c = cam_cfg(h)
                if c["detect"]["enabled"] and h.get("ip"):
                    want[h["id"]] = f'{h.get("ip")}|{c["port"]}|{c["user"]}|{hashlib.sha256(c["pass"].encode()).hexdigest()}'
        for hid, t in list(cam_threads.items()):
            if want.get(hid) != t["sig"]:
                t["stop"].set()
                cam_threads.pop(hid)
        for hid, sig in want.items():
            if hid not in cam_threads:
                ev = threading.Event()
                cam_threads[hid] = {"stop": ev, "sig": sig}
                threading.Thread(target=cam_event_worker, args=(hid, ev), daemon=True).start()
        time.sleep(10)


# ---- photos for LINE: LINE only shows pictures from a public HTTPS link.
# Without a hospital domain we use a Cloudflare quick tunnel (cloudflared, free, no account).
# The tunnel points ONLY at a tiny second web server on 127.0.0.1 that serves /pub/snap/<random>.jpg
# (pictures that were just sent, kept 24 h in memory) - the monitor itself is never exposed to the internet.
SNAP_PORT = 8099
tunnel = {"url": "", "state": "off", "msg": "ปิดอยู่", "proc": None}
CLOUDFLARED_URL = ("https://github.com/cloudflare/cloudflared/releases/latest/download/cloudflared-windows-amd64.exe"
                   if IS_WINDOWS else
                   "https://github.com/cloudflare/cloudflared/releases/latest/download/cloudflared-linux-amd64")


def cloudflared_path():
    import shutil
    name = "cloudflared.exe" if IS_WINDOWS else "cloudflared"
    for p in (os.path.join(BASE_DIR, "tools", name), os.path.join(BASE_DIR, name)):
        if os.path.isfile(p):
            return p
    return shutil.which("cloudflared") or ""


def tunnel_public():
    return {"state": tunnel["state"], "url": tunnel["url"], "msg": tunnel["msg"], "have_bin": bool(cloudflared_path())}


def cloudflared_download():
    """Download the official cloudflared from Cloudflare's GitHub releases into tools/ (only when the person clicks)."""
    os.makedirs(os.path.join(BASE_DIR, "tools"), exist_ok=True)
    dst = os.path.join(BASE_DIR, "tools", "cloudflared.exe" if IS_WINDOWS else "cloudflared")
    try:
        req = urllib.request.Request(CLOUDFLARED_URL, headers={"User-Agent": "topology-monitor"})
        with https_open(req, timeout=180) as r:
            data = r.read()
        if len(data) < 1_000_000:
            return False, "ไฟล์ที่ได้มาเล็กผิดปกติ ลองใหม่อีกครั้ง"
        with open(dst + ".part", "wb") as f:
            f.write(data)
        os.replace(dst + ".part", dst)
        if not IS_WINDOWS:
            os.chmod(dst, 0o755)
        return True, f"ดาวน์โหลด cloudflared แล้ว ({len(data) // 1048576} MB)"
    except Exception as e:
        return False, f"ดาวน์โหลดไม่ได้: {getattr(e, 'reason', e)}"


class SnapOnly(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def do_GET(self):
        m = re.fullmatch(r"/pub/snap/([A-Za-z0-9_-]{20,64})\.jpg", urlparse(self.path).path)
        item = cam_public.get(m.group(1)) if m else None
        if not item or item[1] < time.time():
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Type", "image/jpeg")
        self.send_header("Content-Length", str(len(item[0])))
        self.end_headers()
        self.wfile.write(item[0])

    do_HEAD = do_GET


def tunnel_loop():
    srv = None
    while True:
        want = camalert_cfg()["tunnel"]
        p = tunnel["proc"]
        if not want:
            if p and p.poll() is None:
                p.terminate()
            tunnel.update(proc=None, url="", state="off", msg="ปิดอยู่")
            time.sleep(5)
            continue
        if srv is None:
            try:
                srv = ThreadingHTTPServer(("127.0.0.1", SNAP_PORT), SnapOnly)
                threading.Thread(target=srv.serve_forever, daemon=True).start()
            except OSError as e:
                tunnel.update(state="error", msg=f"เปิดพอร์ต {SNAP_PORT} ไม่ได้: {e}")
                time.sleep(30)
                continue
        if p and p.poll() is None:
            time.sleep(5)
            continue
        exe = cloudflared_path()
        if not exe:
            tunnel.update(state="error", url="", msg="ยังไม่มีโปรแกรม cloudflared (กดปุ่มดาวน์โหลด)")
            time.sleep(10)
            continue
        tunnel.update(state="starting", url="", msg="กำลังเปิด Tunnel…")
        try:
            kw = {"creationflags": 0x08000000} if IS_WINDOWS else {}
            p = subprocess.Popen([exe, "tunnel", "--no-autoupdate", "--url", f"http://127.0.0.1:{SNAP_PORT}"],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, **kw)
        except Exception as e:
            tunnel.update(state="error", msg=f"เปิด cloudflared ไม่ได้: {e}")
            time.sleep(30)
            continue
        tunnel["proc"] = p

        def reader(proc):
            for raw in proc.stderr:
                line = raw.decode("utf-8", "ignore")
                m = re.search(r"https://[a-z0-9-]+\.trycloudflare\.com", line)
                if m and tunnel["proc"] is proc:
                    tunnel.update(url=m.group(0), state="on", msg="พร้อมส่งรูป")
                    print(f"  [Tunnel] รูปสำหรับ LINE ใช้ {m.group(0)}")
            if tunnel["proc"] is proc:
                tunnel.update(url="", state="error", msg="Tunnel หยุดทำงาน กำลังเปิดใหม่…")
        threading.Thread(target=reader, args=(p,), daemon=True).start()
        time.sleep(5)



# ----------------------------------------------------------------- checks ---
_ping_time_re = re.compile(r"(?:time|เวลา)[=<]\s*([\d.]+)\s*ms", re.I)


def ping(host, timeout_ms):
    """Return (ok, ms). Uses the system ping command (no admin rights needed)."""
    if IS_WINDOWS:
        cmd = ["ping", "-n", "1", "-w", str(int(timeout_ms)), host]
    else:
        cmd = ["ping", "-c", "1", "-W", str(max(1, int(round(timeout_ms / 1000)))), host]
    t0 = time.perf_counter()
    try:
        kw = {}
        if IS_WINDOWS:
            kw["creationflags"] = 0x08000000  # CREATE_NO_WINDOW
        out = subprocess.run(cmd, capture_output=True, timeout=timeout_ms / 1000 + 3, **kw)
        text = out.stdout.decode(errors="ignore")
        elapsed = (time.perf_counter() - t0) * 1000
        # On Windows "Destination host unreachable" can still return 0, so require TTL=
        ok = out.returncode == 0 and ("ttl=" in text.lower() or not IS_WINDOWS)
        if not ok:
            return False, None
        m = _ping_time_re.search(text)
        return True, float(m.group(1)) if m else round(elapsed, 1)
    except Exception:
        return False, None


def tcp_check(host, port, timeout_ms):
    """Open a TCP connection and close it immediately. Return (ok, ms)."""
    t0 = time.perf_counter()
    try:
        with socket.create_connection((host, int(port)), timeout=timeout_ms / 1000):
            pass
        return True, round((time.perf_counter() - t0) * 1000, 1)
    except Exception:
        return False, None


def add_event(level, text):
    with lock:
        events.insert(0, {"t": time.time(), "level": level, "text": text})
        del events[200:]


def check_host(group_name, host, settings):
    hid = host["id"]
    addr = host.get("ip", "").strip()
    timeout = settings["timeout_ms"]
    slow = settings["slow_ms"]
    thresh = max(1, int(settings.get("fail_threshold", 2)))
    prev = status.get(hid, {})
    prev_svcs = prev.get("services", {})

    now = time.time()
    p_ok, p_ms = ping(addr, timeout) if addr else (False, None)

    svc_results = {}
    svc_events = []
    for s in host.get("services", []):
        ok, ms = tcp_check(addr, s["port"], timeout) if addr else (False, None)
        old = prev_svcs.get(s["id"], {})
        fails = 0 if ok else old.get("fails", 0) + 1
        since = None if ok else (old.get("since") or now)
        if ok:
            st = "yellow" if ms is not None and ms > slow else "green"
        else:
            st = "red" if fails >= thresh else "yellow"   # first miss = yellow (warning)
        svc_results[s["id"]] = {"state": st, "ms": ms, "fails": fails, "since": since}
        if old.get("state", "green") != st and (st == "red" or old.get("state") == "red"):
            lvl = "red" if st == "red" else "green"
            word = "DOWN" if st == "red" else "UP"
            svc_events.append((lvl, f"{host['name']} · {s['name']}:{s['port']} {word}"))

    any_svc_up = any(v["ms"] is not None for v in svc_results.values())
    host_fails = 0 if (p_ok or any_svc_up) else prev.get("fails", 0) + 1
    fail_since = None if host_fails == 0 else (prev.get("fail_since") or now)

    if p_ok:
        if any(v["state"] != "green" for v in svc_results.values()) or (p_ms or 0) > slow:
            hstate = "yellow"
        else:
            hstate = "green"
        reachable = True
    elif any_svc_up:
        hstate = "yellow"     # ICMP blocked (common on Windows firewall) but ports answer
        reachable = True
    else:
        hstate = "red" if host_fails >= thresh else "yellow"
        reachable = host_fails < thresh

    if reachable:          # don't flood the log with every port when the whole machine is down
        for ev in svc_events:
            add_event(*ev)
    was = prev.get("reachable", True)   # unknown = assume it was up, so a dead host is logged once
    if was != reachable:
        add_event("red" if not reachable else "green",
                  f"{host['name']} ({addr}) {'DOWN ทั้งเครื่อง' if not reachable else 'กลับมาออนไลน์'}")

    # ---- incident history (host = whole machine down; service = port down while machine is up)
    is_group = hid.startswith("grp:")
    base = {"name": host["name"], "ip": addr, "group": group_name,
            "os": "vm-host" if is_group else host.get("os", "")}
    sync_incident("h:" + hid, not reachable, fail_since, dict(base, kind="host", service="", port=""), now)
    for s in host.get("services", []):
        r = svc_results[s["id"]]
        sync_incident(f"s:{hid}:{s['id']}", reachable and r["state"] == "red", r["since"],
                      dict(base, kind="service", service=s["name"], port=s["port"]), now)

    with lock:
        status[hid] = {
            "state": hstate,
            "reachable": reachable,
            "ping": {"ok": p_ok, "ms": p_ms},
            "services": svc_results,
            "fails": host_fails,
            "fail_since": fail_since,
            "checked": time.time(),
        }


def monitor_loop():
    pool = ThreadPoolExecutor(max_workers=32)
    while True:
        start = time.time()
        with lock:
            snap = json.loads(json.dumps(config))
        jobs = []
        for g in snap["groups"]:
            if g.get("ip"):   # the VM host / hypervisor itself (e.g. ESXi, Hyper-V) is pinged too
                gh = {"id": "grp:" + g["id"], "name": g["name"], "ip": g["ip"],
                      "services": g.get("services", [])}
                jobs.append(pool.submit(check_host, g["name"], gh, snap["settings"]))
            for h in g["hosts"]:
                jobs.append(pool.submit(check_host, g["name"], h, snap["settings"]))
        for j in jobs:
            try:
                j.result(timeout=120)
            except Exception as e:
                print("check error:", e, file=sys.stderr)
        # forget status of deleted hosts
        with lock:
            ids = {h["id"] for g in config["groups"] for h in g["hosts"]}
            ids |= {"grp:" + g["id"] for g in config["groups"] if g.get("ip")}
            keys = set()
            for g in config["groups"]:
                if g.get("ip"):
                    keys.add("h:grp:" + g["id"])
                    keys |= {f"s:grp:{g['id']}:{x['id']}" for x in g.get("services", [])}
                for h in g["hosts"]:
                    keys.add("h:" + h["id"])
                    keys |= {f"s:{h['id']}:{x['id']}" for x in h["services"]}
        close_orphans(keys)
        try:
            evaluate_alerts(snap)
        except Exception as e:
            print("alert error:", e, file=sys.stderr)
        with lock:
            for k in list(status):
                if k not in ids:
                    status.pop(k, None)
        wait = snap["settings"]["interval_sec"] - (time.time() - start)
        trigger.wait(max(1, wait))
        trigger.clear()


trigger = threading.Event()


# ----------------------------------------------------------------- report ---
TH_MONTHS = ["มกราคม", "กุมภาพันธ์", "มีนาคม", "เมษายน", "พฤษภาคม", "มิถุนายน", "กรกฎาคม",
             "สิงหาคม", "กันยายน", "ตุลาคม", "พฤศจิกายน", "ธันวาคม"]


def fmt_dur(sec):
    sec = int(round(sec or 0))
    d, r = divmod(sec, 86400)
    h, r = divmod(r, 3600)
    m, s_ = divmod(r, 60)
    out = []
    if d: out.append(f"{d} วัน")
    if h: out.append(f"{h} ชม.")
    if m: out.append(f"{m} นาที")
    if not d and not h and (s_ or not out): out.append(f"{s_} วินาที")
    return " ".join(out)


def fmt_ts(t):
    return time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(t)) if t else ""


def month_bounds(month):
    try:
        y, m = [int(x) for x in month.split("-")]
    except Exception:
        lt = time.localtime()
        y, m = lt.tm_year, lt.tm_mon
    start = time.mktime((y, m, 1, 0, 0, 0, 0, 0, -1))
    ny, nm = (y + 1, 1) if m == 12 else (y, m + 1)
    end = time.mktime((ny, nm, 1, 0, 0, 0, 0, 0, -1))
    return y, m, start, end


def targets_now():
    """Every host / service currently on the topology (so 100 % rows also show)."""
    out = {}
    for g in config["groups"]:
        if g.get("ip"):
            out["h:grp:" + g["id"]] = {"kind": "host", "name": g["name"], "ip": g["ip"], "group": g["name"],
                                       "service": "", "port": "", "os": "vm-host"}
        for h in g["hosts"]:
            out["h:" + h["id"]] = {"kind": "host", "name": h["name"], "ip": h["ip"], "group": g["name"],
                                   "service": "", "port": "", "os": h.get("os", "")}
            for x in h["services"]:
                out[f"s:{h['id']}:{x['id']}"] = {"kind": "service", "name": h["name"], "ip": h["ip"],
                                                 "group": g["name"], "service": x["name"], "port": x["port"],
                                                 "os": h.get("os", "")}
    return out


def build_report(month, hide=()):
    y, m, ms, me = month_bounds(month)
    now = time.time()
    p_start = max(ms, monitor_since or ms)
    p_end = min(me, now)
    period = max(1.0, p_end - p_start)
    ndays = calendar.monthrange(y, m)[1]
    daily = [0.0] * ndays
    rows, summ = [], {}
    with lock:
        tg = targets_now()
        incs = [dict(i) for i in incidents]
    if hide:
        hid_of = lambda k: (k.split(":") + ["", ""])[1]
        tg = {k: v for k, v in tg.items() if hid_of(k) not in hide}
        incs = [i for i in incs if hid_of(i.get("key", "")) not in hide]
    for k, t in tg.items():
        summ[k] = dict(t, key=k, count=0, down=0.0, longest=0.0, ongoing=False)
    for inc in incs:
        st, en = inc["start"], inc.get("end") or now
        a, b = max(st, ms), min(en, me)
        if b <= a and not (ms <= st < me):
            continue
        ov = max(0.0, b - a)
        dur = en - st
        rows.append(dict(inc, duration=dur, ongoing=inc.get("end") is None,
                         start_txt=fmt_ts(st), end_txt=fmt_ts(inc.get("end")), duration_txt=fmt_dur(dur)))
        sm = summ.setdefault(inc["key"], {"key": inc["key"], "kind": inc["kind"], "name": inc["name"],
                                          "ip": inc["ip"], "group": inc["group"], "service": inc["service"],
                                          "port": inc["port"], "os": inc.get("os", ""), "count": 0,
                                          "down": 0.0, "longest": 0.0, "ongoing": False, "removed": True})
        sm["count"] += 1
        sm["down"] += ov
        sm["longest"] = max(sm["longest"], dur)
        sm["ongoing"] = sm["ongoing"] or inc.get("end") is None
        # split the outage over the days of the month (local time)
        t = a
        while t < b:
            lt = time.localtime(t)
            day_end = time.mktime((lt.tm_year, lt.tm_mon, lt.tm_mday + 1, 0, 0, 0, 0, 0, -1))
            seg = min(b, day_end) - t
            if lt.tm_mon == m:
                daily[lt.tm_mday - 1] += seg
            t = min(b, day_end)
    summary = []
    for sm in summ.values():
        sm["availability"] = round(max(0.0, 100 * (1 - sm["down"] / period)), 3)
        sm["down_txt"] = fmt_dur(sm["down"])
        sm["longest_txt"] = fmt_dur(sm["longest"]) if sm["count"] else "-"
        summary.append(sm)
    summary.sort(key=lambda x: (-x["down"], x["group"], x["name"], str(x["service"])))
    rows.sort(key=lambda r: -r["start"])
    closed = [r["duration"] for r in rows if not r["ongoing"]]
    hosts = [x for x in summary if x["kind"] == "host"]
    total_down = sum(x["down"] for x in summary)
    return {
        "month": f"{y:04d}-{m:02d}",
        "month_th": f"{TH_MONTHS[m - 1]} {y + 543}",
        "period_start": p_start, "period_end": p_end,
        "period_txt": f"{fmt_ts(p_start)} ถึง {fmt_ts(p_end)}",
        "generated": fmt_ts(now),
        "totals": {
            "incidents": len(rows),
            "host_incidents": sum(1 for r in rows if r["kind"] == "host"),
            "service_incidents": sum(1 for r in rows if r["kind"] == "service"),
            "ongoing": sum(1 for r in rows if r["ongoing"]),
            "downtime": total_down, "downtime_txt": fmt_dur(total_down),
            "mttr": (sum(closed) / len(closed)) if closed else 0,
            "mttr_txt": fmt_dur(sum(closed) / len(closed)) if closed else "-",
            "availability": round(sum(x["availability"] for x in hosts) / len(hosts), 3) if hosts else 100.0,
            "targets": len(summary),
        },
        "daily_min": [round(x / 60, 1) for x in daily],
        "summary": summary,
        "incidents": rows,
    }


def target_label(r):
    return r["name"] + (f" · {r['service']}:{r['port']}" if r.get("service") else " (ทั้งเครื่อง)")


def report_csv(rep):
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow([f"รายงานเหตุการณ์ประจำเดือน {rep['month_th']}", f"ช่วงที่ตรวจ {rep['period_txt']}"])
    w.writerow([])
    w.writerow(["ลำดับ", "กลุ่ม", "เครื่อง", "IP", "ประเภท", "บริการ", "พอร์ต", "เริ่มล่ม",
                "กลับมาปกติ", "ระยะเวลาล่ม", "ระยะเวลา (นาที)", "สถานะ", "หมายเหตุ / การแก้ไข"])
    for n, r in enumerate(sorted(rep["incidents"], key=lambda x: x["start"]), 1):
        w.writerow([n, r["group"], r["name"], r["ip"], "ทั้งเครื่อง" if r["kind"] == "host" else "บริการ",
                    r["service"], r["port"], r["start_txt"], r["end_txt"] or "-", r["duration_txt"],
                    round(r["duration"] / 60, 1), "ยังไม่กลับมา" if r["ongoing"] else "แก้ไขแล้ว", r.get("note", "")])
    return ("\ufeff" + buf.getvalue()).encode("utf-8")


def _col(i):
    s_ = ""
    i += 1
    while i:
        i, r = divmod(i - 1, 26)
        s_ = chr(65 + r) + s_
    return s_


def _sheet(rows, widths):
    out = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
           '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
           '<sheetViews><sheetView workbookViewId="0"/></sheetViews><cols>']
    for i, wd in enumerate(widths, 1):
        out.append(f'<col min="{i}" max="{i}" width="{wd}" customWidth="1"/>')
    out.append("</cols><sheetData>")
    for ri, (style, cells) in enumerate(rows, 1):
        out.append(f'<row r="{ri}">')
        for ci, v in enumerate(cells):
            ref = f"{_col(ci)}{ri}"
            st = f' s="{style}"' if style else ""
            if isinstance(v, (int, float)) and not isinstance(v, bool):
                out.append(f'<c r="{ref}"{st}><v>{v}</v></c>')
            elif v not in (None, ""):
                out.append(f'<c r="{ref}" t="inlineStr"{st}><is><t xml:space="preserve">{xesc(str(v))}</t></is></c>')
        out.append("</row>")
    out.append("</sheetData></worksheet>")
    return "".join(out)


def report_xlsx(rep):
    T = rep["totals"]
    s1 = [(2, [f"สรุปสถานะเซิร์ฟเวอร์ประจำเดือน {rep['month_th']}"]),
          (0, [f"ช่วงที่ตรวจ: {rep['period_txt']}"]), (0, [f"ออกรายงาน: {rep['generated']}"]), (0, []),
          (1, ["หัวข้อ", "ค่า"]),
          (0, ["จำนวนเหตุการณ์ทั้งหมด", T["incidents"]]),
          (0, ["เครื่องล่มทั้งเครื่อง (ครั้ง)", T["host_incidents"]]),
          (0, ["บริการ/พอร์ตหยุด (ครั้ง)", T["service_incidents"]]),
          (0, ["ยังไม่กลับมาปกติ", T["ongoing"]]),
          (0, ["เวลาล่มรวม", T["downtime_txt"]]),
          (0, ["เวลาเฉลี่ยในการกลับมาปกติ (MTTR)", T["mttr_txt"]]),
          (0, ["Uptime เฉลี่ยของเครื่อง (%)", T["availability"]]), (0, []),
          (1, ["กลุ่ม", "เครื่อง", "IP", "บริการ", "พอร์ต", "จำนวนครั้ง", "เวลาล่มรวม", "นาที", "ล่มนานสุด", "Uptime (%)"])]
    for x in rep["summary"]:
        s1.append((0, [x["group"], x["name"], x["ip"], x["service"] or "ทั้งเครื่อง", x["port"], x["count"],
                       x["down_txt"] if x["count"] else "-", round(x["down"] / 60, 1), x["longest_txt"],
                       x["availability"]]))
    s2 = [(1, ["ลำดับ", "กลุ่ม", "เครื่อง", "IP", "ประเภท", "บริการ", "พอร์ต", "เริ่มล่ม", "กลับมาปกติ",
               "ระยะเวลาล่ม", "นาที", "สถานะ", "หมายเหตุ / การแก้ไข"])]
    for n, r in enumerate(sorted(rep["incidents"], key=lambda x: x["start"]), 1):
        s2.append((0, [n, r["group"], r["name"], r["ip"], "ทั้งเครื่อง" if r["kind"] == "host" else "บริการ",
                       r["service"], r["port"], r["start_txt"], r["end_txt"] or "-", r["duration_txt"],
                       round(r["duration"] / 60, 1), "ยังไม่กลับมา" if r["ongoing"] else "แก้ไขแล้ว", r.get("note", "")]))
    s3 = [(1, ["วันที่", "เวลาล่มรวม (นาที)"])]
    y, m = rep["month"].split("-")
    for d, v in enumerate(rep["daily_min"], 1):
        s3.append((0, [f"{y}-{m}-{d:02d}", v]))
    sheets = [("สรุป", _sheet(s1, [34, 22, 16, 18, 8, 11, 18, 9, 16, 11])),
              ("เหตุการณ์", _sheet(s2, [7, 18, 18, 16, 11, 16, 8, 20, 20, 18, 9, 13, 40])),
              ("รายวัน", _sheet(s3, [14, 20]))]
    styles = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
              '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
              '<fonts count="3"><font><sz val="11"/><name val="Tahoma"/></font>'
              '<font><b/><sz val="11"/><color rgb="FFFFFFFF"/><name val="Tahoma"/></font>'
              '<font><b/><sz val="14"/><name val="Tahoma"/></font></fonts>'
              '<fills count="3"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill>'
              '<fill><patternFill patternType="solid"><fgColor rgb="FF1F4E79"/><bgColor indexed="64"/></patternFill></fill></fills>'
              '<borders count="1"><border><left/><right/><top/><bottom/><diagonal/></border></borders>'
              '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>'
              '<cellXfs count="3"><xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
              '<xf numFmtId="0" fontId="1" fillId="2" borderId="0" xfId="0" applyFont="1" applyFill="1"/>'
              '<xf numFmtId="0" fontId="2" fillId="0" borderId="0" xfId="0" applyFont="1"/></cellXfs>'
              '<cellStyles count="1"><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles></styleSheet>')
    ct = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
          '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
          '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
          '<Default Extension="xml" ContentType="application/xml"/>'
          '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
          '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
          + "".join(f'<Override PartName="/xl/worksheets/sheet{i}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
                    for i in range(1, len(sheets) + 1)) + '</Types>')
    rels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/></Relationships>')
    wb = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
          '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
          'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>'
          + "".join(f'<sheet name="{xesc(n)}" sheetId="{i}" r:id="rId{i}"/>' for i, (n, _) in enumerate(sheets, 1))
          + '</sheets></workbook>')
    wbrels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
              '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
              + "".join(f'<Relationship Id="rId{i}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i}.xml"/>'
                        for i in range(1, len(sheets) + 1))
              + f'<Relationship Id="rId{len(sheets) + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/></Relationships>')
    bio = io.BytesIO()
    with zipfile.ZipFile(bio, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml", ct)
        z.writestr("_rels/.rels", rels)
        z.writestr("xl/workbook.xml", wb)
        z.writestr("xl/_rels/workbook.xml.rels", wbrels)
        z.writestr("xl/styles.xml", styles)
        for i, (_, xml) in enumerate(sheets, 1):
            z.writestr(f"xl/worksheets/sheet{i}.xml", xml)
    return bio.getvalue()


# ------------------------------------------------------------------- http ---
MIME = {".html": "text/html; charset=utf-8", ".js": "application/javascript; charset=utf-8",
        ".css": "text/css; charset=utf-8", ".svg": "image/svg+xml", ".png": "image/png",
        ".ico": "image/x-icon", ".json": "application/json"}


def clean_services(items):
    out = []
    for s in items or []:
        try:
            port = int(s.get("port"))
        except Exception:
            continue
        if not (1 <= port <= 65535):
            continue
        out.append({"id": s.get("id") or new_id(),
                    "name": str(s.get("name") or f"Port {port}")[:40],
                    "type": str(s.get("type") or "custom")[:20],
                    "port": port})
    return out


class Handler(BaseHTTPRequestHandler):
    server_version = "TopologyMonitor/1.0"

    def log_message(self, fmt, *args):
        pass

    def send_json(self, obj, code=200):
        data = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def body(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n > 1_000_000:
            raise ValueError("too large")
        return json.loads(self.rfile.read(n) or b"{}")

    def token(self):
        for part in (self.headers.get("Cookie") or "").split(";"):
            k, _, v = part.strip().partition("=")
            if k == "tm_session":
                return v
        return ""

    def authorized(self):
        return self.role() is not None

    def role(self):
        with lock:
            return session_role(self.token()) if pin_is_set() else None

    def is_local(self):
        return self.client_address[0] in ("127.0.0.1", "::1", "::ffff:127.0.0.1")

    def set_cookie(self, tok, maxage):
        return f"tm_session={tok}; Path=/; HttpOnly; SameSite=Strict; Max-Age={maxage}"

    def auth_route(self, action):
        """/api/auth/<action>: setup (first time, this PC only), login, logout, change."""
        try:
            d = self.body()
        except Exception:
            return self.send_json({"error": "bad json"}, 400)
        ip = self.client_address[0]
        cookie = None
        with lock:
            if LOCKED:
                if action != "unlock":
                    return self.send_json({"error": "ต้องปลดล็อกข้อมูลด้วย PIN เดิมก่อน"}, 423)
                if too_many_fails(ip):
                    return self.send_json({"error": "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 429)
                ok, msg = unlock_and_start(str(d.get("pin") or ""))
                if not ok:
                    fail_log.setdefault(ip, []).append(time.time())
                    left = 5 - len(fail_log[ip])
                    return self.send_json({"error": f"PIN ไม่ถูกต้อง (เหลือ {left} ครั้ง)" if left > 0 else "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 403)
                fail_log.pop(ip, None)
                cookie = self.set_cookie(new_session(), 10 * 365 * 86400)
                save_config()
            elif action == "setup":
                if pin_is_set():
                    return self.send_json({"error": "ตั้ง PIN ไปแล้ว"}, 403)
                if not self.is_local():
                    return self.send_json({"error": "การตั้ง PIN ครั้งแรกต้องทำบนเครื่องที่รันโปรแกรม (http://localhost)"}, 403)
                pin = str(d.get("pin") or "")
                if not re.fullmatch(r"\d{6}", pin):
                    return self.send_json({"error": "PIN ต้องเป็นตัวเลข 6 หลัก"}, 400)
                set_pin(pin)
                key_wrap_pin(pin)
                if pin != VIEWER_DEFAULT_PIN:
                    viewer_ensure()
                cookie = self.set_cookie(new_session(), 10 * 365 * 86400)
                save_config()
                add_event("green", "ตั้ง PIN เข้าระบบแล้ว")
            elif action == "login":
                if too_many_fails(ip):
                    return self.send_json({"error": "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 429)
                pin = str(d.get("pin") or "")
                role = "admin" if check_pin(pin) else ("viewer" if check_viewer_pin(pin) else None)
                if not role:
                    fail_log.setdefault(ip, []).append(time.time())
                    left = 5 - len(fail_log[ip])
                    if left <= 0:
                        login_alert(f"⚠️ มีการใส่ PIN ผิด 5 ครั้ง จาก IP {ip} (ล็อก 5 นาที)")
                    return self.send_json({"error": f"PIN ไม่ถูกต้อง (เหลือ {left} ครั้ง)" if left > 0 else "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 403)
                fail_log.pop(ip, None)
                if role == "admin" and not key_has_pin_wrap():   # data.key from an older version: add the PIN copy now
                    key_wrap_pin(pin)
                cookie = self.set_cookie(new_session(role), 10 * 365 * 86400)
                save_config()
                add_event("green", f"เข้าระบบ: {'ผู้ดูแล (admin)' if role == 'admin' else 'ผู้ชม (ดูอย่างเดียว)'} จาก {ip}")
                login_alert(f"{'👑 ผู้ดูแลระบบ (admin)' if role == 'admin' else '👁 ผู้ชม (ดูอย่างเดียว)'} เข้าสู่ระบบจาก IP {ip}")
            elif action == "logout":
                drop_session(self.token())
                cookie = self.set_cookie("", 0)
                save_config()
            elif action == "viewer":
                if session_role(self.token()) != "admin":
                    return self.send_json({"error": "เฉพาะผู้ดูแล (admin) เท่านั้น"}, 403)
                new = str(d.get("pin") or "")
                if not re.fullmatch(r"\d{6}", new):
                    return self.send_json({"error": "PIN ผู้ชมต้องเป็นตัวเลข 6 หลัก"}, 400)
                if check_pin(new):
                    return self.send_json({"error": "PIN ผู้ชมต้องไม่ซ้ำกับ PIN ผู้ดูแล"}, 400)
                set_viewer_pin(new)                 # signs out every viewer screen
                cookie = self.set_cookie(self.token(), 10 * 365 * 86400)
                save_config()
            elif action == "viewer_change":
                if session_role(self.token()) != "viewer":
                    return self.send_json({"error": "กรุณาเข้าสู่ระบบ"}, 401)
                if too_many_fails(ip):
                    return self.send_json({"error": "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 429)
                if not check_viewer_pin(str(d.get("old") or "")):
                    fail_log.setdefault(ip, []).append(time.time())
                    return self.send_json({"error": "PIN เดิมไม่ถูกต้อง"}, 403)
                new = str(d.get("pin") or "")
                if not re.fullmatch(r"\d{6}", new):
                    return self.send_json({"error": "PIN ใหม่ต้องเป็นตัวเลข 6 หลัก"}, 400)
                if check_pin(new):
                    return self.send_json({"error": "ใช้ PIN นี้ไม่ได้ กรุณาเลือกตัวเลขอื่น"}, 400)
                set_viewer_pin(new)                 # other viewer screens must sign in again
                cookie = self.set_cookie(new_session("viewer"), 10 * 365 * 86400)
                save_config()
                login_alert(f"👁 ผู้ชมเปลี่ยน PIN ผู้ชม จาก IP {ip}")
            elif action == "change":
                if session_role(self.token()) != "admin":
                    return self.send_json({"error": "เฉพาะผู้ดูแล (admin) เท่านั้น"}, 403)
                if too_many_fails(ip):
                    return self.send_json({"error": "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 429)
                if not check_pin(str(d.get("old") or "")):
                    fail_log.setdefault(ip, []).append(time.time())
                    return self.send_json({"error": "PIN เดิมไม่ถูกต้อง"}, 403)
                new = str(d.get("pin") or "")
                if not re.fullmatch(r"\d{6}", new):
                    return self.send_json({"error": "PIN ใหม่ต้องเป็นตัวเลข 6 หลัก"}, 400)
                if check_viewer_pin(new):
                    return self.send_json({"error": "PIN ผู้ดูแลต้องไม่ซ้ำกับ PIN ผู้ชม"}, 400)
                set_pin(new)                       # also signs out every other screen
                key_wrap_pin(new)
                cookie = self.set_cookie(new_session(), 10 * 365 * 86400)
                save_config()
            else:
                return self.send_json({"error": "not found"}, 404)
        data = json.dumps({"ok": True}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Set-Cookie", cookie)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def send_static(self, name):
        full = os.path.join(STATIC_DIR, name)
        with open(full, "rb") as f:
            data = f.read()
        self.send_response(200)
        self.send_header("Content-Type", MIME.get(os.path.splitext(full)[1], "application/octet-stream"))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def cam_hook(self, path):
        """Camera 'HTTP Notification' push: http://<this PC>:8080/hook/cam/<secret>  (no login, secret per camera)."""
        m = re.fullmatch(r"/hook/cam/([A-Za-z0-9_-]{8,40})/?", path)
        if not m or LOCKED:
            return False
        try:
            n = int(self.headers.get("Content-Length") or 0)
            body = self.rfile.read(min(n, 65536)) if n > 0 else b""
        except Exception:
            body = b""
        hid = None
        with lock:
            for g, h in cam_hosts():
                if (h.get("cam") or {}).get("push") and hmac.compare_digest(h["cam"]["push"], m.group(1)):
                    hid = h["id"]
        if hid:
            text = body.decode("utf-8", "ignore")
            low = text.lower()
            c = None
            with lock:
                _, h = find_host(hid)
                c = cam_cfg(h)
            kind = c["detect"]["kind"]
            # most cameras only push what you ticked in the camera's own Linkage page, so a push counts as a
            # detection; if the body says plainly it is a motion-only alarm and we want people only, skip it
            motion_only = MOTION_RE.search(low) and not PERSON_RE.search(low)
            match = c["detect"]["enabled"] and not (kind == "person" and motion_only and "human" not in low)
            cam_raw_add(hid, "HTTP Notification จากกล้อง", re.sub(r"\s+", " ", text)[:160], True, match)
            if match:
                threading.Thread(target=cam_on_detect, args=(hid, "http-push"), daemon=True).start()
        self.send_response(200 if hid else 404)
        self.send_header("Content-Type", "application/json")
        out = b'{"ResponseCode":0,"ok":true}' if hid else b'{"ok":false}'
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        self.wfile.write(out)
        return True

    # ---- GET
    def do_GET(self):
        u = urlparse(self.path)
        path = u.path
        if path.startswith("/hook/") and self.cam_hook(path):
            return
        if path == "/login":
            return self.send_static("login.html")
        m = re.fullmatch(r"/pub/snap/([A-Za-z0-9_-]{20,64})\.jpg", path)
        if m and not LOCKED:
            item = cam_public.get(m.group(1))
            if not item or item[1] < time.time():
                self.send_response(404)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Content-Length", str(len(item[0])))
            self.end_headers()
            self.wfile.write(item[0])
            return
        # eWeLink sends the browser back here from its own site: the login cookie (SameSite=Strict) is not sent on
        # that jump, so this page does not need it. It is protected instead by the one-time random "state" that
        # only an admin could create (expires after 15 minutes).
        if not LOCKED and path == "/api/ewelink/callback":
            q = parse_qs(u.query)
            redirect = f"http://{self.headers.get('Host', 'localhost')}/api/ewelink/callback"
            ok, msg = ewl_oauth_callback((q.get("code") or [""])[0], (q.get("region") or [""])[0],
                                         (q.get("state") or [""])[0], redirect)
            html = (f"<!DOCTYPE html><meta charset='utf-8'><body style='font-family:sans-serif;background:#0b1220;color:#e6edf7;"
                    f"display:grid;place-items:center;height:90vh'><div style='text-align:center'><h2>{'✅' if ok else '❌'} {xesc(msg)}</h2>"
                    f"<p><a style='color:#93c5fd' href='/'>กลับหน้า Topology</a></p></div>").encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(html)))
            self.end_headers()
            self.wfile.write(html)
            return
        if LOCKED:
            if path == "/api/auth/status":
                return self.send_json({"locked": True, "can_unlock": key_has_pin_wrap(), "pin_set": True,
                                       "local": self.is_local(), "logged_in": False})
            if path.startswith("/api/"):
                return self.send_json({"error": "locked"}, 423)
            self.send_response(302)
            self.send_header("Location", "/login")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        if path == "/api/auth/status":
            with lock:
                role = session_role(self.token()) if pin_is_set() else None
                return self.send_json({"pin_set": pin_is_set(), "local": self.is_local(),
                                       "logged_in": bool(role), "role": role or "",
                                       "viewer_default": bool(role == "admin" and check_viewer_pin(VIEWER_DEFAULT_PIN))})
        if not self.authorized():
            if path.startswith("/api/"):
                return self.send_json({"error": "กรุณาเข้าสู่ระบบ"}, 401)
            self.send_response(302)
            self.send_header("Location", "/login")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        if self.role() != "admin" and (path in ("/api/alert", "/api/env")
                                       or re.fullmatch(r"/api/cam/[0-9a-f]{8}/events", path)):
            return self.send_json({"error": "เฉพาะผู้ดูแล (admin) เท่านั้น"}, 403)
        month = (parse_qs(u.query).get("month") or [""])[0]
        is_admin = self.role() == "admin"
        with lock:
            hide = hidden_cams() if not is_admin else set()
            hide_nm = hidden_names() if hide else []
        if path == "/api/report":
            return self.send_json(build_report(month, hide))
        if path in ("/api/report.csv", "/api/report.xlsx"):
            rep = build_report(month, hide)
            if path.endswith(".csv"):
                data, ctype = report_csv(rep), "text/csv; charset=utf-8"
            else:
                data, ctype = report_xlsx(rep), "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"
            self.send_response(200)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Disposition", f'attachment; filename="server-report-{rep["month"]}{os.path.splitext(path)[1]}"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if path == "/api/env":
            with lock:
                return self.send_json(ewl_public())
        if path == "/api/alert":
            with lock:
                return self.send_json(alert_public())
        m = re.fullmatch(r"/api/cam/([0-9a-f]{8})/snap\.jpg", path)
        if m:
            with lock:
                g, h = find_host(m.group(1))
            if not h or h.get("os") != "camera" or h["id"] in hide:
                return self.send_json({"error": "not found"}, 404)
            img, err = cam_fetch(h["id"], h)
            if not img:
                return self.send_json({"error": err}, 502)
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(img)))
            self.end_headers()
            self.wfile.write(img)
            return
        m = re.fullmatch(r"/api/cam/([0-9a-f]{8})/events", path)
        if m:
            hid = m.group(1)
            with lock:
                g, h = find_host(hid)
                if not h or h.get("os") != "camera":
                    return self.send_json({"error": "not found"}, 404)
                if not (h.get("cam") or {}).get("push"):
                    h.setdefault("cam", {})["push"] = secrets.token_urlsafe(12)
                    save_config()
                c = cam_cfg(h)
                cc = cam_cache.get(hid) or {}
                return self.send_json({
                    "enabled": c["detect"]["enabled"], "kind": c["detect"]["kind"],
                    "running": hid in cam_threads, "evt_err": cc.get("evt_err", ""), "evt_ok": cc.get("evt_ok", 0),
                    "in_window": _in_window(c["detect"]), "start": c["detect"]["start"], "end": c["detect"]["end"],
                    "channels": cam_channels_text(), "last": cam_lastdet.get(hid),
                    "raw": cam_raw.get(hid, [])[:40], "push": c.get("push", ""), "now": time.time()})
        if path == "/api/cam":
            with lock:
                cams = [{"id": h["id"], "name": h.get("name", ""), "ip": h.get("ip", ""), "group": g.get("name", ""),
                         "gid": g["id"], "note": h.get("note", ""), "state": (status.get(h["id"]) or {}).get("state", "pending"),
                         "detect": cam_cfg(h)["detect"]["enabled"],
                         "err": (cam_cache.get(h["id"]) or {}).get("err", ""),
                         "evt_err": (cam_cache.get(h["id"]) or {}).get("evt_err", ""),
                         "last": cam_lastdet.get(h["id"])} for g, h in cam_hosts() if h["id"] not in hide]
                evs = [e for e in cam_events if e.get("hid") not in hide][:30]
                return self.send_json({"cams": cams, "events": evs, "channels": cam_channels_text(),
                                       "title": config["settings"].get("title", "")})
        if path == "/api/snaps":
            with lock:
                return self.send_json(snaps_list((parse_qs(u.query).get("day") or [""])[0], hide))
        m = re.fullmatch(r"/api/snaps/file/(\d{4}-\d{2}-\d{2})/([0-9A-Za-z_]+\.jpg)", path)
        if m and SNAP_FILE_RE.fullmatch(m.group(2)) and SNAP_FILE_RE.fullmatch(m.group(2)).group(2).replace("test", "") not in hide:
            full = os.path.join(SNAP_DIR, m.group(1), m.group(2))
            if not os.path.isfile(full):
                return self.send_json({"error": "ไม่พบภาพ (อาจถูกลบตามกำหนดเก็บแล้ว)"}, 404)
            with open(full, "rb") as f:
                data = f.read()
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Cache-Control", "private, max-age=86400")
            if "dl" in u.query:
                self.send_header("Content-Disposition", f'attachment; filename="{m.group(1)}_{m.group(2)}"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if path == "/api/state":
            with lock:
                s = dict(config["settings"])
                return self.send_json({"settings": s,
                                       "root": config["root"], "groups": public_groups(hide),
                                       "status": {k: v for k, v in status.items() if k not in hide},
                                       "events": [e for e in events if not any(n in e["text"] for n in hide_nm)][:60],
                                       "env": ewl_cards(), "version": APP_VERSION,
                                       "now": time.time()})
        if path == "/":
            path = "/index.html"
        elif path == "/report":
            path = "/report.html"
        elif path == "/cameras":
            path = "/cameras.html"
        elif path == "/snapshots":
            path = "/snapshots.html"
        full = os.path.normpath(os.path.join(STATIC_DIR, path.lstrip("/")))
        if not full.startswith(STATIC_DIR) or not os.path.isfile(full):
            self.send_response(404)
            self.end_headers()
            return
        with open(full, "rb") as f:
            data = f.read()
        self.send_response(200)
        self.send_header("Content-Type", MIME.get(os.path.splitext(full)[1], "application/octet-stream"))
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    # ---- POST / PUT / DELETE
    def do_POST(self):
        if self.path.startswith("/hook/") and self.cam_hook(urlparse(self.path).path):
            return
        self.mutate("POST")

    def do_PUT(self):
        if self.path.startswith("/hook/") and self.cam_hook(urlparse(self.path).path):
            return
        self.mutate("PUT")

    def do_DELETE(self):
        self.mutate("DELETE")

    def mutate(self, method):
        parts = [p for p in urlparse(self.path).path.split("/") if p]
        if len(parts) < 2 or parts[0] != "api":
            return self.send_json({"error": "not found"}, 404)
        if len(parts) == 3 and parts[1] == "auth" and method == "POST":
            return self.auth_route(parts[2])
        role = self.role()
        if not role:
            return self.send_json({"error": "กรุณาเข้าสู่ระบบ"}, 401)
        if role != "admin":
            return self.send_json({"error": "บัญชีผู้ชมดูได้อย่างเดียว แก้ไข / ตั้งค่า / สั่งงานไม่ได้"}, 403)
        try:
            data = self.body() if method != "DELETE" else {}
        except Exception:
            return self.send_json({"error": "bad json"}, 400)
        if parts[1:] == ["tunnel", "download"] and method == "POST":   # (admin only: checked above)
            ok, msg = cloudflared_download()
            return self.send_json({"ok": ok, "detail": msg})
        if parts[1:3] in (["env", "login"], ["env", "control"]) and method == "POST":
            # these talk to the eWeLink cloud: run them outside the lock so checks keep running
            return self.send_json(self.route(method, parts[1:], data))
        with lock:
            res = self.route(method, parts[1:], data)
            if res is None:
                return self.send_json({"error": "not found"}, 404)
            save_config()
        if isinstance(res, dict) and "_cam_test" in res:         # network work outside the lock
            tmp = res["_cam_test"]
            if not tmp["ip"]:
                return self.send_json({"ok": False, "detail": "ใส่ IP กล้องก่อน"})
            img, err = cam_fetch(tmp["id"], tmp, max_age=0)
            cam_cache.pop(tmp["id"], None)
            info = cam_onvif.pop(tmp["id"], None)
            return self.send_json({"ok": bool(img), "detail": err or "ดึงภาพสำเร็จ",
                                   "url": (tmp.get("cam") or {}).get("resolved", "").split("?")[0],
                                   "onvif": bool(info), "events": bool(info and info.get("events")),
                                   "img": base64.b64encode(img).decode() if img else ""})
        if isinstance(res, dict) and res.get("_cam_alert_test"):
            cams = cam_hosts()
            img, name = None, "ทดสอบ"
            for g, h in cams:
                img, _ = cam_fetch(h["id"], h)
                if img:
                    name = h.get("name", "")
                    img = cam_burst(h["id"], h)
                    snaps_save("test" + h["id"], img)
                    break
            ca = camalert_cfg()
            a = alert_cfg()
            none = cam_channels_text()
            if none:
                return self.send_json({"ok": False, "detail": none})
            res = cam_send_alert(name, f"📷 ทดสอบแจ้งเตือนจากกล้อง {name} เวลา {time.strftime('%H:%M:%S')}", img)
            return self.send_json({"ok": "❌" not in res, "detail": res})
        trigger.set()   # re-check right away
        return self.send_json(res)

    def route(self, method, p, d):
        # /api/env  (eWeLink / Sonoff)
        if p == ["env"] and method == "PUT":
            ewl_update(d)
            ewl_wake.set()
            return ewl_public()
        if p == ["env", "login"] and method == "POST":
            ok, msg = ewl_password_login(str(d.get("account") or "").strip(), str(d.get("password") or ""),
                                         str(d.get("country_code") or "+66").strip())
            return {"ok": ok, "detail": msg}
        if p == ["env", "oauth"] and method == "POST":
            url = ewl_oauth_url(str(d.get("redirect") or ""))
            return {"ok": bool(url), "url": url, "detail": "" if url else "ยังไม่ได้ใส่ App ID / App Secret"}
        if p == ["env", "control"] and method == "POST":
            # switching a real device (AC): ask for the admin PIN again every single time
            ip = self.client_address[0]
            if too_many_fails(ip):
                return {"ok": False, "detail": "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}
            if not check_pin(str(d.get("pin") or "")):
                fail_log.setdefault(ip, []).append(time.time())
                left = 5 - len(fail_log[ip])
                if left <= 0:
                    login_alert(f"⚠️ ใส่ PIN ผิด 5 ครั้ง ตอนสั่งเปิด/ปิดอุปกรณ์ IoT จาก IP {ip} (ล็อก 5 นาที)")
                return {"ok": False, "pin": False,
                        "detail": f"PIN ไม่ถูกต้อง (เหลือ {left} ครั้ง)" if left > 0 else "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}
            fail_log.pop(ip, None)
            did = str(d.get("id") or "")
            ok, msg = ewl_control(did, bool(d.get("on")), d.get("outlet"))
            name = next((x.get("label") or x.get("name") or did for x in ewl_cache.get("devices", []) if x.get("id") == did), did)
            add_event("green" if ok else "yellow",
                      f"🔌 สั่ง{'เปิด' if d.get('on') else 'ปิด'} {name} จาก {ip}: {'สำเร็จ' if ok else msg}")
            return {"ok": ok, "detail": msg}
        if p == ["env", "refresh"] and method == "POST":
            ewl_wake.set()
            return {"ok": True}
        # /api/cam/test  {hid?, ip, cam:{...}} -> try to grab one picture with these settings
        if p == ["cam", "test"] and method == "POST":
            tmp = {"id": "test" + new_id(), "ip": str(d.get("ip") or "").strip(), "os": "camera", "cam": {}}
            if d.get("hid"):
                _, old = find_host(str(d["hid"]))
                if old:
                    tmp["cam"] = dict(old.get("cam") or {})
                    tmp["cam"].pop("resolved", None)
            cam_update(tmp, d.get("cam") or {})
            return {"_cam_test": tmp}
        # /api/alert  (MOPH Alert settings) and /api/alert/test
        if p == ["alert"] and method == "PUT":
            errs = alert_update(d)
            out = alert_public()
            out["errors"] = errs
            return out
        if p == ["alert", "test"] and method == "POST" and d.get("channel") == "cam":
            return {"_cam_alert_test": True}
        if p == ["alert", "test"] and method == "POST":
            notify = d.get("channel") == "notify"
            name = "MOPH Notify" if notify else "MOPH Alert"
            ok, detail = (notify_send if notify else moph_send)(
                "🔔 ทดสอบการแจ้งเตือนจาก Server Topology Monitor",
                [f"ถ้าได้รับข้อความนี้ แปลว่าการตั้งค่า {name} ถูกต้อง", f"เวลา {fmt_ts(time.time())}"])
            log_alert(ok, f"[{'Notify' if notify else 'Alert'}] ข้อความทดสอบ", detail)
            return {"ok": ok, "detail": detail}
        # /api/incidents/<id>  (note: what was done to fix it)
        if len(p) == 2 and p[0] == "incidents" and method == "PUT":
            for inc in incidents:
                if inc["id"] == p[1]:
                    inc["note"] = str(d.get("note") or "")[:500]
                    save_incidents()
                    return inc
            return None
        # /api/root
        if p == ["root"] and method == "PUT":
            config["root"]["name"] = str(d.get("name") or "Core Switch")[:60]
            config["root"]["ip"] = str(d.get("ip") or "")[:100]
            return config["root"]
        # /api/groups
        if p == ["groups"] and method == "POST":
            g = {"id": new_id(), "name": str(d.get("name") or "New group")[:60],
                 "kind": str(d.get("kind") or "vm")[:20],
                 "ip": str(d.get("ip") or "").strip()[:100], "hosts": [],
                 "mute_alert": bool(d.get("mute_alert")), "mute_notify": bool(d.get("mute_notify"))}
            config["groups"].append(g)
            return g
        if len(p) == 2 and p[0] == "groups":
            g = find_group(p[1])
            if not g:
                return None
            if method == "PUT":
                g["name"] = str(d.get("name") or g["name"])[:60]
                g["kind"] = str(d.get("kind") or g.get("kind", "vm"))[:20]
                if "ip" in d:
                    g["ip"] = str(d.get("ip") or "").strip()[:100]
                    status.pop("grp:" + g["id"], None)
                for k in ("mute_alert", "mute_notify", "mute_recovery"):
                    if k in d:
                        g[k] = bool(d[k])
                return g
            if method == "DELETE":
                config["groups"].remove(g)
                return {"ok": True}
        # /api/groups/<gid>/hosts
        if len(p) == 3 and p[0] == "groups" and p[2] == "hosts" and method == "POST":
            g = find_group(p[1])
            if not g:
                return None
            h = {"id": new_id(), "name": str(d.get("name") or "host")[:60],
                 "ip": str(d.get("ip") or "").strip()[:100],
                 "os": str(d.get("os") or "linux")[:20],
                 "note": str(d.get("note") or "")[:120],
                 "services": clean_services(d.get("services")),
                 "mute_alert": bool(d.get("mute_alert")), "mute_notify": bool(d.get("mute_notify")),
                 "mute_recovery": bool(d.get("mute_recovery"))}
            if h["os"] == "camera":
                cam_update(h, d.get("cam") or {})
            g["hosts"].append(h)
            if h.get("cam"):
                return dict(h, cam=cam_public_view(h))
            return h
        # /api/hosts/<hid>
        if len(p) == 2 and p[0] == "hosts":
            g, h = find_host(p[1])
            if not h:
                return None
            if method == "PUT":
                for k, n in (("name", 60), ("ip", 100), ("os", 20), ("note", 120)):
                    if k in d:
                        h[k] = str(d[k] or "").strip()[:n]
                if "services" in d:
                    h["services"] = clean_services(d["services"])
                for k in ("mute_alert", "mute_notify", "mute_recovery"):
                    if k in d:
                        h[k] = bool(d[k])
                if h.get("os") == "camera" and "cam" in d:
                    cam_update(h, d["cam"])
                if d.get("group") and d["group"] != g["id"]:
                    ng = find_group(d["group"])
                    if ng:
                        g["hosts"].remove(h)
                        ng["hosts"].append(h)
                status.pop(h["id"], None)
                if h.get("cam"):
                    return dict(h, cam=cam_public_view(h))
                return h
            if method == "DELETE":
                g["hosts"].remove(h)
                status.pop(h["id"], None)
                return {"ok": True}
        return None


LOCKED = False


def start_runtime():
    load_config()
    if viewer_ensure():                     # older config: add the view-only PIN 123456, nothing else changes
        save_config()
        print("  เพิ่ม PIN ผู้ชม (ดูอย่างเดียว) = 123456  เปลี่ยนได้ที่ปุ่ม 🔒 บนหน้าเว็บ (ผู้ดูแล)")
    load_incidents()
    load_alert_state()
    save_alert_state()


def start_threads():
    def backup_loop():
        while True:
            daily_backup()
            try:
                snaps_cleanup()
            except Exception as e:
                print(f"  ! ลบภาพเก่าไม่ได้: {e}")
            time.sleep(3600)
    threading.Thread(target=backup_loop, daemon=True).start()
    threading.Thread(target=monitor_loop, daemon=True).start()
    threading.Thread(target=ewl_loop, daemon=True).start()
    threading.Thread(target=cam_detect_loop, daemon=True).start()
    threading.Thread(target=tunnel_loop, daemon=True).start()


def serve_locked(a):
    """Folder moved from another PC / Windows account: wait for the old PIN on the web page, nothing is changed."""
    global LOCKED
    LOCKED = True
    can = key_has_pin_wrap()
    print("\n*** ข้อมูลนี้ถูกล็อกไว้กับเครื่อง/บัญชี Windows เดิม ***")
    if can:
        print(f"เปิด http://localhost:{a.port} แล้วใส่ PIN เดิม เพื่อย้ายข้อมูลมาใช้บนเครื่องนี้ (ข้อมูลครบ ไม่มีอะไรหาย)")
    else:
        print("ไฟล์ data.key นี้มาจากเวอร์ชันก่อน จึงยังปลดล็อกด้วย PIN ไม่ได้ ดูวิธีแก้ใน README หัวข้อ 'ย้ายเครื่อง'")
    print("ระหว่างนี้ยังไม่ตรวจ Server และไม่มีไฟล์ใดถูกลบหรือแก้ไข\n")
    srv = ThreadingHTTPServer((a.bind, a.port), Handler)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


def unlock_and_start(pin):
    """Called from the web page while LOCKED. Returns (ok, message)."""
    global LOCKED
    if not key_unlock_with_pin(pin):
        return False, "PIN ไม่ถูกต้อง"
    start_runtime()
    start_threads()
    LOCKED = False
    add_event("green", "ย้ายข้อมูลมาเครื่องนี้สำเร็จ (ปลดล็อกด้วย PIN เดิม)")
    return True, "ok"


def main():
    global CONFIG_PATH
    ap = argparse.ArgumentParser(description="Server Topology Monitor")
    ap.add_argument("--port", type=int, default=8080)
    ap.add_argument("--bind", default="0.0.0.0", help="0.0.0.0 = all interfaces, 127.0.0.1 = this PC only")
    ap.add_argument("--config", default=os.path.join(BASE_DIR, "config.json"))
    ap.add_argument("--reset-pin", action="store_true", help="ลบ PIN เดิม แล้วให้ตั้งใหม่จากหน้าเว็บบนเครื่องนี้ (ข้อมูลอื่นไม่หาย)")
    ap.add_argument("--export-plain", metavar="FOLDER", help="ถอดรหัสไฟล์ข้อมูลออกเป็น JSON อ่านได้ไว้ในโฟลเดอร์นี้ (สำรอง/ตรวจสอบ)")
    a = ap.parse_args()
    global INCIDENTS_PATH, KEY_PATH
    CONFIG_PATH = os.path.abspath(a.config)
    KEY_PATH = os.path.join(os.path.dirname(CONFIG_PATH), "data.key")
    INCIDENTS_PATH = os.path.join(os.path.dirname(CONFIG_PATH), "incidents.json")
    global ALERT_STATE_PATH
    ALERT_STATE_PATH = os.path.join(os.path.dirname(CONFIG_PATH), "alert_state.json")
    if any(os.path.exists(p) and not open(p, "rb").read(len(ENC_MAGIC)).startswith(ENC_MAGIC)
           for p in (CONFIG_PATH, INCIDENTS_PATH, ALERT_STATE_PATH)):
        backup_plain_before_migrate()
    enc_exists = any(os.path.exists(p) and open(p, "rb").read(len(ENC_MAGIC)).startswith(ENC_MAGIC)
                     for p in (CONFIG_PATH, INCIDENTS_PATH, ALERT_STATE_PATH))
    if enc_exists and not os.path.exists(KEY_PATH):
        print("\n*** ไม่พบไฟล์ data.key ***")
        print("ไฟล์ข้อมูลถูกเข้ารหัสไว้ แต่ไม่มี data.key อยู่ในโฟลเดอร์นี้")
        print("ให้คัดลอก data.key จากโฟลเดอร์เดิม (หรือจาก backup\\<วันที่>\\data.key) มาวางคู่กับ config.json แล้วเปิดใหม่")
        print("ไม่มีไฟล์ใดถูกลบหรือแก้ไข\n")
        return
    try:
        data_key()
        locked = False
    except KeyLocked:
        locked = True
    if locked and (a.reset_pin or a.export_plain):
        print("ยังเปิดข้อมูลไม่ได้ (data.key มาจากเครื่อง/บัญชี Windows อื่น): เปิด start.bat แล้วใส่ PIN เดิมในหน้าเว็บก่อน")
        return
    if locked:
        return serve_locked(a)
    start_runtime()
    if a.reset_pin:
        config["auth"] = {"pin": "", "salt": "", "sessions": {}}
        save_config()
        print("ลบ PIN แล้ว: เปิด http://localhost:%d บนเครื่องนี้เพื่อตั้ง PIN ใหม่" % a.port)
        return
    if a.export_plain:
        os.makedirs(a.export_plain, exist_ok=True)
        for src in (CONFIG_PATH, INCIDENTS_PATH, ALERT_STATE_PATH):
            if os.path.exists(src):
                d, _ = read_json(src)
                with open(os.path.join(a.export_plain, os.path.basename(src)), "w", encoding="utf-8") as f:
                    json.dump(d, f, ensure_ascii=False, indent=2)
        print("ส่งออกไฟล์ที่ถอดรหัสแล้วไว้ที่", os.path.abspath(a.export_plain), "(ไฟล์นี้อ่านได้ ควรลบเมื่อใช้เสร็จ)")
        return
    start_threads()
    srv = ThreadingHTTPServer((a.bind, a.port), Handler)
    print(f"Topology Monitor v{APP_VERSION} running: http://localhost:{a.port}  (config: {CONFIG_PATH})")
    if not pin_is_set():
        print(f"ยังไม่ได้ตั้ง PIN: เปิด http://localhost:{a.port} บนเครื่องนี้เพื่อตั้ง PIN 6 หลัก")
    print("Press Ctrl+C to stop.")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
