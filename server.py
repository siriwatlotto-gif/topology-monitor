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


def new_session():
    tok = secrets.token_urlsafe(32)
    a = auth_cfg()
    now = time.time()
    a["sessions"] = {k: v for k, v in (a.get("sessions") or {}).items() if v > now}
    a["sessions"][hashlib.sha256(tok.encode()).hexdigest()] = now + SESSION_DAYS * 86400
    return tok


def session_ok(tok):
    """Valid sessions slide forward: a wall screen that is used at least once a month stays signed in."""
    if not tok:
        return False
    sess = auth_cfg().get("sessions") or {}
    h = hashlib.sha256(tok.encode()).hexdigest()
    exp, now = sess.get(h), time.time()
    if not (exp and exp > now):
        return False
    if exp - now < (SESSION_DAYS - 1) * 86400:     # renew at most about once a day
        sess[h] = now + SESSION_DAYS * 86400
        save_config()
    return True


def drop_session(tok):
    (auth_cfg().get("sessions") or {}).pop(hashlib.sha256((tok or "").encode()).hexdigest(), None)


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
                  "notify_enabled": False, "notify_client_key": "", "notify_secret_key": "", "notify_url": NOTIFY_URL}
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
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            res = json.loads(r.read().decode("utf-8", "ignore") or "{}")
    except urllib.error.HTTPError as e:
        try:
            res = json.loads(e.read().decode("utf-8", "ignore") or "{}")
        except Exception:
            res = {"message_code": e.code, "message": str(e.reason)}
    except Exception as e:
        return False, f"เชื่อมต่อ {label} ไม่ได้: {e}"
    code = res.get("message_code")
    ok = code == 200
    return ok, f"{code} {res.get('message', '')}".strip()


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
            targets.append({"id": "grp:" + g["id"], "name": g["name"], "ip": g["ip"], "services": g.get("services", [])})
        targets += [dict(h, id=h["id"]) for h in g["hosts"]]
    for did, es in list(ewl_states.items()):
        if es.get("alert", True):
            targets.append({"id": "env:" + did, "name": es["label"], "ip": "", "services": [], "env": True})
    lines, worst_seen, changed = [], set(), False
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
                if a["on_recovery"] and a_st["last"]:
                    lines.append(describe(t, st, recovered=True, down_for=now - (a_st["since"] or now)))
                    worst_seen.add("green")
                a_st["since"], a_st["last"] = None, 0
            else:
                if prev == "green":
                    a_st["since"] = now
                if (cur == "red" and a["on_red"]) or (cur == "yellow" and a["on_yellow"]):
                    lines.append(describe(t, st))
                    worst_seen.add(cur)
                    a_st["last"] = now
    if changed:
        save_alert_state()
    if not lines or not (a["enabled"] or a["notify_enabled"]):
        return
    head = "🔴 แจ้งเตือน Server ล่ม" if "red" in worst_seen else "🟡 แจ้งเตือน Server มีปัญหา" if "yellow" in worst_seen else "✅ Server กลับมาปกติ"
    title = f"{head} ({len(lines)} รายการ)"
    lines = lines + [f"เวลา {fmt_ts(now)}", (snap["settings"].get("title") or "Server Topology Monitor")]

    def run():
        if a["enabled"]:
            ok, detail = moph_send(title, lines, a)
            log_alert(ok, "[Alert] " + title + " · " + "; ".join(lines[:3]), detail)
        if a["notify_enabled"]:
            ok, detail = notify_send(title, lines, a)
            log_alert(ok, "[Notify] " + title + " · " + "; ".join(lines[:3]), detail)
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
            "notify_secret_set": bool(a["notify_secret_key"]), "notify_url": a["notify_url"],
            "log": alert_log[:20]}


def alert_update(d):
    a = alert_cfg()
    for k in ("enabled", "on_yellow", "on_red", "on_recovery", "notify_enabled"):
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
                    "hum_warn": 70.0, "hum_low": 0.0, "alert": True}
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
        with urllib.request.urlopen(req, timeout=20) as r:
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
    if state not in ewl_oauth_states:
        return False, "state ไม่ตรง (ลองกดเชื่อมบัญชีใหม่อีกครั้ง)"
    ewl_oauth_states.pop(state, None)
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
        if not dv["online"]:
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
        ewl_states[dv["id"]] = {"state": st, "label": label, "alert": s["alert"],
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
            "poll_sec": a["poll_sec"], "updated": ewl_cache["updated"], "error": ewl_cache["error"], "devices": devs}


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
    if "poll_sec" in d:
        try:
            a["poll_sec"] = max(20, min(3600, int(d["poll_sec"])))
        except Exception:
            pass
    devs = dict(a.get("devices") or {})
    for did, s in (d.get("devices") or {}).items():
        cur = dict(EWL_DEV_DEFAULTS)
        cur.update(devs.get(did, {}))
        for k in ("show", "alert"):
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


def build_report(month):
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
        with lock:
            return pin_is_set() and session_ok(self.token())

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
                cookie = self.set_cookie(new_session(), 10 * 365 * 86400)
                save_config()
                add_event("green", "ตั้ง PIN เข้าระบบแล้ว")
            elif action == "login":
                if too_many_fails(ip):
                    return self.send_json({"error": "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 429)
                if not check_pin(str(d.get("pin") or "")):
                    fail_log.setdefault(ip, []).append(time.time())
                    left = 5 - len(fail_log[ip])
                    return self.send_json({"error": f"PIN ไม่ถูกต้อง (เหลือ {left} ครั้ง)" if left > 0 else "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 403)
                fail_log.pop(ip, None)
                if not key_has_pin_wrap():           # data.key from an older version: add the PIN copy now
                    key_wrap_pin(str(d.get("pin")))
                cookie = self.set_cookie(new_session(), 10 * 365 * 86400)
                save_config()
            elif action == "logout":
                drop_session(self.token())
                cookie = self.set_cookie("", 0)
                save_config()
            elif action == "change":
                if not session_ok(self.token()):
                    return self.send_json({"error": "กรุณาเข้าสู่ระบบ"}, 401)
                if too_many_fails(ip):
                    return self.send_json({"error": "ใส่ PIN ผิดหลายครั้ง กรุณารอ 5 นาที"}, 429)
                if not check_pin(str(d.get("old") or "")):
                    fail_log.setdefault(ip, []).append(time.time())
                    return self.send_json({"error": "PIN เดิมไม่ถูกต้อง"}, 403)
                new = str(d.get("pin") or "")
                if not re.fullmatch(r"\d{6}", new):
                    return self.send_json({"error": "PIN ใหม่ต้องเป็นตัวเลข 6 หลัก"}, 400)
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

    # ---- GET
    def do_GET(self):
        u = urlparse(self.path)
        path = u.path
        if path == "/login":
            return self.send_static("login.html")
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
                return self.send_json({"pin_set": pin_is_set(), "local": self.is_local(),
                                       "logged_in": pin_is_set() and session_ok(self.token())})
        if not self.authorized():
            if path.startswith("/api/"):
                return self.send_json({"error": "กรุณาเข้าสู่ระบบ"}, 401)
            self.send_response(302)
            self.send_header("Location", "/login")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        month = (parse_qs(u.query).get("month") or [""])[0]
        if path == "/api/report":
            return self.send_json(build_report(month))
        if path in ("/api/report.csv", "/api/report.xlsx"):
            rep = build_report(month)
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
        if path == "/api/ewelink/callback":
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
        if path == "/api/alert":
            with lock:
                return self.send_json(alert_public())
        if path == "/api/state":
            with lock:
                s = dict(config["settings"])
                return self.send_json({"settings": s,
                                       "root": config["root"], "groups": config["groups"],
                                       "status": status, "events": events[:60], "env": ewl_cards(),
                                       "now": time.time()})
        if path == "/":
            path = "/index.html"
        elif path == "/report":
            path = "/report.html"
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
        self.mutate("POST")

    def do_PUT(self):
        self.mutate("PUT")

    def do_DELETE(self):
        self.mutate("DELETE")

    def mutate(self, method):
        parts = [p for p in urlparse(self.path).path.split("/") if p]
        if len(parts) < 2 or parts[0] != "api":
            return self.send_json({"error": "not found"}, 404)
        if len(parts) == 3 and parts[1] == "auth" and method == "POST":
            return self.auth_route(parts[2])
        if not self.authorized():
            return self.send_json({"error": "กรุณาเข้าสู่ระบบ"}, 401)
        try:
            data = self.body() if method != "DELETE" else {}
        except Exception:
            return self.send_json({"error": "bad json"}, 400)
        if parts[1:3] in (["env", "login"], ["env", "control"]) and method == "POST":
            # these talk to the eWeLink cloud: run them outside the lock so checks keep running
            return self.send_json(self.route(method, parts[1:], data))
        with lock:
            res = self.route(method, parts[1:], data)
            if res is None:
                return self.send_json({"error": "not found"}, 404)
            save_config()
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
            ok, msg = ewl_control(str(d.get("id") or ""), bool(d.get("on")), d.get("outlet"))
            return {"ok": ok, "detail": msg}
        if p == ["env", "refresh"] and method == "POST":
            ewl_wake.set()
            return {"ok": True}
        # /api/alert  (MOPH Alert settings) and /api/alert/test
        if p == ["alert"] and method == "PUT":
            errs = alert_update(d)
            out = alert_public()
            out["errors"] = errs
            return out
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
                 "ip": str(d.get("ip") or "").strip()[:100], "hosts": []}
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
                 "services": clean_services(d.get("services"))}
            g["hosts"].append(h)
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
                if d.get("group") and d["group"] != g["id"]:
                    ng = find_group(d["group"])
                    if ng:
                        g["hosts"].remove(h)
                        ng["hosts"].append(h)
                status.pop(h["id"], None)
                return h
            if method == "DELETE":
                g["hosts"].remove(h)
                status.pop(h["id"], None)
                return {"ok": True}
        return None


LOCKED = False


def start_runtime():
    load_config()
    load_incidents()
    load_alert_state()
    save_alert_state()


def start_threads():
    def backup_loop():
        while True:
            daily_backup()
            time.sleep(3600)
    threading.Thread(target=backup_loop, daemon=True).start()
    threading.Thread(target=monitor_loop, daemon=True).start()
    threading.Thread(target=ewl_loop, daemon=True).start()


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
    print(f"Topology Monitor running: http://localhost:{a.port}  (config: {CONFIG_PATH})")
    if not pin_is_set():
        print(f"ยังไม่ได้ตั้ง PIN: เปิด http://localhost:{a.port} บนเครื่องนี้เพื่อตั้ง PIN 6 หลัก")
    print("Press Ctrl+C to stop.")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
