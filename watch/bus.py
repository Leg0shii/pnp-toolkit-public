#!/usr/bin/env python3
"""Team bus on Upstash Redis REST (HTTPS 443 only, stdlib only). Ids only, never names.
Env: UPSTASH_URL (https://<db>.upstash.io). UPSTASH_TOKEN optional: cloud sessions get the
Authorization header injected by the proxy (Network secret); PC/Actions set UPSTASH_TOKEN.
  bus.py pub <ch> <msg>            XADD log:<ch> + PUBLISH <ch>          (~1 call)
  bus.py wait <ch> [regex] [secs]  SSE subscribe, print first match, exit 0 (124 on timeout)
  bus.py since <ch> [id]           replay log:<ch> after stream id (default: last 20)
  bus.py lock <key> <who> [ttl]    SET lock:<key> NX EX; exit 0 = ours, 1 = held (prints holder)
  bus.py unlock <key> <who>        delete only if we hold it
  bus.py stop <why> | go | stopped ctl:stop flag (+ alert event); stopped exits 1 if stop is set
  bus.py st <agent> <line> | sts   status hash, read on own wake (no wake per message)
  bus.py lat [n]                   pub->wait round trip test
  bus.py mail <to> <from> [file|-] note (max 1200 chars) -> team/inbox/<to>/<n>.md; wire: "MAIL n from"
  bus.py inbox <role>              print unread notes once (waits up to 30 s for mount lag), mark read
  bus.py selftest <role>           roll-call: pub+sub round trip on channel roll, sets status
FAIL CLOSED: exit 2 = bus unreachable/unknown. Callers then act as today (git path, existing
auto-stop). lock is only a fast PRE-FILTER in front of the deskguard git claim (Lead rule).
"""
import json, os, re, sys, time, urllib.request, threading

URL = os.environ.get("UPSTASH_URL", "https://example.upstash.io").rstrip("/")
TOK = os.environ.get("UPSTASH_TOKEN")
if not TOK:                      # PC: the token is kept in a private file (chmod 600), never in git or chat
    try:
        TOK = open(os.path.expanduser("~/.config/pnp/upstash_token")).read().strip() or None
    except OSError:
        pass
INBOX = os.environ.get("BUS_INBOX", "/mnt/project-files/team/inbox")


def _req(path, body=None, stream=False, timeout=3):
    h = {"Content-Type": "application/json"}
    if TOK:
        h["Authorization"] = "Bearer " + TOK
    if stream:
        h["Accept"] = "text/event-stream"
    data = json.dumps(body).encode() if body is not None else b""
    r = urllib.request.Request(URL + path, data=data, headers=h, method="POST")
    return urllib.request.urlopen(r, timeout=timeout)


def cmd(*a):
    return json.load(_req("", list(map(str, a)))).get("result")


def pipe(*cmds):
    return [x.get("result") for x in json.load(_req("/pipeline", [list(map(str, c)) for c in cmds]))]


NOLOG = {"gaps", "site", "roll"}  # full records stay in the watcher's jsonl files
SAFE = re.compile(r"^[A-Za-z0-9_.:,=/+\- ]{0,200}$")  # ids, event names, times only


def pub(ch, msg):
    if not SAFE.match(msg) or not SAFE.match(ch):
        sys.exit("bus: payload refused (ids, event names, times only)")
    m = "%.3f %s" % (time.time(), msg)
    if ch in NOLOG or ch.startswith("lat"):  # budget: high-volume channels skip the replay log (1 command, not 2)
        return [cmd("PUBLISH", ch, m)]
    return pipe(["XADD", "log:" + ch, "MAXLEN", "~", "500", "*", "m", m], ["PUBLISH", ch, m])


def wait(ch, pat=".", secs=3600.0, ready=None):
    rx = re.compile(pat)
    end = time.time() + secs
    while time.time() < end:
        try:
            resp = _req("/subscribe/" + ch, stream=True, timeout=min(300, max(5, end - time.time())))
            for raw in resp:
                line = raw.decode(errors="replace").strip()
                if not line.startswith("data:"):
                    continue
                kind, _, rest = line[5:].strip().partition(",")
                if kind == "subscribe" and ready:
                    ready.set()
                if kind != "message":
                    continue
                msg = rest.partition(",")[2]
                if rx.search(msg):
                    return msg
        except Exception as e:  # dropped stream (proxy idle cut, restart): resubscribe
            if getattr(e, "code", 0) in (400, 401, 403):
                raise
            if time.time() >= end:
                break
            sys.stderr.write("bus: resubscribe (%s)\n" % type(e).__name__)
            time.sleep(0.5)
    return None


def main(a):
    if not URL:
        sys.exit("bus: UPSTASH_URL not set")
    c = a[0] if a else "-h"
    if c == "pub":
        pub(a[1], " ".join(a[2:]))
    elif c == "wait":
        m = wait(a[1], a[2] if len(a) > 2 else ".", float(a[3]) if len(a) > 3 else 3600)
        if m is None:
            sys.exit(124)
        print(m)
    elif c == "since":
        r = cmd("XRANGE", "log:" + a[1], "(" + a[2], "+") if len(a) > 2 else \
            list(reversed(cmd("XREVRANGE", "log:" + a[1], "+", "-", "COUNT", "20") or []))
        for sid, f in r or []:
            print(sid, f[1])
    elif c == "lock":
        ttl = a[3] if len(a) > 3 else "3600"
        if cmd("SET", "lock:" + a[1], a[2], "NX", "EX", ttl) == "OK":
            return
        print(cmd("GET", "lock:" + a[1]))
        sys.exit(1)
    elif c == "unlock":
        lua = "if redis.call('get',KEYS[1])==ARGV[1] then return redis.call('del',KEYS[1]) end return 0"
        print(cmd("EVAL", lua, 1, "lock:" + a[1], a[2]))
    elif c == "stop":
        pipe(["SET", "ctl:stop", " ".join(a[1:]) or "stop"])
        pub("alert", "STOP " + " ".join(a[1:]))
    elif c == "go":
        cmd("DEL", "ctl:stop")
        pub("alert", "GO")
    elif c == "stopped":
        v = cmd("GET", "ctl:stop")
        if v:
            print(v)
            sys.exit(1)
    elif c == "st":
        if not SAFE.match(a[1]) or not SAFE.match(" ".join(a[2:])):
            sys.exit("bus: payload refused (ids, event names, times only)")
        cmd("HSET", "status", a[1], "%s %s" % (time.strftime("%H:%M", time.gmtime()), " ".join(a[2:])))
    elif c == "sts":
        r = cmd("HGETALL", "status") or []
        for k, v in zip(r[::2], r[1::2]):
            print(k, v)
    elif c == "mail":
        to, frm = a[1], a[2]
        if not SAFE.match(to + frm):
            sys.exit("bus: bad role")
        src = a[3] if len(a) > 3 else "-"
        text = (sys.stdin.read() if src == "-" else open(src).read()).strip()
        if len(text) > 1200:
            sys.exit("bus: mail over 1200 chars; put details in a file and mail the path")
        n = cmd("INCR", "mailn:" + to)
        d = os.path.join(INBOX, to); os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, "%06d.md" % n), "w") as f:
            f.write("## %s #%d from %s\n%s\n" % (time.strftime("%H:%M:%S", time.gmtime()), n, frm, text))
        pub("to-" + to, "MAIL %d %s" % (n, frm))
        print("mailed", to, n)
    elif c == "inbox":
        role = a[1]; d = os.path.join(INBOX, role); off = os.path.join(INBOX, "." + role + ".off")
        last = int(open(off).read() or 0) if os.path.exists(off) else 0
        top = int(cmd("GET", "mailn:" + role) or 0)
        names = lambda: sorted(x for x in (os.listdir(d) if os.path.isdir(d) else []) if x.endswith(".md"))
        t_end = time.time() + 30
        while time.time() < t_end and not any(int(x[:-3]) == top for x in names()) and top > last:
            time.sleep(2)  # shared mount lags ~10 s behind the bus
        new = [x for x in names() if int(x[:-3]) > last]
        for x in new:
            sys.stdout.write(open(os.path.join(d, x)).read())
        if new:
            open(off, "w").write(str(max(int(x[:-3]) for x in new)))
        elif top > last:
            print("bus: mail #%d not on the mount yet; run inbox again" % top)
    elif c == "selftest":
        role, ev, box = a[1], threading.Event(), {}
        t = threading.Thread(target=lambda: box.update(m=wait("roll", r" ping %s$" % re.escape(role), 15, ev)), daemon=True)
        t.start(); ev.wait(10); t0 = time.time()
        pub("roll", "ping " + role); t.join(16)
        if not box.get("m"):
            print("SELFTEST FAIL", role, "(published but did not receive)"); sys.exit(1)
        ms = round((time.time() - t0) * 1000)
        pub("roll", "ok %s ms=%d" % (role, ms))
        cmd("HSET", "status", role, "%s selftest ok ms=%d" % (time.strftime("%H:%M", time.gmtime()), ms))
        print("SELFTEST OK", role, "ms=%d" % ms)
    elif c == "lat":  # warm subscriber, n publishes; prints publish->receive ms
        n, ch, got, ev = int(a[1]) if len(a) > 1 else 5, "lat%d" % os.getpid(), {}, threading.Event()
        def sub():
            r = _req("/subscribe/" + ch, stream=True, timeout=60)
            for raw in iter(r.fp.readline, b""):
                l = raw.decode().strip()
                if l.startswith("data: subscribe"):
                    ev.set()
                elif l.startswith("data: message"):
                    got[l.rsplit(",", 1)[1]] = time.time()
        threading.Thread(target=sub, daemon=True).start(); ev.wait(10)
        out = []
        for i in range(n):
            t0 = time.time(); cmd("PUBLISH", ch, "x%d" % i); time.sleep(0.3)
            out.append(round((got.get("x%d" % i, t0 - 1) - t0) * 1000))
        print("pub->recv ms", out)
    else:
        print(__doc__)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except SystemExit:
        raise
    except Exception as e:
        sys.stderr.write("bus: unreachable (%s %s)\n" % (type(e).__name__, getattr(e, "code", "")))
        sys.exit(2)
