#!/usr/bin/env python3
"""sitewatch.py: read-only site feed for the watcher (Lead 15:36; from team/lead/sitewatch/sitewatch.py). Reads only the
static export data.pequalnp.com head.json + live.json (the files the site's own pages poll), never the desk. One read
of each per SITE_POLL (30) s, curl with ETag (live.json is cached 30 s by the site).

Parses the makers' seat-to-seat messages (live.json "messages", last hour) into events:
  minted     "minted ... L-meta-A..B (n)"   (also "held A..B", "registered ... A..B")    -> ranges with their label
  yes        "YES by hash on <list> <hash> (n)"                                            -> a list approved for minting
  status     head.json status note changed (the strategy orchestrator's note)
Outputs in $WATCH_HOME: site_events.jsonl (every event once), prearm.json (approved lists and minted ranges of the last
60 min: the PRE-ARM signal for asknext; it never triggers an ask by itself), site_msgs.jsonl (every message once).
Alerts (watch.log tags, so alerts.md): SITE-MINTED (a minted range), SITE-YES (a list approved), SITE-NOGEN (a minted
range listed in gaps.json and our families solve under half of it: "family announced, no generator").
Bus hook (team/comms, optional): env WATCH_BUS=1 and $WATCH_BUS_PY (bus.py) -> `bus.py pub site <event json>`, fail
open (the bus is a convenience; the files above are the record).
  python3 watch/sitewatch.py once      one pass, print the new events (no watcher needed)"""
import hashlib, json, os, re, subprocess, sys, threading, time

DATA = "https://data.pequalnp.com/"
POLL = float(os.environ.get("SITE_POLL", "60"))   # Lead 16:31 data budget: head+live = 2 req per poll
RANGE = re.compile(r"L-meta-(\d+)\s*(?:\.\.|to|-)\s*(?:L-meta-)?(\d+)(?:\s*\((\d+)\))?")
MINT = re.compile(r"\b(minted|registered|held list|held|search list|value list|list)\b[^.;:]*?$", re.I)
YES = re.compile(r"\bYES\b(?: by hash| recorded| by me too)?(?: by hash)? on ([a-z0-9][A-Za-z0-9_.+-]*) (?:lists? [0-9, and]+ )?\(?([0-9a-f]{8})\b(?:[^()]*?\((\d+)\))?")


AND_ON = re.compile(r"\band on ([a-z0-9][A-Za-z0-9_.+-]*) (?:lists? [0-9, and]+ )?\(?([0-9a-f]{8})\b")


def _curl(url, etag=None):
    import tempfile
    d = tempfile.mkdtemp(prefix="site-")
    hf, bf = os.path.join(d, "h"), os.path.join(d, "b")
    cmd = ["curl", "-sS", "--max-time", "20", "-D", hf, "-o", bf, "-w", "%{http_code}", "-A", "pnp-watch-sitewatch"]
    if etag:
        cmd += ["-H", f"If-None-Match: {etag}"]
    try:
        code = subprocess.run(cmd + [url], capture_output=True, text=True, timeout=30).stdout.strip()
        hd = open(hf, errors="replace").read() if os.path.exists(hf) else ""
        body = open(bf, errors="replace").read() if os.path.exists(bf) else ""
    finally:
        subprocess.run(["rm", "-rf", d])
    et = next((l.split(":", 1)[1].strip() for l in hd.splitlines() if l.lower().startswith("etag:")), etag)
    return code, et, body


BUS_RE = re.compile(r"[^A-Za-z0-9_.:,=/+\- ]")


def bus_pub(ch, line):
    """Fail-open publish to the team bus (env WATCH_BUS=1; client WATCH_BUS_PY, default watch/bus.py next to this file;
    the client needs UPSTASH_URL and, outside the cloud, UPSTASH_TOKEN)."""
    if os.environ.get("WATCH_BUS", "0") != "1" and not os.path.exists(
            os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "bus_on")):
        return
    bp = os.environ.get("WATCH_BUS_PY") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "bus.py")
    try:
        subprocess.Popen([sys.executable, "-I", bp, "pub", ch, BUS_RE.sub("_", line)[:180]],
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except Exception:
        pass


def parse(m):
    """Events of one message: [{"ev": "minted", "a", "b", "n", "label"}, {"ev": "yes", "list", "hash", "n"}]"""
    out = []
    txt = m.get("text") or ""
    if re.search(r"\bminted\b|\bregistered\b", txt, re.I):
        for x in RANGE.finditer(txt):
            a, b = int(x.group(1)), int(x.group(2))
            if b < a or b - a > 5000:
                continue
            pre = txt[max(0, x.start() - 80):x.start()]
            lab = re.sub(r"\s+", " ", pre.split(",")[-1].split(":")[-1]).strip()[-60:]
            out.append(dict(ev="minted", a=a, b=b, n=int(x.group(3) or (b - a + 1)), label=lab))
    for y in YES.finditer(txt):
        out.append(dict(ev="yes", list=y.group(1), hash=y.group(2), n=int(y.group(3) or 0)))
        # "... and on LIST2 lists 1, 3 and 5 (HASH2, ...)" in the same sentence
        for z in AND_ON.finditer(txt[y.end():].split(".")[0]):
            out.append(dict(ev="yes", list=z.group(1), hash=z.group(2), n=0))
    for e in out:
        e.update(at=m.get("at"), frm=m.get("from"), to=m.get("to"))
    return out


class Site:
    def __init__(self, home, log, alert, can_solve=None):
        self.home, self.log, self.alert, self.can_solve = home, log, alert, can_solve
        self.et = {}; self.status_at = None; self.minted = []    # [(t, ev)]
        self.yes = []; self.seen = set(); self.checked = set()
        self.quiet = not os.path.exists(os.path.join(home, "site_seen.txt"))   # first run ever: baseline, no alerts
        try:
            for l in open(os.path.join(home, "site_seen.txt")):
                self.seen.add(l.strip())
        except OSError:
            pass

    def _w(self, name, obj):
        try:
            with open(os.path.join(self.home, name), "a") as f:
                f.write(json.dumps(obj, ensure_ascii=False) + "\n")
        except OSError:
            pass

    def _bus(self, ev):
        """team/comms bus (ids only, [A-Za-z0-9_.:,=/+- ], 200 chars): channel site, lines `minted A,B`, `yes LIST`,
        `status SEAT`. The full event stays in site_events.jsonl."""
        if ev["ev"] == "minted":
            line = f"minted L-meta-{ev['a']},L-meta-{ev['b']} n={ev['n']}"
        elif ev["ev"] == "yes":
            line = f"yes {ev['list']} {ev['hash']} n={ev['n']}"
        else:
            line = f"status {ev.get('frm') or '-'}"
        bus_pub("site", line)

    def poll(self):
        """One pass; returns the new events."""
        new = []
        code, et, body = _curl(DATA + "head.json", self.et.get("h"))
        if code == "200":
            self.et["h"] = et
            st = (json.loads(body).get("status") or {})
            if st.get("at") and st["at"] != self.status_at:
                if self.status_at is not None:
                    new.append(dict(ev="status", at=st["at"], frm=st.get("seat"), text=(st.get("text") or "")[:600]))
                self.status_at = st["at"]
        code, et, body = _curl(DATA + "live.json", self.et.get("l"))
        if code == "200":
            self.et["l"] = et
            for m in reversed(json.loads(body).get("messages") or []):
                k = hashlib.sha1(((m.get("from") or "") + "|" + (m.get("text") or "")).encode()).hexdigest()[:16]
                if k in self.seen:
                    continue
                self.seen.add(k)
                try:
                    with open(os.path.join(self.home, "site_seen.txt"), "a") as f:
                        f.write(k + "\n")
                except OSError:
                    pass
                self._w("site_msgs.jsonl", m)
                new += parse(m)
        now = time.time()
        quiet, self.quiet = self.quiet, False
        for e in new:
            self._w("site_events.jsonl", e)
            if quiet:
                continue
            self._bus(e)
            if e["ev"] == "minted":
                self.minted.append((now, e))
                self.alert("SITE-MINTED", f"{e['frm']}: L-meta-{e['a']}..{e['b']} ({e['n']}) {e['label']}")
            elif e["ev"] == "yes":
                self.yes.append((now, e))
                self.alert("SITE-YES", f"{e['frm']}: list {e['list']} {e['hash']} ({e['n']}) approved for minting")
        self.minted = [x for x in self.minted if now - x[0] < 3600]
        self.yes = [x for x in self.yes if now - x[0] < 3600]
        try:
            tmp = os.path.join(self.home, "prearm.json.tmp")
            json.dump({"t": now, "minted": [e for _, e in self.minted], "yes": [e for _, e in self.yes]}, open(tmp, "w"))
            os.replace(tmp, os.path.join(self.home, "prearm.json"))
        except OSError:
            pass
        return new

    def check_listed(self, gaps):
        """SITE-NOGEN: a minted range whose units are listed now and our families solve under half of them."""
        if not self.can_solve:
            return
        by = {}
        for g in gaps:
            m = re.fullmatch(r"L-meta-(\d+)", g.get("id", ""))
            if m:
                by[int(m.group(1))] = g
        for _, e in self.minted:
            key = (e["a"], e["b"])
            if key in self.checked:
                continue
            lst = [by[i] for i in range(e["a"], e["b"] + 1) if i in by]
            if len(lst) < max(1, (e["b"] - e["a"] + 1) // 2):
                continue                 # not listed yet (or mostly settled): look again next read
            self.checked.add(key)
            k = sum(1 for g in lst if self.can_solve(g))
            tp = sorted({str((g.get("faithful_by_template") or {}).get("template") or "?") for g in lst})
            if k * 2 < len(lst):
                self.alert("SITE-NOGEN", f"minted L-meta-{e['a']}..{e['b']} ({', '.join(tp)[:80]}) listed: our families "
                                         f"solve {k} of {len(lst)}: family announced, no generator")
            else:
                self.log("SITE-COVERED", f"L-meta-{e['a']}..{e['b']} ({', '.join(tp)[:80]}): {k} of {len(lst)} solvable")

    def start(self):
        def loop():
            while True:
                try:
                    self.poll()
                except Exception as e:
                    self.log("SITE-ERROR", repr(e)[:160])
                time.sleep(POLL)
        threading.Thread(target=loop, daemon=True).start()
        return self


def selftest():
    m = {"at": "2026-11-26T15:26:22Z", "from": "seat-clb-1", "to": "seat-strat-1",
         "text": "clb-1: minted on redteam-2's read: the true 5 by 5 value list, L-meta-20824..20845 (22), and its held list, L-meta-20846..20880 (35)."}
    ev = parse(m)
    assert [(e["a"], e["b"], e["n"]) for e in ev] == [(20824, 20845, 22), (20846, 20880, 35)], ev
    y = parse({"text": "redteam-2: YES by hash on sp55-search3 6eaa15d4 (34)."})
    assert y and y[0]["ev"] == "yes" and y[0]["list"] == "sp55-search3" and y[0]["n"] == 34, y
    assert parse({"text": "lib-1: I take the even lists"}) == []
    z = parse({"text": "redteam-1: YES recorded on tl5-ao-held 1e6b659c and on tl5-not-held lists 1, 3 and 5 (3aafca95, x)."})
    assert [(e["list"], e["hash"]) for e in z] == [("tl5-ao-held", "1e6b659c"), ("tl5-not-held", "3aafca95")], z
    return True


if __name__ == "__main__":
    assert selftest()
    if sys.argv[1:2] == ["once"]:
        import tempfile
        s = Site(tempfile.mkdtemp(), lambda *a: print(*a), lambda k, w: print(k, w))
        for e in s.poll():
            print(json.dumps(e))
    else:
        print("sitewatch selftest OK")
