#!/usr/bin/env python3
"""feedpoll.py: ONE shared feed poller per box (Lead 12:11). Every FEEDPOLL_S (20) s it reads data.pequalnp.com
head.json and the new feed pages (no desk reads, no desk calls), keeps every lemma_proposed step that gaps.json does
not list yet, predicts its statement from the title (watch/feed.py Learner: title shape -> statement shape, taught by
every listed step; persisted in FEEDPOLL_HOME/feed_examples.json) and writes a gaps-like file for script families:

  $FEEDPOLL_OUT (default /tmp/pnp-feed.json), replaced atomically:
  {"updated": <epoch>, "updated_utc": "...", "desk_max": "<highest listed L-meta id>",
   "gaps": [{"id": "L-meta-N", "proposed_at": "<feed time>", "seat": "...", "title": "<feed title>",
             "statement": "<predicted statement>" | "", "why": "<why no prediction>", "module": "PEqualNP.Outside.L_meta_N",
             "example": "<listed step the prediction was copied from>", "feed": true}, ...]}

Families treat each entry like a gaps.json step whose statement is a PREDICTION: lookup families can file it at once
(watch.py EARLY lane / ready/ push); a wrong prediction only costs a failed check. Entries leave the file when the step
lists (gaps.json; an L-meta id at or below the highest listed one counts as listed or closed), after FEEDPOLL_HOLD_H
(6) h, or when checked or retired in the feed. One live copy per box (flock on
FEEDPOLL_HOME/feedpoll.lock). gaps.json is read with an ETag every FEEDPOLL_GAPS_S (60) s.
  feedpoll.py            run (foreground; start it under nohup/setsid)
  feedpoll.py once       one pass, print the file
  feedpoll.py test       title-prediction self-test on two listed mask steps"""
import fcntl, json, os, re, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import feed as F  # noqa: E402

DATA = "https://data.pequalnp.com/"
GAPS = DATA + "data/desk/gaps.json"
HOME = os.environ.get("FEEDPOLL_HOME", os.path.expanduser("~/.pnp-feedpoll"))
OUT = os.environ.get("FEEDPOLL_OUT", "/tmp/pnp-feed.json")
POLL = float(os.environ.get("FEEDPOLL_S", "20"))
GAPS_S = float(os.environ.get("FEEDPOLL_GAPS_S", "60"))
HOLD = float(os.environ.get("FEEDPOLL_HOLD_H", "6")) * 3600
PAGES = int(os.environ.get("FEEDPOLL_PAGES", "8"))


def curl(url, etag=None, timeout=60):
    """(status, body text); with etag (a file path): conditional GET, status 304 = unchanged"""
    cmd = ["curl", "-s", "-m", str(timeout), "-w", "\n%{http_code}", "--compressed", url]
    if etag:
        cmd[1:1] = ["--etag-save", etag + ".new"] + (["--etag-compare", etag] if os.path.exists(etag) else [])
    r = subprocess.run(cmd, capture_output=True, text=True)
    body, _, code = r.stdout.rpartition("\n")
    if etag and code == "200" and os.path.exists(etag + ".new"):
        os.replace(etag + ".new", etag)
    return code, body


def title_of(e):
    s = e.get("sentence") or ""
    pre = f"{e.get('seat', '')} proposed {e.get('lemma_id', '')}: "
    return s[len(pre):] if s.startswith(pre) else (s.split(": ", 1)[1] if ": " in s else s)


class Poller:
    def __init__(self):
        os.makedirs(HOME, exist_ok=True)
        self.learner = F.Learner(os.path.join(HOME, "feed_examples.json"))
        self.listed = set(); self.desk_max = ""; self.gaps_t = 0
        self.props = {}; self.last_seq = None; self.last_page = None
        try:
            st = json.load(open(os.path.join(HOME, "state.json")))
            self.props, self.last_seq = st.get("props", {}), st.get("last_seq")
        except Exception:
            pass

    def gaps(self):
        if time.time() - self.gaps_t < GAPS_S:
            return
        self.gaps_t = time.time()
        code, body = curl(GAPS, etag=os.path.join(HOME, "gaps.etag"), timeout=120)
        if code == "304" and self.listed:
            return
        if code != "200":
            if code == "304":                    # first pass after a restart: fetch the body once
                os.remove(os.path.join(HOME, "gaps.etag")); self.gaps_t = 0
            return
        try:
            gs = json.loads(body)["gaps"]
        except Exception:
            return
        self.listed = {g["id"] for g in gs}
        ms = [int(g["id"].rsplit("-", 1)[1]) for g in gs if re.fullmatch(r"L-meta-\d+", g["id"])]
        self.desk_max = "L-meta-%d" % max(ms) if ms else ""
        self.learner.learn(gs); self.learner.save()
        for gid in [k for k, p in self.props.items() if p.get("feed") and not p["statement"]]:
            self._predict(self.props[gid])       # new examples may explain an older title

    def events(self):
        code, body = curl(DATA + "head.json", timeout=30)
        if code != "200":
            return []
        page = (json.loads(body).get("files") or {}).get("feed")
        if not page or page == self.last_page:
            return []
        evs = []; url = page
        for _ in range(PAGES):
            code, body = curl(DATA + url, timeout=30)
            if code != "200":
                break
            d = json.loads(body); es = d.get("events") or []; evs += es
            if self.last_seq is not None and (not es or min(e.get("seq", 0) for e in es) <= self.last_seq):
                break
            if not d.get("prev"):
                break
            url = d["prev"]
        self.last_page = page
        new = [e for e in evs if self.last_seq is None or e.get("seq", 0) > self.last_seq]
        if evs:
            self.last_seq = max([self.last_seq or 0] + [e.get("seq", 0) for e in evs])
        return sorted(new, key=lambda e: e.get("seq", 0))

    def _predict(self, p):
        st, ex = self.learner.predict(p["id"], p["title"])
        p["statement"], p["why"], p["example"] = (st, "", ex.get("id", "")) if st else ("", ex, "")

    def step(self):
        self.gaps()
        for e in self.events():
            gid = e.get("lemma_id")
            if not gid:
                continue
            if e.get("kind") in ("lemma_retired", "lemma_checked"):
                self.props.pop(gid, None); continue
            if e.get("kind") != "lemma_proposed" or gid in self.listed or gid in self.props:
                continue
            p = {"id": gid, "proposed_at": e.get("at", ""), "seat": e.get("seat", ""), "title": title_of(e),
                 "module": "PEqualNP.Outside." + gid.replace("-", "_"), "feed": True, "t": time.time()}
            self._predict(p); self.props[gid] = p
        now = time.time()
        # not listed = above the highest listed id (a lower id missing from gaps.json was listed and is closed)
        dm = int(self.desk_max.rsplit("-", 1)[1]) if self.desk_max else 0
        def above(k):
            m = re.fullmatch(r"L-meta-(\d+)", k)
            return not m or int(m.group(1)) > dm
        self.props = {k: p for k, p in self.props.items()
                      if k not in self.listed and above(k) and now - p.get("t", now) < HOLD}
        out = {"updated": int(now), "updated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)),
               "desk_max": self.desk_max, "gaps": sorted(self.props.values(), key=lambda p: p["id"])}
        with open(OUT + ".tmp", "w") as f:
            json.dump(out, f)
        os.replace(OUT + ".tmp", OUT)
        with open(os.path.join(HOME, "state.json.tmp"), "w") as f:
            json.dump({"props": self.props, "last_seq": self.last_seq}, f)
        os.replace(os.path.join(HOME, "state.json.tmp"), os.path.join(HOME, "state.json"))
        return out


def selftest():
    L = F.Learner("/dev/null")
    ex = [{"id": "L-meta-19175", "title": "The 4 by 4 bipartite graph with mask 4683 is represented on the one-a-side promise by an AND/OR/NOT circuit of fan-in two with at most 8 gates",
           "statement": "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4683 : ℕ).testBit (4 * u.val + v.val)) C"},
          {"id": "L-meta-19177", "title": "The 4 by 4 bipartite graph with mask 4974 is represented on the one-a-side promise by an AND/OR/NOT circuit of fan-in two with at most 7 gates",
           "statement": "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4974 : ℕ).testBit (4 * u.val + v.val)) C"}]
    L.learn(ex)
    st, e = L.predict("L-meta-1", "The 4 by 4 bipartite graph with mask 13740 is represented on the one-a-side promise by an AND/OR/NOT circuit of fan-in two with at most 10 gates")
    assert st == ex[0]["statement"].replace("≤ 8", "≤ 10").replace("4683", "13740"), st
    ev = {"seat": "seat-clb-1", "lemma_id": "L-meta-5", "sentence": "seat-clb-1 proposed L-meta-5: The 4 by 4 x"}
    assert title_of(ev) == "The 4 by 4 x"
    print("feedpoll selftest ok")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "test":
        selftest(); sys.exit(0)
    os.makedirs(HOME, exist_ok=True)
    lk = open(os.path.join(HOME, "feedpoll.lock"), "w")
    try:
        fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        print("feedpoll: another copy runs on this box"); sys.exit(0)
    P = Poller()
    if a and a[0] == "once":
        o = P.step(); print(json.dumps({**o, "gaps": o["gaps"][:5]}, indent=1)[:3000]); print(len(o["gaps"]), "proposals"); sys.exit(0)
    while True:
        t = time.time()
        try:
            P.step()
        except Exception as e:
            print(time.strftime("%H:%M:%S"), "feedpoll error", repr(e)[:200], flush=True)
        time.sleep(max(1.0, POLL - (time.time() - t)))
