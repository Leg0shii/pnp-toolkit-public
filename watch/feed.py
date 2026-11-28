"""feed: EARLY START from the site feed. The feed (data.pequalnp.com head.json -> files.feed, pages linked by prev)
shows `lemma_proposed` for a step before the desk lists it in gaps.json (L-meta-14073: feed 17:42, not in gaps.json
at 17:48). The feed carries the ID and the TITLE only, so the statement is PREDICTED from the title: every posted
step teaches a title template -> statement template (numbers in the title mapped to numbers in the statement,
checked across all examples of the same title shape; persisted in $WATCH_HOME/feed_examples.json).

At feed time: predicted step -> the first family that matches (store hits inline, generators detached via
bggen.py with their own WATCH_HOME so a wrong guess never marks the real step as tried) -> the finished file is held.
At posting (this thread polls gaps.json every FEED_GAPS_POLL s while it holds work): posted statement and module equal
the prediction -> handle_file at once (format check, race check + lease, PR), the round loop never sees the step.
A wrong prediction or no file: the step is released and the round loop handles it as before.

Hooks in watch.py: FEED = feed.start(...) after start_services, FEED.sync(state, gaps) once per round,
`if FEED and FEED.owns(g): continue` in the round's family loop and in the fast lane. Kill switch WATCH_FEED=0.
Measured 2026-11-25 17:50-18:20 UTC: desk waves (606 of 607 new steps) appear in the feed and in gaps.json in the
same data refresh (lead 0-10 s); hand-proposed one-off steps (seat-clb-1: 14073, 15074-15076) lead by minutes but
have no title template yet (FEED-NOPRED lists them)."""
import json, os, re, subprocess, sys, threading, time, traceback

FEED_POLL = float(os.environ.get("FEED_POLL", "30"))   # Lead 16:31 data budget (was 4)              # head.json (small, changes with every event)
FEED_GAPS_POLL = float(os.environ.get("FEED_GAPS_POLL", "60"))   # Lead 16:31: <=12 data req/min on the PC (fast lane reads gaps every 10 s anyway)    # gaps.json conditional GET while we hold work
FEED_BG_MAX = int(os.environ.get("FEED_BG_MAX", "6"))            # early generator jobs at once (fresh steps win)
FEED_HOLD = float(os.environ.get("FEED_HOLD_S", str(6 * 3600)))  # forget an early file after this long
FEED_PAGES = int(os.environ.get("FEED_PAGES", "6"))              # pages read back on start / after a gap
DATA = "https://data.pequalnp.com/"
HEAD = DATA + "head.json"
_NUM = re.compile(r"\d+")


def norm(s):
    return " ".join((s or "").split())


# ------------------------------------------------------------------ title -> statement templates
NDER = 4


def feats(title):
    """The title's numbers, then derived ones that statements use (vertex count = largest number + 1, ...)."""
    t = [int(x) for x in _NUM.findall(norm(title))]
    if not t:
        return t
    return t + [max(t) + 1, max(t), len(t), len(t) // 2]

class Learner:
    """Examples per title shape (numbers masked). A prediction needs: one statement shape for that title shape, and
    every number of the statement explained by a title number position or a constant, the same in every example."""

    def __init__(self, path):
        self.path = path; self.ex = {}; self.lock = threading.Lock()
        try:
            self.ex = json.load(open(path))
        except Exception:
            self.ex = {}
        self.dirty = False

    @staticmethod
    def shape(title):
        return _NUM.sub("#", norm(title))

    def learn(self, gaps):
        with self.lock:
            for g in gaps:
                t, s = g.get("title"), g.get("statement")
                if not t or not s or g.get("kind") == "value" or not _NUM.search(t):
                    continue
                k = self.shape(t); L = self.ex.setdefault(k, [])
                if any(e["id"] == g["id"] for e in L):
                    continue
                L.append({"id": g["id"], "title": norm(t), "statement": s,
                          "imports": g.get("imports"), "weight": g.get("weight"), "lane": g.get("lane")})
                del L[:-40]                      # newest 40 per shape
                self.dirty = True

    def save(self):
        with self.lock:
            if not self.dirty:
                return
            try:
                with open(self.path + ".tmp", "w") as f:
                    json.dump(self.ex, f)
                os.replace(self.path + ".tmp", self.path); self.dirty = False
            except Exception:
                pass

    def predict(self, gid, title):
        """(statement, example) or (None, why)."""
        with self.lock:
            L = list(self.ex.get(self.shape(title), []))
        if not L:
            return None, "no example of this title shape"
        sk = {re.sub(r"\d+", "#", e["statement"]) for e in L}
        if len(sk) != 1:
            return None, f"{len(sk)} statement shapes for this title shape"
        tnew = feats(title)
        tn = [feats(e["title"]) for e in L]
        sn = [[int(x) for x in _NUM.findall(e["statement"])] for e in L]
        if any(len(t) != len(tnew) for t in tn) or any(len(x) != len(sn[0]) for x in sn):
            return None, "number counts differ between examples"
        parts = re.split(r"\d+", L[0]["statement"])
        # the title's own number list written out in the statement (an edge list, a row list): runs that equal the
        # whole list, in order, at the same places in every example
        nt = len(tnew) - NDER
        runs = None
        for t, x in zip(tn, sn):
            r = {a for a in range(len(x) - nt + 1) if nt >= 2 and x[a:a + nt] == t[:nt]}
            runs = r if runs is None else runs & r
        fixed = {}
        for a in sorted(runs or ()):
            if all(a + k not in fixed for k in range(nt)):
                fixed.update({a + k: k for k in range(nt)})
        out = [parts[0]]; last = -1
        for p in range(len(sn[0])):
            vals = [s[p] for s in sn]
            slots = [fixed[p]] if p in fixed else \
                [k for k in range(len(tnew)) if all(t[k] == s[p] for t, s in zip(tn, sn))]
            if slots:
                # several title positions explain it in every example: the one right after the last used (lists run
                # in title order), else the first (a list written again starts over)
                k = last + 1 if last + 1 in slots else slots[0]
                v = tnew[k]
                if k < len(tnew) - NDER:
                    last = k
            elif len(set(vals)) == 1:
                v = vals[0]                      # a constant of the shape
            else:
                return None, f"number {p} of the statement is not in the title"
            out.append(str(v)); out.append(parts[p + 1])
        return "".join(out), L[-1]


# ------------------------------------------------------------------ the early-start thread
class Feed:
    def __init__(self, w, args, fams):
        self.w, self.args, self.fams = w, args, fams
        self.home = os.path.join(w.HOME, "early"); os.makedirs(self.home, exist_ok=True)
        self.learner = Learner(os.path.join(w.HOME, "feed_examples.json"))
        self.lock = threading.Lock()
        self.jobs = {}          # gid -> {"g": predicted step, "fam": name, "t": feed time, "state": run|ready|nogen, ...}
        self.results = {}       # gid -> handle_file result (merged into state["done"] by sync)
        self.last_seq = None; self.last_page = None; self.etag = None
        self.posted = set()     # ids in the last gaps.json we saw
        self.t_gaps = 0.0

    # --- called by the round loop (main thread)
    def owns(self, g):
        with self.lock:
            j = self.jobs.get(g["id"])
            return bool(j) and j["state"] in ("queued", "run", "ready", "submitting", "early") and \
                norm(j["g"]["statement"]) == norm(g.get("statement")) and j["g"]["module"] == g.get("module")

    def sync(self, state, gaps):
        self.learner.learn(gaps)
        with self.lock:
            self.posted = {g["id"] for g in gaps}
            res = dict(self.results); self.results.clear()
            posted_t = {gid: self.jobs.get(gid, {}).get("posted", time.time()) for gid in res}
        lk = getattr(self.w, "_STATE_LOCK", None) or threading.Lock()
        with lk:                                  # the fast lane thread shares `state`
            for gid, r in res.items():
                state["done"][gid] = r
                state["seen"].setdefault(gid, posted_t[gid])

    # --- feed
    def _events(self):
        """New lemma_proposed events since the last call, oldest first."""
        h = self.w.curl_json(HEAD, 20)
        page = (h.get("files") or {}).get("feed")
        if not page or page == self.last_page:
            return []
        evs = []; url = page
        for _ in range(FEED_PAGES):
            d = self.w.curl_json(DATA + url, 30)
            es = d.get("events") or []
            evs += es
            if self.last_seq is None or not es or min(e.get("seq", 0) for e in es) <= self.last_seq or not d.get("prev"):
                break
            url = d["prev"]
        self.last_page = page
        new = [e for e in evs if self.last_seq is None or e.get("seq", 0) > self.last_seq]
        if evs:
            self.last_seq = max([self.last_seq or 0] + [e.get("seq", 0) for e in evs])
        return sorted((e for e in new if e.get("kind") == "lemma_proposed" and e.get("lemma_id")),
                      key=lambda e: e.get("seq", 0))

    def _on_proposed(self, e):
        gid = e["lemma_id"]
        title = e.get("sentence") or ""
        title = title.split(": ", 1)[1] if ": " in title and title.startswith(e.get("seat", "\0")) else title
        with self.lock:
            if gid in self.jobs or gid in self.posted:
                return
        st, ex = self.learner.predict(gid, title)
        mod = "PEqualNP.Outside." + gid.replace("-", "_")
        if st is None:
            self.w.log("FEED-NOPRED", gid, ex, title[:90])
            with self.lock:
                self.jobs[gid] = {"g": {"id": gid, "statement": "", "module": mod}, "state": "nopred", "t": time.time()}
            return
        g = {"id": gid, "title": title, "statement": st, "module": mod,
             "file": "lean/PEqualNP/Outside/" + gid.replace("-", "_") + ".lean",
             "imports": ex.get("imports") or ["PEqualNP.Defs"], "weight": ex.get("weight") or 2,
             "lane": ex.get("lane") or "main", "pr_open": False, "pr_numbers": [], "dead": [], "predicted": True}
        fam = None
        for m in self.fams:
            try:
                if m.match(g):
                    fam = m; break
            except Exception:
                continue
        job = {"g": g, "fam": fam.NAME if fam else None, "t": time.time(), "state": "nofam" if fam is None else "run",
               "out": os.path.join(self.home, "out", gid.replace("-", "_") + ".lean")}
        with self.lock:
            self.jobs[gid] = job
        self.w.log("FEED-PRED", gid, fam.NAME if fam else "no family", f"from {ex['id']}", st[:90].replace("\n", " "))
        if fam is None:
            return
        os.makedirs(os.path.dirname(job["out"]), exist_ok=True)
        if getattr(fam, "fast", None) and fam.fast(g) or not getattr(fam, "BACKGROUND", False):
            threading.Thread(target=self._gen_inline, args=(job, fam), daemon=True).start()
        else:
            job["state"] = "queued"; self._start_queued()

    def _gen_inline(self, job, fam):
        t0 = time.time()
        try:
            ok = fam.generate(job["g"], job["out"])
        except Exception:
            ok = False; self.w.log("FEED-GENFAIL", job["g"]["id"], fam.NAME, traceback.format_exc().splitlines()[-1][:160])
        self._done(job, ok if isinstance(ok, str) else (job["out"] if ok else None), time.time() - t0)

    def _start_queued(self):
        with self.lock:
            running = sum(1 for j in self.jobs.values() if j["state"] == "run" and j.get("pid"))
            todo = sorted((j for j in self.jobs.values() if j["state"] == "queued"), key=lambda j: -j["t"])
        for job in todo[:max(0, FEED_BG_MAX - running)]:
            gid = job["g"]["id"]; d = os.path.join(self.home, "bg"); os.makedirs(d, exist_ok=True)
            sp, rp = os.path.join(d, gid + ".step.json"), os.path.join(d, gid + ".result.json")
            for x in (rp, rp + ".tmp"):
                if os.path.exists(x):
                    os.remove(x)
            with open(sp, "w") as f:
                json.dump(job["g"], f)
            env = dict(os.environ, WATCH_HOME=self.home,
                       WATCH_STORE=os.environ.get("WATCH_STORE", os.path.join(self.w.HOME, "store")))
            p = subprocess.Popen([sys.executable, os.path.join(self.w.TK, "watch", "bggen.py"), job["fam"], sp, job["out"], rp],
                                 cwd=self.w.TK, stdout=subprocess.DEVNULL, env=env, start_new_session=True,
                                 stderr=open(os.path.join(self.home, "bggen.err"), "a"))
            job.update(state="run", pid=p.pid, proc=p, result=rp, t_start=time.time())
            self.w.log("FEED-BG-START", gid, job["fam"], "pid", p.pid)

    def _poll_bg(self):
        with self.lock:
            run = [j for j in self.jobs.values() if j["state"] == "run" and j.get("proc")]
        for job in run:
            p = job["proc"]
            tmo = int(getattr(next((m for m in self.fams if m.NAME == job["fam"]), None), "TIMEOUT", 0) or self.w.BG_TIMEOUT)
            if p.poll() is None:
                if time.time() - job["t_start"] > tmo:
                    p.kill(); self._done(job, None, time.time() - job["t_start"], "timeout")
                continue
            try:
                res = json.load(open(job["result"]))
            except Exception:
                res = {"ok": False, "err": "no result"}
            self._done(job, res.get("ok") if res.get("ok") and os.path.exists(res["ok"]) else None,
                       res.get("secs", 0), res.get("err"))
        self._start_queued()

    def _done(self, job, path, secs, err=None):
        gid = job["g"]["id"]
        with self.lock:
            job.update(state="ready" if path else "nogen", path=path, secs=round(secs, 1))
            job.pop("proc", None)
        self.w.log("FEED-READY" if path else "FEED-NOGEN", gid, job["fam"], f"{secs:.1f}s",
                   f"{time.time() - job['t']:.0f}s after feed", err or "")
        if path and not job.get("real") and hasattr(self.w, "early_stmt_ok") and \
                self.w.early_stmt_ok(gid, job["g"].get("statement")):
            # EARLY lane (Lead 12:11): a lookup-family file for a proposed step goes out now (no lease, no desk call)
            with self.lock:
                job["state"] = "early"
            threading.Thread(target=self._early, args=(job, path), daemon=True).start()
            return
        if path and getattr(self.w, "STAGE_READY", False) and not job.get("real"):
            # STAGED lane: push the commit to fork branch <gid> now; at listing only gh pr create is left
            g0 = job["g"]
            imps = g0.get("imports")
            if isinstance(imps, str):
                try:
                    imps = json.loads(imps.replace("'", '"'))
                except Exception:
                    imps = None
            threading.Thread(target=self.w.stage, args=(gid, path, imps, g0.get("statement")), daemon=True).start()

    def _early(self, job, path):
        gid = job["g"]["id"]; g0 = job["g"]
        imps = g0.get("imports")
        if isinstance(imps, str):
            try:
                imps = json.loads(imps.replace("'", '"'))
            except Exception:
                imps = None
        try:
            url, why = self.w.early_submit(gid, path, imps, g0.get("statement"))
        except Exception as e:
            url, why = None, repr(e)[:160]
        if url:
            self.w.log("EARLY-PR", gid, url, f"{time.time() - job['t']:.0f}s after feed, predicted statement, no lease")
            return            # state stays "early": the posting check leaves it alone
        self.w.log("EARLY-FAIL", gid, (why or "")[:160], "(staged: fires at listing)")
        with self.lock:
            job["state"] = "ready"

    # --- posting
    def _check_posted(self):
        with self.lock:
            want = [j for j in self.jobs.values() if j["state"] in ("run", "ready", "queued")]
        if not want:
            return
        fire = [j for j in want if j["state"] == "ready" and j.get("real")]     # posted while still generating
        if time.time() - self.t_gaps >= FEED_GAPS_POLL:
            self.t_gaps = time.time()
            try:
                et = self.w.gaps_etag()
            except Exception:
                et = None
            if not et or et != self.etag:
                gbi = {g["id"]: g for g in self.w.curl_json(self.w.GAPS, 60)["gaps"]}
                self.etag = et
                for job in want:
                    gid = job["g"]["id"]; g = gbi.get(gid)
                    if g is None or job.get("real"):
                        continue
                    if norm(g.get("statement")) != norm(job["g"]["statement"]) or g.get("module") != job["g"]["module"]:
                        self.w.log("FEED-MISPRED", gid, "posted statement differs from the prediction: round loop takes it")
                        self._drop(job, "mispred"); continue
                    with self.lock:
                        job["posted"] = time.time(); job["real"] = g
                    self.w.log("FEED-POSTED", gid, job["state"], f"{job['posted'] - job['t']:.0f}s after feed")
                    if job["state"] == "ready":
                        fire.append(job)
        if not fire:
            return
        try:
            held = {x["id"]: x.get("held", 0) for x in self.w.curl_json(self.w.STATUS, 60)["gaps"]}
        except Exception:
            held = {}
        for job in fire:
            g = job["real"]
            if not self.w.candidate(g, held, have=True):
                self.w.log("FEED-SKIP", g["id"], "posted but not a candidate (PR open / weight)"); self._drop(job, "skip")
                continue
            with self.lock:
                job["state"] = "submitting"
            threading.Thread(target=self._submit, args=(job, g), daemon=True).start()

    def _submit(self, job, g):
        gid = g["id"]
        fam = next((m for m in self.fams if m.NAME == job["fam"]), None) or self.w.Ready
        pstate = {"seen": {gid: job["posted"]}, "done": {}}
        self.w.log("FEED-FIRE", gid, job["fam"], f"{time.time() - job['posted']:.1f}s after posting seen,",
                   f"{time.time() - job['t']:.0f}s after feed")
        try:
            r = self.w.handle_file(g, fam, self.args, pstate, job["path"], job["posted"])
        except Exception as e:
            self.w.log("FEED-SUBMIT-ERROR", gid, repr(e)[:200]); r = "submitfail"
        with self.lock:
            job["state"] = "done:" + str(r)
            if r != "submitfail":
                self.results[gid] = r       # submitfail: released, the round loop retries as before

    def _drop(self, job, why):
        with self.lock:
            job["state"] = why
            p = job.pop("proc", None)
        if p is not None and p.poll() is None:
            p.kill()

    def _expire(self):
        now = time.time()
        with self.lock:
            for gid, j in list(self.jobs.items()):
                if now - j["t"] > FEED_HOLD:
                    p = j.pop("proc", None)
                    if p is not None and p.poll() is None:
                        p.kill()
                    del self.jobs[gid]

    def loop(self):
        first = True; t_learn = 0.0
        while True:
            t = time.time()
            try:
                if time.time() - t_learn > 300 or not self.posted:   # learn even when the round loop is busy
                    gaps = self.w.curl_json(self.w.GAPS, 60)["gaps"]
                    self.learner.learn(gaps); self.learner.save(); t_learn = time.time()
                    with self.lock:
                        self.posted |= {g["id"] for g in gaps}
                evs = self._events()
                if first:
                    first = False
                    evs = [e for e in evs if time.time() - _ts(e.get("at")) < 1800]   # recent ones only on start
                for e in evs:
                    self._on_proposed(e)
                self._poll_bg()
                self._check_posted()
                self._expire()
                self.learner.save()
            except Exception as ex:
                self.w.log("FEED-ERROR", repr(ex)[:200])
            dt = FEED_GAPS_POLL if any(j["state"] in ("run", "ready", "queued") for j in list(self.jobs.values())) else FEED_POLL
            time.sleep(max(0.2, dt - (time.time() - t)))


def _ts(at):
    try:
        import calendar
        return calendar.timegm(time.strptime((at or "")[:19], "%Y-%m-%dT%H:%M:%S"))
    except Exception:
        return 0


def start(w, args, fams):
    if os.environ.get("WATCH_FEED", "1") == "0":
        return None
    f = Feed(w, args, fams)
    threading.Thread(target=f.loop, daemon=True, name="feed").start()
    w.log("FEED-START", "early start from the site feed", f"{len(f.learner.ex)} title shapes known")
    return f
