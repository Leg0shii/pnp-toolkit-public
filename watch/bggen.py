"""bggen.py <family> <step.json> <out.lean> <result.json>: run one slow generator (BACKGROUND families such as
value and circtable) detached from the watcher round. Writes result.json {"ok": path or false, "secs", "err"}
atomically; the round picks it up and only formats, race-checks and submits."""
import importlib.util, json, os, sys, time, traceback

def main():
    fam, sp, out, rp = sys.argv[1:5]
    TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    t0 = time.time(); res = {"ok": False, "err": None}
    try:
        spec = importlib.util.spec_from_file_location("fam_" + fam, os.path.join(TK, "watch", "families", fam + ".py"))
        m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
        ok = m.generate(json.load(open(sp)), out)
        res["ok"] = (ok if isinstance(ok, str) else out) if ok else False
    except Exception:
        res["err"] = traceback.format_exc().splitlines()[-1][:200]
    res["secs"] = round(time.time() - t0, 1)
    with open(rp + ".tmp", "w") as f:
        json.dump(res, f)
    os.replace(rp + ".tmp", rp)

if __name__ == "__main__":
    main()
