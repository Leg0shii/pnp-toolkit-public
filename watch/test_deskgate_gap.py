"""Lead 07:09 UTC 28 Nov: deskgate GAP_S default 10 s, env may only slow it (floor 10). Run: python3 watch/test_deskgate_gap.py watch/deskgate.py"""
import importlib.util, os, sys
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "deskgate.py")
def load(env):
    old = os.environ.get("DESKGATE_GAP_S")
    if env is None: os.environ.pop("DESKGATE_GAP_S", None)
    else: os.environ["DESKGATE_GAP_S"] = env
    spec = importlib.util.spec_from_file_location("dg_gap_%s" % (env or "none").replace(".", "_"), path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    if old is None: os.environ.pop("DESKGATE_GAP_S", None)
    else: os.environ["DESKGATE_GAP_S"] = old
    return m.GAP_S
cases = [(None, 10.0), ("10", 10.0), ("15", 15.0), ("6.5", 10.0), ("0", 10.0), ("x", 10.0)]
fails = [(e, want, got) for e, want in cases for got in [load(e)] if got != want]
print("GAP FAIL", fails) if fails else print(f"GAP OK {len(cases)} cases: default 10, floor 10, slower allowed")
sys.exit(1 if fails else 0)
