# Kernel throughput for the L-meta-3420 search certificate (Lean v4.36.0, no native_decide)
Timings = kernel time of `c = true := Eq.refl true` through `Kernel.Environment.addDeclCore 0 0` (exactly what `Environment.replay`
calls per constant), cross-checked by wall clock against an identical file with a trivial theorem. Inputs: real states from
`search/dump10.txt` (n = 8..11 live words, avg 83 candidates, 12+n dominators); every count equals a Python reference.

| what | time | retained memory |
|---|---|---|
| recursor step: `Nat.rec` on a literal counter + `Bool.rec` / `List.rec` step | 4 us / ~1.5 us | 2.6 kB per step |
| raw `Nat.land/lor/xor/add/sub/beq/ble` on 24-bit literals | 0.6 us each | |
| the same via `&&&`, `^^^`, `≤` notation / `Nat.testBit` / `Nat.log2` | ~5 us / ~45 us / NOT accelerated (26 s on 196k bits) | |
| 24 kB operands: lor, xor, add, sub, shift / mul by 675-bit / mod / land | ~5 us / 23 us / 35 us / 5-25 us | 24 kB per result |
| dominance, all candidates of a state: Mathlib style (notation, `&&`, `List.any`, `match`) | 41 ms/state | |
| dominance: raw recursors, one test per (candidate, word) | 11.5 ms/state | 2.6 MB/state |
| dominance: one packed test per candidate against all dominators (`domP`) | 1.4 ms/state (17 us/cand.) | 0.08 MB/state |
| cover of one word list: loop over m / product form (`rpat`, `orPat`) | 0.78 ms / 0.07 ms | |
| FULL expansion, template below (dominance of all cands + cover of every surviving no-keep child) | 2.1 ms/state | 0.35 MB/state |
| FULL expansion, flat 15x15x27 grid in one ~196k-bit Nat (`swar.txt`), no-keep / + 3 keep variants | 0.75 / 1.5 ms/state | 0.9 / 1.8 MB/state |

Per 5 min single-pass kernel time on one core: template ~140k state expansions (n ~ 10; cost grows ~n^2, so ~60k at n = 15);
flat grid ~400k (200k with all keep variants), independent of n. Not included: building child states, table look-ups, canonicalisation.
Peak memory of the template: 0.89 GB anon RSS for 1000 expansions in one theorem (0.5 GB of it is the Lean process itself).

Proof modes (3.4 s kernel workload, wall minus baseline): `by decide +kernel` +3.3 s (1x, no options needed); `by decide` +6.7 s and
`:= rfl` +6.8 s (2x, both need `maxRecDepth` and `maxHeartbeats 0`). Six such theorems in one file: +22 s, i.e. sequential, no parallel gain.
Second pass: `CheckLemma` runs `libEnv.replay consts` = `addDeclCore 0 0` on every constant, sequentially, so every `decide` proof is
evaluated again in full: checker cost = 2x the kernel time measured here (I did not run the checker itself).
Well-founded recursion did reduce in the kernel on a 12-element list (1 ms); not tested at scale, so not confirmed as a problem.

## Template (verified: 1000 states, 663 children, 2.1 s; file `tmpl.lean`, final-file form `final1.lean`)
```lean
def base : List Nat := [0,16777215,5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
def app (l m : List Nat) : List Nat := List.rec m (fun a _ ih => List.cons a ih) l
def len (l : List Nat) : Nat := List.rec 0 (fun _ _ ih => Nat.succ ih) l
def rep (c : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 25 c)) 1) 33554431   -- c fields of 25 bits, each 1
def packC (l : List Nat) : Nat := List.rec 0 (fun d _ ih => Nat.add (Nat.xor d 4095) (Nat.mul 33554432 ih)) l
def domP (t QC R : Nat) : Bool :=   -- some field of ((t xor 16773120) * R) &&& QC is zero  <->  t dominated
  Bool.rec true false (Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.xor t 16773120) R) QC)
    (Nat.mul 16777215 R)) (Nat.mul 16777216 R)) (Nat.mul 16777216 R))
def rpat (w : Nat) : Nat :=   -- bit 13*e+m set iff w has edge bit e and lacks independent bit m
  Nat.mul (Nat.land (Nat.mul (Nat.land w 4095) 5445847423328601499764522166702896582657)
    11151733894906779683522195341810241573494785) (Nat.sub 4095 (Nat.shiftRight w 12))
def orPat (l : List Nat) : Nat := List.rec 0 (fun w _ acc => Nat.lor acc (rpat w)) l
def FULL : Nat := Nat.mul 4095 11151733894906779683522195341810241573494785
def child (t QC R o : Nat) : Nat := Bool.rec (Bool.rec 0 1 (Nat.beq (Nat.lor o (rpat t)) FULL)) 0 (domP t QC R)
def expand (L : List Nat) : Nat :=   -- number of non-dominated, covering children L - u - v + (u op v)
  (fun QC R => List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun u tl ihU pre => Nat.add
      (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
        (fun v tl2 ihV acc => (fun o => Nat.add (Nat.add (child (Nat.land u v) QC R o) (child (Nat.lor u v) QC R o))
          (ihV (Nat.lor acc (rpat v)))) (Nat.lor acc (orPat tl2))) tl pre)
      (ihU (Nat.lor pre (rpat u)))) L 0)
  (packC (app base L)) (rep (Nat.add 12 (len L)))
def sumL (f : List Nat → Nat) (l : List (List Nat)) : Nat := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
theorem chunk7 : Nat.beq (sumL expand states7) 0 = true := by decide +kernel   -- one theorem per chunk
```
## Pitfalls
- Memory: the kernel caches every intermediate term until the end of the declaration (freed afterwards: 3 theorems peak like 1).
  Keep each theorem under ~5000 expansions (~1.8 GB with the template); the flat grid needs chunks of ~2000.
- Identical closed subterms are evaluated once per theorem (cache), so benchmarks that repeat one input measure nothing.
- Arguments are substituted unevaluated; sharing works only through that cache. Closed constant `def`s are computed once per theorem.
- File size binds before time for a listed-state table: ~85 bytes per state, so ~6000 states per 512 KiB (~13 s of kernel). Using the
  5 minutes requires the kernel to run the search itself (fuel recursion). A 1000-state literal costs ~2.5 s to elaborate and needs
  `set_option maxRecDepth 100000 in`.
- The packed tests need soundness lemmas (zero-field detection by carry, repunit products); the per-pair versions do not, at 5-8x the cost.
- `/home/pnp/pnp-desk/w3420/lean/runlean.sh` counts file-backed Mathlib pages: it saw 4.5-7 GB at import and killed harmless runs.
  `kbench/run.sh <timeout> <file>` watches anonymous RSS of its own lean process instead.
- Untested idea: merge dominance and cover into one carry chain per (i,j) group, roughly halving the flat grid's operation count.
