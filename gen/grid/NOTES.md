# gen/grid -- grid-parametrised Lean templates (A one-rows x B zero-rows of the target)

Work dir: ~/pnp-toolkit/gen/grid.  Nothing outside this directory is modified.  Log, newest at the bottom.

## Files
- `mk_ab.py`       derives `pre_ab.lean`, `rpart_ab.lean`, `bridge_ab.lean` from `../lean/{pre,rpart,bridge}.lean`
                   (role of every constant decided from its local context; review listing in `review.txt`)
- `inst_ab.py`     instantiates the three templates for (A, B); `--check` = 12 x 12 regression against `../lean/`
- `pnpgen/`        copy of `../pnpgen` (inst.py: grid from the target, emit.py: reads the grid templates)
- `gen4819.py`     test files for L-meta-4819 (16 x 13), instance built by hand as in `../dev/t_grid.py`
- `build/`         generated test files + logs

## Placeholders (grid)
    @@A@@ one-rows   @@B@@ zero-rows   @@AB@@ A*B   @@R@@ A+B   @@TG@@ 2^A-1 (target, one-row mask)
    @@BM@@ 2^B-1 (column mask)   @@NM@@ (2^B-1)*2^A (zero-row mask)   @@ONES@@ 2^R-1   @@POW@@ 2^R
    @@B2@@ @@B4@@ @@B8@@ = 2B, 4B, 8B (hull shifts over the fields; the last shift is @@B@@)
    @@F1@@..@@F4@@   shifts of rowsOf / hullC inside one field (12: 6,3,1,1; 13: 6,3,2,1; subset sums = 0..B-1)
    @@FULL@@ 2^(A*B)-1   @@ROWM@@ sum of 2^(B*e), e < A
    @@TBCOL@@ / @@TBCOLDEF@@  testBit lemma of the column mask 2^B-1: `tb4095` and no extra text when A = B
                   (the two masks coincide), else `tbcol` + its 3-line definition (placed before Reach.sep)
  Name clash: in bridge.lean `@@ONES@@` is the GENERATOR's placeholder (all-ones word with its BitVec type); it is
  left alone there (inst_ab.KEEP).  pre.lean has no generator placeholder of that name.

## Log
- 2026-11-25 mk_ab.py written; roles as in the role map of ../NOTES.md, checked line by line in review.txt
  (203 constant lines + rowsOf shifts + full / rowM literals + 2 uses of tb4095 in the column role:
  rectW_tb `((x >>> A) ^^^ BM).testBit i` and colsOf_tb).
- REGRESSION 12 x 12: `python3 grid/inst_ab.py --check` -> pre / rpart / bridge IDENTICAL to ../lean/ (byte for byte).
  rpart.lean has no grid constant at all (rpart_ab.lean == rpart.lean).
- 16 x 13 soundness part + bridge: `python3 grid/gen4819.py nocert grid/build/sound_4819.lean`, build with
  `NOLOCK=1 CAP=3 ../lrun.sh 300` -> exit 0, 7 s, warnings only (the same 5 linter warnings as 12 x 12 + sorry stub).
  NO proof line had to be changed: all omega / norm_num / decide goals adapt to the numbers.
