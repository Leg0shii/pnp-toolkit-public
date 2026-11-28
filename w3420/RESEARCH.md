# Kernel-certified large searches: what works in pequalnp-proofs (research, 2026-11-24, upstream/main 0e8a521)

Read-only research. "Verified" = read in source / CI logs today; "estimate" = my arithmetic, not run.

## 1. Verdict on the kernel-LRAT route: NO
- A kernel LRAT checker already exists upstream: `lean/PEqualNP/Library/LRAT/Checker.lean` (578 lines, PR #4519, LiorDagan, merged)
  + `Library/LRAT/Link.lean` (circuit => `FormulaSat (enc n s g rows)`), encoding in `Defs/LratEncoding.lean` (PR #4787, so it is
  inside `PEqualNP.Defs`). Design: raw recursors only, clause = ONE Nat bitmask, RUP state = one bitset, hints carry the unit
  literal (no `Nat.log2` in the kernel), store = binary trie, certificate = packed W-bit fields in Nat words, cut into segments
  `checkFirst/checkSeg/checkLast`, one `decide +kernel` theorem each (Checker.lean:1-33, 296-315).
- Nobody has merged a row that uses it: no file under `Outside/` calls `checkW/checkSeg` (grep). The two merged users of
  `FormulaSat` (`R_meta_2551_24`, `R_meta_2830_271`) only ASSUME `¬ FormulaSat (enc 10 14 ..)` as a child hypothesis.
- Why it cannot work for us (estimate): (a) we may import only Mathlib + Defs, so the checker AND its soundness proof must be
  copied into the file (~30 KB) and it declares its own `Trie` type; (b) our CNF `sat/s14.cnf` has 11,831 vars / 392,746 clauses:
  it cannot be listed (6.5 MB), so it must be generated in-kernel and loaded as 392k bitmasks of ~3 kB each (>1 GB, tens of s);
  (c) the certificate must fit 512 KiB: at 4 bits per hex char and >= 2 fields of ~15 bits per hint that is <= ~60-70k hints in
  total, while CDCL did not even finish on s14 and the plain search space is 6.4e8 nodes; (d) the class rule is a counting /
  colouring argument that resolution has no short proof of, so per-cube LRAT would re-derive it clause by clause.
- Other LRAT machinery is unusable here: `bv_decide` ends in `Lean.ofReduceBool`; `Std.Tactic.BVDecide.LRAT` uses `Array` updates
  (O(n) per write in the kernel); Mathlib `Mathlib/Tactic/Sat/FromLRAT.lean` (`lrat_proof`, `from_lrat`) needs string literals
  (banned by CONTRIBUTING plain-file rule 3) and emits one proof term per step, not reflection.
- Keep the direct route (own search + class rule, kernel runs it). LRAT gives nothing a 1,322-state table does not give cheaper.

## 2. How accepted files make the kernel do big searches (verified by reading the files)
| file (PR, author) | size | scheme | kernel theorems | checker step wall |
|---|---|---|---|---|
| `L_meta_1007` (#2299) | 500 KB | layered state table, 570 states of 464-bit words, 4 symmetries | 90 chunks `span (Z s) n off` | 618 s |
| `L_meta_1672` (#4290, jmwalsh96); 1912/1914/1916/2044 copy it | 515-523 KB | same engine, renamed | ~106 | 659 s |
| `L_meta_1423` (#3033) | 327 KB | per-layer sorted `BinaryTree (List (BitVec 60))`, 3,087 states | 311 | 502 s |
(The step wall includes both Mathlib loads and the replay, so these files run close to the limit and still pass.)
Techniques, in the order I would copy them:
1. TABLE, not DFS: layer s lists its states; one Bool per state says "every child fails a cheap test, or is in layer s-1";
   induction on s gives the theorem (`barrier`, `barrier_all`, L_meta_1007:958-1006). For us: 1,322 states (433 with the
   4 symmetries) and 73,134 (23,416) rule calls instead of 234,485 (NOTES-search.md section 0).
2. Child lookup without search: 1007 stores per state a perfect-hash word `actionE s i tag` that yields the child's index in the
   next layer plus a rotation id, so membership is ONE `isPerm` compare (L_meta_1007:1690-1695, 963-969). 1423 instead uses a
   sorted Mathlib `BinaryTree` and `containsKey` (O(log n), L_meta_1423:266-272), no own data type needed.
3. Cheap per-child death CERTIFICATES instead of running a rule: 1007 kills a child with a 6-row witness code
   (`scoreCheck`, :898-906): a potential `value6` that is subadditive under AND/OR (proved once by `decide +kernel` over 2^12
   Booleans, :859-863) and a full-length list whose sum is below the goal's value. The kernel only evaluates the witness.
4. Chunking: 10-100 states per theorem (`span f n off`, `span_join`, :924-946); 1423 splits a tree into subtrees and glues them
   with `change (_ && everyKey _ l && everyKey _ r) = true` (:2163-2166). Every chunk is `by decide +kernel` under
   `set_option maxRecDepth 16000/20000 in` and `maxHeartbeats 0 in`.
5. Compact data: states packed as fixed-width fields of big Nat literals, tables as balanced `if i < k` trees
   (`rowsE`, `segE`, `sixE`, :1650-1658); 1423 names each word once (`v0..`) and writes states as lists of names.
All three use Mathlib-style code (`List.any`, `erase`, `BitVec`), i.e. 5-20x slower per operation than our raw template, and pass.

## 3. Kernel facts for v4.36.0 (verified in `src/kernel/type_checker.cpp` at tag v4.36.0)
- GMP-accelerated, exactly: `Nat.succ, add, sub, mul, pow, gcd, mod, div, beq, ble, land, lor, xor, shiftLeft, shiftRight`
  (lines 668-696). NOT `Nat.log2`, `testBit`, `decEq`, `blt`, any `BitVec`/`UInt`/`Array` op. Literals > 128 MB are refused (:36).
- `t =?= Bool.true` with closed `t` goes straight to `whnf t` (:1134-1140): state every chunk as `f data = true`.
- `whnf` results are cached per declaration (`m_whnf`, `m_whnf_core`, :487, :720): source of the memory growth and of free
  sharing of identical closed subterms; a new theorem resets it.
- Literature agrees: structural recursion compiles to `brecOn` and is slower than raw recursors (J. Breitner, Zulip "Faster
  Nat-indexed data structure for kernel reduction": list 1.83 s, tree 0.33 s, tree via `.rec` 0.26 s for 2^8 entries);
  well-founded recursion does not reduce usefully; the Erdos-Mollin-Walsh kernel certificate (arXiv 2609.25011) uses fuel
  recursion, 3,524 `decide +kernel` chunks, table-driven chunks 23.8x cheaper than recomputing, ~7 GB per chunk process.

## 4. Recommendations for our file, ranked by expected gain
1. Switch from fuel DFS to a layered table with symmetry (technique 1): rule calls 234k -> 73k (no symmetry) or 23k (4
   symmetries); table text 1,322 x ~85 B = 112 KB, or 433 states = 37 KB. Needs the symmetry-invariance lemma once.
2. Never evaluate the class rule on states that are in the table: soundness only needs "rule fails => dead". Evaluate it only on
   children that are NOT found in the next layer (look up first, rule second).
3. Replace the exhaustive colouring search by a witness wherever one exists (technique 3): K = 0 needs one pair with meeting
   private hulls; K >= 1 is refuted by a (K+2)-clique of the conflict graph (condition (1) alone needs K+1 labels). Let the
   kernel look for the clique greedily and fall back to full branching. UNTESTED: measure in `cert/cnt.cpp` what share of the
   ~1M branch nodes this removes before building it.
4. Trade rule strength for table size if the K >= 3 branching dominates: K <= 2 only gives 3,166 states (967 with symmetry),
   still under 512 KiB, and removes the deepest branching (NOTES-search.md section 0).
5. Keep the raw-recursor template of kbench/REPORT.md; add per-state perfect-hash or a sorted `BinaryTree`/if-tree for the
   lookup (technique 2) rather than a linear scan; keep chunks at <= ~2-5k expansions per theorem for memory.
6. `checker/Core.lean:317` declares `inductive Tree`; CONTRIBUTING plain-file rule 5 says a file with its own data type "waits
   for a person". Merged files do declare Prop-valued inductives (1007 `Live`, `Run`), but for data prefer Mathlib `BinaryTree`.

## 5. What others are doing on L-meta-3420 (all OPEN, created today, no checks or comments yet)
- No PR adds `L_meta_3420.lean`: nobody has submitted a direct proof.
- #6816 Julleht `R_meta_3420_1` (23 lines): the reduction whose `search` hypothesis we target.
- #6941 KeishinTodate0712 `R_meta_3420_1` (175 lines, same file name, competes with #6816): reduces to L-meta-3208
  (completeness of `LratEncoding.enc`; ten open PRs, his is #6597) plus `hUnsat : ¬ FormulaSat (enc 10 14 ..)` on our 24 rows.
  That child is exactly the SAT instance of section 1, so it is very unlikely to be closed by a kernel LRAT proof.
- #6521 NathanNT `R_meta_3420_549`: normalise (Nodup, no all-ones word, last gate reads two new words) + a padding child.
- #6862 danyalutsevich `R_meta_3420_691`: remove all-ones gates, split on last gate AND / OR.
- #7094 localizerx `R_meta_3420_319`: split on the first new gate (constant / AND / OR), three children of the same size.
- Sibling L-meta-3418: #6726 wlo2 (direct proof, 432 lines). Parent L-meta-2766: #5300, #5509 merged; #6964, #6985, #7240 open.
None of the open reductions shrinks the search itself; ours is the only line with a pruning rule strong enough for the kernel.

Sources: upstream files and PRs cited above; https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp ;
https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Faster.20Nat-indexed.20data.20structure.20for.20kernel.20reduction.html ;
https://arxiv.org/abs/2609.25011 ; CI runs 45259898288, 45348787165, 45299682289 (brilliant-hq/open-goat pequalnp-proofs).
