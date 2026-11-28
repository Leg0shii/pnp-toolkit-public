# L-meta-3420 search side -- notes (agent session 2026-11-24)

Scope: the exhaustive SEARCH behind L-meta-3420, i.e. the `search` hypothesis of PR #6816
(no dominance-free AND/OR trace of <= 14 steps over B = 0 :: ones :: 10 base words contains 4095),
and equally the original statement (Nodup instead of dominance).  Everything below is about
shrinking the search so that the kernel can run it.

## 0. Headline numbers (both roots, 14 steps, target 4095)

DFS = depth first search WITHOUT memo and WITHOUT symmetry, counted in state expansions.

| rule set (section 3)                                   | DFS nodes | DFS + canonical step order | memo table, no symmetry | memo table, 4 symmetries |
|--------------------------------------------------------|-----------|----------------------------|-------------------------|--------------------------|
| cover + size + side condition only                     | > 60M (64M even with canonical order and whole-history dominance) | | ~7.1M | 1.78M |
| + class rule for K = 0 only ("rectangle rule")         | 11,069,241 | 2,372,371 | 494,838 | 126,693 |
| + class rule for K <= 1                                | 218,866    | 86,920    | 34,850  | 9,302   |
| + class rule for K <= 2                                | 12,880     | 4,648     | 3,166   | 967     |
| + class rule for K <= 3                                | 8,842      | 2,008     | 1,427   | 464     |
| + class rule for every K  (= K <= 4 in practice)       | **8,729**  | **1,895** | **1,322** | **433** |
| class rule for every K, UNORDERED variant (section 3.5)| 21,982     | 8,430     | 5,850   | 1,678   |

Per root (class rule for every K, side condition 'dom'): root "9 inputs" 1,087 nodes, root "9 inputs + w9" 7,642 nodes.
Side condition variants (section 3.3), class rule for every K, plain DFS:
'dom' 8,729 nodes / 'neq' 8,729 nodes / 'none' (no side condition at all) 9,861 nodes.
No circuit is found with 14 steps in any variant; with 15 steps from the 10 base words every variant
still finds the known 16-gate circuits (15 final states) -- the rules do not kill real solutions.

Work inside the plain DFS (variant 'dom', every K): 1,138,514 children built (pair x op x keep flags, after
the size rule), 242,072 rule calls = conflict graphs (K=0: 177,602, K=1: 51,866, K=2: 11,377, K=3: 1,069,
K=4: 157, K=5: 1), 1,036,472 branch nodes and 3,239,301 sub-rectangle cover tests inside the class rule.
73% of the rule calls are K = 0 calls, which need no branching at all ("do two private hulls meet?").
With the canonical step order: 49,063 rule calls, 493,783 branch nodes.  Memo table without symmetry:
73,134 rule calls.  Memo with symmetry: 23,416 rule calls.


## 0b. Counts in the convention of checker/gen_dfs.py (no memo, no symmetry, NO order rule)

Convention: a node is a state the DFS visits; a child is tested for the side condition of `Reach true`
(step word not dominated by any word of base12 or of the live list), size and cover before the descent;
the extra rule P (class rule with K = k + 1 - |l|, applied when K <= maxK) is evaluated AT the visited
node, which is closed without expansion when P fails.  "visited" = nodes = P evaluations,
"expanded" = nodes where P holds (the ones that generate children).  Tool: cert/cnt.cpp.
Cross-check with checker/gen_dfs.py (no P): n = 10 / 11 / 12 gives 210 / 4,195 / 196,630 in both programs.

| rule set                              | n = 12 visited / expanded | n = 13 visited / expanded | n = 14 visited / expanded |
|---------------------------------------|---------------------------|---------------------------|---------------------------|
| size + cover + dominance (base12+live) | 196,630 / 196,630        | 9,983,256 / 9,983,256     | 644,925,049 / 644,925,049 |
| + class rule K = 0 (rectangle rule)   | 44,149 / 4,195            | 1,938,572 / 196,652       | 100,899,058 / 9,987,994   |
| + class rule K <= 1                   | 11,785 / 210              | 244,959 / 4,223           | 11,569,103 / 203,470      |
| + class rule K <= 2                   | 179 / 3                   | 13,499 / 252              | 459,663 / 12,565          |
| + class rule K <= 3                   | 49 / 1                    | 2,345 / 51                | 240,679 / 8,754           |
| + class rule, every K                 | 2 / 0                     | 2,345 / 51                | **234,485 / 8,641**       |

The same with history dominance added (step word not dominated by ANY earlier word of the DFS path,
consumed ones included; really run, not memo-counted):

| rule set                              | n = 12 visited / expanded | n = 13 visited / expanded | n = 14 visited / expanded |
|---------------------------------------|---------------------------|---------------------------|---------------------------|
| size + cover + dominance + history    | 191,652 / 191,652         | 9,601,460 / 9,601,460     | not run (about 6e8)       |
| + class rule K = 0                    | 43,041 / 4,123            | 1,864,771 / 191,674       | 95,309,610 / 9,606,198    |
| + class rule K <= 1                   | 11,461 / 210              | 232,726 / 4,151           | 10,743,400 / 198,492      |
| + class rule K <= 2                   | 179 / 3                   | 13,173 / 252              | 444,762 / 12,493          |
| + class rule K <= 3                   |                           |                           | 237,493 / 8,754           |
| + class rule, every K                 | 2 / 0                     | 2,343 / 51                | 231,493 / 8,641           |

History dominance saves 1-7% only: not worth carrying the history.
At n = 14, every K: 8,641 expansions and 234,485 rule evaluations (about 3/4 of them with K = 0, which is a
plain "do two private hulls meet" test without labels).  n = 12: both roots are closed by the rule at once.

### Status of the ORDER rule (canonical step order) and of the early counts
The early counts of this session (38.2M / 1.11M / 232k DFS nodes; search/dfs*.cpp) used ORDER together with
history dominance.  That combination is sound, but only by the following argument, and it is NOT part of
the recommended rule set any more (none of the tables above uses it):
take the needed steps of the trace and all orderings of them that respect (i) operand before reader and
(ii) u before v whenever u is dominated by v, u != v.  The trace order is one of them.  In any such ordering
every step word is still not dominated by an earlier one (an earlier dominator would violate (ii)), and
every ordering is a run.  key(w) = w xor 0xFFF000 satisfies: u dominated by v, u != v implies key(u) < key(v).
In the ordering with the lexicographically smallest key sequence two consecutive steps g, g' where g' does not
read g satisfy key(g) < key(g'): either g is dominated by g', or the two can be exchanged inside the family
(g' dominated by g is impossible, g being earlier).  So ORDER holds for that ordering.
Without (ii) (i.e. swapping independent steps of a run with history dominance) the rule is indeed unsound,
as the checker agent observed.  With the class rule neither ORDER nor history dominance is needed.

## 1. Objects

* Word: 24 bits.  Bits 0..11 = edge rows, bits 12..23 = independent-set rows.
  E(w) = set of edge rows where w is 1.  N(w) = set of independent rows where w is 0.
* Cell: a pair (e, m), e an edge row, m an independent row.  Grid = all 144 cells.
  P(w) = E(w) x N(w) = the cells that w "separates" (w(e) = 1, w(m) = 0).  P(w) is a rectangle.
  P(4095) = grid.  A rectangle is a set of the form A x B; the hull of a set of cells is the smallest
  rectangle containing it (rows used x columns used).
* P(a ||| b) = (E(a) u E(b)) x (N(a) n N(b)),   P(a &&& b) = (E(a) n E(b)) x (N(a) u N(b)).
  Split of P(w) for w = a op b into two disjoint rectangles S_a inside P(a) and S_b inside P(b):
    OR :  S_a = E(a) x (N(a) n N(b)),            S_b = (E(b) \ E(a)) x (N(a) n N(b));
    AND:  S_a = (E(a) n E(b)) x N(a),            S_b = (E(a) n E(b)) x (N(b) \ N(a)).
  In both cases S_a u S_b = P(w), S_a n S_b = empty.
* State (L, s): L = list of live words, s = number of steps still allowed.  K = s + 1 - |L|.
* Run from L: `done` if L = [4095]; `step`: pick two entries a, b of L (different positions), an operation,
  and two keep flags; the new list is  w :: (a if kept) :: (b if kept) :: rest  with w = a op b; continue.
  A run with r steps and kappa keeps satisfies |L| - r + kappa = 1, so kappa = r + 1 - |L| <= K.

## 2. From the statement to runs (liveness), for reference

Let t be a trace as in the search hypothesis (or the list of the original statement), q the position of 4095.
All words of B ++ t are pairwise distinct.  Choose operands for every step; operands are never 0 or ones and
are two different words (otherwise the step word is dominated by / equal to an earlier word).  Take the steps
needed for position q (backward closure) in trace order.  Before the needed step j the live list D_j consists
of the base words and earlier needed steps that are read by a needed step >= j.  The needed step j is a `step`
of a run: it removes its operands unless they are read again later (keep flag) and adds its own word (which is
read later, or is 4095 at the end).  So D_0 (a set of base words) has a run with at most 14 steps.
The DP/DFS explores exactly the runs; it starts from every sub-list of the 10 base words that passes `cover`
(only two do: the 9 inputs, and the 9 inputs + w9).

## 3. The pruning rules

A state (L, s) is "live" if it has a run with at most s steps.  All rules are necessary conditions for "live".

### 3.1 size:  |L| <= s + 1   (kappa >= 0).
### 3.2 cover: the rectangles P(x), x in L, cover the grid.
### 3.3 side condition on a step word w = a op b (any one of the three, all sound; 'dom' is the cheapest search)
* 'dom': w is not dominated by 0, by ones, by a or by b  (dominated(w,d): E(w) <= E(d) and I(d) <= I(w)).
  Given directly by the search hypothesis of PR #6816 (0, ones, a, b are earlier words of B ++ t).
* 'neq': w != a and w != b.  Given by Nodup in the original statement.
* 'none': nothing.  The search still closes (9,861 DFS nodes).  So no dominance / Nodup argument is needed
  for the search itself; they only make it a little cheaper.
Also: a list with a single word other than 4095 is dead (no step is possible).

### 3.4 CLASS RULE (the new rule; K = s + 1 - |L|)
For x in L let priv(x) = P(x) minus the union of P(y) over the OTHER entries y of L ("private cells"),
H(x) = hull(priv(x)) (empty if priv(x) is empty).  Conflict graph: x ~ y iff x != y and H(x) n H(y) != empty.
V = entries with at least one conflict edge, F = the other entries ("free").

  (L, K) passes iff there is a map c : V -> {0, 1, ..., K} such that
    (1) c(x) != c(y) whenever x ~ y;
    (2) for every i in 1..K, with X_i = {x in V : c(x) = i}:
        hull( union of priv(x), x in X_i )  is covered by  the P(y) with  y in F  or  (y in V and 1 <= c(y) <= i).
  A state that does not pass is pruned.

Special cases: K = 0: passes iff the conflict graph has no edge, i.e. the private hulls are pairwise disjoint.
K = 1: the conflict graph must be bipartite, with one side X_1 whose joint private hull is covered by X_1 u F
(a single vertex always covers its own hull, so "all edges share a vertex" passes).

The rule only depends on the set of words in L (repeated words have no private cells).

### 3.5 Unordered variant (weaker, slightly simpler proof)
Replace (2) by: hull(union of priv(x), x in X_i) is covered by the P(y) with y in F or c(y) >= 1.
Then the labels 1..K are interchangeable (label shifting in the proof disappears, and the checker may
enumerate labels in order of first use).  Cost: 21,982 DFS nodes instead of 8,729.

### 3.6 Optional: canonical step order (DFS only)
key(w) = w xor 0xFFF000.  A step may be skipped unless it reads the word created by the previous step or its
word has a larger key than the previous step word.  Sound because two consecutive steps of a run commute when
the second does not read the first one's word (the side conditions 'dom'/'neq'/'none' and all rules of this
section do not depend on the order), so the run whose key sequence is lexicographically smallest satisfies the
condition.  Needs a swap lemma for runs (keep flags of a common operand move from one step to the other) and a
well-founded "smallest run" argument: more Lean work than the class rule itself; saves a factor 4.6 in nodes.

### 3.7 Optional: the 4 symmetries (memo table only)
Row permutations induced by the 4 automorphisms of the graph that fix {0,3} (search/aut.py lists them);
they fix the base set and 4095 and permute edge rows among themselves and independent rows among themselves,
so they commute with AND/OR, dominance, cover and the class rule.  Factor 3 on a memo table.

## 4. Soundness of the class rule (paper proof, written for formalisation)

Entries of L are treated as positions (two entries may carry the same word).

DEFINITION.  A structure of width j on L consists of
  * sets A_x of cells (x in L), pairwise disjoint, with union = grid, A_x inside P(x);
  * rectangles env_x with  A_x <= env_x <= P(x);
  * labels c_x in {0, ..., j};
  * rectangles Pi_1, ..., Pi_j;
such that
  (S1) if x != y and c_x = c_y then env_x n env_y = empty;
  (S2) if c_x = i >= 1 then env_x <= Pi_i;
  (S3) for i >= 1:  Pi_i <= union of P(y) over the y in L with 1 <= c_y <= i.

LEMMA A.  If L has a run with kappa keeps, then L has a structure of width kappa.
Proof.  Induction on the run.
* done: L = [4095].  A = env = grid = P(4095), label 0, width 0.
* step: L = a, b, R (R = rest), w = a op b, L' = w, (a), (b), R has a structure (A', env', c', Pi') of
  width j' by induction.  Let S_a, S_b be the split of P(w) (section 1).
  - no keep (L' = w, R).  Keep everything on R.  Put
        A_a = A'_w n S_a,  A_b = A'_w n S_b,  env_a = env'_w n S_a,  env_b = env'_w n S_b,  c_a = c_b = c'_w.
    A_a, A_b partition A'_w because A'_w <= P(w) = S_a u S_b; they lie in P(a), P(b).  env_a, env_b are
    rectangles (intersection of two rectangles), disjoint, inside env'_w, so (S1) and (S2) are inherited.
    (S3): P(w) <= P(a) u P(b) and a, b carry the label of w, so every cover set that contained w still covers.
    Width j'.
  - a kept, b not (L' = w, a, R).  Width j' + 1.  Shift all positive labels up by one (labels 0 stay 0;
    Pi_{i+1} := Pi'_i), and put
        A_a = A'_a u (A'_w n S_a),  env_a = P(a),  c_a = 1,  Pi_1 = P(a),
        A_b = A'_w n S_b,           env_b = env'_w n S_b,   c_b = shifted label of w.
    Label 1 is carried by a alone, so (S1) holds for it; the other classes only lost a (and have b in place
    of w, with a smaller envelope).  (S2): env_a = Pi_1; env_b <= env'_w <= Pi of its class.
    (S3): Pi_1 = P(a) and c_a = 1.  For Pi_{i+1} = Pi'_i: every y of the old cover set is still there with a
    label in [2, i+1], except w, whose rectangle is inside P(a) u P(b) with labels 1 and <= i+1, and the old
    entry a, which now has label 1.
  - both kept (L' = w, a, b, R).  Width j' + 2: shift positive labels up by two, c_a = 1, c_b = 2,
    env_a = Pi_1 = P(a), env_b = Pi_2 = P(b), A_a = A'_a u (A'_w n S_a), A_b = A'_b u (A'_w n S_b).
    Same checks ((S3) for Pi_2 = P(b): b has label 2).
  The symmetric case "b kept, a not" is the same with the roles exchanged.  The width grows exactly by the
  number of keeps.  qed

LEMMA B.  If L has a structure of width j <= K then (L, K) passes the class rule.  Also: cover holds.
Proof.  The A_x partition the grid and A_y <= P(y), so the P(y) cover the grid, and a cell of priv(x) can
only lie in A_x.  Hence priv(x) <= A_x <= env_x and, env_x being a rectangle, H(x) <= env_x.
(1) If H(x) n H(y) != empty then env_x n env_y != empty, so c_x != c_y by (S1).
(2) For i >= 1 the private cells of the entries with label i lie in their envelopes, hence in the rectangle
Pi_i by (S2); so their hull lies in Pi_i, which is covered by the entries with labels in [1, i] by (S3).
The map of the rule is c restricted to V; the rule's hull only uses the entries of V with label i (a subset)
and its cover set additionally contains all of F (a superset), so (2) of the rule holds.  qed

COROLLARY.  A live state (L, s) passes the class rule for K = s + 1 - |L| (its run has kappa <= K keeps),
passes cover, and has |L| <= s + 1.  For K = 0 the corollary is the classical statement that a read-once
formula partitions the grid into one rectangle per leaf (Karchmer-Wigderson).

Remarks for the formalisation.
* Only facts about P are used: the two split identities of section 1.  Cells can be pairs of Fin 12, sets of
  cells predicates or Finsets; no bit arithmetic is needed in the proof of Lemma A/B.
* The checker evaluates the rule by branch and bound over the labels of V (cert/spec.py, function
  class_rule): vertices are labelled one at a time; a partial labelling is abandoned when a label clashes
  with a neighbour, or when for some i the hull collected so far for class i is not covered by
  "entries labelled 1..i so far + all unlabelled vertices + F".  This is sound because for any completion
  the final hull is larger and the final cover set is smaller.  Plain enumeration of all (K+1)^|V| maps
  without the partial test is also correct but about 13 times more work.
* What intuitively happens: label 0 = words whose cells reach them along one path (one rectangle each);
  a positive label = "below the same word that is read more than once"; Pi_i = P of that word.

## 5. Validation of the rules (all in cert/)
* spec.py (independent Python reference, 150 lines) reproduces the DFS node counts 1,087 + 7,642 = 8,729
  ('dom', 'neq') and 1,183 + 8,678 = 9,861 ('none') of the C++ code, and finds no circuit.
* fuzzC: 280,000 random CORRECT circuits for 4095 with shared gates (gencirc.py: vertex cover formulas +
  distributivity / absorption rewrites, common subterms shared; 15 to 35 gates): 4.2 million states along
  their executions, exact kappa <= 6: the rule accepts every one.  The same test rejects a deliberately
  wrong rule (one label too few) 40,778 times in 40,000 circuits.
* fuzzK: 16 million random AND/OR DAGs (random words, base words, tiny grids): no violation
  (this test is weak: it does not even notice some wrong variants, see the log in CUBES.md).
* gt: ground truth by plain DP + backward pass on small targets: the rule accepts every state from which
  the target is reachable.  (Run on the real target with 15 steps: see CUBES.md for the result.)
* 15 steps from the 10 base words: every rule set still reaches [4095].

## 6. Exported data (cert/, words are decimal 24-bit integers, lists sorted increasingly)
* dfs_dom.txt, dfs_neq.txt, dfs_none.txt: the DFS (no memo, no symmetry), one line per expanded state in
  visiting order (pre-order):  `depth s n w_1 ... w_n kids=<number of surviving children>`.
  First the root with the 9 inputs (depth 0, s = 14, n = 9), then the root with 10 words.
  A child is generated for i < j (positions in the sorted list), op in (AND, OR), keep-a in (0,1),
  keep-b in (0,1), in this nesting order; survivors are visited immediately.
* table_nosym.txt (1,322 lines), table_sym.txt (433 lines): memo tables for side condition 'dom':
  `s n w_1 ... w_n` = states that pass all rules and must be expanded; every surviving child of a table
  state at level s is a table state at level s-1 (table_sym: after replacing the child by the smallest of
  its 4 symmetric images, compared as sorted lists).  The two roots are the two lines with s = 14.
* vectors_dom.txt, vectors_none.txt: test vectors for the class rule, every 7th / 11th rule call of the DFS:
  `K n w_1 ... w_n -> 0`  (pruned)  or  `K n w_1 ... w_n -> 1 labels l_1 ... l_n`  (kept; l_k = label of
  w_k in a witness map, -1 for entries without conflict edge).
* spec.py: reference implementation = the specification of all rules and of the search.
* rulesK.h (C++ rule), genK.cpp (memo DP + table export), dfsK.cpp (DFS counts), export.cpp (the files above),
  fuzzK.cpp, fuzzC.cpp + gencirc.py, gt.cpp (validation).

## 7. Ranking of the rules: nodes saved against proof effort
1. cover, size, side condition: trivial / already needed for any search.  Alone: hopeless (> 60M nodes).
2. Class rule restricted to K = 0 (private hulls pairwise disjoint in a state without spare keep): the easy
   third of Lemma A (case "no keep" only: the envelopes ARE the sets A_x).  11M nodes: not enough alone.
3. Full class rule (Lemmas A and B as written; maybe 300-500 lines of Lean, no computation involved):
   8,729 nodes with every K; if the checker only implements labels {0,1,2} (K <= 2) still 12,880 nodes.
   One proof covers every K; the only thing that grows with K is the label enumeration in the checker.
4. Unordered variant: proof a little shorter (no label shifting), 21,982 nodes, 5 times more rule calls.
5. Canonical step order: factor 4.6 (1,895 nodes), but a reordering lemma on runs is needed.
6. Symmetry: only useful with a memo table (433 instead of 1,322 states).
Recommended: 1 + 3, side condition 'dom' (free with PR #6816) or 'neq'.

## 8. History of this session (condensed)
* SAT: literal CNF of the search hypothesis needs 116 s for n = 8 steps; n = 9 and n = 14 were killed
  undecided after 11 minutes.  SAT is not usable here.
* Plain live-set DP (search/dp.cpp, cover + dominance): 1.78M states up to symmetry, no circuit with 14
  steps; original statement (search/dp_orig.cpp, distinctness only): 2.53M states, none.
* Intermediate rule versions (rectangle propagation with iteration, bipartite test, orientation tests,
  two-gate colouring test; search/dfs2..4, dfsm, dpm*, dpk*, cert/rules.h, rules0.h) are superseded by the
  class rule; measurements showed that the iteration, the "outer" tests with an ideal word and the
  tiling (as opposed to plain cover) inside sub-rectangles never fired, which is how the rule got simple.
* Kernel benchmark used early in the session (3e5 reductions per second) was Nat based, not BitVec; see
  kbench/REPORT.md for the proper numbers.

## 9. Layered memo tables in the checker's convention, and the kernel cost of the rule (lookup first)

Scheme: layer s lists its states; a child (after side condition, size, cover) is first looked up in layer s-1;
only children that are NOT there must be refuted by the rule.  Tools: cert/tab.cpp, cert/order.cpp, cert/hints.cpp.

### 9.1 Table sizes (states per layer s = 14, 13, ..., 6; no state survives below s = 6)
| side condition of `Reach` | rule | no symmetry | 4 symmetries |
|---|---|---|---|
| m = false (equality against base12 + live; ORIGINAL statement) | class rule, every K | **1,308** = 2+55+258+450+401+130+6+4+2 | **423** = 2+19+85+140+126+46+2+2+1 |
| m = false | class rule K <= 3 | 1,440 = 2+113+332+450+401+130+6+4+2 | |
| m = false | class rule K <= 2 | 3,517 = 2+178+1426+1258+511+130+6+4+2 | 1,080 = 2+66+431+370+160+46+2+2+1 |
| m = false | cheap witnesses only (K=0: two private hulls meet; K>=1: (K+2)-clique) | 629,117 | 162,072 |
| m = true (dominance against base12 + live) | class rule, every K | 1,308 (the same 1,308 states) | |
| dominance against 0, ones, operands | class rule, every K | 1,322 | 433 |
Files: cert/table_eq_nosym.txt (1,308 lines, identical as a set to cert/table_live.txt), cert/table_eq_sym.txt (423),
cert/table_nosym.txt (1,322, a superset, valid for every side condition), cert/table_sym.txt (433).
Format `s n w_1 ... w_n` (sorted); with symmetries a child is replaced by the smallest of its 4 images.

### 9.2 What the children of the 1,308 table states need (m = false, no symmetry)
89,210 children pass side condition, size and cover.  2,934 are found in the next layer.  The other 86,276
must be refuted:  K=0: 52,824,  K=1: 23,470,  K=2: 8,950,  K=3: 944,  K=4: 88.
(m = true: 70,511 children, 2,934 kept, refuted K=0: 40,521, K=1: 19,502, K=2: 6,670, K=3: 823, K=4: 61;
918 of the 1,308 states have at least one child that needs K >= 1.)
With the 4 symmetries (423 states): 28,228 children, 1,062 kept, refuted K=0: 16,459, K=1: 7,381, K=2: 2,848,
K=3: 409, K=4: 69.

### 9.3 Cheap witnesses
* K = 0 (61% of all refutations): one pair of live words whose private hulls meet.  This IS the full rule for
  K = 0, so nothing is lost.  A scan "new word first, then the old order" finds the first such pair after 6.5
  hulls / 19 pair tests on average (the new word itself is in a conflict in only 5% of the cases, and has no
  private cell at all in 84%), so the cost of a K = 0 refutation is 11 hulls for the full conflict graph, 6.5 with a scan that stops at the
  first conflict, 2 with a witness pair shipped per child (52,824 pairs of small indices).
* K >= 1 by a (K+2)-clique of the conflict graph: kills only 654 of the 23,470 K=1 children, 20 of the 8,950 K=2
  children, none for K >= 3.  As a replacement of the rule it is useless (table 629,117 states).
  The cover condition (2) of the class rule is what does the work, not colourability.
* Hints "refute with this small vertex subset, in this order": measured (cert/hints.cpp, m = true table):
  the smallest refuting subsets have 3-4 vertices for K=1, 5-6 for K=2, 7-8 for K=3, 9 for K=4, and branch and
  bound restricted to the best subset in the best order needs 118k / 210k / 197k / 134k nodes against
  159k / 241k / 155k / 77k for the plain search in degree order: no gain.  The search is already close to the
  size of the smallest refutation of this kind.
* A per-call cap on branch nodes ("answer kept when the fuel runs out") makes everything worse: cap 500:
  1,427 states and 990k nodes; cap 100: 3,170 states, 2.3M nodes; cap 50: 4,020 states.
* Normal form "single-vertex classes as a deleted set, the other classes need two vertices": twice as many
  nodes.  Unordered classes: 5,850 states.  So: full class rule, plain labels.

### 9.4 Cost of the labelled refutations (K >= 1), m = false table, per vertex order of the branch and bound
| vertex order | nodes K=1 / K=2 / K=3 / K=4 | total nodes | sub-rectangle covers |
|---|---|---|---|
| degree descending (spec.py) | 191,133 / 320,805 / 176,937 / 107,461 | 796,336 | 2.93M (2.72M if only the classes that changed are re-tested) |
| greedy adjacency (next = most neighbours already placed; ties: larger hull, then index) | 145,287 / 239,308 / 143,323 / 96,454 | **624,372** | 2.52M (2.37M) |
(m = true table: 631k -> 495k nodes with the same change of order; list order 1.37M; degree ascending 2.05M.)
"Only the classes that changed": after giving vertex v the label col, class col has a larger hull and the
classes below col (all classes if col = 0) lost v from their optimistic cover set; classes above col are
untouched and need no new test.
K = 1 needs no search at all: 2-colour the conflict graph (fail if impossible); for each of the 2^c choices of
a side per component test one cover.

### 9.5 Implementation hints for the kernel (not measured in the kernel by me)
* (once, twice) of a list of cell sets is a monoid: (o1,t1)(o2,t2) = (o1|o2, t1|t2|(o1&o2)); private(x) =
  P(x) & ~twice.  With prefix/suffix products over the parent list the child's (once, twice) costs O(1) big
  operations instead of a pass over the list.
* With the 13-bit-field patterns of kbench (bit 13e+m, row-major): the rows used by a cell set X are the non-zero
  fields: ((X + M) & Hi) with M = 4095 in every field and Hi = bit 12 of every field.  The columns used are the
  OR of all fields; the cheapest way is to keep a second, transposed pattern (bit 13m+e) for every word and to
  take the non-zero fields of the transposed private set.  hull = rows x cols is then one multiplication.
* Cover set patterns: OR of the conflict-free words (fixed per call) | OR of the unassigned suffix (precomputed
  per vertex order) | OR of the words labelled 1..i (carried along the recursion) - no pass over the list per test.
