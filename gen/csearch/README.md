# csearch -- C++ port of the class-rule table search (pnpgen/rule.py + pnpgen/search.py)

Exploration only (no Lean output): decides whether the layered table of the word-trace search closes for a
graph edge function and how many states it has.  Grids up to 16 one-rows x 32 zero-rows (python templates: 16 x 16).
About 50x faster than the python search, 4 threads (OpenMP).  Results agree with python (G11 k=17: 56 states).

    g++ -O2 -march=native -fopenmp -o cs cs.cpp
    python3 mkinst.py <nvertices> <k> <edges a-b,...> > inst.txt     # rows = edges + maximal independent sets
    ./cs inst.txt [cap] [dumpfile]                                    # levels k..1, CLOSED / TARGET REACHED / CAP
    JMAX=2 ./csj inst.txt                                             # csj.cpp: same, at most JMAX junk AND steps
                                                                      # (AND step whose word is 1 on a zero-row)

## G11 (11 vertices, 16 edges, 24 maximal independent sets, no automorphism; L-meta-1342/1597 family)
    edges 0-9,0-10,1-4,1-8,2-5,2-10,3-6,3-7,4-8,4-10,5-8,5-9,6-7,6-10,7-9,8-9   (base words = those of L-meta-8229)
    k = 15: closes, 1 state            k = 17: closes, 56 states, 1 s
    k = 18: closes, 2,286 states, 8 s  k = 19: closes, 134,716 states, 4 min (4 cores)
    k = 19 with JMAX=2: 137,409 states (the junk budget prunes nothing)
Growth is ~50x per gate, so k = 21 (the bound the family needs: >= 22 gates) would be ~10^8 states: out of reach
for this rule, and a Lean table is limited to ~10^3 states.  The family needs a stronger, Lean-provable rule.
