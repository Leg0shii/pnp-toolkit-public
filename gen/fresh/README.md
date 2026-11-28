# fresh/ -- "formula system" idea for the G11 22-gate bound (Fable agent, 2026-11-25 08:00-08:35 UTC)
Cut a circuit at its J shared gates (fan-out >= 2) into J+1 formula trees; Karchmer-Wigderson per tree gives one
rectangle (tile) per leaf on the grid edges x maximal independent sets.  Leaves in total = s + 1 + J.
Input tile of x_v inside E(v) x {MIS avoiding v}; a use tile of shared gate j inside a free rectangle Pi_j;
each shared gate has >= 2 uses and >= 2 own tiles; hosts acyclic.  SAT encoding per (J, extra uses): layer3.py.
  G11 s=21: J=0 UNSAT 6.8 s, J=1 UNSAT 118 s, J=2 running.   Faces G11-v s=18: J=0 UNSAT ~1 s (all v),
  face 0: J=1 UNSAT 14 s / 6 s (2/3 uses), J=2 UNSAT 213 s.  Sanity: C5, bull, bowtie tight at E + tau.
Open: J up to ~10 untested; DRAT for J=0 is 32 MB (cap 512 KiB) -> needs a structured counting proof.
LP dual weights (lpform.py): 20.07 for G11 -> too weak.  Top-form normalisation in cs: 2,286 -> 1,332 at k=18.
10:15 UTC: G11 J=2 (2 uses) and face0 J=3 (3 uses) still undecided after 2 h each (CaDiCaL via layer3.py) -> killed.
Cost grows ~50x+ per shared gate; J up to ~10 is out of reach with this encoding.
