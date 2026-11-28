#!/bin/bash
# Dev2.lean = first 264 lines of Core + PruneOK + RectPart (no kernel twins) + Lab2 + end
cd /home/pnp/pnp-desk/w3420/reachlab2
C=../checker/Core.lean
{ sed -n 1,264p $C; echo; echo 'def PruneOK (m : Bool) (P : List ℕ → ℕ → Bool) : Prop :='; echo '  ∀ (l : List ℕ) (k : ℕ), l.Nodup → Reach m l.toFinset k → P l k = true'; echo; sed '/^-- kernel-friendly form of the one-round test/,$d' ../rect/RectPart.lean; echo; cat Lab2.lean; echo; echo 'end PEqualNP.Outside.L_meta_3420'; } > Dev2.lean
