#!/bin/bash
# mk.sh dev : Core prefix + RectPart/ClassPart (readable parts) + GoPart -> Dev.lean
# mk.sh full: whole Core + RectPart + ClassPart + GoPart + GoPartB -> Full.lean
cd /home/pnp/pnp-desk/w3420/goproof
C=../checker/Core.lean
if [ "$1" = dev ]; then
  { sed -n 1,264p $C; echo; echo 'def PruneOK (m : Bool) (P : List ℕ → ℕ → Bool) : Prop :='; echo '  ∀ (l : List ℕ) (k : ℕ), l.Nodup → Reach m l.toFinset k → P l k = true'; echo; sed '/^-- kernel-friendly form of the one-round test/,$d' ../rect/RectPart.lean; cat ../rect/ClassPartA.lean; sed '/^-- kernel-friendly twins/,$d' ../checker/ClassPart.lean; echo; cat GoPart.lean; echo; echo 'end PEqualNP.Outside.L_meta_3420'; } > Dev.lean
else
  { grep -v '^end PEqualNP.Outside.L_meta_3420' $C; echo; cat ../rect/RectPart.lean; echo; cat ../rect/ClassPartA.lean; echo; cat ../checker/ClassPart.lean; echo; cat GoPart.lean GoPartB.lean; echo; echo 'end PEqualNP.Outside.L_meta_3420'; } > Full.lean
fi
