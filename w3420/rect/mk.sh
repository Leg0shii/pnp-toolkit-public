#!/bin/bash
# mk.sh dev  : first 264 lines of Core + RectPart + ClassPartA + ClassPartB without their kernel sections -> Dev.lean
# mk.sh full : whole Core + RectPart + ClassPartA + ClassPartB -> Rect.lean
C=../checker/Core.lean
if [ "$1" = dev ]; then
  { sed -n 1,264p $C; echo; echo 'def PruneOK (m : Bool) (P : List ℕ → ℕ → Bool) : Prop :='; echo '  ∀ (l : List ℕ) (k : ℕ), l.Nodup → Reach m l.toFinset k → P l k = true'; echo; sed '/^-- kernel-friendly form of the one-round test/,$d' RectPart.lean; cat ClassPartA.lean; sed '/^-- kernel-friendly form of the class rule/,$d' ClassPartB.lean; echo; echo 'end PEqualNP.Outside.L_meta_3420'; } > Dev.lean
else
  { grep -v '^end PEqualNP.Outside.L_meta_3420' $C; echo; cat RectPart.lean; echo; cat ClassPartA.lean; echo; cat ClassPartB.lean; echo; echo 'end PEqualNP.Outside.L_meta_3420'; } > Rect.lean
fi
