#!/bin/bash
# mk.sh : Core.lean up to `start_sound` (line 985) + SymPart.lean -> SymDev.lean (development build of the symmetry part)
cd /home/pnp/pnp-desk/w3420/sym
{ sed -n 1,985p ../checker/Core.lean; echo; cat SymPart.lean; echo; echo 'end PEqualNP.Outside.L_meta_3420'; } > SymDev.lean
