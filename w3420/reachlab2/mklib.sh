#!/bin/bash
# builds lib/ClassFast.olean (import W3420Base + ClassFastPart.lean)
cd /home/pnp/pnp-desk/w3420/reachlab2
test -e ../PAUSE_LEAN && { echo PAUSED; exit 3; }
AV=$(free -g | awk '/Mem/{print $7}'); [ "$AV" -lt 6 ] && { echo "only $AV GB"; exit 3; }
{ echo 'import W3420Base'; echo; echo 'namespace PEqualNP.Outside.L_meta_3420'; echo; cat ClassFastPart.lean; echo; echo 'end PEqualNP.Outside.L_meta_3420'; } > lib/ClassFast.lean
cd /home/pnp/pequalnp-proofs/lean
LP=$(lake env printenv LEAN_PATH 2>/dev/null):/home/pnp/pnp-desk/w3420/reachlab2/lib
LEAN_PATH=$LP nice -n 10 timeout 600 lean --root=/home/pnp/pnp-desk/w3420/reachlab2/lib -o /home/pnp/pnp-desk/w3420/reachlab2/lib/ClassFast.olean /home/pnp/pnp-desk/w3420/reachlab2/lib/ClassFast.lean 2>&1 | grep -v batteries
