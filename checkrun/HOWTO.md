# Running the official checker locally

Checker tree: /home/pnp/pnp-desk/checkrun/tree  (git worktree of upstream/main @ 2e67c7c, detached; check
`git -C /home/pnp/pequalnp-proofs fetch upstream` and `git -C .../tree log -1` if the tools change).
Node: /home/pnp/pnp-desk/checkrun/node/bin/node (v22.23.4 LTS, sha256 verified against SHASUMS256.txt).
Lean/lake: pinned lean4 v4.36.0 via ~/.elan (lean/lean-toolchain). Mathlib packages in tree/lean/.lake/packages
(hard-linked from the main clone by the coordinator; `lake exe cache get` over the network stalled).

## 1. Statement file
Exactly the bytes of gap.statement, no trailing newline (CI writes g.statement byte for byte):
    python3 -I -c "import json,sys; open(sys.argv[2],'w',newline='').write(json.load(open(sys.argv[1]))['gap']['statement'])" \
        /home/pnp/pnp-desk/L-meta-3420.json /home/pnp/pnp-desk/checkrun/stmt_L-meta-3420.txt
(CI takes it from https://data.pequalnp.com/data/desk/gaps.json, row with that id; a copy is in checkrun/gaps.json.)
Gap row for L-meta-3420: file lean/PEqualNP/Outside/L_meta_3420.lean, imports [PEqualNP.Defs], kind check.

## 2. Put the candidate where the checker expects it
The file MUST live under the judged tree's lean/ as a module (theorem named after the module, one lemma one file),
and the checker needs its own tree to be the one judged:
    cp /path/to/candidate.lean /home/pnp/pnp-desk/checkrun/tree/lean/PEqualNP/Outside/L_meta_3420.lean
(This is in the worktree, not the repo working tree. Header: only `import` lines for modules the gap lists,
 then `theorem PEqualNP.Outside.L_meta_3420 : <statement>`; the namespace form `namespace PEqualNP.Outside.L_meta_3420` is
 fine as long as the final theorem has that full name.)

## 3. Command (CI-like)
    free -g   # need >= 8 GB "available"; one run at a time
    cd /home/pnp/pnp-desk/checkrun/tree
    NODE=/home/pnp/pnp-desk/checkrun/node/bin/node
    TC_BIN=$(dirname "$(~/.elan/bin/elan which lake)")
    /usr/bin/time -v nice -n 10 taskset -c 0,1 env -i HOME="$HOME" LANG=C.UTF-8 \
      PATH="$TC_BIN:/home/pnp/pnp-desk/checkrun/node/bin:/usr/bin:/bin" \
      timeout -k 30 1260 $NODE tools/check-lean.mjs \
      lean/PEqualNP/Outside/L_meta_3420.lean /home/pnp/pnp-desk/checkrun/stmt_L-meta-3420.txt check \
      > out.txt 2> err.txt; echo exit=$?
CI specifics: `taskset -c 0,1`, emptied env (`env -i`), PEQUALNP_REAL_LAKE pointing at a locked-account lake wrapper
(CI only; locally the default tools/bin/lake shim calls the real lake), PEQUALNP_HOME=queue dir, timeout =
1200 s + 240 s per listed outside import (max 2700 s) +60 s backstop; whole job 150 min. Optional
PEQUALNP_REPO_ROOT=<other tree> judges that tree's lean files (checker and verifier still run from this clone).
Before the first judged run CI builds `lake build checklemma +Mathlib +PEqualNP.Defs` in tree/lean (the first local run
does this implicitly if not built; it can take a while and needs the Mathlib build artifacts).
kind: check (default), refute (prove the negation), reduce (dark).

## 4. Expected output
stdout last line starts with `ACCEPTED` (exit 0); the line before it is
`MANIFEST {"rests_on":[{"module","sha256"}...],"defs":[...]}`.
`REJECTED (<class>): <why>` on stdout, exit 1: the file is not accepted as a proof (e.g. not-a-project-module, sorry,
axiom, statement mismatch, build error).
`CHECKER FAULT: ...` on stderr, exit 3: environment problem, says nothing about the proof.
stderr shows `checker stage: <name> t=<s>s` progress lines.

## 5. Not done / observed
No Lean or checker run was performed by me (coordinator asked me to stop; memory is tight), so there are no
timings or peak-memory figures yet. Measure with the `/usr/bin/time -v` line above ("Maximum resident set size",
"Elapsed"). Test file for toolchain only: lean/PEqualNP/Outside/L_meta_207.lean is already in the tree with its
statement at /home/pnp/pnp-desk/checkrun/stmt_L-meta-207.txt (also stmt_L-meta-2880.txt); run the same command with those paths.
Warning from the checker header: a Lean file executes code while compiling; run untrusted files only isolated.
