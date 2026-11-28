## L-meta-7567 — 2026-11-25 08:01:01 local testrun: FAIL
- Tested file sha256 1e04fa54d61098f3… (the one in the checker tree at 07:46; NOTE: differs from current origin/cand/L-meta-7567 file b51911f4bc6ef9a8… from line 2316 — rerun on the branch head if that is newer).
- Guards (gap, format/imports, CONTRIBUTING, closure): passed.
- Checker: build stage 723 s (~14.5 min at CI's ~1.2x) — alone over budget once the verifier (similar length) is added; CI limit 1200 s total. **Time is the blocker.**
- Memory: verifier killed by lcap 7.5 at 7.88 GB anon (CI accepted 11.4 GB on #7723, so memory alone is probably OK on CI; our local rule is 7.5).
- Log: /home/pnp/pnp-desk/checkrun/testruns/L-meta-7567-20261125-074614/
- Suggestion: cut kernel work ~2x (est. 5.72M units ⇒ ~570 s per pass by the 1e-4 s/unit model): smaller table via symmetry, more refuted-list entries for heavy states, or split.
- 2026-11-25 12:24 UTC L-meta-4996 CI ready-run dispatch: **PASS** · checks 607 s (checker 10:06.06) · peak RAM 6.51 GB + swap 3.69 GB, max RSS 6.35 GB · race: blocked: direct PR #10672(MERGED); step not posted (live gaps.json: no) · PR: none (dispatch: checks only) · file gen/out/L_meta_4996.lean · [run](https://github.com/Leg0shii/pnp-toolkit/actions/runs/45610451537)
- 2026-11-25 12:27 UTC L-meta-4996 CI ready-run submit: **FAIL: guard gap** · checks ? s (checker ?) · peak ?, max RSS ? · race: blocked: direct PR #10672(MERGED); step not posted (live gaps.json: no) · PR: none · file cand/citest/L_meta_4996.lean · [run](https://github.com/Leg0shii/pnp-toolkit/actions/runs/45613838089)
- 2026-11-25 13:36 UTC L-meta-4996 CI ready-run dispatch: **PASS** · checks 714 s (checker 11:52.69) · checker peak 6.25 GB (cap 6395 MB), machine RAM 6.10 GB + swap 4.16 GB · race: blocked: direct PR #10672(MERGED); step not posted (live gaps.json: no) · PR: none (dispatch: checks only) · file gen/out/L_meta_4996.lean · [run](https://github.com/Leg0shii/pnp-toolkit/actions/runs/45622536328)
