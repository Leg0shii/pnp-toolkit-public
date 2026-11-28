# Lessons
- Submit first: the moment a file builds for a posted, unheld step, run ready.sh; fix later with fixready.sh.
- Speed: winning PRs land 2-10 min after posting. Leaders auto-generate and let CI check; ~73% of their merges
  are table instances. An LLM in the loop loses fresh easy steps.
- Prove ahead: cut children are public in the reduction PR hours before posting. Other teams flood copies of the
  same reduction, so hash the normalised statement and reuse one proof for many keys.
- L-meta-7567: our reduction lost to a direct 495 KB proof (29 min to merge). A direct file that fits beats a
  reduction. Look for accepted siblings before proposing a reduction.
- Oversized rival PRs (> 524288 B) cannot merge: treat the step as free.
- Race check before claiming: fresh upstream main has the file? desk/step state? PR search by step number.
  gaps.json pr_open lags.
- Own reductions: no trivial splits for credit; every child must be real and pre-proved.
- Check claims for falsity before proving (L-meta-4848 false at 8 vertices; our search stopped at 7).
