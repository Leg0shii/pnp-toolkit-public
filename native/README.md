# native: the Rust parts

Three small programs without dependencies. Build each with `cargo build --release` in its folder.

## atlas8
Port of the inner search loop of `table/notgate8/search.py` (`Atlas.run`): same rows in the same order, same keys,
same hints. It reads one search job on stdin and prints the levels of the search or `FAIL <why>`; the format is in
the header of `atlas8/src/main.rs`. The hook that called it from `search.py` is not part of this snapshot.

## g8bn
Literal translation of the checker `chk` of a proof file that was already merged in the public proofs repository
(module `L_meta_26893`, written by another contributor), and of the loop that finds its bound tables.

    g8bn bounds <data> <ROOTMAX> <POSFLAG>     prints the three bound tables, the root bound and the NOT check
    g8bn chk <data> <Z> <K> <t> "z:l,z:l,..."  one probe

`<data>` is a text file: the number of edges, then the twelve big numbers of the file in hex, one a line.
`G8BN_LIMIT` caps the recursive calls per probe. `G8BN_NV` is the number of inputs (default 8, 6 for the six-input
rows).

## g8bv
The same source with one more mode. `g8bv verify <data> <LR> "<rt1>" "<rt2>" "<rt3>"` runs exactly the checks that
the finished Lean file states and counts the checker calls. We used the count to predict the check time and the
memory of a file before filing it.
