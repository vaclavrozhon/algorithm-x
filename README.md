# Algorithm X: the sharp worst-case exponential base

Research on TAOCP Volume 4B, Exercise 7.2.2.1–183.

- [Manuscript (PDF)](paper/algorithm_x.pdf) and [LaTeX source](paper/algorithm_x.tex).
- [Lean project](lean/README.txt), pinned to Lean and Mathlib 4.30.0.
- [Final formal statements](lean/AlgorithmX/Final.lean).

## Current status

This repository is being prepared for Hexagon. The manuscript is a
**working draft under editorial review**, not yet a submission-ready version.
Its opening now includes worked propagation examples and a proof overview;
the supplementary experimental checks have been removed from the paper.

The supplied Lean development proves, for the complete minimum-column
Algorithm X search tree on n distinct options,

    7^floor(n/8) ≤ T(n) ≤ (n+1)^3 · 7^(n/8),
    lim T(n)^(1/n) = 7^(1/8).

The manuscript additionally claims a constant-factor upper bound. That
stronger assertion is **not** covered by the final Lean theorem. A fresh local build and final theorem axiom audit passed on 18 November 2026
(Lean 4.30.0, macOS arm64). The records and exact source hashes are in
[`verification/2026-11-18-macos/`](verification/2026-11-18-macos/).
The original records remain in `lean/verification/`. Reconciliation of the
manuscript with the formal proof is still pending author review.

## Reproduce the formal proof

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Alternatively, run `python3 scripts/verify.py --cache` from the repository root.
See the [formalization map](docs/FORMALIZATION.md) for precise coverage.

Keep `lake-manifest.json`: it pins Mathlib and all transitive dependencies.
The axiom audit must show only `propext`, `Classical.choice`, and `Quot.sound`.

## Prior work

- Donald E. Knuth, *The Art of Computer Programming*, Volume 4B,
  §7.2.2.1, especially Exercise 183.
- David Eppstein, [Analyzing Algorithm X](https://11011110.github.io/blog/2008/01/10/analyzing-algorithm-x.html), 10 January 2008.

Private correspondence, book excerpts, experimental scratch work, and
third-party PDFs are not included in this repository.
