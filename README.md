# Algorithm X: the sharp worst-case exponential base

Research on TAOCP Volume 4B, Exercise 7.2.2.1–183.

- [Manuscript (PDF)](paper/algorithm_x.pdf) and [LaTeX source](paper/algorithm_x.tex).
- [Lean project](lean/README.txt), pinned to Lean and Mathlib 4.30.0.
- [Final formal statements](lean/AlgorithmX/Final.lean).

## Current status

This repository is being prepared for Hexagon. The imported manuscript is an
unchanged **working draft**, not yet a submission-ready version.

The supplied Lean development proves, for the complete minimum-column
Algorithm X search tree on n distinct options,

    7^floor(n/8) ≤ T(n) ≤ (n+1)^3 · 7^(n/8),
    lim T(n)^(1/n) = 7^(1/8).

The manuscript additionally claims a constant-factor upper bound. That
stronger assertion is **not** covered by the final Lean theorem. The imported
verification records are in `lean/verification/`; independent reproduction
and reconciliation of the manuscript with the formal proof are in progress.

## Reproduce the formal proof

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Keep `lake-manifest.json`: it pins Mathlib and all transitive dependencies.
The axiom audit must show only `propext`, `Classical.choice`, and `Quot.sound`.

## Prior work

- Donald E. Knuth, *The Art of Computer Programming*, Volume 4B,
  §7.2.2.1, especially Exercise 183.
- David Eppstein, [Analyzing Algorithm X](https://11011110.github.io/blog/2008/01/10/analyzing-algorithm-x.html), 10 January 2008.

Private correspondence, book excerpts, experimental scratch work, and
third-party PDFs are not included in this repository.
