# Algorithm X: the sharp worst-case exponential base

Research on TAOCP Volume 4B, Exercise 7.2.2.1–183.

- [Manuscript (PDF)](paper/algorithm_x.pdf) and [LaTeX source](paper/algorithm_x.tex).
- [Lean project](lean/README.txt), pinned to Lean and Mathlib 4.30.0.
- [Constant-factor theorem](lean/AlgorithmX/SharpAssembly.lean),
  [equality cases](lean/AlgorithmX/EqualityCases.lean), and
  [unsatisfiable family](lean/AlgorithmX/Unsatisfiable.lean).

## Current status

The manuscript is prepared for author review and submission to Hexagon.
It leaves the author field blank and credits GPT-6 in an opening footnote.
The paper contains a self-contained mathematical proof, with a detailed
overview and worked examples. It has not been submitted.

The Lean development proves the manuscript's main theorem for complete
minimum-column Algorithm X trees, with every forced and failed call counted:

    (1/7) · 7^(n/8) ≤ T(n) ≤ 1,000,000 · 7^(n/8),
    lim T(n)^(1/n) = 7^(1/8).

It also proves the sharp exact-cover bound and its full equality
characterization after identifying duplicate columns, and the unsatisfiable
family with exactly `(11 · 7^r − 3)/2` calls on `8r+4` options.
The constant-factor theorem also allows an unused empty matrix row.

A full build and final-theorem axiom audit passed again on 12 December 2026
(Lean 4.30.0, macOS arm64), with only `propext`, `Classical.choice`, and
`Quot.sound`. The source scan found no proof placeholders, custom axioms,
`native_decide`, or unsafe code. Exact source hashes and logs are in
[`verification/2026-12-12-recheck/`](verification/2026-12-12-recheck/).
Earlier verification records are retained as historical snapshots.

## Prepare the submission sources

Run `python3 scripts/package_hexagon.py` to create
`dist/hexagon/algorithm-x-sources.zip`. It contains only the manuscript's
TeX sources, with `algorithm_x.tex` at the archive root. All figures are
native TikZ. See [submission notes](docs/HEXAGON.md).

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
