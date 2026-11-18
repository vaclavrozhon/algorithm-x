# What the formal proof establishes

The final claims are statements about concrete Algorithm X search trees, not
about an assumed branching recurrence. The development defines finite states,
the minimum-column pivot rule, the permitted complete trees, and the maximum
over inputs and adaptive tie choices.

Every recursive call counts, including the initial call, successful leaves,
unsuccessful leaves, and forced one-child calls. The input size is the number
of distinct available options (matrix rows), not the number of items. These
claims concern complete enumeration, not early termination after one cover,
nor the number of individual Dancing Links pointer updates.

Two input conventions are supported. `T` uses distinct nonempty rows;
`matrixT` also allows an all-zero row. Both maxima restrict the initial matrix
to distinct columns. Residual duplicate columns are handled in the proof.

## Principal statements

| Mathematical claim | Lean declaration |
| --- | --- |
| Every actual root-phase frontier fits its exponential budget | `AlgorithmX.universal_root_bound` |
| `7^(n/8)` with integer division is a lower bound for `T(n)` | `AlgorithmX.sharp_lower_bound` |
| Lower bound and cubic-times-exponential upper bound for `T(n)` | `AlgorithmX.sharp_bounds` |
| Ordinary nth-root limit for `T(n)` | `AlgorithmX.sharp_exponential_base` |
| Both explicit bounds allowing an empty row | `AlgorithmX.matrix_sharp_bounds` |
| Ordinary nth-root limit allowing an empty row | `AlgorithmX.knuth_algorithm_x` |

All these are in, or imported by, `lean/AlgorithmX/Final.lean`. The base is the
positive real number `7^(1/8)`. The lower construction works for every permitted
tie policy, and the upper bound covers all adaptive tie choices.

## Main proof components

| Step | Files in `lean/AlgorithmX/` |
| --- | --- |
| States, reduction, trees, attained maxima | `Basic`, `SearchTree`, `Executable`, `Maximum`, `MatrixMaximum` |
| Exact covers and the repeated four-cycle construction | `Covers`, `DisjointUnion`, `LowerBound` |
| Actual phase frontiers and their multiplicities | `Phase`, `Capacity` |
| Prescribing disjoint selected rows | `Conditioning` |
| Low-degree phase estimates | `LowPhase`, `PhaseDiscount`, `PhaseCost` |
| Nonregular higher-degree roots | `NestedCertificate`, `HighClassification` and dependencies |
| Regular paths, cycles, and boundary states | `RegularGraph`, `BoundaryTable`, `PathStateGeometry`, `RegularAssembly` |
| Duplicate-column normalization | `ColumnQuotient`, `RootQuotient` |
| Charging every recursive call | `Decomposition`, `GlobalAssembly`, `EmptyRows` |
| Analytic squeeze for the nth-root limit | `Limits`, `Final` |

## Imported manuscript versus formal theorem

The manuscript imported on 18 November 2026 also asserts a
constant-factor bound `T(n) = Theta(7^(n/8))`, an exact-cover count bound with
equality characterization, and an explicit unsatisfiable family. These are
not all conclusions of the final formal development. In particular,
`Accounting.lean` proves an abstract constant-factor accounting lemma; it
does not instantiate that lemma with every concrete Algorithm X obligation.

The current paper proves these results mathematically and explicitly states
which have not yet been included in Lean. Extending the formal conclusions is
deferred until the exposition has been reviewed. A successful Lean build alone
does not certify every claim in the paper or establish historical novelty.

The current editorial revision states this coverage explicitly after the main
theorem. Its worked examples and exposition are ordinary mathematical text;
the Lean sources have not been changed as part of that revision.

## Reproduction and trust

Run `python3 scripts/verify.py --cache` from the repository root, with `lake`
on `PATH`. The script performs a source scan, builds the pinned project, prints
the final statements and their axiom dependencies, and rejects unexpected
axioms. Logs, exact source hashes, and a machine-readable status are written
under `.verification/current/`.

The accepted foundational dependencies are `propext`, `Classical.choice`,
and `Quot.sound`. The source scan rejects `sorry`, `admit`, `native_decide`,
`unsafe`, and custom `axiom` declarations outside comments and strings. The
scan is supplementary; the Lean build and dependency audit do the logical
checking.

`lean/verification/` contains the original build records supplied with the
research archive. They are historical evidence, separate from a fresh run.
`lean/SHA256SUMS.txt` identifies the original imported Lean payload.
