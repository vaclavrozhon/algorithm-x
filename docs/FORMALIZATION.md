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
| `7^floor(n/8)` is a lower bound for `T(n)` | `AlgorithmX.sharp_lower_bound` |
| `(1/7) alpha^n ≤ T(n) ≤ 1,000,000 alpha^n`, for every n | `AlgorithmX.algorithm_x_theta` |
| Ordinary nth-root limit for `T(n)` | `AlgorithmX.sharp_exponential_base` |
| The same constant bounds allowing an unused empty row | `AlgorithmX.matrix_algorithm_x_theta` |
| Ordinary nth-root limit allowing an empty row | `AlgorithmX.knuth_algorithm_x` |
| At most `alpha^n` exact covers for n distinct nonempty rows | `AlgorithmX.covers_bound` |
| Equality iff a duplicate-column quotient is a disjoint union of four-cycles | `AlgorithmX.covers_equality_iff` |
| A zero-cover input with `8r+4` options and a legal tree of `(11*7^r-3)/2` calls | `AlgorithmX.unsatisfiable_family` |

The base is the positive real number `7^(1/8)`. The theorem
`algorithm_x_theta` states explicit two-sided inequalities, rather than using
an asymptotic notation wrapper. These inequalities imply the Theta claim.
The upper bound covers every actual tree, even before initial column
normalization (`SearchTree.nodes_le_constant_potential`). The lower
construction works for every permitted tie policy.

`SquareUnion` is defined by an empty instance and disjoint additions of
injectively relabelled four-cycles. `ColumnQuotient` records successive
identifications of equal-support items; it is not an arbitrary state with
matching counts. Its preservation theorem proves that both row count and
cover count remain unchanged.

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
| Charging every recursive call | `SharpPhaseCost`, `SharpRoot`, `Gadget`, `FourCycleComponent`, `SharpAssembly` |
| Cover counts and equality | `SharpCovers`, `CoverCounting`, `CoverProduct`, `EqualityCases` |
| Exact unsatisfiable construction | `Unsatisfiable` |
| Analytic squeeze for the nth-root limit | `Limits`, `Final` |

## Relation to the manuscript

The main theorem, exact-cover corollary (including equality), and the
unsatisfiable-family remark are now formalized. The earlier polynomial bound
and nth-root squeeze remain available in `Final.lean`; the constant-factor
extension is in `SharpAssembly.lean`.

The last accounting argument is implemented by strong induction with the
potential `1,000,000 * alpha^n - 3`. Noncritical pivots have reserve `1-rho`;
an isolated four-cycle has nine internal calls and seven continuations.
`Gadget.lean` interprets finite component certificates inside arbitrary
outside states and allows distinct adaptive tie policies in the continuations.
The certificates for the small component are proved by kernel reduction,
not by an unchecked native evaluator.

For phase costs, `SharpPhaseCost.lean` uses the valid smaller base `637/500`
and absorbs the former linear overhead into an absolute factor of 1,000.
This gives a somewhat better explicit global constant than the manuscript's
geometric-series accounting. Both arguments establish the same Theta result;
no optimization of the multiplicative constant is claimed.

The formalization does not certify historical priority, bibliographic
attributions, editorial explanations, or every auxiliary decimal comparison
in the overview. Those are distinguished from the named mathematical
conclusions above. No experimental computation is an assumption of those
conclusions.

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
