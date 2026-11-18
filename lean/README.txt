Algorithm X: the sharp worst-case exponential base
=================================================

This project formalizes the results of the accompanying Algorithm X paper,
including Knuth's Exercise 7.2.2.1-183.

Let n be the number of distinct available options. T(n) is the maximum
number of calls in a complete minimum-column Algorithm X search tree over
inputs with n nonempty options and distinct columns. Choices among tied
minimum columns may depend on the entire preceding history. The node count
includes the root, successes, failures, and forced one-child calls.

With alpha = 7^(1/8), the formal conclusions include:

  (1/7) * alpha^n <= T(n) <= 1,000,000 * alpha^n,
  lim_{n -> infinity} T(n)^(1/n) = alpha.

The same bounds hold for matrixT, which also permits an unused empty row.
The constant-factor theorems are algorithm_x_theta and
matrix_algorithm_x_theta in AlgorithmX/SharpAssembly.lean. The ordinary
limits are in AlgorithmX/Final.lean.

The development also proves:
* covers_bound: at most alpha^n exact covers;
* covers_equality_iff: equality precisely for a disjoint union of four-cycles
  after actual duplicate-column identifications;
* unsatisfiable_family: a family with 8r+4 options, no covers, and a legal
  complete search tree with exactly (11*7^r-3)/2 calls.

The declarations have no assumed combinatorial budget or recurrence as an
unproved input. They concern the concrete State and SearchTree definitions.
The development contains no sorry/admit, no custom axioms, no native_decide,
and no unsafe code. Audit.lean checks the principal theorem dependencies;
only propext, Classical.choice, and Quot.sound are permitted.

Definitions and proof map
-------------------------
* Basic.lean defines a State: finite uncovered items and distinct available
  rows, each represented by a finite set of natural-number labels. reduce
  deletes covered items and every conflicting row, rather than shortening
  rows. Minimum is the exact minimum-column rule.
* SearchTree.lean defines complete permitted trees and their node count.
  Executable.lean proves that the finite evaluator worstNodes both bounds
  every tree and is attained by a tree. Maximum.lean defines T as an attained
  natural-number maximum. MatrixMaximum.lean includes the empty-row convention.
* LowerBound.lean combines independent four-cycles, each with eight rows and
  seven exact covers, and adds forced singleton rows for the remainder.
  Every complete search tree contains all exact covers.
* Phase.lean and Capacity.lean define actual low-degree phases and their
  maximal weighted frontier mass. Repeated frontier states are counted with
  multiplicity. Conditioning.lean proves the restriction inequality;
  LowPhase.lean proves the unconditional low-degree capacity bound.
* NestedCertificate.lean, HighClassification.lean, and their dependencies
  establish the strict root bound for every nonregular high-degree pivot.
  A regular item has a singleton row and exactly two incident two-item rows.
* RegularGraph.lean and RegularFrame.lean show that regular items form paths
  and cycles. BoundaryPatterns.lean through BoundaryTable.lean count actual
  path covering patterns and prove their residual boundary inequalities.
  PathStateGeometry.lean checks those hypotheses for the actual residual
  states. CycleCapacity.lean and RegularCycle.lean handle isolated cycles.
  RegularAssembly.lean combines these into the actual regular-root bound.
* ColumnQuotient.lean and RootQuotient.lean normalize duplicate columns that
  may arise in residual states, preserving node counts and root capacities.
* Decomposition.lean and GlobalAssembly.lean pay for every forced and failed
  call and prove the (n+1)^3 overhead. EmptyRows.lean removes an unused empty
  row without changing the number of calls.
* Final.lean supplies the unconditional universal root bound and applies the
  lower construction and the analytic squeeze in Limits.lean.
* SharpPhaseCost.lean absorbs phase costs into an absolute constant.
  SharpRoot.lean exposes the strict-or-four-cycle dichotomy; Gadget.lean and
  FourCycleComponent.lean handle isolated components inside arbitrary states.
  SharpAssembly.lean removes the former polynomial overhead.
* SharpCovers.lean and CoverCounting.lean identify successful leaves with
  exact covers. CoverProduct.lean proves the product rule for disjoint states;
  EqualityCases.lean proves the complete equality characterization.
* Unsatisfiable.lean builds the explicit family and its legal search trees.

Reproduction
------------
Lean is pinned to leanprover/lean4:v4.30.0. Mathlib is pinned to v4.30.0
(commit c5ea00351c28e24afc9f0f84379aa41082b1188f); all transitive Git commits
are recorded in lake-manifest.json. With elan installed, run in this folder:

  lake exe cache get
  lake build
  lake env lean Audit.lean

Do not replace the manifest with an unpinned dependency update. The source
archive omits the large .lake dependency/build cache and the development
scratch files. A fresh installation needs network access to obtain the pinned
dependencies and optional precompiled mathlib cache.

Verification records
--------------------
The current complete build, axiom audit, and exact source hashes are in
../verification/2026-11-18-complete/. Run ../scripts/verify.py from the repository
root to reproduce the audit. This folder's older verification/ and
SHA256SUMS.txt describe the original imported payload, not the later extension.
Informational linter warnings do not affect proof checking.
