Algorithm X: the sharp worst-case exponential base
=================================================

This project formalizes the exact exponential-base question in Knuth's
Exercise 7.2.2.1-183. The main theorem is AlgorithmX.knuth_algorithm_x in
AlgorithmX/Final.lean. Its statement has no mathematical hypotheses.

Let n be the number of available rows (sets). Let matrixT(n) be the largest
number of calls in a complete Algorithm X search tree on a finite matrix with
n distinct rows and distinct columns. Every pivot is an uncovered column
with a minimum number of available rows. Ties may be resolved independently
at every node. All calls are counted, including successful leaves, failed
zero-degree leaves, and forced degree-one calls. An all-zero row is allowed.

The formal conclusions are

  alpha = 7^(1/8),
  7^floor(n/8) <= matrixT(n) <= (n+1)^3 * alpha^n,
  lim_{n -> infinity} matrixT(n)^(1/n) = alpha.

Thus the requested limsup is alpha as well. A second function T excludes
unused empty rows; the same bounds and ordinary limit are also proved for T.
The lower construction works for every tie policy, while the upper bound
covers all adaptive tie choices, so the sharp base does not depend on how
minimum-column ties are resolved.

Scope of the formal result
--------------------------
The exact exponential base is proved. The stronger assertion
T(n) = Theta(alpha^n) from the earlier exploratory manuscript has NOT been
formalized here. The verified upper bound retains the cubic factor. The
abstract constant-factor accounting lemma in Accounting.lean is not claimed
to supply the missing concrete constant-factor bound.

The development contains no sorry/admit, no custom axioms, and no
native_decide. The final dependency audit should list only the standard Lean
principles propext, Classical.choice, and Quot.sound. Audit.lean prints both
the final statements and their axioms.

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
The packaged verification directory records the complete build, final axiom
audit, and a source scan. SHA256SUMS.txt identifies the exact packaged source
files. Informational linter warnings do not affect proof checking.
