import AlgorithmX.RegularAssembly
import AlgorithmX.HighClassification
import AlgorithmX.RootQuotient
import AlgorithmX.MatrixMaximum

/-! # Sharp worst-case exponential base for Algorithm X

The final theorems below are unconditional: all combinatorial root-capacity
bounds are supplied by proofs about the concrete search-tree definition.
-/
namespace AlgorithmX
open State

/-- Every actual root-phase budget is bounded by the sharp exponential weight.
Duplicate columns arising in residual states are normalized without changing
this budget or the selected minimum-column degree. -/
theorem universal_root_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7) :
    UniversalRootBound a := by
  apply universalRootBound_of_high ha h8
  intro I hI x hm hk
  obtain ⟨J,y,hJ,hcols,hcard,hm',hdeg,hcap⟩ := exists_distinct_columns_root a hI hm
  have hk' : 3 ≤ J.degree y := by omega
  have hb : rootCapacity a J y ≤ a^J.rows.card := by
    rcases high_pivot_strict_or_regular ha h8 hJ hcols hm' hk' with hs | hr
    · have hs1 : rootRatio a J y ≤ 1 := hs.le.trans (by norm_num [Constants.rho])
      exact (div_le_one (pow_pos (lt_of_lt_of_le (by norm_num) ha) _)).mp hs1
    · exact rootCapacity_regular_le ha h8 hJ hcols
        (fun z hz => hk'.trans (hm'.2 z hz)) hr
  simpa only [hcap,hcard] using hb

/-- Explicit bounds for every n; n/8 is integer division. The cubic overhead
already suffices to identify the exact exponential base. -/
theorem sharp_bounds (n : ℕ) :
    7^(n/8) ≤ T n ∧ (T n : ℝ) ≤ ((n+1:ℕ):ℝ)^3 * Constants.alpha^n :=
  ⟨sharp_lower_bound n,T_upper_from_root_bound
    (universal_root_bound Constants.alpha_gt_one.le Constants.alpha_pow_eight) n⟩

/-- The ordinary limit exists and equals 7^(1/8). Consequently the requested
limsup has this same value. This version excludes unused empty rows. -/
theorem sharp_exponential_base :
    Filter.Tendsto (fun n : ℕ => (T n : ℝ)^((1:ℝ)/(n:ℝ))) Filter.atTop
      (nhds ((7:ℝ)^((1:ℝ)/8))) :=
  exponential_base_from_root_bound
    (universal_root_bound Constants.alpha_gt_one.le Constants.alpha_pow_eight)

/-- Explicit bounds also hold for literal matrices permitting an all-zero row. -/
theorem matrix_sharp_bounds (n : ℕ) :
    7^(n/8) ≤ matrixT n ∧ (matrixT n : ℝ) ≤ ((n+1:ℕ):ℝ)^3 * Constants.alpha^n :=
  ⟨matrixT_sharp_lower_bound n,matrixT_upper_from_root_bound
    (universal_root_bound Constants.alpha_gt_one.le Constants.alpha_pow_eight) n⟩

/-- Knuth's Algorithm X problem, with distinct rows and columns, arbitrary
adaptive minimum-column ties, and all calls counted, including forced and failed
calls. Empty rows are permitted in this literal matrix convention. -/
theorem knuth_algorithm_x :
    Filter.Tendsto (fun n : ℕ => (matrixT n : ℝ)^((1:ℝ)/(n:ℝ))) Filter.atTop
      (nhds ((7:ℝ)^((1:ℝ)/8))) := by
  apply Limits.exponential_base_from_polynomial_bounds matrixT 3 matrixT_sharp_lower_bound
  intro n
  simpa only [Nat.cast_add,Nat.cast_one] using (matrix_sharp_bounds n).2

end AlgorithmX
