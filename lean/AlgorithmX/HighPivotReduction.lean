import AlgorithmX.NonNestedBound
import AlgorithmX.BranchingNumerics

namespace AlgorithmX
open State

/-- Every higher-degree pivot without its singleton has a uniform reserve. -/
theorem rootRatio_no_singleton_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 3 ≤ I.degree x) (hno : {x} ∉ I.rows) :
    rootRatio a I x < Constants.rho := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb := rootCapacity_no_singleton_bound ha h8 hI hcols hm (by omega) hno
  have hn := BranchingNumerics.qzero_vector_lt ha0 h8 hk
  unfold rootRatio
  apply (div_lt_iff₀ (pow_pos ha0 _)).mpr
  exact hb.trans_lt (mul_lt_mul_of_pos_right hn (pow_pos ha0 _))

/-- All minimum pivots of degree at least six have a uniform reserve. -/
theorem rootRatio_degree_ge_six_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 6 ≤ I.degree x) : rootRatio a I x < Constants.rho := by
  classical
  by_cases hs : {x} ∈ I.rows
  · obtain ⟨q,hq,hqk,hb⟩ := rootCapacity_nested_unconditional ha h8 hI hcols hm hs
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
    have hn : (q : ℝ) * a⁻¹ ^ (I.degree x + q - 1) +
        ((I.degree x - q : ℕ) : ℝ) * a⁻¹ ^ (I.degree x + q + 1) < Constants.rho := by
      by_cases he : q = 1
      · subst q
        simpa using BranchingNumerics.nested_one_vector_lt ha0 h8 hk
      · exact BranchingNumerics.nested_vector_lt ha0 h8 (by omega) (by omega) hqk
    unfold rootRatio
    apply (div_lt_iff₀ (pow_pos ha0 _)).mpr
    exact hb.trans_lt (mul_lt_mul_of_pos_right hn (pow_pos ha0 _))
  · exact rootRatio_no_singleton_lt ha h8 hI hcols hm (by omega) hs

/-- Any unresolved higher-degree pivot must have degree 3, 4, or 5 and its
singleton option. This reduction is unconditional for actual finite matrices. -/
theorem high_pivot_reduction {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 3 ≤ I.degree x) :
    rootRatio a I x < Constants.rho ∨
      ({x} ∈ I.rows ∧ (I.degree x = 3 ∨ I.degree x = 4 ∨ I.degree x = 5)) := by
  classical
  by_cases hs : {x} ∈ I.rows
  · by_cases h6 : 6 ≤ I.degree x
    · exact Or.inl (rootRatio_degree_ge_six_lt ha h8 hI hcols hm h6)
    · exact Or.inr ⟨hs,by omega⟩
  · exact Or.inl (rootRatio_no_singleton_lt ha h8 hI hcols hm hk hs)

end AlgorithmX
