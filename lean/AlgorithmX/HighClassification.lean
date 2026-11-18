import AlgorithmX.PrefixReduction
import AlgorithmX.ExceptionalFourFive

/-! # All higher-degree pivots reduce to regular paths and cycles -/
namespace AlgorithmX
open State

/-- Every minimum pivot of degree at least three has a uniform root-phase
reserve, unless it is a regular singleton/dimer item. All cases in this
reduction are proved for the concrete finite matrix. -/
theorem high_pivot_strict_or_regular {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 3 ≤ I.degree x) :
    rootRatio a I x < Constants.rho ∨ I.Regular x := by
  rcases high_pivot_reduction ha h8 hI hcols hm hk with hstrict | ⟨hU,hdegrees⟩
  · exact Or.inl hstrict
  rcases singleton_or_nested_gap ha h8 hI hcols hm hk hU with hstrict | hgap
  · exact Or.inl hstrict
  rcases hdegrees with h3 | h4 | h5
  · exact rootRatio_degree_three_gap ha h8 hI hcols hm h3 hU
      (fun A hA hAm => by simpa [h3] using hgap A hA hAm)
  · exact Or.inl (rootRatio_degree_four_gap ha h8 hI hm h4 hU
      (fun A hA hAm => by simpa [h4] using hgap A hA hAm))
  · exact Or.inl (rootRatio_degree_five_gap ha h8 hI hm h5 hU
      (fun A hA hAm => by simpa [h5] using hgap A hA hAm))

/-- In particular every nonregular higher-degree pivot contracts its budget. -/
theorem rootRatio_nonregular_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 3 ≤ I.degree x) (hn : ¬ I.Regular x) :
    rootRatio a I x < Constants.rho :=
  (high_pivot_strict_or_regular ha h8 hI hcols hm hk).resolve_right hn

end AlgorithmX
