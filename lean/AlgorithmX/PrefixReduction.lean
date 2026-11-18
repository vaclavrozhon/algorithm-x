import AlgorithmX.HighPivotReduction

namespace AlgorithmX
open State

/-- A high-degree pivot either has a uniform reserve or its only small pivot
row is the singleton: every other row intersects at least k+2 rows. -/
theorem singleton_or_nested_gap {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 3 ≤ I.degree x) (hs : {x} ∈ I.rows) :
    rootRatio a I x < Constants.rho ∨
      ∀ A ∈ I.support x, A ≠ {x} → I.degree x + 2 ≤ (I.neighborhood A).card := by
  classical
  obtain ⟨R,U,hp,hsub,hgap⟩ := (prefixCertificate_singleton hs).saturate hI hcols hm
  have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨U,hp.nested.last_mem⟩
  have hR := hp.nested.subset
  have hcard : R.card ≤ I.degree x := Finset.card_le_card hR
  by_cases hq : R.card = 1
  · right
    have he : R = {{x}} := Finset.eq_of_subset_of_card_le hsub (by simp [hq]) |>.symm
    intro A hA hne
    have hAR : A ∉ R := by simpa [he] using hne
    simpa only [hq, Nat.add_assoc] using hgap A hA hAR
  · left
    have hsize : (I.neighborhood U).card = I.degree x + R.card - 1 := by
      have h := hp.nested.size
      omega
    have hdel : ∀ A ∈ R,
        (I.reduce A).rows.card + (I.degree x + R.card - 1) ≤ I.rows.card ∨
        ∃ y B, y ∈ (I.reduce A).items ∧ (I.reduce A).support y = {B} ∧
          ((I.reduce A).reduce B).rows.card + (I.degree x + R.card - 1) ≤ I.rows.card := by
      intro A hA
      rcases hp.forced A hA with rfl | ⟨y,B,hy,hforce,hBN,hBP,hcost⟩
      · left
        rw [← hsize]
        exact le_of_eq (reduce_card_add_neighborhood_card I _)
      · exact Or.inr ⟨y,B,hy,hforce,by simpa only [hsize] using hcost⟩
    have hgap' : ∀ A ∈ I.support x, A ∉ R →
        (I.reduce A).rows.card + (I.degree x + R.card + 1) ≤ I.rows.card := by
      intro A hA hAR
      have hg := hgap A hA hAR
      have hc := reduce_card_add_neighborhood_card I A
      omega
    have hb := rootCapacity_partition_bound ha hI R hR hdel hgap'
      (fun J hJ _ => (phaseCapacity_bounds ha h8 J hJ).1)
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
    have hn := BranchingNumerics.nested_vector_lt ha0 h8 hk (by omega : 2 ≤ R.card) hcard
    unfold rootRatio
    apply (div_lt_iff₀ (pow_pos ha0 _)).mpr
    exact hb.trans_lt (mul_lt_mul_of_pos_right hn (pow_pos ha0 _))

end AlgorithmX
