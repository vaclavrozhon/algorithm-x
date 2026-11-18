import AlgorithmX.RootPhases
import AlgorithmX.LowPhase

namespace AlgorithmX
open State

/-- The nonnested branching vector bounds the actual root phase. -/
theorem rootCapacity_no_singleton_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 0 < I.degree x) (hno : {x} ∉ I.rows) :
    rootCapacity a I x ≤
      (a⁻¹ ^ (I.degree x + 1) +
        ((I.degree x - 1 : ℕ) : ℝ) * a⁻¹ ^ (I.degree x + 2)) * a ^ I.rows.card := by
  classical
  have ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card :=
    fun J hJ _ => (phaseCapacity_bounds ha h8 J hJ).1
  have hex : ∃ B ∈ I.support x, ∀ A ∈ I.support x, A ≠ B →
      (I.reduce A).NoEmptyColumn → I.GainsTwo A (I.degree x) := by
    by_cases hb : ∃ B ∈ I.support x,
        (I.reduce B).NoEmptyColumn ∧ ¬ I.GainsTwo B (I.degree x)
    · obtain ⟨B,hB,hgood,hnot⟩ := hb
      refine ⟨B,hB,?_⟩
      intro A hA hne hga
      by_contra hna
      exact hne (no_singleton_unique_exception hI hcols hm hno hA hB hga hgood hna hnot)
    · obtain ⟨B,hB⟩ := Finset.card_pos.mp hk
      refine ⟨B,hB,?_⟩
      intro A hA hne hga
      by_contra hna
      exact hb ⟨A,hA,hga,hna⟩
  obtain ⟨B,hB,hrest⟩ := hex
  let f := fun A => phaseCapacity (exponentialWeight a) (I.reduce A)
  have hfirst : f B ≤ a⁻¹ ^ (I.degree x + 1) * a ^ I.rows.card := by
    apply phaseCapacity_deletion_certificate ha hI hB _ (Or.inl ?_) ih
    have hlo := no_singleton_neighborhood_lower hI hcols hm hno hB
    have heq := reduce_card_add_neighborhood_card I B
    omega
  have hother : ∀ A ∈ (I.support x).erase B,
      f A ≤ a⁻¹ ^ (I.degree x + 2) * a ^ I.rows.card := by
    intro A hA
    obtain ⟨hne,hA⟩ := Finset.mem_erase.mp hA
    by_cases hg : (I.reduce A).NoEmptyColumn
    · exact phaseCapacity_deletion_certificate ha hI hA _ (hrest A hA hne hg) ih
    · have he : ∃ y ∈ (I.reduce A).items, (I.reduce A).degree y = 0 := by
        simpa only [NoEmptyColumn, not_forall, exists_prop, not_not] using hg
      obtain ⟨y,hy,hd⟩ := he
      dsimp [f]
      rw [phaseCapacity_eq_zero hy hd]
      positivity
  have hsum : ∑ A ∈ (I.support x).erase B, f A ≤
      ((I.degree x - 1 : ℕ) : ℝ) *
        (a⁻¹ ^ (I.degree x + 2) * a ^ I.rows.card) := by
    calc
      _ ≤ ∑ _A ∈ (I.support x).erase B, a⁻¹ ^ (I.degree x + 2) * a ^ I.rows.card :=
        Finset.sum_le_sum hother
      _ = _ := by simp [Finset.card_erase_of_mem hB, degree]
  have heq : (∑ A ∈ (I.support x).erase B, f A) + f B = rootCapacity a I x := by
    rw [Finset.sum_erase_add _ _ hB]
    rfl
  have h := add_le_add hsum hfirst
  rw [heq] at h
  convert h using 1 <;> ring

/-- The nested certificate needs no inductive assumptions once the low-phase
bound has been established independently. -/
theorem rootCapacity_nested_unconditional {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hs : {x} ∈ I.rows) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ I.degree x ∧ rootCapacity a I x ≤
      ((q : ℝ) * a⁻¹ ^ (I.degree x + q - 1) +
        ((I.degree x - q : ℕ) : ℝ) * a⁻¹ ^ (I.degree x + q + 1)) * a ^ I.rows.card :=
  rootCapacity_nested_bound ha hI hcols hm hs
    (fun J hJ _ => (phaseCapacity_bounds ha h8 J hJ).1)

end AlgorithmX
