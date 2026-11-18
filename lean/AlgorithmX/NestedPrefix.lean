import AlgorithmX.NestedStart

namespace AlgorithmX.State

/-- A finite nested prefix, represented by its rows and its largest row. Every
remaining pivot row contains that largest row. The neighborhood equality is
written without truncated subtraction. -/
structure NestedPrefix (I : State) (x : ℕ) (R : Finset Row) (U : Row) : Prop where
  subset : R ⊆ I.support x
  last_mem : U ∈ R
  below : ∀ A ∈ R, A ⊆ U
  above : ∀ A ∈ I.support x, A ∉ R → U ⊆ A
  size : (I.neighborhood U).card + 1 = I.degree x + R.card

theorem prefix_neighborhood_mono (I : State) {A B : Row} (h : A ⊆ B) :
    I.neighborhood A ⊆ I.neighborhood B := by
  intro D hD
  obtain ⟨hD,hd⟩ := mem_neighborhood.mp hD
  exact mem_neighborhood.mpr ⟨hD, fun he => hd (he.mono_right h)⟩

theorem nestedPrefix_singleton {I : State} {x : ℕ} (hs : {x} ∈ I.rows) :
    I.NestedPrefix x {{x}} {x} := by
  refine ⟨?_,by simp,?_,?_,?_⟩
  · intro A hA
    have he : A = {x} := Finset.mem_singleton.mp hA
    subst A
    exact mem_support.mpr ⟨hs,by simp⟩
  · intro A hA
    have he : A = {x} := Finset.mem_singleton.mp hA
    simp [he]
  · intro A hA _
    simpa using (mem_support.mp hA).2
  · rw [singleton_neighborhood]
    simp [degree]

/-- A nonprefix row has at least the next deletion count. -/
theorem NestedPrefix.next_lower {I : State} {x : ℕ} {R : Finset Row} {U C : Row}
    (hp : I.NestedPrefix x R U) (hI : I.WellFormed) (hm : I.Minimum x)
    (hC : C ∈ I.support x) (hc : C ∉ R) :
    I.degree x + R.card ≤ (I.neighborhood C).card := by
  have hUC := hp.above C hC hc
  have hne : C ≠ U := by intro he; exact hc (he.symm ▸ hp.last_mem)
  have hex : ∃ z ∈ C, z ∉ U := by
    by_contra hn
    have hCU : C ⊆ U := by
      intro z hz
      by_contra hzu
      exact hn ⟨z,hz,hzu⟩
    exact hne (Finset.Subset.antisymm hCU hUC)
  obtain ⟨z,hz,hzu⟩ := hex
  have hR : R ⊆ I.neighborhood C := hp.subset.trans
    (support_subset_neighborhood (mem_support.mp hC).2)
  have hs : I.support z ⊆ I.neighborhood C \ R := by
    intro A hA
    refine Finset.mem_sdiff.mpr ⟨support_subset_neighborhood hz hA, ?_⟩
    intro haR
    exact hzu (hp.below A haR (mem_support.mp hA).2)
  have hc1 := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hR] at hc1
  have hdeg := hm.2 z ((hI C (mem_support.mp hC).1).2 hz)
  have hrc := Finset.card_le_card hR
  change I.degree z ≤ (I.neighborhood C).card - R.card at hc1
  omega

/-- Equality at the next deletion count extends the prefix by exactly one item.
This is the inductive structural step, valid for every pivot degree. -/
theorem NestedPrefix.extend {I : State} {x : ℕ} {R : Finset Row} {U C : Row}
    (hp : I.NestedPrefix x R U) (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hC : C ∈ I.support x) (hc : C ∉ R)
    (heq : (I.neighborhood C).card = I.degree x + R.card) :
    ∃ z, z ∈ C ∧ z ∉ U ∧ C = insert z U ∧
      I.support z = I.neighborhood C \ R ∧ I.NestedPrefix x (insert C R) C := by
  have hUC := hp.above C hC hc
  have hne : C ≠ U := by intro he; exact hc (he.symm ▸ hp.last_mem)
  have hex : ∃ z ∈ C, z ∉ U := by
    by_contra hn
    have hCU : C ⊆ U := by
      intro z hz
      by_contra hzu
      exact hn ⟨z,hz,hzu⟩
    exact hne (Finset.Subset.antisymm hCU hUC)
  obtain ⟨z,hz,hzu⟩ := hex
  have hR : R ⊆ I.neighborhood C := hp.subset.trans
    (support_subset_neighborhood (mem_support.mp hC).2)
  have hs : ∀ y ∈ C, y ∉ U → I.support y = I.neighborhood C \ R := by
    intro y hy hyu
    apply Finset.eq_of_subset_of_card_le
    · intro A hA
      refine Finset.mem_sdiff.mpr ⟨support_subset_neighborhood hy hA,?_⟩
      intro haR
      exact hyu (hp.below A haR (mem_support.mp hA).2)
    · rw [Finset.card_sdiff_of_subset hR, heq, Nat.add_sub_cancel_right]
      exact hm.2 y ((hI C (mem_support.mp hC).1).2 hy)
  have hshape : C = insert z U := by
    apply Finset.Subset.antisymm
    · intro y hy
      by_cases hyu : y ∈ U
      · exact Finset.mem_insert.mpr (Or.inr hyu)
      · have hsyz := (hs y hy hyu).trans (hs z hz hzu).symm
        have he := hcols y ((hI C (mem_support.mp hC).1).2 hy)
          z ((hI C (mem_support.mp hC).1).2 hz) hsyz
        exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.insert_subset hz hUC
  refine ⟨z,hz,hzu,hshape,hs z hz hzu,?_,?_,?_,?_,?_⟩
  · exact Finset.insert_subset hC hp.subset
  · simp
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact Finset.Subset.refl _
    · exact (hp.below A hA).trans hUC
  · intro A hA hnA
    have hAR : A ∉ R := fun h => hnA (Finset.mem_insert.mpr (Or.inr h))
    rw [hshape]
    apply Finset.insert_subset
    · apply (mem_support.mp (show A ∈ I.support z from ?_)).2
      rw [hs z hz hzu]
      exact Finset.mem_sdiff.mpr ⟨support_subset_neighborhood (mem_support.mp hC).2 hA,hAR⟩
    · exact hp.above A hA hAR
  · rw [Finset.card_insert_of_notMem hc, heq]
    omega

end AlgorithmX.State
