import AlgorithmX.HighDegreeLocal

/-! # Homogeneous higher-degree neighborhoods

For any minimum pivot of degree at least four, if every nonsingleton pivot row
has exactly two external neighbors, all those rows have the same neighborhood.
The degree-four and degree-five exceptional vectors follow as special cases.
-/
namespace AlgorithmX.State

/-- A private item of a row with exactly two external neighbors occurs in all
pivot rows except the pivot singleton and the one missing it. -/
theorem homogeneous_private_support {I : State} {A B : Row} {x y : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hU : {x} ∈ I.rows)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x) (hBmono : B ≠ {x})
    (hyA : y ∈ A) (hyB : y ∉ B)
    (hNA : (I.neighborhood A).card = I.degree x + 2) :
    I.support y = ((I.neighborhood A).erase {x}).erase B := by
  have hxA := (mem_support.mp hA).2
  have hxB := (mem_support.mp hB).2
  have hyx : y ≠ x := fun h => hyB (h.symm ▸ hxB)
  have hUp : ({x} : Row) ∈ I.support x := mem_support.mpr ⟨hU,by simp⟩
  have hUN := support_subset_neighborhood (I := I) hxA hUp
  have hBN := support_subset_neighborhood (I := I) hxA hB
  have hBe : B ∈ (I.neighborhood A).erase {x} := Finset.mem_erase.mpr ⟨hBmono,hBN⟩
  have hcard : (((I.neighborhood A).erase {x}).erase B).card = I.degree x := by
    have h1 := Finset.card_erase_add_one hUN
    have h2 := Finset.card_erase_add_one hBe
    omega
  apply Finset.eq_of_subset_of_card_le
  · intro D hD
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,support_subset_neighborhood hyA hD⟩⟩
    · intro heq
      exact hyB (heq ▸ (mem_support.mp hD).2)
    · intro heq
      have hyD := (mem_support.mp hD).2
      rw [heq] at hyD
      exact hyx (by simpa using hyD)
  · rw [hcard]
    exact hmin.2 y ((hI A (mem_support.mp hA).1).2 hyA)

/-- The support constraint forces external-neighbor equality for every other
nonsingleton pivot row. -/
theorem homogeneous_private_external_eq {I : State} {A B C : Row} {x y : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hU : {x} ∈ I.rows)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x) (hC : C ∈ I.support x)
    (hBmono : B ≠ {x}) (hCmono : C ≠ {x}) (hCB : C ≠ B)
    (hyA : y ∈ A) (hyB : y ∉ B)
    (hNA : (I.neighborhood A).card = I.degree x + 2)
    (hNC : (I.neighborhood C).card = I.degree x + 2) :
    I.externalNeighbors x A = I.externalNeighbors x C := by
  have hs := homogeneous_private_support hI hmin hU hA hB hBmono hyA hyB hNA
  have hCy : C ∈ I.support y := by
    rw [hs]
    exact Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr
      ⟨hCmono,support_subset_neighborhood (mem_support.mp hA).2 hC⟩⟩
  have hsub : I.externalNeighbors x A ⊆ I.externalNeighbors x C := by
    intro D hD
    obtain ⟨hDN,hDP⟩ := mem_externalNeighbors.mp hD
    have hDneU : D ≠ {x} := by
      intro heq
      apply hDP
      rw [heq]
      exact mem_support.mpr ⟨hU,by simp⟩
    have hDneB : D ≠ B := fun heq => hDP (heq.symm ▸ hB)
    have hDy : D ∈ I.support y := by
      rw [hs]
      exact Finset.mem_erase.mpr ⟨hDneB,Finset.mem_erase.mpr ⟨hDneU,hDN⟩⟩
    exact mem_externalNeighbors.mpr ⟨mem_neighborhood.mpr
      ⟨(mem_support.mp hDy).1,fun hd => Finset.disjoint_left.mp hd
        (mem_support.mp hDy).2 (mem_support.mp hCy).2⟩,hDP⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [externalNeighbors_card (mem_support.mp hA).2,
    externalNeighbors_card (mem_support.mp hC).2,hNA,hNC]

/-- If two pivot rows' external sets both differ from a third's, no item can
separate the first two rows. Hence those rows are equal. -/
private theorem homogeneous_rows_eq_away_from_third {I : State} {A B D : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hU : {x} ∈ I.rows)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x) (hD : D ∈ I.support x)
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hDm : D ≠ {x})
    (hDA : D ≠ A) (hDB : D ≠ B)
    (hNA : (I.neighborhood A).card = I.degree x + 2)
    (hNB : (I.neighborhood B).card = I.degree x + 2)
    (hND : (I.neighborhood D).card = I.degree x + 2)
    (hEA : I.externalNeighbors x A ≠ I.externalNeighbors x D)
    (hEB : I.externalNeighbors x B ≠ I.externalNeighbors x D) : A = B := by
  apply Finset.Subset.antisymm
  · intro y hy
    by_contra hyn
    exact hEA (homogeneous_private_external_eq hI hmin hU hA hB hD hBm hDm hDB
      hy hyn hNA hND)
  · intro y hy
    by_contra hyn
    exact hEB (homogeneous_private_external_eq hI hmin hU hB hA hD hAm hDm hDA
      hy hyn hNB hND)

/-- At degree at least four, homogeneous two-external-neighbor rows all have
the same external set. -/
theorem homogeneous_external_eq {I : State} {A B : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hk : 4 ≤ I.degree x)
    (hU : {x} ∈ I.rows)
    (hshape : ∀ D ∈ I.support x, D ≠ {x} → (I.neighborhood D).card = I.degree x + 2)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x)
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) :
    I.externalNeighbors x A = I.externalNeighbors x B := by
  by_cases hab : A = B
  · rw [hab]
  have hsmall : ({{x},A,B} : Finset Row).card ≤ 3 := by
    have h1 := Finset.card_insert_le ({x} : Row) ({A,B} : Finset Row)
    have h2 := Finset.card_insert_le A ({B} : Finset Row)
    have h3 : ({B} : Finset Row).card = 1 := by simp
    omega
  have hlt : ({{x},A,B} : Finset Row).card < (I.support x).card := by
    change 4 ≤ (I.support x).card at hk
    omega
  obtain ⟨C,hC,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hCm : C ≠ {x} := by intro heq; apply hnot; simp [heq]
  have hCA : C ≠ A := by intro heq; apply hnot; simp [heq]
  have hCB : C ≠ B := by intro heq; apply hnot; simp [heq]
  by_contra heAB
  by_cases heCA : I.externalNeighbors x C = I.externalNeighbors x A
  · have heCB : I.externalNeighbors x C ≠ I.externalNeighbors x B := by
      rw [heCA]
      exact heAB
    have heq := homogeneous_rows_eq_away_from_third hI hmin hU hA hC hB
      hAm hCm hBm (Ne.symm hab) (Ne.symm hCB)
      (hshape A hA hAm) (hshape C hC hCm) (hshape B hB hBm) heAB heCB
    exact hCA heq.symm
  · have heBA : I.externalNeighbors x B ≠ I.externalNeighbors x A := Ne.symm heAB
    have heq := homogeneous_rows_eq_away_from_third hI hmin hU hB hC hA
      hBm hCm hAm hab (Ne.symm hCA)
      (hshape B hB hBm) (hshape C hC hCm) (hshape A hA hAm) heBA heCA
    exact hCB heq.symm

/-- Therefore at most one nonsingleton branch of the homogeneous degree-four
or degree-five exceptional pattern avoids an empty column. -/
theorem homogeneous_unique_nonfailed {I : State} {A B : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hk : 4 ≤ I.degree x)
    (hU : {x} ∈ I.rows)
    (hshape : ∀ D ∈ I.support x, D ≠ {x} → (I.neighborhood D).card = I.degree x + 2)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x)
    (hAm : A ≠ {x}) (hBm : B ≠ {x})
    (hgoodA : (I.reduce A).NoEmptyColumn) (hgoodB : (I.reduce B).NoEmptyColumn) : A = B := by
  have he := homogeneous_external_eq hI hmin hk hU hshape hA hB hAm hBm
  have hNA := Finset.union_sdiff_of_subset (support_subset_neighborhood (I := I) (mem_support.mp hA).2)
  have hNB := Finset.union_sdiff_of_subset (support_subset_neighborhood (I := I) (mem_support.mp hB).2)
  change I.support x ∪ I.externalNeighbors x A = I.neighborhood A at hNA
  change I.support x ∪ I.externalNeighbors x B = I.neighborhood B at hNB
  have hsame : I.neighborhood A = I.neighborhood B := by rw [← hNA,← hNB,he]
  exact unique_nonfailed_equal_neighborhood hI (mem_support.mp hA).1 (mem_support.mp hB).1
    hsame hgoodA hgoodB

/-- The private-item argument gives external inclusion without requiring the
target row to have only two external neighbors. -/
theorem private_external_subset {I : State} {A B C : Row} {x y : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hU : {x} ∈ I.rows)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x) (hC : C ∈ I.support x)
    (hBmono : B ≠ {x}) (hCmono : C ≠ {x}) (hCB : C ≠ B)
    (hyA : y ∈ A) (hyB : y ∉ B)
    (hNA : (I.neighborhood A).card = I.degree x + 2) :
    I.externalNeighbors x A ⊆ I.externalNeighbors x C := by
  have hs := homogeneous_private_support hI hmin hU hA hB hBmono hyA hyB hNA
  have hCy : C ∈ I.support y := by
    rw [hs]
    exact Finset.mem_erase.mpr ⟨hCB,Finset.mem_erase.mpr
      ⟨hCmono,support_subset_neighborhood (mem_support.mp hA).2 hC⟩⟩
  intro D hD
  obtain ⟨hDN,hDP⟩ := mem_externalNeighbors.mp hD
  have hDneU : D ≠ {x} := by
    intro heq
    apply hDP
    rw [heq]
    exact mem_support.mpr ⟨hU,by simp⟩
  have hDneB : D ≠ B := fun heq => hDP (heq.symm ▸ hB)
  have hDy : D ∈ I.support y := by
    rw [hs]
    exact Finset.mem_erase.mpr ⟨hDneB,Finset.mem_erase.mpr ⟨hDneU,hDN⟩⟩
  exact mem_externalNeighbors.mpr ⟨mem_neighborhood.mpr
    ⟨(mem_support.mp hDy).1,fun hd => Finset.disjoint_left.mp hd
      (mem_support.mp hDy).2 (mem_support.mp hCy).2⟩,hDP⟩

/-- The `(4,6,6,7)` case with distinct small-row external sets has a low-degree
singleton child, and both six-row children have a forced or empty column. -/
theorem four_six_six_seven_different {I : State} {A B C : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hdeg : I.degree x = 4)
    (hU : {x} ∈ I.rows) (hA : A ∈ I.support x) (hB : B ∈ I.support x)
    (hC : C ∈ I.support x)
    (hNA : (I.neighborhood A).card = 6) (hNB : (I.neighborhood B).card = 6)
    (hNC : (I.neighborhood C).card = 7)
    (hEne : I.externalNeighbors x A ≠ I.externalNeighbors x B) :
    (∃ y ∈ (I.reduce {x}).items, (I.reduce {x}).degree y ≤ 2) ∧
    (∃ y ∈ (I.reduce A).items, (I.reduce A).degree y ≤ 1) ∧
    (∃ y ∈ (I.reduce B).items, (I.reduce B).degree y ≤ 1) := by
  have hAr := (mem_support.mp hA).1
  have hBr := (mem_support.mp hB).1
  have hxA := (mem_support.mp hA).2
  have hxB := (mem_support.mp hB).2
  have hxC := (mem_support.mp hC).2
  have hEA : (I.externalNeighbors x A).card = 2 := by
    rw [externalNeighbors_card hxA,hNA,hdeg]
  have hEB : (I.externalNeighbors x B).card = 2 := by
    rw [externalNeighbors_card hxB,hNB,hdeg]
  have hEC : (I.externalNeighbors x C).card = 3 := by
    rw [externalNeighbors_card hxC,hNC,hdeg]
  have hAm : A ≠ {x} := by
    intro h
    rw [h,neighborhood_singleton] at hNA
    change I.degree x = 6 at hNA
    omega
  have hBm : B ≠ {x} := by
    intro h
    rw [h,neighborhood_singleton] at hNB
    change I.degree x = 6 at hNB
    omega
  have hCm : C ≠ {x} := by
    intro h
    rw [h,neighborhood_singleton] at hNC
    change I.degree x = 7 at hNC
    omega
  have hCA : C ≠ A := by intro h; rw [h] at hNC; omega
  have hCB : C ≠ B := by intro h; rw [h] at hNC; omega
  have hnotAB : ¬ A ⊆ B := by
    intro h
    have heq := Finset.eq_of_subset_of_card_le (neighborhood_mono (I := I) h) (by omega)
    exact hEne (congrArg (fun S : Finset Row => S \ I.support x) heq)
  have hnotBA : ¬ B ⊆ A := by
    intro h
    have heq := Finset.eq_of_subset_of_card_le (neighborhood_mono (I := I) h) (by omega)
    exact hEne (congrArg (fun S : Finset Row => S \ I.support x) heq.symm)
  obtain ⟨u,huA,huB⟩ := Finset.not_subset.mp hnotAB
  obtain ⟨v,hvB,hvA⟩ := Finset.not_subset.mp hnotBA
  have heAC := private_external_subset hI hmin hU hA hB hC hBm hCm hCB huA huB (by omega)
  have heBC := private_external_subset hI hmin hU hB hA hC hAm hCm hCA hvB hvA (by omega)
  have hdiffAB : (I.externalNeighbors x A \ I.externalNeighbors x B).card ≤ 1 := by
    have hs : I.externalNeighbors x A \ I.externalNeighbors x B ⊆
        I.externalNeighbors x C \ I.externalNeighbors x B := by
      intro D hD
      obtain ⟨hd,hnot⟩ := Finset.mem_sdiff.mp hD
      exact Finset.mem_sdiff.mpr ⟨heAC hd,hnot⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset heBC,hEC,hEB] at hc
    exact hc
  have hdiffBA : (I.externalNeighbors x B \ I.externalNeighbors x A).card ≤ 1 := by
    have hs : I.externalNeighbors x B \ I.externalNeighbors x A ⊆
        I.externalNeighbors x C \ I.externalNeighbors x A := by
      intro D hD
      obtain ⟨hd,hnot⟩ := Finset.mem_sdiff.mp hD
      exact Finset.mem_sdiff.mpr ⟨heBC hd,hnot⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset heAC,hEC,hEA] at hc
    exact hc
  refine ⟨?_,?_,?_⟩
  · have hux : u ≠ x := fun h => huB (h.symm ▸ hxB)
    exact ⟨u,singleton_child_low_column hI hAr huA hux (by omega)⟩
  · refine ⟨v,Finset.mem_sdiff.mpr ⟨(hI B hBr).2 hvB,hvA⟩,?_⟩
    exact (Finset.card_le_card (support_reduce_subset_external_difference hxA hvB)).trans hdiffBA
  · refine ⟨u,Finset.mem_sdiff.mpr ⟨(hI A hAr).2 huA,huB⟩,?_⟩
    exact (Finset.card_le_card (support_reduce_subset_external_difference hxB huA)).trans hdiffAB

/-- The equal-external-set alternative kills all but one of the two small
branches immediately. -/
theorem equal_externals_unique_nonfailed {I : State} {A B : Row} {x : ℕ}
    (hI : I.WellFormed) (hA : A ∈ I.support x) (hB : B ∈ I.support x)
    (he : I.externalNeighbors x A = I.externalNeighbors x B)
    (hgoodA : (I.reduce A).NoEmptyColumn) (hgoodB : (I.reduce B).NoEmptyColumn) : A = B := by
  have hNA := Finset.union_sdiff_of_subset (support_subset_neighborhood (I := I) (mem_support.mp hA).2)
  have hNB := Finset.union_sdiff_of_subset (support_subset_neighborhood (I := I) (mem_support.mp hB).2)
  change I.support x ∪ I.externalNeighbors x A = I.neighborhood A at hNA
  change I.support x ∪ I.externalNeighbors x B = I.neighborhood B at hNB
  have hsame : I.neighborhood A = I.neighborhood B := by rw [← hNA,← hNB,he]
  exact unique_nonfailed_equal_neighborhood hI (mem_support.mp hA).1 (mem_support.mp hB).1
    hsame hgoodA hgoodB

/-- Any forced choice following a six-row deletion gives seven deletions. -/
theorem forced_after_six_deletes_seven {I : State} {A D : Row} {y : ℕ}
    (hsix : (I.neighborhood A).card = 6)
    (hD : D ∈ (I.reduce A).support y) :
    ((I.reduce A).reduce D).rows.card + 7 ≤ I.rows.card := by
  have hlt := reduce_card_lt_of_mem_support hD
  have hp := reduce_card_add_neighborhood_card I A
  omega

end AlgorithmX.State
