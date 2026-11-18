import AlgorithmX.Neighborhood
import AlgorithmX.SmallRows

/-!
# Concrete higher-degree local reductions

These finite-set lemmas expose low-degree columns and forced choices in the
exceptional `(3,5,6)` neighborhood pattern. They are independent of any assumed
phase-capacity inequality.
-/
namespace AlgorithmX.State

/-- Neighbors outside the chosen pivot's support. -/
def externalNeighbors (I : State) (x : ℕ) (A : Row) : Finset Row :=
  I.neighborhood A \ I.support x

@[simp] theorem mem_externalNeighbors {I : State} {x : ℕ} {A B : Row} :
    B ∈ I.externalNeighbors x A ↔ B ∈ I.neighborhood A ∧ B ∉ I.support x := by
  simp [externalNeighbors]

theorem externalNeighbors_card {I : State} {A : Row} {x : ℕ} (hx : x ∈ A) :
    (I.externalNeighbors x A).card = (I.neighborhood A).card - I.degree x := by
  exact Finset.card_sdiff_of_subset (support_subset_neighborhood hx)

theorem neighborhood_mono {I : State} {A B : Row} (hAB : A ⊆ B) :
    I.neighborhood A ⊆ I.neighborhood B := by
  intro D hD
  obtain ⟨hD,hdis⟩ := mem_neighborhood.mp hD
  exact mem_neighborhood.mpr ⟨hD, fun h => hdis (h.mono_right hAB)⟩

theorem externalNeighbors_mono {I : State} {A B : Row} {x : ℕ} (hAB : A ⊆ B) :
    I.externalNeighbors x A ⊆ I.externalNeighbors x B := by
  intro D hD
  obtain ⟨hD,hnot⟩ := mem_externalNeighbors.mp hD
  exact mem_externalNeighbors.mpr ⟨neighborhood_mono hAB hD,hnot⟩

/-- Selecting any pivot row deletes every row of the pivot support. -/
theorem support_reduced_disjoint_pivot {I : State} {A D : Row} {x : ℕ}
    (hxA : x ∈ A) (hD : D ∈ (I.reduce A).rows) : D ∉ I.support x := by
  intro hDs
  exact Finset.disjoint_left.mp (mem_reduce_rows.mp hD).2 (mem_support.mp hDs).2 hxA

/-- After a pivot choice, a surviving column in a pivot row is supported only
by that row's external neighbors. -/
theorem support_reduce_subset_external {I : State} {A B : Row} {x y : ℕ}
    (hxA : x ∈ A) (hyB : y ∈ B) :
    (I.reduce A).support y ⊆ I.externalNeighbors x B := by
  intro D hD
  obtain ⟨hDr,hyD⟩ := mem_support.mp hD
  refine mem_externalNeighbors.mpr ⟨?_, support_reduced_disjoint_pivot hxA hDr⟩
  exact mem_neighborhood.mpr ⟨(mem_reduce_rows.mp hDr).1,
    fun h => Finset.disjoint_left.mp h hyD hyB⟩

/-- A remaining support also avoids every neighbor deleted by the chosen row. -/
theorem support_reduce_subset_external_difference {I : State} {A B : Row} {x y : ℕ}
    (hxA : x ∈ A) (hyB : y ∈ B) :
    (I.reduce A).support y ⊆ I.externalNeighbors x B \ I.externalNeighbors x A := by
  intro D hD
  refine Finset.mem_sdiff.mpr ⟨support_reduce_subset_external hxA hyB hD, ?_⟩
  intro hDE
  have hd := (mem_reduce_rows.mp (mem_support.mp hD).1).2
  exact (mem_neighborhood.mp (mem_externalNeighbors.mp hDE).1).2 hd

/-- Every nonpivot item of a row with two external neighbors becomes low-degree
after the pivot singleton is selected. -/
theorem singleton_child_low_column {I : State} {A : Row} {x y : ℕ}
    (hI : I.WellFormed) (hA : A ∈ I.rows) (hyA : y ∈ A) (hyx : y ≠ x)
    (hE : (I.externalNeighbors x A).card ≤ 2) :
    y ∈ (I.reduce {x}).items ∧ (I.reduce {x}).degree y ≤ 2 := by
  refine ⟨Finset.mem_sdiff.mpr ⟨(hI A hA).2 hyA, by simpa using hyx⟩, ?_⟩
  exact (Finset.card_le_card (support_reduce_subset_external (by simp) hyA)).trans hE

/-- A private item of a small non-singleton row remains uncovered and low-degree
when the other pivot row is selected. -/
theorem noninclusion_child_low_column {I : State} {A B : Row} {x y : ℕ}
    (hI : I.WellFormed) (hA : A ∈ I.rows) (hxB : x ∈ B)
    (hyA : y ∈ A) (hyB : y ∉ B) (hE : (I.externalNeighbors x A).card ≤ 2) :
    y ∈ (I.reduce B).items ∧ (I.reduce B).degree y ≤ 2 := by
  refine ⟨Finset.mem_sdiff.mpr ⟨(hI A hA).2 hyA,hyB⟩, ?_⟩
  exact (Finset.card_le_card (support_reduce_subset_external hxB hyA)).trans hE

/-- In the inclusion case `(3,5,6)`, a private item of the larger row becomes
empty or forced after the smaller row is selected. -/
theorem inclusion_child_forced_or_empty {I : State} {A B : Row} {x y : ℕ}
    (hI : I.WellFormed) (hB : B ∈ I.rows) (hxA : x ∈ A)
    (hAB : A ⊆ B) (hyB : y ∈ B) (hyA : y ∉ A)
    (hEA : (I.externalNeighbors x A).card = 2)
    (hEB : (I.externalNeighbors x B).card = 3) :
    y ∈ (I.reduce A).items ∧ (I.reduce A).degree y ≤ 1 := by
  refine ⟨Finset.mem_sdiff.mpr ⟨(hI B hB).2 hyB,hyA⟩, ?_⟩
  have hc : (I.externalNeighbors x B \ I.externalNeighbors x A).card = 1 := by
    rw [Finset.card_sdiff_of_subset (externalNeighbors_mono hAB),hEA,hEB]
  exact (Finset.card_le_card (support_reduce_subset_external_difference hxA hyB)).trans
    (by omega)

/-- Any forced choice after a five-row deletion removes at least six rows in total. -/
theorem forced_after_five_deletes_six {I : State} {A D : Row} {y : ℕ}
    (hfive : (I.neighborhood A).card = 5)
    (hD : D ∈ (I.reduce A).support y) :
    ((I.reduce A).reduce D).rows.card + 6 ≤ I.rows.card := by
  have hlt := reduce_card_lt_of_mem_support hD
  have hp := reduce_card_add_neighborhood_card I A
  omega

@[simp] theorem neighborhood_singleton (I : State) (x : ℕ) :
    I.neighborhood {x} = I.support x := by
  ext D
  simp [neighborhood,support]

/-- The two-case structural conclusion for the exact `(3,5,6)` vector. In
both cases the singleton child has an uncovered column of degree at most two.
Inclusion makes the five-deletion child forced or empty; noninclusion makes the
six-deletion child low-degree. -/
theorem near_three_cases {I : State} {A B : Row} {x : ℕ}
    (hI : I.WellFormed) (hdeg : I.degree x = 3)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x)
    (hfive : (I.neighborhood A).card = 5)
    (hsix : (I.neighborhood B).card = 6) :
    (∃ y ∈ (I.reduce {x}).items, (I.reduce {x}).degree y ≤ 2) ∧
    ((A ⊆ B ∧ ∃ y ∈ (I.reduce A).items, (I.reduce A).degree y ≤ 1) ∨
     (¬ A ⊆ B ∧ ∃ y ∈ (I.reduce B).items, (I.reduce B).degree y ≤ 2)) := by
  obtain ⟨hAr,hxA⟩ := mem_support.mp hA
  obtain ⟨hBr,hxB⟩ := mem_support.mp hB
  have hEA : (I.externalNeighbors x A).card = 2 := by
    rw [externalNeighbors_card hxA,hfive,hdeg]
  have hEB : (I.externalNeighbors x B).card = 3 := by
    rw [externalNeighbors_card hxB,hsix,hdeg]
  have hmono : A ≠ {x} := by
    intro heq
    rw [heq,neighborhood_singleton] at hfive
    change I.degree x = 5 at hfive
    omega
  have hABne : A ≠ B := by intro heq; rw [heq] at hfive; omega
  constructor
  · have hnot : ¬ A ⊆ {x} := by
      intro hsub
      exact hmono (Finset.Subset.antisymm hsub (by simpa using hxA))
    obtain ⟨y,hy,hyx⟩ := Finset.not_subset.mp hnot
    have hyx' : y ≠ x := by simpa using hyx
    exact ⟨y,singleton_child_low_column hI hAr hy hyx' (by omega)⟩
  · by_cases hAB : A ⊆ B
    · left
      refine ⟨hAB,?_⟩
      have hnot : ¬ B ⊆ A := fun h => hABne (Finset.Subset.antisymm hAB h)
      obtain ⟨y,hyB,hyA⟩ := Finset.not_subset.mp hnot
      exact ⟨y,inclusion_child_forced_or_empty hI hBr hxA hAB hyB hyA hEA hEB⟩
    · right
      refine ⟨hAB,?_⟩
      obtain ⟨y,hyA,hyB⟩ := Finset.not_subset.mp hAB
      exact ⟨y,noninclusion_child_low_column hI hAr hxB hyA hyB (by omega)⟩

/-- A private nonpivot item in a degree-three pivot row with two external
neighbors has its entire support forced by cardinality. -/
theorem private_triple_item_support {I : State} {A B : Row} {x y : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hdeg : I.degree x = 3)
    (hs : I.support x = {{x},A,B}) (hA : A ∈ I.rows)
    (hyA : y ∈ A) (hyB : y ∉ B) (hyx : y ≠ x)
    (hEA : (I.externalNeighbors x A).card = 2) :
    I.support y = insert A (I.externalNeighbors x A) := by
  have hAp : A ∈ I.support x := by rw [hs]; simp
  have hnotA : A ∉ I.externalNeighbors x A := fun h => (mem_externalNeighbors.mp h).2 hAp
  have hsub : I.support y ⊆ insert A (I.externalNeighbors x A) := by
    intro D hD
    by_cases hDP : D ∈ I.support x
    · rw [hs] at hDP
      rcases Finset.mem_insert.mp hDP with hDU | hDAB
      · have hyD := (mem_support.mp hD).2
        rw [hDU] at hyD
        exact False.elim (hyx (by simpa using hyD))
      · rcases Finset.mem_insert.mp hDAB with hDA | hDB
        · exact Finset.mem_insert.mpr (Or.inl hDA)
        · have hDB' : D = B := by simpa using hDB
          exact False.elim (hyB (hDB' ▸ (mem_support.mp hD).2))
    · exact Finset.mem_insert.mpr (Or.inr (mem_externalNeighbors.mpr
        ⟨support_subset_neighborhood hyA hD,hDP⟩))
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_insert_of_notMem hnotA,hEA]
  have h := hmin.2 y ((hI A hA).2 hyA)
  change I.degree x ≤ (I.support y).card at h
  omega

/-- Disjoint external neighbors prevent the two nonsingleton pivot rows from
sharing a nonpivot item. -/
theorem disjoint_externals_private_item {I : State} {A B : Row} {x y : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hdeg : I.degree x = 3)
    (hU : {x} ∈ I.rows) (hA : A ∈ I.rows)
    (hdis : Disjoint (I.externalNeighbors x A) (I.externalNeighbors x B))
    (hyA : y ∈ A) (hyx : y ≠ x) : y ∉ B := by
  intro hyB
  have hsub : I.support y ⊆ (I.support x).erase {x} := by
    intro D hD
    refine Finset.mem_erase.mpr ⟨?_,?_⟩
    · intro heq
      have hyD := (mem_support.mp hD).2
      rw [heq] at hyD
      exact hyx (by simpa using hyD)
    · by_contra hDP
      have hDA : D ∈ I.externalNeighbors x A :=
        mem_externalNeighbors.mpr ⟨support_subset_neighborhood hyA hD,hDP⟩
      have hDB : D ∈ I.externalNeighbors x B :=
        mem_externalNeighbors.mpr ⟨support_subset_neighborhood hyB hD,hDP⟩
      exact Finset.disjoint_left.mp hdis hDA hDB
  have hUp : ({x} : Row) ∈ I.support x := mem_support.mpr ⟨hU,by simp⟩
  have hc := Finset.card_erase_add_one hUp
  have hle := Finset.card_le_card hsub
  have hlo := hmin.2 y ((hI A hA).2 hyA)
  change (I.support x).card = 3 at hdeg
  change (I.support x).card ≤ (I.support y).card at hlo
  omega

/-- The disjoint-external `(3,5,5)` case forces each nonsingleton pivot row
to be a dimer, after duplicate columns have been identified. -/
theorem disjoint_externals_row_shape {I : State} {A B : Row} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hmin : I.Minimum x) (hdeg : I.degree x = 3)
    (hs : I.support x = {{x},A,B}) (hne : A ≠ {x})
    (hEA : (I.externalNeighbors x A).card = 2)
    (hdis : Disjoint (I.externalNeighbors x A) (I.externalNeighbors x B)) :
    ∃ y, y ≠ x ∧ A = {x,y} ∧ I.degree y = 3 := by
  have hAp : A ∈ I.support x := by rw [hs]; simp
  obtain ⟨hAr,hxA⟩ := mem_support.mp hAp
  have hUp : ({x} : Row) ∈ I.support x := by rw [hs]; simp
  have hU := (mem_support.mp hUp).1
  have hnot : ¬ A ⊆ {x} := fun h => hne (Finset.Subset.antisymm h (by simpa using hxA))
  obtain ⟨y,hy,hyx⟩ := Finset.not_subset.mp hnot
  have hyx' : y ≠ x := by simpa using hyx
  have hyB := disjoint_externals_private_item hI hmin hdeg hU hAr hdis hy hyx'
  have hsy := private_triple_item_support hI hmin hdeg hs hAr hy hyB hyx' hEA
  refine ⟨y,hyx',?_,?_⟩
  · apply Finset.Subset.antisymm
    · intro z hz
      by_cases hzx : z = x
      · simp [hzx]
      have hzB := disjoint_externals_private_item hI hmin hdeg hU hAr hdis hz hzx
      have hsz := private_triple_item_support hI hmin hdeg hs hAr hz hzB hzx hEA
      have hzy := hcols z ((hI A hAr).2 hz) y ((hI A hAr).2 hy) (hsz.trans hsy.symm)
      simp [hzy]
    · intro z hz
      rcases Finset.mem_insert.mp hz with hzx | hzy
      · simpa [hzx] using hxA
      · have hzy' : z = y := by simpa using hzy
        simpa [hzy'] using hy
  · change (I.support y).card = 3
    rw [hsy,Finset.card_insert_of_notMem (show A ∉ I.externalNeighbors x A from
      fun h => (mem_externalNeighbors.mp h).2 hAp),hEA]

/-- Two two-element external sets with a common row differ in at most one row. -/
theorem external_difference_le_one {E F : Finset Row} (hE : E.card = 2)
    (hinter : ¬ Disjoint E F) : (E \ F).card ≤ 1 := by
  obtain ⟨D,hDE,hDF⟩ := Finset.not_disjoint_iff.mp hinter
  have hpos : 0 < (E ∩ F).card := Finset.card_pos.mpr
    ⟨D,Finset.mem_inter.mpr ⟨hDE,hDF⟩⟩
  have hc := Finset.card_sdiff_add_card_inter E F
  omega

/-- In the overlapping, unequal-external `(3,5,5)` case, the singleton child
is low-degree and each five-row child is forced or empty. -/
theorem five_five_overlap {I : State} {A B : Row} {x : ℕ}
    (hI : I.WellFormed) (hdeg : I.degree x = 3)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x)
    (hNA : (I.neighborhood A).card = 5) (hNB : (I.neighborhood B).card = 5)
    (hEne : I.externalNeighbors x A ≠ I.externalNeighbors x B)
    (hinter : ¬ Disjoint (I.externalNeighbors x A) (I.externalNeighbors x B)) :
    (∃ y ∈ (I.reduce {x}).items, (I.reduce {x}).degree y ≤ 2) ∧
    (∃ y ∈ (I.reduce A).items, (I.reduce A).degree y ≤ 1) ∧
    (∃ y ∈ (I.reduce B).items, (I.reduce B).degree y ≤ 1) := by
  have hAr := (mem_support.mp hA).1
  have hBr := (mem_support.mp hB).1
  have hxA := (mem_support.mp hA).2
  have hxB := (mem_support.mp hB).2
  have hEA : (I.externalNeighbors x A).card = 2 := by rw [externalNeighbors_card hxA,hNA,hdeg]
  have hEB : (I.externalNeighbors x B).card = 2 := by rw [externalNeighbors_card hxB,hNB,hdeg]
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
  have hdAB := external_difference_le_one hEA hinter
  have hdBA := external_difference_le_one hEB (fun h => hinter h.symm)
  refine ⟨?_,?_,?_⟩
  · have hux : u ≠ x := fun h => huB (h.symm ▸ hxB)
    exact ⟨u,singleton_child_low_column hI hAr huA hux (by omega)⟩
  · refine ⟨v,Finset.mem_sdiff.mpr ⟨(hI B hBr).2 hvB,hvA⟩,?_⟩
    exact (Finset.card_le_card (support_reduce_subset_external_difference hxA hvB)).trans hdBA
  · refine ⟨u,Finset.mem_sdiff.mpr ⟨(hI A hAr).2 huA,huB⟩,?_⟩
    exact (Finset.card_le_card (support_reduce_subset_external_difference hxB huA)).trans hdAB

end AlgorithmX.State
