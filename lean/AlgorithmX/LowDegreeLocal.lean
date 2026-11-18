import AlgorithmX.Neighborhood

/-!
# Concrete local bounds for degree-two pair components

The graph need not be represented here. A pair component is expressed directly
through column supports: every degree-two column touching the two rows has the
same support. Distinct columns then force all nonpivot items to have degree at
least three.
-/
namespace AlgorithmX.State

/-- The pivot has exactly these two rows, and no degree-two column touching
one of them connects to a third row. -/
def PairCondition (I : State) (x : ℕ) (B C : Row) : Prop :=
  I.support x = {B,C} ∧
  ∀ y ∈ B ∪ C, I.degree y = 2 → I.support y = I.support x

/-- Convert the graph-free pair condition into the numerical local hypothesis. -/
theorem pair_other_degree_ge_three {I : State} {x y : ℕ} {B C : Row}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hmin : I.Minimum x)
    (hp : I.PairCondition x B C) (hne : B ≠ C) (hy : y ∈ B ∪ C) (hyx : y ≠ x) :
    3 ≤ I.degree y := by
  have hB : B ∈ I.rows := (mem_support.mp (show B ∈ I.support x by rw [hp.1]; simp)).1
  have hC : C ∈ I.rows := (mem_support.mp (show C ∈ I.support x by rw [hp.1]; simp)).1
  have hyI : y ∈ I.items := by
    rcases Finset.mem_union.mp hy with hyB | hyC
    · exact (hI B hB).2 hyB
    · exact (hI C hC).2 hyC
  have htwo : I.degree x = 2 := by simp [degree,hp.1,hne]
  have hlo := hmin.2 y hyI
  have hnot : I.degree y ≠ 2 := by
    intro heq
    exact hyx (hcols y hyI x hmin.1 (hp.2 y hy heq))
  omega

private theorem exists_other_item {A : Row} {x : ℕ} (hx : x ∈ A) (hne : A ≠ {x}) :
    ∃ y ∈ A, y ≠ x := by
  by_contra h
  apply hne
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hx,?_⟩
  intro y hy
  by_contra hyx
  exact h ⟨y,hy,hyx⟩

/-- A nonsingleton row with all other items of degree at least three intersects
at least three available rows. -/
theorem nonsingleton_neighborhood_ge_three {I : State} {A : Row} {x : ℕ}
    (hx : x ∈ A) (hne : A ≠ {x})
    (hlarge : ∀ y ∈ A, y ≠ x → 3 ≤ I.degree y) :
    3 ≤ (I.neighborhood A).card := by
  obtain ⟨y,hy,hyx⟩ := exists_other_item hx hne
  exact (hlarge y hy hyx).trans (degree_le_neighborhood_card hy)

/-- If a row has at most three neighbors, every nonpivot item of degree at
least three occurs in all those neighbors. In particular the other pivot row
contains it. -/
theorem pair_subset_of_neighborhood_le_three {I : State} {A B : Row} {x : ℕ}
    (hxA : x ∈ A) (hxB : x ∈ B) (hBr : B ∈ I.rows)
    (hlarge : ∀ y ∈ A, y ≠ x → 3 ≤ I.degree y)
    (hcard : (I.neighborhood A).card ≤ 3) : A ⊆ B := by
  have hBN : B ∈ I.neighborhood A :=
    mem_neighborhood.mpr ⟨hBr, fun h => Finset.disjoint_left.mp h hxB hxA⟩
  intro y hyA
  by_cases hyx : y = x
  · simpa [hyx] using hxB
  have hsy : I.support y = I.neighborhood A :=
    Finset.eq_of_subset_of_card_le (support_subset_neighborhood hyA)
      (hcard.trans (hlarge y hyA hyx))
  exact (mem_support.mp (hsy.symm ▸ hBN)).2

/-- Neither row is a singleton: the sorted intersection counts are at least
`(3,4)`. No weighted-capacity assumptions are used. -/
theorem pair_nonsingleton_deletion_counts {I : State} {B C : Row} {x : ℕ}
    (hBr : B ∈ I.rows) (hCr : C ∈ I.rows) (hxB : x ∈ B) (hxC : x ∈ C)
    (hne : B ≠ C) (hBmono : B ≠ {x}) (hCmono : C ≠ {x})
    (hlarge : ∀ y ∈ B ∪ C, y ≠ x → 3 ≤ I.degree y) :
    (3 ≤ (I.neighborhood B).card ∧ 4 ≤ (I.neighborhood C).card) ∨
    (4 ≤ (I.neighborhood B).card ∧ 3 ≤ (I.neighborhood C).card) := by
  have hlB : ∀ y ∈ B, y ≠ x → 3 ≤ I.degree y :=
    fun y hy => hlarge y (Finset.mem_union_left C hy)
  have hlC : ∀ y ∈ C, y ≠ x → 3 ≤ I.degree y :=
    fun y hy => hlarge y (Finset.mem_union_right B hy)
  have hb := nonsingleton_neighborhood_ge_three hxB hBmono hlB
  have hc := nonsingleton_neighborhood_ge_three hxC hCmono hlC
  have hnot : ¬ ((I.neighborhood B).card ≤ 3 ∧ (I.neighborhood C).card ≤ 3) := by
    rintro ⟨hnb,hnc⟩
    apply hne
    exact Finset.Subset.antisymm
      (pair_subset_of_neighborhood_le_three hxB hxC hCr hlB hnb)
      (pair_subset_of_neighborhood_le_three hxC hxB hBr hlC hnc)
  omega

/-- With the pivot singleton present, the other row of a pair intersects
at least four rows. -/
theorem pair_singleton_other_ge_four {I : State} {V : Row} {x : ℕ}
    (hU : {x} ∈ I.rows) (hxV : x ∈ V) (hV : V ≠ {x})
    (hlarge : ∀ y ∈ V, y ≠ x → 3 ≤ I.degree y) :
    4 ≤ (I.neighborhood V).card := by
  have hnot : ¬ (I.neighborhood V).card ≤ 3 := by
    intro hc
    have hsub := pair_subset_of_neighborhood_le_three hxV
      (show x ∈ ({x} : Row) by simp) hU hlarge hc
    apply hV
    exact Finset.Subset.antisymm hsub (by simpa using hxV)
  omega

/-- The critical `(2,4)` pair consists of a singleton and a two-item row.
Its other item has degree exactly three. Distinct columns are essential here. -/
theorem pair_singleton_four_shape {I : State} {V : Row} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hU : {x} ∈ I.rows) (hVr : V ∈ I.rows) (hxV : x ∈ V) (hV : V ≠ {x})
    (hlarge : ∀ y ∈ V, y ≠ x → 3 ≤ I.degree y)
    (hfour : (I.neighborhood V).card = 4) :
    ∃ y, y ≠ x ∧ V = {x,y} ∧ I.degree y = 3 ∧
      I.support y = (I.neighborhood V).erase {x} := by
  have hUN : ({x} : Row) ∈ I.neighborhood V := mem_neighborhood.mpr
    ⟨hU, fun h => Finset.disjoint_left.mp h (by simp) hxV⟩
  have herase : ((I.neighborhood V).erase {x}).card = 3 := by
    have hc := Finset.card_erase_add_one hUN
    omega
  have hsupport : ∀ z ∈ V, z ≠ x → I.support z = (I.neighborhood V).erase {x} := by
    intro z hz hzx
    apply Finset.eq_of_subset_of_card_le
    · intro A hA
      apply Finset.mem_erase.mpr
      refine ⟨?_, support_subset_neighborhood hz hA⟩
      intro heq
      have hzA := (mem_support.mp hA).2
      rw [heq] at hzA
      exact hzx (by simpa using hzA)
    · change ((I.neighborhood V).erase {x}).card ≤ I.degree z
      rw [herase]
      exact hlarge z hz hzx
  obtain ⟨y,hy,hyx⟩ := exists_other_item hxV hV
  have hsy := hsupport y hy hyx
  refine ⟨y,hyx,?_,?_,hsy⟩
  · apply Finset.Subset.antisymm
    · intro z hz
      by_cases hzx : z = x
      · simp [hzx]
      have hzy := hcols z ((hI V hVr).2 hz) y ((hI V hVr).2 hy)
        ((hsupport z hz hzx).trans hsy.symm)
      simp [hzy]
    · intro z hz
      rcases Finset.mem_insert.mp hz with hzx | hzy
      · simpa [hzx] using hxV
      · have hzy' : z = y := by simpa using hzy
        simpa [hzy'] using hy
  · change (I.support y).card = 3
    rw [hsy,herase]

end AlgorithmX.State
