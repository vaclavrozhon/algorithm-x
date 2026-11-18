import AlgorithmX.Neighborhood

/-!
# Small neighborhoods at a minimum pivot

A small pivot row has exactly one neighbor outside the pivot support. The
lemmas here derive that representation, then prove the support constraint
behind the nonnested branching case.
-/
namespace AlgorithmX.State

/-- A row whose neighborhood has size `degree x + 1` has a unique external
neighbor. The conclusion is a representation, derived from the cardinality. -/
theorem small_neighborhood {I : State} {A : Row} {x : ℕ}
    (hA : A ∈ I.support x)
    (hcard : (I.neighborhood A).card = I.degree x + 1) :
    ∃ B, B ∉ I.support x ∧ I.neighborhood A = insert B (I.support x) := by
  have hsub := support_subset_neighborhood (I := I) (mem_support.mp hA).2
  have hc : (I.neighborhood A \ I.support x).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    simp [degree]
  obtain ⟨B,hB⟩ := Finset.card_eq_one.mp hc
  have hbmem : B ∈ I.neighborhood A \ I.support x := by rw [hB]; simp
  refine ⟨B, (Finset.mem_sdiff.mp hbmem).2, ?_⟩
  have heq := Finset.sdiff_union_of_subset hsub
  rw [hB] at heq
  simpa using heq.symm

/-- Every external neighbor of a small row is the one in its representation. -/
theorem small_external_unique {I : State} {A B E : Row} {x : ℕ}
    (hN : I.neighborhood A = insert E (I.support x))
    (hB : B ∈ I.neighborhood A) (hb : B ∉ I.support x) : B = E := by
  rw [hN] at hB
  exact (Finset.mem_insert.mp hB).resolve_right hb

/-- Suppose a small row `A` meets its external neighbor `B` at item `y`.
If a pivot row `C` is disjoint from `B`, the minimum-degree condition forces
`y` into every other pivot row. This is an exact support equality. -/
theorem small_item_support_of_missing_neighbor {I : State} {A B C : Row}
    {x y : ℕ} (hI : I.WellFormed) (hmin : I.Minimum x)
    (hA : A ∈ I.support x) (hB : B ∉ I.support x)
    (hN : I.neighborhood A = insert B (I.support x))
    (hC : C ∈ I.support x) (hCB : Disjoint C B)
    (hyA : y ∈ A) (hyB : y ∈ B) :
    I.support y = insert B ((I.support x).erase C) := by
  have hyC : y ∉ C := fun h => Finset.disjoint_left.mp hCB h hyB
  have hsub : I.support y ⊆ insert B ((I.support x).erase C) := by
    intro D hD
    have hm := support_subset_neighborhood (I := I) hyA hD
    rw [hN] at hm
    rcases Finset.mem_insert.mp hm with hDB | hDP
    · exact Finset.mem_insert.mpr (Or.inl hDB)
    · apply Finset.mem_insert.mpr
      right
      refine Finset.mem_erase.mpr ⟨?_,hDP⟩
      intro hDC
      subst D
      exact hyC (mem_support.mp hD).2
  apply Finset.eq_of_subset_of_card_le hsub
  have hBC : B ∉ (I.support x).erase C := fun h => hB (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hBC]
  have hCard := Finset.card_erase_add_one hC
  have hdeg := hmin.2 y ((hI A (mem_support.mp hA).1).2 hyA)
  change ((I.support x).erase C).card + 1 ≤ (I.support y).card
  change (I.support x).card ≤ (I.support y).card at hdeg
  omega

/-- Different external neighbors force the corresponding small rows to be disjoint
from the other's external neighbor. -/
theorem disjoint_of_different_small_externals {I : State} {A B C D : Row} {x : ℕ}
    (hNA : I.neighborhood A = insert B (I.support x))
    (hNC : I.neighborhood C = insert D (I.support x))
    (hB : B ∉ I.support x) (hne : B ≠ D) : Disjoint C B := by
  have hBN : B ∈ I.neighborhood A := by rw [hNA]; simp
  have hBr := (mem_neighborhood.mp hBN).1
  by_contra hdis
  have hBC : B ∈ I.neighborhood C := mem_neighborhood.mpr
    ⟨hBr, fun h => hdis h.symm⟩
  exact hne (small_external_unique hNC hBC hB)

/-- For two small rows with different external neighbors, the external neighbor
of either one meets every other pivot row except the other small row. -/
theorem small_external_meets_all_other_pivots {I : State} {A B C D E : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x)
    (hA : A ∈ I.support x) (hC : C ∈ I.support x) (hE : E ∈ I.support x)
    (hB : B ∉ I.support x) (hne : B ≠ D) (hEC : E ≠ C)
    (hNA : I.neighborhood A = insert B (I.support x))
    (hNC : I.neighborhood C = insert D (I.support x)) :
    B ∈ I.neighborhood E := by
  have hBN : B ∈ I.neighborhood A := by rw [hNA]; simp
  obtain ⟨hBr,hdis⟩ := mem_neighborhood.mp hBN
  obtain ⟨y,hyB,hyA⟩ := Finset.not_disjoint_iff.mp hdis
  have hCB := disjoint_of_different_small_externals hNA hNC hB hne
  have hsy := small_item_support_of_missing_neighbor hI hmin hA hB hNA hC hCB hyA hyB
  have hyE : y ∈ E := by
    apply (mem_support.mp (show E ∈ I.support y from ?_)).2
    rw [hsy]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hEC,hE⟩))
  exact mem_neighborhood.mpr ⟨hBr, fun h => Finset.disjoint_left.mp h hyB hyE⟩

/-- Three distinct small pivot rows cannot have two different external neighbors.
This is the common-neighbor structural step in the nonnested case. -/
theorem three_small_common_external {I : State} {A B C D E F : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x)
    (hA : A ∈ I.support x) (hC : C ∈ I.support x) (hE : E ∈ I.support x)
    (hB : B ∉ I.support x) (hD : D ∉ I.support x)
    (hEA : E ≠ A) (hEC : E ≠ C)
    (hNA : I.neighborhood A = insert B (I.support x))
    (hNC : I.neighborhood C = insert D (I.support x))
    (hNE : I.neighborhood E = insert F (I.support x)) : B = D := by
  by_contra hne
  have hBE := small_external_meets_all_other_pivots hI hmin hA hC hE hB hne hEC hNA hNC
  have hDE := small_external_meets_all_other_pivots hI hmin hC hA hE hD (Ne.symm hne) hEA hNC hNA
  have hBF := small_external_unique hNE hBE hB
  have hDF := small_external_unique hNE hDE hD
  exact hne (hBF.trans hDF.symm)

/-- Small rows at the chosen column, represented concretely as a finite set. -/
def smallRows (I : State) (x : ℕ) : Finset Row :=
  (I.support x).filter fun A => (I.neighborhood A).card = I.degree x + 1

@[simp] theorem mem_smallRows {I : State} {x : ℕ} {A : Row} :
    A ∈ I.smallRows x ↔ A ∈ I.support x ∧
      (I.neighborhood A).card = I.degree x + 1 := by
  simp [smallRows]

/-- If there are at least three small rows, they all have the same neighborhood. -/
theorem smallRows_neighborhood_eq_of_three {I : State} {A C : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hthree : 3 ≤ (I.smallRows x).card)
    (hA : A ∈ I.smallRows x) (hC : C ∈ I.smallRows x) :
    I.neighborhood A = I.neighborhood C := by
  have hex : ∃ E ∈ I.smallRows x, E ≠ A ∧ E ≠ C := by
    by_contra hnot
    have hsub : I.smallRows x ⊆ {A,C} := by
      intro E hE
      by_cases hea : E = A
      · simp [hea]
      by_cases hec : E = C
      · simp [hec]
      exact False.elim (hnot ⟨E,hE,hea,hec⟩)
    have hcard := Finset.card_le_card hsub
    have hpair : ({A,C} : Finset Row).card ≤ 2 := by
      by_cases hac : A = C
      · simp [hac]
      · simp [hac]
    omega
  obtain ⟨E,hE,hea,hec⟩ := hex
  obtain ⟨ha,hca⟩ := mem_smallRows.mp hA
  obtain ⟨hc,hcc⟩ := mem_smallRows.mp hC
  obtain ⟨he,hce⟩ := mem_smallRows.mp hE
  obtain ⟨B,hb,hna⟩ := small_neighborhood ha hca
  obtain ⟨D,hd,hnc⟩ := small_neighborhood hc hcc
  obtain ⟨F,hf,hne⟩ := small_neighborhood he hce
  have hbd := three_small_common_external hI hmin ha hc he hb hd hea hec hna hnc hne
  rw [hna,hnc,hbd]

/-- Consequently at most one of three or more small branches avoids an immediate
empty column. Successful children are included in `NoEmptyColumn`. -/
theorem smallRows_unique_nonfailed_of_three {I : State} {A C : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x) (hthree : 3 ≤ (I.smallRows x).card)
    (hA : A ∈ I.smallRows x) (hC : C ∈ I.smallRows x)
    (hgoodA : (I.reduce A).NoEmptyColumn) (hgoodC : (I.reduce C).NoEmptyColumn) : A = C := by
  apply unique_nonfailed_equal_neighborhood hI
    (mem_support.mp (mem_smallRows.mp hA).1).1
    (mem_support.mp (mem_smallRows.mp hC).1).1
    (smallRows_neighborhood_eq_of_three hI hmin hthree hA hC) hgoodA hgoodC

/-- With different external neighbors, choosing the first small pivot row
forces the external neighbor of the second. This is a concrete degree-one
column in the reduced state, and selecting it removes at least `degree x + 2`
rows in total. -/
theorem forced_after_different_small_externals {I : State} {A B C D : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x)
    (hA : A ∈ I.support x) (hC : C ∈ I.support x)
    (hB : B ∉ I.support x) (hD : D ∉ I.support x) (hne : B ≠ D)
    (hNA : I.neighborhood A = insert B (I.support x))
    (hNC : I.neighborhood C = insert D (I.support x)) :
    ∃ y, y ∈ (I.reduce A).items ∧ (I.reduce A).support y = {D} ∧
      ((I.reduce A).reduce D).rows.card + (I.degree x + 2) ≤ I.rows.card := by
  have hDN : D ∈ I.neighborhood C := by rw [hNC]; simp
  obtain ⟨hDr,hdis⟩ := mem_neighborhood.mp hDN
  obtain ⟨y,hyD,hyC⟩ := Finset.not_disjoint_iff.mp hdis
  have hAD := disjoint_of_different_small_externals hNC hNA hD (Ne.symm hne)
  have hsy := small_item_support_of_missing_neighbor hI hmin hC hD hNC hA hAD hyC hyD
  have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hAD h hyD
  have hDA : D ∈ (I.reduce A).rows := mem_reduce_rows.mpr ⟨hDr,hAD.symm⟩
  have hforce : (I.reduce A).support y = {D} := by
    ext E
    constructor
    · intro hE
      obtain ⟨hEr,hyE⟩ := mem_support.mp hE
      obtain ⟨hEr,hEA⟩ := mem_reduce_rows.mp hEr
      have hEy : E ∈ I.support y := mem_support.mpr ⟨hEr,hyE⟩
      rw [hsy] at hEy
      rcases Finset.mem_insert.mp hEy with hED | hEP
      · simpa using hED
      · have hxE := (mem_support.mp (Finset.mem_of_mem_erase hEP)).2
        exact False.elim (Finset.disjoint_left.mp hEA hxE (mem_support.mp hA).2)
    · intro hE
      have hED : E = D := by simpa using hE
      subst E
      exact mem_support.mpr ⟨hDA,hyD⟩
  refine ⟨y, Finset.mem_sdiff.mpr ⟨(hI C (mem_support.mp hC).1).2 hyC,hyA⟩,
    hforce, ?_⟩
  have hlt := reduce_card_lt hDA (show D.Nonempty from ⟨y,hyD⟩)
  have hc := reduce_card_add_neighborhood_card I A
  rw [hNA, Finset.card_insert_of_notMem hB] at hc
  change (I.reduce A).rows.card + (I.degree x + 1) = I.rows.card at hc
  omega

/-- A branch deletes at least `k + 2` rows, either immediately or after a
specific forced choice in its child. This is a concrete state property. -/
def GainsTwo (I : State) (A : Row) (k : ℕ) : Prop :=
  (I.reduce A).rows.card + (k + 2) ≤ I.rows.card ∨
  ∃ y D, y ∈ (I.reduce A).items ∧ (I.reduce A).support y = {D} ∧
    ((I.reduce A).reduce D).rows.card + (k + 2) ≤ I.rows.card

/-- In the nonnested case, at most one nonfailed branch lacks the improved
`k + 2` deletion bound. This is the concrete combinatorial content of the
vector `(k+1,k+2,...,k+2)`, with forced choices exhibited explicitly. -/
theorem q0_unique_exception {I : State} {A C : Row} {x : ℕ}
    (hI : I.WellFormed) (hmin : I.Minimum x)
    (hA : A ∈ I.support x) (hC : C ∈ I.support x)
    (hloA : I.degree x + 1 ≤ (I.neighborhood A).card)
    (hloC : I.degree x + 1 ≤ (I.neighborhood C).card)
    (hgoodA : (I.reduce A).NoEmptyColumn) (hgoodC : (I.reduce C).NoEmptyColumn)
    (hnotA : ¬ I.GainsTwo A (I.degree x))
    (hnotC : ¬ I.GainsTwo C (I.degree x)) : A = C := by
  have hca : (I.neighborhood A).card = I.degree x + 1 := by
    have hc := reduce_card_add_neighborhood_card I A
    have hn : ¬ ((I.reduce A).rows.card + (I.degree x + 2) ≤ I.rows.card) :=
      fun h => hnotA (Or.inl h)
    omega
  have hcc : (I.neighborhood C).card = I.degree x + 1 := by
    have hc := reduce_card_add_neighborhood_card I C
    have hn : ¬ ((I.reduce C).rows.card + (I.degree x + 2) ≤ I.rows.card) :=
      fun h => hnotC (Or.inl h)
    omega
  obtain ⟨B,hb,hna⟩ := small_neighborhood hA hca
  obtain ⟨D,hd,hnc⟩ := small_neighborhood hC hcc
  by_cases hbd : B = D
  · have hsame : I.neighborhood A = I.neighborhood C := by rw [hna,hnc,hbd]
    exact unique_nonfailed_equal_neighborhood hI (mem_support.mp hA).1
      (mem_support.mp hC).1 hsame hgoodA hgoodC
  · obtain ⟨y,hy,hforce,hcount⟩ :=
      forced_after_different_small_externals hI hmin hA hC hb hd hbd hna hnc
    exact False.elim (hnotA (Or.inr ⟨y,D,hy,hforce,hcount⟩))

/-- If the minimum pivot has no singleton option, all its branches initially
remove at least `k+1` rows. This derives the nonnested hypothesis from the
actual row family and distinct columns. -/
theorem no_singleton_neighborhood_lower {I : State} {A : Row} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hmin : I.Minimum x)
    (hno : {x} ∉ I.rows) (hA : A ∈ I.support x) :
    I.degree x + 1 ≤ (I.neighborhood A).card := by
  have hbase := degree_le_neighborhood_card (I := I) (mem_support.mp hA).2
  have hne : (I.neighborhood A).card ≠ I.degree x := by
    intro heq
    have hs := singleton_of_minimum_neighborhood hI hcols hmin hA heq
    apply hno
    rw [← hs]
    exact (mem_support.mp hA).1
  omega

/-- Complete nonnested combinatorial uniqueness, directly from the absence
of the pivot singleton and distinct columns. -/
theorem no_singleton_unique_exception {I : State} {A C : Row} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hmin : I.Minimum x)
    (hno : {x} ∉ I.rows) (hA : A ∈ I.support x) (hC : C ∈ I.support x)
    (hgoodA : (I.reduce A).NoEmptyColumn) (hgoodC : (I.reduce C).NoEmptyColumn)
    (hnotA : ¬ I.GainsTwo A (I.degree x))
    (hnotC : ¬ I.GainsTwo C (I.degree x)) : A = C :=
  q0_unique_exception hI hmin hA hC
    (no_singleton_neighborhood_lower hI hcols hmin hno hA)
    (no_singleton_neighborhood_lower hI hcols hmin hno hC)
    hgoodA hgoodC hnotA hnotC

end AlgorithmX.State
