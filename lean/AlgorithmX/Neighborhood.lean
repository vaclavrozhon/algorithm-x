import AlgorithmX.Basic
import Lean.Elab.Tactic.Omega

/-!
# Row neighborhoods and immediate failures

These are properties of the concrete finite states, not hypotheses about
weighted trees. Distinct rows are built into `Finset Row`. Column distinctness
is stated separately and is only needed for the singleton characterization.
-/
namespace AlgorithmX.State

/-- All available rows that intersect a selected row. -/
def neighborhood (I : State) (A : Row) : Finset Row :=
  I.rows.filter fun B => ¬ Disjoint B A

/-- No two currently uncovered items have the same available-row support. -/
def DistinctColumns (I : State) : Prop :=
  ∀ x ∈ I.items, ∀ y ∈ I.items, I.support x = I.support y → x = y

/-- No currently uncovered column is empty. The successful state satisfies this. -/
def NoEmptyColumn (I : State) : Prop := ∀ x ∈ I.items, I.degree x ≠ 0

@[simp] theorem mem_neighborhood {I : State} {A B : Row} :
    B ∈ I.neighborhood A ↔ B ∈ I.rows ∧ ¬ Disjoint B A := by
  simp [neighborhood]

theorem support_subset_neighborhood {I : State} {A : Row} {x : ℕ}
    (hx : x ∈ A) : I.support x ⊆ I.neighborhood A := by
  intro B hB
  obtain ⟨hB,hxB⟩ := mem_support.mp hB
  refine mem_neighborhood.mpr ⟨hB, ?_⟩
  intro hd
  exact Finset.disjoint_left.mp hd hxB hx

/-- Choosing a row at a column of degree `k` deletes at least `k` rows. -/
theorem degree_le_neighborhood_card {I : State} {A : Row} {x : ℕ}
    (hx : x ∈ A) : I.degree x ≤ (I.neighborhood A).card :=
  Finset.card_le_card (support_subset_neighborhood hx)

theorem reduce_card_add_neighborhood_card (I : State) (A : Row) :
    (I.reduce A).rows.card + (I.neighborhood A).card = I.rows.card := by
  exact Finset.card_filter_add_card_filter_not (s := I.rows) (fun B => Disjoint B A)

theorem neighborhood_card_eq_deleted (I : State) (A : Row) :
    (I.neighborhood A).card = I.rows.card - (I.reduce A).rows.card := by
  have h := reduce_card_add_neighborhood_card I A
  omega

theorem degree_le_deleted {I : State} {A : Row} {x : ℕ} (hx : x ∈ A) :
    I.degree x ≤ I.rows.card - (I.reduce A).rows.card := by
  rw [← neighborhood_card_eq_deleted]
  exact degree_le_neighborhood_card hx

/-- Each branch at a pivot of degree `k` removes at least `k` rows, in
addition form without truncated subtraction. -/
theorem reduce_card_add_degree_le {I : State} {A : Row} {x : ℕ}
    (hA : A ∈ I.support x) :
    (I.reduce A).rows.card + I.degree x ≤ I.rows.card := by
  have hdegree := degree_le_neighborhood_card (I := I) (mem_support.mp hA).2
  have hpartition := reduce_card_add_neighborhood_card I A
  omega

/-- A private item of a row with the same neighborhood becomes an empty column. -/
theorem private_item_empty_after_equal_neighborhood {I : State} {A B : Row}
    {x : ℕ} (hN : I.neighborhood A = I.neighborhood B)
    (hxB : x ∈ B) (_hxA : x ∉ A) : (I.reduce A).degree x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hD
  obtain ⟨hD,hxD⟩ := mem_support.mp hD
  obtain ⟨hD,hd⟩ := mem_reduce_rows.mp hD
  have hnB : D ∈ I.neighborhood B :=
    mem_neighborhood.mpr ⟨hD, fun h => Finset.disjoint_left.mp h hxD hxB⟩
  have hnA : D ∈ I.neighborhood A := hN.symm ▸ hnB
  exact (mem_neighborhood.mp hnA).2 hd

/-- A nonfailed choice must contain every row with its closed neighborhood. -/
theorem contains_of_equal_neighborhood_no_empty {I : State} {A B : Row}
    (hI : I.WellFormed) (hB : B ∈ I.rows)
    (hN : I.neighborhood A = I.neighborhood B)
    (hgood : (I.reduce A).NoEmptyColumn) : B ⊆ A := by
  intro x hxB
  by_contra hxA
  have hx : x ∈ (I.reduce A).items :=
    Finset.mem_sdiff.mpr ⟨(hI B hB).2 hxB, hxA⟩
  exact hgood x hx (private_item_empty_after_equal_neighborhood hN hxB hxA)

/-- At most one distinct row in an equal-neighborhood class avoids immediate failure. -/
theorem unique_nonfailed_equal_neighborhood {I : State} {A B : Row}
    (hI : I.WellFormed) (hA : A ∈ I.rows) (hB : B ∈ I.rows)
    (hN : I.neighborhood A = I.neighborhood B)
    (hgoodA : (I.reduce A).NoEmptyColumn)
    (hgoodB : (I.reduce B).NoEmptyColumn) : A = B := by
  apply Finset.Subset.antisymm
  · exact contains_of_equal_neighborhood_no_empty hI hA hN.symm hgoodB
  · exact contains_of_equal_neighborhood_no_empty hI hB hN hgoodA

/-- The first equality case of the nested-prefix analysis: after column
identification, a minimum-column row intersecting only the pivot support is
exactly the pivot singleton. -/
theorem singleton_of_minimum_neighborhood {I : State} {A : Row} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hmin : I.Minimum x)
    (hA : A ∈ I.support x) (hcard : (I.neighborhood A).card = I.degree x) :
    A = {x} := by
  obtain ⟨hA,hxA⟩ := mem_support.mp hA
  have hsx : I.support x = I.neighborhood A :=
    Finset.eq_of_subset_of_card_le (support_subset_neighborhood hxA) (by
      change (I.neighborhood A).card ≤ I.degree x
      omega)
  apply Finset.Subset.antisymm
  · intro y hy
    have hyI := (hI A hA).2 hy
    have hsy : I.support y = I.neighborhood A :=
      Finset.eq_of_subset_of_card_le (support_subset_neighborhood hy) (by
        change (I.neighborhood A).card ≤ I.degree y
        rw [hcard]
        exact hmin.2 y hyI)
    have hxy := hcols y hyI x hmin.1 (hsy.trans hsx.symm)
    simpa using hxy
  · simpa using hxA

end AlgorithmX.State
