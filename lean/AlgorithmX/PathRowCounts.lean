import AlgorithmX.BoundaryPatterns
import AlgorithmX.Neighborhood

namespace AlgorithmX

/-- A simple path has one singleton per vertex and one dimer per edge. -/
theorem pathOptions_card_local (xs : List ℕ) (hn : xs.Nodup) :
    (pathOptions xs).card = 2 * xs.length - 1 := by
  fun_induction pathOptions xs with
  | case1 => simp
  | case2 v => simp
  | case3 v w xs ih =>
    have hvnot : v ∉ w::xs := (List.nodup_cons.mp hn).1
    have hvw : v ≠ w := fun he => hvnot (by simp [he])
    have hsingle : ({v} : Row) ∉ pathOptions (w::xs) := by
      intro h
      exact hvnot (List.mem_toFinset.mp ((pathOptions_row h).2 (by simp)))
    have hedge : ({v,w} : Row) ∉ pathOptions (w::xs) := by
      intro h
      exact hvnot (List.mem_toFinset.mp ((pathOptions_row h).2 (show v ∈ _ by simp)))
    have hne : ({v} : Row) ≠ {v,w} := by
      intro he
      have hmem : w ∈ ({v} : Row) := he.symm ▸ (show w ∈ ({v,w} : Row) by simp)
      exact hvw (Finset.mem_singleton.mp hmem).symm
    rw [Finset.card_insert_of_notMem (by simpa [hne] using hsingle),
      Finset.card_insert_of_notMem hedge]
    have ht := ih (List.nodup_cons.mp hn).2
    simp only [List.length_cons] at ht ⊢
    omega

theorem headEdge_card (u : ℕ) (xs : List ℕ) (hn : xs ≠ []) :
    (headEdge u xs).card = 1 := by
  cases xs with
  | nil => exact False.elim (hn rfl)
  | cons v xs => simp [headEdge]

theorem pathOptions_disjoint_headEdge (u : ℕ) (xs : List ℕ) (hu : u ∉ xs) :
    Disjoint (pathOptions xs) (headEdge u xs) := by
  apply Finset.disjoint_left.mpr
  intro A hA hE
  cases xs with
  | nil => simp [headEdge] at hE
  | cons v xs =>
    have he : A = {u,v} := by simpa [headEdge] using hE
    subst A
    exact hu (List.mem_toFinset.mp ((pathOptions_row hA).2 (show u ∈ _ by simp)))

theorem boundaryOptions_card (u z : ℕ) (xs : List ℕ) (hn : xs.Nodup) (hne : xs ≠ [])
    (hu : u ∉ xs) (hz : z ∉ xs)
    (hedges : Disjoint (headEdge u xs) (headEdge z xs.reverse)) :
    (boundaryOptions u z xs).card = 2 * xs.length + 1 := by
  have hpz := pathOptions_disjoint_headEdge z xs.reverse (by simpa only [List.mem_reverse] using hz)
  have hpu : Disjoint (pathOptions xs.reverse) (headEdge u xs) := by
    rw [pathOptions_reverse]
    exact pathOptions_disjoint_headEdge u xs hu
  have hd : Disjoint (headBoundaryOptions z xs.reverse) (headEdge u xs) :=
    Finset.disjoint_union_left.mpr ⟨hpu,hedges.symm⟩
  change Disjoint (pathOptions xs.reverse ∪ headEdge z xs.reverse) (headEdge u xs) at hd
  unfold boundaryOptions headBoundaryOptions
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hpz,
    pathOptions_reverse, pathOptions_card_local xs hn, headEdge_card u xs hne,
    headEdge_card z xs.reverse (by simpa using hne)]
  have hl : 0 < xs.length := by cases xs <;> simp_all
  omega

/-- Exact row-count deletion associated with a path frame. -/
theorem path_frame_deleted_rows {I : State} (u z : ℕ) (xs : List ℕ)
    (hn : xs.Nodup) (hne : xs ≠ []) (hu : u ∉ xs) (hz : z ∉ xs)
    (hedges : Disjoint (headEdge u xs) (headEdge z xs.reverse))
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs) :
    (I.reduce xs.toFinset).rows.card + (2 * xs.length + 1) = I.rows.card := by
  have h := State.reduce_card_add_neighborhood_card I xs.toFinset
  rw [hframe,boundaryOptions_card u z xs hn hne hu hz hedges] at h
  exact h

end AlgorithmX
