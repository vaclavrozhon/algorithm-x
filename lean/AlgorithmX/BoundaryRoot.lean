import AlgorithmX.BoundaryResidues
import AlgorithmX.RootPatterns

namespace AlgorithmX
open State

private theorem root_region_selection {I : State} {x : ℕ} {Q : Row}
    (hxQ : x ∈ Q) (A : {A // A ∈ I.support x})
    (t : PhaseTree (I.reduce A.val)) (p : Finset Row × State) (hp : p ∈ t.frontiers)
    (hprop : ∀ S : Finset Row, I.IsSelection S → x ∈ covered S →
      (I.select S).HighFrontier → Q ⊆ covered S) :
    ∃ C : Finset Row, I.IsSelection C ∧ A.val ∈ C ∧ C ⊆ insert A.val p.1 ∧
      Q ⊆ covered C ∧ ∀ B ∈ C, ¬ Disjoint B Q := by
  obtain ⟨hsel,heq,hfront⟩ := t.frontier_properties hp
  let S := insert A.val p.1
  have hS : I.IsSelection S := selection_insert_of_reduced (mem_support.mp A.property).1 hsel
  have hhi : (I.select S).HighFrontier := by
    dsimp [S]
    rw [select_insert, ← heq]
    exact hfront
  have hxS : x ∈ covered S := mem_covered.mpr
    ⟨A.val,by simp [S],(mem_support.mp A.property).2⟩
  have hcover := hprop S hS hxS hhi
  let C := S.filter fun B => ¬ Disjoint B Q
  have hCS : C ⊆ S := Finset.filter_subset _ _
  refine ⟨C,selection_subset hS hCS,?_,hCS,?_,?_⟩
  · refine Finset.mem_filter.mpr ⟨by simp [S],?_⟩
    intro hd
    exact Finset.disjoint_left.mp hd (mem_support.mp A.property).2 hxQ
  · intro y hy
    obtain ⟨B,hB,hyB⟩ := mem_covered.mp (hcover hy)
    exact mem_covered.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,
      fun hd => Finset.disjoint_left.mp hd hyB hy⟩,hyB⟩
  · intro B hB
    exact (Finset.mem_filter.mp hB).2

/-- A pure pattern cover may contain impossible selections. Filtering them out
before conditioning, then restoring their nonnegative terms, is sound. -/
theorem rootCapacity_le_possible_patterns {a : ℝ} (ha : 0 ≤ a) {I : State} (x : ℕ)
    (P : List (Finset Row))
    (hcover : ∀ A : {A // A ∈ I.support x}, ∀ t : PhaseTree (I.reduce A.val),
      ∀ p ∈ t.frontiers, ∃ C ∈ P, I.IsSelection C ∧ A.val ∈ C ∧ C ⊆ insert A.val p.1) :
    rootCapacity a I x ≤ (P.map fun C => phaseCapacity (exponentialWeight a) (I.select C)).sum := by
  classical
  let P' := P.filter fun C => decide (I.IsSelection C)
  have hlegal : ∀ C ∈ P', I.IsSelection C := by
    intro C hC
    exact of_decide_eq_true (List.mem_filter.mp hC).2
  have hcover' : ∀ A : {A // A ∈ I.support x}, ∀ t : PhaseTree (I.reduce A.val),
      ∀ p ∈ t.frontiers, ∃ C ∈ P', A.val ∈ C ∧ C ⊆ insert A.val p.1 := by
    intro A t p hp
    obtain ⟨C,hC,hlegal,hA,hsub⟩ := hcover A t p hp
    exact ⟨C,List.mem_filter.mpr ⟨hC,by simpa using hlegal⟩,hA,hsub⟩
  have hb := rootCapacity_le_pattern_list ha x P' hlegal hcover'
  apply hb.trans
  dsimp [P']
  clear hcover hcover' hlegal hb P'
  induction P with
  | nil => simp
  | cons C P ih =>
    by_cases hc : I.IsSelection C
    · simpa [hc] using add_le_add_left ih (phaseCapacity (exponentialWeight a) (I.select C))
    · simp only [List.filter_cons,show decide (I.IsSelection C) = false by simp [hc],Bool.false_eq_true,
        ↓reduceIte,List.map_cons,List.sum_cons]
      exact ih.trans (le_add_of_nonneg_left (phaseCapacity_nonneg _ _))

/-- The actual root phase is bounded by the finite path boundary enumeration. -/
theorem rootCapacity_boundary_patterns {a : ℝ} (ha : 0 ≤ a) {I : State} (x u z : ℕ)
    (xs : List ℕ) (hn : xs.Nodup) (hu : u ∉ xs) (hz : z ∉ xs) (hx : x ∈ xs)
    (hframe : ∀ B ∈ I.rows, ¬ Disjoint B xs.toFinset → B ∈ boundaryOptions u z xs)
    (hprop : ∀ S : Finset Row, I.IsSelection S → x ∈ covered S →
      (I.select S).HighFrontier → xs.toFinset ⊆ covered S) :
    rootCapacity a I x ≤ ((boundaryPatterns u z xs).map
      fun C => phaseCapacity (exponentialWeight a) (I.select C)).sum := by
  apply rootCapacity_le_possible_patterns ha x
  intro A t p hp
  obtain ⟨C,hC,hA,hCS,hcover,htouch⟩ := root_region_selection (List.mem_toFinset.mpr hx) A t p hp hprop
  have hr : RegionCover xs.toFinset (boundaryOptions u z xs) C :=
    ⟨fun B hB => hframe B (hC.1 hB) (htouch B hB),hC.2,hcover⟩
  exact ⟨C,regionCover_mem_boundaryPatterns u z xs hn hu hz C hr,hC,hA,hCS⟩

theorem rootCapacity_coincident_patterns {a : ℝ} (ha : 0 ≤ a) {I : State} (x u : ℕ)
    (xs : List ℕ) (hn : xs.Nodup) (hu : u ∉ xs) (hx : x ∈ xs)
    (hframe : ∀ B ∈ I.rows, ¬ Disjoint B xs.toFinset → B ∈ boundaryOptions u u xs)
    (hprop : ∀ S : Finset Row, I.IsSelection S → x ∈ covered S →
      (I.select S).HighFrontier → xs.toFinset ⊆ covered S) :
    rootCapacity a I x ≤ ((coincidentPatterns u xs).map
      fun C => phaseCapacity (exponentialWeight a) (I.select C)).sum := by
  apply rootCapacity_le_possible_patterns ha x
  intro A t p hp
  obtain ⟨C,hC,hA,hCS,hcover,htouch⟩ := root_region_selection (List.mem_toFinset.mpr hx) A t p hp hprop
  have hr : RegionCover xs.toFinset (boundaryOptions u u xs) C :=
    ⟨fun B hB => hframe B (hC.1 hB) (htouch B hB),hC.2,hcover⟩
  exact ⟨C,regionCover_mem_coincidentPatterns u xs hn hu C hr,hC,hA,hCS⟩

end AlgorithmX
