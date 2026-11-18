import AlgorithmX.Selections
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Actual low-degree phases and their nonfailed frontier

The frontier is a list, so all tree multiplicities are retained. Each entry
records both the selected rows and the resulting state.
-/
namespace AlgorithmX
open State

inductive PhaseTree : State → Type
  | stop (I : State) (high : I.HighFrontier) : PhaseTree I
  | fail (I : State) (x : ℕ) (present : x ∈ I.items) (empty : I.degree x = 0) : PhaseTree I
  | branch (I : State) (x : ℕ) (minimum : I.Minimum x)
      (low : I.degree x = 1 ∨ I.degree x = 2)
      (children : (A : {A // A ∈ I.support x}) → PhaseTree (I.reduce A.val)) : PhaseTree I

namespace PhaseTree

noncomputable def frontiers {I : State} : PhaseTree I → List (Finset Row × State)
  | .stop I _ => [(∅, I)]
  | .fail _ _ _ _ => []
  | .branch I x _ _ children =>
      (Finset.univ : Finset {A // A ∈ I.support x}).toList.flatMap fun A =>
        (children A).frontiers.map fun p => (insert A.val p.1, p.2)

/-- Absolute weighted frontier mass restricted to paths containing `C`. -/
noncomputable def restricted {I : State} (t : PhaseTree I)
    (w : State → ℝ) (C : Finset Row) : ℝ :=
  (t.frontiers.map fun p => if C ⊆ p.1 then w p.2 else 0).sum

@[simp] theorem restricted_stop (I : State) (h : I.HighFrontier)
    (w : State → ℝ) (C : Finset Row) :
    (PhaseTree.stop I h).restricted w C = if C = ∅ then w I else 0 := by
  simp [restricted, frontiers]

@[simp] theorem restricted_fail (I : State) (x : ℕ) (hx : x ∈ I.items)
    (hd : I.degree x = 0) (w : State → ℝ) (C : Finset Row) :
    (PhaseTree.fail I x hx hd).restricted w C = 0 := by
  simp [restricted, frontiers]

@[simp] theorem restricted_branch (I : State) (x : ℕ) (hm : I.Minimum x)
    (hl : I.degree x = 1 ∨ I.degree x = 2)
    (children : (A : {A // A ∈ I.support x}) → PhaseTree (I.reduce A.val))
    (w : State → ℝ) (C : Finset Row) :
    (PhaseTree.branch I x hm hl children).restricted w C =
      ∑ A, (children A).restricted w (C.erase A.val) := by
  classical
  have hflat (l : List {A // A ∈ I.support x}) (f : {A // A ∈ I.support x} → List ℝ) :
      (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [restricted, frontiers, List.map_flatMap, hflat, List.map_map]
  rw [Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro A hA
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have heq : C ⊆ insert A.val p.1 ↔ C.erase A.val ⊆ p.1 := by
    constructor
    · intro h B hb
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
      exact (Finset.mem_insert.mp (h hm)).resolve_left hne
    · intro h B hb
      by_cases he : B = A.val
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (h (Finset.mem_erase.mpr ⟨he,hb⟩)))
  simp only [Function.comp_apply, heq]

/-- Every recorded frontier consists of legal disjoint selections, has the
claimed residual state, and is a nonfailed stopping state. -/
theorem frontier_properties {I : State} (t : PhaseTree I)
    {p : Finset Row × State} (hp : p ∈ t.frontiers) :
    I.IsSelection p.1 ∧ p.2 = I.select p.1 ∧ p.2.HighFrontier := by
  induction t generalizing p with
  | stop I h =>
    simp only [frontiers, List.mem_singleton] at hp
    subst p
    refine ⟨?_, ?_, h⟩
    · exact ⟨Finset.empty_subset _, by simp⟩
    · simp
  | fail I x hx hd => simp [frontiers] at hp
  | branch I x hm hl children ih =>
    simp only [frontiers, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨A, _, q, hq, rfl⟩ := hp
    obtain ⟨hsel, heq, hhigh⟩ := ih A hq
    refine ⟨selection_insert_of_reduced (mem_support.mp A.property).1 hsel, ?_, hhigh⟩
    simpa only [select_insert] using heq

theorem restricted_nonneg {I : State} (t : PhaseTree I) (w : State → ℝ)
    (hw : ∀ J, 0 ≤ w J) (C : Finset Row) : 0 ≤ t.restricted w C := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  split_ifs
  · exact hw _
  · rfl

/-- A prescribed row unavailable at the start is absent from every frontier. -/
theorem restricted_zero_of_not_subset {I : State} (t : PhaseTree I)
    (w : State → ℝ) (C : Finset Row) (hC : ¬ C ⊆ I.rows) :
    t.restricted w C = 0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  have hs := (t.frontier_properties hp).1.1
  exact if_neg (fun h => hC (h.trans hs))

/-- Inserting a newly forced row does not change the restricted frontier mass. -/
theorem restricted_insert_forced {I : State} (t : PhaseTree I)
    (w : State → ℝ) (C : Finset Row) {x : ℕ} {B : Row}
    (hx : x ∈ (I.select C).items) (hB : (I.select C).support x = {B}) :
    t.restricted w C = t.restricted w (insert B C) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hsel, heq, hfront⟩ := t.frontier_properties hp
  have hf : (I.select p.1).HighFrontier := heq ▸ hfront
  have hequiv : C ⊆ p.1 ↔ insert B C ⊆ p.1 := by
    constructor
    · intro hc
      exact Finset.insert_subset (forced_row_selected hsel hc hf hx hB) hc
    · exact fun h => (Finset.subset_insert _ _).trans h
  simp only [hequiv]

/-- An empty column after prescribing C excludes every candidate frontier. -/
theorem restricted_zero_of_empty_column {I : State} (t : PhaseTree I)
    (w : State → ℝ) (C : Finset Row) {x : ℕ}
    (hx : x ∈ (I.select C).items) (hd : (I.select C).degree x = 0) :
    t.restricted w C = 0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hsel, heq, hfront⟩ := t.frontier_properties hp
  apply if_neg
  intro hc
  exact no_frontier_of_empty_column hsel hc (heq ▸ hfront) hx hd

end PhaseTree
end AlgorithmX
