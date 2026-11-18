import AlgorithmX.Covers
import Mathlib.Data.Nat.Fib.Basic

namespace AlgorithmX

/-- All singleton and consecutive two-item options on an ordered path. -/
def pathOptions : List ℕ → Finset Row
  | [] => ∅
  | [v] => {{v}}
  | v :: w :: xs => insert {v} (insert {v,w} (pathOptions (w :: xs)))

def pathState (xs : List ℕ) : State := ⟨xs.toFinset, pathOptions xs⟩

/-- A list of all monomer/dimer coverings. Multiplicity is deliberately retained,
so upper bounds may use this list even before injectivity of labels is imposed. -/
def pathPatterns : List ℕ → List (Finset Row)
  | [] => [∅]
  | [v] => [{{v}}]
  | v :: w :: xs => ((pathPatterns (w :: xs)).map (insert {v})) ++
      ((pathPatterns xs).map (insert {v,w}))

theorem pathPatterns_length (xs : List ℕ) :
    (pathPatterns xs).length = Nat.fib (xs.length + 1) := by
  fun_induction pathPatterns xs with
  | case1 => simp [pathPatterns]
  | case2 v => simp [pathPatterns]
  | case3 v w xs ih1 ih2 =>
    simp only [List.length_append, List.length_map, ih1, ih2, List.length_cons]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.fib_add_two (n := xs.length+1)).symm

theorem pathOptions_row {xs : List ℕ} {A : Row} (hA : A ∈ pathOptions xs) :
    A.Nonempty ∧ A ⊆ xs.toFinset := by
  fun_induction pathOptions xs with
  | case1 => simp [pathOptions] at hA
  | case2 v =>
    have he : A = {v} := by simpa [pathOptions] using hA
    simp [he]
  | case3 v w xs ih =>
    rcases Finset.mem_insert.mp hA with rfl | hA
    · simp
    rcases Finset.mem_insert.mp hA with rfl | hA
    · simp
    · obtain ⟨hne,hsub⟩ := ih hA
      exact ⟨hne,hsub.trans (by simp)⟩

theorem pathState_wellFormed (xs : List ℕ) : (pathState xs).WellFormed := by
  intro A hA
  exact pathOptions_row hA

/-- Every option at the first path vertex is its singleton or its first edge. -/
theorem path_first_options {v w : ℕ} {xs : List ℕ} {A : Row}
    (hn : (v :: w :: xs).Nodup) (hA : A ∈ pathOptions (v :: w :: xs))
    (hv : v ∈ A) : A = {v} ∨ A = {v,w} := by
  rcases Finset.mem_insert.mp hA with he | hA
  · exact Or.inl he
  rcases Finset.mem_insert.mp hA with he | hA
  · exact Or.inr he
  have hs := (pathOptions_row hA).2 hv
  have hvnot := (List.nodup_cons.mp hn).1
  exact False.elim (hvnot (List.mem_toFinset.mp hs))

/-- Removing the first vertex's singleton leaves exactly the shorter path. -/
theorem path_reduce_singleton (v : ℕ) (xs : List ℕ) (hn : (v :: xs).Nodup) :
    (pathState (v :: xs)).reduce {v} = pathState xs := by
  apply State.ext
  · ext x
    simp only [State.reduce_items, pathState, List.toFinset_cons, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    have hvnot : v ∉ xs.toFinset := by simpa using (List.nodup_cons.mp hn).1
    constructor
    · rintro ⟨rfl | hx, hne⟩
      · exact False.elim (hne rfl)
      · exact hx
    · intro hx
      exact ⟨Or.inr hx,fun he => hvnot (he ▸ hx)⟩
  · ext A
    simp only [State.mem_reduce_rows, pathState]
    cases xs with
    | nil =>
      simp [pathOptions]
      intro h
      simp [h]
    | cons w ys =>
      constructor
      · rintro ⟨hA,hd⟩
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact False.elim (Finset.disjoint_left.mp hd (show v ∈ _ by simp) (show v ∈ _ by simp))
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact False.elim (Finset.disjoint_left.mp hd (show v ∈ _ by simp) (show v ∈ _ by simp))
        · exact hA
      · intro hA
        refine ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hA))),?_⟩
        apply Finset.disjoint_left.mpr
        intro x hx hxv
        have he : x = v := Finset.mem_singleton.mp hxv
        have hmem := (pathOptions_row hA).2 hx
        have hvnot := (List.nodup_cons.mp hn).1
        exact hvnot (he ▸ List.mem_toFinset.mp hmem)

theorem path_reduce_dimer (v w : ℕ) (xs : List ℕ) (hn : (v :: w :: xs).Nodup) :
    (pathState (v :: w :: xs)).reduce {v,w} = pathState xs := by
  have hu : ({v,w} : Row) = {v} ∪ {w} := by simp
  rw [hu, State.reduce_union, path_reduce_singleton v (w :: xs) hn,
    path_reduce_singleton w xs (List.nodup_cons.mp hn).2]

/-- Every actual exact cover of a simple path occurs in the recursively listed
patterns. This is the combinatorial direction needed for upper bounds. -/
theorem cover_mem_pathPatterns (xs : List ℕ) (hn : xs.Nodup)
    (C : Finset Row) (hC : (pathState xs).IsCover C) : C ∈ pathPatterns xs := by
  fun_induction pathPatterns xs generalizing C with
  | case1 =>
    have hc : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      have := hC.1.1 hA
      simpa [pathState,pathOptions] using this
    simp [pathPatterns,hc]
  | case2 v =>
    obtain ⟨A,hA,hs⟩ := State.cover_has_pivot (x := v) hC (by simp [pathState])
    have ha : A = {v} := by simpa [pathState,pathOptions] using (State.mem_support.mp hs).1
    have hsub : C ⊆ {{v}} := hC.1.1
    have he : C = {{v}} := Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr (ha ▸ hA))
    simp [he,pathPatterns]
  | case3 v w xs ih1 ih2 =>
    obtain ⟨A,hA,hs⟩ := State.cover_has_pivot (x := v) hC (by simp [pathState])
    obtain ⟨hAr,hvA⟩ := State.mem_support.mp hs
    rcases path_first_options hn hAr hvA with rfl | rfl
    · have htail := State.cover_erase hC hA
      rw [path_reduce_singleton v (w :: xs) hn] at htail
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨C.erase {v},ih1 (List.nodup_cons.mp hn).2 _ htail,
        Finset.insert_erase hA⟩
    · have htail := State.cover_erase hC hA
      rw [path_reduce_dimer v w xs hn] at htail
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨C.erase {v,w},ih2 (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 _ htail,
        Finset.insert_erase hA⟩

end AlgorithmX
