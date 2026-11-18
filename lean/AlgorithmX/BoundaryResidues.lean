import AlgorithmX.BoundaryPatterns
import AlgorithmX.PathPatternValidity

namespace AlgorithmX
open State

/-- Even before imposing distinct labels, every enumerated path pattern covers
exactly the listed vertices. -/
theorem pathPatterns_covered (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ pathPatterns xs) : covered C = xs.toFinset := by
  fun_induction pathPatterns xs generalizing C with
  | case1 =>
    have he : C = ∅ := by simpa using hC
    simp [he]
  | case2 v =>
    have he : C = {{v}} := by simpa using hC
    simp [he,covered]
  | case3 v w xs ih1 ih2 =>
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      rw [covered_insert,ih1 hD]
      simp [Finset.insert_comm]
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      rw [covered_insert,ih2 hD]
      simp

theorem headOnlyPatterns_covered (u : ℕ) (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ headOnlyPatterns u xs) : covered C = insert u xs.toFinset := by
  cases xs with
  | nil => simp [headOnlyPatterns] at hC
  | cons v xs =>
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    rw [covered_insert,pathPatterns_covered xs hD]
    simp

theorem leftOnlyPatterns_covered (u : ℕ) (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ leftPatterns u pathPatterns xs) : covered C = insert u xs.toFinset := by
  cases xs with
  | nil => simp [leftPatterns] at hC
  | cons v xs =>
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    rw [covered_insert,pathPatterns_covered xs.reverse hD]
    simp

theorem bothPatterns_covered (u z : ℕ) (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ leftPatterns u (headOnlyPatterns z) xs) :
    covered C = insert u (insert z xs.toFinset) := by
  cases xs with
  | nil => simp [leftPatterns] at hC
  | cons v xs =>
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    rw [covered_insert,headOnlyPatterns_covered z xs.reverse hD]
    simp [Finset.insert_comm]

theorem select_insert_region (I : State) (Q : Row) (u : ℕ) :
    I.reduce (insert u Q) = (I.reduce Q).reduce {u} := by
  have he : insert u Q = Q ∪ {u} := by simp
  rw [he,reduce_union]

theorem pattern_residual_none (I : State) (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ pathPatterns xs.reverse) : I.select C = I.reduce xs.toFinset := by
  simp only [select,pathPatterns_covered xs.reverse hC,List.toFinset_reverse]

theorem pattern_residual_right (I : State) (z : ℕ) (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ headOnlyPatterns z xs.reverse) :
    I.select C = (I.reduce xs.toFinset).reduce {z} := by
  simp only [select,headOnlyPatterns_covered z xs.reverse hC,List.toFinset_reverse,
    select_insert_region]

theorem pattern_residual_left (I : State) (u : ℕ) (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ leftPatterns u pathPatterns xs) :
    I.select C = (I.reduce xs.toFinset).reduce {u} := by
  simp only [select,leftOnlyPatterns_covered u xs hC,select_insert_region]

theorem pattern_residual_both (I : State) (u z : ℕ) (xs : List ℕ) {C : Finset Row}
    (hC : C ∈ leftPatterns u (headOnlyPatterns z) xs) :
    I.select C = (I.reduce xs.toFinset).reduce {u,z} := by
  rw [select,bothPatterns_covered u z xs hC,select_insert_region,select_insert_region]
  rw [← reduce_union]
  congr 1
  simp [Finset.pair_comm]

/-- When the two boundaries coincide, a legal selection cannot use both
boundary dimers. Distinct internal vertices make those two rows different. -/
theorem bothPatterns_not_pairwise (u : ℕ) (xs : List ℕ) (hn : xs.Nodup)
    (hu : u ∉ xs) {C : Finset Row} (hC : C ∈ leftPatterns u (headOnlyPatterns u) xs) :
    ¬ (C : Set Row).Pairwise Disjoint := by
  cases xs with
  | nil => simp [leftPatterns] at hC
  | cons v xs =>
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    cases he : xs.reverse with
    | nil => simp [headOnlyPatterns,he] at hD
    | cons w ys =>
      rw [he] at hD
      obtain ⟨E,hE,rfl⟩ := List.mem_map.mp hD
      have hw : w ∈ xs := by
        have h : w ∈ xs.reverse := by rw [he]; simp
        simpa only [List.mem_reverse] using h
      have hvw : v ≠ w := by
        intro hvw
        exact (List.nodup_cons.mp hn).1 (hvw.symm ▸ hw)
      have hvu : v ≠ u := by intro hvu; subst v; exact hu (by simp)
      have hrows : ({u,v} : Row) ≠ {u,w} := by
        intro hr
        have hm : v ∈ ({u,w} : Row) := hr ▸ (show v ∈ ({u,v} : Row) by simp)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        exact hm.elim hvu hvw
      intro hp
      have hd := hp (show ({u,v} : Row) ∈ insert {u,v} (insert {u,w} E) by simp)
        (show ({u,w} : Row) ∈ insert {u,v} (insert {u,w} E) by simp) hrows
      exact Finset.disjoint_left.mp hd (show u ∈ _ by simp) (show u ∈ _ by simp)

def coincidentPatterns (u : ℕ) (xs : List ℕ) : List (Finset Row) :=
  pathPatterns xs.reverse ++ headOnlyPatterns u xs.reverse ++ leftPatterns u pathPatterns xs

theorem regionCover_mem_coincidentPatterns (u : ℕ) (xs : List ℕ)
    (hn : xs.Nodup) (hu : u ∉ xs) (C : Finset Row)
    (hC : RegionCover xs.toFinset (boundaryOptions u u xs) C) :
    C ∈ coincidentPatterns u xs := by
  have hm := regionCover_mem_boundaryPatterns u u xs hn hu hu C hC
  rw [boundaryPatterns_decompose] at hm
  have hnot : C ∉ leftPatterns u (headOnlyPatterns u) xs :=
    fun h => bothPatterns_not_pairwise u xs hn hu h hC.2.1
  exact (List.mem_append.mp hm).resolve_right hnot

end AlgorithmX
