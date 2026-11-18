import AlgorithmX.PathSymmetry

namespace AlgorithmX
open State

/-- Selected available rows cover the specified region; boundary items may also
be covered. Pairwise disjointness expresses exactness inside the region. -/
def RegionCover (Q : Row) (O C : Finset Row) : Prop :=
  C ⊆ O ∧ (C : Set Row).Pairwise Disjoint ∧ Q ⊆ covered C

theorem RegionCover.erase {Q : Row} {O C : Finset Row} {A : Row}
    (h : RegionCover Q O C) (hA : A ∈ C) :
    RegionCover (Q \ A) (O.filter (Disjoint · A)) (C.erase A) := by
  refine ⟨?_,?_,?_⟩
  · intro B hB
    obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB
    exact Finset.mem_filter.mpr ⟨h.1 hB,h.2.1 hB hA hne⟩
  · intro B hB D hD hne
    exact h.2.1 (Finset.mem_of_mem_erase hB) (Finset.mem_of_mem_erase hD) hne
  · intro x hx
    obtain ⟨hx,hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨B,hB,hxB⟩ := mem_covered.mp (h.2.2 hx)
    apply mem_covered.mpr
    refine ⟨B,Finset.mem_erase.mpr ⟨?_,hB⟩,hxB⟩
    intro he
    exact hnot (he ▸ hxB)

theorem RegionCover.mono_options {Q : Row} {O P C : Finset Row}
    (h : RegionCover Q O C) (hOP : O ⊆ P) : RegionCover Q P C :=
  ⟨h.1.trans hOP,h.2⟩

theorem RegionCover.to_cover {Q : Row} {O C : Finset Row} (h : RegionCover Q O C)
    (hO : ∀ A ∈ O, A ⊆ Q) : (State.mk Q O).IsCover C := by
  refine ⟨⟨h.1,h.2.1⟩,Finset.Subset.antisymm ?_ h.2.2⟩
  intro x hx
  obtain ⟨A,hA,hxA⟩ := mem_covered.mp hx
  exact hO A (h.1 hA) hxA

def headEdge (u : ℕ) (xs : List ℕ) : Finset Row :=
  match xs.head? with
  | none => ∅
  | some v => {{u,v}}

def headBoundaryOptions (u : ℕ) (xs : List ℕ) : Finset Row :=
  pathOptions xs ∪ headEdge u xs

def headBoundaryState (u : ℕ) (xs : List ℕ) : State :=
  ⟨insert u xs.toFinset,headBoundaryOptions u xs⟩

def headOnlyPatterns (u : ℕ) : List ℕ → List (Finset Row)
  | [] => []
  | v :: xs => (pathPatterns xs).map (insert {u,v})

def headBoundaryPatterns (u : ℕ) (xs : List ℕ) : List (Finset Row) :=
  pathPatterns xs ++ headOnlyPatterns u xs

theorem headBoundaryOptions_row {u : ℕ} {xs : List ℕ} {A : Row}
    (hA : A ∈ headBoundaryOptions u xs) : A ⊆ insert u xs.toFinset := by
  rcases Finset.mem_union.mp hA with hA | hA
  · exact (pathOptions_row hA).2.trans (Finset.subset_insert _ _)
  · cases xs with
    | nil => simp [headEdge] at hA
    | cons v ys =>
      have he : A = {u,v} := by simpa [headEdge] using hA
      simp [he]

theorem headBoundaryState_reduce_outside (u : ℕ) (xs : List ℕ) (hu : u ∉ xs) :
    (headBoundaryState u xs).reduce {u} = pathState xs := by
  apply State.ext
  · ext x
    simp only [reduce_items,headBoundaryState,pathState,Finset.mem_sdiff,
      Finset.mem_insert,Finset.mem_singleton]
    have hu' : u ∉ xs.toFinset := by simpa using hu
    constructor
    · rintro ⟨rfl | hx,hne⟩
      · exact False.elim (hne rfl)
      · exact hx
    · intro hx
      exact ⟨Or.inr hx,fun he => hu' (he ▸ hx)⟩
  · ext A
    simp only [mem_reduce_rows,headBoundaryState,pathState,headBoundaryOptions,Finset.mem_union]
    constructor
    · rintro ⟨hA,hd⟩
      rcases hA with hA | hA
      · exact hA
      · cases xs with
        | nil => simp [headEdge] at hA
        | cons v ys =>
          have he : A = {u,v} := by simpa [headEdge] using hA
          subst A
          exact False.elim (Finset.disjoint_left.mp hd (show u ∈ _ by simp) (by simp))
    · intro hA
      refine ⟨Or.inl hA,?_⟩
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have he : x = u := Finset.mem_singleton.mp hx'
      exact hu (he ▸ List.mem_toFinset.mp ((pathOptions_row hA).2 hx))

theorem headBoundaryState_reduce_edge (u v : ℕ) (xs : List ℕ)
    (hn : (v :: xs).Nodup) (hu : u ∉ v :: xs) :
    (headBoundaryState u (v :: xs)).reduce {u,v} = pathState xs := by
  have he : ({u,v} : Row) = {u} ∪ {v} := by simp
  rw [he,reduce_union,headBoundaryState_reduce_outside u (v::xs) hu,
    path_reduce_singleton v xs hn]

/-- Exact pattern coverage for a path with one optional outside boundary. -/
theorem regionCover_mem_headBoundaryPatterns (u : ℕ) (xs : List ℕ)
    (hn : xs.Nodup) (hu : u ∉ xs) (C : Finset Row)
    (hC : RegionCover xs.toFinset (headBoundaryOptions u xs) C) :
    C ∈ headBoundaryPatterns u xs := by
  cases xs with
  | nil =>
    have hc : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      have h := hC.1 hA
      simpa [headBoundaryOptions,headEdge,pathOptions] using h
    simp [hc,headBoundaryPatterns,pathPatterns,headOnlyPatterns]
  | cons v xs =>
    by_cases he : ({u,v} : Row) ∈ C
    · have hf : (headBoundaryState u (v::xs)).IsCover C := by
        refine ⟨⟨hC.1,hC.2.1⟩,Finset.Subset.antisymm ?_ ?_⟩
        · intro x hx
          obtain ⟨A,hA,hxA⟩ := mem_covered.mp hx
          exact headBoundaryOptions_row (hC.1 hA) hxA
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact mem_covered.mpr ⟨{x,v},he,by simp⟩
          · exact hC.2.2 hx
      have ht := State.cover_erase hf he
      rw [headBoundaryState_reduce_edge u v xs hn hu] at ht
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨C.erase {u,v},
        cover_mem_pathPatterns xs (List.nodup_cons.mp hn).2 _ ht,Finset.insert_erase he⟩
    · have hsub : C ⊆ pathOptions (v::xs) := by
        intro A hA
        rcases Finset.mem_union.mp (hC.1 hA) with hp | hp
        · exact hp
        · have heq : A = {u,v} := by simpa [headEdge] using hp
          exact False.elim (he (heq ▸ hA))
      have hp : RegionCover (v::xs).toFinset (pathOptions (v::xs)) C :=
        ⟨hsub,hC.2⟩
      apply List.mem_append.mpr
      left
      exact cover_mem_pathPatterns (v::xs) hn C (hp.to_cover (fun A hA => (pathOptions_row hA).2))

theorem headOnlyPatterns_length (u : ℕ) (xs : List ℕ) :
    (headOnlyPatterns u xs).length = Nat.fib xs.length := by
  cases xs with
  | nil => simp [headOnlyPatterns]
  | cons v xs => simp [headOnlyPatterns,pathPatterns_length]

theorem headBoundaryPatterns_length (u : ℕ) (xs : List ℕ) :
    (headBoundaryPatterns u xs).length = Nat.fib (xs.length+1) + Nat.fib xs.length := by
  simp [headBoundaryPatterns,pathPatterns_length,headOnlyPatterns_length]

/-- All path rows and the two optional outside dimers. -/
def boundaryOptions (u z : ℕ) (xs : List ℕ) : Finset Row :=
  headBoundaryOptions z xs.reverse ∪ headEdge u xs

def leftPatterns (u : ℕ) (P : List ℕ → List (Finset Row)) : List ℕ → List (Finset Row)
  | [] => []
  | v :: xs => (P xs.reverse).map (insert {u,v})

def boundaryPatterns (u z : ℕ) (xs : List ℕ) : List (Finset Row) :=
  headBoundaryPatterns z xs.reverse ++ leftPatterns u (headBoundaryPatterns z) xs

/-- Selecting the left dimer leaves options contained in the right-boundary
problem on the remaining shorter path. This remains valid when u=z. -/
theorem boundaryOptions_reduce_left_subset (u z v : ℕ) (xs : List ℕ)
    (hn : (v::xs).Nodup) :
    (boundaryOptions u z (v::xs)).filter (Disjoint · ({u,v} : Row)) ⊆
      headBoundaryOptions z xs.reverse := by
  intro A hA
  obtain ⟨hA,hd⟩ := Finset.mem_filter.mp hA
  rcases Finset.mem_union.mp hA with hr | hl
  · rcases Finset.mem_union.mp hr with hp | he
    · rw [pathOptions_reverse] at hp
      have hdis : Disjoint A ({v} : Row) := hd.mono_right (by simp)
      have hm : A ∈ ((pathState (v::xs)).reduce {v}).rows :=
        mem_reduce_rows.mpr ⟨hp,hdis⟩
      rw [path_reduce_singleton v xs hn] at hm
      apply Finset.mem_union_left
      simpa only [pathState,pathOptions_reverse] using hm
    · cases xs with
      | nil =>
        have heq : A = {z,v} := by simpa [headEdge] using he
        subst A
        exact False.elim (Finset.disjoint_left.mp hd (show v ∈ _ by simp) (by simp))
      | cons w ys =>
        apply Finset.mem_union_right
        simpa only [headEdge,List.head?_reverse,List.getLast?_cons_cons] using he
  · have heq : A = {u,v} := by simpa [headEdge] using hl
    subst A
    exact False.elim (Finset.disjoint_left.mp hd (show u ∈ _ by simp) (by simp))

/-- Every legal selection covering all internal vertices is represented by one
of the four boundary classes in boundaryPatterns. -/
theorem regionCover_mem_boundaryPatterns (u z : ℕ) (xs : List ℕ)
    (hn : xs.Nodup) (hu : u ∉ xs) (hz : z ∉ xs) (C : Finset Row)
    (hC : RegionCover xs.toFinset (boundaryOptions u z xs) C) :
    C ∈ boundaryPatterns u z xs := by
  cases xs with
  | nil =>
    have hc : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      have h := hC.1 hA
      simpa [boundaryOptions,headBoundaryOptions,headEdge,pathOptions] using h
    simp [hc,boundaryPatterns,headBoundaryPatterns,headOnlyPatterns,leftPatterns,pathPatterns]
  | cons v xs =>
    by_cases he : ({u,v} : Row) ∈ C
    · have ht := hC.erase he
      have hQ : (v::xs).toFinset \ ({u,v} : Row) = xs.toFinset := by
        ext x
        simp only [List.toFinset_cons,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
        have hv : v ∉ xs.toFinset := by simpa using (List.nodup_cons.mp hn).1
        have hu' : u ∉ xs.toFinset := by
          intro h
          exact hu (List.mem_cons_of_mem v (List.mem_toFinset.mp h))
        constructor
        · rintro ⟨rfl | hx,hne⟩
          · exact False.elim (hne (Or.inr rfl))
          · exact hx
        · intro hx
          refine ⟨Or.inr hx,?_⟩
          rintro (he | he)
          · exact hu' (he ▸ hx)
          · exact hv (he ▸ hx)
      rw [hQ] at ht
      have ht' := ht.mono_options (boundaryOptions_reduce_left_subset u z v xs hn)
      have hreg : RegionCover xs.reverse.toFinset (headBoundaryOptions z xs.reverse) (C.erase {u,v}) := by
        simpa only [List.toFinset_reverse] using ht'
      have hmem := regionCover_mem_headBoundaryPatterns z xs.reverse
        (List.nodup_reverse.mpr (List.nodup_cons.mp hn).2)
        (by
          intro h
          have hmem : z ∈ xs := by simpa only [List.mem_reverse] using h
          exact hz (List.mem_cons_of_mem v hmem)) _ hreg
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨C.erase {u,v},hmem,Finset.insert_erase he⟩
    · have hsub : C ⊆ headBoundaryOptions z (v::xs).reverse := by
        intro A hA
        rcases Finset.mem_union.mp (hC.1 hA) with hr | hl
        · exact hr
        · have heq : A = {u,v} := by simpa [headEdge] using hl
          exact False.elim (he (heq ▸ hA))
      have hr : RegionCover (v::xs).reverse.toFinset
          (headBoundaryOptions z (v::xs).reverse) C := by
        simpa only [List.toFinset_reverse] using (show RegionCover (v::xs).toFinset
          (headBoundaryOptions z (v::xs).reverse) C from ⟨hsub,hC.2⟩)
      apply List.mem_append.mpr
      left
      exact regionCover_mem_headBoundaryPatterns z (v::xs).reverse
        (List.nodup_reverse.mpr hn) (by simpa only [List.mem_reverse] using hz) C hr

/-- Boundary pattern counts: neither, right only, left only, and both. -/
theorem boundary_pattern_counts (u z : ℕ) (xs : List ℕ) :
    (pathPatterns xs.reverse).length = Nat.fib (xs.length+1) ∧
    (headOnlyPatterns z xs.reverse).length = Nat.fib xs.length ∧
    (leftPatterns u pathPatterns xs).length = Nat.fib xs.length ∧
    (leftPatterns u (headOnlyPatterns z) xs).length = Nat.fib (xs.length-1) := by
  refine ⟨by simp [pathPatterns_length],by simp [headOnlyPatterns_length],?_,?_⟩
  · cases xs <;> simp [leftPatterns,pathPatterns_length]
  · cases xs <;> simp [leftPatterns,headOnlyPatterns_length]

theorem boundaryPatterns_decompose (u z : ℕ) (xs : List ℕ) :
    boundaryPatterns u z xs =
      pathPatterns xs.reverse ++ headOnlyPatterns z xs.reverse ++
      leftPatterns u pathPatterns xs ++ leftPatterns u (headOnlyPatterns z) xs := by
  cases xs <;> simp [boundaryPatterns,headBoundaryPatterns,leftPatterns,List.map_append,List.append_assoc]

end AlgorithmX
