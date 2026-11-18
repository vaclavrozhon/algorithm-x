import AlgorithmX.PathRowCounts
import AlgorithmX.RegularGraph
import AlgorithmX.BoundaryCapacity

/-! # Residual states of concrete regular path frames

Deleting all regular items removes exactly the internal path options and the
incident boundary dimers. These lemmas translate that finite-set description
into the hypotheses of the boundary capacity table.
-/
namespace AlgorithmX
open State
attribute [local instance] Classical.propDecidable

/-- Every column support splits into surviving and deleted options. -/
theorem State.degree_reduce_add_deleted_support (I : State) (Q : Row) (y : ℕ) :
    (I.reduce Q).degree y + ((I.neighborhood Q).filter (y ∈ ·)).card = I.degree y := by
  have h₁ : (I.reduce Q).support y = (I.support y).filter (Disjoint · Q) := by
    ext A
    simp only [mem_support,mem_reduce_rows,Finset.mem_filter]
    tauto
  have h₂ : (I.neighborhood Q).filter (y ∈ ·) =
      (I.support y).filter (fun A => ¬ Disjoint A Q) := by
    ext A
    simp only [mem_support,mem_neighborhood,Finset.mem_filter]
    tauto
  unfold degree
  rw [h₁,h₂]
  exact Finset.card_filter_add_card_filter_not (s := I.support y) (Disjoint · Q)

theorem headEdge_item {u : ℕ} {xs : List ℕ} {A : Row}
    (hA : A ∈ headEdge u xs) : u ∈ A ∧ A ⊆ insert u xs.toFinset := by
  cases xs with
  | nil => simp [headEdge] at hA
  | cons v xs =>
    have he : A = {u,v} := by simpa [headEdge] using hA
    simp [he]

theorem headEdge_row_card {u : ℕ} {xs : List ℕ} (hu : u ∉ xs) {A : Row}
    (hA : A ∈ headEdge u xs) : A.card = 2 := by
  cases xs with
  | nil => simp [headEdge] at hA
  | cons v xs =>
    have he : A = {u,v} := by simpa [headEdge] using hA
    have huv : u ≠ v := fun h => hu (by simp [h])
    simp [he,huv]

theorem boundaryOptions_row_subset {u z : ℕ} {xs : List ℕ} {A : Row}
    (hA : A ∈ boundaryOptions u z xs) : A ⊆ insert u (insert z xs.toFinset) := by
  rcases Finset.mem_union.mp hA with hA | hA
  · have h := headBoundaryOptions_row hA
    simpa only [List.toFinset_reverse] using h.trans (Finset.subset_insert u _)
  · exact (headEdge_item hA).2.trans (Finset.insert_subset_insert u (Finset.subset_insert z _))

/-- An outside boundary occurs only in its incident dimer, unless the two
boundary labels coincide. -/
theorem boundaryOptions_filter_left {u z : ℕ} {xs : List ℕ}
    (hu : u ∉ xs) (huz : u ≠ z) :
    (boundaryOptions u z xs).filter (u ∈ ·) = headEdge u xs := by
  ext A
  constructor
  · rintro h
    obtain ⟨hA,huA⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_union.mp hA with hA | hA
    · rcases Finset.mem_union.mp hA with hA | hA
      · exact False.elim (hu (by simpa only [List.toFinset_reverse,List.mem_toFinset] using
          ((pathOptions_row hA).2 huA)))
      · have hh := (headEdge_item hA).2 huA
        simp only [Finset.mem_insert,List.toFinset_reverse,List.mem_toFinset] at hh
        exact False.elim (hh.elim huz hu)
    · exact hA
  · intro hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hA,(headEdge_item hA).1⟩

theorem boundaryOptions_swap (u z : ℕ) (xs : List ℕ) :
    boundaryOptions u z xs = boundaryOptions z u xs.reverse := by
  unfold boundaryOptions headBoundaryOptions
  rw [List.reverse_reverse,pathOptions_reverse]
  ac_rfl

theorem boundaryOptions_filter_coincident {u : ℕ} {xs : List ℕ} (hu : u ∉ xs) :
    (boundaryOptions u u xs).filter (u ∈ ·) = headEdge u xs ∪ headEdge u xs.reverse := by
  ext A
  simp only [Finset.mem_filter,Finset.mem_union,boundaryOptions,headBoundaryOptions]
  constructor
  · rintro ⟨(hA | hA) | hA,huA⟩
    · exact False.elim (hu (by simpa only [List.toFinset_reverse,List.mem_toFinset] using
        ((pathOptions_row hA).2 huA)))
    · exact Or.inr hA
    · exact Or.inl hA
  · rintro (hA | hA)
    · exact ⟨Or.inr hA,(headEdge_item hA).1⟩
    · exact ⟨Or.inl (Or.inr hA),(headEdge_item hA).1⟩

theorem path_frame_boundary_mem {I : State} (hI : I.WellFormed) {u z : ℕ}
    {xs : List ℕ} (hne : xs ≠ []) (hu : u ∉ xs)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs) :
    u ∈ (I.reduce xs.toFinset).items := by
  have hc := headEdge_card u xs hne
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (show 0 < (headEdge u xs).card by omega)
  have hm : A ∈ I.neighborhood xs.toFinset := by
    rw [hframe]
    exact Finset.mem_union_right _ hA
  exact Finset.mem_sdiff.mpr ⟨(hI A (mem_neighborhood.mp hm).1).2 (headEdge_item hA).1,
    by simpa using hu⟩

theorem path_frame_degree_left {I : State} {u z : ℕ} {xs : List ℕ}
    (hne : xs ≠ []) (hu : u ∉ xs) (huz : u ≠ z)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs) :
    (I.reduce xs.toFinset).degree u + 1 = I.degree u := by
  have h := I.degree_reduce_add_deleted_support xs.toFinset u
  rw [hframe,boundaryOptions_filter_left hu huz,headEdge_card u xs hne] at h
  exact h

theorem path_frame_degree_right {I : State} {u z : ℕ} {xs : List ℕ}
    (hne : xs ≠ []) (hz : z ∉ xs) (huz : u ≠ z)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs) :
    (I.reduce xs.toFinset).degree z + 1 = I.degree z := by
  have hf : I.neighborhood xs.reverse.toFinset = boundaryOptions z u xs.reverse := by
    rw [List.toFinset_reverse,hframe,boundaryOptions_swap]
  simpa only [List.toFinset_reverse] using
    path_frame_degree_left (by simpa using hne) (by simpa using hz) (Ne.symm huz) hf

theorem path_frame_degree_coincident {I : State} {u : ℕ} {xs : List ℕ}
    (hne : xs ≠ []) (hu : u ∉ xs)
    (hedges : Disjoint (headEdge u xs) (headEdge u xs.reverse))
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u u xs) :
    (I.reduce xs.toFinset).degree u + 2 = I.degree u := by
  have h := I.degree_reduce_add_deleted_support xs.toFinset u
  rw [hframe,boundaryOptions_filter_coincident hu,Finset.card_union_of_disjoint hedges,
    headEdge_card u xs hne,headEdge_card u xs.reverse (by simpa using hne)] at h
  exact h

theorem path_frame_support_unchanged {I : State} {u z y : ℕ} {xs : List ℕ}
    (hy : y ∉ xs) (hyu : y ≠ u) (hyz : y ≠ z)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs) :
    (I.reduce xs.toFinset).support y = I.support y := by
  apply support_reduce_unchanged
  intro A hA hyA
  rw [hframe] at hA
  have hm := boundaryOptions_row_subset hA hyA
  simp only [Finset.mem_insert,List.mem_toFinset] at hm
  exact hm.elim hyu (fun h => h.elim hyz hy)

theorem path_frame_other_high {I : State} {u z : ℕ} {xs : List ℕ}
    (hhigh : I.HighFrontier)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs) :
    ∀ y ∈ (I.reduce xs.toFinset).items, y ≠ u → y ≠ z →
      3 ≤ (I.reduce xs.toFinset).degree y := by
  intro y hy hyu hyz
  obtain ⟨hyI,hyQ⟩ := Finset.mem_sdiff.mp hy
  change 3 ≤ ((I.reduce xs.toFinset).support y).card
  rw [path_frame_support_unchanged (by simpa using hyQ) hyu hyz hframe]
  exact hhigh y hyI

/-- A degree-three nonregular boundary cannot have a singleton and a residual
second dimer when every deleted option is also a dimer. -/
theorem boundaryIrregular_of_deleted_dimers {I : State} {Q : Row} {u : ℕ}
    (hu : u ∈ I.items) (h3 : I.degree u = 3) (hnreg : ¬ I.Regular u)
    (h2 : (I.reduce Q).degree u = 2)
    (hdel : ∀ A ∈ I.neighborhood Q, u ∈ A → A.card = 2) :
    BoundaryIrregular (I.reduce Q) u := by
  intro hsingle A hA hAne
  have huA := (mem_support.mp hA).2
  have hAgt : 1 < A.card := by
    by_contra hn
    have hle : A.card ≤ 1 := by omega
    have he : ({u} : Row) = A := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr huA) (by simpa using hle)
    exact hAne he.symm
  by_contra hlarge
  have hA2 : A.card = 2 := by omega
  apply hnreg
  refine ⟨hu,h3,reduce_rows_subset I Q hsingle,?_⟩
  have hsub : ({{u},A} : Finset Row) ⊆ (I.reduce Q).support u := by
    intro B hB
    rcases Finset.mem_insert.mp hB with hB | hB
    · subst B
      exact mem_support.mpr ⟨hsingle,by simp⟩
    · have he : B = A := Finset.mem_singleton.mp hB
      simpa [he] using hA
  have hs : (I.reduce Q).support u = {{u},A} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    change (I.reduce Q).degree u ≤ _
    rw [h2]
    simp [Ne.symm hAne]
  intro B hB hBne
  by_cases hd : Disjoint B Q
  · have hBJ : B ∈ (I.reduce Q).support u :=
      mem_support.mpr ⟨mem_reduce_rows.mpr ⟨(mem_support.mp hB).1,hd⟩,(mem_support.mp hB).2⟩
    rw [hs] at hBJ
    have he : B = A := by simpa [hBne] using hBJ
    simpa [he] using hA2
  · exact hdel B (mem_neighborhood.mpr ⟨(mem_support.mp hB).1,hd⟩) (mem_support.mp hB).2

theorem path_frame_irregular_left {I : State} (hI : I.WellFormed) {u z : ℕ}
    {xs : List ℕ} (hne : xs ≠ []) (hu : u ∉ xs) (huz : u ≠ z)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs)
    (hnreg : ¬ I.Regular u) (h2 : (I.reduce xs.toFinset).degree u = 2) :
    BoundaryIrregular (I.reduce xs.toFinset) u := by
  have hmem := path_frame_boundary_mem hI hne hu hframe
  have hdeg := path_frame_degree_left hne hu huz hframe
  apply boundaryIrregular_of_deleted_dimers (Finset.mem_sdiff.mp hmem).1 (by omega) hnreg h2
  intro A hA huA
  have hm : A ∈ (boundaryOptions u z xs).filter (u ∈ ·) := by
    rw [← hframe]
    exact Finset.mem_filter.mpr ⟨hA,huA⟩
  rw [boundaryOptions_filter_left hu huz] at hm
  exact headEdge_row_card hu hm

theorem path_frame_irregular_right {I : State} (hI : I.WellFormed) {u z : ℕ}
    {xs : List ℕ} (hne : xs ≠ []) (hz : z ∉ xs) (huz : u ≠ z)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs)
    (hnreg : ¬ I.Regular z) (h2 : (I.reduce xs.toFinset).degree z = 2) :
    BoundaryIrregular (I.reduce xs.toFinset) z := by
  have hf : I.neighborhood xs.reverse.toFinset = boundaryOptions z u xs.reverse := by
    rw [List.toFinset_reverse,hframe,boundaryOptions_swap]
  simpa only [List.toFinset_reverse] using path_frame_irregular_left hI
    (by simpa using hne) (by simpa using hz) (Ne.symm huz) hf hnreg
    (by simpa only [List.toFinset_reverse] using h2)

/-- Two low boundary columns are distinct from every unchanged high column.
Only their mutual distinction has to be checked after the deletion. -/
theorem path_frame_distinct_columns {I : State} {u z : ℕ} {xs : List ℕ}
    (hcols : I.DistinctColumns) (hhigh : I.HighFrontier)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs)
    (hdu : (I.reduce xs.toFinset).degree u = 2)
    (hdz : (I.reduce xs.toFinset).degree z = 2)
    (hne : (I.reduce xs.toFinset).support u ≠ (I.reduce xs.toFinset).support z) :
    (I.reduce xs.toFinset).DistinctColumns := by
  let J := I.reduce xs.toFinset
  have hhi := path_frame_other_high hhigh hframe
  intro v hv w hw heq
  have hdeg : J.degree v = J.degree w := congrArg Finset.card heq
  dsimp [J] at hdeg
  have hunch : ∀ y ∈ J.items, y ≠ u → y ≠ z → J.support y = I.support y := by
    intro y hy hyu hyz
    exact path_frame_support_unchanged
      (by simpa using (Finset.mem_sdiff.mp hy).2) hyu hyz hframe
  by_cases hvu : v = u
  · subst v
    by_cases hwu : w = u
    · exact hwu.symm
    by_cases hwz : w = z
    · subst w
      exact False.elim (hne heq)
    · have hh := hhi w hw hwu hwz
      omega
  by_cases hvz : v = z
  · subst v
    by_cases hwz : w = z
    · exact hwz.symm
    by_cases hwu : w = u
    · subst w
      exact False.elim (hne heq.symm)
    · have hh := hhi w hw hwu hwz
      omega
  have hvhigh := hhi v hv hvu hvz
  by_cases hwu : w = u
  · subst w
    omega
  by_cases hwz : w = z
  · subst w
    omega
  apply hcols v (Finset.mem_sdiff.mp hv).1 w (Finset.mem_sdiff.mp hw).1
  exact (hunch v hv hvu hvz).symm.trans (heq.trans (hunch w hw hwu hwz))

theorem path_frame_distinct_columns_of_disjoint {I : State} {u z : ℕ} {xs : List ℕ}
    (hcols : I.DistinctColumns) (hhigh : I.HighFrontier)
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u z xs)
    (hdu : (I.reduce xs.toFinset).degree u = 2)
    (hdz : (I.reduce xs.toFinset).degree z = 2)
    (hdis : Disjoint ((I.reduce xs.toFinset).support u) ((I.reduce xs.toFinset).support z)) :
    (I.reduce xs.toFinset).DistinctColumns := by
  apply path_frame_distinct_columns hcols hhigh hframe hdu hdz
  intro he
  rw [he] at hdis
  have he₀ : (I.reduce xs.toFinset).support z = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun A hA => Finset.disjoint_left.mp hdis hA hA)
  change ((I.reduce xs.toFinset).support z).card = 2 at hdz
  rw [he₀] at hdz
  simp at hdz

/-- Distinct incident dimers at a coincident boundary require at least two
internal path vertices. -/
theorem path_frame_coincident_length {u : ℕ} {xs : List ℕ} (hne : xs ≠ [])
    (hedges : Disjoint (headEdge u xs) (headEdge u xs.reverse)) : 2 ≤ xs.length := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons v xs =>
    cases xs with
    | nil => simp [headEdge] at hedges
    | cons w ys => simp

/-- At a coincident boundary of residual degree one, nonregularity forces a
second item in the sole remaining row. Every such item retains degree at least
three, since it lies outside the deleted path and is not the boundary. -/
theorem path_frame_coincident_forced {I : State} (hI : I.WellFormed)
    (hhigh : I.HighFrontier) {u : ℕ} {xs : List ℕ}
    (hne : xs ≠ []) (hu : u ∉ xs)
    (hedges : Disjoint (headEdge u xs) (headEdge u xs.reverse))
    (hframe : I.neighborhood xs.toFinset = boundaryOptions u u xs)
    (hnreg : ¬ I.Regular u) (h1 : (I.reduce xs.toFinset).degree u = 1) :
    ∃ B w, (I.reduce xs.toFinset).support u = {B} ∧ w ∈ B ∧
      3 ≤ (I.reduce xs.toFinset).degree w := by
  obtain ⟨B,hB⟩ := Finset.card_eq_one.mp h1
  have hBs : B ∈ (I.reduce xs.toFinset).support u := by rw [hB]; simp
  have huB := (mem_support.mp hBs).2
  have hBrow := (mem_support.mp hBs).1
  have hmem := path_frame_boundary_mem hI hne hu hframe
  have hdrop := path_frame_degree_coincident hne hu hedges hframe
  have hnot : B ≠ {u} := by
    intro he
    apply hnreg
    refine ⟨(Finset.mem_sdiff.mp hmem).1,by omega,?_,?_⟩
    · rw [← he]
      exact reduce_rows_subset I xs.toFinset hBrow
    · intro A hA hAne
      by_cases hd : Disjoint A xs.toFinset
      · have hm : A ∈ (I.reduce xs.toFinset).support u :=
          mem_support.mpr ⟨mem_reduce_rows.mpr ⟨(mem_support.mp hA).1,hd⟩,
            (mem_support.mp hA).2⟩
        rw [hB,he] at hm
        exact False.elim (hAne (Finset.mem_singleton.mp hm))
      · have hm : A ∈ (boundaryOptions u u xs).filter (u ∈ ·) := by
          rw [← hframe]
          exact Finset.mem_filter.mpr
            ⟨mem_neighborhood.mpr ⟨(mem_support.mp hA).1,hd⟩,(mem_support.mp hA).2⟩
        rw [boundaryOptions_filter_coincident hu] at hm
        rcases Finset.mem_union.mp hm with hm | hm
        · exact headEdge_row_card hu hm
        · exact headEdge_row_card (by simpa only [List.mem_reverse] using hu) hm
  have hnsub : ¬ B ⊆ {u} := by
    intro hs
    exact hnot (Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr huB))
  obtain ⟨w,hwB,hwu⟩ := Finset.not_subset.mp hnsub
  have hwu' : w ≠ u := by simpa using hwu
  have hw : w ∈ (I.reduce xs.toFinset).items :=
    ((reduce_wellFormed hI xs.toFinset) B hBrow).2 hwB
  exact ⟨B,w,hB,hwB,path_frame_other_high hhigh hframe w hw hwu' hwu'⟩

end AlgorithmX
