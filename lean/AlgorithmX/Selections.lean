import AlgorithmX.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic

/-! # Simultaneous prescriptions of pairwise disjoint rows -/
namespace AlgorithmX
namespace State

/-- The items covered by a finite prescription of rows. -/
def covered (C : Finset Row) : Row := C.biUnion id

/-- Prescribe all rows of `C` simultaneously. -/
def select (I : State) (C : Finset Row) : State := I.reduce (covered C)

/-- A legal simultaneous prescription consists of available, pairwise disjoint rows. -/
def IsSelection (I : State) (C : Finset Row) : Prop :=
  C ⊆ I.rows ∧ (C : Set Row).Pairwise Disjoint

/-- A nonfailed frontier is either success (vacuously) or has all degrees at least three. -/
def HighFrontier (I : State) : Prop := ∀ x ∈ I.items, 3 ≤ I.degree x

@[simp] theorem mem_covered {C : Finset Row} {x : ℕ} :
    x ∈ covered C ↔ ∃ A ∈ C, x ∈ A := by simp [covered]

@[simp] theorem covered_empty : covered ∅ = ∅ := by simp [covered]

@[simp] theorem covered_insert (A : Row) (C : Finset Row) :
    covered (insert A C) = A ∪ covered C := by simp [covered]

@[simp] theorem select_empty (I : State) : I.select ∅ = I := by
  cases I
  simp [select, reduce]

@[simp] theorem select_insert (I : State) (A : Row) (C : Finset Row) :
    I.select (insert A C) = (I.reduce A).select C := by
  simp only [select, covered_insert, reduce_union]

theorem covered_mono {C S : Finset Row} (h : C ⊆ S) : covered C ⊆ covered S := by
  intro x hx
  obtain ⟨A,hA,hx⟩ := mem_covered.mp hx
  exact mem_covered.mpr ⟨A,h hA,hx⟩

theorem selected_remaining_available {I : State} {S C : Finset Row}
    (hS : I.IsSelection S) (hC : C ⊆ S) {A : Row}
    (hA : A ∈ S) (hAC : A ∉ C) : A ∈ (I.select C).rows := by
  apply mem_reduce_rows.mpr
  refine ⟨hS.1 hA, ?_⟩
  unfold covered
  rw [Finset.disjoint_biUnion_right]
  intro B hB
  exact hS.2 hA (hC hB) (by intro e; exact hAC (e.symm ▸ hB))

theorem select_rows_mono {I : State} {C S : Finset Row} (h : C ⊆ S) :
    (I.select S).rows ⊆ (I.select C).rows := by
  intro A hA
  obtain ⟨hA,hd⟩ := mem_reduce_rows.mp hA
  exact mem_reduce_rows.mpr ⟨hA, hd.mono_right (covered_mono h)⟩

theorem select_support_mono {I : State} {C S : Finset Row} (h : C ⊆ S) (x : ℕ) :
    (I.select S).support x ⊆ (I.select C).support x := by
  intro A hA
  obtain ⟨hA,hx⟩ := mem_support.mp hA
  exact mem_support.mpr ⟨select_rows_mono h hA,hx⟩

theorem select_degree_mono {I : State} {C S : Finset Row} (h : C ⊆ S) (x : ℕ) :
    (I.select S).degree x ≤ (I.select C).degree x :=
  Finset.card_le_card (select_support_mono h x)

/-- Any low-degree item left after a prescription must be covered before a
nonfailed frontier extending that prescription can be reached. -/
theorem covered_of_low_degree_frontier {I : State} {C S : Finset Row}
    (hC : C ⊆ S) (hfront : (I.select S).HighFrontier) {x : ℕ}
    (hx : x ∈ (I.select C).items) (hd : (I.select C).degree x ≤ 2) :
    x ∈ covered S := by
  by_contra hnot
  have hxI : x ∈ I.items := (Finset.mem_sdiff.mp hx).1
  have hxS : x ∈ (I.select S).items := Finset.mem_sdiff.mpr ⟨hxI,hnot⟩
  have hhi := hfront x hxS
  have hle := select_degree_mono (I := I) hC x
  omega

/-- A prescription leaving an empty column cannot be extended to a nonfailed frontier. -/
theorem no_frontier_of_empty_column {I : State} {C S : Finset Row}
    (hS : I.IsSelection S) (hC : C ⊆ S) (hfront : (I.select S).HighFrontier)
    {x : ℕ} (hx : x ∈ (I.select C).items) (hd : (I.select C).degree x = 0) : False := by
  obtain ⟨A,hA,hxA⟩ := mem_covered.mp (covered_of_low_degree_frontier hC hfront hx (by omega))
  have hAC : A ∉ C := by
    intro hAC
    exact (Finset.mem_sdiff.mp hx).2 (mem_covered.mpr ⟨A,hAC,hxA⟩)
  have hsupp : A ∈ (I.select C).support x :=
    mem_support.mpr ⟨selected_remaining_available hS hC hA hAC,hxA⟩
  have hpos : 0 < (I.select C).degree x := Finset.card_pos.mpr ⟨A,hsupp⟩
  omega

/-- Every nonfailed frontier extending a prescription also selects every row
newly forced by that prescription. This is the central equality of candidate
sets in the conditioning induction. -/
theorem forced_row_selected {I : State} {C S : Finset Row}
    (hS : I.IsSelection S) (hC : C ⊆ S) (hfront : (I.select S).HighFrontier)
    {x : ℕ} {B : Row} (hx : x ∈ (I.select C).items)
    (hforced : (I.select C).support x = {B}) : B ∈ S := by
  have hd : (I.select C).degree x ≤ 2 := by simp [degree,hforced]
  obtain ⟨A,hA,hxA⟩ := mem_covered.mp (covered_of_low_degree_frontier hC hfront hx hd)
  have hAC : A ∉ C := by
    intro hAC
    exact (Finset.mem_sdiff.mp hx).2 (mem_covered.mpr ⟨A,hAC,hxA⟩)
  have hsupp : A ∈ (I.select C).support x :=
    mem_support.mpr ⟨selected_remaining_available hS hC hA hAC,hxA⟩
  rw [hforced, Finset.mem_singleton] at hsupp
  exact hsupp ▸ hA

theorem selection_insert_of_reduced {I : State} {A : Row} {S : Finset Row}
    (hA : A ∈ I.rows) (hS : (I.reduce A).IsSelection S) :
    I.IsSelection (insert A S) := by
  constructor
  · intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hA
    · exact (mem_reduce_rows.mp (hS.1 hB)).1
  · intro B hB D hD hne
    have hb : B = A ∨ B ∈ S := Finset.mem_insert.mp hB
    have hd : D = A ∨ D ∈ S := Finset.mem_insert.mp hD
    rcases hb with rfl | hb
    · rcases hd with rfl | hd
      · exact (hne rfl).elim
      · exact (mem_reduce_rows.mp (hS.1 hd)).2.symm
    · rcases hd with rfl | hd
      · exact (mem_reduce_rows.mp (hS.1 hb)).2
      · exact hS.2 hb hd hne

theorem selection_subset {I : State} {C S : Finset Row}
    (hS : I.IsSelection S) (hC : C ⊆ S) : I.IsSelection C :=
  ⟨hC.trans hS.1, fun _ hA _ hB hne => hS.2 (hC hA) (hC hB) hne⟩

theorem select_insert_comm (I : State) (A : Row) (C : Finset Row) :
    I.select (insert A C) = (I.select C).reduce A := by
  rw [select_insert, select, reduce_comm]
  rfl

theorem select_reduce_comm (I : State) (A : Row) (C : Finset Row) :
    (I.reduce A).select C = (I.select C).reduce A :=
  I.reduce_comm A (covered C)

theorem selection_erase_reduced {I : State} {C : Finset Row} (hC : I.IsSelection C)
    {A : Row} (hA : A ∈ C) : (I.reduce A).IsSelection (C.erase A) := by
  constructor
  · intro B hB
    obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB
    exact mem_reduce_rows.mpr ⟨hC.1 hB, hC.2 hB hA hne⟩
  · exact fun _ hB _ hD hne => hC.2 (Finset.mem_of_mem_erase hB) (Finset.mem_of_mem_erase hD) hne

theorem select_erase_reduced {I : State} {C : Finset Row} {A : Row} (hA : A ∈ C) :
    (I.reduce A).select (C.erase A) = I.select C := by
  rw [← select_insert, Finset.insert_erase hA]

theorem selection_insert_available {I : State} {C : Finset Row} (hC : I.IsSelection C)
    {A : Row} (hA : A ∈ (I.select C).rows) : I.IsSelection (insert A C) := by
  obtain ⟨hAI,hd⟩ := mem_reduce_rows.mp hA
  have hdC : ∀ B ∈ C, Disjoint A B := (Finset.disjoint_biUnion_right _ _ _).mp hd
  constructor
  · exact Finset.insert_subset hAI hC.1
  · intro B hB D hD hne
    have hb : B = A ∨ B ∈ C := Finset.mem_insert.mp hB
    have hd : D = A ∨ D ∈ C := Finset.mem_insert.mp hD
    rcases hb with rfl | hb
    · rcases hd with rfl | hd
      · exact (hne rfl).elim
      · exact hdC D hd
    · rcases hd with rfl | hd
      · exact (hdC B hb).symm
      · exact hC.2 hb hd hne

theorem prescription_available_iff {I : State} {C : Finset Row} (hC : C ⊆ I.rows)
    {A : Row} (hA : A ∈ I.rows) :
    C ⊆ (I.reduce A).rows ↔ A ∈ (I.select C).rows := by
  constructor
  · intro h
    apply mem_reduce_rows.mpr
    refine ⟨hA, (Finset.disjoint_biUnion_right _ _ _).mpr ?_⟩
    intro B hB
    exact (mem_reduce_rows.mp (h hB)).2.symm
  · intro h B hB
    obtain ⟨_,hd⟩ := mem_reduce_rows.mp h
    have hdB := (Finset.disjoint_biUnion_right _ _ _).mp hd B hB
    exact mem_reduce_rows.mpr ⟨hC hB,hdB.symm⟩

end State
end AlgorithmX
