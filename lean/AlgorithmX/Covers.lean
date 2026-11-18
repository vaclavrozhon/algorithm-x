import AlgorithmX.Executable
import AlgorithmX.Selections
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AlgorithmX
namespace State

/-- A legal disjoint selection covering every item exactly once. -/
def IsCover (I : State) (C : Finset Row) : Prop :=
  I.IsSelection C ∧ covered C = I.items

instance (I : State) (C : Finset Row) : Decidable (I.IsCover C) := by
  unfold IsCover IsSelection
  unfold Set.Pairwise
  infer_instance

/-- The finite family of all exact covers. -/
def covers (I : State) : Finset (Finset Row) :=
  I.rows.powerset.filter I.IsCover

@[simp] theorem mem_covers {I : State} {C : Finset Row} :
    C ∈ I.covers ↔ I.IsCover C := by
  simp only [covers, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1.1,h⟩⟩

theorem cover_erase {I : State} {C : Finset Row} {A : Row}
    (hC : I.IsCover C) (hA : A ∈ C) : (I.reduce A).IsCover (C.erase A) := by
  constructor
  · constructor
    · intro B hB
      obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB
      exact mem_reduce_rows.mpr ⟨hC.1.1 hB, hC.1.2 hB hA hne⟩
    · exact fun B hB D hD hne =>
        hC.1.2 (Finset.mem_of_mem_erase hB) (Finset.mem_of_mem_erase hD) hne
  · ext x
    simp only [mem_covered, reduce_items, Finset.mem_sdiff]
    constructor
    · rintro ⟨B,hB,hx⟩
      obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB
      refine ⟨?_, ?_⟩
      · rw [← hC.2]
        exact mem_covered.mpr ⟨B,hB,hx⟩
      · exact Finset.disjoint_left.mp (hC.1.2 hB hA hne) hx
    · rintro ⟨hx,hnot⟩
      rw [← hC.2] at hx
      obtain ⟨B,hB,hx⟩ := mem_covered.mp hx
      refine ⟨B,Finset.mem_erase.mpr ⟨?_,hB⟩,hx⟩
      intro heq
      exact hnot (heq ▸ hx)

theorem cover_has_pivot {I : State} {C : Finset Row} {x : ℕ}
    (hC : I.IsCover C) (hx : x ∈ I.items) :
    ∃ A ∈ C, A ∈ I.support x := by
  rw [← hC.2] at hx
  obtain ⟨A,hA,hx⟩ := mem_covered.mp hx
  exact ⟨A,hA,mem_support.mpr ⟨hC.1.1 hA,hx⟩⟩

end State
namespace SearchTree

/-- Exact selections produced by the successful leaves of a complete tree. -/
def solutions {I : State} : SearchTree I → Finset (Finset Row)
  | .success _ _ => {∅}
  | .branch _ _ _ children =>
      Finset.univ.biUnion fun A => (children A).solutions.image (insert A.val)

theorem cover_mem_solutions {I : State} (t : SearchTree I) (hI : I.WellFormed)
    {C : Finset Row} (hC : I.IsCover C) : C ∈ t.solutions := by
  induction t generalizing C with
  | success I he =>
    have hc : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨x,hx⟩ := (hI A (hC.1.1 hA)).1
      have hi := (hI A (hC.1.1 hA)).2 hx
      simpa [he] using hi
    simp [solutions, hc]
  | branch I x hx children ih =>
    obtain ⟨A,hA,hsupp⟩ := State.cover_has_pivot hC hx.1
    simp only [solutions, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨⟨A,hsupp⟩, Finset.mem_image.mpr ⟨C.erase A, ?_, ?_⟩⟩
    · exact ih ⟨A,hsupp⟩ (State.reduce_wellFormed hI A) (State.cover_erase hC hA)
    · exact Finset.insert_erase hA

theorem solutions_card_le_nodes {I : State} (t : SearchTree I) :
    t.solutions.card ≤ t.nodes := by
  induction t with
  | success I he => simp [solutions, nodes]
  | branch I x hx children ih =>
    calc
      (SearchTree.branch I x hx children).solutions.card
          ≤ ∑ A : {A // A ∈ I.support x},
            ((children A).solutions.image (insert A.val)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ A : {A // A ∈ I.support x}, (children A).solutions.card := by
        exact Finset.sum_le_sum (fun A _ => Finset.card_image_le)
      _ ≤ ∑ A : {A // A ∈ I.support x}, (children A).nodes :=
        Finset.sum_le_sum (fun A _ => ih A)
      _ ≤ (SearchTree.branch I x hx children).nodes := by simp [nodes]

theorem covers_card_le_nodes {I : State} (t : SearchTree I) (hI : I.WellFormed) :
    I.covers.card ≤ t.nodes := by
  apply (Finset.card_le_card ?_).trans t.solutions_card_le_nodes
  intro C hC
  exact t.cover_mem_solutions hI (State.mem_covers.mp hC)

end SearchTree

theorem fourCycle_covers : fourCycle.covers.card = 7 := by decide

end AlgorithmX
