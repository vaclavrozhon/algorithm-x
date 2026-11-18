import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic.Tauto

/-!
# Finite states of Algorithm X

Rows are finite sets of natural-number item labels. A state retains the uncovered
items and the currently available rows. A row is deleted, rather than shortened,
when a conflicting row is selected.
-/
namespace AlgorithmX

abbrev Row := Finset ℕ

@[ext] structure State where
  items : Finset ℕ
  rows : Finset Row
  deriving DecidableEq

namespace State

def WellFormed (I : State) : Prop :=
  ∀ A ∈ I.rows, A.Nonempty ∧ A ⊆ I.items

def support (I : State) (x : ℕ) : Finset Row := I.rows.filter (x ∈ ·)

def degree (I : State) (x : ℕ) : ℕ := (I.support x).card

def reduce (I : State) (A : Row) : State :=
  ⟨I.items \ A, I.rows.filter (Disjoint · A)⟩

def Minimum (I : State) (x : ℕ) : Prop :=
  x ∈ I.items ∧ ∀ y ∈ I.items, I.degree x ≤ I.degree y

@[simp] theorem mem_support {I : State} {x : ℕ} {A : Row} :
    A ∈ I.support x ↔ A ∈ I.rows ∧ x ∈ A := by
  simp [support]

@[simp] theorem reduce_items (I : State) (A : Row) :
    (I.reduce A).items = I.items \ A := rfl

@[simp] theorem mem_reduce_rows {I : State} {A B : Row} :
    B ∈ (I.reduce A).rows ↔ B ∈ I.rows ∧ Disjoint B A := by
  simp [reduce]

theorem reduce_rows_subset (I : State) (A : Row) :
    (I.reduce A).rows ⊆ I.rows := Finset.filter_subset _ _

theorem reduce_wellFormed {I : State} (hI : I.WellFormed) (A : Row) :
    (I.reduce A).WellFormed := by
  intro B hB
  obtain ⟨hB, hd⟩ := mem_reduce_rows.mp hB
  refine ⟨(hI B hB).1, ?_⟩
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨(hI B hB).2 hx, Finset.disjoint_left.mp hd hx⟩

theorem reduce_card_lt {I : State} {A : Row}
    (hA : A ∈ I.rows) (hne : A.Nonempty) :
    (I.reduce A).rows.card < I.rows.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨I.reduce_rows_subset A, ?_⟩
  intro heq
  have hm : A ∈ (I.reduce A).rows := heq.symm ▸ hA
  have hd := (mem_reduce_rows.mp hm).2
  obtain ⟨x,hx⟩ := hne
  exact Finset.disjoint_left.mp hd hx hx

theorem reduce_card_lt_of_mem_support {I : State} {x : ℕ} {A : Row}
    (h : A ∈ I.support x) : (I.reduce A).rows.card < I.rows.card := by
  obtain ⟨hA,hx⟩ := mem_support.mp h
  exact reduce_card_lt hA ⟨x,hx⟩

theorem reduce_comm (I : State) (A B : Row) :
    (I.reduce A).reduce B = (I.reduce B).reduce A := by
  apply State.ext
  · ext x; simp only [reduce, Finset.mem_sdiff]; tauto
  · ext C; simp only [reduce, Finset.mem_filter]; tauto

theorem reduce_union (I : State) (A B : Row) :
    I.reduce (A ∪ B) = (I.reduce A).reduce B := by
  apply State.ext
  · ext x; simp only [reduce, Finset.mem_sdiff, Finset.mem_union]; tauto
  · ext C; simp only [reduce, Finset.mem_filter, Finset.disjoint_union_right]; tauto

theorem exists_minimum {I : State} (h : I.items.Nonempty) :
    ∃ x, I.Minimum x := by
  obtain ⟨x,hx,hmin⟩ := I.items.exists_min_image I.degree h
  exact ⟨x,hx,hmin⟩

theorem support_reduce_subset (I : State) (A : Row) (x : ℕ) :
    (I.reduce A).support x ⊆ I.support x := by
  intro B hB
  obtain ⟨hB,hx⟩ := mem_support.mp hB
  exact mem_support.mpr ⟨(mem_reduce_rows.mp hB).1,hx⟩

theorem degree_reduce_le (I : State) (A : Row) (x : ℕ) :
    (I.reduce A).degree x ≤ I.degree x :=
  Finset.card_le_card (support_reduce_subset I A x)

end State
end AlgorithmX
