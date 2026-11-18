import AlgorithmX.SearchTree
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite evaluator which maximizes independently over every legal tie. -/
namespace AlgorithmX
open State

instance (I : State) (x : ℕ) : Decidable (I.Minimum x) := by
  unfold Minimum
  infer_instance

/-- The fuel is a technical recursion bound. If it exceeds the available row
count, all branches reach their actual successful or failed leaf. -/
def worstNodesFuel : ℕ → State → ℕ
  | 0, _ => 1
  | fuel + 1, I =>
      if I.items = ∅ then 1 else
        I.items.sup fun x =>
          if I.Minimum x then
            1 + ∑ A ∈ I.support x, worstNodesFuel fuel (I.reduce A)
          else 0

def worstNodes (I : State) : ℕ := worstNodesFuel (I.rows.card + 1) I

/-- The evaluator bounds every actual complete tree, including arbitrary
history-dependent choices between tied minimum columns. -/
theorem SearchTree.nodes_le_worstNodesFuel {I : State} (t : SearchTree I)
    (fuel : ℕ) (hfuel : I.rows.card < fuel) :
    t.nodes ≤ worstNodesFuel fuel I := by
  induction fuel generalizing I with
  | zero => omega
  | succ fuel ih =>
    cases t with
    | success I he => simp [SearchTree.nodes, worstNodesFuel, he]
    | branch I x hx children =>
      have hne : I.items ≠ ∅ := Finset.ne_empty_of_mem hx.1
      rw [worstNodesFuel, if_neg hne]
      apply Finset.le_sup_of_le hx.1
      rw [if_pos hx, SearchTree.nodes_branch]
      apply Nat.add_le_add_left
      rw [← Finset.sum_coe_sort (I.support x) (fun A => worstNodesFuel fuel (I.reduce A))]
      apply Finset.sum_le_sum
      intro A _
      apply ih (children A)
      have hlt := State.reduce_card_lt_of_mem_support A.property
      omega

theorem SearchTree.nodes_le_worstNodes {I : State} (t : SearchTree I) :
    t.nodes ≤ worstNodes I :=
  t.nodes_le_worstNodesFuel _ (Nat.lt_succ_self _)

/-- The maximum used by the evaluator is attained by a real complete tree. -/
theorem exists_tree_nodes_eq_worstNodesFuel (I : State) (fuel : ℕ)
    (hfuel : I.rows.card < fuel) :
    ∃ t : SearchTree I, t.nodes = worstNodesFuel fuel I := by
  classical
  induction fuel generalizing I with
  | zero => omega
  | succ fuel ih =>
    by_cases he : I.items = ∅
    · exact ⟨.success I he, by simp [SearchTree.nodes, worstNodesFuel, he]⟩
    · let value := fun x => if I.Minimum x then
          1 + ∑ A ∈ I.support x, worstNodesFuel fuel (I.reduce A) else 0
      obtain ⟨x,hx,hmax⟩ := Finset.exists_mem_eq_sup I.items
        (Finset.nonempty_iff_ne_empty.mpr he) value
      have hpos : 0 < worstNodesFuel (fuel + 1) I := by
        obtain ⟨t⟩ := SearchTree.exists_tree I
        exact lt_of_lt_of_le t.nodes_pos (t.nodes_le_worstNodesFuel _ hfuel)
      have hminimum : I.Minimum x := by
        by_contra hm
        have hz : worstNodesFuel (fuel + 1) I = 0 := by
          simpa [worstNodesFuel, he, value, hm] using hmax
        omega
      have hc : ∀ A : {A // A ∈ I.support x},
          ∃ t : SearchTree (I.reduce A.val),
            t.nodes = worstNodesFuel fuel (I.reduce A.val) := by
        intro A
        apply ih
        have hlt := State.reduce_card_lt_of_mem_support A.property
        omega
      let children := fun A => Classical.choose (hc A)
      refine ⟨.branch I x hminimum children, ?_⟩
      rw [SearchTree.nodes_branch, worstNodesFuel, if_neg he]
      change 1 + _ = I.items.sup value
      rw [hmax]
      dsimp [value]
      rw [if_pos hminimum]
      congr 1
      rw [← Finset.sum_coe_sort (I.support x) (fun A => worstNodesFuel fuel (I.reduce A))]
      apply Finset.sum_congr rfl
      intro A _
      exact Classical.choose_spec (hc A)

theorem exists_tree_nodes_eq_worstNodes (I : State) :
    ∃ t : SearchTree I, t.nodes = worstNodes I :=
  exists_tree_nodes_eq_worstNodesFuel I _ (Nat.lt_succ_self _)

/-- Four singletons and the four edges of a cycle. -/
def fourCycle : State :=
  ⟨{0,1,2,3}, {{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,3}}⟩

theorem fourCycle_rows : fourCycle.rows.card = 8 := by decide

theorem fourCycle_wellFormed : fourCycle.WellFormed := by unfold State.WellFormed; decide

theorem fourCycle_nodes : worstNodes fourCycle = 16 := by decide

end AlgorithmX
