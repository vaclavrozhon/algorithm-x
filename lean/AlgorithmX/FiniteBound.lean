import AlgorithmX.Executable
import AlgorithmX.Neighborhood
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A coarse unconditional bound, used to make the global maximum well-defined.
The sharp exponential bound is a separate and substantially stronger claim. -/
namespace AlgorithmX

private theorem branch_two_pow (r k : ℕ) :
    1 + k * 2 ^ r ≤ 2 ^ (r + k) := by
  rw [pow_add]
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hr : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  nlinarith

/-- Every complete Algorithm X tree has at most `2^n` nodes, even without
column distinctness or the minimum-column restriction on its branching counts. -/
theorem SearchTree.nodes_le_two_pow {I : State} (t : SearchTree I) :
    t.nodes ≤ 2 ^ I.rows.card := by
  induction t with
  | success I he =>
    exact Nat.one_le_two_pow
  | branch I x hx children ih =>
    let k := I.degree x
    have hk : k ≤ I.rows.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hchild : ∀ A : {A // A ∈ I.support x},
        (children A).nodes ≤ 2 ^ (I.rows.card - k) := by
      intro A
      apply (ih A).trans
      apply Nat.pow_le_pow_right (by decide)
      have hd := State.reduce_card_add_degree_le A.property
      dsimp [k]
      omega
    calc
      (SearchTree.branch I x hx children).nodes
          = 1 + ∑ A, (children A).nodes := rfl
      _ ≤ 1 + ∑ _A : {A // A ∈ I.support x}, 2 ^ (I.rows.card - k) := by
        exact Nat.add_le_add_left (Finset.sum_le_sum (fun A _ => hchild A)) _
      _ = 1 + k * 2 ^ (I.rows.card - k) := by
        simp [k, State.degree]
      _ ≤ 2 ^ ((I.rows.card - k) + k) := branch_two_pow _ _
      _ = 2 ^ I.rows.card := by rw [Nat.sub_add_cancel hk]

theorem worstNodes_le_two_pow (I : State) : worstNodes I ≤ 2 ^ I.rows.card := by
  obtain ⟨t,ht⟩ := exists_tree_nodes_eq_worstNodes I
  rw [← ht]
  exact t.nodes_le_two_pow

end AlgorithmX
