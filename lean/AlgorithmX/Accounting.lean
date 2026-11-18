import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accounting for the contracted Algorithm X forest

This file proves an abstract tree theorem. Its hypotheses are explicit local
budget inequalities. Instantiating them for Algorithm X requires the separate
combinatorial phase analysis; this file does not assume that analysis as an axiom.

Weights are real budgets. A contracting node pays a local cost at most `C` times
its weight and passes at most the fraction `ρ` to its children. An exceptional
node has seven children, passes at most its weight, and pays sixteen calls.
Contracting nodes may have no children: failed phases are therefore included.
-/

namespace AlgorithmX

/-- A finite tree whose branching nodes have a finite, indexed family of children. -/
inductive BudgetTree where
  | leaf (weight : ℝ)
  | contract (weight localCost : ℝ) (arity : ℕ) (children : Fin arity → BudgetTree)
  | fourCycle (weight : ℝ) (children : Fin 7 → BudgetTree)

namespace BudgetTree

/-- The root budget. -/
def weight : BudgetTree → ℝ
  | .leaf w => w
  | .contract w _ _ _ => w
  | .fourCycle w _ => w

/-- Total charged calls, including a successful leaf's call. -/
noncomputable def cost : BudgetTree → ℝ
  | .leaf _ => 1
  | .contract _ charge _ children => charge + ∑ i, (children i).cost
  | .fourCycle _ children => 16 + ∑ i, (children i).cost

/-- Local hypotheses for the contracted tree. All weights are at least one.
The contracting-node local cost is allowed to count failed and internal calls. -/
def Valid (ρ C : ℝ) : BudgetTree → Prop
  | .leaf w => 1 ≤ w
  | .contract w charge _ children =>
      1 ≤ w ∧ 0 ≤ charge ∧ charge ≤ C * w ∧
      (∑ i, (children i).weight) ≤ ρ * w ∧ ∀ i, (children i).Valid ρ C
  | .fourCycle w children =>
      1 ≤ w ∧ (∑ i, (children i).weight) ≤ w ∧ ∀ i, (children i).Valid ρ C

/-- A direct potential argument pays for the exceptional seven-child nodes.
The subtraction of three per subtree pays their sixteen local calls. -/
theorem cost_le_potential (t : BudgetTree) {ρ C K : ℝ}
    (hK : 4 ≤ K) (hreserve : C + 3 ≤ K * (1 - ρ))
    (ht : t.Valid ρ C) : t.cost ≤ K * t.weight - 3 := by
  induction t with
  | leaf w =>
      change 1 ≤ K * w - 3
      change 1 ≤ w at ht
      nlinarith
  | contract w charge n children ih =>
      rcases ht with ⟨hw, hlocal0, hlocal, hbudget, hchildren⟩
      have hsum : (∑ i, (children i).cost) ≤
          K * (∑ i, (children i).weight) - 3 * n := by
        calc
          (∑ i, (children i).cost) ≤ ∑ i, (K * (children i).weight - 3) :=
            Finset.sum_le_sum fun i _ => ih i (hchildren i)
          _ = K * (∑ i, (children i).weight) - 3 * n := by
            simp [Finset.sum_sub_distrib, Finset.mul_sum]
            ring
      have hbudget' := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ K by linarith)
      have hres := mul_le_mul_of_nonneg_right hreserve (show 0 ≤ w by linarith)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      change charge + (∑ i, (children i).cost) ≤ K * w - 3
      nlinarith
  | fourCycle w children ih =>
      rcases ht with ⟨hw, hbudget, hchildren⟩
      have hsum : (∑ i, (children i).cost) ≤
          K * (∑ i, (children i).weight) - 21 := by
        calc
          (∑ i, (children i).cost) ≤ ∑ i, (K * (children i).weight - 3) :=
            Finset.sum_le_sum fun i _ => ih i (hchildren i)
          _ = K * (∑ i, (children i).weight) - 21 := by
            simp [Finset.sum_sub_distrib, Finset.mul_sum]
            norm_num
      have hbudget' := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ K by linarith)
      change 16 + (∑ i, (children i).cost) ≤ K * w - 3
      linarith

/-- One explicit admissible constant, independent of tree size. -/
noncomputable def accountingConstant (ρ C : ℝ) : ℝ := (C + 3) / (1 - ρ) + 4

theorem accountingConstant_spec {ρ C : ℝ} (hρ : ρ < 1) (hC : 0 ≤ C) :
    4 ≤ accountingConstant ρ C ∧
      C + 3 ≤ accountingConstant ρ C * (1 - ρ) := by
  have hd : 0 < 1 - ρ := sub_pos.mpr hρ
  have hdiv : 0 ≤ (C + 3) / (1 - ρ) := div_nonneg (by linarith) hd.le
  constructor
  · unfold accountingConstant
    linarith
  · unfold accountingConstant
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hd)]
    nlinarith

/-- The full cost is bounded by an absolute multiple of the root budget. -/
theorem cost_le (t : BudgetTree) {ρ C : ℝ} (hρ : ρ < 1) (hC : 0 ≤ C)
    (ht : t.Valid ρ C) : t.cost ≤ accountingConstant ρ C * t.weight := by
  obtain ⟨hK, hreserve⟩ := accountingConstant_spec hρ hC
  have h := cost_le_potential t hK hreserve ht
  linarith

/-- Forest form, allowing the initial low-degree phase to have several frontier nodes. -/
theorem forest_cost_le {n : ℕ} (trees : Fin n → BudgetTree) {ρ C W : ℝ}
    (hρ : ρ < 1) (hC : 0 ≤ C) (ht : ∀ i, (trees i).Valid ρ C)
    (hW : (∑ i, (trees i).weight) ≤ W) :
    (∑ i, (trees i).cost) ≤ accountingConstant ρ C * W := by
  calc
    (∑ i, (trees i).cost) ≤ ∑ i, accountingConstant ρ C * (trees i).weight :=
      Finset.sum_le_sum fun i _ => cost_le (trees i) hρ hC (ht i)
    _ = accountingConstant ρ C * ∑ i, (trees i).weight := by rw [Finset.mul_sum]
    _ ≤ accountingConstant ρ C * W :=
      mul_le_mul_of_nonneg_left hW (le_trans (by norm_num) (accountingConstant_spec hρ hC).1)

end BudgetTree
end AlgorithmX
