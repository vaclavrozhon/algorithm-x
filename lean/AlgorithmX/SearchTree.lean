import AlgorithmX.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Complete search trees with arbitrary adaptive minimum-column ties. -/
namespace AlgorithmX
open State

/-- A tree records the actual pivot at every node. A zero-degree pivot has no
children and is therefore a failed leaf. A degree-one pivot retains its unary
node. Thus the definition counts exactly the calls in the question. -/
inductive SearchTree : State → Type
  | success (I : State) (empty : I.items = ∅) : SearchTree I
  | branch (I : State) (x : ℕ) (minimum : I.Minimum x)
      (children : (A : {A // A ∈ I.support x}) → SearchTree (I.reduce A.val)) :
      SearchTree I

namespace SearchTree

def nodes {I : State} : SearchTree I → ℕ
  | .success _ _ => 1
  | .branch _ _ _ children => 1 + ∑ A, (children A).nodes

@[simp] theorem nodes_success (I : State) (h : I.items = ∅) :
    (SearchTree.success I h).nodes = 1 := rfl

@[simp] theorem nodes_branch (I : State) (x : ℕ) (h : I.Minimum x)
    (children : (A : {A // A ∈ I.support x}) → SearchTree (I.reduce A.val)) :
    (SearchTree.branch I x h children).nodes = 1 + ∑ A, (children A).nodes := rfl

theorem nodes_pos {I : State} (t : SearchTree I) : 0 < t.nodes := by
  cases t <;> simp only [nodes] <;> omega

/-- Every finite state has a complete tree; row count is a decreasing measure,
including for malformed inputs containing unused empty rows. -/
theorem exists_tree (I : State) : Nonempty (SearchTree I) := by
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases he : I.items = ∅
    · exact ⟨.success I he⟩
    · obtain ⟨x,hx⟩ := I.exists_minimum (Finset.nonempty_iff_ne_empty.mpr he)
      have hc : ∀ A : {A // A ∈ I.support x}, Nonempty (SearchTree (I.reduce A.val)) := by
        intro A
        apply ih (I.reduce A.val).rows.card
        · simpa [hn] using reduce_card_lt_of_mem_support A.property
        · rfl
      exact ⟨.branch I x hx (fun A => Classical.choice (hc A))⟩

end SearchTree
end AlgorithmX
