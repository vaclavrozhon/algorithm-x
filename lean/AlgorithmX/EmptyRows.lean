import AlgorithmX.ColumnQuotient
import AlgorithmX.GlobalAssembly

/-! Empty rows are never selected by Algorithm X. This module keeps the literal
matrix convention, in which an all-zero row is allowed, separate from the
nonempty-row convention used in the combinatorial lemmas. -/
namespace AlgorithmX
open State
namespace State

def eraseEmpty (I : State) : State := ⟨I.items,I.rows.erase ∅⟩

theorem eraseEmpty_support (I : State) (x : ℕ) :
    I.eraseEmpty.support x = I.support x := by
  ext A
  simp only [mem_support,eraseEmpty,Finset.mem_erase]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · intro h
    exact ⟨⟨by intro he; simpa [he] using h.2,h.1⟩,h.2⟩

theorem eraseEmpty_degree (I : State) (x : ℕ) :
    I.eraseEmpty.degree x = I.degree x := by
  unfold degree
  rw [eraseEmpty_support]

theorem eraseEmpty_minimum {I : State} {x : ℕ} (hm : I.Minimum x) :
    I.eraseEmpty.Minimum x := by
  refine ⟨hm.1,?_⟩
  intro y hy
  simpa only [eraseEmpty_degree] using hm.2 y hy

theorem eraseEmpty_reduce (I : State) (A : Row) :
    I.eraseEmpty.reduce A = (I.reduce A).eraseEmpty := by
  apply State.ext
  · rfl
  · ext B
    simp only [eraseEmpty,reduce,Finset.mem_filter,Finset.mem_erase]
    tauto

theorem eraseEmpty_wellFormed {I : State}
    (hsub : ∀ A ∈ I.rows, A ⊆ I.items) : I.eraseEmpty.WellFormed := by
  intro A hA
  obtain ⟨hne,hA⟩ := Finset.mem_erase.mp hA
  exact ⟨Finset.nonempty_iff_ne_empty.mpr hne,hsub A hA⟩

end State
namespace SearchTree

/-- Every complete tree, including its failed and forced nodes, survives removal
of an all-zero row with exactly the same number of calls. -/
theorem exists_eraseEmpty_same_nodes {I : State} (t : SearchTree I) :
    ∃ t' : SearchTree I.eraseEmpty, t'.nodes = t.nodes := by
  induction t with
  | success I he => exact ⟨.success I.eraseEmpty he,rfl⟩
  | branch I x hm children ih =>
    let e : {A // A ∈ I.eraseEmpty.support x} ≃ {A // A ∈ I.support x} :=
      Equiv.subtypeEquivRight (fun A => by rw [State.eraseEmpty_support])
    let chosen (A : {A // A ∈ I.support x}) := Classical.choose (ih A)
    have hchosen (A : {A // A ∈ I.support x}) : (chosen A).nodes = (children A).nodes :=
      Classical.choose_spec (ih A)
    let children' (B : {A // A ∈ I.eraseEmpty.support x}) :
        SearchTree (I.eraseEmpty.reduce B.val) :=
      transport (State.eraseEmpty_reduce I B.val).symm (chosen (e B))
    refine ⟨.branch I.eraseEmpty x (State.eraseEmpty_minimum hm) children',?_⟩
    simp only [nodes]
    congr 1
    calc
      (∑ B, (children' B).nodes) = ∑ B, (children (e B)).nodes := by
        apply Finset.sum_congr rfl
        intro B _
        simpa only [children',nodes_transport] using hchosen (e B)
      _ = _ := Equiv.sum_comp e (fun A => (children A).nodes)

/-- The polynomial upper bound also allows all-zero rows in the input matrix. -/
theorem nodes_le_polynomial_allow_empty {a : ℝ} (ha : 1 ≤ a)
    (hH : Constants.H a ≤ 1) (hc : Constants.c a ≤ 1)
    (hroot : UniversalRootBound a) {I : State}
    (hsub : ∀ A ∈ I.rows, A ⊆ I.items) (t : SearchTree I) :
    (t.nodes : ℝ) ≤ ((I.rows.card+1 : ℕ) : ℝ)^3 * a^I.rows.card := by
  obtain ⟨t',ht'⟩ := t.exists_eraseEmpty_same_nodes
  rw [←ht']
  apply (t'.nodes_le_polynomial_from_root_bound ha hH hc hroot
    (State.eraseEmpty_wellFormed hsub)).trans
  have hcard : I.eraseEmpty.rows.card ≤ I.rows.card := Finset.card_le_card (Finset.erase_subset _ _)
  apply mul_le_mul
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_right hcard 1) 3
  · exact pow_le_pow_right₀ ha hcard
  · exact pow_nonneg (le_trans (by norm_num) ha) _
  · positivity

end SearchTree
end AlgorithmX
