import AlgorithmX.RootPhases
import AlgorithmX.ColumnQuotient

namespace AlgorithmX
open State

/-- Identifying duplicate columns preserves the entire root-phase sum, including
its specified pivot. The pivot is relabelled if its column is erased. -/
theorem rootCapacity_eraseItem (a : ℝ) {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (z : ℕ) :
    rootCapacity a (I.eraseItem y) (quotientPivot x y z) = rootCapacity a I z := by
  classical
  unfold rootCapacity
  rw [← Finset.sum_coe_sort (I.support z)]
  rw [← Finset.sum_coe_sort ((I.eraseItem y).support (quotientPivot x y z))]
  let e := State.eraseSupportEquiv hxy hd z
  calc
    _ = ∑ A : {A // A ∈ I.support z},
        phaseCapacity (exponentialWeight a) ((I.eraseItem y).reduce (e A).val) :=
      (Equiv.sum_comp e (fun B => phaseCapacity (exponentialWeight a)
        ((I.eraseItem y).reduce B.val))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      change phaseCapacity (exponentialWeight a) ((I.eraseItem y).reduce (A.val.erase y)) = _
      rw [State.eraseItem_reduce hxy hd (State.mem_support.mp A.property).1]
      exact phaseCapacity_eraseItem (fun n => a^n) hxy
        (State.duplicate_reduce hd (State.mem_support.mp A.property).1)

/-- Normalize columns while retaining a chosen minimum pivot, its degree, the
row count, and the actual root capacity. This applies also to residual states. -/
theorem exists_distinct_columns_root (a : ℝ) {I : State} (hI : I.WellFormed)
    {z : ℕ} (hm : I.Minimum z) :
    ∃ J : State, ∃ w : ℕ, J.WellFormed ∧ J.DistinctColumns ∧
      J.rows.card = I.rows.card ∧ J.Minimum w ∧ J.degree w = I.degree z ∧
      rootCapacity a J w = rootCapacity a I z := by
  classical
  generalize hn : I.items.card = n
  induction n using Nat.strong_induction_on generalizing I z with
  | h n ih =>
    by_cases hc : I.DistinctColumns
    · exact ⟨I,z,hI,hc,rfl,hm,rfl,rfl⟩
    · simp only [State.DistinctColumns, not_forall] at hc
      obtain ⟨x,hx,y,hy,hs,hxy⟩ := hc
      have hd : I.Duplicate x y := ⟨iff_of_true hx hy,hs⟩
      have hsmall : (I.eraseItem y).items.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hy
      obtain ⟨J,w,hJ,hcols,hcard,hm',hdeg,hcap⟩ := ih
        (I.eraseItem y).items.card hsmall (State.eraseItem_wellFormed hxy hd hI)
        (State.eraseItem_minimum_map hxy hd hm) rfl
      exact ⟨J,w,hJ,hcols,hcard.trans (State.eraseItem_card hxy hd),hm',
        hdeg.trans (State.eraseItem_degree_map hxy hd z),
        hcap.trans (rootCapacity_eraseItem a hxy hd z)⟩

end AlgorithmX
