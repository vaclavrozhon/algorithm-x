import AlgorithmX.Components

namespace AlgorithmX
open State

/-- Admissible states with no empty columns; this is convenient for combining
independent lower-bound examples. -/
def Good (I : State) : Prop := I.WellFormed ∧ I.DistinctColumns ∧ I.NoEmptyColumn

theorem fourCycle_good : Good fourCycle := by
  unfold Good State.WellFormed State.DistinctColumns State.NoEmptyColumn
  decide

theorem singletons_good (U : Finset ℕ) : Good (singletons U) := by
  refine ⟨singletons_wellFormed U, singletons_distinctColumns U, ?_⟩
  intro x hx
  simp [State.degree, singletons_support U x hx]

theorem singletons_cover (U : Finset ℕ) :
    (singletons U).IsCover (singletons U).rows := by
  refine ⟨⟨Finset.Subset.refl _, ?_⟩, ?_⟩
  · intro A hA B hB hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hz : z = x := Finset.mem_singleton.mp hz
    have hz' : z = y := Finset.mem_singleton.mp hz'
    exact hne (congrArg (fun t : ℕ => ({t} : Row)) (hz.symm.trans hz'))
  · ext x
    simp [State.covered, singletons]

theorem one_le_singletons_covers (U : Finset ℕ) : 1 ≤ (singletons U).covers.card := by
  exact Finset.card_pos.mpr ⟨_, State.mem_covers.mpr (singletons_cover U)⟩

theorem disjoint_shift (I J : State) :
    Disjoint I.items (J.relabel (fun y => I.items.sup id + 1 + y)).items := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx'
  have hle : x ≤ I.items.sup id := Finset.le_sup (f := id) hx
  omega

/-- Attach a fresh four-cycle, adding eight rows and multiplying the cover count
by at least seven. The labels are chosen above all old item labels. -/
theorem extend_by_fourCycle {I : State} (hI : Good I) :
    ∃ J : State, Good J ∧ J.rows.card = I.rows.card + 8 ∧
      I.covers.card * 7 ≤ J.covers.card := by
  let f := fun y => I.items.sup id + 1 + y
  have hf : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  let C := fourCycle.relabel f
  have hC : Good C := ⟨State.relabel_wellFormed fourCycle_good.1 f,
    State.relabel_distinctColumns fourCycle_good.2.1 hf,
    State.relabel_noEmpty fourCycle_good.2.2 hf⟩
  have hd : Disjoint I.items C.items := disjoint_shift I fourCycle
  refine ⟨I.sumState C, ⟨State.sumState_wellFormed hI.1 hC.1,
    State.sumState_distinctColumns hI.1 hC.1 hd hI.2.1 hC.2.1 hI.2.2 hC.2.2,
    State.sumState_noEmpty hI.1 hC.1 hd hI.2.2 hC.2.2⟩, ?_, ?_⟩
  · rw [State.sumState_rows_card hI.1 hC.1 hd]
    change I.rows.card + (fourCycle.relabel f).rows.card = I.rows.card + 8
    rw [State.relabel_rows_card _ hf, fourCycle_rows]
  · have hc : 7 ≤ C.covers.card := by
      simpa only [fourCycle_covers] using State.covers_card_le_relabel fourCycle hf
    exact (Nat.mul_le_mul_left I.covers.card hc).trans
      (State.covers_card_mul_le hI.1 hC.1 hd)

/-- Explicit admissible lower-bound instances for every row count. -/
theorem lower_bound_instances (n : ℕ) :
    ∃ I : State, Good I ∧ I.rows.card = n ∧ 7 ^ (n / 8) ≤ I.covers.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · refine ⟨singletons (Finset.range n), singletons_good _, ?_, ?_⟩
      · simp [singletons_card]
      · rw [Nat.div_eq_of_lt hn, pow_zero]
        exact one_le_singletons_covers _
    · have hlt : n - 8 < n := by omega
      obtain ⟨I,hI,hi,hcount⟩ := ih (n-8) hlt
      obtain ⟨J,hJ,hj,hcover⟩ := extend_by_fourCycle hI
      refine ⟨J,hJ,?_,?_⟩
      · omega
      · have hdiv : n / 8 = (n-8)/8 + 1 := by omega
        rw [hdiv,pow_succ]
        exact (Nat.mul_le_mul_right 7 hcount).trans hcover

/-- The sharp lower exponential bound holds for the actual worst-case function. -/
theorem sharp_lower_bound (n : ℕ) : 7 ^ (n / 8) ≤ T n := by
  obtain ⟨I,hI,hn,hcovers⟩ := lower_bound_instances n
  obtain ⟨t,ht⟩ := exists_tree_nodes_eq_worstNodes I
  have hnodes := t.covers_card_le_nodes hI.1
  have hmax := worstNodes_le_T hI.1 hI.2.1
  rw [hn] at hmax
  omega

end AlgorithmX
