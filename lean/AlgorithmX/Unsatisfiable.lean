import AlgorithmX.Gadget
import AlgorithmX.CoverProduct
import AlgorithmX.LowerBound

/-! An explicit exponentially large complete search with no successful leaf. -/
namespace AlgorithmX
open State

/-- The four three-element subsets of a four-element universe. -/
def unsatFour : State :=
  ⟨{0,1,2,3},{{0,1,2},{0,1,3},{0,2,3},{1,2,3}}⟩

theorem unsatFour_good : Good unsatFour := by
  unfold Good WellFormed DistinctColumns NoEmptyColumn
  decide

theorem unsatFour_high : unsatFour.HighFrontier := by unfold HighFrontier; decide
theorem unsatFour_rows : unsatFour.rows.card = 4 := by decide
theorem unsatFour_covers : unsatFour.covers.card = 0 := by decide
theorem unsatFour_nodes : worstNodes unsatFour = 4 := by decide
theorem fourCycle_high : fourCycle.HighFrontier := by unfold HighFrontier; decide

theorem State.highFrontier_relabel {I : State} (hI : I.HighFrontier)
    {f : ℕ → ℕ} (hf : Function.Injective f) : (I.relabel f).HighFrontier := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  simpa only [relabel_degree I hf] using hI y hy

/-- Attach a fresh square, and process it before any outside column. -/
theorem extend_unsatisfiable_by_square {I : State} (hI : Good I) (hh : I.HighFrontier)
    (hz : I.covers.card=0) (t : SearchTree I) :
    ∃ J, Good J ∧ J.HighFrontier ∧ J.rows.card=I.rows.card+8 ∧ J.covers.card=0 ∧
      ∃ u : SearchTree J, u.nodes=9+7*t.nodes := by
  let f := fun y => I.items.sup id + 1 + y
  have hf : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  let C := fourCycle.relabel f
  have hw : C.WellFormed := relabel_wellFormed fourCycle_wellFormed f
  have hcols : C.DistinctColumns := relabel_distinctColumns fourCycle_good.2.1 hf
  have hno : C.NoEmptyColumn := relabel_noEmpty fourCycle_good.2.2 hf
  have hhigh : C.HighFrontier := highFrontier_relabel fourCycle_high hf
  have hd : Disjoint C.items I.items := (disjoint_shift I fourCycle).symm
  have hsize : C.rows.card=8 := (relabel_rows_card fourCycle hf).trans fourCycle_rows
  refine ⟨sumState C I,⟨sumState_wellFormed hw hI.1,
    sumState_distinctColumns hw hI.1 hd hcols hI.2.1 hno hI.2.2,
    sumState_noEmpty hw hI.1 hd hno hI.2.2⟩,
    highFrontier_sumState hw hI.1 hd hhigh hh,?_,?_,?_⟩
  · rw [sumState_rows_card hw hI.1 hd,hsize]
    omega
  · rw [covers_card_sumState hw hI.1 hd,hz,mul_zero]
  · obtain ⟨u,hu⟩ := component_tree_exists (fourCycle_component_certificate.relabel hf)
      (by decide) hw hI.1 hd hh t
    refine ⟨u,?_⟩
    simpa only [C,componentProfile_relabel 5 fourCycle hf,fourCycle_component_profile] using hu

/-- For every r, r squares followed by the unsatisfiable four-option component
give exactly (11*7^r-3)/2 calls under a legal minimum-column tie policy. -/
theorem unsatisfiable_family (r : ℕ) :
    ∃ I, Good I ∧ I.HighFrontier ∧ I.rows.card=8*r+4 ∧ I.covers.card=0 ∧
      ∃ t : SearchTree I, t.nodes=(11*7^r-3)/2 := by
  have hex (r : ℕ) :
      ∃ I, Good I ∧ I.HighFrontier ∧ I.rows.card=8*r+4 ∧ I.covers.card=0 ∧
        ∃ t : SearchTree I, 2*t.nodes+3=11*7^r := by
    induction r with
    | zero =>
      obtain ⟨t,ht⟩ := exists_tree_nodes_eq_worstNodes unsatFour
      refine ⟨unsatFour,unsatFour_good,unsatFour_high,by simpa using unsatFour_rows,unsatFour_covers,t,?_⟩
      rw [ht,unsatFour_nodes]
      norm_num
    | succ r ih =>
      obtain ⟨I,hI,hh,hrows,hz,t,ht⟩ := ih
      obtain ⟨J,hJ,hhigh,hrowsJ,hzJ,u,hu⟩ := extend_unsatisfiable_by_square hI hh hz t
      refine ⟨J,hJ,hhigh,by omega,hzJ,u,?_⟩
      rw [hu,pow_succ]
      omega
  obtain ⟨I,hI,hh,hrows,hz,t,ht⟩ := hex r
  exact ⟨I,hI,hh,hrows,hz,t,by omega⟩

end AlgorithmX
