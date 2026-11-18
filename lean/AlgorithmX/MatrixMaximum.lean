import AlgorithmX.EmptyRows

/-! The worst-case function for literal finite zero-one matrices. An all-zero
row is permitted, and columns must be distinct. -/
namespace AlgorithmX
open State

/-- Inputs with exactly n distinct rows and distinct columns. Unlike `attainable`,
this definition permits an empty row, which the algorithm never selects. -/
def matrixAttainable (n : ℕ) : Set ℕ := {m | ∃ I : State,
  (∀ A ∈ I.rows, A ⊆ I.items) ∧ I.DistinctColumns ∧
    I.rows.card = n ∧ worstNodes I = m}

noncomputable def matrixT (n : ℕ) : ℕ := sSup (matrixAttainable n)

theorem attainable_subset_matrixAttainable (n : ℕ) : attainable n ⊆ matrixAttainable n := by
  rintro m ⟨I,hI,hcols,hn,hm⟩
  exact ⟨I,fun A hA => (hI A hA).2,hcols,hn,hm⟩

theorem matrixAttainable_nonempty (n : ℕ) : (matrixAttainable n).Nonempty :=
  (attainable_nonempty n).mono (attainable_subset_matrixAttainable n)

theorem matrixAttainable_bddAbove (n : ℕ) : BddAbove (matrixAttainable n) := by
  refine ⟨2^n,?_⟩
  rintro m ⟨I,_,_,hn,rfl⟩
  simpa only [hn] using worstNodes_le_two_pow I

theorem T_le_matrixT (n : ℕ) : T n ≤ matrixT n :=
  csSup_le_csSup (matrixAttainable_bddAbove n) (attainable_nonempty n)
    (attainable_subset_matrixAttainable n)

theorem matrixT_sharp_lower_bound (n : ℕ) : 7^(n/8) ≤ matrixT n :=
  (sharp_lower_bound n).trans (T_le_matrixT n)

theorem matrixT_upper_from_root_bound (hroot : UniversalRootBound Constants.alpha) (n : ℕ) :
    (matrixT n : ℝ) ≤ ((n+1:ℕ):ℝ)^3 * Constants.alpha^n := by
  have hmem : matrixT n ∈ matrixAttainable n :=
    Nat.sSup_mem (matrixAttainable_nonempty n) (matrixAttainable_bddAbove n)
  obtain ⟨I,hsub,_,hcard,hworst⟩ := hmem
  obtain ⟨t,ht⟩ := exists_tree_nodes_eq_worstNodes I
  obtain ⟨hH,hi,hc,hbE,hEc,hpb,hpE⟩ :=
    Constants.phase_constant_order Constants.alpha_pos Constants.alpha_pow_eight
  have h := t.nodes_le_polynomial_allow_empty Constants.alpha_gt_one.le hH.le hc.le hroot hsub
  simpa only [ht,hworst,hcard] using h

end AlgorithmX
