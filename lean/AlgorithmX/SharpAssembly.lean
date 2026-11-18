import AlgorithmX.FourCycleComponent
import AlgorithmX.SharpPhaseCost
import AlgorithmX.Final

/-! The constant-factor bound for the actual complete search tree. -/
namespace AlgorithmX
open State

theorem sum_child_weights_bound {I : State} {x : ℕ} :
    (∑ A : {A // A ∈ I.support x}, Constants.alpha ^ (I.reduce A.val).rows.card) ≤
      4 * Constants.alpha ^ I.rows.card := by
  have ha := Constants.alpha_gt_one.le
  have ha0 := Constants.alpha_pos
  let k := I.degree x
  have hk : k ≤ I.rows.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsmall (A : {A // A ∈ I.support x}) :
      (I.reduce A.val).rows.card ≤ I.rows.card-k := by
    have h := reduce_card_add_degree_le A.property
    dsimp [k]
    omega
  have hbern := one_add_mul_le_pow (a := (1/4 : ℝ)) (by norm_num) k
  have hquarter : (5/4 : ℝ) ≤ Constants.alpha := by
    have h := Constants.alpha_bounds.1
    norm_num [Constants.lower] at h
    linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5/4) hquarter k
  have hkp : (k : ℝ) ≤ 4 * Constants.alpha ^ k := by
    norm_num at hbern
    nlinarith
  calc
    _ ≤ ∑ _A : {A // A ∈ I.support x}, Constants.alpha ^ (I.rows.card-k) :=
      Finset.sum_le_sum (fun A _ => pow_le_pow_right₀ ha (hsmall A))
    _ = (k : ℝ) * Constants.alpha ^ (I.rows.card-k) := by simp [k,degree]
    _ ≤ (4 * Constants.alpha ^ k) * Constants.alpha ^ (I.rows.card-k) :=
      mul_le_mul_of_nonneg_right hkp (pow_nonneg ha0.le _)
    _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le hk]

/-- The subtraction supplies a reserve for the seven continuations of each
critical four-cycle. All failed and unary calls are included. -/
theorem SearchTree.nodes_le_constant_potential {I : State} (hI : I.WellFormed)
    (t : SearchTree I) :
    (t.nodes : ℝ) ≤ 1000000 * Constants.alpha ^ I.rows.card - 3 := by
  classical
  let a := Constants.alpha
  have ha : 1 ≤ a := Constants.alpha_gt_one.le
  have ha0 : 0 < a := Constants.alpha_pos
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    obtain ⟨J,hJ,hcard,hcols,u,hu⟩ := t.exists_distinct_columns_same_nodes hI
    suffices hresult : (u.nodes : ℝ) ≤ 1000000 * a ^ J.rows.card - 3 by
      simpa only [hu,hcard,hn] using hresult
    have hjn : J.rows.card = n := hcard.trans hn
    cases u with
    | success J he =>
      have hp : (1 : ℝ) ≤ a ^ J.rows.card := one_le_pow₀ ha
      simp only [SearchTree.nodes,Nat.cast_one]
      linarith
    | branch J x hm children =>
      rcases pivot_strict_or_four ha Constants.alpha_pow_eight hJ hcols hm with hs | ⟨hhigh,F,hfour⟩
      · have hchildlt (A : {A // A ∈ J.support x}) : (J.reduce A.val).rows.card < n := by
          have h := reduce_card_lt_of_mem_support A.property
          omega
        have hcont (A : {A // A ∈ J.support x}) :
            ((children A).afterPhase.map (fun s => (s.2.nodes : ℝ))).sum ≤
              1000000 * phaseCapacity (exponentialWeight a) (J.reduce A.val) := by
          have heach : ∀ s ∈ (children A).afterPhase,
              (s.2.nodes : ℝ) ≤ 1000000 * a ^ s.1.rows.card := by
            intro s hmem
            have hrows := (children A).afterPhase_rows_le hmem
            have hlt := hchildlt A
            have hwf := (children A).afterPhase_wellFormed (J.reduce_wellFormed hJ A.val) hmem
            have hb := ih s.1.rows.card (by omega) hwf s.2 rfl
            linarith
          calc
            _ ≤ ((children A).afterPhase.map (fun s => 1000000 * a ^ s.1.rows.card)).sum :=
              List.sum_le_sum heach
            _ = 1000000 * ((children A).afterPhase.map (fun s => a ^ s.1.rows.card)).sum := by
              simp only [List.sum_map_mul_left]
            _ ≤ _ := mul_le_mul_of_nonneg_left
              ((children A).afterPhase_mass_le (exponentialWeight a)) (by norm_num)
        have hnodes (A : {A // A ∈ J.support x}) :
            ((children A).nodes : ℝ) ≤ 1000 * a ^ (J.reduce A.val).rows.card +
              1000000 * phaseCapacity (exponentialWeight a) (J.reduce A.val) := by
          have hb := Nat.cast_le (α := ℝ).mpr (children A).nodes_le_phase_and_continuations
          simp only [Nat.cast_add,Nat.cast_list_sum,List.map_map,Function.comp_def] at hb
          exact hb.trans (add_le_add
            ((children A).phasePrefix.calls_bound_constant (J.reduce_wellFormed hJ A.val)) (hcont A))
        have hbudget : (∑ A : {A // A ∈ J.support x},
            phaseCapacity (exponentialWeight a) (J.reduce A.val)) ≤ Constants.rho * a ^ J.rows.card := by
          rw [Finset.sum_coe_sort (J.support x)
            (fun A => phaseCapacity (exponentialWeight a) (J.reduce A))]
          exact ((div_lt_iff₀ (pow_pos ha0 _)).mp hs).le
        have hp1 : (1 : ℝ) ≤ a ^ J.rows.card := one_le_pow₀ ha
        calc
          ((SearchTree.branch J x hm children).nodes : ℝ) =
              1 + ∑ A, ((children A).nodes : ℝ) := by simp [SearchTree.nodes]
          _ ≤ 1 + ∑ A : {A // A ∈ J.support x},
              (1000 * a ^ (J.reduce A.val).rows.card +
                1000000 * phaseCapacity (exponentialWeight a) (J.reduce A.val)) :=
            add_le_add (le_refl _) (Finset.sum_le_sum (fun A _ => hnodes A))
          _ = 1 + 1000 * (∑ A : {A // A ∈ J.support x}, a ^ (J.reduce A.val).rows.card) +
              1000000 * (∑ A : {A // A ∈ J.support x},
                phaseCapacity (exponentialWeight a) (J.reduce A.val)) := by
            rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
            ring
          _ ≤ 1 + 1000 * (4 * a ^ J.rows.card) +
              1000000 * (Constants.rho * a ^ J.rows.card) := by
            exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
              sum_child_weights_bound (by norm_num))) (mul_le_mul_of_nonneg_left hbudget (by norm_num))
          _ ≤ 1000000 * a ^ J.rows.card - 3 := by
            norm_num [Constants.rho]
            linarith
      · have hout : F.outside.WellFormed := J.reduce_wellFormed hJ F.region.items
        obtain ⟨hcert,hprofile,hsize⟩ := F.four_profile hfour
        have hdecomp := F.decomposition hJ
        have hcount := sumState_rows_card F.region_wellFormed hout F.disjoint_outside
        rw [←hdecomp,hsize] at hcount
        have houtlt : F.outside.rows.card < n := by omega
        have hb : ∀ v : SearchTree F.outside,
            (v.nodes : ℝ) ≤ 1000000 * a ^ F.outside.rows.card - 3 :=
          fun v => ih _ houtlt hout v rfl
        have htree := component_nodes_bound hcert F.region_wellFormed hout
          F.disjoint_outside (F.outside_high hJ hhigh) hb
          ((SearchTree.branch J x hm children).transport hdecomp) (by
            intro _
            exact (SearchTree.startsIn_transport hdecomp
              (SearchTree.branch J x hm children) F.region.items).mpr F.root_mem)
        simp only [SearchTree.nodes_transport,hprofile,Nat.cast_ofNat] at htree
        have hp : a ^ J.rows.card = 7 * a ^ F.outside.rows.card := by
          rw [hcount,pow_add,Constants.alpha_pow_eight]
        rw [hp]
        linarith

theorem SearchTree.nodes_le_constant {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    (t.nodes : ℝ) ≤ 1000000 * Constants.alpha ^ I.rows.card := by
  have h := t.nodes_le_constant_potential hI
  linarith

theorem T_upper_constant (n : ℕ) : (T n : ℝ) ≤ 1000000 * Constants.alpha ^ n := by
  have hmem : T n ∈ attainable n := Nat.sSup_mem (attainable_nonempty n) (attainable_bddAbove n)
  obtain ⟨I,hI,hcols,hcard,hworst⟩ := hmem
  obtain ⟨t,ht⟩ := exists_tree_nodes_eq_worstNodes I
  simpa only [ht,hworst,hcard] using t.nodes_le_constant hI

/-- Explicit two-sided constant bounds: in particular, T(n) is Theta(alpha^n). -/
theorem algorithm_x_theta (n : ℕ) :
    (1/7 : ℝ) * Constants.alpha ^ n ≤ T n ∧
      (T n : ℝ) ≤ 1000000 * Constants.alpha ^ n := by
  refine ⟨?_,T_upper_constant n⟩
  have hl : (7 : ℝ) ^ (n/8) ≤ T n := by exact_mod_cast sharp_lower_bound n
  have hrem : Constants.alpha ^ (n%8) ≤ 7 := by
    rw [←Constants.alpha_pow_eight]
    exact pow_le_pow_right₀ Constants.alpha_gt_one.le (Nat.mod_lt n (by decide)).le
  have he : Constants.alpha ^ n = (7 : ℝ) ^ (n/8) * Constants.alpha ^ (n%8) := by
    conv_lhs => rw [←Nat.div_add_mod n 8]
    rw [pow_add,pow_mul,Constants.alpha_pow_eight]
  have hh := mul_le_mul_of_nonneg_left hrem (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7) (n/8))
  rw [←he] at hh
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hl
  linarith

theorem SearchTree.nodes_le_constant_allow_empty {I : State}
    (hsub : ∀ A ∈ I.rows, A ⊆ I.items) (t : SearchTree I) :
    (t.nodes : ℝ) ≤ 1000000 * Constants.alpha ^ I.rows.card := by
  obtain ⟨u,hu⟩ := t.exists_eraseEmpty_same_nodes
  rw [←hu]
  apply (u.nodes_le_constant (eraseEmpty_wellFormed hsub)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_right₀ Constants.alpha_gt_one.le (Finset.card_le_card (Finset.erase_subset _ _))

/-- The same constant-factor result for literal matrices, allowing an unused
all-zero row. -/
theorem matrix_algorithm_x_theta (n : ℕ) :
    (1/7 : ℝ) * Constants.alpha ^ n ≤ matrixT n ∧
      (matrixT n : ℝ) ≤ 1000000 * Constants.alpha ^ n := by
  refine ⟨(algorithm_x_theta n).1.trans (Nat.cast_le.mpr (T_le_matrixT n)),?_⟩
  have hmem : matrixT n ∈ matrixAttainable n :=
    Nat.sSup_mem (matrixAttainable_nonempty n) (matrixAttainable_bddAbove n)
  obtain ⟨I,hsub,hcols,hcard,hworst⟩ := hmem
  obtain ⟨t,ht⟩ := exists_tree_nodes_eq_worstNodes I
  simpa only [ht,hworst,hcard] using t.nodes_le_constant_allow_empty hsub

end AlgorithmX
