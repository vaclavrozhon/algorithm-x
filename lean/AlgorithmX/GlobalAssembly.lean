import AlgorithmX.Decomposition
import AlgorithmX.RootPhases
import AlgorithmX.Maximum
import AlgorithmX.LowerBound
import AlgorithmX.Limits

/-! # Actual whole-tree upper bound from the universal root-phase bound

This module isolates the remaining combinatorial obligation explicitly. It
assumes the actual `rootCapacity` inequality for every permitted pivot, and
proves a polynomial-times-sharp-exponential bound for complete search trees,
including every forced and failed call.
-/
namespace AlgorithmX
open State

/-- The single remaining global input: an inequality for the defined, actual
root-phase capacity, not for an abstract substitute tree. -/
def UniversalRootBound (a : ℝ) : Prop :=
  ∀ I : State, I.WellFormed → ∀ x, I.Minimum x → rootCapacity a I x ≤ a^I.rows.card

namespace SearchTree

/-- Complete actual node counts follow from the root-phase inequality. The
cubic factor pays for every low-degree prefix and its failed calls. -/
theorem nodes_le_polynomial_from_root_bound {a : ℝ} (ha : 1 ≤ a)
    (hH : Constants.H a ≤ 1) (hc : Constants.c a ≤ 1)
    (hroot : UniversalRootBound a) {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    (t.nodes : ℝ) ≤ ((I.rows.card+1 : ℕ) : ℝ)^3 * a^I.rows.card := by
  classical
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rw [←hn]
    cases t with
    | success I he =>
      have hp : 1 ≤ a^I.rows.card := one_le_pow₀ ha
      have hcoef : (1:ℝ) ≤ ((I.rows.card+1:ℕ):ℝ)^3 := by
        apply one_le_pow₀
        exact_mod_cast (show 1≤I.rows.card+1 by omega)
      simpa only [nodes,Nat.cast_one] using one_le_mul_of_one_le_of_one_le hcoef hp
    | branch I x hm children =>
      let r : ℝ := I.rows.card
      let p : ℝ := a^I.rows.card
      have hr0 : 0 ≤ r := Nat.cast_nonneg _
      have hp0 : 0 ≤ p := pow_nonneg ha0 _
      have hp1 : 1 ≤ p := one_le_pow₀ ha
      have hchildlt (A : {A // A∈I.support x}) : (I.reduce A.val).rows.card < I.rows.card :=
        reduce_card_lt_of_mem_support A.property
      have hlocal (A : {A // A∈I.support x}) :
          ((children A).phasePrefix.calls : ℝ) ≤ r*p := by
        have hb := (children A).phasePrefix.calls_bound ha hH hc (I.reduce_wellFormed hI A.val)
        apply hb.trans
        apply mul_le_mul
        · change (((I.reduce A.val).rows.card+1:ℕ):ℝ) ≤ (I.rows.card:ℝ)
          exact_mod_cast (show (I.reduce A.val).rows.card+1≤I.rows.card by have := hchildlt A; omega)
        · exact pow_le_pow_right₀ ha (hchildlt A).le
        · exact pow_nonneg ha0 _
        · exact hr0
      have hcont (A : {A // A∈I.support x}) :
          ((children A).afterPhase.map (fun s => (s.2.nodes : ℝ))).sum ≤
            r^3 * phaseCapacity (exponentialWeight a) (I.reduce A.val) := by
        have heach : ∀ s ∈ (children A).afterPhase,
            (s.2.nodes : ℝ) ≤ r^3 * a^s.1.rows.card := by
          intro s hs
          have hrows := (children A).afterPhase_rows_le hs
          have hlt : s.1.rows.card < n := by have := hchildlt A; omega
          have hwf := (children A).afterPhase_wellFormed (I.reduce_wellFormed hI A.val) hs
          have hb := ih _ hlt hwf s.2 rfl
          apply hb.trans
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha0 _)
          apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 3
          change ((s.1.rows.card+1:ℕ):ℝ) ≤ (I.rows.card:ℝ)
          exact_mod_cast (show s.1.rows.card+1≤I.rows.card by have := hchildlt A; omega)
        have hmul (l : List LocatedTree) :
            (l.map (fun s => r^3 * a^s.1.rows.card)).sum =
            r^3 * (l.map (fun s => a^s.1.rows.card)).sum := by
          induction l with
          | nil => simp
          | cons s l ih => simp [ih,mul_add]
        calc
          _ ≤ ((children A).afterPhase.map (fun s => r^3 * a^s.1.rows.card)).sum :=
            List.sum_le_sum heach
          _ = r^3 * ((children A).afterPhase.map (fun s => a^s.1.rows.card)).sum := hmul _
          _ ≤ r^3 * phaseCapacity (exponentialWeight a) (I.reduce A.val) :=
            mul_le_mul_of_nonneg_left ((children A).afterPhase_mass_le (exponentialWeight a)) (pow_nonneg hr0 _)
      have hnodes (A : {A // A∈I.support x}) :
          ((children A).nodes : ℝ) ≤ ((children A).phasePrefix.calls : ℝ) +
            r^3 * phaseCapacity (exponentialWeight a) (I.reduce A.val) := by
        have hb : ((children A).nodes : ℝ) ≤
            (((children A).phasePrefix.calls + ((children A).afterPhase.map (fun s => s.2.nodes)).sum : ℕ) : ℝ) :=
          Nat.cast_le.mpr (children A).nodes_le_phase_and_continuations
        simp only [Nat.cast_add,Nat.cast_list_sum,List.map_map,Function.comp_def] at hb
        exact hb.trans (add_le_add (le_refl _) (hcont A))
      have hcost : (∑ A, ((children A).phasePrefix.calls : ℝ)) ≤ r^2*p := by
        calc
          _ ≤ ∑ _A : {A // A∈I.support x}, r*p := Finset.sum_le_sum (fun A _ => hlocal A)
          _ = ((I.support x).card : ℝ)*(r*p) := by simp
          _ ≤ r*(r*p) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hr0 hp0)
            change ((I.support x).card:ℝ) ≤ (I.rows.card:ℝ)
            exact_mod_cast (show (I.support x).card ≤ I.rows.card from Finset.card_le_card (Finset.filter_subset (x∈·) I.rows))
          _ = r^2*p := by ring
      have hbudget : (∑ A : {A // A∈I.support x},
          phaseCapacity (exponentialWeight a) (I.reduce A.val)) ≤ p := by
        rw [Finset.sum_coe_sort (I.support x) (fun A => phaseCapacity (exponentialWeight a) (I.reduce A))]
        exact hroot I hI x hm
      calc
        ((SearchTree.branch I x hm children).nodes : ℝ) = 1+∑ A, ((children A).nodes : ℝ) := by simp [nodes]
        _ ≤ 1+∑ A, (((children A).phasePrefix.calls : ℝ) +
            r^3 * phaseCapacity (exponentialWeight a) (I.reduce A.val)) :=
          add_le_add (le_refl 1) (Finset.sum_le_sum (fun A _ => hnodes A))
        _ = 1+(∑ A, ((children A).phasePrefix.calls : ℝ)) +
            r^3*(∑ A : {A // A∈I.support x}, phaseCapacity (exponentialWeight a) (I.reduce A.val)) := by
          rw [Finset.sum_add_distrib,Finset.mul_sum]
          ring
        _ ≤ 1+r^2*p+r^3*p := add_le_add (add_le_add (le_refl 1) hcost)
          (mul_le_mul_of_nonneg_left hbudget (pow_nonneg hr0 _))
        _ ≤ (1+r^2+r^3)*p := by nlinarith
        _ ≤ (r+1)^3*p := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg r]) hp0
        _ = ((I.rows.card+1:ℕ):ℝ)^3*a^I.rows.card := by simp [r,p]

end SearchTree

/-- Only higher-degree pivots remain to be supplied: every low-degree pivot
already satisfies the root bound by the unconditional phase theorem. -/
theorem universalRootBound_of_high {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    (hhigh : ∀ I : State, I.WellFormed → ∀ x, I.Minimum x → 3 ≤ I.degree x →
      rootCapacity a I x ≤ a^I.rows.card) : UniversalRootBound a := by
  intro I hI x hm
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  by_cases hz : I.degree x = 0
  · have he : I.support x = ∅ := Finset.card_eq_zero.mp hz
    simp only [rootCapacity,he,Finset.sum_empty]
    exact pow_nonneg ha0 _
  · by_cases hl : I.degree x = 1 ∨ I.degree x = 2
    · have he := phaseCapacity_eq_low_column (exponentialWeight a)
        (fun J => pow_nonneg ha0 _) hm hl
      rw [Finset.sum_coe_sort (I.support x) (fun A => phaseCapacity (exponentialWeight a) (I.reduce A))] at he
      change rootCapacity a I x ≤ _
      rw [show rootCapacity a I x = phaseCapacity (exponentialWeight a) I from he.symm]
      exact (phaseCapacity_bounds ha h8 I hI).1
    · exact hhigh I hI x hm (by omega)

/-- The maximum defining T is attained, so the actual-tree upper bound
transfers to T without replacing its definition by a surrogate recurrence. -/
theorem T_upper_from_root_bound (hroot : UniversalRootBound Constants.alpha) (n : ℕ) :
    (T n : ℝ) ≤ ((n+1:ℕ):ℝ)^3 * Constants.alpha^n := by
  have hmem : T n ∈ attainable n := Nat.sSup_mem (attainable_nonempty n) (attainable_bddAbove n)
  obtain ⟨I,hI,hcols,hcard,hworst⟩ := hmem
  obtain ⟨t,ht⟩ := exists_tree_nodes_eq_worstNodes I
  obtain ⟨hH,hi,hc,hbE,hEc,hpb,hpE⟩ :=
    Constants.phase_constant_order Constants.alpha_pos Constants.alpha_pow_eight
  have h := t.nodes_le_polynomial_from_root_bound Constants.alpha_gt_one.le hH.le hc.le hroot hI
  simpa only [ht,hworst,hcard] using h

/-- The original sharp-base conclusion, conditional solely on the explicitly
named universal inequality for actual higher-degree root phases. -/
theorem exponential_base_from_root_bound
    (hroot : UniversalRootBound Constants.alpha) :
    Filter.Tendsto (fun n : ℕ => (T n : ℝ)^((1:ℝ)/(n:ℝ))) Filter.atTop
      (nhds Constants.alpha) := by
  apply Limits.exponential_base_from_polynomial_bounds T 3 sharp_lower_bound
  intro n
  simpa using T_upper_from_root_bound hroot n

end AlgorithmX
