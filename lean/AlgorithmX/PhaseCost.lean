import AlgorithmX.LowPhase

/-! # Actual low-degree phase calls, including failed leaves -/
namespace AlgorithmX
open State

namespace PhaseTree

def calls {I : State} : PhaseTree I → ℕ
  | .stop _ _ => 1
  | .fail _ _ _ _ => 1
  | .branch _ _ _ _ children => 1 + ∑ A, (children A).calls

/-- Every stopping node counts, including unsuccessful leaves. -/
def leaves {I : State} : PhaseTree I → ℕ
  | .stop _ _ => 1
  | .fail _ _ _ _ => 1
  | .branch _ _ _ _ children => ∑ A, (children A).leaves

end PhaseTree

private theorem row_subset_at_minimum {I : State} {x : ℕ} {A B : Row}
    (hI : I.WellFormed) (hm : I.Minimum x) (hA : A ∈ I.support x)
    (hB : B ∈ I.support x) (hcard : (I.neighborhood A).card = I.degree x) : A ⊆ B := by
  have hNA : I.neighborhood A = I.support x :=
    (Finset.eq_of_subset_of_card_le (support_subset_neighborhood (mem_support.mp hA).2) hcard.le).symm
  intro y hy
  have hyI := (hI A (mem_support.mp hA).1).2 hy
  have hsy : I.support y = I.neighborhood A :=
    Finset.eq_of_subset_of_card_le (support_subset_neighborhood hy) (by
      change (I.neighborhood A).card ≤ I.degree y
      rw [hcard]
      exact hm.2 y hyI)
  exact (mem_support.mp (show B ∈ I.support y by rw [hsy,hNA]; exact hB)).2

/-- The only troublesome direct degree-two vector is (2,3). Its first child
has an uncovered unit column, without any column-distinctness assumption. -/
theorem degree_two_two_three {I : State} {x : ℕ} {A B : Row}
    (hI : I.WellFormed) (hm : I.Minimum x) (hne : A ≠ B)
    (hs : I.support x = {A,B}) (hA2 : (I.neighborhood A).card = 2) :
    3 ≤ (I.neighborhood B).card ∧
    ((I.neighborhood B).card = 3 → ∃ y ∈ (I.reduce A).items, (I.reduce A).degree y = 1) := by
  have hAs : A ∈ I.support x := by rw [hs]; simp
  have hBs : B ∈ I.support x := by rw [hs]; simp
  have hdeg : I.degree x = 2 := by simp [degree,hs,hne]
  have hab : A ⊆ B := row_subset_at_minimum hI hm hAs hBs (hA2.trans hdeg.symm)
  have hnb : 2 ≤ (I.neighborhood B).card := by
    have hh := degree_le_neighborhood_card (I := I) (mem_support.mp hBs).2
    omega
  have h3 : 3 ≤ (I.neighborhood B).card := by
    by_contra hnot
    have heq : (I.neighborhood B).card = I.degree x := by omega
    exact hne (Finset.Subset.antisymm hab (row_subset_at_minimum hI hm hBs hAs heq))
  refine ⟨h3,?_⟩
  intro hB3
  have hnot : ¬ B ⊆ A := fun h => hne (Finset.Subset.antisymm hab h)
  obtain ⟨y,hyB,hyA⟩ : ∃ y ∈ B, y ∉ A := by
    simpa only [Finset.subset_iff, not_forall, exists_prop] using hnot
  have hyI := (hI B (mem_support.mp hBs).1).2 hyB
  have hAy : A ∉ I.support y := fun h => hyA (mem_support.mp h).2
  have hAN : A ∈ I.neighborhood B :=
    (support_subset_neighborhood (mem_support.mp hBs).2) hAs
  have hsubset : I.support y ⊆ (I.neighborhood B).erase A := by
    intro D hD
    exact Finset.mem_erase.mpr ⟨fun h => hAy (h ▸ hD),support_subset_neighborhood hyB hD⟩
  have herase : ((I.neighborhood B).erase A).card = 2 := by
    have hh := Finset.card_erase_add_one hAN
    omega
  have hdy : I.degree y = 2 := by
    have hlo := hm.2 y hyI
    have hhi := Finset.card_le_card hsubset
    change I.degree y ≤ _ at hhi
    omega
  have hNA : I.neighborhood A = {A,B} := by
    apply Finset.eq_of_subset_of_card_le
    · intro D hD
      have hpair : I.support x = I.neighborhood A :=
        Finset.eq_of_subset_of_card_le (support_subset_neighborhood (mem_support.mp hAs).2) (by
          change (I.neighborhood A).card ≤ I.degree x
          omega)
      rwa [← hpair,hs] at hD
    · simp [hne,hA2]
  have hchild : (I.reduce A).support y = (I.support y).erase B := by
    rw [support_reduce_eq_sdiff_neighborhood,hNA]
    ext D
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
    constructor
    · intro h
      exact ⟨by tauto,h.1⟩
    · rintro ⟨hne,hD⟩
      refine ⟨hD,?_⟩
      have hneA : D ≠ A := fun h => hAy (h ▸ hD)
      tauto
  have hBy : B ∈ I.support y := mem_support.mpr ⟨(mem_support.mp hBs).1,hyB⟩
  refine ⟨y,Finset.mem_sdiff.mpr ⟨hyI,hyA⟩,?_⟩
  change ((I.reduce A).support y).card = 1
  rw [hchild]
  have hh := Finset.card_erase_add_one hBy
  change (I.support y).card = 2 at hdy
  omega

private theorem small_side_budget {a u v : ℝ} (ha : 1 ≤ a)
    (hH : Constants.H a ≤ 1) (hc : Constants.c a ≤ 1)
    {I : State} {x : ℕ} {A B : Row} (hI : I.WellFormed) (hm : I.Minimum x)
    (hne : A ≠ B) (hs : I.support x = {A,B}) (hA2 : (I.neighborhood A).card = 2)
    (hu : u ≤ a^(I.reduce A).rows.card) (hv : v ≤ a^(I.reduce B).rows.card)
    (hu1 : (∃ y ∈ (I.reduce A).items, (I.reduce A).degree y = 1) →
      u ≤ a^((I.reduce A).rows.card-1)) : u+v ≤ a^I.rows.card := by
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hp0 : 0 ≤ a^I.rows.card := pow_nonneg ha0 _
  have hpartA := reduce_card_add_neighborhood_card I A
  have hpartB := reduce_card_add_neighborhood_card I B
  obtain ⟨hB3,hforced⟩ := degree_two_two_three hI hm hne hs hA2
  by_cases hB4 : 4 ≤ (I.neighborhood B).card
  · have h1 := hu.trans (pow_le_inverse_deleted ha (show (I.reduce A).rows.card+2≤I.rows.card by omega))
    have h2 := hv.trans (pow_le_inverse_deleted ha (show (I.reduce B).rows.card+4≤I.rows.card by omega))
    calc
      u+v ≤ (a⁻¹)^2*a^I.rows.card + (a⁻¹)^4*a^I.rows.card := add_le_add h1 h2
      _ = Constants.H a*a^I.rows.card := by rw [Constants.H]; ring
      _ ≤ a^I.rows.card := mul_le_of_le_one_left hp0 hH
  · have hBexact : (I.neighborhood B).card=3 := by omega
    have hfu := hu1 (hforced hBexact)
    have h1 := hfu.trans (pow_le_inverse_deleted ha
      (show ((I.reduce A).rows.card-1)+3≤I.rows.card by omega))
    have h2 := hv.trans (pow_le_inverse_deleted ha
      (show (I.reduce B).rows.card+3≤I.rows.card by omega))
    calc
      u+v ≤ (a⁻¹)^3*a^I.rows.card + (a⁻¹)^3*a^I.rows.card := add_le_add h1 h2
      _ = Constants.c a*a^I.rows.card := by rw [Constants.c]; ring
      _ ≤ a^I.rows.card := mul_le_of_le_one_left hp0 hc

private theorem pair_leaves_budget {a u v : ℝ} (ha : 1 ≤ a)
    (hH : Constants.H a ≤ 1) (hc : Constants.c a ≤ 1)
    {I : State} {x : ℕ} {A B : Row} (hI : I.WellFormed) (hm : I.Minimum x)
    (hne : A ≠ B) (hs : I.support x = {A,B})
    (hu : u ≤ a^(I.reduce A).rows.card) (hv : v ≤ a^(I.reduce B).rows.card)
    (hu1 : (∃ y ∈ (I.reduce A).items, (I.reduce A).degree y = 1) → u ≤ a^((I.reduce A).rows.card-1))
    (hv1 : (∃ y ∈ (I.reduce B).items, (I.reduce B).degree y = 1) → v ≤ a^((I.reduce B).rows.card-1)) :
    u+v ≤ a^I.rows.card := by
  have hAs : A ∈ I.support x := by rw [hs]; simp
  have hBs : B ∈ I.support x := by rw [hs]; simp
  have hdeg : I.degree x = 2 := by simp [degree,hs,hne]
  have hNA := degree_le_neighborhood_card (I := I) (mem_support.mp hAs).2
  have hNB := degree_le_neighborhood_card (I := I) (mem_support.mp hBs).2
  by_cases hA2 : (I.neighborhood A).card = 2
  · exact small_side_budget ha hH hc hI hm hne hs hA2 hu hv hu1
  · by_cases hB2 : (I.neighborhood B).card = 2
    · have h := small_side_budget ha hH hc hI hm hne.symm
        (hs.trans (Finset.pair_comm A B)) hB2 hv hu hv1
      simpa only [add_comm] using h
    · have hpartA := reduce_card_add_neighborhood_card I A
      have hpartB := reduce_card_add_neighborhood_card I B
      have h1 := hu.trans (pow_le_inverse_deleted ha
        (show (I.reduce A).rows.card+3≤I.rows.card by omega))
      have h2 := hv.trans (pow_le_inverse_deleted ha
        (show (I.reduce B).rows.card+3≤I.rows.card by omega))
      calc
        u+v ≤ (a⁻¹)^3*a^I.rows.card + (a⁻¹)^3*a^I.rows.card := add_le_add h1 h2
        _ = Constants.c a*a^I.rows.card := by rw [Constants.c]; ring
        _ ≤ a^I.rows.card := mul_le_of_le_one_left (pow_nonneg (by linarith) _) hc

namespace PhaseTree

theorem leaves_pos {I : State} (t : PhaseTree I) : 0 < t.leaves := by
  induction t with
  | stop I hh => simp [leaves]
  | fail I x hx hd => simp [leaves]
  | branch I x hm hl children ih =>
    obtain ⟨A,hA⟩ : (I.support x).Nonempty := Finset.card_pos.mp (by change 0<I.degree x; omega)
    have h := Finset.single_le_sum (fun B _ => Nat.zero_le (children B).leaves)
      (Finset.mem_univ (⟨A,hA⟩ : {A // A∈I.support x}))
    exact (ih ⟨A,hA⟩).trans_le h

/-- Depth times leaves bounds the number of all actual calls. -/
theorem calls_le_depth_times_leaves {I : State} (t : PhaseTree I) :
    t.calls ≤ (I.rows.card+1)*t.leaves := by
  induction t with
  | stop I hh => simp [calls,leaves]
  | fail I x hx hd => simp [calls,leaves]
  | branch I x hm hl children ih =>
    have hs : ∑ A, (children A).calls ≤ I.rows.card * ∑ A, (children A).leaves := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A hA
      apply (ih A).trans
      apply Nat.mul_le_mul_right
      have hh := reduce_card_lt_of_mem_support A.property
      omega
    have hp := (PhaseTree.branch I x hm hl children).leaves_pos
    change 0 < ∑ A, (children A).leaves at hp
    change 1 + ∑ A, (children A).calls ≤ (I.rows.card+1)*(∑ A, (children A).leaves)
    calc
      _ ≤ 1 + I.rows.card * (∑ A, (children A).leaves) := Nat.add_le_add_left hs 1
      _ ≤ (I.rows.card+1)*(∑ A, (children A).leaves) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Every terminal phase node, including every failure, fits in the sharp
exponential budget. A unit column additionally saves one row of budget. -/
theorem leaves_bound {a : ℝ} (ha : 1 ≤ a) (hH : Constants.H a ≤ 1)
    (hc : Constants.c a ≤ 1) {I : State} (hI : I.WellFormed) (t : PhaseTree I) :
    (t.leaves : ℝ) ≤ a^I.rows.card ∧
    ((∃ y ∈ I.items, I.degree y=1) → (t.leaves : ℝ) ≤ a^(I.rows.card-1)) := by
  classical
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rw [← hn]
    cases t with
    | stop I hh =>
      constructor
      · simpa [leaves] using (one_le_pow₀ ha : (1:ℝ) ≤ a^I.rows.card)
      · rintro ⟨y,hy,hd⟩
        have h3 := hh y hy
        omega
    | fail I x hx hd =>
      constructor
      · simpa [leaves] using (one_le_pow₀ ha : (1:ℝ) ≤ a^I.rows.card)
      · intro _
        simpa [leaves] using (one_le_pow₀ ha : (1:ℝ) ≤ a^(I.rows.card-1))
    | branch I x hm hl children =>
      have hchild : ∀ A : {A // A ∈ I.support x},
          ((children A).leaves : ℝ) ≤ a^(I.reduce A.val).rows.card ∧
          ((∃ y ∈ (I.reduce A.val).items, (I.reduce A.val).degree y=1) →
            ((children A).leaves : ℝ) ≤ a^((I.reduce A.val).rows.card-1)) := by
        intro A
        apply ih (I.reduce A.val).rows.card
        · have hlt := reduce_card_lt_of_mem_support A.property
          omega
        · exact I.reduce_wellFormed hI A.val
        · rfl
      rcases hl with h1 | h2
      · obtain ⟨B,hs⟩ := Finset.card_eq_one.mp h1
        have hBs : B ∈ I.support x := by rw [hs]; simp
        let b : {A // A∈I.support x} := ⟨B,hBs⟩
        have hsum : (∑ A, (children A).leaves) = (children b).leaves := by
          apply Finset.sum_eq_single b
          · intro A hA hne
            exfalso
            apply hne
            apply Subtype.ext
            have hmem : A.val ∈ ({B} : Finset Row) := by simpa only [hs] using A.property
            exact Finset.mem_singleton.mp hmem
          · simp
        have hunit : ((PhaseTree.branch I x hm (Or.inl h1) children).leaves : ℝ) ≤ a^(I.rows.card-1) := by
          change ((∑ A, (children A).leaves : ℕ) : ℝ) ≤ _
          rw [hsum]
          apply (hchild b).1.trans
          apply pow_le_pow_right₀ ha
          have hlt := reduce_card_lt_of_mem_support hBs
          change (I.reduce B).rows.card ≤ I.rows.card-1
          omega
        exact ⟨hunit.trans (pow_le_pow_right₀ ha (Nat.sub_le _ _)),fun _ => hunit⟩
      · obtain ⟨A,B,hne,hs⟩ := Finset.card_eq_two.mp h2
        have hAs : A ∈ I.support x := by rw [hs]; simp
        have hBs : B ∈ I.support x := by rw [hs]; simp
        let aa : {D // D∈I.support x} := ⟨A,hAs⟩
        let bb : {D // D∈I.support x} := ⟨B,hBs⟩
        have hsum : (∑ D, (children D).leaves) = (children aa).leaves+(children bb).leaves := by
          apply Finset.sum_eq_add_of_mem aa bb (Finset.mem_univ _) (Finset.mem_univ _)
          · intro heq
            exact hne (congrArg Subtype.val heq)
          · intro D hD hnot
            exfalso
            have hmem : D.val ∈ ({A,B} : Finset Row) := by simpa only [hs] using D.property
            rcases Finset.mem_insert.mp hmem with hDA | hDB
            · exact hnot.1 (Subtype.ext hDA)
            · exact hnot.2 (Subtype.ext (Finset.mem_singleton.mp hDB))
        constructor
        · change ((∑ D, (children D).leaves : ℕ) : ℝ) ≤ _
          rw [hsum,Nat.cast_add]
          exact pair_leaves_budget ha hH hc hI hm hne hs
            (hchild aa).1 (hchild bb).1 (hchild aa).2 (hchild bb).2
        · rintro ⟨y,hy,hd⟩
          have hle := hm.2 y hy
          omega

/-- A polynomial factor suffices to charge every actual unary and failed call.
There is no assumption about phase costs in this theorem. -/
theorem calls_bound {a : ℝ} (ha : 1 ≤ a) (hH : Constants.H a ≤ 1)
    (hc : Constants.c a ≤ 1) {I : State} (hI : I.WellFormed) (t : PhaseTree I) :
    (t.calls : ℝ) ≤ ((I.rows.card+1 : ℕ) : ℝ) * a^I.rows.card := by
  have hn : (t.calls : ℝ) ≤ (((I.rows.card+1)*t.leaves : ℕ) : ℝ) :=
    Nat.cast_le.mpr t.calls_le_depth_times_leaves
  rw [Nat.cast_mul] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left (t.leaves_bound ha hH hc hI).1 (Nat.cast_nonneg _))

theorem calls_bound_alpha {I : State} (hI : I.WellFormed) (t : PhaseTree I) :
    (t.calls : ℝ) ≤ ((I.rows.card+1 : ℕ) : ℝ) * Constants.alpha^I.rows.card := by
  obtain ⟨hH,hi,hc,hbE,hEc,hpb,hpE⟩ :=
    Constants.phase_constant_order Constants.alpha_pos Constants.alpha_pow_eight
  exact t.calls_bound Constants.alpha_gt_one.le hH.le hc.le hI

end PhaseTree
end AlgorithmX
