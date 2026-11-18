import AlgorithmX.Capacity
import AlgorithmX.Constants
import AlgorithmX.DegreeTwoGraph
import AlgorithmX.LowDegreeLocal
import AlgorithmX.LowDegreeReduction

/-! # Bounds on actual low-degree phase capacities -/
namespace AlgorithmX
open State

namespace PhaseTree

/-- Covering the actual frontier by finitely many prescribed selection classes
bounds its mass by the sum of those classes. Overlap is harmless. -/
theorem restricted_empty_le_sum {I : State} (t : PhaseTree I)
    (w : State → ℝ) (hw : ∀ J, 0 ≤ w J) (P : Finset (Finset Row))
    (hcover : ∀ p ∈ t.frontiers, ∃ C ∈ P, C ⊆ p.1) :
    t.restricted w ∅ ≤ ∑ C ∈ P, t.restricted w C := by
  classical
  have hcomm (l : List (Finset Row × State)) :
      (l.map (fun p => ∑ C ∈ P, if C ⊆ p.1 then w p.2 else 0)).sum =
      ∑ C ∈ P, (l.map (fun p => if C ⊆ p.1 then w p.2 else 0)).sum := by
    induction l with
    | nil => simp
    | cons p l ih => simp [ih, Finset.sum_add_distrib]
  rw [restricted]
  change _ ≤ ∑ C ∈ P, (t.frontiers.map (fun p => if C ⊆ p.1 then w p.2 else 0)).sum
  rw [← hcomm]
  apply List.sum_le_sum
  intro p hp
  simp only [Finset.empty_subset, if_true]
  obtain ⟨C,hCP,hC⟩ := hcover p hp
  have hn : ∀ D ∈ P, 0 ≤ (if D ⊆ p.1 then w p.2 else 0) := by
    intro D hD
    split_ifs <;> first | exact hw _ | exact le_rfl
  have h := Finset.single_le_sum hn hCP
  simpa only [if_pos hC] using h

/-- Conditioning every prescription in a finite cover bounds the true phase mass. -/
theorem mass_le_conditioned_sum {I : State} (t : PhaseTree I)
    (w : State → ℝ) (hw : ∀ J, 0 ≤ w J) (P : Finset (Finset Row))
    (hlegal : ∀ C ∈ P, I.IsSelection C)
    (hcover : ∀ p ∈ t.frontiers, ∃ C ∈ P, C ⊆ p.1) :
    t.restricted w ∅ ≤ ∑ C ∈ P, phaseCapacity w (I.select C) := by
  apply (t.restricted_empty_le_sum w hw P hcover).trans
  apply Finset.sum_le_sum
  intro C hC
  exact conditioning_capacity w t C (hlegal C hC)

end PhaseTree

/-- A degree-one or degree-two item is covered at every nonfailed frontier,
even when its column is not the phase's first pivot. -/
theorem phaseCapacity_le_low_column (w : State → ℝ) (hw : ∀ J, 0 ≤ w J)
    {I : State} {x : ℕ} (hx : x ∈ I.items) (hd : I.degree x ≤ 2) :
    phaseCapacity w I ≤ ∑ A : {A // A ∈ I.support x}, phaseCapacity w (I.reduce A.val) := by
  classical
  obtain ⟨t,ht⟩ := phaseCapacity_attained w hw I
  rw [← ht]
  let P : Finset (Finset Row) := (I.support x).image (fun A => {A})
  have hlegal : ∀ C ∈ P, I.IsSelection C := by
    intro C hC
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hC
    exact ⟨Finset.singleton_subset_iff.mpr (mem_support.mp hA).1, by simp⟩
  have hcover : ∀ p ∈ t.frontiers, ∃ C ∈ P, C ⊆ p.1 := by
    intro p hp
    obtain ⟨hsel,heq,hfront⟩ := t.frontier_properties hp
    have hcovered := covered_of_low_degree_frontier (C := ∅) (Finset.empty_subset _)
      (heq ▸ hfront) (by simpa using hx) (by simpa using hd)
    obtain ⟨A,hA,hxA⟩ := mem_covered.mp hcovered
    refine ⟨{A}, Finset.mem_image.mpr ⟨A,mem_support.mpr ⟨hsel.1 hA,hxA⟩,rfl⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr hA
  apply (t.mass_le_conditioned_sum w hw P hlegal hcover).trans_eq
  rw [Finset.sum_image]
  · rw [Finset.sum_coe_sort (I.support x) (fun A => phaseCapacity w (I.reduce A))]
    apply Finset.sum_congr rfl
    intro A hA
    simp [select, covered]
  · intro A hA B hB h
    simpa using h

/-- All legal low-degree pivots have the same optimal phase sum. -/
theorem phaseCapacity_eq_low_column (w : State → ℝ) (hw : ∀ J, 0 ≤ w J)
    {I : State} {x : ℕ} (hm : I.Minimum x)
    (hd : I.degree x = 1 ∨ I.degree x = 2) :
    phaseCapacity w I = ∑ A : {A // A ∈ I.support x}, phaseCapacity w (I.reduce A.val) := by
  apply le_antisymm
  · exact phaseCapacity_le_low_column w hw hm.1 (by omega)
  · exact phaseCapacity_branch w hm hd

/-- A connected group of degree-two constraints has at most two possible
prescriptions. Each deletes the entire group before a nonfailed frontier. -/
theorem phaseCapacity_component_bound {a : ℝ} (ha : 1 ≤ a) {I : State}
    (hI : I.WellFormed) (C : Finset Row) (root : Row)
    (hconn : ∀ B ∈ C, Relation.ReflTransGen (I.TwoAdjacentWithin C) root B)
    (hincident : ∀ A ∈ C, ∃ B ∈ C, I.TwoAdjacent A B)
    (hpos : 0 < C.card)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    phaseCapacity (exponentialWeight a) I ≤ 2 * a ^ (I.rows.card - C.card) := by
  classical
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hw : ∀ J, 0 ≤ exponentialWeight a J := fun J => pow_nonneg ha0 _
  obtain ⟨t,ht⟩ := phaseCapacity_attained (exponentialWeight a) hw I
  let P := (I.twoAssignments C).filter I.IsSelection
  have hlegal : ∀ S ∈ P, I.IsSelection S := fun S hS => (Finset.mem_filter.mp hS).2
  have hcover : ∀ p ∈ t.frontiers, ∃ S ∈ P, S ⊆ p.1 := by
    intro p hp
    obtain ⟨hsel,heq,hfront⟩ := t.frontier_properties hp
    obtain ⟨hs,ha,hdel⟩ := frontier_component_prescription (C := C) hsel (heq ▸ hfront) hincident
    exact ⟨p.1 ∩ C, Finset.mem_filter.mpr ⟨mem_twoAssignments.mpr ha,hs⟩,
      Finset.inter_subset_left⟩
  have hcount : P.card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (twoAssignments_card_le_two I C root hconn)
  rw [← ht]
  calc
    _ ≤ ∑ S ∈ P, phaseCapacity (exponentialWeight a) (I.select S) :=
      t.mass_le_conditioned_sum (exponentialWeight a) hw P hlegal hcover
    _ ≤ ∑ S ∈ P, a ^ (I.rows.card - C.card) := by
      apply Finset.sum_le_sum
      intro S hS
      have hass := mem_twoAssignments.mp (Finset.mem_filter.mp hS).1
      have hdel := twoAssignment_deleted_card hass hincident
      have hlt : (I.select S).rows.card < I.rows.card := by omega
      apply (ih (I.select S) (I.reduce_wellFormed hI (covered S)) hlt).trans
      exact pow_le_pow_right₀ ha (by omega)
    _ = (P.card : ℝ) * a ^ (I.rows.card - C.card) := by simp [nsmul_eq_mul]
    _ ≤ 2 * a ^ (I.rows.card - C.card) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg ha0 _)

/-- Three connected rows already give the universal factor `2/a^3`. -/
theorem phaseCapacity_three_component {a : ℝ} (ha : 1 ≤ a) {I : State}
    (hI : I.WellFormed) (C : Finset Row) (root : Row)
    (hconn : ∀ B ∈ C, Relation.ReflTransGen (I.TwoAdjacentWithin C) root B)
    (hincident : ∀ A ∈ C, ∃ B ∈ C, I.TwoAdjacent A B)
    (hthree : C.card = 3)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.c a * a ^ I.rows.card := by
  have hb := phaseCapacity_component_bound ha hI C root hconn hincident (by omega) ih
  have hle : C.card ≤ I.rows.card := by
    have hsub : C ⊆ I.rows := by
      intro A hA
      obtain ⟨B,hB,hne,x,hx,hxs⟩ := hincident A hA
      exact (mem_support.mp (show A ∈ I.support x by rw [hxs]; simp)).1
    exact Finset.card_le_card hsub
  have hn : 3 ≤ I.rows.card := by omega
  have ha0 : a ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) ha)
  have hp : a ^ I.rows.card = a^3 * a^(I.rows.card-3) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hthree] at hb
  have he : 2 * a ^ (I.rows.card-3) = Constants.c a * a ^ I.rows.card := by
    rw [Constants.c,hp]
    field_simp
  exact hb.trans_eq he

/-- Exponential budget left after at least d row deletions. -/
theorem pow_le_inverse_deleted {a : ℝ} (ha : 1 ≤ a) {m n d : ℕ}
    (h : m + d ≤ n) : a ^ m ≤ (a⁻¹)^d * a^n := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hp : a^m * a^d ≤ a^n := by rw [← pow_add]; exact pow_le_pow_right₀ ha h
  have hinv : 0 < (a^d)⁻¹ := inv_pos.mpr (pow_pos ha0 d)
  have hh := mul_le_mul_of_nonneg_right hp hinv.le
  have hc : a^d * (a^d)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt (pow_pos ha0 d))
  rw [mul_assoc, hc, mul_one] at hh
  simpa only [inv_pow, mul_comm] using hh

theorem phaseCapacity_reduce_bound {a : ℝ} (ha : 1 ≤ a) {I : State}
    (hI : I.WellFormed) {x : ℕ} {A : Row} (hA : A ∈ I.support x) {d : ℕ}
    (hdel : d ≤ (I.neighborhood A).card)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    phaseCapacity (exponentialWeight a) (I.reduce A) ≤ (a⁻¹)^d * a^I.rows.card := by
  apply (ih _ (I.reduce_wellFormed hI A) (reduce_card_lt_of_mem_support hA)).trans
  apply pow_le_inverse_deleted ha
  have hp := reduce_card_add_neighborhood_card I A
  omega

theorem phaseCapacity_pair_eq (w : State → ℝ) (hw : ∀ J, 0 ≤ w J)
    {I : State} {x : ℕ} {B C : Row} (hm : I.Minimum x)
    (hsupp : I.support x = {B,C}) (hne : B ≠ C) :
    phaseCapacity w I = phaseCapacity w (I.reduce B) + phaseCapacity w (I.reduce C) := by
  have hd : I.degree x = 2 := by simp [degree,hsupp,hne]
  rw [phaseCapacity_eq_low_column w hw hm (Or.inr hd)]
  rw [Finset.sum_coe_sort (I.support x) (fun A => phaseCapacity w (I.reduce A))]
  simp [hsupp,hne]

/-- The nonsingleton pair has deletion vector at least (3,4), so its entire
phase has the corresponding strict discount. -/
theorem phaseCapacity_pair_nonsingleton {a : ℝ} (ha : 1 ≤ a) {I : State}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) {x : ℕ} {B C : Row}
    (hm : I.Minimum x) (hp : I.PairCondition x B C) (hne : B ≠ C)
    (hBmono : B ≠ {x}) (hCmono : C ≠ {x})
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.b a * a^I.rows.card := by
  have hBs : B ∈ I.support x := by rw [hp.1]; simp
  have hCs : C ∈ I.support x := by rw [hp.1]; simp
  obtain ⟨hBr,hxB⟩ := mem_support.mp hBs
  obtain ⟨hCr,hxC⟩ := mem_support.mp hCs
  have hl := pair_nonsingleton_deletion_counts hBr hCr hxB hxC hne hBmono hCmono
    (fun y hy hyx => pair_other_degree_ge_three hI hcols hm hp hne hy hyx)
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  rw [phaseCapacity_pair_eq (exponentialWeight a) (fun J => pow_nonneg ha0 _) hm hp.1 hne]
  rcases hl with ⟨hb,hc⟩ | ⟨hb,hc⟩
  · have h1 := phaseCapacity_reduce_bound ha hI hBs hb ih
    have h2 := phaseCapacity_reduce_bound ha hI hCs hc ih
    calc
      _ ≤ (a⁻¹)^3 * a^I.rows.card + (a⁻¹)^4 * a^I.rows.card := add_le_add h1 h2
      _ = _ := by rw [Constants.b]; ring
  · have h1 := phaseCapacity_reduce_bound ha hI hBs hb ih
    have h2 := phaseCapacity_reduce_bound ha hI hCs hc ih
    calc
      _ ≤ (a⁻¹)^4 * a^I.rows.card + (a⁻¹)^3 * a^I.rows.card := add_le_add h1 h2
      _ = _ := by rw [Constants.b]; ring

/-- A state has a small column when some uncovered item has at most two rows.
This includes immediate failure. -/
def HasSmallColumn (I : State) : Prop := ∃ x ∈ I.items, I.degree x ≤ 2

/-- The strong-induction hypothesis used only for strictly smaller row counts. -/
def SmallerPhaseBounds (a : ℝ) (I : State) : Prop :=
  ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
    phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card ∧
    (HasSmallColumn J → phaseCapacity (exponentialWeight a) J ≤ Constants.c a * a ^ J.rows.card)

theorem SmallerPhaseBounds.mono {a : ℝ} {I J : State}
    (ih : SmallerPhaseBounds a I) (hJI : J.rows.card < I.rows.card) :
    SmallerPhaseBounds a J := by
  intro K hK hKJ
  exact ih K hK (hKJ.trans hJI)

/-- Scale a child discount by the deletion budget of its incoming edge. -/
theorem phaseCapacity_reduce_discount {a q : ℝ} (ha : 1 ≤ a) (hq : 0 ≤ q)
    {I : State} {A : Row} {d : ℕ} (hdel : d ≤ (I.neighborhood A).card)
    (hc : phaseCapacity (exponentialWeight a) (I.reduce A) ≤ q * a^(I.reduce A).rows.card) :
    phaseCapacity (exponentialWeight a) (I.reduce A) ≤ q * (a⁻¹)^d * a^I.rows.card := by
  have hp := reduce_card_add_neighborhood_card I A
  have he := pow_le_inverse_deleted ha (show (I.reduce A).rows.card + d ≤ I.rows.card by omega)
  calc
    _ ≤ q * a^(I.reduce A).rows.card := hc
    _ ≤ q * ((a⁻¹)^d * a^I.rows.card) := mul_le_mul_of_nonneg_left he hq
    _ = _ := by ring

/-- The (2,5) singleton pair estimate requires only the ordinary proper-state bound. -/
theorem phaseCapacity_singleton_big {a : ℝ} (ha : 1 ≤ a) {I : State}
    (hI : I.WellFormed) {x : ℕ} {V : Row} (hm : I.Minimum x)
    (hs : I.support x = {{x},V}) (hne : ({x} : Row) ≠ V)
    (hbig : 5 ≤ (I.neighborhood V).card)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.E a * a^I.rows.card := by
  have hU : ({x} : Row) ∈ I.support x := by rw [hs]; simp
  have hV : V ∈ I.support x := by rw [hs]; simp
  have htwo : 2 ≤ (I.neighborhood {x}).card := by
    rw [neighborhood_singleton_local,hs]
    simp [hne]
  have h1 := phaseCapacity_reduce_bound ha hI hU htwo ih
  have h2 := phaseCapacity_reduce_bound ha hI hV hbig ih
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  rw [phaseCapacity_pair_eq (exponentialWeight a) (fun J => pow_nonneg ha0 _) hm hs hne]
  calc
    _ ≤ (a⁻¹)^2 * a^I.rows.card + (a⁻¹)^5 * a^I.rows.card := add_le_add h1 h2
    _ = _ := by rw [Constants.E]; ring

/-- Forced choices yield the factor 1/a from the ordinary proper-state bound. -/
theorem phaseCapacity_forced_bound {a : ℝ} (ha : 1 ≤ a) {I : State}
    (hI : I.WellFormed) {x : ℕ} (hm : I.Minimum x) (hd : I.degree x = 1)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    phaseCapacity (exponentialWeight a) I ≤ a⁻¹ * a^I.rows.card := by
  obtain ⟨B,hB⟩ := Finset.card_eq_one.mp hd
  have hBs : B ∈ I.support x := by rw [hB]; simp
  have hdel : 1 ≤ (I.neighborhood B).card := by
    have h := degree_le_neighborhood_card (I := I) (mem_support.mp hBs).2
    omega
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  rw [phaseCapacity_eq_low_column (exponentialWeight a) (fun J => pow_nonneg ha0 _) hm (Or.inl hd)]
  rw [Finset.sum_coe_sort (I.support x) (fun A => phaseCapacity (exponentialWeight a) (I.reduce A)), hB]
  simpa using phaseCapacity_reduce_bound ha hI hBs hdel ih

theorem hasSmallColumn_reduce {I : State} {x : ℕ} {A : Row}
    (hx : x ∈ I.items) (hnot : x ∉ A) (hd : I.degree x ≤ 2) :
    HasSmallColumn (I.reduce A) :=
  ⟨x,Finset.mem_sdiff.mpr ⟨hx,hnot⟩,(I.degree_reduce_le A x).trans hd⟩

/-- If another low column remains uncovered, both pair branches inherit the
proper-state discount. The three basic deletion vectors then contract. -/
theorem phaseCapacity_pair_children_small {a : ℝ} (ha : 1 ≤ a)
    (hH : Constants.H a ≤ 1) (hc : Constants.c a ≤ 1) {I : State}
    (hI : I.WellFormed) {x : ℕ} {B C : Row} (hm : I.Minimum x)
    (hs : I.support x = {B,C}) (hne : B ≠ C)
    (hsmallB : HasSmallColumn (I.reduce B)) (hsmallC : HasSmallColumn (I.reduce C))
    (hcounts : (2 ≤ (I.neighborhood B).card ∧ 4 ≤ (I.neighborhood C).card) ∨
      (4 ≤ (I.neighborhood B).card ∧ 2 ≤ (I.neighborhood C).card) ∨
      (3 ≤ (I.neighborhood B).card ∧ 3 ≤ (I.neighborhood C).card))
    (ih : SmallerPhaseBounds a I) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.c a * a^I.rows.card := by
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hc0 : 0 ≤ Constants.c a := by unfold Constants.c; positivity
  have hp0 : 0 ≤ a^I.rows.card := pow_nonneg ha0 _
  have hBs : B ∈ I.support x := by rw [hs]; simp
  have hCs : C ∈ I.support x := by rw [hs]; simp
  have hb := (ih _ (I.reduce_wellFormed hI B) (reduce_card_lt_of_mem_support hBs)).2 hsmallB
  have hc' := (ih _ (I.reduce_wellFormed hI C) (reduce_card_lt_of_mem_support hCs)).2 hsmallC
  rw [phaseCapacity_pair_eq (exponentialWeight a) (fun J => pow_nonneg ha0 _) hm hs hne]
  rcases hcounts with ⟨h2,h4⟩ | ⟨h4,h2⟩ | ⟨h3B,h3C⟩
  · have h1 := phaseCapacity_reduce_discount ha hc0 h2 hb
    have h2' := phaseCapacity_reduce_discount ha hc0 h4 hc'
    calc
      _ ≤ Constants.c a * (a⁻¹)^2 * a^I.rows.card +
          Constants.c a * (a⁻¹)^4 * a^I.rows.card := add_le_add h1 h2'
      _ = (Constants.c a * Constants.H a) * a^I.rows.card := by rw [Constants.H]; ring
      _ ≤ Constants.c a * a^I.rows.card :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc0 hH) hp0
  · have h1 := phaseCapacity_reduce_discount ha hc0 h4 hb
    have h2' := phaseCapacity_reduce_discount ha hc0 h2 hc'
    calc
      _ ≤ Constants.c a * (a⁻¹)^4 * a^I.rows.card +
          Constants.c a * (a⁻¹)^2 * a^I.rows.card := add_le_add h1 h2'
      _ = (Constants.c a * Constants.H a) * a^I.rows.card := by rw [Constants.H]; ring
      _ ≤ Constants.c a * a^I.rows.card :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc0 hH) hp0
  · have h1 := phaseCapacity_reduce_discount ha hc0 h3B hb
    have h2' := phaseCapacity_reduce_discount ha hc0 h3C hc'
    calc
      _ ≤ Constants.c a * (a⁻¹)^3 * a^I.rows.card +
          Constants.c a * (a⁻¹)^3 * a^I.rows.card := add_le_add h1 h2'
      _ = (Constants.c a * Constants.c a) * a^I.rows.card := by rw [Constants.c]; ring
      _ ≤ Constants.c a * a^I.rows.card :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc0 hc) hp0

/-- Two disjoint pair components: the other degree-two column provides the
child discount in every branch of the chosen pair. -/
theorem phaseCapacity_pair_other_low {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    {x z : ℕ} {B C : Row} (hm : I.Minimum x) (hp : I.PairCondition x B C)
    (hne : B ≠ C) (hz : z ∈ I.items) (hzx : z ≠ x) (hdz : I.degree z = 2)
    (ih : SmallerPhaseBounds a I) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.c a * a^I.rows.card := by
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  obtain ⟨hH,hi,hc,hbE,hEc,hpb,hpE⟩ := Constants.phase_constant_order haPos h8
  have hnot : z ∉ B ∪ C := by
    intro hzu
    exact hzx (hcols z hz x hm.1 (hp.2 z hzu hdz))
  have hBz : z ∉ B := fun h => hnot (Finset.mem_union_left C h)
  have hCz : z ∉ C := fun h => hnot (Finset.mem_union_right B h)
  have hBs : B ∈ I.support x := by rw [hp.1]; simp
  have hCs : C ∈ I.support x := by rw [hp.1]; simp
  have hlarge : ∀ y ∈ B ∪ C, y ≠ x → 3 ≤ I.degree y :=
    fun y hy hyx => pair_other_degree_ge_three hI hcols hm hp hne hy hyx
  apply phaseCapacity_pair_children_small ha hH.le hc.le hI hm hp.1 hne
    (hasSmallColumn_reduce hz hBz (by omega)) (hasSmallColumn_reduce hz hCz (by omega)) _ ih
  by_cases hB : B = {x}
  · left
    subst B
    constructor
    · rw [neighborhood_singleton_local,hp.1]; simp [hne]
    · exact pair_singleton_other_ge_four (mem_support.mp hBs).1
        (mem_support.mp hCs).2 hne.symm (fun y hy => hlarge y (Finset.mem_union_right _ hy))
  · by_cases hC : C = {x}
    · right; left
      subst C
      constructor
      · exact pair_singleton_other_ge_four (mem_support.mp hCs).1
          (mem_support.mp hBs).2 hB (fun y hy => hlarge y (Finset.mem_union_left _ hy))
      · rw [neighborhood_singleton_local,hp.1]; simp [hne]
    · right; right
      exact ⟨nonsingleton_neighborhood_ge_three (mem_support.mp hBs).2 hB
          (fun y hy => hlarge y (Finset.mem_union_left _ hy)),
        nonsingleton_neighborhood_ge_three (mem_support.mp hCs).2 hC
          (fun y hy => hlarge y (Finset.mem_union_right _ hy))⟩

end AlgorithmX
