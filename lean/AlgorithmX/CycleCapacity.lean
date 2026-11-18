import AlgorithmX.CyclePatterns
import AlgorithmX.LowPhase

/-! # Actual root-phase capacity of an isolated regular cycle -/
namespace AlgorithmX
open State

/-- Coverage propagates in both directions along a path of regular items. -/
theorem path_all_covered (I : State) (xs : List ℕ) (S : Finset Row)
    (hreg : ∀ x∈xs, I.Regular x) (hrows : pathOptions xs ⊆ I.rows)
    (hfront : (I.select S).HighFrontier) (hany : ∃ x∈xs, x∈covered S) :
    ∀ x∈xs, x∈covered S := by
  revert hreg hrows hany
  induction xs with
  | nil => simp
  | cons v xs ih =>
    cases xs with
    | nil =>
      intro hreg hrows hany x hx
      obtain ⟨y,hy,hycov⟩ := hany
      have hy : y=v := by simpa using hy
      have hx : x=v := by simpa using hx
      simpa [hy,hx] using hycov
    | cons w ys =>
      intro hreg hrows hany
      have hregtail : ∀ x∈w::ys, I.Regular x := fun x hx => hreg x (List.mem_cons_of_mem v hx)
      have hrowstail : pathOptions (w::ys) ⊆ I.rows := by
        intro A hA
        exact hrows (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hA))))
      have hedge : ({v,w}:Row)∈I.rows := hrows (by simp [pathOptions])
      have hwcov : w∈covered S := by
        obtain ⟨x,hx,hxcov⟩ := hany
        rcases List.mem_cons.mp hx with rfl | hx
        · exact regular_neighbor_covered (hregtail w (by simp)) hedge hxcov hfront
        · exact ih hregtail hrowstail ⟨x,hx,hxcov⟩ w (by simp)
      have htail := ih hregtail hrowstail ⟨w,by simp,hwcov⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · apply regular_neighbor_covered (hreg x (by simp)) _ hwcov hfront
        simpa only [Finset.pair_comm] using hedge
      · exact htail x hx

/-- Project a global selection onto a completely covered isolated region. -/
theorem region_projection_cover {I K : State} (hK : K.WellFormed)
    (hrows : K.rows⊆I.rows)
    (hexcl : ∀ A∈I.rows, (∃ x∈K.items, x∈A) → A∈K.rows)
    {S : Finset Row} (hS : I.IsSelection S) (hcovers : K.items⊆covered S) :
    K.IsCover (S∩K.rows) := by
  refine ⟨⟨Finset.inter_subset_right,?_⟩,?_⟩
  · exact fun A hA B hB hne => hS.2 (Finset.mem_inter.mp hA).1 (Finset.mem_inter.mp hB).1 hne
  · ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩ := mem_covered.mp hx
      exact (hK A (Finset.mem_inter.mp hA).2).2 hxA
    · intro hx
      obtain ⟨A,hA,hxA⟩ := mem_covered.mp (hcovers hx)
      have hAK := hexcl A (hS.1 hA) ⟨x,hx,hxA⟩
      exact mem_covered.mpr ⟨A,Finset.mem_inter.mpr ⟨hA,hAK⟩,hxA⟩

/-- An exact covering of a nonempty-row region deletes every row of the region. -/
theorem region_cover_deleted_card {I K : State} (hK : K.WellFormed)
    (hrows : K.rows⊆I.rows) {C : Finset Row} (hC : K.IsCover C) :
    (I.select C).rows.card + K.rows.card ≤ I.rows.card := by
  have hn : K.rows ⊆ I.neighborhood (covered C) := by
    intro A hA
    obtain ⟨x,hxA⟩ := (hK A hA).1
    have hxK := (hK A hA).2 hxA
    rw [←hC.2] at hxK
    exact mem_neighborhood.mpr ⟨hrows hA,fun hd => Finset.disjoint_left.mp hd hxA hxK⟩
  have hcard := Finset.card_le_card hn
  have hpart := reduce_card_add_neighborhood_card I (covered C)
  change (I.reduce (covered C)).rows.card + K.rows.card ≤ I.rows.card
  omega

/-- Concrete cycle hypotheses suffice to cover every actual root-phase frontier
by the Fibonacci list of cycle patterns. -/
theorem cycle_root_pattern_cover {I : State} {x v z : ℕ} {middle : List ℕ}
    (hn : (v::middle++[z]).Nodup)
    (hrows : (cycleState v middle z).rows⊆I.rows)
    (hexcl : ∀ A∈I.rows, (∃ y∈(cycleState v middle z).items, y∈A) →
      A∈(cycleState v middle z).rows)
    (hreg : ∀ y∈(cycleState v middle z).items, I.Regular y)
    (hx : x∈(cycleState v middle z).items)
    (A : {A // A∈I.support x}) (t : PhaseTree (I.reduce A.val))
    (p : Finset Row × State) (hp : p∈t.frontiers) :
    ∃ C∈cyclePatterns v middle z, A.val∈C ∧ C⊆insert A.val p.1 := by
  obtain ⟨hsel,heq,hfront⟩ := t.frontier_properties hp
  let S := insert A.val p.1
  have hS : I.IsSelection S := selection_insert_of_reduced (mem_support.mp A.property).1 hsel
  have hhigh : (I.select S).HighFrontier := by
    change (I.select (insert A.val p.1)).HighFrontier
    rw [select_insert]
    exact heq ▸ hfront
  have hpathrows : pathOptions (v::middle++[z])⊆I.rows := by
    intro B hB
    exact hrows (Finset.mem_insert.mpr (Or.inr hB))
  have hcovers : (cycleState v middle z).items⊆covered S := by
    intro y hy
    apply path_all_covered I (v::middle++[z]) S
      (fun k hk => hreg k (List.mem_toFinset.mpr hk)) hpathrows hhigh
      ⟨x,List.mem_toFinset.mp hx,mem_covered.mpr ⟨A.val,by simp [S],(mem_support.mp A.property).2⟩⟩
      y (List.mem_toFinset.mp hy)
  have hproj := region_projection_cover (cycleState_wellFormed v middle z) hrows hexcl hS hcovers
  refine ⟨S∩(cycleState v middle z).rows,cover_mem_cyclePatterns v middle z hn hproj,?_,Finset.inter_subset_left⟩
  apply Finset.mem_inter.mpr
  refine ⟨by simp [S],?_⟩
  exact hexcl A.val (mem_support.mp A.property).1 ⟨x,hx,(mem_support.mp A.property).2⟩

/-- The actual root-phase budget of a concrete isolated regular cycle is bounded
by its exact Fibonacci pattern count times its deletion budget. -/
theorem rootCapacity_cycle_patterns {a : ℝ} (ha : 1≤a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {x v z : ℕ} {middle : List ℕ}
    (hn : (v::middle++[z]).Nodup) (hmid : middle≠[])
    (hrows : (cycleState v middle z).rows⊆I.rows)
    (hexcl : ∀ A∈I.rows, (∃ y∈(cycleState v middle z).items, y∈A) →
      A∈(cycleState v middle z).rows)
    (hreg : ∀ y∈(cycleState v middle z).items, I.Regular y)
    (hx : x∈(cycleState v middle z).items) :
    rootCapacity a I x ≤
      ((Nat.fib (middle.length+3)+Nat.fib (middle.length+1):ℕ):ℝ) *
        (a⁻¹)^(2*(middle.length+2)) * a^I.rows.card := by
  have ha0 : 0≤a := le_trans (by norm_num) ha
  have hlegal : ∀ C∈cyclePatterns v middle z, I.IsSelection C := by
    intro C hC
    have hc := (cyclePatterns_isCover v middle z hn hC).1
    exact ⟨hc.1.trans hrows,hc.2⟩
  have hcover := cycle_root_pattern_cover hn hrows hexcl hreg hx
  apply (rootCapacity_le_pattern_list ha0 x _ hlegal hcover).trans
  calc
    _ ≤ ((cyclePatterns v middle z).map (fun _ =>
        (a⁻¹)^(2*(middle.length+2))*a^I.rows.card)).sum := by
      apply List.sum_le_sum
      intro C hC
      have hc := cyclePatterns_isCover v middle z hn hC
      have hdel := region_cover_deleted_card (cycleState_wellFormed v middle z) hrows hc
      rw [cycleState_rows_card v middle z hn hmid] at hdel
      exact (phaseCapacity_bounds ha h8 (I.select C) (I.reduce_wellFormed hI (covered C))).1.trans
        (pow_le_inverse_deleted ha hdel)
    _ = _ := by simp [cyclePatterns_length,nsmul_eq_mul,mul_assoc]

/-- The finite Fibonacci expression for every cycle length is at most one. -/
theorem cycle_pattern_coefficient_le_one {a : ℝ} (ha : 0<a) (h8 : a^8=7)
    (m : ℕ) (hm : 1≤m) :
    ((Nat.fib (m+3)+Nat.fib (m+1):ℕ):ℝ)*(a⁻¹)^(2*(m+2)) ≤ 1 := by
  have heq : ((Nat.fib (m+3)+Nat.fib (m+1):ℕ):ℝ)*(a⁻¹)^(2*(m+2)) =
      Recurrences.cycleValue a⁻¹ (m-1) := by
    obtain ⟨k,rfl⟩ : ∃ k, m=k+1 := ⟨m-1,by omega⟩
    simp only [Nat.add_sub_cancel,Recurrences.cycleValue,Nat.cast_add]
    rw [show k+1+3=k+4 by omega,show k+1+1=k+2 by omega,
      show 2*(k+1+2)=2*k+6 by omega]
    ring
  rw [heq]
  by_cases hfour : m-1=1
  · rw [hfour,Recurrences.four_cycle_equality h8]
  · exact (Recurrences.cycles_except_four_lt ha h8 _ hfour).le.trans
      (by norm_num [Constants.rho])

/-- Actual isolated regular cycles respect the sharp root budget. -/
theorem rootCapacity_cycle_le {a : ℝ} (ha : 1≤a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {x v z : ℕ} {middle : List ℕ}
    (hn : (v::middle++[z]).Nodup) (hmid : middle≠[])
    (hrows : (cycleState v middle z).rows⊆I.rows)
    (hexcl : ∀ A∈I.rows, (∃ y∈(cycleState v middle z).items, y∈A) →
      A∈(cycleState v middle z).rows)
    (hreg : ∀ y∈(cycleState v middle z).items, I.Regular y)
    (hx : x∈(cycleState v middle z).items) : rootCapacity a I x ≤ a^I.rows.card := by
  have haPos : 0<a := lt_of_lt_of_le (by norm_num) ha
  have hm : 1≤middle.length := by
    have hpos := List.length_pos_iff.mpr hmid
    omega
  have hc := cycle_pattern_coefficient_le_one haPos h8 middle.length hm
  exact (rootCapacity_cycle_patterns ha h8 hI hn hmid hrows hexcl hreg hx).trans
    (mul_le_of_le_one_left (pow_nonneg haPos.le _) hc)

end AlgorithmX
