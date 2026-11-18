import AlgorithmX.LowPhase
import AlgorithmX.RootPhases
import AlgorithmX.HighFourFive
import AlgorithmX.RegularGraph

/-! # Actual phase bounds for the exceptional higher-degree patterns -/
namespace AlgorithmX
open State

/-- Unconditional branch bound from a concrete deletion count. -/
theorem branch_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7) {I : State}
    (hI : I.WellFormed) {x : ℕ} {A : Row} (hA : A ∈ I.support x) {d : ℕ}
    (hd : d ≤ (I.neighborhood A).card) :
    phaseCapacity (exponentialWeight a) (I.reduce A) ≤ a⁻¹^d*a^I.rows.card :=
  phaseCapacity_reduce_bound ha hI hA hd
    (fun J hJ _ => (phaseCapacity_bounds ha h8 J hJ).1)

/-- The universal low-phase discount applies to any exhibited small column. -/
theorem branch_low_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7) {I : State}
    (hI : I.WellFormed) {A : Row} {d : ℕ}
    (hd : d ≤ (I.neighborhood A).card) (hlow : HasSmallColumn (I.reduce A)) :
    phaseCapacity (exponentialWeight a) (I.reduce A) ≤ Constants.c a*a⁻¹^d*a^I.rows.card := by
  have hc0 : 0 ≤ Constants.c a := by unfold Constants.c; positivity
  exact phaseCapacity_reduce_discount ha hc0 hd
    ((phaseCapacity_bounds ha h8 (I.reduce A) (I.reduce_wellFormed hI A)).2 hlow)

/-- A forced-or-empty column improves a branch deletion count by one. -/
theorem branch_forced_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7) {I : State}
    (hI : I.WellFormed) {x : ℕ} {A : Row} (hA : A ∈ I.support x) {d : ℕ}
    (hd : d ≤ (I.neighborhood A).card)
    (hlow : ∃ y ∈ (I.reduce A).items, (I.reduce A).degree y ≤ 1) :
    phaseCapacity (exponentialWeight a) (I.reduce A) ≤ a⁻¹^(d+1)*a^I.rows.card := by
  obtain ⟨y,hy,hdy⟩ := hlow
  by_cases hz : (I.reduce A).degree y = 0
  · rw [phaseCapacity_eq_zero hy hz]
    have ha0 : 0 ≤ a := le_trans (by norm_num) ha
    positivity
  have hone : (I.reduce A).degree y = 1 := by omega
  obtain ⟨B,hs⟩ := Finset.card_eq_one.mp hone
  have hBs : B ∈ (I.reduce A).support y := by rw [hs]; simp
  apply phaseCapacity_deletion_certificate ha hI hA (d+1)
    (Or.inr ⟨y,B,hy,hs,?_⟩) (fun J hJ _ => (phaseCapacity_bounds ha h8 J hJ).1)
  have hlt := reduce_card_lt_of_mem_support hBs
  have hp := reduce_card_add_neighborhood_card I A
  omega

theorem branch_eq_zero_of_not_good {a : ℝ} {I : State} {A : Row}
    (h : ¬ (I.reduce A).NoEmptyColumn) :
    phaseCapacity (exponentialWeight a) (I.reduce A) = 0 := by
  have he : ∃ y ∈ (I.reduce A).items, (I.reduce A).degree y = 0 := by
    simpa only [NoEmptyColumn,not_forall,exists_prop,not_not] using h
  obtain ⟨y,hy,hd⟩ := he
  exact phaseCapacity_eq_zero hy hd

/-- If all nonsingleton branches share a neighborhood, at most one contributes. -/
theorem rootCapacity_homogeneous_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hm : I.Minimum x)
    (hk : 4 ≤ I.degree x) (hU : {x} ∈ I.rows)
    (hshape : ∀ A ∈ I.support x, A ≠ {x} → (I.neighborhood A).card = I.degree x + 2) :
    rootCapacity a I x ≤ (a⁻¹^(I.degree x)+a⁻¹^(I.degree x+2))*a^I.rows.card := by
  classical
  have hUs : ({x} : Row) ∈ I.support x := mem_support.mpr ⟨hU,by simp⟩
  let R := (I.support x).erase {x}
  have hfirst := branch_bound ha h8 hI hUs
    (show I.degree x ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; rfl)
  have hsum : (∑ A ∈ R, phaseCapacity (exponentialWeight a) (I.reduce A)) ≤
      a⁻¹^(I.degree x+2)*a^I.rows.card := by
    by_cases hex : ∃ B ∈ R, (I.reduce B).NoEmptyColumn
    · obtain ⟨B,hB,hgood⟩ := hex
      obtain ⟨hBm,hBp⟩ := Finset.mem_erase.mp hB
      have hzero : ∀ A ∈ R, A ≠ B → phaseCapacity (exponentialWeight a) (I.reduce A) = 0 := by
        intro A hA hne
        obtain ⟨hAm,hAp⟩ := Finset.mem_erase.mp hA
        apply branch_eq_zero_of_not_good
        intro hgoodA
        exact hne (homogeneous_unique_nonfailed hI hm hk hU hshape hAp hBp hAm hBm hgoodA hgood)
      rw [Finset.sum_eq_single B (fun A hA hne => hzero A hA hne) (by simp [hB])]
      exact branch_bound ha h8 hI hBp (by rw [hshape B hBp hBm])
    · have he : ∀ A ∈ R, phaseCapacity (exponentialWeight a) (I.reduce A) = 0 := by
        intro A hA
        exact branch_eq_zero_of_not_good (fun hg => hex ⟨A,hA,hg⟩)
      rw [Finset.sum_eq_zero he]
      have ha0 : 0 ≤ a := le_trans (by norm_num) ha
      positivity
  have heq : (∑ A ∈ R, phaseCapacity (exponentialWeight a) (I.reduce A)) +
      phaseCapacity (exponentialWeight a) (I.reduce {x}) = rootCapacity a I x := by
    exact Finset.sum_erase_add _ _ hUs
  have h := add_le_add hsum hfirst
  rw [heq] at h
  convert h using 1 <;> ring

private theorem root_three_sum {a : ℝ} {I : State} {x : ℕ} {A B : Row}
    (hs : I.support x = {{x},A,B}) (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hAB : A ≠ B) :
    rootCapacity a I x = phaseCapacity (exponentialWeight a) (I.reduce {x}) +
      phaseCapacity (exponentialWeight a) (I.reduce A) + phaseCapacity (exponentialWeight a) (I.reduce B) := by
  simp [rootCapacity,hs,Ne.symm hAm,Ne.symm hBm,hAB,add_assoc]

/-- The actual `(3,5,6)` phase has the stated near-case branching polynomial. -/
theorem rootCapacity_three_five_six_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A B : Row} (hI : I.WellFormed)
    (hdeg : I.degree x = 3) (hs : I.support x = {{x},A,B})
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hAB : A ≠ B)
    (hNA : (I.neighborhood A).card = 5) (hNB : (I.neighborhood B).card = 6) :
    rootCapacity a I x ≤
      (Constants.c a*a⁻¹^3 + a⁻¹^5 + Constants.c a*a⁻¹^6)*a^I.rows.card ∨
    rootCapacity a I x ≤ 4*a⁻¹^6*a^I.rows.card := by
  have hA : A ∈ I.support x := by rw [hs]; simp
  have hB : B ∈ I.support x := by rw [hs]; simp
  obtain ⟨hlow,hcases⟩ := near_three_cases hI hdeg hA hB hNA hNB
  have h0 := branch_low_bound ha h8 hI
    (show 3 ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; exact hdeg.ge) hlow
  rw [root_three_sum hs hAm hBm hAB]
  rcases hcases with ⟨hab,hforced⟩ | ⟨hab,hlowB⟩
  · right
    have h1 := branch_forced_bound ha h8 hI hA (show 5 ≤ (I.neighborhood A).card by omega) hforced
    have h2 := branch_bound ha h8 hI hB (show 6 ≤ (I.neighborhood B).card by omega)
    have hh := add_le_add (add_le_add h0 h1) h2
    convert hh using 1 <;> simp [Constants.c] <;> ring
  · left
    have h1 := branch_bound ha h8 hI hA (show 5 ≤ (I.neighborhood A).card by omega)
    have h2 := branch_low_bound ha h8 hI (show 6 ≤ (I.neighborhood B).card by omega) hlowB
    have hh := add_le_add (add_le_add h0 h1) h2
    convert hh using 1 <;> ring

/-- The unequal overlapping `(3,5,5)` case has the strict triangle polynomial. -/
theorem rootCapacity_five_five_overlap_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A B : Row} (hI : I.WellFormed)
    (hdeg : I.degree x = 3) (hs : I.support x = {{x},A,B})
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hAB : A ≠ B)
    (hNA : (I.neighborhood A).card = 5) (hNB : (I.neighborhood B).card = 5)
    (hEne : I.externalNeighbors x A ≠ I.externalNeighbors x B)
    (hinter : ¬ Disjoint (I.externalNeighbors x A) (I.externalNeighbors x B)) :
    rootCapacity a I x ≤ 4*a⁻¹^6*a^I.rows.card := by
  have hA : A ∈ I.support x := by rw [hs]; simp
  have hB : B ∈ I.support x := by rw [hs]; simp
  obtain ⟨hlow,hfA,hfB⟩ := five_five_overlap hI hdeg hA hB hNA hNB hEne hinter
  have h0 := branch_low_bound ha h8 hI
    (show 3 ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; exact hdeg.ge) hlow
  have h1 := branch_forced_bound ha h8 hI hA (show 5 ≤ (I.neighborhood A).card by omega) hfA
  have h2 := branch_forced_bound ha h8 hI hB (show 5 ≤ (I.neighborhood B).card by omega) hfB
  rw [root_three_sum hs hAm hBm hAB]
  have hh := add_le_add (add_le_add h0 h1) h2
  convert hh using 1 <;> simp [Constants.c] <;> ring

theorem rootRatio_lt_of_capacity {a p : ℝ} (ha : 0 < a) {I : State} {x : ℕ}
    (hb : rootCapacity a I x ≤ p*a^I.rows.card) (hp : p < Constants.rho) :
    rootRatio a I x < Constants.rho := by
  unfold rootRatio
  apply (div_lt_iff₀ (pow_pos ha _)).mpr
  exact hb.trans_lt (mul_lt_mul_of_pos_right hp (pow_pos ha _))

/-- Two distinct equal-external-set branches contribute no more than one branch. -/
theorem equal_external_branch_sum {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A B : Row} {d : ℕ} (hI : I.WellFormed)
    (hA : A ∈ I.support x) (hB : B ∈ I.support x) (hAB : A ≠ B)
    (he : I.externalNeighbors x A = I.externalNeighbors x B)
    (hdA : d ≤ (I.neighborhood A).card) (hdB : d ≤ (I.neighborhood B).card) :
    phaseCapacity (exponentialWeight a) (I.reduce A) +
      phaseCapacity (exponentialWeight a) (I.reduce B) ≤ a⁻¹^d*a^I.rows.card := by
  by_cases hgA : (I.reduce A).NoEmptyColumn
  · have hgB : ¬ (I.reduce B).NoEmptyColumn := fun hg =>
      hAB (equal_externals_unique_nonfailed hI hA hB he hgA hg)
    rw [branch_eq_zero_of_not_good hgB,add_zero]
    exact branch_bound ha h8 hI hA hdA
  · rw [branch_eq_zero_of_not_good hgA,zero_add]
    exact branch_bound ha h8 hI hB hdB

/-- An ordinary three-row branching estimate. -/
theorem rootCapacity_three_ordinary {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A B : Row} {d e : ℕ} (hI : I.WellFormed)
    (hdeg : I.degree x = 3) (hs : I.support x = {{x},A,B})
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hAB : A ≠ B)
    (hd : d ≤ (I.neighborhood A).card) (he : e ≤ (I.neighborhood B).card) :
    rootCapacity a I x ≤ (a⁻¹^3+a⁻¹^d+a⁻¹^e)*a^I.rows.card := by
  have hU : ({x} : Row) ∈ I.support x := by rw [hs]; simp
  have hA : A ∈ I.support x := by rw [hs]; simp
  have hB : B ∈ I.support x := by rw [hs]; simp
  have h0 := branch_bound ha h8 hI hU
    (show 3 ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; exact hdeg.ge)
  have h1 := branch_bound ha h8 hI hA hd
  have h2 := branch_bound ha h8 hI hB he
  rw [root_three_sum hs hAm hBm hAB]
  convert add_le_add (add_le_add h0 h1) h2 using 1 <;> ring

/-- The `(3,5,5)` case is strict unless the pivot is regular. -/
theorem rootRatio_three_five_five_or_regular {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A B : Row} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hdeg : I.degree x = 3) (hs : I.support x = {{x},A,B})
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hAB : A ≠ B)
    (hNA : (I.neighborhood A).card = 5) (hNB : (I.neighborhood B).card = 5) :
    rootRatio a I x < Constants.rho ∨ I.Regular x := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hA : A ∈ I.support x := by rw [hs]; simp
  have hB : B ∈ I.support x := by rw [hs]; simp
  have hU : ({x} : Row) ∈ I.support x := by rw [hs]; simp
  by_cases he : I.externalNeighbors x A = I.externalNeighbors x B
  · left
    have hpair := equal_external_branch_sum ha h8 hI hA hB hAB he
      (show 5 ≤ (I.neighborhood A).card by omega) (show 5 ≤ (I.neighborhood B).card by omega)
    have h0 := branch_bound ha h8 hI hU
      (show 3 ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; exact hdeg.ge)
    have hb : rootCapacity a I x ≤ (a⁻¹^3+a⁻¹^5)*a^I.rows.card := by
      rw [root_three_sum hs hAm hBm hAB]
      convert add_le_add h0 hpair using 1 <;> ring
    apply rootRatio_lt_of_capacity ha0 hb
    have hn := Constants.poly_upper ha0 h8 [(1,3),(1,5)]
      (bound := Constants.rho) (by norm_num [Constants.evalPoly,Constants.invUpper,Constants.rho])
    simpa [Constants.evalPoly] using hn
  by_cases hd : Disjoint (I.externalNeighbors x A) (I.externalNeighbors x B)
  · right
    have hEA : (I.externalNeighbors x A).card = 2 := by
      rw [externalNeighbors_card (mem_support.mp hA).2,hNA,hdeg]
    have hEB : (I.externalNeighbors x B).card = 2 := by
      rw [externalNeighbors_card (mem_support.mp hB).2,hNB,hdeg]
    obtain ⟨y,hy,hAy,hdy⟩ := disjoint_externals_row_shape hI hcols hm hdeg hs hAm hEA hd
    have hswap : I.support x = {{x},B,A} := by rw [hs,Finset.pair_comm A B]
    obtain ⟨z,hz,hBz,hdz⟩ := disjoint_externals_row_shape hI hcols hm hdeg hswap hBm hEB hd.symm
    refine ⟨hm.1,hdeg,(mem_support.mp hU).1,?_⟩
    intro D hD hDm
    rw [hs] at hD
    rcases Finset.mem_insert.mp hD with hDU | hDAB
    · exact False.elim (hDm hDU)
    · rcases Finset.mem_insert.mp hDAB with hDA | hDB
      · rw [hDA,hAy]; simp [Ne.symm hy]
      · have hDB' : D = B := by simpa using hDB
        rw [hDB',hBz]; simp [Ne.symm hz]
  · left
    have hb := rootCapacity_five_five_overlap_bound ha h8 hI hdeg hs hAm hBm hAB hNA hNB he hd
    apply rootRatio_lt_of_capacity ha0 hb
    have hn := Constants.poly_upper ha0 h8 [(4,6)]
      (bound := Constants.rho) (by norm_num [Constants.evalPoly,Constants.invUpper,Constants.rho])
    simpa [Constants.evalPoly] using hn

/-- Degree three, with the singleton gap, is either strict or regular. -/
theorem rootRatio_degree_three_gap {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hdeg : I.degree x = 3) (hU : {x} ∈ I.rows)
    (hgap : ∀ A ∈ I.support x, A ≠ {x} → 5 ≤ (I.neighborhood A).card) :
    rootRatio a I x < Constants.rho ∨ I.Regular x := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hUs : ({x} : Row) ∈ I.support x := mem_support.mpr ⟨hU,by simp⟩
  have hc : ((I.support x).erase {x}).card = 2 := by
    have h := Finset.card_erase_add_one hUs
    change (I.support x).card = 3 at hdeg
    omega
  obtain ⟨A,B,hAB,hrows⟩ := Finset.card_eq_two.mp hc
  have hAs : A ∈ (I.support x).erase {x} := by rw [hrows]; simp
  have hBs : B ∈ (I.support x).erase {x} := by rw [hrows]; simp
  obtain ⟨hAm,hA⟩ := Finset.mem_erase.mp hAs
  obtain ⟨hBm,hB⟩ := Finset.mem_erase.mp hBs
  have hs : I.support x = {{x},A,B} := by
    rw [← Finset.insert_erase hUs,hrows]
  have orderedCase (A B : Row) (hs : I.support x = {{x},A,B})
      (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hAB : A ≠ B)
      (hord : (I.neighborhood A).card ≤ (I.neighborhood B).card) :
      rootRatio a I x < Constants.rho ∨ I.Regular x := by
    have hA : A ∈ I.support x := by rw [hs]; simp
    have hB : B ∈ I.support x := by rw [hs]; simp
    have hgA := hgap A hA hAm
    have hgB := hgap B hB hBm
    by_cases h6 : 6 ≤ (I.neighborhood A).card
    · left
      have hb := rootCapacity_three_ordinary ha h8 hI hdeg hs hAm hBm hAB h6 (show 6 ≤ (I.neighborhood B).card by omega)
      apply rootRatio_lt_of_capacity ha0 hb
      have hn := Constants.local_6 ha0 h8
      simpa [Constants.evalPoly,two_mul,add_assoc] using hn
    have he5 : (I.neighborhood A).card = 5 := by omega
    by_cases h7 : 7 ≤ (I.neighborhood B).card
    · left
      have hb := rootCapacity_three_ordinary ha h8 hI hdeg hs hAm hBm hAB hgA h7
      apply rootRatio_lt_of_capacity ha0 hb
      simpa [Constants.evalPoly,add_assoc] using Constants.local_5 ha0 h8
    have hcases : (I.neighborhood B).card = 5 ∨ (I.neighborhood B).card = 6 := by omega
    rcases hcases with he5B | he6B
    · exact rootRatio_three_five_five_or_regular ha h8 hI hcols hm hdeg hs hAm hBm hAB he5 he5B
    · left
      rcases rootCapacity_three_five_six_bound ha h8 hI hdeg hs hAm hBm hAB he5 he6B with hb | hb
      · apply rootRatio_lt_of_capacity ha0 hb
        have hn := Constants.local_12 ha0 h8
        convert hn using 1 <;> simp [Constants.evalPoly,Constants.c] <;> ring
      · apply rootRatio_lt_of_capacity ha0 hb
        simpa [Constants.evalPoly] using Constants.cycle_3 ha0 h8
  by_cases hord : (I.neighborhood A).card ≤ (I.neighborhood B).card
  · exact orderedCase A B hs hAm hBm hAB hord
  · exact orderedCase B A (hs.trans (by rw [Finset.pair_comm A B])) hBm hAm (Ne.symm hAB) (by omega)

end AlgorithmX
