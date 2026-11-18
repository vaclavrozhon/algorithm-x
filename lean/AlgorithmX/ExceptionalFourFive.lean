import AlgorithmX.ExceptionalBounds

namespace AlgorithmX
open State

private theorem sum_two_distinguished {s : Finset Row} {f : Row → ℝ}
    {A B : Row} {p q r : ℝ} (hA : A ∈ s) (hB : B ∈ s) (hAB : A ≠ B)
    (hp : f A ≤ p) (hq : f B ≤ q)
    (hr : ∀ D ∈ s, D ≠ A → D ≠ B → f D ≤ r) :
    (∑ D ∈ s, f D) ≤ p+q+((s.card-2 : ℕ):ℝ)*r := by
  classical
  have hBe : B ∈ s.erase A := Finset.mem_erase.mpr ⟨Ne.symm hAB,hB⟩
  have hcard : ((s.erase A).erase B).card = s.card-2 := by
    have h1 := Finset.card_erase_add_one hA
    have h2 := Finset.card_erase_add_one hBe
    omega
  have hb : (∑ D ∈ (s.erase A).erase B, f D) ≤ ((s.card-2 : ℕ):ℝ)*r := by
    calc
      _ ≤ ∑ _D ∈ (s.erase A).erase B, r := by
        apply Finset.sum_le_sum
        intro D hD
        obtain ⟨hDB,hDe⟩ := Finset.mem_erase.mp hD
        obtain ⟨hDA,hDs⟩ := Finset.mem_erase.mp hDe
        exact hr D hDs hDA hDB
      _ = _ := by simp [hcard]
  have heq : ((∑ D ∈ (s.erase A).erase B, f D)+f B)+f A = ∑ D ∈ s, f D := by
    rw [Finset.sum_erase_add _ _ hBe,Finset.sum_erase_add _ _ hA]
  have hh := add_le_add (add_le_add hb hq) hp
  rw [heq] at hh
  linarith

private theorem sum_three_distinguished {s : Finset Row} {f : Row → ℝ}
    {U A B : Row} {p q r z : ℝ} (hU : U ∈ s) (hA : A ∈ s) (hB : B ∈ s)
    (hAU : A ≠ U) (hBU : B ≠ U) (hAB : A ≠ B)
    (hp : f U ≤ p) (hq : f A ≤ q) (hr : f B ≤ r)
    (hz : ∀ D ∈ s, D ≠ U → D ≠ A → D ≠ B → f D ≤ z) :
    (∑ D ∈ s, f D) ≤ p+q+r+((s.card-3 : ℕ):ℝ)*z := by
  classical
  have hAe : A ∈ s.erase U := Finset.mem_erase.mpr ⟨hAU,hA⟩
  have hBe : B ∈ s.erase U := Finset.mem_erase.mpr ⟨hBU,hB⟩
  have hrest := sum_two_distinguished hAe hBe hAB hq hr
    (fun D hD hDA hDB => hz D (Finset.mem_erase.mp hD).2 (Finset.mem_erase.mp hD).1 hDA hDB)
  have hcard : (s.erase U).card-2 = s.card-3 := by
    have hc := Finset.card_erase_add_one hU
    omega
  rw [hcard] at hrest
  have hh := add_le_add hrest hp
  rw [Finset.sum_erase_add _ _ hU] at hh
  linarith

/-- One distinguished nonsingleton branch; every other nonsingleton branch has
a common deletion lower bound. -/
theorem rootCapacity_one_special {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A : Row} {d e : ℕ} (hI : I.WellFormed)
    (hU : {x} ∈ I.rows) (hA : A ∈ I.support x) (hAm : A ≠ {x})
    (hd : d ≤ (I.neighborhood A).card)
    (he : ∀ B ∈ I.support x, B ≠ {x} → B ≠ A → e ≤ (I.neighborhood B).card) :
    rootCapacity a I x ≤
      (a⁻¹^(I.degree x)+a⁻¹^d+((I.degree x-2:ℕ):ℝ)*a⁻¹^e)*a^I.rows.card := by
  have hUs : ({x} : Row) ∈ I.support x := mem_support.mpr ⟨hU,by simp⟩
  have h0 := branch_bound ha h8 hI hUs
    (show I.degree x ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; rfl)
  have h1 := branch_bound ha h8 hI hA hd
  have hrest : ∀ B ∈ I.support x, B ≠ {x} → B ≠ A →
      phaseCapacity (exponentialWeight a) (I.reduce B) ≤ a⁻¹^e*a^I.rows.card := by
    intro B hB hBm hBA
    exact branch_bound ha h8 hI hB (he B hB hBm hBA)
  have hh := sum_two_distinguished hUs hA (Ne.symm hAm) h0 h1 hrest
  change rootCapacity a I x ≤ _ at hh
  change rootCapacity a I x ≤ _
  convert hh using 1 <;> simp only [degree] <;> ring

/-- Two distinguished nonsingleton branches, for the degree-four fallback. -/
theorem rootCapacity_two_special {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A B : Row} {d e f : ℕ} (hI : I.WellFormed)
    (hU : {x} ∈ I.rows) (hA : A ∈ I.support x) (hB : B ∈ I.support x)
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hAB : A ≠ B)
    (hd : d ≤ (I.neighborhood A).card) (he : e ≤ (I.neighborhood B).card)
    (hf : ∀ C ∈ I.support x, C ≠ {x} → C ≠ A → C ≠ B → f ≤ (I.neighborhood C).card) :
    rootCapacity a I x ≤
      (a⁻¹^(I.degree x)+a⁻¹^d+a⁻¹^e+((I.degree x-3:ℕ):ℝ)*a⁻¹^f)*a^I.rows.card := by
  have hUs : ({x} : Row) ∈ I.support x := mem_support.mpr ⟨hU,by simp⟩
  have h0 := branch_bound ha h8 hI hUs
    (show I.degree x ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; rfl)
  have h1 := branch_bound ha h8 hI hA hd
  have h2 := branch_bound ha h8 hI hB he
  have hrest : ∀ C ∈ I.support x, C ≠ {x} → C ≠ A → C ≠ B →
      phaseCapacity (exponentialWeight a) (I.reduce C) ≤ a⁻¹^f*a^I.rows.card := by
    intro C hC hCm hCA hCB
    exact branch_bound ha h8 hI hC (hf C hC hCm hCA hCB)
  have hh := sum_three_distinguished hUs hA hB hAm hBm hAB h0 h1 h2 hrest
  change rootCapacity a I x ≤ _ at hh
  change rootCapacity a I x ≤ _
  convert hh using 1 <;> simp only [degree] <;> ring

/-- The homogeneous exceptional vectors in degrees four and five are strict. -/
theorem rootRatio_homogeneous_four_five {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hm : I.Minimum x)
    (hk : I.degree x = 4 ∨ I.degree x = 5) (hU : {x} ∈ I.rows)
    (hshape : ∀ A ∈ I.support x, A ≠ {x} → (I.neighborhood A).card = I.degree x+2) :
    rootRatio a I x < Constants.rho := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb := rootCapacity_homogeneous_bound ha h8 hI hm (by omega) hU hshape
  apply rootRatio_lt_of_capacity ha0 hb
  rcases hk with hk | hk
  · rw [hk]
    have hn := Constants.poly_upper ha0 h8 [(1,4),(1,6)] (bound := Constants.rho)
      (by norm_num [Constants.evalPoly,Constants.invUpper,Constants.rho])
    simpa [Constants.evalPoly] using hn
  · rw [hk]
    have hn := Constants.poly_upper ha0 h8 [(1,5),(1,7)] (bound := Constants.rho)
      (by norm_num [Constants.evalPoly,Constants.invUpper,Constants.rho])
    simpa [Constants.evalPoly] using hn

/-- All degree-five singleton-gap states are strict. -/
theorem rootRatio_degree_five_gap {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hm : I.Minimum x)
    (hk : I.degree x = 5) (hU : {x} ∈ I.rows)
    (hgap : ∀ A ∈ I.support x, A ≠ {x} → 7 ≤ (I.neighborhood A).card) :
    rootRatio a I x < Constants.rho := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  by_cases hex : ∃ A ∈ I.support x, A ≠ {x} ∧ 8 ≤ (I.neighborhood A).card
  · obtain ⟨A,hA,hAm,hbig⟩ := hex
    have hb := rootCapacity_one_special ha h8 hI hU hA hAm hbig
      (fun B hB hBm _ => hgap B hB hBm)
    rw [hk] at hb
    apply rootRatio_lt_of_capacity ha0 hb
    have hn := Constants.local_9 ha0 h8
    convert hn using 1 <;> norm_num [Constants.evalPoly] <;> ring
  · apply rootRatio_homogeneous_four_five ha h8 hI hm (Or.inr hk) hU
    intro A hA hAm
    have hsmall : ¬ 8 ≤ (I.neighborhood A).card := fun h => hex ⟨A,hA,hAm,h⟩
    have hlo := hgap A hA hAm
    omega

private theorem root_four_sum {a : ℝ} {I : State} {x : ℕ} {A B C : Row}
    (hs : I.support x = {{x},A,B,C})
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hCm : C ≠ {x})
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    rootCapacity a I x = phaseCapacity (exponentialWeight a) (I.reduce {x}) +
      phaseCapacity (exponentialWeight a) (I.reduce A) + phaseCapacity (exponentialWeight a) (I.reduce B) +
      phaseCapacity (exponentialWeight a) (I.reduce C) := by
  simp [rootCapacity,hs,Ne.symm hAm,Ne.symm hBm,Ne.symm hCm,hAB,hAC,hBC,add_assoc]

/-- Both structural alternatives of `(4,6,6,7)` have a uniform reserve. -/
theorem rootRatio_four_six_six_seven {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} {A B C : Row} (hI : I.WellFormed) (hm : I.Minimum x)
    (hdeg : I.degree x = 4) (hs : I.support x = {{x},A,B,C})
    (hAm : A ≠ {x}) (hBm : B ≠ {x}) (hCm : C ≠ {x})
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hNA : (I.neighborhood A).card = 6) (hNB : (I.neighborhood B).card = 6)
    (hNC : (I.neighborhood C).card = 7) : rootRatio a I x < Constants.rho := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hU : ({x} : Row) ∈ I.support x := by rw [hs]; simp
  have hA : A ∈ I.support x := by rw [hs]; simp
  have hB : B ∈ I.support x := by rw [hs]; simp
  have hC : C ∈ I.support x := by rw [hs]; simp
  have hCbound := branch_bound ha h8 hI hC (show 7 ≤ (I.neighborhood C).card by omega)
  by_cases he : I.externalNeighbors x A = I.externalNeighbors x B
  · have hpair := equal_external_branch_sum ha h8 hI hA hB hAB he
      (show 6 ≤ (I.neighborhood A).card by omega) (show 6 ≤ (I.neighborhood B).card by omega)
    have h0 := branch_bound ha h8 hI hU
      (show 4 ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; exact hdeg.ge)
    have hb : rootCapacity a I x ≤ (a⁻¹^4+a⁻¹^6+a⁻¹^7)*a^I.rows.card := by
      rw [root_four_sum hs hAm hBm hCm hAB hAC hBC]
      convert add_le_add (add_le_add h0 hpair) hCbound using 1 <;> ring
    apply rootRatio_lt_of_capacity ha0 hb
    simpa [Constants.evalPoly,add_assoc] using Constants.local_10 ha0 h8
  · obtain ⟨hlow,hfA,hfB⟩ := four_six_six_seven_different hI hm hdeg
      (mem_support.mp hU).1 hA hB hC hNA hNB hNC he
    have h0 := branch_low_bound ha h8 hI
      (show 4 ≤ (I.neighborhood {x}).card by rw [neighborhood_singleton]; exact hdeg.ge) hlow
    have h1 := branch_forced_bound ha h8 hI hA (show 6 ≤ (I.neighborhood A).card by omega) hfA
    have h2 := branch_forced_bound ha h8 hI hB (show 6 ≤ (I.neighborhood B).card by omega) hfB
    have hb : rootCapacity a I x ≤ (5*a⁻¹^7)*a^I.rows.card := by
      rw [root_four_sum hs hAm hBm hCm hAB hAC hBC]
      convert add_le_add (add_le_add (add_le_add h0 h1) h2) hCbound using 1 <;>
        simp [Constants.c] <;> ring
    apply rootRatio_lt_of_capacity ha0 hb
    have hn := Constants.poly_upper ha0 h8 [(5,7)] (bound := Constants.rho)
      (by norm_num [Constants.evalPoly,Constants.invUpper,Constants.rho])
    simpa [Constants.evalPoly] using hn

/-- All degree-four singleton-gap states are strict. -/
theorem rootRatio_degree_four_gap {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hm : I.Minimum x)
    (hk : I.degree x = 4) (hU : {x} ∈ I.rows)
    (hgap : ∀ A ∈ I.support x, A ≠ {x} → 6 ≤ (I.neighborhood A).card) :
    rootRatio a I x < Constants.rho := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hUs : ({x} : Row) ∈ I.support x := mem_support.mpr ⟨hU,by simp⟩
  by_cases hex8 : ∃ A ∈ I.support x, A ≠ {x} ∧ 8 ≤ (I.neighborhood A).card
  · obtain ⟨A,hA,hAm,hbig⟩ := hex8
    have hb := rootCapacity_one_special ha h8 hI hU hA hAm hbig
      (fun B hB hBm _ => hgap B hB hBm)
    rw [hk] at hb
    apply rootRatio_lt_of_capacity ha0 hb
    have hn := Constants.local_7 ha0 h8
    convert hn using 1 <;> norm_num [Constants.evalPoly] <;> ring
  have hupper : ∀ A ∈ I.support x, A ≠ {x} → (I.neighborhood A).card ≤ 7 := by
    intro A hA hAm
    have hn : ¬ 8 ≤ (I.neighborhood A).card := fun h => hex8 ⟨A,hA,hAm,h⟩
    omega
  by_cases hex7 : ∃ C ∈ I.support x, C ≠ {x} ∧ 7 ≤ (I.neighborhood C).card
  · obtain ⟨C,hC,hCm,hCge⟩ := hex7
    have hNC : (I.neighborhood C).card = 7 := le_antisymm (hupper C hC hCm) hCge
    by_cases hexOther : ∃ A ∈ I.support x, A ≠ {x} ∧ A ≠ C ∧ 7 ≤ (I.neighborhood A).card
    · obtain ⟨A,hA,hAm,hAC,hAge⟩ := hexOther
      have hb := rootCapacity_two_special ha h8 hI hU hA hC hAm hCm hAC hAge hCge
        (fun B hB hBm _ _ => hgap B hB hBm)
      rw [hk] at hb
      apply rootRatio_lt_of_capacity ha0 hb
      have hn := Constants.local_8 ha0 h8
      convert hn using 1 <;> norm_num [Constants.evalPoly] <;> ring
    have hother6 : ∀ A ∈ I.support x, A ≠ {x} → A ≠ C → (I.neighborhood A).card = 6 := by
      intro A hA hAm hAC
      have hlo := hgap A hA hAm
      have hn : ¬ 7 ≤ (I.neighborhood A).card := fun h => hexOther ⟨A,hA,hAm,hAC,h⟩
      omega
    have hCe : C ∈ (I.support x).erase {x} := Finset.mem_erase.mpr ⟨hCm,hC⟩
    have hc : (((I.support x).erase {x}).erase C).card = 2 := by
      have h1 := Finset.card_erase_add_one hUs
      have h2 := Finset.card_erase_add_one hCe
      change (I.support x).card = 4 at hk
      omega
    obtain ⟨A,B,hAB,hrows⟩ := Finset.card_eq_two.mp hc
    have hAs : A ∈ ((I.support x).erase {x}).erase C := by rw [hrows]; simp
    have hBs : B ∈ ((I.support x).erase {x}).erase C := by rw [hrows]; simp
    obtain ⟨hAC,hAe⟩ := Finset.mem_erase.mp hAs
    obtain ⟨hBC,hBe⟩ := Finset.mem_erase.mp hBs
    obtain ⟨hAm,hA⟩ := Finset.mem_erase.mp hAe
    obtain ⟨hBm,hB⟩ := Finset.mem_erase.mp hBe
    have hs : I.support x = {{x},A,B,C} := by
      have h0 := Finset.insert_erase hUs
      have h1 := Finset.insert_erase hCe
      rw [hrows] at h1
      rw [← h1] at h0
      rw [← h0]
      ext D
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    exact rootRatio_four_six_six_seven ha h8 hI hm hk hs hAm hBm hCm hAB hAC hBC
      (hother6 A hA hAm hAC) (hother6 B hB hBm hBC) hNC
  · apply rootRatio_homogeneous_four_five ha h8 hI hm (Or.inl hk) hU
    intro A hA hAm
    have hlo := hgap A hA hAm
    have hn : ¬ 7 ≤ (I.neighborhood A).card := fun h => hex7 ⟨A,hA,hAm,h⟩
    omega

end AlgorithmX
