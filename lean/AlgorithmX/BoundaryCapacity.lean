import AlgorithmX.LowPhase
import AlgorithmX.LowDegreeReduction
import AlgorithmX.HighDegreeLocal

/-!
# Capacities of residual boundary states

`boundaryRatio a I A` measures the phase after covering boundary items `A`,
normalized by the number of rows before that coverage. The finite item set `A`
need not itself be an available option: it represents the outside part of a
prescribed path pattern.
-/
namespace AlgorithmX
open State

noncomputable def boundaryRatio (a : ℝ) (I : State) (A : Row) : ℝ :=
  phaseCapacity (exponentialWeight a) (I.reduce A) / a^I.rows.card

@[simp] theorem boundaryRatio_empty (a : ℝ) (I : State) : boundaryRatio a I ∅ = phaseRatio a I := by
  simp [boundaryRatio,phaseRatio,State.reduce]

/-- Covering one boundary removes its support from the other boundary's support. -/
theorem boundary_remaining_degree (I : State) (u z : ℕ) :
    (I.reduce {u}).degree z + ((I.support z) ∩ (I.support u)).card = I.degree z := by
  change ((I.reduce {u}).support z).card + _ = _
  rw [support_reduce_eq_sdiff_neighborhood,neighborhood_singleton]
  exact Finset.card_sdiff_add_card_inter _ _

/-- The number removed by covering both boundaries is the union of their supports. -/
theorem boundary_both_deleted (I : State) (u z : ℕ) :
    (I.neighborhood {u,z}).card + ((I.support u) ∩ (I.support z)).card = I.degree u + I.degree z := by
  rw [neighborhood_pair]
  exact Finset.card_union_add_card_inter _ _

/-- An arbitrary boundary-item reduction inherits the ordinary phase bound. -/
theorem boundaryRatio_le_deleted {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {A : Row} {d : ℕ}
    (hd : d ≤ (I.neighborhood A).card) : boundaryRatio a I A ≤ a⁻¹^d := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  apply (div_le_iff₀ (pow_pos ha0 _)).mpr
  have hb := phaseCapacity_reduce_discount ha (show (0:ℝ) ≤ 1 by norm_num) hd
    (by simpa using (phaseCapacity_bounds ha h8 (I.reduce A) (I.reduce_wellFormed hI A)).1)
  simpa using hb

theorem boundaryRatio_le_discount {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {A : Row} {d : ℕ}
    (hd : d ≤ (I.neighborhood A).card) (hlow : HasSmallColumn (I.reduce A)) :
    boundaryRatio a I A ≤ Constants.c a*a⁻¹^d := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  apply (div_le_iff₀ (pow_pos ha0 _)).mpr
  have hc0 : 0 ≤ Constants.c a := by unfold Constants.c; positivity
  exact phaseCapacity_reduce_discount ha hc0 hd
    ((phaseCapacity_bounds ha h8 (I.reduce A) (I.reduce_wellFormed hI A)).2 hlow)

theorem boundaryRatio_eq_zero {a : ℝ} {I : State} {A : Row} {z : ℕ}
    (hz : z ∈ (I.reduce A).items) (hd : (I.reduce A).degree z = 0) :
    boundaryRatio a I A = 0 := by
  unfold boundaryRatio
  rw [phaseCapacity_eq_zero hz hd,zero_div]

/-- Any degree-one column can be prescribed first when bounding a phase. -/
theorem phaseCapacity_degree_one {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {z : ℕ} (hz : z ∈ I.items) (hd : I.degree z = 1) :
    phaseCapacity (exponentialWeight a) I ≤ a⁻¹*a^I.rows.card := by
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  obtain ⟨B,hs⟩ := Finset.card_eq_one.mp hd
  have hb : B ∈ I.support z := by rw [hs]; simp
  have hphase := phaseCapacity_le_low_column (exponentialWeight a) (fun J => pow_nonneg ha0 _) hz (by omega)
  rw [Finset.sum_coe_sort (I.support z) (fun A => phaseCapacity (exponentialWeight a) (I.reduce A)),hs] at hphase
  simp only [Finset.sum_singleton] at hphase
  have hdel : 1 ≤ (I.neighborhood B).card := by
    have h := degree_le_neighborhood_card (I := I) (mem_support.mp hb).2
    omega
  apply hphase.trans
  simpa using phaseCapacity_reduce_bound ha hI hb hdel
    (fun J hJ _ => (phaseCapacity_bounds ha h8 J hJ).1)

theorem boundaryRatio_le_forced {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {A : Row} {d : ℕ} {z : ℕ}
    (hd : d ≤ (I.neighborhood A).card)
    (hz : z ∈ (I.reduce A).items) (hone : (I.reduce A).degree z = 1) :
    boundaryRatio a I A ≤ a⁻¹^(d+1) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  apply (div_le_iff₀ (pow_pos ha0 _)).mpr
  have hc := phaseCapacity_degree_one ha h8 (I.reduce_wellFormed hI A) hz hone
  have hh := phaseCapacity_reduce_discount ha (inv_nonneg.mpr ha0.le) hd hc
  convert hh using 1 <;> rw [pow_succ] <;> ring

/-- Conservative terminal discount used when both original boundaries have
at least three outside options. -/
noncomputable def boundaryTailFactor (a : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else if d = 1 then a⁻¹ else 1

/-- Covering one boundary costs its degree; an emptied or forced other boundary
improves that estimate. This supplies the high/high boundary functional. -/
theorem boundary_single_factor {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hz : z ∈ I.items) (hzu : z ≠ u) :
    boundaryRatio a I {u} ≤ a⁻¹^(I.degree u) * boundaryTailFactor a ((I.reduce {u}).degree z) := by
  have hz' : z ∈ (I.reduce {u}).items := Finset.mem_sdiff.mpr ⟨hz,by simpa using hzu⟩
  have hdel : I.degree u ≤ (I.neighborhood {u}).card := by rw [neighborhood_singleton]; rfl
  by_cases hzero : (I.reduce {u}).degree z = 0
  · rw [boundaryRatio_eq_zero hz' hzero,boundaryTailFactor,if_pos hzero]
    simp
  by_cases hone : (I.reduce {u}).degree z = 1
  · rw [boundaryTailFactor,if_neg hzero,if_pos hone]
    simpa [pow_succ] using boundaryRatio_le_forced ha h8 hI hdel hz' hone
  · rw [boundaryTailFactor,if_neg hzero,if_neg hone,mul_one]
    exact boundaryRatio_le_deleted ha h8 hI hdel

/-- If both two-option boundaries have identical supports, covering only one
fails; covering both deletes exactly two rows. -/
theorem boundary_identical_pairs {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hs : I.support u = I.support z) :
    phaseRatio a I ≤ Constants.c a ∧ boundaryRatio a I {u} = 0 ∧
    boundaryRatio a I {z} = 0 ∧ boundaryRatio a I {u,z} ≤ a⁻¹^2 := by
  have hd1 : (I.reduce {u}).degree z = 0 := by
    change ((I.reduce {u}).support z).card = 0
    rw [support_reduce_eq_sdiff_neighborhood,neighborhood_singleton,hs,Finset.sdiff_self]
    simp
  have hd2 : (I.reduce {z}).degree u = 0 := by
    change ((I.reduce {z}).support u).card = 0
    rw [support_reduce_eq_sdiff_neighborhood,neighborhood_singleton,←hs,Finset.sdiff_self]
    simp
  refine ⟨phaseRatio_le_c ha h8 hI ⟨u,hu,by omega⟩,?_,?_,?_⟩
  · exact boundaryRatio_eq_zero (Finset.mem_sdiff.mpr ⟨hz,by simpa using Ne.symm huz⟩) hd1
  · exact boundaryRatio_eq_zero (Finset.mem_sdiff.mpr ⟨hu,by simpa using huz⟩) hd2
  · apply boundaryRatio_le_deleted ha h8 hI
    rw [neighborhood_pair,←hs,Finset.union_self]
    exact hdu.ge

/-- Irregularity inherited from a maximal regular path: if the boundary has
a singleton, its other residual row has at least three items. -/
def BoundaryIrregular (I : State) (u : ℕ) : Prop :=
  {u} ∈ I.rows → ∀ A ∈ I.support u, A ≠ {u} → 3 ≤ A.card

/-- Two disjoint residual pairs receive the stronger `c E` discount when one
boundary comes from an irregular endpoint of a maximal regular path. -/
theorem phaseRatio_disjoint_boundary_pairs {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) (hcols : I.DistinctColumns) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : I.degree z = 2)
    (hdis : Disjoint (I.support u) (I.support z))
    (hhigh : ∀ y ∈ I.items, y ≠ u → y ≠ z → 3 ≤ I.degree y)
    (hirr : BoundaryIrregular I u) : phaseRatio a I ≤ Constants.c a * Constants.E a := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hc0 : 0 ≤ Constants.c a := by unfold Constants.c; positivity
  have hmono : I.Minimum u := by
    refine ⟨hu,?_⟩
    intro y hy
    by_cases hyu : y = u
    · simp [hyu]
    by_cases hyz : y = z
    · rw [hyz,hdu,hdz]
    · have h := hhigh y hy hyu hyz
      omega
  have hznot : ∀ A ∈ I.support u, z ∉ A := by
    intro A hA hza
    exact Finset.disjoint_left.mp hdis hA (mem_support.mpr ⟨(mem_support.mp hA).1,hza⟩)
  have hchild : ∀ A ∈ I.support u,
      phaseCapacity (exponentialWeight a) (I.reduce A) ≤ Constants.c a*a^(I.reduce A).rows.card := by
    intro A hA
    apply (phaseCapacity_bounds ha h8 (I.reduce A) (I.reduce_wellFormed hI A)).2
    refine ⟨z,Finset.mem_sdiff.mpr ⟨hz,hznot A hA⟩,?_⟩
    have h := I.degree_reduce_le A z
    omega
  obtain ⟨B,C,hBC,hs⟩ := Finset.card_eq_two.mp hdu
  have hB : B ∈ I.support u := by rw [hs]; simp
  have hC : C ∈ I.support u := by rw [hs]; simp
  have hlarge : ∀ y ∈ B ∪ C, y ≠ u → 3 ≤ I.degree y := by
    intro y hy hyu
    have hav : ∃ A ∈ I.support u, y ∈ A := by
      rcases Finset.mem_union.mp hy with hyB | hyC
      · exact ⟨B,hB,hyB⟩
      · exact ⟨C,hC,hyC⟩
    obtain ⟨A,hA,hyA⟩ := hav
    have hyI := (hI A (mem_support.mp hA).1).2 hyA
    have hyz : y ≠ z := fun h => hznot A hA (h ▸ hyA)
    exact hhigh y hyI hyu hyz
  have hsum (d e : ℕ) (hd : d ≤ (I.neighborhood B).card) (he : e ≤ (I.neighborhood C).card) :
      phaseCapacity (exponentialWeight a) I ≤
        Constants.c a*(a⁻¹^d+a⁻¹^e)*a^I.rows.card := by
    have h1 := phaseCapacity_reduce_discount ha hc0 hd (hchild B hB)
    have h2 := phaseCapacity_reduce_discount ha hc0 he (hchild C hC)
    rw [phaseCapacity_pair_eq (exponentialWeight a) (fun J => pow_nonneg ha0.le _) hmono hs hBC]
    convert add_le_add h1 h2 using 1 <;> ring
  have hlarge_count (V : Row) (hV : V ∈ I.support u) (hVm : V ≠ {u}) (hU : {u} ∈ I.rows) :
      5 ≤ (I.neighborhood V).card := by
    have hl : ∀ y ∈ V, y ≠ u → 3 ≤ I.degree y := by
      intro y hy hyu
      have hyI := (hI V (mem_support.mp hV).1).2 hy
      exact hhigh y hyI hyu (fun heq => hznot V hV (heq ▸ hy))
    have hge := pair_singleton_other_ge_four hU (mem_support.mp hV).2 hVm hl
    by_contra hnot
    have hfour : (I.neighborhood V).card = 4 := by omega
    obtain ⟨y,hy,hshape,hdy,hsy⟩ := pair_singleton_four_shape hI hcols hU
      (mem_support.mp hV).1 (mem_support.mp hV).2 hVm hl hfour
    have hcard := hirr hU V hV hVm
    rw [hshape] at hcard
    have htwo : ({u,y} : Row).card = 2 := by simp [Ne.symm hy]
    omega
  apply (div_le_iff₀ (pow_pos ha0 _)).mpr
  by_cases hBm : B = {u}
  · have hCm : C ≠ {u} := by intro heq; exact hBC (hBm.trans heq.symm)
    have hU : {u} ∈ I.rows := hBm ▸ (mem_support.mp hB).1
    have h5 := hlarge_count C hC hCm hU
    have h2 : 2 ≤ (I.neighborhood B).card := by rw [hBm,neighborhood_singleton]; exact hdu.ge
    simpa [Constants.E] using hsum 2 5 h2 h5
  by_cases hCm : C = {u}
  · have hU : {u} ∈ I.rows := hCm ▸ (mem_support.mp hC).1
    have h5 := hlarge_count B hB hBm hU
    have h2 : 2 ≤ (I.neighborhood C).card := by rw [hCm,neighborhood_singleton]; exact hdu.ge
    simpa [Constants.E,add_comm] using hsum 5 2 h5 h2
  have hcounts := pair_nonsingleton_deletion_counts (mem_support.mp hB).1 (mem_support.mp hC).1
    (mem_support.mp hB).2 (mem_support.mp hC).2 hBC hBm hCm hlarge
  have hb : phaseCapacity (exponentialWeight a) I ≤ Constants.c a*Constants.b a*a^I.rows.card := by
    rcases hcounts with ⟨h3,h4⟩ | ⟨h4,h3⟩
    · simpa [Constants.b] using hsum 3 4 h3 h4
    · simpa [Constants.b,add_comm] using hsum 4 3 h4 h3
  have hconst := Constants.phase_constant_order ha0 h8
  have hbE : Constants.b a ≤ Constants.E a := hconst.2.2.2.1.le
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbE hc0) (pow_nonneg ha0.le _))

/-- A nonstandard three-row degree-two path has the strict discount `b`.
An extra item of degree at least three forces an additional deletion in one
of its two assignments, or makes the two-private-row assignment fail. -/
theorem phaseRatio_three_row_extra {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ} {U B V : Row}
    (hu : u ∈ I.items) (hz : z ∈ I.items)
    (hUB : U ≠ B) (hBV : B ≠ V) (hUV : U ≠ V)
    (hsu : I.support u = {U,B}) (hsz : I.support z = {B,V})
    (hextra : ∃ w, (w ∈ U ∨ w ∈ B ∨ w ∈ V) ∧ 3 ≤ I.degree w) :
    phaseRatio a I ≤ Constants.b a := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hUs : U ∈ I.support u := by rw [hsu]; simp
  have hBu : B ∈ I.support u := by rw [hsu]; simp
  have hBz : B ∈ I.support z := by rw [hsz]; simp
  have hVs : V ∈ I.support z := by rw [hsz]; simp
  have huU := (mem_support.mp hUs).2
  have huB := (mem_support.mp hBu).2
  have hzB := (mem_support.mp hBz).2
  have hzV := (mem_support.mp hVs).2
  have hzU : z ∉ U := by
    intro h
    have hh : U ∈ I.support z := mem_support.mpr ⟨(mem_support.mp hUs).1,h⟩
    rw [hsz] at hh
    simp [hUB,hUV] at hh
  let T : Finset Row := {U,B,V}
  have ht : T.card = 3 := by simp [T,hUB,hUV,hBV]
  have hbase : ∀ A : Row, u ∈ A → z ∈ A → T ⊆ I.neighborhood A := by
    intro A hua hza D hD
    have hcases : D = U ∨ D = B ∨ D = V := by simpa [T] using hD
    rcases hcases with rfl | rfl | rfl
    · exact support_subset_neighborhood hua hUs
    · exact support_subset_neighborhood hua hBu
    · exact support_subset_neighborhood hza hVs
  have hsubB := hbase B huB hzB
  have hsubUV := hbase (U ∪ V) (Finset.mem_union_left V huU) (Finset.mem_union_right U hzV)
  have hb3 : 3 ≤ (I.neighborhood B).card := by
    have h := Finset.card_le_card hsubB
    omega
  have huv3 : 3 ≤ (I.neighborhood (U ∪ V)).card := by
    have h := Finset.card_le_card hsubUV
    omega
  have hphase : phaseCapacity (exponentialWeight a) I ≤
      phaseCapacity (exponentialWeight a) (I.reduce U) +
      phaseCapacity (exponentialWeight a) (I.reduce B) := by
    have hd : I.degree u ≤ 2 := by simp [degree,hsu,hUB]
    have h := phaseCapacity_le_low_column (exponentialWeight a) (fun J => pow_nonneg ha0.le _) hu hd
    rw [Finset.sum_coe_sort (I.support u) (fun A => phaseCapacity (exponentialWeight a) (I.reduce A)),hsu] at h
    simpa [hUB] using h
  have hzChild : z ∈ (I.reduce U).items := Finset.mem_sdiff.mpr ⟨hz,hzU⟩
  by_cases hdis : Disjoint U V
  · have hforce : (I.reduce U).support z = {V} := by
      ext D
      constructor
      · intro hD
        have hDs := I.support_reduce_subset U z hD
        rw [hsz] at hDs
        rcases Finset.mem_insert.mp hDs with hDB | hDV
        · have hdu := (mem_reduce_rows.mp (mem_support.mp hD).1).2
          have hbu : Disjoint B U := hDB ▸ hdu
          exact False.elim (Finset.disjoint_left.mp hbu huB huU)
        · exact hDV
      · intro hD
        have hDV : D = V := by simpa using hD
        subst D
        exact mem_support.mpr ⟨mem_reduce_rows.mpr ⟨(mem_support.mp hVs).1,hdis.symm⟩,hzV⟩
    have hforced := phaseCapacity_le_low_column (exponentialWeight a) (fun J => pow_nonneg ha0.le _)
      hzChild (show (I.reduce U).degree z ≤ 2 by simp [degree,hforce])
    rw [Finset.sum_coe_sort ((I.reduce U).support z)
      (fun A => phaseCapacity (exponentialWeight a) ((I.reduce U).reduce A)),hforce] at hforced
    simp only [Finset.sum_singleton] at hforced
    rw [← I.reduce_union U V] at hforced
    have hbig : 4 ≤ (I.neighborhood B).card ∨ 4 ≤ (I.neighborhood (U ∪ V)).card := by
      by_contra hn
      have hbSmall : (I.neighborhood B).card ≤ 3 := by omega
      have huvSmall : (I.neighborhood (U ∪ V)).card ≤ 3 := by omega
      have heB : I.neighborhood B = T :=
        (Finset.eq_of_subset_of_card_le hsubB (by omega)).symm
      have heUV : I.neighborhood (U ∪ V) = T :=
        (Finset.eq_of_subset_of_card_le hsubUV (by omega)).symm
      obtain ⟨w,hw,hdegw⟩ := hextra
      have hs : I.support w ⊆ T := by
        rcases hw with hwU | hwB | hwV
        · rw [← heUV]
          exact support_subset_neighborhood (Finset.mem_union_left V hwU)
        · rw [← heB]
          exact support_subset_neighborhood hwB
        · rw [← heUV]
          exact support_subset_neighborhood (Finset.mem_union_right U hwV)
      have heS : I.support w = T := Finset.eq_of_subset_of_card_le hs (by simpa [ht] using hdegw)
      have hwU : w ∈ U := (mem_support.mp (show U ∈ I.support w by rw [heS]; simp [T])).2
      have hwV : w ∈ V := (mem_support.mp (show V ∈ I.support w by rw [heS]; simp [T])).2
      exact Finset.disjoint_left.mp hdis hwU hwV
    have hcap : phaseCapacity (exponentialWeight a) I ≤
        phaseCapacity (exponentialWeight a) (I.reduce (U ∪ V)) +
        phaseCapacity (exponentialWeight a) (I.reduce B) :=
      hphase.trans (add_le_add hforced le_rfl)
    apply (div_le_iff₀ (pow_pos ha0 _)).mpr
    have ratioToCap (A : Row) (d : ℕ) (hd : d ≤ (I.neighborhood A).card) :
        phaseCapacity (exponentialWeight a) (I.reduce A) ≤ a⁻¹^d*a^I.rows.card :=
      (div_le_iff₀ (pow_pos ha0 _)).mp (boundaryRatio_le_deleted ha h8 hI hd)
    rcases hbig with hb4 | huv4
    · have h1 := ratioToCap (U ∪ V) 3 huv3
      have h2 := ratioToCap B 4 hb4
      apply hcap.trans
      convert add_le_add h1 h2 using 1 <;> simp [Constants.b] <;> ring
    · have h1 := ratioToCap (U ∪ V) 4 huv4
      have h2 := ratioToCap B 3 hb3
      apply hcap.trans
      convert add_le_add h1 h2 using 1 <;> simp [Constants.b] <;> ring
  · have hzero : (I.reduce U).degree z = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro D hD
      have hDs := I.support_reduce_subset U z hD
      rw [hsz] at hDs
      have hd := (mem_reduce_rows.mp (mem_support.mp hD).1).2
      rcases Finset.mem_insert.mp hDs with hDB | hDV
      · have hbu : Disjoint B U := hDB ▸ hd
        exact Finset.disjoint_left.mp hbu huB huU
      · have hDV' : D = V := by simpa using hDV
        have hvu : Disjoint V U := hDV' ▸ hd
        exact hdis hvu.symm
    rw [phaseCapacity_eq_zero hzChild hzero,zero_add] at hphase
    apply (div_le_iff₀ (pow_pos ha0 _)).mpr
    have hb := (div_le_iff₀ (pow_pos ha0 _)).mp (boundaryRatio_le_deleted ha h8 hI hb3)
    have hcoeff : a⁻¹^3 ≤ Constants.b a := by
      have hp : 0 ≤ a⁻¹^4 := by positivity
      unfold Constants.b
      linarith
    exact hphase.trans (hb.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg ha0.le _)))

/-- Irregularity of the first boundary supplies the extra high-degree item
needed for the strict three-row path discount. -/
theorem phaseRatio_overlap_boundary_path {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ} {U B V : Row}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hUB : U ≠ B) (hBV : B ≠ V) (hUV : U ≠ V)
    (hsu : I.support u = {U,B}) (hsz : I.support z = {B,V})
    (hhigh : ∀ w ∈ I.items, w ≠ u → w ≠ z → 3 ≤ I.degree w)
    (hirr : BoundaryIrregular I u) : phaseRatio a I ≤ Constants.b a := by
  have hUs : U ∈ I.support u := by rw [hsu]; simp
  have hBs : B ∈ I.support u := by rw [hsu]; simp
  have hBz : B ∈ I.support z := by rw [hsz]; simp
  have huU := (mem_support.mp hUs).2
  have huB := (mem_support.mp hBs).2
  have hzB := (mem_support.mp hBz).2
  have hzU : z ∉ U := by
    intro h
    have hh : U ∈ I.support z := mem_support.mpr ⟨(mem_support.mp hUs).1,h⟩
    rw [hsz] at hh
    simp [hUB,hUV] at hh
  apply phaseRatio_three_row_extra ha h8 hI hu hz hUB hBV hUV hsu hsz
  by_cases hUm : U = {u}
  · have hBm : B ≠ {u} := by
      intro h
      have heq : z = u := by simpa [h] using hzB
      exact huz heq.symm
    have hUrow : {u} ∈ I.rows := hUm ▸ (mem_support.mp hUs).1
    have hc := hirr hUrow B hBs hBm
    have hn : ¬ B ⊆ {u,z} := by
      intro hs
      have hcard := Finset.card_le_card hs
      have htwo : ({u,z} : Row).card = 2 := by simp [huz]
      omega
    obtain ⟨w,hw,hwn⟩ := Finset.not_subset.mp hn
    have hwu : w ≠ u := by intro heq; apply hwn; simp [heq]
    have hwz : w ≠ z := by intro heq; apply hwn; simp [heq]
    exact ⟨w,Or.inr (Or.inl hw),hhigh w ((hI B (mem_support.mp hBs).1).2 hw) hwu hwz⟩
  · have hn : ¬ U ⊆ {u} := fun hs => hUm (Finset.Subset.antisymm hs (by simpa using huU))
    obtain ⟨w,hw,hwn⟩ := Finset.not_subset.mp hn
    have hwu : w ≠ u := by simpa using hwn
    have hwz : w ≠ z := fun heq => hzU (heq ▸ hw)
    exact ⟨w,Or.inl hw,hhigh w ((hI U (mem_support.mp hUs).1).2 hw) hwu hwz⟩

/-- Complete residual table row for two disjoint two-option boundaries. -/
theorem boundary_disjoint_pairs_table {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) (hcols : I.DistinctColumns) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : I.degree z = 2)
    (hdis : Disjoint (I.support u) (I.support z))
    (hhigh : ∀ y ∈ I.items, y ≠ u → y ≠ z → 3 ≤ I.degree y)
    (hirr : BoundaryIrregular I u) :
    phaseRatio a I ≤ Constants.c a*Constants.E a ∧
    boundaryRatio a I {u} ≤ Constants.c a*a⁻¹^2 ∧
    boundaryRatio a I {z} ≤ Constants.c a*a⁻¹^2 ∧
    boundaryRatio a I {u,z} ≤ a⁻¹^4 := by
  have hi : ((I.support u) ∩ (I.support z)).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdis]; simp
  have hi' : ((I.support z) ∩ (I.support u)).card = 0 := by rw [Finset.inter_comm]; exact hi
  have hd1 := boundary_remaining_degree I u z
  have hd2 := boundary_remaining_degree I z u
  have hboth := boundary_both_deleted I u z
  refine ⟨phaseRatio_disjoint_boundary_pairs ha h8 hI hcols hu hz huz hdu hdz hdis hhigh hirr,?_,?_,?_⟩
  · apply boundaryRatio_le_discount ha h8 hI
      (show 2 ≤ (I.neighborhood {u}).card by rw [neighborhood_singleton]; exact hdu.ge)
    exact ⟨z,Finset.mem_sdiff.mpr ⟨hz,by simpa using Ne.symm huz⟩,by omega⟩
  · apply boundaryRatio_le_discount ha h8 hI
      (show 2 ≤ (I.neighborhood {z}).card by rw [neighborhood_singleton]; exact hdz.ge)
    exact ⟨u,Finset.mem_sdiff.mpr ⟨hu,by simpa using huz⟩,by omega⟩
  · exact boundaryRatio_le_deleted ha h8 hI (by omega)

/-- Covering either of two pairs sharing one row forces the other boundary. -/
theorem boundary_pairs_one_overlap_choices {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : I.degree z = 2)
    (hi : ((I.support u) ∩ (I.support z)).card = 1) :
    boundaryRatio a I {u} ≤ a⁻¹^3 ∧ boundaryRatio a I {z} ≤ a⁻¹^3 ∧
      boundaryRatio a I {u,z} ≤ a⁻¹^3 := by
  have hi' : ((I.support z) ∩ (I.support u)).card = 1 := by rw [Finset.inter_comm]; exact hi
  have hd1 := boundary_remaining_degree I u z
  have hd2 := boundary_remaining_degree I z u
  have hboth := boundary_both_deleted I u z
  refine ⟨?_,?_,boundaryRatio_le_deleted ha h8 hI (by omega)⟩
  · exact boundaryRatio_le_forced ha h8 hI
      (show 2 ≤ (I.neighborhood {u}).card by rw [neighborhood_singleton]; exact hdu.ge)
      (Finset.mem_sdiff.mpr ⟨hz,by simpa using Ne.symm huz⟩) (by omega)
  · exact boundaryRatio_le_forced ha h8 hI
      (show 2 ≤ (I.neighborhood {z}).card by rw [neighborhood_singleton]; exact hdz.ge)
      (Finset.mem_sdiff.mpr ⟨hu,by simpa using huz⟩) (by omega)

private theorem pair_from_card_two_mem {S : Finset Row} {B : Row}
    (hc : S.card = 2) (hb : B ∈ S) : ∃ U, U ≠ B ∧ S = {U,B} := by
  have he : (S.erase B).card = 1 := by
    have hh := Finset.card_erase_add_one hb
    omega
  obtain ⟨U,hU⟩ := Finset.card_eq_one.mp he
  have hu : U ∈ S.erase B := by rw [hU]; simp
  refine ⟨U,(Finset.mem_erase.mp hu).1,?_⟩
  rw [← Finset.insert_erase hb,hU,Finset.pair_comm]

/-- Two two-row supports with one shared row form an actual three-row path. -/
theorem pair_supports_one_overlap {I : State} {u z : ℕ}
    (hdu : I.degree u = 2) (hdz : I.degree z = 2)
    (hi : ((I.support u) ∩ (I.support z)).card = 1) :
    ∃ U B V, U ≠ B ∧ B ≠ V ∧ U ≠ V ∧
      I.support u = {U,B} ∧ I.support z = {B,V} := by
  obtain ⟨B,hB⟩ := Finset.card_eq_one.mp hi
  have hb : B ∈ I.support u ∩ I.support z := by rw [hB]; simp
  obtain ⟨U,hUB,hsu⟩ := pair_from_card_two_mem hdu (Finset.mem_inter.mp hb).1
  obtain ⟨V,hVB,hsz⟩ := pair_from_card_two_mem hdz (Finset.mem_inter.mp hb).2
  have hUV : U ≠ V := by
    intro heq
    rw [hsu,hsz,heq,Finset.inter_self] at hi
    have hh : ({V,B} : Finset Row).card = 2 := by simp [hVB]
    omega
  exact ⟨U,B,V,hUB,Ne.symm hVB,hUV,hsu,hsz.trans (Finset.pair_comm V B)⟩

/-- Complete residual table row for two pairs sharing exactly one outside row. -/
theorem boundary_one_overlap_pairs_table {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : I.degree z = 2)
    (hi : ((I.support u) ∩ (I.support z)).card = 1)
    (hhigh : ∀ y ∈ I.items, y ≠ u → y ≠ z → 3 ≤ I.degree y)
    (hirr : BoundaryIrregular I u) :
    phaseRatio a I ≤ Constants.b a ∧ boundaryRatio a I {u} ≤ a⁻¹^3 ∧
    boundaryRatio a I {z} ≤ a⁻¹^3 ∧ boundaryRatio a I {u,z} ≤ a⁻¹^3 := by
  obtain ⟨U,B,V,hUB,hBV,hUV,hsu,hsz⟩ := pair_supports_one_overlap hdu hdz hi
  exact ⟨phaseRatio_overlap_boundary_path ha h8 hI hu hz huz hUB hBV hUV hsu hsz hhigh hirr,
    boundary_pairs_one_overlap_choices ha h8 hI hu hz huz hdu hdz hi⟩

/-- Two two-row supports whose intersection has two rows are identical. -/
theorem boundary_two_overlap_pairs_table {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : I.degree z = 2)
    (hi : ((I.support u) ∩ (I.support z)).card = 2) :
    phaseRatio a I ≤ Constants.c a ∧ boundaryRatio a I {u} = 0 ∧
    boundaryRatio a I {z} = 0 ∧ boundaryRatio a I {u,z} ≤ a⁻¹^2 := by
  have hleft : I.support u ∩ I.support z = I.support u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by change I.degree u ≤ _; omega)
  have hright : I.support u ∩ I.support z = I.support z :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by change I.degree z ≤ _; omega)
  exact boundary_identical_pairs ha h8 hI hu hz huz hdu (hleft.symm.trans hright)

end AlgorithmX
