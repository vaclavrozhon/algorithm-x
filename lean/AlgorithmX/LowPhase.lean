import AlgorithmX.PhaseDiscount
import AlgorithmX.ColumnQuotient
import AlgorithmX.PhaseCritical

/-! # Universal low-degree phase discount, with duplicate columns normalized -/
namespace AlgorithmX
open State

theorem hasSmallColumn_iff_minimum_small (I : State) :
    HasSmallColumn I ↔ ∃ x, I.Minimum x ∧ I.degree x ≤ 2 := by
  constructor
  · rintro ⟨x,hx,hd⟩
    obtain ⟨y,hm⟩ := I.exists_minimum ⟨x,hx⟩
    exact ⟨y,hm,(hm.2 x hx).trans hd⟩
  · rintro ⟨x,hm,hd⟩
    exact ⟨x,hm.1,hd⟩

theorem hasSmallColumn_iff_of_minimum_degrees {I J : State}
    (h : ∀ k, (∃ z, J.Minimum z ∧ J.degree z = k) ↔
      ∃ z, I.Minimum z ∧ I.degree z = k) :
    HasSmallColumn J ↔ HasSmallColumn I := by
  rw [hasSmallColumn_iff_minimum_small,hasSmallColumn_iff_minimum_small]
  constructor
  · rintro ⟨x,hm,hd⟩
    obtain ⟨y,hy,heq⟩ := (h (J.degree x)).mp ⟨x,hm,rfl⟩
    exact ⟨y,hy,heq ▸ hd⟩
  · rintro ⟨x,hm,hd⟩
    obtain ⟨y,hy,heq⟩ := (h (I.degree x)).mpr ⟨x,hm,rfl⟩
    exact ⟨y,hy,heq ▸ hd⟩

/-- Duplicate-column normalization preserves all quantities relevant to the
low-degree phase induction. -/
theorem exists_distinct_phase_state (a : ℝ) {I : State} (hI : I.WellFormed) :
    ∃ J : State, J.WellFormed ∧ J.rows.card = I.rows.card ∧ J.DistinctColumns ∧
      (HasSmallColumn J ↔ HasSmallColumn I) ∧
      phaseCapacity (exponentialWeight a) J = phaseCapacity (exponentialWeight a) I := by
  obtain ⟨J,hJ,hcard,hcols,hmins,hcap⟩ := exists_distinct_columns_capacity (fun n => a^n) hI
  exact ⟨J,hJ,hcard,hcols,hasSmallColumn_iff_of_minimum_degrees hmins,hcap⟩

theorem phaseCapacity_sole_singleton {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    {x : ℕ} {V : Row} (hm : I.Minimum x) (hs : I.support x = {{x},V})
    (hne : ({x} : Row) ≠ V)
    (hhigh : ∀ z ∈ I.items, z ≠ x → 3 ≤ I.degree z)
    (ih : SmallerPhaseBounds a I) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.c a * a^I.rows.card := by
  have hU : ({x} : Row) ∈ I.support x := by rw [hs]; simp
  have hV : V ∈ I.support x := by rw [hs]; simp
  obtain ⟨hVr,hxV⟩ := mem_support.mp hV
  have hlarge : ∀ y ∈ V, y ≠ x → 3 ≤ I.degree y :=
    fun y hy => hhigh y ((hI V hVr).2 hy)
  have hfour := pair_singleton_other_ge_four (mem_support.mp hU).1 hxV hne.symm hlarge
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hp0 : 0 ≤ a^I.rows.card := pow_nonneg haPos.le _
  have hord := Constants.phase_constant_order haPos h8
  by_cases hbig : 5 ≤ (I.neighborhood V).card
  · exact (phaseCapacity_singleton_big ha hI hm hs hne hbig
      (fun J hJ hlt => (ih J hJ hlt).1)).trans
        (mul_le_mul_of_nonneg_right hord.2.2.2.2.1.le hp0)
  · have hf : (I.neighborhood V).card = 4 := by omega
    obtain ⟨y,hyx,hVeq,hdy,hsy⟩ := pair_singleton_four_shape hI hcols
      (mem_support.mp hU).1 hVr hxV hne.symm hlarge hf
    subst V
    exact phaseCapacity_critical_pair ha h8 hI hcols hm hyx.symm hs hdy hf hhigh ih

/-- The concrete distinct-column low-degree case, under the proper-state
strong induction hypothesis. All degree-two configurations are covered. -/
theorem phaseCapacity_low_distinct {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) (hcols : I.DistinctColumns) {x : ℕ}
    (hm : I.Minimum x) (hl : I.degree x = 1 ∨ I.degree x = 2)
    (ih : SmallerPhaseBounds a I) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.c a * a^I.rows.card := by
  classical
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hp0 : 0 ≤ a^I.rows.card := pow_nonneg haPos.le _
  obtain ⟨hH,hinv,hc,hbE,hEc,hpb,hpE⟩ := Constants.phase_constant_order haPos h8
  have ihOrd : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a^J.rows.card :=
    fun J hJ hlt => (ih J hJ hlt).1
  rcases hl with h1 | h2
  · exact (phaseCapacity_forced_bound ha hI hm h1 ihOrd).trans
      (mul_le_mul_of_nonneg_right hinv.le hp0)
  · obtain ⟨B,C,hne,hs⟩ := Finset.card_eq_two.mp h2
    rcases pair_or_connected_triple hI hm.1 hne hs with hp | ⟨D,root,hthree,hconn,hincident⟩
    · by_cases hother : ∃ z ∈ I.items, z ≠ x ∧ I.degree z = 2
      · obtain ⟨z,hz,hzx,hdz⟩ := hother
        exact phaseCapacity_pair_other_low ha h8 hI hcols hm hp hne hz hzx hdz ih
      · have hhigh : ∀ z ∈ I.items, z ≠ x → 3 ≤ I.degree z := by
          intro z hz hzx
          have hle := hm.2 z hz
          have hnot : I.degree z ≠ 2 := by intro hd; exact hother ⟨z,hz,hzx,hd⟩
          omega
        by_cases hB : B = {x}
        · subst B
          exact phaseCapacity_sole_singleton ha h8 hI hcols hm hs hne hhigh ih
        · by_cases hC : C = {x}
          · subst C
            exact phaseCapacity_sole_singleton ha h8 hI hcols hm
              (hs.trans (Finset.pair_comm B {x})) hne.symm hhigh ih
          · exact (phaseCapacity_pair_nonsingleton ha hI hcols hm hp hne hB hC ihOrd).trans
              (mul_le_mul_of_nonneg_right (hbE.trans hEc).le hp0)
    · exact phaseCapacity_three_component ha hI D root hconn hincident hthree ihOrd

/-- Simultaneous universal bounds for every finite well-formed state. The first
bound is one unit of exponential budget; any small column yields the strict
factor `c = 2/a^3`. Duplicate columns are allowed. -/
theorem phaseCapacity_bounds {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    (I : State) (hI : I.WellFormed) :
    phaseCapacity (exponentialWeight a) I ≤ a^I.rows.card ∧
    (HasSmallColumn I → phaseCapacity (exponentialWeight a) I ≤ Constants.c a * a^I.rows.card) := by
  classical
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hc0 : 0 ≤ Constants.c a := by unfold Constants.c; positivity
  have hc1 : Constants.c a ≤ 1 := (Constants.phase_constant_order haPos h8).2.2.1.le
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    obtain ⟨J,hJ,hcard,hcols,hsmall,hcap⟩ := exists_distinct_phase_state a hI
    have hproper : SmallerPhaseBounds a J := by
      intro K hK hlt
      apply ih K.rows.card
      · omega
      · exact hK
      · rfl
    have hresult : phaseCapacity (exponentialWeight a) J ≤ a^J.rows.card ∧
        (HasSmallColumn J → phaseCapacity (exponentialWeight a) J ≤ Constants.c a * a^J.rows.card) := by
      have hp0 : 0 ≤ a^J.rows.card := pow_nonneg haPos.le _
      by_cases hh : J.HighFrontier
      · have heq := phaseCapacity_eq_high (w := exponentialWeight a) hp0 hh
        constructor
        · exact heq.le
        · rintro ⟨x,hx,hd⟩
          have h3 := hh x hx
          omega
      · by_cases he : ∃ x ∈ J.items, J.degree x = 0
        · obtain ⟨x,hx,hd⟩ := he
          rw [phaseCapacity_eq_zero hx hd]
          exact ⟨hp0,fun _ => mul_nonneg hc0 hp0⟩
        · have hz : ∀ x ∈ J.items, J.degree x ≠ 0 := by
            intro x hx hd
            exact he ⟨x,hx,hd⟩
          obtain ⟨x,hx⟩ := lowPivots_nonempty hh hz
          obtain ⟨hm,hl⟩ := mem_lowPivots.mp hx
          have hb := phaseCapacity_low_distinct ha h8 hJ hcols hm hl hproper
          exact ⟨hb.trans (mul_le_of_le_one_left hp0 hc1),fun _ => hb⟩
    constructor
    · rw [← hcap, ← hn, ← hcard]
      exact hresult.1
    · intro hs
      rw [← hcap, ← hn, ← hcard]
      exact hresult.2 (hsmall.mpr hs)

/-- The manuscript's uniform discount, stated for its normalized phase maximum. -/
theorem phaseRatio_le_c {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) (hs : HasSmallColumn I) :
    phaseRatio a I ≤ Constants.c a := by
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  exact (div_le_iff₀ (pow_pos haPos I.rows.card)).mpr ((phaseCapacity_bounds ha h8 I hI).2 hs)

/-- Every state, including high-degree stops and failures, has normalized
phase capacity at most one. -/
theorem phaseRatio_le_one {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) : phaseRatio a I ≤ 1 := by
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  apply (div_le_iff₀ (pow_pos haPos I.rows.card)).mpr
  simpa using (phaseCapacity_bounds ha h8 I hI).1

end AlgorithmX
