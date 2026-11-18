import AlgorithmX.PhaseDiscount
import AlgorithmX.LowDegreeReduction

/-! # The sole critical singleton pair in the phase discount proof -/
namespace AlgorithmX
open State

private theorem minimum_of_only_low {I : State} {x : ℕ}
    (hx : x ∈ I.items) (hd : I.degree x = 2)
    (hh : ∀ z ∈ I.items, z ≠ x → 3 ≤ I.degree z) : I.Minimum x := by
  refine ⟨hx,?_⟩
  intro z hz
  by_cases heq : z = x
  · simpa [heq]
  · have h := hh z hz heq
    omega

private theorem pairCondition_of_only_low {I : State} {x : ℕ} {B C : Row}
    (hI : I.WellFormed) (hs : I.support x = {B,C})
    (hh : ∀ z ∈ I.items, z ≠ x → 3 ≤ I.degree z) : I.PairCondition x B C := by
  refine ⟨hs,?_⟩
  intro z hz hd
  by_cases hzx : z = x
  · simpa [hzx]
  have hb : B ∈ I.rows := (mem_support.mp (show B ∈ I.support x by rw [hs]; simp)).1
  have hc : C ∈ I.rows := (mem_support.mp (show C ∈ I.support x by rw [hs]; simp)).1
  have hzI : z ∈ I.items := by
    rcases Finset.mem_union.mp hz with hzB | hzC
    · exact (hI B hb).2 hzB
    · exact (hI C hc).2 hzC
  have h := hh z hzI hzx
  omega

/-- The singleton reduction preserves distinct columns in the sole-pair case:
only the new pair column has degree two; every other support is unchanged. -/
theorem critical_pair_reduced_distinct {I : State} {x y : ℕ}
    (hcols : I.DistinctColumns) (hxy : x ≠ y)
    (hsx : I.support x = {{x},{x,y}}) (hdy : I.degree y = 3)
    (hhigh : ∀ z ∈ I.items, z ≠ x → 3 ≤ I.degree z) :
    (I.reduce {x}).DistinctColumns := by
  intro z hz w hw heq
  obtain ⟨hzI,hzx⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hwI,hwx⟩ := Finset.mem_sdiff.mp hw
  have hzx' : z ≠ x := by simpa using hzx
  have hwx' : w ≠ x := by simpa using hwx
  have hy2 := critical_pair_singleton_degree hxy hsx hdy
  have hc := congrArg Finset.card heq
  by_cases hzy : z = y
  · by_cases hwy : w = y
    · exact hzy.trans hwy.symm
    · have hd := critical_pair_only_low_column hsx hhigh hw hwy
      change (I.reduce {x}).degree z = (I.reduce {x}).degree w at hc
      rw [hzy] at hc
      omega
  · by_cases hwy : w = y
    · have hd := critical_pair_only_low_column hsx hhigh hz hzy
      change (I.reduce {x}).degree z = (I.reduce {x}).degree w at hc
      rw [hwy] at hc
      omega
    · rw [critical_pair_other_support hsx hzx' hzy,
        critical_pair_other_support hsx hwx' hwy] at heq
      exact hcols z hzI w hwI heq

/-- The critical `(2,4)` singleton pair satisfies the universal phase discount.
The strong induction hypotheses are used only on strictly smaller states. -/
theorem phaseCapacity_critical_pair {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x y : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hxy : x ≠ y)
    (hsx : I.support x = {{x},{x,y}}) (hdy : I.degree y = 3)
    (hfour : (I.neighborhood {x,y}).card = 4)
    (hhigh : ∀ z ∈ I.items, z ≠ x → 3 ≤ I.degree z)
    (ih : SmallerPhaseBounds a I) :
    phaseCapacity (exponentialWeight a) I ≤ Constants.c a * a^I.rows.card := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hw : ∀ J, 0 ≤ exponentialWeight a J := fun J => pow_nonneg ha0.le _
  have hc0 : 0 ≤ Constants.c a := by unfold Constants.c; positivity
  have hb0 : 0 ≤ Constants.b a := by unfold Constants.b; positivity
  have hE0 : 0 ≤ Constants.E a := by unfold Constants.E; positivity
  rcases Constants.phase_constant_order ha0 h8 with ⟨hH,hi,hc,hbE,hEc,hpb,hpE⟩
  let I0 := I.reduce {x}
  have hU : ({x} : Row) ∈ I.support x := by rw [hsx]; simp
  have hV : ({x,y} : Row) ∈ I.support x := by rw [hsx]; simp
  have hUV : ({x} : Row) ≠ {x,y} := by
    intro heq
    have hy : y ∈ ({x} : Row) := heq ▸ (show y ∈ ({x,y} : Row) by simp)
    have hy' : y = x := by simpa using hy
    exact hxy hy'.symm
  have htwo : (I.neighborhood {x}).card = 2 := by
    rw [neighborhood_singleton_local,hsx]
    simp [hUV]
  have hI0 : I0.WellFormed := I.reduce_wellFormed hI _
  have hlt0 : I0.rows.card < I.rows.card := reduce_card_lt_of_mem_support hU
  have hlt1 : (I.reduce {x,y}).rows.card < I.rows.card := reduce_card_lt_of_mem_support hV
  have ih0 : SmallerPhaseBounds a I0 := ih.mono hlt0
  have ihOrd : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a^J.rows.card := fun J hJ hlt => (ih J hJ hlt).1
  have ihOrd0 : ∀ J : State, J.WellFormed → J.rows.card < I0.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a^J.rows.card := fun J hJ hlt => (ih0 J hJ hlt).1
  have hcols0 : I0.DistinctColumns := critical_pair_reduced_distinct hcols hxy hsx hdy hhigh
  have hdy0 : I0.degree y = 2 := critical_pair_singleton_degree hxy hsx hdy
  have hyI : y ∈ I.items := (hI {x,y} (mem_support.mp hV).1).2 (by simp)
  have hy0 : y ∈ I0.items := Finset.mem_sdiff.mpr ⟨hyI,by simp [Ne.symm hxy]⟩
  have hh0 : ∀ z ∈ I0.items, z ≠ y → 3 ≤ I0.degree z :=
    fun z hz hzy => critical_pair_only_low_column hsx hhigh hz hzy
  have hm0 := minimum_of_only_low hy0 hdy0 hh0
  have h0c : phaseCapacity (exponentialWeight a) I0 ≤ Constants.c a * a^I0.rows.card :=
    (ih I0 hI0 hlt0).2 ⟨y,hy0,by omega⟩
  have h1ordinary := (ih (I.reduce {x,y}) (I.reduce_wellFormed hI _) hlt1).1
  have finish (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
      (h0 : phaseCapacity (exponentialWeight a) I0 ≤ q*a^I0.rows.card)
      (h1 : phaseCapacity (exponentialWeight a) (I.reduce {x,y}) ≤ r*a^(I.reduce {x,y}).rows.card)
      (hcoef : q*(a⁻¹)^2+r*(a⁻¹)^4 ≤ Constants.c a) :
      phaseCapacity (exponentialWeight a) I ≤ Constants.c a*a^I.rows.card := by
    have hs0 := phaseCapacity_reduce_discount ha hq (show 2 ≤ (I.neighborhood {x}).card by omega) h0
    have hs1 := phaseCapacity_reduce_discount ha hr (show 4 ≤ (I.neighborhood {x,y}).card by omega) h1
    rw [phaseCapacity_pair_eq (exponentialWeight a) hw hm hsx hUV]
    calc
      _ ≤ q*(a⁻¹)^2*a^I.rows.card + r*(a⁻¹)^4*a^I.rows.card := add_le_add hs0 hs1
      _ = (q*(a⁻¹)^2+r*(a⁻¹)^4)*a^I.rows.card := by ring
      _ ≤ Constants.c a*a^I.rows.card := mul_le_mul_of_nonneg_right hcoef (pow_nonneg ha0.le _)
  have singletonCase (V : Row) (hs0 : I0.support y = {{y},V}) (hne0 : ({y} : Row) ≠ V) :
      phaseCapacity (exponentialWeight a) I ≤ Constants.c a*a^I.rows.card := by
    have hU0 : ({y} : Row) ∈ I0.support y := by rw [hs0]; simp
    have hV0 : V ∈ I0.support y := by rw [hs0]; simp
    have hlarge : ∀ z ∈ V, z ≠ y → 3 ≤ I0.degree z :=
      fun z hz hzy => hh0 z ((hI0 V (mem_support.mp hV0).1).2 hz) hzy
    by_cases hbig : 5 ≤ (I0.neighborhood V).card
    · have h0E := phaseCapacity_singleton_big ha hI0 hm0 hs0 hne0 hbig ihOrd0
      exact finish (Constants.E a) 1 hE0 (by norm_num) h0E (by simpa using h1ordinary)
        (by nlinarith)
    have hge4 := pair_singleton_other_ge_four (mem_support.mp hU0).1
      (mem_support.mp hV0).2 (Ne.symm hne0) hlarge
    have hv4 : (I0.neighborhood V).card = 4 := by omega
    obtain ⟨z,hzy,hVshape,hdz0,hzsupport⟩ := pair_singleton_four_shape
      hI0 hcols0 (mem_support.mp hU0).1 (mem_support.mp hV0).1
      (mem_support.mp hV0).2 (Ne.symm hne0) hlarge hv4
    have hz0 : z ∈ I0.items := (hI0 V (mem_support.mp hV0).1).2 (by rw [hVshape]; simp)
    have hzx : z ≠ x := by
      have h := (Finset.mem_sdiff.mp hz0).2
      simpa using h
    have hdz : I.degree z = 3 := by
      change ((I.reduce {x}).support z).card = 3 at hdz0
      rw [critical_pair_other_support hsx hzx hzy] at hdz0
      exact hdz0
    have hsy : I.support y = {{x,y},{y},{y,z}} := by
      have he := critical_pair_singleton_support hxy hsx
      have hVy : ({x,y} : Row) ∈ I.support y :=
        mem_support.mpr ⟨(mem_support.mp hV).1,by simp⟩
      have hh := Finset.insert_erase hVy
      rw [← he] at hh
      change insert {x,y} (I0.support y) = I.support y at hh
      rw [hs0,hVshape] at hh
      exact hh.symm
    have hz1 : z ∈ (I.reduce {x,y}).items :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz0).1,by simp [hzx,hzy]⟩
    have hd1 := critical_chain_dimer_degree hsx hsy hzx hzy hdz
    have h1c := (ih (I.reduce {x,y}) (I.reduce_wellFormed hI _) hlt1).2
      ⟨z,hz1,by omega⟩
    apply finish (Constants.c a) (Constants.c a) hc0 hc0 h0c h1c
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hH) hc0
    simpa [Constants.H,mul_add] using hmul
  obtain ⟨B,C,hBC,hs0⟩ := Finset.card_eq_two.mp hdy0
  by_cases hBmono : B = {y}
  · subst B
    exact singletonCase C hs0 hBC
  by_cases hCmono : C = {y}
  · subst C
    apply singletonCase B
    · exact hs0.trans (Finset.pair_comm B {y})
    · exact Ne.symm hBC
  have hp0 := pairCondition_of_only_low hI0 hs0 hh0
  have h0b := phaseCapacity_pair_nonsingleton ha hI0 hcols0 hm0 hp0 hBC hBmono hCmono ihOrd0
  exact finish (Constants.b a) 1 hb0 (by norm_num) h0b (by simpa using h1ordinary)
    (by nlinarith)

end AlgorithmX
