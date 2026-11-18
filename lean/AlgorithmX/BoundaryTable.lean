import AlgorithmX.BoundaryMixed
import AlgorithmX.Recurrences
import AlgorithmX.BoundaryNumerics
import AlgorithmX.BoundaryFunctional

/-! # Complete weighted boundary functionals for every path length -/
namespace AlgorithmX
open State

/-- Index `n` represents a path with `n+1` regular items. -/
noncomputable def indexedPathBoundaryValue (a : ℝ) (I : State) (u z : ℕ) (n : ℕ) : ℝ :=
  Recurrences.pathValue a⁻¹ (phaseRatio a I)
    (boundaryRatio a I {u}+boundaryRatio a I {z}) (boundaryRatio a I {u,z}) n

private theorem pathValue_mono {x l₀ l₁ l₂ L₀ L₁ L₂ : ℝ}
    (hx : 0 ≤ x) (h0 : l₀ ≤ L₀) (h1 : l₁ ≤ L₁) (h2 : l₂ ≤ L₂) (n : ℕ) :
    Recurrences.pathValue x l₀ l₁ l₂ n ≤ Recurrences.pathValue x L₀ L₁ L₂ n := by
  unfold Recurrences.pathValue
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx _)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

/-- The six table rows with the first boundary having two outside options. -/
theorem indexedPathBoundaryValue_low_first {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : 2 ≤ I.degree z)
    (hcols : I.degree z = 2 → Disjoint (I.support u) (I.support z) → I.DistinctColumns)
    (hhigh : ∀ y ∈ I.items, y ≠ u → y ≠ z → 3 ≤ I.degree y)
    (hirr : BoundaryIrregular I u) (n : ℕ) :
    indexedPathBoundaryValue a I u z n < Constants.rho := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hInv := inv_nonneg.mpr ha0.le
  let h := ((I.support u) ∩ (I.support z)).card
  have hh : h ≤ 2 := by
    have hc := Finset.card_le_card (Finset.inter_subset_left : I.support u ∩ I.support z ⊆ I.support u)
    change (I.support u).card = 2 at hdu
    omega
  by_cases hq : I.degree z = 2
  · have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hdis : Disjoint (I.support u) (I.support z) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      obtain ⟨hn,huB,hzB,hb⟩ := boundary_disjoint_pairs_table ha h8 hI (hcols hq hdis) hu hz huz hdu hq hdis hhigh hirr
      have hs : boundaryRatio a I {u}+boundaryRatio a I {z} ≤ 2*Constants.c a*a⁻¹^2 := by linarith
      exact (pathValue_mono hInv hn hs hb n).trans_lt (by
        simpa using Recurrences.boundary_5_all ha0 h8 n)
    · obtain ⟨hn,huB,hzB,hb⟩ := boundary_one_overlap_pairs_table ha h8 hI hu hz huz hdu hq h1 hhigh hirr
      have hs : boundaryRatio a I {u}+boundaryRatio a I {z} ≤ 2*a⁻¹^3 := by linarith
      exact (pathValue_mono hInv hn hs hb n).trans_lt (by
        simpa using Recurrences.boundary_6_all ha0 h8 n)
    · obtain ⟨hn,huB,hzB,hb⟩ := boundary_two_overlap_pairs_table ha h8 hI hu hz huz hdu hq h2
      have hs : boundaryRatio a I {u}+boundaryRatio a I {z} ≤ 0 := by rw [huB,hzB]; norm_num
      exact (pathValue_mono hInv hn hs hb n).trans_lt (by
        simpa using Recurrences.boundary_7_all ha0 h8 n)
  · have hq3 : 3 ≤ I.degree z := by omega
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · obtain ⟨hn,hs,hb⟩ := boundary_mixed_zero ha h8 hI hu hz huz hdu hq3 h0
      exact (pathValue_mono hInv hn hs hb n).trans_lt (by
        simpa using Recurrences.boundary_2_all ha0 h8 n)
    · obtain ⟨hn,hs,hb⟩ := boundary_mixed_one ha h8 hI hu hz huz hdu hq3 h1
      exact (pathValue_mono hInv hn hs hb n).trans_lt (by
        simpa using Recurrences.boundary_3_all ha0 h8 n)
    · obtain ⟨hn,hs,hb⟩ := boundary_mixed_two ha h8 hI hu hz huz hdu hq3 h2
      exact (pathValue_mono hInv hn hs hb n).trans_lt (by
        simpa using Recurrences.boundary_4_all ha0 h8 n)

/-- The high/high table row is a joint bound on the one- and two-end choices. -/
theorem boundary_high_high_joint {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : 3 ≤ I.degree u) (hdz : 3 ≤ I.degree z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    boundaryRatio a I {u}+boundaryRatio a I {z}+t*boundaryRatio a I {u,z}
      ≤ 2*a⁻¹^3+t*a⁻¹^5 := by
  let h := ((I.support u) ∩ (I.support z)).card
  have hhu : h ≤ I.degree u := Finset.card_le_card Finset.inter_subset_left
  have hhz : h ≤ I.degree z := Finset.card_le_card Finset.inter_subset_right
  have hremz : (I.reduce {u}).degree z = I.degree z-h := by
    have he := boundary_remaining_degree I u z
    rw [Finset.inter_comm] at he
    omega
  have hremu : (I.reduce {z}).degree u = I.degree u-h := by
    have he := boundary_remaining_degree I z u
    omega
  have hdel : I.degree u+I.degree z-h ≤ (I.neighborhood {u,z}).card := by
    have he := boundary_both_deleted I u z
    omega
  have hb := add_le_add
    (add_le_add (boundary_single_factor ha h8 hI hz huz.symm)
      (boundary_single_factor ha h8 hI hu huz))
    (mul_le_mul_of_nonneg_left (boundaryRatio_le_deleted ha h8 hI hdel) ht0)
  rw [hremz,hremu] at hb
  exact hb.trans (boundary_high_high_scalar ha hdu hdz hhu hhz ht0 ht1)

/-- High/high bounds hold for every length even though the both-end coefficient
alone need not obey the displayed table coefficient. -/
theorem indexedPathBoundaryValue_high_high {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : 3 ≤ I.degree u) (hdz : 3 ≤ I.degree z) (n : ℕ) :
    indexedPathBoundaryValue a I u z n < Constants.rho := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hf : 0 < (Nat.fib (n+1) : ℝ) := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < n+1))
  have hg : (Nat.fib n : ℝ) ≤ Nat.fib (n+1) := by exact_mod_cast (Nat.fib_le_fib_succ (n := n))
  have ht0 : 0 ≤ (Nat.fib n : ℝ)/(Nat.fib (n+1) : ℝ) := div_nonneg (Nat.cast_nonneg _) hf.le
  have ht1 : (Nat.fib n : ℝ)/(Nat.fib (n+1) : ℝ) ≤ 1 := (div_le_one hf).mpr hg
  have hj := boundary_high_high_joint ha h8 hI hu hz huz hdu hdz ht0 ht1
  have hj' := mul_le_mul_of_nonneg_right hj hf.le
  have he : (Nat.fib n : ℝ)/(Nat.fib (n+1) : ℝ)*(Nat.fib (n+1) : ℝ) = Nat.fib n :=
    div_mul_cancel₀ _ (ne_of_gt hf)
  have hsum :
      (boundaryRatio a I {u}+boundaryRatio a I {z})*(Nat.fib (n+1) : ℝ) +
          boundaryRatio a I {u,z}*(Nat.fib n : ℝ) ≤
      (2*a⁻¹^3)*(Nat.fib (n+1) : ℝ)+a⁻¹^5*(Nat.fib n : ℝ) := by
    have hcancel (x : ℝ) : ((Nat.fib n : ℝ)/(Nat.fib (n+1) : ℝ)*x)*(Nat.fib (n+1) : ℝ) = x*Nat.fib n := by
      calc
        _ = x*((Nat.fib n : ℝ)/(Nat.fib (n+1) : ℝ)*(Nat.fib (n+1) : ℝ)) := by ring
        _ = x*Nat.fib n := by rw [he]
    simpa only [add_mul,hcancel] using hj'
  have hn := mul_le_mul_of_nonneg_right (phaseRatio_le_one ha h8 hI)
    (show (0:ℝ) ≤ Nat.fib (n+2) from Nat.cast_nonneg _)
  have hall : indexedPathBoundaryValue a I u z n ≤
      Recurrences.pathValue a⁻¹ 1 (2*a⁻¹^3) (a⁻¹^5) n := by
    unfold indexedPathBoundaryValue Recurrences.pathValue
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr ha0.le) _)
    linarith
  exact hall.trans_lt (by simpa using Recurrences.boundary_1_all ha0 h8 n)

/-- Swapping distinct boundary labels does not change their functional. -/
theorem indexedPathBoundaryValue_swap (a : ℝ) (I : State) (u z : ℕ) (n : ℕ) :
    indexedPathBoundaryValue a I u z n = indexedPathBoundaryValue a I z u n := by
  unfold indexedPathBoundaryValue
  rw [add_comm,Finset.pair_comm]

/-- Every distinct-boundary table case, with column distinctness needed only
for the disjoint pair/pair case. -/
theorem indexedPathBoundaryValue_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : 2 ≤ I.degree u) (hdz : 2 ≤ I.degree z)
    (hcols : I.degree u=2 → I.degree z=2 →
      Disjoint (I.support u) (I.support z) → I.DistinctColumns)
    (hhigh : ∀ y ∈ I.items, y ≠ u → y ≠ z → 3 ≤ I.degree y)
    (hirru : I.degree u=2 → BoundaryIrregular I u)
    (hirrz : I.degree z=2 → BoundaryIrregular I z) (n : ℕ) :
    indexedPathBoundaryValue a I u z n < Constants.rho := by
  by_cases hdu2 : I.degree u = 2
  · exact indexedPathBoundaryValue_low_first ha h8 hI hu hz huz hdu2 hdz
      (hcols hdu2) hhigh (hirru hdu2) n
  by_cases hdz2 : I.degree z = 2
  · rw [indexedPathBoundaryValue_swap]
    exact indexedPathBoundaryValue_low_first ha h8 hI hz hu huz.symm hdz2 hdu
      (fun hdu2 hd => hcols hdu2 hdz2 hd.symm)
      (fun y hy hyz hyu => hhigh y hy hyu hyz) (hirrz hdz2) n
  · exact indexedPathBoundaryValue_high_high ha h8 hI hu hz huz (by omega) (by omega) n

/-- The indexed and actual-path-length conventions agree. -/
theorem indexedPathBoundaryValue_eq (a : ℝ) (I : State) (u z n : ℕ) :
    indexedPathBoundaryValue a I u z n = pathBoundaryValue a I u z (n+1) := by
  unfold indexedPathBoundaryValue pathBoundaryValue Recurrences.pathValue
  simp only [Nat.add_sub_cancel]
  congr 1 <;> ring

/-- Complete distinct-boundary bound in the actual path-length convention. -/
theorem pathBoundaryValue_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : 2 ≤ I.degree u) (hdz : 2 ≤ I.degree z)
    (hcols : I.degree u=2 → I.degree z=2 →
      Disjoint (I.support u) (I.support z) → I.DistinctColumns)
    (hhigh : ∀ y ∈ I.items, y ≠ u → y ≠ z → 3 ≤ I.degree y)
    (hirru : I.degree u=2 → BoundaryIrregular I u)
    (hirrz : I.degree z=2 → BoundaryIrregular I z)
    {r : ℕ} (hr : 1 ≤ r) : pathBoundaryValue a I u z r < Constants.rho := by
  obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
  rw [←indexedPathBoundaryValue_eq]
  exact indexedPathBoundaryValue_lt ha h8 hI hu hz huz hdu hdz hcols hhigh hirru hirrz n

/-- The coincident-boundary functional has no both-ends pattern: both incident
edges cannot be selected together. Index `n` still means length `n+1`. -/
noncomputable def indexedCoincidentBoundaryValue (a : ℝ) (I : State) (u : ℕ) (n : ℕ) : ℝ :=
  Recurrences.pathValue a⁻¹ (phaseRatio a I) (2*boundaryRatio a I {u}) 0 n

theorem indexedCoincidentBoundaryValue_high {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u : ℕ} (hd : 2 ≤ I.degree u) (n : ℕ) :
    indexedCoincidentBoundaryValue a I u (1+n) < Constants.rho := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  obtain ⟨hn,hb⟩ := boundary_coincident_high ha h8 hI hd
  have hs : 2*boundaryRatio a I {u} ≤ 2*a⁻¹^2 := by linarith
  exact (pathValue_mono (inv_nonneg.mpr ha0.le) hn hs (le_refl 0) (1+n)).trans_lt
    (Recurrences.boundary_8_all ha0 h8 n)

theorem indexedCoincidentBoundaryValue_low {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u w : ℕ} {B : Row}
    (hu : u ∈ I.items) (hs : I.support u = {B}) (hwB : w ∈ B) (hdw : 3 ≤ I.degree w)
    (n : ℕ) : indexedCoincidentBoundaryValue a I u (1+n) < Constants.rho := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  obtain ⟨hn,hb⟩ := boundary_coincident_low ha h8 hI hu hs hwB hdw
  have hs : 2*boundaryRatio a I {u} ≤ 2*a⁻¹ := by linarith
  exact (pathValue_mono (inv_nonneg.mpr ha0.le) hn hs (le_refl 0) (1+n)).trans_lt
    (Recurrences.boundary_9_all ha0 h8 n)

theorem indexedCoincidentBoundaryValue_eq (a : ℝ) (I : State) (u n : ℕ) :
    indexedCoincidentBoundaryValue a I u n = coincidentBoundaryValue a I u (n+1) := by
  unfold indexedCoincidentBoundaryValue coincidentBoundaryValue Recurrences.pathValue
  simp only [zero_mul,add_zero]
  congr 1 <;> ring

theorem coincidentBoundaryValue_high_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u : ℕ} (hd : 2 ≤ I.degree u)
    {r : ℕ} (hr : 2 ≤ r) : coincidentBoundaryValue a I u r < Constants.rho := by
  obtain ⟨n,rfl⟩ : ∃ n, r=(1+n)+1 := ⟨r-2,by omega⟩
  rw [←indexedCoincidentBoundaryValue_eq]
  exact indexedCoincidentBoundaryValue_high ha h8 hI hd n

theorem coincidentBoundaryValue_low_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u w : ℕ} {B : Row}
    (hu : u ∈ I.items) (hs : I.support u = {B}) (hwB : w ∈ B) (hdw : 3 ≤ I.degree w)
    {r : ℕ} (hr : 2 ≤ r) : coincidentBoundaryValue a I u r < Constants.rho := by
  obtain ⟨n,rfl⟩ : ∃ n, r=(1+n)+1 := ⟨r-2,by omega⟩
  rw [←indexedCoincidentBoundaryValue_eq]
  exact indexedCoincidentBoundaryValue_low ha h8 hI hu hs hwB hdw n

end AlgorithmX
