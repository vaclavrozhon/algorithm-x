import AlgorithmX.BoundaryCapacity

/-! Numerical bound for the high/high boundary case, uniform in the two
boundary degrees and the size of their support intersection. -/
namespace AlgorithmX
noncomputable section

theorem boundaryTailFactor_bounds {a : ℝ} (ha : 1 ≤ a) (d : ℕ) :
    0 ≤ boundaryTailFactor a d ∧ boundaryTailFactor a d ≤ 1 := by
  have ha0 : 0 ≤ a⁻¹ := inv_nonneg.mpr (le_trans (by norm_num) ha)
  have ha1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  unfold boundaryTailFactor
  split_ifs <;> constructor <;> linarith

private theorem boundary_high_high_zero {a : ℝ} (ha : 1 ≤ a) {p q h : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) :
    a⁻¹^p*boundaryTailFactor a (q-h)+a⁻¹^q*boundaryTailFactor a (p-h) ≤ 2*a⁻¹^3 := by
  have hx0 : 0 ≤ a⁻¹ := inv_nonneg.mpr (le_trans (by norm_num) ha)
  have hx1 := inv_le_one_of_one_le₀ ha
  have hb₁ : a⁻¹^p*boundaryTailFactor a (q-h) ≤ a⁻¹^3 := by
    calc
      _ ≤ a⁻¹^p*1 := mul_le_mul_of_nonneg_left (boundaryTailFactor_bounds ha _).2 (pow_nonneg hx0 _)
      _ ≤ a⁻¹^3 := by simpa using pow_le_pow_of_le_one hx0 hx1 hp
  have hb₂ : a⁻¹^q*boundaryTailFactor a (p-h) ≤ a⁻¹^3 := by
    calc
      _ ≤ a⁻¹^q*1 := mul_le_mul_of_nonneg_left (boundaryTailFactor_bounds ha _).2 (pow_nonneg hx0 _)
      _ ≤ a⁻¹^3 := by simpa using pow_le_pow_of_le_one hx0 hx1 hq
  linarith

private theorem boundary_high_high_one_ordered {a : ℝ} (ha : 1 ≤ a) {p q h : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hhp : h ≤ p) (hhq : h ≤ q) (hpq : p ≤ q) :
    a⁻¹^p*boundaryTailFactor a (q-h)+a⁻¹^q*boundaryTailFactor a (p-h)+a⁻¹^(p+q-h)
      ≤ 2*a⁻¹^3+a⁻¹^5 := by
  have hx0 : 0 ≤ a⁻¹ := inv_nonneg.mpr (le_trans (by norm_num) ha)
  have hx1 := inv_le_one_of_one_le₀ ha
  have hpow {i j : ℕ} (hij : i ≤ j) : a⁻¹^j ≤ a⁻¹^i := pow_le_pow_of_le_one hx0 hx1 hij
  have h3 : 0 ≤ a⁻¹^3 := pow_nonneg hx0 _
  have h5 : 0 ≤ a⁻¹^5 := pow_nonneg hx0 _
  have h53 : a⁻¹^5 ≤ a⁻¹^3 := hpow (by omega)
  have h43 : a⁻¹^4 ≤ a⁻¹^3 := hpow (by omega)
  have h65 : a⁻¹^6 ≤ a⁻¹^5 := hpow (by omega)
  by_cases hh : h ≤ 1
  · exact add_le_add (boundary_high_high_zero ha hp hq) (hpow (by omega))
  have hh2 : 2 ≤ h := by omega
  by_cases hi0 : p-h = 0
  · have hph : p = h := by omega
    by_cases hj0 : q-h = 0
    · have hqh : q = h := by omega
      simp only [boundaryTailFactor,hi0,hj0,if_true,mul_zero,zero_add]
      have he : p+q-h = p := by omega
      rw [he]
      have hb := hpow hp
      linarith
    by_cases hj1 : q-h = 1
    · simp only [boundaryTailFactor,hi0,hj0,hj1,Nat.one_ne_zero,if_true,if_false,mul_zero,add_zero]
      have he : p+q-h = p+1 := by omega
      rw [←pow_succ,he]
      have hb : a⁻¹^(p+1) ≤ a⁻¹^3 := hpow (by omega)
      linarith
    · simp only [boundaryTailFactor,hi0,hj0,hj1,Nat.one_ne_zero,if_true,if_false,mul_zero,mul_one,add_zero]
      have he : p+q-h = q := by omega
      rw [he]
      have hb₁ := hpow hp
      have hb₂ : a⁻¹^q ≤ a⁻¹^5 := hpow (by omega)
      linarith
  by_cases hi1 : p-h = 1
  · have hj0 : q-h ≠ 0 := by omega
    by_cases hj1 : q-h = 1
    · simp only [boundaryTailFactor,hi0,hi1,hj0,hj1,Nat.one_ne_zero,if_true,if_false]
      have hqp : q = p := by omega
      have he : p+q-h = p+1 := by omega
      rw [he,hqp]
      simp only [←pow_succ]
      have hb : a⁻¹^(p+1) ≤ a⁻¹^4 := hpow (by omega)
      have hpoly : 3*a⁻¹^4 ≤ 2*a⁻¹^3+a⁻¹^5 := by
        have hn := mul_nonneg (pow_nonneg hx0 3)
          (mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 2-a⁻¹ by linarith))
        nlinarith
      linarith
    · simp only [boundaryTailFactor,hi0,hi1,hj0,hj1,Nat.one_ne_zero,if_true,if_false,mul_one]
      have he : p+q-h = q+1 := by omega
      rw [←pow_succ,he]
      have hb₁ := hpow hp
      have hb₂ : a⁻¹^(q+1) ≤ a⁻¹^5 := hpow (by omega)
      linarith
  · have hj0 : q-h ≠ 0 := by omega
    have hj1 : q-h ≠ 1 := by omega
    simp only [boundaryTailFactor,hi0,hi1,hj0,hj1,Nat.one_ne_zero,if_true,if_false,mul_one]
    have hb₁ : a⁻¹^p ≤ a⁻¹^3 := hpow hp
    have hb₂ : a⁻¹^q ≤ a⁻¹^3 := hpow hq
    have hb₃ : a⁻¹^(p+q-h) ≤ a⁻¹^5 := hpow (by omega)
    linarith

/-- The high/high boundary functional is bounded by the table entry
`2*a⁻¹^3 + t*a⁻¹^5` for every interpolation coefficient `t` in `[0,1]`.
The estimate needs only `a ≥ 1`; it is independent of the eighth-root equation. -/
theorem boundary_high_high_scalar {a : ℝ} (ha : 1 ≤ a) {p q h : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hhp : h ≤ p) (hhq : h ≤ q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a⁻¹^p*boundaryTailFactor a (q-h)+a⁻¹^q*boundaryTailFactor a (p-h)+t*a⁻¹^(p+q-h)
      ≤ 2*a⁻¹^3+t*a⁻¹^5 := by
  have hzero := boundary_high_high_zero (h := h) ha hp hq
  have hone : a⁻¹^p*boundaryTailFactor a (q-h)+a⁻¹^q*boundaryTailFactor a (p-h)+a⁻¹^(p+q-h)
      ≤ 2*a⁻¹^3+a⁻¹^5 := by
    rcases le_total p q with hpq | hqp
    · exact boundary_high_high_one_ordered ha hp hq hhp hhq hpq
    · simpa only [add_comm,add_left_comm,add_assoc] using
        boundary_high_high_one_ordered ha hq hp hhq hhp hqp
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left hzero (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left hone ht0)
  convert hcomb using 1 <;> ring

end
end AlgorithmX
