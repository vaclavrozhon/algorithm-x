import AlgorithmX.Constants
import Mathlib.Tactic.GCongr

/-! Uniform numerical bounds for all nonexceptional local branching vectors. -/
namespace AlgorithmX.BranchingNumerics
noncomputable section

/-- Factored sum for the q=0 vector (k+1,k+2,...,k+2). -/
def qzero (a : ℝ) (k : ℕ) : ℝ := (a⁻¹)^(k+2)*(a+(k:ℝ)-1)

/-- Factored sum for Eppstein's nested-prefix vector. -/
def nested (a : ℝ) (k q : ℕ) : ℝ :=
  (a⁻¹)^(k+q+1)*((k:ℝ)+(q:ℝ)*(a^2-1))

theorem root_gt_one {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : 1 < a := by
  have h := (Constants.root_bounds ha h8).1
  norm_num [Constants.lower] at h
  linarith

theorem root_lt_two {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : a < 2 := by
  have h := (Constants.root_bounds ha h8).2
  norm_num [Constants.upper] at h
  linarith

/-- The three ratio thresholds appearing in the manuscript's monotonicity check. -/
theorem ratio_thresholds {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    1 < (a-1)*(a+3) ∧
    1 < (a-1)*(3+2*(a^2-1)) ∧
    1 < (a-1)*(a^2+5) := by
  have hl := (Constants.root_bounds ha h8).1.le
  have hp := pow_le_pow_left₀ (by norm_num [Constants.lower] : (0:ℝ) ≤ Constants.lower) hl 2
  have ha1 := root_gt_one ha h8
  have h0 : 0 ≤ Constants.lower - 1 := by norm_num [Constants.lower]
  constructor
  · have hh : (Constants.lower-1)*(Constants.lower+3) ≤ (a-1)*(a+3) := by gcongr <;> norm_num [Constants.lower]
    have hn : 1 < (Constants.lower-1)*(Constants.lower+3) := by norm_num [Constants.lower]
    exact hn.trans_le hh
  constructor
  · have hh : (Constants.lower-1)*(3+2*(Constants.lower^2-1)) ≤ (a-1)*(3+2*(a^2-1)) := by gcongr <;> norm_num [Constants.lower]
    have hn : 1 < (Constants.lower-1)*(3+2*(Constants.lower^2-1)) := by norm_num [Constants.lower]
    exact hn.trans_le hh
  · have hh : (Constants.lower-1)*(Constants.lower^2+5) ≤ (a-1)*(a^2+5) := by gcongr <;> norm_num [Constants.lower]
    have hn : 1 < (Constants.lower-1)*(Constants.lower^2+5) := by norm_num [Constants.lower]
    exact hn.trans_le hh

theorem nested_step_q {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 3 ≤ k) (q : ℕ) : nested a k (q+1) ≤ nested a k q := by
  have ha1 := root_gt_one ha h8
  have ha2 := root_lt_two ha h8
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hd : 0 ≤ a^2-1 := by nlinarith
  have hmul1 : 0 ≤ (a-1)*((k:ℝ)-(a+1)) := mul_nonneg (by linarith) (by linarith)
  have hmul2 : 0 ≤ (a-1)*((q:ℝ)*(a^2-1)) := mul_nonneg (by linarith) (mul_nonneg hqR hd)
  have hs : a⁻¹*((k:ℝ)+((q:ℝ)+1)*(a^2-1)) ≤ (k:ℝ)+(q:ℝ)*(a^2-1) := by
    apply (inv_mul_le_iff₀ ha).mpr
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hs (pow_nonneg (inv_nonneg.mpr ha.le) (k+q+1))
  convert hm using 1 <;> simp only [nested, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_one] <;> ring

theorem nested_antitone_q {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 3 ≤ k) : Antitone (nested a k) :=
  antitone_nat_of_succ_le (nested_step_q ha h8 hk)

theorem nested_step_k_two {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 3 ≤ k) : nested a (k+1) 2 ≤ nested a k 2 := by
  have ha1 := root_gt_one ha h8
  have hthreshold := (ratio_thresholds ha h8).2.1
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : 0 ≤ (a-1)*((k:ℝ)-3) := mul_nonneg (by linarith) (by linarith)
  have hs : a⁻¹*((k:ℝ)+1+2*(a^2-1)) ≤ (k:ℝ)+2*(a^2-1) := by
    apply (inv_mul_le_iff₀ ha).mpr
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hs (pow_nonneg (inv_nonneg.mpr ha.le) (k+3))
  convert hm using 1 <;> simp only [nested, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_one] <;> ring

theorem nested_step_k_one {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 6 ≤ k) : nested a (k+1) 1 ≤ nested a k 1 := by
  have ha1 := root_gt_one ha h8
  have hthreshold := (ratio_thresholds ha h8).2.2
  have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : 0 ≤ (a-1)*((k:ℝ)-6) := mul_nonneg (by linarith) (by linarith)
  have hs : a⁻¹*((k:ℝ)+1+(a^2-1)) ≤ (k:ℝ)+(a^2-1) := by
    apply (inv_mul_le_iff₀ ha).mpr
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hs (pow_nonneg (inv_nonneg.mpr ha.le) (k+2))
  convert hm using 1 <;> simp only [nested, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_one] <;> ring

theorem qzero_step {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 4 ≤ k) : qzero a (k+1) ≤ qzero a k := by
  have ha1 := root_gt_one ha h8
  have hthreshold := (ratio_thresholds ha h8).1
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : 0 ≤ (a-1)*((k:ℝ)-4) := mul_nonneg (by linarith) (by linarith)
  have hs : a⁻¹*(a+(k:ℝ)) ≤ a+(k:ℝ)-1 := by
    apply (inv_mul_le_iff₀ ha).mpr
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hs (pow_nonneg (inv_nonneg.mpr ha.le) (k+2))
  convert hm using 1 <;> simp only [qzero, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_one] <;> ring

theorem qzero_three_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : qzero a 3 < Constants.rho := by
  convert Constants.local_1 ha h8 using 1 <;>
    norm_num [qzero, Constants.evalPoly] <;> field_simp <;> ring

theorem qzero_four_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : qzero a 4 < Constants.rho := by
  convert Constants.local_2 ha h8 using 1 <;>
    norm_num [qzero, Constants.evalPoly] <;> field_simp <;> ring

theorem nested_three_two_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : nested a 3 2 < Constants.rho := by
  convert Constants.local_3 ha h8 using 1 <;>
    norm_num [nested, Constants.evalPoly] <;> field_simp <;> ring

theorem nested_six_one_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : nested a 6 1 < Constants.rho := by
  convert Constants.local_4 ha h8 using 1 <;>
    norm_num [nested, Constants.evalPoly] <;> field_simp <;> ring

theorem nested_k_two_le {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 3 ≤ k) : nested a k 2 ≤ nested a 3 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (nested_step_k_two ha h8 (by omega : 3 ≤ 3+n)).trans ih

/-- Every nested-prefix vector with k≥3 and q≥2 has a uniform reserve. The
factored expression is valid beyond q≤k as well. -/
theorem nested_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) : nested a k q < Constants.rho :=
  lt_of_le_of_lt ((nested_antitone_q ha h8 hk hq).trans (nested_k_two_le ha h8 hk))
    (nested_three_two_lt ha h8)

theorem nested_one_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 6 ≤ k) : nested a k 1 < Constants.rho := by
  have hle : nested a k 1 ≤ nested a 6 1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (nested_step_k_one ha h8 (by omega : 6 ≤ 6+n)).trans ih
  exact hle.trans_lt (nested_six_one_lt ha h8)

/-- Every q=0 deletion vector has a uniform reserve. -/
theorem qzero_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 3 ≤ k) : qzero a k < Constants.rho := by
  by_cases he : k = 3
  · subst k
    exact qzero_three_lt ha h8
  · have hk4 : 4 ≤ k := by omega
    have hle : qzero a k ≤ qzero a 4 := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk4
      clear hk he hk4
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (qzero_step ha h8 (by omega : 4 ≤ 4+n)).trans ih
    exact hle.trans_lt (qzero_four_lt ha h8)

theorem inv_pow_mul_self {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (a⁻¹)^(n+1)*a = (a⁻¹)^n := by
  rw [pow_succ]
  simp [mul_assoc, inv_mul_cancel₀ ha]

theorem inv_pow_mul_self_sq {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (a⁻¹)^(n+2)*a^2 = (a⁻¹)^n := by
  calc
    (a⁻¹)^(n+2)*a^2 = ((a⁻¹)^((n+1)+1)*a)*a := by ring
    _ = (a⁻¹)^n := by rw [inv_pow_mul_self ha, inv_pow_mul_self ha]

/-- Conversion from the factored q=0 expression to the actual deletion vector. -/
theorem qzero_eq_vector {a : ℝ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    qzero a k = (a⁻¹)^(k+1)+((k-1:ℕ):ℝ)*(a⁻¹)^(k+2) := by
  rw [Nat.cast_sub hk]
  norm_num only [Nat.cast_one]
  unfold qzero
  calc
    _ = (a⁻¹)^(k+2)*a+((k:ℝ)-1)*(a⁻¹)^(k+2) := by ring
    _ = _ := by rw [show k+2 = (k+1)+1 by omega, inv_pow_mul_self ha]

/-- Conversion to the q repeated short branches and k-q long branches. -/
theorem nested_eq_vector {a : ℝ} (ha : a ≠ 0) {k q : ℕ}
    (hk : 1 ≤ k) (hqk : q ≤ k) :
    nested a k q = (q:ℝ)*(a⁻¹)^(k+q-1)+((k-q:ℕ):ℝ)*(a⁻¹)^(k+q+1) := by
  have he : k+q+1 = (k+q-1)+2 := by omega
  have hc : (a⁻¹)^(k+q+1)*a^2 = (a⁻¹)^(k+q-1) := by
    rw [he]
    exact inv_pow_mul_self_sq ha _
  rw [Nat.cast_sub hqk]
  unfold nested
  calc
    _ = (q:ℝ)*((a⁻¹)^(k+q+1)*a^2)+((k:ℝ)-(q:ℝ))*(a⁻¹)^(k+q+1) := by ring
    _ = _ := by rw [hc]

theorem qzero_vector_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 3 ≤ k) :
    (a⁻¹)^(k+1)+((k-1:ℕ):ℝ)*(a⁻¹)^(k+2) < Constants.rho := by
  rw [← qzero_eq_vector ha.ne' (by omega : 1 ≤ k)]
  exact qzero_lt ha h8 hk

theorem nested_vector_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hqk : q ≤ k) :
    (q:ℝ)*(a⁻¹)^(k+q-1)+((k-q:ℕ):ℝ)*(a⁻¹)^(k+q+1) < Constants.rho := by
  rw [← nested_eq_vector ha.ne' (by omega : 1 ≤ k) hqk]
  exact nested_lt ha h8 hk hq

theorem nested_one_vector_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    {k : ℕ} (hk : 6 ≤ k) :
    (a⁻¹)^k+((k-1:ℕ):ℝ)*(a⁻¹)^(k+2) < Constants.rho := by
  have h := nested_one_lt ha h8 hk
  rw [nested_eq_vector ha.ne' (by omega : 1 ≤ k) (by omega : 1 ≤ k)] at h
  simpa using h

end
end AlgorithmX.BranchingNumerics
