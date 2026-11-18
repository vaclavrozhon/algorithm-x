import AlgorithmX.Constants
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Theta

/-! Analytic consequences conditional on the lower and upper node bounds.
These theorems do not assert the missing combinatorial upper bound. -/
namespace AlgorithmX
namespace Limits
open Filter
open scoped Topology

/-- The floor in the four-cycle construction costs at most a factor seven. -/
theorem alpha_pow_le_seven_mul_floor (n : ℕ) :
    Constants.alpha^n ≤ 7 * (7 : ℝ)^(n/8) := by
  have hn : n = 8*(n/8)+n%8 := by
    have h := Nat.mod_add_div n 8
    omega
  calc
    Constants.alpha^n = (Constants.alpha^8)^(n/8)*Constants.alpha^(n%8) := by
      conv_lhs => rw [hn]
      rw [pow_add, pow_mul]
    _ = (7 : ℝ)^(n/8)*Constants.alpha^(n%8) := by rw [Constants.alpha_pow_eight]
    _ ≤ (7 : ℝ)^(n/8)*Constants.alpha^8 := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_right₀ Constants.alpha_gt_one.le (Nat.mod_lt n (by decide)).le
      · positivity
    _ = 7 * (7 : ℝ)^(n/8) := by rw [Constants.alpha_pow_eight]; ring

/-- The manuscript's lower bound implies an ordinary exponential lower bound. -/
theorem exponential_lower_from_floor (T : ℕ → ℕ)
    (hLower : ∀ n, 7^(n/8) ≤ T n) (n : ℕ) :
    (1/7 : ℝ) * Constants.alpha^n ≤ (T n : ℝ) := by
  have hc : (7 : ℝ)^(n/8) ≤ (T n : ℝ) := by exact_mod_cast hLower n
  have h := alpha_pow_le_seven_mul_floor n
  linarith

/-- A genuine Theta conclusion, conditional on the two combinatorial bounds. -/
theorem theta_from_bounds (T : ℕ → ℕ) (K : ℝ)
    (hLower : ∀ n, 7^(n/8) ≤ T n)
    (hUpper : ∀ n, (T n : ℝ) ≤ K * Constants.alpha^n) :
    Asymptotics.IsTheta atTop (fun n => (T n : ℝ)) (fun n => Constants.alpha^n) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound K
    exact Filter.Eventually.of_forall fun n => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (T n) : (0 : ℝ) ≤ (T n : ℝ)),
        abs_of_nonneg (pow_nonneg Constants.alpha_pos.le _)] using hUpper n
  · apply Asymptotics.IsBigO.of_bound 7
    exact Filter.Eventually.of_forall fun n => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (T n) : (0 : ℝ) ≤ (T n : ℝ)),
        abs_of_nonneg (pow_nonneg Constants.alpha_pos.le _)]
      have h := exponential_lower_from_floor T hLower n
      linarith

/-- The nth root of a fixed positive multiple of a^n converges to a. -/
theorem scaled_power_root_tendsto {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (c*a^n)^((1 : ℝ)/(n : ℝ))) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hconst : Tendsto (fun n : ℕ => c^((1 : ℝ)/(n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.rpow hinv (Or.inl hc.ne'))
  have hprod := hconst.mul_const a
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Real.mul_rpow hc.le (pow_nonneg ha.le _), one_div,
    Real.pow_rpow_inv_natCast ha.le (Nat.ne_of_gt hn)]

/-- The requested ordinary limit, conditional on both actual node bounds. -/
theorem exponential_base_from_bounds (T : ℕ → ℕ) (K : ℝ) (hK : 0 < K)
    (hLower : ∀ n, 7^(n/8) ≤ T n)
    (hUpper : ∀ n, (T n : ℝ) ≤ K * Constants.alpha^n) :
    Tendsto (fun n : ℕ => (T n : ℝ)^((1 : ℝ)/(n : ℝ))) atTop
      (𝓝 Constants.alpha) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scaled_power_root_tendsto Constants.alpha_pos (by norm_num : (0 : ℝ) < 1/7))
    (scaled_power_root_tendsto Constants.alpha_pos hK)
  · exact Filter.Eventually.of_forall fun n =>
      Real.rpow_le_rpow (mul_nonneg (by norm_num) (pow_nonneg Constants.alpha_pos.le _))
        (exponential_lower_from_floor T hLower n)
        (by positivity)
  · exact Filter.Eventually.of_forall fun n =>
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hUpper n) (by positivity)

/-- Any fixed polynomial factor (n+1)^d disappears on taking nth roots. -/
theorem polynomial_power_root_tendsto {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Tendsto (fun n : ℕ => (((n:ℝ)+1)^d*a^n)^((1:ℝ)/(n:ℝ))) atTop (𝓝 a) := by
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hpoly : Tendsto (fun n : ℕ => ((n:ℝ)+1)^((d:ℝ)/(n:ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,one_mul,add_neg_cancel_right] using
      (tendsto_rpow_div_mul_add (d:ℝ) 1 (-1) (by norm_num)).comp hshift
  have hprod := hpoly.mul_const a
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.mul_rpow (pow_nonneg (by positivity) _) (pow_nonneg ha.le _), one_div,
    Real.pow_rpow_inv_natCast ha.le (Nat.ne_of_gt hn)]
  congr 1
  rw [← Real.rpow_natCast ((n:ℝ)+1) d, ← Real.rpow_mul (by positivity)]
  congr 1

/-- Sharp exponential-base conclusion from the concrete lower construction and
an upper bound with any fixed polynomial overhead. -/
theorem exponential_base_from_polynomial_bounds (T : ℕ → ℕ) (d : ℕ)
    (hLower : ∀ n, 7^(n/8) ≤ T n)
    (hUpper : ∀ n, (T n : ℝ) ≤ ((n:ℝ)+1)^d * Constants.alpha^n) :
    Tendsto (fun n : ℕ => (T n : ℝ)^((1:ℝ)/(n:ℝ))) atTop (𝓝 Constants.alpha) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scaled_power_root_tendsto Constants.alpha_pos (by norm_num : (0:ℝ)<1/7))
    (polynomial_power_root_tendsto Constants.alpha_pos d)
  · exact Filter.Eventually.of_forall fun n =>
      Real.rpow_le_rpow (mul_nonneg (by norm_num) (pow_nonneg Constants.alpha_pos.le _))
        (exponential_lower_from_floor T hLower n) (by positivity)
  · exact Filter.Eventually.of_forall fun n =>
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hUpper n) (by positivity)

end Limits
end AlgorithmX
