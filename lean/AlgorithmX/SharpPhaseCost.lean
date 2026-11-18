import AlgorithmX.PhaseCost

/-! A constant, rather than polynomial, bound for every low-degree phase.
The degree-two estimates hold at a slightly smaller base, leaving room to
absorb all unary calls. No assumptions on the phase frontier are needed. -/
namespace AlgorithmX
open State

theorem polynomial_absorbed {a b : ℝ} (hb : 0 < b)
    (hgap : (1001 / 1000 : ℝ) * b ≤ a) (n : ℕ) :
    (n + 1 : ℝ) * b ^ n ≤ 1000 * a ^ n := by
  have hratio : (1001 / 1000 : ℝ) ≤ a / b := (le_div_iff₀ hb).mpr hgap
  have hbern := one_add_mul_le_pow (a := (1 / 1000 : ℝ)) (by norm_num) n
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1001 / 1000) hratio n
  have hscaled : (n + 1 : ℝ) ≤ 1000 * (a / b) ^ n := by
    norm_num at hbern
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hscaled (pow_nonneg hb.le n)
  rw [div_pow] at hh
  have hne : b ^ n ≠ 0 := ne_of_gt (pow_pos hb n)
  calc
    _ ≤ 1000 * (a ^ n / b ^ n) * b ^ n := hh
    _ = _ := by field_simp

/-- All actual calls, including failed and unary calls, fit in an absolute
constant times the sharp exponential weight. -/
theorem PhaseTree.calls_bound_constant {I : State} (hI : I.WellFormed)
    (t : PhaseTree I) : (t.calls : ℝ) ≤ 1000 * Constants.alpha ^ I.rows.card := by
  have hbase := t.calls_bound (a := (637 / 500 : ℝ))
    (by norm_num) (by norm_num [Constants.H]) (by norm_num [Constants.c]) hI
  have hgap : (1001 / 1000 : ℝ) * (637 / 500) ≤ Constants.alpha := by
    have h := Constants.alpha_bounds.1
    norm_num [Constants.lower] at h
    linarith
  exact hbase.trans (by
    simpa only [Nat.cast_add, Nat.cast_one] using
      polynomial_absorbed (by norm_num : (0 : ℝ) < 637 / 500) hgap I.rows.card)

end AlgorithmX
