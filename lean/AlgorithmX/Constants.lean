import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact real constants and rational certificates for Algorithm X.
All finite inequalities are checked by Lean's kernel through `norm_num`.
-/
namespace AlgorithmX
namespace Constants

noncomputable section

noncomputable def alpha : ℝ := (7 : ℝ) ^ ((1 : ℝ) / 8)

theorem alpha_pos : 0 < alpha := Real.rpow_pos_of_pos (by norm_num) _

theorem alpha_pow_eight : alpha ^ 8 = 7 := by
  rw [alpha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]
  norm_num

def lower : ℝ := 127537 / 100000
def upper : ℝ := 127538 / 100000

theorem root_bounds {a : ℝ} (ha : 0 < a) (h8 : a ^ 8 = 7) :
    lower < a ∧ a < upper := by
  constructor
  · by_contra h
    have hp := pow_le_pow_left₀ ha.le (le_of_not_gt h) 8
    rw [h8] at hp
    norm_num [lower] at hp
  · by_contra h
    have hp := pow_le_pow_left₀ (by norm_num [upper] : (0 : ℝ) ≤ upper) (le_of_not_gt h) 8
    rw [h8] at hp
    norm_num [upper] at hp

theorem alpha_bounds : lower < alpha ∧ alpha < upper := root_bounds alpha_pos alpha_pow_eight

/-- A positive-coefficient polynomial, stored as coefficient/exponent pairs. -/
def evalPoly (ts : List (ℕ × ℕ)) (x : ℝ) : ℝ :=
  (ts.map fun t => (t.1 : ℝ) * x ^ t.2).sum

theorem evalPoly_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ts : List (ℕ × ℕ)) : evalPoly ts x ≤ evalPoly ts y := by
  induction ts with
  | nil => simp [evalPoly]
  | cons t ts ih =>
    simp only [evalPoly, List.map_cons, List.sum_cons] at *
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hxy t.2) (Nat.cast_nonneg _)) ih

def invLower : ℝ := 100000 / 127538
def invUpper : ℝ := 100000 / 127537

theorem inverse_bounds {a : ℝ} (ha : 0 < a) (h8 : a ^ 8 = 7) :
    invLower ≤ a⁻¹ ∧ a⁻¹ ≤ invUpper := by
  obtain ⟨hl, hu⟩ := root_bounds ha h8
  constructor
  · have hh := (inv_le_inv₀ (by norm_num [upper] : 0 < upper) ha).mpr hu.le
    norm_num [upper, invLower] at hh ⊢
    exact hh
  · have hh := (inv_le_inv₀ ha (by norm_num [lower] : 0 < lower)).mpr hl.le
    norm_num [lower, invUpper] at hh ⊢
    exact hh

theorem poly_upper {a bound : ℝ} (ha : 0 < a) (h8 : a ^ 8 = 7)
    (ts : List (ℕ × ℕ)) (hcert : evalPoly ts invUpper < bound) :
    evalPoly ts a⁻¹ < bound :=
  lt_of_le_of_lt (evalPoly_mono (inv_nonneg.mpr ha.le) (inverse_bounds ha h8).2 ts) hcert

theorem poly_lower {a bound : ℝ} (ha : 0 < a) (h8 : a ^ 8 = 7)
    (ts : List (ℕ × ℕ)) (hcert : bound < evalPoly ts invLower) :
    bound < evalPoly ts a⁻¹ :=
  lt_of_lt_of_le hcert (evalPoly_mono (by norm_num [invLower]) (inverse_bounds ha h8).1 ts)

def H (a : ℝ) : ℝ := (a⁻¹)^2 + (a⁻¹)^4
def c (a : ℝ) : ℝ := 2 * (a⁻¹)^3
def b (a : ℝ) : ℝ := (a⁻¹)^3 + (a⁻¹)^4
def E (a : ℝ) : ℝ := (a⁻¹)^2 + (a⁻¹)^5
def rho : ℝ := 199 / 200

theorem H_bound {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : H a < 993/1000 := by
  have h := poly_upper ha h8 [(1,2),(1,4)] (bound := 993/1000) (by norm_num [evalPoly, invUpper])
  simpa [evalPoly, H] using h

theorem c_bounds {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    9640/10000 < c a ∧ c a < 9642/10000 := by
  constructor
  · have h := poly_lower ha h8 [(2,3)] (bound := 9640/10000) (by norm_num [evalPoly, invLower])
    simpa [evalPoly, c] using h
  · have h := poly_upper ha h8 [(2,3)] (bound := 9642/10000) (by norm_num [evalPoly, invUpper])
    simpa [evalPoly, c] using h

theorem b_bound {a : ℝ} (ha : 0 < a) (h8 : a^8=7) : b a < 861/1000 := by
  have h := poly_upper ha h8 [(1,3),(1,4)] (bound := 861/1000) (by norm_num [evalPoly, invUpper])
  simpa [evalPoly, b] using h

theorem E_bounds {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    9110/10000 < E a ∧ E a < 912/1000 := by
  constructor
  · have h := poly_lower ha h8 [(1,2),(1,5)] (bound := 9110/10000) (by norm_num [evalPoly, invLower])
    simpa [evalPoly, E] using h
  · have h := poly_upper ha h8 [(1,2),(1,5)] (bound := 912/1000) (by norm_num [evalPoly, invUpper])
    simpa [evalPoly, E] using h

theorem phase_pair_b_bound {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    (a⁻¹)^2 * b a + (a⁻¹)^4 < 907/1000 := by
  have h := poly_upper ha h8 [(1,5),(1,6),(1,4)] (bound := 907/1000) (by norm_num [evalPoly, invUpper])
  convert h using 1 <;> simp only [evalPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b] <;> ring

theorem phase_pair_E_bound {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    (a⁻¹)^2 * E a + (a⁻¹)^4 < 939/1000 := by
  have h := poly_upper ha h8 [(2,4),(1,7)] (bound := 939/1000) (by norm_num [evalPoly, invUpper])
  convert h using 1 <;> simp only [evalPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E] <;> ring

theorem phase_constant_order {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    H a < 1 ∧ a⁻¹ < c a ∧ c a < 1 ∧ b a < E a ∧ E a < c a ∧
    (a⁻¹)^2 * b a + (a⁻¹)^4 < c a ∧
    (a⁻¹)^2 * E a + (a⁻¹)^4 < c a := by
  have hH := H_bound ha h8
  have hc := c_bounds ha h8
  have hb := b_bound ha h8
  have hE := E_bounds ha h8
  have hi := (inverse_bounds ha h8).2
  have hpb := phase_pair_b_bound ha h8
  have hpE := phase_pair_E_bound ha h8
  norm_num [invUpper] at hi
  constructor
  · linarith
  constructor
  · linarith [hc.1]
  constructor
  · linarith [hc.2]
  constructor
  · linarith [hE.1]
  constructor
  · linarith [hE.2, hc.1]
  constructor
  · linarith [hc.1]
  · linarith [hc.1]


theorem alpha_gt_one : 1 < alpha := by
  have h := alpha_bounds.1
  norm_num [lower] at h
  linarith

theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_lt_one : rho < 1 := by norm_num [rho]

/-- Local branching inequalities from the finite comparison table. -/
theorem local_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,4),(2,5)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,5),(3,6)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_3 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(2,4),(1,6)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_4 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,6),(5,8)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_5 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,3),(1,5),(1,7)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_6 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,3),(2,6)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_7 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,4),(2,6),(1,8)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_8 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,4),(1,6),(2,7)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_9 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,5),(3,7),(1,8)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_10 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,4),(1,6),(1,7)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_11 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,6),(1,8),(3,7)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem local_12 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(2,6),(1,5),(2,9)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 1, path length 1. -/
theorem path_1_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,3),(2,6)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 1, path length 2. -/
theorem path_1_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(2,5),(2,8),(1,10)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 2, path length 1. -/
theorem path_2_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,5),(2,6),(2,9)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 2, path length 2. -/
theorem path_2_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,7),(4,8),(1,10),(2,11)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 3, path length 1. -/
theorem path_3_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(2,6),(1,7),(2,8)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 3, path length 2. -/
theorem path_3_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(4,8),(2,9),(2,10)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 4, path length 1. -/
theorem path_4_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,5),(2,6)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 4, path length 2. -/
theorem path_4_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,7),(5,8)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 5, path length 1. -/
theorem path_5_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(6,8),(2,11)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 5, path length 2. -/
theorem path_5_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,9),(8,10),(4,13)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 6, path length 1. -/
theorem path_6_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(3,6),(1,7)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 6, path length 2. -/
theorem path_6_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(5,8),(2,9)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 7, path length 1. -/
theorem path_7_1 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(2,6)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 7, path length 2. -/
theorem path_7_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(1,7),(4,8)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 8, path length 2. -/
theorem path_8_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(2,5),(2,7)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 8, path length 3. -/
theorem path_8_3 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(3,7),(4,9)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 9, path length 2. -/
theorem path_9_2 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(2,6),(2,8)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

/-- Boundary case 9, path length 3. -/
theorem path_9_3 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    evalPoly [(4,8),(3,10)] a⁻¹ < rho := by
  exact poly_upper ha h8 _ (by norm_num [evalPoly, invUpper, rho])

theorem cycle_3 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    (4 : ℝ) * (a⁻¹)^6 < rho := by
  have h := poly_upper ha h8 [( 4, 6 )] (bound := rho)
    (by norm_num [evalPoly, invUpper, rho])
  simpa [evalPoly] using h

theorem cycle_5 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    (11 : ℝ) * (a⁻¹)^10 < rho := by
  have h := poly_upper ha h8 [( 11, 10 )] (bound := rho)
    (by norm_num [evalPoly, invUpper, rho])
  simpa [evalPoly] using h

theorem cycle_6 {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    (18 : ℝ) * (a⁻¹)^12 < rho := by
  have h := poly_upper ha h8 [( 18, 12 )] (bound := rho)
    (by norm_num [evalPoly, invUpper, rho])
  simpa [evalPoly] using h

theorem cycle_four {a : ℝ} (h8 : a^8=7) : 7 * (a⁻¹)^8 = 1 := by
  rw [inv_pow, h8]
  norm_num

end
end Constants
end AlgorithmX
