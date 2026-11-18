import AlgorithmX.Constants
import Mathlib.Data.Nat.Fib.Basic

/-! Propagation of the strict numerical bounds along weighted Fibonacci recurrences. -/
namespace AlgorithmX
namespace Recurrences

/-- A nonnegative contracting two-step recurrence preserves an upper bound. -/
theorem two_step_le {u v B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hB : 0 ≤ B) (hsum : u + v ≤ 1) (f : ℕ → ℝ)
    (h0 : f 0 ≤ B) (h1 : f 1 ≤ B)
    (hrec : ∀ n, f (n+2) ≤ u * f (n+1) + v * f n) : ∀ n, f n ≤ B := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 =>
    calc
      f (n+2) ≤ u * f (n+1) + v * f n := hrec n
      _ ≤ u * B + v * B := add_le_add (mul_le_mul_of_nonneg_left ih1 hu)
        (mul_le_mul_of_nonneg_left ih0 hv)
      _ = (u+v)*B := by ring
      _ ≤ B := by nlinarith

/-- If the coefficients have sum strictly below one, positive bounds stay strict. -/
theorem two_step_lt {u v B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hB : 0 < B) (hsum : u + v < 1) (f : ℕ → ℝ)
    (h0 : f 0 < B) (h1 : f 1 < B)
    (hrec : ∀ n, f (n+2) ≤ u * f (n+1) + v * f n) : ∀ n, f n < B := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 =>
    calc
      f (n+2) ≤ u * f (n+1) + v * f n := hrec n
      _ ≤ u * B + v * B := add_le_add (mul_le_mul_of_nonneg_left ih1.le hu)
        (mul_le_mul_of_nonneg_left ih0.le hv)
      _ = (u+v)*B := by ring
      _ < B := by nlinarith

/-- The recurrence used for each boundary-table row stays below rho. -/
theorem boundary_recurrence_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    (f : ℕ → ℝ) (h0 : f 0 < Constants.rho) (h1 : f 1 < Constants.rho)
    (hrec : ∀ n, f (n+2) ≤ (a⁻¹)^2 * f (n+1) + (a⁻¹)^4 * f n) :
    ∀ n, f n < Constants.rho := by
  apply two_step_lt (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr ha.le) _)
    Constants.rho_pos ?_ f h0 h1 hrec
  exact (Constants.phase_constant_order ha h8).1

noncomputable section

/-- Path length is `n+1`. The three coefficients correspond to neither,
one, and both boundary items covered by the path pattern. -/
def pathValue (x l₀ l₁ l₂ : ℝ) (n : ℕ) : ℝ :=
  x^(2*n+3) * (l₀*(Nat.fib (n+2) : ℝ) + l₁*(Nat.fib (n+1) : ℝ) + l₂*(Nat.fib n : ℝ))

theorem pathValue_recurrence (x l₀ l₁ l₂ : ℝ) (n : ℕ) :
    pathValue x l₀ l₁ l₂ (n+2) =
      x^2 * pathValue x l₀ l₁ l₂ (n+1) + x^4 * pathValue x l₀ l₁ l₂ n := by
  have h0 : (Nat.fib (n+2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n+1) : ℝ) := by
    exact_mod_cast (Nat.fib_add_two (n := n))
  have h1 : (Nat.fib (n+3) : ℝ) = (Nat.fib (n+1) : ℝ) + (Nat.fib (n+2) : ℝ) := by
    exact_mod_cast (Nat.fib_add_two (n := n+1))
  have h2 : (Nat.fib (n+4) : ℝ) = (Nat.fib (n+2) : ℝ) + (Nat.fib (n+3) : ℝ) := by
    exact_mod_cast (Nat.fib_add_two (n := n+2))
  simp only [pathValue, Nat.add_assoc]
  norm_num only at *
  rw [h2, h1, h0]
  simp only [Nat.mul_add, Nat.mul_one, pow_add]
  ring

theorem all_paths_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    (l₀ l₁ l₂ : ℝ)
    (h0 : pathValue a⁻¹ l₀ l₁ l₂ 0 < Constants.rho)
    (h1 : pathValue a⁻¹ l₀ l₁ l₂ 1 < Constants.rho) :
    ∀ n, pathValue a⁻¹ l₀ l₁ l₂ n < Constants.rho := by
  exact boundary_recurrence_lt ha h8 _ h0 h1
    (fun n => (pathValue_recurrence _ _ _ _ n).le)

theorem all_paths_from_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    (l₀ l₁ l₂ : ℝ) (start : ℕ)
    (h0 : pathValue a⁻¹ l₀ l₁ l₂ start < Constants.rho)
    (h1 : pathValue a⁻¹ l₀ l₁ l₂ (start+1) < Constants.rho) :
    ∀ n, pathValue a⁻¹ l₀ l₁ l₂ (start+n) < Constants.rho := by
  apply boundary_recurrence_lt ha h8 (fun n => pathValue a⁻¹ l₀ l₁ l₂ (start+n))
    (by simpa using h0) (by simpa using h1)
  intro n
  simpa [Nat.add_assoc] using (pathValue_recurrence a⁻¹ l₀ l₁ l₂ (start+n)).le

/-- All lengths in boundary-table row 1; index n means path length n+1. -/
theorem boundary_1_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ 1 (2*(a⁻¹)^3) ((a⁻¹)^5) (0+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 0
  · convert Constants.path_1_1 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_1_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 2; index n means path length n+1. -/
theorem boundary_2_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ (Constants.c a) ((a⁻¹)^2+Constants.c a*(a⁻¹)^3) ((a⁻¹)^5) (0+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 0
  · convert Constants.path_2_1 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_2_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 3; index n means path length n+1. -/
theorem boundary_3_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ (Constants.c a) (Constants.c a*(a⁻¹)^2+(a⁻¹)^4) ((a⁻¹)^4) (0+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 0
  · convert Constants.path_3_1 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_3_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 4; index n means path length n+1. -/
theorem boundary_4_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ (Constants.c a) ((a⁻¹)^2) ((a⁻¹)^3) (0+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 0
  · convert Constants.path_4_1 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_4_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 5; index n means path length n+1. -/
theorem boundary_5_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ (Constants.c a*Constants.E a) (2*Constants.c a*(a⁻¹)^2) ((a⁻¹)^4) (0+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 0
  · convert Constants.path_5_1 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_5_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 6; index n means path length n+1. -/
theorem boundary_6_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ (Constants.b a) (2*(a⁻¹)^3) ((a⁻¹)^3) (0+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 0
  · convert Constants.path_6_1 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_6_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 7; index n means path length n+1. -/
theorem boundary_7_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ (Constants.c a) 0 ((a⁻¹)^2) (0+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 0
  · convert Constants.path_7_1 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_7_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 8; index n means path length n+2. -/
theorem boundary_8_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ 1 (2*(a⁻¹)^2) 0 (1+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 1
  · convert Constants.path_8_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_8_3 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- All lengths in boundary-table row 9; index n means path length n+2. -/
theorem boundary_9_all {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, pathValue a⁻¹ ((a⁻¹)^3) (2*(a⁻¹)) 0 (1+n) < Constants.rho := by
  apply all_paths_from_lt ha h8 _ _ _ 1
  · convert Constants.path_9_2 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring
  · convert Constants.path_9_3 ha h8 using 1 <;>
      norm_num [pathValue, Constants.evalPoly, Constants.c, Constants.b, Constants.E,
        Nat.fib_add_two] <;> ring

/-- Cycle length is n+3; the Fibonacci sum counts its matchings. -/
def cycleValue (x : ℝ) (n : ℕ) : ℝ :=
  x^(2*n+6) * ((Nat.fib (n+2) : ℝ) + (Nat.fib (n+4) : ℝ))

theorem cycleValue_recurrence (x : ℝ) (n : ℕ) :
    cycleValue x (n+2) = x^2 * cycleValue x (n+1) + x^4 * cycleValue x n := by
  have h0 : (Nat.fib (n+4) : ℝ) = (Nat.fib (n+2) : ℝ) + (Nat.fib (n+3) : ℝ) := by
    exact_mod_cast (Nat.fib_add_two (n := n+2))
  have h1 : (Nat.fib (n+6) : ℝ) = (Nat.fib (n+4) : ℝ) + (Nat.fib (n+5) : ℝ) := by
    exact_mod_cast (Nat.fib_add_two (n := n+4))
  simp only [cycleValue, Nat.add_assoc]
  norm_num only at *
  rw [h1, h0]
  simp only [Nat.mul_add, Nat.mul_one, pow_add]
  ring

theorem cycles_from_five_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7) :
    ∀ n, cycleValue a⁻¹ (2+n) < Constants.rho := by
  apply boundary_recurrence_lt ha h8 (fun n => cycleValue a⁻¹ (2+n))
  · convert Constants.cycle_5 ha h8 using 1 <;> norm_num [cycleValue, Nat.fib_add_two] <;> ring
  · convert Constants.cycle_6 ha h8 using 1 <;> norm_num [cycleValue, Nat.fib_add_two] <;> ring
  · intro n
    simpa [Nat.add_assoc] using (cycleValue_recurrence a⁻¹ (2+n)).le

/-- Every regular cycle except the four-cycle has the uniform strict reserve. -/
theorem cycles_except_four_lt {a : ℝ} (ha : 0 < a) (h8 : a^8=7)
    (n : ℕ) (hn : n ≠ 1) : cycleValue a⁻¹ n < Constants.rho := by
  cases n with
  | zero => convert Constants.cycle_3 ha h8 using 1 <;> norm_num [cycleValue, Nat.fib_add_two] <;> ring
  | succ n =>
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n => simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using cycles_from_five_lt ha h8 n

theorem four_cycle_equality {a : ℝ} (h8 : a^8=7) : cycleValue a⁻¹ 1 = 1 := by
  convert Constants.cycle_four h8 using 1 <;> norm_num [cycleValue, Nat.fib_add_two] <;> ring

end
end Recurrences
end AlgorithmX
