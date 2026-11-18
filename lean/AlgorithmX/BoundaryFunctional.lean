import AlgorithmX.BoundarySums
import AlgorithmX.BoundaryCapacity

namespace AlgorithmX
open State

/-- The normalized Fibonacci boundary expression for a regular path of r items. -/
noncomputable def pathBoundaryValue (a : ℝ) (J : State) (u z r : ℕ) : ℝ :=
  a⁻¹ ^ (2*r+1) * ((Nat.fib (r+1) : ℝ) * phaseRatio a J +
    (Nat.fib r : ℝ) * (boundaryRatio a J {u} + boundaryRatio a J {z}) +
    (Nat.fib (r-1) : ℝ) * boundaryRatio a J {u,z})

noncomputable def coincidentBoundaryValue (a : ℝ) (J : State) (u r : ℕ) : ℝ :=
  a⁻¹ ^ (2*r+1) * ((Nat.fib (r+1) : ℝ) * phaseRatio a J +
    2 * (Nat.fib r : ℝ) * boundaryRatio a J {u})

/-- Normalize the actual root-pattern bound after deleting precisely the path's
2r+1 rows. No choice of boundary case has yet been made. -/
theorem rootRatio_le_pathBoundaryValue {a : ℝ} (ha : 0 < a) {I : State}
    (x u z : ℕ) (xs : List ℕ) (hn : xs.Nodup) (hu : u ∉ xs) (hz : z ∉ xs) (hx : x ∈ xs)
    (hframe : ∀ B ∈ I.rows, ¬ Disjoint B xs.toFinset → B ∈ boundaryOptions u z xs)
    (hprop : ∀ S : Finset Row, I.IsSelection S → x ∈ covered S →
      (I.select S).HighFrontier → xs.toFinset ⊆ covered S)
    (hdel : (I.reduce xs.toFinset).rows.card + (2*xs.length+1) = I.rows.card) :
    rootRatio a I x ≤ pathBoundaryValue a (I.reduce xs.toFinset) u z xs.length := by
  have hb := rootCapacity_boundary_patterns ha.le x u z xs hn hu hz hx hframe hprop
  rw [boundary_pattern_capacity_sum] at hb
  have hd := div_le_div_of_nonneg_right hb (pow_nonneg ha.le I.rows.card)
  change rootRatio a I x ≤ _ at hd
  apply hd.trans_eq
  unfold pathBoundaryValue phaseRatio boundaryRatio
  rw [← hdel,pow_add]
  simp only [inv_pow]
  field_simp

theorem rootRatio_le_coincidentBoundaryValue {a : ℝ} (ha : 0 < a) {I : State}
    (x u : ℕ) (xs : List ℕ) (hn : xs.Nodup) (hu : u ∉ xs) (hx : x ∈ xs)
    (hframe : ∀ B ∈ I.rows, ¬ Disjoint B xs.toFinset → B ∈ boundaryOptions u u xs)
    (hprop : ∀ S : Finset Row, I.IsSelection S → x ∈ covered S →
      (I.select S).HighFrontier → xs.toFinset ⊆ covered S)
    (hdel : (I.reduce xs.toFinset).rows.card + (2*xs.length+1) = I.rows.card) :
    rootRatio a I x ≤ coincidentBoundaryValue a (I.reduce xs.toFinset) u xs.length := by
  have hb := rootCapacity_coincident_patterns ha.le x u xs hn hu hx hframe hprop
  rw [coincident_pattern_capacity_sum] at hb
  have hd := div_le_div_of_nonneg_right hb (pow_nonneg ha.le I.rows.card)
  change rootRatio a I x ≤ _ at hd
  apply hd.trans_eq
  unfold coincidentBoundaryValue phaseRatio boundaryRatio
  rw [← hdel,pow_add]
  simp only [inv_pow]
  field_simp

end AlgorithmX
