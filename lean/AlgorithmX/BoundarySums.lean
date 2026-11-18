import AlgorithmX.BoundaryRoot

namespace AlgorithmX
open State

private theorem list_sum_constant {α : Type*} (l : List α) (f : α → ℝ) (v : ℝ)
    (h : ∀ x ∈ l, f x = v) : (l.map f).sum = (l.length : ℝ) * v := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y = v := fun y hy => h y (by simp [hy])
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,hx,ih ht]
    ring

/-- The four path classes give exactly the Fibonacci weighted boundary sum. -/
theorem boundary_pattern_capacity_sum (a : ℝ) (I : State) (u z : ℕ) (xs : List ℕ) :
    ((boundaryPatterns u z xs).map fun C => phaseCapacity (exponentialWeight a) (I.select C)).sum =
      (Nat.fib (xs.length+1) : ℝ) * phaseCapacity (exponentialWeight a) (I.reduce xs.toFinset) +
      (Nat.fib xs.length : ℝ) * (phaseCapacity (exponentialWeight a) ((I.reduce xs.toFinset).reduce {u}) +
        phaseCapacity (exponentialWeight a) ((I.reduce xs.toFinset).reduce {z})) +
      (Nat.fib (xs.length-1) : ℝ) * phaseCapacity (exponentialWeight a) ((I.reduce xs.toFinset).reduce {u,z}) := by
  obtain ⟨hn,hr,hl,hb⟩ := boundary_pattern_counts u z xs
  rw [boundaryPatterns_decompose]
  simp only [List.map_append,List.sum_append]
  rw [list_sum_constant (pathPatterns xs.reverse) _ _
    (fun C hC => congrArg (phaseCapacity (exponentialWeight a)) (pattern_residual_none I xs hC)),
    list_sum_constant (headOnlyPatterns z xs.reverse) _ _
    (fun C hC => congrArg (phaseCapacity (exponentialWeight a)) (pattern_residual_right I z xs hC)),
    list_sum_constant (leftPatterns u pathPatterns xs) _ _
    (fun C hC => congrArg (phaseCapacity (exponentialWeight a)) (pattern_residual_left I u xs hC)),
    list_sum_constant (leftPatterns u (headOnlyPatterns z) xs) _ _
    (fun C hC => congrArg (phaseCapacity (exponentialWeight a)) (pattern_residual_both I u z xs hC)),
    hn,hr,hl,hb]
  ring

theorem coincident_pattern_capacity_sum (a : ℝ) (I : State) (u : ℕ) (xs : List ℕ) :
    ((coincidentPatterns u xs).map fun C => phaseCapacity (exponentialWeight a) (I.select C)).sum =
      (Nat.fib (xs.length+1) : ℝ) * phaseCapacity (exponentialWeight a) (I.reduce xs.toFinset) +
      2 * (Nat.fib xs.length : ℝ) * phaseCapacity (exponentialWeight a) ((I.reduce xs.toFinset).reduce {u}) := by
  obtain ⟨hn,hr,hl,hb⟩ := boundary_pattern_counts u u xs
  unfold coincidentPatterns
  simp only [List.map_append,List.sum_append]
  rw [list_sum_constant (pathPatterns xs.reverse) _ _
    (fun C hC => congrArg (phaseCapacity (exponentialWeight a)) (pattern_residual_none I xs hC)),
    list_sum_constant (headOnlyPatterns u xs.reverse) _ _
    (fun C hC => congrArg (phaseCapacity (exponentialWeight a)) (pattern_residual_right I u xs hC)),
    list_sum_constant (leftPatterns u pathPatterns xs) _ _
    (fun C hC => congrArg (phaseCapacity (exponentialWeight a)) (pattern_residual_left I u xs hC)),hn,hr,hl]
  ring

end AlgorithmX
