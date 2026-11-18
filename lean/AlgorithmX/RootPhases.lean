import AlgorithmX.PhaseDiscount
import AlgorithmX.NestedCertificate

namespace AlgorithmX
open State

/-- Absolute frontier budget after one prescribed pivot and its low-degree phases. -/
noncomputable def rootCapacity (a : ℝ) (I : State) (x : ℕ) : ℝ :=
  ∑ A ∈ I.support x, phaseCapacity (exponentialWeight a) (I.reduce A)

/-- Root-phase sum normalized by the number of initially available rows. -/
noncomputable def rootRatio (a : ℝ) (I : State) (x : ℕ) : ℝ :=
  rootCapacity a I x / a ^ I.rows.card

theorem phaseCapacity_forced_le (w : State → ℝ) (hw : ∀ J, 0 ≤ w J)
    {I : State} {y : ℕ} {B : Row} (hy : y ∈ I.items) (hs : I.support y = {B}) :
    phaseCapacity w I ≤ phaseCapacity w (I.reduce B) := by
  have hd : I.degree y ≤ 2 := by simp [degree, hs]
  have h := phaseCapacity_le_low_column w hw hy hd
  rw [Finset.sum_coe_sort (I.support y) (fun A => phaseCapacity w (I.reduce A))] at h
  simpa [hs] using h

/-- A direct deletion count or a specifically exhibited forced option bounds a
branch's actual phase capacity. This is how combinatorial certificates are used. -/
theorem phaseCapacity_deletion_certificate {a : ℝ} (ha : 1 ≤ a) {I : State}
    (hI : I.WellFormed) {x : ℕ} {A : Row} (hA : A ∈ I.support x) (d : ℕ)
    (hdel : (I.reduce A).rows.card + d ≤ I.rows.card ∨
      ∃ y B, y ∈ (I.reduce A).items ∧ (I.reduce A).support y = {B} ∧
        ((I.reduce A).reduce B).rows.card + d ≤ I.rows.card)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    phaseCapacity (exponentialWeight a) (I.reduce A) ≤ a⁻¹ ^ d * a ^ I.rows.card := by
  have hlt := reduce_card_lt_of_mem_support hA
  have hwi := reduce_wellFormed hI A
  rcases hdel with hdel | ⟨y,B,hy,hs,hdel⟩
  · exact (ih _ hwi hlt).trans (pow_le_inverse_deleted ha hdel)
  · have hforced := phaseCapacity_forced_le (exponentialWeight a)
      (fun J => pow_nonneg (by linarith) _) hy hs
    have hb : B ∈ (I.reduce A).support y := by rw [hs]; simp
    have hlt2 := reduce_card_lt_of_mem_support hb
    exact hforced.trans ((ih _ (reduce_wellFormed hwi B) (by omega)).trans
      (pow_le_inverse_deleted ha hdel))

/-- Summing the nested-prefix deletion certificate gives precisely Eppstein's
branching polynomial, for the actual phase capacity of the given state. -/
theorem rootCapacity_nested_bound {a : ℝ} (ha : 1 ≤ a) {I : State} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hm : I.Minimum x)
    (hs : {x} ∈ I.rows)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ I.degree x ∧ rootCapacity a I x ≤
      ((q : ℝ) * a⁻¹ ^ (I.degree x + q - 1) +
        ((I.degree x - q : ℕ) : ℝ) * a⁻¹ ^ (I.degree x + q + 1)) * a ^ I.rows.card := by
  classical
  obtain ⟨R,hR,hpos,hcard,hdel,hgap⟩ := nested_prefix_certificate hI hcols hm hs
  refine ⟨R.card,hpos,hcard,?_⟩
  let f := fun A => phaseCapacity (exponentialWeight a) (I.reduce A)
  have hs1 : ∑ A ∈ R, f A ≤
      (R.card : ℝ) * (a⁻¹ ^ (I.degree x + R.card - 1) * a ^ I.rows.card) := by
    calc
      _ ≤ ∑ _A ∈ R, a⁻¹ ^ (I.degree x + R.card - 1) * a ^ I.rows.card :=
        Finset.sum_le_sum (fun A hA => phaseCapacity_deletion_certificate ha hI (hR hA) _ (hdel A hA) ih)
      _ = _ := by simp
  have hs2 : ∑ A ∈ I.support x \ R, f A ≤
      ((I.degree x - R.card : ℕ) : ℝ) *
        (a⁻¹ ^ (I.degree x + R.card + 1) * a ^ I.rows.card) := by
    calc
      _ ≤ ∑ _A ∈ I.support x \ R, a⁻¹ ^ (I.degree x + R.card + 1) * a ^ I.rows.card := by
        apply Finset.sum_le_sum
        intro A hA
        obtain ⟨hA,hAR⟩ := Finset.mem_sdiff.mp hA
        exact phaseCapacity_deletion_certificate ha hI hA _ (Or.inl (hgap A hA hAR)) ih
      _ = _ := by simp [Finset.card_sdiff_of_subset hR, degree]
  have he : (∑ A ∈ R, f A) + ∑ A ∈ I.support x \ R, f A = rootCapacity a I x := by
    rw [add_comm, Finset.sum_sdiff hR]
    rfl
  have h := add_le_add hs1 hs2
  rw [he] at h
  convert h using 1 <;> ring

/-- The finite partition calculation behind a branching deletion vector. -/
theorem rootCapacity_partition_bound {a : ℝ} (ha : 1 ≤ a) {I : State} {x : ℕ}
    (hI : I.WellFormed) (R : Finset Row) (hR : R ⊆ I.support x)
    (hdel : ∀ A ∈ R,
      (I.reduce A).rows.card + (I.degree x + R.card - 1) ≤ I.rows.card ∨
      ∃ y B, y ∈ (I.reduce A).items ∧ (I.reduce A).support y = {B} ∧
        ((I.reduce A).reduce B).rows.card + (I.degree x + R.card - 1) ≤ I.rows.card)
    (hgap : ∀ A ∈ I.support x, A ∉ R →
      (I.reduce A).rows.card + (I.degree x + R.card + 1) ≤ I.rows.card)
    (ih : ∀ J : State, J.WellFormed → J.rows.card < I.rows.card →
      phaseCapacity (exponentialWeight a) J ≤ a ^ J.rows.card) :
    rootCapacity a I x ≤
      ((R.card : ℝ) * a⁻¹ ^ (I.degree x + R.card - 1) +
        ((I.degree x - R.card : ℕ) : ℝ) * a⁻¹ ^ (I.degree x + R.card + 1)) * a ^ I.rows.card := by
  classical
  let f := fun A => phaseCapacity (exponentialWeight a) (I.reduce A)
  have hs1 : ∑ A ∈ R, f A ≤
      (R.card : ℝ) * (a⁻¹ ^ (I.degree x + R.card - 1) * a ^ I.rows.card) := by
    calc
      _ ≤ ∑ _A ∈ R, a⁻¹ ^ (I.degree x + R.card - 1) * a ^ I.rows.card :=
        Finset.sum_le_sum (fun A hA => phaseCapacity_deletion_certificate ha hI (hR hA) _ (hdel A hA) ih)
      _ = _ := by simp
  have hs2 : ∑ A ∈ I.support x \ R, f A ≤
      ((I.degree x - R.card : ℕ) : ℝ) *
        (a⁻¹ ^ (I.degree x + R.card + 1) * a ^ I.rows.card) := by
    calc
      _ ≤ ∑ _A ∈ I.support x \ R, a⁻¹ ^ (I.degree x + R.card + 1) * a ^ I.rows.card := by
        apply Finset.sum_le_sum
        intro A hA
        obtain ⟨hA,hAR⟩ := Finset.mem_sdiff.mp hA
        exact phaseCapacity_deletion_certificate ha hI hA _ (Or.inl (hgap A hA hAR)) ih
      _ = _ := by simp [Finset.card_sdiff_of_subset hR, degree]
  have he : (∑ A ∈ R, f A) + ∑ A ∈ I.support x \ R, f A = rootCapacity a I x := by
    rw [add_comm, Finset.sum_sdiff hR]
    rfl
  have h := add_le_add hs1 hs2
  rw [he] at h
  convert h using 1 <;> ring


end AlgorithmX
