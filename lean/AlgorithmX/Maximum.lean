import AlgorithmX.FiniteBound
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Lattice

/-! The actual worst-case function of the question. -/
namespace AlgorithmX

/-- A collection of independent forced singleton rows. -/
def singletons (U : Finset ℕ) : State := ⟨U, U.image (fun x => {x})⟩

theorem singletons_wellFormed (U : Finset ℕ) : (singletons U).WellFormed := by
  intro A hA
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA
  exact ⟨Finset.singleton_nonempty x, by simpa using hx⟩

theorem singletons_card (U : Finset ℕ) : (singletons U).rows.card = U.card := by
  apply Finset.card_image_of_injective
  intro x y hxy
  simpa using hxy

theorem singletons_support (U : Finset ℕ) (x : ℕ) (hx : x ∈ U) :
    (singletons U).support x = {{x}} := by
  ext A
  simp only [State.mem_support, singletons, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hxy⟩
    have heq : x = y := by simpa using hxy
    subst x
    rfl
  · rintro rfl
    exact ⟨⟨x,hx,rfl⟩,Finset.mem_singleton_self x⟩

theorem singletons_distinctColumns (U : Finset ℕ) :
    (singletons U).DistinctColumns := by
  intro x hx y hy heq
  rw [singletons_support U x hx, singletons_support U y hy] at heq
  simpa using heq

/-- All node counts attained on admissible matrices with exactly n rows. -/
def attainable (n : ℕ) : Set ℕ := {m | ∃ I : State,
  I.WellFormed ∧ I.DistinctColumns ∧ I.rows.card = n ∧ worstNodes I = m}

/-- The maximum over actual inputs and arbitrary adaptive minimum-column ties. -/
noncomputable def T (n : ℕ) : ℕ := sSup (attainable n)

theorem attainable_nonempty (n : ℕ) : (attainable n).Nonempty := by
  refine ⟨worstNodes (singletons (Finset.range n)), singletons (Finset.range n),
    singletons_wellFormed _, singletons_distinctColumns _, ?_, rfl⟩
  simp [singletons_card]

theorem attainable_bddAbove (n : ℕ) : BddAbove (attainable n) := by
  refine ⟨2 ^ n, ?_⟩
  rintro m ⟨I,hI,hcols,hn,rfl⟩
  simpa [hn] using worstNodes_le_two_pow I

theorem worstNodes_le_T {I : State} (hI : I.WellFormed)
    (hcols : I.DistinctColumns) : worstNodes I ≤ T I.rows.card := by
  exact le_csSup (attainable_bddAbove _) ⟨I,hI,hcols,rfl,rfl⟩

theorem T_le_two_pow (n : ℕ) : T n ≤ 2 ^ n := by
  apply csSup_le (attainable_nonempty n)
  rintro m ⟨I,hI,hcols,hn,rfl⟩
  simpa [hn] using worstNodes_le_two_pow I

end AlgorithmX
