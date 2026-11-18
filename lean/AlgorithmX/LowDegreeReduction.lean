import AlgorithmX.LowDegreeLocal

/-! # Exact support changes in critical degree-two pairs -/
namespace AlgorithmX.State

/-- Selecting a row removes precisely its intersection neighborhood from every
remaining column support. This equality also holds for covered columns. -/
theorem support_reduce_eq_sdiff_neighborhood (I : State) (A : Row) (z : ℕ) :
    (I.reduce A).support z = I.support z \ I.neighborhood A := by
  ext D
  simp only [mem_support,mem_reduce_rows,Finset.mem_sdiff,mem_neighborhood]
  tauto

/-- A column is unchanged if no deleted row contains its item. -/
theorem support_reduce_unchanged {I : State} {A : Row} {z : ℕ}
    (h : ∀ D ∈ I.neighborhood A, z ∉ D) : (I.reduce A).support z = I.support z := by
  rw [support_reduce_eq_sdiff_neighborhood]
  apply Finset.sdiff_eq_self_iff_disjoint.mpr
  apply Finset.disjoint_left.mpr
  intro D hD hDN
  exact h D hDN (mem_support.mp hD).2

@[simp] theorem neighborhood_singleton_local (I : State) (x : ℕ) :
    I.neighborhood {x} = I.support x := by
  ext D
  simp [neighborhood,support]

/-- The neighborhood of a two-item row is the union of its two supports. -/
theorem neighborhood_pair (I : State) (x y : ℕ) :
    I.neighborhood {x,y} = I.support x ∪ I.support y := by
  ext D
  simp [neighborhood,support,Finset.disjoint_insert_right]
  tauto

/-- Removing the pivot singleton in the critical pair deletes just its dimer
from the other item's support. -/
theorem critical_pair_singleton_support {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hsx : I.support x = {{x},{x,y}}) :
    (I.reduce {x}).support y = (I.support y).erase {x,y} := by
  rw [support_reduce_eq_sdiff_neighborhood,neighborhood_singleton_local,hsx]
  ext D
  have hU : ({x} : Row) ∉ I.support y := by simp [mem_support,Ne.symm hxy]
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
  constructor
  · intro h
    exact ⟨by tauto,h.1⟩
  · rintro ⟨hd,hDy⟩
    refine ⟨hDy,?_⟩
    intro h
    rcases h with hUeq | hVeq
    · exact hU (hUeq ▸ hDy)
    · exact hd hVeq

/-- All other columns are unchanged in the singleton branch of a critical pair. -/
theorem critical_pair_other_support {I : State} {x y z : ℕ}
    (hsx : I.support x = {{x},{x,y}}) (hzx : z ≠ x) (hzy : z ≠ y) :
    (I.reduce {x}).support z = I.support z := by
  apply support_reduce_unchanged
  intro D hD
  rw [neighborhood_singleton_local,hsx] at hD
  rcases Finset.mem_insert.mp hD with hDx | hDxy
  · subst D
    simpa using hzx
  · have hD : D = {x,y} := by simpa using hDxy
    subst D
    simp [hzx,hzy]

/-- The singleton child has degree exactly two at the other item. -/
theorem critical_pair_singleton_degree {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hsx : I.support x = {{x},{x,y}}) (hdy : I.degree y = 3) :
    (I.reduce {x}).degree y = 2 := by
  have hVx : ({x,y} : Row) ∈ I.support x := by rw [hsx]; simp
  have hVy : ({x,y} : Row) ∈ I.support y :=
    mem_support.mpr ⟨(mem_support.mp hVx).1,by simp⟩
  change ((I.reduce {x}).support y).card = 2
  rw [critical_pair_singleton_support hxy hsx]
  have hc := Finset.card_erase_add_one hVy
  change (I.support y).card = 3 at hdy
  omega

/-- If the original pair is the only low-degree column, the singleton child
has no low-degree column other than the new pair at `y`. -/
theorem critical_pair_only_low_column {I : State} {x y z : ℕ}
    (hsx : I.support x = {{x},{x,y}})
    (hhigh : ∀ z ∈ I.items, z ≠ x → 3 ≤ I.degree z)
    (hz : z ∈ (I.reduce {x}).items) (hzy : z ≠ y) :
    3 ≤ (I.reduce {x}).degree z := by
  obtain ⟨hzI,hzx⟩ := Finset.mem_sdiff.mp hz
  have hzx' : z ≠ x := by simpa using hzx
  change 3 ≤ ((I.reduce {x}).support z).card
  rw [critical_pair_other_support hsx hzx' hzy]
  exact hhigh z hzI hzx'

/-- In the nested critical chain `x, xy, y, yz`, selecting `xy` removes only
`yz` from the support of `z`. -/
theorem critical_chain_dimer_support {I : State} {x y z : ℕ}
    (hsx : I.support x = {{x},{x,y}})
    (hsy : I.support y = {{x,y},{y},{y,z}})
    (hzx : z ≠ x) (hzy : z ≠ y) :
    (I.reduce {x,y}).support z = (I.support z).erase {y,z} := by
  rw [support_reduce_eq_sdiff_neighborhood,neighborhood_pair,hsx,hsy]
  ext D
  have h1 : ({x} : Row) ∉ I.support z := by simp [mem_support,hzx]
  have h2 : ({x,y} : Row) ∉ I.support z := by simp [mem_support,hzx,hzy]
  have h3 : ({y} : Row) ∉ I.support z := by simp [mem_support,hzy]
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_erase]
  constructor
  · intro h
    exact ⟨by tauto,h.1⟩
  · rintro ⟨hd,hDz⟩
    have hn1 : D ≠ {x} := fun he => h1 (he ▸ hDz)
    have hn2 : D ≠ {x,y} := fun he => h2 (he ▸ hDz)
    have hn3 : D ≠ {y} := fun he => h3 (he ▸ hDz)
    tauto

/-- The second child in the nested critical chain has degree two at `z`. -/
theorem critical_chain_dimer_degree {I : State} {x y z : ℕ}
    (hsx : I.support x = {{x},{x,y}})
    (hsy : I.support y = {{x,y},{y},{y,z}})
    (hzx : z ≠ x) (hzy : z ≠ y) (hdz : I.degree z = 3) :
    (I.reduce {x,y}).degree z = 2 := by
  have hVy : ({y,z} : Row) ∈ I.support y := by rw [hsy]; simp
  have hVz : ({y,z} : Row) ∈ I.support z :=
    mem_support.mpr ⟨(mem_support.mp hVy).1,by simp⟩
  change ((I.reduce {x,y}).support z).card = 2
  rw [critical_chain_dimer_support hsx hsy hzx hzy]
  have hc := Finset.card_erase_add_one hVz
  change (I.support z).card = 3 at hdz
  omega

end AlgorithmX.State
