import AlgorithmX.BoundaryCapacity

/-! # Mixed and coincident boundary table rows -/
namespace AlgorithmX
open State

/-- Residual degrees two and at least three, with no shared outside row. -/
theorem boundary_mixed_zero {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : 3 ≤ I.degree z)
    (hi : ((I.support u) ∩ (I.support z)).card = 0) :
    phaseRatio a I ≤ Constants.c a ∧
    boundaryRatio a I {u} + boundaryRatio a I {z} ≤ a⁻¹^2+Constants.c a*a⁻¹^3 ∧
    boundaryRatio a I {u,z} ≤ a⁻¹^5 := by
  have hd2 := boundary_remaining_degree I z u
  have hb := boundary_both_deleted I u z
  have h1 := boundaryRatio_le_deleted ha h8 hI
    (show 2 ≤ (I.neighborhood {u}).card by rw [neighborhood_singleton]; exact hdu.ge)
  have h2 := boundaryRatio_le_discount ha h8 hI
    (show 3 ≤ (I.neighborhood {z}).card by rw [neighborhood_singleton]; exact hdz)
    (show HasSmallColumn (I.reduce {z}) from
      ⟨u,Finset.mem_sdiff.mpr ⟨hu,by simpa using huz⟩,by omega⟩)
  exact ⟨phaseRatio_le_c ha h8 hI ⟨u,hu,by omega⟩,add_le_add h1 h2,
    boundaryRatio_le_deleted ha h8 hI (by omega)⟩

private theorem mixed_scalar_bound {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7) :
    a⁻¹^2+a⁻¹^5 ≤ Constants.c a*a⁻¹^2+a⁻¹^4 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have han : a ≠ 0 := ne_of_gt ha0
  obtain ⟨hlo,hhi⟩ := Constants.root_bounds ha0 h8
  have hp := pow_le_pow_left₀ ha0.le hhi.le 3
  have hc : Constants.upper^3 ≤ Constants.lower+1 := by norm_num [Constants.upper,Constants.lower]
  have hcube : a^3 ≤ a+1 := by linarith
  have hm := mul_le_mul_of_nonneg_right hcube (show 0 ≤ a⁻¹^5 by positivity)
  have hl : a^3*a⁻¹^5 = a⁻¹^2 := by field_simp
  have hr : (a+1)*a⁻¹^5 = a⁻¹^4+a⁻¹^5 := by field_simp
  rw [hl,hr] at hm
  have he : Constants.c a*a⁻¹^2 = 2*a⁻¹^5 := by unfold Constants.c; ring
  rw [he]
  linarith

/-- Mixed boundaries with one common outside row; the one-boundary terms are
bounded jointly when the higher boundary has more than three outside rows. -/
theorem boundary_mixed_one {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : 3 ≤ I.degree z)
    (hi : ((I.support u) ∩ (I.support z)).card = 1) :
    phaseRatio a I ≤ Constants.c a ∧
    boundaryRatio a I {u} + boundaryRatio a I {z} ≤ Constants.c a*a⁻¹^2+a⁻¹^4 ∧
    boundaryRatio a I {u,z} ≤ a⁻¹^4 := by
  have hi' : ((I.support z) ∩ (I.support u)).card = 1 := by rw [Finset.inter_comm]; exact hi
  have hd1 := boundary_remaining_degree I u z
  have hd2 := boundary_remaining_degree I z u
  have hb := boundary_both_deleted I u z
  have hu' : u ∈ (I.reduce {z}).items := Finset.mem_sdiff.mpr ⟨hu,by simpa using huz⟩
  have hz' : z ∈ (I.reduce {u}).items := Finset.mem_sdiff.mpr ⟨hz,by simpa using Ne.symm huz⟩
  refine ⟨phaseRatio_le_c ha h8 hI ⟨u,hu,by omega⟩,?_,boundaryRatio_le_deleted ha h8 hI (by omega)⟩
  by_cases hq : I.degree z = 3
  · have h1 := boundaryRatio_le_discount ha h8 hI
      (show 2 ≤ (I.neighborhood {u}).card by rw [neighborhood_singleton]; exact hdu.ge)
      (show HasSmallColumn (I.reduce {u}) from ⟨z,hz',by omega⟩)
    have h2 := boundaryRatio_le_forced ha h8 hI
      (show 3 ≤ (I.neighborhood {z}).card by rw [neighborhood_singleton]; exact hdz) hu' (by omega)
    exact add_le_add h1 h2
  · have h1 := boundaryRatio_le_deleted ha h8 hI
      (show 2 ≤ (I.neighborhood {u}).card by rw [neighborhood_singleton]; exact hdu.ge)
    have h2 := boundaryRatio_le_forced ha h8 hI
      (show 4 ≤ (I.neighborhood {z}).card by rw [neighborhood_singleton]; change 4 ≤ I.degree z; omega) hu' (by omega)
    exact (add_le_add h1 h2).trans (mixed_scalar_bound ha h8)

/-- With both low-boundary rows shared, covering only the high boundary fails. -/
theorem boundary_mixed_two {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u z : ℕ}
    (hu : u ∈ I.items) (hz : z ∈ I.items) (huz : u ≠ z)
    (hdu : I.degree u = 2) (hdz : 3 ≤ I.degree z)
    (hi : ((I.support u) ∩ (I.support z)).card = 2) :
    phaseRatio a I ≤ Constants.c a ∧
    boundaryRatio a I {u} + boundaryRatio a I {z} ≤ a⁻¹^2 ∧
    boundaryRatio a I {u,z} ≤ a⁻¹^3 := by
  have hd2 := boundary_remaining_degree I z u
  have hb := boundary_both_deleted I u z
  have hzero : boundaryRatio a I {z} = 0 := boundaryRatio_eq_zero
    (Finset.mem_sdiff.mpr ⟨hu,by simpa using huz⟩) (by omega)
  refine ⟨phaseRatio_le_c ha h8 hI ⟨u,hu,by omega⟩,?_,boundaryRatio_le_deleted ha h8 hI (by omega)⟩
  rw [hzero,add_zero]
  exact boundaryRatio_le_deleted ha h8 hI
    (show 2 ≤ (I.neighborhood {u}).card by rw [neighborhood_singleton]; exact hdu.ge)

/-- A coincident high boundary has at least two outside rows. -/
theorem boundary_coincident_high {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u : ℕ} (hd : 2 ≤ I.degree u) :
    phaseRatio a I ≤ 1 ∧ boundaryRatio a I {u} ≤ a⁻¹^2 :=
  ⟨phaseRatio_le_one ha h8 hI,boundaryRatio_le_deleted ha h8 hI (by rw [neighborhood_singleton]; exact hd)⟩

/-- At a coincident degree-three boundary, the sole outside row is forced and
has a nonboundary item of degree at least three. -/
theorem boundary_coincident_low {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) {u w : ℕ} {B : Row}
    (hu : u ∈ I.items) (hs : I.support u = {B}) (hwB : w ∈ B) (hdw : 3 ≤ I.degree w) :
    phaseRatio a I ≤ a⁻¹^3 ∧ boundaryRatio a I {u} ≤ a⁻¹ := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb : B ∈ I.support u := by rw [hs]; simp
  have hdel : 3 ≤ (I.neighborhood B).card := hdw.trans (degree_le_neighborhood_card hwB)
  have hp := phaseCapacity_le_low_column (exponentialWeight a) (fun J => pow_nonneg ha0.le _)
    hu (show I.degree u ≤ 2 by simp [degree,hs])
  rw [Finset.sum_coe_sort (I.support u) (fun A => phaseCapacity (exponentialWeight a) (I.reduce A)),hs] at hp
  simp only [Finset.sum_singleton] at hp
  constructor
  · apply (div_le_iff₀ (pow_pos ha0 _)).mpr
    exact hp.trans (phaseCapacity_reduce_bound ha hI hb hdel
      (fun J hJ _ => (phaseCapacity_bounds ha h8 J hJ).1))
  · have hd : 1 ≤ (I.neighborhood {u}).card := by rw [neighborhood_singleton,hs]; simp
    simpa using boundaryRatio_le_deleted ha h8 hI hd

end AlgorithmX
