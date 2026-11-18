import AlgorithmX.Conditioning

/-! # The maximal absolute phase capacity

A well-founded maximum recurrence realizes the phase potential, so the
conditioning result can be applied without a hypothetical potential.
-/
namespace AlgorithmX
open State
attribute [local instance] Classical.propDecidable

noncomputable def lowPivots (I : State) : Finset ℕ :=
  I.items.filter fun x => I.Minimum x ∧ (I.degree x = 1 ∨ I.degree x = 2)

@[simp] theorem mem_lowPivots {I : State} {x : ℕ} :
    x ∈ lowPivots I ↔ I.Minimum x ∧ (I.degree x = 1 ∨ I.degree x = 2) := by
  classical
  simp only [lowPivots, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1,h⟩⟩

noncomputable def phaseCapacity (w : State → ℝ) (I : State) : ℝ :=
  if I.HighFrontier then max 0 (w I)
  else
    (insert 0 ((lowPivots I).image fun x =>
      ∑ A : {A // A ∈ I.support x}, phaseCapacity w (I.reduce A.val))).sup'
      (Finset.insert_nonempty _ _) id
termination_by I.rows.card
  decreasing_by exact reduce_card_lt_of_mem_support A.property

theorem phaseCapacity_nonneg (w : State → ℝ) (I : State) : 0 ≤ phaseCapacity w I := by
  rw [phaseCapacity]
  split_ifs
  · exact le_max_left _ _
  · exact Finset.le_sup' id (Finset.mem_insert_self _ _)

theorem phaseCapacity_high (w : State → ℝ) {I : State} (h : I.HighFrontier) :
    w I ≤ phaseCapacity w I := by
  rw [phaseCapacity, if_pos h]
  exact le_max_right _ _

theorem phaseCapacity_branch (w : State → ℝ) {I : State} {x : ℕ}
    (hm : I.Minimum x) (hl : I.degree x = 1 ∨ I.degree x = 2) :
    (∑ A : {A // A ∈ I.support x}, phaseCapacity w (I.reduce A.val)) ≤ phaseCapacity w I := by
  have hh : ¬ I.HighFrontier := by
    intro hh
    have h3 := hh x hm.1
    rcases hl with hl | hl <;> omega
  rw [phaseCapacity, if_neg hh]
  apply Finset.le_sup' id
  apply Finset.mem_insert.mpr
  right
  exact Finset.mem_image.mpr ⟨x, mem_lowPivots.mpr ⟨hm,hl⟩,rfl⟩

theorem phaseCapacity_potential (w : State → ℝ) : PhasePotential w (phaseCapacity w) :=
  ⟨phaseCapacity_nonneg w, fun _ h => phaseCapacity_high w h,
    fun _ _ hm hl => phaseCapacity_branch w hm hl⟩

/-- The conditioning inequality for the concrete recursively defined phase capacity. -/
theorem conditioning_capacity (w : State → ℝ) {I : State} (t : PhaseTree I)
    (C : Finset Row) (hC : I.IsSelection C) :
    t.restricted w C ≤ phaseCapacity w (I.select C) :=
  conditioning (phaseCapacity_potential w) t C hC

/-- The capacity bounds the absolute mass of any actual phase. -/
theorem phase_mass_le_capacity (w : State → ℝ) {I : State} (t : PhaseTree I) :
    t.restricted w ∅ ≤ phaseCapacity w I := by
  have h := conditioning_capacity w t ∅ ⟨Finset.empty_subset _, by simp⟩
  simpa using h

theorem phaseCapacity_eq_high {w : State → ℝ} {I : State}
    (hw : 0 ≤ w I) (hI : I.HighFrontier) : phaseCapacity w I = w I := by
  rw [phaseCapacity, if_pos hI, max_eq_right hw]

theorem lowPivots_empty_of_zero {I : State} {x : ℕ} (hx : x ∈ I.items)
    (hd : I.degree x = 0) : lowPivots I = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hm,hl⟩ := mem_lowPivots.mp hy
  have hle := hm.2 x hx
  rcases hl with hl | hl <;> omega

theorem phaseCapacity_eq_zero {w : State → ℝ} {I : State} {x : ℕ}
    (hx : x ∈ I.items) (hd : I.degree x = 0) : phaseCapacity w I = 0 := by
  have hh : ¬ I.HighFrontier := by intro hh; have := hh x hx; omega
  rw [phaseCapacity, if_neg hh]
  simp [lowPivots_empty_of_zero hx hd]

theorem lowPivots_nonempty {I : State} (hh : ¬ I.HighFrontier)
    (hz : ∀ x ∈ I.items, I.degree x ≠ 0) : (lowPivots I).Nonempty := by
  have hex : ∃ x ∈ I.items, I.degree x < 3 := by
    simpa only [HighFrontier, not_forall, exists_prop, not_le] using hh
  obtain ⟨y,hy,hd⟩ := hex
  obtain ⟨x,hm⟩ := I.exists_minimum ⟨y,hy⟩
  refine ⟨x,mem_lowPivots.mpr ⟨hm,?_⟩⟩
  have hle := hm.2 y hy
  have hne := hz x hm.1
  omega

theorem phaseCapacity_eq_branch {w : State → ℝ} {I : State}
    (hne : (lowPivots I).Nonempty) :
    ∃ x, I.Minimum x ∧ (I.degree x = 1 ∨ I.degree x = 2) ∧
      phaseCapacity w I = ∑ A : {A // A ∈ I.support x}, phaseCapacity w (I.reduce A.val) := by
  obtain ⟨x,hx,hmax⟩ := (lowPivots I).exists_max_image
    (fun y => ∑ A : {A // A ∈ I.support y}, phaseCapacity w (I.reduce A.val)) hne
  obtain ⟨hm,hl⟩ := mem_lowPivots.mp hx
  refine ⟨x,hm,hl,le_antisymm ?_ (phaseCapacity_branch w hm hl)⟩
  have hh : ¬ I.HighFrontier := by
    intro hh
    have h3 := hh x hm.1
    rcases hl with hl | hl <;> omega
  rw [phaseCapacity, if_neg hh]
  apply Finset.sup'_le
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact Finset.sum_nonneg (fun A _ => phaseCapacity_nonneg w _)
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hmax y hy

/-- The recursively defined capacity is attained by an actual phase. This
identifies it with the maximum in the manuscript, including arbitrary adaptive
ties and repeated occurrences of the same endpoint state. -/
theorem phaseCapacity_attained (w : State → ℝ) (hw : ∀ I, 0 ≤ w I) (I : State) :
    ∃ t : PhaseTree I, t.restricted w ∅ = phaseCapacity w I := by
  classical
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases hh : I.HighFrontier
    · refine ⟨PhaseTree.stop I hh, ?_⟩
      simp [phaseCapacity_eq_high (hw I) hh]
    · by_cases he : ∃ x ∈ I.items, I.degree x = 0
      · obtain ⟨x,hx,hd⟩ := he
        refine ⟨PhaseTree.fail I x hx hd, ?_⟩
        simp [phaseCapacity_eq_zero hx hd]
      · have hz : ∀ x ∈ I.items, I.degree x ≠ 0 := by
          intro x hx hd
          exact he ⟨x,hx,hd⟩
        obtain ⟨x,hm,hl,hcap⟩ := phaseCapacity_eq_branch (w := w) (lowPivots_nonempty hh hz)
        have hex : ∀ A : {A // A ∈ I.support x},
            ∃ t : PhaseTree (I.reduce A.val),
              t.restricted w ∅ = phaseCapacity w (I.reduce A.val) := by
          intro A
          apply ih (I.reduce A.val).rows.card
          · have := reduce_card_lt_of_mem_support A.property
            omega
          · rfl
        choose children hchildren using hex
        refine ⟨PhaseTree.branch I x hm hl children, ?_⟩
        rw [PhaseTree.restricted_branch, hcap]
        apply Finset.sum_congr rfl
        intro A hA
        simpa using hchildren A

/-- A specification independent of the maximum recurrence: capacity is exactly
the greatest frontier mass of all permitted low-degree phase trees. -/
theorem phaseCapacity_isGreatest (w : State → ℝ) (hw : ∀ I, 0 ≤ w I) (I : State) :
    IsGreatest (Set.range fun t : PhaseTree I => t.restricted w ∅) (phaseCapacity w I) := by
  constructor
  · obtain ⟨t,ht⟩ := phaseCapacity_attained w hw I
    exact ⟨t,ht⟩
  · intro z hz
    obtain ⟨t,rfl⟩ := hz
    exact phase_mass_le_capacity w t

/-- Absolute exponential budget of a state. -/
noncomputable def exponentialWeight (a : ℝ) (I : State) : ℝ := a ^ I.rows.card

/-- The normalized maximal frontier weight used in the manuscript. -/
noncomputable def phaseRatio (a : ℝ) (I : State) : ℝ :=
  phaseCapacity (exponentialWeight a) I / a ^ I.rows.card

/-- Conditioning in normalized form. The denominator on the right charges
exactly the number of rows deleted by the prescribed selection. -/
theorem conditioning_normalized {a : ℝ} (ha : 0 < a) {I : State}
    (t : PhaseTree I) (C : Finset Row) (hC : I.IsSelection C) :
    t.restricted (exponentialWeight a) C / a ^ I.rows.card ≤
      phaseRatio a (I.select C) / a ^ (I.rows.card - (I.select C).rows.card) := by
  have h := conditioning_capacity (exponentialWeight a) t C hC
  have hle : (I.select C).rows.card ≤ I.rows.card :=
    Finset.card_le_card (I.reduce_rows_subset (covered C))
  have hp : a ^ I.rows.card = a ^ (I.select C).rows.card *
      a ^ (I.rows.card - (I.select C).rows.card) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ phaseCapacity (exponentialWeight a) (I.select C) / a ^ I.rows.card :=
      div_le_div_of_nonneg_right h (le_of_lt (pow_pos ha _))
    _ = _ := by rw [phaseRatio, div_div, ← hp]

end AlgorithmX
