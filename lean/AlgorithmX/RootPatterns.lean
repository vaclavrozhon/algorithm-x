import AlgorithmX.RootPhases
import AlgorithmX.Capacity

/-! # Conditioning a finite family of patterns across a higher-degree root -/
namespace AlgorithmX
open State

private theorem one_root_row_sum_le {I : State} {x : ℕ} {C : Finset Row}
    (hC : I.IsSelection C) {v : ℝ} (hv : 0 ≤ v) :
    (∑ A : {A // A∈I.support x}, if A.val∈C then v else 0) ≤ v := by
  classical
  by_cases he : ∃ B ∈ C, x ∈ B
  · obtain ⟨B,hB,hxB⟩ := he
    have hBs : B∈I.support x := mem_support.mpr ⟨hC.1 hB,hxB⟩
    let b : {A // A∈I.support x} := ⟨B,hBs⟩
    rw [Finset.sum_eq_single b]
    · simp [b,hB]
    · intro A hA hne
      apply if_neg
      intro hAC
      have hAB : A.val ≠ B := by intro hh; exact hne (Subtype.ext hh)
      have hd := hC.2 hAC hB hAB
      exact Finset.disjoint_left.mp hd (mem_support.mp A.property).2 hxB
    · simp
  · have hn : ∀ A : {A // A∈I.support x}, A.val∉C := by
      intro A hA
      exact he ⟨A.val,hA,(mem_support.mp A.property).2⟩
    simpa only [if_neg (hn _),Finset.sum_const_zero] using hv

/-- A finite cover of actual root-phase frontiers by legal prescribed selections
bounds the actual root capacity. Each pattern is counted only once across root
branches, because its disjoint rows contain at most one row covering the pivot. -/
theorem rootCapacity_le_pattern_sum {a : ℝ} (ha : 0 ≤ a) {I : State} (x : ℕ)
    (P : Finset (Finset Row)) (hlegal : ∀ C∈P, I.IsSelection C)
    (hcover : ∀ A : {A // A∈I.support x}, ∀ t : PhaseTree (I.reduce A.val),
      ∀ p∈t.frontiers, ∃ C∈P, A.val∈C ∧ C ⊆ insert A.val p.1) :
    rootCapacity a I x ≤ ∑ C∈P, phaseCapacity (exponentialWeight a) (I.select C) := by
  classical
  let w := exponentialWeight a
  have hw : ∀ J, 0≤w J := fun J => pow_nonneg ha _
  have hex : ∀ A : {A // A∈I.support x}, ∃ t : PhaseTree (I.reduce A.val),
      t.restricted w ∅ = phaseCapacity w (I.reduce A.val) :=
    fun A => phaseCapacity_attained w hw _
  choose children hchildren using hex
  have hbranch (A : {A // A∈I.support x}) :
      phaseCapacity w (I.reduce A.val) ≤
        ∑ C∈P, if A.val∈C then phaseCapacity w (I.select C) else 0 := by
    let P0 := P.filter (A.val∈·)
    let Q := P0.image (fun C => C.erase A.val)
    have hlegalQ : ∀ D∈Q, (I.reduce A.val).IsSelection D := by
      intro D hD
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨hCP,hAC⟩ := Finset.mem_filter.mp hC
      exact selection_erase_reduced (hlegal C hCP) hAC
    have hcoverQ : ∀ p∈(children A).frontiers, ∃ D∈Q, D⊆p.1 := by
      intro p hp
      obtain ⟨C,hCP,hAC,hCsub⟩ := hcover A (children A) p hp
      exact ⟨C.erase A.val, Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨hCP,hAC⟩,rfl⟩,
        Finset.subset_insert_iff.mp hCsub⟩
    rw [← hchildren A]
    apply ((children A).mass_le_conditioned_sum w hw Q hlegalQ hcoverQ).trans_eq
    change (∑ D∈P0.image (fun C => C.erase A.val), phaseCapacity w ((I.reduce A.val).select D)) = _
    rw [Finset.sum_image]
    · calc
        _ = ∑ C∈P0, phaseCapacity w (I.select C) := by
          apply Finset.sum_congr rfl
          intro C hC
          rw [select_erase_reduced (Finset.mem_filter.mp hC).2]
        _ = _ := Finset.sum_filter _ _
    · intro C hC D hD heq
      have hAC := (Finset.mem_filter.mp hC).2
      have hAD := (Finset.mem_filter.mp hD).2
      have h := congrArg (insert A.val) heq
      simpa only [Finset.insert_erase hAC,Finset.insert_erase hAD] using h
  change (∑ A∈I.support x, phaseCapacity w (I.reduce A)) ≤ _
  rw [← Finset.sum_coe_sort (I.support x) (fun A => phaseCapacity w (I.reduce A))]
  calc
    _ ≤ ∑ A : {A // A∈I.support x},
        ∑ C∈P, if A.val∈C then phaseCapacity w (I.select C) else 0 :=
      Finset.sum_le_sum (fun A _ => hbranch A)
    _ = ∑ C∈P, ∑ A : {A // A∈I.support x},
        if A.val∈C then phaseCapacity w (I.select C) else 0 := Finset.sum_comm
    _ ≤ ∑ C∈P, phaseCapacity w (I.select C) := by
      apply Finset.sum_le_sum
      intro C hC
      exact one_root_row_sum_le (hlegal C hC) (phaseCapacity_nonneg w _)

private theorem toFinset_sum_le_list_sum {α : Type*} [DecidableEq α]
    (l : List α) (f : α → ℝ) (hf : ∀ x, 0≤f x) :
    ∑ x∈l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hx : x∈l.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      linarith [hf x]
    · rw [Finset.sum_insert hx]
      exact add_le_add (le_refl _) ih

/-- List version: duplicate patterns are allowed and only enlarge the bound. -/
theorem rootCapacity_le_pattern_list {a : ℝ} (ha : 0 ≤ a) {I : State} (x : ℕ)
    (P : List (Finset Row)) (hlegal : ∀ C∈P, I.IsSelection C)
    (hcover : ∀ A : {A // A∈I.support x}, ∀ t : PhaseTree (I.reduce A.val),
      ∀ p∈t.frontiers, ∃ C∈P, A.val∈C ∧ C ⊆ insert A.val p.1) :
    rootCapacity a I x ≤ (P.map (fun C => phaseCapacity (exponentialWeight a) (I.select C))).sum := by
  classical
  apply (rootCapacity_le_pattern_sum ha x P.toFinset ?_ ?_).trans
  · exact toFinset_sum_le_list_sum P _ (fun C => phaseCapacity_nonneg _ _)
  · intro C hC
    exact hlegal C (List.mem_toFinset.mp hC)
  · intro A t p hp
    obtain ⟨C,hC,hAC,hsub⟩ := hcover A t p hp
    exact ⟨C,List.mem_toFinset.mpr hC,hAC,hsub⟩

end AlgorithmX
