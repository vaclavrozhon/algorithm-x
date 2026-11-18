import AlgorithmX.Phase

/-! # Conditioning actual low-degree phase frontiers

The potential is any nonnegative supersolution of the legal phase recurrences.
The theorem does not assume the conditioning inequality. In particular, a
maximal absolute phase capacity can instantiate this interface.
-/
namespace AlgorithmX
open State

/-- The ordinary, unconditioned phase recurrence inequalities. -/
structure PhasePotential (w V : State → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ V I
  high : ∀ I, I.HighFrontier → w I ≤ V I
  branch : ∀ I x, I.Minimum x → (I.degree x = 1 ∨ I.degree x = 2) →
    (∑ A : {A // A ∈ I.support x}, V (I.reduce A.val)) ≤ V I

namespace PhasePotential

theorem forced_le {w V : State → ℝ} (hV : PhasePotential w V)
    {I : State} {x : ℕ} {B : Row} (hx : x ∈ I.items)
    (hempty : ∀ y ∈ I.items, I.degree y ≠ 0)
    (hB : I.support x = {B}) : V (I.reduce B) ≤ V I := by
  have hd : I.degree x = 1 := by simp [degree,hB]
  have hm : I.Minimum x := ⟨hx, by intro y hy; have := hempty y hy; omega⟩
  have h := hV.branch I x hm (Or.inl hd)
  rw [Finset.sum_coe_sort (I.support x) (fun A => V (I.reduce A)), hB, Finset.sum_singleton] at h
  exact h

end PhasePotential

private theorem sum_subtype_restrict (s t : Finset Row) (h : t ⊆ s) (f : Row → ℝ) :
    (∑ A : {A // A ∈ s}, if A.val ∈ t then f A.val else 0) =
      ∑ A : {A // A ∈ t}, f A.val := by
  classical
  rw [Finset.sum_coe_sort s (fun A => if A ∈ t then f A else 0),
    Finset.sum_coe_sort t f]
  rw [← Finset.sum_subset h (by intro A hA hAt; simp [hAt])]
  apply Finset.sum_congr rfl
  intro A hA
  simp [hA]

/-- Prescribing disjoint rows before a phase can only increase the budget
available to the original frontier paths containing those prescribed rows.
The frontier list retains every actual tree occurrence. -/
theorem conditioning {w V : State → ℝ} (hV : PhasePotential w V)
    {I : State} (t : PhaseTree I) (C : Finset Row) (hC : I.IsSelection C) :
    t.restricted w C ≤ V (I.select C) := by
  classical
  generalize hn : I.rows.card + (I.select C).rows.card = n
  induction n using Nat.strong_induction_on generalizing I C with
  | h n ih =>
    cases t with
    | stop I hh =>
      by_cases hc : C = ∅
      · subst C
        simpa using hV.high I hh
      · simpa [hc] using hV.nonneg (I.select C)
    | fail I x hx hd =>
      simpa using hV.nonneg (I.select C)
    | branch I x hm hl children =>
      let t := PhaseTree.branch I x hm hl children
      change t.restricted w C ≤ V (I.select C)
      by_cases he : ∃ y ∈ (I.select C).items, (I.select C).degree y = 0
      · obtain ⟨y,hy,hd⟩ := he
        rw [t.restricted_zero_of_empty_column w C hy hd]
        exact hV.nonneg _
      have hnozero : ∀ y ∈ (I.select C).items, (I.select C).degree y ≠ 0 := by
        intro y hy hd
        exact he ⟨y,hy,hd⟩
      by_cases hf : ∃ y ∈ (I.select C).items, (I.select C).degree y = 1
      · obtain ⟨y,hy,hd⟩ := hf
        obtain ⟨B,hB⟩ := Finset.card_eq_one.mp hd
        have hBs : B ∈ (I.select C).support y := by rw [hB]; simp
        have hBC := selection_insert_available hC (mem_support.mp hBs).1
        rw [t.restricted_insert_forced w C hy hB]
        have hlt : I.rows.card + (I.select (insert B C)).rows.card < n := by
          rw [select_insert_comm]
          have hh := reduce_card_lt_of_mem_support hBs
          omega
        have hb := ih _ hlt t (insert B C) hBC rfl
        rw [select_insert_comm] at hb
        exact hb.trans (hV.forced_le hy hnozero hB)
      have htwo : ∀ y ∈ (I.select C).items, 2 ≤ (I.select C).degree y := by
        intro y hy
        have h0 := hnozero y hy
        have h1 : (I.select C).degree y ≠ 1 := by intro hh; exact hf ⟨y,hy,hh⟩
        omega
      by_cases hxc : x ∈ covered C
      · obtain ⟨B,hBC,hxB⟩ := mem_covered.mp hxc
        have hBs : B ∈ I.support x := mem_support.mpr ⟨hC.1 hBC,hxB⟩
        let b : {A // A ∈ I.support x} := ⟨B,hBs⟩
        rw [show t = PhaseTree.branch I x hm hl children from rfl,
          PhaseTree.restricted_branch]
        rw [Finset.sum_eq_single b]
        · have hsel := selection_erase_reduced hC hBC
          have hlt : (I.reduce B).rows.card +
              ((I.reduce B).select (C.erase B)).rows.card < n := by
            rw [select_erase_reduced hBC]
            have hh := reduce_card_lt_of_mem_support hBs
            omega
          have hb := ih _ hlt (children b) (C.erase B) hsel rfl
          simpa only [b, select_erase_reduced hBC] using hb
        · intro a ha hne
          apply (children a).restricted_zero_of_not_subset
          intro hsub
          have hBA : B ≠ a.val := by
            intro heq
            apply hne
            exact Subtype.ext heq.symm
          have hmB := hsub (Finset.mem_erase.mpr ⟨hBA,hBC⟩)
          have hdis := (mem_reduce_rows.mp hmB).2
          exact Finset.disjoint_left.mp hdis hxB (mem_support.mp a.property).2
        · simp
      · have hxG : x ∈ (I.select C).items := Finset.mem_sdiff.mpr ⟨hm.1,hxc⟩
        have hdG : (I.select C).degree x = 2 := by
          have hle := I.degree_reduce_le (covered C) x
          change (I.select C).degree x ≤ I.degree x at hle
          have hlo := htwo x hxG
          rcases hl with hl | hl <;> omega
        have hmG : (I.select C).Minimum x := ⟨hxG, by intro y hy; rw [hdG]; exact htwo y hy⟩
        rw [show t = PhaseTree.branch I x hm hl children from rfl,
          PhaseTree.restricted_branch]
        calc
          (∑ A, (children A).restricted w (C.erase A.val)) ≤
              ∑ A : {A // A ∈ I.support x},
                if A.val ∈ (I.select C).support x then V ((I.select C).reduce A.val) else 0 := by
            apply Finset.sum_le_sum
            intro A hA
            have hAC : A.val ∉ C := by
              intro ha
              exact hxc (mem_covered.mpr ⟨A.val,ha,(mem_support.mp A.property).2⟩)
            rw [Finset.erase_eq_of_notMem hAC]
            by_cases hs : A.val ∈ (I.select C).support x
            · rw [if_pos hs]
              have hsub : C ⊆ (I.reduce A.val).rows :=
                (prescription_available_iff hC.1 (mem_support.mp A.property).1).mpr
                  (mem_support.mp hs).1
              have hsel : (I.reduce A.val).IsSelection C := ⟨hsub,hC.2⟩
              have hlt : (I.reduce A.val).rows.card +
                  ((I.reduce A.val).select C).rows.card < n := by
                rw [select_reduce_comm]
                have h1 := reduce_card_lt_of_mem_support A.property
                have h2 := reduce_card_lt_of_mem_support hs
                omega
              have hb := ih _ hlt (children A) C hsel rfl
              simpa only [select_reduce_comm] using hb
            · rw [if_neg hs]
              have hsub : ¬ C ⊆ (I.reduce A.val).rows := by
                intro hc
                apply hs
                exact mem_support.mpr
                  ⟨(prescription_available_iff hC.1 (mem_support.mp A.property).1).mp hc,
                    (mem_support.mp A.property).2⟩
              rw [(children A).restricted_zero_of_not_subset w C hsub]
          _ = ∑ A : {A // A ∈ (I.select C).support x}, V ((I.select C).reduce A.val) :=
            sum_subtype_restrict (I.support x) ((I.select C).support x)
              (I.support_reduce_subset (covered C) x) (fun A => V ((I.select C).reduce A))
          _ ≤ V (I.select C) := hV.branch _ _ hmG (Or.inr hdG)

end AlgorithmX
