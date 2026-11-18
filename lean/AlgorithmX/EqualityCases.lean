import AlgorithmX.CoverCounting
import AlgorithmX.CoverProduct
import AlgorithmX.FourCycleComponent

/-! Equality holds exactly for disjoint four-cycles, after equal columns are
identified. The quotient relation records the actual column identifications. -/
namespace AlgorithmX
open State

theorem fourCycle_relabel_covers {f : ℕ → ℕ} (hf : Function.Injective f) :
    (fourCycle.relabel f).covers.card = 7 := by
  have hlo := covers_card_le_relabel fourCycle hf
  rw [fourCycle_covers] at hlo
  have hhi := covers_bound (relabel_wellFormed fourCycle_wellFormed f)
  rw [relabel_rows_card fourCycle hf,fourCycle_rows,Constants.alpha_pow_eight] at hhi
  exact Nat.le_antisymm (by exact_mod_cast hhi) hlo

inductive SquareUnion : State → Prop
  | empty : SquareUnion ⟨∅,∅⟩
  | add (f : ℕ → ℕ) (hf : Function.Injective f) (J : State)
      (hd : Disjoint (fourCycle.relabel f).items J.items) (hJ : SquareUnion J) :
      SquareUnion (sumState (fourCycle.relabel f) J)

theorem SquareUnion.wellFormed {I : State} (h : SquareUnion I) : I.WellFormed := by
  induction h with
  | empty => intro A hA; simp at hA
  | add f hf J hd hJ ih => exact sumState_wellFormed (relabel_wellFormed fourCycle_wellFormed f) ih

theorem SquareUnion.sharp {I : State} (h : SquareUnion I) :
    (I.covers.card : ℝ) = Constants.alpha ^ I.rows.card := by
  induction h with
  | empty =>
    have hc : (State.mk ∅ ∅).covers.card = 1 := by decide
    simp only [hc,Finset.card_empty,pow_zero,Nat.cast_one]
  | add f hf J hd hJ ih =>
    have hw := relabel_wellFormed fourCycle_wellFormed f
    rw [covers_card_sumState hw hJ.wellFormed hd,sumState_rows_card hw hJ.wellFormed hd,
      fourCycle_relabel_covers hf,relabel_rows_card fourCycle hf,fourCycle_rows,
      Nat.cast_mul,Nat.cast_ofNat,ih,pow_add,Constants.alpha_pow_eight]

theorem covers_equality_distinct {I : State} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (heq : (I.covers.card : ℝ) = Constants.alpha ^ I.rows.card) : SquareUnion I := by
  classical
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases he : I.items = ∅
    · have hr := rows_empty_of_items_empty hI he
      have hi : I = ⟨∅,∅⟩ := by ext <;> simp [he,hr]
      rw [hi]
      exact SquareUnion.empty
    obtain ⟨x,hm⟩ := I.exists_minimum (Finset.nonempty_iff_ne_empty.mpr he)
    rcases pivot_strict_or_four Constants.alpha_gt_one.le Constants.alpha_pow_eight hI hcols hm with hs | ⟨hh,F,hfour⟩
    · have hb := covers_le_rootCapacity hI hm
      rw [heq] at hb
      have hs' := (div_lt_iff₀ (pow_pos Constants.alpha_pos I.rows.card)).mp hs
      have hsmall := mul_lt_mul_of_pos_right Constants.rho_lt_one (pow_pos Constants.alpha_pos I.rows.card)
      linarith
    · have hout : F.outside.WellFormed := I.reduce_wellFormed hI F.region.items
      have hdecomp := F.decomposition hI
      obtain ⟨hcert,hprofile,hsize⟩ := F.four_profile hfour
      have hcount := sumState_rows_card F.region_wellFormed hout F.disjoint_outside
      rw [←hdecomp,hsize] at hcount
      obtain ⟨b,c,hbc⟩ := List.length_eq_two.mp hfour
      obtain ⟨f,hf,hr⟩ := cycle_four_relabel (show [F.v,b,c,F.z].Nodup by simpa [hbc] using F.nodup)
      have hregion : F.region = fourCycle.relabel f := by simpa [RegularCycleFrame.region,hbc] using hr
      have houtcols : F.outside.DistinctColumns := by
        intro y hy z hz hsupports
        apply hcols y (Finset.mem_sdiff.mp hy).1 z (Finset.mem_sdiff.mp hz).1
        have hsy := sumState_support_right F.region_wellFormed F.disjoint_outside hy
        have hsz := sumState_support_right F.region_wellFormed F.disjoint_outside hz
        rw [←hdecomp] at hsy hsz
        exact hsy.trans (hsupports.trans hsz.symm)
      have hprod := covers_card_sumState F.region_wellFormed hout F.disjoint_outside
      rw [←hdecomp,hregion,fourCycle_relabel_covers hf] at hprod
      have houtEq : (F.outside.covers.card : ℝ) = Constants.alpha ^ F.outside.rows.card := by
        have hprodR : (I.covers.card : ℝ) = 7 * (F.outside.covers.card : ℝ) := by exact_mod_cast hprod
        rw [hcount,pow_add,Constants.alpha_pow_eight] at heq
        nlinarith
      have hu := ih F.outside.rows.card (by omega) hout houtcols houtEq rfl
      rw [hdecomp,hregion]
      exact SquareUnion.add f hf F.outside (by simpa only [hregion] using F.disjoint_outside) hu

/-- A sequence of genuine duplicate-column identifications. -/
inductive ColumnQuotient : State → State → Prop
  | refl (I : State) : ColumnQuotient I I
  | erase {I J : State} {x y : ℕ} (hxy : x ≠ y) (hd : I.Duplicate x y)
      (hnext : ColumnQuotient (I.eraseItem y) J) : ColumnQuotient I J

theorem ColumnQuotient.preserves {I J : State} (h : ColumnQuotient I J) (hI : I.WellFormed) :
    J.WellFormed ∧ J.rows.card = I.rows.card ∧ J.covers.card = I.covers.card := by
  induction h with
  | refl I => exact ⟨hI,rfl,rfl⟩
  | @erase I J x y hxy hd hnext ih =>
    obtain ⟨hJ,hrows,hcovers⟩ := ih (eraseItem_wellFormed hxy hd hI)
    exact ⟨hJ,hrows.trans (eraseItem_card hxy hd),hcovers.trans (covers_card_eraseItem hI hxy hd)⟩

theorem exists_column_quotient (I : State) :
    ∃ J, ColumnQuotient I J ∧ J.DistinctColumns := by
  classical
  generalize hn : I.items.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases hc : I.DistinctColumns
    · exact ⟨I,ColumnQuotient.refl I,hc⟩
    simp only [DistinctColumns,not_forall] at hc
    obtain ⟨x,hx,y,hy,hs,hxy⟩ := hc
    have hd : I.Duplicate x y := ⟨iff_of_true hx hy,hs⟩
    have hlt : (I.eraseItem y).items.card < n := by
      rw [←hn]
      exact Finset.card_erase_lt_of_mem hy
    obtain ⟨J,hJ,hcols⟩ := ih _ hlt (I := I.eraseItem y) rfl
    exact ⟨J,ColumnQuotient.erase hxy hd hJ,hcols⟩

/-- The complete equality characterization, including duplicate input columns. -/
theorem covers_equality_iff {I : State} (hI : I.WellFormed) :
    (I.covers.card : ℝ) = Constants.alpha ^ I.rows.card ↔
      ∃ J, ColumnQuotient I J ∧ SquareUnion J := by
  constructor
  · intro he
    obtain ⟨J,hq,hcols⟩ := exists_column_quotient I
    obtain ⟨hJ,hr,hc⟩ := hq.preserves hI
    exact ⟨J,hq,covers_equality_distinct hJ hcols (by simpa only [hc,hr] using he)⟩
  · rintro ⟨J,hq,hs⟩
    obtain ⟨hJ,hr,hc⟩ := hq.preserves hI
    simpa only [hc,hr] using hs.sharp

end AlgorithmX
