import AlgorithmX.Covers
import Mathlib.Data.Finset.Prod

namespace AlgorithmX.State

def sumState (I J : State) : State := ⟨I.items ∪ J.items, I.rows ∪ J.rows⟩

theorem disjoint_rows_of_disjoint_items {I J : State}
    (hI : I.WellFormed) (hJ : J.WellFormed) (hd : Disjoint I.items J.items) :
    Disjoint I.rows J.rows := by
  apply Finset.disjoint_left.mpr
  intro A hA hB
  obtain ⟨x,hx⟩ := (hI A hA).1
  exact Finset.disjoint_left.mp hd ((hI A hA).2 hx) ((hJ A hB).2 hx)

theorem disjoint_available_rows {I J : State}
    (hI : I.WellFormed) (hJ : J.WellFormed) (hd : Disjoint I.items J.items)
    {A B : Row} (hA : A ∈ I.rows) (hB : B ∈ J.rows) : Disjoint A B :=
  hd.mono (hI A hA).2 (hJ B hB).2

theorem sumState_wellFormed {I J : State}
    (hI : I.WellFormed) (hJ : J.WellFormed) : (sumState I J).WellFormed := by
  intro A hA
  rcases Finset.mem_union.mp hA with hA | hA
  · exact ⟨(hI A hA).1, (hI A hA).2.trans Finset.subset_union_left⟩
  · exact ⟨(hJ A hA).1, (hJ A hA).2.trans Finset.subset_union_right⟩

theorem sumState_rows_card {I J : State}
    (hI : I.WellFormed) (hJ : J.WellFormed) (hd : Disjoint I.items J.items) :
    (sumState I J).rows.card = I.rows.card + J.rows.card :=
  Finset.card_union_of_disjoint (disjoint_rows_of_disjoint_items hI hJ hd)

theorem cover_union {I J : State} (hI : I.WellFormed) (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) {C D : Finset Row}
    (hC : I.IsCover C) (hD : J.IsCover D) : (sumState I J).IsCover (C ∪ D) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Finset.union_subset_union hC.1.1 hD.1.1
  · intro A hA B hB hne
    rcases Finset.mem_union.mp hA with hA | hA <;>
      rcases Finset.mem_union.mp hB with hB | hB
    · exact hC.1.2 hA hB hne
    · exact disjoint_available_rows hI hJ hd (hC.1.1 hA) (hD.1.1 hB)
    · exact (disjoint_available_rows hI hJ hd (hC.1.1 hB) (hD.1.1 hA)).symm
    · exact hD.1.2 hA hB hne
  · change covered (C ∪ D) = I.items ∪ J.items
    rw [← hC.2, ← hD.2]
    ext x
    simp only [mem_covered, Finset.mem_union]
    aesop

private theorem union_injective_separated {R S : Finset Row}
    (hd : Disjoint R S) {C D E F : Finset Row}
    (hC : C ⊆ R) (hD : D ⊆ S) (hE : E ⊆ R) (hF : F ⊆ S)
    (he : C ∪ D = E ∪ F) : C = E ∧ D = F := by
  have hleft : ∀ {A}, A ∈ C ↔ A ∈ E := by
    intro A
    constructor
    · intro hA
      have hm : A ∈ E ∪ F := he ▸ Finset.mem_union_left D hA
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hm
      · exact False.elim (Finset.disjoint_left.mp hd (hC hA) (hF hm))
    · intro hA
      have hm : A ∈ C ∪ D := he.symm ▸ Finset.mem_union_left F hA
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hm
      · exact False.elim (Finset.disjoint_left.mp hd (hE hA) (hD hm))
  have hright : ∀ {A}, A ∈ D ↔ A ∈ F := by
    intro A
    constructor
    · intro hA
      have hm : A ∈ E ∪ F := he ▸ Finset.mem_union_right C hA
      rcases Finset.mem_union.mp hm with hm | hm
      · exact False.elim (Finset.disjoint_left.mp hd (hE hm) (hD hA))
      · exact hm
    · intro hA
      have hm : A ∈ C ∪ D := he.symm ▸ Finset.mem_union_right E hA
      rcases Finset.mem_union.mp hm with hm | hm
      · exact False.elim (Finset.disjoint_left.mp hd (hC hm) (hF hA))
      · exact hm
  exact ⟨Finset.ext (fun _ => hleft),Finset.ext (fun _ => hright)⟩

/-- Independent components give at least the product of their cover counts. -/
theorem covers_card_mul_le {I J : State}
    (hI : I.WellFormed) (hJ : J.WellFormed) (hd : Disjoint I.items J.items) :
    I.covers.card * J.covers.card ≤ (sumState I J).covers.card := by
  let P := I.covers ×ˢ J.covers
  let f : Finset Row × Finset Row → Finset Row := fun p => p.1 ∪ p.2
  have hinj : Set.InjOn f P := by
    rintro ⟨C,D⟩ hCD ⟨E,F⟩ hEF he
    obtain ⟨hC,hD⟩ := Finset.mem_product.mp hCD
    obtain ⟨hE,hF⟩ := Finset.mem_product.mp hEF
    have h := union_injective_separated (disjoint_rows_of_disjoint_items hI hJ hd)
      (mem_covers.mp hC).1.1 (mem_covers.mp hD).1.1
      (mem_covers.mp hE).1.1 (mem_covers.mp hF).1.1 he
    exact Prod.ext h.1 h.2
  have hsub : P.image f ⊆ (sumState I J).covers := by
    intro C hC
    obtain ⟨⟨D,E⟩,hp,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hD,hE⟩ := Finset.mem_product.mp hp
    exact mem_covers.mpr (cover_union hI hJ hd (mem_covers.mp hD) (mem_covers.mp hE))
  calc
    I.covers.card * J.covers.card = P.card := (Finset.card_product _ _).symm
    _ = (P.image f).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (sumState I J).covers.card := Finset.card_le_card hsub

end AlgorithmX.State
