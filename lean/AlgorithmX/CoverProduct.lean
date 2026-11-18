import AlgorithmX.SharpCovers
import AlgorithmX.Components

namespace AlgorithmX
open State
namespace State

theorem cover_project_left {I J : State} (hI : I.WellFormed) (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) {C : Finset Row} (hC : (sumState I J).IsCover C) :
    I.IsCover (C ∩ I.rows) := by
  apply region_projection_cover hI (I := sumState I J) Finset.subset_union_left ?_ hC.1 ?_
  · intro A hA ht
    rcases Finset.mem_union.mp hA with hA | hA
    · exact hA
    · obtain ⟨x,hx,hxA⟩ := ht
      exact (Finset.disjoint_left.mp hd hx ((hJ A hA).2 hxA)).elim
  · rw [hC.2]
    exact Finset.subset_union_left

theorem covers_card_sumState {I J : State} (hI : I.WellFormed) (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) :
    (sumState I J).covers.card = I.covers.card * J.covers.card := by
  classical
  apply Nat.le_antisymm ?_ (covers_card_mul_le hI hJ hd)
  let f := fun C : Finset Row => (C ∩ I.rows,C ∩ J.rows)
  have hunion (C : Finset Row) (hC : C ∈ (sumState I J).covers) :
      (C ∩ I.rows) ∪ (C ∩ J.rows) = C := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    · intro A hA
      rcases Finset.mem_union.mp ((mem_covers.mp hC).1.1 hA) with hi | hj
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hA,hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hA,hj⟩)
  have hinj : Set.InjOn f (sumState I J).covers := by
    intro C hC D hD he
    have hh := congrArg (fun p : Finset Row × Finset Row => p.1 ∪ p.2) he
    simpa only [f,hunion C hC,hunion D hD] using hh
  have hsub : (sumState I J).covers.image f ⊆ I.covers ×ˢ J.covers := by
    intro p hp
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_product.mpr
    refine ⟨mem_covers.mpr (cover_project_left hI hJ hd (mem_covers.mp hC)),?_⟩
    have hc : (sumState J I).IsCover C := by
      simpa only [sumState_comm J I] using mem_covers.mp hC
    exact mem_covers.mpr (cover_project_left hJ hI hd.symm hc)
  calc
    _ = ((sumState I J).covers.image f).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (I.covers ×ˢ J.covers).card := Finset.card_le_card hsub
    _ = _ := Finset.card_product _ _

theorem highFrontier_sumState {I J : State} (hI : I.WellFormed) (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) (hi : I.HighFrontier) (hj : J.HighFrontier) :
    (sumState I J).HighFrontier := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · simpa only [degree,sumState_support_left hJ hd hx] using hi x hx
  · simpa only [degree,sumState_support_right hI hd hx] using hj x hx

end State
end AlgorithmX
