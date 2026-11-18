import AlgorithmX.DisjointUnion
import AlgorithmX.Relabel
import AlgorithmX.Maximum

namespace AlgorithmX.State

theorem sumState_support_left {I J : State} (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) {x : ℕ} (hx : x ∈ I.items) :
    (sumState I J).support x = I.support x := by
  ext A
  simp only [mem_support, sumState, Finset.mem_union]
  constructor
  · rintro ⟨hA,hxA⟩
    rcases hA with hA | hA
    · exact ⟨hA,hxA⟩
    · exact False.elim (Finset.disjoint_left.mp hd hx ((hJ A hA).2 hxA))
  · rintro ⟨hA,hxA⟩
    exact ⟨Or.inl hA,hxA⟩

theorem sumState_comm (I J : State) : sumState I J = sumState J I := by
  simp only [sumState, Finset.union_comm]

theorem sumState_support_right {I J : State} (hI : I.WellFormed)
    (hd : Disjoint I.items J.items) {x : ℕ} (hx : x ∈ J.items) :
    (sumState I J).support x = J.support x := by
  rw [sumState_comm]
  exact sumState_support_left hI hd.symm hx

theorem sumState_noEmpty {I J : State} (hI : I.WellFormed) (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) (hNI : I.NoEmptyColumn) (hNJ : J.NoEmptyColumn) :
    (sumState I J).NoEmptyColumn := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · simpa [degree, sumState_support_left hJ hd hx] using hNI x hx
  · simpa [degree, sumState_support_right hI hd hx] using hNJ x hx

theorem sumState_distinctColumns {I J : State}
    (hI : I.WellFormed) (hJ : J.WellFormed) (hd : Disjoint I.items J.items)
    (hCI : I.DistinctColumns) (hCJ : J.DistinctColumns)
    (hNI : I.NoEmptyColumn) (hNJ : J.NoEmptyColumn) :
    (sumState I J).DistinctColumns := by
  have cross : ∀ x ∈ I.items, ∀ y ∈ J.items,
      (sumState I J).support x ≠ (sumState I J).support y := by
    intro x hx y hy he
    rw [sumState_support_left hJ hd hx, sumState_support_right hI hd hy] at he
    have hne : (I.support x).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (hNI x hx))
    obtain ⟨A,hA⟩ := hne
    have hB := he ▸ hA
    exact Finset.disjoint_left.mp (disjoint_rows_of_disjoint_items hI hJ hd)
      (mem_support.mp hA).1 (mem_support.mp hB).1
  intro x hx y hy he
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · rw [sumState_support_left hJ hd hx, sumState_support_left hJ hd hy] at he
    exact hCI x hx y hy he
  · exact False.elim (cross x hx y hy he)
  · exact False.elim (cross y hy x hx he.symm)
  · rw [sumState_support_right hI hd hx, sumState_support_right hI hd hy] at he
    exact hCJ x hx y hy he

theorem relabel_noEmpty {I : State} (hI : I.NoEmptyColumn)
    {f : ℕ → ℕ} (hf : Function.Injective f) : (I.relabel f).NoEmptyColumn := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  unfold degree
  rw [relabel_support I hf y, Finset.card_image_of_injective _ (row_image_injective hf)]
  exact hI y hy

end AlgorithmX.State
