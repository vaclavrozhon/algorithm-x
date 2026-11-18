import AlgorithmX.Covers
import AlgorithmX.Neighborhood

namespace AlgorithmX.State

/-- Change item labels by an injective map. -/
def relabel (I : State) (f : ℕ → ℕ) : State :=
  ⟨I.items.image f, I.rows.image (Finset.image f)⟩

theorem row_image_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Finset.image f) := by
  intro A B he
  ext x
  constructor
  · intro hx
    have hm : f x ∈ B.image f := he ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hm
    exact hf heq ▸ hy
  · intro hx
    have hm : f x ∈ A.image f := he.symm ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hm
    exact hf heq ▸ hy

theorem relabel_rows_card (I : State) {f : ℕ → ℕ} (hf : Function.Injective f) :
    (I.relabel f).rows.card = I.rows.card :=
  Finset.card_image_of_injective _ (row_image_injective hf)

theorem relabel_wellFormed {I : State} (hI : I.WellFormed) (f : ℕ → ℕ) :
    (I.relabel f).WellFormed := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
  exact ⟨(hI B hB).1.image _, Finset.image_subset_image (hI B hB).2⟩

theorem relabel_support (I : State) {f : ℕ → ℕ} (hf : Function.Injective f) (x : ℕ) :
    (I.relabel f).support (f x) = (I.support x).image (Finset.image f) := by
  ext A
  simp only [mem_support, relabel, Finset.mem_image]
  constructor
  · rintro ⟨⟨B,hB,rfl⟩,hx⟩
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    exact ⟨B,⟨hB, hf he ▸ hy⟩,rfl⟩
  · rintro ⟨B,⟨hB,hx⟩,rfl⟩
    exact ⟨⟨B,hB,rfl⟩,Finset.mem_image_of_mem f hx⟩

theorem relabel_distinctColumns {I : State} (hI : I.DistinctColumns)
    {f : ℕ → ℕ} (hf : Function.Injective f) : (I.relabel f).DistinctColumns := by
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  rw [relabel_support I hf u, relabel_support I hf v] at he
  have hi := row_image_injective (row_image_injective hf) he
  exact congrArg f (hI u hu v hv hi)

theorem cover_relabel {I : State} {C : Finset Row} (hC : I.IsCover C)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    (I.relabel f).IsCover (C.image (Finset.image f)) := by
  refine ⟨⟨Finset.image_subset_image hC.1.1, ?_⟩, ?_⟩
  · intro A hA B hB hne
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.disjoint_image hf).mpr
      (hC.1.2 hD hE (fun he => hne (congrArg (Finset.image f) he)))
  · ext y
    simp only [mem_covered, Finset.mem_image, relabel]
    constructor
    · rintro ⟨A,⟨B,hB,rfl⟩,hxy⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hxy
      exact ⟨x, hC.2 ▸ mem_covered.mpr ⟨B,hB,hx⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      rw [← hC.2] at hx
      obtain ⟨B,hB,hx⟩ := mem_covered.mp hx
      exact ⟨B.image f,⟨B,hB,rfl⟩,Finset.mem_image_of_mem f hx⟩

/-- Injective renaming preserves at least all the original covers. -/
theorem covers_card_le_relabel (I : State) {f : ℕ → ℕ} (hf : Function.Injective f) :
    I.covers.card ≤ (I.relabel f).covers.card := by
  have hinj := row_image_injective (row_image_injective hf)
  have hsub : I.covers.image (Finset.image (Finset.image f)) ⊆ (I.relabel f).covers := by
    intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact mem_covers.mpr (cover_relabel (mem_covers.mp hD) hf)
  calc
    I.covers.card = (I.covers.image (Finset.image (Finset.image f))).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (I.relabel f).covers.card := Finset.card_le_card hsub

end AlgorithmX.State
