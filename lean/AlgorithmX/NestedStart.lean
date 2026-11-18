import AlgorithmX.Neighborhood
import AlgorithmX.SmallRows

/-! The first two rows in Eppstein's nested-prefix classification. -/
namespace AlgorithmX.State

/-- At a minimum pivot with its singleton present, a row with one external
neighbor is a two-item row; its second item is present in every nonsingleton
pivot row and in that external neighbor. -/
theorem nested_second_shape {I : State} {x : ℕ} {A : Row}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hm : I.Minimum x)
    (hs : {x} ∈ I.rows) (hA : A ∈ I.support x)
    (hc : (I.neighborhood A).card = I.degree x + 1) :
    ∃ y B, y ≠ x ∧ B ∉ I.support x ∧
      A = {x,y} ∧ I.support y = insert B ((I.support x).erase {x}) ∧
      I.neighborhood A = insert B (I.support x) := by
  obtain ⟨B,hB,hN⟩ := small_neighborhood hA hc
  have hAN : B ∈ I.neighborhood A := by rw [hN]; simp
  obtain ⟨hBr,hmeet⟩ := mem_neighborhood.mp hAN
  obtain ⟨y,hyB,hyA⟩ := Finset.not_disjoint_iff.mp hmeet
  have hxB : x ∉ B := fun h => hB (mem_support.mpr ⟨hBr,h⟩)
  have hyx : y ≠ x := by intro he; subst y; exact hxB hyB
  have hsupp : {x} ∈ I.support x := mem_support.mpr ⟨hs,by simp⟩
  have hdis : Disjoint ({x} : Row) B := by simpa using hxB
  have hsy := small_item_support_of_missing_neighbor hI hm hA hB hN hsupp hdis hyA hyB
  refine ⟨y,B,hyx,hB,?_,hsy,hN⟩
  apply Finset.Subset.antisymm
  · intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    have hsub : I.support z ⊆ insert B ((I.support x).erase {x}) := by
      intro D hD
      have hdn := support_subset_neighborhood (I := I) hz hD
      rw [hN] at hdn
      rcases Finset.mem_insert.mp hdn with he | hp
      · exact Finset.mem_insert.mpr (Or.inl he)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_,hp⟩))
        intro he
        have hzs := (mem_support.mp hD).2
        rw [he] at hzs
        exact hzx (Finset.mem_singleton.mp hzs)
    have hsupport : I.support z = I.support y := by
      rw [hsy]
      apply Finset.eq_of_subset_of_card_le hsub
      have hnB : B ∉ (I.support x).erase {x} := fun h => hB (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnB]
      have heq := Finset.card_erase_add_one hsupp
      have hdeg := hm.2 z ((hI A (mem_support.mp hA).1).2 hz)
      unfold degree at hdeg
      omega
    have hzy := hcols z ((hI A (mem_support.mp hA).1).2 hz)
      y ((hI A (mem_support.mp hA).1).2 hyA) hsupport
    simp [hzy]
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (mem_support.mp hA).2
    · have he : z = y := Finset.mem_singleton.mp hz
      exact he ▸ hyA

/-- Choosing the pivot singleton in the preceding shape forces the external
neighbor of the second row, independently of other forced choices. -/
theorem nested_second_forced {I : State} {x y : ℕ} {B : Row}
    (hI : I.WellFormed) (hs : {x} ∈ I.rows) (hB : B ∉ I.support x)
    (hyx : y ≠ x) (hsy : I.support y = insert B ((I.support x).erase {x})) :
    y ∈ (I.reduce {x}).items ∧ (I.reduce {x}).support y = {B} := by
  have hBy : B ∈ I.support y := by rw [hsy]; simp
  have hBr := (mem_support.mp hBy).1
  have hyB := (mem_support.mp hBy).2
  have hxB : x ∉ B := fun h => hB (mem_support.mpr ⟨hBr,h⟩)
  refine ⟨Finset.mem_sdiff.mpr ⟨(hI B hBr).2 hyB,by simpa using hyx⟩, ?_⟩
  ext D
  constructor
  · intro hD
    obtain ⟨hDr,hyD⟩ := mem_support.mp hD
    obtain ⟨hDr,hdis⟩ := mem_reduce_rows.mp hDr
    have hDy : D ∈ I.support y := mem_support.mpr ⟨hDr,hyD⟩
    rw [hsy] at hDy
    rcases Finset.mem_insert.mp hDy with he | hp
    · simpa using he
    · have hxD := (mem_support.mp (Finset.mem_of_mem_erase hp)).2
      exact False.elim (Finset.disjoint_left.mp hdis hxD (by simp))
  · intro hD
    have he : D = B := Finset.mem_singleton.mp hD
    subst D
    exact mem_support.mpr ⟨mem_reduce_rows.mpr ⟨hBr, by simpa using hxB⟩,hyB⟩

theorem singleton_neighborhood (I : State) (x : ℕ) :
    I.neighborhood {x} = I.support x := by
  ext A
  simp [neighborhood, support]

/-- The second member of the nested prefix is unique. -/
theorem nested_second_unique {I : State} {x : ℕ} {A C : Row}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hm : I.Minimum x)
    (hs : {x} ∈ I.rows) (hA : A ∈ I.support x) (hC : C ∈ I.support x)
    (ha : (I.neighborhood A).card = I.degree x + 1)
    (hc : (I.neighborhood C).card = I.degree x + 1) : A = C := by
  obtain ⟨y,B,hyx,hB,hy,hsy,hN⟩ := nested_second_shape hI hcols hm hs hA ha
  obtain ⟨z,D,hzx,hD,hz,hsz,hNC⟩ := nested_second_shape hI hcols hm hs hC hc
  have hne : C ≠ {x} := by
    intro he
    have hzc : z ∈ C := by rw [hz]; simp
    rw [he] at hzc
    exact hzx (Finset.mem_singleton.mp hzc)
  have hyC : y ∈ C := by
    apply (mem_support.mp (show C ∈ I.support y from ?_)).2
    rw [hsy]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne,hC⟩))
  rw [hz] at hyC
  have hyz : y = z := by simpa [hyx] using hyC
  rw [hy,hz,hyz]

/-- In the second-prefix case the singleton branch removes one extra row by a
specific forced choice, while the second row already removes `k+1` directly. -/
theorem nested_singleton_gains_one {I : State} {x : ℕ} {A : Row}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hm : I.Minimum x)
    (hs : {x} ∈ I.rows) (hA : A ∈ I.support x)
    (hc : (I.neighborhood A).card = I.degree x + 1) :
    ∃ y B, y ∈ (I.reduce {x}).items ∧ (I.reduce {x}).support y = {B} ∧
      ((I.reduce {x}).reduce B).rows.card + (I.degree x + 1) ≤ I.rows.card := by
  obtain ⟨y,B,hyx,hB,hy,hsy,hN⟩ := nested_second_shape hI hcols hm hs hA hc
  obtain ⟨hyI,hforce⟩ := nested_second_forced hI hs hB hyx hsy
  refine ⟨y,B,hyI,hforce,?_⟩
  have hmem : B ∈ (I.reduce {x}).support y := by rw [hforce]; simp
  have hlt := reduce_card_lt_of_mem_support hmem
  have he := reduce_card_add_neighborhood_card I {x}
  rw [singleton_neighborhood] at he
  change (I.reduce {x}).rows.card + I.degree x = I.rows.card at he
  omega

end AlgorithmX.State
