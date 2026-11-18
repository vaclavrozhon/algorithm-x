import AlgorithmX.SearchTree
import AlgorithmX.Neighborhood
import AlgorithmX.Capacity
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases

/-! Identifying equal columns by deleting one item label. -/
namespace AlgorithmX
namespace State

/-- Delete an item from the universe and from every row. The hypotheses below
ensure that rows remain distinct and nonempty. -/
def eraseItem (I : State) (y : ℕ) : State :=
  ⟨I.items.erase y, I.rows.image (fun A => A.erase y)⟩

/-- Equal column supports, including agreement about whether the columns still
belong to the uncovered universe. This condition persists after reduction. -/
def Duplicate (I : State) (x y : ℕ) : Prop :=
  (x ∈ I.items ↔ y ∈ I.items) ∧ I.support x = I.support y

theorem duplicate_mem_iff {I : State} {x y : ℕ} (hd : I.Duplicate x y)
    {A : Row} (hA : A ∈ I.rows) : x ∈ A ↔ y ∈ A := by
  constructor
  · intro hx
    have h := mem_support.mpr ⟨hA,hx⟩
    rw [hd.2] at h
    exact (mem_support.mp h).2
  · intro hy
    have h := mem_support.mpr ⟨hA,hy⟩
    rw [← hd.2] at h
    exact (mem_support.mp h).2

theorem eraseItem_rows_injective {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) :
    Set.InjOn (fun A : Row => A.erase y) I.rows := by
  intro A hA B hB heq
  change A.erase y = B.erase y at heq
  apply Finset.ext
  intro z
  by_cases hz : z = y
  · subst z
    have hx : x ∈ A.erase y ↔ x ∈ B.erase y := by rw [heq]
    simpa [Finset.mem_erase, hxy, duplicate_mem_iff hd hA, duplicate_mem_iff hd hB] using hx
  · have hz' : z ∈ A.erase y ↔ z ∈ B.erase y := by rw [heq]
    simpa [hz] using hz'

theorem eraseItem_card {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) :
    (I.eraseItem y).rows.card = I.rows.card := by
  exact Finset.card_image_of_injOn (eraseItem_rows_injective hxy hd)

theorem eraseItem_row_nonempty {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (hI : I.WellFormed)
    {A : Row} (hA : A ∈ I.rows) : (A.erase y).Nonempty := by
  obtain ⟨z,hz⟩ := (hI A hA).1
  by_cases hzy : z = y
  · subst z
    exact ⟨x, Finset.mem_erase.mpr ⟨hxy,(duplicate_mem_iff hd hA).mpr hz⟩⟩
  · exact ⟨z, Finset.mem_erase.mpr ⟨hzy,hz⟩⟩

theorem eraseItem_wellFormed {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (hI : I.WellFormed) :
    (I.eraseItem y).WellFormed := by
  intro B hB
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
  refine ⟨eraseItem_row_nonempty hxy hd hI hA, ?_⟩
  intro z hz
  obtain ⟨hzy,hz⟩ := Finset.mem_erase.mp hz
  exact Finset.mem_erase.mpr ⟨hzy,(hI A hA).2 hz⟩

theorem eraseItem_support {I : State} {y z : ℕ} (hzy : z ≠ y) :
    (I.eraseItem y).support z = (I.support z).image (fun A => A.erase y) := by
  ext B
  simp only [mem_support, eraseItem, Finset.mem_image]
  constructor
  · rintro ⟨⟨A,hA,rfl⟩,hz⟩
    exact ⟨A,⟨hA,(Finset.mem_erase.mp hz).2⟩,rfl⟩
  · rintro ⟨A,⟨hA,hz⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,Finset.mem_erase.mpr ⟨hzy,hz⟩⟩

theorem eraseItem_degree {I : State} {x y z : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (hzy : z ≠ y) :
    (I.eraseItem y).degree z = I.degree z := by
  unfold degree
  rw [eraseItem_support hzy]
  apply Finset.card_image_of_injOn
  exact (eraseItem_rows_injective hxy hd).mono (by
    intro A hA
    exact (mem_support.mp hA).1)

theorem duplicate_reduce {I : State} {x y : ℕ} (hd : I.Duplicate x y)
    {A : Row} (hA : A ∈ I.rows) : (I.reduce A).Duplicate x y := by
  constructor
  · simp only [reduce_items, Finset.mem_sdiff, hd.1, duplicate_mem_iff hd hA]
  · ext B
    simp only [mem_support, mem_reduce_rows]
    constructor
    · rintro ⟨⟨hB,hBA⟩,hx⟩
      exact ⟨⟨hB,hBA⟩,(duplicate_mem_iff hd hB).mp hx⟩
    · rintro ⟨⟨hB,hBA⟩,hy⟩
      exact ⟨⟨hB,hBA⟩,(duplicate_mem_iff hd hB).mpr hy⟩

theorem duplicate_erase_disjoint {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y)
    {A B : Row} (hA : A ∈ I.rows) (hB : B ∈ I.rows) :
    Disjoint (B.erase y) (A.erase y) ↔ Disjoint B A := by
  constructor
  · intro he
    apply Finset.disjoint_left.mpr
    intro z hzB hzA
    by_cases hzy : z = y
    · subst z
      exact Finset.disjoint_left.mp he
        (Finset.mem_erase.mpr ⟨hxy,(duplicate_mem_iff hd hB).mpr hzB⟩)
        (Finset.mem_erase.mpr ⟨hxy,(duplicate_mem_iff hd hA).mpr hzA⟩)
    · exact Finset.disjoint_left.mp he
        (Finset.mem_erase.mpr ⟨hzy,hzB⟩) (Finset.mem_erase.mpr ⟨hzy,hzA⟩)
  · intro he
    apply Finset.disjoint_left.mpr
    intro z hzB hzA
    exact Finset.disjoint_left.mp he (Finset.mem_erase.mp hzB).2 (Finset.mem_erase.mp hzA).2

theorem eraseItem_reduce {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) {A : Row} (hA : A ∈ I.rows) :
    (I.eraseItem y).reduce (A.erase y) = (I.reduce A).eraseItem y := by
  apply State.ext
  · ext z
    simp only [eraseItem, reduce, Finset.mem_sdiff, Finset.mem_erase]
    tauto
  · ext B
    simp only [reduce, eraseItem, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨C,hC,rfl⟩,hdC⟩
      exact ⟨C,⟨hC,(duplicate_erase_disjoint hxy hd hA hC).mp hdC⟩,rfl⟩
    · rintro ⟨C,⟨hC,hdC⟩,rfl⟩
      exact ⟨⟨C,hC,rfl⟩,(duplicate_erase_disjoint hxy hd hA hC).mpr hdC⟩

theorem eraseItem_minimum {I : State} {x y z : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (hzy : z ≠ y)
    (hz : I.Minimum z) : (I.eraseItem y).Minimum z := by
  refine ⟨Finset.mem_erase.mpr ⟨hzy,hz.1⟩,?_⟩
  intro w hw
  obtain ⟨hwy,hw⟩ := Finset.mem_erase.mp hw
  rw [eraseItem_degree hxy hd hzy, eraseItem_degree hxy hd hwy]
  exact hz.2 w hw

theorem duplicate_minimum_swap {I : State} {x y : ℕ}
    (hd : I.Duplicate x y) (hy : I.Minimum y) : I.Minimum x := by
  refine ⟨hd.1.mpr hy.1,?_⟩
  intro z hz
  have he : I.degree x = I.degree y := congrArg Finset.card hd.2
  rw [he]
  exact hy.2 z hz

/-- The pivot deleting y is represented by x in the quotient. -/
def quotientPivot (x y z : ℕ) : ℕ := if z = y then x else z

theorem eraseItem_minimum_map {I : State} {x y z : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (hz : I.Minimum z) :
    (I.eraseItem y).Minimum (quotientPivot x y z) := by
  by_cases hzy : z = y
  · subst z
    simpa [quotientPivot] using
      eraseItem_minimum hxy hd hxy (duplicate_minimum_swap hd hz)
  · simpa [quotientPivot,hzy] using eraseItem_minimum hxy hd hzy hz

theorem minimum_of_eraseItem {I : State} {x y z : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y)
    (hz : (I.eraseItem y).Minimum z) : I.Minimum z := by
  obtain ⟨hzy,hzI⟩ := Finset.mem_erase.mp hz.1
  refine ⟨hzI,?_⟩
  intro w hw
  by_cases hwy : w = y
  · subst w
    have hxI : x ∈ (I.eraseItem y).items := Finset.mem_erase.mpr ⟨hxy,hd.1.mpr hw⟩
    have hh := hz.2 x hxI
    rw [eraseItem_degree hxy hd hzy, eraseItem_degree hxy hd hxy] at hh
    have he : I.degree x = I.degree y := congrArg Finset.card hd.2
    simpa [he] using hh
  · have hh := hz.2 w (Finset.mem_erase.mpr ⟨hwy,hw⟩)
    simpa only [eraseItem_degree hxy hd hzy, eraseItem_degree hxy hd hwy] using hh

theorem eraseItem_support_map {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (z : ℕ) :
    (I.eraseItem y).support (quotientPivot x y z) =
      (I.support z).image (fun A => A.erase y) := by
  by_cases hzy : z = y
  · subst z
    simp [quotientPivot, eraseItem_support hxy, hd.2]
  · simp only [quotientPivot, if_neg hzy, eraseItem_support hzy]

/-- Bijection on the available branches of a pivot. -/
noncomputable def eraseSupportEquiv {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (z : ℕ) :
    {A // A ∈ I.support z} ≃
      {B // B ∈ (I.eraseItem y).support (quotientPivot x y z)} := by
  let f : {A // A ∈ I.support z} →
      {B // B ∈ (I.eraseItem y).support (quotientPivot x y z)} := fun A =>
    ⟨A.val.erase y, by rw [eraseItem_support_map hxy hd z]; exact Finset.mem_image.mpr ⟨A.val,A.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro A B he
    apply Subtype.ext
    exact eraseItem_rows_injective hxy hd (mem_support.mp A.property).1
      (mem_support.mp B.property).1 (congrArg Subtype.val he)
  · intro B
    have hB := B.property
    simp only [eraseItem_support_map hxy hd z] at hB
    obtain ⟨A,hA,he⟩ := Finset.mem_image.mp hB
    exact ⟨⟨A,hA⟩,Subtype.ext he⟩

@[simp] theorem eraseSupportEquiv_val {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (z : ℕ)
    (A : {A // A ∈ I.support z}) :
    (eraseSupportEquiv hxy hd z A).val = A.val.erase y := rfl

theorem eraseSupportEquiv_symm_val {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (z : ℕ)
    (B : {B // B ∈ (I.eraseItem y).support (quotientPivot x y z)}) :
    ((eraseSupportEquiv hxy hd z).symm B).val.erase y = B.val := by
  have he := congrArg Subtype.val ((eraseSupportEquiv hxy hd z).apply_symm_apply B)
  exact he

theorem eraseItem_degree_map {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (z : ℕ) :
    (I.eraseItem y).degree (quotientPivot x y z) = I.degree z := by
  by_cases hzy : z = y
  · subst z
    have he : I.degree x = I.degree y := congrArg Finset.card hd.2
    simpa [quotientPivot, he] using eraseItem_degree hxy hd hxy
  · simpa [quotientPivot,hzy] using eraseItem_degree hxy hd hzy

theorem quotientPivot_mem {I : State} {x y z : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (hz : z ∈ I.items) :
    quotientPivot x y z ∈ (I.eraseItem y).items := by
  by_cases hzy : z = y
  · subst z
    simpa [quotientPivot,eraseItem] using Finset.mem_erase.mpr ⟨hxy,hd.1.mpr hz⟩
  · simpa [quotientPivot,hzy,eraseItem] using Finset.mem_erase.mpr ⟨hzy,hz⟩

theorem eraseItem_highFrontier_iff {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) :
    (I.eraseItem y).HighFrontier ↔ I.HighFrontier := by
  constructor
  · intro hh z hz
    have h := hh (quotientPivot x y z) (quotientPivot_mem hxy hd hz)
    simpa only [eraseItem_degree_map hxy hd z] using h
  · intro hh z hz
    obtain ⟨hzy,hz⟩ := Finset.mem_erase.mp hz
    rw [eraseItem_degree hxy hd hzy]
    exact hh z hz

/-- The set of achievable minimum degrees is unchanged by identifying columns. -/
theorem eraseItem_minimum_degree_iff {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (k : ℕ) :
    (∃ z, (I.eraseItem y).Minimum z ∧ (I.eraseItem y).degree z = k) ↔
      ∃ z, I.Minimum z ∧ I.degree z = k := by
  constructor
  · rintro ⟨z,hm,hk⟩
    have hzy := (Finset.mem_erase.mp hm.1).1
    refine ⟨z,minimum_of_eraseItem hxy hd hm,?_⟩
    simpa only [eraseItem_degree hxy hd hzy] using hk
  · rintro ⟨z,hm,hk⟩
    refine ⟨quotientPivot x y z,eraseItem_minimum_map hxy hd hm,?_⟩
    simpa only [eraseItem_degree_map hxy hd z] using hk

end State

namespace SearchTree

/-- Reindex the state of a tree by an equality, preserving its actual calls. -/
def transport {I J : State} (h : I = J) (t : SearchTree I) : SearchTree J := h ▸ t

@[simp] theorem nodes_transport {I J : State} (h : I = J) (t : SearchTree I) :
    (transport h t).nodes = t.nodes := by cases h; rfl

/-- Deleting a duplicate column realizes every original adaptive tree with
exactly the same number of nodes. No failed or forced node is suppressed. -/
theorem exists_eraseItem_same_nodes {I : State} (t : SearchTree I) {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) :
    ∃ t' : SearchTree (I.eraseItem y), t'.nodes = t.nodes := by
  induction t with
  | success I he =>
    refine ⟨.success (I.eraseItem y) ?_,?_⟩
    · simp [State.eraseItem,he]
    · rfl
  | branch I z hz children ih =>
    let e := State.eraseSupportEquiv hxy hd z
    have hc : ∀ A : {A // A ∈ I.support z},
        ∃ t' : SearchTree ((I.reduce A.val).eraseItem y), t'.nodes = (children A).nodes := by
      intro A
      exact ih A (State.duplicate_reduce hd (State.mem_support.mp A.property).1)
    let chosen : (A : {A // A ∈ I.support z}) → SearchTree ((I.reduce A.val).eraseItem y) :=
      fun A => Classical.choose (hc A)
    have hchosen : ∀ A, (chosen A).nodes = (children A).nodes :=
      fun A => Classical.choose_spec (hc A)
    have heq : ∀ B : {B // B ∈ (I.eraseItem y).support (State.quotientPivot x y z)},
        (I.reduce (e.symm B).val).eraseItem y = (I.eraseItem y).reduce B.val := by
      intro B
      rw [← State.eraseItem_reduce hxy hd (State.mem_support.mp (e.symm B).property).1]
      rw [State.eraseSupportEquiv_symm_val hxy hd z B]
    let children' : (B : {B // B ∈ (I.eraseItem y).support (State.quotientPivot x y z)}) →
        SearchTree ((I.eraseItem y).reduce B.val) :=
      fun B => transport (heq B) (chosen (e.symm B))
    refine ⟨.branch (I.eraseItem y) (State.quotientPivot x y z)
      (State.eraseItem_minimum_map hxy hd hz) children', ?_⟩
    simp only [nodes]
    congr 1
    calc
      (∑ B, (children' B).nodes) = ∑ B, (children (e.symm B)).nodes := by
        apply Finset.sum_congr rfl
        intro B _
        simp only [children', nodes_transport, hchosen]
      _ = ∑ A, (children A).nodes := Equiv.sum_comp e.symm (fun A => (children A).nodes)

/-- Every actual search tree has a representative with distinct columns,
the same row count, and exactly the same number of calls. -/
theorem exists_distinct_columns_same_nodes {I : State} (hI : I.WellFormed)
    (t : SearchTree I) :
    ∃ J : State, J.WellFormed ∧ J.rows.card = I.rows.card ∧ J.DistinctColumns ∧
      ∃ u : SearchTree J, u.nodes = t.nodes := by
  classical
  generalize hn : I.items.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases hc : I.DistinctColumns
    · exact ⟨I,hI,rfl,hc,t,rfl⟩
    · simp only [State.DistinctColumns, not_forall] at hc
      obtain ⟨x,hx,y,hy,hs,hxy⟩ := hc
      have hd : I.Duplicate x y := ⟨iff_of_true hx hy,hs⟩
      obtain ⟨t',ht'⟩ := exists_eraseItem_same_nodes t hxy hd
      have hsmall : (I.eraseItem y).items.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hy
      obtain ⟨J,hJ,hcard,hcols,u,hu⟩ := ih (I.eraseItem y).items.card hsmall
        (State.eraseItem_wellFormed hxy hd hI) t' rfl
      exact ⟨J,hJ,hcard.trans (State.eraseItem_card hxy hd),hcols,u,hu.trans ht'⟩

end SearchTree

namespace PhaseTree

def transport {I J : State} (h : I = J) (t : PhaseTree I) : PhaseTree J := h ▸ t

@[simp] theorem restricted_transport {I J : State} (h : I = J) (t : PhaseTree I)
    (w : State → ℝ) (C : Finset Row) :
    (transport h t).restricted w C = t.restricted w C := by cases h; rfl

/-- Every individual phase retains its unrestricted frontier mass when an equal
column is identified. Multiplicities and the adaptive branch choices are retained. -/
theorem exists_eraseItem_same_mass {I : State} (t : PhaseTree I) {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) (g : ℕ → ℝ) :
    ∃ t' : PhaseTree (I.eraseItem y),
      t'.restricted (fun J => g J.rows.card) ∅ = t.restricted (fun J => g J.rows.card) ∅ := by
  classical
  induction t with
  | stop I hh =>
    refine ⟨.stop (I.eraseItem y) ((State.eraseItem_highFrontier_iff hxy hd).mpr hh),?_⟩
    simp only [restricted_stop, State.eraseItem_card hxy hd]
  | fail I z hz hzero =>
    refine ⟨.fail (I.eraseItem y) (State.quotientPivot x y z)
      (State.quotientPivot_mem hxy hd hz) ?_,?_⟩
    · simpa only [State.eraseItem_degree_map hxy hd z] using hzero
    · simp only [restricted_fail]
  | branch I z hz hl children ih =>
    let w : State → ℝ := fun J => g J.rows.card
    let e := State.eraseSupportEquiv hxy hd z
    have hc : ∀ A : {A // A ∈ I.support z},
        ∃ t' : PhaseTree ((I.reduce A.val).eraseItem y),
          t'.restricted w ∅ = (children A).restricted w ∅ := by
      intro A
      exact ih A (State.duplicate_reduce hd (State.mem_support.mp A.property).1)
    let chosen : (A : {A // A ∈ I.support z}) → PhaseTree ((I.reduce A.val).eraseItem y) :=
      fun A => Classical.choose (hc A)
    have hchosen : ∀ A, (chosen A).restricted w ∅ = (children A).restricted w ∅ :=
      fun A => Classical.choose_spec (hc A)
    have heq : ∀ B : {B // B ∈ (I.eraseItem y).support (State.quotientPivot x y z)},
        (I.reduce (e.symm B).val).eraseItem y = (I.eraseItem y).reduce B.val := by
      intro B
      rw [← State.eraseItem_reduce hxy hd (State.mem_support.mp (e.symm B).property).1]
      rw [State.eraseSupportEquiv_symm_val hxy hd z B]
    let children' : (B : {B // B ∈ (I.eraseItem y).support (State.quotientPivot x y z)}) →
        PhaseTree ((I.eraseItem y).reduce B.val) :=
      fun B => transport (heq B) (chosen (e.symm B))
    have hl' : (I.eraseItem y).degree (State.quotientPivot x y z) = 1 ∨
        (I.eraseItem y).degree (State.quotientPivot x y z) = 2 := by
      simpa only [State.eraseItem_degree_map hxy hd z] using hl
    refine ⟨.branch (I.eraseItem y) (State.quotientPivot x y z)
      (State.eraseItem_minimum_map hxy hd hz) hl' children', ?_⟩
    change (PhaseTree.branch _ _ _ _ children').restricted w ∅ =
      (PhaseTree.branch _ _ _ _ children).restricted w ∅
    simp only [restricted_branch, Finset.erase_empty]
    calc
      (∑ B, (children' B).restricted w ∅) = ∑ B, (children (e.symm B)).restricted w ∅ := by
        apply Finset.sum_congr rfl
        intro B _
        simp only [children', restricted_transport, hchosen]
      _ = ∑ A, (children A).restricted w ∅ := Equiv.sum_comp e.symm (fun A => (children A).restricted w ∅)

end PhaseTree

/-- Identifying one duplicate column preserves the maximum phase mass for every
weight that depends only on the number of remaining rows. -/
theorem phaseCapacity_eraseItem (g : ℕ → ℝ) {I : State} {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) :
    phaseCapacity (fun J => g J.rows.card) (I.eraseItem y) =
      phaseCapacity (fun J => g J.rows.card) I := by
  classical
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    let w : State → ℝ := fun J => g J.rows.card
    have hsums (z : ℕ) :
        (∑ B : {B // B ∈ (I.eraseItem y).support (State.quotientPivot x y z)},
          phaseCapacity w ((I.eraseItem y).reduce B.val)) =
        ∑ A : {A // A ∈ I.support z}, phaseCapacity w (I.reduce A.val) := by
      let e := State.eraseSupportEquiv hxy hd z
      calc
        _ = ∑ A : {A // A ∈ I.support z}, phaseCapacity w ((I.eraseItem y).reduce (e A).val) :=
          (Equiv.sum_comp e (fun B => phaseCapacity w ((I.eraseItem y).reduce B.val))).symm
        _ = ∑ A : {A // A ∈ I.support z}, phaseCapacity w (I.reduce A.val) := by
          apply Finset.sum_congr rfl
          intro A _
          change phaseCapacity w ((I.eraseItem y).reduce (A.val.erase y)) = _
          rw [State.eraseItem_reduce hxy hd (State.mem_support.mp A.property).1]
          exact ih (I.reduce A.val).rows.card
            (by have hh := State.reduce_card_lt_of_mem_support A.property; omega)
            (State.duplicate_reduce hd (State.mem_support.mp A.property).1) rfl
    by_cases hh : I.HighFrontier
    · have hh' := (State.eraseItem_highFrontier_iff hxy hd).mpr hh
      rw [phaseCapacity, if_pos hh', phaseCapacity, if_pos hh, State.eraseItem_card hxy hd]
    · have hh' : ¬ (I.eraseItem y).HighFrontier :=
        fun h => hh ((State.eraseItem_highFrontier_iff hxy hd).mp h)
      by_cases he : ∃ z ∈ I.items, I.degree z = 0
      · obtain ⟨z,hz,hzero⟩ := he
        rw [phaseCapacity_eq_zero hz hzero]
        apply phaseCapacity_eq_zero (State.quotientPivot_mem hxy hd hz)
        simpa only [State.eraseItem_degree_map hxy hd z] using hzero
      · have hz : ∀ z ∈ I.items, I.degree z ≠ 0 := by
          intro z hz hzero
          exact he ⟨z,hz,hzero⟩
        have hz' : ∀ z ∈ (I.eraseItem y).items, (I.eraseItem y).degree z ≠ 0 := by
          intro z hmem hzero
          obtain ⟨hzy,hmem⟩ := Finset.mem_erase.mp hmem
          rw [State.eraseItem_degree hxy hd hzy] at hzero
          exact hz z hmem hzero
        apply le_antisymm
        · obtain ⟨z,hm,hl,hcap⟩ := phaseCapacity_eq_branch (w := w) (lowPivots_nonempty hh' hz')
          have hzy := (Finset.mem_erase.mp hm.1).1
          have hmo := State.minimum_of_eraseItem hxy hd hm
          have hlo : I.degree z = 1 ∨ I.degree z = 2 := by
            simpa only [State.eraseItem_degree hxy hd hzy] using hl
          have hmap : State.quotientPivot x y z = z := by simp [State.quotientPivot,hzy]
          have hs : (∑ B : {B // B ∈ (I.eraseItem y).support z},
              phaseCapacity w ((I.eraseItem y).reduce B.val)) =
              ∑ A : {A // A ∈ I.support z}, phaseCapacity w (I.reduce A.val) :=
            Eq.mp (congrArg (fun q =>
              (∑ B : {B // B ∈ (I.eraseItem y).support q}, phaseCapacity w ((I.eraseItem y).reduce B.val)) =
                ∑ A : {A // A ∈ I.support z}, phaseCapacity w (I.reduce A.val)) hmap) (hsums z)
          change phaseCapacity w (I.eraseItem y) ≤ phaseCapacity w I
          rw [hcap,hs]
          exact phaseCapacity_branch w hmo hlo
        · obtain ⟨z,hm,hl,hcap⟩ := phaseCapacity_eq_branch (w := w) (lowPivots_nonempty hh hz)
          have hm' := State.eraseItem_minimum_map hxy hd hm
          have hl' : (I.eraseItem y).degree (State.quotientPivot x y z) = 1 ∨
              (I.eraseItem y).degree (State.quotientPivot x y z) = 2 := by
            simpa only [State.eraseItem_degree_map hxy hd z] using hl
          change phaseCapacity w I ≤ phaseCapacity w (I.eraseItem y)
          rw [hcap,← hsums z]
          exact phaseCapacity_branch w hm' hl'

/-- Full duplicate-column normalization for phase-capacity estimates. It preserves
row count and every attainable minimum degree, as well as the exact capacity. -/
theorem exists_distinct_columns_capacity (g : ℕ → ℝ) {I : State} (hI : I.WellFormed) :
    ∃ J : State, J.WellFormed ∧ J.rows.card = I.rows.card ∧ J.DistinctColumns ∧
      (∀ k, (∃ z, J.Minimum z ∧ J.degree z = k) ↔ ∃ z, I.Minimum z ∧ I.degree z = k) ∧
      phaseCapacity (fun S => g S.rows.card) J = phaseCapacity (fun S => g S.rows.card) I := by
  classical
  generalize hn : I.items.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases hc : I.DistinctColumns
    · exact ⟨I,hI,rfl,hc,fun _ => Iff.rfl,rfl⟩
    · simp only [State.DistinctColumns, not_forall] at hc
      obtain ⟨x,hx,y,hy,hs,hxy⟩ := hc
      have hd : I.Duplicate x y := ⟨iff_of_true hx hy,hs⟩
      have hsmall : (I.eraseItem y).items.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hy
      obtain ⟨J,hJ,hcard,hcols,hmin,hcap⟩ := ih (I.eraseItem y).items.card hsmall
        (State.eraseItem_wellFormed hxy hd hI) rfl
      refine ⟨J,hJ,hcard.trans (State.eraseItem_card hxy hd),hcols,?_,?_⟩
      · intro k
        exact (hmin k).trans (State.eraseItem_minimum_degree_iff hxy hd k)
      · exact hcap.trans (phaseCapacity_eraseItem g hxy hd)

end AlgorithmX
