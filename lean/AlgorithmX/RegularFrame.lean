import AlgorithmX.RegularGraph
import AlgorithmX.PathPatterns
import AlgorithmX.PathSymmetry

/-! Concrete ordered options associated with regular graph components. -/
namespace AlgorithmX.RegularFrame
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} {G : SimpleGraph V}

@[simp] theorem walk_options_cons (f : V → ℕ) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    pathOptions ((p.cons h).support.map f) =
      insert {f u} (insert {f u,f v} (pathOptions (p.support.map f))) := by
  cases p <;> rfl

theorem singleton_mem_walk_options (f : V → ℕ) {u v z : V} (p : G.Walk u v)
    (hz : z ∈ p.support) : ({f z}:Row) ∈ pathOptions (p.support.map f) := by
  induction p with
  | @nil u =>
    have he : z = u := by simpa using hz
    simp [he,pathOptions]
  | @cons u v w h p ih =>
    rw [walk_options_cons]
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (ih hz))))

theorem dimer_mem_walk_options (f : V → ℕ) {u v z w : V} (p : G.Walk u v)
    (hzw : p.toSubgraph.Adj z w) : ({f z,f w}:Row) ∈ pathOptions (p.support.map f) := by
  induction p with
  | nil => simp at hzw
  | @cons u v t h p ih =>
    rw [walk_options_cons]
    simp only [SimpleGraph.Walk.toSubgraph, SimpleGraph.Subgraph.sup_adj,
      SimpleGraph.subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hzw
    rcases hzw with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | hzw
    · simp
    · simp [Finset.pair_comm]
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (ih hzw))))

theorem walk_options_subset_rows (I : State) (f : V → ℕ)
    (hs : ∀ v, ({f v}:Row) ∈ I.rows)
    (he : ∀ u v, G.Adj u v → ({f u,f v}:Row) ∈ I.rows)
    {u v : V} (p : G.Walk u v) : pathOptions (p.support.map f) ⊆ I.rows := by
  intro A hA
  induction p with
  | @nil u =>
    have heq : A = {f u} := by simpa [pathOptions] using hA
    simpa [heq] using hs u
  | @cons u v w h p ih =>
    rw [walk_options_cons] at hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hs u
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact he u v h
    · exact ih hA

/-- Ordered item labels, with the component subtype and regular-vertex subtype removed. -/
def labels {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) : List ℕ :=
  p.support.map (fun w => w.val.val)

theorem label_injective {I : State} (C : I.regularGraph.ConnectedComponent) :
    Function.Injective (fun w : C => w.val.val) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem labels_nodup {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath) : (labels C p).Nodup :=
  hp.support_nodup.map (label_injective C)

theorem labels_nonempty {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) : labels C p ≠ [] := by
  have h : u.val.val ∈ labels C p := List.mem_map.mpr ⟨u,p.start_mem_support,rfl⟩
  intro he
  rw [he] at h
  simpa using h

theorem labels_regular {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) {x : ℕ} (hx : x ∈ labels C p) : I.Regular x := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact State.mem_regularItems.mp w.val.property

theorem component_pathOptions_subset {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) : pathOptions (labels C p) ⊆ I.rows := by
  apply walk_options_subset_rows I (fun w : C => w.val.val)
  · intro w
    exact (State.mem_regularItems.mp w.val.property).2.2.1
  · intro a b hab
    exact hab.2

/-- If a regular item already has two regular graph neighbors, every available
nonsingleton row at that item is one of those graph edges. -/
theorem all_dimers_are_neighbors {I : State} (v : I.RegularVertex)
    (hdeg : I.regularGraph.degree v = 2) {A : Row}
    (hA : A ∈ I.support v.val) (hne : A ≠ {v.val}) :
    ∃ w : I.RegularVertex, I.regularGraph.Adj v w ∧ A = {v.val,w.val} := by
  classical
  let f : I.RegularVertex → Row := fun w => {v.val,w.val}
  have hi : Set.InjOn f (I.regularGraph.neighborFinset v) := by
    intro a ha b hb he
    have hna : I.regularGraph.Adj v a := by simpa using ha
    change ({v.val,a.val}:Row) = {v.val,b.val} at he
    have hm : a.val ∈ ({v.val,b.val}:Row) := he ▸ (by simp : a.val ∈ ({v.val,a.val}:Row))
    apply Subtype.ext
    simpa using (Finset.mem_insert.mp hm).resolve_left hna.1.symm
  have hsub : (I.regularGraph.neighborFinset v).image f ⊆ (I.support v.val).erase {v.val} := by
    intro B hB
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hB
    have ha : I.regularGraph.Adj v w := by simpa using hw
    refine Finset.mem_erase.mpr ⟨?_,State.mem_support.mpr ⟨ha.2,by simp [f]⟩⟩
    intro he
    change ({v.val,w.val}:Row) = {v.val} at he
    have hm : w.val ∈ ({v.val}:Row) := he ▸ (by simp : w.val ∈ ({v.val,w.val}:Row))
    exact ha.1 (Finset.mem_singleton.mp hm).symm
  have hc : ((I.regularGraph.neighborFinset v).image f).card = 2 := by
    rw [Finset.card_image_of_injOn hi]
    exact hdeg
  have hr := State.mem_regularItems.mp v.property
  have hsingleton : ({v.val}:Row) ∈ I.support v.val := State.mem_support.mpr ⟨hr.2.2.1,by simp⟩
  have herase : ((I.support v.val).erase {v.val}).card = 2 := by
    have hh := Finset.card_erase_add_one hsingleton
    have hh3 := hr.2.1
    change (I.support v.val).card = 3 at hh3
    omega
  have heq : (I.regularGraph.neighborFinset v).image f = (I.support v.val).erase {v.val} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc,herase])
  have hm : A ∈ (I.regularGraph.neighborFinset v).image f := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hne,hA⟩
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
  exact ⟨w,by simpa using hw,he.symm⟩

/-- Restriction to a connected component loses no incident edge. -/
theorem component_degree_eq {I : State} (C : I.regularGraph.ConnectedComponent) (v : C) :
    C.toSimpleGraph.degree v = I.regularGraph.degree v.val := by
  classical
  let f : C.toSimpleGraph.neighborSet v → I.regularGraph.neighborSet v.val :=
    fun w => ⟨w.val.val,w.property⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w => w.val) hab
  have hs : Function.Surjective f := by
    intro w
    have hwC := C.mem_supp_of_adj_mem_supp v.property w.property
    refine ⟨⟨⟨w.val,hwC⟩,w.property⟩,?_⟩
    apply Subtype.ext
    rfl
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hc

theorem internal_component_degree_two {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v z : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath)
    (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    I.regularGraph.degree z.val = 2 := by
  classical
  obtain ⟨i,hi,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have hi0 : i ≠ 0 := by intro he; subst i; simp at hi; exact hzu hi.symm
  have hil' : i < p.length := by
    by_contra hh
    have he : i = p.length := by omega
    subst i
    simp at hi
    exact hzv hi.symm
  have hn := RegularGraph.internal_neighbors_eq C.toSimpleGraph
    (RegularGraph.component_degree_le_two I C) p hp hi0 hil'
  have hc := hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil'
  rw [hn,Set.ncard_eq_toFinset_card',← SimpleGraph.neighborFinset_def,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  rw [← component_degree_eq C z]
  exact hi ▸ hc

/-- In a component that is exactly a path, every row meeting an internal item
is one of the concrete path options. -/
theorem internal_row_mem_pathOptions {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v z : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe)
    (hall : ∀ w, w ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v)
    {A : Row} (hA : A ∈ I.rows) (hzA : z.val.val ∈ A) : A ∈ pathOptions (labels C p) := by
  by_cases he : A = {z.val.val}
  · rw [he]
    exact singleton_mem_walk_options _ p (hall z)
  obtain ⟨w,hw,hAw⟩ := all_dimers_are_neighbors z.val
    (internal_component_degree_two C p hp (hall z) hzu hzv)
    (State.mem_support.mpr ⟨hA,hzA⟩) he
  have hwC := C.mem_supp_of_adj_mem_supp z.property hw
  let wC : C := ⟨w,hwC⟩
  have hzw : C.toSimpleGraph.Adj z wC := hw
  have hpath : p.toSubgraph.Adj z wC := by
    change p.toSubgraph.spanningCoe.Adj z wC
    rw [← hgraph]
    exact hzw
  rw [hAw]
  exact dimer_mem_walk_options _ p hpath

theorem row_mem_walkOptions_of_degree_two {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v z : C} (p : C.toSimpleGraph.Walk u v)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support)
    (hdeg : I.regularGraph.degree z.val = 2) {A : Row}
    (hA : A ∈ I.rows) (hzA : z.val.val ∈ A) : A ∈ pathOptions (labels C p) := by
  by_cases he : A = {z.val.val}
  · rw [he]
    exact singleton_mem_walk_options _ p (hall z)
  obtain ⟨w,hw,hAw⟩ := all_dimers_are_neighbors z.val hdeg (State.mem_support.mpr ⟨hA,hzA⟩) he
  have hwC := C.mem_supp_of_adj_mem_supp z.property hw
  let wC : C := ⟨w,hwC⟩
  have hpath : p.toSubgraph.Adj z wC := by
    change p.toSubgraph.spanningCoe.Adj z wC
    rw [← hgraph]
    exact hw
  rw [hAw]
  exact dimer_mem_walk_options _ p hpath

theorem cycle_component_degree_two {I : State} (C : I.regularGraph.ConnectedComponent)
    {u : C} (p : C.toSimpleGraph.Walk u u) (hp : p.IsCycle)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support) (z : C) :
    I.regularGraph.degree z.val = 2 := by
  classical
  have hn : p.toSubgraph.neighborSet z = C.toSimpleGraph.neighborSet z := by
    ext w
    change p.toSubgraph.spanningCoe.Adj z w ↔ C.toSimpleGraph.Adj z w
    rw [← hgraph]
  have hc := hp.ncard_neighborSet_toSubgraph_eq_two (hall z)
  rw [hn,Set.ncard_eq_toFinset_card',← SimpleGraph.neighborFinset_def,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  exact (component_degree_eq C z).symm.trans hc

/-- Cyclic regular components have no incident outside row. The repeated endpoint
in the walk labels automatically supplies the closing dimer. -/
theorem cycle_component_rows {I : State} (C : I.regularGraph.ConnectedComponent)
    {u : C} (p : C.toSimpleGraph.Walk u u) (hp : p.IsCycle)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support) :
    I.rows.filter (fun A => ¬ Disjoint A (labels C p).toFinset) = pathOptions (labels C p) := by
  classical
  ext A
  constructor
  · intro hA
    obtain ⟨hAr,htouch⟩ := Finset.mem_filter.mp hA
    obtain ⟨x,hxA,hxLabels⟩ := Finset.not_disjoint_iff.mp htouch
    obtain ⟨z,hz,hzx⟩ := List.mem_map.mp (List.mem_toFinset.mp hxLabels)
    apply row_mem_walkOptions_of_degree_two C p hgraph hall
      (cycle_component_degree_two C p hp hgraph hall z) hAr
    simpa only [hzx] using hxA
  · intro hA
    refine Finset.mem_filter.mpr ⟨component_pathOptions_subset C p hA,?_⟩
    obtain ⟨x,hx⟩ := (pathOptions_row hA).1
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,(pathOptions_row hA).2 hx⟩

/-- Every incident row not already in the path is a dimer from an endpoint to
an item outside the component. The two endpoint boundary items may coincide. -/
theorem path_boundary_row {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support)
    {A : Row} (hA : A ∈ I.rows) (htouch : ¬ Disjoint A (labels C p).toFinset)
    (hnot : A ∉ pathOptions (labels C p)) :
    ∃ y, y ∉ labels C p ∧ (A = {u.val.val,y} ∨ A = {v.val.val,y}) := by
  obtain ⟨x,hxA,hxLabels⟩ := Finset.not_disjoint_iff.mp htouch
  obtain ⟨z,hz,hzx⟩ := List.mem_map.mp (List.mem_toFinset.mp hxLabels)
  have hzA : z.val.val ∈ A := by simpa only [hzx] using hxA
  have hzEnd : z=u ∨ z=v := by
    by_cases hzu : z=u
    · exact Or.inl hzu
    by_cases hzv : z=v
    · exact Or.inr hzv
    exact False.elim (hnot (internal_row_mem_pathOptions C p hp hgraph hall hzu hzv hA hzA))
  have hreg := State.mem_regularItems.mp z.val.property
  have hsup : A ∈ I.support z.val.val := State.mem_support.mpr ⟨hA,hzA⟩
  have hne : A ≠ {z.val.val} := by
    intro he
    exact hnot (he ▸ singleton_mem_walk_options (fun w : C => w.val.val) p (hall z))
  obtain ⟨y,hy,hAy⟩ := State.dimer_shape hzA (hreg.2.2.2 A hsup hne)
  have hout : y ∉ labels C p := by
    intro hyLabels
    obtain ⟨w,hw,hwy⟩ := List.mem_map.mp hyLabels
    have hzw : C.toSimpleGraph.Adj z w := by
      change z.val.val ≠ w.val.val ∧ ({z.val.val,w.val.val}:Row) ∈ I.rows
      refine ⟨?_,?_⟩
      · simpa only [hwy] using hy.symm
      · simpa only [hwy,← hAy] using hA
    have hpath : p.toSubgraph.Adj z w := by
      change p.toSubgraph.spanningCoe.Adj z w
      rw [← hgraph]
      exact hzw
    have hm := dimer_mem_walk_options (fun w : C => w.val.val) p hpath
    apply hnot
    simpa only [hwy,← hAy] using hm
  refine ⟨y,hout,?_⟩
  rcases hzEnd with rfl | rfl
  · exact Or.inl hAy
  · exact Or.inr hAy

/-- A nontrivial regular path has exactly one outside row at its first item. -/
theorem start_external_card {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath) (hnil : ¬ p.Nil) :
    (I.support u.val.val \ pathOptions (labels C p)).card = 1 := by
  classical
  cases p with
  | nil => exact False.elim (hnil (by simp))
  | @cons u w v h p =>
    let ys := p.support.tail.map (fun q : C => q.val.val)
    have hxs : labels C (p.cons h) = u.val.val :: w.val.val :: ys := by
      simp only [labels, SimpleGraph.Walk.support_cons, List.map_cons]
      rw [p.support_eq_cons]
      rfl
    have hn := labels_nodup C (p.cons h) hp
    rw [hxs] at hn ⊢
    have hpair : ({u.val.val}:Row) ≠ {u.val.val,w.val.val} := by
      intro he
      have hm : w.val.val ∈ ({u.val.val}:Row) := he.symm ▸ (by simp : w.val.val ∈ ({u.val.val,w.val.val}:Row))
      exact h.1 (Finset.mem_singleton.mp hm).symm
    have hinter : I.support u.val.val ∩ pathOptions (u.val.val :: w.val.val :: ys) =
        ({ {u.val.val}, {u.val.val,w.val.val} }:Finset Row) := by
      ext A
      constructor
      · rintro hA
        obtain ⟨hs,ho⟩ := Finset.mem_inter.mp hA
        simpa only [Finset.mem_insert,Finset.mem_singleton] using
          path_first_options hn ho (State.mem_support.mp hs).2
      · intro hA
        simp only [Finset.mem_insert,Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨State.mem_support.mpr ⟨(State.mem_regularItems.mp u.val.property).2.2.1,by simp⟩,by simp [pathOptions]⟩
        · exact Finset.mem_inter.mpr ⟨State.mem_support.mpr ⟨h.2,by simp⟩,by simp [pathOptions]⟩
    have hc := Finset.card_sdiff_add_card_inter (I.support u.val.val)
      (pathOptions (u.val.val :: w.val.val :: ys))
    rw [hinter] at hc
    have hcard : ({ {u.val.val}, {u.val.val,w.val.val} }:Finset Row).card = 2 := by simp [hpair]
    rw [hcard] at hc
    have hdeg := (State.mem_regularItems.mp u.val.property).2.1
    change (I.support u.val.val).card = 3 at hdeg
    omega

@[simp] theorem labels_reverse {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) : labels C p.reverse = (labels C p).reverse := by
  simp [labels]

theorem end_external_card {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath) (hnil : ¬ p.Nil) :
    (I.support v.val.val \ pathOptions (labels C p)).card = 1 := by
  have hn : ¬ p.reverse.Nil := by
    simpa only [SimpleGraph.Walk.not_nil_iff_lt_length,SimpleGraph.Walk.length_reverse] using hnil
  simpa only [labels_reverse,pathOptions_reverse] using start_external_card C p.reverse hp.reverse hn

/-- A row outside the path but incident with its starting endpoint has a unique
outside-item interpretation. -/
theorem outside_start_row_shape {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support)
    {A : Row} (hA : A ∈ I.support u.val.val) (hnot : A ∉ pathOptions (labels C p)) :
    ∃ y, y ∉ labels C p ∧ A = {u.val.val,y} := by
  have hu : u.val.val ∈ (labels C p).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,p.start_mem_support,rfl⟩)
  obtain ⟨y,hy,hAy⟩ := path_boundary_row C p hp hgraph hall (State.mem_support.mp hA).1
    (Finset.not_disjoint_iff.mpr ⟨u.val.val,(State.mem_support.mp hA).2,hu⟩) hnot
  refine ⟨y,hy,?_⟩
  rcases hAy with hh | hh
  · exact hh
  · have hm : u.val.val ∈ ({v.val.val,y}:Row) := hh ▸ (State.mem_support.mp hA).2
    have hneq : u.val.val ≠ y := by intro he; exact hy (he ▸ List.mem_toFinset.mp hu)
    have he : u.val.val = v.val.val := by
      rcases Finset.mem_insert.mp hm with he | he
      · exact he
      · exact False.elim (hneq (Finset.mem_singleton.mp he))
    simpa only [he] using hh


/-- The two missing endpoint rows give a complete concrete boundary template. -/
theorem nontrivial_path_component_frame {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath) (hnil : ¬ p.Nil)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support) :
    ∃ b₁ b₂, b₁ ∉ labels C p ∧ b₂ ∉ labels C p ∧
      ({u.val.val,b₁}:Row) ≠ {v.val.val,b₂} ∧
      I.rows.filter (fun A => ¬ Disjoint A (labels C p).toFinset) =
        insert {u.val.val,b₁} (insert {v.val.val,b₂} (pathOptions (labels C p))) := by
  classical
  obtain ⟨B,hB⟩ := Finset.card_eq_one.mp (start_external_card C p hp hnil)
  obtain ⟨D,hD⟩ := Finset.card_eq_one.mp (end_external_card C p hp hnil)
  have hBmem : B ∈ I.support u.val.val \ pathOptions (labels C p) := by rw [hB]; simp
  have hDmem : D ∈ I.support v.val.val \ pathOptions (labels C p) := by rw [hD]; simp
  obtain ⟨b₁,hb₁,hBb₁⟩ := outside_start_row_shape C p hp hgraph hall
    (Finset.mem_sdiff.mp hBmem).1 (Finset.mem_sdiff.mp hBmem).2
  have hgr : C.toSimpleGraph = p.reverse.toSubgraph.spanningCoe := by
    simpa only [SimpleGraph.Walk.toSubgraph_reverse] using hgraph
  have halr : ∀ w, w ∈ p.reverse.support := by intro w; simpa using hall w
  obtain ⟨b₂,hb₂,hDb₂⟩ := outside_start_row_shape C p.reverse hp.reverse hgr halr
    (Finset.mem_sdiff.mp hDmem).1 (by simpa only [labels_reverse,pathOptions_reverse] using (Finset.mem_sdiff.mp hDmem).2)
  simp only [labels_reverse,List.mem_reverse] at hb₂
  have hu : u.val.val ∈ labels C p := List.mem_map.mpr ⟨u,p.start_mem_support,rfl⟩
  have hv : v.val.val ∈ labels C p := List.mem_map.mpr ⟨v,p.end_mem_support,rfl⟩
  have huv : u.val.val ≠ v.val.val := by
    intro he
    have he' := label_injective C he
    subst v
    exact hnil (SimpleGraph.Walk.eq_nil_iff_nil.mp ((p.isPath_iff_eq_nil).mp hp))
  refine ⟨b₁,b₂,hb₁,hb₂,?_,?_⟩
  · intro he
    have hm : u.val.val ∈ ({v.val.val,b₂}:Row) := he ▸ (by simp : u.val.val ∈ ({u.val.val,b₁}:Row))
    rcases Finset.mem_insert.mp hm with he | he
    · exact huv he
    · exact hb₂ (Finset.mem_singleton.mp he ▸ hu)
  · ext A
    constructor
    · intro hA
      obtain ⟨hAr,ht⟩ := Finset.mem_filter.mp hA
      by_cases ho : A ∈ pathOptions (labels C p)
      · simp [ho]
      obtain ⟨y,hy,hAy⟩ := path_boundary_row C p hp hgraph hall hAr ht ho
      rcases hAy with hAy | hAy
      · have hm : A ∈ I.support u.val.val \ pathOptions (labels C p) :=
          Finset.mem_sdiff.mpr ⟨State.mem_support.mpr ⟨hAr,by simp [hAy]⟩,ho⟩
        rw [hB] at hm
        have he := (Finset.mem_singleton.mp hm).trans hBb₁
        simp [he]
      · have hm : A ∈ I.support v.val.val \ pathOptions (labels C p) :=
          Finset.mem_sdiff.mpr ⟨State.mem_support.mpr ⟨hAr,by simp [hAy]⟩,ho⟩
        rw [hD] at hm
        have he := (Finset.mem_singleton.mp hm).trans hDb₂
        simp [he]
    · intro hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · refine Finset.mem_filter.mpr ⟨?_,Finset.not_disjoint_iff.mpr ⟨u.val.val,by simp,List.mem_toFinset.mpr hu⟩⟩
        exact hBb₁ ▸ (State.mem_support.mp (Finset.mem_sdiff.mp hBmem).1).1
      rcases Finset.mem_insert.mp hA with rfl | hA
      · refine Finset.mem_filter.mpr ⟨?_,Finset.not_disjoint_iff.mpr ⟨v.val.val,by simp,List.mem_toFinset.mpr hv⟩⟩
        exact hDb₂ ▸ (State.mem_support.mp (Finset.mem_sdiff.mp hDmem).1).1
      · refine Finset.mem_filter.mpr ⟨component_pathOptions_subset C p hA,?_⟩
        obtain ⟨x,hx⟩ := (pathOptions_row hA).1
        exact Finset.not_disjoint_iff.mpr ⟨x,hx,(pathOptions_row hA).2 hx⟩

/-- The same boundary template also includes an isolated regular item. -/
theorem path_component_frame {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support) :
    ∃ b₁ b₂, b₁ ∉ labels C p ∧ b₂ ∉ labels C p ∧
      ({u.val.val,b₁}:Row) ≠ {v.val.val,b₂} ∧
      I.rows.filter (fun A => ¬ Disjoint A (labels C p).toFinset) =
        insert {u.val.val,b₁} (insert {v.val.val,b₂} (pathOptions (labels C p))) := by
  classical
  by_cases hn : p.Nil
  · obtain rfl := hn.eq
    have hp0 := hn.eq_nil
    subst p
    obtain ⟨b₁,b₂,hb₁,hb₂,hbb,hs⟩ := State.regular_support_shape
      (State.mem_regularItems.mp u.val.property)
    refine ⟨b₁,b₂,by simpa [labels] using hb₁,by simpa [labels] using hb₂,?_,?_⟩
    · intro he
      have hm : b₁ ∈ ({u.val.val,b₂}:Row) := he ▸ (by simp : b₁ ∈ ({u.val.val,b₁}:Row))
      exact hbb (Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left hb₁))
    · have he : I.rows.filter (fun A => ¬ Disjoint A (labels C (.nil : C.toSimpleGraph.Walk u u)).toFinset) =
          I.support u.val.val := by
        ext A
        simp [labels,State.support,Finset.disjoint_singleton_right]
      rw [he,hs]
      ext A
      simp [labels,pathOptions,or_comm,or_left_comm,or_assoc]
  · exact nontrivial_path_component_frame C p hp hn hgraph hall

/-- Any boundary item outside the ordered component is not regular. -/
theorem outside_boundary_not_regular {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v z : C} (p : C.toSimpleGraph.Walk u v) (hall : ∀ w, w ∈ p.support)
    {b : ℕ} (hb : b ∉ labels C p) (hrow : ({z.val.val,b}:Row) ∈ I.rows) : ¬ I.Regular b := by
  intro hreg
  let w : I.RegularVertex := ⟨b,State.mem_regularItems.mpr hreg⟩
  have hzb : z.val.val ≠ b := by
    intro he
    exact hb (he ▸ List.mem_map.mpr ⟨z,hall z,rfl⟩)
  have hadj : I.regularGraph.Adj z.val w := ⟨hzb,hrow⟩
  let wC : C := ⟨w,C.mem_supp_of_adj_mem_supp z.property hadj⟩
  exact hb (List.mem_map.mpr ⟨wC,hall wC,rfl⟩)

end
end AlgorithmX.RegularFrame
