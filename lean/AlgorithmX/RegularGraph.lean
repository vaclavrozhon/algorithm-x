import AlgorithmX.HighDegreeLocal
import AlgorithmX.Selections
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.FinCases

/-! The graph formed by regular items, retaining all isolated regular vertices. -/
namespace AlgorithmX
namespace State
attribute [local instance] Classical.propDecidable

/-- A regular item has three available options: its singleton and two dimers. -/
def Regular (I : State) (x : ℕ) : Prop :=
  x ∈ I.items ∧ I.degree x = 3 ∧ {x} ∈ I.rows ∧
    ∀ A ∈ I.support x, A ≠ {x} → A.card = 2

noncomputable def regularItems (I : State) : Finset ℕ := I.items.filter I.Regular

@[simp] theorem mem_regularItems {I : State} {x : ℕ} :
    x ∈ I.regularItems ↔ I.Regular x := by
  simp only [regularItems, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1,h⟩⟩

theorem dimer_shape {A : Row} {x : ℕ} (hx : x ∈ A) (hc : A.card = 2) :
    ∃ y, y ≠ x ∧ A = {x,y} := by
  have he : (A.erase x).card = 1 := by have h := Finset.card_erase_add_one hx; omega
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp he
  have hym : y ∈ A.erase x := by rw [hy]; simp
  refine ⟨y,(Finset.mem_erase.mp hym).1,?_⟩
  calc
    A = insert x (A.erase x) := (Finset.insert_erase hx).symm
    _ = {x,y} := by rw [hy]

/-- The two incident dimer endpoints are distinct, even if either is irregular. -/
theorem regular_support_shape {I : State} {x : ℕ} (hx : I.Regular x) :
    ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ I.support x = {{x},{x,y},{x,z}} := by
  have hsingleton : ({x}:Row) ∈ I.support x := mem_support.mpr ⟨hx.2.2.1,by simp⟩
  have he : ((I.support x).erase {x}).card = 2 := by
    have h := Finset.card_erase_add_one hsingleton
    have hc := hx.2.1
    change (I.support x).card = 3 at hc
    omega
  obtain ⟨A,B,hAB,hrows⟩ := Finset.card_eq_two.mp he
  have hAm : A ∈ (I.support x).erase {x} := by rw [hrows]; simp
  have hBm : B ∈ (I.support x).erase {x} := by rw [hrows]; simp
  obtain ⟨hAn,hAp⟩ := Finset.mem_erase.mp hAm
  obtain ⟨hBn,hBp⟩ := Finset.mem_erase.mp hBm
  obtain ⟨y,hy,hAy⟩ := dimer_shape (mem_support.mp hAp).2 (hx.2.2.2 A hAp hAn)
  obtain ⟨z,hz,hBz⟩ := dimer_shape (mem_support.mp hBp).2 (hx.2.2.2 B hBp hBn)
  have hyz : y ≠ z := by intro heq; apply hAB; rw [hAy,hBz,heq]
  refine ⟨y,z,hy,hz,hyz,?_⟩
  calc
    I.support x = insert {x} ((I.support x).erase {x}) := (Finset.insert_erase hsingleton).symm
    _ = _ := by rw [hrows,hAy,hBz]

abbrev RegularVertex (I : State) := {x // x ∈ I.regularItems}

noncomputable def regularGraph (I : State) : SimpleGraph I.RegularVertex where
  Adj v w := v.val ≠ w.val ∧ ({v.val,w.val}:Row) ∈ I.rows
  symm := by intro v w h; exact ⟨h.1.symm,by simpa [Finset.pair_comm] using h.2⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

@[simp] theorem regularGraph_adj {I : State} {v w : I.RegularVertex} :
    I.regularGraph.Adj v w ↔ v.val ≠ w.val ∧ ({v.val,w.val}:Row) ∈ I.rows := Iff.rfl

/-- All neighbors of a regular vertex use its two specified dimer endpoints. -/
theorem regularGraph_neighbors {I : State} (v : I.RegularVertex) :
    ∃ y z, y ≠ z ∧ ∀ w : I.RegularVertex, I.regularGraph.Adj v w → w.val = y ∨ w.val = z := by
  obtain ⟨y,z,hy,hz,hyz,hs⟩ := regular_support_shape (mem_regularItems.mp v.property)
  refine ⟨y,z,hyz,?_⟩
  intro w hw
  have hp : ({v.val,w.val}:Row) ∈ I.support v.val := mem_support.mpr ⟨hw.2,by simp⟩
  rw [hs] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with he | he | he
  · have hm : w.val ∈ ({v.val}:Row) := he ▸ (by simp : w.val ∈ ({v.val,w.val}:Row))
    exact False.elim (hw.1 (Finset.mem_singleton.mp hm).symm)
  · have hm : w.val ∈ ({v.val,y}:Row) := he ▸ (by simp : w.val ∈ ({v.val,w.val}:Row))
    have hmy : w.val = y := by simpa using (Finset.mem_insert.mp hm).resolve_left hw.1.symm
    exact Or.inl (by simpa using hmy)
  · have hm : w.val ∈ ({v.val,z}:Row) := he ▸ (by simp : w.val ∈ ({v.val,w.val}:Row))
    have hmz : w.val = z := by simpa using (Finset.mem_insert.mp hm).resolve_left hw.1.symm
    exact Or.inr (by simpa using hmz)

/-- A regular component is a finite graph of maximum degree two. -/
theorem regularGraph_degree_le_two {I : State} (v : I.RegularVertex) :
    I.regularGraph.degree v ≤ 2 := by
  classical
  obtain ⟨y,z,hyz,hn⟩ := regularGraph_neighbors v
  have hsub : (I.regularGraph.neighborFinset v).image Subtype.val ⊆ ({y,z}:Finset ℕ) := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    simpa using hn w (by simpa using hw)
  calc
    I.regularGraph.degree v = (I.regularGraph.neighborFinset v).card := rfl
    _ = ((I.regularGraph.neighborFinset v).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ({y,z}:Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := by simp [hyz]


/-- Covering one endpoint of an available dimer forces its regular other endpoint
to be covered before a nonfailed phase frontier can be reached. -/
theorem regular_neighbor_covered {I : State} {S : Finset Row} {x y : ℕ}
    (hy : I.Regular y) (hrow : ({x,y}:Row) ∈ I.rows)
    (hx : x ∈ covered S) (hfront : (I.select S).HighFrontier) : y ∈ covered S := by
  by_contra hnot
  have hyS : y ∈ (I.select S).items := Finset.mem_sdiff.mpr ⟨hy.1,hnot⟩
  have hhi := hfront y hyS
  have hedgem : ({x,y}:Row) ∈ I.support y := mem_support.mpr ⟨hrow,by simp⟩
  have hsub : (I.select S).support y ⊆ (I.support y).erase {x,y} := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,I.support_reduce_subset (covered S) y hA⟩
    intro heq
    have hd := (mem_reduce_rows.mp (mem_support.mp hA).1).2
    have hxA : x ∈ A := by rw [heq]; simp
    exact Finset.disjoint_left.mp hd hxA hx
  have hle := Finset.card_le_card hsub
  have hc := Finset.card_erase_add_one hedgem
  have h3 := hy.2.1
  change (I.support y).card = 3 at h3
  change 3 ≤ ((I.select S).support y).card at hhi
  omega

/-- Every regular item in the root's connected component is covered at any
nonfailed frontier that has already covered the root. -/
theorem regular_reachable_covered {I : State} {S : Finset Row}
    (hfront : (I.select S).HighFrontier) {v w : I.RegularVertex}
    (hr : I.regularGraph.Reachable v w) (hv : v.val ∈ covered S) :
    w.val ∈ covered S := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hv
  | @cons v z w hvz p ih =>
    apply ih
    exact regular_neighbor_covered (mem_regularItems.mp z.property) hvz.2 hv hfront

theorem regular_component_covered {I : State} {S : Finset Row}
    (hfront : (I.select S).HighFrontier) (C : I.regularGraph.ConnectedComponent)
    (v w : C) (hv : v.val.val ∈ covered S) : w.val.val ∈ covered S :=
  regular_reachable_covered hfront (C.reachable_of_mem_supp v.property w.property) hv

end State

namespace RegularGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- In a maximum-degree-two graph, an internal vertex of a simple path has no
additional neighbors. The path has already used both available incidences. -/
theorem internal_neighbors_eq (G : SimpleGraph V) (hdeg : ∀ v, G.degree v ≤ 2)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) {i : ℕ}
    (hi : i ≠ 0) (hil : i < p.length) :
    p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
  apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
  rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi hil]
  simpa only [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset_def,
    SimpleGraph.card_neighborFinset_eq_degree] using hdeg (p.getVert i)

/-- Every component of a finite graph of maximum degree two admits a spanning
simple path. An additional edge, if present, can only close its endpoints. -/
theorem exists_spanning_path (G : SimpleGraph V) (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w : V, w ∈ p.support := by
  classical
  letI : Nonempty V := hconn.nonempty
  obtain ⟨u,v,p,hp,hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hclosed : ∀ z ∈ p.support, ∀ w, G.Adj z w → w ∈ p.support := by
    intro z hz w hzw
    by_cases hzu : z = u
    · subst z
      by_contra hw
      have hh := hmax w v (p.cons hzw.symm) (hp.cons hw)
      simp only [SimpleGraph.Walk.length_cons] at hh
      omega
    by_cases hzv : z = v
    · subst z
      by_contra hw
      have hh := hmax u w (p.concat hzw) (hp.concat hw hzw)
      simp only [SimpleGraph.Walk.length_concat] at hh
      omega
    obtain ⟨i,hi,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have hi0 : i ≠ 0 := by intro he; subst i; simp at hi; exact hzu hi.symm
    have hil' : i < p.length := by
      by_contra hh
      have he : i = p.length := by omega
      subst i
      simp at hi
      exact hzv hi.symm
    have hnei := internal_neighbors_eq G hdeg p hp hi0 hil'
    have hpath : p.toSubgraph.Adj z w := by
      rw [← hi]
      change w ∈ p.toSubgraph.neighborSet (p.getVert i)
      rw [hnei]
      simpa only [hi] using hzw
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hpath.symm)
  have hreach : ∀ {a b : V}, G.Reachable a b → a ∈ p.support → b ∈ p.support := by
    intro a b hr ha
    obtain ⟨q⟩ := hr
    induction q with
    | nil => exact ha
    | cons hab q ih => exact ih (hclosed _ ha _ hab)
  exact ⟨u,v,p,hp,fun w => hreach (hconn.preconnected u w) p.start_mem_support⟩

theorem internal_neighbors_eq_of_ne (G : SimpleGraph V) (hdeg : ∀ v, G.degree v ≤ 2)
    {u v z : V} (p : G.Walk u v) (hp : p.IsPath) (hz : z ∈ p.support)
    (hzu : z ≠ u) (hzv : z ≠ v) :
    p.toSubgraph.neighborSet z = G.neighborSet z := by
  obtain ⟨i,hi,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have hi0 : i ≠ 0 := by intro he; subst i; simp at hi; exact hzu hi.symm
  have hil' : i < p.length := by
    by_contra hh
    have he : i = p.length := by omega
    subst i
    simp at hi
    exact hzv hi.symm
  simpa only [hi] using internal_neighbors_eq G hdeg p hp hi0 hil'

/-- A spanning path can have no chords except an edge between its endpoints. -/
theorem spanning_path_edge_cases (G : SimpleGraph V) (hdeg : ∀ v, G.degree v ≤ 2)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hall : ∀ w, w ∈ p.support)
    {z w : V} (hzw : G.Adj z w) :
    p.toSubgraph.Adj z w ∨ (z=u ∧ w=v) ∨ (z=v ∧ w=u) := by
  by_cases hzu : z=u
  · subst z
    by_cases hwv : w=v
    · exact Or.inr (Or.inl ⟨rfl,hwv⟩)
    have hwu : w ≠ u := hzw.ne.symm
    have hn := internal_neighbors_eq_of_ne G hdeg p hp (hall w) hwu hwv
    left
    apply SimpleGraph.Subgraph.Adj.symm
    change u ∈ p.toSubgraph.neighborSet w
    rw [hn]
    exact hzw.symm
  by_cases hzv : z=v
  · subst z
    by_cases hwu : w=u
    · exact Or.inr (Or.inr ⟨rfl,hwu⟩)
    have hwv : w ≠ v := hzw.ne.symm
    have hn := internal_neighbors_eq_of_ne G hdeg p hp (hall w) hwu hwv
    left
    apply SimpleGraph.Subgraph.Adj.symm
    change v ∈ p.toSubgraph.neighborSet w
    rw [hn]
    exact hzw.symm
  · have hn := internal_neighbors_eq_of_ne G hdeg p hp (hall z) hzu hzv
    left
    change w ∈ p.toSubgraph.neighborSet z
    rw [hn]
    exact hzw

/-- A cycle containing every vertex exhausts a graph of maximum degree two. -/
theorem cycle_spanningCoe_eq (G : SimpleGraph V) (hdeg : ∀ v, G.degree v ≤ 2)
    {u : V} (p : G.Walk u u) (hp : p.IsCycle) (hall : ∀ w, w ∈ p.support) :
    G = p.toSubgraph.spanningCoe := by
  ext v w
  have hn : p.toSubgraph.neighborSet v = G.neighborSet v := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two (hall v)]
    simpa only [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset_def,
      SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
  change w ∈ G.neighborSet v ↔ w ∈ p.toSubgraph.neighborSet v
  rw [hn]

/-- A connected finite graph of maximum degree two is exactly a path (including
an isolated vertex) or exactly a cycle. Both alternatives include every vertex. -/
theorem connected_path_or_cycle (G : SimpleGraph V) (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    (∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ G = p.toSubgraph.spanningCoe ∧
      ∀ w, w ∈ p.support) ∨
    (∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ G = p.toSubgraph.spanningCoe ∧
      ∀ w, w ∈ p.support) := by
  classical
  obtain ⟨u,v,p,hp,hall⟩ := exists_spanning_path G hconn hdeg
  by_cases hc : G.Adj v u ∧ ¬ p.toSubgraph.Adj v u
  · let q := p.cons hc.1
    have hq : q.IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff p hc.1).mpr
      exact ⟨hp,by simpa only [← SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] using hc.2⟩
    have hqall : ∀ w, w ∈ q.support := by intro w; simp [q, hall w]
    exact Or.inr ⟨v,q,hq,cycle_spanningCoe_eq G hdeg q hq hqall,hqall⟩
  · left
    refine ⟨u,v,p,hp,?_,hall⟩
    ext z w
    constructor
    · intro hzw
      rcases spanning_path_edge_cases G hdeg p hp hall hzw with hh | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hh
      · have hrev := hzw.symm
        have hh : p.toSubgraph.Adj w z := by tauto
        exact hh.symm
      · have hh : p.toSubgraph.Adj z w := by tauto
        exact hh
    · exact fun h => h.adj_sub

/-- Degrees inside a component of the regular graph equal their original degrees. -/
theorem component_degree_le_two (I : State) (C : I.regularGraph.ConnectedComponent) (v : C) :
    C.toSimpleGraph.degree v ≤ 2 := by
  classical
  let f : C.toSimpleGraph.neighborSet v → I.regularGraph.neighborSet v.val :=
    fun w => ⟨w.val.val,w.property⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w => w.val) hab
  have hc := Fintype.card_le_of_injective f hi
  rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at hc
  exact hc.trans (State.regularGraph_degree_le_two v.val)

theorem regular_component_path_or_cycle (I : State) (C : I.regularGraph.ConnectedComponent) :
    (∃ (u v : C) (p : C.toSimpleGraph.Walk u v), p.IsPath ∧
      C.toSimpleGraph = p.toSubgraph.spanningCoe ∧ ∀ w, w ∈ p.support) ∨
    (∃ (u : C) (p : C.toSimpleGraph.Walk u u), p.IsCycle ∧
      C.toSimpleGraph = p.toSubgraph.spanningCoe ∧ ∀ w, w ∈ p.support) := by
  classical
  exact connected_path_or_cycle C.toSimpleGraph C.connected_toSimpleGraph (component_degree_le_two I C)

end RegularGraph
end AlgorithmX
