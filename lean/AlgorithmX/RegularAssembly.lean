import AlgorithmX.RegularFrame
import AlgorithmX.PathRowCounts
import AlgorithmX.BoundaryFunctional
import AlgorithmX.BoundaryTable
import AlgorithmX.PathStateGeometry
import AlgorithmX.RegularCycle

/-! From an actual component of the regular-item graph to the concrete boundary
expressions used in the capacity estimate. -/
namespace AlgorithmX
open State RegularFrame
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A concrete maximal regular path and all matrix properties needed for its
boundary estimate. The boundary labels may coincide; its two rows do not. -/
structure RegularPathFrame (I : State) (x : ℕ) where
  xs : List ℕ
  u : ℕ
  z : ℕ
  nodup : xs.Nodup
  nonempty : xs ≠ []
  root_mem : x ∈ xs
  regular : ∀ y ∈ xs, I.Regular y
  u_outside : u ∉ xs
  z_outside : z ∉ xs
  u_irregular : ¬ I.Regular u
  z_irregular : ¬ I.Regular z
  boundary_disjoint : Disjoint (headEdge u xs) (headEdge z xs.reverse)
  rows_eq : I.neighborhood xs.toFinset = boundaryOptions u z xs
  propagation : ∀ S : Finset Row, x ∈ covered S →
    (I.select S).HighFrontier → xs.toFinset ⊆ covered S

theorem headEdge_labels {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (b : ℕ) :
    headEdge b (labels C p) = {{u.val.val,b}} := by
  cases p <;> simp [labels,headEdge,Finset.pair_comm]

theorem headEdge_labels_reverse {I : State} (C : I.regularGraph.ConnectedComponent)
    {u v : C} (p : C.toSimpleGraph.Walk u v) (b : ℕ) :
    headEdge b (labels C p).reverse = {{v.val.val,b}} := by
  rw [← labels_reverse]
  exact headEdge_labels C p.reverse b

/-- Extract a boundary frame from the graph-theoretic path alternative. -/
theorem regularPathFrame_of_component_path {I : State} (C : I.regularGraph.ConnectedComponent)
    (x : C) {u v : C} (p : C.toSimpleGraph.Walk u v) (hp : p.IsPath)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support) :
    Nonempty (RegularPathFrame I x.val.val) := by
  obtain ⟨b₁,b₂,hb₁,hb₂,hbne,hrows⟩ := path_component_frame C p hp hgraph hall
  have hBrow : ({u.val.val,b₁}:Row) ∈ I.rows := by
    have hm : ({u.val.val,b₁}:Row) ∈
        I.rows.filter (fun A => ¬ Disjoint A (labels C p).toFinset) := by rw [hrows]; simp
    exact (Finset.mem_filter.mp hm).1
  have hDrow : ({v.val.val,b₂}:Row) ∈ I.rows := by
    have hm : ({v.val.val,b₂}:Row) ∈
        I.rows.filter (fun A => ¬ Disjoint A (labels C p).toFinset) := by rw [hrows]; simp
    exact (Finset.mem_filter.mp hm).1
  refine ⟨{
    xs := labels C p
    u := b₁
    z := b₂
    nodup := labels_nodup C p hp
    nonempty := labels_nonempty C p
    root_mem := List.mem_map.mpr ⟨x,hall x,rfl⟩
    regular := fun _ hy => labels_regular C p hy
    u_outside := hb₁
    z_outside := hb₂
    u_irregular := outside_boundary_not_regular C p hall hb₁ hBrow
    z_irregular := outside_boundary_not_regular C p hall hb₂ hDrow
    boundary_disjoint := ?_
    rows_eq := ?_
    propagation := ?_ }⟩
  · rw [headEdge_labels,headEdge_labels_reverse]
    simpa using hbne
  · change I.rows.filter (fun A => ¬ Disjoint A (labels C p).toFinset) = _
    rw [hrows]
    unfold boundaryOptions headBoundaryOptions
    rw [pathOptions_reverse,headEdge_labels,headEdge_labels_reverse]
    ext A
    simp [or_comm,or_left_comm,or_assoc]
  · intro S hx hfront y hy
    obtain ⟨w,hw,hwy⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hwy ▸ regular_component_covered hfront C x w hx

namespace RegularPathFrame

theorem deleted_rows {I : State} {x : ℕ} (F : RegularPathFrame I x) :
    (I.reduce F.xs.toFinset).rows.card + (2*F.xs.length+1) = I.rows.card :=
  path_frame_deleted_rows F.u F.z F.xs F.nodup F.nonempty F.u_outside F.z_outside
    F.boundary_disjoint F.rows_eq

theorem rootRatio_le_boundary {a : ℝ} (ha : 0 < a) {I : State} {x : ℕ}
    (F : RegularPathFrame I x) :
    rootRatio a I x ≤ pathBoundaryValue a (I.reduce F.xs.toFinset) F.u F.z F.xs.length := by
  apply rootRatio_le_pathBoundaryValue ha x F.u F.z F.xs F.nodup F.u_outside F.z_outside F.root_mem
  · intro B hB htouch
    rw [←F.rows_eq]
    exact mem_neighborhood.mpr ⟨hB,htouch⟩
  · intro S _ hx hfront
    exact F.propagation S hx hfront
  · exact F.deleted_rows

theorem rootRatio_le_coincident {a : ℝ} (ha : 0 < a) {I : State} {x : ℕ}
    (F : RegularPathFrame I x) (he : F.z = F.u) :
    rootRatio a I x ≤ coincidentBoundaryValue a (I.reduce F.xs.toFinset) F.u F.xs.length := by
  apply rootRatio_le_coincidentBoundaryValue ha x F.u F.xs F.nodup F.u_outside F.root_mem
  · intro B hB htouch
    have hrows := F.rows_eq
    rw [he] at hrows
    rw [←hrows]
    exact mem_neighborhood.mpr ⟨hB,htouch⟩
  · intro S _ hx hfront
    exact F.propagation S hx hfront
  · exact F.deleted_rows


/-- Every concrete maximal regular path has the uniform strict reserve. -/
theorem rootRatio_lt {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7) {I : State} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hhigh : I.HighFrontier)
    (F : RegularPathFrame I x) : rootRatio a I x < Constants.rho := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let J := I.reduce F.xs.toFinset
  have hJ : J.WellFormed := I.reduce_wellFormed hI F.xs.toFinset
  have hu : F.u ∈ J.items := path_frame_boundary_mem hI F.nonempty F.u_outside F.rows_eq
  have hu3 : 3 ≤ I.degree F.u := hhigh F.u (Finset.mem_sdiff.mp hu).1
  by_cases he : F.z = F.u
  · have hf : I.neighborhood F.xs.toFinset = boundaryOptions F.u F.u F.xs := by
      simpa only [he] using F.rows_eq
    have hedges : Disjoint (headEdge F.u F.xs) (headEdge F.u F.xs.reverse) := by
      simpa only [he] using F.boundary_disjoint
    have hlen := path_frame_coincident_length F.nonempty hedges
    have hdrop := path_frame_degree_coincident F.nonempty F.u_outside hedges hf
    have hpos : 1 ≤ J.degree F.u := by dsimp [J]; omega
    apply (F.rootRatio_le_coincident ha0 he).trans_lt
    by_cases htwo : 2 ≤ J.degree F.u
    · exact coincidentBoundaryValue_high_lt ha h8 hJ htwo hlen
    · have hone : J.degree F.u = 1 := by omega
      obtain ⟨B,w,hs,hw,hdw⟩ := path_frame_coincident_forced hI hhigh F.nonempty
        F.u_outside hedges hf F.u_irregular hone
      exact coincidentBoundaryValue_low_lt ha h8 hJ hu hs hw hdw hlen
  · have huz : F.u ≠ F.z := Ne.symm he
    have hfr : I.neighborhood F.xs.reverse.toFinset = boundaryOptions F.z F.u F.xs.reverse := by
      rw [List.toFinset_reverse,F.rows_eq,boundaryOptions_swap]
    have hz : F.z ∈ J.items := by
      simpa only [List.toFinset_reverse] using path_frame_boundary_mem hI
        (by simpa using F.nonempty) (by simpa only [List.mem_reverse] using F.z_outside) hfr
    have hz3 : 3 ≤ I.degree F.z := hhigh F.z (Finset.mem_sdiff.mp hz).1
    have hdropu := path_frame_degree_left F.nonempty F.u_outside huz F.rows_eq
    have hdropz := path_frame_degree_right F.nonempty F.z_outside huz F.rows_eq
    have hdu : 2 ≤ J.degree F.u := by dsimp [J]; omega
    have hdz : 2 ≤ J.degree F.z := by dsimp [J]; omega
    have hlen : 1 ≤ F.xs.length := List.length_pos_iff.mpr F.nonempty
    apply (F.rootRatio_le_boundary ha0).trans_lt
    apply pathBoundaryValue_lt ha h8 hJ hu hz huz hdu hdz
    · exact fun hdu2 hdz2 hd => path_frame_distinct_columns_of_disjoint hcols hhigh F.rows_eq hdu2 hdz2 hd
    · exact path_frame_other_high hhigh F.rows_eq
    · exact fun h2 => path_frame_irregular_left hI F.nonempty F.u_outside huz F.rows_eq F.u_irregular h2
    · exact fun h2 => path_frame_irregular_right hI F.nonempty F.z_outside huz F.rows_eq F.z_irregular h2
    · exact hlen

end RegularPathFrame

/-- Actual regular pivots obey the sharp root budget: their graph component is
an ordered path with a strict boundary reserve, or an isolated regular cycle. -/
theorem rootCapacity_regular_le {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hhigh : I.HighFrontier) (hx : I.Regular x) :
    rootCapacity a I x ≤ a^I.rows.card := by
  classical
  let v : I.RegularVertex := ⟨x,mem_regularItems.mpr hx⟩
  let C := I.regularGraph.connectedComponentMk v
  let xv : C := ⟨v,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  rcases RegularGraph.regular_component_path_or_cycle I C with hpath | hcycle
  · obtain ⟨u,z,p,hp,hgraph,hall⟩ := hpath
    obtain ⟨F⟩ := regularPathFrame_of_component_path C xv p hp hgraph hall
    have hb : rootRatio a I x < Constants.rho := F.rootRatio_lt ha h8 hI hcols hhigh
    have hb1 : rootRatio a I x ≤ 1 := hb.le.trans (by norm_num [Constants.rho])
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
    exact (div_le_one (pow_pos ha0 _)).mp hb1
  · obtain ⟨u,p,hp,hgraph,hall⟩ := hcycle
    exact rootCapacity_regular_cycle_le ha h8 hI C xv p hp hgraph hall

end
end AlgorithmX
