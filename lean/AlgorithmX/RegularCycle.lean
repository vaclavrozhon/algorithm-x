import AlgorithmX.RegularFrame
import AlgorithmX.CycleCapacity

/-! Concrete cycle extraction from a connected component of the regular graph. -/
namespace AlgorithmX
open State RegularFrame
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Removing a cycle's initial edge gives a simple path containing every vertex.
Its final repeated endpoint becomes the closing dimer of `cycleState`. -/
theorem rootCapacity_regular_cycle_le {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} (hI : I.WellFormed) (C : I.regularGraph.ConnectedComponent)
    (x : C) {u : C} (p : C.toSimpleGraph.Walk u u) (hp : p.IsCycle)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support) :
    rootCapacity a I x.val.val ≤ a^I.rows.card := by
  classical
  have hrows := cycle_component_rows C p hp hgraph hall
  cases p with
  | nil =>
    have hh := hp.three_le_length
    simp at hh
  | @cons u v _ h q =>
    have hq : q.IsPath := (SimpleGraph.Walk.cons_isCycle_iff q h).mp hp |>.1
    have hql : 2 ≤ q.length := by have hh := hp.three_le_length; simp only [SimpleGraph.Walk.length_cons] at hh; omega
    have hallq : ∀ w, w ∈ q.support := by
      intro w
      have hw := hall w
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact q.end_mem_support
      · exact hw
    cases q with
    | nil => simp at hql
    | @cons v w u g r =>
      let middle := r.support.dropLast.map (fun y : C => y.val.val)
      have hxs : labels C (r.cons g) = v.val.val :: middle ++ [u.val.val] := by
        simp only [labels,SimpleGraph.Walk.support_cons,List.map_cons]
        have he := congrArg (List.map (fun y : C => y.val.val)) r.dropLast_support_concat
        simpa only [List.map_append,List.map_singleton] using congrArg (List.cons v.val.val) he.symm
      have hmid : middle ≠ [] := by
        intro he
        have hlen := congrArg List.length he
        simp only [middle,List.length_map,List.length_dropLast,r.length_support,List.length_nil] at hlen
        simp only [SimpleGraph.Walk.length_cons] at hql
        omega
      have hn : (v.val.val :: middle ++ [u.val.val]).Nodup := by
        rw [←hxs]
        exact labels_nodup C (r.cons g) hq
      have hvertices : (labels C ((r.cons g).cons h)).toFinset =
          (cycleState v.val.val middle u.val.val).items := by
        have hu : u.val.val ∈ labels C (r.cons g) := List.mem_map.mpr ⟨u,(r.cons g).end_mem_support,rfl⟩
        change (u.val.val :: labels C (r.cons g)).toFinset = (v.val.val :: middle ++ [u.val.val]).toFinset
        rw [List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr hu),hxs]
      have hoptions : pathOptions (labels C ((r.cons g).cons h)) =
          (cycleState v.val.val middle u.val.val).rows := by
        have hu : ({u.val.val}:Row) ∈ pathOptions (labels C (r.cons g)) :=
          singleton_mem_walk_options _ _ (r.cons g).end_mem_support
        change pathOptions (((r.cons g).cons h).support.map (fun y : C => y.val.val)) = _
        rw [walk_options_cons]
        change insert {u.val.val} (insert {u.val.val,v.val.val} (pathOptions (labels C (r.cons g)))) = _
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hu)]
        change insert {u.val.val,v.val.val} (pathOptions (labels C (r.cons g))) =
          insert {v.val.val,u.val.val} (pathOptions (v.val.val::middle++[u.val.val]))
        rw [hxs,Finset.pair_comm]
      rw [hvertices,hoptions] at hrows
      apply rootCapacity_cycle_le ha h8 hI hn hmid
      · intro A hA
        have hm : A ∈ I.rows.filter (fun A => ¬ Disjoint A (cycleState v.val.val middle u.val.val).items) := by
          rw [hrows]
          exact hA
        exact (Finset.mem_filter.mp hm).1
      · intro A hA ht
        rw [←hrows]
        apply Finset.mem_filter.mpr ⟨hA,?_⟩
        obtain ⟨y,hy,hyA⟩ := ht
        exact Finset.not_disjoint_iff.mpr ⟨y,hyA,hy⟩
      · intro y hy
        have hy' : y ∈ labels C (r.cons g) := by
          change y ∈ (v.val.val :: middle ++ [u.val.val]).toFinset at hy
          rw [←hxs] at hy
          exact List.mem_toFinset.mp hy
        exact labels_regular C (r.cons g) hy'
      · change x.val.val ∈ (v.val.val :: middle ++ [u.val.val]).toFinset
        rw [←hxs]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hallq x,rfl⟩)

end
end AlgorithmX
