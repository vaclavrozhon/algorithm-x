import AlgorithmX.RegularAssembly
import AlgorithmX.HighClassification

/-! The strict reserve, with the sole equality configuration exposed as data. -/
namespace AlgorithmX
open State RegularFrame
noncomputable section
attribute [local instance] Classical.propDecidable

structure RegularCycleFrame (I : State) (x : ℕ) where
  v : ℕ
  middle : List ℕ
  z : ℕ
  nodup : (v :: middle ++ [z]).Nodup
  nonempty : middle ≠ []
  rows_subset : (cycleState v middle z).rows ⊆ I.rows
  exclusive : ∀ A ∈ I.rows, (∃ y ∈ (cycleState v middle z).items, y ∈ A) →
    A ∈ (cycleState v middle z).rows
  regular : ∀ y ∈ (cycleState v middle z).items, I.Regular y
  root_mem : x ∈ (cycleState v middle z).items

/-- The concrete isolated cycle underlying a regular connected component. -/
theorem regularCycleFrame_of_component_cycle
    {I : State} (C : I.regularGraph.ConnectedComponent)
    (x : C) {u : C} (p : C.toSimpleGraph.Walk u u) (hp : p.IsCycle)
    (hgraph : C.toSimpleGraph = p.toSubgraph.spanningCoe) (hall : ∀ w, w ∈ p.support) :
    Nonempty (RegularCycleFrame I x.val.val) := by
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
      refine ⟨⟨v.val.val, middle, u.val.val, hn, hmid, ?_, ?_, ?_, ?_⟩⟩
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


theorem RegularCycleFrame.strict_or_four {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (F : RegularCycleFrame I x) :
    rootRatio a I x < Constants.rho ∨ F.middle.length = 2 := by
  by_cases hf : F.middle.length = 2
  · exact Or.inr hf
  left
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hm : 1 ≤ F.middle.length := List.length_pos_iff.mpr F.nonempty
  have heq : ((Nat.fib (F.middle.length+3)+Nat.fib (F.middle.length+1):ℕ):ℝ) *
      (a⁻¹)^(2*(F.middle.length+2)) =
      Recurrences.cycleValue a⁻¹ (F.middle.length-1) := by
    have hlen : F.middle.length = (F.middle.length-1)+1 := by omega
    conv_lhs => rw [hlen]
    simp only [Recurrences.cycleValue, Nat.cast_add]
    rw [show F.middle.length - 1 + 1 + 3 = F.middle.length - 1 + 4 by omega,
      show F.middle.length - 1 + 1 + 1 = F.middle.length - 1 + 2 by omega,
      show 2 * (F.middle.length - 1 + 1 + 2) = 2 * (F.middle.length - 1) + 6 by omega]
    ring
  have hc := Recurrences.cycles_except_four_lt ha0 h8 (F.middle.length-1) (by omega)
  have hb := rootCapacity_cycle_patterns ha h8 hI F.nodup F.nonempty
    F.rows_subset F.exclusive F.regular F.root_mem
  rw [heq] at hb
  apply (div_lt_iff₀ (pow_pos ha0 I.rows.card)).mpr
  exact hb.trans_lt (mul_lt_mul_of_pos_right hc (pow_pos ha0 _))

/-- Every high-degree pivot either has a uniform strict reserve, or belongs
    to an isolated regular four-cycle. -/
theorem high_pivot_strict_or_four {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hk : 3 ≤ I.degree x) :
    rootRatio a I x < Constants.rho ∨
      ∃ F : RegularCycleFrame I x, F.middle.length = 2 := by
  rcases high_pivot_strict_or_regular ha h8 hI hcols hm hk with hs | hr
  · exact Or.inl hs
  let v : I.RegularVertex := ⟨x, mem_regularItems.mpr hr⟩
  let C := I.regularGraph.connectedComponentMk v
  let xv : C := ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  rcases RegularGraph.regular_component_path_or_cycle I C with hpath | hcycle
  · obtain ⟨u,z,p,hp,hgraph,hall⟩ := hpath
    obtain ⟨F⟩ := regularPathFrame_of_component_path C xv p hp hgraph hall
    exact Or.inl (F.rootRatio_lt ha h8 hI hcols (fun y hy => hk.trans (hm.2 y hy)))
  · obtain ⟨u,p,hp,hgraph,hall⟩ := hcycle
    obtain ⟨F⟩ := regularCycleFrame_of_component_cycle C xv p hp hgraph hall
    rcases F.strict_or_four ha h8 hI with hs | hf
    · exact Or.inl hs
    · exact Or.inr ⟨F,hf⟩

/-- The same dichotomy includes unit columns, degree two, and immediate failures. -/
theorem pivot_strict_or_four {a : ℝ} (ha : 1 ≤ a) (h8 : a^8=7)
    {I : State} {x : ℕ} (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) :
    rootRatio a I x < Constants.rho ∨
      (I.HighFrontier ∧ ∃ F : RegularCycleFrame I x, F.middle.length = 2) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  by_cases hz : I.degree x = 0
  · left
    have hs : I.support x = ∅ := Finset.card_eq_zero.mp hz
    simpa [rootRatio,rootCapacity,hs] using Constants.rho_pos
  by_cases hl : I.degree x = 1 ∨ I.degree x = 2
  · left
    have he := phaseCapacity_eq_low_column (exponentialWeight a)
      (fun J => pow_nonneg ha0.le J.rows.card) hm hl
    rw [Finset.sum_coe_sort (I.support x)
      (fun A => phaseCapacity (exponentialWeight a) (I.reduce A))] at he
    have hb := (phaseCapacity_bounds ha h8 I hI).2 ⟨x,hm.1,by omega⟩
    change phaseCapacity (exponentialWeight a) I = rootCapacity a I x at he
    rw [he] at hb
    have hc : Constants.c a < Constants.rho := by
      have hh := (Constants.c_bounds ha0 h8).2
      norm_num [Constants.rho] at *
      linarith
    exact (div_lt_iff₀ (pow_pos ha0 _)).mpr
      (hb.trans_lt (mul_lt_mul_of_pos_right hc (pow_pos ha0 _)))
  have hk : 3 ≤ I.degree x := by omega
  rcases high_pivot_strict_or_four ha h8 hI hcols hm hk with hs | hf
  · exact Or.inl hs
  · exact Or.inr ⟨fun y hy => hk.trans (hm.2 y hy),hf⟩

end
end AlgorithmX
