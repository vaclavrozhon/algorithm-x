import AlgorithmX.PathPatternValidity
import AlgorithmX.RootPatterns
import AlgorithmX.RegularGraph
import AlgorithmX.Recurrences

/-! # Exact covers of a simple cycle, split by its closing edge -/
namespace AlgorithmX
open State

/-- Close the path `v :: middle ++ [z]` by adding its final-to-first edge. -/
def cycleState (v : ℕ) (middle : List ℕ) (z : ℕ) : State :=
  ⟨(v::middle++[z]).toFinset, insert {v,z} (pathOptions (v::middle++[z]))⟩

def cyclePatterns (v : ℕ) (middle : List ℕ) (z : ℕ) : List (Finset Row) :=
  pathPatterns (v::middle++[z]) ++ (pathPatterns middle).map (insert {v,z})

theorem cyclePatterns_length (v : ℕ) (middle : List ℕ) (z : ℕ) :
    (cyclePatterns v middle z).length = Nat.fib (middle.length+3) + Nat.fib (middle.length+1) := by
  simp [cyclePatterns,pathPatterns_length,Nat.add_assoc]

theorem cycleState_wellFormed (v : ℕ) (middle : List ℕ) (z : ℕ) :
    (cycleState v middle z).WellFormed := by
  intro A hA
  rcases Finset.mem_insert.mp hA with rfl | hA
  · refine ⟨Finset.insert_nonempty _ _,?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [cycleState]
  · exact pathOptions_row hA

/-- Removing the last path vertex leaves precisely the prefix path. -/
theorem path_reduce_last (xs : List ℕ) (z : ℕ) (hn : (xs++[z]).Nodup) :
    (pathState (xs++[z])).reduce {z} = pathState xs := by
  induction xs with
  | nil =>
    apply State.ext <;> simp [pathState,pathOptions,State.reduce]
  | cons v xs ih =>
    have htail : (xs++[z]).Nodup := (List.nodup_cons.mp hn).2
    have hvnot : v∉xs++[z] := (List.nodup_cons.mp hn).1
    have hvz : v≠z := by intro h; subst v; exact hvnot (by simp)
    have hznot : z∉xs := by
      intro hz
      have hnodup := List.nodup_append.mp htail
      exact hnodup.2.2 z hz z (by simp) rfl
    apply State.ext
    · ext x
      simp only [State.reduce_items,pathState,List.toFinset_cons,List.toFinset_append,
        List.toFinset_nil,Finset.notMem_empty,or_false,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      have hzx : z∉xs.toFinset := by simpa using hznot
      constructor
      · rintro ⟨hx,hne⟩
        rcases hx with hx | hx
        · exact hx
        · exact False.elim (hne hx)
      · intro hx
        refine ⟨Or.inl hx,?_⟩
        intro he
        subst x
        rcases hx with hv | hz
        · exact hvz hv.symm
        · exact hzx hz
    · cases xs with
      | nil =>
        change (insert {v} (insert {v,z} {{z}}) : Finset Row).filter (Disjoint · ({z}:Row)) = {{v}}
        ext A
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,
          Finset.disjoint_singleton_right]
        constructor
        · rintro ⟨hA,hd⟩
          rcases hA with rfl | rfl | rfl
          · rfl
          · exact False.elim (hd (by simp))
          · exact False.elim (hd (by simp))
        · rintro rfl
          exact ⟨Or.inl rfl,by simpa using hvz.symm⟩
      | cons w ys =>
        have hwz : w≠z := by
          intro h
          subst w
          exact (List.nodup_cons.mp htail).1 (by simp)
        have hr := congrArg State.rows (ih htail)
        change (pathOptions ((w::ys)++[z])).filter (Disjoint · ({z}:Row)) = pathOptions (w::ys) at hr
        change (insert {v} (insert {v,w} (pathOptions ((w::ys)++[z])))).filter
          (Disjoint · ({z}:Row)) = insert {v} (insert {v,w} (pathOptions (w::ys)))
        have hdv : Disjoint ({v}:Row) {z} := by simp [hvz]
        have hdvw : Disjoint ({v,w}:Row) {z} := by simp [Ne.symm hvz,Ne.symm hwz]
        rw [Finset.filter_insert,if_pos hdv,Finset.filter_insert,if_pos hdvw,hr]

/-- Selecting the closing edge leaves the ordinary interior path. -/
theorem cycle_reduce_closing (v : ℕ) (middle : List ℕ) (z : ℕ)
    (hn : (v::middle++[z]).Nodup) :
    (cycleState v middle z).reduce {v,z} = pathState middle := by
  have he : (cycleState v middle z).reduce {v,z} = (pathState (v::middle++[z])).reduce {v,z} := by
    apply State.ext
    · rfl
    · change (insert {v,z} (pathOptions (v::middle++[z]))).filter (Disjoint · ({v,z}:Row)) =
        (pathOptions (v::middle++[z])).filter (Disjoint · ({v,z}:Row))
      have hd : ¬Disjoint ({v,z}:Row) {v,z} := by simp
      rw [Finset.filter_insert,if_neg hd]
  rw [he,show ({v,z}:Row)={v}∪{z} by simp,State.reduce_union,List.cons_append,
    path_reduce_singleton v (middle++[z]) hn,
    path_reduce_last middle z (List.nodup_cons.mp hn).2]

/-- Every exact cover of the cycle appears in the closing-edge split. -/
theorem cover_mem_cyclePatterns (v : ℕ) (middle : List ℕ) (z : ℕ)
    (hn : (v::middle++[z]).Nodup) {C : Finset Row}
    (hC : (cycleState v middle z).IsCover C) : C∈cyclePatterns v middle z := by
  by_cases he : ({v,z}:Row)∈C
  · apply List.mem_append.mpr
    right
    have ht := State.cover_erase hC he
    rw [cycle_reduce_closing v middle z hn] at ht
    have hnmid : middle.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hn).2).1
    exact List.mem_map.mpr ⟨C.erase {v,z},cover_mem_pathPatterns middle hnmid _ ht,Finset.insert_erase he⟩
  · apply List.mem_append.mpr
    left
    apply cover_mem_pathPatterns _ hn
    refine ⟨⟨?_,hC.1.2⟩,hC.2⟩
    intro A hA
    have hr := hC.1.1 hA
    rcases Finset.mem_insert.mp hr with hwrap | hpath
    · exact False.elim (he (hwrap ▸ hA))
    · exact hpath

/-- Every listed cycle pattern is a legal exact cover. -/
theorem cyclePatterns_isCover (v : ℕ) (middle : List ℕ) (z : ℕ)
    (hn : (v::middle++[z]).Nodup) {C : Finset Row}
    (hC : C∈cyclePatterns v middle z) : (cycleState v middle z).IsCover C := by
  rcases List.mem_append.mp hC with hpath | hwrap
  · have hp := pathPatterns_isCover _ hn hpath
    refine ⟨⟨?_,hp.1.2⟩,hp.2⟩
    intro A hA
    exact Finset.mem_insert_of_mem (hp.1.1 hA)
  · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hwrap
    apply State.cover_insert_reduced (cycleState_wellFormed v middle z) (Finset.mem_insert_self _ _)
    rw [cycle_reduce_closing v middle z hn]
    exact pathPatterns_isCover middle (List.nodup_append.mp (List.nodup_cons.mp hn).2).1 hD

theorem pathOptions_card (xs : List ℕ) (hn : xs.Nodup) :
    (pathOptions xs).card = 2*xs.length-1 := by
  fun_induction pathOptions xs with
  | case1 => simp [pathOptions]
  | case2 v => simp [pathOptions]
  | case3 v w xs ih =>
    have hvnot := (List.nodup_cons.mp hn).1
    have htail := (List.nodup_cons.mp hn).2
    have hvw : v≠w := by intro h; subst v; exact hvnot (by simp)
    have hmono : ({v}:Row)∉pathOptions (w::xs) := by
      intro h
      exact hvnot (List.mem_toFinset.mp ((pathOptions_row h).2 (by simp)))
    have hdimer : ({v,w}:Row)∉pathOptions (w::xs) := by
      intro h
      exact hvnot (List.mem_toFinset.mp ((pathOptions_row h).2 (by simp)))
    have hne : ({v}:Row)≠{v,w} := by
      intro he
      have hw : w∈({v}:Row) := he.symm ▸ (show w∈({v,w}:Row) by simp)
      exact hvw (Finset.mem_singleton.mp hw).symm
    change (insert {v} (insert {v,w} (pathOptions (w::xs)))).card = _
    rw [Finset.card_insert_of_notMem (by simp [hne,hmono]),Finset.card_insert_of_notMem hdimer]
    have hi := ih htail
    simp only [List.length_cons] at hi ⊢
    omega

theorem closing_not_pathOptions (v : ℕ) (middle : List ℕ) (z : ℕ)
    (hn : (v::middle++[z]).Nodup) (hmid : middle≠[]) :
    ({v,z}:Row)∉pathOptions (v::middle++[z]) := by
  cases middle with
  | nil => exact False.elim (hmid rfl)
  | cons w ys =>
    intro hrow
    have hn' : (v::w::(ys++[z])).Nodup := hn
    have hrow' : ({v,z}:Row)∈pathOptions (v::w::(ys++[z])) := hrow
    have hvz : v≠z := by intro h; subst v; exact (List.nodup_cons.mp hn').1 (by simp)
    have hwz : w≠z := by intro h; subst w; exact (List.nodup_cons.mp (List.nodup_cons.mp hn').2).1 (by simp)
    rcases path_first_options hn' hrow' (show v∈({v,z}:Row) by simp) with he | he
    · have hz : z∈({v}:Row) := he ▸ (show z∈({v,z}:Row) by simp)
      exact hvz (Finset.mem_singleton.mp hz).symm
    · have hz : z∈({v,w}:Row) := he ▸ (show z∈({v,z}:Row) by simp)
      rcases Finset.mem_insert.mp hz with hz | hz
      · exact hvz hz.symm
      · exact hwz (Finset.mem_singleton.mp hz).symm

theorem cycleState_rows_card (v : ℕ) (middle : List ℕ) (z : ℕ)
    (hn : (v::middle++[z]).Nodup) (hmid : middle≠[]) :
    (cycleState v middle z).rows.card = 2*(middle.length+2) := by
  change (insert {v,z} (pathOptions (v::middle++[z]))).card = _
  rw [Finset.card_insert_of_notMem (closing_not_pathOptions v middle z hn hmid),pathOptions_card _ hn]
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega

end AlgorithmX
