import AlgorithmX.PathPatterns

namespace AlgorithmX

private def endEdge (xs : List ℕ) (v : ℕ) : Finset Row :=
  match xs.getLast? with
  | none => ∅
  | some w => {{w,v}}

theorem pathOptions_append_last (xs : List ℕ) (v : ℕ) :
    pathOptions (xs ++ [v]) = insert {v} (pathOptions xs ∪ endEdge xs v) := by
  induction xs with
  | nil => simp [pathOptions,endEdge]
  | cons x xs ih =>
    cases xs with
    | nil =>
      ext A
      simp [pathOptions,endEdge]
      tauto
    | cons y ys =>
      change insert {x} (insert {x,y} (pathOptions ((y :: ys) ++ [v]))) = _
      rw [ih]
      ext A
      simp [pathOptions,endEdge]
      tauto

theorem pathOptions_reverse (xs : List ℕ) : pathOptions xs.reverse = pathOptions xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.reverse_cons, pathOptions_append_last, ih]
    cases xs with
    | nil => simp [pathOptions,endEdge]
    | cons w ys =>
      ext A
      simp [pathOptions,endEdge,Finset.pair_comm w v]

theorem pathState_reverse (xs : List ℕ) : pathState xs.reverse = pathState xs := by
  apply State.ext
  · simp [pathState]
  · exact pathOptions_reverse xs

/-- Right-to-left enumeration covers exactly the same actual path instances. -/
theorem cover_mem_reverse_patterns (xs : List ℕ) (hn : xs.Nodup)
    (C : Finset Row) (hC : (pathState xs).IsCover C) : C ∈ pathPatterns xs.reverse := by
  apply cover_mem_pathPatterns xs.reverse (List.nodup_reverse.mpr hn) C
  simpa only [pathState_reverse] using hC

theorem path_reduce_last_singleton (xs : List ℕ) (v : ℕ) (hn : (xs ++ [v]).Nodup) :
    (pathState (xs ++ [v])).reduce {v} = pathState xs := by
  have hn' : (v :: xs.reverse).Nodup := by simpa using (List.nodup_reverse.mpr hn)
  have he := path_reduce_singleton v xs.reverse hn'
  have hs : pathState (v :: xs.reverse) = pathState (xs ++ [v]) := by
    rw [← pathState_reverse (xs ++ [v])]
    simp
  rw [hs, pathState_reverse] at he
  exact he

end AlgorithmX
