import AlgorithmX.PathPatterns

/-! # Soundness of the recursively enumerated path coverings -/
namespace AlgorithmX
open State

/-- The converse of erasing a selected row from a cover. -/
theorem State.cover_insert_reduced {I : State} {A : Row} {C : Finset Row}
    (hI : I.WellFormed) (hA : A∈I.rows) (hC : (I.reduce A).IsCover C) :
    I.IsCover (insert A C) := by
  refine ⟨selection_insert_of_reduced hA hC.1,?_⟩
  rw [covered_insert,hC.2]
  ext x
  simp only [Finset.mem_union,State.reduce_items,Finset.mem_sdiff]
  constructor
  · rintro (hx | ⟨hx,_⟩)
    · exact (hI A hA).2 hx
    · exact hx
  · intro hx
    by_cases ha : x∈A
    · exact Or.inl ha
    · exact Or.inr ⟨hx,ha⟩

/-- Every listed monomer/dimer pattern on a simple path is an exact cover. -/
theorem pathPatterns_isCover (xs : List ℕ) (hn : xs.Nodup)
    {C : Finset Row} (hC : C∈pathPatterns xs) : (pathState xs).IsCover C := by
  fun_induction pathPatterns xs generalizing C with
  | case1 =>
    have he : C=∅ := by simpa [pathPatterns] using hC
    subst C
    exact ⟨⟨Finset.empty_subset _,by simp⟩,rfl⟩
  | case2 v =>
    have he : C={{v}} := by simpa [pathPatterns] using hC
    subst C
    refine ⟨⟨?_,by simp⟩,?_⟩
    · simp [pathState,pathOptions]
    · simp [covered,pathState]
  | case3 v w xs ih1 ih2 =>
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      apply State.cover_insert_reduced (pathState_wellFormed _) (by simp [pathState,pathOptions])
      rw [path_reduce_singleton v (w::xs) hn]
      exact ih1 (List.nodup_cons.mp hn).2 hD
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      apply State.cover_insert_reduced (pathState_wellFormed _) (by simp [pathState,pathOptions])
      rw [path_reduce_dimer v w xs hn]
      exact ih2 (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 hD

end AlgorithmX
