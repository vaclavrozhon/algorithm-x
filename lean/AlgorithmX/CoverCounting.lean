import AlgorithmX.SharpCovers
import AlgorithmX.Gadget

namespace AlgorithmX
open State
namespace SearchTree

theorem solution_isCover {I : State} (hI : I.WellFormed) (t : SearchTree I)
    {C : Finset Row} (hC : C ∈ t.solutions) : I.IsCover C := by
  induction t generalizing C with
  | success I he =>
    have hc : C = ∅ := by simpa [solutions] using hC
    subst C
    exact ⟨⟨Finset.empty_subset _,by simp⟩,by simpa using he.symm⟩
  | branch I x hm children ih =>
    simp only [solutions,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image] at hC
    obtain ⟨A,D,hD,rfl⟩ := hC
    exact cover_insert_reduced hI (mem_support.mp A.property).1
      (ih A (I.reduce_wellFormed hI A.val) hD)

theorem solutions_eq_covers {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    t.solutions = I.covers := by
  ext C
  exact ⟨fun h => mem_covers.mpr (t.solution_isCover hI h),
    fun h => t.cover_mem_solutions hI (mem_covers.mp h)⟩

/-- Distinct successful branches cannot enumerate the same exact cover. -/
theorem solutions_card_eq_successes {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    t.solutions.card = t.successes := by
  classical
  induction t with
  | success I he => simp [solutions,successes]
  | branch I x hm children ih =>
    have hnew (A : {A // A ∈ I.support x}) (C : Finset Row) (hC : C ∈ (children A).solutions) :
        A.val ∉ C := by
      intro hAC
      have hsel := (children A).solution_isCover (I.reduce_wellFormed hI A.val) hC
      have hd := (mem_reduce_rows.mp (hsel.1.1 hAC)).2
      exact Finset.disjoint_left.mp hd (mem_support.mp A.property).2 (mem_support.mp A.property).2
    have hdisj : (↑(Finset.univ : Finset {A // A ∈ I.support x}) : Set {A // A ∈ I.support x}).PairwiseDisjoint
        (fun A => (children A).solutions.image (insert A.val)) := by
      intro A _ B _ hab
      apply Finset.disjoint_left.mpr
      intro C hCA hCB
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hCA
      obtain ⟨E,hE,he⟩ := Finset.mem_image.mp hCB
      have hc := cover_insert_reduced hI (mem_support.mp A.property).1
        ((children A).solution_isCover (I.reduce_wellFormed hI A.val) hD)
      have hB : B.val ∈ insert A.val D := he ▸ Finset.mem_insert_self B.val E
      have hne : A.val ≠ B.val := fun h => hab (Subtype.ext h)
      have hd := hc.1.2 (Finset.mem_insert_self _ _) hB hne
      exact Finset.disjoint_left.mp hd (mem_support.mp A.property).2 (mem_support.mp B.property).2
    change (Finset.univ.biUnion (fun A => (children A).solutions.image (insert A.val))).card = _
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.card_image_iff.mpr ?_,ih A (I.reduce_wellFormed hI A.val)]
    intro C hC D hD he
    have hh := congrArg (fun S : Finset Row => S.erase A.val) he
    simpa only [Finset.erase_insert (hnew A C hC),Finset.erase_insert (hnew A D hD)] using hh

theorem covers_card_eq_successes {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    I.covers.card = t.successes := by
  rw [←t.solutions_eq_covers hI]
  exact t.solutions_card_eq_successes hI

@[simp] theorem successes_transport {I J : State} (h : I = J) (t : SearchTree I) :
    (t.transport h).successes = t.successes := by cases h; rfl

theorem exists_eraseItem_same_successes {I : State} (t : SearchTree I) {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) :
    ∃ t' : SearchTree (I.eraseItem y), t'.successes = t.successes := by
  induction t with
  | success I he =>
    refine ⟨.success (I.eraseItem y) ?_,?_⟩
    · simp [State.eraseItem,he]
    · rfl
  | branch I z hz children ih =>
    let e := State.eraseSupportEquiv hxy hd z
    have hc : ∀ A : {A // A ∈ I.support z},
        ∃ t' : SearchTree ((I.reduce A.val).eraseItem y), t'.successes = (children A).successes := by
      intro A
      exact ih A (State.duplicate_reduce hd (State.mem_support.mp A.property).1)
    let chosen : (A : {A // A ∈ I.support z}) → SearchTree ((I.reduce A.val).eraseItem y) :=
      fun A => Classical.choose (hc A)
    have hchosen : ∀ A, (chosen A).successes = (children A).successes :=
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
    simp only [successes]
    calc
      (∑ B, (children' B).successes) = ∑ B, (children (e.symm B)).successes := by
        apply Finset.sum_congr rfl
        intro B _
        simp only [children', successes_transport, hchosen]
      _ = ∑ A, (children A).successes := Equiv.sum_comp e.symm (fun A => (children A).successes)


end SearchTree
theorem State.covers_card_eraseItem {I : State} (hI : I.WellFormed) {x y : ℕ}
    (hxy : x ≠ y) (hd : I.Duplicate x y) :
    (I.eraseItem y).covers.card = I.covers.card := by
  obtain ⟨t⟩ := SearchTree.exists_tree I
  obtain ⟨u,hu⟩ := t.exists_eraseItem_same_successes hxy hd
  rw [u.covers_card_eq_successes (eraseItem_wellFormed hxy hd hI),t.covers_card_eq_successes hI,hu]

end AlgorithmX
