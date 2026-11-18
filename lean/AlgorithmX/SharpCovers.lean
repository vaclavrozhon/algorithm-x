import AlgorithmX.Final

/-! Successful leaves, and the sharp bound on the number of exact covers. -/
namespace AlgorithmX
open State
namespace SearchTree

def successes {I : State} : SearchTree I → ℕ
  | .success _ _ => 1
  | .branch _ _ _ children => ∑ A, (children A).successes

theorem covers_le_successes {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    I.covers.card ≤ t.successes := by
  have hs : I.covers ⊆ t.solutions := fun C hC => t.cover_mem_solutions hI (mem_covers.mp hC)
  apply (Finset.card_le_card hs).trans
  clear hs hI
  induction t with
  | success I he => simp [solutions,successes]
  | branch I x hm children ih =>
    calc
      _ ≤ ∑ A : {A // A ∈ I.support x},
          ((children A).solutions.image (insert A.val)).card := Finset.card_biUnion_le
      _ ≤ ∑ A : {A // A ∈ I.support x}, (children A).solutions.card :=
        Finset.sum_le_sum (fun A _ => Finset.card_image_le)
      _ ≤ _ := Finset.sum_le_sum (fun A _ => ih A)

private theorem sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem successes_eq_afterPhase {I : State} (t : SearchTree I) :
    t.successes = (t.afterPhase.map (fun s => s.2.successes)).sum := by
  classical
  induction t with
  | success I he => simp [successes,afterPhase]
  | branch I x hm children ih =>
    by_cases hz : I.degree x = 0
    · have he : I.support x = ∅ := Finset.card_eq_zero.mp hz
      letI : IsEmpty {A // A ∈ I.support x} := ⟨by intro A; have h := A.property; simpa [he] using h⟩
      simp [successes,afterPhase,hz]
    · by_cases hl : I.degree x = 1 ∨ I.degree x = 2
      · simp only [successes,afterPhase,if_neg hz,if_pos hl,List.map_flatMap,
          sum_flatMap_nat,List.map_map,Finset.sum_map_toList]
        exact Finset.sum_congr rfl (fun A _ => ih A)
      · simp [afterPhase,hz,hl]

theorem successes_le_weight {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    (t.successes : ℝ) ≤ Constants.alpha ^ I.rows.card := by
  classical
  generalize hn : I.rows.card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rw [←hn]
    cases t with
    | success I he =>
      simpa [successes] using (one_le_pow₀ Constants.alpha_gt_one.le :
        (1 : ℝ) ≤ Constants.alpha ^ I.rows.card)
    | branch I x hm children =>
      have hb (A : {A // A ∈ I.support x}) :
          ((children A).successes : ℝ) ≤ phaseCapacity (exponentialWeight Constants.alpha) (I.reduce A.val) := by
        rw [(children A).successes_eq_afterPhase]
        simp only [Nat.cast_list_sum,List.map_map,Function.comp_def]
        calc
          _ ≤ ((children A).afterPhase.map (fun s => Constants.alpha ^ s.1.rows.card)).sum := by
            apply List.sum_le_sum
            intro s hs
            have hrows := (children A).afterPhase_rows_le hs
            have hlt := reduce_card_lt_of_mem_support A.property
            exact ih _ (by omega)
              ((children A).afterPhase_wellFormed (I.reduce_wellFormed hI A.val) hs) s.2 rfl
          _ ≤ _ := (children A).afterPhase_mass_le (exponentialWeight Constants.alpha)
      calc
        ((SearchTree.branch I x hm children).successes : ℝ) = ∑ A, ((children A).successes : ℝ) := by
          simp [successes]
        _ ≤ ∑ A : {A // A ∈ I.support x},
            phaseCapacity (exponentialWeight Constants.alpha) (I.reduce A.val) :=
          Finset.sum_le_sum (fun A _ => hb A)
        _ ≤ _ := by
          rw [Finset.sum_coe_sort (I.support x)
            (fun A => phaseCapacity (exponentialWeight Constants.alpha) (I.reduce A))]
          exact universal_root_bound Constants.alpha_gt_one.le Constants.alpha_pow_eight I hI x hm

theorem successes_le_phaseCapacity {I : State} (hI : I.WellFormed) (t : SearchTree I) :
    (t.successes : ℝ) ≤ phaseCapacity (exponentialWeight Constants.alpha) I := by
  rw [t.successes_eq_afterPhase]
  simp only [Nat.cast_list_sum,List.map_map,Function.comp_def]
  calc
    _ ≤ (t.afterPhase.map (fun s => Constants.alpha ^ s.1.rows.card)).sum :=
      List.sum_le_sum (fun s hs => s.2.successes_le_weight (t.afterPhase_wellFormed hI hs))
    _ ≤ _ := t.afterPhase_mass_le (exponentialWeight Constants.alpha)

end SearchTree

theorem covers_bound {I : State} (hI : I.WellFormed) :
    (I.covers.card : ℝ) ≤ Constants.alpha ^ I.rows.card := by
  obtain ⟨t⟩ := SearchTree.exists_tree I
  exact (Nat.cast_le.mpr (t.covers_le_successes hI)).trans (t.successes_le_weight hI)

theorem covers_le_rootCapacity {I : State} {x : ℕ} (hI : I.WellFormed) (hm : I.Minimum x) :
    (I.covers.card : ℝ) ≤ rootCapacity Constants.alpha I x := by
  classical
  let children := fun A : {A // A ∈ I.support x} => Classical.choice (SearchTree.exists_tree (I.reduce A.val))
  let t := SearchTree.branch I x hm children
  apply (Nat.cast_le.mpr (t.covers_le_successes hI)).trans
  change ((∑ A, (children A).successes : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sum,rootCapacity,←Finset.sum_coe_sort (I.support x)
    (fun A => phaseCapacity (exponentialWeight Constants.alpha) (I.reduce A))]
  exact Finset.sum_le_sum (fun A _ => (children A).successes_le_phaseCapacity (I.reduce_wellFormed hI A.val))

end AlgorithmX
