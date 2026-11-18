import AlgorithmX.PhaseCost
import AlgorithmX.SearchTree

/-! # Cutting an actual complete search tree at its next high-degree frontier -/
namespace AlgorithmX
open State

/-- A search subtree bundled with its starting state. Lists of these bundles
preserve occurrences, even when several continuations have the same state. -/
abbrev LocatedTree := Σ I : State, SearchTree I

namespace SearchTree

private theorem high_of_not_low {I : State} {x : ℕ} (hm : I.Minimum x)
    (hz : I.degree x ≠ 0) (hl : ¬ (I.degree x = 1 ∨ I.degree x = 2)) : I.HighFrontier := by
  intro y hy
  have hle := hm.2 y hy
  omega

noncomputable def phasePrefix {I : State} : SearchTree I → PhaseTree I
  | .success I he => PhaseTree.stop I (by intro x hx; simp [he] at hx)
  | .branch I x hm children =>
    if hz : I.degree x = 0 then PhaseTree.fail I x hm.1 hz
    else if hl : I.degree x = 1 ∨ I.degree x = 2 then
      PhaseTree.branch I x hm hl (fun A => (children A).phasePrefix)
    else PhaseTree.stop I (high_of_not_low hm hz hl)

noncomputable def afterPhase {I : State} : SearchTree I → List LocatedTree
  | .success I he => [⟨I,.success I he⟩]
  | .branch I x hm children =>
    if I.degree x = 0 then []
    else if I.degree x = 1 ∨ I.degree x = 2 then
      (Finset.univ : Finset {A // A∈I.support x}).toList.flatMap fun A =>
        (children A).afterPhase
    else [⟨I,.branch I x hm children⟩]

/-- Exact equality of frontier state lists, including all tree multiplicities. -/
theorem afterPhase_states {I : State} (t : SearchTree I) :
    t.afterPhase.map (fun s => s.1) = t.phasePrefix.frontiers.map (fun p => p.2) := by
  induction t with
  | success I he => simp [afterPhase,phasePrefix,PhaseTree.frontiers]
  | branch I x hm children ih =>
    by_cases hz : I.degree x = 0
    · simp [afterPhase,phasePrefix,hz,PhaseTree.frontiers]
    · by_cases hl : I.degree x = 1 ∨ I.degree x = 2
      · simp only [afterPhase,phasePrefix,if_neg hz,dif_neg hz,if_pos hl,dif_pos hl,
          PhaseTree.frontiers,List.map_flatMap,List.map_map,Function.comp_def]
        apply congrArg (fun f => Finset.univ.toList.flatMap f)
        funext A
        exact ih A
      · simp [afterPhase,phasePrefix,hz,hl,PhaseTree.frontiers]

private theorem sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The low-degree prefix and the true continuation subtrees pay for every
call. Frontier calls may be counted twice, which only strengthens the bound. -/
theorem nodes_le_phase_and_continuations {I : State} (t : SearchTree I) :
    t.nodes ≤ t.phasePrefix.calls + (t.afterPhase.map (fun s => s.2.nodes)).sum := by
  induction t with
  | success I he => simp [nodes,phasePrefix,afterPhase,PhaseTree.calls]
  | branch I x hm children ih =>
    by_cases hz : I.degree x = 0
    · have he : I.support x = ∅ := Finset.card_eq_zero.mp hz
      letI : IsEmpty {A // A∈I.support x} := ⟨by intro A; have h:=A.property; simpa [he] using h⟩
      simp [nodes,phasePrefix,afterPhase,hz,PhaseTree.calls]
    · by_cases hl : I.degree x = 1 ∨ I.degree x = 2
      · simp only [nodes,phasePrefix,afterPhase,if_neg hz,dif_neg hz,if_pos hl,dif_pos hl,
          PhaseTree.calls,List.map_flatMap,sum_flatMap_nat,Finset.sum_map_toList]
        have hs := Finset.sum_le_sum (fun A (_ : A∈Finset.univ) => ih A)
        rw [Finset.sum_add_distrib] at hs
        omega
      · simp [phasePrefix,afterPhase,hz,hl,PhaseTree.calls]

/-- Every true continuation starts at a nonfailed high-degree frontier. -/
theorem afterPhase_high {I : State} (t : SearchTree I) {s : LocatedTree}
    (hs : s ∈ t.afterPhase) : s.1.HighFrontier := by
  have hm : s.1 ∈ t.afterPhase.map (fun s => s.1) := List.mem_map.mpr ⟨s,hs,rfl⟩
  rw [t.afterPhase_states] at hm
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
  exact heq ▸ (t.phasePrefix.frontier_properties hp).2.2

/-- A continuation has no more rows than the original state. -/
theorem afterPhase_rows_le {I : State} (t : SearchTree I) {s : LocatedTree}
    (hs : s ∈ t.afterPhase) : s.1.rows.card ≤ I.rows.card := by
  have hm : s.1 ∈ t.afterPhase.map (fun s => s.1) := List.mem_map.mpr ⟨s,hs,rfl⟩
  rw [t.afterPhase_states] at hm
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
  have hres := (t.phasePrefix.frontier_properties hp).2.1
  rw [←heq,hres]
  exact Finset.card_le_card (I.reduce_rows_subset (covered p.1))

theorem afterPhase_wellFormed {I : State} (hI : I.WellFormed) (t : SearchTree I)
    {s : LocatedTree} (hs : s ∈ t.afterPhase) : s.1.WellFormed := by
  have hm : s.1 ∈ t.afterPhase.map (fun s => s.1) := List.mem_map.mpr ⟨s,hs,rfl⟩
  rw [t.afterPhase_states] at hm
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
  have hres := (t.phasePrefix.frontier_properties hp).2.1
  rw [←heq,hres]
  exact I.reduce_wellFormed hI (covered p.1)

/-- The exponential mass of actual continuation subtrees is bounded by the
already formalized maximal phase capacity. -/
theorem afterPhase_mass_le (w : State → ℝ) {I : State} (t : SearchTree I) :
    (t.afterPhase.map (fun s => w s.1)).sum ≤ phaseCapacity w I := by
  have he : t.afterPhase.map (fun s => w s.1) =
      t.phasePrefix.frontiers.map (fun p => w p.2) := by
    have h := congrArg (fun l : List State => l.map w) t.afterPhase_states
    simpa only [List.map_map,Function.comp_def] using h
  rw [he]
  have h := phase_mass_le_capacity w t.phasePrefix
  simpa [PhaseTree.restricted] using h

end SearchTree
end AlgorithmX
