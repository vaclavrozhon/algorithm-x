import AlgorithmX.Selections
import AlgorithmX.Neighborhood
import AlgorithmX.LowDegreeLocal
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation

/-!
# Degree-two components and their two possible assignments

The graph's vertices are available rows. Two distinct rows are adjacent when
they are exactly the support of a degree-two item. A selection reaching a
nonfailed frontier must choose exactly one endpoint of every edge.
-/
namespace AlgorithmX.State

/-- Adjacency in the graph of degree-two supports. -/
def TwoAdjacent (I : State) (A B : Row) : Prop :=
  A ≠ B ∧ ∃ x ∈ I.items, I.support x = {A,B}

/-- Restriction of that adjacency relation to a finite row set. -/
def TwoAdjacentWithin (I : State) (C : Finset Row) (A B : Row) : Prop :=
  A ∈ C ∧ B ∈ C ∧ I.TwoAdjacent A B

/-- An assignment chooses exactly one endpoint of every edge in `C`. -/
def TwoAssignment (I : State) (C S : Finset Row) : Prop :=
  S ⊆ C ∧ ∀ A ∈ C, ∀ B ∈ C, I.TwoAdjacent A B → (A ∈ S ↔ B ∉ S)

/-- The finite set of all edge assignments on `C`. -/
noncomputable def twoAssignments (I : State) (C : Finset Row) : Finset (Finset Row) := by
  classical
  exact C.powerset.filter (I.TwoAssignment C)

@[simp] theorem mem_twoAssignments {I : State} {C S : Finset Row} :
    S ∈ I.twoAssignments C ↔ I.TwoAssignment C S := by
  classical
  simp only [twoAssignments, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1,h⟩⟩

/-- A nonfailed phase frontier covers every initial degree-two item, hence
selects exactly one of its available rows. -/
theorem selection_two_adjacent_xor {I : State} {S : Finset Row} {A B : Row}
    (hS : I.IsSelection S) (hfront : (I.select S).HighFrontier)
    (hadj : I.TwoAdjacent A B) : A ∈ S ↔ B ∉ S := by
  obtain ⟨hne,x,hx,hsupp⟩ := hadj
  have hxA : x ∈ A := (mem_support.mp (show A ∈ I.support x by rw [hsupp]; simp)).2
  have hxB : x ∈ B := (mem_support.mp (show B ∈ I.support x by rw [hsupp]; simp)).2
  have hdeg : I.degree x ≤ 2 := by simp [degree,hsupp,hne]
  have hcovered : x ∈ covered S :=
    covered_of_low_degree_frontier (C := ∅) (Finset.empty_subset _) hfront
      (by simpa using hx) (by simpa using hdeg)
  obtain ⟨D,hD,hxD⟩ := mem_covered.mp hcovered
  have hDs : D ∈ I.support x := mem_support.mpr ⟨hS.1 hD,hxD⟩
  rw [hsupp] at hDs
  have hone : A ∈ S ∨ B ∈ S := by
    rcases Finset.mem_insert.mp hDs with hDA | hDB
    · exact Or.inl (hDA ▸ hD)
    · have hDB' : D = B := by simpa using hDB
      exact Or.inr (hDB' ▸ hD)
  have hnot : ¬ (A ∈ S ∧ B ∈ S) := by
    rintro ⟨ha,hb⟩
    exact Finset.disjoint_left.mp (hS.2 ha hb hne) hxA hxB
  tauto

/-- Restrict a frontier selection to a component's row set. -/
theorem frontier_twoAssignment {I : State} {C S : Finset Row}
    (hS : I.IsSelection S) (hfront : (I.select S).HighFrontier) :
    I.TwoAssignment C (S ∩ C) := by
  constructor
  · exact Finset.inter_subset_right
  · intro A ha B hb hadj
    have h := selection_two_adjacent_xor hS hfront hadj
    simpa only [Finset.mem_inter,ha,hb,and_true] using h

/-- Agreement at one vertex propagates along any path. -/
theorem twoAssignment_agree_reachable {I : State} {C S T : Finset Row} {A B : Row}
    (hS : I.TwoAssignment C S) (hT : I.TwoAssignment C T)
    (hpath : Relation.ReflTransGen (I.TwoAdjacentWithin C) A B)
    (hA : A ∈ S ↔ A ∈ T) : B ∈ S ↔ B ∈ T := by
  induction hpath with
  | refl => exact hA
  | @tail B D hpath hBD ih =>
    obtain ⟨hb,hd,hadj⟩ := hBD
    have hs := hS.2 B hb D hd hadj
    have ht := hT.2 B hb D hd hadj
    tauto

/-- On a connected row set, an assignment is determined by the choice at one root. -/
theorem twoAssignment_eq_of_root {I : State} {C S T : Finset Row} {A : Row}
    (hS : I.TwoAssignment C S) (hT : I.TwoAssignment C T)
    (hconn : ∀ B ∈ C, Relation.ReflTransGen (I.TwoAdjacentWithin C) A B)
    (hA : A ∈ S ↔ A ∈ T) : S = T := by
  apply Finset.ext
  intro B
  by_cases hb : B ∈ C
  · exact twoAssignment_agree_reachable hS hT (hconn B hb) hA
  · have hbs : B ∉ S := fun h => hb (hS.1 h)
    have hbt : B ∉ T := fun h => hb (hT.1 h)
    tauto

/-- Every connected component has at most two assignments, including components
whose extra intersections make one or both assignments infeasible. -/
theorem twoAssignments_card_le_two (I : State) (C : Finset Row) (A : Row)
    (hconn : ∀ B ∈ C, Relation.ReflTransGen (I.TwoAdjacentWithin C) A B) :
    (I.twoAssignments C).card ≤ 2 := by
  classical
  have hinj : (↑(I.twoAssignments C) : Set (Finset Row)).InjOn
      (fun S => decide (A ∈ S)) := by
    intro S hs T ht heq
    apply twoAssignment_eq_of_root (mem_twoAssignments.mp hs) (mem_twoAssignments.mp ht) hconn
    by_cases hsA : A ∈ S <;> by_cases htA : A ∈ T <;> simp_all
  have hle := Finset.card_le_card_of_injOn (fun S : Finset Row => decide (A ∈ S))
    (s := I.twoAssignments C) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-- Every row in a component without isolated vertices is removed by any
assignment of its edges. The assertion does not require operational claims
about the order of forced choices. -/
theorem twoAssignment_deletes_component {I : State} {C S : Finset Row}
    (hS : I.TwoAssignment C S)
    (hincident : ∀ A ∈ C, ∃ B ∈ C, I.TwoAdjacent A B) :
    C ⊆ I.neighborhood (covered S) := by
  intro A ha
  obtain ⟨B,hb,hadj⟩ := hincident A ha
  have hxor := hS.2 A ha B hb hadj
  obtain ⟨hne,x,hx,hsupp⟩ := hadj
  have hAs : A ∈ I.support x := by rw [hsupp]; simp
  have hBs : B ∈ I.support x := by rw [hsupp]; simp
  obtain ⟨hAr,hxA⟩ := mem_support.mp hAs
  have hxB := (mem_support.mp hBs).2
  have hcovered : x ∈ covered S := by
    by_cases has : A ∈ S
    · exact mem_covered.mpr ⟨A,has,hxA⟩
    · have hbs : B ∈ S := by tauto
      exact mem_covered.mpr ⟨B,hbs,hxB⟩
  exact mem_neighborhood.mpr ⟨hAr, fun h => Finset.disjoint_left.mp h hxA hcovered⟩

/-- Prescribing a component assignment deletes at least the number of component rows. -/
theorem twoAssignment_deleted_card {I : State} {C S : Finset Row}
    (hS : I.TwoAssignment C S)
    (hincident : ∀ A ∈ C, ∃ B ∈ C, I.TwoAdjacent A B) :
    (I.select S).rows.card + C.card ≤ I.rows.card := by
  have hle := Finset.card_le_card (twoAssignment_deletes_component hS hincident)
  have hpart := reduce_card_add_neighborhood_card I (covered S)
  change (I.reduce (covered S)).rows.card + C.card ≤ I.rows.card
  omega

/-- The component prescription taken from a nonfailed frontier is legal and
removes the entire component. -/
theorem frontier_component_prescription {I : State} {C S : Finset Row}
    (hS : I.IsSelection S) (hfront : (I.select S).HighFrontier)
    (hincident : ∀ A ∈ C, ∃ B ∈ C, I.TwoAdjacent A B) :
    I.IsSelection (S ∩ C) ∧ I.TwoAssignment C (S ∩ C) ∧
      (I.select (S ∩ C)).rows.card + C.card ≤ I.rows.card := by
  have ha := frontier_twoAssignment (C := C) hS hfront
  exact ⟨selection_subset hS Finset.inter_subset_left, ha,
    twoAssignment_deleted_card ha hincident⟩

theorem TwoAdjacent.symm {I : State} {A B : Row} (h : I.TwoAdjacent A B) :
    I.TwoAdjacent B A := by
  obtain ⟨hne,x,hx,hs⟩ := h
  exact ⟨Ne.symm hne,x,hx,hs.trans (Finset.pair_comm A B)⟩

/-- Two distinct neighbors of one vertex give a connected three-row set with
no isolated vertex. Only this small set is needed for the phase discount. -/
theorem two_edges_triple {I : State} {A B D : Row}
    (hab : I.TwoAdjacent A B) (had : I.TwoAdjacent A D) (hbd : B ≠ D) :
    ∃ C : Finset Row, ∃ root : Row, C.card = 3 ∧
      (∀ E ∈ C, Relation.ReflTransGen (I.TwoAdjacentWithin C) root E) ∧
      (∀ E ∈ C, ∃ F ∈ C, I.TwoAdjacent E F) := by
  let C : Finset Row := {A,B,D}
  have ha : A ∈ C := by simp [C]
  have hb : B ∈ C := by simp [C]
  have hd : D ∈ C := by simp [C]
  refine ⟨C,A,?_,?_,?_⟩
  · simp [C,hab.1,had.1,hbd]
  · intro E he
    have cases : E = A ∨ E = B ∨ E = D := by simpa [C] using he
    rcases cases with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨ha,hb,hab⟩
    · exact Relation.ReflTransGen.single ⟨ha,hd,had⟩
  · intro E he
    have cases : E = A ∨ E = B ∨ E = D := by simpa [C] using he
    rcases cases with rfl | rfl | rfl
    · exact ⟨B,hb,hab⟩
    · exact ⟨A,ha,hab.symm⟩
    · exact ⟨A,ha,had.symm⟩

private theorem degree_two_support_other {I : State} {y : ℕ} {B : Row}
    (hB : B ∈ I.support y) (hd : I.degree y = 2) :
    ∃ D, B ≠ D ∧ I.support y = {B,D} := by
  obtain ⟨D,E,hde,hpair⟩ := Finset.card_eq_two.mp hd
  rw [hpair] at hB
  rcases Finset.mem_insert.mp hB with hBD | hBE
  · subst D
    exact ⟨E,hde,hpair⟩
  · have hBE' : B = E := by simpa using hBE
    subst E
    exact ⟨D,Ne.symm hde,hpair.trans (Finset.pair_comm D B)⟩

/-- A degree-two pivot either belongs to a pair component, or already gives
a connected three-row subgraph whose two assignments delete all three rows. -/
theorem pair_or_connected_triple {I : State} {x : ℕ} {B C : Row}
    (hI : I.WellFormed) (hx : x ∈ I.items) (hne : B ≠ C)
    (hs : I.support x = {B,C}) :
    I.PairCondition x B C ∨
    ∃ D : Finset Row, ∃ root : Row, D.card = 3 ∧
      (∀ E ∈ D, Relation.ReflTransGen (I.TwoAdjacentWithin D) root E) ∧
      (∀ E ∈ D, ∃ F ∈ D, I.TwoAdjacent E F) := by
  classical
  by_cases hp : I.PairCondition x B C
  · exact Or.inl hp
  right
  have hex : ∃ y ∈ B ∪ C, I.degree y = 2 ∧ I.support y ≠ I.support x := by
    by_contra hnot
    apply hp
    refine ⟨hs,?_⟩
    intro y hy hd
    by_contra hne
    exact hnot ⟨y,hy,hd,hne⟩
  obtain ⟨y,hy,hdy,hns⟩ := hex
  have hb : B ∈ I.support x := by rw [hs]; simp
  have hc : C ∈ I.support x := by rw [hs]; simp
  have hab : I.TwoAdjacent B C := ⟨hne,x,hx,hs⟩
  rcases Finset.mem_union.mp hy with hyB | hyC
  · have hby : B ∈ I.support y := mem_support.mpr ⟨(mem_support.mp hb).1,hyB⟩
    obtain ⟨D,hbd,hsy⟩ := degree_two_support_other hby hdy
    have hdc : C ≠ D := by
      intro heq
      apply hns
      rw [hsy,hs,heq]
    have hyI := (hI B (mem_support.mp hb).1).2 hyB
    exact two_edges_triple hab ⟨hbd,y,hyI,hsy⟩ hdc
  · have hcy : C ∈ I.support y := mem_support.mpr ⟨(mem_support.mp hc).1,hyC⟩
    obtain ⟨D,hcd,hsy⟩ := degree_two_support_other hcy hdy
    have hdb : B ≠ D := by
      intro heq
      apply hns
      rw [hsy,hs,heq,Finset.pair_comm C D]
    have hyI := (hI C (mem_support.mp hc).1).2 hyC
    exact two_edges_triple hab.symm ⟨hcd,y,hyI,hsy⟩ hdb

end AlgorithmX.State
