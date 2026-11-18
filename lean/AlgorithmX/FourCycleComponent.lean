import AlgorithmX.Gadget
import AlgorithmX.SharpRoot

namespace AlgorithmX
open State

/-- Any four distinct labels extend to an injective relabelling of naturals. -/
theorem four_labels_embedding {a b c d : ℕ} (hn : [a,b,c,d].Nodup) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ f 0=a ∧ f 1=b ∧ f 2=c ∧ f 3=d := by
  let f := fun n : ℕ => if n=0 then a else if n=1 then b else if n=2 then c
    else if n=3 then d else a+b+c+d+n+1
  refine ⟨f,?_,by simp [f],by simp [f],by simp [f],by simp [f]⟩
  have hdist : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by
    simpa [and_assoc] using hn
  intro i j he
  dsimp [f] at he
  rcases hdist with ⟨hab,hac,had,hbc,hbd,hcd⟩
  split_ifs at he <;> omega

theorem cycle_four_relabel {a b c d : ℕ} (hn : [a,b,c,d].Nodup) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧
      cycleState a [b,c] d = fourCycle.relabel f := by
  obtain ⟨f,hf,h0,h1,h2,h3⟩ := four_labels_embedding hn
  refine ⟨f,hf,?_⟩
  ext A <;>
    simp [cycleState,pathOptions,fourCycle,State.relabel,h0,h1,h2,h3] <;> tauto

theorem isolated_component_decomposition {I K : State} (hI : I.WellFormed)
    (hK : K.WellFormed) (hitems : K.items ⊆ I.items) (hrows : K.rows ⊆ I.rows)
    (hexcl : ∀ A ∈ I.rows, (∃ x ∈ K.items, x ∈ A) → A ∈ K.rows) :
    I = sumState K (I.reduce K.items) := by
  apply State.ext
  · exact (Finset.union_sdiff_of_subset hitems).symm
  · ext A
    simp only [sumState,Finset.mem_union,mem_reduce_rows]
    constructor
    · intro hA
      by_cases hd : Disjoint A K.items
      · exact Or.inr ⟨hA,hd⟩
      · obtain ⟨x,hxA,hxK⟩ := Finset.not_disjoint_iff.mp hd
        exact Or.inl (hexcl A hA ⟨x,hxK,hxA⟩)
    · rintro (hA | ⟨hA,_⟩)
      · exact hrows hA
      · exact hA

namespace RegularCycleFrame

def region {I : State} {x : ℕ} (F : RegularCycleFrame I x) : State :=
  cycleState F.v F.middle F.z

def outside {I : State} {x : ℕ} (F : RegularCycleFrame I x) : State :=
  I.reduce F.region.items

theorem region_wellFormed {I : State} {x : ℕ} (F : RegularCycleFrame I x) :
    F.region.WellFormed := cycleState_wellFormed _ _ _

theorem decomposition {I : State} {x : ℕ} (hI : I.WellFormed) (F : RegularCycleFrame I x) :
    I = sumState F.region F.outside :=
  isolated_component_decomposition hI F.region_wellFormed
    (fun y hy => (F.regular y hy).1) F.rows_subset F.exclusive

theorem disjoint_outside {I : State} {x : ℕ} (F : RegularCycleFrame I x) :
    Disjoint F.region.items F.outside.items := by
  apply Finset.disjoint_left.mpr
  intro y hy hz
  exact (Finset.mem_sdiff.mp hz).2 hy

theorem outside_high {I : State} {x : ℕ} (hI : I.WellFormed)
    (hhigh : I.HighFrontier) (F : RegularCycleFrame I x) : F.outside.HighFrontier := by
  intro y hy
  have hmem : y ∈ I.items := (Finset.mem_sdiff.mp hy).1
  have hd := hhigh y hmem
  have he := F.decomposition hI
  have hs := sumState_support_right F.region_wellFormed F.disjoint_outside hy
  change 3 ≤ (F.outside.support y).card
  rw [←hs,←he]
  exact hd

theorem four_profile {I : State} {x : ℕ} (F : RegularCycleFrame I x)
    (hf : F.middle.length=2) :
    ComponentCertificate 5 4 F.region ∧ componentProfile 5 F.region = (9,7) ∧
      F.region.rows.card=8 := by
  obtain ⟨b,c,hbc⟩ := List.length_eq_two.mp hf
  obtain ⟨f,hinj,he⟩ := cycle_four_relabel (show [F.v,b,c,F.z].Nodup by simpa [hbc] using F.nodup)
  have hr : F.region = fourCycle.relabel f := by simpa [region,hbc] using he
  rw [hr]
  exact ⟨fourCycle_component_certificate.relabel hinj,
    (componentProfile_relabel 5 fourCycle hinj).trans fourCycle_component_profile,
    (relabel_rows_card fourCycle hinj).trans fourCycle_rows⟩

end RegularCycleFrame
end AlgorithmX
