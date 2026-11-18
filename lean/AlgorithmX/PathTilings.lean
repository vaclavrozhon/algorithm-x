import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

/-! Finite monomer/dimer tilings of an ordered path. `false` covers one vertex;
`true` covers two consecutive vertices. Thus every word specifies a matching,
with the uncovered vertices completed by singleton options. -/
namespace AlgorithmX

def tilingLength : List Bool → ℕ
  | [] => 0
  | false :: w => tilingLength w + 1
  | true :: w => tilingLength w + 2

def pathTilings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false]}
  | n + 2 => (pathTilings (n+1)).image (List.cons false) ∪
      (pathTilings n).image (List.cons true)

theorem cons_image_disjoint (P Q : Finset (List Bool)) :
    Disjoint (P.image (List.cons false)) (Q.image (List.cons true)) := by
  apply Finset.disjoint_left.mpr
  intro w hp hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hq
  cases he

theorem pathTilings_card_recurrence (n : ℕ) :
    (pathTilings (n+2)).card = (pathTilings (n+1)).card + (pathTilings n).card := by
  rw [pathTilings, Finset.card_union_of_disjoint (cons_image_disjoint _ _)]
  rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]

theorem pathTilings_card (n : ℕ) : (pathTilings n).card = Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathTilings]
  | one => simp [pathTilings]
  | more n ih0 ih1 =>
    rw [pathTilings_card_recurrence,ih0,ih1]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.fib_add_two (n := n+1)).symm

theorem tilingLength_eq_of_mem {n : ℕ} {w : List Bool} (hw : w ∈ pathTilings n) :
    tilingLength w = n := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero =>
    have he : w = [] := by simpa [pathTilings] using hw
    simp [he,tilingLength]
  | one =>
    have he : w = [false] := by simpa [pathTilings] using hw
    simp [he,tilingLength]
  | more n ih0 ih1 =>
    rw [pathTilings] at hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      simp only [tilingLength,ih1 hv]
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      simp only [tilingLength,ih0 hv]

theorem mem_pathTilings_of_length (w : List Bool) : w ∈ pathTilings (tilingLength w) := by
  induction w with
  | nil => simp [tilingLength,pathTilings]
  | cons b w ih =>
    cases b with
    | false =>
      cases hn : tilingLength w with
      | zero =>
        have hw : w = [] := by
          cases w with
          | nil => rfl
          | cons c v => cases c <;> simp [tilingLength] at hn
        simp [hw,tilingLength,pathTilings]
      | succ n =>
        change false :: w ∈ pathTilings (tilingLength w + 1)
        rw [hn]
        change false :: w ∈ pathTilings (n+2)
        rw [pathTilings]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,by simpa [hn] using ih,rfl⟩)
    | true =>
      change true :: w ∈ pathTilings (tilingLength w + 2)
      rw [pathTilings]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,ih,rfl⟩)

theorem mem_pathTilings_iff (w : List Bool) (n : ℕ) :
    w ∈ pathTilings n ↔ tilingLength w = n := by
  exact ⟨tilingLength_eq_of_mem, fun h => h ▸ mem_pathTilings_of_length w⟩

end AlgorithmX
