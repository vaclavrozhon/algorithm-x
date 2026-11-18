import AlgorithmX.Components
import AlgorithmX.ColumnQuotient

/-! Exact finite component certificates, interpreted inside arbitrary outside
instances. Certificates are checked by the kernel and quantify over every
minimum-column tie; their interpretation is a theorem about actual trees. -/
namespace AlgorithmX
open State

def componentProfile : ℕ → State → ℕ × ℕ
  | 0, _ => (0,0)
  | f+1, I => if I.items = ∅ then (0,1) else
    (I.items.sup fun x => if I.Minimum x then
      1 + ∑ A ∈ I.support x, (componentProfile f (I.reduce A)).1 else 0,
     I.items.sup fun x => if I.Minimum x then
      ∑ A ∈ I.support x, (componentProfile f (I.reduce A)).2 else 0)

def ComponentCertificate : ℕ → ℕ → State → Prop
  | 0, _, _ => False
  | f+1, cap, I => I.items = ∅ ∨
      (I.items ≠ ∅ ∧ ∀ x ∈ I.items, I.Minimum x →
        I.degree x < cap ∧
        (∀ A ∈ I.support x, ComponentCertificate f 3 (I.reduce A)) ∧
        (componentProfile (f+1) I).1 =
          1 + ∑ A ∈ I.support x, (componentProfile f (I.reduce A)).1 ∧
        (componentProfile (f+1) I).2 =
          ∑ A ∈ I.support x, (componentProfile f (I.reduce A)).2)

instance (fuel cap : ℕ) (I : State) : Decidable (ComponentCertificate fuel cap I) := by
  induction fuel generalizing cap I with
  | zero => unfold ComponentCertificate; infer_instance
  | succ f ih =>
    unfold ComponentCertificate
    have : ∀ cap I, Decidable (ComponentCertificate f cap I) := ih
    infer_instance

theorem fourCycle_component_certificate : ComponentCertificate 5 4 fourCycle := by decide
theorem fourCycle_component_profile : componentProfile 5 fourCycle = (9,7) := by decide

namespace State

theorem relabel_degree (I : State) {f : ℕ → ℕ} (hf : Function.Injective f) (x : ℕ) :
    (I.relabel f).degree (f x) = I.degree x := by
  simp only [degree, relabel_support I hf, Finset.card_image_of_injective _ (row_image_injective hf)]

theorem relabel_reduce (I : State) {f : ℕ → ℕ} (hf : Function.Injective f) (A : Row) :
    (I.relabel f).reduce (A.image f) = (I.reduce A).relabel f := by
  ext B
  · simp [relabel, reduce, Finset.image_sdiff _ _ hf]
  · simp only [mem_reduce_rows, relabel, Finset.mem_image]
    constructor
    · rintro ⟨⟨C,hC,rfl⟩,hd⟩
      exact ⟨C,⟨hC,(Finset.disjoint_image hf).mp hd⟩,rfl⟩
    · rintro ⟨C,hC,rfl⟩
      exact ⟨⟨C,hC.1,rfl⟩,
        (Finset.disjoint_image hf).mpr hC.2⟩

theorem relabel_minimum_iff (I : State) {f : ℕ → ℕ} (hf : Function.Injective f) (x : ℕ) :
    (I.relabel f).Minimum (f x) ↔ I.Minimum x := by
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
      exact hf he ▸ hy
    · intro y hy
      simpa only [relabel_degree I hf] using hm (f y) (Finset.mem_image_of_mem f hy)
  · rintro ⟨hx,hm⟩
    refine ⟨Finset.mem_image_of_mem f hx,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    simpa only [relabel_degree I hf] using hm z hz

theorem sumState_reduce_left {I J : State} (hI : I.WellFormed) (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) {A : Row} (hA : A ∈ I.rows) :
    (sumState I J).reduce A = sumState (I.reduce A) J := by
  have hdA : Disjoint A J.items := hd.mono_left (hI A hA).2
  ext x
  · simp only [reduce_items, sumState, Finset.mem_sdiff, Finset.mem_union]
    have : x ∈ J.items → x ∉ A := fun hx hxa => Finset.disjoint_left.mp hdA hxa hx
    tauto
  · simp only [mem_reduce_rows, sumState, Finset.mem_union]
    have : x ∈ J.rows → Disjoint x A := fun hx =>
      (hdA.mono_right (hJ x hx).2).symm
    tauto

theorem rows_empty_of_items_empty {I : State} (hI : I.WellFormed) (he : I.items = ∅) :
    I.rows = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨x,hx⟩ := (hI A hA).1
  have := (hI A hA).2 hx
  simpa [he] using this

end State

theorem componentProfile_relabel (fuel : ℕ) (I : State) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    componentProfile fuel (I.relabel f) = componentProfile fuel I := by
  classical
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    have hempty : (I.relabel f).items = ∅ ↔ I.items = ∅ := Finset.image_eq_empty
    simp only [componentProfile,hempty]
    split_ifs with he
    · rfl
    · have hsum (x : ℕ) (g : ℕ × ℕ → ℕ) :
          (∑ A ∈ (I.relabel f).support (f x), g (componentProfile fuel ((I.relabel f).reduce A))) =
          ∑ A ∈ I.support x, g (componentProfile fuel (I.reduce A)) := by
        rw [relabel_support I hf,Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro A hA
          rw [relabel_reduce I hf,ih]
        · exact fun _ _ _ _ he => row_image_injective hf he
      change ((I.items.image f).sup _, (I.items.image f).sup _) = _
      simp only [Finset.sup_image,Function.comp_def,relabel_minimum_iff I hf,hsum]

theorem ComponentCertificate.relabel {fuel cap : ℕ} {I : State}
    (h : ComponentCertificate fuel cap I) {f : ℕ → ℕ} (hf : Function.Injective f) :
    ComponentCertificate fuel cap (I.relabel f) := by
  classical
  induction fuel generalizing cap I with
  | zero => exact h
  | succ fuel ih =>
    rcases h with he | ⟨hne,h⟩
    · exact Or.inl (by simpa [State.relabel,he])
    right
    refine ⟨by simpa [State.relabel] using hne,?_⟩
    intro x hx hm
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd,hchild,hc,hl⟩ := h y hy ((relabel_minimum_iff I hf y).mp hm)
    refine ⟨by simpa only [relabel_degree I hf] using hd,?_,?_,?_⟩
    · intro A hA
      rw [relabel_support I hf] at hA
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
      rw [relabel_reduce I hf]
      exact ih (hchild B hB)
    all_goals
      rw [componentProfile_relabel _ I hf,relabel_support I hf,Finset.sum_image]
      · simp only [relabel_reduce I hf,componentProfile_relabel _ _ hf]
        assumption
      · exact fun _ _ _ _ he => row_image_injective hf he

namespace SearchTree

def StartsIn {I : State} : SearchTree I → Finset ℕ → Prop
  | .success _ _, _ => True
  | .branch _ x _ _, U => x ∈ U

@[simp] theorem startsIn_transport {I J : State} (h : I = J) (t : SearchTree I)
    (U : Finset ℕ) : (t.transport h).StartsIn U ↔ t.StartsIn U := by cases h; rfl

end SearchTree

/-- A certified finite component may be placed beside any high-degree outside
state. Its internal calls and continuations have the certified counts, even
when different occurrences of the outside state use different tie policies. -/
theorem component_nodes_bound {fuel cap : ℕ} {I J : State}
    (hc : ComponentCertificate fuel cap I) (hI : I.WellFormed) (hJ : J.WellFormed)
    (hd : Disjoint I.items J.items) (hhigh : J.HighFrontier)
    {B : ℝ} (hB : ∀ t : SearchTree J, (t.nodes : ℝ) ≤ B)
    (t : SearchTree (sumState I J)) (ht : 3 < cap → t.StartsIn I.items) :
    (t.nodes : ℝ) ≤ (componentProfile fuel I).1 + (componentProfile fuel I).2 * B := by
  classical
  induction fuel generalizing cap I with
  | zero => exact hc.elim
  | succ fuel ih =>
    rcases hc with he | ⟨hne,hc⟩
    · have hr := rows_empty_of_items_empty hI he
      have hs : sumState I J = J := by ext <;> simp [sumState,he,hr]
      have hb := hB (t.transport hs)
      simpa only [SearchTree.nodes_transport,componentProfile,if_pos he,
        Nat.cast_zero,Nat.cast_one,one_mul,zero_add] using hb
    · cases t with
      | success _ hempty =>
        have : I.items = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
          intro x hx
          have : x ∈ (sumState I J).items := Finset.mem_union_left _ hx
          simpa [hempty] using this)
        exact (hne this).elim
      | branch _ x hm children =>
        have hx : x ∈ I.items := by
          by_cases hcap : 3 < cap
          · exact ht hcap
          obtain ⟨z,hz⟩ := I.exists_minimum (Finset.nonempty_iff_ne_empty.mpr hne)
          have hdz := (hc z hz.1 hz).1
          have hsmall := hm.2 z (Finset.mem_union_left _ hz.1)
          have hsz := sumState_support_left hJ hd hz.1
          change ((sumState I J).support x).card ≤ ((sumState I J).support z).card at hsmall
          rw [hsz] at hsmall
          rcases Finset.mem_union.mp hm.1 with hx | hx
          · exact hx
          · have hsx := sumState_support_right hI hd hx
            rw [hsx] at hsmall
            have hlarge := hhigh x hx
            change 3 ≤ (J.support x).card at hlarge
            change (I.support z).card < cap at hdz
            omega
        have hs : (sumState I J).support x = I.support x := sumState_support_left hJ hd hx
        have hmin : I.Minimum x := by
          refine ⟨hx,?_⟩
          intro y hy
          have hh := hm.2 y (Finset.mem_union_left _ hy)
          simpa only [degree,hs,sumState_support_left hJ hd hy] using hh
        obtain ⟨hdegree,hchildren,hcost,hleaves⟩ := hc x hx hmin
        have hchild (A : {A // A ∈ (sumState I J).support x}) :
            ((children A).nodes : ℝ) ≤ (componentProfile fuel (I.reduce A.val)).1 +
              (componentProfile fuel (I.reduce A.val)).2 * B := by
          have hA : A.val ∈ I.support x := hs ▸ A.property
          have hAr := (mem_support.mp hA).1
          have hred := sumState_reduce_left hI hJ hd hAr
          have hh := ih (hchildren A.val hA) (I.reduce_wellFormed hI A.val)
            (hd.mono_left Finset.sdiff_subset) ((children A).transport hred) (by norm_num)
          simpa only [SearchTree.nodes_transport] using hh
        calc
          ((SearchTree.branch (sumState I J) x hm children).nodes : ℝ) =
              1 + ∑ A, ((children A).nodes : ℝ) := by simp [SearchTree.nodes]
          _ ≤ 1 + ∑ A : {A // A ∈ (sumState I J).support x},
              (((componentProfile fuel (I.reduce A.val)).1 : ℝ) +
                (componentProfile fuel (I.reduce A.val)).2 * B) :=
            add_le_add (le_refl 1) (Finset.sum_le_sum (fun A _ => hchild A))
          _ = _ := by
            rw [Finset.sum_coe_sort ((sumState I J).support x)
              (fun A => ((componentProfile fuel (I.reduce A)).1 : ℝ) +
                (componentProfile fuel (I.reduce A)).2 * B),
              hs,Finset.sum_add_distrib,← Finset.sum_mul]
            rw [hcost,hleaves]
            simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sum]
            ring

/-- Processing the component first is a legal tie policy. Each certified
continuation can be replaced by the prescribed outside tree. -/
theorem component_tree_exists {fuel cap : ℕ} {I J : State}
    (hc : ComponentCertificate fuel cap I) (hcap : cap ≤ 4)
    (hI : I.WellFormed) (hJ : J.WellFormed) (hd : Disjoint I.items J.items)
    (hhigh : J.HighFrontier) (u : SearchTree J) :
    ∃ t : SearchTree (sumState I J),
      t.nodes = (componentProfile fuel I).1 + (componentProfile fuel I).2 * u.nodes := by
  classical
  induction fuel generalizing cap I with
  | zero => exact hc.elim
  | succ fuel ih =>
    rcases hc with he | ⟨hne,hc⟩
    · have hr := rows_empty_of_items_empty hI he
      have hs : J = sumState I J := by ext <;> simp [sumState,he,hr]
      refine ⟨u.transport hs,?_⟩
      simp [SearchTree.nodes_transport,componentProfile,he]
    · obtain ⟨x,hm⟩ := I.exists_minimum (Finset.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨hdegree,hchildren,hcost,hleaves⟩ := hc x hm.1 hm
      have hs : (sumState I J).support x = I.support x := sumState_support_left hJ hd hm.1
      have hmin : (sumState I J).Minimum x := by
        refine ⟨Finset.mem_union_left _ hm.1,?_⟩
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · simpa only [degree,hs,sumState_support_left hJ hd hy] using hm.2 y hy
        · have hh := hhigh y hy
          change ((sumState I J).support x).card ≤ ((sumState I J).support y).card
          rw [hs,sumState_support_right hI hd hy]
          change (I.support x).card < cap at hdegree
          change 3 ≤ (J.support y).card at hh
          omega
      have hex (A : {A // A ∈ (sumState I J).support x}) :
          ∃ t : SearchTree ((sumState I J).reduce A.val),
            t.nodes = (componentProfile fuel (I.reduce A.val)).1 +
              (componentProfile fuel (I.reduce A.val)).2 * u.nodes := by
        have hA : A.val ∈ I.support x := hs ▸ A.property
        obtain ⟨v,hv⟩ := ih (hchildren A.val hA) (by decide) (I.reduce_wellFormed hI A.val)
          (hd.mono_left Finset.sdiff_subset)
        have hred := sumState_reduce_left hI hJ hd (mem_support.mp hA).1
        exact ⟨v.transport hred.symm,by simpa only [SearchTree.nodes_transport] using hv⟩
      let children := fun A => Classical.choose (hex A)
      refine ⟨.branch (sumState I J) x hmin children,?_⟩
      simp only [SearchTree.nodes]
      have hcval : ∀ A, (children A).nodes = (componentProfile fuel (I.reduce A.val)).1 +
          (componentProfile fuel (I.reduce A.val)).2 * u.nodes := fun A => Classical.choose_spec (hex A)
      simp only [hcval]
      rw [Finset.sum_coe_sort ((sumState I J).support x)
        (fun A => (componentProfile fuel (I.reduce A)).1 + (componentProfile fuel (I.reduce A)).2 * u.nodes),
        hs,Finset.sum_add_distrib,←Finset.sum_mul,hcost,hleaves]
      omega

end AlgorithmX
