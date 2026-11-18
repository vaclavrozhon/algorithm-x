import AlgorithmX.NestedPrefix

namespace AlgorithmX.State

/-- A nested prefix together with the actual forced option for every earlier
branch. The forcing takes place immediately after that branch's first choice. -/
structure PrefixCertificate (I : State) (x : ℕ) (R : Finset Row) (U : Row) : Prop where
  nested : I.NestedPrefix x R U
  forced : ∀ A ∈ R, A = U ∨ ∃ y B,
    y ∈ (I.reduce A).items ∧ (I.reduce A).support y = {B} ∧
    B ∈ I.neighborhood U ∧ B ∉ I.support x ∧
    ((I.reduce A).reduce B).rows.card + (I.neighborhood U).card ≤ I.rows.card

theorem prefixCertificate_singleton {I : State} {x : ℕ} (hs : {x} ∈ I.rows) :
    I.PrefixCertificate x {{x}} {x} := by
  refine ⟨nestedPrefix_singleton hs, ?_⟩
  intro A hA
  exact Or.inl (Finset.mem_singleton.mp hA)

private theorem two_deletions_cover {I : State} {A B C : Row} {x z : ℕ}
    {R : Finset Row} (hA : A ∈ I.support x) (hR : R ⊆ I.support x)
    (hs : I.support z = I.neighborhood C \ R) (hzB : z ∈ B) :
    ((I.reduce A).reduce B).rows.card + (I.neighborhood C).card ≤ I.rows.card := by
  have hsub : ((I.reduce A).reduce B).rows ∪ I.neighborhood C ⊆ I.rows :=
    Finset.union_subset (((I.reduce A).reduce_rows_subset B).trans (I.reduce_rows_subset A))
      (Finset.filter_subset _ _)
  have hd : Disjoint ((I.reduce A).reduce B).rows (I.neighborhood C) := by
    apply Finset.disjoint_left.mpr
    intro D hD hNC
    obtain ⟨hD,hdB⟩ := mem_reduce_rows.mp hD
    obtain ⟨hD,hdA⟩ := mem_reduce_rows.mp hD
    by_cases hDR : D ∈ R
    · have hxD := (mem_support.mp (hR hDR)).2
      exact Finset.disjoint_left.mp hdA hxD (mem_support.mp hA).2
    · have hzD : z ∈ D := by
        apply (mem_support.mp (show D ∈ I.support z from ?_)).2
        rw [hs]
        exact Finset.mem_sdiff.mpr ⟨hNC,hDR⟩
      exact Finset.disjoint_left.mp hdB hzD hzB
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_union_of_disjoint hd] using hcard

/-- One tight next row extends both the prefix and its forced-branch certificate. -/
theorem PrefixCertificate.extend {I : State} {x : ℕ} {R : Finset Row} {U C : Row}
    (hp : I.PrefixCertificate x R U) (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) (hC : C ∈ I.support x) (hc : C ∉ R)
    (heq : (I.neighborhood C).card = I.degree x + R.card) :
    I.PrefixCertificate x (insert C R) C := by
  obtain ⟨z,hz,hzu,hshape,hs,hnew⟩ := hp.nested.extend hI hcols hm hC hc heq
  have hUC := hp.nested.above C hC hc
  have hNsub := prefix_neighborhood_mono I hUC
  have hU := hp.nested.subset hp.nested.last_mem
  have hP : I.support x ⊆ I.neighborhood U :=
    support_subset_neighborhood (mem_support.mp hU).2
  have hdiff : (I.neighborhood C \ I.neighborhood U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hNsub]
    have hsize := hp.nested.size
    omega
  obtain ⟨B,hB⟩ := Finset.card_eq_one.mp hdiff
  have hbmem : B ∈ I.neighborhood C \ I.neighborhood U := by rw [hB]; simp
  obtain ⟨hBC,hBU⟩ := Finset.mem_sdiff.mp hbmem
  have hBP : B ∉ I.support x := fun h => hBU (hP h)
  have hzB : z ∈ B := by
    apply (mem_support.mp (show B ∈ I.support z from ?_)).2
    rw [hs]
    exact Finset.mem_sdiff.mpr ⟨hBC,fun h => hBP (hp.nested.subset h)⟩
  have hforce : (I.reduce U).support z = {B} := by
    ext D
    constructor
    · intro hD
      obtain ⟨hDr,hzD⟩ := mem_support.mp hD
      obtain ⟨hDr,hdis⟩ := mem_reduce_rows.mp hDr
      have hmz : D ∈ I.support z := mem_support.mpr ⟨hDr,hzD⟩
      rw [hs] at hmz
      have hdiffD : D ∈ I.neighborhood C \ I.neighborhood U := by
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmz).1,?_⟩
        intro hdN
        exact (mem_neighborhood.mp hdN).2 hdis
      rw [hB] at hdiffD
      exact hdiffD
    · intro hD
      have he : D = B := Finset.mem_singleton.mp hD
      subst D
      have hBr := (mem_neighborhood.mp hBC).1
      have hdBU : Disjoint B U := by
        by_contra hn
        exact hBU (mem_neighborhood.mpr ⟨hBr,hn⟩)
      exact mem_support.mpr ⟨mem_reduce_rows.mpr ⟨hBr,hdBU⟩,hzB⟩
  refine ⟨hnew, ?_⟩
  intro A hAR
  rcases Finset.mem_insert.mp hAR with rfl | hAR
  · exact Or.inl rfl
  · right
    rcases hp.forced A hAR with rfl | ⟨y,D,hy,hd,hdN,hdP,hcost⟩
    · exact ⟨z,B,Finset.mem_sdiff.mpr ⟨(hI C (mem_support.mp hC).1).2 hz,hzu⟩,
        hforce,hBC,hBP,two_deletions_cover hU hp.nested.subset hs hzB⟩
    · have hzD : z ∈ D := by
        apply (mem_support.mp (show D ∈ I.support z from ?_)).2
        rw [hs]
        exact Finset.mem_sdiff.mpr ⟨hNsub hdN,fun h => hdP (hp.nested.subset h)⟩
      exact ⟨y,D,hy,hd,hNsub hdN,hdP,
        two_deletions_cover (hp.nested.subset hAR) hp.nested.subset hs hzD⟩

/-- Extend a prefix until no further equality at the next count is possible. -/
theorem PrefixCertificate.saturate {I : State} {x : ℕ} {R : Finset Row} {U : Row}
    (hp : I.PrefixCertificate x R U) (hI : I.WellFormed) (hcols : I.DistinctColumns)
    (hm : I.Minimum x) :
    ∃ S V, I.PrefixCertificate x S V ∧ R ⊆ S ∧
      ∀ C ∈ I.support x, C ∉ S → I.degree x + S.card + 1 ≤ (I.neighborhood C).card := by
  classical
  generalize hf : (I.support x).card - R.card = fuel
  induction fuel using Nat.strong_induction_on generalizing R U with
  | h fuel ih =>
    by_cases hex : ∃ C ∈ I.support x, C ∉ R ∧
        (I.neighborhood C).card = I.degree x + R.card
    · obtain ⟨C,hC,hCR,hcount⟩ := hex
      have hnew := hp.extend hI hcols hm hC hCR hcount
      have hsub := hnew.nested.subset
      have hlt : (I.support x).card - (insert C R).card < fuel := by
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hCR] at hcard ⊢
        omega
      obtain ⟨S,V,hpS,hRS,hgap⟩ := ih _ hlt hnew rfl
      exact ⟨S,V,hpS,(Finset.subset_insert C R).trans hRS,hgap⟩
    · refine ⟨R,U,hp,Finset.Subset.refl _,?_⟩
      intro C hC hCR
      have hlo := hp.nested.next_lower hI hm hC hCR
      have hne : (I.neighborhood C).card ≠ I.degree x + R.card :=
        fun he => hex ⟨C,hC,hCR,he⟩
      omega

/-- Concrete Eppstein deletion certificate at any pivot with its singleton.
The q prefix choices remove k+q-1 rows, directly or after an exhibited forced
choice; the remaining choices immediately remove at least k+q+1 rows. -/
theorem nested_prefix_certificate {I : State} {x : ℕ}
    (hI : I.WellFormed) (hcols : I.DistinctColumns) (hm : I.Minimum x)
    (hs : {x} ∈ I.rows) :
    ∃ R : Finset Row, R ⊆ I.support x ∧ 1 ≤ R.card ∧ R.card ≤ I.degree x ∧
      (∀ A ∈ R,
        (I.reduce A).rows.card + (I.degree x + R.card - 1) ≤ I.rows.card ∨
        ∃ y B, y ∈ (I.reduce A).items ∧ (I.reduce A).support y = {B} ∧
          ((I.reduce A).reduce B).rows.card + (I.degree x + R.card - 1) ≤ I.rows.card) ∧
      (∀ A ∈ I.support x, A ∉ R →
        (I.reduce A).rows.card + (I.degree x + R.card + 1) ≤ I.rows.card) := by
  obtain ⟨R,U,hp,hsub,hgap⟩ := (prefixCertificate_singleton hs).saturate hI hcols hm
  have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨U,hp.nested.last_mem⟩
  have hcard : R.card ≤ I.degree x := Finset.card_le_card hp.nested.subset
  have hsize : (I.neighborhood U).card = I.degree x + R.card - 1 := by
    have h := hp.nested.size
    omega
  refine ⟨R,hp.nested.subset,hpos,hcard,?_,?_⟩
  · intro A hA
    rcases hp.forced A hA with rfl | ⟨y,B,hy,hforce,hBN,hBP,hcost⟩
    · left
      rw [← hsize]
      exact le_of_eq (reduce_card_add_neighborhood_card I _)
    · right
      exact ⟨y,B,hy,hforce,by simpa only [hsize] using hcost⟩
  · intro A hA hAR
    have hg := hgap A hA hAR
    have hc := reduce_card_add_neighborhood_card I A
    omega

end AlgorithmX.State
