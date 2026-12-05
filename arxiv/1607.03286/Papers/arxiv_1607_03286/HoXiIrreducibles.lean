module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi, "The Ho-Zhao problem",
arXiv:1607.03286v2, https://arxiv.org/abs/1607.03286v2 (DOI: 10.23638/LMCS-14(1:7)2018).
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_1607_03286.HoXiOrder

/-!
# Classification of Closed Irreducible Subsets of the Ho--Xi Poset

Formalization of Section 5.6 of Ho, Goubault-Larrecq, Jung, and Xi, *The Ho-Zhao problem*
(`arXiv:1607.03286v2`, LMCS 14(1:7) 2018): level slices $A_s$ of subsets of $\mathcal{H}$,
Scott-closedness of the cardinality threshold sets $T_{\geq k}^A$ in the level tree $\mathcal{T}$,
closedness of the level projection $l : \mathcal{H} \to \mathcal{T}$, and the complete
classification of Scott-closed irreducible subsets of $\mathcal{H}$ into singleton closures and
level downsets, together with disjointness and order-embedding properties of these two families.

## Main declarations

- `Papers.arxiv_1607_03286.HoXiPoset.slice`, `Papers.arxiv_1607_03286.HoXiPoset.slice_def`,
  `Papers.arxiv_1607_03286.HoXiPoset.mem_slice_iff`,
  `Papers.arxiv_1607_03286.HoXiPoset.slice_finite_or_eq_univ`,
  `Papers.arxiv_1607_03286.HoXiPoset.slice_subset_of_hoXiTree_le`,
  `Papers.arxiv_1607_03286.HoXiPoset.antitone_slice`
- `Papers.arxiv_1607_03286.HoXiPoset.atLeastSliceSet`,
  `Papers.arxiv_1607_03286.HoXiPoset.atLeastSliceSet_def`,
  `Papers.arxiv_1607_03286.HoXiPoset.mem_atLeastSliceSet_iff`,
  `Papers.arxiv_1607_03286.HoXiPoset.isClosed_atLeastSliceSet`
- `Papers.arxiv_1607_03286.HoXiPoset.image_levelProj_eq_atLeastSliceSet_one`,
  `Papers.arxiv_1607_03286.HoXiPoset.isClosedMap_levelProj`
- `Papers.arxiv_1607_03286.HoXiPoset.isClosed_and_isIrreducible_iff`,
  `Papers.arxiv_1607_03286.HoXiPoset.isClosed_and_isIrreducible_iff_Iic`
- `Papers.arxiv_1607_03286.HoXiPoset.Iic_ne_levelDownset`,
  `Papers.arxiv_1607_03286.HoXiPoset.closure_singleton_ne_levelDownset`,
  `Papers.arxiv_1607_03286.HoXiPoset.levelDownset_subset_levelDownset_iff`,
  `Papers.arxiv_1607_03286.HoXiPoset.levelDownset_injective`

## Source correspondence

- `revision.tex`:
  - Section 5.6 (`\label{subsec:and only if}`): `Papers.arxiv_1607_03286.HoXiPoset.slice`,
    `Papers.arxiv_1607_03286.HoXiPoset.slice_finite_or_eq_univ`,
    `Papers.arxiv_1607_03286.HoXiPoset.slice_subset_of_hoXiTree_le`,
    `Papers.arxiv_1607_03286.HoXiPoset.antitone_slice`
  - Lemma 5.10 (`\label{l:key}`): `Papers.arxiv_1607_03286.HoXiPoset.atLeastSliceSet`,
    `Papers.arxiv_1607_03286.HoXiPoset.isClosed_atLeastSliceSet`
  - Corollary 5.11 (`\label{c:closed}`):
    `Papers.arxiv_1607_03286.HoXiPoset.image_levelProj_eq_atLeastSliceSet_one`,
    `Papers.arxiv_1607_03286.HoXiPoset.isClosedMap_levelProj`
  - Theorem 5.12 (`\label{thm:characterisation}`):
    `Papers.arxiv_1607_03286.HoXiPoset.isClosed_and_isIrreducible_iff`,
    `Papers.arxiv_1607_03286.HoXiPoset.isClosed_and_isIrreducible_iff_Iic`,
    `Papers.arxiv_1607_03286.HoXiPoset.Iic_ne_levelDownset`,
    `Papers.arxiv_1607_03286.HoXiPoset.closure_singleton_ne_levelDownset`,
    `Papers.arxiv_1607_03286.HoXiPoset.levelDownset_subset_levelDownset_iff`,
    `Papers.arxiv_1607_03286.HoXiPoset.levelDownset_injective`
-/

@[expose] public section

open Set Topology Order

namespace Papers.arxiv_1607_03286.HoXiPoset

/-! ### Level slices -/

/-- The level slice $A_s = \{m \in \mathbb{N} \mid (m, s) \in A\}$ of a subset `A` of
`Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` at word `s`. -/
def slice (A : Set (Topology.WithScott HoXiPoset)) (s : List ℕ) : Set ℕ :=
  {m : ℕ | Topology.WithScott.toScott ⟨m, s⟩ ∈ A}

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.slice`. -/
theorem slice_def (A : Set (Topology.WithScott HoXiPoset)) (s : List ℕ) :
    slice A s = {m : ℕ | Topology.WithScott.toScott ⟨m, s⟩ ∈ A} :=
  rfl

/-- Membership characterization for `Papers.arxiv_1607_03286.HoXiPoset.slice`. -/
@[simp, grind =]
theorem mem_slice_iff {A : Set (Topology.WithScott HoXiPoset)} {s : List ℕ} {m : ℕ} :
    m ∈ slice A s ↔ Topology.WithScott.toScott ⟨m, s⟩ ∈ A :=
  Iff.rfl

/-- For every Scott-closed subset `A` of `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` and
word `s`, the slice `slice A s` is either finite or equal to `Set.univ`. -/
theorem slice_finite_or_eq_univ {A : Set (Topology.WithScott HoXiPoset)} (hA : IsClosed A)
    (s : List ℕ) : (slice A s).Finite ∨ slice A s = Set.univ := by
  by_cases hfin : (slice A s).Finite
  · exact Or.inl hfin
  · refine Or.inr (Set.eq_univ_of_forall fun m ↦ ?_)
    have hinf : {n : ℕ | Topology.WithScott.toScott ⟨n, s⟩ ∈ A}.Infinite := by
      rw [← slice_def]
      exact hfin
    have hmem : Topology.WithScott.toScott ⟨m, s⟩ ∈ Topology.WithScott.ofScott ⁻¹' level s := by
      simp only [Set.mem_preimage, WithScott.ofScott_toScott, mem_level_iff]
    exact mem_slice_iff.mpr (level_subset_of_isClosed_of_infinite hA hinf hmem)

/-- If `A` is Scott-closed in `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` and `s' ≤ s` in
`Papers.arxiv_1607_03286.HoXiTree`, then `slice A s.word ⊆ slice A s'.word`. -/
theorem slice_subset_of_hoXiTree_le {A : Set (Topology.WithScott HoXiPoset)} (hA : IsClosed A)
    {s' s : HoXiTree} (h : s' ≤ s) : slice A s.word ⊆ slice A s'.word := by
  have hlow : IsLowerSet A := Topology.IsScott.isLowerSet_of_isClosed hA
  intro m hm
  rw [mem_slice_iff] at hm ⊢
  exact hlow (le_of_hoXiTree_le h m) hm

/-- For every Scott-closed subset `A` of `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`, the
map `s ↦ slice A s.word` on `Papers.arxiv_1607_03286.HoXiTree` is antitone. -/
theorem antitone_slice {A : Set (Topology.WithScott HoXiPoset)} (hA : IsClosed A) :
    Antitone (fun s : HoXiTree ↦ slice A s.word) :=
  fun _ _ h ↦ slice_subset_of_hoXiTree_le hA h

/-! ### Cardinality threshold sets in the level tree -/

/-- The subset $T_{\geq k}^A = \{s \in \mathcal{T} \mid k \leq \#(A_s)\}$ of `Topology.WithScott
Papers.arxiv_1607_03286.HoXiTree` consisting of words whose slice in `A` has extended cardinality at
least `k`. -/
def atLeastSliceSet (A : Set (Topology.WithScott HoXiPoset)) (k : ℕ) :
    Set (Topology.WithScott HoXiTree) :=
  {s | (k : ℕ∞) ≤ (slice A (Topology.WithScott.ofScott s).word).encard}

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.atLeastSliceSet`. -/
theorem atLeastSliceSet_def (A : Set (Topology.WithScott HoXiPoset)) (k : ℕ) :
    atLeastSliceSet A k =
      {s | (k : ℕ∞) ≤ (slice A (Topology.WithScott.ofScott s).word).encard} :=
  rfl

/-- Membership characterization for `Papers.arxiv_1607_03286.HoXiPoset.atLeastSliceSet`. -/
@[simp, grind =]
theorem mem_atLeastSliceSet_iff {A : Set (Topology.WithScott HoXiPoset)} {k : ℕ}
    {s : Topology.WithScott HoXiTree} :
    s ∈ atLeastSliceSet A k ↔ (k : ℕ∞) ≤ (slice A (Topology.WithScott.ofScott s).word).encard :=
  Iff.rfl

private lemma hoXiTree_cons_le_cons {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (s : List ℕ) :
    (⟨n₁ :: s⟩ : HoXiTree) ≤ ⟨n₂ :: s⟩ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hpos : (⟨0, n₁ :: s⟩ : HoXiPoset) < ⟨0, n₂ :: s⟩ :=
      lt_iff_cases.mpr (Or.inl (lt1_iff.mpr ⟨n₁, n₂, s, rfl, rfl, rfl, hlt⟩))
    simpa only [levelProj_def] using monotone_levelProj hpos.le

/-- For every Scott-closed subset `A` of `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` and
`k : ℕ`, the set `atLeastSliceSet A k` is Scott-closed in `Topology.WithScott
Papers.arxiv_1607_03286.HoXiTree`. -/
theorem isClosed_atLeastSliceSet {A : Set (Topology.WithScott HoXiPoset)} (hA : IsClosed A)
    (k : ℕ) : IsClosed (atLeastSliceSet A k) := by
  classical
  rw [HoXiTree.isClosed_iff]
  refine ⟨fun s s' hle hs ↦ ?_, fun s N hN hNA ↦ ?_⟩
  · rw [mem_atLeastSliceSet_iff] at hs ⊢
    exact hs.trans (Set.encard_le_encard (antitone_slice hA hle))
  · rw [mem_atLeastSliceSet_iff, WithScott.ofScott_toScott]
    by_cases hall : ∀ n ∈ N, slice A (n :: s) = Set.univ
    · have hslice : slice A s = Set.univ := by
        refine Set.eq_univ_of_forall fun m ↦ mem_slice_iff.mpr ?_
        refine (isClosed_iff.mp hA).2 m s N hN fun n hn ↦ ?_
        have hm : m ∈ slice A (n :: s) := by simp only [hall n hn, Set.mem_univ]
        exact mem_slice_iff.mp hm
      rw [hslice, Set.Infinite.encard_eq Set.infinite_univ]
      exact le_top
    · push Not at hall
      obtain ⟨n₁, hn₁N, hne_univ⟩ := hall
      have hfin₁ : (slice A (n₁ :: s)).Finite :=
        (slice_finite_or_eq_univ hA (n₁ :: s)).resolve_right hne_univ
      have hex : ∃ c : ℕ, ∃ n ∈ N, n₁ ≤ n ∧ (slice A (n :: s)).encard = (c : ℕ∞) := by
        obtain ⟨c₁, hc₁⟩ := hfin₁.exists_encard_eq_coe
        exact ⟨c₁, n₁, hn₁N, le_rfl, hc₁⟩
      let c₀ := Nat.find hex
      obtain ⟨n₀, hn₀N, hn₁₀, hc₀⟩ := Nat.find_spec hex
      have hfin₀ : (slice A (n₀ :: s)).Finite :=
        hfin₁.subset (slice_subset_of_hoXiTree_le hA (hoXiTree_cons_le_cons hn₁₀ s))
      let M := slice A (n₀ :: s)
      have hkM : (k : ℕ∞) ≤ M.encard := by
        simpa only [mem_atLeastSliceSet_iff, WithScott.ofScott_toScott] using hNA n₀ hn₀N
      have hstab : ∀ n ∈ N, n₀ ≤ n → slice A (n :: s) = M := by
        intro n hnN hn₀n
        have hsub : slice A (n :: s) ⊆ M :=
          slice_subset_of_hoXiTree_le hA (hoXiTree_cons_le_cons hn₀n s)
        have hfin_n : (slice A (n :: s)).Finite := hfin₀.subset hsub
        obtain ⟨c, hc⟩ := hfin_n.exists_encard_eq_coe
        have hc₀_le : c₀ ≤ c := Nat.find_min' hex ⟨n, hnN, hn₁₀.trans hn₀n, hc⟩
        have hle_encard : M.encard ≤ (slice A (n :: s)).encard := by
          rw [hc₀, hc]
          exact Nat.cast_le.mpr hc₀_le
        exact hfin₀.eq_of_subset_of_encard_le' hsub hle_encard
      let N' : Set ℕ := {n ∈ N | n₀ ≤ n}
      have hN'inf : N'.Infinite := fun hN'fin ↦
        hN.sdiff (Set.finite_lt_nat n₀) (hN'fin.subset fun n hn ↦ ⟨hn.1, not_lt.mp hn.2⟩)
      have hMsub : M ⊆ slice A s := by
        intro m hmM
        rw [mem_slice_iff]
        refine (isClosed_iff.mp hA).2 m s N' hN'inf fun n ⟨hnN, hn₀n⟩ ↦ ?_
        have hm' : m ∈ slice A (n :: s) := by rwa [hstab n hnN hn₀n]
        exact mem_slice_iff.mp hm'
      exact hkM.trans (Set.encard_le_encard hMsub)

/-! ### Closedness of the level projection -/

/-- For every subset `A` of `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`, the image of `A`
under the level projection equals `atLeastSliceSet A 1`. -/
theorem image_levelProj_eq_atLeastSliceSet_one (A : Set (Topology.WithScott HoXiPoset)) :
    (Topology.WithScott.toScott ∘ levelProj ∘ Topology.WithScott.ofScott) '' A =
      atLeastSliceSet A 1 := by
  ext y
  rw [Set.mem_image, mem_atLeastSliceSet_iff, Nat.cast_one, Set.one_le_encard_iff_nonempty]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨(WithScott.ofScott x).comp, ?_⟩
    rw [mem_slice_iff]
    simp only [Function.comp_apply, WithScott.ofScott_toScott, levelProj_word]
    have hx : (⟨(WithScott.ofScott x).comp, (WithScott.ofScott x).word⟩ : HoXiPoset) =
        WithScott.ofScott x := HoXiPoset.ext rfl rfl
    rw [hx, WithScott.toScott_ofScott]
    exact hxA
  · rintro ⟨m, hm⟩
    refine ⟨WithScott.toScott ⟨m, (WithScott.ofScott y).word⟩, mem_slice_iff.mp hm, ?_⟩
    simp only [Function.comp_apply, WithScott.ofScott_toScott]
    have hy : levelProj ⟨m, (WithScott.ofScott y).word⟩ = WithScott.ofScott y :=
      HoXiTree.ext (levelProj_word _)
    rw [hy, WithScott.toScott_ofScott]

/-- The level projection from `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` to
`Topology.WithScott Papers.arxiv_1607_03286.HoXiTree` is a closed map. -/
theorem isClosedMap_levelProj :
    IsClosedMap (Topology.WithScott.toScott ∘ levelProj ∘ Topology.WithScott.ofScott) := by
  intro A hA
  rw [image_levelProj_eq_atLeastSliceSet_one]
  exact isClosed_atLeastSliceSet hA 1

/-! ### Complete classification of closed irreducible subsets -/

private lemma word_length_lt_of_lt2 {a b : HoXiPoset} (h : lt2 a b) :
    b.word.length < a.word.length := by
  obtain ⟨t, ht, _, hw⟩ := lt2_iff.mp h
  rw [hw, List.length_append]
  exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr ht)

private lemma word_length_lt_of_lt3 {a b : HoXiPoset} (h : lt3 a b) :
    b.word.length < a.word.length := by
  obtain ⟨t, ht, hw, _⟩ := lt3_iff.mp h
  rw [hw, List.length_append]
  exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr ht)

private lemma word_length_eq_of_lt1 {a b : HoXiPoset} (h : lt1 a b) :
    b.word.length = a.word.length := by
  obtain ⟨_, _, _, _, ha, hb, _⟩ := lt1_iff.mp h
  rw [ha, hb, List.length_cons, List.length_cons]

private lemma word_length_le_of_le {a b : HoXiPoset} (h : a ≤ b) :
    b.word.length ≤ a.word.length := by
  rcases le_iff_leRel.mp h with rfl | hlt
  · exact le_rfl
  · rcases lt_iff_cases.mp (lt_iff_ltRel.mpr hlt) with
      h₁ | h₂ | h₃ | ⟨z, h₂, h₁⟩ | ⟨z, h₃, h₁⟩
    · exact (word_length_eq_of_lt1 h₁).le
    · exact (word_length_lt_of_lt2 h₂).le
    · exact (word_length_lt_of_lt3 h₃).le
    · exact ((word_length_eq_of_lt1 h₁).trans_lt (word_length_lt_of_lt2 h₂)).le
    · exact ((word_length_eq_of_lt1 h₁).trans_lt (word_length_lt_of_lt3 h₃)).le

private lemma eq_or_lt1_of_le_of_length_eq {a b : HoXiPoset} (h : a ≤ b)
    (hlen : b.word.length = a.word.length) : a = b ∨ lt1 a b := by
  rcases le_iff_leRel.mp h with rfl | hlt
  · exact Or.inl rfl
  · rcases lt_iff_cases.mp (lt_iff_ltRel.mpr hlt) with
      h₁ | h₂ | h₃ | ⟨z, h₂, h₁⟩ | ⟨z, h₃, h₁⟩
    · exact Or.inr h₁
    · exact absurd hlen (word_length_lt_of_lt2 h₂).ne
    · exact absurd hlen (word_length_lt_of_lt3 h₃).ne
    · exact absurd hlen ((word_length_eq_of_lt1 h₁).trans_lt (word_length_lt_of_lt2 h₂)).ne
    · exact absurd hlen ((word_length_eq_of_lt1 h₁).trans_lt (word_length_lt_of_lt3 h₃)).ne

/-- A subset `A` of `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` is Scott-closed and
irreducible if and only if it is either a principal lower set `Set.Iic x` or a level downset
`levelDownset s`. -/
theorem isClosed_and_isIrreducible_iff_Iic {A : Set (Topology.WithScott HoXiPoset)} :
    (IsClosed A ∧ IsIrreducible A) ↔
      (∃ x : Topology.WithScott HoXiPoset, A = Set.Iic x) ∨
      ∃ s : List ℕ, A = levelDownset s := by
  classical
  constructor
  · rintro ⟨hAcl, hAirr⟩
    let f : WithScott HoXiPoset → WithScott HoXiTree :=
      WithScott.toScott ∘ levelProj ∘ WithScott.ofScott
    have hfA_irr : IsIrreducible (f '' A) :=
      hAirr.image f continuous_levelProj.continuousOn
    have hfA_cl : IsClosed (f '' A) := isClosedMap_levelProj A hAcl
    obtain ⟨s₀, hs₀⟩ := QuasiSober.sober hfA_irr hfA_cl
    have hfA_eq : f '' A = Set.Iic s₀ := by
      rw [← hs₀.def, Topology.IsScott.closure_singleton]
    let s : List ℕ := (WithScott.ofScott s₀).word
    have hs₀_tree : WithScott.ofScott s₀ = ⟨s⟩ := HoXiTree.ext rfl
    have hlow : IsLowerSet A := Topology.IsScott.isLowerSet_of_isClosed hAcl
    have hproj_le : ∀ x ∈ A, (⟨(WithScott.ofScott x).word⟩ : HoXiTree) ≤ ⟨s⟩ := by
      intro x hxA
      have hfx : f x ∈ Set.Iic s₀ := hfA_eq ▸ Set.mem_image_of_mem f hxA
      have hle : levelProj (WithScott.ofScott x) ≤ WithScott.ofScott s₀ := hfx
      rwa [levelProj_def, hs₀_tree] at hle
    rcases slice_finite_or_eq_univ hAcl s with hfin | huniv
    · left
      let F : Finset ℕ := hfin.toFinset
      let k : ℕ := F.card
      have hencard : (slice A s).encard = (k : ℕ∞) := hfin.encard_eq_coe_toFinset_card
      let B : Set (WithScott HoXiPoset) := f ⁻¹' atLeastSliceSet A (k + 1)
      have hBcl : IsClosed B :=
        (isClosed_atLeastSliceSet hAcl (k + 1)).preimage continuous_levelProj
      have hnotAB : ¬ A ⊆ B := by
        intro hAB
        obtain ⟨x₀, hx₀A, hfx₀⟩ := hs₀.mem
        have hx₀B : f x₀ ∈ atLeastSliceSet A (k + 1) := hAB hx₀A
        rw [hfx₀, mem_atLeastSliceSet_iff, show (WithScott.ofScott s₀).word = s from rfl,
          hencard] at hx₀B
        have hbad : k + 1 ≤ k := Nat.cast_le.mp hx₀B
        omega
      let C : Set (WithScott HoXiPoset) :=
        ⋃ m ∈ F, Set.Iic (WithScott.toScott ⟨m, s⟩)
      have hCcl : IsClosed C := F.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Iic
      have hcov : A ⊆ B ∪ C := by
        intro x hxA
        let m' : ℕ := (WithScott.ofScott x).comp
        let s' : List ℕ := (WithScott.ofScott x).word
        have hxeq : x = WithScott.toScott ⟨m', s'⟩ :=
          WithScott.ofScott.injective (HoXiPoset.ext rfl rfl)
        have hs' : (⟨s'⟩ : HoXiTree) ≤ ⟨s⟩ := hproj_le x hxA
        by_cases hm'F : m' ∈ F
        · right
          refine Set.mem_biUnion hm'F ?_
          rw [Set.mem_Iic, hxeq]
          exact le_of_hoXiTree_le hs' m'
        · left
          have hm's : m' ∉ slice A s := fun hm' ↦ hm'F (hfin.mem_toFinset.mpr hm')
          have hm's' : m' ∈ slice A s' := mem_slice_iff.mpr (hxeq ▸ hxA)
          have hins : insert m' (slice A s) ⊆ slice A s' :=
            Set.insert_subset hm's' (slice_subset_of_hoXiTree_le hAcl hs')
          have henc_ins : (insert m' (slice A s)).encard = ((k + 1 : ℕ) : ℕ∞) := by
            rw [Set.encard_insert_of_notMem hm's, hencard, Nat.cast_add, Nat.cast_one]
          rw [Set.mem_preimage, mem_atLeastSliceSet_iff]
          have hfw : (WithScott.ofScott (f x)).word = s' := by
            simp only [f, Function.comp_apply, WithScott.ofScott_toScott, levelProj_word, s']
          rw [hfw, ← henc_ins]
          exact Set.encard_le_encard hins
      have hAC : A ⊆ C :=
        (isPreirreducible_iff_isClosed_union_isClosed.mp hAirr.isPreirreducible
          B C hBcl hCcl hcov).resolve_left hnotAB
      let t : Finset (Set (WithScott HoXiPoset)) :=
        F.image fun m ↦ Set.Iic (WithScott.toScott ⟨m, s⟩)
      have htcl : ∀ z ∈ t, IsClosed z := by
        intro z hz
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        exact isClosed_Iic
      have htsub : A ⊆ ⋃₀ (t : Set (Set (WithScott HoXiPoset))) := by
        intro x hxA
        simpa only [t, Finset.coe_image, Set.sUnion_image, Finset.mem_coe, C] using hAC hxA
      obtain ⟨z, hzt, hAz⟩ := isIrreducible_iff_sUnion_isClosed.mp hAirr t htcl htsub
      obtain ⟨m, hmF, rfl⟩ := Finset.mem_image.mp hzt
      have hmA : WithScott.toScott ⟨m, s⟩ ∈ A :=
        mem_slice_iff.mp (hfin.mem_toFinset.mp hmF)
      exact ⟨WithScott.toScott ⟨m, s⟩, Subset.antisymm hAz (hlow.Iic_subset hmA)⟩
    · right
      refine ⟨s, Subset.antisymm ?_ ?_⟩
      · intro x hxA
        rw [mem_levelDownset_iff]
        refine ⟨(WithScott.ofScott x).comp, ?_⟩
        have hs' : (⟨(WithScott.ofScott x).word⟩ : HoXiTree) ≤ ⟨s⟩ := hproj_le x hxA
        have hle := le_of_hoXiTree_le hs' (WithScott.ofScott x).comp
        have hxeq : (⟨(WithScott.ofScott x).comp, (WithScott.ofScott x).word⟩ : HoXiPoset) =
            WithScott.ofScott x := HoXiPoset.ext rfl rfl
        rwa [hxeq] at hle
      · intro x hx
        obtain ⟨m, hxm⟩ := mem_levelDownset_iff.mp hx
        have hmA : WithScott.toScott ⟨m, s⟩ ∈ A := by
          apply mem_slice_iff.mp
          rw [huniv]
          exact Set.mem_univ m
        exact hlow hxm hmA
  · rintro (⟨x, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨isClosed_Iic, isIrreducible_Iic x⟩
    · exact ⟨isClosed_levelDownset s, isIrreducible_levelDownset s⟩

/-- A subset `A` of `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` is Scott-closed and
irreducible if and only if it is either the closure of a singleton `closure {x}` or a level downset
`levelDownset s`. -/
theorem isClosed_and_isIrreducible_iff {A : Set (Topology.WithScott HoXiPoset)} :
    (IsClosed A ∧ IsIrreducible A) ↔
      (∃ x : Topology.WithScott HoXiPoset, A = closure {x}) ∨
      ∃ s : List ℕ, A = levelDownset s := by
  simp only [Topology.IsScott.closure_singleton]
  exact isClosed_and_isIrreducible_iff_Iic

/-! ### Disjointness and order-embedding of level downsets -/

/-- No principal lower set `Set.Iic x` in `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` is
equal to a level downset `levelDownset s`. -/
theorem Iic_ne_levelDownset (x : Topology.WithScott HoXiPoset) (s : List ℕ) :
    Set.Iic x ≠ levelDownset s := by
  intro heq
  let x₀ : HoXiPoset := WithScott.ofScott x
  have hx_mem : x ∈ levelDownset s := heq ▸ Set.self_mem_Iic
  obtain ⟨m₁, hxm₁⟩ := mem_levelDownset_iff.mp hx_mem
  have hlen₁ : s.length ≤ x₀.word.length := word_length_le_of_le hxm₁
  let y : WithScott HoXiPoset := WithScott.toScott ⟨x₀.comp + 1, s⟩
  have hy_mem : y ∈ Set.Iic x := heq.symm ▸ mem_levelDownset_iff.mpr ⟨x₀.comp + 1, le_rfl⟩
  have hyx : (⟨x₀.comp + 1, s⟩ : HoXiPoset) ≤ x₀ := hy_mem
  have hlen₂ : x₀.word.length ≤ s.length := word_length_le_of_le hyx
  have hlen : x₀.word.length = s.length := le_antisymm hlen₂ hlen₁
  rcases eq_or_lt1_of_le_of_length_eq hyx hlen with hy_eq | hy_lt1
  · have hc : x₀.comp + 1 = x₀.comp := congrArg HoXiPoset.comp hy_eq
    omega
  · obtain ⟨_, _, _, hc, _⟩ := lt1_iff.mp hy_lt1
    have hc' : x₀.comp + 1 = x₀.comp := hc
    omega

/-- No singleton closure `closure {x}` in `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` is
equal to a level downset `levelDownset s`. -/
theorem closure_singleton_ne_levelDownset (x : Topology.WithScott HoXiPoset) (s : List ℕ) :
    closure ({x} : Set (Topology.WithScott HoXiPoset)) ≠ levelDownset s := by
  rw [Topology.IsScott.closure_singleton]
  exact Iic_ne_levelDownset x s

/-- Inclusion between level downsets `levelDownset s₁ ⊆ levelDownset s₂` holds if and only if
`⟨s₁⟩ ≤ ⟨s₂⟩` in `Papers.arxiv_1607_03286.HoXiTree`. -/
theorem levelDownset_subset_levelDownset_iff {s₁ s₂ : List ℕ} :
    levelDownset s₁ ⊆ levelDownset s₂ ↔ (⟨s₁⟩ : HoXiTree) ≤ ⟨s₂⟩ := by
  constructor
  · intro hsub
    have hmem : WithScott.toScott ⟨0, s₁⟩ ∈ levelDownset s₂ :=
      hsub (mem_levelDownset_iff.mpr ⟨0, le_rfl⟩)
    obtain ⟨m, hm⟩ := mem_levelDownset_iff.mp hmem
    simpa only [levelProj_def, WithScott.ofScott_toScott] using monotone_levelProj hm
  · intro hle x hx
    obtain ⟨m, hxm⟩ := mem_levelDownset_iff.mp hx
    exact mem_levelDownset_iff.mpr ⟨m, hxm.trans (le_of_hoXiTree_le hle m)⟩

/-- The level-downset map `levelDownset` from `List ℕ` to subsets of
`Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset` is injective. -/
theorem levelDownset_injective : Function.Injective levelDownset := by
  intro s₁ s₂ h
  have h₁ : (⟨s₁⟩ : HoXiTree) ≤ ⟨s₂⟩ := levelDownset_subset_levelDownset_iff.mp h.subset
  have h₂ : (⟨s₂⟩ : HoXiTree) ≤ ⟨s₁⟩ := levelDownset_subset_levelDownset_iff.mp h.symm.subset
  exact congrArg HoXiTree.word (le_antisymm h₁ h₂)

end Papers.arxiv_1607_03286.HoXiPoset
