module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi, "The Ho-Zhao problem",
arXiv:1607.03286v2, https://arxiv.org/abs/1607.03286v2 (DOI: 10.23638/LMCS-14(1:7)2018).
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Order.Domain.ChainComplete
public import Mathlib.Order.Comparable

/-!
# The Ho--Xi Poset and Level Tree

Formalization of Sections 4 and 5.1--5.5 of Ho, Goubault-Larrecq, Jung, and Xi, *The Ho-Zhao
problem* (`arXiv:1607.03286v2`, LMCS 14(1:7) 2018): the poset
$\mathcal{H} = \mathbb{N} \times \mathbb{N}^*$, its quotient realization, equivalence with
$\mathbb{N}_+ \times \mathbb{N}_+^*$, dcpo completeness, Scott topology and principle
$(\ddagger)$, closed irreducibility of point and level downsets, and the level tree $\mathcal{T}$
with its sober Scott topology and Scott-continuous level projection.

## Main declarations & source correspondence (`revision.tex`)

All declarations live under `namespace Papers.arxiv_1607_03286`:

- Section 4 (`\label{sec:hoxi-informal}`): `HoXiRaw`, `hoXiRawSetoid`, `hoXiQuotEquiv`
- Section 5.1 (Proposition 5.1 `\label{prop:char<}`): `wordMin`, `HoXiPoset`, `HoXiPoset.lt1`,
  `HoXiPoset.lt2`, `HoXiPoset.lt3`, `HoXiPoset.comp_lt1_lt2`, `HoXiPoset.comp_lt1_lt3_le`,
  `HoXiPoset.comp_lt2_lt3_le`, `HoXiPoset.comp_lt3_lt2_le`, `HoXiPoset.ltRel`, `HoXiPoset.leRel`,
  `HoXiPoset.instPartialOrder`, `HoXiPoset.isMax_nil`, `HoXiPoset.not_exists_isTop`,
  `HoXiPosetPNat`, `HoXiPoset.pnatOrderIso`
- Section 5.2 (Proposition 5.3 `\label{prop:cofinal chain}`,
  Proposition 5.4 `\label{p:H-is-a-dcpo}`): `HoXiPoset.exists_cofinal_of_isChain`,
  `HoXiPoset.exists_cofinal_of_strictMono`, `HoXiPoset.isLUB_image_cons_of_infinite`,
  `HoXiPoset.instIsDirectedComplete`
- Section 5.3 (Proposition 5.5): `HoXiPoset.isClosed_iff`, `HoXiPoset.level`,
  `HoXiPoset.level_subset_of_isClosed_of_infinite`, `HoXiPoset.levelHomeomorphCofinite`
- Section 5.4 (Proposition 5.6 `\label{p:characterisation}`): `HoXiPoset.levelDownset`,
  `HoXiPoset.isClosed_closure_singleton`, `HoXiPoset.isIrreducible_closure_singleton`,
  `HoXiPoset.isClosed_levelDownset`, `HoXiPoset.isIrreducible_levelDownset`,
  `HoXiPoset.levelDownset_nil`, `HoXiPoset.levelDownset_cons_subset`,
  `HoXiPoset.closure_iUnion_levelDownset_cons`
- Section 5.5 (Proposition 5.8 `\label{p:tree}`, Proposition 5.9 `\label{p:level function l}`):
  `HoXiTree`, `HoXiTree.instPartialOrder`, `HoXiTree.instOrderTop`,
  `HoXiPoset.le_of_hoXiTree_le`, `HoXiTree.isChain_Ici`, `HoXiTree.instLinearOrderIci`,
  `HoXiTree.not_wellFoundedGT`, `HoXiTree.instIsDirectedComplete`, `HoXiTree.isClosed_iff`,
  `HoXiPoset.levelProj`, `HoXiPoset.continuous_levelProj`, `HoXiPoset.scottContinuous_levelProj`,
  `HoXiTree.instQuasiSoberWithScott`
-/

@[expose] public section

open Set Topology Order

namespace Papers.arxiv_1607_03286

section Helpers

private lemma foldr_min_mem {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (x : α), l.foldr min x ∈ x :: l
  | [], _ => List.mem_cons_self
  | a :: l, x => by
    simp only [List.foldr_cons]
    rcases le_total a (l.foldr min x) with h | h
    · rw [min_eq_left h]; exact List.mem_cons_of_mem x List.mem_cons_self
    · rw [min_eq_right h]
      rcases List.mem_cons.mp (foldr_min_mem l x) with hm | hm
      · rw [hm]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_cons_of_mem a hm)

private lemma foldr_min_le_mem {α : Type*} [LinearOrder α] :
    ∀ {l : List α} {x a : α}, a ∈ l → l.foldr min x ≤ a
  | [], _, _, ha => (List.not_mem_nil ha).elim
  | _ :: _, _, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (foldr_min_le_mem ha')

/-- Minimum element of a nonempty list of natural numbers, guarded against `[]`. -/
def wordMin (t : List ℕ) (ht : t ≠ []) : ℕ := t.foldr min (t.head ht)

/-- Unfolding equation for `Papers.arxiv_1607_03286.wordMin`. -/
theorem wordMin_def (t : List ℕ) (ht : t ≠ []) :
    wordMin t ht = t.foldr min (t.head ht) := rfl

/-- `Papers.arxiv_1607_03286.wordMin t ht` belongs to `t`. -/
theorem wordMin_mem (t : List ℕ) (ht : t ≠ []) : wordMin t ht ∈ t := by
  rcases List.mem_cons.mp (foldr_min_mem t (t.head ht)) with h | h
  · rw [wordMin_def, h]; exact List.head_mem ht
  · exact h

/-- `Papers.arxiv_1607_03286.wordMin t ht` is at most every element of `t`. -/
theorem wordMin_le {t : List ℕ} (ht : t ≠ []) {a : ℕ} (ha : a ∈ t) : wordMin t ht ≤ a :=
  foldr_min_le_mem ha

/-- `Papers.arxiv_1607_03286.wordMin t ht ≤ m'` holds iff some entry of `t` is at most `m'`. -/
@[simp, grind =]
theorem wordMin_le_iff {t : List ℕ} (ht : t ≠ []) {m' : ℕ} :
    wordMin t ht ≤ m' ↔ ∃ a ∈ t, a ≤ m' :=
  ⟨fun h ↦ ⟨wordMin t ht, wordMin_mem t ht, h⟩, fun ⟨_, ha, hm⟩ ↦ (wordMin_le ht ha).trans hm⟩

private lemma comp_mono {α β γ : Type*} {r₁ r₂ : α → β → Prop} {p₁ p₂ : β → γ → Prop}
    (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂) : Relation.Comp r₁ p₁ ≤ Relation.Comp r₂ p₂ :=
  fun _ _ ⟨b, hab, hbc⟩ ↦ ⟨b, hr _ _ hab, hp _ _ hbc⟩

private lemma sup_comp {α β γ : Type*} (r₁ r₂ : α → β → Prop) (p : β → γ → Prop) :
    Relation.Comp (r₁ ⊔ r₂) p = Relation.Comp r₁ p ⊔ Relation.Comp r₂ p := by
  ext x z; constructor
  · rintro ⟨b, h₁ | h₂, hbc⟩; exacts [Or.inl ⟨b, h₁, hbc⟩, Or.inr ⟨b, h₂, hbc⟩]
  · rintro (⟨b, h, hbc⟩ | ⟨b, h, hbc⟩); exacts [⟨b, Or.inl h, hbc⟩, ⟨b, Or.inr h, hbc⟩]

private lemma comp_sup {α β γ : Type*} (r : α → β → Prop) (p₁ p₂ : β → γ → Prop) :
    Relation.Comp r (p₁ ⊔ p₂) = Relation.Comp r p₁ ⊔ Relation.Comp r p₂ := by
  ext x z; constructor
  · rintro ⟨b, hab, h₁ | h₂⟩; exacts [Or.inl ⟨b, hab, h₁⟩, Or.inr ⟨b, hab, h₂⟩]
  · rintro (⟨b, hab, h⟩ | ⟨b, hab, h⟩); exacts [⟨b, hab, Or.inl h⟩, ⟨b, hab, Or.inr h⟩]

private lemma exists_mem_gt_of_infinite {N : Set ℕ} (hN : N.Infinite) (K : ℕ) :
    ∃ n ∈ N, K < n := by
  by_contra! hle; exact hN ((Set.finite_le_nat K).subset fun n hn ↦ hle n hn)

private lemma exists_cofinal_of_isChain_gen {P : Type*} [PartialOrder P]
    (word : P → List ℕ) (mk1 : P → ℕ → P)
    (hlen : ∀ {x y : P}, x < y → (word y).length ≤ (word x).length)
    (heq1 : ∀ {x y : P}, x < y → (word y).length = (word x).length →
      ∃ n₀ n, word x = n₀ :: (word x).tail ∧ y = mk1 x n ∧ n₀ < n)
    (hmk1_lt : ∀ x₀ n₁ n₂, n₁ < n₂ → mk1 x₀ n₁ < mk1 x₀ n₂)
    {C : Set P} (hCne : C.Nonempty) (hCchain : IsChain (· ≤ ·) C)
    (hCnoTop : ¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) :
    ∃ (x₀ : P) (n₀ : ℕ) (N : Set ℕ), word x₀ = n₀ :: (word x₀).tail ∧ N.Infinite ∧
      (fun n ↦ mk1 x₀ n) '' N ⊆ C ∧ ∀ y ∈ C, ∃ n ∈ N, y ≤ mk1 x₀ n := by
  classical
  have hexLen : ∃ k : ℕ, ∃ x ∈ C, (word x).length = k :=
    let ⟨x, hx⟩ := hCne; ⟨(word x).length, x, hx, rfl⟩
  let k₀ := Nat.find hexLen
  obtain ⟨x₀, hx₀C, hx₀len⟩ := Nat.find_spec hexLen
  have hk₀_min : ∀ y ∈ C, k₀ ≤ (word y).length := fun y hy ↦ Nat.find_min' hexLen ⟨y, hy, rfl⟩
  have hnot_top : ∃ x₁ ∈ C, ¬ x₁ ≤ x₀ := by by_contra! hall; exact hCnoTop ⟨x₀, hx₀C, hall⟩
  obtain ⟨x₁, hx₁C, hx₁nle⟩ := hnot_top
  have hx₀x₁ : x₀ < x₁ := hCchain.lt_of_not_ge hx₁C hx₀C hx₁nle
  have hx₁len : (word x₁).length = (word x₀).length :=
    le_antisymm (hlen hx₀x₁) (hx₀len ▸ hk₀_min x₁ hx₁C)
  obtain ⟨n₀, n₁, hx₀w, hx₁eq, _⟩ := heq1 hx₀x₁ hx₁len
  let N : Set ℕ := {n : ℕ | mk1 x₀ n ∈ C}
  have hcof : ∀ y ∈ C, ∃ n ∈ N, y ≤ mk1 x₀ n := by
    intro y hyC
    rcases hCchain.total hyC hx₁C with hyx₁ | hx₁y
    · exact ⟨n₁, show mk1 x₀ n₁ ∈ C from hx₁eq ▸ hx₁C, hx₁eq ▸ hyx₁⟩
    · have hx₀y : x₀ < y := hx₀x₁.trans_le hx₁y
      have hylen : (word y).length = (word x₀).length :=
        le_antisymm (hlen hx₀y) (hx₀len ▸ hk₀_min y hyC)
      obtain ⟨_, n, _, hyeq, _⟩ := heq1 hx₀y hylen
      exact ⟨n, show mk1 x₀ n ∈ C from hyeq ▸ hyC, hyeq ▸ le_rfl⟩
  have hNinf : N.Infinite := by
    intro hNfin
    have hn₁N : n₁ ∈ N := show mk1 x₀ n₁ ∈ C from hx₁eq ▸ hx₁C
    let nmax := hNfin.toFinset.max' ⟨n₁, hNfin.mem_toFinset.mpr hn₁N⟩
    have hnmaxN : nmax ∈ N := hNfin.mem_toFinset.mp (Finset.max'_mem _ _)
    refine hCnoTop ⟨mk1 x₀ nmax, hnmaxN, fun y hyC ↦ ?_⟩
    obtain ⟨n, hnN, hyn⟩ := hcof y hyC
    rcases (Finset.le_max' _ n (hNfin.mem_toFinset.mpr hnN)).eq_or_lt with hnm | hlt
    · rw [hnm] at hyn; exact hyn
    · exact hyn.trans (hmk1_lt x₀ n nmax hlt).le
  exact ⟨x₀, n₀, N, hx₀w, hNinf, fun _ ⟨_, hn, heq⟩ ↦ heq ▸ hn, hcof⟩

private lemma isChainComplete_of_cofinal {P : Type*} [PartialOrder P] {ι : Type*}
    (S : ι → Set P) (u : ι → P) (hSlub : ∀ i, IsLUB (S i) (u i))
    (hcof : ∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → (¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) →
      ∃ i, S i ⊆ C ∧ ∀ y ∈ C, ∃ z ∈ S i, y ≤ z) : IsChainComplete P where
  exists_isLUB C hCne hCch := by
    by_cases htop : ∃ x ∈ C, ∀ y ∈ C, y ≤ x
    · obtain ⟨x, hxC, hx⟩ := htop; exact ⟨x, hx, fun _ hb ↦ hb hxC⟩
    · obtain ⟨i, hsub, hc⟩ := hcof hCne hCch htop
      exact ⟨u i, fun y hy ↦ let ⟨_, hzS, hyz⟩ := hc y hy; hyz.trans ((hSlub i).1 hzS),
        fun _ hb ↦ (hSlub i).2 fun _ hx ↦ hb (hsub hx)⟩

private lemma isClosed_withScott_iff_of_cofinal {P : Type*} [PartialOrder P]
    [IsDirectedComplete P] {ι : Type*} (S : ι → Set P) (u : ι → P)
    (hSne : ∀ i, (S i).Nonempty) (hSch : ∀ i, IsChain (· ≤ ·) (S i))
    (hSlub : ∀ i, IsLUB (S i) (u i))
    (hcof : ∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → (¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) →
      ∃ i, S i ⊆ C ∧ ∀ y ∈ C, ∃ z ∈ S i, y ≤ z) {A : Set (Topology.WithScott P)} :
    IsClosed A ↔ IsLowerSet A ∧ ∀ i,
      (∀ x ∈ S i, Topology.WithScott.toScott x ∈ A) → Topology.WithScott.toScott (u i) ∈ A := by
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_chainSupClosed]
  refine and_congr_right fun _ ↦ ⟨fun hch i hSA ↦ ?_, fun hseq C hCA hCne hCch v hv ↦ ?_⟩
  · have hDsub : WithScott.toScott '' S i ⊆ A := fun _ ⟨x, hx, ex⟩ ↦ ex ▸ hSA x hx
    have hDch : IsChain (· ≤ ·) (WithScott.toScott '' S i) :=
      fun _ ⟨_, hx, ex⟩ _ ⟨_, hy, ey⟩ _ ↦ ex ▸ ey ▸ (hSch i).total hx hy
    have hDlub : IsLUB (WithScott.toScott '' S i) (WithScott.toScott (u i)) :=
      ⟨fun _ ⟨_, hx, ex⟩ ↦ ex ▸ (hSlub i).1 hx, fun _ hb ↦ (hSlub i).2 fun x hx ↦ hb ⟨x, hx, rfl⟩⟩
    exact hch hDsub ((hSne i).image _) hDch hDlub
  · by_cases htop : ∃ x ∈ C, ∀ y ∈ C, y ≤ x
    · obtain ⟨x, hxC, hx⟩ := htop; exact (hv.unique ⟨hx, fun _ hb ↦ hb hxC⟩) ▸ hCA hxC
    · have hC₀ch : IsChain (· ≤ ·) (WithScott.ofScott '' C) :=
        fun _ ⟨_, hx, ex⟩ _ ⟨_, hy, ey⟩ _ ↦ ex ▸ ey ▸ hCch.total hx hy
      have hC₀nt : ¬ ∃ x ∈ WithScott.ofScott '' C, ∀ y ∈ WithScott.ofScott '' C, y ≤ x := by
        rintro ⟨_, ⟨x', hx'C, rfl⟩, hx'⟩
        exact htop ⟨x', hx'C, fun y hyC ↦ hx' (WithScott.ofScott y) ⟨y, hyC, rfl⟩⟩
      obtain ⟨i, hsub, hc⟩ := hcof (hCne.image _) hC₀ch hC₀nt
      have hSA : ∀ x ∈ S i, WithScott.toScott x ∈ A := fun x hxS ↦ by
        obtain ⟨y, hyC, hy⟩ := hsub hxS; exact (WithScott.ofScott.injective hy.symm) ▸ hCA hyC
      have hlub : IsLUB C (WithScott.toScott (u i)) :=
        ⟨fun y hyC ↦ let ⟨z, hzS, hyz⟩ := hc _ ⟨y, hyC, rfl⟩; hyz.trans ((hSlub i).1 hzS),
         fun _ hb ↦ (hSlub i).2 fun _ hxS ↦ let ⟨_, hyC, hy⟩ := hsub hxS; hy ▸ hb hyC⟩
      exact (hv.unique hlub) ▸ hseq i hSA

end Helpers

/-- Carrier $\mathbb{N} \times \mathbb{N}^*$ of the Ho--Xi poset $\mathcal{H}$. -/
@[ext]
structure HoXiPoset where
  /-- Component index in $\mathbb{N}$. -/
  comp : ℕ
  /-- Word (level index) in $\mathbb{N}^*$. -/
  word : List ℕ
deriving DecidableEq

namespace HoXiPoset

/-- `Papers.arxiv_1607_03286.HoXiPoset` is countable. -/
instance instCountable : Countable HoXiPoset :=
  Countable.of_equiv (ℕ × List ℕ)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.comp, x.word), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Papers.arxiv_1607_03286.HoXiPoset` is nontrivial. -/
instance instNontrivial : Nontrivial HoXiPoset :=
  ⟨⟨⟨0, []⟩, ⟨1, []⟩, by simp [HoXiPoset.ext_iff]⟩⟩

/-- Default inhabitant `⟨0, []⟩` of `Papers.arxiv_1607_03286.HoXiPoset`. -/
instance instInhabited : Inhabited HoXiPoset := ⟨⟨0, []⟩⟩

/-- First generating relation: `(m, n :: s) <_1 (m, n' :: s)` for `n < n'`. -/
def lt1 (x y : HoXiPoset) : Prop := ∃ m n n' s, x = ⟨m, n :: s⟩ ∧ y = ⟨m, n' :: s⟩ ∧ n < n'
/-- Second generating relation: `(m, t ++ s) <_2 (m, s)` for nonempty `t`. -/
def lt2 (x y : HoXiPoset) : Prop := ∃ m t s, t ≠ [] ∧ x = ⟨m, t ++ s⟩ ∧ y = ⟨m, s⟩
/-- Third generating relation: `(m, t ++ s) <_3 (m', s)` for nonempty `t` with
`wordMin t ht ≤ m'`. -/
def lt3 (x y : HoXiPoset) : Prop :=
  ∃ (m m' : ℕ) (t s : List ℕ) (ht : t ≠ []), x = ⟨m, t ++ s⟩ ∧ y = ⟨m', s⟩ ∧ wordMin t ht ≤ m'

theorem lt1_iff {x y : HoXiPoset} :
    lt1 x y ↔ ∃ n n' s, x.comp = y.comp ∧ x.word = n :: s ∧ y.word = n' :: s ∧ n < n' :=
  ⟨fun ⟨_, n, n', s, hx, hy, h⟩ ↦ ⟨n, n', s, by simp [hx, hy], by simp [hx], by simp [hy], h⟩,
   fun ⟨n, n', s, hc, hx, hy, h⟩ ↦
     ⟨y.comp, n, n', s, HoXiPoset.ext hc hx, HoXiPoset.ext rfl hy, h⟩⟩

theorem lt2_iff {x y : HoXiPoset} :
    lt2 x y ↔ ∃ t : List ℕ, t ≠ [] ∧ x.comp = y.comp ∧ x.word = t ++ y.word :=
  ⟨fun ⟨_, t, _, ht, hx, hy⟩ ↦ ⟨t, ht, by simp [hx, hy], by simp [hx, hy]⟩,
   fun ⟨t, ht, hc, hw⟩ ↦ ⟨y.comp, t, y.word, ht, HoXiPoset.ext hc hw, HoXiPoset.ext rfl rfl⟩⟩

theorem lt3_iff {x y : HoXiPoset} :
    lt3 x y ↔ ∃ (t : List ℕ) (ht : t ≠ []), x.word = t ++ y.word ∧ wordMin t ht ≤ y.comp :=
  ⟨fun ⟨_, _, t, _, ht, hx, hy, hm⟩ ↦ ⟨t, ht, by simp [hx, hy], by simp [hy, hm]⟩,
   fun ⟨t, ht, hw, hm⟩ ↦
     ⟨x.comp, y.comp, t, y.word, ht, HoXiPoset.ext rfl hw, HoXiPoset.ext rfl rfl, hm⟩⟩

private lemma lt1_len {x y : HoXiPoset} (h : lt1 x y) : y.word.length = x.word.length := by
  rcases h with ⟨_, _, _, _, rfl, rfl, _⟩; rfl
private lemma lt2_len {x y : HoXiPoset} (h : lt2 x y) : y.word.length < x.word.length := by
  rcases h with ⟨_, t, _, ht, rfl, rfl⟩; simpa [List.length_append] using List.length_pos_iff.mpr ht
private lemma lt3_len {x y : HoXiPoset} (h : lt3 x y) : y.word.length < x.word.length := by
  rcases h with ⟨_, _, t, _, ht, rfl, rfl, _⟩
  simpa [List.length_append] using List.length_pos_iff.mpr ht

/-- `lt1` is irreflexive. -/
theorem lt1_irrefl (x : HoXiPoset) : ¬ lt1 x x := by
  rw [lt1_iff]; rintro ⟨n, _, _, _, hx, hy, hlt⟩
  obtain ⟨rfl, _⟩ := List.cons.inj (hx.symm.trans hy); exact Nat.lt_irrefl n hlt

/-- `lt1` is transitive. -/
theorem lt1_trans {x y z : HoXiPoset} (hxy : lt1 x y) (hyz : lt1 y z) : lt1 x z := by
  rw [lt1_iff] at hxy hyz ⊢
  rcases hxy with ⟨n₁, _, s₁, hc₁, hx, hy₁, h₁⟩; rcases hyz with ⟨_, n₂', _, hc₂, hy₂, hz, h₂⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj (hy₁.symm.trans hy₂)
  exact ⟨n₁, n₂', s₁, hc₁.trans hc₂, hx, hz, h₁.trans h₂⟩

/-- `lt2` is irreflexive. -/
theorem lt2_irrefl (x : HoXiPoset) : ¬ lt2 x x := fun h ↦ (lt2_len h).false

/-- `lt2` is transitive. -/
theorem lt2_trans {x y z : HoXiPoset} (hxy : lt2 x y) (hyz : lt2 y z) : lt2 x z := by
  rw [lt2_iff] at hxy hyz ⊢
  rcases hxy with ⟨t₁, ht₁, hc₁, hw₁⟩; rcases hyz with ⟨t₂, ht₂, hc₂, hw₂⟩
  exact ⟨t₁ ++ t₂, List.append_ne_nil_of_left_ne_nil ht₁ t₂, hc₁.trans hc₂,
    by rw [hw₁, hw₂, List.append_assoc]⟩

/-- `lt3` is irreflexive. -/
theorem lt3_irrefl (x : HoXiPoset) : ¬ lt3 x x := fun h ↦ (lt3_len h).false

/-- `lt3` is transitive. -/
theorem lt3_trans {x y z : HoXiPoset} (hxy : lt3 x y) (hyz : lt3 y z) : lt3 x z := by
  rw [lt3_iff] at hxy hyz ⊢
  rcases hxy with ⟨t₁, ht₁, hw₁, _⟩; rcases hyz with ⟨t₂, ht₂, hw₂, hm₂⟩
  refine ⟨t₁ ++ t₂, List.append_ne_nil_of_left_ne_nil ht₁ t₂, ?_, ?_⟩
  · rw [hw₁, hw₂, List.append_assoc]
  exact (wordMin_le_iff _).mpr
    ⟨wordMin t₂ ht₂, List.mem_append_right t₁ (wordMin_mem t₂ ht₂), hm₂⟩

/-- Relational composition `lt1 ; lt2 = lt2`. -/
theorem comp_lt1_lt2 : Relation.Comp lt1 lt2 = lt2 := by
  ext x z; constructor
  · rintro ⟨y, hxy, hyz⟩
    rw [lt1_iff] at hxy; rw [lt2_iff] at hyz ⊢
    rcases hxy with ⟨n, _, _, hc₁, hx, hy, _⟩; rcases hyz with ⟨t, ht, hc₂, hyw⟩
    rcases List.exists_cons_of_ne_nil ht with ⟨_, t', rfl⟩
    obtain ⟨_, hs⟩ := List.cons.inj (by simpa using hy.symm.trans hyw)
    exact ⟨n :: t', List.cons_ne_nil _ _, hc₁.trans hc₂, by rw [hx, hs, List.cons_append]⟩
  · intro hxz; rw [lt2_iff] at hxz; rcases hxz with ⟨t, ht, hc, hw⟩
    rcases List.exists_cons_of_ne_nil ht with ⟨n, t', rfl⟩
    exact ⟨⟨x.comp, (n + 1) :: (t' ++ z.word)⟩,
      lt1_iff.mpr ⟨n, n + 1, t' ++ z.word, rfl, by simpa using hw, rfl, Nat.lt_succ_self n⟩,
      lt2_iff.mpr ⟨(n + 1) :: t', List.cons_ne_nil _ _, hc, rfl⟩⟩

/-- Relational composition `lt1 ; lt3 ≤ lt3`. -/
theorem comp_lt1_lt3_le : Relation.Comp lt1 lt3 ≤ lt3 := by
  rintro x z ⟨y, hxy, hyz⟩
  rw [lt1_iff] at hxy; rw [lt3_iff] at hyz ⊢
  rcases hxy with ⟨n, _, _, _, hx, hy, hlt⟩; rcases hyz with ⟨t, ht, hyw, hm⟩
  rcases List.exists_cons_of_ne_nil ht with ⟨_, t', rfl⟩
  obtain ⟨rfl, hs⟩ := List.cons.inj (by simpa using hy.symm.trans hyw)
  refine ⟨n :: t', List.cons_ne_nil _ _, by rw [hx, hs, List.cons_append], ?_⟩
  rw [wordMin_le_iff] at hm ⊢
  rcases hm with ⟨b, hb, hbm⟩
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact ⟨n, List.mem_cons_self, (Nat.le_of_lt hlt).trans hbm⟩
  · exact ⟨b, List.mem_cons_of_mem n hb', hbm⟩

/-- Relational composition `lt2 ; lt3 ≤ lt3`. -/
theorem comp_lt2_lt3_le : Relation.Comp lt2 lt3 ≤ lt3 := by
  rintro x z ⟨y, hxy, hyz⟩
  rw [lt2_iff] at hxy; rw [lt3_iff] at hyz ⊢
  rcases hxy with ⟨t₁, ht₁, _, hw₁⟩; rcases hyz with ⟨t₂, ht₂, hw₂, hm₂⟩
  refine ⟨t₁ ++ t₂, List.append_ne_nil_of_left_ne_nil ht₁ t₂, ?_, ?_⟩
  · rw [hw₁, hw₂, List.append_assoc]
  exact (wordMin_le_iff _).mpr
    ⟨wordMin t₂ ht₂, List.mem_append_right t₁ (wordMin_mem t₂ ht₂), hm₂⟩

/-- Relational composition `lt3 ; lt2 ≤ lt3`. -/
theorem comp_lt3_lt2_le : Relation.Comp lt3 lt2 ≤ lt3 := by
  rintro x z ⟨y, hxy, hyz⟩
  rw [lt3_iff] at hxy; rw [lt2_iff] at hyz; rw [lt3_iff]
  rcases hxy with ⟨t₁, ht₁, hw₁, hm₁⟩; rcases hyz with ⟨t₂, ht₂, hc, hw₂⟩
  refine ⟨t₁ ++ t₂, List.append_ne_nil_of_left_ne_nil ht₁ t₂, ?_, ?_⟩
  · rw [hw₁, hw₂, List.append_assoc]
  exact (wordMin_le_iff _).mpr
    ⟨wordMin t₁ ht₁, List.mem_append_left t₂ (wordMin_mem t₁ ht₁), hc ▸ hm₁⟩

/-- Strict order relation on $\mathcal{H}$. -/
def ltRel : HoXiPoset → HoXiPoset → Prop :=
  lt1 ⊔ lt2 ⊔ lt3 ⊔ Relation.Comp lt2 lt1 ⊔ Relation.Comp lt3 lt1

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.ltRel`. -/
theorem ltRel_def :
    ltRel = (lt1 ⊔ lt2 ⊔ lt3 ⊔ Relation.Comp lt2 lt1 ⊔ Relation.Comp lt3 lt1) := rfl

private lemma ltRel_len_le {x y : HoXiPoset} (h : ltRel x y) : y.word.length ≤ x.word.length := by
  rcases h with (((h | h) | h) | ⟨_, h₁, h₂⟩) | ⟨_, h₁, h₂⟩
  exacts [(lt1_len h).le, (lt2_len h).le, (lt3_len h).le,
    ((lt1_len h₂).trans_lt (lt2_len h₁)).le, ((lt1_len h₂).trans_lt (lt3_len h₁)).le]

private lemma lt1_of_ltRel_len_eq {x y : HoXiPoset} (h : ltRel x y)
    (hlen : y.word.length = x.word.length) : lt1 x y := by
  rcases h with (((h | h) | h) | ⟨_, h₁, h₂⟩) | ⟨_, h₁, h₂⟩
  · exact h
  · exact absurd hlen (lt2_len h).ne
  · exact absurd hlen (lt3_len h).ne
  · exact absurd hlen ((lt1_len h₂).trans_lt (lt2_len h₁)).ne
  · exact absurd hlen ((lt1_len h₂).trans_lt (lt3_len h₁)).ne

/-- `Papers.arxiv_1607_03286.HoXiPoset.ltRel` is irreflexive. -/
theorem ltRel_irrefl (x : HoXiPoset) : ¬ ltRel x x :=
  fun h ↦ lt1_irrefl x (lt1_of_ltRel_len_eq h rfl)

private lemma lt1_comp_ltRel_le : Relation.Comp lt1 ltRel ≤ ltRel := by
  simp only [ltRel_def, comp_sup]
  refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
  · exact le_trans (fun _ _ ⟨_, h₁, h₂⟩ ↦ lt1_trans h₁ h₂)
      (le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left)
  · rw [comp_lt1_lt2]
    exact le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left
  · exact comp_lt1_lt3_le.trans (le_sup_right.trans <| le_sup_left.trans le_sup_left)
  · rw [← Relation.comp_assoc, comp_lt1_lt2]; exact le_sup_right.trans le_sup_left
  · rw [← Relation.comp_assoc]; exact (comp_mono comp_lt1_lt3_le le_rfl).trans le_sup_right

private lemma lt2_comp_ltRel_le : Relation.Comp lt2 ltRel ≤ ltRel := by
  simp only [ltRel_def, comp_sup]
  refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
  · exact le_sup_right.trans le_sup_left
  · exact le_trans (fun _ _ ⟨_, h₁, h₂⟩ ↦ lt2_trans h₁ h₂)
      (le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left)
  · exact comp_lt2_lt3_le.trans (le_sup_right.trans <| le_sup_left.trans le_sup_left)
  · rw [← Relation.comp_assoc]
    exact (comp_mono (fun _ _ ⟨_, h₁, h₂⟩ ↦ lt2_trans h₁ h₂) le_rfl).trans
      (le_sup_right.trans le_sup_left)
  · rw [← Relation.comp_assoc]; exact (comp_mono comp_lt2_lt3_le le_rfl).trans le_sup_right

private lemma lt3_comp_ltRel_le : Relation.Comp lt3 ltRel ≤ ltRel := by
  simp only [ltRel_def, comp_sup]
  refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
  · exact le_sup_right
  · exact comp_lt3_lt2_le.trans (le_sup_right.trans <| le_sup_left.trans le_sup_left)
  · exact le_trans (fun _ _ ⟨_, h₁, h₂⟩ ↦ lt3_trans h₁ h₂)
      (le_sup_right.trans <| le_sup_left.trans le_sup_left)
  · rw [← Relation.comp_assoc]; exact (comp_mono comp_lt3_lt2_le le_rfl).trans le_sup_right
  · rw [← Relation.comp_assoc]
    exact (comp_mono (fun _ _ ⟨_, h₁, h₂⟩ ↦ lt3_trans h₁ h₂) le_rfl).trans le_sup_right

/-- `Papers.arxiv_1607_03286.HoXiPoset.ltRel` is transitive. -/
theorem ltRel_trans {x y z : HoXiPoset} (hxy : ltRel x y) (hyz : ltRel y z) : ltRel x z := by
  have hcomp : Relation.Comp ltRel ltRel ≤ ltRel := by
    conv_lhs => rw [ltRel_def]
    simp only [sup_comp]
    refine sup_le (sup_le (sup_le (sup_le lt1_comp_ltRel_le lt2_comp_ltRel_le)
      lt3_comp_ltRel_le) ?_) ?_
    · rw [Relation.comp_assoc]; exact (comp_mono le_rfl lt1_comp_ltRel_le).trans lt2_comp_ltRel_le
    · rw [Relation.comp_assoc]; exact (comp_mono le_rfl lt1_comp_ltRel_le).trans lt3_comp_ltRel_le
  exact hcomp x z ⟨y, hxy, hyz⟩

/-- Reflexive closure of `Papers.arxiv_1607_03286.HoXiPoset.ltRel`. -/
def leRel (x y : HoXiPoset) : Prop := x = y ∨ ltRel x y

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.leRel`. -/
theorem leRel_def (x y : HoXiPoset) : leRel x y = (x = y ∨ ltRel x y) := rfl

/-- Partial-order instance on `Papers.arxiv_1607_03286.HoXiPoset` generated by `leRel` and `ltRel`.
-/
instance instPartialOrder : PartialOrder HoXiPoset where
  le := leRel
  lt := ltRel
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (ltRel_trans hxy hyz)
  lt_iff_le_not_ge a b := ⟨fun hab ↦ ⟨Or.inr hab, fun h ↦ by
      rcases h with heq | hba
      · subst heq; exact ltRel_irrefl b hab
      · exact ltRel_irrefl a (ltRel_trans hab hba)⟩,
    fun ⟨hab, hnot⟩ ↦ by
      rcases hab with rfl | hab
      · exact absurd (Or.inl rfl) hnot
      · exact hab⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab; · rfl
    rcases hba with rfl | hba; · rfl
    exact absurd (ltRel_trans hab hba) (ltRel_irrefl a)

/-- Characterization of `<` on `Papers.arxiv_1607_03286.HoXiPoset` as `ltRel`. -/
theorem lt_iff_ltRel {x y : HoXiPoset} : x < y ↔ ltRel x y := Iff.rfl

/-- Characterization of `≤` on `Papers.arxiv_1607_03286.HoXiPoset` as `leRel`. -/
theorem le_iff_leRel {x y : HoXiPoset} : x ≤ y ↔ x = y ∨ ltRel x y := Iff.rfl

/-- Case expansion for `<` on `Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem lt_iff_cases {x y : HoXiPoset} :
    x < y ↔
      lt1 x y ∨ lt2 x y ∨ lt3 x y ∨ Relation.Comp lt2 lt1 x y ∨ Relation.Comp lt3 lt1 x y := by
  simp only [lt_iff_ltRel, ltRel_def, Pi.sup_apply, sup_Prop_eq]; tauto

private lemma of_lt1 {x y : HoXiPoset} (h : lt1 x y) : x < y := Or.inl (Or.inl (Or.inl (Or.inl h)))
private lemma of_lt2 {x y : HoXiPoset} (h : lt2 x y) : x < y := Or.inl (Or.inl (Or.inl (Or.inr h)))
private lemma of_lt3 {x y : HoXiPoset} (h : lt3 x y) : x < y := Or.inl (Or.inl (Or.inr h))

/-- Every element `⟨m, []⟩` with empty word is maximal in `Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem isMax_nil (m : ℕ) : IsMax (⟨m, []⟩ : HoXiPoset) := by
  intro y hy; rcases hy with rfl | hlt; · exact le_rfl
  have hnil : y.word = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (ltRel_len_le hlt))
  rcases lt1_of_ltRel_len_eq hlt (by simp [hnil]) with ⟨_, _, _, _, hbad, _⟩
  simp at hbad

/-- `Papers.arxiv_1607_03286.HoXiPoset` has no greatest element. -/
instance instNoTopOrder : NoTopOrder HoXiPoset where
  exists_not_le x := by
    by_cases h0 : (⟨0, []⟩ : HoXiPoset) ≤ x
    · have hx0 : x = ⟨0, []⟩ := (isMax_nil 0).eq_of_ge h0
      refine ⟨⟨1, []⟩, fun h1 ↦ ?_⟩
      have hx1 : x = ⟨1, []⟩ := (isMax_nil 1).eq_of_ge h1
      have : (0 : ℕ) = 1 := congrArg HoXiPoset.comp (hx0.symm.trans hx1)
      omega
    · exact ⟨⟨0, []⟩, h0⟩

/-- `Papers.arxiv_1607_03286.HoXiPoset` has no greatest element. -/
theorem not_exists_isTop : ¬ ∃ t : HoXiPoset, IsTop t := by
  rintro ⟨t, ht⟩; obtain ⟨b, hb⟩ := NoTopOrder.exists_not_le t; exact hb (ht b)

end HoXiPoset

/-- Raw triple carrier $\mathbb{N} \times (\mathbb{N} \cup \{\infty\}) \times \mathbb{N}^*$
used in Section 4 to construct $\mathcal{H}$ as a quotient. -/
abbrev HoXiRaw := ℕ × WithTop ℕ × List ℕ

/-- Representative projection from `Papers.arxiv_1607_03286.HoXiRaw` to
`Papers.arxiv_1607_03286.HoXiPoset`. -/
def hoXiRawProj (x : HoXiRaw) : HoXiPoset :=
  match x.2.1 with | ⊤ => ⟨x.1, x.2.2⟩ | (n : ℕ) => ⟨x.1, n :: x.2.2⟩

@[simp] theorem hoXiRawProj_top (m : ℕ) (s : List ℕ) : hoXiRawProj (m, ⊤, s) = ⟨m, s⟩ := rfl
@[simp] theorem hoXiRawProj_coe (m n : ℕ) (s : List ℕ) :
    hoXiRawProj (m, (n : ℕ), s) = ⟨m, n :: s⟩ := rfl

/-- Generating identification `(m, ↑n, s) ~ (m, ⊤, n :: s)` on `Papers.arxiv_1607_03286.HoXiRaw`. -/
def hoXiRawRel (x y : HoXiRaw) : Prop :=
  x = y ∨
    (∃ (m n : ℕ) (s : List ℕ), x = (m, (n : WithTop ℕ), s) ∧ y = (m, ⊤, n :: s)) ∨
    (∃ (m n : ℕ) (s : List ℕ), y = (m, (n : WithTop ℕ), s) ∧ x = (m, ⊤, n :: s))

/-- Characterization of `Papers.arxiv_1607_03286.hoXiRawRel` as equality of
`Papers.arxiv_1607_03286.hoXiRawProj` values. -/
theorem hoXiRawRel_iff_proj_eq {x y : HoXiRaw} :
    hoXiRawRel x y ↔ hoXiRawProj x = hoXiRawProj y := by
  rcases x with ⟨m₁, k₁, s₁⟩; rcases y with ⟨m₂, k₂, s₂⟩
  cases k₁ <;> cases k₂ <;> simp [hoXiRawRel, hoXiRawProj, HoXiPoset.ext_iff, eq_comm]

/-- Setoid on `Papers.arxiv_1607_03286.HoXiRaw` identifying `(m, ↑n, s)` with `(m, ⊤, n :: s)`. -/
def hoXiRawSetoid : Setoid HoXiRaw where
  r := hoXiRawRel
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ hoXiRawRel_iff_proj_eq.mpr (hoXiRawRel_iff_proj_eq.mp h).symm
      trans := fun h₁ h₂ ↦ hoXiRawRel_iff_proj_eq.mpr
        ((hoXiRawRel_iff_proj_eq.mp h₁).trans (hoXiRawRel_iff_proj_eq.mp h₂)) }

/-- Explicit identification `(m, ↑n, s) ~ (m, ⊤, n :: s)` in
`Papers.arxiv_1607_03286.hoXiRawSetoid`. -/
theorem hoXiRawSetoid_coe_top (m n : ℕ) (s : List ℕ) :
    hoXiRawSetoid.r (m, (n : WithTop ℕ), s) (m, ⊤, n :: s) :=
  Or.inr (Or.inl ⟨m, n, s, rfl, rfl⟩)

/-- Canonical bijection between the Section 4 quotient and `Papers.arxiv_1607_03286.HoXiPoset`. -/
def hoXiQuotEquiv : Quotient hoXiRawSetoid ≃ HoXiPoset where
  toFun := Quotient.lift hoXiRawProj (fun _ _ h ↦ hoXiRawRel_iff_proj_eq.mp h)
  invFun x := ⟦(x.comp, ⊤, x.word)⟧
  left_inv q := by
    induction q using Quotient.ind with
    | _ x => exact Quotient.sound (hoXiRawRel_iff_proj_eq.mpr rfl)
  right_inv _ := rfl

@[simp] theorem hoXiQuotEquiv_mk_top (m : ℕ) (s : List ℕ) :
    hoXiQuotEquiv ⟦(m, ⊤, s)⟧ = ⟨m, s⟩ := rfl
@[simp] theorem hoXiQuotEquiv_mk_coe (m n : ℕ) (s : List ℕ) :
    hoXiQuotEquiv ⟦(m, (n : ℕ), s)⟧ = ⟨m, n :: s⟩ := rfl
@[simp] theorem hoXiQuotEquiv_symm_apply (x : HoXiPoset) :
    hoXiQuotEquiv.symm x = ⟦(x.comp, ⊤, x.word)⟧ := rfl

/-- Positive-integer variant $\mathbb{N}_+ \times \mathbb{N}_+^*$ of the Ho--Xi poset. -/
@[ext]
structure HoXiPosetPNat where
  /-- Positive-integer component index in $\mathbb{N}_+$. -/
  comp : ℕ+
  /-- Positive-integer word in $\mathbb{N}_+^*$. -/
  word : List ℕ+
deriving DecidableEq

namespace HoXiPosetPNat

/-- Minimum element of a nonempty list of positive integers. -/
def wordMin (t : List ℕ+) (ht : t ≠ []) : ℕ+ := t.foldr min (t.head ht)

@[simp, grind =]
theorem wordMin_le_iff {t : List ℕ+} (ht : t ≠ []) {m' : ℕ+} :
    wordMin t ht ≤ m' ↔ ∃ a ∈ t, a ≤ m' := by
  constructor
  · intro h; refine ⟨wordMin t ht, ?_, h⟩
    rcases List.mem_cons.mp (foldr_min_mem t (t.head ht)) with hm | hm
    · rw [wordMin, hm]; exact List.head_mem ht
    · exact hm
  · rintro ⟨_, ha, ham⟩; exact (foldr_min_le_mem ha).trans ham

/-- First generating relation on `Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
def lt1 (x y : HoXiPosetPNat) : Prop := ∃ m n n' s, x = ⟨m, n :: s⟩ ∧ y = ⟨m, n' :: s⟩ ∧ n < n'
/-- Second generating relation on `Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
def lt2 (x y : HoXiPosetPNat) : Prop := ∃ m t s, t ≠ [] ∧ x = ⟨m, t ++ s⟩ ∧ y = ⟨m, s⟩
/-- Third generating relation on `Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
def lt3 (x y : HoXiPosetPNat) : Prop :=
  ∃ (m m' : ℕ+) (t s : List ℕ+) (ht : t ≠ []), x = ⟨m, t ++ s⟩ ∧ y = ⟨m', s⟩ ∧ wordMin t ht ≤ m'
/-- Strict order relation on `Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
def ltRel : HoXiPosetPNat → HoXiPosetPNat → Prop :=
  lt1 ⊔ lt2 ⊔ lt3 ⊔ Relation.Comp lt2 lt1 ⊔ Relation.Comp lt3 lt1
/-- Partial-order relation on `Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
def leRel (x y : HoXiPosetPNat) : Prop := x = y ∨ ltRel x y

/-- Shift equivalence from `Papers.arxiv_1607_03286.HoXiPoset` to
`Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
def shiftEquiv : HoXiPoset ≃ HoXiPosetPNat where
  toFun x := ⟨x.comp.succPNat, x.word.map Nat.succPNat⟩
  invFun y := ⟨y.comp.natPred, y.word.map PNat.natPred⟩
  left_inv x := by ext <;> simp [Function.comp_def, Nat.natPred_succPNat]
  right_inv y := by ext <;> simp [Function.comp_def, PNat.succPNat_natPred]

private lemma shift_eq_iff {x : HoXiPoset} {m : ℕ+} {w : List ℕ+} :
    shiftEquiv x = ⟨m, w⟩ ↔ x = ⟨m.natPred, w.map PNat.natPred⟩ :=
  ⟨fun h ↦ by
      have h' := congrArg shiftEquiv.symm h
      rw [Equiv.symm_apply_apply] at h'
      exact h',
   fun h ↦ by
      have h' := congrArg shiftEquiv h
      rw [h']
      exact shiftEquiv.apply_symm_apply ⟨m, w⟩⟩

private lemma lt1_shift {x y : HoXiPoset} :
    lt1 (shiftEquiv x) (shiftEquiv y) ↔ HoXiPoset.lt1 x y := by
  constructor
  · rintro ⟨m, n, n', s, hx, hy, hlt⟩; rw [shift_eq_iff] at hx hy
    exact ⟨m.natPred, n.natPred, n'.natPred, s.map PNat.natPred, hx, hy,
      PNat.natPred_lt_natPred.mpr hlt⟩
  · rintro ⟨m, n, n', s, rfl, rfl, hlt⟩
    exact ⟨m.succPNat, n.succPNat, n'.succPNat, s.map Nat.succPNat, rfl, rfl,
      PNat.natPred_lt_natPred.mp (by simpa [Nat.natPred_succPNat] using hlt)⟩

private lemma lt2_shift {x y : HoXiPoset} :
    lt2 (shiftEquiv x) (shiftEquiv y) ↔ HoXiPoset.lt2 x y := by
  constructor
  · rintro ⟨m, t, s, ht, hx, hy⟩; rw [shift_eq_iff] at hx hy
    exact ⟨m.natPred, t.map PNat.natPred, s.map PNat.natPred, by simpa using ht,
      by simpa [List.map_append] using hx, hy⟩
  · rintro ⟨m, t, s, ht, rfl, rfl⟩
    exact ⟨m.succPNat, t.map Nat.succPNat, s.map Nat.succPNat, by simpa using ht,
      by simp [shiftEquiv, List.map_append], rfl⟩

private lemma lt3_shift {x y : HoXiPoset} :
    lt3 (shiftEquiv x) (shiftEquiv y) ↔ HoXiPoset.lt3 x y := by
  constructor
  · rintro ⟨m, m', t, s, ht, hx, hy, hm⟩; rw [shift_eq_iff] at hx hy
    have ht' : t.map PNat.natPred ≠ [] := by simpa using ht
    refine ⟨m.natPred, m'.natPred, t.map PNat.natPred, s.map PNat.natPred, ht',
      by simpa [List.map_append] using hx, hy, ?_⟩
    rw [wordMin_le_iff] at hm; rcases hm with ⟨a, ha, ham⟩
    exact (Papers.arxiv_1607_03286.wordMin_le_iff ht').mpr
      ⟨a.natPred, List.mem_map_of_mem ha, PNat.natPred_le_natPred.mpr ham⟩
  · rintro ⟨m, m', t, s, ht, rfl, rfl, hm⟩
    have ht' : t.map Nat.succPNat ≠ [] := by simpa using ht
    refine ⟨m.succPNat, m'.succPNat, t.map Nat.succPNat, s.map Nat.succPNat, ht',
      by simp [shiftEquiv, List.map_append], rfl, ?_⟩
    rw [Papers.arxiv_1607_03286.wordMin_le_iff] at hm; rcases hm with ⟨a, ha, ham⟩
    refine (wordMin_le_iff ht').mpr
      ⟨a.succPNat, List.mem_map_of_mem ha, PNat.natPred_le_natPred.mp ?_⟩
    simpa [Nat.natPred_succPNat] using ham

private lemma comp_equiv {α β : Type*} (e : α ≃ β) {r₁ r₂ : α → α → Prop} {s₁ s₂ : β → β → Prop}
    (h₁ : ∀ x y, s₁ (e x) (e y) ↔ r₁ x y) (h₂ : ∀ x y, s₂ (e x) (e y) ↔ r₂ x y) (x y : α) :
    Relation.Comp s₁ s₂ (e x) (e y) ↔ Relation.Comp r₁ r₂ x y :=
  ⟨fun ⟨z, h₁z, h₂z⟩ ↦
    ⟨e.symm z, (h₁ x _).mp (by simpa using h₁z), (h₂ _ y).mp (by simpa using h₂z)⟩,
   fun ⟨z, h₁z, h₂z⟩ ↦ ⟨e z, (h₁ x z).mpr h₁z, (h₂ z y).mpr h₂z⟩⟩

/-- Equivalence of `ltRel` on `Papers.arxiv_1607_03286.HoXiPosetPNat` with
`Papers.arxiv_1607_03286.HoXiPoset.ltRel` under `shiftEquiv`. -/
theorem ltRel_shift_iff (x y : HoXiPoset) :
    ltRel (shiftEquiv x) (shiftEquiv y) ↔ HoXiPoset.ltRel x y := by
  have hc21 := comp_equiv shiftEquiv (fun _ _ ↦ lt2_shift) (fun _ _ ↦ lt1_shift) x y
  have hc31 := comp_equiv shiftEquiv (fun _ _ ↦ lt3_shift) (fun _ _ ↦ lt1_shift) x y
  simp only [ltRel, HoXiPoset.ltRel_def, Pi.sup_apply, sup_Prop_eq, lt1_shift, lt2_shift,
    lt3_shift, hc21, hc31]

/-- Equivalence of `leRel` on `Papers.arxiv_1607_03286.HoXiPosetPNat` with `≤` on
`Papers.arxiv_1607_03286.HoXiPoset` under `shiftEquiv`. -/
theorem leRel_shift_iff (x y : HoXiPoset) : leRel (shiftEquiv x) (shiftEquiv y) ↔ x ≤ y := by
  simp only [leRel, HoXiPoset.le_iff_leRel, shiftEquiv.injective.eq_iff, ltRel_shift_iff]

/-- Equivalence of `leRel` on `Papers.arxiv_1607_03286.HoXiPosetPNat` with `≤` on `shiftEquiv.symm`.
-/
theorem leRel_symm_iff (x y : HoXiPosetPNat) :
    leRel x y ↔ shiftEquiv.symm x ≤ shiftEquiv.symm y := by
  simpa only [Equiv.apply_symm_apply] using leRel_shift_iff (shiftEquiv.symm x) (shiftEquiv.symm y)

/-- Equivalence of `ltRel` on `Papers.arxiv_1607_03286.HoXiPosetPNat` with `<` on `shiftEquiv.symm`.
-/
theorem ltRel_symm_iff (x y : HoXiPosetPNat) :
    ltRel x y ↔ shiftEquiv.symm x < shiftEquiv.symm y := by
  simpa only [Equiv.apply_symm_apply] using
    (ltRel_shift_iff (shiftEquiv.symm x) (shiftEquiv.symm y)).trans HoXiPoset.lt_iff_ltRel.symm

/-- Partial-order instance on `Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
instance instPartialOrder : PartialOrder HoXiPosetPNat where
  le := leRel
  lt := ltRel
  le_refl x := (leRel_symm_iff x x).mpr le_rfl
  le_trans _ _ _ hxy hyz :=
    (leRel_symm_iff _ _).mpr (((leRel_symm_iff _ _).mp hxy).trans ((leRel_symm_iff _ _).mp hyz))
  lt_iff_le_not_ge x y := by
    simp only [ltRel_symm_iff, leRel_symm_iff]
    exact lt_iff_le_not_ge
  le_antisymm _ _ hxy hyx := shiftEquiv.symm.injective
    (le_antisymm ((leRel_symm_iff _ _).mp hxy) ((leRel_symm_iff _ _).mp hyx))

end HoXiPosetPNat

namespace HoXiPoset

/-- Explicit order isomorphism between `Papers.arxiv_1607_03286.HoXiPoset` and
`Papers.arxiv_1607_03286.HoXiPosetPNat`. -/
def pnatOrderIso : HoXiPoset ≃o HoXiPosetPNat where
  toEquiv := HoXiPosetPNat.shiftEquiv
  map_rel_iff' := HoXiPosetPNat.leRel_shift_iff _ _

@[simp] theorem pnatOrderIso_apply (x : HoXiPoset) :
    pnatOrderIso x = ⟨x.comp.succPNat, x.word.map Nat.succPNat⟩ := rfl
@[simp] theorem pnatOrderIso_symm_apply (y : HoXiPosetPNat) :
    pnatOrderIso.symm y = ⟨y.comp.natPred, y.word.map PNat.natPred⟩ := rfl

/-- Every nonempty chain in `Papers.arxiv_1607_03286.HoXiPoset` with no greatest element contains a
cofinal subchain `(m, n :: s)_{n ∈ N}` for fixed `m : ℕ`, `s : List ℕ`, and `N : Set ℕ` infinite. -/
theorem exists_cofinal_of_isChain {C : Set HoXiPoset} (hCne : C.Nonempty)
    (hCchain : IsChain (· ≤ ·) C) (hCnoTop : ¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) :
    ∃ (m : ℕ) (s : List ℕ) (N : Set ℕ), N.Infinite ∧
      (fun n ↦ HoXiPoset.mk m (n :: s)) '' N ⊆ C ∧
      ∀ y ∈ C, ∃ n ∈ N, y ≤ HoXiPoset.mk m (n :: s) := by
  obtain ⟨x₀, _, N, _, hNinf, hsub, hcof⟩ := exists_cofinal_of_isChain_gen HoXiPoset.word
    (fun x n ↦ ⟨x.comp, n :: x.word.tail⟩) (fun h ↦ ltRel_len_le h)
    (fun h hlen ↦ by
      rcases lt1_of_ltRel_len_eq h hlen with ⟨m, a, b, s, hx, hy, hab⟩
      exact ⟨a, b, by simp [hx], hy.trans (HoXiPoset.ext (by simp [hx]) (by simp [hx])), hab⟩)
    (fun x n₁ n₂ hlt ↦ of_lt1 ⟨x.comp, n₁, n₂, x.word.tail, rfl, rfl, hlt⟩)
    hCne hCchain hCnoTop
  exact ⟨x₀.comp, x₀.word.tail, N, hNinf, hsub, hcof⟩

/-- Every strictly increasing sequence `c : ℕ → Papers.arxiv_1607_03286.HoXiPoset` contains a
cofinal subchain `(m, n :: s)_{n ∈ N}`. -/
theorem exists_cofinal_of_strictMono {c : ℕ → HoXiPoset} (hc : StrictMono c) :
    ∃ (m : ℕ) (s : List ℕ) (N : Set ℕ), N.Infinite ∧
      (fun n ↦ HoXiPoset.mk m (n :: s)) '' N ⊆ Set.range c ∧
      ∀ i : ℕ, ∃ n ∈ N, c i ≤ HoXiPoset.mk m (n :: s) := by
  have hnoTop : ¬ ∃ x ∈ Set.range c, ∀ y ∈ Set.range c, y ≤ x := by
    rintro ⟨_, ⟨k, rfl⟩, hk⟩; exact (hc (Nat.lt_succ_self k)).not_ge (hk (c (k + 1)) ⟨k + 1, rfl⟩)
  obtain ⟨m, s, N, hNinf, hsub, hcof⟩ :=
    exists_cofinal_of_isChain (Set.range_nonempty c) hc.monotone.isChain_range hnoTop
  exact ⟨m, s, N, hNinf, hsub, fun i ↦ hcof (c i) ⟨i, rfl⟩⟩

private lemma drop_head_lt2 {m n : ℕ} {s : List ℕ} {y : HoXiPoset}
    (h : lt2 ⟨m, n :: s⟩ y) : HoXiPoset.mk m s ≤ y := by
  rw [lt2_iff] at h; rcases h with ⟨t, ht, hc, hw⟩
  have hm : m = y.comp := hc
  rcases List.exists_cons_of_ne_nil ht with ⟨_, t', rfl⟩
  have hs : s = t' ++ y.word := (List.cons.inj hw).2
  by_cases ht' : t' = []
  · subst ht'; exact (HoXiPoset.ext hm (by simpa using hs)).le
  · exact (of_lt2 (lt2_iff.mpr ⟨t', ht', hm, hs⟩)).le

private lemma drop_head_lt3 {m n : ℕ} {s : List ℕ} {y : HoXiPoset}
    (hn : y.comp < n) (h : lt3 ⟨m, n :: s⟩ y) : HoXiPoset.mk m s ≤ y := by
  rw [lt3_iff] at h; rcases h with ⟨t, ht, hw, hm⟩
  rcases List.exists_cons_of_ne_nil ht with ⟨_, t', rfl⟩
  obtain ⟨rfl, hs⟩ := List.cons.inj hw
  rw [wordMin_le_iff] at hm; rcases hm with ⟨c, hc, hcy⟩
  rcases List.mem_cons.mp hc with rfl | hc'
  · omega
  · have ht' : t' ≠ [] := List.ne_nil_of_mem hc'
    exact (of_lt3 (lt3_iff.mpr ⟨t', ht', hs, (wordMin_le_iff ht').mpr ⟨c, hc', hcy⟩⟩)).le

private lemma drop_head_lt3_exists {m n : ℕ} {s : List ℕ} {y : HoXiPoset}
    (h : lt3 ⟨m, n :: s⟩ y) : ∃ k : ℕ, HoXiPoset.mk m s ≤ ⟨k, y.word⟩ := by
  rw [lt3_iff] at h; rcases h with ⟨t, ht, hw, _⟩
  rcases List.exists_cons_of_ne_nil ht with ⟨_, t', rfl⟩
  have hs : s = t' ++ y.word := (List.cons.inj hw).2
  by_cases ht' : t' = []
  · subst ht'
    exact ⟨m, (show HoXiPoset.mk m s = ⟨m, y.word⟩ from HoXiPoset.ext rfl (by simp [hs])).le⟩
  · exact ⟨wordMin t' ht', (of_lt3 (lt3_iff.mpr ⟨t', ht', hs, le_rfl⟩)).le⟩

/-- For any `m : ℕ`, `s : List ℕ`, and infinite `N : Set ℕ`, the supremum of `(m, n :: s)_{n ∈ N}`
in `Papers.arxiv_1607_03286.HoXiPoset` is `(m, s)`. -/
theorem isLUB_image_cons_of_infinite (m : ℕ) (s : List ℕ) {N : Set ℕ} (hN : N.Infinite) :
    IsLUB ((fun n ↦ HoXiPoset.mk m (n :: s)) '' N) (HoXiPoset.mk m s) := by
  refine ⟨fun _ ⟨n, _, heq⟩ ↦ heq ▸ (of_lt2 ⟨m, [n], s, List.cons_ne_nil _ _, rfl, rfl⟩).le,
    fun ⟨m', s'⟩ hb ↦ ?_⟩
  obtain ⟨n, hnN, hnK⟩ := exists_mem_gt_of_infinite hN (max m' (s'.head?.getD 0))
  have hmn : m' < n := (le_max_left _ _).trans_lt hnK
  rcases hb ⟨n, hnN, rfl⟩ with heq | hlt
  · have hw : s' = n :: s := (congrArg HoXiPoset.word heq).symm
    rw [hw] at hnK; simp only [List.head?_cons, Option.getD_some, max_lt_iff] at hnK; omega
  · rcases hlt with (((h | h) | h) | ⟨y, h₂, h₁⟩) | ⟨y, h₃, h₁⟩
    · rcases lt1_iff.mp h with ⟨_, k₂, _, _, hxw, hs', _⟩
      obtain ⟨rfl, _⟩ := List.cons.inj hxw
      have hw : s' = k₂ :: _ := hs'
      rw [hw] at hnK; simp only [List.head?_cons, Option.getD_some, max_lt_iff] at hnK; omega
    · exact drop_head_lt2 h
    · exact drop_head_lt3 hmn h
    · exact (drop_head_lt2 h₂).trans (of_lt1 h₁).le
    · obtain ⟨_, _, _, hyc, _⟩ := lt1_iff.mp h₁
      exact (drop_head_lt3 (hyc ▸ hmn) h₃).trans (of_lt1 h₁).le

private lemma chain_cons_of_infinite (m : ℕ) (s : List ℕ) (N : Set ℕ) :
    IsChain (· ≤ ·) ((fun n ↦ HoXiPoset.mk m (n :: s)) '' N) := by
  rintro _ ⟨n₁, _, rfl⟩ _ ⟨n₂, _, rfl⟩ _
  rcases le_total n₁ n₂ with hle | hle
  · rcases hle.eq_or_lt with rfl | hlt
    · exact Or.inl le_rfl
    · exact Or.inl (of_lt1 ⟨m, n₁, n₂, s, rfl, rfl, hlt⟩).le
  · rcases hle.eq_or_lt with rfl | hlt
    · exact Or.inr le_rfl
    · exact Or.inr (of_lt1 ⟨m, n₂, n₁, s, rfl, rfl, hlt⟩).le

private lemma exists_cofinal_idx {C : Set HoXiPoset} (hCne : C.Nonempty)
    (hCch : IsChain (· ≤ ·) C) (hnt : ¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) :
    ∃ i : Σ (_ : ℕ) (_ : List ℕ), {N : Set ℕ // N.Infinite},
      (fun n ↦ HoXiPoset.mk i.1 (n :: i.2.1)) '' i.2.2.1 ⊆ C ∧
      ∀ y ∈ C, ∃ z ∈ (fun n ↦ HoXiPoset.mk i.1 (n :: i.2.1)) '' i.2.2.1, y ≤ z := by
  obtain ⟨m, s, N, hNinf, hsub, hcof⟩ := exists_cofinal_of_isChain hCne hCch hnt
  exact ⟨⟨m, s, ⟨N, hNinf⟩⟩, hsub,
    fun y hy ↦ let ⟨n, hn, hyn⟩ := hcof y hy; ⟨_, ⟨n, hn, rfl⟩, hyn⟩⟩

/-- Chain-completeness instance for `Papers.arxiv_1607_03286.HoXiPoset`. -/
instance instIsChainComplete : IsChainComplete HoXiPoset :=
  isChainComplete_of_cofinal
    (fun i : Σ (_ : ℕ) (_ : List ℕ), {N : Set ℕ // N.Infinite} ↦
      (fun n ↦ HoXiPoset.mk i.1 (n :: i.2.1)) '' i.2.2.1)
    (fun i ↦ HoXiPoset.mk i.1 i.2.1) (fun i ↦ isLUB_image_cons_of_infinite i.1 i.2.1 i.2.2.2)
    (fun _ hne hch hnt ↦ exists_cofinal_idx hne hch hnt)

/-- Directed-completeness (dcpo) instance for `Papers.arxiv_1607_03286.HoXiPoset`. -/
instance instIsDirectedComplete : IsDirectedComplete HoXiPoset :=
  isDirectedComplete_of_isChainComplete

/-- Characterization of Scott-closed subsets of `Topology.WithScott
Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem isClosed_iff {A : Set (Topology.WithScott HoXiPoset)} :
    IsClosed A ↔ IsLowerSet A ∧ ∀ (m : ℕ) (s : List ℕ) (N : Set ℕ), N.Infinite →
      (∀ n ∈ N, Topology.WithScott.toScott ⟨m, n :: s⟩ ∈ A) →
      Topology.WithScott.toScott ⟨m, s⟩ ∈ A := by
  rw [isClosed_withScott_iff_of_cofinal
    (fun i : Σ (_ : ℕ) (_ : List ℕ), {N : Set ℕ // N.Infinite} ↦
      (fun n ↦ HoXiPoset.mk i.1 (n :: i.2.1)) '' i.2.2.1)
    (fun i ↦ HoXiPoset.mk i.1 i.2.1) (fun i ↦ i.2.2.2.nonempty.image _)
    (fun i ↦ chain_cons_of_infinite i.1 i.2.1 i.2.2.1)
    (fun i ↦ isLUB_image_cons_of_infinite i.1 i.2.1 i.2.2.2)
    (fun _ hne hch hnt ↦ exists_cofinal_idx hne hch hnt)]
  exact and_congr_right fun _ ↦
    ⟨fun h m s N hNinf hNA ↦ h ⟨m, s, ⟨N, hNinf⟩⟩ fun _ ⟨n, hn, heq⟩ ↦ heq ▸ hNA n hn,
     fun h i hxA ↦ h i.1 i.2.1 i.2.2.1 i.2.2.2 fun n hn ↦ hxA _ ⟨n, hn, rfl⟩⟩

/-- The level `{x : Papers.arxiv_1607_03286.HoXiPoset | x.word = s}` of $\mathcal{H}$ at word `s`.
-/
def level (s : List ℕ) : Set HoXiPoset := {x | x.word = s}

@[simp, grind =]
theorem mem_level_iff {s : List ℕ} {x : HoXiPoset} : x ∈ level s ↔ x.word = s := Iff.rfl

/-- **Principle $(\ddagger)$**: if a Scott-closed subset `A` of `Topology.WithScott HoXiPoset`
contains infinitely many elements of level `s`, then `A` contains the entire level `s`. -/
theorem level_subset_of_isClosed_of_infinite {A : Set (Topology.WithScott HoXiPoset)}
    (hA : IsClosed A) {s : List ℕ}
    (hinf : {m : ℕ | Topology.WithScott.toScott ⟨m, s⟩ ∈ A}.Infinite) :
    Topology.WithScott.ofScott ⁻¹' level s ⊆ A := by
  rw [isClosed_iff] at hA; intro x hx
  let m := (WithScott.ofScott x).comp
  have hxeq : x = WithScott.toScott ⟨m, s⟩ := WithScott.ofScott.injective (HoXiPoset.ext rfl hx)
  rw [hxeq]
  refine hA.2 m s {n : ℕ | WithScott.toScott ⟨n, s⟩ ∈ A} hinf fun n hnA ↦ ?_
  have hlt3 : lt3 ⟨m, n :: s⟩ ⟨n, s⟩ := ⟨m, n, [n], s, List.cons_ne_nil _ _, rfl, rfl,
    (wordMin_le_iff _).mpr ⟨n, List.mem_cons_self, le_rfl⟩⟩
  exact hA.1 (of_lt3 hlt3).le hnA

/-- Every level `{x : Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset | (WithScott.ofScott
x).word = s}`, equipped with the subspace topology, is homeomorphic to `ℕ` with the cofinite
topology. -/
def levelHomeomorphCofinite (s : List ℕ) :
    {x : Topology.WithScott HoXiPoset | (Topology.WithScott.ofScott x).word = s} ≃ₜ
      CofiniteTopology ℕ where
  toFun x := CofiniteTopology.of (WithScott.ofScott x.1).comp
  invFun n := ⟨WithScott.toScott ⟨CofiniteTopology.of.symm n, s⟩, rfl⟩
  left_inv x := Subtype.ext (WithScott.ofScott.injective (HoXiPoset.ext rfl x.2.symm))
  right_inv _ := by simp
  continuous_toFun := by
    rw [continuous_iff_isClosed]; intro F hF
    rcases CofiniteTopology.isClosed_iff.mp hF with rfl | hFfin
    · simp
    · let A : Set (WithScott HoXiPoset) :=
        ⋃ n ∈ F, Set.Iic (WithScott.toScott ⟨CofiniteTopology.of.symm n, s⟩)
      have hAcl : IsClosed A := hFfin.isClosed_biUnion fun _ _ ↦ isClosed_Iic
      have hpre : (fun x : {x : WithScott HoXiPoset | (WithScott.ofScott x).word = s} ↦
          CofiniteTopology.of (WithScott.ofScott x.1).comp) ⁻¹' F = Subtype.val ⁻¹' A := by
        ext ⟨x, hx⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Iic, exists_prop, A]
        constructor
        · intro hmem
          have hxeq : x = WithScott.toScott ⟨(WithScott.ofScott x).comp, s⟩ :=
            WithScott.ofScott.injective (HoXiPoset.ext rfl hx)
          exact ⟨CofiniteTopology.of (WithScott.ofScott x).comp, hmem, hxeq.le⟩
        · rintro ⟨n, hnF, hle⟩
          have heq : WithScott.ofScott x = ⟨CofiniteTopology.of.symm n, s⟩ := by
            rcases hle with heq | hlt; · exact heq
            have hlen : s.length = (WithScott.ofScott x).word.length := congrArg List.length hx.symm
            rcases lt1_of_ltRel_len_eq hlt hlen with ⟨_, a, b, u, h1, h2, hltab⟩
            have hcons : a :: u = b :: u :=
              (congrArg HoXiPoset.word h1).symm.trans (hx.trans (congrArg HoXiPoset.word h2))
            exact absurd (List.cons.inj hcons).1 hltab.ne
          have hc : (WithScott.ofScott x).comp = CofiniteTopology.of.symm n :=
            congrArg HoXiPoset.comp heq
          simpa [hc] using hnF
      rw [hpre]; exact hAcl.preimage continuous_subtype_val
  continuous_invFun := by
    rw [continuous_iff_isClosed]; intro F hF
    rw [isClosed_induced_iff] at hF; obtain ⟨A, hAcl, rfl⟩ := hF
    rw [CofiniteTopology.isClosed_iff]
    let M : Set ℕ := {m : ℕ | WithScott.toScott ⟨m, s⟩ ∈ A}
    by_cases hMinf : M.Infinite
    · left; ext n
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact @level_subset_of_isClosed_of_infinite A hAcl s hMinf
        (WithScott.toScott ⟨CofiniteTopology.of.symm n, s⟩) rfl
    · right; rw [Set.not_infinite] at hMinf
      have himg : (fun n : CofiniteTopology ℕ ↦
          (⟨WithScott.toScott ⟨CofiniteTopology.of.symm n, s⟩, rfl⟩ :
            {x : WithScott HoXiPoset | (WithScott.ofScott x).word = s})) ⁻¹'
          (Subtype.val ⁻¹' A) = CofiniteTopology.of '' M := by ext n; simp [M]
      rw [himg]; exact hMinf.image _

@[simp]
theorem levelHomeomorphCofinite_apply (s : List ℕ)
    (x : {x : Topology.WithScott HoXiPoset | (Topology.WithScott.ofScott x).word = s}) :
    levelHomeomorphCofinite s x = CofiniteTopology.of (Topology.WithScott.ofScott x.1).comp := rfl

@[simp]
theorem levelHomeomorphCofinite_symm_apply (s : List ℕ) (n : CofiniteTopology ℕ) :
    (levelHomeomorphCofinite s).symm n =
      ⟨Topology.WithScott.toScott ⟨CofiniteTopology.of.symm n, s⟩, rfl⟩ := rfl

/-- Downset of level `s` in `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`. -/
def levelDownset (s : List ℕ) : Set (Topology.WithScott HoXiPoset) :=
  {x | ∃ m : ℕ, Topology.WithScott.ofScott x ≤ ⟨m, s⟩}

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.levelDownset`. -/
theorem levelDownset_def (s : List ℕ) :
    levelDownset s = {x | ∃ m : ℕ, Topology.WithScott.ofScott x ≤ ⟨m, s⟩} := rfl

@[simp, grind =]
theorem mem_levelDownset_iff {s : List ℕ} {x : Topology.WithScott HoXiPoset} :
    x ∈ levelDownset s ↔ ∃ m : ℕ, Topology.WithScott.ofScott x ≤ ⟨m, s⟩ := Iff.rfl

/-- Every `Papers.arxiv_1607_03286.HoXiPoset.levelDownset s` is a lower set. -/
theorem isLowerSet_levelDownset (s : List ℕ) : IsLowerSet (levelDownset s) :=
  fun _ _ hyx ⟨m, hxm⟩ ↦ ⟨m, le_trans hyx hxm⟩

/-- The Scott closure of a singleton `{x}` in `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`
is closed. -/
theorem isClosed_closure_singleton (x : Topology.WithScott HoXiPoset) :
    IsClosed (closure ({x} : Set (Topology.WithScott HoXiPoset))) := isClosed_closure

/-- The Scott closure of a singleton `{x}` in `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`
is irreducible. -/
theorem isIrreducible_closure_singleton (x : Topology.WithScott HoXiPoset) :
    IsIrreducible (closure ({x} : Set (Topology.WithScott HoXiPoset))) :=
  isIrreducible_singleton.closure

/-- Every principal lower set `Set.Iic x` in `Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`
is irreducible. -/
theorem isIrreducible_Iic (x : Topology.WithScott HoXiPoset) : IsIrreducible (Set.Iic x) := by
  rw [← IsScott.closure_singleton]
  exact isIrreducible_closure_singleton x

/-- Every `Papers.arxiv_1607_03286.HoXiPoset.levelDownset s` is Scott-closed in
`Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem isClosed_levelDownset (s : List ℕ) : IsClosed (levelDownset s) := by
  rw [isClosed_iff]
  refine ⟨isLowerSet_levelDownset s, fun m u N hNinf hNA ↦ ?_⟩
  obtain ⟨n, hnN, hnK⟩ := exists_mem_gt_of_infinite hNinf (s.head?.getD 0)
  obtain ⟨m', hle⟩ := hNA n hnN
  rcases hle with heq | hlt
  · have hw : s = n :: u := (congrArg HoXiPoset.word heq).symm
    rw [hw] at hnK; simp only [List.head?_cons, Option.getD_some] at hnK; omega
  · rcases hlt with (((h | h) | h) | ⟨y, h₂, h₁⟩) | ⟨y, h₃, h₁⟩
    · rcases lt1_iff.mp h with ⟨_, k₂, _, _, hxw, hs', hnk⟩
      obtain ⟨rfl, _⟩ := List.cons.inj hxw
      have hw : s = k₂ :: _ := hs'
      rw [hw] at hnK; simp only [List.head?_cons, Option.getD_some] at hnK; omega
    · exact ⟨m', drop_head_lt2 h⟩
    · exact drop_head_lt3_exists h
    · exact ⟨m', (drop_head_lt2 h₂).trans (of_lt1 h₁).le⟩
    · obtain ⟨k, hmk⟩ := drop_head_lt3_exists h₃
      rcases lt1_iff.mp h₁ with ⟨a, b, v, _, hyw, hsw, hab⟩
      have hsw' : s = b :: v := hsw
      have h1 : lt1 ⟨k, y.word⟩ ⟨k, s⟩ := lt1_iff.mpr ⟨a, b, v, rfl, hyw, hsw', hab⟩
      exact ⟨k, hmk.trans (of_lt1 h1).le⟩

/-- Every `Papers.arxiv_1607_03286.HoXiPoset.levelDownset s` is irreducible in
`Topology.WithScott Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem isIrreducible_levelDownset (s : List ℕ) : IsIrreducible (levelDownset s) := by
  refine ⟨⟨WithScott.toScott ⟨0, s⟩, 0, le_rfl⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun B C hB hC hcov ↦ ?_⟩
  have hU :
      {m : ℕ | WithScott.toScott ⟨m, s⟩ ∈ B} ∪ {m : ℕ | WithScott.toScott ⟨m, s⟩ ∈ C} = univ := by
    ext m; simpa using hcov (⟨m, le_rfl⟩ : WithScott.toScott ⟨m, s⟩ ∈ levelDownset s)
  have hinf : {m : ℕ | WithScott.toScott ⟨m, s⟩ ∈ B}.Infinite ∨
      {m : ℕ | WithScott.toScott ⟨m, s⟩ ∈ C}.Infinite := by
    by_contra! hfin; exact Set.infinite_univ (hU ▸ hfin.1.union hfin.2)
  rcases hinf with hBinf | hCinf
  · left; exact fun x ⟨m, hxm⟩ ↦ (IsScott.isLowerSet_of_isClosed hB) hxm
      (@level_subset_of_isClosed_of_infinite B hB s hBinf (WithScott.toScott ⟨m, s⟩) rfl)
  · right; exact fun x ⟨m, hxm⟩ ↦ (IsScott.isLowerSet_of_isClosed hC) hxm
      (@level_subset_of_isClosed_of_infinite C hC s hCinf (WithScott.toScott ⟨m, s⟩) rfl)

/-- The downset of the root level `[]` is all of `Topology.WithScott
Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem levelDownset_nil : levelDownset [] = Set.univ := by
  ext x; simp only [mem_levelDownset_iff, Set.mem_univ, iff_true]
  rcases hx : WithScott.ofScott x with ⟨m, w⟩
  refine ⟨m, ?_⟩
  by_cases hw : w = []
  · subst hw; exact le_rfl
  · exact (of_lt2 ⟨m, w, [], hw, by simp, rfl⟩).le

/-- Every `levelDownset (m :: s)` is contained in `Set.Iic (WithScott.toScott ⟨m, s⟩)`. -/
theorem levelDownset_cons_subset (m : ℕ) (s : List ℕ) :
    levelDownset (m :: s) ⊆ Set.Iic (Topology.WithScott.toScott ⟨m, s⟩) := by
  rintro x ⟨m', hxm'⟩
  have hlt3 : lt3 ⟨m', m :: s⟩ ⟨m, s⟩ := ⟨m', m, [m], s, List.cons_ne_nil _ _, rfl, rfl,
    (wordMin_le_iff _).mpr ⟨m, List.mem_cons_self, le_rfl⟩⟩
  exact le_trans hxm' (of_lt3 hlt3).le

/-- `closure (⋃ n : ℕ, levelDownset (n :: s)) = levelDownset s`. -/
theorem closure_iUnion_levelDownset_cons (s : List ℕ) :
    closure (⋃ n : ℕ, levelDownset (n :: s)) = levelDownset s := by
  refine Subset.antisymm ((isClosed_levelDownset s).closure_subset_iff.mpr
    (iUnion_subset fun n _ hx ↦ ⟨n, levelDownset_cons_subset n s hx⟩)) ?_
  rintro x ⟨m, hxm⟩
  have hlow : IsLowerSet (closure (⋃ n : ℕ, levelDownset (n :: s))) :=
    IsScott.isLowerSet_of_isClosed isClosed_closure
  refine hlow hxm ((isClosed_iff.mp isClosed_closure).2 m s univ Set.infinite_univ fun n _ ↦ ?_)
  exact subset_closure (mem_iUnion.mpr ⟨n, m, le_rfl⟩)

end HoXiPoset

/-- Carrier $\mathbb{N}^*$ of the level tree $\mathcal{T}$. -/
@[ext]
structure HoXiTree where
  /-- Word in $\mathbb{N}^*$. -/
  word : List ℕ
deriving DecidableEq

namespace HoXiTree

/-- `Papers.arxiv_1607_03286.HoXiTree` is countable. -/
instance instCountable : Countable HoXiTree :=
  Countable.of_equiv (List ℕ) ⟨fun w ↦ ⟨w⟩, fun x ↦ x.word, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Papers.arxiv_1607_03286.HoXiTree` is nontrivial. -/
instance instNontrivial : Nontrivial HoXiTree := ⟨⟨⟨[]⟩, ⟨[0]⟩, by simp⟩⟩

/-- Default inhabitant `⟨[]⟩` of `Papers.arxiv_1607_03286.HoXiTree`. -/
instance instInhabited : Inhabited HoXiTree := ⟨⟨[]⟩⟩

/-- First generating relation on $\mathcal{T}$: `n :: s ⊏_1 n' :: s` if `n < n'`. -/
def sless1 (x y : HoXiTree) : Prop := ∃ n n' s, x = ⟨n :: s⟩ ∧ y = ⟨n' :: s⟩ ∧ n < n'
/-- Second generating relation on $\mathcal{T}$: `t ++ s ⊏_2 s` if `t ≠ []`. -/
def sless2 (x y : HoXiTree) : Prop := ∃ t s, t ≠ [] ∧ x = ⟨t ++ s⟩ ∧ y = ⟨s⟩

theorem sless1_iff {x y : HoXiTree} :
    sless1 x y ↔ ∃ n n' s, x.word = n :: s ∧ y.word = n' :: s ∧ n < n' :=
  ⟨fun ⟨n, n', s, hx, hy, h⟩ ↦ ⟨n, n', s, by simp [hx], by simp [hy], h⟩,
   fun ⟨n, n', s, hx, hy, h⟩ ↦ ⟨n, n', s, HoXiTree.ext hx, HoXiTree.ext hy, h⟩⟩

theorem sless2_iff {x y : HoXiTree} : sless2 x y ↔ ∃ t : List ℕ, t ≠ [] ∧ x.word = t ++ y.word :=
  ⟨fun ⟨t, _, ht, hx, hy⟩ ↦ ⟨t, ht, by simp [hx, hy]⟩,
   fun ⟨t, ht, hw⟩ ↦ ⟨t, y.word, ht, HoXiTree.ext hw, rfl⟩⟩

private lemma sless1_len {x y : HoXiTree} (h : sless1 x y) : y.word.length = x.word.length := by
  rcases h with ⟨_, _, _, rfl, rfl, _⟩; rfl
private lemma sless2_len {x y : HoXiTree} (h : sless2 x y) : y.word.length < x.word.length := by
  rcases h with ⟨t, _, ht, rfl, rfl⟩; simpa [List.length_append] using List.length_pos_iff.mpr ht

private lemma sless1_irrefl (x : HoXiTree) : ¬ sless1 x x := by
  rw [sless1_iff]; rintro ⟨n, _, _, hx, hy, h⟩
  obtain ⟨rfl, _⟩ := List.cons.inj (hx.symm.trans hy); exact Nat.lt_irrefl n h

private lemma sless1_trans {x y z : HoXiTree} (h₁ : sless1 x y) (h₂ : sless1 y z) : sless1 x z := by
  rw [sless1_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨n₁, _, s₁, hx, hy₁, h₁⟩; rcases h₂ with ⟨_, n₂', _, hy₂, hz, h₂⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj (hy₁.symm.trans hy₂); exact ⟨n₁, n₂', s₁, hx, hz, h₁.trans h₂⟩

private lemma sless2_trans {x y z : HoXiTree} (h₁ : sless2 x y) (h₂ : sless2 y z) : sless2 x z := by
  rw [sless2_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨t₁, ht₁, hw₁⟩; rcases h₂ with ⟨t₂, ht₂, hw₂⟩
  exact ⟨t₁ ++ t₂, List.append_ne_nil_of_left_ne_nil ht₁ t₂, by rw [hw₁, hw₂, List.append_assoc]⟩

private lemma comp_sless1_sless2_le : Relation.Comp sless1 sless2 ≤ sless2 := by
  rintro x z ⟨y, h₁, h₂⟩; rw [sless1_iff] at h₁; rw [sless2_iff] at h₂ ⊢
  rcases h₁ with ⟨n, _, _, hx, hy, _⟩; rcases h₂ with ⟨t, ht, hyw⟩
  rcases List.exists_cons_of_ne_nil ht with ⟨_, t', rfl⟩
  obtain ⟨_, hs⟩ := List.cons.inj (by simpa using hy.symm.trans hyw)
  exact ⟨n :: t', List.cons_ne_nil _ _, by rw [hx, hs, List.cons_append]⟩

/-- Strict order relation `⊏` on $\mathcal{T}$: `sless1 ⊔ sless2 ⊔ (sless2 ; sless1)`. -/
def sless : HoXiTree → HoXiTree → Prop := sless1 ⊔ sless2 ⊔ Relation.Comp sless2 sless1

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiTree.sless`. -/
theorem sless_def : sless = (sless1 ⊔ sless2 ⊔ Relation.Comp sless2 sless1) := rfl

private lemma sless_len_le {x y : HoXiTree} (h : sless x y) : y.word.length ≤ x.word.length := by
  rcases h with (h | h) | ⟨_, h₁, h₂⟩
  exacts [(sless1_len h).le, (sless2_len h).le, ((sless1_len h₂).trans_lt (sless2_len h₁)).le]

private lemma sless1_of_sless_len_eq {x y : HoXiTree} (h : sless x y)
    (hlen : y.word.length = x.word.length) : sless1 x y := by
  rcases h with (h | h) | ⟨_, h₁, h₂⟩
  · exact h
  · exact absurd hlen (sless2_len h).ne
  · exact absurd hlen ((sless1_len h₂).trans_lt (sless2_len h₁)).ne

/-- `Papers.arxiv_1607_03286.HoXiTree.sless` is irreflexive. -/
theorem sless_irrefl (x : HoXiTree) : ¬ sless x x :=
  fun h ↦ sless1_irrefl x (sless1_of_sless_len_eq h rfl)

private lemma sless1_comp_sless_le : Relation.Comp sless1 sless ≤ sless := by
  simp only [sless_def, comp_sup]
  refine sup_le (sup_le ?_ ?_) ?_
  · exact le_trans (fun _ _ ⟨_, h₁, h₂⟩ ↦ sless1_trans h₁ h₂) (le_sup_left.trans le_sup_left)
  · exact comp_sless1_sless2_le.trans (le_sup_right.trans le_sup_left)
  · rw [← Relation.comp_assoc]; exact (comp_mono comp_sless1_sless2_le le_rfl).trans le_sup_right

private lemma sless2_comp_sless_le : Relation.Comp sless2 sless ≤ sless := by
  simp only [sless_def, comp_sup]
  refine sup_le (sup_le le_sup_right ?_) ?_
  · exact le_trans (fun _ _ ⟨_, h₁, h₂⟩ ↦ sless2_trans h₁ h₂) (le_sup_right.trans le_sup_left)
  · rw [← Relation.comp_assoc]
    exact (comp_mono (fun _ _ ⟨_, h₁, h₂⟩ ↦ sless2_trans h₁ h₂) le_rfl).trans le_sup_right

/-- `Papers.arxiv_1607_03286.HoXiTree.sless` is transitive. -/
theorem sless_trans {x y z : HoXiTree} (hxy : sless x y) (hyz : sless y z) : sless x z := by
  have hcomp : Relation.Comp sless sless ≤ sless := by
    conv_lhs => rw [sless_def]
    simp only [sup_comp]
    refine sup_le (sup_le sless1_comp_sless_le sless2_comp_sless_le) ?_
    rw [Relation.comp_assoc]
    exact (comp_mono le_rfl sless1_comp_sless_le).trans sless2_comp_sless_le
  exact hcomp x z ⟨y, hxy, hyz⟩

/-- Reflexive closure of `Papers.arxiv_1607_03286.HoXiTree.sless`. -/
def sleRel (x y : HoXiTree) : Prop := x = y ∨ sless x y

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiTree.sleRel`. -/
theorem sleRel_def (x y : HoXiTree) : sleRel x y = (x = y ∨ sless x y) := rfl

/-- Partial-order instance on `Papers.arxiv_1607_03286.HoXiTree`. -/
instance instPartialOrder : PartialOrder HoXiTree where
  le := sleRel
  lt := sless
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy; · exact hyz
    rcases hyz with rfl | hyz; · exact Or.inr hxy
    exact Or.inr (sless_trans hxy hyz)
  lt_iff_le_not_ge a b := ⟨fun hab ↦ ⟨Or.inr hab, fun h ↦ by
      rcases h with heq | hba
      · subst heq; exact sless_irrefl b hab
      · exact sless_irrefl a (sless_trans hab hba)⟩,
    fun ⟨hab, hnot⟩ ↦ by
      rcases hab with rfl | hab
      · exact absurd (Or.inl rfl) hnot
      · exact hab⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab; · rfl
    rcases hba with rfl | hba; · rfl
    exact absurd (sless_trans hab hba) (sless_irrefl a)

private lemma of_sless1 {x y : HoXiTree} (h : sless1 x y) : x < y := Or.inl (Or.inl h)
private lemma of_sless2 {x y : HoXiTree} (h : sless2 x y) : x < y := Or.inl (Or.inr h)

/-- Top element `⟨[]⟩` of `Papers.arxiv_1607_03286.HoXiTree`. -/
instance instOrderTop : OrderTop HoXiTree where
  top := ⟨[]⟩
  le_top x := by
    by_cases hw : x.word = []
    · exact (HoXiTree.ext hw).le
    · exact (of_sless2 (sless2_iff.mpr ⟨x.word, hw, by simp⟩)).le

private lemma sless_dichotomy {s s' : HoXiTree} (h : s < s') :
    (∃ t, t ≠ [] ∧ s.word = t ++ s'.word) ∨
      (∃ p n n' u, s.word = p ++ n :: u ∧ s'.word = n' :: u ∧ n < n') := by
  rcases h with (h₁ | h₂) | ⟨_, h₂, h₁⟩
  · rcases sless1_iff.mp h₁ with ⟨n, n', u, hw, hw', hlt⟩; exact Or.inr ⟨[], n, n', u, hw, hw', hlt⟩
  · rcases sless2_iff.mp h₂ with ⟨t, ht, hw⟩; exact Or.inl ⟨t, ht, hw⟩
  · rcases sless2_iff.mp h₂ with ⟨p, _, hw⟩
    rcases sless1_iff.mp h₁ with ⟨n, n', u, hyw, hw', hlt⟩
    rw [hyw] at hw; exact Or.inr ⟨p, n, n', u, hw, hw', hlt⟩

private lemma suffix_split {l₁ r₁ l₂ r₂ : List ℕ} (heq : l₁ ++ r₁ = l₂ ++ r₂)
    (hlen : r₂.length ≤ r₁.length) : ∃ q : List ℕ, r₁ = q ++ r₂ := by
  rcases List.append_eq_append_iff.mp heq with ⟨q, _, hr₁⟩ | ⟨q, _, hr₂⟩
  · exact ⟨q, hr₁⟩
  · have hlen' : r₂.length = q.length + r₁.length := by
      simpa [List.length_append] using congrArg List.length hr₂
    have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hq; exact ⟨[], by simpa using hr₂.symm⟩

private lemma Ici_total_aux {s s' s'' : HoXiTree} (hs' : s < s') (hs'' : s < s'')
    (hlen : s''.word.length ≤ s'.word.length) : s' ≤ s'' ∨ s'' ≤ s' := by
  rcases sless_dichotomy hs' with ⟨_, _, hw₁⟩ | ⟨_, n₁, n₁', u₁, hw₁, hs'w, hn₁⟩
  · rcases sless_dichotomy hs'' with ⟨_, _, hw₂⟩ | ⟨_, n₂, n₂', u₂, hw₂, hs''w, hn₂⟩
    · obtain ⟨q, hq⟩ := suffix_split (hw₁.symm.trans hw₂) hlen
      by_cases hq0 : q = []
      · subst hq0; exact Or.inl (HoXiTree.ext (by simpa using hq)).le
      · exact Or.inl (of_sless2 (sless2_iff.mpr ⟨q, hq0, hq⟩)).le
    · obtain ⟨q, hq⟩ := suffix_split (hw₁.symm.trans hw₂) (by simpa [hs''w] using hlen)
      by_cases hq0 : q = []
      · subst hq0
        exact Or.inl (of_sless1 (sless1_iff.mpr ⟨n₂, n₂', u₂, by simpa using hq, hs''w, hn₂⟩)).le
      · exact Or.inl (Or.inr (Or.inr ⟨⟨n₂ :: u₂⟩, sless2_iff.mpr ⟨q, hq0, hq⟩,
          sless1_iff.mpr ⟨n₂, n₂', u₂, rfl, hs''w, hn₂⟩⟩))
  · rcases sless_dichotomy hs'' with ⟨_, _, hw₂⟩ | ⟨_, n₂, n₂', u₂, hw₂, hs''w, hn₂⟩
    · obtain ⟨q, hq⟩ := suffix_split (hw₁.symm.trans hw₂) (by simpa [hs'w] using hlen)
      rcases q with _ | ⟨_, q'⟩
      · exact Or.inr
          (of_sless1 (sless1_iff.mpr ⟨n₁, n₁', u₁, by simpa using hq.symm, hs'w, hn₁⟩)).le
      · have hcons : u₁ = q' ++ s''.word := (List.cons.inj hq).2
        refine Or.inl (of_sless2 (sless2_iff.mpr ⟨n₁' :: q', List.cons_ne_nil _ _, ?_⟩)).le
        rw [hs'w, hcons]; rfl
    · obtain ⟨q, hq⟩ := suffix_split (hw₁.symm.trans hw₂) (by simpa [hs'w, hs''w] using hlen)
      rcases q with _ | ⟨_, q'⟩
      · obtain ⟨hn₁₂, hu₁₂⟩ := List.cons.inj (by simpa using hq); subst hn₁₂ hu₁₂
        rcases lt_trichotomy n₁' n₂' with hlt | rfl | hgt
        · exact Or.inl (of_sless1 (sless1_iff.mpr ⟨n₁', n₂', u₁, hs'w, hs''w, hlt⟩)).le
        · exact Or.inl (HoXiTree.ext (hs'w.trans hs''w.symm)).le
        · exact Or.inr (of_sless1 (sless1_iff.mpr ⟨n₂', n₁', u₁, hs''w, hs'w, hgt⟩)).le
      · have hcons : u₁ = q' ++ n₂ :: u₂ := (List.cons.inj hq).2
        refine Or.inl (Or.inr (Or.inr ⟨⟨n₂ :: u₂⟩, sless2_iff.mpr ⟨n₁' :: q', List.cons_ne_nil _ _,
          by rw [hs'w, hcons]; rfl⟩, sless1_iff.mpr ⟨n₂, n₂', u₂, rfl, hs''w, hn₂⟩⟩))

/-- For every `s : Papers.arxiv_1607_03286.HoXiTree`, the upper set `Set.Ici s` is linearly ordered.
-/
theorem isChain_Ici (s : HoXiTree) : IsChain (· ≤ ·) (Set.Ici s) := by
  intro s' hs' s'' hs'' _
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs') with rfl | hs'lt; · exact Or.inl hs''
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs'') with rfl | hs''lt; · exact Or.inr hs'
  rcases le_total s''.word.length s'.word.length with hlen | hlen
  · exact Ici_total_aux hs'lt hs''lt hlen
  · exact (Ici_total_aux hs''lt hs'lt hlen).symm

/-- Linear order on each principal upper set `Set.Ici s` in `Papers.arxiv_1607_03286.HoXiTree`. -/
noncomputable instance instLinearOrderIci (s : HoXiTree) : LinearOrder (Set.Ici s) := by
  classical
  exact Relation.linearOrderOfSymmGen fun a b ↦ (isChain_Ici s).total a.2 b.2

/-- `Papers.arxiv_1607_03286.HoXiTree` does not satisfy `WellFoundedGT` (it contains infinite
ascending chains). -/
theorem not_wellFoundedGT : ¬ WellFoundedGT HoXiTree := by
  intro hwf
  obtain ⟨_, ⟨k, hkx⟩, hk⟩ := hwf.has_min (Set.range fun n : ℕ ↦ (⟨[n]⟩ : HoXiTree)) ⟨⟨[0]⟩, 0, rfl⟩
  rw [← hkx] at hk
  exact hk ⟨[k + 1]⟩ ⟨k + 1, rfl⟩ (of_sless1 ⟨k, k + 1, [], rfl, rfl, Nat.lt_succ_self k⟩)

/-- Every nonempty chain in `Papers.arxiv_1607_03286.HoXiTree` with no greatest element contains a
cofinal subchain `(n :: s)_{n ∈ N}` with `N.Infinite`. -/
theorem exists_cofinal_of_isChain {C : Set HoXiTree} (hCne : C.Nonempty)
    (hCchain : IsChain (· ≤ ·) C) (hCnoTop : ¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) :
    ∃ (s : List ℕ) (N : Set ℕ), N.Infinite ∧
      (fun n ↦ HoXiTree.mk (n :: s)) '' N ⊆ C ∧
      ∀ y ∈ C, ∃ n ∈ N, y ≤ HoXiTree.mk (n :: s) := by
  obtain ⟨x₀, _, N, _, hNinf, hsub, hcof⟩ := exists_cofinal_of_isChain_gen HoXiTree.word
    (fun x n ↦ ⟨n :: x.word.tail⟩) (fun h ↦ sless_len_le h)
    (fun h hlen ↦ by
      rcases sless1_of_sless_len_eq h hlen with ⟨a, b, s, hx, hy, hab⟩
      exact ⟨a, b, by simp [hx], by simp [hy, hx], hab⟩)
    (fun x n₁ n₂ hlt ↦ of_sless1 ⟨n₁, n₂, x.word.tail, rfl, rfl, hlt⟩)
    hCne hCchain hCnoTop
  exact ⟨x₀.word.tail, N, hNinf, hsub, hcof⟩

/-- Every strictly increasing sequence `c : ℕ → Papers.arxiv_1607_03286.HoXiTree` contains a cofinal
subchain `(n :: s)_{n ∈ N}`. -/
theorem exists_cofinal_of_strictMono {c : ℕ → HoXiTree} (hc : StrictMono c) :
    ∃ (s : List ℕ) (N : Set ℕ), N.Infinite ∧
      (fun n ↦ HoXiTree.mk (n :: s)) '' N ⊆ Set.range c ∧
      ∀ i : ℕ, ∃ n ∈ N, c i ≤ HoXiTree.mk (n :: s) := by
  have hnoTop : ¬ ∃ x ∈ Set.range c, ∀ y ∈ Set.range c, y ≤ x := by
    rintro ⟨_, ⟨k, rfl⟩, hk⟩; exact (hc (Nat.lt_succ_self k)).not_ge (hk (c (k + 1)) ⟨k + 1, rfl⟩)
  obtain ⟨s, N, hNinf, hsub, hcof⟩ :=
    exists_cofinal_of_isChain (Set.range_nonempty c) hc.monotone.isChain_range hnoTop
  exact ⟨s, N, hNinf, hsub, fun i ↦ hcof (c i) ⟨i, rfl⟩⟩

private lemma drop_head_sless2 {n : ℕ} {s : List ℕ} {y : HoXiTree}
    (h : sless2 ⟨n :: s⟩ y) : HoXiTree.mk s ≤ y := by
  rcases sless2_iff.mp h with ⟨t, ht, hw⟩
  rcases List.exists_cons_of_ne_nil ht with ⟨_, t', rfl⟩
  have hs : s = t' ++ y.word := (List.cons.inj hw).2
  by_cases ht' : t' = []
  · subst ht'; exact (HoXiTree.ext (by simpa using hs)).le
  · exact (of_sless2 (sless2_iff.mpr ⟨t', ht', hs⟩)).le

/-- For any `s : List ℕ` and infinite `N : Set ℕ`, the supremum of `(n :: s)_{n ∈ N}` in
`Papers.arxiv_1607_03286.HoXiTree` is `⟨s⟩`. -/
theorem isLUB_image_cons_of_infinite (s : List ℕ) {N : Set ℕ} (hN : N.Infinite) :
    IsLUB ((fun n ↦ HoXiTree.mk (n :: s)) '' N) (HoXiTree.mk s) := by
  refine ⟨fun _ ⟨n, _, heq⟩ ↦ heq ▸ (of_sless2 ⟨[n], s, List.cons_ne_nil _ _, rfl, rfl⟩).le,
    fun ⟨s'⟩ hb ↦ ?_⟩
  obtain ⟨n, hnN, hnK⟩ := exists_mem_gt_of_infinite hN (s'.head?.getD 0)
  rcases hb ⟨n, hnN, rfl⟩ with heq | hlt
  · have hw : s' = n :: s := (congrArg HoXiTree.word heq).symm
    rw [hw] at hnK; simp only [List.head?_cons, Option.getD_some] at hnK; omega
  · rcases hlt with (h₁ | h₂) | ⟨_, h₂, h₁⟩
    · rcases sless1_iff.mp h₁ with ⟨_, k₂, _, hxw, hs', _⟩
      obtain ⟨rfl, _⟩ := List.cons.inj hxw
      have hw : s' = k₂ :: _ := hs'
      rw [hw] at hnK; simp only [List.head?_cons, Option.getD_some] at hnK; omega
    · exact drop_head_sless2 h₂
    · exact (drop_head_sless2 h₂).trans (of_sless1 h₁).le

private lemma chain_cons_of_infinite (s : List ℕ) (N : Set ℕ) :
    IsChain (· ≤ ·) ((fun n ↦ HoXiTree.mk (n :: s)) '' N) := by
  rintro _ ⟨n₁, _, rfl⟩ _ ⟨n₂, _, rfl⟩ _
  rcases le_total n₁ n₂ with hle | hle
  · rcases hle.eq_or_lt with rfl | hlt
    · exact Or.inl le_rfl
    · exact Or.inl (of_sless1 ⟨n₁, n₂, s, rfl, rfl, hlt⟩).le
  · rcases hle.eq_or_lt with rfl | hlt
    · exact Or.inr le_rfl
    · exact Or.inr (of_sless1 ⟨n₂, n₁, s, rfl, rfl, hlt⟩).le

private lemma exists_cofinal_idx {C : Set HoXiTree} (hCne : C.Nonempty)
    (hCch : IsChain (· ≤ ·) C) (hnt : ¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) :
    ∃ i : Σ (_ : List ℕ), {N : Set ℕ // N.Infinite},
      (fun n ↦ HoXiTree.mk (n :: i.1)) '' i.2.1 ⊆ C ∧
      ∀ y ∈ C, ∃ z ∈ (fun n ↦ HoXiTree.mk (n :: i.1)) '' i.2.1, y ≤ z := by
  obtain ⟨s, N, hNinf, hsub, hcof⟩ := exists_cofinal_of_isChain hCne hCch hnt
  exact ⟨⟨s, ⟨N, hNinf⟩⟩, hsub, fun y hy ↦ let ⟨n, hn, hyn⟩ := hcof y hy; ⟨_, ⟨n, hn, rfl⟩, hyn⟩⟩

/-- Chain-completeness instance for `Papers.arxiv_1607_03286.HoXiTree`. -/
instance instIsChainComplete : IsChainComplete HoXiTree :=
  isChainComplete_of_cofinal
    (fun i : Σ (_ : List ℕ), {N : Set ℕ // N.Infinite} ↦ (fun n ↦ HoXiTree.mk (n :: i.1)) '' i.2.1)
    (fun i ↦ HoXiTree.mk i.1) (fun i ↦ isLUB_image_cons_of_infinite i.1 i.2.2)
    (fun _ hne hch hnt ↦ exists_cofinal_idx hne hch hnt)

/-- Directed-completeness (dcpo) instance for `Papers.arxiv_1607_03286.HoXiTree`. -/
instance instIsDirectedComplete : IsDirectedComplete HoXiTree :=
  isDirectedComplete_of_isChainComplete

/-- Characterization of Scott-closed subsets of `Topology.WithScott
Papers.arxiv_1607_03286.HoXiTree`. -/
theorem isClosed_iff {A : Set (Topology.WithScott HoXiTree)} :
    IsClosed A ↔ IsLowerSet A ∧ ∀ (s : List ℕ) (N : Set ℕ), N.Infinite →
      (∀ n ∈ N, Topology.WithScott.toScott ⟨n :: s⟩ ∈ A) → Topology.WithScott.toScott ⟨s⟩ ∈ A := by
  rw [isClosed_withScott_iff_of_cofinal
    (fun i : Σ (_ : List ℕ), {N : Set ℕ // N.Infinite} ↦ (fun n ↦ HoXiTree.mk (n :: i.1)) '' i.2.1)
    (fun i ↦ HoXiTree.mk i.1) (fun i ↦ i.2.2.nonempty.image _)
    (fun i ↦ chain_cons_of_infinite i.1 i.2.1) (fun i ↦ isLUB_image_cons_of_infinite i.1 i.2.2)
    (fun _ hne hch hnt ↦ exists_cofinal_idx hne hch hnt)]
  exact and_congr_right fun _ ↦
    ⟨fun h s N hNinf hNA ↦ h ⟨s, ⟨N, hNinf⟩⟩ fun _ ⟨n, hn, heq⟩ ↦ heq ▸ hNA n hn,
     fun h i hxA ↦ h i.1 i.2.1 i.2.2 fun n hn ↦ hxA _ ⟨n, hn, rfl⟩⟩

/-- `Topology.WithScott Papers.arxiv_1607_03286.HoXiTree` is quasi-sober (hence sober, being
`T0Space`). -/
instance instQuasiSoberWithScott : QuasiSober (Topology.WithScott HoXiTree) where
  sober {A} hAirr hAcl := by
    classical
    have hlow : IsLowerSet A := IsScott.isLowerSet_of_isClosed hAcl
    have hdir : DirSupClosed A := IsScott.dirSupClosed_of_isClosed hAcl
    have hch : ChainSupClosed A := Order.DirSupClosed.chainSupClosed hdir
    obtain ⟨x₀, hx₀A⟩ := hAirr.nonempty
    obtain ⟨s, _, hsA, hsmax⟩ := zorn_le_nonempty₀ A (fun c hcA hc y hyc ↦
      let ⟨u, hu⟩ := IsChainComplete.exists_isLUB ⟨y, hyc⟩ hc
      ⟨u, hch hcA ⟨y, hyc⟩ hc hu, fun _ hz ↦ hu.1 hz⟩) x₀ hx₀A
    let B : Set (WithScott HoXiTree) := A \ Set.Iic s
    have hBlow : IsLowerSet B := by
      rintro t_hi t_lo hlo_hi ⟨hhiA, hhinle⟩
      refine ⟨hlow hlo_hi hhiA, fun hlos ↦ ?_⟩
      have h1 : WithScott.ofScott t_lo ≤ WithScott.ofScott t_hi := hlo_hi
      have h2 : WithScott.ofScott t_lo ≤ WithScott.ofScott s := hlos
      rcases (isChain_Ici (WithScott.ofScott t_lo)).total h1 h2 with hhi_s | hs_hi
      · exact hhinle hhi_s
      · exact hhinle (hsmax hhiA hs_hi)
    have hBdir : DirSupClosed B := fun D hDB ⟨d₀, hd₀D⟩ _ u hu ↦
      ⟨hdir (hDB.trans sdiff_subset) ⟨d₀, hd₀D⟩ ‹_› hu,
       fun hus ↦ (hDB hd₀D).2 ((hu.1 hd₀D).trans hus)⟩
    have hBcl : IsClosed B := IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mpr ⟨hBlow, hBdir⟩
    have hcov : A ⊆ B ∪ Set.Iic s := fun x hx ↦
      if hxs : x ≤ s then Or.inr hxs else Or.inl ⟨hx, hxs⟩
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hAirr.isPreirreducible
        B (Set.Iic s) hBcl isClosed_Iic hcov with hAB | hAs
    · exact ((hAB hsA).2 (Set.mem_Iic.mpr le_rfl)).elim
    · exact ⟨s, by
        rw [isGenericPoint_def, IsScott.closure_singleton]
        exact Subset.antisymm (hlow.Iic_subset hsA) hAs⟩

end HoXiTree

namespace HoXiPoset

/-- Monotonicity transfer from `Papers.arxiv_1607_03286.HoXiTree` to
`Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem le_of_hoXiTree_le {s' s : HoXiTree} (h : s' ≤ s) (m : ℕ) :
    HoXiPoset.mk m s'.word ≤ HoXiPoset.mk m s.word := by
  rcases h with rfl | hlt; · exact le_rfl
  rcases hlt with (h₁ | h₂) | ⟨y, h₂, h₁⟩
  · rcases HoXiTree.sless1_iff.mp h₁ with ⟨n, n', u, hw', hw, hk⟩
    exact (of_lt1 (show lt1 ⟨m, s'.word⟩ ⟨m, s.word⟩ from
      lt1_iff.mpr ⟨n, n', u, rfl, hw', hw, hk⟩)).le
  · rcases HoXiTree.sless2_iff.mp h₂ with ⟨t, ht, hw'⟩
    exact (of_lt2 (show lt2 ⟨m, s'.word⟩ ⟨m, s.word⟩ from
      lt2_iff.mpr ⟨t, ht, rfl, hw'⟩)).le
  · rcases HoXiTree.sless2_iff.mp h₂ with ⟨t, ht, hw'⟩
    rcases HoXiTree.sless1_iff.mp h₁ with ⟨n, n', u, hyw, hw, hk⟩
    exact Or.inr (Or.inl (Or.inr ⟨⟨m, y.word⟩, lt2_iff.mpr ⟨t, ht, rfl, hw'⟩,
      lt1_iff.mpr ⟨n, n', u, rfl, hyw, hw, hk⟩⟩))

/-- Level projection `l : Papers.arxiv_1607_03286.HoXiPoset → Papers.arxiv_1607_03286.HoXiTree`,
`(m, s) ↦ s`. -/
def levelProj (x : HoXiPoset) : HoXiTree := ⟨x.word⟩

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.levelProj`. -/
theorem levelProj_def (x : HoXiPoset) : levelProj x = ⟨x.word⟩ := rfl

@[simp] theorem levelProj_word (x : HoXiPoset) : (levelProj x).word = x.word := rfl

/-- `Papers.arxiv_1607_03286.HoXiPoset.levelProj` is monotone. -/
theorem monotone_levelProj : Monotone levelProj := by
  intro x y hxy; rcases hxy with rfl | hlt; · exact le_rfl
  rcases hlt with (((h | h) | h) | ⟨z, h₂, h₁⟩) | ⟨z, h₃, h₁⟩
  · rcases lt1_iff.mp h with ⟨n, n', s, _, hxw, hyw, hnk⟩
    exact Or.inr (Or.inl (Or.inl (HoXiTree.sless1_iff.mpr ⟨n, n', s, hxw, hyw, hnk⟩)))
  · rcases lt2_iff.mp h with ⟨t, ht, _, hxw⟩
    exact Or.inr (Or.inl (Or.inr (HoXiTree.sless2_iff.mpr ⟨t, ht, hxw⟩)))
  · rcases lt3_iff.mp h with ⟨t, ht, hxw, _⟩
    exact Or.inr (Or.inl (Or.inr (HoXiTree.sless2_iff.mpr ⟨t, ht, hxw⟩)))
  · rcases lt2_iff.mp h₂ with ⟨t, ht, _, hxw⟩
    rcases lt1_iff.mp h₁ with ⟨n, n', s, _, hzw, hyw, hnk⟩
    exact Or.inr (Or.inr ⟨levelProj z, HoXiTree.sless2_iff.mpr ⟨t, ht, hxw⟩,
      HoXiTree.sless1_iff.mpr ⟨n, n', s, hzw, hyw, hnk⟩⟩)
  · rcases lt3_iff.mp h₃ with ⟨t, ht, hxw, _⟩
    rcases lt1_iff.mp h₁ with ⟨n, n', s, _, hzw, hyw, hnk⟩
    exact Or.inr (Or.inr ⟨levelProj z, HoXiTree.sless2_iff.mpr ⟨t, ht, hxw⟩,
      HoXiTree.sless1_iff.mpr ⟨n, n', s, hzw, hyw, hnk⟩⟩)

/-- `Papers.arxiv_1607_03286.HoXiPoset.levelProj` is continuous for the Scott topologies on
`HoXiPoset` and `HoXiTree`. -/
theorem continuous_levelProj :
    Continuous (Topology.WithScott.toScott ∘ levelProj ∘ Topology.WithScott.ofScott) := by
  rw [continuous_iff_isClosed]; intro F hF
  rw [HoXiTree.isClosed_iff] at hF; rw [isClosed_iff]
  exact ⟨fun _ _ hyx hx ↦ hF.1 (monotone_levelProj hyx) hx,
    fun _ s N hNinf hNA ↦ hF.2 s N hNinf hNA⟩

/-- `Papers.arxiv_1607_03286.HoXiPoset.levelProj` is Scott-continuous. -/
theorem scottContinuous_levelProj : ScottContinuous levelProj := by
  have hsc : ScottContinuous (WithScott.toScott ∘ levelProj ∘ WithScott.ofScott) := by
    rw [← scottContinuousOn_univ]
    exact (IsScott.scottContinuousOn_iff_continuous (D := univ) fun _ _ _ ↦ trivial).mpr
      continuous_levelProj
  intro D hDne hDdir a ha
  exact hsc hDne hDdir ha

end HoXiPoset

end Papers.arxiv_1607_03286
