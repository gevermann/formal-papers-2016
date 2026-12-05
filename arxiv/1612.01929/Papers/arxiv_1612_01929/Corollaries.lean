module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jordan S. Ellenberg, "Sumsets as Unions of Sumsets of
Subsets", arXiv:1612.01929 (submitted 2016-12-06, updated 2017-09-07; published
in Discrete Analysis 2017:14 on 2017-09-06, DOI 10.19086/da.2103),
https://arxiv.org/abs/1612.01929. Original paper copyright (c) 2016 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Papers.arxiv_1612_01929.MainTheorem

import Mathlib.Tactic.FinCases

/-!
# Corollaries and Symmetric Matching Bounds for Sumset Union-Covers

This module formalizes the corollaries of the sumset union-cover theorem from Jordan S. Ellenberg
(`arXiv:1612.01929`, *Discrete Analysis* 2017:14), together with the repaired general symmetric
three-set zero-sum matching bound and intended-domain non-vacuity checks:

1. **Symmetric Sumset Cover (`exists_subset_add_self_eq`)**: every `S : Finset (Fin n → F)`
   contains a subset `S' ⊆ S` with `S'.card ≤ sumsetBound F n` and `S' + S = S + S`.
2. **Ellenberg–Gijswijt 3-AP-Free Bound (`card_le_sumsetBound_of_threeAPFree`,
   `card_le_sumsetBound_of_distinct_threeAPFree`)**: if `S : Finset (Fin n → F)` satisfies
   `ThreeAPFree (S : Set (Fin n → F))`, then `S.card ≤ sumsetBound F n` over every finite field
   `F` (including characteristic `2`), via the proper-sumset drop `2 • s ∉ S' + S` for
   `s ∈ S \ S'`. Under `(2 : F) ≠ 0` (equivalently `ringChar F ≠ 2`), the same bound holds when
   `S` merely avoids three pairwise distinct elements with `x + z = 2 • y`.
3. **Kleinberg Multi-Colored Sum-Free Bound (`card_le_sumsetBound_of_unique_add`,
   `card_le_sumsetBound_of_ordered_unique_add`)**: if `s_1, ..., s_N` and `t_1, ..., t_N` satisfy
   `s_i + t_i = s_j + t_k → (j, k) = (i, i)`, then `N ≤ sumsetBound F n`.
4. **Symmetric Three-Set Zero-Sum Perfect-Matching Bound
   (`card_le_sumsetBound_of_zeroSum_perfectMatching`)**: if `S, T, U : Finset (Fin n → F)` have
   `{(s, t, u) ∈ S × T × U | s + t + u = 0}` forming a perfect matching between `S`, `T`, and
   `U`, then `S.card = T.card = U.card ≤ sumsetBound F n`.
5. **Intended-Domain Witnesses (`unitSquare_threeAPFree_witness`,
   `zmodThree_zeroSum_perfectMatching_witness`)**: joint satisfaction of hypotheses on
   non-degenerate subsets of `Fin 2 → ZMod 3`.

## Main declarations

* `exists_subset_add_self_eq`: symmetric sumset-cover corollary.
* `ssubset_add_self_of_threeAPFree`, `card_le_sumsetBound_of_threeAPFree`,
  `threeAPFree_of_distinct_ne_two`, `card_le_sumsetBound_of_distinct_threeAPFree`,
  `card_le_sumsetBound_of_distinct_threeAPFree_ringChar`: 3-AP-free upper bounds.
* `card_le_sumsetBound_of_unique_add`, `card_le_sumsetBound_of_ordered_unique_add`:
  multi-colored sum-free matching bounds.
* `card_le_sumsetBound_of_zeroSum_perfectMatching`: general repaired symmetric three-set
  zero-sum matching bound.
* `unitSquare_threeAPFree_witness`, `zmodThree_zeroSum_perfectMatching_witness`: intended-domain
  witnesses in `Fin 2 → ZMod 3`.

## Source correspondence

Corresponds to `ellenberg2017.tex` (`arXiv:1612.01929`, *Discrete Analysis* 2017:14):

* Corollary 2 (lines 246–251): `exists_subset_add_self_eq`.
* Corollary 3 and proof (lines 256–261): `ssubset_add_self_of_threeAPFree`,
  `card_le_sumsetBound_of_threeAPFree`, `card_le_sumsetBound_of_distinct_threeAPFree`,
  `card_le_sumsetBound_of_distinct_threeAPFree_ringChar`.
* Corollary 4 (lines 265–272): `card_le_sumsetBound_of_unique_add`,
  `card_le_sumsetBound_of_ordered_unique_add`.
* Question 7 (lines 332–336, repaired dimension `M(\F_q^n)`):
  `card_le_sumsetBound_of_zeroSum_perfectMatching`.

## Formalization notes

See `Papers/arxiv_1612_01929/Errata.lean` for counterexamples showing why distinct-triple 3-AP
freeness requires `(2 : F) ≠ 0` (`ringChar F ≠ 2`) and why the Question 7 matching bound holds
with `sumsetBound F n` (`M(\F_q^n)`) rather than `sumsetBound F 3` (`M(\F_q^3)`).
-/

public section

namespace Papers.arxiv_1612_01929

open Finset
open scoped Pointwise

/-! ### 1. Symmetric Sumset Cover -/

/-- **Symmetric Sumset-Cover Theorem**: for any finite field `F`, dimension `n : ℕ`, and subset
`S : Finset (Fin n → F)`, there exists `S' ⊆ S` with `S'.card ≤ sumsetBound F n` and
`S' + S = S + S`. -/
theorem exists_subset_add_self_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    [DecidableEq (Fin n → F)] (S : Finset (Fin n → F)) :
    ∃ S' ⊆ S, S'.card ≤ sumsetBound F n ∧ S' + S = S + S := by
  obtain ⟨S₁, hS₁, S₂, hS₂, hcard, hunion⟩ := exists_sumset_union_cover S S
  refine ⟨S₁ ∪ S₂, Finset.union_subset hS₁ hS₂,
    (Finset.card_union_le S₁ S₂).trans hcard, Finset.Subset.antisymm ?_ ?_⟩
  · exact Finset.add_subset_add (Finset.union_subset hS₁ hS₂) Finset.Subset.rfl
  · rw [← hunion]
    refine Finset.union_subset
      (Finset.add_subset_add Finset.subset_union_left Finset.Subset.rfl) ?_
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    rw [add_comm a b]
    exact Finset.add_mem_add (Finset.mem_union_right S₁ hb) ha

/-! ### 2. Three-Term Arithmetic Progression Bounds -/

/-- For any `ThreeAPFree` finite subset `S` of a commutative additive monoid `M` and any proper
subset `S' ⊂ S`, any `s ∈ S \ S'` satisfies `2 • s ∉ S' + S`, so `S' + S ⊂ S + S`. -/
theorem ssubset_add_self_of_threeAPFree {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {S S' : Finset M} (hAP : ThreeAPFree (S : Set M)) (hsub : S' ⊂ S) :
    ∃ s ∈ S \ S', 2 • s ∉ S' + S ∧ S' + S ⊂ S + S := by
  obtain ⟨s, hsS, hsS'⟩ := Finset.exists_of_ssubset hsub
  have hs_diff : s ∈ S \ S' := Finset.mem_sdiff.mpr ⟨hsS, hsS'⟩
  have hnot : 2 • s ∉ S' + S := by
    intro hmem
    obtain ⟨s', hs', t, ht, heq⟩ := Finset.mem_add.mp hmem
    have hsum : s' + t = s + s := by rw [← two_nsmul]; exact heq
    have hs'_eq : s' = s := hAP (hsub.subset hs') hsS ht hsum
    exact hsS' (hs'_eq ▸ hs')
  have hle : S' + S ⊆ S + S := Finset.add_subset_add hsub.subset Finset.Subset.rfl
  have h2s : 2 • s ∈ S + S := by
    rw [two_nsmul]
    exact Finset.add_mem_add hsS hsS
  exact ⟨s, hs_diff, hnot, (Finset.ssubset_iff_of_subset hle).mpr ⟨2 • s, h2s, hnot⟩⟩

/-- **3-AP-Free Sumset Bound**: over any finite field `F` and dimension `n : ℕ`, any `ThreeAPFree`
subset `S : Finset (Fin n → F)` satisfies `S.card ≤ sumsetBound F n`. -/
theorem card_le_sumsetBound_of_threeAPFree {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (hS : ThreeAPFree (S : Set (Fin n → F))) :
    S.card ≤ sumsetBound F n := by
  classical
  obtain ⟨S', hS'sub, hS'card, hS'eq⟩ := exists_subset_add_self_eq S
  by_cases hEq : S' = S
  · exact hEq ▸ hS'card
  · exfalso
    have hssub : S' ⊂ S := (Finset.ssubset_iff_subset_ne).mpr ⟨hS'sub, hEq⟩
    obtain ⟨_, _, _, hadd_ssub⟩ := ssubset_add_self_of_threeAPFree hS hssub
    exact hadd_ssub.ne hS'eq

/-- Over a field `F` with `(2 : F) ≠ 0`, a subset `S : Finset (Fin n → F)` containing no three
pairwise distinct elements `x, y, z` with `x + z = 2 • y` satisfies `ThreeAPFree (S : Set _)`. -/
theorem threeAPFree_of_distinct_ne_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    {S : Finset (Fin n → F)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y) :
    ThreeAPFree (S : Set (Fin n → F)) := by
  intro a ha b hb c hc habc
  by_cases hab : a = b
  · exact hab
  · exfalso
    by_cases hbc : b = c
    · subst hbc
      exact hab (add_right_cancel habc)
    · by_cases hac : a = c
      · subst hac
        apply hab
        ext i
        have hi := congrFun habc i
        simp only [Pi.add_apply] at hi
        have hmul : (2 : F) * a i = (2 : F) * b i := by
          rw [two_mul, two_mul]; exact hi
        exact mul_left_cancel₀ h2 hmul
      · exact hS a ha b hb c hc hab hbc hac (by rw [two_nsmul]; exact habc)

/-- **Distinct-Triple 3-AP-Free Sumset Bound** (with `(2 : F) ≠ 0`): over any finite field `F`
with `(2 : F) ≠ 0`, any subset `S : Finset (Fin n → F)` avoiding pairwise distinct triples
`x + z = 2 • y` satisfies `S.card ≤ sumsetBound F n`. -/
theorem card_le_sumsetBound_of_distinct_threeAPFree {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {n : ℕ} (S : Finset (Fin n → F))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y) :
    S.card ≤ sumsetBound F n :=
  card_le_sumsetBound_of_threeAPFree S (threeAPFree_of_distinct_ne_two h2 hS)

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by
    simpa using h2)
  have hne0 : ringChar F ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    omega
  have hne1 : ringChar F ≠ 1 := fun h1 ↦ by
    have hone : ((1 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) 1).mpr (by rw [h1])
    rw [Nat.cast_one] at hone
    exact one_ne_zero hone
  have hle2 : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  exact hchar (by omega)

/-- **Distinct-Triple 3-AP-Free Sumset Bound** (with `ringChar F ≠ 2`): over any finite field `F`
of characteristic other than `2`, any subset `S : Finset (Fin n → F)` avoiding pairwise distinct
triples `x + z = 2 • y` satisfies `S.card ≤ sumsetBound F n`. -/
theorem card_le_sumsetBound_of_distinct_threeAPFree_ringChar {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (S : Finset (Fin n → F))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y) :
    S.card ≤ sumsetBound F n :=
  card_le_sumsetBound_of_distinct_threeAPFree (two_ne_zero_of_ringChar_ne_two hchar) S hS

/-! ### 3. Multi-Colored Sum-Free and Symmetric Three-Set Matching Bounds -/

/-- **Multi-Colored Sum-Free Bound**: over any finite field `F` and dimension `n : ℕ`, if
`s, t : Fin N → Fin n → F` satisfy `s i + t i = s j + t k → j = i ∧ k = i` for all `i, j, k`,
then `N ≤ sumsetBound F n`. -/
theorem card_le_sumsetBound_of_unique_add {F : Type*} [Field F] [Fintype F] {n N : ℕ}
    (s t : Fin N → Fin n → F)
    (huniq : ∀ i j k : Fin N, s i + t i = s j + t k → j = i ∧ k = i) :
    N ≤ sumsetBound F n := by
  classical
  let S : Finset (Fin n → F) := Finset.univ.image s
  let T : Finset (Fin n → F) := Finset.univ.image t
  obtain ⟨S', hS'sub, T', hT'sub, hcard, hunion⟩ := exists_sumset_union_cover S T
  have hs_inj : Function.Injective s := fun i j hij ↦
    ((huniq i j i (by rw [hij])).1).symm
  have ht_inj : Function.Injective t := fun i j hij ↦
    ((huniq i i j (by rw [hij])).2).symm
  let I : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ s i ∈ S'
  let J : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ t i ∈ T'
  have hcov : (Finset.univ : Finset (Fin N)) ⊆ I ∪ J := by
    intro i _
    have hmem : s i + t i ∈ (S' + T) ∪ (S + T') := by
      rw [hunion]
      exact Finset.add_mem_add
        (Finset.mem_image_of_mem s (Finset.mem_univ i))
        (Finset.mem_image_of_mem t (Finset.mem_univ i))
    rcases Finset.mem_union.mp hmem with hL | hR
    · obtain ⟨x, hxS', y, hyT, hxy⟩ := Finset.mem_add.mp hL
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hS'sub hxS')
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hyT
      obtain ⟨hji, _⟩ := huniq i j k hxy.symm
      rw [hji] at hxS'
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxS'⟩)
    · obtain ⟨x, hxS, y, hyT', hxy⟩ := Finset.mem_add.mp hR
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (hT'sub hyT')
      obtain ⟨_, hki⟩ := huniq i j k hxy.symm
      rw [hki] at hyT'
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyT'⟩)
  have hI_le : I.card ≤ S'.card := by
    calc I.card
        = (I.image s).card := (Finset.card_image_of_injective I hs_inj).symm
      _ ≤ S'.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi ↦
          (Finset.mem_filter.mp hi).2)
  have hJ_le : J.card ≤ T'.card := by
    calc J.card
        = (J.image t).card := (Finset.card_image_of_injective J ht_inj).symm
      _ ≤ T'.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi ↦
          (Finset.mem_filter.mp hi).2)
  calc N
      = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
    _ ≤ (I ∪ J).card := Finset.card_le_card hcov
    _ ≤ I.card + J.card := Finset.card_union_le I J
    _ ≤ S'.card + T'.card := Nat.add_le_add hI_le hJ_le
    _ ≤ sumsetBound F n := hcard

/-- **Multi-Colored Sum-Free Bound (Ordered-Subset Form)**: if `S, T : Finset (Fin n → F)` have
cardinality `N` with orderings `s : Fin N ≃ S` and `t : Fin N ≃ T` such that
`s i + t i = s j + t k` holds only when `(j, k) = (i, i)`, then `N ≤ sumsetBound F n`. -/
theorem card_le_sumsetBound_of_ordered_unique_add {F : Type*} [Field F] [Fintype F] {n N : ℕ}
    (S T : Finset (Fin n → F)) (s : Fin N ≃ S) (t : Fin N ≃ T)
    (huniq : ∀ i j k : Fin N,
      (s i : Fin n → F) + (t i : Fin n → F) = (s j : Fin n → F) + (t k : Fin n → F) →
        j = i ∧ k = i) :
    N ≤ sumsetBound F n :=
  card_le_sumsetBound_of_unique_add (fun i ↦ (s i : Fin n → F)) (fun i ↦ (t i : Fin n → F)) huniq

/-- **Symmetric Three-Set Zero-Sum Matching Bound**: over any finite field `F` and dimension
`n : ℕ`, if `S, T, U : Finset (Fin n → F)` satisfy the condition that
`{(s, t, u) ∈ S × T × U | s + t + u = 0}` forms a perfect matching between the three sets, then
`S.card = T.card`, `T.card = U.card`, and `S.card ≤ sumsetBound F n`. -/
theorem card_le_sumsetBound_of_zeroSum_perfectMatching {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S T U : Finset (Fin n → F))
    (hmS : ∀ s ∈ S, ∃! p : (Fin n → F) × (Fin n → F),
      p.1 ∈ T ∧ p.2 ∈ U ∧ s + p.1 + p.2 = 0)
    (hmT : ∀ t ∈ T, ∃! p : (Fin n → F) × (Fin n → F),
      p.1 ∈ S ∧ p.2 ∈ U ∧ p.1 + t + p.2 = 0)
    (hmU : ∀ u ∈ U, ∃! p : (Fin n → F) × (Fin n → F),
      p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 + u = 0) :
    S.card = T.card ∧ T.card = U.card ∧ S.card ≤ sumsetBound F n := by
  classical
  let eU : U ≃ Fin U.card :=
    (Fintype.equivFin U).trans (Fin.castOrderIso (Fintype.card_coe U)).toEquiv
  let uVal : Fin U.card → Fin n → F := fun i ↦ (eU.symm i).1
  have huU : ∀ i : Fin U.card, uVal i ∈ U := fun i ↦ (eU.symm i).2
  have hu_inj : Function.Injective uVal := fun i j hij ↦
    eU.symm.injective (Subtype.ext hij)
  choose pU hpU hpU_uniq using fun i : Fin U.card ↦ hmU (uVal i) (huU i)
  let sFun : Fin U.card → Fin n → F := fun i ↦ (pU i).1
  let tFun : Fin U.card → Fin n → F := fun i ↦ (pU i).2
  have hsS : ∀ i : Fin U.card, sFun i ∈ S := fun i ↦ (hpU i).1
  have htT : ∀ i : Fin U.card, tFun i ∈ T := fun i ↦ (hpU i).2.1
  have hsum : ∀ i : Fin U.card, sFun i + tFun i + uVal i = 0 := fun i ↦ (hpU i).2.2
  have hs_inj : Function.Injective sFun := by
    intro i j hij
    obtain ⟨_, _, hSuniq⟩ := hmS (sFun i) (hsS i)
    have hi_eq := hSuniq (tFun i, uVal i) ⟨htT i, huU i, hsum i⟩
    have hj_eq := hSuniq (tFun j, uVal j) ⟨htT j, huU j, by rw [hij]; exact hsum j⟩
    have hu_eq : uVal i = uVal j := congrArg Prod.snd (hi_eq.trans hj_eq.symm)
    exact hu_inj hu_eq
  have ht_inj : Function.Injective tFun := by
    intro i j hij
    obtain ⟨_, _, hTuniq⟩ := hmT (tFun i) (htT i)
    have hi_eq := hTuniq (sFun i, uVal i) ⟨hsS i, huU i, hsum i⟩
    have hj_eq := hTuniq (sFun j, uVal j) ⟨hsS j, huU j, by rw [hij]; exact hsum j⟩
    have hu_eq : uVal i = uVal j := congrArg Prod.snd (hi_eq.trans hj_eq.symm)
    exact hu_inj hu_eq
  have himgS : Finset.univ.image sFun = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact hsS i
    · intro hxS
      obtain ⟨p, ⟨hpT, hpU_mem, hpx⟩, _⟩ := hmS x hxS
      let i : Fin U.card := eU ⟨p.2, hpU_mem⟩
      have hui : uVal i = p.2 := by simp [uVal, i]
      have hpair : (x, p.1) = pU i := hpU_uniq i (x, p.1) ⟨hxS, hpT, hui ▸ hpx⟩
      exact ⟨i, (congrArg Prod.fst hpair).symm⟩
  have himgT : Finset.univ.image tFun = T := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact htT i
    · intro hyT
      obtain ⟨p, ⟨hpS, hpU_mem, hpy⟩, _⟩ := hmT y hyT
      let i : Fin U.card := eU ⟨p.2, hpU_mem⟩
      have hui : uVal i = p.2 := by simp [uVal, i]
      have hpair : (p.1, y) = pU i := hpU_uniq i (p.1, y) ⟨hpS, hyT, hui ▸ hpy⟩
      exact ⟨i, (congrArg Prod.snd hpair).symm⟩
  have hcardSU : S.card = U.card := by
    rw [← himgS, Finset.card_image_of_injective _ hs_inj, Finset.card_fin]
  have hcardTU : T.card = U.card := by
    rw [← himgT, Finset.card_image_of_injective _ ht_inj, Finset.card_fin]
  have huniq : ∀ i j k : Fin U.card, sFun i + tFun i = sFun j + tFun k → j = i ∧ k = i := by
    intro i j k heq
    have hzero : sFun j + tFun k + uVal i = 0 := by rw [← heq]; exact hsum i
    have hpair : (sFun j, tFun k) = pU i :=
      hpU_uniq i (sFun j, tFun k) ⟨hsS j, htT k, hzero⟩
    have hs_eq : sFun j = sFun i := by simpa only [sFun] using congrArg Prod.fst hpair
    have ht_eq : tFun k = tFun i := by simpa only [tFun] using congrArg Prod.snd hpair
    exact ⟨hs_inj hs_eq, ht_inj ht_eq⟩
  have hU_le : U.card ≤ sumsetBound F n :=
    card_le_sumsetBound_of_unique_add sFun tFun huniq
  exact ⟨hcardSU.trans hcardTU.symm, hcardTU, hcardSU ▸ hU_le⟩

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain witness on `Fin 2 → ZMod 3` for the distinct-triple 3-AP-free and symmetric
sumset-cover bounds: the 4-element unit square `{0, 1}^2` is `ThreeAPFree` and satisfies
`S.card = 4 ≤ 9 = sumsetBound (ZMod 3) 2`. -/
theorem unitSquare_threeAPFree_witness :
    let S : Finset (Fin 2 → ZMod 3) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
    (2 : ZMod 3) ≠ 0 ∧
      ThreeAPFree (S : Set (Fin 2 → ZMod 3)) ∧
      S.card = 4 ∧
      sumsetBound (ZMod 3) 2 = 9 ∧
      S.card ≤ sumsetBound (ZMod 3) 2 := by
  intro S
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hAP_dist : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y := by
    dsimp only [S]
    decide
  have hcard : S.card = 4 := by dsimp only [S]; decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hAP : ThreeAPFree (S : Set (Fin 2 → ZMod 3)) := threeAPFree_of_distinct_ne_two h2 hAP_dist
  have hbound : sumsetBound (ZMod 3) 2 = 9 := by
    rw [sumsetBound_eq, ZMod.card 3]
    exact (by decide : 3 * MvPolynomial.truncatedMonomialCount 3 2 ((3 - 1) * 2 / 3) = 9)
  exact ⟨h2, hAP, hcard, hbound, card_le_sumsetBound_of_threeAPFree S hAP⟩

/-- Intended-domain witness on `Fin 2 → ZMod 3` for the symmetric three-set zero-sum
perfect-matching bound: explicit 3-element subsets `S, T, U` form a zero-sum perfect matching and
satisfy `S.card = 3 ≤ 9 = sumsetBound (ZMod 3) 2`. -/
theorem zmodThree_zeroSum_perfectMatching_witness :
    let S : Finset (Fin 2 → ZMod 3) := {![0, 0], ![0, 1], ![0, 2]}
    let T : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    let U : Finset (Fin 2 → ZMod 3) := {![0, 0], ![2, 2], ![1, 1]}
    S.card = 3 ∧
      (∀ s ∈ S, ∃! p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
        p.1 ∈ T ∧ p.2 ∈ U ∧ s + p.1 + p.2 = 0) ∧
      (∀ t ∈ T, ∃! p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
        p.1 ∈ S ∧ p.2 ∈ U ∧ p.1 + t + p.2 = 0) ∧
      (∀ u ∈ U, ∃! p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
        p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 + u = 0) ∧
      S.card ≤ sumsetBound (ZMod 3) 2 := by
  intro S T U
  have hScard : S.card = 3 := by dsimp only [S]; decide
  have hmS : ∀ s ∈ S, ∃! p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
      p.1 ∈ T ∧ p.2 ∈ U ∧ s + p.1 + p.2 = 0 := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨(![0, 0], ![0, 0]), by dsimp only [T, U]; decide, ?_⟩
      rintro ⟨t, u⟩ ⟨ht, hu, hsum⟩
      simp only [T, U, Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
    · refine ⟨(![1, 0], ![2, 2]), by dsimp only [T, U]; decide, ?_⟩
      rintro ⟨t, u⟩ ⟨ht, hu, hsum⟩
      simp only [T, U, Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
    · refine ⟨(![2, 0], ![1, 1]), by dsimp only [T, U]; decide, ?_⟩
      rintro ⟨t, u⟩ ⟨ht, hu, hsum⟩
      simp only [T, U, Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
  have hmT : ∀ t ∈ T, ∃! p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
      p.1 ∈ S ∧ p.2 ∈ U ∧ p.1 + t + p.2 = 0 := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(![0, 0], ![0, 0]), by dsimp only [S, U]; decide, ?_⟩
      rintro ⟨s, u⟩ ⟨hs, hu, hsum⟩
      simp only [S, U, Finset.mem_insert, Finset.mem_singleton] at hs hu
      rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
    · refine ⟨(![0, 1], ![2, 2]), by dsimp only [S, U]; decide, ?_⟩
      rintro ⟨s, u⟩ ⟨hs, hu, hsum⟩
      simp only [S, U, Finset.mem_insert, Finset.mem_singleton] at hs hu
      rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
    · refine ⟨(![0, 2], ![1, 1]), by dsimp only [S, U]; decide, ?_⟩
      rintro ⟨s, u⟩ ⟨hs, hu, hsum⟩
      simp only [S, U, Finset.mem_insert, Finset.mem_singleton] at hs hu
      rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
  have hmU : ∀ u ∈ U, ∃! p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
      p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 + u = 0 := by
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · refine ⟨(![0, 0], ![0, 0]), by dsimp only [S, T]; decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
    · refine ⟨(![0, 1], ![1, 0]), by dsimp only [S, T]; decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
    · refine ⟨(![0, 2], ![2, 0]), by dsimp only [S, T]; decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hsum; decide)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle := (card_le_sumsetBound_of_zeroSum_perfectMatching S T U hmS hmT hmU).2.2
  exact ⟨hScard, hmS, hmT, hmU, hle⟩

end Papers.arxiv_1612_01929
