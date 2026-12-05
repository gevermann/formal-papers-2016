module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Set Reconstruction on the
   Hypercube", arXiv:1607.05675 (v2), https://arxiv.org/abs/1607.05675 (DOI:
   https://doi.org/10.19086/da.2108; Discrete Analysis 2017:17, 10 pp.). Original paper copyright
   (c) 2016-2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_1607_05675.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Coset.Card
import Papers.arxiv_1607_05675.Arithmetic

/-!
# Set Reconstruction on the Hypercube: Lower Bound

This module formalizes Section 2 (Lower Bound) of Luke Pebody's paper
*Set Reconstruction on the Hypercube* (`arXiv:1607.05675v2`, Discrete Analysis 2017:17), proving
the lower bound `k ≤ r(ℤ₂ⁿ)` whenever `n, k ≥ 1` satisfy `k ≤ 2^(n + 1 - k)`.

## Main declarations

- `Papers.arxiv_1607_05675.isMulSetIndistinguishable_of_coset_partition` /
  `Papers.arxiv_1607_05675.isSetIndistinguishable_of_coset_partition` and
  `Papers.arxiv_1607_05675.not_isMulSetDistinguishable_of_coset_partition` /
  `Papers.arxiv_1607_05675.not_isSetDistinguishable_of_coset_partition`:
  double-counting construction of `(k - 1)`-indistinguishable subsets supported on `k` distinct
  left cosets of a subgroup `H ≤ G`.
- `Papers.arxiv_1607_05675.le_mulGroupReconNumber_of_cosets_inter_empty` /
  `Papers.arxiv_1607_05675.le_addGroupReconNumber_of_cosets_inter_empty`:
  lower bound `k ≤ r(G)` for `k ≥ 3` on a finite abelian group `G` having a subgroup `H` of index
  at least `k` that contains `k` cosets of subgroups with empty total intersection and nonempty
  `(k - 1)`-fold intersections.
- `Papers.arxiv_1607_05675.exists_hypercube_cosets_inter_empty`:
  explicit construction of `k` affine hyperplanes in `ℤ₂^{k - 1}` (`k ≥ 2`) with empty total
  intersection and nonempty `(k - 1)`-fold intersections.
- `Papers.arxiv_1607_05675.one_le_hypercubeReconNumber`,
  `Papers.arxiv_1607_05675.two_le_hypercubeReconNumber`,
  `Papers.arxiv_1607_05675.le_hypercubeReconNumber_of_le_two_pow`, and
  `Papers.arxiv_1607_05675.le_hypercubeReconNumber_of_le_two_zpow`:
  lower bound `k ≤ hypercubeReconNumber n` for positive integers `n, k` with `k ≤ 2^(n + 1 - k)`.

## Source correspondence

- Theorem 2 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 239–276):
  `isMulSetIndistinguishable_of_coset_partition`, `isSetIndistinguishable_of_coset_partition`,
  `not_isMulSetDistinguishable_of_coset_partition`, `not_isSetDistinguishable_of_coset_partition`.
- Corollary 3 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 280–332):
  `le_mulGroupReconNumber_of_cosets_inter_empty`, `le_addGroupReconNumber_of_cosets_inter_empty`.
- Lemma 4 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 337–351):
  `exists_hypercube_cosets_inter_empty`.
- Corollary 5 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 355–380):
  `le_hypercubeReconNumber_of_le_two_pow`, `le_hypercubeReconNumber_of_le_two_zpow`.
-/

public section

namespace Papers.arxiv_1607_05675

open scoped BigOperators Pointwise

/-! ### Private coset and double-counting helpers -/

@[to_additive]
private lemma smul_subgroup_eq_of_mem {G : Type*} [Group G] {H : Subgroup G} {x a : G}
    (hx : x ∈ a • (H : Set G)) :
    x • (H : Set G) = a • (H : Set G) := by
  rcases Set.mem_smul_set.mp hx with ⟨h, hh, rfl⟩
  ext y
  constructor
  · rintro ⟨h', hh', rfl⟩
    exact ⟨h * h', H.mul_mem hh hh', by simp [mul_assoc]⟩
  · rintro ⟨h', hh', rfl⟩
    exact ⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', by simp [mul_assoc]⟩

@[to_additive]
private lemma disjoint_smul_subgroup_of_ne {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (hne : a • (H : Set G) ≠ b • (H : Set G)) :
    Disjoint (a • (H : Set G)) (b • (H : Set G)) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  exact hne ((smul_subgroup_eq_of_mem hxa).symm.trans (smul_subgroup_eq_of_mem hxb))

@[to_additive]
private lemma subgroup_eq_of_smul_eq {G : Type*} [Group G] {K₁ K₂ : Subgroup G} {u v : G}
    (h : u • (K₁ : Set G) = v • (K₂ : Set G)) : K₁ = K₂ := by
  have hu : u ∈ v • (K₂ : Set G) := by
    rw [← h]
    exact ⟨1, K₁.one_mem, mul_one u⟩
  have hv : v • (K₂ : Set G) = u • (K₂ : Set G) := (smul_subgroup_eq_of_mem hu).symm
  rw [hv] at h
  ext x
  have hmem : u * x ∈ u • (K₁ : Set G) ↔ u * x ∈ u • (K₂ : Set G) := by rw [h]
  simpa [Set.mem_smul_set] using hmem

@[to_additive]
private lemma mul_smul_subgroup_eq {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    (g * x) • (H : Set G) = g • (x • (H : Set G)) := by
  rw [mul_smul]

@[to_additive pairwise_disjoint_of_addCoset_subset]
private lemma pairwise_disjoint_of_coset_subset {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {P : Fin k → Set G} {g_coset : Fin k → G}
    (hP : ∀ i : Fin k, P i ⊆ g_coset i • (H : Set G))
    (hg_inj : Function.Injective fun i : Fin k ↦ g_coset i • (H : Set G))
    {i j : Fin k} (hne : i ≠ j) :
    Disjoint (P i) (P j) :=
  (disjoint_smul_subgroup_of_ne fun h ↦ hne (hg_inj h)).mono (hP i) (hP j)

@[to_additive iUnion_diff_part_eq_add]
private lemma iUnion_diff_part_eq {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {A : Set G} {P : Fin k → Set G} {g_coset : Fin k → G}
    (hA : A = ⋃ i : Fin k, P i)
    (hP : ∀ i : Fin k, P i ⊆ g_coset i • (H : Set G))
    (hg_inj : Function.Injective fun i : Fin k ↦ g_coset i • (H : Set G))
    (j : Fin k) :
    A \ P j = ⋃ (i : Fin k) (_ : i ≠ j), P i := by
  rw [hA]
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, hnj⟩
    refine ⟨i, fun hij ↦ hnj (hij ▸ hi), hi⟩
  · rintro ⟨i, hij, hi⟩
    refine ⟨⟨i, hi⟩, fun hj ↦ ?_⟩
    exact Set.disjoint_left.mp (pairwise_disjoint_of_coset_subset hP hg_inj hij) hi hj

@[to_additive]
private lemma sum_mulMultisetDeck_diff_eq {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) {k m : ℕ} {A : Set G}
    (A_part : Fin k → Set G) (g_coset : Fin k → G)
    (hA : A = ⋃ i : Fin k, A_part i)
    (hA_coset : ∀ i : Fin k, A_part i ⊆ g_coset i • (H : Set G))
    (hg_inj : Function.Injective fun i : Fin k ↦ g_coset i • (H : Set G))
    (s : Fin m → G) :
    ∑ j : Fin k, mulMultisetDeck G m (setIndicator (A \ A_part j)) s =
      (k - (Set.range fun r : Fin m ↦ s r • (H : Set G)).ncard) *
        mulMultisetDeck G m (setIndicator A) s := by
  classical
  let t : ℕ := (Set.range fun r : Fin m ↦ s r • (H : Set G)).ncard
  have hdeck : ∀ S : Set G,
      mulMultisetDeck G m (setIndicator S) s =
        ∑ g : G, if g • Set.range s ⊆ S then 1 else 0 := by
    intro S
    rw [mulMultisetDeck_setIndicator_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  simp_rw [hdeck]
  rw [Finset.sum_comm]
  have hinner : ∀ g : G,
      (∑ j : Fin k, if g • Set.range s ⊆ A \ A_part j then 1 else 0) =
        (k - t) * (if g • Set.range s ⊆ A then 1 else 0) := by
    intro g
    by_cases hgA : g • Set.range s ⊆ A
    · simp only [hgA, ↓reduceIte, mul_one]
      let hit : Set (Fin k) := {j : Fin k | ∃ r : Fin m, g * s r ∈ A_part j}
      have hsub_iff : ∀ j : Fin k, g • Set.range s ⊆ A \ A_part j ↔ j ∉ hit := by
        intro j
        constructor
        · intro hsub ⟨r, hr⟩
          have hmem : g * s r ∈ A \ A_part j :=
            hsub (Set.smul_mem_smul_set (Set.mem_range_self r))
          exact hmem.2 hr
        · intro hnot x hx
          rcases Set.mem_smul_set.mp hx with ⟨y, ⟨r, rfl⟩, rfl⟩
          refine ⟨hgA (Set.smul_mem_smul_set (Set.mem_range_self r)), fun hj ↦ hnot ⟨r, hj⟩⟩
      have hhit_img :
          (fun j : Fin k ↦ g_coset j • (H : Set G)) '' hit =
            Set.range fun r : Fin m ↦ (g * s r) • (H : Set G) := by
        ext C
        constructor
        · rintro ⟨j, ⟨r, hr⟩, rfl⟩
          refine ⟨r, ?_⟩
          exact smul_subgroup_eq_of_mem (hA_coset j hr)
        · rintro ⟨r, rfl⟩
          have hmemA : g * s r ∈ A := hgA (Set.smul_mem_smul_set (Set.mem_range_self r))
          rw [hA, Set.mem_iUnion] at hmemA
          rcases hmemA with ⟨j, hj⟩
          exact ⟨j, ⟨r, hj⟩, (smul_subgroup_eq_of_mem (hA_coset j hj)).symm⟩
      have hhit_card : hit.ncard = t := by
        have h1 : hit.ncard = ((fun j : Fin k ↦ g_coset j • (H : Set G)) '' hit).ncard :=
          (Set.ncard_image_of_injective hit hg_inj).symm
        rw [h1, hhit_img]
        have h2 : (Set.range fun r : Fin m ↦ (g * s r) • (H : Set G)) =
            (g • ·) '' (Set.range fun r : Fin m ↦ s r • (H : Set G)) := by
          ext C
          constructor
          · rintro ⟨r, rfl⟩
            exact ⟨s r • (H : Set G), ⟨r, rfl⟩, (mul_smul_subgroup_eq H g (s r)).symm⟩
          · rintro ⟨D, ⟨r, rfl⟩, rfl⟩
            exact ⟨r, mul_smul_subgroup_eq H g (s r)⟩
        rw [h2, Set.ncard_image_of_injective _ (MulAction.injective g)]
      have hsum_card :
          (∑ j : Fin k, if g • Set.range s ⊆ A \ A_part j then 1 else 0) =
            (hitᶜ : Set (Fin k)).ncard := by
        simp_rw [hsub_iff]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
          mul_one, ← Set.ncard_coe_finset]
        congr 1
        ext j
        simp
      rw [hsum_card, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin, hhit_card]
    · simp only [hgA, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [ite_eq_right_iff]
      intro hsub
      exact (hgA (hsub.trans Set.sdiff_subset)).elim
  simp_rw [hinner]
  rw [← Finset.mul_sum]

/-! ### Double-counting construction for `(k - 1)`-indistinguishability -/

/-- If `A = ⋃ i, A_part i` and `B = ⋃ i, B_part i` are unions of `k` subsets lying in pairwise
distinct left cosets of a subgroup `H ≤ G`, and `A \ A_part i` and `B \ B_part i` are translates
for every `i : Fin k`, then `A` and `B` are `(k - 1)`-indistinguishable. -/
@[to_additive isSetIndistinguishable_of_coset_partition
  /-- If `A = ⋃ i, A_part i` and `B = ⋃ i, B_part i` are unions of `k` subsets lying in pairwise
  distinct left cosets of an additive subgroup `H ≤ G`, and `A \ A_part i` and `B \ B_part i` are
  translates for every `i : Fin k`, then `A` and `B` are `(k - 1)`-indistinguishable. -/]
theorem isMulSetIndistinguishable_of_coset_partition {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) {k : ℕ} {A B : Set G}
    (A_part B_part : Fin k → Set G) (g_coset g'_coset : Fin k → G)
    (hA : A = ⋃ i : Fin k, A_part i)
    (hA_coset : ∀ i : Fin k, A_part i ⊆ g_coset i • (H : Set G))
    (hg_inj : Function.Injective fun i : Fin k ↦ g_coset i • (H : Set G))
    (hB : B = ⋃ i : Fin k, B_part i)
    (hB_coset : ∀ i : Fin k, B_part i ⊆ g'_coset i • (H : Set G))
    (hg'_inj : Function.Injective fun i : Fin k ↦ g'_coset i • (H : Set G))
    (htrans : ∀ i : Fin k, ∃ x : G, x • (A \ A_part i) = B \ B_part i) :
    IsMulSetIndistinguishable G (k - 1) A B := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact isMulSetIndistinguishable_zero A B
  rw [isMulSetIndistinguishable_iff_isMulMultisetIndistinguishable_setIndicator,
    isMulMultisetIndistinguishable_def]
  intro m hm
  funext s
  have hsumA := sum_mulMultisetDeck_diff_eq H A_part g_coset hA hA_coset hg_inj s
  have hsumB := sum_mulMultisetDeck_diff_eq H B_part g'_coset hB hB_coset hg'_inj s
  have hsum_eq :
      ∑ j : Fin k, mulMultisetDeck G m (setIndicator (A \ A_part j)) s =
        ∑ j : Fin k, mulMultisetDeck G m (setIndicator (B \ B_part j)) s := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨x, hx⟩ := htrans j
    rw [← hx, ← mulTranslateMultiset_setIndicator]
    exact (congrFun (mulMultisetDeck_mulTranslateMultiset m x
      (setIndicator (A \ A_part j))) s).symm
  have hmuleq :
      (k - (Set.range fun r : Fin m ↦ s r • (H : Set G)).ncard) *
          mulMultisetDeck G m (setIndicator A) s =
        (k - (Set.range fun r : Fin m ↦ s r • (H : Set G)).ncard) *
          mulMultisetDeck G m (setIndicator B) s := by
    rw [← hsumA, ← hsumB, hsum_eq]
  have ht_le : (Set.range fun r : Fin m ↦ s r • (H : Set G)).ncard ≤ m := by
    rw [← Set.image_univ]
    calc
      ((fun r : Fin m ↦ s r • (H : Set G)) '' Set.univ).ncard
          ≤ (Set.univ : Set (Fin m)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = m := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hpos : 0 < k - (Set.range fun r : Fin m ↦ s r • (H : Set G)).ncard := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos hmuleq

/-- Under the coset-partition hypotheses, `A` and `B` are not `(k - 1)`-distinguishable. -/
@[to_additive not_isSetDistinguishable_of_coset_partition
  /-- Under the coset-partition hypotheses, `A` and `B` are not `(k - 1)`-distinguishable. -/]
theorem not_isMulSetDistinguishable_of_coset_partition {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) {k : ℕ} {A B : Set G}
    (A_part B_part : Fin k → Set G) (g_coset g'_coset : Fin k → G)
    (hA : A = ⋃ i : Fin k, A_part i)
    (hA_coset : ∀ i : Fin k, A_part i ⊆ g_coset i • (H : Set G))
    (hg_inj : Function.Injective fun i : Fin k ↦ g_coset i • (H : Set G))
    (hB : B = ⋃ i : Fin k, B_part i)
    (hB_coset : ∀ i : Fin k, B_part i ⊆ g'_coset i • (H : Set G))
    (hg'_inj : Function.Injective fun i : Fin k ↦ g'_coset i • (H : Set G))
    (htrans : ∀ i : Fin k, ∃ x : G, x • (A \ A_part i) = B \ B_part i) :
    ¬ IsMulSetDistinguishable G (k - 1) A B := by
  rw [isMulSetDistinguishable_iff, not_not]
  exact isMulSetIndistinguishable_of_coset_partition H A_part B_part g_coset g'_coset
    hA hA_coset hg_inj hB hB_coset hg'_inj htrans

/-! ### Reconstruction-number lower bound from subgroup coset families -/

@[to_additive exists_distinct_addCoset_reps]
private lemma exists_distinct_coset_reps {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {k : ℕ} (hindex : k ≤ H.index) :
    ∃ g_coset : Fin k → G, Function.Injective fun i : Fin k ↦ g_coset i • (H : Set G) := by
  classical
  have := Fintype.ofFinite G
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (G ⧸ H) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact hindex
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g_coset : Fin k → G := fun i ↦ (QuotientGroup.mk_surjective (e i)).choose
  have hg_spec : ∀ i : Fin k, (g_coset i : G ⧸ H) = e i :=
    fun i ↦ (QuotientGroup.mk_surjective (e i)).choose_spec
  refine ⟨g_coset, fun i j hij ↦ ?_⟩
  dsimp only at hij
  apply e.injective
  rw [← hg_spec i, ← hg_spec j, QuotientGroup.eq]
  have hmem : g_coset j ∈ g_coset i • (H : Set G) := by
    rw [hij]
    exact ⟨1, H.one_mem, mul_one _⟩
  rcases Set.mem_smul_set.mp hmem with ⟨h, hh, hEq⟩
  have hmul : (g_coset i)⁻¹ * g_coset j = h := by
    rw [← hEq, smul_eq_mul, inv_mul_cancel_left]
  rwa [hmul]

@[to_additive]
private lemma injective_subgroup_of_cosets_inter_empty {H : Type*} [Group H]
    {k : ℕ} (hk : 3 ≤ k) (H_sub : Fin k → Subgroup H) (h : Fin k → H)
    (hempty : (⋂ i : Fin k, h i • (H_sub i : Set H)) = ∅)
    (hnonempty : ∀ j : Fin k, (⋂ (i : Fin k) (_ : i ≠ j), h i • (H_sub i : Set H)).Nonempty) :
    Function.Injective H_sub := by
  intro i j hij
  by_contra hne
  have hcard_erase : 0 < ((Finset.univ.erase i).erase j).card := by
    have h1 : (Finset.univ.erase i).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have h2 : ((Finset.univ.erase i).erase j).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩), h1]
      omega
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard_erase
  have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
  have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  obtain ⟨z, hz⟩ := hnonempty r
  simp only [Set.mem_iInter] at hz
  have hzi : z ∈ h i • (H_sub i : Set H) := hz i (Ne.symm hri)
  have hzj : z ∈ h j • (H_sub j : Set H) := hz j (Ne.symm hrj)
  have hcoset_eq : h i • (H_sub i : Set H) = h j • (H_sub j : Set H) := by
    rw [← hij] at hzj ⊢
    exact (smul_subgroup_eq_of_mem hzi).symm.trans (smul_subgroup_eq_of_mem hzj)
  obtain ⟨w, hw⟩ := hnonempty j
  simp only [Set.mem_iInter] at hw
  have hw_all : w ∈ ⋂ m : Fin k, h m • (H_sub m : Set H) := by
    rw [Set.mem_iInter]
    intro m
    by_cases hmj : m = j
    · subst hmj
      rw [← hcoset_eq]
      exact hw i hne
    · exact hw m hmj
  rw [hempty] at hw_all
  exact hw_all

/-- If `k ≥ 3` and a finite abelian group `G` contains a subgroup `H` of index at least `k`
admitting `k` cosets `h i • (H_sub i : Set H)` of subgroups `H_sub i ≤ H` whose total intersection
is empty while every `(k - 1)`-fold intersection is nonempty, then `k ≤ mulGroupReconNumber G`. -/
@[to_additive le_addGroupReconNumber_of_cosets_inter_empty
  /-- If `k ≥ 3` and a finite additive abelian group `G` contains a subgroup `H` of index at least
  `k` admitting `k` cosets `h i +ᵥ (H_sub i : Set H)` of subgroups `H_sub i ≤ H` whose total
  intersection is empty while every `(k - 1)`-fold intersection is nonempty, then
  `k ≤ addGroupReconNumber G`. -/]
theorem le_mulGroupReconNumber_of_cosets_inter_empty {G : Type*} [CommGroup G] [Fintype G]
    {k : ℕ} (hk : 3 ≤ k) (H : Subgroup G) (hindex : k ≤ H.index)
    (H_sub : Fin k → Subgroup H) (h : Fin k → H)
    (hempty : (⋂ i : Fin k, h i • (H_sub i : Set H)) = ∅)
    (hnonempty : ∀ j : Fin k, (⋂ (i : Fin k) (_ : i ≠ j), h i • (H_sub i : Set H)).Nonempty) :
    k ≤ mulGroupReconNumber G := by
  classical
  have hH_inj : Function.Injective H_sub :=
    injective_subgroup_of_cosets_inter_empty hk H_sub h hempty hnonempty
  obtain ⟨g_coset, hg_inj⟩ := exists_distinct_coset_reps H hindex
  let K : Fin k → Subgroup G := fun i ↦ (H_sub i).map H.subtype
  let A_part : Fin k → Set G := fun i ↦ g_coset i • (K i : Set G)
  let B_part : Fin k → Set G := fun i ↦ (g_coset i * (h i : G)) • (K i : Set G)
  let A : Set G := ⋃ i : Fin k, A_part i
  let B : Set G := ⋃ i : Fin k, B_part i
  have hK_le : ∀ i : Fin k, (K i : Set G) ⊆ (H : Set G) := by
    intro i x hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.2
  have hA_coset : ∀ i : Fin k, A_part i ⊆ g_coset i • (H : Set G) := by
    intro i x hx
    rcases Set.mem_smul_set.mp hx with ⟨y, hy, rfl⟩
    exact ⟨y, hK_le i hy, rfl⟩
  have hB_coset : ∀ i : Fin k, B_part i ⊆ g_coset i • (H : Set G) := by
    intro i x hx
    rcases Set.mem_smul_set.mp hx with ⟨y, hy, rfl⟩
    exact ⟨(h i : G) * y, H.mul_mem (h i).2 (hK_le i hy), by simp [mul_assoc]⟩
  have htrans : ∀ i : Fin k, ∃ x : G, x • (A \ A_part i) = B \ B_part i := by
    intro i
    obtain ⟨x, hx⟩ := hnonempty i
    simp only [Set.mem_iInter] at hx
    refine ⟨(x : G), ?_⟩
    rw [iUnion_diff_part_eq rfl hA_coset hg_inj i, iUnion_diff_part_eq rfl hB_coset hg_inj i]
    have hpart_eq : ∀ j : Fin k, j ≠ i → (x : G) • A_part j = B_part j := by
      intro j hji
      have hxj : x ∈ h j • (H_sub j : Set H) := hx j hji
      have hx_mem_K : (x : G) ∈ (h j : G) • (K j : Set G) := by
        rcases Set.mem_smul_set.mp hxj with ⟨y, hy, hyEq⟩
        refine ⟨(y : G), ⟨y, hy, rfl⟩, ?_⟩
        exact congrArg Subtype.val hyEq
      have hxK : (x : G) • (K j : Set G) = (h j : G) • (K j : Set G) :=
        smul_subgroup_eq_of_mem hx_mem_K
      change (x : G) • (g_coset j • (K j : Set G)) = (g_coset j * (h j : G)) • (K j : Set G)
      rw [← mul_smul, mul_comm (x : G) (g_coset j), mul_smul, hxK, ← mul_smul]
    ext y
    simp only [Set.mem_smul_set, Set.mem_iUnion]
    constructor
    · rintro ⟨z, ⟨j, hji, hz⟩, rfl⟩
      refine ⟨j, hji, ?_⟩
      rw [← hpart_eq j hji]
      exact Set.smul_mem_smul_set hz
    · rintro ⟨j, hji, hy⟩
      rw [← hpart_eq j hji] at hy
      rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨j, hji, hz⟩, rfl⟩
  have hind : IsMulSetIndistinguishable G (k - 1) A B :=
    isMulSetIndistinguishable_of_coset_partition H A_part B_part g_coset g_coset
      rfl hA_coset hg_inj rfl hB_coset hg_inj htrans
  have hnot_trans : ¬ ∃ g : G, g • A = B := by
    rintro ⟨g, hg⟩
    have hcoset_hit : ∀ i : Fin k, g • A_part i = B_part i := by
      intro i
      have hgi_mem : g * g_coset i ∈ B := by
        rw [← hg]
        refine Set.smul_mem_smul_set ?_
        exact Set.mem_iUnion.mpr ⟨i, ⟨1, (K i).one_mem, mul_one _⟩⟩
      rcases Set.mem_iUnion.mp hgi_mem with ⟨j, hj⟩
      have hcoset_map : g • (g_coset i • (H : Set G)) = g_coset j • (H : Set G) := by
        rw [← mul_smul]
        exact smul_subgroup_eq_of_mem (hB_coset j hj)
      have hsub1 : g • A_part i ⊆ B_part j := by
        intro y hy
        rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
        have hyB : g * z ∈ B := hg ▸ Set.smul_mem_smul_set (Set.mem_iUnion.mpr ⟨i, hz⟩)
        have hyC : g * z ∈ g_coset j • (H : Set G) := by
          rw [← hcoset_map]
          exact Set.smul_mem_smul_set (hA_coset i hz)
        rcases Set.mem_iUnion.mp hyB with ⟨m, hm⟩
        have hmj : m = j := by
          by_contra hne
          exact Set.disjoint_left.mp
            (disjoint_smul_subgroup_of_ne fun hEq ↦ hne (hg_inj hEq)) (hB_coset m hm) hyC
        exact hmj ▸ hm
      have hsub2 : B_part j ⊆ g • A_part i := by
        intro y hy
        have hginv : g⁻¹ • B = A := by rw [← hg, inv_smul_smul]
        have hyA : g⁻¹ * y ∈ A := hginv ▸ Set.smul_mem_smul_set (Set.mem_iUnion.mpr ⟨j, hy⟩)
        have hyC : g⁻¹ * y ∈ g_coset i • (H : Set G) := by
          have hcoset_inv : g⁻¹ • (g_coset j • (H : Set G)) = g_coset i • (H : Set G) := by
            rw [← hcoset_map, inv_smul_smul]
          rw [← hcoset_inv]
          exact Set.smul_mem_smul_set (hB_coset j hy)
        rcases Set.mem_iUnion.mp hyA with ⟨m, hm⟩
        have hmi : m = i := by
          by_contra hne
          exact Set.disjoint_left.mp
            (disjoint_smul_subgroup_of_ne fun hEq ↦ hne (hg_inj hEq)) (hA_coset m hm) hyC
        have hmem_i : g⁻¹ * y ∈ A_part i := hmi ▸ hm
        exact ⟨g⁻¹ * y, hmem_i, by simp⟩
      have hAB_eq : g • A_part i = B_part j := Set.Subset.antisymm hsub1 hsub2
      have hK_eq : K i = K j := by
        have hAB' : (g * g_coset i) • (K i : Set G) = (g_coset j * (h j : G)) • (K j : Set G) := by
          simpa [A_part, B_part, mul_smul] using hAB_eq
        exact subgroup_eq_of_smul_eq hAB'
      have hij : i = j := by
        apply hH_inj
        exact Subgroup.map_injective H.subtype_injective hK_eq
      exact hij ▸ hAB_eq
    have hg_mem_coset : ∀ i : Fin k, g ∈ (h i : G) • (K i : Set G) := by
      intro i
      have hi : g_coset i • (g • (K i : Set G)) = g_coset i • ((h i : G) • (K i : Set G)) := by
        calc
          g_coset i • (g • (K i : Set G)) = (g_coset i * g) • (K i : Set G) :=
            (mul_smul _ _ _).symm
          _ = (g * g_coset i) • (K i : Set G) := by rw [mul_comm]
          _ = g • A_part i := mul_smul _ _ _
          _ = B_part i := hcoset_hit i
          _ = g_coset i • ((h i : G) • (K i : Set G)) := mul_smul _ _ _
      have hcancel : g • (K i : Set G) = (h i : G) • (K i : Set G) := by
        have := congrArg ((g_coset i)⁻¹ • ·) hi
        simpa [inv_smul_smul] using this
      rw [← hcancel]
      exact ⟨1, (K i).one_mem, mul_one g⟩
    have hgH : g ∈ H := by
      have h0 := hg_mem_coset ⟨0, by omega⟩
      rcases Set.mem_smul_set.mp h0 with ⟨y, hy, rfl⟩
      exact H.mul_mem (h ⟨0, by omega⟩).2 (hK_le ⟨0, by omega⟩ hy)
    have hmem_inter : (⟨g, hgH⟩ : H) ∈ ⋂ i : Fin k, h i • (H_sub i : Set H) := by
      rw [Set.mem_iInter]
      intro i
      rcases Set.mem_smul_set.mp (hg_mem_coset i) with ⟨_, ⟨y, hy, rfl⟩, hEq⟩
      refine ⟨y, hy, ?_⟩
      exact Subtype.ext hEq
    rw [hempty] at hmem_inter
    exact hmem_inter
  rw [mulGroupReconNumber_def, le_mulReconNumber_iff (by omega : 1 ≤ k)]
  exact ⟨A, B, hind, hnot_trans⟩

/-! ### Coset family in the binary hypercube `ℤ₂^{k - 1}` -/

/-- For `k ≥ 2`, the hypercube `ℤ₂^{k - 1}` contains `k` cosets of additive subgroups whose total
intersection is empty, while the intersection of any `k - 1` of them is nonempty. -/
theorem exists_hypercube_cosets_inter_empty {k : ℕ} (hk : 2 ≤ k) :
    ∃ (H_sub : Fin k → AddSubgroup (Hypercube (k - 1))) (h : Fin k → Hypercube (k - 1)),
      (⋂ i : Fin k, h i +ᵥ (H_sub i : Set (Hypercube (k - 1)))) = ∅ ∧
      ∀ j : Fin k,
        (⋂ (i : Fin k) (_ : i ≠ j), h i +ᵥ (H_sub i : Set (Hypercube (k - 1)))).Nonempty := by
  let H_sub : Fin k → AddSubgroup (Hypercube (k - 1)) := fun i ↦
    if hi0 : i.1 = 0 then
      { carrier := {x : Hypercube (k - 1) | x ⟨0, by omega⟩ = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change a ⟨0, by omega⟩ + b ⟨0, by omega⟩ = 0
          rw [ha, hb, add_zero]
        zero_mem' := rfl
        neg_mem' := fun {a} ha ↦ by
          change -a ⟨0, by omega⟩ = 0
          rw [ha, neg_zero] }
    else if hik : i.1 < k - 1 then
      { carrier := {x : Hypercube (k - 1) | x ⟨i.1 - 1, by omega⟩ = x ⟨i.1, hik⟩}
        add_mem' := fun {a b} ha hb ↦ by
          change a ⟨i.1 - 1, by omega⟩ + b ⟨i.1 - 1, by omega⟩ =
            a ⟨i.1, hik⟩ + b ⟨i.1, hik⟩
          rw [ha, hb]
        zero_mem' := rfl
        neg_mem' := fun {a} ha ↦ by
          change -a ⟨i.1 - 1, by omega⟩ = -a ⟨i.1, hik⟩
          rw [ha] }
    else
      { carrier := {x : Hypercube (k - 1) | x ⟨k - 2, by omega⟩ = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change a ⟨k - 2, by omega⟩ + b ⟨k - 2, by omega⟩ = 0
          rw [ha, hb, add_zero]
        zero_mem' := rfl
        neg_mem' := fun {a} ha ↦ by
          change -a ⟨k - 2, by omega⟩ = 0
          rw [ha, neg_zero] }
  let h : Fin k → Hypercube (k - 1) := fun i ↦
    if i.1 = k - 1 then (fun _ ↦ 1) else 0
  have hmem_zero : ∀ x : Hypercube (k - 1),
      x ∈ h ⟨0, by omega⟩ +ᵥ (H_sub ⟨0, by omega⟩ : Set (Hypercube (k - 1))) ↔
        x ⟨0, by omega⟩ = 0 := by
    intro x
    have h0 : h ⟨0, by omega⟩ = 0 := by simp [h]; omega
    rw [h0, zero_vadd]
    change x ∈ (H_sub ⟨0, by omega⟩ : Set (Hypercube (k - 1))) ↔ _
    simp [H_sub]
  have hmem_mid : ∀ (i : Fin k) (hi0 : i.1 ≠ 0) (hik : i.1 < k - 1) (x : Hypercube (k - 1)),
      x ∈ h i +ᵥ (H_sub i : Set (Hypercube (k - 1))) ↔
        x ⟨i.1 - 1, by omega⟩ = x ⟨i.1, hik⟩ := by
    intro i hi0 hik x
    have hi_h : h i = 0 := by simp [h]; omega
    rw [hi_h, zero_vadd]
    change x ∈ (H_sub i : Set (Hypercube (k - 1))) ↔ _
    simp [H_sub, hi0, hik]
  have hmem_last : ∀ x : Hypercube (k - 1),
      x ∈ h ⟨k - 1, by omega⟩ +ᵥ (H_sub ⟨k - 1, by omega⟩ : Set (Hypercube (k - 1))) ↔
        x ⟨k - 2, by omega⟩ = 1 := by
    intro x
    have hlast_h : h ⟨k - 1, by omega⟩ = (fun _ ↦ 1) := by simp [h]
    have hlast_H : (H_sub ⟨k - 1, by omega⟩ : Set (Hypercube (k - 1))) =
        {y : Hypercube (k - 1) | y ⟨k - 2, by omega⟩ = 0} := by
      have hne0 : k - 1 ≠ 0 := by omega
      ext y
      simp [H_sub, hne0]
    rw [hlast_h, hlast_H]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (1 : ZMod 2) + y ⟨k - 2, by omega⟩ = 1
      rw [hy, add_zero]
    · intro hx
      refine ⟨x - (fun _ ↦ 1), ?_, ?_⟩
      · change x ⟨k - 2, by omega⟩ - 1 = 0
        rw [hx, sub_self]
      · ext r
        change (1 : ZMod 2) + (x r - 1) = x r
        abel
  refine ⟨H_sub, h, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hx_zero : ∀ m : ℕ, (hm : m < k - 1) → x ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        exact (hmem_zero x).mp (hall ⟨0, by omega⟩)
      | succ m ih =>
        intro hm
        have hstep := (hmem_mid ⟨m + 1, by omega⟩ (Nat.succ_ne_zero m) hm x).mp
          (hall ⟨m + 1, by omega⟩)
        simpa [ih (by omega)] using hstep.symm
    have h0 : x ⟨k - 2, by omega⟩ = 0 := hx_zero (k - 2) (by omega)
    have h1 : x ⟨k - 2, by omega⟩ = 1 := (hmem_last x).mp (hall ⟨k - 1, by omega⟩)
    have : (0 : ZMod 2) = 1 := h0.symm.trans h1
    exact zero_ne_one this
  · intro j
    let x : Hypercube (k - 1) := fun r ↦ if r.1 < j.1 then 0 else 1
    refine ⟨x, ?_⟩
    rw [Set.mem_iInter]
    intro i
    rw [Set.mem_iInter]
    intro hij
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hmem_zero]
      have hjpos : 0 < j.1 := by
        have : j.1 ≠ 0 := fun h0 ↦ hij (Fin.ext (hi0.trans h0.symm))
        omega
      simp [x, hjpos]
    · by_cases hik : i.1 < k - 1
      · rw [hmem_mid i hi0 hik]
        have hne : i.1 ≠ j.1 := fun hEq ↦ hij (Fin.ext hEq)
        by_cases hlt : i.1 < j.1
        · have hlt1 : i.1 - 1 < j.1 := by omega
          simp [x, hlt, hlt1]
        · have hge1 : ¬ (i.1 - 1 < j.1) := by omega
          simp [x, hlt, hge1]
      · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (show i.1 = k - 1 by omega)
        rw [hi_eq, hmem_last]
        have hjlt : j.1 < k - 1 := by
          have hne : j.1 ≠ k - 1 := fun hEq ↦ hij (hi_eq.trans (Fin.ext hEq.symm))
          omega
        have hnlt : ¬ (k - 2 < j.1) := by omega
        simp [x, hnlt]

/-! ### Lower bound for `hypercubeReconNumber` -/

@[to_additive isSetIndistinguishable_one_of_ncard_eq]
private lemma isMulSetIndistinguishable_one_of_ncard_eq {G : Type*} [Group G] [Fintype G]
    {T₁ T₂ : Set G} (hcard : T₁.ncard = T₂.ncard) :
    IsMulSetIndistinguishable G 1 T₁ T₂ := by
  classical
  rw [isMulSetIndistinguishable_iff_isMulMultisetIndistinguishable_setIndicator,
    isMulMultisetIndistinguishable_def]
  intro i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · funext s
    rw [mulMultisetDeck_zero, mulMultisetDeck_zero]
  · funext s
    have hcnt : ∀ T : Set G, mulMultisetDeck G 1 (setIndicator T) s = T.ncard := by
      intro T
      rw [mulMultisetDeck_setIndicator_apply, ← Nat.card_coe_set_eq]
      refine Nat.card_congr ?_
      refine
        { toFun := fun g ↦ ⟨g.1 * s 0, g.2 (Set.smul_mem_smul_set (Set.mem_range_self 0))⟩
          invFun := fun x ↦ ⟨x.1 * (s 0)⁻¹, by
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            have hj : j = 0 := Subsingleton.elim j 0
            subst hj
            simp [mul_assoc]⟩
          left_inv := fun g ↦ Subtype.ext (by simp [mul_assoc])
          right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc]) }
    rw [hcnt T₁, hcnt T₂, hcard]

/-- The reconstruction number of any binary hypercube `ℤ₂ⁿ` is at least `1`. -/
theorem one_le_hypercubeReconNumber (n : ℕ) : 1 ≤ hypercubeReconNumber n := by
  rw [hypercubeReconNumber_def, addGroupReconNumber_def, le_reconNumber_iff le_rfl]
  refine ⟨∅, {0}, isSetIndistinguishable_zero ∅ {0}, ?_⟩
  rintro ⟨g, hg⟩
  have hmem : (0 : Hypercube n) ∈ g +ᵥ (∅ : Set (Hypercube n)) := by
    rw [hg]
    exact Set.mem_singleton 0
  simp at hmem

/-- For `n ≥ 2`, the reconstruction number of the binary hypercube `ℤ₂ⁿ` is at least `2`. -/
theorem two_le_hypercubeReconNumber {n : ℕ} (hn : 2 ≤ n) : 2 ≤ hypercubeReconNumber n := by
  rw [hypercubeReconNumber_def, addGroupReconNumber_def, le_reconNumber_iff (by omega : 1 ≤ 2)]
  let a : Hypercube n := Pi.single ⟨0, by omega⟩ 1
  let b : Hypercube n := Pi.single ⟨1, by omega⟩ 1
  have ha0 : a ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [a] at this
  have hb0 : b ≠ 0 := by
    intro h
    have := congrFun h ⟨1, by omega⟩
    simp [b] at this
  have hab : a ≠ b := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [a, b] at this
  refine ⟨({0, a} : Set (Hypercube n)), ({0, b} : Set (Hypercube n)), ?_, ?_⟩
  · apply isSetIndistinguishable_one_of_ncard_eq
    rw [Set.ncard_pair ha0.symm, Set.ncard_pair hb0.symm]
  · rintro ⟨g, hg⟩
    have hg0 : g ∈ ({0, b} : Set (Hypercube n)) := by
      rw [← hg]
      exact ⟨0, Set.mem_insert 0 {a}, add_zero g⟩
    have hga : g + a ∈ ({0, b} : Set (Hypercube n)) := by
      rw [← hg]
      exact ⟨a, Set.mem_insert_of_mem 0 (Set.mem_singleton a), rfl⟩
    rcases hg0 with rfl | rfl
    · rw [zero_add] at hga
      rcases hga with h0 | hEq
      · exact ha0 h0
      · exact hab hEq
    · rcases hga with h0 | hEq
      · have h0' := congrFun h0 ⟨0, by omega⟩
        simp [a, b] at h0'
      · have hEq' := congrFun hEq ⟨0, by omega⟩
        simp [a, b] at hEq'

/-- If positive integers `n` and `k` satisfy `k ≤ 2^(n + 1 - k)`, then the reconstruction number of
the `n`-dimensional binary hypercube `ℤ₂ⁿ` is at least `k`. -/
theorem le_hypercubeReconNumber_of_le_two_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : k ≤ 2 ^ (n + 1 - k)) :
    k ≤ hypercubeReconNumber n := by
  have hkn : k ≤ n := le_of_le_two_pow_add_one_sub hn h
  by_cases hk1 : k = 1
  · subst hk1
    exact one_le_hypercubeReconNumber n
  by_cases hk2 : k = 2
  · subst hk2
    exact two_le_hypercubeReconNumber hkn
  have hk3 : 3 ≤ k := by omega
  let H : AddSubgroup (Hypercube n) :=
    { carrier := {x : Hypercube n | ∀ j : Fin n, k - 1 ≤ j.1 → x j = 0}
      add_mem' := fun {a b} ha hb j hj ↦ by
        change a j + b j = 0
        rw [ha j hj, hb j hj, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      neg_mem' := fun {a} ha j hj ↦ by
        change -a j = 0
        rw [ha j hj, neg_zero] }
  let e : Hypercube (k - 1) ≃+ H :=
    { toFun := fun x ↦ ⟨fun j ↦ if hj : j.1 < k - 1 then x ⟨j.1, hj⟩ else 0, by
        intro j hj
        simp [Nat.not_lt.mpr hj]⟩
      invFun := fun y i ↦ y.1 ⟨i.1, by omega⟩
      left_inv := fun x ↦ by
        ext i
        simp [i.2]
      right_inv := fun y ↦ by
        ext j
        by_cases hj : j.1 < k - 1
        · simp [hj]
        · simp [hj, y.2 j (Nat.le_of_not_lt hj)]
      map_add' := fun x y ↦ by
        ext j
        by_cases hj : j.1 < k - 1 <;> simp [hj] }
  have hcard_H : Nat.card H = 2 ^ (k - 1) := by
    rw [Nat.card_congr e.toEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hcard_G : Nat.card (Hypercube n) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hindex_eq : H.index = 2 ^ (n + 1 - k) := by
    have hlag : H.index * Nat.card H = Nat.card (Hypercube n) := H.index_mul_card
    rw [hcard_H, hcard_G] at hlag
    have hexp : 2 ^ n = 2 ^ (n + 1 - k) * 2 ^ (k - 1) := by
      rw [← pow_add, show (n + 1 - k) + (k - 1) = n by omega]
    rw [hexp] at hlag
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (k - 1)) hlag
  have hindex : k ≤ H.index := by
    rw [hindex_eq]
    exact h
  obtain ⟨H_sub, hshift, hempty, hnonempty⟩ :=
    exists_hypercube_cosets_inter_empty (by omega : 2 ≤ k)
  let H_sub' : Fin k → AddSubgroup H := fun i ↦ (H_sub i).map e.toAddMonoidHom
  let hshift' : Fin k → H := fun i ↦ e (hshift i)
  have hcoset_img : ∀ i : Fin k,
      hshift' i +ᵥ (H_sub' i : Set H) =
        e '' (hshift i +ᵥ (H_sub i : Set (Hypercube (k - 1)))) := by
    intro i
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨hshift i + z, ⟨z, hz, rfl⟩, ?_⟩
      exact map_add e (hshift i) z
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨e z, ⟨z, hz, rfl⟩, (map_add e (hshift i) z).symm⟩
  have hempty' : (⋂ i : Fin k, hshift' i +ᵥ (H_sub' i : Set H)) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hy : e.symm y ∈ ⋂ i : Fin k, hshift i +ᵥ (H_sub i : Set (Hypercube (k - 1))) := by
      rw [Set.mem_iInter]
      intro i
      have hi := hall i
      rw [hcoset_img i] at hi
      rcases hi with ⟨x, hx, hxy⟩
      simpa [← hxy] using hx
    rw [hempty] at hy
    exact hy
  have hnonempty' : ∀ j : Fin k,
      (⋂ (i : Fin k) (_ : i ≠ j), hshift' i +ᵥ (H_sub' i : Set H)).Nonempty := by
    intro j
    obtain ⟨x, hx⟩ := hnonempty j
    simp only [Set.mem_iInter] at hx
    refine ⟨e x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hij
    rw [hcoset_img i]
    exact ⟨x, hx i hij, rfl⟩
  rw [hypercubeReconNumber_def]
  exact le_addGroupReconNumber_of_cosets_inter_empty hk3 H hindex H_sub' hshift' hempty' hnonempty'

/-- If positive integers `n` and `k` satisfy `(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)`, then the
reconstruction number of the `n`-dimensional binary hypercube `ℤ₂ⁿ` is at least `k`. -/
theorem le_hypercubeReconNumber_of_le_two_zpow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ))) :
    k ≤ hypercubeReconNumber n :=
  le_hypercubeReconNumber_of_le_two_pow hn hk ((le_two_zpow_iff_le_two_pow hn hk).mp h)

end Papers.arxiv_1607_05675

end
