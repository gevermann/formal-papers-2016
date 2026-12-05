module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Andreev, "A translation of
   \"Verallgemeinerung des Sylow'schen Satzes\" by F. G. Frobenius", arXiv:1608.08813 (v1),
   https://arxiv.org/abs/1608.08813, DOI: https://doi.org/10.3931/e-rara-18880. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_1608_08813.PGroupNormal
public import Papers.arxiv_1608_08813.PowerSolutions

import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.FinCases

/-!
# Cauchy Counts, Sylow Existence, and Frobenius's Sylow Counting Congruences

This module formalizes the Introduction, Section 3, and Section 4 of F. G. Frobenius's 1895 paper
*Verallgemeinerung des Sylow'schen Satzes* (in R. Andreev's English translation,
`arXiv:1608.08813v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 3 (Cauchy element count and Sylow subgroup tower construction)**:
  - `Papers.arxiv_1608_08813.exists_pos_mul_sub_one_eq_natCard_orderSlice_prime`
  - `Papers.arxiv_1608_08813.exists_orderOf_eq_prime`
  - `Papers.arxiv_1608_08813.exists_subgroup_card_prime_pow_and_succ`
  - `Papers.arxiv_1608_08813.exists_subgroup_card_prime_pow`
  - `Papers.arxiv_1608_08813.exists_subgroup_le_card_prime_pow_succ`
- **Section 4, Equations `(1.)`, `(4.)`, `(5.)` and Introduction**:
  - `Papers.arxiv_1608_08813.natCard_subgroup_card_eq_prime_modEq_one` (`\label{e:4-1}`)
  - `Papers.arxiv_1608_08813.exists_natCard_orderSlice_prime_eq_pred_mul`
  - `Papers.arxiv_1608_08813.sum_card_filter_le_eq_sum_card_filter_ge`
  - `Papers.arxiv_1608_08813.sum_subgroups_card_le_eq_sum_subgroups_card_ge` (`\label{e:4-4}`)
  - `Papers.arxiv_1608_08813.natCard_subgroup_le_card_eq_prime_pow_succ_modEq_one`
    (`\label{e:4-5}`)
- **Section 4 Lemma and Theorems I–II (`\label{t:4-1}`, `\label{t:4-2}`)**:
  - `Papers.arxiv_1608_08813.natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one`
  - `Papers.arxiv_1608_08813.natCard_subgroup_card_eq_prime_pow_modEq_one`
  - `Papers.arxiv_1608_08813.exists_mul_add_one_eq_natCard_subgroup_card_eq_prime_pow`
  - `Papers.arxiv_1608_08813.natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one`
  - `Papers.arxiv_1608_08813.natCard_subgroup_le_card_eq_prime_pow_modEq_one`
  - `Papers.arxiv_1608_08813.exists_mul_add_one_eq_natCard_subgroup_le_card_eq_prime_pow`
- **Introduction ($\kappa = \lambda$ Sylow conjugacy/divisibility vs $\kappa < \lambda$ failure)**:
  - `Papers.arxiv_1608_08813.sylow_conj_and_card_dvd_of_highest_prime_pow`
  - `Papers.arxiv_1608_08813.dihedralGroup_four_counterexample_kappa_lt_lambda`

## Source correspondence

* Section 3 (`main.tex:1156-1255`): `exists_pos_mul_sub_one_eq_natCard_orderSlice_prime`,
  `exists_orderOf_eq_prime`, `exists_subgroup_card_prime_pow_and_succ`,
  `exists_subgroup_card_prime_pow`, `exists_subgroup_le_card_prime_pow_succ`.
* Section 4, Eq. `(1.)` (`\label{e:4-1}`, `main.tex:1276-1293`) & Intro (`main.tex:132-135`):
  `natCard_subgroup_card_eq_prime_modEq_one`, `exists_natCard_orderSlice_prime_eq_pred_mul`.
* Section 4, Eqs. `(4.)`, `(5.)` (`\label{e:4-4}`, `\label{e:4-5}`, `main.tex:1297-1382`):
  `sum_card_filter_le_eq_sum_card_filter_ge`, `sum_subgroups_card_le_eq_sum_subgroups_card_ge`,
  `natCard_subgroup_le_card_eq_prime_pow_succ_modEq_one`.
* Section 4, Lemma & Theorem I (`\label{t:4-1}`, `main.tex:1261-1272`, `1386-1445`):
  `natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one`,
  `natCard_subgroup_card_eq_prime_pow_modEq_one`,
  `exists_mul_add_one_eq_natCard_subgroup_card_eq_prime_pow`.
* Section 4, Theorem II (`\label{t:4-2}`, `main.tex:1448-1470`):
  `natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one`,
  `natCard_subgroup_le_card_eq_prime_pow_modEq_one`,
  `exists_mul_add_one_eq_natCard_subgroup_le_card_eq_prime_pow`.
* Introduction (`main.tex:161-174`): `sylow_conj_and_card_dvd_of_highest_prime_pow`,
  `dihedralGroup_four_counterexample_kappa_lt_lambda`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_1608_08813

/-! ### 1. Section 3: Cauchy's Count and Frobenius's Conjugacy-Class Sylow Proof -/

private lemma natCard_powSolSet_prime_eq_one_add_orderSlice {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) :
    Nat.card {x : H | x ^ p = 1} = 1 + Nat.card {x : H | orderOf x = p} := by
  have hpart : ({x : H | x ^ p = 1} : Set H) =
      {x : H | orderOf x = 1} ∪ {x : H | orderOf x = p} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, ← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_prime hp
  have hdisj : Disjoint ({x : H | orderOf x = 1} : Set H) {x : H | orderOf x = p} := by
    rw [Set.disjoint_left]
    intro x h1 hp'
    exact hp.ne_one (hp'.symm.trans h1)
  have hone : ({x : H | orderOf x = 1} : Set H) = {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, orderOf_eq_one_iff]
  rw [hpart, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hone, Set.ncard_singleton, Nat.card_coe_set_eq]

/-- **Section 3 (Cauchy element count)** (`main.tex:1159-1165`): If a prime $p$ divides the order
of a finite group $H$, then the number of elements of order $p$ in $H$ has the form $m p - 1$ for
a positive integer $m > 0$. -/
theorem exists_pos_mul_sub_one_eq_natCard_orderSlice_prime {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    ∃ m : ℕ, 0 < m ∧ Nat.card {x : H | orderOf x = p} = m * p - 1 := by
  obtain ⟨m, hm_pos, hm_eq⟩ := exists_pos_mul_eq_natCard_powSolSet hdvd
  rw [natCard_powSolSet_prime_eq_one_add_orderSlice hp] at hm_eq
  exact ⟨m, hm_pos, by omega⟩

/-- **Section 3 (Cauchy's theorem)** (`main.tex:1159-1165`): Any finite group whose order is
divisible by a prime $p$ contains an element of order $p$. -/
theorem exists_orderOf_eq_prime {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    ∃ x : H, orderOf x = p := by
  obtain ⟨m, hm_pos, hcard⟩ := exists_pos_mul_sub_one_eq_natCard_orderSlice_prime hp hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hmp2 : 2 ≤ m * p := by nlinarith
  have hpos : 0 < Nat.card {x : H | orderOf x = p} := by rw [hcard]; omega
  obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨x, hx⟩

private lemma natCard_comap_mk'_map_subtype {H : Type*} [Group H]
    (G : Subgroup H) (N : Subgroup G) [N.Normal] (Q : Subgroup (G ⧸ N)) :
    Nat.card ((Q.comap (QuotientGroup.mk' N)).map G.subtype) = Nat.card Q * Nat.card N := by
  rw [Subgroup.card_map_of_injective G.subtype_injective]
  let ψ : Q.comap (QuotientGroup.mk' N) →* Q :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' N x.1, x.2⟩
      map_one' := Subtype.ext (QuotientGroup.mk' N).map_one
      map_mul' := fun x y ↦ Subtype.ext ((QuotientGroup.mk' N).map_mul x.1 y.1) }
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hker : ψ.ker = N.subgroupOf (Q.comap (QuotientGroup.mk' N)) := by
    ext ⟨x, hx⟩
    simp only [ψ, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
      Subgroup.coe_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hker_le : N ≤ Q.comap (QuotientGroup.mk' N) := fun _ hx ↦
    Subgroup.ker_le_comap (QuotientGroup.mk' N) Q ((QuotientGroup.ker_mk' N).symm ▸ hx)
  have hker_card : Nat.card ψ.ker = Nat.card N := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le).toEquiv
  have hquot : Nat.card ((Q.comap (QuotientGroup.mk' N)) ⧸ ψ.ker) = Nat.card Q :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv
  rw [← ψ.ker.index_mul_card, ψ.ker.index_eq_card, hquot, hker_card]

private lemma not_dvd_natCard_orderSlice_prime {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    ¬ p ∣ Nat.card {x : H | orderOf x = p} := by
  obtain ⟨m, hm_pos, hcard⟩ := exists_pos_mul_sub_one_eq_natCard_orderSlice_prime hp hdvd
  rw [hcard]
  intro hp_dvd
  have hmp1 : 1 ≤ m * p := by have hp2 : 2 ≤ p := hp.two_le; nlinarith
  have h1 : m * p - (m * p - 1) = 1 := by omega
  have hdvd1 : p ∣ m * p - (m * p - 1) := Nat.dvd_sub (dvd_mul_left p m) hp_dvd
  rw [h1] at hdvd1
  exact hp.not_dvd_one hdvd1

private lemma natCard_orbit_conjAct_elem {H : Type*} [Group H] (x : H) :
    Nat.card (MulAction.orbit (ConjAct H) x) = (Subgroup.centralizer ({x} : Set H)).index := by
  have hcomap : Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct H) x) = Subgroup.centralizer ({x} : Set H) := by
    ext g
    change ConjAct.toConjAct g • x = x ↔ ∀ y ∈ ({x} : Set H), y * g = g * y
    rw [ConjAct.toConjAct_smul]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h ↦ (mul_inv_eq_iff_eq_mul.mp h).symm, fun h ↦ mul_inv_eq_iff_eq_mul.mpr h.symm⟩
  have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct H) x)).index =
      (MulAction.stabilizer (ConjAct H) x).index :=
    Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct H) x)).trans
    ((Subgroup.index_eq_card (MulAction.stabilizer (ConjAct H) x)).symm.trans
      (hidx.symm.trans (congrArg Subgroup.index hcomap)))

private lemma exists_orderOf_eq_prime_not_dvd_index_centralizer {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    ∃ x : H, orderOf x = p ∧ ¬ p ∣ (Subgroup.centralizer ({x} : Set H)).index := by
  classical
  let _ := Fintype.ofFinite H
  let Ω : Finset H := Finset.univ.filter fun x : H ↦ orderOf x = p
  have hΩ_card : Ω.card = Nat.card {x : H | orderOf x = p} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext; simp [Ω]
  have hndvd : ¬ p ∣ Ω.card := hΩ_card ▸ not_dvd_natCard_orderSlice_prime hp hdvd
  let orbSet : Finset (MulAction.orbitRel.Quotient (ConjAct H) H) :=
    Ω.image (Quotient.mk (MulAction.orbitRel (ConjAct H) H))
  have hmaps : ∀ x ∈ Ω, Quotient.mk (MulAction.orbitRel (ConjAct H) H) x ∈ orbSet :=
    fun x hx ↦ Finset.mem_image_of_mem _ hx
  have hsum : Ω.card = ∑ ω ∈ orbSet, (Ω.filter fun x ↦
      Quotient.mk (MulAction.orbitRel (ConjAct H) H) x = ω).card := by
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ 1)).symm
  by_contra! hall
  apply hndvd
  rw [hsum]
  refine Finset.dvd_sum fun ω hω ↦ ?_
  obtain ⟨x, hxΩ, rfl⟩ := Finset.mem_image.mp hω
  have hx_ord : orderOf x = p := (Finset.mem_filter.mp hxΩ).2
  have hmem_fib : ∀ y, y ∈ (Ω.filter fun y ↦
      Quotient.mk (MulAction.orbitRel (ConjAct H) H) y =
        Quotient.mk (MulAction.orbitRel (ConjAct H) H) x) ↔
      y ∈ MulAction.orbit (ConjAct H) x := fun y ↦ by
    simp only [Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply]
    refine ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨g, hg⟩⟩⟩
    dsimp only at hg
    rw [← hg, ConjAct.smul_def]
    exact ((MulAut.conj (ConjAct.ofConjAct g)).orderOf_eq x).trans hx_ord
  have hcard_fib : (Ω.filter fun y ↦
      Quotient.mk (MulAction.orbitRel (ConjAct H) H) y =
        Quotient.mk (MulAction.orbitRel (ConjAct H) H) x).card =
      (Subgroup.centralizer ({x} : Set H)).index := by
    rw [← natCard_orbit_conjAct_elem x, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
  rw [hcard_fib]
  exact hall x hx_ord

section SylowConjugacyClassProof

universe u

private lemma frobenius_sylow_aux :
    ∀ h : ℕ, ∀ {H : Type u} [Group H] [Finite H], Nat.card H = h →
      ∀ {p lam κ : ℕ}, p.Prime → p ^ lam ∣ Nat.card H → ¬ p ^ (lam + 1) ∣ Nat.card H →
        κ ≤ lam →
        ∃ P : Subgroup H, Nat.card P = p ^ κ ∧
          (κ < lam → ∃ Q : Subgroup H, Nat.card Q = p ^ (κ + 1) ∧ P ≤ Q) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro H _ _ hH p lam κ hp hlam hmax hκ
    rcases Nat.eq_zero_or_pos κ with rfl | hκ_pos
    · refine ⟨⊥, by simp, fun h0 ↦ ?_⟩
      have hp_dvd : p ∣ Nat.card H := (pow_one p ▸ pow_dvd_pow p h0).trans hlam
      obtain ⟨x, hx⟩ := exists_orderOf_eq_prime hp hp_dvd
      exact ⟨Subgroup.zpowers x, by rw [pow_one, Nat.card_zpowers, hx], bot_le⟩
    · have hlam_pos : 1 ≤ lam := Nat.le_trans hκ_pos hκ
      have hp_dvd : p ∣ Nat.card H := (pow_one p ▸ pow_dvd_pow p hlam_pos).trans hlam
      obtain ⟨x, hx_ord, hx_idx⟩ := exists_orderOf_eq_prime_not_dvd_index_centralizer hp hp_dvd
      let G := Subgroup.centralizer ({x} : Set H)
      have hx_mem : x ∈ G := Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
      let x₀ : G := ⟨x, hx_mem⟩
      let P₀ : Subgroup G := Subgroup.zpowers x₀
      have hP₀_cent : P₀ ≤ Subgroup.center G := by
        rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
        intro y; ext
        exact (Subgroup.mem_centralizer_iff.mp y.2 x rfl).symm
      let _ : P₀.Normal := Subgroup.normal_of_le_center hP₀_cent
      have hP₀_card : Nat.card P₀ = p := by
        rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hx_ord]
      have hlam_G : p ^ lam ∣ Nat.card G := by
        have hmul := Subgroup.index_mul_card G
        rw [← hmul] at hlam
        exact ((hp.coprime_iff_not_dvd.mpr hx_idx).pow_left lam).dvd_of_dvd_mul_left hlam
      have hquot_card_mul : Nat.card (G ⧸ P₀) * p = Nat.card G := by
        rw [← hP₀_card, ← P₀.index_eq_card, P₀.index_mul_card]
      have hquot_lt : Nat.card (G ⧸ P₀) < h := by
        have hG_le : Nat.card G ≤ Nat.card H :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card G)
        have hq_pos : 0 < Nat.card (G ⧸ P₀) := Nat.card_pos
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hlam_quot : p ^ (lam - 1) ∣ Nat.card (G ⧸ P₀) := by
        have h1 : p ^ (lam - 1) * p ∣ Nat.card (G ⧸ P₀) * p := by
          rw [← pow_succ, Nat.sub_add_cancel hlam_pos, hquot_card_mul]
          exact hlam_G
        exact (Nat.mul_dvd_mul_iff_right hp.pos).mp h1
      have hmax_quot : ¬ p ^ ((lam - 1) + 1) ∣ Nat.card (G ⧸ P₀) := by
        rw [Nat.sub_add_cancel hlam_pos]
        intro hdvd
        apply hmax
        have h1 : p ^ (lam + 1) ∣ Nat.card G := by
          rw [pow_succ, ← hquot_card_mul]
          exact mul_dvd_mul_right hdvd p
        exact h1.trans (Subgroup.card_subgroup_dvd_card G)
      obtain ⟨P', hP'_card, hP'_succ⟩ :=
        ih (Nat.card (G ⧸ P₀)) hquot_lt rfl hp hlam_quot hmax_quot (by omega : κ - 1 ≤ lam - 1)
      let P : Subgroup H := (P'.comap (QuotientGroup.mk' P₀)).map G.subtype
      have hP_card : Nat.card P = p ^ κ := by
        dsimp only [P]
        rw [natCard_comap_mk'_map_subtype G P₀ P', hP'_card, hP₀_card,
          ← pow_succ, Nat.sub_add_cancel hκ_pos]
      refine ⟨P, hP_card, fun hκ_lt ↦ ?_⟩
      obtain ⟨Q', hQ'_card, hPQ'⟩ := hP'_succ (by omega : κ - 1 < lam - 1)
      let Q : Subgroup H := (Q'.comap (QuotientGroup.mk' P₀)).map G.subtype
      have hQ_card : Nat.card Q = p ^ (κ + 1) := by
        dsimp only [Q]
        rw [natCard_comap_mk'_map_subtype G P₀ Q', hQ'_card, hP₀_card,
          ← pow_succ, Nat.sub_add_cancel hκ_pos]
      exact ⟨Q, hQ_card, Subgroup.map_mono (Subgroup.comap_mono hPQ')⟩

/-- **Section 3 (Sylow existence and one-step extension via conjugacy classes)**
(`main.tex:1190-1255`): If $p^\lambda$ is the highest power of a prime $p$ dividing $|H|$ and
$\kappa \le \lambda$, then $H$ contains a subgroup $P_\kappa$ of order $p^\kappa$, and when
$\kappa < \lambda$, a subgroup $P_{\kappa+1}$ of order $p^{\kappa+1}$ containing $P_\kappa$. -/
theorem exists_subgroup_card_prime_pow_and_succ {H : Type u} [Group H] [Finite H]
    {p lam κ : ℕ} (hp : p.Prime) (hlam : p ^ lam ∣ Nat.card H)
    (hmax : ¬ p ^ (lam + 1) ∣ Nat.card H) (hκ : κ ≤ lam) :
    ∃ P : Subgroup H, Nat.card P = p ^ κ ∧
      (κ < lam → ∃ Q : Subgroup H, Nat.card Q = p ^ (κ + 1) ∧ P ≤ Q) :=
  frobenius_sylow_aux (Nat.card H) rfl hp hlam hmax hκ

end SylowConjugacyClassProof

/-- **Section 3 (Sylow existence for arbitrary dividing prime power)** (`main.tex:1167-1174`,
`1219-1255`): If $p^\kappa \mid |H|$, then $H$ contains a subgroup of order $p^\kappa$. -/
theorem exists_subgroup_card_prime_pow {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (hdvd : p ^ κ ∣ Nat.card H) :
    ∃ P : Subgroup H, Nat.card P = p ^ κ := by
  let lam := (Nat.card H).factorization p
  have hlam : p ^ lam ∣ Nat.card H := Nat.ordProj_dvd (Nat.card H) p
  have hmax : ¬ p ^ (lam + 1) ∣ Nat.card H :=
    Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hp
  have hκ_le : κ ≤ lam := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
      Nat.card_pos.ne').mpr hdvd p
    rw [hp.factorization_pow] at h1
    simpa [lam] using h1
  obtain ⟨P, hP, _⟩ := exists_subgroup_card_prime_pow_and_succ hp hlam hmax hκ_le
  exact ⟨P, hP⟩

/-- **Section 3 / Sylow extension (`a > 0`)** (`main.tex:1180-1187`, `1342-1343`): Every subgroup
$A \le H$ of order $p^\kappa$ with $p^{\kappa+1} \mid |H|$ is contained in at least one subgroup
$B \le H$ of order $p^{\kappa+1}$. -/
theorem exists_subgroup_le_card_prime_pow_succ {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (hdvd : p ^ (κ + 1) ∣ Nat.card H)
    (A : Subgroup H) (hA : Nat.card A = p ^ κ) :
    ∃ B : Subgroup H, Nat.card B = p ^ (κ + 1) ∧ A ≤ B := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact Sylow.exists_subgroup_card_pow_succ hdvd hA

/-! ### 2. Section 4: Congruence `r₁ ≡ 1 [MOD p]` and Incidence Double Counting -/

private lemma natCard_orderSlice_prime_eq_card_subgroups_mul {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) :
    Nat.card {x : H | orderOf x = p} =
      Nat.card {P : Subgroup H | Nat.card P = p} * (p - 1) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (Subgroup H)
  let 𝒮 : Finset (Subgroup H) := Finset.univ.filter fun P : Subgroup H ↦ Nat.card P = p
  let Ω : Finset H := Finset.univ.filter fun x : H ↦ orderOf x = p
  have hpart : Ω = 𝒮.biUnion (fun P ↦ Ω.filter fun x ↦ x ∈ P) := by
    ext x
    simp only [Ω, 𝒮, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, hx], hx,
      Subgroup.mem_zpowers x⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (𝒮 : Set (Subgroup H)).PairwiseDisjoint (fun P ↦ Ω.filter fun x ↦ x ∈ P) := by
    rw [Set.PairwiseDisjoint]
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have hP₁_card : Nat.card P₁ = p := (Finset.mem_filter.mp hP₁).2
    have hP₂_card : Nat.card P₂ = p := (Finset.mem_filter.mp hP₂).2
    have hx_ord : orderOf x = p := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
    have h1 : Subgroup.zpowers x = P₁ :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hx₁).2)
        (by rw [Nat.card_zpowers, hx_ord, hP₁_card])
    have h2 : Subgroup.zpowers x = P₂ :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hx₂).2)
        (by rw [Nat.card_zpowers, hx_ord, hP₂_card])
    exact hne (h1.symm.trans h2)
  have hfib : ∀ P ∈ 𝒮, (Ω.filter fun x ↦ x ∈ P).card = p - 1 := by
    intro P hP
    have hP_card : Nat.card P = p := (Finset.mem_filter.mp hP).2
    have hcard_P : (Finset.univ.filter fun x : P ↦ (x : H) ≠ 1).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : P ↦ (x : H) ≠ 1) =
          (Finset.univ : Finset P).erase 1 := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
        exact ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hP_card]
    rw [← hcard_P]
    refine Finset.card_bij (fun x _ ↦ ⟨x, (Finset.mem_filter.mp (by assumption)).2⟩)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
    · have hx_ord : orderOf x = p := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hx1 ↦ ?_⟩
      change x = 1 at hx1
      rw [hx1, orderOf_one] at hx_ord
      exact hp.ne_one hx_ord.symm
    · have hy_ne : (y : H) ≠ 1 := (Finset.mem_filter.mp hy).2
      have hy_dvd : orderOf (y : H) ∣ p := by
        rw [← hP_card, ← Subgroup.orderOf_mk (y : H) y.2]
        exact orderOf_dvd_natCard y
      have hy_ord : orderOf (y : H) = p :=
        (hp.eq_one_or_self_of_dvd _ hy_dvd).resolve_left (orderOf_eq_one_iff.not.mpr hy_ne)
      exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ord⟩, y.2⟩,
        rfl⟩
  have hΩ_nat : Ω.card = Nat.card {x : H | orderOf x = p} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext; simp [Ω]
  have h𝒮_nat : 𝒮.card = Nat.card {P : Subgroup H | Nat.card P = p} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext; simp [𝒮]
  rw [← hΩ_nat, ← h𝒮_nat, hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul]

/-- **Section 4, Equation `(1.)`** (`\label{e:4-1}`, `main.tex:1276-1293`): If a prime $p$ divides
the order of a finite group $H$, then the number of subgroups of $H$ of order $p$ is congruent to
$1$ modulo $p$. -/
theorem natCard_subgroup_card_eq_prime_modEq_one {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    Nat.card {P : Subgroup H | Nat.card P = p} ≡ 1 [MOD p] := by
  let r₁ := Nat.card {P : Subgroup H | Nat.card P = p}
  obtain ⟨m, hm_pos, hm_eq⟩ := exists_pos_mul_sub_one_eq_natCard_orderSlice_prime hp hdvd
  rw [natCard_orderSlice_prime_eq_card_subgroups_mul hp] at hm_eq
  have hp1 : 1 ≤ p := hp.pos
  have hmp1 : 1 ≤ m * p := by have hp2 : 2 ≤ p := hp.two_le; nlinarith
  have hrel : r₁ * (p - 1) + 1 = m * p := by
    change Nat.card {P : Subgroup H | Nat.card P = p} * (p - 1) + 1 = m * p
    rw [hm_eq, Nat.sub_add_cancel hmp1]
  have hmul : r₁ * p + 1 = m * p + r₁ := by
    have hsplit : r₁ * (p - 1) + r₁ = r₁ * p := by
      calc r₁ * (p - 1) + r₁ = r₁ * ((p - 1) + 1) := by ring
        _ = r₁ * p := by rw [Nat.sub_add_cancel hp1]
    omega
  have hmod := congrArg (· % p) hmul
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at hmod
  exact hmod.symm

/-- **Introduction Theorem (Elements of Order $p$)** (`main.tex:132-135`): If a prime $p$ divides
the order of a finite group $H$, then the number of elements of order $p$ in $H$ has the form
$(p - 1) (n p + 1)$ for some $n \in \mathbb{N}$. -/
theorem exists_natCard_orderSlice_prime_eq_pred_mul {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    ∃ n : ℕ, Nat.card {x : H | orderOf x = p} = (p - 1) * (n * p + 1) := by
  let r₁ := Nat.card {P : Subgroup H | Nat.card P = p}
  have hr₁_mod : r₁ ≡ 1 [MOD p] := natCard_subgroup_card_eq_prime_modEq_one hp hdvd
  have hr₁_eq : (r₁ / p) * p + 1 = r₁ := by
    have hmod : r₁ % p = 1 := by
      rw [Nat.ModEq] at hr₁_mod
      rwa [Nat.mod_eq_of_lt hp.one_lt] at hr₁_mod
    have hdiv := Nat.div_add_mod r₁ p
    rw [hmod, mul_comm p (r₁ / p)] at hdiv
    exact hdiv
  refine ⟨r₁ / p, ?_⟩
  rw [natCard_orderSlice_prime_eq_card_subgroups_mul hp, mul_comm, hr₁_eq]

private lemma sum_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (p : ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD p]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD p] := by
  classical
  induction s using Finset.induction with
  | empty => exact Nat.ModEq.refl 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Double counting incidence** (abstract form of Section 4, Eq. `(4.)` `\label{e:4-4}`,
`main.tex:1320-1328`): For finite sets $\mathcal{A}, \mathcal{B}$ in a partial order, the sum over
$A \in \mathcal{A}$ of $|\{B \in \mathcal{B} \mid A \le B\}|$ equals the sum over
$B \in \mathcal{B}$ of $|\{A \in \mathcal{A} \mid A \le B\}|$. -/
theorem sum_card_filter_le_eq_sum_card_filter_ge {α : Type*} [LE α] [DecidableRel (α := α) (· ≤ ·)]
    (𝒜 ℬ : Finset α) :
    ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card = ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card := by
  classical
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- **Section 4, Equation `(4.)`** (`\label{e:4-4}`, `main.tex:1297-1328`): Double counting the
containment pairs $(A, B)$ with $|A| = p^{\kappa-1}$, $|B| = p^\kappa$, and $A \le B$ in a finite
group $H$. -/
theorem sum_subgroups_card_le_eq_sum_subgroups_card_ge {H : Type*} [Group H] [Finite H]
    (p κ : ℕ) :
    let _ := Fintype.ofFinite (Subgroup H)
    let _ := Classical.decRel (α := Subgroup H) (· ≤ ·)
    let 𝒜 : Finset (Subgroup H) := Finset.univ.filter fun A ↦ Nat.card A = p ^ (κ - 1)
    let ℬ : Finset (Subgroup H) := Finset.univ.filter fun B ↦ Nat.card B = p ^ κ
    ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card = ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card := by
  classical
  exact sum_card_filter_le_eq_sum_card_filter_ge _ _

/-- **Section 4, Equation `(5.)`** (`\label{e:4-5}`, `main.tex:1332-1382`): Let $p^{\kappa+1}$
divide $|H|$ and let $A \le H$ be a subgroup of order $p^\kappa$. Then the number of subgroups
$B \le H$ of order $p^{\kappa+1}$ containing $A$ is congruent to $1$ modulo $p$. -/
theorem natCard_subgroup_le_card_eq_prime_pow_succ_modEq_one {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (hdvd : p ^ (κ + 1) ∣ Nat.card H)
    (A : Subgroup H) (hA : Nat.card A = p ^ κ) :
    Nat.card {B : Subgroup H | Nat.card B = p ^ (κ + 1) ∧ A ≤ B} ≡ 1 [MOD p] := by
  let S : Set (Subgroup H) := {B : Subgroup H | Nat.card B = p ^ (κ + 1) ∧ A ≤ B}
  let G : Subgroup H := sSup S
  obtain ⟨B₀, hB₀_card, hAB₀⟩ := exists_subgroup_le_card_prime_pow_succ hp hdvd A hA
  have hB₀_mem : B₀ ∈ S := ⟨hB₀_card, hAB₀⟩
  have hAG : A ≤ G := le_trans hAB₀ (le_sSup hB₀_mem)
  have hG_norm : G ≤ Subgroup.normalizer (A : Set H) := by
    refine sSup_le fun B hB ↦ ?_
    obtain ⟨hB_card, hAB⟩ := hB
    have hAB_card : Nat.card (A.subgroupOf B) = p ^ ((κ + 1) - 1) := by
      rw [Nat.add_sub_cancel, ← hA]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAB).toEquiv
    have hnorm : (A.subgroupOf B).Normal :=
      normal_of_card_eq_prime_pow_sub_one hp (Nat.succ_pos κ) hB_card (A.subgroupOf B) hAB_card
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hAB).mp hnorm
  let A₀ : Subgroup G := A.subgroupOf G
  have hA₀_norm : A₀.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hAG).mpr hG_norm
  have hA₀_card : Nat.card A₀ = p ^ κ := by
    rw [← hA]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAG).toEquiv
  have hp_dvd_quot : p ∣ Nat.card (G ⧸ A₀) := by
    have hmul := A₀.index_mul_card
    rw [A₀.index_eq_card, hA₀_card] at hmul
    have hB₀_le_G : B₀ ≤ G := le_sSup hB₀_mem
    have hpk1_dvd : p ^ (κ + 1) ∣ Nat.card G := hB₀_card ▸ Subgroup.card_dvd_of_le hB₀_le_G
    rw [← hmul, pow_succ'] at hpk1_dvd
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos κ)).mp hpk1_dvd
  have hbij : {Q : Subgroup (G ⧸ A₀) | Nat.card Q = p} ≃ S :=
    { toFun := fun Q ↦
        ⟨(Q.1.comap (QuotientGroup.mk' A₀)).map G.subtype, by
          have hcard : Nat.card ((Q.1.comap (QuotientGroup.mk' A₀)).map G.subtype) =
              p ^ (κ + 1) := by
            rw [natCard_comap_mk'_map_subtype G A₀ Q.1, Q.2, hA₀_card, pow_succ, mul_comm]
          have hker_le : A₀ ≤ Q.1.comap (QuotientGroup.mk' A₀) := fun _ hx ↦
            Subgroup.ker_le_comap (QuotientGroup.mk' A₀) Q.1 ((QuotientGroup.ker_mk' A₀).symm ▸ hx)
          have hle : A ≤ (Q.1.comap (QuotientGroup.mk' A₀)).map G.subtype := by
            rw [← Subgroup.map_subgroupOf_eq_of_le hAG]
            exact Subgroup.map_mono hker_le
          exact ⟨hcard, hle⟩⟩
      invFun := fun B ↦
        ⟨(B.1.subgroupOf G).map (QuotientGroup.mk' A₀), by
          have hBG : B.1 ≤ G := le_sSup B.2
          have hAB : A ≤ B.1 := B.2.2
          have hker_le : (QuotientGroup.mk' A₀).ker ≤ B.1.subgroupOf G := by
            rw [QuotientGroup.ker_mk']
            exact fun x hx ↦ hAB hx
          have hcomap : ((B.1.subgroupOf G).map (QuotientGroup.mk' A₀)).comap
              (QuotientGroup.mk' A₀) = B.1.subgroupOf G :=
            Subgroup.comap_map_eq_self hker_le
          have hcard_mul := natCard_comap_mk'_map_subtype G A₀
            ((B.1.subgroupOf G).map (QuotientGroup.mk' A₀))
          rw [hcomap, Subgroup.map_subgroupOf_eq_of_le hBG, B.2.1, hA₀_card, pow_succ'] at hcard_mul
          exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos κ) hcard_mul).symm⟩
      left_inv := fun Q ↦ by
        apply Subtype.ext
        dsimp only
        have hsub : (Subgroup.map G.subtype (Subgroup.comap (QuotientGroup.mk' A₀) Q.1)).subgroupOf
            G = Subgroup.comap (QuotientGroup.mk' A₀) Q.1 :=
          Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
        rw [hsub, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A₀)]
      right_inv := fun B ↦ by
        apply Subtype.ext
        dsimp only
        have hBG : B.1 ≤ G := le_sSup B.2
        have hAB : A ≤ B.1 := B.2.2
        have hker_le : (QuotientGroup.mk' A₀).ker ≤ B.1.subgroupOf G := by
          rw [QuotientGroup.ker_mk']
          exact fun x hx ↦ hAB hx
        rw [Subgroup.comap_map_eq_self hker_le, Subgroup.map_subgroupOf_eq_of_le hBG] }
  rw [← Nat.card_congr hbij]
  exact natCard_subgroup_card_eq_prime_modEq_one hp hp_dvd_quot

/-! ### 3. Section 4 Lemma, Theorem I, Relative Lemma, and Theorem II -/

private lemma natCard_subgroup_card_eq_one {H : Type*} [Group H] :
    Nat.card {A : Subgroup H | Nat.card A = 1} = 1 := by
  have hunique : {A : Subgroup H | Nat.card A = 1} = {⊥} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subgroup.card_eq_one]
  rw [hunique, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma card_filter_eq_natCard {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {a : α | P a} := by
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1; ext; simp

section Section4Induction

universe u

private lemma step_modEq_of_lower_lemma {H : Type u} [Group H] [Finite H]
    {p m : ℕ} (hp : p.Prime) (hm_dvd : p ^ (m + 1) ∣ Nat.card H)
    (hlemma : ∀ {K : Type u} [Group K] [Finite K], Nat.card K = p ^ (m + 1) →
      Nat.card {A : Subgroup K | Nat.card A = p ^ m} ≡ 1 [MOD p]) :
    Nat.card {A : Subgroup H | Nat.card A = p ^ m} ≡
      Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1)} [MOD p] := by
  classical
  let _ := Fintype.ofFinite (Subgroup H)
  let 𝒜 : Finset (Subgroup H) := Finset.univ.filter fun A ↦ Nat.card A = p ^ m
  let ℬ : Finset (Subgroup H) := Finset.univ.filter fun B ↦ Nat.card B = p ^ (m + 1)
  have hdouble : ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card = ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card :=
    sum_card_filter_le_eq_sum_card_filter_ge 𝒜 ℬ
  have h𝒜_mod : ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card ≡ 𝒜.card [MOD p] := by
    calc ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card
        ≡ ∑ _ ∈ 𝒜, 1 [MOD p] := sum_modEq_sum 𝒜 _ _ p fun A hA ↦ by
          have hA_card : Nat.card A = p ^ m := (Finset.mem_filter.mp hA).2
          have hcard : (ℬ.filter (A ≤ ·)).card =
              Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1) ∧ A ≤ B} := by
            rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
            congr 1; ext B
            simp [ℬ, and_comm]
          rw [hcard]
          exact natCard_subgroup_le_card_eq_prime_pow_succ_modEq_one hp hm_dvd A hA_card
      _ = 𝒜.card := by simp
  have hℬ_mod : ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card ≡ ℬ.card [MOD p] := by
    calc ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card
        ≡ ∑ _ ∈ ℬ, 1 [MOD p] := sum_modEq_sum ℬ _ _ p fun B hB ↦ by
          have hB_card : Nat.card B = p ^ (m + 1) := (Finset.mem_filter.mp hB).2
          have hbij : {A : Subgroup B | Nat.card A = p ^ m} ≃
              {A : Subgroup H | Nat.card A = p ^ m ∧ A ≤ B} :=
            { toFun := fun A ↦ ⟨A.1.map B.subtype,
                (Subgroup.card_map_of_injective B.subtype_injective).trans A.2,
                Subgroup.map_subtype_le A.1⟩
              invFun := fun A ↦ ⟨A.1.subgroupOf B,
                (Nat.card_congr (Subgroup.subgroupOfEquivOfLe A.2.2).toEquiv).trans A.2.1⟩
              left_inv := fun A ↦ Subtype.ext
                (Subgroup.comap_map_eq_self_of_injective B.subtype_injective A.1)
              right_inv := fun A ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le A.2.2) }
          have hcard : (𝒜.filter (· ≤ B)).card =
              Nat.card {A : Subgroup B | Nat.card A = p ^ m} := by
            rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, ← Set.toFinset_card]
            congr 1; ext A
            simp [𝒜]
          rw [hcard]
          exact hlemma hB_card
      _ = ℬ.card := by simp
  have h𝒜_eq : 𝒜.card = Nat.card {A : Subgroup H | Nat.card A = p ^ m} :=
    card_filter_eq_natCard _
  have hℬ_eq : ℬ.card = Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1)} :=
    card_filter_eq_natCard _
  rw [← h𝒜_eq, ← hℬ_eq]
  exact h𝒜_mod.symm.trans (hdouble ▸ hℬ_mod)

private lemma section4_lemma_succ_aux :
    ∀ n : ℕ, ∀ {H : Type u} [Group H] [Finite H] {p : ℕ}, p.Prime →
      Nat.card H = p ^ (n + 1) →
      Nat.card {A : Subgroup H | Nat.card A = p ^ n} ≡ 1 [MOD p] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ p hp hH
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [pow_zero, natCard_subgroup_card_eq_one]
    · suffices hchain : ∀ κ : ℕ, 1 ≤ κ → κ ≤ n →
          Nat.card {A : Subgroup H | Nat.card A = p ^ κ} ≡ 1 [MOD p] by
        exact hchain n hn_pos le_rfl
      intro κ hκ_lo hκ_hi
      induction κ with
      | zero => omega
      | succ m ih_m =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hκ_lo) with hm0 | hm_pos
        · subst hm0
          rw [zero_add, pow_one]
          refine natCard_subgroup_card_eq_prime_modEq_one hp ?_
          rw [hH]
          exact dvd_pow_self p (Nat.succ_ne_zero n)
        · have hm_le : m ≤ n := le_trans (Nat.le_succ m) hκ_hi
          have hm1 : Nat.card {A : Subgroup H | Nat.card A = p ^ m} ≡ 1 [MOD p] :=
            ih_m hm_pos hm_le
          have hdvd_succ : p ^ (m + 1) ∣ Nat.card H := by
            rw [hH]
            exact pow_dvd_pow p (by omega : m + 1 ≤ n + 1)
          have hstep : Nat.card {A : Subgroup H | Nat.card A = p ^ m} ≡
              Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1)} [MOD p] :=
            step_modEq_of_lower_lemma hp hdvd_succ fun {K} _ _ hK ↦
              ih m (by omega : m < n) hp hK
          exact hstep.symm.trans hm1

end Section4Induction

/-- **Section 4 Lemma** (`main.tex:1386-1437`): In a finite group $H$ of order $p^\lambda$
($p$ prime, $\lambda \ge 1$), the number of subgroups of order $p^{\lambda-1}$ is congruent to
$1$ modulo $p$. -/
theorem natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam) (hH : Nat.card H = p ^ lam) :
    Nat.card {A : Subgroup H | Nat.card A = p ^ (lam - 1)} ≡ 1 [MOD p] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlam)
  rw [Nat.succ_sub_one]
  exact section4_lemma_succ_aux n hp hH

/-- **Section 4, Theorem I** (`\label{t:4-1}`, `main.tex:1261-1272`, `1438-1445`): If $p^\kappa$
divides the order of a finite group $H$ ($p$ prime), then the number of subgroups of $H$ of order
$p^\kappa$ is congruent to $1$ modulo $p$. -/
theorem natCard_subgroup_card_eq_prime_pow_modEq_one {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (hdvd : p ^ κ ∣ Nat.card H) :
    Nat.card {P : Subgroup H | Nat.card P = p ^ κ} ≡ 1 [MOD p] := by
  induction κ with
  | zero => rw [pow_zero, natCard_subgroup_card_eq_one]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [zero_add, pow_one] at hdvd ⊢
      exact natCard_subgroup_card_eq_prime_modEq_one hp hdvd
    · have hm_dvd : p ^ m ∣ Nat.card H := (pow_dvd_pow p (Nat.le_succ m)).trans hdvd
      have hstep : Nat.card {A : Subgroup H | Nat.card A = p ^ m} ≡
          Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1)} [MOD p] :=
        step_modEq_of_lower_lemma hp hdvd fun {K} _ _ hK ↦ by
          have h := natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one hp (Nat.succ_pos m) hK
          rwa [Nat.succ_sub_one] at h
      exact hstep.symm.trans (ih hm_dvd)

/-- **$n p + 1$ form of Section 4, Theorem I** (`\label{t:4-1}`, `main.tex:1271`): If $p^\kappa$
divides $|H|$, then the number of subgroups of $H$ of order $p^\kappa$ equals $n p + 1$ for some
$n \in \mathbb{N}$. -/
theorem exists_mul_add_one_eq_natCard_subgroup_card_eq_prime_pow {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (hdvd : p ^ κ ∣ Nat.card H) :
    ∃ n : ℕ, Nat.card {P : Subgroup H | Nat.card P = p ^ κ} = n * p + 1 := by
  let r := Nat.card {P : Subgroup H | Nat.card P = p ^ κ}
  have hmod : r ≡ 1 [MOD p] := natCard_subgroup_card_eq_prime_pow_modEq_one hp hdvd
  have h1 : r % p = 1 := by
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod
  refine ⟨r / p, ?_⟩
  have hdiv := Nat.div_add_mod r p
  rw [h1, mul_comm p (r / p)] at hdiv
  exact hdiv.symm

/-- **Relative Section 4 Lemma** (`main.tex:1448-1470`): Let $B$ be a finite group of order
$p^\lambda$ and $P \le B$ a subgroup of order $p^\vartheta$ with $\vartheta < \lambda$. Then the
number of subgroups of $B$ of order $p^{\lambda-1}$ containing $P$ is congruent to $1$ modulo
$p$. -/
theorem natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one {B : Type*} [Group B] [Finite B]
    {p lam ϑ : ℕ} (hp : p.Prime) (hB : Nat.card B = p ^ lam)
    (P : Subgroup B) (hP : Nat.card P = p ^ ϑ) (hϑ : ϑ < lam) :
    Nat.card {A : Subgroup B | Nat.card A = p ^ (lam - 1) ∧ P ≤ A} ≡ 1 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let N := Subgroup.normalClosure (P : Set B)
  have hN_norm : N.Normal := inferInstance
  have hlam_pos : 1 ≤ lam := Nat.one_le_of_lt hϑ
  obtain ⟨A₀, hA₀_card, hPA₀, _⟩ := Sylow.exists_subgroup_card_pow_prime_le_le hp
    (hP ▸ pow_dvd_pow p (by omega : ϑ ≤ lam - 1))
    ((Subgroup.card_top.trans hB) ▸ pow_dvd_pow p (Nat.sub_le lam 1)) (le_top : P ≤ ⊤)
  have hA₀_norm : A₀.Normal := normal_of_card_eq_prime_pow_sub_one hp hlam_pos hB A₀ hA₀_card
  have hNA₀ : N ≤ A₀ := Subgroup.normalClosure_le_normal hPA₀
  have hN_dvd : Nat.card N ∣ p ^ (lam - 1) := hA₀_card ▸ Subgroup.card_dvd_of_le hNA₀
  obtain ⟨μ, hμ_le, hN_card⟩ := (Nat.dvd_prime_pow hp).mp hN_dvd
  have hquot_card : Nat.card (B ⧸ N) = p ^ (lam - μ) := by
    have hmul := N.index_mul_card
    rw [N.index_eq_card, hN_card, hB] at hmul
    have hsplit : p ^ (lam - μ) * p ^ μ = p ^ lam := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : μ ≤ lam)]
    rw [← hsplit] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos μ) hmul
  have hcard_comap : ∀ Q : Subgroup (B ⧸ N),
      Nat.card (Q.comap (QuotientGroup.mk' N)) = Nat.card Q * Nat.card N := by
    intro Q
    let ψ : Q.comap (QuotientGroup.mk' N) →* Q :=
      { toFun := fun x ↦ ⟨QuotientGroup.mk' N x.1, x.2⟩
        map_one' := Subtype.ext (QuotientGroup.mk' N).map_one
        map_mul' := fun x y ↦ Subtype.ext ((QuotientGroup.mk' N).map_mul x.1 y.1) }
    have hψ : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker : ψ.ker = N.subgroupOf (Q.comap (QuotientGroup.mk' N)) := by
      ext ⟨x, hx⟩
      simp only [ψ, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
        Subgroup.coe_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf]
    have hker_le : N ≤ Q.comap (QuotientGroup.mk' N) := fun _ hx ↦
      Subgroup.ker_le_comap (QuotientGroup.mk' N) Q ((QuotientGroup.ker_mk' N).symm ▸ hx)
    have hker_card : Nat.card ψ.ker = Nat.card N := by
      rw [hker]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le).toEquiv
    have hquot : Nat.card ((Q.comap (QuotientGroup.mk' N)) ⧸ ψ.ker) = Nat.card Q :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv
    rw [← ψ.ker.index_mul_card, ψ.ker.index_eq_card, hquot, hker_card]
  have hbij : {Q : Subgroup (B ⧸ N) | Nat.card Q = p ^ (lam - μ - 1)} ≃
      {A : Subgroup B | Nat.card A = p ^ (lam - 1) ∧ P ≤ A} :=
    { toFun := fun Q ↦
        ⟨Q.1.comap (QuotientGroup.mk' N), by
          have hcard : Nat.card (Q.1.comap (QuotientGroup.mk' N)) = p ^ (lam - 1) := by
            rw [hcard_comap Q.1, Q.2, hN_card, ← pow_add,
              show (lam - μ - 1) + μ = lam - 1 by omega]
          have hPN : P ≤ N := Subgroup.subset_normalClosure
          have hker_le : N ≤ Q.1.comap (QuotientGroup.mk' N) := fun _ hx ↦
            Subgroup.ker_le_comap (QuotientGroup.mk' N) Q.1 ((QuotientGroup.ker_mk' N).symm ▸ hx)
          exact ⟨hcard, hPN.trans hker_le⟩⟩
      invFun := fun A ↦
        ⟨A.1.map (QuotientGroup.mk' N), by
          have hA_norm : A.1.Normal :=
            normal_of_card_eq_prime_pow_sub_one hp hlam_pos hB A.1 A.2.1
          have hNA : N ≤ A.1 := Subgroup.normalClosure_le_normal A.2.2
          have hker_le : (QuotientGroup.mk' N).ker ≤ A.1 := by
            rw [QuotientGroup.ker_mk']; exact hNA
          have hcomap : (A.1.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = A.1 :=
            Subgroup.comap_map_eq_self hker_le
          have h1 := hcard_comap (A.1.map (QuotientGroup.mk' N))
          have hpow : p ^ (lam - 1) = p ^ (lam - μ - 1) * p ^ μ := by
            rw [← pow_add, show lam - μ - 1 + μ = lam - 1 by omega]
          rw [hcomap, A.2.1, hN_card] at h1
          rw [h1] at hpow
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos μ) hpow⟩
      left_inv := fun Q ↦ Subtype.ext
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Q.1)
      right_inv := fun A ↦ by
        apply Subtype.ext
        dsimp only
        have hA_norm : A.1.Normal :=
          normal_of_card_eq_prime_pow_sub_one hp hlam_pos hB A.1 A.2.1
        have hNA : N ≤ A.1 := Subgroup.normalClosure_le_normal A.2.2
        have hker_le : (QuotientGroup.mk' N).ker ≤ A.1 := by
          rw [QuotientGroup.ker_mk']; exact hNA
        exact Subgroup.comap_map_eq_self hker_le }
  rw [← Nat.card_congr hbij]
  exact natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one hp (by omega : 1 ≤ lam - μ) hquot_card

/-- **Section 4, Theorem II** (`\label{t:4-2}`, `main.tex:1453-1470`): If $p^\kappa$ divides the
order of a finite group $H$, $\vartheta \le \kappa$, and $P \le H$ is a subgroup of order
$p^\vartheta$, then the number of subgroups of $H$ of order $p^\kappa$ containing $P$ is congruent
to $1$ modulo $p$. -/
theorem natCard_subgroup_le_card_eq_prime_pow_modEq_one {H : Type*} [Group H] [Finite H]
    {p κ ϑ : ℕ} (hp : p.Prime) (hdvd : p ^ κ ∣ Nat.card H)
    (P : Subgroup H) (hP : Nat.card P = p ^ ϑ) (hϑκ : ϑ ≤ κ) :
    Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ P ≤ Q} ≡ 1 [MOD p] := by
  classical
  let _ := Fintype.ofFinite (Subgroup H)
  induction κ, hϑκ using Nat.le_induction with
  | base =>
    have hunique : {Q : Subgroup H | Nat.card Q = p ^ ϑ ∧ P ≤ Q} = {P} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hQ, hPQ⟩ ↦ (Subgroup.eq_of_le_of_card_ge hPQ (by rw [hQ, hP])).symm,
        by rintro rfl; exact ⟨hP, le_rfl⟩⟩
    rw [hunique, Nat.card_coe_set_eq, Set.ncard_singleton]
  | succ m hm ih =>
    have hm_dvd : p ^ m ∣ Nat.card H := (pow_dvd_pow p (Nat.le_succ m)).trans hdvd
    have hih := ih hm_dvd
    let 𝒜 : Finset (Subgroup H) :=
      Finset.univ.filter fun A ↦ Nat.card A = p ^ m ∧ P ≤ A
    let ℬ : Finset (Subgroup H) :=
      Finset.univ.filter fun B ↦ Nat.card B = p ^ (m + 1) ∧ P ≤ B
    have hdouble : ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card = ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card :=
      sum_card_filter_le_eq_sum_card_filter_ge 𝒜 ℬ
    have h𝒜_mod : ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card ≡ 𝒜.card [MOD p] := by
      calc ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card
          ≡ ∑ _ ∈ 𝒜, 1 [MOD p] := sum_modEq_sum 𝒜 _ _ p fun A hA ↦ by
            obtain ⟨hA_card, hPA⟩ := (Finset.mem_filter.mp hA).2
            have hcard : (ℬ.filter (A ≤ ·)).card =
                Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1) ∧ A ≤ B} := by
              rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
              congr 1; ext B
              simp only [ℬ, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
                Set.mem_ofPred_eq]
              exact ⟨fun ⟨⟨hB, _⟩, hAB⟩ ↦ ⟨hB, hAB⟩,
                fun ⟨hB, hAB⟩ ↦ ⟨⟨hB, hPA.trans hAB⟩, hAB⟩⟩
            rw [hcard]
            exact natCard_subgroup_le_card_eq_prime_pow_succ_modEq_one hp hdvd A hA_card
        _ = 𝒜.card := by simp
    have hℬ_mod : ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card ≡ ℬ.card [MOD p] := by
      calc ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card
          ≡ ∑ _ ∈ ℬ, 1 [MOD p] := sum_modEq_sum ℬ _ _ p fun B hB ↦ by
            obtain ⟨hB_card, hPB⟩ := (Finset.mem_filter.mp hB).2
            let P' : Subgroup B := P.subgroupOf B
            have hP'_card : Nat.card P' = p ^ ϑ :=
              (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPB).toEquiv).trans hP
            have hbij : {A : Subgroup B | Nat.card A = p ^ m ∧ P' ≤ A} ≃
                {A : Subgroup H | Nat.card A = p ^ m ∧ P ≤ A ∧ A ≤ B} :=
              { toFun := fun A ↦ ⟨A.1.map B.subtype,
                  by rw [Subgroup.card_map_of_injective B.subtype_injective, A.2.1],
                  by rw [← Subgroup.map_subgroupOf_eq_of_le hPB]; exact Subgroup.map_mono A.2.2,
                  Subgroup.map_subtype_le A.1⟩
                invFun := fun A ↦ ⟨A.1.subgroupOf B,
                  (Nat.card_congr (Subgroup.subgroupOfEquivOfLe A.2.2.2).toEquiv).trans A.2.1,
                  fun x hx ↦ A.2.2.1 hx⟩
                left_inv := fun A ↦ Subtype.ext
                  (Subgroup.comap_map_eq_self_of_injective B.subtype_injective A.1)
                right_inv := fun A ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le A.2.2.2) }
            have hcard : (𝒜.filter (· ≤ B)).card =
                Nat.card {A : Subgroup B | Nat.card A = p ^ m ∧ P' ≤ A} := by
              rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, ← Set.toFinset_card]
              congr 1; ext A
              simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
                Set.mem_ofPred_eq, and_assoc]
            rw [hcard]
            have h := natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one hp hB_card P' hP'_card
              (Nat.lt_succ_of_le hm)
            rwa [Nat.add_sub_cancel] at h
        _ = ℬ.card := by simp
    have h𝒜_eq : 𝒜.card = Nat.card {A : Subgroup H | Nat.card A = p ^ m ∧ P ≤ A} :=
      card_filter_eq_natCard _
    have hℬ_eq : ℬ.card = Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1) ∧ P ≤ B} :=
      card_filter_eq_natCard _
    rw [← hℬ_eq]
    exact hℬ_mod.symm.trans (hdouble ▸ (h𝒜_mod.trans (h𝒜_eq ▸ hih)))

/-- **$n p + 1$ form of Section 4, Theorem II** (`\label{t:4-2}`, `main.tex:1469`): If $p^\kappa$
divides $|H|$, $\vartheta \le \kappa$, and $P \le H$ has order $p^\vartheta$, then the number of
subgroups of $H$ of order $p^\kappa$ containing $P$ equals $n p + 1$ for some $n \in \mathbb{N}$. -/
theorem exists_mul_add_one_eq_natCard_subgroup_le_card_eq_prime_pow {H : Type*} [Group H]
    [Finite H] {p κ ϑ : ℕ} (hp : p.Prime) (hdvd : p ^ κ ∣ Nat.card H)
    (P : Subgroup H) (hP : Nat.card P = p ^ ϑ) (hϑκ : ϑ ≤ κ) :
    ∃ n : ℕ, Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ P ≤ Q} = n * p + 1 := by
  let r := Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ P ≤ Q}
  have hmod : r ≡ 1 [MOD p] := natCard_subgroup_le_card_eq_prime_pow_modEq_one hp hdvd P hP hϑκ
  have h1 : r % p = 1 := by
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod
  refine ⟨r / p, ?_⟩
  have hdiv := Nat.div_add_mod r p
  rw [h1, mul_comm p (r / p)] at hdiv
  exact hdiv.symm

/-! ### 4. Introduction: Sylow $\kappa = \lambda$ Conjugacy/Divisibility vs $\kappa < \lambda$ -/

/-- **Introduction ($\kappa = \lambda$ Sylow conjugacy, count congruence, and divisibility)**
(`main.tex:161-172`): When $p^\lambda$ is the highest power of $p$ dividing $|H|$, any two subgroups
of order $p^\lambda$ in $H$ are conjugate, and their number is congruent to $1$ modulo $p$ and
divides $|H|$. -/
theorem sylow_conj_and_card_dvd_of_highest_prime_pow {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hlam : p ^ lam ∣ Nat.card H)
    (hmax : ¬ p ^ (lam + 1) ∣ Nat.card H) :
    (∀ P Q : Subgroup H, Nat.card P = p ^ lam → Nat.card Q = p ^ lam →
      ∃ g : H, MulAut.conj g • P = Q) ∧
    Nat.card {P : Subgroup H | Nat.card P = p ^ lam} ≡ 1 [MOD p] ∧
    Nat.card {P : Subgroup H | Nat.card P = p ^ lam} ∣ Nat.card H := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hfac : (Nat.card H).factorization p = lam := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
      Nat.card_pos.ne').mpr hlam p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
    have h2 : ¬ lam + 1 ≤ (Nat.card H).factorization p := by
      intro hle
      exact hmax ((pow_dvd_pow p hle).trans (Nat.ordProj_dvd (Nat.card H) p))
    omega
  have hbij : Sylow p H ≃ {P : Subgroup H | Nat.card P = p ^ lam} :=
    { toFun := fun P ↦ ⟨(P : Subgroup H), hfac ▸ P.card_eq_multiplicity⟩
      invFun := fun P ↦ Sylow.ofCard P.1 (hfac.symm ▸ P.2)
      left_inv := fun P ↦ Sylow.ext rfl
      right_inv := fun P ↦ Subtype.ext rfl }
  have hconj : ∀ P Q : Subgroup H, Nat.card P = p ^ lam → Nat.card Q = p ^ lam →
      ∃ g : H, MulAut.conj g • P = Q := by
    intro P Q hP hQ
    let P' : Sylow p H := Sylow.ofCard P (hfac.symm ▸ hP)
    let Q' : Sylow p H := Sylow.ofCard Q (hfac.symm ▸ hQ)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H P' Q'
    exact ⟨g, congrArg (fun R : Sylow p H ↦ (R : Subgroup H)) hg⟩
  have hdvd : Nat.card {P : Subgroup H | Nat.card P = p ^ lam} ∣ Nat.card H := by
    rw [← Nat.card_congr hbij]
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := H)
    exact (P.card_dvd_index).trans P.1.index_dvd_card
  exact ⟨hconj, natCard_subgroup_card_eq_prime_pow_modEq_one hp hlam, hdvd⟩

private def dihedralFourKleinSubgroup : Subgroup (DihedralGroup 4) where
  carrier := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private def dihedralFourKleinSubgroup' : Subgroup (DihedralGroup 4) where
  carrier := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 1, DihedralGroup.sr 3}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private lemma natCard_dihedralFourKleinSubgroup :
    Nat.card dihedralFourKleinSubgroup = 2 ^ 2 := by
  have hset : (dihedralFourKleinSubgroup : Set (DihedralGroup 4)) =
      ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0,
        DihedralGroup.sr 2} : Finset (DihedralGroup 4)) := by
    ext x
    change (x ∈ dihedralFourKleinSubgroup.carrier) ↔ _
    simp only [dihedralFourKleinSubgroup, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  rw [show Nat.card dihedralFourKleinSubgroup =
      Nat.card (dihedralFourKleinSubgroup : Set (DihedralGroup 4)) from rfl,
    hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

private lemma natCard_dihedralFourKleinSubgroup' :
    Nat.card dihedralFourKleinSubgroup' = 2 ^ 2 := by
  have hset : (dihedralFourKleinSubgroup' : Set (DihedralGroup 4)) =
      ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 1,
        DihedralGroup.sr 3} : Finset (DihedralGroup 4)) := by
    ext x
    change (x ∈ dihedralFourKleinSubgroup'.carrier) ↔ _
    simp only [dihedralFourKleinSubgroup', Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  rw [show Nat.card dihedralFourKleinSubgroup' =
      Nat.card (dihedralFourKleinSubgroup' : Set (DihedralGroup 4)) from rfl,
    hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- **Introduction ($\kappa < \lambda$ failure of conjugacy and divisibility)**
(`main.tex:172-174`): In `DihedralGroup 4` (order $8 = 2^3$, so $\lambda = 3$ and
$\kappa = 2 < \lambda$), there are $3$ subgroups of order $4$: $3$ does not divide $|D_8| = 8$,
and two subgroups of order $4$ are not conjugate. -/
theorem dihedralGroup_four_counterexample_kappa_lt_lambda :
    Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
    Nat.card {P : Subgroup (DihedralGroup 4) | Nat.card P = 2 ^ 2} = 3 ∧
    ¬ (Nat.card {P : Subgroup (DihedralGroup 4) | Nat.card P = 2 ^ 2} ∣
      Nat.card (DihedralGroup 4)) ∧
    ∃ P Q : Subgroup (DihedralGroup 4),
      Nat.card P = 2 ^ 2 ∧ Nat.card Q = 2 ^ 2 ∧
      ¬ ∃ g : DihedralGroup 4, MulAut.conj g • P = Q := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]; decide
  let P : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r 1)
  let Q : Subgroup (DihedralGroup 4) := dihedralFourKleinSubgroup
  let R : Subgroup (DihedralGroup 4) := dihedralFourKleinSubgroup'
  have hP_card : Nat.card P = 2 ^ 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime_pow (by decide) (by decide)
  have hQ_card : Nat.card Q = 2 ^ 2 := natCard_dihedralFourKleinSubgroup
  have hR_card : Nat.card R = 2 ^ 2 := natCard_dihedralFourKleinSubgroup'
  have hsub_eq : {S : Subgroup (DihedralGroup 4) | Nat.card S = 2 ^ 2} = {P, Q, R} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · by_cases hr1 : DihedralGroup.r (1 : ZMod 4) ∈ S
      · left
        exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hr1)
          (by rw [hP_card, hS])).symm
      · have hr3 : DihedralGroup.r (3 : ZMod 4) ∉ S := fun h3 ↦
          hr1 (show DihedralGroup.r (1 : ZMod 4) = (DihedralGroup.r 3)⁻¹ by decide ▸ S.inv_mem h3)
        by_cases h02 : DihedralGroup.sr (0 : ZMod 4) ∈ S ∨ DihedralGroup.sr (2 : ZMod 4) ∈ S
        · right; left
          have hsr1 : DihedralGroup.sr (1 : ZMod 4) ∉ S := fun h1 ↦ by
            rcases h02 with h0 | h2
            · exact hr1 (show DihedralGroup.r (1 : ZMod 4) =
                DihedralGroup.sr 0 * DihedralGroup.sr 1 by decide ▸ S.mul_mem h0 h1)
            · exact hr3 (show DihedralGroup.r (3 : ZMod 4) =
                DihedralGroup.sr 2 * DihedralGroup.sr 1 by decide ▸ S.mul_mem h2 h1)
          have hsr3 : DihedralGroup.sr (3 : ZMod 4) ∉ S := fun h3 ↦ by
            rcases h02 with h0 | h2
            · exact hr3 (show DihedralGroup.r (3 : ZMod 4) =
                DihedralGroup.sr 0 * DihedralGroup.sr 3 by decide ▸ S.mul_mem h0 h3)
            · exact hr1 (show DihedralGroup.r (1 : ZMod 4) =
                DihedralGroup.sr 2 * DihedralGroup.sr 3 by decide ▸ S.mul_mem h2 h3)
          have hSQ : S ≤ Q := by
            intro x hx
            cases x with
            | r i =>
              fin_cases i
              · exact Or.inl rfl
              · exact False.elim (hr1 hx)
              · exact Or.inr (Or.inl rfl)
              · exact False.elim (hr3 hx)
            | sr i =>
              fin_cases i
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact False.elim (hsr1 hx)
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact False.elim (hsr3 hx)
          exact Subgroup.eq_of_le_of_card_ge hSQ (by rw [hQ_card, hS])
        · right; right
          have h02' : DihedralGroup.sr (0 : ZMod 4) ∉ S ∧ DihedralGroup.sr (2 : ZMod 4) ∉ S :=
            not_or.mp h02
          have hSR : S ≤ R := by
            intro x hx
            cases x with
            | r i =>
              fin_cases i
              · exact Or.inl rfl
              · exact False.elim (hr1 hx)
              · exact Or.inr (Or.inl rfl)
              · exact False.elim (hr3 hx)
            | sr i =>
              fin_cases i
              · exact False.elim (h02'.1 hx)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact False.elim (h02'.2 hx)
              · exact Or.inr (Or.inr (Or.inr rfl))
          exact Subgroup.eq_of_le_of_card_ge hSR (by rw [hR_card, hS])
    · rintro (rfl | rfl | rfl) <;> assumption
  have hPQ : P ≠ Q := fun h ↦ by
    have hmem : DihedralGroup.r (1 : ZMod 4) ∈ Q := h ▸ Subgroup.mem_zpowers (DihedralGroup.r 1)
    rcases hmem with h1 | h1 | h1 | h1 <;> revert h1 <;> decide
  have hPR : P ≠ R := fun h ↦ by
    have hmem : DihedralGroup.r (1 : ZMod 4) ∈ R := h ▸ Subgroup.mem_zpowers (DihedralGroup.r 1)
    rcases hmem with h1 | h1 | h1 | h1 <;> revert h1 <;> decide
  have hQR : Q ≠ R := fun h ↦ by
    have hmem : DihedralGroup.sr (0 : ZMod 4) ∈ R := h ▸ Or.inr (Or.inr (Or.inl rfl))
    rcases hmem with h1 | h1 | h1 | h1 <;> revert h1 <;> decide
  have hcnt : Nat.card {S : Subgroup (DihedralGroup 4) | Nat.card S = 2 ^ 2} = 3 := by
    rw [hsub_eq, Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem (by simp [hPQ, hPR]),
      Set.ncard_insert_of_notMem (by simp [hQR]),
      Set.ncard_singleton]
  have hndvd : ¬ (Nat.card {P : Subgroup (DihedralGroup 4) | Nat.card P = 2 ^ 2} ∣
      Nat.card (DihedralGroup 4)) := by
    rw [hcnt, hcard]; decide
  have hnot_conj : ¬ ∃ g : DihedralGroup 4, MulAut.conj g • P = Q := by
    rintro ⟨g, hg⟩
    have hr1_mem : MulAut.conj g (DihedralGroup.r 1) ∈ Q := by
      rw [← hg, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change (MulAut.conj g).symm (MulAut.conj g (DihedralGroup.r 1)) ∈ P
      rw [MulEquiv.symm_apply_apply]
      exact Subgroup.mem_zpowers (DihedralGroup.r 1)
    have hsq_ne : (MulAut.conj g (DihedralGroup.r 1)) ^ 2 ≠ 1 := by
      rw [← map_pow]
      intro h1
      exact (by decide : (DihedralGroup.r (1 : ZMod 4)) ^ 2 ≠ 1)
        ((MulAut.conj g).injective (h1.trans (map_one _).symm))
    have hQ_sq : ∀ q ∈ Q, q ^ 2 = 1 := by
      rintro q (rfl | rfl | rfl | rfl) <;> decide
    exact hsq_ne (hQ_sq _ hr1_mem)
  exact ⟨hcard, hcnt, hndvd, P, Q, hP_card, hQ_card, hnot_conj⟩

end Papers.arxiv_1608_08813
