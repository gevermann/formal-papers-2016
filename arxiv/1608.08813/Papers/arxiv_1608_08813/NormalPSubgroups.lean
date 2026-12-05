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

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_1608_08813.PGroupNormal
public import Papers.arxiv_1608_08813.SylowCounting

import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Normal $p$-Subgroups and First/Second Kind Partition in Section 5

This module formalizes the first half of Section 5 (`main.tex:1475-1845`) of F. G. Frobenius's
1895 paper *Verallgemeinerung des Sylow'schen Satzes* (in R. Andreev's English translation,
`arXiv:1608.08813v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Second proof of the Section 4 Lemma & cyclicity characterization (`main.tex:1479-1621`)**:
  - `Papers.arxiv_1608_08813.natCard_subgroup_card_eq_prime_of_card_prime_sq`
  - `Papers.arxiv_1608_08813.natCard_subgroup_le_inf_eq_prime_add_one`
  - `Papers.arxiv_1608_08813.natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one_alt`
    (`\label{e:5-1}`–`\label{e:5-3}`)
  - `Papers.arxiv_1608_08813.natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one_alt`
  - `Papers.arxiv_1608_08813.natCard_normal_subgroup_card_eq_prime_pow_sub_one_modEq_one`
  - `Papers.arxiv_1608_08813.natCard_subgroup_pow_sub_one_eq_one_iff_isCyclic`
- **Subgroups of the first and second kind & Theorem I (`\label{t:5-1}`, `main.tex:1625-1688`)**:
  - `Papers.arxiv_1608_08813.IsFirstKind`
  - `Papers.arxiv_1608_08813.IsSecondKind`
  - `Papers.arxiv_1608_08813.isFirstKind_iff_pow_dvd_natCard_normalizer`
  - `Papers.arxiv_1608_08813.isSecondKind_iff_not_pow_dvd_natCard_normalizer`
  - `Papers.arxiv_1608_08813.dvd_natCard_secondKind`
  - `Papers.arxiv_1608_08813.natCard_firstKind_modEq_one`
  - `Papers.arxiv_1608_08813.natCard_normal_subgroup_card_eq_prime_pow_modEq_one`
  - `Papers.arxiv_1608_08813.exists_mul_add_one_eq_natCard_normal_subgroup_card_eq_prime_pow`
- **Theorem II (`\label{t:5-2}`, `main.tex:1691-1845`)**:
  - `Papers.arxiv_1608_08813.natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one`
  - `Papers.arxiv_1608_08813.exists_mul_add_one_eq_natCard_normal_subgroup_le_card_eq_prime_pow`
  - `Papers.arxiv_1608_08813.natCard_normal_prime_le_normal_modEq_one` (`\label{e:5-4}`)
  - `Papers.arxiv_1608_08813.natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one_direct`

## Source correspondence

* Section 5, Second proof of § 4 Lemma (`main.tex:1479-1610`, `\label{e:5-1}`–`\label{e:5-3}`):
  `natCard_subgroup_card_eq_prime_of_card_prime_sq`, `natCard_subgroup_le_inf_eq_prime_add_one`,
  `natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one_alt`,
  `natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one_alt`,
  `natCard_normal_subgroup_card_eq_prime_pow_sub_one_modEq_one`.
* Section 5, Cyclicity criterion (`main.tex:1614-1621`):
  `natCard_subgroup_pow_sub_one_eq_one_iff_isCyclic`.
* Section 5, Theorem I (`\label{t:5-1}`, `main.tex:1625-1688`):
  `IsFirstKind`, `IsSecondKind`, `isFirstKind_iff_pow_dvd_natCard_normalizer`,
  `isSecondKind_iff_not_pow_dvd_natCard_normalizer`, `dvd_natCard_secondKind`,
  `natCard_firstKind_modEq_one`, `natCard_normal_subgroup_card_eq_prime_pow_modEq_one`,
  `exists_mul_add_one_eq_natCard_normal_subgroup_card_eq_prime_pow`.
* Section 5, Theorem II (`\label{t:5-2}`, `main.tex:1691-1845`, `\label{e:5-4}`):
  `natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one`,
  `exists_mul_add_one_eq_natCard_normal_subgroup_le_card_eq_prime_pow`,
  `natCard_normal_prime_le_normal_modEq_one`,
  `natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one_direct`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_1608_08813

/-! ### 1. Groups of Order $p^2$ and Second Proof of the Section 4 Lemma -/

private lemma natCard_orderSlice_prime_eq_subgroups_mul {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    Nat.card {x : G | orderOf x = p} =
      Nat.card {Q : Subgroup G | Nat.card Q = p} * (p - 1) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup G)
  let 𝒮 : Finset (Subgroup G) := Finset.univ.filter fun Q : Subgroup G ↦ Nat.card Q = p
  let Ω : Finset G := Finset.univ.filter fun x : G ↦ orderOf x = p
  have hpart : Ω = 𝒮.biUnion (fun Q ↦ Ω.filter fun x ↦ x ∈ Q) := by
    ext x
    simp only [Ω, 𝒮, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, hx], hx,
      Subgroup.mem_zpowers x⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (𝒮 : Set (Subgroup G)).PairwiseDisjoint (fun Q ↦ Ω.filter fun x ↦ x ∈ Q) := by
    rw [Set.PairwiseDisjoint]
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have hQ₁_card : Nat.card Q₁ = p := (Finset.mem_filter.mp hQ₁).2
    have hQ₂_card : Nat.card Q₂ = p := (Finset.mem_filter.mp hQ₂).2
    have hx_ord : orderOf x = p := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
    have h1 : Subgroup.zpowers x = Q₁ :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hx₁).2)
        (by rw [Nat.card_zpowers, hx_ord, hQ₁_card])
    have h2 : Subgroup.zpowers x = Q₂ :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hx₂).2)
        (by rw [Nat.card_zpowers, hx_ord, hQ₂_card])
    exact hne (h1.symm.trans h2)
  have hfib : ∀ Q ∈ 𝒮, (Ω.filter fun x ↦ x ∈ Q).card = p - 1 := by
    intro Q hQ
    have hQ_card : Nat.card Q = p := (Finset.mem_filter.mp hQ).2
    have hcard_Q : (Finset.univ.filter fun x : Q ↦ (x : G) ≠ 1).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : Q ↦ (x : G) ≠ 1) =
          (Finset.univ : Finset Q).erase 1 := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
        exact ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hQ_card]
    rw [← hcard_Q]
    refine Finset.card_bij (fun x _ ↦ ⟨x, (Finset.mem_filter.mp (by assumption)).2⟩)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
    · have hx_ord : orderOf x = p := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hx1 ↦ ?_⟩
      change x = 1 at hx1
      rw [hx1, orderOf_one] at hx_ord
      exact hp.ne_one hx_ord.symm
    · have hy_ne : (y : G) ≠ 1 := (Finset.mem_filter.mp hy).2
      have hy_dvd : orderOf (y : G) ∣ p := by
        rw [← hQ_card, ← Subgroup.orderOf_mk (y : G) y.2]
        exact orderOf_dvd_natCard y
      have hy_ord : orderOf (y : G) = p :=
        (hp.eq_one_or_self_of_dvd _ hy_dvd).resolve_left (orderOf_eq_one_iff.not.mpr hy_ne)
      exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ord⟩, y.2⟩,
        rfl⟩
  have hΩ_nat : Ω.card = Nat.card {x : G | orderOf x = p} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext; simp [Ω]
  have h𝒮_nat : 𝒮.card = Nat.card {Q : Subgroup G | Nat.card Q = p} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext; simp [𝒮]
  rw [← hΩ_nat, ← h𝒮_nat, hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul]

private lemma conjAct_smul_mono {G : Type*} [Group G] (g : ConjAct G)
    {A B : Subgroup G} (hAB : A ≤ B) : g • A ≤ g • B := by
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, hAB ha, rfl⟩

private lemma natCard_conjAct_smul {G : Type*} [Group G] (g : ConjAct G) (S : Subgroup G) :
    Nat.card (g • S : Subgroup G) = Nat.card S := by
  have heq : (g • S : Subgroup G) = S.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom := by
    ext x
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, inv_inv,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun hx ↦ ⟨(ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g, hx, by group⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have hinv : (ConjAct.ofConjAct g)⁻¹ * (ConjAct.ofConjAct g * y * (ConjAct.ofConjAct g)⁻¹) *
        ConjAct.ofConjAct g = y := by group
    rwa [hinv]
  rw [heq]
  exact Subgroup.card_map_of_injective (MulAut.conj (ConjAct.ofConjAct g)).injective

/-- **Section 5 (Subgroups of order $p$ in a group of order $p^2$)** (`main.tex:1505-1517`):
Any finite group $G$ of order $p^2$ ($p$ prime) contains $1$ subgroup of order $p$ if $G$ is
cyclic, and $p + 1$ subgroups of order $p$ if $G$ is not cyclic. -/
theorem natCard_subgroup_card_eq_prime_of_card_prime_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 2) :
    (IsCyclic G → Nat.card {Q : Subgroup G | Nat.card Q = p} = 1) ∧
      (¬ IsCyclic G → Nat.card {Q : Subgroup G | Nat.card Q = p} = p + 1) := by
  refine ⟨fun hcyc ↦ ?_, fun hcyc ↦ ?_⟩
  · obtain ⟨Q₀, hQ₀⟩ := exists_subgroup_card_prime_pow (H := G) (κ := 1) hp
      (hG ▸ pow_dvd_pow p (by decide))
    rw [pow_one] at hQ₀
    have hunique : {Q : Subgroup G | Nat.card Q = p} = {Q₀} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hQ ↦ (IsCyclic.subgroup_eq_iff_card_eq).mpr (hQ.trans hQ₀.symm),
        fun hQ ↦ hQ ▸ hQ₀⟩
    rw [hunique, Nat.card_coe_set_eq, Set.ncard_singleton]
  · classical
    have hexp : Monoid.exponent G = p := (not_isCyclic_iff_exponent_eq_prime hp hG).mp hcyc
    have hslice : ({x : G | orderOf x = p} : Set G) = {x : G | x ≠ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hox hx1 ↦ hp.ne_one (hox.symm.trans (hx1 ▸ orderOf_one)), fun hx1 ↦ ?_⟩
      have hdvd : orderOf x ∣ p := hexp ▸ Monoid.order_dvd_exponent x
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (orderOf_eq_one_iff.not.mpr hx1)
    have hslice_card : Nat.card {x : G | orderOf x = p} = p ^ 2 - 1 := by
      let _ := Fintype.ofFinite G
      have h1 : Nat.card ({x : G | x ≠ 1} : Set G) = ({x : G | x ≠ 1} : Set G).toFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      have hto : ({x : G | x ≠ 1} : Set G).toFinset = (Finset.univ : Finset G).erase 1 := by
        ext x; simp
      have hG' : Fintype.card G = p ^ 2 := by
        rwa [← Nat.card_eq_fintype_card]
      rw [hslice, h1, hto, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hG']
    have hmul := natCard_orderSlice_prime_eq_subgroups_mul (G := G) hp
    rw [hslice_card] at hmul
    have hp2 : 2 ≤ p := hp.two_le
    have hprod : (p + 1) * (p - 1) = p ^ 2 - 1 := by
      zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [← hprod] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) hmul.symm

private lemma natCard_comap_mk'_eq {H : Type*} [Group H]
    (N : Subgroup H) [N.Normal] (Q : Subgroup (H ⧸ N)) :
    Nat.card (Q.comap (QuotientGroup.mk' N)) = Nat.card Q * Nat.card N := by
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

/-- **Section 5 (Intersection of two distinct subgroups of order $p^{\lambda-1}$)**
(`main.tex:1491-1523`): If $A \ne B$ are two distinct subgroups of order $p^{\lambda-1}$ in a
finite group $H$ of order $p^\lambda$ ($\lambda \ge 2$), then $D = A \sqcap B$ is normal in $H$
of order $p^{\lambda-2}$, $H / D$ is non-cyclic of order $p^2$, and $H$ contains exactly $p + 1$
subgroups of order $p^{\lambda-1}$ containing $D$. -/
theorem natCard_subgroup_le_inf_eq_prime_add_one {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hlam : 2 ≤ lam) (hH : Nat.card H = p ^ lam)
    {A B : Subgroup H} (hA : Nat.card A = p ^ (lam - 1))
    (hB : Nat.card B = p ^ (lam - 1)) (hAB : A ≠ B) :
    (A ⊓ B).Normal ∧ Nat.card (A ⊓ B : Subgroup H) = p ^ (lam - 2) ∧
      (∀ [(A ⊓ B).Normal], ¬ IsCyclic (H ⧸ (A ⊓ B))) ∧
      Nat.card {C : Subgroup H | Nat.card C = p ^ (lam - 1) ∧ A ⊓ B ≤ C} = p + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hA_norm : A.Normal := normal_of_card_eq_prime_pow_sub_one hp (by omega) hH A hA
  have hB_norm : B.Normal := normal_of_card_eq_prime_pow_sub_one hp (by omega) hH B hB
  have _ : (A ⊓ B).Normal := inferInstance
  let D : Subgroup H := A ⊓ B
  have hD_norm : D.Normal := inferInstance
  let _ : D.Normal := hD_norm
  have hP_H : IsPGroup p H := IsPGroup.of_card hH
  have _ : Group.IsNilpotent H := hP_H.isNilpotent
  have hA_idx : A.index = p := by
    have hmul := A.index_mul_card
    rw [hA, hH] at hmul
    have hpow : p * p ^ (lam - 1) = p ^ lam := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ lam)]
    rw [← hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (lam - 1)) hmul
  have hA_coatom : IsCoatom A := (hP_H.isCoatom_iff_index_eq_prime).mpr hA_idx
  have hnot_le : ¬ B ≤ A := fun hBA ↦
    hAB (Subgroup.eq_of_le_of_card_ge hBA (by rw [hA, hB])).symm
  have hsup : A ⊔ B = ⊤ :=
    hA_coatom.2 (A ⊔ B) (lt_of_le_of_ne le_sup_left fun heq ↦ hnot_le (heq ▸ le_sup_right))
  have hD_card : Nat.card D = p ^ (lam - 2) := by
    have h2nd := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient A B).toEquiv
    have htop_quot : Nat.card ((A ⊔ B : Subgroup H) ⧸ B.subgroupOf (A ⊔ B)) = p := by
      have heq1 : Nat.card ((A ⊔ B : Subgroup H) ⧸ B.subgroupOf (A ⊔ B)) = B.index := by
        rw [hsup, ← Subgroup.relIndex_top_right]
        rfl
      rw [heq1]
      have hmul := B.index_mul_card
      rw [hB, hH] at hmul
      have hpow : p * p ^ (lam - 1) = p ^ lam := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ lam)]
      rw [← hpow] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (lam - 1)) hmul
    have hmul_A := (B.subgroupOf A).index_mul_card
    rw [(B.subgroupOf A).index_eq_card, h2nd, htop_quot, hA] at hmul_A
    have hsub_eq : B.subgroupOf A = D.subgroupOf A := by
      ext ⟨x, hx⟩; simp [D]
    have hinf_eq : Nat.card (B.subgroupOf A) = Nat.card D := by
      rw [hsub_eq]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : D ≤ A)).toEquiv
    rw [hinf_eq] at hmul_A
    have hpow : p * p ^ (lam - 2) = p ^ (lam - 1) := by
      calc p * p ^ (lam - 2) = p ^ ((lam - 2) + 1) := (pow_succ' p (lam - 2)).symm
        _ = p ^ (lam - 1) := by congr 1; omega
    rw [← hpow] at hmul_A
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul_A
  have hquot_card : Nat.card (H ⧸ D) = p ^ 2 := by
    have hmul := D.index_mul_card
    rw [D.index_eq_card, hD_card, hH] at hmul
    have hpow : p ^ 2 * p ^ (lam - 2) = p ^ lam := by
      rw [← pow_add, show 2 + (lam - 2) = lam by omega]
    rw [← hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (lam - 2)) hmul
  have hbij : {Q : Subgroup (H ⧸ D) | Nat.card Q = p} ≃
      {C : Subgroup H | Nat.card C = p ^ (lam - 1) ∧ D ≤ C} :=
    { toFun := fun Q ↦
        ⟨Q.1.comap (QuotientGroup.mk' D), by
          have hcard : Nat.card (Q.1.comap (QuotientGroup.mk' D)) = p ^ (lam - 1) := by
            rw [natCard_comap_mk'_eq D Q.1, Q.2, hD_card, ← pow_succ',
              show (lam - 2) + 1 = lam - 1 by omega]
          have hle : D ≤ Q.1.comap (QuotientGroup.mk' D) := fun _ hx ↦
            Subgroup.ker_le_comap (QuotientGroup.mk' D) Q.1 ((QuotientGroup.ker_mk' D).symm ▸ hx)
          exact ⟨hcard, hle⟩⟩
      invFun := fun C ↦
        ⟨C.1.map (QuotientGroup.mk' D), by
          have hC_norm : C.1.Normal :=
            normal_of_card_eq_prime_pow_sub_one hp (by omega) hH C.1 C.2.1
          have hker_le : (QuotientGroup.mk' D).ker ≤ C.1 := by
            rw [QuotientGroup.ker_mk']; exact C.2.2
          have hcomap : (C.1.map (QuotientGroup.mk' D)).comap (QuotientGroup.mk' D) = C.1 :=
            Subgroup.comap_map_eq_self hker_le
          have h1 := natCard_comap_mk'_eq D (C.1.map (QuotientGroup.mk' D))
          have hpow : p ^ (lam - 1) = p * p ^ (lam - 2) := by
            calc p ^ (lam - 1) = p ^ ((lam - 2) + 1) := by congr 1; omega
              _ = p * p ^ (lam - 2) := pow_succ' p (lam - 2)
          rw [hcomap, C.2.1, hD_card] at h1
          rw [h1] at hpow
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (lam - 2)) hpow⟩
      left_inv := fun Q ↦ Subtype.ext
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective D) Q.1)
      right_inv := fun C ↦ by
        apply Subtype.ext
        dsimp only
        have hC_norm : C.1.Normal :=
          normal_of_card_eq_prime_pow_sub_one hp (by omega) hH C.1 C.2.1
        have hker_le : (QuotientGroup.mk' D).ker ≤ C.1 := by
          rw [QuotientGroup.ker_mk']; exact C.2.2
        exact Subgroup.comap_map_eq_self hker_le }
  have hQ_card : ∀ C : Subgroup H, Nat.card C = p ^ (lam - 1) → D ≤ C →
      Nat.card (C.map (QuotientGroup.mk' D)) = p := by
    intro C hC hDC
    have hC_norm : C.Normal := normal_of_card_eq_prime_pow_sub_one hp (by omega) hH C hC
    have hker_le : (QuotientGroup.mk' D).ker ≤ C := by rw [QuotientGroup.ker_mk']; exact hDC
    have h1 := natCard_comap_mk'_eq D (C.map (QuotientGroup.mk' D))
    rw [Subgroup.comap_map_eq_self hker_le, hC, hD_card] at h1
    have hpow : p * p ^ (lam - 2) = p ^ (lam - 1) := by
      calc p * p ^ (lam - 2) = p ^ ((lam - 2) + 1) := (pow_succ' p (lam - 2)).symm
        _ = p ^ (lam - 1) := by congr 1; omega
    rw [← hpow] at h1
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (lam - 2)) h1).symm
  have hQ_A : A.map (QuotientGroup.mk' D) ∈ {Q : Subgroup (H ⧸ D) | Nat.card Q = p} :=
    hQ_card A hA inf_le_left
  have hQ_B : B.map (QuotientGroup.mk' D) ∈ {Q : Subgroup (H ⧸ D) | Nat.card Q = p} :=
    hQ_card B hB inf_le_right
  have hQ_ne : A.map (QuotientGroup.mk' D) ≠ B.map (QuotientGroup.mk' D) := by
    intro heq
    have h1 := congrArg (fun Q : Subgroup (H ⧸ D) ↦ Q.comap (QuotientGroup.mk' D)) heq
    have hkA : (QuotientGroup.mk' D).ker ≤ A := by rw [QuotientGroup.ker_mk']; exact inf_le_left
    have hkB : (QuotientGroup.mk' D).ker ≤ B := by rw [QuotientGroup.ker_mk']; exact inf_le_right
    rw [Subgroup.comap_map_eq_self hkA, Subgroup.comap_map_eq_self hkB] at h1
    exact hAB h1
  have hnot_cyc : ¬ IsCyclic (H ⧸ D) := by
    intro hcyc
    exact hQ_ne ((IsCyclic.subgroup_eq_iff_card_eq).mpr
      ((Set.mem_ofPred_eq.mp hQ_A).trans (Set.mem_ofPred_eq.mp hQ_B).symm))
  have hcnt : Nat.card {C : Subgroup H | Nat.card C = p ^ (lam - 1) ∧ D ≤ C} = p + 1 := by
    rw [← Nat.card_congr hbij]
    exact (natCard_subgroup_card_eq_prime_of_card_prime_sq hp hquot_card).2 hnot_cyc
  exact ⟨hD_norm, hD_card, hnot_cyc, hcnt⟩

/-- **Section 5 (Second proof of the Section 4 Lemma via Equations `(1.)`, `(2.)`, `(3.)`)**
(`\label{e:5-1}`–`\label{e:5-3}`, `main.tex:1531-1595`): Partitioning the subgroups of order
$p^{\lambda-1}$ distinct from a fixed subgroup $A$ into $p$-tuples according to their
intersection $D_i = A \sqcap B$ of order $p^{\lambda-2}$ proves directly that the number of
subgroups of order $p^{\lambda-1}$ in a group of order $p^\lambda$ ($\lambda \ge 1$) is
congruent to $1$ modulo $p$. -/
theorem natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one_alt {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam) (hH : Nat.card H = p ^ lam) :
    Nat.card {A : Subgroup H | Nat.card A = p ^ (lam - 1)} ≡ 1 [MOD p] := by
  classical
  let _ := Fintype.ofFinite (Subgroup H)
  obtain ⟨A, hA⟩ := exists_subgroup_card_prime_pow (κ := lam - 1) hp
    (hH ▸ pow_dvd_pow p (Nat.sub_le lam 1))
  let 𝒮 : Finset (Subgroup H) :=
    Finset.univ.filter fun B ↦ Nat.card B = p ^ (lam - 1) ∧ B ≠ A
  by_cases h𝒮_empty : 𝒮 = ∅
  · have hunique : {B : Subgroup H | Nat.card B = p ^ (lam - 1)} = {A} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hB ↦ ?_, fun hB ↦ hB ▸ hA⟩
      by_contra hne
      have hmem : B ∈ 𝒮 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hne⟩
      rw [h𝒮_empty] at hmem
      exact Finset.notMem_empty B hmem
    rw [hunique, Nat.card_coe_set_eq, Set.ncard_singleton]
  · have hlam2 : 2 ≤ lam := by
      obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒮_empty
      obtain ⟨hB_card, hBA⟩ := (Finset.mem_filter.mp hB).2
      by_contra hlt
      have hlam1 : lam = 1 := by omega
      subst hlam1
      simp only [Nat.sub_self, pow_zero] at hA hB_card
      exact hBA ((Subgroup.card_eq_one.mp hB_card).trans (Subgroup.card_eq_one.mp hA).symm)
    let 𝒟 : Finset (Subgroup H) := 𝒮.image fun B ↦ A ⊓ B
    have hfib : ∀ D ∈ 𝒟, (𝒮.filter fun B ↦ A ⊓ B = D).card = p := by
      intro D hD
      obtain ⟨B₀, hB₀_mem, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨hB₀_card, hB₀_ne⟩ := (Finset.mem_filter.mp hB₀_mem).2
      obtain ⟨_, hD_card, _, hcnt⟩ :=
        natCard_subgroup_le_inf_eq_prime_add_one hp hlam2 hH hA hB₀_card hB₀_ne.symm
      let 𝒞 : Finset (Subgroup H) :=
        Finset.univ.filter fun C ↦ Nat.card C = p ^ (lam - 1) ∧ A ⊓ B₀ ≤ C
      have h𝒞_card : 𝒞.card = p + 1 := by
        rw [← hcnt, Nat.card_eq_fintype_card, ← Set.toFinset_card]
        congr 1; ext C; simp [𝒞]
      have hA_mem_𝒞 : A ∈ 𝒞 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, inf_le_left⟩
      have hfib_eq : (𝒮.filter fun B ↦ A ⊓ B = A ⊓ B₀) = 𝒞.erase A := by
        ext B
        simp only [𝒮, 𝒞, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        refine ⟨fun ⟨⟨hB_card, hBA⟩, hinf⟩ ↦ ⟨hBA, hB_card, hinf ▸ inf_le_right⟩,
          fun ⟨hBA, hB_card, hle⟩ ↦ ⟨⟨hB_card, hBA⟩, ?_⟩⟩
        obtain ⟨_, hinf_card, _, _⟩ :=
          natCard_subgroup_le_inf_eq_prime_add_one hp hlam2 hH hA hB_card hBA.symm
        exact (Subgroup.eq_of_le_of_card_ge (le_inf inf_le_left hle)
          (by rw [hinf_card, hD_card])).symm
      rw [hfib_eq, Finset.card_erase_of_mem hA_mem_𝒞, h𝒞_card, Nat.add_sub_cancel]
    have h𝒮_card : 𝒮.card = 𝒟.card * p := by
      have hpart := (Finset.sum_fiberwise_of_maps_to
        (fun B (hB : B ∈ 𝒮) ↦ Finset.mem_image_of_mem (fun B ↦ A ⊓ B) hB) (fun _ ↦ 1)).symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
      rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    let 𝒜 : Finset (Subgroup H) := Finset.univ.filter fun B ↦ Nat.card B = p ^ (lam - 1)
    have h𝒜_eq : 𝒜 = insert A 𝒮 := by
      ext B
      simp only [𝒜, 𝒮, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun hB ↦ ?_, ?_⟩
      · by_cases hBA : B = A
        · exact Or.inl hBA
        · exact Or.inr ⟨hB, hBA⟩
      · rintro (rfl | ⟨hB, _⟩)
        · exact hA
        · exact hB
    have hA_notMem : A ∉ 𝒮 := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
    have h𝒜_nat : 𝒜.card = Nat.card {B : Subgroup H | Nat.card B = p ^ (lam - 1)} := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1; ext; simp [𝒜]
    rw [← h𝒜_nat, h𝒜_eq, Finset.card_insert_of_notMem hA_notMem, h𝒮_card]
    simp

/-- **Section 5 (Relative variant of the second proof)** (`main.tex:1597-1602`): Restricting
to subgroups containing a fixed subgroup $P \le B$ of order $p^\vartheta$ ($\vartheta < \lambda$)
yields the relative congruence via the same $p$-tuple partition. -/
theorem natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one_alt {B : Type*} [Group B] [Finite B]
    {p lam ϑ : ℕ} (hp : p.Prime) (hB : Nat.card B = p ^ lam)
    (P : Subgroup B) (hP : Nat.card P = p ^ ϑ) (hϑ : ϑ < lam) :
    Nat.card {A : Subgroup B | Nat.card A = p ^ (lam - 1) ∧ P ≤ A} ≡ 1 [MOD p] :=
  natCard_subgroup_le_card_eq_prime_pow_sub_one_modEq_one hp hB P hP hϑ

/-- **Section 5 (Normal-in-$P$ variant)** (`main.tex:1605-1610`): If $H \triangleleft P$ is a
normal subgroup of order $p^\lambda$ ($\lambda \ge 1$) inside a finite $p$-group $P$, then the
number of subgroups of $H$ of order $p^{\lambda-1}$ that are normal in $P$ is congruent to $1$
modulo $p$. -/
theorem natCard_normal_subgroup_card_eq_prime_pow_sub_one_modEq_one {P : Type*} [Group P] [Finite P]
    {p ϑ lam : ℕ} (hp : p.Prime) (hP : Nat.card P = p ^ ϑ)
    (H : Subgroup P) [H.Normal] (hH : Nat.card H = p ^ lam) (hlam : 1 ≤ lam) :
    Nat.card {A : Subgroup H | Nat.card A = p ^ (lam - 1) ∧ (A.map H.subtype).Normal} ≡
      1 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hP_pg : IsPGroup p P := IsPGroup.of_card hP
  let Ω := {A : Subgroup H | Nat.card A = p ^ (lam - 1)}
  have hΩ_mod : Nat.card Ω ≡ 1 [MOD p] :=
    natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one hp hlam hH
  have hsmul_le : ∀ (g : ConjAct P) (A : Subgroup H), g • (A.map H.subtype) ≤ H := by
    rintro g A _ ⟨x, hx, rfl⟩
    exact ‹H.Normal›.conj_mem x (Subgroup.map_subtype_le A hx) (ConjAct.ofConjAct g)
  let instAct : MulAction P Ω :=
    { smul := fun g A ↦
        ⟨(ConjAct.toConjAct g • (A.1.map H.subtype)).subgroupOf H, by
          change Nat.card ((ConjAct.toConjAct g • (A.1.map H.subtype)).subgroupOf H) = p ^ (lam - 1)
          have h1 : Nat.card ((ConjAct.toConjAct g • (A.1.map H.subtype)).subgroupOf H) =
              Nat.card (ConjAct.toConjAct g • (A.1.map H.subtype) : Subgroup P) :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hsmul_le _ _)).toEquiv
          rw [h1, natCard_conjAct_smul, Subgroup.card_map_of_injective H.subtype_injective, A.2]⟩
      one_smul := fun A ↦ Subtype.ext <| by
        change (ConjAct.toConjAct (1 : P) • (A.1.map H.subtype)).subgroupOf H = A.1
        rw [map_one, one_smul]
        exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective A.1
      mul_smul := fun g₁ g₂ A ↦ Subtype.ext <| by
        change ((ConjAct.toConjAct (g₁ * g₂)) • (A.1.map H.subtype)).subgroupOf H =
          (ConjAct.toConjAct g₁ • (((ConjAct.toConjAct g₂ • (A.1.map H.subtype)).subgroupOf
            H).map H.subtype)).subgroupOf H
        rw [Subgroup.map_subgroupOf_eq_of_le (hsmul_le _ _), map_mul, mul_smul] }
  let _ := instAct
  have hfix : {A : Subgroup H | Nat.card A = p ^ (lam - 1) ∧ (A.map H.subtype).Normal} ≃
      MulAction.fixedPoints P Ω :=
    { toFun := fun A ↦
        ⟨⟨A.1, A.2.1⟩, fun g ↦ Subtype.ext <| by
          have _ : (A.1.map H.subtype).Normal := A.2.2
          change ((ConjAct.toConjAct g • (A.1.map H.subtype)).subgroupOf H) = A.1
          rw [‹(A.1.map H.subtype).Normal›.conjAct]
          exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective A.1⟩
      invFun := fun A ↦
        ⟨A.1.1, A.1.2, by
          rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
          intro g _
          rw [← Subgroup.conjAct_pointwise_smul_iff]
          have hg := congrArg (fun X : Ω ↦ X.1.map H.subtype) (A.2 g)
          change ((ConjAct.toConjAct g • (A.1.1.map H.subtype)).subgroupOf H).map H.subtype =
            A.1.1.map H.subtype at hg
          rwa [Subgroup.map_subgroupOf_eq_of_le (hsmul_le _ _)] at hg⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  rw [Nat.card_congr hfix]
  exact (hP_pg.card_modEq_card_fixedPoints Ω).symm.trans hΩ_mod

/-- **Section 5 (Cyclicity via maximal subgroups of order $p^{\lambda-1}$)** (`main.tex:1614-1621`):
In a finite group $H$ of order $p^\lambda$ ($p$ prime, $\lambda \ge 1$), the number of subgroups
of order $p^{\lambda-1}$ equals $1$ if and only if $H$ is cyclic. -/
theorem natCard_subgroup_pow_sub_one_eq_one_iff_isCyclic {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam) (hH : Nat.card H = p ^ lam) :
    Nat.card {A : Subgroup H | Nat.card A = p ^ (lam - 1)} = 1 ↔ IsCyclic H := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hP_H : IsPGroup p H := IsPGroup.of_card hH
  have _ : Group.IsNilpotent H := hP_H.isNilpotent
  have hidx_iff : ∀ A : Subgroup H, Nat.card A = p ^ (lam - 1) ↔ A.index = p := by
    intro A
    have hmul := A.index_mul_card
    rw [hH] at hmul
    have hpow : p * p ^ (lam - 1) = p ^ lam := by
      rw [← pow_succ', Nat.sub_add_cancel hlam]
    refine ⟨fun hA ↦ ?_, fun hidx ↦ ?_⟩
    · rw [hA, ← hpow] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (lam - 1)) hmul
    · rw [hidx, ← hpow] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  refine ⟨fun hcnt ↦ ?_, fun hcyc ↦ ?_⟩
  · by_contra hnot_cyc
    obtain ⟨A₁, A₂, hne, h1, h2⟩ := (hP_H.not_isCyclic_iff_exists_ne_index_eq_prime).mp hnot_cyc
    have h1' : Nat.card A₁ = p ^ (lam - 1) := (hidx_iff A₁).mpr h1
    have h2' : Nat.card A₂ = p ^ (lam - 1) := (hidx_iff A₂).mpr h2
    have hsub : ({A₁, A₂} : Set (Subgroup H)) ⊆ {A : Subgroup H | Nat.card A = p ^ (lam - 1)} := by
      rintro A (rfl | rfl)
      · exact h1'
      · exact h2'
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hne, ← Nat.card_coe_set_eq, hcnt] at hle
    omega
  · obtain ⟨A₀, hA₀⟩ := exists_subgroup_card_prime_pow (κ := lam - 1) hp
      (hH ▸ pow_dvd_pow p (Nat.sub_le lam 1))
    have hunique : {A : Subgroup H | Nat.card A = p ^ (lam - 1)} = {A₀} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hA ↦ (IsCyclic.subgroup_eq_iff_card_eq).mpr (hA.trans hA₀.symm),
        fun hA ↦ hA ▸ hA₀⟩
    rw [hunique, Nat.card_coe_set_eq, Set.ncard_singleton]

/-! ### 2. Subgroups of the First and Second Kind and Section 5, Theorem I -/

/-- A subgroup $Q \le H$ of order $p^\kappa$ is of the **first kind** (`main.tex:1653-1656`) if
there exists a Sylow $p$-subgroup $P \le H$ (of order $p^\lambda$) in which $Q$ is normal. -/
def IsFirstKind {H : Type*} [Group H] (p : ℕ) (Q : Subgroup H) : Prop :=
  ∃ P : Sylow p H, Q ≤ (P : Subgroup H) ∧ (Q.subgroupOf (P : Subgroup H)).Normal

/-- A subgroup $Q \le H$ of order $p^\kappa$ is of the **second kind** (`main.tex:1657-1658`) if
no Sylow $p$-subgroup $P \le H$ contains $Q$ as a normal subgroup. -/
def IsSecondKind {H : Type*} [Group H] (p : ℕ) (Q : Subgroup H) : Prop :=
  ¬ IsFirstKind p Q

/-- **Section 5 (Normalizer criterion for the first kind)** (`main.tex:1661-1665`): For a
$p$-subgroup $Q \le H$ when $p^\lambda$ is the highest power of $p$ dividing $|H|$, $Q$ is of the
first kind if and only if $p^\lambda$ divides $|N_H(Q)|$. -/
theorem isFirstKind_iff_pow_dvd_natCard_normalizer {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hlam : p ^ lam ∣ Nat.card H)
    (hmax : ¬ p ^ (lam + 1) ∣ Nat.card H)
    {Q : Subgroup H} (hQ_pg : IsPGroup p Q) :
    IsFirstKind p Q ↔ p ^ lam ∣ Nat.card (Subgroup.normalizer (Q : Set H)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hfac : (Nat.card H).factorization p = lam := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
      Nat.card_pos.ne').mpr hlam p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
    have h2 : ¬ lam + 1 ≤ (Nat.card H).factorization p := fun hle ↦
      hmax ((pow_dvd_pow p hle).trans (Nat.ordProj_dvd (Nat.card H) p))
    omega
  refine ⟨fun ⟨P, hQP, hQ_norm⟩ ↦ ?_, fun hdvd_norm ↦ ?_⟩
  · have hP_le_norm : (P : Subgroup H) ≤ Subgroup.normalizer (Q : Set H) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mp hQ_norm
    have hP_card : Nat.card (P : Subgroup H) = p ^ lam :=
      P.card_eq_multiplicity.trans (by rw [hfac])
    exact hP_card ▸ Subgroup.card_dvd_of_le hP_le_norm
  · let N := Subgroup.normalizer (Q : Set H)
    have hQN : Q ≤ N := Subgroup.le_normalizer
    have hQ₀_pg : IsPGroup p (Q.subgroupOf N) := hQ_pg.of_injective
      (Subgroup.subgroupOfEquivOfLe hQN).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hQN).injective
    obtain ⟨P₀, hQP₀⟩ := hQ₀_pg.exists_le_sylow
    let P' : Subgroup H := (P₀ : Subgroup N).map N.subtype
    have hP'_card : Nat.card P' = p ^ lam := by
      rw [Subgroup.card_map_of_injective N.subtype_injective]
      have hfac_N : (Nat.card N).factorization p = lam := by
        have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
          Nat.card_pos.ne').mpr hdvd_norm p
        rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
        have h2 := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
          (Subgroup.card_subgroup_dvd_card N) p
        exact le_antisymm (hfac ▸ h2) h1
      exact P₀.card_eq_multiplicity.trans (by rw [hfac_N])
    let P : Sylow p H := Sylow.ofCard P' (hfac.symm ▸ hP'_card)
    have hQP : Q ≤ (P : Subgroup H) := by
      change Q ≤ P'
      rw [← Subgroup.map_subgroupOf_eq_of_le hQN]
      exact Subgroup.map_mono hQP₀
    have hP_norm : (P : Subgroup H) ≤ Subgroup.normalizer (Q : Set H) :=
      Subgroup.map_subtype_le (P₀ : Subgroup N)
    exact ⟨P, hQP, (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mpr hP_norm⟩

/-- **Section 5 (Normalizer criterion for the second kind)** (`main.tex:1663-1665`): For a
$p$-subgroup $Q \le H$, $Q$ is of the second kind if and only if $p^\lambda \nmid |N_H(Q)|$. -/
theorem isSecondKind_iff_not_pow_dvd_natCard_normalizer {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hlam : p ^ lam ∣ Nat.card H)
    (hmax : ¬ p ^ (lam + 1) ∣ Nat.card H)
    {Q : Subgroup H} (hQ_pg : IsPGroup p Q) :
    IsSecondKind p Q ↔ ¬ p ^ lam ∣ Nat.card (Subgroup.normalizer (Q : Set H)) :=
  (isFirstKind_iff_pow_dvd_natCard_normalizer hp hlam hmax hQ_pg).not

private lemma conjAct_preserves_isFirstKind {H : Type*} [Group H] {p : ℕ}
    (g : ConjAct H) {Q : Subgroup H} (hQ : IsFirstKind p Q) :
    IsFirstKind p (g • Q) := by
  obtain ⟨P, hQP, hQ_norm⟩ := hQ
  have hle_g : g • Q ≤ ((g • P : Sylow p H) : Subgroup H) := conjAct_smul_mono g hQP
  refine ⟨g • P, hle_g, ?_⟩
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hle_g]
  have hP_le := (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mp hQ_norm
  have hnorm_smul : Subgroup.normalizer ((g • Q : Subgroup H) : Set H) =
      g • Subgroup.normalizer (Q : Set H) := by
    ext x
    simp only [Subgroup.mem_normalizer_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, map_inv]
    constructor
    · intro hx y
      have h := hx ((ConjAct.ofConjAct g) * y * (ConjAct.ofConjAct g)⁻¹)
      simpa [mul_assoc] using h
    · intro hx y
      have h := hx ((ConjAct.ofConjAct g)⁻¹ * y * (ConjAct.ofConjAct g))
      simpa [mul_assoc] using h
  change g • (P : Subgroup H) ≤ Subgroup.normalizer ((g • Q : Subgroup H) : Set H)
  rw [hnorm_smul]
  exact conjAct_smul_mono g hP_le

/-- **Section 5 (Second-kind subgroups are divisible by $p$)** (`main.tex:1668-1680`): If
$G \triangleleft H$ is a normal subgroup of a finite group $H$ and $p^\kappa \mid |G|$, then the
number of subgroups of $G$ of order $p^\kappa$ of the second kind (with respect to $H$) is
divisible by $p$. -/
theorem dvd_natCard_secondKind_in_normal {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (G : Subgroup H) [G.Normal] :
    p ∣ Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsSecondKind p Q} := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (Subgroup H)
  let _ : Fact p.Prime := ⟨hp⟩
  let lam := (Nat.card H).factorization p
  have hlam : p ^ lam ∣ Nat.card H := Nat.ordProj_dvd (Nat.card H) p
  have hmax : ¬ p ^ (lam + 1) ∣ Nat.card H :=
    Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hp
  let Ω : Finset (Subgroup H) :=
    Finset.univ.filter fun Q ↦ Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsSecondKind p Q
  have hΩ_nat :
      Ω.card = Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsSecondKind p Q} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext; simp [Ω]
  rw [← hΩ_nat]
  let orbSet : Finset (MulAction.orbitRel.Quotient (ConjAct H) (Subgroup H)) :=
    Ω.image (Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)))
  have hsum : Ω.card = ∑ ω ∈ orbSet, (Ω.filter fun Q ↦
      Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) Q = ω).card := by
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to
        (fun Q hQ ↦ Finset.mem_image_of_mem _ hQ) (fun _ ↦ 1)).symm
  rw [hsum]
  refine Finset.dvd_sum fun ω hω ↦ ?_
  obtain ⟨Q, hQΩ, rfl⟩ := Finset.mem_image.mp hω
  obtain ⟨hQ_card, hQG, hQ_sec⟩ := (Finset.mem_filter.mp hQΩ).2
  have hmem_fib : ∀ R, R ∈ (Ω.filter fun R ↦
      Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) R =
        Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) Q) ↔
      R ∈ MulAction.orbit (ConjAct H) Q := fun R ↦ by
    simp only [Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply]
    refine ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ?_⟩
    dsimp only at hg
    subst hg
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ⟨g, rfl⟩⟩
    · exact (natCard_conjAct_smul g Q).trans hQ_card
    · rw [← ‹G.Normal›.conjAct g]
      exact conjAct_smul_mono g hQG
    · intro hfirst
      have hback := conjAct_preserves_isFirstKind g⁻¹ hfirst
      rw [inv_smul_smul] at hback
      exact hQ_sec hback
  have hfib_card : (Ω.filter fun R ↦
      Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) R =
        Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) Q).card =
      (Subgroup.normalizer (Q : Set H)).index := by
    have hstab : Subgroup.comap ConjAct.toConjAct.toMonoidHom
        (MulAction.stabilizer (ConjAct H) Q) = Subgroup.normalizer (Q : Set H) := by
      ext g
      exact Subgroup.conjAct_pointwise_smul_iff
    have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
        (MulAction.stabilizer (ConjAct H) Q)).index =
        (MulAction.stabilizer (ConjAct H) Q).index :=
      Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
    have horb : Nat.card (MulAction.orbit (ConjAct H) Q) =
        (Subgroup.normalizer (Q : Set H)).index :=
      (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct H) Q)).trans
        ((Subgroup.index_eq_card (MulAction.stabilizer (ConjAct H) Q)).symm.trans
          (hidx.symm.trans (congrArg Subgroup.index hstab)))
    rw [← horb, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
  rw [hfib_card]
  have hQ_pg : IsPGroup p Q := IsPGroup.of_card hQ_card
  have hndvd_norm : ¬ p ^ lam ∣ Nat.card (Subgroup.normalizer (Q : Set H)) :=
    (isSecondKind_iff_not_pow_dvd_natCard_normalizer hp hlam hmax hQ_pg).mp hQ_sec
  by_contra hndvd_idx
  apply hndvd_norm
  have hmul := (Subgroup.normalizer (Q : Set H)).index_mul_card
  rw [← hmul] at hlam
  exact ((hp.coprime_iff_not_dvd.mpr hndvd_idx).pow_left lam).dvd_of_dvd_mul_left hlam

/-- **Section 5 (Second-kind subgroups of $H$ are divisible by $p$)** (`main.tex:1674-1680`):
Specializing $G = \top$ in `dvd_natCard_secondKind_in_normal`, the number of subgroups of $H$ of
order $p^\kappa$ of the second kind is divisible by $p$. -/
theorem dvd_natCard_secondKind {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) :
    p ∣ Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ IsSecondKind p Q} := by
  have heq : {Q : Subgroup H | Nat.card Q = p ^ κ ∧ IsSecondKind p Q} =
      {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ (⊤ : Subgroup H) ∧ IsSecondKind p Q} := by
    ext Q; simp
  rw [heq]
  exact dvd_natCard_secondKind_in_normal hp ⊤

/-- **Section 5 (First-kind subgroups are $\equiv 1 \pmod{p}$)** (`main.tex:1685-1688`): If
$p^\kappa$ divides $|H|$, then the number of subgroups of $H$ of order $p^\kappa$ of the first kind
is congruent to $1$ modulo $p$. -/
theorem natCard_firstKind_modEq_one {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (hdvd : p ^ κ ∣ Nat.card H) :
    Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ IsFirstKind p Q} ≡ 1 [MOD p] := by
  classical
  let _ := Fintype.ofFinite (Subgroup H)
  let 𝒜 : Finset (Subgroup H) := Finset.univ.filter fun Q ↦ Nat.card Q = p ^ κ
  let 𝒜₁ : Finset (Subgroup H) := Finset.univ.filter fun Q ↦ Nat.card Q = p ^ κ ∧ IsFirstKind p Q
  let 𝒜₂ : Finset (Subgroup H) := Finset.univ.filter fun Q ↦ Nat.card Q = p ^ κ ∧ IsSecondKind p Q
  have hsplit : 𝒜.card = 𝒜₁.card + 𝒜₂.card := by
    have hunion : 𝒜₁ ∪ 𝒜₂ = 𝒜 := by
      ext Q
      simp only [𝒜, 𝒜₁, 𝒜₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [IsSecondKind]
      tauto
    have hdisj : Disjoint 𝒜₁ 𝒜₂ := by
      rw [Finset.disjoint_left]
      intro Q h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h𝒜_nat : 𝒜.card = Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [𝒜]
  have h𝒜₁_nat : 𝒜₁.card = Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ IsFirstKind p Q} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [𝒜₁]
  have h𝒜₂_nat : 𝒜₂.card = Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ IsSecondKind p Q} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [𝒜₂]
  have htot := natCard_subgroup_card_eq_prime_pow_modEq_one hp hdvd
  have h2_zero : 𝒜₂.card ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (h𝒜₂_nat ▸ dvd_natCard_secondKind hp)
  have hsum_mod : 𝒜₁.card + 𝒜₂.card ≡ 𝒜₁.card + 0 [MOD p] := (Nat.ModEq.refl _).add h2_zero
  rw [← h𝒜₁_nat]
  have h1 : 𝒜₁.card + 0 ≡ 1 [MOD p] := hsum_mod.symm.trans (hsplit ▸ (h𝒜_nat ▸ htot))
  simpa using h1

/-- **Section 5, Theorem I** (`\label{t:5-1}`, `main.tex:1625-1633`): In a finite group $H$ of
order $p^\lambda$ ($p$ prime), for any $\kappa \le \lambda$, the number of normal subgroups of
$H$ of order $p^\kappa$ is congruent to $1$ modulo $p$. -/
theorem natCard_normal_subgroup_card_eq_prime_pow_modEq_one {H : Type*} [Group H] [Finite H]
    {p lam κ : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ lam) (hκ : κ ≤ lam) :
    Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q.Normal} ≡ 1 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P_top : Sylow p H := Sylow.ofCard (⊤ : Subgroup H)
    (by rw [Subgroup.card_top, hH, hp.factorization_pow, Finsupp.single_eq_same])
  have heq : {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q.Normal} =
      {Q : Subgroup H | Nat.card Q = p ^ κ ∧ IsFirstKind p Q} := by
    ext Q
    simp only [Set.mem_ofPred_eq, IsFirstKind]
    refine ⟨fun ⟨hQ, hQ_norm⟩ ↦ ⟨hQ, P_top, le_top, ?_⟩, fun ⟨hQ, P, hQP, hQ_norm⟩ ↦ ⟨hQ, ?_⟩⟩
    · change (Q.subgroupOf (⊤ : Subgroup H)).Normal
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer le_top]
      exact (Subgroup.normalizer_eq_top_iff.mpr hQ_norm).symm ▸ le_top
    · have hP_eq : (P : Subgroup H) = ⊤ :=
        Subgroup.eq_top_of_card_eq (P : Subgroup H) (P.card_eq_multiplicity.trans
          (by rw [hH, hp.factorization_pow, Finsupp.single_eq_same]))
      have hnorm_le := (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mp hQ_norm
      rw [hP_eq, top_le_iff] at hnorm_le
      exact Subgroup.normalizer_eq_top_iff.mp hnorm_le
  rw [heq]
  exact natCard_firstKind_modEq_one hp (hH ▸ pow_dvd_pow p hκ)

/-- **$n p + 1$ form of Section 5, Theorem I** (`\label{t:5-1}`, `main.tex:1632`): The number of
normal subgroups of order $p^\kappa$ ($\kappa \le \lambda$) in a group of order $p^\lambda$ equals
$n p + 1$ for some $n \in \mathbb{N}$. -/
theorem exists_mul_add_one_eq_natCard_normal_subgroup_card_eq_prime_pow {H : Type*} [Group H]
    [Finite H] {p lam κ : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ lam) (hκ : κ ≤ lam) :
    ∃ n : ℕ, Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q.Normal} = n * p + 1 := by
  let r := Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q.Normal}
  have hmod : r ≡ 1 [MOD p] := natCard_normal_subgroup_card_eq_prime_pow_modEq_one hp hH hκ
  have h1 : r % p = 1 := by
    rw [Nat.ModEq] at hmod; rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod
  refine ⟨r / p, ?_⟩
  have hdiv := Nat.div_add_mod r p
  rw [h1, mul_comm p (r / p)] at hdiv
  exact hdiv.symm

/-! ### 3. Section 5, Theorem II (General Normal Subgroup and Direct $p$-Group Proof) -/

/-- **Section 5 (General first-kind congruence inside a normal subgroup)** (`main.tex:1708-1736`):
If $G \triangleleft H$ is a normal subgroup of a finite group $H$ and $p^\kappa$ divides $|G|$
($p$ prime), then the number of subgroups $Q \le G$ of order $p^\kappa$ of the first kind with
respect to $H$ is congruent to $1$ modulo $p$. -/
theorem natCard_firstKind_in_normal_modEq_one {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (G : Subgroup H) [G.Normal] (hdvd : p ^ κ ∣ Nat.card G) :
    Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsFirstKind p Q} ≡ 1 [MOD p] := by
  classical
  let _ := Fintype.ofFinite (Subgroup H)
  let _ := Fintype.ofFinite (Subgroup G)
  have hbij_G : {Q : Subgroup G | Nat.card Q = p ^ κ} ≃
      {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G} :=
    { toFun := fun Q ↦ ⟨Q.1.map G.subtype,
        (Subgroup.card_map_of_injective G.subtype_injective).trans Q.2,
        Subgroup.map_subtype_le Q.1⟩
      invFun := fun Q ↦ ⟨Q.1.subgroupOf G,
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe Q.2.2).toEquiv).trans Q.2.1⟩
      left_inv := fun Q ↦ Subtype.ext
        (Subgroup.comap_map_eq_self_of_injective G.subtype_injective Q.1)
      right_inv := fun Q ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le Q.2.2) }
  have htot : Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G} ≡ 1 [MOD p] := by
    rw [← Nat.card_congr hbij_G]
    exact natCard_subgroup_card_eq_prime_pow_modEq_one hp hdvd
  let 𝒜 : Finset (Subgroup H) :=
    Finset.univ.filter fun Q ↦ Nat.card Q = p ^ κ ∧ Q ≤ G
  let 𝒜₁ : Finset (Subgroup H) :=
    Finset.univ.filter fun Q ↦ Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsFirstKind p Q
  let 𝒜₂ : Finset (Subgroup H) :=
    Finset.univ.filter fun Q ↦ Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsSecondKind p Q
  have hsplit : 𝒜.card = 𝒜₁.card + 𝒜₂.card := by
    have hunion : 𝒜₁ ∪ 𝒜₂ = 𝒜 := by
      ext Q
      simp only [𝒜, 𝒜₁, 𝒜₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [IsSecondKind]
      tauto
    have hdisj : Disjoint 𝒜₁ 𝒜₂ := by
      rw [Finset.disjoint_left]
      intro Q h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h𝒜_nat : 𝒜.card = Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [𝒜]
  have h𝒜₁_nat :
      𝒜₁.card = Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsFirstKind p Q} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [𝒜₁]
  have h𝒜₂_nat :
      𝒜₂.card = Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsSecondKind p Q} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [𝒜₂]
  have h2_zero : 𝒜₂.card ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (h𝒜₂_nat ▸ dvd_natCard_secondKind_in_normal hp G)
  have hsum_mod : 𝒜₁.card + 𝒜₂.card ≡ 𝒜₁.card + 0 [MOD p] := (Nat.ModEq.refl _).add h2_zero
  rw [← h𝒜₁_nat]
  have h1 : 𝒜₁.card + 0 ≡ 1 [MOD p] := hsum_mod.symm.trans (hsplit ▸ (h𝒜_nat ▸ htot))
  simpa using h1

/-- **Section 5, Theorem II** (`\label{t:5-2}`, `main.tex:1691-1704`): If $H$ is a finite group of
order $p^\lambda$ ($p$ prime) and $G \triangleleft H$ is a normal subgroup whose order is
divisible by $p^\kappa$, then the number of subgroups $Q \le G$ of order $p^\kappa$ that are
normal in $H$ is congruent to $1$ modulo $p$. -/
theorem natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one {H : Type*} [Group H] [Finite H]
    {p lam κ : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ lam)
    (G : Subgroup H) [G.Normal] (hdvd : p ^ κ ∣ Nat.card G) :
    Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ Q.Normal} ≡ 1 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P_top : Sylow p H := Sylow.ofCard (⊤ : Subgroup H)
    (by rw [Subgroup.card_top, hH, hp.factorization_pow, Finsupp.single_eq_same])
  have heq : {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ Q.Normal} =
      {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ IsFirstKind p Q} := by
    ext Q
    simp only [Set.mem_ofPred_eq, IsFirstKind]
    refine ⟨fun ⟨hQ, hQG, hQ_norm⟩ ↦ ⟨hQ, hQG, P_top, le_top, ?_⟩,
      fun ⟨hQ, hQG, P, hQP, hQ_norm⟩ ↦ ⟨hQ, hQG, ?_⟩⟩
    · change (Q.subgroupOf (⊤ : Subgroup H)).Normal
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer le_top]
      exact (Subgroup.normalizer_eq_top_iff.mpr hQ_norm).symm ▸ le_top
    · have hP_eq : (P : Subgroup H) = ⊤ :=
        Subgroup.eq_top_of_card_eq (P : Subgroup H) (P.card_eq_multiplicity.trans
          (by rw [hH, hp.factorization_pow, Finsupp.single_eq_same]))
      have hnorm_le := (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mp hQ_norm
      rw [hP_eq, top_le_iff] at hnorm_le
      exact Subgroup.normalizer_eq_top_iff.mp hnorm_le
  rw [heq]
  exact natCard_firstKind_in_normal_modEq_one hp G hdvd

/-- **$n p + 1$ form of Section 5, Theorem II** (`\label{t:5-2}`, `main.tex:1695-1704`): Under the
hypotheses of Theorem II, the number of subgroups of $G$ of order $p^\kappa$ that are normal in
$H$ equals $n p + 1$ for some $n \in \mathbb{N}$. -/
theorem exists_mul_add_one_eq_natCard_normal_subgroup_le_card_eq_prime_pow {H : Type*} [Group H]
    [Finite H] {p lam κ : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ lam)
    (G : Subgroup H) [G.Normal] (hdvd : p ^ κ ∣ Nat.card G) :
    ∃ n : ℕ, Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ Q.Normal} = n * p + 1 := by
  let r := Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ Q.Normal}
  have hmod : r ≡ 1 [MOD p] := natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one hp hH G hdvd
  have h1 : r % p = 1 := by
    rw [Nat.ModEq] at hmod; rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod
  refine ⟨r / p, ?_⟩
  have hdiv := Nat.div_add_mod r p
  rw [h1, mul_comm p (r / p)] at hdiv
  exact hdiv.symm

/-- **Section 5, Equation `(4.)`** (`\label{e:5-4}`, `main.tex:1745-1781`): In a finite group $H$
of order $p^\lambda$, if $G \triangleleft H$ is a normal subgroup whose order is divisible by $p$,
then the number of subgroups of $G$ of order $p$ that are normal in $H$ is congruent to $1$
modulo $p$ (via $G \sqcap Z(H)$ and Section 1, Theorems III and V). -/
theorem natCard_normal_prime_le_normal_modEq_one {H : Type*} [Group H] [Finite H]
    {p lam : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ lam)
    (G : Subgroup H) [G.Normal] (hdvd : p ∣ Nat.card G) :
    Nat.card {A : Subgroup H | Nat.card A = p ∧ A ≤ G ∧ A.Normal} ≡ 1 [MOD p] := by
  let ZG : Subgroup H := G ⊓ Subgroup.center H
  have hG_nontriv : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (Nat.lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdvd))
  obtain ⟨z, hzZG, hoz⟩ := exists_mem_inf_center_orderOf_eq_prime hp hH G inferInstance
  have hp_dvd_ZG : p ∣ Nat.card ZG := by
    have hz_card : Nat.card (Subgroup.zpowers z) = p := by rw [Nat.card_zpowers, hoz]
    exact hz_card ▸ Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hzZG)
  have hbij : {A : Subgroup ZG | Nat.card A = p} ≃
      {A : Subgroup H | Nat.card A = p ∧ A ≤ G ∧ A.Normal} :=
    { toFun := fun A ↦
        ⟨A.1.map ZG.subtype,
          (Subgroup.card_map_of_injective ZG.subtype_injective).trans A.2,
          (Subgroup.map_subtype_le A.1).trans inf_le_left,
          Subgroup.normal_of_le_center ((Subgroup.map_subtype_le A.1).trans inf_le_right)⟩
      invFun := fun A ↦
        ⟨A.1.subgroupOf ZG, by
          have _ : A.1.Normal := A.2.2.2
          have hA_cent : A.1 ≤ Subgroup.center H := normal_prime_le_center hp hH A.1 A.2.1
          have hAZG : A.1 ≤ ZG := le_inf A.2.2.1 hA_cent
          exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAZG).toEquiv).trans A.2.1⟩
      left_inv := fun A ↦ Subtype.ext
        (Subgroup.comap_map_eq_self_of_injective ZG.subtype_injective A.1)
      right_inv := fun A ↦ by
        apply Subtype.ext
        dsimp only
        have _ : A.1.Normal := A.2.2.2
        have hA_cent : A.1 ≤ Subgroup.center H := normal_prime_le_center hp hH A.1 A.2.1
        exact Subgroup.map_subgroupOf_eq_of_le (le_inf A.2.2.1 hA_cent) }
  rw [← Nat.card_congr hbij]
  exact natCard_subgroup_card_eq_prime_modEq_one hp hp_dvd_ZG

section DirectSection5Proof

universe u

private lemma direct_theorem2_aux :
    ∀ κ : ℕ, ∀ {H : Type u} [Group H] [Finite H] {p lam : ℕ},
      p.Prime → Nat.card H = p ^ lam → ∀ (G : Subgroup H) [G.Normal],
      p ^ κ ∣ Nat.card G →
      Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ Q.Normal} ≡ 1 [MOD p] := by
  intro κ
  induction κ with
  | zero =>
    intro H _ _ p lam _ _ G _ _
    have hunique : {Q : Subgroup H | Nat.card Q = p ^ 0 ∧ Q ≤ G ∧ Q.Normal} = {⊥} := by
      ext Q
      simp only [pow_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subgroup.card_eq_one]
      exact ⟨fun ⟨h1, _, _⟩ ↦ h1, by rintro rfl; exact ⟨rfl, bot_le, inferInstance⟩⟩
    rw [hunique, Nat.card_coe_set_eq, Set.ncard_singleton]
  | succ m ih =>
    intro H _ _ p lam hp hH G _ hdvd
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [zero_add, pow_one] at hdvd ⊢
      exact natCard_normal_prime_le_normal_modEq_one hp hH G hdvd
    · classical
      let _ := Fintype.ofFinite (Subgroup H)
      let 𝒜 : Finset (Subgroup H) :=
        Finset.univ.filter fun A ↦ Nat.card A = p ∧ A ≤ G ∧ A.Normal
      let ℬ : Finset (Subgroup H) :=
        Finset.univ.filter fun B ↦ Nat.card B = p ^ (m + 1) ∧ B ≤ G ∧ B.Normal
      have hdouble : ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card = ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card :=
        sum_card_filter_le_eq_sum_card_filter_ge 𝒜 ℬ
      have h𝒜_each : ∀ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card ≡ 1 [MOD p] := by
        intro A hA
        obtain ⟨hA_card, hAG, hA_norm⟩ := (Finset.mem_filter.mp hA).2
        have _ : A.Normal := hA_norm
        have hH_quot : Nat.card (H ⧸ A) = p ^ (lam - 1) := by
          have hmul := A.index_mul_card
          rw [A.index_eq_card, hA_card, hH] at hmul
          have hlam1 : 1 ≤ lam := by
            have hA_dvd : p ∣ Nat.card H := hA_card ▸ Subgroup.card_subgroup_dvd_card A
            rw [hH] at hA_dvd
            by_contra hlt
            have hlam0 : lam = 0 := by omega
            rw [hlam0, pow_zero] at hA_dvd
            exact hp.not_dvd_one hA_dvd
          have hpow : p ^ (lam - 1) * p = p ^ lam := by
            rw [← pow_succ, Nat.sub_add_cancel hlam1]
          rw [← hpow] at hmul
          exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
        let G' : Subgroup (H ⧸ A) := G.map (QuotientGroup.mk' A)
        have hG'_norm : G'.Normal :=
          Subgroup.Normal.map ‹G.Normal› (QuotientGroup.mk' A)
            (QuotientGroup.mk'_surjective A)
        have hG'_dvd : p ^ m ∣ Nat.card G' := by
          have hker_le : (QuotientGroup.mk' A).ker ≤ G := by
            rw [QuotientGroup.ker_mk']; exact hAG
          have hcomap : G'.comap (QuotientGroup.mk' A) = G :=
            Subgroup.comap_map_eq_self hker_le
          have hmul := natCard_comap_mk'_eq A G'
          rw [hcomap, hA_card] at hmul
          rw [hmul, pow_succ] at hdvd
          exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd
        have hbij : {Q : Subgroup (H ⧸ A) | Nat.card Q = p ^ m ∧ Q ≤ G' ∧ Q.Normal} ≃
            {B : Subgroup H | Nat.card B = p ^ (m + 1) ∧ B ≤ G ∧ B.Normal ∧ A ≤ B} :=
          { toFun := fun Q ↦
              ⟨Q.1.comap (QuotientGroup.mk' A), by
                have hcard : Nat.card (Q.1.comap (QuotientGroup.mk' A)) = p ^ (m + 1) := by
                  rw [natCard_comap_mk'_eq A Q.1, Q.2.1, hA_card, pow_succ]
                have hleG : Q.1.comap (QuotientGroup.mk' A) ≤ G := by
                  have hker_le : (QuotientGroup.mk' A).ker ≤ G := by
                    rw [QuotientGroup.ker_mk']; exact hAG
                  rw [← Subgroup.comap_map_eq_self hker_le]
                  exact Subgroup.comap_mono Q.2.2.1
                have hnorm : (Q.1.comap (QuotientGroup.mk' A)).Normal :=
                  Subgroup.Normal.comap Q.2.2.2 (QuotientGroup.mk' A)
                have hleA : A ≤ Q.1.comap (QuotientGroup.mk' A) := fun _ hx ↦
                  Subgroup.ker_le_comap (QuotientGroup.mk' A) Q.1
                    ((QuotientGroup.ker_mk' A).symm ▸ hx)
                exact ⟨hcard, hleG, hnorm, hleA⟩⟩
            invFun := fun B ↦
              ⟨B.1.map (QuotientGroup.mk' A), by
                have hker_le : (QuotientGroup.mk' A).ker ≤ B.1 := by
                  rw [QuotientGroup.ker_mk']; exact B.2.2.2.2
                have hcomap : (B.1.map (QuotientGroup.mk' A)).comap
                    (QuotientGroup.mk' A) = B.1 :=
                  Subgroup.comap_map_eq_self hker_le
                have h1 := natCard_comap_mk'_eq A (B.1.map (QuotientGroup.mk' A))
                rw [hcomap, B.2.1, hA_card] at h1
                conv_lhs at h1 => rw [pow_succ]
                have hcard : Nat.card (B.1.map (QuotientGroup.mk' A)) = p ^ m :=
                  (Nat.eq_of_mul_eq_mul_right hp.pos h1).symm
                have hnorm : (B.1.map (QuotientGroup.mk' A)).Normal :=
                  Subgroup.Normal.map B.2.2.2.1 (QuotientGroup.mk' A)
                    (QuotientGroup.mk'_surjective A)
                exact ⟨hcard, Subgroup.map_mono B.2.2.1, hnorm⟩⟩
            left_inv := fun Q ↦ Subtype.ext
              (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A) Q.1)
            right_inv := fun B ↦ by
              apply Subtype.ext
              dsimp only
              have hker_le : (QuotientGroup.mk' A).ker ≤ B.1 := by
                rw [QuotientGroup.ker_mk']; exact B.2.2.2.2
              exact Subgroup.comap_map_eq_self hker_le }
        have hcard_fib : (ℬ.filter (A ≤ ·)).card =
            Nat.card {Q : Subgroup (H ⧸ A) | Nat.card Q = p ^ m ∧ Q ≤ G' ∧ Q.Normal} := by
          rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, ← Set.toFinset_card]
          congr 1; ext B
          simp only [ℬ, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
            Set.mem_ofPred_eq, and_assoc]
        rw [hcard_fib]
        exact ih hp hH_quot G' hG'_dvd
      have hsum_mod_of : ∀ (s : Finset (Subgroup H)) (f : Subgroup H → ℕ),
          (∀ x ∈ s, f x ≡ 1 [MOD p]) → ∑ x ∈ s, f x ≡ s.card [MOD p] := by
        intro s f hf
        induction s using Finset.induction with
        | empty => exact Nat.ModEq.refl 0
        | insert x s hx ihs =>
          rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, add_comm]
          exact (ihs fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)).add
            (hf x (Finset.mem_insert_self x s))
      have h𝒜_mod : ∑ A ∈ 𝒜, (ℬ.filter (A ≤ ·)).card ≡ 𝒜.card [MOD p] :=
        hsum_mod_of 𝒜 _ h𝒜_each
      have hℬ_each : ∀ B ∈ ℬ, (𝒜.filter (· ≤ B)).card ≡ 1 [MOD p] := by
        intro B hB
        obtain ⟨hB_card, hBG, hB_norm⟩ := (Finset.mem_filter.mp hB).2
        have _ : B.Normal := hB_norm
        have hp_B : p ∣ Nat.card B := by
          rw [hB_card, pow_succ]
          exact dvd_mul_left p (p ^ m)
        have hcard_fib : (𝒜.filter (· ≤ B)).card =
            Nat.card {A : Subgroup H | Nat.card A = p ∧ A ≤ B ∧ A.Normal} := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
          congr 1; ext A
          simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨hA, _, hAn⟩, hAB⟩ ↦ ⟨hA, hAB, hAn⟩,
            fun ⟨hA, hAB, hAn⟩ ↦ ⟨⟨hA, hAB.trans hBG, hAn⟩, hAB⟩⟩
        rw [hcard_fib]
        exact natCard_normal_prime_le_normal_modEq_one hp hH B hp_B
      have hℬ_mod : ∑ B ∈ ℬ, (𝒜.filter (· ≤ B)).card ≡ ℬ.card [MOD p] :=
        hsum_mod_of ℬ _ hℬ_each
      have h𝒜_dvd : p ∣ Nat.card G := (pow_one p ▸ pow_dvd_pow p (Nat.succ_pos m)).trans hdvd
      have h𝒜_1 : 𝒜.card ≡ 1 [MOD p] := by
        have h𝒜_nat : 𝒜.card = Nat.card {A : Subgroup H | Nat.card A = p ∧ A ≤ G ∧ A.Normal} := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [𝒜]
        rw [h𝒜_nat]
        exact natCard_normal_prime_le_normal_modEq_one hp hH G h𝒜_dvd
      have hℬ_nat : ℬ.card =
          Nat.card {B : Subgroup H | Nat.card B = p ^ (m + 1) ∧ B ≤ G ∧ B.Normal} := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext; simp [ℬ]
      rw [← hℬ_nat]
      exact hℬ_mod.symm.trans (hdouble ▸ (h𝒜_mod.trans h𝒜_1))

end DirectSection5Proof

/-- **Section 5, Direct inductive proof of Theorem II** (`\label{t:5-2}`, `main.tex:1739-1845`):
Proves Theorem II directly by induction on $\kappa$ via double counting incidence between
normal subgroups of $H$ of order $p$ inside $G$ (`\label{e:5-5}`) and normal subgroups of $H$
of order $p^\kappa$ inside $G$ (`\label{e:5-6}`). -/
theorem natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one_direct {H : Type*} [Group H]
    [Finite H] {p lam κ : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ lam)
    (G : Subgroup H) [G.Normal] (hdvd : p ^ κ ∣ Nat.card G) :
    Nat.card {Q : Subgroup H | Nat.card Q = p ^ κ ∧ Q ≤ G ∧ Q.Normal} ≡ 1 [MOD p] :=
  direct_theorem2_aux κ hp hH G hdvd

end Papers.arxiv_1608_08813
