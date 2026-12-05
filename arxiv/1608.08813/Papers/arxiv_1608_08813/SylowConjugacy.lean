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

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_1608_08813.NormalPSubgroups

import Mathlib.GroupTheory.Perm.Fin

/-!
# Sylow Intersection Congruences, Normalizer Conjugacy, and Class Bijection (Section 5)

This module formalizes the second half of Section 5 (`main.tex:1854-2119`) of F. G. Frobenius's
1895 paper *Verallgemeinerung des Sylow'schen Satzes* (in R. Andreev's English translation,
`arXiv:1608.08813v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sylow intersection congruence and Equation `(7.)` (`\label{e:5-7}`, `main.tex:1889-1960`)**:
  - `Papers.arxiv_1608_08813.natCard_sylow_modEq_one_pow_sub`
  - `Papers.arxiv_1608_08813.natCard_orbit_conjAct_modEq_normalizer_sylow` (`\label{e:5-7}`)
- **Section 5, Theorem III (`\label{t:5-3}`, `main.tex:1976-2058`)**:
  - `Papers.arxiv_1608_08813.conj_in_normalizer_of_conj_of_normal_sylow`
- **Conjugacy-class bijection (`main.tex:1964-1970, 2061-2119`)**:
  - `Papers.arxiv_1608_08813.normalSylowOrbitEquivFirstKindOrbit`
  - `Papers.arxiv_1608_08813.natCard_normalSylowOrbits_eq_natCard_firstKindOrbits`
- **Non-trivial intended-domain witness on `Equiv.Perm (Fin 4)`**:
  - `Papers.arxiv_1608_08813.perm_fin_four_sylow_witness`

## Source correspondence

* Section 5, Sylow intersection bound (`main.tex:1889-1909`):
  `natCard_sylow_modEq_one_pow_sub`.
* Section 5, Equation `(7.)` (`\label{e:5-7}`, `main.tex:1912-1960`):
  `natCard_orbit_conjAct_modEq_normalizer_sylow`.
* Section 5, Theorem III (`\label{t:5-3}`, `main.tex:1976-2058`):
  `conj_in_normalizer_of_conj_of_normal_sylow`.
* Section 5, Conjugacy-class bijection (`main.tex:1964-1970, 2061-2119`):
  `normalSylowOrbitEquivFirstKindOrbit`, `natCard_normalSylowOrbits_eq_natCard_firstKindOrbits`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_1608_08813

/-! ### 1. Sylow Intersection Congruence and Equation `(7.)` -/

/-- **Section 5 (Sylow intersection congruence)** (`main.tex:1889-1909`): Let $p^\lambda$ be the
highest power of $p$ dividing $|H|$, let $P \in \mathrm{Syl}_p(H)$, and suppose every distinct
Sylow $p$-subgroup $P_1 \ne P$ intersects $P$ in order at most $p^\delta$ ($\delta \le \lambda$).
Then the number of Sylow $p$-subgroups of $H$ (and $[H : N_H(P)]$) is congruent to $1$ modulo
$p^{\lambda - \delta}$. -/
theorem natCard_sylow_modEq_one_pow_sub {H : Type*} [Group H] [Finite H]
    {p lam δ : ℕ} (hp : p.Prime) (hlam : p ^ lam ∣ Nat.card H)
    (hmax : ¬ p ^ (lam + 1) ∣ Nat.card H) (hδ : δ ≤ lam)
    (P : Sylow p H)
    (hinter : ∀ P₁ : Sylow p H, P₁ ≠ P →
      Nat.card ((P : Subgroup H) ⊓ (P₁ : Subgroup H) : Subgroup H) ≤ p ^ δ) :
    Nat.card (Sylow p H) ≡ 1 [MOD p ^ (lam - δ)] := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (Sylow p H)
  let _ := Fintype.ofFinite P
  have hfac : (Nat.card H).factorization p = lam := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
      Nat.card_pos.ne').mpr hlam p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
    have h2 : ¬ lam + 1 ≤ (Nat.card H).factorization p := fun hle ↦
      hmax ((pow_dvd_pow p hle).trans (Nat.ordProj_dvd (Nat.card H) p))
    omega
  have hP_card : Nat.card (P : Subgroup H) = p ^ lam := hfac ▸ P.card_eq_multiplicity
  let 𝒮 : Finset (Sylow p H) := Finset.univ.erase P
  let orbSet : Finset (MulAction.orbitRel.Quotient P (Sylow p H)) :=
    𝒮.image (Quotient.mk (MulAction.orbitRel P (Sylow p H)))
  have hsum : 𝒮.card = ∑ ω ∈ orbSet, (𝒮.filter fun Q ↦
      Quotient.mk (MulAction.orbitRel P (Sylow p H)) Q = ω).card := by
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to
        (fun Q hQ ↦ Finset.mem_image_of_mem _ hQ) (fun _ ↦ 1)).symm
  have hdvd_sum : p ^ (lam - δ) ∣ 𝒮.card := by
    rw [hsum]
    refine Finset.dvd_sum fun ω hω ↦ ?_
    obtain ⟨P₁, hP₁_mem, rfl⟩ := Finset.mem_image.mp hω
    have hP₁_ne : P₁ ≠ P := (Finset.mem_erase.mp hP₁_mem).1
    have hmem_fib : ∀ Q, Q ∈ (𝒮.filter fun Q ↦
        Quotient.mk (MulAction.orbitRel P (Sylow p H)) Q =
          Quotient.mk (MulAction.orbitRel P (Sylow p H)) P₁) ↔
        Q ∈ MulAction.orbit P P₁ := fun Q ↦ by
      simp only [𝒮, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Quotient.eq,
        MulAction.orbitRel_apply]
      refine ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨fun hQP ↦ hP₁_ne ?_, ⟨g, hg⟩⟩⟩
      dsimp only at hg
      have hfix : P ∈ MulAction.fixedPoints P (Sylow p H) :=
        P.isPGroup.sylow_mem_fixedPoints_iff.mpr le_rfl
      have hP₁_eq : P₁ = g⁻¹ • P := eq_inv_smul_iff.mpr (hg.trans hQP)
      rw [hP₁_eq, hfix g⁻¹]
    have hfib_card : (𝒮.filter fun Q ↦
        Quotient.mk (MulAction.orbitRel P (Sylow p H)) Q =
          Quotient.mk (MulAction.orbitRel P (Sylow p H)) P₁).card =
        Nat.card (MulAction.orbit P P₁) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
    rw [hfib_card, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P P₁)]
    have hstab_eq : MulAction.stabilizer P P₁ =
        ((P : Subgroup H) ⊓ (P₁ : Subgroup H)).subgroupOf (P : Subgroup H) := by
      ext ⟨g, hg⟩
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf, hg,
        true_and]
      have hnorm_iff : g • P₁ = P₁ ↔ g ∈ Subgroup.normalizer ((P₁ : Subgroup H) : Set H) := by
        constructor
        · intro h
          rw [← Subgroup.conjAct_pointwise_smul_iff]
          exact congrArg (fun S : Sylow p H ↦ (S : Subgroup H)) h
        · intro h
          apply Sylow.ext
          rw [← Subgroup.conjAct_pointwise_smul_iff] at h
          exact h
      change g • P₁ = P₁ ↔ g ∈ (P₁ : Subgroup H)
      rw [hnorm_iff]
      have hinf := P.isPGroup.inf_normalizer_sylow P₁
      constructor
      · intro hgn
        have hmem : g ∈ (P : Subgroup H) ⊓ Subgroup.normalizer (P₁ : Set H) := ⟨hg, hgn⟩
        rw [hinf] at hmem
        exact hmem.2
      · intro hgP₁
        have hmem : g ∈ (P : Subgroup H) ⊓ (P₁ : Subgroup H) := ⟨hg, hgP₁⟩
        rw [← hinf] at hmem
        exact hmem.2
    have hstab_card : Nat.card (MulAction.stabilizer P P₁) =
        Nat.card ((P : Subgroup H) ⊓ (P₁ : Subgroup H) : Subgroup H) := by
      rw [hstab_eq]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    have hinf_dvd : Nat.card ((P : Subgroup H) ⊓ (P₁ : Subgroup H) : Subgroup H) ∣ p ^ lam :=
      hP_card ▸ Subgroup.card_dvd_of_le inf_le_left
    obtain ⟨μ, hμ_le_lam, hinf_card⟩ := (Nat.dvd_prime_pow hp).mp hinf_dvd
    have hμ_le_δ : μ ≤ δ := by
      have hle := hinter P₁ hP₁_ne
      rw [hinf_card] at hle
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hmul := (MulAction.stabilizer P P₁).index_mul_card
    rw [hstab_card, hinf_card, hP_card] at hmul
    have hpow : p ^ (lam - μ) * p ^ μ = p ^ lam := by
      rw [← pow_add, Nat.sub_add_cancel hμ_le_lam]
    rw [← hpow] at hmul
    have hidx : (MulAction.stabilizer P P₁).index = p ^ (lam - μ) :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos μ) hmul
    rw [← (MulAction.stabilizer P P₁).index_eq_card, hidx]
    exact pow_dvd_pow p (by omega : lam - δ ≤ lam - μ)
  have htot : Nat.card (Sylow p H) = 𝒮.card + 1 := by
    rw [Nat.card_eq_fintype_card, Finset.card_erase_of_mem (Finset.mem_univ P), Finset.card_univ]
    have hpos : 0 < Fintype.card (Sylow p H) := Fintype.card_pos_iff.mpr ⟨P⟩
    omega
  rw [htot, add_comm]
  have hmod := (Nat.modEq_zero_iff_dvd.mpr hdvd_sum).add_left 1
  simpa using hmod

/-- **Section 5 (Equation `(7.)` and normalizer orbit congruence)** (`\label{e:5-7}`,
`main.tex:1912-1960`): Let $p^\lambda$ be the highest power of $p$ dividing $|H|$, let
$P \in \mathrm{Syl}_p(H)$, and let $Q \triangleleft P$ be a normal subgroup of $P$. Write
$P' = N_H(P)$ (order $p'$), $Q' = N_H(Q)$ (order $q'$), and $R = P' \sqcap Q'$ (order $r$).
If every distinct Sylow $p$-subgroup $P_1 \ne P$ satisfies $|P \sqcap P_1| \le p^\delta$
($\delta \le \lambda$), then:
1. $q' / r \equiv 1 \pmod{p^{\lambda - \delta}}$,
2. $h / q' \equiv p' / r \pmod{p^{\lambda - \delta}}$ (Equation `(7.)`), and
3. the conjugation orbit of $Q$ under $H$ has cardinality congruent modulo $p^{\lambda - \delta}$
   to the conjugation orbit of $Q$ under $P'$. -/
theorem natCard_orbit_conjAct_modEq_normalizer_sylow {H : Type*} [Group H] [Finite H]
    {p lam δ : ℕ} (hp : p.Prime) (hlam : p ^ lam ∣ Nat.card H)
    (hmax : ¬ p ^ (lam + 1) ∣ Nat.card H) (hδ : δ ≤ lam)
    (P : Sylow p H) (Q : Subgroup H) (hQP : Q ≤ (P : Subgroup H))
    (hQ_norm : (Q.subgroupOf (P : Subgroup H)).Normal)
    (hinter : ∀ P₁ : Sylow p H, P₁ ≠ P →
      Nat.card ((P : Subgroup H) ⊓ (P₁ : Subgroup H) : Subgroup H) ≤ p ^ δ) :
    let P' := Subgroup.normalizer (P : Set H)
    let Q' := Subgroup.normalizer (Q : Set H)
    let R := P' ⊓ Q'
    Nat.card Q' / Nat.card R ≡ 1 [MOD p ^ (lam - δ)] ∧
      Nat.card H / Nat.card Q' ≡ Nat.card P' / Nat.card R [MOD p ^ (lam - δ)] ∧
      Nat.card (MulAction.orbit (ConjAct H) Q) ≡
        Nat.card (MulAction.orbit (ConjAct P') (Q.subgroupOf P')) [MOD p ^ (lam - δ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P' := Subgroup.normalizer (P : Set H)
  let Q' := Subgroup.normalizer (Q : Set H)
  let R := P' ⊓ Q'
  have hfac : (Nat.card H).factorization p = lam := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
      Nat.card_pos.ne').mpr hlam p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
    have h2 : ¬ lam + 1 ≤ (Nat.card H).factorization p := fun hle ↦
      hmax ((pow_dvd_pow p hle).trans (Nat.ordProj_dvd (Nat.card H) p))
    omega
  have hP_card : Nat.card (P : Subgroup H) = p ^ lam := hfac ▸ P.card_eq_multiplicity
  have hP_le_P' : (P : Subgroup H) ≤ P' := Subgroup.le_normalizer
  have hP_le_Q' : (P : Subgroup H) ≤ Q' :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mp hQ_norm
  have hlam_Q' : p ^ lam ∣ Nat.card Q' := hP_card ▸ Subgroup.card_dvd_of_le hP_le_Q'
  have hmax_Q' : ¬ p ^ (lam + 1) ∣ Nat.card Q' := fun hdvd ↦
    hmax (hdvd.trans (Subgroup.card_subgroup_dvd_card Q'))
  let P₀_sub : Subgroup Q' := (P : Subgroup H).subgroupOf Q'
  have hP₀_card : Nat.card P₀_sub = p ^ lam :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_Q').toEquiv).trans hP_card
  have hfac_Q' : (Nat.card Q').factorization p = lam := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
      Nat.card_pos.ne').mpr hlam_Q' p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
    have h2 : ¬ lam + 1 ≤ (Nat.card Q').factorization p := fun hle ↦
      hmax_Q' ((pow_dvd_pow p hle).trans (Nat.ordProj_dvd (Nat.card Q') p))
    omega
  let P₀ : Sylow p Q' := Sylow.ofCard P₀_sub (hfac_Q'.symm ▸ hP₀_card)
  have hinter_Q' : ∀ P₁₀ : Sylow p Q', P₁₀ ≠ P₀ →
      Nat.card ((P₀ : Subgroup Q') ⊓ (P₁₀ : Subgroup Q') : Subgroup Q') ≤ p ^ δ := by
    intro P₁₀ hne
    let P₁_sub : Subgroup H := (P₁₀ : Subgroup Q').map Q'.subtype
    have hP₁_card : Nat.card P₁_sub = p ^ lam := by
      rw [Subgroup.card_map_of_injective Q'.subtype_injective]
      exact hfac_Q' ▸ P₁₀.card_eq_multiplicity
    let P₁ : Sylow p H := Sylow.ofCard P₁_sub (hfac.symm ▸ hP₁_card)
    have hP₁_ne : P₁ ≠ P := by
      intro heq
      apply hne
      apply Sylow.ext
      have h1 := congrArg (fun S : Sylow p H ↦ (S : Subgroup H).subgroupOf Q') heq
      dsimp only [P₁, P₀, Sylow.coe_ofCard, P₁_sub, P₀_sub] at h1
      ext x
      have hx1 := SetLike.ext_iff.mp h1 x
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
        Subtype.coe_inj, exists_eq_right] at hx1
      change x ∈ (P₁₀ : Subgroup Q') ↔ (x : H) ∈ (P : Subgroup H)
      exact hx1
    have hmap_inf : (((P₀ : Subgroup Q') ⊓ (P₁₀ : Subgroup Q') : Subgroup Q').map Q'.subtype) =
        (P : Subgroup H) ⊓ (P₁ : Subgroup H) := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_inf, P₀, P₁, Sylow.coe_ofCard, P₀_sub, P₁_sub,
        Subgroup.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨hyP, hy10⟩, rfl⟩
        exact ⟨hyP, y, hy10, rfl⟩
      · rintro ⟨hxP, y, hy10, rfl⟩
        exact ⟨y, ⟨hxP, hy10⟩, rfl⟩
    rw [← Subgroup.card_map_of_injective Q'.subtype_injective, hmap_inf]
    exact hinter P₁ hP₁_ne
  have hQ'_sylow : Nat.card (Sylow p Q') ≡ 1 [MOD p ^ (lam - δ)] :=
    natCard_sylow_modEq_one_pow_sub hp hlam_Q' hmax_Q' hδ P₀ hinter_Q'
  have hR_eq : (Subgroup.normalizer ((P₀ : Subgroup Q') : Set Q')).map Q'.subtype = R := by
    ext x
    simp only [R, P', Q', Subgroup.mem_map, Subgroup.mem_normalizer_iff, Subgroup.mem_inf,
      P₀, Sylow.coe_ofCard, P₀_sub, Subgroup.coe_subtype]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun z ↦ ?_, y.2⟩
      constructor
      · intro hz
        exact (hy ⟨z, hP_le_Q' hz⟩).mp hz
      · intro hz
        have hzQ' : z ∈ Q' := by
          have h := Q'.mul_mem (Q'.mul_mem (Q'.inv_mem y.2) (hP_le_Q' hz)) y.2
          simpa [mul_assoc] using h
        exact (hy ⟨z, hzQ'⟩).mpr hz
    · rintro ⟨hxP', hxQ'⟩
      refine ⟨⟨x, hxQ'⟩, fun y ↦ ?_, rfl⟩
      exact hxP' (y : H)
  have hR_card : Nat.card R = Nat.card (Subgroup.normalizer ((P₀ : Subgroup Q') : Set Q')) := by
    rw [← hR_eq]
    exact Subgroup.card_map_of_injective Q'.subtype_injective
  have hq'_div : Nat.card Q' / Nat.card R = Nat.card (Sylow p Q') := by
    rw [P₀.card_eq_index_normalizer, hR_card]
    have hmul := (Subgroup.normalizer ((P₀ : Subgroup Q') : Set Q')).index_mul_card
    exact Nat.div_eq_of_eq_mul_left Nat.card_pos hmul.symm
  have hH_sylow : Nat.card (Sylow p H) ≡ 1 [MOD p ^ (lam - δ)] :=
    natCard_sylow_modEq_one_pow_sub hp hlam hmax hδ P hinter
  have hh_div : Nat.card H / Nat.card P' = Nat.card (Sylow p H) := by
    rw [P.card_eq_index_normalizer]
    have hmul := (Subgroup.normalizer (P : Set H)).index_mul_card
    exact Nat.div_eq_of_eq_mul_left Nat.card_pos hmul.symm
  have h1 : Nat.card Q' / Nat.card R ≡ 1 [MOD p ^ (lam - δ)] := by
    rwa [hq'_div]
  have hR_le_Q' : R ≤ Q' := inf_le_right
  have hR_le_P' : R ≤ P' := inf_le_left
  have hprod_eq : (Nat.card H / Nat.card Q') * (Nat.card Q' / Nat.card R) =
      (Nat.card H / Nat.card P') * (Nat.card P' / Nat.card R) := by
    have hd1 : Nat.card Q' ∣ Nat.card H := Subgroup.card_subgroup_dvd_card Q'
    have hd2 : Nat.card R ∣ Nat.card Q' := Subgroup.card_dvd_of_le hR_le_Q'
    have hd3 : Nat.card P' ∣ Nat.card H := Subgroup.card_subgroup_dvd_card P'
    have hd4 : Nat.card R ∣ Nat.card P' := Subgroup.card_dvd_of_le hR_le_P'
    rw [Nat.div_mul_div_comm hd1 hd2, Nat.div_mul_div_comm hd3 hd4,
      mul_comm (Nat.card Q') (Nat.card R), mul_comm (Nat.card P') (Nat.card R),
      Nat.mul_div_mul_right _ _ Nat.card_pos, Nat.mul_div_mul_right _ _ Nat.card_pos]
  have h2 : Nat.card H / Nat.card Q' ≡ Nat.card P' / Nat.card R [MOD p ^ (lam - δ)] := by
    calc Nat.card H / Nat.card Q'
        = (Nat.card H / Nat.card Q') * 1 := (mul_one _).symm
      _ ≡ (Nat.card H / Nat.card Q') * (Nat.card Q' / Nat.card R) [MOD p ^ (lam - δ)] :=
          (Nat.ModEq.refl _).mul h1.symm
      _ = (Nat.card H / Nat.card P') * (Nat.card P' / Nat.card R) := hprod_eq
      _ ≡ 1 * (Nat.card P' / Nat.card R) [MOD p ^ (lam - δ)] :=
          (hh_div ▸ hH_sylow).mul (Nat.ModEq.refl _)
      _ = Nat.card P' / Nat.card R := one_mul _
  have horb_H : Nat.card (MulAction.orbit (ConjAct H) Q) = Nat.card H / Nat.card Q' := by
    have hstab : Subgroup.comap ConjAct.toConjAct.toMonoidHom
        (MulAction.stabilizer (ConjAct H) Q) = Q' := by
      ext g; exact Subgroup.conjAct_pointwise_smul_iff
    have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
        (MulAction.stabilizer (ConjAct H) Q)).index =
        (MulAction.stabilizer (ConjAct H) Q).index :=
      Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct H) Q),
      ← (MulAction.stabilizer (ConjAct H) Q).index_eq_card, ← hidx, hstab]
    exact (Nat.div_eq_of_eq_mul_left Nat.card_pos Q'.index_mul_card.symm).symm
  have horb_P' : Nat.card (MulAction.orbit (ConjAct P') (Q.subgroupOf P')) =
      Nat.card P' / Nat.card R := by
    have hstab : Subgroup.comap ConjAct.toConjAct.toMonoidHom
        (MulAction.stabilizer (ConjAct P') (Q.subgroupOf P')) = R.subgroupOf P' := by
      ext ⟨g, hgP'⟩
      change ConjAct.toConjAct (⟨g, hgP'⟩ : P') ∈
        MulAction.stabilizer (ConjAct P') (Q.subgroupOf P') ↔ g ∈ R
      rw [MulAction.mem_stabilizer_iff]
      simp only [R, Subgroup.mem_inf, hgP', true_and]
      have hQP' : Q ≤ P' := hQP.trans hP_le_P'
      constructor
      · intro h
        rw [← Subgroup.conjAct_pointwise_smul_iff]
        have hmap := congrArg (fun S : Subgroup P' ↦ S.map P'.subtype) h
        have hsmul_map : (ConjAct.toConjAct (⟨g, hgP'⟩ : P') • Q.subgroupOf P').map P'.subtype =
            ConjAct.toConjAct g • Q := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
            Subgroup.mem_subgroupOf, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, map_inv,
            inv_inv, Subgroup.coe_subtype]
          refine ⟨?_, ?_⟩
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx
            have hxP' : x ∈ P' := by
              simpa [mul_assoc] using P'.mul_mem (P'.mul_mem hgP' (hQP' hx)) (P'.inv_mem hgP')
            exact ⟨⟨x, hxP'⟩, by simpa using hx, rfl⟩
        rw [hsmul_map, Subgroup.map_subgroupOf_eq_of_le hQP'] at hmap
        exact hmap
      · intro hgQ'
        ext ⟨y, hyP'⟩
        simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_subgroupOf,
          ConjAct.smul_def, map_inv, inv_inv]
        have hinv := Q'.inv_mem hgQ'
        rw [Subgroup.mem_normalizer_iff] at hinv
        simpa using (hinv y).symm
    have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
        (MulAction.stabilizer (ConjAct P') (Q.subgroupOf P'))).index =
        (MulAction.stabilizer (ConjAct P') (Q.subgroupOf P')).index :=
      Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
    have hRsub_card : Nat.card (R.subgroupOf P') = Nat.card R :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR_le_P').toEquiv
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct P') (Q.subgroupOf P')),
      ← (MulAction.stabilizer (ConjAct P') (Q.subgroupOf P')).index_eq_card, ← hidx, hstab]
    have hmul := (R.subgroupOf P').index_mul_card
    rw [hRsub_card] at hmul
    exact (Nat.div_eq_of_eq_mul_left Nat.card_pos hmul.symm).symm
  exact ⟨h1, h2, horb_H ▸ horb_P' ▸ h2⟩

/-! ### 2. Section 5, Theorem III and Conjugacy-Class Bijection -/

/-- **Section 5, Theorem III** (`\label{t:5-3}`, `main.tex:1976-2058`): Let
$P \in \mathrm{Syl}_p(H)$. If two normal subgroups $Q$ and $Q_0$ of $P$ are conjugate in $H$,
then they are already conjugate in the normalizer $N_H(P)$. -/
theorem conj_in_normalizer_of_conj_of_normal_sylow {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (P : Sylow p H) (Q Q₀ : Subgroup H)
    (hQP : Q ≤ (P : Subgroup H)) (hQ_norm : (Q.subgroupOf (P : Subgroup H)).Normal)
    (hQ₀P : Q₀ ≤ (P : Subgroup H)) (hQ₀_norm : (Q₀.subgroupOf (P : Subgroup H)).Normal)
    (hconj : ∃ g : H, ConjAct.toConjAct g • Q₀ = Q) :
    ∃ x ∈ Subgroup.normalizer (P : Set H), ConjAct.toConjAct x • Q₀ = Q := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := hconj
  let P₀ : Subgroup H := ConjAct.toConjAct g • (P : Subgroup H)
  let Q' : Subgroup H := Subgroup.normalizer (Q : Set H)
  have hP_le_Q' : (P : Subgroup H) ≤ Q' :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mp hQ_norm
  have hP₀_le_Q' : P₀ ≤ Q' := by
    have hP_le_norm₀ : (P : Subgroup H) ≤ Subgroup.normalizer (Q₀ : Set H) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hQ₀P).mp hQ₀_norm
    rintro y ⟨z, hzP, hyz⟩
    change ConjAct.toConjAct g • z = y at hyz
    rw [ConjAct.toConjAct_smul] at hyz
    subst hyz
    rw [Subgroup.mem_normalizer_iff]
    intro w
    have hw := hP_le_norm₀ hzP (g⁻¹ * w * g)
    rw [← hg]
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct, map_inv, inv_inv] at hw ⊢
    have heq : g⁻¹ * (g * z * g⁻¹ * w * (g * z * g⁻¹)⁻¹) * g = z * (g⁻¹ * w * g) * z⁻¹ := by group
    rwa [heq]
  have hP_pg : IsPGroup p ((P : Subgroup H).subgroupOf Q') :=
    P.isPGroup.of_injective
      (Subgroup.subgroupOfEquivOfLe hP_le_Q').toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hP_le_Q').injective
  let eP₀ : (P : Subgroup H) ≃* P₀ :=
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨g⁻¹ * y.1 * g, by
        obtain ⟨x, hx, hxy⟩ := y.2
        rw [← hxy]
        change g⁻¹ * (g * x * g⁻¹) * g ∈ (P : Subgroup H)
        have hinv : g⁻¹ * (g * x * g⁻¹) * g = x := by group
        rwa [hinv]⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun y ↦ Subtype.ext (by dsimp only; group)
      map_mul' := fun x y ↦ Subtype.ext (by dsimp only; simp [mul_assoc]) }
  have hP₀_pg : IsPGroup p (P₀.subgroupOf Q') := by
    have hP₀_isP : IsPGroup p P₀ := P.isPGroup.of_injective eP₀.symm.toMonoidHom eP₀.symm.injective
    exact hP₀_isP.of_injective
      (Subgroup.subgroupOfEquivOfLe hP₀_le_Q').toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hP₀_le_Q').injective
  have hidx_eq : ((P₀.subgroupOf Q')).index = ((P : Subgroup H).subgroupOf Q').index := by
    have h1 := (P₀.subgroupOf Q').index_mul_card
    have h2 := ((P : Subgroup H).subgroupOf Q').index_mul_card
    have hc₀ : Nat.card (P₀.subgroupOf Q') = Nat.card (P : Subgroup H) :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₀_le_Q').toEquiv).trans
        (Nat.card_congr eP₀.toEquiv).symm
    have hc : Nat.card ((P : Subgroup H).subgroupOf Q') = Nat.card (P : Subgroup H) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_Q').toEquiv
    rw [hc₀] at h1
    rw [hc] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
  have hP_ndvd : ¬ p ∣ ((P : Subgroup H).subgroupOf Q').index := by
    intro hdvd
    have hmul := ((P : Subgroup H).subgroupOf Q').index_mul_card
    have hc : Nat.card ((P : Subgroup H).subgroupOf Q') = Nat.card (P : Subgroup H) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_Q').toEquiv
    rw [hc, P.card_eq_multiplicity] at hmul
    have hdvd_Q' : p ^ ((Nat.card H).factorization p + 1) ∣ Nat.card Q' := by
      rw [pow_succ', ← hmul]
      exact mul_dvd_mul_right hdvd _
    exact Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hp
      (hdvd_Q'.trans (Subgroup.card_subgroup_dvd_card Q'))
  let S_P : Sylow p Q' := hP_pg.toSylow hP_ndvd
  let S_P₀ : Sylow p Q' := hP₀_pg.toSylow (hidx_eq ▸ hP_ndvd)
  obtain ⟨q, hq⟩ := MulAction.exists_smul_eq Q' S_P₀ S_P
  have hqP₀ : ConjAct.toConjAct (q : H) • P₀ = (P : Subgroup H) := by
    have h1 := congrArg (fun S : Sylow p Q' ↦ (S : Subgroup Q').map Q'.subtype) hq
    dsimp only [S_P₀, S_P, IsPGroup.toSylow_coe] at h1
    rw [Subgroup.map_subgroupOf_eq_of_le hP_le_Q'] at h1
    change (ConjAct.toConjAct q • P₀.subgroupOf Q').map Q'.subtype = (P : Subgroup H) at h1
    have hmap_smul : (ConjAct.toConjAct q • P₀.subgroupOf Q').map Q'.subtype =
        ConjAct.toConjAct (q : H) • P₀ := by
      ext z
      simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        Subgroup.mem_subgroupOf, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, map_inv, inv_inv,
        Subgroup.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hz
        have hzQ' : z ∈ Q' := by
          simpa [mul_assoc] using Q'.mul_mem (Q'.mul_mem q.2 (hP₀_le_Q' hz)) (Q'.inv_mem q.2)
        exact ⟨⟨z, hzQ'⟩, by simpa using hz, rfl⟩
    rw [hmap_smul] at h1
    exact h1
  refine ⟨(q : H) * g, ?_, ?_⟩
  · change (q : H) * g ∈ Subgroup.normalizer ((P : Subgroup H) : Set H)
    rw [← Subgroup.conjAct_pointwise_smul_iff, map_mul, mul_smul]
    exact hqP₀
  · rw [map_mul, mul_smul, hg, Subgroup.conjAct_pointwise_smul_iff]
    exact q.2

/-- **Section 5 (Bijection of conjugacy classes of first-kind subgroups)**
(`main.tex:1964-1970, 2061-2119`): Let $P \in \mathrm{Syl}_p(H)$ and $P' = N_H(P)$. Sending a
normal subgroup $Q \triangleleft P$ of order $p^\kappa$ to its image in $H$ induces a bijection
between the $P'$-conjugacy classes of normal subgroups of $P$ of order $p^\kappa$ and the
$H$-conjugacy classes of first-kind subgroups of $H$ of order $p^\kappa$. -/
noncomputable def normalSylowOrbitEquivFirstKindOrbit {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (P : Sylow p H) :
    {ω : MulAction.orbitRel.Quotient (ConjAct (Subgroup.normalizer (P : Set H)))
          (Subgroup (Subgroup.normalizer (P : Set H))) |
        ∃ Q : Subgroup (Subgroup.normalizer (P : Set H)),
          Quotient.mk (MulAction.orbitRel (ConjAct (Subgroup.normalizer (P : Set H)))
            (Subgroup (Subgroup.normalizer (P : Set H)))) Q = ω ∧
          Nat.card Q = p ^ κ ∧
          Q ≤ (P : Subgroup H).subgroupOf (Subgroup.normalizer (P : Set H)) ∧
          (Q.subgroupOf ((P : Subgroup H).subgroupOf
            (Subgroup.normalizer (P : Set H)))).Normal} ≃
      {ω : MulAction.orbitRel.Quotient (ConjAct H) (Subgroup H) |
        ∃ Q : Subgroup H,
          Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) Q = ω ∧
          Nat.card Q = p ^ κ ∧ IsFirstKind p Q} := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P' := Subgroup.normalizer (P : Set H)
  let P_in_P' : Subgroup P' := (P : Subgroup H).subgroupOf P'
  let lam := (Nat.card H).factorization p
  have hlam : p ^ lam ∣ Nat.card H := Nat.ordProj_dvd (Nat.card H) p
  have hmax : ¬ p ^ (lam + 1) ∣ Nat.card H :=
    Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hp
  have hP_card : Nat.card (P : Subgroup H) = p ^ lam := P.card_eq_multiplicity
  let Dom := {ω : MulAction.orbitRel.Quotient (ConjAct P') (Subgroup P') |
    ∃ Q : Subgroup P',
      Quotient.mk (MulAction.orbitRel (ConjAct P') (Subgroup P')) Q = ω ∧
      Nat.card Q = p ^ κ ∧ Q ≤ P_in_P' ∧ (Q.subgroupOf P_in_P').Normal}
  let Cod := {ω : MulAction.orbitRel.Quotient (ConjAct H) (Subgroup H) |
    ∃ Q : Subgroup H,
      Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) Q = ω ∧
      Nat.card Q = p ^ κ ∧ IsFirstKind p Q}
  let f : Subgroup P' → Subgroup H := fun Q ↦ Q.map P'.subtype
  have hP_le_P' : (P : Subgroup H) ≤ P' := Subgroup.le_normalizer
  let eP : P_in_P' ≃* (P : Subgroup H) := Subgroup.subgroupOfEquivOfLe hP_le_P'
  have hnorm_iff : ∀ Q : Subgroup P', Q ≤ P_in_P' →
      ((Q.subgroupOf P_in_P').Normal ↔ ((f Q).subgroupOf (P : Subgroup H)).Normal) := by
    intro Q hQP'
    have hmap_eq : (Q.subgroupOf P_in_P').map eP.toMonoidHom =
        (f Q).subgroupOf (P : Subgroup H) := by
      ext ⟨x, hxP⟩
      simp only [eP, f, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨y, hyP'⟩, hyQ, hyx⟩
        have hyx' : (y : H) = x := congrArg Subtype.val hyx
        subst hyx'
        exact ⟨y, hyQ, rfl⟩
      · rintro ⟨y, hyQ, hyx⟩
        subst hyx
        exact ⟨⟨⟨y, hP_le_P' hxP⟩, hxP⟩, hyQ, rfl⟩
    rw [← hmap_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hcomap : (Q.subgroupOf P_in_P').comap eP.symm.toMonoidHom =
          (Q.subgroupOf P_in_P').map eP.toMonoidHom := by
        ext y
        simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        constructor
        · intro hy
          exact ⟨⟨⟨y.1, hP_le_P' y.2⟩, y.2⟩, hy, Subtype.ext rfl⟩
        · rintro ⟨a, haQ, rfl⟩
          exact haQ
      rw [← hcomap]
      exact Subgroup.Normal.comap h eP.symm.toMonoidHom
    · have hcomap : ((Q.subgroupOf P_in_P').map eP.toMonoidHom).comap eP.toMonoidHom =
          Q.subgroupOf P_in_P' :=
        Subgroup.comap_map_eq_self_of_injective eP.injective _
      rw [← hcomap]
      exact Subgroup.Normal.comap h eP.toMonoidHom
  have hf_smul : ∀ (x : ConjAct P') (Q : Subgroup P'),
      f (x • Q) = ConjAct.toConjAct ((ConjAct.ofConjAct x : P') : H) • f Q := by
    intro x Q
    ext z
    simp only [f, Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.coe_subtype]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(ConjAct.ofConjAct x)⁻¹ * y * ConjAct.ofConjAct x, hy,
        by simp [Subgroup.coe_mul, mul_assoc]⟩
    · rintro ⟨w, hw, hwy⟩
      exact ⟨ConjAct.ofConjAct x * w * (ConjAct.ofConjAct x)⁻¹,
        by simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, mul_assoc]
          using hw,
        by simp [Subgroup.coe_mul, hwy, mul_assoc]⟩
  have hf_equiv : ∀ (x : ConjAct P') (Q : Subgroup P'),
      Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) (f (x • Q)) =
        Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) (f Q) := by
    intro x Q
    apply Quotient.sound
    change ∃ g : ConjAct H, g • f Q = f (x • Q)
    exact ⟨ConjAct.toConjAct ((ConjAct.ofConjAct x : P') : H), (hf_smul x Q).symm⟩
  let toOrb : MulAction.orbitRel.Quotient (ConjAct P') (Subgroup P') →
      MulAction.orbitRel.Quotient (ConjAct H) (Subgroup H) :=
    Quotient.lift (fun Q ↦ Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) (f Q))
      (fun Q₁ Q₂ hrel ↦ by
        obtain ⟨x, rfl⟩ := MulAction.orbitRel_apply.mp hrel
        exact hf_equiv x Q₂)
  refine Equiv.ofBijective
    (fun ω : Dom ↦ ⟨toOrb ω.1, by
      obtain ⟨Q, hQ_eq, hQ_card, hQP', hQ_norm⟩ := ω.2
      have hQ_le_P : f Q ≤ (P : Subgroup H) := by
        have h1 := Subgroup.map_mono (f := P'.subtype) hQP'
        rwa [Subgroup.map_subgroupOf_eq_of_le hP_le_P'] at h1
      have hfQ_card : Nat.card (f Q) = p ^ κ :=
        (Subgroup.card_map_of_injective P'.subtype_injective).trans hQ_card
      have hfQ_pg : IsPGroup p (f Q) := IsPGroup.of_card hfQ_card
      have hP_le_norm : (P : Subgroup H) ≤ Subgroup.normalizer ((f Q : Subgroup H) : Set H) :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer hQ_le_P).mp ((hnorm_iff Q hQP').mp hQ_norm)
      refine ⟨f Q, ?_, hfQ_card,
        (isFirstKind_iff_pow_dvd_natCard_normalizer hp hlam hmax hfQ_pg).mpr
          (hP_card ▸ Subgroup.card_dvd_of_le hP_le_norm)⟩
      rw [← hQ_eq]
      rfl⟩)
    ⟨?_, ?_⟩
  · intro ω₁ ω₂ heq
    apply Subtype.ext
    obtain ⟨Q₁, hQ₁_eq, _, hQ₁_le, hQ₁_norm⟩ := ω₁.2
    obtain ⟨Q₂, hQ₂_eq, _, hQ₂_le, hQ₂_norm⟩ := ω₂.2
    rw [← hQ₁_eq, ← hQ₂_eq]
    have heq' : toOrb (Quotient.mk _ Q₁) = toOrb (Quotient.mk _ Q₂) := by
      have h := congrArg Subtype.val heq
      dsimp only at h
      rwa [← hQ₁_eq, ← hQ₂_eq] at h
    dsimp only [toOrb] at heq'
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact heq')
    have hQ₁_le_P : f Q₁ ≤ (P : Subgroup H) := by
      have h1 := Subgroup.map_mono (f := P'.subtype) hQ₁_le
      rwa [Subgroup.map_subgroupOf_eq_of_le hP_le_P'] at h1
    have hQ₂_le_P : f Q₂ ≤ (P : Subgroup H) := by
      have h1 := Subgroup.map_mono (f := P'.subtype) hQ₂_le
      rwa [Subgroup.map_subgroupOf_eq_of_le hP_le_P'] at h1
    obtain ⟨x, hxP', hx_conj⟩ := conj_in_normalizer_of_conj_of_normal_sylow hp P
      (f Q₁) (f Q₂) hQ₁_le_P ((hnorm_iff Q₁ hQ₁_le).mp hQ₁_norm)
      hQ₂_le_P ((hnorm_iff Q₂ hQ₂_le).mp hQ₂_norm) ⟨ConjAct.ofConjAct g, by simpa using hg⟩
    apply Quotient.sound
    change ∃ y : ConjAct P', y • Q₂ = Q₁
    refine ⟨ConjAct.toConjAct ⟨x, hxP'⟩, ?_⟩
    apply Subgroup.map_injective P'.subtype_injective
    change f (ConjAct.toConjAct (⟨x, hxP'⟩ : P') • Q₂) = f Q₁
    rw [hf_smul]
    exact hx_conj
  · intro ω
    obtain ⟨Q₀, hQ₀_eq, hQ₀_card, hQ₀_first⟩ := ω.2
    have hQ₀_pg : IsPGroup p Q₀ := IsPGroup.of_card hQ₀_card
    have hdvd_norm : p ^ lam ∣ Nat.card (Subgroup.normalizer (Q₀ : Set H)) :=
      (isFirstKind_iff_pow_dvd_natCard_normalizer hp hlam hmax hQ₀_pg).mp hQ₀_first
    let N := Subgroup.normalizer (Q₀ : Set H)
    have hQ₀N : Q₀ ≤ N := Subgroup.le_normalizer
    have hQ₀'_pg : IsPGroup p (Q₀.subgroupOf N) := hQ₀_pg.of_injective
      (Subgroup.subgroupOfEquivOfLe hQ₀N).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hQ₀N).injective
    obtain ⟨S₀, hQ₀S₀⟩ := hQ₀'_pg.exists_le_sylow
    let P₀_sub : Subgroup N := S₀
    have hfac_N : (Nat.card N).factorization p = lam := by
      have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
        Nat.card_pos.ne').mpr hdvd_norm p
      rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
      have h2 := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
        (Subgroup.card_subgroup_dvd_card N) p
      exact le_antisymm (h2.trans le_rfl) h1
    let P₀ : Sylow p H := Sylow.ofCard (P₀_sub.map N.subtype)
      (by rw [Subgroup.card_map_of_injective N.subtype_injective, S₀.card_eq_multiplicity, hfac_N])
    have hQ₀P₀ : Q₀ ≤ (P₀ : Subgroup H) := by
      change Q₀ ≤ P₀_sub.map N.subtype
      rw [← Subgroup.map_subgroupOf_eq_of_le hQ₀N]
      exact Subgroup.map_mono hQ₀S₀
    have hQ₀_norm : (Q₀.subgroupOf (P₀ : Subgroup H)).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hQ₀P₀]
      exact Subgroup.map_subtype_le P₀_sub
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H P₀ P
    let Q_H : Subgroup H := ConjAct.toConjAct g • Q₀
    have hQP : Q_H ≤ (ConjAct.toConjAct g • P₀ : Subgroup H) := by
      rintro y ⟨z, hz, rfl⟩
      exact ⟨z, hQ₀P₀ hz, rfl⟩
    have hQ_norm_P : (Q_H.subgroupOf (ConjAct.toConjAct g • P₀ : Subgroup H)).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hQP]
      have h1 := (Subgroup.normal_subgroupOf_iff_le_normalizer hQ₀P₀).mp hQ₀_norm
      rintro y ⟨z, hzP₀, hyz⟩
      change ConjAct.toConjAct g • z = y at hyz
      rw [ConjAct.toConjAct_smul] at hyz
      subst hyz
      rw [Subgroup.mem_normalizer_iff]
      intro w
      have hw := h1 hzP₀ (g⁻¹ * w * g)
      simp only [Q_H, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, map_inv, inv_inv] at hw ⊢
      have heq : g⁻¹ * (g * z * g⁻¹ * w * (g * z * g⁻¹)⁻¹) * g = z * (g⁻¹ * w * g) * z⁻¹ := by group
      rwa [heq]
    have hQ_H_le_P' : Q_H ≤ P' := hQP.trans hP_le_P'
    let Q : Subgroup P' := Q_H.subgroupOf P'
    have hfQ : f Q = Q_H := Subgroup.map_subgroupOf_eq_of_le hQ_H_le_P'
    let eQ : Q₀ ≃ Q_H :=
      { toFun := fun z ↦ ⟨ConjAct.toConjAct g • z.1, ⟨z.1, z.2, rfl⟩⟩
        invFun := fun y ↦ ⟨(ConjAct.toConjAct g)⁻¹ • y.1, by
          obtain ⟨z, hz, hzy⟩ := y.2
          rw [← hzy]
          simpa using hz⟩
        left_inv := fun z ↦ Subtype.ext (by simp)
        right_inv := fun y ↦ Subtype.ext (by simp) }
    have hQ_card : Nat.card Q = p ^ κ :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_H_le_P').toEquiv).trans
        ((Nat.card_congr eQ.symm).trans hQ₀_card)
    have hQP' : Q ≤ P_in_P' := Subgroup.comap_mono hQP
    have hQ_norm' : (Q.subgroupOf P_in_P').Normal :=
      (hnorm_iff Q hQP').mpr (by rw [hfQ]; exact hQ_norm_P)
    refine ⟨⟨Quotient.mk _ Q, Q, rfl, hQ_card, hQP', hQ_norm'⟩, Subtype.ext ?_⟩
    rw [← hQ₀_eq]
    apply Quotient.sound
    change ∃ y : ConjAct H, y • Q₀ = f Q
    exact ⟨ConjAct.toConjAct g, hfQ.symm⟩

/-- **Section 5 (Equality of numbers of conjugacy classes)** (`main.tex:1964-1970, 2103-2119`):
The number of $P'$-conjugacy classes of normal subgroups of $P$ of order $p^\kappa$ equals the
number of $H$-conjugacy classes of first-kind subgroups of $H$ of order $p^\kappa$. -/
theorem natCard_normalSylowOrbits_eq_natCard_firstKindOrbits {H : Type*} [Group H] [Finite H]
    {p κ : ℕ} (hp : p.Prime) (P : Sylow p H) :
    Nat.card {ω : MulAction.orbitRel.Quotient (ConjAct (Subgroup.normalizer (P : Set H)))
          (Subgroup (Subgroup.normalizer (P : Set H))) |
        ∃ Q : Subgroup (Subgroup.normalizer (P : Set H)),
          Quotient.mk (MulAction.orbitRel (ConjAct (Subgroup.normalizer (P : Set H)))
            (Subgroup (Subgroup.normalizer (P : Set H)))) Q = ω ∧
          Nat.card Q = p ^ κ ∧
          Q ≤ (P : Subgroup H).subgroupOf (Subgroup.normalizer (P : Set H)) ∧
          (Q.subgroupOf ((P : Subgroup H).subgroupOf
            (Subgroup.normalizer (P : Set H)))).Normal} =
      Nat.card {ω : MulAction.orbitRel.Quotient (ConjAct H) (Subgroup H) |
        ∃ Q : Subgroup H,
          Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) Q = ω ∧
          Nat.card Q = p ^ κ ∧ IsFirstKind p Q} :=
  Nat.card_congr (normalSylowOrbitEquivFirstKindOrbit hp P)

/-! ### 3. Non-Trivial Intended-Domain Witness (`Equiv.Perm (Fin 4)`) -/

/-- **Non-trivial witness for Section 5**: In $S_4 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 4)$
(order $24 = 2^3 \cdot 3$, $\lambda = 3$), there exists a non-normal Sylow $2$-subgroup $P$
($[S_4 : N_{S_4}(P)] = 3 \equiv 1 \pmod{2^{3-2}}$ with $\delta = 2 < \lambda$) and a normal
subgroup $Q \triangleleft P$ of order $4$ such that the hypotheses of
`natCard_sylow_modEq_one_pow_sub`, Equation `(7.)`, and Theorem III hold simultaneously. -/
theorem perm_fin_four_sylow_witness :
    ∃ (P : Sylow 2 (Equiv.Perm (Fin 4))) (Q : Subgroup (Equiv.Perm (Fin 4))),
      Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 ∧
      ¬ (P : Subgroup (Equiv.Perm (Fin 4))).Normal ∧
      Q ≤ (P : Subgroup (Equiv.Perm (Fin 4))) ∧
      Nat.card Q = 2 ^ 2 ∧
      (Q.subgroupOf (P : Subgroup (Equiv.Perm (Fin 4)))).Normal ∧
      (∀ P₁ : Sylow 2 (Equiv.Perm (Fin 4)), P₁ ≠ P →
        Nat.card ((P : Subgroup (Equiv.Perm (Fin 4))) ⊓
          (P₁ : Subgroup (Equiv.Perm (Fin 4))) : Subgroup (Equiv.Perm (Fin 4))) ≤ 2 ^ 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hfac : (Nat.card (Equiv.Perm (Fin 4))).factorization 2 = 3 := by
    rw [hS4, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Equiv.Perm (Fin 4))
  have hP_card : Nat.card (P : Subgroup (Equiv.Perm (Fin 4))) = 2 ^ 3 := by
    rw [P.card_eq_multiplicity, hfac]
  have hinter : ∀ P₁ : Sylow 2 (Equiv.Perm (Fin 4)), P₁ ≠ P →
      Nat.card ((P : Subgroup (Equiv.Perm (Fin 4))) ⊓
        (P₁ : Subgroup (Equiv.Perm (Fin 4))) : Subgroup (Equiv.Perm (Fin 4))) ≤ 2 ^ 2 := by
    intro P₁ hne
    have hlt : ((P : Subgroup (Equiv.Perm (Fin 4))) ⊓ (P₁ : Subgroup (Equiv.Perm (Fin 4)))) <
        (P : Subgroup (Equiv.Perm (Fin 4))) := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ hne (Sylow.ext ?_)
      exact (Subgroup.eq_of_le_of_card_ge ((le_of_eq heq.symm).trans inf_le_right)
        (by rw [hP_card, P₁.card_eq_multiplicity, hfac])).symm
    have hdvd : Nat.card ((P : Subgroup (Equiv.Perm (Fin 4))) ⊓
        (P₁ : Subgroup (Equiv.Perm (Fin 4))) : Subgroup (Equiv.Perm (Fin 4))) ∣ 2 ^ 3 :=
      hP_card ▸ Subgroup.card_dvd_of_le inf_le_left
    obtain ⟨μ, hμ_le, hcard_inf⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hμ_lt : μ < 3 := by
      by_contra hge
      have hμ3 : μ = 3 := by omega
      rw [hμ3, ← hP_card] at hcard_inf
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge inf_le_left hcard_inf.ge)
    rw [hcard_inf]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hnot_norm : ¬ (P : Subgroup (Equiv.Perm (Fin 4))).Normal := by
    intro hnorm
    have hmem_of_order2 : ∀ σ : Equiv.Perm (Fin 4), orderOf σ = 2 →
        σ ∈ (P : Subgroup (Equiv.Perm (Fin 4))) := by
      intro σ hσ
      have hpg : IsPGroup 2 (Subgroup.zpowers σ) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hσ, pow_one])
      obtain ⟨Pσ, hle⟩ := hpg.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 4)) Pσ P
      have hle' : ConjAct.toConjAct g • Subgroup.zpowers σ ≤
          ConjAct.toConjAct g • (Pσ : Subgroup (Equiv.Perm (Fin 4))) := by
        rintro y ⟨z, hz, rfl⟩
        exact ⟨z, hle hz, rfl⟩
      have hPσ_eq : ConjAct.toConjAct g • (Pσ : Subgroup (Equiv.Perm (Fin 4))) =
          (P : Subgroup (Equiv.Perm (Fin 4))) := by
        have h1 := congrArg (fun S : Sylow 2 (Equiv.Perm (Fin 4)) ↦
          (S : Subgroup (Equiv.Perm (Fin 4)))) hg
        exact h1
      rw [hPσ_eq] at hle'
      have hmem_conj : g * σ * g⁻¹ ∈ (P : Subgroup (Equiv.Perm (Fin 4))) :=
        hle' ⟨σ, Subgroup.mem_zpowers σ, rfl⟩
      have hback := hnorm.conj_mem (g * σ * g⁻¹) hmem_conj g⁻¹
      simpa [mul_assoc] using hback
    let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    have hτ₁_ord : orderOf τ₁ = 2 :=
      orderOf_eq_prime (by decide : τ₁ ^ 2 = 1) (by decide : τ₁ ≠ 1)
    have hτ₂_ord : orderOf τ₂ = 2 :=
      orderOf_eq_prime (by decide : τ₂ ^ 2 = 1) (by decide : τ₂ ≠ 1)
    have hτ₁ : τ₁ ∈ (P : Subgroup (Equiv.Perm (Fin 4))) := hmem_of_order2 τ₁ hτ₁_ord
    have hτ₂ : τ₂ ∈ (P : Subgroup (Equiv.Perm (Fin 4))) := hmem_of_order2 τ₂ hτ₂_ord
    have hprod_mem : τ₁ * τ₂ ∈ (P : Subgroup (Equiv.Perm (Fin 4))) :=
      (P : Subgroup (Equiv.Perm (Fin 4))).mul_mem hτ₁ hτ₂
    have h3_dvd : 3 ∣ Nat.card (P : Subgroup (Equiv.Perm (Fin 4))) := by
      have hord3 : orderOf (τ₁ * τ₂) = 3 :=
        orderOf_eq_prime (by decide : (τ₁ * τ₂) ^ 3 = 1)
          (by decide : τ₁ * τ₂ ≠ 1)
      rw [← hord3, ← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hprod_mem)
    rw [hP_card] at h3_dvd
    omega
  obtain ⟨Q₀, hQ₀⟩ := exists_subgroup_card_prime_pow (H := P) (p := 2) (κ := 2)
    Nat.prime_two (hP_card ▸ (by decide : 2 ^ 2 ∣ 2 ^ 3))
  have hQ₀_norm : Q₀.Normal :=
    normal_of_card_eq_prime_pow_sub_one Nat.prime_two (by decide) hP_card Q₀ hQ₀
  let Q : Subgroup (Equiv.Perm (Fin 4)) := Q₀.map (P : Subgroup (Equiv.Perm (Fin 4))).subtype
  have hQ_card : Nat.card Q = 2 ^ 2 :=
    (Subgroup.card_map_of_injective
      (P : Subgroup (Equiv.Perm (Fin 4))).subtype_injective).trans hQ₀
  have hQP : Q ≤ (P : Subgroup (Equiv.Perm (Fin 4))) := Subgroup.map_subtype_le Q₀
  have hQ_sub_eq : Q.subgroupOf (P : Subgroup (Equiv.Perm (Fin 4))) = Q₀ :=
    Subgroup.comap_map_eq_self_of_injective
      (P : Subgroup (Equiv.Perm (Fin 4))).subtype_injective Q₀
  refine ⟨P, Q, hS4, hnot_norm, hQP, hQ_card, ?_, hinter⟩
  rwa [hQ_sub_eq]

end Papers.arxiv_1608_08813
