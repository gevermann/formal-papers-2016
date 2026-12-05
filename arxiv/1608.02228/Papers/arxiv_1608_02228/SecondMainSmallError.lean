module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty,
   "Further investigations on a question of Zhang and Lü", arXiv:1608.02228v2,
   https://arxiv.org/abs/1608.02228, DOI: https://doi.org/10.1515/aupcsm-2015-0008. Original
   paper copyright (c) 2016 Abhijit Banerjee, Bikash Chakraborty, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02228.Defs
public import Papers.arxiv_1608_02228.RationalDichotomy
public import Papers.arxiv_1608_02228.RationalSmallError

import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Second Main Theorem in Finite-Measure Small Error Form

Establishes Nevanlinna's Second Main Theorem uniformly for all non-constant meromorphic functions
`f : ℂ → ℂ` (both rational and transcendental) in ramification and truncated forms under
`IsFiniteMeasureSmallError`.

## Main declarations

* `Papers.arxiv_1608_02228.secondMainTheorem_ramification_evalRatFunc`,
  `Papers.arxiv_1608_02228.secondMainTheorem_ramification_isFiniteMeasureSmallError`,
  `Papers.arxiv_1608_02228.secondMainTheorem_truncated_isFiniteMeasureSmallError`.

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Section 1 (`S(r, f)`, Nevanlinna Second Main Theorem in ramification and truncated forms):
    `secondMainTheorem_ramification_isFiniteMeasureSmallError`,
    `secondMainTheorem_truncated_isFiniteMeasureSmallError`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_1608_02228

private lemma natDegree_wronskian_le (U V : ℂ[X])
    (hW : U.derivative * V - U * V.derivative ≠ 0) :
    (U.derivative * V - U * V.derivative).natDegree + 1 ≤ U.natDegree + V.natDegree := by
  have hsub := Polynomial.natDegree_sub_le (U.derivative * V) (U * V.derivative)
  rcases natDegree_poly_derivative_mul_le U V with hU | hU <;>
    rcases natDegree_poly_derivative_mul_le V U with hV | hV
  · exfalso; apply hW; simp [hU, hV]
  · rw [hU, zero_mul, zero_sub] at hW ⊢
    rw [Polynomial.natDegree_neg]
    rw [mul_comm V.derivative U] at hV
    omega
  · rw [hV, mul_zero, sub_zero] at hW ⊢; omega
  · rw [mul_comm V.derivative U] at hV; omega

private lemma natDegree_wronskian_eq_deg_le (U V : ℂ[X]) (hdeg : U.natDegree = V.natDegree)
    (hW : U.derivative * V - U * V.derivative ≠ 0) :
    (U.derivative * V - U * V.derivative).natDegree + 2 ≤ U.natDegree + V.natDegree := by
  set d := U.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra! hlt
    have hd0 : d = 0 := by omega
    have hV0 : V.natDegree = 0 := by omega
    apply hW
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eq_C_of_natDegree_eq_zero hV0]
    simp
  have hcoeff_zero : ∀ k : ℕ, 2 * d - 1 ≤ k →
      (U.derivative * V - U * V.derivative).coeff k = 0 := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hgt
    · have hUV : (U.derivative * V).coeff (2 * d - 1) = (d : ℂ) * U.coeff d * V.coeff d := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (d - 1, d)]
        · rw [Polynomial.coeff_derivative]
          have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
          have hcast : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub hd_pos, Nat.cast_one]
          rw [hsub, hcast]
          ring
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : a ≤ d - 1
          · by_cases hb : b ≤ d
            · exfalso; apply hne; ext <;> omega
            · have hbgt : V.natDegree < b := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hbgt, mul_zero]
          · have hagt : U.derivative.natDegree < a := by
              have := Polynomial.natDegree_derivative_le (p := U)
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hagt, zero_mul]
        · intro hmem
          exfalso; apply hmem
          rw [Finset.mem_antidiagonal]; omega
      have hVU : (U * V.derivative).coeff (2 * d - 1) = U.coeff d * ((d : ℂ) * V.coeff d) := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d - 1)]
        · rw [Polynomial.coeff_derivative]
          have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
          have hcast : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub hd_pos, Nat.cast_one]
          rw [hsub, hcast]
          ring
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : a ≤ d
          · by_cases hb : b ≤ d - 1
            · exfalso; apply hne; ext <;> omega
            · have hbgt : V.derivative.natDegree < b := by
                have := Polynomial.natDegree_derivative_le (p := V)
                omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hbgt, mul_zero]
          · have hagt : U.natDegree < a := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hagt, zero_mul]
        · intro hmem
          exfalso; apply hmem
          rw [Finset.mem_antidiagonal]; omega
      rw [Polynomial.coeff_sub, hUV, hVU]
      ring
    · have h1 : (U.derivative * V).natDegree < k := by
        have hm := Polynomial.natDegree_mul_le (p := U.derivative) (q := V)
        have hd := Polynomial.natDegree_derivative_le (p := U)
        omega
      have h2 : (U * V.derivative).natDegree < k := by
        have hm := Polynomial.natDegree_mul_le (p := U) (q := V.derivative)
        have hd := Polynomial.natDegree_derivative_le (p := V)
        omega
      rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt h1,
        Polynomial.coeff_eq_zero_of_natDegree_lt h2, sub_zero]
  have hle : (U.derivative * V - U * V.derivative).natDegree ≤ 2 * d - 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ hcoeff_zero N (by omega)
  omega

private lemma wronskian_ne_zero_of_not_const {r : RatFunc ℂ} (hr : ¬ IsConstRatFunc r) :
    r.num.derivative * r.denom - r.num * r.denom.derivative ≠ 0 := by
  intro hW0
  have heq : r.num.derivative * r.denom = r.num * r.denom.derivative := sub_eq_zero.mp hW0
  have hq_dvd : r.denom ∣ r.denom.derivative :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left
      ⟨r.num.derivative, by rw [← heq]; ring⟩
  have hqd0 : r.denom.derivative = 0 := by
    by_contra hne
    have h1 := Polynomial.natDegree_le_of_dvd hq_dvd hne
    have h2 := Polynomial.natDegree_derivative_lt (p := r.denom) fun hq0 ↦
      hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C])
    omega
  have hpdeg : r.num.natDegree = 0 := Polynomial.derivative_eq_zero.mp <|
    (mul_eq_zero.mp (by rwa [hqd0, mul_zero] at heq)).resolve_right (RatFunc.denom_ne_zero r)
  exact hr ((isConstRatFunc_iff r).mpr
    ((RatFunc.eq_C_iff r).mpr ⟨hpdeg, Polynomial.derivative_eq_zero.mp hqd0⟩))

private lemma sub_C_mul_ne_zero_of_not_const {r : RatFunc ℂ} (hr : ¬ IsConstRatFunc r) (a : ℂ) :
    r.num - C a * r.denom ≠ 0 := by
  intro h0
  have heq : r.num = C a * r.denom := sub_eq_zero.mp h0
  have hunit : IsUnit r.denom :=
    isUnit_iff_dvd_one.mpr ((RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right
      ⟨C a, by rw [one_mul, heq, mul_comm]⟩)
  have hden0 : r.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hnum0 : r.num.natDegree = 0 := by
    rw [heq]
    exact (Polynomial.natDegree_C_mul_le a r.denom).trans_eq hden0 |>.antisymm (Nat.zero_le _)
  exact hr ((isConstRatFunc_iff r).mpr ((RatFunc.eq_C_iff r).mpr ⟨hnum0, hden0⟩))

private lemma degree_ineq_ramification {r : RatFunc ℂ} (hr : ¬ IsConstRatFunc r) (S : Finset ℂ) :
    ((S.card : ℤ) - 1) * (max r.num.natDegree r.denom.natDegree : ℤ) + 1 ≤
      (r.denom.natDegree : ℤ) + ∑ a ∈ S, ((r.num - C a * r.denom).natDegree : ℤ) -
        ((r.num.derivative * r.denom - r.num * r.denom.derivative).natDegree : ℤ) := by
  set p := r.num
  set q := r.denom
  set W := p.derivative * q - p * q.derivative
  have hW : W ≠ 0 := wronskian_ne_zero_of_not_const hr
  set d : ℕ := max p.natDegree q.natDegree
  have hmax_d : max (p.natDegree : ℤ) (q.natDegree : ℤ) = (d : ℤ) :=
    (Nat.cast_max p.natDegree q.natDegree).symm
  rw [hmax_d]
  have hW_bd : W.natDegree + 1 ≤ p.natDegree + q.natDegree := natDegree_wronskian_le p q hW
  rcases lt_trichotomy p.natDegree q.natDegree with hpq | hpq | hpq
  · have hd : d = q.natDegree := max_eq_right hpq.le
    have hdeg_nz : ∀ a ∈ S, a ≠ 0 → (p - C a * q).natDegree = d := fun a _ ha ↦ by
      have hCa : (C a * q).natDegree = q.natDegree := by
        rw [Polynomial.natDegree_C_mul ha]
      have hlt : p.natDegree < (-C a * q).natDegree := by
        rw [neg_mul, Polynomial.natDegree_neg, hCa]; exact hpq
      rw [sub_eq_add_neg, ← neg_mul, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
        neg_mul, Polynomial.natDegree_neg, hCa, hd]
    by_cases h0 : (0 : ℂ) ∈ S
    · have hsum : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) =
          (p.natDegree : ℤ) + ((S.card : ℤ) - 1) * (d : ℤ) := by
        rw [← Finset.add_sum_erase S _ h0, Polynomial.C_0, zero_mul, sub_zero]
        have hrest : ∑ a ∈ S.erase 0, ((p - C a * q).natDegree : ℤ) =
            ∑ _a ∈ S.erase 0, (d : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ by
            exact_mod_cast hdeg_nz a (Finset.erase_subset _ _ ha) (Finset.ne_of_mem_erase ha)
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem h0, nsmul_eq_mul]
        have hc : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
        rw [Nat.cast_sub hc, Nat.cast_one]
      rw [hsum, hd]
      omega
    · have hsum : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) = (S.card : ℤ) * (d : ℤ) := by
        have hrest : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) = ∑ _a ∈ S, (d : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ by
            exact_mod_cast hdeg_nz a ha (fun h ↦ h0 (h ▸ ha))
        rw [hrest, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, hd]
      have hmul : ((S.card : ℤ) - 1) * (q.natDegree : ℤ) =
          (S.card : ℤ) * (q.natDegree : ℤ) - (q.natDegree : ℤ) := by ring
      omega
  · have hd : d = p.natDegree := max_eq_left hpq.ge
    have hW_eq : W.natDegree + 2 ≤ 2 * d := by
      have h := natDegree_wronskian_eq_deg_le p q hpq hW
      dsimp only [W]
      rw [hd]
      omega
    set a₀ : ℂ := p.leadingCoeff / q.leadingCoeff
    have hq_lc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero r)
    have hdeg_ne : ∀ a : ℂ, a ≠ a₀ → (p - C a * q).natDegree = d := fun a ha ↦ by
      have hp_le : p.natDegree ≤ d := by omega
      have hq_le : (C a * q).natDegree ≤ d := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [Polynomial.natDegree_C_mul ha0]; omega
      have hcoeff : (p - C a * q).coeff d ≠ 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, show d = p.natDegree from hd,
          ← Polynomial.leadingCoeff, show p.natDegree = q.natDegree from hpq,
          ← Polynomial.leadingCoeff]
        intro h0
        apply ha
        have heq : p.leadingCoeff = a * q.leadingCoeff := sub_eq_zero.mp h0
        dsimp only [a₀]
        rw [heq, mul_div_cancel_right₀ _ hq_lc]
      exact le_antisymm ((Polynomial.natDegree_sub_le p _).trans (max_le hp_le hq_le))
        (Polynomial.le_natDegree_of_ne_zero hcoeff)
    by_cases ha₀ : a₀ ∈ S
    · set U := p - C a₀ * q
      have hW_U : U.derivative * q - U * q.derivative = W := by
        dsimp only [U, W]
        rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add]
        ring
      have hW_U_bd : W.natDegree + 1 ≤ U.natDegree + q.natDegree := by
        rw [← hW_U]
        exact natDegree_wronskian_le U q (by rwa [hW_U])
      have hsum : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) =
          (U.natDegree : ℤ) + ((S.card : ℤ) - 1) * (d : ℤ) := by
        rw [← Finset.add_sum_erase S _ ha₀]
        have hrest : ∑ a ∈ S.erase a₀, ((p - C a * q).natDegree : ℤ) =
            ∑ _a ∈ S.erase a₀, (d : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ by
            exact_mod_cast hdeg_ne a (Finset.ne_of_mem_erase ha)
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem ha₀, nsmul_eq_mul]
        have hc : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
        dsimp only [U]
        rw [Nat.cast_sub hc, Nat.cast_one]
      rw [hsum, hd, hpq]
      omega
    · have hsum : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) = (S.card : ℤ) * (d : ℤ) := by
        have hrest : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) = ∑ _a ∈ S, (d : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ by
            exact_mod_cast hdeg_ne a (fun h ↦ ha₀ (h ▸ ha))
        rw [hrest, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, hd, hpq]
      have hmul : ((S.card : ℤ) - 1) * (q.natDegree : ℤ) =
          (S.card : ℤ) * (q.natDegree : ℤ) - (q.natDegree : ℤ) := by ring
      omega
  · have hd : d = p.natDegree := max_eq_left hpq.le
    have hdeg_all : ∀ a : ℂ, (p - C a * q).natDegree = d := fun a ↦ by
      have hlt : (C a * q).natDegree < p.natDegree := by
        by_cases ha0 : a = 0
        · subst ha0
          simp only [Polynomial.C_0, zero_mul, Polynomial.natDegree_zero]
          omega
        · rw [Polynomial.natDegree_C_mul ha0]; exact hpq
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rwa [Polynomial.natDegree_neg]), hd]
    have hsum : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) = (S.card : ℤ) * (d : ℤ) := by
      have hrest : ∑ a ∈ S, ((p - C a * q).natDegree : ℤ) = ∑ _a ∈ S, (d : ℤ) :=
        Finset.sum_congr rfl fun a _ ↦ congr_arg Nat.cast (hdeg_all a)
      rw [hrest, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hd]
    have hmul : ((S.card : ℤ) - 1) * (p.natDegree : ℤ) =
        (S.card : ℤ) * (p.natDegree : ℤ) - (p.natDegree : ℤ) := by ring
    omega

private lemma divisor_poly_nonneg' (A : ℂ[X]) : 0 ≤ divisor A.eval univ := fun z ↦ by
  rw [divisor_apply (meromorphic_poly_eval A).meromorphicOn (mem_univ z)]
  exact WithTop.untop₀_nonneg.mpr (analyticAt_poly_eval A z).meromorphicOrderAt_nonneg

private lemma negPart_divisor_evalRatFunc (r : RatFunc ℂ) :
    (divisor (evalRatFunc r) univ)⁻ = (divisor r.denom.eval univ)⁺ := by
  set p := r.num
  set q := r.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
  obtain ⟨U, V, hUV⟩ := RatFunc.isCoprime_num_denom r
  ext z
  simp only [Function.locallyFinsuppWithin.negPart_apply,
    Function.locallyFinsuppWithin.posPart_apply]
  by_cases hqz : q.eval z = 0
  · have hpz : p.eval z ≠ 0 := fun h0 ↦ by
      have h1 := congr_arg (Polynomial.eval z) hUV
      dsimp only [p, q] at h0 hqz
      simp [h0, hqz] at h1
    have hord_p : meromorphicOrderAt p.eval z = 0 := by
      have han := analyticAt_poly_eval p z
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hpz]
      simp
    have hord_r : meromorphicOrderAt (evalRatFunc r) z = -meromorphicOrderAt q.eval z := by
      have hdiv : meromorphicOrderAt (fun w ↦ p.eval w / q.eval w) z =
          meromorphicOrderAt p.eval z - meromorphicOrderAt q.eval z :=
        meromorphicOrderAt_div ((meromorphic_poly_eval p) z) ((meromorphic_poly_eval q) z)
      rw [show evalRatFunc r = fun w ↦ p.eval w / q.eval w from funext (evalRatFunc_def r),
        hdiv, hord_p, zero_sub]
    lift meromorphicOrderAt q.eval z to ℤ using meromorphicOrderAt_poly_ne_top hq0 z with m hm
    have hm_nn : 0 ≤ m := by
      have := (analyticAt_poly_eval q z).meromorphicOrderAt_nonneg
      rw [← hm] at this
      exact_mod_cast this
    have huntop_q : (divisor q.eval univ) z = m := by
      rw [divisor_apply (meromorphic_poly_eval q).meromorphicOn (mem_univ z), ← hm]; rfl
    have huntop_r : (divisor (evalRatFunc r) univ) z = -m := by
      rw [divisor_apply (meromorphic_evalRatFunc r).meromorphicOn (mem_univ z), hord_r,
        WithTop.untop₀_neg, WithTop.untop₀_coe]
    rw [huntop_r, huntop_q, negPart_def, posPart_def, neg_neg]
  · have han : AnalyticAt ℂ (evalRatFunc r) z := by
      rw [show evalRatFunc r = fun w ↦ p.eval w / q.eval w from funext (evalRatFunc_def r)]
      exact (analyticAt_poly_eval p z).div (analyticAt_poly_eval q z) hqz
    have hord_r : 0 ≤ meromorphicOrderAt (evalRatFunc r) z := han.meromorphicOrderAt_nonneg
    have hord_q : meromorphicOrderAt q.eval z = 0 := by
      have han_q := analyticAt_poly_eval q z
      rw [han_q.meromorphicOrderAt_eq, han_q.analyticOrderAt_eq_zero.mpr hqz]
      simp
    rw [divisor_apply (meromorphic_evalRatFunc r).meromorphicOn (mem_univ z),
      divisor_apply (meromorphic_poly_eval q).meromorphicOn (mem_univ z), hord_q,
      WithTop.untop₀_zero, posPart_zero, negPart_eq_zero.mpr (WithTop.untop₀_nonneg.mpr hord_r)]

private lemma posPart_divisor_evalRatFunc_sub (r : RatFunc ℂ) (a : ℂ) :
    (divisor (fun z ↦ evalRatFunc r z - a) univ)⁺ =
      (divisor (r.num - C a * r.denom).eval univ)⁺ := by
  set p := r.num
  set q := r.denom
  set pa := p - C a * q
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
  obtain ⟨U, V, hUV⟩ := RatFunc.isCoprime_num_denom r
  have hcod : (fun z ↦ evalRatFunc r z - a) =ᶠ[codiscrete ℂ] fun z ↦ pa.eval z / q.eval z := by
    filter_upwards [codiscrete_poly_ne_zero hq0] with z hqz
    rw [evalRatFunc_def]
    dsimp only [pa]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    change p.eval z / q.eval z - a = (p.eval z - a * q.eval z) / q.eval z
    field_simp [hqz]
  rw [divisor_congr_codiscreteWithin hcod isOpen_univ]
  ext z
  simp only [Function.locallyFinsuppWithin.posPart_apply]
  have hpa_m : Meromorphic (fun w ↦ pa.eval w / q.eval w) :=
    (meromorphic_poly_eval pa).fun_div (meromorphic_poly_eval q)
  by_cases hqz : q.eval z = 0
  · have hpaz : pa.eval z ≠ 0 := fun h0 ↦ by
      have h1 := congr_arg (Polynomial.eval z) hUV
      have hpz : p.eval z = 0 := sub_eq_zero.mp (by simpa [pa, hqz] using h0)
      dsimp only [p, q] at hpz hqz
      simp [hpz, hqz] at h1
    have hord_pa : meromorphicOrderAt pa.eval z = 0 := by
      have han := analyticAt_poly_eval pa z
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hpaz]
      simp
    have hord_div :
        meromorphicOrderAt (fun w ↦ pa.eval w / q.eval w) z = -meromorphicOrderAt q.eval z := by
      have hdiv : meromorphicOrderAt (fun w ↦ pa.eval w / q.eval w) z =
          meromorphicOrderAt pa.eval z - meromorphicOrderAt q.eval z :=
        meromorphicOrderAt_div ((meromorphic_poly_eval pa) z) ((meromorphic_poly_eval q) z)
      rw [hdiv, hord_pa, zero_sub]
    lift meromorphicOrderAt q.eval z to ℤ using meromorphicOrderAt_poly_ne_top hq0 z with m hm
    have hm_nn : 0 ≤ m := by
      have := (analyticAt_poly_eval q z).meromorphicOrderAt_nonneg
      rw [← hm] at this
      exact_mod_cast this
    rw [divisor_apply hpa_m.meromorphicOn (mem_univ z), hord_div,
      divisor_apply (meromorphic_poly_eval pa).meromorphicOn (mem_univ z), hord_pa,
      WithTop.untop₀_zero, posPart_zero, WithTop.untop₀_neg, WithTop.untop₀_coe,
      posPart_eq_zero.mpr (by omega)]
  · have hord_q : meromorphicOrderAt q.eval z = 0 := by
      have han_q := analyticAt_poly_eval q z
      rw [han_q.meromorphicOrderAt_eq, han_q.analyticOrderAt_eq_zero.mpr hqz]
      simp
    have hord_eq : meromorphicOrderAt (fun w ↦ pa.eval w / q.eval w) z =
        meromorphicOrderAt pa.eval z := by
      have hdiv : meromorphicOrderAt (fun w ↦ pa.eval w / q.eval w) z =
          meromorphicOrderAt pa.eval z - meromorphicOrderAt q.eval z :=
        meromorphicOrderAt_div ((meromorphic_poly_eval pa) z) ((meromorphic_poly_eval q) z)
      rw [hdiv, hord_q, sub_zero]
    rw [divisor_apply hpa_m.meromorphicOn (mem_univ z), hord_eq,
      divisor_apply (meromorphic_poly_eval pa).meromorphicOn (mem_univ z)]

private lemma posPart_divisor_wronskian {r : RatFunc ℂ} (hr : ¬ IsConstRatFunc r) :
    (divisor (r.num.derivative * r.denom - r.num * r.denom.derivative).eval univ)⁺ =
      (divisor (deriv (evalRatFunc r)) univ)⁺ + (divisor r.denom.eval univ)⁺ -
        (divisor r.denom.eval univ)⁺.truncate₁ := by
  set p := r.num
  set q := r.denom
  set W := p.derivative * q - p * q.derivative
  have hr0 : r ≠ 0 := fun h0 ↦ hr ((isConstRatFunc_iff r).mpr ⟨0, by simp [h0]⟩)
  have hW : W ≠ 0 := wronskian_ne_zero_of_not_const hr
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
  have hcod : deriv (evalRatFunc r) =ᶠ[codiscrete ℂ] fun z ↦ W.eval z / q.eval z ^ 2 := by
    filter_upwards [codiscrete_poly_ne_zero hq0] with z hqz
    rw [show evalRatFunc r = fun w ↦ p.eval w / q.eval w from funext (evalRatFunc_def r),
      ((p.hasDerivAt z).fun_div (q.hasDerivAt z) hqz).deriv]
    simp [W]
  have hdiv_deriv : divisor (deriv (evalRatFunc r)) univ =
      divisor W.eval univ - 2 • divisor q.eval univ := by
    rw [divisor_congr_codiscreteWithin hcod isOpen_univ]
    ext z
    have hWm : Meromorphic W.eval := meromorphic_poly_eval W
    have hqm : Meromorphic (fun w ↦ q.eval w ^ 2) := (meromorphic_poly_eval q).fun_pow (n := 2)
    have hdiv_ord0 : meromorphicOrderAt (fun w ↦ W.eval w / q.eval w ^ 2) z =
        meromorphicOrderAt W.eval z - meromorphicOrderAt (fun w ↦ q.eval w ^ 2) z :=
      meromorphicOrderAt_div (hWm z) (hqm z)
    have hqm_ord : meromorphicOrderAt (fun w ↦ q.eval w ^ 2) z =
        (2 : ℕ) * meromorphicOrderAt q.eval z :=
      meromorphicOrderAt_pow ((meromorphic_poly_eval q) z)
    lift meromorphicOrderAt W.eval z to ℤ using meromorphicOrderAt_poly_ne_top hW z with w hw
    lift meromorphicOrderAt q.eval z to ℤ using meromorphicOrderAt_poly_ne_top hq0 z with m hm
    have hdiv_ord : meromorphicOrderAt (fun w ↦ W.eval w / q.eval w ^ 2) z =
        ((w - 2 * m : ℤ) : WithTop ℤ) := by
      rw [hdiv_ord0, hqm_ord]
      rw [show ((2 : ℕ) : WithTop ℤ) * (m : WithTop ℤ) = ((2 * m : ℤ) : WithTop ℤ) from rfl,
        ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.sub_apply, Pi.smul_apply,
      divisor_apply (hWm.fun_div hqm).meromorphicOn (mem_univ z),
      divisor_apply hWm.meromorphicOn (mem_univ z),
      divisor_apply (meromorphic_poly_eval q).meromorphicOn (mem_univ z),
      hdiv_ord, ← hw, ← hm, WithTop.untop₀_coe]
    simp only [nsmul_eq_mul]
    ring
  have hneg_deriv := divisor_deriv_negPart_eq (meromorphic_evalRatFunc r)
  have hneg_r := negPart_divisor_evalRatFunc r
  rw [hneg_r] at hneg_deriv
  have hW_pos : (divisor W.eval univ)⁺ = divisor W.eval univ :=
    posPart_eq_self.mpr (divisor_poly_nonneg' W)
  have hq_pos : (divisor q.eval univ)⁺ = divisor q.eval univ :=
    posPart_eq_self.mpr (divisor_poly_nonneg' q)
  ext z
  have hpos_neg :=
    congr_fun (congr_arg (⇑) (posPart_sub_negPart (divisor (deriv (evalRatFunc r)) univ))) z
  have hdd := congr_fun (congr_arg (⇑) hdiv_deriv) z
  have hnd := congr_fun (congr_arg (⇑) hneg_deriv) z
  have hWp := congr_fun (congr_arg (⇑) hW_pos) z
  have hqp := congr_fun (congr_arg (⇑) hq_pos) z
  simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sub,
    Function.locallyFinsuppWithin.coe_nsmul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply] at hpos_neg hdd hnd hWp hqp ⊢
  simp only [nsmul_eq_mul] at hdd
  dsimp only [q] at hpos_neg hdd hnd hWp hqp ⊢
  omega

/-- **Second Main Theorem for rational functions (ramification form)**: holds eventually with zero
remainder term for every non-constant `r : RatFunc ℂ`. -/
theorem secondMainTheorem_ramification_evalRatFunc {r : RatFunc ℂ} (hr : ¬ IsConstRatFunc r)
    (S : Finset ℂ) :
    ∀ᶠ R in atTop,
      ((S.card : ℝ) - 1) * characteristic (evalRatFunc r) ⊤ R ≤
        truncatedLogCounting (evalRatFunc r) ⊤ R +
          ∑ a ∈ S, truncatedLogCounting (evalRatFunc r) a R -
          (logCounting (deriv (evalRatFunc r)) 0 R -
            ∑ a ∈ S,
              (logCounting (evalRatFunc r) a R - truncatedLogCounting (evalRatFunc r) a R)) := by
  classical
  have hr0 : r ≠ 0 := fun h0 ↦ hr ((isConstRatFunc_iff r).mpr ⟨0, by simp [h0]⟩)
  set p := r.num
  set q := r.denom
  set W := p.derivative * q - p * q.derivative
  have hW : W ≠ 0 := wronskian_ne_zero_of_not_const hr
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
  obtain ⟨CL, hCL⟩ := (isBigO_characteristic_top_evalRatFunc_sub_natDegree_mul_log hr0).bound
  obtain ⟨Cq, hCq⟩ := logCounting_poly_eventuallyEq hq0
  obtain ⟨CW, hCW⟩ := logCounting_poly_eventuallyEq hW
  choose Ca hCa_ev using
    fun a : ℂ ↦ logCounting_poly_eventuallyEq (sub_C_mul_ne_zero_of_not_const hr a)
  have hCa_all : ∀ᶠ R in atTop, ∀ a ∈ S,
      (divisor (p - C a * q).eval univ)⁺.logCounting R =
        ((p - C a * q).natDegree : ℝ) * Real.log R - Ca a :=
    (Filter.eventually_all_finset S).mpr fun a _ ↦ hCa_ev a
  have hW_div := posPart_divisor_wronskian hr
  set d : ℕ := max p.natDegree q.natDegree
  set C_tot : ℝ := |((S.card : ℝ) - 1)| * max CL 0 + |Cq| + |CW| + ∑ a ∈ S, |Ca a|
  filter_upwards [hCL, hCq, hCW, hCa_all, tendsto_log_atTop.eventually_ge_atTop C_tot,
    eventually_ge_atTop (1 : ℝ)] with R hR_char hR_q hR_W hR_a hR_log hR1
  have hLHS : ((S.card : ℝ) - 1) * characteristic (evalRatFunc r) ⊤ R ≤
      ((S.card : ℝ) - 1) * (d : ℝ) * Real.log R + |((S.card : ℝ) - 1)| * max CL 0 := by
    rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hR_char
    have hmax_d : max (r.num.natDegree : ℝ) (r.denom.natDegree : ℝ) = (d : ℝ) :=
      (Nat.cast_max r.num.natDegree r.denom.natDegree).symm
    rw [hmax_d] at hR_char
    have h1 : |characteristic (evalRatFunc r) ⊤ R - (d : ℝ) * Real.log R| ≤ max CL 0 :=
      hR_char.trans (le_max_left CL 0)
    have h2 : ((S.card : ℝ) - 1) * (characteristic (evalRatFunc r) ⊤ R - (d : ℝ) * Real.log R) ≤
        |((S.card : ℝ) - 1)| * max CL 0 :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    linarith
  have hdiv_log :
      (divisor W.eval univ)⁺.logCounting R =
        logCounting (deriv (evalRatFunc r)) 0 R + (divisor q.eval univ)⁺.logCounting R -
          truncatedLogCounting (evalRatFunc r) ⊤ R := by
    have hsub_tr :
        (divisor W.eval univ)⁺.logCounting R =
          ((divisor (deriv (evalRatFunc r)) univ)⁺ + (divisor q.eval univ)⁺ -
            (divisor (evalRatFunc r) univ)⁻.truncate₁).logCounting R := by
      rw [hW_div, negPart_divisor_evalRatFunc r]
    rw [hsub_tr, map_sub, map_add, Pi.sub_apply, Pi.add_apply, ← logCounting_zero,
      ← truncatedLogCounting_top]
  have hRHS_eq :
      truncatedLogCounting (evalRatFunc r) ⊤ R +
        ∑ a ∈ S, truncatedLogCounting (evalRatFunc r) a R -
        (logCounting (deriv (evalRatFunc r)) 0 R -
          ∑ a ∈ S, (logCounting (evalRatFunc r) a R -
            truncatedLogCounting (evalRatFunc r) a R)) =
        (divisor q.eval univ)⁺.logCounting R - (divisor W.eval univ)⁺.logCounting R +
          ∑ a ∈ S, (divisor (p - C a * q).eval univ)⁺.logCounting R := by
    have hsum_t :
        ∑ a ∈ S, truncatedLogCounting (evalRatFunc r) a R +
          ∑ a ∈ S, (logCounting (evalRatFunc r) a R -
            truncatedLogCounting (evalRatFunc r) a R) =
          ∑ a ∈ S, logCounting (evalRatFunc r) a R := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hsum_eq :
        ∑ a ∈ S, logCounting (evalRatFunc r) (a : WithTop ℂ) R =
          ∑ a ∈ S, (divisor (p - C a * q).eval univ)⁺.logCounting R := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [logCounting_coe, ← posPart_divisor_evalRatFunc_sub r a]
    linarith
  have hsum_a_eq :
      ∑ a ∈ S, (divisor (p - C a * q).eval univ)⁺.logCounting R =
        (∑ a ∈ S, ((p - C a * q).natDegree : ℝ)) * Real.log R - ∑ a ∈ S, Ca a := by
    rw [Finset.sum_congr rfl hR_a, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hRHS_val :
      (divisor q.eval univ)⁺.logCounting R - (divisor W.eval univ)⁺.logCounting R +
        ∑ a ∈ S, (divisor (p - C a * q).eval univ)⁺.logCounting R =
        ((q.natDegree : ℝ) + ∑ a ∈ S, ((p - C a * q).natDegree : ℝ) - (W.natDegree : ℝ)) *
          Real.log R - (Cq - CW + ∑ a ∈ S, Ca a) := by
    rw [hR_q, hR_W, hsum_a_eq]
    ring
  have hdeg_real :
      (((S.card : ℝ) - 1) * (d : ℝ) + 1) ≤
        (q.natDegree : ℝ) + ∑ a ∈ S, ((p - C a * q).natDegree : ℝ) - (W.natDegree : ℝ) := by
    exact_mod_cast degree_ineq_ramification hr S
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hRHS_lb :
      (((S.card : ℝ) - 1) * (d : ℝ) + 1) * Real.log R - (|Cq| + |CW| + ∑ a ∈ S, |Ca a|) ≤
        (divisor q.eval univ)⁺.logCounting R - (divisor W.eval univ)⁺.logCounting R +
          ∑ a ∈ S, (divisor (p - C a * q).eval univ)⁺.logCounting R := by
    rw [hRHS_val]
    have hmul := mul_le_mul_of_nonneg_right hdeg_real hlog_nn
    have hC_sum : Cq - CW + ∑ a ∈ S, Ca a ≤ |Cq| + |CW| + ∑ a ∈ S, |Ca a| := by
      have h1 := le_abs_self Cq
      have h2 := neg_le_abs CW
      have h3 : ∑ a ∈ S, Ca a ≤ ∑ a ∈ S, |Ca a| :=
        Finset.sum_le_sum fun a _ ↦ le_abs_self (Ca a)
      linarith
    linarith
  rw [hRHS_eq]
  have hgap : ((S.card : ℝ) - 1) * (d : ℝ) * Real.log R + |((S.card : ℝ) - 1)| * max CL 0 ≤
      (((S.card : ℝ) - 1) * (d : ℝ) + 1) * Real.log R - (|Cq| + |CW| + ∑ a ∈ S, |Ca a|) := by
    dsimp only [C_tot] at hR_log
    linarith
  exact hLHS.trans (hgap.trans hRHS_lb)

/-- **Second Main Theorem (ramification form)** in `IsFiniteMeasureSmallError` form for every
non-constant meromorphic `f : ℂ → ℂ` and `S : Finset ℂ`. -/
theorem secondMainTheorem_ramification_isFiniteMeasureSmallError {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (S : Finset ℂ) :
    ∃ R : ℝ → ℝ, IsFiniteMeasureSmallError f R ∧
      ∀ᶠ r in atTop,
        ((S.card : ℝ) - 1) * characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r -
            (logCounting (deriv f) 0 r -
              ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r)) + R r := by
  rcases isRationalFunction_or_isTranscendental hf with hrat | htrans
  · obtain ⟨r, hr_nc, _, _, heq⟩ :=
      exists_ratFunc_not_const_of_isNonconstantMeromorphic hf hrat
    refine ⟨fun _ ↦ 0, IsFiniteMeasureSmallError.zero f, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      secondMainTheorem_ramification_evalRatFunc hr_nc S] with R hR1 hsmt
    have hR0 : R ≠ 0 := by linarith
    have hderiv_eq : deriv f =ᶠ[codiscrete ℂ] deriv (evalRatFunc r) := heq.codiscrete_deriv
    rw [characteristic_congr_codiscrete heq hR0,
      truncatedLogCounting_congr_codiscrete heq,
      logCounting_congr_codiscrete heq,
      logCounting_congr_codiscrete hderiv_eq,
      add_zero]
    exact hsmt
  · obtain ⟨E, hEm, hEt, C, hC0, hbd⟩ :=
      secondMainTheorem_ramification_volume_lt_top hf.meromorphic hf.not_const S
    let R_err : ℝ → ℝ := fun r ↦ max 0
      (((S.card : ℝ) - 1) * characteristic f ⊤ r -
        (truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r -
          (logCounting (deriv f) 0 r -
            ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r))))
    have hgrowth := (isFiniteMeasureSmallError_growth_of_isTranscendental htrans).const_mul C
    refine ⟨R_err, hgrowth.of_isSmallError_le ⟨E, hEm, hEt, ?_⟩, Eventually.of_forall fun r ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1 hrE
      have hle := hbd hr1 hrE
      have hg_nn : 0 ≤ C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
        have hpos : 0 ≤ log⁺ (characteristic f ⊤ r) + Real.log r + 1 := by
          linarith [posLog_nonneg (x := characteristic f ⊤ r), Real.log_nonneg hr1]
        exact mul_nonneg hC0 hpos
      have hR_nn : 0 ≤ R_err r := le_max_left _ _
      rw [abs_of_nonneg hR_nn, abs_of_nonneg hg_nn]
      exact max_le hg_nn (by linarith)
    · have hle : ((S.card : ℝ) - 1) * characteristic f ⊤ r -
          (truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r -
            (logCounting (deriv f) 0 r -
              ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r))) ≤ R_err r :=
        le_max_right _ _
      linarith

/-- **Second Main Theorem (truncated form)** in `IsFiniteMeasureSmallError` form for every
non-constant meromorphic `f : ℂ → ℂ` and `S : Finset ℂ`. -/
theorem secondMainTheorem_truncated_isFiniteMeasureSmallError {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (S : Finset ℂ) :
    ∃ R : ℝ → ℝ, IsFiniteMeasureSmallError f R ∧
      ∀ᶠ r in atTop,
        ((S.card : ℝ) - 1) * characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r + R r := by
  obtain ⟨R, hR_small, hR⟩ := secondMainTheorem_ramification_isFiniteMeasureSmallError hf S
  refine ⟨R, hR_small, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR] with r hr1 hr
  linarith [sum_sub_truncatedLogCounting_le_logCounting_deriv_zero hf.meromorphic S hr1]

end Papers.arxiv_1608_02228
