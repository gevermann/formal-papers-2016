module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Subuhi Khan and Mumtaz Riyasat,
"Determinant approach to the 2-Iterated q-Appell and mixed type q-Appell polynomials",
arXiv:1606.04265 (v1), https://arxiv.org/abs/1606.04265.
Original paper copyright (c) 2016 Subuhi Khan and Mumtaz Riyasat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_1606_04265.SpecialPolynomials

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Certified Real and Complex Zeros of 2-Iterated and Mixed-Type $q$-Appell Polynomials

This module formalizes the real and non-real complex root structure and certified numerical zero
enclosures from Section 4 of Subuhi Khan and Mumtaz Riyasat, *"Determinant approach to the
2-Iterated $q$-Appell and mixed type $q$-Appell polynomials"* (`arXiv:1606.04265v1`):

1. **Conjugate pairing of non-real complex roots of real polynomials**: proves that for every $P \in
   \mathbb{R}[X]$ and $z \in \mathbb{C}$, complex conjugation preserves root multiplicity in
   `(P.map (algebraMap ℝ ℂ)).roots` and maps the multiset of non-real complex roots
   ($\mathrm{Im}(w) \ne 0$) to itself (`count_nonreal_roots_map_complex_conj`).
2. **Certified real and complex zeros of $B_{n, 1/2}^{[2]}(x)$ ($n = 1, 2, 3, 4$)**: establishes
   exact closed-form roots for $n = 1, 2$, tight open-interval enclosures of width $2 \times
   10^{-4}$ matching the four-decimal approximations for $n = 2, 3, 4$, and exact real and
   non-real complex root counts with multiplicity (`1 + 0 = 1`, `2 + 0 = 2`, `3 + 0 = 3`, and
   `2 + 2 = 4`, certifying the emergence of a complex-conjugate root pair at degree $4$).
3. **Certified real and complex zeros of $E_{n, 1/2}^{[2]}(x)$ ($n = 1, 2, 3$)**: establishes exact
   closed-form roots for $n = 1, 2$, tight open-interval enclosures for all three real roots at
   $n = 3$, exact real and non-real complex root counts, and a quantitative witness for the
   duplicated $n = 3$ numerical entry (`iteratedQEulerPoly_half_three_table9_discrepancy`).
4. **Certified real and complex zeros of ${}_B E_{n, 1/2}(x)$ ($n = 1, 2, 3$)**: establishes the
   exact root and four-decimal error bound for $n = 1$, exact real and non-real root counts for
   $n = 2$, and tight open-interval enclosures matching the printed four-decimal approximations for
   all three real roots at $n = 3$.
5. **Conjugate-sign discrepancy witness at $n = 3$**: proves for the printed real cubic
   $Q(X) = X^3 - \frac{7}{12} X^2 - \frac{5}{12} X + \frac{21}{70}$ that complex conjugation
   preserves roots and real parts, and that the sign-flipped value $-0.6314 + 0.2068 i$ satisfies
   $\lVert Q(-0.6314 + 0.2068 i) \rVert > 1 / 5$ whereas the conjugate pair
   $+0.6314 \pm 0.2068 i$ satisfies $\lVert Q(0.6314 \pm 0.2068 i) \rVert < 1 / 1000$.

## Main declarations

* Conjugate root pairing:
  `count_nonreal_roots_map_complex_conj`.
* Certified zeros of 2-iterated $q$-Bernoulli polynomials $B_{n, 1/2}^{[2]}(x)$:
  `roots_iteratedQBernoulliPoly_half_one`, `roots_iteratedQBernoulliPoly_half_two`,
  `roots_iteratedQBernoulliPoly_half_three`, `roots_iteratedQBernoulliPoly_half_four`.
* Certified zeros of 2-iterated $q$-Euler polynomials $E_{n, 1/2}^{[2]}(x)$ and table witness:
  `roots_iteratedQEulerPoly_half_one`, `roots_iteratedQEulerPoly_half_two`,
  `roots_iteratedQEulerPoly_half_three`, `iteratedQEulerPoly_half_three_table9_discrepancy`.
* Certified zeros of $q$-Bernoulli–Euler polynomials ${}_B E_{n, 1/2}(x)$:
  `roots_qBernoulliEulerPoly_half_one`, `roots_qBernoulliEulerPoly_half_two`,
  `roots_qBernoulliEulerPoly_half_three`.
* Conjugate-sign witness for the printed degree-$3$ complex zero pair:
  `table10_cubic_conjugate_sign_discrepancy`.

## Source correspondence

* `2IqAP_Final.tex` (`arXiv:1606.04265v1`):
  - Section 4, Table 9 and Table 10, Column 1 ($B_{n, 1/2}^{[2]}(x)$, $n = 1, 2, 3, 4$, lines
    994–1045 and 1100–1106): `roots_iteratedQBernoulliPoly_half_one`,
    `roots_iteratedQBernoulliPoly_half_two`, `roots_iteratedQBernoulliPoly_half_three`,
    `roots_iteratedQBernoulliPoly_half_four`.
  - Section 4, Table 9 and Table 10, Column 2 ($E_{n, 1/2}^{[2]}(x)$, $n = 1, 2, 3$, lines
    994–1045): `roots_iteratedQEulerPoly_half_one`, `roots_iteratedQEulerPoly_half_two`,
    `roots_iteratedQEulerPoly_half_three`, `iteratedQEulerPoly_half_three_table9_discrepancy`.
  - Section 4, Table 9 and Table 10, Column 4 (${}_B E_{n, 1/2}(x)$, $n = 1, 2, 3$, lines
    994–1045): `roots_qBernoulliEulerPoly_half_one`, `roots_qBernoulliEulerPoly_half_two`,
    `roots_qBernoulliEulerPoly_half_three`.
  - Section 4, Table 10, Remark 4.1, and Figures 4.13–4.16 (conjugate pairing of non-real complex
    roots and Table 10 row $n = 3$, lines 1025–1101): `count_nonreal_roots_map_complex_conj`,
    `table10_cubic_conjugate_sign_discrepancy`.

## Formalization notes

* **Section 4, Table 9, row $n = 3$, column $E_{n, 1/2}^{[2]}(x)$ (`arXiv:1606.04265v1`, lines
  1010–1011) — duplicated column entries**: Table 9 lists `-3.2768, -0.2642, 2.3743` for
  $E_{3, 1/2}^{[2]}(x)$, repeating verbatim the adjacent $G_{3, 1/2}^{[2]}(x)$ column. Those three
  numbers sum to $-1.1667$ rather than the Vieta root sum $7 / 4$ of
  $E_{3, 1/2}^{[2]}(x) = x^3 - \frac{7}{4} x^2 + \frac{7}{32} x + \frac{5}{16}$, and
  $|E_{3, 1/2}^{[2]}(-3.2768)| > 50$ (`iteratedQEulerPoly_half_three_table9_discrepancy`).
  The three true real roots lie in $(-0.3381, -0.3379)$, $(0.6372, 0.6374)$, and
  $(1.4506, 1.4508)$ (`roots_iteratedQEulerPoly_half_three`).
* **Section 4, Table 9, row $n = 2$, columns $E_{n, 1/2}^{[2]}(x)$ and ${}_B E_{n, 1/2}(x)$
  (`arXiv:1606.04265v1`, line 1007) — propagation of Table 8 $n = 2$ coefficient misprints**:
  Table 9 reports `-0.0406, 1.5406` (the roots of the printed quadratic
  $x^2 - \frac{3}{2} x - \frac{1}{16}$ in Table 8 line 942) and `0.2411, 1.2589` (the roots of the
  printed quadratic $x^2 - \frac{3}{2} x + \frac{51}{168}$ in Table 8 line 950). From the series
  and determinant definitions at $q = 1 / 2$, $E_{2, 1/2}^{[2]}(x) = x^2 - \frac{3}{2} x +
  \frac{1}{8}$ with exact real roots $\frac{3 \mp \sqrt{7}}{4}$
  (`roots_iteratedQEulerPoly_half_two`), and
  ${}_B E_{2, 1/2}(x) = x^2 - \frac{7}{4} x + \frac{79}{168}$, which likewise has two real roots
  and zero non-real complex roots (`roots_qBernoulliEulerPoly_half_two`).
* **Section 4, Table 10, row $n = 3$, column ${}_B G_{n, 1/2}(x)$ (`arXiv:1606.04265v1`, lines
  1038–1039) — sign misprint in complex-conjugate root pair**: Table 10 prints
  `-0.6314 + 0.2068i, 0.6314 - 0.2068i` with an extraneous leading minus sign on the first real
  part. For the corresponding real cubic $Q(X) = X^3 - \frac{7}{12} X^2 - \frac{5}{12} X +
  \frac{21}{70}$ in Table 8 (line 954), non-real complex roots occur in conjugate pairs sharing the
  same real part, with $\lVert Q(-0.6314 + 0.2068 i) \rVert > 1 / 5$ whereas
  $\lVert Q(0.6314 \pm 0.2068 i) \rVert < 1 / 1000$ (`table10_cubic_conjugate_sign_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_1606_04265

open Finset Polynomial Matrix QCalculus
open scoped Polynomial

/-! ### Conjugate pairing of non-real complex roots and general root-counting helpers -/

private lemma map_starRingEnd_map_complex (P : ℝ[X]) :
    (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
  rw [Polynomial.map_map]
  congr 1
  ext r
  exact Complex.conj_ofReal r

private lemma eval_map_complex_starRingEnd (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval z) := by
  conv_lhs => rw [← map_starRingEnd_map_complex P]
  exact eval_map_apply (starRingEnd ℂ) z

private lemma rootMultiplicity_starRingEnd_le (P : ℝ[X]) (z : ℂ) :
    rootMultiplicity z (P.map (algebraMap ℝ ℂ)) ≤
      rootMultiplicity (starRingEnd ℂ z) (P.map (algebraMap ℝ ℂ)) := by
  set Q := P.map (algebraMap ℝ ℂ)
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [le_rootMultiplicity_iff hQ]
    have hdvd : (X - C z) ^ rootMultiplicity z Q ∣ Q := pow_rootMultiplicity_dvd Q z
    have hmap := Polynomial.map_dvd (starRingEnd ℂ) hdvd
    rwa [map_starRingEnd_map_complex P, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] at hmap

/-- For every real polynomial $P \in \mathbb{R}[X]$ and $z \in \mathbb{C}$, complex conjugation
`starRingEnd ℂ` preserves the root multiplicity `(P.map (algebraMap ℝ ℂ)).roots.count` and maps the
filtered multiset of non-real complex roots ($\mathrm{Im}(w) \ne 0$) to itself. -/
theorem count_nonreal_roots_map_complex_conj (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).roots.count (starRingEnd ℂ z) =
        (P.map (algebraMap ℝ ℂ)).roots.count z ∧
      (z ∈ (P.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ ↦ w.im ≠ 0) ↔
        starRingEnd ℂ z ∈ (P.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ ↦ w.im ≠ 0)) := by
  have hmult :
      rootMultiplicity (starRingEnd ℂ z) (P.map (algebraMap ℝ ℂ)) =
        rootMultiplicity z (P.map (algebraMap ℝ ℂ)) := by
    apply le_antisymm
    · have h := rootMultiplicity_starRingEnd_le P (starRingEnd ℂ z)
      rwa [RingHomCompTriple.comp_apply] at h
    · exact rootMultiplicity_starRingEnd_le P z
  have hcount :
      (P.map (algebraMap ℝ ℂ)).roots.count (starRingEnd ℂ z) =
        (P.map (algebraMap ℝ ℂ)).roots.count z := by
    rw [count_roots, count_roots, hmult]
  refine ⟨hcount, ?_⟩
  rw [Multiset.mem_filter, Multiset.mem_filter, ← Multiset.count_pos, ← Multiset.count_pos,
    hcount, Complex.conj_im, neg_ne_zero]

private lemma roots_of_eq_X_sub_C {P : ℝ[X]} {a : ℝ} (hP : P = X - C a) :
    P.IsRoot a ∧ P.roots = {a} ∧ P.roots.card = 1 ∧
      (P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0) = 0 := by
  subst hP
  have hroot : (X - C a).IsRoot a := by simp [IsRoot.def]
  have hroots : (X - C a).roots = {a} := roots_X_sub_C a
  have hnonreal :
      ((X - C a : ℝ[X]).map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, roots_X_sub_C]
    simp
  exact ⟨hroot, hroots, by rw [hroots, Multiset.card_singleton], hnonreal⟩

private lemma roots_of_eq_mul_X_sub_C {P : ℝ[X]} {r₁ r₂ : ℝ}
    (hP : P = (X - C r₁) * (X - C r₂)) :
    P.IsRoot r₁ ∧ P.IsRoot r₂ ∧ P.roots.card = 2 ∧
      (((P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0)).card = 0) := by
  subst hP
  have hne1 : (X - C r₁ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r₁
  have hne2 : (X - C r₂ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r₂
  have hne : (X - C r₁) * (X - C r₂) ≠ 0 := mul_ne_zero hne1 hne2
  have hcard : ((X - C r₁) * (X - C r₂)).roots.card = 2 := by
    rw [roots_mul hne, roots_X_sub_C, roots_X_sub_C]
    simp
  have hdeg : ((X - C r₁) * (X - C r₂)).natDegree = 2 := by
    rw [natDegree_mul hne1 hne2, natDegree_X_sub_C, natDegree_X_sub_C]
  have htot := card_roots_add_card_nonreal_roots_map_complex hne
  rw [hcard, hdeg] at htot
  refine ⟨by simp [IsRoot.def], by simp [IsRoot.def], hcard, by omega⟩

private lemma exists_isRoot_Ioo_of_eval_mul_neg {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) : ∃ r ∈ Set.Ioo a b, P.IsRoot r := by
  by_cases ha : P.eval a < 0
  · have hb : 0 < P.eval b := by nlinarith
    obtain ⟨r, hr, heval⟩ := intermediate_value_Ioo hab.le P.continuousOn ⟨ha, hb⟩
    exact ⟨r, hr, heval⟩
  · have ha0 : 0 ≤ P.eval a := not_lt.mp ha
    have hane : P.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
    have ha' : 0 < P.eval a := lt_of_le_of_ne ha0 hane.symm
    have hb : P.eval b < 0 := by nlinarith
    obtain ⟨r, hr, heval⟩ := intermediate_value_Ioo' hab.le P.continuousOn ⟨hb, ha'⟩
    exact ⟨r, hr, heval⟩

private lemma cubic_roots_of_sign_changes {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ a₂) (ha₂ : a₂ < b₂) (hb₂₃ : b₂ ≤ a₃)
    (ha₃ : a₃ < b₃) (hs₁ : P.eval a₁ * P.eval b₁ < 0) (hs₂ : P.eval a₂ * P.eval b₂ < 0)
    (hs₃ : P.eval a₃ * P.eval b₃ < 0) :
    (∃ r₁ ∈ Set.Ioo a₁ b₁, P.IsRoot r₁) ∧
      (∃ r₂ ∈ Set.Ioo a₂ b₂, P.IsRoot r₂) ∧
      (∃ r₃ ∈ Set.Ioo a₃ b₃, P.IsRoot r₃) ∧
      P.roots.card = 3 ∧
      (((P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0)).card = 0) := by
  obtain ⟨r₁, hr₁I, hr₁⟩ := exists_isRoot_Ioo_of_eval_mul_neg ha₁ hs₁
  obtain ⟨r₂, hr₂I, hr₂⟩ := exists_isRoot_Ioo_of_eval_mul_neg ha₂ hs₂
  obtain ⟨r₃, hr₃I, hr₃⟩ := exists_isRoot_Ioo_of_eval_mul_neg ha₃ hs₃
  have h12 : r₁ < r₂ := lt_of_lt_of_le hr₁I.2 (hb₁₂.trans hr₂I.1.le)
  have h23 : r₂ < r₃ := lt_of_lt_of_le hr₂I.2 (hb₂₃.trans hr₃I.1.le)
  have h13 : r₁ < r₃ := h12.trans h23
  have hne : P ≠ 0 := hmon.ne_zero
  have hm1 : r₁ ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hr₁)
  have hm2 : r₂ ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hr₂)
  have hm3 : r₃ ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hr₃)
  have hsub : ({r₁, r₂, r₃} : Finset ℝ) ⊆ P.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({r₁, r₂, r₃} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12.ne, h13.ne]),
      Finset.card_insert_of_notMem (by simp [h23.ne]), Finset.card_singleton]
  have hge3 : 3 ≤ P.roots.card := by
    calc
      3 = ({r₁, r₂, r₃} : Finset ℝ).card := hcard3.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have hle3 : P.roots.card ≤ 3 := hdeg ▸ card_roots' P
  have hrcard : P.roots.card = 3 := le_antisymm hle3 hge3
  have htot := card_roots_add_card_nonreal_roots_map_complex hne
  rw [hrcard, hdeg] at htot
  exact ⟨⟨r₁, hr₁I, hr₁⟩, ⟨r₂, hr₂I, hr₂⟩, ⟨r₃, hr₃I, hr₃⟩, hrcard, by omega⟩

/-! ### Private low-degree expansions at $q = 1 / 2$ -/

private lemma qInt_half_vals :
    QAnalogue.qInt (1 / 2 : ℝ) 1 = 1 ∧
      QAnalogue.qInt (1 / 2 : ℝ) 2 = 3 / 2 ∧
      QAnalogue.qInt (1 / 2 : ℝ) 3 = 7 / 4 ∧
      QAnalogue.qInt (1 / 2 : ℝ) 4 = 15 / 8 ∧
      QAnalogue.qInt (1 / 2 : ℝ) 5 = 31 / 16 := by
  simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  norm_num

private lemma qBinom_half_vals :
    QAnalogue.qBinom (1 / 2 : ℝ) 2 1 = 3 / 2 ∧
      QAnalogue.qBinom (1 / 2 : ℝ) 3 1 = 7 / 4 ∧
      QAnalogue.qBinom (1 / 2 : ℝ) 3 2 = 7 / 4 ∧
      QAnalogue.qBinom (1 / 2 : ℝ) 4 1 = 15 / 8 ∧
      QAnalogue.qBinom (1 / 2 : ℝ) 4 2 = 35 / 16 ∧
      QAnalogue.qBinom (1 / 2 : ℝ) 4 3 = 15 / 8 := by
  have hq := qInt_half_vals
  have h21 : QAnalogue.qBinom (1 / 2 : ℝ) 2 1 = 3 / 2 := by
    rw [QAnalogue.qBinom_one_right, hq.2.1]
  have h31 : QAnalogue.qBinom (1 / 2 : ℝ) 3 1 = 7 / 4 := by
    rw [QAnalogue.qBinom_one_right, hq.2.2.1]
  have h32 : QAnalogue.qBinom (1 / 2 : ℝ) 3 2 = 7 / 4 := by
    rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self, h21]; norm_num
  have h41 : QAnalogue.qBinom (1 / 2 : ℝ) 4 1 = 15 / 8 := by
    rw [QAnalogue.qBinom_one_right, hq.2.2.2.1]
  have h42 : QAnalogue.qBinom (1 / 2 : ℝ) 4 2 = 35 / 16 := by
    rw [QAnalogue.qBinom_succ_succ, h32, h31]; norm_num
  have h43 : QAnalogue.qBinom (1 / 2 : ℝ) 4 3 = 15 / 8 := by
    rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self, h32]; norm_num
  exact ⟨h21, h31, h32, h41, h42, h43⟩

private lemma qBernoulliNum_half_vals :
    qBernoulliNum (1 / 2 : ℝ) 1 = -2 / 3 ∧
      qBernoulliNum (1 / 2 : ℝ) 2 = 2 / 21 ∧
      qBernoulliNum (1 / 2 : ℝ) 3 = 1 / 45 ∧
      qBernoulliNum (1 / 2 : ℝ) 4 = 29 / 7812 := by
  have hq := qInt_half_vals
  have hb := qBinom_half_vals
  have hc1 := congrFun (qBinomConv_recip_qBernoulliNum (1 / 2 : ℝ)) 1
  have hc2 := congrFun (qBinomConv_recip_qBernoulliNum (1 / 2 : ℝ)) 2
  have hc3 := congrFun (qBinomConv_recip_qBernoulliNum (1 / 2 : ℝ)) 3
  have hc4 := congrFun (qBinomConv_recip_qBernoulliNum (1 / 2 : ℝ)) 4
  simp only [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    qDeltaSeq_succ, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qBernoulliRecipSeq_def,
    hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, hb.1, hb.2.1, hb.2.2.1,
    hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2] at hc1 hc2 hc3 hc4
  norm_num [qBernoulliNum_zero] at hc1 hc2 hc3 hc4
  have h1 : qBernoulliNum (1 / 2 : ℝ) 1 = -2 / 3 := by linarith
  have h2 : qBernoulliNum (1 / 2 : ℝ) 2 = 2 / 21 := by linarith
  have h3 : qBernoulliNum (1 / 2 : ℝ) 3 = 1 / 45 := by linarith
  have h4 : qBernoulliNum (1 / 2 : ℝ) 4 = 29 / 7812 := by linarith
  exact ⟨h1, h2, h3, h4⟩

private lemma qEulerNum_half_vals :
    qEulerNum (1 / 2 : ℝ) 1 = -1 / 2 ∧
      qEulerNum (1 / 2 : ℝ) 2 = -1 / 8 ∧
      qEulerNum (1 / 2 : ℝ) 3 = 3 / 64 := by
  have hb := qBinom_half_vals
  have hc1 := congrFun (qBinomConv_recip_qEulerNum (1 / 2 : ℝ)) 1
  have hc2 := congrFun (qBinomConv_recip_qEulerNum (1 / 2 : ℝ)) 2
  have hc3 := congrFun (qBinomConv_recip_qEulerNum (1 / 2 : ℝ)) 3
  simp only [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    qDeltaSeq_succ, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qEulerRecipSeq_zero,
    qEulerRecipSeq_succ, hb.1, hb.2.1, hb.2.2.1] at hc1 hc2 hc3
  norm_num [qEulerNum_zero] at hc1 hc2 hc3
  have h1 : qEulerNum (1 / 2 : ℝ) 1 = -1 / 2 := by linarith
  have h2 : qEulerNum (1 / 2 : ℝ) 2 = -1 / 8 := by linarith
  have h3 : qEulerNum (1 / 2 : ℝ) 3 = 3 / 64 := by linarith
  exact ⟨h1, h2, h3⟩

private lemma qAppellSeq_half_one_eq (c : ℕ → ℝ) (hc0 : c 0 = 1) :
    qAppellSeq (1 / 2 : ℝ) c 1 = X + C (c 1) := by
  rw [qAppellSeq_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, hc0, one_mul, map_one]
  norm_num

private lemma qAppellSeq_half_two_eq (c : ℕ → ℝ) (hc0 : c 0 = 1) :
    qAppellSeq (1 / 2 : ℝ) c 2 = X ^ 2 + C (3 / 2 * c 1) * X + C (c 2) := by
  have hb := qBinom_half_vals
  rw [qAppellSeq_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, hb.1, hc0, one_mul, map_one]
  norm_num

private lemma qAppellSeq_half_three_eq (c : ℕ → ℝ) (hc0 : c 0 = 1) :
    qAppellSeq (1 / 2 : ℝ) c 3 =
      X ^ 3 + C (7 / 4 * c 1) * X ^ 2 + C (7 / 4 * c 2) * X + C (c 3) := by
  have hb := qBinom_half_vals
  rw [qAppellSeq_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, hb.2.1, hb.2.2.1, hc0, one_mul,
    map_one]
  norm_num

private lemma qAppellSeq_half_four_eq (c : ℕ → ℝ) (hc0 : c 0 = 1) :
    qAppellSeq (1 / 2 : ℝ) c 4 =
      X ^ 4 + C (15 / 8 * c 1) * X ^ 3 + C (35 / 16 * c 2) * X ^ 2 +
        C (15 / 8 * c 3) * X + C (c 4) := by
  have hb := qBinom_half_vals
  rw [qAppellSeq_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, hb.2.2.2.1, hb.2.2.2.2.1,
    hb.2.2.2.2.2, hc0, one_mul, map_one]
  norm_num

private lemma qBinomConv_half_vals {a b : ℕ → ℝ} (ha0 : a 0 = 1) (hb0 : b 0 = 1) :
    qBinomConv (1 / 2 : ℝ) a b 0 = 1 ∧
      qBinomConv (1 / 2 : ℝ) a b 1 = b 1 + a 1 ∧
      qBinomConv (1 / 2 : ℝ) a b 2 = b 2 + 3 / 2 * a 1 * b 1 + a 2 ∧
      qBinomConv (1 / 2 : ℝ) a b 3 =
        b 3 + 7 / 4 * a 1 * b 2 + 7 / 4 * a 2 * b 1 + a 3 ∧
      qBinomConv (1 / 2 : ℝ) a b 4 =
        b 4 + 15 / 8 * a 1 * b 3 + 35 / 16 * a 2 * b 2 + 15 / 8 * a 3 * b 1 + a 4 := by
  have hqb := qBinom_half_vals
  simp only [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, hqb.1, hqb.2.1, hqb.2.2.1, hqb.2.2.2.1,
    hqb.2.2.2.2.1, hqb.2.2.2.2.2, ha0, hb0]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private lemma b2_half_one_eq :
    iteratedQBernoulliPoly (1 / 2 : ℝ) 1 = X - C (4 / 3) := by
  have hc := qBinomConv_half_vals (qBernoulliNum_zero (1 / 2 : ℝ)) (qBernoulliNum_zero (1 / 2 : ℝ))
  rw [iteratedQBernoulliPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_one_eq _ hc.1,
    hc.2.1, qBernoulliNum_half_vals.1]
  simp only [← C_neg, sub_eq_add_neg]; norm_num

private lemma b2_half_two_eq :
    iteratedQBernoulliPoly (1 / 2 : ℝ) 2 = X ^ 2 - C 2 * X + C (6 / 7) := by
  have hc := qBinomConv_half_vals (qBernoulliNum_zero (1 / 2 : ℝ)) (qBernoulliNum_zero (1 / 2 : ℝ))
  have hb := qBernoulliNum_half_vals
  rw [iteratedQBernoulliPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_two_eq _ hc.1,
    hc.2.1, hc.2.2.1, hb.1, hb.2.1]
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg]; norm_num

private lemma b2_half_three_eq :
    iteratedQBernoulliPoly (1 / 2 : ℝ) 3 =
      X ^ 3 - C (7 / 3) * X ^ 2 + C (3 / 2) * X - C (8 / 45) := by
  have hc := qBinomConv_half_vals (qBernoulliNum_zero (1 / 2 : ℝ)) (qBernoulliNum_zero (1 / 2 : ℝ))
  have hb := qBernoulliNum_half_vals
  rw [iteratedQBernoulliPoly_def, iteratedQAppellSeq_eq_qAppellSeq,
    qAppellSeq_half_three_eq _ hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hb.1, hb.2.1, hb.2.2.1]
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg]; norm_num

private lemma b2_half_four_eq :
    iteratedQBernoulliPoly (1 / 2 : ℝ) 4 =
      X ^ 4 - C (5 / 2) * X ^ 3 + C (15 / 8) * X ^ 2 - C (1 / 3) * X - C (221 / 7812) := by
  have hc := qBinomConv_half_vals (qBernoulliNum_zero (1 / 2 : ℝ)) (qBernoulliNum_zero (1 / 2 : ℝ))
  have hb := qBernoulliNum_half_vals
  rw [iteratedQBernoulliPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_four_eq _ hc.1,
    hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg]; norm_num

private lemma e2_half_one_eq :
    iteratedQEulerPoly (1 / 2 : ℝ) 1 = X - C 1 := by
  have hc := qBinomConv_half_vals (qEulerNum_zero (1 / 2 : ℝ)) (qEulerNum_zero (1 / 2 : ℝ))
  rw [iteratedQEulerPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_one_eq _ hc.1,
    hc.2.1, qEulerNum_half_vals.1]
  simp only [← C_neg, sub_eq_add_neg]; norm_num

private lemma e2_half_two_eq :
    iteratedQEulerPoly (1 / 2 : ℝ) 2 = X ^ 2 - C (3 / 2) * X + C (1 / 8) := by
  have hc := qBinomConv_half_vals (qEulerNum_zero (1 / 2 : ℝ)) (qEulerNum_zero (1 / 2 : ℝ))
  have he := qEulerNum_half_vals
  rw [iteratedQEulerPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_two_eq _ hc.1,
    hc.2.1, hc.2.2.1, he.1, he.2.1]
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg]; norm_num

private lemma e2_half_three_eq :
    iteratedQEulerPoly (1 / 2 : ℝ) 3 =
      X ^ 3 - C (7 / 4) * X ^ 2 + C (7 / 32) * X + C (5 / 16) := by
  have hc := qBinomConv_half_vals (qEulerNum_zero (1 / 2 : ℝ)) (qEulerNum_zero (1 / 2 : ℝ))
  have he := qEulerNum_half_vals
  rw [iteratedQEulerPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_three_eq _ hc.1,
    hc.2.1, hc.2.2.1, hc.2.2.2.1, he.1, he.2.1, he.2.2]
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg]; norm_num

private lemma be_half_one_eq :
    qBernoulliEulerPoly (1 / 2 : ℝ) 1 = X - C (7 / 6) := by
  have hc := qBinomConv_half_vals (qEulerNum_zero (1 / 2 : ℝ)) (qBernoulliNum_zero (1 / 2 : ℝ))
  rw [qBernoulliEulerPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_one_eq _ hc.1,
    hc.2.1, qEulerNum_half_vals.1, qBernoulliNum_half_vals.1]
  simp only [← C_neg, sub_eq_add_neg]; norm_num

private lemma be_half_two_eq :
    qBernoulliEulerPoly (1 / 2 : ℝ) 2 = X ^ 2 - C (7 / 4) * X + C (79 / 168) := by
  have hc := qBinomConv_half_vals (qEulerNum_zero (1 / 2 : ℝ)) (qBernoulliNum_zero (1 / 2 : ℝ))
  have he := qEulerNum_half_vals
  have hb := qBernoulliNum_half_vals
  rw [qBernoulliEulerPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_two_eq _ hc.1,
    hc.2.1, hc.2.2.1, he.1, he.2.1, hb.1, hb.2.1]
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg]; norm_num

private lemma be_half_three_eq :
    qBernoulliEulerPoly (1 / 2 : ℝ) 3 =
      X ^ 3 - C (49 / 24) * X ^ 2 + C (79 / 96) * X + C (379 / 2880) := by
  have hc := qBinomConv_half_vals (qEulerNum_zero (1 / 2 : ℝ)) (qBernoulliNum_zero (1 / 2 : ℝ))
  have he := qEulerNum_half_vals
  have hb := qBernoulliNum_half_vals
  rw [qBernoulliEulerPoly_def, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_half_three_eq _ hc.1,
    hc.2.1, hc.2.2.1, hc.2.2.2.1, he.1, he.2.1, he.2.2, hb.1, hb.2.1, hb.2.2.1]
  simp only [sub_eq_add_neg, ← neg_mul, ← C_neg]; norm_num

/-! ### Certified zeros of $B_{n, 1/2}^{[2]}(x)$ ($n = 1, 2, 3, 4$) -/

/-- Exact real root $4 / 3$ (within $10^{-4}$ of $1.3333$), real root multiset, and empty non-real
complex root multiset of the degree-$1$ 2-iterated $q$-Bernoulli polynomial
$B_{1, 1/2}^{[2]}(x)$. -/
theorem roots_iteratedQBernoulliPoly_half_one :
    (iteratedQBernoulliPoly (1 / 2 : ℝ) 1).IsRoot (4 / 3) ∧
      |(4 / 3 : ℝ) - 13333 / 10000| < 1 / 10000 ∧
      (iteratedQBernoulliPoly (1 / 2 : ℝ) 1).roots = {4 / 3} ∧
      ((iteratedQBernoulliPoly (1 / 2 : ℝ) 1).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0) = 0 := by
  obtain ⟨hroot, hroots, -, hnonreal⟩ := roots_of_eq_X_sub_C b2_half_one_eq
  exact ⟨hroot, by norm_num, hroots, hnonreal⟩

/-- Exact real roots $1 \mp \frac{\sqrt{7}}{7}$, open-interval enclosures in $(0.6219, 0.6221)$ and
$(1.3779, 1.3781)$, and real and non-real complex root counts of $B_{2, 1/2}^{[2]}(x)$. -/
theorem roots_iteratedQBernoulliPoly_half_two :
    (iteratedQBernoulliPoly (1 / 2 : ℝ) 2).IsRoot (1 - Real.sqrt 7 / 7) ∧
      (iteratedQBernoulliPoly (1 / 2 : ℝ) 2).IsRoot (1 + Real.sqrt 7 / 7) ∧
      1 - Real.sqrt 7 / 7 ∈ Set.Ioo (6219 / 10000 : ℝ) (6221 / 10000) ∧
      1 + Real.sqrt 7 / 7 ∈ Set.Ioo (13779 / 10000 : ℝ) (13781 / 10000) ∧
      (iteratedQBernoulliPoly (1 / 2 : ℝ) 2).roots.card = 2 ∧
      (((iteratedQBernoulliPoly (1 / 2 : ℝ) 2).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  set r₁ : ℝ := 1 - Real.sqrt 7 / 7
  set r₂ : ℝ := 1 + Real.sqrt 7 / 7
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
  have hsum : r₁ + r₂ = 2 := by ring
  have hprod : r₁ * r₂ = 6 / 7 := by
    calc
      r₁ * r₂ = 1 - Real.sqrt 7 ^ 2 / 49 := by ring
      _ = 6 / 7 := by rw [hsq]; norm_num
  have hfac : iteratedQBernoulliPoly (1 / 2 : ℝ) 2 = (X - C r₁) * (X - C r₂) := by
    rw [b2_half_two_eq, ← hsum, ← hprod]
    simp only [map_add, map_mul]
    ring
  obtain ⟨hr₁, hr₂, hcard, hnonreal⟩ := roots_of_eq_mul_X_sub_C hfac
  have hlo : 26453 / 10000 < Real.sqrt 7 := by nlinarith
  have hhi : Real.sqrt 7 < 26467 / 10000 := by nlinarith
  refine ⟨hr₁, hr₂, ?_, ?_, hcard, hnonreal⟩ <;> dsimp only [r₁, r₂] <;>
    exact ⟨by linarith, by linarith⟩

/-- Three real root enclosures in $(0.1521, 0.1523)$, $(0.9445, 0.9447)$, and $(1.2364, 1.2366)$,
together with exact real and non-real complex root counts for $B_{3, 1/2}^{[2]}(x)$. -/
theorem roots_iteratedQBernoulliPoly_half_three :
    (∃ r₁ ∈ Set.Ioo (1521 / 10000 : ℝ) (1523 / 10000),
        (iteratedQBernoulliPoly (1 / 2 : ℝ) 3).IsRoot r₁) ∧
      (∃ r₂ ∈ Set.Ioo (9445 / 10000 : ℝ) (9447 / 10000),
        (iteratedQBernoulliPoly (1 / 2 : ℝ) 3).IsRoot r₂) ∧
      (∃ r₃ ∈ Set.Ioo (12364 / 10000 : ℝ) (12366 / 10000),
        (iteratedQBernoulliPoly (1 / 2 : ℝ) 3).IsRoot r₃) ∧
      (iteratedQBernoulliPoly (1 / 2 : ℝ) 3).roots.card = 3 ∧
      (((iteratedQBernoulliPoly (1 / 2 : ℝ) 3).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  refine cubic_roots_of_sign_changes (monic_iteratedQBernoulliPoly (1 / 2 : ℝ) 3)
    (natDegree_iteratedQBernoulliPoly (1 / 2 : ℝ) 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [b2_half_three_eq]; norm_num
  · rw [b2_half_three_eq]; norm_num
  · rw [b2_half_three_eq]; norm_num

/-- Certified real and non-real complex zero structure of the quartic 2-iterated $q$-Bernoulli
polynomial $B_{4, 1/2}^{[2]}(x)$: there exist real zeros in $(-0.0618, -0.0616)$ and
$(0.3822, 0.3824)$, the total number of real roots counted with multiplicity is `2`, and the total
number of non-real complex roots counted with multiplicity is `2`. -/
theorem roots_iteratedQBernoulliPoly_half_four :
    (∃ r₁ ∈ Set.Ioo (-618 / 10000 : ℝ) (-616 / 10000),
        (iteratedQBernoulliPoly (1 / 2 : ℝ) 4).IsRoot r₁) ∧
      (∃ r₂ ∈ Set.Ioo (3822 / 10000 : ℝ) (3824 / 10000),
        (iteratedQBernoulliPoly (1 / 2 : ℝ) 4).IsRoot r₂) ∧
      (iteratedQBernoulliPoly (1 / 2 : ℝ) 4).roots.card = 2 ∧
      (((iteratedQBernoulliPoly (1 / 2 : ℝ) 4).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 2 := by
  set P := iteratedQBernoulliPoly (1 / 2 : ℝ) 4
  have hs₁ : P.eval (-618 / 10000) * P.eval (-616 / 10000) < 0 := by
    rw [show P = _ from b2_half_four_eq]; norm_num
  have hs₂ : P.eval (3822 / 10000) * P.eval (3824 / 10000) < 0 := by
    rw [show P = _ from b2_half_four_eq]; norm_num
  obtain ⟨r₁, hr₁I, hr₁⟩ := exists_isRoot_Ioo_of_eval_mul_neg (by norm_num) hs₁
  obtain ⟨r₂, hr₂I, hr₂⟩ := exists_isRoot_Ioo_of_eval_mul_neg (by norm_num) hs₂
  set u : ℝ := r₁ + r₂
  set v : ℝ := r₁ * r₂
  set s : ℝ := u - 5 / 2
  set t : ℝ := 15 / 8 + u * s - v
  set Q : ℝ[X] := X ^ 2 + C s * X + C t
  set α : ℝ := -(1 / 3) + u * t - v * s
  set β : ℝ := -(221 / 7812) - v * t
  have hrem : P - (X - C r₁) * (X - C r₂) * Q = C α * X + C β := by
    rw [show P = X ^ 4 - C (5 / 2) * X ^ 3 + C (15 / 8) * X ^ 2 - C (1 / 3) * X - C (221 / 7812)
      from b2_half_four_eq]
    dsimp only [Q, α, β, t, s, u, v]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  have hev₁ : α * r₁ + β = 0 := by
    have h := congrArg (fun f : ℝ[X] ↦ f.eval r₁) hrem
    simpa [hr₁.eq_zero] using h.symm
  have hev₂ : α * r₂ + β = 0 := by
    have h := congrArg (fun f : ℝ[X] ↦ f.eval r₂) hrem
    simpa [hr₂.eq_zero] using h.symm
  have hr12 : r₁ < r₂ := by linarith [hr₁I.2, hr₂I.1]
  have hα : α = 0 := by nlinarith
  have hβ : β = 0 := by rw [hα, zero_mul, zero_add] at hev₁; exact hev₁
  have hfac : P = (X - C r₁) * (X - C r₂) * Q := by
    apply sub_eq_zero.mp
    rw [hrem, hα, hβ, map_zero, zero_mul, add_zero]
  have hdisc : s ^ 2 - 4 * t < 0 := by
    have hr1l := hr₁I.1; have hr1u := hr₁I.2
    have hr2l := hr₂I.1; have hr2u := hr₂I.2
    dsimp only [s, t, u, v]
    nlinarith
  have hQpos : ∀ x : ℝ, 0 < Q.eval x := fun x ↦ by
    have heval : Q.eval x = (x + s / 2) ^ 2 + (t - s ^ 2 / 4) := by
      simp only [Q, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      ring
    rw [heval]
    nlinarith [sq_nonneg (x + s / 2)]
  have hQne : Q ≠ 0 := fun h0 ↦ (hQpos 0).ne' (by simp [h0])
  have hQroots : Q.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    exact (hQpos x).ne' ((mem_roots hQne).mp hx).eq_zero
  have hne12 : (X - C r₁) * (X - C r₂) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)
  have hrcard : P.roots.card = 2 := by
    rw [hfac, roots_mul (mul_ne_zero hne12 hQne), roots_mul hne12, roots_X_sub_C, roots_X_sub_C,
      hQroots]
    simp
  have htot : P.roots.card +
      (((P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0)).card) = 4 := by
    rw [show P = iteratedQAppellSeq (1 / 2 : ℝ) (qBernoulliNum (1 / 2 : ℝ))
      (qBernoulliNum (1 / 2 : ℝ)) 4 from rfl]
    exact card_real_add_nonreal_roots_iteratedQAppellSeq (1 / 2 : ℝ)
      (qBernoulliNum_zero _) (qBernoulliNum_zero _) 4
  rw [hrcard] at htot
  exact ⟨⟨r₁, hr₁I, hr₁⟩, ⟨r₂, hr₂I, hr₂⟩, hrcard, by omega⟩

/-! ### Certified zeros of $E_{n, 1/2}^{[2]}(x)$ ($n = 1, 2, 3$) and $n = 3$ discrepancy witness -/

/-- Exact real root $1$, real root multiset, and real and non-real complex root counts of the
degree-$1$ 2-iterated $q$-Euler polynomial $E_{1, 1/2}^{[2]}(x)$. -/
theorem roots_iteratedQEulerPoly_half_one :
    (iteratedQEulerPoly (1 / 2 : ℝ) 1).IsRoot 1 ∧
      (iteratedQEulerPoly (1 / 2 : ℝ) 1).roots = {1} ∧
      (iteratedQEulerPoly (1 / 2 : ℝ) 1).roots.card = 1 ∧
      (((iteratedQEulerPoly (1 / 2 : ℝ) 1).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  obtain ⟨hroot, hroots, hcard, hnonreal⟩ := roots_of_eq_X_sub_C e2_half_one_eq
  exact ⟨hroot, hroots, hcard, by rw [hnonreal, Multiset.card_zero]⟩

/-- Exact real roots $\frac{3 \mp \sqrt{7}}{4}$ and real and non-real complex root counts of the
degree-$2$ 2-iterated $q$-Euler polynomial $E_{2, 1/2}^{[2]}(x)$. -/
theorem roots_iteratedQEulerPoly_half_two :
    (iteratedQEulerPoly (1 / 2 : ℝ) 2).IsRoot ((3 - Real.sqrt 7) / 4) ∧
      (iteratedQEulerPoly (1 / 2 : ℝ) 2).IsRoot ((3 + Real.sqrt 7) / 4) ∧
      (iteratedQEulerPoly (1 / 2 : ℝ) 2).roots.card = 2 ∧
      (((iteratedQEulerPoly (1 / 2 : ℝ) 2).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  set r₁ : ℝ := (3 - Real.sqrt 7) / 4
  set r₂ : ℝ := (3 + Real.sqrt 7) / 4
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsum : r₁ + r₂ = 3 / 2 := by ring
  have hprod : r₁ * r₂ = 1 / 8 := by
    calc
      r₁ * r₂ = (9 - Real.sqrt 7 ^ 2) / 16 := by ring
      _ = 1 / 8 := by rw [hsq]; norm_num
  have hfac : iteratedQEulerPoly (1 / 2 : ℝ) 2 = (X - C r₁) * (X - C r₂) := by
    rw [e2_half_two_eq, ← hsum, ← hprod]
    simp only [map_add, map_mul]
    ring
  exact roots_of_eq_mul_X_sub_C hfac

/-- Three real root enclosures in $(-0.3381, -0.3379)$, $(0.6372, 0.6374)$, and $(1.4506, 1.4508)$,
together with exact real and non-real complex root counts for $E_{3, 1/2}^{[2]}(x)$. -/
theorem roots_iteratedQEulerPoly_half_three :
    (∃ r₁ ∈ Set.Ioo (-3381 / 10000 : ℝ) (-3379 / 10000),
        (iteratedQEulerPoly (1 / 2 : ℝ) 3).IsRoot r₁) ∧
      (∃ r₂ ∈ Set.Ioo (6372 / 10000 : ℝ) (6374 / 10000),
        (iteratedQEulerPoly (1 / 2 : ℝ) 3).IsRoot r₂) ∧
      (∃ r₃ ∈ Set.Ioo (14506 / 10000 : ℝ) (14508 / 10000),
        (iteratedQEulerPoly (1 / 2 : ℝ) 3).IsRoot r₃) ∧
      (iteratedQEulerPoly (1 / 2 : ℝ) 3).roots.card = 3 ∧
      (((iteratedQEulerPoly (1 / 2 : ℝ) 3).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  refine cubic_roots_of_sign_changes (monic_iteratedQEulerPoly (1 / 2 : ℝ) 3)
    (natDegree_iteratedQEulerPoly (1 / 2 : ℝ) 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [e2_half_three_eq]; norm_num
  · rw [e2_half_three_eq]; norm_num
  · rw [e2_half_three_eq]; norm_num

/-- Quantitative witness showing that the values `-32768 / 10000`, `-2642 / 10000`, and
`23743 / 10000` are not approximate zeros of $E_{3, 1/2}^{[2]}(x)$: at $x = -32768 / 10000$,
$|E_{3, 1/2}^{[2]}(x)| > 50$, and their sum is $-11667 / 10000$ whereas the exact Vieta sum of the
real roots of $E_{3, 1/2}^{[2]}(x)$ equals $7 / 4$. -/
theorem iteratedQEulerPoly_half_three_table9_discrepancy :
    |(iteratedQEulerPoly (1 / 2 : ℝ) 3).eval (-32768 / 10000)| > 50 ∧
      (-32768 / 10000 : ℝ) + (-2642 / 10000) + 23743 / 10000 = -11667 / 10000 ∧
      (iteratedQEulerPoly (1 / 2 : ℝ) 3).roots.sum = 7 / 4 := by
  set P := iteratedQEulerPoly (1 / 2 : ℝ) 3
  have heval : |P.eval (-32768 / 10000)| > 50 := by
    rw [show P = _ from e2_half_three_eq]
    norm_num
  have hdeg : P.natDegree = 3 := natDegree_iteratedQEulerPoly (1 / 2 : ℝ) 3
  have hmon : P.Monic := monic_iteratedQEulerPoly (1 / 2 : ℝ) 3
  have hrcard : P.roots.card = P.natDegree := by
    rw [roots_iteratedQEulerPoly_half_three.2.2.2.1, hdeg]
  have hsplit : P.Splits := splits_iff_card_roots.mpr hrcard
  have hnext : P.nextCoeff = -7 / 4 := by
    rw [nextCoeff_of_natDegree_pos (by omega : 0 < P.natDegree), hdeg,
      show P = _ from e2_half_three_eq]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hvieta := hsplit.nextCoeff_eq_neg_sum_roots_of_monic hmon
  have hsum : P.roots.sum = 7 / 4 := by linarith
  exact ⟨heval, by norm_num, hsum⟩

/-! ### Certified zeros of ${}_B E_{n, 1/2}(x)$ ($n = 1, 2, 3$) -/

/-- Exact real root $7 / 6$ (within $10^{-4}$ of $1.1667$), real root multiset, and real and
non-real complex root counts of the degree-$1$ $q$-Bernoulli–Euler polynomial
${}_B E_{1, 1/2}(x)$. -/
theorem roots_qBernoulliEulerPoly_half_one :
    (qBernoulliEulerPoly (1 / 2 : ℝ) 1).IsRoot (7 / 6) ∧
      |(7 / 6 : ℝ) - 11667 / 10000| < 1 / 10000 ∧
      (qBernoulliEulerPoly (1 / 2 : ℝ) 1).roots = {7 / 6} ∧
      (qBernoulliEulerPoly (1 / 2 : ℝ) 1).roots.card = 1 ∧
      (((qBernoulliEulerPoly (1 / 2 : ℝ) 1).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  obtain ⟨hroot, hroots, hcard, hnonreal⟩ := roots_of_eq_X_sub_C be_half_one_eq
  exact ⟨hroot, by norm_num, hroots, hcard, by rw [hnonreal, Multiset.card_zero]⟩

/-- Exact real and non-real complex root counts (`2` and `0`) of the degree-$2$
$q$-Bernoulli–Euler polynomial ${}_B E_{2, 1/2}(x) = x^2 - \frac{7}{4} x + \frac{79}{168}$. -/
theorem roots_qBernoulliEulerPoly_half_two :
    (qBernoulliEulerPoly (1 / 2 : ℝ) 2).roots.card = 2 ∧
      (((qBernoulliEulerPoly (1 / 2 : ℝ) 2).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  set r₁ : ℝ := 7 / 8 - Real.sqrt (397 / 336) / 2
  set r₂ : ℝ := 7 / 8 + Real.sqrt (397 / 336) / 2
  have hsq : Real.sqrt (397 / 336) ^ 2 = 397 / 336 := Real.sq_sqrt (by norm_num)
  have hsum : r₁ + r₂ = 7 / 4 := by ring
  have hprod : r₁ * r₂ = 79 / 168 := by
    calc
      r₁ * r₂ = 49 / 64 - Real.sqrt (397 / 336) ^ 2 / 4 := by ring
      _ = 79 / 168 := by rw [hsq]; norm_num
  have hfac : qBernoulliEulerPoly (1 / 2 : ℝ) 2 = (X - C r₁) * (X - C r₂) := by
    rw [be_half_two_eq, ← hsum, ← hprod]
    simp only [map_add, map_mul]
    ring
  obtain ⟨-, -, hcard, hnonreal⟩ := roots_of_eq_mul_X_sub_C hfac
  exact ⟨hcard, hnonreal⟩

/-- Three real root enclosures in $(-0.1214, -0.1212)$, $(0.7909, 0.7911)$, and $(1.3718, 1.3720)$,
together with exact real and non-real complex root counts for ${}_B E_{3, 1/2}(x)$. -/
theorem roots_qBernoulliEulerPoly_half_three :
    (∃ r₁ ∈ Set.Ioo (-1214 / 10000 : ℝ) (-1212 / 10000),
        (qBernoulliEulerPoly (1 / 2 : ℝ) 3).IsRoot r₁) ∧
      (∃ r₂ ∈ Set.Ioo (7909 / 10000 : ℝ) (7911 / 10000),
        (qBernoulliEulerPoly (1 / 2 : ℝ) 3).IsRoot r₂) ∧
      (∃ r₃ ∈ Set.Ioo (13718 / 10000 : ℝ) (13720 / 10000),
        (qBernoulliEulerPoly (1 / 2 : ℝ) 3).IsRoot r₃) ∧
      (qBernoulliEulerPoly (1 / 2 : ℝ) 3).roots.card = 3 ∧
      (((qBernoulliEulerPoly (1 / 2 : ℝ) 3).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 0 := by
  refine cubic_roots_of_sign_changes (monic_qBernoulliEulerPoly (1 / 2 : ℝ) 3)
    (natDegree_qBernoulliEulerPoly (1 / 2 : ℝ) 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [be_half_three_eq]; norm_num
  · rw [be_half_three_eq]; norm_num
  · rw [be_half_three_eq]; norm_num

/-! ### Conjugate-sign discrepancy witness for the printed degree-$3$ complex zero pair -/

/-- For the real cubic polynomial $Q(X) = X^3 - \frac{7}{12} X^2 - \frac{5}{12} X + \frac{21}{70}$,
every complex root $z \in \mathbb{C}$ is accompanied by its complex conjugate $\bar{z}$ with the
same real part $\mathrm{Re}(\bar{z}) = \mathrm{Re}(z)$, and evaluating $Q$ shows
$\lVert Q(-0.6314 + 0.2068 i) \rVert > 1 / 5$ whereas both conjugate points
$0.6314 \pm 0.2068 i$ satisfy $\lVert Q(0.6314 \pm 0.2068 i) \rVert < 1 / 1000$. -/
theorem table10_cubic_conjugate_sign_discrepancy :
    let Q : ℝ[X] := X ^ 3 - C (7 / 12) * X ^ 2 - C (5 / 12) * X + C (21 / 70)
    (∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).IsRoot z →
        (Q.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) ∧ (starRingEnd ℂ z).re = z.re) ∧
      ‖(Q.map (algebraMap ℝ ℂ)).eval (-6314 / 10000 + (2068 / 10000) * Complex.I)‖ > 1 / 5 ∧
      ‖(Q.map (algebraMap ℝ ℂ)).eval (6314 / 10000 + (2068 / 10000) * Complex.I)‖ < 1 / 1000 ∧
      ‖(Q.map (algebraMap ℝ ℂ)).eval (6314 / 10000 - (2068 / 10000) * Complex.I)‖ < 1 / 1000 := by
  intro Q
  have hconj : ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).IsRoot z →
      (Q.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) ∧ (starRingEnd ℂ z).re = z.re := by
    intro z hz
    rw [IsRoot.def] at hz ⊢
    rw [eval_map_complex_starRingEnd, hz, map_zero]
    exact ⟨rfl, Complex.conj_re z⟩
  have hQmap : Q.map (algebraMap ℝ ℂ) =
      X ^ 3 - C (7 / 12 : ℂ) * X ^ 2 - C (5 / 12 : ℂ) * X + C (21 / 70 : ℂ) := by
    dsimp only [Q]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_div₀, map_ofNat]
  have hneg :
      ‖(Q.map (algebraMap ℝ ℂ)).eval (-6314 / 10000 + (2068 / 10000) * Complex.I)‖ > 1 / 5 := by
    set w := (Q.map (algebraMap ℝ ℂ)).eval (-6314 / 10000 + (2068 / 10000) * Complex.I)
    have him : 1 / 5 < |w.im| := by
      dsimp only [w]
      rw [hQmap]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      norm_num [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.mul_re, pow_succ, pow_zero]
    exact him.trans_le (Complex.abs_im_le_norm w)
  have hpos :
      ‖(Q.map (algebraMap ℝ ℂ)).eval (6314 / 10000 + (2068 / 10000) * Complex.I)‖ < 1 / 1000 := by
    set w := (Q.map (algebraMap ℝ ℂ)).eval (6314 / 10000 + (2068 / 10000) * Complex.I)
    have hsum : |w.re| + |w.im| < 1 / 1000 := by
      dsimp only [w]
      rw [hQmap]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      norm_num [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.mul_re, pow_succ, pow_zero]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt hsum
  have hpos_conj :
      ‖(Q.map (algebraMap ℝ ℂ)).eval (6314 / 10000 - (2068 / 10000) * Complex.I)‖ < 1 / 1000 := by
    have harg : (6314 / 10000 - (2068 / 10000) * Complex.I : ℂ) =
        starRingEnd ℂ (6314 / 10000 + (2068 / 10000) * Complex.I) := by
      simp only [map_add, map_mul, map_div₀, map_ofNat, Complex.conj_I]
      ring
    rw [harg, eval_map_complex_starRingEnd, Complex.norm_conj]
    exact hpos
  exact ⟨hconj, hneg, hpos, hpos_conj⟩

end Papers.arxiv_1606_04265
