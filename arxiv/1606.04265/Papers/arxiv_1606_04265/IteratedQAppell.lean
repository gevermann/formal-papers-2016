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

public import PaperLib.Analysis.QCalculus.QAppell

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# 2-Iterated $q$-Appell Polynomials: Analytic Generating Functions, Determinants, and Zeros

This module formalizes the general analytic, operational, determinantal, and root-counting theory
of 2-iterated $q$-Appell polynomials from Sections 1–3 and Section 4 (Remark 4.1 and concluding
note) of Subuhi Khan and Mumtaz Riyasat, *"Determinant approach to the 2-Iterated $q$-Appell and
mixed type $q$-Appell polynomials"* (`arXiv:1606.04265v1`), building on the algebraic $q$-Appell
and $q$-umbral infrastructure in `PaperLib.Analysis.QCalculus.QAppell`:

1. **Analytic $q$-exponential, polynomial $q$-Taylor expansion, and $D_q$-operator series**:
   defines `Papers.«arxiv-1606.04265».qExp` as $e_q(x) = \sum_{n = 0}^\infty x^n / [n]_q!$, proves
   its absolute convergence and infinite $q$-Pochhammer product identity
   $e_q(x) = 1 / ((1 - q) x; q)_\infty$ for $\lVert q \rVert < 1$ and $\lVert (1 - q) x \rVert < 1$
   (along with the $0 < q < 1$ real specialization), establishes both the finite and genuine
   infinite `HasSum` / `tsum` polynomial $q$-Taylor expansions in twisted $q$-falling factorials
   $(z - a)_{q, n}$ (including $\lVert q \rVert < 1$ and real $0 < q < 1$ specializations), and
   proves the genuine infinite `HasSum` / `tsum` Jackson $q$-derivative operator representation of
   $q$-Appell polynomials.
2. **Analytic generating functions, $D_q$-series, 2-iterated $q$-Appell numbers, and degree/monic
   properties**: proves absolute convergence and `HasSum` / `tsum` identities for the analytic
   $q$-exponential generating functions $A_q(t) e_q(x t)$ and $A_q^I(t) A_q^{II}(t) e_q(x t)$
   over complete normed fields and over $\mathbb{R}$ for $0 < q < 1$, establishes the infinite
   `HasSum` / `tsum` Jackson $q$-derivative series carrying $A_{n, q}^{II}(x)$ to
   $A_{n, q}^{[2]}(x)$, defines the 2-iterated $q$-Appell numbers
   $A_{n, q}^{[2]} = A_{n, q}^{[2]}(0)$ with their $q$-binomial convolution sum and symmetry, and
   proves monicity, exact degree $n$, and the Jackson $q$-Appell differential equation for
   normalized 2-iterated $q$-Appell sequences.
3. **Determinant representation and field-divided operational recurrences**: proves the $n = 0$
   and general $n$ determinant formulas for $A_{n, q}^{[2]}(x)$ in terms of the recursive
   reciprocal sequence $\beta = \mathrm{qReciprocalSeq}\,q\,a\,(a_0)^{-1}$, together with the
   field-divided operational recurrences for $A_{n, q}(x)$ and $A_{n, q}^{[2]}(x)$ (both general
   and self-iterated).
4. **Real and non-real complex zeros count identity**: proves that for every nonzero real
   polynomial $P \in \mathbb{R}[X]$, the number of real roots plus the number of non-real complex
   roots ($\mathrm{Im}(z) \ne 0$), counted with multiplicity, equals $\deg P$, specializes this
   identity to normalized 2-iterated $q$-Appell polynomials of degree $n$, establishes the
   distinct-root version under `Polynomial.Separable`, and exhibits a concrete degree-$2$
   multiplicity witness at $q = 1 / 2$ showing separability is necessary when counting distinct
   roots without multiplicity.

## Main declarations

* `qExp`, `summable_norm_qExp_term`, `summable_qExp_term`, `hasSum_qExp`,
  `qExp_eq_inv_qPochhammerInf`, `hasSum_qExp_real`.
* `iterate_qDeriv_eval_eq_eval_polyQDeriv`, `eval_eq_sum_qDeriv_qFallingFactorial`,
  `eval_eq_sum_qDeriv_qFallingFactorial_of_norm_lt_one`,
  `hasSum_qDeriv_qFallingFactorial`, `tsum_qDeriv_qFallingFactorial`,
  `hasSum_qDeriv_qFallingFactorial_of_norm_lt_one`,
  `tsum_qDeriv_qFallingFactorial_of_norm_lt_one`,
  `hasSum_qDeriv_qFallingFactorial_real`, `tsum_qDeriv_qFallingFactorial_real`,
  `hasSum_qDeriv_pow_eq_eval_qAppellSeq`, `tsum_qDeriv_pow_eq_eval_qAppellSeq`,
  `hasSum_qDeriv_pow_eq_eval_qAppellSeq_real`,
  `tsum_qDeriv_pow_eq_eval_qAppellSeq_real`.
* `hasSum_qAppellSeq_egf`, `tsum_qAppellSeq_egf`,
  `hasSum_iteratedQAppellSeq_egf`, `tsum_iteratedQAppellSeq_egf`,
  `hasSum_iteratedQAppellSeq_egf_real`, `hasSum_iteratedQAppellSeq_egf_witness`.
* `hasSum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq`,
  `tsum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq`,
  `iteratedQAppellNum`, `iteratedQAppellNum_eq_qBinomConv`,
  `iteratedQAppellNum_eq_sum`, `iteratedQAppellNum_comm`,
  `qDeriv_eval_iteratedQAppellSeq_succ`, `monic_iteratedQAppellSeq`,
  `natDegree_iteratedQAppellSeq`.
* `iteratedQAppellSeq_zero_eq_inv_qReciprocalSeq`,
  `iteratedQAppellSeq_eq_qReciprocalSeq_det`.
* `qAppellSeq_eq_inv_mul_X_pow_sub`, `iteratedQAppellSeq_eq_inv_mul_qAppellSeq_sub`,
  `iteratedQAppellSeq_self_eq_inv_mul_sub`, `qAppellSeq_eq_sum_iteratedQAppellSeq_self`.
* `card_roots_add_card_nonreal_roots_map_complex`,
  `card_real_add_nonreal_roots_iteratedQAppellSeq`,
  `card_toFinset_real_add_nonreal_roots_iteratedQAppellSeq_of_separable`,
  `exists_iteratedQAppellSeq_distinct_roots_lt_degree`.

## Source correspondence

* `2IqAP_Final.tex` (`arXiv:1606.04265v1`):
  - Section 1, eqs. (1.1)–(1.6): `TauCeti.qPochhammer`, `QCalculus.qNumber`,
    `QAnalogue.qFactorial`, `QAnalogue.qBinom`, `qExp`, `summable_norm_qExp_term`,
    `summable_qExp_term`, `hasSum_qExp`, `qExp_eq_inv_qPochhammerInf`, `hasSum_qExp_real`,
    `QCalculus.qDeriv`.
  - Section 1, eq. (1.7) ($q$-Taylor expansion):
    `iterate_qDeriv_eval_eq_eval_polyQDeriv`, `eval_eq_sum_qDeriv_qFallingFactorial`,
    `eval_eq_sum_qDeriv_qFallingFactorial_of_norm_lt_one`,
    `hasSum_qDeriv_qFallingFactorial`, `tsum_qDeriv_qFallingFactorial`,
    `hasSum_qDeriv_qFallingFactorial_of_norm_lt_one`,
    `tsum_qDeriv_qFallingFactorial_of_norm_lt_one`,
    `hasSum_qDeriv_qFallingFactorial_real`, `tsum_qDeriv_qFallingFactorial_real`.
  - Section 1, eqs. (1.8)–(1.14) ($q$-Appell polynomials, generating function, $q$-umbral group,
    and $D_q$-operator series): `Polynomial.IsQAppell`, `Polynomial.qAppellSeq`,
    `Polynomial.qDeriv_eval_qAppellSeq_succ`, `hasSum_qAppellSeq_egf`,
    `tsum_qAppellSeq_egf`, `Polynomial.qUmbralComp`, `Polynomial.NormalizedQAppell`,
    `hasSum_qDeriv_pow_eq_eval_qAppellSeq`, `tsum_qDeriv_pow_eq_eval_qAppellSeq`,
    `hasSum_qDeriv_pow_eq_eval_qAppellSeq_real`,
    `tsum_qDeriv_pow_eq_eval_qAppellSeq_real`.
  - Section 2, Theorem 2.1 (eqs. 2.1–2.7) and Remarks 2.1–2.2:
    `hasSum_iteratedQAppellSeq_egf`, `tsum_iteratedQAppellSeq_egf`,
    `hasSum_iteratedQAppellSeq_egf_real`,
    `PowerSeries.qAppellEgf_mul_qAppellEgf_mul_qExpSeries_X`,
    `Polynomial.iteratedQAppellSeq_eq_qUmbralComp`, `Polynomial.iteratedQAppellSeq_comm`.
  - Section 2, Theorem 2.2 (eq. 2.8) and Remark 2.3 (eq. 2.10):
    `Polynomial.iteratedQAppellSeq`,
    `hasSum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq`,
    `tsum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq`.
  - Section 2, eqs. (2.12)–(2.13) (2-iterated $q$-Appell numbers and symmetry):
    `iteratedQAppellNum`, `iteratedQAppellNum_eq_qBinomConv`, `iteratedQAppellNum_eq_sum`,
    `iteratedQAppellNum_comm`.
  - Section 3, Theorem 3.1 (eqs. 3.1–3.2):
    `iteratedQAppellSeq_zero_eq_inv_qReciprocalSeq`,
    `iteratedQAppellSeq_eq_qReciprocalSeq_det`.
  - Section 3, eqs. (3.21)–(3.22) (operational inversion recurrences):
    `qAppellSeq_eq_inv_mul_X_pow_sub`, `Polynomial.X_pow_eq_sum_qAppellSeq`,
    `iteratedQAppellSeq_eq_inv_mul_qAppellSeq_sub`,
    `iteratedQAppellSeq_self_eq_inv_mul_sub`,
    `Polynomial.qAppellSeq_eq_sum_iteratedQAppellSeq`,
    `qAppellSeq_eq_sum_iteratedQAppellSeq_self`.
  - Section 4, Remark 4.1 (lines 1072–1076):
    `card_roots_add_card_nonreal_roots_map_complex`,
    `card_real_add_nonreal_roots_iteratedQAppellSeq`,
    `card_toFinset_real_add_nonreal_roots_iteratedQAppellSeq_of_separable`,
    `exists_iteratedQAppellSeq_distinct_roots_lt_degree`.
  - Section 4, concluding note (line 1109): `Polynomial.isQAppell_iteratedQAppellSeq`,
    `qDeriv_eval_iteratedQAppellSeq_succ`, `Polynomial.monic_iteratedQAppellSeq`,
    `Polynomial.natDegree_iteratedQAppellSeq`.

## Formalization notes

* **Section 4, Remark 4.1 (`arXiv:1606.04265v1`, lines 1072–1076) — formalization note on root
  multiplicity**: Remark 4.1 states that for a 2-iterated $q$-Appell polynomial $A_{n, q}^{[2]}(x)$
  of degree $n$, the number of real zeros ($\mathrm{Im}(x) = 0$) equals $n$ minus the number of
  non-real complex zeros ($\mathrm{Im}(x) \ne 0$). Counted with algebraic multiplicity
  (`Multiset.card` on `Polynomial.roots`), this holds unconditionally for every real normalized
  pair (`card_real_add_nonreal_roots_iteratedQAppellSeq`). If read as a count of distinct zeros
  without multiplicity (`Finset.card` on `.roots.toFinset`), separability is required
  (`card_toFinset_real_add_nonreal_roots_iteratedQAppellSeq_of_separable`), as witnessed at
  $q = 1 / 2$ ($0 < q < 1$) and $n = 2$ by $A_{k, q}^I = A_{k, q}^{II} = \delta_{k, 0}$, where
  $A_{2, 1/2}^{[2]}(x) = x^2$ has $1$ distinct real zero and $0$ distinct non-real complex zeros
  (`exists_iteratedQAppellSeq_distinct_roots_lt_degree`).
-/

@[expose] public section

namespace Papers.arxiv_1606_04265

open Finset Polynomial Matrix QCalculus
open scoped Polynomial

/-! ### Analytic $q$-exponential function and generating function series -/

section QExpDef

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The analytic $q$-exponential function $e_q(x) = \sum_{n = 0}^\infty \frac{x^n}{[n]_q!}$ over a
normed field `𝕜`. -/
noncomputable def qExp (q x : 𝕜) : 𝕜 :=
  ∑' n : ℕ, x ^ n / QAnalogue.qFactorial q n

theorem qExp_def (q x : 𝕜) :
    qExp q x = ∑' n : ℕ, x ^ n / QAnalogue.qFactorial q n := rfl

@[simp, grind =]
theorem qExp_zero (q : 𝕜) : qExp q (0 : 𝕜) = 1 := by
  rw [qExp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private lemma qExp_term_eq_qPochhammer_div {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) (n : ℕ) :
    x ^ n / QAnalogue.qFactorial q n =
      ((1 - q) * x) ^ n / TauCeti.qPochhammer q q n := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [mul_pow, qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    mul_div_mul_left _ _ (pow_ne_zero n h1q)]

private lemma sum_range_egf_mul_eq_qBinomConv {q : 𝕜} (hq : ‖q‖ < 1) (u v : ℕ → 𝕜) (t : 𝕜)
    (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (u k * t ^ k / QAnalogue.qFactorial q k) *
          (v (n - k) * t ^ (n - k) / QAnalogue.qFactorial q (n - k))) =
      Polynomial.qBinomConv q u v n * t ^ n / QAnalogue.qFactorial q n := by
  rw [Polynomial.qBinomConv_def, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfk : QAnalogue.qFactorial q k ≠ 0 := qFactorial_ne_zero_of_norm_lt_one hq k
  have hfnk : QAnalogue.qFactorial q (n - k) ≠ 0 := qFactorial_ne_zero_of_norm_lt_one hq (n - k)
  have hfn : QAnalogue.qFactorial q n ≠ 0 := qFactorial_ne_zero_of_norm_lt_one hq n
  have hfac := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  have htpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero hfk hfnk) hfn).mpr
  calc
    u k * t ^ k * (v (n - k) * t ^ (n - k)) * QAnalogue.qFactorial q n
        = u k * v (n - k) * (t ^ k * t ^ (n - k)) *
            (QAnalogue.qBinom q n k * QAnalogue.qFactorial q k *
              QAnalogue.qFactorial q (n - k)) := by
          rw [hfac]; ring
    _ = QAnalogue.qBinom q n k * u k * v (n - k) * t ^ n *
          (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k)) := by
          rw [htpow]; ring

private lemma summable_norm_qBinomConv_egf {q t : 𝕜} (hq : ‖q‖ < 1) {u v : ℕ → 𝕜}
    (hu : Summable fun n : ℕ ↦ ‖u n * t ^ n / QAnalogue.qFactorial q n‖)
    (hv : Summable fun n : ℕ ↦ ‖v n * t ^ n / QAnalogue.qFactorial q n‖) :
    Summable fun n : ℕ ↦ ‖Polynomial.qBinomConv q u v n * t ^ n / QAnalogue.qFactorial q n‖ :=
  (summable_norm_sum_mul_range_of_summable_norm hu hv).congr fun n ↦
    congrArg norm (sum_range_egf_mul_eq_qBinomConv hq u v t n)

end QExpDef

section QExpConvergence

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the $q$-exponential series $\sum_{n = 0}^\infty \frac{x^n}{[n]_q!}$
over a complete normed field `𝕜` when $\lVert q \rVert < 1$ and $\lVert (1 - q) x \rVert < 1$. -/
theorem summable_norm_qExp_term {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖(1 - q) * x‖ < 1) :
    Summable fun n : ℕ ↦ ‖x ^ n / QAnalogue.qFactorial q n‖ :=
  (summable_norm_qBinomial_term (0 : 𝕜) hq hx).congr fun n ↦ by
    rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, ← qExp_term_eq_qPochhammer_div hq x n]

/-- Summability of the $q$-exponential series $\sum_{n = 0}^\infty \frac{x^n}{[n]_q!}$ over a
complete normed field `𝕜` when $\lVert q \rVert < 1$ and $\lVert (1 - q) x \rVert < 1$. -/
theorem summable_qExp_term {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖(1 - q) * x‖ < 1) :
    Summable fun n : ℕ ↦ x ^ n / QAnalogue.qFactorial q n :=
  (summable_norm_qExp_term hq hx).of_norm

/-- Euler's infinite-product summation of the $q$-exponential series (`HasSum` form) over a
complete normed field `𝕜`: for $\lVert q \rVert < 1$ and $\lVert (1 - q) x \rVert < 1$,
$\sum_{n = 0}^\infty \frac{x^n}{[n]_q!} = \frac{1}{((1 - q) x; q)_\infty}$. -/
theorem hasSum_qExp {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖(1 - q) * x‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ n / QAnalogue.qFactorial q n)
      (1 / TauCeti.qPochhammerInf ((1 - q) * x) q) :=
  (hasSum_inv_qPochhammer_mul_pow hq hx).congr_fun fun n ↦
    qExp_term_eq_qPochhammer_div hq x n

/-- Closed-form infinite-product evaluation $e_q(x) = \frac{1}{((1 - q) x; q)_\infty}$ of
`QCalculus.qExp` over a complete normed field `𝕜` for $\lVert q \rVert < 1$ and
$\lVert (1 - q) x \rVert < 1$. -/
theorem qExp_eq_inv_qPochhammerInf {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖(1 - q) * x‖ < 1) :
    qExp q x = 1 / TauCeti.qPochhammerInf ((1 - q) * x) q := by
  rw [qExp_def]
  exact (hasSum_qExp hq hx).tsum_eq

private lemma hasSum_qBinomConv_egf {q t : 𝕜} (hq : ‖q‖ < 1) {u v : ℕ → 𝕜}
    (hu : Summable fun n : ℕ ↦ ‖u n * t ^ n / QAnalogue.qFactorial q n‖)
    (hv : Summable fun n : ℕ ↦ ‖v n * t ^ n / QAnalogue.qFactorial q n‖) :
    HasSum
      (fun n : ℕ ↦ Polynomial.qBinomConv q u v n * t ^ n / QAnalogue.qFactorial q n)
      ((∑' n : ℕ, u n * t ^ n / QAnalogue.qFactorial q n) *
        ∑' n : ℕ, v n * t ^ n / QAnalogue.qFactorial q n) :=
  (hasSum_sum_range_mul_of_summable_norm hu hv).congr_fun fun n ↦
    (sum_range_egf_mul_eq_qBinomConv hq u v t n).symm

/-- Analytic $q$-exponential generating function (`HasSum` form) for $q$-Appell polynomials over a
complete normed field `𝕜`: if $\lVert q \rVert < 1$, $\lVert (1 - q) (x t) \rVert < 1$, and
$\sum_{n = 0}^\infty \lVert a_n t^n / [n]_q! \rVert < \infty$, then
$\sum_{n = 0}^\infty A_{n, q}(x) \frac{t^n}{[n]_q!} = A_q(t) e_q(x t)$. -/
theorem hasSum_qAppellSeq_egf {q x t : 𝕜} {a : ℕ → 𝕜} (hq : ‖q‖ < 1)
    (hxt : ‖(1 - q) * (x * t)‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a n * t ^ n / QAnalogue.qFactorial q n‖) :
    HasSum
      (fun n : ℕ ↦ (Polynomial.qAppellSeq q a n).eval x * t ^ n / QAnalogue.qFactorial q n)
      ((∑' n : ℕ, a n * t ^ n / QAnalogue.qFactorial q n) * qExp q (x * t)) := by
  have hexp : Summable fun n : ℕ ↦ ‖x ^ n * t ^ n / QAnalogue.qFactorial q n‖ :=
    (summable_norm_qExp_term hq hxt).congr fun n ↦ by rw [mul_pow]
  have hsum := hasSum_qBinomConv_egf hq ha hexp
  have hrhs : (∑' n : ℕ, x ^ n * t ^ n / QAnalogue.qFactorial q n) = qExp q (x * t) := by
    rw [qExp_def]
    exact tsum_congr fun n ↦ by rw [mul_pow]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [Polynomial.eval_qAppellSeq, Polynomial.qBinomConv_def]

/-- Analytic $q$-exponential generating function (`tsum` form) for $q$-Appell polynomials over a
complete normed field `𝕜`. -/
theorem tsum_qAppellSeq_egf {q x t : 𝕜} {a : ℕ → 𝕜} (hq : ‖q‖ < 1)
    (hxt : ‖(1 - q) * (x * t)‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a n * t ^ n / QAnalogue.qFactorial q n‖) :
    (∑' n : ℕ, (Polynomial.qAppellSeq q a n).eval x * t ^ n / QAnalogue.qFactorial q n) =
      (∑' n : ℕ, a n * t ^ n / QAnalogue.qFactorial q n) * qExp q (x * t) :=
  (hasSum_qAppellSeq_egf hq hxt ha).tsum_eq

/-- Analytic $q$-exponential generating function (`HasSum` form) for 2-iterated $q$-Appell
polynomials over a complete normed field `𝕜`: if $\lVert q \rVert < 1$,
$\lVert (1 - q) (x t) \rVert < 1$, and both coefficient series converge absolutely at $t$, then
$\sum_{n = 0}^\infty A_{n, q}^{[2]}(x) \frac{t^n}{[n]_q!} = A_q^I(t) A_q^{II}(t) e_q(x t)$. -/
theorem hasSum_iteratedQAppellSeq_egf {q x t : 𝕜} {a b : ℕ → 𝕜} (hq : ‖q‖ < 1)
    (hxt : ‖(1 - q) * (x * t)‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a n * t ^ n / QAnalogue.qFactorial q n‖)
    (hb : Summable fun n : ℕ ↦ ‖b n * t ^ n / QAnalogue.qFactorial q n‖) :
    HasSum
      (fun n : ℕ ↦
        (Polynomial.iteratedQAppellSeq q a b n).eval x * t ^ n / QAnalogue.qFactorial q n)
      ((∑' n : ℕ, a n * t ^ n / QAnalogue.qFactorial q n) *
        (∑' n : ℕ, b n * t ^ n / QAnalogue.qFactorial q n) * qExp q (x * t)) := by
  have hab_norm := summable_norm_qBinomConv_egf hq ha hb
  have hab_tsum := (hasSum_qBinomConv_egf hq ha hb).tsum_eq
  have hmain := hasSum_qAppellSeq_egf hq hxt hab_norm
  rw [hab_tsum] at hmain
  exact hmain.congr_fun fun n ↦ by rw [← Polynomial.iteratedQAppellSeq_eq_qAppellSeq]

/-- Analytic $q$-exponential generating function (`tsum` form) for 2-iterated $q$-Appell
polynomials over a complete normed field `𝕜`. -/
theorem tsum_iteratedQAppellSeq_egf {q x t : 𝕜} {a b : ℕ → 𝕜} (hq : ‖q‖ < 1)
    (hxt : ‖(1 - q) * (x * t)‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a n * t ^ n / QAnalogue.qFactorial q n‖)
    (hb : Summable fun n : ℕ ↦ ‖b n * t ^ n / QAnalogue.qFactorial q n‖) :
    (∑' n : ℕ,
        (Polynomial.iteratedQAppellSeq q a b n).eval x * t ^ n / QAnalogue.qFactorial q n) =
      (∑' n : ℕ, a n * t ^ n / QAnalogue.qFactorial q n) *
        (∑' n : ℕ, b n * t ^ n / QAnalogue.qFactorial q n) * qExp q (x * t) :=
  (hasSum_iteratedQAppellSeq_egf hq hxt ha hb).tsum_eq

end QExpConvergence

section QExpReal

/-- Real specialization of Euler's $q$-exponential summation: for $0 < q < 1$ and
$|(1 - q) x| < 1$ in `ℝ`,
$\sum_{n = 0}^\infty \frac{x^n}{[n]_q!} = \frac{1}{((1 - q) x; q)_\infty}$. -/
theorem hasSum_qExp_real {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |(1 - q) * x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n / QAnalogue.qFactorial q n)
      (1 / TauCeti.qPochhammerInf ((1 - q) * x) q) := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hx' : ‖(1 - q) * x‖ < 1 := by rwa [Real.norm_eq_abs]
  exact hasSum_qExp hq hx'

/-- Real $0 < q < 1$ specialization of the analytic generating function for 2-iterated $q$-Appell
polynomials: when $0 < q < 1$, $|(1 - q) (x t)| < 1$, and both coefficient series converge
absolutely at $t$,
$\sum_{n = 0}^\infty A_{n, q}^{[2]}(x) \frac{t^n}{[n]_q!} = A_q^I(t) A_q^{II}(t) e_q(x t)$. -/
theorem hasSum_iteratedQAppellSeq_egf_real {q x t : ℝ} {a b : ℕ → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hxt : |(1 - q) * (x * t)| < 1)
    (ha : Summable fun n : ℕ ↦ |a n * t ^ n / QAnalogue.qFactorial q n|)
    (hb : Summable fun n : ℕ ↦ |b n * t ^ n / QAnalogue.qFactorial q n|) :
    HasSum
      (fun n : ℕ ↦
        (Polynomial.iteratedQAppellSeq q a b n).eval x * t ^ n / QAnalogue.qFactorial q n)
      ((∑' n : ℕ, a n * t ^ n / QAnalogue.qFactorial q n) *
        (∑' n : ℕ, b n * t ^ n / QAnalogue.qFactorial q n) * qExp q (x * t)) := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hxt' : ‖(1 - q) * (x * t)‖ < 1 := by rwa [Real.norm_eq_abs]
  have ha' : Summable fun n : ℕ ↦ ‖a n * t ^ n / QAnalogue.qFactorial q n‖ := by
    simpa only [Real.norm_eq_abs] using ha
  have hb' : Summable fun n : ℕ ↦ ‖b n * t ^ n / QAnalogue.qFactorial q n‖ := by
    simpa only [Real.norm_eq_abs] using hb
  exact hasSum_iteratedQAppellSeq_egf hq hxt' ha' hb'

/-- Concrete intended-domain witness for `hasSum_iteratedQAppellSeq_egf_real` at $q = 1 / 2$,
$x = 1$, $t = 1$, and $a_n = b_n = \delta_{n, 0}$, confirming joint consistency of the analytic
generating-function hypotheses with a nonzero sum. -/
theorem hasSum_iteratedQAppellSeq_egf_witness :
    HasSum
      (fun n : ℕ ↦
        (Polynomial.iteratedQAppellSeq (1 / 2 : ℝ) (Polynomial.qDeltaSeq ℝ)
            (Polynomial.qDeltaSeq ℝ) n).eval 1 * (1 : ℝ) ^ n /
          QAnalogue.qFactorial (1 / 2 : ℝ) n)
      (1 / TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2 : ℝ)) ∧
      (1 / TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2 : ℝ)) ≠ 0 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hxt : |(1 - (1 / 2 : ℝ)) * ((1 : ℝ) * 1)| < 1 := by norm_num
  have hdelta : Summable fun n : ℕ ↦
      |Polynomial.qDeltaSeq ℝ n * (1 : ℝ) ^ n / QAnalogue.qFactorial (1 / 2 : ℝ) n| := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp
  have hsum := hasSum_iteratedQAppellSeq_egf_real hq0 hq1 hxt hdelta hdelta
  have htsum_delta :
      (∑' n : ℕ, Polynomial.qDeltaSeq ℝ n * (1 : ℝ) ^ n /
        QAnalogue.qFactorial (1 / 2 : ℝ) n) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp
  have hqexp : qExp (1 / 2 : ℝ) 1 =
      1 / TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have h := qExp_eq_inv_qPochhammerInf (q := (1 / 2 : ℝ)) (x := 1)
      (by norm_num) (by norm_num)
    rwa [show (1 - (1 / 2 : ℝ)) * 1 = 1 / 2 by norm_num] at h
  rw [htsum_delta, one_mul, one_mul, hqexp] at hsum
  have hne : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2 : ℝ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)
  exact ⟨hsum, one_div_ne_zero hne⟩

end QExpReal

/-! ### Polynomial $q$-Taylor expansion and infinite $D_q$-operator series -/

section QTaylorAndOperatorSeries

private lemma iterate_polyQDeriv_eq_zero_of_coeff_eq_zero {R : Type*} [Semiring R] (q : R)
    (n : ℕ) {g : R[X]} (hg : ∀ j ≥ n, g.coeff j = 0) :
    (QAnalogue.polyQDeriv q)^[n] g = 0 := by
  induction n generalizing g with
  | zero =>
    ext k
    simpa using hg k (Nat.zero_le k)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih fun j hj ↦ ?_
    rw [QAnalogue.coeff_polyQDeriv, hg (j + 1) (Nat.succ_le_succ hj), zero_mul]

private lemma iterate_polyQDeriv_sum_smul {R : Type*} [Semiring R] (q : R) (n : ℕ) {ι : Type*}
    (s : Finset ι) (c : ι → R) (g : ι → R[X]) :
    (QAnalogue.polyQDeriv q)^[n] (∑ i ∈ s, c i • g i) =
      ∑ i ∈ s, c i • (QAnalogue.polyQDeriv q)^[n] (g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, Function.iterate_succ_apply']

section AnalyticQDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Iterated analytic bridge between Jackson's $q$-derivative `QCalculus.qDeriv` and the algebraic
polynomial $q$-derivative `QAnalogue.polyQDeriv`: for $q \ne 1$ in a nontrivially normed field `𝕜`,
`(QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) x = ((QAnalogue.polyQDeriv q)^[n] f).eval x`. -/
theorem iterate_qDeriv_eval_eq_eval_polyQDeriv {q : 𝕜} (hq1 : q ≠ 1) (n : ℕ) (f : 𝕜[X])
    (x : 𝕜) :
    (QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) x =
      ((QAnalogue.polyQDeriv q)^[n] f).eval x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hfun : (QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) =
        fun w ↦ ((QAnalogue.polyQDeriv q)^[n] f).eval w := _root_.funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfun,
      qDeriv_eval_eq_eval_polyQDeriv hq1]

/-- Polynomial $q$-Taylor expansion around $a$ in twisted $q$-falling factorials $(z - a)_{q, n}$:
for $f \in \mathbb{K}[X]$ over a nontrivially normed field `𝕜`, $q \ne 1$, and $(q; q)_n \ne 0$
for all $n \le \deg f$,
$f(z) = \sum_{n = 0}^{\deg f} \frac{(1 - q)^n}{(q; q)_n} (D_q^n f)(a) (z - a)_{q, n}$. -/
theorem eval_eq_sum_qDeriv_qFallingFactorial (f : 𝕜[X]) {q : 𝕜} (hq1 : q ≠ 1)
    (hqf : ∀ n ≤ f.natDegree, TauCeti.qPochhammer q q n ≠ 0) (a z : 𝕜) :
    f.eval z =
      ∑ n ∈ Finset.range (f.natDegree + 1),
        ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
          ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) *
          QAnalogue.qFallingFactorial q z a n := by
  set N := f.natDegree
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hfac_ne : ∀ n ≤ N, QAnalogue.qFactorial q n ≠ 0 := fun n hn h0 ↦
    hqf n hn (by rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, h0, mul_zero])
  have hdiv_poch : ∀ n ≤ N,
      (1 - q) ^ n / TauCeti.qPochhammer q q n = 1 / QAnalogue.qFactorial q n := fun n _ ↦ by
    rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
    simpa only [mul_one] using
      mul_div_mul_left (1 : 𝕜) (QAnalogue.qFactorial q n) (pow_ne_zero n h1q)
  have hstep : ∀ n ∈ Finset.range (N + 1),
      ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
          ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) *
          QAnalogue.qFallingFactorial q z a n =
        (1 / QAnalogue.qFactorial q n) *
          (((QAnalogue.polyQDeriv q)^[n] f).eval a) *
          QAnalogue.qFallingFactorial q z a n := fun n hn ↦ by
    rw [hdiv_poch n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)),
      iterate_qDeriv_eval_eq_eval_polyQDeriv hq1]
  rw [Finset.sum_congr rfl hstep]
  have hmonom : ∀ m ≤ N,
      z ^ m =
        ∑ n ∈ Finset.range (N + 1),
          (1 / QAnalogue.qFactorial q n) *
            (((QAnalogue.polyQDeriv q)^[n] ((X : 𝕜[X]) ^ m)).eval a) *
            QAnalogue.qFallingFactorial q z a n := by
    intro m hmN
    have htrunc :
        (∑ n ∈ Finset.range (N + 1),
            (1 / QAnalogue.qFactorial q n) *
              (((QAnalogue.polyQDeriv q)^[n] ((X : 𝕜[X]) ^ m)).eval a) *
              QAnalogue.qFallingFactorial q z a n) =
          ∑ n ∈ Finset.range (m + 1),
            (1 / QAnalogue.qFactorial q n) *
              (((QAnalogue.polyQDeriv q)^[n] ((X : 𝕜[X]) ^ m)).eval a) *
              QAnalogue.qFallingFactorial q z a n := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmN)) fun n hn hnm ↦ ?_
      have hgt : m < n := by
        simp only [Finset.mem_range] at hn hnm
        omega
      have hzero : (QAnalogue.polyQDeriv q)^[n] ((X : 𝕜[X]) ^ m) = 0 :=
        iterate_polyQDeriv_eq_zero_of_coeff_eq_zero q n fun j hj ↦ by
          rw [coeff_X_pow, ite_eq_right (by omega)]
      rw [hzero, eval_zero, mul_zero, zero_mul]
    rw [htrunc, QAnalogue.pow_eq_sum_qFallingFactorial q z a m]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    congr 1
    have hiter := qFactorial_mul_iterate_polyQDeriv_qAppellSeq q (qDeltaSeq 𝕜) hnm
    rw [qAppellSeq_qDeltaSeq, qAppellSeq_qDeltaSeq] at hiter
    have heval := congrArg (fun p : 𝕜[X] ↦ p.eval a) hiter
    simp only [eval_mul, eval_C, eval_pow, eval_X] at heval
    have hfn : QAnalogue.qFactorial q n ≠ 0 := hfac_ne n (hnm.trans hmN)
    have hfm_sub : QAnalogue.qFactorial q (m - n) ≠ 0 :=
      hfac_ne (m - n) ((Nat.sub_le m n).trans hmN)
    have hqb := QAnalogue.qBinom_mul_qFactorial q hnm
    apply mul_right_cancel₀ (mul_ne_zero hfn hfm_sub)
    calc
      QAnalogue.qBinom q m n * a ^ (m - n) *
          (QAnalogue.qFactorial q n * QAnalogue.qFactorial q (m - n))
          = (QAnalogue.qBinom q m n *
              (QAnalogue.qFactorial q n * QAnalogue.qFactorial q (m - n))) *
              a ^ (m - n) := by ring
      _ = QAnalogue.qFactorial q m * a ^ (m - n) := by rw [hqb]
      _ = QAnalogue.qFactorial q (m - n) * (((QAnalogue.polyQDeriv q)^[n] (X ^ m)).eval a) :=
            heval.symm
      _ = 1 / QAnalogue.qFactorial q n * (((QAnalogue.polyQDeriv q)^[n] (X ^ m)).eval a) *
            (QAnalogue.qFactorial q n * QAnalogue.qFactorial q (m - n)) := by
          field_simp [hfn]
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_finsetSum]
  have hrhs :
      (∑ n ∈ Finset.range (N + 1),
          (1 / QAnalogue.qFactorial q n) * (((QAnalogue.polyQDeriv q)^[n] f).eval a) *
            QAnalogue.qFallingFactorial q z a n) =
        ∑ m ∈ Finset.range (N + 1),
          f.coeff m *
            ∑ n ∈ Finset.range (N + 1),
              (1 / QAnalogue.qFactorial q n) *
                (((QAnalogue.polyQDeriv q)^[n] ((X : 𝕜[X]) ^ m)).eval a) *
                QAnalogue.qFallingFactorial q z a n := by
    have hf_eq : f = ∑ m ∈ Finset.range (N + 1), f.coeff m • (X : 𝕜[X]) ^ m := by
      simpa only [smul_eq_C_mul] using f.as_sum_range_C_mul_X_pow
    conv_lhs =>
      arg 2; ext n
      rw [hf_eq, iterate_polyQDeriv_sum_smul, Polynomial.eval_finsetSum]
    simp_rw [smul_eq_C_mul, eval_mul, eval_C, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, hmonom m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

/-- Polynomial $q$-Taylor expansion around $a$ for $\lVert q \rVert < 1$ in any nontrivially normed
field `𝕜`. -/
theorem eval_eq_sum_qDeriv_qFallingFactorial_of_norm_lt_one (f : 𝕜[X]) {q : 𝕜} (hq : ‖q‖ < 1)
    (a z : 𝕜) :
    f.eval z =
      ∑ n ∈ Finset.range (f.natDegree + 1),
        ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
          ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) *
          QAnalogue.qFallingFactorial q z a n :=
  eval_eq_sum_qDeriv_qFallingFactorial f (fun h ↦ by simp [h] at hq)
    (fun n _ ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n) a z

/-- Infinite polynomial $q$-Taylor expansion (`HasSum` form) around $a$ in twisted $q$-falling
factorials $(z - a)_{q, n}$: for $f \in \mathbb{K}[X]$ over a nontrivially normed field `𝕜`,
$q \ne 1$, and $(q; q)_n \ne 0$ for all $n \le \deg f$,
$\sum_{n = 0}^\infty \frac{(1 - q)^n}{(q; q)_n} (D_q^n f)(a) (z - a)_{q, n} = f(z)$. -/
theorem hasSum_qDeriv_qFallingFactorial (f : 𝕜[X]) {q : 𝕜} (hq1 : q ≠ 1)
    (hqf : ∀ n ≤ f.natDegree, TauCeti.qPochhammer q q n ≠ 0) (a z : 𝕜) :
    HasSum (fun n : ℕ ↦ ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
        ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) * QAnalogue.qFallingFactorial q z a n)
      (f.eval z) := by
  rw [eval_eq_sum_qDeriv_qFallingFactorial f hq1 hqf a z]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  have hgt : f.natDegree < n := by rw [Finset.mem_range] at hn; omega
  rw [iterate_qDeriv_eval_eq_eval_polyQDeriv hq1]
  have hzero : (QAnalogue.polyQDeriv q)^[n] f = 0 :=
    iterate_polyQDeriv_eq_zero_of_coeff_eq_zero q n fun j hj ↦
      f.coeff_eq_zero_of_natDegree_lt (hgt.trans_le hj)
  rw [hzero, eval_zero, mul_zero, zero_mul]

/-- Infinite polynomial $q$-Taylor expansion (`tsum` form) around $a$ in twisted $q$-falling
factorials $(z - a)_{q, n}$: for $f \in \mathbb{K}[X]$ over a nontrivially normed field `𝕜`,
$q \ne 1$, and $(q; q)_n \ne 0$ for all $n \le \deg f$,
$\sum_{n = 0}^\infty \frac{(1 - q)^n}{(q; q)_n} (D_q^n f)(a) (z - a)_{q, n} = f(z)$. -/
theorem tsum_qDeriv_qFallingFactorial (f : 𝕜[X]) {q : 𝕜} (hq1 : q ≠ 1)
    (hqf : ∀ n ≤ f.natDegree, TauCeti.qPochhammer q q n ≠ 0) (a z : 𝕜) :
    (∑' n : ℕ, ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
        ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) * QAnalogue.qFallingFactorial q z a n) =
      f.eval z :=
  (hasSum_qDeriv_qFallingFactorial f hq1 hqf a z).tsum_eq

/-- Infinite polynomial $q$-Taylor expansion (`HasSum` form) around $a$ for $\lVert q \rVert < 1$
in any nontrivially normed field `𝕜`. -/
theorem hasSum_qDeriv_qFallingFactorial_of_norm_lt_one (f : 𝕜[X]) {q : 𝕜} (hq : ‖q‖ < 1)
    (a z : 𝕜) :
    HasSum (fun n : ℕ ↦ ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
        ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) * QAnalogue.qFallingFactorial q z a n)
      (f.eval z) :=
  hasSum_qDeriv_qFallingFactorial f (fun h ↦ by simp [h] at hq)
    (fun n _ ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n) a z

/-- Infinite polynomial $q$-Taylor expansion (`tsum` form) around $a$ for $\lVert q \rVert < 1$ in
any nontrivially normed field `𝕜`. -/
theorem tsum_qDeriv_qFallingFactorial_of_norm_lt_one (f : 𝕜[X]) {q : 𝕜} (hq : ‖q‖ < 1)
    (a z : 𝕜) :
    (∑' n : ℕ, ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
        ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) * QAnalogue.qFallingFactorial q z a n) =
      f.eval z :=
  (hasSum_qDeriv_qFallingFactorial_of_norm_lt_one f hq a z).tsum_eq

/-- Infinite Jackson $q$-derivative operator series (`HasSum` form) carrying $A_{n, q}^{II}(x)$ to
the 2-iterated $q$-Appell polynomial $A_{n, q}^{[2]}(x)$: for $q \ne 1$ and $[k]_q! \ne 0$
($k \le n$) in a nontrivially normed field `𝕜`,
$\sum_{k = 0}^\infty \frac{a_k}{[k]_q!} D_q^k(A_{n, q}^{II})(x) = A_{n, q}^{[2]}(x)$. -/
theorem hasSum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq {q : 𝕜} (hq1 : q ≠ 1) (a b : ℕ → 𝕜)
    {n : ℕ} (hqf : ∀ k ≤ n, QAnalogue.qFactorial q k ≠ 0) (x : 𝕜) :
    HasSum
      (fun k : ℕ ↦ (a k / QAnalogue.qFactorial q k) *
        ((QCalculus.qDeriv q)^[k] (fun y ↦ (qAppellSeq q b n).eval y) x))
      ((iteratedQAppellSeq q a b n).eval x) := by
  have heq :
      (iteratedQAppellSeq q a b n).eval x =
        ∑ k ∈ Finset.range (n + 1),
          (a k / QAnalogue.qFactorial q k) *
            ((QCalculus.qDeriv q)^[k] (fun y ↦ (qAppellSeq q b n).eval y) x) := by
    rw [iteratedQAppellSeq_eq_sum_polyQDeriv q a b hqf, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_mul, eval_C, ← iterate_qDeriv_eval_eq_eval_polyQDeriv hq1]
  rw [heq]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hnk : n < k := by
    rw [Finset.mem_range] at hk
    omega
  rw [iterate_qDeriv_eval_eq_eval_polyQDeriv hq1]
  have hzero : (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q b n) = 0 :=
    iterate_polyQDeriv_eq_zero_of_coeff_eq_zero q k fun j hj ↦ by
      rw [coeff_qAppellSeq, ite_eq_right (by omega)]
  rw [hzero, eval_zero, mul_zero]

/-- Infinite Jackson $q$-derivative operator series (`tsum` form) carrying $A_{n, q}^{II}(x)$ to
$A_{n, q}^{[2]}(x)$ in a nontrivially normed field `𝕜`. -/
theorem tsum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq {q : 𝕜} (hq1 : q ≠ 1) (a b : ℕ → 𝕜)
    {n : ℕ} (hqf : ∀ k ≤ n, QAnalogue.qFactorial q k ≠ 0) (x : 𝕜) :
    (∑' k : ℕ, (a k / QAnalogue.qFactorial q k) *
        ((QCalculus.qDeriv q)^[k] (fun y ↦ (qAppellSeq q b n).eval y) x)) =
      (iteratedQAppellSeq q a b n).eval x :=
  (hasSum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq hq1 a b hqf x).tsum_eq

/-- Infinite Jackson $q$-derivative operator series (`HasSum` form) representing a $q$-Appell
polynomial via action on $x^n$: for $q \ne 1$ and $[k]_q! \ne 0$ ($k \le n$) in a nontrivially
normed field `𝕜`,
$\sum_{k = 0}^\infty \frac{a_k}{[k]_q!} D_q^k(y \mapsto y^n)(x) = A_{n, q}(x)$. -/
theorem hasSum_qDeriv_pow_eq_eval_qAppellSeq {q : 𝕜} (hq1 : q ≠ 1) (a : ℕ → 𝕜) {n : ℕ}
    (hqf : ∀ k ≤ n, QAnalogue.qFactorial q k ≠ 0) (x : 𝕜) :
    HasSum
      (fun k : ℕ ↦ (a k / QAnalogue.qFactorial q k) *
        ((QCalculus.qDeriv q)^[k] (fun y : 𝕜 ↦ y ^ n) x))
      ((qAppellSeq q a n).eval x) := by
  have h := hasSum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq hq1 a (qDeltaSeq 𝕜) hqf x
  rw [iteratedQAppellSeq_eq_qAppellSeq, qBinomConv_qDeltaSeq_right] at h
  exact h.congr_fun fun k ↦ by simp only [qAppellSeq_qDeltaSeq, eval_pow, eval_X]

/-- Infinite Jackson $q$-derivative operator series (`tsum` form) representing a $q$-Appell
polynomial via action on $x^n$ in a nontrivially normed field `𝕜`. -/
theorem tsum_qDeriv_pow_eq_eval_qAppellSeq {q : 𝕜} (hq1 : q ≠ 1) (a : ℕ → 𝕜) {n : ℕ}
    (hqf : ∀ k ≤ n, QAnalogue.qFactorial q k ≠ 0) (x : 𝕜) :
    (∑' k : ℕ, (a k / QAnalogue.qFactorial q k) *
        ((QCalculus.qDeriv q)^[k] (fun y : 𝕜 ↦ y ^ n) x)) =
      (qAppellSeq q a n).eval x :=
  (hasSum_qDeriv_pow_eq_eval_qAppellSeq hq1 a hqf x).tsum_eq

end AnalyticQDeriv

/-- Real $0 < q < 1$ specialization (`HasSum` form) of the infinite polynomial $q$-Taylor
expansion $\sum_{n = 0}^\infty \frac{(1 - q)^n}{(q; q)_n} (D_q^n f)(a) (z - a)_{q, n} = f(z)$. -/
theorem hasSum_qDeriv_qFallingFactorial_real (f : ℝ[X]) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a z : ℝ) :
    HasSum (fun n : ℕ ↦ ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
        ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) * QAnalogue.qFallingFactorial q z a n)
      (f.eval z) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  exact hasSum_qDeriv_qFallingFactorial_of_norm_lt_one f hq a z

/-- Real $0 < q < 1$ specialization (`tsum` form) of the infinite polynomial $q$-Taylor
expansion $\sum_{n = 0}^\infty \frac{(1 - q)^n}{(q; q)_n} (D_q^n f)(a) (z - a)_{q, n} = f(z)$. -/
theorem tsum_qDeriv_qFallingFactorial_real (f : ℝ[X]) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a z : ℝ) :
    (∑' n : ℕ, ((1 - q) ^ n / TauCeti.qPochhammer q q n) *
        ((QCalculus.qDeriv q)^[n] (fun w ↦ f.eval w) a) * QAnalogue.qFallingFactorial q z a n) =
      f.eval z :=
  (hasSum_qDeriv_qFallingFactorial_real f hq0 hq1 a z).tsum_eq

/-- Real $0 < q < 1$ specialization (`HasSum` form) of the Jackson $q$-derivative operator
representation $\sum_{k = 0}^\infty \frac{a_k}{[k]_q!} D_q^k(y \mapsto y^n)(x) = A_{n, q}(x)$. -/
theorem hasSum_qDeriv_pow_eq_eval_qAppellSeq_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦ (a k / QAnalogue.qFactorial q k) *
        ((QCalculus.qDeriv q)^[k] (fun y : ℝ ↦ y ^ n) x))
      ((qAppellSeq q a n).eval x) :=
  hasSum_qDeriv_pow_eq_eval_qAppellSeq hq1.ne a
    (fun k _ ↦ (QCalculus.qFactorial_pos hq0.le k).ne') x

/-- Real $0 < q < 1$ specialization (`tsum` form) of the Jackson $q$-derivative operator
representation $\sum_{k = 0}^\infty \frac{a_k}{[k]_q!} D_q^k(y \mapsto y^n)(x) = A_{n, q}(x)$. -/
theorem tsum_qDeriv_pow_eq_eval_qAppellSeq_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (∑' k : ℕ, (a k / QAnalogue.qFactorial q k) *
        ((QCalculus.qDeriv q)^[k] (fun y : ℝ ↦ y ^ n) x)) =
      (qAppellSeq q a n).eval x :=
  (hasSum_qDeriv_pow_eq_eval_qAppellSeq_real hq0 hq1 a n x).tsum_eq

end QTaylorAndOperatorSeries

/-! ### 2-iterated $q$-Appell numbers and structural polynomial properties -/

section IteratedQAppellNumbersAndProperties

section CommRing

variable {R : Type*} [CommRing R]

/-- The 2-iterated $q$-Appell number $A_{n, q}^{[2]} := A_{n, q}^{[2]}(0)$ associated to two
coefficient sequences `a, b : ℕ → R` over a commutative ring `R`. -/
noncomputable def iteratedQAppellNum (q : R) (a b : ℕ → R) (n : ℕ) : R :=
  (iteratedQAppellSeq q a b n).eval 0

theorem iteratedQAppellNum_def (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellNum q a b n = (iteratedQAppellSeq q a b n).eval 0 := rfl

@[simp, grind =]
theorem iteratedQAppellNum_eq_qBinomConv (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellNum q a b n = qBinomConv q a b n := by
  rw [iteratedQAppellNum_def, eval_zero_iteratedQAppellSeq]

/-- Series expansion $A_{n, q}^{[2]} = \sum_{k = 0}^n \binom{n}{k}_q a_k b_{n - k}$ of the
2-iterated $q$-Appell numbers. -/
theorem iteratedQAppellNum_eq_sum (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellNum q a b n =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * b (n - k) := by
  rw [iteratedQAppellNum_eq_qBinomConv, qBinomConv_def]

/-- Commutativity $A_{n, q}^{[2]}(a, b) = A_{n, q}^{[2]}(b, a)$ of 2-iterated $q$-Appell numbers
under swapping the two generating sequences. -/
theorem iteratedQAppellNum_comm (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellNum q a b n = iteratedQAppellNum q b a n := by
  rw [iteratedQAppellNum_eq_qBinomConv, iteratedQAppellNum_eq_qBinomConv, qBinomConv_comm]

/-- Monicity of the 2-iterated $q$-Appell polynomial `iteratedQAppellSeq q a b n` whenever
`a 0 = 1` and `b 0 = 1`. -/
theorem monic_iteratedQAppellSeq (q : R) {a b : ℕ → R} (ha0 : a 0 = 1) (hb0 : b 0 = 1) (n : ℕ) :
    (iteratedQAppellSeq q a b n).Monic := by
  rw [iteratedQAppellSeq_eq_qAppellSeq]
  exact monic_qAppellSeq q (by rw [qBinomConv_zero, ha0, hb0, one_mul]) n

/-- Exact natural degree `n` of `iteratedQAppellSeq q a b n` over a nontrivial commutative ring `R`
whenever `a 0 = 1` and `b 0 = 1`. -/
theorem natDegree_iteratedQAppellSeq [Nontrivial R] (q : R) {a b : ℕ → R} (ha0 : a 0 = 1)
    (hb0 : b 0 = 1) (n : ℕ) :
    (iteratedQAppellSeq q a b n).natDegree = n := by
  rw [iteratedQAppellSeq_eq_qAppellSeq]
  exact natDegree_qAppellSeq_of_eq_one q (by rw [qBinomConv_zero, ha0, hb0, one_mul]) n

/-- Self-iterated inversion identity $A_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q \beta_{n - k, q}
A_{k, q}^{[2]}(x)$ over any commutative ring `R` when `qBinomConv q a beta = qDeltaSeq R`. -/
theorem qAppellSeq_eq_sum_iteratedQAppellSeq_self (q : R) (a beta : ℕ → R)
    (hrec : qBinomConv q a beta = qDeltaSeq R) (n : ℕ) :
    qAppellSeq q a n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a a k :=
  qAppellSeq_eq_sum_iteratedQAppellSeq q a a beta hrec n

end CommRing

/-- Analytic Jackson $q$-Appell differential equation $D_q(A_{n + 1, q}^{[2]})(x) = [n + 1]_q
A_{n, q}^{[2]}(x)$ for 2-iterated $q$-Appell polynomials over a nontrivially normed field `𝕜` with
$q \ne 1$. -/
theorem qDeriv_eval_iteratedQAppellSeq_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 1) (a b : ℕ → 𝕜) (n : ℕ) (x : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ (iteratedQAppellSeq q a b (n + 1)).eval t) x =
      QAnalogue.qInt q (n + 1) * (iteratedQAppellSeq q a b n).eval x := by
  have hfun : (fun t ↦ (iteratedQAppellSeq q a b (n + 1)).eval t) =
      fun t ↦ (qAppellSeq q (qBinomConv q a b) (n + 1)).eval t :=
    _root_.funext fun t ↦ by rw [iteratedQAppellSeq_eq_qAppellSeq]
  rw [hfun, iteratedQAppellSeq_eq_qAppellSeq, qDeriv_eval_qAppellSeq_succ hq]

end IteratedQAppellNumbersAndProperties

/-! ### Field-divided operational recurrences -/

section FieldOperationalRecurrences

variable {K : Type*} [Field K]

/-- Field-divided operational recurrence for $q$-Appell polynomials: over a field `K`, if
`beta 0 ≠ 0` and `qBinomConv q a beta = qDeltaSeq K`, then
$A_{n, q}(x) = \frac{1}{\beta_0}\big(x^n - \sum_{k = 0}^{n - 1} \binom{n}{k}_q \beta_{n - k}
A_{k, q}(x)\big)$. -/
theorem qAppellSeq_eq_inv_mul_X_pow_sub (q : K) (a beta : ℕ → K) (hbeta0 : beta 0 ≠ 0)
    (hrec : qBinomConv q a beta = qDeltaSeq K) (n : ℕ) :
    qAppellSeq q a n =
      C (1 / beta 0) *
        (X ^ n -
          ∑ k ∈ Finset.range n, C (QAnalogue.qBinom q n k * beta (n - k)) * qAppellSeq q a k) := by
  have h := mul_qAppellSeq_eq_X_pow_sub q a beta hrec n
  apply (isUnit_C.mpr hbeta0.isUnit).mul_left_cancel
  rw [h, ← mul_assoc, ← C_mul, mul_one_div_cancel hbeta0, map_one, one_mul]

/-- Field-divided operational recurrence for 2-iterated $q$-Appell polynomials: over a field `K`,
if `beta 0 ≠ 0` and `qBinomConv q a beta = qDeltaSeq K`, then
$A_{n, q}^{[2]}(x) = \frac{1}{\beta_0}\big(A_{n, q}^{II}(x) - \sum_{k = 0}^{n - 1} \binom{n}{k}_q
\beta_{n - k} A_{k, q}^{[2]}(x)\big)$. -/
theorem iteratedQAppellSeq_eq_inv_mul_qAppellSeq_sub (q : K) (a b beta : ℕ → K)
    (hbeta0 : beta 0 ≠ 0) (hrec : qBinomConv q a beta = qDeltaSeq K) (n : ℕ) :
    iteratedQAppellSeq q a b n =
      C (1 / beta 0) *
        (qAppellSeq q b n -
          ∑ k ∈ Finset.range n,
            C (QAnalogue.qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a b k) := by
  have h := mul_iteratedQAppellSeq_eq_sub q a b beta hrec n
  apply (isUnit_C.mpr hbeta0.isUnit).mul_left_cancel
  rw [h, ← mul_assoc, ← C_mul, mul_one_div_cancel hbeta0, map_one, one_mul]

/-- Self-iterated field-divided operational recurrence: over a field `K`, if `beta 0 ≠ 0` and
`qBinomConv q a beta = qDeltaSeq K`, then
$A_{n, q}^{[2]}(x) = \frac{1}{\beta_0}\big(A_{n, q}(x) - \sum_{k = 0}^{n - 1} \binom{n}{k}_q
\beta_{n - k} A_{k, q}^{[2]}(x)\big)$ for `b = a`. -/
theorem iteratedQAppellSeq_self_eq_inv_mul_sub (q : K) (a beta : ℕ → K)
    (hbeta0 : beta 0 ≠ 0) (hrec : qBinomConv q a beta = qDeltaSeq K) (n : ℕ) :
    iteratedQAppellSeq q a a n =
      C (1 / beta 0) *
        (qAppellSeq q a n -
          ∑ k ∈ Finset.range n,
            C (QAnalogue.qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a a k) :=
  iteratedQAppellSeq_eq_inv_mul_qAppellSeq_sub q a a beta hbeta0 hrec n

end FieldOperationalRecurrences

/-! ### Real and non-real complex zeros count identities -/

section RealAndComplexZeros

/-- For every nonzero real polynomial $P \in \mathbb{R}[X]$, the number of real roots (`P.roots`,
counted with multiplicity) plus the number of non-real complex roots ($\mathrm{Im}(z) \ne 0$,
counted with multiplicity) equals `P.natDegree`. -/
theorem card_roots_add_card_nonreal_roots_map_complex {P : ℝ[X]} (hP : P ≠ 0) :
    P.roots.card +
        ((P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im ≠ 0)).card =
      P.natDegree := by
  have hlc : (algebraMap ℝ ℂ) P.leadingCoeff ≠ 0 :=
    (RingHom.injective (algebraMap ℝ ℂ)).ne (leadingCoeff_ne_zero.mpr hP)
  have hdeg : (P.map (algebraMap ℝ ℂ)).roots.card = P.natDegree :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_leadingCoeff_ne_zero hlc
  have hpart := Multiset.filter_add_not (fun z : ℂ ↦ z.im = 0) (P.map (algebraMap ℝ ℂ)).roots
  have hcard := congrArg Multiset.card hpart
  rw [Multiset.card_add, hdeg] at hcard
  have hreal_filter :
      (P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.im = 0) =
        P.roots.map (algebraMap ℝ ℂ) := by
    classical
    have hrange : ∀ z : ℂ, z.im = 0 ↔ z ∈ (algebraMap ℝ ℂ).range := fun z ↦ by
      constructor
      · intro hz
        exact ⟨z.re, Complex.ext rfl hz.symm⟩
      · rintro ⟨r, rfl⟩
        exact Complex.ofReal_im r
    rw [Multiset.filter_congr fun z _ ↦ hrange z]
    exact filter_roots_map_range_eq_map_roots (RingHom.injective (algebraMap ℝ ℂ)) P
  rwa [hreal_filter, Multiset.card_map] at hcard

/-- For any real normalized 2-iterated $q$-Appell polynomial sequence (`a 0 = 1`, `b 0 = 1`), the
number of real roots plus the number of non-real complex roots ($\mathrm{Im}(z) \ne 0$), counted
with multiplicity, equals the degree $n$. -/
theorem card_real_add_nonreal_roots_iteratedQAppellSeq (q : ℝ) {a b : ℕ → ℝ} (ha0 : a 0 = 1)
    (hb0 : b 0 = 1) (n : ℕ) :
    (iteratedQAppellSeq q a b n).roots.card +
        (((iteratedQAppellSeq q a b n).map (algebraMap ℝ ℂ)).roots.filter
          (fun z : ℂ ↦ z.im ≠ 0)).card =
      n := by
  have hne : iteratedQAppellSeq q a b n ≠ 0 := (monic_iteratedQAppellSeq q ha0 hb0 n).ne_zero
  rw [card_roots_add_card_nonreal_roots_map_complex hne, natDegree_iteratedQAppellSeq q ha0 hb0 n]

/-- When `iteratedQAppellSeq q a b n` is separable (`a 0 = 1`, `b 0 = 1`), the number of distinct
real zeros plus the number of distinct non-real complex zeros ($\mathrm{Im}(z) \ne 0$) equals
$n$. -/
theorem card_toFinset_real_add_nonreal_roots_iteratedQAppellSeq_of_separable (q : ℝ)
    {a b : ℕ → ℝ} (ha0 : a 0 = 1) (hb0 : b 0 = 1) {n : ℕ}
    (hsep : (iteratedQAppellSeq q a b n).Separable) :
    (iteratedQAppellSeq q a b n).roots.toFinset.card +
        (((iteratedQAppellSeq q a b n).map (algebraMap ℝ ℂ)).roots.filter
          (fun z : ℂ ↦ z.im ≠ 0)).toFinset.card =
      n := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    Multiset.toFinset_card_of_nodup (Multiset.Nodup.filter _ (nodup_roots hsep.map)),
    card_real_add_nonreal_roots_iteratedQAppellSeq q ha0 hb0 n]

/-- Multiplicity sharpness witness at $q = 1 / 2 \in (0, 1)$ and $n = 2$: choosing
`a = b = qDeltaSeq ℝ` (`a 0 = b 0 = 1`) gives `iteratedQAppellSeq (1 / 2) a b 2 = X ^ 2`, which
has `1` distinct real zero and `0` distinct non-real complex zeros, so the distinct-root count
`1 + 0 = 1` is strictly less than $n = 2$ without separability. -/
theorem exists_iteratedQAppellSeq_distinct_roots_lt_degree :
    ∃ (q : ℝ) (a b : ℕ → ℝ),
      0 < q ∧ q < 1 ∧ a 0 = 1 ∧ b 0 = 1 ∧
      iteratedQAppellSeq q a b 2 = X ^ 2 ∧
      (iteratedQAppellSeq q a b 2).roots.toFinset.card = 1 ∧
      (((iteratedQAppellSeq q a b 2).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).toFinset.card = 0 ∧
      (iteratedQAppellSeq q a b 2).roots.toFinset.card +
        (((iteratedQAppellSeq q a b 2).map (algebraMap ℝ ℂ)).roots.filter
          (fun z : ℂ ↦ z.im ≠ 0)).toFinset.card < 2 := by
  refine ⟨1 / 2, qDeltaSeq ℝ, qDeltaSeq ℝ, by norm_num, by norm_num, rfl, rfl, ?_⟩
  have hpoly : iteratedQAppellSeq (1 / 2 : ℝ) (qDeltaSeq ℝ) (qDeltaSeq ℝ) 2 = X ^ 2 := by
    rw [iteratedQAppellSeq_eq_qAppellSeq, qBinomConv_qDeltaSeq_left, qAppellSeq_qDeltaSeq]
  have hreal : (X ^ 2 : ℝ[X]).roots.toFinset.card = 1 := by
    rw [roots_pow, roots_X]
    simp
  have hnonreal :
      (((X ^ 2 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.filter
        (fun z : ℂ ↦ z.im ≠ 0)).toFinset.card = 0 := by
    rw [Polynomial.map_pow, Polynomial.map_X, roots_pow, roots_X]
    simp
  rw [hpoly]
  exact ⟨rfl, hreal, hnonreal, by omega⟩

end RealAndComplexZeros

/-! ### Determinant representation via the recursive $q$-reciprocal sequence -/

section DeterminantFormula

variable {K : Type*} [Field K]

/-- Degree-zero determinant-header formula $A_{0, q}^{[2]}(x) = 1 / \beta_{0, q}$ over a field `K`
for `a 0 ≠ 0`, `b 0 = 1`, and $\beta = \mathrm{qReciprocalSeq}\,q\,a\,(a_0)^{-1}$. -/
theorem iteratedQAppellSeq_zero_eq_inv_qReciprocalSeq (q : K) {a b : ℕ → K} (ha0 : a 0 ≠ 0)
    (hb0 : b 0 = 1) :
    Polynomial.iteratedQAppellSeq q a b 0 =
      Polynomial.C (1 / Polynomial.qReciprocalSeq q a (a 0)⁻¹ 0) := by
  rw [Polynomial.iteratedQAppellSeq_zero, hb0, mul_one, Polynomial.qReciprocalSeq_zero]
  exact congrArg Polynomial.C (eq_one_div_of_mul_eq_one_left (mul_inv_cancel₀ ha0))

/-- Determinant formula for the 2-iterated $q$-Appell polynomials over a field `K` directly in
terms of the recursive reciprocal sequence $\beta = \mathrm{qReciprocalSeq}\,q\,a\,(a_0)^{-1}$ when
`a 0 ≠ 0` and `b 0 = 1`:
$A_{n, q}^{[2]}(x) = \frac{(-1)^n}{\beta_{0, q}^{n + 1}} \det M_n(q, A^{II}(x), \beta)$. -/
theorem iteratedQAppellSeq_eq_qReciprocalSeq_det (q : K) {a b : ℕ → K} (ha0 : a 0 ≠ 0)
    (hb0 : b 0 = 1) (n : ℕ) :
    Polynomial.iteratedQAppellSeq q a b n =
      Polynomial.C ((-1 : K) ^ n / Polynomial.qReciprocalSeq q a (a 0)⁻¹ 0 ^ (n + 1)) *
        (qAppellDetMatrix (Polynomial.C q) (Polynomial.qAppellSeq q b)
          (fun k ↦ Polynomial.C (Polynomial.qReciprocalSeq q a (a 0)⁻¹ k)) n).det := by
  have hbeta0 : Polynomial.qReciprocalSeq q a (a 0)⁻¹ 0 ≠ 0 := by
    rw [Polynomial.qReciprocalSeq_zero]
    exact inv_ne_zero ha0
  have hrec : Polynomial.qBinomConv q a (Polynomial.qReciprocalSeq q a (a 0)⁻¹) =
      Polynomial.qDeltaSeq K :=
    Polynomial.qBinomConv_qReciprocalSeq q (mul_inv_cancel₀ ha0)
  exact iteratedQAppellSeq_eq_div_det q a b (Polynomial.qReciprocalSeq q a (a 0)⁻¹) n hb0 hbeta0
    hrec

end DeterminantFormula

end Papers.arxiv_1606_04265
