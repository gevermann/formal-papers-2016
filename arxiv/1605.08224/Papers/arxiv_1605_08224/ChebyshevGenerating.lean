module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın, "Chebyshev
   polynomial coefficient bounds for a subclass of bi-univalent functions", arXiv:1605.08224v2,
   https://arxiv.org/abs/1605.08224. Original paper copyright (c) 2016-2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Chebyshev Generating Functions and Power Series on the Open Unit Disc

This module formalizes the Chebyshev polynomial identities, rational generating functions,
convergent Maclaurin expansions on `Metric.ball (0 : ℂ) 1`, initial Taylor coefficient formulas,
and Schwarz-map subordination lifting from Section 1 of Şahsene Altınkaya and Sibel Yalçın,
*Chebyshev polynomial coefficient bounds for a subclass of bi-univalent functions*
(`arXiv:1605.08224v2`).

## Main declarations

- **Chebyshev polynomial identities and real derivative**:
  - `Papers.arxiv_1605_08224.chebyshev_U_three`: explicit cubic Chebyshev polynomial of the second
    kind $U_3(X) = 8 X^3 - 4 X$ over any commutative ring.
  - `Papers.arxiv_1605_08224.chebyshev_U_sub_one_eval_eq_sin_arccos_div_sqrt`: inverse-cosine
    radical formula $U_{n - 1}(t) = \sin(n \arccos t) / \sqrt{1 - t^2}$ for $t \in (-1, 1)$ and
    $1 \le n$.
  - `Papers.arxiv_1605_08224.hasDerivAt_chebyshev_T_eval`,
    `Papers.arxiv_1605_08224.deriv_chebyshev_T_eval`: real derivative identity
    $\frac{d}{dt} T_n(t) = n U_{n - 1}(t)$ for all $n \in \mathbb{Z}$ and $t \in \mathbb{R}$.
- **Chebyshev generating functions on `Metric.ball (0 : ℂ) 1`**:
  - `Papers.arxiv_1605_08224.chebyshevGenU`, `Papers.arxiv_1605_08224.chebyshevGenT`: rational
    generating functions $H(z, t) = (1 - 2 t z + z^2)^{-1}$ and $(1 - t z) / (1 - 2 t z + z^2)$.
  - `Papers.arxiv_1605_08224.one_sub_two_mul_cos_add_sq`,
    `Papers.arxiv_1605_08224.one_sub_two_mul_add_sq_ne_zero`,
    `Papers.arxiv_1605_08224.differentiableOn_chebyshevGenU`,
    `Papers.arxiv_1605_08224.differentiableOn_chebyshevGenT`: conjugate exponential factorization,
    nonvanishing, and holomorphy on `Metric.ball (0 : ℂ) 1` for all $t \in [-1, 1]$.
- **Convergent Chebyshev power series and Maclaurin coefficients**:
  - `Papers.arxiv_1605_08224.hasSum_chebyshevGenU`,
    `Papers.arxiv_1605_08224.hasSum_chebyshevGenU_sin_div_sin`,
    `Papers.arxiv_1605_08224.hasSum_chebyshevGenU_sin_div_sin_of_mem_Ioo`,
    `Papers.arxiv_1605_08224.hasSum_chebyshevGenT`: convergent power series expansions of
    `chebyshevGenU` and `chebyshevGenT` on `Metric.ball (0 : ℂ) 1`.
  - `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenT`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_zero`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_one`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_two`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_three`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_cos_one`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_cos_two`: exact Maclaurin coefficients
    at the origin.
  - `Papers.arxiv_1605_08224.hasSum_chebyshevGenU_comp_isSchwarzMap`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_comp_zero`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_comp_one`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_comp_two`: subordinated power series
    and chain-rule Taylor coefficients of $z \mapsto H(\omega(z), t)$ for Schwarz maps $\omega$.
- **Schwarz-map subordination lifting**:
  - `Papers.arxiv_1605_08224.exists_isSchwarzMap_chebyshevGenU_eq`,
    `Papers.arxiv_1605_08224.isSubordinate_inv_one_sub_chebyshevGenU`: explicit holomorphic
    square-root lifting realizing $(1 - \zeta(z))^{-1} = H(\omega(z), t)$ via a Schwarz map
    $\omega$ whenever $t \in (\sqrt{2}/2, 1]$ and $\|\zeta(z)\| \le 1/3$ on
    `Metric.ball (0 : ℂ) 1`.

## Source correspondence

In `__ahsene-Chebyshev-Tamsui.tex` (Section 1, lines 132–248):

- Trigonometric definitions $T_n(\cos\theta) = \cos(n\theta)$ and
  $U_n(\cos\theta) = \sin((n + 1)\theta) / \sin\theta$ (lines 140–151): reused from
  `Polynomial.Chebyshev.T_real_cos`, `Polynomial.Chebyshev.U_real_cos`, and
  `Polynomial.Chebyshev.U_real_cos_eq_div`.
- Subordination via Schwarz maps on the open unit disc (lines 153–168): reused from
  `Complex.IsSchwarzMap` and `Complex.IsSubordinate`, with reciprocal-linear lifting into
  `chebyshevGenU` established in `exists_isSchwarzMap_chebyshevGenU_eq` and
  `isSubordinate_inv_one_sub_chebyshevGenU`.
- Generating function $H(z, t) = 1 / (1 - 2 t z + z^2)$ in Eqs. (2)–(3) (lines 174–188):
  `chebyshevGenU`, `one_sub_two_mul_cos_add_sq`, `one_sub_two_mul_add_sq_ne_zero`,
  `differentiableOn_chebyshevGenU`.
- Trigonometric series and initial trigonometric coefficients (lines 190–204):
  `hasSum_chebyshevGenU_sin_div_sin`, `hasSum_chebyshevGenU_sin_div_sin_of_mem_Ioo` (guarding
  $\sin\alpha \neq 0$ / $\alpha \neq 0$ at the removable singularity $\alpha = 0$, while
  `hasSum_chebyshevGenU` covers all $t \in [-1, 1]$ including $t = \cos 0 = 1$),
  `taylorCoeffZero_chebyshevGenU_cos_one`, `taylorCoeffZero_chebyshevGenU_cos_two`.
- Chebyshev-II generating series (lines 205–209) and inverse-cosine radical formula (line 210):
  `hasSum_chebyshevGenU`, `taylorCoeffZero_chebyshevGenU`,
  `chebyshev_U_sub_one_eval_eq_sin_arccos_div_sqrt`.
- Three-term recurrence and explicit low-degree polynomials in Eq. (4) (lines 216–230): reused
  `Polynomial.Chebyshev.U_eq`, `Polynomial.Chebyshev.U_one`, `Polynomial.Chebyshev.U_two`,
  together with `chebyshev_U_three` and
  `taylorCoeffZero_chebyshevGenU_zero`–`taylorCoeffZero_chebyshevGenU_three`.
- Chebyshev-I generating series (lines 231–236): `chebyshevGenT`,
  `differentiableOn_chebyshevGenT`, `hasSum_chebyshevGenT`, `taylorCoeffZero_chebyshevGenT`,
  `chebyshevGenT_eq_mul_chebyshevGenU`.
- Derivative and algebraic relations connecting $T_n$ and $U_n$ (lines 237–247):
  `hasDerivAt_chebyshev_T_eval`, `deriv_chebyshev_T_eval`, together with reused
  `Polynomial.Chebyshev.T_derivative_eq_U`, `Polynomial.Chebyshev.T_eq_U_sub_X_mul_U`, and
  `Polynomial.Chebyshev.two_mul_T_eq_U_sub_U`.
-/

public section

namespace Papers.arxiv_1605_08224

open Filter Metric Set Topology
open scoped Polynomial

/-! ### Chebyshev Polynomial Identities and Real Calculus -/

section ChebyshevIdentities

open Polynomial Polynomial.Chebyshev

/-- Explicit cubic Chebyshev polynomial of the second kind over any commutative ring `R`:
`U R 3 = 8 * X ^ 3 - 4 * X`. -/
theorem chebyshev_U_three (R : Type*) [CommRing R] : U R 3 = 8 * X ^ 3 - 4 * X := by
  have h := U_add_two R 1
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, U_two, U_one] at h
  linear_combination h

/-- Inverse-cosine square-root representation of `U_{n - 1}(t)` on the open interval `(-1, 1)`
for `1 ≤ n`: `(U ℝ (n - 1)).eval t = sin(n * arccos t) / √(1 - t ^ 2)`. -/
theorem chebyshev_U_sub_one_eval_eq_sin_arccos_div_sqrt {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (U ℝ ((n : ℤ) - 1)).eval t = Real.sin ((n : ℝ) * Real.arccos t) / Real.sqrt (1 - t ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hidx : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
  have harg : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hidx, PaperLib.Polynomial.Chebyshev.U_eval_eq_sin_arccos_div ht.1 ht.2 k,
    Real.sin_arccos, harg]

/-- Real analytic derivative of the `n`-th Chebyshev polynomial of the first kind:
`HasDerivAt (fun x ↦ (T ℝ n).eval x) (n * (U ℝ (n - 1)).eval t) t` for all `n : ℤ` and `t : ℝ`. -/
theorem hasDerivAt_chebyshev_T_eval (n : ℤ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (T ℝ n).eval x) ((n : ℝ) * (U ℝ (n - 1)).eval t) t := by
  have h := (T ℝ n).hasDerivAt t
  rwa [T_derivative_eq_U, eval_mul, eval_intCast] at h

/-- Pointwise real derivative of the `n`-th Chebyshev polynomial of the first kind:
`deriv (fun x ↦ (T ℝ n).eval x) t = n * (U ℝ (n - 1)).eval t` for all `n : ℤ` and `t : ℝ`. -/
theorem deriv_chebyshev_T_eval (n : ℤ) (t : ℝ) :
    deriv (fun x : ℝ ↦ (T ℝ n).eval x) t = (n : ℝ) * (U ℝ (n - 1)).eval t :=
  (hasDerivAt_chebyshev_T_eval n t).deriv

end ChebyshevIdentities

/-! ### Chebyshev Generating Functions on `Metric.ball (0 : ℂ) 1` -/

section ChebyshevGenerating

open Complex

/-- Rational generating function $H(z, t) = 1 / (1 - 2 t z + z^2)$ of the Chebyshev polynomials
of the second kind $U_n(t)$. -/
@[expose] noncomputable def chebyshevGenU (t : ℝ) (z : ℂ) : ℂ :=
  1 / (1 - 2 * (t : ℂ) * z + z ^ 2)

/-- Function-level unfolding of `chebyshevGenU`. -/
theorem chebyshevGenU_def (t : ℝ) :
    chebyshevGenU t = fun z : ℂ ↦ 1 / (1 - 2 * (t : ℂ) * z + z ^ 2) := rfl

/-- Pointwise evaluation formula for `chebyshevGenU`. -/
theorem chebyshevGenU_apply (t : ℝ) (z : ℂ) :
    chebyshevGenU t z = 1 / (1 - 2 * (t : ℂ) * z + z ^ 2) := rfl

/-- Value of `chebyshevGenU t` at the origin: `chebyshevGenU t 0 = 1`. -/
theorem chebyshevGenU_zero (t : ℝ) : chebyshevGenU t 0 = 1 := by
  simp [chebyshevGenU_apply]

/-- Rational generating function $(1 - t z) / (1 - 2 t z + z^2)$ of the Chebyshev polynomials
of the first kind $T_n(t)$. -/
@[expose] noncomputable def chebyshevGenT (t : ℝ) (z : ℂ) : ℂ :=
  (1 - (t : ℂ) * z) / (1 - 2 * (t : ℂ) * z + z ^ 2)

/-- Function-level unfolding of `chebyshevGenT`. -/
theorem chebyshevGenT_def (t : ℝ) :
    chebyshevGenT t = fun z : ℂ ↦ (1 - (t : ℂ) * z) / (1 - 2 * (t : ℂ) * z + z ^ 2) := rfl

/-- Pointwise evaluation formula for `chebyshevGenT`. -/
theorem chebyshevGenT_apply (t : ℝ) (z : ℂ) :
    chebyshevGenT t z = (1 - (t : ℂ) * z) / (1 - 2 * (t : ℂ) * z + z ^ 2) := rfl

/-- Value of `chebyshevGenT t` at the origin: `chebyshevGenT t 0 = 1`. -/
theorem chebyshevGenT_zero (t : ℝ) : chebyshevGenT t 0 = 1 := by
  simp [chebyshevGenT_apply]

/-- Algebraic relation `(1 - t * z) * chebyshevGenU t z = chebyshevGenT t z`. -/
theorem chebyshevGenT_eq_mul_chebyshevGenU (t : ℝ) (z : ℂ) :
    chebyshevGenT t z = (1 - (t : ℂ) * z) * chebyshevGenU t z := by
  rw [chebyshevGenT_apply, chebyshevGenU_apply, div_eq_mul_one_div]

/-- Conjugate-exponential factorization of the Chebyshev quadratic denominator:
`1 - 2 * cos α * z + z ^ 2 = (1 - exp(α * I) * z) * (1 - exp(-α * I) * z)`. -/
theorem one_sub_two_mul_cos_add_sq (α : ℝ) (z : ℂ) :
    1 - 2 * (Real.cos α : ℂ) * z + z ^ 2 =
      (1 - Complex.exp (α * I) * z) * (1 - Complex.exp (-α * I) * z) := by
  have hsum : Complex.exp (α * I) + Complex.exp (-α * I) = 2 * (Real.cos α : ℂ) := by
    have h1 := Complex.exp_mul_I (α : ℂ)
    have h2 := Complex.exp_mul_I (-(α : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg, ← ofReal_cos] at h2
    rw [← ofReal_cos] at h1
    linear_combination h1 + h2
  have hprod : Complex.exp (α * I) * Complex.exp (-α * I) = 1 := by
    rw [← Complex.exp_add, show (α : ℂ) * I + -(α : ℂ) * I = 0 by ring, Complex.exp_zero]
  linear_combination z * hsum - z ^ 2 * hprod

private lemma one_sub_exp_mul_I_mul_ne_zero (φ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - Complex.exp ((φ : ℂ) * I) * z ≠ 0 := by
  have hlt : ‖Complex.exp ((φ : ℂ) * I) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_ball_zero_iff.mp hz
  intro h0
  have heq : Complex.exp ((φ : ℂ) * I) * z = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- Nonvanishing of the Chebyshev denominator `1 - 2 * t * z + z ^ 2` on `Metric.ball (0 : ℂ) 1`
for every `t ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem one_sub_two_mul_add_sq_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - 2 * (t : ℂ) * z + z ^ 2 ≠ 0 := by
  rw [← Real.cos_arccos ht.1 ht.2, one_sub_two_mul_cos_add_sq]
  refine mul_ne_zero (one_sub_exp_mul_I_mul_ne_zero (Real.arccos t) hz) ?_
  simpa [ofReal_neg] using one_sub_exp_mul_I_mul_ne_zero (-Real.arccos t) hz

private lemma differentiableOn_one_sub_two_mul_add_sq (t : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 - 2 * (t : ℂ) * z + z ^ 2) (Metric.ball 0 1) :=
  ((differentiableOn_const (1 : ℂ)).sub
    ((differentiableOn_const (2 * (t : ℂ))).mul differentiableOn_id)).add
    (differentiableOn_id.pow 2)

/-- `chebyshevGenU t` is complex differentiable on `Metric.ball (0 : ℂ) 1` for every
`t ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem differentiableOn_chebyshevGenU {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    DifferentiableOn ℂ (chebyshevGenU t) (Metric.ball 0 1) := by
  rw [chebyshevGenU_def]
  exact (differentiableOn_const (1 : ℂ)).div (differentiableOn_one_sub_two_mul_add_sq t)
    fun _ hz ↦ one_sub_two_mul_add_sq_ne_zero ht hz

/-- `chebyshevGenT t` is complex differentiable on `Metric.ball (0 : ℂ) 1` for every
`t ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem differentiableOn_chebyshevGenT {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    DifferentiableOn ℂ (chebyshevGenT t) (Metric.ball 0 1) := by
  rw [chebyshevGenT_def]
  exact ((differentiableOn_const (1 : ℂ)).sub
    ((differentiableOn_const (t : ℂ)).mul differentiableOn_id)).div
    (differentiableOn_one_sub_two_mul_add_sq t)
    fun _ hz ↦ one_sub_two_mul_add_sq_ne_zero ht hz

/-! ### Convergent Chebyshev Power Series and Exact Maclaurin Coefficients -/

private lemma sum_exp_mul_I_pow_eq_chebyshev_U (θ : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
        Complex.exp ((θ : ℂ) * I) ^ j * Complex.exp (-(θ : ℂ) * I) ^ (n - j)) =
      (((Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ) : ℝ) : ℂ) := by
  let e₁ : ℂ := Complex.exp ((θ : ℂ) * I)
  let e₂ : ℂ := Complex.exp (-(θ : ℂ) * I)
  let S : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), e₁ ^ j * e₂ ^ (m - j)
  have hsum_e : e₁ + e₂ = 2 * (Real.cos θ : ℂ) := by
    have h1 := Complex.exp_mul_I (θ : ℂ)
    have h2 := Complex.exp_mul_I (-(θ : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg, ← ofReal_cos] at h2
    rw [← ofReal_cos] at h1
    linear_combination h1 + h2
  have hprod_e : e₁ * e₂ = 1 := by
    dsimp only [e₁, e₂]
    rw [← Complex.exp_add, show (θ : ℂ) * I + -(θ : ℂ) * I = 0 by ring, Complex.exp_zero]
  have hstep : ∀ m : ℕ, S (m + 1) = e₁ * S m + e₂ ^ (m + 1) := fun m ↦ by
    dsimp only [S]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.succ_sub_succ_eq_sub]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  change S n = (((Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ) : ℝ) : ℂ)
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [S]
  | one =>
    rw [hstep 0]
    dsimp only [S]
    rw [zero_add]
    simp only [Finset.sum_range_one, pow_zero, Nat.sub_zero, mul_one, pow_one, hsum_e,
      Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ofReal_mul, ofReal_ofNat]
  | more m ih0 ih1 =>
    have hs1 := hstep (m + 1)
    have hs0 := hstep m
    have hrec : S (m + 2) = 2 * (Real.cos θ : ℂ) * S (m + 1) - S m := by
      have hsub : e₂ * S (m + 1) = S m + e₂ ^ (m + 2) := by
        rw [hs0, pow_succ e₂ (m + 1)]
        linear_combination S m * hprod_e
      linear_combination hs1 - hsub + S (m + 1) * hsum_e
    have hU := congrArg (Polynomial.eval (Real.cos θ)) (Polynomial.Chebyshev.U_add_two ℝ (m : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hU
    have hm2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
    have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    rw [hrec, ih0, ih1, hm2, hU, ← hm1]
    push_cast
    ring

/-- Convergent Maclaurin series of `chebyshevGenU t` on `Metric.ball (0 : ℂ) 1` for every
`t ∈ Set.Icc (-1 : ℝ) 1`:
`∑_{n = 0}^∞ U_n(t) * z ^ n = 1 / (1 - 2 * t * z + z ^ 2)`. -/
theorem hasSum_chebyshevGenU {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((Polynomial.Chebyshev.U ℝ n).eval t : ℝ) : ℂ) * z ^ n)
      (chebyshevGenU t z) := by
  let θ : ℝ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
  let e₁ : ℂ := Complex.exp ((θ : ℂ) * I)
  let e₂ : ℂ := Complex.exp (-(θ : ℂ) * I)
  let u : ℂ := e₁ * z
  let v : ℂ := e₂ * z
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hu_lt : ‖u‖ < 1 := by
    dsimp only [u, e₁]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hz1
  have hv_lt : ‖v‖ < 1 := by
    dsimp only [v, e₂]
    rw [← ofReal_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hz1
  have hu_sum : HasSum (fun j : ℕ ↦ u ^ j) (1 - u)⁻¹ := hasSum_geometric_of_norm_lt_one hu_lt
  have hv_sum : HasSum (fun k : ℕ ↦ v ^ k) (1 - v)⁻¹ := hasSum_geometric_of_norm_lt_one hv_lt
  have hu_norm : Summable (fun j : ℕ ↦ ‖u ^ j‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg u) hu_lt
  have hv_norm : Summable (fun k : ℕ ↦ ‖v ^ k‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg v) hv_lt
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hu_norm hv_norm
  rw [hu_sum.tsum_eq, hv_sum.tsum_eq, ← mul_inv, ← one_sub_two_mul_cos_add_sq θ z, hcos,
    ← one_div, ← chebyshevGenU_apply] at hcauchy
  refine hcauchy.congr_fun fun n ↦ (calc
    (∑ j ∈ Finset.range (n + 1), u ^ j * v ^ (n - j))
      = (∑ j ∈ Finset.range (n + 1), e₁ ^ j * e₂ ^ (n - j)) * z ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          dsimp only [u, v]
          rw [mul_pow, mul_pow, show e₁ ^ j * z ^ j * (e₂ ^ (n - j) * z ^ (n - j)) =
            e₁ ^ j * e₂ ^ (n - j) * (z ^ j * z ^ (n - j)) by ring, ← pow_add,
            Nat.add_sub_of_le hjn]
    _ = (((Polynomial.Chebyshev.U ℝ n).eval t : ℝ) : ℂ) * z ^ n := by
          rw [sum_exp_mul_I_pow_eq_chebyshev_U θ n, hcos]).symm

/-- Trigonometric quotient series expansion of `chebyshevGenU (Real.cos α) z - 1` on
`Metric.ball (0 : ℂ) 1` whenever `Real.sin α ≠ 0`:
`∑_{n = 0}^∞ (sin((n + 2) * α) / sin α) * z ^ (n + 1) = chebyshevGenU (cos α) z - 1`. -/
theorem hasSum_chebyshevGenU_sin_div_sin {α : ℝ} (hsin : Real.sin α ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((Real.sin (((n : ℝ) + 2) * α) / Real.sin α : ℝ) : ℂ) * z ^ (n + 1))
      (chebyshevGenU (Real.cos α) z - 1) := by
  have hcos_mem : Real.cos α ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩
  have hsum := (hasSum_nat_add_iff' 1).mpr (hasSum_chebyshevGenU hcos_mem hz)
  simp only [Finset.sum_range_one, Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one,
    ofReal_one, pow_zero, mul_one] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  congr 2
  rw [PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin (n + 1)]
  congr 2
  push_cast
  ring

/-- Specialization of `hasSum_chebyshevGenU_sin_div_sin` to `α ∈ (-π / 3, π / 3)` with
`α ≠ 0`. -/
theorem hasSum_chebyshevGenU_sin_div_sin_of_mem_Ioo {α : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) (hne : α ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((Real.sin (((n : ℝ) + 2) * α) / Real.sin α : ℝ) : ℂ) * z ^ (n + 1))
      (chebyshevGenU (Real.cos α) z - 1) := by
  have hsin : Real.sin α ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < Real.sin (-α) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.1, Real.pi_pos])
      rw [Real.sin_neg] at hpos
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hα.2, Real.pi_pos])).ne'
  exact hasSum_chebyshevGenU_sin_div_sin hsin hz

/-- Convergent Maclaurin series of `chebyshevGenT t` on `Metric.ball (0 : ℂ) 1` for every
`t ∈ Set.Icc (-1 : ℝ) 1`:
`∑_{n = 0}^∞ T_n(t) * z ^ n = (1 - t * z) / (1 - 2 * t * z + z ^ 2)`. -/
theorem hasSum_chebyshevGenT {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((Polynomial.Chebyshev.T ℝ n).eval t : ℝ) : ℂ) * z ^ n)
      (chebyshevGenT t z) := by
  have hU := hasSum_chebyshevGenU ht hz
  let f : ℕ → ℂ := fun n ↦ (((Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval t : ℝ) : ℂ) * z ^ n
  have hf_succ : (fun n : ℕ ↦ f (n + 1)) =
      fun n : ℕ ↦ z * ((((Polynomial.Chebyshev.U ℝ n).eval t : ℝ) : ℂ) * z ^ n) := by
    ext n
    dsimp only [f]
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, pow_succ]
    ring
  have hf_shift : HasSum f (z * chebyshevGenU t z) := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hf0, sub_zero, hf_succ]
    exact hU.mul_left z
  have hcomb := hU.sub (hf_shift.mul_left (t : ℂ))
  have hrhs : chebyshevGenU t z - (t : ℂ) * (z * chebyshevGenU t z) = chebyshevGenT t z := by
    rw [chebyshevGenT_eq_mul_chebyshevGenU]
    ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  dsimp only [f]
  have hT := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.T_eq_U_sub_X_mul_U ℝ (n : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hT
  rw [hT]
  push_cast
  ring

/-- The `n`-th Maclaurin coefficient at `0` of `chebyshevGenU t` equals `U_n(t)` for every
`t ∈ Set.Icc (-1 : ℝ) 1` and `n : ℕ`. -/
theorem taylorCoeffZero_chebyshevGenU {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    taylorCoeffZero (chebyshevGenU t) n = (((Polynomial.Chebyshev.U ℝ n).eval t : ℝ) : ℂ) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_chebyshevGenU ht hz) n

/-- The `n`-th Maclaurin coefficient at `0` of `chebyshevGenT t` equals `T_n(t)` for every
`t ∈ Set.Icc (-1 : ℝ) 1` and `n : ℕ`. -/
theorem taylorCoeffZero_chebyshevGenT {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    taylorCoeffZero (chebyshevGenT t) n = (((Polynomial.Chebyshev.T ℝ n).eval t : ℝ) : ℂ) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_chebyshevGenT ht hz) n

/-- Zeroth Maclaurin coefficient of `chebyshevGenU t`: `1`. -/
theorem taylorCoeffZero_chebyshevGenU_zero (t : ℝ) :
    taylorCoeffZero (chebyshevGenU t) 0 = 1 := by
  rw [taylorCoeffZero_zero, chebyshevGenU_zero]

/-- First Maclaurin coefficient of `chebyshevGenU t` for `t ∈ [-1, 1]`: `2 * t`. -/
theorem taylorCoeffZero_chebyshevGenU_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    taylorCoeffZero (chebyshevGenU t) 1 = 2 * (t : ℂ) := by
  rw [taylorCoeffZero_chebyshevGenU ht 1, Nat.cast_one, Polynomial.Chebyshev.U_one]
  simp

/-- Second Maclaurin coefficient of `chebyshevGenU t` for `t ∈ [-1, 1]`:
`4 * t ^ 2 - 1`. -/
theorem taylorCoeffZero_chebyshevGenU_two {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    taylorCoeffZero (chebyshevGenU t) 2 = 4 * (t : ℂ) ^ 2 - 1 := by
  rw [taylorCoeffZero_chebyshevGenU ht 2, show ((2 : ℕ) : ℤ) = 2 by rfl,
    Polynomial.Chebyshev.U_two]
  simp

/-- Third Maclaurin coefficient of `chebyshevGenU t` for `t ∈ [-1, 1]`:
`8 * t ^ 3 - 4 * t`. -/
theorem taylorCoeffZero_chebyshevGenU_three {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    taylorCoeffZero (chebyshevGenU t) 3 = 8 * (t : ℂ) ^ 3 - 4 * (t : ℂ) := by
  rw [taylorCoeffZero_chebyshevGenU ht 3, show ((3 : ℕ) : ℤ) = 3 by rfl,
    chebyshev_U_three]
  simp

/-- First Maclaurin coefficient of `chebyshevGenU (Real.cos α)`: `2 * cos α`. -/
theorem taylorCoeffZero_chebyshevGenU_cos_one (α : ℝ) :
    taylorCoeffZero (chebyshevGenU (Real.cos α)) 1 = 2 * (Real.cos α : ℂ) :=
  taylorCoeffZero_chebyshevGenU_one ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩

/-- Second Maclaurin coefficient of `chebyshevGenU (Real.cos α)` in trigonometric form:
`3 * cos α ^ 2 - sin α ^ 2`. -/
theorem taylorCoeffZero_chebyshevGenU_cos_two (α : ℝ) :
    taylorCoeffZero (chebyshevGenU (Real.cos α)) 2 =
      3 * (Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 := by
  rw [taylorCoeffZero_chebyshevGenU_two ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩]
  have hpyth : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  linear_combination hpyth

/-! ### Subordinated Chebyshev Series and Schwarz-Map Lifting -/

/-- Subordinated power series expansion of `chebyshevGenU t (ω z)` on `Metric.ball (0 : ℂ) 1` for
any `t ∈ Set.Icc (-1 : ℝ) 1` and any Schwarz map `ω`. -/
theorem hasSum_chebyshevGenU_comp_isSchwarzMap {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((Polynomial.Chebyshev.U ℝ n).eval t : ℝ) : ℂ) * ω z ^ n)
      (chebyshevGenU t (ω z)) :=
  hasSum_chebyshevGenU ht (hω.mapsTo hz)

/-- Zeroth Maclaurin coefficient of `z ↦ chebyshevGenU t (ω z)` for any Schwarz map `ω`. -/
theorem taylorCoeffZero_chebyshevGenU_comp_zero (t : ℝ) {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    taylorCoeffZero (fun z : ℂ ↦ chebyshevGenU t (ω z)) 0 = 1 := by
  rw [taylorCoeffZero_zero, hω.map_zero, chebyshevGenU_zero]

/-- First Maclaurin coefficient of `z ↦ chebyshevGenU t (ω z)` for `t ∈ [-1, 1]` and any Schwarz
map `ω`: `U_1(t) * c_1` where `c_1 = taylorCoeffZero ω 1`. -/
theorem taylorCoeffZero_chebyshevGenU_comp_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    taylorCoeffZero (fun z : ℂ ↦ chebyshevGenU t (ω z)) 1 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) * taylorCoeffZero ω 1 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_g : HasDerivAt (chebyshevGenU t) (deriv (chebyshevGenU t) 0) (ω 0) := by
    rw [hω.map_zero]
    exact ((differentiableOn_chebyshevGenU ht).differentiableAt
      (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd_ω : HasDerivAt ω (deriv ω 0) 0 :=
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  rw [taylorCoeffZero_one, show (fun z : ℂ ↦ chebyshevGenU t (ω z)) = chebyshevGenU t ∘ ω from rfl,
    (hd_g.comp 0 hd_ω).deriv, ← taylorCoeffZero_one (chebyshevGenU t),
    ← taylorCoeffZero_one ω, taylorCoeffZero_chebyshevGenU ht 1, Nat.cast_one]

/-- Second Maclaurin coefficient of `z ↦ chebyshevGenU t (ω z)` for `t ∈ [-1, 1]` and any Schwarz
map `ω`: `U_1(t) * c_2 + U_2(t) * c_1 ^ 2` where `c_k = taylorCoeffZero ω k`. -/
theorem taylorCoeffZero_chebyshevGenU_comp_two {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    taylorCoeffZero (fun z : ℂ ↦ chebyshevGenU t (ω z)) 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) * taylorCoeffZero ω 2 +
        (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 2 := by
  let g : ℂ → ℂ := chebyshevGenU t
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := differentiableOn_chebyshevGenU ht
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hderiv_eq : deriv (fun z : ℂ ↦ g (ω z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ (deriv g ∘ ω) z * deriv ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hgz : HasDerivAt g (deriv g (ω z)) (ω z) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hω.mapsTo hz))).hasDerivAt
    have hωz : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hgz.comp z hωz).deriv
  have hd_dg : HasDerivAt (deriv g) (deriv (deriv g) 0) (ω 0) := by
    rw [hω.map_zero]
    exact ((hg.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd_ω : HasDerivAt ω (deriv ω 0) 0 :=
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd_dω : HasDerivAt (deriv ω) (deriv (deriv ω) 0) 0 :=
    ((hω.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hprod := (hd_dg.comp 0 hd_ω).fun_mul hd_dω
  have hit2 : iteratedDeriv 2 (fun z : ℂ ↦ g (ω z)) 0 =
      iteratedDeriv 2 g 0 * deriv ω 0 ^ 2 + deriv g 0 * iteratedDeriv 2 ω 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq, hprod.deriv,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [Function.comp_apply, hω.map_zero]
    ring
  have hg1 : deriv g 0 = (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) := by
    simpa [g, taylorCoeffZero_one] using taylorCoeffZero_chebyshevGenU ht 1
  have hg2 : iteratedDeriv 2 g 0 / (Nat.factorial 2 : ℂ) =
      (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) := by
    simpa [g, taylorCoeffZero_def] using taylorCoeffZero_chebyshevGenU ht 2
  rw [taylorCoeffZero_def, hit2, taylorCoeffZero_def ω 2, taylorCoeffZero_one ω]
  simp only [Nat.factorial] at hg2 ⊢
  push_cast at hg1 hg2 ⊢
  linear_combination (deriv ω 0) ^ 2 * hg2 + (iteratedDeriv 2 ω 0 / 2) * hg1

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, cpow_def_of_ne_zero hw, ← Complex.exp_add,
    show Complex.log w * (1 / 2) + Complex.log w * (1 / 2) = Complex.log w by ring,
    Complex.exp_log hw]

private lemma re_cpow_half_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw_ne : w ≠ 0 := slitPlane_ne_zero hw
  have harg_lt : w.arg < Real.pi := lt_of_le_of_ne (arg_le_pi w) (slitPlane_arg_ne_pi hw)
  have harg_gt : -Real.pi < w.arg := neg_pi_lt_arg w
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, log_im]
    ring
  rw [cpow_def_of_ne_zero hw_ne, exp_re, him]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- **Schwarz-map lifting into `chebyshevGenU`.** For any `t ∈ (√2 / 2, 1]` and any
holomorphic `ζ : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with `ζ 0 = 0`,
`∀ z ∈ Metric.ball 0 1, ‖ζ z‖ ≤ 1 / 3`, and `∀ z ∈ Metric.ball 0 1, 1 - ζ z ≠ 0`, there exists a
Schwarz map `ω` such that `chebyshevGenU t (ω z) = (1 - ζ z)⁻¹` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_isSchwarzMap_chebyshevGenU_eq {t : ℝ} (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1)
    {ζ : ℂ → ℂ} (hζ : DifferentiableOn ℂ ζ (Metric.ball 0 1)) (hζ0 : ζ 0 = 0)
    (hζ_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ζ z‖ ≤ 1 / 3)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ζ z ≠ 0) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, chebyshevGenU t (ω z) = (1 - ζ z)⁻¹ := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have ht_gt_half : (1 / 2 : ℝ) < t := by linarith [ht.1]
  have ht_pos : 0 < t := by linarith
  have ht_sq_gt_half : (1 / 2 : ℝ) < t ^ 2 := by
    have hsub : 0 < (t - Real.sqrt 2 / 2) * (t + Real.sqrt 2 / 2) :=
      mul_pos (sub_pos.mpr ht.1) (by linarith)
    nlinarith [hsqrt2_sq]
  have ht_c_sq_ne : ((t : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr ht_pos.ne')
  let u : ℂ → ℂ := fun z ↦ ζ z / (t : ℂ) ^ 2
  let s : ℂ → ℂ := fun z ↦ (1 - u z) ^ (1 / 2 : ℂ)
  let ω : ℂ → ℂ := fun z ↦ (t : ℂ) * (1 - s z)
  have hu_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖u z‖ < 2 / 3 := fun z hz ↦ by
    dsimp only [u]
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht_pos.le]
    have hζz := hζ_le z hz
    have h1 : ‖ζ z‖ / t ^ 2 ≤ (1 / 3 : ℝ) / t ^ 2 :=
      div_le_div_of_nonneg_right hζz (sq_pos_of_pos ht_pos).le
    have h2 : (1 / 3 : ℝ) / t ^ 2 < 2 / 3 := by
      rw [div_lt_iff₀ (sq_pos_of_pos ht_pos)]
      linarith
    exact lt_of_le_of_lt h1 h2
  have h1u_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - u z ∈ slitPlane := fun z hz ↦ by
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have hre : (u z).re ≤ ‖u z‖ := re_le_norm (u z)
    have hlt := hu_norm z hz
    rw [sub_re, one_re]
    linarith
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := by
    have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) := hζ.div_const ((t : ℂ) ^ 2)
    have hs_diff : DifferentiableOn ℂ s (Metric.ball 0 1) := fun z hz ↦ by
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - u w) (-deriv u z) z := by
        simpa using ((hu_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_sub 1
      exact (hd1.cpow_const (h1u_slit z hz)).differentiableAt.differentiableWithinAt
    exact (differentiableOn_const (t : ℂ)).mul ((differentiableOn_const (1 : ℂ)).sub hs_diff)
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hs_sq : s z ^ 2 = 1 - u z := cpow_half_sq (slitPlane_ne_zero (h1u_slit z hz))
    have hs_re : 0 < (s z).re := re_cpow_half_pos (h1u_slit z hz)
    have h1s_gt_one : 1 < ‖1 + s z‖ := by
      have hre : (1 + s z).re ≤ ‖1 + s z‖ := re_le_norm (1 + s z)
      rw [add_re, one_re] at hre
      linarith
    have hprod_u : (1 - s z) * (1 + s z) = u z := by
      linear_combination -hs_sq
    have h1s_le_u : ‖1 - s z‖ ≤ ‖u z‖ := by
      have hmul : ‖1 - s z‖ * 1 ≤ ‖1 - s z‖ * ‖1 + s z‖ :=
        mul_le_mul_of_nonneg_left h1s_gt_one.le (norm_nonneg _)
      rwa [mul_one, ← norm_mul, hprod_u] at hmul
    dsimp only [ω]
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht_pos.le]
    have hstep1 : t * ‖1 - s z‖ ≤ t * ‖u z‖ :=
      mul_le_mul_of_nonneg_left h1s_le_u ht_pos.le
    have hstep2 : t * ‖u z‖ = ‖ζ z‖ / t := by
      dsimp only [u]
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht_pos.le]
      field_simp [ht_pos.ne']
    have hstep3 : ‖ζ z‖ / t < 1 := by
      rw [div_lt_one ht_pos]
      linarith [hζ_le z hz, ht_gt_half]
    linarith
  have hω0 : ω 0 = 0 := by
    dsimp only [ω, s, u]
    rw [hζ0, zero_div, sub_zero, one_cpow, sub_self, mul_zero]
  refine ⟨ω, isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩, fun z hz ↦ ?_⟩
  have hs_sq : s z ^ 2 = 1 - u z := cpow_half_sq (slitPlane_ne_zero (h1u_slit z hz))
  have hquad : 1 - 2 * (t : ℂ) * ω z + ω z ^ 2 = 1 - ζ z := by
    have h1 : 1 - 2 * (t : ℂ) * ω z + ω z ^ 2 = 1 - (t : ℂ) ^ 2 * (1 - s z ^ 2) := by
      dsimp only [ω]
      ring
    have h2 : (t : ℂ) ^ 2 * (1 - s z ^ 2) = ζ z := by
      rw [hs_sq, sub_sub_cancel]
      dsimp only [u]
      exact mul_div_cancel₀ (ζ z) ht_c_sq_ne
    rw [h1, h2]
  have hmul : chebyshevGenU t (ω z) * (1 - ζ z) = 1 := by
    rw [chebyshevGenU_apply, hquad]
    exact one_div_mul_cancel (hne z hz)
  exact eq_inv_of_mul_eq_one_left hmul

/-- Subordination corollary of `exists_isSchwarzMap_chebyshevGenU_eq`: under the same
hypotheses, `z ↦ (1 - ζ z)⁻¹` is subordinate to `chebyshevGenU t` on
`Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_inv_one_sub_chebyshevGenU {t : ℝ} (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1)
    {ζ : ℂ → ℂ} (hζ : DifferentiableOn ℂ ζ (Metric.ball 0 1)) (hζ0 : ζ 0 = 0)
    (hζ_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ζ z‖ ≤ 1 / 3)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ζ z ≠ 0) :
    IsSubordinate (fun z : ℂ ↦ (1 - ζ z)⁻¹) (chebyshevGenU t) := by
  obtain ⟨ω, hω, heq⟩ := exists_isSchwarzMap_chebyshevGenU_eq ht hζ hζ0 hζ_le hne
  exact isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ (heq z hz).symm⟩

end ChebyshevGenerating

end Papers.arxiv_1605_08224
