module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import PaperLib.Analysis.Complex.LogTaylorSleeve
public import PaperLib.LinearAlgebra.Permanent.Hafnian
public import PaperLib.LinearAlgebra.Permanent.Multidimensional
public import Papers.arxiv_1601_07518.ZeroFreeStrip

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1601_07518.CumulantPolys
import Papers.arxiv_1601_07518.InterpPolys
import Papers.arxiv_1601_07518.LogBranches

/-!
# Sleeve Polynomial Strip Approximations for Real Permanents, Hafnians, and Tensors

Barvinok's strip-mapping polynomial approximations for logarithms of real permanents, real
symmetric hafnians, and real multidimensional permanents, together with the $n = 1$ degree-bound
sharpness counterexamples and repairs, strictly under standard Lean axioms.

## Main declarations

* Sleeve wrapper: `sleevePoly_strip_properties`.
* Real permanents: `permanent_pos_of_entry_pos`, `permanent_pos_of_mem_Icc`,
  `log_permanent_approx_strip_repaired`, `log_permanent_approx_strip`,
  `log_permanent_approx_strip_two_le`, `not_log_permanent_approx_strip_at_one`.
* Real symmetric hafnians: `hafnian_pos_of_entry_pos`, `hafnian_pos_of_mem_Icc`,
  `log_hafnian_approx_strip_repaired`, `log_hafnian_approx_strip`,
  `log_hafnian_approx_strip_two_le`, `not_log_hafnian_approx_strip_at_one`.
* Real tensor permanents: `etaStrip_le_one`, `etaStrip_le_sqrt_two_sub_one_of_three_le`,
  `multiperm_pos_of_entry_pos`, `multiperm_pos_of_dist_one_lt_etaStrip`,
  `log_multiperm_approx_strip_repaired`, `log_multiperm_approx_strip`,
  `log_multiperm_approx_strip_of_three_le`, `not_log_multiperm_approx_strip_dim_two_at_one`.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
Lemma 8.1 (`sleevePoly_strip_properties`), Theorem 1.1 and Section 8.1 (real permanent theorems),
Theorem 2.1 and Section 8.2 (real symmetric hafnian theorems), and Theorem 3.3 and Section 8.3
(real tensor permanent theorems).

## Formalization notes

* In Theorem 1.1 (`barvinok.tex`, line 141), Theorem 2.1 (`barvinok.tex`, line 268), and
  Theorem 3.3 at $d = 2$ (`barvinok.tex`, line 367), the literal degree bound
  $\deg p \le \gamma(\ln n - \ln \epsilon)$ fails when $n = 1$ and $\epsilon \to 1^-$: for
  $n = 1$ we have $\ln n - \ln \epsilon = -\ln \epsilon \to 0^+$, so whenever
  $\gamma(-\ln \epsilon) < 1$ any polynomial $p$ satisfying the degree bound must have degree $0$
  (constant), which cannot simultaneously approximate $\ln \mathrm{per}\, A$ (resp.
  $\ln \mathrm{haf}\, A$, $\ln \mathrm{PER}\, A$) within $\epsilon < 1$ across matrices/tensors
  ranging from $1$ ($\ln 1 = 0$) to $1/10$ ($\ln(1/10) < -2$) when $\delta = 1/10$ or
  $\eta = 9/10 < \eta_2 = 1$ (`not_log_permanent_approx_strip_at_one`,
  `not_log_hafnian_approx_strip_at_one`, `not_log_multiperm_approx_strip_dim_two_at_one`).
  The literal bound $\deg p \le \gamma(\ln n - \ln \epsilon)$ holds for $n \ge 2 \vee \epsilon \le
  1/2$ in all three theorems, and for all $n \ge 1$ and $0 < \epsilon < 1$ in Theorem 3.3
  when $d \ge 3$ (since then $\eta_d \le \sqrt{2} - 1 < 1/2$, bounding $|\ln \mathrm{PER}\, A| <
  \ln 2 < 7/10$ at $n = 1$). Adding $+1$, i.e. $\deg p \le \gamma(1 + \ln n - \ln \epsilon)$,
  holds unconditionally for all $n \ge 1$ and $0 < \epsilon < 1$.
-/

public section

namespace Papers.arxiv_1601_07518

open scoped Nat Real

/-! ### 1. Sleeve Polynomial Wrapper and Shared Approximation Helpers -/

section SleeveWrapper

/-- Strip-mapping properties of `Complex.sleevePoly ρ` for `0 < ρ < 1`: degree `sleeveDeg ρ ≥ 14`,
enlarged disk radius `sleeveBeta ρ > 1`, real coefficients, fixed endpoints `0` and `1`, and
image containment in `-ρ ≤ Re w ≤ 1 + 2ρ`, `|Im w| ≤ 2ρ` for `‖z‖ ≤ sleeveBeta ρ`. -/
theorem sleevePoly_strip_properties {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    14 ≤ Complex.sleeveDeg ρ ∧ (Complex.sleevePoly ρ).natDegree = Complex.sleeveDeg ρ ∧
      1 < Complex.sleeveBeta ρ ∧ (Complex.sleevePoly ρ).eval 0 = 0 ∧
      (Complex.sleevePoly ρ).eval 1 = 1 ∧ (∀ k : ℕ, ((Complex.sleevePoly ρ).coeff k).im = 0) ∧
      ∀ z : ℂ, ‖z‖ ≤ Complex.sleeveBeta ρ → -ρ ≤ ((Complex.sleevePoly ρ).eval z).re ∧
        ((Complex.sleevePoly ρ).eval z).re ≤ 1 + 2 * ρ ∧
        |((Complex.sleevePoly ρ).eval z).im| ≤ 2 * ρ :=
  ⟨Complex.fourteen_le_sleeveDeg hρ0 hρ1, Complex.natDegree_sleevePoly hρ0,
    Complex.one_lt_sleeveBeta hρ0, Complex.sleevePoly_eval_zero ρ,
    Complex.sleevePoly_eval_one hρ0, im_coeff_sleevePoly_eq_zero ρ,
    fun _ hz ↦ Complex.sleevePoly_strip_bounds hρ0 hρ1 hz⟩

private lemma exists_sleeve_strip_poly {u b τ : ℝ} (hu : 0 < u) (hb : 0 < b) (hτ : 0 < τ) :
    ∃ (ρ : ℝ) (ψ : Polynomial ℂ) (β : ℝ) (N : ℕ),
      0 < ρ ∧ ρ < 1 ∧ 2 * ρ * u ≤ b ∧ 2 * ρ * u ≤ τ ∧ 14 ≤ N ∧ ψ.natDegree = N ∧ 1 < β ∧
        ψ.eval 0 = 0 ∧ ψ.eval 1 = 1 ∧ (∀ k, (ψ.coeff k).im = 0) ∧
        ∀ z : ℂ, ‖z‖ ≤ β → -ρ ≤ (ψ.eval z).re ∧ (ψ.eval z).re ≤ 1 + 2 * ρ ∧
          |(ψ.eval z).im| ≤ 2 * ρ := by
  let ρ : ℝ := min (1 / 2) (min (b / (2 * u)) (τ / (2 * u)))
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρ_re : 2 * ρ * u ≤ b :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)) hu.le).trans_eq
      (by field_simp [hu.ne'])
  have hρ_im : 2 * ρ * u ≤ τ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)) hu.le).trans_eq
      (by field_simp [hu.ne'])
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sleevePoly_strip_properties hρ0 hρ1
  exact ⟨ρ, Complex.sleevePoly ρ, Complex.sleeveBeta ρ, Complex.sleeveDeg ρ,
    hρ0, hρ1, hρ_re, hρ_im, h1, h2, h3, h4, h5, h6, h7⟩

private lemma complex_interp_strip_bound {ρ u b τ η a : ℝ} {w : ℂ}
    (hw : -ρ ≤ w.re ∧ w.re ≤ 1 + 2 * ρ ∧ |w.im| ≤ 2 * ρ) (hρ0 : 0 < ρ)
    (hbu : 2 * ρ * u ≤ b) (hτu : 2 * ρ * u ≤ τ) (hη : u + b = η) (ha : |a - 1| ≤ u) :
    |1 - (1 + w * ((a : ℂ) - 1)).re| ≤ η ∧ |(1 + w * ((a : ℂ) - 1)).im| ≤ τ := by
  have hw_abs_re : |w.re| ≤ 1 + 2 * ρ := abs_le.mpr ⟨by linarith, hw.2.1⟩
  have hre : 1 - (1 + w * ((a : ℂ) - 1)).re = -w.re * (a - 1) := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, sub_self, mul_zero]
    ring
  have him : (1 + w * ((a : ℂ) - 1)).im = w.im * (a - 1) := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, sub_self, mul_zero]
    ring
  refine ⟨?_, ?_⟩
  · rw [hre, abs_mul, abs_neg]
    exact (mul_le_mul hw_abs_re ha (abs_nonneg _) (by positivity)).trans (by linarith)
  · rw [him, abs_mul]
    exact (mul_le_mul hw.2.2 ha (abs_nonneg _) (by positivity)).trans (by linarith)

private lemma const_poly_deg_le {σ : Type*} (c : ℝ) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((MvPolynomial.C c : MvPolynomial σ ℝ).totalDegree : ℝ) ≤
      1 * (1 + Real.log n - Real.log ε) := by
  have hlogn := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hlogε := Real.log_neg hε0 hε1
  simp only [MvPolynomial.totalDegree_C, Nat.cast_zero, one_mul]; linarith

private lemma exists_sleeve_strip_matrix_data {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let η : ℝ := 1 - δ / 2
    ∃ (ρ : ℝ) (ψ : Polynomial ℂ) (β γ₀ : ℝ) (N : ℕ), 0 ≤ η ∧ η < etaStrip 2 ∧
      0 < ρ ∧ 2 * ρ * (1 - δ) ≤ δ / 2 ∧ 2 * ρ * (1 - δ) ≤ stripTau 2 η ∧ 1 ≤ N ∧
      ψ.natDegree = N ∧ 1 < β ∧ 0 < γ₀ ∧ ψ.eval 0 = 0 ∧ ψ.eval 1 = 1 ∧
      (∀ k, (ψ.coeff k).im = 0) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∃ m : ℕ,
        (m : ℝ) ≤ γ₀ * (1 + Real.log k - Real.log ε) ∧
        (k : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε) ∧
      ∀ z : ℂ, ‖z‖ ≤ β → -ρ ≤ (ψ.eval z).re ∧ (ψ.eval z).re ≤ 1 + 2 * ρ ∧
        |(ψ.eval z).im| ≤ 2 * ρ := by
  let η : ℝ := 1 - δ / 2
  have hη0 : 0 ≤ η := by dsimp [η]; linarith
  have hηs : η < etaStrip 2 := by rw [etaStrip_two_three_four.1]; dsimp [η]; linarith
  obtain ⟨_, hτ, _, _⟩ := stripTau_pos_and_lt (by decide : 2 ≤ 2) hη0 hηs
  obtain ⟨ρ, ψ, β, N, hρ0, _, hre, him, hN14, hdψ, hβ1, hψ0, hψ1, hψi, hst⟩ :=
    exists_sleeve_strip_poly (sub_pos.mpr hδ1) (by linarith : 0 < δ / 2) hτ
  obtain ⟨γ₀, hγ₀, hdl⟩ := Real.exists_nat_le_gamma_one_add_log_sub_log hβ1
  exact ⟨ρ, ψ, β, γ₀, N, hη0, hηs, hρ0, hre, him, le_trans (by decide) hN14, hdψ, hβ1, hγ₀, hψ0,
    hψ1, hψi, hdl, hst⟩

private lemma approx_deg_mul_constant_le {σ : Type*} {p : MvPolynomial σ ℝ} {m N n : ℕ}
    (hp : p.totalDegree ≤ m) (hN : 1 ≤ N) (hn : 0 < n) {ε γ₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ₀ : 0 < γ₀) (hm : (m : ℝ) ≤ γ₀ * (1 + Real.log ((N * n : ℕ) : ℝ) - Real.log ε)) :
    (p.totalDegree : ℝ) ≤ (γ₀ * (1 + Real.log N)) * (1 + Real.log n - Real.log ε) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogN := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  have hlogn := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hlogε := Real.log_neg hε0 hε1
  rw [Nat.cast_mul, Real.log_mul hN_pos.ne' hn_pos.ne'] at hm
  calc (p.totalDegree : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hp
    _ ≤ γ₀ * (1 + (Real.log N + Real.log n) - Real.log ε) := hm
    _ ≤ γ₀ * ((1 + Real.log N) * (1 + Real.log n - Real.log ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hγ₀.le
    _ = (γ₀ * (1 + Real.log N)) * (1 + Real.log n - Real.log ε) := by ring

private lemma one_add_log_sub_log_le_mul_of_ge {n : ℕ} (hn : 0 < n) {ε c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc0 : 0 < c) (hc : c ≤ Real.log n - Real.log ε) :
    1 + Real.log n - Real.log ε ≤ (1 / c + 1) * (Real.log n - Real.log ε) := by
  have hlogn := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hlogε := Real.log_neg hε0 hε1
  have h1 : 1 ≤ (1 / c) * (Real.log n - Real.log ε) := by
    rw [one_div, inv_mul_eq_div]; exact (one_le_div hc0).mpr hc
  linarith

private lemma literal_deg_of_repaired_aux {n : ℕ} (hn : 0 < n) {ε γ₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ₀ : 0 ≤ γ₀) (hcase : 2 ≤ n ∨ ε ≤ 1 / 2) {d : ℝ}
    (hd : d ≤ γ₀ * (1 + Real.log n - Real.log ε)) :
    d ≤ (γ₀ * (1 / Real.log 2 + 1)) * (Real.log n - Real.log ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : Real.log 2 ≤ Real.log n - Real.log ε := by
    rcases hcase with hn2 | hεh
    · have hlogε := Real.log_neg hε0 hε1
      have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      linarith
    · have hlogn := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      have hle : Real.log ε ≤ -Real.log 2 := by
        rw [← Real.log_inv (2 : ℝ)]; exact Real.log_le_log hε0 (by linarith)
      linarith
  exact hd.trans ((mul_le_mul_of_nonneg_left
    (one_add_log_sub_log_le_mul_of_ge hn hε0 hε1 hlog2 hc) hγ₀).trans_eq (by ring))

private lemma sleeve_taylor_real_error {n m N : ℕ} {β ε : ℝ} (hβ : 1 < β)
    {ψ r : Polynomial ℂ} (hψ0 : ψ.eval 0 = 0) (hψ1 : ψ.eval 1 = 1)
    (hψ_im : ∀ k, (ψ.coeff k).im = 0) (hψ_deg : ψ.natDegree = N)
    (hr_deg : r.natDegree ≤ n) (hr_im : ∀ k, (r.coeff k).im = 0)
    (c₀ val : ℝ) (hc₀ : 0 < c₀) (hr0 : r.eval 0 = (c₀ : ℂ)) (hr1 : r.eval 1 = (val : ℂ))
    (hnz : ∀ z : ℂ, ‖z‖ ≤ β → r.eval (ψ.eval z) ≠ 0)
    (hm_err : ((N * n : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε)
    {σ : Type*} (a : σ → ℝ) (P : MvPolynomial σ ℂ)
    (hP_eval : ∀ (U : Set ℂ), IsOpen U → (0 : ℂ) ∈ U → ∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f U → Set.EqOn (Complex.exp ∘ f) (fun z ↦ r.eval (ψ.eval z)) U →
      f 0 = (Real.log c₀ : ℂ) → MvPolynomial.eval (fun i ↦ (a i : ℂ)) P =
        ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ)) :
    |Real.log val - MvPolynomial.eval a (reMvPoly P)| ≤ ε := by
  let g : Polynomial ℂ := r.comp ψ
  have hg_deg : g.natDegree ≤ N * n :=
    (Polynomial.natDegree_comp_le).trans (by rw [mul_comm]; exact Nat.mul_le_mul hψ_deg.le hr_deg)
  have hg_nz : ∀ z : ℂ, ‖z‖ ≤ β → g.eval z ≠ 0 := fun z hz ↦ by
    simpa [g, Polynomial.eval_comp] using hnz z hz
  obtain ⟨f, hf_diff, hf_exp, hf0, hf_err⟩ := exists_log_poly_taylor_bound g hβ hg_nz
  have hf0_real : f 0 = (Real.log c₀ : ℂ) := by
    rw [hf0, show g.eval 0 = (c₀ : ℂ) by simp [g, Polynomial.eval_comp, hψ0, hr0],
      ← Complex.ofReal_log hc₀.le]
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ Metric.ball (0 : ℂ) β := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg ht.1]; exact ht.2.trans_lt hβ
  have hfg_comp : Set.EqOn (Complex.exp ∘ f) (fun z ↦ r.eval (ψ.eval z)) (Metric.ball 0 β) :=
    fun z hz ↦ by simpa [g, Polynomial.eval_comp] using hf_exp hz
  have hre0 : 0 < (r.eval 0).re := by rw [hr0, Complex.ofReal_re]; exact hc₀
  have hrf0 : f 0 = (Real.log (r.eval 0).re : ℂ) := by rw [hf0_real, hr0, Complex.ofReal_re]
  have hreal_log := differentiableOn_log_real_comp_eq Metric.isOpen_ball hIcc hψ0 hre0 hr_im
    hψ_im hf_diff hfg_comp hrf0
  rw [show (r.eval (ψ.eval 1)).re = val by rw [hψ1, hr1, Complex.ofReal_re]] at hreal_log
  have hmv_eq : MvPolynomial.eval a (reMvPoly P) =
      (∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ)).re := by
    rw [eval_reMvPoly]; exact congrArg Complex.re
      (hP_eval _ Metric.isOpen_ball (Metric.mem_ball_self (by linarith)) f
        hf_diff hfg_comp hf0_real)
  rw [hmv_eq, show Real.log val = (f 1).re by rw [hreal_log.2.2, Complex.ofReal_re],
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((hf_err m).trans ?_)
  have hden_pos : 0 < (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
    have : 0 < β - 1 := sub_pos.mpr hβ; positivity
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hg_deg) hden_pos.le).trans hm_err

private lemma two_le_log_ten : (2 : ℝ) < Real.log 10 := by
  have he1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp 2 < (10 : ℝ) := by
    calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 3 * 3 := mul_lt_mul he1 he1.le (Real.exp_pos 1) (by norm_num)
      _ < 10 := by norm_num
  rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) he2

private lemma not_const_approx_at_one_core (σ : Type*)
    (h : ∃ γ : ℝ, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial σ ℝ, (p.totalDegree : ℝ) ≤ γ * (Real.log (1 : ℕ) - Real.log ε) ∧
        ∀ c : ℝ, c = 1 ∨ c = 1 / 10 →
          |Real.log c - MvPolynomial.eval (fun _ ↦ c) p| ≤ ε) : False := by
  obtain ⟨γ, hbound⟩ := h
  obtain ⟨ε, hε0, hε1, hγε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ γ * (-Real.log ε) < 1 := by
    by_cases hγ : 0 < γ
    · let ε : ℝ := max (3 / 4 : ℝ) ((1 + Real.exp (-(1 / (2 * γ)))) / 2)
      have hε0 : 0 < ε := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hexp_lt : Real.exp (-(1 / (2 * γ))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      have hε1 : ε < 1 := max_lt (by norm_num) (by linarith)
      have hlog_gt : -(1 / (2 * γ)) < Real.log ε := by
        rw [← Real.log_exp (-(1 / (2 * γ)))]
        exact Real.log_lt_log (Real.exp_pos _) ((by linarith :
          Real.exp (-(1 / (2 * γ))) < (1 + Real.exp (-(1 / (2 * γ)))) / 2).trans_le
            (le_max_right _ _))
      refine ⟨ε, hε0, hε1, ?_⟩
      calc γ * (-Real.log ε) < γ * (1 / (2 * γ)) := by nlinarith
        _ = 1 / 2 := by field_simp [hγ.ne']
        _ < 1 := by norm_num
    · have hlog : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      exact ⟨3 / 4, by norm_num, by norm_num, by nlinarith [not_lt.mp hγ]⟩
  obtain ⟨p, hp_deg, hp_err⟩ := hbound hε0 hε1
  have hp_lt1 : (p.totalDegree : ℝ) < 1 := by
    rw [Nat.cast_one, Real.log_one, zero_sub] at hp_deg
    exact hp_deg.trans_lt hγε
  have hpC : p = MvPolynomial.C (p.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp (by exact_mod_cast hp_lt1))
  have h1 := hp_err 1 (Or.inl rfl); have h2 := hp_err (1 / 10) (Or.inr rfl)
  rw [hpC, MvPolynomial.eval_C, Real.log_one, zero_sub, abs_neg] at h1
  rw [hpC, MvPolynomial.eval_C, one_div, Real.log_inv] at h2
  have hlog10_le : Real.log 10 ≤ 2 * ε := by linarith [abs_le.mp h1, abs_le.mp h2]
  linarith [two_le_log_ten]

private lemma ofReal_complex_matrix_im_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : ((A.map (Complex.ofRealHom : ℝ →+* ℂ)) i j).im = 0 := by
  simp [Complex.ofRealHom_eq_coe]

private lemma ofReal_complex_matrix_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map (Complex.ofRealHom : ℝ →+* ℂ)).permanent = (A.permanent : ℂ) := by
  simp [Matrix.permanent, Complex.ofRealHom_eq_coe]

private lemma ofReal_complex_matrix_hafnian {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (A.map (Complex.ofRealHom : ℝ →+* ℂ)).hafnian = (A.hafnian : ℂ) :=
  (Matrix.hafnian_map A (Complex.ofRealHom : ℝ →+* ℂ)).trans rfl

end SleeveWrapper

/-! ### 2. Real Matrix Permanent Strip Approximation -/

section PermanentStripApprox

/-- A real square matrix with strictly positive entries has strictly positive permanent. -/
theorem permanent_pos_of_entry_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) : 0 < A.permanent := by
  rw [Matrix.permanent]
  exact Finset.sum_pos (fun σ _ ↦ Finset.prod_pos fun i _ ↦ hA (σ i) i) ⟨1, Finset.mem_univ _⟩

/-- A real square matrix with entries in `[δ, 1]` (`0 < δ`) has strictly positive permanent. -/
theorem permanent_pos_of_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, δ ≤ A i j ∧ A i j ≤ 1) : 0 < A.permanent :=
  permanent_pos_of_entry_pos A fun i j ↦ lt_of_lt_of_le hδ (hA i j).1

/-- Repaired real matrix permanent approximation theorem: for all `0 < δ ≤ 1`, there exists
`γ > 0` such that for all `n > 0` and `0 < ε < 1`, there is a real multivariate polynomial `p` of
total degree at most `γ * (1 + Real.log n - Real.log ε)` approximating `Real.log A.permanent`
within `ε` uniformly over real matrices with entries in `[δ, 1]`. -/
theorem log_permanent_approx_strip_repaired {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ γ > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin n × Fin n) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (1 + Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, δ ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.permanent - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
  · refine ⟨1, zero_lt_one, fun {n} hn {ε} hε0 hε1 ↦
      ⟨MvPolynomial.C (Real.log (n.factorial : ℝ)), const_poly_deg_le _ hn hε0 hε1, fun A hA ↦ ?_⟩⟩
    have hA1 : A = Matrix.of fun _ _ ↦ 1 := by ext i j; exact le_antisymm (hA i j).2 (hA i j).1
    rw [hA1, show (Matrix.of (fun _ _ ↦ (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ).permanent =
      (n.factorial : ℝ) by simp [Matrix.permanent, Fintype.card_perm],
      MvPolynomial.eval_C, sub_self, abs_zero]; exact hε0.le
  · obtain ⟨ρ, ψ, β, γ₀, N, hη0, hηs, hρ0, hre, him, hN1, hdψ, hβ1, hγ₀, hψ0, hψ1, hψi, hdl, hst⟩ :=
      exists_sleeve_strip_matrix_data hδ0 hδ_lt
    refine ⟨γ₀ * (1 + Real.log N), by positivity, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
    obtain ⟨m, hm_deg, hm_err⟩ := hdl (mul_pos hN1 hn) hε0 hε1
    have hp_deg := (totalDegree_reMvPoly_le _).trans (totalDegree_permSleeveTaylorMvPoly_le ψ n m)
    refine ⟨reMvPoly (permSleeveTaylorMvPoly ψ n m),
      approx_deg_mul_constant_le hp_deg hN1 hn hε0 hε1 hγ₀ hm_deg, fun A hA ↦ ?_⟩
    let A_C : Matrix (Fin n) (Fin n) ℂ := A.map (Complex.ofRealHom : ℝ →+* ℂ)
    have hA_eq : (fun idx : Fin n × Fin n ↦ (A idx.1 idx.2 : ℂ)) = fun p ↦ A_C p.1 p.2 := by
      funext idx; simp [A_C, Complex.ofRealHom_eq_coe]
    refine sleeve_taylor_real_error (ψ := ψ) (r := permInterpPoly A_C) hβ1 hψ0 hψ1 hψi hdψ
      (natDegree_permInterpPoly_le A_C)
      (im_coeff_permInterpPoly_eq_zero (ofReal_complex_matrix_im_zero A)) (n.factorial : ℝ)
      A.permanent (by exact_mod_cast Nat.factorial_pos n)
      (by rw [permInterpPoly_eval_zero, Complex.ofReal_natCast])
      ((permInterpPoly_eval_one A_C).trans (ofReal_complex_matrix_permanent A)) (fun z hz ↦ ?_)
      hm_err (fun idx : Fin n × Fin n ↦ A idx.1 idx.2) (permSleeveTaylorMvPoly ψ n m)
      (fun _ hU h0 _ hf hfg hf0 ↦ by
        rw [hA_eq]; exact eval_permSleeveTaylorMvPoly hψ0 A_C hU h0 hf hfg hf0)
    rw [permInterpPoly_eval]
    refine permanent_ne_zero_of_strip hη0 (by linarith : 1 - δ / 2 < 1) _ fun i j ↦ ?_
    have hbd := complex_interp_strip_bound (u := 1 - δ) (b := δ / 2) (η := 1 - δ / 2)
      (a := A i j) (hst z hz) hρ0 hre him (by ring)
      (abs_le.mpr ⟨by linarith [(hA i j).1], by linarith [(hA i j).2]⟩)
    simpa [A_C, allOnesMatrix_apply, Complex.ofRealHom_eq_coe, abs_sub_comm] using hbd

/-- Literal logarithmic degree bound `γ * (Real.log n - Real.log ε)` for real matrix
permanents whenever `2 ≤ n ∨ ε ≤ 1 / 2`. -/
theorem log_permanent_approx_strip {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ γ > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 → (2 ≤ n ∨ ε ≤ 1 / 2) →
      ∃ p : MvPolynomial (Fin n × Fin n) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, δ ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.permanent - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  obtain ⟨γ₀, hγ₀, h⟩ := log_permanent_approx_strip_repaired hδ0 hδ1
  refine ⟨γ₀ * (1 / Real.log 2 + 1), by positivity, fun {n} hn {ε} hε0 hε1 hc ↦ ?_⟩
  obtain ⟨p, hd, he⟩ := h hn hε0 hε1
  exact ⟨p, literal_deg_of_repaired_aux hn hε0 hε1 hγ₀.le hc hd, he⟩

/-- Verbatim specialization of `log_permanent_approx_strip` for `n ≥ 2`. -/
theorem log_permanent_approx_strip_two_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ γ > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin n × Fin n) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, δ ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.permanent - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  obtain ⟨γ, hγ, h⟩ := log_permanent_approx_strip hδ0 hδ1
  exact ⟨γ, hγ, fun {n} hn {ε} hε0 hε1 ↦ h (by omega) hε0 hε1 (Or.inl hn)⟩

/-- Counterexample showing that the literal bound `deg p ≤ γ * (Real.log n - Real.log ε)` fails at
`n = 1` as `ε → 1⁻` for `δ = 1 / 10`. -/
theorem not_log_permanent_approx_strip_at_one :
    ¬ ∃ γ > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin 1 × Fin 1) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log (1 : ℕ) - Real.log ε) ∧
        ∀ A : Matrix (Fin 1) (Fin 1) ℝ, (∀ i j, (1 / 10 : ℝ) ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.permanent - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  rintro ⟨γ, _, h⟩
  refine not_const_approx_at_one_core (Fin 1 × Fin 1) ⟨γ, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_err⟩ := h hε0 hε1; refine ⟨p, hp_deg, fun c hc ↦ ?_⟩
  have hc_bd : (1 / 10 : ℝ) ≤ c ∧ c ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  simpa [Matrix.permanent_unique] using hp_err (Matrix.of fun _ _ ↦ c) fun _ _ ↦ hc_bd

end PermanentStripApprox

/-! ### 3. Real Symmetric Hafnian Strip Approximation -/

section HafnianStripApprox

/-- A `2n × 2n` real matrix with strictly positive off-diagonal entries has strictly positive
hafnian. -/
theorem hafnian_pos_of_entry_pos {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hA : ∀ i j, 0 < A i j) : 0 < A.hafnian := by
  rw [Matrix.hafnian_def]
  have hne : (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * n)))).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_univ, TauCeti.card_perfectMatching _ (Fintype.card_fin _)]
      exact Nat.doubleFactorial_pos _)
  exact Finset.sum_pos (fun ν _ ↦ Finset.prod_pos fun e _ ↦ by
    rw [Matrix.hafnianPairWeight_def]
    exact hA _ _) hne

/-- A `2n × 2n` real matrix with entries in `[δ, 1]` (`0 < δ`) has strictly positive hafnian. -/
theorem hafnian_pos_of_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hA : ∀ i j, δ ≤ A i j ∧ A i j ≤ 1) :
    0 < A.hafnian :=
  hafnian_pos_of_entry_pos A fun i j ↦ lt_of_lt_of_le hδ (hA i j).1

/-- Repaired real symmetric hafnian approximation theorem: for all `0 < δ ≤ 1`, there exists
`γ > 0` such that for all `n > 0` and `0 < ε < 1`, there is a real multivariate polynomial `p` of
total degree at most `γ * (1 + Real.log n - Real.log ε)` approximating `Real.log A.hafnian`
within `ε` uniformly over `2n × 2n` real symmetric matrices with entries in `[δ, 1]`. -/
theorem log_hafnian_approx_strip_repaired {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ γ > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (1 + Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, A.IsSymm →
          (∀ i j, δ ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.hafnian - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
  · refine ⟨1, zero_lt_one, fun {n} hn {ε} hε0 hε1 ↦
      ⟨MvPolynomial.C (Real.log (((2 * n - 1)‼ : ℕ) : ℝ)), const_poly_deg_le _ hn hε0 hε1,
        fun A _ hA ↦ ?_⟩⟩
    have hA1 : A = Matrix.of fun _ _ ↦ 1 := by ext i j; exact le_antisymm (hA i j).2 (hA i j).1
    rw [hA1, Matrix.hafnian_allOnes_eq_doubleFactorial n, MvPolynomial.eval_C, sub_self, abs_zero]
    exact hε0.le
  · obtain ⟨ρ, ψ, β, γ₀, N, hη0, hηs, hρ0, hre, him, hN1, hdψ, hβ1, hγ₀, hψ0, hψ1, hψi, hdl, hst⟩ :=
      exists_sleeve_strip_matrix_data hδ0 hδ_lt
    refine ⟨γ₀ * (1 + Real.log N), by positivity, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
    obtain ⟨m, hm_deg, hm_err⟩ := hdl (mul_pos hN1 hn) hε0 hε1
    have hp_deg := (totalDegree_reMvPoly_le _).trans (totalDegree_hafSleeveTaylorMvPoly_le ψ n m)
    refine ⟨reMvPoly (hafSleeveTaylorMvPoly ψ n m),
      approx_deg_mul_constant_le hp_deg hN1 hn hε0 hε1 hγ₀ hm_deg, fun A hAsymm hA ↦ ?_⟩
    let A_C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := A.map (Complex.ofRealHom : ℝ →+* ℂ)
    have hA_eq : (fun idx : Fin (2 * n) × Fin (2 * n) ↦ (A idx.1 idx.2 : ℂ)) =
        fun p ↦ A_C p.1 p.2 := by funext idx; simp [A_C, Complex.ofRealHom_eq_coe]
    refine sleeve_taylor_real_error (ψ := ψ) (r := hafInterpPoly A_C) hβ1 hψ0 hψ1 hψi hdψ
      (natDegree_hafInterpPoly_le A_C)
      (im_coeff_hafInterpPoly_eq_zero (ofReal_complex_matrix_im_zero A))
      (((2 * n - 1)‼ : ℕ) : ℝ) A.hafnian (by exact_mod_cast Nat.doubleFactorial_pos (2 * n - 1))
      (by rw [hafInterpPoly_eval_zero, Complex.ofReal_natCast])
      ((hafInterpPoly_eval_one A_C).trans (ofReal_complex_matrix_hafnian A)) (fun z hz ↦ ?_)
      hm_err (fun idx : Fin (2 * n) × Fin (2 * n) ↦ A idx.1 idx.2) (hafSleeveTaylorMvPoly ψ n m)
      (fun _ hU h0 _ hf hfg hf0 ↦ by
        rw [hA_eq]; exact eval_hafSleeveTaylorMvPoly hψ0 A_C hU h0 hf hfg hf0)
    rw [hafInterpPoly_eval]
    have hsymm : (allOnesMatrix (2 * n) + ψ.eval z • (A_C - allOnesMatrix (2 * n))).IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, allOnesMatrix_apply, A_C, Matrix.map_apply, hAsymm.apply i j]
    refine hafnian_ne_zero_of_strip hη0 (by linarith : 1 - δ / 2 < 1) _ hsymm fun i j ↦ ?_
    have hbd := complex_interp_strip_bound (u := 1 - δ) (b := δ / 2) (η := 1 - δ / 2)
      (a := A i j) (hst z hz) hρ0 hre him (by ring)
      (abs_le.mpr ⟨by linarith [(hA i j).1], by linarith [(hA i j).2]⟩)
    simpa [A_C, allOnesMatrix_apply, Complex.ofRealHom_eq_coe, abs_sub_comm] using hbd

/-- Literal logarithmic degree bound `γ * (Real.log n - Real.log ε)` for real symmetric
matrix hafnians whenever `2 ≤ n ∨ ε ≤ 1 / 2`. -/
theorem log_hafnian_approx_strip {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ γ > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 → (2 ≤ n ∨ ε ≤ 1 / 2) →
      ∃ p : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, A.IsSymm →
          (∀ i j, δ ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.hafnian - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  obtain ⟨γ₀, hγ₀, h⟩ := log_hafnian_approx_strip_repaired hδ0 hδ1
  refine ⟨γ₀ * (1 / Real.log 2 + 1), by positivity, fun {n} hn {ε} hε0 hε1 hc ↦ ?_⟩
  obtain ⟨p, hd, he⟩ := h hn hε0 hε1
  exact ⟨p, literal_deg_of_repaired_aux hn hε0 hε1 hγ₀.le hc hd, he⟩

/-- Verbatim specialization of `log_hafnian_approx_strip` for `n ≥ 2`. -/
theorem log_hafnian_approx_strip_two_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ γ > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, A.IsSymm →
          (∀ i j, δ ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.hafnian - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  obtain ⟨γ, hγ, h⟩ := log_hafnian_approx_strip hδ0 hδ1
  exact ⟨γ, hγ, fun {n} hn {ε} hε0 hε1 ↦ h (by omega) hε0 hε1 (Or.inl hn)⟩

/-- Counterexample showing that the literal bound `deg p ≤ γ * (Real.log n - Real.log ε)` fails at
`n = 1` as `ε → 1⁻` for symmetric `2 × 2` hafnians at `δ = 1 / 10`. -/
theorem not_log_hafnian_approx_strip_at_one :
    ¬ ∃ γ > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin (2 * 1) × Fin (2 * 1)) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log (1 : ℕ) - Real.log ε) ∧
        ∀ A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ, A.IsSymm →
          (∀ i j, (1 / 10 : ℝ) ≤ A i j ∧ A i j ≤ 1) →
          |Real.log A.hafnian - MvPolynomial.eval (fun idx ↦ A idx.1 idx.2) p| ≤ ε := by
  rintro ⟨γ, _, h⟩
  refine not_const_approx_at_one_core (Fin (2 * 1) × Fin (2 * 1)) ⟨γ, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_err⟩ := h hε0 hε1; refine ⟨p, hp_deg, fun c hc ↦ ?_⟩
  have hc_bd : (1 / 10 : ℝ) ≤ c ∧ c ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  have hsymm : (Matrix.of (fun _ _ : Fin (2 * 1) ↦ c)).IsSymm := by ext i j; rfl
  have hhaf : (Matrix.of (fun _ _ : Fin (2 * 1) ↦ c)).hafnian = c :=
    Matrix.hafnian_fin_two _ hsymm
  simpa [hhaf] using hp_err (Matrix.of fun _ _ ↦ c) hsymm fun _ _ ↦ hc_bd

end HafnianStripApprox

/-! ### 4. Real Tensor Multidimensional Permanent Strip Approximation -/

section MultipermStripApprox

/-- Monotonicity bound: `etaStrip d ≤ 1` for every `d ≥ 2`. -/
theorem etaStrip_le_one {d : ℕ} (hd : 2 ≤ d) : etaStrip d ≤ 1 := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < π / (4 * ((d : ℝ) - 1)) :=
    div_pos Real.pi_pos (mul_pos (by norm_num) (by linarith))
  have hle : π / (4 * ((d : ℝ) - 1)) ≤ π / 4 :=
    div_le_div_of_nonneg_left Real.pi_nonneg (by positivity) (by linarith)
  rw [etaStrip_def]
  exact (Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle).trans_eq Real.tan_pi_div_four

/-- For `d ≥ 3`, `etaStrip d ≤ Real.sqrt 2 - 1`. -/
theorem etaStrip_le_sqrt_two_sub_one_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    etaStrip d ≤ Real.sqrt 2 - 1 := by
  rw [← etaStrip_two_three_four.2.1, etaStrip_def, etaStrip_def]
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < π / (4 * ((d : ℝ) - 1)) :=
    div_pos Real.pi_pos (mul_pos (by norm_num) (by linarith))
  have hle : π / (4 * ((d : ℝ) - 1)) ≤ π / (4 * (((3 : ℕ) : ℝ) - 1)) := by
    refine div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num) ?_; norm_num; linarith
  have hlt3 : π / (4 * (((3 : ℕ) : ℝ) - 1)) < π / 2 := by norm_num; linarith [Real.pi_pos]
  exact Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos], hle.trans_lt hlt3⟩ ⟨by linarith [Real.pi_pos], hlt3⟩ hle

/-- For `1 ≤ d`, a real hypermatrix with strictly positive entries has strictly positive
multidimensional permanent. -/
theorem multiperm_pos_of_entry_pos {d n : ℕ} (hd : 1 ≤ d) (A : Hypermatrix d (Fin n) ℝ)
    (hA : ∀ idx, 0 < A idx) : 0 < A.permanent := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Hypermatrix.permanent_succ_eq_sum_perm]
  exact Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦ hA _) Finset.univ_nonempty

/-- Any real `d`-hypermatrix (`d ≥ 2`) satisfying `|1 - A idx| ≤ η < etaStrip d` has strictly
positive multidimensional permanent. -/
theorem multiperm_pos_of_dist_one_lt_etaStrip {d n : ℕ} (hd : 2 ≤ d) {η : ℝ}
    (hη : η < etaStrip d) (A : Hypermatrix d (Fin n) ℝ) (hA : ∀ idx, |1 - A idx| ≤ η) :
    0 < A.permanent := by
  refine multiperm_pos_of_entry_pos (by omega : 1 ≤ d) A fun idx ↦ ?_
  have h1 : η < 1 := hη.trans_le (etaStrip_le_one hd); linarith [(abs_le.mp (hA idx)).2]

/-- Repaired real tensor multidimensional permanent approximation theorem: for `d ≥ 2` and
`0 ≤ η < etaStrip d`, there exists `γ > 0` such that for all `n > 0` and `0 < ε < 1`, there is a
real multivariate polynomial `p` of total degree at most `γ * (1 + Real.log n - Real.log ε)`
approximating `Real.log A.permanent` within `ε` uniformly over real hypermatrices with
`|1 - A idx| ≤ η`. -/
theorem log_multiperm_approx_strip_repaired {d : ℕ} (hd : 2 ≤ d) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < etaStrip d) :
    ∃ γ > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin d → Fin n) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (1 + Real.log n - Real.log ε) ∧
        ∀ A : Hypermatrix d (Fin n) ℝ, (∀ idx, |1 - A idx| ≤ η) →
          |Real.log A.permanent - MvPolynomial.eval A p| ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · refine ⟨1, zero_lt_one, fun {n} hn {ε} hε0 hε1 ↦
      ⟨MvPolynomial.C (Real.log ((n.factorial : ℝ) ^ (d - 1))), const_poly_deg_le _ hn hε0 hε1,
        fun A hA ↦ ?_⟩⟩
    have hA1 : A = fun _ ↦ 1 := by
      funext idx; linarith [abs_eq_zero.mp (le_antisymm (hA idx) (abs_nonneg _))]
    rw [hA1, Hypermatrix.permanent_const_one hd1, MvPolynomial.eval_C, sub_self, abs_zero]
    exact hε0.le
  · let η' : ℝ := (η + etaStrip d) / 2
    have hη'0 : 0 ≤ η' := by dsimp [η']; linarith
    have hη'_lt : η' < etaStrip d := by dsimp [η']; linarith
    obtain ⟨_, hτ_pos, _, _⟩ := stripTau_pos_and_lt hd hη'0 hη'_lt
    obtain ⟨ρ, ψ, β, N, hρ0, _, hρ_re, hρ_im, hN14, hdegψ, hβ1, hψ0, hψ1, hψ_im, hstrip⟩ :=
      exists_sleeve_strip_poly hη_pos (by dsimp [η']; linarith : 0 < η' - η) hτ_pos
    have hN1 : 1 ≤ N := le_trans (by decide) hN14
    obtain ⟨γ₀, hγ₀, hdeg_le⟩ := Real.exists_nat_le_gamma_one_add_log_sub_log hβ1
    refine ⟨γ₀ * (1 + Real.log N), by positivity, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
    obtain ⟨m, hm_deg, hm_err⟩ := hdeg_le (mul_pos hN1 hn) hε0 hε1
    have hp_deg :=
      (totalDegree_reMvPoly_le _).trans (totalDegree_multipermSleeveTaylorMvPoly_le ψ d n m)
    refine ⟨reMvPoly (multipermSleeveTaylorMvPoly ψ d n m),
      approx_deg_mul_constant_le hp_deg hN1 hn hε0 hε1 hγ₀ hm_deg, fun A hA ↦ ?_⟩
    let A_C : Hypermatrix d (Fin n) ℂ := fun idx ↦ (A idx : ℂ)
    have hc₀_eq : (((n.factorial : ℝ) ^ (d - 1) : ℝ) : ℂ) = (n.factorial : ℂ) ^ (d - 1) := by
      push_cast; rfl
    have hA_eq : (A.permanent : ℂ) = A_C.permanent :=
      (Hypermatrix.permanent_map (Complex.ofRealHom : ℝ →+* ℂ) A).symm
    refine sleeve_taylor_real_error (ψ := ψ) (r := multipermInterpPoly A_C) hβ1 hψ0 hψ1 hψ_im
      hdegψ (natDegree_multipermInterpPoly_le A_C)
      (im_coeff_multipermInterpPoly_eq_zero (fun _ ↦ Complex.ofReal_im _))
      ((n.factorial : ℝ) ^ (d - 1)) A.permanent (by positivity)
      (by rw [multipermInterpPoly_eval_zero hd1, hc₀_eq])
      ((multipermInterpPoly_eval_one A_C).trans hA_eq.symm) (fun z hz ↦ ?_) hm_err A
      (multipermSleeveTaylorMvPoly ψ d n m)
      (fun _ hU h0 _ hf hfg hf0 ↦
        eval_multipermSleeveTaylorMvPoly hψ0 hd1 A_C hU h0 hf hfg hf0)
    rw [multipermInterpPoly_eval]
    refine multiperm_ne_zero_of_strip hd hη'0 hη'_lt _ fun idx ↦ ?_
    have hbd := complex_interp_strip_bound (u := η) (b := η' - η) (η := η') (a := A idx)
      (hstrip z hz) hρ0 hρ_re hρ_im (by ring) (by rw [abs_sub_comm]; exact hA idx)
    simpa [A_C, Hypermatrix.allOnesTensor_apply, abs_sub_comm] using hbd

/-- Literal logarithmic degree bound `γ * (Real.log n - Real.log ε)` for real tensor
multidimensional permanents (`2 ≤ d`) whenever `2 ≤ n ∨ ε ≤ 1 / 2`. -/
theorem log_multiperm_approx_strip {d : ℕ} (hd : 2 ≤ d) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < etaStrip d) :
    ∃ γ > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 → (2 ≤ n ∨ ε ≤ 1 / 2) →
      ∃ p : MvPolynomial (Fin d → Fin n) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Hypermatrix d (Fin n) ℝ, (∀ idx, |1 - A idx| ≤ η) →
          |Real.log A.permanent - MvPolynomial.eval A p| ≤ ε := by
  obtain ⟨γ₀, hγ₀, h⟩ := log_multiperm_approx_strip_repaired hd hη0 hη
  refine ⟨γ₀ * (1 / Real.log 2 + 1), by positivity, fun {n} hn {ε} hε0 hε1 hc ↦ ?_⟩
  obtain ⟨p, hd, he⟩ := h hn hε0 hε1
  exact ⟨p, literal_deg_of_repaired_aux hn hε0 hε1 hγ₀.le hc hd, he⟩

/-- When `d ≥ 3`, the literal logarithmic degree bound `γ * (Real.log n - Real.log ε)` holds
unconditionally for all `n > 0` and all `0 < ε < 1`, because `etaStrip d ≤ √2 - 1 < 1 / 2`. -/
theorem log_multiperm_approx_strip_of_three_le {d : ℕ} (hd : 3 ≤ d) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < etaStrip d) :
    ∃ γ > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin d → Fin n) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Hypermatrix d (Fin n) ℝ, (∀ idx, |1 - A idx| ≤ η) →
          |Real.log A.permanent - MvPolynomial.eval A p| ≤ ε := by
  obtain ⟨γ₀, hγ₀, h⟩ := log_multiperm_approx_strip_repaired (by omega : 2 ≤ d) hη0 hη
  let c₀ : ℝ := min (Real.log 2) (-Real.log (7 / 10))
  have hc₀_pos : 0 < c₀ :=
    lt_min (Real.log_pos (by norm_num)) (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)))
  refine ⟨γ₀ * (1 / c₀ + 1), by positivity, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
  by_cases hcase : n = 1 ∧ 7 / 10 ≤ ε
  · rcases hcase with ⟨rfl, hε_ge⟩
    refine ⟨0, ?_, fun A hA ↦ ?_⟩
    · have hlogε := Real.log_neg hε0 hε1
      simp only [MvPolynomial.totalDegree_zero, Nat.cast_zero, Nat.cast_one, Real.log_one, zero_sub]
      exact mul_nonneg (by positivity) (neg_nonneg.mpr hlogε.le)
    · rw [map_zero, sub_zero, Hypermatrix.permanent_fin_one]
      let a : ℝ := A (fun _ ↦ 0)
      have hsqrt : Real.sqrt 2 < 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hη_half : η < 1 / 2 :=
        hη.trans_le ((etaStrip_le_sqrt_two_sub_one_of_three_le hd).trans (by linarith))
      have ha_bd := abs_le.mp (hA (fun _ ↦ 0))
      have hlog_lo : -Real.log 2 < Real.log a := by
        rw [← Real.log_inv (2 : ℝ)]; exact Real.log_lt_log (by norm_num) (by linarith)
      have hlog_hi : Real.log a < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
      have hlog2_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
      have habs : |Real.log a| < Real.log 2 := abs_lt.mpr ⟨hlog_lo, hlog_hi⟩
      linarith
  · obtain ⟨p, hp_deg, hp_err⟩ := h hn hε0 hε1
    have hge_c₀ : c₀ ≤ Real.log n - Real.log ε := by
      rcases lt_or_ge n 2 with hn_lt | hn2
      · have hn1 : n = 1 := by omega
        have hε_lt : ε < 7 / 10 := not_le.mp fun hge ↦ hcase ⟨hn1, hge⟩
        subst hn1; have hlogε := Real.log_lt_log hε0 hε_lt
        rw [Nat.cast_one, Real.log_one, zero_sub]; exact (min_le_right _ _).trans (by linarith)
      · have hlogε := Real.log_neg hε0 hε1
        have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
        exact (min_le_left _ _).trans (by linarith)
    exact ⟨p, hp_deg.trans ((mul_le_mul_of_nonneg_left
      (one_add_log_sub_log_le_mul_of_ge hn hε0 hε1 hc₀_pos hge_c₀) hγ₀.le).trans_eq (by ring)),
      hp_err⟩

/-- Counterexample showing that the literal bound `deg p ≤ γ * (Real.log n - Real.log ε)` fails at
`d = 2, n = 1` as `ε → 1⁻` for `η = 9 / 10 < etaStrip 2 = 1` (for every `γ : ℝ`). -/
theorem not_log_multiperm_approx_strip_dim_two_at_one :
    ¬ ∃ γ : ℝ, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin 2 → Fin 1) ℝ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log (1 : ℕ) - Real.log ε) ∧
        ∀ A : Hypermatrix 2 (Fin 1) ℝ, (∀ idx, |1 - A idx| ≤ (9 / 10 : ℝ)) →
          |Real.log A.permanent - MvPolynomial.eval A p| ≤ ε := by
  rintro ⟨γ, h⟩
  refine not_const_approx_at_one_core (Fin 2 → Fin 1) ⟨γ, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_err⟩ := h hε0 hε1; refine ⟨p, hp_deg, fun c hc ↦ ?_⟩
  have hc_bd : |1 - c| ≤ (9 / 10 : ℝ) := by rcases hc with rfl | rfl <;> norm_num
  simpa using hp_err (fun _ ↦ c) fun _ ↦ hc_bd

end MultipermStripApprox

end Papers.arxiv_1601_07518
