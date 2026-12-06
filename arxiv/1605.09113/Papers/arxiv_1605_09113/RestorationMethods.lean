module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Feng Pang and Yuping Duan,
   "Primal-dual method to the minimized surface regularization for image restoration",
   arXiv:1605.09113v1 (Image_restoration_by_Pang_.tex), https://arxiv.org/abs/1605.09113v1.
   Original paper copyright (c) 2016 Zhi-Feng Pang and Yuping Duan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1605_09113.PrimalDual

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Numerical Restoration Schemes, Linear-Stretch Normalization, and ROF Degeneracy

Section 3 of Zhi-Feng Pang and Yuping Duan, *"Primal-dual method to the minimized surface
regularization for image restoration"* (`arXiv:1605.09113v1`,
`Image_restoration_by_Pang_.tex`, lines 379–514):

1. **Image preprocessing, relative stopping criterion, and SNR metric (lines 380–430)**:
   - `[0, 255]` linear-stretch normalization (`Papers.arxiv_1605_09113.linearStretch`,
     `Papers.arxiv_1605_09113.linearStretch_mem_Icc`,
     `Papers.arxiv_1605_09113.exists_linearStretch_eq_zero_and_255`), guarded relative stopping
     predicate (`Papers.arxiv_1605_09113.SatisfiesRelativeStop`), and decibel SNR metric with
     strict error monotonicity (`Papers.arxiv_1605_09113.signalToNoiseRatio`,
     `Papers.arxiv_1605_09113.signalToNoiseRatio_mono_error`).
2. **Discrete Euler–Lagrange operator and Time Marching Method (Equation `(11)`, line 432)**:
   - Discrete surface flux (`Papers.arxiv_1605_09113.discreteFlux`), nonlinear divergence operator
     $E_\alpha^{\mathrm{disc}}(u) = \mathrm{div}(\nabla u / \sqrt{|\nabla u|^2 + \alpha})$
     (`Papers.arxiv_1605_09113.discreteEulerLagrangeOp`), exact Fréchet gradient
     $\nabla \mathcal{E}(u) = \lambda K_k^*(K_k u - f) - E_\alpha^{\mathrm{disc}}(u)$
     (`Papers.arxiv_1605_09113.hasGradientAt_discreteRestorationEnergy`,
     `Papers.arxiv_1605_09113.gradient_discreteRestorationEnergy`), CFL energy-descent bound for
     the Time Marching Method (`Papers.arxiv_1605_09113.timeMarchingStep`,
     `Papers.arxiv_1605_09113.discreteRestorationEnergy_timeMarchingStep_le`), and literal sign
     blow-up counterexample (`Papers.arxiv_1605_09113.literal_timeMarching_blowup_counterexample`).
3. **Lagged-diffusivity Fixed Point Method (Equation `(12)`, lines 433–436) and $\alpha = 0$
   degeneracy (line 491)**:
   - Lagged-diffusivity operator $L_\alpha(u^k)$ (`Papers.arxiv_1605_09113.laggedDiffusivityOp`),
     SPD and unique solvability of $\lambda K_k^* K_k + L_\alpha(u^k)$
     (`Papers.arxiv_1605_09113.fpmSystemCLM`, `Papers.arxiv_1605_09113.isPositive_fpmSystemCLM`,
     `Papers.arxiv_1605_09113.inner_fpmSystemCLM_pos`,
     `Papers.arxiv_1605_09113.existsUnique_fpmSystem_solution`), literal $+\mathrm{div}$ sign
     counterexample (`Papers.arxiv_1605_09113.literal_fpm_sign_not_posDef_counterexample`), and
     flat-region denominator degeneracy at $\alpha = 0$ vs. global convergence of the primal–dual
     ROF solver (`Papers.arxiv_1605_09113.diffusivityDenom_eq_zero_at_zero_alpha_iff`,
     `Papers.arxiv_1605_09113.tendsto_repairedPrimalDual_zero_alpha_rof`).

## Main declarations

* `Papers.arxiv_1605_09113.imageMin`, `Papers.arxiv_1605_09113.imageMax`,
  `Papers.arxiv_1605_09113.linearStretch`, `Papers.arxiv_1605_09113.linearStretch_mem_Icc`,
  `Papers.arxiv_1605_09113.exists_linearStretch_eq_zero_and_255`,
  `Papers.arxiv_1605_09113.SatisfiesRelativeStop`,
  `Papers.arxiv_1605_09113.satisfiesRelativeStop_nonvacuity_witness`,
  `Papers.arxiv_1605_09113.signalToNoiseRatio`,
  `Papers.arxiv_1605_09113.signalToNoiseRatio_mono_error`
* `Papers.arxiv_1605_09113.discreteFlux`, `Papers.arxiv_1605_09113.discreteEulerLagrangeOp`,
  `Papers.arxiv_1605_09113.hasGradientAt_discreteRestorationEnergy`,
  `Papers.arxiv_1605_09113.gradient_discreteRestorationEnergy`,
  `Papers.arxiv_1605_09113.timeMarchingStep`, `Papers.arxiv_1605_09113.timeMarchingIter`,
  `Papers.arxiv_1605_09113.discreteRestorationEnergy_timeMarchingStep_le`,
  `Papers.arxiv_1605_09113.literalTimeMarchingStep`,
  `Papers.arxiv_1605_09113.literal_timeMarching_blowup_counterexample`
* `Papers.arxiv_1605_09113.laggedDiffusivityOp`, `Papers.arxiv_1605_09113.fpmSystemCLM`,
  `Papers.arxiv_1605_09113.isPositive_fpmSystemCLM`,
  `Papers.arxiv_1605_09113.inner_fpmSystemCLM_pos`,
  `Papers.arxiv_1605_09113.existsUnique_fpmSystem_solution`,
  `Papers.arxiv_1605_09113.literal_fpm_sign_not_posDef_counterexample`
* `Papers.arxiv_1605_09113.diffusivityDenom`,
  `Papers.arxiv_1605_09113.diffusivityDenom_eq_zero_at_zero_alpha_iff`,
  `Papers.arxiv_1605_09113.tendsto_repairedPrimalDual_zero_alpha_rof`

## Source correspondence

* Stopping criterion and `[0, 255]` linear-stretch formula (lines 380–382):
  `Papers.arxiv_1605_09113.SatisfiesRelativeStop`, `Papers.arxiv_1605_09113.linearStretch`,
  `Papers.arxiv_1605_09113.linearStretch_mem_Icc`,
  `Papers.arxiv_1605_09113.exists_linearStretch_eq_zero_and_255`.
* SNR metric and TMM `(11)` / FPM `(12)` update equations (lines 430–436):
  `Papers.arxiv_1605_09113.signalToNoiseRatio`, `Papers.arxiv_1605_09113.discreteEulerLagrangeOp`,
  `Papers.arxiv_1605_09113.hasGradientAt_discreteRestorationEnergy`,
  `Papers.arxiv_1605_09113.timeMarchingStep`,
  `Papers.arxiv_1605_09113.discreteRestorationEnergy_timeMarchingStep_le`,
  `Papers.arxiv_1605_09113.fpmSystemCLM`, `Papers.arxiv_1605_09113.isPositive_fpmSystemCLM`,
  `Papers.arxiv_1605_09113.inner_fpmSystemCLM_pos`,
  `Papers.arxiv_1605_09113.existsUnique_fpmSystem_solution`,
  `Papers.arxiv_1605_09113.literal_timeMarching_blowup_counterexample`,
  `Papers.arxiv_1605_09113.literal_fpm_sign_not_posDef_counterexample`.
* Degeneracy at $\alpha = 0$ (ROF limit, line 491):
  `Papers.arxiv_1605_09113.diffusivityDenom_eq_zero_at_zero_alpha_iff`,
  `Papers.arxiv_1605_09113.tendsto_repairedPrimalDual_zero_alpha_rof`.

## Formalization notes

In Section 3 (Equations `(11)`–`(12)`, lines 432–436), the displayed Time Marching update `(11)`
$\frac{u^{k+1} - u^k}{\mathrm{dt}} = \lambda K^T(K u^k - f) - E_\alpha(u^k)$ omits a minus sign on
the right-hand side (since $\nabla \mathcal{E}(u) = \lambda K^T(K u - f) - E_\alpha(u)$, the literal
equation performs forward-Euler gradient ascent rather than gradient descent; see
`Papers.arxiv_1605_09113.literal_timeMarching_blowup_counterexample`), and the displayed Fixed Point
Method `(12)` $(\lambda K^T K + E_\alpha(u^k)) u^{k+1} = \lambda K^T f$ writes $+ E_\alpha(u^k)$
where the symmetric positive definite lagged-diffusivity matrix noted on line 436 requires
$- \mathrm{div}(\frac{\nabla \cdot}{\sqrt{|\nabla u^k|^2 + \alpha}})$ (since $(\nabla)^* =
-\mathrm{div}$; see `Papers.arxiv_1605_09113.literal_fpm_sign_not_posDef_counterexample`). Both
standard schemes (`Papers.arxiv_1605_09113.timeMarchingStep` and
`Papers.arxiv_1605_09113.fpmSystemCLM`) and the literal sign counterexamples are formalized here;
see `README.md#formalization-notes`.
-/

public section

open Filter Optimization Set Topology
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_1605_09113

/-! ### 1. Linear-Stretch Normalization to `[0, 255]`, Stopping Criterion, and SNR -/

/-- Minimum pixel intensity $\min_{q} \bar{f}_q$ of a discrete $N \times N$ image (`[NeZero N]`). -/
noncomputable def imageMin {N : ℕ} [NeZero N] (u : ImageSpace N) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun q ↦ u.ofLp q)

/-- Maximum pixel intensity $\max_{q} \bar{f}_q$ of a discrete $N \times N$ image (`[NeZero N]`). -/
noncomputable def imageMax {N : ℕ} [NeZero N] (u : ImageSpace N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun q ↦ u.ofLp q)

/-- Definitional formula for `Papers.arxiv_1605_09113.imageMin`. -/
theorem imageMin_def {N : ℕ} [NeZero N] (u : ImageSpace N) :
    imageMin u = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ u.ofLp q) := by rfl

/-- Definitional formula for `Papers.arxiv_1605_09113.imageMax`. -/
theorem imageMax_def {N : ℕ} [NeZero N] (u : ImageSpace N) :
    imageMax u = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ u.ofLp q) := by rfl

/-- Every pixel intensity lies between `imageMin u` and `imageMax u`. -/
theorem imageMin_le_and_le_imageMax {N : ℕ} [NeZero N] (u : ImageSpace N) (q : Grid2D N) :
    imageMin u ≤ u.ofLp q ∧ u.ofLp q ≤ imageMax u :=
  ⟨Finset.inf'_le _ (Finset.mem_univ q), Finset.le_sup' (fun r ↦ u.ofLp r) (Finset.mem_univ q)⟩

/-- `imageMin u < imageMax u` holds if and only if `u` is non-constant (`discreteGrad N u ≠ 0`). -/
theorem imageMin_lt_imageMax_iff_discreteGrad_ne_zero {N : ℕ} [NeZero N] (u : ImageSpace N) :
    imageMin u < imageMax u ↔ discreteGrad N u ≠ 0 := by
  have hle : imageMin u ≤ imageMax u :=
    (imageMin_le_and_le_imageMax u (0, 0)).1.trans (imageMin_le_and_le_imageMax u (0, 0)).2
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, ne_eq, discreteGrad_eq_zero_iff_const,
    not_iff_not]
  refine ⟨fun heq q₁ q₂ ↦ ?_, fun hconst ↦ ?_⟩
  · have h₁ := imageMin_le_and_le_imageMax u q₁
    have h₂ := imageMin_le_and_le_imageMax u q₂
    linarith
  · obtain ⟨qMin, _, hqMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun q ↦ u.ofLp q)
    obtain ⟨qMax, _, hqMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q ↦ u.ofLp q)
    change imageMin u = u.ofLp qMin at hqMin
    change imageMax u = u.ofLp qMax at hqMax
    rw [hqMin, hqMax, hconst qMin qMax]

/-- Linear-stretch normalization mapping pixel values affinely onto `[0, 255]`:
$$f_q = 255 \times \frac{\bar{f}_q - \min(\bar{f})}{\max(\bar{f}) - \min(\bar{f})}.$$ -/
noncomputable def linearStretch {N : ℕ} [NeZero N] (u : ImageSpace N) : ImageSpace N :=
  WithLp.toLp 2 fun q ↦ 255 * (u.ofLp q - imageMin u) / (imageMax u - imageMin u)

/-- Definitional formula for `Papers.arxiv_1605_09113.linearStretch`. -/
theorem linearStretch_def {N : ℕ} [NeZero N] (u : ImageSpace N) :
    linearStretch u =
      WithLp.toLp 2 fun q ↦ 255 * (u.ofLp q - imageMin u) / (imageMax u - imageMin u) := by rfl

@[simp, grind =]
theorem linearStretch_apply {N : ℕ} [NeZero N] (u : ImageSpace N) (q : Grid2D N) :
    (linearStretch u).ofLp q = 255 * (u.ofLp q - imageMin u) / (imageMax u - imageMin u) := by rfl

/-- For any image with `imageMin u < imageMax u`, `linearStretch u` maps every pixel into
`[0, 255]`. -/
theorem linearStretch_mem_Icc {N : ℕ} [NeZero N] {u : ImageSpace N}
    (h : imageMin u < imageMax u) (q : Grid2D N) :
    (linearStretch u).ofLp q ∈ Set.Icc (0 : ℝ) 255 := by
  have hden : 0 < imageMax u - imageMin u := sub_pos.mpr h
  obtain ⟨hlo, hhi⟩ := imageMin_le_and_le_imageMax u q
  rw [linearStretch_apply, Set.mem_Icc]
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hlo)) hden.le,
    (div_le_iff₀ hden).mpr (by linarith)⟩

/-- For any non-constant image (`imageMin u < imageMax u`), `linearStretch u` attains the exact
endpoints `0` and `255` at minimizing and maximizing pixels. -/
theorem exists_linearStretch_eq_zero_and_255 {N : ℕ} [NeZero N] {u : ImageSpace N}
    (h : imageMin u < imageMax u) :
    (∃ q₀ : Grid2D N, (linearStretch u).ofLp q₀ = 0) ∧
      (∃ q₁ : Grid2D N, (linearStretch u).ofLp q₁ = 255) := by
  have hden : imageMax u - imageMin u ≠ 0 := (sub_pos.mpr h).ne'
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun q ↦ u.ofLp q)
  obtain ⟨q₁, _, hq₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q ↦ u.ofLp q)
  change imageMin u = u.ofLp q₀ at hq₀
  change imageMax u = u.ofLp q₁ at hq₁
  refine ⟨⟨q₀, ?_⟩, ⟨q₁, ?_⟩⟩
  · rw [linearStretch_apply, ← hq₀, sub_self, mul_zero, zero_div]
  · rw [linearStretch_apply, ← hq₁, mul_div_assoc, div_self hden, mul_one]

/-- Relative stopping criterion: an iterate step `u_k → u_{k+1}` at step index `iter` stops when
`iter ≥ maxIter` or (guarded against zero denominators)
$$\max\!\left\{\frac{\|u^{k+1} - u^k\|_X}{\|u^k\|_X},\,
  \frac{|E(u^{k+1}) - E(u^k)|}{|E(u^k)|}\right\} \le \varepsilon.$$ -/
def SatisfiesRelativeStop {N : ℕ} (E : ImageSpace N → ℝ) (tol : ℝ) (maxIter iter : ℕ)
    (uCurr uNext : ImageSpace N) : Prop :=
  maxIter ≤ iter ∨
    (uCurr ≠ 0 ∧ E uCurr ≠ 0 ∧
      max (‖uNext - uCurr‖ / ‖uCurr‖) (|E uNext - E uCurr| / |E uCurr|) ≤ tol)

/-- Definitional formula for `Papers.arxiv_1605_09113.SatisfiesRelativeStop`. -/
theorem satisfiesRelativeStop_def {N : ℕ} (E : ImageSpace N → ℝ) (tol : ℝ) (maxIter iter : ℕ)
    (uCurr uNext : ImageSpace N) :
    SatisfiesRelativeStop E tol maxIter iter uCurr uNext =
      (maxIter ≤ iter ∨
        (uCurr ≠ 0 ∧ E uCurr ≠ 0 ∧
          max (‖uNext - uCurr‖ / ‖uCurr‖) (|E uNext - E uCurr| / |E uCurr|) ≤ tol)) := by rfl

@[grind =]
theorem satisfiesRelativeStop_iff {N : ℕ} {E : ImageSpace N → ℝ} {tol : ℝ} {maxIter iter : ℕ}
    {uCurr uNext : ImageSpace N} :
    SatisfiesRelativeStop E tol maxIter iter uCurr uNext ↔
      maxIter ≤ iter ∨
        (uCurr ≠ 0 ∧ E uCurr ≠ 0 ∧
          max (‖uNext - uCurr‖ / ‖uCurr‖) (|E uNext - E uCurr| / |E uCurr|) ≤ tol) := by rfl

/-- **Non-vacuity witness for `SatisfiesRelativeStop`**: on the $2 \times 2$ periodic grid (`N = 2`)
with `discreteRestorationEnergy 1 1 δ₀ 0`, `tol = 1 / 10`, `maxIter = 10`, and distinct nonzero
iterates `uCurr ≠ uNext`, the relative-error stopping condition holds at `iter = 1 < maxIter`
(without hitting the iteration cap), while the iteration-cap branch holds at `iter = 10`. -/
theorem satisfiesRelativeStop_nonvacuity_witness :
    let k : Grid2D 2 → ℝ := fun q ↦ if q = (0, 0) then 1 else 0
    let E : ImageSpace 2 → ℝ := discreteRestorationEnergy 1 1 k 0
    let uCurr : ImageSpace 2 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let uNext : ImageSpace 2 := WithLp.toLp 2 fun _ ↦ (11 / 10 : ℝ)
    uCurr ≠ 0 ∧ uNext ≠ uCurr ∧ E uCurr ≠ 0 ∧
      SatisfiesRelativeStop E (1 / 10) 10 1 uCurr uNext ∧
      SatisfiesRelativeStop E (1 / 10) 10 10 uCurr uNext := by
  intro k E uCurr uNext
  have hK_const : ∀ (c : ℝ),
      bccbBlurCLM k (WithLp.toLp 2 fun _ ↦ c) = WithLp.toLp 2 fun _ ↦ c := by
    intro c
    ext ⟨i, j⟩
    have hsub01 : (0 : Fin 2) - 1 = 1 := by decide
    have hsub10 : (1 : Fin 2) - 0 = 1 := by decide
    simp only [bccbBlurCLM_apply, Matrix.mulVec, dotProduct, Matrix.bccb2D_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [k, hsub01, hsub10]
  have hgrad_const : ∀ (c : ℝ), discreteGrad 2 (WithLp.toLp 2 fun _ ↦ c) = 0 := by
    intro c
    rw [discreteGrad_eq_zero_iff_const]
    intro _ _
    rfl
  have huCurr_sq : ‖uCurr‖ ^ 2 = 4 := by
    rw [norm_sq_imageSpace_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [uCurr]
  have huCurr_norm : ‖uCurr‖ = 2 := by
    have hnn : 0 ≤ ‖uCurr‖ := norm_nonneg _
    nlinarith
  have hdiff_sq : ‖uNext - uCurr‖ ^ 2 = 1 / 25 := by
    rw [norm_sq_imageSpace_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [uCurr, uNext]
  have hdiff_norm : ‖uNext - uCurr‖ = 1 / 5 := by
    have hnn : 0 ≤ ‖uNext - uCurr‖ := norm_nonneg _
    nlinarith
  have huCurr_ne : uCurr ≠ 0 := by
    intro h
    rw [h, norm_zero] at huCurr_norm
    norm_num at huCurr_norm
  have hne : uNext ≠ uCurr := by
    intro h
    rw [h, sub_self, norm_zero] at hdiff_norm
    norm_num at hdiff_norm
  have hEcurr : E uCurr = 6 := by
    dsimp only [E]
    rw [discreteRestorationEnergy_def, discreteDataFidelity_def, hK_const 1, sub_zero,
      huCurr_sq, discreteSmoothedTV_def, hgrad_const 1]
    simp [smoothedNorm]
    norm_num
  have hEnext : E uNext = 642 / 100 := by
    dsimp only [E]
    rw [discreteRestorationEnergy_def, discreteDataFidelity_def, hK_const (11 / 10), sub_zero,
      discreteSmoothedTV_def, hgrad_const (11 / 10)]
    have hsq : ‖(WithLp.toLp 2 fun _ : Grid2D 2 ↦ (11 / 10 : ℝ))‖ ^ 2 = 484 / 100 := by
      rw [norm_sq_imageSpace_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    rw [hsq]
    simp [smoothedNorm]
    norm_num
  have hEcurr_ne : E uCurr ≠ 0 := by rw [hEcurr]; norm_num
  refine ⟨huCurr_ne, hne, hEcurr_ne, Or.inr ⟨huCurr_ne, hEcurr_ne, ?_⟩, Or.inl (le_refl 10)⟩
  rw [huCurr_norm, hdiff_norm, hEcurr, hEnext]
  norm_num

/-- Signal-to-noise ratio (in decibels):
$$\mathrm{SNR}(u_{\mathrm{clean}}, u) =
  10 \log_{10}\!\left(\frac{\|u_{\mathrm{clean}}\|_X^2}{\|u - u_{\mathrm{clean}}\|_X^2}\right).$$ -/
noncomputable def signalToNoiseRatio {N : ℕ} (uClean u : ImageSpace N) : ℝ :=
  10 * Real.logb 10 (‖uClean‖ ^ 2 / ‖u - uClean‖ ^ 2)

/-- Definitional formula for `Papers.arxiv_1605_09113.signalToNoiseRatio`. -/
theorem signalToNoiseRatio_def {N : ℕ} (uClean u : ImageSpace N) :
    signalToNoiseRatio uClean u = 10 * Real.logb 10 (‖uClean‖ ^ 2 / ‖u - uClean‖ ^ 2) := by rfl

/-- Higher SNR corresponds strictly to smaller restoration error `‖u - uClean‖` whenever the clean
signal is nonzero (`uClean ≠ 0`) and both reconstructions have positive error (`u₁ ≠ uClean`,
`u₂ ≠ uClean`). -/
theorem signalToNoiseRatio_mono_error {N : ℕ} {uClean u₁ u₂ : ImageSpace N}
    (hClean : uClean ≠ 0) (hu₁ : u₁ ≠ uClean) (hu₂ : u₂ ≠ uClean) :
    signalToNoiseRatio uClean u₁ < signalToNoiseRatio uClean u₂ ↔
      ‖u₂ - uClean‖ < ‖u₁ - uClean‖ := by
  have hc_pos : 0 < ‖uClean‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hClean)
  have h1_norm : 0 < ‖u₁ - uClean‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu₁)
  have h2_norm : 0 < ‖u₂ - uClean‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu₂)
  have h1_pos : 0 < ‖u₁ - uClean‖ ^ 2 := sq_pos_of_pos h1_norm
  have h2_pos : 0 < ‖u₂ - uClean‖ ^ 2 := sq_pos_of_pos h2_norm
  rw [signalToNoiseRatio_def, signalToNoiseRatio_def,
    mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 10),
    Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10) (div_pos hc_pos h1_pos)
      (div_pos hc_pos h2_pos),
    div_lt_div_iff₀ h1_pos h2_pos, mul_lt_mul_iff_right₀ hc_pos,
    sq_lt_sq₀ h2_norm.le h1_norm.le]

/-! ### 2. Discrete Nonlinear Elliptic Operator and Time Marching Method (Equation `(11)`, Line
432) -/

/-- Discrete surface flux field $\mathbf{q}_\alpha^{\mathrm{disc}}(u) \in Y$:
$$\mathbf{q}_\alpha^{\mathrm{disc}}(u)_q =
  \frac{(\nabla u)_q}{\sqrt{\|(\nabla u)_q\|_2^2 + \alpha}}.$$ -/
noncomputable def discreteFlux {N : ℕ} (α : ℝ) (u : ImageSpace N) : GradFieldSpace N :=
  WithLp.toLp 2 fun q ↦
    (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ • (discreteGrad N u).ofLp q

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteFlux`. -/
theorem discreteFlux_def {N : ℕ} (α : ℝ) (u : ImageSpace N) :
    discreteFlux α u =
      WithLp.toLp 2 fun q ↦
        (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ • (discreteGrad N u).ofLp q := by rfl

@[simp, grind =]
theorem discreteFlux_apply {N : ℕ} (α : ℝ) (u : ImageSpace N) (q : Grid2D N) :
    (discreteFlux α u).ofLp q =
      (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ • (discreteGrad N u).ofLp q := by rfl

/-- Discrete minimized-surface Euler–Lagrange divergence operator:
$$E_\alpha^{\mathrm{disc}}(u) =
  \mathrm{div}\!\left(\frac{\nabla u}{\sqrt{|\nabla u|^2 + \alpha}}\right)
  = \mathrm{discreteDiv}\,N\,(\mathrm{discreteFlux}\,\alpha\,u).$$ -/
noncomputable def discreteEulerLagrangeOp {N : ℕ} (α : ℝ) (u : ImageSpace N) : ImageSpace N :=
  discreteDiv N (discreteFlux α u)

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteEulerLagrangeOp`. -/
theorem discreteEulerLagrangeOp_def {N : ℕ} (α : ℝ) (u : ImageSpace N) :
    discreteEulerLagrangeOp α u = discreteDiv N (discreteFlux α u) := by rfl

private noncomputable def gradFieldProjCLM {N : ℕ} (q : Grid2D N) :
    GradFieldSpace N →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ p.ofLp q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- **Exact Hilbert Fréchet gradient of `discreteRestorationEnergy` for $\alpha > 0$**:
for every $\alpha > 0$, $\lambda \in \mathbb{R}$, periodic blur kernel $k$, and observed image $f$,
`discreteRestorationEnergy α lam k f` is Fréchet differentiable at every $u \in X$ with Hilbert
gradient
$$\nabla \mathcal{E}_{\alpha, \lambda}^{\mathrm{disc}}(u) =
  \lambda K_k^*(K_k u - f) - E_\alpha^{\mathrm{disc}}(u).$$ -/
theorem hasGradientAt_discreteRestorationEnergy {N : ℕ} {α : ℝ} (hα : 0 < α) (lam : ℝ)
    (k : Grid2D N → ℝ) (f u : ImageSpace N) :
    HasGradientAt (discreteRestorationEnergy α lam k f)
      (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) - discreteEulerLagrangeOp α u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let K := bccbBlurCLM k
  have hfid_fderiv : HasFDerivAt (discreteDataFidelity lam k f)
      (InnerProductSpace.toDual ℝ (ImageSpace N) (lam • K.adjoint (K u - f))) u := by
    have hsub : HasFDerivAt (fun v : ImageSpace N ↦ K v - f) K u :=
      K.hasFDerivAt.sub_const f
    have hsq : HasFDerivAt (fun w : ImageSpace N ↦ ‖w‖ ^ 2)
        (2 • innerSL ℝ (K u - f)) (K u - f) :=
      (hasStrictFDerivAt_norm_sq (K u - f)).hasFDerivAt
    have hcomp := (hsq.comp u hsub).const_mul (lam / 2)
    have hlin : (lam / 2) • ((2 • innerSL ℝ (K u - f)).comp K) =
        InnerProductSpace.toDual ℝ (ImageSpace N) (lam • K.adjoint (K u - f)) := by
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
      ring
    rw [hlin] at hcomp
    have hfn : discreteDataFidelity lam k f = fun v ↦ (lam / 2) * ‖K v - f‖ ^ 2 :=
      funext (discreteDataFidelity_def lam k f)
    rwa [hfn]
  have htv_pixel (q : Grid2D N) :
      HasFDerivAt (fun v : ImageSpace N ↦ smoothedNorm α ((discreteGrad N v).ofLp q))
        ((innerSL ℝ ((discreteFlux α u).ofLp q)).comp
          ((gradFieldProjCLM q).comp (discreteGrad N))) u := by
    have hproj : HasFDerivAt (fun v : ImageSpace N ↦ (discreteGrad N v).ofLp q)
        ((gradFieldProjCLM q).comp (discreteGrad N)) u :=
      (gradFieldProjCLM q).hasFDerivAt.comp u (discreteGrad N).hasFDerivAt
    have hsm := Optimization.hasFDerivAt_smoothedNorm (E := EuclideanSpace ℝ (Fin 2)) hα
      ((discreteGrad N u).ofLp q)
    rw [add_comm α (‖(discreteGrad N u).ofLp q‖ ^ 2), ← discreteFlux_apply] at hsm
    exact hsm.comp u hproj
  have htv_sum : HasFDerivAt (fun v : ImageSpace N ↦ discreteSmoothedTV α (discreteGrad N v))
      (∑ q : Grid2D N,
        (innerSL ℝ ((discreteFlux α u).ofLp q)).comp
          ((gradFieldProjCLM q).comp (discreteGrad N))) u := by
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Grid2D N))) fun q _ ↦ htv_pixel q
    have hfn : (∑ i : Grid2D N, fun v : ImageSpace N ↦ smoothedNorm α ((discreteGrad N v).ofLp i)) =
        fun v : ImageSpace N ↦ discreteSmoothedTV α (discreteGrad N v) := by
      ext v; rw [Finset.sum_apply, discreteSmoothedTV_def]
    rwa [hfn] at hsum
  have htv_dual : (∑ q : Grid2D N,
        (innerSL ℝ ((discreteFlux α u).ofLp q)).comp
          ((gradFieldProjCLM q).comp (discreteGrad N))) =
      InnerProductSpace.toDual ℝ (ImageSpace N) (-discreteEulerLagrangeOp α u) := by
    ext v
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      discreteEulerLagrangeOp_def, inner_neg_left,
      show ⟪discreteDiv N (discreteFlux α u), v⟫_ℝ = ⟪v, discreteDiv N (discreteFlux α u)⟫_ℝ from
        real_inner_comm _ _,
      inner_discreteDiv_eq_neg_inner_discreteGrad, neg_neg]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun q _ ↦ real_inner_comm _ _
  rw [htv_dual] at htv_sum
  have htot := hfid_fderiv.add htv_sum
  have hmap_sub : InnerProductSpace.toDual ℝ (ImageSpace N) (lam • K.adjoint (K u - f)) +
      InnerProductSpace.toDual ℝ (ImageSpace N) (-discreteEulerLagrangeOp α u) =
      InnerProductSpace.toDual ℝ (ImageSpace N)
        (lam • K.adjoint (K u - f) - discreteEulerLagrangeOp α u) := by
    rw [← map_add, ← sub_eq_add_neg]
  rw [hmap_sub] at htot
  have hfn_E : discreteRestorationEnergy α lam k f =
      fun v ↦ discreteDataFidelity lam k f v + discreteSmoothedTV α (discreteGrad N v) :=
    funext (discreteRestorationEnergy_def α lam k f)
  rwa [hfn_E]

/-- Gradient formula `∇ (discreteRestorationEnergy α lam k f) u` for `0 < α`. -/
theorem gradient_discreteRestorationEnergy {N : ℕ} {α : ℝ} (hα : 0 < α) (lam : ℝ)
    (k : Grid2D N → ℝ) (f u : ImageSpace N) :
    gradient (discreteRestorationEnergy α lam k f) u =
      lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) - discreteEulerLagrangeOp α u :=
  (hasGradientAt_discreteRestorationEnergy hα lam k f u).gradient

private lemma norm_flux_pixel_sub_le {α : ℝ} (hα : 0 < α) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖(Real.sqrt (‖x‖ ^ 2 + α))⁻¹ • x - (Real.sqrt (‖y‖ ^ 2 + α))⁻¹ • y‖ ≤
      (Real.sqrt α)⁻¹ * ‖x - y‖ := by
  let rx := Real.sqrt (‖x‖ ^ 2 + α)
  let ry := Real.sqrt (‖y‖ ^ 2 + α)
  have hrx_pos : 0 < rx := Real.sqrt_pos.mpr (by positivity)
  have hry_pos : 0 < ry := Real.sqrt_pos.mpr (by positivity)
  have hα_sqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hrx_sq : rx ^ 2 = ‖x‖ ^ 2 + α := Real.sq_sqrt (by positivity)
  have hry_sq : ry ^ 2 = ‖y‖ ^ 2 + α := Real.sq_sqrt (by positivity)
  have hrx_ge : Real.sqrt α ≤ rx := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖x‖))
  have hry_ge : Real.sqrt α ≤ ry := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖y‖))
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  set u := ‖x‖
  set v := ‖y‖
  have hu_nn : 0 ≤ u := norm_nonneg x
  have hv_nn : 0 ≤ v := norm_nonneg y
  have hprod_ge : α ≤ rx * ry := by
    calc α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα.le).symm
      _ ≤ rx * ry := mul_le_mul hrx_ge hry_ge hα_sqrt_pos.le hrx_pos.le
  have h1d : α * (u * ry - v * rx) ^ 2 ≤ rx ^ 2 * ry ^ 2 * (u - v) ^ 2 := by
    have hdiff_sq : (u * ry - v * rx) * (u * ry + v * rx) = α * (u - v) * (u + v) := by
      calc (u * ry - v * rx) * (u * ry + v * rx)
          = u ^ 2 * ry ^ 2 - v ^ 2 * rx ^ 2 := by ring
        _ = u ^ 2 * (v ^ 2 + α) - v ^ 2 * (u ^ 2 + α) := by rw [hrx_sq, hry_sq]
        _ = α * (u - v) * (u + v) := by ring
    by_cases hsum0 : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      simp [hu0, hv0]
    · have hsum_pos : 0 < u + v := lt_of_le_of_ne (by positivity) (Ne.symm hsum0)
      have hden_pos : 0 < u * ry + v * rx := by
        rcases lt_or_eq_of_le hu_nn with hu_pos | hu0
        · positivity
        · have hv_pos : 0 < v := by linarith
          positivity
      have hα3 : Real.sqrt α ^ 3 * (u + v) ≤ rx * ry * (u * ry + v * rx) := by
        have h1 : Real.sqrt α ^ 3 ≤ rx * ry ^ 2 := by
          calc Real.sqrt α ^ 3 = Real.sqrt α * (Real.sqrt α * Real.sqrt α) := by ring
            _ ≤ rx * (ry * ry) :=
                mul_le_mul hrx_ge (mul_le_mul hry_ge hry_ge hα_sqrt_pos.le hry_pos.le)
                  (by positivity) hrx_pos.le
            _ = rx * ry ^ 2 := by ring
        have h2 : Real.sqrt α ^ 3 ≤ rx ^ 2 * ry := by
          calc Real.sqrt α ^ 3 = (Real.sqrt α * Real.sqrt α) * Real.sqrt α := by ring
            _ ≤ (rx * rx) * ry :=
                mul_le_mul (mul_le_mul hrx_ge hrx_ge hα_sqrt_pos.le hrx_pos.le) hry_ge
                  hα_sqrt_pos.le (by positivity)
            _ = rx ^ 2 * ry := by ring
        nlinarith
      have hsq3 : α ^ 3 * (u + v) ^ 2 ≤ rx ^ 2 * ry ^ 2 * (u * ry + v * rx) ^ 2 := by
        have hpow := pow_le_pow_left₀ (by positivity) hα3 2
        have hα6 : (Real.sqrt α ^ 3) ^ 2 = α ^ 3 := by
          calc (Real.sqrt α ^ 3) ^ 2 = (Real.sqrt α ^ 2) ^ 3 := by ring
            _ = α ^ 3 := by rw [Real.sq_sqrt hα.le]
        nlinarith
      have hkey : α * (u * ry - v * rx) ^ 2 * (u * ry + v * rx) ^ 2 ≤
          rx ^ 2 * ry ^ 2 * (u - v) ^ 2 * (u * ry + v * rx) ^ 2 := by
        calc α * (u * ry - v * rx) ^ 2 * (u * ry + v * rx) ^ 2
            = α * ((u * ry - v * rx) * (u * ry + v * rx)) ^ 2 := by ring
          _ = α * (α * (u - v) * (u + v)) ^ 2 := by rw [hdiff_sq]
          _ = (u - v) ^ 2 * (α ^ 3 * (u + v) ^ 2) := by ring
          _ ≤ (u - v) ^ 2 * (rx ^ 2 * ry ^ 2 * (u * ry + v * rx) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq3 (sq_nonneg _)
          _ = rx ^ 2 * ry ^ 2 * (u - v) ^ 2 * (u * ry + v * rx) ^ 2 := by ring
      exact le_of_mul_le_mul_right hkey (sq_pos_of_pos hden_pos)
  have hlhs : rx ^ 2 * ry ^ 2 * ‖rx⁻¹ • x - ry⁻¹ • y‖ ^ 2 =
      (u * ry - v * rx) ^ 2 + 2 * rx * ry * (u * v - ⟪x, y⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrx_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hry_pos.le), real_inner_smul_left,
      real_inner_smul_right]
    have hrx_ne : rx ≠ 0 := hrx_pos.ne'
    have hry_ne : ry ≠ 0 := hry_pos.ne'
    dsimp only [u, v]
    field_simp [hrx_ne, hry_ne]
    ring
  have hrhs : ‖x - y‖ ^ 2 = (u - v) ^ 2 + 2 * (u * v - ⟪x, y⟫_ℝ) := by
    rw [norm_sub_sq_real]; dsimp only [u, v]; ring
  have hmain_sq : α * rx ^ 2 * ry ^ 2 * ‖rx⁻¹ • x - ry⁻¹ • y‖ ^ 2 ≤
      rx ^ 2 * ry ^ 2 * ‖x - y‖ ^ 2 := by
    have hgap : 0 ≤ u * v - ⟪x, y⟫_ℝ := sub_nonneg.mpr hcs
    have hterm2 : 2 * α * rx * ry * (u * v - ⟪x, y⟫_ℝ) ≤
        2 * rx ^ 2 * ry ^ 2 * (u * v - ⟪x, y⟫_ℝ) := by
      have h1 : α * (rx * ry) ≤ (rx * ry) * (rx * ry) :=
        mul_le_mul_of_nonneg_right hprod_ge (by positivity)
      nlinarith
    calc α * rx ^ 2 * ry ^ 2 * ‖rx⁻¹ • x - ry⁻¹ • y‖ ^ 2
        = α * (rx ^ 2 * ry ^ 2 * ‖rx⁻¹ • x - ry⁻¹ • y‖ ^ 2) := by ring
      _ = α * (u * ry - v * rx) ^ 2 + 2 * α * rx * ry * (u * v - ⟪x, y⟫_ℝ) := by rw [hlhs]; ring
      _ ≤ rx ^ 2 * ry ^ 2 * (u - v) ^ 2 + 2 * rx ^ 2 * ry ^ 2 * (u * v - ⟪x, y⟫_ℝ) :=
            add_le_add h1d hterm2
      _ = rx ^ 2 * ry ^ 2 * ‖x - y‖ ^ 2 := by rw [hrhs]; ring
  have hcancel : α * ‖rx⁻¹ • x - ry⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    le_of_mul_le_mul_right (by linarith) (by positivity : 0 < rx ^ 2 * ry ^ 2)
  have hdiv_sq : ‖rx⁻¹ • x - ry⁻¹ • y‖ ^ 2 ≤ ((Real.sqrt α)⁻¹ * ‖x - y‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hα.le, inv_mul_eq_div, le_div_iff₀ hα]
    linarith
  exact le_of_sq_le_sq hdiv_sq (by positivity)

/-- Lipschitz bound on `discreteEulerLagrangeOp α` for `0 < α`:
`‖E_α(u) - E_α(v)‖ ≤ (8 / √α) ‖u - v‖`. -/
theorem norm_discreteEulerLagrangeOp_sub_le {N : ℕ} {α : ℝ} (hα : 0 < α) (u v : ImageSpace N) :
    ‖discreteEulerLagrangeOp α u - discreteEulerLagrangeOp α v‖ ≤
      (8 / Real.sqrt α) * ‖u - v‖ := by
  have hdiv_norm : ‖discreteDiv N‖ = ‖discreteGrad N‖ := by
    have hadj : discreteDiv N = -(discreteGrad N).adjoint := by
      rw [adjoint_discreteGrad, neg_neg]
    rw [hadj, norm_neg, LinearIsometryEquiv.norm_map]
  have hflux_sq : ‖discreteFlux α u - discreteFlux α v‖ ^ 2 ≤
      ((Real.sqrt α)⁻¹ * ‖discreteGrad N (u - v)‖) ^ 2 := by
    rw [mul_pow, norm_sq_gradFieldSpace_eq_sum, norm_sq_gradFieldSpace_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hq := norm_flux_pixel_sub_le hα ((discreteGrad N u).ofLp q) ((discreteGrad N v).ofLp q)
    simpa [PiLp.sub_apply, map_sub, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hflux : ‖discreteFlux α u - discreteFlux α v‖ ≤
      (Real.sqrt α)⁻¹ * ‖discreteGrad N (u - v)‖ :=
    le_of_sq_le_sq hflux_sq (by positivity)
  have hgrad_le : ‖discreteGrad N (u - v)‖ ≤ Real.sqrt 8 * ‖u - v‖ := by
    calc ‖discreteGrad N (u - v)‖ ≤ ‖discreteGrad N‖ * ‖u - v‖ :=
          (discreteGrad N).le_opNorm (u - v)
      _ ≤ Real.sqrt 8 * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (opNorm_discreteGrad_le N) (norm_nonneg _)
  calc ‖discreteEulerLagrangeOp α u - discreteEulerLagrangeOp α v‖
      = ‖discreteDiv N (discreteFlux α u - discreteFlux α v)‖ := by
        rw [discreteEulerLagrangeOp_def, discreteEulerLagrangeOp_def, ← map_sub]
    _ ≤ ‖discreteDiv N‖ * ‖discreteFlux α u - discreteFlux α v‖ :=
        (discreteDiv N).le_opNorm _
    _ ≤ Real.sqrt 8 * ((Real.sqrt α)⁻¹ * (Real.sqrt 8 * ‖u - v‖)) := by
        rw [hdiv_norm]
        exact mul_le_mul (opNorm_discreteGrad_le N)
          (hflux.trans (mul_le_mul_of_nonneg_left hgrad_le (by positivity)))
          (norm_nonneg _) (Real.sqrt_nonneg 8)
    _ = (Real.sqrt 8 ^ 2 / Real.sqrt α) * ‖u - v‖ := by ring
    _ = (8 / Real.sqrt α) * ‖u - v‖ := by rw [Real.sq_sqrt (by norm_num)]

/-- Explicit forward-Euler gradient-descent Time Marching Method step:
$$u^{k+1} = u^k -
  \mathrm{dt}\bigl(\lambda K_k^*(K_k u^k - f) - E_\alpha^{\mathrm{disc}}(u^k)\bigr).$$ -/
noncomputable def timeMarchingStep {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) : ImageSpace N :=
  u - dt • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) - discreteEulerLagrangeOp α u)

/-- Definitional formula for `Papers.arxiv_1605_09113.timeMarchingStep`. -/
theorem timeMarchingStep_def {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) :
    timeMarchingStep α lam dt k f u =
      u - dt • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) -
        discreteEulerLagrangeOp α u) := by rfl

/-- Iterate sequence of the gradient-descent Time Marching Method. -/
noncomputable def timeMarchingIter {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (n : ℕ) : ImageSpace N :=
  (timeMarchingStep α lam dt k f)^[n] u₀

/-- Definitional formula for `Papers.arxiv_1605_09113.timeMarchingIter`. -/
theorem timeMarchingIter_def {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (n : ℕ) :
    timeMarchingIter α lam dt k f u₀ n = (timeMarchingStep α lam dt k f)^[n] u₀ := by rfl

@[simp, grind =]
theorem timeMarchingIter_zero {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) :
    timeMarchingIter α lam dt k f u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem timeMarchingIter_succ {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (n : ℕ) :
    timeMarchingIter α lam dt k f u₀ (n + 1) =
      timeMarchingStep α lam dt k f (timeMarchingIter α lam dt k f u₀ n) :=
  Function.iterate_succ_apply' _ n _

/-- **One-step sufficient-decrease theorem for the Time Marching Method (CFL step-size
condition)**: for $\alpha > 0$, $\lambda \ge 0$, and gradient Lipschitz constant
$L = \lambda \|K_k\|^2 + 8 / \sqrt{\alpha}$, every gradient-descent step `u_{k+1} =
timeMarchingStep α lam dt k f u` with `0 ≤ dt` satisfies
$$\mathcal{E}(u^{k+1}) \le \mathcal{E}(u^k) -
  \mathrm{dt}\!\left(1 - \frac{L\,\mathrm{dt}}{2}\right) \|\nabla \mathcal{E}(u^k)\|_X^2;$$
in particular, under the CFL bound `0 < dt` and `dt ≤ 1 / L`, the restoration energy strictly
decreases at every non-stationary iterate (`∇E(u) ≠ 0`). -/
theorem discreteRestorationEnergy_timeMarchingStep_le {N : ℕ} {α lam dt : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (k : Grid2D N → ℝ) (f u : ImageSpace N) :
    let L : ℝ := lam * ‖bccbBlurCLM k‖ ^ 2 + 8 / Real.sqrt α
    let g : ImageSpace N :=
      lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) - discreteEulerLagrangeOp α u
    discreteRestorationEnergy α lam k f (timeMarchingStep α lam dt k f u) ≤
      discreteRestorationEnergy α lam k f u - dt * (1 - L * dt / 2) * ‖g‖ ^ 2 := by
  intro L g
  let E_fn := discreteRestorationEnergy α lam k f
  let uNext := timeMarchingStep α lam dt k f u
  let d : ImageSpace N := -(dt • g)
  have huNext : uNext = u + d := by
    change timeMarchingStep α lam dt k f u = u + d
    rw [timeMarchingStep_def]; dsimp only [g, d]; abel
  let G_grad (v : ImageSpace N) : ImageSpace N :=
    lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k v - f) - discreteEulerLagrangeOp α v
  have hLip_G (v₁ v₂ : ImageSpace N) : ‖G_grad v₁ - G_grad v₂‖ ≤ L * ‖v₁ - v₂‖ := by
    have hsplit : G_grad v₁ - G_grad v₂ =
        lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k (v₁ - v₂)) -
          (discreteEulerLagrangeOp α v₁ - discreteEulerLagrangeOp α v₂) := by
      dsimp only [G_grad]
      have hK_diff :
          lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k v₁ - f) -
            lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k v₂ - f) =
          lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k (v₁ - v₂)) := by
        rw [← smul_sub, ← map_sub,
          show bccbBlurCLM k v₁ - f - (bccbBlurCLM k v₂ - f) =
            bccbBlurCLM k v₁ - bccbBlurCLM k v₂ by abel,
          ← map_sub]
      rw [← hK_diff]
      abel
    have hK_bd : ‖lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k (v₁ - v₂))‖ ≤
        lam * ‖bccbBlurCLM k‖ ^ 2 * ‖v₁ - v₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam]
      have h1 := (bccbBlurCLM k).adjoint.le_opNorm (bccbBlurCLM k (v₁ - v₂))
      have h2 := (bccbBlurCLM k).le_opNorm (v₁ - v₂)
      rw [LinearIsometryEquiv.norm_map] at h1
      calc lam * ‖(bccbBlurCLM k).adjoint (bccbBlurCLM k (v₁ - v₂))‖
          ≤ lam * (‖bccbBlurCLM k‖ * (‖bccbBlurCLM k‖ * ‖v₁ - v₂‖)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) hlam
        _ = lam * ‖bccbBlurCLM k‖ ^ 2 * ‖v₁ - v₂‖ := by ring
    have hE_bd := norm_discreteEulerLagrangeOp_sub_le hα v₁ v₂
    calc ‖G_grad v₁ - G_grad v₂‖
        ≤ ‖lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k (v₁ - v₂))‖ +
            ‖discreteEulerLagrangeOp α v₁ - discreteEulerLagrangeOp α v₂‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ lam * ‖bccbBlurCLM k‖ ^ 2 * ‖v₁ - v₂‖ + (8 / Real.sqrt α) * ‖v₁ - v₂‖ :=
          add_le_add hK_bd hE_bd
      _ = L * ‖v₁ - v₂‖ := by dsimp only [L]; ring
  let φ (t : ℝ) : ℝ := E_fn (u + t • d) - E_fn u - t * ⟪g, d⟫_ℝ - (L * ‖d‖ ^ 2 / 2) * t ^ 2
  have hφ_deriv (t : ℝ) : HasDerivAt φ (⟪G_grad (u + t • d) - g, d⟫_ℝ - L * ‖d‖ ^ 2 * t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ u + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add u
    have hgrad : HasFDerivAt E_fn
        (InnerProductSpace.toDual ℝ (ImageSpace N) (G_grad (u + t • d))) (u + t • d) :=
      (hasGradientAt_discreteRestorationEnergy hα lam k f (u + t • d)).hasFDerivAt
    have hE_t : HasDerivAt (fun s : ℝ ↦ E_fn (u + s • d)) ⟪G_grad (u + t • d), d⟫_ℝ t := by
      have hc := HasFDerivAt.comp_hasDerivAt t hgrad hlin
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    have h1 : HasDerivAt (fun s : ℝ ↦ E_fn (u + s • d) - E_fn u) ⟪G_grad (u + t • d), d⟫_ℝ t :=
      hE_t.sub_const (E_fn u)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g, d⟫_ℝ) ⟪g, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g, d⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ ↦ (L * ‖d‖ ^ 2 / 2) * s ^ 2) (L * ‖d‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hp.const_mul (L * ‖d‖ ^ 2 / 2) using 1
      ring
    convert (h1.sub h2).sub h3 using 1
    rw [inner_sub_left]
  have h10 : φ 1 ≤ 0 := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (f := φ) (f' := fun t ↦ ⟪G_grad (u + t • d) - g, d⟫_ℝ - L * ‖d‖ ^ 2 * t)
      (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
      (by simp [φ]) continuousOn_const (fun t _ ↦ hasDerivWithinAt_const t (Ici t) 0)
      (fun t ht ↦ ?_) (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
    have ht_nn : 0 ≤ t := ht.1
    have hcs := real_inner_le_norm (G_grad (u + t • d) - g) d
    have hlip := hLip_G (u + t • d) u
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn] at hlip
    calc ⟪G_grad (u + t • d) - g, d⟫_ℝ - L * ‖d‖ ^ 2 * t
        ≤ ‖G_grad (u + t • d) - g‖ * ‖d‖ - L * ‖d‖ ^ 2 * t := by linarith
      _ ≤ (L * (t * ‖d‖)) * ‖d‖ - L * ‖d‖ ^ 2 * t := by
          linarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg d)]
      _ = 0 := by ring
  have hφ1 : φ 1 = E_fn uNext - E_fn u + dt * (1 - L * dt / 2) * ‖g‖ ^ 2 := by
    dsimp only [φ]
    rw [one_smul, ← huNext, one_mul, one_pow, mul_one]
    have hgd : ⟪g, d⟫_ℝ = -dt * ‖g‖ ^ 2 := by
      dsimp only [d]
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hd_sq : ‖d‖ ^ 2 = dt ^ 2 * ‖g‖ ^ 2 := by
      dsimp only [d]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hdt, mul_pow]
    rw [hgd, hd_sq]
    ring
  linarith

/-- Forward-Euler gradient-ascent step adding (rather than subtracting) the gradient:
$$u^{k+1} = u^k +
  \mathrm{dt}\bigl(\lambda K_k^*(K_k u^k - f) - E_\alpha^{\mathrm{disc}}(u^k)\bigr).$$ -/
noncomputable def literalTimeMarchingStep {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) : ImageSpace N :=
  u + dt • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) - discreteEulerLagrangeOp α u)

/-- Definitional formula for `Papers.arxiv_1605_09113.literalTimeMarchingStep`. -/
theorem literalTimeMarchingStep_def {N : ℕ} (α lam dt : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) :
    literalTimeMarchingStep α lam dt k f u =
      u + dt • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) -
        discreteEulerLagrangeOp α u) := by rfl

/-- **Blow-up counterexample for `literalTimeMarchingStep`**:
on the $2 \times 2$ periodic grid (`N = 2`) with $\alpha = 1/100 > 0$, $\lambda = 1 > 0$,
identity kernel $K = I$, $f = 0$, any positive time step $\mathrm{dt} > 0$, and nonzero constant
initial image $u^0 \equiv 1$, `literalTimeMarchingStep` multiplies $u^n$ by $(1 + \mathrm{dt})^n$
at every step (`‖u^n‖ = 2 (1 + dt)^n → +∞`) and strictly increases `discreteRestorationEnergy` at
step 1 instead of converging to the unique global minimizer $u^* = 0$. -/
theorem literal_timeMarching_blowup_counterexample {dt : ℝ} (hdt : 0 < dt) :
    let k : Grid2D 2 → ℝ := fun q ↦ if q = (0, 0) then 1 else 0
    let u₀ : ImageSpace 2 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    (∀ n : ℕ,
      (literalTimeMarchingStep (1 / 100) 1 dt k 0)^[n] u₀ = (1 + dt) ^ n • u₀) ∧
    discreteRestorationEnergy (1 / 100) 1 k 0 u₀ <
      discreteRestorationEnergy (1 / 100) 1 k 0
        (literalTimeMarchingStep (1 / 100) 1 dt k 0 u₀) ∧
    Tendsto (fun n : ℕ ↦ ‖(literalTimeMarchingStep (1 / 100) 1 dt k 0)^[n] u₀‖)
      atTop atTop := by
  intro k u₀
  have hK_id (v : ImageSpace 2) : bccbBlurCLM k v = v := by
    ext ⟨i, j⟩
    have hsub01 : (0 : Fin 2) - 1 = 1 := by decide
    have hsub10 : (1 : Fin 2) - 0 = 1 := by decide
    simp only [bccbBlurCLM_apply, Matrix.mulVec, dotProduct, Matrix.bccb2D_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hsub01, hsub10, k]
  have hK_adj_id (v : ImageSpace 2) : (bccbBlurCLM k).adjoint v = v := by
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, hK_id]
  have hgrad_c (c : ℝ) : discreteGrad 2 (c • u₀) = 0 :=
    (discreteGrad_eq_zero_iff_const _).mpr fun _ _ ↦ rfl
  have hEL_c (c : ℝ) : discreteEulerLagrangeOp (1 / 100) (c • u₀) = 0 := by
    have hflux0 : discreteFlux (1 / 100) (c • u₀) = 0 := by
      ext q r; simp [discreteFlux_apply, hgrad_c c]
    rw [discreteEulerLagrangeOp_def, hflux0, map_zero]
  have hstep_c (c : ℝ) :
      literalTimeMarchingStep (1 / 100) 1 dt k 0 (c • u₀) = ((1 + dt) * c) • u₀ := by
    rw [literalTimeMarchingStep, hK_id, sub_zero, hK_adj_id, one_smul, hEL_c c, sub_zero]
    module
  have hiter : ∀ n : ℕ,
      (literalTimeMarchingStep (1 / 100) 1 dt k 0)^[n] u₀ = (1 + dt) ^ n • u₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hstep_c ((1 + dt) ^ n), pow_succ']
  have hu₀_norm_sq : ‖u₀‖ ^ 2 = 4 := by
    rw [norm_sq_imageSpace_eq_sum, Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, u₀]
  have hu₀_norm : ‖u₀‖ = 2 := by
    have hnn : 0 ≤ ‖u₀‖ := norm_nonneg u₀
    nlinarith
  have hE_inc : discreteRestorationEnergy (1 / 100) 1 k 0 u₀ <
      discreteRestorationEnergy (1 / 100) 1 k 0
        (literalTimeMarchingStep (1 / 100) 1 dt k 0 u₀) := by
    have h1 := hiter 1
    simp only [Function.iterate_one, pow_one] at h1
    rw [h1, discreteRestorationEnergy_def, discreteRestorationEnergy_def,
      discreteDataFidelity_def, discreteDataFidelity_def, hK_id, hK_id, sub_zero, sub_zero,
      show discreteGrad 2 u₀ = 0 by simpa using hgrad_c 1,
      hgrad_c (1 + dt), norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hu₀_norm_sq]
    nlinarith
  refine ⟨hiter, hE_inc, ?_⟩
  have hnorm_n : (fun n : ℕ ↦ ‖(literalTimeMarchingStep (1 / 100) 1 dt k 0)^[n] u₀‖) =
      fun n : ℕ ↦ (1 + dt) ^ n * 2 := by
    ext n
    rw [hiter n, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) n), hu₀_norm]
  rw [hnorm_n]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (by norm_num)

/-! ### 3. Lagged-Diffusivity Fixed Point Method (Equation `(12)`, Lines 433–436) and $\alpha =
0$ Degeneracy -/

/-- Diagonal pixelwise diffusivity weight operator $W_\alpha(u^k) : Y \toL[\mathbb{R}] Y$:
$$(W_\alpha(u^k)\,\mathbf{p})_q = \frac{\mathbf{p}_q}{\sqrt{\|(\nabla u^k)_q\|_2^2 + \alpha}}.$$ -/
noncomputable def diffusivityWeightCLM {N : ℕ} (α : ℝ) (u : ImageSpace N) :
    GradFieldSpace N →L[ℝ] GradFieldSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun q ↦
        (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ • p.ofLp q
      map_add' := fun p₁ p₂ ↦ by ext q i; simp [smul_add]
      map_smul' := fun c p ↦ by ext q i; simp [smul_smul, mul_comm] }

/-- Definitional formula for `Papers.arxiv_1605_09113.diffusivityWeightCLM`. -/
theorem diffusivityWeightCLM_def {N : ℕ} (α : ℝ) (u : ImageSpace N) (p : GradFieldSpace N) :
    diffusivityWeightCLM α u p = WithLp.toLp 2 fun q ↦
      (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ • p.ofLp q := by rfl

@[simp, grind =]
theorem diffusivityWeightCLM_apply {N : ℕ} (α : ℝ) (u : ImageSpace N) (p : GradFieldSpace N)
    (q : Grid2D N) :
    (diffusivityWeightCLM α u p).ofLp q =
      (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ • p.ofLp q := by rfl

/-- Lagged-diffusivity elliptic operator $L_\alpha(u^k) : X \toL[\mathbb{R}] X$ for the Fixed
Point Method:
$$L_\alpha(u^k) v = -\mathrm{div}\!\left(\frac{\nabla v}{\sqrt{|\nabla u^k|^2 + \alpha}}\right)
  = (\nabla)^* W_\alpha(u^k) \nabla v.$$
Evaluating $L_\alpha(u^k) u^k = -E_\alpha^{\mathrm{disc}}(u^k)$ matches the stationary equation
$\lambda K_k^* K_k u - E_\alpha^{\mathrm{disc}}(u) = \lambda K_k^* f$. -/
noncomputable def laggedDiffusivityOp {N : ℕ} (α : ℝ) (u : ImageSpace N) :
    ImageSpace N →L[ℝ] ImageSpace N :=
  -(discreteDiv N).comp ((diffusivityWeightCLM α u).comp (discreteGrad N))

/-- Definitional formula for `Papers.arxiv_1605_09113.laggedDiffusivityOp`. -/
theorem laggedDiffusivityOp_def {N : ℕ} (α : ℝ) (u : ImageSpace N) :
    laggedDiffusivityOp α u =
      -(discreteDiv N).comp ((diffusivityWeightCLM α u).comp (discreteGrad N)) := by rfl

/-- Evaluating `laggedDiffusivityOp α u` at `u` itself yields `-discreteEulerLagrangeOp α u`. -/
@[simp]
theorem laggedDiffusivityOp_self {N : ℕ} (α : ℝ) (u : ImageSpace N) :
    laggedDiffusivityOp α u u = -discreteEulerLagrangeOp α u := by
  rw [laggedDiffusivityOp_def, discreteEulerLagrangeOp_def]
  rfl

/-- Bilinear form identity for `laggedDiffusivityOp`:
$$\langle v, L_\alpha(u)\,w \rangle_X =
  \sum_{q \in \mathrm{Grid2D}\,N}
    \frac{\langle (\nabla v)_q, (\nabla w)_q \rangle}{\sqrt{\|(\nabla u)_q\|_2^2 + \alpha}}.$$ -/
theorem inner_laggedDiffusivityOp {N : ℕ} (α : ℝ) (u v w : ImageSpace N) :
    ⟪v, laggedDiffusivityOp α u w⟫_ℝ =
      ∑ q : Grid2D N,
        (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ *
          ⟪(discreteGrad N v).ofLp q, (discreteGrad N w).ofLp q⟫_ℝ := by
  rw [laggedDiffusivityOp_def, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, inner_neg_right, inner_discreteDiv_eq_neg_inner_discreteGrad,
    neg_neg, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [diffusivityWeightCLM_apply, real_inner_smul_right]

/-- Left-hand operator of the lagged-diffusivity Fixed Point Method linear system:
$$A_\alpha(u^k) := \lambda K_k^* K_k + L_\alpha(u^k) : X \toL[\mathbb{R}] X.$$ -/
noncomputable def fpmSystemCLM {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ) (u : ImageSpace N) :
    ImageSpace N →L[ℝ] ImageSpace N :=
  lam • ((bccbBlurCLM k).adjoint.comp (bccbBlurCLM k)) + laggedDiffusivityOp α u

/-- Definitional formula for `Papers.arxiv_1605_09113.fpmSystemCLM`. -/
theorem fpmSystemCLM_def {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ) (u : ImageSpace N) :
    fpmSystemCLM α lam k u =
      lam • ((bccbBlurCLM k).adjoint.comp (bccbBlurCLM k)) + laggedDiffusivityOp α u := by rfl

/-- Exact quadratic-form expansion of `fpmSystemCLM`:
$$\langle v, A_\alpha(u)\,v \rangle_X =
  \lambda \|K_k v\|_X^2 +
  \sum_{q \in \mathrm{Grid2D}\,N}
    \frac{\|(\nabla v)_q\|_2^2}{\sqrt{\|(\nabla u)_q\|_2^2 + \alpha}}.$$ -/
theorem inner_fpmSystemCLM_self {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ) (u v : ImageSpace N) :
    ⟪v, fpmSystemCLM α lam k u v⟫_ℝ =
      lam * ‖bccbBlurCLM k v‖ ^ 2 +
        ∑ q : Grid2D N,
          (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ *
            ‖(discreteGrad N v).ofLp q‖ ^ 2 := by
  rw [fpmSystemCLM_def, add_apply, inner_add_right, smul_apply, real_inner_smul_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, inner_laggedDiffusivityOp]
  congr 2
  ext q
  rw [real_inner_self_eq_norm_sq]

/-- **Symmetry and positivity of the FPM system operator**: for `0 ≤ lam`, `fpmSystemCLM α lam k u`
is symmetric and positive semidefinite (`ContinuousLinearMap.IsPositive`). -/
theorem isPositive_fpmSystemCLM {N : ℕ} (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (k : Grid2D N → ℝ)
    (u : ImageSpace N) :
    (fpmSystemCLM α lam k u).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪fpmSystemCLM α lam k u x, y⟫_ℝ = ⟪x, fpmSystemCLM α lam k u y⟫_ℝ
    rw [real_inner_comm, fpmSystemCLM_def, add_apply, add_apply, inner_add_right, inner_add_right,
      smul_apply, smul_apply, real_inner_smul_right, real_inner_smul_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (bccbBlurCLM k y) (bccbBlurCLM k x), inner_laggedDiffusivityOp,
      inner_laggedDiffusivityOp]
    congr 2
    ext q
    rw [real_inner_comm]
  · rw [real_inner_comm, inner_fpmSystemCLM_self]
    exact add_nonneg (mul_nonneg hlam (sq_nonneg _))
      (Finset.sum_nonneg fun q _ ↦ by positivity)

/-- **Strict positive definiteness of the FPM system operator**: whenever `0 < α`, `0 < lam`, and
the blur kernel has nonzero DC sum `∑ q, k q ≠ 0` (which holds for denoising `K = I` and every
normalized Gaussian low-pass filter), the operator `fpmSystemCLM α lam k u` satisfies
`0 < ⟪v, fpmSystemCLM α lam k u v⟫_ℝ` for every `v ≠ 0`. -/
theorem inner_fpmSystemCLM_pos {N : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {k : Grid2D N → ℝ} (hk_sum : ∑ q : Grid2D N, k q ≠ 0) (u : ImageSpace N)
    {v : ImageSpace N} (hv : v ≠ 0) :
    0 < ⟪v, fpmSystemCLM α lam k u v⟫_ℝ := by
  rw [inner_fpmSystemCLM_self]
  by_cases hgrad : discreteGrad N v = 0
  · have hconst := (discreteGrad_eq_zero_iff_const v).mp hgrad
    have hKv : bccbBlurCLM k v = (∑ r : Grid2D N, k r) • v := by
      ext q
      have : NeZero N := ⟨q.1.pos.ne'⟩
      simp only [bccbBlurCLM_apply, Matrix.mulVec, dotProduct, Matrix.bccb2D_apply,
        PiLp.smul_apply, smul_eq_mul]
      have hterm : ∀ p : Grid2D N, k (q.1 - p.1, q.2 - p.2) * v.ofLp p =
          k (q.1 - p.1, q.2 - p.2) * v.ofLp q := fun p ↦ by rw [hconst p q]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      let e : Equiv.Perm (Grid2D N) :=
        { toFun := fun p ↦ (q.1 - p.1, q.2 - p.2)
          invFun := fun r ↦ (q.1 - r.1, q.2 - r.2)
          left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (sub_sub_cancel q.1 p₁) (sub_sub_cancel q.2 p₂)
          right_inv := fun ⟨r₁, r₂⟩ ↦ Prod.ext (sub_sub_cancel q.1 r₁) (sub_sub_cancel q.2 r₂) }
      exact Equiv.sum_comp e k
    have hKv_ne : bccbBlurCLM k v ≠ 0 := by rw [hKv]; exact smul_ne_zero hk_sum hv
    have hterm1 : 0 < lam * ‖bccbBlurCLM k v‖ ^ 2 :=
      mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hKv_ne))
    have hterm2 : 0 ≤ ∑ q : Grid2D N,
        (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ * ‖(discreteGrad N v).ofLp q‖ ^ 2 :=
      Finset.sum_nonneg fun q _ ↦ by positivity
    linarith
  · have hex : ∃ q₀ : Grid2D N, (discreteGrad N v).ofLp q₀ ≠ 0 := by
      by_contra! hall; exact hgrad (by ext q i; simp [hall q])
    obtain ⟨q₀, hq₀⟩ := hex
    let term (q : Grid2D N) : ℝ :=
      (Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α))⁻¹ * ‖(discreteGrad N v).ofLp q‖ ^ 2
    have hw_pos : 0 < term q₀ :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
        (sq_pos_of_pos (norm_pos_iff.mpr hq₀))
    have hle_sum : term q₀ ≤ ∑ q : Grid2D N, term q :=
      Finset.single_le_sum (f := term) (fun q _ ↦ by dsimp only [term]; positivity)
        (Finset.mem_univ q₀)
    have hterm1 : 0 ≤ lam * ‖bccbBlurCLM k v‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith

/-- **Unique solvability of the Fixed Point Method linear system**: whenever `0 < α`, `0 < lam`,
and `∑ q, k q ≠ 0`, for every iterate $u^k \in X$ and degraded image $f \in X$ there exists a
unique $u^{k+1} \in X$ solving
$$(\lambda K_k^* K_k + L_\alpha(u^k))\,u^{k+1} = \lambda K_k^* f.$$ -/
theorem existsUnique_fpmSystem_solution {N : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {k : Grid2D N → ℝ} (hk_sum : ∑ q : Grid2D N, k q ≠ 0) (f u : ImageSpace N) :
    ∃! uNext : ImageSpace N,
      fpmSystemCLM α lam k u uNext = lam • (bccbBlurCLM k).adjoint f := by
  let A : ImageSpace N →ₗ[ℝ] ImageSpace N := (fpmSystemCLM α lam k u).toLinearMap
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv_ne
    have hpos := inner_fpmSystemCLM_pos hα hlam hk_sum u hv_ne
    change A v = 0 at hv
    have hzero : ⟪v, fpmSystemCLM α lam k u v⟫_ℝ = 0 := by
      change ⟪v, A v⟫_ℝ = 0; rw [hv, inner_zero_right]
    linarith
  exact (LinearEquiv.ofInjectiveEndo A hinj).bijective.existsUnique
    (lam • (bccbBlurCLM k).adjoint f)

/-- **Sign-discrepancy counterexample for adding $+\mathrm{div}(\cdots)$ instead of
$-\mathrm{div}(\cdots)$**: on the $2 \times 2$ periodic grid (`N = 2`) with $\alpha = 1/100 > 0$,
$\lambda = 1 > 0$, identity kernel $K = I$ (`∑ k = 1`), and $u^k = 0$, the operator
$v \mapsto \lambda K^* K v + \mathrm{div}(\frac{\nabla v}{\sqrt{|\nabla u^k|^2 + \alpha}})$
evaluates on `checkerboardImage 2` to $\langle v, A_{\mathrm{lit}} v \rangle_X = -316 < 0$, so it
is not positive definite. -/
theorem literal_fpm_sign_not_posDef_counterexample :
    let k : Grid2D 2 → ℝ := fun q ↦ if q = (0, 0) then 1 else 0
    let litOp : ImageSpace 2 →L[ℝ] ImageSpace 2 :=
      (1 : ℝ) • ((bccbBlurCLM k).adjoint.comp (bccbBlurCLM k)) - laggedDiffusivityOp (1 / 100) 0
    let v : ImageSpace 2 := checkerboardImage 2
    v ≠ 0 ∧ ⟪v, litOp v⟫_ℝ = -316 ∧ ⟪v, litOp v⟫_ℝ < 0 := by
  intro k litOp v
  have hK_id (w : ImageSpace 2) : bccbBlurCLM k w = w := by
    ext ⟨i, j⟩
    have hsub01 : (0 : Fin 2) - 1 = 1 := by decide
    have hsub10 : (1 : Fin 2) - 0 = 1 := by decide
    simp only [bccbBlurCLM_apply, Matrix.mulVec, dotProduct, Matrix.bccb2D_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hsub01, hsub10, k]
  have hv_sq : ‖v‖ ^ 2 = 4 := by
    rw [norm_sq_imageSpace_eq_sum, Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, v, checkerboardImage_apply]
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_sq; norm_num at hv_sq
  have hgrad_sq : ∑ q : Grid2D 2, ‖(discreteGrad 2 v).ofLp q‖ ^ 2 = 32 := by
    have hnext0 : periodicNext (0 : Fin 2) = 1 := by rw [periodicNext_def]; decide
    have hnext1 : periodicNext (1 : Fin 2) = 0 := by rw [periodicNext_def]; decide
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply, hnext0, hnext1]
    norm_num [v, checkerboardImage_apply]
  have hval : ⟪v, litOp v⟫_ℝ = -316 := by
    dsimp only [litOp]
    rw [sub_apply, inner_sub_right, smul_apply, one_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hK_id, real_inner_self_eq_norm_sq, hv_sq,
      inner_laggedDiffusivityOp]
    have hsqrt : (Real.sqrt ((0 : ℝ) ^ 2 + 1 / 100))⁻¹ = 10 := by
      have hs : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
        rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [hs]
    have hsum : (∑ q : Grid2D 2,
        (Real.sqrt (‖(discreteGrad 2 (0 : ImageSpace 2)).ofLp q‖ ^ 2 + 1 / 100))⁻¹ *
          ⟪(discreteGrad 2 v).ofLp q, (discreteGrad 2 v).ofLp q⟫_ℝ) = 320 := by
      simp only [map_zero, PiLp.zero_apply, norm_zero, hsqrt, real_inner_self_eq_norm_sq,
        ← Finset.mul_sum, hgrad_sq]
      norm_num
    linarith
  exact ⟨hv_ne, hval, by linarith⟩

/-- Pixelwise denominator $\sqrt{\|(\nabla u)_q\|_2^2 + \alpha}$ appearing in the TMM and FPM
operators $E_\alpha^{\mathrm{disc}}$ and $L_\alpha(u^k)$. -/
noncomputable def diffusivityDenom {N : ℕ} (α : ℝ) (u : ImageSpace N) (q : Grid2D N) : ℝ :=
  Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α)

/-- Definitional formula for `Papers.arxiv_1605_09113.diffusivityDenom`. -/
theorem diffusivityDenom_def {N : ℕ} (α : ℝ) (u : ImageSpace N) (q : Grid2D N) :
    diffusivityDenom α u q = Real.sqrt (‖(discreteGrad N u).ofLp q‖ ^ 2 + α) := by rfl

/-- **Degeneracy at $\alpha = 0$ (ROF limit)**: at $\alpha = 0$, the TMM/FPM denominator
`diffusivityDenom 0 u q` vanishes if and only if $(\nabla u)_q = 0$ (in particular, everywhere on
any constant/affine flat region), whereas for $\alpha > 0$ it is strictly positive everywhere. -/
theorem diffusivityDenom_eq_zero_at_zero_alpha_iff {N : ℕ} (u : ImageSpace N) (q : Grid2D N) :
    diffusivityDenom 0 u q = 0 ↔ (discreteGrad N u).ofLp q = 0 := by
  rw [diffusivityDenom_def, add_zero, Real.sqrt_sq (norm_nonneg _), norm_eq_zero]

/-- **Well-defined global convergence of the Primal–Dual Method in the $\alpha = 0$ ROF limit**:
at $\alpha = 0$, `repairedPrimalDualIter 0 lam τ σ k f u₀ p₀` uses Euclidean ball projection
`proximalOp_discreteSmoothedTVDual_zero_alpha_eq_proj` (with zero division-by-zero singularities
on flat regions) and converges for every `0 < lam`, `0 < τ`, `0 < σ`, `τ * σ < 1 / 8` to a saddle
point and global minimizer of the discrete ROF total-variation energy
$\frac{\lambda}{2}\|K_k u - f\|_X^2 + \sum_q \|(\nabla u)_q\|_2$. -/
theorem tendsto_repairedPrimalDual_zero_alpha_rof {N : ℕ} [NeZero N] {lam τ σ : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ < 1 / 8)
    (k : Grid2D N → ℝ) (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) :
    ∃ (uStar : ImageSpace N) (pStar : GradFieldSpace N),
      Tendsto (repairedPrimalDualIter 0 lam τ σ k f u₀ p₀) atTop
        (𝓝 (WithLp.toLp 2 (uStar, pStar))) ∧
      IsDiscreteSaddlePoint 0 lam k f uStar pStar ∧
      IsMinOn (fun u ↦ discreteDataFidelity lam k f u + ∑ q : Grid2D N, ‖(discreteGrad N u).ofLp q‖)
        Set.univ uStar := by
  obtain ⟨uStar, pStar, hlim, hsaddle, hmin⟩ :=
    tendsto_repairedPrimalDual_saddle_and_min le_rfl hlam hτ hσ hstep k f u₀ p₀
  refine ⟨uStar, pStar, hlim, hsaddle, ?_⟩
  have hfun : discreteRestorationEnergy 0 lam k f =
      fun u ↦ discreteDataFidelity lam k f u + ∑ q : Grid2D N, ‖(discreteGrad N u).ofLp q‖ := by
    ext u; rw [discreteRestorationEnergy_def, discreteSmoothedTV_zero_alpha]
  rwa [← hfun]

end Papers.arxiv_1605_09113
