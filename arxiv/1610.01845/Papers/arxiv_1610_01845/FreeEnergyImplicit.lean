module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_01845.FreeEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Complex Continuation and Implicit Solutions for the Free Energy (`arXiv:1610.01845v4`)

Formalization of the complex continuation of `E₁` and `E₂`, holomorphic and real implicit
solutions `ȳ(μ)` and `ȳ(p, μ)`, the global holomorphic inverse `μ̄(y)` on a complex neighborhood
of `(0, ∞)`, and real/complex derivative formulas from Section 2.3 of Yu. V. Kozitsky,
M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a Curie-Weiss system with binary
interactions* (`arXiv:1610.01845v4`).

## Main declarations

- **Complex continuation of `E₁` and `E₂`**:
  `freeEnergyDeriv₁C`, `freeEnergyDeriv₂C`, `complexStripDomain`,
  `exists_complexStripDomain_analyticOnNhd`.
- **Implicit functions**:
  `exists_analytic_implicit_y`, `exists_complexStripDomain_implicit_y`, `exists_real_implicit_y`.
- **Global inverse `μ̄(y)` (real and complex)**:
  `xBar`, `muBar`, `mul_phi₁_xBar`, `xBar_mul_phi₁`, `freeEnergyDeriv₁_muBar`,
  `freeEnergyDeriv₁_eq_zero_iff_eq_muBar`, `strictMonoOn_xBar`, `contDiffOn_xBar`,
  `contDiffOn_muBar`, `hasDerivAt_xBar`, `hasDerivAt_muBar`, `injOn_mul_phi₁C_strip`,
  `exists_analytic_inverse_mu`.

## Source correspondence

- `Dobush_cor.tex` (Section 2.3):
  - Analytic continuation, Proposition 2.1 (lines 550–571), and Eq. `(2.24)`: `freeEnergyDeriv₁C`,
    `freeEnergyDeriv₂C`, `complexStripDomain`, `exists_analytic_implicit_y`.
  - Remark 2.3 (lines 572–587): `exists_real_implicit_y`.
  - Proposition 2.2 (lines 618–637): `xBar`, `muBar`, `exists_analytic_inverse_mu` (constructed on
    the concrete uniform zero-free complex strip `complexStripDomain δ` around `ℝ²`, with
    `y ∈ (0, ∞)` and parameter `p₀` in the derivative denominator).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

namespace Papers.arxiv_1610_01845

/-! ### 1. Complex continuation of `E₁` and `E₂` -/

/-- Complex continuation of the first partial derivative `E₁(y, p, μ)` to complex `(y, μ)`. -/
@[expose]
def freeEnergyDeriv₁C (a v : ℝ) (y : ℂ) (p : ℝ) (μ : ℂ) : ℂ :=
  -(y / (p : ℂ)) + phi₁C a v (y + μ) p

/-- Unfolding formula for `freeEnergyDeriv₁C`. -/
theorem freeEnergyDeriv₁C_def (a v : ℝ) (y : ℂ) (p : ℝ) (μ : ℂ) :
    freeEnergyDeriv₁C a v y p μ = -(y / (p : ℂ)) + phi₁C a v (y + μ) p := rfl

@[simp]
theorem freeEnergyDeriv₁C_ofReal (a v y p μ : ℝ) :
    freeEnergyDeriv₁C a v (y : ℂ) p (μ : ℂ) = (freeEnergyDeriv₁ a v y p μ : ℂ) := by
  rw [freeEnergyDeriv₁C_def, freeEnergyDeriv₁_eq_neg_add_phi₁, ← Complex.ofReal_add,
    phi₁C_ofReal]
  push_cast; rfl

/-- Complex continuation of the second partial derivative `E₂(y, p, μ)` to complex `(y, μ)`. -/
@[expose]
def freeEnergyDeriv₂C (a v : ℝ) (y : ℂ) (p : ℝ) (μ : ℂ) : ℂ :=
  -(1 / (p : ℂ)) + phi₂C a v (y + μ) p

/-- Unfolding formula for `freeEnergyDeriv₂C`. -/
theorem freeEnergyDeriv₂C_def (a v : ℝ) (y : ℂ) (p : ℝ) (μ : ℂ) :
    freeEnergyDeriv₂C a v y p μ = -(1 / (p : ℂ)) + phi₂C a v (y + μ) p := rfl

@[simp]
theorem freeEnergyDeriv₂C_ofReal (a v y p μ : ℝ) :
    freeEnergyDeriv₂C a v (y : ℂ) p (μ : ℂ) = (freeEnergyDeriv₂ a v y p μ : ℂ) := by
  rw [freeEnergyDeriv₂C_def, freeEnergyDeriv₂_def, ← Complex.ofReal_add, phi₂C_ofReal]
  push_cast; rfl

/-- Open strip neighborhood `{(y, μ) ∈ ℂ × ℂ | |Im(y + μ)| < δ}` around `ℝ × ℝ`. -/
@[expose]
def complexStripDomain (δ : ℝ) : Set (ℂ × ℂ) :=
  {w : ℂ × ℂ | |(w.1 + w.2).im| < δ}

/-- Unfolding formula for `complexStripDomain`. -/
theorem complexStripDomain_def (δ : ℝ) :
    complexStripDomain δ = {w : ℂ × ℂ | |(w.1 + w.2).im| < δ} := rfl

@[simp, grind =]
theorem mem_complexStripDomain {δ : ℝ} {w : ℂ × ℂ} :
    w ∈ complexStripDomain δ ↔ |(w.1 + w.2).im| < δ := Iff.rfl

/-- `complexStripDomain δ` is open in `ℂ × ℂ`. -/
theorem isOpen_complexStripDomain (δ : ℝ) : IsOpen (complexStripDomain δ) := by
  rw [complexStripDomain_def]
  exact isOpen_lt
    (continuous_abs.comp (Complex.continuous_im.comp (continuous_fst.add continuous_snd)))
    continuous_const

/-- `complexStripDomain δ` is connected whenever `0 < δ`. -/
theorem isConnected_complexStripDomain {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (complexStripDomain δ) := by
  have hconv : Convex ℝ (complexStripDomain δ) := by
    intro w₁ hw₁ w₂ hw₂ s t hs ht hst
    rw [mem_complexStripDomain] at hw₁ hw₂ ⊢
    have him : ((s • w₁ + t • w₂).1 + (s • w₁ + t • w₂).2).im =
        s * (w₁.1 + w₁.2).im + t * (w₂.1 + w₂.2).im := by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_im,
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      ring
    rw [him]
    calc |s * (w₁.1 + w₁.2).im + t * (w₂.1 + w₂.2).im|
        ≤ |s * (w₁.1 + w₁.2).im| + |t * (w₂.1 + w₂.2).im| := abs_add_le _ _
      _ = s * |(w₁.1 + w₁.2).im| + t * |(w₂.1 + w₂.2).im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ < s * δ + t * δ := by
          rcases eq_or_lt_of_le hs with rfl | hs'
          · rw [zero_add] at hst; subst hst; simpa using hw₂
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁ hs')
              (mul_le_mul_of_nonneg_left hw₂.le ht)
      _ = δ := by rw [← add_mul, hst, one_mul]
  exact hconv.isConnected ⟨(0, 0), by simpa [mem_complexStripDomain] using hδ⟩

/-- Every real pair `((y : ℂ), (μ : ℂ))` lies in `complexStripDomain δ` for `0 < δ`. -/
theorem ofReal_prod_mem_complexStripDomain {δ : ℝ} (hδ : 0 < δ) (y μ : ℝ) :
    ((y : ℂ), (μ : ℂ)) ∈ complexStripDomain δ := by
  simpa [mem_complexStripDomain, ← Complex.ofReal_add] using hδ

private lemma hasDerivAt_phi₁C {a v p : ℝ} (hap : 0 ≤ a * p) {z : ℂ}
    (hne : cellMomentSumC 0 a v z p ≠ 0) :
    HasDerivAt (fun w ↦ phi₁C a v w p) (phi₂C a v z p) z := by
  have hd := (hasDerivAt_cellMomentSumC 1 (v := v) hap z).fun_div
    (hasDerivAt_cellMomentSumC 0 (v := v) hap z) hne
  convert hd using 1
  · ext w; rw [phi₁C_def]
  · rw [phi₂C_def]; field_simp [hne]

private lemma hasDerivAt_freeEnergyDeriv₁C_y {a v p : ℝ} (hap : 0 ≤ a * p) {y μ : ℂ}
    (hne : cellMomentSumC 0 a v (y + μ) p ≠ 0) :
    HasDerivAt (fun t ↦ freeEnergyDeriv₁C a v t p μ) (freeEnergyDeriv₂C a v y p μ) y := by
  have hlin : HasDerivAt (fun t : ℂ ↦ t + μ) 1 y := by simpa using (hasDerivAt_id y).add_const μ
  have hphi : HasDerivAt (fun t : ℂ ↦ phi₁C a v (t + μ) p) (phi₂C a v (y + μ) p) y := by
    simpa [Function.comp_def] using (hasDerivAt_phi₁C hap hne).comp y hlin
  have hq : HasDerivAt (fun t : ℂ ↦ -(t / (p : ℂ))) (-(1 / (p : ℂ))) y := by
    convert (hasDerivAt_id y).const_mul (-(1 / (p : ℂ))) using 1
    · ext t; simp [div_eq_mul_inv]; ring
    · simp [div_eq_mul_inv]
  simpa only [freeEnergyDeriv₁C_def, freeEnergyDeriv₂C_def] using hq.fun_add hphi

private lemma hasDerivAt_freeEnergyDeriv₁C_mu {a v p : ℝ} (hap : 0 ≤ a * p) {y μ : ℂ}
    (hne : cellMomentSumC 0 a v (y + μ) p ≠ 0) :
    HasDerivAt (fun t ↦ freeEnergyDeriv₁C a v y p t) (phi₂C a v (y + μ) p) μ := by
  have hlin : HasDerivAt (fun t : ℂ ↦ y + t) 1 μ := by
    simpa using (hasDerivAt_const μ y).fun_add (hasDerivAt_id μ)
  have hphi : HasDerivAt (fun t : ℂ ↦ phi₁C a v (y + t) p) (phi₂C a v (y + μ) p) μ := by
    simpa [Function.comp_def] using (hasDerivAt_phi₁C hap hne).comp μ hlin
  simpa only [freeEnergyDeriv₁C_def, zero_add] using
    (hasDerivAt_const μ (-(y / (p : ℂ)))).fun_add hphi

private lemma analyticAt_phi₁C {a v p : ℝ} (hap : 0 ≤ a * p) {z : ℂ}
    (hne : cellMomentSumC 0 a v z p ≠ 0) :
    AnalyticAt ℂ (fun w ↦ phi₁C a v w p) z := by
  have h1 := analyticOnNhd_cellMomentSumC 1 a v hap z trivial
  have h0 := analyticOnNhd_cellMomentSumC 0 a v hap z trivial
  change AnalyticAt ℂ (fun w ↦ cellMomentSumC 1 a v w p / cellMomentSumC 0 a v w p) z
  exact h1.div h0 hne

private lemma analyticOnNhd_freeEnergyDeriv₁C_of_ne_zero {a v p : ℝ} (hap : 0 ≤ a * p)
    {s : Set (ℂ × ℂ)} (hs : ∀ w ∈ s, cellMomentSumC 0 a v (w.1 + w.2) p ≠ 0) :
    AnalyticOnNhd ℂ (fun w : ℂ × ℂ ↦ freeEnergyDeriv₁C a v w.1 p w.2) s := fun w hw ↦ by
  have hsum : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.1 + q.2) w :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w).fun_add
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt w)
  have hphi : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ phi₁C a v (q.1 + q.2) p) w :=
    (analyticAt_phi₁C hap (hs w hw)).comp_of_eq hsum rfl
  have hq : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ -(q.1 * (p : ℂ)⁻¹)) w :=
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w).fun_mul analyticAt_const).fun_neg
  simpa only [freeEnergyDeriv₁C_def, div_eq_mul_inv] using hq.fun_add hphi

/-- Existence of a uniform complex strip domain `complexStripDomain δ` (`δ > 0`) on which
`freeEnergyDeriv₁C` is complex analytic, `cellMomentSumC 0` never vanishes, and `phi₂C` has
strictly positive real part. -/
theorem exists_complexStripDomain_analyticOnNhd {a v p₀ : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp₀ : 0 < p₀) :
    ∃ δ > 0,
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ ↦ freeEnergyDeriv₁C a v w.1 p₀ w.2)
        (complexStripDomain δ) ∧
      (∀ w ∈ complexStripDomain δ, cellMomentSumC 0 a v (w.1 + w.2) p₀ ≠ 0) ∧
      (∀ w ∈ complexStripDomain δ, 0 < (phi₂C a v (w.1 + w.2) p₀).re) := by
  obtain ⟨δ, hδ, hne, _, _, hre⟩ :=
    exists_pos_strip_cellMomentSumC_ne_zero_and_re_phi₂C_pos ha hv hp₀
  have hne' : ∀ w ∈ complexStripDomain δ, cellMomentSumC 0 a v (w.1 + w.2) p₀ ≠ 0 :=
    fun w hw ↦ hne _ (mem_complexStripDomain.mp hw)
  exact ⟨δ, hδ, analyticOnNhd_freeEnergyDeriv₁C_of_ne_zero (mul_pos ha hp₀).le hne',
    hne', fun w hw ↦ hre _ (mem_complexStripDomain.mp hw)⟩

/-! ### 2. Complex and real implicit-function theorems -/

private lemma implicit_deriv_eq_of_zero {𝕜 : Type*} [RCLike 𝕜] {F : 𝕜 × 𝕜 → 𝕜} {yBar : 𝕜 → 𝕜}
    {μ : 𝕜} {d₁ d₂ dy : 𝕜} (hF : DifferentiableAt 𝕜 F (yBar μ, μ))
    (hd₁ : HasDerivAt (fun y ↦ F (y, μ)) d₁ (yBar μ))
    (hd₂ : HasDerivAt (fun t ↦ F (yBar μ, t)) d₂ μ)
    (hy : HasDerivAt yBar dy μ) (hzero : (fun t ↦ F (yBar t, t)) =ᶠ[𝓝 μ] fun _ ↦ 0)
    (hd₁_ne : d₁ ≠ 0) : dy = -(1 / d₁) * d₂ := by
  have hf1 : (fderiv 𝕜 F (yBar μ, μ)) (1, 0) = d₁ := by
    have h := (hF.hasFDerivAt.comp (yBar μ) (hasFDerivAt_prodMk_left (yBar μ) μ)).hasDerivAt
    simpa [ContinuousLinearMap.inl_apply] using h.unique hd₁
  have hf2 : (fderiv 𝕜 F (yBar μ, μ)) (0, 1) = d₂ := by
    have h := (hF.hasFDerivAt.comp μ (hasFDerivAt_prodMk_right (yBar μ) μ)).hasDerivAt
    simpa [ContinuousLinearMap.inr_apply] using h.unique hd₂
  have hfF : HasFDerivAt F (d₁ • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
      d₂ • ContinuousLinearMap.snd 𝕜 𝕜 𝕜) (yBar μ, μ) := by
    convert hF.hasFDerivAt using 1
    ext
    · simp [hf1]
    · simp [hf2]
  have hcurve : HasDerivAt (fun t ↦ (yBar t, t)) (dy, (1 : 𝕜)) μ :=
    hy.prodMk (hasDerivAt_id μ)
  have hcomp := hfF.comp_hasDerivAt (f := fun t ↦ (yBar t, t)) μ hcurve
  have hzero' : HasDerivAt (fun t ↦ F (yBar t, t)) 0 μ :=
    (hasDerivAt_const μ (0 : 𝕜)).congr_of_eventuallyEq hzero
  have heq : d₁ * dy + d₂ = 0 := by
    simpa [smul_eq_mul, mul_comm, mul_one] using hcomp.unique hzero'
  calc dy = (1 / d₁) * (d₁ * dy) := by field_simp [hd₁_ne]
    _ = (1 / d₁) * (-d₂) := by rw [add_eq_zero_iff_eq_neg.mp heq]
    _ = -(1 / d₁) * d₂ := by ring

private lemma mem_ball_prod_iff {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {x₀ : α} {y₀ : β} {r : ℝ} {x : α} {y : β} :
    (x, y) ∈ Metric.ball (x₀, y₀) r ↔ x ∈ Metric.ball x₀ r ∧ y ∈ Metric.ball y₀ r := by
  simp [Metric.mem_ball, Prod.dist_eq]

/-- Holomorphic implicit function `μ ↦ ȳ(μ)` solving `E₁(y, p₀, μ) = 0` near `(y₀, μ₀)`. -/
theorem exists_analytic_implicit_y {a v p₀ y₀ μ₀ δ : ℝ} (ha : 0 < a) (_hv : 0 < v)
    (hp₀ : 0 < p₀) (hE1 : freeEnergyDeriv₁ a v y₀ p₀ μ₀ = 0)
    (hE2 : freeEnergyDeriv₂ a v y₀ p₀ μ₀ ≠ 0) (hδ : 0 < δ)
    (hstrip : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0) :
    ∃ D₁ D₂ : Set ℂ, ∃ yBar : ℂ → ℂ,
      IsOpen D₁ ∧ IsOpen D₂ ∧ (y₀ : ℂ) ∈ D₁ ∧ (μ₀ : ℂ) ∈ D₂ ∧
      D₁ ×ˢ D₂ ⊆ complexStripDomain δ ∧
      AnalyticOnNhd ℂ yBar D₂ ∧ Set.MapsTo yBar D₂ D₁ ∧ yBar (μ₀ : ℂ) = (y₀ : ℂ) ∧
      {w ∈ D₁ ×ˢ D₂ | freeEnergyDeriv₁C a v w.1 p₀ w.2 = 0} = {(yBar μ, μ) | μ ∈ D₂} ∧
      ∀ μ ∈ D₂, freeEnergyDeriv₂C a v (yBar μ) p₀ μ ≠ 0 ∧
        deriv yBar μ = -(1 / freeEnergyDeriv₂C a v (yBar μ) p₀ μ) *
          phi₂C a v (yBar μ + μ) p₀ := by
  have hap : 0 ≤ a * p₀ := (mul_pos ha hp₀).le
  let F : ℂ × ℂ → ℂ := fun w ↦ freeEnergyDeriv₁C a v w.1 p₀ w.2
  let G : ℂ × ℂ → ℂ := fun q ↦ F (q.2, q.1)
  have hF_an : AnalyticOnNhd ℂ F (complexStripDomain δ) :=
    analyticOnNhd_freeEnergyDeriv₁C_of_ne_zero hap
      (fun w hw ↦ hstrip _ (mem_complexStripDomain.mp hw))
  let swapCLM : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let Ω : Set (ℂ × ℂ) := Prod.swap ⁻¹' complexStripDomain δ
  have hΩ_open : IsOpen Ω := (isOpen_complexStripDomain δ).preimage continuous_swap
  have hG_an : AnalyticOnNhd ℂ G Ω := fun q hq ↦
    (hF_an _ hq).fun_comp (swapCLM.analyticAt q)
  let u : ℂ × ℂ := ((μ₀ : ℂ), (y₀ : ℂ))
  have hu_mem : u ∈ Ω := by
    change |(u.2 + u.1).im| < δ
    simpa [u, ← Complex.ofReal_add] using hδ
  have hGu : G u = 0 := by simp [G, F, u, hE1]
  have hG_ev : ∀ᶠ q in 𝓝 u, DifferentiableAt ℂ G q := by
    filter_upwards [hΩ_open.mem_nhds hu_mem] with q hq
    exact (hG_an q hq).differentiableAt
  have hd_u : HasDerivAt (fun y ↦ G (u.1, y)) (freeEnergyDeriv₂ a v y₀ p₀ μ₀ : ℂ) u.2 := by
    have hne : cellMomentSumC 0 a v ((y₀ : ℂ) + (μ₀ : ℂ)) p₀ ≠ 0 :=
      hstrip _ (by simpa [← Complex.ofReal_add] using hδ)
    simpa [G, F, u] using hasDerivAt_freeEnergyDeriv₁C_y hap hne
  have hd0 : (freeEnergyDeriv₂ a v y₀ p₀ μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE2
  have hpar : fderiv ℂ G u ∘L .inr ℂ ℂ ℂ =
      (ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 _ hd0) : ℂ →L[ℂ] ℂ) := by
    have hcomp := (hG_an u hu_mem).differentiableAt.hasFDerivAt.comp u.2
      (hasFDerivAt_prodMk_right u.1 u.2)
    ext; simp [hcomp.hasDerivAt.unique hd_u]
  obtain ⟨ψ, hψ_an, hψ_self, _, hψ_iff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG_ev ⟨_, hpar.symm⟩
  rw [hGu] at hψ_an hψ_self hψ_iff
  let yBar : ℂ → ℂ := fun μ ↦ ψ (μ, 0)
  have hyBar_self : yBar (μ₀ : ℂ) = (y₀ : ℂ) := hψ_self
  have h_iff_u : ∀ᶠ q in 𝓝 u, F (q.2, q.1) = 0 ↔ yBar q.1 = q.2 :=
    ((continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun q : ℂ × ℂ ↦ (q, (0 : ℂ))) u).tendsto.eventually hψ_iff)
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.mp h_iff_u
  let r₁ : ℝ := min r₀ (δ / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos hδ)
  have hyBar_an : ∀ᶠ μ in 𝓝 (μ₀ : ℂ), AnalyticAt ℂ yBar μ := by
    have hc : ContinuousAt (fun μ : ℂ ↦ (μ, (0 : ℂ))) (μ₀ : ℂ) :=
      continuousAt_id.prodMk continuousAt_const
    refine (hc.tendsto.eventually hψ_an).mono fun μ hμ ↦ ?_
    exact hμ.comp₂ analyticAt_id analyticAt_const
  have hyBar_cont : ContinuousAt yBar (μ₀ : ℂ) := (hyBar_an.self_of_nhds).continuousAt
  have hyBar_mem : ∀ᶠ μ in 𝓝 (μ₀ : ℂ), yBar μ ∈ Metric.ball (y₀ : ℂ) r₁ :=
    hyBar_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa [hyBar_self] using hr₁))
  have hE2_ne : ∀ᶠ μ in 𝓝 (μ₀ : ℂ), freeEnergyDeriv₂C a v (yBar μ) p₀ μ ≠ 0 := by
    have hne0 : cellMomentSumC 0 a v ((y₀ : ℂ) + (μ₀ : ℂ)) p₀ ≠ 0 :=
      hstrip _ (by simpa [← Complex.ofReal_add] using hδ)
    have hK0 : ContinuousAt (fun μ ↦ cellMomentSumC 0 a v (yBar μ + μ) p₀) (μ₀ : ℂ) :=
      ((analyticOnNhd_cellMomentSumC 0 a v hap _ trivial).continuousAt).comp
        (hyBar_cont.add continuousAt_id)
    have hK1 : ContinuousAt (fun μ ↦ cellMomentSumC 1 a v (yBar μ + μ) p₀) (μ₀ : ℂ) :=
      ((analyticOnNhd_cellMomentSumC 1 a v hap _ trivial).continuousAt).comp
        (hyBar_cont.add continuousAt_id)
    have hK2 : ContinuousAt (fun μ ↦ cellMomentSumC 2 a v (yBar μ + μ) p₀) (μ₀ : ℂ) :=
      ((analyticOnNhd_cellMomentSumC 2 a v hap _ trivial).continuousAt).comp
        (hyBar_cont.add continuousAt_id)
    have hcont : ContinuousAt (fun μ ↦ freeEnergyDeriv₂C a v (yBar μ) p₀ μ) (μ₀ : ℂ) := by
      simp_rw [freeEnergyDeriv₂C_def, phi₂C_def]
      exact continuousAt_const.add
        ((hK2.div hK0 (by simpa [hyBar_self] using hne0)).sub
          ((hK1.div hK0 (by simpa [hyBar_self] using hne0)).pow 2))
    exact hcont.eventually_ne (by simp [hyBar_self, hd0])
  obtain ⟨r₂₀, hr₂₀, hr₂₀_ball⟩ := Metric.mem_nhds_iff.mp (hyBar_an.and (hyBar_mem.and hE2_ne))
  let r₂ : ℝ := min r₂₀ r₁
  have hr₂ : 0 < r₂ := lt_min hr₂₀ hr₁
  let D₁ : Set ℂ := Metric.ball (y₀ : ℂ) r₁
  let D₂ : Set ℂ := Metric.ball (μ₀ : ℂ) r₂
  have hsub_strip : D₁ ×ˢ D₂ ⊆ complexStripDomain δ := fun w hw ↦ by
    rw [mem_complexStripDomain]
    have h1 : |(w.1 - (y₀ : ℂ)).im| < r₁ :=
      (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw.1)
    have h2 : |(w.2 - (μ₀ : ℂ)).im| < r₂ :=
      (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw.2)
    have him : (w.1 + w.2).im = (w.1 - (y₀ : ℂ)).im + (w.2 - (μ₀ : ℂ)).im := by
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [him]
    calc |(w.1 - (y₀ : ℂ)).im + (w.2 - (μ₀ : ℂ)).im|
        ≤ |(w.1 - (y₀ : ℂ)).im| + |(w.2 - (μ₀ : ℂ)).im| := abs_add_le _ _
      _ < r₁ + r₂ := add_lt_add h1 h2
      _ ≤ δ / 2 + δ / 2 :=
          add_le_add (min_le_right _ _) ((min_le_right _ _).trans (min_le_right _ _))
      _ = δ := add_halves δ
  have hD2_spec : ∀ μ ∈ D₂, AnalyticAt ℂ yBar μ ∧ yBar μ ∈ D₁ ∧
      freeEnergyDeriv₂C a v (yBar μ) p₀ μ ≠ 0 :=
    fun μ hμ ↦ hr₂₀_ball (Metric.ball_subset_ball (min_le_left _ _) hμ)
  have hzero_iff : ∀ {y μ : ℂ}, y ∈ D₁ → μ ∈ D₂ →
      (freeEnergyDeriv₁C a v y p₀ μ = 0 ↔ yBar μ = y) := fun hy hμ ↦
    hr₀_ball (mem_ball_prod_iff.mpr
      ⟨Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hμ,
        Metric.ball_subset_ball (min_le_left _ _) hy⟩)
  refine ⟨D₁, D₂, yBar, Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hr₁,
    Metric.mem_ball_self hr₂, hsub_strip, fun μ hμ ↦ (hD2_spec μ hμ).1,
    fun μ hμ ↦ (hD2_spec μ hμ).2.1, hyBar_self, ?_, fun μ hμ ↦ ?_⟩
  · ext ⟨y, μ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hμ⟩, hF0⟩
      exact ⟨μ, hμ, ((hzero_iff hy hμ).mp hF0), rfl⟩
    · rintro ⟨μ', hμ', rfl, rfl⟩
      have hy' := (hD2_spec μ' hμ').2.1
      exact ⟨⟨hy', hμ'⟩, (hzero_iff hy' hμ').mpr rfl⟩
  · obtain ⟨hyBar_an_μ, hyBar_D1, hE2_ne_μ⟩ := hD2_spec μ hμ
    have hw_mem : (yBar μ, μ) ∈ complexStripDomain δ := hsub_strip ⟨hyBar_D1, hμ⟩
    have hne_μ : cellMomentSumC 0 a v (yBar μ + μ) p₀ ≠ 0 :=
      hstrip _ (mem_complexStripDomain.mp hw_mem)
    have hzero_nhds : (fun t ↦ F (yBar t, t)) =ᶠ[𝓝 μ] fun _ ↦ 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hμ] with t ht
      exact (hzero_iff (hD2_spec t ht).2.1 ht).mpr rfl
    refine ⟨hE2_ne_μ, implicit_deriv_eq_of_zero (hF_an _ hw_mem).differentiableAt
      (hasDerivAt_freeEnergyDeriv₁C_y hap hne_μ) (hasDerivAt_freeEnergyDeriv₁C_mu hap hne_μ)
      hyBar_an_μ.differentiableAt.hasDerivAt hzero_nhds hE2_ne_μ⟩

/-- Self-contained complex analytic implicit function theorem on a uniform complex strip
`complexStripDomain δ` (`δ > 0`) obtained from `0 < a`, `0 < v`, `0 < p₀`. -/
theorem exists_complexStripDomain_implicit_y {a v p₀ y₀ μ₀ : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp₀ : 0 < p₀) (hE1 : freeEnergyDeriv₁ a v y₀ p₀ μ₀ = 0)
    (hE2 : freeEnergyDeriv₂ a v y₀ p₀ μ₀ ≠ 0) :
    ∃ δ > 0, ∃ D₁ D₂ : Set ℂ, ∃ yBar : ℂ → ℂ,
      IsOpen D₁ ∧ IsOpen D₂ ∧ (y₀ : ℂ) ∈ D₁ ∧ (μ₀ : ℂ) ∈ D₂ ∧
      D₁ ×ˢ D₂ ⊆ complexStripDomain δ ∧
      (∀ w ∈ complexStripDomain δ, cellMomentSumC 0 a v (w.1 + w.2) p₀ ≠ 0) ∧
      AnalyticOnNhd ℂ yBar D₂ ∧ Set.MapsTo yBar D₂ D₁ ∧ yBar (μ₀ : ℂ) = (y₀ : ℂ) ∧
      {w ∈ D₁ ×ˢ D₂ | freeEnergyDeriv₁C a v w.1 p₀ w.2 = 0} = {(yBar μ, μ) | μ ∈ D₂} ∧
      ∀ μ ∈ D₂, freeEnergyDeriv₂C a v (yBar μ) p₀ μ ≠ 0 ∧
        deriv yBar μ = -(1 / freeEnergyDeriv₂C a v (yBar μ) p₀ μ) *
          phi₂C a v (yBar μ + μ) p₀ := by
  obtain ⟨δ, hδ, _, hstrip, _⟩ := exists_complexStripDomain_analyticOnNhd ha hv hp₀
  have hstrip' : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0 := fun z hz ↦ by
    simpa using hstrip (z, 0) (by simpa [mem_complexStripDomain] using hz)
  obtain ⟨D₁, D₂, yBar, hD₁, hD₂, hy₀, hμ₀, hsub, han, hmap, hself, hset, hderiv⟩ :=
    exists_analytic_implicit_y ha hv hp₀ hE1 hE2 hδ hstrip'
  exact ⟨δ, hδ, D₁, D₂, yBar, hD₁, hD₂, hy₀, hμ₀, hsub, hstrip, han, hmap, hself, hset, hderiv⟩

/-- Real joint `(p, μ)` implicit function solving `E₁(y, p, μ) = 0` near `(y₀, p₀, μ₀)`. -/
theorem exists_real_implicit_y {a v p₀ y₀ μ₀ : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp₀ : 0 < p₀)
    (hE1 : freeEnergyDeriv₁ a v y₀ p₀ μ₀ = 0) (hE2 : freeEnergyDeriv₂ a v y₀ p₀ μ₀ ≠ 0) :
    ∃ D₁ D₂ D₃ : Set ℝ, ∃ yBar : ℝ × ℝ → ℝ,
      IsOpen D₁ ∧ IsOpen D₂ ∧ IsOpen D₃ ∧
      y₀ ∈ D₁ ∧ μ₀ ∈ D₂ ∧ p₀ ∈ D₃ ∧ D₃ ⊆ Set.Ioi 0 ∧
      ContDiffOn ℝ ⊤ yBar (D₃ ×ˢ D₂) ∧ ContinuousOn yBar (D₃ ×ˢ D₂) ∧
      yBar (p₀, μ₀) = y₀ ∧ (∀ p ∈ D₃, ∀ μ ∈ D₂, yBar (p, μ) ∈ D₁) ∧
      {(y, p, μ) : ℝ × ℝ × ℝ | y ∈ D₁ ∧ p ∈ D₃ ∧ μ ∈ D₂ ∧
          freeEnergyDeriv₁ a v y p μ = 0} =
        {(yBar (p, μ), p, μ) | (p : ℝ) (μ : ℝ) (_ : p ∈ D₃) (_ : μ ∈ D₂)} ∧
      ∀ p ∈ D₃, ∀ μ ∈ D₂,
        freeEnergyDeriv₂ a v (yBar (p, μ)) p μ ≠ 0 ∧
        HasDerivAt (fun t ↦ yBar (p, t))
          (-(1 / freeEnergyDeriv₂ a v (yBar (p, μ)) p μ) *
            deriv (fun t ↦ freeEnergyDeriv₁ a v (yBar (p, μ)) p t) μ) μ := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ freeEnergyDeriv₁ a v q.2 q.1.1 q.1.2
  let s : Set ((ℝ × ℝ) × ℝ) := (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Set.univ
  have hs : IsOpen s := (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  let L : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
  have hf : ContDiffOn ℝ ⊤ f s :=
    (contDiffOn_freeEnergyDeriv₁ ha.le hv).comp L.contDiff.contDiffOn fun q hq ↦
      ⟨trivial, hq.1.1, trivial⟩
  let u : (ℝ × ℝ) × ℝ := ((p₀, μ₀), y₀)
  have hu : u ∈ s := ⟨⟨hp₀, trivial⟩, trivial⟩
  have hdiff : DifferentiableAt ℝ f u :=
    (hf.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp)
  have hd : HasDerivAt (fun y ↦ f (u.1, y)) (freeEnergyDeriv₂ a v y₀ p₀ μ₀) u.2 :=
    hasDerivAt_freeEnergyDeriv₁ hv (mul_pos ha hp₀).le y₀ μ₀
  have hpar : fderiv ℝ f u ∘L .inr ℝ (ℝ × ℝ) ℝ =
      (ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hE2) : ℝ →L[ℝ] ℝ) := by
    have hcomp := hdiff.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)
    ext; simp [hcomp.hasDerivAt.unique hd]
  have hi : (fderiv ℝ f u ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := ⟨_, hpar.symm⟩
  obtain ⟨U, hU_open, huU, hU_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hf hs hu (by simp : (⊤ : ℕ∞ω) ≠ 0) hi
  have hu1 : (p₀, μ₀) ∈ U := huU
  let yBar : ℝ × ℝ → ℝ := (hf.contDiffAt (hs.mem_nhds hu)).implicitFunction (by simp) hi
  have hyBar_self : yBar (p₀, μ₀) = y₀ := ContDiffAt.implicitFunction_apply_self _ _ _
  have h_iff := ContDiffAt.eventually_apply_eq_iff_implicitFunction
    (hf.contDiffAt (hs.mem_nhds hu)) (by simp) hi
  simp only [f, u, hE1] at h_iff
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp h_iff
  have hyBar_cont : ContinuousAt yBar (p₀, μ₀) :=
    ContinuousOn.continuousAt hU_cd.continuousOn (hU_open.mem_nhds hu1)
  have hE2_cont : ContinuousAt (fun x : ℝ × ℝ ↦ freeEnergyDeriv₂ a v (yBar x) x.1 x.2)
      (p₀, μ₀) := by
    have hE2_at : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ freeEnergyDeriv₂ a v q.1 q.2.1 q.2.2)
        (y₀, p₀, μ₀) :=
      (contDiffOn_freeEnergyDeriv₂ ha.le hv).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hp₀, trivial⟩)
    exact hE2_at.comp_of_eq (hyBar_cont.prodMk (continuousAt_fst.prodMk continuousAt_snd))
      (by simp [hyBar_self])
  have hgood : ∀ᶠ x : ℝ × ℝ in 𝓝 (p₀, μ₀),
      x ∈ U ∧ yBar x ∈ Metric.ball y₀ r₁ ∧
      freeEnergyDeriv₂ a v (yBar x) x.1 x.2 ≠ 0 := by
    filter_upwards [hU_open.mem_nhds hu1,
      hyBar_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball.mpr (by rw [hyBar_self, dist_self]; exact hr₁))),
      hE2_cont.eventually_ne (by simpa [hyBar_self] using hE2)] with x hxU hxy hxE2
    exact ⟨hxU, hxy, hxE2⟩
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.mp hgood
  let r₃ : ℝ := min r₁ (min r₂ p₀)
  let r₂' : ℝ := min r₁ r₂
  have hr₃ : 0 < r₃ := lt_min hr₁ (lt_min hr₂ hp₀)
  have hr₂' : 0 < r₂' := lt_min hr₁ hr₂
  let D₁ : Set ℝ := Metric.ball y₀ r₁
  let D₂ : Set ℝ := Metric.ball μ₀ r₂'
  let D₃ : Set ℝ := Metric.ball p₀ r₃
  have hD₃_Ioi : D₃ ⊆ Set.Ioi 0 := fun p hp ↦ by
    have hlt : |p - p₀| < p₀ :=
      (by simpa [Real.dist_eq] using Metric.mem_ball.mp hp : |p - p₀| < r₃).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    change 0 < p
    linarith [(abs_lt.mp hlt).1]
  have hprod_spec : ∀ p ∈ D₃, ∀ μ ∈ D₂,
      (p, μ) ∈ U ∧ yBar (p, μ) ∈ D₁ ∧ freeEnergyDeriv₂ a v (yBar (p, μ)) p μ ≠ 0 :=
    fun p hp μ hμ ↦ hr₂_ball (mem_ball_prod_iff.mpr
      ⟨Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp,
        Metric.ball_subset_ball (min_le_right _ _) hμ⟩)
  have hzero_iff : ∀ {y p μ : ℝ}, y ∈ D₁ → p ∈ D₃ → μ ∈ D₂ →
      (freeEnergyDeriv₁ a v y p μ = 0 ↔ yBar (p, μ) = y) := fun hy hp hμ ↦
    hr₁_ball (mem_ball_prod_iff.mpr ⟨mem_ball_prod_iff.mpr
      ⟨Metric.ball_subset_ball (min_le_left _ _) hp,
        Metric.ball_subset_ball (min_le_left _ _) hμ⟩, hy⟩)
  have hU_sub : D₃ ×ˢ D₂ ⊆ U := fun ⟨p, μ⟩ ⟨hp, hμ⟩ ↦ (hprod_spec p hp μ hμ).1
  refine ⟨D₁, D₂, D₃, yBar, Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₂', Metric.mem_ball_self hr₃,
    hD₃_Ioi, hU_cd.mono hU_sub, (hU_cd.mono hU_sub).continuousOn, hyBar_self,
    fun p hp μ hμ ↦ (hprod_spec p hp μ hμ).2.1, ?_, fun p hp μ hμ ↦ ?_⟩
  · ext ⟨y, p, μ⟩
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, hp, hμ, hE1'⟩
      exact ⟨p, μ, hp, hμ, (hzero_iff hy hp hμ).mp hE1', rfl, rfl⟩
    · rintro ⟨p', μ', hp', hμ', rfl, rfl, rfl⟩
      have hy' := (hprod_spec p' hp' μ' hμ').2.1
      exact ⟨hy', hp', hμ', (hzero_iff hy' hp' hμ').mpr rfl⟩
  · have hp_pos : 0 < p := hD₃_Ioi hp
    have hE2_ne := (hprod_spec p hp μ hμ).2.2
    let F : ℝ × ℝ → ℝ := fun w ↦ freeEnergyDeriv₁ a v w.1 p w.2
    have hF_diff : DifferentiableAt ℝ F (yBar (p, μ), μ) := by
      have hcd : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ freeEnergyDeriv₁ a v q.1 q.2.1 q.2.2)
          (yBar (p, μ), p, μ) :=
        (contDiffOn_freeEnergyDeriv₁ ha.le hv).contDiffAt
          ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hp_pos, trivial⟩)
      have hg : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1, p, w.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (yBar (p, μ), μ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
          ((hasFDerivAt_const _ _).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp (yBar (p, μ), μ) hg).differentiableAt
    have hy_diff : DifferentiableAt ℝ (fun t ↦ yBar (p, t)) μ :=
      ((hU_cd.contDiffAt (hU_open.mem_nhds (hprod_spec p hp μ hμ).1)).comp μ
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hzero_nhds : (fun t ↦ F (yBar (p, t), t)) =ᶠ[𝓝 μ] fun _ ↦ 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hμ] with t ht
      exact (hzero_iff (hprod_spec p hp t ht).2.1 hp ht).mpr rfl
    have hderiv_eq := implicit_deriv_eq_of_zero hF_diff
      (hasDerivAt_freeEnergyDeriv₁ hv (mul_pos ha hp_pos).le (yBar (p, μ)) μ)
      (hasDerivAt_freeEnergyDeriv₁_mu hv (mul_pos ha hp_pos).le (yBar (p, μ)) μ)
      hy_diff.hasDerivAt hzero_nhds hE2_ne
    refine ⟨hE2_ne, ?_⟩
    rw [(hasDerivAt_freeEnergyDeriv₁_mu hv (mul_pos ha hp_pos).le (yBar (p, μ)) μ).deriv]
    simpa only [← hderiv_eq] using hy_diff.hasDerivAt

/-! ### 3. Real inverse `xBar`, `muBar`, and complex `μ̄(y)` -/

/-- Strict monotonicity of `x ↦ p * phi₁ a v x p` on `ℝ` for `0 < a`, `0 < v`, `0 < p`. -/
theorem strictMono_mul_phi₁ {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    StrictMono (fun x ↦ p * phi₁ a v x p) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hd : HasDerivAt (fun t ↦ p * phi₁ a v t p) (p * phi₂ a v x p) x :=
    (hasDerivAt_phi₁ hv.le (mul_pos ha hp).le x).const_mul p
  rw [hd.deriv]
  exact mul_pos hp (pos_phi₂ ha hv hp x)

/-- Smoothness (`C^⊤`) of `x ↦ p * phi₁ a v x p` on `ℝ` for `0 ≤ a`, `0 ≤ v`, `0 < p`. -/
theorem contDiff_mul_phi₁ {a v p : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hp : 0 < p) :
    ContDiff ℝ ⊤ (fun x ↦ p * phi₁ a v x p) := by
  rw [← contDiffOn_univ]
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ phi₁ a v x p) Set.univ :=
    (contDiffOn_phi₁ ha hv).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ _ ↦ ⟨trivial, hp⟩
  exact contDiffOn_const.mul h1

/-- Limit `p * phi₁ a v x p → 0` as `x → -∞` for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem tendsto_mul_phi₁_atBot {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p) :
    Tendsto (fun x ↦ p * phi₁ a v x p) atBot (𝓝 0) := by
  have hap : 0 ≤ a * p := (mul_pos ha hp).le
  have hsumC : Summable fun n : ℕ ↦ (n : ℝ) ^ 1 * v ^ n / (n.factorial : ℝ) *
      Real.exp (0 * n - (0 * 0 / 2) * (n : ℝ) ^ 2) :=
    summable_cellMomentSum 1 (a := 0) (p := 0) (v := v) (by norm_num) 0
  let C : ℝ := ∑' n : ℕ, (n : ℝ) ^ 1 * v ^ n / (n.factorial : ℝ) *
    Real.exp (0 * n - (0 * 0 / 2) * (n : ℝ) ^ 2)
  have hle : ∀ x : ℝ, x ≤ 0 → p * phi₁ a v x p ≤ p * C * Real.exp x := fun x hx ↦ by
    have hK0 : 1 ≤ cellMomentSum 0 a v x p := one_le_cellMomentSum_zero hv hap x
    have hK1_nonneg : 0 ≤ cellMomentSum 1 a v x p := by
      rw [cellMomentSum_def]; exact tsum_nonneg fun _ ↦ by positivity
    have hphi_le : phi₁ a v x p ≤ cellMomentSum 1 a v x p := by
      rw [phi₁_def]; exact div_le_self hK1_nonneg hK0
    have hK1_le : cellMomentSum 1 a v x p ≤ C * Real.exp x := by
      rw [cellMomentSum_def, ← tsum_mul_right]
      refine (summable_cellMomentSum 1 hap x).tsum_le_tsum (fun n ↦ ?_) (hsumC.mul_right _)
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hexp : Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) ≤ Real.exp x :=
          Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ a * p / 2 * (n : ℝ) ^ 2 by positivity])
        calc (n : ℝ) ^ 1 * v ^ n / (n.factorial : ℝ) *
              Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)
            ≤ (n : ℝ) ^ 1 * v ^ n / (n.factorial : ℝ) * Real.exp x := by gcongr
          _ = (n : ℝ) ^ 1 * v ^ n / (n.factorial : ℝ) *
                Real.exp (0 * n - (0 * 0 / 2) * (n : ℝ) ^ 2) * Real.exp x := by simp
    calc p * phi₁ a v x p ≤ p * cellMomentSum 1 a v x p := mul_le_mul_of_nonneg_left hphi_le hp.le
      _ ≤ p * (C * Real.exp x) := mul_le_mul_of_nonneg_left hK1_le hp.le
      _ = p * C * Real.exp x := by ring
  have hnonneg : ∀ x : ℝ, 0 ≤ p * phi₁ a v x p := fun x ↦ by
    rw [phi₁_def]
    have hK0 : 0 < cellMomentSum 0 a v x p :=
      lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv hap x)
    have hK1 : 0 ≤ cellMomentSum 1 a v x p := by
      rw [cellMomentSum_def]; exact tsum_nonneg fun _ ↦ by positivity
    positivity
  have htop : Tendsto (fun x : ℝ ↦ p * C * Real.exp x) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot).const_mul (p * C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall hnonneg) (eventually_le_atBot 0 |>.mono hle)

/-- Limit `p * phi₁ a v x p → +∞` as `x → +∞` for `0 < a`, `0 < v`, `0 < p`. -/
theorem tendsto_mul_phi₁_atTop {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (fun x ↦ p * phi₁ a v x p) atTop atTop := by
  have hap : 0 ≤ a * p := (mul_pos ha hp).le
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * B / p)
  let M₁ : ℕ := M + 1
  have hM₁ : 2 * B / p ≤ (M₁ : ℝ) := hM.le.trans (by exact_mod_cast Nat.le_succ M)
  let w : ℝ → ℕ → ℝ := fun x n ↦
    v ^ n / (n.factorial : ℝ) * Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)
  let C : ℝ := ∑ n ∈ Finset.range M₁, v ^ n / (n.factorial : ℝ)
  let D : ℝ := v ^ M₁ / (M₁.factorial : ℝ) * Real.exp (-(a * p / 2) * (M₁ : ℝ) ^ 2)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hD : 0 < D := by positivity
  refine ⟨max 0 (Real.log ((C + 1) / D)), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
  have hxlog : Real.log ((C + 1) / D) ≤ x := (le_max_right _ _).trans hx
  have hCD : C ≤ D * Real.exp x := by
    have h1 : (C + 1) / D ≤ Real.exp x := by
      calc (C + 1) / D = Real.exp (Real.log ((C + 1) / D)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp x := Real.exp_le_exp.mpr hxlog
    linarith [(div_le_iff₀ hD).mp h1]
  have hs0 : ∀ y, Summable (w y) := fun y ↦
    (summable_cellMomentSum 0 hap y (v := v)).congr fun n ↦ by simp [w]
  have hw_nonneg : ∀ y n, 0 ≤ w y n := fun y n ↦ by dsimp only [w]; positivity
  have hsplit0 : cellMomentSum 0 a v x p =
      (∑ n ∈ Finset.range M₁, w x n) + ∑' m : ℕ, w x (m + M₁) := by
    rw [cellMomentSum_def]
    simp_rw [pow_zero, one_mul]
    exact ((hs0 x).sum_add_tsum_nat_add M₁).symm
  have hhead_le : ∑ n ∈ Finset.range M₁, w x n ≤ w x M₁ := by
    have hle1 : ∑ n ∈ Finset.range M₁, w x n ≤ C * Real.exp (x * M) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hexp : Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) ≤ Real.exp (x * M) :=
        Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ a * p / 2 * (n : ℝ) ^ 2 by positivity])
      dsimp only [w]; gcongr
    have hM₁_eq : w x M₁ = D * Real.exp (x * M₁) := by
      simp only [w, D, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hM₁_exp : Real.exp (x * M₁) = Real.exp (x * M) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; simp only [M₁]; push_cast; ring
    rw [hM₁_eq, hM₁_exp]
    calc ∑ n ∈ Finset.range M₁, w x n ≤ C * Real.exp (x * M) := hle1
      _ ≤ (D * Real.exp x) * Real.exp (x * M) := by gcongr
      _ = D * (Real.exp (x * M) * Real.exp x) := by ring
  have htail_ge : w x M₁ ≤ ∑' m : ℕ, w x (m + M₁) := by
    simpa using ((summable_nat_add_iff M₁).mpr (hs0 x)).le_tsum 0 fun m _ ↦ hw_nonneg x _
  have hK0_le : cellMomentSum 0 a v x p ≤ 2 * ∑' m : ℕ, w x (m + M₁) := by
    linarith [hsplit0, hhead_le, htail_ge]
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * w x n :=
    (summable_cellMomentSum 1 hap x (v := v)).congr fun n ↦ by simp [w]; ring
  have hK1_ge : (M₁ : ℝ) * ∑' m : ℕ, w x (m + M₁) ≤ cellMomentSum 1 a v x p := by
    have h1 : cellMomentSum 1 a v x p =
        (∑ n ∈ Finset.range M₁, (n : ℝ) * w x n) +
          ∑' m : ℕ, ((m + M₁ : ℕ) : ℝ) * w x (m + M₁) := by
      rw [cellMomentSum_def]
      have hsub : (fun n : ℕ ↦ (n : ℝ) ^ 1 * v ^ n / (n.factorial : ℝ) *
          Real.exp (x * (n : ℝ) - (a * p / 2) * (n : ℝ) ^ 2)) =
          fun n : ℕ ↦ (n : ℝ) * w x n := by
        ext n; simp [w]; ring
      rw [hsub]
      exact (hs1.sum_add_tsum_nat_add M₁).symm
    have hhead_nn : 0 ≤ ∑ n ∈ Finset.range M₁, (n : ℝ) * w x n :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (hw_nonneg x n)
    have htail_le : (M₁ : ℝ) * ∑' m : ℕ, w x (m + M₁) ≤
        ∑' m : ℕ, ((m + M₁ : ℕ) : ℝ) * w x (m + M₁) := by
      rw [← tsum_mul_left]
      refine (((summable_nat_add_iff M₁).mpr (hs0 x)).mul_left _).tsum_le_tsum (fun m ↦ ?_)
        ((summable_nat_add_iff M₁).mpr hs1)
      have hm : (M₁ : ℝ) ≤ ((m + M₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M₁ m
      exact mul_le_mul_of_nonneg_right hm (hw_nonneg x _)
    linarith
  have hK0_pos : 0 < cellMomentSum 0 a v x p := pos_cellMomentSum 0 hv hap x
  have hphi_ge : (M₁ : ℝ) / 2 ≤ phi₁ a v x p := by
    rw [phi₁_def, le_div_iff₀ hK0_pos]
    have hmul : ((M₁ : ℝ) / 2) * cellMomentSum 0 a v x p ≤
        (M₁ : ℝ) * ∑' m : ℕ, w x (m + M₁) := by
      nlinarith [hK0_le, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
    exact hmul.trans hK1_ge
  calc B = p * ((2 * B / p) / 2) := by field_simp [hp.ne']
    _ ≤ p * ((M₁ : ℝ) / 2) := by gcongr
    _ ≤ p * phi₁ a v x p := by gcongr

/-- Surjectivity of `x ↦ p * phi₁ a v x p` onto `(0, ∞)` for `0 < a`, `0 < v`, `0 < p`. -/
theorem exists_mul_phi₁_eq {a v p y : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (hy : 0 < y) :
    ∃ x : ℝ, p * phi₁ a v x p = y := by
  have hcont : Continuous (fun x ↦ p * phi₁ a v x p) :=
    (contDiff_mul_phi₁ ha.le hv.le hp).continuous
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    ((tendsto_mul_phi₁_atBot ha hv.le hp).eventually (gt_mem_nhds hy))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_mul_phi₁_atTop ha hv hp).eventually (eventually_gt_atTop y))
  have hle : A ≤ max A B := le_max_left A B
  have hmem : y ∈ Set.Icc (p * phi₁ a v A p) (p * phi₁ a v (max A B) p) :=
    ⟨(hA A le_rfl).le, (hB (max A B) (le_max_right A B)).le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont.continuousOn hmem
  exact ⟨x, hx⟩

/-- Inverse `x̄(y)` of `x ↦ p * phi₁ a v x p` on `(0, ∞)` (totalized to `0` off the domain). -/
@[expose]
def xBar (a v p y : ℝ) : ℝ := by
  classical
  exact if h : 0 < a ∧ 0 < v ∧ 0 < p ∧ 0 < y then
    Classical.choose (exists_mul_phi₁_eq h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Unfolding formula for `xBar`. -/
theorem xBar_def (a v p y : ℝ) :
    xBar a v p y = by
      classical
      exact if h : 0 < a ∧ 0 < v ∧ 0 < p ∧ 0 < y then
        Classical.choose (exists_mul_phi₁_eq h.1 h.2.1 h.2.2.1 h.2.2.2) else 0 := rfl

/-- Real chemical potential `μ̄(y) = x̄(y) - y` solving `E₁(y, p, μ̄(y)) = 0` for `y > 0`. -/
@[expose]
def muBar (a v p y : ℝ) : ℝ := xBar a v p y - y

/-- Unfolding formula for `muBar`. -/
theorem muBar_def (a v p y : ℝ) : muBar a v p y = xBar a v p y - y := rfl

/-- Defining equation `p * φ₁(x̄(y), p) = y` for `0 < a`, `0 < v`, `0 < p`, `0 < y`. -/
theorem mul_phi₁_xBar {a v p y : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (hy : 0 < y) :
    p * phi₁ a v (xBar a v p y) p = y := by
  classical
  have h : 0 < a ∧ 0 < v ∧ 0 < p ∧ 0 < y := ⟨ha, hv, hp, hy⟩
  rw [xBar_def, dite_eq_left h]
  exact Classical.choose_spec (exists_mul_phi₁_eq h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- Left-inverse property `x̄(p * φ₁(x, p)) = x` for `0 < a`, `0 < v`, `0 < p`. -/
theorem xBar_mul_phi₁ {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (x : ℝ) :
    xBar a v p (p * phi₁ a v x p) = x := by
  have hap : 0 ≤ a * p := (mul_pos ha hp).le
  have hy : 0 < p * phi₁ a v x p := by
    rw [phi₁_def]
    exact mul_pos hp (div_pos (pos_cellMomentSum 1 hv hap x) (pos_cellMomentSum 0 hv hap x))
  exact (strictMono_mul_phi₁ ha hv hp).injective (mul_phi₁_xBar ha hv hp hy)

/-- `muBar a v p y` solves `E₁(y, p, μ̄(y)) = 0` for `0 < a`, `0 < v`, `0 < p`, `0 < y`. -/
theorem freeEnergyDeriv₁_muBar {a v p y : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p)
    (hy : 0 < y) : freeEnergyDeriv₁ a v y p (muBar a v p y) = 0 := by
  rw [freeEnergyDeriv₁_eq_neg_add_phi₁, muBar_def, add_sub_cancel]
  have h := mul_phi₁_xBar ha hv hp hy
  have hphi : phi₁ a v (xBar a v p y) p = y / p := (eq_div_iff hp.ne').mpr (by linarith)
  rw [hphi]; ring

/-- Characterization of solutions to `E₁(y, p, μ) = 0` via `muBar` for `0 < a, 0 < v, 0 < p`. -/
theorem freeEnergyDeriv₁_eq_zero_iff_eq_muBar {a v p : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp : 0 < p) (y μ : ℝ) :
    freeEnergyDeriv₁ a v y p μ = 0 ↔ 0 < y ∧ μ = muBar a v p y := by
  constructor
  · intro hE1
    have hy : 0 < y := pos_of_freeEnergyDeriv₁_eq_zero ha hv hp hE1
    rw [freeEnergyDeriv₁_eq_neg_add_phi₁] at hE1
    have hmul : p * phi₁ a v (y + μ) p = y := by
      have : phi₁ a v (y + μ) p = y / p := by linarith
      rw [this]; field_simp [hp.ne']
    have hx : y + μ = xBar a v p y := by
      calc y + μ = xBar a v p (p * phi₁ a v (y + μ) p) := (xBar_mul_phi₁ ha hv hp (y + μ)).symm
        _ = xBar a v p y := by rw [hmul]
    exact ⟨hy, by rw [muBar_def]; linarith⟩
  · rintro ⟨hy, rfl⟩
    exact freeEnergyDeriv₁_muBar ha hv hp hy

/-- Strict monotonicity of `xBar a v p` on `(0, ∞)`. -/
theorem strictMonoOn_xBar {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    StrictMonoOn (xBar a v p) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  have hge := (strictMono_mul_phi₁ ha hv hp).monotone (not_lt.mp hle)
  rw [mul_phi₁_xBar ha hv hp hy₁, mul_phi₁_xBar ha hv hp hy₂] at hge
  linarith

/-- Smoothness (`C^⊤`) of `xBar a v p` on `(0, ∞)`. -/
theorem contDiffOn_xBar {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    ContDiffOn ℝ ⊤ (xBar a v p) (Set.Ioi 0) := by
  intro y₀ hy₀
  let x₀ : ℝ := xBar a v p y₀
  let f : ℝ → ℝ := fun t ↦ p * phi₁ a v t p
  have hf_cd : ContDiffAt ℝ ⊤ f x₀ := (contDiff_mul_phi₁ ha.le hv.le hp).contDiffAt
  let d : ℝ := p * phi₂ a v x₀ p
  have hd_pos : 0 < d := mul_pos hp (pos_phi₂ ha hv hp x₀)
  have hd : HasDerivAt f d x₀ := (hasDerivAt_phi₁ hv.le (mul_pos ha hp).le x₀).const_mul p
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 d hd_pos.ne')
  have hf' : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) x₀ := by
    convert hd.hasFDerivAt using 1; ext; simp [L]
  have hloc := hf_cd.to_localInverse hf' (by simp : (⊤ : ℕ∞ω) ≠ 0)
  have hstrict : HasStrictFDerivAt f (L : ℝ →L[ℝ] ℝ) x₀ := hf_cd.hasStrictFDerivAt hf' (by simp)
  have huniq : ∀ᶠ y in 𝓝 (f x₀), xBar a v p y = hf_cd.localInverse hf' (by simp) y :=
    hstrict.localInverse_unique (Eventually.of_forall (xBar_mul_phi₁ ha hv hp))
  have hfy : f x₀ = y₀ := mul_phi₁_xBar ha hv hp hy₀
  rw [hfy] at hloc huniq
  exact (hloc.congr_of_eventuallyEq huniq).contDiffWithinAt

/-- Smoothness (`C^⊤`) of `muBar a v p` on `(0, ∞)`. -/
theorem contDiffOn_muBar {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    ContDiffOn ℝ ⊤ (muBar a v p) (Set.Ioi 0) := by
  have h : muBar a v p = fun y ↦ xBar a v p y - y := funext fun y ↦ muBar_def a v p y
  rw [h]
  exact (contDiffOn_xBar ha hv hp).sub contDiffOn_id

/-- Exact derivative of `xBar a v p` on `(0, ∞)`. -/
theorem hasDerivAt_xBar {a v p y : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (hy : 0 < y) :
    HasDerivAt (xBar a v p) (1 / (p * phi₂ a v (xBar a v p y) p)) y := by
  let x₀ : ℝ := xBar a v p y
  let f : ℝ → ℝ := fun t ↦ p * phi₁ a v t p
  have hf_cd : ContDiffAt ℝ ⊤ f x₀ := (contDiff_mul_phi₁ ha.le hv.le hp).contDiffAt
  have hd_pos : 0 < p * phi₂ a v x₀ p := mul_pos hp (pos_phi₂ ha hv hp x₀)
  have hstrict : HasStrictDerivAt f (p * phi₂ a v x₀ p) x₀ :=
    hf_cd.hasStrictFDerivAt
      ((hasDerivAt_phi₁ hv.le (mul_pos ha hp).le x₀).const_mul p).hasFDerivAt (by simp)
  have hinv := hstrict.to_local_left_inverse hd_pos.ne'
    (Eventually.of_forall (xBar_mul_phi₁ ha hv hp))
  have hfy : f x₀ = y := mul_phi₁_xBar ha hv hp hy
  rw [hfy] at hinv
  simpa only [one_div] using hinv.hasDerivAt

/-- Exact derivative of `muBar a v p` on `(0, ∞)` in terms of `phi₂` and `freeEnergyDeriv₂`. -/
theorem hasDerivAt_muBar {a v p y : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (hy : 0 < y) :
    HasDerivAt (muBar a v p) (1 / (p * phi₂ a v (xBar a v p y) p) - 1) y ∧
      1 / (p * phi₂ a v (xBar a v p y) p) - 1 =
        -freeEnergyDeriv₂ a v y p (muBar a v p y) /
          (freeEnergyDeriv₂ a v y p (muBar a v p y) + 1 / p) := by
  have hd : HasDerivAt (muBar a v p) (1 / (p * phi₂ a v (xBar a v p y) p) - 1) y := by
    have h : muBar a v p = fun t ↦ xBar a v p t - t := funext fun t ↦ muBar_def a v p t
    rw [h]
    exact (hasDerivAt_xBar ha hv hp hy).sub (hasDerivAt_id y)
  have hphi2 := pos_phi₂ ha hv hp (xBar a v p y)
  have heq : 1 / (p * phi₂ a v (xBar a v p y) p) - 1 =
      -freeEnergyDeriv₂ a v y p (muBar a v p y) /
        (freeEnergyDeriv₂ a v y p (muBar a v p y) + 1 / p) := by
    rw [freeEnergyDeriv₂_def, muBar_def, add_sub_cancel]
    have hden : -(1 / p) + phi₂ a v (xBar a v p y) p + 1 / p = phi₂ a v (xBar a v p y) p := by ring
    rw [hden]
    field_simp [hp.ne', hphi2.ne']
    ring
  exact ⟨hd, heq⟩

/-- Noshiro–Warschawski global injectivity of `z ↦ p₀ * phi₁C a v z p₀` on the complex strip
`{z : ℂ | |z.im| < δ}` whenever `cellMomentSumC 0 ≠ 0` and `0 < (phi₂C ...).re` thereon. -/
theorem injOn_mul_phi₁C_strip {a v p₀ δ : ℝ} (ha : 0 < a) (hp₀ : 0 < p₀) (_hδ : 0 < δ)
    (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    (hre : ∀ z : ℂ, |z.im| < δ → 0 < (phi₂C a v z p₀).re) :
    Set.InjOn (fun z : ℂ ↦ (p₀ : ℂ) * phi₁C a v z p₀) {z : ℂ | |z.im| < δ} := by
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne_z
  have hsub : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne_z)
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * (z₂ - z₁)
  have hγ_strip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(γ t).im| < δ := fun t ht ↦ by
    have him : (γ t).im = (1 - t) * z₁.im + t * z₂.im := by
      simp only [γ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.sub_im]
      ring
    rw [him]
    have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : 0 ≤ t := ht.1
    calc |(1 - t) * z₁.im + t * z₂.im|
        ≤ |(1 - t) * z₁.im| + |t * z₂.im| := abs_add_le _ _
      _ = (1 - t) * |z₁.im| + t * |z₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
      _ < (1 - t) * δ + t * δ := by
          rcases eq_or_lt_of_le h1 with rfl | h1'
          · simpa using hz₁
          · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hz₁.le h0)
              (mul_lt_mul_of_pos_left hz₂ h1')
      _ = δ := by ring
  let F : ℂ → ℂ := fun z ↦ (p₀ : ℂ) * phi₁C a v z p₀
  let g : ℝ → ℂ := fun t ↦ (p₀ : ℂ) * phi₂C a v (γ t) p₀
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro t ht
    have han : AnalyticAt ℂ (fun z ↦ (p₀ : ℂ) * phi₂C a v z p₀) (γ t) := by
      have h0 := analyticOnNhd_cellMomentSumC 0 a v (mul_pos ha hp₀).le (γ t) trivial
      have h1 := analyticOnNhd_cellMomentSumC 1 a v (mul_pos ha hp₀).le (γ t) trivial
      have h2 := analyticOnNhd_cellMomentSumC 2 a v (mul_pos ha hp₀).le (γ t) trivial
      have hne_t := hne _ (hγ_strip t ht)
      have hphi : AnalyticAt ℂ (fun z ↦ phi₂C a v z p₀) (γ t) := by
        change AnalyticAt ℂ (fun z ↦ cellMomentSumC 2 a v z p₀ / cellMomentSumC 0 a v z p₀ -
          (cellMomentSumC 1 a v z p₀ / cellMomentSumC 0 a v z p₀) ^ 2) (γ t)
        exact (h2.div h0 hne_t).sub ((h1.div h0 hne_t).pow 2)
      exact analyticAt_const.mul hphi
    have hγ_cont : ContinuousAt γ t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    exact (han.continuousAt.comp hγ_cont).continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (γ s)) (g t * (z₂ - z₁)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγ_deriv : HasDerivAt γ (z₂ - z₁) t := by
      have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [γ] using (hasDerivAt_const t z₁).fun_add (hof.mul_const (z₂ - z₁))
    have hF_deriv : HasDerivAt F (g t) (γ t) :=
      (hasDerivAt_phi₁C (mul_pos ha hp₀).le (hne _ (hγ_strip t ht))).const_mul (p₀ : ℂ)
    exact hF_deriv.comp t hγ_deriv
  have hint : IntervalIntegrable (fun t ↦ g t * (z₂ - z₁)) volume 0 1 :=
    (hg_cont.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hγ0 : γ 0 = z₁ := by simp [γ]
  have hγ1 : γ 1 = z₂ := by simp [γ]
  have heq' : F z₂ = F z₁ := heq.symm
  rw [hγ0, hγ1, heq', sub_self, intervalIntegral.integral_mul_const] at hFTC
  have hint_g : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hre_pos : 0 < (∫ t in (0 : ℝ)..1, g t).re := by
    change 0 < RCLike.re (∫ t in (0 : ℝ)..1, g t)
    rw [← intervalIntegral.intervalIntegral_re hint_g]
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    · exact Complex.continuous_re.comp_continuousOn hg_cont
    · intro t ht
      have hpos := hre _ (hγ_strip t ⟨ht.1.le, ht.2⟩)
      change 0 ≤ ((p₀ : ℂ) * phi₂C a v (γ t) p₀).re
      simpa using (mul_pos hp₀ hpos).le
    · have hpos := hre _ (hγ_strip 0 (Set.left_mem_Icc.mpr zero_le_one))
      change 0 < ((p₀ : ℂ) * phi₂C a v (γ 0) p₀).re
      simpa using mul_pos hp₀ hpos
  have hint_ne : (∫ t in (0 : ℝ)..1, g t) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  exact absurd hFTC.symm (mul_ne_zero hint_ne hsub).symm

private lemma exists_localInverse_ball {a v p₀ δ y₀ : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp₀ : 0 < p₀) (hδ : 0 < δ) (hy₀ : 0 < y₀)
    (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0) :
    ∃ p : ℝ × (ℂ → ℂ), 0 < p.1 ∧ p.1 ≤ δ / 4 ∧
      AnalyticOnNhd ℂ p.2 (Metric.ball (y₀ : ℂ) p.1) ∧
      ∀ y ∈ Metric.ball (y₀ : ℂ) p.1,
        |(p.2 y).im| < δ / 4 ∧ (p₀ : ℂ) * phi₁C a v (p.2 y) p₀ = y := by
  let x₀ : ℝ := xBar a v p₀ y₀
  let F : ℂ → ℂ := fun z ↦ (p₀ : ℂ) * phi₁C a v z p₀
  have hap : 0 ≤ a * p₀ := (mul_pos ha hp₀).le
  have hS1_open : IsOpen {z : ℂ | |z.im| < δ / 4} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hx₀_S1 : (x₀ : ℂ) ∈ {z : ℂ | |z.im| < δ / 4} := by simpa using by positivity
  have hF_an : AnalyticAt ℂ F (x₀ : ℂ) :=
    analyticAt_const.mul (analyticAt_phi₁C hap (hne _ (by simpa using hδ)))
  have hF_deriv : HasDerivAt F ((p₀ : ℂ) * phi₂C a v (x₀ : ℂ) p₀) (x₀ : ℂ) :=
    (hasDerivAt_phi₁C hap (hne _ (by simpa using hδ))).const_mul (p₀ : ℂ)
  have hd_ne : (p₀ : ℂ) * phi₂C a v (x₀ : ℂ) p₀ ≠ 0 := by
    rw [phi₂C_ofReal, ← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr (mul_pos hp₀ (pos_phi₂ ha hv hp₀ x₀)).ne'
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 _ hd_ne)
  have hL : fderiv ℂ F (x₀ : ℂ) = (L : ℂ →L[ℂ] ℂ) := by
    ext; simp [L, hF_deriv.deriv]
  obtain ⟨Θ, hΘ_coe, hx₀_src, hΘ_sub, _, hΘ_symm⟩ :=
    hF_an.exists_openPartialHomeomorph hL (hS1_open.mem_nhds hx₀_S1)
  have hFx₀ : Θ (x₀ : ℂ) = (y₀ : ℂ) := by
    rw [hΘ_coe]
    simp only [F, phi₁C_ofReal, ← Complex.ofReal_mul]
    rw [mul_phi₁_xBar ha hv hp₀ hy₀]
  have hy₀_tgt : (y₀ : ℂ) ∈ Θ.target := hFx₀ ▸ Θ.map_source hx₀_src
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp Θ.open_target (y₀ : ℂ) hy₀_tgt
  refine ⟨(min r₀ (δ / 4), Θ.symm), lt_min hr₀ (by positivity), min_le_right _ _,
    fun y hy ↦ hΘ_symm y (hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) hy)),
    fun y hy ↦ ?_⟩
  have hy_tgt : y ∈ Θ.target := hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) hy)
  exact ⟨hΘ_sub (Θ.map_target hy_tgt), by simpa [F, hΘ_coe] using Θ.right_inv hy_tgt⟩

private def localInvBall {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    (y₀ : {r : ℝ // 0 < r}) : ℝ × (ℂ → ℂ) :=
  Classical.choose (exists_localInverse_ball ha hv hp₀ hδ y₀.2 hne)

private lemma localInvBall_spec {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    (y₀ : {r : ℝ // 0 < r}) :
    0 < (localInvBall ha hv hp₀ hδ hne y₀).1 ∧
    (localInvBall ha hv hp₀ hδ hne y₀).1 ≤ δ / 4 ∧
    AnalyticOnNhd ℂ (localInvBall ha hv hp₀ hδ hne y₀).2
      (Metric.ball (y₀.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₀).1) ∧
    ∀ y ∈ Metric.ball (y₀.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₀).1,
      |((localInvBall ha hv hp₀ hδ hne y₀).2 y).im| < δ / 4 ∧
      (p₀ : ℂ) * phi₁C a v ((localInvBall ha hv hp₀ hδ hne y₀).2 y) p₀ = y :=
  Classical.choose_spec (exists_localInverse_ball ha hv hp₀ hδ y₀.2 hne)

private def invStripSet {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0) : Set ℂ :=
  ⋃ y₀ : {r : ℝ // 0 < r}, Metric.ball (y₀.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₀).1

private def invStripZ {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0) (y : ℂ) : ℂ := by
  classical
  exact if h : ∃ y₀ : {r : ℝ // 0 < r}, y ∈ Metric.ball (y₀.1 : ℂ)
      (localInvBall ha hv hp₀ hδ hne y₀).1 then
    (localInvBall ha hv hp₀ hδ hne (Classical.choose h)).2 y
  else 0

private lemma isOpen_invStripSet {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0) :
    IsOpen (invStripSet ha hv hp₀ hδ hne) :=
  isOpen_iUnion fun _ ↦ Metric.isOpen_ball

private lemma ofReal_mem_invStripSet {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    {y : ℝ} (hy : 0 < y) : (y : ℂ) ∈ invStripSet ha hv hp₀ hδ hne :=
  Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
    Metric.mem_ball_self (localInvBall_spec ha hv hp₀ hδ hne ⟨y, hy⟩).1⟩

private lemma isConnected_invStripSet {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0) :
    IsConnected (invStripSet ha hv hp₀ hδ hne) := by
  let Rpos : Set ℂ := Complex.ofReal '' Set.Ioi (0 : ℝ)
  have hRpos_conn : IsPreconnected Rpos :=
    (isConnected_Ioi.isPreconnected).image _ Complex.continuous_ofReal.continuousOn
  have hRpos_sub : Rpos ⊆ invStripSet ha hv hp₀ hδ hne := by
    rintro _ ⟨y, hy, rfl⟩; exact ofReal_mem_invStripSet ha hv hp₀ hδ hne hy
  have hpre : IsPreconnected (invStripSet ha hv hp₀ hδ hne) := by
    refine isPreconnected_of_forall_pair fun w₁ hw₁ w₂ hw₂ ↦ ?_
    obtain ⟨y₁, hy₁⟩ := Set.mem_iUnion.mp hw₁
    obtain ⟨y₂, hy₂⟩ := Set.mem_iUnion.mp hw₂
    let B₁ := Metric.ball (y₁.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₁).1
    let B₂ := Metric.ball (y₂.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₂).1
    have hB₁ : IsPreconnected B₁ := (convex_ball _ _).isPreconnected
    have hB₂ : IsPreconnected B₂ := (convex_ball _ _).isPreconnected
    have h1 : (B₁ ∩ Rpos).Nonempty :=
      ⟨(y₁.1 : ℂ), Metric.mem_ball_self (localInvBall_spec ha hv hp₀ hδ hne y₁).1,
        ⟨y₁.1, y₁.2, rfl⟩⟩
    have h2 : ((B₁ ∪ Rpos) ∩ B₂).Nonempty :=
      ⟨(y₂.1 : ℂ), Or.inr ⟨y₂.1, y₂.2, rfl⟩,
        Metric.mem_ball_self (localInvBall_spec ha hv hp₀ hδ hne y₂).1⟩
    refine ⟨(B₁ ∪ Rpos) ∪ B₂, ?_, Or.inl (Or.inl hy₁), Or.inr hy₂,
      (hB₁.union' h1 hRpos_conn).union' h2 hB₂⟩
    exact Set.union_subset (Set.union_subset
      (Set.subset_iUnion (fun y₀ : {r : ℝ // 0 < r} ↦
        Metric.ball (y₀.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₀).1) y₁) hRpos_sub)
      (Set.subset_iUnion (fun y₀ : {r : ℝ // 0 < r} ↦
        Metric.ball (y₀.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₀).1) y₂)
  exact ⟨⟨(1 : ℂ), ofReal_mem_invStripSet ha hv hp₀ hδ hne zero_lt_one⟩, hpre⟩

private lemma abs_im_lt_of_mem_invStripSet {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp₀ : 0 < p₀) (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    {y : ℂ} (hy : y ∈ invStripSet ha hv hp₀ hδ hne) : |y.im| < δ / 4 := by
  obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion.mp hy
  have hdist : ‖y - (y₀.1 : ℂ)‖ < (localInvBall ha hv hp₀ hδ hne y₀).1 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hy₀
  have him : |y.im| = |(y - (y₀.1 : ℂ)).im| := by simp
  rw [him]
  exact ((Complex.abs_im_le_norm _).trans_lt hdist).trans_le
    (localInvBall_spec ha hv hp₀ hδ hne y₀).2.1

private lemma invStripZ_eq {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    (hre : ∀ z : ℂ, |z.im| < δ → 0 < (phi₂C a v z p₀).re)
    (y₀ : {r : ℝ // 0 < r}) {y : ℂ}
    (hy : y ∈ Metric.ball (y₀.1 : ℂ) (localInvBall ha hv hp₀ hδ hne y₀).1) :
    invStripZ ha hv hp₀ hδ hne y = (localInvBall ha hv hp₀ hδ hne y₀).2 y := by
  classical
  change (if h : ∃ y₀' : {r : ℝ // 0 < r}, y ∈ Metric.ball (y₀'.1 : ℂ)
      (localInvBall ha hv hp₀ hδ hne y₀').1 then
    (localInvBall ha hv hp₀ hδ hne (Classical.choose h)).2 y else 0) = _
  split_ifs with hex
  · let y₀' := Classical.choose hex
    have hy' := Classical.choose_spec hex
    have h1 := (localInvBall_spec ha hv hp₀ hδ hne y₀').2.2.2 y hy'
    have h2 := (localInvBall_spec ha hv hp₀ hδ hne y₀).2.2.2 y hy
    exact injOn_mul_phi₁C_strip ha hp₀ hδ hne hre (h1.1.trans (by linarith))
      (h2.1.trans (by linarith)) (h1.2.trans h2.2.symm)
  · exact absurd ⟨y₀, hy⟩ hex

private lemma invStripZ_analyticOnNhd {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    (hre : ∀ z : ℂ, |z.im| < δ → 0 < (phi₂C a v z p₀).re) :
    AnalyticOnNhd ℂ (invStripZ ha hv hp₀ hδ hne) (invStripSet ha hv hp₀ hδ hne) := fun y hy ↦ by
  obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion.mp hy
  refine ((localInvBall_spec ha hv hp₀ hδ hne y₀).2.2.1 y hy₀).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hy₀] with t ht
  exact (invStripZ_eq ha hv hp₀ hδ hne hre y₀ ht).symm

private lemma invStripZ_spec {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    (hre : ∀ z : ℂ, |z.im| < δ → 0 < (phi₂C a v z p₀).re)
    {y : ℂ} (hy : y ∈ invStripSet ha hv hp₀ hδ hne) :
    |(invStripZ ha hv hp₀ hδ hne y).im| < δ / 4 ∧
      (p₀ : ℂ) * phi₁C a v (invStripZ ha hv hp₀ hδ hne y) p₀ = y := by
  obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion.mp hy
  rw [invStripZ_eq ha hv hp₀ hδ hne hre y₀ hy₀]
  exact (localInvBall_spec ha hv hp₀ hδ hne y₀).2.2.2 y hy₀

private lemma invStripMuBar_zero {a v p₀ δ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    (hδ : 0 < δ) (hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0)
    (hre : ∀ z : ℂ, |z.im| < δ → 0 < (phi₂C a v z p₀).re)
    {y : ℂ} (hy : y ∈ invStripSet ha hv hp₀ hδ hne) :
    freeEnergyDeriv₁C a v y p₀ (invStripZ ha hv hp₀ hδ hne y - y) = 0 := by
  have hz := (invStripZ_spec ha hv hp₀ hδ hne hre hy).2
  have hpC : (p₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp₀.ne'
  rw [freeEnergyDeriv₁C_def, add_sub_cancel]
  have hphi : phi₁C a v (invStripZ ha hv hp₀ hδ hne y) p₀ = y / (p₀ : ℂ) := by
    rw [eq_div_iff hpC, mul_comm]; exact hz
  rw [hphi]; ring

private lemma invStripMuBar_deriv {a v p₀ δ : ℝ} (ha : 0 < a) (hp₀ : 0 < p₀) (hδ : 0 < δ)
    {D₁ : Set ℂ} (hD₁_open : IsOpen D₁)
    (hstrip : ∀ w ∈ complexStripDomain δ, cellMomentSumC 0 a v (w.1 + w.2) p₀ ≠ 0)
    (hre_strip : ∀ w ∈ complexStripDomain δ, 0 < (phi₂C a v (w.1 + w.2) p₀).re)
    {zInv : ℂ → ℂ} (hzInv_an : AnalyticOnNhd ℂ zInv D₁)
    (hzInv_im : ∀ y ∈ D₁, |(zInv y).im| < δ / 4)
    (hzero : ∀ y ∈ D₁, freeEnergyDeriv₁C a v y p₀ (zInv y - y) = 0)
    {y : ℂ} (hy : y ∈ D₁) :
    freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ) ≠ 0 ∧
      deriv (fun t ↦ zInv t - t) y = -freeEnergyDeriv₂C a v y p₀ (zInv y - y) /
        (freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ)) := by
  have hw_mem : (y, zInv y - y) ∈ complexStripDomain δ := by
    rw [mem_complexStripDomain]
    change |(y + (zInv y - y)).im| < δ
    rw [add_sub_cancel]
    exact (hzInv_im y hy).trans (by linarith)
  have hphi2_re : 0 < (phi₂C a v (y + (zInv y - y)) p₀).re := hre_strip (y, zInv y - y) hw_mem
  have hphi2_ne : phi₂C a v (y + (zInv y - y)) p₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hphi2_re; exact lt_irrefl 0 hphi2_re
  have hden_eq : freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ) =
      phi₂C a v (y + (zInv y - y)) p₀ := by rw [freeEnergyDeriv₂C_def]; ring
  have hden_ne : freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ) ≠ 0 := by
    rw [hden_eq]; exact hphi2_ne
  have hap : 0 ≤ a * p₀ := (mul_pos ha hp₀).le
  have hne_y : cellMomentSumC 0 a v (y + (zInv y - y)) p₀ ≠ 0 := hstrip (y, zInv y - y) hw_mem
  have hd_mu : HasDerivAt (fun t ↦ zInv t - t) (deriv (fun t ↦ zInv t - t) y) y :=
    ((hzInv_an y hy).fun_sub analyticAt_id).differentiableAt.hasDerivAt
  have hd_sum : HasDerivAt (fun t ↦ t + (zInv t - t)) (1 + deriv (fun t ↦ zInv t - t) y) y :=
    (hasDerivAt_id y).fun_add hd_mu
  have hd_phi : HasDerivAt (fun t ↦ phi₁C a v (t + (zInv t - t)) p₀)
      (phi₂C a v (y + (zInv y - y)) p₀ * (1 + deriv (fun t ↦ zInv t - t) y)) y := by
    simpa [Function.comp_def] using (hasDerivAt_phi₁C hap hne_y).comp y hd_sum
  have hd_lin : HasDerivAt (fun t ↦ -(t / (p₀ : ℂ))) (-(1 / (p₀ : ℂ))) y := by
    have h := (hasDerivAt_id y).const_mul (-(1 / (p₀ : ℂ)))
    have hfun : (fun t : ℂ ↦ -(1 / (p₀ : ℂ)) * id t) = fun t ↦ -(t / (p₀ : ℂ)) := by
      ext t; simp [id]; ring
    have hval : -(1 / (p₀ : ℂ)) * 1 = -(1 / (p₀ : ℂ)) := mul_one _
    rw [hfun, hval] at h
    exact h
  have hd_comp : HasDerivAt (fun t ↦ -(t / (p₀ : ℂ)) + phi₁C a v (t + (zInv t - t)) p₀)
      (-(1 / (p₀ : ℂ)) + phi₂C a v (y + (zInv y - y)) p₀ *
        (1 + deriv (fun t ↦ zInv t - t) y)) y :=
    hd_lin.fun_add hd_phi
  have hzero_nhds : (fun t ↦ -(t / (p₀ : ℂ)) + phi₁C a v (t + (zInv t - t)) p₀) =ᶠ[𝓝 y]
      fun _ ↦ 0 := by
    filter_upwards [hD₁_open.mem_nhds hy] with t ht
    simpa only [freeEnergyDeriv₁C_def] using hzero t ht
  have hzero' : HasDerivAt (fun t ↦ -(t / (p₀ : ℂ)) + phi₁C a v (t + (zInv t - t)) p₀) 0 y :=
    (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hzero_nhds
  have heq0 : -(1 / (p₀ : ℂ)) + phi₂C a v (y + (zInv y - y)) p₀ *
      (1 + deriv (fun t ↦ zInv t - t) y) = 0 := hd_comp.unique hzero'
  rw [← hden_eq] at heq0
  have heq1 : (freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ)) *
      deriv (fun t ↦ zInv t - t) y = -freeEnergyDeriv₂C a v y p₀ (zInv y - y) := by
    have h1 : -(1 / (p₀ : ℂ)) +
        (freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ)) *
          (1 + deriv (fun t ↦ zInv t - t) y) = 0 := heq0
    have h3 : -(1 / (p₀ : ℂ)) +
        (freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ)) *
          (1 + deriv (fun t ↦ zInv t - t) y) -
        freeEnergyDeriv₂C a v y p₀ (zInv y - y) =
        (freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ)) *
          deriv (fun t ↦ zInv t - t) y := by ring
    rw [← h3, h1, zero_sub]
  have hres : deriv (fun t ↦ zInv t - t) y = -freeEnergyDeriv₂C a v y p₀ (zInv y - y) /
      (freeEnergyDeriv₂C a v y p₀ (zInv y - y) + 1 / (p₀ : ℂ)) :=
    (eq_div_iff hden_ne).mpr (by rw [mul_comm]; exact heq1)
  exact And.intro hden_ne hres

/-- Global complex analytic inverse `y ↦ μ̄(y)` of `E₁(y, p₀, μ) = 0` on a connected open
neighborhood `D₁ ⊇ (0, ∞)` into a connected open strip `D₂` inside `complexStripDomain δ`. -/
theorem exists_analytic_inverse_mu {a v p₀ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀) :
    ∃ δ > 0, ∃ D₁ D₂ : Set ℂ, ∃ muBarC : ℂ → ℂ,
      IsOpen D₁ ∧ IsOpen D₂ ∧ IsConnected D₁ ∧ IsConnected D₂ ∧
      (∀ y : ℝ, 0 < y → (y : ℂ) ∈ D₁) ∧
      D₁ ×ˢ D₂ ⊆ complexStripDomain δ ∧
      (∀ w ∈ complexStripDomain δ, cellMomentSumC 0 a v (w.1 + w.2) p₀ ≠ 0) ∧
      AnalyticOnNhd ℂ muBarC D₁ ∧ Set.MapsTo muBarC D₁ D₂ ∧
      {w ∈ D₁ ×ˢ D₂ | freeEnergyDeriv₁C a v w.1 p₀ w.2 = 0} =
        {(y, muBarC y) | y ∈ D₁} ∧
      (∀ y : ℝ, 0 < y → muBarC (y : ℂ) = (muBar a v p₀ y : ℂ)) ∧
      ∀ y ∈ D₁, freeEnergyDeriv₂C a v y p₀ (muBarC y) + 1 / (p₀ : ℂ) ≠ 0 ∧
        deriv muBarC y = -freeEnergyDeriv₂C a v y p₀ (muBarC y) /
          (freeEnergyDeriv₂C a v y p₀ (muBarC y) + 1 / (p₀ : ℂ)) := by
  obtain ⟨δ, hδ, _, hstrip, hre_strip⟩ := exists_complexStripDomain_analyticOnNhd ha hv hp₀
  have hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p₀ ≠ 0 := fun z hz ↦ by
    simpa using hstrip (z, 0) (by simpa [mem_complexStripDomain] using hz)
  have hre : ∀ z : ℂ, |z.im| < δ → 0 < (phi₂C a v z p₀).re := fun z hz ↦ by
    simpa using hre_strip (z, 0) (by simpa [mem_complexStripDomain] using hz)
  have hinj := injOn_mul_phi₁C_strip ha hp₀ hδ hne hre
  let D₁ : Set ℂ := invStripSet ha hv hp₀ hδ hne
  let D₂ : Set ℂ := {μ : ℂ | |μ.im| < δ / 2}
  have hD₂_open : IsOpen D₂ :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hD₂_conn : IsConnected D₂ := by
    have hconv : Convex ℝ D₂ := by
      intro μ₁ hμ₁ μ₂ hμ₂ s t hs ht hst
      change |μ₁.im| < δ / 2 at hμ₁
      change |μ₂.im| < δ / 2 at hμ₂
      change |(s • μ₁ + t • μ₂).im| < δ / 2
      have him : (s • μ₁ + t • μ₂).im = s * μ₁.im + t * μ₂.im := by
        simp [Complex.real_smul]
      rw [him]
      calc |s * μ₁.im + t * μ₂.im| ≤ |s * μ₁.im| + |t * μ₂.im| := abs_add_le _ _
        _ = s * |μ₁.im| + t * |μ₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ < s * (δ / 2) + t * (δ / 2) := by
            rcases eq_or_lt_of_le hs with rfl | hs'
            · rw [zero_add] at hst; subst hst; simpa using hμ₂
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hμ₁ hs')
                (mul_le_mul_of_nonneg_left hμ₂.le ht)
        _ = δ / 2 := by rw [← add_mul, hst, one_mul]
    exact hconv.isConnected ⟨0, by simp [D₂, hδ]⟩
  have hD₁_im : ∀ y ∈ D₁, |y.im| < δ / 4 := fun y hy ↦
    abs_im_lt_of_mem_invStripSet ha hv hp₀ hδ hne hy
  have hsub_strip : D₁ ×ˢ D₂ ⊆ complexStripDomain δ := fun ⟨y, μ⟩ ⟨hy, hμ⟩ ↦ by
    rw [mem_complexStripDomain, Complex.add_im]
    calc |y.im + μ.im| ≤ |y.im| + |μ.im| := abs_add_le _ _
      _ < δ / 4 + δ / 2 := add_lt_add (hD₁_im y hy) hμ
      _ < δ := by linarith
  let zInv : ℂ → ℂ := invStripZ ha hv hp₀ hδ hne
  have hzInv_an : AnalyticOnNhd ℂ zInv D₁ := invStripZ_analyticOnNhd ha hv hp₀ hδ hne hre
  have hzInv_spec : ∀ y ∈ D₁, |(zInv y).im| < δ / 4 ∧ (p₀ : ℂ) * phi₁C a v (zInv y) p₀ = y :=
    fun y hy ↦ invStripZ_spec ha hv hp₀ hδ hne hre hy
  let muBarC : ℂ → ℂ := fun y ↦ zInv y - y
  have hmu_map : Set.MapsTo muBarC D₁ D₂ := fun y hy ↦ by
    change |(zInv y - y).im| < δ / 2
    rw [Complex.sub_im]
    calc |(zInv y).im - y.im| ≤ |(zInv y).im| + |y.im| := abs_sub _ _
      _ < δ / 4 + δ / 4 := add_lt_add (hzInv_spec y hy).1 (hD₁_im y hy)
      _ = δ / 2 := by ring
  have hmem_uniq : ∀ y ∈ D₁, ∀ μ ∈ D₂,
      freeEnergyDeriv₁C a v y p₀ μ = 0 → μ = muBarC y := fun y hy μ hμ hE1 ↦ by
    have hpC : (p₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp₀.ne'
    have hF : (p₀ : ℂ) * phi₁C a v (y + μ) p₀ = y := by
      rw [freeEnergyDeriv₁C_def] at hE1
      have h1 : phi₁C a v (y + μ) p₀ = y / (p₀ : ℂ) :=
        eq_of_sub_eq_zero (by linear_combination hE1)
      rw [h1]; field_simp [hpC]
    have hw_strip : (y, μ) ∈ complexStripDomain δ := hsub_strip ⟨hy, hμ⟩
    have him : |(y + μ).im| < δ := mem_complexStripDomain.mp hw_strip
    have hz_eq : y + μ = zInv y :=
      hinj him ((hzInv_spec y hy).1.trans (by linarith)) (hF.trans (hzInv_spec y hy).2.symm)
    change μ = zInv y - y
    exact eq_sub_of_add_eq' hz_eq
  refine ⟨δ, hδ, D₁, D₂, muBarC, isOpen_invStripSet ha hv hp₀ hδ hne, hD₂_open,
    isConnected_invStripSet ha hv hp₀ hδ hne, hD₂_conn,
    fun y hy ↦ ofReal_mem_invStripSet ha hv hp₀ hδ hne hy, hsub_strip, hstrip,
    fun y hy ↦ (hzInv_an y hy).sub analyticAt_id, hmu_map, ?_, fun y hy ↦ ?_,
    fun y hy ↦ invStripMuBar_deriv ha hp₀ hδ (isOpen_invStripSet ha hv hp₀ hδ hne) hstrip
      hre_strip hzInv_an (fun t ht ↦ (hzInv_spec t ht).1)
      (fun t ht ↦ invStripMuBar_zero ha hv hp₀ hδ hne hre ht) hy⟩
  · ext ⟨y, μ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hμ⟩, hE1⟩
      exact ⟨y, hy, rfl, (hmem_uniq y hy μ hμ hE1).symm⟩
    · rintro ⟨y', hy', rfl, rfl⟩
      exact ⟨⟨hy', hmu_map hy'⟩, invStripMuBar_zero ha hv hp₀ hδ hne hre hy'⟩
  · have hmem_D1 : (y : ℂ) ∈ D₁ := ofReal_mem_invStripSet ha hv hp₀ hδ hne hy
    have hmem_D2 : (muBar a v p₀ y : ℂ) ∈ D₂ := by
      change |(muBar a v p₀ y : ℂ).im| < δ / 2; simpa using half_pos hδ
    have hzero : freeEnergyDeriv₁C a v (y : ℂ) p₀ (muBar a v p₀ y : ℂ) = 0 := by
      rw [freeEnergyDeriv₁C_ofReal, freeEnergyDeriv₁_muBar ha hv hp₀ hy, Complex.ofReal_zero]
    exact (hmem_uniq (y : ℂ) hmem_D1 (muBar a v p₀ y : ℂ) hmem_D2 hzero).symm

end Papers.arxiv_1610_01845
