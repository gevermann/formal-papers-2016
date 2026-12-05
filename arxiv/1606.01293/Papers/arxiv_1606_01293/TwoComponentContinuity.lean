module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Alldredge, Tobias Kyrion, "Robust
   Inversion Methods for Aerosol Spectroscopy", arXiv:1606.01293v2,
   https://arxiv.org/abs/1606.01293. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_1606_01293.PhysicalModel
public import Papers.arxiv_1606_01293.TikhonovConvergence
public import Papers.arxiv_1606_01293.TikhonovMonotonicity

import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Two-Component Aerosols: Lorentz–Lorenz Mixing and Solution Continuity

Formalization of Section 6 (Equations (6.1)–(6.3)) and the continuity and attainment results of
Section 6.1 (Proposition 6.1 and Corollary 6.2) of `RobustMethods.tex` (`arXiv:1606.01293v2`):

1. **Lorentz–Lorenz mixing rule and two-component Mie kernel (Section 6, Equations (6.1)–(6.2))**:
   complex polarizability `(m² - 1) / (m² + 2)`, explicit complex refractive-index mixing formula
   `lorentzLorenzMix m₁ m₂ p`, preservation of positive real part and nonnegative imaginary part on
   `p ∈ [0, 1]`, algebraic exactness and uniqueness, continuity in `p ∈ [0, 1]`, and induced
   continuity of the two-component Galerkin kernel matrix and scaled matrix `Σ^{-1/2} K_{k,p}`.
2. **Continuity and residual attainment (Section 6.1, Proposition 6.1 and Corollary 6.2)**:
   uniform injectivity lower bound on `[0, 1]`, positive definiteness of `K_pᵀ K_p`, uniform norm
   bounds, joint `(p, y) ↦ n(p, y)` continuity on `[0, 1] × Y`, continuity of `p ↦ n_p`, and
   continuity and attainment of `min_{p ∈ [0, 1]} ‖K_p n_p - r‖₂` under injectivity of `K_p` on
   `[0, 1]` when `γ = 0`.

## Main declarations

- `lorentzLorenzPolarizability`, `lorentzLorenzMix`, `re_lorentzLorenzMix_pos`,
  `im_lorentzLorenzMix_nonneg`, `lorentzLorenzMix_spec`, `lorentzLorenzMix_unique`,
  `continuousOn_lorentzLorenzMix`, `twoComponentKernel`, `twoComponentKernelMatrix`,
  `continuousOn_twoComponentKernelMatrix`, `continuousOn_scaledTwoComponentKernelMatrix`.
- `exists_uniform_norm_mulVec_lb_of_injective`, `tikhonovHessian_zero_posDef_of_injective`,
  `twoComponentSol_norm_bound_Icc`, `twoComponentSol_continuousOn_prod`,
  `twoComponentSol_continuousOn`, `twoComponentResidual_continuousOn_and_attainment`.

## Source correspondence

- Section 6 (Equations (6.1)–(6.3)).
- Section 6.1 (Proposition 6.1, Equations (6.4)–(6.6), and Corollary 6.2).

## Formalization notes

In Section 6.1, continuity of `p ↦ n_p` (Proposition 6.1) and residual attainment (Corollary 6.2)
at `γ = 0` require injectivity of `K_p` for every `p ∈ [0, 1]`; see `ErrataCounterexamples.lean`
and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Matrix Real Set
open scoped BigOperators Topology InnerProductSpace

namespace Papers.arxiv_1606_01293

/-! ### 1. Lorentz–Lorenz Mixing Rule and Two-Component Kernel Continuity (Section 6) -/

section LorentzLorenz

/-- Complex Lorentz–Lorenz polarizability ratio `(m² - 1) / (m² + 2)`. -/
noncomputable def lorentzLorenzPolarizability (m : ℂ) : ℂ :=
  (m ^ 2 - 1) / (m ^ 2 + 2)

lemma lorentzLorenzPolarizability_def (m : ℂ) :
    lorentzLorenzPolarizability m = (m ^ 2 - 1) / (m ^ 2 + 2) := rfl

/-- Complex total refractive index `m_p` solving the Lorentz–Lorenz mixing rule
Equation (6.1) with volume fractions `f₁ = p` and `f₂ = 1 - p` (`p ∈ [0, 1]`). -/
noncomputable def lorentzLorenzMix (m₁ m₂ : ℂ) (p : ℝ) : ℂ :=
  let s : ℂ :=
    (p : ℂ) * lorentzLorenzPolarizability m₁ + ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂
  Complex.sqrt ((1 + 2 * s) / (1 - s))

lemma lorentzLorenzMix_def (m₁ m₂ : ℂ) (p : ℝ) :
    lorentzLorenzMix m₁ m₂ p =
      Complex.sqrt
        ((1 + 2 * ((p : ℂ) * lorentzLorenzPolarizability m₁ +
            ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂)) /
          (1 - ((p : ℂ) * lorentzLorenzPolarizability m₁ +
            ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂))) := rfl

private lemma norm_inv_add_two_sub_quarter_lt {w : ℂ} (hw : 0 < w.re) :
    ‖(w + 2)⁻¹ - (1 / 4 : ℂ)‖ < 1 / 4 := by
  have h2re : (2 : ℂ).re = 2 := Complex.re_ofNat 2
  have hq_re : (1 / 4 : ℂ).re = 1 / 4 := by norm_num
  have hq_im : (1 / 4 : ℂ).im = 0 := by norm_num
  have hw2_re : 2 < (w + 2).re := by rw [Complex.add_re, h2re]; linarith
  have hw2_ne : w + 2 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw2_re; linarith
  have hns : 0 < Complex.normSq (w + 2) := Complex.normSq_pos.mpr hw2_ne
  let u : ℂ := (w + 2)⁻¹
  have hu_re : u.re = (w + 2).re / Complex.normSq (w + 2) := Complex.inv_re (w + 2)
  have hu_ns : Complex.normSq u = (Complex.normSq (w + 2))⁻¹ := Complex.normSq_inv (w + 2)
  have hphi : 0 < u.re - 2 * Complex.normSq u := by
    rw [hu_re, hu_ns, div_eq_mul_inv, sub_pos]
    calc 2 * (Complex.normSq (w + 2))⁻¹
        = (Complex.normSq (w + 2))⁻¹ * 2 := mul_comm _ _
      _ < (Complex.normSq (w + 2))⁻¹ * (w + 2).re :=
          mul_lt_mul_of_pos_left hw2_re (inv_pos.mpr hns)
      _ = (w + 2).re * (Complex.normSq (w + 2))⁻¹ := mul_comm _ _
  have hdiff_ns : Complex.normSq (u - (1 / 4 : ℂ)) =
      (1 / 16 : ℝ) - (1 / 2 : ℝ) * (u.re - 2 * Complex.normSq u) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hq_re, hq_im]
    ring
  have hlt_sq : Complex.normSq (u - (1 / 4 : ℂ)) < (1 / 4 : ℝ) ^ 2 := by linarith
  rw [Complex.normSq_eq_norm_sq] at hlt_sq
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hlt_sq

private lemma lorentzLorenz_disk_props {m₁ m₂ : ℂ} {p : ℝ} (hm₁ : 0 < (m₁ ^ 2).re)
    (hm₂ : 0 < (m₂ ^ 2).re) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let s : ℂ :=
      (p : ℂ) * lorentzLorenzPolarizability m₁ +
        ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂
    1 - s ≠ 0 ∧ 0 < ((1 + 2 * s) / (1 - s)).re ∧
      (0 ≤ (m₁ ^ 2).im → 0 ≤ (m₂ ^ 2).im → 0 ≤ ((1 + 2 * s) / (1 - s)).im) := by
  have h2re : (2 : ℂ).re = 2 := Complex.re_ofNat 2
  have h2im : (2 : ℂ).im = 0 := Complex.im_ofNat 2
  have hq_re : (1 / 4 : ℂ).re = 1 / 4 := by norm_num
  have hq_im : (1 / 4 : ℂ).im = 0 := by norm_num
  have hm₁2_ne : m₁ ^ 2 + 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, h2re, Complex.zero_re] at hre
    linarith
  have hm₂2_ne : m₂ ^ 2 + 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, h2re, Complex.zero_re] at hre
    linarith
  let u₁ : ℂ := (m₁ ^ 2 + 2)⁻¹
  let u₂ : ℂ := (m₂ ^ 2 + 2)⁻¹
  let u : ℂ := (p : ℂ) * u₁ + ((1 - p : ℝ) : ℂ) * u₂
  have hpol : ∀ m : ℂ, m ^ 2 + 2 ≠ 0 →
      lorentzLorenzPolarizability m = 1 - 3 * (m ^ 2 + 2)⁻¹ := fun m hm ↦ by
    rw [lorentzLorenzPolarizability_def, eq_sub_iff_add_eq]
    field_simp [hm]
    ring
  intro s
  have hs_eq : s = 1 - 3 * u := by
    dsimp only [s, u, u₁, u₂]
    rw [hpol m₁ hm₁2_ne, hpol m₂ hm₂2_ne]
    push_cast
    ring
  have h1s_eq : 1 - s = 3 * u := by rw [hs_eq]; ring
  have hdisk : ‖u - (1 / 4 : ℂ)‖ < 1 / 4 := by
    have h1 : ‖u₁ - (1 / 4 : ℂ)‖ < 1 / 4 := norm_inv_add_two_sub_quarter_lt hm₁
    have h2 : ‖u₂ - (1 / 4 : ℂ)‖ < 1 / 4 := norm_inv_add_two_sub_quarter_lt hm₂
    have hdiff : u - (1 / 4 : ℂ) =
        p • (u₁ - (1 / 4 : ℂ)) + (1 - p) • (u₂ - (1 / 4 : ℂ)) := by
      dsimp only [u]
      simp only [Complex.real_smul]
      push_cast
      ring
    have htri : ‖u - (1 / 4 : ℂ)‖ ≤
        p * ‖u₁ - (1 / 4 : ℂ)‖ + (1 - p) * ‖u₂ - (1 / 4 : ℂ)‖ := by
      calc ‖u - (1 / 4 : ℂ)‖
          = ‖p • (u₁ - (1 / 4 : ℂ)) + (1 - p) • (u₂ - (1 / 4 : ℂ))‖ := by rw [hdiff]
        _ ≤ ‖p • (u₁ - (1 / 4 : ℂ))‖ + ‖(1 - p) • (u₂ - (1 / 4 : ℂ))‖ := norm_add_le _ _
        _ = p * ‖u₁ - (1 / 4 : ℂ)‖ + (1 - p) * ‖u₂ - (1 / 4 : ℂ)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.1,
              Real.norm_of_nonneg (sub_nonneg.mpr hp.2)]
    have hstrict : p * ‖u₁ - (1 / 4 : ℂ)‖ + (1 - p) * ‖u₂ - (1 / 4 : ℂ)‖ <
        p * (1 / 4) + (1 - p) * (1 / 4) := by
      rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
      · simpa using h2
      · have hle : (1 - p) * ‖u₂ - (1 / 4 : ℂ)‖ ≤ (1 - p) * (1 / 4) :=
          mul_le_mul_of_nonneg_left h2.le (sub_nonneg.mpr hp.2)
        have hlt : p * ‖u₁ - (1 / 4 : ℂ)‖ < p * (1 / 4) := mul_lt_mul_of_pos_left h1 hp_pos
        linarith
    linarith
  have hlt_sq : Complex.normSq (u - (1 / 4 : ℂ)) < (1 / 4 : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hdisk
  have hu_phi : 0 < u.re - 2 * Complex.normSq u := by
    have hdiff_ns : Complex.normSq (u - (1 / 4 : ℂ)) =
        (1 / 16 : ℝ) - (1 / 2 : ℝ) * (u.re - 2 * Complex.normSq u) := by
      rw [Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hq_re, hq_im]
      ring
    linarith
  have hu_ns_pos : 0 < Complex.normSq u := by
    rcases eq_or_lt_of_le (Complex.normSq_nonneg u) with h0 | hpos
    · have hu0 : u = 0 := Complex.normSq_eq_zero.mp h0.symm
      rw [hu0] at hu_phi
      simp at hu_phi
    · exact hpos
  have hu_ne : u ≠ 0 := Complex.normSq_pos.mp hu_ns_pos
  have h1s_ne : 1 - s ≠ 0 := by rw [h1s_eq]; exact mul_ne_zero (by norm_num) hu_ne
  have hw_eq : (1 + 2 * s) / (1 - s) = u⁻¹ - 2 := by
    rw [h1s_eq, hs_eq]
    field_simp [hu_ne]
    ring
  have hw_re : 0 < ((1 + 2 * s) / (1 - s)).re := by
    rw [hw_eq, Complex.sub_re, Complex.inv_re, h2re, sub_pos, div_eq_mul_inv]
    have hlt : 2 * Complex.normSq u < u.re := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hu_ns_pos)
    simpa [mul_assoc, mul_inv_cancel₀ hu_ns_pos.ne'] using hmul
  refine ⟨h1s_ne, hw_re, fun him₁ him₂ ↦ ?_⟩
  have him_u₁ : u₁.im ≤ 0 := by
    dsimp only [u₁]
    rw [Complex.inv_im, Complex.add_im, h2im, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr him₁) (Complex.normSq_nonneg _)
  have him_u₂ : u₂.im ≤ 0 := by
    dsimp only [u₂]
    rw [Complex.inv_im, Complex.add_im, h2im, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr him₂) (Complex.normSq_nonneg _)
  have him_u : u.im ≤ 0 := by
    dsimp only [u]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.1 him_u₁)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) him_u₂)
  rw [hw_eq, Complex.sub_im, Complex.inv_im, h2im, sub_zero]
  exact div_nonneg (neg_nonneg.mpr him_u) (Complex.normSq_nonneg _)

private lemma complex_sqrt_sq_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    Complex.sqrt w ^ 2 = w := by
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
  push_cast
  rw [show (2 : ℂ) * (Complex.log w * (2⁻¹ : ℂ)) = Complex.log w by ring, Complex.exp_log hw]

/-- For `p ∈ [0, 1]` and components with `(m₁²).re > 0`, `(m₂²).re > 0`, the Lorentz–Lorenz
mixture refractive index has strictly positive real part `(lorentzLorenzMix m₁ m₂ p).re > 0`. -/
theorem re_lorentzLorenzMix_pos {m₁ m₂ : ℂ} {p : ℝ} (hm₁ : 0 < (m₁ ^ 2).re)
    (hm₂ : 0 < (m₂ ^ 2).re) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < (lorentzLorenzMix m₁ m₂ p).re := by
  obtain ⟨_, hre, _⟩ := lorentzLorenz_disk_props hm₁ hm₂ hp
  set s : ℂ :=
    (p : ℂ) * lorentzLorenzPolarizability m₁ + ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂
  set w : ℂ := (1 + 2 * s) / (1 - s)
  have hmix : lorentzLorenzMix m₁ m₂ p = Complex.sqrt w := rfl
  have hzero : (if 0 ≤ w.im then (1 : ℂ) else -1).im = 0 := by split_ifs <;> simp
  have him_zero : (((if 0 ≤ w.im then (1 : ℂ) else -1) *
      ((Real.sqrt ((‖w‖ - w.re) / 2) : ℝ) : ℂ))).im = 0 := by
    rw [Complex.mul_im, hzero, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  rw [hmix, Complex.sqrt_eq_real_add_ite, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, him_zero, zero_mul, sub_zero, add_zero]
  exact Real.sqrt_pos.mpr (by linarith [norm_nonneg w])

/-- If additionally `(m₁²).im ≥ 0` and `(m₂²).im ≥ 0` (passive absorbing media), then the
Lorentz–Lorenz mixture refractive index satisfies `(lorentzLorenzMix m₁ m₂ p).im ≥ 0`. -/
theorem im_lorentzLorenzMix_nonneg {m₁ m₂ : ℂ} {p : ℝ} (hm₁ : 0 < (m₁ ^ 2).re)
    (hm₂ : 0 < (m₂ ^ 2).re) (him₁ : 0 ≤ (m₁ ^ 2).im) (him₂ : 0 ≤ (m₂ ^ 2).im)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (lorentzLorenzMix m₁ m₂ p).im := by
  obtain ⟨_, _, him_fn⟩ := lorentzLorenz_disk_props hm₁ hm₂ hp
  have him := him_fn him₁ him₂
  rw [lorentzLorenzMix_def, Complex.sqrt_eq_real_add_ite, ite_eq_left him]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, one_mul, mul_one, mul_zero, add_zero, zero_add]
  exact Real.sqrt_nonneg _

/-- Exact algebraic validity of `lorentzLorenzMix`: `m_p = lorentzLorenzMix m₁ m₂ p` satisfies
`m_p² + 2 ≠ 0` and solves Equation (6.1) with `f₁ = p`, `f₂ = 1 - p`. -/
theorem lorentzLorenzMix_spec {m₁ m₂ : ℂ} {p : ℝ} (hm₁ : 0 < (m₁ ^ 2).re)
    (hm₂ : 0 < (m₂ ^ 2).re) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    lorentzLorenzMix m₁ m₂ p ^ 2 + 2 ≠ 0 ∧
      lorentzLorenzPolarizability (lorentzLorenzMix m₁ m₂ p) =
        (p : ℂ) * lorentzLorenzPolarizability m₁ +
          ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂ := by
  obtain ⟨h1s_ne, hre, _⟩ := lorentzLorenz_disk_props hm₁ hm₂ hp
  set s : ℂ :=
    (p : ℂ) * lorentzLorenzPolarizability m₁ + ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂
  set w : ℂ := (1 + 2 * s) / (1 - s)
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hsq : lorentzLorenzMix m₁ m₂ p ^ 2 = w := by
    rw [lorentzLorenzMix_def]
    exact complex_sqrt_sq_of_ne_zero hw_ne
  have hm2_ne : w + 2 ≠ 0 := by
    have heq : w + 2 = 3 / (1 - s) := by dsimp only [w]; field_simp [h1s_ne]; ring
    rw [heq]
    exact div_ne_zero (by norm_num) h1s_ne
  refine ⟨by rwa [hsq], ?_⟩
  rw [lorentzLorenzPolarizability_def, hsq]
  dsimp only [w]
  field_simp [h1s_ne, hm2_ne]
  ring

/-- Uniqueness of the physical (`Re(m) > 0`) solution of the Lorentz–Lorenz mixing
Equation (6.1). -/
theorem lorentzLorenzMix_unique {m₁ m₂ m : ℂ} {p : ℝ} (hm₁ : 0 < (m₁ ^ 2).re)
    (hm₂ : 0 < (m₂ ^ 2).re) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm_re : 0 < m.re)
    (hm2_ne : m ^ 2 + 2 ≠ 0)
    (heq : lorentzLorenzPolarizability m =
      (p : ℂ) * lorentzLorenzPolarizability m₁ +
        ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂) :
    m = lorentzLorenzMix m₁ m₂ p := by
  have hdisk := lorentzLorenz_disk_props hm₁ hm₂ hp
  have hspec := lorentzLorenzMix_spec hm₁ hm₂ hp
  set m' := lorentzLorenzMix m₁ m₂ p
  set s : ℂ :=
    (p : ℂ) * lorentzLorenzPolarizability m₁ + ((1 - p : ℝ) : ℂ) * lorentzLorenzPolarizability m₂
  have hm_sq : m ^ 2 = (1 + 2 * s) / (1 - s) := by
    rw [lorentzLorenzPolarizability_def] at heq
    have hcross : m ^ 2 - 1 = s * (m ^ 2 + 2) := (div_eq_iff hm2_ne).mp heq
    rw [eq_div_iff hdisk.1]
    linear_combination hcross
  have hm'_sq : m' ^ 2 = (1 + 2 * s) / (1 - s) := by
    rw [lorentzLorenzPolarizability_def] at hspec
    have hcross : m' ^ 2 - 1 = s * (m' ^ 2 + 2) := (div_eq_iff hspec.1).mp hspec.2
    rw [eq_div_iff hdisk.1]
    linear_combination hcross
  have hdiff_sq : (m - m') * (m + m') = 0 := by linear_combination hm_sq - hm'_sq
  have hm'_re : 0 < m'.re := re_lorentzLorenzMix_pos hm₁ hm₂ hp
  have hsum_ne : m + m' ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_sq).resolve_right hsum_ne)

/-- Continuity of the Lorentz–Lorenz mixture refractive index `p ↦ lorentzLorenzMix m₁ m₂ p` on
`p ∈ [0, 1]`. -/
theorem continuousOn_lorentzLorenzMix {m₁ m₂ : ℂ} (hm₁ : 0 < (m₁ ^ 2).re)
    (hm₂ : 0 < (m₂ ^ 2).re) :
    ContinuousOn (lorentzLorenzMix m₁ m₂) (Set.Icc (0 : ℝ) 1) := by
  intro p hp
  have hdisk := lorentzLorenz_disk_props hm₁ hm₂ hp
  let s : ℝ → ℂ := fun q ↦
    (q : ℂ) * lorentzLorenzPolarizability m₁ + ((1 - q : ℝ) : ℂ) * lorentzLorenzPolarizability m₂
  let w : ℝ → ℂ := fun q ↦ (1 + 2 * s q) / (1 - s q)
  have hw_cont : ContinuousAt w p := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa [s] using hdisk.1
  have hsqrt_cont : ContinuousAt Complex.sqrt (w p) :=
    Complex.continuousAt_sqrt (Or.inl hdisk.2.1.le)
  have hcomp : ContinuousWithinAt (fun q ↦ Complex.sqrt (w q)) (Set.Icc 0 1) p :=
    (hsqrt_cont.comp hw_cont).continuousWithinAt
  have hfn : (fun q ↦ Complex.sqrt (w q)) = lorentzLorenzMix m₁ m₂ := by
    funext q; rfl
  rwa [hfn] at hcomp

/-- Parameter-dependent two-component extinction kernel `k_p(r, l) = π r² Q_ext(m_med, m_p, r, l)`
from Section 6. -/
noncomputable def twoComponentKernel (qExt : ℂ → ℂ → ℝ → ℝ → ℝ) (mMed m₁ m₂ : ℂ)
    (p r wl : ℝ) : ℝ :=
  Real.pi * r ^ 2 * qExt mMed (lorentzLorenzMix m₁ m₂ p) r wl

lemma twoComponentKernel_def (qExt : ℂ → ℂ → ℝ → ℝ → ℝ) (mMed m₁ m₂ : ℂ) (p r wl : ℝ) :
    twoComponentKernel qExt mMed m₁ m₂ p r wl =
      Real.pi * r ^ 2 * qExt mMed (lorentzLorenzMix m₁ m₂ p) r wl := rfl

/-- Discretized two-component Galerkin kernel matrix `K_{k,p}` (Section 6). -/
noncomputable def twoComponentKernelMatrix {nr m N_l : ℕ} (rGrid : Fin (nr + 1) → ℝ)
    (cGrid : Fin (m + 2) → ℝ) (qExt : ℂ → ℂ → ℝ → ℝ → ℝ) (mMed m₁ m₂ : Fin N_l → ℂ)
    (wl : Fin N_l → ℝ) (p : ℝ) : Matrix (Fin N_l) (Fin m) ℝ :=
  Matrix.of fun i k ↦
    galerkinKernelEntry rGrid cGrid
      (fun r _ ↦ twoComponentKernel qExt (mMed i) (m₁ i) (m₂ i) p r (wl i)) (wl i) k

lemma twoComponentKernelMatrix_def {nr m N_l : ℕ} (rGrid : Fin (nr + 1) → ℝ)
    (cGrid : Fin (m + 2) → ℝ) (qExt : ℂ → ℂ → ℝ → ℝ → ℝ) (mMed m₁ m₂ : Fin N_l → ℂ)
    (wl : Fin N_l → ℝ) (p : ℝ) :
    twoComponentKernelMatrix rGrid cGrid qExt mMed m₁ m₂ wl p =
      Matrix.of fun i k ↦
        galerkinKernelEntry rGrid cGrid
          (fun r _ ↦ twoComponentKernel qExt (mMed i) (m₁ i) (m₂ i) p r (wl i)) (wl i) k := rfl

/-- Continuity on `p ∈ [0, 1]` of the two-component Galerkin kernel matrix `K_{k,p}` (Section 6)
whenever `qExt` depends continuously on the particle refractive index on `{m : ℂ | 0 < m.re}`. -/
theorem continuousOn_twoComponentKernelMatrix {nr m N_l : ℕ} (rGrid : Fin (nr + 1) → ℝ)
    (cGrid : Fin (m + 2) → ℝ) {qExt : ℂ → ℂ → ℝ → ℝ → ℝ} {mMed m₁ m₂ : Fin N_l → ℂ}
    (wl : Fin N_l → ℝ)
    (hm₁ : ∀ i, 0 < (m₁ i ^ 2).re) (hm₂ : ∀ i, 0 < (m₂ i ^ 2).re)
    (hqExt : ∀ i r, ContinuousOn (fun z : ℂ ↦ qExt (mMed i) z r (wl i)) {z | 0 < z.re}) :
    ContinuousOn (twoComponentKernelMatrix rGrid cGrid qExt mMed m₁ m₂ wl) (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun k ↦ ?_
  have hcomp : ∀ r, ContinuousOn
      (fun p ↦ twoComponentKernel qExt (mMed i) (m₁ i) (m₂ i) p r (wl i) *
        triangularBasisFun cGrid ⟨k.1 + 1, by omega⟩ r) (Set.Icc 0 1) := fun r ↦ by
    have hmix := continuousOn_lorentzLorenzMix (hm₁ i) (hm₂ i)
    have hq_comp : ContinuousOn
        (fun p ↦ qExt (mMed i) (lorentzLorenzMix (m₁ i) (m₂ i) p) r (wl i)) (Set.Icc 0 1) :=
      (hqExt i r).comp hmix fun p hp ↦ re_lorentzLorenzMix_pos (hm₁ i) (hm₂ i) hp
    simp_rw [twoComponentKernel_def]
    exact (continuousOn_const.mul hq_comp).mul continuousOn_const
  have htrap : ContinuousOn (fun p ↦
      galerkinKernelEntry rGrid cGrid
        (fun r _ ↦ twoComponentKernel qExt (mMed i) (m₁ i) (m₂ i) p r (wl i)) (wl i) k)
      (Set.Icc 0 1) := by
    simp_rw [galerkinKernelEntry_def, compositeTrapezoidal_def]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact continuousOn_const.mul ((hcomp _).add (hcomp _))
  simpa only [twoComponentKernelMatrix_def, Matrix.of_apply] using htrap

/-- Continuity on `p ∈ [0, 1]` of the covariance-scaled kernel matrix
`K_p = Σ^{-1/2} K_{k,p}` (Section 6). -/
theorem continuousOn_scaledTwoComponentKernelMatrix {nr m N_l : ℕ} (rGrid : Fin (nr + 1) → ℝ)
    (cGrid : Fin (m + 2) → ℝ) {qExt : ℂ → ℂ → ℝ → ℝ → ℝ} {mMed m₁ m₂ : Fin N_l → ℂ}
    (wl σ : Fin N_l → ℝ)
    (hm₁ : ∀ i, 0 < (m₁ i ^ 2).re) (hm₂ : ∀ i, 0 < (m₂ i ^ 2).re)
    (hqExt : ∀ i r, ContinuousOn (fun z : ℂ ↦ qExt (mMed i) z r (wl i)) {z | 0 < z.re}) :
    ContinuousOn
      (fun p ↦ diagCovSqrtInv σ * twoComponentKernelMatrix rGrid cGrid qExt mMed m₁ m₂ wl p)
      (Set.Icc 0 1) := by
  have hK := continuousOn_twoComponentKernelMatrix rGrid cGrid wl hm₁ hm₂ hqExt
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun k ↦ ?_
  have heq : (fun p ↦ (diagCovSqrtInv σ *
      twoComponentKernelMatrix rGrid cGrid qExt mMed m₁ m₂ wl p) i k) =
      fun p ↦ ∑ j : Fin N_l, diagCovSqrtInv σ i j *
        twoComponentKernelMatrix rGrid cGrid qExt mMed m₁ m₂ wl p j k := by
    ext p; exact Matrix.mul_apply
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_const.mul (continuousOn_pi.1 (continuousOn_pi.1 hK j) k)

end LorentzLorenz

/-! ### 2. Continuity and Residual Attainment for Parameter-Dependent QP (Section 6.1) -/

section ParameterContinuity

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

private lemma frob_norm_mulVec_le {K : Matrix ι_l ι ℝ} (v : ι → ℝ) :
    ‖WithLp.toLp 2 (K *ᵥ v)‖ ≤
      Real.sqrt (∑ i : ι_l, ∑ j : ι, (K i j) ^ 2) * ‖WithLp.toLp 2 v‖ := by
  let F := Real.sqrt (∑ i : ι_l, ∑ j : ι, (K i j) ^ 2)
  have hF_nn : 0 ≤ ∑ i : ι_l, ∑ j : ι, (K i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_sq : F ^ 2 = ∑ i : ι_l, ∑ j : ι, (K i j) ^ 2 := Real.sq_sqrt hF_nn
  have hsq : ‖WithLp.toLp 2 (K *ᵥ v)‖ ^ 2 ≤ F ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hF_sq, Finset.sum_mul]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ K i j) v
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (by rwa [mul_pow])

private lemma dot_eq_real_inner' (u v : ι_l → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_sq_eq_dot' {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ sq _

private lemma transpose_mulVec_dot' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma mulVec_transpose_mul_self_dot (K : Matrix ι_l ι ℝ) (u v : ι → ℝ) :
    u ⬝ᵥ ((Kᵀ * K) *ᵥ v) = (K *ᵥ u) ⬝ᵥ (K *ᵥ v) := by
  calc u ⬝ᵥ ((Kᵀ * K) *ᵥ v)
      = u ⬝ᵥ (Kᵀ *ᵥ (K *ᵥ v)) := by rw [← mulVec_mulVec]
    _ = (Kᵀ *ᵥ (K *ᵥ v)) ⬝ᵥ u := dotProduct_comm _ _
    _ = (K *ᵥ v) ⬝ᵥ (K *ᵥ u) := transpose_mulVec_dot' K (K *ᵥ v) u
    _ = (K *ᵥ u) ⬝ᵥ (K *ᵥ v) := dotProduct_comm _ _

/-- Uniform coercivity (singular-value lower bound) on `Set.Icc 0 1`: if `K` is continuous on
`[0, 1]` and `K_p` is injective for every `p ∈ [0, 1]`, then there exists `c > 0` such that
`c ‖v‖₂ ≤ ‖K_p v‖₂` for all `p ∈ [0, 1]` and all `v : ι → ℝ`. -/
theorem exists_uniform_norm_mulVec_lb_of_injective {K : ℝ → Matrix ι_l ι ℝ}
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ v : ι → ℝ,
      c * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (K p *ᵥ v)‖ := by
  classical
  by_cases hι : IsEmpty ι
  · refine ⟨1, zero_lt_one, fun p _ v ↦ ?_⟩
    have hv : WithLp.toLp 2 v = 0 := by ext i; exact isEmptyElim i
    rw [hv, norm_zero, mul_zero]
    exact norm_nonneg _
  · rw [not_isEmpty_iff] at hι
    let i₀ : ι := Classical.arbitrary ι
    let e₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ if j = i₀ then (1 : ℝ) else 0)
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨e₀, by simp [S, he₀_norm]⟩
    have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ S) := isCompact_Icc.prod (isCompact_sphere 0 1)
    let f : ℝ × EuclideanSpace ℝ ι → ℝ := fun q ↦ ‖WithLp.toLp 2 (K q.1 *ᵥ q.2.ofLp)‖
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ S) := by
      have hcont_toLp : Continuous (WithLp.toLp 2 : (ι_l → ℝ) → EuclideanSpace ℝ ι_l) :=
        (EuclideanSpace.equiv ι_l ℝ).symm.continuous
      have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
        (EuclideanSpace.equiv ι ℝ).continuous
      have hK_fst : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ K q.1)
          (Set.Icc (0 : ℝ) 1 ×ˢ S) :=
        hK_cont.comp continuousOn_fst fun q hq ↦ hq.1
      have hprod_cont : ContinuousOn
          (fun q : ℝ × EuclideanSpace ℝ ι ↦ K q.1 *ᵥ q.2.ofLp) (Set.Icc (0 : ℝ) 1 ×ˢ S) := by
        refine continuousOn_pi.2 fun i ↦ ?_
        refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
        have hKij : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ K q.1 i j)
            (Set.Icc (0 : ℝ) 1 ×ˢ S) :=
          continuousOn_pi.1 (continuousOn_pi.1 hK_fst i) j
        have hvj : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ q.2.ofLp j)
            (Set.Icc (0 : ℝ) 1 ×ˢ S) :=
          ((continuous_apply j).comp (hcont_ofLp.comp continuous_snd)).continuousOn
        exact hKij.mul hvj
      exact ContinuousOn.norm (hcont_toLp.comp_continuousOn hprod_cont)
    obtain ⟨⟨pStar, uStar⟩, hmem, hmin⟩ := hcomp.exists_isMinOn (hIcc_ne.prod hS_ne) hf_cont
    have hc_pos : 0 < f (pStar, uStar) := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hu_norm : ‖uStar‖ = 1 := by simpa [S] using hmem.2
      have hmv : K pStar *ᵥ uStar.ofLp = 0 :=
        funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι_l ↦ x i) h0
      have hu0 : uStar.ofLp = 0 := (hK_inj pStar hmem.1) (by rwa [mulVec_zero])
      have huStar0 : uStar = 0 := by ext i; exact congrFun hu0 i
      rw [huStar0, norm_zero] at hu_norm
      linarith
    refine ⟨f (pStar, uStar), hc_pos, fun p hp v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_ne : WithLp.toLp 2 v ≠ 0 := fun h0 ↦
        hv (funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h0)
      have hvn_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr hv_ne
      let c_inv : ℝ := ‖WithLp.toLp 2 v‖⁻¹
      let u : EuclideanSpace ℝ ι := c_inv • WithLp.toLp 2 v
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hvn_pos).le]
        exact inv_mul_cancel₀ hvn_pos.ne'
      have hu_dist : dist u 0 = 1 := by rw [dist_zero_right]; exact hu_norm
      have hu_mem : u ∈ S := (Metric.mem_sphere).mpr hu_dist
      have hle : f (pStar, uStar) ≤ f (p, u) := hmin (Set.mk_mem_prod hp hu_mem)
      have hu_eq : K p *ᵥ u.ofLp = c_inv • (K p *ᵥ v) := by
        ext i; dsimp only [u]; rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, mulVec_smul]
      have hfu : f (p, u) = c_inv * ‖WithLp.toLp 2 (K p *ᵥ v)‖ := by
        dsimp only [f]
        rw [hu_eq, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hvn_pos).le]
      rw [hfu, le_inv_mul_iff₀ hvn_pos, mul_comm] at hle
      exact hle

/-- If `K.mulVec` is injective, then `tikhonovHessian K 0 = Kᵀ K` is symmetric positive
definite. -/
theorem tikhonovHessian_zero_posDef_of_injective [DecidableEq ι] {K : Matrix ι_l ι ℝ}
    (hK : Function.Injective K.mulVec) :
    (tikhonovHessian K 0).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    simp [tikhonovHessian_def, Matrix.conjTranspose, Matrix.mul_apply]
  · have hKv : K *ᵥ v ≠ 0 := fun h0 ↦ hv (hK (by rwa [mulVec_zero]))
    have hnorm : star v ⬝ᵥ (tikhonovHessian K 0 *ᵥ v) = ‖WithLp.toLp 2 (K *ᵥ v)‖ ^ 2 := by
      rw [star_trivial, tikhonovHessian_def, zero_smul, add_zero,
        mulVec_transpose_mul_self_dot, norm_sq_eq_dot']
    rw [hnorm]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦
      hKv (funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι_l ↦ x i) h0))

private lemma twoComponentSol_perturbation_bound [DecidableEq ι] {K₁ K₂ : Matrix ι_l ι ℝ}
    {r₁ r₂ : ι_l → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₁ n₂ : ι → ℝ}
    (hopt₁ : Optimization.IsQPPrimalOpt (tikhonovHessian K₁ γ) (tikhonovGrad K₁ r₁) C b n₁)
    (hopt₂ : Optimization.IsQPPrimalOpt (tikhonovHessian K₂ γ) (tikhonovGrad K₂ r₂) C b n₂) :
    ‖WithLp.toLp 2 (K₁ *ᵥ (n₂ - n₁))‖ ^ 2 + γ * ‖WithLp.toLp 2 (n₂ - n₁)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (K₁ *ᵥ (n₂ - n₁))‖ *
          (‖WithLp.toLp 2 (r₂ - r₁)‖ + ‖WithLp.toLp 2 ((K₂ - K₁) *ᵥ n₂)‖) +
        ‖WithLp.toLp 2 ((K₂ - K₁) *ᵥ (n₂ - n₁))‖ * ‖WithLp.toLp 2 (K₂ *ᵥ n₂ - r₂)‖ := by
  have hvi₁ := variational_ineq_tikhonov hγ hopt₁ hopt₂.feasible
  have hvi₂ := variational_ineq_tikhonov hγ hopt₂ hopt₁.feasible
  let d := n₂ - n₁
  let S := K₂ - K₁
  have hS_d : S *ᵥ d = K₂ *ᵥ d - K₁ *ᵥ d := sub_mulVec K₂ K₁ d
  have hS_n2 : S *ᵥ n₂ = K₂ *ᵥ n₂ - K₁ *ᵥ n₂ := sub_mulVec K₂ K₁ n₂
  have hident :
      d ⬝ᵥ ((K₁ᵀ * K₁) *ᵥ d) + γ * (d ⬝ᵥ d) +
        (d ⬝ᵥ ((K₁ᵀ * K₁) *ᵥ n₁ - K₁ᵀ *ᵥ r₁ + γ • n₁) +
          (-d) ⬝ᵥ ((K₂ᵀ * K₂) *ᵥ n₂ - K₂ᵀ *ᵥ r₂ + γ • n₂)) =
        (K₁ *ᵥ d) ⬝ᵥ (r₂ - r₁ - S *ᵥ n₂) - (S *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂ - r₂) := by
    have hK₁_d : d ⬝ᵥ ((K₁ᵀ * K₁) *ᵥ d) = (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ d) :=
      mulVec_transpose_mul_self_dot K₁ d d
    have hK₁_n₁ : d ⬝ᵥ ((K₁ᵀ * K₁) *ᵥ n₁) = (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ n₁) :=
      mulVec_transpose_mul_self_dot K₁ d n₁
    have hK₂_n₂ : (-d) ⬝ᵥ ((K₂ᵀ * K₂) *ᵥ n₂) = -((K₂ *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂)) := by
      rw [neg_dotProduct, mulVec_transpose_mul_self_dot K₂ d n₂]
    have hr₁ : d ⬝ᵥ (K₁ᵀ *ᵥ r₁) = (K₁ *ᵥ d) ⬝ᵥ r₁ := by
      rw [dotProduct_comm, transpose_mulVec_dot', dotProduct_comm]
    have hr₂ : (-d) ⬝ᵥ (K₂ᵀ *ᵥ r₂) = -((K₂ *ᵥ d) ⬝ᵥ r₂) := by
      rw [neg_dotProduct, dotProduct_comm, transpose_mulVec_dot', dotProduct_comm]
    have hK₂_eq : K₂ *ᵥ d = K₁ *ᵥ d + S *ᵥ d := by rw [hS_d]; ext i; simp
    have hK₁_n2 : K₁ *ᵥ d + K₁ *ᵥ n₁ = K₁ *ᵥ n₂ := by
      rw [← mulVec_add]; congr 1; ext i; simp [d]
    have hexpand1 : d ⬝ᵥ ((K₁ᵀ * K₁) *ᵥ n₁ - K₁ᵀ *ᵥ r₁ + γ • n₁) =
        (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ n₁) - (K₁ *ᵥ d) ⬝ᵥ r₁ + γ * (d ⬝ᵥ n₁) := by
      rw [dotProduct_add, dotProduct_sub, hK₁_n₁, hr₁, dotProduct_smul, smul_eq_mul]
    have hexpand2 : (-d) ⬝ᵥ ((K₂ᵀ * K₂) *ᵥ n₂ - K₂ᵀ *ᵥ r₂ + γ • n₂) =
        -((K₂ *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂)) - (-((K₂ *ᵥ d) ⬝ᵥ r₂)) - γ * (d ⬝ᵥ n₂) := by
      rw [dotProduct_add, dotProduct_sub, hK₂_n₂, hr₂, neg_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [hexpand1, hexpand2, hK₁_d]
    have hγ_cancel : γ * (d ⬝ᵥ d) + γ * (d ⬝ᵥ n₁) - γ * (d ⬝ᵥ n₂) = 0 := by
      have hdd : d ⬝ᵥ d = d ⬝ᵥ n₂ - d ⬝ᵥ n₁ := dotProduct_sub d n₂ n₁
      rw [hdd]; ring
    have hK_split : (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ d) + (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ n₁) -
        (K₂ *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂) =
        -((K₁ *ᵥ d) ⬝ᵥ (S *ᵥ n₂)) - (S *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂) := by
      have h1 : (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ d) + (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ n₁) =
          (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ n₂) := by
        rw [← dotProduct_add, hK₁_n2]
      have h2 : (K₂ *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂) =
          (K₁ *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂) + (S *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂) := by
        rw [hK₂_eq, add_dotProduct]
      have h3 : (K₁ *ᵥ d) ⬝ᵥ (S *ᵥ n₂) =
          (K₁ *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂) - (K₁ *ᵥ d) ⬝ᵥ (K₁ *ᵥ n₂) := by
        rw [hS_n2, dotProduct_sub]
      linarith
    have hR_split : -((K₁ *ᵥ d) ⬝ᵥ r₁) + (K₂ *ᵥ d) ⬝ᵥ r₂ =
        (K₁ *ᵥ d) ⬝ᵥ (r₂ - r₁) + (S *ᵥ d) ⬝ᵥ r₂ := by
      rw [hK₂_eq, add_dotProduct, dotProduct_sub]
      ring
    have hrhs_lhs : (K₁ *ᵥ d) ⬝ᵥ (r₂ - r₁ - S *ᵥ n₂) - (S *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂ - r₂) =
        (K₁ *ᵥ d) ⬝ᵥ (r₂ - r₁) - (K₁ *ᵥ d) ⬝ᵥ (S *ᵥ n₂) -
          ((S *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂) - (S *ᵥ d) ⬝ᵥ r₂) := by
      rw [dotProduct_sub, dotProduct_sub, dotProduct_sub]
    rw [hrhs_lhs]
    linarith
  have hsum_nn : 0 ≤ d ⬝ᵥ ((K₁ᵀ * K₁) *ᵥ n₁ - K₁ᵀ *ᵥ r₁ + γ • n₁) +
      (-d) ⬝ᵥ ((K₂ᵀ * K₂) *ᵥ n₂ - K₂ᵀ *ᵥ r₂ + γ • n₂) := by
    have heq : -d = n₁ - n₂ := by ext i; simp [d]
    rw [heq]
    exact add_nonneg hvi₁ hvi₂
  have hle_dot : ‖WithLp.toLp 2 (K₁ *ᵥ d)‖ ^ 2 + γ * ‖WithLp.toLp 2 d‖ ^ 2 ≤
      (K₁ *ᵥ d) ⬝ᵥ (r₂ - r₁ - S *ᵥ n₂) - (S *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂ - r₂) := by
    rw [norm_sq_eq_dot', norm_sq_eq_dot', ← mulVec_transpose_mul_self_dot K₁ d d]
    linarith
  have hK₁_cs : (K₁ *ᵥ d) ⬝ᵥ (r₂ - r₁ - S *ᵥ n₂) ≤
      ‖WithLp.toLp 2 (K₁ *ᵥ d)‖ *
        (‖WithLp.toLp 2 (r₂ - r₁)‖ + ‖WithLp.toLp 2 (S *ᵥ n₂)‖) := by
    rw [dot_eq_real_inner']
    calc ⟪WithLp.toLp 2 (K₁ *ᵥ d), WithLp.toLp 2 (r₂ - r₁ - S *ᵥ n₂)⟫_ℝ
        ≤ ‖WithLp.toLp 2 (K₁ *ᵥ d)‖ * ‖WithLp.toLp 2 (r₂ - r₁ - S *ᵥ n₂)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 (K₁ *ᵥ d)‖ *
            (‖WithLp.toLp 2 (r₂ - r₁)‖ + ‖WithLp.toLp 2 (S *ᵥ n₂)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hsub : WithLp.toLp 2 (r₂ - r₁ - S *ᵥ n₂) =
              WithLp.toLp 2 (r₂ - r₁) - WithLp.toLp 2 (S *ᵥ n₂) := by ext i; simp
          rw [hsub]
          exact norm_sub_le _ _
  have hS_cs : -((S *ᵥ d) ⬝ᵥ (K₂ *ᵥ n₂ - r₂)) ≤
      ‖WithLp.toLp 2 (S *ᵥ d)‖ * ‖WithLp.toLp 2 (K₂ *ᵥ n₂ - r₂)‖ := by
    rw [← neg_dotProduct, dot_eq_real_inner']
    calc ⟪WithLp.toLp 2 (-(S *ᵥ d)), WithLp.toLp 2 (K₂ *ᵥ n₂ - r₂)⟫_ℝ
        ≤ ‖WithLp.toLp 2 (-(S *ᵥ d))‖ * ‖WithLp.toLp 2 (K₂ *ᵥ n₂ - r₂)‖ :=
          real_inner_le_norm _ _
      _ = ‖WithLp.toLp 2 (S *ᵥ d)‖ * ‖WithLp.toLp 2 (K₂ *ᵥ n₂ - r₂)‖ := by
          rw [WithLp.toLp_neg, norm_neg]
  exact hle_dot.trans (sub_le_iff_le_add.mpr (by linarith))

/-- Uniform solution norm bound on `[0, 1]` and any bounded data ball when `K` is continuous and
injective on `[0, 1]`. -/
theorem twoComponentSol_norm_bound_Icc [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₀ : ι → ℝ} (hfeas : Optimization.IsQPFeasible C b n₀)
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec)
    (r₀ : ι_l → ℝ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y : ι_l → ℝ,
      ‖WithLp.toLp 2 (y - r₀)‖ ≤ R → ∀ γ : ℝ, 0 ≤ γ → ∀ n : ι → ℝ,
        Optimization.IsQPPrimalOpt (tikhonovHessian (K p) γ) (tikhonovGrad (K p) y) C b n →
        ‖WithLp.toLp 2 n‖ ≤ B := by
  obtain ⟨c, hc, hlb⟩ := exists_uniform_norm_mulVec_lb_of_injective hK_cont hK_inj
  have hfrob_cont : ContinuousOn (fun p ↦ Real.sqrt (∑ i : ι_l, ∑ j : ι, (K p i j) ^ 2))
      (Set.Icc 0 1) :=
    ContinuousOn.sqrt (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_pi.1 (continuousOn_pi.1 hK_cont i) j).pow 2)
  obtain ⟨pM, _, hpM_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hfrob_cont
  let M_K := Real.sqrt (∑ i : ι_l, ∑ j : ι, (K pM i j) ^ 2)
  have hMK_nn : 0 ≤ M_K := Real.sqrt_nonneg _
  let Y := ‖WithLp.toLp 2 r₀‖ + max R 0
  let B := (M_K * ‖WithLp.toLp 2 n₀‖ + 2 * Y) / c + ‖WithLp.toLp 2 n₀‖
  refine ⟨B, by positivity, fun p hp y hy γ hγ n hopt ↦ ?_⟩
  have hopt' := ((tikhonov_isQPPrimalOpt_iff (K p) y γ C b n).mp hopt).2 n₀ hfeas
  simp only [tikhonovObj_def] at hopt'
  have hy_norm : ‖WithLp.toLp 2 y‖ ≤ Y := by
    have hsub : WithLp.toLp 2 y = WithLp.toLp 2 (y - r₀) + WithLp.toLp 2 r₀ := by ext i; simp
    calc ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 (y - r₀)‖ + ‖WithLp.toLp 2 r₀‖ := by
          rw [hsub]; exact norm_add_le _ _
      _ ≤ R + ‖WithLp.toLp 2 r₀‖ := by linarith
      _ ≤ Y := by linarith [le_max_left R 0]
  have hKn0 : ‖WithLp.toLp 2 (K p *ᵥ n₀)‖ ≤ M_K * ‖WithLp.toLp 2 n₀‖ :=
    (frob_norm_mulVec_le n₀).trans (mul_le_mul_of_nonneg_right (hpM_max hp) (norm_nonneg _))
  rcases le_or_gt (‖WithLp.toLp 2 n‖) (‖WithLp.toLp 2 n₀‖) with hle | hgt
  · exact hle.trans (by linarith [show 0 ≤ (M_K * ‖WithLp.toLp 2 n₀‖ + 2 * Y) / c by positivity])
  · have hγ_le : (1 / 2 : ℝ) * γ * ‖WithLp.toLp 2 n₀‖ ^ 2 ≤
        (1 / 2 : ℝ) * γ * ‖WithLp.toLp 2 n‖ ^ 2 := by
      have : ‖WithLp.toLp 2 n₀‖ ^ 2 ≤ ‖WithLp.toLp 2 n‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hgt.le
      nlinarith
    have hres_le : ‖WithLp.toLp 2 (K p *ᵥ n - y)‖ ≤ ‖WithLp.toLp 2 (K p *ᵥ n₀ - y)‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have htri1 : ‖WithLp.toLp 2 (K p *ᵥ n)‖ ≤
        ‖WithLp.toLp 2 (K p *ᵥ n - y)‖ + ‖WithLp.toLp 2 y‖ := by
      have h : WithLp.toLp 2 (K p *ᵥ n) = WithLp.toLp 2 (K p *ᵥ n - y) + WithLp.toLp 2 y := by
        ext i; simp
      rw [h]; exact norm_add_le _ _
    have htri2 : ‖WithLp.toLp 2 (K p *ᵥ n₀ - y)‖ ≤
        ‖WithLp.toLp 2 (K p *ᵥ n₀)‖ + ‖WithLp.toLp 2 y‖ := by
      have h : WithLp.toLp 2 (K p *ᵥ n₀ - y) =
          WithLp.toLp 2 (K p *ᵥ n₀) - WithLp.toLp 2 y := by ext i; simp
      rw [h]; exact norm_sub_le _ _
    have hc_le : c * ‖WithLp.toLp 2 n‖ ≤ M_K * ‖WithLp.toLp 2 n₀‖ + 2 * Y :=
      (hlb p hp n).trans (by linarith)
    have hdiv : ‖WithLp.toLp 2 n‖ ≤ (M_K * ‖WithLp.toLp 2 n₀‖ + 2 * Y) / c :=
      (le_div_iff₀ hc).mpr (by linarith)
    linarith [norm_nonneg (WithLp.toLp 2 n₀)]

/-- Joint continuity `(p, y) ↦ n(p, y)` on `Set.Icc 0 1 ×ˢ Y` for parameter-dependent
Tikhonov QP (6.3) (with `γ ≥ 0`, assuming `K_p` injective on `[0, 1]` when
`γ = 0`). -/
theorem twoComponentSol_continuousOn_prod [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    {Y : Set (ι_l → ℝ)} {γ : ℝ} (hγ : 0 ≤ γ) {C : Matrix κ ι ℝ} {b : κ → ℝ}
    (n : ℝ → (ι_l → ℝ) → ι → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : γ = 0 → ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec)
    (hopt : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Y,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K p) γ) (tikhonovGrad (K p) y) C b (n p y)) :
    ContinuousOn (fun q : ℝ × (ι_l → ℝ) ↦ WithLp.toLp 2 (n q.1 q.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
  have hcont_toLp : Continuous (WithLp.toLp 2 : (ι_l → ℝ) → EuclideanSpace ℝ ι_l) :=
    (EuclideanSpace.equiv ι_l ℝ).symm.continuous
  have hcoerc : ∀ p₁ ∈ Set.Icc (0 : ℝ) 1, ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ v : ι → ℝ,
      c₁ * ‖WithLp.toLp 2 v‖ ^ 2 ≤
        ‖WithLp.toLp 2 (K p₁ *ᵥ v)‖ ^ 2 + γ * ‖WithLp.toLp 2 v‖ ^ 2 := by
    intro p₁ hp₁
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · have hH : (tikhonovHessian (K p₁) 0).PosDef :=
        tikhonovHessian_zero_posDef_of_injective (hK_inj rfl p₁ hp₁)
      obtain ⟨c, hc, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hH
      refine ⟨c, hc, fun v ↦ ?_⟩
      have heq : v ⬝ᵥ (tikhonovHessian (K p₁) 0 *ᵥ v) = ‖WithLp.toLp 2 (K p₁ *ᵥ v)‖ ^ 2 := by
        rw [tikhonovHessian_def, zero_smul, add_zero, mulVec_transpose_mul_self_dot,
          norm_sq_eq_dot']
      rw [zero_mul, add_zero, ← heq, norm_sq_eq_dot']
      exact hray v
    · refine ⟨γ, hγ_pos, fun v ↦ ?_⟩
      linarith [sq_nonneg ‖WithLp.toLp 2 (K p₁ *ᵥ v)‖]
  have hfrob_cont : ContinuousOn (fun p ↦ Real.sqrt (∑ i : ι_l, ∑ j : ι, (K p i j) ^ 2))
      (Set.Icc 0 1) :=
    ContinuousOn.sqrt (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_pi.1 (continuousOn_pi.1 hK_cont i) j).pow 2)
  obtain ⟨pM, _, hpM_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hfrob_cont
  let M_K := Real.sqrt (∑ i : ι_l, ∑ j : ι, (K pM i j) ^ 2)
  have hMK_nn : 0 ≤ M_K := Real.sqrt_nonneg _
  rw [Metric.continuousOn_iff]
  rintro ⟨p₁, y₁⟩ ⟨hp₁, hy₁⟩ ε hε
  obtain ⟨c₁, hc₁, hc₁_lb⟩ := hcoerc p₁ hp₁
  let n₀ := n p₁ y₁
  have hfeas : Optimization.IsQPFeasible C b n₀ := (hopt p₁ hp₁ y₁ hy₁).feasible
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ p₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Y,
      ‖WithLp.toLp 2 (y₂ - y₁)‖ ≤ 1 → ‖WithLp.toLp 2 (n p₂ y₂)‖ ≤ B := by
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · exact twoComponentSol_norm_bound_Icc hfeas hK_cont (hK_inj rfl) y₁ 1 |>.imp fun B hB ↦
        ⟨hB.1, fun p₂ hp₂ y₂ hy₂_mem hy₂ ↦
          hB.2 p₂ hp₂ y₂ hy₂ 0 le_rfl (n p₂ y₂) (hopt p₂ hp₂ y₂ hy₂_mem)⟩
    · let Y₀ := ‖WithLp.toLp 2 y₁‖ + 1
      let B := Real.sqrt ((M_K * ‖WithLp.toLp 2 n₀‖ + Y₀) ^ 2 / γ + ‖WithLp.toLp 2 n₀‖ ^ 2)
      refine ⟨B, Real.sqrt_nonneg _, fun p₂ hp₂ y₂ hy₂_mem hy₂ ↦ ?_⟩
      have hmin := ((tikhonov_isQPPrimalOpt_iff (K p₂) y₂ γ C b (n p₂ y₂)).mp
        (hopt p₂ hp₂ y₂ hy₂_mem)).2 n₀ hfeas
      simp only [tikhonovObj_def] at hmin
      have hy₂_norm : ‖WithLp.toLp 2 y₂‖ ≤ Y₀ := by
        have hsub : WithLp.toLp 2 y₂ = WithLp.toLp 2 (y₂ - y₁) + WithLp.toLp 2 y₁ := by ext i; simp
        rw [hsub]; exact (norm_add_le _ _).trans (by linarith)
      have hKn₀ : ‖WithLp.toLp 2 (K p₂ *ᵥ n₀ - y₂)‖ ≤ M_K * ‖WithLp.toLp 2 n₀‖ + Y₀ := by
        have hsub : WithLp.toLp 2 (K p₂ *ᵥ n₀ - y₂) =
            WithLp.toLp 2 (K p₂ *ᵥ n₀) - WithLp.toLp 2 y₂ := by ext i; simp
        rw [hsub]
        have h1 : ‖WithLp.toLp 2 (K p₂ *ᵥ n₀)‖ ≤ M_K * ‖WithLp.toLp 2 n₀‖ :=
          (frob_norm_mulVec_le n₀).trans (mul_le_mul_of_nonneg_right (hpM_max hp₂) (norm_nonneg _))
        exact (norm_sub_le _ _).trans (by linarith)
      have hsq_le : γ * ‖WithLp.toLp 2 (n p₂ y₂)‖ ^ 2 ≤
          (M_K * ‖WithLp.toLp 2 n₀‖ + Y₀) ^ 2 + γ * ‖WithLp.toLp 2 n₀‖ ^ 2 := by
        have h1 : ‖WithLp.toLp 2 (K p₂ *ᵥ n₀ - y₂)‖ ^ 2 ≤ (M_K * ‖WithLp.toLp 2 n₀‖ + Y₀) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hKn₀ 2
        linarith [sq_nonneg ‖WithLp.toLp 2 (K p₂ *ᵥ n p₂ y₂ - y₂)‖]
      have hdiv : ‖WithLp.toLp 2 (n p₂ y₂)‖ ^ 2 ≤
          (M_K * ‖WithLp.toLp 2 n₀‖ + Y₀) ^ 2 / γ + ‖WithLp.toLp 2 n₀‖ ^ 2 := by
        have hd := div_le_div_of_nonneg_right hsq_le hγ_pos.le
        rwa [mul_div_cancel_left₀ _ hγ_pos.ne', add_div, mul_div_cancel_left₀ _ hγ_pos.ne'] at hd
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by rwa [Real.sq_sqrt (by positivity)])
  obtain ⟨B, hB, hbound_n⟩ := hbound
  let Y₁ := ‖WithLp.toLp 2 y₁‖ + 1
  let M_res := M_K * B + Y₁
  have hMres_nn : 0 ≤ M_res := by positivity
  let η : ℝ := min 1 (c₁ * ε / (2 * (M_K * (1 + B) + M_res + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hK_entry_ev : ∀ᶠ p₂ in 𝓝[Set.Icc (0 : ℝ) 1] p₁, ∀ (i : ι_l) (j : ι),
      |K p₂ i j - K p₁ i j| < η / Real.sqrt (Fintype.card ι_l * Fintype.card ι + 1) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hij : ContinuousOn (fun p ↦ K p i j) (Set.Icc 0 1) :=
      continuousOn_pi.1 (continuousOn_pi.1 hK_cont i) j
    exact (Metric.tendsto_nhds.mp (hij p₁ hp₁))
      (η / Real.sqrt (Fintype.card ι_l * Fintype.card ι + 1)) (by positivity)
  obtain ⟨δK, hδK_pos, hδK⟩ :=
    (Metric.nhdsWithin_basis_ball (x := p₁) (s := Set.Icc (0 : ℝ) 1)).eventually_iff.mp hK_entry_ev
  obtain ⟨δy, hδy_pos, hδy⟩ := Metric.continuous_iff.mp hcont_toLp y₁ η hη_pos
  refine ⟨min δK δy, lt_min hδK_pos hδy_pos, ?_⟩
  rintro ⟨p₂, y₂⟩ ⟨hp₂, hy₂⟩ hdist
  have hdist_p : dist p₂ p₁ < δK :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdist_y : dist y₂ y₁ < δy :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hy_toLp : ‖WithLp.toLp 2 (y₂ - y₁)‖ < η := by
    simpa only [dist_eq_norm, WithLp.toLp_sub] using hδy y₂ hdist_y
  have hy_le1 : ‖WithLp.toLp 2 (y₂ - y₁)‖ ≤ 1 := hy_toLp.le.trans (min_le_left _ _)
  have hn₂_le : ‖WithLp.toLp 2 (n p₂ y₂)‖ ≤ B := hbound_n p₂ hp₂ y₂ hy₂ hy_le1
  have hK_entry : ∀ i j,
      |K p₂ i j - K p₁ i j| < η / Real.sqrt (Fintype.card ι_l * Fintype.card ι + 1) :=
    fun i j ↦ by simpa only [Real.dist_eq] using hδK ⟨hdist_p, hp₂⟩ i j
  have hfrob_diff : Real.sqrt (∑ i : ι_l, ∑ j : ι, (K p₂ i j - K p₁ i j) ^ 2) ≤ η := by
    have hsq : ∑ i : ι_l, ∑ j : ι, (K p₂ i j - K p₁ i j) ^ 2 ≤ η ^ 2 := by
      have hcard : ∀ i : ι_l, ∀ j : ι, (K p₂ i j - K p₁ i j) ^ 2 ≤
          (η / Real.sqrt (Fintype.card ι_l * Fintype.card ι + 1)) ^ 2 := fun i j ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hK_entry i j).le 2
      have hsum_le : ∑ i : ι_l, ∑ j : ι, (K p₂ i j - K p₁ i j) ^ 2 ≤
          (Fintype.card ι_l : ℝ) * Fintype.card ι *
            (η / Real.sqrt (Fintype.card ι_l * Fintype.card ι + 1)) ^ 2 := by
        calc ∑ i : ι_l, ∑ j : ι, (K p₂ i j - K p₁ i j) ^ 2
            ≤ ∑ _ : ι_l, ∑ _ : ι,
                (η / Real.sqrt (Fintype.card ι_l * Fintype.card ι + 1)) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcard i j
          _ = (Fintype.card ι_l : ℝ) * Fintype.card ι *
                (η / Real.sqrt (Fintype.card ι_l * Fintype.card ι + 1)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      refine hsum_le.trans ?_
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have hpos : (0 : ℝ) < (Fintype.card ι_l : ℝ) * Fintype.card ι + 1 := by positivity
      calc (Fintype.card ι_l : ℝ) * Fintype.card ι * (η ^ 2 / ((Fintype.card ι_l : ℝ) *
            Fintype.card ι + 1))
          = ((Fintype.card ι_l : ℝ) * Fintype.card ι /
              ((Fintype.card ι_l : ℝ) * Fintype.card ι + 1)) * η ^ 2 := by ring
        _ ≤ 1 * η ^ 2 :=
            mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr (by linarith)) (sq_nonneg _)
        _ = η ^ 2 := one_mul _
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hη_pos.le).mp
      (by rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  let d := n p₂ y₂ - n p₁ y₁
  have hpert := twoComponentSol_perturbation_bound hγ (hopt p₁ hp₁ y₁ hy₁) (hopt p₂ hp₂ y₂ hy₂)
  have hcoerc_d := hc₁_lb d
  have hKp1_d : ‖WithLp.toLp 2 (K p₁ *ᵥ d)‖ ≤ M_K * ‖WithLp.toLp 2 d‖ :=
    (frob_norm_mulVec_le d).trans (mul_le_mul_of_nonneg_right (hpM_max hp₁) (norm_nonneg _))
  have hS_d : ‖WithLp.toLp 2 ((K p₂ - K p₁) *ᵥ d)‖ ≤ η * ‖WithLp.toLp 2 d‖ :=
    (frob_norm_mulVec_le d).trans (mul_le_mul_of_nonneg_right hfrob_diff (norm_nonneg _))
  have hS_n2 : ‖WithLp.toLp 2 ((K p₂ - K p₁) *ᵥ n p₂ y₂)‖ ≤ η * B :=
    (frob_norm_mulVec_le (n p₂ y₂)).trans (mul_le_mul hfrob_diff hn₂_le (norm_nonneg _) hη_pos.le)
  have hres₂ : ‖WithLp.toLp 2 (K p₂ *ᵥ n p₂ y₂ - y₂)‖ ≤ M_res := by
    have hsub : WithLp.toLp 2 (K p₂ *ᵥ n p₂ y₂ - y₂) =
        WithLp.toLp 2 (K p₂ *ᵥ n p₂ y₂) - WithLp.toLp 2 y₂ := by ext i; simp
    have hy₂_sub : WithLp.toLp 2 y₂ = WithLp.toLp 2 (y₂ - y₁) + WithLp.toLp 2 y₁ := by ext i; simp
    have hy₂_le : ‖WithLp.toLp 2 y₂‖ ≤ Y₁ := by
      rw [hy₂_sub]; exact (norm_add_le _ _).trans (by linarith)
    have hK₂_le : ‖WithLp.toLp 2 (K p₂ *ᵥ n p₂ y₂)‖ ≤ M_K * B :=
      (frob_norm_mulVec_le _).trans (mul_le_mul (hpM_max hp₂) hn₂_le (norm_nonneg _) hMK_nn)
    rw [hsub]; exact (norm_sub_le _ _).trans (by linarith)
  have hlin_d : c₁ * ‖WithLp.toLp 2 d‖ ^ 2 ≤
      ‖WithLp.toLp 2 d‖ * (M_K * (η + η * B) + η * M_res) := by
    have h1 : ‖WithLp.toLp 2 (K p₁ *ᵥ d)‖ *
        (‖WithLp.toLp 2 (y₂ - y₁)‖ + ‖WithLp.toLp 2 ((K p₂ - K p₁) *ᵥ n p₂ y₂)‖) ≤
        (M_K * ‖WithLp.toLp 2 d‖) * (η + η * B) :=
      mul_le_mul hKp1_d (by linarith) (by positivity) (by positivity)
    have h2 : ‖WithLp.toLp 2 ((K p₂ - K p₁) *ᵥ d)‖ * ‖WithLp.toLp 2 (K p₂ *ᵥ n p₂ y₂ - y₂)‖ ≤
        (η * ‖WithLp.toLp 2 d‖) * M_res :=
      mul_le_mul hS_d hres₂ (norm_nonneg _) (by positivity)
    linarith
  have hd_lt : ‖WithLp.toLp 2 d‖ < ε := by
    by_cases hd0 : ‖WithLp.toLp 2 d‖ = 0
    · rw [hd0]; exact hε
    · have hd_pos : 0 < ‖WithLp.toLp 2 d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      have hc₁d : c₁ * ‖WithLp.toLp 2 d‖ ≤ η * (M_K * (1 + B) + M_res) := by nlinarith
      have hden_pos : 0 < M_K * (1 + B) + M_res + 1 := by positivity
      have hη_bound : η * (M_K * (1 + B) + M_res) < c₁ * ε := by
        calc η * (M_K * (1 + B) + M_res)
            ≤ (c₁ * ε / (2 * (M_K * (1 + B) + M_res + 1))) * (M_K * (1 + B) + M_res) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ < (c₁ * ε / (2 * (M_K * (1 + B) + M_res + 1))) *
                (2 * (M_K * (1 + B) + M_res + 1)) := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              linarith [show 0 ≤ M_K * (1 + B) + M_res by positivity]
          _ = c₁ * ε := by field_simp [hden_pos.ne']
      nlinarith
  dsimp only [d] at hd_lt
  simpa only [dist_eq_norm, WithLp.toLp_sub] using hd_lt

/-- **Proposition 6.1 (Section 6.1)**, with injectivity of `K_p` on `[0, 1]` when `γ = 0`: for
continuous `p ↦ K_p` on `[0, 1]`, the minimizer `p ↦ n_p` of Equation (6.3)
is continuous on `[0, 1]` (holding for all `γ ≥ 0`). -/
theorem twoComponentSol_continuousOn [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    (r : ι_l → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {C : Matrix κ ι ℝ} {b : κ → ℝ} (n : ℝ → ι → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : γ = 0 → ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec)
    (hopt : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K p) γ) (tikhonovGrad (K p) r) C b (n p)) :
    ContinuousOn (fun p ↦ WithLp.toLp 2 (n p)) (Set.Icc 0 1) := by
  have hprod := twoComponentSol_continuousOn_prod (Y := {r}) hγ (fun p _ ↦ n p) hK_cont hK_inj
    (fun p hp _ hy ↦ by rcases hy with rfl; exact hopt p hp)
  exact hprod.comp (continuous_id.prodMk continuous_const).continuousOn
    fun p hp ↦ ⟨hp, Set.mem_singleton r⟩

/-- **Corollary 6.2 (Section 6.1)**, with injectivity of `K_p` on `[0, 1]`
when `γ = 0`: the residual `p ↦ ‖K_p n_p - r‖₂` is continuous on `[0, 1]` and attains its global
minimum on `[0, 1]`. -/
theorem twoComponentResidual_continuousOn_and_attainment [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    (r : ι_l → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {C : Matrix κ ι ℝ} {b : κ → ℝ} (n : ℝ → ι → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : γ = 0 → ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec)
    (hopt : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K p) γ) (tikhonovGrad (K p) r) C b (n p)) :
    ContinuousOn (fun p ↦ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖) (Set.Icc 0 1) ∧
      ∃ pStar ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (K pStar *ᵥ n pStar - r)‖ ≤ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ := by
  have hsol := twoComponentSol_continuousOn r hγ n hK_cont hK_inj hopt
  have hcont_toLp : Continuous (WithLp.toLp 2 : (ι_l → ℝ) → EuclideanSpace ℝ ι_l) :=
    (EuclideanSpace.equiv ι_l ℝ).symm.continuous
  have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    (EuclideanSpace.equiv ι ℝ).continuous
  have hmul : ContinuousOn (fun p ↦ K p *ᵥ n p - r) (Set.Icc 0 1) := by
    refine continuousOn_pi.2 fun i ↦ ?_
    refine (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).sub continuousOn_const
    have hKij : ContinuousOn (fun p ↦ K p i j) (Set.Icc 0 1) :=
      continuousOn_pi.1 (continuousOn_pi.1 hK_cont i) j
    have hnj : ContinuousOn (fun p ↦ n p j) (Set.Icc 0 1) :=
      ((continuous_apply j).comp hcont_ofLp).comp_continuousOn hsol
    exact hKij.mul hnj
  have hres_cont : ContinuousOn (fun p ↦ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖) (Set.Icc 0 1) :=
    ContinuousOn.norm (hcont_toLp.comp_continuousOn hmul)
  obtain ⟨pStar, hpStar, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hres_cont
  exact ⟨hres_cont, pStar, hpStar, fun p hp ↦ hmin hp⟩

end ParameterContinuity

end Papers.arxiv_1606_01293
