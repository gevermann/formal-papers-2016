module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sêcloka Lazare Guedezounme, Antonin Danvidé
   Kanfon, Dine Ousmane Samary, "Spherically symmetric potential in noncommutative spacetime
   with a compactified extra dimensions", arXiv:1602.04610, https://arxiv.org/abs/1602.04610v1,
   DOI: https://doi.org/10.1140/epjc/s10052-016-4359-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_04610.Defs

import PaperLib.Analysis.SpecialFunctions.PeriodicCylinderKernel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Compactified Extra-Dimension Lattice Sums and Fourier Expansions

This module formalizes under standard Lean axioms the circle eigenmodes, first-order
noncommutative image-term expansions, periodic image lattice sums, radial derivatives, Fourier
series expansions, zero-mode circle averages, and Yukawa potential identities for the
`(4 + 1)`-dimensional noncommutative hydrogen atom with one compactified extra dimension studied in
Guedezounme, Kanfon, and Samary (`arXiv:1602.04610`), building on
`PaperLib.Analysis.SpecialFunctions.PeriodicCylinderKernel`.

## Main declarations

* `Papers.arxiv_1602_04610.hasDerivAt_circleMode`,
  `Papers.arxiv_1602_04610.hasDerivAt_deriv_circleMode`,
  `Papers.arxiv_1602_04610.secondDeriv_circleMode`,
  `Papers.arxiv_1602_04610.integral_conj_circleMode_mul`: first and second derivatives and
  `L^2([-\pi R, \pi R])` orthonormality of the compactified circle Fourier modes `circleMode`.
* `Papers.arxiv_1602_04610.hasDerivAt_compactifiedImageTerm_ncShift`,
  `Papers.arxiv_1602_04610.compactifiedImageTerm4_ncShift`: first-order `\theta`-expansion of
  each `(D + 1)`-dimensional periodic Coulomb image term and its `D = 4` specialization.
* `Papers.arxiv_1602_04610.summable_compactifiedCoulombKernel`,
  `Papers.arxiv_1602_04610.compactifiedCoulombKernel_eq_closedForm`: unconditional summability
  and exact hyperbolic-trigonometric closed form for the periodic `D = 4` Coulomb lattice sum.
* `Papers.arxiv_1602_04610.hasDerivAt_compactifiedKernelClosedForm_r`,
  `Papers.arxiv_1602_04610.tsum_compactifiedCoulombKernel_sq_eq`: radial differentiation of
  the closed-form kernel and term-by-term differentiated lattice sum.
* `Papers.arxiv_1602_04610.compactifiedKernelClosedForm_eq_fourier`,
  `Papers.arxiv_1602_04610.compactifiedCoulombFirstOrder_eq_fourier`,
  `Papers.arxiv_1602_04610.coulombFourierA_zero`,
  `Papers.arxiv_1602_04610.coulombFourierB_zero`,
  `Papers.arxiv_1602_04610.integral_compactifiedCoulomb_zeroMode`: Poisson-type geometric
  Fourier series for the commutative and first-order noncommutative compactified `D = 4` Coulomb
  potentials and circle-average extraction of the `n = 0` Fourier coefficients.
* `Papers.arxiv_1602_04610.coulombNormalizedLatticeSum_eq`,
  `Papers.arxiv_1602_04610.yukawaLatticeSum_lt_coulomb`,
  `Papers.arxiv_1602_04610.yukawaLatticeSum_zero_eq_closedForm`,
  `Papers.arxiv_1602_04610.yukawaZeroScreening_eq_fourier`: normalized Coulomb lattice sum,
  strict upper bound for positive screening mass `c > 0`, zero-screening reduction, and closed-form
  Fourier series for arbitrary coupling `V_0`.

## Source correspondence

* `DLK-Reponse.tex` (`arXiv:1602.04610`):
  - Lines 186-188: `secondDeriv_circleMode`, `integral_conj_circleMode_mul`.
  - Lines 286-293: `hasDerivAt_compactifiedImageTerm_ncShift`,
    `compactifiedImageTerm4_ncShift`.
  - `\label{newphan}` (line 296): `summable_compactifiedCoulombKernel`,
    `compactifiedCoulombKernel_eq_closedForm`.
  - Lines 300-306: `hasDerivAt_compactifiedKernelClosedForm_r`,
    `tsum_compactifiedCoulombKernel_sq_eq`.
  - Lines 309-326 (`\label{V_{comp}}`): `compactifiedKernelClosedForm_eq_fourier`,
    `compactifiedCoulombFirstOrder_eq_fourier`, `coulombFourierA_zero`, `coulombFourierB_zero`,
    `integral_compactifiedCoulomb_zeroMode`.
  - Lines 376-378, lines 397-405, lines 410-430:
    `coulombNormalizedLatticeSum_eq`, `yukawaLatticeSum_lt_coulomb`,
    `yukawaLatticeSum_zero_eq_closedForm`, `yukawaZeroScreening_eq_fourier`.
-/

@[expose] public section

noncomputable section

open Complex Real Filter MeasureTheory Set
open scoped Nat Topology Interval

namespace Papers.arxiv_1602_04610

/-! ### Section 1: Compactified Circle Fourier Modes and Orthonormality -/

/-- First derivative of the compactified circle mode `w ↦ circleMode R n w`. -/
theorem hasDerivAt_circleMode (R : ℝ) (n : ℤ) (w : ℝ) :
    HasDerivAt (circleMode R n)
      ((Complex.I * (n : ℂ) / (R : ℂ)) * circleMode R n w) w := by
  let c : ℂ := ((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ)
  let α : ℂ := Complex.I * (n : ℂ) / (R : ℂ)
  have hw : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α w := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul α
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
      (Complex.exp (α * (w : ℂ)) * α) w :=
    (Complex.hasDerivAt_exp (α * (w : ℂ))).comp w hw
  have hfn : (fun t : ℝ ↦ c * Complex.exp (α * (t : ℂ))) = circleMode R n := by
    ext t
    simp only [circleMode_def, c, α]
    ring_nf
  rw [← hfn]
  refine (hexp.const_mul c).congr_deriv ?_
  simp only [c, α]
  ring

/-- Second derivative of the compactified circle mode `w ↦ circleMode R n w` for `R ≠ 0`. -/
theorem hasDerivAt_deriv_circleMode {R : ℝ} (hR : R ≠ 0) (n : ℤ) (w : ℝ) :
    HasDerivAt (deriv (circleMode R n))
      ((kkEigenvalue R n : ℂ) * circleMode R n w) w := by
  let α : ℂ := Complex.I * (n : ℂ) / (R : ℂ)
  have hderiv_eq : deriv (circleMode R n) = fun t : ℝ ↦ α * circleMode R n t := by
    ext t
    exact (hasDerivAt_circleMode R n t).deriv
  rw [hderiv_eq]
  refine ((hasDerivAt_circleMode R n w).const_mul α).congr_deriv ?_
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  simp only [kkEigenvalue_def, α]
  push_cast
  field_simp [hRC]
  rw [Complex.I_sq]
  ring

/-- Eigenvalue equation `\partial_w^2 e_n(w) = -(n^2 / R^2) e_n(w)` for the compactified
circle Fourier mode `circleMode R n` when `R ≠ 0`. -/
theorem secondDeriv_circleMode {R : ℝ} (hR : R ≠ 0) (n : ℤ) (w : ℝ) :
    deriv (deriv (circleMode R n)) w = (kkEigenvalue R n : ℂ) * circleMode R n w :=
  (hasDerivAt_deriv_circleMode hR n w).deriv

/-- Pointwise product of the complex-conjugated mode `e_n(w)` with `e_m(w)` for `0 < R`. -/
theorem star_circleMode_mul_circleMode {R : ℝ} (hR : 0 < R) (n m : ℤ) (w : ℝ) :
    starRingEnd ℂ (circleMode R n w) * circleMode R m w =
      ((1 / (2 * Real.pi * R) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((m : ℂ) - (n : ℂ)) * (w : ℂ) / (R : ℂ)) := by
  simp only [circleMode_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) =
      -(Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
    simp only [map_div₀, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    ring
  rw [hconj]
  have hsq : ((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ) = ((1 / (2 * Real.pi * R) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have hpos : 0 < 2 * Real.pi * R := by positivity
    rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
  calc
    ((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) *
        (((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (w : ℂ) / (R : ℂ)))
      = (((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ) *
          ((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ)) *
          (Complex.exp (-(Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) *
            Complex.exp (Complex.I * (m : ℂ) * (w : ℂ) / (R : ℂ))) := by ring
    _ = ((1 / (2 * Real.pi * R) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m : ℂ) - (n : ℂ)) * (w : ℂ) / (R : ℂ)) := by
        rw [hsq, ← Complex.exp_add]
        congr 2
        ring

/-- `L^2([-\pi R, \pi R])` orthonormality of the compactified circle modes `circleMode R n`
for `0 < R`. -/
theorem integral_conj_circleMode_mul {R : ℝ} (hR : 0 < R) (n m : ℤ) :
    ∫ w in (-Real.pi * R)..(Real.pi * R),
      starRingEnd ℂ (circleMode R n w) * circleMode R m w = if n = m then 1 else 0 := by
  simp_rw [star_circleMode_mul_circleMode hR n m]
  by_cases hnm : n = m
  · subst hnm
    simp only [sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    have hne : (2 * Real.pi * R : ℂ) ≠ 0 := by
      have : 2 * Real.pi * R ≠ 0 := by positivity
      exact_mod_cast this
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    push_cast
    field_simp [hne, hRC]
    ring
  · simp only [hnm, ↓reduceIte]
    let k : ℤ := m - n
    have hk_ne : (k : ℂ) ≠ 0 := by
      have : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
      exact_mod_cast this
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    let β : ℂ := Complex.I * (k : ℂ) / (R : ℂ)
    have hβ_ne : β ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hk_ne) hRC
    let c : ℂ := ((1 / (2 * Real.pi * R) : ℝ) : ℂ)
    let F : ℝ → ℂ := fun w ↦ (c / β) * Complex.exp (β * (w : ℂ))
    have hF_deriv : ∀ w ∈ uIcc (-Real.pi * R) (Real.pi * R),
        HasDerivAt F (c * Complex.exp (Complex.I * ((m : ℂ) - (n : ℂ)) * (w : ℂ) / (R : ℂ))) w := by
      intro w _
      have hw : HasDerivAt (fun t : ℝ ↦ β * (t : ℂ)) β w := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul β
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (β * (t : ℂ)))
          (Complex.exp (β * (w : ℂ)) * β) w :=
        (Complex.hasDerivAt_exp (β * (w : ℂ))).comp w hw
      refine (hexp.const_mul (c / β)).congr_deriv ?_
      have harg : β * (w : ℂ) = Complex.I * ((m : ℂ) - (n : ℂ)) * (w : ℂ) / (R : ℂ) := by
        simp only [β, k, Int.cast_sub]
        ring
      rw [harg]
      field_simp [hβ_ne]
    have hint : IntervalIntegrable
        (fun w : ℝ ↦ c * Complex.exp (Complex.I * ((m : ℂ) - (n : ℂ)) * (w : ℂ) / (R : ℂ)))
        volume (-Real.pi * R) (Real.pi * R) := by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    have hper : Complex.exp (β * ((Real.pi * R : ℝ) : ℂ)) =
        Complex.exp (β * ((-Real.pi * R : ℝ) : ℂ)) := by
      have hdiff : β * ((Real.pi * R : ℝ) : ℂ) =
          β * ((-Real.pi * R : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [β]
        push_cast
        field_simp [hRC]
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [F, hper, sub_self]

/-! ### Section 2: First-Order Image Expansion and Periodic `D = 4` Coulomb Lattice Sum -/

/-- First-order `\theta`-derivative at `\theta = 0` of each `(D + 1)`-dimensional periodic
Coulomb image term
`\theta \mapsto -q_e^2 ((r - \theta E / \hbar)^2 + (w - 2 \pi n R)^2)^{-(D - 2)/2}`
away from the image singularity `r^2 + (w - 2 \pi n R)^2 > 0`. -/
theorem hasDerivAt_compactifiedImageTerm_ncShift (D : ℕ) (q_e E hbar R r w : ℝ) (n : ℤ)
    (hden : 0 < r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) :
    HasDerivAt
      (fun θ : ℝ ↦ -q_e ^ 2 /
        ((r - θ * E / hbar) ^ 2 +
          (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ (((D : ℝ) - 2) / 2))
      (-q_e ^ 2 * (((D : ℝ) - 2) * r * (E / hbar) /
        (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ ((D : ℝ) / 2))) 0 := by
  let c : ℝ := (w - 2 * Real.pi * (n : ℝ) * R) ^ 2
  let p : ℝ := ((D : ℝ) - 2) / 2
  let g : ℝ → ℝ := fun θ ↦ (r - θ * E / hbar) ^ 2 + c
  have hu : HasDerivAt (fun θ : ℝ ↦ r - θ * E / hbar) (-(E / hbar)) 0 :=
    ((hasDerivAt_const (0 : ℝ) r).sub
      (((hasDerivAt_id' (0 : ℝ)).mul_const E).div_const hbar)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun θ : ℝ ↦ (r - θ * E / hbar) ^ 2) (2 * r * (-(E / hbar))) 0 :=
    (hu.pow 2).congr_deriv (by simp)
  have hg : HasDerivAt g (-(2 * r * (E / hbar))) 0 := by
    simpa only [g] using (hsq.add_const c).congr_deriv (by ring)
  have hg0 : g 0 = r ^ 2 + c := by simp [g]
  have hrpow : HasDerivAt (fun θ : ℝ ↦ g θ ^ (-p))
      ((-(2 * r * (E / hbar))) * (-p) * g 0 ^ (-p - 1)) 0 :=
    hg.rpow_const (Or.inl (hg0 ▸ hden.ne'))
  have hfn : (fun θ : ℝ ↦ (-q_e ^ 2) * g θ ^ (-p)) = fun θ : ℝ ↦ -q_e ^ 2 /
      ((r - θ * E / hbar) ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ p := by
    ext θ; rw [Real.rpow_neg (by dsimp [g, c]; positivity), div_eq_mul_inv]
  rw [← hfn]
  refine (hrpow.const_mul (-q_e ^ 2)).congr_deriv ?_
  rw [hg0, show -p - 1 = -((D : ℝ) / 2) by dsimp [p]; ring, Real.rpow_neg hden.le]
  dsimp [p, c]; ring

/-- Specialization of the `(D + 1)`-dimensional compactified Coulomb image-term expansion to
`D = 4`: value and `\theta`-derivative at `\theta = 0` for `r^2 + (w - 2 \pi n R)^2 > 0`. -/
theorem compactifiedImageTerm4_ncShift (q_e E hbar R r w : ℝ) (n : ℤ)
    (hden : 0 < r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) :
    -q_e ^ 2 / ((r - 0 * E / hbar) ^ 2 +
        (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ ((((4 : ℕ) : ℝ) - 2) / 2) =
      -q_e ^ 2 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ∧
    HasDerivAt
      (fun θ : ℝ ↦ -q_e ^ 2 /
        ((r - θ * E / hbar) ^ 2 +
          (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ ((((4 : ℕ) : ℝ) - 2) / 2))
      (-q_e ^ 2 * (2 * r * (E / hbar) /
        (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2)) 0 := by
  refine ⟨by norm_num [Real.rpow_one], ?_⟩
  refine (hasDerivAt_compactifiedImageTerm_ncShift 4 q_e E hbar R r w n hden).congr_deriv ?_
  rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num

private lemma compactifiedCoulombKernel_eq_periodic (R r w : ℝ) :
    compactifiedCoulombKernel R r w = Real.periodicCylinderKernel R r w := by
  rw [compactifiedCoulombKernel_def, Real.periodicCylinderKernel_def]

private lemma compactifiedKernelClosedForm_eq_periodic (R r w : ℝ) :
    compactifiedKernelClosedForm R r w = Real.periodicCylinderClosedForm R r w := by
  rw [compactifiedKernelClosedForm_def, Real.periodicCylinderClosedForm_def]

/-- Unconditional `ℤ`-summability of the periodic `D = 4` Coulomb lattice sum
`\sum_{n \in \mathbb{Z}} (r^2 + (w - 2 \pi n R)^2)^{-1}` for `0 < r` and `0 < R`. -/
theorem summable_compactifiedCoulombKernel {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    Summable (fun n : ℤ ↦ 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)) :=
  Real.summable_periodicCylinderKernel hr hR w

/-- Exact closed-form evaluation of the periodic `D = 4` Coulomb lattice sum:
`\sum_{n \in \mathbb{Z}} (r^2 + (w - 2 \pi n R)^2)^{-1} =
(2 R r)^{-1} \sinh(r / R) / (\cosh(r / R) - \cos(w / R))` for `0 < r` and `0 < R`. -/
theorem compactifiedCoulombKernel_eq_closedForm {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    compactifiedCoulombKernel R r w = compactifiedKernelClosedForm R r w := by
  rw [compactifiedCoulombKernel_eq_periodic, compactifiedKernelClosedForm_eq_periodic]
  exact Real.periodicCylinderKernel_eq_closedForm hr hR w

/-! ### Section 3: Radial Derivative of the Compactified Coulomb Kernel -/

/-- Radial derivative of the closed-form kernel `ρ ↦ compactifiedKernelClosedForm R ρ w` at `r`
for `0 < r` and `0 < R`: `\partial_r A(r, w) = G(r) + F(r)`. -/
theorem hasDerivAt_compactifiedKernelClosedForm_r {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    HasDerivAt (fun ρ ↦ compactifiedKernelClosedForm R ρ w)
      (compactifiedGradG R r w + compactifiedGradF R r w) r := by
  have hfn : (fun ρ ↦ compactifiedKernelClosedForm R ρ w) =
      fun ρ ↦ Real.periodicCylinderClosedForm R ρ w :=
    funext fun ρ ↦ compactifiedKernelClosedForm_eq_periodic R ρ w
  rw [hfn, compactifiedGradG_def, compactifiedGradF_def]
  exact Real.hasDerivAt_periodicCylinderClosedForm_r hr hR w

/-- Exact differentiated lattice sum identity for `0 < r` and `0 < R`:
`\sum_{n \in \mathbb{Z}} 2 r (r^2 + (w - 2 \pi n R)^2)^{-2} = -(G(r) + F(r))`. -/
theorem tsum_compactifiedCoulombKernel_sq_eq {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ∑' n : ℤ, 2 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 =
      -(compactifiedGradG R r w + compactifiedGradF R r w) := by
  rw [compactifiedGradG_def, compactifiedGradF_def]
  exact Real.tsum_two_mul_div_periodicCylinder_sq hr hR w

/-! ### Section 4: Exact Fourier Series Expansions -/

/-- Exact Fourier series expansion of the commutative compactified `D = 4` Coulomb potential
`-q_e^2 A(r, w) = \sum_{n \in \mathbb{Z}} a_n(r) e^{i n w / R}` for `0 < r` and `0 < R`. -/
theorem compactifiedKernelClosedForm_eq_fourier (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (w : ℝ) :
    ((-q_e ^ 2 : ℝ) : ℂ) * (compactifiedKernelClosedForm R r w : ℂ) =
      ∑' n : ℤ, (coulombFourierA q_e R r n : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  have hx : 0 < r / R := div_pos hr hR
  have htsum := (Real.hasSum_exp_neg_abs_mul_cexp hx (w / R)).tsum_eq
  have hpref : ((-q_e ^ 2 : ℝ) : ℂ) * (compactifiedKernelClosedForm R r w : ℂ) =
      ((-(q_e ^ 2 / (2 * r * R)) : ℝ) : ℂ) *
        ((Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)) : ℝ) : ℂ) := by
    simp only [compactifiedKernelClosedForm_def]
    push_cast
    ring
  rw [hpref, ← htsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [coulombFourierA_def]
  have hexp1 : -((|n| : ℝ) * (r / R)) = -((|n| : ℝ) * r / R) := by ring
  have hexp2 : Complex.I * (n : ℂ) * ((w / R : ℝ) : ℂ) =
      Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ) := by
    push_cast
    ring
  rw [hexp1, hexp2, ← mul_assoc, ← Complex.ofReal_mul]

private lemma summable_one_add_abs_mul_exp_neg_abs {α β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℤ ↦ (1 + α * (|n| : ℝ)) * Real.exp (-β * (|n| : ℝ))) := by
  let p : ℝ := Real.exp (-β)
  have hp_nonneg : 0 ≤ p := Real.exp_nonneg _
  have hp_lt : p < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
  have hgeom0 : Summable (fun n : ℕ ↦ p ^ n) := summable_geometric_of_lt_one hp_nonneg hp_lt
  have hgeom1 : Summable (fun n : ℕ ↦ (n : ℝ) * p ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hp_nonneg] using hp_lt)
  have hnat : Summable (fun n : ℕ ↦ (1 + α * ((n : ℤ) : ℝ)) * Real.exp (-β * ((n : ℤ) : ℝ))) := by
    have heq : (fun n : ℕ ↦ (1 + α * ((n : ℤ) : ℝ)) * Real.exp (-β * ((n : ℤ) : ℝ))) =
        fun n : ℕ ↦ p ^ n + α * ((n : ℝ) * p ^ n) := by
      ext n
      simp only [Int.cast_natCast, p, ← Real.exp_nat_mul]
      have : -β * (n : ℝ) = (n : ℝ) * -β := by ring
      rw [this]
      ring
    rw [heq]
    exact hgeom0.add (hgeom1.mul_left α)
  have hneg : Summable (fun n : ℕ ↦
      (1 + α * ((|(n : ℤ)| : ℝ))) * Real.exp (-β * ((|(n : ℤ)| : ℝ)))) := by
    simpa [Int.cast_natCast] using hnat
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa [Int.cast_natCast] using hnat
  · simpa [abs_neg] using hneg

/-- Exact Fourier series expansion of the first-order noncommutative compactified `D = 4`
Coulomb potential `-q_e^2 (-\partial_r A(r, w)) = \sum_{n \in \mathbb{Z}} b_n(r) e^{i n w / R}`
for `0 < r` and `0 < R`. -/
theorem compactifiedCoulombFirstOrder_eq_fourier (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (w : ℝ) :
    ((-q_e ^ 2 : ℝ) : ℂ) * (-(compactifiedGradG R r w + compactifiedGradF R r w) : ℂ) =
      ∑' n : ℤ, (coulombFourierB q_e R r n : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  let a : ℝ := r / 2
  let b : ℝ := 2 * r
  have ha : 0 < a := by dsimp [a]; positivity
  have hr_mem : r ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let g : ℤ → ℝ → ℂ := fun n ρ ↦
    (coulombFourierA q_e R ρ n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))
  let g' : ℤ → ℝ → ℂ := fun n ρ ↦
    ((-coulombFourierB q_e R ρ n : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))
  let C : ℝ := q_e ^ 2 / (2 * R * a ^ 2)
  let u : ℤ → ℝ := fun n ↦ C * ((1 + (2 * r / R) * (|n| : ℝ)) * Real.exp (-(a / R) * (|n| : ℝ)))
  have hu_sum : Summable u :=
    (summable_one_add_abs_mul_exp_neg_abs (div_pos ha hR)).mul_left C
  have hg_deriv : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, HasDerivAt (g n) (g' n ρ) ρ := by
    intro n ρ hρ
    have hρ_pos : 0 < ρ := lt_trans ha hρ.1
    have h1 : HasDerivAt (fun t : ℝ ↦ -(q_e ^ 2 / (2 * t * R))) (q_e ^ 2 / (2 * R * ρ ^ 2)) ρ := by
      have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(ρ ^ 2)⁻¹) ρ := hasDerivAt_inv hρ_pos.ne'
      have hfn : (fun t : ℝ ↦ -(q_e ^ 2 / (2 * t * R))) =
          fun t : ℝ ↦ (-(q_e ^ 2 / (2 * R))) * t⁻¹ := by
        ext t; ring
      rw [hfn]
      refine (hinv.const_mul (-(q_e ^ 2 / (2 * R)))).congr_deriv ?_
      field_simp [hρ_pos.ne', hR.ne']
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ -((|n| : ℝ) * t / R)) (-((|n| : ℝ) / R)) ρ := by
      have h1' : HasDerivAt (fun t : ℝ ↦ (|n| : ℝ) * t / R) ((|n| : ℝ) / R) ρ := by
        simpa only [id_eq, mul_one, div_eq_mul_inv] using
          ((hasDerivAt_id ρ).const_mul (|n| : ℝ)).div_const R
      simpa only [Pi.neg_def] using h1'.neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-((|n| : ℝ) * t / R)))
        (Real.exp (-((|n| : ℝ) * ρ / R)) * (-((|n| : ℝ) / R))) ρ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp ρ hexp_arg
    have hA_deriv : HasDerivAt (fun t : ℝ ↦ coulombFourierA q_e R t n)
        (-coulombFourierB q_e R ρ n) ρ := by
      have hfn : (fun t : ℝ ↦ -(q_e ^ 2 / (2 * t * R)) * Real.exp (-((|n| : ℝ) * t / R))) =
          fun t ↦ coulombFourierA q_e R t n := rfl
      rw [← hfn]
      refine (h1.mul h2).congr_deriv ?_
      simp only [coulombFourierB_def]
      field_simp [hR.ne', hρ_pos.ne']
    simpa [g, g'] using (hA_deriv.ofReal_comp).mul_const
      (Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)))
  have hg'_bound : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, ‖g' n ρ‖ ≤ u n := by
    intro n ρ hρ
    have hρ_pos : 0 < ρ := lt_trans ha hρ.1
    have hphase : ‖Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))‖ = 1 := by
      have harg : Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ) =
          Complex.I * (((n : ℝ) * w / R : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    simp only [coulombFourierB_def, u, C]
    have habs : |-(q_e ^ 2 / (2 * R * ρ ^ 2)) * (1 + (|n| : ℝ) * ρ / R) *
        Real.exp (-((|n| : ℝ) * ρ / R))| =
        (q_e ^ 2 / (2 * R * ρ ^ 2)) * (1 + (|n| : ℝ) * ρ / R) *
          Real.exp (-((|n| : ℝ) * ρ / R)) := by
      rw [abs_of_nonpos]
      · ring
      · have h1 : 0 ≤ q_e ^ 2 / (2 * R * ρ ^ 2) := by positivity
        have h2 : 0 ≤ 1 + (|n| : ℝ) * ρ / R := by positivity
        have h3 : 0 ≤ Real.exp (-((|n| : ℝ) * ρ / R)) := Real.exp_nonneg _
        have h12 : 0 ≤ (q_e ^ 2 / (2 * R * ρ ^ 2)) * (1 + (|n| : ℝ) * ρ / R) := mul_nonneg h1 h2
        have h123 := mul_nonneg h12 h3
        linarith
    rw [habs]
    have hpref_le : q_e ^ 2 / (2 * R * ρ ^ 2) ≤ q_e ^ 2 / (2 * R * a ^ 2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg q_e) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hρ.1.le 2) (by positivity)
    have hlin_le : 1 + (|n| : ℝ) * ρ / R ≤ 1 + (2 * r / R) * (|n| : ℝ) := by
      have : (|n| : ℝ) * ρ / R ≤ (2 * r / R) * (|n| : ℝ) := by
        have hρ_le : ρ ≤ 2 * r := hρ.2.le
        have h1 : (|n| : ℝ) * ρ ≤ (|n| : ℝ) * (2 * r) :=
          mul_le_mul_of_nonneg_left hρ_le (abs_nonneg _)
        calc
          (|n| : ℝ) * ρ / R ≤ (|n| : ℝ) * (2 * r) / R :=
            div_le_div_of_nonneg_right h1 hR.le
          _ = (2 * r / R) * (|n| : ℝ) := by ring
      linarith
    have hexp_le : Real.exp (-((|n| : ℝ) * ρ / R)) ≤ Real.exp (-(a / R) * (|n| : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hρ_ge : a ≤ ρ := hρ.1.le
      have h1 : a * (|n| : ℝ) ≤ ρ * (|n| : ℝ) :=
        mul_le_mul_of_nonneg_right hρ_ge (abs_nonneg _)
      have h2 : (a / R) * (|n| : ℝ) ≤ (|n| : ℝ) * ρ / R := by
        calc
          (a / R) * (|n| : ℝ) = (a * (|n| : ℝ)) / R := by ring
          _ ≤ (ρ * (|n| : ℝ)) / R := div_le_div_of_nonneg_right h1 hR.le
          _ = (|n| : ℝ) * ρ / R := by ring
      linarith
    have hprod1 : (q_e ^ 2 / (2 * R * ρ ^ 2)) * (1 + (|n| : ℝ) * ρ / R) ≤
        (q_e ^ 2 / (2 * R * a ^ 2)) * (1 + (2 * r / R) * (|n| : ℝ)) :=
      mul_le_mul hpref_le hlin_le (by positivity) (by positivity)
    calc
      (q_e ^ 2 / (2 * R * ρ ^ 2)) * (1 + (|n| : ℝ) * ρ / R) * Real.exp (-((|n| : ℝ) * ρ / R))
        ≤ (q_e ^ 2 / (2 * R * a ^ 2)) * (1 + (2 * r / R) * (|n| : ℝ)) *
            Real.exp (-(a / R) * (|n| : ℝ)) :=
          mul_le_mul hprod1 hexp_le (Real.exp_nonneg _) (by positivity)
      _ = (q_e ^ 2 / (2 * R * a ^ 2)) *
            ((1 + (2 * r / R) * (|n| : ℝ)) * Real.exp (-(a / R) * (|n| : ℝ))) := by ring
  have hg_sum_r : Summable (fun n : ℤ ↦ g n r) := by
    have hphase_sum : Summable (fun n : ℤ ↦
        ((Real.exp (-((|n| : ℝ) * (r / R))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * ((w / R : ℝ) : ℂ))) :=
      (Real.hasSum_exp_neg_abs_mul_cexp (div_pos hr hR) (w / R)).summable
    refine (hphase_sum.mul_left ((-(q_e ^ 2 / (2 * r * R)) : ℝ) : ℂ)).congr fun n ↦ ?_
    simp only [g, coulombFourierA_def]
    have hexp1 : -((|n| : ℝ) * (r / R)) = -((|n| : ℝ) * r / R) := by ring
    have hexp2 : Complex.I * (n : ℂ) * ((w / R : ℝ) : ℂ) =
        Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ) := by
      push_cast; ring
    rw [hexp1, hexp2, ← mul_assoc, ← Complex.ofReal_mul]
  have hd_tsum : HasDerivAt (fun ρ ↦ ∑' n : ℤ, g n ρ) (∑' n : ℤ, g' n r) r :=
    hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound hr_mem hg_sum_r hr_mem
  have hev : (fun ρ ↦ ∑' n : ℤ, g n ρ) =ᶠ[𝓝 r]
      (fun ρ ↦ ((-q_e ^ 2 : ℝ) : ℂ) * (compactifiedKernelClosedForm R ρ w : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact (compactifiedKernelClosedForm_eq_fourier q_e hρ hR w).symm
  have hd_closed : HasDerivAt
      (fun ρ ↦ ((-q_e ^ 2 : ℝ) : ℂ) * (compactifiedKernelClosedForm R ρ w : ℂ))
      (((-q_e ^ 2 : ℝ) : ℂ) * ((compactifiedGradG R r w + compactifiedGradF R r w : ℝ) : ℂ)) r :=
    ((hasDerivAt_compactifiedKernelClosedForm_r hr hR w).ofReal_comp).const_mul ((-q_e ^ 2 : ℝ) : ℂ)
  have heq := (hd_tsum.congr_of_eventuallyEq hev.symm).unique hd_closed
  have hneg := congrArg Neg.neg heq
  calc
    ((-q_e ^ 2 : ℝ) : ℂ) * (-(compactifiedGradG R r w + compactifiedGradF R r w) : ℂ)
      = -(((-q_e ^ 2 : ℝ) : ℂ) *
          ((compactifiedGradG R r w + compactifiedGradF R r w : ℝ) : ℂ)) := by
          push_cast; ring
    _ = -(∑' n : ℤ, g' n r) := hneg.symm
    _ = ∑' n : ℤ, (coulombFourierB q_e R r n : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
          rw [← tsum_neg]
          refine tsum_congr fun n ↦ ?_
          simp only [g']
          push_cast
          ring

private lemma circle_average_fourier_series {R : ℝ} (hR : 0 < R) {c : ℤ → ℝ}
    (hc : Summable (fun n : ℤ ↦ |c n|)) {f : ℝ → ℝ}
    (hf : ∀ w : ℝ, (f w : ℂ) =
      ∑' n : ℤ, (c n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) :
    (1 / (2 * Real.pi * R)) * (∫ w in (-Real.pi * R)..(Real.pi * R), f w) = c 0 := by
  let F : ℤ → ℝ → ℂ := fun n w ↦
    (c n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))
  have hnorm : ∀ n : ℤ, ∀ w : ℝ, ‖F n w‖ = |c n| := fun n w ↦ by
    have harg : Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ) =
        Complex.I * (((n : ℝ) * w / R : ℝ) : ℂ) := by push_cast; ring
    simp only [F, harg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hint_sum : HasSum
      (fun n : ℤ ↦ ∫ w in (-Real.pi * R)..(Real.pi * R), F n w)
      (∫ w in (-Real.pi * R)..(Real.pi * R), ((f w : ℝ) : ℂ)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ |c n|) (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun n ↦ Filter.Eventually.of_forall fun w _ ↦ (hnorm n w).le)
      (Filter.Eventually.of_forall fun _ _ ↦ hc) intervalIntegrable_const
      (Filter.Eventually.of_forall fun w _ ↦ by
        rw [hf w]; exact (Summable.of_norm (hc.congr fun n ↦ (hnorm n w).symm)).hasSum)
  have hscaled := hint_sum.mul_left ((1 / (2 * Real.pi * R) : ℝ) : ℂ)
  have hterm : ∀ n : ℤ,
      ((1 / (2 * Real.pi * R) : ℝ) : ℂ) * (∫ w in (-Real.pi * R)..(Real.pi * R), F n w) =
        if n = 0 then (c 0 : ℂ) else 0 := fun n ↦ by
    have hpt : ∀ w : ℝ, ((1 / (2 * Real.pi * R) : ℝ) : ℂ) * F n w =
        (c n : ℂ) * (starRingEnd ℂ (circleMode R 0 w) * circleMode R n w) := fun w ↦ by
      rw [star_circleMode_mul_circleMode hR 0 n w]; simp only [F, Int.cast_zero, sub_zero]; ring
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_conj_circleMode_mul hR 0 n]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  simp_rw [hterm] at hscaled
  have heqC := hscaled.unique (hasSum_ite_eq 0 (c 0 : ℂ))
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul] at heqC
  exact Complex.ofReal_injective heqC

/-- Explicit evaluation of the `n = 0` commutative Fourier coefficient
`a_0(r) = -q_e^2 / (2 r R)`. -/
theorem coulombFourierA_zero (q_e R r : ℝ) :
    coulombFourierA q_e R r 0 = -(q_e ^ 2 / (2 * r * R)) := by
  simp [coulombFourierA_def]

/-- Explicit evaluation of the `n = 0` first-order noncommutative Fourier coefficient
`b_0(r) = -q_e^2 / (2 R r^2)`. -/
theorem coulombFourierB_zero (q_e R r : ℝ) :
    coulombFourierB q_e R r 0 = -(q_e ^ 2 / (2 * R * r ^ 2)) := by
  simp [coulombFourierB_def]

/-- Circle-average extraction of the `n = 0` Fourier coefficients `a_0(r)` and `b_0(r)` of the
commutative and first-order noncommutative compactified `D = 4` Coulomb potentials on
`[-\pi R, \pi R]` for `0 < r` and `0 < R`. -/
theorem integral_compactifiedCoulomb_zeroMode (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (1 / (2 * Real.pi * R)) *
        (∫ w in (-Real.pi * R)..(Real.pi * R),
          (-q_e ^ 2) * compactifiedKernelClosedForm R r w) =
      coulombFourierA q_e R r 0 ∧
    (1 / (2 * Real.pi * R)) *
        (∫ w in (-Real.pi * R)..(Real.pi * R),
          (-q_e ^ 2) * (-(compactifiedGradG R r w + compactifiedGradF R r w))) =
      coulombFourierB q_e R r 0 := by
  constructor
  · have hc : Summable (fun n : ℤ ↦ |coulombFourierA q_e R r n|) := by
      refine ((summable_one_add_abs_mul_exp_neg_abs (α := 0) (div_pos hr hR)).mul_left
        (q_e ^ 2 / (2 * r * R))).congr fun n ↦ ?_
      have hpos : 0 ≤ (q_e ^ 2 / (2 * r * R)) * Real.exp (-((|n| : ℝ) * r / R)) := by positivity
      rw [coulombFourierA_def, eq_comm, abs_of_nonpos (by linarith),
        show -(r / R) * (|n| : ℝ) = -((|n| : ℝ) * r / R) by ring]
      ring
    refine circle_average_fourier_series hR hc fun w ↦ ?_
    simpa only [Complex.ofReal_mul] using compactifiedKernelClosedForm_eq_fourier q_e hr hR w
  · have hc : Summable (fun n : ℤ ↦ |coulombFourierB q_e R r n|) := by
      refine ((summable_one_add_abs_mul_exp_neg_abs (α := r / R) (div_pos hr hR)).mul_left
        (q_e ^ 2 / (2 * R * r ^ 2))).congr fun n ↦ ?_
      have hpos : 0 ≤ (q_e ^ 2 / (2 * R * r ^ 2)) * (1 + (|n| : ℝ) * r / R) *
          Real.exp (-((|n| : ℝ) * r / R)) := by positivity
      rw [coulombFourierB_def, eq_comm, abs_of_nonpos (by linarith),
        show -(r / R) * (|n| : ℝ) = -((|n| : ℝ) * r / R) by ring]
      ring
    refine circle_average_fourier_series hR hc fun w ↦ ?_
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add] using
      compactifiedCoulombFirstOrder_eq_fourier q_e hr hR w

/-! ### Section 5: Yukawa Lattice Sum Comparison and Zero-Screening Reduction -/

/-- Normalized Coulomb lattice sum identity for `0 < b` and `a : ℝ`:
`\sum_{n \in \mathbb{Z}} ((a - n)^2 + b^2)^{-1} =
(\pi / b) \sinh(2 \pi b) / (\cosh(2 \pi b) - \cos(2 \pi a))`. -/
theorem coulombNormalizedLatticeSum_eq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∑' n : ℤ, 1 / ((a - (n : ℝ)) ^ 2 + b ^ 2) =
      (Real.pi / b) *
        (Real.sinh (2 * Real.pi * b) /
          (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) := by
  let R : ℝ := 1 / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  have hspec := compactifiedCoulombKernel_eq_closedForm hb hR a
  have hlhs : compactifiedCoulombKernel R b a = ∑' n : ℤ, 1 / ((a - (n : ℝ)) ^ 2 + b ^ 2) := by
    simp only [compactifiedCoulombKernel_def]
    refine tsum_congr fun n ↦ ?_
    have h2piR : 2 * Real.pi * (n : ℝ) * R = (n : ℝ) := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    rw [h2piR, add_comm]
  have hrhs : compactifiedKernelClosedForm R b a =
      (Real.pi / b) *
        (Real.sinh (2 * Real.pi * b) /
          (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) := by
    simp only [compactifiedKernelClosedForm_def]
    have h1 : 1 / (2 * R * b) = Real.pi / b := by
      dsimp [R]
      field_simp [Real.pi_ne_zero, hb.ne']
    have h2 : b / R = 2 * Real.pi * b := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    have h3 : a / R = 2 * Real.pi * a := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    rw [h1, h2, h3]
  rw [← hlhs, ← hrhs, hspec]

/-- Strict upper bound on the periodic Yukawa lattice sum for positive screening parameter
`0 < c` and `0 < b`: every `n \in \mathbb{Z}` term is strictly smaller than the corresponding
unscreened (`c = 0`) Coulomb term. -/
theorem yukawaLatticeSum_lt_coulomb {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (a : ℝ) :
    ∑' n : ℤ, Real.exp (-c * Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2)) /
        ((a - (n : ℝ)) ^ 2 + b ^ 2) <
      (Real.pi / b) *
        (Real.sinh (2 * Real.pi * b) /
          (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) := by
  let R : ℝ := 1 / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  let f : ℤ → ℝ := fun n ↦
    Real.exp (-c * Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2)) / ((a - (n : ℝ)) ^ 2 + b ^ 2)
  let g : ℤ → ℝ := fun n ↦ 1 / ((a - (n : ℝ)) ^ 2 + b ^ 2)
  have hg_sum : Summable g := by
    refine (summable_compactifiedCoulombKernel hb hR a).congr fun n ↦ ?_
    dsimp [g]
    have h2piR : 2 * Real.pi * (n : ℝ) * R = (n : ℝ) := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    rw [h2piR, add_comm]
  have hf_lt_g : ∀ n : ℤ, f n < g n := by
    intro n
    dsimp [f, g]
    have hden_pos : 0 < (a - (n : ℝ)) ^ 2 + b ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hden_pos
    have hexp_lt : Real.exp (-c * Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_lt_div_of_pos_right hexp_lt hden_pos
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp [f]; positivity) (fun n ↦ (hf_lt_g n).le) hg_sum
  calc
    ∑' n : ℤ, f n < ∑' n : ℤ, g n :=
      hf_sum.tsum_lt_tsum (fun n ↦ (hf_lt_g n).le) (hf_lt_g 0) hg_sum
    _ = (Real.pi / b) *
          (Real.sinh (2 * Real.pi * b) /
            (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) :=
      coulombNormalizedLatticeSum_eq hb a

/-- Zero-screening (`\eta = 0`) reduction of the periodic Yukawa lattice sum to the closed-form
compactified Coulomb kernel for `0 < r` and `0 < R`. -/
theorem yukawaLatticeSum_zero_eq_closedForm {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ∑' n : ℤ,
      Real.exp (-0 * Real.sqrt (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)) /
        (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) =
      compactifiedKernelClosedForm R r w := by
  simp only [neg_zero, zero_mul, Real.exp_zero]
  exact compactifiedCoulombKernel_eq_closedForm hr hR w

/-- Closed-form and exact Fourier series identities for the zero-screening (`\eta = 0`)
compactified `D = 4` noncommutative Yukawa potential for arbitrary coupling `V₀ : ℝ`, `0 < r`,
and `0 < R`. -/
theorem yukawaZeroScreening_eq_fourier (V₀ : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ((-V₀ : ℝ) : ℂ) * (compactifiedKernelClosedForm R r w : ℂ) =
      ∑' n : ℤ,
        ((-(V₀ / (2 * r * R)) * Real.exp (-((|n| : ℝ) * r / R)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) ∧
    ((V₀ : ℝ) : ℂ) * ((compactifiedGradG R r w + compactifiedGradF R r w : ℝ) : ℂ) =
      ∑' n : ℤ,
        ((-V₀ * (1 / (2 * R * r ^ 2) + (|n| : ℝ) / (2 * R ^ 2 * r)) *
          Real.exp (-((|n| : ℝ) * r / R)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  constructor
  · have h1 := congrArg ((V₀ : ℂ) * ·) (compactifiedKernelClosedForm_eq_fourier 1 hr hR w)
    rw [← tsum_mul_left] at h1
    refine (by push_cast; ring : ((-V₀ : ℝ) : ℂ) * (compactifiedKernelClosedForm R r w : ℂ) =
      (V₀ : ℂ) * (((-1 ^ 2 : ℝ) : ℂ) * (compactifiedKernelClosedForm R r w : ℂ))).trans
      (h1.trans (tsum_congr fun n ↦ ?_))
    have hcoeff : V₀ * coulombFourierA 1 R r n =
        -(V₀ / (2 * r * R)) * Real.exp (-((|n| : ℝ) * r / R)) := by
      simp only [coulombFourierA_def]; ring
    rw [← mul_assoc, ← Complex.ofReal_mul, hcoeff]
  · have h2 := congrArg ((V₀ : ℂ) * ·) (compactifiedCoulombFirstOrder_eq_fourier 1 hr hR w)
    rw [← tsum_mul_left] at h2
    refine (by push_cast; ring :
      ((V₀ : ℝ) : ℂ) * ((compactifiedGradG R r w + compactifiedGradF R r w : ℝ) : ℂ) =
      (V₀ : ℂ) * (((-1 ^ 2 : ℝ) : ℂ) *
        (-(compactifiedGradG R r w + compactifiedGradF R r w) : ℂ))).trans
      (h2.trans (tsum_congr fun n ↦ ?_))
    have hcoeff : V₀ * coulombFourierB 1 R r n =
        -V₀ * (1 / (2 * R * r ^ 2) + (|n| : ℝ) / (2 * R ^ 2 * r)) *
          Real.exp (-((|n| : ℝ) * r / R)) := by
      simp only [coulombFourierB_def]; field_simp [hr.ne', hR.ne']
    rw [← mul_assoc, ← Complex.ofReal_mul, hcoeff]

end Papers.arxiv_1602_04610
