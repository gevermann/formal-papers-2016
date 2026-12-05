module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Nazarenko, Yu. A. Kulinich,
   "Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two", arXiv:1608.05340,
   https://arxiv.org/abs/1608.05340. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.IsoperimetricOrbits
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Global Canonical Position `Q(x, T)`, `dA_WP/dP`, and Scalar Action--Angle `(J, Φ)`

Formalization of §3.3 (analytic and elliptic-integral part) of Nazarenko & Kulinich
(`arXiv:1608.05340`), under standard Lean axioms. The off-axis smooth manifold and symplectic
two-form identities live in `Papers.arxiv_1608_05340.CanonicalSymplectic`.

## Main declarations

* Elliptic coordinates & `Q(x, T)`: `ellipticKMod`, `ellipticNu1`, `ellipticNu2`, `ellipticAmp`,
  `QVar`, `QPlus`, `orbitXTrig`, `QVarTrig`, `QPlus_eq_complete`, `QPlus_pos`,
  `strictMonoOn_QVar`, `hasDerivAt_QVar_x`.
* Explicit WP-area derivative: `arsinhArg`, `areaWPTrigIntegrand`, `areaWP_eq_trig`,
  `contDiffOn_areaWP`, `hasDerivAt_areaWPIntegrand_P`, `hasDerivAt_areaWP` (`dA_WP/dP = 2 Q_+(T)`),
  `strictMonoOn_areaWP`.
* Scalar action--angle variables: `actionJ`, `actionJNorm`, `anglePhi`, `hasDerivAt_actionJ`,
  `strictMonoOn_actionJ`, `anglePhi_mem_Icc`.

## Source correspondence

* `RieSurfKin.tex:396-463` (eqs. (22)–(23), (25)–(26), (28)).

## Formalization notes

See `Papers.arxiv_1608_05340.CanonicalSymplectic` for Note 3 (`RieSurfKin.tex:438-439`).
-/

public section

noncomputable section

open Real Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1608_05340

/-! ### 1. Elliptic Modulus, Characteristics, and `Q(x, T)` -/

section EllipticQ

/-- Elliptic modulus `k(T) = √((x_+(T) - x_-(T)) / (T² - x_-(T)))`
(`RieSurfKin.tex`, eq. (23)). -/
def ellipticKMod (T : ℝ) : ℝ := Real.sqrt ((xPlus T - xMinus T) / (T ^ 2 - xMinus T))
/-- Elliptic characteristic `ν₁(T) = (x_+(T) - x_-(T)) / (1 - x_-(T))`
(`RieSurfKin.tex`, eq. (23)). -/
def ellipticNu1 (T : ℝ) : ℝ := (xPlus T - xMinus T) / (1 - xMinus T)
/-- Elliptic characteristic `ν₂(T) = 2 (x_+(T) - x_-(T)) / (T² - 2 x_-(T) + 1)`
(`RieSurfKin.tex`, eq. (23)). -/
def ellipticNu2 (T : ℝ) : ℝ := 2 * (xPlus T - xMinus T) / (T ^ 2 - 2 * xMinus T + 1)
/-- Amplitude `arcsin √((x - x_-(T)) / (x_+(T) - x_-(T)))` (`RieSurfKin.tex`, eq. (23)). -/
def ellipticAmp (x T : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt ((x - xMinus T) / (xPlus T - xMinus T)))
/-- Canonical position coordinate `Q(x, T)` (`RieSurfKin.tex`, eq. (22)). -/
def QVar (x T : ℝ) : ℝ :=
  (Real.sqrt 2 / 4) * ((1 - T ^ 2) / Real.sqrt (T ^ 2 - xMinus T)) *
    (TauCeti.Real.legendreF (ellipticAmp x T) (ellipticKMod T) / (1 - T ^ 2) -
      TauCeti.Real.legendrePi (ellipticAmp x T) (ellipticKMod T) (ellipticNu1 T) /
        (1 - xMinus T) +
      TauCeti.Real.legendrePi (ellipticAmp x T) (ellipticKMod T) (ellipticNu2 T) /
        (T ^ 2 - 2 * xMinus T + 1))
/-- Maximum value `Q(x_+(T), T)` along an isoperimetric orbit (`RieSurfKin.tex`, eq. (25)). -/
def QPlus (T : ℝ) : ℝ := QVar (xPlus T) T
/-- Trigonometric orbit radial-squared coordinate `x_-(T) + (x_+(T) - x_-(T)) sin² θ`. -/
def orbitXTrig (θ T : ℝ) : ℝ := xMinus T + (xPlus T - xMinus T) * Real.sin θ ^ 2
/-- Trigonometric form of `Q(x, T)` in the elliptic angle `θ ∈ [0, π / 2]`. -/
def QVarTrig (θ T : ℝ) : ℝ :=
  (Real.sqrt 2 / 4) * ((1 - T ^ 2) / Real.sqrt (T ^ 2 - xMinus T)) *
    (TauCeti.Real.legendreF θ (ellipticKMod T) / (1 - T ^ 2) -
      TauCeti.Real.legendrePi θ (ellipticKMod T) (ellipticNu1 T) / (1 - xMinus T) +
      TauCeti.Real.legendrePi θ (ellipticKMod T) (ellipticNu2 T) / (T ^ 2 - 2 * xMinus T + 1))

theorem ellipticKMod_def (T : ℝ) :
    ellipticKMod T = Real.sqrt ((xPlus T - xMinus T) / (T ^ 2 - xMinus T)) := by rfl
theorem ellipticNu1_def (T : ℝ) :
    ellipticNu1 T = (xPlus T - xMinus T) / (1 - xMinus T) := by rfl
theorem ellipticNu2_def (T : ℝ) :
    ellipticNu2 T = 2 * (xPlus T - xMinus T) / (T ^ 2 - 2 * xMinus T + 1) := by rfl
theorem ellipticAmp_def (x T : ℝ) :
    ellipticAmp x T = Real.arcsin (Real.sqrt ((x - xMinus T) / (xPlus T - xMinus T))) := by rfl
theorem QVar_def (x T : ℝ) :
    QVar x T = (Real.sqrt 2 / 4) * ((1 - T ^ 2) / Real.sqrt (T ^ 2 - xMinus T)) *
      (TauCeti.Real.legendreF (ellipticAmp x T) (ellipticKMod T) / (1 - T ^ 2) -
        TauCeti.Real.legendrePi (ellipticAmp x T) (ellipticKMod T) (ellipticNu1 T) /
          (1 - xMinus T) +
        TauCeti.Real.legendrePi (ellipticAmp x T) (ellipticKMod T) (ellipticNu2 T) /
          (T ^ 2 - 2 * xMinus T + 1)) := by rfl
theorem QPlus_def (T : ℝ) : QPlus T = QVar (xPlus T) T := by rfl
theorem orbitXTrig_def (θ T : ℝ) :
    orbitXTrig θ T = xMinus T + (xPlus T - xMinus T) * Real.sin θ ^ 2 := by rfl
theorem QVarTrig_def (θ T : ℝ) :
    QVarTrig θ T = (Real.sqrt 2 / 4) * ((1 - T ^ 2) / Real.sqrt (T ^ 2 - xMinus T)) *
      (TauCeti.Real.legendreF θ (ellipticKMod T) / (1 - T ^ 2) -
        TauCeti.Real.legendrePi θ (ellipticKMod T) (ellipticNu1 T) / (1 - xMinus T) +
        TauCeti.Real.legendrePi θ (ellipticKMod T) (ellipticNu2 T) /
          (T ^ 2 - 2 * xMinus T + 1)) := by rfl

theorem sq_sub_xMinus_pos {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : 0 < T ^ 2 - xMinus T := by
  linarith [xMinus_le_xPlus T, xPlus_lt_sq hT0 hT1]
theorem one_sub_xMinus_pos {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : 0 < 1 - xMinus T := by
  linarith [xMinus_le_xPlus T, xPlus_lt_one hT0 hT1]
theorem sq_sub_two_xMinus_add_one_pos {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    0 < T ^ 2 - 2 * xMinus T + 1 := by
  linarith [sq_sub_xMinus_pos hT0 hT1, one_sub_xMinus_pos hT0 hT1]
theorem ellipticKMod_sq_eq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    ellipticKMod T ^ 2 = (xPlus T - xMinus T) / (T ^ 2 - xMinus T) :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (xMinus_le_xPlus T)) (sq_sub_xMinus_pos hT0 hT1).le)
theorem ellipticKMod_sq_pos {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) : 0 < ellipticKMod T ^ 2 := by
  rw [ellipticKMod_sq_eq hT0.le hT1]
  exact div_pos (sub_pos.mpr (xMinus_lt_xPlus hT0)) (sq_sub_xMinus_pos hT0.le hT1)
theorem ellipticKMod_sq_lt_one {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    ellipticKMod T ^ 2 < 1 := by
  rw [ellipticKMod_sq_eq hT0 hT1, div_lt_one (sq_sub_xMinus_pos hT0 hT1)]
  linarith [xPlus_lt_sq hT0 hT1]
theorem ellipticNu1_pos {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) : 0 < ellipticNu1 T :=
  div_pos (sub_pos.mpr (xMinus_lt_xPlus hT0)) (one_sub_xMinus_pos hT0.le hT1)
theorem ellipticNu1_lt_one {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : ellipticNu1 T < 1 := by
  rw [ellipticNu1_def, div_lt_one (one_sub_xMinus_pos hT0 hT1)]; linarith [xPlus_lt_one hT0 hT1]
theorem ellipticNu2_pos {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) : 0 < ellipticNu2 T :=
  div_pos (mul_pos two_pos (sub_pos.mpr (xMinus_lt_xPlus hT0)))
    (sq_sub_two_xMinus_add_one_pos hT0.le hT1)
theorem ellipticNu2_lt_one {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : ellipticNu2 T < 1 := by
  rw [ellipticNu2_def, div_lt_one (sq_sub_two_xMinus_add_one_pos hT0 hT1)]
  linarith [xPlus_lt_sq hT0 hT1, xPlus_lt_one hT0 hT1]

@[simp] theorem orbitXTrig_zero (T : ℝ) : orbitXTrig 0 T = xMinus T := by simp [orbitXTrig_def]
@[simp] theorem orbitXTrig_pi_div_two (T : ℝ) : orbitXTrig (Real.pi / 2) T = xPlus T := by
  simp [orbitXTrig_def]
@[simp] theorem QVarTrig_zero (T : ℝ) : QVarTrig 0 T = 0 := by simp [QVarTrig_def]
@[simp] theorem QVar_xMinus (T : ℝ) : QVar (xMinus T) T = 0 := by simp [QVar_def, ellipticAmp_def]

theorem orbitXTrig_mem_Icc {T : ℝ} (θ : ℝ) : orbitXTrig θ T ∈ Set.Icc (xMinus T) (xPlus T) := by
  rw [orbitXTrig_def]; have hle := sub_nonneg.mpr (xMinus_le_xPlus T)
  exact ⟨by nlinarith [sq_nonneg (Real.sin θ)], by nlinarith [Real.sin_sq_le_one θ]⟩

theorem orbitXTrig_mem_Ioo {T θ : ℝ} (hT0 : TReg < T) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    orbitXTrig θ T ∈ Set.Ioo (xMinus T) (xPlus T) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs_lt : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hc]
  have hd := sub_pos.mpr (xMinus_lt_xPlus hT0); rw [orbitXTrig_def]
  exact ⟨by nlinarith [sq_pos_of_pos hs], by nlinarith⟩

private lemma orbit_bounds {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) :
    0 < T ∧ 0 < 1 - T ^ 2 ∧ 0 < 2 * x - 1 ∧ 0 < x ∧
      0 < 1 - x ∧ 0 < T ^ 2 - x ∧ 0 < T ^ 2 - 2 * x + 1 := by
  have hT_pos := lt_of_lt_of_le TReg_pos hT0
  have h2x1 : 0 < 2 * x - 1 := by linarith [half_lt_xMinus hT0 hT1, hx.1]
  have h1x : 0 < 1 - x := by linarith [hx.2, xPlus_lt_one hT0 hT1]
  have hTx : 0 < T ^ 2 - x := by linarith [hx.2, xPlus_lt_sq hT0 hT1]
  exact ⟨hT_pos, by nlinarith, h2x1, by linarith, h1x, hTx, by linarith⟩

theorem ellipticAmp_orbitXTrig {T θ : ℝ} (hT0 : TReg < T) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    ellipticAmp (orbitXTrig θ T) T = θ := by
  have hd := (sub_pos.mpr (xMinus_lt_xPlus hT0)).ne'
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [ellipticAmp_def, orbitXTrig_def,
    show (xMinus T + (xPlus T - xMinus T) * Real.sin θ ^ 2 - xMinus T) /
      (xPlus T - xMinus T) = Real.sin θ ^ 2 by field_simp [hd]; ring, Real.sqrt_sq hsin]
  exact Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2

theorem QVar_orbitXTrig {T θ : ℝ} (hT0 : TReg < T) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    QVar (orbitXTrig θ T) T = QVarTrig θ T := by
  rw [QVar_def, QVarTrig_def, ellipticAmp_orbitXTrig hT0 hθ]

theorem QPlus_eq_QVarTrig {T : ℝ} (hT0 : TReg < T) : QPlus T = QVarTrig (Real.pi / 2) T := by
  rw [QPlus_def, ← orbitXTrig_pi_div_two T]; exact QVar_orbitXTrig hT0 ⟨by positivity, le_rfl⟩

theorem QPlus_eq_complete {T : ℝ} (hT0 : TReg < T) :
    QPlus T = (Real.sqrt 2 / 4) * ((1 - T ^ 2) / Real.sqrt (T ^ 2 - xMinus T)) *
      (TauCeti.Real.legendreK (ellipticKMod T) / (1 - T ^ 2) -
        TauCeti.Real.legendrePic (ellipticKMod T) (ellipticNu1 T) / (1 - xMinus T) +
        TauCeti.Real.legendrePic (ellipticKMod T) (ellipticNu2 T) /
          (T ^ 2 - 2 * xMinus T + 1)) := by
  rw [QPlus_eq_QVarTrig hT0, QVarTrig_def, TauCeti.Real.legendreK_def,
    TauCeti.Real.legendrePic_def, TauCeti.Real.legendrePic_def]

private lemma partial_fraction_identity {x T : ℝ}
    (h1T : 1 - T ^ 2 ≠ 0) (h1x : 1 - x ≠ 0) (hT2x : T ^ 2 - 2 * x + 1 ≠ 0) :
    1 / (1 - T ^ 2) - 1 / (1 - x) + 1 / (T ^ 2 - 2 * x + 1) =
      ((T ^ 2 - x) ^ 2 + (1 - x) ^ 2) / ((1 - T ^ 2) * (1 - x) * (T ^ 2 - 2 * x + 1)) := by
  rw [div_sub_div _ _ h1T h1x, div_add_div _ _ (mul_ne_zero h1T h1x) hT2x]; ring

private lemma qvarTrig_br_alg {sTxm sTx A B D Bm Dm : ℝ}
    (h1 : A ≠ 0) (h2 : B ≠ 0) (h3 : D ≠ 0) (h4 : Bm ≠ 0) (h5 : Dm ≠ 0) (h6 : sTx ≠ 0) :
    (sTxm / sTx) / A - (Bm / B) * (sTxm / sTx) / Bm + (Dm / D) * (sTxm / sTx) / Dm =
      (sTxm / sTx) * (1 / A - 1 / B + 1 / D) := by field_simp

private lemma qvarTrig_deriv_alg {s2 A sTxm sTx B D N : ℝ}
    (h1 : A ≠ 0) (h2 : sTxm ≠ 0) (h3 : sTx ≠ 0) (h4 : B ≠ 0) (h5 : D ≠ 0) :
    (s2 / 4) * (A / sTxm) * ((sTxm / sTx) * (N / (A * B * D))) =
      (s2 / 4) * N / (sTx * B * D) := by field_simp

/-- Derivative of `θ ↦ QVarTrig θ T` on `ℝ` for `TReg ≤ T < 1`. -/
theorem hasDerivAt_QVarTrig {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    HasDerivAt (fun t ↦ QVarTrig t T)
      ((Real.sqrt 2 / 4) * ((T ^ 2 - orbitXTrig θ T) ^ 2 + (1 - orbitXTrig θ T) ^ 2) /
        (Real.sqrt (T ^ 2 - orbitXTrig θ T) * (1 - orbitXTrig θ T) *
          (T ^ 2 - 2 * orbitXTrig θ T + 1))) θ := by
  have hk := ellipticKMod_sq_lt_one hT0 hT1
  have hcomb := (((TauCeti.Real.hasDerivAt_legendreF hk θ).div_const (1 - T ^ 2)).sub
    ((TauCeti.Real.hasDerivAt_legendrePi hk (ellipticNu1_lt_one hT0 hT1) θ).div_const
      (1 - xMinus T))).add
    ((TauCeti.Real.hasDerivAt_legendrePi hk (ellipticNu2_lt_one hT0 hT1) θ).div_const
      (T ^ 2 - 2 * xMinus T + 1)) |>.const_mul
    ((Real.sqrt 2 / 4) * ((1 - T ^ 2) / Real.sqrt (T ^ 2 - xMinus T)))
  change HasDerivAt (fun t ↦ QVarTrig t T) _ θ at hcomb; refine hcomb.congr_deriv ?_
  set x := orbitXTrig θ T
  obtain ⟨_, h1T, _, _, hx1, hxT2, hT2x⟩ := orbit_bounds hT0 hT1 (orbitXTrig_mem_Icc (T := T) θ)
  have hTxm := sq_sub_xMinus_pos hT0 hT1; have h1xm := one_sub_xMinus_pos hT0 hT1
  have hT2xm := sq_sub_two_xMinus_add_one_pos hT0 hT1
  rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt,
    show 1 - ellipticKMod T ^ 2 * Real.sin θ ^ 2 = (T ^ 2 - x) / (T ^ 2 - xMinus T) by
      rw [ellipticKMod_sq_eq hT0 hT1]; dsimp [x]; rw [orbitXTrig_def]
      field_simp [hTxm.ne']; ring,
    show 1 - ellipticNu1 T * Real.sin θ ^ 2 = (1 - x) / (1 - xMinus T) by
      rw [ellipticNu1_def]; dsimp [x]; rw [orbitXTrig_def]; field_simp [h1xm.ne']; ring,
    show 1 - ellipticNu2 T * Real.sin θ ^ 2 = (T ^ 2 - 2 * x + 1) / (T ^ 2 - 2 * xMinus T + 1) by
      rw [ellipticNu2_def]; dsimp [x]; rw [orbitXTrig_def]; field_simp [hT2xm.ne']; ring,
    Real.sqrt_div hxT2.le]
  simp only [inv_div]
  rw [qvarTrig_br_alg h1T.ne' hx1.ne' hT2x.ne' h1xm.ne' hT2xm.ne' (Real.sqrt_pos.mpr hxT2).ne',
    partial_fraction_identity h1T.ne' hx1.ne' hT2x.ne']
  exact qvarTrig_deriv_alg h1T.ne' (Real.sqrt_pos.mpr hTxm).ne' (Real.sqrt_pos.mpr hxT2).ne'
    hx1.ne' hT2x.ne'

theorem strictMono_QVarTrig {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    StrictMono (fun θ ↦ QVarTrig θ T) := by
  refine strictMono_of_hasDerivAt_pos (hasDerivAt_QVarTrig hT0 hT1) fun θ ↦ ?_
  obtain ⟨_, _, _, _, h1x, hTx, hT2x⟩ := orbit_bounds hT0 hT1 (orbitXTrig_mem_Icc (T := T) θ)
  positivity

theorem QPlus_pos {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) : 0 < QPlus T := by
  rw [QPlus_eq_QVarTrig hT0, ← QVarTrig_zero T]
  exact strictMono_QVarTrig hT0.le hT1 Real.pi_div_two_pos

private lemma sqrt_div_lt_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Real.sqrt (a / b) < 1 :=
  (Real.sqrt_lt' one_pos).mpr (by rw [one_pow, div_lt_one (ha.trans_lt hab)]; exact hab)
private lemma sqrt_div_mem_Icc {a b : ℝ} (hab : a ≤ b) (hb : 0 < b) :
    Real.sqrt (a / b) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [Real.sqrt_nonneg (a / b)], Real.sqrt_le_one.mpr ((div_le_one hb).mpr hab)⟩

theorem hasDerivAt_ellipticAmp {T x : ℝ} (hT0 : TReg < T)
    (hx : x ∈ Set.Ioo (xMinus T) (xPlus T)) :
    HasDerivAt (fun y ↦ ellipticAmp y T)
      (1 / (2 * Real.sqrt ((x - xMinus T) * (xPlus T - x)))) x := by
  have hd := sub_pos.mpr (xMinus_lt_xPlus hT0)
  have hx1 := sub_pos.mpr hx.1; have hx2 := sub_pos.mpr hx.2; have hu_pos := div_pos hx1 hd
  have hsq_lt := sqrt_div_lt_one hx1.le (by linarith [hx.2] : x - xMinus T < xPlus T - xMinus T)
  have harc := (Real.hasDerivAt_arcsin
    (by linarith [Real.sqrt_nonneg ((x - xMinus T) / (xPlus T - xMinus T))]) hsq_lt.ne).comp x
    ((((hasDerivAt_id' x).sub_const (xMinus T)).div_const (xPlus T - xMinus T)).sqrt hu_pos.ne')
  change HasDerivAt (fun y ↦ ellipticAmp y T) _ x at harc; refine harc.congr_deriv ?_
  rw [show 1 - Real.sqrt ((x - xMinus T) / (xPlus T - xMinus T)) ^ 2 =
        (xPlus T - x) / (xPlus T - xMinus T) by
      rw [Real.sq_sqrt hu_pos.le, one_sub_div hd.ne']; ring,
    Real.sqrt_div hx2.le, Real.sqrt_div hx1.le, Real.sqrt_mul hx1.le]
  field_simp [(Real.sqrt_pos.mpr hx1).ne', (Real.sqrt_pos.mpr hx2).ne',
    (Real.sqrt_pos.mpr hd).ne', hd.ne']; exact Real.sq_sqrt hd.le

private lemma qvar_deriv_alg {s2 sTx sxx A B D N : ℝ} (hs2 : s2 ^ 2 = 2)
    (h1 : sTx ≠ 0) (h2 : sxx ≠ 0) (h3 : A ≠ 0) (h4 : B ≠ 0) (h5 : D ≠ 0) (h6 : s2 ≠ 0) :
    (s2 / 4 * N / (sTx * B * D)) * (1 / (2 * sxx)) =
      A / (4 * (s2 * sxx) * sTx) * (N / (A * B * D)) := by field_simp; ring_nf; rw [hs2]; ring

/-- Exact derivative `∂Q/∂x` on `x ∈ (x_-(T), x_+(T))` (`RieSurfKin.tex`, eqs. (22), (24)). -/
theorem hasDerivAt_QVar_x {T x : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hx : x ∈ Set.Ioo (xMinus T) (xPlus T)) :
    HasDerivAt (fun y ↦ QVar y T)
      ((1 - T ^ 2) /
        (4 * Real.sqrt (2 * (x - xMinus T) * (xPlus T - x)) * Real.sqrt (T ^ 2 - x)) *
        (1 / (1 - T ^ 2) - 1 / (1 - x) + 1 / (T ^ 2 - 2 * x + 1))) x := by
  have hd := sub_pos.mpr (xMinus_lt_xPlus hT0)
  have hx1 := sub_pos.mpr hx.1; have hx2 := sub_pos.mpr hx.2; have hu_pos := div_pos hx1 hd
  have hm := sqrt_div_mem_Icc (by linarith [hx.2] : x - xMinus T ≤ xPlus T - xMinus T) hd
  have hx_eq : orbitXTrig (ellipticAmp x T) T = x := by
    rw [orbitXTrig_def, ellipticAmp_def, Real.sin_arcsin hm.1 hm.2, Real.sq_sqrt hu_pos.le]
    field_simp [hd.ne']; ring
  have hcomp := (hasDerivAt_QVarTrig hT0.le hT1 (ellipticAmp x T)).comp x
    (hasDerivAt_ellipticAmp hT0 hx)
  change HasDerivAt (fun y ↦ QVar y T) _ x at hcomp; refine hcomp.congr_deriv ?_
  rw [hx_eq]; obtain ⟨_, h1T, _, _, h1x, hTx, hT2x⟩ := orbit_bounds hT0.le hT1 ⟨hx.1.le, hx.2.le⟩
  rw [partial_fraction_identity h1T.ne' h1x.ne' hT2x.ne',
    show Real.sqrt (2 * (x - xMinus T) * (xPlus T - x)) =
      Real.sqrt 2 * Real.sqrt ((x - xMinus T) * (xPlus T - x)) by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]]
  exact qvar_deriv_alg (Real.sq_sqrt (by norm_num)) (Real.sqrt_pos.mpr hTx).ne'
    (Real.sqrt_pos.mpr (mul_pos hx1 hx2)).ne' h1T.ne' h1x.ne' hT2x.ne'
    (Real.sqrt_pos.mpr two_pos).ne'

theorem strictMonoOn_QVar {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) :
    StrictMonoOn (fun x ↦ QVar x T) (Set.Icc (xMinus T) (xPlus T)) := by
  have hd := sub_pos.mpr (xMinus_lt_xPlus hT0); intro a ha b hb hab
  exact strictMono_QVarTrig hT0.le hT1 (Real.strictMonoOn_arcsin
    (sqrt_div_mem_Icc (sub_le_sub_right ha.2 _) hd)
    (sqrt_div_mem_Icc (sub_le_sub_right hb.2 _) hd)
    (Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr ha.1) hd.le)
      (div_lt_div_of_pos_right (sub_lt_sub_right hab _) hd)))

theorem QVar_mem_Icc {T x : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) : QVar x T ∈ Set.Icc 0 (QPlus T) :=
  have hm := (strictMonoOn_QVar hT0 hT1).monotoneOn
  ⟨by rw [← QVar_xMinus T]; exact hm ⟨le_rfl, (xMinus_lt_xPlus hT0).le⟩ hx hx.1,
    by rw [QPlus_def]; exact hm hx ⟨(xMinus_lt_xPlus hT0).le, le_rfl⟩ hx.2⟩

theorem QVar_mem_Ioo {T x : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hx : x ∈ Set.Ioo (xMinus T) (xPlus T)) : QVar x T ∈ Set.Ioo 0 (QPlus T) :=
  have hm := strictMonoOn_QVar hT0 hT1; have hc : x ∈ Set.Icc _ _ := ⟨hx.1.le, hx.2.le⟩
  ⟨by rw [← QVar_xMinus T]; exact hm ⟨le_rfl, (xMinus_lt_xPlus hT0).le⟩ hc hx.1,
    by rw [QPlus_def]; exact hm hc ⟨(xMinus_lt_xPlus hT0).le, le_rfl⟩ hx.2⟩

end EllipticQ

/-! ### 2. Smooth Trigonometric Representation and `dA_WP / dP = 2 Q(x_+, T)` -/

section AreaWPDeriv

/-- Smooth `arsinh` argument representing `√(f(x(θ, T), T)² - 1)` on `θ ∈ [0, π / 2]`. -/
def arsinhArg (θ T : ℝ) : ℝ :=
  (Real.sqrt 2 * T * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ) /
    Real.sqrt ((1 - T ^ 2) * orbitXTrig θ T * (T ^ 2 - 2 * orbitXTrig θ T + 1))

/-- Globally `C^∞` trigonometric integrand of `A_WP(P)` in `θ ∈ [0, π / 2]`. -/
def areaWPTrigIntegrand (θ T : ℝ) : ℝ :=
  (16 * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ /
    ((1 - orbitXTrig θ T) * Real.sqrt (2 * orbitXTrig θ T - 1))) *
      Real.arsinh (arsinhArg θ T)

theorem arsinhArg_def (θ T : ℝ) :
    arsinhArg θ T = (Real.sqrt 2 * T * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ) /
      Real.sqrt ((1 - T ^ 2) * orbitXTrig θ T * (T ^ 2 - 2 * orbitXTrig θ T + 1)) := by rfl
theorem areaWPTrigIntegrand_def (θ T : ℝ) :
    areaWPTrigIntegrand θ T = (16 * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ /
      ((1 - orbitXTrig θ T) * Real.sqrt (2 * orbitXTrig θ T - 1))) *
        Real.arsinh (arsinhArg θ T) := by rfl

private lemma tanhPerim_ge_TReg_of_le {P : ℝ} (hP : PReg ≤ P) : TReg ≤ tanhPerim P := by
  rw [← tanhPerim_PReg, tanhPerim_def, tanhPerim_def]
  exact Real.tanh_strictMono.monotone (by linarith)
theorem tanhPerim_gt_TReg_of_lt {P : ℝ} (hP : PReg < P) : TReg < tanhPerim P := by
  rw [← tanhPerim_PReg, tanhPerim_def, tanhPerim_def, Real.tanh_lt_tanh_iff]; linarith
theorem tanhPerim_lt_one_of_real (P : ℝ) : tanhPerim P < 1 := by
  rw [tanhPerim_def]; exact Real.tanh_lt_one _
private lemma continuous_orbitXTrig (T : ℝ) : Continuous (fun θ ↦ orbitXTrig θ T) := by
  simp_rw [orbitXTrig_def]; fun_prop
private lemma hasDerivAt_orbitXTrig_θ (T θ : ℝ) :
    HasDerivAt (fun t ↦ orbitXTrig t T)
      (2 * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ) θ := by
  have h := (((hasDerivAt_sin θ).pow 2).const_mul (xPlus T - xMinus T)).const_add (xMinus T)
  change HasDerivAt (fun t ↦ orbitXTrig t T) _ θ at h; exact h.congr_deriv (by ring)

private lemma arsinh_arsinhArg_eq_arcosh_fFunc {T θ : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.arsinh (arsinhArg θ T) = Real.arcosh (fFunc (orbitXTrig θ T) T) := by
  set x := orbitXTrig θ T; have hx_cc := orbitXTrig_mem_Icc (T := T) θ
  obtain ⟨_, h1T, _, hx_pos, _, _, hT2x⟩ := orbit_bounds hT0 hT1 hx_cc
  have harg_nn : 0 ≤ arsinhArg θ T := by
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have := sub_nonneg.mpr (xMinus_le_xPlus T); rw [arsinhArg_def]; positivity
  have hprod_eq : (x - xMinus T) * (xPlus T - x) =
      (xPlus T - xMinus T) ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
    have htrig : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    dsimp [x]; rw [orbitXTrig_def]
    linear_combination (xPlus T - xMinus T) ^ 2 * Real.sin θ ^ 2 * htrig
  have hsq_eq : 1 + arsinhArg θ T ^ 2 = fFunc x T ^ 2 := by
    have hfsq := fFunc_sq_sub_one hT0 hT1 hx_cc
    have hden_pos : 0 < (1 - T ^ 2) * x * (T ^ 2 - 2 * x + 1) := by positivity
    rw [arsinhArg_def, div_pow, Real.sq_sqrt hden_pos.le, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), show 2 * T ^ 2 * (xPlus T - xMinus T) ^ 2 * Real.sin θ ^ 2 *
        Real.cos θ ^ 2 = 2 * T ^ 2 * ((x - xMinus T) * (xPlus T - x)) by rw [hprod_eq]; ring]
    linear_combination -hfsq
  rw [← show Real.cosh (Real.arsinh (arsinhArg θ T)) = fFunc x T by
    rw [Real.cosh_arsinh, hsq_eq,
      Real.sqrt_sq (by linarith [one_le_fFunc_of_mem_Icc hT0 hT1 hx_cc])],
    Real.arcosh_cosh (Real.arsinh_nonneg_iff.mpr harg_nn)]

/-- Trigonometric integral representation of `areaWP P` on `[0, π / 2]` (`RieSurfKin.tex`,
eq. (20)). -/
theorem areaWP_eq_trig {P : ℝ} (hP : PReg ≤ P) :
    areaWP P = ∫ θ in (0 : ℝ)..(Real.pi / 2), areaWPTrigIntegrand θ (tanhPerim P) := by
  set T := tanhPerim P
  have hT0 := tanhPerim_ge_TReg_of_le hP; have hT1 := tanhPerim_lt_one_of_real P; rw [areaWP_def]
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun θ ↦ orbitXTrig θ T)
    (f' := fun θ ↦ 2 * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ)
    (g := fun x ↦ areaWPIntegrand x T) (fun θ _ ↦ hasDerivAt_orbitXTrig_θ T θ) (by fun_prop)
    ((continuousOn_areaWPIntegrand hT0 hT1).mono fun x ⟨θ, _, hx⟩ ↦
      hx ▸ orbitXTrig_mem_Icc (T := T) θ)
  rw [orbitXTrig_zero, orbitXTrig_pi_div_two] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_div_two_pos.le] at hθ; dsimp only [Function.comp_def]
  rw [areaWPIntegrand_def, areaWPTrigIntegrand_def, ← arsinh_arsinhArg_eq_arcosh_fFunc hT0 hT1 hθ]
  ring

theorem contDiffAt_tanhPerim (P : ℝ) : ContDiffAt ℝ ∞ tanhPerim P :=
  ((Real.contDiff_tanh (n := ∞)).contDiffAt.comp P
    (contDiffAt_id.div_const (16 : ℝ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall tanhPerim_def)
theorem hasDerivAt_tanhPerim (P : ℝ) :
    HasDerivAt tanhPerim ((1 - tanhPerim P ^ 2) / 16) P := by
  have h := ((Real.hasDerivAt_tanh (P / 16)).comp P
    ((hasDerivAt_id P).div_const 16)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall tanhPerim_def)
  refine h.congr_deriv ?_; rw [← Real.one_sub_tanh_sq (P / 16), ← tanhPerim_def]; ring
private lemma contDiffAt_xRoot {sgn T : ℝ} (hT : TReg < T) (f : ℝ → ℝ)
    (hf : ∀ t, f t = ((2 + t ^ 2) + sgn * Real.sqrt ((2 + t ^ 2) ^ 2 - 8)) / 4) :
    ContDiffAt ℝ ∞ f T := by
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ 2 + t ^ 2) T := contDiffAt_const.add (contDiffAt_id.pow 2)
  exact ((h1.add (contDiffAt_const.mul (((h1.pow 2).sub contDiffAt_const).sqrt
    (sub_pos.mpr (eight_lt_two_add_sq_sq hT)).ne'))).div_const (4 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hf)
theorem contDiffAt_xMinus_of_mem {T : ℝ} (hT : TReg < T) : ContDiffAt ℝ ∞ xMinus T :=
  contDiffAt_xRoot (sgn := -1) hT xMinus fun t ↦ by rw [xMinus_def]; ring
theorem contDiffAt_xPlus_of_mem {T : ℝ} (hT : TReg < T) : ContDiffAt ℝ ∞ xPlus T :=
  contDiffAt_xRoot (sgn := 1) hT xPlus fun t ↦ by rw [xPlus_def]; ring
private lemma contDiffAt_areaWPTrigIntegrand {P θ : ℝ} (hP : PReg < P) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ areaWPTrigIntegrand q.2 (tanhPerim q.1)) (P, θ) := by
  have hT0 := tanhPerim_gt_TReg_of_lt hP; have hT1 := tanhPerim_lt_one_of_real P
  have hT := (contDiffAt_tanhPerim P).comp (P, θ) contDiffAt_fst
  have hxm := (contDiffAt_xMinus_of_mem hT0).comp (P, θ) hT
  have hxp := (contDiffAt_xPlus_of_mem hT0).comp (P, θ) hT
  have hx : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ orbitXTrig q.2 (tanhPerim q.1)) (P, θ) := by
    simp_rw [orbitXTrig_def]; fun_prop
  obtain ⟨hT_pos, h1T, h2x1, hx_pos, h1x, _, hT2x⟩ :=
    orbit_bounds hT0.le hT1 (orbitXTrig_mem_Icc (T := tanhPerim P) θ)
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ arsinhArg q.2 (tanhPerim q.1)) (P, θ) := by
    simp_rw [arsinhArg_def]; fun_prop (disch := positivity)
  have harsinh := Real.contDiff_arsinh.contDiffAt.comp (P, θ) harg
  simp_rw [areaWPTrigIntegrand_def]; fun_prop (disch := positivity)

/-- Smoothness of `areaWP` on `(PReg, ∞)`. -/
theorem contDiffOn_areaWP : ContDiffOn ℝ ∞ areaWP (Set.Ioi PReg) := by
  have hG : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun P θ ↦ areaWPTrigIntegrand θ (tanhPerim P))
      (Set.Ioi PReg ×ˢ Set.uIcc (0 : ℝ) (Real.pi / 2)) := fun ⟨P, θ⟩ ⟨hP, _⟩ ↦
    (contDiffAt_areaWPTrigIntegrand (P := P) (θ := θ) hP).contDiffWithinAt
  exact (hG.parametric_intervalIntegral isOpen_Ioi (a := (0 : ℝ)) (b := Real.pi / 2)).congr
    fun P hP ↦ areaWP_eq_trig (le_of_lt hP)

private lemma area_deriv_alg {x T D s1T sD sx s2x1 sTx sxx : ℝ}
    (hD_def : D = T ^ 2 - 2 * x + 1) (hsq1T : s1T ^ 2 = 1 - T ^ 2) (hsqD : sD ^ 2 = D)
    (h1 : T ≠ 0) (h2 : 1 - T ^ 2 ≠ 0) (h3 : 1 - x ≠ 0) (h4 : D ≠ 0)
    (h8 : sx ≠ 0) (h9 : s2x1 ≠ 0) (h10 : sTx ≠ 0) (h13 : sxx ≠ 0) :
    8 / ((1 - x) * s2x1) * ((T * sxx / (s1T * sx * sD))⁻¹ * (s2x1 / sx *
      ((2 * T * ((1 - T ^ 2) * D) - (T ^ 2 - x) * (-2 * T * D + (1 - T ^ 2) * (2 * T))) /
        ((1 - T ^ 2) * D) ^ 2 / (2 * (sTx / (s1T * sD))))) * ((1 - T ^ 2) / 16)) =
      2 * ((1 - T ^ 2) / (4 * sxx * sTx) * (((T ^ 2 - x) ^ 2 + (1 - x) ^ 2) /
        ((1 - T ^ 2) * (1 - x) * D))) := by
  field_simp; ring_nf; rw [hsq1T, hsqD, hD_def]; ring

/-- Exact partial `P`-derivative of `areaWPIntegrand x (tanhPerim P)` matches `2 * ∂Q/∂x`
(`RieSurfKin.tex`, eqs. (24)–(25)). -/
theorem hasDerivAt_areaWPIntegrand_P {P x : ℝ} (hP : PReg < P)
    (hx : x ∈ Set.Ioo (xMinus (tanhPerim P)) (xPlus (tanhPerim P))) :
    HasDerivAt (fun P' ↦ areaWPIntegrand x (tanhPerim P'))
      (2 * ((1 - tanhPerim P ^ 2) /
        (4 * Real.sqrt (2 * (x - xMinus (tanhPerim P)) * (xPlus (tanhPerim P) - x)) *
          Real.sqrt (tanhPerim P ^ 2 - x)) *
        (1 / (1 - tanhPerim P ^ 2) - 1 / (1 - x) + 1 / (tanhPerim P ^ 2 - 2 * x + 1)))) P := by
  set T := tanhPerim P
  have hT0 := tanhPerim_gt_TReg_of_lt hP; have hT1 := tanhPerim_lt_one_of_real P
  obtain ⟨hT_pos, h1T, h2x1, hx_pos, h1x, hTx, hT2x⟩ := orbit_bounds hT0.le hT1 ⟨hx.1.le, hx.2.le⟩
  have hx1 := sub_pos.mpr hx.1; have hx2 := sub_pos.mpr hx.2
  have hden_d : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * (t ^ 2 - 2 * x + 1))
      ((-2 * T) * (T ^ 2 - 2 * x + 1) + (1 - T ^ 2) * (2 * T)) T :=
    (((hasDerivAt_const T 1).sub (hasDerivAt_pow 2 T)).congr_deriv (by ring)).mul
      (((hasDerivAt_pow 2 T).sub_const (2 * x)).add_const 1 |>.congr_deriv (by ring))
  have hsq_d := (((by simpa using (hasDerivAt_pow 2 T).sub_const x :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 - x) (2 * T) T).div hden_d (mul_pos h1T hT2x).ne').sqrt
    (div_pos hTx (mul_pos h1T hT2x)).ne')
  have hev : (fun t : ℝ ↦ Real.sqrt ((2 * x - 1) / x) *
      Real.sqrt ((t ^ 2 - x) / ((1 - t ^ 2) * (t ^ 2 - 2 * x + 1)))) =ᶠ[𝓝 T]
      fun t ↦ fFunc x t := by
    have hopen : IsOpen {t : ℝ | 0 < 1 - t ^ 2 ∧ 0 < t ^ 2 - 2 * x + 1} :=
      (isOpen_lt continuous_const (continuous_const.sub (continuous_pow 2))).inter
        (isOpen_lt continuous_const
          (((continuous_pow 2).sub continuous_const).add continuous_const))
    filter_upwards [hopen.mem_nhds ⟨h1T, hT2x⟩] with t ⟨ht1, ht2⟩
    rw [fFunc_def, show (t ^ 2 - x) / ((1 - t ^ 2) * (t ^ 2 - 2 * x + 1)) =
        (1 - t ^ 2)⁻¹ * ((t ^ 2 - x) / (t ^ 2 - 2 * x + 1)) by field_simp [ht1.ne', ht2.ne'],
      Real.sqrt_mul (inv_nonneg.mpr ht1.le), Real.sqrt_inv, one_div]; ring
  refine (((((hsq_d.const_mul (Real.sqrt ((2 * x - 1) / x))).congr_of_eventuallyEq
    hev.symm).arcosh (one_lt_fFunc_of_mem_Ioo hT0 hT1 hx)).comp P
    (hasDerivAt_tanhPerim P)).const_mul (8 / ((1 - x) * Real.sqrt (2 * x - 1)))
    |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun P' ↦ areaWPIntegrand_def x (tanhPerim P'))).congr_deriv ?_
  have hrad_sub : Real.sqrt (fFunc x T ^ 2 - 1) =
      T * Real.sqrt (2 * (x - xMinus T) * (xPlus T - x)) /
        (Real.sqrt (1 - T ^ 2) * Real.sqrt x * Real.sqrt (T ^ 2 - 2 * x + 1)) := by
    rw [fFunc_sq_sub_one hT0.le hT1 ⟨hx.1.le, hx.2.le⟩, Real.sqrt_div (by positivity),
      show 2 * T ^ 2 * (x - xMinus T) * (xPlus T - x) =
        T ^ 2 * (2 * (x - xMinus T) * (xPlus T - x)) by ring, Real.sqrt_mul (sq_nonneg T),
      Real.sqrt_sq hT_pos.le, Real.sqrt_mul (mul_nonneg h1T.le hx_pos.le), Real.sqrt_mul h1T.le x]
  dsimp only [Pi.div_apply]
  rw [hrad_sub, Real.sqrt_div h2x1.le, Real.sqrt_div hTx.le,
    Real.sqrt_mul h1T.le (T ^ 2 - 2 * x + 1), partial_fraction_identity h1T.ne' h1x.ne' hT2x.ne']
  exact area_deriv_alg (D := T ^ 2 - 2 * x + 1) rfl (Real.sq_sqrt h1T.le) (Real.sq_sqrt hT2x.le)
    hT_pos.ne' h1T.ne' h1x.ne' hT2x.ne' (Real.sqrt_pos.mpr hx_pos).ne'
    (Real.sqrt_pos.mpr h2x1).ne' (Real.sqrt_pos.mpr hTx).ne'
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (x - xMinus T) * (xPlus T - x))).ne'

private def xRootDerivT (sgn T : ℝ) : ℝ :=
  T * (1 + sgn * (2 + T ^ 2) / Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 2
private def xP_dP (P θ : ℝ) : ℝ :=
  ((1 - tanhPerim P ^ 2) / 16) * (xRootDerivT (-1) (tanhPerim P) +
    (xRootDerivT 1 (tanhPerim P) - xRootDerivT (-1) (tanhPerim P)) * Real.sin θ ^ 2)
private lemma hasDerivAt_xRoot_P {sgn P : ℝ} (hP : PReg < P) (f : ℝ → ℝ)
    (hf : ∀ t, f t = ((2 + t ^ 2) + sgn * Real.sqrt ((2 + t ^ 2) ^ 2 - 8)) / 4) :
    HasDerivAt (fun P' ↦ f (tanhPerim P'))
      (xRootDerivT sgn (tanhPerim P) * ((1 - tanhPerim P ^ 2) / 16)) P := by
  set T := tanhPerim P
  have hd_pos := sub_pos.mpr (eight_lt_two_add_sq_sq (tanhPerim_gt_TReg_of_lt hP))
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 + t ^ 2) (2 * T) T := by
    simpa using (hasDerivAt_pow 2 T).const_add 2
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 + t ^ 2) ^ 2 - 8) (2 * (2 + T ^ 2) * (2 * T)) T := by
    simpa [Function.comp_def] using
      (((hasDerivAt_pow 2 (2 + T ^ 2)).comp T h1).sub_const 8).congr_deriv (by simp)
  have hT : HasDerivAt f (xRootDerivT sgn T) T :=
    (((h1.add ((h2.sqrt hd_pos.ne').const_mul sgn)).div_const 4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hf)).congr_deriv
      (by rw [xRootDerivT]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']; ring)
  exact hT.comp P (hasDerivAt_tanhPerim P)
private lemma hasDerivAt_xP_P {P : ℝ} (hP : PReg < P) (θ : ℝ) :
    HasDerivAt (fun P' ↦ orbitXTrig θ (tanhPerim P')) (xP_dP P θ) P := by
  have hxm := hasDerivAt_xRoot_P (sgn := -1) hP xMinus fun t ↦ by rw [xMinus_def]; ring
  have hxp := hasDerivAt_xRoot_P (sgn := 1) hP xPlus fun t ↦ by rw [xPlus_def]; ring
  have h := hxm.add ((hxp.sub hxm).mul_const (Real.sin θ ^ 2))
  change HasDerivAt (fun P' ↦ orbitXTrig θ (tanhPerim P')) _ P at h
  refine h.congr_deriv ?_; rw [xP_dP]; ring
private lemma contDiffAt_areaWPIntegrand_of_mem {P x : ℝ} (hP : PReg < P)
    (hx : x ∈ Set.Ioo (xMinus (tanhPerim P)) (xPlus (tanhPerim P))) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ areaWPIntegrand q.1 (tanhPerim q.2)) (x, P) := by
  have hT0 := tanhPerim_gt_TReg_of_lt hP; have hT1 := tanhPerim_lt_one_of_real P
  obtain ⟨_, h1T, h2x1, hx_pos, h1x, hTx, hT2x⟩ := orbit_bounds hT0.le hT1 ⟨hx.1.le, hx.2.le⟩
  have hT := (contDiffAt_tanhPerim P).comp (x, P) contDiffAt_snd
  have hF : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ fFunc q.1 (tanhPerim q.2)) (x, P) := by
    simp_rw [fFunc_def]; fun_prop (disch := positivity)
  have harcosh := (Real.contDiffAt_arcosh (one_lt_fFunc_of_mem_Ioo hT0 hT1 hx)).comp (x, P) hF
  simp_rw [areaWPIntegrand_def]; fun_prop (disch := positivity)
private lemma clm_prod_apply (L : (ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ) :
    L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
  have hv : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Derivative of Weil--Petersson area (`RieSurfKin.tex`, eq. (25))**:
`dA_WP / dP = 2 Q(x_+, T)` for `P > P_reg`. -/
theorem hasDerivAt_areaWP {P : ℝ} (hP : PReg < P) :
    HasDerivAt areaWP (2 * QPlus (tanhPerim P)) P := by
  set T := tanhPerim P; have hT0 := tanhPerim_gt_TReg_of_lt hP
  have hT1 := tanhPerim_lt_one_of_real P
  let G : ℝ × ℝ → ℝ := fun q ↦ areaWPTrigIntegrand q.2 (tanhPerim q.1)
  have hG_cd : ContDiffOn ℝ 1 G (Set.Ioi PReg ×ˢ Set.univ) := fun ⟨P', θ'⟩ ⟨hP', _⟩ ↦
    ((contDiffAt_areaWPTrigIntegrand (P := P') (θ := θ') hP').of_le (by simp)).contDiffWithinAt
  have hA := ((TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_Ioi.prod isOpen_univ)
    hG_cd (x₀ := P) (a := 0) (b := Real.pi / 2)
    (fun ⟨_, _⟩ ⟨h1, _⟩ ↦ ⟨by rw [Set.mem_singleton_iff.mp h1]; exact hP,
      Set.mem_univ _⟩)).2).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioi.mem_nhds hP] with P' hP'; exact areaWP_eq_trig (le_of_lt hP'))
  let B : ℝ → ℝ := fun θ ↦ (8 / ((1 - orbitXTrig θ T) *
    Real.sqrt (2 * orbitXTrig θ T - 1))) * Real.arsinh (arsinhArg θ T) * xP_dP P θ
  have hB_cd : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.mpr fun θ ↦ by
    obtain ⟨_, _, h2x1, _, h1x, _, _⟩ := orbit_bounds hT0.le hT1 (orbitXTrig_mem_Icc (T := T) θ)
    have hrad :
        0 < (1 - T ^ 2) * orbitXTrig θ T * (T ^ 2 - 2 * orbitXTrig θ T + 1) := by positivity
    have hx : ContDiffAt ℝ ∞ (fun t ↦ orbitXTrig t T) θ := by simp_rw [orbitXTrig_def]; fun_prop
    have harg : ContDiffAt ℝ ∞ (fun t ↦ arsinhArg t T) θ := by
      simp_rw [arsinhArg_def]; fun_prop (disch := positivity)
    have harsinh := Real.contDiff_arsinh.contDiffAt.comp θ harg
    have hxP : ContDiffAt ℝ ∞ (fun t ↦ xP_dP P t) θ := by simp_rw [xP_dP]; fun_prop
    dsimp only [B]; fun_prop (disch := positivity)
  have hB_diff : ∀ θ, HasDerivAt B (deriv B θ) θ := fun θ ↦
    (hB_cd.differentiable (by simp) θ).hasDerivAt
  let qθ : ℝ → ℝ := fun θ ↦ (Real.sqrt 2 / 4) *
    ((T ^ 2 - orbitXTrig θ T) ^ 2 + (1 - orbitXTrig θ T) ^ 2) /
      (Real.sqrt (T ^ 2 - orbitXTrig θ T) * (1 - orbitXTrig θ T) *
        (T ^ 2 - 2 * orbitXTrig θ T + 1))
  have hQ_cont : ContinuousOn (fun θ ↦ 2 * qθ θ) (Set.uIcc 0 (Real.pi / 2)) := fun θ _ ↦ by
    obtain ⟨_, _, _, _, h1x, hTx, hT2x⟩ := orbit_bounds hT0.le hT1 (orbitXTrig_mem_Icc (T := T) θ)
    have hco := continuous_orbitXTrig T
    exact ContinuousAt.continuousWithinAt (by dsimp only [qθ]; fun_prop (disch := positivity))
  have hint_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), fderiv ℝ G (P, θ) (1, 0) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (2 * qθ θ + deriv B θ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_div_two_pos.le fun θ hθ ↦ ?_
    have hx_oo := orbitXTrig_mem_Ioo hT0 hθ; set x₀ := orbitXTrig θ T
    have harea_diff := (contDiffAt_areaWPIntegrand_of_mem hP hx_oo).differentiableAt (by simp)
    set L := fderiv ℝ (fun q : ℝ × ℝ ↦ areaWPIntegrand q.1 (tanhPerim q.2)) (x₀, P)
    set dQx := (1 - T ^ 2) / (4 * Real.sqrt (2 * (x₀ - xMinus T) * (xPlus T - x₀)) *
      Real.sqrt (T ^ 2 - x₀)) * (1 / (1 - T ^ 2) - 1 / (1 - x₀) + 1 / (T ^ 2 - 2 * x₀ + 1))
    have hL01 : L (0, 1) = 2 * dQx :=
      (show HasDerivAt (fun P' ↦ areaWPIntegrand x₀ (tanhPerim P')) (L (0, 1)) P by
        simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (f := fun P' ↦ (x₀, P')) P
          harea_diff.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_const P x₀) (hasDerivAt_id' P))).unique
        (hasDerivAt_areaWPIntegrand_P hP hx_oo)
    have hx_dθ := hasDerivAt_orbitXTrig_θ T θ
    have hq_rel : qθ θ = dQx * (2 * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ) :=
      (hasDerivAt_QVarTrig hT0.le hT1 θ).unique
        (((hasDerivAt_QVar_x hT0 hT1 hx_oo).comp θ hx_dθ).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
          exact (QVar_orbitXTrig hT0 ⟨ht.1.le, ht.2.le⟩).symm))
    set dxP := 2 * ((1 - T ^ 2) / 16) * (xRootDerivT 1 T - xRootDerivT (-1) T) *
      Real.sin θ * Real.cos θ
    have hxdθ_dP : HasDerivAt (fun P' ↦ 2 * (xPlus (tanhPerim P') - xMinus (tanhPerim P')) *
        Real.sin θ * Real.cos θ) dxP P :=
      ((((((hasDerivAt_xRoot_P (sgn := 1) hP xPlus fun t ↦ by rw [xPlus_def]; ring).sub
        (hasDerivAt_xRoot_P (sgn := -1) hP xMinus fun t ↦ by rw [xMinus_def]; ring)).const_mul
          2).mul_const (Real.sin θ * Real.cos θ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun P' ↦ by dsimp [Function.comp_def]; ring)).congr_deriv
        (by dsimp only [T, dxP]; ring))
    have hxdP_dθ : HasDerivAt (fun t ↦ xP_dP P t) dxP θ := by
      have h := (((hasDerivAt_sin θ).pow 2).const_mul (xRootDerivT 1 T - xRootDerivT (-1) T)
        |>.const_add (xRootDerivT (-1) T)).const_mul ((1 - T ^ 2) / 16)
      change HasDerivAt (fun t ↦ xP_dP P t) _ θ at h; exact h.congr_deriv (by dsimp [dxP]; ring)
    have hGP := ((HasFDerivAt.comp_hasDerivAt (f := fun P' ↦ (orbitXTrig θ (tanhPerim P'), P')) P
      harea_diff.hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_xP_P hP θ) (hasDerivAt_id' P))).mul
        hxdθ_dP).congr_of_eventuallyEq (show (fun P' ↦ G (P', θ)) =ᶠ[𝓝 P] _ from by
      filter_upwards [isOpen_Ioi.mem_nhds hP] with P' hP'
      dsimp only [G, Function.comp_def, Pi.mul_apply]
      rw [areaWPIntegrand_def, areaWPTrigIntegrand_def, ← arsinh_arsinhArg_eq_arcosh_fFunc
        (tanhPerim_gt_TReg_of_lt hP').le (tanhPerim_lt_one_of_real P') ⟨hθ.1.le, hθ.2.le⟩]; ring)
    have hGP'_d : HasDerivAt (fun P' ↦ G (P', θ)) (fderiv ℝ G (P, θ) (1, 0)) P := by
      simpa [Function.comp_def] using
        ((contDiffAt_areaWPTrigIntegrand (P := P) (θ := θ) hP).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt P
          (HasDerivAt.prodMk (hasDerivAt_id' P) (hasDerivAt_const P θ))
    have hBθ := ((HasFDerivAt.comp_hasDerivAt (f := fun t ↦ (orbitXTrig t T, P)) θ
      harea_diff.hasFDerivAt (HasDerivAt.prodMk hx_dθ (hasDerivAt_const θ P))).mul
        hxdP_dθ).congr_of_eventuallyEq (show B =ᶠ[𝓝 θ] _ from by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      dsimp only [B, Function.comp_def, Pi.mul_apply]
      rw [areaWPIntegrand_def, arsinh_arsinhArg_eq_arcosh_fFunc hT0.le hT1 ⟨ht.1.le, ht.2.le⟩])
    dsimp only [Function.comp_def] at hGP hBθ
    rw [hGP'_d.unique hGP, (hB_diff θ).unique hBθ, clm_prod_apply L (xP_dP P θ, 1),
      clm_prod_apply L (2 * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ, 0), hL01, hq_rel]
    dsimp only [x₀, T, dQx]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
    (f := fun θ ↦ 2 * QVarTrig θ T + B θ)
    (fun θ _ ↦ ((hasDerivAt_QVarTrig hT0.le hT1 θ).const_mul 2).add (hB_diff θ))
    (hQ_cont.add (hB_cd.continuous_deriv (by simp)).continuousOn).intervalIntegrable
  rw [show B (Real.pi / 2) = 0 by simp [B, arsinhArg_def],
    show B 0 = 0 by simp [B, arsinhArg_def], add_zero, QVarTrig_zero, mul_zero, add_zero,
    sub_zero, ← QPlus_eq_QVarTrig hT0] at hFTC
  rwa [hint_eq, hFTC] at hA

theorem strictMonoOn_areaWP : StrictMonoOn areaWP (Set.Ici PReg) := by
  have hIoi : StrictMonoOn areaWP (Set.Ioi PReg) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi PReg) contDiffOn_areaWP.continuousOn
      (fun P hP ↦ (hasDerivAt_areaWP (by simpa using hP)).hasDerivWithinAt)
      fun P hP ↦ mul_pos two_pos (QPlus_pos (tanhPerim_gt_TReg_of_lt (by simpa using hP))
        (tanhPerim_lt_one_of_real P))
  intro P₁ hP₁ P₂ hP₂ hlt
  rcases eq_or_lt_of_le hP₁ with rfl | hP₁_gt
  · rw [areaWP_PReg]; exact areaWP_pos hlt
  · exact hIoi hP₁_gt (lt_trans hP₁_gt hlt) hlt

end AreaWPDeriv

/-! ### 3. Scalar Action--Angle Variables `(J, Φ)` -/

section ActionAngle

/-- Action variable `J(P) = A_WP(P) / (4π)` (`RieSurfKin.tex`, eq. (26)). -/
def actionJ (P : ℝ) : ℝ := areaWP P / (4 * Real.pi)
/-- Normalized action `J_norm(P) = 2 J(P) = A_WP(P) / (2π)` yielding `ω_WP = dΦ ∧ dJ_norm`. -/
def actionJNorm (P : ℝ) : ℝ := 2 * actionJ P
/-- Angle variable `Φ(a, α) = π ε Q(a², T) / Q(x_+, T)` (`RieSurfKin.tex`, eq. (28)). -/
def anglePhi (a α : ℝ) : ℝ :=
  Real.pi * sheetSign α * QVar (a ^ 2) (tanhPerim (perimVal a α)) /
    QPlus (tanhPerim (perimVal a α))

theorem actionJ_def (P : ℝ) : actionJ P = areaWP P / (4 * Real.pi) := by rfl
theorem actionJNorm_def (P : ℝ) : actionJNorm P = 2 * actionJ P := by rfl
theorem anglePhi_def (a α : ℝ) :
    anglePhi a α = Real.pi * sheetSign α * QVar (a ^ 2) (tanhPerim (perimVal a α)) /
      QPlus (tanhPerim (perimVal a α)) := by rfl

@[simp] theorem actionJ_PReg : actionJ PReg = 0 := by rw [actionJ_def, areaWP_PReg, zero_div]
theorem actionJ_pos {P : ℝ} (hP : PReg < P) : 0 < actionJ P :=
  div_pos (areaWP_pos hP) (by positivity)

theorem hasDerivAt_actionJ {P : ℝ} (hP : PReg < P) :
    HasDerivAt actionJ (QPlus (tanhPerim P) / (2 * Real.pi)) P := by
  have h := ((hasDerivAt_areaWP hP).div_const (4 * Real.pi)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun P' ↦ actionJ_def P')
  refine h.congr_deriv ?_; field_simp [Real.pi_ne_zero]; ring

theorem strictMonoOn_actionJ : StrictMonoOn actionJ (Set.Ici PReg) := fun a ha b hb hab ↦
  div_lt_div_of_pos_right (strictMonoOn_areaWP ha hb hab) (by positivity)

@[simp] theorem anglePhi_reg : anglePhi aReg alphaReg = 0 := by simp [anglePhi_def, alphaReg_def]

theorem anglePhi_mem_Icc (p : AdmissibleParam) :
    anglePhi p.a p.α ∈ Set.Icc (-Real.pi) Real.pi := by
  by_cases hp : p.a = aReg ∧ p.α = alphaReg
  · rw [hp.1, hp.2, anglePhi_reg]; exact ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  · have hP := (PReg_lt_perimVal_iff p).mpr (not_and_or.mp hp)
    set T := tanhPerim (perimVal p.a p.α); have hT0 := tanhPerim_gt_TReg_of_lt hP
    have hT1 := tanhPerim_lt_one_of_real (perimVal p.a p.α)
    have hQ := QVar_mem_Icc hT0 hT1 (a_sq_mem_Icc_xMinus_xPlus p); have hQp := QPlus_pos hT0 hT1
    have hr : |QVar (p.a ^ 2) T / QPlus T| ≤ 1 :=
      abs_le.mpr ⟨by linarith [div_nonneg hQ.1 hQp.le], (div_le_one hQp).mpr hQ.2⟩
    have hε : |sheetSign p.α| ≤ 1 := by rw [sheetSign_def]; split_ifs <;> norm_num
    refine abs_le.mp ?_
    rw [anglePhi_def, mul_assoc, mul_div_assoc, mul_div_assoc, abs_mul, abs_mul,
      abs_of_pos Real.pi_pos]
    have hprod := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) hε).trans hr) Real.pi_pos.le
    dsimp only [T] at hprod; linarith

end ActionAngle

end Papers.arxiv_1608_05340

end
