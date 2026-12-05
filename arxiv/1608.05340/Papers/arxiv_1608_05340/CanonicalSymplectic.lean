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
public import Papers.arxiv_1608_05340.WeilPetersson
public import Papers.arxiv_1608_05340.IsoperimetricOrbits
public import Papers.arxiv_1608_05340.CanonicalVariables
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Off-Axis Symplectic Forms, Orbit Loop Integrals, and Erratum 3

Formalization of the smooth off-axis symplectic geometry, differential-form identities,
isoperimetric loop integrals, and Erratum 3 analysis from §3.3 of Nazarenko & Kulinich
(`arXiv:1608.05340`), under standard Lean axioms.

## Main declarations

* Off-axis open submanifold & smooth forms: `admissibleOffAxisSet`, `admissibleOffAxisOpens`,
  `offAxisIncl`, `tangentVecOffAxis`, `wpTwoFormOffAxis`, `sheetSignFun`, `PForm`, `QForm`,
  `JForm`, `JNormForm`, `PhiForm`, `dQ`, `dP`, `dJ`, `dJNorm`, `dPhi`.
* Symplectic identities & orbit loops: `sheetSignFun_smul_dQ_wedge_dP_eq_wpTwoFormOffAxis`
  (`ω_WP = ε dQ ∧ dP`), `two_smul_dPhi_wedge_dJ_eq_wpTwoFormOffAxis` (`ω_WP = 2 dΦ ∧ dJ`),
  `dPhi_wedge_dJNorm_eq_wpTwoFormOffAxis`, `orbit_loop_integral_anglePhi_rev` (`∮ dΦ = 2π`),
  `orbit_loop_integral_eps_dQ_rev` (`∮ ε dQ = 2 Q_+(T)`).
* Erratum 3 verification: `canonicalTwoFormOffAxis`,
  `canonicalTwoFormOffAxis_poissonBracket_Phi_J`, `wpTwoFormOffAxis_poissonBracket_Phi_J`,
  `wpTwoFormOffAxis_poissonBracket_J_Phi_ne_one`, `wpTwoFormOffAxis_poissonBracket_Phi_JNorm`.

## Source correspondence

* `RieSurfKin.tex:416-447` (eqs. (24)–(27)).

## Formalization notes

* Erratum 3 (`RieSurfKin.tex:438-439`): Defining `J = A_WP / (4π)` yields `ω_WP = 2 dΦ ∧ dJ`,
  whose induced Weil--Petersson Poisson bracket satisfies `|{J, Φ}_{ω_WP}| = 1/2 ≠ 1`, whereas
  the canonical form `ω_can = dΦ ∧ dJ = (1/2) ω_WP` (or the rescaled action `J_norm = 2 J`)
  gives `|{J, Φ}_{can}| = 1`.
-/

public section

noncomputable section

open Real Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1608_05340

/-! ### 1. Off-Axis Open Submanifold and Smooth Action--Angle Forms -/

section ActionAngleForms

/-- Open off-axis parameter region `𝒜 \ {α̃ = 0}` where `(Q, P)` and `(J, Φ)` are smooth. -/
def admissibleOffAxisSet : Set (ℝ × ℝ) := {q ∈ admissibleSet | tildeAlpha q.2 ≠ 0}
theorem admissibleOffAxisSet_def :
    admissibleOffAxisSet = {q : ℝ × ℝ | q ∈ admissibleSet ∧ tildeAlpha q.2 ≠ 0} := by rfl

theorem isOpen_admissibleOffAxisSet : IsOpen admissibleOffAxisSet :=
  isOpen_admissibleSet.inter (isOpen_ne.preimage (by
    rw [show (fun q : ℝ × ℝ ↦ tildeAlpha q.2) = fun q ↦ q.2 - Real.pi / 4 from
      funext fun q ↦ tildeAlpha_def q.2]; fun_prop))

/-- `admissibleOffAxisSet` as an open smooth 2-submanifold of `ℝ × ℝ`. -/
def admissibleOffAxisOpens : Opens (ℝ × ℝ) := ⟨admissibleOffAxisSet, isOpen_admissibleOffAxisSet⟩
theorem admissibleOffAxisOpens_coe :
    (admissibleOffAxisOpens : Set (ℝ × ℝ)) = admissibleOffAxisSet := by rfl
@[simp] theorem mem_admissibleOffAxisOpens_iff {q : ℝ × ℝ} :
    q ∈ admissibleOffAxisOpens ↔ q ∈ admissibleSet ∧ tildeAlpha q.2 ≠ 0 := by rfl

/-- Canonical open inclusion `admissibleOffAxisOpens → admissibleOpens`. -/
def offAxisIncl (x : admissibleOffAxisOpens) : admissibleOpens :=
  ⟨x.1, mem_admissibleOpens_iff.mpr (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
@[simp] theorem offAxisIncl_coe (x : admissibleOffAxisOpens) :
    (offAxisIncl x : ℝ × ℝ) = x.1 := by rfl
theorem contMDiff_offAxisIncl : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ offAxisIncl := by
  rw [← ContMDiff.subtypeVal_comp_iff]; exact contMDiff_subtype_val

/-- Canonical identification of `TangentSpace 𝓘(ℝ, ℝ × ℝ) x` on
`admissibleOffAxisOpens` with `ℝ²`. -/
def tangentVecOffAxis (x : admissibleOffAxisOpens) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x ≃L[ℝ] ℝ × ℝ :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) x).trans
    (NormedSpace.fromTangentSpace x.1)
theorem tangentVecOffAxis_def (x : admissibleOffAxisOpens) :
    tangentVecOffAxis x =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) x).trans
        (NormedSpace.fromTangentSpace x.1) := by rfl

private lemma tangentVec_mfderiv_offAxisIncl (x : admissibleOffAxisOpens)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    tangentVec (offAxisIncl x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) offAxisIncl x v) =
      tangentVecOffAxis x v := by
  have h := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
    (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (f := offAxisIncl) (A := id) rfl v
  rw [tangentVec_def, ContinuousLinearEquiv.trans_apply, h, mfderiv_id,
    ContinuousLinearMap.id_apply, tangentVecOffAxis_def, ContinuousLinearEquiv.trans_apply]; rfl

/-- Pullback of `wpTwoForm` along `offAxisIncl : admissibleOffAxisOpens → admissibleOpens`. -/
def wpTwoFormOffAxis : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens :=
  TauCeti.SmoothForm.mpullback offAxisIncl contMDiff_offAxisIncl wpTwoForm
theorem wpTwoFormOffAxis_def :
    wpTwoFormOffAxis =
      TauCeti.SmoothForm.mpullback offAxisIncl contMDiff_offAxisIncl wpTwoForm := by rfl

@[simp] theorem wpTwoFormOffAxis_apply (x : admissibleOffAxisOpens)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    wpTwoFormOffAxis.1 x ![v, w] = wpDensity x.1.1 x.1.2 *
      ((tangentVecOffAxis x v).1 * (tangentVecOffAxis x w).2 -
        (tangentVecOffAxis x w).1 * (tangentVecOffAxis x v).2) := by
  rw [wpTwoFormOffAxis_def, ← TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.eval₂_mpullback, wpTwoForm_eval₂, tangentVec_mfderiv_offAxisIncl,
    tangentVec_mfderiv_offAxisIncl, offAxisIncl_coe]

theorem wpTwoFormOffAxis_eval₂ (x : admissibleOffAxisOpens)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    TauCeti.SmoothBundleForm.eval₂ wpTwoFormOffAxis x v w = wpDensity x.1.1 x.1.2 *
      ((tangentVecOffAxis x v).1 * (tangentVecOffAxis x w).2 -
        (tangentVecOffAxis x w).1 * (tangentVecOffAxis x v).2) := by
  rw [TauCeti.SmoothBundleForm.eval₂_apply, wpTwoFormOffAxis_apply]

theorem wpTwoFormOffAxis_isSymplectic : wpTwoFormOffAxis.IsSymplectic := by
  refine ⟨TauCeti.SmoothForm.isClosed_of_finrank_le
    (by simp [Module.finrank_prod, Module.finrank_self]) _, ?_⟩
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro x v hv
  have hρ := wpDensity_ne_zero ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
  have h1 : wpDensity x.1.1 x.1.2 * (tangentVecOffAxis x v).1 = 0 := by
    simpa [wpTwoFormOffAxis_eval₂] using hv ((tangentVecOffAxis x).symm (0, 1))
  have h2 : wpDensity x.1.1 x.1.2 * (tangentVecOffAxis x v).2 = 0 := by
    simpa [wpTwoFormOffAxis_eval₂] using hv ((tangentVecOffAxis x).symm (1, 0))
  apply (tangentVecOffAxis x).injective; rw [map_zero]
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hρ) ((mul_eq_zero.mp h2).resolve_left hρ)

private lemma offAxis_a_sq_mem_Ioo {p : AdmissibleParam} (hp : tildeAlpha p.α ≠ 0) :
    PReg < perimVal p.a p.α ∧ p.a ^ 2 ∈ Set.Ioo (xMinus (tanhPerim (perimVal p.a p.α)))
      (xPlus (tanhPerim (perimVal p.a p.α))) := by
  have hP := (PReg_lt_perimVal_iff p).mpr (Or.inr fun h ↦
    hp (by rw [h, alphaReg_def, tildeAlpha_pi_div_four]))
  set T := tanhPerim (perimVal p.a p.α); have hT0 := tanhPerim_gt_TReg_of_lt hP
  have hsin_ne : Real.sin p.αt ≠ 0 := fun hs ↦ by
    have hαt : p.αt ≠ 0 := by rw [AdmissibleParam.αt_def]; exact hp
    rcases lt_or_gt_of_ne hαt with h | h
    · have h1 := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h)
        (by linarith [p.αt_gt, Real.pi_pos])
      rw [Real.sin_neg] at h1; linarith
    · linarith [Real.sin_pos_of_pos_of_lt_pi h (by linarith [p.αt_lt, Real.pi_pos])]
  have htan : 0 < Real.tan p.αt ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; exact sq_pos_iff.mpr (div_ne_zero hsin_ne p.cos_αt_pos.ne')
  have hprod : 0 < 2 * (p.a ^ 2 - xMinus T) * (xPlus T - p.a ^ 2) := by
    have hpoly : (2 + T ^ 2) * p.a ^ 2 - 2 * (p.a ^ 2) ^ 2 - 1 =
        2 * (p.a ^ 2 - xMinus T) * (xPlus T - p.a ^ 2) := by
      linear_combination -2 * (p.a ^ 2 * (xMinus_add_xPlus T) - xMinus_mul_xPlus hT0.le)
    have hpos := mul_pos (sub_pos.mpr (a_sq_lt_tanhPerim_sq p)) htan
    rw [tan_sq_αt_eq p] at hpos
    have hpos' := pos_of_mul_pos_right hpos (sq_nonneg _)
    dsimp only [T] at hpoly; rwa [← hpoly]
  have hx := a_sq_mem_Icc_xMinus_xPlus p
  exact ⟨hP, lt_of_le_of_ne hx.1 fun h ↦ by simp [← h] at hprod,
    lt_of_le_of_ne hx.2 fun h ↦ by simp [h] at hprod⟩

private lemma sheetSign_eventuallyEq_of_ne {α₀ : ℝ} (hα : tildeAlpha α₀ ≠ 0) :
    sheetSign =ᶠ[𝓝 α₀] fun _ ↦ sheetSign α₀ := by
  have hc : Continuous tildeAlpha :=
    (continuous_id.sub continuous_const).congr fun α ↦ (tildeAlpha_def α).symm
  rcases lt_or_gt_of_ne hα with h | h
  · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with α hq
    rw [sheetSign_of_neg hq, sheetSign_of_neg h]
  · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with α hq
    rw [sheetSign_of_pos hq, sheetSign_of_pos h]

private lemma contDiffAt_perimVal (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) (p.a, p.α) := by
  have hc : Real.cos (p.α - Real.pi / 4) ≠ 0 := by
    rw [← tildeAlpha_def, ← AdmissibleParam.αt_def]; exact p.cos_αt_pos.ne'
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bParam q.1 q.2) (p.a, p.α) := by
    simp_rw [bParam_def, tildeAlpha_def]
    exact ((contDiffAt_const.mul contDiffAt_fst).mul
      (contDiffAt_snd.sub contDiffAt_const).cos).inv
      (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' p.a_pos.ne') hc)
  have h1a : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  have h1b : 0 < 1 - bParam p.a p.α ^ 2 := by nlinarith [bParam_pos p, bParam_lt_one p]
  have hr : 0 < (1 - p.a ^ 2) ^ 2 + (1 - bParam p.a p.α ^ 2) ^ 2 := by positivity
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦
      (1 - q.1 ^ 2 * bParam q.1 q.2 ^ 2 +
        Real.sqrt ((1 - q.1 ^ 2) ^ 2 + (1 - bParam q.1 q.2 ^ 2) ^ 2)) /
          ((1 - q.1 ^ 2) * (1 - bParam q.1 q.2 ^ 2))) (p.a, p.α) := by
    fun_prop (disch := positivity)
  have hcosh : 1 < Real.cosh (perimVal p.a p.α / 8) :=
    Real.one_lt_cosh.mpr (div_pos (perimVal_pos p) (by norm_num)).ne'
  rw [cosh_perimVal_div_eight p] at hcosh
  exact (contDiffAt_const.mul ((Real.contDiffAt_arcosh hcosh).comp (p.a, p.α)
    harg)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ perimVal_def q.1 q.2)

private lemma contDiffAt_legendrePi_param {φ₀ k₀ ν₀ : ℝ} (hk : k₀ ^ 2 < 1) (hν : ν₀ < 1) :
    ContDiffAt ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ TauCeti.Real.legendrePi u.1 u.2.1 u.2.2)
      (φ₀, k₀, ν₀) := by
  let U : Set (ℝ × ℝ × ℝ) := {u | u.2.1 ^ 2 < 1 ∧ u.2.2 < 1}
  have hU : IsOpen U := (isOpen_lt ((continuous_pow 2).comp (continuous_fst.comp continuous_snd))
    continuous_const).inter (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
  let F : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun u s ↦ (1 - u.2.2 * Real.sin (u.1 * s) ^ 2)⁻¹ *
    (1 - u.2.1 ^ 2 * Real.sin (u.1 * s) ^ 2) ^ (-1 / 2 : ℝ) * u.1
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F.uncurry (U ×ˢ Set.uIcc (0 : ℝ) 1) := fun ⟨u, s⟩ ⟨hu, _⟩ ↦ by
    have hnu : 0 < 1 - u.2.2 * Real.sin (u.1 * s) ^ 2 := by
      rcases le_or_gt u.2.2 0 with h | h
      · nlinarith [sq_nonneg (Real.sin (u.1 * s))]
      · nlinarith [Real.sin_sq_le_one (u.1 * s), hu.2]
    have hku : 0 < 1 - u.2.1 ^ 2 * Real.sin (u.1 * s) ^ 2 := by
      nlinarith [sq_nonneg u.2.1, sq_nonneg (Real.sin (u.1 * s)),
        Real.sin_sq_le_one (u.1 * s), hu.1]
    have h1 : ContDiffAt ℝ ∞
        (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (1 - q.1.2.2 * Real.sin (q.1.1 * q.2) ^ 2)⁻¹) (u, s) := by
      fun_prop (disch := exact hnu.ne')
    have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        (1 - q.1.2.1 ^ 2 * Real.sin (q.1.1 * q.2) ^ 2) ^ (-1 / 2 : ℝ)) (u, s) :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        1 - q.1.2.1 ^ 2 * Real.sin (q.1.1 * q.2) ^ 2) (u, s)).rpow_const_of_ne hku.ne'
    exact ((h1.mul h2).mul (by fun_prop)).contDiffWithinAt
  have heq : ∀ u ∈ U, (∫ s in (0 : ℝ)..1, F u s) = TauCeti.Real.legendrePi u.1 u.2.1 u.2.2 := by
    intro u hu; rw [TauCeti.Real.legendrePi_def]
    simpa [F, mul_zero, mul_one] using intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ))
      (b := 1) (f := fun s ↦ u.1 * s) (f' := fun _ ↦ u.1)
      (g := fun θ ↦ (1 - u.2.2 * Real.sin θ ^ 2)⁻¹ *
        (1 - u.2.1 ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ))
      (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul u.1) continuous_const.continuousOn
      (TauCeti.Real.continuous_legendrePi_integrand hu.1 hu.2).continuousOn
  exact ((hF.parametric_intervalIntegral hU).contDiffAt
    (hU.mem_nhds ⟨hk, hν⟩)).congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds ⟨hk, hν⟩, fun u hu ↦ (heq u hu).symm⟩)

private lemma contDiffAt_QVarTrig_of_mem {θ₀ T₀ : ℝ} (hT0 : TReg < T₀) (hT1 : T₀ < 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ QVarTrig q.1 q.2) (θ₀, T₀) := by
  have hd := sub_pos.mpr (xMinus_lt_xPlus hT0)
  have h1T : 0 < 1 - T₀ ^ 2 := by nlinarith [lt_trans TReg_pos hT0]
  have hTxm := sq_sub_xMinus_pos hT0.le hT1; have h1xm := one_sub_xMinus_pos hT0.le hT1
  have hT2xm := sq_sub_two_xMinus_add_one_pos hT0.le hT1
  have hxm := (contDiffAt_xMinus_of_mem hT0).comp (θ₀, T₀) (contDiffAt_snd (E := ℝ) (F := ℝ))
  have hxp := (contDiffAt_xPlus_of_mem hT0).comp (θ₀, T₀) (contDiffAt_snd (E := ℝ) (F := ℝ))
  have hk_cd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ ellipticKMod q.2) (θ₀, T₀) := by
    simp_rw [ellipticKMod_def]; fun_prop (disch := positivity)
  have hν1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ ellipticNu1 q.2) (θ₀, T₀) := by
    simp_rw [ellipticNu1_def]; fun_prop (disch := positivity)
  have hν2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ ellipticNu2 q.2) (θ₀, T₀) := by
    simp_rw [ellipticNu2_def]; fun_prop (disch := positivity)
  have hk_lt := ellipticKMod_sq_lt_one hT0.le hT1
  have hF : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ TauCeti.Real.legendreF q.1 (ellipticKMod q.2))
      (θ₀, T₀) := by
    simpa [Function.comp_def, TauCeti.Real.legendrePi_zero_characteristic] using
      (contDiffAt_legendrePi_param (φ₀ := θ₀) hk_lt (by norm_num : (0 : ℝ) < 1)).comp (θ₀, T₀)
        (contDiffAt_fst.prodMk (hk_cd.prodMk (contDiffAt_const (c := (0 : ℝ)))))
  have hPi1 := (contDiffAt_legendrePi_param (φ₀ := θ₀) hk_lt
    (ellipticNu1_lt_one hT0.le hT1)).comp (θ₀, T₀) (contDiffAt_fst.prodMk (hk_cd.prodMk hν1))
  have hPi2 := (contDiffAt_legendrePi_param (φ₀ := θ₀) hk_lt
    (ellipticNu2_lt_one hT0.le hT1)).comp (θ₀, T₀) (contDiffAt_fst.prodMk (hk_cd.prodMk hν2))
  simp_rw [QVarTrig_def]; fun_prop (disch := positivity)

private lemma contDiffAt_QVar_of_mem {x₀ T₀ : ℝ} (hT0 : TReg < T₀) (hT1 : T₀ < 1)
    (hx : x₀ ∈ Set.Ioo (xMinus T₀) (xPlus T₀)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ QVar q.1 q.2) (x₀, T₀) := by
  have hd := sub_pos.mpr (xMinus_lt_xPlus hT0); have hu := div_pos (sub_pos.mpr hx.1) hd
  have hsq : Real.sqrt ((x₀ - xMinus T₀) / (xPlus T₀ - xMinus T₀)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hd]; linarith [hx.2]
  have hxm := (contDiffAt_xMinus_of_mem hT0).comp (x₀, T₀) (contDiffAt_snd (E := ℝ) (F := ℝ))
  have hxp := (contDiffAt_xPlus_of_mem hT0).comp (x₀, T₀) (contDiffAt_snd (E := ℝ) (F := ℝ))
  have harg_cd : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ ↦ Real.sqrt ((q.1 - xMinus q.2) / (xPlus q.2 - xMinus q.2))) (x₀, T₀) := by
    fun_prop (disch := positivity)
  have harc_cd : ContDiffAt ℝ ∞ Real.arcsin
      (Real.sqrt ((x₀ - xMinus T₀) / (xPlus T₀ - xMinus T₀))) :=
    Real.contDiffAt_arcsin
      (by linarith [Real.sqrt_nonneg ((x₀ - xMinus T₀) / (xPlus T₀ - xMinus T₀))]) hsq.ne
  have hamp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ ellipticAmp q.1 q.2) (x₀, T₀) := by
    refine (harc_cd.comp (x₀, T₀) harg_cd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ ?_)
    exact ellipticAmp_def q.1 q.2
  exact ((contDiffAt_QVarTrig_of_mem hT0 hT1).comp (x₀, T₀)
    (hamp.prodMk contDiffAt_snd)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [Function.comp_def]; rw [QVar_def, QVarTrig_def])

private lemma contDiffAt_QPlus_of_mem {T₀ : ℝ} (hT0 : TReg < T₀) (hT1 : T₀ < 1) :
    ContDiffAt ℝ ∞ QPlus T₀ := by
  refine ((contDiffAt_QVarTrig_of_mem (θ₀ := Real.pi / 2) hT0 hT1).comp T₀
    ((contDiffAt_const (c := Real.pi / 2)).prodMk contDiffAt_id)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hT0] with T hT
  dsimp only [Function.comp_def]; exact QPlus_eq_QVarTrig hT

private lemma offAxis_bounds (x : admissibleOffAxisOpens) :
    PReg < perimVal x.1.1 x.1.2 ∧ x.1.1 ^ 2 ∈
      Set.Ioo (xMinus (tanhPerim (perimVal x.1.1 x.1.2)))
        (xPlus (tanhPerim (perimVal x.1.1 x.1.2))) :=
  offAxis_a_sq_mem_Ioo (p := ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩)
    (mem_admissibleOffAxisOpens_iff.mp x.2).2
private lemma contMDiff_offAxis {g : ℝ × ℝ → ℝ}
    (hg : ∀ x : admissibleOffAxisOpens, ContDiffAt ℝ ∞ g x.1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun x : admissibleOffAxisOpens ↦ g x.1) := fun x ↦
  contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr (hg x))
private lemma contDiffAt_sheetSign_snd (x : admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ sheetSign q.2) x.1 :=
  contDiffAt_const.congr_of_eventuallyEq
    ((sheetSign_eventuallyEq_of_ne (mem_admissibleOffAxisOpens_iff.mp x.2).2).comp_tendsto
      continuous_snd.continuousAt)
private lemma contDiffAt_P_offAxis (x : admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) x.1 :=
  contDiffAt_perimVal ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
private lemma contDiffAt_Q_offAxis (x : admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ QVar (q.1 ^ 2) (tanhPerim (perimVal q.1 q.2))) x.1 :=
  (contDiffAt_QVar_of_mem (tanhPerim_gt_TReg_of_lt (offAxis_bounds x).1)
    (tanhPerim_lt_one_of_real _) (offAxis_bounds x).2).comp
    (f := fun q : ℝ × ℝ ↦ (q.1 ^ 2, tanhPerim (perimVal q.1 q.2))) x.1
    ((contDiffAt_fst.pow 2).prodMk ((contDiffAt_tanhPerim _).comp x.1 (contDiffAt_P_offAxis x)))
private lemma contDiffAt_J_offAxis (x : admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ actionJ (perimVal q.1 q.2)) x.1 :=
  (((contDiffOn_areaWP.contDiffAt (isOpen_Ioi.mem_nhds (offAxis_bounds x).1)).div_const
    (4 * Real.pi)).congr_of_eventuallyEq (Filter.Eventually.of_forall actionJ_def)).comp
    (f := fun q : ℝ × ℝ ↦ perimVal q.1 q.2) x.1 (contDiffAt_P_offAxis x)
private lemma contDiffAt_Phi_offAxis (x : admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ anglePhi q.1 q.2) x.1 := by
  have hT0 := tanhPerim_gt_TReg_of_lt (offAxis_bounds x).1
  have hT1 := tanhPerim_lt_one_of_real (perimVal x.1.1 x.1.2)
  have hQp := (contDiffAt_QPlus_of_mem hT0 hT1).comp (f := fun q : ℝ × ℝ ↦ tanhPerim
    (perimVal q.1 q.2)) x.1 ((contDiffAt_tanhPerim _).comp x.1 (contDiffAt_P_offAxis x))
  exact (((contDiffAt_const.mul (contDiffAt_sheetSign_snd x)).mul
    (contDiffAt_Q_offAxis x)).div hQp (QPlus_pos hT0 hT1).ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ anglePhi_def q.1 q.2)

/-- Smooth locally constant sheet sign `ε = sign(α̃)` on `admissibleOffAxisOpens`. -/
def sheetSignFun : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯ :=
  ⟨fun x ↦ sheetSign x.1.2, contMDiff_offAxis contDiffAt_sheetSign_snd⟩
/-- Smooth perimeter function `P` on `admissibleOffAxisOpens`. -/
def PForm : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯ :=
  ⟨fun x ↦ perimVal x.1.1 x.1.2, contMDiff_offAxis contDiffAt_P_offAxis⟩
/-- Smooth canonical position `Q` on `admissibleOffAxisOpens`. -/
def QForm : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯ :=
  ⟨fun x ↦ QVar (x.1.1 ^ 2) (tanhPerim (perimVal x.1.1 x.1.2)),
    contMDiff_offAxis contDiffAt_Q_offAxis⟩
/-- Smooth action variable `J` on `admissibleOffAxisOpens`. -/
def JForm : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯ :=
  ⟨fun x ↦ actionJ (perimVal x.1.1 x.1.2), contMDiff_offAxis contDiffAt_J_offAxis⟩
/-- Smooth normalized action variable `J_norm = 2 J` on `admissibleOffAxisOpens`. -/
def JNormForm : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯ :=
  ⟨fun x ↦ actionJNorm (perimVal x.1.1 x.1.2), contMDiff_offAxis fun x ↦
    (contDiffAt_const.mul (contDiffAt_J_offAxis x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ actionJNorm_def (perimVal q.1 q.2))⟩
/-- Smooth angle variable `Φ` on `admissibleOffAxisOpens`. -/
def PhiForm : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯ :=
  ⟨fun x ↦ anglePhi x.1.1 x.1.2, contMDiff_offAxis contDiffAt_Phi_offAxis⟩

@[simp] theorem sheetSignFun_apply (x : admissibleOffAxisOpens) :
    sheetSignFun x = sheetSign x.1.2 := by rfl
@[simp] theorem PForm_apply (x : admissibleOffAxisOpens) :
    PForm x = perimVal x.1.1 x.1.2 := by rfl
@[simp] theorem QForm_apply (x : admissibleOffAxisOpens) :
    QForm x = QVar (x.1.1 ^ 2) (tanhPerim (perimVal x.1.1 x.1.2)) := by rfl
@[simp] theorem JForm_apply (x : admissibleOffAxisOpens) :
    JForm x = actionJ (perimVal x.1.1 x.1.2) := by rfl
@[simp] theorem JNormForm_apply (x : admissibleOffAxisOpens) :
    JNormForm x = actionJNorm (perimVal x.1.1 x.1.2) := by rfl
@[simp] theorem PhiForm_apply (x : admissibleOffAxisOpens) :
    PhiForm x = anglePhi x.1.1 x.1.2 := by rfl

/-- Differential 1-form `dQ` on `admissibleOffAxisOpens`. -/
def dQ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction QForm)
/-- Differential 1-form `dP` on `admissibleOffAxisOpens`. -/
def dP : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction PForm)
/-- Differential 1-form `dJ` on `admissibleOffAxisOpens`. -/
def dJ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction JForm)
/-- Differential 1-form `dJ_norm` on `admissibleOffAxisOpens`. -/
def dJNorm : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction JNormForm)
/-- Differential 1-form `dΦ` on `admissibleOffAxisOpens`. -/
def dPhi : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction PhiForm)

theorem dQ_def :
    dQ = TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction QForm) := by rfl
theorem dP_def :
    dP = TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction PForm) := by rfl
theorem dJ_def :
    dJ = TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction JForm) := by rfl
theorem dJNorm_def :
    dJNorm = TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction JNormForm) := by rfl
theorem dPhi_def :
    dPhi = TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction PhiForm) := by rfl

end ActionAngleForms

/-! ### 2. Symplectic Two-Form Identities, Orbit Loop `∮ dΦ = 2π`, and Erratum 3 -/

section SymplecticAndErratum3

private lemma clm_prod_apply (L : (ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ) :
    L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
  have hv : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma mextDeriv_offAxis_apply
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯) {g : ℝ × ℝ → ℝ}
    (hg : ∀ x : admissibleOffAxisOpens, f x = g x.1) {x : admissibleOffAxisOpens}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt g L x.1) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction f)).1 x ![v] =
      L (tangentVecOffAxis x v) := by
  have hf_eq : (fun y ↦ (TauCeti.SmoothForm.ofFunction f).1 y 0) = g ∘ Subtype.val := by
    rw [TauCeti.SmoothForm.ofFunction_apply_zero]; exact funext hg
  rw [TauCeti.mextDerivₗ_zero_apply, hf_eq, mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply, show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g x.1 v =
      mvfderiv 𝓘(ℝ, ℝ × ℝ) g x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) by
      rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply],
    TauCeti.mvfderiv_eq_fderiv_apply, hL.fderiv]
  exact congrArg L (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _).symm

private lemma tan_artanh_deriv_alg {a c t s : ℝ} (hs2 : s ^ 2 = 2 * a ^ 2 - 1)
    (htan : c ^ 2 * t ^ 2 = 1 - c ^ 2) (h1a : 1 - a ^ 2 ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0)
    (h1u : 1 - (t / s) ^ 2 ≠ 0) :
    (8 * a / ((1 - a ^ 2) * s)) * ((1 - (t / s) ^ 2)⁻¹ * ((1 / c ^ 2) / s)) =
      8 * a / ((1 - a ^ 2) * (2 * a ^ 2 * c ^ 2 - 1)) := by
  have hid : (1 - (t / s) ^ 2) * c ^ 2 * s * s = 2 * a ^ 2 * c ^ 2 - 1 := by
    calc (1 - (t / s) ^ 2) * c ^ 2 * s * s = (s ^ 2 - t ^ 2) * c ^ 2 := by field_simp [hs]
      _ = 2 * a ^ 2 * c ^ 2 - 1 := by linear_combination c ^ 2 * hs2 - htan
  rw [← hid]; have hden : 2 * a ^ 2 * c ^ 2 - 1 ≠ 0 := by rw [← hid]; positivity
  field_simp [h1a, hs, hc, h1u, hden]

private lemma sheetSign_mul_jacobian_eq_wpDensity (x : admissibleOffAxisOpens) :
    let p : AdmissibleParam := ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
    let T := tanhPerim (perimVal p.a p.α)
    let qx := (1 - T ^ 2) / (4 * Real.sqrt (2 * (p.a ^ 2 - xMinus T) * (xPlus T - p.a ^ 2)) *
        Real.sqrt (T ^ 2 - p.a ^ 2)) *
      (1 / (1 - T ^ 2) - 1 / (1 - p.a ^ 2) + 1 / (T ^ 2 - 2 * p.a ^ 2 + 1))
    sheetSign p.α * (2 * p.a * qx *
      fderiv ℝ (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) x.1 (0, 1)) = wpDensity p.a p.α := by
  intro p T qx; have hα_ne : tildeAlpha p.α ≠ 0 := (mem_admissibleOffAxisOpens_iff.mp x.2).2
  obtain ⟨hP, hx_oo⟩ := offAxis_a_sq_mem_Ioo (p := p) hα_ne
  set s2 := Real.sqrt (2 * p.a ^ 2 - 1); set K := 8 * p.a / ((1 - p.a ^ 2) * s2)
  have hd_P : HasDerivAt (fun α ↦ perimVal x.1.1 α)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) x.1 (0, 1)) x.1.2 := by
    simpa [Function.comp_def] using
      ((contDiffAt_P_offAxis x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x.1.2
        ((hasDerivAt_const x.1.2 x.1.1).prodMk (hasDerivAt_id' x.1.2))
  have h_area : HasDerivAt (fun α ↦ K * Real.artanh (Real.tan (tildeAlpha α) / s2))
      ((p.a * sheetSign p.α) *
        (2 * qx * fderiv ℝ (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) x.1 (0, 1))) p.α := by
    refine (((hasDerivAt_areaWPIntegrand_P hP hx_oo).comp p.α hd_P).const_mul
      (p.a * sheetSign p.α)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_admissibleOffAxisSet.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds x.2,
      sheetSign_eventuallyEq_of_ne hα_ne] with α ⟨ha_adm, _⟩ hss
    have h_id := artanh_tan_div_eq_sheetSign_mul_arcosh_fFunc ⟨p.a, α, ha_adm⟩
    dsimp only [Function.comp_def]; rw [AdmissibleParam.αt_def] at h_id
    rw [areaWPIntegrand_def, ← hss, h_id]; dsimp [K, s2]; ring
  have h2x1 : 0 < 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
  have hcos_ne := p.cos_αt_pos.ne'
  have htan_mem : Real.tan p.αt / s2 ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine abs_lt.mp ?_; rw [← sq_lt_one_iff_abs_lt_one, div_pow, Real.sq_sqrt h2x1.le,
      div_lt_one h2x1, Real.tan_eq_sin_div_cos, div_pow, div_lt_iff₀ (sq_pos_of_pos p.cos_αt_pos)]
    linarith [Real.sin_sq_add_cos_sq p.αt, p.two_mul_a_sq_mul_cos_sq_sub_one_pos]
  have htan_d : HasDerivAt (fun α ↦ Real.tan (tildeAlpha α)) (1 / Real.cos p.αt ^ 2) p.α := by
    simpa [Function.comp_def, ← AdmissibleParam.αt_def] using
      (Real.hasDerivAt_tan (by rwa [← AdmissibleParam.αt_def])).comp p.α
        (((hasDerivAt_id p.α).sub_const (Real.pi / 4)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall tildeAlpha_def))
  have h_tan_d : HasDerivAt (fun α ↦ K * Real.artanh (Real.tan (tildeAlpha α) / s2))
      (wpDensity p.a p.α) p.α := by
    refine (((htan_d.div_const s2).artanh (by rwa [← AdmissibleParam.αt_def])).const_mul
      K).congr_deriv ?_
    rw [wpDensity_def, ← AdmissibleParam.αt_def]
    have hct : Real.cos p.αt ^ 2 * Real.tan p.αt ^ 2 = 1 - Real.cos p.αt ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos_ne]
      linear_combination Real.sin_sq_add_cos_sq p.αt
    exact tan_artanh_deriv_alg (Real.sq_sqrt h2x1.le) hct (by nlinarith [p.a_pos, p.a_lt_one])
      (Real.sqrt_pos.mpr h2x1).ne' hcos_ne (by nlinarith [htan_mem.1, htan_mem.2])
  linarith [h_area.unique h_tan_d]

/-- **Canonical symplectic form identity (`RieSurfKin.tex`, eq. (24))**:
`ω_WP = ε dQ ∧ dP` on `admissibleOffAxisOpens`. -/
theorem sheetSignFun_smul_dQ_wedge_dP_eq_wpTwoFormOffAxis :
    TauCeti.SmoothForm.funSMulₗ sheetSignFun (TauCeti.SmoothForm.wedge dQ dP) =
      wpTwoFormOffAxis := by
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.coe_funSMulₗ]
  dsimp only; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, sheetSignFun_apply,
    ← TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.eval₂_wedge_one_one,
    wpTwoFormOffAxis_eval₂]
  let p : AdmissibleParam := ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
  obtain ⟨hP, hx_oo⟩ := offAxis_a_sq_mem_Ioo (p := p) (mem_admissibleOffAxisOpens_iff.mp x.2).2
  have hQ_diff := ((contDiffAt_QVar_of_mem (tanhPerim_gt_TReg_of_lt hP)
    (tanhPerim_lt_one_of_real _) hx_oo)).differentiableAt (by simp)
  have hP_diff := (contDiffAt_P_offAxis x).differentiableAt (by simp)
  let L_Q := fderiv ℝ (fun q : ℝ × ℝ ↦ QVar q.1 q.2) (p.a ^ 2, tanhPerim (perimVal p.a p.α))
  let L_P := fderiv ℝ (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) x.1
  have hL_Q10 := (show HasDerivAt (fun y ↦ QVar y (tanhPerim (perimVal p.a p.α)))
      (L_Q (1, 0)) (p.a ^ 2) by
    simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt
      (f := fun y ↦ (y, tanhPerim (perimVal p.a p.α))) (p.a ^ 2) hQ_diff.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' (p.a ^ 2)) (hasDerivAt_const (p.a ^ 2) _))).unique
    (hasDerivAt_QVar_x (tanhPerim_gt_TReg_of_lt hP) (tanhPerim_lt_one_of_real _) hx_oo)
  have hx_sq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.a) • ContinuousLinearMap.fst ℝ ℝ ℝ) x.1 := by
    simpa [p] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2
  have hQ_fderiv := hQ_diff.hasFDerivAt.comp x.1 (hx_sq.prodMk
    ((hasDerivAt_tanhPerim (perimVal p.a p.α)).comp_hasFDerivAt x.1 hP_diff.hasFDerivAt))
  have hdQ (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      dQ.1 x ![u] = (2 * p.a * L_Q (1, 0)) * (tangentVecOffAxis x u).1 +
        ((1 - tanhPerim (perimVal p.a p.α) ^ 2) / 16) * L_Q (0, 1) *
          L_P (tangentVecOffAxis x u) := by
    rw [dQ_def, mextDeriv_offAxis_apply QForm (fun _ ↦ by simp) hQ_fderiv u,
      ContinuousLinearMap.comp_apply, clm_prod_apply L_Q]
    simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul]; ring
  have hdP (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) : dP.1 x ![u] = L_P (tangentVecOffAxis x u) :=
    mextDeriv_offAxis_apply PForm (fun _ ↦ by simp) hP_diff.hasFDerivAt u
  rw [hdQ v, hdQ w, hdP v, hdP w, clm_prod_apply L_P (tangentVecOffAxis x v),
    clm_prod_apply L_P (tangentVecOffAxis x w)]
  have hjac := sheetSign_mul_jacobian_eq_wpDensity x
  dsimp only [p] at hjac; rw [← hL_Q10] at hjac
  linear_combination ((tangentVecOffAxis x v).1 * (tangentVecOffAxis x w).2 -
    (tangentVecOffAxis x w).1 * (tangentVecOffAxis x v).2) * hjac

/-- **Action--angle symplectic form identity (`RieSurfKin.tex:438`)**:
`2 dΦ ∧ dJ = ω_WP` on `admissibleOffAxisOpens`. -/
theorem two_smul_dPhi_wedge_dJ_eq_wpTwoFormOffAxis :
    (2 : ℝ) • TauCeti.SmoothForm.wedge dPhi dJ = wpTwoFormOffAxis := by
  rw [← sheetSignFun_smul_dQ_wedge_dP_eq_wpTwoFormOffAxis]
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [TauCeti.SmoothBundleForm.eval₂_apply, SetLike.val_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.eval₂_wedge_one_one, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.coe_funSMulₗ]
  dsimp only; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, sheetSignFun_apply,
    ← TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.eval₂_wedge_one_one]
  have hα_ne : tildeAlpha x.1.2 ≠ 0 := (mem_admissibleOffAxisOpens_iff.mp x.2).2
  obtain ⟨hP, _⟩ := offAxis_a_sq_mem_Ioo
    (p := ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩) hα_ne
  set P₀ := perimVal x.1.1 x.1.2; set T₀ := tanhPerim P₀
  have hT0 := tanhPerim_gt_TReg_of_lt hP
  have hQp_ne : QPlus T₀ ≠ 0 := (QPlus_pos hT0 (tanhPerim_lt_one_of_real P₀)).ne'
  have hP_diff := (contDiffAt_P_offAxis x).differentiableAt (by simp)
  have hQ_diff := (contDiffAt_Q_offAxis x).differentiableAt (by simp)
  let c_Qp := deriv (fun P ↦ (QPlus (tanhPerim P))⁻¹) P₀
  have hQp_inv_fd := ((((contDiffAt_QPlus_of_mem hT0 (tanhPerim_lt_one_of_real P₀)).comp P₀
    (contDiffAt_tanhPerim P₀)).inv hQp_ne).differentiableAt
    (by simp)).hasDerivAt.comp_hasFDerivAt x.1 hP_diff.hasFDerivAt
  have hPhi_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ anglePhi q.1 q.2)
      ((Real.pi * sheetSign x.1.2) • ((QPlus T₀)⁻¹ •
        fderiv ℝ (fun q : ℝ × ℝ ↦ QVar (q.1 ^ 2) (tanhPerim (perimVal q.1 q.2))) x.1 +
        QVar (x.1.1 ^ 2) T₀ • (c_Qp • fderiv ℝ (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) x.1)))
      x.1 := by
    refine (((hQp_inv_fd.mul hQ_diff.hasFDerivAt).const_mul
      (Real.pi * sheetSign x.1.2)).congr_of_eventuallyEq ?_).congr_fderiv
      (by simp only [Function.comp_def, Pi.inv_apply, c_Qp]; rfl)
    filter_upwards [(sheetSign_eventuallyEq_of_ne hα_ne).comp_tendsto
      (continuous_snd.continuousAt (x := x.1))] with q hq
    dsimp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply] at hq ⊢
    rw [anglePhi_def, hq]; ring
  have hdJ (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      dJ.1 x ![u] = (QPlus T₀ / (2 * Real.pi)) * dP.1 x ![u] := by
    rw [dJ_def, dP_def, mextDeriv_offAxis_apply JForm (fun _ ↦ by simp)
      ((hasDerivAt_actionJ hP).comp_hasFDerivAt x.1 hP_diff.hasFDerivAt) u,
      mextDeriv_offAxis_apply PForm (fun _ ↦ by simp) hP_diff.hasFDerivAt u,
      smul_apply, smul_eq_mul]
  have hdPhi (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      dPhi.1 x ![u] = (Real.pi * sheetSign x.1.2 / QPlus T₀) * dQ.1 x ![u] +
        (Real.pi * sheetSign x.1.2 * QVar (x.1.1 ^ 2) T₀ * c_Qp) * dP.1 x ![u] := by
    rw [dPhi_def, dQ_def, dP_def, mextDeriv_offAxis_apply PhiForm (fun _ ↦ by simp) hPhi_fd u,
      mextDeriv_offAxis_apply QForm (fun _ ↦ by simp) hQ_diff.hasFDerivAt u,
      mextDeriv_offAxis_apply PForm (fun _ ↦ by simp) hP_diff.hasFDerivAt u]
    simp only [smul_apply, add_apply, smul_eq_mul]; ring
  rw [hdJ v, hdJ w, hdPhi v, hdPhi w]; field_simp [hQp_ne, Real.pi_ne_zero]; ring

theorem dPhi_wedge_dJNorm_eq_wpTwoFormOffAxis :
    TauCeti.SmoothForm.wedge dPhi dJNorm = wpTwoFormOffAxis := by
  have h0 : TauCeti.SmoothForm.ofFunction JNormForm =
      (2 : ℝ) • TauCeti.SmoothForm.ofFunction JForm := by
    apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
    simp [TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply, actionJNorm_def]
  rw [dJNorm_def, h0, map_smul, ← dJ_def, LinearMap.map_smul,
    two_smul_dPhi_wedge_dJ_eq_wpTwoFormOffAxis]

private lemma orbitA_sq_eq_orbitXTrig_pos {T φ : ℝ} (hT0 : TReg < T) (hT1 : T < 1) :
    orbitA T φ ^ 2 = orbitXTrig ((Real.pi - φ) / 2) T := by
  rw [orbitA_sq hT0.le hT1, orbitXTrig_def, xMinus_def, xPlus_def,
    show (Real.pi - φ) / 2 = Real.pi / 2 - φ / 2 by ring, Real.sin_pi_div_two_sub,
    Real.cos_sq, show 2 * (φ / 2) = φ by ring]; ring
private lemma orbitA_sq_eq_orbitXTrig_neg {T φ : ℝ} (hT0 : TReg < T) (hT1 : T < 1) :
    orbitA T φ ^ 2 = orbitXTrig ((φ - Real.pi) / 2) T := by
  rw [orbitA_sq hT0.le hT1, orbitXTrig_def, xMinus_def, xPlus_def,
    show (φ - Real.pi) / 2 = φ / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two,
    neg_sq, Real.cos_sq, show 2 * (φ / 2) = φ by ring]; ring
private lemma orbitTildeAlphaCorr_pos_of_Ioo {T φ : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) : 0 < orbitTildeAlphaCorr T φ := by
  rw [orbitTildeAlphaCorr_def, Real.arctan_pos,
    show 3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) =
      4 * (T ^ 2 - orbitA T φ ^ 2) by rw [orbitA_sq hT0.le hT1 φ]; ring]
  have hTx := sub_pos.mpr (orbitA_sq_lt_sq hT0.le hT1 φ); have hT_pos := lt_trans TReg_pos hT0
  have hd := Real.sqrt_pos.mpr (sub_pos.mpr (eight_lt_two_add_sq_sq hT0))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2; positivity
private lemma orbitTildeAlphaCorr_neg_of_Ioo {T φ : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hφ : φ ∈ Set.Ioo Real.pi (2 * Real.pi)) : orbitTildeAlphaCorr T φ < 0 := by
  rw [orbitTildeAlphaCorr_def, Real.arctan_lt_zero,
    show 3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) =
      4 * (T ^ 2 - orbitA T φ ^ 2) by rw [orbitA_sq hT0.le hT1 φ]; ring]
  have hTx := sub_pos.mpr (orbitA_sq_lt_sq hT0.le hT1 φ); have hT_pos := lt_trans TReg_pos hT0
  have hd := Real.sqrt_pos.mpr (sub_pos.mpr (eight_lt_two_add_sq_sq hT0))
  have hsin : Real.sin φ < 0 := by
    have h1 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ.1) (by linarith [hφ.2])
    rw [Real.sin_sub_pi] at h1; linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hsin) (by positivity)
private lemma continuous_deriv_QVarTrig {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) :
    Continuous (deriv fun θ ↦ QVarTrig θ T) := by
  rw [show deriv (fun θ ↦ QVarTrig θ T) = fun θ ↦ (Real.sqrt 2 / 4) *
      ((T ^ 2 - orbitXTrig θ T) ^ 2 + (1 - orbitXTrig θ T) ^ 2) /
        (Real.sqrt (T ^ 2 - orbitXTrig θ T) * (1 - orbitXTrig θ T) *
          (T ^ 2 - 2 * orbitXTrig θ T + 1)) from
    funext fun θ ↦ (hasDerivAt_QVarTrig hT0.le hT1 θ).deriv]
  have hco : Continuous (fun θ ↦ orbitXTrig θ T) := by simp_rw [orbitXTrig_def]; fun_prop
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  have h1T : 0 < 1 - T ^ 2 := by nlinarith [lt_trans TReg_pos hT0]
  have hx_cc := orbitXTrig_mem_Icc (T := T) θ
  have h1x : 0 < 1 - orbitXTrig θ T := by linarith [hx_cc.2, xPlus_lt_one hT0.le hT1]
  have hTx : 0 < T ^ 2 - orbitXTrig θ T := by linarith [hx_cc.2, xPlus_lt_sq hT0.le hT1]
  have hT2x : 0 < T ^ 2 - 2 * orbitXTrig θ T + 1 := by linarith
  fun_prop (disch := positivity)
private lemma hasDerivAt_qvarTrig_affine {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (c a s φ : ℝ) :
    HasDerivAt (fun ψ ↦ c * QVarTrig (a + s * ψ) T)
      (c * (deriv (fun θ ↦ QVarTrig θ T) (a + s * φ) * s)) φ := by
  have hθ : HasDerivAt (fun ψ ↦ a + s * ψ) s φ :=
    ((hasDerivAt_const φ a).fun_add ((hasDerivAt_id φ).const_mul s)).congr_deriv (by ring)
  exact ((hasDerivAt_QVarTrig hT0 hT1 (a + s * φ)).differentiableAt.hasDerivAt.comp φ
    hθ).const_mul c
private lemma tanhPerim_perimVal_orbit {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) (ψ : ℝ) :
    tanhPerim (perimVal (orbitA T ψ) (orbitAlphaCorr T ψ)) = T := by
  rw [perimVal_orbit hT0.le hT1 ψ, tanhPerim_def,
    show 16 * Real.artanh T / 16 = Real.artanh T by ring,
    Real.tanh_artanh ⟨by linarith [TReg_pos, hT0], hT1⟩]

/-- **Signed angle loop integral (`RieSurfKin.tex`, eq. (27))**: along an isoperimetric orbit
with `P > P_reg`, the total signed increment of `Φ` as `φ` traverses `[0, 2π]` is `-2π`. -/
theorem orbit_loop_integral_anglePhi {P : ℝ} (hP : PReg < P) :
    (∫ φ in (0 : ℝ)..Real.pi,
        deriv (fun ψ ↦ anglePhi (orbitA (tanhPerim P) ψ) (orbitAlphaCorr (tanhPerim P) ψ)) φ) +
      (∫ φ in Real.pi..(2 * Real.pi),
        deriv (fun ψ ↦ anglePhi (orbitA (tanhPerim P) ψ) (orbitAlphaCorr (tanhPerim P) ψ)) φ) =
      -(2 * Real.pi) := by
  set T := tanhPerim P; have hT0 := tanhPerim_gt_TReg_of_lt hP
  have hT1 := tanhPerim_lt_one_of_real P; have hQp_ne : QPlus T ≠ 0 := (QPlus_pos hT0 hT1).ne'
  let f₁ : ℝ → ℝ := fun φ ↦ (Real.pi / QPlus T) * QVarTrig (Real.pi / 2 + -(1 / 2) * φ) T
  let f₂ : ℝ → ℝ := fun φ ↦ (-(Real.pi / QPlus T)) * QVarTrig (-(Real.pi / 2) + 1 / 2 * φ) T
  have hf₁ (φ : ℝ) := hasDerivAt_qvarTrig_affine (T := T) hT0.le hT1
    (Real.pi / QPlus T) (Real.pi / 2) (-(1 / 2)) φ
  have hf₂ (φ : ℝ) := hasDerivAt_qvarTrig_affine (T := T) hT0.le hT1
    (-(Real.pi / QPlus T)) (-(Real.pi / 2)) (1 / 2) φ
  have heq₁ : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      deriv (fun ψ ↦ anglePhi (orbitA T ψ) (orbitAlphaCorr T ψ)) φ = deriv f₁ φ := fun φ hφ ↦
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds hφ] with ψ hψ
      have hss : sheetSign (orbitAlphaCorr T ψ) = 1 := sheetSign_of_pos
        (by simpa [tildeAlpha_orbitAlphaCorr] using orbitTildeAlphaCorr_pos_of_Ioo hT0 hT1 hψ)
      rw [anglePhi_def, tanhPerim_perimVal_orbit hT0 hT1 ψ, hss, mul_one,
        orbitA_sq_eq_orbitXTrig_pos hT0 hT1,
        QVar_orbitXTrig hT0 ⟨by linarith [hψ.2], by linarith [hψ.1]⟩,
        show (Real.pi - ψ) / 2 = Real.pi / 2 + -(1 / 2) * ψ by ring]
      dsimp [f₁]; ring)
  have heq₂ : ∀ φ ∈ Set.Ioo Real.pi (2 * Real.pi),
      deriv (fun ψ ↦ anglePhi (orbitA T ψ) (orbitAlphaCorr T ψ)) φ = deriv f₂ φ := fun φ hφ ↦
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds hφ] with ψ hψ
      have hss : sheetSign (orbitAlphaCorr T ψ) = -1 := sheetSign_of_neg
        (by simpa [tildeAlpha_orbitAlphaCorr] using orbitTildeAlphaCorr_neg_of_Ioo hT0 hT1 hψ)
      rw [anglePhi_def, tanhPerim_perimVal_orbit hT0 hT1 ψ, hss, mul_neg_one,
        orbitA_sq_eq_orbitXTrig_neg hT0 hT1,
        QVar_orbitXTrig hT0 ⟨by linarith [hψ.1], by linarith [hψ.2]⟩,
        show (ψ - Real.pi) / 2 = -(Real.pi / 2) + 1 / 2 * ψ by ring]
      dsimp [f₂]; ring)
  have hc := continuous_deriv_QVarTrig hT0 hT1
  rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
      (fun φ hφ ↦ (heq₁ φ hφ).trans (hf₁ φ).deriv),
    intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos])
      (fun φ hφ ↦ (heq₂ φ hφ).trans (hf₂ φ).deriv),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hf₁ φ)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hf₂ φ)
      (Continuous.intervalIntegrable (by fun_prop) Real.pi (2 * Real.pi))]
  have hQpi : QVarTrig (Real.pi / 2) T = QPlus T := (QPlus_eq_QVarTrig hT0).symm
  rw [show Real.pi / 2 + -(1 / 2) * Real.pi = 0 by ring,
    show Real.pi / 2 + -(1 / 2) * 0 = Real.pi / 2 by ring,
    show -(Real.pi / 2) + 1 / 2 * (2 * Real.pi) = Real.pi / 2 by ring,
    show -(Real.pi / 2) + 1 / 2 * Real.pi = 0 by ring, QVarTrig_zero, hQpi]
  field_simp [hQp_ne]; ring

/-- With the source's branch orientation (`x_- → x_+` on `ε = +1` and `x_+ → x_-` on `ε = -1`),
the loop integral of `dΦ` is `+2π` (`RieSurfKin.tex`, eq. (27)). -/
theorem orbit_loop_integral_anglePhi_rev {P : ℝ} (hP : PReg < P) :
    (∫ φ in Real.pi..(0 : ℝ),
        deriv (fun ψ ↦ anglePhi (orbitA (tanhPerim P) ψ) (orbitAlphaCorr (tanhPerim P) ψ)) φ) +
      (∫ φ in (2 * Real.pi)..Real.pi,
        deriv (fun ψ ↦ anglePhi (orbitA (tanhPerim P) ψ) (orbitAlphaCorr (tanhPerim P) ψ)) φ) =
      2 * Real.pi := by
  rw [intervalIntegral.integral_symm 0 Real.pi,
    intervalIntegral.integral_symm Real.pi (2 * Real.pi)]
  linarith [orbit_loop_integral_anglePhi hP]

/-- **Isoperimetric loop integral (`RieSurfKin.tex`, eq. (25))**:
`∮_{P = const} ε dQ(x, T) = 2 Q(x_+(T), T) = dA_WP/dP`. -/
theorem orbit_loop_integral_eps_dQ_rev {P : ℝ} (hP : PReg < P) :
    (∫ φ in Real.pi..(0 : ℝ),
        deriv (fun ψ ↦ sheetSign (orbitAlphaCorr (tanhPerim P) ψ) *
          QVar (orbitA (tanhPerim P) ψ ^ 2) (tanhPerim P)) φ) +
      (∫ φ in (2 * Real.pi)..Real.pi,
        deriv (fun ψ ↦ sheetSign (orbitAlphaCorr (tanhPerim P) ψ) *
          QVar (orbitA (tanhPerim P) ψ ^ 2) (tanhPerim P)) φ) =
      2 * QPlus (tanhPerim P) ∧ 2 * QPlus (tanhPerim P) = deriv areaWP P := by
  set T := tanhPerim P; have hT0 := tanhPerim_gt_TReg_of_lt hP
  have hQp_ne : QPlus T ≠ 0 := (QPlus_pos hT0 (tanhPerim_lt_one_of_real P)).ne'
  have hfn : (fun ψ ↦ sheetSign (orbitAlphaCorr T ψ) * QVar (orbitA T ψ ^ 2) T) =
      fun ψ ↦ (QPlus T / Real.pi) * anglePhi (orbitA T ψ) (orbitAlphaCorr T ψ) := funext fun ψ ↦ by
    rw [anglePhi_def, tanhPerim_perimVal_orbit hT0 (tanhPerim_lt_one_of_real P) ψ]
    dsimp only [T] at hQp_ne ⊢; field_simp [hQp_ne, Real.pi_ne_zero]
  rw [hfn]; simp only [deriv_const_mul_field, intervalIntegral.integral_const_mul]
  rw [← mul_add]; dsimp only [T]; rw [orbit_loop_integral_anglePhi_rev hP]
  exact ⟨by field_simp [Real.pi_ne_zero], (hasDerivAt_areaWP hP).deriv.symm⟩

/-- Canonical 2-form `ω_can = dΦ ∧ dJ = (1/2) ω_WP` on `admissibleOffAxisOpens`. -/
def canonicalTwoFormOffAxis : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens :=
  TauCeti.SmoothForm.wedge dPhi dJ
theorem canonicalTwoFormOffAxis_def :
    canonicalTwoFormOffAxis = TauCeti.SmoothForm.wedge dPhi dJ := by rfl
theorem canonicalTwoFormOffAxis_eq_half_wpTwoFormOffAxis :
    canonicalTwoFormOffAxis = (1 / 2 : ℝ) • wpTwoFormOffAxis := by
  rw [← two_smul_dPhi_wedge_dJ_eq_wpTwoFormOffAxis, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, canonicalTwoFormOffAxis_def]
theorem wpTwoFormOffAxis_eq_two_smul_canonicalTwoFormOffAxis :
    wpTwoFormOffAxis = (2 : ℝ) • canonicalTwoFormOffAxis := by
  rw [canonicalTwoFormOffAxis_def, two_smul_dPhi_wedge_dJ_eq_wpTwoFormOffAxis]
theorem canonicalTwoFormOffAxis_isSymplectic : canonicalTwoFormOffAxis.IsSymplectic := by
  rw [canonicalTwoFormOffAxis_eq_half_wpTwoFormOffAxis]
  exact wpTwoFormOffAxis_isSymplectic.smul (1 / 2) (by norm_num)

/-- **Erratum 3 (`RieSurfKin.tex:438-439`)**: for `ω_can = dΦ ∧ dJ`, the canonical Poisson bracket
satisfies `{Φ, J}_{can} = 1` and `{J, Φ}_{can} = -1` (hence `|{J, Φ}_{can}| = 1`). -/
theorem canonicalTwoFormOffAxis_poissonBracket_Phi_J (x : admissibleOffAxisOpens) :
    canonicalTwoFormOffAxis.poissonBracket PhiForm JForm x = 1 ∧
      canonicalTwoFormOffAxis.poissonBracket JForm PhiForm x = -1 := by
  have hnd := canonicalTwoFormOffAxis_isSymplectic.isNondegenerate
  let v₁ := (tangentVecOffAxis x).symm (1, 0); let v₂ := (tangentVecOffAxis x).symm (0, 1)
  let φL := mvfderiv 𝓘(ℝ, ℝ × ℝ) PhiForm x; let JL := mvfderiv 𝓘(ℝ, ℝ × ℝ) JForm x
  have hd_eq (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯) (u) :
      (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction f)).1 x ![u] =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) f x u := by
    rw [TauCeti.mextDerivₗ_zero_apply, TauCeti.SmoothForm.ofFunction_apply_zero]
  let a : ℝ := φL v₁; let b : ℝ := JL v₁; let c : ℝ := φL v₂; let d : ℝ := JL v₂
  let D : ℝ := a * d - c * b
  have hD : D = (1 / 2 : ℝ) * wpDensity x.1.1 x.1.2 := by
    have h := congrArg (fun η ↦ TauCeti.SmoothBundleForm.eval₂ η x v₁ v₂)
      canonicalTwoFormOffAxis_eq_half_wpTwoFormOffAxis
    rw [canonicalTwoFormOffAxis_def, TauCeti.SmoothForm.eval₂_wedge_one_one,
      TauCeti.SmoothForm.eval₂_smul, smul_eq_mul, wpTwoFormOffAxis_eval₂,
      dPhi_def, dJ_def, hd_eq, hd_eq, hd_eq, hd_eq] at h
    have hv1 : tangentVecOffAxis x v₁ = (1, 0) :=
      ContinuousLinearEquiv.apply_symm_apply _ (1, 0)
    have hv2 : tangentVecOffAxis x v₂ = (0, 1) :=
      ContinuousLinearEquiv.apply_symm_apply _ (0, 1)
    rw [hv1, hv2] at h
    dsimp only [D, a, b, c, d, φL, JL]
    have h' : (mvfderiv 𝓘(ℝ, ℝ × ℝ) PhiForm x v₁ : ℝ) * (mvfderiv 𝓘(ℝ, ℝ × ℝ) JForm x v₂ : ℝ) -
        (mvfderiv 𝓘(ℝ, ℝ × ℝ) PhiForm x v₂ : ℝ) * (mvfderiv 𝓘(ℝ, ℝ × ℝ) JForm x v₁ : ℝ) =
        (1 / 2 : ℝ) * (wpDensity x.1.1 x.1.2 * ((1 : ℝ) * 1 - 0 * 0)) := h
    linarith
  have hD_ne : D ≠ 0 := by
    rw [hD]; exact mul_ne_zero (by norm_num)
      (wpDensity_ne_zero ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩)
  let Y := (d / D) • v₁ - (b / D) • v₂
  have hφ_Y : φL Y = 1 := by
    simp only [Y, map_sub, map_smul, smul_eq_mul]; change (d / D) * a - (b / D) * c = 1
    field_simp [hD_ne]; dsimp [D]; ring
  have hJ_Y : JL Y = 0 := by
    simp only [Y, map_sub, map_smul, smul_eq_mul]; change (d / D) * b - (b / D) * d = 0; ring
  have hlin (L : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ) (v) :
      L v = (tangentVecOffAxis x v).1 * L v₁ + (tangentVecOffAxis x v).2 * L v₂ := by
    have hv : v = (tangentVecOffAxis x v).1 • v₁ + (tangentVecOffAxis x v).2 • v₂ :=
      (tangentVecOffAxis x).injective (by ext <;> simp [v₁, v₂])
    conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hflat : canonicalTwoFormOffAxis.flat x Y = JL := by
    ext v; rw [TauCeti.SmoothTwoForm.flat_apply, canonicalTwoFormOffAxis_def,
      TauCeti.SmoothForm.eval₂_wedge_one_one, dPhi_def, dJ_def, hd_eq, hd_eq, hd_eq, hd_eq,
      hφ_Y, hJ_Y, hlin φL v, hlin JL v]; change _ = _ * b + _ * d; ring
  have h1 : canonicalTwoFormOffAxis.poissonBracket PhiForm JForm x = 1 := by
    rw [hnd.poissonBracket_eq_mvfderiv,
      show canonicalTwoFormOffAxis.hamiltonianVectorField JForm x = Y from
        (hnd.isInvertible_flat x).injective (by rw [hnd.flat_hamiltonianVectorField, hflat])]
    exact hφ_Y
  exact ⟨h1, by rw [← TauCeti.SmoothTwoForm.neg_poissonBracket, neg_eq_iff_eq_neg, h1]; norm_num⟩

/-- **Erratum 3 (`RieSurfKin.tex:438-439`)**: for `ω_WP = 2 dΦ ∧ dJ`, the Weil--Petersson
Poisson bracket is `{Φ, J}_{ω_WP} = 1 / 2` and `{J, Φ}_{ω_WP} = -1 / 2`, so
`|{J, Φ}_{ω_WP}| = 1 / 2 ≠ 1`. -/
theorem wpTwoFormOffAxis_poissonBracket_Phi_J (x : admissibleOffAxisOpens) :
    wpTwoFormOffAxis.poissonBracket PhiForm JForm x = 1 / 2 ∧
      wpTwoFormOffAxis.poissonBracket JForm PhiForm x = -(1 / 2) ∧
      |wpTwoFormOffAxis.poissonBracket JForm PhiForm x| = 1 / 2 := by
  have hnd := wpTwoFormOffAxis_isSymplectic.isNondegenerate
  have hnd_c := canonicalTwoFormOffAxis_isSymplectic.isNondegenerate
  have hsmul := hnd_c.hamiltonianVectorField_smul (c := (2 : ℝ)) two_ne_zero JForm
  rw [← wpTwoFormOffAxis_eq_two_smul_canonicalTwoFormOffAxis] at hsmul
  have h1 : wpTwoFormOffAxis.poissonBracket PhiForm JForm x = 1 / 2 := by
    rw [hnd.poissonBracket_eq_mvfderiv, congrFun hsmul x, Pi.smul_apply, map_smul, smul_eq_mul,
      ← hnd_c.poissonBracket_eq_mvfderiv, (canonicalTwoFormOffAxis_poissonBracket_Phi_J x).1]
    norm_num
  have h2 : wpTwoFormOffAxis.poissonBracket JForm PhiForm x = -(1 / 2) := by
    rw [← TauCeti.SmoothTwoForm.neg_poissonBracket, neg_eq_iff_eq_neg, h1]; norm_num
  exact ⟨h1, h2, by rw [h2, abs_neg, abs_of_pos (by norm_num)]⟩

theorem wpTwoFormOffAxis_poissonBracket_J_Phi_ne_one (x : admissibleOffAxisOpens) :
    wpTwoFormOffAxis.poissonBracket JForm PhiForm x ≠ 1 ∧
      wpTwoFormOffAxis.poissonBracket PhiForm JForm x ≠ 1 ∧
      |wpTwoFormOffAxis.poissonBracket JForm PhiForm x| ≠ 1 := by
  obtain ⟨h1, h2, _⟩ := wpTwoFormOffAxis_poissonBracket_Phi_J x; rw [h1, h2]; norm_num

/-- Rescaling the action variable to `J_norm = 2 J = A_WP / (2π)` repairs Erratum 3 under `ω_WP`:
`ω_WP = dΦ ∧ dJ_norm` and `{Φ, J_norm}_{ω_WP} = 1`, `{J_norm, Φ}_{ω_WP} = -1`. -/
theorem wpTwoFormOffAxis_poissonBracket_Phi_JNorm (x : admissibleOffAxisOpens) :
    wpTwoFormOffAxis.poissonBracket PhiForm JNormForm x = 1 ∧
      wpTwoFormOffAxis.poissonBracket JNormForm PhiForm x = -1 := by
  have hnd := wpTwoFormOffAxis_isSymplectic.isNondegenerate
  have hnd_c := canonicalTwoFormOffAxis_isSymplectic.isNondegenerate
  have hJnorm_fn : (JNormForm : admissibleOffAxisOpens → ℝ) =
      (2 : ℝ) • (JForm : admissibleOffAxisOpens → ℝ) := funext fun y ↦ by simp [actionJNorm_def]
  have hsmul := hnd_c.hamiltonianVectorField_smul_smul (c := (2 : ℝ)) two_ne_zero JForm
  rw [← wpTwoFormOffAxis_eq_two_smul_canonicalTwoFormOffAxis, ← hJnorm_fn] at hsmul
  have h1 : wpTwoFormOffAxis.poissonBracket PhiForm JNormForm x = 1 := by
    rw [hnd.poissonBracket_eq_mvfderiv, congrFun hsmul x, ← hnd_c.poissonBracket_eq_mvfderiv,
      (canonicalTwoFormOffAxis_poissonBracket_Phi_J x).1]
  exact ⟨h1, by rw [← TauCeti.SmoothTwoForm.neg_poissonBracket, neg_eq_iff_eq_neg, h1]; norm_num⟩

end SymplecticAndErratum3

end Papers.arxiv_1608_05340

end
