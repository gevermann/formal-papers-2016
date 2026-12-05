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

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_1608_05340.AsymptoticGrowth
public import Papers.arxiv_1608_05340.CanonicalSymplectic
public import Papers.arxiv_1608_05340.CanonicalVariables
public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.IsoperimetricOrbits
public import Papers.arxiv_1608_05340.RelativisticKinematics
public import Papers.arxiv_1608_05340.WeilPetersson
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Global Action--Angle Diffeomorphism and Off-Axis Symplectic Involutions

Formalization of the global symplectic action--angle diffeomorphism
`(a, α) ↦ (J, Φ) : 𝒜 \ {α̃ = 0} ≃ (0, ∞) × ((-π, π) \ {0})` (`RieSurfKin.tex:448-453`) and the
two off-axis involutive symmetries (`RieSurfKin.tex:607-613`, Fig. 4) of Nazarenko & Kulinich
(`arXiv:1608.05340`), under standard Lean axioms.

## Main declarations

* `offAxisActionAngleSet`, `offAxisActionAngleOpen`, `offAxisActionAngleDarboux`,
  `offAxisActionAngleDarboux_isSymplectic`, `PhiForm_ne_zero`, `toActionAngleOffAxis`,
  `mpullback_toActionAngleOffAxis_darboux`.
* `toActionAngleOffAxis_injective`, `fromActionAngleOffAxis`, `jPhiCoord`,
  `fderiv_jPhiCoord_injective`, `contMDiff_fromActionAngleOffAxis`, `actionAngleDiffeomorph`,
  `mpullback_actionAngleDiffeomorph_darboux`, `mpullback_actionAngleDiffeomorph_symm_darboux`,
  `mpullback_actionAngleDiffeomorph_symm_wpTwoForm`.
* `dualOffAxisDiffeomorph` and `sheetReflectionOffAxisDiffeomorph` with symplectic /
  anti-symplectic pullbacks and observable transformation laws.
-/

public section

noncomputable section

open Real Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1608_05340

/-! ### 1. Off-Axis Action--Angle Open Chart & Smooth Map -/

section OffAxisActionAngleChart

/-- Global off-axis action--angle domain `(0, ∞) × ((-π, π) \ {0}) ⊆ ℝ²`. -/
def offAxisActionAngleSet : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ z.2 ≠ 0}
theorem offAxisActionAngleSet_def : offAxisActionAngleSet =
    {z : ℝ × ℝ | 0 < z.1 ∧ z.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ z.2 ≠ 0} := by rfl

theorem isOpen_offAxisActionAngleSet : IsOpen offAxisActionAngleSet := by
  rw [show offAxisActionAngleSet = (Prod.fst ⁻¹' Set.Ioi (0 : ℝ)) ∩
      ((Prod.snd ⁻¹' Set.Ioo (-Real.pi) Real.pi) ∩ (Prod.snd ⁻¹' {0}ᶜ)) by ext z; rfl]
  exact (isOpen_Ioi.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage continuous_snd).inter (isOpen_ne.preimage continuous_snd))

/-- Off-axis action--angle open submanifold `(0, ∞) × ((-π, π) \ {0})`. -/
def offAxisActionAngleOpen : Opens (ℝ × ℝ) :=
  ⟨offAxisActionAngleSet, isOpen_offAxisActionAngleSet⟩
theorem offAxisActionAngleOpen_coe :
    (offAxisActionAngleOpen : Set (ℝ × ℝ)) = offAxisActionAngleSet := by rfl
@[simp] theorem mem_offAxisActionAngleOpen_iff {z : ℝ × ℝ} :
    z ∈ offAxisActionAngleOpen ↔
      0 < z.1 ∧ z.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ z.2 ≠ 0 := by rfl

/-- Standard Darboux symplectic 2-form `dJ ∧ dΦ` on `offAxisActionAngleOpen`. -/
def offAxisActionAngleDarboux : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) offAxisActionAngleOpen :=
  openAreaTwoForm offAxisActionAngleOpen
theorem offAxisActionAngleDarboux_def :
    offAxisActionAngleDarboux = openAreaTwoForm offAxisActionAngleOpen := by rfl

private def tangentVecOpen {U : Opens (ℝ × ℝ)} (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p ≃L[ℝ] ℝ × ℝ :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).trans
    (NormedSpace.fromTangentSpace p.1)
private lemma tangentVecOpen_apply {U : Opens (ℝ × ℝ)} (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentVecOpen p v =
      NormedSpace.fromTangentSpace p.1 (TauCeti.Manifold.tangentSpaceOpenEquiv p v) := by rfl

private lemma tangentVecOpen_mfderiv_comp_val {U V : Opens (ℝ × ℝ)} {f : U → V} (A : ℝ × ℝ → ℝ × ℝ)
    (hcomp : Subtype.val ∘ f = A ∘ Subtype.val)
    (x : U) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    tangentVecOpen (f x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f x u) =
      fderiv ℝ A x.1 (tangentVecOpen x u) := by
  have h1 := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
    (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (A := A) hcomp u
  have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A x.1)
      (TauCeti.Manifold.tangentSpaceOpenEquiv x u) =
      fderiv ℝ A x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x u) := by
    rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply, h1, h2, tangentVecOpen_apply,
    NormedSpace.fromTangentSpace_apply]

theorem offAxisActionAngleDarboux_isSymplectic : offAxisActionAngleDarboux.IsSymplectic := by
  refine ⟨TauCeti.SmoothForm.isClosed_of_finrank_le
    (by simp [Module.finrank_prod, Module.finrank_self]) _, ?_⟩
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro z v hv
  have hto (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) z) : TauCeti.Manifold.tangentSpaceOpenEquiv z u =
      tangentVecOpen z u := by rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
  have h1 := hv ((tangentVecOpen z).symm (0, 1))
  rw [offAxisActionAngleDarboux_def, openAreaTwoForm_eval₂, hto, hto,
    ContinuousLinearEquiv.apply_symm_apply] at h1
  dsimp only at h1; rw [mul_one, zero_mul, sub_zero] at h1
  have h2 := hv ((tangentVecOpen z).symm (1, 0))
  rw [offAxisActionAngleDarboux_def, openAreaTwoForm_eval₂, hto, hto,
    ContinuousLinearEquiv.apply_symm_apply] at h2
  dsimp only at h2; rw [mul_zero, one_mul, zero_sub, neg_eq_zero] at h2
  apply (tangentVecOpen z).injective; rw [map_zero]; exact Prod.ext h1 h2

theorem PhiForm_ne_zero (x : admissibleOffAxisOpens) : PhiForm x ≠ 0 := fun h ↦ by
  have hs := sin_PhiForm_ne_zero x; rw [h, Real.sin_zero] at hs; exact hs rfl

/-- Smooth global action--angle map `x ↦ (J(x), Φ(x))` onto `(0, ∞) × ((-π, π) \ {0})`. -/
def toActionAngleOffAxis (x : admissibleOffAxisOpens) : offAxisActionAngleOpen :=
  ⟨(JForm x, PhiForm x), ⟨JForm_pos_offAxis x, PhiForm_mem_Ioo_neg_pi_pi x, PhiForm_ne_zero x⟩⟩
@[simp] theorem toActionAngleOffAxis_coe (x : admissibleOffAxisOpens) :
    (toActionAngleOffAxis x : ℝ × ℝ) = (JForm x, PhiForm x) := by rfl

theorem contMDiff_toActionAngleOffAxis :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ toActionAngleOffAxis := by
  rw [← ContMDiff.subtypeVal_comp_iff, show Subtype.val ∘ toActionAngleOffAxis =
    Subtype.val ∘ toActionAngle from funext fun x ↦ by simp]
  exact contMDiff_subtype_val.comp contMDiff_toActionAngle

private def toActionAngleIncl (z : offAxisActionAngleOpen) : actionAngleOpen :=
  ⟨z.1, mem_actionAngleOpen_iff.mpr ⟨z.2.1, z.2.2.1⟩⟩

theorem mpullback_toActionAngleOffAxis_darboux :
    TauCeti.SmoothForm.mpullback toActionAngleOffAxis contMDiff_toActionAngleOffAxis
        offAxisActionAngleDarboux =
      darbouxTwoFormOffAxis := by
  have h_incl : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ toActionAngleIncl := by
    rw [← ContMDiff.subtypeVal_comp_iff]; exact contMDiff_subtype_val
  have h_pb_incl : TauCeti.SmoothForm.mpullback toActionAngleIncl h_incl actionAngleDarboux =
      offAxisActionAngleDarboux := by
    apply TauCeti.SmoothBundleForm.ext_eval₂; intro z v w
    rw [TauCeti.SmoothForm.eval₂_mpullback, actionAngleDarboux_def, offAxisActionAngleDarboux_def,
      openAreaTwoForm_eval₂, openAreaTwoForm_eval₂]
    have ht (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) z) :
        TauCeti.Manifold.tangentSpaceOpenEquiv (toActionAngleIncl z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toActionAngleIncl z u) =
          TauCeti.Manifold.tangentSpaceOpenEquiv z u := by
      rw [TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
        (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (f := toActionAngleIncl) (A := id) rfl u,
        mfderiv_id, ContinuousLinearMap.id_apply]
    rw [ht v, ht w]
  have haux : ∀ (g : admissibleOffAxisOpens → actionAngleOpen)
      (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g), g = toActionAngle →
      TauCeti.SmoothForm.mpullback g hg actionAngleDarboux =
        TauCeti.SmoothForm.mpullback toActionAngle contMDiff_toActionAngle actionAngleDarboux := by
    rintro g hg rfl; rfl
  rw [← h_pb_incl, TauCeti.SmoothForm.mpullback_mpullback,
    haux _ (h_incl.comp contMDiff_toActionAngleOffAxis)
      (funext fun x ↦ Subtype.ext (by simp [toActionAngleIncl]))]
  exact mpullback_toActionAngle_actionAngleDarboux

end OffAxisActionAngleChart

/-! ### 2. Global Bijectivity and Inverse Function Theorem (`actionAngleDiffeomorph`) -/

section GlobalDiffeomorphism

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma mem_admissibleSet_of_tan_sq_lt {a α : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1)
    (hα1 : -(Real.pi / 4) < tildeAlpha α) (hα2 : tildeAlpha α < Real.pi / 4)
    (htan : Real.tan (tildeAlpha α) ^ 2 < 2 * a ^ 2 - 1) : (a, α) ∈ admissibleSet := by
  rw [mem_admissibleSet_iff]
  have hc : 0 < Real.cos (tildeAlpha α) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα1, Real.pi_pos], by linarith [hα2, Real.pi_pos]⟩
  have hcos2 : 1 + Real.tan (tildeAlpha α) ^ 2 = (Real.cos (tildeAlpha α) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]; have := Real.sin_sq_add_cos_sq (tildeAlpha α)
    field_simp [hc.ne']; linarith
  have h2ac : 1 < 2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right
      (by linarith : (Real.cos (tildeAlpha α) ^ 2)⁻¹ < 2 * a ^ 2) (sq_pos_of_pos hc)
    rwa [inv_mul_cancel₀ (sq_pos_of_pos hc).ne'] at hmul
  have hden := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hc
  have hsq : 1 < (Real.sqrt 2 * Real.cos (tildeAlpha α) * a) ^ 2 := by
    rw [mul_pow, mul_pow, sqrt_two_sq]; linarith
  have h1 : 1 < Real.sqrt 2 * Real.cos (tildeAlpha α) * a := by nlinarith [mul_pos hden ha_pos]
  have ha_gt : (Real.sqrt 2 * Real.cos (tildeAlpha α))⁻¹ < a := by
    have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hden)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul] at hmul
  exact ⟨hα1, hα2, ha_gt, ha_lt⟩

private lemma quadratic_T_sq_unique {x t2 S₁ S₂ : ℝ} (hx : 0 < x) (hS₁ : x < S₁) (hS₂ : x < S₂)
    (ht2 : t2 < 2 * x - 1) (h1 : (S₁ - x) * t2 = S₁ * ((2 + S₁) * x - 2 * x ^ 2 - 1))
    (h2 : (S₂ - x) * t2 = S₂ * ((2 + S₂) * x - 2 * x ^ 2 - 1)) : S₁ = S₂ := by
  by_contra hne
  have hdiff : x * (S₁ * S₂ - t2) * (S₁ - S₂) = 0 := by
    linear_combination -S₂ * h1 + S₁ * h2
  have hprod : S₁ * S₂ = t2 := by
    have h12 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
    linarith [(mul_eq_zero.mp h12).resolve_left hx.ne']
  nlinarith [sq_nonneg (1 - x)]

private lemma tan_mul_sheetSign_pos (p : AdmissibleParam) (hp : tildeAlpha p.α ≠ 0) :
    0 < Real.tan p.αt * sheetSign p.α := by
  rw [← AdmissibleParam.αt_def] at hp; rw [Real.tan_eq_sin_div_cos]
  rcases lt_or_gt_of_ne hp with h | h
  · have ht := div_neg_of_neg_of_pos
      (Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith [p.αt_gt, Real.pi_pos])) p.cos_αt_pos
    rw [AdmissibleParam.αt_def] at h; rw [sheetSign_of_neg h]; linarith
  · have ht := div_pos
      (Real.sin_pos_of_pos_of_lt_pi h (by linarith [p.αt_lt, Real.pi_pos])) p.cos_αt_pos
    rw [AdmissibleParam.αt_def] at h; rw [sheetSign_of_pos h]; linarith

theorem toActionAngleOffAxis_injective : Function.Injective toActionAngleOffAxis := by
  intro y₁ y₂ heq
  have hval := congrArg Subtype.val heq
  have hJ : JForm y₁ = JForm y₂ := congrArg Prod.fst hval
  have hPhi : PhiForm y₁ = PhiForm y₂ := congrArg Prod.snd hval
  let p₁ : AdmissibleParam := ⟨y₁.1.1, y₁.1.2, (mem_admissibleOffAxisOpens_iff.mp y₁.2).1⟩
  let p₂ : AdmissibleParam := ⟨y₂.1.1, y₂.1.2, (mem_admissibleOffAxisOpens_iff.mp y₂.2).1⟩
  have hα₁_ne : tildeAlpha p₁.α ≠ 0 := (mem_admissibleOffAxisOpens_iff.mp y₁.2).2
  have hα₂_ne : tildeAlpha p₂.α ≠ 0 := (mem_admissibleOffAxisOpens_iff.mp y₂.2).2
  have hP₁ : PReg < perimVal p₁.a p₁.α := (PReg_lt_perimVal_iff p₁).mpr (Or.inr fun h ↦
    hα₁_ne (by rw [h, alphaReg_def, tildeAlpha_pi_div_four]))
  rw [JForm_apply, JForm_apply] at hJ
  have hP : perimVal p₁.a p₁.α = perimVal p₂.a p₂.α :=
    strictMonoOn_actionJ.injOn (perimVal_ge_PReg p₁) (perimVal_ge_PReg p₂) hJ
  set T := tanhPerim (perimVal p₁.a p₁.α)
  have hT_eq : tanhPerim (perimVal p₂.a p₂.α) = T := by dsimp [T]; rw [hP]
  have hT0 : TReg < T := tanhPerim_gt_TReg_of_lt hP₁
  have hT1 : T < 1 := tanhPerim_lt_one_of_real (perimVal p₁.a p₁.α)
  have hQp := QPlus_pos hT0 hT1
  have hss : sheetSign y₁.1.2 = sheetSign y₂.1.2 := by
    have hs1 := sin_PhiForm_mul_sheetSign_pos y₁
    have hs2 := sin_PhiForm_mul_sheetSign_pos y₂; rw [← hPhi] at hs2
    rcases lt_or_gt_of_ne hα₁_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hα₂_ne with h2 | h2
    · rw [sheetSign_of_neg h1, sheetSign_of_neg h2]
    · rw [sheetSign_of_neg h1] at hs1; rw [sheetSign_of_pos h2] at hs2; linarith
    · rw [sheetSign_of_pos h1] at hs1; rw [sheetSign_of_neg h2] at hs2; linarith
    · rw [sheetSign_of_pos h1, sheetSign_of_pos h2]
  have hss_ne : sheetSign y₁.1.2 ≠ 0 := by
    rcases lt_or_gt_of_ne hα₁_ne with h1 | h1 <;>
      [rw [sheetSign_of_neg h1]; rw [sheetSign_of_pos h1]] <;> norm_num
  rw [PhiForm_apply, PhiForm_apply, anglePhi_def, anglePhi_def] at hPhi
  change Real.pi * sheetSign y₁.1.2 * QVar (p₁.a ^ 2) T / QPlus T =
    Real.pi * sheetSign y₂.1.2 * QVar (p₂.a ^ 2) (tanhPerim (perimVal p₂.a p₂.α)) /
      QPlus (tanhPerim (perimVal p₂.a p₂.α)) at hPhi
  rw [hT_eq, ← hss] at hPhi
  have hQ_eq : QVar (p₁.a ^ 2) T = QVar (p₂.a ^ 2) T :=
    mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero hss_ne) ((div_left_inj₀ hQp.ne').mp hPhi)
  have ha2_cc := a_sq_mem_Icc_xMinus_xPlus p₂; rw [hT_eq] at ha2_cc
  have ha_sq : p₁.a ^ 2 = p₂.a ^ 2 :=
    (strictMonoOn_QVar hT0 hT1).injOn (a_sq_mem_Icc_xMinus_xPlus p₁) ha2_cc hQ_eq
  have htan_sq : Real.tan p₁.αt ^ 2 = Real.tan p₂.αt ^ 2 := by
    have ht1 := tan_sq_αt_eq p₁; have ht2 := tan_sq_αt_eq p₂
    change (T ^ 2 - p₁.a ^ 2) * Real.tan p₁.αt ^ 2 =
      T ^ 2 * ((2 + T ^ 2) * p₁.a ^ 2 - 2 * (p₁.a ^ 2) ^ 2 - 1) at ht1
    rw [hT_eq, ← ha_sq] at ht2
    exact mul_left_cancel₀ (sub_pos.mpr (a_sq_lt_tanhPerim_sq p₁)).ne' (ht1.trans ht2.symm)
  have htan : Real.tan p₁.αt = Real.tan p₂.αt := by
    have hs1 := tan_mul_sheetSign_pos p₁ hα₁_ne; have hs2 := tan_mul_sheetSign_pos p₂ hα₂_ne
    change 0 < Real.tan p₂.αt * sheetSign y₂.1.2 at hs2; rw [← hss] at hs2
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp htan_sq).elim id fun h ↦ by rw [h] at hs1; linarith
  have hαt : p₁.αt = p₂.αt := Real.strictMonoOn_tan.injOn
    ⟨by linarith [p₁.αt_gt, Real.pi_pos], by linarith [p₁.αt_lt, Real.pi_pos]⟩
    ⟨by linarith [p₂.αt_gt, Real.pi_pos], by linarith [p₂.αt_lt, Real.pi_pos]⟩ htan
  rw [AdmissibleParam.αt_def, AdmissibleParam.αt_def, tildeAlpha_def, tildeAlpha_def] at hαt
  exact Subtype.ext (Prod.ext (by nlinarith [p₁.a_pos, p₂.a_pos])
    (by dsimp [p₁, p₂] at hαt; linarith))

private lemma exists_preimage_actionAngle (z : offAxisActionAngleOpen) :
    ∃ y : admissibleOffAxisOpens, toActionAngleOffAxis y = z := by
  classical
  have hz1 := z.2.1; have hz2 := z.2.2.1; have hz2_ne := z.2.2.2
  obtain ⟨c₄, hc₄, c₅, hJ_lb⟩ := exists_quadratic_le_actionJ
  let B : ℝ := Real.sqrt (max 0 ((z.1.1 + c₅ + 1) / c₄))
  let P₁ : ℝ := max (PReg + 1) (B + 1)
  have hP₁_ge : PReg ≤ P₁ := le_trans (by linarith) (le_max_left _ _)
  have hB_sq : (z.1.1 + c₅ + 1) / c₄ ≤ B ^ 2 := by
    dsimp [B]; rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
  have hP₁_sq : (z.1.1 + c₅ + 1) / c₄ < P₁ ^ 2 := by
    have : B < P₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    nlinarith [Real.sqrt_nonneg (max 0 ((z.1.1 + c₅ + 1) / c₄))]
  have hJ_P₁ : z.1.1 < actionJ P₁ := by
    have hm := mul_lt_mul_of_pos_left hP₁_sq hc₄; rw [mul_div_cancel₀ _ hc₄.ne'] at hm
    linarith [hJ_lb P₁ hP₁_ge]
  obtain ⟨P, hP_cc, hJP⟩ := intermediate_value_Icc hP₁_ge
    (continuousOn_actionJ_Ici.mono Set.Icc_subset_Ici_self)
    ⟨by rw [actionJ_PReg]; exact hz1.le, hJ_P₁.le⟩
  have hP_gt : PReg < P := lt_of_le_of_ne hP_cc.1 fun h ↦ by rw [← h, actionJ_PReg] at hJP; linarith
  set T := tanhPerim P
  have hT0 : TReg < T := tanhPerim_gt_TReg_of_lt hP_gt
  have hT1 : T < 1 := tanhPerim_lt_one_of_real P
  have hT_pos : 0 < T := lt_trans TReg_pos hT0; have hQp : 0 < QPlus T := QPlus_pos hT0 hT1
  let q₀ : ℝ := (|z.1.2| / Real.pi) * QPlus T
  have hq₀_pos : 0 < q₀ := mul_pos (div_pos (abs_pos.mpr hz2_ne) Real.pi_pos) hQp
  have hq₀_lt : q₀ < QPlus T :=
    mul_lt_of_lt_one_left hQp ((div_lt_one Real.pi_pos).mpr (abs_lt.mpr hz2))
  obtain ⟨x, hx_cc, hxQ⟩ := intermediate_value_Icc (xMinus_lt_xPlus hT0).le
    (continuousOn_QVar hT0.le hT1) (by rw [QVar_xMinus, ← QPlus_def]; exact ⟨hq₀_pos.le, hq₀_lt.le⟩)
  dsimp only at hxQ
  have hx_oo : x ∈ Set.Ioo (xMinus T) (xPlus T) :=
    ⟨lt_of_le_of_ne hx_cc.1 fun h ↦ by rw [← h, QVar_xMinus] at hxQ; linarith,
     lt_of_le_of_ne hx_cc.2 fun h ↦ by rw [h, ← QPlus_def] at hxQ; linarith⟩
  have hx_half : 1 / 2 < x := lt_trans (half_lt_xMinus hT0.le hT1) hx_oo.1
  have hx_T2 : x < T ^ 2 := lt_trans hx_oo.2 (xPlus_lt_sq hT0.le hT1)
  have hx_pos : 0 < x := by linarith
  have hTx : 0 < T ^ 2 - x := by linarith
  have h1T : 0 < 1 - T ^ 2 := by nlinarith
  have hT2x : 0 < T ^ 2 - 2 * x + 1 := by nlinarith
  have hpoly_pos : 0 < (2 + T ^ 2) * x - 2 * x ^ 2 - 1 := by
    have hid : (2 + T ^ 2) * x - 2 * x ^ 2 - 1 = 2 * (x - xMinus T) * (xPlus T - x) := by
      linear_combination -2 * x * (xMinus_add_xPlus T) + 2 * (xMinus_mul_xPlus hT0.le)
    rw [hid]; have := sub_pos.mpr hx_oo.1; have := sub_pos.mpr hx_oo.2; positivity
  let t₂ : ℝ := T ^ 2 * ((2 + T ^ 2) * x - 2 * x ^ 2 - 1) / (T ^ 2 - x)
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; positivity
  have ht₂_lt : t₂ < 2 * x - 1 := by
    have hdiff : (2 * x - 1) - t₂ = x * (1 - T ^ 2) * (T ^ 2 - 2 * x + 1) / (T ^ 2 - x) := by
      dsimp [t₂]; field_simp [hTx.ne']; ring
    linarith [show 0 < (2 * x - 1) - t₂ by rw [hdiff]; positivity]
  let a : ℝ := Real.sqrt x; let ε : ℝ := if 0 < z.1.2 then 1 else -1
  let t : ℝ := ε * Real.sqrt t₂; let α : ℝ := Real.pi / 4 + Real.arctan t
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hx_pos; have ha_sq : a ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
  have ht_sq : t ^ 2 = t₂ := by dsimp [t]; rw [mul_pow, hε_sq, one_mul, Real.sq_sqrt ht₂_pos.le]
  have ht_ne : t ≠ 0 := by
    refine mul_ne_zero ?_ (Real.sqrt_pos.mpr ht₂_pos).ne'; dsimp [ε]; split_ifs <;> norm_num
  have hαt_eq : tildeAlpha α = Real.arctan t := by rw [tildeAlpha_def]; dsimp [α]; ring
  have : t ^ 2 < 1 := by linarith
  have ht_bd : -1 < t ∧ t < 1 := ⟨by nlinarith, by nlinarith⟩
  have hy_adm : (a, α) ∈ admissibleSet := mem_admissibleSet_of_tan_sq_lt ha_pos (by nlinarith)
    (by rw [hαt_eq, ← Real.arctan_one, ← Real.arctan_neg, Real.arctan_lt_arctan_iff]; exact ht_bd.1)
    (by rw [hαt_eq, ← Real.arctan_one, Real.arctan_lt_arctan_iff]; exact ht_bd.2)
    (by rw [hαt_eq, Real.tan_arctan, ht_sq, ha_sq]; exact ht₂_lt)
  have hα_ne : tildeAlpha α ≠ 0 := fun h0 ↦ by
    have htan0 : Real.tan (tildeAlpha α) = 0 := by rw [h0, Real.tan_zero]
    rw [hαt_eq, Real.tan_arctan] at htan0; exact ht_ne htan0
  let y : admissibleOffAxisOpens := ⟨(a, α), mem_admissibleOffAxisOpens_iff.mpr ⟨hy_adm, hα_ne⟩⟩
  let p : AdmissibleParam := ⟨a, α, hy_adm⟩
  have htan1 : (tanhPerim (perimVal a α) ^ 2 - x) * t₂ =
      tanhPerim (perimVal a α) ^ 2 * ((2 + tanhPerim (perimVal a α) ^ 2) * x - 2 * x ^ 2 - 1) := by
    have ht_p := tan_sq_αt_eq p
    rwa [AdmissibleParam.αt_def, hαt_eq, Real.tan_arctan, ht_sq, ha_sq] at ht_p
  have hT_eq : tanhPerim (perimVal a α) = tanhPerim P :=
    (sq_eq_sq₀ (tanhPerim_pos p).le hT_pos.le).mp
      (quadratic_T_sq_unique hx_pos (by rw [← ha_sq]; exact a_sq_lt_tanhPerim_sq p)
        hx_T2 ht₂_lt htan1 (by dsimp [t₂]; field_simp [hTx.ne']))
  have hperim : perimVal a α = P := by
    rw [tanhPerim_def, tanhPerim_def] at hT_eq; linarith [Real.tanh_strictMono.injective hT_eq]
  have hss : sheetSign α = ε := by
    by_cases hz_pos : 0 < z.1.2
    · have hε1 : ε = 1 := by dsimp [ε]; split_ifs; rfl
      have ht_pos : 0 < t := by dsimp [t]; rw [hε1, one_mul]; exact Real.sqrt_pos.mpr ht₂_pos
      rw [sheetSign_of_pos (by rw [hαt_eq, Real.arctan_pos]; exact ht_pos), hε1]
    · have hεm : ε = -1 := by dsimp [ε]; split_ifs; rfl
      have ht_neg : t < 0 := by dsimp [t]; rw [hεm]; linarith [Real.sqrt_pos.mpr ht₂_pos]
      rw [sheetSign_of_neg (by rw [hαt_eq, Real.arctan_lt_zero]; exact ht_neg), hεm]
  have hε_abs : ε * |z.1.2| = z.1.2 := by
    dsimp [ε]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hz2_ne)]; ring
  refine ⟨y, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [toActionAngleOffAxis_coe]; change JForm y = z.1.1
    rw [JForm_apply]; change actionJ (perimVal a α) = z.1.1; rw [hperim, hJP]
  · rw [toActionAngleOffAxis_coe]; change PhiForm y = z.1.2
    rw [PhiForm_apply]; change anglePhi a α = z.1.2
    rw [anglePhi_def, ha_sq, hperim]; dsimp [q₀, T] at hxQ; dsimp [T] at hQp
    rw [hss, hxQ]; field_simp [hQp.ne', Real.pi_ne_zero]; exact hε_abs

/-- Inverse map `(J, Φ) ↦ (a, α)` from `offAxisActionAngleOpen` to `admissibleOffAxisOpens`. -/
def fromActionAngleOffAxis (z : offAxisActionAngleOpen) : admissibleOffAxisOpens :=
  Classical.choose (exists_preimage_actionAngle z)
theorem toActionAngleOffAxis_fromActionAngleOffAxis (z : offAxisActionAngleOpen) :
    toActionAngleOffAxis (fromActionAngleOffAxis z) = z :=
  Classical.choose_spec (exists_preimage_actionAngle z)
theorem fromActionAngleOffAxis_toActionAngleOffAxis (x : admissibleOffAxisOpens) :
    fromActionAngleOffAxis (toActionAngleOffAxis x) = x :=
  toActionAngleOffAxis_injective (toActionAngleOffAxis_fromActionAngleOffAxis _)

/-- Euclidean coordinate expression `(a, α) ↦ (J(a, α), Φ(a, α))` of `toActionAngleOffAxis`. -/
def jPhiCoord (q : ℝ × ℝ) : ℝ × ℝ := (actionJ (perimVal q.1 q.2), anglePhi q.1 q.2)
theorem jPhiCoord_def (q : ℝ × ℝ) :
    jPhiCoord q = (actionJ (perimVal q.1 q.2), anglePhi q.1 q.2) := by rfl

private lemma contDiffAt_jPhiCoord {q : ℝ × ℝ} (hq : q ∈ admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ jPhiCoord q := by
  let x : admissibleOffAxisOpens := ⟨q, hq⟩
  have hcomp (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯) (g : ℝ × ℝ → ℝ)
      (hg : ∀ y : admissibleOffAxisOpens, f y = g y.1) : ContDiffAt ℝ ∞ g q := by
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun y : admissibleOffAxisOpens ↦ g y.1) x := by
      rw [show (fun y : admissibleOffAxisOpens ↦ g y.1) = f from funext fun y ↦ (hg y).symm]
      exact f.contMDiff x
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_subtype_iff (U := admissibleOffAxisOpens) (f := g) (x := x)).mp hcm)
  exact ((hcomp JForm (fun z ↦ actionJ (perimVal z.1 z.2)) JForm_apply).prodMk
    (hcomp PhiForm (fun z ↦ anglePhi z.1 z.2) PhiForm_apply)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (jPhiCoord_def z).symm)

theorem fderiv_jPhiCoord_injective {q : ℝ × ℝ} (hq : q ∈ admissibleOffAxisOpens) :
    Function.Injective (fderiv ℝ jPhiCoord q) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  let x : admissibleOffAxisOpens := ⟨q, hq⟩
  let u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := (tangentVecOpen x).symm v
  have hcomp : Subtype.val ∘ toActionAngleOffAxis = jPhiCoord ∘ Subtype.val :=
    funext fun y ↦ by simp [toActionAngleOffAxis_coe, jPhiCoord_def, JForm_apply, PhiForm_apply]
  have hmu : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toActionAngleOffAxis x u = 0 := by
    apply (tangentVecOpen (toActionAngleOffAxis x)).injective
    rw [map_zero,
      tangentVecOpen_mfderiv_comp_val jPhiCoord hcomp x u]
    dsimp only [u]; rw [ContinuousLinearEquiv.apply_symm_apply, hv]
  have hzero : ∀ w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x,
      TauCeti.SmoothBundleForm.eval₂ darbouxTwoFormOffAxis x u w = 0 := fun w ↦ by
    have hpb := congrArg (fun η ↦ TauCeti.SmoothBundleForm.eval₂ η x u w)
      mpullback_toActionAngleOffAxis_darboux
    rw [TauCeti.SmoothForm.eval₂_mpullback, hmu] at hpb
    have hto0 : TauCeti.Manifold.tangentSpaceOpenEquiv (toActionAngleOffAxis x)
          (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (toActionAngleOffAxis x)) =
        tangentVecOpen (toActionAngleOffAxis x) 0 := by
      rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
    have hlhs : TauCeti.SmoothBundleForm.eval₂ offAxisActionAngleDarboux
        (toActionAngleOffAxis x) 0
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toActionAngleOffAxis x w) = 0 := by
      rw [offAxisActionAngleDarboux_def, openAreaTwoForm_eval₂, hto0, map_zero]; simp
    exact hpb.symm.trans hlhs
  have hnd := darbouxTwoFormOffAxis_isSymplectic.isNondegenerate
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft] at hnd
  simpa [u] using congrArg (tangentVecOpen x) (hnd x u hzero)

theorem contMDiff_fromActionAngleOffAxis :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fromActionAngleOffAxis := by
  rw [← ContMDiff.subtypeVal_comp_iff]; intro z₀
  let y₀ : admissibleOffAxisOpens := fromActionAngleOffAxis z₀
  have hF_cd : ContDiffAt ℝ ∞ jPhiCoord y₀.1 := contDiffAt_jPhiCoord y₀.2
  have hinj := fderiv_jPhiCoord_injective y₀.2
  let L₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective (fderiv ℝ jPhiCoord y₀.1)
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  have hF_fd : HasFDerivAt jPhiCoord (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y₀.1 := by
    rw [show (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ jPhiCoord y₀.1 by
      dsimp [L₀]; rw [ContinuousLinearEquiv.coe_ofBijective]]
    exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let e := hF_cd.toOpenPartialHomeomorph jPhiCoord hF_fd (by simp)
  have hy₀_src : y₀.1 ∈ e.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_fd (by simp)
  have he_coe : (e : (ℝ × ℝ) → (ℝ × ℝ)) = jPhiCoord :=
    hF_cd.toOpenPartialHomeomorph_coe hF_fd (by simp)
  have hFy₀ : jPhiCoord y₀.1 = z₀.1 := by
    have h := congrArg Subtype.val (toActionAngleOffAxis_fromActionAngleOffAxis z₀)
    simpa [jPhiCoord_def, y₀, toActionAngleOffAxis_coe, JForm_apply, PhiForm_apply] using h
  have hz₀_tgt : z₀.1 ∈ e.target := by have himg := e.map_source hy₀_src; rwa [he_coe, hFy₀] at himg
  have he_symm_z₀ : e.symm z₀.1 = y₀.1 := by rw [← hFy₀, ← he_coe]; exact e.left_inv hy₀_src
  let V : Set (ℝ × ℝ) :=
    (e.target ∩ e.symm ⁻¹' (e.source ∩ (admissibleOffAxisOpens : Set (ℝ × ℝ)))) ∩
      (offAxisActionAngleOpen : Set (ℝ × ℝ))
  have hV_open : IsOpen V :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (e.open_source.inter admissibleOffAxisOpens.isOpen)).inter offAxisActionAngleOpen.isOpen
  have hz₀_V : z₀.1 ∈ V :=
    ⟨⟨hz₀_tgt, by rw [Set.mem_preimage, he_symm_z₀]; exact ⟨hy₀_src, y₀.2⟩⟩, z₀.2⟩
  have hF_fd_at : HasFDerivAt (e : (ℝ × ℝ) → (ℝ × ℝ)) (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (e.symm z₀.1) := by rw [he_coe, he_symm_z₀]; exact hF_fd
  have hsym_md : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (e.symm ∘ Subtype.val) z₀ :=
    (contMDiffAt_iff_contDiffAt.mpr (e.contDiffAt_symm hz₀_tgt hF_fd_at
      (by rw [he_coe, he_symm_z₀]; exact hF_cd))).comp z₀ (contMDiff_subtype_val z₀)
  refine hsym_md.congr_of_eventuallyEq ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hz₀_V)]
    with z hz
  have himg_eq : toActionAngleOffAxis ⟨e.symm z.1, hz.1.2.2⟩ = z := by
    apply Subtype.ext
    rw [toActionAngleOffAxis_coe, JForm_apply, PhiForm_apply, ← jPhiCoord_def, ← he_coe]
    exact e.right_inv hz.1.1
  exact congrArg Subtype.val
    (toActionAngleOffAxis_injective ((toActionAngleOffAxis_fromActionAngleOffAxis z).trans
      himg_eq.symm))

/-- Global smooth action--angle diffeomorphism
`𝒜 \ {α̃ = 0} ≃ (0, ∞) × ((-π, π) \ {0})` (`RieSurfKin.tex:448-453`). -/
def actionAngleDiffeomorph :
    admissibleOffAxisOpens ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ offAxisActionAngleOpen where
  toFun := toActionAngleOffAxis; invFun := fromActionAngleOffAxis
  left_inv := fromActionAngleOffAxis_toActionAngleOffAxis
  right_inv := toActionAngleOffAxis_fromActionAngleOffAxis
  contMDiff_toFun := contMDiff_toActionAngleOffAxis
  contMDiff_invFun := contMDiff_fromActionAngleOffAxis
@[simp] theorem actionAngleDiffeomorph_apply (x : admissibleOffAxisOpens) :
    actionAngleDiffeomorph x = toActionAngleOffAxis x := by rfl
@[simp] theorem actionAngleDiffeomorph_symm_apply (z : offAxisActionAngleOpen) :
    actionAngleDiffeomorph.symm z = fromActionAngleOffAxis z := by rfl

theorem mpullback_actionAngleDiffeomorph_darboux :
    TauCeti.SmoothForm.mpullback actionAngleDiffeomorph actionAngleDiffeomorph.contMDiff
        offAxisActionAngleDarboux = darbouxTwoFormOffAxis :=
  mpullback_toActionAngleOffAxis_darboux

theorem mpullback_actionAngleDiffeomorph_symm_darboux :
    TauCeti.SmoothForm.mpullback actionAngleDiffeomorph.symm
        actionAngleDiffeomorph.symm.contMDiff darbouxTwoFormOffAxis =
      offAxisActionAngleDarboux :=
  TauCeti.SmoothForm.mpullback_symm_eq_of_mpullback_eq mpullback_actionAngleDiffeomorph_darboux

theorem mpullback_actionAngleDiffeomorph_symm_wpTwoForm :
    TauCeti.SmoothForm.mpullback actionAngleDiffeomorph.symm
        actionAngleDiffeomorph.symm.contMDiff wpTwoFormOffAxis =
      (-2 : ℝ) • offAxisActionAngleDarboux := by
  rw [wpTwoFormOffAxis_eq_neg_two_smul_darboux, map_smul,
    mpullback_actionAngleDiffeomorph_symm_darboux]

end GlobalDiffeomorphism

/-! ### 3. Two Off-Axis Involutive Diffeomorphisms (`RieSurfKin.tex:607-613`, Fig. 4) -/

section OffAxisInvolutions

private lemma tildeAlpha_pi_div_two_sub (α : ℝ) :
    tildeAlpha (Real.pi / 2 - α) = -tildeAlpha α := by rw [tildeAlpha_def, tildeAlpha_def]; ring

private lemma sheetSign_pi_div_two_sub (α : ℝ) :
    sheetSign (Real.pi / 2 - α) = -sheetSign α := by
  have ht := tildeAlpha_pi_div_two_sub α
  rcases lt_trichotomy (tildeAlpha α) 0 with h | h | h
  · rw [sheetSign_of_neg h, sheetSign_of_pos (by linarith)]; norm_num
  · rw [sheetSign_of_zero h, sheetSign_of_zero (by linarith), neg_zero]
  · rw [sheetSign_of_pos h, sheetSign_of_neg (by linarith)]

private lemma darbouxTwoFormOffAxis_eq_neg_half_wp :
    darbouxTwoFormOffAxis = (-(1 / 2 : ℝ)) • wpTwoFormOffAxis := by
  rw [wpTwoFormOffAxis_eq_neg_two_smul_darboux, smul_smul]; norm_num

private def dualOffAxisMap (x : admissibleOffAxisOpens) : admissibleOffAxisOpens :=
  ⟨(bParam x.1.1 x.1.2, Real.pi / 2 - x.1.2), mem_admissibleOffAxisOpens_iff.mpr ⟨by
    have hmem := (mem_admissibleOffAxisOpens_iff.mp x.2).1
    have hp := (⟨x.1.1, x.1.2, hmem⟩ : AdmissibleParam).dual.mem
    rwa [AdmissibleParam.dual_a, AdmissibleParam.dual_α] at hp, by
    rw [tildeAlpha_pi_div_two_sub]
    exact neg_ne_zero.mpr (mem_admissibleOffAxisOpens_iff.mp x.2).2⟩⟩

private lemma dualOffAxisMap_involutive : Function.Involutive dualOffAxisMap := fun x ↦ by
  apply Subtype.ext; ext
  · have h := AdmissibleParam.bParam_dual ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
    rwa [AdmissibleParam.dual_a, AdmissibleParam.dual_α] at h
  · change Real.pi / 2 - (Real.pi / 2 - x.1.2) = x.1.2; ring

private lemma contMDiff_dualOffAxisMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ dualOffAxisMap := by
  rw [← ContMDiff.subtypeVal_comp_iff, show Subtype.val ∘ dualOffAxisMap =
    Subtype.val ∘ dualDiffeomorph ∘ offAxisIncl from funext fun x ↦ by
      simp [dualOffAxisMap, dualDiffeomorph_apply, dualOpensMap_coe, offAxisIncl_coe]]
  exact contMDiff_subtype_val.comp (dualDiffeomorph.contMDiff.comp contMDiff_offAxisIncl)

/-- Smooth `ℤ₂` duality involution `(a, α) ↦ (b(a, α), π / 2 - α)` on
`admissibleOffAxisOpens` (`RieSurfKin.tex:607-613`, Fig. 4). -/
def dualOffAxisDiffeomorph :
    admissibleOffAxisOpens ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ admissibleOffAxisOpens where
  toFun := dualOffAxisMap; invFun := dualOffAxisMap
  left_inv := dualOffAxisMap_involutive; right_inv := dualOffAxisMap_involutive
  contMDiff_toFun := contMDiff_dualOffAxisMap; contMDiff_invFun := contMDiff_dualOffAxisMap
@[simp] theorem dualOffAxisDiffeomorph_coe (x : admissibleOffAxisOpens) :
    (dualOffAxisDiffeomorph x : ℝ × ℝ) = (bParam x.1.1 x.1.2, Real.pi / 2 - x.1.2) := by rfl
@[simp] theorem dualOffAxisDiffeomorph_symm :
    dualOffAxisDiffeomorph.symm = dualOffAxisDiffeomorph := by rfl
theorem dualOffAxisDiffeomorph_involutive : Function.Involutive dualOffAxisDiffeomorph :=
  dualOffAxisMap_involutive

theorem mpullback_dualOffAxisDiffeomorph_wpTwoForm :
    TauCeti.SmoothForm.mpullback dualOffAxisDiffeomorph dualOffAxisDiffeomorph.contMDiff
        wpTwoFormOffAxis = wpTwoFormOffAxis := by
  have hcomp : offAxisIncl ∘ dualOffAxisDiffeomorph = dualDiffeomorph ∘ offAxisIncl :=
    funext fun x ↦ Subtype.ext (by
      simp [dualOffAxisDiffeomorph_coe, dualDiffeomorph_apply, dualOpensMap_coe, offAxisIncl_coe])
  have haux : ∀ (g : admissibleOffAxisOpens → admissibleOpens)
      (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g), g = dualDiffeomorph ∘ offAxisIncl →
      TauCeti.SmoothForm.mpullback g hg wpTwoForm =
        TauCeti.SmoothForm.mpullback (dualDiffeomorph ∘ offAxisIncl)
          (dualDiffeomorph.contMDiff.comp contMDiff_offAxisIncl) wpTwoForm := by
    rintro g hg rfl; rfl
  rw [wpTwoFormOffAxis_def, TauCeti.SmoothForm.mpullback_mpullback,
    haux _ (contMDiff_offAxisIncl.comp dualOffAxisDiffeomorph.contMDiff) hcomp,
    ← TauCeti.SmoothForm.mpullback_mpullback offAxisIncl dualDiffeomorph contMDiff_offAxisIncl
      dualDiffeomorph.contMDiff wpTwoForm, mpullback_dualDiffeomorph_wpTwoForm]

theorem mpullback_dualOffAxisDiffeomorph_darboux :
    TauCeti.SmoothForm.mpullback dualOffAxisDiffeomorph dualOffAxisDiffeomorph.contMDiff
        darbouxTwoFormOffAxis = darbouxTwoFormOffAxis := by
  rw [darbouxTwoFormOffAxis_eq_neg_half_wp, map_smul, mpullback_dualOffAxisDiffeomorph_wpTwoForm]

theorem perimVal_dualOffAxis (x : admissibleOffAxisOpens) :
    perimVal (dualOffAxisDiffeomorph x).1.1 (dualOffAxisDiffeomorph x).1.2 =
      perimVal x.1.1 x.1.2 :=
  perimVal_dual_pair ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
theorem JForm_dualOffAxis (x : admissibleOffAxisOpens) :
    JForm (dualOffAxisDiffeomorph x) = JForm x := by
  rw [JForm_apply, JForm_apply, perimVal_dualOffAxis]
theorem sheetSign_dualOffAxis (x : admissibleOffAxisOpens) :
    sheetSign (dualOffAxisDiffeomorph x).1.2 = -sheetSign x.1.2 := by
  rw [dualOffAxisDiffeomorph_coe]; exact sheetSign_pi_div_two_sub x.1.2
theorem PhiForm_dualOffAxis (x : admissibleOffAxisOpens) :
    PhiForm (dualOffAxisDiffeomorph x) = PhiForm x - sheetSign x.1.2 * Real.pi := by
  let p : AdmissibleParam := ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
  simpa [PhiForm_apply, p] using anglePhi_dual p

theorem boostObservableX_dualOffAxis (C : ℝ) (x : admissibleOffAxisOpens) :
    boostObservableX C (dualOffAxisDiffeomorph x) = -boostObservableX C x := by
  rw [boostObservableX_def, boostObservableX_def, JForm_dualOffAxis, PhiForm_dualOffAxis]
  rcases lt_or_gt_of_ne (mem_admissibleOffAxisOpens_iff.mp x.2).2 with h | h
  · rw [sheetSign_of_neg h, neg_one_mul, sub_neg_eq_add, Real.cos_add_pi]; ring
  · rw [sheetSign_of_pos h, one_mul, Real.cos_sub_pi]; ring

theorem boostHamiltonian_dualOffAxis (C : ℝ) (x : admissibleOffAxisOpens) :
    boostHamiltonian C (dualOffAxisDiffeomorph x) = -boostHamiltonian C x := by
  rw [boostHamiltonian_def, boostHamiltonian_def, JForm_dualOffAxis, PhiForm_dualOffAxis]
  rcases lt_or_gt_of_ne (mem_admissibleOffAxisOpens_iff.mp x.2).2 with h | h
  · rw [sheetSign_of_neg h, neg_one_mul, sub_neg_eq_add, Real.sin_add_pi]; ring
  · rw [sheetSign_of_pos h, one_mul, Real.sin_sub_pi]; ring

private def sheetReflectionOffAxisMap (x : admissibleOffAxisOpens) : admissibleOffAxisOpens :=
  ⟨(x.1.1, Real.pi / 2 - x.1.2), by
    have hmem := mem_admissibleOffAxisOpens_iff.mp x.2
    have hm := mem_admissibleSet_iff.mp hmem.1
    have ht := tildeAlpha_pi_div_two_sub x.1.2
    refine mem_admissibleOffAxisOpens_iff.mpr
      ⟨mem_admissibleSet_iff.mpr ⟨by linarith, by linarith, ?_, hm.2.2.2⟩, ?_⟩
    · rw [ht, Real.cos_neg]; exact hm.2.2.1
    · rw [ht]; exact neg_ne_zero.mpr hmem.2⟩

private lemma sheetReflectionOffAxisMap_involutive :
    Function.Involutive sheetReflectionOffAxisMap := fun x ↦
  Subtype.ext (Prod.ext rfl (by change Real.pi / 2 - (Real.pi / 2 - x.1.2) = x.1.2; ring))

private lemma contMDiff_sheetReflectionOffAxisMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ sheetReflectionOffAxisMap := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff.comp contMDiff_subtype_val

/-- Anti-symplectic sheet-reflection involution `(a, α) ↦ (a, π / 2 - α)` on
`admissibleOffAxisOpens` (`RieSurfKin.tex:607-613`, Fig. 4). -/
def sheetReflectionOffAxisDiffeomorph :
    admissibleOffAxisOpens ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ admissibleOffAxisOpens where
  toFun := sheetReflectionOffAxisMap; invFun := sheetReflectionOffAxisMap
  left_inv := sheetReflectionOffAxisMap_involutive
  right_inv := sheetReflectionOffAxisMap_involutive
  contMDiff_toFun := contMDiff_sheetReflectionOffAxisMap
  contMDiff_invFun := contMDiff_sheetReflectionOffAxisMap
@[simp] theorem sheetReflectionOffAxisDiffeomorph_coe (x : admissibleOffAxisOpens) :
    (sheetReflectionOffAxisDiffeomorph x : ℝ × ℝ) = (x.1.1, Real.pi / 2 - x.1.2) := by rfl
@[simp] theorem sheetReflectionOffAxisDiffeomorph_symm :
    sheetReflectionOffAxisDiffeomorph.symm = sheetReflectionOffAxisDiffeomorph := by rfl
theorem sheetReflectionOffAxisDiffeomorph_involutive :
    Function.Involutive sheetReflectionOffAxisDiffeomorph :=
  sheetReflectionOffAxisMap_involutive

theorem tildeAlpha_sheetReflectionOffAxis (x : admissibleOffAxisOpens) :
    tildeAlpha (sheetReflectionOffAxisDiffeomorph x).1.2 = -tildeAlpha x.1.2 := by
  rw [sheetReflectionOffAxisDiffeomorph_coe]; exact tildeAlpha_pi_div_two_sub x.1.2
theorem sheetSign_sheetReflectionOffAxis (x : admissibleOffAxisOpens) :
    sheetSign (sheetReflectionOffAxisDiffeomorph x).1.2 = -sheetSign x.1.2 := by
  rw [sheetReflectionOffAxisDiffeomorph_coe]; exact sheetSign_pi_div_two_sub x.1.2

theorem perimVal_sheetReflectionOffAxis (x : admissibleOffAxisOpens) :
    perimVal (sheetReflectionOffAxisDiffeomorph x).1.1
        (sheetReflectionOffAxisDiffeomorph x).1.2 = perimVal x.1.1 x.1.2 := by
  have hb : bParam (sheetReflectionOffAxisDiffeomorph x).1.1
      (sheetReflectionOffAxisDiffeomorph x).1.2 = bParam x.1.1 x.1.2 := by
    rw [bParam_def, bParam_def, sheetReflectionOffAxisDiffeomorph_coe,
      tildeAlpha_pi_div_two_sub, Real.cos_neg]
  rw [perimVal_def, perimVal_def, hb, sheetReflectionOffAxisDiffeomorph_coe]

theorem JForm_sheetReflectionOffAxis (x : admissibleOffAxisOpens) :
    JForm (sheetReflectionOffAxisDiffeomorph x) = JForm x := by
  rw [JForm_apply, JForm_apply, perimVal_sheetReflectionOffAxis]

theorem PhiForm_sheetReflectionOffAxis (x : admissibleOffAxisOpens) :
    PhiForm (sheetReflectionOffAxisDiffeomorph x) = -PhiForm x := by
  rw [PhiForm_apply, PhiForm_apply, anglePhi_def, anglePhi_def,
    sheetReflectionOffAxisDiffeomorph_coe,
    show perimVal x.1.1 (Real.pi / 2 - x.1.2) = perimVal x.1.1 x.1.2 from
      perimVal_sheetReflectionOffAxis x,
    sheetSign_pi_div_two_sub]; ring

theorem boostObservableX_sheetReflectionOffAxis (C : ℝ) (x : admissibleOffAxisOpens) :
    boostObservableX C (sheetReflectionOffAxisDiffeomorph x) = boostObservableX C x := by
  rw [boostObservableX_def, boostObservableX_def, JForm_sheetReflectionOffAxis,
    PhiForm_sheetReflectionOffAxis, Real.cos_neg]

theorem boostHamiltonian_sheetReflectionOffAxis (C : ℝ) (x : admissibleOffAxisOpens) :
    boostHamiltonian C (sheetReflectionOffAxisDiffeomorph x) = -boostHamiltonian C x := by
  rw [boostHamiltonian_def, boostHamiltonian_def, JForm_sheetReflectionOffAxis,
    PhiForm_sheetReflectionOffAxis, Real.sin_neg]; ring

theorem mpullback_sheetReflectionOffAxis_wpTwoForm :
    TauCeti.SmoothForm.mpullback sheetReflectionOffAxisDiffeomorph
        sheetReflectionOffAxisDiffeomorph.contMDiff wpTwoFormOffAxis =
      -wpTwoFormOffAxis := by
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, wpTwoFormOffAxis_eval₂,
    TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, ← TauCeti.SmoothBundleForm.eval₂_apply,
    wpTwoFormOffAxis_eval₂]
  let reflRaw : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, Real.pi / 2 - q.2)
  have hfd : HasFDerivAt reflRaw
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) x.1 :=
    (hasFDerivAt_fst (p := x.1)).prodMk ((hasFDerivAt_snd (p := x.1)).const_sub (Real.pi / 2))
  have hm (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      tangentVecOffAxis (sheetReflectionOffAxisDiffeomorph x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) sheetReflectionOffAxisDiffeomorph x u) =
        ((tangentVecOffAxis x u).1, -(tangentVecOffAxis x u).2) := by
    have heq := tangentVecOpen_mfderiv_comp_val (f := sheetReflectionOffAxisDiffeomorph)
      reflRaw rfl x u
    rw [hfd.fderiv] at heq; simpa [tangentVecOffAxis_def, tangentVecOpen_apply] using heq
  have hρ : wpDensity (sheetReflectionOffAxisDiffeomorph x).1.1
      (sheetReflectionOffAxisDiffeomorph x).1.2 = wpDensity x.1.1 x.1.2 := by
    rw [wpDensity_def, wpDensity_def, sheetReflectionOffAxisDiffeomorph_coe,
      tildeAlpha_pi_div_two_sub, Real.cos_neg]
  rw [hm v, hm w, hρ]; ring

theorem mpullback_sheetReflectionOffAxis_darboux :
    TauCeti.SmoothForm.mpullback sheetReflectionOffAxisDiffeomorph
        sheetReflectionOffAxisDiffeomorph.contMDiff darbouxTwoFormOffAxis =
      -darbouxTwoFormOffAxis := by
  rw [darbouxTwoFormOffAxis_eq_neg_half_wp, map_smul, mpullback_sheetReflectionOffAxis_wpTwoForm,
    smul_neg]

end OffAxisInvolutions

end Papers.arxiv_1608_05340

end
