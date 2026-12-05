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
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Fenchel--Nielsen Coordinates and Weil--Petersson Symplectic Form on `𝒜`

Fenchel--Nielsen length and twist coordinates, Dehn twist periodicity, the Weil--Petersson
symplectic two-form `ω_WP`, exact Jacobian pullback `(1 / 2) ∑ dℓ_k ∧ dτ_k = ω_WP`, and `ℤ₂`
pants-decomposition invariance on the open parameter submanifold `𝒜 ⊆ ℝ²` (`RieSurfKin.tex`,
Section 3.1, lines 251–304). Verified under standard Lean axioms.

## Main declarations

* `isOpen_admissibleSet`, `admissibleOpens`, `admissibleParamEquivOpens`, `tangentVec`: smooth
  open 2-manifold structure on `𝒜 ⊆ ℝ × ℝ`.
* `fnLength12`, `fnLength3`, `fnTwist12Raw`, `fnTwist12Corr`, `fnTwist3`, `fnLength`, `fnTwist`:
  Fenchel--Nielsen geodesic lengths and twists (`RieSurfKin.tex`, eqs. (10)–(11)), using signed
  sheet repair `fnTwist12Corr = ε * arcosh(...)` across the `α̃ = 0` symmetry axis (Erratum 1),
  together with `fnTwist12Corr_eq_arsinh` establishing global `C^∞` smoothness on `𝒜`.
* `dehnTwistAngle`, `dehnTwistAngle_fn_add_length`: Dehn twist period `θ_k = 2π τ_k / ℓ_k`.
* `wpDensity`, `wpTwoForm`, `wpTwoForm_isSymplectic`: the Weil--Petersson symplectic two-form
  `(𝒜, ω_WP)` as a `TauCeti.SmoothTwoForm` satisfying `TauCeti.SmoothTwoForm.IsSymplectic`.
* `fnPullbackTwoForm`, `fnPullbackTwoForm_eq_wpTwoForm`: exact pullback identity
  `(1 / 2) ∑ dℓ_k ∧ dτ_k = ω_WP`.
* `dualDiffeomorph`, `mpullback_dualDiffeomorph_wpTwoForm`, `fnPullbackTwoForm_dual_eq_wpTwoForm`:
  `ℤ₂` involution `(a, α̃) ↔ (b, -α̃)` invariance of `ω_WP`.

## Source correspondence

* `RieSurfKin.tex:265-270`: `fnLength12`, `fnLength3`, `fnTwist12Raw`, `fnTwist12Corr`,
  `fnTwist3` (Erratum 1: sheet sign `ε = sheetSign α` on `τ_{1,2}`).
* `RieSurfKin.tex:278-283`: `dehnTwistAngle`, `fnPullbackTwoForm`.
* `RieSurfKin.tex:285-290`: `wpDensity`, `wpTwoForm`, `fnPullbackTwoForm_eq_wpTwoForm`.
* `RieSurfKin.tex:291-304`: `dualDiffeomorph`, `mpullback_dualDiffeomorph_wpTwoForm`,
  `fnPullbackTwoForm_dual_eq_wpTwoForm`, `wpTwoForm_isSymplectic`.

## Formalization notes

* Eq. (11) (`RieSurfKin.tex:268`): `τ_{1,2}` in the source omits `ε = sign(α̃)` (`fnTwist12Raw`).
  On `α̃ < 0`, `fnTwist12Raw = -fnTwist12Corr`, which reverses the sign of `(1/2) ∑ dℓ_k ∧ dτ_k`
  to `-ω_WP` (`fnLength12_wedge_fnTwist12Raw_of_neg`). The repaired `fnTwist12Corr` is smooth
  across `α̃ = 0` and yields `+ω_WP` globally.
-/

public section

noncomputable section

open Real Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1608_05340

open UpperHalfPlane

/-! ### 1. Open Submanifold Structure of `𝒜` -/

section Submanifold

/-- The admissible parameter set `admissibleSet` (`𝒜`) is open in `ℝ × ℝ`. -/
theorem isOpen_admissibleSet : IsOpen admissibleSet := by
  have h : admissibleSet =
      {p : ℝ × ℝ | -(Real.pi / 4) < tildeAlpha p.2} ∩
        {p : ℝ × ℝ | tildeAlpha p.2 < Real.pi / 4} ∩
        {p : ℝ × ℝ | 1 < Real.sqrt 2 * Real.cos (tildeAlpha p.2) * p.1} ∩
        {p : ℝ × ℝ | p.1 < 1} := by
    ext ⟨a, α⟩
    simp only [mem_admissibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hc : 0 < Real.cos (tildeAlpha α) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hden : 0 < Real.sqrt 2 * Real.cos (tildeAlpha α) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc
      have hm := mul_lt_mul_of_pos_left h3 hden
      rw [mul_inv_cancel₀ hden.ne'] at hm
      exact ⟨⟨⟨h1, h2⟩, hm⟩, h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hc : 0 < Real.cos (tildeAlpha α) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hden : 0 < Real.sqrt 2 * Real.cos (tildeAlpha α) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc
      refine ⟨h1, h2, ?_, h4⟩
      have hm := mul_lt_mul_of_pos_left h3 (inv_pos.mpr hden)
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul] at hm
      exact hm
  rw [h]
  have ht : Continuous fun p : ℝ × ℝ ↦ tildeAlpha p.2 := by
    simp_rw [tildeAlpha_def]; exact continuous_snd.sub continuous_const
  exact (((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const)).inter
    (isOpen_lt continuous_const ((continuous_const.mul (Real.continuous_cos.comp ht)).mul
      continuous_fst))).inter (isOpen_lt continuous_fst continuous_const)

/-- `admissibleSet` (`𝒜`) as an open submanifold of `ℝ × ℝ`. -/
def admissibleOpens : Opens (ℝ × ℝ) := ⟨admissibleSet, isOpen_admissibleSet⟩

theorem admissibleOpens_coe : (admissibleOpens : Set (ℝ × ℝ)) = admissibleSet := by rfl

@[simp]
theorem mem_admissibleOpens_iff {p : ℝ × ℝ} : p ∈ admissibleOpens ↔ p ∈ admissibleSet := by rfl

/-- Canonical equivalence between `AdmissibleParam` and points of `admissibleOpens`. -/
def admissibleParamEquivOpens : AdmissibleParam ≃ admissibleOpens where
  toFun p := ⟨(p.a, p.α), p.mem⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem admissibleParamEquivOpens_apply (p : AdmissibleParam) :
    ((admissibleParamEquivOpens p : admissibleOpens) : ℝ × ℝ) = (p.a, p.α) := by rfl
@[simp] theorem admissibleParamEquivOpens_symm_a (x : admissibleOpens) :
    (admissibleParamEquivOpens.symm x).a = x.1.1 := by rfl
@[simp] theorem admissibleParamEquivOpens_symm_α (x : admissibleOpens) :
    (admissibleParamEquivOpens.symm x).α = x.1.2 := by rfl

/-- Canonical identification of the tangent fiber at `x : admissibleOpens` with `ℝ × ℝ`. -/
def tangentVec (x : admissibleOpens) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x ≃L[ℝ] ℝ × ℝ :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) x).trans
    (NormedSpace.fromTangentSpace x.1)

theorem tangentVec_def (x : admissibleOpens) :
    tangentVec x =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) x).trans
        (NormedSpace.fromTangentSpace x.1) := by rfl

private lemma contMDiff_of_contDiffAt {g : ℝ × ℝ → ℝ}
    (hg : ∀ p : AdmissibleParam, ContDiffAt ℝ ∞ g (p.a, p.α)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun x : admissibleOpens ↦ g x.1) := fun x ↦
  contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr (hg ⟨x.1.1, x.1.2, x.2⟩))

private lemma mextDeriv_ofFunction_open_apply
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOpens; ℝ⟯) {g : ℝ × ℝ → ℝ}
    (hg : ∀ x : admissibleOpens, f x = g x.1) {x : admissibleOpens}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt g L x.1) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction f)).1 x ![v] =
      L (tangentVec x v) := by
  have hf_eq : (fun y ↦ (TauCeti.SmoothForm.ofFunction f).1 y 0) = g ∘ Subtype.val := by
    rw [TauCeti.SmoothForm.ofFunction_apply_zero]; exact funext hg
  rw [TauCeti.mextDerivₗ_zero_apply, hf_eq, mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g x.1 v =
      mvfderiv 𝓘(ℝ, ℝ × ℝ) g x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) x v) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rw [h1, TauCeti.mvfderiv_eq_fderiv_apply, hL.fderiv]
  exact congrArg L (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _).symm

private lemma contDiffAt_tildeAlpha (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ tildeAlpha q.2) (p.a, p.α) := by
  simp_rw [tildeAlpha_def]; exact contDiffAt_snd.sub contDiffAt_const

/-- Smooth coordinate function `a` on `admissibleOpens`. -/
def coordA : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOpens; ℝ⟯ :=
  ⟨fun x ↦ x.1.1, contMDiff_of_contDiffAt fun _ ↦ contDiffAt_fst⟩

/-- Smooth coordinate function `α` on `admissibleOpens`. -/
def coordAlpha : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOpens; ℝ⟯ :=
  ⟨fun x ↦ x.1.2, contMDiff_of_contDiffAt fun _ ↦ contDiffAt_snd⟩

/-- Smooth shifted coordinate function `α̃ = α - π / 4` on `admissibleOpens`. -/
def coordTildeAlpha : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOpens; ℝ⟯ :=
  ⟨fun x ↦ tildeAlpha x.1.2, contMDiff_of_contDiffAt contDiffAt_tildeAlpha⟩

@[simp] theorem coordA_apply (x : admissibleOpens) : coordA x = x.1.1 := by rfl
@[simp] theorem coordAlpha_apply (x : admissibleOpens) : coordAlpha x = x.1.2 := by rfl
@[simp] theorem coordTildeAlpha_apply (x : admissibleOpens) :
    coordTildeAlpha x = tildeAlpha x.1.2 := by rfl

end Submanifold

/-! ### 2. Fenchel--Nielsen Coordinates and Dehn Twist Angle -/

section FenchelNielsen

/-- Fenchel--Nielsen geodesic length `ℓ₁ = ℓ₂ = 2 arcosh(a² / (1 - a²))`
(`RieSurfKin.tex`, eq. (10)). -/
def fnLength12 (a : ℝ) : ℝ := 2 * Real.arcosh (a ^ 2 / (1 - a ^ 2))

theorem fnLength12_def (a : ℝ) : fnLength12 a = 2 * Real.arcosh (a ^ 2 / (1 - a ^ 2)) := by rfl

/-- Fenchel--Nielsen geodesic length `ℓ₃ = 2 ln((1 + a) / (1 - a))`
(`RieSurfKin.tex`, eq. (10)). -/
def fnLength3 (a : ℝ) : ℝ := 2 * Real.log ((1 + a) / (1 - a))

theorem fnLength3_def (a : ℝ) : fnLength3 a = 2 * Real.log ((1 + a) / (1 - a)) := by rfl

/-- Un-signed Fenchel--Nielsen twist formula `arcosh((2a² - 1) / (a²(1 - b²)) - 1)` printed in
`RieSurfKin.tex`, eq. (11) (Note 1). -/
def fnTwist12Raw (a α : ℝ) : ℝ :=
  Real.arcosh ((2 * a ^ 2 - 1) / (a ^ 2 * (1 - bParam a α ^ 2)) - 1)

theorem fnTwist12Raw_def (a α : ℝ) :
    fnTwist12Raw a α = Real.arcosh ((2 * a ^ 2 - 1) / (a ^ 2 * (1 - bParam a α ^ 2)) - 1) := by
  rfl

/-- Repaired Fenchel--Nielsen twist `τ₁ = τ₂ = ε arcosh((2a² - 1) / (a²(1 - b²)) - 1)` with
sheet sign `ε = sheetSign α` (`RieSurfKin.tex`, eq. (11), Note 1). -/
def fnTwist12Corr (a α : ℝ) : ℝ :=
  sheetSign α * Real.arcosh ((2 * a ^ 2 - 1) / (a ^ 2 * (1 - bParam a α ^ 2)) - 1)

theorem fnTwist12Corr_def (a α : ℝ) :
    fnTwist12Corr a α =
      sheetSign α * Real.arcosh ((2 * a ^ 2 - 1) / (a ^ 2 * (1 - bParam a α ^ 2)) - 1) := by
  rfl

theorem fnTwist12Corr_eq_sheetSign_mul_raw (a α : ℝ) :
    fnTwist12Corr a α = sheetSign α * fnTwist12Raw a α := by
  rw [fnTwist12Corr_def, fnTwist12Raw_def]

/-- Fenchel--Nielsen twist `τ₃ = ln((1 + a) / (1 - a))` (`RieSurfKin.tex`, eq. (11)). -/
def fnTwist3 (a : ℝ) : ℝ := Real.log ((1 + a) / (1 - a))

theorem fnTwist3_def (a : ℝ) : fnTwist3 a = Real.log ((1 + a) / (1 - a)) := by rfl

theorem fnTwist3_eq_half_fnLength3 (a : ℝ) : fnTwist3 a = fnLength3 a / 2 := by
  rw [fnTwist3_def, fnLength3_def]; ring

theorem fnLength12_arg_gt_one (p : AdmissibleParam) : 1 < p.a ^ 2 / (1 - p.a ^ 2) := by
  have h1a : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  have h2a : 0 < 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
  rw [one_lt_div h1a]; linarith

theorem fnLength12_pos (p : AdmissibleParam) : 0 < fnLength12 p.a := by
  rw [fnLength12_def]; exact mul_pos (by norm_num) (Real.arcosh_pos (fnLength12_arg_gt_one p))

theorem fnLength3_pos (p : AdmissibleParam) : 0 < fnLength3 p.a := by
  rw [fnLength3_def]
  have hgt : 1 < (1 + p.a) / (1 - p.a) := by
    rw [one_lt_div (by linarith [p.a_lt_one])]; linarith [p.a_pos]
  exact mul_pos (by norm_num) (Real.log_pos hgt)

theorem fnTwist12Raw_arg_eq (p : AdmissibleParam) :
    (2 * p.a ^ 2 - 1) / (p.a ^ 2 * (1 - bParam p.a p.α ^ 2)) - 1 =
      1 + 2 * Real.sin p.αt ^ 2 / (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) := by
  have ha : p.a ≠ 0 := p.a_pos.ne'
  have hc : Real.cos p.αt ≠ 0 := p.cos_αt_pos.ne'
  have hΔ := p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have hb2 : bParam p.a p.α ^ 2 = (2 * p.a ^ 2 * Real.cos p.αt ^ 2)⁻¹ := by
    rw [bParam_def, ← AdmissibleParam.αt_def, inv_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
  have hden : p.a ^ 2 * (1 - bParam p.a p.α ^ 2) =
      (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) / (2 * Real.cos p.αt ^ 2) := by
    rw [hb2]; field_simp [ha, hc]
  rw [hden]
  have htrig : Real.sin p.αt ^ 2 = 1 - Real.cos p.αt ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p.αt]
  rw [htrig]; field_simp [hc, hΔ]; ring

theorem one_le_fnTwist12Raw_arg (p : AdmissibleParam) :
    1 ≤ (2 * p.a ^ 2 - 1) / (p.a ^ 2 * (1 - bParam p.a p.α ^ 2)) - 1 := by
  rw [fnTwist12Raw_arg_eq p]
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      p.two_mul_a_sq_mul_cos_sq_sub_one_pos.le)

private def twistSinhArg (a α : ℝ) : ℝ :=
  2 * Real.cos (tildeAlpha α) * Real.sin (tildeAlpha α) * Real.sqrt (2 * a ^ 2 - 1) /
    (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1)

private lemma twistSinhArg_def (a α : ℝ) :
    twistSinhArg a α =
      2 * Real.cos (tildeAlpha α) * Real.sin (tildeAlpha α) * Real.sqrt (2 * a ^ 2 - 1) /
        (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1) := by rfl

private lemma sqrt_one_add_twistSinhArg_sq (p : AdmissibleParam) :
    Real.sqrt (1 + twistSinhArg p.a p.α ^ 2) =
      ((2 * p.a ^ 2 - 2) * Real.cos p.αt ^ 2 + 1) /
        (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) := by
  have hΔ := p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have h2a : 0 ≤ 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
  have hsin2 : Real.sin p.αt ^ 2 = 1 - Real.cos p.αt ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p.αt]
  have hnum_pos : 0 < (2 * p.a ^ 2 - 2) * Real.cos p.αt ^ 2 + 1 := by
    have heq : (2 * p.a ^ 2 - 2) * Real.cos p.αt ^ 2 + 1 =
        (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) + 2 * (1 - Real.cos p.αt ^ 2) := by ring
    rw [heq, ← hsin2]
    linarith [p.two_mul_a_sq_mul_cos_sq_sub_one_pos, sq_nonneg (Real.sin p.αt)]
  have hid : 1 + twistSinhArg p.a p.α ^ 2 =
      (((2 * p.a ^ 2 - 2) * Real.cos p.αt ^ 2 + 1) /
        (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1)) ^ 2 := by
    rw [twistSinhArg_def, ← AdmissibleParam.αt_def, div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt h2a, div_pow, hsin2, one_add_div (pow_ne_zero 2 hΔ),
      div_eq_div_iff (pow_ne_zero 2 hΔ) (pow_ne_zero 2 hΔ)]
    ring
  rw [hid, Real.sqrt_sq (div_nonneg hnum_pos.le p.two_mul_a_sq_mul_cos_sq_sub_one_pos.le)]

private lemma fnTwist12Raw_arg_eq_sqrt (p : AdmissibleParam) :
    (2 * p.a ^ 2 - 1) / (p.a ^ 2 * (1 - bParam p.a p.α ^ 2)) - 1 =
      Real.sqrt (1 + twistSinhArg p.a p.α ^ 2) := by
  rw [fnTwist12Raw_arg_eq p, sqrt_one_add_twistSinhArg_sq p]
  have hΔ := p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have hsin2 : Real.sin p.αt ^ 2 = 1 - Real.cos p.αt ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p.αt]
  rw [hsin2, one_add_div hΔ, div_eq_div_iff hΔ hΔ]; ring

/-- Global `C^∞` representation of the repaired twist coordinate on `𝒜`:
`fnTwist12Corr a α = arsinh(2 cos α̃ sin α̃ √(2a² - 1) / (2a² cos² α̃ - 1))`. -/
theorem fnTwist12Corr_eq_arsinh (p : AdmissibleParam) :
    fnTwist12Corr p.a p.α =
      Real.arsinh (2 * Real.cos p.αt * Real.sin p.αt * Real.sqrt (2 * p.a ^ 2 - 1) /
        (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1)) := by
  rw [AdmissibleParam.αt_def, ← twistSinhArg_def, fnTwist12Corr_def,
    fnTwist12Raw_arg_eq_sqrt p, ← Real.cosh_arsinh (twistSinhArg p.a p.α)]
  have harcosh_abs (u : ℝ) : Real.arcosh (Real.cosh u) = |u| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, Real.arcosh_cosh hu]
    · rw [abs_of_nonpos hu, ← Real.cosh_neg, Real.arcosh_cosh (neg_nonneg.mpr hu)]
  rw [harcosh_abs]
  have hsqrt : 0 < Real.sqrt (2 * p.a ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith [p.half_lt_a_sq])
  have hΔ := p.two_mul_a_sq_mul_cos_sq_sub_one_pos
  have hc := p.cos_αt_pos
  rcases lt_trichotomy p.αt 0 with hneg | hzero | hpos
  · have hsin : Real.sin p.αt < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [p.αt_gt, Real.pi_pos])
    have hs : twistSinhArg p.a p.α < 0 := by
      rw [twistSinhArg_def, ← AdmissibleParam.αt_def]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hc) hsin) hsqrt) hΔ
    rw [AdmissibleParam.αt_def] at hneg
    rw [sheetSign_of_neg hneg, abs_of_neg (Real.arsinh_neg_iff.mpr hs), neg_one_mul, neg_neg]
  · have hs : twistSinhArg p.a p.α = 0 := by
      rw [twistSinhArg_def, ← AdmissibleParam.αt_def, hzero, Real.sin_zero]; ring
    rw [AdmissibleParam.αt_def] at hzero
    rw [sheetSign_of_zero hzero, hs, Real.arsinh_zero, abs_zero, mul_zero]
  · have hsin : 0 < Real.sin p.αt :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [p.αt_lt, Real.pi_pos])
    have hs : 0 < twistSinhArg p.a p.α := by
      rw [twistSinhArg_def, ← AdmissibleParam.αt_def]
      exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hc) hsin) hsqrt) hΔ
    rw [AdmissibleParam.αt_def] at hpos
    rw [sheetSign_of_pos hpos, abs_of_pos (Real.arsinh_pos_iff.mpr hs), one_mul]

theorem fnTwist12Raw_eq_abs_fnTwist12Corr (p : AdmissibleParam) :
    fnTwist12Raw p.a p.α = |fnTwist12Corr p.a p.α| := by
  rw [fnTwist12Corr_eq_sheetSign_mul_raw, abs_mul, fnTwist12Raw_def,
    abs_of_nonneg (Real.arcosh_nonneg (one_le_fnTwist12Raw_arg p))]
  rcases lt_trichotomy (tildeAlpha p.α) 0 with h | h | h
  · rw [sheetSign_of_neg h, abs_neg, abs_one, one_mul]
  · rw [sheetSign_of_zero h, abs_zero, zero_mul, fnTwist12Raw_arg_eq p,
      AdmissibleParam.αt_def, h, Real.sin_zero]
    simp [Real.arcosh_zero]
  · rw [sheetSign_of_pos h, abs_one, one_mul]

theorem fnTwist12Raw_eq_fnTwist12Corr_of_pos (p : AdmissibleParam) (h : 0 < p.αt) :
    fnTwist12Raw p.a p.α = fnTwist12Corr p.a p.α := by
  rw [AdmissibleParam.αt_def] at h
  rw [fnTwist12Corr_eq_sheetSign_mul_raw, sheetSign_of_pos h, one_mul]

theorem fnTwist12Raw_eq_neg_fnTwist12Corr_of_neg (p : AdmissibleParam) (h : p.αt < 0) :
    fnTwist12Raw p.a p.α = -fnTwist12Corr p.a p.α := by
  rw [AdmissibleParam.αt_def] at h
  rw [fnTwist12Corr_eq_sheetSign_mul_raw, sheetSign_of_neg h, neg_one_mul, neg_neg]

@[simp] theorem fnTwist12Corr_reg : fnTwist12Corr aReg alphaReg = 0 := by
  rw [fnTwist12Corr_def, alphaReg_def, sheetSign_of_zero tildeAlpha_pi_div_four, zero_mul]

/-- Indexed Fenchel--Nielsen geodesic lengths `ℓ_0, ℓ_1, ℓ_2` on `𝒜`. -/
def fnLength (k : Fin 3) (a : ℝ) : ℝ :=
  match k with | 0 => fnLength12 a | 1 => fnLength12 a | 2 => fnLength3 a

/-- Indexed Fenchel--Nielsen geodesic twists `τ_0, τ_1, τ_2` on `𝒜` (Erratum 1 repair). -/
def fnTwist (k : Fin 3) (a α : ℝ) : ℝ :=
  match k with | 0 => fnTwist12Corr a α | 1 => fnTwist12Corr a α | 2 => fnTwist3 a

@[simp] theorem fnLength_zero (a : ℝ) : fnLength 0 a = fnLength12 a := by rfl
@[simp] theorem fnLength_one (a : ℝ) : fnLength 1 a = fnLength12 a := by rfl
@[simp] theorem fnLength_two (a : ℝ) : fnLength 2 a = fnLength3 a := by rfl
@[simp] theorem fnTwist_zero (a α : ℝ) : fnTwist 0 a α = fnTwist12Corr a α := by rfl
@[simp] theorem fnTwist_one (a α : ℝ) : fnTwist 1 a α = fnTwist12Corr a α := by rfl
@[simp] theorem fnTwist_two (a α : ℝ) : fnTwist 2 a α = fnTwist3 a := by rfl

theorem fnLength_pos (k : Fin 3) (p : AdmissibleParam) : 0 < fnLength k p.a := by
  fin_cases k
  · exact fnLength12_pos p
  · exact fnLength12_pos p
  · exact fnLength3_pos p

private lemma contDiffAt_fnLength12 (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (p.a, p.α) := by
  simp_rw [fnLength12_def]
  have h1a : 1 - p.a ^ 2 ≠ 0 := by nlinarith [p.a_pos, p.a_lt_one]
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 ^ 2 / (1 - q.1 ^ 2)) (p.a, p.α) :=
    (contDiffAt_fst.pow 2).div (contDiffAt_const.sub (contDiffAt_fst.pow 2)) h1a
  have harc : ContDiffAt ℝ ∞ (Real.arcosh ∘ fun q : ℝ × ℝ ↦ q.1 ^ 2 / (1 - q.1 ^ 2))
      (p.a, p.α) :=
    (Real.contDiffAt_arcosh (fnLength12_arg_gt_one p)).comp (p.a, p.α) harg
  exact contDiffAt_const.mul harc

private lemma contDiffAt_fnLength3 (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ fnLength3 q.1) (p.a, p.α) := by
  simp_rw [fnLength3_def]
  have h1a : 1 - p.a ≠ 0 := by linarith [p.a_lt_one]
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (1 + q.1) / (1 - q.1)) (p.a, p.α) :=
    (contDiffAt_const.add contDiffAt_fst).div (contDiffAt_const.sub contDiffAt_fst) h1a
  exact contDiffAt_const.mul (harg.log (div_ne_zero (by linarith [p.a_pos]) h1a))

private lemma contDiffAt_twistSinhArg (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ twistSinhArg q.1 q.2) (p.a, p.α) := by
  simp_rw [twistSinhArg_def, tildeAlpha_def]
  have hαt : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.2 - Real.pi / 4) (p.a, p.α) :=
    contDiffAt_snd.sub contDiffAt_const
  have h2a : 2 * p.a ^ 2 - 1 ≠ 0 := by linarith [p.half_lt_a_sq]
  have hΔ : 2 * p.a ^ 2 * Real.cos (p.α - Real.pi / 4) ^ 2 - 1 ≠ 0 := by
    rw [← tildeAlpha_def, ← AdmissibleParam.αt_def]
    exact p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have hnum : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 2 * Real.cos (q.2 - Real.pi / 4) *
      Real.sin (q.2 - Real.pi / 4) * Real.sqrt (2 * q.1 ^ 2 - 1)) (p.a, p.α) :=
    (((contDiffAt_const.mul hαt.cos).mul hαt.sin).mul
      (((contDiffAt_const.mul (contDiffAt_fst.pow 2)).sub contDiffAt_const).sqrt h2a))
  have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦
      2 * q.1 ^ 2 * Real.cos (q.2 - Real.pi / 4) ^ 2 - 1) (p.a, p.α) :=
    ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).mul (hαt.cos.pow 2)).sub contDiffAt_const
  exact hnum.div hden hΔ

private lemma contDiffAt_fnTwist12Corr (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ fnTwist12Corr q.1 q.2) (p.a, p.α) := by
  refine ((contDiffAt_twistSinhArg p).arsinh).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_admissibleSet.mem_nhds p.mem] with q hq
  have h := fnTwist12Corr_eq_arsinh ⟨q.1, q.2, hq⟩
  rwa [AdmissibleParam.αt_def, ← twistSinhArg_def] at h

private lemma contDiffAt_fnTwist3 (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ fnTwist 2 q.1 q.2) (p.a, p.α) := by
  simp_rw [fnTwist_two, fnTwist3_eq_half_fnLength3]
  exact (contDiffAt_fnLength3 p).div_const 2

/-- Smooth Fenchel--Nielsen length function `ℓ_k` on `admissibleOpens`. -/
def fnLengthFun (k : Fin 3) : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOpens; ℝ⟯ :=
  ⟨fun x ↦ fnLength k x.1.1, by
    fin_cases k
    · exact contMDiff_of_contDiffAt contDiffAt_fnLength12
    · exact contMDiff_of_contDiffAt contDiffAt_fnLength12
    · exact contMDiff_of_contDiffAt contDiffAt_fnLength3⟩

/-- Smooth Fenchel--Nielsen twist function `τ_k` on `admissibleOpens`. -/
def fnTwistFun (k : Fin 3) : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOpens; ℝ⟯ :=
  ⟨fun x ↦ fnTwist k x.1.1 x.1.2, by
    fin_cases k
    · exact contMDiff_of_contDiffAt contDiffAt_fnTwist12Corr
    · exact contMDiff_of_contDiffAt contDiffAt_fnTwist12Corr
    · exact contMDiff_of_contDiffAt contDiffAt_fnTwist3⟩

@[simp] theorem fnLengthFun_apply (k : Fin 3) (x : admissibleOpens) :
    fnLengthFun k x = fnLength k x.1.1 := by rfl
@[simp] theorem fnTwistFun_apply (k : Fin 3) (x : admissibleOpens) :
    fnTwistFun k x = fnTwist k x.1.1 x.1.2 := by rfl

/-- Dehn twist angle `θ_k = 2π τ_k / ℓ_k` (`RieSurfKin.tex`, line 282). -/
def dehnTwistAngle (τ ℓ : ℝ) : ℝ := 2 * Real.pi * τ / ℓ

theorem dehnTwistAngle_def (τ ℓ : ℝ) : dehnTwistAngle τ ℓ = 2 * Real.pi * τ / ℓ := by rfl

/-- Adding one full geodesic length `ℓ` to the twist `τ` shifts `θ = 2π τ / ℓ` by `2π`. -/
theorem dehnTwistAngle_add_length {τ ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    dehnTwistAngle (τ + ℓ) ℓ = dehnTwistAngle τ ℓ + 2 * Real.pi := by
  rw [dehnTwistAngle_def, dehnTwistAngle_def]; field_simp [hℓ]

/-- Integer Dehn twists `τ ↦ τ + n ℓ` shift `θ` by `2π n`. -/
theorem dehnTwistAngle_add_zsmul_length {τ ℓ : ℝ} (hℓ : ℓ ≠ 0) (n : ℤ) :
    dehnTwistAngle (τ + n * ℓ) ℓ = dehnTwistAngle τ ℓ + n * (2 * Real.pi) := by
  rw [dehnTwistAngle_def, dehnTwistAngle_def]; field_simp [hℓ]

/-- A simple Dehn twist `τ_k ↦ τ_k + ℓ_k` shifts `θ_k` on `𝒜` by `2π`
(`RieSurfKin.tex`, line 282–283). -/
theorem dehnTwistAngle_fn_add_length (k : Fin 3) (p : AdmissibleParam) :
    dehnTwistAngle (fnTwist k p.a p.α + fnLength k p.a) (fnLength k p.a) =
      dehnTwistAngle (fnTwist k p.a p.α) (fnLength k p.a) + 2 * Real.pi :=
  dehnTwistAngle_add_length (fnLength_pos k p).ne'

/-- On the third curve `c₃`, `τ₃ = ℓ₃ / 2` corresponds to the constant half-twist `θ₃ = π`. -/
theorem dehnTwistAngle_three_eq_pi (p : AdmissibleParam) :
    dehnTwistAngle (fnTwist3 p.a) (fnLength3 p.a) = Real.pi := by
  have hℓ := (fnLength3_pos p).ne'
  rw [dehnTwistAngle_def, fnTwist3_eq_half_fnLength3]; field_simp [hℓ]

end FenchelNielsen

/-! ### 3. Weil--Petersson Density and Symplectic Two-Form `(𝒜, ω_WP)` -/

section SymplecticForm

theorem wpDensity_pos (p : AdmissibleParam) : 0 < wpDensity p.a p.α := by
  rw [wpDensity_def, ← AdmissibleParam.αt_def]
  exact div_pos (mul_pos (by norm_num) p.a_pos)
    (mul_pos (by nlinarith [p.a_pos, p.a_lt_one]) p.two_mul_a_sq_mul_cos_sq_sub_one_pos)

theorem wpDensity_ne_zero (p : AdmissibleParam) : wpDensity p.a p.α ≠ 0 := (wpDensity_pos p).ne'

private lemma contDiffAt_wpDensity (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ wpDensity q.1 q.2) (p.a, p.α) := by
  simp_rw [wpDensity_def, tildeAlpha_def]
  have h1a : 1 - p.a ^ 2 ≠ 0 := by nlinarith [p.a_pos, p.a_lt_one]
  have hΔ : 2 * p.a ^ 2 * Real.cos (p.α - Real.pi / 4) ^ 2 - 1 ≠ 0 := by
    rw [← tildeAlpha_def, ← AdmissibleParam.αt_def]
    exact p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦
      (1 - q.1 ^ 2) * (2 * q.1 ^ 2 * Real.cos (q.2 - Real.pi / 4) ^ 2 - 1)) (p.a, p.α) :=
    (contDiffAt_const.sub (contDiffAt_fst.pow 2)).mul
      (((contDiffAt_const.mul (contDiffAt_fst.pow 2)).mul
        (((contDiffAt_snd.sub contDiffAt_const).cos).pow 2)).sub contDiffAt_const)
  exact (contDiffAt_const.mul contDiffAt_fst).div hden (mul_ne_zero h1a hΔ)

/-- Smooth Weil--Petersson density function on `admissibleOpens`. -/
def wpDensityFun : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOpens; ℝ⟯ :=
  ⟨fun x ↦ wpDensity x.1.1 x.1.2, contMDiff_of_contDiffAt contDiffAt_wpDensity⟩

@[simp]
theorem wpDensityFun_apply (x : admissibleOpens) :
    wpDensityFun x = wpDensity x.1.1 x.1.2 := by rfl

/-- Coordinate differential one-form `da` on `admissibleOpens`. -/
def daForm : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction coordA)

theorem daForm_def :
    daForm = TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction coordA) := by rfl

/-- Coordinate differential one-form `dα̃` on `admissibleOpens`. -/
def dtildeAlphaForm : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction coordTildeAlpha)

theorem dtildeAlphaForm_def :
    dtildeAlphaForm =
      TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction coordTildeAlpha) := by
  rfl

@[simp]
theorem daForm_apply (x : admissibleOpens) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    daForm.1 x ![v] = (tangentVec x v).1 :=
  mextDeriv_ofFunction_open_apply coordA (fun _ ↦ rfl) hasFDerivAt_fst v

@[simp]
theorem dtildeAlphaForm_apply (x : admissibleOpens) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    dtildeAlphaForm.1 x ![v] = (tangentVec x v).2 := by
  have hg : ∀ y : admissibleOpens, coordTildeAlpha y = y.1.2 - Real.pi / 4 := fun y ↦ by
    rw [coordTildeAlpha_apply, tildeAlpha_def]
  exact mextDeriv_ofFunction_open_apply coordTildeAlpha hg (hasFDerivAt_snd.sub_const _) v

/-- The Weil--Petersson symplectic two-form `ω_WP = wpDensity da ∧ dα̃` on `admissibleOpens`
(`RieSurfKin.tex`, eq. (13)). -/
def wpTwoForm : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) admissibleOpens :=
  TauCeti.SmoothForm.funSMulₗ wpDensityFun (TauCeti.SmoothForm.wedge daForm dtildeAlphaForm)

theorem wpTwoForm_def :
    wpTwoForm = TauCeti.SmoothForm.funSMulₗ wpDensityFun
      (TauCeti.SmoothForm.wedge daForm dtildeAlphaForm) := by rfl

@[simp]
theorem wpTwoForm_apply (x : admissibleOpens) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    wpTwoForm.1 x ![v, w] =
      wpDensity x.1.1 x.1.2 *
        ((tangentVec x v).1 * (tangentVec x w).2 - (tangentVec x w).1 * (tangentVec x v).2) := by
  rw [wpTwoForm_def, TauCeti.SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wpDensityFun_apply,
    TauCeti.SmoothForm.wedge_apply_one_one, daForm_apply, dtildeAlphaForm_apply,
    daForm_apply, dtildeAlphaForm_apply]

theorem wpTwoForm_eval₂ (x : admissibleOpens) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    TauCeti.SmoothBundleForm.eval₂ wpTwoForm x v w =
      wpDensity x.1.1 x.1.2 *
        ((tangentVec x v).1 * (tangentVec x w).2 - (tangentVec x w).1 * (tangentVec x v).2) := by
  rw [TauCeti.SmoothBundleForm.eval₂_apply, wpTwoForm_apply]

/-- `ω_WP` is closed on `admissibleOpens`. -/
theorem wpTwoForm_isClosed : wpTwoForm.IsClosed :=
  TauCeti.SmoothForm.isClosed_of_finrank_le
    (by simp [Module.finrank_prod, Module.finrank_self]) wpTwoForm

/-- `ω_WP` is fiberwise nondegenerate on `admissibleOpens`. -/
theorem wpTwoForm_isNondegenerate : wpTwoForm.IsNondegenerate := by
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x v hv
  have hρ : wpDensity x.1.1 x.1.2 ≠ 0 := wpDensity_ne_zero ⟨x.1.1, x.1.2, x.2⟩
  have h1 : wpDensity x.1.1 x.1.2 * (tangentVec x v).1 = 0 := by
    have h := hv ((tangentVec x).symm (0, 1))
    rw [wpTwoForm_eval₂, ContinuousLinearEquiv.apply_symm_apply] at h
    simpa using h
  have h2 : -(wpDensity x.1.1 x.1.2 * (tangentVec x v).2) = 0 := by
    have h := hv ((tangentVec x).symm (1, 0))
    rw [wpTwoForm_eval₂, ContinuousLinearEquiv.apply_symm_apply] at h
    simpa [mul_comm] using h
  apply (tangentVec x).injective
  rw [map_zero]
  ext
  · exact (mul_eq_zero.mp h1).resolve_left hρ
  · exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left hρ

/-- `(𝒜, ω_WP)` is a smooth symplectic two-manifold (`RieSurfKin.tex`, line 301–302). -/
theorem wpTwoForm_isSymplectic : wpTwoForm.IsSymplectic :=
  ⟨wpTwoForm_isClosed, wpTwoForm_isNondegenerate⟩

end SymplecticForm

/-! ### 4. Fenchel--Nielsen Jacobian Pullback Identity -/

section WolpertPullback

/-- Differential one-form `dℓ_k` on `admissibleOpens`. -/
def dFnLength (k : Fin 3) : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction (fnLengthFun k))

theorem dFnLength_def (k : Fin 3) :
    dFnLength k =
      TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction (fnLengthFun k)) := by rfl

/-- Differential one-form `dτ_k` on `admissibleOpens`. -/
def dFnTwist (k : Fin 3) : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) admissibleOpens ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction (fnTwistFun k))

theorem dFnTwist_def (k : Fin 3) :
    dFnTwist k =
      TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction (fnTwistFun k)) := by rfl

/-- Wolpert's Fenchel--Nielsen pullback two-form `(1 / 2) ∑_{k=1}^3 dℓ_k ∧ dτ_k`
(`RieSurfKin.tex`, eq. (12)). -/
def fnPullbackTwoForm : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) admissibleOpens :=
  (1 / 2 : ℝ) • ∑ k : Fin 3, TauCeti.SmoothForm.wedge (dFnLength k) (dFnTwist k)

theorem fnPullbackTwoForm_def :
    fnPullbackTwoForm =
      (1 / 2 : ℝ) • ∑ k : Fin 3, TauCeti.SmoothForm.wedge (dFnLength k) (dFnTwist k) := by
  rfl

/-- Derivative `dℓ_{1,2}/da = 4a / ((1 - a²) √(2a² - 1))`. -/
theorem hasDerivAt_fnLength12 (p : AdmissibleParam) :
    HasDerivAt fnLength12 (4 * p.a / ((1 - p.a ^ 2) * Real.sqrt (2 * p.a ^ 2 - 1))) p.a := by
  have h1a : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  have h2a : 0 < 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
  have hsqrt : 0 < Real.sqrt (2 * p.a ^ 2 - 1) := Real.sqrt_pos.mpr h2a
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.a) p.a :=
    (hasDerivAt_pow 2 p.a).congr_deriv (by simp)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * p.a)) p.a :=
    ((hasDerivAt_const p.a 1).fun_sub (hasDerivAt_pow 2 p.a)).congr_deriv (by simp)
  have harc := ((Real.hasDerivAt_arcosh (fnLength12_arg_gt_one p)).comp p.a
    (hnum.fun_div hden h1a.ne')).const_mul 2
  dsimp only [Function.comp_def] at harc
  have heq : (fun t ↦ 2 * Real.arcosh (t ^ 2 / (1 - t ^ 2))) = fnLength12 :=
    funext fun t ↦ (fnLength12_def t).symm
  rw [heq] at harc
  refine harc.congr_deriv ?_
  have hsq : Real.sqrt ((p.a ^ 2 / (1 - p.a ^ 2)) ^ 2 - 1) =
      Real.sqrt (2 * p.a ^ 2 - 1) / (1 - p.a ^ 2) := by
    have hid : (p.a ^ 2 / (1 - p.a ^ 2)) ^ 2 - 1 = (2 * p.a ^ 2 - 1) / (1 - p.a ^ 2) ^ 2 := by
      rw [div_pow, div_sub_one (pow_ne_zero 2 h1a.ne')]; ring
    rw [hid, Real.sqrt_div h2a.le, Real.sqrt_sq h1a.le]
  rw [hsq, inv_div]; field_simp [h1a.ne', hsqrt.ne']; ring

/-- Derivative `dℓ₃/da = 4 / (1 - a²)`. -/
theorem hasDerivAt_fnLength3 (p : AdmissibleParam) :
    HasDerivAt fnLength3 (4 / (1 - p.a ^ 2)) p.a := by
  have h1a : 1 - p.a ≠ 0 := by linarith [p.a_lt_one]
  have h1pa : 1 + p.a ≠ 0 := by linarith [p.a_pos]
  have h1a2 : 1 - p.a ^ 2 ≠ 0 := by
    rw [show 1 - p.a ^ 2 = (1 - p.a) * (1 + p.a) by ring]; exact mul_ne_zero h1a h1pa
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 p.a :=
    ((hasDerivAt_const p.a 1).fun_add (hasDerivAt_id p.a)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p.a :=
    ((hasDerivAt_const p.a 1).fun_sub (hasDerivAt_id p.a)).congr_deriv (by ring)
  have hlog := ((hnum.fun_div hden h1a).log (div_ne_zero h1pa h1a)).const_mul 2
  have heq : (fun t ↦ 2 * Real.log ((1 + t) / (1 - t))) = fnLength3 :=
    funext fun t ↦ (fnLength3_def t).symm
  rw [heq] at hlog
  refine hlog.congr_deriv ?_
  field_simp [h1a, h1pa, h1a2]; ring

/-- Partial derivative `∂τ₁/∂α = 2 √(2a² - 1) / (2a² cos² α̃ - 1)` everywhere on `𝒜`,
including smoothly across the symmetry axis `α̃ = 0`. -/
theorem hasDerivAt_fnTwist12Corr_alpha (p : AdmissibleParam) :
    HasDerivAt (fun α ↦ fnTwist12Corr p.a α)
      (2 * Real.sqrt (2 * p.a ^ 2 - 1) / (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1)) p.α := by
  have hΔ := p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have hαt : HasDerivAt tildeAlpha 1 p.α := by
    have h := (hasDerivAt_id p.α).fun_sub (hasDerivAt_const p.α (Real.pi / 4))
    dsimp only [id_eq] at h
    have heq : (fun t : ℝ ↦ t - Real.pi / 4) = tildeAlpha :=
      funext fun t ↦ (tildeAlpha_def t).symm
    rw [heq] at h
    exact h.congr_deriv (by ring)
  have hcos : HasDerivAt (fun α ↦ Real.cos (tildeAlpha α)) (-Real.sin p.αt) p.α := by
    have hc := (Real.hasDerivAt_cos (tildeAlpha p.α)).comp p.α hαt
    dsimp only [Function.comp_def] at hc
    rwa [← AdmissibleParam.αt_def, mul_one] at hc
  have hsin : HasDerivAt (fun α ↦ Real.sin (tildeAlpha α)) (Real.cos p.αt) p.α := by
    have hs := (Real.hasDerivAt_sin (tildeAlpha p.α)).comp p.α hαt
    dsimp only [Function.comp_def] at hs
    rwa [← AdmissibleParam.αt_def, mul_one] at hs
  have hnum : HasDerivAt
      (fun α ↦ 2 * Real.cos (tildeAlpha α) * Real.sin (tildeAlpha α) *
        Real.sqrt (2 * p.a ^ 2 - 1))
      (2 * (Real.cos p.αt ^ 2 - Real.sin p.αt ^ 2) * Real.sqrt (2 * p.a ^ 2 - 1)) p.α := by
    have hm := ((((hasDerivAt_const p.α 2).fun_mul hcos).fun_mul hsin).fun_mul
      (hasDerivAt_const p.α (Real.sqrt (2 * p.a ^ 2 - 1))))
    refine hm.congr_deriv ?_
    rw [AdmissibleParam.αt_def]; ring
  have hden : HasDerivAt (fun α ↦ 2 * p.a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1)
      (-4 * p.a ^ 2 * Real.cos p.αt * Real.sin p.αt) p.α := by
    have hd := (((hasDerivAt_const p.α (2 * p.a ^ 2)).fun_mul (hcos.pow 2)).fun_sub
      (hasDerivAt_const p.α 1))
    refine hd.congr_deriv ?_
    rw [AdmissibleParam.αt_def]; ring
  have hq' := hnum.fun_div hden (by rwa [← AdmissibleParam.αt_def])
  simp only [← AdmissibleParam.αt_def] at hq'
  have hq : HasDerivAt (fun α ↦ twistSinhArg p.a α) _ p.α := hq'
  have hev : (fun α ↦ fnTwist12Corr p.a α) =ᶠ[𝓝 p.α]
      (fun α ↦ Real.arsinh (twistSinhArg p.a α)) := by
    have hopen : IsOpen {α : ℝ | (p.a, α) ∈ admissibleSet} :=
      isOpen_admissibleSet.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen.mem_nhds p.mem] with α hα
    have h := fnTwist12Corr_eq_arsinh ⟨p.a, α, hα⟩
    rwa [AdmissibleParam.αt_def, ← twistSinhArg_def] at h
  refine (hq.arsinh.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sqrt_one_add_twistSinhArg_sq p, smul_eq_mul, inv_div]
  have htrig : Real.sin p.αt ^ 2 = 1 - Real.cos p.αt ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p.αt]
  have hnum_pos : (2 * p.a ^ 2 - 2) * Real.cos p.αt ^ 2 + 1 ≠ 0 := by
    have heq : (2 * p.a ^ 2 - 2) * Real.cos p.αt ^ 2 + 1 =
        (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) + 2 * (1 - Real.cos p.αt ^ 2) := by ring
    have hpos : 0 < (2 * p.a ^ 2 - 2) * Real.cos p.αt ^ 2 + 1 := by
      rw [heq, ← htrig]
      linarith [p.two_mul_a_sq_mul_cos_sq_sub_one_pos, sq_nonneg (Real.sin p.αt)]
    exact hpos.ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hnum_pos (pow_ne_zero 2 hΔ)) hΔ]
  ring_nf
  simp only [htrig]
  ring

private lemma hasFDerivAt_fnLength12 (p : AdmissibleParam) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ fnLength12 q.1)
      ((4 * p.a / ((1 - p.a ^ 2) * Real.sqrt (2 * p.a ^ 2 - 1))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) (p.a, p.α) := by
  have h : HasFDerivAt (fnLength12 ∘ Prod.fst)
      ((4 * p.a / ((1 - p.a ^ 2) * Real.sqrt (2 * p.a ^ 2 - 1))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) (p.a, p.α) :=
    (hasDerivAt_fnLength12 p).comp_hasFDerivAt (p.a, p.α)
      (hasFDerivAt_fst (p := (p.a, p.α)))
  exact h

private lemma dFnLength_zero_apply (x : admissibleOpens) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    (dFnLength 0).1 x ![v] =
      (4 * x.1.1 / ((1 - x.1.1 ^ 2) * Real.sqrt (2 * x.1.1 ^ 2 - 1))) * (tangentVec x v).1 :=
  mextDeriv_ofFunction_open_apply (fnLengthFun 0) (fun _ ↦ rfl)
    (hasFDerivAt_fnLength12 ⟨x.1.1, x.1.2, x.2⟩) v

private lemma dFnTwist_zero_apply (x : admissibleOpens) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    (dFnTwist 0).1 x ![v] =
      (tangentVec x v).1 * fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Corr q.1 q.2) x.1 (1, 0) +
        (tangentVec x v).2 * (2 * Real.sqrt (2 * x.1.1 ^ 2 - 1) /
          (2 * x.1.1 ^ 2 * Real.cos (tildeAlpha x.1.2) ^ 2 - 1)) := by
  let p : AdmissibleParam := ⟨x.1.1, x.1.2, x.2⟩
  let g : ℝ × ℝ → ℝ := fun q ↦ fnTwist12Corr q.1 q.2
  have hg_diff : DifferentiableAt ℝ g x.1 :=
    (contDiffAt_fnTwist12Corr p).differentiableAt (by simp)
  have hL := hg_diff.hasFDerivAt
  have hm := mextDeriv_ofFunction_open_apply (fnTwistFun 0) (fun _ ↦ rfl) hL v
  have hcurve : HasDerivAt (fun α : ℝ ↦ (p.a, α)) ((0 : ℝ), (1 : ℝ)) p.α :=
    (hasDerivAt_const p.α p.a).prodMk (hasDerivAt_id p.α)
  have hcomp : HasDerivAt (fun α ↦ fnTwist12Corr p.a α) (fderiv ℝ g x.1 (0, 1)) p.α := by
    simpa [g, Function.comp_def, p] using hL.comp_hasDerivAt p.α hcurve
  have h01 : fderiv ℝ g x.1 (0, 1) =
      2 * Real.sqrt (2 * p.a ^ 2 - 1) / (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) :=
    hcomp.unique (hasDerivAt_fnTwist12Corr_alpha p)
  let u : ℝ × ℝ := tangentVec x v
  have hv : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [dFnTwist, hm]
  change (fderiv ℝ g x.1) u = _
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h01, AdmissibleParam.αt_def]

private lemma wpDensity_eq_deriv_mul (p : AdmissibleParam) :
    (4 * p.a / ((1 - p.a ^ 2) * Real.sqrt (2 * p.a ^ 2 - 1))) *
      (2 * Real.sqrt (2 * p.a ^ 2 - 1) / (2 * p.a ^ 2 * Real.cos (tildeAlpha p.α) ^ 2 - 1)) =
      wpDensity p.a p.α := by
  have h1a : 1 - p.a ^ 2 ≠ 0 := by nlinarith [p.a_pos, p.a_lt_one]
  have h2a : Real.sqrt (2 * p.a ^ 2 - 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [p.half_lt_a_sq])).ne'
  have hΔ : 2 * p.a ^ 2 * Real.cos (tildeAlpha p.α) ^ 2 - 1 ≠ 0 := by
    rw [← AdmissibleParam.αt_def]; exact p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  rw [wpDensity_def, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1a h2a) hΔ) (mul_ne_zero h1a hΔ)]
  ring

/-- `dℓ₁ ∧ dτ₁ = ω_WP` on `admissibleOpens`. -/
theorem dFnLength_wedge_dFnTwist_zero_eq_wpTwoForm :
    TauCeti.SmoothForm.wedge (dFnLength 0) (dFnTwist 0) = wpTwoForm := by
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro x v w
  let p : AdmissibleParam := ⟨x.1.1, x.1.2, x.2⟩
  rw [TauCeti.SmoothForm.eval₂_wedge_one_one, dFnLength_zero_apply, dFnLength_zero_apply,
    dFnTwist_zero_apply, dFnTwist_zero_apply, wpTwoForm_eval₂, ← wpDensity_eq_deriv_mul p]
  change (4 * x.1.1 / ((1 - x.1.1 ^ 2) * Real.sqrt (2 * x.1.1 ^ 2 - 1)) * (tangentVec x v).1) *
      _ - _ = _
  ring

theorem dFnLength_one_eq_zero : dFnLength 1 = dFnLength 0 := by rfl

theorem dFnTwist_one_eq_zero : dFnTwist 1 = dFnTwist 0 := by rfl

/-- `dℓ₃ ∧ dτ₃ = 0` on `admissibleOpens` because `τ₃ = ℓ₃ / 2`. -/
theorem dFnLength_wedge_dFnTwist_two_eq_zero :
    TauCeti.SmoothForm.wedge (dFnLength 2) (dFnTwist 2) = 0 := by
  have h0 : TauCeti.SmoothForm.ofFunction (fnTwistFun 2) =
      (1 / 2 : ℝ) • TauCeti.SmoothForm.ofFunction (fnLengthFun 2) := by
    apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
    simp only [TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply,
      SetLike.val_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      fnTwistFun_apply, fnLengthFun_apply, fnTwist_two, fnLength_two, fnTwist3_eq_half_fnLength3]
    ring
  have htau : dFnTwist 2 = (1 / 2 : ℝ) • dFnLength 2 := by rw [dFnTwist, h0, map_smul, dFnLength]
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro x v w
  rw [TauCeti.SmoothForm.eval₂_wedge_one_one, htau]
  simp only [SetLike.val_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    TauCeti.SmoothBundleForm.eval₂_apply]
  change _ = (0 : ℝ)
  ring

/-- **Wolpert--Fenchel--Nielsen Jacobian identity (`RieSurfKin.tex`, eqs. (12)–(13))**:
`(1 / 2) ∑_{k=1}^3 dℓ_k ∧ dτ_k = ω_WP` on `admissibleOpens`. -/
theorem fnPullbackTwoForm_eq_wpTwoForm : fnPullbackTwoForm = wpTwoForm := by
  rw [fnPullbackTwoForm_def, Fin.sum_univ_three, dFnLength_one_eq_zero, dFnTwist_one_eq_zero,
    dFnLength_wedge_dFnTwist_zero_eq_wpTwoForm, dFnLength_wedge_dFnTwist_two_eq_zero, add_zero,
    ← two_smul ℝ wpTwoForm, smul_smul]
  norm_num

end WolpertPullback

/-! ### 5. `ℤ₂` Involution `(a, α̃) ↔ (b, -α̃)` Invariance -/

section Z2Symmetry

private lemma dual_mem_admissibleSet (p : AdmissibleParam) :
    (bParam p.a p.α, Real.pi / 2 - p.α) ∈ admissibleSet := by
  have ht : tildeAlpha (Real.pi / 2 - p.α) = -p.αt := by
    rw [tildeAlpha_def, AdmissibleParam.αt_def, tildeAlpha_def]; ring
  rw [mem_admissibleSet_iff]
  exact ⟨by rw [ht]; linarith [p.αt_lt], by rw [ht]; linarith [p.αt_gt],
    bParam_lt_inv_sqrt_two_or_mem p, bParam_lt_one p⟩

private lemma bParam_dual (p : AdmissibleParam) :
    bParam (bParam p.a p.α) (Real.pi / 2 - p.α) = p.a := by
  have hcos_eq : Real.cos (tildeAlpha (Real.pi / 2 - p.α)) = Real.cos (tildeAlpha p.α) := by
    rw [tildeAlpha_def, tildeAlpha_def,
      show Real.pi / 2 - p.α - Real.pi / 4 = -(p.α - Real.pi / 4) by ring, Real.cos_neg]
  have hc : Real.cos (tildeAlpha p.α) ≠ 0 := by
    rw [← AdmissibleParam.αt_def]; exact p.cos_αt_pos.ne'
  have ha := p.a_pos.ne'
  rw [bParam_def, bParam_def, hcos_eq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt 2 * (Real.sqrt 2 * p.a * Real.cos (tildeAlpha p.α))⁻¹ *
      Real.cos (tildeAlpha p.α) = p.a⁻¹ := by field_simp [hc, ha]
  rw [hmul, inv_inv]

/-- The `ℤ₂` involution `(a, α) ↦ (b(a, α), π / 2 - α)` on `admissibleOpens`
(`RieSurfKin.tex`, eq. (14)). -/
def dualOpensMap (x : admissibleOpens) : admissibleOpens :=
  ⟨(bParam x.1.1 x.1.2, Real.pi / 2 - x.1.2), dual_mem_admissibleSet ⟨x.1.1, x.1.2, x.2⟩⟩

@[simp] theorem dualOpensMap_coe (x : admissibleOpens) :
    (dualOpensMap x : ℝ × ℝ) = (bParam x.1.1 x.1.2, Real.pi / 2 - x.1.2) := by rfl

theorem dualOpensMap_involutive : Function.Involutive dualOpensMap := fun x ↦ by
  apply Subtype.ext; ext
  · exact bParam_dual ⟨x.1.1, x.1.2, x.2⟩
  · change Real.pi / 2 - (Real.pi / 2 - x.1.2) = x.1.2; ring

private lemma contDiffAt_bParam (p : AdmissibleParam) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bParam q.1 q.2) (p.a, p.α) := by
  simp_rw [bParam_def, tildeAlpha_def]
  have hc : Real.cos (p.α - Real.pi / 4) ≠ 0 := by
    rw [← tildeAlpha_def, ← AdmissibleParam.αt_def]; exact p.cos_αt_pos.ne'
  have hden := mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    p.a_pos.ne') hc
  have hprod : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ ↦ Real.sqrt 2 * q.1 * Real.cos (q.2 - Real.pi / 4)) (p.a, p.α) :=
    (contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_snd.sub contDiffAt_const).cos
  exact hprod.inv hden

theorem contMDiff_dualOpensMap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ dualOpensMap := by
  rw [← ContMDiff.subtypeVal_comp_iff]; intro x
  exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr
    ((contDiffAt_bParam ⟨x.1.1, x.1.2, x.2⟩).prodMk (contDiffAt_const.sub contDiffAt_snd)))

/-- Smooth `ℤ₂` diffeomorphism `(a, α̃) ↔ (b, -α̃)` of `admissibleOpens`
(`RieSurfKin.tex`, eq. (14)). -/
def dualDiffeomorph : admissibleOpens ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ admissibleOpens where
  toFun := dualOpensMap
  invFun := dualOpensMap
  left_inv := dualOpensMap_involutive
  right_inv := dualOpensMap_involutive
  contMDiff_toFun := contMDiff_dualOpensMap
  contMDiff_invFun := contMDiff_dualOpensMap

@[simp] theorem dualDiffeomorph_apply (x : admissibleOpens) :
    dualDiffeomorph x = dualOpensMap x := by rfl
@[simp] theorem dualDiffeomorph_symm : dualDiffeomorph.symm = dualDiffeomorph := by rfl

/-- Density-Jacobian identity `wpDensity(b, π/2 - α) * (b / a) = wpDensity(a, α)`
(`RieSurfKin.tex`, eqs. (13)–(14)). -/
theorem wpDensity_dual_mul_jacobian (p : AdmissibleParam) :
    wpDensity (bParam p.a p.α) (Real.pi / 2 - p.α) * (bParam p.a p.α / p.a) =
      wpDensity p.a p.α := by
  have ha := p.a_pos.ne'
  have h1a : 1 - p.a ^ 2 ≠ 0 := by nlinarith [p.a_pos, p.a_lt_one]
  have hc := p.cos_αt_pos.ne'
  have hΔ := p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have hcos_dual : Real.cos (tildeAlpha (Real.pi / 2 - p.α)) = Real.cos p.αt := by
    rw [AdmissibleParam.αt_def, tildeAlpha_def, tildeAlpha_def,
      show Real.pi / 2 - p.α - Real.pi / 4 = -(p.α - Real.pi / 4) by ring, Real.cos_neg]
  have hb2 : bParam p.a p.α ^ 2 = (2 * p.a ^ 2 * Real.cos p.αt ^ 2)⁻¹ := by
    rw [bParam_def, ← AdmissibleParam.αt_def, inv_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
  have h1b : 1 - bParam p.a p.α ^ 2 ≠ 0 := by nlinarith [bParam_pos p, bParam_lt_one p]
  have h2b : 2 * bParam p.a p.α ^ 2 * Real.cos p.αt ^ 2 - 1 ≠ 0 := by
    rw [hb2, show 2 * (2 * p.a ^ 2 * Real.cos p.αt ^ 2)⁻¹ * Real.cos p.αt ^ 2 - 1 =
        (1 - p.a ^ 2) / p.a ^ 2 by field_simp [ha, hc]]
    exact div_ne_zero h1a (pow_ne_zero 2 ha)
  rw [wpDensity_def, wpDensity_def, hcos_dual, ← AdmissibleParam.αt_def, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1b h2b) ha) (mul_ne_zero h1a hΔ)]
  ring_nf
  simp only [show bParam p.a p.α ^ 4 = (bParam p.a p.α ^ 2) ^ 2 by ring, hb2]
  field_simp [ha, hc]
  ring

private lemma hasDerivAt_bParam_a (p : AdmissibleParam) :
    HasDerivAt (fun t : ℝ ↦ bParam t p.α) (-(bParam p.a p.α / p.a)) p.a := by
  have ha := p.a_pos.ne'
  have hconst : Real.sqrt 2 * Real.cos p.αt ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' p.cos_αt_pos.ne'
  have hfun : (fun t : ℝ ↦ bParam t p.α) = fun t ↦ (Real.sqrt 2 * Real.cos p.αt)⁻¹ * t⁻¹ := by
    funext t; rw [bParam_def, ← AdmissibleParam.αt_def, mul_right_comm, mul_inv]
  rw [hfun]
  refine ((hasDerivAt_inv ha).const_mul (Real.sqrt 2 * Real.cos p.αt)⁻¹).congr_deriv ?_
  rw [bParam_def, ← AdmissibleParam.αt_def]; field_simp [ha, hconst]

/-- **Symplectic invariance under the `ℤ₂` involution (`RieSurfKin.tex`, eq. (14))**:
`dualDiffeomorph^* ω_WP = ω_WP`. -/
theorem mpullback_dualDiffeomorph_wpTwoForm :
    TauCeti.SmoothForm.mpullback dualDiffeomorph dualDiffeomorph.contMDiff wpTwoForm =
      wpTwoForm := by
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro x v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, wpTwoForm_eval₂, wpTwoForm_eval₂]
  let p : AdmissibleParam := ⟨x.1.1, x.1.2, x.2⟩
  let dualRaw : ℝ × ℝ → ℝ × ℝ := fun q ↦ (bParam q.1 q.2, Real.pi / 2 - q.2)
  have hdiff : DifferentiableAt ℝ dualRaw x.1 :=
    ((contDiffAt_bParam p).prodMk (contDiffAt_const.sub contDiffAt_snd)).differentiableAt
      (by simp)
  have hmf_eq (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      tangentVec (dualDiffeomorph x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) dualDiffeomorph x u) =
        fderiv ℝ dualRaw x.1 (tangentVec x u) := by
    have hcomp : Subtype.val ∘ ⇑dualDiffeomorph = dualRaw ∘ Subtype.val :=
      funext fun y ↦ by simp [dualDiffeomorph_apply, dualOpensMap_coe, dualRaw]
    have h := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
      (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (A := dualRaw) hcomp u
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) dualRaw x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv x u) =
        fderiv ℝ dualRaw x.1 (tangentVec x u) := by
      rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
      exact congrArg (fderiv ℝ dualRaw x.1)
        (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _).symm
    rw [tangentVec_def, ContinuousLinearEquiv.trans_apply, h]
    exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ)
      (dualDiffeomorph x : ℝ × ℝ) _).trans h1
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.pi / 2 - q.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) x.1 :=
    (hasFDerivAt_snd (p := x.1)).const_sub (Real.pi / 2)
  have hsnd_val (u : ℝ × ℝ) : (fderiv ℝ dualRaw x.1 u).2 = -u.2 := by
    have hcomp := (hasFDerivAt_snd (p := dualRaw x.1)).comp x.1 hdiff.hasFDerivAt
    simpa using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L u) (hcomp.unique hfst)
  have hcurve : HasDerivAt (fun t : ℝ ↦ (t, p.α)) ((1 : ℝ), (0 : ℝ)) p.a :=
    (hasDerivAt_id p.a).prodMk (hasDerivAt_const p.a p.α)
  have h10 : (fderiv ℝ dualRaw x.1 (1, 0)).1 = -(bParam p.a p.α / p.a) := by
    have hcomp := (hasFDerivAt_fst (p := dualRaw x.1)).comp_hasDerivAt p.a
      (hdiff.hasFDerivAt.comp_hasDerivAt p.a hcurve)
    have heq : (Prod.fst ∘ dualRaw ∘ fun t : ℝ ↦ (t, p.α)) = fun t : ℝ ↦ bParam t p.α := rfl
    rw [heq] at hcomp
    exact hcomp.unique (hasDerivAt_bParam_a p)
  have hlin (u : ℝ × ℝ) : (fderiv ℝ dualRaw x.1 u).1 =
      u.1 * (-(bParam p.a p.α / p.a)) + u.2 * (fderiv ℝ dualRaw x.1 (0, 1)).1 := by
    have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      smul_eq_mul, smul_eq_mul, h10]
  rw [hmf_eq v, hmf_eq w, dualDiffeomorph_apply, dualOpensMap_coe,
    hsnd_val (tangentVec x v), hsnd_val (tangentVec x w),
    hlin (tangentVec x v), hlin (tangentVec x w)]
  have hid : ((tangentVec x v).1 * -(bParam p.a p.α / p.a) +
      (tangentVec x v).2 * (fderiv ℝ dualRaw x.1 (0, 1)).1) * -(tangentVec x w).2 -
      ((tangentVec x w).1 * -(bParam p.a p.α / p.a) +
      (tangentVec x w).2 * (fderiv ℝ dualRaw x.1 (0, 1)).1) * -(tangentVec x v).2 =
      (bParam p.a p.α / p.a) *
        ((tangentVec x v).1 * (tangentVec x w).2 - (tangentVec x w).1 * (tangentVec x v).2) := by
    ring
  rw [hid, ← mul_assoc, wpDensity_dual_mul_jacobian p]

/-- `dualDiffeomorph` belongs to the symplectomorphism stabilizer group of `ω_WP`. -/
theorem dualDiffeomorph_mem_diffeomorphStabilizer :
    dualDiffeomorph ∈ TauCeti.SmoothForm.diffeomorphStabilizer wpTwoForm :=
  TauCeti.SmoothForm.mem_diffeomorphStabilizer.mpr mpullback_dualDiffeomorph_wpTwoForm

/-- Under the `ℤ₂` involution `(a, α̃) ↔ (b, -α̃)` giving a second pants decomposition with
lengths `ℓ'_k = ℓ_k ∘ dual` and twists `τ'_k = τ_k ∘ dual`, the resulting Fenchel--Nielsen form
`(1 / 2) ∑ dℓ'_k ∧ dτ'_k` still equals `ω_WP` (`RieSurfKin.tex`, eq. (14)). -/
theorem fnPullbackTwoForm_dual_eq_wpTwoForm :
    (1 / 2 : ℝ) • ∑ k : Fin 3, TauCeti.SmoothForm.wedge
        (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0
          (TauCeti.SmoothForm.ofFunction
            ((fnLengthFun k).comp dualDiffeomorph.toContMDiffMap)))
        (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0
          (TauCeti.SmoothForm.ofFunction
            ((fnTwistFun k).comp dualDiffeomorph.toContMDiffMap))) =
      wpTwoForm := by
  have hcomp_len (k : Fin 3) :
      TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0
          (TauCeti.SmoothForm.ofFunction
            ((fnLengthFun k).comp dualDiffeomorph.toContMDiffMap)) =
        TauCeti.SmoothForm.mpullback dualDiffeomorph dualDiffeomorph.contMDiff (dFnLength k) := by
    rw [dFnLength, ← TauCeti.SmoothForm.mextDerivₗ_mpullback]
    congr 1; apply Subtype.ext
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_ofFunction,
      TauCeti.SmoothForm.coe_ofFunction, TauCeti.mpullback_ofFunction]; rfl
  have hcomp_tw (k : Fin 3) :
      TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0
          (TauCeti.SmoothForm.ofFunction
            ((fnTwistFun k).comp dualDiffeomorph.toContMDiffMap)) =
        TauCeti.SmoothForm.mpullback dualDiffeomorph dualDiffeomorph.contMDiff (dFnTwist k) := by
    rw [dFnTwist, ← TauCeti.SmoothForm.mextDerivₗ_mpullback]
    congr 1; apply Subtype.ext
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_ofFunction,
      TauCeti.SmoothForm.coe_ofFunction, TauCeti.mpullback_ofFunction]; rfl
  simp_rw [hcomp_len, hcomp_tw, ← TauCeti.SmoothForm.mpullback_wedge, ← map_sum, ← map_smul]
  change TauCeti.SmoothForm.mpullback dualDiffeomorph dualDiffeomorph.contMDiff
    fnPullbackTwoForm = wpTwoForm
  rw [fnPullbackTwoForm_eq_wpTwoForm, mpullback_dualDiffeomorph_wpTwoForm]

end Z2Symmetry

/-! ### 6. Un-signed Source Formula Sign Reversal (Erratum 1) -/

section Erratum1Sign

/-- On the negative sheet `α̃ < 0`, the un-signed source formula `fnTwist12Raw` agrees locally
with `-fnTwist12Corr`, reversing `∂τ₁/∂α`. -/
theorem hasFDerivAt_fnTwist12Raw_of_neg (p : AdmissibleParam) (h : p.αt < 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2)
      (-fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Corr q.1 q.2) (p.a, p.α)) (p.a, p.α) := by
  have hopen : IsOpen (admissibleSet ∩ {q : ℝ × ℝ | tildeAlpha q.2 < 0}) := by
    refine isOpen_admissibleSet.inter (isOpen_lt ?_ continuous_const)
    simp_rw [tildeAlpha_def]; exact continuous_snd.sub continuous_const
  have hmem : (p.a, p.α) ∈ admissibleSet ∩ {q : ℝ × ℝ | tildeAlpha q.2 < 0} :=
    ⟨p.mem, by simpa [Set.mem_ofPred_eq, ← AdmissibleParam.αt_def] using h⟩
  have hev : (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) =ᶠ[𝓝 (p.a, p.α)]
      (fun q : ℝ × ℝ ↦ -fnTwist12Corr q.1 q.2) := by
    filter_upwards [hopen.mem_nhds hmem] with q ⟨hq1, hq2⟩
    exact fnTwist12Raw_eq_neg_fnTwist12Corr_of_neg ⟨q.1, q.2, hq1⟩
      (by simpa [AdmissibleParam.αt_def] using hq2)
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ fnTwist12Corr q.1 q.2) (p.a, p.α) :=
    (contDiffAt_fnTwist12Corr p).differentiableAt (by simp)
  exact hd.hasFDerivAt.neg.congr_of_eventuallyEq hev

/-- On the negative sheet `α̃ < 0`, the un-signed source wedge `dℓ₁ ∧ dτ₁^{raw}` equals
`-wpTwoForm` (Erratum 1). -/
theorem fnLength12_wedge_fnTwist12Raw_of_neg (p : AdmissibleParam) (h : p.αt < 0)
    (v w : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (p.a, p.α) v *
        fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) (p.a, p.α) w -
      fderiv ℝ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (p.a, p.α) w *
        fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) (p.a, p.α) v =
      -(wpDensity p.a p.α * (v.1 * w.2 - w.1 * v.2)) := by
  let x : admissibleOpens := admissibleParamEquivOpens p
  have hL (u : ℝ × ℝ) :
      fderiv ℝ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (p.a, p.α) u =
        (dFnLength 0).1 x ![(tangentVec x).symm u] := by
    rw [(hasFDerivAt_fnLength12 p).fderiv, dFnLength_zero_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hT (u : ℝ × ℝ) :
      fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) (p.a, p.α) u =
        -(dFnTwist 0).1 x ![(tangentVec x).symm u] := by
    rw [(hasFDerivAt_fnTwist12Raw_of_neg p h).fderiv, neg_apply]
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ fnTwist12Corr q.1 q.2) (p.a, p.α) :=
      (contDiffAt_fnTwist12Corr p).differentiableAt (by simp)
    have hm := mextDeriv_ofFunction_open_apply (fnTwistFun 0) (fun _ ↦ rfl) hd.hasFDerivAt
      ((tangentVec x).symm u)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hm
    change -(fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Corr q.1 q.2) (p.a, p.α) u) =
      -((dFnTwist 0).1 x ![(tangentVec x).symm u])
    rw [dFnTwist, hm]
  have hwp := congrArg (fun f : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) admissibleOpens ↦
      TauCeti.SmoothBundleForm.eval₂ f x ((tangentVec x).symm v) ((tangentVec x).symm w))
    dFnLength_wedge_dFnTwist_zero_eq_wpTwoForm
  rw [TauCeti.SmoothForm.eval₂_wedge_one_one, wpTwoForm_eval₂,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hwp
  rw [hL v, hL w, hT v, hT w]
  calc
    (dFnLength 0).1 x ![(tangentVec x).symm v] * -(dFnTwist 0).1 x ![(tangentVec x).symm w] -
        (dFnLength 0).1 x ![(tangentVec x).symm w] * -(dFnTwist 0).1 x ![(tangentVec x).symm v] =
      -((dFnLength 0).1 x ![(tangentVec x).symm v] * (dFnTwist 0).1 x ![(tangentVec x).symm w] -
        (dFnLength 0).1 x ![(tangentVec x).symm w] * (dFnTwist 0).1 x ![(tangentVec x).symm v]) :=
      by ring
    _ = -(wpDensity p.a p.α * (v.1 * w.2 - w.1 * v.2)) := by rw [hwp]; rfl

end Erratum1Sign

end Papers.arxiv_1608_05340

end
