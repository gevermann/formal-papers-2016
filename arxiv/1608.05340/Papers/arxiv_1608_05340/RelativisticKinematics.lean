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

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_1608_05340.CanonicalSymplectic
public import Papers.arxiv_1608_05340.CanonicalVariables
public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.DiscreteSeriesQuantization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Relativistic Kinematics: Darboux Brackets and `su(1,1)` / Witt Algebras

Formalization of the action--angle Darboux symplectic structure, `su(1,1)` and Witt Poisson
algebras, real `so(2,1)` Hamilton equations, and the `su(1,1)` matrix Lie subalgebra from §4
(`RieSurfKin.tex:465-494`, eqs. (30)–(31), (36)–(38)) of Nazarenko & Kulinich (`arXiv:1608.05340`),
under standard Lean axioms. The observable matrix `ℳ` and `SU(1,1)` canonicality live in
`SU11Canonicality.lean`, and the boost trajectory and bounce dynamics live in
`BoostTrajectory.lean`.

## Main declarations

* Darboux symplectic form, chain rule & complex brackets: `darbouxTwoFormOffAxis`,
  `darbouxTwoFormOffAxis_poissonBracket_J_Phi`, `wpTwoFormOffAxis_poissonBracket_eq`,
  `darbouxTwoFormOffAxis_poissonBracket_comp`, `actionAngleOpen`, `actionAngleDarboux`,
  `toActionAngle`, `mpullback_toActionAngle_actionAngleDarboux`, `complexPoissonBracket`,
  `complexPoissonBracket_darboux_comp`.
* `su(1,1)` & Witt observables and Poisson brackets: `jPlus`, `jMinus`, `wittGen`,
  `boostObservableX`, `boostHamiltonian`, `darbouxTwoFormOffAxis_poissonBracket_jPlus_jMinus`,
  `darbouxTwoFormOffAxis_poissonBracket_jPlus_jZero`,
  `darbouxTwoFormOffAxis_poissonBracket_jMinus_jZero`,
  `darbouxTwoFormOffAxis_poissonBracket_wittGen`, `wpTwoFormOffAxis_poissonBracket_jPlus_jMinus`,
  `darbouxTwoFormOffAxis_poissonBracket_J_boostHamiltonian`,
  `darbouxTwoFormOffAxis_poissonBracket_Phi_boostHamiltonian`.
* `su(1,1)` matrix Lie subalgebra & representation compatibility: `su11Gen0`, `boostLieGen`,
  `su11Gen2`, `su11LieSubalgebra`, `mem_su11LieSubalgebra_iff_exists`,
  `discreteSeries_bracket_match`.

## Source correspondence

* `RieSurfKin.tex:465-494, 550-551, 557` (eqs. (30)–(31), (36)–(38)).

## Formalization notes

* Erratum 3 (`RieSurfKin.tex:438-439, 487-488`): `{J_+, J_-}_{darboux} = 2 i J_0` holds for
  the Darboux bracket (`{J, Φ} = 1`), whereas `ω_WP = 2 dΦ ∧ dJ` gives
  `{J_+, J_-}_{ω_WP} = -i J_0 ≠ 2 i J_0`.
-/

public section

noncomputable section

open Complex Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold Matrix Topology

namespace Papers.arxiv_1608_05340

/-! ### 1. Darboux Symplectic Form, Off-Axis Bounds, Chain Rule, and Complex Bracket -/

section DarbouxAndChainRule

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

theorem JForm_pos_offAxis (x : admissibleOffAxisOpens) : 0 < JForm x := by
  let p : AdmissibleParam := ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
  have hP := (offAxis_a_sq_mem_Ioo (p := p) (mem_admissibleOffAxisOpens_iff.mp x.2).2).1
  simpa [JForm_apply, p] using actionJ_pos hP

private lemma PhiForm_eq_sheetSign_mul (x : admissibleOffAxisOpens) :
    ∃ r ∈ Set.Ioo (0 : ℝ) Real.pi, PhiForm x = sheetSign x.1.2 * r := by
  let p : AdmissibleParam := ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp x.2).1⟩
  have hα_ne : tildeAlpha x.1.2 ≠ 0 := (mem_admissibleOffAxisOpens_iff.mp x.2).2
  obtain ⟨hP, hx_oo⟩ := offAxis_a_sq_mem_Ioo (p := p) hα_ne
  set T := tanhPerim (perimVal p.a p.α)
  have hT0 := tanhPerim_gt_TReg_of_lt hP
  have hT1 := tanhPerim_lt_one_of_real (perimVal p.a p.α)
  have hQ := QVar_mem_Ioo hT0 hT1 hx_oo
  have hQp := QPlus_pos hT0 hT1
  have hr : QVar (p.a ^ 2) T / QPlus T ∈ Set.Ioo 0 1 :=
    ⟨div_pos hQ.1 hQp, (div_lt_one hQp).mpr hQ.2⟩
  refine ⟨Real.pi * (QVar (p.a ^ 2) T / QPlus T),
    ⟨mul_pos Real.pi_pos hr.1, mul_lt_of_lt_one_right Real.pi_pos hr.2⟩, ?_⟩
  rw [PhiForm_apply, anglePhi_def]
  dsimp only [p]
  ring

theorem PhiForm_mem_Ioo_neg_pi_pi (x : admissibleOffAxisOpens) :
    PhiForm x ∈ Set.Ioo (-Real.pi) Real.pi := by
  obtain ⟨r, hr, hPhi⟩ := PhiForm_eq_sheetSign_mul x
  have hα_ne : tildeAlpha x.1.2 ≠ 0 := (mem_admissibleOffAxisOpens_iff.mp x.2).2
  rw [hPhi]
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · rw [sheetSign_of_neg hneg, neg_one_mul]
    exact ⟨by linarith [hr.2, Real.pi_pos], by linarith [hr.1, Real.pi_pos]⟩
  · rw [sheetSign_of_pos hpos, one_mul]
    exact ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, Real.pi_pos]⟩

theorem sin_PhiForm_mul_sheetSign_pos (x : admissibleOffAxisOpens) :
    0 < Real.sin (PhiForm x) * sheetSign x.1.2 := by
  obtain ⟨r, hr, hPhi⟩ := PhiForm_eq_sheetSign_mul x
  have hα_ne : tildeAlpha x.1.2 ≠ 0 := (mem_admissibleOffAxisOpens_iff.mp x.2).2
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  rw [hPhi]
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · rw [sheetSign_of_neg hneg, neg_one_mul, Real.sin_neg, mul_neg_one, neg_neg]
    exact hsin_pos
  · rw [sheetSign_of_pos hpos, one_mul, mul_one]
    exact hsin_pos

theorem sin_PhiForm_ne_zero (x : admissibleOffAxisOpens) : Real.sin (PhiForm x) ≠ 0 := by
  intro h
  have hp := sin_PhiForm_mul_sheetSign_pos x
  rw [h, zero_mul] at hp
  exact lt_irrefl 0 hp

/-- Darboux symplectic 2-form `ω_D = -ω_can = dJ ∧ dΦ` on `admissibleOffAxisOpens`. -/
def darbouxTwoFormOffAxis : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) admissibleOffAxisOpens :=
  -canonicalTwoFormOffAxis

theorem darbouxTwoFormOffAxis_def : darbouxTwoFormOffAxis = -canonicalTwoFormOffAxis := by rfl

theorem darbouxTwoFormOffAxis_eq_dJ_wedge_dPhi :
    darbouxTwoFormOffAxis = TauCeti.SmoothForm.wedge dJ dPhi := by
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [darbouxTwoFormOffAxis_def, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    ← TauCeti.SmoothBundleForm.eval₂_apply, canonicalTwoFormOffAxis_def,
    TauCeti.SmoothForm.eval₂_wedge_one_one, TauCeti.SmoothForm.eval₂_wedge_one_one]
  ring

theorem darbouxTwoFormOffAxis_isSymplectic : darbouxTwoFormOffAxis.IsSymplectic := by
  rw [darbouxTwoFormOffAxis_def, TauCeti.SmoothTwoForm.isSymplectic_neg_iff]
  exact canonicalTwoFormOffAxis_isSymplectic

private lemma darbouxTwoFormOffAxis_eq_neg_smul :
    darbouxTwoFormOffAxis = (-1 : ℝ) • canonicalTwoFormOffAxis := by
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [darbouxTwoFormOffAxis_def, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    ← TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.eval₂_smul, smul_eq_mul]
  ring

theorem darbouxTwoFormOffAxis_poissonBracket_eq_neg (f g : admissibleOffAxisOpens → ℝ)
    (x : admissibleOffAxisOpens) :
    darbouxTwoFormOffAxis.poissonBracket f g x =
      -canonicalTwoFormOffAxis.poissonBracket f g x := by
  have hnd := darbouxTwoFormOffAxis_isSymplectic.isNondegenerate
  have hnd_c := canonicalTwoFormOffAxis_isSymplectic.isNondegenerate
  have hvf := hnd_c.hamiltonianVectorField_smul (c := (-1 : ℝ)) (by norm_num) g
  rw [← darbouxTwoFormOffAxis_eq_neg_smul] at hvf
  rw [hnd.poissonBracket_eq_mvfderiv, congrFun hvf x, Pi.smul_apply, map_smul, smul_eq_mul,
    ← hnd_c.poissonBracket_eq_mvfderiv]
  norm_num

/-- Canonical Darboux brackets `{J, Φ}_{darboux} = 1` and `{Φ, J}_{darboux} = -1`. -/
theorem darbouxTwoFormOffAxis_poissonBracket_J_Phi (x : admissibleOffAxisOpens) :
    darbouxTwoFormOffAxis.poissonBracket JForm PhiForm x = 1 ∧
      darbouxTwoFormOffAxis.poissonBracket PhiForm JForm x = -1 := by
  obtain ⟨h1, h2⟩ := canonicalTwoFormOffAxis_poissonBracket_Phi_J x
  rw [darbouxTwoFormOffAxis_poissonBracket_eq_neg, darbouxTwoFormOffAxis_poissonBracket_eq_neg,
    h1, h2]
  norm_num

theorem wpTwoFormOffAxis_eq_neg_two_smul_darboux :
    wpTwoFormOffAxis = (-2 : ℝ) • darbouxTwoFormOffAxis := by
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro y v w
  rw [wpTwoFormOffAxis_eq_two_smul_canonicalTwoFormOffAxis, darbouxTwoFormOffAxis_def,
    TauCeti.SmoothForm.eval₂_smul, TauCeti.SmoothForm.eval₂_smul]
  simp only [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.neg_toRoughForm,
    Pi.neg_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  ring

/-- Erratum 3 link: `{f, g}_{ω_WP} = -(1 / 2) {f, g}_{darboux}` on `admissibleOffAxisOpens`. -/
theorem wpTwoFormOffAxis_poissonBracket_eq (f g : admissibleOffAxisOpens → ℝ)
    (x : admissibleOffAxisOpens) :
    wpTwoFormOffAxis.poissonBracket f g x =
      -(1 / 2 : ℝ) * darbouxTwoFormOffAxis.poissonBracket f g x := by
  have hnd := wpTwoFormOffAxis_isSymplectic.isNondegenerate
  have hnd_d := darbouxTwoFormOffAxis_isSymplectic.isNondegenerate
  have hvf := hnd_d.hamiltonianVectorField_smul (c := (-2 : ℝ)) (by norm_num) g
  rw [← wpTwoFormOffAxis_eq_neg_two_smul_darboux] at hvf
  rw [hnd.poissonBracket_eq_mvfderiv, congrFun hvf x, Pi.smul_apply, map_smul, smul_eq_mul,
    ← hnd_d.poissonBracket_eq_mvfderiv]
  norm_num

private lemma clm_prod_apply (L : (ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ) :
    L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
  have hv : z =
      z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma contMDiff_JPhiPair :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : admissibleOffAxisOpens ↦ (JForm y, PhiForm y)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : admissibleOffAxisOpens ↦ ContinuousLinearMap.inl ℝ ℝ ℝ (JForm y)) :=
    ((ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff.contMDiff).comp JForm.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : admissibleOffAxisOpens ↦ ContinuousLinearMap.inr ℝ ℝ ℝ (PhiForm y)) :=
    ((ContinuousLinearMap.inr ℝ ℝ ℝ).contDiff.contMDiff).comp PhiForm.contMDiff
  have hsum : (fun y : admissibleOffAxisOpens ↦ (JForm y, PhiForm y)) =
      (fun y ↦ ContinuousLinearMap.inl ℝ ℝ ℝ (JForm y)) +
        (fun y ↦ ContinuousLinearMap.inr ℝ ℝ ℝ (PhiForm y)) := by
    ext y <;> simp
  rw [hsum]
  exact h1.add h2

private lemma mvfderiv_comp_JPhi {f : admissibleOffAxisOpens → ℝ} {F : ℝ × ℝ → ℝ}
    {LF : (ℝ × ℝ) →L[ℝ] ℝ} {x : admissibleOffAxisOpens}
    (hf : f =ᶠ[𝓝 x] fun y ↦ F (JForm y, PhiForm y))
    (hF : HasFDerivAt F LF (JForm x, PhiForm x)) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) f x v =
      LF (1, 0) * mvfderiv 𝓘(ℝ, ℝ × ℝ) JForm x v +
        LF (0, 1) * mvfderiv 𝓘(ℝ, ℝ × ℝ) PhiForm x v := by
  have hψ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y ↦ (JForm y, PhiForm y)) x :=
    (contMDiff_JPhiPair x).mdifferentiableAt (by simp)
  have hc := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun y ↦ (JForm y, PhiForm y)) hF.differentiableAt hψ v
  rw [hf.mvfderiv_eq]
  change mvfderiv 𝓘(ℝ, ℝ × ℝ) (F ∘ fun y ↦ (JForm y, PhiForm y)) x v = _
  rw [hc, hF.fderiv]
  have hm1 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y ↦ (JForm y, PhiForm y)) x v =
      (mvfderiv 𝓘(ℝ, ℝ × ℝ) JForm x v, mvfderiv 𝓘(ℝ, ℝ × ℝ) PhiForm x v) := by
    ext
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).mvfderiv_comp_apply hψ v).symm
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).mvfderiv_comp_apply hψ v).symm
  rw [hm1, clm_prod_apply]; ring

/-- **Smooth chain rule for the Darboux Poisson bracket**: if `f, g` agree locally near `x` with
`F ∘ (J, Φ)`, `G ∘ (J, Φ)`, then `{f, g}_{darboux} = ∂_J F ∂_Φ G - ∂_Φ F ∂_J G`. -/
theorem darbouxTwoFormOffAxis_poissonBracket_comp {f g : admissibleOffAxisOpens → ℝ}
    {F G : ℝ × ℝ → ℝ} {LF LG : (ℝ × ℝ) →L[ℝ] ℝ} {x : admissibleOffAxisOpens}
    (hf : f =ᶠ[𝓝 x] fun y ↦ F (JForm y, PhiForm y))
    (hg : g =ᶠ[𝓝 x] fun y ↦ G (JForm y, PhiForm y))
    (hF : HasFDerivAt F LF (JForm x, PhiForm x))
    (hG : HasFDerivAt G LG (JForm x, PhiForm x)) :
    darbouxTwoFormOffAxis.poissonBracket f g x =
      LF (1, 0) * LG (0, 1) - LF (0, 1) * LG (1, 0) := by
  have hnd := darbouxTwoFormOffAxis_isSymplectic.isNondegenerate
  obtain ⟨hJP, hPJ⟩ := darbouxTwoFormOffAxis_poissonBracket_J_Phi x
  have hJJ : darbouxTwoFormOffAxis.poissonBracket JForm JForm x = 0 :=
    TauCeti.SmoothTwoForm.poissonBracket_self _ _ _
  have hPP : darbouxTwoFormOffAxis.poissonBracket PhiForm PhiForm x = 0 :=
    TauCeti.SmoothTwoForm.poissonBracket_self _ _ _
  rw [hnd.poissonBracket_eq_mvfderiv, mvfderiv_comp_JPhi hf hF,
    ← hnd.poissonBracket_eq_mvfderiv, ← hnd.poissonBracket_eq_mvfderiv,
    ← TauCeti.SmoothTwoForm.neg_poissonBracket darbouxTwoFormOffAxis JForm g,
    ← TauCeti.SmoothTwoForm.neg_poissonBracket darbouxTwoFormOffAxis PhiForm g,
    hnd.poissonBracket_eq_mvfderiv, hnd.poissonBracket_eq_mvfderiv,
    mvfderiv_comp_JPhi hg hG, mvfderiv_comp_JPhi hg hG,
    ← hnd.poissonBracket_eq_mvfderiv, ← hnd.poissonBracket_eq_mvfderiv,
    ← hnd.poissonBracket_eq_mvfderiv, ← hnd.poissonBracket_eq_mvfderiv,
    hJJ, hPP, hJP, hPJ]
  ring

private def openCoordFst (U : Opens (ℝ × ℝ)) : C^∞⟮𝓘(ℝ, ℝ × ℝ), U; ℝ⟯ :=
  ⟨fun p : U ↦ p.1.1,
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff).comp contMDiff_subtype_val⟩

private def openCoordSnd (U : Opens (ℝ × ℝ)) : C^∞⟮𝓘(ℝ, ℝ × ℝ), U; ℝ⟯ :=
  ⟨fun p : U ↦ p.1.2,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff).comp contMDiff_subtype_val⟩

/-- Standard Euclidean area 2-form `dx₁ ∧ dx₂` on an open subset `U ⊆ ℝ × ℝ`. -/
def openAreaTwoForm (U : Opens (ℝ × ℝ)) : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) U :=
  TauCeti.SmoothForm.wedge
    (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction (openCoordFst U)))
    (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction (openCoordSnd U)))

theorem openAreaTwoForm_eval₂ {U : Opens (ℝ × ℝ)} (p : U)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    TauCeti.SmoothBundleForm.eval₂ (openAreaTwoForm U) p v w =
      (TauCeti.Manifold.tangentSpaceOpenEquiv p v).1 *
          (TauCeti.Manifold.tangentSpaceOpenEquiv p w).2 -
        (TauCeti.Manifold.tangentSpaceOpenEquiv p w).1 *
          (TauCeti.Manifold.tangentSpaceOpenEquiv p v).2 := by
  have hd_eq (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), U; ℝ⟯) (g : ℝ × ℝ → ℝ) (hg : ∀ q : U, f q = g q.1)
      {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt g L p.1) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction f)).1 p ![u] =
        L (TauCeti.Manifold.tangentSpaceOpenEquiv p u) := by
    have hfe : (fun q ↦ (TauCeti.SmoothForm.ofFunction f).1 q 0) = g ∘ Subtype.val := by
      rw [TauCeti.SmoothForm.ofFunction_apply_zero]; exact funext hg
    rw [TauCeti.mextDerivₗ_zero_apply, hfe, mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p.1 u =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) g p.1 (TauCeti.Manifold.tangentSpaceOpenEquiv p u) by
        rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply],
      TauCeti.mvfderiv_eq_fderiv_apply, hL.fderiv]
  rw [openAreaTwoForm, TauCeti.SmoothForm.eval₂_wedge_one_one,
    hd_eq (openCoordFst U) Prod.fst (fun _ ↦ rfl) (hasFDerivAt_fst (p := p.1)),
    hd_eq (openCoordFst U) Prod.fst (fun _ ↦ rfl) (hasFDerivAt_fst (p := p.1)),
    hd_eq (openCoordSnd U) Prod.snd (fun _ ↦ rfl) (hasFDerivAt_snd (p := p.1)),
    hd_eq (openCoordSnd U) Prod.snd (fun _ ↦ rfl) (hasFDerivAt_snd (p := p.1))]
  rfl

/-- Action--angle open chart `(0, ∞) × (-π, π) ⊆ ℝ²`. -/
def actionAngleOpen : Opens (ℝ × ℝ) :=
  ⟨Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, isOpen_Ioi.prod isOpen_Ioo⟩

@[simp]
theorem mem_actionAngleOpen_iff {p : ℝ × ℝ} :
    p ∈ actionAngleOpen ↔ 0 < p.1 ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by rfl

/-- Standard Darboux symplectic 2-form `dJ ∧ dΦ` on `actionAngleOpen`. -/
def actionAngleDarboux : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) actionAngleOpen :=
  openAreaTwoForm actionAngleOpen

theorem actionAngleDarboux_def : actionAngleDarboux = openAreaTwoForm actionAngleOpen := by rfl

/-- Smooth action--angle map `x ↦ (J(x), Φ(x))` from `admissibleOffAxisOpens` to
`actionAngleOpen`. -/
def toActionAngle (x : admissibleOffAxisOpens) : actionAngleOpen :=
  ⟨(JForm x, PhiForm x), ⟨JForm_pos_offAxis x, PhiForm_mem_Ioo_neg_pi_pi x⟩⟩

@[simp]
theorem toActionAngle_coe (x : admissibleOffAxisOpens) :
    (toActionAngle x : ℝ × ℝ) = (JForm x, PhiForm x) := by rfl

theorem contMDiff_toActionAngle :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ toActionAngle := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_JPhiPair

theorem mpullback_toActionAngle_actionAngleDarboux :
    TauCeti.SmoothForm.mpullback toActionAngle contMDiff_toActionAngle actionAngleDarboux =
      darbouxTwoFormOffAxis := by
  rw [darbouxTwoFormOffAxis_eq_dJ_wedge_dPhi]
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, actionAngleDarboux, openAreaTwoForm_eval₂,
    TauCeti.SmoothForm.eval₂_wedge_one_one]
  have hf (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), admissibleOffAxisOpens; ℝ⟯) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (TauCeti.SmoothForm.ofFunction f)).1 x ![u] =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) f x u := by
    rw [TauCeti.mextDerivₗ_zero_apply, TauCeti.SmoothForm.ofFunction_apply_zero]
  rw [dJ_def, dPhi_def, hf JForm v, hf JForm w, hf PhiForm v, hf PhiForm w]
  have hψ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : admissibleOffAxisOpens ↦ (JForm y, PhiForm y)) x :=
    (contMDiff_JPhiPair x).mdifferentiableAt (by simp)
  have hm (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (toActionAngle x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toActionAngle x u) =
        (mvfderiv 𝓘(ℝ, ℝ × ℝ) JForm x u, mvfderiv 𝓘(ℝ, ℝ × ℝ) PhiForm x u) := by
    have hm1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toActionAngle x u =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (fun y : admissibleOffAxisOpens ↦ (JForm y, PhiForm y)) x u :=
      (TauCeti.Manifold.mfderiv_subtype_val_comp_apply
        (U := actionAngleOpen) (f := toActionAngle) u).symm
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, hm1, ← mvfderiv_apply_eq_mfderiv_apply]
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).mvfderiv_comp_apply hψ u).symm
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).mvfderiv_comp_apply hψ u).symm
  rw [hm v, hm w]

/-- Complex bilinear extension of `σ.poissonBracket` to `ℂ`-valued observables. -/
def complexPoissonBracket {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (σ : TauCeti.SmoothTwoForm I M) (f g : M → ℂ) (x : M) : ℂ :=
  ((σ.poissonBracket (fun y ↦ (f y).re) (fun y ↦ (g y).re) x -
      σ.poissonBracket (fun y ↦ (f y).im) (fun y ↦ (g y).im) x : ℝ) : ℂ) +
    Complex.I * ((σ.poissonBracket (fun y ↦ (f y).re) (fun y ↦ (g y).im) x +
      σ.poissonBracket (fun y ↦ (f y).im) (fun y ↦ (g y).re) x : ℝ) : ℂ)

theorem complexPoissonBracket_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (σ : TauCeti.SmoothTwoForm I M) (f g : M → ℂ) (x : M) :
    complexPoissonBracket σ f g x =
      ((σ.poissonBracket (fun y ↦ (f y).re) (fun y ↦ (g y).re) x -
          σ.poissonBracket (fun y ↦ (f y).im) (fun y ↦ (g y).im) x : ℝ) : ℂ) +
        Complex.I * ((σ.poissonBracket (fun y ↦ (f y).re) (fun y ↦ (g y).im) x +
          σ.poissonBracket (fun y ↦ (f y).im) (fun y ↦ (g y).re) x : ℝ) : ℂ) := by rfl

theorem complexPoissonBracket_wp_eq (f g : admissibleOffAxisOpens → ℂ)
    (x : admissibleOffAxisOpens) :
    complexPoissonBracket wpTwoFormOffAxis f g x =
      -(1 / 2 : ℂ) * complexPoissonBracket darbouxTwoFormOffAxis f g x := by
  rw [complexPoissonBracket_def, complexPoissonBracket_def,
    wpTwoFormOffAxis_poissonBracket_eq, wpTwoFormOffAxis_poissonBracket_eq,
    wpTwoFormOffAxis_poissonBracket_eq, wpTwoFormOffAxis_poissonBracket_eq]
  push_cast
  ring

theorem complexPoissonBracket_darboux_comp {f g : admissibleOffAxisOpens → ℂ}
    {F G : ℝ × ℝ → ℂ} {LF LG : (ℝ × ℝ) →L[ℝ] ℂ} {x : admissibleOffAxisOpens}
    (hf : f =ᶠ[𝓝 x] fun y ↦ F (JForm y, PhiForm y))
    (hg : g =ᶠ[𝓝 x] fun y ↦ G (JForm y, PhiForm y))
    (hF : HasFDerivAt F LF (JForm x, PhiForm x))
    (hG : HasFDerivAt G LG (JForm x, PhiForm x)) :
    complexPoissonBracket darbouxTwoFormOffAxis f g x =
      LF (1, 0) * LG (0, 1) - LF (0, 1) * LG (1, 0) := by
  have hre : ∀ (h : admissibleOffAxisOpens → ℂ) (H : ℝ × ℝ → ℂ),
      (h =ᶠ[𝓝 x] fun y ↦ H (JForm y, PhiForm y)) →
        (fun y ↦ (h y).re) =ᶠ[𝓝 x] fun y ↦ (H (JForm y, PhiForm y)).re :=
    fun h H hh ↦ hh.mono fun y hy ↦ by simp [hy]
  have him : ∀ (h : admissibleOffAxisOpens → ℂ) (H : ℝ × ℝ → ℂ),
      (h =ᶠ[𝓝 x] fun y ↦ H (JForm y, PhiForm y)) →
        (fun y ↦ (h y).im) =ᶠ[𝓝 x] fun y ↦ (H (JForm y, PhiForm y)).im :=
    fun h H hh ↦ hh.mono fun y hy ↦ by simp [hy]
  have hFr : HasFDerivAt (fun z ↦ (F z).re) (Complex.reCLM.comp LF) (JForm x, PhiForm x) :=
    Complex.reCLM.hasFDerivAt.comp _ hF
  have hFi : HasFDerivAt (fun z ↦ (F z).im) (Complex.imCLM.comp LF) (JForm x, PhiForm x) :=
    Complex.imCLM.hasFDerivAt.comp _ hF
  have hGr : HasFDerivAt (fun z ↦ (G z).re) (Complex.reCLM.comp LG) (JForm x, PhiForm x) :=
    Complex.reCLM.hasFDerivAt.comp _ hG
  have hGi : HasFDerivAt (fun z ↦ (G z).im) (Complex.imCLM.comp LG) (JForm x, PhiForm x) :=
    Complex.imCLM.hasFDerivAt.comp _ hG
  rw [complexPoissonBracket_def,
    darbouxTwoFormOffAxis_poissonBracket_comp (hre f F hf) (hre g G hg) hFr hGr,
    darbouxTwoFormOffAxis_poissonBracket_comp (him f F hf) (him g G hg) hFi hGi,
    darbouxTwoFormOffAxis_poissonBracket_comp (hre f F hf) (him g G hg) hFr hGi,
    darbouxTwoFormOffAxis_poissonBracket_comp (him f F hf) (hre g G hg) hFi hGr]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  apply Complex.ext <;> simp <;> ring

end DarbouxAndChainRule

/-! ### 2. `su(1,1)` / Witt Poisson Algebras and `su(1,1)` Matrix Lie Subalgebra -/

section Su11AndWittPoissonAlgebra

/-- Raising classical observable `J_+ = √(J² - C) exp(-i Φ)` (`RieSurfKin.tex`, eq. (30)). -/
def jPlus (C : ℝ) (x : admissibleOffAxisOpens) : ℂ :=
  ((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) * Complex.exp (-Complex.I * (PhiForm x : ℂ))

/-- Lowering classical observable `J_- = √(J² - C) exp(i Φ)` (`RieSurfKin.tex`, eq. (30)). -/
def jMinus (C : ℝ) (x : admissibleOffAxisOpens) : ℂ :=
  ((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) * Complex.exp (Complex.I * (PhiForm x : ℂ))

/-- Witt algebra generator `L_n = J exp(i n Φ)` (`RieSurfKin.tex:491-493`). -/
def wittGen (n : ℤ) (x : admissibleOffAxisOpens) : ℂ :=
  (JForm x : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (PhiForm x : ℂ))

/-- Real `so(2,1)` boost observable `X = √(J² - C) cos Φ`. -/
def boostObservableX (C : ℝ) (x : admissibleOffAxisOpens) : ℝ :=
  Real.sqrt (JForm x ^ 2 - C) * Real.cos (PhiForm x)

/-- Boost Hamiltonian `H(J, Φ, C) = √(J² - C) sin Φ` (`RieSurfKin.tex`, eq. (38)). -/
def boostHamiltonian (C : ℝ) (x : admissibleOffAxisOpens) : ℝ :=
  Real.sqrt (JForm x ^ 2 - C) * Real.sin (PhiForm x)

theorem jPlus_def (C : ℝ) (x : admissibleOffAxisOpens) :
    jPlus C x =
      ((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) * Complex.exp (-Complex.I * (PhiForm x : ℂ)) := by
  rfl

theorem jMinus_def (C : ℝ) (x : admissibleOffAxisOpens) :
    jMinus C x =
      ((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) * Complex.exp (Complex.I * (PhiForm x : ℂ)) := by
  rfl

theorem wittGen_def (n : ℤ) (x : admissibleOffAxisOpens) :
    wittGen n x = (JForm x : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (PhiForm x : ℂ)) := by rfl

theorem boostObservableX_def (C : ℝ) (x : admissibleOffAxisOpens) :
    boostObservableX C x = Real.sqrt (JForm x ^ 2 - C) * Real.cos (PhiForm x) := by rfl

theorem boostHamiltonian_def (C : ℝ) (x : admissibleOffAxisOpens) :
    boostHamiltonian C x = Real.sqrt (JForm x ^ 2 - C) * Real.sin (PhiForm x) := by rfl

@[simp]
theorem jPlus_re (C : ℝ) (x : admissibleOffAxisOpens) :
    (jPlus C x).re = boostObservableX C x := by
  rw [jPlus_def, boostObservableX_def,
    show -Complex.I * (PhiForm x : ℂ) = ((-PhiForm x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

@[simp]
theorem jPlus_im (C : ℝ) (x : admissibleOffAxisOpens) :
    (jPlus C x).im = -boostHamiltonian C x := by
  rw [jPlus_def, boostHamiltonian_def,
    show -Complex.I * (PhiForm x : ℂ) = ((-PhiForm x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

@[simp]
theorem jMinus_re (C : ℝ) (x : admissibleOffAxisOpens) :
    (jMinus C x).re = boostObservableX C x := by
  rw [jMinus_def, boostObservableX_def,
    show Complex.I * (PhiForm x : ℂ) = (PhiForm x : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

@[simp]
theorem jMinus_im (C : ℝ) (x : admissibleOffAxisOpens) :
    (jMinus C x).im = boostHamiltonian C x := by
  rw [jMinus_def, boostHamiltonian_def,
    show Complex.I * (PhiForm x : ℂ) = (PhiForm x : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem jPlus_eq_X_sub_I_H (C : ℝ) (x : admissibleOffAxisOpens) :
    jPlus C x = (boostObservableX C x : ℂ) - Complex.I * (boostHamiltonian C x : ℂ) := by
  apply Complex.ext <;> simp

theorem jMinus_eq_X_add_I_H (C : ℝ) (x : admissibleOffAxisOpens) :
    jMinus C x = (boostObservableX C x : ℂ) + Complex.I * (boostHamiltonian C x : ℂ) := by
  apply Complex.ext <;> simp

@[simp]
theorem conj_jPlus (C : ℝ) (x : admissibleOffAxisOpens) : conj (jPlus C x) = jMinus C x := by
  apply Complex.ext <;> simp

@[simp]
theorem conj_jMinus (C : ℝ) (x : admissibleOffAxisOpens) : conj (jMinus C x) = jPlus C x := by
  apply Complex.ext <;> simp

theorem jPlus_mul_jMinus {C : ℝ} {x : admissibleOffAxisOpens} (hC : C ≤ JForm x ^ 2) :
    jPlus C x * jMinus C x = ((JForm x ^ 2 - C : ℝ) : ℂ) := by
  rw [jPlus_def, jMinus_def]
  calc ((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) * Complex.exp (-Complex.I * (PhiForm x : ℂ)) *
        (((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) * Complex.exp (Complex.I * (PhiForm x : ℂ)))
      = (((Real.sqrt (JForm x ^ 2 - C)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (PhiForm x : ℂ) + Complex.I * (PhiForm x : ℂ)) := by
        rw [Complex.exp_add]; push_cast; ring
    _ = ((JForm x ^ 2 - C : ℝ) : ℂ) := by
        rw [Real.sq_sqrt (sub_nonneg.mpr hC),
          show -Complex.I * (PhiForm x : ℂ) + Complex.I * (PhiForm x : ℂ) = 0 by ring,
          Complex.exp_zero, mul_one]

/-- Classical Casimir identity `J₀² - J_+ J_- = C` (`RieSurfKin.tex:508`, eq. (32)). -/
theorem casimir_jPlus_jMinus {C : ℝ} {x : admissibleOffAxisOpens} (hC : C ≤ JForm x ^ 2) :
    (JForm x : ℂ) ^ 2 - jPlus C x * jMinus C x = (C : ℂ) := by
  rw [jPlus_mul_jMinus hC]
  push_cast
  ring

theorem casimir_boost_sq {C : ℝ} {x : admissibleOffAxisOpens} (hC : C ≤ JForm x ^ 2) :
    JForm x ^ 2 - boostObservableX C x ^ 2 - boostHamiltonian C x ^ 2 = C := by
  have h := congrArg Complex.re (casimir_jPlus_jMinus hC)
  rw [jPlus_eq_X_sub_I_H, jMinus_eq_X_add_I_H, pow_two] at h
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero, zero_add, one_mul] at h
  linarith

theorem jPlus_zero (x : admissibleOffAxisOpens) : jPlus 0 x = wittGen (-1) x := by
  rw [jPlus_def, wittGen_def, sub_zero, Real.sqrt_sq (JForm_pos_offAxis x).le]
  congr 2
  push_cast
  ring

theorem jMinus_zero (x : admissibleOffAxisOpens) : jMinus 0 x = wittGen 1 x := by
  rw [jMinus_def, wittGen_def, sub_zero, Real.sqrt_sq (JForm_pos_offAxis x).le]
  congr 2
  push_cast
  ring

theorem JForm_eq_wittGen_zero (x : admissibleOffAxisOpens) : (JForm x : ℂ) = wittGen 0 x := by
  rw [wittGen_def]; simp

private lemma hasFDerivAt_sqrt_mul_cexp (C : ℝ) (k : ℂ) (p : ℝ × ℝ) (hp : C < p.1 ^ 2) :
    HasFDerivAt
      (fun z : ℝ × ℝ ↦
        ((Real.sqrt (z.1 ^ 2 - C) : ℝ) : ℂ) * Complex.exp (k * (z.2 : ℂ)))
      (((Complex.exp (k * (p.2 : ℂ)) * ((p.1 / Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
        (((Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ) * (k * Complex.exp (k * (p.2 : ℂ)))) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2 - C)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [one_smul, pow_one, mul_comm] using
      (((hasFDerivAt_fst (p := p)).pow 2).sub_const C)
  have hsq : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - C))
      ((p.1 / Real.sqrt (p.1 ^ 2 - C)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h0 := h1.sqrt (sub_ne_zero.mpr hp.ne')
    convert h0 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hR : HasFDerivAt (fun z : ℝ × ℝ ↦ ((Real.sqrt (z.1 ^ 2 - C) : ℝ) : ℂ))
      (((p.1 / Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    have heq : Complex.ofRealCLM.comp
          ((p.1 / Real.sqrt (p.1 ^ 2 - C)) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        ((p.1 / Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.coe_fst',
        Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [← heq]
    exact Complex.ofRealCLM.hasFDerivAt.comp p hsq
  have hlin : HasFDerivAt (fun z : ℝ × ℝ ↦ k * (z.2 : ℂ))
      (k • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd).const_mul k
  have hE : HasFDerivAt (fun z : ℝ × ℝ ↦ Complex.exp (k * (z.2 : ℂ)))
      ((k * Complex.exp (k * (p.2 : ℂ))) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    convert hlin.cexp using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  convert hR.mul hE using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_fst_mul_cexp (k : ℂ) (p : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 : ℂ) * Complex.exp (k * (z.2 : ℂ)))
      ((Complex.exp (k * (p.2 : ℂ)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
        (((p.1 : ℂ) * (k * Complex.exp (k * (p.2 : ℂ)))) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) p := by
  have hR : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have hlin : HasFDerivAt (fun z : ℝ × ℝ ↦ k * (z.2 : ℂ))
      (k • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd).const_mul k
  have hE : HasFDerivAt (fun z : ℝ × ℝ ↦ Complex.exp (k * (z.2 : ℂ)))
      ((k * Complex.exp (k * (p.2 : ℂ))) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    convert hlin.cexp using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  convert hR.mul hE using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul]
  ring

/-- `su(1,1)` Poisson bracket `{J_+, J_-}_{darboux} = 2 i J_0` (`RieSurfKin.tex`, eq. (31)). -/
theorem darbouxTwoFormOffAxis_poissonBracket_jPlus_jMinus {C : ℝ} {x : admissibleOffAxisOpens}
    (hC : C < JForm x ^ 2) :
    complexPoissonBracket darbouxTwoFormOffAxis (jPlus C) (jMinus C) x =
      2 * Complex.I * (JForm x : ℂ) := by
  have hF := hasFDerivAt_sqrt_mul_cexp C (-Complex.I) (JForm x, PhiForm x) hC
  have hG := hasFDerivAt_sqrt_mul_cexp C Complex.I (JForm x, PhiForm x) hC
  have hpb := complexPoissonBracket_darboux_comp (f := jPlus C) (g := jMinus C)
    (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
  have hsq_ne : Real.sqrt (JForm x ^ 2 - C) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hC)).ne'
  have hexp : Complex.exp (-Complex.I * (PhiForm x : ℂ)) *
      Complex.exp (Complex.I * (PhiForm x : ℂ)) = 1 := by
    rw [← Complex.exp_add,
      show -Complex.I * (PhiForm x : ℂ) + Complex.I * (PhiForm x : ℂ) = 0 by ring,
      Complex.exp_zero]
  calc Complex.exp (-Complex.I * (PhiForm x : ℂ)) *
          ((JForm x / Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) *
          (((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) *
            (Complex.I * Complex.exp (Complex.I * (PhiForm x : ℂ)))) -
        ((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) *
          (-Complex.I * Complex.exp (-Complex.I * (PhiForm x : ℂ))) *
          (Complex.exp (Complex.I * (PhiForm x : ℂ)) *
            ((JForm x / Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ))
      = 2 * Complex.I * (JForm x : ℂ) *
          (((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ) /
            ((Real.sqrt (JForm x ^ 2 - C) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (PhiForm x : ℂ)) *
            Complex.exp (Complex.I * (PhiForm x : ℂ))) := by
        push_cast; ring
    _ = 2 * Complex.I * (JForm x : ℂ) := by
        rw [div_self (Complex.ofReal_ne_zero.mpr hsq_ne), hexp, mul_one, mul_one]

/-- `su(1,1)` Poisson bracket `{J_+, J_0}_{darboux} = i J_+` (`RieSurfKin.tex`, eq. (31)). -/
theorem darbouxTwoFormOffAxis_poissonBracket_jPlus_jZero {C : ℝ} {x : admissibleOffAxisOpens}
    (hC : C < JForm x ^ 2) :
    complexPoissonBracket darbouxTwoFormOffAxis (jPlus C) (fun y ↦ (JForm y : ℂ)) x =
      Complex.I * jPlus C x := by
  have hF := hasFDerivAt_sqrt_mul_cexp C (-Complex.I) (JForm x, PhiForm x) hC
  have hG : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (JForm x, PhiForm x) :=
    Complex.ofRealCLM.hasFDerivAt.comp (JForm x, PhiForm x) hasFDerivAt_fst
  have hpb := complexPoissonBracket_darboux_comp (f := jPlus C) (g := fun y ↦ (JForm y : ℂ))
    (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb, jPlus_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
  ring

/-- `su(1,1)` Poisson bracket `{J_-, J_0}_{darboux} = -i J_-` (`RieSurfKin.tex`, eq. (31)). -/
theorem darbouxTwoFormOffAxis_poissonBracket_jMinus_jZero {C : ℝ} {x : admissibleOffAxisOpens}
    (hC : C < JForm x ^ 2) :
    complexPoissonBracket darbouxTwoFormOffAxis (jMinus C) (fun y ↦ (JForm y : ℂ)) x =
      -Complex.I * jMinus C x := by
  have hF := hasFDerivAt_sqrt_mul_cexp C Complex.I (JForm x, PhiForm x) hC
  have hG : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (JForm x, PhiForm x) :=
    Complex.ofRealCLM.hasFDerivAt.comp (JForm x, PhiForm x) hasFDerivAt_fst
  have hpb := complexPoissonBracket_darboux_comp (f := jMinus C) (g := fun y ↦ (JForm y : ℂ))
    (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb, jMinus_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
  ring

/-- Witt Poisson algebra `{L_m, L_n}_{darboux} = i (n - m) L_{m+n}`
(`RieSurfKin.tex:491-493`). -/
theorem darbouxTwoFormOffAxis_poissonBracket_wittGen (m n : ℤ) (x : admissibleOffAxisOpens) :
    complexPoissonBracket darbouxTwoFormOffAxis (wittGen m) (wittGen n) x =
      Complex.I * ((n - m : ℤ) : ℂ) * wittGen (m + n) x := by
  have hF := hasFDerivAt_fst_mul_cexp (Complex.I * (m : ℂ)) (JForm x, PhiForm x)
  have hG := hasFDerivAt_fst_mul_cexp (Complex.I * (n : ℂ)) (JForm x, PhiForm x)
  have hpb := complexPoissonBracket_darboux_comp (f := wittGen m) (g := wittGen n)
    (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb, wittGen_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
  have hexp : Complex.exp (Complex.I * (m : ℂ) * (PhiForm x : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * (PhiForm x : ℂ)) =
      Complex.exp (Complex.I * ((m + n : ℤ) : ℂ) * (PhiForm x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc Complex.exp (Complex.I * (m : ℂ) * (PhiForm x : ℂ)) *
          ((JForm x : ℂ) * (Complex.I * (n : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (PhiForm x : ℂ)))) -
        (JForm x : ℂ) * (Complex.I * (m : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (PhiForm x : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * (PhiForm x : ℂ))
      = Complex.I * ((n - m : ℤ) : ℂ) * (JForm x : ℂ) *
          (Complex.exp (Complex.I * (m : ℂ) * (PhiForm x : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * (PhiForm x : ℂ))) := by
        push_cast; ring
    _ = Complex.I * ((n - m : ℤ) : ℂ) *
          ((JForm x : ℂ) * Complex.exp (Complex.I * ((m + n : ℤ) : ℂ) * (PhiForm x : ℂ))) := by
        rw [hexp]; ring

/-- Erratum 3 `su(1,1)` consequence: under `ω_WP = 2 dΦ ∧ dJ`,
`{J_+, J_-}_{ω_WP} = -i J_0 ≠ 2 i J_0`. -/
theorem wpTwoFormOffAxis_poissonBracket_jPlus_jMinus {C : ℝ} {x : admissibleOffAxisOpens}
    (hC : C < JForm x ^ 2) :
    complexPoissonBracket wpTwoFormOffAxis (jPlus C) (jMinus C) x = -Complex.I * (JForm x : ℂ) ∧
      complexPoissonBracket wpTwoFormOffAxis (jPlus C) (jMinus C) x ≠
        2 * Complex.I * (JForm x : ℂ) := by
  have heq : complexPoissonBracket wpTwoFormOffAxis (jPlus C) (jMinus C) x =
      -Complex.I * (JForm x : ℂ) := by
    rw [complexPoissonBracket_wp_eq, darbouxTwoFormOffAxis_poissonBracket_jPlus_jMinus hC]
    ring
  refine ⟨heq, fun hne ↦ ?_⟩
  rw [heq] at hne
  have hdiff : (-3 : ℂ) * Complex.I * (JForm x : ℂ) = 0 := by linear_combination hne
  rcases mul_eq_zero.mp hdiff with h3 | hJ
  · norm_num [Complex.ext_iff] at h3
  · exact Complex.ofReal_ne_zero.mpr (JForm_pos_offAxis x).ne' hJ

theorem wpTwoFormOffAxis_poissonBracket_jPlus_jZero {C : ℝ} {x : admissibleOffAxisOpens}
    (hC : C < JForm x ^ 2) :
    complexPoissonBracket wpTwoFormOffAxis (jPlus C) (fun y ↦ (JForm y : ℂ)) x =
      -(Complex.I / 2) * jPlus C x := by
  rw [complexPoissonBracket_wp_eq, darbouxTwoFormOffAxis_poissonBracket_jPlus_jZero hC]
  ring

theorem wpTwoFormOffAxis_poissonBracket_jMinus_jZero {C : ℝ} {x : admissibleOffAxisOpens}
    (hC : C < JForm x ^ 2) :
    complexPoissonBracket wpTwoFormOffAxis (jMinus C) (fun y ↦ (JForm y : ℂ)) x =
      (Complex.I / 2) * jMinus C x := by
  rw [complexPoissonBracket_wp_eq, darbouxTwoFormOffAxis_poissonBracket_jMinus_jZero hC]
  ring

theorem wpTwoFormOffAxis_poissonBracket_wittGen (m n : ℤ) (x : admissibleOffAxisOpens) :
    complexPoissonBracket wpTwoFormOffAxis (wittGen m) (wittGen n) x =
      -(Complex.I / 2) * ((n - m : ℤ) : ℂ) * wittGen (m + n) x := by
  rw [complexPoissonBracket_wp_eq, darbouxTwoFormOffAxis_poissonBracket_wittGen]
  ring

private lemma hasFDerivAt_boostObservableX (C : ℝ) (p : ℝ × ℝ) (hp : C < p.1 ^ 2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - C) * Real.cos z.2)
      (((p.1 / Real.sqrt (p.1 ^ 2 - C) * Real.cos p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (-(Real.sqrt (p.1 ^ 2 - C) * Real.sin p.2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hC : HasFDerivAt
      (fun z : ℝ × ℝ ↦ Complex.reCLM (((Real.sqrt (z.1 ^ 2 - C) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (z.2 : ℂ))))
      (Complex.reCLM.comp
        (((Complex.exp (-Complex.I * (p.2 : ℂ)) *
              ((p.1 / Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ)) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
          (((Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ) *
              (-Complex.I * Complex.exp (-Complex.I * (p.2 : ℂ)))) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
    Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_sqrt_mul_cexp C (-Complex.I) p hp)
  have hfun : (fun z : ℝ × ℝ ↦
      Complex.reCLM (((Real.sqrt (z.1 ^ 2 - C) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (z.2 : ℂ)))) =
      fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - C) * Real.cos z.2 := by
    ext z
    rw [Complex.reCLM_apply,
      show -Complex.I * (z.2 : ℂ) = ((-z.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
    ring
  rw [hfun] at hC
  convert hC using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [show -Complex.I * (p.2 : ℂ) = ((-p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
    Complex.ofReal_neg, Real.cos_neg, Real.sin_neg]
  ring

private lemma hasFDerivAt_boostHamiltonian (C : ℝ) (p : ℝ × ℝ) (hp : C < p.1 ^ 2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - C) * Real.sin z.2)
      (((p.1 / Real.sqrt (p.1 ^ 2 - C) * Real.sin p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((Real.sqrt (p.1 ^ 2 - C) * Real.cos p.2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hC : HasFDerivAt
      (fun z : ℝ × ℝ ↦ Complex.imCLM (((Real.sqrt (z.1 ^ 2 - C) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (z.2 : ℂ))))
      (Complex.imCLM.comp
        (((Complex.exp (Complex.I * (p.2 : ℂ)) *
              ((p.1 / Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ)) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
          (((Real.sqrt (p.1 ^ 2 - C) : ℝ) : ℂ) *
              (Complex.I * Complex.exp (Complex.I * (p.2 : ℂ)))) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
    Complex.imCLM.hasFDerivAt.comp p (hasFDerivAt_sqrt_mul_cexp C Complex.I p hp)
  have hfun : (fun z : ℝ × ℝ ↦
      Complex.imCLM (((Real.sqrt (z.1 ^ 2 - C) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (z.2 : ℂ)))) =
      fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - C) * Real.sin z.2 := by
    ext z
    rw [Complex.imCLM_apply,
      show Complex.I * (z.2 : ℂ) = (z.2 : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hfun] at hC
  convert hC using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.imCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [show Complex.I * (p.2 : ℂ) = (p.2 : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

/-- Hamilton bracket `{J, H}_{darboux} = √(J² - C) cos Φ = X` (`RieSurfKin.tex`, eq. (36)). -/
theorem darbouxTwoFormOffAxis_poissonBracket_J_boostHamiltonian {C : ℝ}
    {x : admissibleOffAxisOpens} (hC : C < JForm x ^ 2) :
    darbouxTwoFormOffAxis.poissonBracket JForm (boostHamiltonian C) x =
      boostObservableX C x := by
  have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (JForm x, PhiForm x) := hasFDerivAt_fst
  have hG := hasFDerivAt_boostHamiltonian C (JForm x, PhiForm x) hC
  have hpb := darbouxTwoFormOffAxis_poissonBracket_comp (f := JForm) (g := boostHamiltonian C)
    (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb, boostObservableX_def]
  simp

/-- Hamilton bracket `{Φ, H}_{darboux} = -(J / √(J² - C)) sin Φ`
(`RieSurfKin.tex`, eq. (37)). -/
theorem darbouxTwoFormOffAxis_poissonBracket_Phi_boostHamiltonian {C : ℝ}
    {x : admissibleOffAxisOpens} (hC : C < JForm x ^ 2) :
    darbouxTwoFormOffAxis.poissonBracket PhiForm (boostHamiltonian C) x =
      -(JForm x / Real.sqrt (JForm x ^ 2 - C)) * Real.sin (PhiForm x) := by
  have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (JForm x, PhiForm x) := hasFDerivAt_snd
  have hG := hasFDerivAt_boostHamiltonian C (JForm x, PhiForm x) hC
  have hpb := darbouxTwoFormOffAxis_poissonBracket_comp (f := PhiForm) (g := boostHamiltonian C)
    (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Real `so(2,1)` Poisson bracket `{X, H}_{darboux} = J₀`. -/
theorem darbouxTwoFormOffAxis_poissonBracket_boostObservableX_boostHamiltonian {C : ℝ}
    {x : admissibleOffAxisOpens} (hC : C < JForm x ^ 2) :
    darbouxTwoFormOffAxis.poissonBracket (boostObservableX C) (boostHamiltonian C) x =
      JForm x := by
  have hF := hasFDerivAt_boostObservableX C (JForm x, PhiForm x) hC
  have hG := hasFDerivAt_boostHamiltonian C (JForm x, PhiForm x) hC
  have hpb := darbouxTwoFormOffAxis_poissonBracket_comp (f := boostObservableX C)
    (g := boostHamiltonian C) (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hsq_ne : Real.sqrt (JForm x ^ 2 - C) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hC)).ne'
  have hsc := Real.sin_sq_add_cos_sq (PhiForm x)
  field_simp [hsq_ne]
  linear_combination JForm x * hsc

/-- Real `so(2,1)` Poisson bracket `{J₀, X}_{darboux} = -H`. -/
theorem darbouxTwoFormOffAxis_poissonBracket_J_boostObservableX {C : ℝ}
    {x : admissibleOffAxisOpens} (hC : C < JForm x ^ 2) :
    darbouxTwoFormOffAxis.poissonBracket JForm (boostObservableX C) x =
      -boostHamiltonian C x := by
  have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (JForm x, PhiForm x) := hasFDerivAt_fst
  have hG := hasFDerivAt_boostObservableX C (JForm x, PhiForm x) hC
  have hpb := darbouxTwoFormOffAxis_poissonBracket_comp (f := JForm) (g := boostObservableX C)
    (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl) hF hG
  rw [hpb, boostHamiltonian_def]
  simp

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Compact rotation generator `E₀ = !![-i/2, 0; 0, i/2]` of `su(1,1)`. -/
def su11Gen0 : Matrix (Fin 2) (Fin 2) ℂ := !![-(Complex.I / 2), 0; 0, Complex.I / 2]

/-- Symmetric hyperbolic boost generator `E₁ = !![0, 1/2; 1/2, 0]` of `su(1,1)`
(`RieSurfKin.tex`, eq. (33)). -/
def boostLieGen : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]

/-- Skew-Hermitian/hyperbolic generator `E₂ = !![0, -i/2; i/2, 0]` of `su(1,1)`. -/
def su11Gen2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(Complex.I / 2); Complex.I / 2, 0]

theorem su11Gen0_def :
    su11Gen0 = !![-(Complex.I / 2), 0; 0, Complex.I / 2] := by rfl

theorem boostLieGen_def :
    boostLieGen = !![0, 1 / 2; 1 / 2, 0] := by rfl

theorem su11Gen2_def :
    su11Gen2 = !![0, -(Complex.I / 2); Complex.I / 2, 0] := by rfl

/-- The real Lie subalgebra `su(1,1) = {A ∈ M₂(ℂ) | Aᴴ η + η A = 0, tr A = 0}` with
`η = diag(1, -1)`. -/
def su11LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {A | Aᴴ * SU11.lorentzMetricC + SU11.lorentzMetricC * A = 0 ∧ Matrix.trace A = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
      calc Aᴴ * SU11.lorentzMetricC + Bᴴ * SU11.lorentzMetricC +
            (SU11.lorentzMetricC * A + SU11.lorentzMetricC * B)
          = (Aᴴ * SU11.lorentzMetricC + SU11.lorentzMetricC * A) +
              (Bᴴ * SU11.lorentzMetricC + SU11.lorentzMetricC * B) := by abel
        _ = 0 := by rw [hA.1, hB.1, add_zero]
    · rw [Matrix.trace_add, hA.2, hB.2, add_zero]
  smul_mem' := by
    intro r A hA
    have hconj : (r • A)ᴴ = r • Aᴴ := by
      ext i j
      simp [Complex.real_smul]
    refine ⟨?_, ?_⟩
    · rw [hconj, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA.1, smul_zero]
    · rw [Matrix.trace_smul, hA.2, smul_zero]
  lie_mem' := by
    intro A B hA hB
    rw [Ring.lie_def]
    refine ⟨?_, by rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]⟩
    have hA1 : Aᴴ * SU11.lorentzMetricC = -SU11.lorentzMetricC * A := by
      have := eq_neg_of_add_eq_zero_left hA.1
      simpa [Matrix.neg_mul] using this
    have hB1 : Bᴴ * SU11.lorentzMetricC = -SU11.lorentzMetricC * B := by
      have := eq_neg_of_add_eq_zero_left hB.1
      simpa [Matrix.neg_mul] using this
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hA1, ← Matrix.mul_assoc,
      show Bᴴ * (-SU11.lorentzMetricC) = -(Bᴴ * SU11.lorentzMetricC) by simp, hB1,
      Matrix.mul_assoc Aᴴ Bᴴ SU11.lorentzMetricC, hB1, ← Matrix.mul_assoc,
      show Aᴴ * (-SU11.lorentzMetricC) = -(Aᴴ * SU11.lorentzMetricC) by simp, hA1]
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    abel

theorem mem_su11LieSubalgebra_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ su11LieSubalgebra ↔
      Aᴴ * SU11.lorentzMetricC + SU11.lorentzMetricC * A = 0 ∧ Matrix.trace A = 0 := by rfl

theorem su11Gen0_mem_su11LieSubalgebra : su11Gen0 ∈ su11LieSubalgebra := by
  rw [mem_su11LieSubalgebra_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su11Gen0, SU11.lorentzMetricC_def, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
      ring
  · simp [su11Gen0, Matrix.trace_fin_two]

theorem boostLieGen_mem_su11LieSubalgebra : boostLieGen ∈ su11LieSubalgebra := by
  rw [mem_su11LieSubalgebra_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostLieGen, SU11.lorentzMetricC_def, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  · simp [boostLieGen, Matrix.trace_fin_two]

theorem su11Gen2_mem_su11LieSubalgebra : su11Gen2 ∈ su11LieSubalgebra := by
  rw [mem_su11LieSubalgebra_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su11Gen2, SU11.lorentzMetricC_def, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
      ring
  · simp [su11Gen2, Matrix.trace_fin_two]

theorem lie_su11Gen0_boostLieGen : ⁅su11Gen0, boostLieGen⁆ = su11Gen2 := by
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su11Gen0, boostLieGen, su11Gen2] <;> ring

theorem lie_boostLieGen_su11Gen2 : ⁅boostLieGen, su11Gen2⁆ = -su11Gen0 := by
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su11Gen0, boostLieGen, su11Gen2] <;> ring

theorem lie_su11Gen2_su11Gen0 : ⁅su11Gen2, su11Gen0⁆ = boostLieGen := by
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [su11Gen0, boostLieGen, su11Gen2]
  · change (su11Gen2 * su11Gen0 - su11Gen0 * su11Gen2) 0 1 = boostLieGen 0 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, su11Gen0, boostLieGen,
      su11Gen2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (0 * 0 + -(Complex.I / 2) * (Complex.I / 2)) -
        (-(Complex.I / 2) * -(Complex.I / 2) + 0 * 0) = -(Complex.I ^ 2) / 2 by ring, Complex.I_sq]
    norm_num
  · change (su11Gen2 * su11Gen0 - su11Gen0 * su11Gen2) 1 0 = boostLieGen 1 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, su11Gen0, boostLieGen,
      su11Gen2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (Complex.I / 2 * -(Complex.I / 2) + 0 * 0) -
        (0 * 0 + Complex.I / 2 * (Complex.I / 2)) = -(Complex.I ^ 2) / 2 by ring, Complex.I_sq]
    norm_num
  · simp [su11Gen0, boostLieGen, su11Gen2]

theorem mem_su11LieSubalgebra_iff_exists {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ su11LieSubalgebra ↔
      ∃ a b c : ℝ, A = a • su11Gen0 + b • boostLieGen + c • su11Gen2 := by
  constructor
  · intro hA
    rw [mem_su11LieSubalgebra_iff] at hA
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hA.1
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hA.1
    have htr := hA.2
    rw [Matrix.trace_fin_two] at htr
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      SU11.lorentzMetricC_def, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
      zero_ne_one, not_false_eq_true, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add,
      mul_neg, Matrix.zero_apply] at h00 h01
    have ha_re : (A 0 0).re = 0 := by
      have := congrArg Complex.re h00
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
      linarith
    have h01_eq : A 0 1 = starRingEnd ℂ (A 1 0) := by
      rw [← sub_eq_zero]
      simpa [Complex.star_def, sub_eq_add_neg, add_comm] using h01
    have h10 : A 1 0 = starRingEnd ℂ (A 0 1) := by
      simpa using congrArg (starRingEnd ℂ) h01_eq.symm
    have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
    refine ⟨-2 * (A 0 0).im, 2 * (A 0 1).re, -2 * (A 0 1).im, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · change A 0 0 = _
      simp only [Matrix.add_apply, Matrix.smul_apply, su11Gen0, boostLieGen, su11Gen2,
        Matrix.of_apply, Complex.real_smul]
      apply Complex.ext
      · simp [ha_re]
      · simp; ring
    · change A 0 1 = _
      simp only [Matrix.add_apply, Matrix.smul_apply, su11Gen0, boostLieGen, su11Gen2,
        Matrix.of_apply, Complex.real_smul]
      apply Complex.ext <;> simp <;> ring
    · change A 1 0 = _
      rw [h10]
      simp only [Matrix.add_apply, Matrix.smul_apply, su11Gen0, boostLieGen, su11Gen2,
        Matrix.of_apply, Complex.real_smul]
      apply Complex.ext <;> simp <;> ring
    · change A 1 1 = _
      rw [h11]
      simp only [Matrix.add_apply, Matrix.smul_apply, su11Gen0, boostLieGen, su11Gen2,
        Matrix.of_apply, Complex.real_smul]
      apply Complex.ext
      · simp [ha_re]
      · simp; ring
  · rintro ⟨a, b, c, rfl⟩
    exact su11LieSubalgebra.add_mem
      (su11LieSubalgebra.add_mem
        (su11LieSubalgebra.smul_mem a su11Gen0_mem_su11LieSubalgebra)
        (su11LieSubalgebra.smul_mem b boostLieGen_mem_su11LieSubalgebra))
      (su11LieSubalgebra.smul_mem c su11Gen2_mem_su11LieSubalgebra)

/-- Structure-constant match between the defining matrix basis `(su11Gen0, boostLieGen, su11Gen2)`
of `su(1,1)` and the skew-adjoint discrete-series operators `(K0Op j, K1Op j, K2Op j)` from
`DiscreteSeriesQuantization.lean`. -/
theorem discreteSeries_bracket_match {j : ℝ} (hj : 1 / 2 ≤ j) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    let rep : ℝ → ℝ → ℝ → Module.End ℂ ketFiniteSpan :=
      fun a b c ↦ (a : ℂ) • K0Op j + (b : ℂ) • K1Op j + (c : ℂ) • K2Op j
    ⁅rep a₁ b₁ c₁, rep a₂ b₂ c₂⁆ =
      rep (-(b₁ * c₂ - c₁ * b₂)) (c₁ * a₂ - a₁ * c₂) (a₁ * b₂ - b₁ * a₂) ∧
    ⁅a₁ • su11Gen0 + b₁ • boostLieGen + c₁ • su11Gen2,
        a₂ • su11Gen0 + b₂ • boostLieGen + c₂ • su11Gen2⁆ =
      (-(b₁ * c₂ - c₁ * b₂)) • su11Gen0 + (c₁ * a₂ - a₁ * c₂) • boostLieGen +
        (a₁ * b₂ - b₁ * a₂) • su11Gen2 := by
  intro rep
  have hR : ⁅rep a₁ b₁ c₁, rep a₂ b₂ c₂⁆ =
      rep (-(b₁ * c₂ - c₁ * b₂)) (c₁ * a₂ - a₁ * c₂) (a₁ * b₂ - b₁ * a₂) := by
    simp only [rep, add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add]
    simp only [← lie_skew (K1Op j) (K0Op j), ← lie_skew (K2Op j) (K1Op j),
      ← lie_skew (K0Op j) (K2Op j), lie_K0Op_K1Op, lie_K1Op_K2Op hj, lie_K2Op_K0Op, neg_neg]
    module
  have hM : ⁅a₁ • su11Gen0 + b₁ • boostLieGen + c₁ • su11Gen2,
        a₂ • su11Gen0 + b₂ • boostLieGen + c₂ • su11Gen2⁆ =
      (-(b₁ * c₂ - c₁ * b₂)) • su11Gen0 + (c₁ * a₂ - a₁ * c₂) • boostLieGen +
        (a₁ * b₂ - b₁ * a₂) • su11Gen2 := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add]
    simp only [← lie_skew boostLieGen su11Gen0, ← lie_skew su11Gen2 boostLieGen,
      ← lie_skew su11Gen0 su11Gen2, lie_su11Gen0_boostLieGen, lie_boostLieGen_su11Gen2,
      lie_su11Gen2_su11Gen0, neg_neg]
    module
  exact ⟨hR, hM⟩

end Su11AndWittPoissonAlgebra

end Papers.arxiv_1608_05340

end
