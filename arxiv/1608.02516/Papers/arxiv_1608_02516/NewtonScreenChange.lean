module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fortuné Massamba, Samuel Ssekajja, "Higher
   order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact
   manifolds", arXiv:1608.02516, https://arxiv.org/abs/1608.02516. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02516.NewtonTransform
public import PaperLib.Geometry.Contact.IndefiniteFlatKenmotsu

import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Screen-Change Invariance and Counterexamples for Section 3 Newton Transformations

This module formalizes the screen-change analysis of Section 3 of Massamba–Ssekajja
(`arXiv:1608.02516v1`, Eqs. `(3.4)–(3.7)` and `(3.9)–(3.11)`):

- **Screen-change invariance**: `charpoly_shapeEStar_changeScreen_of_isLeviCivitaConnection`,
  `charpoly_shapeEStar_changeScreen_of_ssnm`, `meanCurvStar_changeScreen_of_*` ($S_r'^* = S_r^*$),
  `normMeanCurvStar_changeScreen_of_*`, and the sharp screen-change law for $T_r^*$
  (`newtonTransStar_changeScreen_of_*`: $T_r'^* u = T_r^* u - B_x(T_{r-1}^* u, W_S)\,E_x$ under
  Levi-Civita, with the $-b(x)\,g_x(T_{r-1}^* u, W_S)$ term under SSNM).
- **Structural disproof & concrete hyperbolic-cone witness**: refutes Section 3's claim that an
  eigenvector $Z \in S(TM)$ of $A_E^*$ remains an eigenvector of $(A_E^*)'$ with shifted eigenvalue
  $(k' - k) Z = -B(Z, W_S) E$, proves the true shifted eigenvector formula
  `shapeEStar_changeScreen_shifted_eigenvector`, and constructs the explicit global 3D → 5D
  half-lightlike cone `coneModel5HalfLightlike` inside `(Fin 5 → ℝ, flatCosymplecticModel5)`
  witnessing both the counterexample (`coneModel5HalfLightlike_counterexample_lc`,
  `coneModel5HalfLightlike_counterexample_ssnm`) and genuine SAC proportionality
  (`coneModel5HalfLightlike_sac_prop`, with $a = b = e = 0$, $\varphi(t,s,z) = -\frac{1}{2}e^{-2t}$,
  and $\tau(E) = -1$).

All declarations are strictly inside `namespace Papers.«arxiv-1608.02516»` under standard Lean
axioms.
-/

public section

open Bundle CovariantDerivative Function Manifold Polynomial TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1608_02516

section ScreenChangeInvariance

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

private lemma pow_sub_smulRight_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    (A : W →ₗ[ℝ] W) (φ : W →ₗ[ℝ] ℝ) (E : W) (hAE : A E = 0) (hφE : φ E = 0) :
    ∀ {k : ℕ}, 1 ≤ k → (A - φ.smulRight E) ^ k = A ^ k - (φ ∘ₗ A ^ (k - 1)).smulRight E := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => ext v; simp
  | succ k hk ih =>
    rw [pow_succ, pow_succ, ih, Nat.add_sub_cancel]
    have hAEk : (A ^ k) E = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ, mul_apply_eq_comp, hAE, map_zero]
    have hφk : φ ((A ^ (k - 1)) E) = 0 := by
      cases hk_eq : k - 1 with
      | zero => exact hφE
      | succ m => rw [pow_succ, mul_apply_eq_comp, hAE, map_zero, map_zero]
    have hAk : ∀ v, (A ^ (k - 1)) (A v) = (A ^ k) v := fun v ↦ by
      rw [← mul_apply_eq_comp, ← pow_succ]; congr 2; omega
    ext v
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, map_sub, map_smul, hAEk, hφk, smul_zero, sub_zero, zero_smul, hAk]

private lemma charpoly_sub_smulRight {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] W) (φ : W →ₗ[ℝ] ℝ) (E : W)
    (hAE : A E = 0) (hφE : φ E = 0) :
    (A - φ.smulRight E).charpoly = A.charpoly := by
  refine LinearMap.charpoly_eq_of_trace_pow_eq rfl fun j hj _ ↦ ?_
  rw [pow_sub_smulRight_eq A φ E hAE hφE hj, map_sub, LinearMap.trace_smulRight,
    LinearMap.comp_apply]
  have hzero : φ ((A ^ (j - 1)) E) = 0 := by
    cases hj_eq : j - 1 with
    | zero => exact hφE
    | succ m => rw [pow_succ, mul_apply_eq_comp, hAE, map_zero, map_zero]
  rw [hzero, sub_zero]

private lemma newtonTrans_sub_smulRight {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] W) (φ : W →ₗ[ℝ] ℝ) (E : W)
    (hAE : A E = 0) (hφE : φ E = 0) (r : ℕ) (u : W) :
    newtonTrans (A - φ.smulRight E) r u =
      newtonTrans A r u - if r = 0 then 0 else φ (newtonTrans A (r - 1) u) • E := by
  have hhmc : ∀ α, higherMeanCurv (A - φ.smulRight E) α = higherMeanCurv A α := fun α ↦ by
    simp only [higherMeanCurv_def, charpoly_sub_smulRight A φ E hAE hφE]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [newtonTrans_succ, newtonTrans_succ, hhmc (r + 1), Nat.add_sub_cancel,
      ite_eq_right (by omega)]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.comp_apply]
    rw [ih]
    have hE : (A - φ.smulRight E) E = 0 := by simp [hAE, hφE]
    by_cases hr0 : r = 0
    · subst hr0; simp [LinearMap.sub_apply, LinearMap.smulRight_apply]; abel
    · rw [ite_eq_right hr0, map_sub, map_smul, hE, smul_zero, sub_zero]
      simp [LinearMap.sub_apply, LinearMap.smulRight_apply]; abel

variable (H : HalfLightlikeSubmanifold I M J N gAmb)

private lemma shapeEStar_changeScreen_sub_smulRight
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M)
    (hB : ∀ u, H.secondFFB covAmb x u (H.radSec x) = 0)
    (hAE : H.shapeEStar covAmb x (H.radSec x) = 0) :
    let φ : TangentSpace I x →ₗ[ℝ] ℝ :=
      (H.inducedMetric x (W_S x)).toLinearMap ∘ₗ (H.shapeEStar covAmb x).toLinearMap
    ((H.changeScreen W_S hWS hscr).shapeEStar covAmb x).toLinearMap =
      (H.shapeEStar covAmb x).toLinearMap - φ.smulRight (H.radSec x) ∧ φ (H.radSec x) = 0 :=
  ⟨LinearMap.ext fun u ↦ H.shapeEStar_changeScreen_apply W_S hWS hscr covAmb x (hB u),
    by simp [hAE]⟩

private lemma charpoly_shapeEStar_changeScreen_of
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M)
    (hB : ∀ u, H.secondFFB covAmb x u (H.radSec x) = 0)
    (hAE : H.shapeEStar covAmb x (H.radSec x) = 0) :
    ((H.changeScreen W_S hWS hscr).shapeEStar covAmb x).toLinearMap.charpoly =
      (H.shapeEStar covAmb x).toLinearMap.charpoly := by
  obtain ⟨heq, hφ⟩ := shapeEStar_changeScreen_sub_smulRight H covAmb W_S hWS hscr x hB hAE
  rw [heq]; exact charpoly_sub_smulRight _ _ _ hAE hφ

private lemma newtonTransStar_changeScreen_of
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) (r : ℕ) (u : TangentSpace I x)
    (hB : ∀ w, H.secondFFB covAmb x w (H.radSec x) = 0)
    (hAE : H.shapeEStar covAmb x (H.radSec x) = 0) :
    newtonTransStar (H.changeScreen W_S hWS hscr) covAmb x r u =
      newtonTransStar H covAmb x r u -
        if r = 0 then 0 else
          H.inducedMetric x (W_S x)
            (H.shapeEStar covAmb x (newtonTransStar H covAmb x (r - 1) u)) • H.radSec x := by
  obtain ⟨heq, hφ⟩ := shapeEStar_changeScreen_sub_smulRight H covAmb W_S hWS hscr x hB hAE
  have hNT := newtonTrans_sub_smulRight
    (H.shapeEStar covAmb x).toLinearMap _ (H.radSec x) hAE hφ r u
  rw [← heq] at hNT
  simpa only [newtonTransStar_def, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using hNT

/-- Screen-change invariance of `charpoly` of `shapeEStar` under Levi-Civita (Eq. `(3.6)`). -/
theorem charpoly_shapeEStar_changeScreen_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) :
    ((H.changeScreen W_S hWS hscr).shapeEStar covAmb x).toLinearMap.charpoly =
      (H.shapeEStar covAmb x).toLinearMap.charpoly :=
  charpoly_shapeEStar_changeScreen_of H covAmb W_S hWS hscr x
    (fun u ↦ H.secondFFB_radSec_right_of_isMetricCompatible hLC.isMetricCompatible x u)
    (H.shapeEStar_radSec_of_isLeviCivitaConnection hLC x)

/-- Screen-change invariance of `charpoly` of `shapeEStar` under SSNM. -/
theorem charpoly_shapeEStar_changeScreen_of_ssnm
    {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) :
    ((H.changeScreen W_S hWS hscr).shapeEStar covAmb x).toLinearMap.charpoly =
      (H.shapeEStar covAmb x).toLinearMap.charpoly :=
  charpoly_shapeEStar_changeScreen_of H covAmb W_S hWS hscr x
    (fun u ↦ H.secondFFB_radSec_right_of_ssnm hSSNM x u) (H.shapeEStar_radSec_of_ssnm hSSNM x)

/-- Screen-change invariance of `meanCurvStar` ($S_r'^* = S_r^*$) under Levi-Civita. -/
theorem meanCurvStar_changeScreen_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) (r : ℕ) :
    meanCurvStar (H.changeScreen W_S hWS hscr) covAmb x r = meanCurvStar H covAmb x r := by
  simp only [meanCurvStar_def, higherMeanCurv_def,
    charpoly_shapeEStar_changeScreen_of_isLeviCivitaConnection H hLC W_S hWS hscr x]

/-- Screen-change invariance of `meanCurvStar` ($S_r'^* = S_r^*$) under SSNM. -/
theorem meanCurvStar_changeScreen_of_ssnm
    {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) (r : ℕ) :
    meanCurvStar (H.changeScreen W_S hWS hscr) covAmb x r = meanCurvStar H covAmb x r := by
  simp only [meanCurvStar_def, higherMeanCurv_def,
    charpoly_shapeEStar_changeScreen_of_ssnm H hSSNM W_S hWS hscr x]

/-- Screen-change invariance of `normMeanCurvStar` under Levi-Civita. -/
theorem normMeanCurvStar_changeScreen_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) (r : ℕ) :
    normMeanCurvStar (H.changeScreen W_S hWS hscr) covAmb x r = normMeanCurvStar H covAmb x r := by
  simp only [normMeanCurvStar_def, normMeanCurv_def, ← meanCurvStar_def,
    meanCurvStar_changeScreen_of_isLeviCivitaConnection H hLC W_S hWS hscr x r]

/-- Screen-change invariance of `normMeanCurvStar` under SSNM. -/
theorem normMeanCurvStar_changeScreen_of_ssnm
    {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) (r : ℕ) :
    normMeanCurvStar (H.changeScreen W_S hWS hscr) covAmb x r = normMeanCurvStar H covAmb x r := by
  simp only [normMeanCurvStar_def, normMeanCurv_def, ← meanCurvStar_def,
    meanCurvStar_changeScreen_of_ssnm H hSSNM W_S hWS hscr x r]

/-- Corrected screen-change law for `newtonTransStar` under Levi-Civita (vs. Eq. `(3.11)`):
$T_r'^* u = T_r^* u - B_x(T_{r-1}^* u, W_S(x))\, E_x$ (`0` shift for `r = 0`). -/
theorem newtonTransStar_changeScreen_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x)
    (x : M) (r : ℕ) (u : TangentSpace I x) :
    newtonTransStar (H.changeScreen W_S hWS hscr) covAmb x r u =
      newtonTransStar H covAmb x r u -
        if r = 0 then 0 else
          H.secondFFB covAmb x (newtonTransStar H covAmb x (r - 1) u) (W_S x) • H.radSec x := by
  refine (newtonTransStar_changeScreen_of H covAmb W_S hWS hscr x r u
    (fun w ↦ H.secondFFB_radSec_right_of_isMetricCompatible hLC.isMetricCompatible x w)
    (H.shapeEStar_radSec_of_isLeviCivitaConnection hLC x)).trans ?_
  congr 1; split_ifs with hr0
  · rfl
  · rw [H.inducedMetric_comm,
      H.inducedMetric_shapeEStar_of_isMetricCompatible hLC.isMetricCompatible]

/-- Corrected screen-change law for `newtonTransStar` under an SSNM connection:
$T_r'^* u = T_r^* u - (B_x(T_{r-1}^* u, W_S(x)) - b(x)\,g_x(T_{r-1}^* u, W_S(x)))\, E_x$. -/
theorem newtonTransStar_changeScreen_of_ssnm
    {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x)
    (x : M) (r : ℕ) (u : TangentSpace I x) :
    newtonTransStar (H.changeScreen W_S hWS hscr) covAmb x r u =
      newtonTransStar H covAmb x r u -
        if r = 0 then 0 else
          (H.secondFFB covAmb x (newtonTransStar H covAmb x (r - 1) u) (W_S x) -
            H.reebB SAmb x * H.inducedMetric x (newtonTransStar H covAmb x (r - 1) u) (W_S x)) •
            H.radSec x := by
  refine (newtonTransStar_changeScreen_of H covAmb W_S hWS hscr x r u
    (fun w ↦ H.secondFFB_radSec_right_of_ssnm hSSNM x w)
    (H.shapeEStar_radSec_of_ssnm hSSNM x)).trans ?_
  congr 1; split_ifs with hr0
  · rfl
  · rw [H.inducedMetric_comm, H.inducedMetric_shapeEStar_of_ssnm hSSNM]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Structural obstruction to `(k' - k) Z = -B(Z, W_S) E` in `arXiv:1608.02516` Section 3:
for any `Z ∈ S(TM)`, `c • Z = d • E` forces `d = 0`. -/
theorem eq_of_eigenvector_shift_radSec (x : M)
    {Z : TangentSpace I x} (hZ : H.screenProj x Z = Z) {c d : ℝ}
    (heq : c • Z = d • H.radSec x) : d = 0 := by
  have h := congrArg (H.radForm x) heq
  have hradZ : H.radForm x Z = 0 := hZ ▸ H.radForm_screenProj x Z
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hradZ, H.radForm_radSec, mul_zero,
    mul_one] at h
  exact h.symm

/-- Structural disproof of Section 3's screen eigenvector claim: if `Z ∈ S(TM)` and
`g(W_S, A_E^* Z) ≠ 0`, `Z` cannot be an eigenvector of `(A_E^*)'`. -/
theorem not_eigenvector_changeScreen_of_shift_ne_zero
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) {Z : TangentSpace I x}
    (hZ : H.screenProj x Z = Z) (hB : H.secondFFB covAmb x Z (H.radSec x) = 0)
    (hne : H.inducedMetric x (W_S x) (H.shapeEStar covAmb x Z) ≠ 0) :
    ¬ ∃ k' : ℝ, (H.changeScreen W_S hWS hscr).shapeEStar covAmb x Z = k' • Z := by
  rintro ⟨k', hk'⟩
  rw [H.shapeEStar_changeScreen_apply W_S hWS hscr covAmb x hB] at hk'
  have hrad := congrArg (H.radForm x) hk'
  have hradZ : H.radForm x Z = 0 := hZ ▸ H.radForm_screenProj x Z
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, H.radForm_shapeEStar,
    H.radForm_radSec, hradZ, mul_one, mul_zero, zero_sub] at hrad
  exact hne (neg_eq_zero.mp hrad)

/-- True shifted eigenvector under screen change: if `A_E^* Z = k • Z` with `k ≠ 0`, then
`Z - (k⁻¹ * g(W_S, A_E^* Z)) • E` is an eigenvector of `(A_E^*)'` with eigenvalue `k`. -/
theorem shapeEStar_changeScreen_shifted_eigenvector
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) {Z : TangentSpace I x} {k : ℝ}
    (hk0 : k ≠ 0) (hEig : H.shapeEStar covAmb x Z = k • Z)
    (hAE : H.shapeEStar covAmb x (H.radSec x) = 0)
    (hBZ : H.secondFFB covAmb x Z (H.radSec x) = 0)
    (hBE : H.secondFFB covAmb x (H.radSec x) (H.radSec x) = 0) :
    let c := k⁻¹ * H.inducedMetric x (W_S x) (H.shapeEStar covAmb x Z)
    (H.changeScreen W_S hWS hscr).shapeEStar covAmb x (Z - c • H.radSec x) =
      k • (Z - c • H.radSec x) := by
  intro c
  have hB : H.secondFFB covAmb x (Z - c • H.radSec x) (H.radSec x) = 0 := by
    simp [map_sub, map_smul, hBZ, hBE]
  rw [H.shapeEStar_changeScreen_apply W_S hWS hscr covAmb x hB, map_sub, map_smul, hAE,
    smul_zero, sub_zero, hEig, smul_sub]
  congr 1; dsimp only [c]
  rw [← hEig, smul_smul, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

end ScreenChangeInvariance

section ConeModel5Counterexample

private def pr3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
private def ch (s : ℝ) : ℝ := (Real.exp s + Real.exp (-s)) / 2
private def sh (s : ℝ) : ℝ := (Real.exp s - Real.exp (-s)) / 2

private lemma ch_sq_sub_sh_sq (s : ℝ) : ch s ^ 2 - sh s ^ 2 = 1 := by
  have h := congrArg Real.exp (add_neg_cancel s)
  rw [Real.exp_add, Real.exp_zero] at h; dsimp [ch, sh]; linear_combination h

private lemma contDiff_ch : ContDiff ℝ ∞ ch :=
  (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_sh : ContDiff ℝ ∞ sh :=
  (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma hasFDerivAt_exp_coord (x : Fin 3 → ℝ) (c : ℝ) (i : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (c * y i))
      ((c * Real.exp (c * x i)) • pr3 i) x := by
  have hlin : HasFDerivAt (fun y : Fin 3 → ℝ ↦ c * pr3 i y) (c • pr3 i) x :=
    ((pr3 i).hasFDerivAt.const_mul c).congr_fderiv (by ext v; simp)
  refine ((Real.hasDerivAt_exp (c * pr3 i x)).comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext v; simp [pr3, smul_eq_mul]; ring

private lemma hasFDerivAt_ch_coord (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ ch (y 1)) (sh (x 1) • pr3 1) x := by
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 1)) (Real.exp (x 1) • pr3 1) x :=
    ((hasFDerivAt_exp_coord x 1 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by ext v; simp)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (-(y 1)))
      ((-Real.exp (-x 1)) • pr3 1) x :=
    ((hasFDerivAt_exp_coord x (-1) 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by ext v; simp)
  refine (((h1.add h2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp [ch]; ring)).congr_fderiv ?_
  ext v; simp [sh, smul_eq_mul]; ring

private lemma hasFDerivAt_sh_coord (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ sh (y 1)) (ch (x 1) • pr3 1) x := by
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 1)) (Real.exp (x 1) • pr3 1) x :=
    ((hasFDerivAt_exp_coord x 1 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by ext v; simp)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (-(y 1)))
      ((-Real.exp (-x 1)) • pr3 1) x :=
    ((hasFDerivAt_exp_coord x (-1) 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by ext v; simp)
  refine (((h1.sub h2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp [sh]; ring)).congr_fderiv ?_
  ext v; simp [ch, smul_eq_mul]; ring

private lemma fderiv_pi_apply {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)} {x u : Fin n → ℝ}
    {g : Fin m → (Fin n → ℝ) →L[ℝ] ℝ} (hg : ∀ i, HasFDerivAt (fun y ↦ f y i) (g i) x)
    (i : Fin m) : fderiv ℝ f x u i = g i u := by
  rw [(hasFDerivAt_pi.mpr hg).fderiv]; rfl

private def coneVec (a b d s : ℝ) : Fin 5 → ℝ :=
  ![a * ch s + b * sh s, 0, a, a * sh s + b * ch s, d]

private def coneVecTS (y : Fin 5 → ℝ) (a b d s : ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y :=
  coneVec a b d s

private lemma lightlikeModel5Bilin_coneVec (a₁ b₁ d₁ a₂ b₂ d₂ s : ℝ) :
    LinearMap.BilinForm.lightlikeModel5Bilin (coneVec a₁ b₁ d₁ s) (coneVec a₂ b₂ d₂ s) =
      b₁ * b₂ + d₁ * d₂ := by
  have hcs := ch_sq_sub_sh_sq s
  simp only [LinearMap.BilinForm.lightlikeModel5Bilin_apply, coneVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-a₁ * a₂ + b₁ * b₂) * hcs

private def coneImmFun (x : Fin 3 → ℝ) : Fin 5 → ℝ :=
  coneVec (Real.exp (x 0)) 0 (x 2) (x 1)

private lemma coneImmFun_fderiv (x u : Fin 3 → ℝ) :
    fderiv ℝ coneImmFun x u =
      coneVec (u 0 * Real.exp (x 0)) (u 1 * Real.exp (x 0)) (u 2) (x 1) := by
  have he0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 0)) (Real.exp (x 0) • pr3 0) x :=
    ((hasFDerivAt_exp_coord x 1 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by ext v; simp)
  let g : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![ch (x 1) • (Real.exp (x 0) • pr3 0) + Real.exp (x 0) • (sh (x 1) • pr3 1), 0,
      Real.exp (x 0) • pr3 0,
      sh (x 1) • (Real.exp (x 0) • pr3 0) + Real.exp (x 0) • (ch (x 1) • pr3 1), pr3 2]
  ext i
  refine (fderiv_pi_apply (f := coneImmFun) (x := x) (u := u) (g := g) (fun j ↦ ?_) i).trans ?_
  · fin_cases j
    · refine ((he0.mul (hasFDerivAt_ch_coord x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [coneImmFun, coneVec])).congr_fderiv ?_
      ext v; simp [g, pr3]; ring
    · simpa [coneImmFun, coneVec, g] using hasFDerivAt_const (0 : ℝ) x
    · simpa [coneImmFun, coneVec, g] using he0
    · refine ((he0.mul (hasFDerivAt_sh_coord x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [coneImmFun, coneVec])).congr_fderiv ?_
      ext v; simp [g, pr3]; ring
    · exact (pr3 2).hasFDerivAt
  · fin_cases i <;> simp [g, coneVec, pr3] <;> ring

/-- Smooth embedding `(t, s, z) ↦ (e^t cosh s, 0, e^t, e^t sinh s, z)` into `(Fin 5 → ℝ)`
serving as the non-vacuous counterexample to Section 3's screen-eigenvalue shift claim. -/
def coneModel5Imm : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 5 → ℝ), Fin 5 → ℝ⟯ :=
  ⟨coneImmFun, by
    have heq : coneImmFun = fun x : Fin 3 → ℝ ↦
        ![Real.exp (x 0) * ch (x 1), 0, Real.exp (x 0), Real.exp (x 0) * sh (x 1), x 2] :=
      funext fun x ↦ by ext i; fin_cases i <;> simp [coneImmFun, coneVec]
    rw [contMDiff_iff_contDiff, heq]; refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (contDiff_ch.comp (pr3 1).contDiff)
    · exact contDiff_const
    · exact Real.contDiff_exp.comp (pr3 0).contDiff
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (contDiff_sh.comp (pr3 1).contDiff)
    · exact (pr3 2).contDiff⟩

private lemma coneModel5Imm_mfderiv (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) coneModel5Imm x u =
      coneVecTS (coneModel5Imm x) ((u : Fin 3 → ℝ) 0 * Real.exp (x 0))
        ((u : Fin 3 → ℝ) 1 * Real.exp (x 0)) ((u : Fin 3 → ℝ) 2) (x 1) := by
  rw [mfderiv_eq_fderiv]; exact coneImmFun_fderiv x u

private lemma coneModel5Imm_isImmersion :
    IsImmersion 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞ coneModel5Imm := by
  refine coneModel5Imm.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ ?_
  let u' : Fin 3 → ℝ := u
  let v' : Fin 3 → ℝ := v
  have hmf' : coneVecTS (coneModel5Imm x) (u' 0 * Real.exp (x 0)) (u' 1 * Real.exp (x 0))
      (u' 2) (x 1) =
      coneVecTS (coneModel5Imm x) (v' 0 * Real.exp (x 0)) (v' 1 * Real.exp (x 0))
        (v' 2) (x 1) := by
    rw [← coneModel5Imm_mfderiv x u, ← coneModel5Imm_mfderiv x v, huv]
  have hmf : coneVec (u' 0 * Real.exp (x 0)) (u' 1 * Real.exp (x 0)) (u' 2) (x 1) =
      coneVec (v' 0 * Real.exp (x 0)) (v' 1 * Real.exp (x 0)) (v' 2) (x 1) := hmf'
  have he : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero _
  have h0 := congrFun hmf 0; have h2 := congrFun hmf 2
  have h3 := congrFun hmf 3; have h4 := congrFun hmf 4
  simp only [coneVec, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h0 h2 h3 h4
  have hu0 : u' 0 = v' 0 := mul_right_cancel₀ he h2
  rw [hu0] at h0 h3
  have hcomb : u' 1 * Real.exp (x 0) * (ch (x 1) ^ 2 - sh (x 1) ^ 2) =
      v' 1 * Real.exp (x 0) * (ch (x 1) ^ 2 - sh (x 1) ^ 2) := by
    linear_combination ch (x 1) * h3 - sh (x 1) * h0
  rw [ch_sq_sub_sh_sq, mul_one, mul_one] at hcomb
  have hu1 : u' 1 = v' 1 := mul_right_cancel₀ he hcomb
  change u' = v'
  refine funext fun i ↦ ?_; fin_cases i <;> assumption

private def coneNullVec (x : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![-(1 / 2) * Real.exp (-x 0) * ch (x 1), 0, 1 / 2 * Real.exp (-x 0),
    -(1 / 2) * Real.exp (-x 0) * sh (x 1), 0]

private def coneNullVecTS (y : Fin 5 → ℝ) (x : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y :=
  coneNullVec x

private def toTS3 (x : Fin 3 → ℝ) (v : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := v

private def toTS5 (x : Fin 5 → ℝ) (v : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x := v

private def coord3 {x : Fin 3 → ℝ} (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) (i : Fin 3) : ℝ :=
  (u : Fin 3 → ℝ) i

private lemma lightlikeModel5Bilin_coneNullVec (x : Fin 3 → ℝ) (a b d : ℝ) :
    LinearMap.BilinForm.lightlikeModel5Bilin (coneNullVec x) (coneVec a b d (x 1)) =
      a * Real.exp (-x 0) := by
  have hcs := ch_sq_sub_sh_sq (x 1)
  simp only [LinearMap.BilinForm.lightlikeModel5Bilin_apply, coneNullVec, coneVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (1 / 2 * Real.exp (-x 0) * a) * hcs

private lemma flatCosymplecticModel5_η_apply (y : Fin 5 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) :
    flatCosymplecticModel5.η y v = (v : Fin 5 → ℝ) (Fin.last 4) :=
  flatCosymplecticModel5_def ▸ flatAlmostContact_η_apply (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y v

private lemma flatCosymplecticLC5_apply
    (Y : Π x : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) (x : Fin 5 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    flatCosymplecticLC5 Y x u = fderiv ℝ Y x u :=
  flatCosymplecticLC5_def ▸ flatAlmostContactLC_apply 2 Y x u

private lemma ssnm_flatCosymplecticModel5_apply
    (Y : Π x : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) (x : Fin 5 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) Y x u =
      toTS5 x (fderiv ℝ Y x u) + (Y x : Fin 5 → ℝ) (Fin.last 4) • u := by
  rw [IndefiniteAlmostContactMetric.semiSymmetricNonMetricConn_apply,
    flatCosymplecticModel5_η_apply, flatCosymplecticLC5_apply]; rfl

private lemma contMDiff_pullback5 {s : (Fin 3 → ℝ) → (Fin 5 → ℝ)} (hs : ContDiff ℝ ∞ s) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 5 → ℝ)) ∞
      (fun x : Fin 3 → ℝ ↦ TotalSpace.mk' (Fin 5 → ℝ)
        (E := (coneModel5Imm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) *ᵖ
          (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : (Fin 5 → ℝ) → Type _)) x (s x)) := by
  have hs_tb : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞
      (fun x : Fin 3 → ℝ ↦ TotalSpace.mk' (Fin 5 → ℝ)
        (E := TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) (coneModel5Imm x) (s x)) := fun p ↦ by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨coneModel5Imm.contMDiff p, ?_⟩
    have hfun : (fun q : Fin 3 → ℝ ↦ (trivializationAt (Fin 5 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) (coneModel5Imm p) (TotalSpace.mk' (Fin 5 → ℝ)
          (E := TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) (coneModel5Imm q) (s q))).2) = s := funext fun q ↦ by
      rw [TangentBundle.trivializationAt_apply]; simp
    rw [hfun]; exact hs.contMDiff p
  exact (Bundle.Pullback.contMDiff_iff coneModel5Imm coneModel5Imm.contMDiff).mpr
    ⟨contMDiff_id, hs_tb⟩

/-- Global `3`-dimensional half-lightlike submanifold `coneModel5Imm` inside
`(Fin 5 → ℝ, flatCosymplecticModel5)` refuting Section 3's screen-eigenvalue shift claim. -/
def coneModel5HalfLightlike :
    HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
      𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) flatCosymplecticMetric5 :=
  HalfLightlikeSubmanifold.ofNullTransSec flatCosymplecticMetric5 coneModel5Imm
    coneModel5Imm_isImmersion (fun _ ↦ ![1, 0, 0])
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const)
    (fun _ ↦ ![0, 1, 0, 0, 0]) (contMDiff_pullback5 contDiff_const)
    (fun x ↦ coneNullVec x) (contMDiff_pullback5 (by
      refine contDiff_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (contDiff_const (c := -(1 / 2 : ℝ)).mul
          (Real.contDiff_exp.comp (pr3 0).contDiff.neg)).mul
          (contDiff_ch.comp (pr3 1).contDiff)
      · exact contDiff_const
      · exact contDiff_const (c := (1 / 2 : ℝ)).mul
          (Real.contDiff_exp.comp (pr3 0).contDiff.neg)
      · exact (contDiff_const (c := -(1 / 2 : ℝ)).mul
          (Real.contDiff_exp.comp (pr3 0).contDiff.neg)).mul
          (contDiff_sh.comp (pr3 1).contDiff)
      · exact contDiff_const))
    (-1) (by norm_num) (by simp)
    (fun x u ↦ by
      let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![1, 0, 0]
      change flatCosymplecticMetric5 _ (mfderiv _ _ coneModel5Imm x e0)
        (mfderiv _ _ coneModel5Imm x u) = 0
      rw [flatCosymplecticMetric5_apply, coneModel5Imm_mfderiv, coneModel5Imm_mfderiv]
      change LinearMap.BilinForm.lightlikeModel5Bilin (coneVec _ _ _ _) (coneVec _ _ _ _) = 0
      rw [lightlikeModel5Bilin_coneVec]; simp [e0])
    (fun x u ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5Imm x) := ![0, 1, 0, 0, 0]
      change flatCosymplecticMetric5 _ w (mfderiv _ _ coneModel5Imm x u) = 0
      rw [flatCosymplecticMetric5_apply, coneModel5Imm_mfderiv]
      simp [LinearMap.BilinForm.lightlikeModel5Bilin_apply, w, coneVecTS, coneVec])
    (fun x ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5Imm x) := ![0, 1, 0, 0, 0]
      change flatCosymplecticMetric5 _ w w = -1
      rw [flatCosymplecticMetric5_apply]; simp [LinearMap.BilinForm.lightlikeModel5Bilin_apply, w])
    (fun x ↦ by
      let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![1, 0, 0]
      let n : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5Imm x) := coneNullVec x
      change flatCosymplecticMetric5 _ (mfderiv _ _ coneModel5Imm x e0) n = 1
      rw [flatCosymplecticMetric5_apply, coneModel5Imm_mfderiv]
      change LinearMap.BilinForm.lightlikeModel5Bilin (coneVec _ _ _ _) (coneNullVec x) = 1
      rw [LinearMap.BilinForm.isSymm_lightlikeModel5Bilin.eq, lightlikeModel5Bilin_coneNullVec]
      simp [e0, ← Real.exp_add])
    (fun x ↦ by
      let n : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5Imm x) := coneNullVec x
      change flatCosymplecticMetric5 _ n n = 0
      rw [flatCosymplecticMetric5_apply]; have hcs := ch_sq_sub_sh_sq (x 1)
      simp only [LinearMap.BilinForm.lightlikeModel5Bilin_apply, n, coneNullVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(1 / 4) * Real.exp (-x 0) * Real.exp (-x 0)) * hcs)
    (fun x ↦ by
      let n : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5Imm x) := coneNullVec x
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5Imm x) := ![0, 1, 0, 0, 0]
      change flatCosymplecticMetric5 _ n w = 0
      rw [flatCosymplecticMetric5_apply]
      simp [LinearMap.BilinForm.lightlikeModel5Bilin_apply, n, w, coneNullVec])

@[simp] private lemma coneModel5HalfLightlike_imm :
    coneModel5HalfLightlike.imm = coneModel5Imm := HalfLightlikeSubmanifold.ofNullTransSec_imm ..

@[simp] private lemma coneModel5HalfLightlike_radSec (x : Fin 3 → ℝ) :
    coneModel5HalfLightlike.radSec x = ![1, 0, 0] :=
  congrFun (HalfLightlikeSubmanifold.ofNullTransSec_radSec ..) x

@[simp] private lemma coneModel5HalfLightlike_screenTransSec (x : Fin 3 → ℝ) :
    coneModel5HalfLightlike.screenTransSec x = ![0, 1, 0, 0, 0] :=
  congrFun (HalfLightlikeSubmanifold.ofNullTransSec_screenTransSec ..) x

@[simp] private lemma coneModel5HalfLightlike_nullTransSec (x : Fin 3 → ℝ) :
    coneModel5HalfLightlike.nullTransSec x = coneNullVec x :=
  HalfLightlikeSubmanifold.nullTransSec_ofNullTransSec ..

/-- Radical dual 1-form on `coneModel5HalfLightlike`: $\lambda_x(u) = u_0$. -/
@[simp] theorem coneModel5HalfLightlike_radForm (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    coneModel5HalfLightlike.radForm x u = (u : Fin 3 → ℝ) 0 := by
  have hn : coneModel5HalfLightlike.nullTransSec x =
      coneNullVecTS (coneModel5HalfLightlike.imm x) x :=
    coneModel5HalfLightlike_nullTransSec x
  rw [HalfLightlikeSubmanifold.radForm_apply, hn, coneModel5HalfLightlike_imm,
    flatCosymplecticMetric5_apply, coneModel5Imm_mfderiv]
  change LinearMap.BilinForm.lightlikeModel5Bilin (coneNullVec x) (coneVec _ _ _ _) = _
  rw [lightlikeModel5Bilin_coneNullVec]
  have hex : Real.exp (x 0) * Real.exp (-x 0) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (u : Fin 3 → ℝ) 0 * hex

/-- Screen projection on `coneModel5HalfLightlike`: $P_x(u) = (0, u_1, u_2)$. -/
@[simp] theorem coneModel5HalfLightlike_screenProj (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    coneModel5HalfLightlike.screenProj x u = ![0, (u : Fin 3 → ℝ) 1, (u : Fin 3 → ℝ) 2] := by
  let u' : Fin 3 → ℝ := u
  have h := coneModel5HalfLightlike.eq_screenProj_add_radForm_smul x u
  rw [coneModel5HalfLightlike_radForm, coneModel5HalfLightlike_radSec] at h
  have hsub : (coneModel5HalfLightlike.screenProj x u : Fin 3 → ℝ) =
      fun i ↦ u' i - u' 0 * (![1, 0, 0] : Fin 3 → ℝ) i := eq_sub_of_add_eq h.symm
  change (coneModel5HalfLightlike.screenProj x u : Fin 3 → ℝ) = _
  rw [hsub]; refine funext fun i ↦ ?_; fin_cases i <;> simp [u']

private lemma coneModel5HalfLightlike_shapeEStar_aux
    {cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun y : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)}
    (hcov : ∀ (σ : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) (y : Fin 5 → ℝ)
      (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y), (σ y : Fin 5 → ℝ) 4 = 0 →
      cov σ y v = fderiv ℝ σ y v)
    (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    coneModel5HalfLightlike.shapeEStar cov x u = ![0, -(u : Fin 3 → ℝ) 1, 0] := by
  let σL : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ![y 0, 0, y 2, y 3, 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let σ : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := fun y ↦ σL y
  have heq : (fun y : Fin 3 → ℝ ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
      coneModel5HalfLightlike.imm y (coneModel5HalfLightlike.radSec y)) =
      fun y ↦ σ (coneModel5HalfLightlike.imm y) := funext fun y ↦ by
    let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := ![1, 0, 0]
    have hrad : coneModel5HalfLightlike.radSec y = e0 := coneModel5HalfLightlike_radSec y
    rw [coneModel5HalfLightlike_imm, hrad, coneModel5Imm_mfderiv]
    change coneVec ((e0 : Fin 3 → ℝ) 0 * Real.exp (y 0))
      ((e0 : Fin 3 → ℝ) 1 * Real.exp (y 0)) ((e0 : Fin 3 → ℝ) 2) (y 1) = σL (coneImmFun y)
    refine funext fun i ↦ ?_
    fin_cases i <;> simp [σL, e0, coneImmFun, coneVec]
  have hdiff : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% σ)
      (coneModel5HalfLightlike.imm x) :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 σL.differentiableAt
  let u₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := toTS3 x ![coord3 u 0, coord3 u 1, 0]
  have hpb : coneModel5HalfLightlike.pullbackConn cov
      (fun y ↦ mfderiv _ _ coneModel5HalfLightlike.imm y (coneModel5HalfLightlike.radSec y)) x u =
      mfderiv _ _ coneModel5HalfLightlike.imm x u₀ := by
    rw [heq, coneModel5HalfLightlike.pullbackConn_comp_apply cov
      (coneModel5HalfLightlike.imm.contMDiff.mdifferentiable (by simp) x) hdiff u,
      coneModel5HalfLightlike_imm, hcov σ _ _ rfl]
    change fderiv ℝ σL (coneModel5Imm x) (mfderiv _ _ coneModel5Imm x u) =
      mfderiv _ _ coneModel5Imm x u₀
    rw [σL.fderiv, coneModel5Imm_mfderiv, coneModel5Imm_mfderiv]
    refine funext fun i ↦ ?_
    fin_cases i <;> simp [σL, coneVecTS, coneVec, u₀, toTS3, coord3]
  rw [HalfLightlikeSubmanifold.shapeEStar_apply, HalfLightlikeSubmanifold.inducedConn_apply, hpb,
    HalfLightlikeSubmanifold.ambientTanProj_mfderiv, coneModel5HalfLightlike_screenProj]
  change (-![0, coord3 u 1, (0 : ℝ)] : Fin 3 → ℝ) = _
  refine funext fun i ↦ ?_; fin_cases i <;> simp [coord3]

/-- Radical shape operator $A_E^*$ on `coneModel5HalfLightlike` under `flatCosymplecticLC5`. -/
@[simp] theorem coneModel5HalfLightlike_shapeEStar_lc (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    coneModel5HalfLightlike.shapeEStar flatCosymplecticLC5 x u = ![0, -(u : Fin 3 → ℝ) 1, 0] :=
  coneModel5HalfLightlike_shapeEStar_aux (fun σ y v _ ↦ flatCosymplecticLC5_apply σ y v) x u

/-- Radical shape operator $A_E^*$ on `coneModel5HalfLightlike` under SSNM. -/
@[simp] theorem coneModel5HalfLightlike_shapeEStar_ssnm (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    coneModel5HalfLightlike.shapeEStar
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
      ![0, -(u : Fin 3 → ℝ) 1, 0] :=
  coneModel5HalfLightlike_shapeEStar_aux (fun σ y v h4 ↦ by
    rw [ssnm_flatCosymplecticModel5_apply, show (σ y : Fin 5 → ℝ) (Fin.last 4) = 0 from h4,
      zero_smul, add_zero]; rfl) x u

/-- Reeb coefficient $a = \eta(N) = 0$ on `coneModel5HalfLightlike`. -/
@[simp] theorem coneModel5HalfLightlike_reebA (x : Fin 3 → ℝ) :
    coneModel5HalfLightlike.reebA flatCosymplecticModel5 x = 0 := by
  let n : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5HalfLightlike.imm x) := coneNullVec x
  have hn : coneModel5HalfLightlike.nullTransSec x = n := coneModel5HalfLightlike_nullTransSec x
  rw [HalfLightlikeSubmanifold.reebA_apply, hn, flatCosymplecticModel5_η_apply]; rfl

/-- Reeb coefficient $b = \eta(d\iota E) = 0$ on `coneModel5HalfLightlike`. -/
@[simp] theorem coneModel5HalfLightlike_reebB (x : Fin 3 → ℝ) :
    coneModel5HalfLightlike.reebB flatCosymplecticModel5 x = 0 := by
  let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![1, 0, 0]
  have hrad : coneModel5HalfLightlike.radSec x = e0 := coneModel5HalfLightlike_radSec x
  rw [HalfLightlikeSubmanifold.reebB_apply, coneModel5HalfLightlike_imm, hrad,
    coneModel5Imm_mfderiv, flatCosymplecticModel5_η_apply]; rfl

/-- Reeb coefficient $e = \varepsilon\,\eta(W) = 0$ on `coneModel5HalfLightlike`. -/
@[simp] theorem coneModel5HalfLightlike_reebE (x : Fin 3 → ℝ) :
    coneModel5HalfLightlike.reebE flatCosymplecticModel5 x = 0 := by
  let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (coneModel5HalfLightlike.imm x) := ![0, 1, 0, 0, 0]
  have hw : coneModel5HalfLightlike.screenTransSec x = w :=
    coneModel5HalfLightlike_screenTransSec x
  rw [HalfLightlikeSubmanifold.reebE_apply, hw, flatCosymplecticModel5_η_apply]; simp [w]

/-- Constant screen-shift vector field $W_S = (0, 1, 0)$ on `coneModel5HalfLightlike`. -/
def coneModel5ScreenShift : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  fun _ ↦ ![0, 1, 0]

/-- Smoothness of `coneModel5ScreenShift`. -/
theorem coneModel5ScreenShift_contMDiff :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞ (T% coneModel5ScreenShift) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- `coneModel5ScreenShift` lies in the screen distribution $S(TM)$. -/
theorem coneModel5ScreenShift_screenProj (y : Fin 3 → ℝ) :
    coneModel5HalfLightlike.screenProj y (coneModel5ScreenShift y) = coneModel5ScreenShift y := by
  rw [coneModel5HalfLightlike_screenProj]; rfl

/-- Screen-changed half-lightlike submanifold `coneModel5HalfLightlike.changeScreen` along
`coneModel5ScreenShift`. -/
def coneModel5ChangedScreen :
    HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
      𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) flatCosymplecticMetric5 :=
  coneModel5HalfLightlike.changeScreen coneModel5ScreenShift coneModel5ScreenShift_contMDiff
    coneModel5ScreenShift_screenProj

private lemma coneModel5HalfLightlike_counterexample_aux
    (cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun y : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y))
    (hshape : ∀ x u, coneModel5HalfLightlike.shapeEStar cov x u = ![0, -(u : Fin 3 → ℝ) 1, 0])
    (hpair : coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) ![0, 1, 0] ![0, 1, 0] =
      coneModel5HalfLightlike.inducedMetric (0 : Fin 3 → ℝ)
        (coneModel5HalfLightlike.shapeEStar cov (0 : Fin 3 → ℝ) ![0, 1, 0]) ![0, 1, 0])
    (hBrad : coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) ![0, 1, 0]
        (coneModel5HalfLightlike.radSec (0 : Fin 3 → ℝ)) = 0)
    (hinv : ∀ r, meanCurvStar coneModel5ChangedScreen cov (0 : Fin 3 → ℝ) r =
      meanCurvStar coneModel5HalfLightlike cov (0 : Fin 3 → ℝ) r) :
    let Z₁ : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ) := ![0, 1, 0]
    coneModel5HalfLightlike.screenProj (0 : Fin 3 → ℝ) Z₁ = Z₁ ∧
    coneModel5HalfLightlike.shapeEStar cov (0 : Fin 3 → ℝ) Z₁ = (-1 : ℝ) • Z₁ ∧
    coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) Z₁
      (coneModel5ScreenShift (0 : Fin 3 → ℝ)) = -1 ∧
    (¬ ∃ k' k : ℝ, (k' - k) • Z₁ =
      -coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) Z₁
        (coneModel5ScreenShift (0 : Fin 3 → ℝ)) •
        coneModel5HalfLightlike.radSec (0 : Fin 3 → ℝ)) ∧
    (¬ ∃ k' : ℝ, coneModel5ChangedScreen.shapeEStar cov (0 : Fin 3 → ℝ) Z₁ = k' • Z₁) ∧
    ∀ r : ℕ, meanCurvStar coneModel5ChangedScreen cov (0 : Fin 3 → ℝ) r =
      meanCurvStar coneModel5HalfLightlike cov (0 : Fin 3 → ℝ) r := by
  intro Z₁
  have hscr0 : coneModel5HalfLightlike.screenProj (0 : Fin 3 → ℝ) Z₁ = Z₁ :=
    coneModel5ScreenShift_screenProj 0
  have hsh0 : coneModel5HalfLightlike.shapeEStar cov (0 : Fin 3 → ℝ) Z₁ = (-1 : ℝ) • Z₁ := by
    rw [hshape]
    change (![0, -(1 : ℝ), 0] : Fin 3 → ℝ) = fun i ↦ (-1 : ℝ) * (![0, 1, 0] : Fin 3 → ℝ) i
    refine funext fun i ↦ ?_; fin_cases i <;> norm_num
  have hB : coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) Z₁
      (coneModel5ScreenShift (0 : Fin 3 → ℝ)) = -1 := by
    change coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) ![0, 1, 0] ![0, 1, 0] = -1
    rw [hpair]; change coneModel5HalfLightlike.inducedMetric 0
      (coneModel5HalfLightlike.shapeEStar cov 0 Z₁) Z₁ = -1
    rw [hsh0, HalfLightlikeSubmanifold.inducedMetric_apply, coneModel5HalfLightlike_imm,
      map_smul, map_smul, smul_apply, flatCosymplecticMetric5_apply, coneModel5Imm_mfderiv]
    change (-1 : ℝ) • LinearMap.BilinForm.lightlikeModel5Bilin (coneVec _ _ _ _)
      (coneVec _ _ _ _) = -1
    rw [lightlikeModel5Bilin_coneVec]; norm_num [Z₁]
  have hmetric : coneModel5HalfLightlike.inducedMetric (0 : Fin 3 → ℝ)
      (coneModel5ScreenShift (0 : Fin 3 → ℝ))
      (coneModel5HalfLightlike.shapeEStar cov (0 : Fin 3 → ℝ) Z₁) = -1 := by
    rw [coneModel5HalfLightlike.inducedMetric_comm]; exact hpair.symm.trans hB
  refine ⟨hscr0, hsh0, hB, ?_, ?_, hinv⟩
  · rintro ⟨k', k, hk⟩
    have hd := eq_of_eigenvector_shift_radSec coneModel5HalfLightlike (0 : Fin 3 → ℝ) hscr0 hk
    rw [hB, neg_neg] at hd; norm_num at hd
  · exact not_eigenvector_changeScreen_of_shift_ne_zero coneModel5HalfLightlike cov
      coneModel5ScreenShift coneModel5ScreenShift_contMDiff coneModel5ScreenShift_screenProj
      (0 : Fin 3 → ℝ) hscr0 hBrad (by rw [hmetric]; norm_num)

/-- **Verified non-vacuous counterexample under Levi-Civita (`flatCosymplecticLC5`)**:
disproves `arXiv:1608.02516` Section 3's eigenvalue-shift claim `(k' - k) Z₁ = -B(Z₁, W_S) E` and
establishes screen-change invariance $S_r'^* = S_r^*$. -/
theorem coneModel5HalfLightlike_counterexample_lc :
    let Z₁ : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ) := ![0, 1, 0]
    coneModel5HalfLightlike.screenProj (0 : Fin 3 → ℝ) Z₁ = Z₁ ∧
    coneModel5HalfLightlike.shapeEStar flatCosymplecticLC5 (0 : Fin 3 → ℝ) Z₁ = (-1 : ℝ) • Z₁ ∧
    coneModel5HalfLightlike.secondFFB flatCosymplecticLC5 (0 : Fin 3 → ℝ) Z₁
      (coneModel5ScreenShift (0 : Fin 3 → ℝ)) = -1 ∧
    (¬ ∃ k' k : ℝ, (k' - k) • Z₁ =
      -coneModel5HalfLightlike.secondFFB flatCosymplecticLC5 (0 : Fin 3 → ℝ) Z₁
        (coneModel5ScreenShift (0 : Fin 3 → ℝ)) •
        coneModel5HalfLightlike.radSec (0 : Fin 3 → ℝ)) ∧
    (¬ ∃ k' : ℝ,
      coneModel5ChangedScreen.shapeEStar flatCosymplecticLC5 (0 : Fin 3 → ℝ) Z₁ = k' • Z₁) ∧
    ∀ r : ℕ, meanCurvStar coneModel5ChangedScreen flatCosymplecticLC5 (0 : Fin 3 → ℝ) r =
      meanCurvStar coneModel5HalfLightlike flatCosymplecticLC5 (0 : Fin 3 → ℝ) r :=
  coneModel5HalfLightlike_counterexample_aux flatCosymplecticLC5
    coneModel5HalfLightlike_shapeEStar_lc
    (coneModel5HalfLightlike.inducedMetric_shapeEStar_of_isMetricCompatible
      isLeviCivitaConnection_flatCosymplecticLC5.isMetricCompatible (0 : Fin 3 → ℝ) _ _).symm
    (coneModel5HalfLightlike.secondFFB_radSec_right_of_isMetricCompatible
      isLeviCivitaConnection_flatCosymplecticLC5.isMetricCompatible (0 : Fin 3 → ℝ) _)
    (fun r ↦ meanCurvStar_changeScreen_of_isLeviCivitaConnection
      coneModel5HalfLightlike isLeviCivitaConnection_flatCosymplecticLC5 coneModel5ScreenShift
      coneModel5ScreenShift_contMDiff coneModel5ScreenShift_screenProj 0 r)

/-- **Verified non-vacuous counterexample under SSNM (`flatCosymplecticModel5.ssnm`)**:
disproves `arXiv:1608.02516` Section 3's eigenvalue-shift claim `(k' - k) Z₁ = -B(Z₁, W_S) E` and
establishes screen-change invariance $S_r'^* = S_r^*$. -/
theorem coneModel5HalfLightlike_counterexample_ssnm :
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let Z₁ : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ) := ![0, 1, 0]
    coneModel5HalfLightlike.screenProj (0 : Fin 3 → ℝ) Z₁ = Z₁ ∧
    coneModel5HalfLightlike.shapeEStar cov (0 : Fin 3 → ℝ) Z₁ = (-1 : ℝ) • Z₁ ∧
    coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) Z₁
      (coneModel5ScreenShift (0 : Fin 3 → ℝ)) = -1 ∧
    (¬ ∃ k' k : ℝ, (k' - k) • Z₁ =
      -coneModel5HalfLightlike.secondFFB cov (0 : Fin 3 → ℝ) Z₁
        (coneModel5ScreenShift (0 : Fin 3 → ℝ)) •
        coneModel5HalfLightlike.radSec (0 : Fin 3 → ℝ)) ∧
    (¬ ∃ k' : ℝ, coneModel5ChangedScreen.shapeEStar cov (0 : Fin 3 → ℝ) Z₁ = k' • Z₁) ∧
    ∀ r : ℕ, meanCurvStar coneModel5ChangedScreen cov (0 : Fin 3 → ℝ) r =
      meanCurvStar coneModel5HalfLightlike cov (0 : Fin 3 → ℝ) r := by
  have hSSNM := flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_flatCosymplecticLC5
  exact coneModel5HalfLightlike_counterexample_aux _ coneModel5HalfLightlike_shapeEStar_ssnm
    (by have hp := coneModel5HalfLightlike.inducedMetric_shapeEStar_of_ssnm hSSNM
          (0 : Fin 3 → ℝ) ![0, 1, 0] ![0, 1, 0]
        rw [coneModel5HalfLightlike_reebB, zero_mul, sub_zero] at hp; exact hp.symm)
    (coneModel5HalfLightlike.secondFFB_radSec_right_of_ssnm hSSNM (0 : Fin 3 → ℝ) _)
    (fun r ↦ meanCurvStar_changeScreen_of_ssnm coneModel5HalfLightlike hSSNM coneModel5ScreenShift
      coneModel5ScreenShift_contMDiff coneModel5ScreenShift_screenProj 0 r)

/-- Exact pullback covariant derivative of `coneModel5HalfLightlike.nullTransSec` under SSNM:
gives both `shapeN = -(1/2 * exp (-2 * x 0)) • shapeEStar` and `formTau = -u 0` (so `τ(E) = -1`).
-/
private lemma coneModel5HalfLightlike_pullback_nullTransSec_ssnm (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let u₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
      toTS3 x ![0, -(1 / 2) * Real.exp (-2 * x 0) * coord3 u 1, 0]
    coneModel5HalfLightlike.pullbackConn cov coneModel5HalfLightlike.nullTransSec x u =
      -coord3 u 0 • coneModel5HalfLightlike.nullTransSec x +
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) coneModel5HalfLightlike.imm x u₀ := by
  intro cov u₀
  let u' : Fin 3 → ℝ := u
  let σN_fn : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun y ↦
    ![-(1 / 2) * y 0 / y 2 ^ 2, 0, 1 / 2 / y 2, -(1 / 2) * y 3 / y 2 ^ 2, 0]
  let σN : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := σN_fn
  have hcomp : σN_fn ∘ coneImmFun = coneNullVec := funext fun y ↦ by
    have he : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
    have hex : Real.exp (-y 0) = (Real.exp (y 0))⁻¹ := Real.exp_neg (y 0)
    ext i; fin_cases i <;> simp [σN_fn, coneImmFun, coneVec, coneNullVec, hex] <;> field_simp
  have hfdN : DifferentiableAt ℝ σN_fn (coneImmFun x) := by
    have hy2 : coneImmFun x 2 ≠ 0 := by simp [coneImmFun, coneVec, Real.exp_ne_zero]
    have hp (k : Fin 5) : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y k) (coneImmFun x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).differentiableAt
    have hp2sq : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y 2 ^ 2) (coneImmFun x) := by
      simpa only [sq] using (hp 2).fun_mul (hp 2)
    have hinv2 : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ (y 2 ^ 2)⁻¹) (coneImmFun x) :=
      (differentiableAt_inv (pow_ne_zero 2 hy2)).comp (coneImmFun x) hp2sq
    refine differentiableAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (((hp 0).const_mul (-(1 / 2 : ℝ))).fun_mul hinv2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [σN_fn, div_eq_mul_inv])
    · exact differentiableAt_const _
    · exact (((differentiableAt_inv hy2).comp (coneImmFun x) (hp 2)).const_mul
        (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [σN_fn, div_eq_mul_inv])
    · exact (((hp 3).const_mul (-(1 / 2 : ℝ))).fun_mul hinv2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [σN_fn, div_eq_mul_inv])
    · exact differentiableAt_const _
  have hdiffN : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% σN)
      (coneModel5HalfLightlike.imm x) := by
    rw [coneModel5HalfLightlike_imm]
    exact TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hfdN
  have hfdImm : DifferentiableAt ℝ coneImmFun x :=
    (coneModel5Imm.contMDiff.mdifferentiable (by simp) x).differentiableAt
  have hnull_sec : coneModel5HalfLightlike.nullTransSec =
      fun y ↦ σN (coneModel5HalfLightlike.imm y) := funext fun y ↦ by
    rw [coneModel5HalfLightlike_nullTransSec, coneModel5HalfLightlike_imm]
    exact (congrFun hcomp y).symm
  have hpb : coneModel5HalfLightlike.pullbackConn cov coneModel5HalfLightlike.nullTransSec x u =
      fderiv ℝ coneNullVec x u' := by
    rw [hnull_sec, coneModel5HalfLightlike.pullbackConn_comp_apply cov
      (coneModel5HalfLightlike.imm.contMDiff.mdifferentiable (by simp) x) hdiffN u,
      coneModel5HalfLightlike_imm, ssnm_flatCosymplecticModel5_apply]
    have hη0 : (σN (coneModel5Imm x) : Fin 5 → ℝ) (Fin.last 4) = 0 := rfl
    rw [hη0, zero_smul, add_zero, mfderiv_eq_fderiv]
    change fderiv ℝ σN_fn (coneImmFun x) (fderiv ℝ coneImmFun x u') = _
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hfdN hfdImm, hcomp]
  rw [hpb, coneModel5HalfLightlike_nullTransSec, coneModel5HalfLightlike_imm]
  have he : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (-y 0))
      ((-Real.exp (-x 0)) • pr3 0) x :=
    ((hasFDerivAt_exp_coord x (-1) 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by ext v; simp)
  have hex2 : Real.exp (-(2 * x 0)) * Real.exp (x 0) = Real.exp (-x 0) := by
    rw [← Real.exp_add]; ring_nf
  let gN : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![(-(1 / 2 : ℝ)) • (ch (x 1) • ((-Real.exp (-x 0)) • pr3 0) +
        Real.exp (-x 0) • (sh (x 1) • pr3 1)),
      0, (1 / 2 : ℝ) • ((-Real.exp (-x 0)) • pr3 0),
      (-(1 / 2 : ℝ)) • (sh (x 1) • ((-Real.exp (-x 0)) • pr3 0) +
        Real.exp (-x 0) • (ch (x 1) • pr3 1)), 0]
  let mv : Fin 5 → ℝ := mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) coneModel5Imm x u₀
  have hmv : mv = coneVec ((u₀ : Fin 3 → ℝ) 0 * Real.exp (x 0))
      ((u₀ : Fin 3 → ℝ) 1 * Real.exp (x 0)) ((u₀ : Fin 3 → ℝ) 2) (x 1) :=
    coneModel5Imm_mfderiv x u₀
  change fderiv ℝ coneNullVec x u' = -u' 0 • coneNullVec x + mv
  rw [hmv]
  have hu'1 : coord3 u 1 = u' 1 := rfl
  refine funext fun i ↦ ?_
  refine (fderiv_pi_apply (f := coneNullVec) (x := x) (u := u') (g := gN)
    (fun j ↦ ?_) i).trans ?_
  · fin_cases j
    · refine ((he.mul (hasFDerivAt_ch_coord x)).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [coneNullVec]; ring) |>.congr_fderiv ?_
      ext v; simp [gN, pr3]; ring
    · simpa [coneNullVec, gN] using hasFDerivAt_const (0 : ℝ) x
    · refine (he.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [coneNullVec]) |>.congr_fderiv ?_
      ext v; simp [gN, pr3]
    · refine ((he.mul (hasFDerivAt_sh_coord x)).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [coneNullVec]; ring) |>.congr_fderiv ?_
      ext v; simp [gN, pr3]; ring
    · simpa [coneNullVec, gN] using hasFDerivAt_const (0 : ℝ) x
  · fin_cases i <;> simp [gN, u₀, toTS3, hu'1, coneNullVec, coneVec, pr3]
    · linear_combination (1 / 2 * sh (x 1) * u' 1) * hex2
    · ring
    · linear_combination (1 / 2 * ch (x 1) * u' 1) * hex2

/-- Exact connection 1-form $\tau$ on `coneModel5HalfLightlike` under SSNM: $\tau(u) = -u_0$
(in particular $\tau(E) = -1 \neq 0$). -/
@[simp] theorem coneModel5HalfLightlike_formTau_ssnm (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    coneModel5HalfLightlike.formTau
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
      -(u : Fin 3 → ℝ) 0 := by
  rw [HalfLightlikeSubmanifold.formTau_apply,
    coneModel5HalfLightlike_pullback_nullTransSec_ssnm x u]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    HalfLightlikeSubmanifold.apply_nullTransSec_radSec,
    HalfLightlikeSubmanifold.apply_mfderiv_radSec, mul_one, add_zero, coord3]

/-- Exact `shapeN = -(1/2 * exp (-2 * x 0)) • shapeEStar` proportionality on
`coneModel5HalfLightlike` confirming that `coneModel5HalfLightlike` is a genuine SAC submanifold
(`a = b = e = 0`) under `flatCosymplecticModel5`'s SSNM connection. -/
theorem coneModel5HalfLightlike_sac_prop (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    coneModel5HalfLightlike.reebA flatCosymplecticModel5 x = 0 ∧
    coneModel5HalfLightlike.reebB flatCosymplecticModel5 x = 0 ∧
    coneModel5HalfLightlike.reebE flatCosymplecticModel5 x = 0 ∧
    coneModel5HalfLightlike.shapeN cov x u =
      -(1 / 2 * Real.exp (-2 * x 0)) • coneModel5HalfLightlike.shapeEStar cov x u := by
  intro cov
  let u' : Fin 3 → ℝ := u
  refine ⟨coneModel5HalfLightlike_reebA x, coneModel5HalfLightlike_reebB x,
    coneModel5HalfLightlike_reebE x, ?_⟩
  rw [HalfLightlikeSubmanifold.shapeN_apply,
    coneModel5HalfLightlike_pullback_nullTransSec_ssnm x u, map_add, map_smul,
    coneModel5HalfLightlike.ambientTanProj_nullTransSec, smul_zero, zero_add,
    coneModel5HalfLightlike.ambientTanProj_mfderiv, coneModel5HalfLightlike_shapeEStar_ssnm]
  change (-![0, -(1 / 2) * Real.exp (-2 * x 0) * u' 1, 0] : Fin 3 → ℝ) =
    fun i ↦ -(1 / 2 * Real.exp (-2 * x 0)) * (![0, -u' 1, 0] : Fin 3 → ℝ) i
  refine funext fun i ↦ ?_; fin_cases i <;> simp

end ConeModel5Counterexample

end Papers.arxiv_1608_02516
