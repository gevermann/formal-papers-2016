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

public import Papers.arxiv_1608_02516.Defs
public import PaperLib.Geometry.Contact.IndefiniteFlatKenmotsu
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeDivergence
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeIdentities

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Examples and Source Discrepancies for SAC Half-Lightlike Submanifolds

This module formalizes the geometric examples and source discrepancies in Sections 2 and 4 of
Massamba–Ssekajja (`arXiv:1608.02516v1`), together with verified genuine witnesses:

1. **Example 2.1 (`ex21_*`) & Levi-Civita `(-1)`-Kenmotsu SAC witness
   (`kenmotsuConeHalfLightlike`)**:
   - Proves the metric-compatibility inconsistencies in Example 2.1's connection table (`∇_{u₁} u₁
     = ξ = -u₉` vs `∇_{u₁} u₉ = u₁`, and `∇_{u₅} u₇ = e^z u₁` vs `∇_{u₅} u₁ = 0`) with non-vacuity
     on the `9`-dimensional warped `(-1)`-Kenmotsu metric of signature `(7, 2)`, the `(2.27)`
     inconsistency (`A_N E = -ξ`), and the `a = 0` SAC obstruction under `IsBetaKenmotsu _ (-1)`.
   - Constructs a verified global `3`-dimensional lightlike cone `kenmotsuConeHalfLightlike` inside
     `(Fin 5 → ℝ, warpedKenmotsuModel5, warpedKenmotsuLC5)` satisfying `IsBetaKenmotsu _ (-1)`,
     `IsScreenAlmostConformal` with `φ(t, s, z) = (1 / 2) * exp (2 * z - 2 * t)`, and nonzero
     `shapeEStar`.
2. **Example 4.3 (`ex43_*`) & `a = 0, φ = -1/4` SSNM witness (`ssnmHelixHalfLightlike`)**:
   - Proves that under any SSNM connection on a flat pseudo-Euclidean almost contact manifold, a
     constant vector field `N₀` with `η(N₀) = 0` is parallel (`cov (fun _ ↦ N₀) x u = 0`),
     refuting Example 4.3's `∇̄_{Z₁} N = (1 / 4) Z₁` and forcing `A_N = 0`.
   - Constructs a verified global `3`-dimensional half-lightlike helix-cone
     `ssnmHelixHalfLightlike` inside `(Fin 5 → ℝ, flatCosymplecticModel5)` under its SSNM
     connection satisfying `a = 0` (`ξ ∈ Γ(S(TM))`), `IsScreenAlmostHomothetic` with `φ = -1 / 4`,
     and nonzero `shapeEStar`.
3. **Tilted flat cosymplectic model (`flatModel5HalfLightlike a`)**:
   - Establishes `IsReebTangent` and `shapeN = -a • id` under the SSNM connection for every `a`.

All declarations live in `namespace Papers.arxiv_1608_02516` under standard Lean axioms.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative Function Manifold TauCeti.Manifold
  VectorField
open HalfLightlikeSubmanifold IndefiniteAlmostContactMetric
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1608_02516

section SharedHelpers

private lemma contMDiff_pullback_vectorSpace
    {g : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 5 → ℝ), Fin 5 → ℝ⟯}
    {s : (Fin 3 → ℝ) → (Fin 5 → ℝ)} (hs : ContDiff ℝ ∞ s) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 5 → ℝ)) ∞
      (fun x : Fin 3 → ℝ ↦ TotalSpace.mk' (Fin 5 → ℝ)
        (E := (g : (Fin 3 → ℝ) → (Fin 5 → ℝ)) *ᵖ
          (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : (Fin 5 → ℝ) → Type _)) x (s x)) := by
  have hs_tb : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞
      (fun x : Fin 3 → ℝ ↦ TotalSpace.mk' (Fin 5 → ℝ)
        (E := TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) (g x) (s x)) := fun p ↦ by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨g.contMDiff p, ?_⟩
    have hfun : (fun q : Fin 3 → ℝ ↦ (trivializationAt (Fin 5 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) (g p) (TotalSpace.mk' (Fin 5 → ℝ)
          (E := TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) (g q) (s q))).2) = s := by
      funext q; rw [TangentBundle.trivializationAt_apply]
      change tangentCoordChange 𝓘(ℝ, Fin 5 → ℝ) (g p) (g q) (g q) (s q) = s q; simp
    rw [hfun]; exact hs.contMDiff p
  exact (Bundle.Pullback.contMDiff_iff g g.contMDiff).mpr ⟨contMDiff_id, hs_tb⟩

private lemma fin3_eq_iff (u v : Fin 3 → ℝ) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
   fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> [exact h0; exact h1; exact h2]⟩

private lemma diffAt_div5 {f g : (Fin 5 → ℝ) → ℝ} {y : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (h0 : g y ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ f z / g z) y := by
  have heq : (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ := funext fun z ↦ div_eq_mul_inv _ _
  rw [heq]; exact hf.fun_mul (hg.inv h0)

private def pr3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma hasFDerivAt_exp_x0 (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 0)) (Real.exp (x 0) • pr3 0) x := by
  have h := (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (pr3 0).hasFDerivAt; exact h

private lemma hasFDerivAt_cos_x1 (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 1)) ((-Real.sin (x 1)) • pr3 1) x := by
  have h := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (pr3 1).hasFDerivAt; exact h

private lemma hasFDerivAt_sin_x1 (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 1)) (Real.cos (x 1) • pr3 1) x := by
  have h := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (pr3 1).hasFDerivAt; exact h

private lemma exp_mul_exp_eq_one {a b : ℝ} (h : a + b = 0) : Real.exp a * Real.exp b = 1 := by
  rw [← Real.exp_add, h, Real.exp_zero]

private lemma exp_rot_left_inv (t s u0 u1 : ℝ) :
    Real.exp (-t) * (-Real.sin s * (u0 * Real.exp t * Real.cos s - u1 * Real.exp t * Real.sin s) +
        Real.cos s * (u0 * Real.exp t * Real.sin s + u1 * Real.exp t * Real.cos s)) = u1 := by
  have hex : Real.exp (-t) * Real.exp t = 1 := exp_mul_exp_eq_one (by ring)
  calc _ = u1 * (Real.exp (-t) * Real.exp t) * (Real.sin s ^ 2 + Real.cos s ^ 2) := by ring
    _ = u1 := by rw [hex, Real.sin_sq_add_cos_sq, mul_one, mul_one]

private lemma warpedKenmotsuModel5_ξ_apply (y : Fin 5 → ℝ) :
    warpedKenmotsuModel5.ξ y = (Pi.single (Fin.last 4) 1 : Fin 5 → ℝ) :=
  warpedKenmotsuModel5_def ▸ warpedKenmotsuAlmostContact_ξ (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y

private lemma warpedKenmotsuModel5_η_apply (y : Fin 5 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) :
    warpedKenmotsuModel5.η y v = (v : Fin 5 → ℝ) (Fin.last 4) :=
  warpedKenmotsuModel5_def ▸
    warpedKenmotsuAlmostContact_η_apply (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y v

private lemma flatCosymplecticModel5_ξ_apply (y : Fin 5 → ℝ) :
    flatCosymplecticModel5.ξ y = (Pi.single (Fin.last 4) 1 : Fin 5 → ℝ) :=
  flatCosymplecticModel5_def ▸ flatAlmostContact_ξ (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y

private lemma flatCosymplecticModel5_η_apply (y : Fin 5 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) :
    flatCosymplecticModel5.η y v = (v : Fin 5 → ℝ) (Fin.last 4) :=
  flatCosymplecticModel5_def ▸ flatAlmostContact_η_apply (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y v

private lemma warpedKenmotsuMetric5_vec_apply (y : Fin 5 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) :
    warpedKenmotsuMetric5 y u v =
      (u : Fin 5 → ℝ) 4 * (v : Fin 5 → ℝ) 4 + Real.exp (-2 * y 4) *
        (-((u : Fin 5 → ℝ) 0 * (v : Fin 5 → ℝ) 0 + (u : Fin 5 → ℝ) 1 * (v : Fin 5 → ℝ) 1) +
          ((u : Fin 5 → ℝ) 2 * (v : Fin 5 → ℝ) 2 + (u : Fin 5 → ℝ) 3 * (v : Fin 5 → ℝ) 3)) := by
  rw [warpedKenmotsuMetric5_def, warpedKenmotsuMetric_apply]
  have h4 : (Fin.last (2 * 2) : Fin 5) = 4 := rfl
  simp only [h4, Fin.sum_univ_two, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma flatCosymplecticMetric5_vec_apply (x : Fin 5 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    flatCosymplecticMetric5 x u v =
      -(u : Fin 5 → ℝ) 0 * (v : Fin 5 → ℝ) 0 - (u : Fin 5 → ℝ) 1 * (v : Fin 5 → ℝ) 1 +
        (u : Fin 5 → ℝ) 2 * (v : Fin 5 → ℝ) 2 + (u : Fin 5 → ℝ) 3 * (v : Fin 5 → ℝ) 3 +
        (u : Fin 5 → ℝ) 4 * (v : Fin 5 → ℝ) 4 :=
  (flatCosymplecticMetric5_apply x u v).trans (LinearMap.BilinForm.lightlikeModel5Bilin_apply u v)

end SharedHelpers

/-! ### 1. Example 2.1 Discrepancies and Levi-Civita Kenmotsu SAC Witness -/

section Example21Discrepancies

variable {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

omit [FiniteDimensional ℝ F] in
/-- **Example 2.1 diagonal metric-compatibility discrepancy**: on any smooth pseudo-Riemannian
manifold `(N, gAmb)` with vector fields `u` differentiable at `x` satisfying `gAmb(u 8, u 8) = 1`,
`gAmb(u 0, u 8) = 0` identically, and `gAmb(u 0 x, u 0 x) = -1`, no `gAmb`-compatible connection
`cov` can satisfy both `cov (u 0) x (u 0 x) = -u 8 x` and `cov (u 8) x (u 0 x) = u 0 x`. -/
theorem ex21_connection_inconsistent_diag
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (hMC : gAmb.IsMetricCompatible cov) (u : Fin 9 → Π y : N, TangentSpace J y) (x : N)
    (hu0 : MDiffAt (T% (u 0)) x) (hu8 : MDiffAt (T% (u 8)) x)
    (h99 : gAmb x (u 8 x) (u 8 x) = 1) (h19 : ∀ y : N, gAmb y (u 0 y) (u 8 y) = 0)
    (h11 : gAmb x (u 0 x) (u 0 x) = -1)
    (hcov11 : cov (u 0) x (u 0 x) = -(u 8 x)) (hcov19 : cov (u 8) x (u 0 x) = u 0 x) : False := by
  have hm := hMC.mvfderiv_eq hu0 hu8 (u 0 x)
  rw [show (fun y : N ↦ gAmb y (u 0 y) (u 8 y)) = fun _ ↦ (0 : ℝ) from funext h19, mvfderiv_const,
    zero_apply, hcov11, hcov19, map_neg, neg_apply, h99, h11] at hm
  linarith

omit [FiniteDimensional ℝ F] in
/-- **Example 2.1 off-diagonal metric-compatibility discrepancy**: if `gAmb(u₇, u₁) = 0`
identically and `gAmb(u₁ x, u₁ x) = -1`, then for `c ≠ 0` no `gAmb`-compatible connection `cov`
can satisfy both `cov u₇ x (u₅ x) = c • u₁ x` and `cov u₁ x (u₅ x) = 0`. -/
theorem ex21_connection_inconsistent_offdiag
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (hMC : gAmb.IsMetricCompatible cov) (u₁ u₅ u₇ : Π y : N, TangentSpace J y) (x : N)
    (hu₁ : MDiffAt (T% u₁) x) (hu₇ : MDiffAt (T% u₇) x)
    (h71 : ∀ y : N, gAmb y (u₇ y) (u₁ y) = 0) (h11 : gAmb x (u₁ x) (u₁ x) = -1)
    {c : ℝ} (hc : c ≠ 0) (hcov57 : cov u₇ x (u₅ x) = c • u₁ x)
    (hcov51 : cov u₁ x (u₅ x) = 0) : False := by
  have hm := hMC.mvfderiv_eq hu₇ hu₁ (u₅ x)
  rw [show (fun y : N ↦ gAmb y (u₇ y) (u₁ y)) = fun _ ↦ (0 : ℝ) from funext h71, mvfderiv_const,
    zero_apply, hcov57, hcov51, map_smul, smul_apply, smul_eq_mul, h11, map_zero, add_zero] at hm
  exact hc (by linarith)

/-- Causal sign condition `ε k ^ 2 = 1` for the `9`-dimensional sign vector `![-1, 1, 1, 1]`. -/
theorem ex21CausalSign : ∀ k : Fin 4, (![-1, 1, 1, 1] : Fin 4 → ℝ) k ^ 2 = 1 := by
  intro k; fin_cases k <;> norm_num

private def ex21FrameIdx : Fin 9 → Fin 9 := ![0, 2, 3, 4, 1, 5, 6, 7, 8]

private lemma ex21FrameIdx_inj : Injective ex21FrameIdx := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ex21FrameIdx]

private def ex21Frame (y : Fin 9 → ℝ) (i : Fin 9) : TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y :=
  (if i = 8 then -1 else Real.exp (y 8)) • (Pi.single (ex21FrameIdx i) 1 : Fin 9 → ℝ)

/-- **Non-vacuity of Example 2.1 frame hypotheses**: the `9`-dimensional warped `(-1)`-Kenmotsu
manifold `(Fin 9 → ℝ, warpedKenmotsuMetric ![-1, 1, 1, 1])` of signature `(7, 2)` admits a global
smooth frame `u₀, ..., u₈` satisfying `gAmb(u₈, u₈) = 1`, `gAmb(uᵢ, u₈) = 0` (`i < 8`),
`gAmb(u₀, u₀) = -1`, `gAmb(u₆, u₀) = 0`, and `cov (u 8) x (u 0 x) = u 0 x`. -/
theorem ex21_frame_nonvacuity :
    ∃ u : Fin 9 → Π y : Fin 9 → ℝ, TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y,
      let g9 := warpedKenmotsuMetric (![-1, 1, 1, 1] : Fin 4 → ℝ) ex21CausalSign
      let cov9 := warpedKenmotsuLC (![-1, 1, 1, 1] : Fin 4 → ℝ)
      (∀ i, ContMDiff 𝓘(ℝ, Fin 9 → ℝ) 𝓘(ℝ, Fin 9 → ℝ).tangent ∞ (T% (u i))) ∧
      (∀ y, LinearIndependent ℝ (fun i ↦ u i y)) ∧
      (∀ y, g9 y (u 8 y) (u 8 y) = 1) ∧
      (∀ y, ∀ i : Fin 8, g9 y (u i.castSucc y) (u 8 y) = 0) ∧
      (∀ y, g9 y (u 0 y) (u 0 y) = -1) ∧
      (∀ y, g9 y (u 6 y) (u 0 y) = 0) ∧
      (∀ y, cov9 (u 8) y (u 0 y) = u 0 y) := by
  refine ⟨fun i y ↦ ex21Frame y i, ?_⟩; dsimp only
  let g9 := warpedKenmotsuMetric (![-1, 1, 1, 1] : Fin 4 → ℝ) ex21CausalSign
  let cov9 := warpedKenmotsuLC (![-1, 1, 1, 1] : Fin 4 → ℝ)
  have hsmooth : ∀ i, ContMDiff 𝓘(ℝ, Fin 9 → ℝ) 𝓘(ℝ, Fin 9 → ℝ).tangent ∞
      (T% (fun y ↦ ex21Frame y i)) := fun i ↦
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := Fin 9 → ℝ) (n := ∞)).2 <| by
      by_cases hi : i = 8
      · simp only [ex21Frame, hi, ↓reduceIte]; exact contDiff_const
      · simp only [ex21Frame, hi, ↓reduceIte]
        exact (Real.contDiff_exp.comp ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 9 ↦ ℝ) (8 : Fin 9)).contDiff)).smul contDiff_const
  have hlin : ∀ y, LinearIndependent ℝ (fun i ↦ ex21Frame y i) := fun y ↦
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      let v : Fin 9 → Fin 9 → ℝ := fun j ↦ ex21Frame y j
      have hc' : (∑ j : Fin 9, c j • v j) = 0 := hc
      have hcoord := congrFun hc' (ex21FrameIdx i)
      rw [Finset.sum_apply, Finset.sum_eq_single i] at hcoord
      · simp only [v, ex21Frame, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Pi.zero_apply] at hcoord
        by_cases hi : i = 8
        · simp only [hi, ↓reduceIte, mul_neg_one, neg_eq_zero] at hcoord; rwa [hi]
        · simp only [hi, ↓reduceIte] at hcoord
          exact (mul_eq_zero.mp hcoord).resolve_right (Real.exp_ne_zero _)
      · intro j _ hji
        have hne : ex21FrameIdx j ≠ ex21FrameIdx i := fun h ↦ hji (ex21FrameIdx_inj h)
        dsimp [v, ex21Frame]
        rw [Pi.single_eq_of_ne hne.symm, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlast8 : Fin.last (2 * 4) = (8 : Fin 9) := rfl
  have hg88 : ∀ y, g9 y (ex21Frame y 8) (ex21Frame y 8) = 1 := fun y ↦ by
    dsimp only [g9]; rw [warpedKenmotsuMetric_apply]
    simp [ex21Frame, ex21FrameIdx, hlast8, Fin.sum_univ_four, Pi.single_apply]
  have hgi8 : ∀ y, ∀ i : Fin 8, g9 y (ex21Frame y i.castSucc) (ex21Frame y 8) = 0 := fun y i ↦ by
    dsimp only [g9]; rw [warpedKenmotsuMetric_apply]
    fin_cases i <;> simp [ex21Frame, ex21FrameIdx, hlast8, Fin.sum_univ_four, Pi.single_apply]
  have hg00 : ∀ y, g9 y (ex21Frame y 0) (ex21Frame y 0) = -1 := fun y ↦ by
    dsimp only [g9]; rw [warpedKenmotsuMetric_apply]
    simp only [ex21Frame, Fin.reduceEq, ↓reduceIte, hlast8, ex21FrameIdx, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    norm_num [Pi.single_apply]; rw [← Real.exp_add]
    linarith [exp_mul_exp_eq_one (by ring : -(2 * y 8) + (y 8 + y 8) = 0)]
  have hg60 : ∀ y, g9 y (ex21Frame y 6) (ex21Frame y 0) = 0 := fun y ↦ by
    dsimp only [g9]; rw [warpedKenmotsuMetric_apply]
    simp only [ex21Frame, Fin.reduceEq, ↓reduceIte, hlast8, ex21FrameIdx, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    norm_num [Pi.single_apply]
  have hcov80 : ∀ y, cov9 (fun z ↦ ex21Frame z 8) y (ex21Frame y 0) = ex21Frame y 0 := fun y ↦ by
    let S9 := warpedKenmotsuAlmostContact (![-1, 1, 1, 1] : Fin 4 → ℝ) ex21CausalSign
    have hconst : (fun z : Fin 9 → ℝ ↦ ex21Frame z 8) = -S9.ξ := by
      funext z; rw [Pi.neg_apply, warpedKenmotsuAlmostContact_ξ]
      change ((-1 : ℝ) • (Pi.single (ex21FrameIdx 8) 1 : Fin 9 → ℝ)) = _
      ext k; simp [ex21FrameIdx]; rfl
    have hneg : cov9 (fun z ↦ ex21Frame z 8) y (ex21Frame y 0) =
        -cov9 S9.ξ y (ex21Frame y 0) :=
      hconst ▸ congrArg (· (ex21Frame y 0))
        (cov9.isCovariantDerivativeOnUniv.neg (S9.mdifferentiableAt_ξ y))
    have hη0 : S9.η y (ex21Frame y 0) = 0 := by
      rw [warpedKenmotsuAlmostContact_η_apply]; simp [ex21Frame, ex21FrameIdx, hlast8]
    rw [hneg, warpedKenmotsuLC_ξ, hη0, zero_smul, add_zero, neg_neg]
  exact ⟨hsmooth, hlin, hg88, hgi8, hg00, hg60, hcov80⟩

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Example 2.1 Eq. `(2.27)` radical discrepancy**: if `ξ` is tangent to `M`, `A_E^* E_x = 0`,
and `A_N E_x = -ξ_T(x)`, then Eq. `(2.27)` ($A_N u = \varphi A_E^* u + \lambda(u) \xi_T$) fails
at `u = E_x` for every `φ : M → ℝ`. -/
theorem ex21_eq224_radSec_inconsistent
    (H : HalfLightlikeSubmanifold I M J N gAmb) (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (hTan : IsReebTangent H SAmb) (φ : M → ℝ) (x : M)
    (hAE : H.shapeEStar cov x (H.radSec x) = 0)
    (hAN : H.shapeN cov x (H.radSec x) = -H.ambientTanProj x (SAmb.ξ (H.imm x)))
    (h24 : H.shapeN cov x (H.radSec x) = φ x • H.shapeEStar cov x (H.radSec x) +
      H.radForm x (H.radSec x) • H.ambientTanProj x (SAmb.ξ (H.imm x))) : False := by
  rw [hAN, hAE, smul_zero, zero_add, H.radForm_radSec, one_smul] at h24
  have hξT : H.ambientTanProj x (SAmb.ξ (H.imm x)) = 0 := by
    have h2 : (2 : ℝ) • H.ambientTanProj x (SAmb.ξ (H.imm x)) = 0 := by
      rw [two_smul]; conv_lhs => arg 1; rw [← h24]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hη := congrArg (fun v ↦ SAmb.η (H.imm x) (mfderiv I J H.imm x v)) hξT
  rw [hTan.mfderiv_ambientTanProj x, SAmb.η_ξ, map_zero, map_zero] at hη
  exact one_ne_zero hη

/-- **Obstruction to `a = 0` SAC on `(-1)`-Kenmotsu Levi-Civita manifolds**: on any nonempty
half-lightlike submanifold `H` of an indefinite `(-1)`-Kenmotsu manifold `(N, SAmb, gAmb)` with
Levi-Civita connection `cov`, if `ξ` is tangent to `M` and lies in the screen distribution (`a = 0`
everywhere), then `IsScreenAlmostConformal H SAmb cov φ` is impossible for every `φ : M → ℝ`. -/
theorem isScreenAlmostConformal_false_of_isBetaKenmotsu_neg_one_reebA_eq_zero [Nonempty M]
    [T2Space N] (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (hLC : gAmb.IsLeviCivitaConnection cov) (hBeta : SAmb.IsBetaKenmotsu cov (-1))
    (hA : ∀ x : M, H.reebA SAmb x = 0) (φ : M → ℝ) : ¬ IsScreenAlmostConformal H SAmb cov φ := by
  intro hSAC
  have hcov_ξ : ∀ (z : N) (v : TangentSpace J z),
      cov SAmb.ξ z v = -v + SAmb.η z v • SAmb.ξ z := fun z v ↦ by
    have h1 : SAmb.covDerivPhi cov z v (SAmb.ξ z) = -SAmb.φ z (cov SAmb.ξ z v) := by
      rw [SAmb.covDerivPhi_apply cov (SAmb.mdifferentiableAt_ξ z) v,
        show (fun y : N ↦ SAmb.φ y (SAmb.ξ y)) = 0 from funext SAmb.φ_ξ, cov.zero,
        Pi.zero_apply, zero_apply, zero_sub]
    have h2 : SAmb.covDerivPhi cov z v (SAmb.ξ z) = SAmb.φ z v := by
      rw [(isBetaKenmotsu_iff SAmb cov (-1)).mp hBeta z v (SAmb.ξ z), SAmb.apply_ξ_right,
        SAmb.η_φ, zero_smul, SAmb.η_ξ, one_smul, zero_sub, neg_one_smul, neg_neg]
    have hsq := congrArg (SAmb.φ z) (by rw [map_add, ← neg_eq_iff_add_eq_zero, ← h1, h2] :
      SAmb.φ z (cov SAmb.ξ z v + v) = 0)
    rw [SAmb.φ_apply_φ, map_zero, map_add, SAmb.η_covDeriv_ξ hLC.isMetricCompatible, zero_add,
      neg_add_eq_zero] at hsq
    calc cov SAmb.ξ z v = (cov SAmb.ξ z v + v) - v := by abel
      _ = -v + SAmb.η z v • SAmb.ξ z := by rw [hsq]; abel
  obtain ⟨x⟩ := ‹Nonempty M›
  let E_x := H.radSec x; let ξ_S := H.reebScreen SAmb x
  have hξ_eq : ∀ y, mfderiv I J H.imm y (H.screenProj y (H.reebScreen SAmb y)) =
      SAmb.ξ (H.imm y) := fun y ↦ by
    rw [H.screenProj_reebScreen]
    have hT := hSAC.reebTangent.ambientTanProj_xi_eq y
    rw [hA y, zero_smul, add_zero] at hT
    have hmf := hSAC.reebTangent.mfderiv_ambientTanProj y; rwa [hT] at hmf
  have hLHS : H.screenSecondFFC cov x E_x (H.screenProj x ξ_S) = -1 := by
    have hC := H.screenSecondFFC_apply_of_mdiffAt cov
      ((H.contMDiff_reebScreen SAmb).mdifferentiable (by simp) x) E_x
    change H.screenSecondFFC cov x E_x ξ_S = _ at hC
    have hB0 : SAmb.η (H.imm x) (mfderiv I J H.imm x E_x) = 0 := by
      have h := hSAC.reebTangent.reebB_eq_zero x; rwa [H.reebB_apply] at h
    rw [H.screenSecondFFC_screenProj_right, hC, H.inducedConn_apply, funext hξ_eq,
      H.pullbackConn_comp_apply cov (H.imm.contMDiff.mdifferentiable (by simp) x)
        (SAmb.mdifferentiableAt_ξ (H.imm x)) E_x,
      H.radForm_ambientTanProj, gAmb.apply_comm, hcov_ξ, map_add, map_neg, map_smul, smul_eq_mul,
      hB0, zero_mul, add_zero, gAmb.apply_comm _ (H.nullTransSec x), H.apply_radSec_nullTransSec]
  have hRHS : φ x * H.secondFFB cov x E_x ξ_S +
      H.radForm x E_x * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x ξ_S)) = 1 := by
    rw [H.secondFFB_radSec_left_of_isLeviCivitaConnection hLC x ξ_S, mul_zero, zero_add,
      H.radForm_radSec, hξ_eq x, SAmb.η_ξ, one_mul]
  have heq := hSAC.secondFFC_eq x E_x ξ_S; rw [hLHS, hRHS] at heq; linarith

end Example21Discrepancies

/-! ### 1b. Verified Levi-Civita `(-1)`-Kenmotsu SAC Witness (`kenmotsuConeHalfLightlike`) -/

section KenmotsuConeWitness

private def coneVec (a b c d s : ℝ) : Fin 5 → ℝ :=
  ![a, 0, b * Real.cos s - c * Real.sin s, b * Real.sin s + c * Real.cos s, d]

private def coneVecTS (y : Fin 5 → ℝ) (a b c d s : ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y :=
  coneVec a b c d s

private lemma coneVec_horiz_pair (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s : ℝ) :
    -(coneVec a₁ b₁ c₁ d₁ s 0 * coneVec a₂ b₂ c₂ d₂ s 0 +
        coneVec a₁ b₁ c₁ d₁ s 1 * coneVec a₂ b₂ c₂ d₂ s 1) +
      (coneVec a₁ b₁ c₁ d₁ s 2 * coneVec a₂ b₂ c₂ d₂ s 2 +
        coneVec a₁ b₁ c₁ d₁ s 3 * coneVec a₂ b₂ c₂ d₂ s 3) = -a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  have hsc : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  change -(a₁ * a₂ + 0 * 0) +
      ((b₁ * Real.cos s - c₁ * Real.sin s) * (b₂ * Real.cos s - c₂ * Real.sin s) +
        (b₁ * Real.sin s + c₁ * Real.cos s) * (b₂ * Real.sin s + c₂ * Real.cos s)) = _
  linear_combination (b₁ * b₂ + c₁ * c₂) * hsc

private lemma warpedKenmotsuMetric5_coneVec (y : Fin 5 → ℝ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s : ℝ) :
    warpedKenmotsuMetric5 y (coneVecTS y a₁ b₁ c₁ d₁ s) (coneVecTS y a₂ b₂ c₂ d₂ s) =
      d₁ * d₂ + Real.exp (-2 * y 4) * (-a₁ * a₂ + b₁ * b₂ + c₁ * c₂) := by
  rw [warpedKenmotsuMetric5_vec_apply]
  exact congrArg (d₁ * d₂ + Real.exp (-2 * y 4) * ·)
    (coneVec_horiz_pair a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s)

private lemma warpedKenmotsuLC5_coneVec_eval {σ : Π z : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) z}
    {σ0 : (Fin 5 → ℝ) → (Fin 5 → ℝ)} (hσeq : (fun z ↦ (σ z : Fin 5 → ℝ)) = σ0)
    {L : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)} {y : Fin 5 → ℝ} (hfd : HasFDerivAt σ0 L y)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ la lb lc ld s : ℝ} {v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y}
    (hv : (v : Fin 5 → ℝ) = coneVec a₁ b₁ c₁ d₁ s) (hσ : σ0 y = coneVec a₂ b₂ c₂ d₂ s)
    (hLv : (L v : Fin 5 → ℝ) = coneVec la lb lc ld s) :
    warpedKenmotsuLC5 σ y v =
      coneVecTS y (la - d₁ * a₂ - d₂ * a₁) (lb - d₁ * b₂ - d₂ * b₁) (lc - d₁ * c₂ - d₂ * c₁)
        (ld + Real.exp (-2 * y 4) * (-a₁ * a₂ + b₁ * b₂ + c₁ * c₂)) s := by
  rw [warpedKenmotsuLC5_def, warpedKenmotsuLC_apply]
  let σ1 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun z ↦ (σ z : Fin 5 → ℝ)
  have hfd' : HasFDerivAt σ1 L y := by dsimp only [σ1]; rw [hσeq]; exact hfd
  have hσy : σ1 y = coneVec a₂ b₂ c₂ d₂ s := (congrFun hσeq y).trans hσ
  let v' : Fin 5 → ℝ := v; let σy : Fin 5 → ℝ := σ1 y
  have h4 : (Fin.last (2 * 2) : Fin 5) = 4 := rfl
  have hsum : (∑ k : Fin 2, (![-1, 1] : Fin 2 → ℝ) k *
      (v' ⟨2 * k.1, by omega⟩ * σy ⟨2 * k.1, by omega⟩ +
        v' ⟨2 * k.1 + 1, by omega⟩ * σy ⟨2 * k.1 + 1, by omega⟩)) =
      -a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
    rw [Fin.sum_univ_two, show v' = coneVec a₁ b₁ c₁ d₁ s from hv,
      show σy = coneVec a₂ b₂ c₂ d₂ s from hσy]
    simpa [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] using
      coneVec_horiz_pair a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s
  change (fderiv ℝ σ1 y v' - v' (Fin.last 4) • warpedHorizProj 2 σy -
      σy (Fin.last 4) • warpedHorizProj 2 v' + (Real.exp (-2 * y (Fin.last 4)) *
        ∑ k : Fin 2, (![-1, 1] : Fin 2 → ℝ) k *
          (v' ⟨2 * k.1, by omega⟩ * σy ⟨2 * k.1, by omega⟩ +
            v' ⟨2 * k.1 + 1, by omega⟩ * σy ⟨2 * k.1 + 1, by omega⟩)) •
        Pi.single (Fin.last 4) 1 : Fin 5 → ℝ) = coneVec _ _ _ _ s
  rw [hfd'.fderiv, hLv, hsum, h4, show v' = coneVec a₁ b₁ c₁ d₁ s from hv,
    show σy = coneVec a₂ b₂ c₂ d₂ s from hσy]
  ext i; fin_cases i <;>
    simp [warpedHorizProj_apply, coneVec, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Smooth global lightlike cone immersion `(t, s, z) ↦ (e^t, 0, e^t cos s, e^t sin s, z)` from
`Fin 3 → ℝ` into `(Fin 5 → ℝ, warpedKenmotsuMetric5)`. -/
def kenmotsuConeImm : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 5 → ℝ), Fin 5 → ℝ⟯ :=
  ⟨fun x ↦ ![Real.exp (x 0), 0, Real.exp (x 0) * Real.cos (x 1),
      Real.exp (x 0) * Real.sin (x 1), x 2], ContDiff.contMDiff (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact Real.contDiff_exp.comp (pr3 0).contDiff
    · exact contDiff_const
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (Real.contDiff_cos.comp (pr3 1).contDiff)
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (Real.contDiff_sin.comp (pr3 1).contDiff)
    · exact (pr3 2).contDiff)⟩

/-- Unapplied definition of `kenmotsuConeImm`. -/
theorem kenmotsuConeImm_def :
    (kenmotsuConeImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) = fun x ↦
      ![Real.exp (x 0), 0, Real.exp (x 0) * Real.cos (x 1),
        Real.exp (x 0) * Real.sin (x 1), x 2] := by rfl

/-- Coordinate evaluation of `kenmotsuConeImm`. -/
@[simp, grind =] theorem kenmotsuConeImm_apply (x : Fin 3 → ℝ) :
    kenmotsuConeImm x =
      ![Real.exp (x 0), 0, Real.exp (x 0) * Real.cos (x 1),
        Real.exp (x 0) * Real.sin (x 1), x 2] := by rfl

private lemma kenmotsuConeImm_mfderiv_coneVec (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u =
      coneVecTS (kenmotsuConeImm x) ((u : Fin 3 → ℝ) 0 * Real.exp (x 0))
        ((u : Fin 3 → ℝ) 0 * Real.exp (x 0)) ((u : Fin 3 → ℝ) 1 * Real.exp (x 0))
        ((u : Fin 3 → ℝ) 2) (x 1) := by
  let u' : Fin 3 → ℝ := u
  let D : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![Real.exp (x 0) • pr3 0, 0,
      Real.exp (x 0) • ((-Real.sin (x 1)) • pr3 1) + Real.cos (x 1) • (Real.exp (x 0) • pr3 0),
      Real.exp (x 0) • (Real.cos (x 1) • pr3 1) + Real.sin (x 1) • (Real.exp (x 0) • pr3 0),
      pr3 2]
  have hpi : HasFDerivAt (fun y : Fin 3 → ℝ ↦ kenmotsuConeImm y)
      (ContinuousLinearMap.pi D) x := hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hasFDerivAt_exp_x0 x
    · exact hasFDerivAt_const (0 : ℝ) x
    · exact (hasFDerivAt_exp_x0 x).mul (hasFDerivAt_cos_x1 x)
    · exact (hasFDerivAt_exp_x0 x).mul (hasFDerivAt_sin_x1 x)
    · exact (pr3 2).hasFDerivAt
  rw [hpi.hasMFDerivAt.mfderiv]
  change (ContinuousLinearMap.pi D u' : Fin 5 → ℝ) = coneVec _ _ _ _ _
  ext i; fin_cases i <;>
    simp [D, pr3, coneVec, coe_pi', add_apply, smul_apply, zero_apply, proj_apply, smul_eq_mul] <;>
    ring

private def kenmotsuConeLeft (x : Fin 3 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![Real.exp (-x 0) * v 0,
        Real.exp (-x 0) * (-Real.sin (x 1) * v 2 + Real.cos (x 1) * v 3), v 4]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma kenmotsuConeImm_isImmersion :
    IsImmersion 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞ kenmotsuConeImm := by
  refine kenmotsuConeImm.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun x ↦
    Function.HasLeftInverse.injective ⟨kenmotsuConeLeft x, fun u ↦ ?_⟩
  let u' : Fin 3 → ℝ := u
  have hmf := kenmotsuConeImm_mfderiv_coneVec x u
  change kenmotsuConeLeft x (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u) = u'
  rw [hmf]; refine (fin3_eq_iff _ _).2 ?_; dsimp [kenmotsuConeLeft, coneVecTS, coneVec]
  exact ⟨by linear_combination u' 0 * exp_mul_exp_eq_one (by ring : -x 0 + x 0 = 0),
    exp_rot_left_inv (x 0) (x 1) (u' 0) (u' 1), rfl⟩

private lemma kenmotsuCone_metric_pair (x : Fin 3 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    warpedKenmotsuMetric5 (kenmotsuConeImm x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x v) =
      (u : Fin 3 → ℝ) 2 * (v : Fin 3 → ℝ) 2 +
        Real.exp (2 * x 0 - 2 * x 2) * ((u : Fin 3 → ℝ) 1 * (v : Fin 3 → ℝ) 1) := by
  rw [kenmotsuConeImm_mfderiv_coneVec, kenmotsuConeImm_mfderiv_coneVec,
    warpedKenmotsuMetric5_coneVec, kenmotsuConeImm_apply]
  have hex : Real.exp (-2 * x 2) * (Real.exp (x 0) * Real.exp (x 0)) =
      Real.exp (2 * x 0 - 2 * x 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  change (u : Fin 3 → ℝ) 2 * (v : Fin 3 → ℝ) 2 + Real.exp (-2 * x 2) *
      (-((u : Fin 3 → ℝ) 0 * Real.exp (x 0)) * ((v : Fin 3 → ℝ) 0 * Real.exp (x 0)) +
        ((u : Fin 3 → ℝ) 0 * Real.exp (x 0)) * ((v : Fin 3 → ℝ) 0 * Real.exp (x 0)) +
        ((u : Fin 3 → ℝ) 1 * Real.exp (x 0)) * ((v : Fin 3 → ℝ) 1 * Real.exp (x 0))) = _
  linear_combination ((u : Fin 3 → ℝ) 1 * (v : Fin 3 → ℝ) 1) * hex

private def kenmotsuConeNullSec (x : Fin 3 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (kenmotsuConeImm x) :=
  coneVecTS (kenmotsuConeImm x) (-(1 / 2) * Real.exp (2 * x 2 - x 0) - 2 * Real.exp (x 0))
    ((1 / 2) * Real.exp (2 * x 2 - x 0) - 2 * Real.exp (x 0)) 0 (-2) (x 1)

private lemma warpedKenmotsuMetric5_coneVec_null (x : Fin 3 → ℝ) (a b c d : ℝ) :
    warpedKenmotsuMetric5 (kenmotsuConeImm x)
        (coneVecTS (kenmotsuConeImm x) a b c d (x 1)) (kenmotsuConeNullSec x) =
      -2 * d + (1 / 2) * (a + b) * Real.exp (-x 0) + 2 * (a - b) * Real.exp (x 0 - 2 * x 2) := by
  change warpedKenmotsuMetric5 (kenmotsuConeImm x) (coneVecTS (kenmotsuConeImm x) a b c d (x 1))
      (coneVecTS (kenmotsuConeImm x) _ _ 0 (-2) (x 1)) = _
  rw [warpedKenmotsuMetric5_coneVec, kenmotsuConeImm_apply]
  have h1 : Real.exp (-2 * x 2) * Real.exp (2 * x 2 - x 0) = Real.exp (-x 0) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-2 * x 2) * Real.exp (x 0) = Real.exp (x 0 - 2 * x 2) := by
    rw [← Real.exp_add]; congr 1; ring
  change d * -2 + Real.exp (-2 * x 2) * (-a * (-(1 / 2) * Real.exp (2 * x 2 - x 0) -
      2 * Real.exp (x 0)) + b * ((1 / 2) * Real.exp (2 * x 2 - x 0) - 2 * Real.exp (x 0)) +
      c * 0) = _
  linear_combination (1 / 2 * (a + b)) * h1 + (2 * (a - b)) * h2

/-- **Verified Levi-Civita `(-1)`-Kenmotsu SAC half-lightlike submanifold**: the global `3`-D cone
`(t, s, z) ↦ (e^t, 0, e^t cos s, e^t sin s, z)` inside `(Fin 5 → ℝ, warpedKenmotsuMetric5)` with
`radSec = (1, 0, 0)`, `W = (0, e^z, 0, 0, 0)` (`ε = -1`), and tilted `N` (`a = -2`). -/
def kenmotsuConeHalfLightlike :
    HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
      𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) warpedKenmotsuMetric5 :=
  ofNullTransSec warpedKenmotsuMetric5 kenmotsuConeImm kenmotsuConeImm_isImmersion
    (fun x : Fin 3 → ℝ ↦ (![1, 0, 0] : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x))
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := Fin 3 → ℝ) (n := ∞)).2 contDiff_const)
    (fun x : Fin 3 → ℝ ↦
      (![0, Real.exp (x 2), 0, 0, 0] : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (kenmotsuConeImm x)))
    (contMDiff_pullback_vectorSpace (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> [exact contDiff_const; exact Real.contDiff_exp.comp (pr3 2).contDiff;
        exact contDiff_const; exact contDiff_const; exact contDiff_const]))
    kenmotsuConeNullSec
    (contMDiff_pullback_vectorSpace (by
      have he1 : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ Real.exp (2 * x 2 - x 0)) :=
        Real.contDiff_exp.comp ((contDiff_const.mul (pr3 2).contDiff).sub (pr3 0).contDiff)
      have he0 : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ Real.exp (x 0)) :=
        Real.contDiff_exp.comp (pr3 0).contDiff
      have hcr : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦
          (1 / 2 : ℝ) * Real.exp (2 * x 2 - x 0) - 2 * Real.exp (x 0)) :=
        ((contDiff_const (c := (1 / 2 : ℝ))).mul he1).sub ((contDiff_const (c := (2 : ℝ))).mul he0)
      refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
      · exact ((contDiff_const (c := -(1 / 2 : ℝ))).mul he1).sub
          ((contDiff_const (c := (2 : ℝ))).mul he0)
      · exact contDiff_const
      · exact (hcr.mul (Real.contDiff_cos.comp (pr3 1).contDiff)).sub
          ((contDiff_const (c := (0 : ℝ))).mul (Real.contDiff_sin.comp (pr3 1).contDiff))
      · exact (hcr.mul (Real.contDiff_sin.comp (pr3 1).contDiff)).add
          ((contDiff_const (c := (0 : ℝ))).mul (Real.contDiff_cos.comp (pr3 1).contDiff))
      · exact contDiff_const))
    (-1) (by norm_num) (by simp)
    (fun x u ↦ by
      let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![1, 0, 0]
      change warpedKenmotsuMetric5 (kenmotsuConeImm x) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        kenmotsuConeImm x e0) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u) = 0
      rw [kenmotsuCone_metric_pair]; dsimp [e0]; ring)
    (fun x u ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (kenmotsuConeImm x) := ![0, Real.exp (x 2), 0, 0, 0]
      change warpedKenmotsuMetric5 (kenmotsuConeImm x) w
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u) = 0
      rw [warpedKenmotsuMetric5_vec_apply, kenmotsuConeImm_mfderiv_coneVec]
      dsimp [w, coneVecTS, coneVec]; ring)
    (fun x ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (kenmotsuConeImm x) := ![0, Real.exp (x 2), 0, 0, 0]
      change warpedKenmotsuMetric5 (kenmotsuConeImm x) w w = -1
      rw [warpedKenmotsuMetric5_vec_apply, kenmotsuConeImm_apply]; dsimp [w]; rw [← Real.exp_add]
      linear_combination -exp_mul_exp_eq_one (by ring : -2 * x 2 + (x 2 + x 2) = 0))
    (fun x ↦ by
      let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![1, 0, 0]
      change warpedKenmotsuMetric5 (kenmotsuConeImm x) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        kenmotsuConeImm x e0) (kenmotsuConeNullSec x) = 1
      rw [kenmotsuConeImm_mfderiv_coneVec, warpedKenmotsuMetric5_coneVec_null]
      dsimp [e0]; linear_combination exp_mul_exp_eq_one (by ring : x 0 + -x 0 = 0))
    (fun x ↦ by
      change warpedKenmotsuMetric5 (kenmotsuConeImm x)
        (coneVecTS (kenmotsuConeImm x) _ _ 0 (-2) (x 1)) (kenmotsuConeNullSec x) = 0
      rw [warpedKenmotsuMetric5_coneVec_null]
      linear_combination -2 * exp_mul_exp_eq_one (by ring : x 0 + -x 0 = 0) -
        2 * exp_mul_exp_eq_one (by ring : (2 * x 2 - x 0) + (x 0 - 2 * x 2) = 0))
    (fun x ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (kenmotsuConeImm x) := ![0, Real.exp (x 2), 0, 0, 0]
      change warpedKenmotsuMetric5 (kenmotsuConeImm x) (kenmotsuConeNullSec x) w = 0
      rw [warpedKenmotsuMetric5_vec_apply]
      dsimp [kenmotsuConeNullSec, coneVecTS, coneVec, w]; ring)

/-- Immersion of `kenmotsuConeHalfLightlike`. -/
@[simp, grind =] theorem kenmotsuConeHalfLightlike_imm :
    kenmotsuConeHalfLightlike.imm = kenmotsuConeImm := ofNullTransSec_imm ..

/-- Radical section of `kenmotsuConeHalfLightlike`. -/
@[simp, grind =] theorem kenmotsuConeHalfLightlike_radSec (x : Fin 3 → ℝ) :
    kenmotsuConeHalfLightlike.radSec x = ![1, 0, 0] := congrFun (ofNullTransSec_radSec ..) x

/-- Null transversal section of `kenmotsuConeHalfLightlike`. -/
@[simp, grind =] theorem kenmotsuConeHalfLightlike_nullTransSec (x : Fin 3 → ℝ) :
    kenmotsuConeHalfLightlike.nullTransSec x =
      ![-(1 / 2) * Real.exp (2 * x 2 - x 0) - 2 * Real.exp (x 0), 0,
        ((1 / 2) * Real.exp (2 * x 2 - x 0) - 2 * Real.exp (x 0)) * Real.cos (x 1),
        ((1 / 2) * Real.exp (2 * x 2 - x 0) - 2 * Real.exp (x 0)) * Real.sin (x 1), -2] := by
  refine (nullTransSec_ofNullTransSec ..).trans ?_; change (_ : Fin 5 → ℝ) = _
  ext i; fin_cases i <;> simp [kenmotsuConeNullSec, coneVecTS, coneVec]

/-- Radical 1-form `λ` on `kenmotsuConeHalfLightlike`. -/
@[simp, grind =] theorem kenmotsuConeHalfLightlike_radForm (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    kenmotsuConeHalfLightlike.radForm x u = (u : Fin 3 → ℝ) 0 - 2 * (u : Fin 3 → ℝ) 2 := by
  let u' : Fin 3 → ℝ := u
  have hmf : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u =
      coneVecTS (kenmotsuConeImm x) (u' 0 * Real.exp (x 0)) (u' 0 * Real.exp (x 0))
        (u' 1 * Real.exp (x 0)) (u' 2) (x 1) := kenmotsuConeImm_mfderiv_coneVec x u
  change kenmotsuConeHalfLightlike.radForm x u = u' 0 - 2 * u' 2
  rw [HalfLightlikeSubmanifold.radForm_apply, kenmotsuConeHalfLightlike_imm]
  have hn : kenmotsuConeHalfLightlike.nullTransSec x = kenmotsuConeNullSec x :=
    nullTransSec_ofNullTransSec ..
  rw [hn, hmf, warpedKenmotsuMetric5.apply_comm, warpedKenmotsuMetric5_coneVec_null]
  linear_combination u' 0 * exp_mul_exp_eq_one (by ring : x 0 + -x 0 = 0)

/-- Screen projection `P` on `kenmotsuConeHalfLightlike`. -/
@[simp, grind =] theorem kenmotsuConeHalfLightlike_screenProj (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    kenmotsuConeHalfLightlike.screenProj x u =
      ![2 * (u : Fin 3 → ℝ) 2, (u : Fin 3 → ℝ) 1, (u : Fin 3 → ℝ) 2] := by
  have h := kenmotsuConeHalfLightlike.eq_screenProj_add_radForm_smul x u
  rw [kenmotsuConeHalfLightlike_radForm, kenmotsuConeHalfLightlike_radSec] at h
  let u' : Fin 3 → ℝ := u; let sp : Fin 3 → ℝ := kenmotsuConeHalfLightlike.screenProj x u
  have hsub : sp = u' - (u' 0 - 2 * u' 2) • ![1, 0, 0] := eq_sub_of_add_eq h.symm
  change sp = ![2 * u' 2, u' 1, u' 2]; rw [hsub]; ext i; fin_cases i <;> simp

/-- The ambient Reeb vector field `ξ = ∂z` is tangent to `kenmotsuConeHalfLightlike`. -/
theorem kenmotsuConeHalfLightlike_isReebTangent :
    IsReebTangent kenmotsuConeHalfLightlike warpedKenmotsuModel5 := by
  rw [isReebTangent_def]; intro x; let e2 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![0, 0, 1]
  refine ⟨e2, ?_⟩
  rw [kenmotsuConeHalfLightlike_imm, warpedKenmotsuModel5_ξ_apply, kenmotsuConeImm_mfderiv_coneVec]
  change (_ : Fin 5 → ℝ) = _; ext i; fin_cases i <;> simp [coneVecTS, coneVec, e2, Fin.ext_iff]

/-- Reeb coefficient `a(x) = η(N_x) = -2` on `kenmotsuConeHalfLightlike`. -/
@[simp, grind =] theorem kenmotsuConeHalfLightlike_reebA (x : Fin 3 → ℝ) :
    kenmotsuConeHalfLightlike.reebA warpedKenmotsuModel5 x = -2 := by
  rw [HalfLightlikeSubmanifold.reebA_apply, kenmotsuConeHalfLightlike_imm,
    kenmotsuConeHalfLightlike_nullTransSec]
  exact (warpedKenmotsuModel5_η_apply _ _).trans rfl

private def kenmotsuConeAmbRad (y : Fin 5 → ℝ) : Fin 5 → ℝ := ![y 0, 0, y 2, y 3, 0]

private lemma kenmotsuCone_pullback_radSec (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    kenmotsuConeHalfLightlike.pullbackConn warpedKenmotsuLC5
        (fun y ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeHalfLightlike.imm y
          (kenmotsuConeHalfLightlike.radSec y)) x u =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeHalfLightlike.imm x
        ![(u : Fin 3 → ℝ) 0 - (u : Fin 3 → ℝ) 2, (u : Fin 3 → ℝ) 1, 0] := by
  let u' : Fin 3 → ℝ := u; let w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![u' 0 - u' 2, u' 1, 0]
  let σ0 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := kenmotsuConeAmbRad
  let σ : Π z : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) z := σ0
  have heq : (fun y : Fin 3 → ℝ ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
      kenmotsuConeHalfLightlike.imm y (kenmotsuConeHalfLightlike.radSec y)) =
      fun y ↦ σ (kenmotsuConeHalfLightlike.imm y) := funext fun y ↦ by
    rw [kenmotsuConeHalfLightlike_imm, kenmotsuConeImm_mfderiv_coneVec,
      kenmotsuConeHalfLightlike_radSec, kenmotsuConeImm_apply]
    change (_ : Fin 5 → ℝ) = _; ext i; fin_cases i <;>
      simp [σ, σ0, kenmotsuConeAmbRad, coneVecTS, coneVec]
  let L : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := kenmotsuConeAmbRad
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [kenmotsuConeAmbRad]
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp [kenmotsuConeAmbRad] }
  have hdiff : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% σ)
      (kenmotsuConeHalfLightlike.imm x) := by
    rw [kenmotsuConeHalfLightlike_imm]
    exact TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 L.differentiableAt
  have hdu : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u : Fin 5 → ℝ) =
      coneVec (u' 0 * Real.exp (x 0)) (u' 0 * Real.exp (x 0))
        (u' 1 * Real.exp (x 0)) (u' 2) (x 1) := kenmotsuConeImm_mfderiv_coneVec x u
  have hrx : σ0 (kenmotsuConeImm x) = coneVec (Real.exp (x 0)) (Real.exp (x 0)) 0 0 (x 1) := by
    rw [kenmotsuConeImm_apply]; ext i; fin_cases i <;> simp [σ0, kenmotsuConeAmbRad, coneVec]
  have hLdu : (L (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u) : Fin 5 → ℝ) =
      coneVec (u' 0 * Real.exp (x 0)) (u' 0 * Real.exp (x 0))
        (u' 1 * Real.exp (x 0)) 0 (x 1) := by
    rw [hdu]; ext i; fin_cases i <;> simp [L, kenmotsuConeAmbRad, coneVec]
  rw [heq, kenmotsuConeHalfLightlike.pullbackConn_comp_apply warpedKenmotsuLC5
    (kenmotsuConeHalfLightlike.imm.contMDiff.mdifferentiable (by simp) x) hdiff u,
    kenmotsuConeHalfLightlike_imm,
    warpedKenmotsuLC5_coneVec_eval (σ := σ) rfl L.hasFDerivAt hdu hrx hLdu]
  change (coneVecTS (kenmotsuConeImm x) _ _ _ _ _ : Fin 5 → ℝ) =
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x w : Fin 5 → ℝ)
  rw [kenmotsuConeImm_mfderiv_coneVec]
  change (coneVec _ _ _ _ _ : Fin 5 → ℝ) = coneVec _ _ _ _ _
  ext i; fin_cases i <;> dsimp [coneVec, w] <;> ring

/-- Exact radical shape operator $A_E^*$ on `kenmotsuConeHalfLightlike` under `warpedKenmotsuLC5`:
$A_E^*(u_0, u_1, u_2) = (0, -u_1, 0)$, so $A_E^* \neq 0$ everywhere. -/
@[simp, grind =] theorem kenmotsuConeHalfLightlike_shapeEStar (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    kenmotsuConeHalfLightlike.shapeEStar warpedKenmotsuLC5 x u = ![0, -(u : Fin 3 → ℝ) 1, 0] := by
  let u' : Fin 3 → ℝ := u; let w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![u' 0 - u' 2, u' 1, 0]
  have hpb : kenmotsuConeHalfLightlike.pullbackConn warpedKenmotsuLC5
      (fun y ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeHalfLightlike.imm y
        (kenmotsuConeHalfLightlike.radSec y)) x u =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeHalfLightlike.imm x w :=
    kenmotsuCone_pullback_radSec x u
  change kenmotsuConeHalfLightlike.shapeEStar warpedKenmotsuLC5 x u = ![0, -u' 1, 0]
  rw [HalfLightlikeSubmanifold.shapeEStar_apply, HalfLightlikeSubmanifold.inducedConn_apply, hpb,
    HalfLightlikeSubmanifold.ambientTanProj_mfderiv, kenmotsuConeHalfLightlike_screenProj]
  have hfin : (-(![2 * (w : Fin 3 → ℝ) 2, (w : Fin 3 → ℝ) 1, (w : Fin 3 → ℝ) 2]) : Fin 3 → ℝ) =
      ![0, -u' 1, 0] := by ext i; fin_cases i <;> simp [w]
  exact hfin

/-- `A_E^*` is nowhere vanishing on `kenmotsuConeHalfLightlike`. -/
theorem kenmotsuConeHalfLightlike_shapeEStar_ne_zero (x : Fin 3 → ℝ) :
    kenmotsuConeHalfLightlike.shapeEStar warpedKenmotsuLC5 x ![0, 1, 0] ≠ 0 := by
  let e1 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![0, 1, 0]
  change kenmotsuConeHalfLightlike.shapeEStar warpedKenmotsuLC5 x e1 ≠ 0
  rw [kenmotsuConeHalfLightlike_shapeEStar]
  intro h0; have h1 := congrFun h0 1; change -(1 : ℝ) = 0 at h1; norm_num at h1

private lemma kenmotsuConeHalfLightlike_secondFFB (x : Fin 3 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    kenmotsuConeHalfLightlike.secondFFB warpedKenmotsuLC5 x u v =
      -Real.exp (2 * x 0 - 2 * x 2) * (u : Fin 3 → ℝ) 1 * (v : Fin 3 → ℝ) 1 := by
  rw [← kenmotsuConeHalfLightlike.inducedMetric_shapeEStar_of_isMetricCompatible
      isLeviCivitaConnection_warpedKenmotsuLC5.isMetricCompatible x u v,
    HalfLightlikeSubmanifold.inducedMetric_apply, kenmotsuConeHalfLightlike_imm]
  let s : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![0, -(u : Fin 3 → ℝ) 1, 0]
  have hs : kenmotsuConeHalfLightlike.shapeEStar warpedKenmotsuLC5 x u = s :=
    kenmotsuConeHalfLightlike_shapeEStar x u
  rw [hs, kenmotsuCone_metric_pair]; dsimp [s]; ring

/-- **Verified Levi-Civita `(-1)`-Kenmotsu SAC half-lightlike submanifold**:
`kenmotsuConeHalfLightlike` is screen almost conformal in
`(warpedKenmotsuModel5, warpedKenmotsuLC5)` with positive conformal factor
`φ(t, s, z) = (1 / 2) * Real.exp (2 * z - 2 * t)`. -/
theorem kenmotsuConeHalfLightlike_isSAC :
    IsScreenAlmostConformal kenmotsuConeHalfLightlike warpedKenmotsuModel5 warpedKenmotsuLC5
      (fun x : Fin 3 → ℝ ↦ (1 / 2) * Real.exp (2 * x 2 - 2 * x 0)) where
  reebTangent := kenmotsuConeHalfLightlike_isReebTangent
  contMDiff_phi := (contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_const.mul (pr3 2).contDiff).sub (contDiff_const.mul (pr3 0).contDiff)))).contMDiff
  phi_ne_zero x := mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
  secondFFC_eq x u v := by
    let u' : Fin 3 → ℝ := u; let v' : Fin 3 → ℝ := v
    let Y : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := fun _ ↦ ![2 * v' 2, v' 1, v' 2]
    let L : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ ![2 * v' 2 * y 0, 0,
          2 * v' 2 * y 2 - v' 1 * y 3, 2 * v' 2 * y 3 + v' 1 * y 2, 0]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }
    let σ0 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun y ↦ L y + ![0, 0, 0, 0, v' 2]
    let σ : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := σ0
    have hY_md : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent (T% Y) x :=
      ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := Fin 3 → ℝ) (n := ∞)).2
        contDiff_const).mdifferentiable (by simp) x
    have hσ_fd : HasFDerivAt σ0 L (kenmotsuConeImm x) := L.hasFDerivAt.add_const _
    have hσ_md : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% σ)
        (kenmotsuConeHalfLightlike.imm x) := by
      rw [kenmotsuConeHalfLightlike_imm]
      exact TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hσ_fd.differentiableAt
    have hproj_pt : ∀ y, kenmotsuConeHalfLightlike.screenProj y (Y y) = Y y := fun y ↦ by
      rw [kenmotsuConeHalfLightlike_screenProj]; change (_ : Fin 3 → ℝ) = _
      ext i; fin_cases i <;> simp [Y]
    have hpull_eq : (fun y ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        kenmotsuConeHalfLightlike.imm y (kenmotsuConeHalfLightlike.screenProj y (Y y))) =
        fun y ↦ σ (kenmotsuConeHalfLightlike.imm y) := funext fun y ↦ by
      rw [hproj_pt y, kenmotsuConeHalfLightlike_imm, kenmotsuConeImm_mfderiv_coneVec,
        kenmotsuConeImm_apply]
      change (_ : Fin 5 → ℝ) = _; ext i; fin_cases i <;> simp [σ, σ0, L, coneVecTS, coneVec, Y] <;>
        ring
    have hdu : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u : Fin 5 → ℝ) =
        coneVec (u' 0 * Real.exp (x 0)) (u' 0 * Real.exp (x 0))
          (u' 1 * Real.exp (x 0)) (u' 2) (x 1) := kenmotsuConeImm_mfderiv_coneVec x u
    have hsx : σ0 (kenmotsuConeImm x) =
        coneVec (2 * v' 2 * Real.exp (x 0)) (2 * v' 2 * Real.exp (x 0))
          (v' 1 * Real.exp (x 0)) (v' 2) (x 1) := by
      rw [show σ0 (kenmotsuConeImm x) = L (kenmotsuConeImm x) + ![0, 0, 0, 0, v' 2] from rfl,
        kenmotsuConeImm_apply]
      ext i; fin_cases i <;> simp [L, coneVec] <;> ring
    have hLdu : (L (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x u) : Fin 5 → ℝ) =
        coneVec (2 * v' 2 * (u' 0 * Real.exp (x 0)))
          (2 * v' 2 * (u' 0 * Real.exp (x 0)) - v' 1 * (u' 1 * Real.exp (x 0)))
          (2 * v' 2 * (u' 1 * Real.exp (x 0)) + v' 1 * (u' 0 * Real.exp (x 0))) 0 (x 1) := by
      rw [hdu]; ext i; fin_cases i <;> simp [L, coneVec] <;> ring
    have hC := kenmotsuConeHalfLightlike.screenSecondFFC_apply_of_mdiffAt warpedKenmotsuLC5 hY_md u
    have hn : kenmotsuConeHalfLightlike.nullTransSec x = kenmotsuConeNullSec x :=
      nullTransSec_ofNullTransSec ..
    have hη : warpedKenmotsuModel5.η (kenmotsuConeImm x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) kenmotsuConeImm x (Y x)) = v' 2 :=
      (warpedKenmotsuModel5_η_apply _ _).trans (by rw [kenmotsuConeImm_mfderiv_coneVec]; rfl)
    rw [kenmotsuConeHalfLightlike_screenProj x v]
    change kenmotsuConeHalfLightlike.screenSecondFFC warpedKenmotsuLC5 x u (Y x) = _
    rw [hC, kenmotsuConeHalfLightlike.inducedConn_apply, hpull_eq,
      kenmotsuConeHalfLightlike.pullbackConn_comp_apply warpedKenmotsuLC5
        (kenmotsuConeHalfLightlike.imm.contMDiff.mdifferentiable (by simp) x) hσ_md u,
      kenmotsuConeHalfLightlike.radForm_ambientTanProj, kenmotsuConeHalfLightlike_secondFFB,
      kenmotsuConeHalfLightlike_radForm, kenmotsuConeHalfLightlike_imm, hη, hn,
      warpedKenmotsuLC5_coneVec_eval (σ := σ) rfl hσ_fd hdu hsx hLdu,
      warpedKenmotsuMetric5_coneVec_null, kenmotsuConeImm_apply]
    have h4 : (![Real.exp (x 0), 0, Real.exp (x 0) * Real.cos (x 1),
        Real.exp (x 0) * Real.sin (x 1), x 2] : Fin 5 → ℝ) 4 = x 2 := rfl
    have hex1 := exp_mul_exp_eq_one (by ring : x 0 + -x 0 = 0)
    have hex3 : Real.exp (x 0) * Real.exp (x 0 - 2 * x 2) =
        Real.exp (-2 * x 2) * (Real.exp (x 0) * Real.exp (x 0)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hex4 := exp_mul_exp_eq_one (by ring : (2 * x 2 - 2 * x 0) + (2 * x 0 - 2 * x 2) = 0)
    change _ = 1 / 2 * Real.exp (2 * x 2 - 2 * x 0) *
        (-Real.exp (2 * x 0 - 2 * x 2) * u' 1 * v' 1) + (u' 0 - 2 * u' 2) * v' 2
    rw [h4]
    linear_combination (u' 0 * v' 2 - 2 * u' 2 * v' 2 - 1 / 2 * u' 1 * v' 1) * hex1 +
      (2 * u' 1 * v' 1) * hex3 + (1 / 2 * u' 1 * v' 1) * hex4

/-- **Summary witness theorem for Example 2.1**: `(Fin 5 → ℝ, warpedKenmotsuModel5,
warpedKenmotsuLC5)` is a Levi-Civita indefinite `(-1)`-Kenmotsu manifold admitting the global
half-lightlike submanifold `kenmotsuConeHalfLightlike`, which is SAC with positive conformal factor
`φ(t, s, z) = (1 / 2) * exp (2 * z - 2 * t)` and nowhere-vanishing `A_E^*`. -/
theorem kenmotsuConeHalfLightlike_witness :
    warpedKenmotsuMetric5.IsLeviCivitaConnection warpedKenmotsuLC5 ∧
      warpedKenmotsuModel5.IsBetaKenmotsu warpedKenmotsuLC5 (-1) ∧
      IsScreenAlmostConformal kenmotsuConeHalfLightlike warpedKenmotsuModel5 warpedKenmotsuLC5
        (fun x : Fin 3 → ℝ ↦ (1 / 2) * Real.exp (2 * x 2 - 2 * x 0)) ∧
      (∀ x : Fin 3 → ℝ, (1 / 2) * Real.exp (2 * x 2 - 2 * x 0) ≠ 0) ∧
      (∀ x : Fin 3 → ℝ, kenmotsuConeHalfLightlike.shapeEStar warpedKenmotsuLC5 x ![0, 1, 0] ≠ 0) :=
  ⟨isLeviCivitaConnection_warpedKenmotsuLC5, isBetaKenmotsu_warpedKenmotsuModel5,
    kenmotsuConeHalfLightlike_isSAC, fun x ↦ kenmotsuConeHalfLightlike_isSAC.phi_ne_zero x,
    kenmotsuConeHalfLightlike_shapeEStar_ne_zero⟩

end KenmotsuConeWitness

/-! ### 2. Example 4.3 SSNM Discrepancy and `a = 0, φ = -1/4` SSNM Screen-Homothetic Witness -/

section Example43Discrepancy

/-- **Flat SSNM parallelness of constant horizontal vectors**: for any `m : ℕ`, causal horizontal
signs `ε`, semi-symmetric non-metric connection `cov` on `(Fin (2 * m + 1) → ℝ,
flatAlmostContact ε hε)`, and constant vector field `N₀` with `N₀ (Fin.last (2 * m)) = 0`, we have
`cov (fun _ ↦ N₀) x u = 0` for every `x` and `u`. -/
theorem ex43_ssnm_const_eq_zero {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (cov : CovariantDerivative 𝓘(ℝ, Fin (2 * m + 1) → ℝ) (Fin (2 * m + 1) → ℝ)
      (fun y : Fin (2 * m + 1) → ℝ ↦ TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y))
    (hSSNM : (flatAlmostContact ε hε).IsSemiSymmetricNonMetricConn cov)
    (N₀ : Fin (2 * m + 1) → ℝ) (hη : N₀ (Fin.last (2 * m)) = 0)
    (x : Fin (2 * m + 1) → ℝ) (u : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    cov (fun y : Fin (2 * m + 1) → ℝ ↦ (N₀ : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y)) x u =
      0 := by
  let σ0 : (Fin (2 * m + 1) → ℝ) → (Fin (2 * m + 1) → ℝ) := fun _ ↦ N₀
  let σ : Π y : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y := σ0
  have hconst : MDifferentiableAt 𝓘(ℝ, Fin (2 * m + 1) → ℝ)
      𝓘(ℝ, Fin (2 * m + 1) → ℝ).tangent (T% σ) x :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (x := x)).2
      (differentiableAt_const N₀)
  change cov σ x u = 0
  rw [eq_semiSymmetricNonMetricConn_of_isSemiSymmetricNonMetricConn
      (isLeviCivitaConnection_flatAlmostContactLC ε hε) hSSNM hconst u,
    semiSymmetricNonMetricConn_flatAlmostContact_apply, flatAlmostContactLC_apply]
  let u' : Fin (2 * m + 1) → ℝ := u
  have h0 : (fderiv ℝ σ0 x u' + (σ0 x) (Fin.last (2 * m)) • u' : Fin (2 * m + 1) → ℝ) = 0 := by
    rw [show (σ0 x) (Fin.last (2 * m)) = 0 from hη, zero_smul, add_zero, fderiv_const_apply,
      zero_apply]
  exact h0

/-- **Example 4.3 SSNM discrepancy (`main.tex:377`)**: in `flatAlmostContact ![-1, 1, 1, 1]`, for
the constant transversal field `N₀ = -(1/4)(∂x₁ - ∂x₂ - ∂x₇ - ∂x₈)` and `Z₁(x) = e^{x₁} ∂x₃`, any
SSNM connection satisfies `cov (fun _ ↦ N₀) x (Z₁ x) = 0 ≠ (1 / 4 : ℝ) • Z₁ x` everywhere. -/
theorem ex43_ssnm_constN_ne_quarter
    (cov : CovariantDerivative 𝓘(ℝ, Fin 9 → ℝ) (Fin 9 → ℝ)
      (fun y : Fin 9 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y))
    (hSSNM : (flatAlmostContact (![-1, 1, 1, 1] : Fin 4 → ℝ)
      ex21CausalSign).IsSemiSymmetricNonMetricConn cov) (x : Fin 9 → ℝ) :
    let N₀ : Fin 9 → ℝ := ![-(1 / 4), 1 / 4, 0, 0, 0, 0, 1 / 4, 1 / 4, 0]
    let Z₁ : Π y : Fin 9 → ℝ, TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y :=
      fun y ↦ Real.exp (y 0) • (Pi.single 2 1 : Fin 9 → ℝ)
    cov (fun y : Fin 9 → ℝ ↦ (N₀ : TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y)) x (Z₁ x) = 0 ∧
      cov (fun y : Fin 9 → ℝ ↦ (N₀ : TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y)) x (Z₁ x) ≠
        (1 / 4 : ℝ) • Z₁ x := by
  dsimp only; let N₀ : Fin 9 → ℝ := ![-(1 / 4), 1 / 4, 0, 0, 0, 0, 1 / 4, 1 / 4, 0]
  let Z₁ : Π y : Fin 9 → ℝ, TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y :=
    fun y ↦ Real.exp (y 0) • (Pi.single 2 1 : Fin 9 → ℝ)
  have h0 := ex43_ssnm_const_eq_zero (![-1, 1, 1, 1] : Fin 4 → ℝ) ex21CausalSign cov hSSNM N₀ rfl x
    (Z₁ x)
  refine ⟨h0, ?_⟩; rw [h0]; intro heq; have h2 := congrFun heq 2
  change (0 : ℝ) = (1 / 4 : ℝ) * (Real.exp (x 0) * (Pi.single 2 (1 : ℝ) : Fin 9 → ℝ) 2) at h2
  rw [Pi.single_eq_same, mul_one] at h2; have hex : 0 < Real.exp (x 0) := Real.exp_pos (x 0)
  linarith

/-- **Example 4.3 `shapeN = 0` obstruction**: for any half-lightlike submanifold `H` in flat
pseudo-Euclidean space `(Fin (2 * m + 1) → ℝ, flatAlmostContact ε hε)` whose `nullTransSec` is
constant with `η(N) = 0`, we have `H.shapeN cov x u = 0` identically under any SSNM connection. -/
theorem ex43_shapeN_eq_zero_of_const_nullTransSec {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold I ∞ M]
    (H : HalfLightlikeSubmanifold I M 𝓘(ℝ, Fin (2 * m + 1) → ℝ) (Fin (2 * m + 1) → ℝ)
      (flatAlmostContactMetric ε hε))
    (cov : CovariantDerivative 𝓘(ℝ, Fin (2 * m + 1) → ℝ) (Fin (2 * m + 1) → ℝ)
      (fun y : Fin (2 * m + 1) → ℝ ↦ TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y))
    (hSSNM : (flatAlmostContact ε hε).IsSemiSymmetricNonMetricConn cov)
    (N₀ : Fin (2 * m + 1) → ℝ) (hN : ∀ y : M, H.nullTransSec y = N₀)
    (hη : N₀ (Fin.last (2 * m)) = 0) (x : M) (u : TangentSpace I x) :
    H.shapeN cov x u = 0 := by
  let σ : Π y : Fin (2 * m + 1) → ℝ, TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) y := fun _ ↦ N₀
  have hconst : MDifferentiableAt 𝓘(ℝ, Fin (2 * m + 1) → ℝ)
      𝓘(ℝ, Fin (2 * m + 1) → ℝ).tangent (T% σ) (H.imm x) :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (x := H.imm x)).2
      (differentiableAt_const N₀)
  rw [H.shapeN_apply, funext hN,
    H.pullbackConn_comp_apply cov (H.imm.contMDiff.mdifferentiable (by simp) x) hconst u,
    ex43_ssnm_const_eq_zero ε hε cov hSSNM N₀ hη, map_zero, neg_zero]

end Example43Discrepancy

section SSNMHelixWitness

private def helixVec (b c a d s : ℝ) : Fin 5 → ℝ :=
  ![b * Real.cos s - c * Real.sin s, b * Real.sin s + c * Real.cos s, a, 0, d]

private def helixVecTS (y : Fin 5 → ℝ) (b c a d s : ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y :=
  helixVec b c a d s

private lemma flatCosymplecticMetric5_helixVec (y : Fin 5 → ℝ) (b₁ c₁ a₁ d₁ b₂ c₂ a₂ d₂ s : ℝ) :
    flatCosymplecticMetric5 y (helixVecTS y b₁ c₁ a₁ d₁ s) (helixVecTS y b₂ c₂ a₂ d₂ s) =
      a₁ * a₂ - (b₁ * b₂ + c₁ * c₂) + d₁ * d₂ := by
  rw [flatCosymplecticMetric5_vec_apply]
  have hsc : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  change -(b₁ * Real.cos s - c₁ * Real.sin s) * (b₂ * Real.cos s - c₂ * Real.sin s) -
      (b₁ * Real.sin s + c₁ * Real.cos s) * (b₂ * Real.sin s + c₂ * Real.cos s) +
      a₁ * a₂ + 0 * 0 + d₁ * d₂ = _
  linear_combination -(b₁ * b₂ + c₁ * c₂) * hsc

/-- Smooth global half-lightlike helix-cone immersion
`(t, s, z) ↦ (e^t cos s, e^t sin s, e^t, 0, z)` into `(Fin 5 → ℝ, flatCosymplecticMetric5)`. -/
def ssnmHelixImm : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 5 → ℝ), Fin 5 → ℝ⟯ :=
  ⟨fun x ↦ ![Real.exp (x 0) * Real.cos (x 1), Real.exp (x 0) * Real.sin (x 1),
      Real.exp (x 0), 0, x 2], ContDiff.contMDiff (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (Real.contDiff_cos.comp (pr3 1).contDiff)
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (Real.contDiff_sin.comp (pr3 1).contDiff)
    · exact Real.contDiff_exp.comp (pr3 0).contDiff
    · exact contDiff_const
    · exact (pr3 2).contDiff)⟩

/-- Unapplied definition of `ssnmHelixImm`. -/
theorem ssnmHelixImm_def :
    (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) = fun x ↦
      ![Real.exp (x 0) * Real.cos (x 1), Real.exp (x 0) * Real.sin (x 1),
        Real.exp (x 0), 0, x 2] := by rfl

/-- Coordinate evaluation of `ssnmHelixImm`. -/
@[simp, grind =] theorem ssnmHelixImm_apply (x : Fin 3 → ℝ) :
    ssnmHelixImm x =
      ![Real.exp (x 0) * Real.cos (x 1), Real.exp (x 0) * Real.sin (x 1),
        Real.exp (x 0), 0, x 2] := by rfl

private lemma ssnmHelixImm_mfderiv_helixVec (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x u =
      helixVecTS (ssnmHelixImm x) ((u : Fin 3 → ℝ) 0 * Real.exp (x 0))
        ((u : Fin 3 → ℝ) 1 * Real.exp (x 0)) ((u : Fin 3 → ℝ) 0 * Real.exp (x 0))
        ((u : Fin 3 → ℝ) 2) (x 1) := by
  let u' : Fin 3 → ℝ := u
  let D : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![Real.exp (x 0) • ((-Real.sin (x 1)) • pr3 1) + Real.cos (x 1) • (Real.exp (x 0) • pr3 0),
      Real.exp (x 0) • (Real.cos (x 1) • pr3 1) + Real.sin (x 1) • (Real.exp (x 0) • pr3 0),
      Real.exp (x 0) • pr3 0, 0, pr3 2]
  have hpi : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ssnmHelixImm y) (ContinuousLinearMap.pi D) x :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hasFDerivAt_exp_x0 x).mul (hasFDerivAt_cos_x1 x)
      · exact (hasFDerivAt_exp_x0 x).mul (hasFDerivAt_sin_x1 x)
      · exact hasFDerivAt_exp_x0 x
      · exact hasFDerivAt_const (0 : ℝ) x
      · exact (pr3 2).hasFDerivAt
  rw [hpi.hasMFDerivAt.mfderiv]
  change (ContinuousLinearMap.pi D u' : Fin 5 → ℝ) = helixVec _ _ _ _ _
  ext i; fin_cases i <;>
    simp [D, pr3, helixVec, coe_pi', add_apply, smul_apply, zero_apply, proj_apply, smul_eq_mul] <;>
    ring

private def ssnmHelixLeft (x : Fin 3 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![Real.exp (-x 0) * v 2,
        Real.exp (-x 0) * (-Real.sin (x 1) * v 0 + Real.cos (x 1) * v 1), v 4]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma ssnmHelixImm_isImmersion :
    IsImmersion 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞ ssnmHelixImm := by
  refine ssnmHelixImm.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun x ↦
    Function.HasLeftInverse.injective ⟨ssnmHelixLeft x, fun u ↦ ?_⟩
  let u' : Fin 3 → ℝ := u
  have hmf := ssnmHelixImm_mfderiv_helixVec x u
  change ssnmHelixLeft x (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x u) = u'
  rw [hmf]; refine (fin3_eq_iff _ _).2 ?_; dsimp [ssnmHelixLeft, helixVecTS, helixVec]
  exact ⟨by linear_combination u' 0 * exp_mul_exp_eq_one (by ring : -x 0 + x 0 = 0),
    exp_rot_left_inv (x 0) (x 1) (u' 0) (u' 1), rfl⟩

private lemma ssnmHelix_metric_pair (x : Fin 3 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    flatCosymplecticMetric5 (ssnmHelixImm x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x u)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x v) =
      (u : Fin 3 → ℝ) 2 * (v : Fin 3 → ℝ) 2 -
        (Real.exp (x 0) * Real.exp (x 0)) * ((u : Fin 3 → ℝ) 1 * (v : Fin 3 → ℝ) 1) := by
  rw [ssnmHelixImm_mfderiv_helixVec, ssnmHelixImm_mfderiv_helixVec,
    flatCosymplecticMetric5_helixVec]
  ring

private def ssnmHelixNullSec (x : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixImm x) :=
  helixVecTS (ssnmHelixImm x) (-(1 / (2 * Real.sqrt 2))) 0 (1 / (2 * Real.sqrt 2)) 0 (x 1)

/-- **Verified `a = 0, φ = -1/4` SSNM screen-homothetic half-lightlike witness**:
`(t, s, z) ↦ (e^t cos s, e^t sin s, e^t, 0, z)` inside `(Fin 5 → ℝ, flatCosymplecticMetric5)` with
`radSec = (√2 e^{-t}, 0, 0)`, `W = (0, 0, 0, 1, 0)` (`ε = 1`), and horizontal `N` (`a = 0`). -/
def ssnmHelixHalfLightlike :
    HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
      𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) flatCosymplecticMetric5 :=
  ofNullTransSec flatCosymplecticMetric5 ssnmHelixImm ssnmHelixImm_isImmersion
    (fun x : Fin 3 → ℝ ↦
      (![Real.sqrt 2 * Real.exp (-x 0), 0, 0] : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x))
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := Fin 3 → ℝ) (n := ∞)).2 (contDiff_pi.mpr
      fun i ↦ by
        fin_cases i <;> [exact contDiff_const.mul (Real.contDiff_exp.comp (pr3 0).contDiff.neg);
          exact contDiff_const; exact contDiff_const]))
    (fun x : Fin 3 → ℝ ↦ (![0, 0, 0, 1, 0] : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixImm x)))
    (contMDiff_pullback_vectorSpace contDiff_const)
    ssnmHelixNullSec
    (contMDiff_pullback_vectorSpace (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact ((contDiff_const (c := -(1 / (2 * Real.sqrt 2)))).mul
          (Real.contDiff_cos.comp (pr3 1).contDiff)).sub
          ((contDiff_const (c := (0 : ℝ))).mul (Real.contDiff_sin.comp (pr3 1).contDiff))
      · exact ((contDiff_const (c := -(1 / (2 * Real.sqrt 2)))).mul
          (Real.contDiff_sin.comp (pr3 1).contDiff)).add
          ((contDiff_const (c := (0 : ℝ))).mul (Real.contDiff_cos.comp (pr3 1).contDiff))
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const))
    1 (by norm_num) (by simp)
    (fun x u ↦ by
      let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![Real.sqrt 2 * Real.exp (-x 0), 0, 0]
      change flatCosymplecticMetric5 (ssnmHelixImm x) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        ssnmHelixImm x e0) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x u) = 0
      rw [ssnmHelix_metric_pair]; dsimp [e0]; ring)
    (fun x u ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixImm x) := ![0, 0, 0, 1, 0]
      change flatCosymplecticMetric5 (ssnmHelixImm x) w
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x u) = 0
      rw [flatCosymplecticMetric5_vec_apply, ssnmHelixImm_mfderiv_helixVec]
      dsimp [w, helixVecTS, helixVec]; ring)
    (fun x ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixImm x) := ![0, 0, 0, 1, 0]
      change flatCosymplecticMetric5 (ssnmHelixImm x) w w = 1
      rw [flatCosymplecticMetric5_vec_apply]; dsimp [w]; norm_num)
    (fun x ↦ by
      let e0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![Real.sqrt 2 * Real.exp (-x 0), 0, 0]
      change flatCosymplecticMetric5 (ssnmHelixImm x) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        ssnmHelixImm x e0) (ssnmHelixNullSec x) = 1
      rw [ssnmHelixImm_mfderiv_helixVec]
      change flatCosymplecticMetric5 (ssnmHelixImm x) _
        (helixVecTS (ssnmHelixImm x) _ 0 _ 0 (x 1)) = 1
      rw [flatCosymplecticMetric5_helixVec]
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      have hsq : Real.sqrt 2 * (1 / (2 * Real.sqrt 2)) = 1 / 2 := by field_simp
      have hex := exp_mul_exp_eq_one (by ring : -x 0 + x 0 = 0)
      dsimp [e0]; linear_combination 2 * (Real.exp (-x 0) * Real.exp (x 0)) * hsq + hex)
    (fun x ↦ by
      change flatCosymplecticMetric5 (ssnmHelixImm x)
        (helixVecTS (ssnmHelixImm x) _ 0 _ 0 (x 1))
        (helixVecTS (ssnmHelixImm x) _ 0 _ 0 (x 1)) = 0
      rw [flatCosymplecticMetric5_helixVec]; ring)
    (fun x ↦ by
      let w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixImm x) := ![0, 0, 0, 1, 0]
      change flatCosymplecticMetric5 (ssnmHelixImm x) (ssnmHelixNullSec x) w = 0
      rw [flatCosymplecticMetric5_vec_apply]
      dsimp [ssnmHelixNullSec, helixVecTS, helixVec, w]; ring)

/-- Immersion of `ssnmHelixHalfLightlike`. -/
@[simp, grind =] theorem ssnmHelixHalfLightlike_imm :
    ssnmHelixHalfLightlike.imm = ssnmHelixImm := ofNullTransSec_imm ..

/-- Radical section of `ssnmHelixHalfLightlike`. -/
@[simp, grind =] theorem ssnmHelixHalfLightlike_radSec (x : Fin 3 → ℝ) :
    ssnmHelixHalfLightlike.radSec x = ![Real.sqrt 2 * Real.exp (-x 0), 0, 0] :=
  congrFun (ofNullTransSec_radSec ..) x

/-- Null transversal section of `ssnmHelixHalfLightlike`. -/
@[simp, grind =] theorem ssnmHelixHalfLightlike_nullTransSec (x : Fin 3 → ℝ) :
    ssnmHelixHalfLightlike.nullTransSec x =
      ![-(1 / (2 * Real.sqrt 2)) * Real.cos (x 1), -(1 / (2 * Real.sqrt 2)) * Real.sin (x 1),
        1 / (2 * Real.sqrt 2), 0, 0] := by
  refine (nullTransSec_ofNullTransSec ..).trans ?_; change (_ : Fin 5 → ℝ) = _
  ext i; fin_cases i <;> simp [ssnmHelixNullSec, helixVecTS, helixVec]

/-- Radical 1-form `λ` on `ssnmHelixHalfLightlike`. -/
@[simp, grind =] theorem ssnmHelixHalfLightlike_radForm (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    ssnmHelixHalfLightlike.radForm x u =
      (1 / Real.sqrt 2) * Real.exp (x 0) * (u : Fin 3 → ℝ) 0 := by
  let u' : Fin 3 → ℝ := u
  have hmf := ssnmHelixImm_mfderiv_helixVec x u
  change ssnmHelixHalfLightlike.radForm x u = (1 / Real.sqrt 2) * Real.exp (x 0) * u' 0
  rw [HalfLightlikeSubmanifold.radForm_apply, ssnmHelixHalfLightlike_imm]
  have hn : ssnmHelixHalfLightlike.nullTransSec x =
      helixVecTS (ssnmHelixImm x) (-(1 / (2 * Real.sqrt 2))) 0 (1 / (2 * Real.sqrt 2)) 0 (x 1) :=
    nullTransSec_ofNullTransSec ..
  rw [hn, hmf, flatCosymplecticMetric5_helixVec]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hid : 1 / (2 * Real.sqrt 2) + 1 / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 := by field_simp; ring
  linear_combination (Real.exp (x 0) * u' 0) * hid

/-- Screen projection `P` on `ssnmHelixHalfLightlike`. -/
@[simp, grind =] theorem ssnmHelixHalfLightlike_screenProj (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    ssnmHelixHalfLightlike.screenProj x u = ![0, (u : Fin 3 → ℝ) 1, (u : Fin 3 → ℝ) 2] := by
  have h := ssnmHelixHalfLightlike.eq_screenProj_add_radForm_smul x u
  rw [ssnmHelixHalfLightlike_radForm, ssnmHelixHalfLightlike_radSec] at h
  let u' : Fin 3 → ℝ := u; let sp : Fin 3 → ℝ := ssnmHelixHalfLightlike.screenProj x u
  have hsub : sp = u' - ((1 / Real.sqrt 2) * Real.exp (x 0) * u' 0) •
      ![Real.sqrt 2 * Real.exp (-x 0), 0, 0] := eq_sub_of_add_eq h.symm
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hcancel : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := one_div_mul_cancel hs
  have hex := exp_mul_exp_eq_one (by ring : x 0 + -x 0 = 0)
  change sp = ![0, u' 1, u' 2]; rw [hsub]; ext i; fin_cases i
  · simp only [Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc u' 0 - 1 / Real.sqrt 2 * Real.exp (x 0) * u' 0 * (Real.sqrt 2 * Real.exp (-x 0))
        = u' 0 - (1 / Real.sqrt 2 * Real.sqrt 2) * (Real.exp (x 0) * Real.exp (-x 0)) * u' 0 := by
            ring
      _ = 0 := by rw [hcancel, hex, one_mul, one_mul, sub_self]
  · simp
  · simp

/-- The ambient Reeb vector field `ξ = ∂z` is tangent to `ssnmHelixHalfLightlike`. -/
theorem ssnmHelixHalfLightlike_isReebTangent :
    IsReebTangent ssnmHelixHalfLightlike flatCosymplecticModel5 := by
  rw [isReebTangent_def]; intro x; let e2 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![0, 0, 1]
  refine ⟨e2, ?_⟩
  rw [ssnmHelixHalfLightlike_imm, flatCosymplecticModel5_ξ_apply, ssnmHelixImm_mfderiv_helixVec]
  change (_ : Fin 5 → ℝ) = _; ext i; fin_cases i <;> simp [helixVecTS, helixVec, e2, Fin.ext_iff]

/-- Reeb coefficient `a(x) = η(N_x) = 0` on `ssnmHelixHalfLightlike`. -/
@[simp, grind =] theorem ssnmHelixHalfLightlike_reebA (x : Fin 3 → ℝ) :
    ssnmHelixHalfLightlike.reebA flatCosymplecticModel5 x = 0 := by
  rw [HalfLightlikeSubmanifold.reebA_apply, ssnmHelixHalfLightlike_imm,
    ssnmHelixHalfLightlike_nullTransSec]
  exact (flatCosymplecticModel5_η_apply _ _).trans rfl

private def helixScaleField (α γ : ℝ) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![α * y 0 / y 2, α * y 1 / y 2, γ, 0, 0]

private lemma ssnmHelix_pullback_helixScaleField (α γ : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    ssnmHelixHalfLightlike.pullbackConn
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
        (fun y ↦ (helixScaleField α γ (ssnmHelixHalfLightlike.imm y) :
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixHalfLightlike.imm y))) x u =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm x
        ![0, α * Real.exp (-x 0) * (u : Fin 3 → ℝ) 1, 0] := by
  let u' : Fin 3 → ℝ := u; let σ0 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := helixScaleField α γ
  let σ : Π z : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) z := σ0
  have hdiff_raw : DifferentiableAt ℝ σ0 (ssnmHelixImm x) := by
    have hy2 : ssnmHelixImm x 2 ≠ 0 := by rw [ssnmHelixImm_apply]; exact Real.exp_ne_zero _
    have hp (k : Fin 5) : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y k) (ssnmHelixImm x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).differentiableAt
    refine differentiableAt_pi.mpr fun i ↦ ?_; fin_cases i <;> first
      | exact diffAt_div5 ((hp _).const_mul _) (hp 2) hy2 | exact differentiableAt_const _
  have hdiff : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% σ)
      (ssnmHelixHalfLightlike.imm x) := by
    rw [ssnmHelixHalfLightlike_imm]
    exact TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hdiff_raw
  change ssnmHelixHalfLightlike.pullbackConn
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
    (fun y ↦ σ (ssnmHelixHalfLightlike.imm y)) x u = _
  rw [ssnmHelixHalfLightlike.pullbackConn_comp_apply
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
    (ssnmHelixHalfLightlike.imm.contMDiff.mdifferentiable (by simp) x) hdiff u,
    flatCosymplecticModel5.semiSymmetricNonMetricConn_apply, flatCosymplecticLC5_def,
    flatAlmostContactLC_apply, flatCosymplecticModel5_η_apply, ssnmHelixHalfLightlike_imm]
  have hfn : σ0 ∘ (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) =
      fun y : Fin 3 → ℝ ↦ ![α * Real.cos (y 1), α * Real.sin (y 1), γ, 0, 0] := by
    funext y; have he0 : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
    ext i; fin_cases i <;> simp [σ0, helixScaleField, ssnmHelixImm_apply] <;> field_simp
  have hpi : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦ ![α * Real.cos (y 1), α * Real.sin (y 1), γ, 0, 0])
      (ContinuousLinearMap.pi
        ![α • ((-Real.sin (x 1)) • pr3 1), α • (Real.cos (x 1) • pr3 1), 0, 0, 0]) x :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact (hasFDerivAt_cos_x1 x).const_mul α;
        exact (hasFDerivAt_sin_x1 x).const_mul α; exact hasFDerivAt_const γ x;
        exact hasFDerivAt_const (0 : ℝ) x; exact hasFDerivAt_const (0 : ℝ) x]
  have hc := hdiff_raw.hasFDerivAt.comp x
    (ssnmHelixImm.contMDiff.mdifferentiable (by simp) x).differentiableAt.hasFDerivAt
  rw [hfn] at hc
  have hcomp : fderiv ℝ σ0 (ssnmHelixImm x)
      (fderiv ℝ (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) x u') =
      ![-α * u' 1 * Real.sin (x 1), α * u' 1 * Real.cos (x 1), 0, 0, 0] := by
    have h1 : (fderiv ℝ σ0 (ssnmHelixImm x) ∘SL
        fderiv ℝ (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) x) u' =
        (ContinuousLinearMap.pi
          ![α • ((-Real.sin (x 1)) • pr3 1), α • (Real.cos (x 1) • pr3 1), 0, 0, 0]) u' :=
      congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 5 → ℝ) ↦ L u') (hc.fderiv.symm.trans hpi.fderiv)
    change fderiv ℝ σ0 (ssnmHelixImm x)
        (fderiv ℝ (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) x u') =
      (ContinuousLinearMap.pi
        ![α • ((-Real.sin (x 1)) • pr3 1), α • (Real.cos (x 1) • pr3 1), 0, 0, 0]) u' at h1
    rw [h1]; ext i; fin_cases i <;>
      simp [pr3, coe_pi', smul_apply, zero_apply, proj_apply, smul_eq_mul] <;> ring
  let v_rhs : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![0, α * Real.exp (-x 0) * u' 1, 0]
  let mu : Fin 5 → ℝ := mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x u
  let rv : Fin 5 → ℝ := mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixImm x v_rhs
  have hmu : mu = fderiv ℝ (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) x u' := by
    change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
      (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) x u' = _
    rw [mfderiv_eq_fderiv]; rfl
  change (fderiv ℝ σ0 (ssnmHelixImm x) mu + (σ0 (ssnmHelixImm x)) (Fin.last 4) • mu :
    Fin 5 → ℝ) = rv
  have hη : (σ0 (ssnmHelixImm x)) (Fin.last 4) = 0 := rfl
  rw [hη, zero_smul, add_zero, hmu, hcomp,
    show rv = helixVec _ _ _ _ _ from ssnmHelixImm_mfderiv_helixVec x v_rhs]
  have he := exp_mul_exp_eq_one (by ring : -x 0 + x 0 = 0)
  ext i; fin_cases i
  · dsimp [v_rhs, helixVec]; linear_combination (α * u' 1 * Real.sin (x 1)) * he
  · dsimp [v_rhs, helixVec]; linear_combination -(α * u' 1 * Real.cos (x 1)) * he
  · simp [v_rhs, helixVec]
  · simp [v_rhs, helixVec]
  · simp [v_rhs, helixVec]

/-- Exact radical shape operator $A_E^*$ on `ssnmHelixHalfLightlike` under the SSNM connection of
`flatCosymplecticModel5`: $A_E^*(u_0, u_1, u_2) = (0, -\sqrt{2} e^{-t} u_1, 0) \neq 0$. -/
@[simp, grind =] theorem ssnmHelixHalfLightlike_shapeEStar (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    ssnmHelixHalfLightlike.shapeEStar
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
      ![0, -Real.sqrt 2 * Real.exp (-x 0) * (u : Fin 3 → ℝ) 1, 0] := by
  let u' : Fin 3 → ℝ := u
  let w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![0, Real.sqrt 2 * Real.exp (-x 0) * u' 1, 0]
  have heq : (fun y : Fin 3 → ℝ ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
      ssnmHelixHalfLightlike.imm y (ssnmHelixHalfLightlike.radSec y)) =
      fun y ↦ (helixScaleField (Real.sqrt 2) (Real.sqrt 2) (ssnmHelixHalfLightlike.imm y) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixHalfLightlike.imm y)) := funext fun y ↦ by
    rw [ssnmHelixHalfLightlike_imm, ssnmHelixImm_mfderiv_helixVec, ssnmHelixHalfLightlike_radSec,
      ssnmHelixImm_apply]
    have he := exp_mul_exp_eq_one (by ring : -y 0 + y 0 = 0)
    have he0 : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
    change (_ : Fin 5 → ℝ) = _; ext i; fin_cases i
    · dsimp [helixScaleField, helixVecTS, helixVec]
      rw [eq_div_iff he0]; linear_combination (Real.sqrt 2 * Real.cos (y 1) * Real.exp (y 0)) * he
    · dsimp [helixScaleField, helixVecTS, helixVec]
      rw [eq_div_iff he0]; linear_combination (Real.sqrt 2 * Real.sin (y 1) * Real.exp (y 0)) * he
    · dsimp [helixScaleField, helixVecTS, helixVec]
      linear_combination Real.sqrt 2 * he
    · simp [helixScaleField, helixVecTS, helixVec]
    · simp [helixScaleField, helixVecTS, helixVec]
  have hpb : ssnmHelixHalfLightlike.pullbackConn
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
      (fun y ↦ (helixScaleField (Real.sqrt 2) (Real.sqrt 2) (ssnmHelixHalfLightlike.imm y) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixHalfLightlike.imm y))) x u =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm x w :=
    ssnmHelix_pullback_helixScaleField (Real.sqrt 2) (Real.sqrt 2) x u
  change ssnmHelixHalfLightlike.shapeEStar
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
    ![0, -Real.sqrt 2 * Real.exp (-x 0) * u' 1, 0]
  rw [HalfLightlikeSubmanifold.shapeEStar_apply, HalfLightlikeSubmanifold.inducedConn_apply, heq,
    hpb, HalfLightlikeSubmanifold.ambientTanProj_mfderiv, ssnmHelixHalfLightlike_screenProj]
  have hfin : (-(![0, (w : Fin 3 → ℝ) 1, (w : Fin 3 → ℝ) 2]) : Fin 3 → ℝ) =
      ![0, -Real.sqrt 2 * Real.exp (-x 0) * u' 1, 0] := by ext i; fin_cases i <;> simp [w]
  exact hfin

/-- `A_E^*` is nowhere vanishing on `ssnmHelixHalfLightlike`. -/
theorem ssnmHelixHalfLightlike_shapeEStar_ne_zero (x : Fin 3 → ℝ) :
    ssnmHelixHalfLightlike.shapeEStar
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x ![0, 1, 0] ≠ 0 := by
  let e1 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := ![0, 1, 0]
  change ssnmHelixHalfLightlike.shapeEStar
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x e1 ≠ 0
  rw [ssnmHelixHalfLightlike_shapeEStar]; intro h0; have h1 := congrFun h0 1
  change -Real.sqrt 2 * Real.exp (-x 0) * (1 : ℝ) = 0 at h1; rw [mul_one] at h1
  exact absurd h1 (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (Real.exp_ne_zero _))

/-- Exact null transversal shape operator $A_N$ on `ssnmHelixHalfLightlike` under the SSNM
connection of `flatCosymplecticModel5`:
$A_N(u_0, u_1, u_2) = (0, \frac{1}{2\sqrt{2}} e^{-t} u_1, 0) = -\frac{1}{4} A_E^*(u_0, u_1, u_2)$.
-/
@[simp, grind =] theorem ssnmHelixHalfLightlike_shapeN (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    ssnmHelixHalfLightlike.shapeN
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
      ![0, (1 / (2 * Real.sqrt 2)) * Real.exp (-x 0) * (u : Fin 3 → ℝ) 1, 0] := by
  let u' : Fin 3 → ℝ := u
  let w' : Fin 3 → ℝ := ![0, -(1 / (2 * Real.sqrt 2)) * Real.exp (-x 0) * u' 1, 0]
  let w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := w'
  have heq : ssnmHelixHalfLightlike.nullTransSec = fun y ↦
      (helixScaleField (-(1 / (2 * Real.sqrt 2))) (1 / (2 * Real.sqrt 2))
        (ssnmHelixHalfLightlike.imm y) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixHalfLightlike.imm y)) := funext fun y ↦ by
    rw [ssnmHelixHalfLightlike_nullTransSec, ssnmHelixHalfLightlike_imm, ssnmHelixImm_apply]
    have he0 : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
    change (_ : Fin 5 → ℝ) = _; ext i; fin_cases i <;> simp [helixScaleField] <;> field_simp
  have hpb : ssnmHelixHalfLightlike.pullbackConn
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
      (fun y ↦ (helixScaleField (-(1 / (2 * Real.sqrt 2))) (1 / (2 * Real.sqrt 2))
        (ssnmHelixHalfLightlike.imm y) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (ssnmHelixHalfLightlike.imm y))) x u =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm x w :=
    ssnmHelix_pullback_helixScaleField (-(1 / (2 * Real.sqrt 2))) (1 / (2 * Real.sqrt 2)) x u
  change ssnmHelixHalfLightlike.shapeN
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
    ![0, (1 / (2 * Real.sqrt 2)) * Real.exp (-x 0) * u' 1, 0]
  rw [HalfLightlikeSubmanifold.shapeN_apply, heq, hpb,
    HalfLightlikeSubmanifold.ambientTanProj_mfderiv]
  have hfin : (-w' : Fin 3 → ℝ) =
      ![0, (1 / (2 * Real.sqrt 2)) * Real.exp (-x 0) * u' 1, 0] := by
    ext i; fin_cases i <;> simp [w']
  exact hfin

/-- Exact proportionality $A_N = -\frac{1}{4} A_E^*$ on `ssnmHelixHalfLightlike` under the SSNM
connection of `flatCosymplecticModel5`. -/
theorem ssnmHelixHalfLightlike_shapeN_eq (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    ssnmHelixHalfLightlike.shapeN
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
      (-1 / 4 : ℝ) • ssnmHelixHalfLightlike.shapeEStar
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u := by
  let u' : Fin 3 → ℝ := u
  rw [ssnmHelixHalfLightlike_shapeN, ssnmHelixHalfLightlike_shapeEStar]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hnum : (1 : ℝ) / (2 * Real.sqrt 2) = (-1 / 4 : ℝ) * (-Real.sqrt 2) := by
    field_simp; linarith
  have hfin : (![0, (1 / (2 * Real.sqrt 2)) * Real.exp (-x 0) * u' 1, 0] : Fin 3 → ℝ) =
      (-1 / 4 : ℝ) • ![0, -Real.sqrt 2 * Real.exp (-x 0) * u' 1, 0] := by
    ext i; fin_cases i <;> simp [hnum]; ring
  exact hfin

/-- `ssnmHelixHalfLightlike` is SAC with constant factor `φ = -1/4` under the SSNM connection of
`flatCosymplecticModel5`. -/
theorem ssnmHelixHalfLightlike_isSAC :
    IsScreenAlmostConformal ssnmHelixHalfLightlike flatCosymplecticModel5
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) (fun _ ↦ -1 / 4) := by
  have hSSNM := flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_flatCosymplecticLC5
  refine ⟨ssnmHelixHalfLightlike_isReebTangent, contMDiff_const, fun _ ↦ by norm_num, ?_⟩
  rw [secondFFC_eq_iff_sub_reebA_of_ssnm ssnmHelixHalfLightlike flatCosymplecticModel5 hSSNM
    ssnmHelixHalfLightlike_isReebTangent (fun _ ↦ -1 / 4)]
  intro x u
  rw [ssnmHelixHalfLightlike_shapeN_eq, ssnmHelixHalfLightlike_reebA, zero_smul, sub_zero]

/-- `ssnmHelixHalfLightlike` is screen almost homothetic with `φ = -1/4` and `a = 0` under the
SSNM connection of `flatCosymplecticModel5`. -/
theorem ssnmHelixHalfLightlike_isHomothetic :
    IsScreenAlmostHomothetic ssnmHelixHalfLightlike flatCosymplecticModel5
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) (-1 / 4) :=
  ⟨ssnmHelixHalfLightlike_isSAC⟩

/-- **Summary witness theorem for Example 4.3**: `ssnmHelixHalfLightlike` is a genuine `a = 0`
(`ξ ∈ Γ(S(TM))`), `φ = -1/4` screen-homothetic half-lightlike submanifold of
`flatCosymplecticModel5` under its SSNM connection, with nowhere-vanishing `A_E^*`. -/
theorem ssnmHelixHalfLightlike_witness :
    (∀ x : Fin 3 → ℝ, ssnmHelixHalfLightlike.reebA flatCosymplecticModel5 x = 0) ∧
      IsScreenAlmostHomothetic ssnmHelixHalfLightlike flatCosymplecticModel5
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) (-1 / 4) ∧
      (∀ x : Fin 3 → ℝ, ssnmHelixHalfLightlike.shapeEStar
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x ![0, 1, 0] ≠ 0) :=
  ⟨ssnmHelixHalfLightlike_reebA, ssnmHelixHalfLightlike_isHomothetic,
    ssnmHelixHalfLightlike_shapeEStar_ne_zero⟩

end SSNMHelixWitness

/-! ### 3. `flatModel5HalfLightlike a` (`a ∈ ℝ`) Partial Properties -/

section FlatModel5Family

/-- The ambient Reeb vector field `ξ = ∂z` is tangent to `flatModel5HalfLightlike a` for every
`a : ℝ`. -/
theorem flatModel5HalfLightlike_isReebTangent (a : ℝ) :
    IsReebTangent (flatModel5HalfLightlike a) flatCosymplecticModel5 := by
  rw [isReebTangent_def]; intro x; let H := flatModel5HalfLightlike a
  refine ⟨H.reebScreen flatCosymplecticModel5 x +
      H.reebA flatCosymplecticModel5 x • H.radSec x, ?_⟩
  have hdec := H.reeb_decomp_eq flatCosymplecticModel5 x
  rw [flatModel5HalfLightlike_reebB, flatModel5HalfLightlike_reebE, zero_smul, zero_smul,
    add_zero, add_zero] at hdec
  rw [map_add, map_smul, ← hdec]

/-- Under the SSNM connection of `flatCosymplecticModel5`, `shapeN` acts as `-a • id` on
`flatModel5HalfLightlike a` for every `a : ℝ`. -/
@[simp, grind =] theorem flatModel5HalfLightlike_shapeN_ssnm (a : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (flatModel5HalfLightlike a).shapeN
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u = -a • u := by
  let H := flatModel5HalfLightlike a
  let covS := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
  let N₀ : Fin 5 → ℝ := ![-(1 + a ^ 2) / 2, 0, (1 - a ^ 2) / 2, 0, a]
  let σ0 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun _ ↦ N₀
  let σN : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := σ0
  have hσN : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% σN) (H.imm x) :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (x := H.imm x)).2
      (differentiableAt_const _)
  have heq : H.nullTransSec = fun y ↦ σN (H.imm y) := funext fun y ↦ by
    rw [flatModel5HalfLightlike_nullTransSec]
  have hcov : covS σN (H.imm x) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm x u) =
      a • mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm x u := by
    rw [flatCosymplecticModel5.semiSymmetricNonMetricConn_apply, flatCosymplecticLC5_def,
      flatAlmostContactLC_apply, flatCosymplecticModel5_η_apply]
    let v : Fin 5 → ℝ := mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm x u
    have hv : (fderiv ℝ σ0 (H.imm x) v + (σ0 (H.imm x)) (Fin.last 4) • v : Fin 5 → ℝ) = a • v := by
      have hη : (σ0 (H.imm x)) (Fin.last 4) = a := rfl
      rw [hη, show fderiv ℝ σ0 (H.imm x) v = 0 by rw [fderiv_const_apply, zero_apply], zero_add]
    exact hv
  rw [H.shapeN_apply, heq,
    H.pullbackConn_comp_apply covS (H.imm.contMDiff.mdifferentiable (by simp) x) hσN u,
    hcov, map_smul, H.ambientTanProj_mfderiv, neg_smul]

end FlatModel5Family

end Papers.arxiv_1608_02516
