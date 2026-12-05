module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.KahlerSubmanifold

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Generalized $J$-Induced Submanifolds in Kähler Manifolds

Section 3 (Definitions 3.1–3.2 and Lemma 3.3) of Taştan (`arXiv:1611.08469v1`): general-`k`
generalized `J`-induced submanifolds (`TM = 𝒟^T ⊕ 𝒟^⊥ ⊕ 𝒟^{θ₁} ⊕ ⋯ ⊕ 𝒟^{θ_k}`) and skew
CR-submanifolds, specialization to order 1 (`TM = 𝒟^T ⊕ 𝒟^⊥ ⊕ 𝒟^θ`), the normal bundle
decomposition `T^⊥ M = J(𝒟^⊥) ⊕ F(𝒟^θ) ⊕ 𝒟̄^T`, and the covariant derivative identities
Eqs. (3.3)–(3.4) on `𝒟^T` and `𝒟^θ`.

## Main declarations

- `Papers.arxiv_1611_08469.GeneralizedJInduced`,
  `Papers.arxiv_1611_08469.GeneralizedJInduced.IsSkewCRSubmanifold`,
  `Papers.arxiv_1611_08469.GeneralizedJInduced.toOrderOne`,
  `Papers.arxiv_1611_08469.GeneralizedJInduced.ofOrderOne`,
  `Papers.arxiv_1611_08469.GeneralizedJInduced.orderOneEquiv`:
  Definition 3.1 (general-`k` generalized `J`-induced submanifolds, skew CR-submanifolds, and
  equivalence with order 1 when `k = 1`).
- `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.IsProper`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.normalInvSubbundle`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.normalSpace_eq_sup`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.normalInvSubbundle_J_invariant`:
  Definition 3.2 (generalized `J`-induced submanifolds of order 1 and normal bundle splitting).
- `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_T_T_theta`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_theta_theta_T`:
  Lemma 3.3.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 3):

- Definition 3.1 (`lines 261–272`): `GeneralizedJInduced`,
  `GeneralizedJInduced.IsSkewCRSubmanifold`.
- Definition 3.2 and equations Eqs. (3.1)–(3.2) (`lines 274–296`):
  `GeneralizedJInduced.orderOneEquiv`, `GeneralizedJInducedOrderOne`,
  `GeneralizedJInducedOrderOne.IsProper`, `GeneralizedJInducedOrderOne.normalInvSubbundle`,
  `GeneralizedJInducedOrderOne.normalSpace_eq_sup`.
- Lemma 3.3 (Eqs. (3.3)–(3.4)): `inner_leviCivita_T_T_theta`,
  `inner_leviCivita_theta_theta_T`.

## Formalization notes

None in Section 3 (note that `main.tex` lines 295–296 define order-1 `proper` without `𝒟^θ ≠ {0}`,
which is needed in Theorem 5.7; see `SecondFundamentalFormLemmas.lean` and `README.md`,
`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section GeneralizedJInduced

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- A **generalized structure induced** or **generalized `J`-induced submanifold**
(Definition 3.1, `main.tex` lines 261–272): an isometric immersion `φ : M → N` into a Kähler
manifold `(N, J, g)` whose tangent bundle admits an orthogonal decomposition
`TM = 𝒟^T ⊕ 𝒟^⊥ ⊕ 𝒟^{θ₁} ⊕ ⋯ ⊕ 𝒟^{θ_k}` into a holomorphic distribution `𝒟^T`, a totally real
distribution `𝒟^⊥`, and `k` pointwise slant distributions `𝒟^{θ_i}` with distinct slant functions
`θ_i`. -/
structure GeneralizedJInduced {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (k : ℕ) where
  /-- The holomorphic distribution `𝒟^T`. -/
  distT : Π x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The totally real distribution `𝒟^⊥`. -/
  distPerp : Π x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The `k` pointwise slant distributions `𝒟^{θ_i}` (`i : Fin k`). -/
  distTheta : Fin k → Π x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The slant angle functions `θ_i : M → ℝ` (`i : Fin k`). -/
  slantAngles : Fin k → M → ℝ
  /-- `𝒟^T` is holomorphic. -/
  distT_holomorphic : IsHolomorphicDist I_M I_N φ J distT
  /-- `𝒟^⊥` is totally real. -/
  distPerp_totallyReal : IsTotallyRealDist I_M I_N φ J distPerp
  /-- Each `𝒟^{θ_i}` is pointwise slant with slant function `slantAngles i`. -/
  distTheta_pointwiseSlant :
    ∀ i : Fin k, IsPointwiseSlantDist I_M I_N hφ J (distTheta i) (slantAngles i)
  /-- The slant functions `θ_i` are pairwise distinct (`main.tex` line 270). -/
  slantAngles_distinct : ∀ i j : Fin k, i ≠ j → ∀ x : M, slantAngles i x ≠ slantAngles j x
  /-- `𝒟^T` and `𝒟^⊥` are orthogonal. -/
  orthogonal_T_perp : ∀ x u v, u ∈ distT x → v ∈ distPerp x → inner ℝ u v = 0
  /-- `𝒟^T` and each `𝒟^{θ_i}` are orthogonal. -/
  orthogonal_T_theta : ∀ i : Fin k, ∀ x u v, u ∈ distT x → v ∈ distTheta i x → inner ℝ u v = 0
  /-- `𝒟^⊥` and each `𝒟^{θ_i}` are orthogonal. -/
  orthogonal_perp_theta :
    ∀ i : Fin k, ∀ x u v, u ∈ distPerp x → v ∈ distTheta i x → inner ℝ u v = 0
  /-- Distinct pointwise slant distributions `𝒟^{θ_i}` and `𝒟^{θ_j}` are orthogonal. -/
  orthogonal_theta_theta :
    ∀ i j : Fin k, i ≠ j → ∀ x u v, u ∈ distTheta i x → v ∈ distTheta j x → inner ℝ u v = 0
  /-- General decomposition `TM = 𝒟^T ⊕ 𝒟^⊥ ⊕ ⨁_i 𝒟^{θ_i}`. -/
  sup_eq_top : ∀ x, distT x ⊔ distPerp x ⊔ (⨆ i : Fin k, distTheta i x) = ⊤

/-- A **generalized `J`-induced submanifold of order 1** (Definition 3.2, Eq. (3.1)):
an isometric immersion `φ : M → N` into a Kähler manifold `(N, J, g)` whose tangent bundle admits
an orthogonal decomposition `TM = 𝒟^T ⊕ 𝒟^⊥ ⊕ 𝒟^θ` into a holomorphic distribution `𝒟^T`, a
totally real distribution `𝒟^⊥`, and a pointwise slant distribution `𝒟^θ` with slant function
`θ : M → ℝ` (equivalent to `GeneralizedJInduced hφ J 1` via
`GeneralizedJInduced.orderOneEquiv`). -/
structure GeneralizedJInducedOrderOne {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) where
  /-- The holomorphic distribution `𝒟^T`. -/
  distT : Π x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The totally real distribution `𝒟^⊥`. -/
  distPerp : Π x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The pointwise slant distribution `𝒟^θ`. -/
  distTheta : Π x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The slant angle function `θ : M → ℝ` of `𝒟^θ`. -/
  slantAngle : M → ℝ
  /-- `𝒟^T` is holomorphic. -/
  distT_holomorphic : IsHolomorphicDist I_M I_N φ J distT
  /-- `𝒟^⊥` is totally real. -/
  distPerp_totallyReal : IsTotallyRealDist I_M I_N φ J distPerp
  /-- `𝒟^θ` is pointwise slant with slant function `slantAngle`. -/
  distTheta_pointwiseSlant : IsPointwiseSlantDist I_M I_N hφ J distTheta slantAngle
  /-- `𝒟^T` and `𝒟^⊥` are orthogonal. -/
  orthogonal_T_perp : ∀ x u v, u ∈ distT x → v ∈ distPerp x → inner ℝ u v = 0
  /-- `𝒟^T` and `𝒟^θ` are orthogonal. -/
  orthogonal_T_theta : ∀ x u v, u ∈ distT x → v ∈ distTheta x → inner ℝ u v = 0
  /-- `𝒟^⊥` and `𝒟^θ` are orthogonal. -/
  orthogonal_perp_theta : ∀ x u v, u ∈ distPerp x → v ∈ distTheta x → inner ℝ u v = 0
  /-- Equation (3.1): `TM = 𝒟^T ⊕ 𝒟^⊥ ⊕ 𝒟^θ`. -/
  sup_eq_top : ∀ x, distT x ⊔ distPerp x ⊔ distTheta x = ⊤

namespace GeneralizedJInduced

variable {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
  {J : SmoothAlmostComplexStructure I_N N}

/-- A generalized `J`-induced submanifold is a **skew CR-submanifold** (Definition 3.1,
`main.tex` lines 270–271) if each pointwise slant distribution `𝒟^{θ_i}` is a slant distribution
(has a constant slant angle `θ₀ : ℝ`). -/
def IsSkewCRSubmanifold {k : ℕ} (gJ : GeneralizedJInduced hφ J k) : Prop :=
  ∀ i : Fin k, ∃ θ₀ : ℝ, IsSlantDist I_M I_N hφ J (gJ.distTheta i) θ₀

theorem isSkewCRSubmanifold_iff {k : ℕ} (gJ : GeneralizedJInduced hφ J k) :
    gJ.IsSkewCRSubmanifold ↔
      ∀ i : Fin k, ∃ θ₀ : ℝ, IsSlantDist I_M I_N hφ J (gJ.distTheta i) θ₀ :=
  Iff.rfl

theorem isSkewCRSubmanifold_of_const_slantAngles {k : ℕ} (gJ : GeneralizedJInduced hφ J k)
    (hconst : ∀ i : Fin k, ∃ θ₀ : ℝ, ∀ x : M, gJ.slantAngles i x = θ₀) :
    gJ.IsSkewCRSubmanifold := by
  intro i
  obtain ⟨θ₀, hθ₀⟩ := hconst i
  refine ⟨θ₀, (isSlantDist_iff I_M I_N hφ J _ θ₀).mpr fun x v hv ↦ ?_⟩
  rw [← hθ₀ x]
  exact (isPointwiseSlantDist_iff I_M I_N hφ J _ _).mp (gJ.distTheta_pointwiseSlant i) x v hv

/-- Forgetful specialization from `k = 1` generalized `J`-induced submanifold to
`GeneralizedJInducedOrderOne` (Definition 3.2, `main.tex` lines 274–277). -/
def toOrderOne (gJ : GeneralizedJInduced hφ J 1) : GeneralizedJInducedOrderOne hφ J where
  distT := gJ.distT
  distPerp := gJ.distPerp
  distTheta := gJ.distTheta 0
  slantAngle := gJ.slantAngles 0
  distT_holomorphic := gJ.distT_holomorphic
  distPerp_totallyReal := gJ.distPerp_totallyReal
  distTheta_pointwiseSlant := gJ.distTheta_pointwiseSlant 0
  orthogonal_T_perp := gJ.orthogonal_T_perp
  orthogonal_T_theta := gJ.orthogonal_T_theta 0
  orthogonal_perp_theta := gJ.orthogonal_perp_theta 0
  sup_eq_top x := by
    have hi : (⨆ i : Fin 1, gJ.distTheta i x) = gJ.distTheta 0 x :=
      le_antisymm (iSup_le fun i ↦ by fin_cases i; exact le_rfl)
        (le_iSup (fun i : Fin 1 ↦ gJ.distTheta i x) 0)
    rw [← hi]
    exact gJ.sup_eq_top x

/-- Promotion from `GeneralizedJInducedOrderOne` to a `k = 1` generalized `J`-induced
submanifold (Definition 3.2, `main.tex` lines 274–277). -/
def ofOrderOne (gJ : GeneralizedJInducedOrderOne hφ J) : GeneralizedJInduced hφ J 1 where
  distT := gJ.distT
  distPerp := gJ.distPerp
  distTheta := fun _ ↦ gJ.distTheta
  slantAngles := fun _ ↦ gJ.slantAngle
  distT_holomorphic := gJ.distT_holomorphic
  distPerp_totallyReal := gJ.distPerp_totallyReal
  distTheta_pointwiseSlant := fun _ ↦ gJ.distTheta_pointwiseSlant
  slantAngles_distinct := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  orthogonal_T_perp := gJ.orthogonal_T_perp
  orthogonal_T_theta := fun _ ↦ gJ.orthogonal_T_theta
  orthogonal_perp_theta := fun _ ↦ gJ.orthogonal_perp_theta
  orthogonal_theta_theta := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  sup_eq_top x := by
    have hi : (⨆ _ : Fin 1, gJ.distTheta x) = gJ.distTheta x :=
      le_antisymm (iSup_le fun _ ↦ le_rfl) (le_iSup (fun _ : Fin 1 ↦ gJ.distTheta x) 0)
    rw [hi]
    exact gJ.sup_eq_top x

/-- Equivalence between general-`k` generalized `J`-induced submanifolds with `k = 1` and
`GeneralizedJInducedOrderOne` (Definition 3.2, `main.tex` lines 274–277). -/
def orderOneEquiv : GeneralizedJInduced hφ J 1 ≃ GeneralizedJInducedOrderOne hφ J where
  toFun := toOrderOne
  invFun := ofOrderOne
  left_inv gJ := by
    cases gJ
    simp only [toOrderOne, ofOrderOne]
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  right_inv gJ := by
    cases gJ
    rfl

end GeneralizedJInduced

namespace GeneralizedJInducedOrderOne

variable {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
  {J : SmoothAlmostComplexStructure I_N N} (gJ : GeneralizedJInducedOrderOne hφ J)

/-- A generalized `J`-induced submanifold of order 1 is **proper** if `𝒟^T ≠ {0}`, `𝒟^⊥ ≠ {0}`,
and `θ(x) ∈ (0, π / 2)` for every `x ∈ M`. -/
@[expose] def IsProper : Prop :=
  (∃ x, gJ.distT x ≠ ⊥) ∧ (∃ x, gJ.distPerp x ≠ ⊥) ∧
    (∀ x, 0 < gJ.slantAngle x ∧ gJ.slantAngle x < Real.pi / 2)

theorem IsProper.sin_ne_zero {gJ : GeneralizedJInducedOrderOne hφ J}
    (hprop : gJ.IsProper) (x : M) :
    Real.sin (gJ.slantAngle x) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (hprop.2.2 x).1
    (lt_trans (hprop.2.2 x).2 (half_lt_self Real.pi_pos))).ne'

theorem IsProper.cos_ne_zero {gJ : GeneralizedJInducedOrderOne hφ J}
    (hprop : gJ.IsProper) (x : M) :
    Real.cos (gJ.slantAngle x) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) (hprop.2.2 x).1, (hprop.2.2 x).2⟩).ne'

/-- Action of `T_x` and `F_x` on `𝒟^T`: `F_x U = 0`, `dφ_x(T_x U) = J_{φ(x)} dφ_x(U)`, and
`T_x U ∈ 𝒟^T_x`. -/
theorem slantNormOp_eq_zero_of_mem_distT {x : M} {U : TangentSpace I_M x} (hU : U ∈ gJ.distT x) :
    slantNormOp I_M I_N hφ J x U = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    (tangentSpaceCastModel I_M x).toLinearEquiv.finiteDimensional
  obtain ⟨W, _, hJW⟩ := (isHolomorphicDist_iff I_M I_N φ J gJ.distT).mp gJ.distT_holomorphic x U hU
  have hproj : (tangentRange I_M I_N φ x).starProjection (J (φ x) (mfderiv I_M I_N φ x U)) =
      mfderiv I_M I_N φ x W := by
    rw [hJW]
    exact Submodule.starProjection_eq_self_iff.mpr (mem_tangentRange_mfderiv I_M I_N φ x W)
  have hT : mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x U) = mfderiv I_M I_N φ x W :=
    (mfderiv_slantTanOp I_M I_N hφ J x U).trans hproj
  have hsum := mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x U
  rw [hT, ← hJW, add_eq_left] at hsum
  exact hsum

theorem mfderiv_slantTanOp_of_mem_distT {x : M} {U : TangentSpace I_M x} (hU : U ∈ gJ.distT x) :
    mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x U) = J (φ x) (mfderiv I_M I_N φ x U) := by
  have h := mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x U
  rw [gJ.slantNormOp_eq_zero_of_mem_distT hU, add_zero] at h
  exact h

theorem slantTanOp_mem_distT {x : M} {U : TangentSpace I_M x} (hU : U ∈ gJ.distT x) :
    slantTanOp I_M I_N hφ J x U ∈ gJ.distT x := by
  obtain ⟨W, hW, hJW⟩ := (isHolomorphicDist_iff I_M I_N φ J gJ.distT).mp gJ.distT_holomorphic x U hU
  have heq : mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x U) = mfderiv I_M I_N φ x W :=
    (gJ.mfderiv_slantTanOp_of_mem_distT hU).trans hJW
  rw [hφ.mfderiv_injective x heq]
  exact hW

theorem slantTanOp_slantTanOp_of_mem_distT {x : M} {U : TangentSpace I_M x} (hU : U ∈ gJ.distT x) :
    slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x U) = -U := by
  apply hφ.mfderiv_injective x
  rw [gJ.mfderiv_slantTanOp_of_mem_distT (gJ.slantTanOp_mem_distT hU),
    gJ.mfderiv_slantTanOp_of_mem_distT hU, J.apply_apply, map_neg]

/-- Action of `T_x` and `F_x` on `𝒟^⊥`: `T_x X = 0` and `F_x X = J_{φ(x)} dφ_x(X)`. -/
theorem slantTanOp_eq_zero_of_mem_distPerp {x : M} {X : TangentSpace I_M x}
    (hX : X ∈ gJ.distPerp x) :
    slantTanOp I_M I_N hφ J x X = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    (tangentSpaceCastModel I_M x).toLinearEquiv.finiteDimensional
  apply hφ.mfderiv_injective x
  rw [mfderiv_slantTanOp, map_zero]
  have horth : ∀ v, inner ℝ (mfderiv I_M I_N φ x v) (J (φ x) (mfderiv I_M I_N φ x X)) = 0 :=
    (mem_normalSpace_iff I_M I_N φ x _).mp
      ((isTotallyRealDist_iff I_M I_N φ J gJ.distPerp).mp gJ.distPerp_totallyReal x X hX)
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [Submodule.inner_starProjection_left_eq_right]
  have hu : J (φ x) (mfderiv I_M I_N φ x X) ∈ (tangentRange I_M I_N φ x)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨v, rfl⟩ := (mem_tangentRange_iff I_M I_N φ x w).mp hw
    exact horth v
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.coe_mem _) hu

theorem slantNormOp_eq_J_mfderiv_of_mem_distPerp {x : M} {X : TangentSpace I_M x}
    (hX : X ∈ gJ.distPerp x) :
    slantNormOp I_M I_N hφ J x X = J (φ x) (mfderiv I_M I_N φ x X) := by
  have h := mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x X
  rw [gJ.slantTanOp_eq_zero_of_mem_distPerp hX, map_zero, zero_add] at h
  exact h

/-- Characterization of `𝒟^θ_x` as the orthogonal complement `(𝒟^T_x ⊔ 𝒟^⊥_x)ᗮ`. -/
theorem mem_distTheta_iff_inner_eq_zero {x : M} (v : TangentSpace I_M x) :
    v ∈ gJ.distTheta x ↔
      (∀ U ∈ gJ.distT x, inner ℝ v U = 0) ∧ (∀ X ∈ gJ.distPerp x, inner ℝ v X = 0) := by
  refine ⟨fun hv ↦ ⟨fun U hU ↦ by rw [real_inner_comm]; exact gJ.orthogonal_T_theta x U v hU hv,
    fun X hX ↦ by rw [real_inner_comm]; exact gJ.orthogonal_perp_theta x X v hX hv⟩, ?_⟩
  rintro ⟨hT, hP⟩
  have hv_top : v ∈ gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
    rw [gJ.sup_eq_top]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at hv_top
  obtain ⟨w, hw, z, hz, rfl⟩ := hv_top
  rw [Submodule.mem_sup] at hw
  obtain ⟨u, hu, y, hy, rfl⟩ := hw
  have hu0 : inner ℝ u u = 0 := by
    have h := hT u hu
    rw [inner_add_left, inner_add_left, real_inner_comm u y,
      gJ.orthogonal_T_perp x u y hu hy,
      real_inner_comm u z, gJ.orthogonal_T_theta x u z hu hz, add_zero, add_zero] at h
    exact h
  have hy0 : inner ℝ y y = 0 := by
    have h := hP y hy
    rw [inner_add_left, inner_add_left, gJ.orthogonal_T_perp x u y hu hy, zero_add,
      real_inner_comm y z, gJ.orthogonal_perp_theta x y z hy hz, add_zero] at h
    exact h
  rw [inner_self_eq_zero.mp hu0, inner_self_eq_zero.mp hy0, zero_add, zero_add]
  exact hz

/-- Invariance of `𝒟^θ` under `T_x`: if `Z ∈ 𝒟^θ_x` and `J` is Riemannian-Hermitian, then
`T_x Z ∈ 𝒟^θ_x`. -/
theorem slantTanOp_mem_distTheta (hJ : J.IsRiemannianHermitian) {x : M}
    {Z : TangentSpace I_M x} (hZ : Z ∈ gJ.distTheta x) :
    slantTanOp I_M I_N hφ J x Z ∈ gJ.distTheta x := by
  rw [gJ.mem_distTheta_iff_inner_eq_zero]
  refine ⟨fun U hU ↦ ?_, fun X hX ↦ ?_⟩
  · rw [inner_slantTanOp_left I_M I_N hφ hJ, real_inner_comm,
      gJ.orthogonal_T_theta x _ Z (gJ.slantTanOp_mem_distT hU) hZ, neg_zero]
  · rw [inner_slantTanOp_left I_M I_N hφ hJ, gJ.slantTanOp_eq_zero_of_mem_distPerp hX,
      inner_zero_right, neg_zero]

/-- The invariant normal subbundle `𝒟̄^T_x` in (3.2), defined as the orthogonal complement of
`J(dφ_x(𝒟^⊥_x)) ⊔ F_x(𝒟^θ_x)` inside `T^⊥_x M`. -/
def normalInvSubbundle (x : M) : Submodule ℝ (TangentSpace I_N (φ x)) :=
  normalSpace I_M I_N φ x ⊓
    ((gJ.distPerp x).map ((J.toEndomorphism (φ x)).toLinearMap.comp
        (mfderiv I_M I_N φ x).toLinearMap) ⊔
      (gJ.distTheta x).map (slantNormOp I_M I_N hφ J x))ᗮ

/-- Equation (3.2): `T^⊥_x M = J(dφ_x(𝒟^⊥_x)) ⊔ F_x(𝒟^θ_x) ⊔ 𝒟̄^T_x`. -/
theorem normalSpace_eq_sup (x : M) :
    normalSpace I_M I_N φ x =
      ((gJ.distPerp x).map ((J.toEndomorphism (φ x)).toLinearMap.comp
          (mfderiv I_M I_N φ x).toLinearMap) ⊔
        (gJ.distTheta x).map (slantNormOp I_M I_N hφ J x)) ⊔
      gJ.normalInvSubbundle x := by
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    (tangentSpaceCastModel I_N (φ x)).toLinearEquiv.finiteDimensional
  let K := (gJ.distPerp x).map ((J.toEndomorphism (φ x)).toLinearMap.comp
      (mfderiv I_M I_N φ x).toLinearMap) ⊔
    (gJ.distTheta x).map (slantNormOp I_M I_N hφ J x)
  have hK_le : K ≤ normalSpace I_M I_N φ x := by
    refine sup_le ?_ ?_
    · rintro _ ⟨X, hX, rfl⟩
      exact (isTotallyRealDist_iff I_M I_N φ J gJ.distPerp).mp gJ.distPerp_totallyReal x X hX
    · rintro _ ⟨Z, hZ, rfl⟩
      exact slantNormOp_mem_normalSpace I_M I_N hφ J x Z
  refine le_antisymm ?_ (sup_le hK_le inf_le_left)
  intro ξ hξ
  have hsplit : ξ = K.starProjection ξ + (ξ - K.starProjection ξ) := (add_sub_cancel _ _).symm
  rw [hsplit]
  refine Submodule.add_mem_sup (Submodule.starProjection_apply_mem K ξ) ?_
  exact ⟨(normalSpace I_M I_N φ x).sub_mem hξ (hK_le (Submodule.starProjection_apply_mem K ξ)),
    Submodule.sub_starProjection_mem_orthogonal ξ⟩

/-- `J`-invariance of `𝒟̄^T_x`: if `ξ ∈ 𝒟̄^T_x`, then `J_{φ(x)} ξ ∈ 𝒟̄^T_x`. -/
theorem normalInvSubbundle_J_invariant (hJ : J.IsRiemannianHermitian) {x : M}
    {ξ : TangentSpace I_N (φ x)} (hξ : ξ ∈ gJ.normalInvSubbundle x) :
    J (φ x) ξ ∈ gJ.normalInvSubbundle x := by
  rcases hξ with ⟨hξ_norm, hξ_orth⟩
  have hξ_norm' := (mem_normalSpace_iff I_M I_N φ x ξ).mp hξ_norm
  let K := (gJ.distPerp x).map ((J.toEndomorphism (φ x)).toLinearMap.comp
      (mfderiv I_M I_N φ x).toLinearMap) ⊔
    (gJ.distTheta x).map (slantNormOp I_M I_N hφ J x)
  change ξ ∈ Kᗮ at hξ_orth
  rw [Submodule.mem_orthogonal] at hξ_orth
  have hJξ_norm : J (φ x) ξ ∈ normalSpace I_M I_N φ x := by
    rw [mem_normalSpace_iff]
    intro v
    have hv_top : v ∈ gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
      rw [gJ.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hv_top
    obtain ⟨u_tp, hu_tp, z, hz, rfl⟩ := hv_top
    rw [Submodule.mem_sup] at hu_tp
    obtain ⟨u, hu, y, hy, rfl⟩ := hu_tp
    simp only [map_add, inner_add_left]
    have h1 : inner ℝ (mfderiv I_M I_N φ x u) (J (φ x) ξ) = 0 := by
      rw [hJ.inner_apply_right, ← gJ.mfderiv_slantTanOp_of_mem_distT hu, neg_eq_zero]
      exact hξ_norm' _
    have h2 : inner ℝ (mfderiv I_M I_N φ x y) (J (φ x) ξ) = 0 := by
      rw [hJ.inner_apply_right, neg_eq_zero]
      exact hξ_orth _ (Submodule.mem_sup_left ⟨y, hy, rfl⟩)
    have h3 : inner ℝ (mfderiv I_M I_N φ x z) (J (φ x) ξ) = 0 := by
      rw [hJ.inner_apply_right, ← mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x z,
        inner_add_left, hξ_norm' _, hξ_orth _ (Submodule.mem_sup_right ⟨z, hz, rfl⟩),
        add_zero, neg_zero]
    rw [h1, h2, h3, add_zero, add_zero]
  have hJξ_norm' := (mem_normalSpace_iff I_M I_N φ x (J (φ x) ξ)).mp hJξ_norm
  refine ⟨hJξ_norm, (Submodule.mem_orthogonal K (J (φ x) ξ)).mpr fun w hw ↦ ?_⟩
  rw [Submodule.mem_sup] at hw
  obtain ⟨_, ⟨X, hX, rfl⟩, _, ⟨Z, hZ, rfl⟩, rfl⟩ := hw
  rw [inner_add_left]
  have h1 : inner ℝ (((J.toEndomorphism (φ x)).toLinearMap.comp
      (mfderiv I_M I_N φ x).toLinearMap) X) (J (φ x) ξ) = 0 := by
    change inner ℝ (J (φ x) (mfderiv I_M I_N φ x X)) (J (φ x) ξ) = 0
    rw [hJ.inner_apply]
    exact hξ_norm' X
  have h2 : inner ℝ (slantNormOp I_M I_N hφ J x Z) (J (φ x) ξ) = 0 := by
    have hZ_eq : slantNormOp I_M I_N hφ J x Z =
        J (φ x) (mfderiv I_M I_N φ x Z) - mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x Z) :=
      eq_sub_of_add_eq' (mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x Z)
    rw [hZ_eq, inner_sub_left, hJ.inner_apply, hξ_norm' Z, hJξ_norm' _, sub_zero]
  rw [h1, h2, add_zero]

/-! ### Lemma 3.3: Covariant derivative identities on `𝒟^T` and `𝒟^θ` -/

section Lemma31

variable [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

lemma inner_leviCivita_slantTanOp_slantTanOp_of_orthogonal
    {W : Π y : M, TangentSpace I_M y} {x : M} (hW : MDiffAt (T% W) x)
    (hWTheta : ∀ᶠ y in 𝓝 x, W y ∈ gJ.distTheta y) (hθ : MDiffAt gJ.slantAngle x)
    (u v : TangentSpace I_M x) (horth : inner ℝ (W x) v = 0) :
    inner ℝ (leviCivitaConnection I_M M
        (fun y ↦ slantTanOp I_M I_N hφ J y (slantTanOp I_M I_N hφ J y (W y))) x u) v =
      -(Real.cos (gJ.slantAngle x) ^ 2) * inner ℝ (leviCivitaConnection I_M M W x u) v := by
  let f : M → ℝ := fun y ↦ -(Real.cos (gJ.slantAngle y) ^ 2)
  have hf : MDiffAt f x :=
    ((Real.differentiable_cos.mdifferentiable.mdifferentiableAt.comp x hθ).pow 2).neg
  have hps := (isPointwiseSlantDist_iff I_M I_N hφ J gJ.distTheta gJ.slantAngle).mp
    gJ.distTheta_pointwiseSlant
  have heq : (fun y ↦ slantTanOp I_M I_N hφ J y (slantTanOp I_M I_N hφ J y (W y))) =ᶠ[𝓝 x]
      f • W := by
    filter_upwards [hWTheta] with y hy
    exact hps y (W y) hy
  have hcongr := (leviCivitaConnection I_M M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (mdifferentiableAt_slantTanOp_apply hφ J (mdifferentiableAt_slantTanOp_apply hφ J hW))
    (hf.smul_section hW) Filter.univ_mem heq
  rw [hcongr, (leviCivitaConnection I_M M).isCovariantDerivativeOnUniv.leibniz hW hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    inner_smul_left, horth, mul_zero, add_zero, RCLike.conj_to_real]
  dsimp only [f]

section BoundarylessAndT2

variable [I_M.Boundaryless] [T2Space M]

/-- **Lemma 3.3 (i)** (Eq. (3.3)):
For `U ∈ 𝒟^T_x`, `V` a differentiable section of `𝒟^T` near `x`, and `Z ∈ 𝒟^θ_x`,
`g(∇_U V, Z) = csc² θ g(A_{FZ} JV - A_{FTZ} V, U)`. -/
theorem inner_leviCivita_T_T_theta (hK : J.IsKahlerStructure) {x : M}
    (hsin : Real.sin (gJ.slantAngle x) ≠ 0)
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x)
    (hVT : ∀ᶠ y in 𝓝 x, V y ∈ gJ.distT y)
    {U Z : TangentSpace I_M x} (hZ : Z ∈ gJ.distTheta x) :
    inner ℝ (leviCivitaConnection I_M M V x U) Z =
      (Real.sin (gJ.slantAngle x) ^ 2)⁻¹ *
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x (V x)) -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) (V x)) U := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x U
  have hs_nhds : geodesicInterval I_M M x U ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x U) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_M M x U = γ
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x U
  rcases hγ0 with rfl
  let TV : Π y : M, TangentSpace I_M y := fun y ↦ slantTanOp I_M I_N hφ J y (V y)
  have hTV_diff : MDiffAt (T% TV) (γ 0) := mdifferentiableAt_slantTanOp_apply hφ J hV
  have hps := (isPointwiseSlantDist_iff I_M I_N hφ J gJ.distTheta gJ.slantAngle).mp
    gJ.distTheta_pointwiseSlant
  have hJ_eq : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) =ᶠ[𝓝 0]
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TV (γ r))) := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually hVT] with r hr
    exact (gJ.mfderiv_slantTanOp_of_mem_distT hr).symm
  have h_ac : alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) 0 =
      alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (TV (γ r))) 0 :=
    alongCurve_congr _ _ _ hJ_eq
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hV U Z hγ_def.symm
  rw [h_ac, ← mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ 0) Z, inner_add_right] at h0
  have h_norm : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TV (γ r))) 0) (slantNormOp I_M I_N hφ J (γ 0) Z) =
      inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
        (slantNormOp I_M I_N hφ J (γ 0) Z) (TV (γ 0))) U := by
    rw [inner_alongCurve_mfderiv_normal hφ hTV_diff U
      (slantNormOp_mem_normalSpace I_M I_N hφ J (γ 0) Z) hγ_def.symm,
      shapeOperator_selfAdjoint I_M I_N _ _ U (TV (γ 0)), real_inner_comm]
  have h_tan : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TV (γ r))) 0)
      (mfderiv I_M I_N φ (γ 0) (slantTanOp I_M I_N hφ J (γ 0) Z)) =
      Real.cos (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M V (γ 0) U) Z -
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (slantNormOp I_M I_N hφ J (γ 0) (slantTanOp I_M I_N hφ J (γ 0) Z)) (V (γ 0))) U := by
    rw [← hK.isRiemannianHermitian.inner_apply (φ (γ 0)), ← h_ac]
    change inner ℝ (J ((φ ∘ γ) 0) (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ J ((φ ∘ γ) r) (mfderiv I_M I_N φ (γ r) (V (γ r)))) 0))
      (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) (slantTanOp I_M I_N hφ J (γ 0) Z))) = _
    rw [alongCurve_J_apply (I_N := I_N) (η := φ ∘ γ)
        (W := fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) hK
        ((mdifferentiableAt_totalSpace_mfderiv hφ hV).comp 0 hγ_diff),
      J.apply_apply ((φ ∘ γ) 0) _, inner_neg_left,
      ← mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ 0)
        (slantTanOp I_M I_N hφ J (γ 0) Z),
      inner_add_right, hps (γ 0) Z hZ,
      map_smul (mfderiv I_M I_N φ (γ 0)), neg_smul, inner_neg_right,
      inner_smul_right, inner_alongCurve_mfderiv_tangent hφ hV U _ hγ_def.symm,
      inner_alongCurve_mfderiv_normal hφ hV U
        (slantNormOp_mem_normalSpace I_M I_N hφ J (γ 0)
          (slantTanOp I_M I_N hφ J (γ 0) Z)) hγ_def.symm,
      shapeOperator_selfAdjoint I_M I_N _ _ U (V (γ 0)), real_inner_comm U _]
    ring
  rw [h_tan, h_norm] at h0
  have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle (γ 0))
  have hsin2 : Real.sin (gJ.slantAngle (γ 0)) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  rw [inner_sub_left (𝕜 := ℝ)]
  apply mul_left_cancel₀ hsin2
  rw [mul_inv_cancel_left₀ hsin2]
  calc Real.sin (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M V (γ 0) U) Z
      = (1 - Real.cos (gJ.slantAngle (γ 0)) ^ 2) *
          inner ℝ (leviCivitaConnection I_M M V (γ 0) U) Z := by
        rw [← hsc]; ring
    _ = inner ℝ (leviCivitaConnection I_M M V (γ 0) U) Z -
          Real.cos (gJ.slantAngle (γ 0)) ^ 2 *
            inner ℝ (leviCivitaConnection I_M M V (γ 0) U) Z := by ring
    _ = inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J (γ 0) Z) (TV (γ 0))) U -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J (γ 0) (slantTanOp I_M I_N hφ J (γ 0) Z)) (V (γ 0))) U := by
        linarith

/-- **Lemma 3.3 (ii)** (Eq. (3.4)):
For `Z ∈ 𝒟^θ_x`, `W` a differentiable section of `𝒟^θ` near `x`, and `V ∈ 𝒟^T_x`,
`g(∇_Z W, V) = csc² θ g(A_{FTW} V - A_{FW} JV, Z)`. -/
theorem inner_leviCivita_theta_theta_T (hK : J.IsKahlerStructure) {x : M}
    (hsin : Real.sin (gJ.slantAngle x) ≠ 0)
    {W : Π y : M, TangentSpace I_M y} (hW : MDiffAt (T% W) x)
    (hWTheta : ∀ᶠ y in 𝓝 x, W y ∈ gJ.distTheta y) (hθ : MDiffAt gJ.slantAngle x)
    {Z V : TangentSpace I_M x} (hV : V ∈ gJ.distT x) :
    inner ℝ (leviCivitaConnection I_M M W x Z) V =
      (Real.sin (gJ.slantAngle x) ^ 2)⁻¹ *
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x (W x))) V -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (W x)) (slantTanOp I_M I_N hφ J x V)) Z := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x Z
  have hs_nhds : geodesicInterval I_M M x Z ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x Z) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_M M x Z = γ
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x Z
  rcases hγ0 with rfl
  let TW : Π y : M, TangentSpace I_M y := fun y ↦ slantTanOp I_M I_N hφ J y (W y)
  have hTW_diff : MDiffAt (T% TW) (γ 0) := mdifferentiableAt_slantTanOp_apply hφ J hW
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hW Z V hγ_def.symm
  rw [← gJ.mfderiv_slantTanOp_of_mem_distT hV] at h0
  have hsplit : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (W (γ r)))) =
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r)) +
        slantNormOp I_M I_N hφ J (γ r) (W (γ r))) :=
    funext fun r ↦ (mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ r) (W (γ r))).symm
  rw [hsplit,
    alongCurve_add (leviCivitaConnection I_N N) (φ ∘ γ) _ _
      (differentiableAt_sectionCoord (φ ∘ γ) (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r)))
        ((mdifferentiableAt_totalSpace_mfderiv hφ hTW_diff).comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0)))
      (differentiableAt_sectionCoord (φ ∘ γ)
        (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (W (γ r)))
        ((mdifferentiableAt_slantNormOp_apply hφ J hW).comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0))),
    inner_add_left] at h0
  have h_norm : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (W (γ r))) 0)
      (mfderiv I_M I_N φ (γ 0) (slantTanOp I_M I_N hφ J (γ 0) V)) =
      -inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
        (slantNormOp I_M I_N hφ J (γ 0) (W (γ 0))) (slantTanOp I_M I_N hφ J (γ 0) V)) Z := by
    rw [inner_alongCurve_slantNormOp_tangent hφ J hW Z _ hγ_def.symm,
      shapeOperator_selfAdjoint I_M I_N _ _ Z (slantTanOp I_M I_N hφ J (γ 0) V),
      real_inner_comm]
  have h_tan : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r))) 0)
      (mfderiv I_M I_N φ (γ 0) (slantTanOp I_M I_N hφ J (γ 0) V)) =
      Real.cos (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) V +
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (slantNormOp I_M I_N hφ J (γ 0) (TW (γ 0))) V) Z := by
    rw [gJ.mfderiv_slantTanOp_of_mem_distT hV,
      ← hK.isRiemannianHermitian.inner_apply (φ (γ 0))]
    change inner ℝ (J ((φ ∘ γ) 0) (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r))) 0))
      (J (φ (γ 0)) (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) V))) = _
    rw [← alongCurve_J_apply (I_N := I_N) (η := φ ∘ γ)
        (W := fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r))) hK
        ((mdifferentiableAt_totalSpace_mfderiv hφ hTW_diff).comp 0 hγ_diff),
      J.apply_apply, inner_neg_right,
      alongCurve_congr _ _ _ (by
        filter_upwards with r
        exact (mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ r) (TW (γ r))).symm),
      alongCurve_add (leviCivitaConnection I_N N) (φ ∘ γ) _ _
        (differentiableAt_sectionCoord (φ ∘ γ)
          (fun r ↦ mfderiv I_M I_N φ (γ r) (slantTanOp I_M I_N hφ J (γ r) (TW (γ r))))
          ((mdifferentiableAt_totalSpace_mfderiv hφ
            (mdifferentiableAt_slantTanOp_apply hφ J hTW_diff)).comp 0 hγ_diff)
          (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0)))
        (differentiableAt_sectionCoord (φ ∘ γ)
          (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (TW (γ r)))
          ((mdifferentiableAt_slantNormOp_apply hφ J hTW_diff).comp 0 hγ_diff)
          (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0))),
      inner_add_left,
      inner_alongCurve_slantNormOp_tangent hφ J hTW_diff Z V hγ_def.symm,
      inner_alongCurve_mfderiv_tangent hφ
        (mdifferentiableAt_slantTanOp_apply hφ J hTW_diff) Z V hγ_def.symm,
      shapeOperator_selfAdjoint I_M I_N _ _ Z V,
      real_inner_comm (shapeOperator I_M I_N _ _ V) Z,
      gJ.inner_leviCivita_slantTanOp_slantTanOp_of_orthogonal hW hWTheta hθ Z V
        (by
          rw [real_inner_comm]
          exact gJ.orthogonal_T_theta (γ 0) V (W (γ 0)) hV hWTheta.self_of_nhds)]
    ring
  rw [h_tan, h_norm] at h0
  have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle (γ 0))
  have hsin2 : Real.sin (gJ.slantAngle (γ 0)) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  rw [inner_sub_left (𝕜 := ℝ)]
  apply mul_left_cancel₀ hsin2
  rw [mul_inv_cancel_left₀ hsin2]
  calc Real.sin (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) V
      = (1 - Real.cos (gJ.slantAngle (γ 0)) ^ 2) *
          inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) V := by
        rw [← hsc]; ring
    _ = inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) V -
          Real.cos (gJ.slantAngle (γ 0)) ^ 2 *
            inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) V := by ring
    _ = inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J (γ 0) (TW (γ 0))) V) Z -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J (γ 0) (W (γ 0)))
            (slantTanOp I_M I_N hφ J (γ 0) V)) Z := by
        linarith

end BoundarylessAndT2

end Lemma31

end GeneralizedJInducedOrderOne

end GeneralizedJInduced

end Papers.arxiv_1611_08469

end
