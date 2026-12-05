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

public import Papers.arxiv_1608_05340.CanonicalSymplectic
public import Papers.arxiv_1608_05340.CanonicalVariables
public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.RelativisticKinematics
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Observable Matrix `ℳ` and Symplectic Canonicality of `SU(1,1)` Actions

Formalization of the observable matrix `ℳ`, its `SU(1,1)` conjugation action `ℳ ↦ U ℳ U†`,
Casimir preservation `det(U ℳ U†) = C`, exact invariance of the upper-sheet hyperboloid
symplectic 2-form `(C + X² + Y²)⁻¹/² dX ∧ dY`, and local symplectic lifts onto
`admissibleOffAxisOpens` preserving `darbouxTwoFormOffAxis` and `wpTwoFormOffAxis`
(`RieSurfKin.tex:495-512`) of Nazarenko & Kulinich (`arXiv:1608.05340`), under standard
Lean axioms.

## Main declarations

* Observable matrix & `SU(1,1)` action: `observableMatrix`, `observableMatrixOffAxis`,
  `isHermitian_observableMatrix`, `det_observableMatrix`, `det_observableMatrixOffAxis`,
  `boostLieGen_anticomm_observableMatrix`, `su11ActionMatrix`, `su11ActionMatrix_one`,
  `su11ActionMatrix_mul`, `su11ActionMatrix_det`, `su11ActionMatrix_observableMatrix`.
* Hyperboloid symplectic form & `SU(1,1)` canonicality: `hyperboloidSet`, `hyperboloidOpen`,
  `hyperboloidAreaForm`, `hyperboloidAreaForm_isSymplectic`, `su11HyperboloidMap`,
  `mpullback_su11HyperboloidMap_hyperboloidAreaForm`.
* Local canonical lifts to parameter space: `offAxisCasimirSet`, `offAxisCasimirOpen`,
  `offAxisCasimirIncl`, `toHyperboloid`, `mpullback_toHyperboloid_hyperboloidAreaForm`,
  `fderivEquiv_toHyperboloidCoord`, `exists_local_su11_lift_mpullback`.

## Source correspondence

* `RieSurfKin.tex:495-512`: observable matrix `ℳ`, Casimir `det ℳ = J₀² - J_+ J_- = C`,
  `U ℳ U†` conjugation action, Casimir conservation `det(U ℳ U†) = C`, and symplectic
  canonicality of `SU(1,1)` transformations.
-/

public section

noncomputable section

open Complex Real Set TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_1608_05340

/-! ### 1. Observable Matrix `ℳ` and `SU(1,1)` Conjugation Action -/

section ObservableMatrixAction

/-- The `2 × 2` Hermitian observable matrix
`ℳ = !![J₀, X - i Y; X + i Y, J₀]` (`RieSurfKin.tex`, eq. (32)). -/
def observableMatrix (J₀ X Y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(J₀ : ℂ), (X : ℂ) - Complex.I * (Y : ℂ); (X : ℂ) + Complex.I * (Y : ℂ), (J₀ : ℂ)]

theorem observableMatrix_def (J₀ X Y : ℝ) :
    observableMatrix J₀ X Y =
      !![(J₀ : ℂ), (X : ℂ) - Complex.I * (Y : ℂ);
         (X : ℂ) + Complex.I * (Y : ℂ), (J₀ : ℂ)] := by rfl

/-- Observable matrix evaluated on `admissibleOffAxisOpens` (`RieSurfKin.tex`, eq. (32)). -/
def observableMatrixOffAxis (C : ℝ) (x : admissibleOffAxisOpens) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(JForm x : ℂ), jPlus C x; jMinus C x, (JForm x : ℂ)]

theorem observableMatrixOffAxis_def (C : ℝ) (x : admissibleOffAxisOpens) :
    observableMatrixOffAxis C x = !![(JForm x : ℂ), jPlus C x; jMinus C x, (JForm x : ℂ)] := by
  rfl

theorem observableMatrixOffAxis_eq (C : ℝ) (x : admissibleOffAxisOpens) :
    observableMatrixOffAxis C x =
      observableMatrix (JForm x) (boostObservableX C x) (boostHamiltonian C x) := by
  rw [observableMatrixOffAxis_def, observableMatrix_def,
    jPlus_eq_X_sub_I_H, jMinus_eq_X_add_I_H]

theorem isHermitian_observableMatrix (J₀ X Y : ℝ) :
    (observableMatrix J₀ X Y).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [observableMatrix_def, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem isHermitian_observableMatrixOffAxis (C : ℝ) (x : admissibleOffAxisOpens) :
    (observableMatrixOffAxis C x).IsHermitian := by
  rw [observableMatrixOffAxis_eq]
  exact isHermitian_observableMatrix _ _ _

/-- Determinant identity `det ℳ = J₀² - X² - Y²`. -/
theorem det_observableMatrix (J₀ X Y : ℝ) :
    (observableMatrix J₀ X Y).det = ((J₀ ^ 2 - X ^ 2 - Y ^ 2 : ℝ) : ℂ) := by
  rw [observableMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  calc (J₀ : ℂ) * J₀ - ((X : ℂ) - Complex.I * Y) * (X + Complex.I * Y)
      = (J₀ : ℂ) ^ 2 - (X : ℂ) ^ 2 + Complex.I ^ 2 * (Y : ℂ) ^ 2 := by ring
    _ = (J₀ : ℂ) ^ 2 - (X : ℂ) ^ 2 - (Y : ℂ) ^ 2 := by rw [Complex.I_sq]; ring

/-- Casimir determinant identity `det ℳ = J₀² - J_+ J_- = C` (`RieSurfKin.tex:508`, eq. (32)). -/
theorem det_observableMatrixOffAxis {C : ℝ} {x : admissibleOffAxisOpens} (hC : C ≤ JForm x ^ 2) :
    (observableMatrixOffAxis C x).det = (C : ℂ) := by
  rw [observableMatrixOffAxis_eq, det_observableMatrix, casimir_boost_sq hC]

theorem boostLieGen_anticomm_observableMatrix (J₀ X Y : ℝ) :
    boostLieGen * observableMatrix J₀ X Y + observableMatrix J₀ X Y * boostLieGenᴴ =
      observableMatrix X J₀ 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [boostLieGen_def, observableMatrix_def] <;>
    ring

/-- Conjugation action `ℳ ↦ U ℳ U†` of `U ∈ SU(1,1)` on `2 × 2` matrices
(`RieSurfKin.tex`, line 510). -/
def su11ActionMatrix (U : SU11) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U.toMatrix * M * U.toMatrixᴴ

theorem su11ActionMatrix_def (U : SU11) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    su11ActionMatrix U M = U.toMatrix * M * U.toMatrixᴴ := by rfl

theorem su11ActionMatrix_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    su11ActionMatrix 1 M = M := by
  rw [su11ActionMatrix_def, SU11.toMatrix_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem su11ActionMatrix_mul (U V : SU11) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    su11ActionMatrix (U * V) M = su11ActionMatrix U (su11ActionMatrix V M) := by
  rw [su11ActionMatrix_def, su11ActionMatrix_def, su11ActionMatrix_def,
    SU11.toMatrix_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Casimir conservation `det(U ℳ U†) = det ℳ` (`RieSurfKin.tex`, line 511). -/
theorem su11ActionMatrix_det (U : SU11) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (su11ActionMatrix U M).det = M.det := by
  rw [su11ActionMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    U.det_toMatrix, star_one, one_mul, mul_one]

theorem isHermitian_su11ActionMatrix {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (U : SU11) : (su11ActionMatrix U M).IsHermitian := by
  rw [Matrix.IsHermitian, su11ActionMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]

/-- Transformed time-like component `J₀'` under `U ∈ SU(1,1)`. -/
def su11TransJ0 (U : SU11) (J₀ X Y : ℝ) : ℝ :=
  (Complex.normSq U.u + Complex.normSq U.v) * J₀ +
    2 * (star U.u * U.v * ((X : ℂ) + Complex.I * (Y : ℂ))).re

theorem su11TransJ0_def (U : SU11) (J₀ X Y : ℝ) :
    su11TransJ0 U J₀ X Y = (Complex.normSq U.u + Complex.normSq U.v) * J₀ +
      2 * (star U.u * U.v * ((X : ℂ) + Complex.I * (Y : ℂ))).re := by rfl

/-- Complex lower-left entry `X' + i Y'` of `U ℳ U†`. -/
def su11TransZ (U : SU11) (J₀ X Y : ℝ) : ℂ :=
  2 * star U.u * star U.v * (J₀ : ℂ) +
    (star U.u) ^ 2 * ((X : ℂ) + Complex.I * (Y : ℂ)) +
    (star U.v) ^ 2 * ((X : ℂ) - Complex.I * (Y : ℂ))

theorem su11TransZ_def (U : SU11) (J₀ X Y : ℝ) :
    su11TransZ U J₀ X Y = 2 * star U.u * star U.v * (J₀ : ℂ) +
      (star U.u) ^ 2 * ((X : ℂ) + Complex.I * (Y : ℂ)) +
      (star U.v) ^ 2 * ((X : ℂ) - Complex.I * (Y : ℂ)) := by rfl

/-- Transformed boost coordinate `X'` under `U ∈ SU(1,1)`. -/
def su11TransX (U : SU11) (J₀ X Y : ℝ) : ℝ := (su11TransZ U J₀ X Y).re

/-- Transformed Hamiltonian coordinate `Y'` under `U ∈ SU(1,1)`. -/
def su11TransY (U : SU11) (J₀ X Y : ℝ) : ℝ := (su11TransZ U J₀ X Y).im

theorem su11TransX_def (U : SU11) (J₀ X Y : ℝ) :
    su11TransX U J₀ X Y = (su11TransZ U J₀ X Y).re := by rfl

theorem su11TransY_def (U : SU11) (J₀ X Y : ℝ) :
    su11TransY U J₀ X Y = (su11TransZ U J₀ X Y).im := by rfl

private lemma su11TransZ_eq (U : SU11) (J₀ X Y : ℝ) :
    ((su11TransX U J₀ X Y : ℂ) + Complex.I * (su11TransY U J₀ X Y : ℂ)) =
      su11TransZ U J₀ X Y := by
  rw [su11TransX_def, su11TransY_def, mul_comm Complex.I, Complex.re_add_im]

private lemma star_su11TransZ_eq (U : SU11) (J₀ X Y : ℝ) :
    ((su11TransX U J₀ X Y : ℂ) - Complex.I * (su11TransY U J₀ X Y : ℂ)) =
      star (su11TransZ U J₀ X Y) := by
  apply Complex.ext
  · simp [su11TransX_def, su11TransY_def]
  · simp [su11TransX_def, su11TransY_def]

/-- Explicit matrix formula for `U ℳ U†` preserving the `observableMatrix` shape. -/
theorem su11ActionMatrix_observableMatrix (U : SU11) (J₀ X Y : ℝ) :
    su11ActionMatrix U (observableMatrix J₀ X Y) =
      observableMatrix (su11TransJ0 U J₀ X Y) (su11TransX U J₀ X Y) (su11TransY U J₀ X Y) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (su11ActionMatrix U (observableMatrix J₀ X Y)) 0 0 = (su11TransJ0 U J₀ X Y : ℂ)
    simp only [su11ActionMatrix_def, observableMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, SU11.toMatrix_00, SU11.toMatrix_01,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [su11TransJ0_def]
    apply Complex.ext
    · simp [Complex.normSq_apply]; ring
    · simp; ring
  · change (su11ActionMatrix U (observableMatrix J₀ X Y)) 0 1 =
      (su11TransX U J₀ X Y : ℂ) - Complex.I * (su11TransY U J₀ X Y : ℂ)
    rw [star_su11TransZ_eq]
    simp only [su11ActionMatrix_def, observableMatrix_def, su11TransZ_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, SU11.toMatrix_00, SU11.toMatrix_01,
      SU11.toMatrix_10, SU11.toMatrix_11, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_add, star_mul, star_sub, star_pow,
      Complex.star_def]
    simp [Complex.conj_I, map_ofNat]; ring
  · change (su11ActionMatrix U (observableMatrix J₀ X Y)) 1 0 =
      (su11TransX U J₀ X Y : ℂ) + Complex.I * (su11TransY U J₀ X Y : ℂ)
    rw [su11TransZ_eq]
    simp only [su11ActionMatrix_def, observableMatrix_def, su11TransZ_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, SU11.toMatrix_00, SU11.toMatrix_01,
      SU11.toMatrix_10, SU11.toMatrix_11, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · change (su11ActionMatrix U (observableMatrix J₀ X Y)) 1 1 = (su11TransJ0 U J₀ X Y : ℂ)
    simp only [su11ActionMatrix_def, observableMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, SU11.toMatrix_10, SU11.toMatrix_11, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_star]
    rw [su11TransJ0_def]
    apply Complex.ext
    · simp [Complex.normSq_apply]; ring
    · simp; ring

theorem su11Trans_casimir_eq (U : SU11) (J₀ X Y : ℝ) :
    su11TransJ0 U J₀ X Y ^ 2 - su11TransX U J₀ X Y ^ 2 - su11TransY U J₀ X Y ^ 2 =
      J₀ ^ 2 - X ^ 2 - Y ^ 2 := by
  have h := congrArg Matrix.det (su11ActionMatrix_observableMatrix U J₀ X Y)
  rw [su11ActionMatrix_det, det_observableMatrix, det_observableMatrix] at h
  exact Complex.ofReal_injective h.symm

theorem su11TransJ0_pos {U : SU11} {C X Y : ℝ} (hC : 0 ≤ C) (hpos : 0 < C + X ^ 2 + Y ^ 2) :
    0 < su11TransJ0 U (Real.sqrt (C + X ^ 2 + Y ^ 2)) X Y := by
  set J₀ := Real.sqrt (C + X ^ 2 + Y ^ 2)
  have hJ₀_pos : 0 < J₀ := Real.sqrt_pos.mpr hpos
  have hJ₀_sq : J₀ ^ 2 = C + X ^ 2 + Y ^ 2 := Real.sq_sqrt hpos.le
  set Z : ℂ := (X : ℂ) + Complex.I * (Y : ℂ)
  have hZ_normSq : Complex.normSq Z = X ^ 2 + Y ^ 2 := by
    simp [Z, Complex.normSq_apply]; ring
  have hre_le : |(star U.u * U.v * Z).re| ^ 2 ≤ Complex.normSq (star U.u * U.v * Z) := by
    rw [sq_abs, Complex.normSq_apply]
    nlinarith [sq_nonneg (star U.u * U.v * Z).im]
  have hprod : Complex.normSq (star U.u * U.v * Z) =
      Complex.normSq U.u * Complex.normSq U.v * (X ^ 2 + Y ^ 2) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hZ_normSq]
  have hsub := U.norm_sq_sub
  have hsq_lt : (2 * |(star U.u * U.v * Z).re|) ^ 2 <
      ((Complex.normSq U.u + Complex.normSq U.v) * J₀) ^ 2 := by
    have h1 : (Complex.normSq U.u + Complex.normSq U.v) ^ 2 -
        4 * (Complex.normSq U.u * Complex.normSq U.v) = 1 := by
      linear_combination (Complex.normSq U.u - Complex.normSq U.v + 1) * hsub
    calc (2 * |(star U.u * U.v * Z).re|) ^ 2
        = 4 * |(star U.u * U.v * Z).re| ^ 2 := by ring
      _ ≤ 4 * (Complex.normSq U.u * Complex.normSq U.v * (X ^ 2 + Y ^ 2)) := by
          linarith [hre_le, hprod]
      _ ≤ 4 * (Complex.normSq U.u * Complex.normSq U.v * J₀ ^ 2) := by
          have hnn : 0 ≤ Complex.normSq U.u * Complex.normSq U.v :=
            mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
          nlinarith [hJ₀_sq, hC]
      _ = (4 * (Complex.normSq U.u * Complex.normSq U.v)) * J₀ ^ 2 := by ring
      _ < (Complex.normSq U.u + Complex.normSq U.v) ^ 2 * J₀ ^ 2 := by
          nlinarith [h1, sq_pos_of_pos hJ₀_pos]
      _ = ((Complex.normSq U.u + Complex.normSq U.v) * J₀) ^ 2 := by ring
  have hcoef_pos : 0 < (Complex.normSq U.u + Complex.normSq U.v) * J₀ := by
    have h_u_pos : 0 < Complex.normSq U.u := by linarith [Complex.normSq_nonneg U.v, hsub]
    exact mul_pos (add_pos_of_pos_of_nonneg h_u_pos (Complex.normSq_nonneg U.v)) hJ₀_pos
  have habs : 2 * |(star U.u * U.v * Z).re| < (Complex.normSq U.u + Complex.normSq U.v) * J₀ := by
    nlinarith [abs_nonneg (star U.u * U.v * Z).re]
  rw [su11TransJ0_def]
  change 0 < (Complex.normSq U.u + Complex.normSq U.v) * J₀ + 2 * (star U.u * U.v * Z).re
  linarith [le_abs_self (star U.u * U.v * Z).re, neg_le_abs (star U.u * U.v * Z).re]

end ObservableMatrixAction

/-! ### 2. Hyperboloid Symplectic Form and `SU(1,1)` Invariance -/

section HyperboloidSymplectic

/-- Coordinate domain `{(X, Y) ∈ ℝ² | 0 < C + X² + Y²}` of the upper-sheet hyperboloid
`J₀ = √(C + X² + Y²) > 0`. -/
def hyperboloidSet (C : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < C + p.1 ^ 2 + p.2 ^ 2}

theorem mem_hyperboloidSet_iff {C : ℝ} {p : ℝ × ℝ} :
    p ∈ hyperboloidSet C ↔ 0 < C + p.1 ^ 2 + p.2 ^ 2 := by rfl

theorem isOpen_hyperboloidSet (C : ℝ) : IsOpen (hyperboloidSet C) :=
  isOpen_lt continuous_const ((continuous_const.add (continuous_fst.pow 2)).add
    (continuous_snd.pow 2))

/-- Smooth open 2-manifold `{(X, Y) | 0 < C + X² + Y²}` carrying the hyperboloid sheet. -/
def hyperboloidOpen (C : ℝ) : Opens (ℝ × ℝ) := ⟨hyperboloidSet C, isOpen_hyperboloidSet C⟩

@[simp]
theorem mem_hyperboloidOpen_iff {C : ℝ} {p : ℝ × ℝ} :
    p ∈ hyperboloidOpen C ↔ 0 < C + p.1 ^ 2 + p.2 ^ 2 := by rfl

private def tangentVecOpen {U : Opens (ℝ × ℝ)} (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p ≃L[ℝ] ℝ × ℝ :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).trans
    (NormedSpace.fromTangentSpace p.1)

private lemma tangentVecOpen_apply {U : Opens (ℝ × ℝ)} (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentVecOpen p v =
      NormedSpace.fromTangentSpace p.1 (TauCeti.Manifold.tangentSpaceOpenEquiv p v) := by
  rfl

private lemma tangentVecOpen_mfderiv_comp_val {U V : Opens (ℝ × ℝ)}
    {f : U → V} (A : ℝ × ℝ → ℝ × ℝ)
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
  have h1' : (NormedSpace.fromTangentSpace (f x).1)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (f x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f x u)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A x.1)
        (TauCeti.Manifold.tangentSpaceOpenEquiv x u) := by
    rw [NormedSpace.fromTangentSpace_apply]
    exact h1
  rw [tangentVecOpen_apply, h1', h2, tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]

private noncomputable def hyperboloidInvJ0Fun (C : ℝ) :
    C^∞⟮𝓘(ℝ, ℝ × ℝ), hyperboloidOpen C; ℝ⟯ :=
  ⟨fun p : hyperboloidOpen C ↦ (Real.sqrt (C + p.1.1 ^ 2 + p.1.2 ^ 2))⁻¹, fun p ↦ by
    have hcd : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ ↦ (Real.sqrt (C + q.1 ^ 2 + q.2 ^ 2))⁻¹) p.1 := by
      have hp : 0 < C + p.1.1 ^ 2 + p.1.2 ^ 2 := p.2
      fun_prop (disch := positivity)
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hcd)⟩

/-- Canonical invariant symplectic 2-form `(C + X² + Y²)⁻¹/² dX ∧ dY` on `hyperboloidOpen C`. -/
def hyperboloidAreaForm (C : ℝ) : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (hyperboloidOpen C) :=
  TauCeti.SmoothForm.funSMulₗ (hyperboloidInvJ0Fun C) (openAreaTwoForm (hyperboloidOpen C))

theorem hyperboloidAreaForm_eval₂ (C : ℝ) (p : hyperboloidOpen C)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    TauCeti.SmoothBundleForm.eval₂ (hyperboloidAreaForm C) p v w =
      (Real.sqrt (C + p.1.1 ^ 2 + p.1.2 ^ 2))⁻¹ *
        ((TauCeti.Manifold.tangentSpaceOpenEquiv p v).1 *
            (TauCeti.Manifold.tangentSpaceOpenEquiv p w).2 -
          (TauCeti.Manifold.tangentSpaceOpenEquiv p w).1 *
            (TauCeti.Manifold.tangentSpaceOpenEquiv p v).2) := by
  rw [hyperboloidAreaForm, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.coe_funSMulₗ]
  have hval : hyperboloidInvJ0Fun C p = (Real.sqrt (C + p.1.1 ^ 2 + p.1.2 ^ 2))⁻¹ := rfl
  rw [ContinuousAlternatingMap.smul_apply, hval, smul_eq_mul,
    ← TauCeti.SmoothBundleForm.eval₂_apply, openAreaTwoForm_eval₂]

theorem hyperboloidAreaForm_isSymplectic (C : ℝ) : (hyperboloidAreaForm C).IsSymplectic := by
  refine ⟨TauCeti.SmoothForm.isClosed_of_finrank_le
    (by simp [Module.finrank_prod, Module.finrank_self]) _, ?_⟩
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro p v hv
  have hden : (Real.sqrt (C + p.1.1 ^ 2 + p.1.2 ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr p.2).ne'
  have hto (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      TauCeti.Manifold.tangentSpaceOpenEquiv p u = tangentVecOpen p u := by
    rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
  have h1 := hv ((tangentVecOpen p).symm (0, 1))
  rw [hyperboloidAreaForm_eval₂, hto, hto, ContinuousLinearEquiv.apply_symm_apply] at h1
  dsimp only at h1
  rw [mul_one, zero_mul, sub_zero] at h1
  have h2 := hv ((tangentVecOpen p).symm (1, 0))
  rw [hyperboloidAreaForm_eval₂, hto, hto, ContinuousLinearEquiv.apply_symm_apply] at h2
  dsimp only at h2
  rw [mul_zero, one_mul, zero_sub, mul_neg, neg_eq_zero] at h2
  apply (tangentVecOpen p).injective
  rw [map_zero]
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hden) ((mul_eq_zero.mp h2).resolve_left hden)

/-- Ambient smooth coordinate map `(X, Y) ↦ (X', Y')` induced by `U ∈ SU(1,1)`
on `hyperboloidOpen C`. -/
def su11HyperboloidCoord (C : ℝ) (U : SU11) (q : ℝ × ℝ) : ℝ × ℝ :=
  let J₀ := Real.sqrt (C + q.1 ^ 2 + q.2 ^ 2)
  (su11TransX U J₀ q.1 q.2, su11TransY U J₀ q.1 q.2)

theorem su11HyperboloidCoord_def (C : ℝ) (U : SU11) (q : ℝ × ℝ) :
    su11HyperboloidCoord C U q =
      (su11TransX U (Real.sqrt (C + q.1 ^ 2 + q.2 ^ 2)) q.1 q.2,
       su11TransY U (Real.sqrt (C + q.1 ^ 2 + q.2 ^ 2)) q.1 q.2) := by rfl

theorem su11HyperboloidCoord_mem {C : ℝ} (hC : 0 ≤ C) (U : SU11) {q : ℝ × ℝ}
    (hq : q ∈ hyperboloidOpen C) :
    su11HyperboloidCoord C U q ∈ hyperboloidOpen C := by
  have hJ := su11TransJ0_pos (U := U) hC hq
  have hcas := su11Trans_casimir_eq U (Real.sqrt (C + q.1 ^ 2 + q.2 ^ 2)) q.1 q.2
  rw [Real.sq_sqrt hq.le] at hcas
  have hcas' : su11TransJ0 U (Real.sqrt (C + q.1 ^ 2 + q.2 ^ 2)) q.1 q.2 ^ 2 =
      C + (su11HyperboloidCoord C U q).1 ^ 2 + (su11HyperboloidCoord C U q).2 ^ 2 := by
    rw [su11HyperboloidCoord_def]
    linarith
  rw [mem_hyperboloidOpen_iff, ← hcas']
  exact sq_pos_of_pos hJ

/-- Smooth `SU(1,1)` transformation on `hyperboloidOpen C` (`C ≥ 0`). -/
def su11HyperboloidMap (C : ℝ) (hC : 0 ≤ C) (U : SU11)
    (p : hyperboloidOpen C) : hyperboloidOpen C :=
  ⟨su11HyperboloidCoord C U p.1, su11HyperboloidCoord_mem hC U p.2⟩

@[simp]
theorem su11HyperboloidMap_coe {C : ℝ} (hC : 0 ≤ C) (U : SU11) (p : hyperboloidOpen C) :
    (su11HyperboloidMap C hC U p : ℝ × ℝ) = su11HyperboloidCoord C U p.1 := by rfl

private def a00 (U : SU11) : ℝ := Complex.normSq U.u + Complex.normSq U.v
private def a01 (U : SU11) : ℝ := 2 * (star U.u * U.v).re
private def a02 (U : SU11) : ℝ := -2 * (star U.u * U.v).im
private def a10 (U : SU11) : ℝ := 2 * (star U.u * star U.v).re
private def a11 (U : SU11) : ℝ := ((star U.u) ^ 2 + (star U.v) ^ 2).re
private def a12 (U : SU11) : ℝ := -((star U.u) ^ 2 - (star U.v) ^ 2).im
private def a20 (U : SU11) : ℝ := 2 * (star U.u * star U.v).im
private def a21 (U : SU11) : ℝ := ((star U.u) ^ 2 + (star U.v) ^ 2).im
private def a22 (U : SU11) : ℝ := ((star U.u) ^ 2 - (star U.v) ^ 2).re

private lemma su11TransJ0_lin (U : SU11) (J₀ X Y : ℝ) :
    su11TransJ0 U J₀ X Y = a00 U * J₀ + a01 U * X + a02 U * Y := by
  rw [su11TransJ0_def, a00, a01, a02]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, Complex.mul_im]
  ring

private lemma su11TransX_lin (U : SU11) (J₀ X Y : ℝ) :
    su11TransX U J₀ X Y = a10 U * J₀ + a11 U * X + a12 U * Y := by
  rw [su11TransX_def, su11TransZ_def, a10, a11, a12]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma su11TransY_lin (U : SU11) (J₀ X Y : ℝ) :
    su11TransY U J₀ X Y = a20 U * J₀ + a21 U * X + a22 U * Y := by
  rw [su11TransY_def, su11TransZ_def, a20, a21, a22]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_im, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma lorentz_cofactor_00 (U : SU11) : a11 U * a22 U - a12 U * a21 U = a00 U := by
  have hsub := U.norm_sq_sub
  rw [Complex.normSq_apply, Complex.normSq_apply] at hsub
  simp only [a00, a11, a12, a21, a22, Complex.normSq_apply, pow_two, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im] at hsub ⊢
  linear_combination (U.u.re ^ 2 + U.u.im ^ 2 + U.v.re ^ 2 + U.v.im ^ 2) * hsub

private lemma lorentz_cofactor_01 (U : SU11) : a10 U * a22 U - a12 U * a20 U = a01 U := by
  have hsub := U.norm_sq_sub
  rw [Complex.normSq_apply, Complex.normSq_apply] at hsub
  simp only [a01, a10, a12, a20, a22, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, pow_two, Complex.star_def, Complex.conj_re, Complex.conj_im] at hsub ⊢
  linear_combination (2 * (U.u.re * U.v.re + U.u.im * U.v.im)) * hsub

private lemma lorentz_cofactor_02 (U : SU11) : a11 U * a20 U - a10 U * a21 U = a02 U := by
  have hsub := U.norm_sq_sub
  rw [Complex.normSq_apply, Complex.normSq_apply] at hsub
  simp only [a02, a10, a11, a20, a21, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, pow_two, Complex.star_def, Complex.conj_re, Complex.conj_im] at hsub ⊢
  linear_combination (-2 * (U.u.re * U.v.im - U.u.im * U.v.re)) * hsub

theorem contDiffAt_su11HyperboloidCoord {C : ℝ} (U : SU11) {q : ℝ × ℝ}
    (hq : q ∈ hyperboloidOpen C) :
    ContDiffAt ℝ ∞ (su11HyperboloidCoord C U) q := by
  have hp : 0 < C + q.1 ^ 2 + q.2 ^ 2 := hq
  have hJ : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.sqrt (C + z.1 ^ 2 + z.2 ^ 2)) q := by
    fun_prop (disch := positivity)
  have hx : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ ↦ su11TransX U (Real.sqrt (C + z.1 ^ 2 + z.2 ^ 2)) z.1 z.2) q := by
    simp_rw [su11TransX_lin]
    fun_prop
  have hy : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ ↦ su11TransY U (Real.sqrt (C + z.1 ^ 2 + z.2 ^ 2)) z.1 z.2) q := by
    simp_rw [su11TransY_lin]
    fun_prop
  exact hx.prodMk hy

theorem contMDiff_su11HyperboloidMap (C : ℝ) (hC : 0 ≤ C) (U : SU11) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (su11HyperboloidMap C hC U) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro p
  exact (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_su11HyperboloidCoord U p.2)).comp p
    (contMDiff_subtype_val p)

private lemma hasFDerivAt_su11HyperboloidCoord (C : ℝ) (U : SU11) {q : ℝ × ℝ}
    (hq : q ∈ hyperboloidOpen C) :
    let J₀ := Real.sqrt (C + q.1 ^ 2 + q.2 ^ 2)
    HasFDerivAt (su11HyperboloidCoord C U)
      ((((a10 U * (q.1 / J₀) + a11 U) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (a10 U * (q.2 / J₀) + a12 U) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((a20 U * (q.1 / J₀) + a21 U) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (a20 U * (q.2 / J₀) + a22 U) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  intro J₀
  have hpos : 0 < C + q.1 ^ 2 + q.2 ^ 2 := hq
  have hrad : HasFDerivAt (fun z : ℝ × ℝ ↦ C + z.1 ^ 2 + z.2 ^ 2)
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2).const_add C
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
    convert h1.add h2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_eq_mul]
  have hJ : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (C + z.1 ^ 2 + z.2 ^ 2))
      ((q.1 / J₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.2 / J₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    convert hrad.sqrt hpos.ne' using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [J₀, smul_eq_mul]; ring
  have hx : HasFDerivAt
      (fun z : ℝ × ℝ ↦ su11TransX U (Real.sqrt (C + z.1 ^ 2 + z.2 ^ 2)) z.1 z.2)
      ((a10 U * (q.1 / J₀) + a11 U) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a10 U * (q.2 / J₀) + a12 U) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simp_rw [su11TransX_lin]
    convert (((hJ.const_mul (a10 U)).add (hasFDerivAt_fst.const_mul (a11 U))).add
      (hasFDerivAt_snd.const_mul (a12 U))) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_eq_mul]; ring
  have hy : HasFDerivAt
      (fun z : ℝ × ℝ ↦ su11TransY U (Real.sqrt (C + z.1 ^ 2 + z.2 ^ 2)) z.1 z.2)
      ((a20 U * (q.1 / J₀) + a21 U) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a20 U * (q.2 / J₀) + a22 U) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simp_rw [su11TransY_lin]
    convert (((hJ.const_mul (a20 U)).add (hasFDerivAt_fst.const_mul (a21 U))).add
      (hasFDerivAt_snd.const_mul (a22 U))) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_eq_mul]; ring
  exact hx.prodMk hy

/-- **Symplectic invariance on the hyperboloid (`RieSurfKin.tex:495-512`)**:
`(su11HyperboloidMap C hC U)^* ω_C = ω_C` for every `U ∈ SU(1,1)` and `C ≥ 0`. -/
theorem mpullback_su11HyperboloidMap_hyperboloidAreaForm (C : ℝ) (hC : 0 ≤ C) (U : SU11) :
    TauCeti.SmoothForm.mpullback (su11HyperboloidMap C hC U)
        (contMDiff_su11HyperboloidMap C hC U) (hyperboloidAreaForm C) =
      hyperboloidAreaForm C := by
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro p v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, hyperboloidAreaForm_eval₂, hyperboloidAreaForm_eval₂]
  set J₀ := Real.sqrt (C + p.1.1 ^ 2 + p.1.2 ^ 2)
  have hJ₀_pos : 0 < J₀ := Real.sqrt_pos.mpr p.2
  have hfd := hasFDerivAt_su11HyperboloidCoord C U p.2
  have hmd : ∀ u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p,
      tangentVecOpen (su11HyperboloidMap C hC U p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (su11HyperboloidMap C hC U) p u) =
        ((a10 U * (p.1.1 / J₀) + a11 U) * (tangentVecOpen p u).1 +
            (a10 U * (p.1.2 / J₀) + a12 U) * (tangentVecOpen p u).2,
          (a20 U * (p.1.1 / J₀) + a21 U) * (tangentVecOpen p u).1 +
            (a20 U * (p.1.2 / J₀) + a22 U) * (tangentVecOpen p u).2) := by
    intro u
    rw [tangentVecOpen_mfderiv_comp_val (su11HyperboloidCoord C U) rfl p u,
      hfd.fderiv]
    dsimp only [J₀]
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hJ' : Real.sqrt (C + (su11HyperboloidMap C hC U p : ℝ × ℝ).1 ^ 2 +
      (su11HyperboloidMap C hC U p : ℝ × ℝ).2 ^ 2) = su11TransJ0 U J₀ p.1.1 p.1.2 := by
    have hcas := su11Trans_casimir_eq U J₀ p.1.1 p.1.2
    have hJ0_sq : J₀ ^ 2 = C + p.1.1 ^ 2 + p.1.2 ^ 2 := Real.sq_sqrt p.2.le
    rw [hJ0_sq] at hcas
    have hpos' := su11TransJ0_pos (U := U) hC p.2
    change Real.sqrt (C + su11TransX U J₀ p.1.1 p.1.2 ^ 2 +
      su11TransY U J₀ p.1.1 p.1.2 ^ 2) = _
    rw [show C + su11TransX U J₀ p.1.1 p.1.2 ^ 2 + su11TransY U J₀ p.1.1 p.1.2 ^ 2 =
      su11TransJ0 U J₀ p.1.1 p.1.2 ^ 2 by linarith, Real.sqrt_sq hpos'.le]
  have hJ'_pos : 0 < su11TransJ0 U J₀ p.1.1 p.1.2 := su11TransJ0_pos (U := U) hC p.2
  have hdet : (a10 U * (p.1.1 / J₀) + a11 U) * (a20 U * (p.1.2 / J₀) + a22 U) -
      (a10 U * (p.1.2 / J₀) + a12 U) * (a20 U * (p.1.1 / J₀) + a21 U) =
      su11TransJ0 U J₀ p.1.1 p.1.2 / J₀ := by
    rw [su11TransJ0_lin, ← lorentz_cofactor_00 U, ← lorentz_cofactor_01 U, ← lorentz_cofactor_02 U]
    field_simp [hJ₀_pos.ne']
    ring
  have hto1 (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (su11HyperboloidMap C hC U p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (su11HyperboloidMap C hC U) p u) =
        tangentVecOpen (su11HyperboloidMap C hC U p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (su11HyperboloidMap C hC U) p u) := by
    rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
  have hto2 (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      TauCeti.Manifold.tangentSpaceOpenEquiv p u = tangentVecOpen p u := by
    rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
  rw [hto1 v, hto1 w, hmd v, hmd w, hJ', hto2 v, hto2 w]
  set v₁ := (tangentVecOpen p v).1
  set v₂ := (tangentVecOpen p v).2
  set w₁ := (tangentVecOpen p w).1
  set w₂ := (tangentVecOpen p w).2
  have hcross :
      ((a10 U * (p.1.1 / J₀) + a11 U) * v₁ + (a10 U * (p.1.2 / J₀) + a12 U) * v₂) *
          ((a20 U * (p.1.1 / J₀) + a21 U) * w₁ + (a20 U * (p.1.2 / J₀) + a22 U) * w₂) -
        ((a10 U * (p.1.1 / J₀) + a11 U) * w₁ + (a10 U * (p.1.2 / J₀) + a12 U) * w₂) *
          ((a20 U * (p.1.1 / J₀) + a21 U) * v₁ + (a20 U * (p.1.2 / J₀) + a22 U) * v₂) =
      (su11TransJ0 U J₀ p.1.1 p.1.2 / J₀) * (v₁ * w₂ - w₁ * v₂) := by
    rw [← hdet]; ring
  rw [hcross]
  field_simp [hJ'_pos.ne', hJ₀_pos.ne']

end HyperboloidSymplectic

/-! ### 3. Local Symplectic Lifts of `SU(1,1)` onto `admissibleOffAxisOpens` -/

section LocalCanonicalLift

/-- Off-axis open locus `{q ∈ admissibleOffAxisOpens | C < J(P(q))²}` supporting `√(J² - C)`. -/
def offAxisCasimirSet (C : ℝ) : Set (ℝ × ℝ) :=
  {q ∈ (admissibleOffAxisOpens : Set (ℝ × ℝ)) | C < actionJ (perimVal q.1 q.2) ^ 2}

theorem offAxisCasimirSet_def (C : ℝ) :
    offAxisCasimirSet C =
      {q ∈ (admissibleOffAxisOpens : Set (ℝ × ℝ)) | C < actionJ (perimVal q.1 q.2) ^ 2} := by
  rfl

theorem mem_offAxisCasimirSet_iff {C : ℝ} {q : ℝ × ℝ} :
    q ∈ offAxisCasimirSet C ↔
      q ∈ admissibleOffAxisOpens ∧ C < actionJ (perimVal q.1 q.2) ^ 2 := by
  rfl

theorem isOpen_offAxisCasimirSet (C : ℝ) : IsOpen (offAxisCasimirSet C) := by
  have hsub : IsOpen {x : admissibleOffAxisOpens | C < JForm x ^ 2} :=
    isOpen_lt continuous_const (JForm.contMDiff.continuous.pow 2)
  have himg := admissibleOffAxisOpens.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hsub
  convert himg using 1
  ext q
  simp only [mem_offAxisCasimirSet_iff, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨hq, hC⟩
    exact ⟨q, hq, by simpa [JForm_apply] using hC, rfl⟩
  · rintro ⟨y, hy, hC, rfl⟩
    exact ⟨hy, by simpa [JForm_apply] using hC⟩

/-- Smooth open submanifold `{q ∈ admissibleOffAxisOpens | C < J(P(q))²}`. -/
def offAxisCasimirOpen (C : ℝ) : Opens (ℝ × ℝ) :=
  ⟨offAxisCasimirSet C, isOpen_offAxisCasimirSet C⟩

@[simp]
theorem mem_offAxisCasimirOpen_iff {C : ℝ} {q : ℝ × ℝ} :
    q ∈ offAxisCasimirOpen C ↔
      q ∈ admissibleOffAxisOpens ∧ C < actionJ (perimVal q.1 q.2) ^ 2 := by rfl

theorem mem_offAxisCasimirOpen_zero (x : admissibleOffAxisOpens) :
    x.1 ∈ offAxisCasimirOpen 0 :=
  mem_offAxisCasimirOpen_iff.mpr
    ⟨x.2, by rw [← JForm_apply x]; exact sq_pos_of_pos (JForm_pos_offAxis x)⟩

/-- Canonical open inclusion `offAxisCasimirOpen C → admissibleOffAxisOpens`. -/
def offAxisCasimirIncl (C : ℝ) (x : offAxisCasimirOpen C) : admissibleOffAxisOpens :=
  ⟨x.1, (mem_offAxisCasimirOpen_iff.mp x.2).1⟩

@[simp]
theorem offAxisCasimirIncl_coe (C : ℝ) (x : offAxisCasimirOpen C) :
    (offAxisCasimirIncl C x : ℝ × ℝ) = x.1 := by rfl

theorem contMDiff_offAxisCasimirIncl (C : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (offAxisCasimirIncl C) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_subtype_val

/-- Ambient map `q ↦ (√(J(q)² - C) cos Φ(q), √(J(q)² - C) sin Φ(q))` sending parameter points
to the `(X, Y)` hyperboloid coordinates. -/
def toHyperboloidCoord (C : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (actionJ (perimVal q.1 q.2) ^ 2 - C) * Real.cos (anglePhi q.1 q.2),
   Real.sqrt (actionJ (perimVal q.1 q.2) ^ 2 - C) * Real.sin (anglePhi q.1 q.2))

theorem toHyperboloidCoord_def (C : ℝ) (q : ℝ × ℝ) :
    toHyperboloidCoord C q =
      (Real.sqrt (actionJ (perimVal q.1 q.2) ^ 2 - C) * Real.cos (anglePhi q.1 q.2),
       Real.sqrt (actionJ (perimVal q.1 q.2) ^ 2 - C) * Real.sin (anglePhi q.1 q.2)) := by rfl

theorem toHyperboloidCoord_mem {C : ℝ} {q : ℝ × ℝ} (hq : q ∈ offAxisCasimirOpen C) :
    toHyperboloidCoord C q ∈ hyperboloidOpen C := by
  have hq' := mem_offAxisCasimirOpen_iff.mp hq
  let x : admissibleOffAxisOpens := ⟨q, hq'.1⟩
  have hC : C < JForm x ^ 2 := by simpa [JForm_apply, x] using hq'.2
  have hcas := casimir_boost_sq hC.le
  rw [mem_hyperboloidOpen_iff, toHyperboloidCoord_def]
  dsimp only
  rw [← JForm_apply x, ← PhiForm_apply x, ← boostObservableX_def C x, ← boostHamiltonian_def C x]
  have hpos : 0 < JForm x ^ 2 := sq_pos_of_pos (JForm_pos_offAxis x)
  linarith

/-- Smooth map `(a, α) ↦ (X, Y)` from `offAxisCasimirOpen C` to `hyperboloidOpen C`. -/
def toHyperboloid (C : ℝ) (x : offAxisCasimirOpen C) : hyperboloidOpen C :=
  ⟨toHyperboloidCoord C x.1, toHyperboloidCoord_mem x.2⟩

@[simp]
theorem toHyperboloid_coe (C : ℝ) (x : offAxisCasimirOpen C) :
    (toHyperboloid C x : ℝ × ℝ) = toHyperboloidCoord C x.1 := by rfl

private lemma contDiffAt_actionJ_offAxis {q : ℝ × ℝ} (hq : q ∈ admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ actionJ (perimVal z.1 z.2)) q := by
  let x : admissibleOffAxisOpens := ⟨q, hq⟩
  have hcm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
      (fun y : admissibleOffAxisOpens ↦ actionJ (perimVal y.1.1 y.1.2)) x := by
    have heq : (fun y : admissibleOffAxisOpens ↦ actionJ (perimVal y.1.1 y.1.2)) = JForm :=
      funext fun y ↦ (JForm_apply y).symm
    rw [heq]
    exact JForm.contMDiff x
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_subtype_iff (U := admissibleOffAxisOpens)
      (f := fun z : ℝ × ℝ ↦ actionJ (perimVal z.1 z.2)) (x := x)).mp hcm)

private lemma contDiffAt_anglePhi_offAxis {q : ℝ × ℝ} (hq : q ∈ admissibleOffAxisOpens) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ anglePhi z.1 z.2) q := by
  let x : admissibleOffAxisOpens := ⟨q, hq⟩
  have hcm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
      (fun y : admissibleOffAxisOpens ↦ anglePhi y.1.1 y.1.2) x := by
    have heq : (fun y : admissibleOffAxisOpens ↦ anglePhi y.1.1 y.1.2) = PhiForm :=
      funext fun y ↦ (PhiForm_apply y).symm
    rw [heq]
    exact PhiForm.contMDiff x
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_subtype_iff (U := admissibleOffAxisOpens)
      (f := fun z : ℝ × ℝ ↦ anglePhi z.1 z.2) (x := x)).mp hcm)

theorem contDiffAt_toHyperboloidCoord {C : ℝ} {q : ℝ × ℝ} (hq : q ∈ offAxisCasimirOpen C) :
    ContDiffAt ℝ ∞ (toHyperboloidCoord C) q := by
  have hq' := mem_offAxisCasimirOpen_iff.mp hq
  have hJ := contDiffAt_actionJ_offAxis hq'.1
  have hΦ := contDiffAt_anglePhi_offAxis hq'.1
  have hC : 0 < actionJ (perimVal q.1 q.2) ^ 2 - C := sub_pos.mpr hq'.2
  have hX : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦
      Real.sqrt (actionJ (perimVal z.1 z.2) ^ 2 - C) * Real.cos (anglePhi z.1 z.2)) q := by
    fun_prop (disch := positivity)
  have hY : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦
      Real.sqrt (actionJ (perimVal z.1 z.2) ^ 2 - C) * Real.sin (anglePhi z.1 z.2)) q := by
    fun_prop (disch := positivity)
  exact (hX.prodMk hY).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ (toHyperboloidCoord_def C z).symm)

theorem contMDiff_toHyperboloid (C : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (toHyperboloid C) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro x
  exact (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_toHyperboloidCoord x.2)).comp x
    (contMDiff_subtype_val x)

private def hypPolar (C : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (z.1 ^ 2 - C) * Real.cos z.2, Real.sqrt (z.1 ^ 2 - C) * Real.sin z.2)

private lemma hasFDerivAt_hypPolar {C : ℝ} {z : ℝ × ℝ} (hz : C < z.1 ^ 2) :
    let S := Real.sqrt (z.1 ^ 2 - C)
    HasFDerivAt (hypPolar C)
      ((((z.1 / S * Real.cos z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(S * Real.sin z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((z.1 / S * Real.sin z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (S * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
  intro S
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2 - C)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hpow := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2
    convert hpow.sub_const C using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_eq_mul]
  have hsq : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt (w.1 ^ 2 - C))
      ((z.1 / S) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    convert h1.sqrt (sub_ne_zero.mpr hz.ne') using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [S, smul_eq_mul]; ring
  have hcos : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.cos w.2)
      ((-Real.sin z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).cos
    convert h using 1
  have hsin : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sin w.2)
      ((Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).sin
    convert h using 1
  have hx : HasFDerivAt (fun w : ℝ × ℝ ↦ (hypPolar C w).1)
      ((z.1 / S * Real.cos z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(S * Real.sin z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    change HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt (w.1 ^ 2 - C) * Real.cos w.2) _ z
    exact (hsq.mul hcos).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [S, smul_eq_mul]; ring)
  have hy : HasFDerivAt (fun w : ℝ × ℝ ↦ (hypPolar C w).2)
      ((z.1 / S * Real.sin z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (S * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    change HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt (w.1 ^ 2 - C) * Real.sin w.2) _ z
    exact (hsq.mul hsin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [S, smul_eq_mul]; ring)
  exact hx.prodMk hy

/-- Symplectic compatibility `(toHyperboloid C)^* ω_C = incl^* (dJ ∧ dΦ)`. -/
theorem mpullback_toHyperboloid_hyperboloidAreaForm (C : ℝ) :
    TauCeti.SmoothForm.mpullback (toHyperboloid C) (contMDiff_toHyperboloid C)
        (hyperboloidAreaForm C) =
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C) (contMDiff_offAxisCasimirIncl C)
        darbouxTwoFormOffAxis := by
  let g : offAxisCasimirOpen C → actionAngleOpen := toActionAngle ∘ offAxisCasimirIncl C
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g :=
    contMDiff_toActionAngle.comp (contMDiff_offAxisCasimirIncl C)
  have hstep : TauCeti.SmoothForm.mpullback g hg actionAngleDarboux =
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C) (contMDiff_offAxisCasimirIncl C)
        darbouxTwoFormOffAxis := by
    rw [← mpullback_toActionAngle_actionAngleDarboux, TauCeti.SmoothForm.mpullback_mpullback]
  rw [← hstep]
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro x v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SmoothForm.eval₂_mpullback,
    hyperboloidAreaForm_eval₂, actionAngleDarboux_def, openAreaTwoForm_eval₂]
  set y : admissibleOffAxisOpens := offAxisCasimirIncl C x
  set J : ℝ := JForm y
  set Φ : ℝ := PhiForm y
  have hJ_pos : 0 < J := JForm_pos_offAxis y
  have hC_lt : C < J ^ 2 := by
    simpa [J, y, JForm_apply, offAxisCasimirIncl_coe] using
      (mem_offAxisCasimirOpen_iff.mp x.2).2
  set S : ℝ := Real.sqrt (J ^ 2 - C)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)
  have hS_sq : S ^ 2 = J ^ 2 - C := Real.sq_sqrt (sub_nonneg.mpr hC_lt.le)
  have hgx : (g x : ℝ × ℝ) = (J, Φ) := toActionAngle_coe y
  let jPhi : ℝ × ℝ → ℝ × ℝ := fun q ↦ (actionJ (perimVal q.1 q.2), anglePhi q.1 q.2)
  have hjPhi_eq : jPhi x.1 = (J, Φ) := by simp [jPhi, J, Φ, y]
  have hfd := hasFDerivAt_hypPolar (C := C) (z := jPhi x.1) (by rw [hjPhi_eq]; exact hC_lt)
  have hJPhi_cd : ContDiffAt ℝ ∞ jPhi x.1 :=
    (contDiffAt_actionJ_offAxis (mem_offAxisCasimirOpen_iff.mp x.2).1).prodMk
      (contDiffAt_anglePhi_offAxis (mem_offAxisCasimirOpen_iff.mp x.2).1)
  have hJPhi_fd := (hJPhi_cd.differentiableAt (by simp)).hasFDerivAt
  have hcomp_fd := hfd.comp x.1 hJPhi_fd
  have htan : ∀ u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x,
      let ug := tangentVecOpen (g x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x u)
      tangentVecOpen (toHyperboloid C x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (toHyperboloid C) x u) =
        ((J / S * Real.cos Φ) * ug.1 - (S * Real.sin Φ) * ug.2,
          (J / S * Real.sin Φ) * ug.1 + (S * Real.cos Φ) * ug.2) := by
    intro u ug
    have hcomp_coe : toHyperboloidCoord C = hypPolar C ∘ jPhi := rfl
    have hcomp_g : Subtype.val ∘ g = jPhi ∘ Subtype.val :=
      funext fun z ↦ by simp [g, jPhi, toActionAngle_coe]
    have hug : fderiv ℝ jPhi x.1 (tangentVecOpen x u) = ug :=
      (tangentVecOpen_mfderiv_comp_val jPhi hcomp_g x u).symm
    rw [tangentVecOpen_mfderiv_comp_val (toHyperboloidCoord C) rfl x u,
      hcomp_coe, hcomp_fd.fderiv, ContinuousLinearMap.comp_apply, hJPhi_fd.fderiv, hug,
      hjPhi_eq]
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    exact Prod.ext (by ring) (by ring)
  have hJ_norm : Real.sqrt (C + (toHyperboloid C x : ℝ × ℝ).1 ^ 2 +
      (toHyperboloid C x : ℝ × ℝ).2 ^ 2) = J := by
    have heq : C + (toHyperboloid C x : ℝ × ℝ).1 ^ 2 + (toHyperboloid C x : ℝ × ℝ).2 ^ 2 =
        J ^ 2 := by
      rw [toHyperboloid_coe, toHyperboloidCoord_def]
      dsimp only
      rw [show actionJ (perimVal x.1.1 x.1.2) = J by simp [J, y],
        show anglePhi x.1.1 x.1.2 = Φ by simp [Φ, y]]
      change C + (S * Real.cos Φ) ^ 2 + (S * Real.sin Φ) ^ 2 = J ^ 2
      have hsc := Real.sin_sq_add_cos_sq Φ
      linear_combination S ^ 2 * hsc + hS_sq
    rw [heq, Real.sqrt_sq hJ_pos.le]
  have hto1 (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (toHyperboloid C x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (toHyperboloid C) x u) =
        tangentVecOpen (toHyperboloid C x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (toHyperboloid C) x u) := by
    rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
  have hto2 (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (g x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x u) =
        tangentVecOpen (g x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x u) := by
    rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
  rw [hto1 v, hto1 w, htan v, htan w, hJ_norm, hto2 v, hto2 w]
  set v₁ := (tangentVecOpen (g x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x v)).1
  set v₂ := (tangentVecOpen (g x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x v)).2
  set w₁ := (tangentVecOpen (g x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x w)).1
  set w₂ := (tangentVecOpen (g x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x w)).2
  have hsc := Real.sin_sq_add_cos_sq Φ
  have hdet :
      ((J / S * Real.cos Φ) * v₁ - S * Real.sin Φ * v₂) *
          ((J / S * Real.sin Φ) * w₁ + S * Real.cos Φ * w₂) -
        ((J / S * Real.cos Φ) * w₁ - S * Real.sin Φ * w₂) *
          ((J / S * Real.sin Φ) * v₁ + S * Real.cos Φ * v₂) =
      J * (v₁ * w₂ - w₁ * v₂) := by
    calc ((J / S * Real.cos Φ) * v₁ - S * Real.sin Φ * v₂) *
            ((J / S * Real.sin Φ) * w₁ + S * Real.cos Φ * w₂) -
          ((J / S * Real.cos Φ) * w₁ - S * Real.sin Φ * w₂) *
            ((J / S * Real.sin Φ) * v₁ + S * Real.cos Φ * v₂)
        = (J * (S / S)) * (Real.sin Φ ^ 2 + Real.cos Φ ^ 2) * (v₁ * w₂ - w₁ * v₂) := by ring
      _ = J * (v₁ * w₂ - w₁ * v₂) := by rw [div_self hS_pos.ne', mul_one, hsc, mul_one]
  rw [hdet]
  field_simp [hJ_pos.ne']

theorem fderiv_toHyperboloidCoord_injective {C : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ offAxisCasimirOpen C) :
    Function.Injective (fderiv ℝ (toHyperboloidCoord C) q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let x : offAxisCasimirOpen C := ⟨q, hq⟩
  let u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := (tangentVecOpen x).symm v
  have hmu : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (toHyperboloid C) x u = 0 := by
    apply (tangentVecOpen (toHyperboloid C x)).injective
    rw [map_zero, tangentVecOpen_mfderiv_comp_val (toHyperboloidCoord C) rfl x u]
    dsimp only [u]
    rw [ContinuousLinearEquiv.apply_symm_apply, hv]
  have hzero : ∀ w₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (offAxisCasimirIncl C x),
      TauCeti.SmoothBundleForm.eval₂ darbouxTwoFormOffAxis (offAxisCasimirIncl C x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (offAxisCasimirIncl C) x u) w₀ = 0 := by
    intro w₀
    let w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x :=
      (tangentVecOpen x).symm (tangentVecOpen (offAxisCasimirIncl C x) w₀)
    have hmw : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (offAxisCasimirIncl C) x w = w₀ := by
      apply (tangentVecOpen (offAxisCasimirIncl C x)).injective
      rw [tangentVecOpen_mfderiv_comp_val (f := offAxisCasimirIncl C) id rfl x w,
        fderiv_id, ContinuousLinearMap.id_apply]
      dsimp only [w]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    have hpb := congrArg (fun η ↦ TauCeti.SmoothBundleForm.eval₂ η x u w)
      (mpullback_toHyperboloid_hyperboloidAreaForm C)
    rw [TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SmoothForm.eval₂_mpullback,
      hmu, hmw] at hpb
    have hlhs : TauCeti.SmoothBundleForm.eval₂ (hyperboloidAreaForm C) (toHyperboloid C x) 0
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (toHyperboloid C) x w) = 0 := by
      have hto0 : TauCeti.Manifold.tangentSpaceOpenEquiv (toHyperboloid C x)
            (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (toHyperboloid C x)) =
          tangentVecOpen (toHyperboloid C x) 0 := by
        rw [tangentVecOpen_apply, NormedSpace.fromTangentSpace_apply]
      rw [hyperboloidAreaForm_eval₂, hto0, map_zero, Prod.fst_zero, Prod.snd_zero,
        zero_mul, mul_zero, sub_zero, mul_zero]
    exact hpb.symm.trans hlhs
  have hnd := darbouxTwoFormOffAxis_isSymplectic.isNondegenerate
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft] at hnd
  have hm_zero := hnd (offAxisCasimirIncl C x)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (offAxisCasimirIncl C) x u) hzero
  have hu_zero : u = 0 := by
    apply (tangentVecOpen x).injective
    have heq := congrArg (tangentVecOpen (offAxisCasimirIncl C x)) hm_zero
    rw [tangentVecOpen_mfderiv_comp_val (f := offAxisCasimirIncl C) id rfl x u,
      fderiv_id, ContinuousLinearMap.id_apply, map_zero] at heq
    rw [map_zero]
    exact heq
  simpa [u] using congrArg (tangentVecOpen x) hu_zero

/-- Continuous linear equivalence of `fderiv ℝ (toHyperboloidCoord C) q` on
`offAxisCasimirOpen C`. -/
def fderivEquiv_toHyperboloidCoord {C : ℝ} {q : ℝ × ℝ} (hq : q ∈ offAxisCasimirOpen C) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofBijective (fderiv ℝ (toHyperboloidCoord C) q)
    (LinearMap.ker_eq_bot.mpr (fderiv_toHyperboloidCoord_injective hq))
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (fderiv_toHyperboloidCoord_injective hq)))

theorem fderivEquiv_toHyperboloidCoord_coe {C : ℝ} {q : ℝ × ℝ} (hq : q ∈ offAxisCasimirOpen C) :
    (fderivEquiv_toHyperboloidCoord hq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      fderiv ℝ (toHyperboloidCoord C) q := by
  rw [fderivEquiv_toHyperboloidCoord, ContinuousLinearEquiv.coe_ofBijective]

/-- **Local symplectic lift of `SU(1,1)` onto `admissibleOffAxisOpens` (`RieSurfKin.tex:495-512`)**:
for any `U ∈ SU(1,1)` and any points `x₀, y₀ ∈ offAxisCasimirOpen C` (`C ≥ 0`) matched on the
hyperboloid sheet, there is an open neighborhood `W ⊆ offAxisCasimirOpen C` of `x₀` and a smooth
lift `Ψ : W → offAxisCasimirOpen C` intertwining `U` on the hyperboloid and preserving both
`darbouxTwoFormOffAxis` and `wpTwoFormOffAxis`. -/
theorem exists_local_su11_lift_mpullback {C : ℝ} (hC : 0 ≤ C) (U : SU11)
    (x₀ y₀ : offAxisCasimirOpen C)
    (hmap : su11HyperboloidMap C hC U (toHyperboloid C x₀) = toHyperboloid C y₀) :
    ∃ (W : Opens (ℝ × ℝ)) (hx₀ : x₀.1 ∈ W) (hW : W ≤ offAxisCasimirOpen C)
      (Ψ : W → offAxisCasimirOpen C)
      (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ),
      Ψ ⟨x₀.1, hx₀⟩ = y₀ ∧
      (∀ x : W, toHyperboloid C (Ψ x) =
        su11HyperboloidMap C hC U (toHyperboloid C (Opens.inclusion hW x))) ∧
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Ψ)
          ((contMDiff_offAxisCasimirIncl C).comp hΨ) darbouxTwoFormOffAxis =
        TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Opens.inclusion hW)
          ((contMDiff_offAxisCasimirIncl C).comp
            (by rw [← ContMDiff.subtypeVal_comp_iff]; exact contMDiff_subtype_val))
          darbouxTwoFormOffAxis ∧
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Ψ)
          ((contMDiff_offAxisCasimirIncl C).comp hΨ) wpTwoFormOffAxis =
        TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Opens.inclusion hW)
          ((contMDiff_offAxisCasimirIncl C).comp
            (by rw [← ContMDiff.subtypeVal_comp_iff]; exact contMDiff_subtype_val))
          wpTwoFormOffAxis := by
  let F : (ℝ × ℝ) → (ℝ × ℝ) := toHyperboloidCoord C
  have hF_cd : ContDiffAt ℝ ∞ F y₀.1 := contDiffAt_toHyperboloidCoord y₀.2
  have hF_fd : HasFDerivAt F
      (fderivEquiv_toHyperboloidCoord y₀.2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y₀.1 := by
    rw [fderivEquiv_toHyperboloidCoord_coe]
    exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    hF_cd.toOpenPartialHomeomorph F hF_fd (by simp)
  have hy₀_src : y₀.1 ∈ e.source :=
    hF_cd.mem_toOpenPartialHomeomorph_source hF_fd (by simp)
  have he_coe : (e : (ℝ × ℝ) → (ℝ × ℝ)) = F :=
    hF_cd.toOpenPartialHomeomorph_coe hF_fd (by simp)
  let V : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' (offAxisCasimirOpen C : Set (ℝ × ℝ))
  have hV_open : IsOpen V :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (offAxisCasimirOpen C).isOpen
  let G : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ su11HyperboloidCoord C U (F q)
  have hG_cd : ContDiffAt ℝ ∞ G x₀.1 :=
    (contDiffAt_su11HyperboloidCoord U (toHyperboloidCoord_mem x₀.2)).comp x₀.1
      (contDiffAt_toHyperboloidCoord x₀.2)
  have hGx₀ : G x₀.1 = F y₀.1 := by
    have h := congrArg Subtype.val hmap
    simpa [G, F] using h
  have hFy₀_V : F y₀.1 ∈ V := by
    refine ⟨?_, ?_⟩
    · have himg := e.map_source hy₀_src
      rwa [he_coe] at himg
    · simp only [Set.mem_preimage]
      have hleft := e.left_inv hy₀_src
      rw [he_coe] at hleft
      rw [hleft]
      exact y₀.2
  have hpre : G ⁻¹' V ∈ 𝓝 x₀.1 :=
    hG_cd.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hGx₀ ▸ hFy₀_V))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := mem_nhds_iff.mp hpre
  let Wset : Set (ℝ × ℝ) := U₀ ∩ (offAxisCasimirOpen C : Set (ℝ × ℝ))
  have hW_open : IsOpen Wset := hU₀_open.inter (offAxisCasimirOpen C).isOpen
  let W : Opens (ℝ × ℝ) := ⟨Wset, hW_open⟩
  have hx₀ : x₀.1 ∈ W := ⟨hx₀_U₀, x₀.2⟩
  have hW : W ≤ offAxisCasimirOpen C := fun _ hq ↦ hq.2
  have hW_V : ∀ x : W, G x.1 ∈ V := fun x ↦ hU₀_sub x.2.1
  let Ψ : W → offAxisCasimirOpen C := fun x ↦ ⟨e.symm (G x.1), (hW_V x).2⟩
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro x
    have hx_cas : x.1 ∈ offAxisCasimirOpen C := hW x.2
    have hGx : ContDiffAt ℝ ∞ G x.1 :=
      (contDiffAt_su11HyperboloidCoord U (toHyperboloidCoord_mem hx_cas)).comp x.1
        (contDiffAt_toHyperboloidCoord hx_cas)
    have hmem_tgt : G x.1 ∈ e.target := (hW_V x).1
    have hsym_cas : e.symm (G x.1) ∈ offAxisCasimirOpen C := (hW_V x).2
    have hF_at : ContDiffAt ℝ ∞ (e : (ℝ × ℝ) → (ℝ × ℝ)) (e.symm (G x.1)) := by
      rw [he_coe]
      exact contDiffAt_toHyperboloidCoord hsym_cas
    have hF_fd_at : HasFDerivAt (e : (ℝ × ℝ) → (ℝ × ℝ))
        (fderivEquiv_toHyperboloidCoord hsym_cas : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm (G x.1)) := by
      rw [he_coe, fderivEquiv_toHyperboloidCoord_coe]
      exact ((contDiffAt_toHyperboloidCoord hsym_cas).differentiableAt (by simp)).hasFDerivAt
    have hsym_cd : ContDiffAt ℝ ∞ e.symm (G x.1) :=
      e.contDiffAt_symm hmem_tgt hF_fd_at hF_at
    exact (contMDiffAt_iff_contDiffAt.mpr (hsym_cd.comp x.1 hGx)).comp x (contMDiff_subtype_val x)
  have hΨ₀ : Ψ ⟨x₀.1, hx₀⟩ = y₀ := by
    apply Subtype.ext
    change e.symm (G x₀.1) = y₀.1
    rw [hGx₀, ← he_coe]
    exact e.left_inv hy₀_src
  have hinter : ∀ x : W, toHyperboloid C (Ψ x) =
      su11HyperboloidMap C hC U (toHyperboloid C (Opens.inclusion hW x)) := by
    intro x
    apply Subtype.ext
    change F (e.symm (G x.1)) = G x.1
    rw [← he_coe]
    exact e.right_inv (hW_V x).1
  have hincW : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Opens.inclusion hW) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact contMDiff_subtype_val
  have hcomp_inter : toHyperboloid C ∘ Ψ =
      (su11HyperboloidMap C hC U) ∘ (toHyperboloid C ∘ Opens.inclusion hW) :=
    funext hinter
  have hpb_darb :
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Ψ)
          ((contMDiff_offAxisCasimirIncl C).comp hΨ) darbouxTwoFormOffAxis =
        TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Opens.inclusion hW)
          ((contMDiff_offAxisCasimirIncl C).comp hincW) darbouxTwoFormOffAxis := by
    rw [← TauCeti.SmoothForm.mpullback_mpullback Ψ (offAxisCasimirIncl C) hΨ
        (contMDiff_offAxisCasimirIncl C),
      ← TauCeti.SmoothForm.mpullback_mpullback (Opens.inclusion hW) (offAxisCasimirIncl C) hincW
        (contMDiff_offAxisCasimirIncl C),
      ← mpullback_toHyperboloid_hyperboloidAreaForm C,
      TauCeti.SmoothForm.mpullback_mpullback Ψ (toHyperboloid C) hΨ (contMDiff_toHyperboloid C),
      TauCeti.SmoothForm.mpullback_mpullback (Opens.inclusion hW) (toHyperboloid C) hincW
        (contMDiff_toHyperboloid C)]
    have hpb_eq := congrArg
      (TauCeti.SmoothForm.mpullback (toHyperboloid C ∘ Opens.inclusion hW)
        ((contMDiff_toHyperboloid C).comp hincW))
      (mpullback_su11HyperboloidMap_hyperboloidAreaForm C hC U)
    rw [TauCeti.SmoothForm.mpullback_mpullback (toHyperboloid C ∘ Opens.inclusion hW)
      (su11HyperboloidMap C hC U) ((contMDiff_toHyperboloid C).comp hincW)
      (contMDiff_su11HyperboloidMap C hC U)] at hpb_eq
    have hmp_congr {f g : W → hyperboloidOpen C} (hfg : f = g)
        (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
        (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g) :
        TauCeti.SmoothForm.mpullback f hf (hyperboloidAreaForm C) =
          TauCeti.SmoothForm.mpullback g hg (hyperboloidAreaForm C) := by
      subst hfg; rfl
    exact (hmp_congr hcomp_inter _ _).trans hpb_eq
  have hpb_wp :
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Ψ)
          ((contMDiff_offAxisCasimirIncl C).comp hΨ) wpTwoFormOffAxis =
        TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C ∘ Opens.inclusion hW)
          ((contMDiff_offAxisCasimirIncl C).comp hincW) wpTwoFormOffAxis := by
    rw [wpTwoFormOffAxis_eq_neg_two_smul_darboux, map_smul, map_smul, hpb_darb]
  exact ⟨W, hx₀, hW, Ψ, hΨ, hΨ₀, hinter, hpb_darb, hpb_wp⟩

end LocalCanonicalLift

end Papers.arxiv_1608_05340

end
