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
public import Papers.arxiv_1608_05340.SU11Canonicality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Lorentz Boost Subgroup, Action--Angle Trajectories, and Big Bounce

Formalization of the one-parameter Lorentz boost subgroup `U_τ ∈ SU(1,1)`, matrix conjugation
`ℳ(τ) = U_τ ℳ(0) U_τ†`, boost trajectories `(J(τ), Φ(τ))`, Hamilton's equations, conserved
Casimir and Hamiltonian invariants, bounce point `(τ_b, J_b, Φ_b)` with inflection point and
`τ → ±∞` limits (`RieSurfKin.tex:515-575`, Figs. 3a–3b) of Nazarenko & Kulinich
(`arXiv:1608.05340`), under standard Lean axioms.

## Main declarations

* Boost subgroup & matrix conjugation: `boostSU11`, `boostSU11_zero`, `boostSU11_add`,
  `boostSU11_neg`, `hasDerivAt_boostSU11_toMatrix`, `su11TransJ0_boostSU11`,
  `su11TransX_boostSU11`, `su11TransY_boostSU11`, `su11ActionMatrix_boostSU11`,
  `hasDerivAt_su11ActionMatrix_boostSU11`.
* Boost trajectories & Hamilton ODEs: `boostJ`, `boostX`, `boostPhiCorr`, `boostPhiRaw`,
  `bounceTau`, `bounceJ`, `bouncePhi`, `boostJ_eq_bounceJ_mul_cosh`,
  `boostX_eq_bounceJ_mul_sinh`, `boostHamiltonian_conserved`, `hasDerivAt_boostJ`,
  `hasDerivAt_boostPhiCorr`.
* Bounce, monotonicity, inflection & limits: `boostJ_bounceTau`, `bounceJ_lt_boostJ`,
  `strictAntiOn_boostJ_Iic`, `strictMonoOn_boostJ_Ici`, `strictAnti_boostPhiCorr_of_pos`,
  `strictMono_boostPhiCorr_of_neg`, `deriv_deriv_boostPhiCorr_eq_zero_iff`,
  `tendsto_boostJ_atTop`, `tendsto_boostJ_atBot`, `tendsto_boostPhiCorr_atTop`,
  `tendsto_boostPhiCorr_atBot`.

## Source correspondence

* `RieSurfKin.tex:515-575` (eqs. (33)–(39)),
  Figs. 3a–3b.

## Formalization notes

* Note 4 (`RieSurfKin.tex:540`): eq. (35) (`boostPhiRaw`) omits the sheet sign `ε = ±1`
  before `arccos`, forcing `Φ(τ) ∈ [0, π]` and negating `Φ(0)`, `Φ_b`, `H`, and `∂_τ Φ` on the
  `ε = -1` sheet; `boostPhiCorr` multiplies `arccos` by `ε`.
-/

public section

noncomputable section

open Complex Filter Real Set
open scoped Matrix Topology

namespace Papers.arxiv_1608_05340

/-! ### 1. One-Parameter Lorentz Boost Subgroup `U_τ ∈ SU(1,1)` and Matrix Conjugation -/

section BoostSubgroup

/-- One-parameter Lorentz boost element
`U_τ = !![cosh(τ / 2), sinh(τ / 2); sinh(τ / 2), cosh(τ / 2)]` in `SU(1,1)`
(`RieSurfKin.tex`, eq. (33)). -/
def boostSU11 (τ : ℝ) : SU11 where
  u := (Real.cosh (τ / 2) : ℂ)
  v := (Real.sinh (τ / 2) : ℂ)
  norm_sq_sub := by
    simp only [Complex.normSq_ofReal]
    have h := Real.cosh_sq_sub_sinh_sq (τ / 2)
    linear_combination h

@[simp] theorem boostSU11_u (τ : ℝ) : (boostSU11 τ).u = (Real.cosh (τ / 2) : ℂ) := by rfl
@[simp] theorem boostSU11_v (τ : ℝ) : (boostSU11 τ).v = (Real.sinh (τ / 2) : ℂ) := by rfl

@[simp]
theorem boostSU11_zero : boostSU11 0 = 1 := by
  ext <;> simp

theorem boostSU11_add (τ₁ τ₂ : ℝ) : boostSU11 (τ₁ + τ₂) = boostSU11 τ₁ * boostSU11 τ₂ := by
  ext
  · simp only [SU11.mul_u, boostSU11_u, boostSU11_v, Complex.star_def, Complex.conj_ofReal]
    rw [show (τ₁ + τ₂) / 2 = τ₁ / 2 + τ₂ / 2 by ring, Real.cosh_add]
    push_cast
    ring
  · simp only [SU11.mul_v, boostSU11_u, boostSU11_v, Complex.star_def, Complex.conj_ofReal]
    rw [show (τ₁ + τ₂) / 2 = τ₁ / 2 + τ₂ / 2 by ring, Real.sinh_add]
    push_cast
    ring

theorem boostSU11_neg (τ : ℝ) : boostSU11 (-τ) = (boostSU11 τ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← boostSU11_add, neg_add_cancel, boostSU11_zero]

theorem toMatrix_boostSU11 (τ : ℝ) :
    (boostSU11 τ).toMatrix =
      !![(Real.cosh (τ / 2) : ℂ), (Real.sinh (τ / 2) : ℂ);
         (Real.sinh (τ / 2) : ℂ), (Real.cosh (τ / 2) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh]

theorem boostSU11_toMatrix_conjTranspose (τ : ℝ) :
    (boostSU11 τ).toMatrixᴴ = (boostSU11 τ).toMatrix := by
  rw [toMatrix_boostSU11]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh, Matrix.conjTranspose_apply]

theorem boostSU11_mul_boostLieGen (τ : ℝ) :
    (boostSU11 τ).toMatrix * boostLieGen = boostLieGen * (boostSU11 τ).toMatrix := by
  rw [toMatrix_boostSU11, boostLieGen_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma hasDerivAt_ofReal_cosh_half (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cosh (t / 2) : ℂ)) ((Real.sinh (τ / 2) : ℂ) / 2) τ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh (t / 2)) (Real.sinh (τ / 2) / 2) τ := by
    have h := (Real.hasDerivAt_cosh (τ / 2)).comp τ ((hasDerivAt_id' τ).div_const 2)
    change HasDerivAt (fun t : ℝ ↦ Real.cosh (t / 2)) (Real.sinh (τ / 2) * (1 / 2)) τ at h
    exact h.congr_deriv (by ring)
  exact h1.ofReal_comp.congr_deriv (by push_cast; ring)

private lemma hasDerivAt_ofReal_sinh_half (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sinh (t / 2) : ℂ)) ((Real.cosh (τ / 2) : ℂ) / 2) τ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh (t / 2)) (Real.cosh (τ / 2) / 2) τ := by
    have h := (Real.hasDerivAt_sinh (τ / 2)).comp τ ((hasDerivAt_id' τ).div_const 2)
    change HasDerivAt (fun t : ℝ ↦ Real.sinh (t / 2)) (Real.cosh (τ / 2) * (1 / 2)) τ at h
    exact h.congr_deriv (by ring)
  exact h1.ofReal_comp.congr_deriv (by push_cast; ring)

/-- Matrix ODE `d/dτ U_τ = E₁ U_τ` generating the Lorentz boost (`RieSurfKin.tex`, eq. (33)). -/
theorem hasDerivAt_boostSU11_toMatrix (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (boostSU11 t).toMatrix) (boostLieGen * (boostSU11 τ).toMatrix) τ := by
  have hprod : boostLieGen * (boostSU11 τ).toMatrix =
      !![(Real.sinh (τ / 2) : ℂ) / 2, (Real.cosh (τ / 2) : ℂ) / 2;
         (Real.cosh (τ / 2) : ℂ) / 2, (Real.sinh (τ / 2) : ℂ) / 2] := by
    rw [boostLieGen_def, toMatrix_boostSU11]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hfn : (fun t : ℝ ↦ (boostSU11 t).toMatrix) = fun t ↦
      !![(Real.cosh (t / 2) : ℂ), (Real.sinh (t / 2) : ℂ);
         (Real.sinh (t / 2) : ℂ), (Real.cosh (t / 2) : ℂ)] :=
    funext toMatrix_boostSU11
  rw [hfn, hprod]
  refine (hasDerivAt_pi (E' := fun _ : Fin 2 ↦ Fin 2 → ℂ)).mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_ofReal_cosh_half τ
  · exact hasDerivAt_ofReal_sinh_half τ
  · exact hasDerivAt_ofReal_sinh_half τ
  · exact hasDerivAt_ofReal_cosh_half τ

private lemma cosh_sq_add_sinh_sq_half (τ : ℝ) :
    Real.cosh (τ / 2) ^ 2 + Real.sinh (τ / 2) ^ 2 = Real.cosh τ := by
  have h := Real.cosh_add (τ / 2) (τ / 2)
  rw [add_halves] at h
  linarith

private lemma two_mul_cosh_mul_sinh_half (τ : ℝ) :
    2 * Real.cosh (τ / 2) * Real.sinh (τ / 2) = Real.sinh τ := by
  have h := Real.sinh_add (τ / 2) (τ / 2)
  rw [add_halves] at h
  linarith

theorem su11TransJ0_boostSU11 (τ J₀ X₀ Y₀ : ℝ) :
    su11TransJ0 (boostSU11 τ) J₀ X₀ Y₀ = J₀ * Real.cosh τ + X₀ * Real.sinh τ := by
  rw [su11TransJ0_def, boostSU11_u, boostSU11_v, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hre : ((Real.cosh (τ / 2) * Real.sinh (τ / 2) : ℝ) * ((X₀ : ℂ) + Complex.I * Y₀)).re =
      Real.cosh (τ / 2) * Real.sinh (τ / 2) * X₀ := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  rw [hre, ← sq, ← sq, cosh_sq_add_sinh_sq_half τ,
    show 2 * (Real.cosh (τ / 2) * Real.sinh (τ / 2) * X₀) =
      X₀ * (2 * Real.cosh (τ / 2) * Real.sinh (τ / 2)) by ring,
    two_mul_cosh_mul_sinh_half τ]
  ring

theorem su11TransX_boostSU11 (τ J₀ X₀ Y₀ : ℝ) :
    su11TransX (boostSU11 τ) J₀ X₀ Y₀ = J₀ * Real.sinh τ + X₀ * Real.cosh τ := by
  rw [su11TransX_def, su11TransZ_def, boostSU11_u, boostSU11_v, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.sub_re, Complex.sub_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, sq]
  linear_combination J₀ * two_mul_cosh_mul_sinh_half τ + X₀ * cosh_sq_add_sinh_sq_half τ

theorem su11TransY_boostSU11 (τ J₀ X₀ Y₀ : ℝ) :
    su11TransY (boostSU11 τ) J₀ X₀ Y₀ = Y₀ := by
  rw [su11TransY_def, su11TransZ_def, boostSU11_u, boostSU11_v, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.sub_im, Complex.sub_re, mul_zero, zero_mul, add_zero, zero_sub, one_mul, sq]
  linear_combination Y₀ * Real.cosh_sq_sub_sinh_sq (τ / 2)

/-- Exact boost conjugation `U_τ ℳ(0) U_τ†` (`RieSurfKin.tex:534`). -/
theorem su11ActionMatrix_boostSU11 (τ J₀ X₀ Y₀ : ℝ) :
    su11ActionMatrix (boostSU11 τ) (observableMatrix J₀ X₀ Y₀) =
      observableMatrix (J₀ * Real.cosh τ + X₀ * Real.sinh τ)
        (J₀ * Real.sinh τ + X₀ * Real.cosh τ) Y₀ := by
  rw [su11ActionMatrix_observableMatrix, su11TransJ0_boostSU11, su11TransX_boostSU11,
    su11TransY_boostSU11]

private lemma hasDerivAt_matrix_mul_const (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (f' B : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ) (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun t ↦ f t * B) (f' * B) τ := by
  refine (hasDerivAt_pi (E' := fun _ : Fin 2 ↦ Fin 2 → ℂ)).mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  have hs := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k).mul_const (B k j)
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [Finset.sum_apply])

private lemma hasDerivAt_matrix_mul (f g : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (f' g' : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ)
    (hf : HasDerivAt f f' τ) (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g τ + f τ * g') τ := by
  refine (hasDerivAt_pi (E' := fun _ : Fin 2 ↦ Fin 2 → ℂ)).mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  have hs := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k).mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg k) j)
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [Finset.sum_apply])

/-- Matrix differential equation `d/dτ ℳ(τ) = E₁ ℳ(τ) + ℳ(τ) E₁ᴴ` for `ℳ(τ) = U_τ ℳ₀ U_τ†`. -/
theorem hasDerivAt_su11ActionMatrix_boostSU11 (M₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ su11ActionMatrix (boostSU11 t) M₀)
      (boostLieGen * su11ActionMatrix (boostSU11 τ) M₀ +
        su11ActionMatrix (boostSU11 τ) M₀ * boostLieGenᴴ) τ := by
  have hU := hasDerivAt_boostSU11_toMatrix τ
  have hU_adj : HasDerivAt (fun t : ℝ ↦ (boostSU11 t).toMatrixᴴ)
      ((boostSU11 τ).toMatrixᴴ * boostLieGenᴴ) τ := by
    have heq : (fun t : ℝ ↦ (boostSU11 t).toMatrixᴴ) = fun t ↦ (boostSU11 t).toMatrix :=
      funext boostSU11_toMatrix_conjTranspose
    rw [heq]
    have hL : boostLieGen * (boostSU11 τ).toMatrix = (boostSU11 τ).toMatrixᴴ * boostLieGenᴴ := by
      rw [boostSU11_toMatrix_conjTranspose, ← boostSU11_mul_boostLieGen]
      have hH : boostLieGenᴴ = boostLieGen := by
        rw [boostLieGen_def]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      rw [hH]
    rw [← hL]
    exact hU
  have h1 := hasDerivAt_matrix_mul_const (fun t : ℝ ↦ (boostSU11 t).toMatrix)
    (boostLieGen * (boostSU11 τ).toMatrix) M₀ τ hU
  have h2 := hasDerivAt_matrix_mul (fun t : ℝ ↦ (boostSU11 t).toMatrix * M₀)
    (fun t : ℝ ↦ (boostSU11 t).toMatrixᴴ)
    ((boostLieGen * (boostSU11 τ).toMatrix) * M₀)
    ((boostSU11 τ).toMatrixᴴ * boostLieGenᴴ) τ h1 hU_adj
  simp only [su11ActionMatrix_def, Matrix.mul_assoc] at h2 ⊢
  exact h2

end BoostSubgroup

/-! ### 2. Boost Trajectories `(J(τ), Φ(τ))` and Hamilton Equations -/

section BoostTrajectoriesAndODEs

/-- Boost trajectory angular momentum `J(τ) = J₀ cosh τ + √(J₀² - C) sinh τ cos Φ₀`
(`RieSurfKin.tex`, eq. (34)). -/
def boostJ (C J₀ Φ₀ τ : ℝ) : ℝ :=
  J₀ * Real.cosh τ + Real.sqrt (J₀ ^ 2 - C) * Real.sinh τ * Real.cos Φ₀

/-- Boost trajectory observable `X(τ) = J₀ sinh τ + √(J₀² - C) cosh τ cos Φ₀`. -/
def boostX (C J₀ Φ₀ τ : ℝ) : ℝ :=
  J₀ * Real.sinh τ + Real.sqrt (J₀ ^ 2 - C) * Real.cosh τ * Real.cos Φ₀

/-- Sheet-signed boost angle trajectory `Φ_corr(τ) = ε arccos(X(τ) / √(J(τ)² - C))`
repairing Note 4 (`RieSurfKin.tex`, eq. (35)). -/
def boostPhiCorr (ε C J₀ Φ₀ τ : ℝ) : ℝ :=
  ε * Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C))

/-- Un-signed source formula `Φ_raw(τ) = arccos(X(τ) / √(J(τ)² - C))` (`RieSurfKin.tex`,
eq. (35), Note 4). -/
def boostPhiRaw (C J₀ Φ₀ τ : ℝ) : ℝ :=
  Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C))

/-- Bounce time `τ_b = -artanh(√(J₀² - C) cos Φ₀ / J₀)` (`RieSurfKin.tex`, eq. (39)). -/
def bounceTau (C J₀ Φ₀ : ℝ) : ℝ :=
  -Real.artanh (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀ / J₀)

/-- Bounce angular momentum `J_b = √(J₀² sin² Φ₀ + C cos² Φ₀)` (`RieSurfKin.tex`, eq. (39)). -/
def bounceJ (C J₀ Φ₀ : ℝ) : ℝ :=
  Real.sqrt (J₀ ^ 2 * Real.sin Φ₀ ^ 2 + C * Real.cos Φ₀ ^ 2)

/-- Bounce angle `Φ_b = ε π / 2` (`RieSurfKin.tex`, eq. (39)). -/
def bouncePhi (ε : ℝ) : ℝ := ε * Real.pi / 2

theorem boostJ_def (C J₀ Φ₀ τ : ℝ) :
    boostJ C J₀ Φ₀ τ =
      J₀ * Real.cosh τ + Real.sqrt (J₀ ^ 2 - C) * Real.sinh τ * Real.cos Φ₀ := by rfl

theorem boostX_def (C J₀ Φ₀ τ : ℝ) :
    boostX C J₀ Φ₀ τ =
      J₀ * Real.sinh τ + Real.sqrt (J₀ ^ 2 - C) * Real.cosh τ * Real.cos Φ₀ := by rfl

theorem boostPhiCorr_def (ε C J₀ Φ₀ τ : ℝ) :
    boostPhiCorr ε C J₀ Φ₀ τ =
      ε * Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) := by rfl

theorem boostPhiRaw_def (C J₀ Φ₀ τ : ℝ) :
    boostPhiRaw C J₀ Φ₀ τ =
      Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) := by rfl

theorem boostPhiRaw_eq_boostPhiCorr_one (C J₀ Φ₀ τ : ℝ) :
    boostPhiRaw C J₀ Φ₀ τ = boostPhiCorr 1 C J₀ Φ₀ τ := by
  rw [boostPhiRaw_def, boostPhiCorr_def, one_mul]

theorem bounceTau_def (C J₀ Φ₀ : ℝ) :
    bounceTau C J₀ Φ₀ = -Real.artanh (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀ / J₀) := by rfl

theorem bounceJ_def (C J₀ Φ₀ : ℝ) :
    bounceJ C J₀ Φ₀ = Real.sqrt (J₀ ^ 2 * Real.sin Φ₀ ^ 2 + C * Real.cos Φ₀ ^ 2) := by rfl

theorem bouncePhi_def (ε : ℝ) : bouncePhi ε = ε * Real.pi / 2 := by rfl

theorem boostJ_eq_su11TransJ0 (C J₀ Φ₀ τ : ℝ) :
    boostJ C J₀ Φ₀ τ =
      su11TransJ0 (boostSU11 τ) J₀ (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀)
        (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀) := by
  rw [boostJ_def, su11TransJ0_boostSU11]; ring

theorem boostX_eq_su11TransX (C J₀ Φ₀ τ : ℝ) :
    boostX C J₀ Φ₀ τ =
      su11TransX (boostSU11 τ) J₀ (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀)
        (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀) := by
  rw [boostX_def, su11TransX_boostSU11]; ring

theorem su11HyperboloidMap_boostSU11 {C : ℝ} (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    (su11HyperboloidMap C hC (boostSU11 τ) (toHyperboloid C x₀) : ℝ × ℝ) =
      (boostX C (actionJ (perimVal x₀.1.1 x₀.1.2)) (anglePhi x₀.1.1 x₀.1.2) τ,
       Real.sqrt (actionJ (perimVal x₀.1.1 x₀.1.2) ^ 2 - C) *
         Real.sin (anglePhi x₀.1.1 x₀.1.2)) := by
  set J₀ := actionJ (perimVal x₀.1.1 x₀.1.2)
  set Φ₀ := anglePhi x₀.1.1 x₀.1.2
  have hC_lt : C < J₀ ^ 2 := (mem_offAxisCasimirOpen_iff.mp x₀.2).2
  have hJ₀_pos : 0 < J₀ := by
    simpa [J₀, JForm_apply] using JForm_pos_offAxis (offAxisCasimirIncl C x₀)
  have hS : Real.sqrt (C + (toHyperboloid C x₀ : ℝ × ℝ).1 ^ 2 +
      (toHyperboloid C x₀ : ℝ × ℝ).2 ^ 2) = J₀ := by
    rw [toHyperboloid_coe, toHyperboloidCoord_def]
    dsimp only
    have hsc := Real.sin_sq_add_cos_sq Φ₀
    have hsq : Real.sqrt (J₀ ^ 2 - C) ^ 2 = J₀ ^ 2 - C := Real.sq_sqrt (sub_nonneg.mpr hC_lt.le)
    have hid : C + (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀) ^ 2 +
        (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀) ^ 2 = J₀ ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
      linear_combination (J₀ ^ 2 - C) * hsc
    change Real.sqrt (C + (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀) ^ 2 +
      (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀) ^ 2) = J₀
    rw [hid, Real.sqrt_sq hJ₀_pos.le]
  rw [su11HyperboloidMap_coe, su11HyperboloidCoord_def, hS, toHyperboloid_coe,
    toHyperboloidCoord_def]
  dsimp only
  change (su11TransX (boostSU11 τ) J₀ (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀)
      (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀),
    su11TransY (boostSU11 τ) J₀ (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀)
      (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀)) = _
  rw [su11TransX_boostSU11, su11TransY_boostSU11, boostX_def]
  exact Prod.ext (by ring) rfl

theorem bounceJ_sq_eq {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) :
    bounceJ C J₀ Φ₀ ^ 2 = J₀ ^ 2 * Real.sin Φ₀ ^ 2 + C * Real.cos Φ₀ ^ 2 := by
  rw [bounceJ_def, Real.sq_sqrt (by positivity)]

theorem bounceJ_pos {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) :
    0 < bounceJ C J₀ Φ₀ := by
  rw [bounceJ_def]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hJ₀)
    (sq_pos_iff.mpr hsin)) (mul_nonneg hC (sq_nonneg _)))

theorem boostJ_sq_sub_boostX_sq {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_le : C ≤ J₀ ^ 2) (τ : ℝ) :
    boostJ C J₀ Φ₀ τ ^ 2 - boostX C J₀ Φ₀ τ ^ 2 = bounceJ C J₀ Φ₀ ^ 2 := by
  set X₀ := Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀
  have hX₀ : X₀ ^ 2 = (J₀ ^ 2 - C) * Real.cos Φ₀ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hC_le)]
  have hJ : boostJ C J₀ Φ₀ τ = J₀ * Real.cosh τ + X₀ * Real.sinh τ := by
    rw [boostJ_def]; dsimp [X₀]; ring
  have hX : boostX C J₀ Φ₀ τ = J₀ * Real.sinh τ + X₀ * Real.cosh τ := by
    rw [boostX_def]; dsimp [X₀]; ring
  rw [hJ, hX, bounceJ_sq_eq hC]
  have hch := Real.cosh_sq_sub_sinh_sq τ
  have hsc := Real.sin_sq_add_cos_sq Φ₀
  calc (J₀ * Real.cosh τ + X₀ * Real.sinh τ) ^ 2 -
        (J₀ * Real.sinh τ + X₀ * Real.cosh τ) ^ 2
      = (J₀ ^ 2 - X₀ ^ 2) * (Real.cosh τ ^ 2 - Real.sinh τ ^ 2) := by ring
    _ = J₀ ^ 2 - (J₀ ^ 2 - C) * Real.cos Φ₀ ^ 2 := by rw [hch, mul_one, hX₀]
    _ = J₀ ^ 2 * Real.sin Φ₀ ^ 2 + C * Real.cos Φ₀ ^ 2 := by linear_combination -J₀ ^ 2 * hsc

theorem boostJ_sq_sub_eq {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_le : C ≤ J₀ ^ 2) (τ : ℝ) :
    boostJ C J₀ Φ₀ τ ^ 2 - C =
      boostX C J₀ Φ₀ τ ^ 2 + (J₀ ^ 2 - C) * Real.sin Φ₀ ^ 2 := by
  have h1 := boostJ_sq_sub_boostX_sq (Φ₀ := Φ₀) hC hC_le τ
  rw [bounceJ_sq_eq hC] at h1
  linear_combination h1 + C * Real.sin_sq_add_cos_sq Φ₀

theorem boostX_div_J₀_mem_Ioo {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) :
    Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀ / J₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hcos_lt : Real.cos Φ₀ ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq Φ₀, sq_pos_iff.mpr hsin]
  have hsq : (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀) ^ 2 < J₀ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hC_lt.le)]
    rcases eq_or_lt_of_le (sq_nonneg (Real.cos Φ₀)) with hc0 | hc_pos
    · rw [← hc0, mul_zero]; positivity
    · have h1 : (J₀ ^ 2 - C) * Real.cos Φ₀ ^ 2 ≤ J₀ ^ 2 * Real.cos Φ₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hc_pos.le
      have h2 : J₀ ^ 2 * Real.cos Φ₀ ^ 2 < J₀ ^ 2 * 1 :=
        mul_lt_mul_of_pos_left hcos_lt (sq_pos_of_pos hJ₀)
      linarith
  have hdiv : (Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀ / J₀) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos hJ₀)]; exact hsq
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact hyperbolic bounce factorization `J(τ) = J_b cosh(τ - τ_b)`. -/
theorem boostJ_eq_bounceJ_mul_cosh {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    boostJ C J₀ Φ₀ τ = bounceJ C J₀ Φ₀ * Real.cosh (τ - bounceTau C J₀ Φ₀) := by
  set r := Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀ / J₀
  have hr := boostX_div_J₀_mem_Ioo hC hC_lt hJ₀ hsin
  have h1r : 1 - r ^ 2 = bounceJ C J₀ Φ₀ ^ 2 / J₀ ^ 2 := by
    dsimp [r]
    rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hC_lt.le),
      bounceJ_sq_eq hC, one_sub_div (pow_ne_zero 2 hJ₀.ne')]
    congr 1
    linear_combination -J₀ ^ 2 * Real.sin_sq_add_cos_sq Φ₀
  have hJb_pos : 0 < bounceJ C J₀ Φ₀ := bounceJ_pos hC hJ₀ hsin
  have hsq_r : Real.sqrt (1 - r ^ 2) = bounceJ C J₀ Φ₀ / J₀ := by
    rw [h1r, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hJb_pos.le, Real.sqrt_sq hJ₀.le]
  have hch : Real.cosh (bounceTau C J₀ Φ₀) = J₀ / bounceJ C J₀ Φ₀ := by
    rw [bounceTau_def, Real.cosh_neg, Real.cosh_artanh hr, hsq_r, one_div_div]
  have hsh : Real.sinh (bounceTau C J₀ Φ₀) = -(Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀) /
      bounceJ C J₀ Φ₀ := by
    rw [bounceTau_def, Real.sinh_neg, Real.sinh_artanh hr, hsq_r]
    change -(r / (bounceJ C J₀ Φ₀ / J₀)) = _
    dsimp [r]
    field_simp [hJ₀.ne', hJb_pos.ne']
  rw [Real.cosh_sub, hch, hsh, boostJ_def]
  field_simp [hJb_pos.ne']
  ring

/-- Exact hyperbolic bounce factorization `X(τ) = J_b sinh(τ - τ_b)`. -/
theorem boostX_eq_bounceJ_mul_sinh {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    boostX C J₀ Φ₀ τ = bounceJ C J₀ Φ₀ * Real.sinh (τ - bounceTau C J₀ Φ₀) := by
  set r := Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀ / J₀
  have hr := boostX_div_J₀_mem_Ioo hC hC_lt hJ₀ hsin
  have h1r : 1 - r ^ 2 = bounceJ C J₀ Φ₀ ^ 2 / J₀ ^ 2 := by
    dsimp [r]
    rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hC_lt.le),
      bounceJ_sq_eq hC, one_sub_div (pow_ne_zero 2 hJ₀.ne')]
    congr 1
    linear_combination -J₀ ^ 2 * Real.sin_sq_add_cos_sq Φ₀
  have hJb_pos : 0 < bounceJ C J₀ Φ₀ := bounceJ_pos hC hJ₀ hsin
  have hsq_r : Real.sqrt (1 - r ^ 2) = bounceJ C J₀ Φ₀ / J₀ := by
    rw [h1r, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hJb_pos.le, Real.sqrt_sq hJ₀.le]
  have hch : Real.cosh (bounceTau C J₀ Φ₀) = J₀ / bounceJ C J₀ Φ₀ := by
    rw [bounceTau_def, Real.cosh_neg, Real.cosh_artanh hr, hsq_r, one_div_div]
  have hsh : Real.sinh (bounceTau C J₀ Φ₀) = -(Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀) /
      bounceJ C J₀ Φ₀ := by
    rw [bounceTau_def, Real.sinh_neg, Real.sinh_artanh hr, hsq_r]
    change -(r / (bounceJ C J₀ Φ₀ / J₀)) = _
    dsimp [r]
    field_simp [hJ₀.ne', hJb_pos.ne']
  rw [Real.sinh_sub, hch, hsh, boostX_def]
  field_simp [hJb_pos.ne']
  ring

theorem boostJ_pos {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) : 0 < boostJ C J₀ Φ₀ τ := by
  rw [boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin τ]
  exact mul_pos (bounceJ_pos hC hJ₀ hsin) (Real.cosh_pos _)

theorem C_lt_boostJ_sq {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) : C < boostJ C J₀ Φ₀ τ ^ 2 := by
  rw [sub_pos.symm, boostJ_sq_sub_eq hC hC_lt.le τ]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (sub_pos.mpr hC_lt) (sq_pos_iff.mpr hsin))

theorem abs_boostX_div_sqrt_lt_one {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    |boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)| < 1 := by
  have hJC := C_lt_boostJ_sq hC hC_lt hsin τ
  have hden : 0 < boostJ C J₀ Φ₀ τ ^ 2 - C := sub_pos.mpr hJC
  have hden_sq : Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 2 = boostJ C J₀ Φ₀ τ ^ 2 - C :=
    Real.sq_sqrt hden.le
  have hY : 0 < (J₀ ^ 2 - C) * Real.sin Φ₀ ^ 2 :=
    mul_pos (sub_pos.mpr hC_lt) (sq_pos_iff.mpr hsin)
  have hsq : (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) ^ 2 < 1 := by
    rw [div_pow, hden_sq, div_lt_one hden, boostJ_sq_sub_eq hC hC_lt.le τ]
    linarith
  rw [abs_lt]
  exact ⟨by nlinarith, by nlinarith⟩

theorem boostX_div_sqrt_mem_Ioo {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ∈ Set.Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (abs_boostX_div_sqrt_lt_one hC hC_lt hsin τ)

@[simp]
theorem boostJ_zero (C J₀ Φ₀ : ℝ) : boostJ C J₀ Φ₀ 0 = J₀ := by
  simp [boostJ_def]

theorem boostX_zero (C J₀ Φ₀ : ℝ) :
    boostX C J₀ Φ₀ 0 = Real.sqrt (J₀ ^ 2 - C) * Real.cos Φ₀ := by
  simp [boostX_def]

theorem boostPhiCorr_zero {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hC_lt : C < J₀ ^ 2) (hΦ : Φ₀ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hεsin : 0 < ε * Real.sin Φ₀) :
    boostPhiCorr ε C J₀ Φ₀ 0 = Φ₀ := by
  rw [boostPhiCorr_def, boostJ_zero, boostX_zero]
  have hsqrt_pos : 0 < Real.sqrt (J₀ ^ 2 - C) := Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)
  rw [mul_div_cancel_left₀ _ hsqrt_pos.ne']
  rcases hε with rfl | rfl
  · rw [one_mul] at hεsin
    have hΦ0 : 0 ≤ Φ₀ := by
      by_contra hlt; push Not at hlt
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [hΦ.1])
      rw [Real.sin_neg] at this; linarith
    rw [one_mul]
    exact Real.arccos_cos hΦ0 hΦ.2.le
  · rw [neg_one_mul] at hεsin
    have hΦ0 : Φ₀ ≤ 0 := by
      by_contra hgt; push Not at hgt
      linarith [Real.sin_pos_of_pos_of_lt_pi hgt hΦ.2]
    rw [← Real.cos_neg, Real.arccos_cos (neg_nonneg.mpr hΦ0) (by linarith [hΦ.1])]
    ring

theorem cos_boostPhiCorr {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hC : 0 ≤ C)
    (hC_lt : C < J₀ ^ 2) (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    Real.cos (boostPhiCorr ε C J₀ Φ₀ τ) =
      boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := by
  have hr := boostX_div_sqrt_mem_Ioo hC hC_lt hsin τ
  rw [boostPhiCorr_def]
  rcases hε with rfl | rfl
  · rw [one_mul, Real.cos_arccos hr.1.le hr.2.le]
  · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos hr.1.le hr.2.le]

theorem sin_boostPhiCorr {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hC : 0 ≤ C)
    (hC_lt : C < J₀ ^ 2) (hεsin : 0 < ε * Real.sin Φ₀) (τ : ℝ) :
    Real.sin (boostPhiCorr ε C J₀ Φ₀ τ) =
      Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := by
  have hsin : Real.sin Φ₀ ≠ 0 := fun h ↦ by simp [h] at hεsin
  have hJC : 0 < boostJ C J₀ Φ₀ τ ^ 2 - C := sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ)
  have hS_pos : 0 < Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := Real.sqrt_pos.mpr hJC
  have hS0_pos : 0 < Real.sqrt (J₀ ^ 2 - C) := Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)
  have h1r : 1 - (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) ^ 2 =
      ((Real.sqrt (J₀ ^ 2 - C) * |Real.sin Φ₀|) / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hC_lt.le), sq_abs,
      Real.sq_sqrt hJC.le, one_sub_div hJC.ne', boostJ_sq_sub_eq hC hC_lt.le τ]
    ring
  rw [boostPhiCorr_def]
  have harc : Real.sin (Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C))) =
      Real.sqrt (J₀ ^ 2 - C) * |Real.sin Φ₀| / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := by
    rw [Real.sin_arccos, h1r, Real.sqrt_sq (by positivity)]
  rcases hε with rfl | rfl
  · rw [one_mul] at hεsin
    rw [one_mul, harc, abs_of_pos hεsin]
  · rw [neg_one_mul] at hεsin
    rw [neg_one_mul, Real.sin_neg, harc, abs_of_neg (by linarith)]
    ring

theorem boostPhiCorr_mem_Ioo {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hC : 0 ≤ C)
    (hC_lt : C < J₀ ^ 2) (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    boostPhiCorr ε C J₀ Φ₀ τ ∈ Set.Ioo (-Real.pi) Real.pi ∧
      0 < ε * boostPhiCorr ε C J₀ Φ₀ τ := by
  have hr := boostX_div_sqrt_mem_Ioo hC hC_lt hsin τ
  have harc_pos : 0 < Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) :=
    Real.arccos_pos.mpr hr.2
  have harc_lt : Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) < Real.pi :=
    Real.arccos_lt_pi.mpr hr.1
  rw [boostPhiCorr_def]
  rcases hε with rfl | rfl
  · exact ⟨⟨by linarith, by linarith⟩, by simpa using harc_pos⟩
  · exact ⟨⟨by linarith, by linarith⟩, by simpa using harc_pos⟩

/-- Exact conservation of the boost Hamiltonian `H(J(τ), Φ(τ), C) = √(J₀² - C) sin Φ₀`
(`RieSurfKin.tex`, eq. (38)). -/
theorem boostHamiltonian_conserved {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hC : 0 ≤ C)
    (hC_lt : C < J₀ ^ 2) (hεsin : 0 < ε * Real.sin Φ₀) (τ : ℝ) :
    Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) * Real.sin (boostPhiCorr ε C J₀ Φ₀ τ) =
      Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀ := by
  have hsin : Real.sin Φ₀ ≠ 0 := fun h ↦ by simp [h] at hεsin
  have hden : Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ))).ne'
  rw [sin_boostPhiCorr hε hC hC_lt hεsin τ, mul_div_cancel₀ _ hden]

private lemma hasDerivAt_boostJ_eq_boostX (C J₀ Φ₀ τ : ℝ) :
    HasDerivAt (boostJ C J₀ Φ₀) (boostX C J₀ Φ₀ τ) τ := by
  have h1 := (Real.hasDerivAt_cosh τ).const_mul J₀
  have h2 := ((Real.hasDerivAt_sinh τ).const_mul (Real.sqrt (J₀ ^ 2 - C))).mul_const (Real.cos Φ₀)
  change HasDerivAt (boostJ C J₀ Φ₀) _ τ
  exact (h1.add h2).congr_deriv (by rw [boostX_def])

private lemma hasDerivAt_boostX_eq_boostJ (C J₀ Φ₀ τ : ℝ) :
    HasDerivAt (boostX C J₀ Φ₀) (boostJ C J₀ Φ₀ τ) τ := by
  have h1 := (Real.hasDerivAt_sinh τ).const_mul J₀
  have h2 := ((Real.hasDerivAt_cosh τ).const_mul (Real.sqrt (J₀ ^ 2 - C))).mul_const (Real.cos Φ₀)
  change HasDerivAt (boostX C J₀ Φ₀) _ τ
  exact (h1.add h2).congr_deriv (by rw [boostJ_def])

/-- First Hamilton equation `∂_τ J = √(J² - C) cos Φ` (`RieSurfKin.tex`, eq. (36)). -/
theorem hasDerivAt_boostJ {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hC : 0 ≤ C)
    (hC_lt : C < J₀ ^ 2) (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    HasDerivAt (boostJ C J₀ Φ₀)
      (Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) * Real.cos (boostPhiCorr ε C J₀ Φ₀ τ)) τ := by
  have hden : Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ))).ne'
  refine (hasDerivAt_boostJ_eq_boostX C J₀ Φ₀ τ).congr_deriv ?_
  rw [cos_boostPhiCorr hε hC hC_lt hsin τ, mul_div_cancel₀ _ hden]

private lemma hasDerivAt_boostX_div_sqrt {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) :
    HasDerivAt (fun t ↦ boostX C J₀ Φ₀ t / Real.sqrt (boostJ C J₀ Φ₀ t ^ 2 - C))
      (boostJ C J₀ Φ₀ τ * (J₀ ^ 2 - C) * Real.sin Φ₀ ^ 2 /
        (Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 3)) τ := by
  have hJC : 0 < boostJ C J₀ Φ₀ τ ^ 2 - C := sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ)
  have hS_pos : 0 < Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := Real.sqrt_pos.mpr hJC
  have hJ := hasDerivAt_boostJ_eq_boostX C J₀ Φ₀ τ
  have hX := hasDerivAt_boostX_eq_boostJ C J₀ Φ₀ τ
  have hS : HasDerivAt (fun t ↦ Real.sqrt (boostJ C J₀ Φ₀ t ^ 2 - C))
      (boostJ C J₀ Φ₀ τ * boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) τ := by
    have hJ2 : HasDerivAt (fun t ↦ boostJ C J₀ Φ₀ t ^ 2 - C)
        (2 * boostJ C J₀ Φ₀ τ * boostX C J₀ Φ₀ τ) τ := by
      have hp := (hJ.pow 2).sub_const C
      change HasDerivAt (fun t ↦ boostJ C J₀ Φ₀ t ^ 2 - C) _ τ at hp
      exact hp.congr_deriv (by ring)
    exact (hJ2.sqrt hJC.ne').congr_deriv (by ring)
  refine (hX.div hS hS_pos.ne').congr_deriv ?_
  have hS2 : Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 2 = boostJ C J₀ Φ₀ τ ^ 2 - C :=
    Real.sq_sqrt hJC.le
  have hcas := boostJ_sq_sub_eq (Φ₀ := Φ₀) hC hC_lt.le τ
  calc (boostJ C J₀ Φ₀ τ * Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) -
          boostX C J₀ Φ₀ τ * (boostJ C J₀ Φ₀ τ * boostX C J₀ Φ₀ τ /
            Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C))) /
          Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 2
      = boostJ C J₀ Φ₀ τ * (Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 2 - boostX C J₀ Φ₀ τ ^ 2) /
          Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 3 := by
        field_simp [hS_pos.ne']
    _ = boostJ C J₀ Φ₀ τ * (J₀ ^ 2 - C) * Real.sin Φ₀ ^ 2 /
          Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 3 := by
        rw [hS2, hcas]; ring

/-- Second Hamilton equation `∂_τ Φ = -(J / √(J² - C)) sin Φ` (`RieSurfKin.tex`, eq. (37)). -/
theorem hasDerivAt_boostPhiCorr {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hC : 0 ≤ C)
    (hC_lt : C < J₀ ^ 2) (hεsin : 0 < ε * Real.sin Φ₀) (τ : ℝ) :
    HasDerivAt (boostPhiCorr ε C J₀ Φ₀)
      (-(boostJ C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) *
        Real.sin (boostPhiCorr ε C J₀ Φ₀ τ)) τ := by
  have hsin : Real.sin Φ₀ ≠ 0 := fun h ↦ by simp [h] at hεsin
  have hr := boostX_div_sqrt_mem_Ioo hC hC_lt hsin τ
  have hJC : 0 < boostJ C J₀ Φ₀ τ ^ 2 - C := sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ)
  have hS_pos : 0 < Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := Real.sqrt_pos.mpr hJC
  have hS0_pos : 0 < Real.sqrt (J₀ ^ 2 - C) := Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)
  have harc := (Real.hasDerivAt_arccos hr.1.ne' hr.2.ne).comp τ
    (hasDerivAt_boostX_div_sqrt hC hC_lt hsin τ)
  have hfull := harc.const_mul ε
  change HasDerivAt (boostPhiCorr ε C J₀ Φ₀) _ τ at hfull
  refine hfull.congr_deriv ?_
  have h1r : Real.sqrt (1 - (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) ^ 2) =
      Real.sqrt (J₀ ^ 2 - C) * |Real.sin Φ₀| / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := by
    rw [div_pow, Real.sq_sqrt hJC.le, one_sub_div hJC.ne', boostJ_sq_sub_eq hC hC_lt.le τ,
      show boostX C J₀ Φ₀ τ ^ 2 + (J₀ ^ 2 - C) * Real.sin Φ₀ ^ 2 - boostX C J₀ Φ₀ τ ^ 2 =
        (J₀ ^ 2 - C) * Real.sin Φ₀ ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (sub_nonneg.mpr hC_lt.le), Real.sqrt_sq_eq_abs]
  have hY : ε * |Real.sin Φ₀| = Real.sin Φ₀ := by
    rcases hε with rfl | rfl
    · rw [one_mul] at hεsin; rw [one_mul, abs_of_pos hεsin]
    · rw [neg_one_mul] at hεsin; rw [neg_one_mul, abs_of_neg (by linarith)]; ring
  rw [sin_boostPhiCorr hε hC hC_lt hεsin τ, h1r]
  have hS0_sq : Real.sqrt (J₀ ^ 2 - C) ^ 2 = J₀ ^ 2 - C := Real.sq_sqrt (sub_nonneg.mpr hC_lt.le)
  have habs_sq : |Real.sin Φ₀| ^ 2 = Real.sin Φ₀ ^ 2 := sq_abs _
  calc ε * (-(1 / (Real.sqrt (J₀ ^ 2 - C) * |Real.sin Φ₀| /
            Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C))) *
          (boostJ C J₀ Φ₀ τ * (J₀ ^ 2 - C) * Real.sin Φ₀ ^ 2 /
            Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 3))
      = -(boostJ C J₀ Φ₀ τ * (ε * |Real.sin Φ₀|) * (Real.sqrt (J₀ ^ 2 - C) ^ 2 * |Real.sin Φ₀|)) /
          (Real.sqrt (J₀ ^ 2 - C) * |Real.sin Φ₀| * Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 2) := by
        rw [hS0_sq, ← habs_sq]
        field_simp [hS_pos.ne', hS0_pos.ne', abs_ne_zero.mpr hsin]
    _ = -(boostJ C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) *
          (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) := by
        rw [hY, hS0_sq]
        field_simp [hS_pos.ne', hS0_pos.ne', abs_ne_zero.mpr hsin]
        rw [hS0_sq]

/-- Exact initial-time match between Hamilton's boost equations (36)–(37) and the Darboux
Poisson brackets `{J, H}_{darboux}`, `{Φ, H}_{darboux}` at `x₀ : offAxisCasimirOpen C`. -/
theorem hasDerivAt_boost_at_zero_eq_poissonBracket {C : ℝ} (hC : 0 ≤ C)
    (x₀ : offAxisCasimirOpen C) :
    let y₀ : admissibleOffAxisOpens := offAxisCasimirIncl C x₀
    let ε := sheetSign x₀.1.2
    let J₀ := JForm y₀
    let Φ₀ := PhiForm y₀
    HasDerivAt (boostJ C J₀ Φ₀)
        (darbouxTwoFormOffAxis.poissonBracket JForm (boostHamiltonian C) y₀) 0 ∧
      HasDerivAt (boostPhiCorr ε C J₀ Φ₀)
        (darbouxTwoFormOffAxis.poissonBracket PhiForm (boostHamiltonian C) y₀) 0 := by
  intro y₀ ε J₀ Φ₀
  have hC_lt : C < J₀ ^ 2 := by
    simpa [J₀, y₀, JForm_apply] using (mem_offAxisCasimirOpen_iff.mp x₀.2).2
  have hε : ε = 1 ∨ ε = -1 := by
    have hα : tildeAlpha x₀.1.2 ≠ 0 := by
      simpa [y₀, offAxisCasimirIncl_coe] using (mem_admissibleOffAxisOpens_iff.mp y₀.2).2
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact Or.inr (sheetSign_of_neg hneg)
    · exact Or.inl (sheetSign_of_pos hpos)
  have hεsin : 0 < ε * Real.sin Φ₀ := by
    simpa [ε, Φ₀, y₀, mul_comm] using sin_PhiForm_mul_sheetSign_pos y₀
  have hsin : Real.sin Φ₀ ≠ 0 := sin_PhiForm_ne_zero y₀
  have hΦ : Φ₀ ∈ Set.Ioo (-Real.pi) Real.pi := PhiForm_mem_Ioo_neg_pi_pi y₀
  have hJ := hasDerivAt_boostJ hε hC hC_lt hsin 0
  have hP := hasDerivAt_boostPhiCorr hε hC hC_lt hεsin 0
  rw [boostJ_zero, boostPhiCorr_zero hε hC_lt hΦ hεsin] at hJ hP
  rw [darbouxTwoFormOffAxis_poissonBracket_J_boostHamiltonian hC_lt, boostObservableX_def]
  rw [darbouxTwoFormOffAxis_poissonBracket_Phi_boostHamiltonian hC_lt]
  exact ⟨hJ, hP⟩

end BoostTrajectoriesAndODEs

/-! ### 3. Bounce Geometry, Monotonicity, Inflection Point, and `τ → ±∞` Limits -/

section BounceAndAsymptotics

@[simp]
theorem boostJ_bounceTau {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) :
    boostJ C J₀ Φ₀ (bounceTau C J₀ Φ₀) = bounceJ C J₀ Φ₀ := by
  rw [boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin, sub_self, Real.cosh_zero, mul_one]

@[simp]
theorem boostX_bounceTau {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) :
    boostX C J₀ Φ₀ (bounceTau C J₀ Φ₀) = 0 := by
  rw [boostX_eq_bounceJ_mul_sinh hC hC_lt hJ₀ hsin, sub_self, Real.sinh_zero, mul_zero]

@[simp]
theorem boostPhiCorr_bounceTau {ε C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) :
    boostPhiCorr ε C J₀ Φ₀ (bounceTau C J₀ Φ₀) = bouncePhi ε := by
  rw [boostPhiCorr_def, boostX_bounceTau hC hC_lt hJ₀ hsin, zero_div, Real.arccos_zero,
    bouncePhi_def]
  ring

theorem hasDerivAt_boostJ_bounceTau {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) :
    HasDerivAt (boostJ C J₀ Φ₀) 0 (bounceTau C J₀ Φ₀) := by
  simpa [boostX_bounceTau hC hC_lt hJ₀ hsin] using
    hasDerivAt_boostJ_eq_boostX C J₀ Φ₀ (bounceTau C J₀ Φ₀)

/-- Unique global strict minimum `J(τ_b) = J_b < J(τ)` for `τ ≠ τ_b`
(`RieSurfKin.tex`, eq. (39), Fig. 3a). -/
theorem bounceJ_lt_boostJ {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) {τ : ℝ} (hτ : τ ≠ bounceTau C J₀ Φ₀) :
    bounceJ C J₀ Φ₀ < boostJ C J₀ Φ₀ τ := by
  rw [boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin τ]
  have h1 : 1 < Real.cosh (τ - bounceTau C J₀ Φ₀) := Real.one_lt_cosh.mpr (sub_ne_zero.mpr hτ)
  nlinarith [bounceJ_pos hC hJ₀ hsin]

theorem bounceJ_le_boostJ {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) (τ : ℝ) : bounceJ C J₀ Φ₀ ≤ boostJ C J₀ Φ₀ τ := by
  rcases eq_or_ne τ (bounceTau C J₀ Φ₀) with rfl | hne
  · exact (boostJ_bounceTau hC hC_lt hJ₀ hsin).ge
  · exact (bounceJ_lt_boostJ hC hC_lt hJ₀ hsin hne).le

theorem strictAntiOn_boostJ_Iic {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) :
    StrictAntiOn (boostJ C J₀ Φ₀) (Set.Iic (bounceTau C J₀ Φ₀)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Set.mem_Iic] at ht₁ ht₂
  rw [boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin t₁,
    boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin t₂]
  have hcosh : Real.cosh (t₂ - bounceTau C J₀ Φ₀) < Real.cosh (t₁ - bounceTau C J₀ Φ₀) := by
    rw [← Real.cosh_neg (t₂ - bounceTau C J₀ Φ₀), ← Real.cosh_neg (t₁ - bounceTau C J₀ Φ₀)]
    exact Real.cosh_strictMonoOn (neg_nonneg.mpr (sub_nonpos.mpr ht₂))
      (neg_nonneg.mpr (sub_nonpos.mpr ht₁)) (by linarith)
  exact mul_lt_mul_of_pos_left hcosh (bounceJ_pos hC hJ₀ hsin)

theorem strictMonoOn_boostJ_Ici {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) :
    StrictMonoOn (boostJ C J₀ Φ₀) (Set.Ici (bounceTau C J₀ Φ₀)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin t₁,
    boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin t₂]
  exact mul_lt_mul_of_pos_left
    (Real.cosh_strictMonoOn (sub_nonneg.mpr ht₁) (sub_nonneg.mpr ht₂) (sub_lt_sub_right hlt _))
    (bounceJ_pos hC hJ₀ hsin)

/-- Strictly decreasing monotonic phase `Φ(τ)` on the positive sheet `ε = 1` (Fig. 3b). -/
theorem strictAnti_boostPhiCorr_of_pos {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : 0 < Real.sin Φ₀) : StrictAnti (boostPhiCorr 1 C J₀ Φ₀) := by
  refine strictAnti_of_deriv_neg fun τ ↦ ?_
  have hd := hasDerivAt_boostPhiCorr (Or.inl rfl) hC hC_lt (by simpa using hsin) τ
  rw [hd.deriv, sin_boostPhiCorr (Or.inl rfl) hC hC_lt (by simpa using hsin) τ]
  have h1 := boostJ_pos hC hC_lt hJ₀ hsin.ne' τ
  have h2 := C_lt_boostJ_sq hC hC_lt hsin.ne' τ
  have h3 : 0 < Real.sqrt (J₀ ^ 2 - C) := Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)
  have h4 : 0 < Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := Real.sqrt_pos.mpr (sub_pos.mpr h2)
  rw [neg_mul]
  exact neg_neg_of_pos (mul_pos (div_pos h1 h4) (div_pos (mul_pos h3 hsin) h4))

/-- Strictly increasing monotonic phase `Φ(τ)` on the negative sheet `ε = -1`. -/
theorem strictMono_boostPhiCorr_of_neg {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ < 0) : StrictMono (boostPhiCorr (-1) C J₀ Φ₀) := by
  refine strictMono_of_deriv_pos fun τ ↦ ?_
  have hεsin : 0 < (-1 : ℝ) * Real.sin Φ₀ := by linarith
  have hd := hasDerivAt_boostPhiCorr (Or.inr rfl) hC hC_lt hεsin τ
  rw [hd.deriv, sin_boostPhiCorr (Or.inr rfl) hC hC_lt hεsin τ]
  have h1 := boostJ_pos hC hC_lt hJ₀ hsin.ne τ
  have h2 := C_lt_boostJ_sq hC hC_lt hsin.ne τ
  have h3 : 0 < Real.sqrt (J₀ ^ 2 - C) := Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)
  have h4 : 0 < Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) := Real.sqrt_pos.mpr (sub_pos.mpr h2)
  rw [show -(boostJ C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) *
      (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) =
      (boostJ C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) *
        (Real.sqrt (J₀ ^ 2 - C) * (-Real.sin Φ₀) / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) by
    ring]
  exact mul_pos (div_pos h1 h4) (div_pos (mul_pos h3 (by linarith)) h4)

/-- Second time derivative of `Φ_corr` along a boost trajectory, exhibiting the inflection point
at `τ = τ_b` (Fig. 3b). -/
theorem hasDerivAt_deriv_boostPhiCorr {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hC : 0 ≤ C)
    (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀) (hεsin : 0 < ε * Real.sin Φ₀) (τ : ℝ) :
    HasDerivAt (deriv (boostPhiCorr ε C J₀ Φ₀))
      (Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀ *
        (bounceJ C J₀ Φ₀ * Real.sinh (τ - bounceTau C J₀ Φ₀)) *
        (boostJ C J₀ Φ₀ τ ^ 2 + C) / (boostJ C J₀ Φ₀ τ ^ 2 - C) ^ 2) τ := by
  have hsin : Real.sin Φ₀ ≠ 0 := fun h ↦ by simp [h] at hεsin
  have hfun : deriv (boostPhiCorr ε C J₀ Φ₀) = fun t ↦
      -(Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀) *
        (boostJ C J₀ Φ₀ t / (boostJ C J₀ Φ₀ t ^ 2 - C)) := by
    funext t
    have hJC : 0 < boostJ C J₀ Φ₀ t ^ 2 - C := sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin t)
    have hS : Real.sqrt (boostJ C J₀ Φ₀ t ^ 2 - C) ^ 2 = boostJ C J₀ Φ₀ t ^ 2 - C :=
      Real.sq_sqrt hJC.le
    rw [(hasDerivAt_boostPhiCorr hε hC hC_lt hεsin t).deriv,
      sin_boostPhiCorr hε hC hC_lt hεsin t]
    field_simp [(Real.sqrt_pos.mpr hJC).ne']
    rw [hS]
  rw [hfun]
  have hJC : boostJ C J₀ Φ₀ τ ^ 2 - C ≠ 0 :=
    (sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ)).ne'
  have hJ := hasDerivAt_boostJ_eq_boostX C J₀ Φ₀ τ
  have hden : HasDerivAt (fun t ↦ boostJ C J₀ Φ₀ t ^ 2 - C)
      (2 * boostJ C J₀ Φ₀ τ * boostX C J₀ Φ₀ τ) τ := by
    have hp := (hJ.pow 2).sub_const C
    change HasDerivAt (fun t ↦ boostJ C J₀ Φ₀ t ^ 2 - C) _ τ at hp
    exact hp.congr_deriv (by ring)
  have hq := (hJ.div hden hJC).const_mul (-(Real.sqrt (J₀ ^ 2 - C) * Real.sin Φ₀))
  refine hq.congr_deriv ?_
  rw [boostX_eq_bounceJ_mul_sinh hC hC_lt hJ₀ hsin τ]
  field_simp [hJC]
  ring

theorem deriv_deriv_boostPhiCorr_eq_zero_iff {ε C J₀ Φ₀ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀) (hεsin : 0 < ε * Real.sin Φ₀) (τ : ℝ) :
    deriv (deriv (boostPhiCorr ε C J₀ Φ₀)) τ = 0 ↔ τ = bounceTau C J₀ Φ₀ := by
  have hsin : Real.sin Φ₀ ≠ 0 := fun h ↦ by simp [h] at hεsin
  rw [(hasDerivAt_deriv_boostPhiCorr hε hC hC_lt hJ₀ hεsin τ).deriv]
  have hS0 : Real.sqrt (J₀ ^ 2 - C) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)).ne'
  have hJb : bounceJ C J₀ Φ₀ ≠ 0 := (bounceJ_pos hC hJ₀ hsin).ne'
  have hJC_pos : 0 < boostJ C J₀ Φ₀ τ ^ 2 - C := sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ)
  have hJpC_pos : 0 < boostJ C J₀ Φ₀ τ ^ 2 + C :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (boostJ_pos hC hC_lt hJ₀ hsin τ)) hC
  rw [div_eq_zero_iff]
  simp only [pow_ne_zero 2 hJC_pos.ne', or_false, mul_eq_zero, hS0, hsin, hJb, hJpC_pos.ne',
    false_or, or_false]
  rw [Real.sinh_eq_zero, sub_eq_zero]

private lemma tendsto_sub_const_atTop (c : ℝ) :
    Tendsto (fun τ : ℝ ↦ τ - c) atTop atTop := by
  simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id

private lemma tendsto_sub_const_atBot (c : ℝ) :
    Tendsto (fun τ : ℝ ↦ τ - c) atBot atBot := by
  simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-c) tendsto_id

/-- Asymptotic growth `J(τ) → +∞` as `τ → +∞` (Fig. 3a). -/
theorem tendsto_boostJ_atTop {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) : Tendsto (boostJ C J₀ Φ₀) atTop atTop := by
  rw [show boostJ C J₀ Φ₀ = fun τ ↦ bounceJ C J₀ Φ₀ * Real.cosh (τ - bounceTau C J₀ Φ₀) from
    funext (boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin)]
  exact (Real.tendsto_cosh_atTop.comp
    (tendsto_sub_const_atTop (bounceTau C J₀ Φ₀))).const_mul_atTop (bounceJ_pos hC hJ₀ hsin)

/-- Asymptotic growth `J(τ) → +∞` as `τ → -∞` (Fig. 3a). -/
theorem tendsto_boostJ_atBot {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2) (hJ₀ : 0 < J₀)
    (hsin : Real.sin Φ₀ ≠ 0) : Tendsto (boostJ C J₀ Φ₀) atBot atTop := by
  rw [show boostJ C J₀ Φ₀ = fun τ ↦ bounceJ C J₀ Φ₀ * Real.cosh (τ - bounceTau C J₀ Φ₀) from
    funext (boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin)]
  exact (Real.tendsto_cosh_atBot.comp
    (tendsto_sub_const_atBot (bounceTau C J₀ Φ₀))).const_mul_atTop (bounceJ_pos hC hJ₀ hsin)

private lemma tendsto_boostX_div_sqrt_atTop {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) :
    Tendsto (fun τ ↦ boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) atTop (𝓝 1) := by
  have hJb : 0 < bounceJ C J₀ Φ₀ := bounceJ_pos hC hJ₀ hsin
  have hcosh_atTop : Tendsto (fun τ ↦ Real.cosh (τ - bounceTau C J₀ Φ₀)) atTop atTop :=
    Real.tendsto_cosh_atTop.comp (tendsto_sub_const_atTop (bounceTau C J₀ Φ₀))
  have htanh : Tendsto (fun τ ↦ Real.tanh (τ - bounceTau C J₀ Φ₀)) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_sub_const_atTop (bounceTau C J₀ Φ₀))
  have hinv_cosh : Tendsto (fun τ ↦ 1 - C / (bounceJ C J₀ Φ₀ ^ 2 *
      Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)) atTop (𝓝 1) := by
    have hden : Tendsto (fun τ ↦ bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)
        atTop atTop :=
      (tendsto_pow_atTop two_ne_zero |>.comp hcosh_atTop).const_mul_atTop (sq_pos_of_pos hJb)
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hden)
  have hden_lim : Tendsto (fun τ ↦ Real.sqrt (1 - C / (bounceJ C J₀ Φ₀ ^ 2 *
      Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hinv_cosh
    rw [Real.sqrt_one] at h
    exact h
  have hdiv : Tendsto (fun τ ↦ Real.tanh (τ - bounceTau C J₀ Φ₀) /
      Real.sqrt (1 - C / (bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)))
      atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using htanh.div hden_lim one_ne_zero
  refine hdiv.congr' (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  have hch_pos : 0 < Real.cosh (τ - bounceTau C J₀ Φ₀) := Real.cosh_pos _
  rw [boostX_eq_bounceJ_mul_sinh hC hC_lt hJ₀ hsin τ,
    boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin τ, Real.tanh_eq_sinh_div_cosh]
  have hrad : bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2 - C =
      (bounceJ C J₀ Φ₀ * Real.cosh (τ - bounceTau C J₀ Φ₀)) ^ 2 *
        (1 - C / (bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)) := by
    field_simp [hJb.ne', hch_pos.ne']
  rw [mul_pow, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hJb hch_pos).le]
  field_simp [hJb.ne', hch_pos.ne']

private lemma tendsto_boostX_div_sqrt_atBot {C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) :
    Tendsto (fun τ ↦ boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) atBot (𝓝 (-1)) := by
  have hJb : 0 < bounceJ C J₀ Φ₀ := bounceJ_pos hC hJ₀ hsin
  have hcosh_atTop : Tendsto (fun τ ↦ Real.cosh (τ - bounceTau C J₀ Φ₀)) atBot atTop :=
    Real.tendsto_cosh_atBot.comp (tendsto_sub_const_atBot (bounceTau C J₀ Φ₀))
  have htanh : Tendsto (fun τ ↦ Real.tanh (τ - bounceTau C J₀ Φ₀)) atBot (𝓝 (-1)) :=
    Real.tendsto_tanh_atBot.comp (tendsto_sub_const_atBot (bounceTau C J₀ Φ₀))
  have hinv_cosh : Tendsto (fun τ ↦ 1 - C / (bounceJ C J₀ Φ₀ ^ 2 *
      Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)) atBot (𝓝 1) := by
    have hden : Tendsto (fun τ ↦ bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)
        atBot atTop :=
      (tendsto_pow_atTop two_ne_zero |>.comp hcosh_atTop).const_mul_atTop (sq_pos_of_pos hJb)
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hden)
  have hden_lim : Tendsto (fun τ ↦ Real.sqrt (1 - C / (bounceJ C J₀ Φ₀ ^ 2 *
      Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2))) atBot (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hinv_cosh
    rw [Real.sqrt_one] at h
    exact h
  have hdiv : Tendsto (fun τ ↦ Real.tanh (τ - bounceTau C J₀ Φ₀) /
      Real.sqrt (1 - C / (bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)))
      atBot (𝓝 (-1)) := by
    simpa only [Pi.div_def, div_one] using htanh.div hden_lim one_ne_zero
  refine hdiv.congr' (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  have hch_pos : 0 < Real.cosh (τ - bounceTau C J₀ Φ₀) := Real.cosh_pos _
  rw [boostX_eq_bounceJ_mul_sinh hC hC_lt hJ₀ hsin τ,
    boostJ_eq_bounceJ_mul_cosh hC hC_lt hJ₀ hsin τ, Real.tanh_eq_sinh_div_cosh]
  have hrad : bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2 - C =
      (bounceJ C J₀ Φ₀ * Real.cosh (τ - bounceTau C J₀ Φ₀)) ^ 2 *
        (1 - C / (bounceJ C J₀ Φ₀ ^ 2 * Real.cosh (τ - bounceTau C J₀ Φ₀) ^ 2)) := by
    field_simp [hJb.ne', hch_pos.ne']
  rw [mul_pow, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hJb hch_pos).le]
  field_simp [hJb.ne', hch_pos.ne']

/-- Asymptotic future phase limit `Φ(τ) → 0` as `τ → +∞` (Fig. 3b). -/
theorem tendsto_boostPhiCorr_atTop {ε C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) : Tendsto (boostPhiCorr ε C J₀ Φ₀) atTop (𝓝 0) := by
  have harc : Tendsto (fun τ ↦
      Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C))) atTop (𝓝 0) := by
    have h := (Real.continuous_arccos.tendsto 1).comp
      (tendsto_boostX_div_sqrt_atTop hC hC_lt hJ₀ hsin)
    rw [Real.arccos_one] at h
    exact h
  rw [show boostPhiCorr ε C J₀ Φ₀ = fun τ ↦
      ε * Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) from
    funext (boostPhiCorr_def ε C J₀ Φ₀)]
  simpa only [mul_zero] using harc.const_mul ε

/-- Asymptotic past phase limit `Φ(τ) → ε π` as `τ → -∞` (Fig. 3b). -/
theorem tendsto_boostPhiCorr_atBot {ε C J₀ Φ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hJ₀ : 0 < J₀) (hsin : Real.sin Φ₀ ≠ 0) :
    Tendsto (boostPhiCorr ε C J₀ Φ₀) atBot (𝓝 (ε * Real.pi)) := by
  have harc : Tendsto (fun τ ↦
      Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)))
      atBot (𝓝 Real.pi) := by
    have h := (Real.continuous_arccos.tendsto (-1)).comp
      (tendsto_boostX_div_sqrt_atBot hC hC_lt hJ₀ hsin)
    rw [Real.arccos_neg_one] at h
    exact h
  rw [show boostPhiCorr ε C J₀ Φ₀ = fun τ ↦
      ε * Real.arccos (boostX C J₀ Φ₀ τ / Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C)) from
    funext (boostPhiCorr_def ε C J₀ Φ₀)]
  exact harc.const_mul ε

end BounceAndAsymptotics

end Papers.arxiv_1608_05340

end
