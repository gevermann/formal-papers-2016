module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaohang Yu, Zefeng Yu, Yi Xu, and Yisheng
   Song, "An adaptive gradient method for computing generalized tensor eigenpairs",
   arXiv:1601.01399v1 (Gradient_methods.tex), https://arxiv.org/abs/1601.01399. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Generalized Tensor Eigenpairs, Rayleigh Quotient Calculus, and Z/H Reductions

Formalization of the generalized tensor eigenpair problem, its reductions to Z- and H-eigenpairs,
Rayleigh quotient gradient and Hessian formulas, tangency and constrained stationarity equivalence,
vanishing-gradient KKT characterization, sphere boundedness, and Lipschitz continuity of the
gradient on the unit sphere, following Section 1 and Section 3 of Gaohang Yu, Zefeng Yu, Yi Xu,
and Yisheng Song, *"An adaptive gradient method for computing generalized tensor eigenpairs"*,
`arXiv:1601.01399v1` (`Gradient_methods.tex`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_1601_01399`:

* Euclidean norm API: `l2Norm`, `l2Norm_def`, `l2Norm_eq_sqrt_dotProduct`, `l2Norm_sq`,
  `l2Norm_nonneg`, `l2Norm_zero`, `l2Norm_neg`, `l2Norm_smul`, `l2Norm_eq_zero_iff`,
  `l2Norm_pos_iff`, `l2Norm_add_le`, `l2Norm_sub_le`, `l2Norm_sub_comm`,
  `abs_dotProduct_le_l2Norm_mul`, `mem_l2UnitSphere_iff_l2Norm`, `coord_abs_le_l2Norm`,
  `norm_le_l2Norm`, `l2Norm_le_sqrt_card_mul_norm`.
* Z-identity tensor: `zEigenRaw`, `zEigenTensor`, `isSymmetric_zEigenTensor`,
  `homogForm_zEigenTensor`, `isPosDef_zEigenTensor`, `vecContract_zEigenTensor`,
  `vecContract_zEigenTensor_of_mem_l2UnitSphere`.
* Rayleigh quotient, gradient, and Hessian: `dotCLM`, `matrixCLM`, `symmOuterProd`,
  `rayleighQuot`, `rayleighGrad`, `rayleighHessian`, `hasFDerivAt_rayleighQuot`,
  `fderiv_rayleighQuot_apply`, `hasGradientAt_rayleighQuot`, `gradient_rayleighQuot_eq`,
  `isSymm_rayleighHessian`, `isHermitian_rayleighHessian`, `hasFDerivAt_rayleighGrad`,
  `fderiv_rayleighGrad_apply`, `fderiv_two_rayleighQuot_apply`.
* Generalized eigenpairs and reductions: `IsGenEigenpair`, `IsGenEigenvalue`,
  `isGenEigenpair_zEigenTensor_iff`, `isGenEigenvalue_zEigenTensor_iff`,
  `isGenEigenpair_identity_iff`, `isGenEigenvalue_identity_iff`.
* Tangency, constrained stationarity, and vanishing-gradient theorem:
  `dotProduct_self_rayleighGrad_of_ne_zero`, `dotProduct_self_rayleighGrad`,
  `IsConstrainedStationary`, `rayleighGrad_eq_zero_of_isConstrainedStationary`,
  `isConstrainedStationary_iff_rayleighGrad_eq_zero`,
  `isGenEigenpair_of_rayleighGrad_eq_zero`, `rayleighGrad_eq_zero_iff_isGenEigenpair`,
  `isGenEigenpair_of_isConstrainedStationary`.
* Sphere lower bound, boundedness, and Lipschitz continuity:
  `exists_homogForm_pos_lb_l2UnitSphere`, `exists_pos_bound_rayleighQuot_and_rayleighGrad`,
  `exists_lipschitzOn_rayleighGrad_l2UnitSphere`.
* Concrete `Fin 2` non-vacuity and separation witnesses on `diagonal ![1, 2]`, `zEigenTensor 4 2`,
  and `identity 4 2`.

## Source correspondence

* `Gradient_methods.tex` (`arXiv:1601.01399v1`):
  - Section 1, Eq. (3) (lines 127–130):
    `IsGenEigenpair`, `IsGenEigenvalue`.
  - Section 1, Eq. (4) and H-eigenpair reduction (lines 132–136):
    `zEigenTensor`, `homogForm_zEigenTensor`, `vecContract_zEigenTensor`,
    `isGenEigenpair_zEigenTensor_iff`, `isGenEigenvalue_zEigenTensor_iff`,
    `isGenEigenpair_identity_iff`, `isGenEigenvalue_identity_iff`.
  - Section 1, Eq. (5) and Eq. (6) (lines 147–154):
    `rayleighQuot`, `rayleighGrad`, `hasFDerivAt_rayleighQuot`, `gradient_rayleighQuot_eq`.
  - Section 1, unnumbered Hessian display (lines 155–162):
    `symmOuterProd`, `rayleighHessian`, `isSymm_rayleighHessian`, `hasFDerivAt_rayleighGrad`,
    `fderiv_two_rayleighQuot_apply`.
  - Section 1, Eq. (7) (lines 164–167):
    `dotProduct_self_rayleighGrad_of_ne_zero`, `dotProduct_self_rayleighGrad`.
  - Section 1, constrained stationarity (lines 169–172):
    `IsConstrainedStationary`, `rayleighGrad_eq_zero_of_isConstrainedStationary`,
    `isConstrainedStationary_iff_rayleighGrad_eq_zero`.
  - Section 1, Theorem 1 (lines 179–180):
    `isGenEigenpair_of_rayleighGrad_eq_zero`, `rayleighGrad_eq_zero_iff_isGenEigenpair`,
    `isGenEigenpair_of_isConstrainedStationary`.
  - Section 3, Eq. (11) and Lipschitz continuity on `l2UnitSphere` (lines 286–295):
    `exists_homogForm_pos_lb_l2UnitSphere`, `exists_pos_bound_rayleighQuot_and_rayleighGrad`,
    `exists_lipschitzOn_rayleighGrad_l2UnitSphere`.

## Formalization notes

None.
-/

public section

open scoped Matrix
open CubicTensor

namespace Papers.arxiv_1601_01399

/-! ### Private analytic and combinatorial helpers -/

private lemma ge_dot_self_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by
  simp [dotProduct, sq]

private lemma ge_dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [ge_dot_self_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

private lemma ge_dot_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  by_contra hle
  push Not at hle
  have hzero : x ⬝ᵥ x = 0 := le_antisymm hle (ge_dot_self_nonneg x)
  rw [ge_dot_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)] at hzero
  exact hx (funext fun i ↦ sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)))

private lemma ge_hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

private lemma ge_hasFDerivAt_dot_self {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ y)
      ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2) _ x :=
    HasFDerivAt.fun_sum fun i _ ↦ (ge_hasFDerivAt_coord i x).pow 2
  rw [show (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2) = fun y ↦ y ⬝ᵥ y from
    funext fun y ↦ (ge_dot_self_eq_sum_sq y).symm] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma ge_hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    refine ((hasFDerivAt_inv hx).comp x hg).congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_comm]
  refine (hf.fun_mul hinv).congr_fderiv ?_
  ext v
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma ge_hasFDerivAt_vecContract_of_one_le {m n : ℕ} (hm : 1 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (x : Fin n → ℝ) :
    HasFDerivAt A.vecContract (A.vecContractFDeriv x) x := by
  by_cases hm2 : 2 ≤ m
  · exact hA.hasFDerivAt_vecContract hm2 x
  · have hm1 : m = 1 := by omega
    subst hm1
    have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    have hconst : A.vecContract = fun _ ↦ A.vecContract x := by
      funext y i
      simp only [vecContract_apply_of_pos (by decide : 0 < 1), Fin.zero_eta, herase,
        Finset.prod_empty, mul_one]
    have hzero : A.vecContractFDeriv x = 0 := by
      ext v i
      simp [vecContractFDeriv_apply]
    rw [hconst, hzero]
    exact hasFDerivAt_const (A.vecContract x) x

private def gePairFinEquiv (m : ℕ) (hm : Even m) : Fin (m / 2) × Fin 2 ≃ Fin m where
  toFun p := ⟨2 * p.1.1 + p.2.1,
    by have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' hm.two_dvd; omega⟩
  invFun k := (⟨k.1 / 2,
    by have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' hm.two_dvd; omega⟩,
    ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

/-! ### Section 1: Euclidean `ℓ₂` norm API -/

section L2Norm

/-- The Euclidean `ℓ₂` norm on `Fin n → ℝ`, defined canonically via `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def l2Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

theorem l2Norm_def {n : ℕ} (x : Fin n → ℝ) : l2Norm x = ‖WithLp.toLp 2 x‖ := rfl

/-- The Euclidean `ℓ₂` norm equals `Real.sqrt (x ⬝ᵥ x)`. -/
theorem l2Norm_eq_sqrt_dotProduct {n : ℕ} (x : Fin n → ℝ) :
    l2Norm x = Real.sqrt (x ⬝ᵥ x) := by
  rw [l2Norm_def, EuclideanSpace.norm_eq, ge_dot_self_eq_sum_sq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- The square of `l2Norm x` equals `x ⬝ᵥ x`. -/
theorem l2Norm_sq {n : ℕ} (x : Fin n → ℝ) : l2Norm x ^ 2 = x ⬝ᵥ x := by
  rw [l2Norm_def, EuclideanSpace.real_norm_sq_eq, ge_dot_self_eq_sum_sq]

/-- `l2Norm x` is always nonnegative. -/
theorem l2Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l2Norm x :=
  norm_nonneg (WithLp.toLp 2 x)

@[simp] theorem l2Norm_zero (n : ℕ) : l2Norm (0 : Fin n → ℝ) = 0 := by
  rw [l2Norm_def, WithLp.toLp_zero, norm_zero]

@[simp] theorem l2Norm_neg {n : ℕ} (x : Fin n → ℝ) : l2Norm (-x) = l2Norm x := by
  rw [l2Norm_def, WithLp.toLp_neg, norm_neg, ← l2Norm_def]

@[simp] theorem l2Norm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    l2Norm (c • x) = |c| * l2Norm x := by
  rw [l2Norm_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, ← l2Norm_def]

@[simp] theorem l2Norm_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} : l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; simp⟩

/-- `l2Norm x > 0` if and only if `x ≠ 0`. -/
theorem l2Norm_pos_iff {n : ℕ} {x : Fin n → ℝ} : 0 < l2Norm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [l2Norm_nonneg]

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  simpa only [l2Norm_def, WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Subtraction triangle inequality for `l2Norm`. -/
theorem l2Norm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    l2Norm (x - y) ≤ l2Norm x + l2Norm y := by
  simpa only [l2Norm_def, WithLp.toLp_sub] using norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Symmetry of `l2Norm (x - y)`. -/
theorem l2Norm_sub_comm {n : ℕ} (x y : Fin n → ℝ) :
    l2Norm (x - y) = l2Norm (y - x) := by
  rw [← l2Norm_neg (x - y), neg_sub]

/-- Three-point triangle inequality for `l2Norm`. -/
theorem l2Norm_sub_le_l2Norm_sub_add {n : ℕ} (x y z : Fin n → ℝ) :
    l2Norm (x - z) ≤ l2Norm (x - y) + l2Norm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact l2Norm_add_le (x - y) (y - z)

/-- Polarization expansion of `l2Norm (x + y) ^ 2`. -/
theorem l2Norm_add_sq {n : ℕ} (x y : Fin n → ℝ) :
    l2Norm (x + y) ^ 2 = l2Norm x ^ 2 + 2 * (x ⬝ᵥ y) + l2Norm y ^ 2 := by
  simp only [l2Norm_sq, dotProduct_add, add_dotProduct, dotProduct_comm y x]
  ring

/-- Polarization expansion of `l2Norm (x - y) ^ 2`. -/
theorem l2Norm_sub_sq {n : ℕ} (x y : Fin n → ℝ) :
    l2Norm (x - y) ^ 2 = l2Norm x ^ 2 - 2 * (x ⬝ᵥ y) + l2Norm y ^ 2 := by
  simp only [l2Norm_sq, dotProduct_sub, sub_dotProduct, dotProduct_comm y x]
  ring

/-- Cauchy–Schwarz inequality for dot product and `l2Norm`. -/
theorem abs_dotProduct_le_l2Norm_mul {n : ℕ} (x y : Fin n → ℝ) :
    |x ⬝ᵥ y| ≤ l2Norm x * l2Norm y := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [l2Norm_def, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] using hcs

/-- Dot product upper bound by product of `l2Norm`s. -/
theorem dotProduct_le_l2Norm_mul {n : ℕ} (x y : Fin n → ℝ) :
    x ⬝ᵥ y ≤ l2Norm x * l2Norm y :=
  (le_abs_self _).trans (abs_dotProduct_le_l2Norm_mul x y)

/-- Unit sphere membership characterized via `l2Norm`. -/
theorem mem_l2UnitSphere_iff_l2Norm {n : ℕ} {x : Fin n → ℝ} :
    x ∈ l2UnitSphere n ↔ l2Norm x = 1 := by
  rw [mem_l2UnitSphere_iff, ← l2Norm_sq]
  constructor
  · intro h
    nlinarith [l2Norm_nonneg x]
  · intro h
    rw [h, one_pow]

/-- Normalization of a nonzero vector lies on `l2UnitSphere n`. -/
theorem l2Norm_inv_smul_mem_l2UnitSphere {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    (l2Norm x)⁻¹ • x ∈ l2UnitSphere n := by
  have hpos : 0 < l2Norm x := l2Norm_pos_iff.mpr hx
  rw [mem_l2UnitSphere_iff_l2Norm, l2Norm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Each coordinate magnitude is bounded by `l2Norm x`. -/
theorem coord_abs_le_l2Norm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ l2Norm x := by
  have hsq : |x i| ^ 2 ≤ l2Norm x ^ 2 := by
    rw [sq_abs, l2Norm_sq, ge_dot_self_eq_sum_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (l2Norm_nonneg x)).mp hsq

/-- The sup norm `‖x‖` on `Fin n → ℝ` is bounded above by `l2Norm x`. -/
theorem norm_le_l2Norm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ l2Norm x := by
  rw [pi_norm_le_iff_of_nonneg (l2Norm_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using coord_abs_le_l2Norm x i

/-- `l2Norm x` is bounded above by `Real.sqrt n * ‖x‖`. -/
theorem l2Norm_le_sqrt_card_mul_norm {n : ℕ} (x : Fin n → ℝ) :
    l2Norm x ≤ Real.sqrt n * ‖x‖ := by
  rw [l2Norm_eq_sqrt_dotProduct, ge_dot_self_eq_sum_sq]
  have hle : ∑ i : Fin n, x i ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin n, x i ^ 2
      _ ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr <| by
          simpa [abs_of_nonneg (norm_nonneg x), Real.norm_eq_abs] using norm_le_pi_norm x i
      _ = (n : ℝ) * ‖x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ i : Fin n, x i ^ 2)
      ≤ Real.sqrt ((n : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt n * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]

/-- `l2Norm` is continuous on `Fin n → ℝ`. -/
@[fun_prop] theorem continuous_l2Norm (n : ℕ) : Continuous (l2Norm (n := n)) := by
  rw [show (l2Norm (n := n)) = fun x ↦ Real.sqrt (x ⬝ᵥ x) from
    funext l2Norm_eq_sqrt_dotProduct]
  rw [show (fun x : Fin n → ℝ ↦ Real.sqrt (x ⬝ᵥ x)) = fun x ↦ Real.sqrt (∑ i : Fin n, x i ^ 2) from
    funext fun x ↦ by rw [ge_dot_self_eq_sum_sq]]
  fun_prop

end L2Norm

/-! ### Section 2: The Z-eigenpair identity tensor -/

section ZEigenTensor

/-- Raw unsymmetrized Kronecker product tensor `∏ j, δ_{i_{2j}, i_{2j+1}}` for even `m`. -/
@[expose] def zEigenRaw (m n : ℕ) : CubicTensor m n ℝ :=
  fun idx ↦ if Even m then
    ∏ j : Fin (m / 2), if idx ⟨2 * j.1, by omega⟩ = idx ⟨2 * j.1 + 1, by omega⟩ then 1 else 0
  else 0

theorem zEigenRaw_def (m n : ℕ) :
    zEigenRaw m n = fun idx ↦ if Even m then
      ∏ j : Fin (m / 2), if idx ⟨2 * j.1, by omega⟩ = idx ⟨2 * j.1 + 1, by omega⟩ then 1 else 0
    else 0 := rfl

@[simp, grind =] theorem zEigenRaw_apply (m n : ℕ) (idx : Fin m → Fin n) :
    zEigenRaw m n idx = if Even m then
      ∏ j : Fin (m / 2), if idx ⟨2 * j.1, by omega⟩ = idx ⟨2 * j.1 + 1, by omega⟩ then 1 else 0
    else 0 := rfl

/-- The symmetric Z-identity tensor `E` of even order `m` and dimension `n`, satisfying
`E.homogForm x = (x ⬝ᵥ x) ^ (m / 2)` and `E.vecContract x = (x ⬝ᵥ x) ^ (m / 2 - 1) • x`. -/
@[expose] noncomputable def zEigenTensor (m n : ℕ) : CubicTensor m n ℝ :=
  fun idx ↦ (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), zEigenRaw m n (idx ∘ π)

theorem zEigenTensor_def (m n : ℕ) :
    zEigenTensor m n = fun idx ↦
      (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), zEigenRaw m n (idx ∘ π) := rfl

@[simp, grind =] theorem zEigenTensor_apply (m n : ℕ) (idx : Fin m → Fin n) :
    zEigenTensor m n idx =
      (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), zEigenRaw m n (idx ∘ π) := rfl

/-- `zEigenTensor m n` is symmetric for every `m` and `n`. -/
theorem isSymmetric_zEigenTensor (m n : ℕ) : (zEigenTensor m n).IsSymmetric := by
  intro σ idx
  simp only [zEigenTensor_apply]
  congr 1
  rw [show (fun π : Equiv.Perm (Fin m) ↦ zEigenRaw m n ((idx ∘ σ) ∘ π)) =
      fun π ↦ zEigenRaw m n (idx ∘ (σ * π : Equiv.Perm (Fin m))) from
    funext fun π ↦ congrArg (zEigenRaw m n) (funext fun k ↦ rfl)]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π ↦ zEigenRaw m n (idx ∘ π))

private lemma homogForm_zEigenRaw {m n : ℕ} (he : Even m) (x : Fin n → ℝ) :
    (zEigenRaw m n).homogForm x = (x ⬝ᵥ x) ^ (m / 2) := by
  rw [homogForm_def]
  let e : (Fin (m / 2) → Fin 2 → Fin n) ≃ (Fin m → Fin n) :=
    { toFun := fun f k ↦ f ((gePairFinEquiv m he).symm k).1 ((gePairFinEquiv m he).symm k).2
      invFun := fun idx j b ↦ idx (gePairFinEquiv m he (j, b))
      left_inv := fun f ↦ by funext j b; simp
      right_inv := fun idx ↦ by funext k; simp }
  rw [← Equiv.sum_comp e]
  have hterm (f : Fin (m / 2) → Fin 2 → Fin n) :
      zEigenRaw m n (e f) * ∏ k : Fin m, x (e f k) =
        ∏ j : Fin (m / 2), if f j 0 = f j 1 then x (f j 0) * x (f j 1) else 0 := by
    simp only [zEigenRaw_apply, he, ↓reduceIte]
    have hprod : ∏ k : Fin m, x (e f k) =
        ∏ j : Fin (m / 2), (x (f j 0) * x (f j 1)) := by
      rw [← Equiv.prod_comp (gePairFinEquiv m he), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.prod_univ_two]
      simp [e]
    have hpair (j : Fin (m / 2)) :
        (if e f ⟨2 * j.1, by omega⟩ = e f ⟨2 * j.1 + 1, by omega⟩ then (1 : ℝ) else 0) =
          if f j 0 = f j 1 then 1 else 0 := by
      have h0 : (gePairFinEquiv m he).symm ⟨2 * j.1, by omega⟩ = (j, 0) :=
        (gePairFinEquiv m he).symm_apply_eq.mpr (by ext; simp [gePairFinEquiv])
      have h1 : (gePairFinEquiv m he).symm ⟨2 * j.1 + 1, by omega⟩ = (j, 1) :=
        (gePairFinEquiv m he).symm_apply_eq.mpr (by ext; simp [gePairFinEquiv])
      simp only [e, Equiv.coe_fn_mk, h0, h1]
    simp_rw [hpair, hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hterm]
  have hps : (∑ f : Fin (m / 2) → Fin 2 → Fin n,
      ∏ j : Fin (m / 2), if f j 0 = f j 1 then x (f j 0) * x (f j 1) else 0) =
      ∏ _j : Fin (m / 2), ∑ p : Fin 2 → Fin n,
        if p 0 = p 1 then x (p 0) * x (p 1) else 0 := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum fun (_j : Fin (m / 2)) (p : Fin 2 → Fin n) ↦
        if p 0 = p 1 then x (p 0) * x (p 1) else 0).symm
  rw [hps]
  have hsingle : (∑ p : Fin 2 → Fin n, if p 0 = p 1 then x (p 0) * x (p 1) else 0) = x ⬝ᵥ x := by
    let e2 : Fin n × Fin n ≃ (Fin 2 → Fin n) :=
      { toFun := fun q k ↦ if k = 0 then q.1 else q.2
        invFun := fun p ↦ (p 0, p 1)
        left_inv := fun q ↦ by ext <;> rfl
        right_inv := fun p ↦ funext fun k ↦ by fin_cases k <;> rfl }
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    simp only [dotProduct, e2, Equiv.coe_fn_mk, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Homogeneous form of `zEigenTensor` for even `m`:
`(zEigenTensor m n).homogForm x = (x ⬝ᵥ x) ^ (m / 2)`. -/
theorem homogForm_zEigenTensor {m n : ℕ} (he : Even m) (x : Fin n → ℝ) :
    (zEigenTensor m n).homogForm x = (x ⬝ᵥ x) ^ (m / 2) := by
  rw [homogForm_def]
  simp_rw [zEigenTensor_apply, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hperm (π : Equiv.Perm (Fin m)) :
      (∑ idx : Fin m → Fin n, zEigenRaw m n (idx ∘ π) * ∏ k : Fin m, x (idx k)) =
        (zEigenRaw m n).homogForm x := by
    let eπ : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
      { toFun := (· ∘ π.symm)
        invFun := (· ∘ π)
        left_inv := fun f ↦ funext fun k ↦ by simp
        right_inv := fun f ↦ funext fun k ↦ by simp }
    rw [← Equiv.sum_comp eπ, homogForm_def]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hcomp : (idx ∘ π.symm) ∘ π = idx := funext fun k ↦ by simp
    rw [show eπ idx ∘ π = idx from hcomp]
    congr 1
    exact Equiv.prod_comp π.symm (fun k ↦ x (idx k))
  simp_rw [hperm, homogForm_zEigenRaw he x, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- For even `m > 0`, `zEigenTensor m n` is positive definite. -/
theorem isPosDef_zEigenTensor {m n : ℕ} (he : Even m) (hm : 0 < m) :
    (zEigenTensor m n).IsPosDef := by
  rw [isPosDef_iff]
  intro x hx
  rw [homogForm_zEigenTensor he x]
  have hm2 : 0 < m / 2 := by
    rcases he with ⟨k, rfl⟩
    omega
  rw [← Nat.sub_add_cancel hm2]
  exact pow_pos (ge_dot_self_pos_of_ne_zero hx) _

/-- Vector contraction of `zEigenTensor` for even `m ≥ 2`:
`(zEigenTensor m n).vecContract x = (x ⬝ᵥ x) ^ (m / 2 - 1) • x`. -/
theorem vecContract_zEigenTensor {m n : ℕ} (he : Even m) (hm : 2 ≤ m) (x : Fin n → ℝ) :
    (zEigenTensor m n).vecContract x = (x ⬝ᵥ x) ^ (m / 2 - 1) • x := by
  have hderiv1 : HasFDerivAt (zEigenTensor m n).homogForm
      ((zEigenTensor m n).homogFormFDeriv x) x :=
    (isSymmetric_zEigenTensor m n).hasFDerivAt_homogForm (by omega) x
  have hderiv2 : HasFDerivAt (zEigenTensor m n).homogForm
      (((m / 2 : ℕ) • (x ⬝ᵥ x) ^ (m / 2 - 1)) •
        ((2 : ℝ) • ∑ i : Fin n, (x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) x := by
    rw [show (zEigenTensor m n).homogForm = fun y ↦ (y ⬝ᵥ y) ^ (m / 2) from
      funext (homogForm_zEigenTensor he)]
    exact (ge_hasFDerivAt_dot_self x).pow (m / 2)
  have heq := hderiv1.unique hderiv2
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m / 2 : ℕ) : ℝ) * 2 = (m : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_cancel' he.two_dvd
  funext i
  have hi := DFunLike.congr_fun heq (Pi.single i (1 : ℝ))
  simp only [homogFormFDeriv_apply, dotProduct_single, mul_one,
    _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    smul_eq_mul, nsmul_eq_mul] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul : (m : ℝ) * (zEigenTensor m n).vecContract x i =
      (m : ℝ) * ((x ⬝ᵥ x) ^ (m / 2 - 1) * x i) := by
    calc (m : ℝ) * (zEigenTensor m n).vecContract x i
        = ((m / 2 : ℕ) : ℝ) * (x ⬝ᵥ x) ^ (m / 2 - 1) * (2 * x i) := hi
      _ = (((m / 2 : ℕ) : ℝ) * 2) * ((x ⬝ᵥ x) ^ (m / 2 - 1) * x i) := by ring
      _ = (m : ℝ) * ((x ⬝ᵥ x) ^ (m / 2 - 1) * x i) := by rw [hm2]
  exact mul_left_cancel₀ hm0 hmul

/-- On the unit sphere `l2UnitSphere n`, `(zEigenTensor m n).vecContract x = x` for even `m ≥ 2`. -/
theorem vecContract_zEigenTensor_of_mem_l2UnitSphere {m n : ℕ} (he : Even m) (hm : 2 ≤ m)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) :
    (zEigenTensor m n).vecContract x = x := by
  rw [vecContract_zEigenTensor he hm x, mem_l2UnitSphere_iff.mp hx, one_pow, one_smul]

end ZEigenTensor

/-! ### Section 3: Rayleigh quotient, gradient, and Hessian -/

section RayleighCalculus

/-- Bundled continuous linear functional `v ↦ g ⬝ᵥ v` on `Fin n → ℝ`. -/
@[expose] noncomputable def dotCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

theorem dotCLM_def {n : ℕ} (g : Fin n → ℝ) :
    dotCLM g = ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :=
  rfl

@[simp, grind =] theorem dotCLM_apply {n : ℕ} (g v : Fin n → ℝ) :
    dotCLM g v = g ⬝ᵥ v := by
  simp only [dotCLM, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct]

/-- Bundled continuous linear map `v ↦ M *ᵥ v` on `Fin n → ℝ`. -/
@[expose] noncomputable def matrixCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
    M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

theorem matrixCLM_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixCLM M = ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
      M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j := rfl

@[simp, grind =] theorem matrixCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixCLM M v = M *ᵥ v := by
  funext i
  simp only [matrixCLM, ContinuousLinearMap.pi_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

/-- Symmetrized outer product `u ∘ v := u v^T + v u^T`. -/
@[expose] def symmOuterProd {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j + v i * u j

theorem symmOuterProd_def {n : ℕ} (u v : Fin n → ℝ) :
    symmOuterProd u v = Matrix.of fun i j ↦ u i * v j + v i * u j := rfl

@[simp, grind =] theorem symmOuterProd_apply {n : ℕ} (u v : Fin n → ℝ) (i j : Fin n) :
    symmOuterProd u v i j = u i * v j + v i * u j := rfl

/-- `symmOuterProd` is symmetric in its two vector arguments. -/
theorem symmOuterProd_comm {n : ℕ} (u v : Fin n → ℝ) :
    symmOuterProd u v = symmOuterProd v u := by
  ext i j
  simp only [symmOuterProd_apply, add_comm]

/-- `symmOuterProd u v` is a symmetric matrix. -/
theorem isSymm_symmOuterProd {n : ℕ} (u v : Fin n → ℝ) : (symmOuterProd u v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmOuterProd_apply]
  ring

/-- Action of `symmOuterProd u v` on a vector `w`: `(u ∘ v) w = (v ⬝ᵥ w) • u + (u ⬝ᵥ w) • v`. -/
theorem mulVec_symmOuterProd {n : ℕ} (u v w : Fin n → ℝ) :
    symmOuterProd u v *ᵥ w = (v ⬝ᵥ w) • u + (u ⬝ᵥ w) • v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, symmOuterProd_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The generalized Rayleigh quotient objective `f(x) = A.homogForm x / B.homogForm x`. -/
@[expose] noncomputable def rayleighQuot {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) : ℝ :=
  A.homogForm x / B.homogForm x

theorem rayleighQuot_def {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighQuot A B x = A.homogForm x / B.homogForm x := rfl

@[simp, grind =] theorem rayleighQuot_apply {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighQuot A B x = A.homogForm x / B.homogForm x := rfl

/-- Scale invariance of `rayleighQuot` for nonzero scalar multiples `c ≠ 0`. -/
theorem rayleighQuot_smul {m n : ℕ} (A B : CubicTensor m n ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : Fin n → ℝ) : rayleighQuot A B (c • x) = rayleighQuot A B x := by
  simp only [rayleighQuot_apply, homogForm_smul]
  exact mul_div_mul_left _ _ (pow_ne_zero m hc)

/-- Even symmetry of `rayleighQuot`: `rayleighQuot A B (-x) = rayleighQuot A B x`. -/
theorem rayleighQuot_neg {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighQuot A B (-x) = rayleighQuot A B x := by
  rw [show -x = (-1 : ℝ) • x by simp, rayleighQuot_smul A B (by norm_num)]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `rayleighQuot A B` off the zero locus of `B.homogForm`. -/
theorem contDiffOn_rayleighQuot {m n : ℕ} (A B : CubicTensor m n ℝ) :
    ContDiffOn ℝ ⊤ (rayleighQuot A B) {x | B.homogForm x ≠ 0} := by
  rw [show rayleighQuot A B = fun x ↦ A.homogForm x / B.homogForm x from
    funext (rayleighQuot_apply A B)]
  exact (contDiff_homogForm A).contDiffOn.div (contDiff_homogForm B).contDiffOn fun _ hx ↦ hx

/-- Continuity of `rayleighQuot A B` off the zero locus of `B.homogForm`. -/
theorem continuousOn_rayleighQuot {m n : ℕ} (A B : CubicTensor m n ℝ) :
    ContinuousOn (rayleighQuot A B) {x | B.homogForm x ≠ 0} :=
  (contDiffOn_rayleighQuot A B).continuousOn

/-- Gradient map `g(x) = (m / B.homogForm x) • (A.vecContract x - f(x) • B.vecContract x)`. -/
@[expose] noncomputable def rayleighGrad {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  ((m : ℝ) / B.homogForm x) • (A.vecContract x - rayleighQuot A B x • B.vecContract x)

theorem rayleighGrad_def {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighGrad A B x =
      ((m : ℝ) / B.homogForm x) • (A.vecContract x - rayleighQuot A B x • B.vecContract x) :=
  rfl

@[simp, grind =] theorem rayleighGrad_apply {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    rayleighGrad A B x i =
      ((m : ℝ) / B.homogForm x) * (A.vecContract x i - rayleighQuot A B x * B.vecContract x i) :=
  rfl

/-- Degree-`(-1)` homogeneity of `rayleighGrad` under nonzero scaling `c ≠ 0`. -/
theorem rayleighGrad_smul {m n : ℕ} (A B : CubicTensor m n ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : Fin n → ℝ) : rayleighGrad A B (c • x) = c⁻¹ • rayleighGrad A B x := by
  by_cases hm : m = 0
  · subst hm; funext i; simp [rayleighGrad_apply]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    funext i
    simp only [rayleighGrad_apply, homogForm_smul, vecContract_smul, rayleighQuot_smul A B hc,
      Pi.smul_apply, smul_eq_mul]
    have hpow : c ^ m = c * c ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    have hcm : c ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hc
    rw [hpow]
    field_simp [hc, hcm]

/-- Odd symmetry of `rayleighGrad`: `rayleighGrad A B (-x) = -rayleighGrad A B x`. -/
theorem rayleighGrad_neg {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighGrad A B (-x) = -rayleighGrad A B x := by
  rw [show -x = (-1 : ℝ) • x by simp, rayleighGrad_smul A B (by norm_num)]
  simp

private lemma rayleighGrad_eq_fun {m n : ℕ} (A B : CubicTensor m n ℝ) :
    rayleighGrad A B = fun x ↦
      ((m : ℝ) / B.homogForm x) • (A.vecContract x - rayleighQuot A B x • B.vecContract x) :=
  funext (rayleighGrad_def A B)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `rayleighGrad A B` off the zero locus of `B.homogForm`. -/
theorem contDiffOn_rayleighGrad {m n : ℕ} (A B : CubicTensor m n ℝ) :
    ContDiffOn ℝ ⊤ (rayleighGrad A B) {x | B.homogForm x ≠ 0} := by
  rw [rayleighGrad_eq_fun]
  have h1 : ContDiffOn ℝ ⊤ (fun x ↦ (m : ℝ) / B.homogForm x) {x | B.homogForm x ≠ 0} :=
    contDiff_const.contDiffOn.div (contDiff_homogForm B).contDiffOn fun _ hx ↦ hx
  have h2 : ContDiffOn ℝ ⊤
      (fun x ↦ A.vecContract x - rayleighQuot A B x • B.vecContract x)
      {x | B.homogForm x ≠ 0} :=
    (contDiff_vecContract A).contDiffOn.sub
      ((contDiffOn_rayleighQuot A B).smul (contDiff_vecContract B).contDiffOn)
  exact h1.smul h2

/-- Continuity of `rayleighGrad A B` off the zero locus of `B.homogForm`. -/
theorem continuousOn_rayleighGrad {m n : ℕ} (A B : CubicTensor m n ℝ) :
    ContinuousOn (rayleighGrad A B) {x | B.homogForm x ≠ 0} :=
  (contDiffOn_rayleighGrad A B).continuousOn

/-- Exact Fréchet derivative of `rayleighQuot A B` at `x` when `1 ≤ m`, `A` and `B` are symmetric,
and `B.homogForm x ≠ 0`. -/
theorem hasFDerivAt_rayleighQuot {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0) :
    HasFDerivAt (rayleighQuot A B) (dotCLM (rayleighGrad A B x)) x := by
  have hderiv := ge_hasFDerivAt_fun_div (hA.hasFDerivAt_homogForm hm x)
    (hB.hasFDerivAt_homogForm hm x) hx
  rw [show (fun y ↦ A.homogForm y / B.homogForm y) = rayleighQuot A B from
    funext fun y ↦ (rayleighQuot_apply A B y).symm] at hderiv
  refine hderiv.congr_fderiv ?_
  ext v
  simp only [_root_.sub_apply, _root_.smul_apply, homogFormFDeriv_apply, dotCLM_apply,
    smul_eq_mul, dotProduct, rayleighGrad_apply, rayleighQuot_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hx]

/-- Application formula for `fderiv ℝ (rayleighQuot A B) x v`. -/
theorem fderiv_rayleighQuot_apply {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0)
    (v : Fin n → ℝ) :
    fderiv ℝ (rayleighQuot A B) x v = rayleighGrad A B x ⬝ᵥ v := by
  rw [(hasFDerivAt_rayleighQuot hm hA hB hx).fderiv, dotCLM_apply]

/-- `HasGradientAt` for `rayleighQuot A B` lifted to `EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_rayleighQuot {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : EuclideanSpace ℝ (Fin n)}
    (hx : B.homogForm x.ofLp ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleighQuot A B y.ofLp)
      (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hasFDerivAt_rayleighQuot hm hA hB hx).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, dotCLM_apply]
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]
  rfl

/-- Exact Mathlib `gradient` of `rayleighQuot A B` on `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_rayleighQuot_eq {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : EuclideanSpace ℝ (Fin n)}
    (hx : B.homogForm x.ofLp ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleighQuot A B y.ofLp) x =
      WithLp.toLp 2 (rayleighGrad A B x.ofLp) :=
  (hasGradientAt_rayleighQuot hm hA hB hx).gradient

/-- The Hessian matrix `H(x) = ∇² f(x)` of the generalized Rayleigh quotient `rayleighQuot A B`. -/
@[expose] noncomputable def rayleighHessian {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) • A.matContract x -
    ((((m : ℝ) * ((m : ℝ) - 1)) * A.homogForm x / B.homogForm x ^ 2) • B.matContract x +
      (((m : ℝ) ^ 2) / B.homogForm x ^ 2) • symmOuterProd (A.vecContract x) (B.vecContract x)) +
    (((m : ℝ) ^ 2 * A.homogForm x) / B.homogForm x ^ 3) •
      symmOuterProd (B.vecContract x) (B.vecContract x)

theorem rayleighHessian_def {m n : ℕ} (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighHessian A B x =
      (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) • A.matContract x -
        ((((m : ℝ) * ((m : ℝ) - 1)) * A.homogForm x / B.homogForm x ^ 2) • B.matContract x +
          (((m : ℝ) ^ 2) / B.homogForm x ^ 2) •
            symmOuterProd (A.vecContract x) (B.vecContract x)) +
        (((m : ℝ) ^ 2 * A.homogForm x) / B.homogForm x ^ 3) •
          symmOuterProd (B.vecContract x) (B.vecContract x) := rfl

@[simp, grind =] theorem rayleighHessian_apply {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    rayleighHessian A B x i j =
      (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) * A.matContract x i j -
        ((((m : ℝ) * ((m : ℝ) - 1)) * A.homogForm x / B.homogForm x ^ 2) * B.matContract x i j +
          (((m : ℝ) ^ 2) / B.homogForm x ^ 2) *
            (A.vecContract x i * B.vecContract x j + B.vecContract x i * A.vecContract x j)) +
        (((m : ℝ) ^ 2 * A.homogForm x) / B.homogForm x ^ 3) *
          (B.vecContract x i * B.vecContract x j + B.vecContract x i * B.vecContract x j) := rfl

/-- Symmetry of `rayleighHessian A B x` when `A` and `B` are symmetric tensors. -/
theorem isSymm_rayleighHessian {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x : Fin n → ℝ) :
    (rayleighHessian A B x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, rayleighHessian_apply, rayleighHessian_apply]
  have hAm : A.matContract x j i = A.matContract x i j :=
    congr_fun₂ (hA.isSymm_matContract x) i j
  have hBm : B.matContract x j i = B.matContract x i j :=
    congr_fun₂ (hB.isSymm_matContract x) i j
  rw [hAm, hBm]
  ring

/-- Hermitianness of `rayleighHessian A B x` when `A` and `B` are symmetric real tensors. -/
theorem isHermitian_rayleighHessian {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x : Fin n → ℝ) :
    (rayleighHessian A B x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_rayleighHessian hA hB x)

/-- Continuity of `rayleighHessian A B` off the zero locus of `B.homogForm`. -/
theorem continuousOn_rayleighHessian {m n : ℕ} (A B : CubicTensor m n ℝ) :
    ContinuousOn (rayleighHessian A B) {x | B.homogForm x ≠ 0} := by
  change ContinuousOn (fun x i j ↦ rayleighHessian A B x i j) {x | B.homogForm x ≠ 0}
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  simp_rw [rayleighHessian_apply]
  have hB : ContinuousOn (fun x ↦ B.homogForm x) {x | B.homogForm x ≠ 0} :=
    (continuous_homogForm B).continuousOn
  have hA : ContinuousOn (fun x ↦ A.homogForm x) {x | B.homogForm x ≠ 0} :=
    (continuous_homogForm A).continuousOn
  have hAu : ContinuousOn (fun x ↦ A.vecContract x i) {x | B.homogForm x ≠ 0} :=
    ((continuous_apply i).comp (continuous_vecContract A)).continuousOn
  have hAj : ContinuousOn (fun x ↦ A.vecContract x j) {x | B.homogForm x ≠ 0} :=
    ((continuous_apply j).comp (continuous_vecContract A)).continuousOn
  have hBu : ContinuousOn (fun x ↦ B.vecContract x i) {x | B.homogForm x ≠ 0} :=
    ((continuous_apply i).comp (continuous_vecContract B)).continuousOn
  have hBj : ContinuousOn (fun x ↦ B.vecContract x j) {x | B.homogForm x ≠ 0} :=
    ((continuous_apply j).comp (continuous_vecContract B)).continuousOn
  have hAm : ContinuousOn (fun x ↦ A.matContract x i j) {x | B.homogForm x ≠ 0} :=
    ((continuous_matContract A).matrix_elem i j).continuousOn
  have hBm : ContinuousOn (fun x ↦ B.matContract x i j) {x | B.homogForm x ≠ 0} :=
    ((continuous_matContract B).matrix_elem i j).continuousOn
  have ht1 : ContinuousOn
      (fun x ↦ (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) * A.matContract x i j)
      {x | B.homogForm x ≠ 0} :=
    (continuousOn_const.div hB fun _ hx ↦ hx).mul hAm
  have ht2 : ContinuousOn
      (fun x ↦ (((m : ℝ) * ((m : ℝ) - 1)) * A.homogForm x / B.homogForm x ^ 2) *
        B.matContract x i j) {x | B.homogForm x ≠ 0} :=
    ((continuousOn_const.mul hA).div (hB.pow 2) fun _ hx ↦ pow_ne_zero 2 hx).mul hBm
  have ht3 : ContinuousOn
      (fun x ↦ (((m : ℝ) ^ 2) / B.homogForm x ^ 2) *
        (A.vecContract x i * B.vecContract x j + B.vecContract x i * A.vecContract x j))
      {x | B.homogForm x ≠ 0} :=
    (continuousOn_const.div (hB.pow 2) fun _ hx ↦ pow_ne_zero 2 hx).mul
      ((hAu.mul hBj).add (hBu.mul hAj))
  have ht4 : ContinuousOn
      (fun x ↦ (((m : ℝ) ^ 2 * A.homogForm x) / B.homogForm x ^ 3) *
        (B.vecContract x i * B.vecContract x j + B.vecContract x i * B.vecContract x j))
      {x | B.homogForm x ≠ 0} :=
    ((continuousOn_const.mul hA).div (hB.pow 3) fun _ hx ↦ pow_ne_zero 3 hx).mul
      ((hBu.mul hBj).add (hBu.mul hBj))
  exact (ht1.sub (ht2.add ht3)).add ht4

/-- Exact Fréchet derivative of `rayleighGrad A B` at `x` when `1 ≤ m`, `A` and `B` are symmetric,
and `B.homogForm x ≠ 0`. -/
theorem hasFDerivAt_rayleighGrad {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0) :
    HasFDerivAt (rayleighGrad A B) (matrixCLM (rayleighHessian A B x)) x := by
  have heq : rayleighGrad A B = fun y ↦
      ((m : ℝ) / B.homogForm y) • A.vecContract y -
        ((m : ℝ) * A.homogForm y / B.homogForm y ^ 2) • B.vecContract y := by
    funext y i
    rw [rayleighGrad_apply, rayleighQuot_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy : B.homogForm y = 0
    · simp [hy]
    · field_simp [hy]
  rw [heq]
  have hAd := hA.hasFDerivAt_homogForm hm x
  have hBd := hB.hasFDerivAt_homogForm hm x
  have hAud := ge_hasFDerivAt_vecContract_of_one_le hm hA x
  have hBud := ge_hasFDerivAt_vecContract_of_one_le hm hB x
  have hc1 := ge_hasFDerivAt_fun_div (hasFDerivAt_const (m : ℝ) x) hBd hx
  have hc2 := ge_hasFDerivAt_fun_div (hAd.const_mul (m : ℝ)) (hBd.pow 2) (pow_ne_zero 2 hx)
  refine ((hc1.fun_smul hAud).sub (hc2.fun_smul hBud)).congr_fderiv ?_
  ext v i
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, vecContractFDeriv_apply, homogFormFDeriv_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    matrixCLM_apply, zero_apply]
  rw [rayleighHessian_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    mulVec_symmOuterProd, mulVec_symmOuterProd]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hx]
  ring

/-- Application formula for `fderiv ℝ (rayleighGrad A B) x v`. -/
theorem fderiv_rayleighGrad_apply {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0)
    (v : Fin n → ℝ) :
    fderiv ℝ (rayleighGrad A B) x v = rayleighHessian A B x *ᵥ v := by
  rw [(hasFDerivAt_rayleighGrad hm hA hB hx).fderiv, matrixCLM_apply]

/-- Second Fréchet derivative formula:
`fderiv ℝ (fderiv ℝ (rayleighQuot A B)) x u v = u ⬝ᵥ (rayleighHessian A B x *ᵥ v)`. -/
theorem fderiv_two_rayleighQuot_apply {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0)
    (u v : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (rayleighQuot A B)) x u v = u ⬝ᵥ (rayleighHessian A B x *ᵥ v) := by
  let L : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
    ∑ i : Fin n,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
  have hL (g : Fin n → ℝ) : L g = dotCLM g := by
    ext w
    simp [L, dotCLM_apply, dotProduct]
  have hopen : IsOpen {y : Fin n → ℝ | B.homogForm y ≠ 0} :=
    isOpen_ne.preimage (continuous_homogForm B)
  have hev : fderiv ℝ (rayleighQuot A B) =ᶠ[nhds x] fun y ↦ L (rayleighGrad A B y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [hL, (hasFDerivAt_rayleighQuot hm hA hB hy).fderiv]
  have hd : HasFDerivAt (fderiv ℝ (rayleighQuot A B))
      (L.comp (matrixCLM (rayleighHessian A B x))) x :=
    (L.hasFDerivAt.comp x (hasFDerivAt_rayleighGrad hm hA hB hx)).congr_of_eventuallyEq hev
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hL, dotCLM_apply, matrixCLM_apply,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_rayleighHessian hA hB x).eq]

end RayleighCalculus

/-! ### Section 4: Generalized eigenpairs, reductions, tangency, and Theorem 1 -/

section GeneralizedEigenpair

/-- `(lam, x)` is a generalized eigenpair of `(A, B)` if `x ≠ 0` and
`A.vecContract x = lam • B.vecContract x`. -/
@[expose] def IsGenEigenpair {m n : ℕ} (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ A.vecContract x = lam • B.vecContract x

theorem isGenEigenpair_def {m n : ℕ} (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsGenEigenpair A B lam x = (x ≠ 0 ∧ A.vecContract x = lam • B.vecContract x) := rfl

@[simp, grind =] theorem isGenEigenpair_iff {m n : ℕ} (A B : CubicTensor m n ℝ) (lam : ℝ)
    (x : Fin n → ℝ) :
    IsGenEigenpair A B lam x ↔ x ≠ 0 ∧ A.vecContract x = lam • B.vecContract x := Iff.rfl

/-- A generalized eigenvector is nonzero. -/
theorem IsGenEigenpair.ne_zero {m n : ℕ} {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsGenEigenpair A B lam x) : x ≠ 0 := h.1

/-- The vector contraction equation `A.vecContract x = lam • B.vecContract x` of a generalized
eigenpair. -/
theorem IsGenEigenpair.vecContract_eq {m n : ℕ} {A B : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : IsGenEigenpair A B lam x) :
    A.vecContract x = lam • B.vecContract x := h.2

/-- Nonzero scalar multiples of a generalized eigenvector remain generalized eigenvectors for the
same eigenvalue. -/
theorem IsGenEigenpair.smul {m n : ℕ} {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    {c : ℝ} (hc : c ≠ 0) (h : IsGenEigenpair A B lam x) :
    IsGenEigenpair A B lam (c • x) :=
  ⟨smul_ne_zero hc h.1, by rw [vecContract_smul, vecContract_smul, h.2, smul_comm]⟩

/-- Negating a generalized eigenvector preserves the generalized eigenpair. -/
theorem IsGenEigenpair.neg {m n : ℕ} {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsGenEigenpair A B lam x) : IsGenEigenpair A B lam (-x) := by
  simpa using h.smul (c := -1) (by norm_num)

/-- Contracting `IsGenEigenpair` against `x` gives `A.homogForm x = lam * B.homogForm x`. -/
theorem IsGenEigenpair.homogForm_eq {m n : ℕ} (hm : 0 < m) {A B : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : IsGenEigenpair A B lam x) :
    A.homogForm x = lam * B.homogForm x := by
  rw [← dotProduct_vecContract hm, ← dotProduct_vecContract hm, h.2, dotProduct_smul,
    smul_eq_mul]

/-- The Rayleigh quotient at a generalized eigenvector equals `lam` when `B.homogForm x ≠ 0`. -/
theorem IsGenEigenpair.rayleighQuot_eq {m n : ℕ} (hm : 0 < m) {A B : CubicTensor m n ℝ}
    {lam : ℝ} {x : Fin n → ℝ} (hB : B.homogForm x ≠ 0) (h : IsGenEigenpair A B lam x) :
    rayleighQuot A B x = lam := by
  rw [rayleighQuot_apply, h.homogForm_eq hm, mul_div_cancel_right₀ lam hB]

/-- The Rayleigh quotient at a generalized eigenvector equals `lam` when `B` is `IsPosDef`. -/
theorem IsGenEigenpair.rayleighQuot_eq_of_isPosDef {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} (hB : B.IsPosDef) {lam : ℝ} {x : Fin n → ℝ}
    (h : IsGenEigenpair A B lam x) : rayleighQuot A B x = lam :=
  h.rayleighQuot_eq hm (hB x h.ne_zero).ne'

/-- `lam` is a generalized eigenvalue of `(A, B)` if there exists a generalized eigenvector `x`
with eigenvalue `lam`. -/
@[expose] def IsGenEigenvalue {m n : ℕ} (A B : CubicTensor m n ℝ) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, IsGenEigenpair A B lam x

theorem isGenEigenvalue_def {m n : ℕ} (A B : CubicTensor m n ℝ) (lam : ℝ) :
    IsGenEigenvalue A B lam = ∃ x : Fin n → ℝ, IsGenEigenpair A B lam x := rfl

@[simp, grind =] theorem isGenEigenvalue_iff {m n : ℕ} (A B : CubicTensor m n ℝ) (lam : ℝ) :
    IsGenEigenvalue A B lam ↔ ∃ x : Fin n → ℝ, IsGenEigenpair A B lam x := Iff.rfl

/-- Reduction to Z-eigenpairs on the Euclidean unit sphere (`Even m`, `2 ≤ m`). -/
theorem isGenEigenpair_zEigenTensor_iff {m n : ℕ} (he : Even m) (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (lam : ℝ) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) :
    IsGenEigenpair A (zEigenTensor m n) lam x ↔ A.IsZEigenpair lam x := by
  rw [isGenEigenpair_iff, isZEigenpair_iff, vecContract_zEigenTensor_of_mem_l2UnitSphere he hm hx]
  exact ⟨fun h ↦ ⟨mem_l2UnitSphere_iff.mp hx, h.2⟩,
    fun h ↦ ⟨ne_zero_of_mem_l2UnitSphere hx, h.2⟩⟩

/-- Full equivalence between generalized eigenvalues of `(A, zEigenTensor m n)` and
Z-eigenvalues of `A` for even `m ≥ 2`. -/
theorem isGenEigenvalue_zEigenTensor_iff {m n : ℕ} (he : Even m) (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (lam : ℝ) :
    IsGenEigenvalue A (zEigenTensor m n) lam ↔ A.IsZEigenvalue lam := by
  constructor
  · rintro ⟨x, hx⟩
    have hc : (l2Norm x)⁻¹ ≠ 0 := inv_ne_zero (l2Norm_pos_iff.mpr hx.ne_zero).ne'
    have hy : (l2Norm x)⁻¹ • x ∈ l2UnitSphere n := l2Norm_inv_smul_mem_l2UnitSphere hx.ne_zero
    exact ⟨(l2Norm x)⁻¹ • x,
      (isGenEigenpair_zEigenTensor_iff he hm A lam hy).mp (hx.smul hc)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (isGenEigenpair_zEigenTensor_iff he hm A lam hx.mem_l2UnitSphere).mpr hx⟩

/-- Reduction to H-eigenpairs when `B = identity m n` (`0 < m`). -/
theorem isGenEigenpair_identity_iff {m n : ℕ} (hm : 0 < m)
    (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsGenEigenpair A (identity m n) lam x ↔ A.IsHEigenpair lam x := by
  rw [isGenEigenpair_iff, isHEigenpair_iff, vecContract_identity hm]

/-- Equivalence between generalized eigenvalues of `(A, identity m n)` and H-eigenvalues of `A`
for `0 < m`. -/
theorem isGenEigenvalue_identity_iff {m n : ℕ} (hm : 0 < m)
    (A : CubicTensor m n ℝ) (lam : ℝ) :
    IsGenEigenvalue A (identity m n) lam ↔ A.IsHEigenvalue lam := by
  simp only [isGenEigenvalue_iff, isHEigenvalue_iff, isGenEigenpair_identity_iff hm]

/-- Tangency of `rayleighGrad A B x` to `l2UnitSphere n` when `0 < m` and `B.homogForm x ≠ 0`. -/
theorem dotProduct_self_rayleighGrad_of_ne_zero {m n : ℕ} (hm : 0 < m)
    (A B : CubicTensor m n ℝ) {x : Fin n → ℝ} (hB : B.homogForm x ≠ 0) :
    x ⬝ᵥ rayleighGrad A B x = 0 := by
  rw [rayleighGrad_def, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_vecContract hm, dotProduct_vecContract hm, rayleighQuot_apply]
  simp only [smul_eq_mul, div_mul_cancel₀ _ hB, sub_self, mul_zero]

/-- Tangency identity `x ⬝ᵥ rayleighGrad A B x = 0` for `0 < m`. -/
theorem dotProduct_self_rayleighGrad {m n : ℕ} (hm : 0 < m)
    (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ rayleighGrad A B x = 0 := by
  by_cases hB : B.homogForm x = 0
  · simp [rayleighGrad_def, hB]
  · exact dotProduct_self_rayleighGrad_of_ne_zero hm A B hB

/-- Commuted tangency identity `rayleighGrad A B x ⬝ᵥ x = 0` for `0 < m`. -/
theorem dotProduct_rayleighGrad_self {m n : ℕ} (hm : 0 < m)
    (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighGrad A B x ⬝ᵥ x = 0 := by
  rw [dotProduct_comm]
  exact dotProduct_self_rayleighGrad hm A B x

/-- Constrained stationarity condition at `x` for vector `g`:
`g ⬝ᵥ (y - x) ≤ 0` for all `y ∈ l2UnitSphere n`. -/
@[expose] def IsConstrainedStationary {n : ℕ} (g x : Fin n → ℝ) : Prop :=
  ∀ y ∈ l2UnitSphere n, g ⬝ᵥ (y - x) ≤ 0

theorem isConstrainedStationary_def {n : ℕ} (g x : Fin n → ℝ) :
    IsConstrainedStationary g x = (∀ y ∈ l2UnitSphere n, g ⬝ᵥ (y - x) ≤ 0) := rfl

@[simp, grind =] theorem isConstrainedStationary_iff {n : ℕ} (g x : Fin n → ℝ) :
    IsConstrainedStationary g x ↔ ∀ y ∈ l2UnitSphere n, g ⬝ᵥ (y - x) ≤ 0 := Iff.rfl

/-- Any constrained stationary point of the spherical generalized Rayleigh quotient problem is an
unconstrained stationary point (`rayleighGrad A B x = 0`). -/
theorem rayleighGrad_eq_zero_of_isConstrainedStationary {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} {x : Fin n → ℝ}
    (hc : IsConstrainedStationary (rayleighGrad A B x) x) :
    rayleighGrad A B x = 0 := by
  by_contra hg
  have hy : (l2Norm (rayleighGrad A B x))⁻¹ • rayleighGrad A B x ∈ l2UnitSphere n :=
    l2Norm_inv_smul_mem_l2UnitSphere hg
  have hle := hc _ hy
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_rayleighGrad_self hm, sub_zero,
    ← l2Norm_sq] at hle
  have hpos : 0 < l2Norm (rayleighGrad A B x) := l2Norm_pos_iff.mpr hg
  have hlt : 0 < (l2Norm (rayleighGrad A B x))⁻¹ * l2Norm (rayleighGrad A B x) ^ 2 := by
    positivity
  linarith

/-- Equivalence between constrained spherical stationarity and vanishing gradient (`0 < m`). -/
theorem isConstrainedStationary_iff_rayleighGrad_eq_zero {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} {x : Fin n → ℝ} :
    IsConstrainedStationary (rayleighGrad A B x) x ↔ rayleighGrad A B x = 0 :=
  ⟨rayleighGrad_eq_zero_of_isConstrainedStationary hm,
    fun hg y _ ↦ by simp [hg]⟩

/-- **Gradient-vanishing theorem**: if `0 < m`, `B.IsPosDef`, `x ≠ 0`, and `rayleighGrad A B x = 0`,
then `(rayleighQuot A B x, x)` is a generalized eigenpair of `(A, B)`. -/
theorem isGenEigenpair_of_rayleighGrad_eq_zero {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} (hB : B.IsPosDef) {x : Fin n → ℝ} (hx : x ≠ 0)
    (hg : rayleighGrad A B x = 0) :
    IsGenEigenpair A B (rayleighQuot A B x) x := by
  have hBx : 0 < B.homogForm x := hB x hx
  have hc : (m : ℝ) / B.homogForm x ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hBx.ne'
  rw [rayleighGrad_def, smul_eq_zero] at hg
  rcases hg with h0 | hsub
  · exact absurd h0 hc
  · exact ⟨hx, sub_eq_zero.mp hsub⟩

/-- Characterization of generalized eigenpairs at `x ≠ 0` by `rayleighGrad A B x = 0` when
`0 < m` and `B` is positive definite. -/
theorem rayleighGrad_eq_zero_iff_isGenEigenpair {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} (hB : B.IsPosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    rayleighGrad A B x = 0 ↔ IsGenEigenpair A B (rayleighQuot A B x) x :=
  ⟨isGenEigenpair_of_rayleighGrad_eq_zero hm hB hx,
    fun h ↦ by simp [rayleighGrad_def, h.vecContract_eq]⟩

/-- If `0 < m`, `B.IsPosDef`, `x ≠ 0`, and `rayleighGrad A B x = 0`, then `rayleighQuot A B x` is a
generalized eigenvalue of `(A, B)`. -/
theorem isGenEigenvalue_rayleighQuot_of_rayleighGrad_eq_zero {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} (hB : B.IsPosDef) {x : Fin n → ℝ} (hx : x ≠ 0)
    (hg : rayleighGrad A B x = 0) :
    IsGenEigenvalue A B (rayleighQuot A B x) :=
  ⟨x, isGenEigenpair_of_rayleighGrad_eq_zero hm hB hx hg⟩

/-- Spherical KKT corollary: every constrained stationary point `x ∈ l2UnitSphere n` yields a
generalized eigenpair `(rayleighQuot A B x, x)` when `0 < m` and `B` is positive definite. -/
theorem isGenEigenpair_of_isConstrainedStationary {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} (hB : B.IsPosDef) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (hc : IsConstrainedStationary (rayleighGrad A B x) x) :
    IsGenEigenpair A B (rayleighQuot A B x) x :=
  isGenEigenpair_of_rayleighGrad_eq_zero hm hB (ne_zero_of_mem_l2UnitSphere hx)
    (rayleighGrad_eq_zero_of_isConstrainedStationary hm hc)

/-- Conversely, any generalized eigenpair `(lam, x)` with `0 < m` and `B.IsPosDef` satisfies
`rayleighGrad A B x = 0`. -/
theorem rayleighGrad_eq_zero_of_isGenEigenpair {m n : ℕ} (hm : 0 < m)
    {A B : CubicTensor m n ℝ} (hB : B.IsPosDef) {lam : ℝ} {x : Fin n → ℝ}
    (h : IsGenEigenpair A B lam x) : rayleighGrad A B x = 0 := by
  rw [rayleighGrad_eq_zero_iff_isGenEigenpair hm hB h.ne_zero,
    h.rayleighQuot_eq_of_isPosDef hm hB]
  exact h

end GeneralizedEigenpair

/-! ### Section 5: Sphere lower bound, boundedness, and Lipschitz continuity -/

section BoundednessAndLipschitz

/-- Positive lower bound for `B.homogForm` on `l2UnitSphere n` when `0 < n` and `B` is positive
definite. -/
theorem exists_homogForm_pos_lb_l2UnitSphere {m n : ℕ} (hn : 0 < n)
    {B : CubicTensor m n ℝ} (hB : B.IsPosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ l2UnitSphere n, δ ≤ B.homogForm x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_l2UnitSphere n).exists_isMinOn
    (nonempty_l2UnitSphere hn) (continuous_homogForm B).continuousOn
  exact ⟨B.homogForm x₀, hB x₀ (ne_zero_of_mem_l2UnitSphere hx₀), fun x hx ↦ hmin hx⟩

/-- Uniform positive bound `M > 0` for `|rayleighQuot A B x|` and `l2Norm (rayleighGrad A B x)` on
`l2UnitSphere n` whenever `B` is positive definite. -/
theorem exists_pos_bound_rayleighQuot_and_rayleighGrad {m n : ℕ}
    (A : CubicTensor m n ℝ) {B : CubicTensor m n ℝ} (hB : B.IsPosDef) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ l2UnitSphere n,
      |rayleighQuot A B x| ≤ M ∧ l2Norm (rayleighGrad A B x) ≤ M := by
  by_cases hn : 0 < n
  · have hsub : l2UnitSphere n ⊆ {x | B.homogForm x ≠ 0} :=
      fun x hx ↦ (hB x (ne_zero_of_mem_l2UnitSphere hx)).ne'
    have hcont_f : ContinuousOn (fun x ↦ |rayleighQuot A B x|) (l2UnitSphere n) :=
      ((continuousOn_rayleighQuot A B).mono hsub).abs
    have hcont_g : ContinuousOn (fun x ↦ l2Norm (rayleighGrad A B x)) (l2UnitSphere n) :=
      (continuous_l2Norm n).comp_continuousOn ((continuousOn_rayleighGrad A B).mono hsub)
    obtain ⟨M₁, hM₁⟩ := (isCompact_l2UnitSphere n).bddAbove_image hcont_f
    obtain ⟨M₂, hM₂⟩ := (isCompact_l2UnitSphere n).bddAbove_image hcont_g
    refine ⟨max (max M₁ M₂) 1, by positivity, fun x hx ↦ ⟨?_, ?_⟩⟩
    · exact (hM₁ ⟨x, hx, rfl⟩).trans ((le_max_left M₁ M₂).trans (le_max_left _ 1))
    · exact (hM₂ ⟨x, hx, rfl⟩).trans ((le_max_right M₁ M₂).trans (le_max_left _ 1))
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    exact absurd (Subsingleton.elim x 0) (ne_zero_of_mem_l2UnitSphere hx)

/-- Lipschitz continuity of `rayleighGrad A B` with respect to `l2Norm` on `l2UnitSphere n`
whenever `B` is positive definite. -/
theorem exists_lipschitzOn_rayleighGrad_l2UnitSphere {m n : ℕ}
    (A : CubicTensor m n ℝ) {B : CubicTensor m n ℝ} (hB : B.IsPosDef) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ l2UnitSphere n, ∀ y ∈ l2UnitSphere n,
      l2Norm (rayleighGrad A B x - rayleighGrad A B y) ≤ L * l2Norm (x - y) := by
  let gE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (rayleighGrad A B z.ofLp)
  let eOut : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let eIn : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hgE_eq : gE = eOut ∘ rayleighGrad A B ∘ eIn := rfl
  have hopen : IsOpen {x : Fin n → ℝ | B.homogForm x ≠ 0} :=
    isOpen_ne.preimage (continuous_homogForm B)
  have hcont_diff : ContDiffOn ℝ ⊤ (rayleighGrad A B) {x | B.homogForm x ≠ 0} :=
    contDiffOn_rayleighGrad A B
  have hloc : LocallyLipschitzOn (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) gE := by
    intro z hz
    have hznorm : l2Norm z.ofLp = 1 := by
      simpa [l2Norm_def, mem_sphere_zero_iff_norm] using hz
    have hzne : z.ofLp ≠ 0 := l2Norm_pos_iff.mp (by linarith)
    have hzB : B.homogForm z.ofLp ≠ 0 := (hB z.ofLp hzne).ne'
    have hcdAt : ContDiffAt ℝ 1 (rayleighGrad A B) z.ofLp :=
      (hcont_diff.contDiffAt (hopen.mem_nhds hzB)).of_le (by simp)
    have hcdE : ContDiffAt ℝ 1 gE z := by
      rw [hgE_eq]
      exact (eOut.contDiff.contDiffAt).comp z (hcdAt.comp z eIn.contDiff.contDiffAt)
    obtain ⟨K, t, ht, hlip⟩ := hcdE.exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hcomp
  refine ⟨(K : ℝ) + 1, by positivity, fun x hx y hy ↦ ?_⟩
  have hxE : WithLp.toLp 2 x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simpa [mem_sphere_zero_iff_norm, l2Norm_def] using mem_l2UnitSphere_iff_l2Norm.mp hx
  have hyE : WithLp.toLp 2 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simpa [mem_sphere_zero_iff_norm, l2Norm_def] using mem_l2UnitSphere_iff_l2Norm.mp hy
  have hdist := hK.dist_le_mul (WithLp.toLp 2 x) hxE (WithLp.toLp 2 y) hyE
  have hLHS : dist (gE (WithLp.toLp 2 x)) (gE (WithLp.toLp 2 y)) =
      l2Norm (rayleighGrad A B x - rayleighGrad A B y) := by
    rw [dist_eq_norm, l2Norm_def, WithLp.toLp_sub]
  have hRHS : dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = l2Norm (x - y) := by
    rw [dist_eq_norm, l2Norm_def, WithLp.toLp_sub]
  rw [hLHS, hRHS] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith) (l2Norm_nonneg _))

end BoundednessAndLipschitz

/-! ### Section 6: Concrete `Fin 2` non-vacuity and separation witnesses -/

section Witnesses

private theorem isSymmetric_diag_four_two :
    (diagonal (m := 4) ![(1 : ℝ), 2]).IsSymmetric :=
  (isDiagonal_diagonal _).isSymmetric

private theorem isPosDef_diag_four_two :
    (diagonal (m := 4) ![(1 : ℝ), 2]).IsPosDef := by
  rw [isPosDef_diagonal_iff (by decide) (by decide)]
  intro i; fin_cases i <;> norm_num

/-- `(1, ![1, 0])` is a generalized eigenpair of `(diagonal ![1, 2], zEigenTensor 4 2)`. -/
theorem isGenEigenpair_diag_zEigenTensor_e0 :
    IsGenEigenpair (diagonal (m := 4) ![(1 : ℝ), 2]) (zEigenTensor 4 2) 1 ![1, 0] := by
  rw [isGenEigenpair_zEigenTensor_iff (by decide) (by decide) _ 1
    (by norm_num [mem_l2UnitSphere_iff, dotProduct, Fin.sum_univ_two])]
  exact isZEigenpair_diagonal_e0

/-- `(1, ![1, 0])` is a generalized eigenpair of `(diagonal ![1, 2], identity 4 2)`. -/
theorem isGenEigenpair_diag_identity_e0 :
    IsGenEigenpair (diagonal (m := 4) ![(1 : ℝ), 2]) (identity 4 2) 1 ![1, 0] := by
  rw [isGenEigenpair_identity_iff (by decide)]
  exact isHEigenpair_diagonal_e0

/-- At `x = ![1, 0]`, `rayleighQuot` and `rayleighGrad` for `(diagonal ![1, 2], zEigenTensor 4 2)`
evaluate to `1` and `0`. -/
theorem rayleigh_diag_zEigenTensor_e0 :
    rayleighQuot (diagonal (m := 4) ![(1 : ℝ), 2]) (zEigenTensor 4 2) ![1, 0] = 1 ∧
      rayleighGrad (diagonal (m := 4) ![(1 : ℝ), 2]) (zEigenTensor 4 2) ![1, 0] = 0 := by
  have h1 := isGenEigenpair_diag_zEigenTensor_e0
  have hB : (zEigenTensor 4 2).IsPosDef := isPosDef_zEigenTensor (by decide) (by decide)
  exact ⟨h1.rayleighQuot_eq_of_isPosDef (by decide) hB,
    rayleighGrad_eq_zero_of_isGenEigenpair (by decide) hB h1⟩

/-- Non-eigenvector witness at `x = ![1 / √2, 1 / √2]` on `l2UnitSphere 2` for
`(diagonal ![1, 2], zEigenTensor 4 2)`: `rayleighQuot = 3 / 4`,
`rayleighGrad = ![-1 / √2, 1 / √2] ≠ 0`, and `IsGenEigenpair` fails. -/
theorem rayleigh_diag_zEigenTensor_diagPoint :
    let x : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let A := diagonal (m := 4) ![(1 : ℝ), 2]
    let B := zEigenTensor 4 2
    x ∈ l2UnitSphere 2 ∧ A.IsSymmetric ∧ A.IsPosDef ∧ B.IsSymmetric ∧ B.IsPosDef ∧
      rayleighQuot A B x = 3 / 4 ∧
      rayleighGrad A B x = ![-1 / Real.sqrt 2, 1 / Real.sqrt 2] ∧
      rayleighGrad A B x ≠ 0 ∧
      ¬ IsGenEigenpair A B (3 / 4) x ∧
      ¬ IsConstrainedStationary (rayleighGrad A B x) x := by
  intro x A B
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hx_dot : x ⬝ᵥ x = 1 := by
    simp only [x, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne]; linarith [hsq]
  have hx_sph : x ∈ l2UnitSphere 2 := mem_l2UnitSphere_iff.mpr hx_dot
  have hA_hom : A.homogForm x = 3 / 4 := by
    rw [homogForm_diagonal (by decide)]
    simp only [x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h4 : (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 := by ring
    rw [h4, div_pow, one_pow, hsq]
    norm_num
  have hB_hom : B.homogForm x = 1 := by
    rw [homogForm_zEigenTensor (by decide), hx_dot, one_pow]
  have hquot : rayleighQuot A B x = 3 / 4 := by
    rw [rayleighQuot_apply, hA_hom, hB_hom, div_one]
  have hgrad : rayleighGrad A B x = ![-1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
    funext i
    rw [rayleighGrad_apply, hB_hom, hquot,
      vecContract_zEigenTensor_of_mem_l2UnitSphere (by decide) (by decide) hx_sph,
      vecContract_diagonal (by decide)]
    have h3 : (1 / Real.sqrt 2) ^ 3 = (1 / Real.sqrt 2) ^ 2 * (1 / Real.sqrt 2) := by ring
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq]
    fin_cases i
    · simp only [Nat.cast_ofNat, div_one, show (4 : ℕ) - 1 = 3 by decide]
      rw [show x _ = 1 / Real.sqrt 2 from rfl,
        show (![(1 : ℝ), 2] : Fin 2 → ℝ) _ = 1 from rfl,
        show (![-1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) _ =
          -(1 / Real.sqrt 2) from by simp [neg_div],
        h3, hsq2]; ring
    · simp only [Nat.cast_ofNat, div_one, show (4 : ℕ) - 1 = 3 by decide]
      rw [show x _ = 1 / Real.sqrt 2 from rfl,
        show (![(1 : ℝ), 2] : Fin 2 → ℝ) _ = 2 from rfl,
        show (![-1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) _ =
          1 / Real.sqrt 2 from rfl,
        h3, hsq2]; ring
  have hgrad_ne : rayleighGrad A B x ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [hgrad] at h00
    simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_div, neg_eq_zero, one_div,
      inv_eq_zero] at h00
    exact hne h00
  have hB_pd : B.IsPosDef := isPosDef_zEigenTensor (by decide) (by decide)
  have hnot_eig : ¬ IsGenEigenpair A B (3 / 4) x := by
    intro heig
    rw [← hquot] at heig
    exact hgrad_ne ((rayleighGrad_eq_zero_iff_isGenEigenpair (by decide) hB_pd
      (ne_zero_of_mem_l2UnitSphere hx_sph)).mpr heig)
  have hnot_stat : ¬ IsConstrainedStationary (rayleighGrad A B x) x := by
    rw [isConstrainedStationary_iff_rayleighGrad_eq_zero (by decide)]
    exact hgrad_ne
  exact ⟨hx_sph, isSymmetric_diag_four_two, isPosDef_diag_four_two,
    isSymmetric_zEigenTensor 4 2, hB_pd, hquot, hgrad, hgrad_ne, hnot_eig, hnot_stat⟩

end Witnesses

end Papers.arxiv_1601_01399
