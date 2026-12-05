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

public import Papers.arxiv_1601_01399.GeneralizedEigenpair
public import Papers.arxiv_1601_01399.LinearConvergence
public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Benchmark Tensors for Generalized, Z-, and H-Eigenpair Experiments

Formalization of the seven concrete symmetric benchmark tensor constructions from Section 4
(Examples 1–7) of Gaohang Yu, Zefeng Yu, Yi Xu, and Yisheng Song, *"An adaptive gradient method
for computing generalized tensor eigenpairs"*, `arXiv:1601.01399v1` (`Gradient_methods.tex`),
including full symmetry proofs, entry evaluations, exact H-eigenpair / H-eigenvalue bounds
for the diagonal benchmark tensor of Example 5, and a concrete `Fin 2` non-vacuity witness for the
second-order sufficient condition. All results are proved under standard Lean axioms.

## Main declarations

* Tensor symmetrization operator: `symmetrizeTensor`, `symmetrizeTensor_def`,
  `symmetrizeTensor_apply`, `isSymmetric_symmetrizeTensor`, `symmetrizeTensor_of_isSymmetric`.
* Example 1 (`CubicTensor 4 3 ℝ`, Kofidis–Regalia): `example1Raw`, `example1Tensor`,
  `isSymmetric_example1Tensor`, and entry evaluations `example1Tensor_apply_0000`,
  `example1Tensor_apply_0001`, `example1Tensor_apply_0112`, `example1Tensor_apply_0012`.
* Example 2 (`CubicTensor 4 n ℝ`, `sin(i+j+k+l)`): `example2Tensor`, `isSymmetric_example2Tensor`.
* Example 3 (`CubicTensor 4 n ℝ`, `tan(i)+tan(j)+tan(k)+tan(l)`): `example3Tensor`,
  `isSymmetric_example3Tensor`.
* Example 4 (`CubicTensor 4 n ℝ`, alternating `arctan` sum): `example4Tensor`,
  `example4Tensor_apply_four`, `isSymmetric_example4Tensor`.
* Example 5 (`CubicTensor 4 n ℝ`, diagonal `(i-1)/i`): `example5Tensor`,
  `example5Tensor_apply_const`, `isDiagonal_example5Tensor`, `isSymmetric_example5Tensor`,
  `isHEigenpair_example5Tensor_single`, `isHEigenvalue_example5Tensor_single`,
  `isHEigenvalue_example5Tensor_le`, `isHEigenpair_example5Tensor_five_last`,
  `isHEigenvalue_example5Tensor_five_le`.
* Example 6 (`CubicTensor 4 n ℝ`, alternating harmonic sum): `example6Tensor`,
  `example6Tensor_apply_four`, `isSymmetric_example6Tensor`.
* Example 7 (`CubicTensor 4 n ℝ`, parametrized symmetrized tensor): `example7Raw`,
  `example7Tensor`, `isSymmetric_example7Tensor`, `example7Tensor_apply_const`,
  `example7Tensor_apply_zero_zero_one_two`.
* Concrete `Fin 2` non-vacuity witness: `secondOrderSufficientCond_witness_fin_two`.

## Source correspondence

* `Gradient_methods.tex` (`arXiv:1601.01399v1`):
  - Section 4.1, Example 1 (lines 438–446): `example1Raw`, `example1Tensor`,
    `isSymmetric_example1Tensor`, `example1Tensor_apply_0000`, `example1Tensor_apply_0001`,
    `example1Tensor_apply_0112`, `example1Tensor_apply_0012`.
  - Section 4.1, Example 2 (lines 468–469): `example2Tensor`, `isSymmetric_example2Tensor`.
  - Section 4.1, Example 3 (lines 492–493): `example3Tensor`, `isSymmetric_example3Tensor`.
  - Section 4.1, Example 4 (lines 509–510): `example4Tensor`, `example4Tensor_apply_four`,
    `isSymmetric_example4Tensor`.
  - Section 4.2, Example 5 (lines 535–536) and Table 5 (lines 539–548): `example5Tensor`,
    `isDiagonal_example5Tensor`, `isSymmetric_example5Tensor`,
    `isHEigenpair_example5Tensor_single`, `isHEigenvalue_example5Tensor_single`,
    `isHEigenvalue_example5Tensor_le`, `isHEigenpair_example5Tensor_five_last`,
    `isHEigenvalue_example5Tensor_five_le`.
  - Section 4.2, Example 6 (lines 570–571): `example6Tensor`, `example6Tensor_apply_four`,
    `isSymmetric_example6Tensor`.
  - Section 4.2, Example 7 (lines 595–597): `symmetrizeTensor`, `isSymmetric_symmetrizeTensor`,
    `example7Raw`, `example7Tensor`, `isSymmetric_example7Tensor`, `example7Tensor_apply_const`,
    `example7Tensor_apply_zero_zero_one_two`.

## Formalization notes

None.
-/

public section

open scoped Matrix
open CubicTensor

namespace Papers.arxiv_1601_01399

/-! ### Section 1: Tensor symmetrization operator -/

section Symmetrize

/-- Symmetrization of an order-`m`, dimension-`n` real cubic tensor obtained by averaging over all
`m!` mode permutations `π : Equiv.Perm (Fin m)`. -/
noncomputable def symmetrizeTensor {m n : ℕ} (A : CubicTensor m n ℝ) : CubicTensor m n ℝ :=
  fun idx ↦ (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), A (idx ∘ π)

theorem symmetrizeTensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    symmetrizeTensor A = fun idx ↦
      (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), A (idx ∘ π) := (rfl)

@[simp, grind =] theorem symmetrizeTensor_apply {m n : ℕ} (A : CubicTensor m n ℝ)
    (idx : Fin m → Fin n) :
    symmetrizeTensor A idx =
      (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), A (idx ∘ π) := (rfl)

/-- The symmetrization `symmetrizeTensor A` is always symmetric. -/
theorem isSymmetric_symmetrizeTensor {m n : ℕ} (A : CubicTensor m n ℝ) :
    (symmetrizeTensor A).IsSymmetric := by
  intro σ idx
  simp only [symmetrizeTensor_apply]
  congr 1
  rw [show (fun π : Equiv.Perm (Fin m) ↦ A ((idx ∘ σ) ∘ π)) =
      fun π ↦ A (idx ∘ (σ * π : Equiv.Perm (Fin m))) from
    funext fun π ↦ congrArg A (funext fun _ ↦ rfl)]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π ↦ A (idx ∘ π))

/-- Symmetrizing an already symmetric cubic tensor leaves it unchanged. -/
theorem symmetrizeTensor_of_isSymmetric {m n : ℕ} {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    symmetrizeTensor A = A := by
  funext idx
  simp only [symmetrizeTensor_apply, hA _ idx, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

end Symmetrize

/-! ### Section 2: Example 1 (Kofidis–Regalia 4th-order, 3-dimensional tensor) -/

section Example1

/-- Multiplicity-based entry lookup for the 15 independent components of Example 1
(converting 1-based indices `1, 2, 3` to `0, 1, 2 : Fin 3`). -/
def example1Raw : CubicTensor 4 3 ℝ :=
  fun idx ↦
    match countModeIdx idx 0, countModeIdx idx 1, countModeIdx idx 2 with
    | 4, 0, 0 => 0.2883
    | 3, 1, 0 => -0.0031
    | 3, 0, 1 => 0.1973
    | 2, 2, 0 => -0.2485
    | 1, 2, 1 => 0.1862
    | 2, 0, 2 => 0.3847
    | 1, 3, 0 => 0.2972
    | 2, 1, 1 => -0.2939
    | 1, 1, 2 => 0.0919
    | 1, 0, 3 => -0.3619
    | 0, 4, 0 => 0.1241
    | 0, 3, 1 => -0.3420
    | 0, 2, 2 => 0.2127
    | 0, 1, 3 => 0.2727
    | 0, 0, 4 => -0.3054
    | _, _, _ => 0

theorem example1Raw_def :
    example1Raw = fun idx ↦
      match countModeIdx idx 0, countModeIdx idx 1, countModeIdx idx 2 with
      | 4, 0, 0 => 0.2883
      | 3, 1, 0 => -0.0031
      | 3, 0, 1 => 0.1973
      | 2, 2, 0 => -0.2485
      | 1, 2, 1 => 0.1862
      | 2, 0, 2 => 0.3847
      | 1, 3, 0 => 0.2972
      | 2, 1, 1 => -0.2939
      | 1, 1, 2 => 0.0919
      | 1, 0, 3 => -0.3619
      | 0, 4, 0 => 0.1241
      | 0, 3, 1 => -0.3420
      | 0, 2, 2 => 0.2127
      | 0, 1, 3 => 0.2727
      | 0, 0, 4 => -0.3054
      | _, _, _ => 0 := (rfl)

@[simp, grind =] theorem example1Raw_apply (idx : Fin 4 → Fin 3) :
    example1Raw idx =
      match countModeIdx idx 0, countModeIdx idx 1, countModeIdx idx 2 with
      | 4, 0, 0 => 0.2883
      | 3, 1, 0 => -0.0031
      | 3, 0, 1 => 0.1973
      | 2, 2, 0 => -0.2485
      | 1, 2, 1 => 0.1862
      | 2, 0, 2 => 0.3847
      | 1, 3, 0 => 0.2972
      | 2, 1, 1 => -0.2939
      | 1, 1, 2 => 0.0919
      | 1, 0, 3 => -0.3619
      | 0, 4, 0 => 0.1241
      | 0, 3, 1 => -0.3420
      | 0, 2, 2 => 0.2127
      | 0, 1, 3 => 0.2727
      | 0, 0, 4 => -0.3054
      | _, _, _ => 0 := (rfl)

/-- `example1Raw` is invariant under all mode permutations. -/
theorem isSymmetric_example1Raw : example1Raw.IsSymmetric := fun π idx ↦ by
  simp [example1Raw_apply]

/-- The 4th-order, 3-dimensional symmetric benchmark tensor of Example 1 (Kofidis–Regalia). -/
noncomputable def example1Tensor : CubicTensor 4 3 ℝ := symmetrizeTensor example1Raw

theorem example1Tensor_def : example1Tensor = symmetrizeTensor example1Raw := (rfl)

@[simp, grind =] theorem example1Tensor_apply (idx : Fin 4 → Fin 3) :
    example1Tensor idx = symmetrizeTensor example1Raw idx := (rfl)

/-- `example1Tensor` agrees entrywise with `example1Raw`. -/
theorem example1Tensor_eq_example1Raw : example1Tensor = example1Raw :=
  symmetrizeTensor_of_isSymmetric isSymmetric_example1Raw

/-- `example1Tensor` is symmetric. -/
theorem isSymmetric_example1Tensor : example1Tensor.IsSymmetric :=
  isSymmetric_symmetrizeTensor example1Raw

/-- Verification of `a_{1111} = 0.2883` (`(0,0,0,0) ↦ 0.2883`). -/
theorem example1Tensor_apply_0000 : example1Tensor ![0, 0, 0, 0] = 0.2883 := by
  rw [example1Tensor_eq_example1Raw, example1Raw_apply]
  have hc0 : countModeIdx (![0, 0, 0, 0] : Fin 4 → Fin 3) 0 = 4 := by decide
  have hc1 : countModeIdx (![0, 0, 0, 0] : Fin 4 → Fin 3) 1 = 0 := by decide
  have hc2 : countModeIdx (![0, 0, 0, 0] : Fin 4 → Fin 3) 2 = 0 := by decide
  rw [hc0, hc1, hc2]
  norm_num

/-- Verification of `a_{1112} = -0.0031` (`(0,0,0,1) ↦ -0.0031`). -/
theorem example1Tensor_apply_0001 : example1Tensor ![0, 0, 0, 1] = -0.0031 := by
  rw [example1Tensor_eq_example1Raw, example1Raw_apply]
  have hc0 : countModeIdx (![0, 0, 0, 1] : Fin 4 → Fin 3) 0 = 3 := by decide
  have hc1 : countModeIdx (![0, 0, 0, 1] : Fin 4 → Fin 3) 1 = 1 := by decide
  have hc2 : countModeIdx (![0, 0, 0, 1] : Fin 4 → Fin 3) 2 = 0 := by decide
  rw [hc0, hc1, hc2]
  norm_num

/-- Verification of `a_{1223} = 0.1862` (`(0,1,1,2) ↦ 0.1862`). -/
theorem example1Tensor_apply_0112 : example1Tensor ![0, 1, 1, 2] = 0.1862 := by
  rw [example1Tensor_eq_example1Raw, example1Raw_apply]
  have hc0 : countModeIdx (![0, 1, 1, 2] : Fin 4 → Fin 3) 0 = 1 := by decide
  have hc1 : countModeIdx (![0, 1, 1, 2] : Fin 4 → Fin 3) 1 = 2 := by decide
  have hc2 : countModeIdx (![0, 1, 1, 2] : Fin 4 → Fin 3) 2 = 1 := by decide
  rw [hc0, hc1, hc2]
  norm_num

/-- Verification of `a_{1123} = -0.2939` (`(0,0,1,2) ↦ -0.2939`). -/
theorem example1Tensor_apply_0012 : example1Tensor ![0, 0, 1, 2] = -0.2939 := by
  rw [example1Tensor_eq_example1Raw, example1Raw_apply]
  have hc0 : countModeIdx (![0, 0, 1, 2] : Fin 4 → Fin 3) 0 = 2 := by decide
  have hc1 : countModeIdx (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 = 1 := by decide
  have hc2 : countModeIdx (![0, 0, 1, 2] : Fin 4 → Fin 3) 2 = 1 := by decide
  rw [hc0, hc1, hc2]
  norm_num

end Example1

/-! ### Section 3: Example 2 (`sin(i + j + k + l)`) -/

section Example2

/-- The 4th-order, `n`-dimensional symmetric tensor of Example 2 with entries
`a_{ijkl} = sin((i + 1) + (j + 1) + (k + 1) + (l + 1))`. -/
noncomputable def example2Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  fun idx ↦ Real.sin (((idx 0).1 + 1 : ℝ) + ((idx 1).1 + 1 : ℝ) +
    ((idx 2).1 + 1 : ℝ) + ((idx 3).1 + 1 : ℝ))

theorem example2Tensor_def (n : ℕ) :
    example2Tensor n = fun idx ↦ Real.sin (((idx 0).1 + 1 : ℝ) + ((idx 1).1 + 1 : ℝ) +
      ((idx 2).1 + 1 : ℝ) + ((idx 3).1 + 1 : ℝ)) := (rfl)

@[simp, grind =] theorem example2Tensor_apply (n : ℕ) (idx : Fin 4 → Fin n) :
    example2Tensor n idx = Real.sin (((idx 0).1 + 1 : ℝ) + ((idx 1).1 + 1 : ℝ) +
      ((idx 2).1 + 1 : ℝ) + ((idx 3).1 + 1 : ℝ)) := (rfl)

/-- `example2Tensor n` is symmetric for every `n`. -/
theorem isSymmetric_example2Tensor (n : ℕ) : (example2Tensor n).IsSymmetric := by
  intro π idx
  simp only [example2Tensor_apply, Function.comp_apply]
  congr 1
  have hsum (f : Fin 4 → Fin n) :
      ((f 0).1 + 1 : ℝ) + ((f 1).1 + 1 : ℝ) + ((f 2).1 + 1 : ℝ) + ((f 3).1 + 1 : ℝ) =
        ∑ r : Fin 4, ((f r).1 + 1 : ℝ) := by
    simp [Fin.sum_univ_four, add_assoc]
  rw [hsum (fun r ↦ idx (π r)), hsum idx]
  exact Equiv.sum_comp π (fun r : Fin 4 ↦ ((idx r).1 + 1 : ℝ))

end Example2

/-! ### Section 4: Example 3 (`tan(i) + tan(j) + tan(k) + tan(l)`) -/

section Example3

/-- The 4th-order, `n`-dimensional symmetric tensor of Example 3 with entries
`a_{ijkl} = tan(i + 1) + tan(j + 1) + tan(k + 1) + tan(l + 1)`. -/
noncomputable def example3Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  fun idx ↦ Real.tan ((idx 0).1 + 1 : ℝ) + Real.tan ((idx 1).1 + 1 : ℝ) +
    Real.tan ((idx 2).1 + 1 : ℝ) + Real.tan ((idx 3).1 + 1 : ℝ)

theorem example3Tensor_def (n : ℕ) :
    example3Tensor n = fun idx ↦ Real.tan ((idx 0).1 + 1 : ℝ) + Real.tan ((idx 1).1 + 1 : ℝ) +
      Real.tan ((idx 2).1 + 1 : ℝ) + Real.tan ((idx 3).1 + 1 : ℝ) := (rfl)

@[simp, grind =] theorem example3Tensor_apply (n : ℕ) (idx : Fin 4 → Fin n) :
    example3Tensor n idx = Real.tan ((idx 0).1 + 1 : ℝ) + Real.tan ((idx 1).1 + 1 : ℝ) +
      Real.tan ((idx 2).1 + 1 : ℝ) + Real.tan ((idx 3).1 + 1 : ℝ) := (rfl)

/-- `example3Tensor n` is symmetric for every `n`. -/
theorem isSymmetric_example3Tensor (n : ℕ) : (example3Tensor n).IsSymmetric := by
  intro π idx
  simp only [example3Tensor_apply, Function.comp_apply]
  have hsum (f : Fin 4 → Fin n) :
      Real.tan ((f 0).1 + 1 : ℝ) + Real.tan ((f 1).1 + 1 : ℝ) +
          Real.tan ((f 2).1 + 1 : ℝ) + Real.tan ((f 3).1 + 1 : ℝ) =
        ∑ r : Fin 4, Real.tan ((f r).1 + 1 : ℝ) := by
    simp [Fin.sum_univ_four, add_assoc]
  rw [hsum (fun r ↦ idx (π r)), hsum idx]
  exact Equiv.sum_comp π (fun r : Fin 4 ↦ Real.tan ((idx r).1 + 1 : ℝ))

end Example3

/-! ### Section 5: Example 4 (alternating `arctan` sum) -/

section Example4

/-- The 4th-order, `n`-dimensional symmetric tensor of Example 4 with entries
`a_{ijkl} = ∑ r : Fin 4, arctan((-1)^(idx r + 1) * (idx r + 1) / n)`. -/
noncomputable def example4Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  fun idx ↦
    ∑ r : Fin 4, Real.arctan ((-1 : ℝ) ^ (idx r).1.succ * (((idx r).1 + 1 : ℝ) / (n : ℝ)))

theorem example4Tensor_def (n : ℕ) :
    example4Tensor n = fun idx ↦
      ∑ r : Fin 4,
        Real.arctan ((-1 : ℝ) ^ (idx r).1.succ * (((idx r).1 + 1 : ℝ) / (n : ℝ))) := (rfl)

@[simp, grind =] theorem example4Tensor_apply (n : ℕ) (idx : Fin 4 → Fin n) :
    example4Tensor n idx =
      ∑ r : Fin 4,
        Real.arctan ((-1 : ℝ) ^ (idx r).1.succ * (((idx r).1 + 1 : ℝ) / (n : ℝ))) := (rfl)

/-- Four-term expansion of `example4Tensor n idx`. -/
theorem example4Tensor_apply_four (n : ℕ) (idx : Fin 4 → Fin n) :
    example4Tensor n idx =
      Real.arctan ((-1 : ℝ) ^ (idx 0).1.succ * (((idx 0).1 + 1 : ℝ) / (n : ℝ))) +
        Real.arctan ((-1 : ℝ) ^ (idx 1).1.succ * (((idx 1).1 + 1 : ℝ) / (n : ℝ))) +
        Real.arctan ((-1 : ℝ) ^ (idx 2).1.succ * (((idx 2).1 + 1 : ℝ) / (n : ℝ))) +
        Real.arctan ((-1 : ℝ) ^ (idx 3).1.succ * (((idx 3).1 + 1 : ℝ) / (n : ℝ))) := by
  simp only [example4Tensor_apply, Fin.sum_univ_four, add_assoc]

/-- `example4Tensor n` is symmetric for every `n`. -/
theorem isSymmetric_example4Tensor (n : ℕ) : (example4Tensor n).IsSymmetric :=
  fun π idx ↦ Equiv.sum_comp π
    (fun r : Fin 4 ↦ Real.arctan ((-1 : ℝ) ^ (idx r).1.succ * (((idx r).1 + 1 : ℝ) / (n : ℝ))))

end Example4

/-! ### Section 6: Example 5 (diagonal tensor `a_{iiii} = (i - 1) / i`) -/

section Example5

/-- The 4th-order, `n`-dimensional diagonal tensor of Example 5 with diagonal entries
`a_{iiii} = i / (i + 1)` in 0-based indexing (representing `(i - 1) / i` for `1 ≤ i ≤ n`). -/
noncomputable def example5Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  diagonal (m := 4) (fun i : Fin n ↦ (i.1 : ℝ) / ((i.1 : ℝ) + 1))

theorem example5Tensor_def (n : ℕ) :
    example5Tensor n = diagonal (m := 4) (fun i : Fin n ↦ (i.1 : ℝ) / ((i.1 : ℝ) + 1)) := (rfl)

@[simp, grind =] theorem example5Tensor_apply (n : ℕ) (idx : Fin 4 → Fin n) :
    example5Tensor n idx =
      diagonal (m := 4) (fun i : Fin n ↦ (i.1 : ℝ) / ((i.1 : ℝ) + 1)) idx := (rfl)

/-- Constant-index evaluation `example5Tensor n (fun _ ↦ i) = i / (i + 1)`. -/
theorem example5Tensor_apply_const (n : ℕ) (i : Fin n) :
    example5Tensor n (fun _ ↦ i) = (i.1 : ℝ) / ((i.1 : ℝ) + 1) :=
  diagonal_apply_const (show 0 < 4 by decide) _ i

/-- `example5Tensor n` is diagonal for every `n`. -/
theorem isDiagonal_example5Tensor (n : ℕ) : (example5Tensor n).IsDiagonal :=
  isDiagonal_diagonal _

/-- `example5Tensor n` is symmetric for every `n`. -/
theorem isSymmetric_example5Tensor (n : ℕ) : (example5Tensor n).IsSymmetric :=
  (isDiagonal_example5Tensor n).isSymmetric

/-- For every `i : Fin n`, `((i : ℝ) / (i + 1), Pi.single i 1)` is an H-eigenpair of
`example5Tensor n`. -/
theorem isHEigenpair_example5Tensor_single {n : ℕ} (i : Fin n) :
    (example5Tensor n).IsHEigenpair ((i.1 : ℝ) / ((i.1 : ℝ) + 1)) (Pi.single i (1 : ℝ)) := by
  refine ⟨ne_zero_of_mem_l2UnitSphere (single_mem_l2UnitSphere i), ?_⟩
  funext j
  rw [example5Tensor_def, vecContract_diagonal (show 0 < 4 by decide), Pi.smul_apply,
    powVec_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; rfl
  · simp [Pi.single_eq_of_ne hji]

/-- For every `i : Fin n`, `(i : ℝ) / (i + 1)` is an H-eigenvalue of `example5Tensor n`. -/
theorem isHEigenvalue_example5Tensor_single {n : ℕ} (i : Fin n) :
    (example5Tensor n).IsHEigenvalue ((i.1 : ℝ) / ((i.1 : ℝ) + 1)) :=
  ⟨Pi.single i (1 : ℝ), isHEigenpair_example5Tensor_single i⟩

/-- For `0 < n`, every real H-eigenvalue `lam` of `example5Tensor n` satisfies
`lam ≤ (n - 1) / n`. -/
theorem isHEigenvalue_example5Tensor_le {n : ℕ} (hn : 0 < n) {lam : ℝ}
    (hlam : (example5Tensor n).IsHEigenvalue lam) :
    lam ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
  rcases hlam with ⟨x, hx0, hvec⟩
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx0 (funext hall)
  rcases hex with ⟨i, hi⟩
  have hcon := congrFun hvec i
  rw [example5Tensor_def, vecContract_diagonal (show 0 < 4 by decide), Pi.smul_apply,
    powVec_apply, smul_eq_mul] at hcon
  have hlam_eq : lam = (i.1 : ℝ) / ((i.1 : ℝ) + 1) :=
    (mul_right_cancel₀ (pow_ne_zero (4 - 1) hi) hcon).symm
  rw [hlam_eq]
  have hpos1 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hi_le : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_sub_one_of_lt i.isLt)
  have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    have : n = (n - 1) + 1 := by omega
    exact_mod_cast this
  nlinarith

/-- At `n = 5`, `(4 / 5, Pi.single 4 1)` is an H-eigenpair of `example5Tensor 5`. -/
theorem isHEigenpair_example5Tensor_five_last :
    (example5Tensor 5).IsHEigenpair (4 / 5) (Pi.single (4 : Fin 5) (1 : ℝ)) := by
  have hval : ((4 : Fin 5).1 : ℝ) / (((4 : Fin 5).1 : ℝ) + 1) = 4 / 5 := by norm_num
  rw [← hval]
  exact isHEigenpair_example5Tensor_single (4 : Fin 5)

/-- At `n = 5`, every real H-eigenvalue of `example5Tensor 5` is at most `4 / 5`. -/
theorem isHEigenvalue_example5Tensor_five_le {lam : ℝ}
    (hlam : (example5Tensor 5).IsHEigenvalue lam) : lam ≤ 4 / 5 := by
  have h := isHEigenvalue_example5Tensor_le (by decide : 0 < 5) hlam
  norm_num at h
  exact h

end Example5

/-! ### Section 7: Example 6 (alternating harmonic sum) -/

section Example6

/-- The 4th-order, `n`-dimensional symmetric tensor of Example 6 with entries
`a_{ijkl} = ∑ r : Fin 4, (-1)^(idx r + 1) / (idx r + 1)`. -/
noncomputable def example6Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  fun idx ↦ ∑ r : Fin 4, (-1 : ℝ) ^ (idx r).1.succ / ((idx r).1 + 1 : ℝ)

theorem example6Tensor_def (n : ℕ) :
    example6Tensor n =
      fun idx ↦ ∑ r : Fin 4, (-1 : ℝ) ^ (idx r).1.succ / ((idx r).1 + 1 : ℝ) := (rfl)

@[simp, grind =] theorem example6Tensor_apply (n : ℕ) (idx : Fin 4 → Fin n) :
    example6Tensor n idx =
      ∑ r : Fin 4, (-1 : ℝ) ^ (idx r).1.succ / ((idx r).1 + 1 : ℝ) := (rfl)

/-- Four-term expansion of `example6Tensor n idx`. -/
theorem example6Tensor_apply_four (n : ℕ) (idx : Fin 4 → Fin n) :
    example6Tensor n idx =
      (-1 : ℝ) ^ (idx 0).1.succ / ((idx 0).1 + 1 : ℝ) +
        (-1 : ℝ) ^ (idx 1).1.succ / ((idx 1).1 + 1 : ℝ) +
        (-1 : ℝ) ^ (idx 2).1.succ / ((idx 2).1 + 1 : ℝ) +
        (-1 : ℝ) ^ (idx 3).1.succ / ((idx 3).1 + 1 : ℝ) := by
  simp only [example6Tensor_apply, Fin.sum_univ_four, add_assoc]

/-- `example6Tensor n` is symmetric for every `n`. -/
theorem isSymmetric_example6Tensor (n : ℕ) : (example6Tensor n).IsSymmetric :=
  fun π idx ↦ Equiv.sum_comp π
    (fun r : Fin 4 ↦ (-1 : ℝ) ^ (idx r).1.succ / ((idx r).1 + 1 : ℝ))

end Example6

/-! ### Section 8: Example 7 (parametrized symmetrized 4th-order tensor) -/

section Example7

/-- Unsymmetrized raw tensor for Example 7 with `a_{iiii} = 2 * (i + 1)` and, when `3 ≤ n`,
`a_{0,0,1,2} = 4 * b` (representing `a_{1123} = 4b` in 1-based indexing). -/
noncomputable def example7Raw (n : ℕ) (b : ℝ) : CubicTensor 4 n ℝ :=
  fun idx ↦
    if idx 0 = idx 1 ∧ idx 1 = idx 2 ∧ idx 2 = idx 3 then
      2 * ((idx 0).1 + 1 : ℝ)
    else if h : 3 ≤ n then
      if idx 0 = ⟨0, by omega⟩ ∧ idx 1 = ⟨0, by omega⟩ ∧
          idx 2 = ⟨1, by omega⟩ ∧ idx 3 = ⟨2, by omega⟩ then
        4 * b
      else 0
    else 0

theorem example7Raw_def (n : ℕ) (b : ℝ) :
    example7Raw n b = fun idx ↦
      if idx 0 = idx 1 ∧ idx 1 = idx 2 ∧ idx 2 = idx 3 then
        2 * ((idx 0).1 + 1 : ℝ)
      else if h : 3 ≤ n then
        if idx 0 = ⟨0, by omega⟩ ∧ idx 1 = ⟨0, by omega⟩ ∧
            idx 2 = ⟨1, by omega⟩ ∧ idx 3 = ⟨2, by omega⟩ then
          4 * b
        else 0
      else 0 := (rfl)

@[simp, grind =] theorem example7Raw_apply (n : ℕ) (b : ℝ) (idx : Fin 4 → Fin n) :
    example7Raw n b idx =
      if idx 0 = idx 1 ∧ idx 1 = idx 2 ∧ idx 2 = idx 3 then
        2 * ((idx 0).1 + 1 : ℝ)
      else if h : 3 ≤ n then
        if idx 0 = ⟨0, by omega⟩ ∧ idx 1 = ⟨0, by omega⟩ ∧
            idx 2 = ⟨1, by omega⟩ ∧ idx 3 = ⟨2, by omega⟩ then
          4 * b
        else 0
      else 0 := (rfl)

/-- The 4th-order, `n`-dimensional parametrized symmetric benchmark tensor of Example 7,
obtained by symmetrizing `example7Raw n b`. -/
noncomputable def example7Tensor (n : ℕ) (b : ℝ) : CubicTensor 4 n ℝ :=
  symmetrizeTensor (example7Raw n b)

theorem example7Tensor_def (n : ℕ) (b : ℝ) :
    example7Tensor n b = symmetrizeTensor (example7Raw n b) := (rfl)

@[simp, grind =] theorem example7Tensor_apply (n : ℕ) (b : ℝ) (idx : Fin 4 → Fin n) :
    example7Tensor n b idx = symmetrizeTensor (example7Raw n b) idx := (rfl)

/-- `example7Tensor n b` is symmetric for every `n` and `b`. -/
theorem isSymmetric_example7Tensor (n : ℕ) (b : ℝ) : (example7Tensor n b).IsSymmetric :=
  isSymmetric_symmetrizeTensor (example7Raw n b)

/-- Diagonal entries of `example7Tensor n b` satisfy `a_{iiii} = 2 * (i + 1)`. -/
theorem example7Tensor_apply_const (n : ℕ) (b : ℝ) (i : Fin n) :
    example7Tensor n b (fun _ ↦ i) = 2 * (i.1 + 1 : ℝ) := by
  simp only [example7Tensor_apply, symmetrizeTensor_apply, Function.comp_apply, example7Raw_apply,
    and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial 4 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- When `3 ≤ n`, the `(0, 0, 1, 2)` entry of `example7Tensor n b` equals `b / 3`. -/
theorem example7Tensor_apply_zero_zero_one_two {n : ℕ} (hn : 3 ≤ n) (b : ℝ) :
    example7Tensor n b ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] = b / 3 := by
  let idx : Fin 4 → Fin n := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  change symmetrizeTensor (example7Raw n b) idx = b / 3
  rw [symmetrizeTensor_apply]
  have hterm (π : Equiv.Perm (Fin 4)) :
      example7Raw n b (idx ∘ π) =
        (if (π 0 = 0 ∨ π 0 = 1) ∧ (π 1 = 0 ∨ π 1 = 1) ∧ π 2 = 2 ∧ π 3 = 3 then (1 : ℕ) else 0) *
          (4 * b) := by
    simp only [example7Raw_apply, Function.comp_apply, hn, ↓reduceDIte]
    have hnd : ¬ (idx (π 0) = idx (π 1) ∧ idx (π 1) = idx (π 2) ∧ idx (π 2) = idx (π 3)) := by
      rintro ⟨h01, h12, h23⟩
      have hall : ∀ k : Fin 4, idx (π k) = idx (π 0) := fun k ↦ by
        fin_cases k
        · rfl
        · exact h01.symm
        · exact (h01.trans h12).symm
        · exact ((h01.trans h12).trans h23).symm
      have h0 : idx 0 = idx (π 0) := by simpa using hall (π.symm 0)
      have h2 : idx 2 = idx (π 0) := by simpa using hall (π.symm 2)
      have h02 : (0 : ℕ) = 2 := by simpa [idx] using congrArg Fin.val (h0.trans h2.symm)
      omega
    simp only [hnd, ↓reduceIte]
    have hcond :
        (idx (π 0) = ⟨0, by omega⟩ ∧ idx (π 1) = ⟨0, by omega⟩ ∧
            idx (π 2) = ⟨1, by omega⟩ ∧ idx (π 3) = ⟨2, by omega⟩) ↔
          ((π 0 = 0 ∨ π 0 = 1) ∧ (π 1 = 0 ∨ π 1 = 1) ∧ π 2 = 2 ∧ π 3 = 3) := by
      have hk0 (k : Fin 4) : idx k = ⟨0, by omega⟩ ↔ k = 0 ∨ k = 1 := by
        fin_cases k <;> simp [idx, Fin.ext_iff]
      have hk1 (k : Fin 4) : idx k = ⟨1, by omega⟩ ↔ k = 2 := by
        fin_cases k <;> simp [idx, Fin.ext_iff]
      have hk2 (k : Fin 4) : idx k = ⟨2, by omega⟩ ↔ k = 3 := by
        fin_cases k <;> simp [idx, Fin.ext_iff]
      rw [hk0, hk0, hk1, hk2]
    by_cases hc : (π 0 = 0 ∨ π 0 = 1) ∧ (π 1 = 0 ∨ π 1 = 1) ∧ π 2 = 2 ∧ π 3 = 3
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hcond.mpr hc) h',
        ite_eq_left_iff.mpr fun h' ↦ absurd hc h', Nat.cast_one, one_mul]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hcond.mp h') hc,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hc, Nat.cast_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum]
  have hcount :
      (∑ π : Equiv.Perm (Fin 4),
        if (π 0 = 0 ∨ π 0 = 1) ∧ (π 1 = 0 ∨ π 1 = 1) ∧ π 2 = 2 ∧ π 3 = 3 then (1 : ℕ) else 0) =
        2 := by decide
  rw [hcount]
  norm_num [Nat.factorial]
  ring

end Example7

/-! ### Section 9: Concrete `Fin 2` non-vacuity witness for `SecondOrderSufficientCond` -/

section Witnesses

private lemma bt_hasFDerivAt_dot_two (x₀ : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y ⬝ᵥ y) (dotCLM ((2 : ℝ) • x₀)) x₀ := by
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have heq : (fun y : Fin 2 → ℝ ↦ y ⬝ᵥ y) =
      fun y ↦ y 0 * y 0 + y 1 * y 1 := by
    funext y
    simp [dotProduct, Fin.sum_univ_two]
  rw [heq]
  refine ((hp0.mul hp0).add (hp1.mul hp1)).congr_fderiv ?_
  ext w
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    dotCLM_apply, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

private lemma bt_mulVec_zEigenTensor_four_two_e0 (v : Fin 2 → ℝ) :
    (zEigenTensor 4 2).matContract ![1, 0] *ᵥ v = ![v 0, (1 / 3 : ℝ) * v 1] := by
  let B : CubicTensor 4 2 ℝ := zEigenTensor 4 2
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hB_symm : B.IsSymmetric := isSymmetric_zEigenTensor 4 2
  have hd1 : HasFDerivAt B.vecContract (B.vecContractFDeriv x₀) x₀ :=
    hB_symm.hasFDerivAt_vecContract (by decide) x₀
  have hvec_eq : B.vecContract = fun y : Fin 2 → ℝ ↦ (y ⬝ᵥ y) • y := by
    funext y
    have h := vecContract_zEigenTensor (m := 4) (n := 2) (by decide) (by decide) y
    simpa using h
  have hd2 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y ⬝ᵥ y) • y)
      ((x₀ ⬝ᵥ x₀) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ) +
        (dotCLM ((2 : ℝ) • x₀)).smulRight x₀) x₀ :=
    (bt_hasFDerivAt_dot_two x₀).smul (hasFDerivAt_id x₀)
  rw [hvec_eq] at hd1
  have heq := DFunLike.congr_fun (hd1.unique hd2) v
  simp only [vecContractFDeriv_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, dotCLM_apply, ContinuousLinearMap.id_apply] at heq
  have hx0_dot : x₀ ⬝ᵥ x₀ = 1 := by simp [x₀, dotProduct, Fin.sum_univ_two]
  have hx0_v : ((2 : ℝ) • x₀) ⬝ᵥ v = 2 * v 0 := by simp [x₀, dotProduct, Fin.sum_univ_two]
  rw [hx0_dot, hx0_v, one_smul] at heq
  funext i
  have hi := congrFun heq i
  simp only [Nat.cast_ofNat, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  fin_cases i
  · simp [x₀] at hi ⊢; linarith
  · simp [x₀] at hi ⊢; linarith

/-- Concrete `Fin 2` non-vacuity witness for `SecondOrderSufficientCond`:
at `x_* = ![1, 0]`, the pair `(diagonal (m := 4) ![2, 1], zEigenTensor 4 2)` satisfies
`x_* ∈ l2UnitSphere 2`, `rayleighGrad = 0`, and `v ⬝ᵥ (rayleighHessian *ᵥ v) = -8 < 0`
for all `v ∈ l2UnitSphere 2` orthogonal to `x_*`. -/
theorem secondOrderSufficientCond_witness_fin_two :
    SecondOrderSufficientCond (diagonal (m := 4) ![(2 : ℝ), 1]) (zEigenTensor 4 2) ![1, 0] := by
  let A : CubicTensor 4 2 ℝ := diagonal (m := 4) ![(2 : ℝ), 1]
  let B : CubicTensor 4 2 ℝ := zEigenTensor 4 2
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hx0_dot : x₀ ⬝ᵥ x₀ = 1 := by
    simp [x₀, dotProduct, Fin.sum_univ_two]
  have hx0_sph : x₀ ∈ l2UnitSphere 2 := mem_l2UnitSphere_iff.mpr hx0_dot
  have hA_hom : A.homogForm x₀ = 2 := by
    rw [homogForm_diagonal (by decide)]
    simp [x₀, Fin.sum_univ_two]
  have hB_hom : B.homogForm x₀ = 1 := by
    rw [homogForm_zEigenTensor (by decide), hx0_dot, one_pow]
  have hA_vec : A.vecContract x₀ = ![2, 0] := by
    funext i
    rw [vecContract_diagonal (by decide)]
    fin_cases i <;> simp [x₀]
  have hB_vec : B.vecContract x₀ = x₀ :=
    vecContract_zEigenTensor_of_mem_l2UnitSphere (by decide) (by decide) hx0_sph
  have hgrad : rayleighGrad A B x₀ = 0 := by
    funext i
    rw [rayleighGrad_apply, rayleighQuot_apply, hA_hom, hB_hom, hA_vec, hB_vec]
    fin_cases i <;> simp [x₀]
  refine ⟨hx0_sph, hgrad, fun v hv horth ↦ ?_⟩
  have hv0 : v 0 = 0 := by
    simpa [x₀, dotProduct, Fin.sum_univ_two] using horth
  have hv1_sq : v 1 ^ 2 = 1 := by
    have hv_dot := mem_l2UnitSphere_iff.mp hv
    simp only [dotProduct, Fin.sum_univ_two, hv0] at hv_dot
    linarith
  have hA_mat_v : A.matContract x₀ *ᵥ v = ![2 * v 0, 0] := by
    rw [matContract_diagonal (by decide)]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x₀]
  have hB_mat_v : B.matContract x₀ *ᵥ v = ![v 0, (1 / 3 : ℝ) * v 1] :=
    bt_mulVec_zEigenTensor_four_two_e0 v
  have hAB_v : symmOuterProd (A.vecContract x₀) (B.vecContract x₀) *ᵥ v = ![4 * v 0, 0] := by
    rw [mulVec_symmOuterProd, hA_vec, hB_vec]
    funext i
    fin_cases i <;> simp [x₀, dotProduct, Fin.sum_univ_two]
    ring
  have hBB_v : symmOuterProd (B.vecContract x₀) (B.vecContract x₀) *ᵥ v = ![2 * v 0, 0] := by
    rw [mulVec_symmOuterProd, hB_vec]
    funext i
    fin_cases i <;> simp [x₀, dotProduct, Fin.sum_univ_two]
    ring
  have hHv : rayleighHessian A B x₀ *ᵥ v = ![0, -8 * v 1] := by
    rw [rayleighHessian_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hA_hom, hB_hom, hA_mat_v, hB_mat_v, hAB_v, hBB_v]
    funext i
    fin_cases i <;> simp <;> ring
  rw [hHv]
  simp only [dotProduct, Fin.sum_univ_two, hv0, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

end Witnesses

end Papers.arxiv_1601_01399
