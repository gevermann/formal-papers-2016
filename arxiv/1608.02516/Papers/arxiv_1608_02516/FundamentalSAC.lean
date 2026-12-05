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

public import PaperLib.Geometry.Contact.IndefiniteFlatKenmotsu
public import Papers.arxiv_1608_02516.Defs
public import Papers.arxiv_1608_02516.NewtonTransform

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Fundamental Equations of SAC Half-Lightlike Submanifolds (Section 4.1)

This module formalizes Section 4.1 of Massamba–Ssekajja (`arXiv:1608.02516v1`):

1. **Algebraic linear-operator layer** (`B = φ • A - a • 1` on `V` with `d = finrank ℝ V`):
   `meanCurvShift` ($J_r^*$), `meanCurvShift_eq_sum`, `meanCurvShift_eq_eigen_sum`, repaired
   Prop. 4.1 (`higherMeanCurv_affine_one`) and Prop. 4.2 (`higherMeanCurv_affine_eq`),
   `newtonTransShift` ($\mathcal{N}_r^*$), Thm. 4.4 (`newtonTransShift_eq_expansion`), Prop. 4.5
   (`trace_{newtonTrans,comp_newtonTrans,sq_comp_newtonTrans}_affine`), Cor. 4.6
   (`trace_newtonTransShift`), Thm. 4.7 (`newtonTransShift_{one,succ}`), and Cor. 4.8.
2. **Half-lightlike SAC manifold layer**: smooth shifts `sacMeanCurvShift`, `sacNewtonTransShift`,
   manifold lifts of Prop. 4.1–Cor. 4.8, screen-restriction trace $\varphi S_1^* - n a$, and
   $a = 0$ ($\xi \in \Gamma(S(TM))$) specializations.
3. **Genuine-carrier counterexamples**: global 3D → 5D screen-almost-homothetic cone family
   `tiltedCone5HalfLightlike a` in `(Fin 5 → ℝ, flatCosymplecticModel5)` under SSNM refuting
   literal Prop. 4.1, Prop. 4.2 Eq. `(4.3)`, Prop. 4.5(c) Eq. `(4.10)`, and Cor. 4.8(b).

All declarations live in `namespace Papers.arxiv_1608_02516` under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative Function Manifold Polynomial TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1608_02516

section LinearAlgebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma eval_matrix_charpoly_eq_det {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    M.charpoly.eval t = (t • (1 : Matrix (Fin d) (Fin d) ℝ) - M).det := by
  have hmap : (Polynomial.evalRingHom t).mapMatrix M.charmatrix =
      t • (1 : Matrix (Fin d) (Fin d) ℝ) - M := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, hmap]

private lemma charpoly_affine_eq_sum (A : V →ₗ[ℝ] V) (a φ : ℝ) :
    (φ • A - a • (1 : V →ₗ[ℝ] V)).charpoly =
      ∑ α ∈ Finset.range (Module.finrank ℝ V + 1),
        C ((-1 : ℝ) ^ α * φ ^ α * higherMeanCurv A α) *
          (X + C a) ^ (Module.finrank ℝ V - α) := by
  set d := Module.finrank ℝ V; let b := Module.finBasis ℝ V
  by_cases hφ : φ = 0
  · subst hφ
    have hmat : LinearMap.toMatrix b b ((0 : ℝ) • A - a • (1 : V →ₗ[ℝ] V)) =
        Matrix.diagonal (fun _ : Fin d ↦ -a) := by
      ext i j; simp only [zero_smul, zero_sub, map_neg, map_smul, LinearMap.toMatrix_one,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, map_neg, sub_neg_eq_add]
    symm; rw [Finset.sum_eq_single 0 (fun α _ hα0 ↦ by rw [zero_pow hα0]; simp)
      (fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos d))))]; simp [d]
  · refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    change (φ • A - a • (1 : V →ₗ[ℝ] V)).charpoly.eval t = (Polynomial.evalRingHom t)
      (∑ α ∈ Finset.range (d + 1),
        C ((-1 : ℝ) ^ α * φ ^ α * higherMeanCurv A α) * (X + C a) ^ (d - α))
    have hmat : LinearMap.toMatrix b b (φ • A - a • (1 : V →ₗ[ℝ] V)) =
        φ • LinearMap.toMatrix b b A - a • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp [map_sub, map_smul]
    rw [← LinearMap.charpoly_toMatrix _ b, hmat, eval_matrix_charpoly_eq_det]
    have hsub : t • (1 : Matrix (Fin d) (Fin d) ℝ) - (φ • LinearMap.toMatrix b b A - a • 1) =
        φ • (((t + a) / φ) • 1 - LinearMap.toMatrix b b A) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> field_simp <;> ring
    rw [hsub, Matrix.det_smul, Fintype.card_fin, ← eval_matrix_charpoly_eq_det,
      LinearMap.charpoly_toMatrix, charpoly_eq_sum_higherMeanCurv A]
    change φ ^ d * (Polynomial.evalRingHom ((t + a) / φ)) _ = _
    simp only [map_sum, map_mul, map_pow, map_add, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_le : α ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
    rw [div_pow, show φ ^ d = φ ^ α * φ ^ (d - α) by rw [← pow_add, Nat.add_sub_cancel' hα_le]]
    dsimp only [d]; field_simp

private lemma coeff_X_add_C_pow_eq (a : ℝ) (m k : ℕ) :
    ((X + C a) ^ m).coeff k = if k ≤ m then (Nat.choose m k : ℝ) * a ^ (m - k) else 0 := by
  have hterm (i : ℕ) : (X ^ i * C a ^ (m - i) * (m.choose i : ℝ[X])).coeff k =
      if k = i then (m.choose i : ℝ) * a ^ (m - i) else 0 := by
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_comm (X ^ i), mul_assoc,
      mul_comm (X ^ i), ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp [mul_comm]
  rw [add_pow, Polynomial.finsetSum_coeff]; simp_rw [hterm]
  by_cases hk : k ≤ m
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun _ _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))]; simp
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); simp [show k ≠ i by omega]

/-- Closed binomial expansion of `higherMeanCurv (φ • A - a • 1) r` for all `r : ℕ`. -/
theorem higherMeanCurv_affine_eq_sum (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    higherMeanCurv (φ • A - a • (1 : V →ₗ[ℝ] V)) r =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r - j) * (Nat.choose (Module.finrank ℝ V - j) (r - j) : ℝ) *
          a ^ (r - j) * φ ^ j * higherMeanCurv A j := by
  set d := Module.finrank ℝ V
  by_cases hr : r ≤ d
  · rw [higherMeanCurv_of_le _ hr, charpoly_affine_eq_sum, Polynomial.finsetSum_coeff,
      Finset.mul_sum]
    have hsplit : Finset.range (d + 1) = Finset.range (r + 1) ∪ Finset.Ico (r + 1) (d + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (r + 1) (d + 1)) fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj
        have hnot : ¬ d - r ≤ d - j := by omega
        rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow_eq,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, mul_zero],
      add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : d - r ≤ d - j := by omega
    rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow_eq, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      show d - j - (d - r) = r - j by omega,
      show Nat.choose (d - j) (d - r) = Nat.choose (d - j) (r - j) by
        rw [← Nat.choose_symm hle, show d - j - (d - r) = r - j by omega]]
    have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (r - j) := by
      rw [← pow_add, show r + j = (r - j) + 2 * j by omega, pow_add,
        Even.neg_one_pow (even_two_mul j), mul_one]
    linear_combination (φ ^ j * higherMeanCurv A j * (Nat.choose (d - j) (r - j) : ℝ) *
      a ^ (r - j)) * hsign
  · rw [higherMeanCurv_of_gt _ (Nat.lt_of_not_ge hr)]
    refine Eq.symm (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hjd : j ≤ d
    · rw [Nat.choose_eq_zero_of_lt (by omega : d - j < r - j), Nat.cast_zero]; ring
    · rw [higherMeanCurv_of_gt A (Nat.lt_of_not_ge hjd)]; ring

/-- Homogeneity of `higherMeanCurv`: $S_r(\varphi A) = \varphi^r S_r(A)$. -/
theorem higherMeanCurv_smul (A : V →ₗ[ℝ] V) (φ : ℝ) (r : ℕ) :
    higherMeanCurv (φ • A) r = φ ^ r * higherMeanCurv A r := by
  have h := higherMeanCurv_affine_eq_sum A 0 φ r; simp only [zero_smul, sub_zero] at h
  rw [h, Finset.sum_eq_single r (fun j hj hne ↦ by
      have hlt : j < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
      rw [zero_pow (by omega : r - j ≠ 0)]; ring)
    (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self r))))]; simp

/-- Homogeneity of `newtonTrans`: $T_r(\varphi A) = \varphi^r T_r(A)$. -/
theorem newtonTrans_smul (A : V →ₗ[ℝ] V) (φ : ℝ) (r : ℕ) :
    newtonTrans (φ • A) r = φ ^ r • newtonTrans A r := by
  rw [newtonTrans_def, newtonTrans_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_le : α ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
  rw [higherMeanCurv_smul, _root_.smul_pow, smul_smul, smul_smul]; congr 1
  rw [show φ ^ r = φ ^ α * φ ^ (r - α) by rw [← pow_add, Nat.add_sub_cancel' hα_le]]; ring

/-- **Mean curvature shift** $J_r^*(A; a, \varphi) := S_r(\varphi A - a\mathbb{I}) - \varphi^r
S_r(A)$ (Section 4.1). -/
def meanCurvShift (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) : ℝ :=
  higherMeanCurv (φ • A - a • (1 : V →ₗ[ℝ] V)) r - φ ^ r * higherMeanCurv A r
/-- Unapplied definition of `meanCurvShift`. -/
theorem meanCurvShift_def (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    meanCurvShift A a φ r =
      higherMeanCurv (φ • A - a • (1 : V →ₗ[ℝ] V)) r - φ ^ r * higherMeanCurv A r := by rfl
@[simp] theorem meanCurvShift_zero (A : V →ₗ[ℝ] V) (a φ : ℝ) : meanCurvShift A a φ 0 = 0 := by
  simp [meanCurvShift_def]
@[simp] theorem meanCurvShift_of_gt (A : V →ₗ[ℝ] V) (a φ : ℝ) {r : ℕ}
    (hr : Module.finrank ℝ V < r) : meanCurvShift A a φ r = 0 := by
  simp [meanCurvShift_def, higherMeanCurv_of_gt _ hr]
@[simp] theorem meanCurvShift_of_a_zero (A : V →ₗ[ℝ] V) (φ : ℝ) (r : ℕ) :
    meanCurvShift A 0 φ r = 0 := by simp [meanCurvShift_def, higherMeanCurv_smul]

/-- Closed binomial formula for $J_r^*(A; a, \varphi)$ (all `r : ℕ`). -/
theorem meanCurvShift_eq_sum (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    meanCurvShift A a φ r =
      ∑ j ∈ Finset.range r,
        (-1 : ℝ) ^ (r - j) * (Nat.choose (Module.finrank ℝ V - j) (r - j) : ℝ) *
          a ^ (r - j) * φ ^ j * higherMeanCurv A j := by
  rw [meanCurvShift_def, higherMeanCurv_affine_eq_sum, Finset.sum_range_succ]; simp

/-- Exact first-order shift: $J_1^*(A; a, \varphi) = -(\dim V)\, a$. -/
@[simp] theorem meanCurvShift_one (A : V →ₗ[ℝ] V) (a φ : ℝ) :
    meanCurvShift A a φ 1 = -(Module.finrank ℝ V : ℝ) * a := by
  rw [meanCurvShift_eq_sum, Finset.range_one, Finset.sum_singleton]; simp

/-- **Repaired Proposition 4.1 (Eq. `(4.1)`)**:
$S_1(\varphi A - a\mathbb{I}) = \varphi S_1(A) - (\dim V)\, a$. -/
theorem higherMeanCurv_affine_one (A : V →ₗ[ℝ] V) (a φ : ℝ) :
    higherMeanCurv (φ • A - a • (1 : V →ₗ[ℝ] V)) 1 =
      φ * higherMeanCurv A 1 - (Module.finrank ℝ V : ℝ) * a := by
  have h := meanCurvShift_one A a φ; rw [meanCurvShift_def, pow_one] at h; linarith

/-- **Repaired Proposition 4.2 (Eq. `(4.2)`)**:
$S_r(\varphi A - a\mathbb{I}) = \varphi^r S_r(A) + J_r^*(A; a, \varphi)$. -/
theorem higherMeanCurv_affine_eq (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    higherMeanCurv (φ • A - a • (1 : V →ₗ[ℝ] V)) r =
      φ ^ r * higherMeanCurv A r + meanCurvShift A a φ r := by
  rw [meanCurvShift_def]; ring

private lemma prod_sub_eq_sum_esymm {ι : Type*} (I : Finset ι)
    (κ : ι → ℝ) (a φ : ℝ) :
    ∏ i ∈ I, (φ * κ i - a) =
      ∑ j ∈ Finset.range (I.card + 1),
        (-1 : ℝ) ^ (I.card + j) * (I.val.map κ).esymm j * a ^ (I.card - j) * φ ^ j := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.card_insert_of_notMem hx,
      Finset.insert_val_of_notMem hx, Multiset.map_cons, sub_mul, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    have hlast : (s.val.map κ).esymm (s.card + 1) = 0 := by
      rw [Finset.esymm_map_val, Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self _),
        Finset.sum_empty]
    have h1 : ∑ j ∈ Finset.range (s.card + 1),
        (-1 : ℝ) ^ (s.card + 1 + (j + 1)) * (κ x ::ₘ s.val.map κ).esymm (j + 1) *
          a ^ (s.card + 1 - (j + 1)) * φ ^ (j + 1) =
        (∑ j ∈ Finset.range (s.card + 1), φ * κ x * ((-1 : ℝ) ^ (s.card + j) *
          (s.val.map κ).esymm j * a ^ (s.card - j) * φ ^ j)) -
        ∑ j ∈ Finset.range (s.card + 1), a * ((-1 : ℝ) ^ (s.card + (j + 1)) *
          (s.val.map κ).esymm (j + 1) * a ^ (s.card - (j + 1)) * φ ^ (j + 1)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Multiset.esymm_cons, show s.card + 1 - (j + 1) = s.card - j by omega,
        show s.card + 1 + (j + 1) = (s.card + j) + 2 by omega, pow_add,
        show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one, pow_succ φ]
      by_cases hlt : j < s.card
      · rw [show s.card - j = (s.card - (j + 1)) + 1 by omega, pow_succ a,
          show s.card + (j + 1) = (s.card + j) + 1 by omega, pow_succ (-1 : ℝ)]; ring
      · rw [show j = s.card by omega, hlast]; ring
    have h2 : ∑ j ∈ Finset.range (s.card + 1),
        a * ((-1 : ℝ) ^ (s.card + j) * (s.val.map κ).esymm j * a ^ (s.card - j) * φ ^ j) =
        a * ((-1 : ℝ) ^ s.card * a ^ s.card) +
        ∑ j ∈ Finset.range (s.card + 1), a * ((-1 : ℝ) ^ (s.card + (j + 1)) *
          (s.val.map κ).esymm (j + 1) * a ^ (s.card - (j + 1)) * φ ^ (j + 1)) := by
      conv_lhs => rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ, hlast]; simp [add_comm]
    rw [h1, h2]
    simp only [Nat.add_zero, Nat.sub_zero, pow_zero, Multiset.esymm_zero, mul_one, pow_succ]; ring

/-- **Repaired eigenbasis formula for $J_r^*$ (Eq. `(4.3)`)**: the first sum runs over **all**
`r`-subsets `I ⊆ Finset.univ` (`0 ≤ i_1 < ... < i_r ≤ n`), rather than omitting `0`. -/
theorem meanCurvShift_eq_eigen_sum {ι : Type*} [Fintype ι]
    {A : V →ₗ[ℝ] V} (b : Module.Basis ι ℝ V) (κ : ι → ℝ) (hκ : ∀ i, A (b i) = κ i • b i)
    (a φ : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    meanCurvShift A a φ r =
      (∑ _I ∈ Finset.powersetCard r (Finset.univ : Finset ι), (-1 : ℝ) ^ r * a ^ r) +
      ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset ι),
        ∑ j ∈ Finset.Ico 1 r,
          (-1 : ℝ) ^ (r + j) * (I.val.map κ).esymm j * a ^ (r - j) * φ ^ j := by
  classical
  have hB : ∀ i, (φ • A - a • (1 : V →ₗ[ℝ] V)) (b i) = (φ * κ i - a) • b i := fun i ↦ by
    simp [hκ i, sub_smul, smul_smul]
  rw [meanCurvShift_def, higherMeanCurv_eq_esymm_of_basis b _ hB,
    higherMeanCurv_eq_esymm_of_basis b κ hκ, Finset.esymm_map_val, Finset.esymm_map_val]
  have hterm : ∀ I ∈ Finset.powersetCard r (Finset.univ : Finset ι),
      ∏ i ∈ I, (φ * κ i - a) = φ ^ r * ∏ i ∈ I, κ i + (-1 : ℝ) ^ r * a ^ r +
        ∑ j ∈ Finset.Ico 1 r,
          (-1 : ℝ) ^ (r + j) * (I.val.map κ).esymm j * a ^ (r - j) * φ ^ j := fun I hI ↦ by
    have hcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    rw [prod_sub_eq_sum_esymm I κ a φ, hcard, Finset.sum_range_succ,
      show Finset.range r = insert 0 (Finset.Ico 1 r) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp),
      show (I.val.map κ).esymm r = ∏ i ∈ I, κ i by
        rw [Finset.esymm_map_val, ← hcard, Finset.powersetCard_self, Finset.sum_singleton],
      show (-1 : ℝ) ^ (r + r) = 1 by rw [← two_mul]; exact Even.neg_one_pow (even_two_mul r)]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, pow_zero, Multiset.esymm_zero,
      one_mul, mul_one]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]; ring

/-- **Newton transformation shift** $\mathcal{N}_r^*(A; a, \varphi) := T_r(\varphi A - a\mathbb{I})
- \varphi^r T_r(A)$ (Theorem 4.4). -/
def newtonTransShift (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) : V →ₗ[ℝ] V :=
  newtonTrans (φ • A - a • (1 : V →ₗ[ℝ] V)) r - φ ^ r • newtonTrans A r
/-- Unapplied definition of `newtonTransShift`. -/
theorem newtonTransShift_def (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    newtonTransShift A a φ r =
      newtonTrans (φ • A - a • (1 : V →ₗ[ℝ] V)) r - φ ^ r • newtonTrans A r := by rfl
@[simp] theorem newtonTransShift_zero (A : V →ₗ[ℝ] V) (a φ : ℝ) :
    newtonTransShift A a φ 0 = 0 := by simp [newtonTransShift_def]
@[simp] theorem newtonTransShift_of_a_zero (A : V →ₗ[ℝ] V) (φ : ℝ) (r : ℕ) :
    newtonTransShift A 0 φ r = 0 := by simp [newtonTransShift_def, newtonTrans_smul]
/-- **Theorem 4.4 (Eq. `(4.5)`)**:
$T_r(\varphi A - a\mathbb{I}) = \varphi^r T_r(A) + \mathcal{N}_r^*(A; a, \varphi)$. -/
theorem newtonTrans_affine_eq (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    newtonTrans (φ • A - a • (1 : V →ₗ[ℝ] V)) r =
      φ ^ r • newtonTrans A r + newtonTransShift A a φ r := by rw [newtonTransShift_def]; abel

omit [FiniteDimensional ℝ V] in
private lemma affine_pow_eq_add_sum (A : V →ₗ[ℝ] V) (a φ : ℝ) (m : ℕ) :
    (φ • A - a • (1 : V →ₗ[ℝ] V)) ^ m =
      (φ • A) ^ m +
        ∑ k ∈ Finset.Icc 1 m,
          ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) •
            (((φ • A) ^ (m - k)) ∘ₗ ((a • (1 : V →ₗ[ℝ] V)) ^ k)) := by
  have hcomm : Commute (φ • A) (-(a • (1 : V →ₗ[ℝ] V))) := by
    change (φ • A) ∘ₗ (-(a • 1)) = (-(a • 1)) ∘ₗ (φ • A)
    ext v; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_neg, map_smul]; rw [smul_neg, smul_comm]
  rw [sub_eq_add_neg, add_comm, hcomm.symm.add_pow,
    show Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [((hcomm.symm.pow_left k).pow_right (m - k)).eq,
    show (-(a • (1 : V →ₗ[ℝ] V))) ^ k = (-1 : ℝ) ^ k • ((a • (1 : V →ₗ[ℝ] V)) ^ k) by
      rw [← neg_one_smul ℝ (a • (1 : V →ₗ[ℝ] V)), _root_.smul_pow]]
  ext v
  change (((φ • A) ^ (m - k))
      (((-1 : ℝ) ^ k • ((a • (1 : V →ₗ[ℝ] V)) ^ k)) ((m.choose k : ℕ) • v))) =
    ((-1 : ℝ) ^ k * (m.choose k : ℝ)) • (((φ • A) ^ (m - k)) (((a • (1 : V →ₗ[ℝ] V)) ^ k) v))
  simp only [LinearMap.smul_apply, map_smul, ← Nat.cast_smul_eq_nsmul ℝ]; rw [smul_smul, mul_comm]

/-- **Theorem 4.4 binomial expansion (Eq. `(4.6)`)** for `1 ≤ r`. -/
theorem newtonTransShift_eq_expansion (A : V →ₗ[ℝ] V) (a φ : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    newtonTransShift A a φ r =
      (∑ α ∈ Finset.Icc 1 r, (-1 : ℝ) ^ α •
        (meanCurvShift A a φ α • (φ • A - a • (1 : V →ₗ[ℝ] V)) ^ (r - α) +
          (φ ^ α * higherMeanCurv A α) •
            ∑ k ∈ Finset.Icc 1 (r - α),
              ((-1 : ℝ) ^ k * (Nat.choose (r - α) k : ℝ)) •
                (((φ • A) ^ (r - α - k)) ∘ₗ ((a • (1 : V →ₗ[ℝ] V)) ^ k)))) +
      ∑ j ∈ Finset.Icc 1 r,
        ((-1 : ℝ) ^ j * (Nat.choose r j : ℝ)) •
          (((φ • A) ^ (r - j)) ∘ₗ ((a • (1 : V →ₗ[ℝ] V)) ^ j)) := by
  have hsplit : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext α; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hB : newtonTrans (φ • A - a • (1 : V →ₗ[ℝ] V)) r =
      (φ • A - a • (1 : V →ₗ[ℝ] V)) ^ r +
        ∑ α ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ α * higherMeanCurv (φ • A - a • (1 : V →ₗ[ℝ] V)) α) •
          (φ • A - a • (1 : V →ₗ[ℝ] V)) ^ (r - α) := by
    rw [newtonTrans_def, hsplit, Finset.sum_insert (by simp)]; simp
  have hA : φ ^ r • newtonTrans A r = (φ • A) ^ r + ∑ α ∈ Finset.Icc 1 r,
      (-1 : ℝ) ^ α • ((φ ^ α * higherMeanCurv A α) • (φ • A) ^ (r - α)) := by
    rw [← newtonTrans_smul, newtonTrans_def, hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, higherMeanCurv_zero, one_mul, one_smul, Nat.sub_zero]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [higherMeanCurv_smul, smul_smul]
  rw [newtonTransShift_def, hB, hA, affine_pow_eq_add_sum A a φ r]
  have hsum : ∑ α ∈ Finset.Icc 1 r,
        ((-1 : ℝ) ^ α * higherMeanCurv (φ • A - a • (1 : V →ₗ[ℝ] V)) α) •
          (φ • A - a • (1 : V →ₗ[ℝ] V)) ^ (r - α) =
      (∑ α ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ α • ((φ ^ α * higherMeanCurv A α) • (φ • A) ^ (r - α))) +
      ∑ α ∈ Finset.Icc 1 r, (-1 : ℝ) ^ α •
        (meanCurvShift A a φ α • (φ • A - a • (1 : V →ₗ[ℝ] V)) ^ (r - α) +
          (φ ^ α * higherMeanCurv A α) •
            ∑ k ∈ Finset.Icc 1 (r - α), ((-1 : ℝ) ^ k * (Nat.choose (r - α) k : ℝ)) •
              (((φ • A) ^ (r - α - k)) ∘ₗ ((a • (1 : V →ₗ[ℝ] V)) ^ k))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← smul_add, higherMeanCurv_affine_eq A a φ α, mul_smul]; congr 1
    rw [add_smul, affine_pow_eq_add_sum A a φ (r - α), smul_add]; abel
  rw [hsum]; abel

private lemma trace_newtonTrans_eq_real (A : V →ₗ[ℝ] V) (r : ℕ) :
    LinearMap.trace ℝ V (newtonTrans A r) =
      (-1 : ℝ) ^ r * ((Module.finrank ℝ V : ℝ) - r) * higherMeanCurv A r := by
  rw [trace_newtonTrans]; split_ifs with hr
  · rw [Nat.cast_sub hr]
  · rw [higherMeanCurv_of_gt A (Nat.lt_of_not_ge hr), mul_zero]

/-- **Proposition 4.5(a) (Eq. `(4.8)`)**. -/
theorem trace_newtonTrans_affine (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    LinearMap.trace ℝ V (newtonTrans (φ • A - a • (1 : V →ₗ[ℝ] V)) r) =
      φ ^ r * LinearMap.trace ℝ V (newtonTrans A r) +
        (-1 : ℝ) ^ r * ((Module.finrank ℝ V : ℝ) - r) * meanCurvShift A a φ r := by
  rw [trace_newtonTrans_eq_real, trace_newtonTrans_eq_real, higherMeanCurv_affine_eq]; ring

/-- **Proposition 4.5(b) (Eq. `(4.9)`)**. -/
theorem trace_comp_newtonTrans_affine (A : V →ₗ[ℝ] V) (a φ : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ V
        ((φ • A - a • (1 : V →ₗ[ℝ] V)) ∘ₗ newtonTrans (φ • A - a • (1 : V →ₗ[ℝ] V)) (r - 1)) =
      φ ^ r * LinearMap.trace ℝ V (A ∘ₗ newtonTrans A (r - 1)) +
        (-1 : ℝ) ^ (r - 1) * (r : ℝ) * meanCurvShift A a φ r := by
  rw [trace_comp_newtonTrans _ hr, trace_comp_newtonTrans _ hr, higherMeanCurv_affine_eq]; ring

/-- **Repaired Proposition 4.5(c) (Eq. `(4.10)`)**. -/
theorem trace_sq_comp_newtonTrans_affine (A : V →ₗ[ℝ] V) (a φ : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ V
        (((φ • A - a • (1 : V →ₗ[ℝ] V)) ^ (2 : ℕ)) ∘ₗ
          newtonTrans (φ • A - a • (1 : V →ₗ[ℝ] V)) (r - 1)) =
      φ ^ (r + 1) * LinearMap.trace ℝ V ((A ^ (2 : ℕ)) ∘ₗ newtonTrans A (r - 1)) +
        (-1 : ℝ) ^ r *
          (-(φ * higherMeanCurv A 1 * meanCurvShift A a φ r) +
            (Module.finrank ℝ V : ℝ) * a * φ ^ r * higherMeanCurv A r +
            (Module.finrank ℝ V : ℝ) * a * meanCurvShift A a φ r +
            ((r : ℝ) + 1) * meanCurvShift A a φ (r + 1)) := by
  rw [trace_sq_comp_newtonTrans _ hr, trace_sq_comp_newtonTrans _ hr, higherMeanCurv_affine_one,
    higherMeanCurv_affine_eq A a φ r, higherMeanCurv_affine_eq A a φ (r + 1), pow_succ]; ring

/-- **Corollary 4.6 (Eq. `(4.11)`)**: $\mathrm{tr}(\mathcal{N}_r^*) = (-1)^r (\dim V - r) J_r^*$. -/
theorem trace_newtonTransShift (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    LinearMap.trace ℝ V (newtonTransShift A a φ r) =
      (-1 : ℝ) ^ r * ((Module.finrank ℝ V : ℝ) - r) * meanCurvShift A a φ r := by
  rw [newtonTransShift_def, map_sub, map_smul, smul_eq_mul, trace_newtonTrans_affine]; ring

/-- **Theorem 4.7 base case (Eq. `(4.12)`)**: $\mathcal{N}_1^* = (\dim V - 1)\, a\, \mathbb{I}$. -/
theorem newtonTransShift_one (A : V →ₗ[ℝ] V) (a φ : ℝ) :
    newtonTransShift A a φ 1 =
      (((Module.finrank ℝ V : ℝ) - 1) * a) • (1 : V →ₗ[ℝ] V) := by
  rw [newtonTransShift_def, newtonTrans_succ _ 0, newtonTrans_succ _ 0, newtonTrans_zero,
    newtonTrans_zero, higherMeanCurv_affine_one, pow_one, pow_one]
  ext v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, one_apply_eq_self, smul_add, smul_smul]; module

/-- **Theorem 4.7 recurrence (Eq. `(4.12)`)**. -/
theorem newtonTransShift_succ (A : V →ₗ[ℝ] V) (a φ : ℝ) (r : ℕ) :
    newtonTransShift A a φ (r + 1) =
      ((-1 : ℝ) ^ (r + 1) * meanCurvShift A a φ (r + 1)) • (1 : V →ₗ[ℝ] V) -
        (a * φ ^ r) • newtonTrans A r - a • newtonTransShift A a φ r +
        φ • (A ∘ₗ newtonTransShift A a φ r) := by
  rw [newtonTransShift_def, newtonTrans_succ _ r, newtonTrans_succ _ r,
    higherMeanCurv_affine_eq A a φ (r + 1), newtonTrans_affine_eq A a φ r, pow_succ']
  ext v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, one_apply_eq_self, map_add, map_smul, smul_add, smul_sub, smul_smul]
  module

/-- **Corollary 4.8(a)** for `1 ≤ r` and `φ ≠ 0`. -/
theorem trace_comp_newtonTransShift (A : V →ₗ[ℝ] V) (a : ℝ) {φ : ℝ} (hφ : φ ≠ 0)
    {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ V (A ∘ₗ newtonTransShift A a φ (r - 1)) =
      (-1 : ℝ) ^ (r - 1) * φ⁻¹ *
        ((r : ℝ) * meanCurvShift A a φ r +
          a * ((Module.finrank ℝ V : ℝ) + 1 - r) *
            (φ ^ (r - 1) * higherMeanCurv A (r - 1) + meanCurvShift A a φ (r - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  have htr := congrArg (LinearMap.trace ℝ V) (newtonTransShift_succ A a φ m)
  rw [trace_newtonTransShift, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    LinearMap.trace_one, trace_newtonTrans_eq_real, trace_newtonTransShift, pow_succ] at htr
  simp only [smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at htr ⊢
  rw [← inv_mul_cancel_left₀ hφ (LinearMap.trace ℝ V (A ∘ₗ newtonTransShift A a φ m))]
  have hφtr : φ * LinearMap.trace ℝ V (A ∘ₗ newtonTransShift A a φ m) =
      (-1 : ℝ) ^ m * (((m : ℝ) + 1) * meanCurvShift A a φ (m + 1) +
        a * ((Module.finrank ℝ V : ℝ) + 1 - ((m : ℝ) + 1)) *
          (φ ^ m * higherMeanCurv A m + meanCurvShift A a φ m)) := by linarith
  rw [hφtr]; ring

/-- **Repaired Corollary 4.8(b)** for `2 ≤ r` and `φ ≠ 0`. -/
theorem trace_sq_comp_newtonTransShift (A : V →ₗ[ℝ] V) (a : ℝ) {φ : ℝ} (hφ : φ ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) :
    LinearMap.trace ℝ V ((A ^ (2 : ℕ)) ∘ₗ newtonTransShift A a φ (r - 1)) =
      φ⁻¹ * LinearMap.trace ℝ V (A ∘ₗ newtonTransShift A a φ r) +
        a * φ⁻¹ * LinearMap.trace ℝ V (A ∘ₗ newtonTransShift A a φ (r - 1)) +
        a * φ ^ (r - 2) * LinearMap.trace ℝ V (A ∘ₗ newtonTrans A (r - 1)) +
        φ⁻¹ * (-1 : ℝ) ^ (r - 1) * meanCurvShift A a φ r * higherMeanCurv A 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, (Nat.sub_add_cancel hr).symm⟩
  set N := newtonTransShift A a φ (m + 1)
  have hcomp := congrArg (fun L : V →ₗ[ℝ] V ↦ LinearMap.trace ℝ V (A ∘ₗ L))
    (newtonTransShift_succ A a φ (m + 1))
  rw [LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_sub, LinearMap.comp_smul,
    LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_smul,
    show A ∘ₗ (1 : V →ₗ[ℝ] V) = A from LinearMap.ext fun _ ↦ rfl,
    show A ∘ₗ (A ∘ₗ N) = (A ^ (2 : ℕ)) ∘ₗ N by ext v; simp [pow_two],
    map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    ← higherMeanCurv_one A] at hcomp
  simp only [smul_eq_mul, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hcomp ⊢
  rw [show (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) by rw [pow_succ]; ring] at hcomp
  rw [← inv_mul_cancel_left₀ hφ (LinearMap.trace ℝ V ((A ^ (2 : ℕ)) ∘ₗ N))]
  have hφsq : φ * LinearMap.trace ℝ V ((A ^ (2 : ℕ)) ∘ₗ N) =
      LinearMap.trace ℝ V (A ∘ₗ newtonTransShift A a φ (m + 2)) +
        a * LinearMap.trace ℝ V (A ∘ₗ N) +
        a * φ ^ (m + 1) * LinearMap.trace ℝ V (A ∘ₗ newtonTrans A (m + 1)) +
        (-1 : ℝ) ^ (m + 1) * meanCurvShift A a φ (m + 2) * higherMeanCurv A 1 := by linarith
  rw [hφsq, pow_succ]; dsimp only [N]; field_simp

end LinearAlgebraic

section HalfLightlikeSAC

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

omit [FiniteDimensional ℝ E] in
private lemma finrank_tangentSpace (x : M) :
    Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
  (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq

section Shifts
variable (H : HalfLightlikeSubmanifold I M J N gAmb)
  (SAmb : IndefiniteAlmostContactMetric J N gAmb)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (φ : M → ℝ)

/-- Pointwise SAC mean-curvature shift $J_r^*(x) := J_r^*(A_E^*(x); a(x), \varphi(x))$. -/
def sacMeanCurvShift (x : M) (r : ℕ) : ℝ :=
  meanCurvShift (H.shapeEStar covAmb x).toLinearMap (H.reebA SAmb x) (φ x) r
theorem sacMeanCurvShift_def (x : M) (r : ℕ) :
    sacMeanCurvShift H SAmb covAmb φ x r =
      meanCurvShift (H.shapeEStar covAmb x).toLinearMap (H.reebA SAmb x) (φ x) r := by rfl
@[simp] theorem sacMeanCurvShift_zero (x : M) : sacMeanCurvShift H SAmb covAmb φ x 0 = 0 :=
  meanCurvShift_zero _ _ _
@[simp] theorem sacMeanCurvShift_one (x : M) :
    sacMeanCurvShift H SAmb covAmb φ x 1 = -(Module.finrank ℝ E : ℝ) * H.reebA SAmb x := by
  rw [sacMeanCurvShift_def, meanCurvShift_one, finrank_tangentSpace]
theorem sacMeanCurvShift_of_reebA_eq_zero {x : M} (ha : H.reebA SAmb x = 0) (r : ℕ) :
    sacMeanCurvShift H SAmb covAmb φ x r = 0 := by
  rw [sacMeanCurvShift_def, ha, meanCurvShift_of_a_zero]

/-- Pointwise SAC Newton-transformation shift $\mathcal{N}_r^*(x) := \mathcal{N}_r^*(A_E^*(x);
a(x), \varphi(x))$. -/
def sacNewtonTransShift (x : M) (r : ℕ) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (newtonTransShift (H.shapeEStar covAmb x).toLinearMap (H.reebA SAmb x) (φ x)
    r).toContinuousLinearMap
theorem sacNewtonTransShift_def (x : M) (r : ℕ) :
    sacNewtonTransShift H SAmb covAmb φ x r =
      (newtonTransShift (H.shapeEStar covAmb x).toLinearMap (H.reebA SAmb x) (φ x)
        r).toContinuousLinearMap := by rfl
@[simp] theorem sacNewtonTransShift_toLinearMap (x : M) (r : ℕ) :
    (sacNewtonTransShift H SAmb covAmb φ x r).toLinearMap =
      newtonTransShift (H.shapeEStar covAmb x).toLinearMap (H.reebA SAmb x) (φ x) r := by rfl
@[simp] theorem sacNewtonTransShift_zero (x : M) : sacNewtonTransShift H SAmb covAmb φ x 0 = 0 := by
  ext v; simp [sacNewtonTransShift_def]
theorem sacNewtonTransShift_of_reebA_eq_zero {x : M} (ha : H.reebA SAmb x = 0) (r : ℕ) :
    sacNewtonTransShift H SAmb covAmb φ x r = 0 := by
  ext v; simp [sacNewtonTransShift_def, ha]

end Shifts

section UnderSAC

variable {H : HalfLightlikeSubmanifold I M J N gAmb}
  {SAmb : IndefiniteAlmostContactMetric J N gAmb}
  {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {φ : M → ℝ}

/-- Linear-map form of Eq. `(2.29)` on a SAC half-lightlike submanifold under SSNM. -/
theorem IsScreenAlmostConformal.shapeN_toLinearMap_eq [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) :
    (H.shapeN covAmb x).toLinearMap =
      φ x • (H.shapeEStar covAmb x).toLinearMap -
        H.reebA SAmb x • (1 : TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
  ext u; exact hSAC.shapeN_eq_sub_reebA hSSNM x u

/-- Difference identity $J_r^*(x) = S_r(x) - \varphi(x)^r S_r^*(x)$ on a SAC submanifold. -/
theorem sacMeanCurvShift_eq_sub [T2Space M] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (r : ℕ) :
    sacMeanCurvShift H SAmb covAmb φ x r =
      meanCurvN H covAmb x r - φ x ^ r * meanCurvStar H covAmb x r := by
  rw [sacMeanCurvShift_def, meanCurvShift_def, ← hSAC.shapeN_toLinearMap_eq hSSNM x,
    meanCurvN_def, meanCurvStar_def]

/-- Difference identity $\mathcal{N}_r^*(x) = T_r(x) - \varphi(x)^r T_r^*(x)$ on a SAC
submanifold. -/
theorem sacNewtonTransShift_eq_sub [T2Space M] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (r : ℕ) :
    sacNewtonTransShift H SAmb covAmb φ x r =
      newtonTransN H covAmb x r - φ x ^ r • newtonTransStar H covAmb x r := by
  ext v; simp [sacNewtonTransShift_def, newtonTransShift_def, ← hSAC.shapeN_toLinearMap_eq hSSNM x,
    newtonTransN_def, newtonTransStar_def]

/-- Smoothness of `sacMeanCurvShift` ($x \mapsto J_r^*(x)$) on a SAC half-lightlike submanifold. -/
theorem contMDiff_sacMeanCurvShift [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ sacMeanCurvShift H SAmb covAmb φ x r) := by
  rw [show (fun x ↦ sacMeanCurvShift H SAmb covAmb φ x r) =
      fun x ↦ meanCurvN H covAmb x r - φ x ^ r * meanCurvStar H covAmb x r from
    funext fun x ↦ sacMeanCurvShift_eq_sub hSSNM hSAC x r]
  exact (contMDiff_meanCurvN H covAmb r).sub
    ((hSAC.contMDiff_phi.pow r).mul (contMDiff_meanCurvStar H covAmb r))

/-- Smoothness of `sacNewtonTransShift` ($x \mapsto \mathcal{N}_r^*(x)$) on a SAC submanifold. -/
theorem contMDiff_sacNewtonTransShift [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x
        (sacNewtonTransShift H SAmb covAmb φ x r)) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [show (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x
        (sacNewtonTransShift H SAmb covAmb φ x r)) =
      fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x
        (newtonTransN H covAmb x r - φ x ^ r • newtonTransStar H covAmb x r) from
    funext fun x ↦ by rw [sacNewtonTransShift_eq_sub hSSNM hSAC x r]]
  exact (contMDiff_newtonTransN H covAmb r).sub_section
    ((hSAC.contMDiff_phi.pow r).smul_section (contMDiff_newtonTransStar H covAmb r))

/-- **Repaired Proposition 4.1 (Eq. `(4.1)`)**:
$S_1(x) = \varphi(x) S_1^*(x) - (\dim M)\, a(x)$ (with $\dim M = n + 1$). -/
theorem prop41_meanCurvN_one [T2Space M] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) :
    meanCurvN H covAmb x 1 =
      φ x * meanCurvStar H covAmb x 1 - (Module.finrank ℝ E : ℝ) * H.reebA SAmb x := by
  rw [meanCurvN_def, meanCurvStar_def, hSAC.shapeN_toLinearMap_eq hSSNM x,
    higherMeanCurv_affine_one, finrank_tangentSpace]

/-- Invariance of the screen distribution $S(T_x M) = \mathrm{range}(P_x)$ under $A_N$. -/
theorem mapsTo_shapeN_screen [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) :
    ∀ u ∈ LinearMap.range (H.screenProj x).toLinearMap,
      (H.shapeN covAmb x).toLinearMap u ∈ LinearMap.range (H.screenProj x).toLinearMap := by
  rintro _ ⟨v, rfl⟩; refine ⟨H.shapeN covAmb x (H.screenProj x v), ?_⟩
  have hdec := H.eq_screenProj_add_radForm_smul x (H.shapeN covAmb x (H.screenProj x v))
  rw [H.radForm_shapeN_of_ssnm hSSNM, H.radForm_screenProj, mul_zero, zero_smul, add_zero] at hdec
  exact hdec.symm

omit [FiniteDimensional ℝ E] in
private lemma screenProj_idem (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (u : TangentSpace I x) : H.screenProj x (H.screenProj x u) = H.screenProj x u := by
  have h := H.eq_screenProj_add_radForm_smul x (H.screenProj x u)
  rw [H.radForm_screenProj, zero_smul, add_zero] at h; exact h.symm

/-- **Screen-restriction specialization of Proposition 4.1**:
$\mathrm{tr}(A_N|_{S(T_x M)}) = \varphi(x) S_1^*(x) - (\dim M - 1)\, a(x) = \varphi S_1^* - n a$. -/
theorem prop41_trace_shapeN_restrict_screen [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) :
    LinearMap.trace ℝ (LinearMap.range (H.screenProj x).toLinearMap)
        ((H.shapeN covAmb x).toLinearMap.restrict (mapsTo_shapeN_screen hSSNM x)) =
      φ x * meanCurvStar H covAmb x 1 -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * H.reebA SAmb x := by
  set S : Submodule ℝ (TangentSpace I x) := LinearMap.range (H.screenProj x).toLinearMap
  let e : TangentSpace I x ≃ₗ[ℝ] S × ℝ :=
    { toFun := fun u ↦ (⟨H.screenProj x u, ⟨u, rfl⟩⟩, H.radForm x u)
      invFun := fun p ↦ p.1.1 + p.2 • H.radSec x
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun c u ↦ by ext <;> simp
      left_inv := fun u ↦ (H.eq_screenProj_add_radForm_smul x u).symm
      right_inv := fun ⟨⟨w, u, hu⟩, t⟩ ↦ by
        change H.screenProj x u = w at hu; ext
        · change H.screenProj x (w + t • H.radSec x) = w
          rw [← hu, map_add, map_smul, screenProj_idem, H.screenProj_radSec, smul_zero, add_zero]
        · change H.radForm x (w + t • H.radSec x) = t
          rw [← hu, map_add, map_smul, H.radForm_screenProj, H.radForm_radSec, zero_add,
            smul_eq_mul, mul_one] }
  let L_S : S →ₗ[ℝ] S := (H.shapeN covAmb x).toLinearMap.restrict (mapsTo_shapeN_screen hSSNM x)
  let L_R : ℝ →ₗ[ℝ] ℝ := (-H.reebA SAmb x) • (1 : ℝ →ₗ[ℝ] ℝ)
  have hconj : e.conj (H.shapeN covAmb x).toLinearMap = L_S.prodMap L_R := by
    refine LinearMap.ext fun ⟨⟨w, u, hu⟩, t⟩ ↦ ?_; change H.screenProj x u = w at hu; ext
    · change H.screenProj x (H.shapeN covAmb x (w + t • H.radSec x)) = H.shapeN covAmb x w
      rw [map_add, map_smul, hSAC.shapeN_radSec hSSNM x, map_add, map_smul, map_smul,
        H.screenProj_radSec, smul_zero, smul_zero, add_zero]
      obtain ⟨v, hv⟩ := mapsTo_shapeN_screen hSSNM x w ⟨u, hu⟩
      change H.screenProj x v = H.shapeN covAmb x w at hv; rw [← hv]; exact screenProj_idem H x v
    · change H.radForm x (H.shapeN covAmb x (w + t • H.radSec x)) = -H.reebA SAmb x * t
      rw [H.radForm_shapeN_of_ssnm hSSNM, map_add, map_smul, ← hu, H.radForm_screenProj,
        H.radForm_radSec, zero_add, smul_eq_mul, mul_one]
  have htr_prod : LinearMap.trace ℝ (S × ℝ) (L_S.prodMap L_R) =
      LinearMap.trace ℝ S L_S + LinearMap.trace ℝ ℝ L_R :=
    DFunLike.congr_fun (LinearMap.trace_prodMap (R := ℝ) (M := S) (N := ℝ)) (L_S, L_R)
  have htr : LinearMap.trace ℝ (TangentSpace I x) (H.shapeN covAmb x).toLinearMap =
      LinearMap.trace ℝ S L_S + (-H.reebA SAmb x) := by
    rw [← LinearMap.trace_conj' _ e, hconj, htr_prod]; simp [L_R]
  have hd_pos : 1 ≤ Module.finrank ℝ E := by
    have hne : Module.finrank ℝ (TangentSpace I x) ≠ 0 := fun h0 ↦
      H.radSec_ne_zero x ((Module.finrank_zero_iff.mp h0).elim _ _)
    rw [finrank_tangentSpace] at hne; omega
  have hp1 := prop41_meanCurvN_one hSSNM hSAC x
  rw [meanCurvN_one, htr] at hp1; rw [Nat.cast_sub hd_pos, Nat.cast_one]; linarith

/-- **Repaired Proposition 4.2 (Eq. `(4.2)`)**: $S_r(x) = \varphi(x)^r S_r^*(x) + J_r^*(x)$. -/
theorem prop42_meanCurvN_eq [T2Space M] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (r : ℕ) :
    meanCurvN H covAmb x r =
      φ x ^ r * meanCurvStar H covAmb x r + sacMeanCurvShift H SAmb covAmb φ x r := by
  rw [sacMeanCurvShift_eq_sub hSSNM hSAC x r]; ring

/-- Closed binomial formula for `sacMeanCurvShift`. -/
theorem prop42_sacMeanCurvShift_eq_sum (x : M) (r : ℕ) :
    sacMeanCurvShift H SAmb covAmb φ x r =
      ∑ j ∈ Finset.range r,
        (-1 : ℝ) ^ (r - j) * (Nat.choose (Module.finrank ℝ E - j) (r - j) : ℝ) *
          H.reebA SAmb x ^ (r - j) * φ x ^ j * meanCurvStar H covAmb x j := by
  rw [sacMeanCurvShift_def, meanCurvShift_eq_sum, finrank_tangentSpace]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [meanCurvStar_def]

/-- Repaired eigenbasis formula (Eq. `(4.3)`) for `sacMeanCurvShift`. -/
theorem prop42_sacMeanCurvShift_eq_eigen_sum {ι : Type*} [Fintype ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (κ : ι → ℝ)
    (hκ : ∀ i, H.shapeEStar covAmb x (b i) = κ i • b i) {r : ℕ} (hr : 1 ≤ r) :
    sacMeanCurvShift H SAmb covAmb φ x r =
      (∑ _I ∈ Finset.powersetCard r (Finset.univ : Finset ι),
          (-1 : ℝ) ^ r * H.reebA SAmb x ^ r) +
      ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset ι),
        ∑ j ∈ Finset.Ico 1 r,
          (-1 : ℝ) ^ (r + j) * (I.val.map κ).esymm j *
            H.reebA SAmb x ^ (r - j) * φ x ^ j :=
  meanCurvShift_eq_eigen_sum b κ hκ (H.reebA SAmb x) (φ x) hr

/-- **Theorem 4.4 (Eq. `(4.5)`)**: $T_r(x) = \varphi(x)^r T_r^*(x) + \mathcal{N}_r^*(x)$. -/
theorem thm44_newtonTransN_eq [T2Space M] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (r : ℕ) :
    newtonTransN H covAmb x r =
      φ x ^ r • newtonTransStar H covAmb x r + sacNewtonTransShift H SAmb covAmb φ x r := by
  rw [sacNewtonTransShift_eq_sub hSSNM hSAC x r]; abel

/-- **Theorem 4.4 binomial expansion (Eq. `(4.6)`)** (`1 ≤ r`). -/
theorem thm44_sacNewtonTransShift_eq_expansion (x : M) {r : ℕ} (hr : 1 ≤ r) :
    (sacNewtonTransShift H SAmb covAmb φ x r).toLinearMap =
      (∑ α ∈ Finset.Icc 1 r, (-1 : ℝ) ^ α •
        (sacMeanCurvShift H SAmb covAmb φ x α •
            (φ x • (H.shapeEStar covAmb x).toLinearMap -
              H.reebA SAmb x • (1 : TangentSpace I x →ₗ[ℝ] TangentSpace I x)) ^ (r - α) +
          (φ x ^ α * meanCurvStar H covAmb x α) •
            ∑ k ∈ Finset.Icc 1 (r - α),
              ((-1 : ℝ) ^ k * (Nat.choose (r - α) k : ℝ)) •
                (((φ x • (H.shapeEStar covAmb x).toLinearMap) ^ (r - α - k)) ∘ₗ
                  ((H.reebA SAmb x • (1 : TangentSpace I x →ₗ[ℝ] TangentSpace I x)) ^ k)))) +
      ∑ j ∈ Finset.Icc 1 r,
        ((-1 : ℝ) ^ j * (Nat.choose r j : ℝ)) •
          (((φ x • (H.shapeEStar covAmb x).toLinearMap) ^ (r - j)) ∘ₗ
            ((H.reebA SAmb x • (1 : TangentSpace I x →ₗ[ℝ] TangentSpace I x)) ^ j)) := by
  simp_rw [sacNewtonTransShift_toLinearMap, sacMeanCurvShift_def, meanCurvStar_def]
  exact newtonTransShift_eq_expansion (H.shapeEStar covAmb x).toLinearMap (H.reebA SAmb x) (φ x) hr

/-- **Proposition 4.5(a) (Eq. `(4.8)`)** on a SAC submanifold. -/
theorem prop45_trace_newtonTransN [T2Space M] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (r : ℕ) :
    LinearMap.trace ℝ (TangentSpace I x) (newtonTransN H covAmb x r).toLinearMap =
      φ x ^ r * LinearMap.trace ℝ (TangentSpace I x) (newtonTransStar H covAmb x r).toLinearMap +
        (-1 : ℝ) ^ r * ((Module.finrank ℝ E : ℝ) - r) * sacMeanCurvShift H SAmb covAmb φ x r := by
  rw [newtonTransN_toLinearMap, newtonTransStar_toLinearMap, sacMeanCurvShift_def,
    hSAC.shapeN_toLinearMap_eq hSSNM x, trace_newtonTrans_affine, finrank_tangentSpace]

/-- **Proposition 4.5(b) (Eq. `(4.9)`)** on a SAC submanifold. -/
theorem prop45_trace_comp_newtonTransN [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((H.shapeN covAmb x).toLinearMap ∘ₗ (newtonTransN H covAmb x (r - 1)).toLinearMap) =
      φ x ^ r * LinearMap.trace ℝ (TangentSpace I x)
          ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
        (-1 : ℝ) ^ (r - 1) * (r : ℝ) * sacMeanCurvShift H SAmb covAmb φ x r := by
  rw [newtonTransN_toLinearMap, newtonTransStar_toLinearMap, sacMeanCurvShift_def,
    hSAC.shapeN_toLinearMap_eq hSSNM x, trace_comp_newtonTrans_affine _ _ _ hr]

/-- **Repaired Proposition 4.5(c) (Eq. `(4.10)`)** on a SAC submanifold. -/
theorem prop45_trace_sq_comp_newtonTransN [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ (TangentSpace I x)
        (((H.shapeN covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
          (newtonTransN H covAmb x (r - 1)).toLinearMap) =
      φ x ^ (r + 1) * LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
        (-1 : ℝ) ^ r *
          (-(φ x * meanCurvStar H covAmb x 1 * sacMeanCurvShift H SAmb covAmb φ x r) +
            (Module.finrank ℝ E : ℝ) * H.reebA SAmb x * φ x ^ r * meanCurvStar H covAmb x r +
            (Module.finrank ℝ E : ℝ) * H.reebA SAmb x * sacMeanCurvShift H SAmb covAmb φ x r +
            ((r : ℝ) + 1) * sacMeanCurvShift H SAmb covAmb φ x (r + 1)) := by
  rw [newtonTransN_toLinearMap, newtonTransStar_toLinearMap, sacMeanCurvShift_def,
    sacMeanCurvShift_def, meanCurvStar_def, meanCurvStar_def, hSAC.shapeN_toLinearMap_eq hSSNM x,
    trace_sq_comp_newtonTrans_affine _ _ _ hr, finrank_tangentSpace]

/-- **Corollary 4.6 (Eq. `(4.11)`)**. -/
theorem cor46_trace_sacNewtonTransShift (x : M) (r : ℕ) :
    LinearMap.trace ℝ (TangentSpace I x) (sacNewtonTransShift H SAmb covAmb φ x r).toLinearMap =
      (-1 : ℝ) ^ r * ((Module.finrank ℝ E : ℝ) - r) * sacMeanCurvShift H SAmb covAmb φ x r := by
  rw [sacNewtonTransShift_toLinearMap, sacMeanCurvShift_def, trace_newtonTransShift,
    finrank_tangentSpace]

/-- **Theorem 4.7 base case (Eq. `(4.12)`)**:
$\mathcal{N}_1^*(x) = (\dim M - 1)\, a(x)\, \mathbb{I} = n\, a(x)\, \mathbb{I}$. -/
theorem thm47_sacNewtonTransShift_one (x : M) :
    sacNewtonTransShift H SAmb covAmb φ x 1 =
      (((Module.finrank ℝ E : ℝ) - 1) * H.reebA SAmb x) •
        ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v; simp [sacNewtonTransShift_def, newtonTransShift_one, finrank_tangentSpace]

/-- **Theorem 4.7 recurrence (Eq. `(4.12)`)**. -/
theorem thm47_sacNewtonTransShift_succ (x : M) (r : ℕ) :
    sacNewtonTransShift H SAmb covAmb φ x (r + 1) =
      ((-1 : ℝ) ^ (r + 1) * sacMeanCurvShift H SAmb covAmb φ x (r + 1)) •
          ContinuousLinearMap.id ℝ (TangentSpace I x) -
        (H.reebA SAmb x * φ x ^ r) • newtonTransStar H covAmb x r -
        H.reebA SAmb x • sacNewtonTransShift H SAmb covAmb φ x r +
        φ x • (H.shapeEStar covAmb x).comp (sacNewtonTransShift H SAmb covAmb φ x r) := by
  ext v
  simpa [sacNewtonTransShift_def, sacMeanCurvShift_def, newtonTransStar_def] using
    congrArg (fun L : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ L v)
      (newtonTransShift_succ (H.shapeEStar covAmb x).toLinearMap (H.reebA SAmb x) (φ x) r)

/-- **Corollary 4.8(a)** on a SAC half-lightlike submanifold. -/
theorem cor48_trace_comp_sacNewtonTransShift
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
          (sacNewtonTransShift H SAmb covAmb φ x (r - 1)).toLinearMap) =
      (-1 : ℝ) ^ (r - 1) * (φ x)⁻¹ *
        ((r : ℝ) * sacMeanCurvShift H SAmb covAmb φ x r +
          H.reebA SAmb x * ((Module.finrank ℝ E : ℝ) + 1 - r) *
            (φ x ^ (r - 1) * meanCurvStar H covAmb x (r - 1) +
              sacMeanCurvShift H SAmb covAmb φ x (r - 1))) := by
  rw [sacNewtonTransShift_toLinearMap, sacMeanCurvShift_def, sacMeanCurvShift_def,
    meanCurvStar_def, trace_comp_newtonTransShift _ _ (hSAC.phi_ne_zero x) hr,
    finrank_tangentSpace]

/-- **Repaired Corollary 4.8(b)** on a SAC half-lightlike submanifold. -/
theorem cor48_trace_sq_comp_sacNewtonTransShift
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) {r : ℕ} (hr : 2 ≤ r) :
    LinearMap.trace ℝ (TangentSpace I x)
        (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
          (sacNewtonTransShift H SAmb covAmb φ x (r - 1)).toLinearMap) =
      (φ x)⁻¹ * LinearMap.trace ℝ (TangentSpace I x)
          ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
            (sacNewtonTransShift H SAmb covAmb φ x r).toLinearMap) +
        H.reebA SAmb x * (φ x)⁻¹ * LinearMap.trace ℝ (TangentSpace I x)
          ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
            (sacNewtonTransShift H SAmb covAmb φ x (r - 1)).toLinearMap) +
        H.reebA SAmb x * φ x ^ (r - 2) * LinearMap.trace ℝ (TangentSpace I x)
          ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
        (φ x)⁻¹ * (-1 : ℝ) ^ (r - 1) * sacMeanCurvShift H SAmb covAmb φ x r *
          meanCurvStar H covAmb x 1 := by
  rw [sacNewtonTransShift_toLinearMap, sacNewtonTransShift_toLinearMap,
    newtonTransStar_toLinearMap, sacMeanCurvShift_def, meanCurvStar_def,
    trace_sq_comp_newtonTransShift _ _ (hSAC.phi_ne_zero x) hr]

/-- Specialization when $\xi \in \Gamma(S(TM))$ (`a = 0`): $S_1(x) = \varphi(x) S_1^*(x)$. -/
theorem meanCurvN_one_of_reeb_in_screen [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hScr : ∀ y : M, H.screenProj y (H.ambientTanProj y (SAmb.ξ (H.imm y))) =
      H.ambientTanProj y (SAmb.ξ (H.imm y))) (x : M) :
    meanCurvN H covAmb x 1 = φ x * meanCurvStar H covAmb x 1 := by
  rw [prop41_meanCurvN_one hSSNM hSAC x,
    (isReebInScreen_iff_reebA_eq_zero hSAC.reebTangent).mp hScr x, mul_zero, sub_zero]

/-- Specialization when $\xi \in \Gamma(S(TM))$ (`a = 0`): $S_r(x) = \varphi(x)^r S_r^*(x)$. -/
theorem meanCurvN_eq_of_reeb_in_screen [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hScr : ∀ y : M, H.screenProj y (H.ambientTanProj y (SAmb.ξ (H.imm y))) =
      H.ambientTanProj y (SAmb.ξ (H.imm y))) (x : M) (r : ℕ) :
    meanCurvN H covAmb x r = φ x ^ r * meanCurvStar H covAmb x r := by
  rw [prop42_meanCurvN_eq hSSNM hSAC x r, sacMeanCurvShift_of_reebA_eq_zero _ _ _ _
    ((isReebInScreen_iff_reebA_eq_zero hSAC.reebTangent).mp hScr x), add_zero]

/-- Specialization when $\xi \in \Gamma(S(TM))$ (`a = 0`): $T_r(x) = \varphi(x)^r T_r^*(x)$. -/
theorem newtonTransN_eq_of_reeb_in_screen [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hScr : ∀ y : M, H.screenProj y (H.ambientTanProj y (SAmb.ξ (H.imm y))) =
      H.ambientTanProj y (SAmb.ξ (H.imm y))) (x : M) (r : ℕ) :
    newtonTransN H covAmb x r = φ x ^ r • newtonTransStar H covAmb x r := by
  rw [thm44_newtonTransN_eq hSSNM hSAC x r, sacNewtonTransShift_of_reebA_eq_zero _ _ _ _
    ((isReebInScreen_iff_reebA_eq_zero hSAC.reebTangent).mp hScr x), add_zero]

end UnderSAC

end HalfLightlikeSAC

section TiltedConeCounterexamples

private def pr3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
private def cylVec (p q d s : ℝ) : Fin 5 → ℝ :=
  ![p * Real.cos s - q * Real.sin s, p * Real.sin s + q * Real.cos s, p, 0, d]
private def cylVecTS (y : Fin 5 → ℝ) (p q d s : ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y :=
  cylVec p q d s
private def toTS3' (x : Fin 3 → ℝ) (v : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := v
private def toTS5' (x : Fin 5 → ℝ) (v : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x := v
private def tiltedNullVec (a : ℝ) (x : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![-(1 / 2) * (1 + a ^ 2) * Real.cos (x 1), -(1 / 2) * (1 + a ^ 2) * Real.sin (x 1),
    1 / 2 * (1 - a ^ 2), 0, a]
private def tiltedNullVecTS (a : ℝ) (y : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := tiltedNullVec a x
private def tiltedConeImmFun (x : Fin 3 → ℝ) : Fin 5 → ℝ :=
  cylVec (Real.exp (x 0)) 0 (x 2) (x 1)

private lemma lightlikeModel5Bilin_cylVec (p₁ q₁ d₁ p₂ q₂ d₂ s : ℝ) :
    LinearMap.BilinForm.lightlikeModel5Bilin (cylVec p₁ q₁ d₁ s) (cylVec p₂ q₂ d₂ s) =
      -(q₁ * q₂) + d₁ * d₂ := by
  simp only [LinearMap.BilinForm.lightlikeModel5Bilin_apply, cylVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-p₁ * p₂ - q₁ * q₂) * Real.cos_sq_add_sin_sq s

private lemma lightlikeModel5Bilin_tiltedNullVec (a : ℝ) (x : Fin 3 → ℝ) (p q d : ℝ) :
    LinearMap.BilinForm.lightlikeModel5Bilin (tiltedNullVec a x) (cylVec p q d (x 1)) =
      p + a * d := by
  simp only [LinearMap.BilinForm.lightlikeModel5Bilin_apply, tiltedNullVec, cylVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (1 / 2 * (1 + a ^ 2) * p) * Real.cos_sq_add_sin_sq (x 1)

private lemma fderiv_pi_apply {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)} {x u : Fin n → ℝ}
    {g : Fin m → (Fin n → ℝ) →L[ℝ] ℝ} (hg : ∀ i, HasFDerivAt (fun y ↦ f y i) (g i) x)
    (i : Fin m) : fderiv ℝ f x u i = g i u := by rw [(hasFDerivAt_pi.mpr hg).fderiv]; rfl

private lemma tiltedConeImmFun_fderiv (x u : Fin 3 → ℝ) :
    fderiv ℝ tiltedConeImmFun x u =
      cylVec (u 0 * Real.exp (x 0)) (u 1 * Real.exp (x 0)) (u 2) (x 1) := by
  have he0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 0)) (Real.exp (x 0) • pr3 0) x :=
    ((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (pr3 0).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcos : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 1)) ((-Real.sin (x 1)) • pr3 1) x :=
    ((Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (pr3 1).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsin : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 1)) (Real.cos (x 1) • pr3 1) x :=
    ((Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (pr3 1).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  let g : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![Real.cos (x 1) • (Real.exp (x 0) • pr3 0) + Real.exp (x 0) • ((-Real.sin (x 1)) • pr3 1),
      Real.sin (x 1) • (Real.exp (x 0) • pr3 0) + Real.exp (x 0) • (Real.cos (x 1) • pr3 1),
      Real.exp (x 0) • pr3 0, 0, pr3 2]
  ext i
  refine (fderiv_pi_apply (f := tiltedConeImmFun) (x := x) (u := u) (g := g)
    (fun j ↦ ?_) i).trans (by fin_cases i <;> simp [g, cylVec, pr3] <;> ring)
  fin_cases j
  · refine ((he0.mul hcos).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [tiltedConeImmFun, cylVec])).congr_fderiv (by ext v; simp [g, pr3]; ring)
  · refine ((he0.mul hsin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [tiltedConeImmFun, cylVec])).congr_fderiv (by ext v; simp [g, pr3]; ring)
  · simpa [tiltedConeImmFun, cylVec, g] using he0
  · simpa [tiltedConeImmFun, cylVec, g] using hasFDerivAt_const (0 : ℝ) x
  · exact (pr3 2).hasFDerivAt

/-- Smooth lightlike cone immersion `(t, s, z) ↦ (e^t cos s, e^t sin s, e^t, 0, z)` into
`Fin 5 → ℝ`. -/
def tiltedCone5Imm : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 5 → ℝ), Fin 5 → ℝ⟯ :=
  ⟨tiltedConeImmFun, by
    rw [contMDiff_iff_contDiff, show tiltedConeImmFun = fun x : Fin 3 → ℝ ↦
        ![Real.exp (x 0) * Real.cos (x 1), Real.exp (x 0) * Real.sin (x 1),
          Real.exp (x 0), 0, x 2] from
      funext fun x ↦ by ext i; fin_cases i <;> simp [tiltedConeImmFun, cylVec]]
    refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (Real.contDiff_cos.comp (pr3 1).contDiff)
    · exact (Real.contDiff_exp.comp (pr3 0).contDiff).mul (Real.contDiff_sin.comp (pr3 1).contDiff)
    · exact Real.contDiff_exp.comp (pr3 0).contDiff
    · exact contDiff_const
    · exact (pr3 2).contDiff⟩

private lemma tiltedCone5Imm_mfderiv (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) tiltedCone5Imm x u =
      cylVecTS (tiltedCone5Imm x) ((u : Fin 3 → ℝ) 0 * Real.exp (x 0))
        ((u : Fin 3 → ℝ) 1 * Real.exp (x 0)) ((u : Fin 3 → ℝ) 2) (x 1) := by
  rw [mfderiv_eq_fderiv]; exact tiltedConeImmFun_fderiv x u

private lemma tiltedCone5Imm_isImmersion :
    IsImmersion 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞ tiltedCone5Imm := by
  refine tiltedCone5Imm.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ ?_
  let u' : Fin 3 → ℝ := u; let v' : Fin 3 → ℝ := v
  have hmf : cylVec (u' 0 * Real.exp (x 0)) (u' 1 * Real.exp (x 0)) (u' 2) (x 1) =
      cylVec (v' 0 * Real.exp (x 0)) (v' 1 * Real.exp (x 0)) (v' 2) (x 1) := by
    have h := huv; rw [tiltedCone5Imm_mfderiv x u, tiltedCone5Imm_mfderiv x v] at h; exact h
  have he := Real.exp_ne_zero (x 0)
  have h0 := congrFun hmf 0; have h1 := congrFun hmf 1
  have h2 := congrFun hmf 2; have h4 := congrFun hmf 4
  simp only [cylVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h4
  have hu0 : u' 0 = v' 0 := mul_right_cancel₀ he h2; rw [hu0] at h0 h1
  have hu1 : u' 1 = v' 1 := mul_right_cancel₀ he <| by
    linear_combination Real.cos (x 1) * h1 - Real.sin (x 1) * h0 -
      (u' 1 - v' 1) * Real.exp (x 0) * Real.cos_sq_add_sin_sq (x 1)
  change u' = v'; refine funext fun i ↦ ?_; fin_cases i <;> assumption

private lemma contMDiff_pullback5' {s : (Fin 3 → ℝ) → (Fin 5 → ℝ)} (hs : ContDiff ℝ ∞ s) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 5 → ℝ)) ∞
      (fun x : Fin 3 → ℝ ↦ TotalSpace.mk' (Fin 5 → ℝ)
        (E := (tiltedCone5Imm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) *ᵖ
          (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : (Fin 5 → ℝ) → Type _)) x (s x)) := by
  have hs_tb : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞
      (fun x : Fin 3 → ℝ ↦ TotalSpace.mk' (Fin 5 → ℝ)
        (E := TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) (tiltedCone5Imm x) (s x)) := fun p ↦ by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨tiltedCone5Imm.contMDiff p, ?_⟩
    rw [show (fun q : Fin 3 → ℝ ↦ (trivializationAt (Fin 5 → ℝ) (TangentSpace 𝓘(ℝ, Fin 5 → ℝ))
        (tiltedCone5Imm p) (TotalSpace.mk' (Fin 5 → ℝ) (E := TangentSpace 𝓘(ℝ, Fin 5 → ℝ))
          (tiltedCone5Imm q) (s q))).2) = s from
      funext fun q ↦ by rw [TangentBundle.trivializationAt_apply]; simp]
    exact hs.contMDiff p
  exact (Bundle.Pullback.contMDiff_iff tiltedCone5Imm tiltedCone5Imm.contMDiff).mpr
    ⟨contMDiff_id, hs_tb⟩

private lemma flatCosymplecticModel5_η_apply' (y : Fin 5 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) :
    flatCosymplecticModel5.η y v = (v : Fin 5 → ℝ) (Fin.last 4) :=
  flatCosymplecticModel5_def ▸ flatAlmostContact_η_apply (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y v
private lemma flatCosymplecticModel5_ξ' (y : Fin 5 → ℝ) :
    flatCosymplecticModel5.ξ y = (Pi.single (Fin.last 4) (1 : ℝ) : Fin 5 → ℝ) :=
  flatCosymplecticModel5_def ▸ flatAlmostContact_ξ (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y
private lemma ssnm_flatCosymplecticModel5_apply'
    (Y : Π x : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) (x : Fin 5 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) Y x u =
      toTS5' x (fderiv ℝ Y x u) + (Y x : Fin 5 → ℝ) (Fin.last 4) • u := by
  rw [IndefiniteAlmostContactMetric.semiSymmetricNonMetricConn_apply,
    flatCosymplecticModel5_η_apply', flatCosymplecticLC5_def, flatAlmostContactLC_apply]; rfl

/-- **Global 3D → 5D tilted half-lightlike SAC cone family** `tiltedCone5HalfLightlike a` inside
`(Fin 5 → ℝ, flatCosymplecticModel5)`: a genuine screen-almost-homothetic (hence SAC)
half-lightlike submanifold under the SSNM connection with `reebA = a`,
$\varphi_a = -\frac{1}{2}(1 + a^2) \neq 0$, $S_1^*(x) = -e^{-x_0} \neq 0$, and $\tau = 0$. -/
def tiltedCone5HalfLightlike (a : ℝ) :
    HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
      𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) flatCosymplecticMetric5 :=
  HalfLightlikeSubmanifold.ofNullTransSec flatCosymplecticMetric5 tiltedCone5Imm
    tiltedCone5Imm_isImmersion (fun x ↦ ![Real.exp (-x 0), 0, 0])
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> try exact contDiff_const
      exact Real.contDiff_exp.comp (pr3 0).contDiff.neg))
    (fun _ ↦ ![0, 0, 0, 1, 0]) (contMDiff_pullback5' contDiff_const)
    (fun x ↦ tiltedNullVec a x) (contMDiff_pullback5' (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> try exact contDiff_const
      · exact contDiff_const.mul (Real.contDiff_cos.comp (pr3 1).contDiff)
      · exact contDiff_const.mul (Real.contDiff_sin.comp (pr3 1).contDiff)))
    1 (by norm_num) (by simp)
    (fun x u ↦ by
      change flatCosymplecticMetric5 _ (mfderiv _ _ tiltedCone5Imm x (toTS3' x ![Real.exp (-x 0),
        0, 0])) (mfderiv _ _ tiltedCone5Imm x u) = 0
      rw [flatCosymplecticMetric5_apply, tiltedCone5Imm_mfderiv, tiltedCone5Imm_mfderiv]
      change LinearMap.BilinForm.lightlikeModel5Bilin (cylVec _ _ _ _) (cylVec _ _ _ _) = 0
      rw [lightlikeModel5Bilin_cylVec]; simp [toTS3'])
    (fun x u ↦ by
      change flatCosymplecticMetric5 _ (toTS5' _ ![0, 0, 0, 1, 0])
        (mfderiv _ _ tiltedCone5Imm x u) = 0
      rw [flatCosymplecticMetric5_apply, tiltedCone5Imm_mfderiv]
      simp [LinearMap.BilinForm.lightlikeModel5Bilin_apply, toTS5', cylVecTS, cylVec])
    (fun x ↦ by
      change flatCosymplecticMetric5 _ (toTS5' _ ![0, 0, 0, 1, 0]) (toTS5' _ ![0, 0, 0, 1, 0]) = 1
      rw [flatCosymplecticMetric5_apply]
      simp [LinearMap.BilinForm.lightlikeModel5Bilin_apply, toTS5'])
    (fun x ↦ by
      change flatCosymplecticMetric5 _ (mfderiv _ _ tiltedCone5Imm x (toTS3' x ![Real.exp (-x 0),
        0, 0])) (tiltedNullVecTS a _ x) = 1
      rw [flatCosymplecticMetric5_apply, tiltedCone5Imm_mfderiv]
      change LinearMap.BilinForm.lightlikeModel5Bilin (cylVec _ _ _ _) (tiltedNullVec a x) = 1
      rw [LinearMap.BilinForm.isSymm_lightlikeModel5Bilin.eq, lightlikeModel5Bilin_tiltedNullVec]
      simp [toTS3', ← Real.exp_add])
    (fun x ↦ by
      change flatCosymplecticMetric5 _ (tiltedNullVecTS a _ x) (tiltedNullVecTS a _ x) = 0
      rw [flatCosymplecticMetric5_apply]
      simp only [LinearMap.BilinForm.lightlikeModel5Bilin_apply, tiltedNullVecTS, tiltedNullVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(1 / 4) * (1 + a ^ 2) ^ 2) * Real.cos_sq_add_sin_sq (x 1))
    (fun x ↦ by
      change flatCosymplecticMetric5 _ (tiltedNullVecTS a _ x) (toTS5' _ ![0, 0, 0, 1, 0]) = 0
      rw [flatCosymplecticMetric5_apply]
      simp [LinearMap.BilinForm.lightlikeModel5Bilin_apply, tiltedNullVecTS, toTS5', tiltedNullVec])

@[simp] theorem tiltedCone5HalfLightlike_imm (a : ℝ) :
    (tiltedCone5HalfLightlike a).imm = tiltedCone5Imm :=
  HalfLightlikeSubmanifold.ofNullTransSec_imm ..
@[simp] theorem tiltedCone5HalfLightlike_radSec (a : ℝ) (x : Fin 3 → ℝ) :
    (tiltedCone5HalfLightlike a).radSec x = ![Real.exp (-x 0), 0, 0] :=
  congrFun (HalfLightlikeSubmanifold.ofNullTransSec_radSec ..) x
@[simp] theorem tiltedCone5HalfLightlike_screenTransSec (a : ℝ) (x : Fin 3 → ℝ) :
    (tiltedCone5HalfLightlike a).screenTransSec x = ![0, 0, 0, 1, 0] :=
  congrFun (HalfLightlikeSubmanifold.ofNullTransSec_screenTransSec ..) x
private lemma tiltedCone5HalfLightlike_nullTransSec (a : ℝ) (x : Fin 3 → ℝ) :
    (tiltedCone5HalfLightlike a).nullTransSec x = tiltedNullVec a x :=
  HalfLightlikeSubmanifold.nullTransSec_ofNullTransSec ..

@[simp] theorem tiltedCone5HalfLightlike_reebA (a : ℝ) (x : Fin 3 → ℝ) :
    (tiltedCone5HalfLightlike a).reebA flatCosymplecticModel5 x = a := by
  rw [HalfLightlikeSubmanifold.reebA_apply, show (tiltedCone5HalfLightlike a).nullTransSec x =
      tiltedNullVecTS a _ x from tiltedCone5HalfLightlike_nullTransSec a x,
    flatCosymplecticModel5_η_apply']; rfl

@[simp] theorem tiltedCone5HalfLightlike_reebB (a : ℝ) (x : Fin 3 → ℝ) :
    (tiltedCone5HalfLightlike a).reebB flatCosymplecticModel5 x = 0 := by
  rw [HalfLightlikeSubmanifold.reebB_apply, tiltedCone5HalfLightlike_imm,
    show (tiltedCone5HalfLightlike a).radSec x = toTS3' x ![Real.exp (-x 0), 0, 0] from
      tiltedCone5HalfLightlike_radSec a x,
    tiltedCone5Imm_mfderiv, flatCosymplecticModel5_η_apply']; rfl

@[simp] theorem tiltedCone5HalfLightlike_reebE (a : ℝ) (x : Fin 3 → ℝ) :
    (tiltedCone5HalfLightlike a).reebE flatCosymplecticModel5 x = 0 := by
  rw [HalfLightlikeSubmanifold.reebE_apply, show (tiltedCone5HalfLightlike a).screenTransSec x =
      toTS5' _ ![0, 0, 0, 1, 0] from tiltedCone5HalfLightlike_screenTransSec a x,
    flatCosymplecticModel5_η_apply']; simp [toTS5']

/-- The ambient Reeb vector field $\xi = \partial_z$ is tangent to `tiltedCone5HalfLightlike a`. -/
theorem tiltedCone5HalfLightlike_isReebTangent (a : ℝ) :
    IsReebTangent (tiltedCone5HalfLightlike a) flatCosymplecticModel5 := by
  rw [isReebTangent_def]; intro x; refine ⟨toTS3' x ![0, 0, 1], ?_⟩
  rw [tiltedCone5HalfLightlike_imm, flatCosymplecticModel5_ξ', tiltedCone5Imm_mfderiv]
  refine funext fun i ↦ ?_; fin_cases i <;> simp [toTS3', cylVecTS, cylVec]

@[simp] theorem tiltedCone5HalfLightlike_radForm (a : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (tiltedCone5HalfLightlike a).radForm x u =
      (u : Fin 3 → ℝ) 0 * Real.exp (x 0) + a * (u : Fin 3 → ℝ) 2 := by
  rw [HalfLightlikeSubmanifold.radForm_apply, show (tiltedCone5HalfLightlike a).nullTransSec x =
      tiltedNullVecTS a _ x from tiltedCone5HalfLightlike_nullTransSec a x,
    tiltedCone5HalfLightlike_imm, flatCosymplecticMetric5_apply, tiltedCone5Imm_mfderiv]
  exact lightlikeModel5Bilin_tiltedNullVec a x _ _ _

@[simp] theorem tiltedCone5HalfLightlike_screenProj (a : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (tiltedCone5HalfLightlike a).screenProj x u =
      ![-(a * (u : Fin 3 → ℝ) 2 * Real.exp (-x 0)), (u : Fin 3 → ℝ) 1, (u : Fin 3 → ℝ) 2] := by
  let u' : Fin 3 → ℝ := u
  have h := (tiltedCone5HalfLightlike a).eq_screenProj_add_radForm_smul x u
  rw [tiltedCone5HalfLightlike_radForm, tiltedCone5HalfLightlike_radSec] at h
  change ((tiltedCone5HalfLightlike a).screenProj x u : Fin 3 → ℝ) = _
  rw [show ((tiltedCone5HalfLightlike a).screenProj x u : Fin 3 → ℝ) =
      fun i ↦ u' i - (u' 0 * Real.exp (x 0) + a * u' 2) *
        (![Real.exp (-x 0), 0, 0] : Fin 3 → ℝ) i from eq_sub_of_add_eq h.symm]
  refine funext fun i ↦ ?_; fin_cases i
  · have hex : Real.exp (x 0) * Real.exp (-x 0) = 1 := by rw [← Real.exp_add]; simp
    change u' 0 - (u' 0 * Real.exp (x 0) + a * u' 2) * Real.exp (-x 0) =
      -(a * u' 2 * Real.exp (-x 0)); linear_combination -u' 0 * hex
  · simp [u']
  · simp [u']

private lemma pullback_tiltedCone_ssnm_eq (a c d e : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
    (sec : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) ((tiltedCone5HalfLightlike a).imm y))
    (hsec : ∀ y, (sec y : Fin 5 → ℝ) = ![c * Real.cos (y 1), c * Real.sin (y 1), d, 0, e]) :
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let u' : Fin 3 → ℝ := u
    let u₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
      toTS3' x ![e * u' 0, e * u' 1 + c * Real.exp (-x 0) * u' 1, e * u' 2]
    (tiltedCone5HalfLightlike a).pullbackConn cov sec x u =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) (tiltedCone5HalfLightlike a).imm x u₀ := by
  intro cov u' u₀
  let σ_fn : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun y ↦ ![c * (y 0 / y 2), c * (y 1 / y 2), d, 0, e]
  let σ : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := σ_fn
  let f : (Fin 3 → ℝ) → (Fin 5 → ℝ) := fun y ↦ ![c * Real.cos (y 1), c * Real.sin (y 1), d, 0, e]
  have hcomp : σ_fn ∘ tiltedConeImmFun = f := funext fun y ↦ by
    have he := Real.exp_ne_zero (y 0)
    ext i; fin_cases i <;> simp [σ_fn, f, tiltedConeImmFun, cylVec, he]
  have hq (k : Fin 5) :
      DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y k / y 2) (tiltedConeImmFun x) := by
    have hy2 : tiltedConeImmFun x 2 ≠ 0 := by simp [tiltedConeImmFun, cylVec, Real.exp_ne_zero]
    have hp (j : Fin 5) : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y j) (tiltedConeImmFun x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j).differentiableAt
    exact ((hp k).fun_mul ((differentiableAt_inv hy2).comp (tiltedConeImmFun x) (hp 2))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
  have hfdσ : DifferentiableAt ℝ σ_fn (tiltedConeImmFun x) := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i <;> (first | exact differentiableAt_const _ | exact (hq _).const_mul c)
  have hdiffσ : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% σ)
      ((tiltedCone5HalfLightlike a).imm x) :=
    tiltedCone5HalfLightlike_imm a ▸
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hfdσ
  have hfdImm : DifferentiableAt ℝ tiltedConeImmFun x :=
    (tiltedCone5Imm.contMDiff.mdifferentiable (by simp) x).differentiableAt
  rw [show sec = fun y ↦ σ ((tiltedCone5HalfLightlike a).imm y) from funext fun y ↦ by
      rw [tiltedCone5HalfLightlike_imm]; exact (hsec y).trans (congrFun hcomp y).symm,
    (tiltedCone5HalfLightlike a).pullbackConn_comp_apply cov
      ((tiltedCone5HalfLightlike a).imm.contMDiff.mdifferentiable (by simp) x) hdiffσ u,
    tiltedCone5HalfLightlike_imm, ssnm_flatCosymplecticModel5_apply']
  have hterm1 : fderiv ℝ σ (tiltedCone5Imm x)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) tiltedCone5Imm x u) = fderiv ℝ f x u' := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ σ_fn (tiltedConeImmFun x) (fderiv ℝ tiltedConeImmFun x u') = _
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hfdσ hfdImm, hcomp]
  rw [show (σ (tiltedCone5Imm x) : Fin 5 → ℝ) (Fin.last 4) = e from rfl, hterm1,
    tiltedCone5Imm_mfderiv x u, tiltedCone5Imm_mfderiv x u₀]
  let gF : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![(-(c * Real.sin (x 1))) • pr3 1, (c * Real.cos (x 1)) • pr3 1, 0, 0, 0]
  have hex : Real.exp (-x 0) * Real.exp (x 0) = 1 := by rw [← Real.exp_add]; simp
  refine funext fun i ↦ ?_
  have hfdi := fderiv_pi_apply (f := f) (x := x) (u := u') (g := gF) (fun j ↦ by
    fin_cases j
    · refine (((Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (pr3 1).hasFDerivAt).const_mul c
        ).congr_fderiv ?_; ext v; simp [gF, pr3]; ring
    · refine (((Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (pr3 1).hasFDerivAt).const_mul c
        ).congr_fderiv ?_; ext v; simp [gF, pr3]; ring
    · exact hasFDerivAt_const d x
    · exact hasFDerivAt_const (0 : ℝ) x
    · exact hasFDerivAt_const e x) i
  change fderiv ℝ f x u' i + e * cylVec _ _ _ _ i = cylVec _ _ _ _ i
  rw [hfdi]; fin_cases i
  · simp [gF, cylVec, u₀, toTS3', pr3]; linear_combination (c * u' 1 * Real.sin (x 1)) * hex
  · simp [gF, cylVec, u₀, toTS3', pr3]; linear_combination -(c * u' 1 * Real.cos (x 1)) * hex
  · simp [gF, cylVec, u₀, toTS3']; ring
  · simp [gF, cylVec]
  · change (0 : ℝ) + e * u' 2 = e * u' 2; ring

/-- Exact radical shape operator on `tiltedCone5HalfLightlike a` under SSNM:
$A_E^* u = (0, -e^{-x_0} u_1, 0)$. -/
@[simp] theorem tiltedCone5HalfLightlike_shapeEStar_ssnm (a : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (tiltedCone5HalfLightlike a).shapeEStar
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u =
      ![0, -(Real.exp (-x 0) * (u : Fin 3 → ℝ) 1), 0] := by
  let u' : Fin 3 → ℝ := u
  have hpb := pullback_tiltedCone_ssnm_eq a 1 1 0 x u
    (fun y ↦ mfderiv _ _ (tiltedCone5HalfLightlike a).imm y ((tiltedCone5HalfLightlike a).radSec y))
    (fun y ↦ by
      have hex : Real.exp (-y 0) * Real.exp (y 0) = 1 := by rw [← Real.exp_add]; simp
      rw [tiltedCone5HalfLightlike_imm, show (tiltedCone5HalfLightlike a).radSec y =
          toTS3' y ![Real.exp (-y 0), 0, 0] from tiltedCone5HalfLightlike_radSec a y,
        tiltedCone5Imm_mfderiv]
      refine funext fun i ↦ ?_; fin_cases i <;> simp [cylVecTS, cylVec, toTS3', hex])
  rw [HalfLightlikeSubmanifold.shapeEStar_apply, HalfLightlikeSubmanifold.inducedConn_apply, hpb,
    HalfLightlikeSubmanifold.ambientTanProj_mfderiv, tiltedCone5HalfLightlike_screenProj]
  change (-![-(a * (0 * u' 2) * Real.exp (-x 0)), 0 * u' 1 + 1 * Real.exp (-x 0) * u' 1,
    0 * u' 2] : Fin 3 → ℝ) = _
  refine funext fun i ↦ ?_; fin_cases i <;> simp [u']

/-- Exact connection 1-form $\tau = 0$ on `tiltedCone5HalfLightlike a` under SSNM. -/
@[simp] theorem tiltedCone5HalfLightlike_formTau_ssnm (a : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (tiltedCone5HalfLightlike a).formTau
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5) x u = 0 := by
  rw [HalfLightlikeSubmanifold.formTau_apply,
    pullback_tiltedCone_ssnm_eq a (-(1 / 2) * (1 + a ^ 2)) (1 / 2 * (1 - a ^ 2)) a x u
      (tiltedCone5HalfLightlike a).nullTransSec (tiltedCone5HalfLightlike_nullTransSec a),
    HalfLightlikeSubmanifold.apply_mfderiv_radSec]

/-- Exact transversal shape operator $A_N$ on `tiltedCone5HalfLightlike a` under SSNM:
$A_N u = -\frac{1}{2}(1 + a^2)\, A_E^* u - a\, u$. -/
theorem tiltedCone5HalfLightlike_shapeN_ssnm (a : ℝ) (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    (tiltedCone5HalfLightlike a).shapeN cov x u =
      (-(1 / 2 * (1 + a ^ 2))) • (tiltedCone5HalfLightlike a).shapeEStar cov x u - a • u := by
  intro cov; let u' : Fin 3 → ℝ := u
  rw [HalfLightlikeSubmanifold.shapeN_apply,
    pullback_tiltedCone_ssnm_eq a (-(1 / 2) * (1 + a ^ 2)) (1 / 2 * (1 - a ^ 2)) a x u
      (tiltedCone5HalfLightlike a).nullTransSec (tiltedCone5HalfLightlike_nullTransSec a),
    HalfLightlikeSubmanifold.ambientTanProj_mfderiv, tiltedCone5HalfLightlike_shapeEStar_ssnm]
  refine funext fun i ↦ ?_
  change (-(![a * u' 0, a * u' 1 + -(1 / 2) * (1 + a ^ 2) * Real.exp (-x 0) * u' 1,
      a * u' 2] : Fin 3 → ℝ)) i =
    (-(1 / 2 * (1 + a ^ 2))) * (![0, -(Real.exp (-x 0) * u' 1), 0] : Fin 3 → ℝ) i - a * u' i
  fin_cases i <;> simp [sub_eq_add_neg, mul_assoc]

/-- **Genuine SAC witness (`IsScreenAlmostConformal`)**: `tiltedCone5HalfLightlike a` is a SAC
(indeed screen almost homothetic) half-lightlike submanifold of `flatCosymplecticModel5` under its
SSNM connection, with constant $\varphi_a = -\frac{1}{2}(1 + a^2) \neq 0$ and `reebA = a`. -/
theorem tiltedCone5HalfLightlike_isSAC (a : ℝ) :
    IsScreenAlmostConformal (tiltedCone5HalfLightlike a) flatCosymplecticModel5
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
      (fun _ ↦ -(1 / 2 * (1 + a ^ 2))) := by
  have hSSNM := flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_flatCosymplecticLC5
  have hTan := tiltedCone5HalfLightlike_isReebTangent a
  refine ⟨hTan, contMDiff_const, fun _ ↦ by nlinarith [sq_nonneg a], ?_⟩
  rw [secondFFC_eq_iff_sub_reebA_of_ssnm _ _ hSSNM hTan]
  intro x u; rw [tiltedCone5HalfLightlike_reebA]; exact tiltedCone5HalfLightlike_shapeN_ssnm a x u

/-- `tiltedCone5HalfLightlike a` is screen almost homothetic with
$\varphi_a = -\frac{1}{2}(1 + a^2)$. -/
theorem tiltedCone5HalfLightlike_isScreenAlmostHomothetic (a : ℝ) :
    IsScreenAlmostHomothetic (tiltedCone5HalfLightlike a) flatCosymplecticModel5
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
      (-(1 / 2 * (1 + a ^ 2))) := ⟨tiltedCone5HalfLightlike_isSAC a⟩

private lemma esymm_zero_cons (s : Multiset ℝ) (k : ℕ) : (0 ::ₘ s).esymm k = s.esymm k := by
  cases k <;> simp [Multiset.esymm_cons]

/-- Exact higher-order mean curvatures $S_1^*(0) = -1$ and $S_2^*(0) = S_3^*(0) = 0$ on
`tiltedCone5HalfLightlike a` at `x = 0`. -/
theorem tiltedCone5HalfLightlike_meanCurvStar_zero (a : ℝ) :
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    meanCurvStar (tiltedCone5HalfLightlike a) cov (0 : Fin 3 → ℝ) 1 = -1 ∧
    meanCurvStar (tiltedCone5HalfLightlike a) cov (0 : Fin 3 → ℝ) 2 = 0 ∧
    meanCurvStar (tiltedCone5HalfLightlike a) cov (0 : Fin 3 → ℝ) 3 = 0 := by
  intro cov; let b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ)) :=
    Pi.basisFun ℝ (Fin 3); let κ : Fin 3 → ℝ := ![0, -1, 0]
  have hκ : ∀ i : Fin 3, (tiltedCone5HalfLightlike a).shapeEStar cov (0 : Fin 3 → ℝ) (b i) =
      κ i • b i := fun i ↦ by
    rw [tiltedCone5HalfLightlike_shapeEStar_ssnm]; refine funext fun j ↦ ?_
    change (![0, -(Real.exp (-((0 : Fin 3 → ℝ) 0)) * (b i : Fin 3 → ℝ) 1),
      0] : Fin 3 → ℝ) j = κ i * (b i : Fin 3 → ℝ) j
    rw [show (b i : Fin 3 → ℝ) = Pi.single i (1 : ℝ) from Pi.basisFun_apply ℝ (Fin 3) i]
    fin_cases i <;> fin_cases j <;> simp [κ]
  have hS (r : ℕ) : meanCurvStar (tiltedCone5HalfLightlike a) cov (0 : Fin 3 → ℝ) r =
      (Finset.univ.val.map κ).esymm r := by
    rw [meanCurvStar_def]; exact higherMeanCurv_eq_esymm_of_basis b κ hκ r
  have hval : (Finset.univ : Finset (Fin 3)).val.map κ = 0 ::ₘ 0 ::ₘ ((-1 : ℝ) ::ₘ 0) := by
    rw [show (Finset.univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 by decide]
    simp only [Multiset.map_cons, Multiset.map_zero, κ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact Multiset.cons_swap (-1 : ℝ) 0 0 ▸ rfl
  have hp0 (k : ℕ) : Multiset.powersetCard (k + 1) (0 : Multiset ℝ) = 0 :=
    Multiset.card_eq_zero.mp (by simp)
  exact ⟨by rw [hS 1, hval, esymm_zero_cons, esymm_zero_cons]; simp [Multiset.esymm_one],
    by rw [hS 2, hval, esymm_zero_cons, esymm_zero_cons, Multiset.esymm_cons]
       simp [Multiset.esymm, hp0 0, hp0 1],
    by rw [hS 3, hval, esymm_zero_cons, esymm_zero_cons, Multiset.esymm_cons]
       simp [Multiset.esymm, hp0 1, hp0 2]⟩

private lemma tiltedCone1_shifts :
    let H := tiltedCone5HalfLightlike 1
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let φ : (Fin 3 → ℝ) → ℝ := fun _ ↦ -(1 / 2 * (1 + (1 : ℝ) ^ 2))
    sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 1 = -3 ∧
    sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 2 = 1 := by
  intro H cov φ
  refine ⟨?_, ?_⟩
  · rw [sacMeanCurvShift_one, Module.finrank_fin_fun ℝ, tiltedCone5HalfLightlike_reebA]; norm_num
  · rw [prop42_sacMeanCurvShift_eq_sum, Module.finrank_fin_fun ℝ, tiltedCone5HalfLightlike_reebA]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [meanCurvStar_zero, (tiltedCone5HalfLightlike_meanCurvStar_zero 1).1]
    dsimp only [φ]; norm_num

/-- **Counterexample 1 — Refutation of literal Proposition 4.1 (Eq. `(4.1)`)**: on
`tiltedCone5HalfLightlike 1` inside `flatCosymplecticModel5` under its SSNM connection (`dim M = 3`,
`n = 2`, `φ = -1`, `a = 1`, `S_1^* = -1`), $S_1(0) = -2 \neq -1 = \varphi S_1^* - n a$. -/
theorem prop41_literal_disproof :
    let H := tiltedCone5HalfLightlike 1
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let φ : (Fin 3 → ℝ) → ℝ := fun _ ↦ -(1 / 2 * (1 + (1 : ℝ) ^ 2))
    let n : ℕ := Module.finrank ℝ (Fin 3 → ℝ) - 1
    IsScreenAlmostConformal H flatCosymplecticModel5 cov φ ∧ meanCurvN H cov 0 1 = -2 ∧
    φ 0 * meanCurvStar H cov 0 1 - (n : ℝ) * H.reebA flatCosymplecticModel5 0 = -1 ∧
    meanCurvN H cov 0 1 ≠
      φ 0 * meanCurvStar H cov 0 1 - (n : ℝ) * H.reebA flatCosymplecticModel5 0 := by
  intro H cov φ n
  have hSSNM := flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_flatCosymplecticLC5
  have hSAC := tiltedCone5HalfLightlike_isSAC 1
  have hp1 := prop41_meanCurvN_one hSSNM hSAC 0
  rw [tiltedCone5HalfLightlike_reebA, (tiltedCone5HalfLightlike_meanCurvStar_zero 1).1,
    Module.finrank_fin_fun ℝ] at hp1
  have hv1 : meanCurvN H cov 0 1 = -2 := by linarith
  have hv2 : φ 0 * meanCurvStar H cov 0 1 - (n : ℝ) * H.reebA flatCosymplecticModel5 0 = -1 := by
    rw [(tiltedCone5HalfLightlike_meanCurvStar_zero 1).1, tiltedCone5HalfLightlike_reebA]
    dsimp only [φ, n]; rw [Module.finrank_fin_fun ℝ]; norm_num
  exact ⟨hSAC, hv1, hv2, by rw [hv1, hv2]; norm_num⟩

/-- **Counterexample 2 — Refutation of literal Proposition 4.2 (Eq. `(4.3)`)**: omitting `i_1 = 0`
from the first sum produces $-2 \neq -3 = J_1^*(0)$ at $r = 1$ and $-1 \neq 1 = J_2^*(0)$ at
$r = 2$ on `tiltedCone5HalfLightlike 1`. -/
theorem prop42_literal_disproof :
    let H := tiltedCone5HalfLightlike 1
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let φ : (Fin 3 → ℝ) → ℝ := fun _ ↦ -(1 / 2 * (1 + (1 : ℝ) ^ 2))
    let κ : Fin 3 → ℝ := ![0, -1, 0]
    let litJ : ℕ → ℝ := fun r ↦
      (∑ _I ∈ Finset.powersetCard r ((Finset.univ : Finset (Fin 3)).erase 0),
          (-1 : ℝ) ^ r * H.reebA flatCosymplecticModel5 0 ^ r) +
      ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin 3)),
        ∑ j ∈ Finset.Ico 1 r,
          (-1 : ℝ) ^ (r + j) * (I.val.map κ).esymm j *
            H.reebA flatCosymplecticModel5 0 ^ (r - j) * φ 0 ^ j
    IsScreenAlmostConformal H flatCosymplecticModel5 cov φ ∧
    sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 1 ≠ litJ 1 ∧
    sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 2 ≠ litJ 2 := by
  intro H cov φ κ litJ; obtain ⟨hJ1, hJ2⟩ := tiltedCone1_shifts
  let E0 := (Finset.univ : Finset (Fin 3)).erase 0
  have hlit1 : litJ 1 = -2 := by
    dsimp only [litJ]; rw [tiltedCone5HalfLightlike_reebA, Finset.sum_const,
      show (Finset.powersetCard 1 E0).card = 2 by decide]; simp
  have hlit2 : litJ 2 = -1 := by
    dsimp only [litJ]; rw [tiltedCone5HalfLightlike_reebA, Finset.sum_const,
      show (Finset.powersetCard 2 E0).card = 1 by decide,
      show Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} by
        decide,
      show Finset.Ico 1 2 = {1} by decide]
    simp only [Finset.sum_singleton, Multiset.esymm_one]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hs (a b : Fin 3) (h : a ≠ b) : (({a, b} : Finset (Fin 3)).val.map κ).sum = κ a + κ b := by
      change ∑ i ∈ ({a, b} : Finset (Fin 3)), κ i = _; exact Finset.sum_pair h
    rw [hs 0 1 (by decide), hs 0 2 (by decide), hs 1 2 (by decide)]
    simp only [κ, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; norm_num
  refine ⟨tiltedCone5HalfLightlike_isSAC 1, by rw [hJ1, hlit1]; norm_num, ?_⟩
  rw [hJ2, hlit2]; norm_num

/-- **Counterexample 3 — Refutation of literal Proposition 4.5(c) (Eq. `(4.10)`)**: on
`tiltedCone5HalfLightlike 1` at `x = 0`, $r = 1$, $\mathrm{tr}(A_N^2 T_0(A_N)) = 2 \neq -2$. -/
theorem prop45c_literal_disproof :
    let H := tiltedCone5HalfLightlike 1
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let φ : (Fin 3 → ℝ) → ℝ := fun _ ↦ -(1 / 2 * (1 + (1 : ℝ) ^ 2))
    let n : ℕ := Module.finrank ℝ (Fin 3 → ℝ) - 1
    IsScreenAlmostConformal H flatCosymplecticModel5 cov φ ∧
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
        (((H.shapeN cov 0).toLinearMap ^ (2 : ℕ)) ∘ₗ (newtonTransN H cov 0 0).toLinearMap) ≠
      φ 0 ^ 2 * LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
          (((H.shapeEStar cov 0).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (newtonTransStar H cov 0 0).toLinearMap) +
        (-1 : ℝ) ^ 1 *
          (φ 0 * meanCurvStar H cov 0 1 * sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 1 -
            H.reebA flatCosymplecticModel5 0 * (n : ℝ) * φ 0 ^ 1 * meanCurvStar H cov 0 1 -
            H.reebA flatCosymplecticModel5 0 * (n : ℝ) *
              sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 1 +
            (2 : ℝ) * sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 2) := by
  intro H cov φ n
  have hSSNM := flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_flatCosymplecticLC5
  have hS := tiltedCone5HalfLightlike_meanCurvStar_zero 1; obtain ⟨hJ1, hJ2⟩ := tiltedCone1_shifts
  refine ⟨tiltedCone5HalfLightlike_isSAC 1, ?_⟩
  rw [prop45_trace_sq_comp_newtonTransN hSSNM (tiltedCone5HalfLightlike_isSAC 1) 0 (r := 1) le_rfl,
    trace_sq_comp_newtonTransStar H cov 0 (r := 1) le_rfl, hS.1, hS.2.1, hJ1, hJ2,
    tiltedCone5HalfLightlike_reebA]; dsimp only [φ, n]; rw [Module.finrank_fin_fun ℝ]; norm_num

/-- **Counterexample 4 — Refutation of literal Corollary 4.8(b)**: on `tiltedCone5HalfLightlike 1`
at `x = 0`, $r = 2$, $\mathrm{tr}(A_E^{*2} \mathcal{N}_1^*) = 2 \neq -2$ (`-a φ⁻¹` vs `+a φ⁻¹`). -/
theorem cor48b_literal_disproof :
    let H := tiltedCone5HalfLightlike 1
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let φ : (Fin 3 → ℝ) → ℝ := fun _ ↦ -(1 / 2 * (1 + (1 : ℝ) ^ 2))
    IsScreenAlmostConformal H flatCosymplecticModel5 cov φ ∧
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
        (((H.shapeEStar cov 0).toLinearMap ^ (2 : ℕ)) ∘ₗ
          (sacNewtonTransShift H flatCosymplecticModel5 cov φ 0 1).toLinearMap) ≠
      (φ 0)⁻¹ * LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
          ((H.shapeEStar cov 0).toLinearMap ∘ₗ
            (sacNewtonTransShift H flatCosymplecticModel5 cov φ 0 2).toLinearMap) -
        H.reebA flatCosymplecticModel5 0 * (φ 0)⁻¹ *
          LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
            ((H.shapeEStar cov 0).toLinearMap ∘ₗ
              (sacNewtonTransShift H flatCosymplecticModel5 cov φ 0 1).toLinearMap) +
        H.reebA flatCosymplecticModel5 0 * φ 0 ^ 0 *
          LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
            ((H.shapeEStar cov 0).toLinearMap ∘ₗ (newtonTransStar H cov 0 1).toLinearMap) +
        (φ 0)⁻¹ * (-1 : ℝ) ^ 1 * sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 2 *
          meanCurvStar H cov 0 1 := by
  intro H cov φ; have hSAC := tiltedCone5HalfLightlike_isSAC 1
  have htrN1 : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
      ((H.shapeEStar cov 0).toLinearMap ∘ₗ
        (sacNewtonTransShift H flatCosymplecticModel5 cov φ 0 1).toLinearMap) = -2 := by
    rw [thm47_sacNewtonTransShift_one, Module.finrank_fin_fun ℝ, tiltedCone5HalfLightlike_reebA]
    simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul, map_smul, smul_eq_mul]
    rw [show (H.shapeEStar cov 0).toLinearMap ∘ₗ
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))).toLinearMap =
        (H.shapeEStar cov 0).toLinearMap from LinearMap.ext fun _ ↦ rfl,
      ← higherMeanCurv_one, ← meanCurvStar_def, (tiltedCone5HalfLightlike_meanCurvStar_zero 1).1]
    norm_num
  refine ⟨hSAC, ?_⟩
  rw [cor48_trace_sq_comp_sacNewtonTransShift hSAC 0 (r := 2) le_rfl, htrN1,
    tiltedCone5HalfLightlike_reebA]; intro heq; dsimp only [φ] at heq; linarith

end TiltedConeCounterexamples
end Papers.arxiv_1608_02516
