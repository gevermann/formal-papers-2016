module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/
public import Papers.arxiv_1608_00208.PartitionTheorem
public import Papers.arxiv_1608_00208.ReductionTheorem

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Lawton's Equations, Filter Function, and the `L²(ℝ^d)` Scaling Function

Formalization of Sections 6–7 (and the Appendix proof of Proposition 6.1) of Xingde Dai,
*Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
(`arXiv:1608.00208v1`).

## Main declarations

* `Papers.arxiv_1608_00208.cubeLattice`, `Papers.arxiv_1608_00208.IsSupportedInCube`,
  `Papers.arxiv_1608_00208.IsLawtonSolution`, `Papers.arxiv_1608_00208.IsFiniteLawtonSolution`
* `Papers.arxiv_1608_00208.realToComplexVec`, `Papers.arxiv_1608_00208.filterM0`,
  `Papers.arxiv_1608_00208.norm_filterM0_sq_add_shift_eq_one`,
  `Papers.arxiv_1608_00208.norm_filterM0_le_one`
* `Papers.arxiv_1608_00208.piCube`, `Papers.arxiv_1608_00208.IsTwoPiPeriodic`,
  `Papers.arxiv_1608_00208.setIntegral_vadd_piCube`,
  `Papers.arxiv_1608_00208.exists_partition_matLin_piCube_of_mem_elemGenSet`,
  `Papers.arxiv_1608_00208.setIntegral_matLin_mul_piCube_of_mem_elemGenSet`,
  `Papers.arxiv_1608_00208.setIntegral_matLin_piCube_of_det_natAbs_eq_two`
* `Papers.arxiv_1608_00208.exists_norm_inv_pow_le_of_isExpansive`,
  `Papers.arxiv_1608_00208.scalingGComplex`, `Papers.arxiv_1608_00208.scalingG`,
  `Papers.arxiv_1608_00208.scalingPhi`, `Papers.arxiv_1608_00208.memLp_scalingG`,
  `Papers.arxiv_1608_00208.integral_norm_scalingG_sq_le_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 6 (`\label{eq:lawtoneq}`, `\label{eq:m0}`), Proposition `\label{prop:filter}`
  (`\label{m0eq}`, Appendix proof), and Corollary `\label{less1}`:
  `IsLawtonSolution`, `IsFiniteLawtonSolution`, `filterM0`, `norm_filterM0_sq_add_shift_eq_one`,
  `norm_filterM0_le_one`.
* Section 7 (`\label{ss:phil2}`): `\label{def:g}` / `\label{def:phi}` (`scalingGComplex`,
  `scalingG`, `scalingPhi`), `\label{lem:sesami}` (`setIntegral_vadd_piCube`),
  `\label{lem:A}` (`exists_partition_matLin_piCube_of_mem_elemGenSet`,
  `setIntegral_matLin_mul_piCube_of_mem_elemGenSet`, `setIntegral_matLin_piCube_of_mem_elemGenSet`),
  `\label{lem:C}` (`setIntegral_matLin_piCube_of_det_natAbs_eq_two`), and
  `\label{prop:l2phi}` (`memLp_scalingG`, `integral_norm_scalingG_sq_le_one`).

## Formalization notes

None on the statements formalized here.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

/-! ### 1. Finite Cube Support and Lawton's Equations (Section 6) -/

section LawtonEquations

/-- The finite integer cube `[-N₀, N₀]^d ∩ ℤ^d`. -/
def cubeLattice (d N₀ : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)

theorem cubeLattice_def (d N₀ : ℕ) :
    cubeLattice d N₀ = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) := rfl
@[simp, grind =] theorem mem_cubeLattice_iff {d N₀ : ℕ} {n : Fin d → ℤ} :
    n ∈ cubeLattice d N₀ ↔ ∀ i : Fin d, -(N₀ : ℤ) ≤ n i ∧ n i ≤ (N₀ : ℤ) := by
  simp [cubeLattice_def]
theorem zero_mem_cubeLattice (d N₀ : ℕ) : (0 : Fin d → ℤ) ∈ cubeLattice d N₀ := by
  simp only [mem_cubeLattice_iff, Pi.zero_apply]; exact fun _ ↦ ⟨by omega, by omega⟩
theorem neg_mem_cubeLattice_iff {d N₀ : ℕ} {n : Fin d → ℤ} :
    -n ∈ cubeLattice d N₀ ↔ n ∈ cubeLattice d N₀ := by
  simp only [mem_cubeLattice_iff, Pi.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
theorem cubeLattice_mono {d N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) : cubeLattice d N₀ ⊆ cubeLattice d N₁ :=
  fun _ hn ↦ mem_cubeLattice_iff.mpr fun i ↦ by have := mem_cubeLattice_iff.mp hn i; omega
theorem card_cubeLattice (d N₀ : ℕ) : (cubeLattice d N₀).card = (2 * N₀ + 1) ^ d := by
  rw [cubeLattice_def, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]; congr 1; omega

/-- A filter sequence `h : (Fin d → ℤ) → ℂ` is supported in `[-N₀, N₀]^d`. -/
def IsSupportedInCube {d : ℕ} (N₀ : ℕ) (h : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ n : Fin d → ℤ, n ∉ cubeLattice d N₀ → h n = 0
theorem isSupportedInCube_def {d : ℕ} (N₀ : ℕ) (h : (Fin d → ℤ) → ℂ) :
    IsSupportedInCube N₀ h = (∀ n : Fin d → ℤ, n ∉ cubeLattice d N₀ → h n = 0) := rfl
@[simp, grind =] theorem isSupportedInCube_iff {d N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} :
    IsSupportedInCube N₀ h ↔ ∀ n : Fin d → ℤ, n ∉ cubeLattice d N₀ → h n = 0 := Iff.rfl
theorem IsSupportedInCube.eq_zero_of_notMem {d N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) {n : Fin d → ℤ} (hn : n ∉ cubeLattice d N₀) : h n = 0 := hh n hn
theorem IsSupportedInCube.summable_mul {d N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) (g : (Fin d → ℤ) → ℂ) : Summable fun n ↦ h n * g n :=
  summable_of_ne_finset_zero (s := cubeLattice d N₀) fun n hn ↦ by rw [hh n hn, zero_mul]
theorem IsSupportedInCube.tsum_mul_eq_sum {d N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) (g : (Fin d → ℤ) → ℂ) :
    (∑' n : Fin d → ℤ, h n * g n) = ∑ n ∈ cubeLattice d N₀, h n * g n :=
  tsum_eq_sum fun n hn ↦ by rw [hh n hn, zero_mul]
theorem IsSupportedInCube.summable {d N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) : Summable h := by simpa using hh.summable_mul (fun _ ↦ 1)
theorem IsSupportedInCube.tsum_eq_sum {d N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) : (∑' n : Fin d → ℤ, h n) = ∑ n ∈ cubeLattice d N₀, h n := by
  simpa using hh.tsum_mul_eq_sum (fun _ ↦ 1)

/-- `h : (Fin d → ℤ) → ℂ` satisfies Lawton's equations associated with `A`. -/
def IsLawtonSolution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ) : Prop :=
  (∀ k ∈ Matrix.intLatticeSubgroup A,
    (∑' n : Fin d → ℤ, h n * starRingEnd ℂ (h (n + k))) = if k = 0 then 1 else 0) ∧
  (∑' n : Fin d → ℤ, h n) = (Real.sqrt 2 : ℂ)
theorem isLawtonSolution_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ) :
    IsLawtonSolution A h = ((∀ k ∈ Matrix.intLatticeSubgroup A,
      (∑' n : Fin d → ℤ, h n * starRingEnd ℂ (h (n + k))) = if k = 0 then 1 else 0) ∧
      (∑' n : Fin d → ℤ, h n) = (Real.sqrt 2 : ℂ)) := rfl
@[simp, grind =] theorem isLawtonSolution_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} :
    IsLawtonSolution A h ↔ (∀ k ∈ Matrix.intLatticeSubgroup A,
      (∑' n : Fin d → ℤ, h n * starRingEnd ℂ (h (n + k))) = if k = 0 then 1 else 0) ∧
      (∑' n : Fin d → ℤ, h n) = (Real.sqrt 2 : ℂ) := Iff.rfl

/-- A finite solution to Lawton's equations associated with `A`. -/
def IsFiniteLawtonSolution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ) : Prop :=
  (∃ N₀ : ℕ, IsSupportedInCube N₀ h) ∧ IsLawtonSolution A h
theorem isFiniteLawtonSolution_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (h : (Fin d → ℤ) → ℂ) : IsFiniteLawtonSolution A h =
      ((∃ N₀ : ℕ, IsSupportedInCube N₀ h) ∧ IsLawtonSolution A h) := rfl
@[simp, grind =] theorem isFiniteLawtonSolution_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} : IsFiniteLawtonSolution A h ↔
      (∃ N₀ : ℕ, IsSupportedInCube N₀ h) ∧ IsLawtonSolution A h := Iff.rfl
theorem IsFiniteLawtonSolution.exists_cube {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hh : IsFiniteLawtonSolution A h) :
    ∃ N₀ : ℕ, IsSupportedInCube N₀ h := hh.1
theorem IsFiniteLawtonSolution.orthogonality {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hh : IsFiniteLawtonSolution A h) {k : Fin d → ℤ}
    (hk : k ∈ Matrix.intLatticeSubgroup A) :
    (∑' n : Fin d → ℤ, h n * starRingEnd ℂ (h (n + k))) = if k = 0 then 1 else 0 := hh.2.1 k hk
theorem IsFiniteLawtonSolution.sum_eq_sqrt_two {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hh : IsFiniteLawtonSolution A h) :
    (∑' n : Fin d → ℤ, h n) = (Real.sqrt 2 : ℂ) := hh.2.2

theorem IsFiniteLawtonSolution.sum_norm_sq_eq_one {d N₀ : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hh : IsFiniteLawtonSolution A h) (hcube : IsSupportedInCube N₀ h) :
    ∑ n ∈ cubeLattice d N₀, ‖h n‖ ^ 2 = 1 := by
  have h0 := hh.orthogonality (Matrix.intLatticeSubgroup A).zero_mem
  simp only [add_zero, ↓reduceIte, hcube.tsum_mul_eq_sum] at h0
  have hre := congrArg Complex.re h0
  rw [show (∑ n ∈ cubeLattice d N₀, h n * starRingEnd ℂ (h n)).re =
      ∑ n ∈ cubeLattice d N₀, ‖h n‖ ^ 2 by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re], Complex.one_re] at hre
  exact hre

theorem IsFiniteLawtonSolution.norm_le_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hh : IsFiniteLawtonSolution A h) (n : Fin d → ℤ) : ‖h n‖ ≤ 1 := by
  obtain ⟨N₀, hcube⟩ := hh.exists_cube
  by_cases hn : n ∈ cubeLattice d N₀
  · have hle := Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖h m‖) hn
    rw [hh.sum_norm_sq_eq_one hcube] at hle
    exact (sq_le_one_iff_abs_le_one ‖h n‖).mp (by simpa using hle) |>.trans' (le_abs_self _)
  · rw [hcube.eq_zero_of_notMem hn, norm_zero]; exact zero_le_one

end LawtonEquations

/-! ### 2. Complex Embedding, Filter Function `m₀`, and Proposition 6.1 -/

section FilterFunction
variable {d : ℕ}
/-- Canonical embedding `EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)`. -/
def realToComplexVec (t : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ := fun i ↦ (t i : ℂ)
theorem realToComplexVec_def (t : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec t = fun i ↦ (t i : ℂ) := rfl
@[simp, grind =] theorem realToComplexVec_apply (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    realToComplexVec t i = (t i : ℂ) := rfl
@[simp] theorem realToComplexVec_zero :
    realToComplexVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp
@[simp] theorem realToComplexVec_add (x y : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (x + y) = realToComplexVec x + realToComplexVec y := by ext i; simp
@[simp] theorem realToComplexVec_neg (x : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (-x) = -realToComplexVec x := by ext i; simp
@[simp] theorem realToComplexVec_sub (x y : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (x - y) = realToComplexVec x - realToComplexVec y := by ext i; simp
theorem realToComplexVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (c • x) = (c : ℂ) • realToComplexVec x := by ext i; simp
@[fun_prop] theorem continuous_realToComplexVec : Continuous (realToComplexVec (d := d)) :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)
theorem norm_realToComplexVec_le (t : EuclideanSpace ℝ (Fin d)) : ‖realToComplexVec t‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr fun i ↦ by
    simpa only [realToComplexVec_apply, Complex.norm_real] using PiLp.norm_apply_le t i
theorem sum_intCast_mul_realToComplexVec (n : Fin d → ℤ) (t : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, (n i : ℂ) * realToComplexVec t i) = (⟪intVec n, t⟫_ℝ : ℂ) := by
  rw [inner_intVec]; push_cast; rfl
theorem matLin_realToComplexVec (M : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (matLin M t) = M.map (algebraMap ℝ ℂ) *ᵥ realToComplexVec t := by
  ext i
  rw [realToComplexVec_apply, matLin_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  push_cast; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- The filter trigonometric polynomial `m₀(z) = (1 / √2) * ∑' n, h_n exp(-i ∑_j n_j z_j)`. -/
def filterM0 (h : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ *
    ∑' n : Fin d → ℤ, h n * Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * z i)
theorem filterM0_def (h : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) :
    filterM0 h z = ((Real.sqrt 2 : ℂ))⁻¹ *
      ∑' n : Fin d → ℤ, h n * Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * z i) := rfl
theorem filterM0_eq_sum_cubeLattice {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) (z : Fin d → ℂ) :
    filterM0 h z = ((Real.sqrt 2 : ℂ))⁻¹ *
      ∑ n ∈ cubeLattice d N₀, h n * Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * z i) := by
  rw [filterM0_def, hh.tsum_mul_eq_sum]
theorem filterM0_realToComplexVec_eq_sum_cubeLattice {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) (t : EuclideanSpace ℝ (Fin d)) :
    filterM0 h (realToComplexVec t) = ((Real.sqrt 2 : ℂ))⁻¹ *
      ∑ n ∈ cubeLattice d N₀, h n * Complex.exp (-Complex.I * (⟪intVec n, t⟫_ℝ : ℂ)) := by
  rw [filterM0_eq_sum_cubeLattice hh]
  exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by rw [sum_intCast_mul_realToComplexVec])
theorem filterM0_zero {h : (Fin d → ℤ) → ℂ} (hsum : (∑' n : Fin d → ℤ, h n) = (Real.sqrt 2 : ℂ)) :
    filterM0 h 0 = 1 := by
  rw [filterM0_def]; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    Complex.exp_zero, mul_one, hsum]
  exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne')
theorem filterM0_periodic_complex (h : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) (m : Fin d → ℤ) :
    filterM0 h (z + fun i ↦ (2 * Real.pi : ℂ) * (m i : ℤ)) = filterM0 h z := by
  rw [filterM0_def, filterM0_def]; congr 1; refine tsum_congr fun n ↦ ?_; congr 1
  have hsum : (∑ i : Fin d, (n i : ℂ) * (z + fun i ↦ (2 * Real.pi : ℂ) * (m i : ℤ)) i) =
      (∑ i : Fin d, (n i : ℂ) * z i) + (2 * (Real.pi : ℂ)) * (((n ⬝ᵥ m : ℤ) : ℂ)) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; congr 1
    rw [dotProduct, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [show (-Complex.I * ∑ i : Fin d, (n i : ℂ) * (z + fun i ↦ (2 * Real.pi : ℂ) * (m i : ℤ)) i) =
      (-Complex.I * ∑ i : Fin d, (n i : ℂ) * z i) +
        (((-(n ⬝ᵥ m) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) by rw [hsum]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
theorem filterM0_periodic_real (h : (Fin d → ℤ) → ℂ) (t : EuclideanSpace ℝ (Fin d))
    (m : Fin d → ℤ) :
    filterM0 h (realToComplexVec (t + (2 * Real.pi) • intVec m)) =
      filterM0 h (realToComplexVec t) := by
  rw [show realToComplexVec (t + (2 * Real.pi) • intVec m) =
      realToComplexVec t + fun i ↦ (2 * Real.pi : ℂ) * (m i : ℤ) by
    ext i; simp [realToComplexVec_apply], filterM0_periodic_complex]
theorem differentiable_filterM0 {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hh : IsSupportedInCube N₀ h) :
    Differentiable ℂ (filterM0 h) := by
  rw [show filterM0 h = fun z : Fin d → ℂ ↦ ((Real.sqrt 2 : ℂ))⁻¹ *
      ∑ n ∈ cubeLattice d N₀, h n * Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * z i) by
    ext z; exact filterM0_eq_sum_cubeLattice hh z]
  refine Differentiable.const_mul (Differentiable.fun_sum fun n _ ↦ Differentiable.const_mul
    (Differentiable.cexp (Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦
      (differentiable_apply i).const_mul _) _)) _) _
theorem continuous_filterM0 {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hh : IsSupportedInCube N₀ h) :
    Continuous (filterM0 h) := (differentiable_filterM0 hh).continuous
theorem continuous_filterM0_real {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hh : IsSupportedInCube N₀ h) :
    Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ filterM0 h (realToComplexVec t)) :=
  (continuous_filterM0 hh).comp continuous_realToComplexVec

private lemma exp_neg_I_mul_pi_intCast (k : ℤ) :
    Complex.exp (-Complex.I * ((Real.pi : ℂ) * (k : ℂ))) = if Even k then 1 else -1 := by
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · simp only [show Even k from ⟨m, hm⟩, ↓reduceIte]
    rw [show -Complex.I * ((Real.pi : ℂ) * (k : ℂ)) =
        0 + ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      rw [show (k : ℂ) = 2 * (m : ℂ) by rw [hm]; push_cast; ring]; push_cast; ring,
      Complex.exp_add, Complex.exp_zero, one_mul, Complex.exp_int_mul_two_pi_mul_I]
  · simp only [Int.not_even_iff_odd.mpr ⟨m, hm⟩, ↓reduceIte]
    rw [show -Complex.I * ((Real.pi : ℂ) * (k : ℂ)) =
        -(Real.pi : ℂ) * Complex.I + ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      rw [show (k : ℂ) = 2 * (m : ℂ) + 1 by rw [hm]; push_cast; ring]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- **Quadrature mirror filter identity**: if `(A, lA, qA)` is a partition triple and `h` is a
finite Lawton solution associated with `A`, then `‖m₀(t)‖² + ‖m₀(t + π q_A)‖² = 1` for all
`t ∈ ℝ^d`. -/
theorem norm_filterM0_sq_add_shift_eq_one {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (t : EuclideanSpace ℝ (Fin d)) :
    ‖filterM0 h (realToComplexVec t)‖ ^ 2 +
      ‖filterM0 h (realToComplexVec (t + Real.pi • intVec qA))‖ ^ 2 = 1 := by
  classical
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  let S₀ := cubeLattice d N₀; let K := cubeLattice d (2 * N₀)
  let e : (Fin d → ℤ) → ℂ := fun v ↦ Complex.exp (-Complex.I * (⟪intVec v, t⟫_ℝ : ℂ))
  have he_mul : ∀ m n : Fin d → ℤ, e m * starRingEnd ℂ (e n) = e (m - n) := fun m n ↦ by
    simp only [e, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_neg, Complex.conj_I,
      neg_neg, Complex.conj_ofReal]
    congr 1; rw [intVec_sub, inner_sub_left]; push_cast; ring
  have hpi_mul : ∀ m n : Fin d → ℤ,
      Complex.exp (-Complex.I * (⟪intVec m, t + Real.pi • intVec qA⟫_ℝ : ℂ)) *
        starRingEnd ℂ
          (Complex.exp (-Complex.I * (⟪intVec n, t + Real.pi • intVec qA⟫_ℝ : ℂ))) =
        e (m - n) * (if Even (qA ⬝ᵥ (m - n)) then (1 : ℂ) else -1) := fun m n ↦ by
    rw [← Complex.exp_conj, ← Complex.exp_add,
      show (-Complex.I * (⟪intVec m, t + Real.pi • intVec qA⟫_ℝ : ℂ) +
        starRingEnd ℂ (-Complex.I * (⟪intVec n, t + Real.pi • intVec qA⟫_ℝ : ℂ))) =
        (-Complex.I * (⟪intVec (m - n), t⟫_ℝ : ℂ)) +
          (-Complex.I * ((Real.pi : ℂ) * ((qA ⬝ᵥ (m - n) : ℤ) : ℂ))) by
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, intVec_sub,
        inner_sub_left, inner_intVec_intVec, inner_intVec_intVec, dotProduct_sub,
        dotProduct_comm m qA, dotProduct_comm n qA]; push_cast; ring,
      Complex.exp_add, exp_neg_I_mul_pi_intCast]
  have hhalf : ((Real.sqrt 2 : ℂ))⁻¹ * starRingEnd ℂ ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, hs]; norm_num
  have hm0_norm_sq : ((‖filterM0 h (realToComplexVec t)‖ : ℂ) ^ 2) =
      (1 / 2 : ℂ) * ∑ m ∈ S₀, ∑ n ∈ S₀, h m * starRingEnd ℂ (h n) * e (m - n) := by
    rw [← Complex.mul_conj', filterM0_realToComplexVec_eq_sum_cubeLattice hcube, map_mul,
      mul_mul_mul_comm, hhalf, map_sum, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        rw [map_mul, mul_mul_mul_comm, he_mul])
  have hm0_shift_sq : ((‖filterM0 h (realToComplexVec (t + Real.pi • intVec qA))‖ : ℂ) ^ 2) =
      (1 / 2 : ℂ) * ∑ m ∈ S₀, ∑ n ∈ S₀, h m * starRingEnd ℂ (h n) * e (m - n) *
        (if Even (qA ⬝ᵥ (m - n)) then (1 : ℂ) else -1) := by
    rw [← Complex.mul_conj', filterM0_realToComplexVec_eq_sum_cubeLattice hcube, map_mul,
      mul_mul_mul_comm, hhalf, map_sum, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        rw [map_mul, mul_mul_mul_comm, hpi_mul, ← mul_assoc])
  have hcomb : ((‖filterM0 h (realToComplexVec t)‖ ^ 2 +
      ‖filterM0 h (realToComplexVec (t + Real.pi • intVec qA))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S₀, ∑ n ∈ S₀, if n - m ∈ Matrix.intLatticeSubgroup A then
        h m * starRingEnd ℂ (h n) * e (m - n) else 0 := by
    push_cast; rw [hm0_norm_sq, hm0_shift_sq, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heven_iff : Even (qA ⬝ᵥ (m - n)) ↔ n - m ∈ Matrix.intLatticeSubgroup A := by
      rw [← hpart.mem_intLatticeSubgroup_iff_even_dotProduct (m - n),
        show m - n = -(n - m) by abel, AddSubgroup.neg_mem_iff]
    by_cases hmem : n - m ∈ Matrix.intLatticeSubgroup A <;>
      [simp only [hmem, ↓reduceIte, heven_iff.mpr hmem];
       simp only [hmem, ↓reduceIte, mt heven_iff.mp hmem]] <;> ring
  have hinner_eq : ∀ m ∈ S₀, (∑ n ∈ S₀, if n - m ∈ Matrix.intLatticeSubgroup A then
        h m * starRingEnd ℂ (h n) * e (m - n) else 0) =
      ∑ k ∈ K, if k ∈ Matrix.intLatticeSubgroup A then
        h m * starRingEnd ℂ (h (m + k)) * e (-k) else 0 := fun m hm ↦ by
    let G : (Fin d → ℤ) → ℂ := fun k ↦
      if k ∈ Matrix.intLatticeSubgroup A then h m * starRingEnd ℂ (h (m + k)) * e (-k) else 0
    have hsub : S₀.image (fun n ↦ n - m) ⊆ K := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      exact mem_cubeLattice_iff.mpr fun i ↦ by
        have := mem_cubeLattice_iff.mp hn i; have := mem_cubeLattice_iff.mp hm i
        simp only [Pi.sub_apply]; omega
    rw [show (∑ n ∈ S₀, if n - m ∈ Matrix.intLatticeSubgroup A then
        h m * starRingEnd ℂ (h n) * e (m - n) else 0) = ∑ k ∈ S₀.image (fun n ↦ n - m), G k by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simp only [G, show m + (n - m) = n by abel, show -(n - m) = m - n by abel]]
    exact Finset.sum_subset hsub fun k _ hk ↦ by
      have hmk : m + k ∉ S₀ := fun hmem ↦ hk (Finset.mem_image.mpr ⟨m + k, hmem, by abel⟩)
      simp only [G, hcube.eq_zero_of_notMem hmk, map_zero, mul_zero, zero_mul, ite_self]
  have hsum_k : (∑ m ∈ S₀, ∑ n ∈ S₀, if n - m ∈ Matrix.intLatticeSubgroup A then
      h m * starRingEnd ℂ (h n) * e (m - n) else 0) = 1 := by
    calc _ = ∑ m ∈ S₀, ∑ k ∈ K, if k ∈ Matrix.intLatticeSubgroup A then
            h m * starRingEnd ℂ (h (m + k)) * e (-k) else 0 := Finset.sum_congr rfl hinner_eq
      _ = ∑ k ∈ K, ∑ m ∈ S₀, if k ∈ Matrix.intLatticeSubgroup A then
            h m * starRingEnd ℂ (h (m + k)) * e (-k) else 0 := Finset.sum_comm
      _ = ∑ k ∈ K, if k = (0 : Fin d → ℤ) then 1 else 0 := Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k ∈ Matrix.intLatticeSubgroup A
          · simp only [hk, ↓reduceIte, ← Finset.sum_mul]
            have hlaw_k := hlaw.orthogonality hk; rw [hcube.tsum_mul_eq_sum] at hlaw_k; rw [hlaw_k]
            by_cases hk0 : k = 0 <;> simp [hk0, e]
          · simp only [hk, ↓reduceIte, Finset.sum_const_zero,
              show k ≠ 0 from fun h0 ↦ hk (h0 ▸ (Matrix.intLatticeSubgroup A).zero_mem)]
      _ = 1 := Finset.sum_eq_single (0 : Fin d → ℤ) (fun _ _ hk0 ↦ by simp [hk0])
          (fun h0 ↦ absurd (zero_mem_cubeLattice d (2 * N₀)) h0) |>.trans (by simp)
  rw [hsum_k] at hcomb; exact_mod_cast hcomb

/-- Pointwise bound `‖m₀(t)‖ ≤ 1` for every `t ∈ ℝ^d`. -/
theorem norm_filterM0_le_one {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (t : EuclideanSpace ℝ (Fin d)) :
    ‖filterM0 h (realToComplexVec t)‖ ≤ 1 := by
  have hsq : ‖filterM0 h (realToComplexVec t)‖ ^ 2 ≤ 1 := by
    linarith [norm_filterM0_sq_add_shift_eq_one hpart hlaw t,
      sq_nonneg ‖filterM0 h (realToComplexVec (t + Real.pi • intVec qA))‖]
  exact (sq_le_one_iff_abs_le_one _).mp (by simpa using hsq) |>.trans' (le_abs_self _)
end FilterFunction

section HaarWitness
/-- Non-degenerate `1 × 1` expansive doubling matrix `[[2]]`. -/
def haarMat1D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
@[simp, grind =] theorem haarMat1D_apply (i j : Fin 1) : haarMat1D i j = 2 := rfl
theorem det_haarMat1D : haarMat1D.det = 2 := by rw [Matrix.det_unique]; rfl

theorem isExpansive_haarMat1D : (haarMat1D.map (Int.castRingHom ℝ)).IsExpansive := by
  rw [Matrix.isExpansive_iff]; intro μ hμ
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_unique] at hμ
  have hμ2 : μ = 2 := sub_eq_zero.mp (by simpa [haarMat1D_apply] using hμ)
  rw [hμ2]; norm_num

private lemma mem_intLatticeSubgroup_haarMat1D (v : Fin 1 → ℤ) :
    v ∈ Matrix.intLatticeSubgroup haarMat1D ↔ Even (v 0) := by
  rw [Matrix.mem_intLatticeSubgroup_iff]; constructor
  · rintro ⟨x, rfl⟩; exact ⟨x 0, by simp [Matrix.mulVec, dotProduct]; ring⟩
  · rintro ⟨k, hk⟩; exact ⟨fun _ ↦ k, funext fun i ↦ by
      rw [Subsingleton.elim i 0]; simp [Matrix.mulVec, dotProduct]; omega⟩

theorem isPartitionTriple_haarMat1D : IsPartitionTriple haarMat1D (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine IsPartitionTriple.of_core (by rw [det_haarMat1D]; rfl)
    (by ext v; simp [Matrix.mem_intLatticeSubgroup_iff,
      show haarMat1Dᵀ = haarMat1D from by ext i j; simp])
    ⟨by
      rw [Set.disjoint_left]; rintro v ⟨u, hu, rfl⟩ hv
      obtain ⟨k, _⟩ := (mem_intLatticeSubgroup_haarMat1D u).mp hu
      exact (Int.not_even_iff_odd.mpr ⟨k, by simp only [Pi.add_apply]; omega⟩)
        ((mem_intLatticeSubgroup_haarMat1D _).mp hv),
      Set.eq_univ_iff_forall.mpr fun v ↦ by
        rcases Int.even_or_odd (v 0) with hev | ⟨k, _⟩
        · exact Or.inr ((mem_intLatticeSubgroup_haarMat1D v).mpr hev)
        · exact Or.inl ⟨fun _ ↦ 2 * k, (mem_intLatticeSubgroup_haarMat1D _).mpr ⟨k, by ring⟩,
            funext fun i ↦ by rw [Subsingleton.elim i 0]; simp only [Pi.add_apply]; omega⟩⟩
    ⟨fun v hv ↦ by simpa [dotProduct] using (mem_intLatticeSubgroup_haarMat1D v).mp hv, by
      rintro v ⟨u, hu, rfl⟩; obtain ⟨k, _⟩ := (mem_intLatticeSubgroup_haarMat1D u).mp hu
      exact ⟨k, by simp [dotProduct]; omega⟩⟩

/-- The `1`-dimensional Haar scaling filter `h(0) = h(1) = 1 / √2`, `0` elsewhere. -/
def haarFilter1D (n : Fin 1 → ℤ) : ℂ :=
  if n 0 = 0 ∨ n 0 = 1 then ((Real.sqrt 2 : ℂ))⁻¹ else 0
theorem haarFilter1D_def (n : Fin 1 → ℤ) :
    haarFilter1D n = if n 0 = 0 ∨ n 0 = 1 then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := rfl

private lemma cubeLattice_one_one_eq :
    cubeLattice 1 1 = {fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1} := by
  ext n; simp only [mem_cubeLattice_iff, Fin.forall_fin_one, Finset.mem_insert,
    Finset.mem_singleton, funext_iff]
  refine ⟨fun h ↦ ?_, by rintro (h | h | h) <;> simp [h]⟩
  rcases (by omega : n 0 = -1 ∨ n 0 = 0 ∨ n 0 = 1) with h0 | h0 | h0
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h0)

theorem isFiniteLawtonSolution_haarFilter1D : IsFiniteLawtonSolution haarMat1D haarFilter1D := by
  have hcube : IsSupportedInCube 1 haarFilter1D := fun n hn ↦ by
    rw [haarFilter1D_def, ite_eq_right_iff]; intro h01; exfalso; apply hn
    rw [mem_cubeLattice_iff]; intro i; fin_cases i
    rcases h01 with h0 | h1 <;> exact ⟨by norm_num; omega, by norm_num; omega⟩
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  refine ⟨⟨1, hcube⟩, fun k hk ↦ ?_, ?_⟩
  · rw [hcube.tsum_mul_eq_sum, cubeLattice_one_one_eq,
      Finset.sum_insert (by simp [funext_iff]), Finset.sum_insert (by simp [funext_iff]),
      Finset.sum_singleton]; simp only [haarFilter1D_def, Pi.add_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp [show ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 by
        rw [← mul_inv, hs]; norm_num]; norm_num
    · have hk0' : k 0 ≠ 0 := fun h ↦ hk0 (funext fun i ↦ by fin_cases i; exact h)
      obtain ⟨_, _⟩ := (mem_intLatticeSubgroup_haarMat1D k).mp hk
      have hne : k 0 ≠ 1 ∧ 1 + k 0 ≠ 0 ∧ 1 + k 0 ≠ 1 := by omega
      simp [hk0, hk0', hne.1, hne.2.1, hne.2.2]
  · rw [hcube.tsum_eq_sum, cubeLattice_one_one_eq,
      Finset.sum_insert (by simp [funext_iff]), Finset.sum_insert (by simp [funext_iff]),
      Finset.sum_singleton]
    simp only [haarFilter1D_def, one_ne_zero, zero_ne_one, or_false, false_or, ↓reduceIte]
    field_simp [hsqrt]; rw [sq, hs]; norm_num
end HaarWitness

/-! ### 3. Fundamental Cube `[-π, π)^d`, `2π`-Periodicity, and Domain Transformations (Section 7) -/

section PeriodicIntegration

/-- The fundamental period cube `Γ_π = [-π, π)^d ⊂ ℝ^d`. -/
def piCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i : Fin d, t i ∈ Set.Ico (-Real.pi) Real.pi}
theorem piCube_def (d : ℕ) :
    piCube d = {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, t i ∈ Set.Ico (-Real.pi) Real.pi} := rfl
@[simp, grind =] theorem mem_piCube_iff {d : ℕ} {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ piCube d ↔ ∀ i : Fin d, -Real.pi ≤ t i ∧ t i < Real.pi := by simp [piCube_def, Set.mem_Ico]
theorem zero_mem_piCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ piCube d :=
  mem_piCube_iff.mpr fun _ ↦ ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos⟩
theorem ball_zero_pi_subset_piCube (d : ℕ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) Real.pi ⊆ piCube d := fun t ht ↦ by
  rw [Metric.mem_ball, dist_zero_right] at ht
  exact mem_piCube_iff.mpr fun i ↦ by
    have hi := abs_lt.mp ((PiLp.norm_apply_le t i).trans_lt ht); exact ⟨by linarith, hi.2⟩
theorem measurableSet_piCube (d : ℕ) : MeasurableSet (piCube d) := by
  rw [show piCube d = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-Real.pi) Real.pi) by ext x; simp [piCube_def]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
theorem isBounded_piCube (d : ℕ) : Bornology.IsBounded (piCube d) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d * Real.pi, fun t ht ↦ ?_⟩
  rw [mem_piCube_iff] at ht; refine (sq_le_sq₀ (norm_nonneg t) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, ‖t i‖ ^ 2
      ≤ ∑ _ : Fin d, Real.pi ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨h1, h2⟩ := ht i; rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos Real.pi_pos]
        exact abs_le.mpr ⟨h1, h2.le⟩
    _ = (d : ℝ) * Real.pi ^ 2 := by simp
@[simp] theorem volume_piCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (piCube d) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [show piCube d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-Real.pi) Real.pi) by ext x; simp [piCube_def],
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Ico,
    sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi)]
theorem volume_piCube_ne_top (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (piCube d) ≠ ⊤ := by
  rw [volume_piCube]; exact ENNReal.ofReal_ne_top

/-- A function `f : EuclideanSpace ℝ (Fin d) → F` is `2π`-periodic. -/
def IsTwoPiPeriodic {d : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ), f (t + Real.pi • intVec ((2 : ℤ) • n)) = f t
theorem isTwoPiPeriodic_def {d : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin d) → F) :
    IsTwoPiPeriodic f = (∀ (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ),
      f (t + Real.pi • intVec ((2 : ℤ) • n)) = f t) := rfl
@[simp, grind =] theorem isTwoPiPeriodic_iff
    {d : ℕ} {F : Type*} {f : EuclideanSpace ℝ (Fin d) → F} :
    IsTwoPiPeriodic f ↔ ∀ (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ),
      f (t + Real.pi • intVec ((2 : ℤ) • n)) = f t := Iff.rfl
private lemma pi_smul_intVec_two_smul {d : ℕ} (n : Fin d → ℤ) :
    Real.pi • intVec ((2 : ℤ) • n) = (2 * Real.pi) • intVec n := by
  rw [intVec_zsmul, smul_smul]; push_cast; rw [mul_comm Real.pi (2 : ℝ)]
theorem isTwoPiPeriodic_iff_two_mul_pi {d : ℕ} {F : Type*} {f : EuclideanSpace ℝ (Fin d) → F} :
    IsTwoPiPeriodic f ↔ ∀ (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ),
      f (t + (2 * Real.pi) • intVec n) = f t := by
  simp only [isTwoPiPeriodic_iff, pi_smul_intVec_two_smul]
section TwoPiPeriodicAPI
variable {d : ℕ} {F : Type*} {f : EuclideanSpace ℝ (Fin d) → F}
theorem IsTwoPiPeriodic.apply_add_pi_smul_two_smul (hf : IsTwoPiPeriodic f)
    (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    f (t + Real.pi • intVec ((2 : ℤ) • n)) = f t := hf t n
theorem IsTwoPiPeriodic.apply_add_two_pi_smul (hf : IsTwoPiPeriodic f)
    (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    f (t + (2 * Real.pi) • intVec n) = f t := isTwoPiPeriodic_iff_two_mul_pi.mp hf t n
theorem IsTwoPiPeriodic.apply_sub_two_pi_smul (hf : IsTwoPiPeriodic f)
    (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    f (t - (2 * Real.pi) • intVec n) = f t := by
  rw [sub_eq_add_neg, ← smul_neg, ← intVec_neg]; exact hf.apply_add_two_pi_smul t (-n)
theorem IsTwoPiPeriodic.comp {G : Type*} (hf : IsTwoPiPeriodic f) (φ : F → G) :
    IsTwoPiPeriodic (φ ∘ f) := fun t n ↦ congrArg φ (hf t n)
theorem IsTwoPiPeriodic.mul {R : Type*} [Mul R] {a b : EuclideanSpace ℝ (Fin d) → R}
    (ha : IsTwoPiPeriodic a) (hb : IsTwoPiPeriodic b) :
    IsTwoPiPeriodic (fun t ↦ a t * b t) := fun t n ↦ by dsimp only; rw [ha t n, hb t n]
theorem IsTwoPiPeriodic.norm {E : Type*} [Norm E] {a : EuclideanSpace ℝ (Fin d) → E}
    (ha : IsTwoPiPeriodic a) : IsTwoPiPeriodic (fun t ↦ ‖a t‖) := fun t n ↦ by
  dsimp only; rw [ha t n]
theorem IsTwoPiPeriodic.pow {M : Type*} [Monoid M] {a : EuclideanSpace ℝ (Fin d) → M}
    (ha : IsTwoPiPeriodic a) (k : ℕ) : IsTwoPiPeriodic (fun t ↦ a t ^ k) := ha.comp (· ^ k)
theorem IsTwoPiPeriodic.finset_prod {ι R : Type*} [CommMonoid R] (s : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin d) → R) (ha : ∀ i ∈ s, IsTwoPiPeriodic (a i)) :
    IsTwoPiPeriodic (fun t ↦ ∏ i ∈ s, a i t) := fun t n ↦ by
  dsimp only; exact Finset.prod_congr rfl fun i hi ↦ ha i hi t n
theorem IsTwoPiPeriodic.comp_matLin_map (hf : IsTwoPiPeriodic f) (M : Matrix (Fin d) (Fin d) ℤ) :
    IsTwoPiPeriodic (fun t ↦ f (matLin (M.map (Int.castRingHom ℝ)) t)) := fun t n ↦ by
  dsimp only; rw [map_add, map_smul, matLin_map_intVec, Matrix.mulVec_smul]; exact hf _ (M *ᵥ n)
end TwoPiPeriodicAPI
theorem isTwoPiPeriodic_filterM0 {d : ℕ} (h : (Fin d → ℤ) → ℂ) :
    IsTwoPiPeriodic (fun t : EuclideanSpace ℝ (Fin d) ↦ filterM0 h (realToComplexVec t)) :=
  isTwoPiPeriodic_iff_two_mul_pi.mpr fun t n ↦ filterM0_periodic_real h t n

section PeriodicChangeOfVariables
variable {d : ℕ}
private def piShift (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊(x i + Real.pi) / (2 * Real.pi)⌋
private def piRem (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - (2 * Real.pi) • intVec (piShift x)
private lemma piRem_mem_piCube (x : EuclideanSpace ℝ (Fin d)) : piRem x ∈ piCube d := by
  rw [mem_piCube_iff]; intro i; have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (le_div_iff₀ hpi).mp (Int.floor_le ((x i + Real.pi) / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((x i + Real.pi) / (2 * Real.pi)))
  simp only [piRem, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, piShift]
  exact ⟨by linarith, by linarith⟩
private lemma piShift_add_two_pi {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ piCube d)
    (m : Fin d → ℤ) : piShift (u + (2 * Real.pi) • intVec m) = m := by
  rw [mem_piCube_iff] at hu; ext i; obtain ⟨_, _⟩ := hu i
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [piShift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply]
  rw [show (u i + 2 * Real.pi * (m i : ℝ) + Real.pi) / (2 * Real.pi) =
      (u i + Real.pi) / (2 * Real.pi) + (m i : ℝ) by field_simp [hpi.ne']; ring,
    Int.floor_add_intCast, Int.floor_eq_iff.mpr ⟨by
      rw [Int.cast_zero]; exact div_nonneg (by linarith) hpi.le,
      by rw [Int.cast_zero, zero_add, div_lt_one hpi]; linarith⟩, zero_add]
private lemma exists_cubeLattice_piShift_subset {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Bornology.IsBounded s) : ∃ K : ℕ, ∀ x ∈ s, piShift x ∈ cubeLattice d K := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0; let K : ℕ := ⌈(|R| + Real.pi) / (2 * Real.pi)⌉₊ + 1
  refine ⟨K, fun x hx ↦ mem_cubeLattice_iff.mpr fun i ↦ ?_⟩
  have hxi : |x i| ≤ |R| := (PiLp.norm_apply_le x i).trans
    ((by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
      (le_abs_self R))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : |(x i + Real.pi) / (2 * Real.pi)| ≤ (|R| + Real.pi) / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos hpi]; refine div_le_div_of_nonneg_right ?_ hpi.le
    calc |x i + Real.pi| ≤ |x i| + |Real.pi| := abs_add_le _ _
      _ ≤ |R| + Real.pi := by rw [abs_of_pos Real.pi_pos]; linarith
  have h1 := Int.sub_one_lt_floor ((x i + Real.pi) / (2 * Real.pi))
  have h2 := (abs_le.mp (hdiv.trans (Nat.le_ceil _))).1
  have h3 := (Int.floor_le _).trans ((le_abs_self _).trans hdiv)
  have h4 : (|R| + Real.pi) / (2 * Real.pi) ≤ (K : ℝ) := by
    push_cast [K]; linarith [Nat.le_ceil ((|R| + Real.pi) / (2 * Real.pi))]
  have hge : -(K : ℝ) ≤ (piShift x i : ℝ) := by dsimp only [piShift]; push_cast [K]; linarith
  exact ⟨by exact_mod_cast hge, by exact_mod_cast h3.trans h4⟩
private lemma isBounded_matLin_image (M : Matrix (Fin d) (Fin d) ℝ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (matLin M '' s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨‖matLin M‖ * R, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  exact (matLin M).le_opNorm x |>.trans (mul_le_mul_of_nonneg_left
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx) (norm_nonneg _))
private lemma isBounded_add_image {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Bornology.IsBounded s) (v : EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded ((fun x ↦ x + v) '' s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖v‖, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  exact (norm_add_le x v).trans
    (add_le_add (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx) le_rfl)
private lemma integrableOn_of_continuousOn_bounded {E : Type*} [NormedAddCommGroup E]
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs_bdd : Bornology.IsBounded s)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) : IntegrableOn f s volume :=
  (hf.continuousOn.integrableOn_compact hs_bdd.isCompact_closure).mono_set subset_closure
private lemma setIntegral_image_add_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (m : Fin d → ℤ)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_per : IsTwoPiPeriodic f) :
    ∫ y in (fun z ↦ z + (2 * Real.pi) • intVec m) '' s, f y = ∫ z in s, f z := by
  rw [(measurePreserving_add_right volume ((2 * Real.pi) • intVec m)).setIntegral_image_emb
    (measurableEmbedding_addRight _) f s]
  exact setIntegral_congr_fun hs fun z _ ↦ hf_per.apply_add_two_pi_smul z m

private lemma piCube_partition_of_unique {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (huniq : ∀ z ∈ piCube d, ∃! m : Fin d → ℤ, z + (2 * Real.pi) • intVec m ∈ S) :
    ∃ Λ : Finset (Fin d → ℤ),
      let Δ := fun m ↦ piCube d ∩ (fun z ↦ z + (2 * Real.pi) • intVec m) ⁻¹' S
      let Δ' := fun m ↦ (fun z ↦ z + (2 * Real.pi) • intVec m) '' Δ m
      (∀ m, MeasurableSet (Δ m)) ∧ (∀ m, MeasurableSet (Δ' m)) ∧
      Set.Pairwise (↑Λ) (Disjoint on Δ) ∧ (⋃ m ∈ Λ, Δ m) = piCube d ∧
      Set.Pairwise (↑Λ) (Disjoint on Δ') ∧ (⋃ m ∈ Λ, Δ' m) = S ∧ (∀ m, Δ' m ⊆ S) := by
  classical
  obtain ⟨K, hK⟩ := exists_cubeLattice_piShift_subset hS_bdd; let Λ := cubeLattice d K
  let Δ := fun m ↦ piCube d ∩ (fun z ↦ z + (2 * Real.pi) • intVec m) ⁻¹' S
  let Δ' := fun m ↦ (fun z ↦ z + (2 * Real.pi) • intVec m) '' Δ m
  have hΔ_meas : ∀ m, MeasurableSet (Δ m) := fun m ↦ (measurableSet_piCube d).inter
    (hS_meas.preimage (continuous_id.add continuous_const).measurable)
  have hΔ'_eq : ∀ m, Δ' m = S ∩ {y | piShift y = m} := fun m ↦ by
    ext y; simp only [Δ', Δ, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun ⟨z, ⟨hz, hzs⟩, hzy⟩ ↦ ⟨hzy ▸ hzs, hzy ▸ piShift_add_two_pi hz m⟩,
      fun ⟨hyS, hym⟩ ↦ ⟨piRem y, ⟨piRem_mem_piCube y, ?_⟩, ?_⟩⟩
    · rwa [show piRem y + (2 * Real.pi) • intVec m = y by simp only [piRem, hym]; abel]
    · simp only [piRem, hym]; abel
  have hΔ_disj : Set.Pairwise (↑Λ) (Disjoint on Δ) := fun _ _ _ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro z hz₁ hz₂; exact hne ((huniq z hz₁.1).unique hz₁.2 hz₂.2)
  have hΔ_union : (⋃ m ∈ Λ, Δ m) = piCube d := by
    ext z; simp only [Set.mem_iUnion, exists_prop, Δ, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨_, _, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩
    obtain ⟨m, hm, _⟩ := huniq z hz; exact ⟨m, (piShift_add_two_pi hz m) ▸ hK _ hm, hz, hm⟩
  have hΔ'_disj : Set.Pairwise (↑Λ) (Disjoint on Δ') := fun m₁ _ m₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [hΔ'_eq m₁, hΔ'_eq m₂, Set.disjoint_left]
    intro y hy₁ hy₂; exact hne (hy₁.2.symm.trans hy₂.2)
  have hΔ'_union : (⋃ m ∈ Λ, Δ' m) = S := by
    ext y; simp only [Set.mem_iUnion, exists_prop, hΔ'_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hyS, _⟩ ↦ hyS, fun hyS ↦ ⟨piShift y, hK y hyS, hyS, rfl⟩⟩
  exact ⟨Λ, hΔ_meas, fun m ↦ (measurableEmbedding_addRight _).measurableSet_image.mpr (hΔ_meas m),
    hΔ_disj, hΔ_union, hΔ'_disj, hΔ'_union,
    fun m ↦ show Δ' m ⊆ S by rw [hΔ'_eq m]; exact Set.inter_subset_left⟩

private lemma setIntegral_partition_piCube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S)
    (huniq : ∀ z ∈ piCube d, ∃! m : Fin d → ℤ, z + (2 * Real.pi) • intVec m ∈ S)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f) (hf_per : IsTwoPiPeriodic f) :
    ∫ t in S, f t = ∫ t in piCube d, f t := by
  obtain ⟨Λ, hΔm, hΔ'm, hΔd, hΔu, hΔ'd, hΔ'u, hΔ's⟩ :=
    piCube_partition_of_unique hS_meas hS_bdd huniq
  let Δ := fun m ↦ piCube d ∩ (fun z ↦ z + (2 * Real.pi) • intVec m) ⁻¹' S
  let Δ' := fun m ↦ (fun z ↦ z + (2 * Real.pi) • intVec m) '' Δ m
  have hint_Δ : ∀ m ∈ Λ, IntegrableOn f (Δ m) volume := fun m _ ↦
    integrableOn_of_continuousOn_bounded ((isBounded_piCube d).subset Set.inter_subset_left) hf_cont
  have hint_Δ' : ∀ m ∈ Λ, IntegrableOn f (Δ' m) volume := fun m _ ↦
    integrableOn_of_continuousOn_bounded (hS_bdd.subset (hΔ's m)) hf_cont
  calc ∫ t in S, f t = ∫ t in ⋃ m ∈ Λ, Δ' m, f t := by rw [hΔ'u]
    _ = ∑ m ∈ Λ, ∫ t in Δ' m, f t := integral_biUnion_finset Λ (fun m _ ↦ hΔ'm m) hΔ'd hint_Δ'
    _ = ∑ m ∈ Λ, ∫ t in Δ m, f t :=
        Finset.sum_congr rfl fun m _ ↦ setIntegral_image_add_two_pi (hΔm m) m hf_per
    _ = ∫ t in ⋃ m ∈ Λ, Δ m, f t := (integral_biUnion_finset Λ (fun m _ ↦ hΔm m) hΔd hint_Δ).symm
    _ = ∫ t in piCube d, f t := by rw [hΔu]

/-- Shift invariance of set integrals over `piCube d`: for any `γ : EuclideanSpace ℝ (Fin d)` and
any continuous `2π`-periodic function `f`, `∫_{Γ_π + γ} f = ∫_{Γ_π} f`. -/
theorem setIntegral_vadd_piCube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f)
    (hf_per : IsTwoPiPeriodic f) :
    ∫ t in (fun u ↦ u + γ) '' piCube d, f t = ∫ t in piCube d, f t := by
  have himg_eq : (fun u ↦ u + γ) '' piCube d = (fun t ↦ t - γ) ⁻¹' piCube d := by
    ext t; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ by rwa [← hut, add_sub_cancel_right],
      fun ht ↦ ⟨t - γ, ht, sub_add_cancel t γ⟩⟩
  refine setIntegral_partition_piCube
    (himg_eq ▸ (measurableSet_piCube d).preimage (continuous_id.sub continuous_const).measurable)
    (isBounded_add_image (isBounded_piCube d) γ) (fun z _ ↦ ⟨-piShift (z - γ), ?_, ?_⟩)
    hf_cont hf_per
  · dsimp only; rw [himg_eq, Set.mem_preimage,
      show z + (2 * Real.pi) • intVec (-piShift (z - γ)) - γ = piRem (z - γ) by
        simp only [piRem, intVec_neg, smul_neg]; abel]
    exact piRem_mem_piCube (z - γ)
  · intro m hm; rw [himg_eq, Set.mem_preimage] at hm
    have hsh : piShift (z - γ) = -m := by
      rw [show z - γ = (z + (2 * Real.pi) • intVec m - γ) + (2 * Real.pi) • intVec (-m) by
        simp only [intVec_neg, smul_neg]; abel, piShift_add_two_pi hm (-m)]
    simp [hsh]

/-- **Change of variables for invertible matrix equivalence `matEquiv M hM`**:
`∫ y in matEquiv M hM '' s, f y = |M.det| • ∫ x in s, f (matEquiv M hM x)`. -/
theorem setIntegral_image_matEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ y in (⇑(matEquiv M hM)) '' s, f y = |M.det| • ∫ x in s, f (matEquiv M hM x) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (matEquiv M hM).toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map (⇑e) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal |(M.det)⁻¹| • volume := by
    have hdet : LinearMap.det
        (matLin M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      rw [det_toLinearMap_matLin]; exact hM
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hdet
    rwa [det_toLinearMap_matLin] at h
  have h1 := setIntegral_map_equiv (μ := volume) e f (e '' s)
  rw [e.preimage_image s, hmap, Measure.restrict_smul, integral_smul_measure] at h1
  have hsmul := congrArg (|M.det| • ·) h1
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), smul_smul, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr hM), one_smul] at hsmul

private lemma setIntegral_matLin_image_of_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ y in matLin M '' s, f y = |M.det| • ∫ x in s, f (matLin M x) := by
  rw [show matLin M '' s = (⇑(matEquiv M hM)) '' s by ext y; simp [matEquiv_apply]]
  exact setIntegral_image_matEquiv M hM s f

private lemma isUnimodularInt_matLin_piCube_props {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) :
    let MR := M.map (Int.castRingHom ℝ); let MInvR := M⁻¹.map (Int.castRingHom ℝ)
    matLin MR '' piCube d = matLin MInvR ⁻¹' piCube d ∧
    MeasurableSet (matLin MR '' piCube d) ∧ Bornology.IsBounded (matLin MR '' piCube d) ∧
    (∀ z ∈ piCube d, ∃! m : Fin d → ℤ, z + (2 * Real.pi) • intVec m ∈ matLin MR '' piCube d) := by
  intro MR MInvR
  have hS_eq : matLin MR '' piCube d = matLin MInvR ⁻¹' piCube d := by
    have hMR_inv_mul : MInvR * MR = 1 := by
      dsimp only [MInvR, MR]
      rw [← Matrix.map_mul, hM.inv_mul_cancel, Matrix.map_one _ (map_zero _) (map_one _)]
    have hMR_mul_inv : MR * MInvR = 1 := by
      dsimp only [MInvR, MR]
      rw [← Matrix.map_mul, hM.mul_inv_cancel, Matrix.map_one _ (map_zero _) (map_one _)]
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨matLin MInvR y, hy, ?_⟩⟩
    · rwa [← hxy, ← matLin_mul_apply, hMR_inv_mul, matLin_one, ContinuousLinearMap.id_apply]
    · rw [← matLin_mul_apply, hMR_mul_inv, matLin_one, ContinuousLinearMap.id_apply]
  refine ⟨hS_eq, hS_eq ▸ (measurableSet_piCube d).preimage (matLin MInvR).continuous.measurable,
    isBounded_matLin_image MR (isBounded_piCube d), fun z _ ↦ ⟨-(M *ᵥ piShift (matLin MInvR z)),
      ?_, fun m hm ↦ ?_⟩⟩
  · dsimp only; rw [hS_eq, Set.mem_preimage, map_add, map_smul, matLin_map_intVec,
      show M⁻¹ *ᵥ -(M *ᵥ piShift (matLin MInvR z)) = -piShift (matLin MInvR z) by
        simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hM.inv_mul_cancel, Matrix.one_mulVec],
      intVec_neg, smul_neg, ← sub_eq_add_neg]; exact piRem_mem_piCube (matLin MInvR z)
  · rw [hS_eq, Set.mem_preimage, map_add, map_smul, matLin_map_intVec] at hm
    have hsh : piShift (matLin MInvR z) = -(M⁻¹ *ᵥ m) := by
      rw [show matLin MInvR z = (matLin MInvR z + (2 * Real.pi) • intVec (M⁻¹ *ᵥ m)) +
          (2 * Real.pi) • intVec (-(M⁻¹ *ᵥ m)) by simp only [intVec_neg, smul_neg]; abel,
        piShift_add_two_pi hm (-(M⁻¹ *ᵥ m))]
    calc m = (M * M⁻¹) *ᵥ m := by rw [hM.mul_inv_cancel, Matrix.one_mulVec]
      _ = M *ᵥ (M⁻¹ *ᵥ m) := by rw [Matrix.mulVec_mulVec]
      _ = -(M *ᵥ piShift (matLin MInvR z)) := by simp [hsh, Matrix.mulVec_neg]

/-- Measurable partition of `M Γ_π` into `π`-even translates `{Δ j + π n j}` (`n j ∈ (2ℤ)^d`) of a
finite measurable partition `{Δ j | j ∈ Λ}` of `piCube d` for unimodular `M`. -/
theorem exists_partition_matLin_piCube_of_isUnimodularInt {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) :
    ∃ (Λ : Finset (Fin d → ℤ)) (Δ : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)))
      (n : (Fin d → ℤ) → (Fin d → ℤ)),
      (∀ j, (∀ i, Even (n j i))) ∧ (∀ j, MeasurableSet (Δ j)) ∧
      Set.Pairwise (↑Λ) (Disjoint on Δ) ∧ (⋃ j ∈ Λ, Δ j) = piCube d ∧
      Set.Pairwise (↑Λ) (Disjoint on fun j ↦ (fun z ↦ z + Real.pi • intVec (n j)) '' Δ j) ∧
      matLin (M.map (Int.castRingHom ℝ)) '' piCube d =
        ⋃ j ∈ Λ, (fun z ↦ z + Real.pi • intVec (n j)) '' Δ j := by
  obtain ⟨_, hS_meas, hS_bdd, huniq⟩ := isUnimodularInt_matLin_piCube_props hM
  obtain ⟨Λ, hΔm, _, hΔd, hΔu, hΔ'd, hΔ'u, _⟩ := piCube_partition_of_unique hS_meas hS_bdd huniq
  refine ⟨Λ, _, fun m ↦ (2 : ℤ) • m,
    fun j i ↦ ⟨j i, by simp only [Pi.smul_apply, smul_eq_mul]; omega⟩, hΔm, hΔd, hΔu, ?_, ?_⟩
  · simpa only [pi_smul_intVec_two_smul] using hΔ'd
  · simpa only [pi_smul_intVec_two_smul] using hΔ'u.symm

/-- Measurable partition of `M Γ_π` into `π`-even translates of a partition of `piCube d` for an
elementary generator `M ∈ elemGenSet d`. -/
theorem exists_partition_matLin_piCube_of_mem_elemGenSet {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : M ∈ elemGenSet d) :
    ∃ (Λ : Finset (Fin d → ℤ)) (Δ : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)))
      (n : (Fin d → ℤ) → (Fin d → ℤ)),
      (∀ j, (∀ i, Even (n j i))) ∧ (∀ j, MeasurableSet (Δ j)) ∧
      Set.Pairwise (↑Λ) (Disjoint on Δ) ∧ (⋃ j ∈ Λ, Δ j) = piCube d ∧
      Set.Pairwise (↑Λ) (Disjoint on fun j ↦ (fun z ↦ z + Real.pi • intVec (n j)) '' Δ j) ∧
      matLin (M.map (Int.castRingHom ℝ)) '' piCube d =
        ⋃ j ∈ Λ, (fun z ↦ z + Real.pi • intVec (n j)) '' Δ j :=
  exists_partition_matLin_piCube_of_isUnimodularInt (elemGenSet_subset_unimodular M hM)

private lemma matLin_mul_image_piCube (G M : Matrix (Fin d) (Fin d) ℤ) :
    matLin ((G * M).map (Int.castRingHom ℝ)) '' piCube d =
      matLin (G.map (Int.castRingHom ℝ)) '' (matLin (M.map (Int.castRingHom ℝ)) '' piCube d) := by
  ext y; simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨matLin (M.map (Int.castRingHom ℝ)) x, ⟨x, hx, rfl⟩, ?_⟩,
    fun ⟨_, ⟨x, hx, hwx⟩, hwy⟩ ↦ ⟨x, hx, ?_⟩⟩
  · rwa [← matLin_mul_apply, ← Matrix.map_mul]
  · rw [← hwy, ← hwx, ← matLin_mul_apply, ← Matrix.map_mul]

/-- Unimodular right-invariance `∫_{(G * M) Γ_π} f = ∫_{G Γ_π} f` for nonsingular `G`. -/
theorem setIntegral_matLin_mul_piCube_of_isUnimodularInt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G M : Matrix (Fin d) (Fin d) ℤ} (hG : G.det ≠ 0)
    (hM : IsUnimodularInt M) {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f)
    (hf_per : IsTwoPiPeriodic f) :
    ∫ t in matLin ((G * M).map (Int.castRingHom ℝ)) '' piCube d, f t =
      ∫ t in matLin (G.map (Int.castRingHom ℝ)) '' piCube d, f t := by
  let GR := G.map (Int.castRingHom ℝ)
  have hGR : GR.det ≠ 0 := det_map_intCast_ne_zero.mpr hG
  rw [matLin_mul_image_piCube G M, setIntegral_matLin_image_of_det_ne_zero GR hGR,
    setIntegral_matLin_image_of_det_ne_zero GR hGR]
  congr 1; obtain ⟨_, hS_meas, hS_bdd, huniq⟩ := isUnimodularInt_matLin_piCube_props hM
  exact setIntegral_partition_piCube hS_meas hS_bdd huniq
    (hf_cont.comp (matLin GR).continuous) (hf_per.comp_matLin_map G)

/-- Generator right-invariance `∫_{(G * M) Γ_π} f = ∫_{G Γ_π} f` for `M ∈ elemGenSet d`. -/
theorem setIntegral_matLin_mul_piCube_of_mem_elemGenSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G M : Matrix (Fin d) (Fin d) ℤ} (hG : G.det ≠ 0)
    (hM : M ∈ elemGenSet d) {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f)
    (hf_per : IsTwoPiPeriodic f) :
    ∫ t in matLin ((G * M).map (Int.castRingHom ℝ)) '' piCube d, f t =
      ∫ t in matLin (G.map (Int.castRingHom ℝ)) '' piCube d, f t :=
  setIntegral_matLin_mul_piCube_of_isUnimodularInt
    hG (elemGenSet_subset_unimodular M hM) hf_cont hf_per

/-- Invariance `∫_{M Γ_π} f = ∫_{Γ_π} f` for `M ∈ elemGenSet d` and continuous `2π`-periodic `f`. -/
theorem setIntegral_matLin_piCube_of_mem_elemGenSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Matrix (Fin d) (Fin d) ℤ} (hM : M ∈ elemGenSet d)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f) (hf_per : IsTwoPiPeriodic f) :
    ∫ t in matLin (M.map (Int.castRingHom ℝ)) '' piCube d, f t = ∫ t in piCube d, f t := by
  simpa [Matrix.map_one, matLin_one] using setIntegral_matLin_mul_piCube_of_mem_elemGenSet
    (by simp : (1 : Matrix (Fin d) (Fin d) ℤ).det ≠ 0) hM hf_cont hf_per

private lemma neZero_of_det_natAbs_eq_two {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det.natAbs = 2) :
    NeZero d := ⟨fun hd ↦ by
  subst hd; have h1 : A.det = 1 := Matrix.det_isEmpty; rw [h1] at hA; norm_num at hA⟩

private lemma setIntegral_doubleMat_piCube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin d) {g : EuclideanSpace ℝ (Fin d) → E} (hg_cont : Continuous g)
    (hg_per : IsTwoPiPeriodic g) :
    ∫ t in matLin ((doubleMat p).map (Int.castRingHom ℝ)) '' piCube d, g t =
      (2 : ℝ) • ∫ t in piCube d, g t := by
  let DR := (doubleMat p).map (Int.castRingHom ℝ)
  have hDR_det : DR.det ≠ 0 := by
    have hm := RingHom.map_det (Int.castRingHom ℝ) (doubleMat p); rw [RingHom.mapMatrix_apply] at hm
    change ((doubleMat p).map (Int.castRingHom ℝ)).det ≠ 0; rw [← hm, det_doubleMat]; norm_num
  have hDR_apply : ∀ x i, matLin DR x i = if i = p then 2 * x p else x i := fun x i ↦ by
    rw [matLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [show ∀ j, DR i j * x j = if j = i then (if i = p then (2 : ℝ) else 1) * x j else 0
      from fun j ↦ by
        simp only [DR, Matrix.map_apply, doubleMat_apply]
        by_cases hij : j = i
        · subst hij; by_cases hjp : j = p <;> simp [hjp]
        · simp [hij, Ne.symm hij]]
    refine (Fintype.sum_eq_single i fun j hj ↦ by simp [hj]).trans ?_
    by_cases hip : i = p <;> simp [hip]
  have hDR_mem : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ matLin DR '' piCube d ↔
      (∀ i ≠ p, -Real.pi ≤ y i ∧ y i < Real.pi) ∧ -(2 * Real.pi) ≤ y p ∧ y p < 2 * Real.pi :=
    fun y ↦ ⟨fun ⟨x, hx, hyx⟩ ↦ by
        subst hyx; rw [mem_piCube_iff] at hx; refine ⟨fun i hi ↦ ?_, ?_⟩
        · rw [hDR_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi]; exact hx i
        · rw [hDR_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact ⟨by linarith [(hx p).1], by linarith [(hx p).2]⟩,
      fun ⟨hoth, hy1, hy2⟩ ↦ ⟨WithLp.toLp 2 fun i ↦ if i = p then y p / 2 else y i,
        mem_piCube_iff.mpr fun i ↦ by
          by_cases hi : i = p
          · subst hi; simp only [↓reduceIte]; exact ⟨by linarith, by linarith⟩
          · simp only [hi, ↓reduceIte]; exact hoth i hi,
        by
          ext i; rw [hDR_apply]; by_cases hi : i = p
          · subst hi; simp; ring
          · simp [hi]⟩⟩
  have hpi_sub : piCube d ⊆ matLin DR '' piCube d := fun y hy ↦ (hDR_mem y).mpr
    ⟨fun i _ ↦ mem_piCube_iff.mp hy i, by linarith [(mem_piCube_iff.mp hy p).1, Real.pi_pos],
      by linarith [(mem_piCube_iff.mp hy p).2, Real.pi_pos]⟩
  let S₂ := (matLin DR '' piCube d) \ piCube d
  have hS₂_meas : MeasurableSet S₂ := by
    have hDR_meas : MeasurableSet (matLin DR '' piCube d) := by
      rw [show matLin DR '' piCube d = (⇑(matEquiv DR hDR_det)) '' piCube d by
        ext y; simp [matEquiv_apply]]
      exact (matEquiv DR hDR_det).toHomeomorph.toMeasurableEquiv.measurableEmbedding
        |>.measurableSet_image.mpr (measurableSet_piCube d)
    exact hDR_meas.diff (measurableSet_piCube d)
  have hS₂_bdd : Bornology.IsBounded S₂ :=
    (isBounded_matLin_image DR (isBounded_piCube d)).subset Set.sdiff_subset
  have huniq : ∀ z ∈ piCube d, ∃! m : Fin d → ℤ, z + (2 * Real.pi) • intVec m ∈ S₂ := by
    intro z hz; rw [mem_piCube_iff] at hz
    let m₀ : Fin d → ℤ := if 0 ≤ z p then -Pi.single p 1 else Pi.single p 1
    have hcoord : ∀ (m : Fin d → ℤ) (i : Fin d),
        (z + (2 * Real.pi) • intVec m) i = z i + 2 * Real.pi * (m i : ℝ) := fun m i ↦ by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply]
    have hm0_p : m₀ p = if 0 ≤ z p then -1 else 1 := by simp [m₀]; split_ifs <;> simp
    have hm0_ne : ∀ i ≠ p, m₀ i = 0 := fun i hi ↦ by simp [m₀]; split_ifs <;> simp [hi]
    refine ⟨m₀, ⟨(hDR_mem _).mpr ⟨fun i hi ↦ by rw [hcoord, hm0_ne i hi]; simp [hz i], by
        rw [hcoord, hm0_p]; split_ifs <;>
          · push_cast; constructor <;> linarith [(hz p).1, (hz p).2, Real.pi_pos]⟩, fun hmem ↦ by
        rw [mem_piCube_iff] at hmem; have hp := hmem p; rw [hcoord, hm0_p] at hp
        push_cast at hp; split_ifs at hp <;> linarith [(hz p).1, (hz p).2]⟩,
      fun m ⟨hm_img, hm_npi⟩ ↦ by
        obtain ⟨hoth, hm1, hm2⟩ := (hDR_mem _).mp hm_img; rw [hcoord] at hm1 hm2
        ext i; by_cases hi : i = p
        · subst hi; rw [hm0_p]
          have h0 : m i ≠ 0 := fun h0 ↦ hm_npi <| mem_piCube_iff.mpr fun j ↦ by
            by_cases hj : j = i
            · subst hj; rw [hcoord, h0]; simp only [Int.cast_zero, mul_zero, add_zero]; exact hz j
            · exact hoth j hj
          by_cases hzi : 0 ≤ z i
          · simp only [hzi, ↓reduceIte]
            have h1 : m i < 1 := by
              exact_mod_cast (by nlinarith [Real.pi_pos, (hz i).1, hm2] : (m i : ℝ) < 1)
            have h2 : -2 < m i := by
              exact_mod_cast (by nlinarith [Real.pi_pos, (hz i).2, hm1] : (-2 : ℝ) < m i)
            omega
          · simp only [hzi, ↓reduceIte]
            have h1 : m i < 2 := by
              exact_mod_cast (by nlinarith [Real.pi_pos, (hz i).1, hm2] : (m i : ℝ) < 2)
            have h2 : -1 < m i := by
              exact_mod_cast (by nlinarith [Real.pi_pos, (hz i).2, hm1] : (-1 : ℝ) < m i)
            omega
        · have h1 := hoth i hi; rw [hcoord] at h1
          have hlt : |2 * Real.pi * (m i : ℝ)| < 2 * Real.pi :=
            abs_lt.mpr ⟨by linarith [(hz i).2, h1.1], by linarith [(hz i).1, h1.2]⟩
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlt
          obtain ⟨a, b⟩ := abs_lt.mp (by nlinarith [Real.pi_pos] : |(m i : ℝ)| < 1)
          rw [hm0_ne i hi]
          have hza : -(1 : ℤ) < m i := by exact_mod_cast a
          have hzb : m i < 1 := by exact_mod_cast b
          omega⟩
  rw [← Set.union_sdiff_cancel hpi_sub, setIntegral_union disjoint_sdiff_self_right hS₂_meas
    (integrableOn_of_continuousOn_bounded (isBounded_piCube d) hg_cont)
    (integrableOn_of_continuousOn_bounded hS₂_bdd hg_cont),
    setIntegral_partition_piCube hS₂_meas hS₂_bdd huniq hg_cont hg_per, ← two_smul ℝ]

/-- For any integer matrix `A` with `|det A| = 2` and continuous `2π`-periodic `f`,
`∫_{A Γ_π} f = 2 • ∫_{Γ_π} f`. -/
theorem setIntegral_matLin_piCube_of_det_natAbs_eq_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det.natAbs = 2)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f) (hf_per : IsTwoPiPeriodic f) :
    ∫ t in matLin (A.map (Int.castRingHom ℝ)) '' piCube d, f t =
      (2 : ℝ) • ∫ t in piCube d, f t := by
  have : NeZero d := neZero_of_det_natAbs_eq_two hA
  obtain ⟨_, _, _, _, VL, UL, _, _, _, hVL, hUL, _, _, hA_eq⟩ := exists_det_two_factorizations A hA
  let V := VL.prod; let U := UL.prod; let p := lastFin d; let D := doubleMat p
  have hVu : IsUnimodularInt V :=
    isUnimodularInt_list_prod fun G hG ↦ elemGenSet_subset_unimodular G (hVL G hG)
  have hUu : IsUnimodularInt U :=
    isUnimodularInt_list_prod fun G hG ↦ elemGenSet_subset_unimodular G (hUL G hG)
  have hVD_det : (V * D).det ≠ 0 := by
    rw [Matrix.det_mul, det_doubleMat]; exact mul_ne_zero hVu.det_ne_zero (by norm_num)
  rw [hA_eq, setIntegral_matLin_mul_piCube_of_isUnimodularInt hVD_det hUu hf_cont hf_per]
  let VR := V.map (Int.castRingHom ℝ)
  have hVR_det : VR.det ≠ 0 := det_map_intCast_ne_zero.mpr hVu.det_ne_zero
  have hVR_abs : |VR.det| = 1 := by
    have hm := RingHom.map_det (Int.castRingHom ℝ) V; rw [RingHom.mapMatrix_apply] at hm
    change |(V.map (Int.castRingHom ℝ)).det| = 1; rw [← hm]
    rcases isUnimodularInt_iff_det.mp hVu with h | h <;> simp [h]
  rw [matLin_mul_image_piCube V D, setIntegral_matLin_image_of_det_ne_zero VR hVR_det,
    hVR_abs, one_smul]
  change ∫ t in matLin ((doubleMat p).map (Int.castRingHom ℝ)) '' piCube d, (f ∘ matLin VR) t =
    (2 : ℝ) • ∫ t in piCube d, f t
  rw [setIntegral_doubleMat_piCube p (hf_cont.comp (matLin VR).continuous)
    (hf_per.comp_matLin_map V)]
  have hV_pi' : ∫ t in matLin (V.map (Int.castRingHom ℝ)) '' piCube d, f t =
      ∫ t in piCube d, f t := by
    simpa [Matrix.map_one, matLin_one] using setIntegral_matLin_mul_piCube_of_isUnimodularInt
      (by simp : (1 : Matrix (Fin d) (Fin d) ℤ).det ≠ 0) hVu hf_cont hf_per
  rw [← hV_pi', setIntegral_matLin_image_of_det_ne_zero (V.map (Int.castRingHom ℝ)) hVR_det]
  dsimp only [VR] at hVR_abs; rw [hVR_abs, one_smul]; rfl
end PeriodicChangeOfVariables
end PeriodicIntegration

/-! ### 4. Spectral Contraction, Infinite-Product `g`, and `g, φ ∈ L²(ℝ^d)` (Section 7) -/

section ScalingFunctionL2
variable {d : ℕ}
/-- For any expansive real matrix `M`, `(M⁻¹) ^ j` decays exponentially in the Euclidean operator
norm: `∃ C > 0, ∃ r ∈ [0, 1), ∀ j, ‖matLin (M⁻¹ ^ j)‖ ≤ C * r ^ j`. -/
theorem exists_norm_inv_pow_le_of_isExpansive {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsExpansive) :
    ∃ (C r : ℝ), 0 < C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ j : ℕ, ‖matLin (M⁻¹ ^ j)‖ ≤ C * r ^ j := by
  by_cases hd : d = 0
  · subst hd; refine ⟨1, 0, one_pos, le_rfl, zero_lt_one, fun j ↦ ?_⟩
    have h0 : matLin (M⁻¹ ^ j) = 0 := Subsingleton.elim _ _; rw [h0]; simp
  have : NeZero d := ⟨hd⟩
  have : Nontrivial (EuclideanSpace ℂ (Fin d)) := ⟨⟨WithLp.toLp 2 (fun _ ↦ 0),
    WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v 0) h⟩⟩
  let MC := M.map (algebraMap ℝ ℂ); let B := M⁻¹.map (algebraMap ℝ ℂ)
  let eCLM := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) :
    Matrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)))
  let T := eCLM B; have hM_det : M.det ≠ 0 := hM.det_ne_zero
  have hMC_B : MC * B = 1 := by
    dsimp only [MC, B]; rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M
      (isUnit_iff_ne_zero.mpr hM_det), Matrix.map_one _ (map_zero _) (map_one _)]
  have hB_MC : B * MC = 1 := by
    dsimp only [MC, B]; rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M
      (isUnit_iff_ne_zero.mpr hM_det), Matrix.map_one _ (map_zero _) (map_one _)]
  have hB_det : B.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hB_MC
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact one_ne_zero h1.symm
  have hspec : ∀ μ ∈ spectrum ℂ T, ‖μ‖ < 1 := fun μ hμ ↦ by
    rw [spectrum.mem_iff] at hμ
    have hnot : ¬ IsUnit (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - B) := fun hu ↦ hμ <| by
      have huT := hu.map eCLM.toRingHom; change IsUnit (eCLM (μ • 1 - B)) at huT
      rw [map_sub, map_smul, map_one] at huT; rwa [← Algebra.algebraMap_eq_smul_one] at huT
    have hdet0 : (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - B).det = 0 := by
      by_contra hne; exact hnot ⟨⟨μ • 1 - B, (μ • 1 - B)⁻¹,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne),
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne)⟩, rfl⟩
    have hμ0 : μ ≠ 0 := fun h0 ↦ hB_det <| by
      rw [h0, zero_smul, zero_sub, Matrix.det_neg] at hdet0
      exact (mul_eq_zero.mp hdet0).resolve_left (pow_ne_zero _ (by norm_num))
    have hfac : MC * (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - B) =
        (-μ) • (μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) - MC) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hMC_B, smul_sub, smul_smul,
        show (-μ) * μ⁻¹ = -1 by field_simp [hμ0]]; simp [sub_eq_add_neg, add_comm]
    have hdet_mul := congrArg Matrix.det hfac
    rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_smul, Fintype.card_fin] at hdet_mul
    have hroot : MC.charpoly.IsRoot (μ⁻¹) := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly, show Matrix.scalar (Fin d) μ⁻¹ =
        μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]]
      exact (mul_eq_zero.mp hdet_mul.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hμ0))
    have hgt : 1 < ‖μ⁻¹‖ := Matrix.isExpansive_iff.mp hM μ⁻¹ hroot; rw [norm_inv] at hgt
    simpa only [inv_one] using (lt_inv_comm₀ zero_lt_one (norm_pos_iff.mpr hμ0)).mp hgt
  obtain ⟨z, hz_spec, hz_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  let r : ℝ := (‖z‖ + 1) / 2; have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hzn : ‖z‖ < 1 := hspec z hz_spec; have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hrad_lt : spectralRadius ℂ T < ENNReal.ofReal r := by
    rw [← hz_rad, ENNReal.ofReal_eq_coe_nnreal hr_pos.le, ENNReal.coe_lt_coe]
    change ‖z‖ < r; dsimp only [r]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T).eventually
      (isOpen_Iio.mem_nhds hrad_lt))
  let N := max N₀ 1; let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖T ^ k‖ / r ^ k
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖T ^ k‖ / r ^ k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le k)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have h1leC : 1 ≤ C := by dsimp only [C]; linarith
  have hT_pow : ∀ j : ℕ, ‖T ^ j‖ ≤ C * r ^ j := fun j ↦ by
    by_cases hj : j < N
    · have hdiv : ‖T ^ j‖ / r ^ j ≤ C := by
        have := Finset.single_le_sum (fun k _ ↦ div_nonneg (norm_nonneg (T ^ k))
          (pow_nonneg hr_pos.le k)) (Finset.mem_range.mpr hj)
        dsimp only [C]; linarith
      calc ‖T ^ j‖ = (‖T ^ j‖ / r ^ j) * r ^ j :=
            (div_mul_cancel₀ _ (pow_ne_zero j hr_pos.ne')).symm
        _ ≤ C * r ^ j := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hr_pos.le j)
    · have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlt := hN₀ j (le_trans (le_max_left N₀ 1) (Nat.le_of_not_lt hj))
      rw [ENNReal.ofReal_lt_ofReal_iff hr_pos] at hlt
      calc ‖T ^ j‖ = (‖T ^ j‖ ^ (1 / (j : ℝ))) ^ (j : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hj0, Real.rpow_one]
        _ ≤ r ^ (j : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le (Nat.cast_nonneg j)
        _ = 1 * r ^ j := by rw [Real.rpow_natCast, one_mul]
        _ ≤ C * r ^ j := mul_le_mul_of_nonneg_right h1leC (pow_nonneg hr_pos.le j)
  refine ⟨C, r, hC_pos, hr_pos.le, hr_lt, fun j ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le j)) fun x ↦ ?_⟩
  let xC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
  have hxC_norm : ‖xC‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.norm_sq_eq, xC, Complex.norm_real])
  have hTxC : (T ^ j) xC = WithLp.toLp 2 fun i ↦ ((matLin (M⁻¹ ^ j) x i : ℝ) : ℂ) := by
    rw [← map_pow eCLM B j, show B ^ j = (M⁻¹ ^ j).map (algebraMap ℝ ℂ) from
      ((RingHom.mapMatrix (algebraMap ℝ ℂ)).map_pow M⁻¹ j).symm]
    ext i; simp only [eCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Complex.coe_algebraMap, matLin_apply, xC]; push_cast; rfl
  calc ‖matLin (M⁻¹ ^ j) x‖ = ‖(T ^ j) xC‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          simp only [EuclideanSpace.norm_sq_eq, hTxC, Complex.norm_real])
    _ ≤ ‖T ^ j‖ * ‖xC‖ := (T ^ j).le_opNorm xC
    _ ≤ (C * r ^ j) * ‖x‖ := by
        rw [hxC_norm]; exact mul_le_mul_of_nonneg_right (hT_pow j) (norm_nonneg x)

private lemma matrix_map_pow_ofReal (B : Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, (B ^ k).map (algebraMap ℝ ℂ) = (B.map (algebraMap ℝ ℂ)) ^ k :=
  Nat.rec (by simp [Matrix.map_one]) fun _ ih ↦ by
    rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul

private lemma map_intCast_transpose_inv_eq {A : Matrix (Fin d) (Fin d) ℤ}
    (hdet : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0) :
    (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = ((Aᵀ.map (Int.castRingHom ℝ))⁻¹).map (algebraMap ℝ ℂ) := by
  have hmap : Aᵀ.map (Int.castRingHom ℂ) =
      (Aᵀ.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by ext i j; simp
  exact Matrix.inv_eq_right_inv (by
    rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.map_one _ (map_zero _) (map_one _)])

/-- The Fourier scaling function `g(z) = (2π)^{-d/2} ∏_{j=1}^∞ m₀(((Aᵀ)⁻¹)^j z)` on `ℂ^d`. -/
def scalingGComplex (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
    ∏' j : ℕ, filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z)

/-- The Fourier scaling function `g(ξ) = scalingGComplex A h (realToComplexVec ξ)` on `ℝ^d`. -/
def scalingG (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := scalingGComplex A h (realToComplexVec ξ)

private lemma norm_inv_pow_mulVec_le {M : Matrix (Fin d) (Fin d) ℝ}
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hbound : ∀ j, ‖matLin (M⁻¹ ^ j)‖ ≤ C * r ^ j)
    (j : ℕ) (z : Fin d → ℂ) :
    ‖((M⁻¹ ^ j).map (algebraMap ℝ ℂ)) *ᵥ z‖ ≤ (d : ℝ) * C * ‖z‖ * r ^ j := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_; rw [Matrix.mulVec, dotProduct]
  calc ‖∑ k : Fin d, (((M⁻¹ ^ j) i k : ℝ) : ℂ) * z k‖
      ≤ ∑ k : Fin d, ‖(((M⁻¹ ^ j) i k : ℝ) : ℂ) * z k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, (C * r ^ j) * ‖z‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Complex.norm_real]
        let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
        have hent : |(M⁻¹ ^ j) i k| ≤ C * r ^ j :=
          (show |(M⁻¹ ^ j) i k| = |(matLin (M⁻¹ ^ j) ek) i| by
            simp [ek, matLin_apply, Matrix.mulVec, dotProduct]) ▸
          (PiLp.norm_apply_le _ i).trans
            (((matLin (M⁻¹ ^ j)).le_opNorm ek).trans (by simpa [ek] using hbound j))
        exact mul_le_mul hent (norm_le_pi_norm z k) (norm_nonneg _)
          (mul_nonneg hC (pow_nonneg hr j))
    _ = (d : ℝ) * C * ‖z‖ * r ^ j := by simp; ring

private lemma norm_filterM0_sub_one_le {A : Matrix (Fin d) (Fin d) ℤ} {N₀ : ℕ}
    {h : (Fin d → ℤ) → ℂ} (hh : IsSupportedInCube N₀ h) (hlaw : IsFiniteLawtonSolution A h)
    {w : Fin d → ℂ} (hw : (d : ℝ) * (N₀ : ℝ) * ‖w‖ ≤ 1) :
    ‖filterM0 h w - 1‖ ≤
      ((Real.sqrt 2 : ℝ)⁻¹ * (cubeLattice d N₀).card) * (2 * ((d : ℝ) * N₀ * ‖w‖)) := by
  have hsum1 : ((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀, h n = 1 := by
    rw [← hh.tsum_eq_sum, hlaw.sum_eq_sqrt_two]
    exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne')
  rw [filterM0_eq_sum_cubeLattice hh, ← hsum1, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  rw [show ((cubeLattice d N₀).card : ℝ) * (2 * ((d : ℝ) * N₀ * ‖w‖)) =
      ∑ _ ∈ cubeLattice d N₀, (2 * ((d : ℝ) * N₀ * ‖w‖)) by simp]
  refine Finset.sum_le_sum fun n hn ↦ ?_; rw [← mul_sub_one, norm_mul]
  have hζ : ‖-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i‖ ≤ (d : ℝ) * N₀ * ‖w‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖∑ i : Fin d, (n i : ℂ) * w i‖ ≤ ∑ i : Fin d, ‖(n i : ℂ) * w i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, (N₀ : ℝ) * ‖w‖ := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨h1, h2⟩ := mem_cubeLattice_iff.mp hn i; rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul (by exact_mod_cast abs_le.mpr ⟨h1, h2⟩) (norm_le_pi_norm w i)
            (norm_nonneg _) (Nat.cast_nonneg N₀)
      _ = (d : ℝ) * N₀ * ‖w‖ := by simp; ring
  calc ‖h n‖ * ‖Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i) - 1‖
      ≤ 1 * (2 * ((d : ℝ) * N₀ * ‖w‖)) := mul_le_mul (hlaw.norm_le_one n)
        ((Complex.norm_exp_sub_one_le (hζ.trans hw)).trans
          (mul_le_mul_of_nonneg_left hζ (by norm_num))) (norm_nonneg _) zero_le_one
    _ = 2 * ((d : ℝ) * N₀ * ‖w‖) := one_mul _

private lemma hasProdUniformlyOn_scalingGComplex {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) (R : ℝ) :
    HasProdUniformlyOn
      (fun j z ↦ filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z))
      (fun z ↦ ∏' j : ℕ, filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z))
      (Metric.closedBall (0 : Fin d → ℂ) R) := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]; exact (isExpansive_transpose_iff _).mpr hAexp
  obtain ⟨C, r, hC, hr0, hr1, hbound⟩ := exists_norm_inv_pow_le_of_isExpansive hATexp
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  let AT := Aᵀ.map (Int.castRingHom ℝ); let B := AT⁻¹; let R' := max R 0
  have hBC : (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = B.map (algebraMap ℝ ℂ) :=
    map_intCast_transpose_inv_eq hATexp.det_ne_zero
  let M_const : ℝ :=
    (Real.sqrt 2)⁻¹ * (cubeLattice d N₀).card * (2 * ((d : ℝ) * N₀ * ((d : ℝ) * C * R')))
  let f : ℕ → (Fin d → ℂ) → ℂ :=
    fun j z ↦ filterM0 h (((B ^ (j + 1)).map (algebraMap ℝ ℂ)) *ᵥ z) - 1
  have hev : ∀ᶠ j in atTop, ∀ z ∈ Metric.closedBall (0 : Fin d → ℂ) R,
      ‖f j z‖ ≤ M_const * r ^ (j + 1) := by
    have htend : Tendsto (fun j : ℕ ↦ (d : ℝ) * N₀ * ((d : ℝ) * C * R') * r ^ (j + 1))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_add_atTop_nat 1)).const_mul ((d : ℝ) * N₀ * ((d : ℝ) * C * R'))
    filter_upwards [htend.eventually (Iic_mem_nhds zero_lt_one)] with j hj z hz
    have hmul : ‖((B ^ (j + 1)).map (algebraMap ℝ ℂ)) *ᵥ z‖ ≤ (d : ℝ) * C * R' * r ^ (j + 1) :=
      (norm_inv_pow_mulVec_le hC.le hr0 hbound (j + 1) z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0))
          (by positivity)) (pow_nonneg hr0 _))
    refine (norm_filterM0_sub_one_le hcube hlaw ((mul_le_mul_of_nonneg_left hmul
      (by positivity)).trans (by linarith [hj]))).trans ?_
    calc ((Real.sqrt 2)⁻¹ * (cubeLattice d N₀).card) *
          (2 * ((d : ℝ) * N₀ * ‖((B ^ (j + 1)).map (algebraMap ℝ ℂ)) *ᵥ z‖))
        ≤ ((Real.sqrt 2)⁻¹ * (cubeLattice d N₀).card) *
          (2 * ((d : ℝ) * N₀ * ((d : ℝ) * C * R' * r ^ (j + 1)))) := by gcongr
      _ = M_const * r ^ (j + 1) := by dsimp only [M_const]; ring
  have hp := ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left
    M_const |>.hasProdUniformlyOn_nat_one_add (isCompact_closedBall (0 : Fin d → ℂ) R) hev fun j ↦
      ((continuous_filterM0 hcube).comp (Matrix.mulVecLin
        ((B ^ (j + 1)).map (algebraMap ℝ ℂ))).toContinuousLinearMap.continuous
        |>.sub continuous_const).continuousOn
  simpa only [show ∀ j z, 1 + f j z = filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z)
    from fun j z ↦ by simp only [f, add_sub_cancel, hBC, matrix_map_pow_ofReal]] using hp

/-- `scalingGComplex A h` is an entire holomorphic function on `ℂ^d`. -/
theorem differentiable_scalingGComplex {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) : Differentiable ℂ (scalingGComplex A h) := fun z ↦ by
  let R := ‖z‖ + 1; let c : ℂ := ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
  have hunif : TendstoUniformlyOn
      (fun N w ↦ c * ∏ j ∈ Finset.range N,
        filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ w))
      (scalingGComplex A h) atTop (Metric.ball (0 : Fin d → ℂ) R) :=
    (((c • ContinuousLinearMap.id ℂ ℂ).uniformContinuous.comp_tendstoUniformlyOn
      ((hasProdUniformlyOn_scalingGComplex hAexp hlaw R).tendstoUniformlyOn_finsetRange.mono
        (Metric.ball_subset_closedBall :
          Metric.ball (0 : Fin d → ℂ) R ⊆ Metric.closedBall 0 R))).congr
      (Eventually.of_forall fun N w _ ↦ by simp [FunLike.coe_smul])).congr_right fun w _ ↦ by
        simp [scalingGComplex, c, FunLike.coe_smul]
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  have hdiff_prod : ∀ N : ℕ, Differentiable ℂ (fun w : Fin d → ℂ ↦ ∏ j ∈ Finset.range N,
      filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ w)) :=
    Nat.rec (by simp) fun N ih ↦ by
      simp_rw [Finset.prod_range_succ]
      exact ih.mul ((differentiable_filterM0 hcube).comp
        (Matrix.mulVecLin
          ((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (N + 1))).toContinuousLinearMap.differentiable)
  refine (hunif.differentiableOn (Eventually.of_forall fun N ↦
    ((hdiff_prod N).const_mul c).differentiableOn) Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp [R]))

theorem continuous_scalingGComplex {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hlaw : IsFiniteLawtonSolution A h) :
    Continuous (scalingGComplex A h) := (differentiable_scalingGComplex hAexp hlaw).continuous
theorem continuous_scalingG {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hlaw : IsFiniteLawtonSolution A h) :
    Continuous (scalingG A h) :=
  (continuous_scalingGComplex hAexp hlaw).comp continuous_realToComplexVec
theorem multipliable_scalingGComplex {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hlaw : IsFiniteLawtonSolution A h)
    (z : Fin d → ℂ) :
    Multipliable fun j : ℕ ↦ filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z) :=
  ⟨_, (hasProdUniformlyOn_scalingGComplex hAexp hlaw ‖z‖).hasProd (by simp)⟩

theorem norm_scalingG_le {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖scalingG A h ξ‖ ≤ (Real.sqrt (2 * Real.pi) ^ d)⁻¹ := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]; exact (isExpansive_transpose_iff _).mpr hAexp
  have hBC : (Aᵀ.map (Int.castRingHom ℂ))⁻¹ =
      ((Aᵀ.map (Int.castRingHom ℝ))⁻¹).map (algebraMap ℝ ℂ) :=
    map_intCast_transpose_inv_eq hATexp.det_ne_zero
  have hp := (multipliable_scalingGComplex hAexp hlaw (realToComplexVec ξ)).hasProd.tendsto_prod_nat
  refine le_of_tendsto (hp.const_mul _).norm (Eventually.of_forall fun N ↦ ?_)
  rw [norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), norm_prod]
  refine mul_le_of_le_one_right (by positivity)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_)
  rw [hBC, ← Matrix.map_pow, ← matLin_realToComplexVec]; exact norm_filterM0_le_one hpart hlaw _

private lemma lintegral_norm_scalingG_sq_le_one {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖scalingG A h ξ‖ ^ 2) ≤ 1 := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]; exact (isExpansive_transpose_iff _).mpr hAexp
  have hAT_det : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0 := hATexp.det_ne_zero
  have hAT_abs : |(Aᵀ.map (Int.castRingHom ℝ)).det| = 2 := by
    have hm := RingHom.map_det (Int.castRingHom ℝ) Aᵀ; rw [RingHom.mapMatrix_apply] at hm
    rw [← hm, Matrix.det_transpose]; rcases Int.natAbs_eq_iff.mp hAdet with h | h <;> simp [h]
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube; let AT := Aᵀ.map (Int.castRingHom ℝ); let B := AT⁻¹
  let m0Sq : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ‖filterM0 h (realToComplexVec ξ)‖ ^ 2
  have hm0Sq_cont : Continuous m0Sq := (continuous_filterM0_real hcube).norm.pow 2
  have hm0Sq_per : IsTwoPiPeriodic m0Sq := (isTwoPiPeriodic_filterM0 h).norm.pow 2
  let Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun J η ↦ ∏ m ∈ Finset.range J, m0Sq (matLin (AT ^ m) η)
  have hQ_cont : ∀ J, Continuous (Q J) := Nat.rec continuous_const fun J ih ↦ by
    simp only [Q, Finset.prod_range_succ]
    exact ih.mul (hm0Sq_cont.comp (matLin (AT ^ J)).continuous)
  have hQ_per : ∀ J, IsTwoPiPeriodic (Q J) := fun J ↦
    IsTwoPiPeriodic.finset_prod _ _ fun m _ ↦ by
      have hm : (Aᵀ ^ m).map (Int.castRingHom ℝ) = AT ^ m :=
        (RingHom.mapMatrix (Int.castRingHom ℝ)).map_pow Aᵀ m
      simpa only [hm] using hm0Sq_per.comp_matLin_map (Aᵀ ^ m)
  have hQ_step : ∀ J η, Q (J + 1) η = m0Sq η * Q J (matLin AT η) := fun J η ↦ by
    rw [show Q (J + 1) η = (∏ m ∈ Finset.range J, m0Sq (matLin (AT ^ (m + 1)) η)) *
        m0Sq (matLin (AT ^ 0) η) from Finset.prod_range_succ' _ J, pow_zero, matLin_one,
      ContinuousLinearMap.id_apply, mul_comm]
    exact congrArg (m0Sq η * ·) (Finset.prod_congr rfl fun m _ ↦ by rw [pow_succ, matLin_mul_apply])
  have hQ_shift : ∀ J u, Q J (matLin AT (u + Real.pi • intVec qA)) = Q J (matLin AT u) :=
    fun J u ↦ Finset.prod_congr rfl fun m _ ↦ by
      rw [← matLin_mul_apply, ← pow_succ, map_add]
      have hm : AT ^ (m + 1) = (Aᵀ ^ (m + 1)).map (Int.castRingHom ℝ) :=
        ((RingHom.mapMatrix (Int.castRingHom ℝ)).map_pow Aᵀ (m + 1)).symm
      choose k hk using even_transpose_pow_mulVec_qA hpart (Nat.succ_pos m)
      have hshift : matLin (AT ^ (m + 1)) (Real.pi • intVec qA) =
          Real.pi • intVec ((2 : ℤ) • k) := by
        rw [hm, map_smul, matLin_map_intVec, show (Aᵀ ^ (m + 1)) *ᵥ qA = (2 : ℤ) • k from
          funext fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linarith [hk i]]
      rw [hshift, hm0Sq_per.apply_add_pi_smul_two_smul, pow_succ, matLin_mul_apply]
  have hI_step : ∀ J, 2 * ∫ η in piCube d, Q (J + 1) η = ∫ η in piCube d, Q J η := fun J ↦ by
    have hshift_int : ∫ η in piCube d, Q (J + 1) η =
        ∫ u in piCube d, Q (J + 1) (u + Real.pi • intVec qA) := by
      rw [← setIntegral_vadd_piCube (Real.pi • intVec qA) (hQ_cont (J + 1)) (hQ_per (J + 1)),
        (measurePreserving_add_right volume (Real.pi • intVec qA)).setIntegral_image_emb
          (measurableEmbedding_addRight _) (Q (J + 1)) (piCube d)]
    have hA_step : 2 * ∫ η in piCube d, Q (J + 1) η = ∫ u in piCube d, Q J (matLin AT u) := by
      calc 2 * ∫ η in piCube d, Q (J + 1) η
          = (∫ η in piCube d, Q (J + 1) η) +
              ∫ u in piCube d, Q (J + 1) (u + Real.pi • intVec qA) := by rw [← hshift_int]; ring
        _ = ∫ u in piCube d, (Q (J + 1) u + Q (J + 1) (u + Real.pi • intVec qA)) :=
            (integral_add (integrableOn_of_continuousOn_bounded (isBounded_piCube d)
              (hQ_cont (J + 1))) (integrableOn_of_continuousOn_bounded (isBounded_piCube d)
              ((hQ_cont (J + 1)).comp (continuous_id.add
                (continuous_const : Continuous fun _ ↦ Real.pi • intVec qA))))).symm
        _ = ∫ u in piCube d, Q J (matLin AT u) :=
            setIntegral_congr_fun (measurableSet_piCube d) fun u _ ↦ by
              rw [hQ_step, hQ_step, hQ_shift, ← add_mul,
                norm_filterM0_sq_add_shift_eq_one hpart hlaw u, one_mul]
    have hB_step := setIntegral_matLin_image_of_det_ne_zero AT hAT_det (piCube d) (Q J)
    rw [hAT_abs] at hB_step
    have hC := setIntegral_matLin_piCube_of_det_natAbs_eq_two (A := Aᵀ) (by simpa using hAdet)
      (hQ_cont J) (hQ_per J)
    simp only [smul_eq_mul] at hB_step hC; linarith
  have hI_pow : ∀ J, 2 ^ J * ∫ η in piCube d, Q J η = (2 * Real.pi) ^ d := Nat.rec (by
    simp only [pow_zero, one_mul, Q, Finset.range_zero, Finset.prod_empty,
      setIntegral_const, smul_eq_mul, mul_one]
    rw [Measure.real_def, volume_piCube, ENNReal.toReal_ofReal (by positivity)]) fun J ih ↦ by
    calc 2 ^ (J + 1) * ∫ η in piCube d, Q (J + 1) η
        = 2 ^ J * (2 * ∫ η in piCube d, Q (J + 1) η) := by ring
      _ = 2 ^ J * ∫ η in piCube d, Q J η := by rw [hI_step J]
      _ = (2 * Real.pi) ^ d := ih
  let P_fun : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun J x ↦ ∏ j ∈ Finset.range J, m0Sq (matLin (B ^ (j + 1)) x)
  have hP_cont : ∀ J, Continuous (P_fun J) := Nat.rec continuous_const fun J ih ↦ by
    simp only [P_fun, Finset.prod_range_succ]
    exact ih.mul (hm0Sq_cont.comp (matLin (B ^ (J + 1))).continuous)
  let M_fun : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun J x ↦ ((matLin (AT ^ J)) '' piCube d).indicator (P_fun J) x
  have hAT_pow_det : ∀ J, (AT ^ J).det ≠ 0 :=
    fun J ↦ by rw [Matrix.det_pow]; exact pow_ne_zero J hAT_det
  have hAT_pow_meas : ∀ J, MeasurableSet (matLin (AT ^ J) '' piCube d) := fun J ↦ by
    rw [show matLin (AT ^ J) '' piCube d = (⇑(matEquiv (AT ^ J) (hAT_pow_det J))) '' piCube d by
      ext y; simp [matEquiv_apply]]
    exact (matEquiv (AT ^ J) (hAT_pow_det J)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      |>.measurableSet_image.mpr (measurableSet_piCube d)
  have hM_int : ∀ J, ∫ x, M_fun J x = (2 * Real.pi) ^ d := fun J ↦ by
    rw [integral_indicator (hAT_pow_meas J),
      setIntegral_matLin_image_of_det_ne_zero _ (hAT_pow_det J),
      show |(AT ^ J).det| = (2 : ℝ) ^ J by rw [Matrix.det_pow, abs_pow, hAT_abs], smul_eq_mul]
    simp_rw [show ∀ η, P_fun J (matLin (AT ^ J) η) = Q J η from fun η ↦ by
      symm; dsimp only [Q, P_fun]
      rw [← Finset.prod_range_reflect (fun m ↦ m0Sq (matLin (AT ^ m) η)) J]
      refine Finset.prod_congr rfl fun j hj ↦ ?_; have hj_lt : j < J := Finset.mem_range.mp hj
      rw [← matLin_mul_apply]
      have hBAT : B * AT = 1 := Matrix.nonsing_inv_mul AT (isUnit_iff_ne_zero.mpr hAT_det)
      have hBAT_pow : ∀ k : ℕ, B ^ k * AT ^ k = 1 := Nat.rec (by simp) fun k ih ↦ by
        rw [pow_succ, pow_succ', mul_assoc (B ^ k), ← mul_assoc B, hBAT, one_mul, ih]
      rw [show B ^ (j + 1) * AT ^ J = AT ^ (J - 1 - j) by
        conv_lhs => rhs; rw [show J = (j + 1) + (J - 1 - j) by omega, pow_add]
        rw [← mul_assoc, hBAT_pow (j + 1), one_mul]]]; exact hI_pow J
  have hM_meas : ∀ J, Measurable (M_fun J) :=
    fun J ↦ (hP_cont J).measurable.indicator (hAT_pow_meas J)
  have hM_lint : ∀ J, ∫⁻ x, ENNReal.ofReal (M_fun J x) = ENNReal.ofReal ((2 * Real.pi) ^ d) :=
    fun J ↦ by
      have hint_M : Integrable (M_fun J) volume := (integrable_indicator_iff (hAT_pow_meas J)).mpr
        (integrableOn_of_continuousOn_bounded
          (isBounded_matLin_image (AT ^ J) (isBounded_piCube d)) (hP_cont J))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_M (Eventually.of_forall fun x ↦
        Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) x), hM_int J]
  obtain ⟨C, r, hC, hr0, hr1, hbound⟩ := exists_norm_inv_pow_le_of_isExpansive hATexp
  have hBC : (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = B.map (algebraMap ℝ ℂ) :=
    map_intCast_transpose_inv_eq hAT_det
  have hATB_pow : ∀ J : ℕ, AT ^ J * B ^ J = 1 := Nat.rec (by simp) fun J ih ↦ by
    rw [pow_succ', pow_succ, mul_assoc AT, ← mul_assoc (AT ^ J), ih, one_mul,
      Matrix.mul_nonsing_inv AT (isUnit_iff_ne_zero.mpr hAT_det)]
  have hM_tend : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Tendsto (fun J ↦ ENNReal.ofReal (M_fun J ξ)) atTop
        (𝓝 (ENNReal.ofReal ((2 * Real.pi) ^ d * ‖scalingG A h ξ‖ ^ 2))) := fun ξ ↦ by
    have hev_mem : ∀ᶠ J in atTop, ξ ∈ matLin (AT ^ J) '' piCube d := by
      have htend0 : Tendsto (fun J : ℕ ↦ C * ‖ξ‖ * r ^ J) atTop (𝓝 0) := by
        rw [← mul_zero (C * ‖ξ‖)]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * ‖ξ‖)
      filter_upwards [htend0.eventually (Iio_mem_nhds Real.pi_pos)] with J hJ
      refine ⟨matLin (B ^ J) ξ, ball_zero_pi_subset_piCube d ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖matLin (B ^ J) ξ‖ ≤ ‖matLin (B ^ J)‖ * ‖ξ‖ := (matLin (B ^ J)).le_opNorm ξ
          _ ≤ (C * r ^ J) * ‖ξ‖ := mul_le_mul_of_nonneg_right (hbound J) (norm_nonneg ξ)
          _ < Real.pi := by linarith
      · rw [← matLin_mul_apply, hATB_pow J, matLin_one, ContinuousLinearMap.id_apply]
    have hp :=
      (multipliable_scalingGComplex hAexp hlaw (realToComplexVec ξ)).hasProd.tendsto_prod_nat
    have heq_fn : (fun J ↦ P_fun J ξ) = fun J ↦ ‖∏ j ∈ Finset.range J,
        filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ realToComplexVec ξ)‖ ^ 2 := by
      ext J; dsimp only [P_fun, m0Sq]
      simp_rw [hBC, ← matrix_map_pow_ofReal B, ← matLin_realToComplexVec]
      rw [norm_prod, Finset.prod_pow]
    have hsc_sq : (2 * Real.pi) ^ d * ‖scalingG A h ξ‖ ^ 2 = ‖∏' j : ℕ,
        filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ realToComplexVec ξ)‖ ^ 2 := by
      simp only [scalingG, scalingGComplex, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), mul_pow, inv_pow]
      have hsq : (Real.sqrt (2 * Real.pi) ^ d) ^ 2 = (2 * Real.pi) ^ d := by
        rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      rw [hsq, mul_pow]
      field_simp [pow_ne_zero d (by positivity : (2 : ℝ) ≠ 0), pow_ne_zero d Real.pi_ne_zero]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by rw [heq_fn, hsc_sq]; exact (hp.norm).pow 2 :
        Tendsto (fun J ↦ P_fun J ξ) atTop (𝓝 ((2 * Real.pi) ^ d * ‖scalingG A h ξ‖ ^ 2)))).congr'
      (hev_mem.mono fun J hJ ↦ congrArg ENNReal.ofReal (Set.indicator_of_mem hJ _).symm)
  have hfatou :=
    lintegral_liminf_le (μ := volume) (u := (atTop : Filter ℕ)) (fun J ↦ (hM_meas J).ennreal_ofReal)
  have hlhs : (∫⁻ ξ, liminf (fun J : ℕ ↦ ENNReal.ofReal (M_fun J ξ)) atTop) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ ξ, ENNReal.ofReal (‖scalingG A h ξ‖ ^ 2) := by
    rw [lintegral_congr fun ξ ↦ (hM_tend ξ).liminf_eq,
      lintegral_congr fun ξ ↦ ENNReal.ofReal_mul (by positivity)]
    exact lintegral_const_mul _
      (((continuous_scalingG hAexp hlaw).measurable.norm.pow_const 2).ennreal_ofReal)
  rw [hlhs, show liminf (fun J : ℕ ↦ ∫⁻ x, ENNReal.ofReal (M_fun J x)) atTop =
      ENNReal.ofReal ((2 * Real.pi) ^ d) by simp_rw [hM_lint]; exact liminf_const _] at hfatou
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos two_pos Real.pi_pos) d)).ne'
    ENNReal.ofReal_ne_top).mp (by simpa only [mul_one] using hfatou)

private lemma eLpNorm_scalingG_le_one {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    eLpNorm (scalingG A h) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤ 1 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
    (continuous_scalingG hAexp hlaw).aestronglyMeasurable, ENNReal.toReal_ofNat]
  have hle1 : ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖scalingG A h ξ‖ₑ ^ (2 : ℝ) ≤ 1 := by
    refine (lintegral_congr fun ξ ↦ ?_).trans_le
      (lintegral_norm_scalingG_sq_le_one hAexp hAdet hpart hlaw)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  simpa [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hle1 (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Square-integrability and `L²` norm bound `∫ ξ, ‖scalingG A h ξ‖ ^ 2 ≤ 1` for `scalingG A h`. -/
theorem integral_norm_scalingG_sq_le_one {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    MemLp (scalingG A h) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖scalingG A h ξ‖ ^ 2 ≤ 1 := by
  have hmem : MemLp (scalingG A h) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (eLpNorm_scalingG_le_one hAexp hAdet hpart hlaw).trans_lt ENNReal.one_lt_top
  refine ⟨hmem, (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simpa using lintegral_norm_scalingG_sq_le_one hAexp hAdet hpart hlaw

/-- Membership `scalingG A h ∈ L²(ℝ^d)` for an expansive determinant-`±2` Lawton filter. -/
theorem memLp_scalingG {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    MemLp (scalingG A h) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (integral_norm_scalingG_sq_le_one hAexp hAdet hpart hlaw).1

/-- `scalingG A h` packaged as an element of `L2Space d`. -/
def scalingGL2 {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) : L2Space d :=
  (memLp_scalingG hAexp hAdet hpart hlaw).toLp (scalingG A h)

/-- The scaling function `φ = 𝓕⁻¹ g ∈ L²(ℝ^d)`. -/
def scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) : L2Space d :=
  (fourierL2 d).symm (scalingGL2 hAexp hAdet hpart hlaw)

@[simp] theorem fourierL2_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    fourierL2 d (scalingPhi hAexp hAdet hpart hlaw) = scalingGL2 hAexp hAdet hpart hlaw :=
  (fourierL2 d).apply_symm_apply _

theorem norm_scalingPhi_le_one {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : ‖scalingPhi hAexp hAdet hpart hlaw‖ ≤ 1 := by
  rw [scalingPhi, LinearIsometryEquiv.norm_map, scalingGL2, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using eLpNorm_scalingG_le_one hAexp hAdet hpart hlaw)
end ScalingFunctionL2
end Papers.arxiv_1608_00208
