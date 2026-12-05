module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Gaohang Yu, Yisheng Song, Yi Xu, and Zefeng Yu, "Spectral projected gradient
methods for generalized tensor eigenvalue complementarity problem",
arXiv:1601.01738v1 (2016-01-07), https://arxiv.org/abs/1601.01738v1.
Original paper copyright (c) 2016 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, examples, and proofs
translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import Papers.arxiv_1601_01738.CurvilinearSPG

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 4 Benchmark Examples 1–6 (`lines 408–698`)

Formalization of all six benchmark tensor examples from Section 4 of Yu–Song–Xu–Yu
(`arXiv:1601.01738v1`, `lines 415–600`), verifying their symmetry and structural properties,
Pareto Z- and H-eigenvalue bounds matching Tables 1–3 and Section 4.2, and global convergence
of `SPG1` (`spg1Seq`) and `SPG2` (`spg2Seq`) on every benchmark instance:

1. **Example 1 (`ex1Tensor`, `lines 415–423`, Kofidis–Regalia [KR02])**: symmetric order-4
   dimension-3 non-diagonal non-strictly-copositive tensor with Rayleigh quotient at Table 1's
   eigenvector `[0.2678, 0.6446, 0.7161]` in `(0.3632, 0.3634)`, largest Pareto Z-eigenvalue
   `> 0.3632`, and global convergence of both `SPG1` and `SPG2`.
2. **Example 2 (`ex2Tensor`, `lines 466–467`)**: order-4 diagonal copositive (non-strictly
   copositive) tensor `a_{iiii} = (i.1 : ℝ) / (i.1 + 1)` with exact greatest Pareto Z-eigenvalue
   `((n - 1 : ℕ) : ℝ) / n` (`4 / 5 = 0.8` when `n = 5`, Table 2) and global `SPG1`/`SPG2`
   convergence.
3. **Example 3 (`ex3RawTensor`, `ex3Tensor`, `lines 487–495`)**: symmetrization of the 9-entry
   sparse tensor via `symmetrize`, closed-form 9-term homogeneous form, evaluated
   Rayleigh values matching both Table 3 solutions (`1.2048` and `1.0040`), `1.204 < lam_max`,
   and global `SPG1`/`SPG2` convergence.
4. **Examples 4–6 (`ex4Tensor`, `ex5Tensor`, `ex6Tensor`, `lines 587–599`, Nie–Wang [NW14])**:
   symmetric order-4 rank-1 trigonometric and harmonic additive tensors (`sumAddTensor`) with
   Pareto H-eigenvalue lower bounds (`0.9 < lam_max`, `32 < lam_max`, `25.65 < lam_max`) and
   global `SPG1`/`SPG2` convergence at `n = 5`.

## Main declarations

- `ex1Tensor`, `ex1Tensor_isSymmetric`,
  `ex1Tensor_not_isDiagonal_and_not_isStrictlyCopositive`,
  `ex1Tensor_pareto_bound_and_spg`.
- `ex2Tensor`, `ex2Tensor_isSymmetric`, `ex2Tensor_isDiagonal`,
  `ex2Tensor_isCopositive`, `ex2Tensor_basis_isParetoZEigenpair`,
  `ex2Tensor_isGreatest_teicpEigenvalueSet`, `ex2Tensor_spg_convergence`.
- `ex3RawTensor`, `ex3Tensor`, `ex3Tensor_isSymmetric`,
  `ex3RawTensor_not_isSymmetric`, `ex3Tensor_pareto_bound_and_spg`.
- `sumAddTensor`, `sumAddTensor_isSymmetric`,
  `homogForm_sumAddTensor`.
- `ex4Tensor`, `ex4Tensor_isSymmetric`,
  `ex4Tensor_pareto_H_bound_and_spg`.
- `ex5Tensor`, `ex5Tensor_isSymmetric`,
  `ex5Tensor_pareto_H_bound_and_spg`.
- `ex6Tensor`, `ex6Tensor_isSymmetric`,
  `ex6Tensor_pareto_H_bound_and_spg`.

## Source correspondence

* `ProjectedGradientmethods.tex` (Section 4, `lines 408–698`):
  - Example 1 (`lines 415–423`, Table 1 `lines 450–463`) -> `ex1Tensor`,
    `ex1Tensor_isSymmetric`, `ex1Tensor_not_isDiagonal_and_not_isStrictlyCopositive`,
    `ex1Tensor_pareto_bound_and_spg`.
  - Example 2 (`lines 466–467`, Table 2 `lines 469–482`) -> `ex2Tensor`,
    `ex2Tensor_isSymmetric`, `ex2Tensor_isDiagonal`, `ex2Tensor_isCopositive`,
    `ex2Tensor_basis_isParetoZEigenpair`, `ex2Tensor_isGreatest_teicpEigenvalueSet`,
    `ex2Tensor_spg_convergence`.
  - Example 3 (`lines 487–495`, Table 3 `lines 545–560`) -> `ex3RawTensor`, `ex3Tensor`,
    `ex3Tensor_isSymmetric`, `ex3RawTensor_not_isSymmetric`, `ex3Tensor_pareto_bound_and_spg`.
  - Example 4 (`lines 587–588`, `line 670`) -> `ex4Tensor`, `ex4Tensor_isSymmetric`,
    `ex4Tensor_pareto_H_bound_and_spg`.
  - Example 5 (`lines 592–593`, `line 675`) -> `sumAddTensor`, `ex5Tensor`,
    `ex5Tensor_isSymmetric`, `ex5Tensor_pareto_H_bound_and_spg`.
  - Example 6 (`lines 598–599`, `line 678`) -> `ex6Tensor`, `ex6Tensor_isSymmetric`,
    `ex6Tensor_pareto_H_bound_and_spg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

open CubicTensor

namespace Papers.arxiv_1601_01738

section Helpers

private lemma rayleigh_le_sSup_of_nonzero {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hB_sc : B.IsStrictlyCopositive) (u : Fin n → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_ne : u ≠ 0) :
    rayleigh A B u ≤
      sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) ''
        nonnegUnitSphere n) := by
  have hunorm_pos : 0 < ‖WithLp.toLp 2 u‖ := norm_pos_iff.mpr fun h0 ↦
    hu_ne (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h0)
  let un : EuclideanSpace ℝ (Fin n) := (‖WithLp.toLp 2 u‖)⁻¹ • WithLp.toLp 2 u
  have hun_mem : un ∈ nonnegUnitSphere n := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hunorm_pos.le) (hu_nn i), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm_pos.le),
      inv_mul_cancel₀ hunorm_pos.ne']
  rw [← rayleigh_smul A B (inv_ne_zero hunorm_pos.ne') u]
  refine le_csSup ?_ ⟨un, hun_mem, rfl⟩
  have hcomp := isCompact_nonnegUnitSphere n
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp)
      (nonnegUnitSphere n) :=
    (continuousOn_rayleigh_euclidean A B).mono fun y hy ↦
      (hB_sc y.ofLp (mem_nonnegUnitSphere_iff.mp hy).1 fun h0 ↦
        (ne_zero_of_mem_nonnegUnitSphere hy)
          (PiLp.ext fun i ↦ congrFun h0 i)).ne'
  exact (hcomp.image_of_continuousOn hcont).bddAbove

private lemma spg1_and_spg2_converge {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive)
    {ρ β_min β_max β₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max) (hβ₀ : β₀ ∈ Set.Icc β_min β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rayleigh A B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad A B y.ofLp)
    (∃ x₁ ∈ nonnegUnitSphere n, ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
      Tendsto (fun j ↦ (spg1Seq f g ρ β_min β_max x₀ β₀ (φ₁ j)).1) atTop (nhds x₁) ∧
      IsTEiCPSolution A B (rayleigh A B x₁.ofLp) x₁.ofLp ∧
      rayleigh A B x₁.ofLp ∈ teicpEigenvalueSet A B ∧
      Tendsto (fun k ↦ rayleigh A B (spg1Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
        atTop (nhds (rayleigh A B x₁.ofLp))) ∧
    (∃ x₂ ∈ nonnegUnitSphere n, ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
      Tendsto (fun j ↦ (spg2Seq f g ρ β_min β_max x₀ β₀ (φ₂ j)).1) atTop (nhds x₂) ∧
      IsTEiCPSolution A B (rayleigh A B x₂.ofLp) x₂.ofLp ∧
      rayleigh A B x₂.ofLp ∈ teicpEigenvalueSet A B ∧
      Tendsto (fun k ↦ rayleigh A B (spg2Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
        atTop (nhds (rayleigh A B x₂.ofLp))) := by
  have h1 := rayleigh_spg1_global_convergence hm hA hB hB_sc hρ0 hρ1 hβ_pos hβ_le hx₀ hβ₀
  have h2 := rayleigh_spg2_global_convergence hm hA hB hB_sc hρ0 hβ_pos hβ_le hx₀ hβ₀
  obtain ⟨x₁, _, φ₁, hφ₁, hlim₁⟩ := h1.2.2
  obtain ⟨hx₁_mem, hx₁_sol, hlam₁_mem, hfull₁⟩ := h1.2.1 hφ₁ hlim₁
  obtain ⟨x₂, _, φ₂, hφ₂, hlim₂⟩ := h2.2.2
  obtain ⟨hx₂_mem, hx₂_sol, hlam₂_mem, hfull₂⟩ := h2.2.1 hφ₂ hlim₂
  exact ⟨⟨x₁, hx₁_mem, φ₁, hφ₁, hlim₁, hx₁_sol, hlam₁_mem, hfull₁⟩,
    ⟨x₂, hx₂_mem, φ₂, hφ₂, hlim₂, hx₂_sol, hlam₂_mem, hfull₂⟩⟩

private lemma isSymmetric_identity_four (n : ℕ) :
    (identity 4 n : CubicTensor 4 n ℝ).IsSymmetric :=
  (isDiagonal_identity 4 n).isSymmetric

private lemma isPosDef_identity_four (n : ℕ) :
    (identity 4 n : CubicTensor 4 n ℝ).IsPosDef :=
  isPosDef_identity (by decide) (by decide)

private lemma homogForm_identity_four (n : ℕ) (x : Fin n → ℝ) :
    (identity 4 n : CubicTensor 4 n ℝ).homogForm x = ∑ i : Fin n, x i ^ 4 := by
  rw [identity_def, homogForm_diagonal (by decide)]
  simp

end Helpers

/-! ### Section 1: Pareto Z-Eigenvalue Examples 1–3 (`lines 415–560`) -/

section ZExamples

/-- Symmetric order-4 dimension-3 Kofidis–Regalia test tensor defined by its 15 unordered
index-multiplicity entries. -/
noncomputable def ex1Tensor : CubicTensor 4 3 ℝ := fun idx ↦
  match countModeIdx idx 0, countModeIdx idx 1 with
  | 4, 0 => 2883 / 10000
  | 3, 1 => -31 / 10000
  | 3, 0 => 1973 / 10000
  | 2, 2 => -2485 / 10000
  | 2, 1 => -2939 / 10000
  | 2, 0 => 3847 / 10000
  | 1, 3 => 2972 / 10000
  | 1, 2 => 1862 / 10000
  | 1, 1 => 919 / 10000
  | 1, 0 => -3619 / 10000
  | 0, 4 => 1241 / 10000
  | 0, 3 => -3420 / 10000
  | 0, 2 => 2127 / 10000
  | 0, 1 => 2727 / 10000
  | _, _ => -3054 / 10000

/-- `ex1Tensor` is symmetric (`A ∈ S^{[4, 3]}`). -/
theorem ex1Tensor_isSymmetric : ex1Tensor.IsSymmetric := fun _ _ ↦ by simp [ex1Tensor]

/-- `ex1Tensor` is non-diagonal and not strictly copositive (`a_{3333} = -0.3054 < 0`). -/
theorem ex1Tensor_not_isDiagonal_and_not_isStrictlyCopositive :
    ¬ ex1Tensor.IsDiagonal ∧ ¬ ex1Tensor.IsStrictlyCopositive := by
  refine ⟨fun hdiag ↦ ?_, fun hsc ↦ ?_⟩
  · let idx : Fin 4 → Fin 3 := fun k ↦ if k = 0 then 1 else 0
    have h0 := (isDiagonal_iff ex1Tensor).mp hdiag idx 0 1 (by decide)
    have hc0 : countModeIdx idx 0 = 3 := by rw [countModeIdx_def]; simp [idx, Fin.sum_univ_four]
    have hc1 : countModeIdx idx 1 = 1 := by rw [countModeIdx_def]; simp [idx]
    simp [ex1Tensor, hc0, hc1] at h0
  · have hpos := hsc (Pi.single (2 : Fin 3) 1)
      (fun i ↦ by by_cases h : i = 2 <;> simp [h])
      (fun h0 ↦ by have := congrFun h0 2; simp at this)
    have hhom : ex1Tensor.homogForm (Pi.single (2 : Fin 3) 1) = -3054 / 10000 := by
      rw [homogForm_def, Finset.sum_eq_single (fun _ : Fin 4 ↦ (2 : Fin 3))]
      · have hc0 : countModeIdx (fun _ : Fin 4 ↦ (2 : Fin 3)) 0 = 0 := by
          rw [countModeIdx_def]; simp
        have hc1 : countModeIdx (fun _ : Fin 4 ↦ (2 : Fin 3)) 1 = 0 := by
          rw [countModeIdx_def]; simp
        simp [ex1Tensor, hc0, hc1]
      · intro idx _ hne
        have ⟨k, hk⟩ : ∃ k : Fin 4, idx k ≠ 2 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hk]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith

private lemma homogForm_ex1Tensor_eq (x : Fin 3 → ℝ) :
    ex1Tensor.homogForm x =
      (2883 / 10000) * x 0 ^ 4 + 4 * (-31 / 10000) * x 0 ^ 3 * x 1 +
      4 * (1973 / 10000) * x 0 ^ 3 * x 2 + 6 * (-2485 / 10000) * x 0 ^ 2 * x 1 ^ 2 +
      12 * (-2939 / 10000) * x 0 ^ 2 * x 1 * x 2 + 6 * (3847 / 10000) * x 0 ^ 2 * x 2 ^ 2 +
      4 * (2972 / 10000) * x 0 * x 1 ^ 3 + 12 * (1862 / 10000) * x 0 * x 1 ^ 2 * x 2 +
      12 * (919 / 10000) * x 0 * x 1 * x 2 ^ 2 + 4 * (-3619 / 10000) * x 0 * x 2 ^ 3 +
      (1241 / 10000) * x 1 ^ 4 + 4 * (-3420 / 10000) * x 1 ^ 3 * x 2 +
      6 * (2127 / 10000) * x 1 ^ 2 * x 2 ^ 2 + 4 * (2727 / 10000) * x 1 * x 2 ^ 3 +
      (-3054 / 10000) * x 2 ^ 4 := by
  let e4 : (Fin 4 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
    ⟨fun f ↦ (f 0, f 1, f 2, f 3), fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2],
     fun f ↦ funext fun k ↦ by fin_cases k <;> rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  rw [homogForm_def, ← Equiv.sum_comp e4.symm]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, e4, Equiv.coe_fn_symm_mk,
    Fin.prod_univ_four, ex1Tensor, countModeIdx_def, Fin.sum_univ_four]
  norm_num
  ring

/-- For `(ex1Tensor, cpzIdentityTensor 4 3)`, `rayleigh` at `![0.2678, 0.6446, 0.7161]` lies
in `(0.3632, 0.3634)`, proving existence of a greatest Pareto Z-eigenvalue `lam_max > 0.3632`,
and global convergence of `SPG1` and `SPG2` from every `x₀ ∈ nonnegUnitSphere 3`. -/
theorem ex1Tensor_pareto_bound_and_spg {ρ β_min β_max β₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let B := cpzIdentityTensor 4 3
    let u : Fin 3 → ℝ := ![2678 / 10000, 6446 / 10000, 7161 / 10000]
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ rayleigh ex1Tensor B y.ofLp
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad ex1Tensor B y.ofLp)
    (3632 / 10000 < rayleigh ex1Tensor B u ∧ rayleigh ex1Tensor B u < 3634 / 10000) ∧
    (∃ lam_max : ℝ, IsGreatest (teicpEigenvalueSet ex1Tensor B) lam_max ∧ 3632 / 10000 < lam_max) ∧
    (∀ x₀ ∈ nonnegUnitSphere 3,
      (∃ x₁ ∈ nonnegUnitSphere 3, ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
        Tendsto (fun j ↦ (spg1Seq f g ρ β_min β_max x₀ β₀ (φ₁ j)).1) atTop (nhds x₁) ∧
        IsTEiCPSolution ex1Tensor B (rayleigh ex1Tensor B x₁.ofLp) x₁.ofLp ∧
        rayleigh ex1Tensor B x₁.ofLp ∈ teicpEigenvalueSet ex1Tensor B ∧
        Tendsto (fun k ↦ rayleigh ex1Tensor B (spg1Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh ex1Tensor B x₁.ofLp))) ∧
      (∃ x₂ ∈ nonnegUnitSphere 3, ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
        Tendsto (fun j ↦ (spg2Seq f g ρ β_min β_max x₀ β₀ (φ₂ j)).1) atTop (nhds x₂) ∧
        IsTEiCPSolution ex1Tensor B (rayleigh ex1Tensor B x₂.ofLp) x₂.ofLp ∧
        rayleigh ex1Tensor B x₂.ofLp ∈ teicpEigenvalueSet ex1Tensor B ∧
        Tendsto (fun k ↦ rayleigh ex1Tensor B (spg2Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh ex1Tensor B x₂.ofLp)))) := by
  dsimp only
  set B := cpzIdentityTensor 4 3
  have hB_sym : B.IsSymmetric := isSymmetric_cpzIdentityTensor 4 3
  have hB_sc : B.IsStrictlyCopositive :=
    isStrictlyCopositive_cpzIdentityTensor (by decide) (by decide)
  let u : Fin 3 → ℝ := ![2678 / 10000, 6446 / 10000, 7161 / 10000]
  have hray_val : 3632 / 10000 < rayleigh ex1Tensor B u ∧
      rayleigh ex1Tensor B u < 3634 / 10000 := by
    rw [rayleigh_def, homogForm_ex1Tensor_eq, homogForm_cpzIdentityTensor (by decide)]
    simp only [u, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    constructor <;> norm_num
  have hsup := isGreatest_teicpEigenvalueSet_sSup_rayleigh (by decide) (by decide)
    ex1Tensor_isSymmetric hB_sym hB_sc
  have hle_sup := rayleigh_le_sSup_of_nonzero (A := ex1Tensor) hB_sc u
    (fun i ↦ by fin_cases i <;> norm_num [u]) (fun h0 ↦ by simpa [u] using congrFun h0 0)
  refine ⟨hray_val, ⟨_, hsup, lt_of_lt_of_le hray_val.1 hle_sup⟩, fun x₀ hx₀ ↦
    spg1_and_spg2_converge (by decide) ex1Tensor_isSymmetric hB_sym hB_sc hρ0 hρ1 hβ_pos hβ_le
      hβ₀ hx₀⟩

/-- Diagonal order-4 dimension-`n` tensor with entries `a_{iiii} = (i.1 : ℝ) / (i.1 + 1)`. -/
noncomputable def ex2Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  diagonal fun i : Fin n ↦ (i.1 : ℝ) / (i.1 + 1)

/-- `ex2Tensor n` is symmetric for every `n`. -/
theorem ex2Tensor_isSymmetric (n : ℕ) : (ex2Tensor n).IsSymmetric :=
  (isDiagonal_diagonal _).isSymmetric

/-- `ex2Tensor n` is diagonal for every `n`. -/
theorem ex2Tensor_isDiagonal (n : ℕ) : (ex2Tensor n).IsDiagonal :=
  isDiagonal_diagonal _

/-- `ex2Tensor n` is copositive, and fails strict copositivity whenever `1 ≤ n` (`a_{1111} = 0`). -/
theorem ex2Tensor_isCopositive (n : ℕ) :
    (ex2Tensor n).IsCopositive ∧ (1 ≤ n → ¬ (ex2Tensor n).IsStrictlyCopositive) := by
  refine ⟨?_, fun hn hsc ↦ ?_⟩
  · rw [ex2Tensor, isCopositive_diagonal_iff (by decide)]
    intro i; positivity
  · rw [ex2Tensor, isStrictlyCopositive_diagonal_iff (by decide)] at hsc
    have h0 := hsc ⟨0, hn⟩
    simp at h0

/-- For every `i : Fin n`, `((i.1 : ℝ) / (i.1 + 1), Pi.single i 1)` is a Pareto Z-eigenpair of
`ex2Tensor n`. -/
theorem ex2Tensor_basis_isParetoZEigenpair {n : ℕ} (i : Fin n) :
    IsParetoZEigenpair (ex2Tensor n) ((i.1 : ℝ) / (i.1 + 1)) (Pi.single i (1 : ℝ)) := by
  have hi_mem : Pi.single i (1 : ℝ) ∈ l2UnitSphere n := by
    rw [mem_l2UnitSphere_iff]
    simp [dotProduct, Pi.single_apply]
  have hvec : (ex2Tensor n).vecContract (Pi.single i (1 : ℝ)) =
      ((i.1 : ℝ) / (i.1 + 1)) • Pi.single i (1 : ℝ) := by
    funext j
    rw [ex2Tensor, vecContract_diagonal (by decide)]
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  refine (isParetoZEigenpair_iff_of_mem_l2UnitSphere (by decide) (by decide) _ _ hi_mem).mpr
    ⟨fun j ↦ by by_cases hj : j = i <;> simp [hj], fun j ↦ ?_, ?_⟩
  · rw [hvec, sub_self]; simp
  · rw [hvec, sub_self, dotProduct_zero]

/-- For every `1 ≤ n`, `((n - 1 : ℕ) : ℝ) / n` is the exact greatest Pareto Z-eigenvalue of
`(ex2Tensor n, cpzIdentityTensor 4 n)` (so `4 / 5 = 0.8` when `n = 5`). -/
theorem ex2Tensor_isGreatest_teicpEigenvalueSet {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (teicpEigenvalueSet (ex2Tensor n) (cpzIdentityTensor 4 n))
      (((n - 1 : ℕ) : ℝ) / n) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hcast : (((n - 1 : ℕ) : ℝ) / n) = (last.1 : ℝ) / (last.1 + 1) := by
    have h1 : (last.1 : ℝ) + 1 = n := by
      dsimp [last]; exact_mod_cast Nat.sub_add_cancel hn
    rw [h1]
  refine ⟨⟨Pi.single last 1, hcast.symm ▸ ex2Tensor_basis_isParetoZEigenpair last⟩, ?_⟩
  rintro lam ⟨x, hx_sol⟩
  have hB_sc := isStrictlyCopositive_cpzIdentityTensor (m := 4) (n := n) (by decide) (by decide)
  have hBx_pos : 0 < (cpzIdentityTensor 4 n).homogForm x :=
    hB_sc x hx_sol.nonneg hx_sol.ne_zero
  rw [hx_sol.eq_div_of_homogForm_ne_zero (by decide) hBx_pos.ne', div_le_iff₀ hBx_pos,
    ex2Tensor, homogForm_diagonal (by decide), homogForm_cpzIdentityTensor (by decide)]
  have hle_last : ∀ i : Fin n, (i.1 : ℝ) / (i.1 + 1) ≤ ((n - 1 : ℕ) : ℝ) / n := fun i ↦ by
    have hi_le : i.1 ≤ n - 1 := Nat.le_pred_of_lt i.isLt
    have hi_le' : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le
    have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg i.1]
  have hsum1 : ∑ i : Fin n, ((i.1 : ℝ) / (i.1 + 1)) * x i ^ 4 ≤
      (((n - 1 : ℕ) : ℝ) / n) * ∑ i : Fin n, x i ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hle_last i) (by positivity)
  have hsum_pow4_le : ∑ i : Fin n, x i ^ 4 ≤ (x ⬝ᵥ x) ^ 2 := by
    have h4 : ∑ i : Fin n, (x i ^ 2) ^ 2 ≤ (∑ i : Fin n, x i ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : Fin n ↦ x i ^ 2) (fun i _ ↦ sq_nonneg _)
    have hpow : ∀ i : Fin n, x i ^ 4 = (x i ^ 2) ^ 2 := fun i ↦ by ring
    have hdot : x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by simp [dotProduct, sq]
    simpa [hpow, hdot] using h4
  have hmax_nn : 0 ≤ (((n - 1 : ℕ) : ℝ) / n) := by positivity
  calc ∑ i : Fin n, ((i.1 : ℝ) / (i.1 + 1)) * x i ^ 4
      ≤ (((n - 1 : ℕ) : ℝ) / n) * ∑ i : Fin n, x i ^ 4 := hsum1
    _ ≤ (((n - 1 : ℕ) : ℝ) / n) * (x ⬝ᵥ x) ^ 2 := mul_le_mul_of_nonneg_left hsum_pow4_le hmax_nn

/-- Global convergence of both `SPG1` and `SPG2` for `(ex2Tensor n, cpzIdentityTensor 4 n)` in
every dimension `n`. -/
theorem ex2Tensor_spg_convergence (n : ℕ) {ρ β_min β_max β₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let B := cpzIdentityTensor 4 n
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rayleigh (ex2Tensor n) B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad (ex2Tensor n) B y.ofLp)
    ∀ x₀ ∈ nonnegUnitSphere n,
      (∃ x₁ ∈ nonnegUnitSphere n, ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
        Tendsto (fun j ↦ (spg1Seq f g ρ β_min β_max x₀ β₀ (φ₁ j)).1) atTop (nhds x₁) ∧
        IsTEiCPSolution (ex2Tensor n) B (rayleigh (ex2Tensor n) B x₁.ofLp) x₁.ofLp ∧
        rayleigh (ex2Tensor n) B x₁.ofLp ∈ teicpEigenvalueSet (ex2Tensor n) B ∧
        Tendsto (fun k ↦ rayleigh (ex2Tensor n) B (spg1Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex2Tensor n) B x₁.ofLp))) ∧
      (∃ x₂ ∈ nonnegUnitSphere n, ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
        Tendsto (fun j ↦ (spg2Seq f g ρ β_min β_max x₀ β₀ (φ₂ j)).1) atTop (nhds x₂) ∧
        IsTEiCPSolution (ex2Tensor n) B (rayleigh (ex2Tensor n) B x₂.ofLp) x₂.ofLp ∧
        rayleigh (ex2Tensor n) B x₂.ofLp ∈ teicpEigenvalueSet (ex2Tensor n) B ∧
        Tendsto (fun k ↦ rayleigh (ex2Tensor n) B (spg2Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex2Tensor n) B x₂.ofLp))) := fun x₀ hx₀ ↦
  spg1_and_spg2_converge (by decide) (ex2Tensor_isSymmetric n)
    (isSymmetric_cpzIdentityTensor 4 n)
    (isStrictlyCopositive_cpzIdentityTensor (by decide) (by decide))
    hρ0 hρ1 hβ_pos hβ_le hβ₀ hx₀

/-- Unsymmetrized 9-entry sparse order-4 dimension-3 benchmark tensor before symmetrization. -/
noncomputable def ex3RawTensor : CubicTensor 4 3 ℝ := fun idx ↦
  if idx = ![0, 0, 0, 0] then 100397 / 100000
  else if idx = ![1, 1, 1, 1] then 99397 / 100000
  else if idx = ![2, 2, 2, 2] then 100207 / 100000
  else if idx = ![0, 1, 1, 1] then 401 / 100000
  else if idx = ![1, 0, 0, 0] then 788 / 100000
  else if idx = ![2, 0, 0, 0] then 1 / 100000
  else if idx = ![2, 1, 1, 1] then 5 / 100000
  else if idx = ![0, 2, 2, 2] then 99603 / 100000
  else if idx = ![1, 2, 2, 2] then 100400 / 100000
  else 0

/-- Mode symmetrization `symmetrize ex3RawTensor` of `ex3RawTensor`. -/
noncomputable def ex3Tensor : CubicTensor 4 3 ℝ := symmetrize ex3RawTensor

/-- `ex3Tensor` is symmetric (`A ∈ S^{[4, 3]}`). -/
theorem ex3Tensor_isSymmetric : ex3Tensor.IsSymmetric :=
  isSymmetric_symmetrize ex3RawTensor

/-- `ex3RawTensor` itself is not symmetric before symmetrization. -/
theorem ex3RawTensor_not_isSymmetric : ¬ ex3RawTensor.IsSymmetric := by
  intro hsym
  have h := hsym (Equiv.swap (0 : Fin 4) 1) ![0, 1, 1, 1]
  have h1 : (![0, 1, 1, 1] ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = ![1, 0, 1, 1] := by
    funext k; fin_cases k <;> rfl
  have h2 : ex3RawTensor ![1, 0, 1, 1] = ex3RawTensor ![0, 1, 1, 1] := by
    simpa [h1] using h
  norm_num [ex3RawTensor] at h2

/-- Closed-form 9-term homogeneous form of `ex3Tensor` via `homogForm_symmetrize`. -/
theorem homogForm_ex3Tensor_eq (x : Fin 3 → ℝ) :
    ex3Tensor.homogForm x =
      (100397 / 100000) * x 0 ^ 4 + (99397 / 100000) * x 1 ^ 4 +
      (100207 / 100000) * x 2 ^ 4 + (401 / 100000) * x 0 * x 1 ^ 3 +
      (788 / 100000) * x 1 * x 0 ^ 3 + (1 / 100000) * x 2 * x 0 ^ 3 +
      (5 / 100000) * x 2 * x 1 ^ 3 + (99603 / 100000) * x 0 * x 2 ^ 3 +
      (100400 / 100000) * x 1 * x 2 ^ 3 := by
  rw [ex3Tensor, homogForm_symmetrize, homogForm_def]
  let S : Finset (Fin 4 → Fin 3) :=
    {![0, 0, 0, 0], ![1, 1, 1, 1], ![2, 2, 2, 2], ![0, 1, 1, 1], ![1, 0, 0, 0],
     ![2, 0, 0, 0], ![2, 1, 1, 1], ![0, 2, 2, 2], ![1, 2, 2, 2]}
  have hsub : (∑ idx : Fin 4 → Fin 3, ex3RawTensor idx * ∏ k : Fin 4, x (idx k)) =
      ∑ idx ∈ S, ex3RawTensor idx * ∏ k : Fin 4, x (idx k) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun idx _ hmem ↦ ?_).symm
    have h0 : ex3RawTensor idx = 0 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      simp [ex3RawTensor, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1,
        hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.2]
    rw [h0, zero_mul]
  rw [hsub]
  simp only [S, Fin.prod_univ_four, ex3RawTensor]
  norm_num
  ring

/-- For `(ex3Tensor, cpzIdentityTensor 4 3)`, `rayleigh` at `![0.1905, 0.1920, 0.9627]` lies
in `(1.204, 1.205)`, at `![1, 0.0020, 2.72e-6]` lies in `(1.0039, 1.0041)`, proving
`1.204 < lam_max` in `teicpEigenvalueSet ex3Tensor (cpzIdentityTensor 4 3)`, and both `SPG1`
and `SPG2` converge globally. -/
theorem ex3Tensor_pareto_bound_and_spg {ρ β_min β_max β₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let B := cpzIdentityTensor 4 3
    let uSpg : Fin 3 → ℝ := ![1905 / 10000, 1920 / 10000, 9627 / 10000]
    let uSpp : Fin 3 → ℝ := ![1, 20 / 10000, 272 / 100000000]
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ rayleigh ex3Tensor B y.ofLp
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad ex3Tensor B y.ofLp)
    (1204 / 1000 < rayleigh ex3Tensor B uSpg ∧ rayleigh ex3Tensor B uSpg < 1205 / 1000) ∧
    (10039 / 10000 < rayleigh ex3Tensor B uSpp ∧ rayleigh ex3Tensor B uSpp < 10041 / 10000) ∧
    (∃ lam_max : ℝ, IsGreatest (teicpEigenvalueSet ex3Tensor B) lam_max ∧ 1204 / 1000 < lam_max) ∧
    (∀ x₀ ∈ nonnegUnitSphere 3,
      (∃ x₁ ∈ nonnegUnitSphere 3, ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
        Tendsto (fun j ↦ (spg1Seq f g ρ β_min β_max x₀ β₀ (φ₁ j)).1) atTop (nhds x₁) ∧
        IsTEiCPSolution ex3Tensor B (rayleigh ex3Tensor B x₁.ofLp) x₁.ofLp ∧
        rayleigh ex3Tensor B x₁.ofLp ∈ teicpEigenvalueSet ex3Tensor B ∧
        Tendsto (fun k ↦ rayleigh ex3Tensor B (spg1Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh ex3Tensor B x₁.ofLp))) ∧
      (∃ x₂ ∈ nonnegUnitSphere 3, ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
        Tendsto (fun j ↦ (spg2Seq f g ρ β_min β_max x₀ β₀ (φ₂ j)).1) atTop (nhds x₂) ∧
        IsTEiCPSolution ex3Tensor B (rayleigh ex3Tensor B x₂.ofLp) x₂.ofLp ∧
        rayleigh ex3Tensor B x₂.ofLp ∈ teicpEigenvalueSet ex3Tensor B ∧
        Tendsto (fun k ↦ rayleigh ex3Tensor B (spg2Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh ex3Tensor B x₂.ofLp)))) := by
  dsimp only
  set B := cpzIdentityTensor 4 3
  have hB_sym : B.IsSymmetric := isSymmetric_cpzIdentityTensor 4 3
  have hB_sc : B.IsStrictlyCopositive :=
    isStrictlyCopositive_cpzIdentityTensor (by decide) (by decide)
  let uSpg : Fin 3 → ℝ := ![1905 / 10000, 1920 / 10000, 9627 / 10000]
  let uSpp : Fin 3 → ℝ := ![1, 20 / 10000, 272 / 100000000]
  have hray_spg : 1204 / 1000 < rayleigh ex3Tensor B uSpg ∧
      rayleigh ex3Tensor B uSpg < 1205 / 1000 := by
    rw [rayleigh_def, homogForm_ex3Tensor_eq, homogForm_cpzIdentityTensor (by decide)]
    simp only [uSpg, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    constructor <;> norm_num
  have hray_spp : 10039 / 10000 < rayleigh ex3Tensor B uSpp ∧
      rayleigh ex3Tensor B uSpp < 10041 / 10000 := by
    rw [rayleigh_def, homogForm_ex3Tensor_eq, homogForm_cpzIdentityTensor (by decide)]
    simp only [uSpp, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    constructor <;> norm_num
  have hsup := isGreatest_teicpEigenvalueSet_sSup_rayleigh (by decide) (by decide)
    ex3Tensor_isSymmetric hB_sym hB_sc
  have hle_sup := rayleigh_le_sSup_of_nonzero (A := ex3Tensor) hB_sc uSpg
    (fun i ↦ by fin_cases i <;> norm_num [uSpg]) (fun h0 ↦ by simpa [uSpg] using congrFun h0 0)
  refine ⟨hray_spg, hray_spp, ⟨_, hsup, lt_of_lt_of_le hray_spg.1 hle_sup⟩, fun x₀ hx₀ ↦
    spg1_and_spg2_converge (by decide) ex3Tensor_isSymmetric hB_sym hB_sc hρ0 hρ1 hβ_pos hβ_le
      hβ₀ hx₀⟩

end ZExamples

/-! ### Section 2: Pareto H-Eigenvalue Examples 4–6 (`lines 587–679`) -/

section HExamples

/-- Symmetric additive rank-1 order-4 tensor `(sumAddTensor c)_{ijkl} = c_i + c_j + c_k + c_l`. -/
def sumAddTensor {n : ℕ} (c : Fin n → ℝ) : CubicTensor 4 n ℝ :=
  fun idx ↦ c (idx 0) + c (idx 1) + c (idx 2) + c (idx 3)

/-- `sumAddTensor c` is symmetric for any coefficient vector `c : Fin n → ℝ`. -/
theorem sumAddTensor_isSymmetric {n : ℕ} (c : Fin n → ℝ) : (sumAddTensor c).IsSymmetric := by
  intro π idx
  have hsum : (∑ k : Fin 4, c (idx (π k))) = ∑ k : Fin 4, c (idx k) :=
    Equiv.sum_comp π (fun k ↦ c (idx k))
  simpa [sumAddTensor, Fin.sum_univ_four, add_assoc] using hsum

/-- Exact closed-form homogeneous polynomial `(sumAddTensor c).homogForm x =`
`4 * (c ⬝ᵥ x) * (∑ i, x i)^3`. -/
theorem homogForm_sumAddTensor {n : ℕ} (c x : Fin n → ℝ) :
    (sumAddTensor c).homogForm x = 4 * (c ⬝ᵥ x) * (∑ i : Fin n, x i) ^ 3 := by
  rw [homogForm_def]
  have hsplit : (∑ idx : Fin 4 → Fin n, sumAddTensor c idx * ∏ k : Fin 4, x (idx k)) =
      ∑ k : Fin 4, ∑ idx : Fin 4 → Fin n, c (idx k) * ∏ j : Fin 4, x (idx j) := by
    simp only [sumAddTensor, Fin.sum_univ_four, add_mul, Finset.sum_add_distrib]
  rw [hsplit]
  have hk_term (k : Fin 4) :
      (∑ idx : Fin 4 → Fin n, c (idx k) * ∏ j : Fin 4, x (idx j)) =
        (c ⬝ᵥ x) * (∑ i : Fin n, x i) ^ 3 := by
    let f : Fin 4 → Fin n → ℝ := fun j i ↦ if j = k then c i * x i else x i
    have hprod_f : ∀ idx : Fin 4 → Fin n,
        c (idx k) * ∏ j : Fin 4, x (idx j) = ∏ j : Fin 4, f j (idx j) := fun idx ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (idx j)) (Finset.mem_univ k)]
      have hfk : f k (idx k) = c (idx k) * x (idx k) := by simp [f]
      have hrest : ∏ j ∈ Finset.univ.erase k, f j (idx j) =
          ∏ j ∈ Finset.univ.erase k, x (idx j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [f, (Finset.mem_erase.mp hj).1]
      rw [hfk, hrest, mul_assoc]
    simp_rw [hprod_f]
    rw [show (∑ idx : Fin 4 → Fin n, ∏ j : Fin 4, f j (idx j)) =
        ∏ j : Fin 4, ∑ i : Fin n, f j i by
      simpa [Fintype.piFinset_univ] using (Fintype.prod_sum f).symm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hsumk : ∑ i : Fin n, f k i = c ⬝ᵥ x := by simp [f, dotProduct]
    have hrest : ∏ j ∈ Finset.univ.erase k, ∑ i : Fin n, f j i = (∑ i : Fin n, x i) ^ 3 := by
      have hconst : ∏ j ∈ Finset.univ.erase k, ∑ i : Fin n, f j i =
          ∏ _j ∈ Finset.univ.erase k, ∑ i : Fin n, x i :=
        Finset.prod_congr rfl fun j hj ↦ by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [f, (Finset.mem_erase.mp hj).1]
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
    rw [hsumk, hrest]
  simp_rw [hk_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Symmetric order-4 trigonometric tensor `a_{ijkl} = sin((i+1) + (j+1) + (k+1) + (l+1))`. -/
noncomputable def ex4Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  fun idx ↦ Real.sin ((idx 0).1 + (idx 1).1 + (idx 2).1 + (idx 3).1 + 4 : ℕ)

/-- `ex4Tensor n` is symmetric for every `n`. -/
theorem ex4Tensor_isSymmetric (n : ℕ) : (ex4Tensor n).IsSymmetric := by
  intro π idx
  have hsum : (∑ k : Fin 4, (idx (π k)).1) = ∑ k : Fin 4, (idx k).1 :=
    Equiv.sum_comp π (fun k ↦ (idx k).1)
  simp only [Fin.sum_univ_four] at hsum
  have heq : (idx (π 0)).1 + (idx (π 1)).1 + (idx (π 2)).1 + (idx (π 3)).1 + 4 =
      (idx 0).1 + (idx 1).1 + (idx 2).1 + (idx 3).1 + 4 := by
    omega
  simp [ex4Tensor, heq]

/-- For `(ex4Tensor 5, identity 4 5)`, there exists a greatest Pareto H-eigenvalue
`lam_max > 0.9` and both `SPG1` and `SPG2` converge globally. -/
theorem ex4Tensor_pareto_H_bound_and_spg {ρ β_min β_max β₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let B : CubicTensor 4 5 ℝ := identity 4 5
    let f : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ rayleigh (ex4Tensor 5) B y.ofLp
    let g : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad (ex4Tensor 5) B y.ofLp)
    (∃ lam_max : ℝ, IsGreatest (teicpEigenvalueSet (ex4Tensor 5) B) lam_max ∧ 9 / 10 < lam_max) ∧
    (∀ x₀ ∈ nonnegUnitSphere 5,
      (∃ x₁ ∈ nonnegUnitSphere 5, ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
        Tendsto (fun j ↦ (spg1Seq f g ρ β_min β_max x₀ β₀ (φ₁ j)).1) atTop (nhds x₁) ∧
        IsTEiCPSolution (ex4Tensor 5) B (rayleigh (ex4Tensor 5) B x₁.ofLp) x₁.ofLp ∧
        rayleigh (ex4Tensor 5) B x₁.ofLp ∈ teicpEigenvalueSet (ex4Tensor 5) B ∧
        Tendsto (fun k ↦ rayleigh (ex4Tensor 5) B (spg1Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex4Tensor 5) B x₁.ofLp))) ∧
      (∃ x₂ ∈ nonnegUnitSphere 5, ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
        Tendsto (fun j ↦ (spg2Seq f g ρ β_min β_max x₀ β₀ (φ₂ j)).1) atTop (nhds x₂) ∧
        IsTEiCPSolution (ex4Tensor 5) B (rayleigh (ex4Tensor 5) B x₂.ofLp) x₂.ofLp ∧
        rayleigh (ex4Tensor 5) B x₂.ofLp ∈ teicpEigenvalueSet (ex4Tensor 5) B ∧
        Tendsto (fun k ↦ rayleigh (ex4Tensor 5) B (spg2Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex4Tensor 5) B x₂.ofLp)))) := by
  dsimp only
  set B : CubicTensor 4 5 ℝ := identity 4 5
  have hB_sym : B.IsSymmetric := isSymmetric_identity_four 5
  have hB_sc : B.IsStrictlyCopositive := (isPosDef_identity_four 5).isStrictlyCopositive
  have hsup := isGreatest_teicpEigenvalueSet_sSup_rayleigh (by decide) (by decide)
    (ex4Tensor_isSymmetric 5) hB_sym hB_sc
  let e1 : Fin 5 → ℝ := Pi.single (1 : Fin 5) (1 : ℝ)
  have hsin8 : (9 : ℝ) / 10 < Real.sin 8 := by
    have h8 : Real.sin 8 = Real.sin (3 * Real.pi - 8) := by
      calc Real.sin 8 = -Real.sin (8 - Real.pi) := by rw [Real.sin_sub_pi]; ring
        _ = Real.sin (-(8 - Real.pi)) := (Real.sin_neg _).symm
        _ = Real.sin (Real.pi - 8 + 2 * Real.pi) := by
            rw [Real.sin_add_two_pi]; ring_nf
        _ = Real.sin (3 * Real.pi - 8) := by ring_nf
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hx_pos : 0 < 3 * Real.pi - 8 := by linarith
    have hx_lt : 3 * Real.pi - 8 < Real.pi / 2 := by linarith
    have hjor := Real.mul_lt_sin hx_pos hx_lt
    have hlow : (9 : ℝ) / 10 < 2 / Real.pi * (3 * Real.pi - 8) := by
      have hdiv : (2 / 3.1416 : ℝ) < 2 / Real.pi :=
        div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_hi
      have hmul : (2 / 3.1416 : ℝ) * (3 * 3.1415 - 8) < 2 / Real.pi * (3 * Real.pi - 8) :=
        mul_lt_mul' hdiv.le (by linarith) (by norm_num) (by positivity)
      linarith [hmul, show (9 : ℝ) / 10 < (2 / 3.1416) * (3 * 3.1415 - 8) by norm_num]
    linarith [h8, hjor, hlow]
  have hray_e1 : rayleigh (ex4Tensor 5) B e1 = Real.sin 8 := by
    have hB1 : B.homogForm e1 = 1 := by
      dsimp only [B]; rw [homogForm_identity_four, Fin.sum_univ_five]; simp [e1]
    have hA1 : (ex4Tensor 5).homogForm e1 = Real.sin 8 := by
      rw [homogForm_def, Finset.sum_eq_single (fun _ : Fin 4 ↦ (1 : Fin 5))]
      · norm_num [ex4Tensor, e1]
      · intro idx _ hne
        have ⟨k, hk⟩ : ∃ k : Fin 4, idx k ≠ 1 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [e1, Pi.single_eq_of_ne hk]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [rayleigh_def, hA1, hB1, div_one]
  have hle_sup := rayleigh_le_sSup_of_nonzero (A := ex4Tensor 5) hB_sc e1
    (fun i ↦ by by_cases h : i = 1 <;> simp [e1, h])
    (fun h0 ↦ by have := congrFun h0 1; simp [e1] at this)
  refine ⟨⟨_, hsup, lt_of_lt_of_le (hray_e1 ▸ hsin8) hle_sup⟩, fun x₀ hx₀ ↦
    spg1_and_spg2_converge (by decide) (ex4Tensor_isSymmetric 5) hB_sym hB_sc hρ0 hρ1
      hβ_pos hβ_le hβ₀ hx₀⟩

/-- Symmetric order-4 additive tangent tensor
`a_{ijkl} = tan(i+1) + tan(j+1) + tan(k+1) + tan(l+1)`. -/
noncomputable def ex5Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  sumAddTensor fun i : Fin n ↦ Real.tan (i.1 + 1 : ℕ)

/-- `ex5Tensor n` is symmetric for every `n`. -/
theorem ex5Tensor_isSymmetric (n : ℕ) : (ex5Tensor n).IsSymmetric :=
  sumAddTensor_isSymmetric _

/-- For `(ex5Tensor 5, identity 4 5)`, there exists a greatest Pareto H-eigenvalue `lam_max > 32`
and both `SPG1` and `SPG2` converge globally. -/
theorem ex5Tensor_pareto_H_bound_and_spg {ρ β_min β_max β₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let B : CubicTensor 4 5 ℝ := identity 4 5
    let f : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ rayleigh (ex5Tensor 5) B y.ofLp
    let g : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad (ex5Tensor 5) B y.ofLp)
    (∃ lam_max : ℝ, IsGreatest (teicpEigenvalueSet (ex5Tensor 5) B) lam_max ∧ 32 < lam_max) ∧
    (∀ x₀ ∈ nonnegUnitSphere 5,
      (∃ x₁ ∈ nonnegUnitSphere 5, ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
        Tendsto (fun j ↦ (spg1Seq f g ρ β_min β_max x₀ β₀ (φ₁ j)).1) atTop (nhds x₁) ∧
        IsTEiCPSolution (ex5Tensor 5) B (rayleigh (ex5Tensor 5) B x₁.ofLp) x₁.ofLp ∧
        rayleigh (ex5Tensor 5) B x₁.ofLp ∈ teicpEigenvalueSet (ex5Tensor 5) B ∧
        Tendsto (fun k ↦ rayleigh (ex5Tensor 5) B (spg1Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex5Tensor 5) B x₁.ofLp))) ∧
      (∃ x₂ ∈ nonnegUnitSphere 5, ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
        Tendsto (fun j ↦ (spg2Seq f g ρ β_min β_max x₀ β₀ (φ₂ j)).1) atTop (nhds x₂) ∧
        IsTEiCPSolution (ex5Tensor 5) B (rayleigh (ex5Tensor 5) B x₂.ofLp) x₂.ofLp ∧
        rayleigh (ex5Tensor 5) B x₂.ofLp ∈ teicpEigenvalueSet (ex5Tensor 5) B ∧
        Tendsto (fun k ↦ rayleigh (ex5Tensor 5) B (spg2Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex5Tensor 5) B x₂.ofLp)))) := by
  dsimp only
  set B : CubicTensor 4 5 ℝ := identity 4 5
  have hB_sym : B.IsSymmetric := isSymmetric_identity_four 5
  have hB_sc : B.IsStrictlyCopositive := (isPosDef_identity_four 5).isStrictlyCopositive
  have hsup := isGreatest_teicpEigenvalueSet_sSup_rayleigh (by decide) (by decide)
    (ex5Tensor_isSymmetric 5) hB_sym hB_sc
  let u : Fin 5 → ℝ := ![1, 0, 0, 1, 0]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have htan1 : 1 < Real.tan 1 := by
    have hlt := Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩
      (by linarith : Real.pi / 4 < 1)
    simpa [Real.tan_pi_div_four] using hlt
  have htan4 : 1 < Real.tan 4 := by
    have h4eq : Real.tan 4 = Real.tan (4 - Real.pi) := by
      have h := Real.tan_add_pi (4 - Real.pi)
      rw [sub_add_cancel] at h
      exact h
    have hlt := Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩
      (by linarith : Real.pi / 4 < 4 - Real.pi)
    rw [h4eq]
    simpa [Real.tan_pi_div_four] using hlt
  have hray_gt : 32 < rayleigh (ex5Tensor 5) B u := by
    rw [rayleigh_def, ex5Tensor, homogForm_sumAddTensor]
    have hB_u : B.homogForm u = 2 := by
      dsimp only [B]; rw [homogForm_identity_four, Fin.sum_univ_five]; norm_num [u]
    have hdot : (fun i : Fin 5 ↦ Real.tan (i.1 + 1 : ℕ)) ⬝ᵥ u = Real.tan 1 + Real.tan 4 := by
      simp [u, dotProduct, Fin.sum_univ_five]
      norm_num
    have hsum : ∑ i : Fin 5, u i = 2 := by norm_num [u, Fin.sum_univ_five]
    rw [hB_u, hdot, hsum]
    linarith
  have hle_sup := rayleigh_le_sSup_of_nonzero (A := ex5Tensor 5) hB_sc u
    (fun i ↦ by fin_cases i <;> norm_num [u]) (fun h0 ↦ by simpa [u] using congrFun h0 0)
  refine ⟨⟨_, hsup, lt_of_lt_of_le hray_gt hle_sup⟩, fun x₀ hx₀ ↦
    spg1_and_spg2_converge (by decide) (ex5Tensor_isSymmetric 5) hB_sym hB_sc hρ0 hρ1
      hβ_pos hβ_le hβ₀ hx₀⟩

/-- Symmetric order-4 additive alternating-harmonic tensor
`a_{ijkl} = (-1)^{i+1}/(i+1) + (-1)^{j+1}/(j+1) + (-1)^{k+1}/(k+1) + (-1)^{l+1}/(l+1)`. -/
noncomputable def ex6Tensor (n : ℕ) : CubicTensor 4 n ℝ :=
  sumAddTensor fun i : Fin n ↦ (-1 : ℝ) ^ (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)

/-- `ex6Tensor n` is symmetric for every `n`. -/
theorem ex6Tensor_isSymmetric (n : ℕ) : (ex6Tensor n).IsSymmetric :=
  sumAddTensor_isSymmetric _

/-- For `(ex6Tensor 5, identity 4 5)`, the Rayleigh quotient at `![0, 64, 31, 58, 40]` exceeds
`25.65`, proving existence of a greatest Pareto H-eigenvalue `lam_max > 25.65`, and both `SPG1`
and `SPG2` converge globally. -/
theorem ex6Tensor_pareto_H_bound_and_spg {ρ β_min β_max β₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let B : CubicTensor 4 5 ℝ := identity 4 5
    let f : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ rayleigh (ex6Tensor 5) B y.ofLp
    let g : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad (ex6Tensor 5) B y.ofLp)
    (∃ lam_max : ℝ, IsGreatest (teicpEigenvalueSet (ex6Tensor 5) B) lam_max ∧
      2565 / 100 < lam_max) ∧
    (∀ x₀ ∈ nonnegUnitSphere 5,
      (∃ x₁ ∈ nonnegUnitSphere 5, ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
        Tendsto (fun j ↦ (spg1Seq f g ρ β_min β_max x₀ β₀ (φ₁ j)).1) atTop (nhds x₁) ∧
        IsTEiCPSolution (ex6Tensor 5) B (rayleigh (ex6Tensor 5) B x₁.ofLp) x₁.ofLp ∧
        rayleigh (ex6Tensor 5) B x₁.ofLp ∈ teicpEigenvalueSet (ex6Tensor 5) B ∧
        Tendsto (fun k ↦ rayleigh (ex6Tensor 5) B (spg1Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex6Tensor 5) B x₁.ofLp))) ∧
      (∃ x₂ ∈ nonnegUnitSphere 5, ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
        Tendsto (fun j ↦ (spg2Seq f g ρ β_min β_max x₀ β₀ (φ₂ j)).1) atTop (nhds x₂) ∧
        IsTEiCPSolution (ex6Tensor 5) B (rayleigh (ex6Tensor 5) B x₂.ofLp) x₂.ofLp ∧
        rayleigh (ex6Tensor 5) B x₂.ofLp ∈ teicpEigenvalueSet (ex6Tensor 5) B ∧
        Tendsto (fun k ↦ rayleigh (ex6Tensor 5) B (spg2Seq f g ρ β_min β_max x₀ β₀ k).1.ofLp)
          atTop (nhds (rayleigh (ex6Tensor 5) B x₂.ofLp)))) := by
  dsimp only
  set B : CubicTensor 4 5 ℝ := identity 4 5
  have hB_sym : B.IsSymmetric := isSymmetric_identity_four 5
  have hB_sc : B.IsStrictlyCopositive := (isPosDef_identity_four 5).isStrictlyCopositive
  have hsup := isGreatest_teicpEigenvalueSet_sSup_rayleigh (by decide) (by decide)
    (ex6Tensor_isSymmetric 5) hB_sym hB_sc
  let u : Fin 5 → ℝ := ![0, 64, 31, 58, 40]
  have hray_gt : 2565 / 100 < rayleigh (ex6Tensor 5) B u := by
    rw [rayleigh_def, ex6Tensor, homogForm_sumAddTensor]
    have hB_u : B.homogForm u = 64 ^ 4 + 31 ^ 4 + 58 ^ 4 + 40 ^ 4 := by
      dsimp only [B]; rw [homogForm_identity_four, Fin.sum_univ_five]; norm_num [u]
    rw [hB_u]
    simp only [u, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    norm_num
  have hle_sup := rayleigh_le_sSup_of_nonzero (A := ex6Tensor 5) hB_sc u
    (fun i ↦ by fin_cases i <;> norm_num [u]) (fun h0 ↦ by simpa [u] using congrFun h0 1)
  refine ⟨⟨_, hsup, lt_of_lt_of_le hray_gt hle_sup⟩, fun x₀ hx₀ ↦
    spg1_and_spg2_converge (by decide) (ex6Tensor_isSymmetric 5) hB_sym hB_sc hρ0 hρ1
      hβ_pos hβ_le hβ₀ hx₀⟩

end HExamples

end Papers.arxiv_1601_01738
