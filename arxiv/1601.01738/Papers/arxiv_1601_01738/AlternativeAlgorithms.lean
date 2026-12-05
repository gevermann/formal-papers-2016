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
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quadratic Interpolation, Section 4 Safeguards, and Comparison Algorithms (`SPP`, `SPA`, `SSPA`)

Formalization of the Section 4 algorithmic constructions and comparison methods of Yu–Song–Xu–Yu
(`arXiv:1601.01738v1`, `lines 343–405`):

1. **Quadratic interpolation, termination, and Section 4 BB bounds (`lines 343–347`)**:
   - `quadInterpModel` and `quadInterpStep` (`line 344`): exact interpolating quadratic matching
     `f(x)`, directional slope `inner ℝ (g x) d`, and `f(x + α • d)`, attainment of its unique
     strict global maximum at `quadInterpStep`, and `0 < quadInterpStep < α` when Armijo fails for
     `ρ ≤ 1 / 2`.
   - `spgStopCond` (`line 346`): composite termination condition and fixed-point satisfaction.
   - `exists_sec4_bb_safeguard_empty`: explicit `CubicTensor 2 2 ℝ` witness showing that setting
     `β_min = ‖g‖` and `β_max = ‖g‖⁻¹` (`line 347`) leaves `Set.Icc β_min β_max = ∅` when
     `1 < ‖g‖`.
2. **Symmetric matrix minimum eigenvalue and Algorithm 3 (`SPP`, `lines 355–367`)**:
   - `symmMinEigenvalue`, Rayleigh lower bound, and spectral shift `sppShift` forcing
     `(H + (r * m) • 1).PosDef` with all eigenvalues at least `τ > 0`.
   - `sppPosGrad`, `sppStep`, `sppSeq`: feasibility in `nonnegUnitSphere n`, agreement
     with piecewise coordinate truncation, and exact fixed-point invariance at normalized TEiCP
     solutions (`sppPosGrad_isTEiCPSolution_eq`, `sppStep_eq_self_of_isTEiCPSolution`).
3. **Algorithm 4 (`SPA`, `lines 372–387`) and Algorithm 5 (`SSPA`, `lines 394–405`)**:
   - `bUnitScale` (`x = u / (B u^m)^{1/m}`) preserving `puncturedNonnegOrthant n` and normalizing
     `B.homogForm x = 1`, plus projection agreement `bUnitScale_nonnegSphereProj_eq_proj` outside
     the polar cone.
   - `spaDirection`, `spaStep`, `spaSeq`, `sspaGrad`, `sspaStep`, `sspaSeq`: well-defined iterates
     satisfying `B x_k^m = 1` for all `k`, exact `m`-factor relation to `rayleighGrad`
     (`exists_spa_grad_factor_mismatch_fin2`), boundary termination failure of `‖g(x_k)‖ ≤ ε`, and
     positive definiteness of the SSPA shifted Hessian.

## Main declarations

- `quadInterpModel`, `quadInterpStep`, `spgStopCond`,
  `exists_sec4_bb_safeguard_empty`.
- `symmMinEigenvalue`, `sppShift`, `sppShiftedGrad`,
  `sppPosGrad`, `sppStep`, `sppSeq`,
  `sppSeq_mem_nonnegUnitSphere`, `sppStep_eq_self_of_isTEiCPSolution`.
- `bUnitScale`, `spaDirection`, `spaStep`,
  `spaSeq`, `exists_spa_grad_factor_mismatch_fin2`,
  `exists_spa_boundary_gradient_nonzero_fin2`, `sspaGrad`,
  `sspaStep`, `sspaSeq`, `sspaSeq_mem_and_homogForm_eq_one`.

## Source correspondence

* `ProjectedGradientmethods.tex` (Section 4, `lines 343–405`):
  - Lines 344–347 -> `quadInterpModel`, `quadInterpStep`, `spgStopCond`,
    `exists_sec4_bb_safeguard_empty`.
  - Algorithm 3 (`SPP`, `lines 355–367`) -> `symmMinEigenvalue`, `sppShift`, `sppShiftedGrad`,
    `sppPosGrad`, `sppStep`, `sppSeq`, `sppPosGrad_isTEiCPSolution_eq`,
    `sppStep_eq_self_of_isTEiCPSolution`.
  - Algorithm 4 (`SPA`, `lines 372–387`) -> `bUnitScale`, `spaDirection`, `spaStep`, `spaSeq`,
    `spaSeq_mem_and_homogForm_eq_one`, `exists_spa_grad_factor_mismatch_fin2`,
    `exists_spa_boundary_gradient_nonzero_fin2`.
  - Algorithm 5 (`SSPA`, `lines 394–405`) -> `sspaGrad`, `sspaStep`, `sspaSeq`,
    `sspaSeq_mem_and_homogForm_eq_one`.

## Formalization Notes

* **Line 347 (`β_min = ‖g_k‖`, `β_max = 1 / ‖g_k‖`)**: Whenever `‖g_k‖ > 1`, `β_min > β_max` and
  `Set.Icc β_min β_max = ∅`, invalidating the safeguard invariant of `lines 273, 298, 328`
  (`exists_sec4_bb_safeguard_empty`).
* **Line 377 (`SPA` gradient formula; similarly `line 399` in `SSPA`)**: The expression
  `A x_k^{m-1} - λ_k B x_k^{m-1}` differs from `∇ λ(x_k)` in `(4)` by a factor of `m` when
  `B x_k^m = 1` (`rayleighGrad_eq_m_smul_spaDirection`, `exists_spa_grad_factor_mismatch_fin2`).
* **Line 383 (`SPA` stopping criterion `‖g(x_k)‖ ≤ ε`)**: Unlike `‖d_β(x_k)‖ = 0`,
  `spaDirection A B x` can remain strictly nonzero at a boundary TEiCP solution
  (`exists_spa_boundary_gradient_nonzero_fin2`).
-/

@[expose] public section

open Filter Set Matrix Unitary
open scoped Matrix Topology InnerProductSpace

open CubicTensor

namespace Papers.arxiv_1601_01738

/-! ### Section 1: Quadratic Interpolation, Stopping Rules, and Line 347 Safeguard -/

section QuadInterpAndStopping

/-- 1D quadratic model interpolating `q(0) = f₀`, `q'(0) = g₀`, and `q(α) = fα`. -/
noncomputable def quadInterpModel (f₀ g₀ α fα t : ℝ) : ℝ :=
  f₀ + g₀ * t + ((fα - f₀ - α * g₀) / α ^ 2) * t ^ 2

theorem quadInterpModel_def (f₀ g₀ α fα t : ℝ) :
    quadInterpModel f₀ g₀ α fα t = f₀ + g₀ * t + ((fα - f₀ - α * g₀) / α ^ 2) * t ^ 2 := rfl

@[simp] theorem quadInterpModel_zero (f₀ g₀ α fα : ℝ) :
    quadInterpModel f₀ g₀ α fα 0 = f₀ := by
  simp [quadInterpModel]

/-- For `α ≠ 0`, `quadInterpModel f₀ g₀ α fα` interpolates `fα` at `t = α`. -/
theorem quadInterpModel_at_alpha (f₀ g₀ : ℝ) {α : ℝ} (hα : α ≠ 0) (fα : ℝ) :
    quadInterpModel f₀ g₀ α fα α = fα := by
  rw [quadInterpModel_def]
  field_simp [hα]
  ring

/-- Derivative of `t ↦ quadInterpModel f₀ g₀ α fα t` at `t`, equal to `g₀` at `t = 0`. -/
theorem hasDerivAt_quadInterpModel (f₀ g₀ α fα t : ℝ) :
    HasDerivAt (quadInterpModel f₀ g₀ α fα)
      (g₀ + 2 * ((fα - f₀ - α * g₀) / α ^ 2) * t) t := by
  have h1 : HasDerivAt (fun s ↦ f₀ + g₀ * s) (0 + g₀ * 1) t :=
    (hasDerivAt_const t f₀).add ((hasDerivAt_id t).const_mul g₀)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((fα - f₀ - α * g₀) / α ^ 2) * s ^ 2)
      (((fα - f₀ - α * g₀) / α ^ 2) * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul _
  refine (h1.add h2).congr_deriv ?_
  simp only [mul_one, zero_add]
  ring

/-- Quadratic-interpolation step update:
`-(α^2 * ⟨g(x), d⟩) / (2 * (f(x + α • d) - f(x) - α * ⟨g(x), d⟩))`. -/
noncomputable def quadInterpStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  -(α ^ 2 * inner ℝ (g x) d) / (2 * (f (x + α • d) - f x - α * inner ℝ (g x) d))

theorem quadInterpStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    quadInterpStep f g x d α =
      -(α ^ 2 * inner ℝ (g x) d) / (2 * (f (x + α • d) - f x - α * inner ℝ (g x) d)) := rfl

/-- When `α ≠ 0` and the quadratic curvature coefficient `D := f(x + α d) - f(x) - α ⟨g(x), d⟩`
is strictly negative, `quadInterpStep f g x d α` is the unique strict global maximizer of
`quadInterpModel (f x) (inner ℝ (g x) d) α (f (x + α • d))`. -/
theorem quadInterpModel_strictMax_at_quadInterpStep {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≠ 0)
    (hcurv : f (x + α • d) - f x - α * inner ℝ (g x) d < 0) :
    let tStar := quadInterpStep f g x d α
    let q := quadInterpModel (f x) (inner ℝ (g x) d) α (f (x + α • d))
    deriv q tStar = 0 ∧ ∀ t : ℝ, t ≠ tStar → q t < q tStar := by
  dsimp only
  set tStar := quadInterpStep f g x d α
  set D := f (x + α • d) - f x - α * inner ℝ (g x) d
  set g₀ := inner ℝ (g x) d
  have hD_ne : D ≠ 0 := hcurv.ne
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hderiv : ∀ t, deriv (quadInterpModel (f x) g₀ α (f (x + α • d))) t =
      g₀ + 2 * (D / α ^ 2) * t := fun t ↦
    (hasDerivAt_quadInterpModel (f x) g₀ α (f (x + α • d)) t).deriv
  have htStar_eq : tStar = -(α ^ 2 * g₀) / (2 * D) := rfl
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hderiv tStar, htStar_eq]
    field_simp [hα2, hD_ne]
    ring
  · have hdiff : quadInterpModel (f x) g₀ α (f (x + α • d)) tStar -
        quadInterpModel (f x) g₀ α (f (x + α • d)) t =
        -(D / α ^ 2) * (t - tStar) ^ 2 := by
      simp only [quadInterpModel_def, htStar_eq]
      field_simp [hα2, hD_ne]
      ring
    have hcoeff_pos : 0 < -(D / α ^ 2) := by
      rw [← neg_div]
      exact div_pos (neg_pos.mpr hcurv) (sq_pos_of_ne_zero hα)
    have hsq_pos : 0 < (t - tStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    have hpos : 0 < quadInterpModel (f x) g₀ α (f (x + α • d)) tStar -
        quadInterpModel (f x) g₀ α (f (x + α • d)) t := by
      rw [hdiff]
      exact mul_pos hcoeff_pos hsq_pos
    linarith

/-- If `0 < α`, `0 < inner ℝ (g x) d`, `ρ ≤ 1 / 2`, and the `SPG1` Armijo condition fails at `α`,
then `0 < quadInterpStep f g x d α < α / (2 * (1 - ρ)) ≤ α`. -/
theorem quadInterpStep_pos_and_lt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x d : EuclideanSpace ℝ (Fin n)} {α ρ : ℝ}
    (hα : 0 < α) (hgd : 0 < inner ℝ (g x) d) (hρ : ρ ≤ 1 / 2)
    (hfail : ¬ spg1ArmijoCond f g ρ x d α) :
    0 < quadInterpStep f g x d α ∧
      quadInterpStep f g x d α < α / (2 * (1 - ρ)) ∧
      α / (2 * (1 - ρ)) ≤ α := by
  rw [spg1ArmijoCond_def, not_le] at hfail
  set D := f (x + α • d) - f x - α * inner ℝ (g x) d
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have hD_lt : D < -(1 - ρ) * α * inner ℝ (g x) d := by
    dsimp [D]; linarith
  have hterm_pos : 0 < (1 - ρ) * α * inner ℝ (g x) d := by positivity
  have hD_neg : D < 0 := by linarith
  have hnum_pos : 0 < α ^ 2 * inner ℝ (g x) d := mul_pos (sq_pos_of_pos hα) hgd
  have hquad_rewrite : -(α ^ 2 * inner ℝ (g x) d) / (2 * D) =
      (α ^ 2 * inner ℝ (g x) d) / (-2 * D) := by
    rw [neg_div, ← div_neg, show -(2 * D) = -2 * D by ring]
  have hpos : 0 < quadInterpStep f g x d α := by
    rw [quadInterpStep_def, hquad_rewrite]
    exact div_pos hnum_pos (by linarith)
  have hlt : quadInterpStep f g x d α < α / (2 * (1 - ρ)) := by
    rw [quadInterpStep_def, hquad_rewrite]
    have hden_lt : 2 * (1 - ρ) * (α * inner ℝ (g x) d) < -2 * D := by linarith
    have hden_pos : 0 < 2 * (1 - ρ) * (α * inner ℝ (g x) d) := by positivity
    calc (α ^ 2 * inner ℝ (g x) d) / (-2 * D)
        < (α ^ 2 * inner ℝ (g x) d) / (2 * (1 - ρ) * (α * inner ℝ (g x) d)) :=
          div_lt_div_of_pos_left hnum_pos hden_pos hden_lt
      _ = α / (2 * (1 - ρ)) := by
          field_simp [hα.ne', hgd.ne', h1ρ_pos.ne']
  have hle : α / (2 * (1 - ρ)) ≤ α := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨hpos, hlt, hle⟩

/-- Composite stopping criterion:
`‖x_{k+1} - x_k‖ ≤ ε ∨ ‖g(x_k)‖ ≤ ε ∨ ‖λ_{k+1} - λ_k‖ ≤ ε`. -/
def spgStopCond {n : ℕ} (lamCurr lamNext : ℝ)
    (xCurr xNext gCurr : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Prop :=
  ‖xNext - xCurr‖ ≤ ε ∨ ‖gCurr‖ ≤ ε ∨ ‖lamNext - lamCurr‖ ≤ ε

theorem spgStopCond_def {n : ℕ} (lamCurr lamNext : ℝ)
    (xCurr xNext gCurr : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    spgStopCond lamCurr lamNext xCurr xNext gCurr ε =
      (‖xNext - xCurr‖ ≤ ε ∨ ‖gCurr‖ ≤ ε ∨ ‖lamNext - lamCurr‖ ≤ ε) := rfl

@[simp, grind =] theorem spgStopCond_iff {n : ℕ} (lamCurr lamNext : ℝ)
    (xCurr xNext gCurr : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    spgStopCond lamCurr lamNext xCurr xNext gCurr ε ↔
      ‖xNext - xCurr‖ ≤ ε ∨ ‖gCurr‖ ≤ ε ∨ ‖lamNext - lamCurr‖ ≤ ε := Iff.rfl

/-- At a fixed point `xNext = xCurr`, `spgStopCond` holds for every `0 ≤ ε`. -/
theorem spgStopCond_of_eq_self {n : ℕ} (lamCurr lamNext : ℝ)
    {xCurr : EuclideanSpace ℝ (Fin n)} (gCurr : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 ≤ ε) :
    spgStopCond lamCurr lamNext xCurr xCurr gCurr ε :=
  Or.inl (by simp [hε])

/-- Counterexample to reciprocal Barzilai–Borwein safeguard bounds: on symmetric
`A = ofMatrix !![1, 2; 2, -10]` and `B = identity 2 2` at `x₀ = !₂[1, 0] ∈ nonnegUnitSphere 2`,
`‖g(x₀)‖ = 4 > 1`, so `β_min = ‖g(x₀)‖` and `β_max = 1 / ‖g(x₀)‖` give `β_max < β_min`,
`Set.Icc β_min β_max = ∅`, and `spgBBStep` falls outside `Set.Icc β_min β_max`. -/
theorem exists_sec4_bb_safeguard_empty :
    ∃ (A B : CubicTensor 2 2 ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsPosDef ∧
      x₀ ∈ nonnegUnitSphere 2 ∧
      let g₀ := WithLp.toLp 2 (rayleighGrad A B x₀.ofLp)
      let β_min := ‖g₀‖
      let β_max := (‖g₀‖)⁻¹
      1 < ‖g₀‖ ∧ β_max < β_min ∧ Set.Icc β_min β_max = ∅ ∧
      ∀ s y : EuclideanSpace ℝ (Fin 2), spgBBStep β_min β_max s y ∉ Set.Icc β_min β_max := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -10]
  let A : CubicTensor 2 2 ℝ := ofMatrix M
  let B : CubicTensor 2 2 ℝ := identity 2 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hM_symm : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hA : A.IsSymmetric := (isSymmetric_ofMatrix_iff M).mpr hM_symm
  have hB : B.IsSymmetric := (isDiagonal_identity 2 2).isSymmetric
  have hB_pd : B.IsPosDef := isPosDef_identity (by decide) (by decide)
  have hx₀_mem : x₀ ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], ?_⟩
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  have hAvec : ∀ x : Fin 2 → ℝ, A.vecContract x = ![x 0 + 2 * x 1, 2 * x 0 - 10 * x 1] := by
    intro x
    rw [vecContract_two_eq_mulVec, toMatrix_ofMatrix]
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hBvec : ∀ x : Fin 2 → ℝ, B.vecContract x = x := by
    intro x; dsimp only [B]; rw [vecContract_identity (by decide)]; simp
  have hAx : ∀ x : Fin 2 → ℝ, A.homogForm x = x 0 ^ 2 + 4 * x 0 * x 1 - 10 * x 1 ^ 2 := by
    intro x; rw [← dotProduct_vecContract (by decide), hAvec]
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hBx : ∀ x : Fin 2 → ℝ, B.homogForm x = x 0 ^ 2 + x 1 ^ 2 := by
    intro x; dsimp only [B]
    rw [identity_def, homogForm_diagonal (by decide), Fin.sum_univ_two]; simp
  have hg₀ : WithLp.toLp 2 (rayleighGrad A B x₀.ofLp) = !₂[0, 4] := by
    ext i; change rayleighGrad A B x₀.ofLp i = _
    rw [rayleighGrad_apply, rayleigh_def, hAx, hBx, hAvec, hBvec]
    fin_cases i <;> norm_num [x₀]
  have hgnorm : ‖WithLp.toLp 2 (rayleighGrad A B x₀.ofLp)‖ = 4 := by
    have hsq : ‖WithLp.toLp 2 (rayleighGrad A B x₀.ofLp)‖ ^ 2 = 4 ^ 2 := by
      rw [hg₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (rayleighGrad A B x₀.ofLp))]
  refine ⟨A, B, x₀, hA, hB, hB_pd, hx₀_mem, ?_, ?_, ?_, ?_⟩
  · rw [hgnorm]; norm_num
  · rw [hgnorm]; norm_num
  · rw [hgnorm, Set.Icc_eq_empty]; norm_num
  · intro s y hmem
    rw [hgnorm] at hmem
    linarith [hmem.1, hmem.2]

end QuadInterpAndStopping

/-! ### Section 2: Matrix Minimum Eigenvalue and Algorithm 3 (`SPP`, `lines 355–367`) -/

section SPPAlgorithm

/-- Minimum eigenvalue `λ_min(M)` of a real symmetric `n × n` matrix (`0 < n`). -/
noncomputable def symmMinEigenvalue {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues

theorem symmMinEigenvalue_def {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    symmMinEigenvalue hn hM =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues := rfl

/-- `symmMinEigenvalue hn hM` bounds every eigenvalue of `M` from below. -/
theorem symmMinEigenvalue_le_eigenvalues {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (i : Fin n) :
    symmMinEigenvalue hn hM ≤ (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private lemma matrix_add_smul_one_eq_conj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (s : ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hM
    M + s • (1 : Matrix (Fin n) (Fin n) ℝ) =
      conjStarAlgAut ℝ _ hH.eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ hH.eigenvalues i + s)) := by
  dsimp only
  set hH := Matrix.isHermitian_iff_isSymm.mpr hM
  have hdiag : Matrix.diagonal (fun i ↦ hH.eigenvalues i + s) =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) + s • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_add, map_smul, map_one, ← hH.spectral_theorem]

/-- Spectral shift `M + s • 1` is positive semidefinite iff every eigenvalue of `M` satisfies
`0 ≤ λ_i + s`, i.e., `-s ≤ symmMinEigenvalue hn hM`. -/
theorem posSemidef_add_smul_one_iff {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (s : ℝ) :
    (M + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔ -s ≤ symmMinEigenvalue hn hM := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [matrix_add_smul_one_eq_conj hM s, conjStarAlgAut_apply,
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
  constructor
  · intro hi
    refine Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun i _ ↦ ?_
    linarith [hi i]
  · intro hmin i
    linarith [symmMinEigenvalue_le_eigenvalues hn hM i]

/-- Spectral shift `M + s • 1` is positive definite iff `-s < symmMinEigenvalue hn hM`. -/
theorem posDef_add_smul_one_iff {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (s : ℝ) :
    (M + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ↔ -s < symmMinEigenvalue hn hM := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [matrix_add_smul_one_eq_conj hM s, conjStarAlgAut_apply,
    Unitary.isUnit_coe.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  constructor
  · intro hi
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty) hH.eigenvalues
    rw [symmMinEigenvalue_def, hi₀]
    linarith [hi i₀]
  · intro hmin i
    linarith [symmMinEigenvalue_le_eigenvalues hn hM i]

/-- Rayleigh lower bound for `symmMinEigenvalue`: `λ_min(M) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)`. -/
theorem symmMinEigenvalue_mul_dot_le {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (v : Fin n → ℝ) :
    symmMinEigenvalue hn hM * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  have hpsd : (M + (-symmMinEigenvalue hn hM) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (posSemidef_add_smul_one_iff hn hM (-symmMinEigenvalue hn hM)).mpr (by simp)
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hnn
  linarith

/-- Adaptive spectral shift `r_k = max 0 ((τ - λ_min(H)) / m)` used in `SPP` and `SSPA`. -/
noncomputable def sppShift {n : ℕ} (hn : 0 < n) (m : ℕ) (τ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) : ℝ :=
  max 0 ((τ - symmMinEigenvalue hn hH) / (m : ℝ))

theorem sppShift_def {n : ℕ} (hn : 0 < n) (m : ℕ) (τ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    sppShift hn m τ hH = max 0 ((τ - symmMinEigenvalue hn hH) / (m : ℝ)) := rfl

/-- Shifted Hessian `H + (r * m) • 1` has `(H + (r * m) • 1) - τ • 1` positive semidefinite
and is itself positive definite whenever `0 < m` and `0 < τ`. -/
theorem posDef_shiftedHessian {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {τ : ℝ} (hτ : 0 < τ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    let r := sppShift hn m τ hH
    (H + (r * m - τ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (H + (r * m) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  dsimp only
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hr_ge : (τ - symmMinEigenvalue hn hH) / (m : ℝ) ≤ sppShift hn m τ hH := le_max_right _ _
  have hrm : τ - symmMinEigenvalue hn hH ≤ sppShift hn m τ hH * m := by
    have hmul := mul_le_mul_of_nonneg_right hr_ge (Nat.cast_nonneg m)
    rwa [div_mul_cancel₀ _ hm_ne] at hmul
  refine ⟨(posSemidef_add_smul_one_iff hn hH _).mpr (by linarith),
    (posDef_add_smul_one_iff hn hH _).mpr (by linarith)⟩

/-- Shifted gradient `∇ f(x) + (r * m) • x` in the shifted projected power (`SPP`) method. -/
def sppShiftedGrad {n : ℕ} (g x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  g + (r * (m : ℝ)) • x

theorem sppShiftedGrad_def {n : ℕ} (g x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (m : ℕ) :
    sppShiftedGrad g x r m = g + (r * (m : ℝ)) • x := rfl

/-- Nonnegative orthant projection of a vector, modeled via
`(ProperCone.nonnegOrthant (Fin n)).proj`. -/
noncomputable def sppPosGrad {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (ProperCone.nonnegOrthant (Fin n)).proj v

theorem sppPosGrad_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    sppPosGrad v = (ProperCone.nonnegOrthant (Fin n)).proj v := rfl

/-- Coordinatewise agreement between `sppPosGrad v` and coordinatewise nonnegative
truncation. -/
theorem sppPosGrad_apply_eq_ite {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (sppPosGrad v).ofLp i = if v.ofLp i < 0 then 0 else v.ofLp i := by
  rw [sppPosGrad_def, ProperCone.nonnegOrthant_proj_apply]
  split_ifs with h
  · exact max_eq_right h.le
  · exact max_eq_left (not_lt.mp h)

/-- Single shifted projected power (`SPP`) step on `rayleigh`: returns `x` when
`‖∇ \hat{f}_+(x)‖ ≤ ε`, otherwise returns `‖∇ \hat{f}_+(x)‖⁻¹ • ∇ \hat{f}_+(x)`. -/
noncomputable def sppStep {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let g := WithLp.toLp 2 (rayleighGrad A B x.ofLp)
  let hH := IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp
  let r := sppShift hn m τ hH
  let w := sppPosGrad (sppShiftedGrad g x r m)
  if ‖w‖ ≤ ε then x else ‖w‖⁻¹ • w

theorem sppStep_def {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sppStep hn A B hA hB ε τ x =
      let g := WithLp.toLp 2 (rayleighGrad A B x.ofLp)
      let hH := IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp
      let r := sppShift hn m τ hH
      let w := sppPosGrad (sppShiftedGrad g x r m)
      if ‖w‖ ≤ ε then x else ‖w‖⁻¹ • w := rfl

/-- Full shifted projected power (`SPP`) iterate sequence. -/
noncomputable def sppSeq {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => sppStep hn A B hA hB ε τ (sppSeq hn A B hA hB ε τ x₀ k)

/-- Initial iterate of `sppSeq` equals `x₀`. -/
theorem sppSeq_zero {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    sppSeq hn A B hA hB ε τ x₀ 0 = x₀ := rfl

/-- Step recurrence of `sppSeq`. -/
theorem sppSeq_succ {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    sppSeq hn A B hA hB ε τ x₀ (k + 1) =
      sppStep hn A B hA hB ε τ (sppSeq hn A B hA hB ε τ x₀ k) := rfl

/-- When `0 < ε` and `x ∈ nonnegUnitSphere n`, `sppStep` preserves membership in
`nonnegUnitSphere n`. -/
theorem sppStep_mem_nonnegUnitSphere {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ε : ℝ} (hε : 0 < ε) (τ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n) :
    sppStep hn A B hA hB ε τ x ∈ nonnegUnitSphere n := by
  rw [sppStep_def]
  dsimp only
  split_ifs with hstop
  · exact hx
  · set w := sppPosGrad (sppShiftedGrad (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) x
      (sppShift hn m τ (IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp)) m)
    have hw_pos : 0 < ‖w‖ := hε.trans (lt_of_not_ge hstop)
    refine mem_nonnegUnitSphere_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hw_def : w = sppPosGrad (sppShiftedGrad (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) x
          (sppShift hn m τ (IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp)) m) := rfl
      rw [hw_def, sppPosGrad_def, ProperCone.nonnegOrthant_proj_apply]
      exact mul_nonneg (inv_nonneg.mpr hw_pos.le) (le_max_right _ _)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']

/-- Every iterate of `sppSeq` remains on `nonnegUnitSphere n` whenever `0 < ε` and
`x₀ ∈ nonnegUnitSphere n`. -/
theorem sppSeq_mem_nonnegUnitSphere {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ε : ℝ} (hε : 0 < ε) (τ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n) (k : ℕ) :
    sppSeq hn A B hA hB ε τ x₀ k ∈ nonnegUnitSphere n := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [sppSeq_succ]
    exact sppStep_mem_nonnegUnitSphere hn A B hA hB hε τ ih

/-- At a TEiCP solution `x ∈ nonnegUnitSphere n` (`1 ≤ m`, `0 < B x^m`), for any `r ≥ 0`:
`sppPosGrad (g + (r * m) • x) = (r * m) • x` and when `0 < r` its normalization returns `x`. -/
theorem sppPosGrad_isTEiCPSolution_eq {m n : ℕ} (hm : 1 ≤ m)
    (A B : CubicTensor m n ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) (hBx : 0 < B.homogForm x.ofLp)
    (hsol : IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp) {r : ℝ} (hr : 0 ≤ r) :
    let w := sppPosGrad (sppShiftedGrad (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) x r m)
    w = (r * (m : ℝ)) • x ∧ (0 < r → ‖w‖⁻¹ • w = x) := by
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : 0 < (m : ℝ) / B.homogForm x.ofLp := div_pos hm_pos hBx
  have hg_nonpos : ∀ i : Fin n, rayleighGrad A B x.ofLp i ≤ 0 := fun i ↦ by
    rw [rayleighGrad_apply]
    have hd := hsol.dual_nonneg i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd
    have hneg : A.vecContract x.ofLp i - rayleigh A B x.ofLp * B.vecContract x.ofLp i ≤ 0 := by
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le hneg
  have hw_eq : sppPosGrad (sppShiftedGrad (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) x r m) =
      (r * (m : ℝ)) • x := by
    ext i
    rw [sppPosGrad_apply_eq_ite]
    simp only [sppShiftedGrad_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hx_nn := (mem_nonnegUnitSphere_iff.mp hx).1 i
    by_cases hxi : x.ofLp i = 0
    · simp only [hxi, mul_zero, add_zero]
      split_ifs with hlt
      · rfl
      · exact le_antisymm (hg_nonpos i) (not_lt.mp hlt)
    · have hxi_pos : 0 < x.ofLp i := lt_of_le_of_ne hx_nn (Ne.symm hxi)
      have hmul0 := hsol.mul_eq_zero i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmul0
      have hres0 : rayleigh A B x.ofLp * B.vecContract x.ofLp i - A.vecContract x.ofLp i = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left hxi_pos.ne'
      have hgi0 : rayleighGrad A B x.ofLp i = 0 := by
        rw [rayleighGrad_apply,
          show A.vecContract x.ofLp i - rayleigh A B x.ofLp * B.vecContract x.ofLp i =
            -(rayleigh A B x.ofLp * B.vecContract x.ofLp i - A.vecContract x.ofLp i) by ring,
          hres0, neg_zero, mul_zero]
      have hrm_nn : 0 ≤ r * (m : ℝ) * x.ofLp i := mul_nonneg (mul_nonneg hr hm_pos.le) hxi_pos.le
      simp only [hgi0, zero_add]
      split_ifs with hlt
      · linarith
      · rfl
  refine ⟨hw_eq, fun hr_pos ↦ ?_⟩
  rw [hw_eq]
  have hrm_pos : 0 < r * (m : ℝ) := mul_pos hr_pos hm_pos
  have hxnorm : ‖x‖ = 1 := (mem_nonnegUnitSphere_iff.mp hx).2
  rw [norm_smul, Real.norm_of_nonneg hrm_pos.le, hxnorm, mul_one, smul_smul,
    inv_mul_cancel₀ hrm_pos.ne', one_smul]

/-- At any normalized TEiCP solution (`1 ≤ m`, `0 < B x^m`), `sppStep` fixes `x` for every
`0 ≤ ε` and `τ : ℝ`. -/
theorem sppStep_eq_self_of_isTEiCPSolution {m n : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) (hBx : 0 < B.homogForm x.ofLp)
    (hsol : IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp) :
    sppStep hn A B hA hB ε τ x = x := by
  rw [sppStep_def]
  dsimp only
  set r := sppShift hn m τ (IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp)
  have hr_nn : 0 ≤ r := le_max_left _ _
  have hpos := sppPosGrad_isTEiCPSolution_eq hm A B hx hBx hsol hr_nn
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hw0 : sppPosGrad (sppShiftedGrad (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) x r m) = 0 := by
      rw [hpos.1, ← hr0, zero_mul, zero_smul]
    simp only [hw0, norm_zero, hε, ↓reduceIte]
  · split_ifs with hstop
    · rfl
    · exact hpos.2 hr_pos

end SPPAlgorithm

/-! ### Section 3: Algorithms 4 (`SPA`, `lines 372–387`) and 5 (`SSPA`, `lines 394–405`) -/

section SPAAndSSPA

/-- `B`-unit scaling `u / (B u^m)^{1/m}`. -/
noncomputable def bUnitScale {m n : ℕ} (B : CubicTensor m n ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((B.homogForm u.ofLp) ^ ((m : ℝ)⁻¹))⁻¹ • u

theorem bUnitScale_def {m n : ℕ} (B : CubicTensor m n ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    bUnitScale B u = ((B.homogForm u.ofLp) ^ ((m : ℝ)⁻¹))⁻¹ • u := rfl

/-- When `1 ≤ m` and `0 < B u^m`, `bUnitScale B u` satisfies
`B.homogForm (bUnitScale B u).ofLp = 1`. -/
theorem homogForm_bUnitScale_eq_one {m n : ℕ} (hm : 1 ≤ m) (B : CubicTensor m n ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hBu : 0 < B.homogForm u.ofLp) :
    B.homogForm (bUnitScale B u).ofLp = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pos : 0 < B.homogForm u.ofLp ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hBu _
  rw [bUnitScale_def, WithLp.ofLp_smul, homogForm_smul, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hBu.le, inv_mul_cancel₀ hm_ne, Real.rpow_one, inv_mul_cancel₀ hBu.ne']

/-- When `u ∈ puncturedNonnegOrthant n` and `0 < B.homogForm u.ofLp`, `bUnitScale B u` remains
in `puncturedNonnegOrthant n`. -/
theorem bUnitScale_mem_puncturedNonnegOrthant {m n : ℕ} (B : CubicTensor m n ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ puncturedNonnegOrthant n)
    (hBu : 0 < B.homogForm u.ofLp) :
    bUnitScale B u ∈ puncturedNonnegOrthant n := by
  obtain ⟨hunn, hune⟩ := mem_puncturedNonnegOrthant_iff.mp hu
  have hc_pos : 0 < ((B.homogForm u.ofLp) ^ ((m : ℝ)⁻¹))⁻¹ :=
    inv_pos.mpr (Real.rpow_pos_of_pos hBu _)
  refine mem_puncturedNonnegOrthant_iff.mpr ⟨fun i ↦ ?_, smul_ne_zero hc_pos.ne' hune⟩
  simp only [bUnitScale_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc_pos.le (hunn i)

/-- Positive homogeneity of `bUnitScale`: `bUnitScale B (c • u) = bUnitScale B u` for `0 < c`,
`1 ≤ m`, and `0 < B.homogForm u.ofLp`. -/
theorem bUnitScale_smul_eq {m n : ℕ} (hm : 1 ≤ m) (B : CubicTensor m n ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hBu : 0 < B.homogForm u.ofLp)
    {c : ℝ} (hc : 0 < c) :
    bUnitScale B (c • u) = bUnitScale B u := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_pow : (c ^ m) ^ ((m : ℝ)⁻¹) = c := by
    rw [← Real.rpow_natCast c m, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hm_ne, Real.rpow_one]
  rw [bUnitScale_def, bUnitScale_def, WithLp.ofLp_smul, homogForm_smul,
    Real.mul_rpow (pow_nonneg hc.le m) hBu.le, hc_pow, mul_inv, smul_smul]
  congr 1
  calc c⁻¹ * ((B.homogForm u.ofLp) ^ ((m : ℝ)⁻¹))⁻¹ * c
      = (c⁻¹ * c) * ((B.homogForm u.ofLp) ^ ((m : ℝ)⁻¹))⁻¹ := by ring
    _ = ((B.homogForm u.ofLp) ^ ((m : ℝ)⁻¹))⁻¹ := by rw [inv_mul_cancel₀ hc.ne', one_mul]

/-- On `v ∉ (ProperCone.nonnegOrthant (Fin n)).polar`, projecting to `Ω = nonnegUnitSphere n`
(`nonnegSphereProj`) or to `ℝ^n_+` (`(ProperCone.nonnegOrthant (Fin n)).proj`) yields
the exact same `B`-unit scaled iterate `bUnitScale B`. -/
theorem bUnitScale_nonnegSphereProj_eq_proj {m n : ℕ} (hm : 1 ≤ m) (B : CubicTensor m n ℝ)
    (hB_sc : B.IsStrictlyCopositive) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∉ (ProperCone.nonnegOrthant (Fin n)).polar) :
    bUnitScale B (nonnegSphereProj v) =
      bUnitScale B ((ProperCone.nonnegOrthant (Fin n)).proj v) := by
  set p := (ProperCone.nonnegOrthant (Fin n)).proj v
  have hp_ne : p ≠ 0 := fun h0 ↦ hv ((ProperCone.nonnegOrthant (Fin n)).proj_eq_zero_iff.mp h0)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hp_nn : ∀ i, 0 ≤ p.ofLp i :=
    ProperCone.mem_nonnegOrthant_iff.mp ((ProperCone.nonnegOrthant (Fin n)).proj_mem v)
  have hp_ofLp_ne : p.ofLp ≠ 0 := fun h0 ↦ hp_ne (PiLp.ext fun i ↦ congrFun h0 i)
  have hBp : 0 < B.homogForm p.ofLp := hB_sc p.ofLp hp_nn hp_ofLp_ne
  rw [nonnegSphereProj_of_notMem_polar hv]
  exact bUnitScale_smul_eq hm B hBp (inv_pos.mpr hp_pos)

/-- Unscaled search vector `A x^{m-1} - λ(x) • B x^{m-1}` used in `SPA` and `SSPA`. -/
noncomputable def spaDirection {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.vecContract x.ofLp - rayleigh A B x.ofLp • B.vecContract x.ofLp)

theorem spaDirection_def {m n : ℕ} (A B : CubicTensor m n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spaDirection A B x =
      WithLp.toLp 2 (A.vecContract x.ofLp - rayleigh A B x.ofLp • B.vecContract x.ofLp) := rfl

/-- Exact tangent orthogonality: `inner ℝ x (spaDirection A B x) = 0` when `0 < m` and
`B.homogForm x.ofLp ≠ 0`. -/
theorem inner_self_spaDirection_eq_zero {m n : ℕ} (hm : 0 < m) (A B : CubicTensor m n ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hBx : B.homogForm x.ofLp ≠ 0) :
    inner ℝ x (spaDirection A B x) = 0 := by
  rw [PiLp.inner_apply]
  have hdot :
      x.ofLp ⬝ᵥ (A.vecContract x.ofLp - rayleigh A B x.ofLp • B.vecContract x.ofLp) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_vecContract hm,
      dotProduct_vecContract hm, rayleigh_def]
    field_simp [hBx]
    ring
  simpa [dotProduct, spaDirection_def, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using hdot

/-- On `B.homogForm x.ofLp = 1`, `rayleighGrad A B x.ofLp` equals `m • spaDirection A B x`. -/
theorem rayleighGrad_eq_m_smul_spaDirection {m n : ℕ} (A B : CubicTensor m n ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hBx1 : B.homogForm x.ofLp = 1) :
    WithLp.toLp 2 (rayleighGrad A B x.ofLp) = (m : ℝ) • spaDirection A B x := by
  ext i
  simp [rayleighGrad_apply, spaDirection_def, hBx1]

/-- Counterexample showing the factor-of-`m` difference between `rayleighGrad` and
`spaDirection`: for `A = ofMatrix !![1, 2; 2, -10]` and `B = identity 2 2` at `x = !₂[1, 0]`
(where `B x^2 = 1` and `m = 2`), `rayleighGrad = ![0, 4]` while `spaDirection = !₂[0, 2]`. -/
theorem exists_spa_grad_factor_mismatch_fin2 :
    ∃ (A B : CubicTensor 2 2 ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsPosDef ∧
      x ∈ nonnegUnitSphere 2 ∧ B.homogForm x.ofLp = 1 ∧
      WithLp.toLp 2 (rayleighGrad A B x.ofLp) ≠ spaDirection A B x := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -10]
  let A : CubicTensor 2 2 ℝ := ofMatrix M
  let B : CubicTensor 2 2 ℝ := identity 2 2
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hB_pd : B.IsPosDef := isPosDef_identity (by decide) (by decide)
  have hx_mem : x ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
    nlinarith [norm_nonneg x]
  have hBx : B.homogForm x.ofLp = 1 := by
    dsimp only [B]; rw [identity_def, homogForm_diagonal (by decide), Fin.sum_univ_two]
    norm_num [x]
  have hAvec : A.vecContract x.ofLp = ![1, 2] := by
    rw [vecContract_two_eq_mulVec, toMatrix_ofMatrix]
    ext i; fin_cases i <;> simp [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBvec : B.vecContract x.ofLp = x.ofLp := by
    dsimp only [B]; rw [vecContract_identity (by decide)]; simp
  have hAx : A.homogForm x.ofLp = 1 := by
    rw [← dotProduct_vecContract (by decide), hAvec]; norm_num [x, dotProduct, Fin.sum_univ_two]
  refine ⟨A, B, x, (isSymmetric_ofMatrix_iff M).mpr hM_symm,
    (isDiagonal_identity 2 2).isSymmetric, hB_pd, hx_mem, hBx, fun heq ↦ ?_⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  simp only [rayleighGrad_apply, rayleigh_def, hAx, hBx, spaDirection_def] at h1
  rw [hAvec, hBvec] at h1
  norm_num [x] at h1

/-- Single scaling-and-projection (`SPA`) step: returns `x` when `‖g_k‖ ≤ ε`, otherwise
computes `u_k = P_Ω(x_k + ‖g_k‖ g_k)` and `x_{k+1} = bUnitScale B u_k`. -/
noncomputable def spaStep {m n : ℕ} (A B : CubicTensor m n ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let g := spaDirection A B x
  if ‖g‖ ≤ ε then x
  else bUnitScale B (nonnegSphereProj (x + ‖g‖ • g))

theorem spaStep_def {m n : ℕ} (A B : CubicTensor m n ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spaStep A B ε x =
      let g := spaDirection A B x
      if ‖g‖ ≤ ε then x else bUnitScale B (nonnegSphereProj (x + ‖g‖ • g)) := rfl

/-- Full scaling-and-projection (`SPA`) sequence starting from `x₀ = bUnitScale B u₀`. -/
noncomputable def spaSeq {m n : ℕ} (A B : CubicTensor m n ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => bUnitScale B u₀
  | k + 1 => spaStep A B ε (spaSeq A B ε u₀ k)

/-- Initial iterate of `spaSeq` equals `bUnitScale B u₀`. -/
theorem spaSeq_zero {m n : ℕ} (A B : CubicTensor m n ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) : spaSeq A B ε u₀ 0 = bUnitScale B u₀ := rfl

/-- Step recurrence of `spaSeq`. -/
theorem spaSeq_succ {m n : ℕ} (A B : CubicTensor m n ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    spaSeq A B ε u₀ (k + 1) = spaStep A B ε (spaSeq A B ε u₀ k) := rfl

/-- Every iterate of `spaSeq` remains in `puncturedNonnegOrthant n` and satisfies
`B.homogForm (spaSeq ... k).ofLp = 1` whenever `1 ≤ m`, `B` is strictly copositive, and
`u₀ ∈ puncturedNonnegOrthant n`. -/
theorem spaSeq_mem_and_homogForm_eq_one {m n : ℕ} (hm : 1 ≤ m) (A B : CubicTensor m n ℝ)
    (hB_sc : B.IsStrictlyCopositive) (ε : ℝ)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ puncturedNonnegOrthant n) (k : ℕ) :
    spaSeq A B ε u₀ k ∈ puncturedNonnegOrthant n ∧
      B.homogForm (spaSeq A B ε u₀ k).ofLp = 1 := by
  have hB_pos : ∀ x ∈ puncturedNonnegOrthant n, 0 < B.homogForm x.ofLp := fun x hx ↦ by
    obtain ⟨hnn, hne⟩ := mem_puncturedNonnegOrthant_iff.mp hx
    exact hB_sc x.ofLp hnn fun h0 ↦ hne (PiLp.ext fun i ↦ congrFun h0 i)
  induction k with
  | zero =>
    have hBu₀ := hB_pos u₀ hu₀
    rw [spaSeq_zero]
    exact ⟨bUnitScale_mem_puncturedNonnegOrthant B hu₀ hBu₀,
      homogForm_bUnitScale_eq_one hm B hBu₀⟩
  | succ k ih =>
    rw [spaSeq_succ, spaStep_def]
    dsimp only
    split_ifs with hstop
    · exact ih
    · obtain ⟨hx_nn, hx_ne⟩ := mem_puncturedNonnegOrthant_iff.mp ih.1
      have hxg : inner ℝ (spaSeq A B ε u₀ k) (spaDirection A B (spaSeq A B ε u₀ k)) = 0 :=
        inner_self_spaDirection_eq_zero hm A B (by rw [ih.2]; exact one_ne_zero)
      have hum := nonnegSphereProj_add_smul_mem_nonnegUnitSphere
        (ProperCone.mem_nonnegOrthant_iff.mpr hx_nn) hx_ne hxg
        ‖spaDirection A B (spaSeq A B ε u₀ k)‖
      have hu_punc := nonnegUnitSphere_subset_puncturedNonnegOrthant n hum
      have hBu := hB_pos _ hu_punc
      exact ⟨bUnitScale_mem_puncturedNonnegOrthant B hu_punc hBu,
        homogForm_bUnitScale_eq_one hm B hBu⟩

/-- Counterexample showing `spaDirection` can stay bounded away from zero at a boundary
TEiCP solution: at `x* = !₂[1, 0]`, `IsTEiCPSolution` holds while `‖spaDirection A B x*‖ = 1`,
so `‖g(x_k)‖ ≤ ε` fails to trigger for any `ε < 1`. -/
theorem exists_spa_boundary_gradient_nonzero_fin2 :
    ∃ (A B : CubicTensor 4 2 ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsPosDef ∧
      x ∈ nonnegUnitSphere 2 ∧
      IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp ∧
      1 = ‖spaDirection A B x‖ := by
  let A : CubicTensor 4 2 ℝ :=
    fun idx ↦ if countModeIdx idx 0 = 4 then 3 else if countModeIdx idx 0 = 3 then -1 else 0
  let B : CubicTensor 4 2 ℝ := cpzIdentityTensor 4 2
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hA : A.IsSymmetric := fun _ _ ↦ by simp [A]
  have hB : B.IsSymmetric := isSymmetric_cpzIdentityTensor 4 2
  have hB_pd : B.IsPosDef := isPosDef_cpzIdentityTensor (by decide) (by decide)
  have hx_mem : x ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
    nlinarith [norm_nonneg x]
  have hBvec : B.vecContract x.ofLp = x.ofLp := by
    rw [vecContract_cpzIdentityTensor (by decide) (by decide)]
    simp [x, dotProduct, Fin.sum_univ_two]
  have hAvec : A.vecContract x.ofLp = ![3, -1] := by
    funext i
    rw [vecContract_apply_of_pos (by decide)]
    let idx0 : Fin 4 → Fin 2 := fun k ↦ if k = 0 then i else 0
    rw [Finset.sum_eq_single idx0]
    · have hprod : ∏ k ∈ Finset.univ.erase (0 : Fin 4), x.ofLp (idx0 k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [idx0, hk0, x]
      simp only [Fin.zero_eta, idx0, ↓reduceIte, hprod, mul_one]
      fin_cases i
      · simp [A]
      · have hcnt : countModeIdx (fun k : Fin 4 ↦ if k = 0 then (1 : Fin 2) else 0) 0 = 3 := by
          rw [countModeIdx_def]; simp [Fin.sum_univ_four]
        simp [A, hcnt]
    · intro idx _ hne
      by_cases hi0 : idx 0 = i
      · have hk : ∃ k : Fin 4, k ≠ 0 ∧ idx k = 1 := by
          by_contra hall; push Not at hall; apply hne; funext k
          by_cases hk0 : k = 0
          · subst hk0; simp [idx0, hi0]
          · have h1 : idx k ≠ 1 := fun h ↦ hall k hk0 h
            have h0 : idx k = 0 := by omega
            simp [idx0, hk0, h0]
        obtain ⟨k, hk0, hk1⟩ := hk
        have hprod0 : ∏ l ∈ Finset.univ.erase (0 : Fin 4), x.ofLp (idx l) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩) (by simp [hk1, x])
        simp [hi0, hprod0]
      · simp [hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBx : B.homogForm x.ofLp = 1 := by
    rw [homogForm_cpzIdentityTensor (by decide)]; simp [x, dotProduct, Fin.sum_univ_two]
  have hAx : A.homogForm x.ofLp = 3 := by
    rw [← dotProduct_vecContract (by decide), hAvec]; simp [x, dotProduct, Fin.sum_univ_two]
  have hray : rayleigh A B x.ofLp = 3 := by rw [rayleigh_def, hAx, hBx, div_one]
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦
    (ne_zero_of_mem_nonnegUnitSphere hx_mem) (PiLp.ext fun i ↦ congrFun h0 i)
  have hsol : IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
    rw [hray]
    refine ⟨hx_ne, (mem_nonnegUnitSphere_iff.mp hx_mem).1, fun i ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBvec, hAvec]
      fin_cases i <;> norm_num [x]
    · rw [hBvec, hAvec]; simp [x, dotProduct, Fin.sum_univ_two]
  have hnorm : ‖spaDirection A B x‖ = 1 := by
    have hsq : ‖spaDirection A B x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [spaDirection_def, hray, hAvec, hBvec]
      norm_num [x]
    nlinarith [norm_nonneg (spaDirection A B x)]
  exact ⟨A, B, x, hA, hB, hB_pd, hx_mem, hsol, hnorm.symm⟩

/-- Shifted direction `\hat{g}(x) = spaDirection A B x + (r * m) • x` for `SSPA`. -/
noncomputable def sspaGrad {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let r := sppShift hn m τ (IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp)
  spaDirection A B x + (r * (m : ℝ)) • x

theorem sspaGrad_def {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sspaGrad hn A B hA hB τ x =
      spaDirection A B x +
        (sppShift hn m τ (IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp) * (m : ℝ)) • x := rfl

/-- Single shifted scaling-and-projection (`SSPA`) iterate step:
`u = P_Ω(x + ‖\hat{g}(x)‖ \hat{g}(x))`, `x' = bUnitScale B u`. -/
noncomputable def sspaStep {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let gh := sspaGrad hn A B hA hB τ x
  bUnitScale B (nonnegSphereProj (x + ‖gh‖ • gh))

theorem sspaStep_def {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sspaStep hn A B hA hB τ x =
      let gh := sspaGrad hn A B hA hB τ x
      bUnitScale B (nonnegSphereProj (x + ‖gh‖ • gh)) := rfl

/-- Coupled `SSPA` sequence with termination flag: once `|λ(x') - λ(x)| ≤ ε`, the sequence
freezes at `x'`. -/
noncomputable def sspaSeq {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × Bool
  | 0 => (bUnitScale B u₀, false)
  | k + 1 =>
    let p := sspaSeq hn A B hA hB ε τ u₀ k
    if p.2 then p
    else
      let x' := sspaStep hn A B hA hB τ p.1
      let done := if |rayleigh A B x'.ofLp - rayleigh A B p.1.ofLp| ≤ ε then true else false
      (x', done)

/-- Initial state of `sspaSeq` equals `(bUnitScale B u₀, false)`. -/
theorem sspaSeq_zero {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) :
    sspaSeq hn A B hA hB ε τ u₀ 0 = (bUnitScale B u₀, false) := rfl

/-- Step recurrence of `sspaSeq`. -/
theorem sspaSeq_succ {m n : ℕ} (hn : 0 < n) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ε τ : ℝ) (u₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    sspaSeq hn A B hA hB ε τ u₀ (k + 1) =
      let p := sspaSeq hn A B hA hB ε τ u₀ k
      if p.2 then p
      else
        let x' := sspaStep hn A B hA hB τ p.1
        (x', if |rayleigh A B x'.ofLp - rayleigh A B p.1.ofLp| ≤ ε then true else false) := rfl

/-- In `SSPA`, `x + ‖\hat{g}(x)‖ • \hat{g}(x)` always remains strictly outside
`(ProperCone.nonnegOrthant (Fin n)).polar` whenever `0 < m`, `x ∈ puncturedNonnegOrthant n`, and
`B.homogForm x.ofLp ≠ 0`, so every `sspaSeq` iterate stays in `puncturedNonnegOrthant n` with
`B.homogForm x_k^m = 1` and its shifted Hessian is positive definite when `0 < τ`. -/
theorem sspaSeq_mem_and_homogForm_eq_one {m n : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ puncturedNonnegOrthant n) (k : ℕ) :
    (sspaSeq hn A B hA hB ε τ u₀ k).1 ∈ puncturedNonnegOrthant n ∧
      B.homogForm (sspaSeq hn A B hA hB ε τ u₀ k).1.ofLp = 1 ∧
      (rayleighHessian A B (sspaSeq hn A B hA hB ε τ u₀ k).1.ofLp +
        (sppShift hn m τ (IsSymmetric.isSymm_rayleighHessian hA hB
          (sspaSeq hn A B hA hB ε τ u₀ k).1.ofLp) * m) •
          (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hB_pos : ∀ x ∈ puncturedNonnegOrthant n, 0 < B.homogForm x.ofLp := fun x hx ↦ by
    obtain ⟨hnn, hne⟩ := mem_puncturedNonnegOrthant_iff.mp hx
    exact hB_sc x.ofLp hnn fun h0 ↦ hne (PiLp.ext fun i ↦ congrFun h0 i)
  have hstep : ∀ x ∈ puncturedNonnegOrthant n, B.homogForm x.ofLp ≠ 0 →
      sspaStep hn A B hA hB τ x ∈ puncturedNonnegOrthant n ∧
        B.homogForm (sspaStep hn A B hA hB τ x).ofLp = 1 := by
    intro x hx hBx
    obtain ⟨hx_nn, hx_ne⟩ := mem_puncturedNonnegOrthant_iff.mp hx
    set gh := sspaGrad hn A B hA hB τ x
    set r := sppShift hn m τ (IsSymmetric.isSymm_rayleighHessian hA hB x.ofLp)
    have hr_nn : 0 ≤ r := le_max_left _ _
    have hxy : inner ℝ x (spaDirection A B x) = 0 := inner_self_spaDirection_eq_zero hm A B hBx
    have hinner_pos : 0 < inner ℝ (x + ‖gh‖ • gh) x := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        show inner ℝ gh x = inner ℝ x gh from real_inner_comm _ _]
      have hxgh : inner ℝ x gh = r * (m : ℝ) * ‖x‖ ^ 2 := by
        dsimp [gh, sspaGrad]
        rw [inner_add_right, hxy, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hxgh]
      have hxsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
      have hterm_nn : 0 ≤ ‖gh‖ * (r * (m : ℝ) * ‖x‖ ^ 2) := by positivity
      linarith
    have hv_not_pol : x + ‖gh‖ • gh ∉ (ProperCone.nonnegOrthant (Fin n)).polar :=
      notMem_polar_of_inner_pos (ProperCone.mem_nonnegOrthant_iff.mpr hx_nn) hinner_pos
    have hum := nonnegSphereProj_mem_nonnegUnitSphere_of_notMem_polar hv_not_pol
    have hu_punc := nonnegUnitSphere_subset_puncturedNonnegOrthant n hum
    have hBu := hB_pos _ hu_punc
    rw [sspaStep_def]
    exact ⟨bUnitScale_mem_puncturedNonnegOrthant B hu_punc hBu,
      homogForm_bUnitScale_eq_one hm B hBu⟩
  have hmem_and_one :
      (sspaSeq hn A B hA hB ε τ u₀ k).1 ∈ puncturedNonnegOrthant n ∧
        B.homogForm (sspaSeq hn A B hA hB ε τ u₀ k).1.ofLp = 1 := by
    induction k with
    | zero =>
      have hBu₀ := hB_pos u₀ hu₀
      rw [sspaSeq_zero]
      exact ⟨bUnitScale_mem_puncturedNonnegOrthant B hu₀ hBu₀,
        homogForm_bUnitScale_eq_one hm B hBu₀⟩
    | succ k ih =>
      rw [sspaSeq_succ]
      dsimp only
      by_cases hdone : (sspaSeq hn A B hA hB ε τ u₀ k).2 = true
      · simp only [hdone, ↓reduceIte]; exact ih
      · simp only [hdone]
        exact hstep _ ih.1 (by rw [ih.2]; exact one_ne_zero)
  exact ⟨hmem_and_one.1, hmem_and_one.2, (posDef_shiftedHessian hn hm hτ _).2⟩

end SPAAndSSPA

end Papers.arxiv_1601_01738
