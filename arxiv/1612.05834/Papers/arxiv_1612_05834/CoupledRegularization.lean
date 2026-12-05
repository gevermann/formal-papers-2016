module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kyrion, "Reconstruction of
   Refractive Indices from Spectral Measurements of Monodisperse Aerosols", arXiv:1612.05834,
   https://arxiv.org/abs/1612.05834. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1612_05834.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Regularization, Coupled Smoothness Selection, and Joint MAP Estimation

This module formalizes the geometric, algorithmic, variational, and probabilistic properties of
multi-wavelength refractive index reconstruction from Tobias Kyrion, *"Reconstruction of
Refractive Indices from Spectral Measurements of Monodisperse Aerosols"* (`arXiv:1612.05834v1`),
proved under standard Lean axioms:

1. **Search box, Cartesian grid, and deduplication**: compactness, convexity, and nonemptiness of
   `searchRect`, grid inclusion and boundary attainment for `searchGridPoint`, and pairwise
   separation and `List.Nodup` preservation under `acceptsNewCandidate`.
2. **Nonlinear Tikhonov regularization and Scherzer–Engl–Kunisch matrix**: global minimum
   attainment of `tikhonovObj` on compact sets, penalty/residual monotonicity in `γ`, and strict
   positive definiteness and invertibility of `sekMatrix`.
3. **Coupled smoothness and bidirectional greedy search**: nonnegativity and constant-slope /
   affine vanishing characterizations of `coupledSmoothness`, optimality of `firstArgmin`,
   `greedyChooseLeft`, and `greedyChooseRight`, seed decomposition, and exact evaluation-count
   bound `greedyEvalCount_le_sum_mul`.
4. **Uncoupled and Phillips–Twomey–Tikhonov joint MAP estimation**: equivalence between uncoupled
   joint MAP and per-wavelength MAP estimation, degeneracy of `twomeyPenalty 0` versus coercivity
   and strict positive definiteness for `0 < ρ`, constrained minimization equivalence and
   monotonicity for `twomeyRegObj`, `dynamicMorozovResidual` bounds, and Gaussian coupled residual
   expectation `∑_j N δ_j^2` (with `N = 3, s = 1` discrepancy witness `3 ≠ 2 * 1`).

## Main declarations

* `isCompact_searchRect`, `convex_searchRect`, `searchGridPoint_mem_searchRect`,
  `nodup_append_singleton_of_acceptsNewCandidate`.
* `exists_isMinOn_tikhonovObj`, `tikhonovObj_penalty_and_residual_mono`, `posDef_sekMatrix`,
  `isUnit_sekMatrix`.
* `coupledSmoothness_eq_zero_iff`, `coupledSmoothness_eq_zero_iff_affine`,
  `exists_mem_firstArgmin`, `coupledSmoothness_eq_seed_add_left_add_right`,
  `greedyEvalCount_le_sum_mul`.
* `isMaxOn_uncoupledJointPostDensity_iff`, `exists_ne_zero_twomeyPenalty_zero`,
  `twomeyPenalty_pos_of_ne_zero`, `isMaxOn_twomeyJointPostKernel_iff_isMinOn_twomeyRegObj`,
  `dynamicMorozovResidual_bounds`, `integral_coupled_residual_sq_eq`,
  `coupled_residual_expectation_ne_two_mul_s`.

## Source correspondence

* `ReconRefrac.tex:673-744` (`\label{recon_alg}`, `\label{reconstruction_algorithm}`,
  `\label{SearchGridReal}`, `\label{SearchGridImag}`, `\label{CheckMinimum}`):
  `isCompact_searchRect`, `convex_searchRect`, `searchRect_nonempty_iff`,
  `searchGridPoint_mem_searchRect`, `searchGridPoint_boundary`,
  `acceptsNewCandidate_dist_lower_bound`, `nodup_append_singleton_of_acceptsNewCandidate`.
* `ReconRefrac.tex:860-881` (`\eqref{nonlinreg_continuous_regularized}`): `tikhonovObj_nonneg`,
  `exists_isMinOn_tikhonovObj`, `tikhonovObj_penalty_antitone`,
  `tikhonovObj_penalty_and_residual_mono`, `posDef_sekMatrix`, `isUnit_sekMatrix`.
* `ReconRefrac.tex:882-970` (`\label{smoothest_reconstructions}`, `\label{greedy_algorithm}`):
  `coupledSmoothness_nonneg`, `coupledSmoothness_eq_zero_iff`,
  `coupledSmoothness_eq_zero_iff_affine`, `exists_mem_firstArgmin`, `exists_mem_greedyChooseLeft`,
  `exists_mem_greedyChooseRight`, `coupledSmoothness_eq_seed_add_left_add_right`,
  `coupledSmoothness_fin_three`, `greedyEvalCount`, `greedyEvalCount_le_sum_mul`.
* `ReconRefrac.tex:971-1040` (`\label{FurtherReg}`, `\eqref{joint_density}`,
  `\eqref{Twomey_regularization}`): `isMaxOn_uncoupledJointPostDensity_iff`,
  `exists_ne_zero_twomeyPenalty_zero`, `twomeyPenalty_coercive`, `twomeyPenalty_pos_of_ne_zero`,
  `isMaxOn_twomeyJointPostKernel_iff_isMinOn_twomeyRegObj`,
  `twomeyRegObj_penalty_and_residual_mono`, `dynamicMorozovResidual_bounds`,
  `integral_coupled_residual_sq_eq`, `integral_coupled_residual_sq_unit_scale`,
  `coupled_residual_expectation_ne_two_mul_s`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full context.
* `ReconRefrac.tex:1025-1028`: the informal text writes `2 s` for the expected sum of normalized
  squared residuals across `s` wavelengths by counting parameter dimension `dim(x^j) = 2` instead
  of observation dimension `dim(e^j) = N`. For Gaussian observations in `ℝ^N` with covariance
  `δ_j^2 Σ_j`, the exact expectation is `∑_j N δ_j^2` (`N s` at unit scale), proved in
  `integral_coupled_residual_sq_eq`, `integral_coupled_residual_sq_unit_scale`, and
  `coupled_residual_expectation_ne_two_mul_s`.
-/

public section

noncomputable section

namespace Papers.arxiv_1612_05834

open MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators NNReal Real Topology

/-! ### 1. Search Rectangle, Grid Inclusion, and Candidate Deduplication -/

/-- The rectangular search region `[0, bReal] × [0, bImag]` in `EuclideanSpace ℝ (Fin 2)` is
compact. -/
theorem isCompact_searchRect (bReal bImag : ℝ) : IsCompact (searchRect bReal bImag) := by
  let box : Fin 2 → Set ℝ := ![Set.Icc 0 bReal, Set.Icc 0 bImag]
  have hpi : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun k ↦ by
    fin_cases k <;> exact isCompact_Icc
  have himg : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm '' Set.univ.pi box =
      searchRect bReal bImag := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [mem_searchRect_iff]
      exact ⟨by simpa [box] using hy 0 (mem_univ 0), by simpa [box] using hy 1 (mem_univ 1)⟩
    · intro hx; rw [mem_searchRect_iff] at hx
      refine ⟨x.ofLp, fun k _ ↦ ?_, by ext k; rfl⟩
      fin_cases k <;> [simpa [box] using hx.1; simpa [box] using hx.2]
  rw [← himg]
  exact hpi.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous

/-- The rectangular search region `[0, bReal] × [0, bImag]` in `EuclideanSpace ℝ (Fin 2)` is
convex. -/
theorem convex_searchRect (bReal bImag : ℝ) : Convex ℝ (searchRect bReal bImag) := by
  intro x hx y hy a b ha hb hab
  rw [mem_searchRect_iff] at hx hy ⊢
  exact ⟨convex_Icc 0 bReal hx.1 hy.1 ha hb hab, convex_Icc 0 bImag hx.2 hy.2 ha hb hab⟩

/-- The rectangular search region `searchRect bReal bImag` is nonempty iff `0 ≤ bReal` and
`0 ≤ bImag`. -/
theorem searchRect_nonempty_iff {bReal bImag : ℝ} :
    (searchRect bReal bImag).Nonempty ↔ 0 ≤ bReal ∧ 0 ≤ bImag :=
  ⟨fun ⟨_, hx⟩ ↦ by
      rw [mem_searchRect_iff] at hx; exact ⟨hx.1.1.trans hx.1.2, hx.2.1.trans hx.2.2⟩,
    fun ⟨hbR, hbI⟩ ↦ ⟨0, by simp [mem_searchRect_iff, hbR, hbI]⟩⟩

private lemma grid_coord_mem_Icc {b : ℝ} {n i : ℕ} (hb : 0 ≤ b) (hn : 2 ≤ n) (hi : i < n) :
    (i : ℝ) * (b / ((n - 1 : ℕ) : ℝ)) ∈ Set.Icc 0 b := by
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hle : (i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ n - 1 by omega)
  refine ⟨mul_nonneg (Nat.cast_nonneg i) (div_nonneg hb hpos.le), ?_⟩
  exact (mul_le_mul_of_nonneg_right hle (div_nonneg hb hpos.le)).trans_eq
    (mul_div_cancel₀ b hpos.ne')

/-- Every Cartesian grid point `searchGridPoint bReal bImag nReal nImag i j` with `2 ≤ nReal`,
`2 ≤ nImag`, `i < nReal`, `j < nImag`, `0 ≤ bReal`, and `0 ≤ bImag` lies in
`searchRect bReal bImag`. -/
theorem searchGridPoint_mem_searchRect {bReal bImag : ℝ} {nReal nImag i j : ℕ}
    (hbReal : 0 ≤ bReal) (hbImag : 0 ≤ bImag) (hnReal : 2 ≤ nReal) (hnImag : 2 ≤ nImag)
    (hi : i < nReal) (hj : j < nImag) :
    searchGridPoint bReal bImag nReal nImag i j ∈ searchRect bReal bImag := by
  rw [mem_searchRect_iff, searchGridPoint_def]
  exact ⟨grid_coord_mem_Icc hbReal hnReal hi, grid_coord_mem_Icc hbImag hnImag hj⟩

/-- The Cartesian search grid hits all four boundary edges of `[0, bReal] × [0, bImag]` at the
extreme indices `0`, `nReal - 1`, and `nImag - 1`. -/
theorem searchGridPoint_boundary (bReal bImag : ℝ) {nReal nImag : ℕ}
    (hnReal : 2 ≤ nReal) (hnImag : 2 ≤ nImag) (i j : ℕ) :
    (searchGridPoint bReal bImag nReal nImag 0 j).ofLp 0 = 0 ∧
      (searchGridPoint bReal bImag nReal nImag (nReal - 1) j).ofLp 0 = bReal ∧
      (searchGridPoint bReal bImag nReal nImag i 0).ofLp 1 = 0 ∧
      (searchGridPoint bReal bImag nReal nImag i (nImag - 1)).ofLp 1 = bImag := by
  have hR : ((nReal - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show nReal - 1 ≠ 0 by omega)
  have hI : ((nImag - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show nImag - 1 ≠ 0 by omega)
  rw [searchGridPoint_def, searchGridPoint_def, searchGridPoint_def, searchGridPoint_def]
  exact ⟨by simp, by simpa using mul_div_cancel₀ bReal hR, by simp,
    by simpa using mul_div_cancel₀ bImag hI⟩

/-- Whenever `acceptsNewCandidate tol S xNew` holds and `x ∈ S` is nonzero, the Euclidean
distance `‖x - xNew‖` is bounded below by `tol * ‖x‖`. -/
theorem acceptsNewCandidate_dist_lower_bound {D : ℕ} {tol : ℝ}
    {S : List (EuclideanSpace ℝ (Fin D))} {xNew x : EuclideanSpace ℝ (Fin D)}
    (hAcc : acceptsNewCandidate tol S xNew) (hxMem : x ∈ S) (hxNe : x ≠ 0) :
    tol * ‖x‖ ≤ ‖x - xNew‖ := by
  rw [acceptsNewCandidate_iff] at hAcc
  rcases hAcc with rfl | hAll
  · cases hxMem
  · exact (le_div_iff₀ (norm_pos_iff.mpr hxNe)).mp (hAll x hxMem)

/-- If `0 < tol`, every stored candidate in a duplicate-free list `S` is nonzero, and `xNew`
satisfies `acceptsNewCandidate tol S xNew`, then `xNew ∉ S` and `(S ++ [xNew]).Nodup`. -/
theorem nodup_append_singleton_of_acceptsNewCandidate {D : ℕ} {tol : ℝ}
    {S : List (EuclideanSpace ℝ (Fin D))} {xNew : EuclideanSpace ℝ (Fin D)}
    (htol : 0 < tol) (hNodup : S.Nodup) (hNonzero : ∀ x ∈ S, x ≠ 0)
    (hAcc : acceptsNewCandidate tol S xNew) :
    xNew ∉ S ∧ (S ++ [xNew]).Nodup := by
  have hNotMem : xNew ∉ S := fun hxMem ↦ by
    have hle := acceptsNewCandidate_dist_lower_bound hAcc hxMem (hNonzero xNew hxMem)
    simp at hle; linarith [mul_pos htol (norm_pos_iff.mpr (hNonzero xNew hxMem))]
  refine ⟨hNotMem,
    List.nodup_append.mpr ⟨hNodup, List.nodup_singleton xNew, fun a ha b hb hab ↦ ?_⟩⟩
  rw [List.mem_singleton] at hb; subst hb; subst hab; exact hNotMem ha

/-! ### 2. Nonlinear Tikhonov Regularization and Scherzer–Engl–Kunisch Matrix -/

/-- For `0 ≤ γ`, the nonlinear Tikhonov objective is everywhere nonnegative. -/
theorem tikhonovObj_nonneg {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    {γ : ℝ} (hγ : 0 ≤ γ) (xStar x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ tikhonovObj σ a xTrue t δVec γ xStar x := by
  rw [tikhonovObj_apply, regObj_apply]; positivity

/-- On any nonempty compact feasible region `Ω` where `truncModel a t` is continuous, the
nonlinear Tikhonov objective attains a global minimum on `Ω`. -/
theorem exists_isMinOn_tikhonovObj {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (γ : ℝ) (xStar : EuclideanSpace ℝ (Fin D)) {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hΩc : IsCompact Ω) (hΩne : Ω.Nonempty) (hCont : ContinuousOn (truncModel a t) Ω) :
    ∃ xMin ∈ Ω, IsMinOn (tikhonovObj σ a xTrue t δVec γ xStar) Ω xMin := by
  have hSub : ContinuousOn (fun x ↦ truncModel a t x - fullModel a xTrue - δVec) Ω :=
    (hCont.sub continuousOn_const).sub continuousOn_const
  have hTik : ContinuousOn (tikhonovObj σ a xTrue t δVec γ xStar) Ω := by
    rw [tikhonovObj_def, regObj_def]
    exact ((((covInvSqrt σ).continuous.comp_continuousOn hSub).norm).pow 2).add
      (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).norm).pow 2))
  exact hΩc.exists_isMinOn hΩne hTik

/-- Strict increase of the Tikhonov regularization parameter `γ₁ < γ₂` decreases the squared
regularization penalty `‖x - xStar‖^2` along constrained global minimizers on `Ω`. -/
theorem tikhonovObj_penalty_antitone {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) (xStar : EuclideanSpace ℝ (Fin D))
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx₁ : x₁ ∈ Ω)
    (hx₂ : x₂ ∈ Ω) (hMin₁ : IsMinOn (tikhonovObj σ a xTrue t δVec γ₁ xStar) Ω x₁)
    (hMin₂ : IsMinOn (tikhonovObj σ a xTrue t δVec γ₂ xStar) Ω x₂) :
    ‖x₂ - xStar‖ ^ 2 ≤ ‖x₁ - xStar‖ ^ 2 := by
  have h1 := isMinOn_iff.mp hMin₁ x₂ hx₂
  have h2 := isMinOn_iff.mp hMin₂ x₁ hx₁
  simp only [tikhonovObj_apply] at h1 h2
  exact le_of_mul_le_mul_left (a := γ₂ - γ₁) (by linarith) (sub_pos.mpr hγ)

/-- Engl–Kunisch–Neubauer monotonicity for nonlinear Tikhonov regularization: for `0 ≤ γ₁ < γ₂`,
along constrained global minimizers `x₁, x₂ ∈ Ω` of `tikhonovObj`, the squared penalty decreases
while the unregularized data residual increases. -/
theorem tikhonovObj_penalty_and_residual_mono {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (xStar : EuclideanSpace ℝ (Fin D))
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx₁ : x₁ ∈ Ω)
    (hx₂ : x₂ ∈ Ω) (hMin₁ : IsMinOn (tikhonovObj σ a xTrue t δVec γ₁ xStar) Ω x₁)
    (hMin₂ : IsMinOn (tikhonovObj σ a xTrue t δVec γ₂ xStar) Ω x₂) :
    ‖x₂ - xStar‖ ^ 2 ≤ ‖x₁ - xStar‖ ^ 2 ∧
      regObj σ a xTrue t δVec x₁ ≤ regObj σ a xTrue t δVec x₂ := by
  have hPen := tikhonovObj_penalty_antitone σ a xTrue t δVec hγ xStar hx₁ hx₂ hMin₁ hMin₂
  have h1 := isMinOn_iff.mp hMin₁ x₂ hx₂; simp only [tikhonovObj_apply] at h1
  exact ⟨hPen, by linarith [mul_le_mul_of_nonneg_left hPen hγ₁]⟩

/-- For every `0 < γ`, arbitrary `σ : Fin N → ℝ`, and arbitrary Jacobian `jacMat`, the
Scherzer–Engl–Kunisch damped normal matrix `sekMatrix σ jacMat γ` is strictly positive
definite. -/
theorem posDef_sekMatrix {D N : ℕ} (σ : Fin N → ℝ) (jacMat : Matrix (Fin N) (Fin D) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    (sekMatrix σ jacMat γ).PosDef := by
  rw [sekMatrix_def]
  let sInv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ (σ i)⁻¹
  let B : Matrix (Fin N) (Fin D) ℝ := sInv * jacMat
  have hEq : sInv * jacMat * jacMatᵀ * sInv = B * Bᵀ := by
    simp [B, sInv, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hEq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x :=
      Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hBB : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) :=
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg ((Bᵀ *ᵥ x) j)
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    linarith [mul_pos hγ hxx]

/-- For every `0 < γ`, the Scherzer–Engl–Kunisch matrix `sekMatrix σ jacMat γ` is invertible. -/
theorem isUnit_sekMatrix {D N : ℕ} (σ : Fin N → ℝ) (jacMat : Matrix (Fin N) (Fin D) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (sekMatrix σ jacMat γ) :=
  (posDef_sekMatrix σ jacMat hγ).isUnit

/-! ### 3. Coupled Smoothness and Bidirectional Greedy Combination Search -/

/-- The coupled second-difference smoothness functional `coupledSmoothness` is nonnegative. -/
theorem coupledSmoothness_nonneg {D s : ℕ} (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    0 ≤ coupledSmoothness x := by
  rw [coupledSmoothness_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs; · rw [secondDiffSq_apply]; positivity
  · rfl

private lemma secondDiffSq_eq_zero_iff {D : ℕ} (u v w : EuclideanSpace ℝ (Fin D)) :
    secondDiffSq u v w = 0 ↔ w - v = v - u := by
  rw [secondDiffSq_apply, sq_eq_zero_iff, norm_eq_zero, two_smul]
  have hEq : u - (v + v) + w = (w - v) - (v - u) := by abel
  rw [hEq, sub_eq_zero]

/-- The coupled second-difference smoothness `coupledSmoothness x` vanishes if and only if all
consecutive first differences `x(i + 1) - x(i)` and `x(i) - x(i - 1)` coincide for `1 ≤ i` and
`i + 1 < s`. -/
theorem coupledSmoothness_eq_zero_iff {D s : ℕ} (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    coupledSmoothness x = 0 ↔
      ∀ (i : ℕ) (hi : 1 ≤ i) (hs : i + 1 < s),
        x ⟨i + 1, hs⟩ - x ⟨i, by omega⟩ = x ⟨i, by omega⟩ - x ⟨i - 1, by omega⟩ := by
  rw [coupledSmoothness_def, Finset.sum_eq_zero_iff_of_nonneg]
  · refine ⟨fun h i hi hs ↦ ?_, fun h i hMem ↦ ?_⟩
    · have hi0 := h i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
      simp only [hs, ↓reduceDIte, secondDiffSq_eq_zero_iff] at hi0
      exact hi0
    · split_ifs with hs
      · exact (secondDiffSq_eq_zero_iff _ _ _).mpr (h i (Finset.mem_Icc.mp hMem).1 hs)
      · rfl
  · intro i _; split_ifs; · rw [secondDiffSq_apply]; positivity
    · rfl

/-- For `2 ≤ s`, `coupledSmoothness x = 0` holds if and only if `x` is affine-linear in the
wavelength index: `x i = x 0 + i • (x 1 - x 0)` for every `i : Fin s`. -/
theorem coupledSmoothness_eq_zero_iff_affine {D s : ℕ} (hs : 2 ≤ s)
    (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    coupledSmoothness x = 0 ↔
      ∀ i : Fin s,
        x i = x ⟨0, by omega⟩ + (i.1 : ℝ) • (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) := by
  rw [coupledSmoothness_eq_zero_iff]
  let x₀ := x ⟨0, by omega⟩
  let d := x ⟨1, by omega⟩ - x ⟨0, by omega⟩
  refine ⟨fun hDiff ⟨k, hk⟩ ↦ ?_, fun hAff i hi hlt ↦ ?_⟩
  · revert hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm0 := ih m (by omega) (by omega)
        have hSub : x ⟨m + 2, hk⟩ - x ⟨m + 1, by omega⟩ = d := by
          rw [hDiff (m + 1) (by omega) hk]
          change x ⟨m + 1, _⟩ - x ⟨m, _⟩ = d
          rw [hm1, hm0]; dsimp only [d]; push_cast; rw [add_smul, one_smul]; abel
        have hCast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        calc x ⟨m + 2, hk⟩
          = x ⟨m + 1, by omega⟩ + (x ⟨m + 2, hk⟩ - x ⟨m + 1, by omega⟩) := by abel
          _ = (x₀ + ((m + 1 : ℕ) : ℝ) • d) + d := by rw [hSub, hm1]
          _ = x₀ + ((m + 2 : ℕ) : ℝ) • d := by rw [← hCast, add_smul, one_smul, add_assoc]
  · have hNext : x ⟨i + 1, hlt⟩ = x₀ + ((i + 1 : ℕ) : ℝ) • d := hAff ⟨i + 1, hlt⟩
    have hMid : x ⟨i, by omega⟩ = x₀ + (i : ℝ) • d := hAff ⟨i, by omega⟩
    have hPrev : x ⟨i - 1, by omega⟩ = x₀ + ((i - 1 : ℕ) : ℝ) • d := hAff ⟨i - 1, by omega⟩
    have hCast : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show i - 1 + 1 = i by omega).symm
    rw [hNext, hMid, hPrev]; push_cast; rw [hCast, add_smul, add_smul, one_smul]; abel

private lemma foldl_argmin_spec {α : Type*} (cost : α → ℝ) (as : List α) :
    ∀ a : α,
      let res := as.foldl
        (fun best cur ↦ if cost cur < best.2 then (cur, cost cur) else best) (a, cost a)
      res.2 = cost res.1 ∧ res.1 ∈ a :: as ∧ ∀ y ∈ a :: as, cost res.1 ≤ cost y := by
  induction as with
  | nil => intro a; simp
  | cons b bs ih =>
    intro a; dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hEq, hMem, hMin⟩ := ih b
      refine ⟨hEq, List.mem_cons_of_mem a hMem, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with hyEq | hy'
      · rw [hyEq]; exact (hMin b List.mem_cons_self).trans hlt.le
      · exact hMin y hy'
    · obtain ⟨hEq, hMem, hMin⟩ := ih a
      refine ⟨hEq, ?_, fun y hy ↦ ?_⟩
      · rcases List.mem_cons.mp hMem with hEqA | hbs
        · rw [hEqA]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hbs)
      · rcases List.mem_cons.mp hy with hyA | hy'
        · rw [hyA]; exact hMin a List.mem_cons_self
        · rcases List.mem_cons.mp hy' with hyB | hy''
          · rw [hyB]; exact (hMin a List.mem_cons_self).trans (not_lt.mp hlt)
          · exact hMin y (List.mem_cons_of_mem a hy'')

/-- On every nonempty candidate list `l`, `firstArgmin cost l` returns an element `b ∈ l`
attaining the global minimum of `cost` over `l`. -/
theorem exists_mem_firstArgmin {α : Type*} (cost : α → ℝ) {l : List α} (hl : l ≠ []) :
    ∃ b ∈ l, firstArgmin cost l = some b ∧ ∀ y ∈ l, cost b ≤ cost y := by
  match l with
  | [] => contradiction
  | a :: as =>
    rw [firstArgmin_cons]
    obtain ⟨_, hMem, hMin⟩ := foldl_argmin_spec cost as a
    exact ⟨_, hMem, rfl, hMin⟩

/-- For any nonempty candidate list `cands`, `greedyChooseLeft cands xMid xRight` returns a
member of `cands` minimizing the leftward second finite difference
`secondDiffSq · xMid xRight`. -/
theorem exists_mem_greedyChooseLeft {D : ℕ} {cands : List (EuclideanSpace ℝ (Fin D))}
    (hcands : cands ≠ []) (xMid xRight : EuclideanSpace ℝ (Fin D)) :
    ∃ b ∈ cands, greedyChooseLeft cands xMid xRight = some b ∧
      ∀ y ∈ cands, secondDiffSq b xMid xRight ≤ secondDiffSq y xMid xRight := by
  rw [greedyChooseLeft_def]
  exact exists_mem_firstArgmin (fun x ↦ secondDiffSq x xMid xRight) hcands

/-- For any nonempty candidate list `cands`, `greedyChooseRight cands xLeft xMid` returns a
member of `cands` minimizing the rightward second finite difference
`secondDiffSq xLeft xMid ·`. -/
theorem exists_mem_greedyChooseRight {D : ℕ} {cands : List (EuclideanSpace ℝ (Fin D))}
    (hcands : cands ≠ []) (xLeft xMid : EuclideanSpace ℝ (Fin D)) :
    ∃ b ∈ cands, greedyChooseRight cands xLeft xMid = some b ∧
      ∀ y ∈ cands, secondDiffSq xLeft xMid b ≤ secondDiffSq xLeft xMid y := by
  rw [greedyChooseRight_def]
  exact exists_mem_firstArgmin (fun x ↦ secondDiffSq xLeft xMid x) hcands

/-- For any seed middle index `z` (`1 ≤ z` and `z + 1 < s`), `coupledSmoothness x` decomposes as
the sum of the seed second difference at `(z - 1, z, z + 1)`, the leftward second differences
over `k + 1 < z`, and the rightward second differences over `z + 2 ≤ r < s`. -/
theorem coupledSmoothness_eq_seed_add_left_add_right {D s : ℕ}
    (x : Fin s → EuclideanSpace ℝ (Fin D)) (z : ℕ) (hz1 : 1 ≤ z) (hz2 : z + 1 < s) :
    coupledSmoothness x =
      secondDiffSq (x ⟨z - 1, by omega⟩) (x ⟨z, by omega⟩) (x ⟨z + 1, hz2⟩) +
        (∑ k : Fin s, if hk : k.1 + 1 < z then
          secondDiffSq (x k) (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩) else 0) +
        ∑ r : Fin s, if hr : z + 2 ≤ r.1 then
          secondDiffSq (x ⟨r.1 - 2, by omega⟩) (x ⟨r.1 - 1, by omega⟩) (x r) else 0 := by
  rw [coupledSmoothness_def]
  let f : ℕ → ℝ := fun i ↦ if h : i + 1 < s then
    secondDiffSq (x ⟨i - 1, by omega⟩) (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩) else 0
  change ∑ i ∈ Finset.Icc 1 (s - 2), f i = _
  have hPart : Finset.Icc 1 (s - 2) = insert z (Finset.Ico 1 z ∪ Finset.Ico (z + 1) (s - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
  have hNotMem : z ∉ Finset.Ico 1 z ∪ Finset.Ico (z + 1) (s - 1) := by
    simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hDisj : Disjoint (Finset.Ico 1 z) (Finset.Ico (z + 1) (s - 1)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hPart, Finset.sum_insert hNotMem, Finset.sum_union hDisj]
  have hfZ : f z = secondDiffSq (x ⟨z - 1, by omega⟩) (x ⟨z, by omega⟩) (x ⟨z + 1, hz2⟩) := by
    simp [f, hz2]
  have hLeft : ∑ i ∈ Finset.Ico 1 z, f i = ∑ k : Fin s, if hk : k.1 + 1 < z then
      secondDiffSq (x k) (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩) else 0 := by
    have hEqTerm : ∀ k : Fin s, (if hk : k.1 + 1 < z then
        secondDiffSq (x k) (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩) else 0) =
        if k.1 + 1 < z then f (k.1 + 1) else 0 := fun k ↦ by
      split_ifs with hk
      · have hlt : k.1 + 2 < s := by omega
        simp only [f, hlt, ↓reduceDIte]
        have hk0 : (⟨k.1 + 1 - 1, by omega⟩ : Fin s) = k := by ext; simp
        rw [hk0]
      · rfl
    simp_rw [hEqTerm, ← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.mpr ⟨by omega, hk⟩
    · intro k₁ _ k₂ _ hEq; ext; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  have hRight : ∑ i ∈ Finset.Ico (z + 1) (s - 1), f i = ∑ r : Fin s, if hr : z + 2 ≤ r.1 then
      secondDiffSq (x ⟨r.1 - 2, by omega⟩) (x ⟨r.1 - 1, by omega⟩) (x r) else 0 := by
    have hEqTerm : ∀ r : Fin s, (if hr : z + 2 ≤ r.1 then
        secondDiffSq (x ⟨r.1 - 2, by omega⟩) (x ⟨r.1 - 1, by omega⟩) (x r) else 0) =
        if z + 2 ≤ r.1 then f (r.1 - 1) else 0 := fun r ↦ by
      split_ifs with hr
      · have hlt : r.1 - 1 + 1 < s := by omega
        simp only [f, hlt, ↓reduceDIte]
        have hr0 : (⟨r.1 - 2, by omega⟩ : Fin s) = ⟨r.1 - 1 - 1, by omega⟩ := by ext; dsimp; omega
        have hr2 : r = ⟨r.1 - 1 + 1, hlt⟩ := by ext; dsimp; omega
        rw [hr0, ← hr2]
      · rfl
    simp_rw [hEqTerm, ← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun r _ ↦ r.1 - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂; ext; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨⟨i + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  rw [hfZ, hLeft, hRight, add_assoc]

/-- For a three-wavelength window (`s = 3`), `coupledSmoothness x` equals
`secondDiffSq (x 0) (x 1) (x 2)`. -/
theorem coupledSmoothness_fin_three {D : ℕ} (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    coupledSmoothness x = secondDiffSq (x 0) (x 1) (x 2) := by
  rw [coupledSmoothness_def]
  have hIcc : Finset.Icc 1 (3 - 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton]; simp

/-- Total number of second finite difference evaluations performed across all seed positions and
inner leftward/rightward candidate loops for candidate list cardinalities `nCand : Fin s → ℕ`. -/
def greedyEvalCount {s : ℕ} (nCand : Fin s → ℕ) : ℕ :=
  ∑ z ∈ Finset.Icc 1 (s - 2), if h : z + 1 < s then
    nCand ⟨z - 1, by omega⟩ * nCand ⟨z, by omega⟩ * nCand ⟨z + 1, h⟩ *
      (1 + (∑ k ∈ Finset.Iio ⟨z - 1, by omega⟩, nCand k) + ∑ k ∈ Finset.Ioi ⟨z + 1, h⟩, nCand k)
  else 0

/-- Unapplied equation lemma for `greedyEvalCount`. -/
theorem greedyEvalCount_def {s : ℕ} :
    greedyEvalCount (s := s) = fun nCand ↦ ∑ z ∈ Finset.Icc 1 (s - 2), if h : z + 1 < s then
      nCand ⟨z - 1, by omega⟩ * nCand ⟨z, by omega⟩ * nCand ⟨z + 1, h⟩ *
        (1 + (∑ k ∈ Finset.Iio ⟨z - 1, by omega⟩, nCand k) + ∑ k ∈ Finset.Ioi ⟨z + 1, h⟩, nCand k)
    else 0 := by rfl

/-- Pointwise evaluation of `greedyEvalCount`. -/
@[simp, grind =]
theorem greedyEvalCount_apply {s : ℕ} (nCand : Fin s → ℕ) :
    greedyEvalCount nCand = ∑ z ∈ Finset.Icc 1 (s - 2), if h : z + 1 < s then
      nCand ⟨z - 1, by omega⟩ * nCand ⟨z, by omega⟩ * nCand ⟨z + 1, h⟩ *
        (1 + (∑ k ∈ Finset.Iio ⟨z - 1, by omega⟩, nCand k) + ∑ k ∈ Finset.Ioi ⟨z + 1, h⟩, nCand k)
    else 0 := by rfl

/-- The total number of second-difference evaluations `greedyEvalCount nCand` is bounded above by
`(∑ j, nCand j) * ∑_{z=1}^{s-2} nCand(z - 1) nCand(z) nCand(z + 1)` with exact constant `1`. -/
theorem greedyEvalCount_le_sum_mul {s : ℕ} (nCand : Fin s → ℕ) :
    greedyEvalCount nCand ≤ (∑ j : Fin s, nCand j) * ∑ z ∈ Finset.Icc 1 (s - 2),
      if h : z + 1 < s then nCand ⟨z - 1, by omega⟩ * nCand ⟨z, by omega⟩ * nCand ⟨z + 1, h⟩
      else 0 := by
  rw [greedyEvalCount_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  split_ifs with h
  · let iL : Fin s := ⟨z - 1, by omega⟩; let iM : Fin s := ⟨z, by omega⟩
    let iR : Fin s := ⟨z + 1, h⟩; let prod3 := nCand iL * nCand iM * nCand iR
    change prod3 * (1 + (∑ k ∈ Finset.Iio iL, nCand k) + ∑ k ∈ Finset.Ioi iR, nCand k) ≤
      (∑ j : Fin s, nCand j) * prod3
    by_cases hZero : prod3 = 0
    · simp [hZero]
    · have hPosL : 1 ≤ nCand iL := by
        by_contra hc; exact hZero (by simp [prod3, show nCand iL = 0 by omega])
      let seeds : Finset (Fin s) := {iL, iM, iR}
      let outer : Finset (Fin s) := Finset.Iio iL ∪ Finset.Ioi iR
      have hDisjLR : Disjoint (Finset.Iio iL) (Finset.Ioi iR) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [Finset.mem_Iio, Finset.mem_Ioi, Fin.lt_def, iL, iR] at hk1 hk2; omega
      have hDisjSO : Disjoint seeds outer :=
        Finset.disjoint_left.mpr fun k hkS hkO ↦ by
          simp only [seeds, outer, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_Ioi, Fin.ext_iff, Fin.lt_def, iL, iM, iR] at hkS hkO; omega
      have hSumLe : ∑ k ∈ seeds ∪ outer, nCand k ≤ ∑ j : Fin s, nCand j :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_union hDisjSO, Finset.sum_union hDisjLR] at hSumLe
      have hSeedGe : 1 ≤ ∑ k ∈ seeds, nCand k :=
        hPosL.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp [seeds]))
      have hInnerLe : 1 + (∑ k ∈ Finset.Iio iL, nCand k) + ∑ k ∈ Finset.Ioi iR, nCand k ≤
          ∑ j : Fin s, nCand j := by omega
      exact (Nat.mul_le_mul_left prod3 hInnerLe).trans_eq (Nat.mul_comm _ _)
  · simp

/-! ### 4. Coupled Bayesian MAP Estimation, Phillips–Twomey Regularity, and Residual Laws -/

private lemma postDensity_nonneg {D N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hVol : 0 < volume.real Ω) (δ : ℝ) (σ : Fin N → ℝ)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ postDensity Ω δ σ fModel eVec x := by
  rw [postDensity_apply, obsDensity_apply, priorDensity_apply]
  have h1 : 0 ≤ (2 * Real.pi) ^ (-(N : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ |(scaledCovMatrix δ σ).det| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  have h4 : 0 ≤ Set.indicator Ω (fun _ ↦ (volume.real Ω)⁻¹) x :=
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hVol.le) x
  positivity

private lemma postDensity_pos_of_mem {D N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {δ : ℝ} (hδ : 0 < δ) {σ : Fin N → ℝ} (hσ : ∀ i, 0 < σ i) (hVol : 0 < volume.real Ω)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ Ω) :
    0 < postDensity Ω δ σ fModel eVec x := by
  rw [postDensity_apply, obsDensity_apply, priorDensity_apply, Set.indicator_of_mem hx]
  have hDet : 0 < (scaledCovMatrix δ σ).det := by
    rw [scaledCovMatrix_def, covMatrix_def, Matrix.det_smul, Matrix.det_diagonal,
      Fintype.card_fin]
    exact mul_pos (pow_pos (sq_pos_of_pos hδ) N) (Finset.prod_pos fun i _ ↦ sq_pos_of_pos (hσ i))
  have h1 : 0 < (2 * Real.pi) ^ (-(N : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < |(scaledCovMatrix δ σ).det| ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hDet.ne') _
  have h4 : 0 < (volume.real Ω)⁻¹ := inv_pos.mpr hVol
  positivity

/-- Under positive noise scales `0 < δ j`, positive standard deviations `0 < σ j i`, positive
prior volume `0 < volume.real Ω`, and feasible components `x₀ j ∈ Ω`, maximizing the uncoupled
joint posterior `uncoupledJointPostDensity` on `Set.univ` is equivalent to maximizing each
single-wavelength posterior `postDensity` independently on `Set.univ`. -/
theorem isMaxOn_uncoupledJointPostDensity_iff {D N s : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {δ : Fin s → ℝ} {σ : Fin s → Fin N → ℝ}
    (hδ : ∀ j, 0 < δ j) (hσ : ∀ j i, 0 < σ j i) (hVol : 0 < volume.real Ω)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N))
    {x₀ : Fin s → EuclideanSpace ℝ (Fin D)} (hx₀ : ∀ j, x₀ j ∈ Ω) :
    IsMaxOn (uncoupledJointPostDensity Ω δ σ fModel eVec) Set.univ x₀ ↔
      ∀ j : Fin s, IsMaxOn (postDensity Ω (δ j) (σ j) (fModel j) (eVec j)) Set.univ (x₀ j) := by
  simp only [isMaxOn_iff, mem_univ, forall_true_left]
  refine ⟨fun hMax j₀ y ↦ ?_, fun hMax x ↦ ?_⟩
  · have hUpd := hMax (Function.update x₀ j₀ y)
    simp only [uncoupledJointPostDensity_apply] at hUpd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self] at hUpd
    have hRestEq : (∏ j ∈ Finset.univ.erase j₀,
        postDensity Ω (δ j) (σ j) (fModel j) (eVec j) (Function.update x₀ j₀ y j)) =
        ∏ j ∈ Finset.univ.erase j₀, postDensity Ω (δ j) (σ j) (fModel j) (eVec j) (x₀ j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hRestEq] at hUpd
    exact le_of_mul_le_mul_right hUpd (Finset.prod_pos fun j _ ↦
      postDensity_pos_of_mem (hδ j) (hσ j) hVol (fModel j) (eVec j) (hx₀ j))
  · simp only [uncoupledJointPostDensity_apply]
    exact Finset.prod_le_prod₀
      (fun j _ ↦ postDensity_nonneg hVol (δ j) (σ j) (fModel j) (eVec j) (x j))
      (fun j _ ↦ hMax j (x j))

/-- Without Tikhonov damping (`ρ = 0`), whenever `2 ≤ s` and `1 ≤ D`, `twomeyPenalty 0` admits a
nonzero linear-wavelength vector `v ≠ 0` with `twomeyPenalty 0 v = 0`. -/
theorem exists_ne_zero_twomeyPenalty_zero {D s : ℕ} (hs : 2 ≤ s) (hD : 1 ≤ D) :
    ∃ v : Fin s → EuclideanSpace ℝ (Fin D), v ≠ 0 ∧ twomeyPenalty 0 v = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  refine ⟨fun i ↦ (i.1 : ℝ) • e₀, fun hv ↦ ?_, ?_⟩
  · have hv1 : ((1 : ℕ) : ℝ) • e₀ = 0 := congr_fun hv ⟨1, by omega⟩
    have hvNorm : ‖((1 : ℕ) : ℝ) • e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    rw [hv1, norm_zero] at hvNorm; norm_num at hvNorm
  · rw [twomeyPenalty_apply, zero_mul, add_zero, coupledSmoothness_eq_zero_iff_affine hs]
    intro i; simp

/-- The Phillips–Twomey–Tikhonov penalty dominates `ρ * ∑ i, ‖x i‖^2`. -/
theorem twomeyPenalty_coercive {D s : ℕ} (ρ : ℝ) (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    ρ * ∑ i : Fin s, ‖x i‖ ^ 2 ≤ twomeyPenalty ρ x := by
  rw [twomeyPenalty_apply]; linarith [coupledSmoothness_nonneg x]

/-- For every `0 < ρ`, `twomeyPenalty ρ` is strictly positive on every nonzero multi-wavelength
vector `x ≠ 0`. -/
theorem twomeyPenalty_pos_of_ne_zero {D s : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin s → EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) :
    0 < twomeyPenalty ρ x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hSumPos : 0 < ∑ i : Fin s, ‖x i‖ ^ 2 := Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖x i‖)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  exact (mul_pos hρ hSumPos).trans_le (twomeyPenalty_coercive ρ x)

private lemma twomeyJointPostKernel_eq_of_mem {D N s : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (σ : Fin s → Fin N → ℝ) (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) (γ ρ : ℝ)
    {x : Fin s → EuclideanSpace ℝ (Fin D)} (hx : ∀ j, x j ∈ Ω) :
    twomeyJointPostKernel Ω σ fModel eVec γ ρ x =
      Real.exp (-(1 / 2 : ℝ) * twomeyRegObj σ fModel eVec γ ρ x) := by
  rw [twomeyJointPostKernel_apply, twomeyRegObj_apply,
    Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx j) _, mul_one]
  congr 1; ring

private lemma twomeyJointPostKernel_eq_zero_of_not_mem {D N s : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (σ : Fin s → Fin N → ℝ) (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) (γ ρ : ℝ)
    {x : Fin s → EuclideanSpace ℝ (Fin D)} (hx : ¬ ∀ j, x j ∈ Ω) :
    twomeyJointPostKernel Ω σ fModel eVec γ ρ x = 0 := by
  push Not at hx; obtain ⟨j₀, hj₀⟩ := hx
  rw [twomeyJointPostKernel_apply,
    Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _), mul_zero]

/-- When `Ω` is nonempty, `x₀` maximizes the coupled posterior kernel `twomeyJointPostKernel` on
`Set.univ` iff every component `x₀ j` lies in `Ω` and `x₀` minimizes `twomeyRegObj` on
`{x | ∀ j, x j ∈ Ω}`. -/
theorem isMaxOn_twomeyJointPostKernel_iff_isMinOn_twomeyRegObj {D N s : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} (hΩ : Ω.Nonempty)
    (σ : Fin s → Fin N → ℝ) (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) (γ ρ : ℝ) (x₀ : Fin s → EuclideanSpace ℝ (Fin D)) :
    IsMaxOn (twomeyJointPostKernel Ω σ fModel eVec γ ρ) Set.univ x₀ ↔
      (∀ j, x₀ j ∈ Ω) ∧ IsMinOn (twomeyRegObj σ fModel eVec γ ρ) {x | ∀ j, x j ∈ Ω} x₀ := by
  simp only [isMaxOn_iff, isMinOn_iff, mem_univ, Set.mem_ofPred_eq, forall_true_left]
  refine ⟨fun hMax ↦ ?_, ?_⟩
  · have hx₀ : ∀ j, x₀ j ∈ Ω := by
      by_contra hNot; obtain ⟨p, hp⟩ := hΩ; have hLe := hMax (fun _ ↦ p)
      rw [twomeyJointPostKernel_eq_of_mem σ fModel eVec γ ρ (fun _ ↦ hp),
        twomeyJointPostKernel_eq_zero_of_not_mem σ fModel eVec γ ρ hNot] at hLe
      linarith [Real.exp_pos (-(1 / 2 : ℝ) * twomeyRegObj σ fModel eVec γ ρ (fun _ ↦ p))]
    refine ⟨hx₀, fun x hx ↦ ?_⟩
    have hLe := hMax x
    rw [twomeyJointPostKernel_eq_of_mem σ fModel eVec γ ρ hx,
      twomeyJointPostKernel_eq_of_mem σ fModel eVec γ ρ hx₀, Real.exp_le_exp] at hLe
    linarith
  · rintro ⟨hx₀, hMin⟩ x
    by_cases hx : ∀ j, x j ∈ Ω
    · rw [twomeyJointPostKernel_eq_of_mem σ fModel eVec γ ρ hx,
        twomeyJointPostKernel_eq_of_mem σ fModel eVec γ ρ hx₀, Real.exp_le_exp]
      linarith [hMin x hx]
    · rw [twomeyJointPostKernel_eq_zero_of_not_mem σ fModel eVec γ ρ hx,
        twomeyJointPostKernel_eq_of_mem σ fModel eVec γ ρ hx₀]
      exact (Real.exp_pos _).le

/-- Engl–Kunisch–Neubauer monotonicity for `twomeyRegObj`: for `0 ≤ γ₁ < γ₂`, along constrained
minimizers `x₁, x₂`, `twomeyPenalty ρ` is antitone while the coupled residual is monotone. -/
theorem twomeyRegObj_penalty_and_residual_mono {D N s : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (σ : Fin s → Fin N → ℝ) (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (ρ : ℝ)
    {x₁ x₂ : Fin s → EuclideanSpace ℝ (Fin D)} (hx₁ : ∀ j, x₁ j ∈ Ω) (hx₂ : ∀ j, x₂ j ∈ Ω)
    (hMin₁ : IsMinOn (twomeyRegObj σ fModel eVec γ₁ ρ) {x | ∀ j, x j ∈ Ω} x₁)
    (hMin₂ : IsMinOn (twomeyRegObj σ fModel eVec γ₂ ρ) {x | ∀ j, x j ∈ Ω} x₂) :
    twomeyPenalty ρ x₂ ≤ twomeyPenalty ρ x₁ ∧
      (∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x₁ j) - eVec j)‖ ^ 2) ≤
        ∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x₂ j) - eVec j)‖ ^ 2 := by
  have h1 := isMinOn_iff.mp hMin₁ x₂ hx₂
  have h2 := isMinOn_iff.mp hMin₂ x₁ hx₁
  simp only [twomeyRegObj_apply] at h1 h2
  have hPen : twomeyPenalty ρ x₂ ≤ twomeyPenalty ρ x₁ :=
    le_of_mul_le_mul_left (a := γ₂ - γ₁) (by linarith) (sub_pos.mpr hγ)
  exact ⟨hPen, by linarith [mul_le_mul_of_nonneg_left hPen hγ₁]⟩

/-- Two-regime discrepancy bounds for `dynamicMorozovResidual`: for `0 < r₀` and `τ ≤ θ`, the
proposed target residual always satisfies `τ * r₀ ≤ dynamicMorozovResidual s τ τ₁ τ₂ θ r₀`, stays
at most `θ * r₀` when `max (2 * τ₁ * s) (τ * r₀) ≤ θ * r₀`, and switches to
`max (2 * τ₂ * s) (θ * r₀) ≥ θ * r₀` when `θ * r₀ < max (2 * τ₁ * s) (τ * r₀)`. -/
theorem dynamicMorozovResidual_bounds (s : ℕ) {τ τ₁ τ₂ θ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hτθ : τ ≤ θ) :
    τ * r₀ ≤ dynamicMorozovResidual s τ τ₁ τ₂ θ r₀ ∧
      (max (2 * τ₁ * (s : ℝ)) (τ * r₀) ≤ θ * r₀ →
        dynamicMorozovResidual s τ τ₁ τ₂ θ r₀ = max (2 * τ₁ * (s : ℝ)) (τ * r₀) ∧
          dynamicMorozovResidual s τ τ₁ τ₂ θ r₀ ≤ θ * r₀) ∧
      (θ * r₀ < max (2 * τ₁ * (s : ℝ)) (τ * r₀) →
        dynamicMorozovResidual s τ τ₁ τ₂ θ r₀ = max (2 * τ₂ * (s : ℝ)) (θ * r₀) ∧
          θ * r₀ ≤ dynamicMorozovResidual s τ τ₁ τ₂ θ r₀) := by
  rw [dynamicMorozovResidual_def]; dsimp only
  have hIff : (max (2 * τ₁ * (s : ℝ)) (τ * r₀) / r₀ > θ) ↔
      θ * r₀ < max (2 * τ₁ * (s : ℝ)) (τ * r₀) := lt_div_iff₀ hr₀
  have hτLeθ : τ * r₀ ≤ θ * r₀ := mul_le_mul_of_nonneg_right hτθ hr₀.le
  split_ifs with hGt
  · exact ⟨hτLeθ.trans (le_max_right _ _), fun hLe ↦ absurd (hIff.mp hGt) (not_lt.mpr hLe),
      fun _ ↦ ⟨rfl, le_max_right _ _⟩⟩
  · exact ⟨le_max_right _ _, fun hLe ↦ ⟨rfl, hLe⟩, fun hCond ↦ absurd (hIff.mpr hCond) hGt⟩

private lemma bochner_integrable_and_integral_finset_sum {ι Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (s : Finset ι) {f : ι → Θ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨hIntT, hSumT⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hIntA := hf a (Finset.mem_insert_self a t)
    simp_rw [Finset.sum_insert hat]
    exact ⟨hIntA.add hIntT, by rw [integral_add hIntA hIntT, hSumT]⟩

/-- For Gaussian measurement perturbations `ξ j i` with mean `0` and variance `(δ j * σ j i)^2`
and `0 < σ j i`, the expected sum of squared normalized residuals across `s` wavelengths in `ℝ^N`
equals `∑_{j=1}^s N * (δ j)^2`. -/
theorem integral_coupled_residual_sq_eq {N s : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (δ : Fin s → ℝ) {σ : Fin s → Fin N → ℝ} (hσ : ∀ j i, 0 < σ j i)
    (fTrue : Fin s → EuclideanSpace ℝ (Fin N)) (ξ : Fin s → Fin N → Θ → ℝ)
    (hLaw : ∀ j i, HasLaw (ξ j i) (gaussianReal 0 ⟨(δ j * σ j i) ^ 2, sq_nonneg _⟩) μ) :
    ∫ ω, (∑ j : Fin s,
        ‖covInvSqrt (σ j) (fTrue j - (fTrue j + WithLp.toLp 2 fun i ↦ ξ j i ω))‖ ^ 2) ∂μ =
      ∑ j : Fin s, (N : ℝ) * (δ j) ^ 2 := by
  have hPointwise : ∀ ω : Θ, (∑ j : Fin s,
      ‖covInvSqrt (σ j) (fTrue j - (fTrue j + WithLp.toLp 2 fun i ↦ ξ j i ω))‖ ^ 2) =
      ∑ j : Fin s, ∑ i : Fin N, (σ j i)⁻¹ ^ 2 * (ξ j i ω) ^ 2 := fun ω ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hCoord :
          (covInvSqrt (σ j) (fTrue j - (fTrue j + WithLp.toLp 2 fun k ↦ ξ j k ω))).ofLp i =
            -(σ j i)⁻¹ * ξ j i ω := by
        rw [sub_add_cancel_left, map_neg]
        change -(covInvSqrt (σ j) (WithLp.toLp 2 fun k ↦ ξ j k ω)).ofLp i = _
        rw [covInvSqrt_apply_ofLp]; ring
      change
        ‖(covInvSqrt (σ j) (fTrue j - (fTrue j + WithLp.toLp 2 fun k ↦ ξ j k ω))).ofLp i‖ ^ 2 =
          (σ j i)⁻¹ ^ 2 * (ξ j i ω) ^ 2
      rw [Real.norm_eq_abs, sq_abs, hCoord]; ring
  have hIntTerm : ∀ j i, Integrable (fun ω ↦ (σ j i)⁻¹ ^ 2 * (ξ j i ω) ^ 2) μ := fun j i ↦ by
    let v : ℝ≥0 := ⟨(δ j * σ j i) ^ 2, sq_nonneg _⟩
    have hMem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
    exact ((hLaw j i).integrable_comp hMem.integrable_sq).const_mul _
  simp_rw [hPointwise]
  rw [(bochner_integrable_and_integral_finset_sum μ _ fun j _ ↦
    (bochner_integrable_and_integral_finset_sum μ _ fun i _ ↦ hIntTerm j i).1).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(bochner_integrable_and_integral_finset_sum μ _ fun i _ ↦ hIntTerm j i).2]
  have hCoordExp : ∀ i : Fin N, ∫ ω, (σ j i)⁻¹ ^ 2 * (ξ j i ω) ^ 2 ∂μ = (δ j) ^ 2 := fun i ↦ by
    let v : ℝ≥0 := ⟨(δ j * σ j i) ^ 2, sq_nonneg _⟩
    have hSq : ∫ ω, (ξ j i ω) ^ 2 ∂μ = (δ j * σ j i) ^ 2 := by
      have hComp : ∫ ω, (ξ j i ω) ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
        simpa [Function.comp_def] using (hLaw j i).integral_comp (f := fun x : ℝ ↦ x ^ 2)
          (continuous_pow 2).aestronglyMeasurable
      rw [hComp, TauCeti.Probability.integral_sq_gaussianReal 0 v]; simp [v]; rfl
    have hNe : σ j i ≠ 0 := (hσ j i).ne'
    rw [integral_const_mul, hSq]; field_simp [hNe]
  simp_rw [hCoordExp]; simp

/-- Under unit noise scale `δ j = 1`, the expected coupled normalized squared residual across `s`
wavelengths and `N` particle radii equals `N * s`. -/
theorem integral_coupled_residual_sq_unit_scale {N s : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) {σ : Fin s → Fin N → ℝ} (hσ : ∀ j i, 0 < σ j i)
    (fTrue : Fin s → EuclideanSpace ℝ (Fin N)) (ξ : Fin s → Fin N → Θ → ℝ)
    (hLaw : ∀ j i, HasLaw (ξ j i) (gaussianReal 0 ⟨(σ j i) ^ 2, sq_nonneg _⟩) μ) :
    ∫ ω, (∑ j : Fin s,
        ‖covInvSqrt (σ j) (fTrue j - (fTrue j + WithLp.toLp 2 fun i ↦ ξ j i ω))‖ ^ 2) ∂μ =
      (N : ℝ) * (s : ℝ) := by
  have hLaw1 : ∀ j i, HasLaw (ξ j i) (gaussianReal 0 ⟨((1 : ℝ) * σ j i) ^ 2, sq_nonneg _⟩) μ :=
    fun j i ↦ by simpa using hLaw j i
  rw [integral_coupled_residual_sq_eq μ (fun _ ↦ 1) hσ fTrue ξ hLaw1]; simp [mul_comm]

/-- Concrete three-radius single-wavelength Gaussian check (`N = 3`, `s = 1`) on the product
measure `Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)`: the expected squared normalized residual
equals `3` and is strictly unequal to `2 * 1`. -/
theorem coupled_residual_expectation_ne_two_mul_s :
    let μ : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
    let σ : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1
    let fTrue : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    (∫ ω, (∑ j : Fin 1,
        ‖covInvSqrt (σ j) (fTrue j - (fTrue j + WithLp.toLp 2 fun i ↦ ω i))‖ ^ 2) ∂μ) = 3 ∧
      (∫ ω, (∑ j : Fin 1,
          ‖covInvSqrt (σ j) (fTrue j - (fTrue j + WithLp.toLp 2 fun i ↦ ω i))‖ ^ 2) ∂μ) ≠
        2 * (1 : ℝ) := by
  dsimp only
  let μ : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
  have hLaw : ∀ (_ : Fin 1) (i : Fin 3),
      HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩) μ := by
    intro _ i
    have hOne : (⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [hOne]; exact (measurePreserving_eval (μ := fun _ : Fin 3 ↦ gaussianReal 0 1) i).hasLaw
  have hExp := integral_coupled_residual_sq_unit_scale μ (σ := fun _ _ ↦ 1)
    (fun _ _ ↦ zero_lt_one) (fun _ ↦ 0) (fun _ i ω ↦ ω i) hLaw
  have hThree : ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hThree] at hExp
  exact ⟨hExp, by rw [hExp]; norm_num⟩

end Papers.arxiv_1612_05834
