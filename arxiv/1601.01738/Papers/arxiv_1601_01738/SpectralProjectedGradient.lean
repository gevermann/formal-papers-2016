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

public import Papers.arxiv_1601_01738.RayleighOptimization
public import Papers.arxiv_1601_01738.SphereProjectionGeometry
public import Papers.arxiv_1601_01738.TEiCP

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Spectral Projected Gradient Method (`SPG1`) and Convergence Theory for TEiCP

Formalization of Section 3 (`lines 255–314`) of Yu–Song–Xu–Yu (`arXiv:1601.01738v1`):

1. **Barzilai–Borwein safeguarded stepsize (`spgBBStep`)**: `Step 4` of Algorithms 1 and 2
   (`lines 272–274`, `327–329`), remaining in `[β_min, β_max]`.
2. **SPG1 Armijo line search `(8)` and normalization boundary (`lines 262–276`)**:
   - Finite termination `exists_spg1_armijo` of backtracking `(8)` using Lemma 1
     (`inner_nonnegProjGradStep_ge`).
   - Concrete `Fin 2` counterexample `exists_spg1_unnormalized_leaves_sphere`
     (`A = !![1, 2; 2, -10]`, `B = I_2`, `x₀ = !₂[1, 0]`) showing that the unnormalized chord
     update `x + α d` of line 271 exits `Ω = nonnegUnitSphere 2` whenever `α < 1`
     and `d ≠ 0` (contradicting line 343 and invalidating Lemma 1 at the next iterate via
     `exists_norm_lt_one_lemma1_failure`).
   - Radially normalized `spg1Step` / `spg1Seq` preserving `nonnegUnitSphere n` and `0`-homogeneous
     merit values (`rayleigh` and `logMerit`).
3. **Theorem 1 (`lines 295–313`)**:
   - General `C¹` convergence `spg1_global_convergence` on `nonnegUnitSphere n` (covering both
     `inf α_k > 0` and `inf α_k = 0` via the 1D mean value theorem), proving stationarity of any
     accumulation point `x*`, existence of accumulation points by compactness, and full-sequence
     convergence `f(x_k) → f(x*)`.
   - Direct specializations `rayleigh_spg1_global_convergence` and
     `logMerit_spg1_global_convergence` to `(3)` and `(6)` yielding `IsTEiCPSolution` and
     `teicpEigenvalueSet` convergence, along with
     `nonnegProjGradStep_logMeritGrad_eq_zero_iff_isTEiCPSolution`.

## Main declarations

- `puncturedNonnegOrthant`, `convex_comb_mem_puncturedNonnegOrthant`,
  `norm_convex_comb_lt_one`.
- `spgBBStep`, `spgBBStep_mem_Icc`.
- `spg1ArmijoCond`, `exists_spg1_armijo`, `spg1ArmijoIndex`,
  `spg1StepSize`, `spg1UnnormalizedNext`,
  `exists_spg1_unnormalized_leaves_sphere`, `spg1Step`,
  `spg1Seq`, `spg1Seq_mem_nonnegUnitSphere`,
  `spg1Seq_monotone`, `spg1_global_convergence`,
  `nonnegProjGradStep_logMeritGrad_eq_zero_iff_isTEiCPSolution`,
  `rayleigh_spg1_global_convergence`, `logMerit_spg1_global_convergence`.

## Source correspondence

* `ProjectedGradientmethods.tex` (Section 3, lines 255–314):
  - Algorithm 1 (`SPG1`, lines 262–276) and Eq. `(8)` ->
    `spgBBStep`, `spg1ArmijoCond`, `exists_spg1_armijo`, `spg1StepSize`, `spg1Step`, `spg1Seq`.
  - Line 293 (log-merit stationarity) ->
    `nonnegProjGradStep_logMeritGrad_eq_zero_iff_isTEiCPSolution`.
  - Theorem 1 (lines 295–313) ->
    `spg1_global_convergence`, `rayleigh_spg1_global_convergence`,
    `logMerit_spg1_global_convergence`.

## Formalization Notes

* **Lines 266–271, 295–313, 343 (`SPG1` chord update leaves $\Omega$)**: In Algorithm 1
  (`line 271`), $x_{k+1} = x_k + \alpha_k d_k$ is a strict convex combination
  $(1 - \alpha_k) x_k + \alpha_k z_k$ whenever $\alpha_k \in (0, 1)$ and $d_k \ne 0$, so
  $\|x_{k+1}\| < 1$ and $x_{k+1} \notin \Omega$ (witnessed by
  `exists_spg1_unnormalized_leaves_sphere`). Radial normalization
  $x_{k+1} = (x_k + \alpha_k d_k)/\|x_k + \alpha_k d_k\|$ preserves $0$-homogeneous objectives
  (`rayleigh`, `logMerit`) and restores feasibility in $\Omega$ and Lemma 1 for Theorem 1.
* **Lines 263, 272–274, 319, 327–329, 347**: Algorithms 1 and 2 require explicit positive
  safeguards $0 < \beta_{\min} \le \beta_{\max}$ for Theorem 1 (and $\beta_0 = 1/\|g(x_0)\|$
  requires $g(x_0) \ne 0$; note that the Section 4 choice $\beta_{\min} = \|g_k\|$,
  $\beta_{\max} = 1/\|g_k\|$ at line 347 makes $[\beta_{\min}, \beta_{\max}]$ empty whenever
  $\|g_k\| > 1$).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

open CubicTensor

namespace Papers.arxiv_1601_01738

/-! ### Section 1: Geometric, Analytic, and Barzilai–Borwein Helpers -/

section Helpers

/-- Positive orthant punctured at zero in `EuclideanSpace ℝ (Fin n)`. -/
def puncturedNonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ ProperCone.nonnegOrthant (Fin n) ∧ x ≠ 0}

theorem puncturedNonnegOrthant_def (n : ℕ) :
    puncturedNonnegOrthant n = {x | x ∈ ProperCone.nonnegOrthant (Fin n) ∧ x ≠ 0} := rfl

@[simp, grind =] theorem mem_puncturedNonnegOrthant_iff {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ puncturedNonnegOrthant n ↔ (∀ i, 0 ≤ x.ofLp i) ∧ x ≠ 0 := by
  simp [puncturedNonnegOrthant, ProperCone.mem_nonnegOrthant_iff]

/-- Every point in `nonnegUnitSphere n` lies in `puncturedNonnegOrthant n`. -/
theorem nonnegUnitSphere_subset_puncturedNonnegOrthant (n : ℕ) :
    nonnegUnitSphere n ⊆ puncturedNonnegOrthant n := fun _ hx ↦
  ⟨(mem_nonnegUnitSphere_iff.mp hx).1,
    ne_zero_of_mem_nonnegUnitSphere hx⟩

/-- Every convex combination of two points in `nonnegUnitSphere n` stays in
`puncturedNonnegOrthant n` and has norm in `[1 / √2, 1]`. -/
theorem convex_comb_mem_puncturedNonnegOrthant {n : ℕ} {x z : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) (hz : z ∈ nonnegUnitSphere n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • z ∈ puncturedNonnegOrthant n := by
  have hx_mem := mem_nonnegUnitSphere_iff.mp hx
  have hz_mem := mem_nonnegUnitSphere_iff.mp hz
  refine mem_puncturedNonnegOrthant_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hx_mem.1 i)) (mul_nonneg ht0 (hz_mem.1 i))
  · have hinner_nn : 0 ≤ inner ℝ x z := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      exact mul_nonneg (hz_mem.1 i) (hx_mem.1 i)
    have hsq : ‖(1 - t) • x + t • z‖ ^ 2 ≥ 1 / 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0,
        hx_mem.2, hz_mem.2, mul_one, mul_one]
      have hcross : 0 ≤ 2 * ((1 - t) * (t * inner ℝ x z)) :=
        mul_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr ht1) (mul_nonneg ht0 hinner_nn))
      nlinarith [sq_nonneg (1 - 2 * t)]
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hsq
    linarith

/-- Whenever `0 < t < 1` and `x ≠ z` on `nonnegUnitSphere n`, the chord point `(1 - t) • x + t • z`
has norm strictly less than `1` and therefore lies outside `nonnegUnitSphere n`. -/
theorem norm_convex_comb_lt_one {n : ℕ} {x z : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) (hz : z ∈ nonnegUnitSphere n)
    (hne : x ≠ z) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖(1 - t) • x + t • z‖ < 1 := by
  have hx_norm : ‖x‖ = 1 := (mem_nonnegUnitSphere_iff.mp hx).2
  have hz_norm : ‖z‖ = 1 := (mem_nonnegUnitSphere_iff.mp hz).2
  have hd_pos : 0 < ‖z - x‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hinner : 2 * inner ℝ x z = 2 - ‖z - x‖ ^ 2 := by
    have h := norm_sub_sq_real z x
    rw [hz_norm, hx_norm, real_inner_comm] at h
    linarith
  have hsq : ‖(1 - t) • x + t • z‖ ^ 2 = 1 - t * (1 - t) * ‖z - x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), Real.norm_of_nonneg ht0.le,
      hx_norm, hz_norm, mul_one, mul_one]
    have hmul : 2 * ((1 - t) * (t * inner ℝ x z)) = (1 - t) * t * (2 * inner ℝ x z) := by ring
    rw [hmul, hinner]
    ring
  have hprod_pos : 0 < t * (1 - t) * ‖z - x‖ ^ 2 :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hd_pos
  have hsq_lt : ‖(1 - t) • x + t • z‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg ((1 - t) • x + t • z)]

/-- Safeguarded Barzilai–Borwein stepsize: returns `β_max` if `⟨s, y⟩ ≤ 0`, else
`max β_min (min β_max (⟨s, s⟩ / ⟨s, y⟩))`. -/
noncomputable def spgBBStep {n : ℕ} (β_min β_max : ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let b := inner ℝ s y
  if b ≤ 0 then β_max else max β_min (min β_max (inner ℝ s s / b))

theorem spgBBStep_def {n : ℕ} (β_min β_max : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    spgBBStep β_min β_max s y =
      if inner ℝ s y ≤ 0 then β_max
      else max β_min (min β_max (inner ℝ s s / inner ℝ s y)) := rfl

/-- The safeguarded Barzilai–Borwein stepsize always lies in `[β_min, β_max]` when
`β_min ≤ β_max`. -/
theorem spgBBStep_mem_Icc {n : ℕ} {β_min β_max : ℝ} (hβ : β_min ≤ β_max)
    (s y : EuclideanSpace ℝ (Fin n)) :
    spgBBStep β_min β_max s y ∈ Set.Icc β_min β_max := by
  rw [spgBBStep_def]
  split_ifs
  · exact ⟨hβ, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le hβ (min_le_left _ _)⟩

/-- One-dimensional mean value theorem along a line segment `[x, y] ⊆ U` for a function `f` with
Euclidean gradient `g` on `U`. -/
theorem exists_inner_gradient_eq_sub_of_segment {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ z ∈ U, HasGradientAt f (g z) z) {x y : EuclideanSpace ℝ (Fin n)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, inner ℝ (g (x + θ • (y - x))) (y - x) = f y - f x := by
  let line : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦ f (line t)
  have hcont_line : Continuous line :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦
    ((hg (line t) (hseg t ht)).continuousAt.comp
      (hcont_line.continuousAt (x := t))).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (inner ℝ (g (line t)) (y - x)) t := by
    intro t ht
    have hline : HasDerivAt line (y - x) t := by
      simpa [line] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hf := hasGradientAt_iff_hasFDerivAt.mp
      (hg (line t) (hseg t (Set.Ioo_subset_Icc_self ht)))
    exact (HasFDerivAt.comp_hasDerivAt t hf hline).congr_deriv
      (by simp [InnerProductSpace.toDual_apply_apply])
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one hcont hderiv
  refine ⟨θ, hθ, ?_⟩
  simpa [φ, line] using hslope

private lemma isOpen_homogForm_ne_zero {m n : ℕ} (B : CubicTensor m n ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | B.homogForm x.ofLp ≠ 0} :=
  isOpen_ne.preimage (B.continuous_homogForm.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)

private lemma isOpen_homogForm_pos_and_pos {m n : ℕ} (A B : CubicTensor m n ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp} :=
  (isOpen_lt continuous_const
    (A.continuous_homogForm.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)).inter
    (isOpen_lt continuous_const
      (B.continuous_homogForm.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous))

private lemma continuousOn_rayleighGrad_euclidean {m n : ℕ} (A B : CubicTensor m n ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (rayleighGrad A B x.ofLp))
      {x | B.homogForm x.ofLp ≠ 0} := by
  have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ rayleighGrad A B x.ofLp)
      {x | B.homogForm x.ofLp ≠ 0} :=
    (continuousOn_rayleighGrad A B).comp
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousOn fun _ hx ↦ hx
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn h1

private lemma continuousOn_logMeritGrad_euclidean {m n : ℕ} (A B : CubicTensor m n ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (logMeritGrad A B x.ofLp))
      {x | 0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp} := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | 0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp}
  have hA_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ A.homogForm x.ofLp) S :=
    (A.continuous_homogForm.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).continuousOn
  have hB_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ B.homogForm x.ofLp) S :=
    (B.continuous_homogForm.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).continuousOn
  have hA_vec : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ A.vecContract x.ofLp) S :=
    (A.continuous_vecContract.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).continuousOn
  have hB_vec : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ B.vecContract x.ofLp) S :=
    (B.continuous_vecContract.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).continuousOn
  have hg : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ logMeritGrad A B x.ofLp) S := by
    have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((m : ℝ) / A.homogForm x.ofLp) • A.vecContract x.ofLp) S :=
      (continuousOn_const.div hA_cont fun _ hx ↦ hx.1.ne').smul hA_vec
    have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((m : ℝ) / B.homogForm x.ofLp) • B.vecContract x.ofLp) S :=
      (continuousOn_const.div hB_cont fun _ hx ↦ hx.2.ne').smul hB_vec
    exact h1.sub h2
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn hg

private lemma rayleigh_pos_smul {m n : ℕ} (A B : CubicTensor m n ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t) :
    rayleigh A B (t • x).ofLp = rayleigh A B x.ofLp := by
  simpa [WithLp.ofLp_smul] using rayleigh_smul A B ht.ne' x.ofLp

private lemma logMerit_pos_smul {m n : ℕ} (A B : CubicTensor m n ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hAx : 0 < A.homogForm x.ofLp)
    (hBx : 0 < B.homogForm x.ofLp) {t : ℝ} (ht : 0 < t) :
    logMerit A B (t • x).ofLp = logMerit A B x.ofLp := by
  have htm : 0 < t ^ m := pow_pos ht m
  simp only [logMerit_def, WithLp.ofLp_smul, homogForm_smul]
  rw [Real.log_mul htm.ne' hAx.ne', Real.log_mul htm.ne' hBx.ne']
  ring

/-- Regularity, gradient, homogeneity, and tangent-orthogonality package for `rayleigh A B`
when `1 ≤ m`, `A, B` are symmetric, and `B` is strictly copositive. -/
theorem rayleigh_spg_setup {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hB_sc : B.IsStrictlyCopositive) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := {x | B.homogForm x.ofLp ≠ 0}
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rayleigh A B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad A B y.ofLp)
    IsOpen U ∧ puncturedNonnegOrthant n ⊆ U ∧ (∀ x ∈ U, HasGradientAt f (g x) x) ∧
      ContinuousOn g U ∧ (∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = f x) ∧
      (∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0) ∧
      (∀ x ∈ nonnegUnitSphere n, 0 < B.homogForm x.ofLp) := by
  dsimp only
  have hB_pos_sphere : ∀ x ∈ nonnegUnitSphere n, 0 < B.homogForm x.ofLp := fun x hx ↦
    hB_sc x.ofLp (mem_nonnegUnitSphere_iff.mp hx).1 fun h0 ↦
      (ne_zero_of_mem_nonnegUnitSphere hx) (PiLp.ext fun i ↦ congrFun h0 i)
  have hU : puncturedNonnegOrthant n ⊆ {x | B.homogForm x.ofLp ≠ 0} := fun x hx ↦ by
    obtain ⟨hx_nn, hx_ne⟩ := mem_puncturedNonnegOrthant_iff.mp hx
    exact (hB_sc x.ofLp hx_nn fun h0 ↦ hx_ne (PiLp.ext fun i ↦ congrFun h0 i)).ne'
  refine ⟨isOpen_homogForm_ne_zero B, hU,
    fun _ hx ↦ IsSymmetric.hasGradientAt_rayleigh_euclidean hm hA hB hx,
    continuousOn_rayleighGrad_euclidean A B,
    fun _ _ _ ht ↦ rayleigh_pos_smul A B ht,
    fun x hx ↦ inner_rayleighGrad_self_euclidean hm A B (hB_pos_sphere x hx).ne',
    hB_pos_sphere⟩

/-- Regularity, gradient, homogeneity, and tangent-orthogonality package for `logMerit A B`
when `1 ≤ m`, `A, B` are symmetric and strictly copositive. -/
theorem logMerit_spg_setup {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA_sc : A.IsStrictlyCopositive) (hB_sc : B.IsStrictlyCopositive) :
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | 0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp}
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ logMerit A B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (logMeritGrad A B y.ofLp)
    IsOpen U ∧ puncturedNonnegOrthant n ⊆ U ∧ (∀ x ∈ U, HasGradientAt f (g x) x) ∧
      ContinuousOn g U ∧ (∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = f x) ∧
      (∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0) ∧
      (∀ x ∈ nonnegUnitSphere n, 0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp) := by
  dsimp only
  have hU : puncturedNonnegOrthant n ⊆
      {x : EuclideanSpace ℝ (Fin n) | 0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp} :=
    fun x hx ↦ by
      obtain ⟨hx_nn, hx_ne⟩ := mem_puncturedNonnegOrthant_iff.mp hx
      have hx_ne' : x.ofLp ≠ 0 := fun h0 ↦ hx_ne (PiLp.ext fun i ↦ congrFun h0 i)
      exact ⟨hA_sc x.ofLp hx_nn hx_ne', hB_sc x.ofLp hx_nn hx_ne'⟩
  refine ⟨isOpen_homogForm_pos_and_pos A B, hU,
    fun _ hx ↦ IsSymmetric.hasGradientAt_logMerit_euclidean hm hA hB hx.1.ne' hx.2.ne',
    continuousOn_logMeritGrad_euclidean A B,
    fun _ hx _ ht ↦ logMerit_pos_smul A B hx.1 hx.2 ht,
    fun x hx ↦ ?_,
    fun x hx ↦ hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hx)⟩
  have hmem := hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hx)
  rw [PiLp.inner_apply]
  simpa [dotProduct, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using
    logMeritGrad_dotProduct_self hm A B hmem.1.ne' hmem.2.ne'

/-- Transfers convergence of `logMerit A B` along a sequence in `nonnegUnitSphere n`
to convergence of `rayleigh A B`. -/
theorem rayleigh_tendsto_of_logMerit_tendsto {m n : ℕ}
    {A B : CubicTensor m n ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ k, xSeq k ∈ nonnegUnitSphere n)
    (hxStar_mem : xStar ∈ nonnegUnitSphere n)
    (hpos : ∀ x ∈ nonnegUnitSphere n,
      0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp)
    (hf_full : Tendsto (fun k ↦ logMerit A B (xSeq k).ofLp) atTop
      (nhds (logMerit A B xStar.ofLp))) :
    Tendsto (fun k ↦ rayleigh A B (xSeq k).ofLp) atTop (nhds (rayleigh A B xStar.ofLp)) := by
  have hexp_eq : ∀ x ∈ nonnegUnitSphere n,
      Real.exp (logMerit A B x.ofLp) = rayleigh A B x.ofLp := fun x hx ↦ by
    have hmem := hpos x hx
    rw [logMerit_def, Real.exp_sub, Real.exp_log hmem.1, Real.exp_log hmem.2, rayleigh_def]
  rw [← hexp_eq xStar hxStar_mem]
  exact (Real.continuous_exp.continuousAt.tendsto.comp hf_full).congr
    fun k ↦ hexp_eq _ (hx_mem k)

end Helpers

/-! ### Section 2: SPG1 (`Algorithm 1`), Armijo `(8)`, Normalization Erratum, and Theorem 1 -/

section SPG1

/-- Armijo line-search condition for `SPG1`:
`f(x + α • d) ≥ f(x) + ρ * α * inner ℝ (g x) d`. -/
def spg1ArmijoCond {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  f x + ρ * α * inner ℝ (g x) d ≤ f (x + α • d)

theorem spg1ArmijoCond_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    spg1ArmijoCond f g ρ x d α = (f x + ρ * α * inner ℝ (g x) d ≤ f (x + α • d)) := rfl

/-- Finite termination of the Armijo backtracking line search for `SPG1` whenever
`x ∈ nonnegUnitSphere n`, `0 < β`, `inner ℝ x (g x) = 0`, `HasGradientAt f (g x) x`,
`ρ < 1`, and `d = nonnegProjGradStep x (g x) β ≠ 0`. -/
theorem exists_spg1_armijo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    {β : ℝ} (hβ : 0 < β) (hxg : inner ℝ x (g x) = 0)
    (hf : HasGradientAt f (g x) x) {ρ : ℝ} (hρ : ρ < 1)
    (hd : nonnegProjGradStep x (g x) β ≠ 0) :
    ∃ j : ℕ, spg1ArmijoCond f g ρ x (nonnegProjGradStep x (g x) β) ((2 : ℝ)⁻¹ ^ j) := by
  set d := nonnegProjGradStep x (g x) β
  have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hgd_ge := inv_mul_norm_sq_nonnegProjGradStep_le_inner hx hβ hxg
  have hgd_pos : 0 < inner ℝ (g x) d := lt_of_lt_of_le (mul_pos (one_div_pos.mpr hβ) hd_sq) hgd_ge
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) (inner ℝ (g x) d) 0 := by
    have hfd := hasGradientAt_iff_hasFDerivAt.mp hf
    rw [show x = x + (0 : ℝ) • d by simp] at hfd
    exact (HasFDerivAt.comp_hasDerivAt 0 hfd hline).congr_deriv
      (by simp [InnerProductSpace.toDual_apply_apply])
  have htend : Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[≠] 0)
      (nhds (inner ℝ (g x) d)) := by
    have hs : Tendsto (slope (fun t : ℝ ↦ f (x + t • d)) 0) (𝓝[≠] 0) (nhds (inner ℝ (g x) d)) :=
      hasDerivAt_iff_tendsto_slope.mp hcomp
    refine hs.congr fun t ↦ ?_
    simp [slope_def_field]
  have hpow_tend : Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ j)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun j ↦ (pow_pos (by norm_num) j).ne')
  have hcomp_tend : Tendsto (fun j : ℕ ↦ (f (x + ((2 : ℝ)⁻¹ ^ j) • d) - f x) / ((2 : ℝ)⁻¹ ^ j))
      atTop (nhds (inner ℝ (g x) d)) :=
    htend.comp hpow_tend
  have hlt : ρ * inner ℝ (g x) d < inner ℝ (g x) d := by nlinarith
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hcomp_tend.eventually (Ioi_mem_nhds hlt))
  refine ⟨J, ?_⟩
  have hstep := hJ J le_rfl
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ J := pow_pos (by norm_num) J
  rw [lt_div_iff₀ hpos] at hstep
  rw [spg1ArmijoCond_def]
  linarith

/-- Minimal Armijo backtracking exponent `j` for `SPG1`, returning `0` if `d = 0` or no
backtracking index exists. -/
noncomputable def spg1ArmijoIndex {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℕ :=
  @dite _ (∃ j : ℕ, spg1ArmijoCond f g ρ x d ((2 : ℝ)⁻¹ ^ j)) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

theorem spg1ArmijoIndex_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    spg1ArmijoIndex f g ρ x d =
      @dite _ (∃ j : ℕ, spg1ArmijoCond f g ρ x d ((2 : ℝ)⁻¹ ^ j)) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := rfl

/-- Armijo stepsize `α = (2⁻¹) ^ j` selected by backtracking. -/
noncomputable def spg1StepSize {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 : ℝ)⁻¹ ^ spg1ArmijoIndex f g ρ x d

/-- Positivity of the backtracking Armijo stepsize `spg1StepSize`. -/
theorem spg1StepSize_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) : 0 < spg1StepSize f g ρ x d :=
  pow_pos (by norm_num) _

/-- Upper bound `spg1StepSize f g ρ x d ≤ 1` for the backtracking stepsize. -/
theorem spg1StepSize_le_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) : spg1StepSize f g ρ x d ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma spg1ArmijoIndex_eq_find {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ j : ℕ, spg1ArmijoCond f g ρ x d ((2 : ℝ)⁻¹ ^ j)) :
    spg1ArmijoIndex f g ρ x d = @Nat.find _ (Classical.decPred _) hex := by
  rw [spg1ArmijoIndex_def]
  split_ifs
  rfl

private lemma spg1ArmijoCond_spg1StepSize {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ j : ℕ, spg1ArmijoCond f g ρ x d ((2 : ℝ)⁻¹ ^ j)) :
    spg1ArmijoCond f g ρ x d (spg1StepSize f g ρ x d) := by
  rw [spg1StepSize, spg1ArmijoIndex_eq_find f g hex]
  exact @Nat.find_spec _ (Classical.decPred _) hex

private lemma spg1ArmijoCond_two_mul_stepSize_false {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ j : ℕ, spg1ArmijoCond f g ρ x d ((2 : ℝ)⁻¹ ^ j))
    (hlt : spg1StepSize f g ρ x d < 1) :
    ¬ spg1ArmijoCond f g ρ x d (2 * spg1StepSize f g ρ x d) := by
  have hidx_eq := spg1ArmijoIndex_eq_find f g hex
  set idx := @Nat.find _ (Classical.decPred _) hex
  have hj_ne : idx ≠ 0 := by
    intro h0
    have h1 : spg1StepSize f g ρ x d = 1 := by rw [spg1StepSize, hidx_eq, h0, pow_zero]
    linarith
  have hprev : idx - 1 < idx := Nat.sub_lt (Nat.pos_of_ne_zero hj_ne) Nat.one_pos
  have hfail := @Nat.find_min _ (Classical.decPred _) hex (idx - 1) hprev
  have heq : (2 : ℝ)⁻¹ ^ (idx - 1) = 2 * spg1StepSize f g ρ x d := by
    have hk : idx = (idx - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj_ne)).symm
    rw [spg1StepSize, hidx_eq]
    conv_rhs => rw [hk, pow_succ]
    ring
  rwa [← heq]

/-- Unnormalized `SPG1` chord update `x + α • d_β(x)`. -/
noncomputable def spg1UnnormalizedNext {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let d := nonnegProjGradStep x (g x) β
  if d = 0 then x else x + spg1StepSize f g ρ x d • d

/-- Counterexample showing the unnormalized `SPG1` update exits the unit sphere: for
symmetric `A = ofMatrix !![1, 2; 2, -10]` and `B = identity 2 2` starting at `x₀ = !₂[1, 0]`
with `β₀ = ‖g(x₀)‖⁻¹ = 1 / 4` and any `ρ ∈ (0, 1)`, `spg1UnnormalizedNext` has `‖x₁‖ < 1`
and thus leaves `nonnegUnitSphere 2`. -/
theorem exists_spg1_unnormalized_leaves_sphere :
    ∃ (A B : CubicTensor 2 2 ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsPosDef ∧
      x₀ ∈ nonnegUnitSphere 2 ∧
      let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun y ↦ WithLp.toLp 2 (rayleighGrad A B y.ofLp)
      let β₀ : ℝ := ‖g x₀‖⁻¹
      0 < β₀ ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        let x₁ := spg1UnnormalizedNext (fun y ↦ rayleigh A B y.ofLp) g ρ x₀ β₀
        ‖x₁‖ < 1 ∧ x₁ ∉ nonnegUnitSphere 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -10]
  let A : CubicTensor 2 2 ℝ := ofMatrix M
  let B : CubicTensor 2 2 ℝ := identity 2 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hM_symm : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hA : A.IsSymmetric := (isSymmetric_ofMatrix_iff M).mpr hM_symm
  have hB : B.IsSymmetric := (isDiagonal_identity 2 2).isSymmetric
  have hB_pd : B.IsPosDef := by
    rw [isPosDef_iff]
    intro x hx
    change (diagonal (m := 2) (fun _ : Fin 2 ↦ (1 : ℝ))).homogForm x > 0
    rw [homogForm_diagonal (by decide), Fin.sum_univ_two]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      have : 0 ≤ x 1 ^ 2 := sq_nonneg _
      linarith
    · have : 0 ≤ x 0 ^ 2 := sq_nonneg _
      have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith
  have hx₀_mem : x₀ ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], ?_⟩
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ WithLp.toLp 2 (rayleighGrad A B y.ofLp)
  have hAvec : ∀ x : Fin 2 → ℝ, A.vecContract x = ![x 0 + 2 * x 1, 2 * x 0 - 10 * x 1] := by
    intro x
    rw [vecContract_two_eq_mulVec, toMatrix_ofMatrix]
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hBvec : ∀ x : Fin 2 → ℝ, B.vecContract x = x := by
    intro x; funext i
    change (diagonal (m := 2) (fun _ : Fin 2 ↦ (1 : ℝ))).vecContract x i = x i
    rw [vecContract_diagonal (by decide)]; simp
  have hAx : ∀ x : Fin 2 → ℝ, A.homogForm x = x 0 ^ 2 + 4 * x 0 * x 1 - 10 * x 1 ^ 2 := by
    intro x
    rw [← dotProduct_vecContract (by decide), hAvec]
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hBx : ∀ x : Fin 2 → ℝ, B.homogForm x = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    change (diagonal (m := 2) (fun _ : Fin 2 ↦ (1 : ℝ))).homogForm x = x 0 ^ 2 + x 1 ^ 2
    rw [homogForm_diagonal (by decide), Fin.sum_univ_two]; simp
  have hg₀ : g x₀ = !₂[0, 4] := by
    ext i
    change rayleighGrad A B x₀.ofLp i = _
    rw [rayleighGrad_apply, rayleigh_def, hAx, hBx, hAvec, hBvec]
    fin_cases i <;> norm_num [x₀]
  have hgnorm : ‖g x₀‖ = 4 := by
    have hsq : ‖g x₀‖ ^ 2 = 4 ^ 2 := by
      rw [hg₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (g x₀)]
  let β₀ : ℝ := ‖g x₀‖⁻¹
  have hβ₀_eq : β₀ = 1 / 4 := by simp [β₀, hgnorm]
  have hβ₀_pos : 0 < β₀ := by rw [hβ₀_eq]; norm_num
  have hsum_v : x₀ + β₀ • g x₀ = !₂[1, 1] := by
    ext i; rw [hβ₀_eq, hg₀]; fin_cases i <;> norm_num [x₀]
  have hv_mem : x₀ + β₀ • g x₀ ∈ ProperCone.nonnegOrthant (Fin 2) := by
    rw [hsum_v, ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> norm_num
  have hv_not_pol : x₀ + β₀ • g x₀ ∉ (ProperCone.nonnegOrthant (Fin 2)).polar := by
    rw [hsum_v, notMem_polar_nonnegOrthant_iff]
    exact ⟨0, by norm_num⟩
  have hproj_v : (ProperCone.nonnegOrthant (Fin 2)).proj (x₀ + β₀ • g x₀) = !₂[1, 1] := by
    rw [ProperCone.proj_of_mem hv_mem, hsum_v]
  have hnorm_v : ‖!₂[(1 : ℝ), 1]‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have hz_eq : nonnegSphereProj (x₀ + β₀ • g x₀) =
      !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
    rw [nonnegSphereProj_of_notMem_polar hv_not_pol, hproj_v, hnorm_v]
    ext i; fin_cases i <;> simp
  have hz_mem : nonnegSphereProj (x₀ + β₀ • g x₀) ∈ nonnegUnitSphere 2 :=
    nonnegSphereProj_mem_nonnegUnitSphere_of_notMem_polar hv_not_pol
  set d := nonnegProjGradStep x₀ (g x₀) β₀
  have hd_ne : d ≠ 0 := by
    intro h0
    have hd0 : (nonnegSphereProj (x₀ + β₀ • g x₀)).ofLp 0 = x₀.ofLp 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (sub_eq_zero.mp h0)
    rw [hz_eq] at hd0
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt2
    have hx₀0 : x₀.ofLp 0 = 1 := by norm_num [x₀]
    rw [hx₀0] at hd0
    change (Real.sqrt 2)⁻¹ = 1 at hd0
    linarith
  have hfz : rayleigh A B (x₀ + d).ofLp = -5 / 2 := by
    have hxd : x₀ + d = nonnegSphereProj (x₀ + β₀ • g x₀) := by
      simp [d, nonnegProjGradStep_def]
    rw [hxd, hz_eq, rayleigh_def, hAx, hBx]
    have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    change ((Real.sqrt 2)⁻¹ ^ 2 + 4 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ -
        10 * (Real.sqrt 2)⁻¹ ^ 2) / ((Real.sqrt 2)⁻¹ ^ 2 + (Real.sqrt 2)⁻¹ ^ 2) = -5 / 2
    rw [show (4 : ℝ) * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 4 * ((Real.sqrt 2)⁻¹ ^ 2) by ring, hsq2]
    norm_num
  have hfx₀ : rayleigh A B x₀.ofLp = 1 := by
    rw [rayleigh_def, hAx, hBx]; norm_num [x₀]
  have hgd_pos : 0 < inner ℝ (g x₀) d := by
    have hxg : inner ℝ x₀ (g x₀) = 0 := by
      rw [hg₀, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x₀]
    exact lt_of_lt_of_le
      (mul_pos (one_div_pos.mpr hβ₀_pos) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd_ne)))
      (inv_mul_norm_sq_nonnegProjGradStep_le_inner hx₀_mem hβ₀_pos hxg)
  refine ⟨A, B, x₀, hA, hB, hB_pd, hx₀_mem, hβ₀_pos, fun ρ hρ ↦ ?_⟩
  have hfail_one : ¬ spg1ArmijoCond (fun y ↦ rayleigh A B y.ofLp) g ρ x₀ d 1 := by
    rw [spg1ArmijoCond_def, one_smul, hfz, hfx₀, mul_one]
    have : 0 < ρ * inner ℝ (g x₀) d := mul_pos hρ.1 hgd_pos
    linarith
  have hex_arm :
      ∃ j : ℕ, spg1ArmijoCond (fun y ↦ rayleigh A B y.ofLp) g ρ x₀ d ((2 : ℝ)⁻¹ ^ j) := by
    have hxg : inner ℝ x₀ (g x₀) = 0 := by
      rw [hg₀, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x₀]
    have hBx₀ : B.homogForm x₀.ofLp ≠ 0 := by rw [hBx]; norm_num [x₀]
    exact exists_spg1_armijo hx₀_mem hβ₀_pos hxg
      (IsSymmetric.hasGradientAt_rayleigh_euclidean (by decide) hA hB hBx₀) hρ.2 hd_ne
  set α := spg1StepSize (fun y ↦ rayleigh A B y.ofLp) g ρ x₀ d
  have hα_pos : 0 < α := spg1StepSize_pos _ _ _ _ _
  have hα_lt : α < 1 := by
    refine lt_of_le_of_ne (spg1StepSize_le_one _ _ _ _ _) fun h1 ↦ ?_
    have hok := spg1ArmijoCond_spg1StepSize _ _ hex_arm
    change spg1ArmijoCond _ _ _ _ _ α at hok
    rw [h1] at hok
    exact hfail_one hok
  have hx₁_eq : spg1UnnormalizedNext (fun y ↦ rayleigh A B y.ofLp) g ρ x₀ β₀ =
      (1 - α) • x₀ + α • nonnegSphereProj (x₀ + β₀ • g x₀) := by
    dsimp only [spg1UnnormalizedNext]
    split_ifs with h
    · exact absurd h hd_ne
    · change x₀ + α • d = _
      simp only [d, nonnegProjGradStep_def]
      module
  have hnorm_lt : ‖spg1UnnormalizedNext (fun y ↦ rayleigh A B y.ofLp) g ρ x₀ β₀‖ < 1 := by
    rw [hx₁_eq]
    refine norm_convex_comb_lt_one hx₀_mem hz_mem (fun heq ↦ hd_ne ?_) hα_pos hα_lt
    change nonnegSphereProj (x₀ + β₀ • g x₀) - x₀ = 0
    rw [← heq, sub_self]
  refine ⟨hnorm_lt, fun hmem ↦ ?_⟩
  have h1 := (mem_nonnegUnitSphere_iff.mp hmem).2
  linarith

/-- Radially normalized `SPG1` iterate map: keeps iterates on `Ω = nonnegUnitSphere n`
while preserving `0`-homogeneous objectives (`rayleigh` and `logMerit`). -/
noncomputable def spg1Step {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let d := nonnegProjGradStep x (g x) β
  if d = 0 then x
  else
    let y := x + spg1StepSize f g ρ x d • d
    ‖y‖⁻¹ • y

/-- At a stationary step `d = 0`, `spg1Step` leaves `x` unchanged. -/
theorem spg1Step_eq_self_of_step_eq_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hd : nonnegProjGradStep x (g x) β = 0) :
    spg1Step f g ρ x β = x := by
  simp [spg1Step, hd]

/-- When `x ∈ nonnegUnitSphere n` and `inner ℝ x (g x) = 0`, `spg1Step` preserves
membership in `nonnegUnitSphere n`. -/
theorem spg1Step_mem_nonnegUnitSphere {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    (hxg : inner ℝ x (g x) = 0) (β : ℝ) :
    spg1Step f g ρ x β ∈ nonnegUnitSphere n := by
  dsimp only [spg1Step]
  split_ifs with hd
  · exact hx
  · set d := nonnegProjGradStep x (g x) β
    set α := spg1StepSize f g ρ x d
    have hα0 : 0 ≤ α := (spg1StepSize_pos f g ρ x d).le
    have hα1 : α ≤ 1 := spg1StepSize_le_one f g ρ x d
    have hz : nonnegSphereProj (x + β • g x) ∈ nonnegUnitSphere n :=
      nonnegSphereProj_add_smul_mem_nonnegUnitSphere
        (mem_nonnegOrthant_of_mem_nonnegUnitSphere hx)
        (ne_zero_of_mem_nonnegUnitSphere hx) hxg β
    have hy_eq : x + α • d = (1 - α) • x + α • nonnegSphereProj (x + β • g x) := by
      simp [d, nonnegProjGradStep_def]; module
    have hy_mem := convex_comb_mem_puncturedNonnegOrthant hx hz hα0 hα1
    rw [← hy_eq] at hy_mem
    obtain ⟨hy_nn, hy_ne⟩ := mem_puncturedNonnegOrthant_iff.mp hy_mem
    have hnorm_pos : 0 < ‖x + α • d‖ := norm_pos_iff.mpr hy_ne
    refine mem_nonnegUnitSphere_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hy_nn i)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']

/-- Coupled `(x_k, β_k)` trajectory generated by `SPG1` with safeguarded Barzilai–Borwein
parameter update. -/
noncomputable def spg1Seq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β_min β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (x₀, β₀)
  | k + 1 =>
    let p := spg1Seq f g ρ β_min β_max x₀ β₀ k
    let x' := spg1Step f g ρ p.1 p.2
    let β' := spgBBStep β_min β_max (x' - p.1) (g x' - g p.1)
    (x', β')

/-- Initial state `(x₀, β₀)` of `spg1Seq`. -/
theorem spg1Seq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β_min β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) :
    spg1Seq f g ρ β_min β_max x₀ β₀ 0 = (x₀, β₀) := rfl

/-- Step recurrence of `spg1Seq`. -/
theorem spg1Seq_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β_min β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) (k : ℕ) :
    spg1Seq f g ρ β_min β_max x₀ β₀ (k + 1) =
      let p := spg1Seq f g ρ β_min β_max x₀ β₀ k
      let x' := spg1Step f g ρ p.1 p.2
      (x', spgBBStep β_min β_max (x' - p.1) (g x' - g p.1)) := rfl

/-- Every iterate `(spg1Seq ... k).1` stays in `nonnegUnitSphere n` when `g` is
tangent to the unit sphere and `x₀ ∈ nonnegUnitSphere n`. -/
theorem spg1Seq_mem_nonnegUnitSphere {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    (ρ β_min β_max : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    (β₀ : ℝ) (k : ℕ) :
    (spg1Seq f g ρ β_min β_max x₀ β₀ k).1 ∈ nonnegUnitSphere n := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [spg1Seq_succ]
    exact spg1Step_mem_nonnegUnitSphere f g ρ ih (hxg _ ih) _

/-- Every safeguarded Barzilai–Borwein parameter `(spg1Seq ... k).2` lies in `[β_min, β_max]`. -/
theorem spg1Seq_beta_mem_Icc {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {β_min β_max : ℝ} (hβ : β_min ≤ β_max) (x₀ : EuclideanSpace ℝ (Fin n))
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) (k : ℕ) :
    (spg1Seq f g ρ β_min β_max x₀ β₀ k).2 ∈ Set.Icc β_min β_max := by
  cases k with
  | zero => exact hβ₀
  | succ k =>
    rw [spg1Seq_succ]
    exact spgBBStep_mem_Icc hβ _ _

/-- Sufficient-ascent Armijo inequality satisfied by `spg1Step` for `0`-homogeneous objectives. -/
theorem spg1Step_sufficient_ascent {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x)
    (hf_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = f x)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    {ρ : ℝ} (hρ1 : ρ < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    {β : ℝ} (hβ : 0 < β) :
    let d := nonnegProjGradStep x (g x) β
    let α := spg1StepSize f g ρ x d
    f x + ρ * α * inner ℝ (g x) d ≤ f (spg1Step f g ρ x β) := by
  dsimp only
  set d := nonnegProjGradStep x (g x) β
  set α := spg1StepSize f g ρ x d
  by_cases hd : d = 0
  · rw [spg1Step_eq_self_of_step_eq_zero f g ρ hd]
    simp [d, hd]
  · have hex := exists_spg1_armijo hx hβ (hxg x hx)
      (hg x (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hx))) hρ1 hd
    have harm := spg1ArmijoCond_spg1StepSize f g hex
    have hz : nonnegSphereProj (x + β • g x) ∈ nonnegUnitSphere n :=
      nonnegSphereProj_add_smul_mem_nonnegUnitSphere
        (mem_nonnegOrthant_of_mem_nonnegUnitSphere hx)
        (ne_zero_of_mem_nonnegUnitSphere hx) (hxg x hx) β
    have hy_eq : x + α • d = (1 - α) • x + α • nonnegSphereProj (x + β • g x) := by
      simp [d, nonnegProjGradStep_def]; module
    have hy_mem := convex_comb_mem_puncturedNonnegOrthant hx hz
      (spg1StepSize_pos f g ρ x d).le (spg1StepSize_le_one f g ρ x d)
    rw [← hy_eq] at hy_mem
    have hnorm_pos : 0 < ‖x + α • d‖ :=
      norm_pos_iff.mpr (mem_puncturedNonnegOrthant_iff.mp hy_mem).2
    have hstep_eq : spg1Step f g ρ x β = ‖x + α • d‖⁻¹ • (x + α • d) := by
      simp [spg1Step, d, hd, α]
    rw [hstep_eq, hf_hom _ (hU hy_mem) _ (inv_pos.mpr hnorm_pos)]
    exact harm

/-- Monotone objective ascent along `spg1Seq` for `0`-homogeneous `C¹` objectives. -/
theorem spg1Seq_monotone {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x)
    (hf_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = f x)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    {ρ β_min β_max : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    Monotone (fun k ↦ f (spg1Seq f g ρ β_min β_max x₀ β₀ k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hxk : (spg1Seq f g ρ β_min β_max x₀ β₀ k).1 ∈ nonnegUnitSphere n :=
    spg1Seq_mem_nonnegUnitSphere f hxg ρ β_min β_max hx₀ β₀ k
  have hβk := spg1Seq_beta_mem_Icc f g ρ hβ_le x₀ hβ₀ k
  have hβk_pos : 0 < (spg1Seq f g ρ β_min β_max x₀ β₀ k).2 := hβ_pos.trans_le hβk.1
  have hasc := spg1Step_sufficient_ascent hU hg hf_hom hxg hρ1 hxk hβk_pos
  have hgd_nn : 0 ≤ inner ℝ (g (spg1Seq f g ρ β_min β_max x₀ β₀ k).1)
      (nonnegProjGradStep (spg1Seq f g ρ β_min β_max x₀ β₀ k).1
        (g (spg1Seq f g ρ β_min β_max x₀ β₀ k).1)
        (spg1Seq f g ρ β_min β_max x₀ β₀ k).2) := by
    have hbd := inv_mul_norm_sq_nonnegProjGradStep_le_inner hxk hβk_pos (hxg _ hxk)
    exact le_trans (mul_nonneg (one_div_nonneg.mpr hβk_pos.le) (sq_nonneg _)) hbd
  have hgain : 0 ≤ ρ * spg1StepSize f g ρ (spg1Seq f g ρ β_min β_max x₀ β₀ k).1
      (nonnegProjGradStep (spg1Seq f g ρ β_min β_max x₀ β₀ k).1
        (g (spg1Seq f g ρ β_min β_max x₀ β₀ k).1)
        (spg1Seq f g ρ β_min β_max x₀ β₀ k).2) *
      inner ℝ (g (spg1Seq f g ρ β_min β_max x₀ β₀ k).1)
        (nonnegProjGradStep (spg1Seq f g ρ β_min β_max x₀ β₀ k).1
          (g (spg1Seq f g ρ β_min β_max x₀ β₀ k).1)
          (spg1Seq f g ρ β_min β_max x₀ β₀ k).2) :=
    mul_nonneg (mul_nonneg hρ0 (spg1StepSize_pos _ _ _ _ _).le) hgd_nn
  rw [spg1Seq_succ]
  dsimp only
  linarith

/-- Contradiction core of global convergence for `SPG1`, decoupled from recursive sequence
definitions for fast unification. -/
private lemma spg1_acc_stationary {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x) (hg_cont : ContinuousOn g U)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {βSeq : ℕ → ℝ}
    {dSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq : ℕ → ℝ}
    (hx_mem : ∀ k, xSeq k ∈ nonnegUnitSphere n)
    (hβ_mem : ∀ k, βSeq k ∈ Set.Icc β_min β_max)
    (hd_eq : ∀ k, dSeq k = nonnegProjGradStep (xSeq k) (g (xSeq k)) (βSeq k))
    (hα_pos : ∀ k, 0 < αSeq k)
    (hstep_asc : ∀ k,
      f (xSeq k) + ρ * αSeq k * inner ℝ (g (xSeq k)) (dSeq k) ≤ f (xSeq (k + 1)))
    (hfail_two : ∀ k, dSeq k ≠ 0 → αSeq k < 1 →
      ¬ spg1ArmijoCond f g ρ (xSeq k) (dSeq k) (2 * αSeq k))
    (h2α_le : ∀ k, dSeq k ≠ 0 → αSeq k < 1 → 2 * αSeq k ≤ 1)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_mem : xStar ∈ nonnegUnitSphere n)
    (hf_full : Tendsto (fun k ↦ f (xSeq k)) atTop (nhds (f xStar)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun j ↦ xSeq (φ j)) atTop (nhds xStar)) :
    ∀ β > 0, nonnegProjGradStep xStar (g xStar) β = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨β_bad, hβ_bad_pos, hd_bad⟩ := hnot
  have hncp_not : ¬ Complementarity.IsNCPSolution (fun _ ↦ -(g xStar).ofLp) xStar.ofLp := by
    intro hncp
    exact hd_bad ((nonnegProjGradStep_eq_zero_iff_isNCPSolution
      hxStar_mem hβ_bad_pos (hxg xStar hxStar_mem)).mpr hncp)
  obtain ⟨βStar, hβStar_mem, χ, hχ, hβ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun j ↦ hβ_mem (φ j))
  let ψ : ℕ → ℕ := φ ∘ χ
  have hψ : StrictMono ψ := hφ.comp hχ
  have hx_lim : Tendsto (fun m ↦ xSeq (ψ m)) atTop (nhds xStar) :=
    hlim.comp hχ.tendsto_atTop
  have hβStar_pos : 0 < βStar := hβ_pos.trans_le hβStar_mem.1
  set dStar := nonnegProjGradStep xStar (g xStar) βStar
  have hdStar_ne : dStar ≠ 0 := fun h0 ↦ hncp_not
    ((nonnegProjGradStep_eq_zero_iff_isNCPSolution
      hxStar_mem hβStar_pos (hxg xStar hxStar_mem)).mp h0)
  set δ := ‖dStar‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hdStar_ne
  have hg_star_cont : ContinuousAt g xStar :=
    (hg_cont xStar
      (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hxStar_mem))).continuousAt
      (hU_open.mem_nhds (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hxStar_mem)))
  have hv : xStar + βStar • g xStar ∉ (ProperCone.nonnegOrthant (Fin n)).polar :=
    add_smul_notMem_polar_of_inner_eq_zero
      (mem_nonnegOrthant_of_mem_nonnegUnitSphere hxStar_mem)
      (ne_zero_of_mem_nonnegUnitSphere hxStar_mem) (hxg xStar hxStar_mem) βStar
  have hd_lim : Tendsto (fun m ↦ dSeq (ψ m)) atTop (nhds dStar) := by
    have hg_lim : Tendsto (fun m ↦ g (xSeq (ψ m))) atTop (nhds (g xStar)) :=
      hg_star_cont.tendsto.comp hx_lim
    have harg : Tendsto (fun m ↦ (xSeq (ψ m), (g (xSeq (ψ m)), βSeq (ψ m))))
        atTop (nhds (xStar, (g xStar, βStar))) :=
      hx_lim.prodMk_nhds (hg_lim.prodMk_nhds hβ_lim)
    have ht := (continuousAt_nonnegProjGradStep hv).tendsto.comp harg
    exact ht.congr fun m ↦ (hd_eq (ψ m)).symm
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hd_lim.norm.eventually
    (Ioi_mem_nhds (show δ / 2 < ‖dStar‖ by exact half_lt_self hδ_pos)))
  have hJ₁ : ∀ m ≥ M₁, δ / 2 ≤ ‖dSeq (ψ m)‖ := fun m hm ↦ (hM₁ m hm).le
  have hdk_ne : ∀ m ≥ M₁, dSeq (ψ m) ≠ 0 := fun m hm h0 ↦ by
    have := hJ₁ m hm
    rw [h0, norm_zero] at this
    linarith
  have hgd_ge : ∀ m ≥ M₁, δ ^ 2 / (4 * β_max) ≤ inner ℝ (g (xSeq (ψ m))) (dSeq (ψ m)) := by
    intro m hm
    have hxm := hx_mem (ψ m)
    have hβm := hβ_mem (ψ m)
    have hβpos' : 0 < βSeq (ψ m) := hβ_pos.trans_le hβm.1
    have hbd := inner_nonnegProjGradStep_ge hxm hβpos' hβm.2 (hxg _ hxm)
    have hnorm_sq : (δ / 2) ^ 2 ≤ ‖dSeq (ψ m)‖ ^ 2 := by
      have := hJ₁ m hm
      nlinarith [norm_nonneg (dSeq (ψ m))]
    have hβmax_pos : 0 < β_max := hβ_pos.trans_le hβ_le
    have h1 : δ ^ 2 / (4 * β_max) = (1 / β_max) * (δ / 2) ^ 2 := by ring
    rw [hd_eq (ψ m)] at hnorm_sq ⊢
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_left hnorm_sq (one_div_nonneg.mpr hβmax_pos.le))
      (hbd.1.trans hbd.2)
  have hα_zero : Tendsto (fun m ↦ αSeq (ψ m)) atTop (nhds 0) := by
    by_contra hnot_tend
    rw [Metric.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    obtain ⟨ε, hε_pos, hinf⟩ := hnot_tend
    have hdiff_tend :
        Tendsto (fun m ↦ f (xSeq (ψ m + 1)) - f (xSeq (ψ m))) atTop (nhds 0) := by
      have h1 : Tendsto (fun m ↦ f (xSeq (ψ m + 1))) atTop (nhds (f xStar)) :=
        hf_full.comp (tendsto_atTop_mono (fun m ↦ Nat.le_succ _) hψ.tendsto_atTop)
      have h2 : Tendsto (fun m ↦ f (xSeq (ψ m))) atTop (nhds (f xStar)) :=
        hf_full.comp hψ.tendsto_atTop
      simpa using h1.sub h2
    have hgain_pos : 0 < ρ * ε * (δ ^ 2 / (4 * β_max)) := by
      have hβmax_pos : 0 < β_max := hβ_pos.trans_le hβ_le
      positivity
    obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp (hdiff_tend.eventually (Iio_mem_nhds hgain_pos))
    obtain ⟨m, hm_ge, hm_dist⟩ := hinf (max M₁ M₃)
    have hm1 : M₁ ≤ m := (le_max_left _ _).trans hm_ge
    have hm3 : M₃ ≤ m := (le_max_right _ _).trans hm_ge
    have hαm_ge : ε ≤ αSeq (ψ m) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hα_pos (ψ m))] at hm_dist
      exact hm_dist
    have hasc := hstep_asc (ψ m)
    have hgain_m : ρ * ε * (δ ^ 2 / (4 * β_max)) ≤
        ρ * αSeq (ψ m) * inner ℝ (g (xSeq (ψ m))) (dSeq (ψ m)) := by
      have h1 : ρ * ε ≤ ρ * αSeq (ψ m) := mul_le_mul_of_nonneg_left hαm_ge hρ0.le
      have h2 : 0 ≤ ρ * αSeq (ψ m) := mul_nonneg hρ0.le (hα_pos (ψ m)).le
      have h3 : δ ^ 2 / (4 * β_max) ≤ inner ℝ (g (xSeq (ψ m))) (dSeq (ψ m)) := hgd_ge m hm1
      have h4 : 0 ≤ δ ^ 2 / (4 * β_max) := by
        have hβmax_pos : 0 < β_max := hβ_pos.trans_le hβ_le
        positivity
      nlinarith
    have hlt := hM₃ m hm3
    linarith
  obtain ⟨M₄, hM₄⟩ := eventually_atTop.mp (hα_zero.eventually (Iio_mem_nhds one_pos))
  have hmvt : ∀ m ≥ max M₁ M₄, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      inner ℝ (g (xSeq (ψ m) + (θ * (2 * αSeq (ψ m))) • dSeq (ψ m))) (dSeq (ψ m)) <
        ρ * inner ℝ (g (xSeq (ψ m))) (dSeq (ψ m)) := by
    intro m hm
    have hm1 : M₁ ≤ m := (le_max_left _ _).trans hm
    have hm4 : M₄ ≤ m := (le_max_right _ _).trans hm
    have hα_lt : αSeq (ψ m) < 1 := hM₄ m hm4
    have hfail := hfail_two (ψ m) (hdk_ne m hm1) hα_lt
    rw [spg1ArmijoCond_def, not_le] at hfail
    have h2α_le : 2 * αSeq (ψ m) ≤ 1 := h2α_le (ψ m) (hdk_ne m hm1) hα_lt
    have hxm := hx_mem (ψ m)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        xSeq (ψ m) + t • ((xSeq (ψ m) + (2 * αSeq (ψ m)) • dSeq (ψ m)) - xSeq (ψ m)) ∈ U := by
      intro t ht
      refine hU ?_
      have hz : nonnegSphereProj
          (xSeq (ψ m) + βSeq (ψ m) • g (xSeq (ψ m))) ∈ nonnegUnitSphere n :=
        nonnegSphereProj_add_smul_mem_nonnegUnitSphere
          (mem_nonnegOrthant_of_mem_nonnegUnitSphere hxm)
          (ne_zero_of_mem_nonnegUnitSphere hxm) (hxg _ hxm) (βSeq (ψ m))
      have hcomb : xSeq (ψ m) + t • ((xSeq (ψ m) + (2 * αSeq (ψ m)) • dSeq (ψ m)) -
          xSeq (ψ m)) =
          (1 - t * (2 * αSeq (ψ m))) • xSeq (ψ m) +
            (t * (2 * αSeq (ψ m))) • nonnegSphereProj
              (xSeq (ψ m) + βSeq (ψ m) • g (xSeq (ψ m))) := by
        rw [hd_eq (ψ m), nonnegProjGradStep_def]
        module
      rw [hcomb]
      have hαm_pos : 0 < αSeq (ψ m) := hα_pos (ψ m)
      have h0 : 0 ≤ t * (2 * αSeq (ψ m)) := mul_nonneg ht.1 (by linarith)
      have h1 : t * (2 * αSeq (ψ m)) ≤ 1 := by
        calc t * (2 * αSeq (ψ m)) ≤ 1 * 1 := mul_le_mul ht.2 h2α_le (by linarith) zero_le_one
          _ = 1 := one_mul 1
      exact convex_comb_mem_puncturedNonnegOrthant hxm hz h0 h1
    obtain ⟨θ, hθ, hmvt_eq⟩ := exists_inner_gradient_eq_sub_of_segment hg hseg
    have heq_y : (xSeq (ψ m) + (2 * αSeq (ψ m)) • dSeq (ψ m)) - xSeq (ψ m) =
        (2 * αSeq (ψ m)) • dSeq (ψ m) := by module
    rw [heq_y, real_inner_smul_right, smul_smul] at hmvt_eq
    refine ⟨θ, hθ, ?_⟩
    have hαm_pos : 0 < αSeq (ψ m) := hα_pos (ψ m)
    have h2α_pos : 0 < 2 * αSeq (ψ m) := by linarith
    have hlt_mul : (2 * αSeq (ψ m)) *
        inner ℝ (g (xSeq (ψ m) + (θ * (2 * αSeq (ψ m))) • dSeq (ψ m))) (dSeq (ψ m)) <
        (2 * αSeq (ψ m)) * (ρ * inner ℝ (g (xSeq (ψ m))) (dSeq (ψ m))) := by
      rw [hmvt_eq]
      linarith
    exact lt_of_mul_lt_mul_left hlt_mul h2α_pos.le
  choose θ hθ_mem hmvt_lt using fun m hm ↦ hmvt m hm
  let t_seq : ℕ → ℝ := fun m ↦
    if hm : max M₁ M₄ ≤ m then θ m hm * (2 * αSeq (ψ m)) else 0
  have ht_tend : Tendsto t_seq atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hα_zero) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max M₁ M₄)] with m hm
      dsimp only [t_seq]
      split_ifs with h
      · have hαm_pos : 0 < αSeq (ψ m) := hα_pos (ψ m)
        exact mul_nonneg (hθ_mem m h).1.le (by linarith)
      · exact absurd hm h
    · filter_upwards [eventually_ge_atTop (max M₁ M₄)] with m hm
      dsimp only [t_seq]
      split_ifs with h
      · have hle1 : θ m h ≤ 1 := (hθ_mem m h).2.le
        have hαm_pos : 0 < αSeq (ψ m) := hα_pos (ψ m)
        have h2pos : 0 ≤ 2 * αSeq (ψ m) := by linarith
        nlinarith
      · exact absurd hm h
  have hd_bdd : ∀ m, ‖dSeq (ψ m)‖ ≤ 2 := fun m ↦ by
    have hxm := hx_mem (ψ m)
    have hzm : nonnegSphereProj (xSeq (ψ m) + βSeq (ψ m) • g (xSeq (ψ m))) ∈
        nonnegUnitSphere n :=
      nonnegSphereProj_add_smul_mem_nonnegUnitSphere
        (mem_nonnegOrthant_of_mem_nonnegUnitSphere hxm)
        (ne_zero_of_mem_nonnegUnitSphere hxm) (hxg _ hxm) (βSeq (ψ m))
    have hnx : ‖xSeq (ψ m)‖ = 1 := (mem_nonnegUnitSphere_iff.mp hxm).2
    have hnz : ‖nonnegSphereProj (xSeq (ψ m) + βSeq (ψ m) • g (xSeq (ψ m)))‖ = 1 :=
      (mem_nonnegUnitSphere_iff.mp hzm).2
    calc ‖dSeq (ψ m)‖
        = ‖nonnegSphereProj (xSeq (ψ m) + βSeq (ψ m) • g (xSeq (ψ m))) -
            xSeq (ψ m)‖ := by rw [hd_eq (ψ m), nonnegProjGradStep_def]
      _ ≤ ‖nonnegSphereProj (xSeq (ψ m) + βSeq (ψ m) • g (xSeq (ψ m)))‖ +
            ‖xSeq (ψ m)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnz, hnx]; norm_num
  have hshift_zero : Tendsto (fun m ↦ t_seq m • dSeq (ψ m)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht_tend.abs.mul_const (2 : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun m ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hd_bdd m) (abs_nonneg _)
  have harg_tend : Tendsto (fun m ↦ xSeq (ψ m) + t_seq m • dSeq (ψ m)) atTop (nhds xStar) := by
    simpa using hx_lim.add hshift_zero
  have hgrad_shift :
      Tendsto (fun m ↦ g (xSeq (ψ m) + t_seq m • dSeq (ψ m))) atTop (nhds (g xStar)) :=
    hg_star_cont.tendsto.comp harg_tend
  have hgrad_base : Tendsto (fun m ↦ g (xSeq (ψ m))) atTop (nhds (g xStar)) :=
    hg_star_cont.tendsto.comp hx_lim
  have hdiff_grad :
      Tendsto (fun m ↦ g (xSeq (ψ m) + t_seq m • dSeq (ψ m)) - g (xSeq (ψ m)))
        atTop (nhds 0) := by
    simpa using hgrad_shift.sub hgrad_base
  have hcs_tend : Tendsto (fun m ↦
      inner ℝ (g (xSeq (ψ m) + t_seq m • dSeq (ψ m)) - g (xSeq (ψ m))) (dSeq (ψ m)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hdiff_grad.norm.mul_const (2 : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun m ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hd_bdd m) (norm_nonneg _))
  have hgap : (0 : ℝ) < (1 - ρ) * (δ ^ 2 / (4 * β_max)) := by
    have hβmax_pos : 0 < β_max := hβ_pos.trans_le hβ_le
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    positivity
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.mp
    (hcs_tend.norm.eventually (Iio_mem_nhds (by simpa using hgap)))
  set m := max M₁ (max M₄ M₅)
  have hm1 : M₁ ≤ m := le_max_left _ _
  have hm4 : M₄ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm5 : M₅ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm14 : max M₁ M₄ ≤ m := max_le hm1 hm4
  have hlt_mvt := hmvt_lt m hm14
  have ht_eq : t_seq m = θ m hm14 * (2 * αSeq (ψ m)) := by
    dsimp only [t_seq]
    split_ifs
    rfl
  have hinner_diff :
      inner ℝ (g (xSeq (ψ m) + t_seq m • dSeq (ψ m)) - g (xSeq (ψ m))) (dSeq (ψ m)) <
        -(1 - ρ) * inner ℝ (g (xSeq (ψ m))) (dSeq (ψ m)) := by
    rw [inner_sub_left, ht_eq]
    linarith
  have hge_c : (1 - ρ) * (δ ^ 2 / (4 * β_max)) ≤
      (1 - ρ) * inner ℝ (g (xSeq (ψ m))) (dSeq (ψ m)) :=
    mul_le_mul_of_nonneg_left (hgd_ge m hm1) (sub_pos.mpr hρ1).le
  have hnorm_bound :
      ‖inner ℝ (g (xSeq (ψ m) + t_seq m • dSeq (ψ m)) - g (xSeq (ψ m))) (dSeq (ψ m))‖ <
        (1 - ρ) * (δ ^ 2 / (4 * β_max)) := hM₅ m hm5
  rw [Real.norm_eq_abs] at hnorm_bound
  linarith [neg_abs_le
    (inner ℝ (g (xSeq (ψ m) + t_seq m • dSeq (ψ m)) - g (xSeq (ψ m))) (dSeq (ψ m)))]

/-- Global convergence of `SPG1` in general `C¹` form on `nonnegUnitSphere n`:
1. If `d_{β_k}(x_k) = 0` at some `k`, then `x_k` is an NCP stationary point.
2. Every accumulation point `x*` of `{x_k}` belongs to `nonnegUnitSphere n` and is an
   NCP stationary point (`d_β(x*) = 0` for all `β > 0`), and the full objective sequence `{f(x_k)}`
   converges to `f(x*)`. Moreover, `{x_k}` always admits at least one accumulation point. -/
theorem spg1_global_convergence {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x) (hg_cont : ContinuousOn g U)
    (hf_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = f x)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let seq := spg1Seq f g ρ β_min β_max x₀ β₀
    (∀ k, nonnegProjGradStep (seq k).1 (g (seq k).1) (seq k).2 = 0 →
      Complementarity.IsNCPSolution (fun _ ↦ -(g (seq k).1).ofLp) (seq k).1.ofLp) ∧
    (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
      StrictMono φ → Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar) →
      xStar ∈ nonnegUnitSphere n ∧
      (∀ β > 0, nonnegProjGradStep xStar (g xStar) β = 0) ∧
      Complementarity.IsNCPSolution (fun _ ↦ -(g xStar).ofLp) xStar.ofLp ∧
      Tendsto (fun k ↦ f (seq k).1) atTop (nhds (f xStar))) ∧
    (∃ xStar ∈ nonnegUnitSphere n,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar)) := by
  intro seq
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (seq k).1
  let βSeq : ℕ → ℝ := fun k ↦ (seq k).2
  let dSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    nonnegProjGradStep (xSeq k) (g (xSeq k)) (βSeq k)
  let αSeq : ℕ → ℝ := fun k ↦ spg1StepSize f g ρ (xSeq k) (dSeq k)
  have hxk_mem : ∀ k, xSeq k ∈ nonnegUnitSphere n :=
    spg1Seq_mem_nonnegUnitSphere f hxg ρ β_min β_max hx₀ β₀
  have hβk_mem : ∀ k, βSeq k ∈ Set.Icc β_min β_max :=
    spg1Seq_beta_mem_Icc f g ρ hβ_le x₀ hβ₀
  have hf_mono : Monotone (fun k ↦ f (xSeq k)) :=
    spg1Seq_monotone hU hg hf_hom hxg hρ0.le hρ1 hβ_pos hβ_le hx₀ hβ₀
  have hf_cont : ContinuousOn f (nonnegUnitSphere n) := fun x hx ↦
    (hg x (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hx)))
      |>.continuousAt.continuousWithinAt
  have hcomp : IsCompact (nonnegUnitSphere n) := isCompact_nonnegUnitSphere n
  have hbdd : BddAbove (f '' nonnegUnitSphere n) :=
    (hcomp.image_of_continuousOn hf_cont).bddAbove
  have hf_bdd : BddAbove (Set.range (fun k ↦ f (xSeq k))) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM ⟨xSeq k, hxk_mem k, rfl⟩
  have hf_conv : Tendsto (fun k ↦ f (xSeq k)) atTop (nhds (⨆ k, f (xSeq k))) :=
    tendsto_atTop_ciSup hf_mono hf_bdd
  refine ⟨fun k hd ↦ ?_, fun {xStar φ} hφ hlim ↦ ?_, ?_⟩
  · have hβk_pos : 0 < βSeq k := hβ_pos.trans_le (hβk_mem k).1
    exact (nonnegProjGradStep_eq_zero_iff_isNCPSolution
      (hxk_mem k) hβk_pos (hxg _ (hxk_mem k))).mp hd
  · have hxStar_mem : xStar ∈ nonnegUnitSphere n :=
      (isClosed_nonnegUnitSphere n).mem_of_tendsto hlim
        (Eventually.of_forall fun j ↦ hxk_mem (φ j))
    have hf_sub : Tendsto (fun j ↦ f (xSeq (φ j))) atTop (nhds (f xStar)) :=
      (hg xStar (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hxStar_mem)))
        |>.continuousAt.tendsto.comp hlim
    have hsup_eq : (⨆ k, f (xSeq k)) = f xStar :=
      tendsto_nhds_unique (hf_conv.comp hφ.tendsto_atTop) hf_sub
    have hf_full : Tendsto (fun k ↦ f (xSeq k)) atTop (nhds (f xStar)) := hsup_eq ▸ hf_conv
    have hstat := spg1_acc_stationary hU_open hU hg hg_cont hxg hρ0 hρ1 hβ_pos hβ_le
      hxk_mem hβk_mem (fun _ ↦ rfl) (fun k ↦ spg1StepSize_pos _ _ _ _ _)
      (fun k ↦ by
        have hβk_pos := hβ_pos.trans_le (hβk_mem k).1
        have hasc := spg1Step_sufficient_ascent hU hg hf_hom hxg hρ1 (hxk_mem k) hβk_pos
        simpa [xSeq, βSeq, dSeq, αSeq, seq, spg1Seq_succ] using hasc)
      (fun k hdk hαk ↦ by
        have hβk_pos := hβ_pos.trans_le (hβk_mem k).1
        have hxm := hxk_mem k
        have hex := exists_spg1_armijo hxm hβk_pos (hxg _ hxm)
          (hg _ (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hxm))) hρ1 hdk
        exact spg1ArmijoCond_two_mul_stepSize_false f g hex hαk)
      (fun k _ hαk ↦ by
        have hk_ne : spg1ArmijoIndex f g ρ (xSeq k) (dSeq k) ≠ 0 := fun h0 ↦ by
          have h1 : αSeq k = 1 := by
            dsimp only [αSeq]
            rw [spg1StepSize, h0, pow_zero]
          linarith
        have hk_eq : (2 : ℝ) * αSeq k =
            (2 : ℝ)⁻¹ ^ (spg1ArmijoIndex f g ρ (xSeq k) (dSeq k) - 1) := by
          have hk : spg1ArmijoIndex f g ρ (xSeq k) (dSeq k) =
              (spg1ArmijoIndex f g ρ (xSeq k) (dSeq k) - 1) + 1 :=
            (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)).symm
          dsimp only [αSeq]
          rw [spg1StepSize]
          conv_lhs => rw [hk, pow_succ]
          ring
        rw [hk_eq]
        exact pow_le_one₀ (by norm_num) (by norm_num))
      hxStar_mem hf_full hφ hlim
    refine ⟨hxStar_mem, hstat, ?_, hf_full⟩
    exact (nonnegProjGradStep_eq_zero_iff_isNCPSolution
      hxStar_mem hβ_pos (hxg xStar hxStar_mem)).mp (hstat β_min hβ_pos)
  · exact hcomp.tendsto_subseq hxk_mem

/-- Exact NCP equivalence between `-(logMeritGrad A B x.ofLp)` and `IsTEiCPSolution` when
`1 ≤ m`, `x ∈ nonnegUnitSphere n`, and both homogeneous forms are strictly positive. -/
theorem isNCPSolution_neg_logMeritGrad_iff_isTEiCPSolution {m n : ℕ} (hm : 1 ≤ m)
    (A B : CubicTensor m n ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n)
    (hAx : 0 < A.homogForm x.ofLp) (hBx : 0 < B.homogForm x.ofLp) :
    Complementarity.IsNCPSolution (fun _ ↦ -(logMeritGrad A B x.ofLp)) x.ofLp ↔
      IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦
    (ne_zero_of_mem_nonnegUnitSphere hx) (PiLp.ext fun i ↦ congrFun h0 i)
  have hscale : -(logMeritGrad A B x.ofLp) =
      ((m : ℝ) / A.homogForm x.ofLp) •
        (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) := by
    funext i
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, logMeritGrad_apply,
      rayleigh_def]
    field_simp [hAx.ne', hBx.ne']
    ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : 0 < (m : ℝ) / A.homogForm x.ofLp := div_pos hm_pos hAx
  rw [Complementarity.isNCPSolution_iff_dotProduct_eq_zero, hscale]
  constructor
  · rintro ⟨hx_nn, hdual_sc, hdot_sc⟩
    refine ⟨hx_ne, hx_nn, fun i ↦ ?_, ?_⟩
    · have hi := hdual_sc i
      rw [Pi.smul_apply, smul_eq_mul] at hi
      exact nonneg_of_mul_nonneg_right hi hc_pos
    · rw [dotProduct_smul, smul_eq_mul] at hdot_sc
      exact (mul_eq_zero.mp hdot_sc).resolve_left hc_pos.ne'
  · intro hsol
    refine ⟨hsol.nonneg, fun i ↦ ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc_pos.le (hsol.dual_nonneg i)
    · rw [dotProduct_smul, smul_eq_mul, hsol.dotProduct_eq_zero, mul_zero]

/-- Stationarity equivalence for the logarithmic merit function `logMerit A B`: when
`x ∈ nonnegUnitSphere n`, `0 < β`, `1 ≤ m`, `0 < A x^m`, and `0 < B x^m`,
`d_β(x) = 0` iff `(rayleigh A B x, x)` solves `TEiCP(A, B)`. -/
theorem nonnegProjGradStep_logMeritGrad_eq_zero_iff_isTEiCPSolution {m n : ℕ} (hm : 1 ≤ m)
    (A B : CubicTensor m n ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {β : ℝ} (hx : x ∈ nonnegUnitSphere n)
    (hβ : 0 < β) (hAx : 0 < A.homogForm x.ofLp) (hBx : 0 < B.homogForm x.ofLp) :
    nonnegProjGradStep x (WithLp.toLp 2 (logMeritGrad A B x.ofLp)) β = 0 ↔
      IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
  have hxg : inner ℝ x (WithLp.toLp 2 (logMeritGrad A B x.ofLp)) = 0 := by
    rw [PiLp.inner_apply]
    simpa [dotProduct, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using
      logMeritGrad_dotProduct_self hm A B hAx.ne' hBx.ne'
  exact (nonnegProjGradStep_eq_zero_iff_isNCPSolution hx hβ hxg).trans
    (isNCPSolution_neg_logMeritGrad_iff_isTEiCPSolution hm A B hx hAx hBx)

/-- Converts general SPG convergence on `rayleigh A B` to TEiCP solution and eigenvalue
convergence. -/
theorem rayleigh_spg_of_convergence {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hB_sc : B.IsStrictlyCopositive)
    (seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ)
    (hx_mem : ∀ k, (seq k).1 ∈ nonnegUnitSphere n)
    (hβ_pos_k : ∀ k, 0 < (seq k).2)
    (hconv :
      (∀ k, nonnegProjGradStep (seq k).1
          (WithLp.toLp 2 (rayleighGrad A B (seq k).1.ofLp)) (seq k).2 = 0 →
        Complementarity.IsNCPSolution
          (fun _ ↦ -(WithLp.toLp 2 (rayleighGrad A B (seq k).1.ofLp)).ofLp) (seq k).1.ofLp) ∧
      (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar) →
        xStar ∈ nonnegUnitSphere n ∧
        (∀ β > 0, nonnegProjGradStep xStar
          (WithLp.toLp 2 (rayleighGrad A B xStar.ofLp)) β = 0) ∧
        Complementarity.IsNCPSolution
          (fun _ ↦ -(WithLp.toLp 2 (rayleighGrad A B xStar.ofLp)).ofLp) xStar.ofLp ∧
        Tendsto (fun k ↦ rayleigh A B (seq k).1.ofLp) atTop (nhds (rayleigh A B xStar.ofLp))) ∧
      (∃ xStar ∈ nonnegUnitSphere n,
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar))) :
    (∀ k, nonnegProjGradStep (seq k).1
        (WithLp.toLp 2 (rayleighGrad A B (seq k).1.ofLp)) (seq k).2 = 0 →
      IsTEiCPSolution A B (rayleigh A B (seq k).1.ofLp) (seq k).1.ofLp) ∧
    (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
      StrictMono φ → Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar) →
      xStar ∈ nonnegUnitSphere n ∧
      IsTEiCPSolution A B (rayleigh A B xStar.ofLp) xStar.ofLp ∧
      rayleigh A B xStar.ofLp ∈ teicpEigenvalueSet A B ∧
      Tendsto (fun k ↦ rayleigh A B (seq k).1.ofLp) atTop (nhds (rayleigh A B xStar.ofLp))) ∧
    (∃ xStar ∈ nonnegUnitSphere n,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar)) := by
  refine ⟨fun k hk ↦ ?_, fun {xStar φ} hφ hlim ↦ ?_, hconv.2.2⟩
  · have hxk := hx_mem k
    have hBx : 0 < B.homogForm (seq k).1.ofLp :=
      hB_sc _ (mem_nonnegUnitSphere_iff.mp hxk).1 fun h0 ↦
        (ne_zero_of_mem_nonnegUnitSphere hxk) (PiLp.ext fun i ↦ congrFun h0 i)
    exact (nonnegProjGradStep_rayleighGrad_eq_zero_iff_isTEiCPSolution hm A B hxk
      (hβ_pos_k k) hBx).mp hk
  · obtain ⟨hxStar_mem, hstat, _, hf_full⟩ := hconv.2.1 hφ hlim
    have hBxStar : 0 < B.homogForm xStar.ofLp :=
      hB_sc _ (mem_nonnegUnitSphere_iff.mp hxStar_mem).1 fun h0 ↦
        (ne_zero_of_mem_nonnegUnitSphere hxStar_mem) (PiLp.ext fun i ↦ congrFun h0 i)
    have hsol : IsTEiCPSolution A B (rayleigh A B xStar.ofLp) xStar.ofLp :=
      (nonnegProjGradStep_rayleighGrad_eq_zero_iff_isTEiCPSolution hm A B hxStar_mem
        one_pos hBxStar).mp (hstat 1 one_pos)
    exact ⟨hxStar_mem, hsol, ⟨xStar.ofLp, hsol⟩, hf_full⟩

/-- Converts general SPG convergence on `logMerit A B` to TEiCP solution and
Rayleigh-quotient eigenvalue convergence. -/
theorem logMerit_spg_of_convergence {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hpos : ∀ x ∈ nonnegUnitSphere n,
      0 < A.homogForm x.ofLp ∧ 0 < B.homogForm x.ofLp)
    (seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ)
    (hx_mem : ∀ k, (seq k).1 ∈ nonnegUnitSphere n)
    (hconv :
      (∀ k, nonnegProjGradStep (seq k).1
          (WithLp.toLp 2 (logMeritGrad A B (seq k).1.ofLp)) (seq k).2 = 0 →
        Complementarity.IsNCPSolution
          (fun _ ↦ -(WithLp.toLp 2 (logMeritGrad A B (seq k).1.ofLp)).ofLp) (seq k).1.ofLp) ∧
      (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar) →
        xStar ∈ nonnegUnitSphere n ∧
        (∀ β > 0, nonnegProjGradStep xStar
          (WithLp.toLp 2 (logMeritGrad A B xStar.ofLp)) β = 0) ∧
        Complementarity.IsNCPSolution
          (fun _ ↦ -(WithLp.toLp 2 (logMeritGrad A B xStar.ofLp)).ofLp) xStar.ofLp ∧
        Tendsto (fun k ↦ logMerit A B (seq k).1.ofLp) atTop (nhds (logMerit A B xStar.ofLp))) ∧
      (∃ xStar ∈ nonnegUnitSphere n,
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar))) :
    (∀ k, nonnegProjGradStep (seq k).1
        (WithLp.toLp 2 (logMeritGrad A B (seq k).1.ofLp)) (seq k).2 = 0 →
      IsTEiCPSolution A B (rayleigh A B (seq k).1.ofLp) (seq k).1.ofLp) ∧
    (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
      StrictMono φ → Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar) →
      xStar ∈ nonnegUnitSphere n ∧
      IsTEiCPSolution A B (rayleigh A B xStar.ofLp) xStar.ofLp ∧
      rayleigh A B xStar.ofLp ∈ teicpEigenvalueSet A B ∧
      Tendsto (fun k ↦ rayleigh A B (seq k).1.ofLp) atTop (nhds (rayleigh A B xStar.ofLp))) ∧
    (∃ xStar ∈ nonnegUnitSphere n,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar)) := by
  refine ⟨fun k hk ↦ ?_, fun {xStar φ} hφ hlim ↦ ?_, hconv.2.2⟩
  · have hmem := hpos _ (hx_mem k)
    exact (isNCPSolution_neg_logMeritGrad_iff_isTEiCPSolution hm A B (hx_mem k)
      hmem.1 hmem.2).mp (hconv.1 k hk)
  · obtain ⟨hxStar_mem, _, hncp, hf_full⟩ := hconv.2.1 hφ hlim
    have hmem := hpos _ hxStar_mem
    have hsol := (isNCPSolution_neg_logMeritGrad_iff_isTEiCPSolution hm A B hxStar_mem
      hmem.1 hmem.2).mp hncp
    exact ⟨hxStar_mem, hsol, ⟨xStar.ofLp, hsol⟩,
      rayleigh_tendsto_of_logMerit_tendsto hx_mem hxStar_mem hpos hf_full⟩

/-- Specialization of `spg1_global_convergence` to `rayleigh A B` for symmetric tensors `A, B`
with `B` strictly copositive. -/
theorem rayleigh_spg1_global_convergence {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rayleigh A B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad A B y.ofLp)
    let seq := spg1Seq f g ρ β_min β_max x₀ β₀
    (∀ k, nonnegProjGradStep (seq k).1 (g (seq k).1) (seq k).2 = 0 →
      IsTEiCPSolution A B (rayleigh A B (seq k).1.ofLp) (seq k).1.ofLp) ∧
    (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
      StrictMono φ → Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar) →
      xStar ∈ nonnegUnitSphere n ∧
      IsTEiCPSolution A B (rayleigh A B xStar.ofLp) xStar.ofLp ∧
      rayleigh A B xStar.ofLp ∈ teicpEigenvalueSet A B ∧
      Tendsto (fun k ↦ rayleigh A B (seq k).1.ofLp) atTop (nhds (rayleigh A B xStar.ofLp))) ∧
    (∃ xStar ∈ nonnegUnitSphere n,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar)) := by
  obtain ⟨hU_open, hU, hg, hg_cont, hf_hom, hxg, _⟩ := rayleigh_spg_setup hm hA hB hB_sc
  exact rayleigh_spg_of_convergence hm hB_sc _
    (spg1Seq_mem_nonnegUnitSphere _ hxg ρ β_min β_max hx₀ β₀)
    (fun k ↦ hβ_pos.trans_le (spg1Seq_beta_mem_Icc _ _ ρ hβ_le x₀ hβ₀ k).1)
    (spg1_global_convergence hU_open hU hg hg_cont hf_hom hxg hρ0 hρ1 hβ_pos hβ_le hx₀ hβ₀)

/-- Specialization of `spg1_global_convergence` to `logMerit A B` for symmetric strictly
copositive tensors `A` and `B`. -/
theorem logMerit_spg1_global_convergence {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA_sc : A.IsStrictlyCopositive) (hB_sc : B.IsStrictlyCopositive)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ logMerit A B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (logMeritGrad A B y.ofLp)
    let seq := spg1Seq f g ρ β_min β_max x₀ β₀
    (∀ k, nonnegProjGradStep (seq k).1 (g (seq k).1) (seq k).2 = 0 →
      IsTEiCPSolution A B (rayleigh A B (seq k).1.ofLp) (seq k).1.ofLp) ∧
    (∀ {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ},
      StrictMono φ → Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar) →
      xStar ∈ nonnegUnitSphere n ∧
      IsTEiCPSolution A B (rayleigh A B xStar.ofLp) xStar.ofLp ∧
      rayleigh A B xStar.ofLp ∈ teicpEigenvalueSet A B ∧
      Tendsto (fun k ↦ rayleigh A B (seq k).1.ofLp) atTop (nhds (rayleigh A B xStar.ofLp))) ∧
    (∃ xStar ∈ nonnegUnitSphere n,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ (seq (φ j)).1) atTop (nhds xStar)) := by
  obtain ⟨hU_open, hU, hg, hg_cont, hf_hom, hxg, hpos⟩ :=
    logMerit_spg_setup hm hA hB hA_sc hB_sc
  exact logMerit_spg_of_convergence hm hpos _
    (spg1Seq_mem_nonnegUnitSphere _ hxg ρ β_min β_max hx₀ β₀)
    (spg1_global_convergence hU_open hU hg hg_cont hf_hom hxg hρ0 hρ1 hβ_pos hβ_le hx₀ hβ₀)

end SPG1

end Papers.arxiv_1601_01738
