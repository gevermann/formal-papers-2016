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

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Conic.SphereProjection

import Mathlib.Algebra.Order.Chebyshev

/-!
# Cone-Sphere Projection Geometry for Nonnegative Unit Spheres

This module formalizes the geometry of the nonnegative unit sphere
$\Omega = \mathbb{S}^{n-1}_+ = \{x \in \mathbb{R}^n : x \ge 0,\ \|x\|_2 = 1\}$, the
Bauschke–Bui–Wang cone-sphere projection outside the polar cone, the projected gradient step
$d_\beta(x) = P_\Omega(x + \beta g) - x$, and the exact ascent inequality and boundary analysis
for spectral projected gradient methods on `EuclideanSpace ℝ (Fin n)`.

1. **Nonnegative unit sphere (`nonnegUnitSphere`)**: defined as
   `(ProperCone.nonnegOrthant (Fin n)).unitSection`, with coordinatewise and dot-product
   characterizations, closedness, compactness, nonemptiness for `0 < n`, `1 ≤ ∑ i, x.ofLp i`, and
   the $\ell_1$–$\ell_2$ lower bound `(Real.sqrt n)⁻¹ ≤ ‖x‖` when `0 ≤ x` and `1 ≤ ∑ i, x.ofLp i`.
2. **Non-convexity and projection variational inequality failure**: for `2 ≤ n`,
   `nonnegUnitSphere n` is non-convex, and on `EuclideanSpace ℝ (Fin 2)` the closest point in
   `nonnegUnitSphere 2` can violate the convex projection variational inequality
   `inner ℝ (v - p) (u - p) ≤ 0`.
3. **Canonical sphere projection outside the polar cone (`nonnegSphereProj`)**:
   normalized projection onto `nonnegOrthant (Fin n)` (guarded at `0`), uniqueness as the
   `sphereProj` singleton outside `(nonnegOrthant (Fin n)).polar`, continuity on the open
   complement of the polar cone, and tangent-orthogonality closure (`x + β • g` stays outside the
   polar cone whenever `x ∈ nonnegOrthant (Fin n)`, `x ≠ 0`, and `inner ℝ x g = 0`).
4. **Projected gradient step (`nonnegProjGradStep`)**: ascent inequality
   `1 / β_max * ‖d‖ ^ 2 ≤ 1 / β * ‖d‖ ^ 2 ≤ inner ℝ g d` for `x ∈ nonnegUnitSphere n`,
   interior-ray ascent and NCP stationarity equivalence for `x ∈ nonnegOrthant (Fin n) \ {0}`,
   and explicit failure of the quadratic bound when `‖x‖ < 1`.

## Main declarations

- `nonnegUnitSphere`, `nonnegUnitSphere_def`,
  `mem_nonnegUnitSphere_iff`, `mem_nonnegUnitSphere_iff_dotProduct`,
  `mem_nonnegOrthant_of_mem_nonnegUnitSphere`,
  `isClosed_nonnegUnitSphere`, `isCompact_nonnegUnitSphere`,
  `nonempty_nonnegUnitSphere`, `ne_zero_of_mem_nonnegUnitSphere`,
  `sum_ge_one_of_mem_nonnegUnitSphere`,
  `inv_sqrt_le_norm_of_sum_ge_one`.
- `not_convex_nonnegUnitSphere`,
  `exists_projection_variational_ineq_failure`.
- `nonnegSphereProj`, `nonnegSphereProj_def`,
  `mem_polar_nonnegOrthant_iff`, `notMem_polar_nonnegOrthant_iff`,
  `notMem_polar_of_inner_pos`,
  `nonnegSphereProj_mem_nonnegUnitSphere_of_notMem_polar`,
  `sphereProj_eq_singleton_nonnegSphereProj_of_notMem_polar`,
  `continuousOn_nonnegSphereProj`,
  `add_smul_notMem_polar_of_inner_eq_zero`,
  `norm_le_norm_proj_add_smul`,
  `nonnegSphereProj_add_smul_mem_nonnegUnitSphere`,
  `sphereProj_add_smul_eq_singleton`.
- `nonnegProjGradStep`, `nonnegProjGradStep_def`,
  `inner_nonnegProjGradStep_ge`,
  `inv_mul_norm_sq_nonnegProjGradStep_le_inner`,
  `inner_nonnegProjGradStep_nonneg`,
  `proj_add_smul_eq_self_iff_isNCPSolution`,
  `inner_nonnegProjGradStep_eq_zero_iff_isNCPSolution`,
  `nonnegProjGradStep_eq_zero_iff_isNCPSolution`,
  `exists_norm_lt_one_lemma1_failure`.

## Source correspondence

Formalization of `ProjectedGradientmethods.tex`
(`arXiv:1601.01738v1`, compiled lines 1–901):
- Equation `(3)` (line 177):
  `nonnegUnitSphere` and its unit-section properties.
- Section 3 (lines 278–293, Lemma 1 / Eq. `(9)`):
  `nonnegSphereProj`, `nonnegProjGradStep`,
  `inner_nonnegProjGradStep_ge`, and stationary-point / NCP characterizations.

## Formalization Notes

- **Lines 278–279**: The text asserts that $\Omega = \mathbb{S}^{n-1}_+$ is a closed convex set and
  infers the convex projection variational inequality $(v - P_\Omega(v))^T(u - P_\Omega(v)) \le 0$
  for all $u \in \Omega$, $v \in \mathbb{R}^n$. Both claims fail for $n \ge 2$: formalized in
  `not_convex_nonnegUnitSphere` and
  `exists_projection_variational_ineq_failure`
  (with `v = !₂[-1 / 4, -1 / 2]`, `p = !₂[1, 0]`, `u = !₂[0, 1]`). Nevertheless, Lemma 1
  (Eq. `(9)`) remains true for $x \in \Omega$ with $x^T g = 0$ via the
  Bauschke–Bui–Wang cone-projection identity (`inner_nonnegProjGradStep_ge`).
- **Lines 284–293 (interior-ray step-norm failure when `‖x‖ < 1`)**: For iterates inside the unit
  ball (`‖x‖ < 1`), the quadratic bound `(1 / β) * ‖d_β(x)‖ ^ 2 ≤ inner ℝ g (d_β(x))` fails
  (`exists_norm_lt_one_lemma1_failure`), though `0 ≤ inner ℝ g (d_β(x))` and the
  equivalence `inner ℝ g (d_β(x)) = 0 ↔ Complementarity.IsNCPSolution (-g) x` still hold on all
  nonzero rays in `nonnegOrthant (Fin n)` (`inner_nonnegProjGradStep_nonneg`,
  `inner_nonnegProjGradStep_eq_zero_iff_isNCPSolution`).
-/

@[expose] public section

open ProperCone

namespace Papers.arxiv_1601_01738

/-! ### Nonnegative unit sphere $\Omega = \mathbb{S}^{n-1}_+$ -/

section NonnegUnitSphere

/-- The nonnegative unit sphere `{x : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ x.ofLp i) ∧ ‖x‖ = 1}`,
defined as the unit-sphere section `(nonnegOrthant (Fin n)).unitSection`. -/
noncomputable def nonnegUnitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (nonnegOrthant (Fin n)).unitSection

/-- Definitional equality for `nonnegUnitSphere`. -/
lemma nonnegUnitSphere_def (n : ℕ) :
    nonnegUnitSphere n = (nonnegOrthant (Fin n)).unitSection := rfl

/-- Membership in `nonnegUnitSphere n` means all coordinates are nonnegative and
`‖x‖ = 1`. -/
@[simp, grind =] lemma mem_nonnegUnitSphere_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegUnitSphere n ↔ (∀ i, 0 ≤ x.ofLp i) ∧ ‖x‖ = 1 := by
  rw [nonnegUnitSphere_def, mem_unitSection_iff, mem_nonnegOrthant_iff]

/-- Every point of `nonnegUnitSphere n` belongs to `ProperCone.nonnegOrthant (Fin n)`.
-/
theorem mem_nonnegOrthant_of_mem_nonnegUnitSphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) : x ∈ nonnegOrthant (Fin n) :=
  mem_nonnegOrthant_iff.mpr (mem_nonnegUnitSphere_iff.mp hx).1

/-- Dot-product characterization of membership in `nonnegUnitSphere n`. -/
theorem mem_nonnegUnitSphere_iff_dotProduct {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegUnitSphere n ↔ (∀ i, 0 ≤ x.ofLp i) ∧ x.ofLp ⬝ᵥ x.ofLp = 1 := by
  rw [mem_nonnegUnitSphere_iff]
  refine and_congr_right fun _ ↦ ?_
  have hsq : ‖x‖ = 1 ↔ ‖x‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg x]⟩
  rw [hsq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The nonnegative unit sphere `nonnegUnitSphere n` is closed. -/
theorem isClosed_nonnegUnitSphere (n : ℕ) : IsClosed (nonnegUnitSphere n) := by
  rw [nonnegUnitSphere_def]
  exact isClosed_unitSection (nonnegOrthant (Fin n))

/-- The nonnegative unit sphere `nonnegUnitSphere n` is compact. -/
theorem isCompact_nonnegUnitSphere (n : ℕ) : IsCompact (nonnegUnitSphere n) := by
  rw [nonnegUnitSphere_def]
  exact isCompact_unitSection (nonnegOrthant (Fin n))

/-- For `0 < n`, `nonnegUnitSphere n` is nonempty. -/
theorem nonempty_nonnegUnitSphere {n : ℕ} (hn : 0 < n) : (nonnegUnitSphere n).Nonempty := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  refine ⟨e, mem_nonnegUnitSphere_iff.mpr ⟨fun i ↦ ?_, by simp [e]⟩⟩
  dsimp only [e]
  rw [PiLp.single_apply]
  split_ifs <;> norm_num

/-- Every point of `nonnegUnitSphere n` is nonzero. -/
theorem ne_zero_of_mem_nonnegUnitSphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) : x ≠ 0 := by
  intro h0
  have hnorm := (mem_nonnegUnitSphere_iff.mp hx).2
  simp [h0] at hnorm

/-- Every point `x ∈ nonnegUnitSphere n` satisfies `1 ≤ ∑ i, x.ofLp i`. -/
theorem sum_ge_one_of_mem_nonnegUnitSphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) : 1 ≤ ∑ i : Fin n, x.ofLp i := by
  obtain ⟨hx_nonneg, hx_norm⟩ := mem_nonnegUnitSphere_iff.mp hx
  have hsq : ∑ i : Fin n, x.ofLp i ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq] at h1
  by_contra hlt
  push Not at hlt
  have hle_one : ∀ i : Fin n, x.ofLp i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hx_nonneg j) (Finset.mem_univ i)).trans hlt.le
  have hsum_le : ∑ i : Fin n, x.ofLp i ^ 2 ≤ ∑ i : Fin n, x.ofLp i :=
    Finset.sum_le_sum fun i _ ↦ by nlinarith [hx_nonneg i, hle_one i]
  linarith

/-- Any nonnegative vector `x : EuclideanSpace ℝ (Fin n)` (`0 < n`) with coordinate sum at least
`1` has Euclidean norm at least `(Real.sqrt n)⁻¹`. -/
theorem inv_sqrt_le_norm_of_sum_ge_one {n : ℕ} (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, 0 ≤ x.ofLp i) (hsum : 1 ≤ ∑ i : Fin n, x.ofLp i) :
    (Real.sqrt n)⁻¹ ≤ ‖x‖ := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [inv_le_iff_one_le_mul₀ hsqrt_pos]
  have habs : ∑ i : Fin n, |x.ofLp i| = ∑ i : Fin n, x.ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)
  have h1_le : (1 : ℝ) ≤ (∑ i : Fin n, |x.ofLp i|) ^ 2 := by
    rw [habs]
    nlinarith
  have hcs : (∑ i : Fin n, |x.ofLp i|) ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ |x.ofLp i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
    rwa [EuclideanSpace.real_norm_sq_eq]
  have hmul_sq : 1 ≤ (‖x‖ * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
    exact h1_le.trans hcs
  have hmul_nonneg : 0 ≤ ‖x‖ * Real.sqrt n := mul_nonneg (norm_nonneg x) hsqrt_pos.le
  nlinarith

end NonnegUnitSphere

/-! ### Non-convexity and projection variational inequality counterexample -/

section NonConvexityAndCounterexamples

/-- For `2 ≤ n`, `nonnegUnitSphere n` is not convex. -/
theorem not_convex_nonnegUnitSphere {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ (nonnegUnitSphere n) := by
  intro hconv
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ (1 : ℝ)
  have he₀ : e₀ ∈ nonnegUnitSphere n := by
    refine mem_nonnegUnitSphere_iff.mpr ⟨fun i ↦ ?_, by simp [e₀]⟩
    dsimp only [e₀]
    rw [PiLp.single_apply]
    split_ifs <;> norm_num
  have he₁ : e₁ ∈ nonnegUnitSphere n := by
    refine mem_nonnegUnitSphere_iff.mpr ⟨fun i ↦ ?_, by simp [e₁]⟩
    dsimp only [e₁]
    rw [PiLp.single_apply]
    split_ifs <;> norm_num
  have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∈ nonnegUnitSphere n :=
    hconv he₀ he₁ (by norm_num) (by norm_num) (by norm_num)
  have hnorm := (mem_nonnegUnitSphere_iff.mp hmid).2
  have horth : inner ℝ e₀ e₁ = 0 := by
    dsimp only [e₀, e₁]
    rw [EuclideanSpace.inner_single_left]
    simp [hi₀₁]
  have hsq : ‖(1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁‖ ^ 2 = 1 / 2 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth]
    simp only [RCLike.conj_to_real, mul_zero, add_zero, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2), show ‖e₀‖ = 1 by simp [e₀], show ‖e₁‖ = 1 by simp [e₁]]
    norm_num
  rw [hnorm, one_pow] at hsq
  norm_num at hsq

/-- Explicit `Fin 2` counterexample showing that metric projection onto `nonnegUnitSphere 2` fails
the convex projection variational inequality: `v = !₂[-1 / 4, -1 / 2]`, `p = !₂[1, 0]`, and
`u = !₂[0, 1]` satisfy `p ∈ (nonnegOrthant (Fin 2)).sphereProj v`, `u ∈ nonnegUnitSphere 2`, and
`0 < inner ℝ (v - p) (u - p)` (with inner product equal to `3 / 4`). -/
theorem exists_projection_variational_ineq_failure :
    ∃ (v p u : EuclideanSpace ℝ (Fin 2)),
      p ∈ (nonnegOrthant (Fin 2)).sphereProj v ∧ u ∈ nonnegUnitSphere 2 ∧
        0 < inner ℝ (v - p) (u - p) := by
  let v : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 4, -1 / 2]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hp_mem : p ∈ (nonnegOrthant (Fin 2)).unitSection := by
    rw [← nonnegUnitSphere_def, mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [p]
    nlinarith [norm_nonneg p]
  have hu_mem : u ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [u], ?_⟩
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [u]
    nlinarith [norm_nonneg u]
  have hp_proj : p ∈ (nonnegOrthant (Fin 2)).sphereProj v := by
    rw [mem_sphereProj_iff]
    refine ⟨hp_mem, fun w hw ↦ ?_⟩
    rw [← nonnegUnitSphere_def, mem_nonnegUnitSphere_iff] at hw
    obtain ⟨hw_nonneg, hw_norm⟩ := hw
    have hw_sq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    have hw_lin : 1 ≤ w.ofLp 0 + 2 * w.ofLp 1 := by
      have hsq : 1 ≤ (w.ofLp 0 + 2 * w.ofLp 1) ^ 2 := by
        nlinarith [hw_nonneg 0, hw_nonneg 1, hw_sq]
      nlinarith [hw_nonneg 0, hw_nonneg 1]
    have hvp_sq : ‖v - p‖ ^ 2 = 29 / 16 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [v, p]
    have hvw_sq : ‖v - w‖ ^ 2 = 21 / 16 + (w.ofLp 0 + 2 * w.ofLp 1) / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      linarith [hw_sq]
    have hsq_le : ‖v - p‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hinner : 0 < inner ℝ (v - p) (u - p) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, RCLike.conj_to_real,
      v, p, u, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  exact ⟨v, p, u, hp_proj, hu_mem, hinner⟩

end NonConvexityAndCounterexamples

/-! ### Canonical sphere projection outside the polar cone -/

section NonnegSphereProj

/-- Membership in `(nonnegOrthant (Fin n)).polar` means every coordinate is nonpositive. -/
theorem mem_polar_nonnegOrthant_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ (nonnegOrthant (Fin n)).polar ↔ ∀ i, v.ofLp i ≤ 0 := by
  rw [mem_polar_iff]
  refine ⟨fun h i ↦ ?_, fun hv x hx ↦ ?_⟩
  · have h₀ := h (EuclideanSpace.single i (1 : ℝ)) fun j ↦ by
      rw [PiLp.single_apply]
      split_ifs <;> norm_num
    simpa [EuclideanSpace.inner_single_left] using h₀
  · rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    exact mul_nonpos_of_nonpos_of_nonneg (hv i) ((mem_nonnegOrthant_iff.mp hx) i)

/-- A vector lies outside `(nonnegOrthant (Fin n)).polar` if and only if at least one coordinate
is strictly positive. -/
theorem notMem_polar_nonnegOrthant_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∉ (nonnegOrthant (Fin n)).polar ↔ ∃ i, 0 < v.ofLp i := by
  rw [mem_polar_nonnegOrthant_iff]
  push Not
  rfl

/-- If `x ∈ nonnegOrthant (Fin n)` satisfies `0 < inner ℝ v x`, then
`v ∉ (nonnegOrthant (Fin n)).polar`. -/
theorem notMem_polar_of_inner_pos {n : ℕ} {v x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant (Fin n)) (hpos : 0 < inner ℝ v x) :
    v ∉ (nonnegOrthant (Fin n)).polar := by
  intro hv
  have hle := (mem_polar_iff.mp hv) x hx
  rw [real_inner_comm] at hle
  linarith

/-- Canonical projection onto `nonnegUnitSphere n` obtained by normalizing
`(nonnegOrthant (Fin n)).proj v`, guarded to return `0` when `(nonnegOrthant (Fin n)).proj v = 0`.
Outside `(nonnegOrthant (Fin n)).polar`, this selects the unique point of
`(nonnegOrthant (Fin n)).sphereProj v`. -/
noncomputable def nonnegSphereProj {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  @ite _ ((nonnegOrthant (Fin n)).proj v = 0) (Classical.propDecidable _) 0
    (‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v)

/-- Definitional equality for `nonnegSphereProj`. -/
lemma nonnegSphereProj_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    nonnegSphereProj v =
      @ite _ ((nonnegOrthant (Fin n)).proj v = 0) (Classical.propDecidable _) 0
        (‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v) := rfl

/-- Unconditional normalized-projection formula for `nonnegSphereProj`. -/
theorem nonnegSphereProj_eq_inv_norm_smul_proj {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    nonnegSphereProj v = ‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v := by
  rw [nonnegSphereProj_def]
  split_ifs with h
  · simp [h]
  · rfl

/-- When `(nonnegOrthant (Fin n)).proj v = 0`, `nonnegSphereProj v = 0`. -/
theorem nonnegSphereProj_of_proj_eq_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (h : (nonnegOrthant (Fin n)).proj v = 0) : nonnegSphereProj v = 0 := by
  rw [nonnegSphereProj_def]
  split_ifs
  rfl

/-- When `(nonnegOrthant (Fin n)).proj v ≠ 0`, `nonnegSphereProj v` equals
`‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v`. -/
theorem nonnegSphereProj_of_proj_ne_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (h : (nonnegOrthant (Fin n)).proj v ≠ 0) :
    nonnegSphereProj v =
      ‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v := by
  rw [nonnegSphereProj_def]
  split_ifs
  · contradiction
  · rfl

/-- On the polar cone `(nonnegOrthant (Fin n)).polar`, `nonnegSphereProj` vanishes. -/
theorem nonnegSphereProj_of_mem_polar {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ (nonnegOrthant (Fin n)).polar) : nonnegSphereProj v = 0 :=
  nonnegSphereProj_of_proj_eq_zero ((nonnegOrthant (Fin n)).proj_eq_zero_iff.mpr hv)

/-- At `0`, `nonnegSphereProj` evaluates to `0`. -/
@[simp] theorem nonnegSphereProj_zero (n : ℕ) :
    nonnegSphereProj (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  nonnegSphereProj_of_mem_polar ((nonnegOrthant (Fin n)).polar.zero_mem)

/-- Outside `(nonnegOrthant (Fin n)).polar`,
`nonnegSphereProj v = ‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v`. -/
theorem nonnegSphereProj_of_notMem_polar {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∉ (nonnegOrthant (Fin n)).polar) :
    nonnegSphereProj v =
      ‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v :=
  nonnegSphereProj_of_proj_ne_zero fun h ↦ hv ((nonnegOrthant (Fin n)).proj_eq_zero_iff.mp h)

/-- For any `v ∉ (nonnegOrthant (Fin n)).polar`, `nonnegSphereProj v` lies in
`nonnegUnitSphere n`. -/
theorem nonnegSphereProj_mem_nonnegUnitSphere_of_notMem_polar {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∉ (nonnegOrthant (Fin n)).polar) :
    nonnegSphereProj v ∈ nonnegUnitSphere n := by
  have hp0 : (nonnegOrthant (Fin n)).proj v ≠ 0 :=
    fun h ↦ hv ((nonnegOrthant (Fin n)).proj_eq_zero_iff.mp h)
  have hp_pos : 0 < ‖(nonnegOrthant (Fin n)).proj v‖ := norm_pos_iff.mpr hp0
  rw [nonnegSphereProj_of_notMem_polar hv, nonnegUnitSphere_def, mem_unitSection_iff]
  refine ⟨(nonnegOrthant (Fin n)).smul_mem ((nonnegOrthant (Fin n)).proj_mem v)
      (inv_nonneg.mpr hp_pos.le), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']

/-- **Bauschke–Bui–Wang singleton projection**: for `v ∉ (nonnegOrthant (Fin n)).polar`,
`(nonnegOrthant (Fin n)).sphereProj v = {nonnegSphereProj v}`. -/
theorem sphereProj_eq_singleton_nonnegSphereProj_of_notMem_polar {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∉ (nonnegOrthant (Fin n)).polar) :
    (nonnegOrthant (Fin n)).sphereProj v = {nonnegSphereProj v} := by
  rw [sphereProj_of_notMem_polar hv, nonnegSphereProj_of_notMem_polar hv]

/-- The complement `{v | v ∉ (nonnegOrthant (Fin n)).polar}` of the polar cone is open. -/
theorem isOpen_compl_polar_nonnegOrthant (n : ℕ) :
    IsOpen {v : EuclideanSpace ℝ (Fin n) | v ∉ (nonnegOrthant (Fin n)).polar} :=
  ((nonnegOrthant (Fin n)).polar).isClosed.isOpen_compl

/-- `nonnegSphereProj` is continuous on the open set
`{v | v ∉ (nonnegOrthant (Fin n)).polar}`. -/
theorem continuousOn_nonnegSphereProj (n : ℕ) :
    ContinuousOn (nonnegSphereProj (n := n))
      {v : EuclideanSpace ℝ (Fin n) | v ∉ (nonnegOrthant (Fin n)).polar} := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {v | v ∉ (nonnegOrthant (Fin n)).polar}
  have hproj_cont : Continuous ((nonnegOrthant (Fin n)).proj) :=
    (nonnegOrthant (Fin n)).continuous_proj
  have hnorm_ne : ∀ v ∈ S, ‖(nonnegOrthant (Fin n)).proj v‖ ≠ 0 := by
    intro v hv
    rw [norm_ne_zero_iff]
    exact fun h0 ↦ hv ((nonnegOrthant (Fin n)).proj_eq_zero_iff.mp h0)
  have hsmul_cont : ContinuousOn
      (fun v ↦ ‖(nonnegOrthant (Fin n)).proj v‖⁻¹ • (nonnegOrthant (Fin n)).proj v) S :=
    ((hproj_cont.norm.continuousOn).inv₀ hnorm_ne).smul hproj_cont.continuousOn
  exact hsmul_cont.congr fun v _ ↦ nonnegSphereProj_eq_inv_norm_smul_proj v

/-- `nonnegSphereProj` is continuous at every `v ∉ (nonnegOrthant (Fin n)).polar`. -/
theorem continuousAt_nonnegSphereProj_of_notMem_polar {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∉ (nonnegOrthant (Fin n)).polar) : ContinuousAt nonnegSphereProj v :=
  (continuousOn_nonnegSphereProj n).continuousAt
    ((isOpen_compl_polar_nonnegOrthant n).mem_nhds hv)

/-- **Tangent-orthogonality closure (outside polar cone)**: for `x ∈ nonnegOrthant (Fin n)`,
`x ≠ 0`, `inner ℝ x g = 0`, and any `β : ℝ`, `x + β • g ∉ (nonnegOrthant (Fin n)).polar`. -/
theorem add_smul_notMem_polar_of_inner_eq_zero {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant (Fin n)) (hx0 : x ≠ 0) (hxg : inner ℝ x g = 0) (β : ℝ) :
    x + β • g ∉ (nonnegOrthant (Fin n)).polar := by
  have hgx : inner ℝ g x = 0 := by rw [real_inner_comm]; exact hxg
  refine notMem_polar_of_inner_pos hx ?_
  rw [inner_add_left, real_inner_smul_left, hgx, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx0)

/-- For `x ∈ nonnegOrthant (Fin n)`, `inner ℝ x g = 0`, and any `β : ℝ`, the cone projection
satisfies `‖x‖ ≤ ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖`. -/
theorem norm_le_norm_proj_add_smul {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant (Fin n)) (hxg : inner ℝ x g = 0) (β : ℝ) :
    ‖x‖ ≤ ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · set v : EuclideanSpace ℝ (Fin n) := x + β • g
    set p : EuclideanSpace ℝ (Fin n) := (nonnegOrthant (Fin n)).proj v
    have hpol : inner ℝ x (v - p) ≤ 0 :=
      (mem_polar_iff.mp ((nonnegOrthant (Fin n)).sub_proj_mem_polar v)) x hx
    have hxv : inner ℝ x v = ‖x‖ ^ 2 := by
      simp [v, inner_add_right, real_inner_smul_right, hxg]
    have hxp : ‖x‖ ^ 2 ≤ inner ℝ x p := by
      rw [inner_sub_right] at hpol
      linarith
    have hcs : ‖x‖ * ‖x‖ ≤ ‖p‖ * ‖x‖ := by
      have h1 : inner ℝ x p ≤ ‖x‖ * ‖p‖ := real_inner_le_norm x p
      nlinarith [norm_nonneg x, norm_nonneg p]
    exact le_of_mul_le_mul_right hcs (norm_pos_iff.mpr hx0)

/-- For `x ∈ nonnegUnitSphere n`, `inner ℝ x g = 0`, and any `β : ℝ`,
`1 ≤ ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖`. -/
theorem one_le_norm_proj_add_smul {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n) (hxg : inner ℝ x g = 0) (β : ℝ) :
    1 ≤ ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖ := by
  have hxK := mem_nonnegOrthant_of_mem_nonnegUnitSphere hx
  have hxnorm : ‖x‖ = 1 := (mem_nonnegUnitSphere_iff.mp hx).2
  simpa [hxnorm] using norm_le_norm_proj_add_smul hxK hxg β

/-- For `x ∈ nonnegOrthant (Fin n)`, `x ≠ 0`, `inner ℝ x g = 0`, and any `β : ℝ`,
`nonnegSphereProj (x + β • g) ∈ nonnegUnitSphere n`. -/
theorem nonnegSphereProj_add_smul_mem_nonnegUnitSphere {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant (Fin n)) (hx0 : x ≠ 0) (hxg : inner ℝ x g = 0) (β : ℝ) :
    nonnegSphereProj (x + β • g) ∈ nonnegUnitSphere n :=
  nonnegSphereProj_mem_nonnegUnitSphere_of_notMem_polar
    (add_smul_notMem_polar_of_inner_eq_zero hx hx0 hxg β)

/-- For `x ∈ nonnegOrthant (Fin n)`, `x ≠ 0`, `inner ℝ x g = 0`, and any `β : ℝ`,
`(nonnegOrthant (Fin n)).sphereProj (x + β • g) = {nonnegSphereProj (x + β • g)}`. -/
theorem sphereProj_add_smul_eq_singleton {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant (Fin n)) (hx0 : x ≠ 0) (hxg : inner ℝ x g = 0) (β : ℝ) :
    (nonnegOrthant (Fin n)).sphereProj (x + β • g) = {nonnegSphereProj (x + β • g)} :=
  sphereProj_eq_singleton_nonnegSphereProj_of_notMem_polar
    (add_smul_notMem_polar_of_inner_eq_zero hx hx0 hxg β)

end NonnegSphereProj

/-! ### Projected gradient step $d_\beta(x)$ and ascent estimates -/

section ProjectedGradientStep

/-- The projected gradient step `d_β(x) = nonnegSphereProj (x + β • g) - x`. -/
noncomputable def nonnegProjGradStep {n : ℕ} (x g : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  nonnegSphereProj (x + β • g) - x

/-- Definitional equality for `nonnegProjGradStep`. -/
lemma nonnegProjGradStep_def {n : ℕ} (x g : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    nonnegProjGradStep x g β = nonnegSphereProj (x + β • g) - x := rfl

/-- Joint continuity of `(x, g, β) ↦ nonnegProjGradStep x g β` whenever
`x + β • g ∉ (nonnegOrthant (Fin n)).polar`. -/
theorem continuousAt_nonnegProjGradStep {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hv : x + β • g ∉ (nonnegOrthant (Fin n)).polar) :
    ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        nonnegProjGradStep p.1 p.2.1 p.2.2) (x, g, β) := by
  have hlin : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      p.1 + p.2.2 • p.2.1) :=
    continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)
  have hsp : ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        nonnegSphereProj (p.1 + p.2.2 • p.2.1)) (x, g, β) :=
    ContinuousAt.comp (g := nonnegSphereProj) (continuousAt_nonnegSphereProj_of_notMem_polar hv)
      (hlin.continuousAt (x := (x, g, β)))
  have hsub : ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        nonnegSphereProj (p.1 + p.2.2 • p.2.1) - p.1) (x, g, β) :=
    hsp.sub (continuous_fst.continuousAt (x := (x, g, β)))
  simpa [nonnegProjGradStep_def] using hsub

/-- Single-step ascent bound on `nonnegUnitSphere n`: for `x ∈ nonnegUnitSphere n`, `0 < β`, and
`inner ℝ x g = 0`, `1 / β * ‖nonnegProjGradStep x g β‖ ^ 2 ≤ inner ℝ g (nonnegProjGradStep x g β)`.
-/
theorem inv_mul_norm_sq_nonnegProjGradStep_le_inner {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    {β : ℝ} (hx : x ∈ nonnegUnitSphere n) (hβ : 0 < β) (hxg : inner ℝ x g = 0) :
    1 / β * ‖nonnegProjGradStep x g β‖ ^ 2 ≤ inner ℝ g (nonnegProjGradStep x g β) := by
  have hxK := mem_nonnegOrthant_of_mem_nonnegUnitSphere hx
  have hxnorm : ‖x‖ = 1 := (mem_nonnegUnitSphere_iff.mp hx).2
  have hx0 : x ≠ 0 := ne_zero_of_mem_nonnegUnitSphere hx
  have hgx : inner ℝ g x = 0 := by rw [real_inner_comm]; exact hxg
  set v : EuclideanSpace ℝ (Fin n) := x + β • g
  have hv : v ∉ (nonnegOrthant (Fin n)).polar :=
    add_smul_notMem_polar_of_inner_eq_zero hxK hx0 hxg β
  set vPlus : EuclideanSpace ℝ (Fin n) := (nonnegOrthant (Fin n)).proj v
  set r : ℝ := ‖vPlus‖
  set p : EuclideanSpace ℝ (Fin n) := nonnegSphereProj v
  have hr_ge : 1 ≤ r := one_le_norm_proj_add_smul hx hxg β
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hp_eq : p = r⁻¹ • vPlus := nonnegSphereProj_of_notMem_polar hv
  have hp_norm : ‖p‖ = 1 :=
    (mem_nonnegUnitSphere_iff.mp (nonnegSphereProj_mem_nonnegUnitSphere_of_notMem_polar hv)).2
  have hv_orth : inner ℝ (v - vPlus) vPlus = 0 := (nonnegOrthant (Fin n)).inner_sub_proj_self v
  have hv_pol : v - vPlus ∈ (nonnegOrthant (Fin n)).polar :=
    (nonnegOrthant (Fin n)).sub_proj_mem_polar v
  have hvp : inner ℝ v p = r := by
    calc inner ℝ v p
        = r⁻¹ * inner ℝ (vPlus + (v - vPlus)) vPlus := by
            rw [hp_eq, real_inner_smul_right, add_sub_cancel]
      _ = r⁻¹ * (r ^ 2 + 0) := by
            rw [inner_add_left, real_inner_self_eq_norm_sq, hv_orth]
      _ = r := by rw [add_zero]; field_simp [hr_pos.ne']
  have hβg : β * inner ℝ g (nonnegProjGradStep x g β) = r - inner ℝ p x := by
    calc β * inner ℝ g (nonnegProjGradStep x g β)
        = inner ℝ (β • g) (p - x) := by
            rw [nonnegProjGradStep_def, real_inner_smul_left]
      _ = inner ℝ (v - x) (p - x) := by
            rw [show v - x = β • g by simp [v]]
      _ = inner ℝ (v - x) p - inner ℝ (v - x) x := inner_sub_right _ _ _
      _ = (inner ℝ v p - inner ℝ x p) - inner ℝ (β • g) x := by
            rw [inner_sub_left, show v - x = β • g by simp [v]]
      _ = r - inner ℝ p x := by
            rw [hvp, real_inner_smul_left, hgx, mul_zero, sub_zero, real_inner_comm x p]
  have hd_sq : ‖nonnegProjGradStep x g β‖ ^ 2 = 2 - 2 * inner ℝ p x := by
    rw [nonnegProjGradStep_def, norm_sub_sq_real, hp_norm, hxnorm]
    ring
  have hinv_le : r⁻¹ ≤ inner ℝ p x := by
    have hpol_x : inner ℝ x (v - vPlus) ≤ 0 := (mem_polar_iff.mp hv_pol) x hxK
    have hxv : inner ℝ x v = 1 := by
      simp [v, inner_add_right, real_inner_smul_right, hxg, hxnorm]
    have hxvPlus : 1 ≤ inner ℝ vPlus x := by
      rw [inner_sub_right] at hpol_x
      rw [real_inner_comm]
      linarith
    calc r⁻¹ = r⁻¹ * 1 := (mul_one _).symm
      _ ≤ r⁻¹ * inner ℝ vPlus x := mul_le_mul_of_nonneg_left hxvPlus (inv_nonneg.mpr hr_pos.le)
      _ = inner ℝ p x := by rw [hp_eq, real_inner_smul_left]
  have hdiff_nonneg : 0 ≤ r + r⁻¹ - 2 := by
    have hr_sq : 0 ≤ (r - 1) ^ 2 := sq_nonneg (r - 1)
    have hmul : 0 ≤ r * (r + r⁻¹ - 2) := by
      calc r * (r + r⁻¹ - 2) = (r - 1) ^ 2 := by
            rw [mul_sub, mul_add, mul_inv_cancel₀ hr_pos.ne']
            ring
        _ ≥ 0 := hr_sq
    exact nonneg_of_mul_nonneg_right hmul hr_pos
  have hβ_le : ‖nonnegProjGradStep x g β‖ ^ 2 ≤ β * inner ℝ g (nonnegProjGradStep x g β) := by
    linarith
  rw [one_div, inv_mul_le_iff₀ hβ]
  exact hβ_le

/-- Ascent-direction quadratic bound on `nonnegUnitSphere n`: for `x ∈ nonnegUnitSphere n`,
`0 < β`, `β ≤ β_max`, and `inner ℝ x g = 0`,
`1 / β_max * ‖nonnegProjGradStep x g β‖ ^ 2 ≤ 1 / β * ‖nonnegProjGradStep x g β‖ ^ 2` and
`1 / β * ‖nonnegProjGradStep x g β‖ ^ 2 ≤ inner ℝ g (nonnegProjGradStep x g β)`. -/
theorem inner_nonnegProjGradStep_ge {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)} {β β_max : ℝ}
    (hx : x ∈ nonnegUnitSphere n) (hβ : 0 < β) (hβ_max : β ≤ β_max)
    (hxg : inner ℝ x g = 0) :
    1 / β_max * ‖nonnegProjGradStep x g β‖ ^ 2 ≤ 1 / β * ‖nonnegProjGradStep x g β‖ ^ 2 ∧
      1 / β * ‖nonnegProjGradStep x g β‖ ^ 2 ≤ inner ℝ g (nonnegProjGradStep x g β) :=
  ⟨mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hβ hβ_max) (sq_nonneg _),
    inv_mul_norm_sq_nonnegProjGradStep_le_inner hx hβ hxg⟩

/-- Interior-ray quantitative ascent bound for `x ∈ nonnegOrthant (Fin n)` with `x ≠ 0`,
`β : ℝ`, and `inner ℝ x g = 0` (holding in particular on `{x ≥ 0 | x ≠ 0 ∧ ‖x‖ ≤ 1}`):
`‖(nonnegOrthant (Fin n)).proj (x + β • g) - x‖ ^ 2 ≤`
`β * ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖ * inner ℝ g (nonnegProjGradStep x g β)`. -/
theorem norm_proj_sub_sq_le_mul_inner_nonnegProjGradStep {n : ℕ}
    {x g : EuclideanSpace ℝ (Fin n)} (β : ℝ) (hx : x ∈ nonnegOrthant (Fin n)) (hx0 : x ≠ 0)
    (hxg : inner ℝ x g = 0) :
    ‖(nonnegOrthant (Fin n)).proj (x + β • g) - x‖ ^ 2 ≤
      β * ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖ * inner ℝ g (nonnegProjGradStep x g β) := by
  have hgx : inner ℝ g x = 0 := by rw [real_inner_comm]; exact hxg
  set v : EuclideanSpace ℝ (Fin n) := x + β • g
  have hv : v ∉ (nonnegOrthant (Fin n)).polar :=
    add_smul_notMem_polar_of_inner_eq_zero hx hx0 hxg β
  set vPlus : EuclideanSpace ℝ (Fin n) := (nonnegOrthant (Fin n)).proj v
  set r : ℝ := ‖vPlus‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦
    hv ((nonnegOrthant (Fin n)).proj_eq_zero_iff.mp h)
  have hp_eq : nonnegSphereProj v = r⁻¹ • vPlus := nonnegSphereProj_of_notMem_polar hv
  have hvi : inner ℝ (v - vPlus) (x - vPlus) ≤ 0 :=
    (nonnegOrthant (Fin n)).inner_sub_proj_le_zero hx
  have hsub_le : ‖vPlus - x‖ ^ 2 ≤ β * inner ℝ g (vPlus - x) := by
    have hexp : inner ℝ (v - vPlus) (x - vPlus) =
        ‖vPlus - x‖ ^ 2 - β * inner ℝ g (vPlus - x) := by
      calc inner ℝ (v - vPlus) (x - vPlus)
          = inner ℝ ((vPlus - x) - β • g) (vPlus - x) := by
              rw [show v - vPlus = -((vPlus - x) - β • g) by simp [v]; abel,
                show x - vPlus = -(vPlus - x) by abel, inner_neg_left, inner_neg_right, neg_neg]
        _ = ‖vPlus - x‖ ^ 2 - β * inner ℝ g (vPlus - x) := by
              rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    linarith
  have hinner_eq : inner ℝ g (vPlus - x) = r * inner ℝ g (nonnegProjGradStep x g β) := by
    rw [nonnegProjGradStep_def, show (x + β • g) = v from rfl, hp_eq, inner_sub_right,
      inner_sub_right, real_inner_smul_right, hgx, sub_zero, sub_zero, ← mul_assoc,
      mul_inv_cancel₀ hr_pos.ne', one_mul]
  rw [hinner_eq, ← mul_assoc] at hsub_le
  exact hsub_le

/-- Interior-ray nonnegativity of the directional derivative along `nonnegProjGradStep`: for
`x ∈ nonnegOrthant (Fin n)` with `x ≠ 0`, `0 < β`, and `inner ℝ x g = 0`,
`0 ≤ inner ℝ g (nonnegProjGradStep x g β)`. -/
theorem inner_nonnegProjGradStep_nonneg {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hx : x ∈ nonnegOrthant (Fin n)) (hx0 : x ≠ 0) (hβ : 0 < β) (hxg : inner ℝ x g = 0) :
    0 ≤ inner ℝ g (nonnegProjGradStep x g β) := by
  have hbd := norm_proj_sub_sq_le_mul_inner_nonnegProjGradStep β hx hx0 hxg
  have hv : x + β • g ∉ (nonnegOrthant (Fin n)).polar :=
    add_smul_notMem_polar_of_inner_eq_zero hx hx0 hxg β
  have hr_pos : 0 < ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖ := norm_pos_iff.mpr fun h ↦
    hv ((nonnegOrthant (Fin n)).proj_eq_zero_iff.mp h)
  have hmul_pos : 0 < β * ‖(nonnegOrthant (Fin n)).proj (x + β • g)‖ := mul_pos hβ hr_pos
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hbd) hmul_pos

/-- Fixed-point equivalence between cone projection and NCP stationarity: for
`x ∈ nonnegOrthant (Fin n)`, `0 < β`, and `inner ℝ x g = 0`,
`(nonnegOrthant (Fin n)).proj (x + β • g) = x ↔`
`Complementarity.IsNCPSolution (fun _ ↦ -(g.ofLp)) x.ofLp`. -/
theorem proj_add_smul_eq_self_iff_isNCPSolution {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hx : x ∈ nonnegOrthant (Fin n)) (hβ : 0 < β) (hxg : inner ℝ x g = 0) :
    (nonnegOrthant (Fin n)).proj (x + β • g) = x ↔
      Complementarity.IsNCPSolution (fun _ ↦ -(g.ofLp)) x.ofLp := by
  have hgx : inner ℝ g x = 0 := by rw [real_inner_comm]; exact hxg
  rw [eq_comm, (nonnegOrthant (Fin n)).eq_proj_iff,
    Complementarity.isNCPSolution_iff_dotProduct_eq_zero]
  have hx_nonneg : ∀ i : Fin n, 0 ≤ x.ofLp i := mem_nonnegOrthant_iff.mp hx
  have hsub : x + β • g - x = β • g := by abel
  have hdot : x.ofLp ⬝ᵥ -(g.ofLp) = 0 := by
    rw [dotProduct_neg, dotProduct_comm, ← star_trivial x.ofLp,
      ← EuclideanSpace.inner_eq_star_dotProduct, hxg, neg_zero]
  have hβg_orth : inner ℝ (x + β • g - x) x = 0 := by
    rw [hsub, real_inner_smul_left, hgx, mul_zero]
  have hpol_iff : x + β • g - x ∈ (nonnegOrthant (Fin n)).polar ↔ ∀ i : Fin n, 0 ≤ -(g.ofLp i) := by
    rw [hsub, mem_polar_nonnegOrthant_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, neg_nonneg]
    exact ⟨fun h ↦ by by_contra hlt; push Not at hlt; linarith [mul_pos hβ hlt],
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hβ.le h⟩
  constructor
  · rintro ⟨_, _, hpol⟩
    exact ⟨hx_nonneg, hpol_iff.mp hpol, hdot⟩
  · rintro ⟨_, hg_nonneg, _⟩
    exact ⟨hx, hβg_orth, hpol_iff.mpr hg_nonneg⟩

/-- For `x ∈ nonnegOrthant (Fin n)` with `x ≠ 0`, `β : ℝ`, and `inner ℝ x g = 0`, the directional
derivative `inner ℝ g (nonnegProjGradStep x g β)` vanishes if and only if
`(nonnegOrthant (Fin n)).proj (x + β • g) = x`. -/
theorem inner_nonnegProjGradStep_eq_zero_iff_proj_eq_self {n : ℕ}
    {x g : EuclideanSpace ℝ (Fin n)} (β : ℝ) (hx : x ∈ nonnegOrthant (Fin n)) (hx0 : x ≠ 0)
    (hxg : inner ℝ x g = 0) :
    inner ℝ g (nonnegProjGradStep x g β) = 0 ↔ (nonnegOrthant (Fin n)).proj (x + β • g) = x := by
  have hgx : inner ℝ g x = 0 := by rw [real_inner_comm]; exact hxg
  constructor
  · intro h0
    have hbd := norm_proj_sub_sq_le_mul_inner_nonnegProjGradStep β hx hx0 hxg
    rw [h0, mul_zero] at hbd
    have hsq0 : ‖(nonnegOrthant (Fin n)).proj (x + β • g) - x‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hbd (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hsq0)
  · intro hproj
    have hv : x + β • g ∉ (nonnegOrthant (Fin n)).polar :=
      add_smul_notMem_polar_of_inner_eq_zero hx hx0 hxg β
    rw [nonnegProjGradStep_def, nonnegSphereProj_of_notMem_polar hv, hproj, inner_sub_right,
      real_inner_smul_right, hgx, mul_zero, sub_self]

/-- **Interior-ray NCP characterization**: for `x ∈ nonnegOrthant (Fin n)` with `x ≠ 0`, `0 < β`,
and `inner ℝ x g = 0`, `inner ℝ g (nonnegProjGradStep x g β) = 0` if and only if
`Complementarity.IsNCPSolution (fun _ ↦ -(g.ofLp)) x.ofLp`. -/
theorem inner_nonnegProjGradStep_eq_zero_iff_isNCPSolution {n : ℕ}
    {x g : EuclideanSpace ℝ (Fin n)} {β : ℝ} (hx : x ∈ nonnegOrthant (Fin n)) (hx0 : x ≠ 0)
    (hβ : 0 < β) (hxg : inner ℝ x g = 0) :
    inner ℝ g (nonnegProjGradStep x g β) = 0 ↔
      Complementarity.IsNCPSolution (fun _ ↦ -(g.ofLp)) x.ofLp :=
  (inner_nonnegProjGradStep_eq_zero_iff_proj_eq_self β hx hx0 hxg).trans
    (proj_add_smul_eq_self_iff_isNCPSolution hx hβ hxg)

/-- On `nonnegUnitSphere n`, `nonnegProjGradStep x g β = 0` if and only if
`Complementarity.IsNCPSolution (fun _ ↦ -(g.ofLp)) x.ofLp`. -/
theorem nonnegProjGradStep_eq_zero_iff_isNCPSolution {n : ℕ}
    {x g : EuclideanSpace ℝ (Fin n)} {β : ℝ} (hx : x ∈ nonnegUnitSphere n) (hβ : 0 < β)
    (hxg : inner ℝ x g = 0) :
    nonnegProjGradStep x g β = 0 ↔
      Complementarity.IsNCPSolution (fun _ ↦ -(g.ofLp)) x.ofLp := by
  have hxK := mem_nonnegOrthant_of_mem_nonnegUnitSphere hx
  have hx0 : x ≠ 0 := ne_zero_of_mem_nonnegUnitSphere hx
  rw [← inner_nonnegProjGradStep_eq_zero_iff_isNCPSolution hxK hx0 hβ hxg]
  constructor
  · intro hstep
    rw [hstep, inner_zero_right]
  · intro hinner
    have hbd := inv_mul_norm_sq_nonnegProjGradStep_le_inner hx hβ hxg
    rw [hinner] at hbd
    have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
    have hsq_le : ‖nonnegProjGradStep x g β‖ ^ 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      linarith [mul_pos hinv_pos hpos]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-- On `nonnegUnitSphere n`, `inner ℝ g (nonnegProjGradStep x g β) = 0` if and only if
`nonnegProjGradStep x g β = 0`. -/
theorem inner_nonnegProjGradStep_eq_zero_iff_nonnegProjGradStep_eq_zero {n : ℕ}
    {x g : EuclideanSpace ℝ (Fin n)} {β : ℝ} (hx : x ∈ nonnegUnitSphere n) (hβ : 0 < β)
    (hxg : inner ℝ x g = 0) :
    inner ℝ g (nonnegProjGradStep x g β) = 0 ↔ nonnegProjGradStep x g β = 0 := by
  have hxK := mem_nonnegOrthant_of_mem_nonnegUnitSphere hx
  have hx0 : x ≠ 0 := ne_zero_of_mem_nonnegUnitSphere hx
  exact (inner_nonnegProjGradStep_eq_zero_iff_isNCPSolution hxK hx0 hβ hxg).trans
    (nonnegProjGradStep_eq_zero_iff_isNCPSolution hx hβ hxg).symm

/-- Explicit `Fin 2` witness showing that the quadratic ascent inequality
`(1 / β) * ‖nonnegProjGradStep x g β‖ ^ 2 ≤ inner ℝ g (nonnegProjGradStep x g β)` fails when
`‖x‖ < 1`: `x = !₂[1 / 2, 0]`, `g = 0`, `β = 1` satisfies `x ∈ nonnegOrthant (Fin 2)`, `x ≠ 0`,
`‖x‖ < 1`, `0 < β`, `inner ℝ x g = 0`, yet `nonnegProjGradStep x g β ≠ 0` and
`inner ℝ g (nonnegProjGradStep x g β) < (1 / β) * ‖nonnegProjGradStep x g β‖ ^ 2`. -/
theorem exists_norm_lt_one_lemma1_failure :
    ∃ (x g : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
      x ∈ nonnegOrthant (Fin 2) ∧ x ≠ 0 ∧ ‖x‖ < 1 ∧ 0 < β ∧ inner ℝ x g = 0 ∧
        nonnegProjGradStep x g β ≠ 0 ∧
        inner ℝ g (nonnegProjGradStep x g β) < (1 / β) * ‖nonnegProjGradStep x g β‖ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  let g : EuclideanSpace ℝ (Fin 2) := 0
  let β : ℝ := 1
  have hxK : x ∈ nonnegOrthant (Fin 2) :=
    mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [x] at h0
  have hxnorm : ‖x‖ = 1 / 2 := by
    have hsq : ‖x‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [x]
    nlinarith [norm_nonneg x]
  have hxnorm_lt : ‖x‖ < 1 := by linarith
  have hxg : inner ℝ x g = 0 := by simp [g]
  have hproj : (nonnegOrthant (Fin 2)).proj (x + β • g) = x := by
    rw [show x + β • g = x by simp [g], proj_of_mem hxK]
  have hv_not_pol : x + β • g ∉ (nonnegOrthant (Fin 2)).polar :=
    add_smul_notMem_polar_of_inner_eq_zero hxK hx0 hxg β
  have hstep : nonnegProjGradStep x g β = !₂[1 / 2, 0] := by
    rw [nonnegProjGradStep_def, nonnegSphereProj_of_notMem_polar hv_not_pol, hproj, hxnorm]
    ext i
    fin_cases i <;> norm_num [x]
  have hstep_ne : nonnegProjGradStep x g β ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    rw [hstep] at h0
    norm_num at h0
  have hstep_sq : ‖nonnegProjGradStep x g β‖ ^ 2 = 1 / 4 := by
    rw [hstep, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hlt : inner ℝ g (nonnegProjGradStep x g β) < (1 / β) * ‖nonnegProjGradStep x g β‖ ^ 2 := by
    rw [hstep_sq]
    simp [g, β]
  exact ⟨x, g, β, hxK, hx0, hxnorm_lt, one_pos, hxg, hstep_ne, hlt⟩

end ProjectedGradientStep

end Papers.arxiv_1601_01738
