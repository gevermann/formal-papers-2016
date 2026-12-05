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

public import Papers.arxiv_1601_01738.SpectralProjectedGradient

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Curvilinear Spectral Projected Gradient Method (`SPG2`) for TEiCP

Formalization of Section 3 (`lines 315–331`, Algorithm 2 `SPG2`) of Yu–Song–Xu–Yu
(`arXiv:1601.01738v1`), together with a non-vacuity witness jointly inhabiting the Rayleigh and
logarithmic-merit global convergence theorems for both `SPG1` and `SPG2`:

1. **Curvilinear projection trial (`spg2Trial`) and Armijo condition `(10)` (`spg2ArmijoCond`)**:
   - Curvilinear iterate `P_Ω(x + α g(x))` automatically remains on
     `Ω = nonnegUnitSphere n` without extra radial normalization
     (`spg2Trial_mem_nonnegUnitSphere`).
   - Quantitative step-norm bound `‖spg2Trial g x α - x‖ ≤ |α| * ‖g x‖` (`norm_spg2Trial_sub_le`)
     and positive-coordinate ascent lower bound
     `α * (g x).ofLp i ^ 2 / (1 + α * ‖g x‖) ≤ inner ℝ (g x) (spg2Trial g x α - x)`
     (`inner_spg2Trial_sub_ge_of_coord`).
   - Finite termination `exists_spg2_armijo` of curvilinear Armijo backtracking `(10)` (`α ← β_k`,
     `α ← 0.5 α`) for every `ρ : ℝ` whenever `0 < β` and `d_β(x) ≠ 0`.
2. **Global convergence of `SPG2`**:
   - Monotone objective ascent (`spg2Seq_monotone`) and safeguarded Barzilai–Borwein steps
     `spg2Seq_beta_mem_Icc`.
   - General `C¹` global convergence `spg2_global_convergence` on `nonnegUnitSphere n`, and its
     direct specializations `rayleigh_spg2_global_convergence` and
     `logMerit_spg2_global_convergence` to `(3)` and `(6)`.
3. **Joint non-vacuity witness (`exists_spg_rayleigh_witness_fin2`)**:
   - Explicit non-diagonal symmetric strictly copositive order-4 tensor on `Fin 2` with
     `B = cpzIdentityTensor 4 2` and non-stationary starting iterate `x₀ = !₂[1, 0]` jointly
     satisfying all hypotheses of `SPG1` and `SPG2` convergence on both `rayleigh` and `logMerit`.

## Main declarations

- `spg2Trial`, `spg2Trial_mem_nonnegUnitSphere`,
  `spg2ArmijoCond`, `norm_proj_add_smul_sub_le`,
  `norm_spg2Trial_sub_le`, `not_isNCPSolution_exists_coord`,
  `inner_proj_add_smul_sub_coord_nonneg`,
  `inner_spg2Trial_sub_ge_of_coord`, `exists_spg2_armijo`.
- `spg2ArmijoIndex`, `spg2StepSize`, `spg2Step`,
  `spg2Seq`, `spg2Seq_mem_nonnegUnitSphere`,
  `spg2Seq_beta_mem_Icc`, `spg2Step_sufficient_ascent`,
  `spg2Seq_monotone`, `spg2_global_convergence`,
  `rayleigh_spg2_global_convergence`, `logMerit_spg2_global_convergence`.
- `exists_spg_rayleigh_witness_fin2`.

## Source correspondence

* `ProjectedGradientmethods.tex` (Section 3, lines 315–331):
  - Algorithm 2 (`SPG2`, lines 318–331) and Eq. `(10)` ->
    `spg2Trial`, `spg2ArmijoCond`, `exists_spg2_armijo`, `spg2ArmijoIndex`, `spg2StepSize`,
    `spg2Step`, `spg2Seq`.
  - Curvilinear convergence analogue (`line 315`) -> `spg2_global_convergence`,
    `rayleigh_spg2_global_convergence`, `logMerit_spg2_global_convergence`.

## Formalization Notes

* See `SpectralProjectedGradient.lean` (`lines 319, 327–329, 347`) regarding positive safeguarded
  bounds `0 < β_min ≤ β_max` and `g(x₀) ≠ 0` for `β₀ = 1 / ‖g(x₀)‖`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

open CubicTensor

namespace Papers.arxiv_1601_01738

/-! ### Section 1: Curvilinear Trial, Norm Bounds, and Armijo `(10)` Termination -/

section SPG2

/-- Curvilinear trial point `P_Ω(x + α g(x))` for curvilinear spectral projected gradient. -/
noncomputable def spg2Trial {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  nonnegSphereProj (x + α • g x)

theorem spg2Trial_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    spg2Trial g x α = nonnegSphereProj (x + α • g x) := rfl

/-- When `x ∈ nonnegUnitSphere n` and `inner ℝ x (g x) = 0`, every curvilinear trial
`spg2Trial g x α` lies on `nonnegUnitSphere n`. -/
theorem spg2Trial_mem_nonnegUnitSphere {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hxg : inner ℝ x (g x) = 0) (α : ℝ) :
    spg2Trial g x α ∈ nonnegUnitSphere n := by
  rw [spg2Trial_def]
  exact nonnegSphereProj_add_smul_mem_nonnegUnitSphere
    (mem_nonnegOrthant_of_mem_nonnegUnitSphere hx)
    (ne_zero_of_mem_nonnegUnitSphere hx) hxg α

/-- Curvilinear Armijo line-search condition for `SPG2`:
`f(x_+) ≥ f(x) + ρ * α * inner ℝ (g x) (x_+ - x)`. -/
def spg2ArmijoCond {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  let xPlus := spg2Trial g x α
  f x + ρ * α * inner ℝ (g x) (xPlus - x) ≤ f xPlus

theorem spg2ArmijoCond_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    spg2ArmijoCond f g ρ x α =
      (f x + ρ * α * inner ℝ (g x) (spg2Trial g x α - x) ≤ f (spg2Trial g x α)) := rfl

/-- Non-expansiveness step bound for the nonnegative orthant projection:
for `x ∈ ProperCone.nonnegOrthant (Fin n)`,
`‖(ProperCone.nonnegOrthant (Fin n)).proj (x + α • g) - x‖ ≤ |α| * ‖g‖`. -/
theorem norm_proj_add_smul_sub_le {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProperCone.nonnegOrthant (Fin n)) (α : ℝ) :
    ‖(ProperCone.nonnegOrthant (Fin n)).proj (x + α • g) - x‖ ≤ |α| * ‖g‖ := by
  calc ‖(ProperCone.nonnegOrthant (Fin n)).proj (x + α • g) - x‖
      = dist ((ProperCone.nonnegOrthant (Fin n)).proj (x + α • g))
          ((ProperCone.nonnegOrthant (Fin n)).proj x) := by
          rw [ProperCone.proj_of_mem hx, dist_eq_norm]
    _ ≤ dist (x + α • g) x := by
          simpa using
            ((ProperCone.nonnegOrthant (Fin n)).lipschitzWith_one_proj.dist_le_mul (x + α • g) x)
    _ = |α| * ‖g‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- Quantitative step-norm bound for the curvilinear trial point `spg2Trial g x α`:
`‖spg2Trial g x α - x‖ ≤ |α| * ‖g x‖`. -/
theorem norm_spg2Trial_sub_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hxg : inner ℝ x (g x) = 0) (α : ℝ) :
    ‖spg2Trial g x α - x‖ ≤ |α| * ‖g x‖ := by
  have hxK := mem_nonnegOrthant_of_mem_nonnegUnitSphere hx
  have hx0 := ne_zero_of_mem_nonnegUnitSphere hx
  have hx_norm : ‖x‖ = 1 := (mem_nonnegUnitSphere_iff.mp hx).2
  set v : EuclideanSpace ℝ (Fin n) := x + α • g x
  set p : EuclideanSpace ℝ (Fin n) := (ProperCone.nonnegOrthant (Fin n)).proj v
  set r : ℝ := ‖p‖
  set z : EuclideanSpace ℝ (Fin n) := spg2Trial g x α
  have hv : v ∉ (ProperCone.nonnegOrthant (Fin n)).polar :=
    add_smul_notMem_polar_of_inner_eq_zero hxK hx0 hxg α
  have hz_eq : z = r⁻¹ • p := by
    rw [show z = nonnegSphereProj v from rfl]
    exact nonnegSphereProj_of_notMem_polar hv
  have hr_ge : 1 ≤ r := one_le_norm_proj_add_smul hx hxg α
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hp_eq : p = r • z := by rw [hz_eq, smul_inv_smul₀ hr_pos.ne']
  have hz_mem : z ∈ nonnegUnitSphere n := spg2Trial_mem_nonnegUnitSphere hx g hxg α
  have hz_norm : ‖z‖ = 1 := (mem_nonnegUnitSphere_iff.mp hz_mem).2
  have hp_sq : ‖p - x‖ ^ 2 = r ^ 2 - 2 * r * inner ℝ z x + 1 := by
    rw [hp_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le, hz_norm, hx_norm,
      mul_one, real_inner_smul_left]
    ring
  have hz_sq : ‖z - x‖ ^ 2 = 2 - 2 * inner ℝ z x := by
    rw [norm_sub_sq_real, hz_norm, hx_norm]
    ring
  have hinner_le : inner ℝ z x ≤ 1 := by
    calc inner ℝ z x ≤ ‖z‖ * ‖x‖ := real_inner_le_norm z x
      _ = 1 := by rw [hz_norm, hx_norm, mul_one]
  have hdiff : 0 ≤ (r - 1) * (r + 1 - 2 * inner ℝ z x) :=
    mul_nonneg (sub_nonneg.mpr hr_ge) (by linarith)
  have hsq_le : ‖z - x‖ ^ 2 ≤ ‖p - x‖ ^ 2 := by
    rw [hp_sq, hz_sq]
    linarith
  have hnorm_le : ‖z - x‖ ≤ ‖p - x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  exact hnorm_le.trans (norm_proj_add_smul_sub_le hxK α)

/-- A nonnegative point `x` orthogonal to `g` fails `IsNCPSolution (fun _ ↦ -g.ofLp) x.ofLp`
if and only if (and in particular implies) `g` has a strictly positive coordinate. -/
theorem not_isNCPSolution_exists_coord {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProperCone.nonnegOrthant (Fin n)) (hxg : inner ℝ x g = 0)
    (hnot : ¬ Complementarity.IsNCPSolution (fun _ ↦ -g.ofLp) x.ofLp) :
    ∃ i : Fin n, 0 < g.ofLp i := by
  by_contra hall
  push Not at hall
  apply hnot
  rw [Complementarity.isNCPSolution_iff_dotProduct_eq_zero]
  refine ⟨ProperCone.mem_nonnegOrthant_iff.mp hx, fun i ↦ neg_nonneg.mpr (hall i), ?_⟩
  rw [dotProduct_neg, dotProduct_comm, ← star_trivial x.ofLp,
    ← EuclideanSpace.inner_eq_star_dotProduct, hxg, neg_zero]

/-- For `x ∈ ProperCone.nonnegOrthant (Fin n)`, `0 ≤ α`, and any coordinate `i` with
`0 ≤ g.ofLp i`, `α * g.ofLp i ^ 2 ≤ inner ℝ g ((nonnegOrthant (Fin n)).proj (x + α • g) - x)`. -/
theorem inner_proj_add_smul_sub_coord_nonneg {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ProperCone.nonnegOrthant (Fin n)) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin n} (hi : 0 ≤ g.ofLp i) :
    α * g.ofLp i ^ 2 ≤
      inner ℝ g ((ProperCone.nonnegOrthant (Fin n)).proj (x + α • g) - x) := by
  have hx_nn := ProperCone.mem_nonnegOrthant_iff.mp hx
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, WithLp.ofLp_sub, Pi.sub_apply,
    ProperCone.nonnegOrthant_proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (max (x.ofLp j + α * g.ofLp j) 0 - x.ofLp j) * g.ofLp j := by
    intro j _
    by_cases hj : 0 ≤ x.ofLp j + α * g.ofLp j
    · rw [max_eq_left hj, add_sub_cancel_left, mul_assoc, ← sq]
      exact mul_nonneg hα (sq_nonneg _)
    · rw [not_le] at hj
      rw [max_eq_right hj.le, zero_sub]
      have hαg_neg : α * g.ofLp j < 0 := by linarith [hx_nn j]
      have hg_nonpos : g.ofLp j ≤ 0 := by
        by_contra hpos
        push Not at hpos
        linarith [mul_nonneg hα hpos.le]
      nlinarith [hx_nn j]
  have hterm_i :
      (max (x.ofLp i + α * g.ofLp i) 0 - x.ofLp i) * g.ofLp i = α * g.ofLp i ^ 2 := by
    have hi_nn : 0 ≤ x.ofLp i + α * g.ofLp i := add_nonneg (hx_nn i) (mul_nonneg hα hi)
    rw [max_eq_left hi_nn, add_sub_cancel_left]
    ring
  rw [← hterm_i]
  exact Finset.single_le_sum hterm_nonneg (Finset.mem_univ i)

/-- Lower bound on the directional inner product along the curvilinear step `spg2Trial g x α - x`
from any nonnegative gradient coordinate `0 ≤ (g x).ofLp i`:
`α * (g x).ofLp i ^ 2 / (1 + α * ‖g x‖) ≤ inner ℝ (g x) (spg2Trial g x α - x)`. -/
theorem inner_spg2Trial_sub_ge_of_coord {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegUnitSphere n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hxg : inner ℝ x (g x) = 0) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin n} (hi : 0 ≤ (g x).ofLp i) :
    α * (g x).ofLp i ^ 2 / (1 + α * ‖g x‖) ≤ inner ℝ (g x) (spg2Trial g x α - x) := by
  have hxK := mem_nonnegOrthant_of_mem_nonnegUnitSphere hx
  have hx0 := ne_zero_of_mem_nonnegUnitSphere hx
  have hx_norm : ‖x‖ = 1 := (mem_nonnegUnitSphere_iff.mp hx).2
  set v : EuclideanSpace ℝ (Fin n) := x + α • g x
  set p : EuclideanSpace ℝ (Fin n) := (ProperCone.nonnegOrthant (Fin n)).proj v
  set r : ℝ := ‖p‖
  have hv : v ∉ (ProperCone.nonnegOrthant (Fin n)).polar :=
    add_smul_notMem_polar_of_inner_eq_zero hxK hx0 hxg α
  have hz_eq : spg2Trial g x α = r⁻¹ • p := by
    rw [spg2Trial_def]
    exact nonnegSphereProj_of_notMem_polar hv
  have hr_ge : 1 ≤ r := one_le_norm_proj_add_smul hx hxg α
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hgx : inner ℝ (g x) x = 0 := by rw [real_inner_comm]; exact hxg
  have hinner_eq : inner ℝ (g x) (spg2Trial g x α - x) = r⁻¹ * inner ℝ (g x) (p - x) := by
    rw [hz_eq, inner_sub_right, hgx, sub_zero, real_inner_smul_right, inner_sub_right, hgx,
      sub_zero]
  have hr_le : r ≤ 1 + α * ‖g x‖ := by
    calc r = ‖(p - x) + x‖ := by simp [r]
      _ ≤ ‖p - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ |α| * ‖g x‖ + 1 := by
          gcongr
          · exact norm_proj_add_smul_sub_le hxK α
          · exact hx_norm.le
      _ = 1 + α * ‖g x‖ := by rw [abs_of_nonneg hα]; ring
  have hinv_le : (1 + α * ‖g x‖)⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hr_le
  have hcoord := inner_proj_add_smul_sub_coord_nonneg hxK hα hi
  have hden_pos : 0 < 1 + α * ‖g x‖ := by positivity
  rw [hinner_eq, div_eq_mul_inv, mul_comm _ (1 + α * ‖g x‖)⁻¹]
  exact mul_le_mul hinv_le hcoord (by positivity) (inv_nonneg.mpr hr_pos.le)

/-- Finite termination of curvilinear Armijo backtracking (`α = (2⁻¹) ^ j * β`) for `SPG2`
whenever `x ∈ nonnegUnitSphere n`, `0 < β`, `inner ℝ x (g x) = 0`,
`HasGradientAt f (g x) x`, and `d_β(x) ≠ 0`. -/
theorem exists_spg2_armijo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    {β : ℝ} (hβ : 0 < β) (hxg : inner ℝ x (g x) = 0)
    (hf : HasGradientAt f (g x) x) (ρ : ℝ)
    (hd : nonnegProjGradStep x (g x) β ≠ 0) :
    ∃ j : ℕ, spg2ArmijoCond f g ρ x ((2 : ℝ)⁻¹ ^ j * β) := by
  have hxK := mem_nonnegOrthant_of_mem_nonnegUnitSphere hx
  have hncp : ¬ Complementarity.IsNCPSolution (fun _ ↦ -(g x).ofLp) x.ofLp := fun h ↦
    hd ((nonnegProjGradStep_eq_zero_iff_isNCPSolution hx hβ hxg).mpr h)
  obtain ⟨i₀, hi₀⟩ := not_isNCPSolution_exists_coord hxK hxg hncp
  set c : ℝ := (g x).ofLp i₀ ^ 2
  have hc_pos : 0 < c := sq_pos_of_ne_zero hi₀.ne'
  have hgnorm_pos : 0 < ‖g x‖ + 1 := by positivity
  let eps : ℝ := c / (4 * (‖g x‖ + 1))
  have heps_pos : 0 < eps := by positivity
  have hfd := (hasGradientAt_iff_hasFDerivAt.mp hf).isLittleO
  have hbound : ∀ᶠ y in 𝓝 x,
      ‖f y - f x - inner ℝ (g x) (y - x)‖ ≤ eps * ‖y - x‖ := by
    simpa [InnerProductSpace.toDual_apply_apply] using hfd.bound heps_pos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hbound
  let t : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ ^ j * β
  have ht_pos : ∀ j, 0 < t j := fun j ↦ mul_pos (pow_pos (by norm_num) j) hβ
  have ht_tend : Tendsto t atTop (nhds 0) := by
    simpa [t] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).mul_const β
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (ht_tend.eventually (Iio_mem_nhds
    (show (0 : ℝ) < δ / (‖g x‖ + 1) by positivity)))
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (ht_tend.eventually (Iio_mem_nhds
    (show (0 : ℝ) < 1 / (‖g x‖ + 1) by positivity)))
  obtain ⟨J₃, hJ₃⟩ := eventually_atTop.mp (ht_tend.eventually (Iio_mem_nhds
    (show (0 : ℝ) < c / (4 * (|ρ| * ‖g x‖ ^ 2 + 1)) by positivity)))
  set J := max J₁ (max J₂ J₃)
  have hJ1 : t J < δ / (‖g x‖ + 1) := hJ₁ J (le_max_left _ _)
  have hJ2 : t J < 1 / (‖g x‖ + 1) := hJ₂ J ((le_max_left _ _).trans (le_max_right _ _))
  have hJ3 : t J < c / (4 * (|ρ| * ‖g x‖ ^ 2 + 1)) :=
    hJ₃ J ((le_max_right _ _).trans (le_max_right _ _))
  have htJ_pos : 0 < t J := ht_pos J
  set z : EuclideanSpace ℝ (Fin n) := spg2Trial g x (t J)
  have hzx_le : ‖z - x‖ ≤ t J * ‖g x‖ := by
    simpa [abs_of_pos htJ_pos] using norm_spg2Trial_sub_le hx g hxg (t J)
  have hz_ball : dist z x < δ := by
    rw [dist_eq_norm]
    calc ‖z - x‖ ≤ t J * ‖g x‖ := hzx_le
      _ < (δ / (‖g x‖ + 1)) * (‖g x‖ + 1) := by
          gcongr
          linarith
      _ = δ := div_mul_cancel₀ _ hgnorm_pos.ne'
  have herr_le : ‖f z - f x - inner ℝ (g x) (z - x)‖ ≤ eps * ‖z - x‖ := hδ_ball hz_ball
  rw [Real.norm_eq_abs] at herr_le
  have herr_abs : f z - f x ≥ inner ℝ (g x) (z - x) - eps * (t J * ‖g x‖) := by
    have h1 : -(eps * ‖z - x‖) ≤ f z - f x - inner ℝ (g x) (z - x) := (abs_le.mp herr_le).1
    have h2 : eps * ‖z - x‖ ≤ eps * (t J * ‖g x‖) := mul_le_mul_of_nonneg_left hzx_le heps_pos.le
    linarith
  have heps_bound : eps * (t J * ‖g x‖) ≤ t J * (c / 4) := by
    have h1 : eps * ‖g x‖ ≤ c / 4 := by
      rw [show eps * ‖g x‖ = (c / 4) * (‖g x‖ / (‖g x‖ + 1)) by
        dsimp [eps]; field_simp [hgnorm_pos.ne']]
      have hdiv : ‖g x‖ / (‖g x‖ + 1) ≤ 1 := by
        rw [div_le_one hgnorm_pos]; linarith
      exact mul_le_of_le_one_right (by positivity) hdiv
    nlinarith [htJ_pos.le]
  have hden_le : 1 + t J * ‖g x‖ ≤ 2 := by
    have h1 : t J * ‖g x‖ ≤ t J * (‖g x‖ + 1) := by gcongr; linarith
    have h2 : t J * (‖g x‖ + 1) < 1 := by
      calc t J * (‖g x‖ + 1) < (1 / (‖g x‖ + 1)) * (‖g x‖ + 1) := by gcongr
        _ = 1 := div_mul_cancel₀ _ hgnorm_pos.ne'
    linarith
  have hinner_ge : t J * (c / 2) ≤ inner ℝ (g x) (z - x) := by
    have hlow := inner_spg2Trial_sub_ge_of_coord hx g hxg htJ_pos.le hi₀.le
    have hdiv_ge : t J * c / 2 ≤ t J * c / (1 + t J * ‖g x‖) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    linarith
  have hrhs_le : ρ * t J * inner ℝ (g x) (z - x) ≤ t J * (c / 4) := by
    have hcs : |ρ * inner ℝ (g x) (z - x)| ≤ t J * (|ρ| * ‖g x‖ ^ 2) := by
      rw [abs_mul]
      calc |ρ| * |inner ℝ (g x) (z - x)|
          ≤ |ρ| * (‖g x‖ * ‖z - x‖) := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ |ρ| * (‖g x‖ * (t J * ‖g x‖)) := by gcongr
        _ = t J * (|ρ| * ‖g x‖ ^ 2) := by ring
    have h4 : t J * (|ρ| * ‖g x‖ ^ 2) ≤ c / 4 := by
      have hpos_m : 0 < |ρ| * ‖g x‖ ^ 2 + 1 := by positivity
      calc t J * (|ρ| * ‖g x‖ ^ 2)
          ≤ t J * (|ρ| * ‖g x‖ ^ 2 + 1) := by gcongr; linarith
        _ ≤ (c / (4 * (|ρ| * ‖g x‖ ^ 2 + 1))) * (|ρ| * ‖g x‖ ^ 2 + 1) := by gcongr
        _ = c / 4 := by field_simp [hpos_m.ne']
    have h5 : ρ * inner ℝ (g x) (z - x) ≤ c / 4 := (le_abs_self _).trans (hcs.trans h4)
    calc ρ * t J * inner ℝ (g x) (z - x)
        = t J * (ρ * inner ℝ (g x) (z - x)) := by ring
      _ ≤ t J * (c / 4) := mul_le_mul_of_nonneg_left h5 htJ_pos.le
  refine ⟨J, ?_⟩
  rw [spg2ArmijoCond_def]
  change f x + ρ * t J * inner ℝ (g x) (z - x) ≤ f z
  linarith

end SPG2

/-! ### Section 2: `SPG2` Step, Trajectory, Monotonicity, and Global Convergence -/

section SPG2Sequence

/-- Minimal curvilinear Armijo backtracking exponent `j` for `SPG2`, returning `0` if no
backtracking index exists. -/
noncomputable def spg2ArmijoIndex {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℕ :=
  @dite _ (∃ j : ℕ, spg2ArmijoCond f g ρ x ((2 : ℝ)⁻¹ ^ j * β)) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

theorem spg2ArmijoIndex_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    spg2ArmijoIndex f g ρ x β =
      @dite _ (∃ j : ℕ, spg2ArmijoCond f g ρ x ((2 : ℝ)⁻¹ ^ j * β)) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := rfl

/-- Curvilinear Armijo stepsize `α = (2⁻¹) ^ j * β` selected by backtracking. -/
noncomputable def spg2StepSize {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ spg2ArmijoIndex f g ρ x β * β

theorem spg2StepSize_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    spg2StepSize f g ρ x β = (2 : ℝ)⁻¹ ^ spg2ArmijoIndex f g ρ x β * β := rfl

/-- Backtracking curvilinear stepsize `spg2StepSize` is strictly positive whenever `0 < β`. -/
theorem spg2StepSize_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) :
    0 < spg2StepSize f g ρ x β :=
  mul_pos (pow_pos (by norm_num) _) hβ

/-- Backtracking curvilinear stepsize `spg2StepSize` is bounded above by `β` whenever `0 ≤ β`. -/
theorem spg2StepSize_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    spg2StepSize f g ρ x β ≤ β := by
  rw [spg2StepSize_def]
  exact mul_le_of_le_one_left hβ (pow_le_one₀ (by norm_num) (by norm_num))

private lemma spg2ArmijoIndex_eq_find {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hex : ∃ j : ℕ, spg2ArmijoCond f g ρ x ((2 : ℝ)⁻¹ ^ j * β)) :
    spg2ArmijoIndex f g ρ x β = @Nat.find _ (Classical.decPred _) hex := by
  rw [spg2ArmijoIndex_def]
  split_ifs
  rfl

private lemma spg2ArmijoCond_spg2StepSize {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hex : ∃ j : ℕ, spg2ArmijoCond f g ρ x ((2 : ℝ)⁻¹ ^ j * β)) :
    spg2ArmijoCond f g ρ x (spg2StepSize f g ρ x β) := by
  rw [spg2StepSize_def, spg2ArmijoIndex_eq_find f g hex]
  exact @Nat.find_spec _ (Classical.decPred _) hex

private lemma spg2ArmijoCond_two_mul_stepSize_false {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hex : ∃ j : ℕ, spg2ArmijoCond f g ρ x ((2 : ℝ)⁻¹ ^ j * β))
    (hlt : spg2StepSize f g ρ x β < β) :
    ¬ spg2ArmijoCond f g ρ x (2 * spg2StepSize f g ρ x β) := by
  have hidx_eq := spg2ArmijoIndex_eq_find f g hex
  set idx := @Nat.find _ (Classical.decPred _) hex
  have hj_ne : idx ≠ 0 := by
    intro h0
    have h1 : spg2StepSize f g ρ x β = β := by
      rw [spg2StepSize_def, hidx_eq, h0, pow_zero, one_mul]
    linarith
  have hprev : idx - 1 < idx := Nat.sub_lt (Nat.pos_of_ne_zero hj_ne) Nat.one_pos
  have hfail := @Nat.find_min _ (Classical.decPred _) hex (idx - 1) hprev
  have heq : (2 : ℝ)⁻¹ ^ (idx - 1) * β = 2 * spg2StepSize f g ρ x β := by
    have hk : idx = (idx - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj_ne)).symm
    rw [spg2StepSize_def, hidx_eq]
    conv_rhs => rw [hk, pow_succ]
    ring
  rwa [← heq]

/-- Single `SPG2` iterate step: returns `x` when
`d_β(x) = 0`, and otherwise returns the curvilinear Armijo trial
`spg2Trial g x (spg2StepSize f g ρ x β)` on `nonnegUnitSphere n`. -/
noncomputable def spg2Step {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if nonnegProjGradStep x (g x) β = 0 then x
  else spg2Trial g x (spg2StepSize f g ρ x β)

theorem spg2Step_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    spg2Step f g ρ x β =
      if nonnegProjGradStep x (g x) β = 0 then x
      else spg2Trial g x (spg2StepSize f g ρ x β) := rfl

/-- At a stationary step `d_β(x) = 0`, `spg2Step` returns `x`. -/
theorem spg2Step_eq_self_of_step_eq_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hd : nonnegProjGradStep x (g x) β = 0) :
    spg2Step f g ρ x β = x := by
  simp [spg2Step_def, hd]

/-- When `x ∈ nonnegUnitSphere n` and `inner ℝ x (g x) = 0`, `spg2Step` preserves
membership in `nonnegUnitSphere n`. -/
theorem spg2Step_mem_nonnegUnitSphere {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    (hxg : inner ℝ x (g x) = 0) (β : ℝ) :
    spg2Step f g ρ x β ∈ nonnegUnitSphere n := by
  rw [spg2Step_def]
  split_ifs
  · exact hx
  · exact spg2Trial_mem_nonnegUnitSphere hx g hxg _

/-- Coupled `(x_k, β_k)` trajectory generated by `SPG2` with safeguarded Barzilai–Borwein
parameter update. -/
noncomputable def spg2Seq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β_min β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (x₀, β₀)
  | k + 1 =>
    let p := spg2Seq f g ρ β_min β_max x₀ β₀ k
    let x' := spg2Step f g ρ p.1 p.2
    let β' := spgBBStep β_min β_max (x' - p.1) (g x' - g p.1)
    (x', β')

/-- Initial state `(x₀, β₀)` of `spg2Seq`. -/
theorem spg2Seq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β_min β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) :
    spg2Seq f g ρ β_min β_max x₀ β₀ 0 = (x₀, β₀) := rfl

/-- Step recurrence of `spg2Seq`. -/
theorem spg2Seq_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β_min β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) (k : ℕ) :
    spg2Seq f g ρ β_min β_max x₀ β₀ (k + 1) =
      let p := spg2Seq f g ρ β_min β_max x₀ β₀ k
      let x' := spg2Step f g ρ p.1 p.2
      (x', spgBBStep β_min β_max (x' - p.1) (g x' - g p.1)) := rfl

/-- Every iterate `(spg2Seq ... k).1` remains in `nonnegUnitSphere n` whenever
`g` is tangent to the unit sphere and `x₀ ∈ nonnegUnitSphere n`. -/
theorem spg2Seq_mem_nonnegUnitSphere {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    (ρ β_min β_max : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    (β₀ : ℝ) (k : ℕ) :
    (spg2Seq f g ρ β_min β_max x₀ β₀ k).1 ∈ nonnegUnitSphere n := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [spg2Seq_succ]
    exact spg2Step_mem_nonnegUnitSphere f g ρ ih (hxg _ ih) _

/-- Every safeguarded Barzilai–Borwein parameter `(spg2Seq ... k).2` lies in `[β_min, β_max]`. -/
theorem spg2Seq_beta_mem_Icc {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {β_min β_max : ℝ} (hβ : β_min ≤ β_max) (x₀ : EuclideanSpace ℝ (Fin n))
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) (k : ℕ) :
    (spg2Seq f g ρ β_min β_max x₀ β₀ k).2 ∈ Set.Icc β_min β_max := by
  cases k with
  | zero => exact hβ₀
  | succ k =>
    rw [spg2Seq_succ]
    exact spgBBStep_mem_Icc hβ _ _

/-- Curvilinear Armijo sufficient-ascent inequality satisfied by `spg2Step`. -/
theorem spg2Step_sufficient_ascent {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    {β : ℝ} (hβ : 0 < β) :
    let α := spg2StepSize f g ρ x β
    let x' := spg2Step f g ρ x β
    f x + ρ * α * inner ℝ (g x) (x' - x) ≤ f x' := by
  dsimp only
  set α := spg2StepSize f g ρ x β
  by_cases hd : nonnegProjGradStep x (g x) β = 0
  · rw [spg2Step_eq_self_of_step_eq_zero f g ρ hd]
    simp
  · have hex := exists_spg2_armijo hx hβ (hxg x hx)
      (hg x (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hx))) ρ hd
    have harm := spg2ArmijoCond_spg2StepSize f g hex
    rw [spg2ArmijoCond_def] at harm
    simp only [spg2Step_def, hd, ↓reduceIte]
    exact harm

/-- Monotone objective ascent along the `SPG2` trajectory. -/
theorem spg2Seq_monotone {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    {ρ β_min β_max : ℝ} (hρ0 : 0 ≤ ρ)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    Monotone (fun k ↦ f (spg2Seq f g ρ β_min β_max x₀ β₀ k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  set p := spg2Seq f g ρ β_min β_max x₀ β₀ k
  have hxk : p.1 ∈ nonnegUnitSphere n :=
    spg2Seq_mem_nonnegUnitSphere f hxg ρ β_min β_max hx₀ β₀ k
  have hβk := spg2Seq_beta_mem_Icc f g ρ hβ_le x₀ hβ₀ k
  have hβk_pos : 0 < p.2 := hβ_pos.trans_le hβk.1
  have hasc := spg2Step_sufficient_ascent hU hg hxg ρ hxk hβk_pos
  set α := spg2StepSize f g ρ p.1 p.2
  have hα_pos : 0 < α := spg2StepSize_pos f g ρ p.1 hβk_pos
  have hgd_nn : 0 ≤ inner ℝ (g p.1) (spg2Step f g ρ p.1 p.2 - p.1) := by
    by_cases hd : nonnegProjGradStep p.1 (g p.1) p.2 = 0
    · rw [spg2Step_eq_self_of_step_eq_zero f g ρ hd, sub_self, inner_zero_right]
    · simp only [spg2Step_def, hd, ↓reduceIte]
      have hbd := inv_mul_norm_sq_nonnegProjGradStep_le_inner hxk hα_pos (hxg p.1 hxk)
      change 1 / α * ‖spg2Trial g p.1 α - p.1‖ ^ 2 ≤ inner ℝ (g p.1) (spg2Trial g p.1 α - p.1)
        at hbd
      exact le_trans (mul_nonneg (one_div_nonneg.mpr hα_pos.le) (sq_nonneg _)) hbd
  have hgain : 0 ≤ ρ * α * inner ℝ (g p.1) (spg2Step f g ρ p.1 p.2 - p.1) :=
    mul_nonneg (mul_nonneg hρ0 hα_pos.le) hgd_nn
  rw [spg2Seq_succ]
  dsimp only
  linarith

/-- Contradiction core of global convergence for `SPG2`, decoupled from recursive
sequence definitions for fast unification. -/
private lemma spg2_acc_stationary {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x) (hg_cont : ContinuousOn g U)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {βSeq : ℕ → ℝ} {αSeq : ℕ → ℝ}
    (hx_mem : ∀ k, xSeq k ∈ nonnegUnitSphere n)
    (hβ_mem : ∀ k, βSeq k ∈ Set.Icc β_min β_max)
    (hα_pos : ∀ k, 0 < αSeq k)
    (hα_le : ∀ k, αSeq k ≤ βSeq k)
    (hnext_eq : ∀ k, nonnegProjGradStep (xSeq k) (g (xSeq k)) (βSeq k) ≠ 0 →
      xSeq (k + 1) = spg2Trial g (xSeq k) (αSeq k))
    (hstep_asc : ∀ k,
      f (xSeq k) + ρ * αSeq k * inner ℝ (g (xSeq k)) (xSeq (k + 1) - xSeq k) ≤ f (xSeq (k + 1)))
    (hfail_two : ∀ k, nonnegProjGradStep (xSeq k) (g (xSeq k)) (βSeq k) ≠ 0 →
      αSeq k < βSeq k → ¬ spg2ArmijoCond f g ρ (xSeq k) (2 * αSeq k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_mem : xStar ∈ nonnegUnitSphere n)
    (hf_full : Tendsto (fun k ↦ f (xSeq k)) atTop (nhds (f xStar)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun j ↦ xSeq (φ j)) atTop (nhds xStar)) :
    ∀ β > 0, nonnegProjGradStep xStar (g xStar) β = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨β_bad, hβ_bad_pos, hd_bad⟩ := hnot
  have hxStar_K := mem_nonnegOrthant_of_mem_nonnegUnitSphere hxStar_mem
  have hncp_not : ¬ Complementarity.IsNCPSolution (fun _ ↦ -(g xStar).ofLp) xStar.ofLp :=
    fun hncp ↦ hd_bad ((nonnegProjGradStep_eq_zero_iff_isNCPSolution
      hxStar_mem hβ_bad_pos (hxg xStar hxStar_mem)).mpr hncp)
  obtain ⟨i₀, hi₀_pos⟩ := not_isNCPSolution_exists_coord hxStar_K (hxg xStar hxStar_mem) hncp_not
  set c₀ : ℝ := (g xStar).ofLp i₀
  have hg_star_cont : ContinuousAt g xStar :=
    (hg_cont xStar
      (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hxStar_mem))).continuousAt
      (hU_open.mem_nhds (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hxStar_mem)))
  have hg_lim : Tendsto (fun j ↦ g (xSeq (φ j))) atTop (nhds (g xStar)) :=
    hg_star_cont.tendsto.comp hlim
  have hg_coord_lim : Tendsto (fun j ↦ (g (xSeq (φ j))).ofLp i₀) atTop (nhds c₀) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀).continuousAt.tendsto).comp hg_lim
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hg_coord_lim.eventually
    (Ioi_mem_nhds (show c₀ / 2 < c₀ by linarith)))
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hg_lim.norm.eventually
    (Iio_mem_nhds (show ‖g xStar‖ < ‖g xStar‖ + 1 by linarith)))
  set M_g : ℝ := ‖g xStar‖ + 1
  have hMg_pos : 0 < M_g := by positivity
  have hc₀_pos : 0 < c₀ := hi₀_pos
  have hd_ne_j : ∀ j ≥ J₁,
      nonnegProjGradStep (xSeq (φ j)) (g (xSeq (φ j))) (βSeq (φ j)) ≠ 0 := by
    intro j hj hd0
    have hxm := hx_mem (φ j)
    have hβpos := hβ_pos.trans_le (hβ_mem (φ j)).1
    have hncp := (nonnegProjGradStep_eq_zero_iff_isNCPSolution
      hxm hβpos (hxg _ hxm)).mp hd0
    have hle0 := hncp.2.1 i₀
    simp only [Pi.neg_apply, neg_nonneg] at hle0
    have hgt : c₀ / 2 < (g (xSeq (φ j))).ofLp i₀ := hJ₁ j hj
    linarith
  have hα_zero : Tendsto (fun j ↦ αSeq (φ j)) atTop (nhds 0) := by
    by_contra hnot_tend
    rw [Metric.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    obtain ⟨ε, hε_pos, hinf⟩ := hnot_tend
    have hdiff_tend :
        Tendsto (fun j ↦ f (xSeq (φ j + 1)) - f (xSeq (φ j))) atTop (nhds 0) := by
      have h1 : Tendsto (fun j ↦ f (xSeq (φ j + 1))) atTop (nhds (f xStar)) :=
        hf_full.comp (tendsto_atTop_mono (fun j ↦ Nat.le_succ _) hφ.tendsto_atTop)
      have h2 : Tendsto (fun j ↦ f (xSeq (φ j))) atTop (nhds (f xStar)) :=
        hf_full.comp hφ.tendsto_atTop
      simpa using h1.sub h2
    set gain : ℝ := ρ * ε ^ 2 * ((c₀ / 2) ^ 2 / (1 + β_max * M_g))
    have hβmax_pos : 0 < β_max := hβ_pos.trans_le hβ_le
    have hgain_pos : 0 < gain := by positivity
    obtain ⟨J₃, hJ₃⟩ := eventually_atTop.mp (hdiff_tend.eventually (Iio_mem_nhds hgain_pos))
    obtain ⟨j, hj_ge, hj_dist⟩ := hinf (max J₁ (max J₂ J₃))
    have hj1 : J₁ ≤ j := (le_max_left _ _).trans hj_ge
    have hj2 : J₂ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj_ge
    have hj3 : J₃ ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj_ge
    have hαj_pos : 0 < αSeq (φ j) := hα_pos (φ j)
    have hαj_ge : ε ≤ αSeq (φ j) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hαj_pos] at hj_dist
      exact hj_dist
    have hαj_le : αSeq (φ j) ≤ β_max := (hα_le (φ j)).trans (hβ_mem (φ j)).2
    have hgn_le : ‖g (xSeq (φ j))‖ ≤ M_g := (hJ₂ j hj2).le
    have hcoord_ge : c₀ / 2 ≤ (g (xSeq (φ j))).ofLp i₀ := (hJ₁ j hj1).le
    have hnext := hnext_eq (φ j) (hd_ne_j j hj1)
    have hinner_low := inner_spg2Trial_sub_ge_of_coord (hx_mem (φ j)) g (hxg _ (hx_mem (φ j)))
      hαj_pos.le (le_trans (by positivity) hcoord_ge)
    have hnum_ge : ε * (c₀ / 2) ^ 2 ≤ αSeq (φ j) * (g (xSeq (φ j))).ofLp i₀ ^ 2 :=
      mul_le_mul hαj_ge (sq_le_sq' (by linarith) hcoord_ge) (by positivity) hαj_pos.le
    have hden_le : 1 + αSeq (φ j) * ‖g (xSeq (φ j))‖ ≤ 1 + β_max * M_g := by gcongr
    have hden_pos : 0 < 1 + αSeq (φ j) * ‖g (xSeq (φ j))‖ := by positivity
    have hnum_nn : 0 ≤ αSeq (φ j) * (g (xSeq (φ j))).ofLp i₀ ^ 2 := by positivity
    have hinner_ge : ε * ((c₀ / 2) ^ 2 / (1 + β_max * M_g)) ≤
        inner ℝ (g (xSeq (φ j))) (xSeq (φ j + 1) - xSeq (φ j)) := by
      rw [hnext, show ε * ((c₀ / 2) ^ 2 / (1 + β_max * M_g)) =
          (ε * (c₀ / 2) ^ 2) / (1 + β_max * M_g) by ring]
      exact (div_le_div₀ hnum_nn hnum_ge hden_pos hden_le).trans hinner_low
    have hasc := hstep_asc (φ j)
    have hgain_le : gain ≤
        ρ * αSeq (φ j) * inner ℝ (g (xSeq (φ j))) (xSeq (φ j + 1) - xSeq (φ j)) := by
      have hρ_le : ρ * ε ≤ ρ * αSeq (φ j) := mul_le_mul_of_nonneg_left hαj_ge hρ0.le
      have h1 : 0 ≤ ρ * αSeq (φ j) := mul_nonneg hρ0.le hαj_pos.le
      have h2 : 0 ≤ ε * ((c₀ / 2) ^ 2 / (1 + β_max * M_g)) := by positivity
      calc gain = (ρ * ε) * (ε * ((c₀ / 2) ^ 2 / (1 + β_max * M_g))) := by dsimp [gain]; ring
        _ ≤ (ρ * αSeq (φ j)) * inner ℝ (g (xSeq (φ j))) (xSeq (φ j + 1) - xSeq (φ j)) :=
            mul_le_mul hρ_le hinner_ge h2 h1
    have hlt := hJ₃ j hj3
    linarith
  let tSeq : ℕ → ℝ := fun j ↦ 2 * αSeq (φ j)
  have ht_pos : ∀ j, 0 < tSeq j := fun j ↦ by
    have := hα_pos (φ j); dsimp only [tSeq]; linarith
  have ht_tend : Tendsto tSeq atTop (nhds 0) := by
    simpa [tSeq] using (tendsto_const_nhds (x := (2 : ℝ))).mul hα_zero
  obtain ⟨J₄, hJ₄⟩ := eventually_atTop.mp (hα_zero.eventually (Iio_mem_nhds hβ_pos))
  obtain ⟨J₅, hJ₅⟩ := eventually_atTop.mp (ht_tend.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / M_g by positivity)))
  let zSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ spg2Trial g (xSeq (φ j)) (tSeq j)
  have hz_diff_tend : Tendsto (fun j ↦ zSeq j - xSeq (φ j)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht_tend.mul_const M_g)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨J₂, fun j hj ↦ ?_⟩)
    have hbd := norm_spg2Trial_sub_le (hx_mem (φ j)) g (hxg _ (hx_mem (φ j))) (tSeq j)
    rw [abs_of_pos (ht_pos j)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (hJ₂ j hj).le (ht_pos j).le)
  have hmvt : ∀ j ≥ max J₁ J₄, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      inner ℝ (g (xSeq (φ j) + θ • (zSeq j - xSeq (φ j)))) (zSeq j - xSeq (φ j)) <
        ρ * tSeq j * inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j)) := by
    intro j hj
    have hj1 : J₁ ≤ j := (le_max_left _ _).trans hj
    have hj4 : J₄ ≤ j := (le_max_right _ _).trans hj
    have hα_lt : αSeq (φ j) < βSeq (φ j) := (hJ₄ j hj4).trans_le (hβ_mem (φ j)).1
    have hfail := hfail_two (φ j) (hd_ne_j j hj1) hα_lt
    rw [spg2ArmijoCond_def, not_le] at hfail
    change f (zSeq j) < f (xSeq (φ j)) + ρ * tSeq j * inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j))
      at hfail
    have hxm := hx_mem (φ j)
    have hzm := spg2Trial_mem_nonnegUnitSphere hxm g (hxg _ hxm) (tSeq j)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        xSeq (φ j) + t • (zSeq j - xSeq (φ j)) ∈ U := fun t ht ↦ by
      refine hU ?_
      have hcomb : xSeq (φ j) + t • (zSeq j - xSeq (φ j)) =
          (1 - t) • xSeq (φ j) + t • zSeq j := by module
      rw [hcomb]
      exact convex_comb_mem_puncturedNonnegOrthant hxm hzm ht.1 ht.2
    obtain ⟨θ, hθ, hmvt_eq⟩ := exists_inner_gradient_eq_sub_of_segment hg hseg
    refine ⟨θ, hθ, ?_⟩
    change inner ℝ (g (xSeq (φ j) + θ • (zSeq j - xSeq (φ j)))) (zSeq j - xSeq (φ j)) =
      f (zSeq j) - f (xSeq (φ j)) at hmvt_eq
    linarith
  choose θ hθ_mem hmvt_lt using fun j hj ↦ hmvt j hj
  let midSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : max J₁ J₄ ≤ j then xSeq (φ j) + θ j hj • (zSeq j - xSeq (φ j)) else xStar
  have hmid_tend : Tendsto midSeq atTop (nhds xStar) := by
    have hshift : Tendsto (fun j ↦
        if hj : max J₁ J₄ ≤ j then θ j hj • (zSeq j - xSeq (φ j)) else 0) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hz_diff_tend.norm)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun j ↦ ?_)
      split_ifs with h
      · rw [norm_smul, Real.norm_of_nonneg (hθ_mem j h).1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hθ_mem j h).2.le
      · simp
    have hadd := hlim.add hshift
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (max J₁ J₄)] with j hj
    simp only [midSeq, hj, ↓reduceDIte]
  have hg_mid_diff : Tendsto (fun j ↦ g (midSeq j) - g (xSeq (φ j))) atTop (nhds 0) := by
    have h1 : Tendsto (fun j ↦ g (midSeq j)) atTop (nhds (g xStar)) :=
      hg_star_cont.tendsto.comp hmid_tend
    simpa using h1.sub hg_lim
  have hgap_pos : 0 < (c₀ / 2) ^ 2 / 2 := by positivity
  obtain ⟨J₆, hJ₆⟩ := eventually_atTop.mp (hg_mid_diff.norm.eventually
    (Iio_mem_nhds (by simpa using show (0 : ℝ) < (c₀ / 2) ^ 2 / (4 * M_g) by positivity)))
  obtain ⟨J₇, hJ₇⟩ := eventually_atTop.mp (ht_tend.eventually
    (Iio_mem_nhds (show (0 : ℝ) < (c₀ / 2) ^ 2 / (4 * (|ρ| * M_g ^ 2 + 1)) by positivity)))
  set j := max (max J₁ J₂) (max (max J₄ J₅) (max J₆ J₇))
  have hj1 : J₁ ≤ j := (le_max_left _ _).trans (le_max_left _ _)
  have hj2 : J₂ ≤ j := (le_max_right _ _).trans (le_max_left _ _)
  have hj4 : J₄ ≤ j := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hj5 : J₅ ≤ j := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hj6 : J₆ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hj7 : J₇ ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hj14 : max J₁ J₄ ≤ j := max_le hj1 hj4
  have hlt := hmvt_lt j hj14
  have hmid_eq : midSeq j = xSeq (φ j) + θ j hj14 • (zSeq j - xSeq (φ j)) := by
    simp only [midSeq, hj14, ↓reduceDIte]
  rw [← hmid_eq] at hlt
  have hgn_le : ‖g (xSeq (φ j))‖ ≤ M_g := (hJ₂ j hj2).le
  have hcoord_ge : c₀ / 2 ≤ (g (xSeq (φ j))).ofLp i₀ := (hJ₁ j hj1).le
  have ht_le_inv : tSeq j < 1 / M_g := hJ₅ j hj5
  have hz_norm_le : ‖zSeq j - xSeq (φ j)‖ ≤ tSeq j * M_g := by
    have hbd := norm_spg2Trial_sub_le (hx_mem (φ j)) g (hxg _ (hx_mem (φ j))) (tSeq j)
    rw [abs_of_pos (ht_pos j)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hgn_le (ht_pos j).le)
  have hden_le2 : 1 + tSeq j * ‖g (xSeq (φ j))‖ ≤ 2 := by
    have h1 : tSeq j * ‖g (xSeq (φ j))‖ ≤ tSeq j * M_g :=
      mul_le_mul_of_nonneg_left hgn_le (ht_pos j).le
    have h2 : tSeq j * M_g < 1 := by
      calc tSeq j * M_g < (1 / M_g) * M_g := by gcongr
        _ = 1 := div_mul_cancel₀ _ hMg_pos.ne'
    linarith
  have hinner_low := inner_spg2Trial_sub_ge_of_coord (hx_mem (φ j)) g (hxg _ (hx_mem (φ j)))
    (ht_pos j).le (le_trans (by positivity) hcoord_ge)
  have hmain_ge : tSeq j * ((c₀ / 2) ^ 2 / 2) ≤
      inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j)) := by
    have hnum_ge : tSeq j * (c₀ / 2) ^ 2 ≤ tSeq j * (g (xSeq (φ j))).ofLp i₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hcoord_ge) (ht_pos j).le
    have hdiv_ge : tSeq j * ((c₀ / 2) ^ 2 / 2) ≤
        tSeq j * (g (xSeq (φ j))).ofLp i₀ ^ 2 / (1 + tSeq j * ‖g (xSeq (φ j))‖) := by
      rw [show tSeq j * ((c₀ / 2) ^ 2 / 2) = (tSeq j * (c₀ / 2) ^ 2) / 2 by ring]
      have hnum_nn : 0 ≤ tSeq j * (g (xSeq (φ j))).ofLp i₀ ^ 2 :=
        mul_nonneg (ht_pos j).le (sq_nonneg _)
      have hden_pos : 0 < 1 + tSeq j * ‖g (xSeq (φ j))‖ := by
        have ht_nn : 0 ≤ tSeq j := (ht_pos j).le
        positivity
      exact div_le_div₀ hnum_nn hnum_ge hden_pos hden_le2
    exact hdiv_ge.trans hinner_low
  have herr_mvt :
      |inner ℝ (g (midSeq j) - g (xSeq (φ j))) (zSeq j - xSeq (φ j))| ≤
        tSeq j * ((c₀ / 2) ^ 2 / 4) := by
    have hdiff_lt : ‖g (midSeq j) - g (xSeq (φ j))‖ < (c₀ / 2) ^ 2 / (4 * M_g) := by
      simpa using hJ₆ j hj6
    calc |inner ℝ (g (midSeq j) - g (xSeq (φ j))) (zSeq j - xSeq (φ j))|
        ≤ ‖g (midSeq j) - g (xSeq (φ j))‖ * ‖zSeq j - xSeq (φ j)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ ((c₀ / 2) ^ 2 / (4 * M_g)) * (tSeq j * M_g) := by gcongr
      _ = tSeq j * ((c₀ / 2) ^ 2 / 4) := by field_simp [hMg_pos.ne']
  have hrhs_bound :
      ρ * tSeq j * inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j)) ≤
        tSeq j * ((c₀ / 2) ^ 2 / 4) := by
    have hcs : |ρ * inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j))| ≤
        tSeq j * (|ρ| * M_g ^ 2) := by
      rw [abs_mul]
      calc |ρ| * |inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j))|
          ≤ |ρ| * (‖g (xSeq (φ j))‖ * ‖zSeq j - xSeq (φ j)‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ |ρ| * (M_g * (tSeq j * M_g)) := by gcongr
        _ = tSeq j * (|ρ| * M_g ^ 2) := by ring
    have ht_lt : tSeq j < (c₀ / 2) ^ 2 / (4 * (|ρ| * M_g ^ 2 + 1)) := hJ₇ j hj7
    have hden_p : 0 < |ρ| * M_g ^ 2 + 1 := by positivity
    have h4 : tSeq j * (|ρ| * M_g ^ 2) ≤ (c₀ / 2) ^ 2 / 4 := by
      calc tSeq j * (|ρ| * M_g ^ 2)
          ≤ tSeq j * (|ρ| * M_g ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (ht_pos j).le
        _ ≤ ((c₀ / 2) ^ 2 / (4 * (|ρ| * M_g ^ 2 + 1))) * (|ρ| * M_g ^ 2 + 1) := by gcongr
        _ = (c₀ / 2) ^ 2 / 4 := by field_simp [hden_p.ne']
    have h5 : ρ * inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j)) ≤ (c₀ / 2) ^ 2 / 4 :=
      (le_abs_self _).trans (hcs.trans h4)
    calc ρ * tSeq j * inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j))
        = tSeq j * (ρ * inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j))) := by ring
      _ ≤ tSeq j * ((c₀ / 2) ^ 2 / 4) := mul_le_mul_of_nonneg_left h5 (ht_pos j).le
  have hsplit : inner ℝ (g (midSeq j)) (zSeq j - xSeq (φ j)) =
      inner ℝ (g (xSeq (φ j))) (zSeq j - xSeq (φ j)) +
        inner ℝ (g (midSeq j) - g (xSeq (φ j))) (zSeq j - xSeq (φ j)) := by
    rw [inner_sub_left]; ring
  have herr_neg : -(tSeq j * ((c₀ / 2) ^ 2 / 4)) ≤
      inner ℝ (g (midSeq j) - g (xSeq (φ j))) (zSeq j - xSeq (φ j)) := (abs_le.mp herr_mvt).1
  have hcombine : tSeq j * ((c₀ / 2) ^ 2 / 4) < tSeq j * ((c₀ / 2) ^ 2 / 4) := by linarith
  exact lt_irrefl _ hcombine

/-- Global convergence of `SPG2` in general `C¹` form on
`nonnegUnitSphere n`:
1. If `d_{β_k}(x_k) = 0` at some `k`, then `x_k` is an NCP stationary point.
2. Every accumulation point `x*` of `{x_k}` belongs to `nonnegUnitSphere n` and is an
   NCP stationary point (`d_β(x*) = 0` for all `β > 0`), and the full objective sequence `{f(x_k)}`
   converges to `f(x*)`. Moreover, `{x_k}` always admits at least one accumulation point. -/
theorem spg2_global_convergence {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU : puncturedNonnegOrthant n ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x ∈ U, HasGradientAt f (g x) x) (hg_cont : ContinuousOn g U)
    (hxg : ∀ x ∈ nonnegUnitSphere n, inner ℝ x (g x) = 0)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let seq := spg2Seq f g ρ β_min β_max x₀ β₀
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
  let αSeq : ℕ → ℝ := fun k ↦ spg2StepSize f g ρ (xSeq k) (βSeq k)
  have hxk_mem : ∀ k, xSeq k ∈ nonnegUnitSphere n :=
    spg2Seq_mem_nonnegUnitSphere f hxg ρ β_min β_max hx₀ β₀
  have hβk_mem : ∀ k, βSeq k ∈ Set.Icc β_min β_max :=
    spg2Seq_beta_mem_Icc f g ρ hβ_le x₀ hβ₀
  have hf_mono : Monotone (fun k ↦ f (xSeq k)) :=
    spg2Seq_monotone hU hg hxg hρ0.le hβ_pos hβ_le hx₀ hβ₀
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
    have hstat := spg2_acc_stationary hU_open hU hg hg_cont hxg hρ0 hβ_pos hβ_le
      hxk_mem hβk_mem
      (fun k ↦ spg2StepSize_pos f g ρ (xSeq k) (hβ_pos.trans_le (hβk_mem k).1))
      (fun k ↦ spg2StepSize_le f g ρ (xSeq k) (hβ_pos.trans_le (hβk_mem k).1).le)
      (fun k hdk ↦ by
        change (spg2Seq f g ρ β_min β_max x₀ β₀ (k + 1)).1 = _
        rw [spg2Seq_succ]
        dsimp only
        have hdk' : nonnegProjGradStep
            (spg2Seq f g ρ β_min β_max x₀ β₀ k).1
            (g (spg2Seq f g ρ β_min β_max x₀ β₀ k).1)
            (spg2Seq f g ρ β_min β_max x₀ β₀ k).2 ≠ 0 := hdk
        simp only [spg2Step_def, hdk', ↓reduceIte]
        rfl)
      (fun k ↦ by
        have hβk_pos := hβ_pos.trans_le (hβk_mem k).1
        have hasc := spg2Step_sufficient_ascent hU hg hxg ρ (hxk_mem k) hβk_pos
        simpa [xSeq, βSeq, αSeq, seq, spg2Seq_succ] using hasc)
      (fun k hdk hαk ↦ by
        have hβk_pos := hβ_pos.trans_le (hβk_mem k).1
        have hxm := hxk_mem k
        have hex := exists_spg2_armijo hxm hβk_pos (hxg _ hxm)
          (hg _ (hU (nonnegUnitSphere_subset_puncturedNonnegOrthant n hxm))) ρ hdk
        exact spg2ArmijoCond_two_mul_stepSize_false f g hex hαk)
      hxStar_mem hf_full hφ hlim
    refine ⟨hxStar_mem, hstat, ?_, hf_full⟩
    exact (nonnegProjGradStep_eq_zero_iff_isNCPSolution
      hxStar_mem hβ_pos (hxg xStar hxStar_mem)).mp (hstat β_min hβ_pos)
  · exact hcomp.tendsto_subseq hxk_mem

/-- Specialization of `spg2_global_convergence` to `rayleigh A B` for symmetric
tensors `A, B` with `B` strictly copositive. -/
theorem rayleigh_spg2_global_convergence {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rayleigh A B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (rayleighGrad A B y.ofLp)
    let seq := spg2Seq f g ρ β_min β_max x₀ β₀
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
  obtain ⟨hU_open, hU, hg, hg_cont, _, hxg, _⟩ := rayleigh_spg_setup hm hA hB hB_sc
  exact rayleigh_spg_of_convergence hm hB_sc _
    (spg2Seq_mem_nonnegUnitSphere _ hxg ρ β_min β_max hx₀ β₀)
    (fun k ↦ hβ_pos.trans_le (spg2Seq_beta_mem_Icc _ _ ρ hβ_le x₀ hβ₀ k).1)
    (spg2_global_convergence hU_open hU hg hg_cont hxg hρ0 hβ_pos hβ_le hx₀ hβ₀)

/-- Specialization of `spg2_global_convergence` to `logMerit A B` for
symmetric strictly copositive tensors `A` and `B`. -/
theorem logMerit_spg2_global_convergence {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA_sc : A.IsStrictlyCopositive) (hB_sc : B.IsStrictlyCopositive)
    {ρ β_min β_max : ℝ} (hρ0 : 0 < ρ)
    (hβ_pos : 0 < β_min) (hβ_le : β_min ≤ β_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegUnitSphere n)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc β_min β_max) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ logMerit A B y.ofLp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ WithLp.toLp 2 (logMeritGrad A B y.ofLp)
    let seq := spg2Seq f g ρ β_min β_max x₀ β₀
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
  obtain ⟨hU_open, hU, hg, hg_cont, _, hxg, hpos⟩ :=
    logMerit_spg_setup hm hA hB hA_sc hB_sc
  exact logMerit_spg_of_convergence hm hpos _
    (spg2Seq_mem_nonnegUnitSphere _ hxg ρ β_min β_max hx₀ β₀)
    (spg2_global_convergence hU_open hU hg hg_cont hxg hρ0 hβ_pos hβ_le hx₀ hβ₀)

end SPG2Sequence

/-! ### Section 3: Intended-Domain Non-Vacuity Witness for `SPG1` and `SPG2` -/

section Witness

/-- Concrete non-vacuity witness on `CubicTensor 4 2 ℝ` (`A` non-diagonal symmetric and
strictly copositive, `B = cpzIdentityTensor 4 2` positive definite, `x₀ = !₂[1, 0]` non-stationary):
all hypotheses of both `SPG1` and `SPG2` convergence theorems hold simultaneously on both
`rayleigh` and `logMerit`, producing Pareto eigenvalues in `teicpEigenvalueSet A B`. -/
theorem exists_spg_rayleigh_witness_fin2 :
    ∃ (A B : CubicTensor 4 2 ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric ∧ ¬ A.IsDiagonal ∧ A.IsStrictlyCopositive ∧
      B.IsSymmetric ∧ B.IsPosDef ∧
      x₀ ∈ nonnegUnitSphere 2 ∧
      ¬ IsTEiCPSolution A B (rayleigh A B x₀.ofLp) x₀.ofLp ∧
      (∃ (x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin 2)),
        x₁ ∈ nonnegUnitSphere 2 ∧ x₂ ∈ nonnegUnitSphere 2 ∧
        x₃ ∈ nonnegUnitSphere 2 ∧ x₄ ∈ nonnegUnitSphere 2 ∧
        IsTEiCPSolution A B (rayleigh A B x₁.ofLp) x₁.ofLp ∧
        IsTEiCPSolution A B (rayleigh A B x₂.ofLp) x₂.ofLp ∧
        IsTEiCPSolution A B (rayleigh A B x₃.ofLp) x₃.ofLp ∧
        IsTEiCPSolution A B (rayleigh A B x₄.ofLp) x₄.ofLp ∧
        rayleigh A B x₁.ofLp ∈ teicpEigenvalueSet A B ∧
        rayleigh A B x₂.ofLp ∈ teicpEigenvalueSet A B ∧
        rayleigh A B x₃.ofLp ∈ teicpEigenvalueSet A B ∧
        rayleigh A B x₄.ofLp ∈ teicpEigenvalueSet A B) := by
  let A : CubicTensor 4 2 ℝ :=
    fun idx ↦ if countModeIdx idx 0 = 4 then 3 else
      if countModeIdx idx 0 = 3 then 1 else
      if countModeIdx idx 0 = 0 then 2 else 0
  let B : CubicTensor 4 2 ℝ := cpzIdentityTensor 4 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hA_symm : A.IsSymmetric := fun π idx ↦ by simp [A]
  have hA_ndiag : ¬ A.IsDiagonal := by
    intro hdiag
    let idx₁ : Fin 4 → Fin 2 := fun k ↦ if k = 0 then 1 else 0
    have h0 := (isDiagonal_iff A).mp hdiag idx₁ 0 1 (by decide)
    have hcnt : countModeIdx idx₁ 0 = 3 := by
      rw [countModeIdx_def]; simp [idx₁, Fin.sum_univ_four]
    simp [A, hcnt] at h0
  have hAx_formula : ∀ x : Fin 2 → ℝ,
      A.homogForm x = 3 * x 0 ^ 4 + 4 * x 0 ^ 3 * x 1 + 2 * x 1 ^ 4 := by
    intro x
    let e4 : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
      ⟨fun f ↦ (f 0, f 1, f 2, f 3), fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2],
       fun f ↦ funext fun k ↦ by fin_cases k <;> rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
    rw [homogForm_def, ← Equiv.sum_comp e4.symm]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e4, Equiv.coe_fn_symm_mk,
      Fin.prod_univ_four, A, countModeIdx_def, Fin.sum_univ_four]
    norm_num
    ring
  have hA_sc : A.IsStrictlyCopositive := by
    rw [isStrictlyCopositive_iff]
    intro x hx_nn hx_ne
    rw [hAx_formula]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx_ne (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    have h0 := hx_nn 0
    have h1 := hx_nn 1
    have hmid : 0 ≤ 4 * x 0 ^ 3 * x 1 := by positivity
    rcases hne with h0ne | h1ne
    · have : 0 < 3 * x 0 ^ 4 := by positivity
      have : 0 ≤ 2 * x 1 ^ 4 := by positivity
      linarith
    · have : 0 ≤ 3 * x 0 ^ 4 := by positivity
      have : 0 < 2 * x 1 ^ 4 := by positivity
      linarith
  have hB_symm : B.IsSymmetric := isSymmetric_cpzIdentityTensor 4 2
  have hB_pd : B.IsPosDef := isPosDef_cpzIdentityTensor (by decide) (by decide)
  have hB_sc : B.IsStrictlyCopositive := hB_pd.isStrictlyCopositive
  have hx₀_mem : x₀ ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], ?_⟩
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  have hAvec₀ : A.vecContract x₀.ofLp = ![3, 1] := by
    funext i
    rw [vecContract_apply_of_pos (by decide)]
    let idx0 : Fin 4 → Fin 2 := fun k ↦ if k = 0 then i else 0
    rw [Finset.sum_eq_single idx0]
    · have hprod : ∏ k ∈ Finset.univ.erase (0 : Fin 4), x₀.ofLp (idx0 k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [idx0, hk0, x₀]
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
        have hprod0 : ∏ l ∈ Finset.univ.erase (0 : Fin 4), x₀.ofLp (idx l) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩) (by simp [hk1, x₀])
        simp [hi0, hprod0]
      · simp [hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBvec₀ : B.vecContract x₀.ofLp = x₀.ofLp := by
    rw [vecContract_cpzIdentityTensor (by decide) (by decide)]
    simp [x₀, dotProduct, Fin.sum_univ_two]
  have hAx₀ : A.homogForm x₀.ofLp = 3 := by
    rw [hAx_formula]; norm_num [x₀]
  have hBx₀ : B.homogForm x₀.ofLp = 1 := by
    rw [homogForm_cpzIdentityTensor (by decide)]; simp [x₀, dotProduct, Fin.sum_univ_two]
  have hray₀ : rayleigh A B x₀.ofLp = 3 := by rw [rayleigh_def, hAx₀, hBx₀, div_one]
  have hnot_sol : ¬ IsTEiCPSolution A B (rayleigh A B x₀.ofLp) x₀.ofLp := by
    intro hsol
    have h1 := hsol.dual_nonneg 1
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hray₀, hBvec₀, hAvec₀] at h1
    norm_num [x₀] at h1
  have h1 := rayleigh_spg1_global_convergence (by decide) hA_symm hB_symm hB_sc
    (ρ := 1 / 2) (β_min := 1 / 4) (β_max := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx₀_mem (β₀ := 1 / 4) (by constructor <;> norm_num)
  have h2 := rayleigh_spg2_global_convergence (by decide) hA_symm hB_symm hB_sc
    (ρ := 1 / 2) (β_min := 1 / 4) (β_max := 1) (by norm_num) (by norm_num) (by norm_num)
    hx₀_mem (β₀ := 1 / 4) (by constructor <;> norm_num)
  have h3 := logMerit_spg1_global_convergence (by decide) hA_symm hB_symm hA_sc hB_sc
    (ρ := 1 / 2) (β_min := 1 / 4) (β_max := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx₀_mem (β₀ := 1 / 4) (by constructor <;> norm_num)
  have h4 := logMerit_spg2_global_convergence (by decide) hA_symm hB_symm hA_sc hB_sc
    (ρ := 1 / 2) (β_min := 1 / 4) (β_max := 1) (by norm_num) (by norm_num) (by norm_num)
    hx₀_mem (β₀ := 1 / 4) (by constructor <;> norm_num)
  obtain ⟨x₁, _, φ₁, hφ₁, hlim₁⟩ := h1.2.2
  obtain ⟨hx₁_mem, hx₁_sol, hlam₁_mem, _⟩ := h1.2.1 hφ₁ hlim₁
  obtain ⟨x₂, _, φ₂, hφ₂, hlim₂⟩ := h2.2.2
  obtain ⟨hx₂_mem, hx₂_sol, hlam₂_mem, _⟩ := h2.2.1 hφ₂ hlim₂
  obtain ⟨x₃, _, φ₃, hφ₃, hlim₃⟩ := h3.2.2
  obtain ⟨hx₃_mem, hx₃_sol, hlam₃_mem, _⟩ := h3.2.1 hφ₃ hlim₃
  obtain ⟨x₄, _, φ₄, hφ₄, hlim₄⟩ := h4.2.2
  obtain ⟨hx₄_mem, hx₄_sol, hlam₄_mem, _⟩ := h4.2.1 hφ₄ hlim₄
  exact ⟨A, B, x₀, hA_symm, hA_ndiag, hA_sc, hB_symm, hB_pd, hx₀_mem, hnot_sol,
    ⟨x₁, x₂, x₃, x₄, hx₁_mem, hx₂_mem, hx₃_mem, hx₄_mem,
      hx₁_sol, hx₂_sol, hx₃_sol, hx₄_sol,
      hlam₁_mem, hlam₂_mem, hlam₃_mem, hlam₄_mem⟩⟩

end Witness

end Papers.arxiv_1601_01738
