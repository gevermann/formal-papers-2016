module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyuan Chen, Feng Zhou, "Isolated
   singularities of positive solutions for Choquard equations in sublinear case",
   arXiv:1610.09062, https://arxiv.org/abs/1610.09062. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_09062.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Papers.arxiv_1610_09062.Nonexistence
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz Potential Expansion and Exterior Helmholtz Decay Helpers

This module formalizes the exterior Riesz-potential expansion and exterior linear Helmholtz
asymptotics needed for the fine infinity decay of minimal singular solutions in Huyuan Chen and
Feng Zhou, *"Isolated singularities of positive solutions for Choquard equations in sublinear
case"*, `arXiv:1610.09062`, in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `rieszPotentialReal_sub_integral_norm_rpow_le`: quantitative leading-order expansion
  `|I_α[f](x) - (∫ f) ‖x‖^{α - N}| ≤ c₁₀ ‖x‖^{-(N - α + γ)}` for integrable nonnegative `f` with
  `f(x) ≤ f_inf ‖x‖^{-β}` (`β > N`) and `γ = (β - N) / (1 + β - N)`.
* `liminf_norm_rpow_mul_of_exterior_helmholtz_ge`,
  `limsup_norm_rpow_mul_of_exterior_helmholtz_le`: one-sided exterior comparison bounds for
  `-Δ u + μ u` with power-law lower/upper remainder terms.
* `tendsto_norm_rpow_mul_of_exterior_helmholtz`: exact exterior asymptotic
  `u(x) ‖x‖^σ → ν / μ` for solutions of `-Δ u + μ u = ν |x|^{-σ}` vanishing at infinity.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.3 (Proposition 3.1, Eqs. (3.15)–(3.16)):
  `rieszPotentialReal_sub_integral_norm_rpow_le`.
* Section 3.3 (Lemma 3.3, citing Marcus–Véron [MV, Lemma 6.7]):
  `tendsto_norm_rpow_mul_of_exterior_helmholtz` (with one-sided forms
  `liminf_norm_rpow_mul_of_exterior_helmholtz_ge` and
  `limsup_norm_rpow_mul_of_exterior_helmholtz_le` used in Eq. (1.12)).
-/

public section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set Topology

section RieszExpansion

/-- Exact exterior integral of `‖y‖ ^ s` over `(closedBall 0 R)ᶜ` in `ℝ^N` for `N ≥ 1`, `R > 0`,
and `s < -N`. -/
private lemma integral_compl_closedBall_norm_rpow {N : ℕ} (hN : 1 ≤ N) {R s : ℝ}
    (hR : 0 < R) (hs : s < -(N : ℝ)) :
    ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, ‖y‖ ^ s =
      (N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        (R ^ ((N : ℝ) + s) / (-((N : ℝ) + s))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simpa [finrank_euclideanSpace_fin] using (by omega : 0 < N))
  set f : ℝ → ℝ := (Ioi R).indicator fun r ↦ r ^ s
  have hind : (fun y : EuclideanSpace ℝ (Fin N) ↦ f ‖y‖) =
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ.indicator (fun y ↦ ‖y‖ ^ s) := by
    funext y
    simp only [f, indicator, mem_Ioi, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl, ← hind,
    MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have heq : EqOn (fun r : ℝ ↦ r ^ (N - 1) * f r)
      ((Ioi R).indicator fun r ↦ r ^ ((N : ℝ) - 1 + s)) (Ioi 0) := by
    intro r hr
    by_cases h : R < r
    · simp only [f, indicator_of_mem (mem_Ioi.mpr h)]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hr]
    · simp [f, h]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right hR.le, integral_Ioi_rpow_of_lt (by linarith) hR,
    show (N : ℝ) - 1 + s + 1 = (N : ℝ) + s by ring, neg_div, div_neg]

/-- Mean Value Theorem estimates for `(1 + t) ^ (-s)` and `(1 - t) ^ (-s)` on `[0, 1 / 2]` when
`s > 0`. -/
private lemma rpow_one_pm_bounds {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    1 - (s * 2 ^ (s + 1)) * t ≤ (1 + t) ^ (-s) ∧
      (1 - t) ^ (-s) ≤ 1 + (s * 2 ^ (s + 1)) * t := by
  let c : ℝ := s * 2 ^ (s + 1)
  have h1 : 1 - c * t ≤ (1 + t) ^ (-s) := by
    let g : ℝ → ℝ := fun u ↦ (1 + u) ^ (-s)
    have hderiv : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (-s * (1 + u) ^ (-s - 1)) u := fun u hu ↦ by
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hd := (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hu1.ne')).comp u
        ((hasDerivAt_id u).const_add 1)
      simpa only [g, Function.comp_def, id, mul_one] using hd
    have hnorm : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖deriv g u‖ ≤ c := fun u hu ↦ by
      have hu1 : 1 ≤ 1 + u := by linarith [hu.1]
      rw [(hderiv u hu).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hrp1 : (1 + u) ^ (-s - 1) ≤ (1 : ℝ) :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
      have hpow2 : (1 : ℝ) ≤ 2 ^ (s + 1) := Real.one_le_rpow (by norm_num) (by linarith)
      calc s * (1 + u) ^ (-s - 1) ≤ s * 1 := mul_le_mul_of_nonneg_left hrp1 hs.le
        _ ≤ s * 2 ^ (s + 1) := mul_le_mul_of_nonneg_left hpow2 hs.le
    have hmv := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hderiv u hu).differentiableAt) hnorm (⟨le_rfl, by norm_num⟩) ⟨ht0, ht1⟩
    simp only [g, add_zero, Real.one_rpow, Real.norm_eq_abs, sub_zero,
      abs_of_nonneg ht0] at hmv
    linarith [(abs_le.mp hmv).1]
  have h2 : (1 - t) ^ (-s) ≤ 1 + c * t := by
    let g : ℝ → ℝ := fun u ↦ (1 - u) ^ (-s)
    have hderiv : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (s * (1 - u) ^ (-s - 1)) u := fun u hu ↦ by
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have hd := (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hu1.ne')).comp u
        ((hasDerivAt_id u).const_sub 1)
      have hd' : HasDerivAt g (s * (1 - u) ^ (-s - 1)) u := by
        simpa only [g, Function.comp_def, id,
          show -s * (1 - u) ^ (-s - 1) * (-1) = s * (1 - u) ^ (-s - 1) by ring] using hd
      exact hd'
    have hnorm : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖deriv g u‖ ≤ c := fun u hu ↦ by
      have hu1 : 1 / 2 ≤ 1 - u := by linarith [hu.2]
      rw [(hderiv u hu).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hrp : (1 - u) ^ (-s - 1) ≤ (1 / 2 : ℝ) ^ (-s - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hu1 (by linarith)
      have heq2 : (1 / 2 : ℝ) ^ (-s - 1) = 2 ^ (s + 1) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        congr 1; ring
      rw [heq2] at hrp
      exact mul_le_mul_of_nonneg_left hrp hs.le
    have hmv := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hderiv u hu).differentiableAt) hnorm (⟨le_rfl, by norm_num⟩) ⟨ht0, ht1⟩
    simp only [g, sub_zero, Real.one_rpow, Real.norm_eq_abs, abs_of_nonneg ht0] at hmv
    linarith [(abs_le.mp hmv).2]
  exact ⟨h1, h2⟩

/-- Pointwise Riesz integrability at `x` for `f ∈ L¹(ℝ^N)` satisfying `0 ≤ f` a.e. and
`f(y) ≤ f_inf ‖y‖ ^ (-β)` for `‖y‖ > r₀`, whenever `‖x‖ / 2 ≥ max r₀ 1`. -/
private lemma isRieszIntegrableAt_of_integrable_far {N : ℕ} {α β r₀ f_inf : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ : 0 ≤ β)
    (hf_inf : 0 ≤ f_inf) (hf_nn : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ f y)
    (hf_int : Integrable f volume)
    (hf_far : ∀ y : EuclideanSpace ℝ (Fin N), r₀ < ‖y‖ → f y ≤ f_inf * ‖y‖ ^ (-β))
    {x : EuclideanSpace ℝ (Fin N)} (hx : max r₀ 1 ≤ ‖x‖ / 2) :
    IsRieszIntegrableAt α f x := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have hx_pos : 0 < ‖x‖ := by linarith [le_max_right r₀ 1]
  have hx_half_pos : 0 < ‖x‖ / 2 := half_pos hx_pos
  have hr₀_le : r₀ ≤ ‖x‖ / 2 := (le_max_left r₀ 1).trans hx
  let M : ℝ := f_inf * (‖x‖ / 2) ^ (-β)
  have hM_nn : 0 ≤ M := mul_nonneg hf_inf (Real.rpow_nonneg hx_half_pos.le _)
  rw [isRieszIntegrableAt_iff]
  have hk_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) volume :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * f y) (ball x (‖x‖ / 2)) volume := by
    have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
      (s := α - (N : ℝ)) (by rw [hfin]; linarith) x (R := ‖x‖ / 2)
    refine (hint_k.mul_const M).mono'
      (hk_meas.restrict.mul hf_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hf_nn] with y hy hy0
    have hxy : ‖y - x‖ < ‖x‖ / 2 := mem_ball_iff_norm.mp hy
    rw [norm_sub_rev] at hxy
    have hy_gt : ‖x‖ / 2 < ‖y‖ := by
      have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
    have hy_far : f y ≤ M :=
      (hf_far y (by linarith)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx_half_pos hy_gt.le (by linarith)) hf_inf)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg hy0]
    exact mul_le_mul_of_nonneg_left hy_far (Real.rpow_nonneg (norm_nonneg _) _)
  have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * f y) (ball x (‖x‖ / 2))ᶜ volume := by
    refine (hf_int.integrableOn.norm.const_mul ((‖x‖ / 2) ^ (α - (N : ℝ)))).mono'
      (hk_meas.restrict.mul hf_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have h := hy; rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at h
      rwa [norm_sub_rev] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx_half_pos hxy_ge (by linarith)) (abs_nonneg _)
  rw [← integrableOn_univ, ← union_compl_self (ball x (‖x‖ / 2))]
  exact h1.union h2

/-- Quantitative leading-order asymptotic expansion of `I_α[f](x)` (Proposition 3.1):
when `3 ≤ N`, `α ∈ (0, N)`, `β > N`, `f ∈ L¹(ℝ^N)` is a.e. nonnegative and satisfies
`f(x) ≤ f_inf ‖x‖^{-β}` for `‖x‖ > r₀`, then for sufficiently large `‖x‖` we have
`|I_α[f](x) - (∫ f) ‖x‖^{α - N}| ≤ c₁₀ ‖x‖^{-(N - α + γ)}` where
`γ = (β - N) / (1 + β - N)`. -/
theorem rieszPotentialReal_sub_integral_norm_rpow_le {N : ℕ} {α β r₀ f_inf : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hβ : (N : ℝ) < β) (hr₀ : 0 < r₀) (hf_inf : 0 ≤ f_inf)
    (hf_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ f x)
    (hf_int : Integrable f volume)
    (hf_far : ∀ x : EuclideanSpace ℝ (Fin N), r₀ < ‖x‖ → f x ≤ f_inf * ‖x‖ ^ (-β)) :
    ∃ R ≥ max r₀ 1, ∃ c₁₀ > 0, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ →
      IsRieszIntegrableAt α f x ∧
        |rieszPotentialReal α f x - (∫ y, f y) * ‖x‖ ^ (α - (N : ℝ))| ≤
          c₁₀ * ‖x‖ ^ (-((N : ℝ) - α + (β - (N : ℝ)) / (1 + β - (N : ℝ)))) := by
  have h1N : 1 ≤ N := by omega
  set δ : ℝ := β - (N : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hβ
  set γ : ℝ := δ / (1 + δ)
  have hγ_pos : 0 < γ := div_pos hδ (by linarith)
  have hγ_lt : γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1γ_exp : (1 - γ) * ((N : ℝ) - β) = -γ := by
    simp only [γ, δ]
    field_simp [(by linarith : 1 + (β - (N : ℝ)) ≠ 0)]
    ring
  have hαβ_le : α - β ≤ -((N : ℝ) - α + γ) := by
    have hγ_le_δ : γ ≤ δ := div_le_self hδ.le (by linarith)
    linarith
  set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := TauCeti.volume_real_unitBall_pos N
  set s : ℝ := (N : ℝ) - α
  have hs : 0 < s := sub_pos.mpr hαN
  set c₁₁ : ℝ := s * 2 ^ (s + 1)
  set c₁₂ : ℝ := (N : ℝ) * V₁ / δ
  set C₂ : ℝ := f_inf * (2 : ℝ) ^ β * ((N : ℝ) * V₁ / (α * (2 : ℝ) ^ α))
  set M_int : ℝ := ∫ y, f y
  have hM_int_nn : 0 ≤ M_int := integral_nonneg_of_ae hf_nn
  set c₁₀ : ℝ := c₁₁ * M_int + f_inf * c₁₂ + C₂ + (2 : ℝ) ^ s * (f_inf * c₁₂) + 1
  have hc₁₀ : 0 < c₁₀ := by positivity
  set R_a : ℝ := (max r₀ 1) ^ (1 / (1 - γ))
  set R_b : ℝ := (2 : ℝ) ^ (1 / γ)
  set R : ℝ := max (2 * max r₀ 1) (max R_a R_b)
  have hR_ge_max : max r₀ 1 ≤ R :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
  refine ⟨R, hR_ge_max, c₁₀, hc₁₀, fun x hx ↦ ?_⟩
  have hx_2m : 2 * max r₀ 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx_a : R_a ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx_b : R_b ≤ ‖x‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx_ge1 : 1 ≤ ‖x‖ := (le_max_right r₀ 1).trans (hR_ge_max.trans hx)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx_ge1
  have hriesz : IsRieszIntegrableAt α f x :=
    isRieszIntegrableAt_of_integrable_far hα₀ hαN (by linarith) hf_inf hf_nn hf_int hf_far
      (by linarith)
  refine ⟨hriesz, ?_⟩
  set R_x : ℝ := ‖x‖ ^ (1 - γ)
  have hRx_pos : 0 < R_x := Real.rpow_pos_of_pos hx_pos _
  have hRx_ge_max : max r₀ 1 ≤ R_x := by
    have hp := Real.rpow_le_rpow (by positivity) hx_a h1γ_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1γ_pos.ne', Real.rpow_one] at hp
  have hr₀_le_Rx : r₀ ≤ R_x := (le_max_left r₀ 1).trans hRx_ge_max
  have hRx_le_half : R_x ≤ ‖x‖ / 2 := by
    have hpow2 : 2 ≤ ‖x‖ ^ γ := by
      have hp := Real.rpow_le_rpow (by positivity) hx_b hγ_pos.le
      rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hp
    calc R_x = ‖x‖ ^ (1 : ℝ) * (‖x‖ ^ γ)⁻¹ := by
          rw [show R_x = ‖x‖ ^ (1 + -γ) by simp only [R_x]; ring_nf, Real.rpow_add hx_pos,
            Real.rpow_neg hx_pos.le]
      _ ≤ ‖x‖ * (2 : ℝ)⁻¹ := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_two hpow2) hx_pos.le
      _ = ‖x‖ / 2 := by ring
  let B : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R_x
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) := B
  let S₂ : Set (EuclideanSpace ℝ (Fin N)) := Bᶜ ∩ ball x (‖x‖ / 2)
  let S₃ : Set (EuclideanSpace ℝ (Fin N)) := Bᶜ \ ball x (‖x‖ / 2)
  have hS₁_m : MeasurableSet S₁ := measurableSet_closedBall
  have hS₂_m : MeasurableSet S₂ := measurableSet_closedBall.compl.inter measurableSet_ball
  have hS₃_m : MeasurableSet S₃ := measurableSet_closedBall.compl.diff measurableSet_ball
  have hdisj12 : Disjoint S₁ S₂ := disjoint_compl_right.mono_right Set.inter_subset_left
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Set.disjoint_union_left]
    exact ⟨disjoint_compl_right.mono_right Set.sdiff_subset,
      Set.disjoint_left.mpr fun _ h2 h3 ↦ h3.2 h2.2⟩
  have huniv : (S₁ ∪ S₂) ∪ S₃ = univ := by
    ext y
    by_cases hyB : y ∈ B <;> by_cases hyb : y ∈ ball x (‖x‖ / 2) <;> simp [S₁, S₂, S₃, hyB, hyb]
  have hint_x : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * f y) volume := (isRieszIntegrableAt_iff α f x).mp hriesz
  have hsplit : rieszPotentialReal α f x =
      (∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) +
      (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y) +
      (∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y) := by
    rw [rieszPotentialReal_def, ← setIntegral_univ, ← huniv,
      setIntegral_union hdisj123 hS₃_m hint_x.integrableOn hint_x.integrableOn,
      setIntegral_union hdisj12 hS₂_m hint_x.integrableOn hint_x.integrableOn]
  have htail_f : ∫ y in Bᶜ, f y ≤ f_inf * c₁₂ * ‖x‖ ^ (-γ) := by
    have hdom_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ f_inf * ‖y‖ ^ (-β))
        Bᶜ volume := by
      have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
      exact ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin N)) (mu := volume) (R := R_x) hRx_pos).mpr
        (by simp; linarith)).const_mul f_inf
    have hae_Bc : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict Bᶜ,
        f y ≤ f_inf * ‖y‖ ^ (-β) := by
      filter_upwards [ae_restrict_mem hS₁_m.compl] with y hy
      have hy_gt : R_x < ‖y‖ := by simpa [B, mem_closedBall_zero_iff, not_le] using hy
      exact hf_far y (lt_of_le_of_lt hr₀_le_Rx hy_gt)
    have hmono := setIntegral_mono_ae_restrict hf_int.integrableOn hdom_int hae_Bc
    rw [integral_const_mul, integral_compl_closedBall_norm_rpow h1N hRx_pos (by linarith)] at hmono
    have hRx_pow : R_x ^ ((N : ℝ) + -β) = ‖x‖ ^ (-γ) := by
      rw [show R_x = ‖x‖ ^ (1 - γ) from rfl, ← Real.rpow_mul hx_pos.le,
        show (1 - γ) * ((N : ℝ) + -β) = (1 - γ) * ((N : ℝ) - β) by ring, h1γ_exp]
    rw [hRx_pow] at hmono
    have heq : f_inf * ((N : ℝ) * V₁ * (‖x‖ ^ (-γ) / -((N : ℝ) + -β))) =
        f_inf * c₁₂ * ‖x‖ ^ (-γ) := by
      have hneg : -((N : ℝ) + -β) = δ := by simp only [δ]; ring
      rw [hneg]; simp only [c₁₂, V₁]; ring
    linarith
  have hS₁_int : ∫ y in S₁, f y ≤ M_int :=
    setIntegral_le_integral hf_int hf_nn
  have hS₁_sub : |(∫ y in S₁, f y) - M_int| ≤ f_inf * c₁₂ * ‖x‖ ^ (-γ) := by
    have hsum := integral_add_compl hS₁_m hf_int
    have hnn_Bc : 0 ≤ ∫ y in Bᶜ, f y := setIntegral_nonneg_of_ae hf_nn
    have hdiff : (∫ y in S₁, f y) - M_int = -(∫ y in Bᶜ, f y) := by
      simp only [M_int, S₁] at hsum ⊢; linarith
    rw [hdiff, abs_neg, abs_of_nonneg hnn_Bc]
    exact htail_f
  have h_part1a : |(∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) -
      (∫ y in S₁, f y) * ‖x‖ ^ (α - (N : ℝ))| ≤
      (c₁₁ * M_int) * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
    set t : ℝ := R_x / ‖x‖
    have ht0 : 0 ≤ t := div_nonneg hRx_pos.le hx_pos.le
    have ht1 : t ≤ 1 / 2 := (div_le_iff₀ hx_pos).mpr (by linarith)
    obtain ⟨hmv1, hmv2⟩ := rpow_one_pm_bounds hs ht0 ht1
    have hkernel_bd : ∀ y ∈ S₁,
        (1 - c₁₁ * t) * ‖x‖ ^ (α - (N : ℝ)) ≤ ‖x - y‖ ^ (α - (N : ℝ)) ∧
          ‖x - y‖ ^ (α - (N : ℝ)) ≤ (1 + c₁₁ * t) * ‖x‖ ^ (α - (N : ℝ)) := fun y hy ↦ by
      have hy_le : ‖y‖ ≤ R_x := mem_closedBall_zero_iff.mp hy
      have hxy_low : ‖x‖ * (1 - t) ≤ ‖x - y‖ := by
        have htri := norm_sub_norm_le x y
        have hxt : ‖x‖ * (1 - t) = ‖x‖ - R_x := by
          simp only [t]; field_simp [hx_pos.ne']
        linarith
      have hxy_high : ‖x - y‖ ≤ ‖x‖ * (1 + t) := by
        have hxt : ‖x‖ * (1 + t) = ‖x‖ + R_x := by
          simp only [t]; field_simp [hx_pos.ne']
        linarith [norm_sub_le x y]
      have hlow_pos : 0 < ‖x‖ * (1 - t) := mul_pos hx_pos (by linarith)
      have h_upper : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (‖x‖ * (1 - t)) ^ (α - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hlow_pos hxy_low (by linarith)
      have h_lower : (‖x‖ * (1 + t)) ^ (α - (N : ℝ)) ≤ ‖x - y‖ ^ (α - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hlow_pos hxy_low) hxy_high (by linarith)
      rw [Real.mul_rpow hx_pos.le (by linarith), show α - (N : ℝ) = -s by simp [s]] at h_upper
      rw [Real.mul_rpow hx_pos.le (by linarith), show α - (N : ℝ) = -s by simp [s]] at h_lower
      have h_low' : (1 - c₁₁ * t) * ‖x‖ ^ (-s) ≤ ‖x‖ ^ (-s) * (1 + t) ^ (-s) := by
        rw [mul_comm (‖x‖ ^ (-s))]
        exact mul_le_mul_of_nonneg_right hmv1 (Real.rpow_nonneg hx_pos.le _)
      have h_high' : ‖x‖ ^ (-s) * (1 - t) ^ (-s) ≤ (1 + c₁₁ * t) * ‖x‖ ^ (-s) := by
        rw [mul_comm (‖x‖ ^ (-s))]
        exact mul_le_mul_of_nonneg_right hmv2 (Real.rpow_nonneg hx_pos.le _)
      simp only [show -s = α - (N : ℝ) by simp [s]] at h_low' h_high' h_lower h_upper
      exact ⟨h_low'.trans h_lower, h_upper.trans h_high'⟩
    have hlow_int :
        ((1 - c₁₁ * t) * ‖x‖ ^ (α - (N : ℝ))) * ∫ y in S₁, f y ≤
          ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict (hf_int.integrableOn.const_mul _)
        hint_x.integrableOn ?_
      filter_upwards [ae_restrict_mem hS₁_m, ae_restrict_of_ae hf_nn] with y hy hy0
      exact mul_le_mul_of_nonneg_right (hkernel_bd y hy).1 hy0
    have hhigh_int :
        ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y ≤
          ((1 + c₁₁ * t) * ‖x‖ ^ (α - (N : ℝ))) * ∫ y in S₁, f y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict hint_x.integrableOn
        (hf_int.integrableOn.const_mul _) ?_
      filter_upwards [ae_restrict_mem hS₁_m, ae_restrict_of_ae hf_nn] with y hy hy0
      exact mul_le_mul_of_nonneg_right (hkernel_bd y hy).2 hy0
    have habs : |(∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) -
        (∫ y in S₁, f y) * ‖x‖ ^ (α - (N : ℝ))| ≤
        c₁₁ * t * ‖x‖ ^ (α - (N : ℝ)) * ∫ y in S₁, f y := by
      rw [abs_le]
      constructor <;> linarith
    have ht_pow : t * ‖x‖ ^ (α - (N : ℝ)) = ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
      calc t * ‖x‖ ^ (α - (N : ℝ)) = ‖x‖ ^ (1 - γ) * ‖x‖ ^ (-1 : ℝ) * ‖x‖ ^ (α - (N : ℝ)) := by
            simp only [t, R_x, div_eq_mul_inv, Real.rpow_neg_one]
        _ = ‖x‖ ^ (1 - γ + (-1)) * ‖x‖ ^ (α - (N : ℝ)) := by
            rw [← Real.rpow_add hx_pos]
        _ = ‖x‖ ^ (1 - γ + (-1) + (α - (N : ℝ))) := by
            rw [← Real.rpow_add hx_pos]
        _ = ‖x‖ ^ (-((N : ℝ) - α + γ)) := by congr 1; ring
    calc |(∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) -
            (∫ y in S₁, f y) * ‖x‖ ^ (α - (N : ℝ))|
        ≤ c₁₁ * t * ‖x‖ ^ (α - (N : ℝ)) * ∫ y in S₁, f y := habs
      _ = c₁₁ * (∫ y in S₁, f y) * (t * ‖x‖ ^ (α - (N : ℝ))) := by ring
      _ = c₁₁ * (∫ y in S₁, f y) * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by rw [ht_pow]
      _ ≤ (c₁₁ * M_int) * ‖x‖ ^ (-((N : ℝ) - α + γ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hS₁_int (by positivity))
            (Real.rpow_nonneg hx_pos.le _)
  have h_part1b : |((∫ y in S₁, f y) - M_int) * ‖x‖ ^ (α - (N : ℝ))| ≤
      (f_inf * c₁₂) * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    calc |(∫ y in S₁, f y) - M_int| * ‖x‖ ^ (α - (N : ℝ))
        ≤ (f_inf * c₁₂ * ‖x‖ ^ (-γ)) * ‖x‖ ^ (α - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hS₁_sub (Real.rpow_nonneg hx_pos.le _)
      _ = (f_inf * c₁₂) * (‖x‖ ^ (-γ) * ‖x‖ ^ (α - (N : ℝ))) := by ring
      _ = (f_inf * c₁₂) * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
          rw [← Real.rpow_add hx_pos, show -γ + (α - (N : ℝ)) = -((N : ℝ) - α + γ) by ring]
  have h_part2 : 0 ≤ ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y ∧
      ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y ≤ C₂ * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
    refine ⟨setIntegral_nonneg_of_ae (hf_nn.mono fun _ hy ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy), ?_⟩
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
    have hint_k : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (α - (N : ℝ))) (ball x (‖x‖ / 2)) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
        (by rw [hfin]; linarith) x (R := ‖x‖ / 2)
    have hae_S₂ : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict S₂,
        ‖x - y‖ ^ (α - (N : ℝ)) * f y ≤
          (f_inf * (‖x‖ / 2) ^ (-β)) * ‖x - y‖ ^ (α - (N : ℝ)) := by
      filter_upwards [ae_restrict_mem hS₂_m] with y hy
      have hy_ball : ‖y - x‖ < ‖x‖ / 2 := mem_ball_iff_norm.mp hy.2
      rw [norm_sub_rev] at hy_ball
      have hy_gt : ‖x‖ / 2 < ‖y‖ := by
        have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
      have hy_gt_r₀ : r₀ < ‖y‖ := by linarith
      have hfy := (hf_far y hy_gt_r₀).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hy_gt.le (by linarith)) hf_inf)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hfy (Real.rpow_nonneg (norm_nonneg _) _)
    calc ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y
        ≤ ∫ y in S₂, (f_inf * (‖x‖ / 2) ^ (-β)) * ‖x - y‖ ^ (α - (N : ℝ)) :=
          setIntegral_mono_ae_restrict (hint_x.integrableOn)
            ((hint_k.mono_set Set.inter_subset_right).const_mul _) hae_S₂
      _ = (f_inf * (‖x‖ / 2) ^ (-β)) * ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) :=
          integral_const_mul _ _
      _ ≤ (f_inf * (‖x‖ / 2) ^ (-β)) *
            ∫ y in ball x (‖x‖ / 2), ‖x - y‖ ^ (α - (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_k
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            Set.inter_subset_right.eventuallySubset) (by positivity)
      _ = C₂ * ‖x‖ ^ (α - β) := by
          rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
            (by rw [hfin]; linarith) (half_pos hx_pos).le x, hfin,
            show (N : ℝ) + (α - (N : ℝ)) = α by ring,
            show ‖x‖ / 2 = 2⁻¹ * ‖x‖ by ring,
            Real.mul_rpow (by positivity) hx_pos.le,
            Real.mul_rpow (by positivity) hx_pos.le,
            Real.inv_rpow zero_le_two, Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, neg_neg]
          have hpow_alg : ‖x‖ ^ (-β) * ‖x‖ ^ α = ‖x‖ ^ (α - β) := by
            rw [← Real.rpow_add hx_pos, add_comm, ← sub_eq_add_neg]
          calc f_inf * ((2 : ℝ) ^ β * ‖x‖ ^ (-β)) *
                ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
                  ((2 ^ α)⁻¹ * ‖x‖ ^ α / α))
              = f_inf * (2 : ℝ) ^ β * ((N : ℝ) * V₁ / (α * (2 : ℝ) ^ α)) *
                  (‖x‖ ^ (-β) * ‖x‖ ^ α) := by simp only [V₁]; ring
            _ = C₂ * ‖x‖ ^ (α - β) := by rw [hpow_alg]
      _ ≤ C₂ * ‖x‖ ^ (-((N : ℝ) - α + γ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 hαβ_le) (by positivity)
  have h_part3 : 0 ≤ ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y ∧
      ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y ≤
        ((2 : ℝ) ^ s * (f_inf * c₁₂)) * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
    refine ⟨setIntegral_nonneg_of_ae (hf_nn.mono fun _ hy ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy), ?_⟩
    have hcoeff : (‖x‖ / 2) ^ (α - (N : ℝ)) = (2 : ℝ) ^ s * ‖x‖ ^ (α - (N : ℝ)) := by
      rw [show ‖x‖ / 2 = 2⁻¹ * ‖x‖ by ring, Real.mul_rpow (by positivity) hx_pos.le,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
        show -(α - (N : ℝ)) = s by simp [s]]
    have hae_S₃ : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict S₃,
        ‖x - y‖ ^ (α - (N : ℝ)) * f y ≤ ((2 : ℝ) ^ s * ‖x‖ ^ (α - (N : ℝ))) * f y := by
      filter_upwards [ae_restrict_mem hS₃_m, ae_restrict_of_ae hf_nn] with y hy hy0
      have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have h := hy.2; rw [mem_ball, dist_eq_norm, not_lt] at h; rwa [norm_sub_rev] at h
      have hk : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (‖x‖ / 2) ^ (α - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hxy_ge (by linarith)
      rw [hcoeff] at hk
      exact mul_le_mul_of_nonneg_right hk hy0
    calc ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y
        ≤ ∫ y in S₃, ((2 : ℝ) ^ s * ‖x‖ ^ (α - (N : ℝ))) * f y :=
          setIntegral_mono_ae_restrict hint_x.integrableOn
            ((hf_int.integrableOn).const_mul _) hae_S₃
      _ = ((2 : ℝ) ^ s * ‖x‖ ^ (α - (N : ℝ))) * ∫ y in S₃, f y := integral_const_mul _ _
      _ ≤ ((2 : ℝ) ^ s * ‖x‖ ^ (α - (N : ℝ))) * ∫ y in Bᶜ, f y :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hf_int.integrableOn
            (ae_restrict_of_ae hf_nn) Set.sdiff_subset.eventuallySubset) (by positivity)
      _ ≤ ((2 : ℝ) ^ s * ‖x‖ ^ (α - (N : ℝ))) * (f_inf * c₁₂ * ‖x‖ ^ (-γ)) :=
          mul_le_mul_of_nonneg_left htail_f (by positivity)
      _ = ((2 : ℝ) ^ s * (f_inf * c₁₂)) * (‖x‖ ^ (α - (N : ℝ)) * ‖x‖ ^ (-γ)) := by ring
      _ = ((2 : ℝ) ^ s * (f_inf * c₁₂)) * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
          rw [← Real.rpow_add hx_pos, show α - (N : ℝ) + -γ = -((N : ℝ) - α + γ) by ring]
  have h1_tot : |(∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - M_int * ‖x‖ ^ (α - (N : ℝ))| ≤
      (c₁₁ * M_int + f_inf * c₁₂) * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
    have htri := abs_add_le
      ((∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - (∫ y in S₁, f y) * ‖x‖ ^ (α - (N : ℝ)))
      (((∫ y in S₁, f y) - M_int) * ‖x‖ ^ (α - (N : ℝ)))
    have heq : (∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - (∫ y in S₁, f y) * ‖x‖ ^ (α - (N : ℝ)) +
        ((∫ y in S₁, f y) - M_int) * ‖x‖ ^ (α - (N : ℝ)) =
        (∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - M_int * ‖x‖ ^ (α - (N : ℝ)) := by ring
    rw [heq] at htri
    linarith [h_part1a, h_part1b]
  have hdiff_eq : rieszPotentialReal α f x - M_int * ‖x‖ ^ (α - (N : ℝ)) =
      ((∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - M_int * ‖x‖ ^ (α - (N : ℝ))) +
      (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y) +
      (∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y) := by
    rw [hsplit]; ring
  rw [hdiff_eq]
  have htri1 := abs_add_le
    (((∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - M_int * ‖x‖ ^ (α - (N : ℝ))) +
      (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y))
    (∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y)
  have htri2 := abs_add_le
    ((∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - M_int * ‖x‖ ^ (α - (N : ℝ)))
    (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y)
  rw [abs_of_nonneg h_part3.1] at htri1
  rw [abs_of_nonneg h_part2.1] at htri2
  have h1_le : 0 ≤ ‖x‖ ^ (-((N : ℝ) - α + γ)) := Real.rpow_nonneg hx_pos.le _
  calc |((∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - M_int * ‖x‖ ^ (α - (N : ℝ))) +
          (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y) +
          (∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y)|
      ≤ |(∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * f y) - M_int * ‖x‖ ^ (α - (N : ℝ))| +
          (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * f y) +
          (∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * f y) := by linarith
    _ ≤ (c₁₁ * M_int + f_inf * c₁₂ + C₂ + (2 : ℝ) ^ s * (f_inf * c₁₂)) *
          ‖x‖ ^ (-((N : ℝ) - α + γ)) := by linarith [h1_tot, h_part2.2, h_part3.2]
    _ ≤ c₁₀ * ‖x‖ ^ (-((N : ℝ) - α + γ)) := by
          simp only [c₁₀]; nlinarith [h1_le]
    _ = c₁₀ * ‖x‖ ^ (-((N : ℝ) - α + (β - (N : ℝ)) / (1 + β - (N : ℝ)))) := by
          simp only [γ, δ, add_sub_assoc]

end RieszExpansion

section ExteriorHelmholtzAsymptotics

/-- General one-sided lower bound for `-Δ u + μ u ≥ ν ‖x‖^{-σ} - C ‖x‖^{-τ}` without sign
restriction on `ν`. -/
private lemma liminf_norm_rpow_mul_of_exterior_helmholtz_ge_aux {N : ℕ} {μ ν σ τ r C : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hσ : 0 < σ) (hστ : σ < τ)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hu_cont : ContinuousOn u {x | r ≤ ‖x‖})
    (hu_cd : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ → ContDiffAt ℝ 2 u x)
    (hineq : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ →
      ν * ‖x‖ ^ (-σ) - C * ‖x‖ ^ (-τ) ≤ -Δ u x + μ * u x)
    (hu_tend : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) :
    ∀ ε > 0, ∃ R ≥ r, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → ν / μ - ε ≤ u x * ‖x‖ ^ σ := by
  intro ε hε
  set A : ℝ := ν / μ - ε / 2
  set σ' : ℝ := σ + 1
  have hσ' : 0 < σ' := by linarith
  set K_A : ℝ := |A * ((-σ) * (-σ + (N : ℝ) - 2))|
  set K_B : ℝ := |(-σ') * (-σ' + (N : ℝ) - 2)|
  set B₁ : ℝ := max (4 * K_A / (μ * ε)) (K_B / μ)
  have hB₁_nn : 0 ≤ B₁ := le_max_of_le_right (div_nonneg (abs_nonneg _) hμ.le)
  set R_sq : ℝ := Real.sqrt B₁ + 1
  have hR_sq_ge1 : 1 ≤ R_sq := by linarith [Real.sqrt_nonneg B₁]
  have hB₁_le_sq : B₁ ≤ R_sq ^ 2 := by
    calc B₁ = Real.sqrt B₁ ^ 2 := (Real.sq_sqrt hB₁_nn).symm
      _ ≤ (Real.sqrt B₁ + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg B₁]
  have hτσ : 0 < τ - σ := sub_pos.mpr hστ
  set R_pow : ℝ := (4 * C / (μ * ε) + 1) ^ (1 / (τ - σ))
  have hR_pow_ge1 : 1 ≤ R_pow := Real.one_le_rpow
    (by linarith [show 0 ≤ 4 * C / (μ * ε) from by positivity]) (by positivity)
  set R₀ : ℝ := max (r + 1) (max R_sq R_pow)
  have hR₀_gt_r : r < R₀ := by linarith [le_max_left (r + 1) (max R_sq R_pow)]
  have hR₀_ge1 : 1 ≤ R₀ := le_trans hR_sq_ge1 ((le_max_left _ _).trans (le_max_right _ _))
  have hR₀_pos : 0 < R₀ := by positivity
  have hsub_sph : sphere (0 : EuclideanSpace ℝ (Fin N)) R₀ ⊆ {x | r ≤ ‖x‖} := fun y hy ↦ by
    rw [mem_sphere_iff_norm, sub_zero] at hy
    change r ≤ ‖y‖
    exact hy ▸ hR₀_gt_r.le
  obtain ⟨M_bd, hM_bd⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) R₀).exists_bound_of_continuousOn
      (hu_cont.mono hsub_sph)
  set M₀ : ℝ := max M_bd 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  set C₁ : ℝ := (|A| * R₀ ^ (-σ) + M₀) * R₀ ^ σ'
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ A * ‖y‖ ^ (-σ) - C₁ * ‖y‖ ^ (-σ')
  have hv_cont : ContinuousOn v {x | R₀ ≤ ‖x‖} := fun x hx ↦ by
    have hx_le : R₀ ≤ ‖x‖ := hx
    have hx_ne : ‖x‖ ≠ 0 := (lt_of_lt_of_le hR₀_pos hx_le).ne'
    exact ((continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
      (Or.inl hx_ne))).sub (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
      (Or.inl hx_ne)))).continuousWithinAt
  have hv_cd : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ → ContDiffAt ℝ 2 v x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (contDiffAt_const.mul ((contDiffAt_norm ℝ hx_ne).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hx_ne))).sub
      (contDiffAt_const.mul ((contDiffAt_norm ℝ hx_ne).rpow_const_of_ne
        (norm_ne_zero_iff.mpr hx_ne)))
  have hv_ineq : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ →
      -Δ v x + μ * v x ≤ -Δ u x + μ * u x := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hcd1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ A * ‖y‖ ^ (-σ)) x :=
      contDiffAt_const.mul ((contDiffAt_norm ℝ hx_ne).rpow_const_of_ne
        (norm_ne_zero_iff.mpr hx_ne))
    have hcd2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ C₁ * ‖y‖ ^ (-σ')) x :=
      contDiffAt_const.mul ((contDiffAt_norm ℝ hx_ne).rpow_const_of_ne
        (norm_ne_zero_iff.mpr hx_ne))
    have hΔ1 : Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ A * ‖y‖ ^ (-σ)) x =
        A * ((-σ) * (-σ + (N : ℝ) - 2) * ‖x‖ ^ (-σ - 2)) := by
      have hsmul : Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ A * ‖y‖ ^ (-σ)) x =
          A • Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (-σ)) x :=
        laplacian_smul A ((contDiffAt_norm ℝ hx_ne).rpow_const_of_ne
          (norm_ne_zero_iff.mpr hx_ne))
      rw [hsmul, TauCeti.laplacian_norm_rpow_of_ne (-σ) hx_ne, finrank_euclideanSpace_fin,
        smul_eq_mul]
    have hΔ2 : Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ C₁ * ‖y‖ ^ (-σ')) x =
        C₁ * ((-σ') * (-σ' + (N : ℝ) - 2) * ‖x‖ ^ (-σ' - 2)) := by
      have hsmul : Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ C₁ * ‖y‖ ^ (-σ')) x =
          C₁ • Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (-σ')) x :=
        laplacian_smul C₁ ((contDiffAt_norm ℝ hx_ne).rpow_const_of_ne
          (norm_ne_zero_iff.mpr hx_ne))
      rw [hsmul, TauCeti.laplacian_norm_rpow_of_ne (-σ') hx_ne, finrank_euclideanSpace_fin,
        smul_eq_mul]
    have hx_sq : B₁ ≤ ‖x‖ ^ 2 := hB₁_le_sq.trans
      (sq_le_sq' (by linarith) ((le_max_left _ _).trans ((le_max_right _ _).trans hx.le)))
    have hKA_bd : K_A * ‖x‖ ^ (-2 : ℝ) ≤ μ * ε / 4 := by
      have h1 : 4 * K_A / (μ * ε) ≤ ‖x‖ ^ 2 := (le_max_left _ _).trans hx_sq
      have h2 : K_A ≤ (μ * ε / 4) * ‖x‖ ^ 2 := by
        have h' := (div_le_iff₀ (mul_pos hμ hε)).mp h1
        linarith
      calc K_A * ‖x‖ ^ (-2 : ℝ) ≤ ((μ * ε / 4) * ‖x‖ ^ 2) * ‖x‖ ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
        _ = μ * ε / 4 := by
            rw [mul_assoc, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx_pos]; simp
    have hKB_bd : K_B * ‖x‖ ^ (-2 : ℝ) ≤ μ := by
      have h1 : K_B / μ ≤ ‖x‖ ^ 2 := (le_max_right _ _).trans hx_sq
      have h2 : K_B ≤ μ * ‖x‖ ^ 2 := ((div_le_iff₀ hμ).mp h1).trans_eq (mul_comm _ _)
      calc K_B * ‖x‖ ^ (-2 : ℝ) ≤ (μ * ‖x‖ ^ 2) * ‖x‖ ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
        _ = μ := by
            rw [mul_assoc, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx_pos]; simp
    have hC_bd : C * ‖x‖ ^ (-τ) ≤ (μ * ε / 4) * ‖x‖ ^ (-σ) := by
      have hx_pow : R_pow ≤ ‖x‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hx.le)
      have hp := Real.rpow_le_rpow (by positivity) hx_pow (sub_pos.mpr hστ).le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hστ).ne',
        Real.rpow_one] at hp
      have h1 : 4 * C / (μ * ε) ≤ ‖x‖ ^ (τ - σ) := by linarith
      have h2 : C ≤ (μ * ε / 4) * ‖x‖ ^ (τ - σ) := by
        have h' := (div_le_iff₀ (mul_pos hμ hε)).mp h1; linarith
      calc C * ‖x‖ ^ (-τ) ≤ ((μ * ε / 4) * ‖x‖ ^ (τ - σ)) * ‖x‖ ^ (-τ) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
        _ = (μ * ε / 4) * (‖x‖ ^ (τ - σ) * ‖x‖ ^ (-τ)) := by ring
        _ = (μ * ε / 4) * ‖x‖ ^ (-σ) := by
            rw [← Real.rpow_add hx_pos, show τ - σ + -τ = -σ by ring]
    have hpow_σ : ‖x‖ ^ (-σ - 2) = ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-σ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hpow_σ' : ‖x‖ ^ (-σ' - 2) = ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-σ') := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hterm1 : -Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ A * ‖y‖ ^ (-σ)) x +
        μ * (A * ‖x‖ ^ (-σ)) ≤ ν * ‖x‖ ^ (-σ) - C * ‖x‖ ^ (-τ) := by
      rw [hΔ1, hpow_σ]
      have hKA_neg : -(A * ((-σ) * (-σ + (N : ℝ) - 2))) ≤ K_A := neg_le_abs _
      have hstep : -(A * ((-σ) * (-σ + (N : ℝ) - 2))) * ‖x‖ ^ (-2 : ℝ) ≤ μ * ε / 4 :=
        (mul_le_mul_of_nonneg_right hKA_neg (Real.rpow_nonneg hx_pos.le _)).trans hKA_bd
      have hlin : -(A * ((-σ) * (-σ + (N : ℝ) - 2))) * ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-σ) +
          μ * (A * ‖x‖ ^ (-σ)) ≤ (ν - μ * ε / 4) * ‖x‖ ^ (-σ) := by
        have hμA : μ * A = ν - μ * ε / 2 := by simp only [A]; field_simp [hμ.ne']
        nlinarith [Real.rpow_nonneg hx_pos.le (-σ)]
      calc -(A * ((-σ) * (-σ + (N : ℝ) - 2) * (‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-σ)))) +
            μ * (A * ‖x‖ ^ (-σ))
          = -(A * ((-σ) * (-σ + (N : ℝ) - 2))) * ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-σ) +
              μ * (A * ‖x‖ ^ (-σ)) := by ring
        _ ≤ (ν - μ * ε / 4) * ‖x‖ ^ (-σ) := hlin
        _ = ν * ‖x‖ ^ (-σ) - (μ * ε / 4) * ‖x‖ ^ (-σ) := by ring
        _ ≤ ν * ‖x‖ ^ (-σ) - C * ‖x‖ ^ (-τ) := by linarith
    have hterm2 : 0 ≤ -Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ C₁ * ‖y‖ ^ (-σ')) x +
        μ * (C₁ * ‖x‖ ^ (-σ')) := by
      rw [hΔ2, hpow_σ']
      have hKB_le : (-σ') * (-σ' + (N : ℝ) - 2) ≤ K_B := le_abs_self _
      have hstep : ((-σ') * (-σ' + (N : ℝ) - 2)) * ‖x‖ ^ (-2 : ℝ) ≤ μ :=
        (mul_le_mul_of_nonneg_right hKB_le (Real.rpow_nonneg hx_pos.le _)).trans hKB_bd
      have hpos_coeff : 0 ≤ μ - ((-σ') * (-σ' + (N : ℝ) - 2)) * ‖x‖ ^ (-2 : ℝ) := by linarith
      calc 0 ≤ C₁ * (μ - ((-σ') * (-σ' + (N : ℝ) - 2)) * ‖x‖ ^ (-2 : ℝ)) * ‖x‖ ^ (-σ') :=
            mul_nonneg (mul_nonneg hC₁_nn hpos_coeff) (Real.rpow_nonneg hx_pos.le _)
        _ = -(C₁ * ((-σ') * (-σ' + (N : ℝ) - 2) * (‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-σ')))) +
              μ * (C₁ * ‖x‖ ^ (-σ')) := by ring
    have hv_lap : Δ v x = Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ A * ‖y‖ ^ (-σ)) x -
        Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ C₁ * ‖y‖ ^ (-σ')) x := hcd1.laplacian_sub hcd2
    have hcalc : -Δ v x + μ * v x ≤ ν * ‖x‖ ^ (-σ) - C * ‖x‖ ^ (-τ) := by
      rw [hv_lap]; dsimp [v]; linarith
    exact hcalc.trans (hineq x (lt_trans hR₀_gt_r hx))
  have hv_bdry : ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ = R₀ → v x ≤ u x := fun x hx ↦ by
    have hu_bd : -M₀ ≤ u x := by
      have h1 := hM_bd x (by simpa [mem_sphere_iff_norm, sub_zero] using hx)
      rw [Real.norm_eq_abs] at h1
      linarith [(abs_le.mp (h1.trans (le_max_left M_bd 0))).1]
    have hC₁_eq : C₁ * R₀ ^ (-σ') = |A| * R₀ ^ (-σ) + M₀ := by
      simp only [C₁, mul_assoc, ← Real.rpow_add hR₀_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hv_le : v x ≤ -M₀ := by
      simp only [v, hx, hC₁_eq]
      linarith [le_abs_self A, mul_nonneg (sub_nonneg.mpr (le_abs_self A))
        (Real.rpow_nonneg hR₀_pos.le (-σ))]
    exact hv_le.trans hu_bd
  have hv_tend : Tendsto v (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    rw [tendsto_cocompact_iff_norm_atTop]
    have h1 : Tendsto (fun t : ℝ ↦ A * t ^ (-σ)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop hσ).const_mul A
    have h2 : Tendsto (fun t : ℝ ↦ C₁ * t ^ (-σ')) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop hσ').const_mul C₁
    exact (by simpa [sub_zero] using h1.sub h2 :
      Tendsto (fun t : ℝ ↦ A * t ^ (-σ) - C₁ * t ^ (-σ')) atTop (𝓝 0)).comp tendsto_comap
  have htail : ∀ δ > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → v x ≤ u x + δ := by
    intro δ hδ
    have hsub : Tendsto (fun x ↦ v x - u x) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
      simpa [sub_zero] using hv_tend.sub hu_tend
    obtain ⟨R₁, hR₁_pos, hR₁⟩ := tendsto_cocompact_iff_forall_norm_le.mp hsub δ hδ
    refine ⟨R₁, hR₁_pos, fun x hx ↦ ?_⟩
    have h := (abs_lt.mp (by simpa [sub_zero] using hR₁ x hx)).2
    linarith
  have hcomp := le_of_exterior_helmholtz_le hN hR₀_pos hμ.le hv_cont
    (hu_cont.mono fun y hy ↦ (hR₀_gt_r.le).trans hy) hv_cd
    (fun y hy ↦ hu_cd y (lt_trans hR₀_gt_r hy)) hv_ineq hv_bdry htail
  refine ⟨max R₀ (2 * C₁ / ε), (hR₀_gt_r.le).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hxR₀ : R₀ ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR₀_pos hxR₀
  have hmul := mul_le_mul_of_nonneg_right (hcomp x hxR₀) (Real.rpow_nonneg hx_pos.le σ)
  have hv_mul : v x * ‖x‖ ^ σ = A - C₁ * ‖x‖ ^ (-1 : ℝ) := by
    simp only [v, sub_mul, mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero,
      mul_one, show -σ' + σ = (-1 : ℝ) by simp only [σ']; ring]
  have hC₁_tail : C₁ * ‖x‖ ^ (-1 : ℝ) ≤ ε / 2 := by
    have hxC : 2 * C₁ / ε ≤ ‖x‖ := (le_max_right _ _).trans hx
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_iff₀ hx_pos).mpr (by linarith [(div_le_iff₀ hε).mp hxC])
  rw [hv_mul] at hmul
  dsimp only [A] at hmul
  linarith

/-- One-sided lower bound for exterior Helmholtz inequalities: if `u` is continuous on
`{x | r ≤ ‖x‖}`, `C²` on `{x | r < ‖x‖}`, vanishes at infinity, and satisfies
`ν ‖x‖^{-σ} - C ‖x‖^{-τ} ≤ -Δ u + μ u` for `‖x‖ > r` (`0 < μ`, `0 < σ < τ`, `0 ≤ C`), then for
every `ε > 0`, `ν / μ - ε ≤ u(x) ‖x‖^σ` for sufficiently large `‖x‖`. -/
theorem liminf_norm_rpow_mul_of_exterior_helmholtz_ge {N : ℕ} {μ ν σ τ r C : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hσ : 0 < σ) (hστ : σ < τ)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hu_cont : ContinuousOn u {x | r ≤ ‖x‖})
    (hu_cd : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ → ContDiffAt ℝ 2 u x)
    (hineq : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ →
      ν * ‖x‖ ^ (-σ) - C * ‖x‖ ^ (-τ) ≤ -Δ u x + μ * u x)
    (hu_tend : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) :
    ∀ ε > 0, ∃ R ≥ r, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → ν / μ - ε ≤ u x * ‖x‖ ^ σ :=
  liminf_norm_rpow_mul_of_exterior_helmholtz_ge_aux hN hμ hσ hστ hr hC hu_cont hu_cd hineq hu_tend

/-- One-sided upper bound for exterior Helmholtz inequalities: if `u` is continuous on
`{x | r ≤ ‖x‖}`, `C²` on `{x | r < ‖x‖}`, vanishes at infinity, and satisfies
`-Δ u + μ u ≤ ν ‖x‖^{-σ} + C ‖x‖^{-τ}` for `‖x‖ > r` (`0 < μ`, `0 < σ < τ`, `0 ≤ C`), then for
every `ε > 0`, `u(x) ‖x‖^σ ≤ ν / μ + ε` for sufficiently large `‖x‖`. -/
theorem limsup_norm_rpow_mul_of_exterior_helmholtz_le {N : ℕ} {μ ν σ τ r C : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hσ : 0 < σ) (hστ : σ < τ)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hu_cont : ContinuousOn u {x | r ≤ ‖x‖})
    (hu_cd : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ → ContDiffAt ℝ 2 u x)
    (hineq : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ →
      -Δ u x + μ * u x ≤ ν * ‖x‖ ^ (-σ) + C * ‖x‖ ^ (-τ))
    (hu_tend : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) :
    ∀ ε > 0, ∃ R ≥ r, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → u x * ‖x‖ ^ σ ≤ ν / μ + ε := by
  have hneg_ineq : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ →
      (-ν) * ‖x‖ ^ (-σ) - C * ‖x‖ ^ (-τ) ≤ -Δ (fun y ↦ -u y) x + μ * (-u x) := fun x hx ↦ by
    have hΔneg : Δ (fun y ↦ -u y) x = -Δ u x := by
      rw [show (fun y ↦ -u y) = -u from rfl, laplacian_neg, Pi.neg_apply]
    rw [hΔneg]
    linarith [hineq x hx]
  have hneg_tend : Tendsto (fun y ↦ -u y) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    simpa only [neg_zero] using hu_tend.neg
  intro ε hε
  obtain ⟨R, hRr, hR⟩ := liminf_norm_rpow_mul_of_exterior_helmholtz_ge_aux hN hμ hσ hστ hr hC
    hu_cont.neg (fun x hx ↦ (hu_cd x hx).neg) hneg_ineq hneg_tend ε hε
  refine ⟨R, hRr, fun x hx ↦ ?_⟩
  have h := hR x hx
  simp only [Pi.neg_apply, neg_div, neg_mul] at h
  linarith

/-- Exterior Helmholtz asymptotic (Lemma 3.3, citing Marcus–Véron [MV, Lemma 6.7]):
if `u` is `C²` on `{x | r < ‖x‖}`, vanishes at infinity, and satisfies `-Δ u + μ u = ν |x|^{-σ}`
for `‖x‖ > r` with `μ, ν, σ, r > 0`, then `u(x) |x|^σ → ν / μ` as `|x| → ∞`. -/
theorem tendsto_norm_rpow_mul_of_exterior_helmholtz {N : ℕ} {μ ν σ r : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (_hν : 0 < ν) (hσ : 0 < σ)
    (hr : 0 < r) (hu_cd : ContDiffOn ℝ 2 u {x | r < ‖x‖})
    (heq : ∀ x : EuclideanSpace ℝ (Fin N), r < ‖x‖ → -Δ u x + μ * u x = ν * ‖x‖ ^ (-σ))
    (hu_tend : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u x * ‖x‖ ^ σ)
      (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 (ν / μ)) := by
  rw [tendsto_cocompact_iff_forall_norm_le]
  let r' : ℝ := r + 1
  have hr' : 0 < r' := by positivity
  have hu_cont' : ContinuousOn u {x | r' ≤ ‖x‖} :=
    hu_cd.continuousOn.mono fun x hx ↦ lt_of_lt_of_le (lt_add_one r) hx
  have hu_cd' : ∀ x : EuclideanSpace ℝ (Fin N), r' < ‖x‖ → ContDiffAt ℝ 2 u x := fun x hx ↦
    (hu_cd x (lt_trans (lt_add_one r) hx)).contDiffAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (lt_trans (lt_add_one r) hx))
  have hineq_ge : ∀ x : EuclideanSpace ℝ (Fin N), r' < ‖x‖ →
      ν * ‖x‖ ^ (-σ) - (0 : ℝ) * ‖x‖ ^ (-(σ + 1)) ≤ -Δ u x + μ * u x := fun x hx ↦ by
    rw [zero_mul, sub_zero, heq x (lt_trans (lt_add_one r) hx)]
  have hineq_le : ∀ x : EuclideanSpace ℝ (Fin N), r' < ‖x‖ →
      -Δ u x + μ * u x ≤ ν * ‖x‖ ^ (-σ) + (0 : ℝ) * ‖x‖ ^ (-(σ + 1)) := fun x hx ↦ by
    rw [zero_mul, add_zero, heq x (lt_trans (lt_add_one r) hx)]
  intro ε hε
  obtain ⟨R₁, hR₁r, hR₁⟩ := liminf_norm_rpow_mul_of_exterior_helmholtz_ge hN hμ hσ (lt_add_one σ)
    hr' le_rfl hu_cont' hu_cd' hineq_ge hu_tend (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂r, hR₂⟩ := limsup_norm_rpow_mul_of_exterior_helmholtz_le hN hμ hσ (lt_add_one σ)
    hr' le_rfl hu_cont' hu_cd' hineq_le hu_tend (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, lt_of_lt_of_le hr' (hR₁r.trans (le_max_left _ _)), fun x hx ↦ ?_⟩
  have hlow := hR₁ x ((le_max_left _ _).trans hx)
  have hhigh := hR₂ x ((le_max_right _ _).trans hx)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end ExteriorHelmholtzAsymptotics

end Papers.arxiv_1610_09062
