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

public import Papers.arxiv_1612_05834.Defs
public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Bayesian MAP Equivalence, Continuity of Truncated Minimizers, and Newton Continuation

This module formalizes the first half of the continuous-truncation nonlinear regression theory
from Tobias Kyrion, *"Reconstruction of Refractive Indices from Spectral Measurements of
Monodisperse Aerosols"* (`arXiv:1612.05834v1`), proved under standard Lean axioms:

1. **Bayesian MAP equivalence**: identity between the squared inverse-covariance norm and the
   weighted coordinate sum of squares, together with the equivalence between maximizing the
   posterior product density on `ℝ^D` and minimizing `regObj` on `Ω`.
2. **Perturbed strict local minimizers and separate-continuity counterexample**: border lower
   bound, compact-subset minimizer upper bound, existence of converging interior local minimizers
   under uniform perturbations, compactness-based perturbation convergence under joint
   continuity, and an explicit two-dimensional rational counterexample under separate continuity.
3. **Continuous dependence on the continuous truncation index**: piecewise-linear step formulas
   for `truncModel`, exact quadratic perturbation identity for `regObj`, continuity of interior
   strict local minimizers with respect to the truncation parameter, and local uniqueness when
   the Hessian matrix is positive definite.
4. **Newton continuation along positive-definite minimizer branches**: homotopy truncation
   schedule `continuationTrunc` and existence of a finite strictly increasing partition of
   `[0, 1]` along which `TauCeti.newtonIter` on the gradient of the next objective converges from
   each minimizer to the next via `TauCeti.HasKantorovichConditionOn`.

## Main declarations

* `Papers.arxiv_1612_05834.covInvSqrt_norm_sq`, `half_regObj_natCast_eq_sum`,
  `isMaxOn_postDensity_iff_isMinOn_regObj`.
* `Papers.arxiv_1612_05834.perturbed_border_lower_bound`, `perturbed_minimizer_upper_bound`,
  `exists_localMin_tendsto_of_uniform_tendsto`,
  `exists_localMin_tendsto_nhdsNE_of_uniform_tendsto`, `lemma_minima_curve`,
  `lemma_minima_curve_nhdsNE`, `exists_counterexample_minimaCurve_separate_continuous`.
* `Papers.arxiv_1612_05834.truncModel_natCast`, `truncModel_natCast_add`,
  `truncModel_natCast_sub`, `truncModel_add_of_nonint`, `regObj_of_truncModel_add_smul`,
  `prop_minima_continuity`, `exists_unique_continuous_localMin_branch_of_posDef`.
* `Papers.arxiv_1612_05834.continuationTrunc`, `cor_newton_continuation`.

## Source correspondence

* `ReconRefrac.tex:330-380` (`\eqref{nonlinreg}`, `\eqref{MAP_estimator}`,
  `\label{covariance}`, `\eqref{nonlinreg_continuous}`): `covInvSqrt_norm_sq`,
  `half_regObj_natCast_eq_sum`, `isMaxOn_postDensity_iff_isMinOn_regObj`.
* `ReconRefrac.tex:384-431` (`\label{MinimaCurve}`, `\eqref{border_inequality}`,
  `\eqref{minimizer_upper_bound}`): `perturbed_border_lower_bound`,
  `perturbed_minimizer_upper_bound`, `exists_localMin_tendsto_of_uniform_tendsto`,
  `exists_localMin_tendsto_nhdsNE_of_uniform_tendsto`, `lemma_minima_curve`,
  `lemma_minima_curve_nhdsNE`, `exists_counterexample_minimaCurve_separate_continuous`.
* `ReconRefrac.tex:433-469` (`\label{MinimaContinuity}`): `truncModel_natCast`,
  `truncModel_natCast_add`, `truncModel_natCast_sub`, `truncModel_add_of_nonint`,
  `regObj_of_truncModel_add_smul`, `prop_minima_continuity`,
  `exists_unique_continuous_localMin_branch_of_posDef`.
* `ReconRefrac.tex:471-475` (`\label{continuation}`): `continuationTrunc`,
  `cor_newton_continuation`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full context.
* In Lemma 4.2 (`ReconRefrac.tex:384-393`), separate regularity (`x ↦ h(x, ε)` twice continuously
  differentiable for each `ε` and `ε ↦ h(x, ε)` continuous with limit `0` at `0` for each `x ∈ S`)
  does not imply uniform convergence `sup_{x ∈ S} |h(x, ε)| → 0` on compact `S`.
  `exists_counterexample_minimaCurve_separate_continuous` refutes this on `[-1, 1]^2`; adding
  joint continuity `Continuous h` in `lemma_minima_curve` restores uniform convergence on `S`.
* In Corollary 4.4 (`ReconRefrac.tex:471-475`), `cor_newton_continuation` states explicit
  `0 ≤ t₁`, `C^3` coefficient regularity, a continuous interior minimizer branch `xCurve` on
  `[0, 1]`, and positive-definite Hessian along `xCurve` to guarantee uniform Newton–Kantorovich
  convergence radii across `[0, 1]`.
-/

public section

noncomputable section

namespace Papers.arxiv_1612_05834

open Filter MeasureTheory Matrix Set
open scoped BigOperators Real Topology InnerProductSpace Gradient

private lemma continuous_sum_finset {X E ι : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Bayesian MAP Equivalence -/

/-- The squared Euclidean norm of `covInvSqrt σ v` equals `∑ i, (v_i / σ_i)^2`. -/
theorem covInvSqrt_norm_sq {N : ℕ} (σ : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖covInvSqrt σ v‖ ^ 2 = ∑ i : Fin N, (v.ofLp i / σ i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [covInvSqrt_apply_ofLp, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]

/-- At an integer truncation index `m : ℕ`, one half of `regObj` coincides with the coordinatewise
weighted nonlinear least-squares sum. -/
theorem half_regObj_natCast_eq_sum {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (m : ℕ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    (1 / 2 : ℝ) * regObj σ a xTrue (m : ℝ) δVec x =
      ∑ i : Fin N, 1 / (2 * (σ i) ^ 2) *
        ((∑ n ∈ Finset.Icc 1 m, (a n x).ofLp i) -
          (fullModel a xTrue).ofLp i - δVec.ofLp i) ^ 2 := by
  rw [regObj_apply, covInvSqrt_norm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : (truncModel a (m : ℝ) x).ofLp i = ∑ n ∈ Finset.Icc 1 m, (a n x).ofLp i := by
    simp [truncModel_apply]
  simp only [PiLp.sub_apply, htr]; ring

private lemma scaledCovMatrix_det_pos {N : ℕ} {δ : ℝ} {σ : Fin N → ℝ}
    (hδ : 0 < δ) (hσ : ∀ i, 0 < σ i) : 0 < (scaledCovMatrix δ σ).det := by
  rw [scaledCovMatrix_def, covMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal]
  exact mul_pos (pow_pos (sq_pos_of_pos hδ) N) (Finset.prod_pos fun i _ ↦ sq_pos_of_pos (hσ i))

/-- Under `0 < δ`, `∀ i, 0 < σ i`, and `0 < volume.real Ω`, `x₀` maximizes the unnormalized
Bayesian posterior density on `ℝ^D` if and only if `x₀ ∈ Ω` and `x₀` minimizes `regObj` on `Ω`. -/
theorem isMaxOn_postDensity_iff_isMinOn_regObj {D N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {δ : ℝ} {σ : Fin N → ℝ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (hδ : 0 < δ) (hσ : ∀ i, 0 < σ i) (hΩ : 0 < volume.real Ω)
    (x₀ : EuclideanSpace ℝ (Fin D)) :
    IsMaxOn (postDensity Ω δ σ (truncModel a t) (fullModel a xTrue + δVec)) Set.univ x₀ ↔
      x₀ ∈ Ω ∧ IsMinOn (regObj σ a xTrue t δVec) Ω x₀ := by
  have hdet := scaledCovMatrix_det_pos hδ hσ
  set cProd : ℝ := (2 * Real.pi) ^ (-(N : ℝ) / 2) *
    |(scaledCovMatrix δ σ).det| ^ (-(1 / 2 : ℝ)) * (volume.real Ω)⁻¹
  have hcProd : 0 < cProd := mul_pos (mul_pos (Real.rpow_pos_of_pos Real.two_pi_pos _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hdet.ne') _)) (inv_pos.mpr hΩ)
  have hΩ_ne : Ω.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.real, measure_empty,
      ENNReal.toReal_zero] at hΩ
    exact lt_irrefl 0 hΩ
  have hpost_mem : ∀ x ∈ Ω, postDensity Ω δ σ (truncModel a t) (fullModel a xTrue + δVec) x =
      cProd * Real.exp (-(1 / 2 : ℝ) * (δ⁻¹ ^ 2) * regObj σ a xTrue t δVec x) := fun x hx ↦ by
    rw [postDensity_apply, obsDensity_apply, priorDensity_apply, Set.indicator_of_mem hx,
      sub_add_eq_sub_sub, ← regObj_apply]; ring
  have hpost_not : ∀ x ∉ Ω, postDensity Ω δ σ (truncModel a t) (fullModel a xTrue + δVec) x = 0 :=
    fun x hx ↦ by rw [postDensity_apply, priorDensity_apply, Set.indicator_of_notMem hx, mul_zero]
  have hδSq : 0 < (1 / 2 : ℝ) * (δ⁻¹ ^ 2) := by positivity
  rw [isMaxOn_iff, isMinOn_iff]
  constructor
  · intro hmax
    have hx₀_mem : x₀ ∈ Ω := by
      by_contra hx₀_not
      obtain ⟨y, hy⟩ := hΩ_ne
      have hle := hmax y (Set.mem_univ y)
      rw [hpost_not x₀ hx₀_not, hpost_mem y hy] at hle
      exact not_lt_of_ge hle (mul_pos hcProd (Real.exp_pos _))
    refine ⟨hx₀_mem, fun x hx ↦ ?_⟩
    have hle := hmax x (Set.mem_univ x)
    rw [hpost_mem x hx, hpost_mem x₀ hx₀_mem, mul_le_mul_iff_right₀ hcProd,
      Real.exp_le_exp] at hle
    exact le_of_mul_le_mul_left (a := (1 / 2 : ℝ) * (δ⁻¹ ^ 2)) (by linarith) hδSq
  · rintro ⟨hx₀_mem, hmin⟩ x _
    by_cases hx : x ∈ Ω
    · rw [hpost_mem x hx, hpost_mem x₀ hx₀_mem, mul_le_mul_iff_right₀ hcProd, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (hmin x hx) hδSq.le]
    · rw [hpost_not x hx, hpost_mem x₀ hx₀_mem]
      exact (mul_pos hcProd (Real.exp_pos _)).le

/-! ### 2. Perturbed Strict Local Minimizers and Separate-Continuity Counterexample -/

/-- Border lower bound for perturbed objectives: if `F x ≥ F x₀ + 2 d` on `B ⊆ S` and
`|h x ε| ≤ d` on `S`, then `F x + h x ε ≥ F x₀ + d` on `B`. -/
theorem perturbed_border_lower_bound {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {S B : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    {h : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {ε d : ℝ}
    (hBS : B ⊆ S) (hborder : ∀ x ∈ B, F x₀ + 2 * d ≤ F x) (hh : ∀ x ∈ S, |h x ε| ≤ d) :
    ∀ x ∈ B, F x₀ + d ≤ F x + h x ε := fun x hxB ↦ by
  linarith [hborder x hxB, neg_le_of_abs_le (hh x (hBS hxB))]

/-- Minimizer upper bound on `K ⊆ S` containing `x₀`: if `|h x ε| ≤ d` on `S` and `xEps` minimizes
`x ↦ F x + h x ε` on `K`, then both `F xEps + h xEps ε` and `F x₀ + h x₀ ε` are `≤ F x₀ + d`. -/
theorem perturbed_minimizer_upper_bound {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {S K : Set (EuclideanSpace ℝ (Fin N))} {x₀ xEps : EuclideanSpace ℝ (Fin N)}
    {h : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {ε d : ℝ}
    (hx₀ : x₀ ∈ K) (hKS : K ⊆ S) (hh : ∀ x ∈ S, |h x ε| ≤ d)
    (hmin : IsMinOn (fun x ↦ F x + h x ε) K xEps) :
    F xEps + h xEps ε ≤ F x₀ + d ∧ F x₀ + h x₀ ε ≤ F x₀ + d := by
  have hx₀_le : F x₀ + h x₀ ε ≤ F x₀ + d := by linarith [le_of_abs_le (hh x₀ (hKS hx₀))]
  exact ⟨(hmin hx₀).trans hx₀_le, hx₀_le⟩

private lemma exists_ball_localMin_of_uniform {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_cont : ContinuousOn F S) (hx₀_int : x₀ ∈ interior S)
    (hx₀_min : Optimization.IsStrictLocalMinOn F S x₀) :
    ∃ r₀ > 0, Metric.closedBall x₀ r₀ ⊆ interior S ∧
      ∀ r ∈ Set.Ioc 0 r₀, ∃ η > 0, ∀ ε : ℝ,
        ContinuousOn (fun x ↦ h x ε) S → (∀ x ∈ S, |h x ε| < η) →
          ∃ z ∈ Metric.ball x₀ r, z ∈ interior S ∧ IsLocalMin (fun x ↦ F x + h x ε) z := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_interior.mem_nhds hx₀_int)
      ((Optimization.isStrictLocalMinOn_iff F S x₀).mp hx₀_min).2)
  have hcb_ball : Metric.closedBall x₀ (r₁ / 2) ⊆ Metric.ball x₀ r₁ :=
    Metric.closedBall_subset_ball (half_lt_self hr₁_pos)
  have hcb_int : Metric.closedBall x₀ (r₁ / 2) ⊆ interior S :=
    fun y hy ↦ (hr₁_sub (hcb_ball hy)).1
  refine ⟨r₁ / 2, half_pos hr₁_pos, hcb_int, fun r ⟨hr_pos, hr_le⟩ ↦ ?_⟩
  have hcb_r_int : Metric.closedBall x₀ r ⊆ interior S :=
    (Metric.closedBall_subset_closedBall hr_le).trans hcb_int
  have hcb_r_S : Metric.closedBall x₀ r ⊆ S := hcb_r_int.trans interior_subset
  by_cases hsph : (Metric.sphere x₀ r).Nonempty
  · have hsph_S : Metric.sphere x₀ r ⊆ S := Metric.sphere_subset_closedBall.trans hcb_r_S
    obtain ⟨yMin, hyMin_sph, hyMin_min⟩ :=
      (isCompact_sphere x₀ r).exists_isMinOn hsph (hF_cont.mono hsph_S)
    have hyMin_ne : yMin ≠ x₀ := fun heq ↦ hr_pos.ne (by simpa [heq] using hyMin_sph)
    have hgap : F x₀ < F yMin := (hr₁_sub (hcb_ball ((Metric.closedBall_subset_closedBall hr_le)
      (Metric.sphere_subset_closedBall hyMin_sph)))).2 (hsph_S hyMin_sph) hyMin_ne
    set η := (F yMin - F x₀) / 3
    refine ⟨η, by dsimp [η]; linarith, fun ε hh_cont hh_bd ↦ ?_⟩
    obtain ⟨z, hz_cb, hz_min⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
      ⟨x₀, Metric.mem_closedBall_self hr_pos.le⟩
      ((hF_cont.mono hcb_r_S).add (hh_cont.mono hcb_r_S))
    have hup := (perturbed_minimizer_upper_bound (Metric.mem_closedBall_self hr_pos.le) hcb_r_S
      (fun x hx ↦ (hh_bd x hx).le) hz_min).1
    have hz_ball : z ∈ Metric.ball x₀ r := by
      by_contra hz_not
      have hz_sph : z ∈ Metric.sphere x₀ r := Metric.mem_sphere.mpr
        (le_antisymm (Metric.mem_closedBall.mp hz_cb) (not_lt.mp (mt Metric.mem_ball.mpr hz_not)))
      have hFy : F yMin ≤ F z := hyMin_min hz_sph
      have hlo := neg_lt_of_abs_lt (hh_bd z (hsph_S hz_sph))
      dsimp [η] at hlo hup; linarith
    exact ⟨z, hz_ball, hcb_r_int hz_cb,
      (hz_min.of_subset Metric.ball_subset_closedBall).isLocalMin
        (Metric.isOpen_ball.mem_nhds hz_ball)⟩
  · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin N)) := by
      contrapose! hsph
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin N))
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨x₀ + (r / ‖v‖) • v, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr_pos hv_pos), div_mul_cancel₀ _ hv_pos.ne']
    exact ⟨x₀, Metric.mem_ball_self hr_pos, hx₀_int,
      Filter.Eventually.of_forall fun y ↦ by rw [hsub.elim y x₀]⟩

private lemma exists_localMin_tendsto_filter {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {l : Filter ℝ} (hl0 : l ≤ 𝓝 0) (hl_ne : ∀ᶠ ε in l, ε ≠ 0)
    (hF_cont : ContinuousOn F S) (hx₀_int : x₀ ∈ interior S)
    (hx₀_min : Optimization.IsStrictLocalMinOn F S x₀)
    (hh_cont : ∀ᶠ ε in l, ContinuousOn (fun x ↦ h x ε) S)
    (hh_unif : ∀ η > 0, ∀ᶠ ε in l, ∀ x ∈ S, |h x ε| < η) :
    ∃ xEps : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ᶠ ε in l, xEps ε ∈ interior S ∧ IsLocalMin (fun x ↦ F x + h x ε) (xEps ε)) ∧
      Tendsto xEps l (𝓝 x₀) := by
  classical
  obtain ⟨r₀, hr₀_pos, _, hball⟩ :=
    exists_ball_localMin_of_uniform hF_cont hx₀_int hx₀_min (h := h)
  let candSet : ℝ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun ε ↦ {z | z ∈ interior S ∧ IsLocalMin (fun x ↦ F x + h x ε) z}
  let radInf : ℝ → ℝ := fun ε ↦ sInf ((fun z ↦ dist z x₀) '' candSet ε)
  have hex_near : ∀ ε : ℝ, ∃ z : EuclideanSpace ℝ (Fin N),
      (candSet ε).Nonempty → ε ≠ 0 → z ∈ candSet ε ∧ dist z x₀ < radInf ε + |ε| := fun ε ↦ by
    by_cases h : (candSet ε).Nonempty ∧ ε ≠ 0
    · obtain ⟨_, ⟨z, hz, rfl⟩, hd_lt⟩ := exists_lt_of_csInf_lt (h.1.image _)
        (lt_add_of_pos_right (radInf ε) (abs_pos.mpr h.2))
      exact ⟨z, fun _ _ ↦ ⟨hz, hd_lt⟩⟩
    · exact ⟨x₀, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose xEps hxEps using hex_near
  obtain ⟨η₀, hη₀_pos, hη₀_ex⟩ := hball r₀ ⟨hr₀_pos, le_rfl⟩
  have hev_mem : ∀ᶠ ε in l, xEps ε ∈ candSet ε := by
    filter_upwards [hh_cont, hh_unif η₀ hη₀_pos, hl_ne] with ε hcont hbd hne0
    obtain ⟨z, _, hz_int, hz_loc⟩ := hη₀_ex ε hcont hbd
    exact (hxEps ε ⟨z, hz_int, hz_loc⟩ hne0).1
  refine ⟨xEps, hev_mem, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨η, hη_pos, hη_ex⟩ := hball (min (δ / 2) r₀)
    ⟨lt_min (half_pos hδ) hr₀_pos, min_le_right _ _⟩
  have hev_small : ∀ᶠ ε in l, |ε| < δ / 2 := by
    filter_upwards [hl0 (Metric.ball_mem_nhds 0 (half_pos hδ))] with ε hε
    simpa [Real.dist_eq] using hε
  filter_upwards [hh_cont, hh_unif η hη_pos, hl_ne, hev_small] with ε hcont hbd hne0 hε_lt
  obtain ⟨z, hz_ball, hz_int, hz_loc⟩ := hη_ex ε hcont hbd
  have hchoose_lt := (hxEps ε ⟨z, hz_int, hz_loc⟩ hne0).2
  have hbdd : BddBelow ((fun w ↦ dist w x₀) '' candSet ε) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
  have hinf_le : radInf ε ≤ dist z x₀ := csInf_le hbdd ⟨z, ⟨hz_int, hz_loc⟩, rfl⟩
  have hz_lt : dist z x₀ < δ / 2 := (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)
  linarith

/-- Uniform-perturbation local-minimizer convergence on `𝓝[>] 0` around a strict local minimizer
`x₀ ∈ interior S` of `F` on `S`. -/
theorem exists_localMin_tendsto_of_uniform_tendsto {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_cont : ContinuousOn F S) (hx₀_int : x₀ ∈ interior S)
    (hx₀_min : Optimization.IsStrictLocalMinOn F S x₀)
    (hh_cont : ∀ ε > 0, ContinuousOn (fun x ↦ h x ε) S)
    (hh_unif : ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ S, |h x ε| < η) :
    ∃ xEps : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ᶠ ε in 𝓝[>] 0, xEps ε ∈ interior S ∧ IsLocalMin (fun x ↦ F x + h x ε) (xEps ε)) ∧
      Tendsto xEps (𝓝[>] 0) (𝓝 x₀) :=
  exists_localMin_tendsto_filter nhdsWithin_le_nhds
    (Filter.mem_of_superset self_mem_nhdsWithin fun _ hε ↦ ne_of_gt hε) hF_cont hx₀_int hx₀_min
    (Filter.mem_of_superset self_mem_nhdsWithin hh_cont) hh_unif

/-- Two-sided (`𝓝[≠] 0`) uniform-perturbation local-minimizer convergence around a strict local
minimizer `x₀ ∈ interior S` of `F` on `S`. -/
theorem exists_localMin_tendsto_nhdsNE_of_uniform_tendsto {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_cont : ContinuousOn F S) (hx₀_int : x₀ ∈ interior S)
    (hx₀_min : Optimization.IsStrictLocalMinOn F S x₀)
    (hh_cont : ∀ ε ≠ 0, ContinuousOn (fun x ↦ h x ε) S)
    (hh_unif : ∀ η > 0, ∀ᶠ ε in 𝓝[≠] 0, ∀ x ∈ S, |h x ε| < η) :
    ∃ xEps : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ᶠ ε in 𝓝[≠] 0, xEps ε ∈ interior S ∧ IsLocalMin (fun x ↦ F x + h x ε) (xEps ε)) ∧
      Tendsto xEps (𝓝[≠] 0) (𝓝 x₀) :=
  exists_localMin_tendsto_filter nhdsWithin_le_nhds self_mem_nhdsWithin
    hF_cont hx₀_int hx₀_min (Filter.mem_of_superset self_mem_nhdsWithin hh_cont) hh_unif

private lemma uniform_tendsto_on_compact_of_continuous {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : IsCompact S)
    {h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hh_cont : Continuous h)
    (hh_lim : ∀ x ∈ S, Tendsto (fun ε ↦ h (x, ε)) (𝓝 0) (𝓝 0)) :
    ∀ η > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ S, |h (x, ε)| < η := by
  intro η hη
  have hh0 : ∀ x ∈ S, h (x, 0) = 0 := fun x hx ↦
    tendsto_nhds_unique ((hh_cont.comp (continuous_const.prodMk continuous_id)).tendsto 0)
      (hh_lim x hx)
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin N) × ℝ | |h p| < η} :=
    isOpen_lt hh_cont.abs continuous_const
  have hrad : ∀ x ∈ S, ∃ δ > 0,
      ∀ y ∈ Metric.ball x δ, ∀ ε ∈ Metric.ball (0 : ℝ) δ, |h (y, ε)| < η := fun x hx ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (x, 0) (by simp [hh0 x hx, hη])
    refine ⟨r, hr_pos, fun y hy ε hε ↦ hr_sub ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hy hε
  choose δ hδ_pos hδ_spec using hrad
  obtain ⟨t, ht_sub⟩ := hS.elim_finite_subcover (fun x : S ↦ Metric.ball (x : _) (δ x x.2))
    (fun _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩,
      Metric.mem_ball_self (hδ_pos x hx)⟩)
  by_cases ht : t.Nonempty
  · have hδMin_pos : 0 < t.inf' ht (fun x ↦ δ x x.2) :=
      (Finset.lt_inf'_iff ht).mpr fun x _ ↦ hδ_pos x x.2
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδMin_pos] with ε hε x hx
    obtain ⟨c, hc_mem, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hx)
    exact hδ_spec c c.2 x hx_ball ε (Metric.ball_subset_ball (Finset.inf'_le _ hc_mem) hε)
  · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
    exact Filter.Eventually.of_forall fun _ x hx ↦ False.elim (by simpa using ht_sub hx)

/-- Existence of interior local minimizers `xEps ε → x₀` as `ε → 0⁺` for `F + h(·, ε)` when `S`
is compact, `F` is `C^2` with a strict local minimizer `x₀ ∈ interior S`, and `h` is jointly
continuous, `C^2` in `x`, and converges pointwise to `0` on `S` as `ε → 0`. -/
theorem lemma_minima_curve {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hS : IsCompact S) (hF : ContDiff ℝ 2 F) (hx₀_int : x₀ ∈ interior S)
    (hx₀_min : Optimization.IsStrictLocalMinOn F Set.univ x₀)
    (hh_cont : Continuous h) (hh_c2 : ∀ ε, ContDiff ℝ 2 (fun x ↦ h (x, ε)))
    (hh_lim : ∀ x ∈ S, Tendsto (fun ε ↦ h (x, ε)) (𝓝 0) (𝓝 0)) :
    ∃ xEps : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ᶠ ε in 𝓝[>] 0, xEps ε ∈ interior S ∧ IsLocalMin (fun x ↦ F x + h (x, ε)) (xEps ε)) ∧
      Tendsto xEps (𝓝[>] 0) (𝓝 x₀) := by
  have hx₀_S : Optimization.IsStrictLocalMinOn F S x₀ := by
    rw [Optimization.isStrictLocalMinOn_iff] at hx₀_min ⊢
    exact ⟨interior_subset hx₀_int, hx₀_min.2.mono fun y hy _ hyne ↦ hy trivial hyne⟩
  have hunif := uniform_tendsto_on_compact_of_continuous hS hh_cont hh_lim
  exact exists_localMin_tendsto_of_uniform_tendsto hF.continuous.continuousOn hx₀_int hx₀_S
    (fun ε _ ↦ (hh_c2 ε).continuous.continuousOn) (fun η hη ↦ nhdsWithin_le_nhds (hunif η hη))

/-- Two-sided (`𝓝[≠] 0`) existence of interior local minimizers `xEps ε → x₀` for `F + h(·, ε)`
under compactness of `S`, `C^2` regularity, and joint continuity of `h`. -/
theorem lemma_minima_curve_nhdsNE {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hS : IsCompact S) (hF : ContDiff ℝ 2 F) (hx₀_int : x₀ ∈ interior S)
    (hx₀_min : Optimization.IsStrictLocalMinOn F Set.univ x₀)
    (hh_cont : Continuous h) (hh_c2 : ∀ ε, ContDiff ℝ 2 (fun x ↦ h (x, ε)))
    (hh_lim : ∀ x ∈ S, Tendsto (fun ε ↦ h (x, ε)) (𝓝 0) (𝓝 0)) :
    ∃ xEps : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ᶠ ε in 𝓝[≠] 0, xEps ε ∈ interior S ∧ IsLocalMin (fun x ↦ F x + h (x, ε)) (xEps ε)) ∧
      Tendsto xEps (𝓝[≠] 0) (𝓝 x₀) := by
  have hx₀_S : Optimization.IsStrictLocalMinOn F S x₀ := by
    rw [Optimization.isStrictLocalMinOn_iff] at hx₀_min ⊢
    exact ⟨interior_subset hx₀_int, hx₀_min.2.mono fun y hy _ hyne ↦ hy trivial hyne⟩
  have hunif := uniform_tendsto_on_compact_of_continuous hS hh_cont hh_lim
  exact exists_localMin_tendsto_nhdsNE_of_uniform_tendsto hF.continuous.continuousOn hx₀_int hx₀_S
    (fun ε _ ↦ (hh_c2 ε).continuous.continuousOn) (fun η hη ↦ nhdsWithin_le_nhds (hunif η hη))

private def separateContAlpha (y ε : ℝ) : ℝ :=
  if 0 < ε then (3 / 2 : ℝ) * ε * y / (ε ^ 2 + y ^ 2) else 0

private lemma separateContAlpha_continuous_eps (y : ℝ) :
    Continuous (fun ε ↦ separateContAlpha y ε) := by
  by_cases hy : y = 0
  · subst hy; exact (show (fun ε ↦ separateContAlpha 0 ε) = fun _ ↦ 0 by
      ext ε; simp [separateContAlpha]) ▸ continuous_const
  · have hden : ∀ ε : ℝ, ε ^ 2 + y ^ 2 ≠ 0 := fun ε ↦ by
      have := sq_pos_of_ne_zero hy; positivity
    have hrat : Continuous (fun ε : ℝ ↦ (3 / 2 : ℝ) * ε * y / (ε ^ 2 + y ^ 2)) :=
      (((continuous_const.mul continuous_id).mul continuous_const)).div
        ((continuous_id.pow 2).add continuous_const) hden
    have heq : (fun ε ↦ separateContAlpha y ε) =
        fun ε ↦ if ε ≤ 0 then (0 : ℝ) else (3 / 2 : ℝ) * ε * y / (ε ^ 2 + y ^ 2) := by
      ext ε; simp only [separateContAlpha]; split_ifs with h1 h2 <;> linarith
    rw [heq]
    exact continuous_if_le continuous_id continuous_const
      continuous_const.continuousOn hrat.continuousOn fun ε hε ↦ by subst hε; simp

private lemma separateContAlpha_contDiff_y (ε : ℝ) :
    ContDiff ℝ 2 (fun y ↦ separateContAlpha y ε) := by
  by_cases hε : 0 < ε
  · rw [show (fun y ↦ separateContAlpha y ε) = fun y ↦ (3 / 2 : ℝ) * ε * y / (ε ^ 2 + y ^ 2) by
      ext y; simp [separateContAlpha, hε]]
    exact ((contDiff_const.mul contDiff_id).div
      (contDiff_const.add (contDiff_id.pow 2)) fun y ↦ by positivity)
  · rw [show (fun y ↦ separateContAlpha y ε) = fun _ ↦ 0 by ext y; simp [separateContAlpha, hε]]
    exact contDiff_const

private lemma eq_of_isLocalMin_sq_add {t₀ a c : ℝ}
    (h : IsLocalMin (fun t ↦ (t - a) ^ 2 + c) t₀) : t₀ = a := by
  by_contra hne
  obtain ⟨δ, hδ, hmin⟩ := Metric.eventually_nhds_iff.mp h
  have hba : 0 < |a - t₀| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  set θ := min (1 / 2 : ℝ) (δ / (2 * |a - t₀|))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hdist : dist (t₀ + θ * (a - t₀)) t₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hθ0]
    calc θ * |a - t₀| ≤ (δ / (2 * |a - t₀|)) * |a - t₀| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hba.le
      _ = δ / 2 := by field_simp [hba.ne']
      _ < δ := half_lt_self hδ
  have hle : (t₀ - a) ^ 2 + c ≤ (t₀ + θ * (a - t₀) - a) ^ 2 + c := hmin hdist
  have hid : (t₀ + θ * (a - t₀) - a) ^ 2 = (1 - θ) ^ 2 * (t₀ - a) ^ 2 := by ring
  rw [hid] at hle
  have hpos : 0 < (t₀ - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsq1 : (1 - θ) ^ 2 < 1 := by nlinarith
  linarith [mul_lt_mul_of_pos_right hsq1 hpos]

/-- Explicit two-dimensional counterexample on `[-1, 1]^2 ⊂ ℝ^2` with `F(p) = ‖p‖^2` and `x₀ = 0`:
there exists `h : ℝ^2 → ℝ → ℝ` that is `C^2` in `p` for every `ε`, continuous in `ε` for every
`p` with `h(p, ε) → 0` as `ε → 0`, and such that for every `ε > 0` the perturbed objective
`p ↦ ‖p‖^2 + h(p, ε)` has `(3/4, ε)` as its unique local minimizer (which is strict), so no
family of local minimizers can converge to `0` as `ε → 0⁺`. -/
theorem exists_counterexample_minimaCurve_separate_continuous :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p.ofLp 0 ∈ Set.Icc (-1) 1 ∧ p.ofLp 1 ∈ Set.Icc (-1) 1}
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ ‖p‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    IsCompact S ∧ ContDiff ℝ 2 F ∧ x₀ ∈ interior S ∧
      Optimization.IsStrictLocalMinOn F Set.univ x₀ ∧
      ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
        (∀ ε, ContDiff ℝ 2 (fun p ↦ h p ε)) ∧
        (∀ p, Continuous (fun ε ↦ h p ε)) ∧
        (∀ p ∈ S, Tendsto (fun ε ↦ h p ε) (𝓝 0) (𝓝 0)) ∧
        (∀ ε > 0, ∀ p,
          (IsLocalMin (fun q ↦ F q + h q ε) p ↔ p = WithLp.toLp 2 ![3 / 4, ε]) ∧
          (IsLocalMin (fun q ↦ F q + h q ε) p →
            Optimization.IsStrictLocalMinOn (fun q ↦ F q + h q ε) Set.univ p)) ∧
        ¬ ∃ xEps : ℝ → EuclideanSpace ℝ (Fin 2),
          (∀ᶠ ε in 𝓝[>] 0, IsLocalMin (fun p ↦ F p + h p ε) (xEps ε)) ∧
          Tendsto xEps (𝓝[>] 0) (𝓝 x₀) := by
  intro S F x₀
  have hproj0 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hproj1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage hproj0.continuous).inter (isClosed_Icc.preimage hproj1.continuous)
  have hS_bdd : Bornology.IsBounded S := Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨2, fun p hp ↦ Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      nlinarith [norm_nonneg p]⟩
  have hx₀_int : x₀ ∈ interior S := mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 2)) fun p hp ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hp
      have hc : ∀ i : Fin 2, p.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
        have hle : |p.ofLp i| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
        exact abs_le.mp (hle.trans (hp.le.trans (by norm_num)))
      exact ⟨hc 0, hc 1⟩
  have hx₀_min : Optimization.IsStrictLocalMinOn F Set.univ x₀ :=
    (Optimization.isStrictLocalMinOn_iff F Set.univ x₀).mpr ⟨Set.mem_univ _,
      Filter.Eventually.of_forall fun y _ hy ↦ by
        change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < ‖y‖ ^ 2
        simpa using sq_pos_of_pos (norm_pos_iff.mpr hy)⟩
  let h : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun p ε ↦
    (p.ofLp 0 - separateContAlpha (p.ofLp 1) ε) ^ 2 + (p.ofLp 1 - max ε 0) ^ 2 - ‖p‖ ^ 2
  have hh_c2 : ∀ ε, ContDiff ℝ 2 (fun p ↦ h p ε) := fun ε ↦
    (((hproj0.sub ((separateContAlpha_contDiff_y ε).comp hproj1)).pow 2).add
      ((hproj1.sub contDiff_const).pow 2)).sub (contDiff_norm_sq ℝ)
  have hh_cont_eps : ∀ p, Continuous (fun ε ↦ h p ε) := fun p ↦
    ((((continuous_const.sub (separateContAlpha_continuous_eps (p.ofLp 1))).pow 2).add
      ((continuous_const.sub (continuous_id.max continuous_const)).pow 2)).sub continuous_const)
  have hh_lim : ∀ p ∈ S, Tendsto (fun ε ↦ h p ε) (𝓝 0) (𝓝 0) := fun p _ ↦ by
    have h0 : h p 0 = 0 := by
      simp only [h, separateContAlpha, lt_irrefl, ↓reduceIte, sub_zero, max_self,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
    simpa [h0] using (hh_cont_eps p).tendsto 0
  have hsum_pos : ∀ {ε : ℝ}, 0 < ε → ∀ q : EuclideanSpace ℝ (Fin 2),
      F q + h q ε = (q.ofLp 0 - separateContAlpha (q.ofLp 1) ε) ^ 2 + (q.ofLp 1 - ε) ^ 2 :=
    fun hε q ↦ by simp only [F, h, max_eq_left hε.le]; ring
  let toLpE := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm
  have hmin_char : ∀ ε > 0, ∀ p : EuclideanSpace ℝ (Fin 2),
      (IsLocalMin (fun q ↦ F q + h q ε) p ↔ p = WithLp.toLp 2 ![3 / 4, ε]) ∧
      (IsLocalMin (fun q ↦ F q + h q ε) p →
        Optimization.IsStrictLocalMinOn (fun q ↦ F q + h q ε) Set.univ p) := by
    intro ε hε p
    set pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, ε]
    have hdiag : separateContAlpha ε ε = 3 / 4 := by
      simp only [separateContAlpha, hε, ↓reduceIte]; field_simp [hε.ne']; ring
    have hstrict_star : Optimization.IsStrictLocalMinOn (fun q ↦ F q + h q ε) Set.univ pStar := by
      rw [Optimization.isStrictLocalMinOn_iff]
      refine ⟨Set.mem_univ _, Filter.Eventually.of_forall fun q _ hq ↦ ?_⟩
      rw [hsum_pos hε pStar, hsum_pos hε q]
      have h0 : (pStar.ofLp 0 - separateContAlpha (pStar.ofLp 1) ε) ^ 2 + (pStar.ofLp 1 - ε) ^ 2 =
          0 := by simp [pStar, hdiag]
      rw [h0]
      by_contra hle; push Not at hle
      have hs0n := sq_nonneg (q.ofLp 0 - separateContAlpha (q.ofLp 1) ε)
      have hs1n := sq_nonneg (q.ofLp 1 - ε)
      have hs0 : q.ofLp 0 - separateContAlpha (q.ofLp 1) ε = 0 := sq_eq_zero_iff.mp (by linarith)
      have hs1 : q.ofLp 1 - ε = 0 := sq_eq_zero_iff.mp (by linarith)
      apply hq; ext i; fin_cases i
      · simp [pStar, sub_eq_zero.mp hs0, sub_eq_zero.mp hs1, hdiag]
      · simp [pStar, sub_eq_zero.mp hs1]
    have honly : ∀ q, IsLocalMin (fun w ↦ F w + h w ε) q → q = pStar := by
      intro q hq_loc
      let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ toLpE ![t, q.ofLp 1]
      have hγ₁_cont : Continuous γ₁ := toLpE.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_id, continuous_const])
      have hγ₁_eq : γ₁ (q.ofLp 0) = q := by ext i; fin_cases i <;> rfl
      have hq₁_loc : IsLocalMin (fun w ↦ F w + h w ε) (γ₁ (q.ofLp 0)) := hγ₁_eq.symm ▸ hq_loc
      have hc₁ : IsLocalMin (fun t ↦ F (γ₁ t) + h (γ₁ t) ε) (q.ofLp 0) :=
        (hγ₁_cont.tendsto (q.ofLp 0)).eventually hq₁_loc
      have hloc1 : IsLocalMin
          (fun t ↦ (t - separateContAlpha (q.ofLp 1) ε) ^ 2 + (q.ofLp 1 - ε) ^ 2) (q.ofLp 0) :=
        (funext fun t ↦ hsum_pos hε (γ₁ t)) ▸ hc₁
      have hq0 : q.ofLp 0 = separateContAlpha (q.ofLp 1) ε := eq_of_isLocalMin_sq_add hloc1
      let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ toLpE ![separateContAlpha s ε, s]
      have hγ₂_cont : Continuous γ₂ := toLpE.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i; exacts [(separateContAlpha_contDiff_y ε).continuous, continuous_id])
      have hγ₂_eq : γ₂ (q.ofLp 1) = q := by ext i; fin_cases i; exacts [hq0.symm, rfl]
      have hq₂_loc : IsLocalMin (fun w ↦ F w + h w ε) (γ₂ (q.ofLp 1)) := hγ₂_eq.symm ▸ hq_loc
      have hc₂ : IsLocalMin (fun s ↦ F (γ₂ s) + h (γ₂ s) ε) (q.ofLp 1) :=
        (hγ₂_cont.tendsto (q.ofLp 1)).eventually hq₂_loc
      have hloc2 : IsLocalMin (fun s ↦ (s - ε) ^ 2 + 0) (q.ofLp 1) :=
        (show (fun s ↦ F (γ₂ s) + h (γ₂ s) ε) = fun s ↦ (s - ε) ^ 2 + 0 by
          ext s; rw [hsum_pos hε (γ₂ s)]; simp [γ₂, toLpE]) ▸ hc₂
      have hq1 : q.ofLp 1 = ε := eq_of_isLocalMin_sq_add hloc2
      ext i; fin_cases i <;> simp [pStar, hq0, hq1, hdiag]
    exact ⟨⟨honly p, fun hp ↦ hp ▸ isLocalMinOn_univ_iff.mp hstrict_star.isLocalMinOn⟩,
      fun hp ↦ honly p hp ▸ hstrict_star⟩
  refine ⟨Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd, contDiff_norm_sq ℝ,
    hx₀_int, hx₀_min, h, hh_c2, hh_cont_eps, hh_lim, hmin_char, ?_⟩
  rintro ⟨xEps, hev_min, htend⟩
  have htend0 : Tendsto (fun ε ↦ (xEps ε).ofLp 0) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, x₀] using
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x₀).comp htend
  have hev_const : (fun ε ↦ (xEps ε).ofLp 0) =ᶠ[𝓝[>] 0] fun _ ↦ (3 / 4 : ℝ) := by
    filter_upwards [hev_min, self_mem_nhdsWithin] with ε hmin hε
    simp [((hmin_char ε hε (xEps ε)).1).mp hmin]
  have h0_eq : (0 : ℝ) = 3 / 4 :=
    tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' hev_const.symm)
  norm_num at h0_eq

/-! ### 3. Piecewise-Linear Truncation Steps and Continuity of Local Minimizers -/

/-- At an integer truncation index `m : ℕ`, `truncModel a (m : ℝ) x = ∑ n ∈ Icc 1 m, a n x`. -/
theorem truncModel_natCast {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (m : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    truncModel a (m : ℝ) x = ∑ n ∈ Finset.Icc 1 m, a n x := by
  simp [truncModel_apply]

/-- Forward fractional step from `m : ℕ`: for `ε ∈ (0, 1)`,
`truncModel a (m + ε) x = truncModel a m x + ε • a (m + 1) x`. -/
theorem truncModel_natCast_add {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (m : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin D)) :
    truncModel a ((m : ℝ) + ε) x = truncModel a (m : ℝ) x + ε • a (m + 1) x := by
  have hfloor : ⌊(m : ℝ) + ε⌋₊ = m :=
    (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg m) hε.1.le)).mpr
      ⟨by linarith [hε.1], by linarith [hε.2]⟩
  rw [truncModel_apply, hfloor, truncModel_natCast, add_sub_cancel_left]

/-- Backward fractional step from `m ≥ 1`: for `ε ∈ (0, 1)`,
`truncModel a (m - ε) x = truncModel a m x - ε • a m x`. -/
theorem truncModel_natCast_sub {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin D)) :
    truncModel a ((m : ℝ) - ε) x = truncModel a (m : ℝ) x - ε • a m x := by
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hnonneg : 0 ≤ (m : ℝ) - ε := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith [hε.2]
  have hfloor : ⌊(m : ℝ) - ε⌋₊ = m - 1 :=
    (Nat.floor_eq_iff hnonneg).mpr ⟨by rw [hm_cast]; linarith [hε.2],
      by rw [hm_cast]; linarith [hε.1]⟩
  have hm_succ : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hsum := Finset.sum_Icc_succ_top (a := 1) (b := m - 1) (by omega) (fun n ↦ a n x)
  rw [hm_succ] at hsum
  rw [truncModel_apply, hfloor, hm_succ, hm_cast, truncModel_natCast, hsum,
    show (m : ℝ) - ε - ((m : ℝ) - 1) = 1 - ε by ring, sub_smul, one_smul]
  abel

/-- Local affine step at a non-integer truncation index `t > 0`: there exists `δ > 0` such that
for all `|ε| < δ`, `truncModel a (t + ε) x = truncModel a t x + ε • a (⌊t⌋₊ + 1) x`. -/
theorem truncModel_add_of_nonint {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    {t : ℝ} (ht_pos : 0 < t) (ht_nonint : ∀ m : ℕ, t ≠ (m : ℝ)) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → ∀ x : EuclideanSpace ℝ (Fin D),
      truncModel a (t + ε) x = truncModel a t x + ε • a (⌊t⌋₊ + 1) x := by
  have hlt_lo : (⌊t⌋₊ : ℝ) < t := (Nat.floor_le ht_pos.le).lt_of_ne' (ht_nonint ⌊t⌋₊)
  have hlt_hi : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  set δ := min (t - (⌊t⌋₊ : ℝ)) ((⌊t⌋₊ : ℝ) + 1 - t)
  refine ⟨δ, lt_min (sub_pos.mpr hlt_lo) (sub_pos.mpr hlt_hi), fun ε hε x ↦ ?_⟩
  have hε_lo : -(t - (⌊t⌋₊ : ℝ)) < ε := (abs_lt.mp (hε.trans_le (min_le_left _ _))).1
  have hε_hi : ε < (⌊t⌋₊ : ℝ) + 1 - t := (abs_lt.mp (hε.trans_le (min_le_right _ _))).2
  have ht_nn : 0 ≤ t + ε := by have := Nat.cast_nonneg (α := ℝ) ⌊t⌋₊; linarith
  have hfloor : ⌊t + ε⌋₊ = ⌊t⌋₊ := (Nat.floor_eq_iff ht_nn).mpr ⟨by linarith, by linarith⟩
  rw [truncModel_apply, truncModel_apply, hfloor,
    show t + ε - (⌊t⌋₊ : ℝ) = (t - (⌊t⌋₊ : ℝ)) + ε by ring, add_smul, add_assoc]

/-- Exact quadratic objective perturbation identity when `truncModel a s x` differs from
`truncModel a t x` by `c • v`. -/
theorem regObj_of_truncModel_add_smul {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) {t s c : ℝ}
    (δVec v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin D))
    (hstep : truncModel a s x = truncModel a t x + c • v) :
    regObj σ a xTrue s δVec x =
      regObj σ a xTrue t δVec x +
        2 * c * ⟪covInvSqrt σ v, covInvSqrt σ (truncModel a t x - fullModel a xTrue - δVec)⟫_ℝ +
        c ^ 2 * ‖covInvSqrt σ v‖ ^ 2 := by
  rw [regObj_apply, regObj_apply, hstep,
    show truncModel a t x + c • v - fullModel a xTrue - δVec =
      (truncModel a t x - fullModel a xTrue - δVec) + c • v by abel,
    map_add, map_smul, norm_add_sq_real, inner_smul_right, real_inner_comm,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private def clampWeight (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (t - ((n - 1 : ℕ) : ℝ)))

private lemma continuous_clampWeight (n : ℕ) : Continuous (clampWeight n) :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

private lemma abs_clampWeight_le_one (n : ℕ) (t : ℝ) : |clampWeight n t| ≤ 1 := by
  have h0 : 0 ≤ clampWeight n t := le_max_left _ _
  exact abs_le.mpr ⟨by linarith, max_le zero_le_one (min_le_left _ _)⟩

private lemma truncModel_eq_sum_clampWeight {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    {t : ℝ} (ht : 0 ≤ t) {M : ℕ} (hM : ⌊t⌋₊ + 1 ≤ M) (x : EuclideanSpace ℝ (Fin D)) :
    truncModel a t x = ∑ n ∈ Finset.Icc 1 M, clampWeight n t • a n x := by
  have hfloor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hzero : ∀ n ∈ Finset.Icc 1 M, n ∉ Finset.Icc 1 (⌊t⌋₊ + 1) →
      clampWeight n t • a n x = 0 := fun n hn hnot ↦ by
    rw [Finset.mem_Icc] at hn hnot; push Not at hnot
    have hn_cast : (⌊t⌋₊ : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌊t⌋₊ + 1 ≤ n - 1)
    have hneg : t - ((n - 1 : ℕ) : ℝ) ≤ 0 := by linarith
    simp [clampWeight, min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hM) hzero,
    Finset.sum_Icc_succ_top (by omega), truncModel_apply]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 ≤ (⌊t⌋₊ : ℝ) := by
      exact_mod_cast (by omega : (n - 1) + 1 ≤ ⌊t⌋₊)
    simp [clampWeight, min_eq_left (by linarith : 1 ≤ t - ((n - 1 : ℕ) : ℝ))]
  · simp [clampWeight, min_eq_right (by linarith : t - (⌊t⌋₊ : ℝ) ≤ 1),
      max_eq_right (by linarith : 0 ≤ t - (⌊t⌋₊ : ℝ))]

private lemma regObj_eq_clamp_sum {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) {t : ℝ} (ht : 0 ≤ t) {M : ℕ} (hM : ⌊t⌋₊ + 1 ≤ M)
    (δVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin D)) :
    regObj σ a xTrue t δVec x =
      ‖covInvSqrt σ (fullModel a xTrue + δVec)‖ ^ 2 -
        ∑ n ∈ Finset.Icc 1 M, clampWeight n t *
          (2 * ⟪covInvSqrt σ (a n x), covInvSqrt σ (fullModel a xTrue + δVec)⟫_ℝ) +
        ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
          (clampWeight n t * clampWeight m t) *
            ⟪covInvSqrt σ (a n x), covInvSqrt σ (a m x)⟫_ℝ := by
  set rVec := fullModel a xTrue + δVec
  rw [regObj_apply, truncModel_eq_sum_clampWeight a ht hM x,
    show (∑ n ∈ Finset.Icc 1 M, clampWeight n t • a n x) - fullModel a xTrue - δVec =
      (∑ n ∈ Finset.Icc 1 M, clampWeight n t • a n x) - rVec by simp [rVec, sub_add_eq_sub_sub],
    map_sub, map_sum, norm_sub_sq_real]
  have h1 : 2 * ⟪∑ i ∈ Finset.Icc 1 M, covInvSqrt σ (clampWeight i t • a i x),
      covInvSqrt σ rVec⟫_ℝ = ∑ n ∈ Finset.Icc 1 M, clampWeight n t *
        (2 * ⟪covInvSqrt σ (a n x), covInvSqrt σ rVec⟫_ℝ) := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, inner_smul_left, RCLike.conj_to_real]; ring
  have h2 : ‖∑ i ∈ Finset.Icc 1 M, covInvSqrt σ (clampWeight i t • a i x)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
        (clampWeight n t * clampWeight m t) *
          ⟪covInvSqrt σ (a n x), covInvSqrt σ (a m x)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  linarith

private lemma contDiff_regObj {D N : ℕ} {k : WithTop ℕ∞} (σ : Fin N → ℝ)
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (ha : ∀ n ≤ ⌊t⌋₊ + 1, ContDiff ℝ k (a n)) :
    ContDiff ℝ k (regObj σ a xTrue t δVec) := by
  have htr : ContDiff ℝ k (truncModel a t) := by
    rw [truncModel_def]
    have hsm : ContDiff ℝ k (fun x ↦ (t - (⌊t⌋₊ : ℝ)) • a (⌊t⌋₊ + 1) x) :=
      ((t - (⌊t⌋₊ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).contDiff.comp
        (ha (⌊t⌋₊ + 1) le_rfl)
    exact (ContDiff.sum fun n hn ↦ ha n ((Finset.mem_Icc.mp hn).2.trans (Nat.le_succ _))).add hsm
  rw [regObj_def]
  exact (contDiff_norm_sq ℝ).comp ((covInvSqrt σ).contDiff.comp
    ((htr.sub contDiff_const).sub contDiff_const))

private lemma continuousOn_regObj_joint {D N : ℕ} (σ : Fin N → ℝ)
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    (xTrue : EuclideanSpace ℝ (Fin D)) (T : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (ha : ∀ n ≤ ⌊T⌋₊ + 1, Continuous (a n)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦ regObj σ a xTrue p.2 δVec p.1)
      (Set.univ ×ˢ Set.Icc 0 T) := by
  set M := ⌊T⌋₊ + 1; set rVec := fullModel a xTrue + δVec
  let g : EuclideanSpace ℝ (Fin D) × ℝ → ℝ := fun p ↦
    ‖covInvSqrt σ rVec‖ ^ 2 -
      ∑ n ∈ Finset.Icc 1 M, clampWeight n p.2 *
        (2 * ⟪covInvSqrt σ (a n p.1), covInvSqrt σ rVec⟫_ℝ) +
      ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
        (clampWeight n p.2 * clampWeight m p.2) *
          ⟪covInvSqrt σ (a n p.1), covInvSqrt σ (a m p.1)⟫_ℝ
  have hg_cont : Continuous g := by
    refine (continuous_const.sub (continuous_sum_finset _ fun n hn ↦ ?_)).add
      (continuous_sum_finset _ fun n hn ↦ continuous_sum_finset _ fun m hm ↦ ?_)
    · exact ((continuous_clampWeight n).comp continuous_snd).mul (continuous_const.mul
        (Continuous.inner ((covInvSqrt σ).continuous.comp
          ((ha n (Finset.mem_Icc.mp hn).2).comp continuous_fst)) continuous_const))
    · exact (((continuous_clampWeight n).comp continuous_snd).mul
        ((continuous_clampWeight m).comp continuous_snd)).mul
        (Continuous.inner
          ((covInvSqrt σ).continuous.comp ((ha n (Finset.mem_Icc.mp hn).2).comp continuous_fst))
          ((covInvSqrt σ).continuous.comp ((ha m (Finset.mem_Icc.mp hm).2).comp continuous_fst)))
  exact hg_cont.continuousOn.congr fun p hp ↦ regObj_eq_clamp_sum σ a xTrue hp.2.1
    (Nat.add_le_add_right (Nat.floor_mono hp.2.2) 1) δVec p.1

/-- Continuous dependence of interior strict local minimizers on the truncation parameter `t ≥ 0`:
if `Ω` is compact, every coefficient map `a n` is `C^2`, and `x₀ ∈ interior Ω` is a strict local
minimizer of `regObj σ a xTrue t δVec`, then there exists a curve `xCurve` with `xCurve t = x₀`
consisting locally (on `Ici 0`) of interior local minimizers of `regObj` that is continuous within
`Ici 0` at `t` (and continuous at `t` whenever `0 < t`). -/
theorem prop_minima_continuity {D N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue : EuclideanSpace ℝ (Fin D)} {t : ℝ} {δVec : EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    (hΩ : IsCompact Ω) (ha : ∀ n, ContDiff ℝ 2 (a n)) (ht : 0 ≤ t)
    (hx₀_int : x₀ ∈ interior Ω)
    (hx₀_min : Optimization.IsStrictLocalMinOn (regObj σ a xTrue t δVec) Ω x₀) :
    ∃ xCurve : ℝ → EuclideanSpace ℝ (Fin D),
      xCurve t = x₀ ∧
      (∀ᶠ s in 𝓝[Set.Ici 0] t,
        xCurve s ∈ interior Ω ∧ IsLocalMin (regObj σ a xTrue s δVec) (xCurve s)) ∧
      ContinuousWithinAt xCurve (Set.Ici 0) t ∧
      (0 < t → ContinuousAt xCurve t) := by
  classical
  set T := t + 1
  let sClamped : ℝ → ℝ := fun ε ↦ max 0 (min T (t + ε))
  have hs_cont : Continuous sClamped :=
    continuous_const.max (continuous_const.min (continuous_const.add continuous_id))
  have hs_mem : ∀ ε, sClamped ε ∈ Set.Icc 0 T := fun ε ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hs0 : sClamped 0 = t := by
    dsimp [sClamped, T]
    rw [add_zero, min_eq_right (by linarith), max_eq_right ht]
  let hPert : EuclideanSpace ℝ (Fin D) × ℝ → ℝ := fun p ↦
    regObj σ a xTrue (sClamped p.2) δVec p.1 - regObj σ a xTrue t δVec p.1
  have hh_cont : Continuous hPert :=
    ((continuousOn_regObj_joint σ xTrue T δVec fun n _ ↦ (ha n).continuous).comp_continuous
      (continuous_fst.prodMk (hs_cont.comp continuous_snd)) fun p ↦ ⟨trivial, hs_mem p.2⟩).sub
      ((contDiff_regObj σ xTrue t δVec fun n _ ↦ ha n).continuous.comp continuous_fst)
  have hh_lim : ∀ x ∈ Ω, Tendsto (fun ε ↦ hPert (x, ε)) (𝓝 0) (𝓝 0) := fun x _ ↦ by
    have h0 : hPert (x, 0) = 0 := by simp [hPert, hs0]
    have hcx : Continuous (fun ε : ℝ ↦ hPert (x, ε)) :=
      hh_cont.comp (continuous_const.prodMk continuous_id)
    simpa [h0] using hcx.tendsto 0
  have hx₀_univ : Optimization.IsStrictLocalMinOn (regObj σ a xTrue t δVec) Set.univ x₀ := by
    rw [Optimization.isStrictLocalMinOn_iff] at hx₀_min ⊢
    refine ⟨Set.mem_univ _, ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hx₀_int, hx₀_min.2] with y hy_int hy_min _ hyne
    exact hy_min (interior_subset hy_int) hyne
  obtain ⟨xEps, hev_eps, htend_eps⟩ := lemma_minima_curve_nhdsNE hΩ
    (contDiff_regObj σ xTrue t δVec fun n _ ↦ ha n) hx₀_int hx₀_univ hh_cont
    (fun ε ↦ (contDiff_regObj σ xTrue (sClamped ε) δVec fun n _ ↦ ha n).sub
      (contDiff_regObj σ xTrue t δVec fun n _ ↦ ha n)) hh_lim
  let xCurve : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦ if s = t then x₀ else xEps (s - t)
  have hx₀_loc : IsLocalMin (regObj σ a xTrue t δVec) x₀ :=
    hx₀_min.isLocalMinOn.isLocalMin
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hx₀_int) interior_subset)
  have hshift : Tendsto (fun s ↦ s - t) (𝓝[≠] t) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun _ hs ↦ sub_ne_zero.mpr hs⟩
    have hsub_c : Continuous (fun s : ℝ ↦ s - t) := continuous_id.sub continuous_const
    simpa using (hsub_c.tendsto t).mono_left nhdsWithin_le_nhds
  have hev_s : ∀ᶠ s in 𝓝[Set.Ici 0] t,
      xCurve s ∈ interior Ω ∧ IsLocalMin (regObj σ a xTrue s δVec) (xCurve s) := by
    rw [eventually_nhdsWithin_iff]
    have hev1 : ∀ᶠ s in 𝓝 t, s ≠ t → xEps (s - t) ∈ interior Ω ∧
        IsLocalMin (fun x ↦ regObj σ a xTrue t δVec x + hPert (x, s - t)) (xEps (s - t)) := by
      simpa [eventually_nhdsWithin_iff] using hshift.eventually hev_eps
    filter_upwards [hev1, Metric.ball_mem_nhds t zero_lt_one] with s hs1 hs_ball hs_nn
    by_cases hst : s = t
    · subst hst; simp [xCurve, hx₀_int, hx₀_loc]
    · obtain ⟨hint_s, hloc_s⟩ := hs1 hst
      have hs_le : s ≤ T := by
        have : |s - t| < 1 := by simpa [Real.dist_eq] using hs_ball
        dsimp [T]; linarith [abs_lt.mp this]
      have hs_cl : sClamped (s - t) = s := by
        simp only [sClamped, add_sub_cancel, min_eq_right hs_le, max_eq_right hs_nn]
      have hfeq : (fun x ↦ regObj σ a xTrue t δVec x + hPert (x, s - t)) =
          regObj σ a xTrue s δVec := by ext x; simp [hPert, hs_cl]
      rw [hfeq] at hloc_s; simp [xCurve, hst, hint_s, hloc_s]
  have hcont_at : ContinuousAt xCurve t := by
    rw [ContinuousAt, show xCurve t = x₀ by simp [xCurve], Metric.tendsto_nhds]
    intro r hr
    have hev_r := (Metric.tendsto_nhds.mp (htend_eps.comp hshift)) r hr
    rw [eventually_nhdsWithin_iff] at hev_r
    filter_upwards [hev_r] with s hs
    by_cases hst : s = t
    · simp [xCurve, hst, hr]
    · simpa [xCurve, hst] using hs hst
  exact ⟨xCurve, by simp [xCurve], hev_s, hcont_at.continuousWithinAt, fun _ ↦ hcont_at⟩

private lemma hessianOperator_regObj_clamp_eq {D N : ℕ} (σ : Fin N → ℝ)
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    (xTrue : EuclideanSpace ℝ (Fin D)) {T : ℝ} (δVec : EuclideanSpace ℝ (Fin N))
    (ha : ∀ n ≤ ⌊T⌋₊ + 1, ContDiff ℝ 2 (a n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin D)) :
    TauCeti.hessianOperator (regObj σ a xTrue t δVec) x =
      -(∑ n ∈ Finset.Icc 1 (⌊T⌋₊ + 1), clampWeight n t •
          TauCeti.hessianOperator
            (fun y ↦ 2 * ⟪covInvSqrt σ (a n y), covInvSqrt σ (fullModel a xTrue + δVec)⟫_ℝ) x) +
        ∑ n ∈ Finset.Icc 1 (⌊T⌋₊ + 1), ∑ m ∈ Finset.Icc 1 (⌊T⌋₊ + 1),
          (clampWeight n t * clampWeight m t) •
            TauCeti.hessianOperator
              (fun y ↦ ⟪covInvSqrt σ (a n y), covInvSqrt σ (a m y)⟫_ℝ) x := by
  set M := ⌊T⌋₊ + 1; set rVec := fullModel a xTrue + δVec
  let φ₁ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n y ↦
    2 * ⟪covInvSqrt σ (a n y), covInvSqrt σ rVec⟫_ℝ
  let φ₂ : ℕ → ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n m y ↦
    ⟪covInvSqrt σ (a n y), covInvSqrt σ (a m y)⟫_ℝ
  have hφ₁_c2 : ∀ n ≤ M, ContDiff ℝ 2 (φ₁ n) := fun n hn ↦
    contDiff_const.mul (((covInvSqrt σ).contDiff.comp (ha n hn)).inner ℝ contDiff_const)
  have hφ₂_c2 : ∀ n ≤ M, ∀ m ≤ M, ContDiff ℝ 2 (φ₂ n m) := fun n hn m hm ↦
    ((covInvSqrt σ).contDiff.comp (ha n hn)).inner ℝ ((covInvSqrt σ).contDiff.comp (ha m hm))
  have hM : ⌊t⌋₊ + 1 ≤ M := Nat.add_le_add_right (Nat.floor_mono htT) 1
  let dualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm.toContinuousLinearMap
  have hgrad_eq : ∇ (regObj σ a xTrue t δVec) = fun y ↦
      -(∑ n ∈ Finset.Icc 1 M, clampWeight n t • ∇ (φ₁ n) y) +
        ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
          (clampWeight n t * clampWeight m t) • ∇ (φ₂ n m) y := by
    ext y : 1
    have hfun_eq : regObj σ a xTrue t δVec = fun z ↦
        ‖covInvSqrt σ rVec‖ ^ 2 - ∑ n ∈ Finset.Icc 1 M, clampWeight n t * φ₁ n z +
          ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
            (clampWeight n t * clampWeight m t) * φ₂ n m z := by
      ext z; exact regObj_eq_clamp_sum σ a xTrue ht0 hM δVec z
    have hA : HasFDerivAt (fun z ↦ ∑ n ∈ Finset.Icc 1 M, clampWeight n t * φ₁ n z)
        (∑ n ∈ Finset.Icc 1 M, clampWeight n t • fderiv ℝ (φ₁ n) y) y :=
      HasFDerivAt.fun_sum fun n hn ↦
        (((hφ₁_c2 n (Finset.mem_Icc.mp hn).2).differentiable (by norm_num) y).hasFDerivAt)
          |>.const_mul (clampWeight n t)
    have hB : HasFDerivAt (fun z ↦ ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
          (clampWeight n t * clampWeight m t) * φ₂ n m z)
        (∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
          (clampWeight n t * clampWeight m t) • fderiv ℝ (φ₂ n m) y) y :=
      HasFDerivAt.fun_sum fun n hn ↦ HasFDerivAt.fun_sum fun m hm ↦
        (((hφ₂_c2 n (Finset.mem_Icc.mp hn).2 m (Finset.mem_Icc.mp hm).2).differentiable
          (by norm_num) y).hasFDerivAt).const_mul _
    have hfd : fderiv ℝ (regObj σ a xTrue t δVec) y =
        -(∑ n ∈ Finset.Icc 1 M, clampWeight n t • fderiv ℝ (φ₁ n) y) +
          ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
            (clampWeight n t * clampWeight m t) • fderiv ℝ (φ₂ n m) y := by
      rw [hfun_eq]
      simpa [sub_eq_add_neg] using
        (((hasFDerivAt_const (‖covInvSqrt σ rVec‖ ^ 2) y).fun_sub hA).fun_add hB).fderiv
    change dualInv (fderiv ℝ (regObj σ a xTrue t δVec) y) = _
    rw [hfd, map_add, map_neg, map_sum dualInv, map_sum dualInv]; congr 1
    · congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [map_smul]; rfl
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_sum dualInv]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_smul]; rfl
  rw [← TauCeti.fderiv_gradient, hgrad_eq]
  have hdA : HasFDerivAt (fun y ↦ ∑ n ∈ Finset.Icc 1 M, clampWeight n t • ∇ (φ₁ n) y)
      (∑ n ∈ Finset.Icc 1 M, clampWeight n t • TauCeti.hessianOperator (φ₁ n) x) x :=
    HasFDerivAt.fun_sum fun n hn ↦ by
      have h := (clampWeight n t •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))).hasFDerivAt.comp x
        (((hφ₁_c2 n (Finset.mem_Icc.mp hn).2).contDiffAt (x := x)).hasFDerivAt_gradient)
      rwa [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] at h
  have hdB : HasFDerivAt (fun y ↦ ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
        (clampWeight n t * clampWeight m t) • ∇ (φ₂ n m) y)
      (∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
        (clampWeight n t * clampWeight m t) • TauCeti.hessianOperator (φ₂ n m) x) x :=
    HasFDerivAt.fun_sum fun n hn ↦ HasFDerivAt.fun_sum fun m hm ↦ by
      have h := ((clampWeight n t * clampWeight m t) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))).hasFDerivAt.comp x
        (((hφ₂_c2 n (Finset.mem_Icc.mp hn).2 m (Finset.mem_Icc.mp hm).2).contDiffAt
          (x := x)).hasFDerivAt_gradient)
      rwa [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] at h
  exact (hdA.fun_neg.fun_add hdB).fderiv

private lemma continuousOn_hessianOperator_regObj_joint {D N : ℕ} (σ : Fin N → ℝ)
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    (xTrue : EuclideanSpace ℝ (Fin D)) (T : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (ha : ∀ n ≤ ⌊T⌋₊ + 1, ContDiff ℝ 2 (a n)) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦
        TauCeti.hessianOperator (regObj σ a xTrue p.2 δVec) p.1)
      (Set.univ ×ˢ Set.Icc 0 T) := by
  set M := ⌊T⌋₊ + 1; set rVec := fullModel a xTrue + δVec
  let φ₁ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n y ↦
    2 * ⟪covInvSqrt σ (a n y), covInvSqrt σ rVec⟫_ℝ
  let φ₂ : ℕ → ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n m y ↦
    ⟪covInvSqrt σ (a n y), covInvSqrt σ (a m y)⟫_ℝ
  have hφ₁_c0 : ∀ n ≤ M, Continuous (TauCeti.hessianOperator (φ₁ n)) := fun n hn ↦
    ((contDiff_const.mul (((covInvSqrt σ).contDiff.comp (ha n hn)).inner ℝ
      contDiff_const)).contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have hφ₂_c0 : ∀ n ≤ M, ∀ m ≤ M, Continuous (TauCeti.hessianOperator (φ₂ n m)) :=
    fun n hn m hm ↦ ((((covInvSqrt σ).contDiff.comp (ha n hn)).inner ℝ
      ((covInvSqrt σ).contDiff.comp (ha m hm))).contDiff_hessianOperator
      (m := 0) (by norm_num)).continuous
  let G : EuclideanSpace ℝ (Fin D) × ℝ →
      EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) := fun p ↦
    -(∑ n ∈ Finset.Icc 1 M, clampWeight n p.2 • TauCeti.hessianOperator (φ₁ n) p.1) +
      ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
        (clampWeight n p.2 * clampWeight m p.2) • TauCeti.hessianOperator (φ₂ n m) p.1
  have hG_cont : Continuous G := by
    refine (continuous_sum_finset _ fun n hn ↦ ?_).neg.add
      (continuous_sum_finset _ fun n hn ↦ continuous_sum_finset _ fun m hm ↦ ?_)
    · exact ((continuous_clampWeight n).comp continuous_snd).smul
        ((hφ₁_c0 n (Finset.mem_Icc.mp hn).2).comp continuous_fst)
    · exact (((continuous_clampWeight n).comp continuous_snd).mul
        ((continuous_clampWeight m).comp continuous_snd)).smul
        ((hφ₂_c0 n (Finset.mem_Icc.mp hn).2 m (Finset.mem_Icc.mp hm).2).comp continuous_fst)
  exact hG_cont.continuousOn.congr fun p hp ↦
    hessianOperator_regObj_clamp_eq σ xTrue δVec ha hp.2.1 hp.2.2 p.1

private lemma posDef_coercive_hessianOperator {D : ℕ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x₀ : EuclideanSpace ℝ (Fin D)}
    (hpos : (Optimization.hessianMatrix φ x₀).PosDef) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin D),
      c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator φ x₀ v, v⟫_ℝ := by
  by_cases hD : D = 0
  · subst hD; exact ⟨1, zero_lt_one, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD
    let e0 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD_pos⟩ 1
    have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1).Nonempty := ⟨e0, by simp [e0]⟩
    let qForm : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ ⟪TauCeti.hessianOperator φ x₀ v, v⟫_ℝ
    have hq_cont : Continuous qForm := Continuous.inner
      ((TauCeti.hessianOperator φ x₀).continuous.comp continuous_id) continuous_id
    obtain ⟨uMin, huMin_sph, huMin_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin D)) 1).exists_isMinOn hsph_ne
        hq_cont.continuousOn
    have huMin_norm : ‖uMin‖ = 1 := by simpa [Metric.mem_sphere] using huMin_sph
    have huMin_ne : uMin.ofLp ≠ 0 := fun hz ↦ zero_ne_one <| by
      have : uMin = 0 := by ext i; exact congrFun hz i
      rwa [this, norm_zero] at huMin_norm
    have hq_pos : 0 < qForm uMin := by
      dsimp [qForm]
      rw [TauCeti.inner_hessianOperator_left, Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
      simpa using hpos.dotProduct_mulVec_pos huMin_ne
    refine ⟨qForm uMin, hq_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv, qForm]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_sph : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hle : qForm uMin ≤ qForm (‖v‖⁻¹ • v) := huMin_min hu_sph
      have hsc : qForm (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * qForm v := by
        dsimp [qForm]; rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      rw [hsc] at hle
      calc qForm uMin * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * qForm v * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
        _ = qForm v := by field_simp [hv_pos.ne']

private lemma lt_of_fderiv_eq_zero_of_pos_hessian_ball {D : ℕ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x₀ : EuclideanSpace ℝ (Fin D)} {r : ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (hpos : ∀ z ∈ Metric.ball x₀ r, ∀ v : EuclideanSpace ℝ (Fin D),
      v ≠ 0 → 0 < ⟪TauCeti.hessianOperator φ z v, v⟫_ℝ)
    {x y : EuclideanSpace ℝ (Fin D)} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r)
    (hne : y ≠ x) (hcx : fderiv ℝ φ x = 0) : φ x < φ y := by
  set v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let γ : ℝ → EuclideanSpace ℝ (Fin D) := fun τ ↦ x + τ • v
  have hγ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ Metric.ball x₀ r := fun τ hτ ↦ by
    rw [show γ τ = (1 - τ) • x + τ • y by simp only [γ, v, smul_sub, sub_smul, one_smul]; abel]
    exact (convex_ball x₀ r) hx hy (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hγ_d : ∀ τ : ℝ, HasDerivAt γ v τ := fun τ ↦ by
    simpa [γ] using ((hasDerivAt_id τ).smul_const v).const_add x
  let g : ℝ → ℝ := fun τ ↦ φ (γ τ)
  let g' : ℝ → ℝ := fun τ ↦ fderiv ℝ φ (γ τ) v
  have hg_d : ∀ τ : ℝ, HasDerivAt g (g' τ) τ := fun τ ↦
    ((hφ.differentiable (by norm_num) (γ τ)).hasFDerivAt).comp_hasDerivAt τ (hγ_d τ)
  have hg'_d : ∀ τ : ℝ, HasDerivAt g' (⟪TauCeti.hessianOperator φ (γ τ) v, v⟫_ℝ) τ := fun τ ↦ by
    rw [TauCeti.inner_hessianOperator_left]
    have hf2 := (((hφ.contDiffAt (x := γ τ)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
    simpa [g', Function.comp_def] using
      (hf2.comp_hasDerivAt τ (hγ_d τ)).clm_apply (hasDerivAt_const τ v)
  have hg'_mono : StrictMonoOn g' (Set.Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun τ _ ↦ (hg'_d τ).continuousAt.continuousWithinAt) fun τ hτ ↦ by
        rw [interior_Icc] at hτ; rw [(hg'_d τ).deriv]
        exact hpos (γ τ) (hγ_mem τ (Set.Ioo_subset_Icc_self hτ)) v hv
  have hg_mono : StrictMonoOn g (Set.Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun τ _ ↦ (hg_d τ).continuousAt.continuousWithinAt) fun τ hτ ↦ by
        rw [interior_Icc] at hτ; rw [(hg_d τ).deriv]
        have hgt := hg'_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self hτ) hτ.1
        have hg'0 : g' 0 = 0 := by simp [g', γ, hcx]
        linarith
  have hlt := hg_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_lt_one
  have hg0 : g 0 = φ x := by simp [g, γ]
  have hg1 : g 1 = φ y := by simp [g, γ, v]
  linarith

/-- Local uniqueness and continuity of the local-minimizer branch under positive definiteness of
`Optimization.hessianMatrix (regObj σ a xTrue t δVec) x₀`: there exist radii `r > 0` and `η > 0`
with `Metric.closedBall x₀ r ⊆ interior Ω` and a map `xStar` continuous within `Ici 0` at `t`
such that for every `s ≥ 0` with `|s - t| < η`, `xStar s` is the unique local minimizer of
`regObj σ a xTrue s δVec` in `Metric.ball x₀ r`. -/
theorem exists_unique_continuous_localMin_branch_of_posDef {D N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue : EuclideanSpace ℝ (Fin D)} {t : ℝ} {δVec : EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    (hΩ : IsCompact Ω) (ha : ∀ n, ContDiff ℝ 2 (a n)) (ht : 0 ≤ t)
    (hx₀_int : x₀ ∈ interior Ω)
    (hx₀_min : IsLocalMin (regObj σ a xTrue t δVec) x₀)
    (hpos : (Optimization.hessianMatrix (regObj σ a xTrue t δVec) x₀).PosDef) :
    ∃ (r η : ℝ) (xStar : ℝ → EuclideanSpace ℝ (Fin D)),
      0 < r ∧ 0 < η ∧ Metric.closedBall x₀ r ⊆ interior Ω ∧ xStar t = x₀ ∧
      (∀ s ≥ 0, |s - t| < η →
        xStar s ∈ Metric.ball x₀ r ∧ IsLocalMin (regObj σ a xTrue s δVec) (xStar s) ∧
        ∀ y ∈ Metric.ball x₀ r, IsLocalMin (regObj σ a xTrue s δVec) y → y = xStar s) ∧
      ContinuousWithinAt xStar (Set.Ici 0) t := by
  obtain ⟨c, hc_pos, hc_coerc⟩ := posDef_coercive_hessianOperator hpos
  set T := t + 1
  have hcont_H := continuousOn_hessianOperator_regObj_joint σ xTrue T δVec (fun n _ ↦ ha n)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.continuousWithinAt_iff.mp
    (hcont_H (x₀, t) ⟨trivial, ht, by dsimp [T]; linarith⟩) (c / 2) (half_pos hc_pos)
  obtain ⟨r₁, hr₁_pos, hr₁_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
  set r := min (δ₁ / 2) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (half_pos hr₁_pos)
  have hcb_int : Metric.closedBall x₀ r ⊆ interior Ω :=
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
      ((Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_int)
  set η₁ := min δ₁ 1
  have hη₁_pos : 0 < η₁ := lt_min hδ₁_pos zero_lt_one
  have hstrict_pos : ∀ s ≥ 0, |s - t| < η₁ → ∀ z ∈ Metric.ball x₀ r,
      ∀ v : EuclideanSpace ℝ (Fin D), v ≠ 0 →
        0 < ⟪TauCeti.hessianOperator (regObj σ a xTrue s δVec) z v, v⟫_ℝ := by
    intro s hs0 hst z hz v hv
    have hs_le : s ≤ T := by
      have : |s - t| < 1 := hst.trans_le (min_le_right _ _)
      dsimp [T]; linarith [abs_lt.mp this]
    have hp_dist : dist (z, s) (x₀, t) < δ₁ := by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hz).trans_le
        ((min_le_left _ _).trans (half_le_self hδ₁_pos.le)))
        (by simpa [Real.dist_eq] using hst.trans_le (min_le_left _ _))
    have hnorm_lt : ‖TauCeti.hessianOperator (regObj σ a xTrue s δVec) z -
        TauCeti.hessianOperator (regObj σ a xTrue t δVec) x₀‖ < c / 2 := by
      simpa [dist_eq_norm] using hδ₁_spec ⟨trivial, hs0, hs_le⟩ hp_dist
    set Δ := TauCeti.hessianOperator (regObj σ a xTrue s δVec) z -
      TauCeti.hessianOperator (regObj σ a xTrue t δVec) x₀
    have hdiff_le : |⟪Δ v, v⟫_ℝ| ≤ (c / 2) * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm (Δ v) v).trans <|
        (mul_le_mul_of_nonneg_right (Δ.le_opNorm v) (norm_nonneg v)).trans <| by
          have := mul_le_mul_of_nonneg_right hnorm_lt.le (sq_nonneg ‖v‖); nlinarith
    have hlo := neg_le_of_abs_le hdiff_le
    rw [sub_apply, inner_sub_left] at hlo
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith [hc_coerc v]
  have hx₀_strict : Optimization.IsStrictLocalMinOn (regObj σ a xTrue t δVec) Ω x₀ := by
    rw [Optimization.isStrictLocalMinOn_iff]
    refine ⟨interior_subset hx₀_int, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with y hy_ball _ hyne
    exact lt_of_fderiv_eq_zero_of_pos_hessian_ball
      (contDiff_regObj σ xTrue t δVec fun n _ ↦ ha n)
      (hstrict_pos t ht (by simp [hη₁_pos]))
      (Metric.mem_ball_self hr_pos) hy_ball hyne hx₀_min.fderiv_eq_zero
  obtain ⟨xStar, hxStar_t, hev_star, hcont_star, -⟩ :=
    prop_minima_continuity hΩ ha ht hx₀_int hx₀_strict
  obtain ⟨η_b, hη_b_pos, hη_b_spec⟩ :=
    Metric.continuousWithinAt_iff.mp hcont_star r hr_pos
  obtain ⟨η_s, hη_s_pos, hη_s_spec⟩ :=
    Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_star)
  set η := min η₁ (min η_b η_s)
  have hη_pos : 0 < η := lt_min hη₁_pos (lt_min hη_b_pos hη_s_pos)
  refine ⟨r, η, xStar, hr_pos, hη_pos, hcb_int, hxStar_t, fun s hs0 hst ↦ ?_, hcont_star⟩
  have hst₁ : |s - t| < η₁ := hst.trans_le (min_le_left _ _)
  have hdist_b : dist s t < η_b := by
    simpa [Real.dist_eq] using hst.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist_s : dist s t < η_s := by
    simpa [Real.dist_eq] using hst.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hball_s : xStar s ∈ Metric.ball x₀ r := by
    simpa [hxStar_t] using hη_b_spec hs0 hdist_b
  have hloc_s : IsLocalMin (regObj σ a xTrue s δVec) (xStar s) := (hη_s_spec hdist_s hs0).2
  refine ⟨hball_s, hloc_s, fun y hy_ball hy_loc ↦ ?_⟩
  by_contra hne
  have h1 := lt_of_fderiv_eq_zero_of_pos_hessian_ball
    (contDiff_regObj σ xTrue s δVec fun n _ ↦ ha n) (hstrict_pos s hs0 hst₁)
    hball_s hy_ball hne hloc_s.fderiv_eq_zero
  have h2 := lt_of_fderiv_eq_zero_of_pos_hessian_ball
    (contDiff_regObj σ xTrue s δVec fun n _ ↦ ha n) (hstrict_pos s hs0 hst₁)
    hy_ball hball_s (Ne.symm hne) hy_loc.fderiv_eq_zero
  exact lt_asymm h1 h2

/-! ### 4. Homotopy Continuation via Newton's Method -/

/-- Linear homotopy `t_γ = t₁ + γ (t₂ - t₁)` between truncation indices `t₁` and `t₂`. -/
def continuationTrunc (t₁ t₂ γ : ℝ) : ℝ :=
  t₁ + γ * (t₂ - t₁)

/-- Function-level unfolding equation for `continuationTrunc`. -/
theorem continuationTrunc_def (t₁ t₂ : ℝ) :
    continuationTrunc t₁ t₂ = fun γ ↦ t₁ + γ * (t₂ - t₁) := by rfl

/-- Pointwise evaluation formula for `continuationTrunc`. -/
@[simp, grind =]
theorem continuationTrunc_apply (t₁ t₂ γ : ℝ) :
    continuationTrunc t₁ t₂ γ = t₁ + γ * (t₂ - t₁) := by rfl

private lemma isInvertible_hessianOperator_of_posDef {D : ℕ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hpos : (Optimization.hessianMatrix φ x).PosDef) :
    (TauCeti.hessianOperator φ x).IsInvertible := by
  have hinj : Function.Injective (TauCeti.hessianOperator φ x).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; by_contra hv_ne
    have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv_ne (by ext i; exact congrFun h i)
    have h0 : ⟪TauCeti.hessianOperator φ x v, v⟫_ℝ = 0 := by
      change ⟪(TauCeti.hessianOperator φ x).toLinearMap v, v⟫_ℝ = 0
      rw [LinearMap.mem_ker.mp hv, inner_zero_left]
    rw [TauCeti.inner_hessianOperator_left, Optimization.fderiv_fderiv_eq_dotProduct_mulVec] at h0
    linarith [show 0 < v.ofLp ⬝ᵥ (Optimization.hessianMatrix φ x *ᵥ v.ofLp) by
      simpa using hpos.dotProduct_mulVec_pos hv_lp]
  let eLin := LinearEquiv.ofInjectiveEndo (TauCeti.hessianOperator φ x).toLinearMap hinj
  exact ⟨eLin.toContinuousLinearEquiv, ContinuousLinearMap.ext fun v ↦ by
    change eLin v = TauCeti.hessianOperator φ x v; simp [eLin]⟩

/-- Homotopy continuation along a continuous positive-definite minimizer branch: if `0 ≤ t₁ < t₂`,
each coefficient map `a n` (`n ≤ ⌊t₂⌋₊ + 1`) is `C^3`, and `xCurve` is a continuous curve on
`[0, 1]` of interior local minimizers of `regObj σ a xTrue (continuationTrunc t₁ t₂ γ) δVec` with
positive-definite Hessian matrices, then there exists a finite strictly increasing continuation
schedule `0 = γ₀ < γ₁ < … < γ_M = 1` (`1 ≤ M`) such that at every step `k : Fin M`, Newton's
iteration `TauCeti.newtonIter` on the gradient of the objective at `γ_{k+1}` initialized at
`xCurve γ_k` converges to `xCurve γ_{k+1}`. -/
theorem cor_newton_continuation {D N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue : EuclideanSpace ℝ (Fin D)} {t₁ t₂ : ℝ} {δVec : EuclideanSpace ℝ (Fin N)}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin D)}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂)
    (ha : ∀ n ≤ ⌊t₂⌋₊ + 1, ContDiff ℝ 3 (a n))
    (hx_cont : ContinuousOn xCurve (Set.Icc 0 1))
    (hx_int : ∀ γ ∈ Set.Icc (0 : ℝ) 1, xCurve γ ∈ interior Ω)
    (hx_min : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      IsLocalMin (regObj σ a xTrue (continuationTrunc t₁ t₂ γ) δVec) (xCurve γ))
    (hx_pos : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      (Optimization.hessianMatrix
        (regObj σ a xTrue (continuationTrunc t₁ t₂ γ) δVec) (xCurve γ)).PosDef) :
    ∃ (M : ℕ) (γSeq : Fin (M + 1) → ℝ),
      1 ≤ M ∧ γSeq 0 = 0 ∧ γSeq (Fin.last M) = 1 ∧ StrictMono γSeq ∧
      ∀ k : Fin M,
        (xCurve (γSeq k.castSucc) ∈ interior Ω ∧ xCurve (γSeq k.succ) ∈ interior Ω) ∧
        Tendsto
          (PaperLib.Optimization.newtonIter
            (∇ (regObj σ a xTrue (continuationTrunc t₁ t₂ (γSeq k.succ)) δVec))
            (xCurve (γSeq k.castSucc)))
          atTop (𝓝 (xCurve (γSeq k.succ))) := by
  have ha2 : ∀ n ≤ ⌊t₂⌋₊ + 1, ContDiff ℝ 2 (a n) := fun n hn ↦ (ha n hn).of_le (by norm_num)
  have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  have ht_mem : ∀ γ ∈ Set.Icc (0 : ℝ) 1, continuationTrunc t₁ t₂ γ ∈ Set.Icc 0 t₂ := fun γ hγ ↦ by
    rw [continuationTrunc_apply]
    exact ⟨add_nonneg ht₁ (mul_nonneg hγ.1 hsub_pos.le), by nlinarith [hγ.2]⟩
  obtain ⟨Mx, hMx_spec⟩ :=
    (isCompact_Icc.image_of_continuousOn hx_cont).isBounded.exists_pos_norm_le
  set B : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 (Mx + 1)
  have hB_conv : Convex ℝ B := convex_closedBall 0 (Mx + 1)
  have hB_comp : IsCompact B := isCompact_closedBall 0 (Mx + 1)
  have hx_ball_sub : ∀ γ ∈ Set.Icc (0 : ℝ) 1, Metric.closedBall (xCurve γ) 1 ⊆ B := by
    intro γ hγ y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hyx : ‖y - xCurve γ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hxc : ‖xCurve γ‖ ≤ Mx := hMx_spec.2 (xCurve γ) ⟨γ, hγ, rfl⟩
    calc ‖y‖ = ‖(y - xCurve γ) + xCurve γ‖ := by abel_nf
      _ ≤ ‖y - xCurve γ‖ + ‖xCurve γ‖ := norm_add_le _ _
      _ ≤ Mx + 1 := by linarith
  set M_idx := ⌊t₂⌋₊ + 1; set rVec := fullModel a xTrue + δVec
  let φ₁ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n y ↦
    2 * ⟪covInvSqrt σ (a n y), covInvSqrt σ rVec⟫_ℝ
  let φ₂ : ℕ → ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n m y ↦
    ⟪covInvSqrt σ (a n y), covInvSqrt σ (a m y)⟫_ℝ
  have hterm_bounds : ∀ ψ : EuclideanSpace ℝ (Fin D) → ℝ, ContDiff ℝ 3 ψ →
      ∃ C ≥ 0, (∀ z ∈ B, ‖TauCeti.hessianOperator ψ z‖ ≤ C) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖TauCeti.hessianOperator ψ y - TauCeti.hessianOperator ψ x‖ ≤
          C * ‖y - x‖ := fun ψ hψ ↦ by
    have hc1 : ContDiff ℝ 1 (TauCeti.hessianOperator ψ) :=
      hψ.contDiff_hessianOperator (by norm_num)
    obtain ⟨C_val, hCv⟩ := (hB_comp.image hc1.continuous).isBounded.exists_pos_norm_le
    obtain ⟨C_fd, hCf⟩ := (hB_comp.image
      (hc1.fderiv_right (m := 0) (by norm_num)).continuous).isBounded.exists_pos_norm_le
    refine ⟨max C_val C_fd, le_max_of_le_left hCv.1.le,
      fun z hz ↦ (hCv.2 _ ⟨z, hz, rfl⟩).trans (le_max_left _ _), fun x hx y hy ↦ ?_⟩
    exact hB_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hc1.differentiable one_ne_zero z)
      (fun z hz ↦ (hCf.2 _ ⟨z, hz, rfl⟩).trans (le_max_right _ _)) hx hy
  have hex1 : ∀ n : ℕ, ∃ C ≥ 0, n ≤ M_idx →
      (∀ z ∈ B, ‖TauCeti.hessianOperator (φ₁ n) z‖ ≤ C) ∧
      ∀ x ∈ B, ∀ y ∈ B, ‖TauCeti.hessianOperator (φ₁ n) y -
        TauCeti.hessianOperator (φ₁ n) x‖ ≤ C * ‖y - x‖ := fun n ↦ by
    by_cases hn : n ≤ M_idx
    · obtain ⟨C, hC0, hCb, hCl⟩ := hterm_bounds (φ₁ n)
        (contDiff_const.mul (((covInvSqrt σ).contDiff.comp (ha n hn)).inner ℝ contDiff_const))
      exact ⟨C, hC0, fun _ ↦ ⟨hCb, hCl⟩⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hn⟩
  have hex2 : ∀ n m : ℕ, ∃ C ≥ 0, n ≤ M_idx → m ≤ M_idx →
      (∀ z ∈ B, ‖TauCeti.hessianOperator (φ₂ n m) z‖ ≤ C) ∧
      ∀ x ∈ B, ∀ y ∈ B, ‖TauCeti.hessianOperator (φ₂ n m) y -
        TauCeti.hessianOperator (φ₂ n m) x‖ ≤ C * ‖y - x‖ := fun n m ↦ by
    by_cases hnm : n ≤ M_idx ∧ m ≤ M_idx
    · obtain ⟨C, hC0, hCb, hCl⟩ := hterm_bounds (φ₂ n m)
        (((covInvSqrt σ).contDiff.comp (ha n hnm.1)).inner ℝ
          ((covInvSqrt σ).contDiff.comp (ha m hnm.2)))
      exact ⟨C, hC0, fun _ _ ↦ ⟨hCb, hCl⟩⟩
    · exact ⟨0, le_rfl, fun hn hm ↦ absurd ⟨hn, hm⟩ hnm⟩
  choose C₁ hC₁_nn hC₁_spec using hex1
  choose C₂ hC₂_nn hC₂_spec using hex2
  set M_H : ℝ := 1 + (∑ n ∈ Finset.Icc 1 M_idx, C₁ n) +
    ∑ n ∈ Finset.Icc 1 M_idx, ∑ m ∈ Finset.Icc 1 M_idx, C₂ n m
  have hM_H_pos : 0 < M_H := by
    have s1 : 0 ≤ ∑ n ∈ Finset.Icc 1 M_idx, C₁ n := Finset.sum_nonneg fun n _ ↦ hC₁_nn n
    have s2 : 0 ≤ ∑ n ∈ Finset.Icc 1 M_idx, ∑ m ∈ Finset.Icc 1 M_idx, C₂ n m :=
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hC₂_nn n m
    dsimp [M_H]; linarith
  have hH_unif : ∀ t ∈ Set.Icc (0 : ℝ) t₂,
      (∀ z ∈ B, ‖TauCeti.hessianOperator (regObj σ a xTrue t δVec) z‖ ≤ M_H) ∧
      (∀ x ∈ B, ∀ y ∈ B, ‖TauCeti.hessianOperator (regObj σ a xTrue t δVec) y -
        TauCeti.hessianOperator (regObj σ a xTrue t δVec) x‖ ≤ M_H * ‖y - x‖) := by
    intro t ht
    let S₁ : EuclideanSpace ℝ (Fin D) →
        EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
      fun z ↦ ∑ n ∈ Finset.Icc 1 M_idx, clampWeight n t • TauCeti.hessianOperator (φ₁ n) z
    let S₂ : EuclideanSpace ℝ (Fin D) →
        EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
      fun z ↦ ∑ n ∈ Finset.Icc 1 M_idx, ∑ m ∈ Finset.Icc 1 M_idx,
        (clampWeight n t * clampWeight m t) • TauCeti.hessianOperator (φ₂ n m) z
    have hHeq : ∀ z, TauCeti.hessianOperator (regObj σ a xTrue t δVec) z = -S₁ z + S₂ z :=
      fun z ↦ hessianOperator_regObj_clamp_eq σ xTrue δVec ha2 ht.1 ht.2 z
    have hw₂ : ∀ n m, |clampWeight n t| * |clampWeight m t| ≤ 1 := fun n m ↦ by
      nlinarith [abs_clampWeight_le_one n t, abs_clampWeight_le_one m t,
        abs_nonneg (clampWeight n t), abs_nonneg (clampWeight m t)]
    refine ⟨fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [hHeq z]
      have hb1 : ‖S₁ z‖ ≤ ∑ n ∈ Finset.Icc 1 M_idx, C₁ n :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (abs_clampWeight_le_one n t)
            ((hC₁_spec n (Finset.mem_Icc.mp hn).2).1 z hz) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
      have hb2 : ‖S₂ z‖ ≤ ∑ n ∈ Finset.Icc 1 M_idx, ∑ m ∈ Finset.Icc 1 M_idx, C₂ n m :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m hm ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hw₂ n m)
              ((hC₂_spec n m (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hm).2).1 z hz)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have htri := norm_add_le (-S₁ z) (S₂ z)
      rw [norm_neg] at htri; dsimp [M_H]; linarith
    · rw [hHeq y, hHeq x, show (-S₁ y + S₂ y) - (-S₁ x + S₂ x) = -(S₁ y - S₁ x) + (S₂ y - S₂ x)
        by abel]
      have hl1 : ‖S₁ y - S₁ x‖ ≤ (∑ n ∈ Finset.Icc 1 M_idx, C₁ n) * ‖y - x‖ := by
        dsimp only [S₁]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (abs_clampWeight_le_one n t)
            ((hC₁_spec n (Finset.mem_Icc.mp hn).2).2 x hx y hy) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _)
      have hl2 : ‖S₂ y - S₂ x‖ ≤
          (∑ n ∈ Finset.Icc 1 M_idx, ∑ m ∈ Finset.Icc 1 M_idx, C₂ n m) * ‖y - x‖ := by
        dsimp only [S₂]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m hm ↦ ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hw₂ n m)
          ((hC₂_spec n m (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hm).2).2 x hx y hy)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have htri := norm_add_le (-(S₁ y - S₁ x)) (S₂ y - S₂ x)
      rw [norm_neg] at htri; dsimp [M_H]; nlinarith [norm_nonneg (y - x)]
  let H_curve : ℝ → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) := fun γ ↦
    TauCeti.hessianOperator (regObj σ a xTrue (continuationTrunc t₁ t₂ γ) δVec) (xCurve γ)
  have hH_curve_cont : ContinuousOn H_curve (Set.Icc 0 1) :=
    (continuousOn_hessianOperator_regObj_joint σ xTrue t₂ δVec ha2).comp
      (hx_cont.prodMk (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
      fun γ hγ ↦ ⟨trivial, ht_mem γ hγ⟩
  have hc0 : ContDiffOn ℝ 0 H_curve (Set.Icc 0 1) := contDiffOn_zero.mpr hH_curve_cont
  have hH_inv_cont : ContinuousOn (fun γ ↦ (H_curve γ).inverse) (Set.Icc 0 1) :=
    contDiffOn_zero.mp (hc0.clm_inverse fun γ hγ ↦
      isInvertible_hessianOperator_of_posDef (hx_pos γ hγ))
  obtain ⟨M₀, hM₀_spec⟩ :=
    (isCompact_Icc.image_of_continuousOn hH_inv_cont).isBounded.exists_pos_norm_le
  have hM₀_pos : 0 < M₀ := hM₀_spec.1
  set K : ℝ := 2 * M₀ * M_H
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set δ_x : ℝ := min (1 / (4 * M₀ * M_H)) (1 / (4 * K * K))
  have hδ_x_pos : 0 < δ_x := lt_min (by positivity) (by positivity)
  have hstep_conv : ∀ γ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ γ₂ ∈ Set.Icc (0 : ℝ) 1,
      ‖xCurve γ₁ - xCurve γ₂‖ < δ_x →
      Tendsto (PaperLib.Optimization.newtonIter
        (∇ (regObj σ a xTrue (continuationTrunc t₁ t₂ γ₂) δVec)) (xCurve γ₁))
        atTop (𝓝 (xCurve γ₂)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hdist
    set tStar := continuationTrunc t₁ t₂ γ₂
    have htStar : tStar ∈ Set.Icc (0 : ℝ) t₂ := ht_mem γ₂ hγ₂
    set x₀ := xCurve γ₁; set xStar := xCurve γ₂
    have hx₀_B : x₀ ∈ B := hx_ball_sub γ₁ hγ₁ (Metric.mem_closedBall_self zero_le_one)
    have hxStar_B : xStar ∈ B := hx_ball_sub γ₂ hγ₂ (Metric.mem_closedBall_self zero_le_one)
    set g := ∇ (regObj σ a xTrue tStar δVec)
    have hF_c2 : ContDiff ℝ 2 (regObj σ a xTrue tStar δVec) :=
      contDiff_regObj σ xTrue tStar δVec fun n hn ↦
        ha2 n (hn.trans (Nat.add_le_add_right (Nat.floor_mono htStar.2) 1))
    have hg_diff : ∀ z, DifferentiableAt ℝ g z := fun z ↦
      (hF_c2.contDiffAt (x := z)).hasFDerivAt_gradient.differentiableAt
    have hg_star : g xStar = 0 := by
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm
        (fderiv ℝ (regObj σ a xTrue tStar δVec) xStar) = 0
      rw [(hx_min γ₂ hγ₂).fderiv_eq_zero, map_zero]
    set H_star := H_curve γ₂
    set H₀ := TauCeti.hessianOperator (regObj σ a xTrue tStar δVec) x₀
    have hM₀_bd : ‖H_star.inverse‖ ≤ M₀ := hM₀_spec.2 _ ⟨γ₂, hγ₂, rfl⟩
    have hH_diff : ‖H₀ - H_star‖ ≤ M_H * ‖x₀ - xStar‖ := (hH_unif tStar htStar).2 xStar hxStar_B
      x₀ hx₀_B
    have hmul_lt_half : M₀ * ‖H₀ - H_star‖ < 1 / 2 := by
      have hd1 : ‖x₀ - xStar‖ < 1 / (4 * M₀ * M_H) := hdist.trans_le (min_le_left _ _)
      have h1 := mul_le_mul_of_nonneg_left hH_diff hM₀_pos.le
      have h2 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hd1 hM_H_pos) hM₀_pos
      have h3 : M₀ * (M_H * (1 / (4 * M₀ * M_H))) = 1 / 4 := by
        field_simp [hM₀_pos.ne', hM_H_pos.ne']
      linarith
    have hH_star_inv : H_star.IsInvertible :=
      isInvertible_hessianOperator_of_posDef (hx_pos γ₂ hγ₂)
    have hH₀_inv : H₀.IsInvertible := hH_star_inv.of_mul_norm_sub_lt hM₀_bd (by linarith)
    have hH₀_norm : ‖H₀.inverse‖ ≤ 2 * M₀ :=
      (hH_star_inv.norm_inverse_le_of_mul_norm_sub_lt hM₀_bd (by linarith)).trans
        ((div_le_div_of_nonneg_left hM₀_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith)).trans_eq (by ring))
    obtain ⟨L₀, hL₀⟩ := hH₀_inv
    let L₀Inv : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) := L₀.symm
    have hL₀_symm : L₀Inv = H₀.inverse := by
      dsimp [L₀Inv]; rw [← hL₀, ContinuousLinearMap.inverse_equiv]
    have hL₀_symm_norm : ‖L₀Inv‖ ≤ 2 * M₀ := by rw [hL₀_symm]; exact hH₀_norm
    have hg_x₀_norm : ‖g x₀‖ ≤ M_H * ‖x₀ - xStar‖ := by
      simpa [hg_star] using hB_conv.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hg_diff z)
        (fun z hz ↦ by rw [TauCeti.fderiv_gradient]; exact (hH_unif tStar htStar).1 z hz)
        hxStar_B hx₀_B
    set η := K * ‖x₀ - xStar‖
    have hη_nn : 0 ≤ η := mul_nonneg hK_pos.le (norm_nonneg _)
    have hstep_init : ‖L₀.symm (g x₀)‖ ≤ η :=
      (L₀Inv.le_opNorm (g x₀)).trans
        ((mul_le_mul hL₀_symm_norm hg_x₀_norm (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp [η, K]; ring))
    have hKη : K * η ≤ 1 / 2 := by
      have hd2 : ‖x₀ - xStar‖ < 1 / (4 * K * K) := hdist.trans_le (min_le_right _ _)
      have h1 : K * η < K * (K * (1 / (4 * K * K))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hd2 hK_pos) hK_pos
      have h2 : K * (K * (1 / (4 * K * K))) = 1 / 4 := by field_simp [hK_pos.ne']
      linarith
    have hη_le : η ≤ 1 / 2 := by
      have hd1 : ‖x₀ - xStar‖ < 1 / (4 * M₀ * M_H) := hdist.trans_le (min_le_left _ _)
      have h1 : η < K * (1 / (4 * M₀ * M_H)) := mul_lt_mul_of_pos_left hd1 hK_pos
      have h2 : K * (1 / (4 * M₀ * M_H)) = 1 / 2 := by
        dsimp [K]; field_simp [hM₀_pos.ne', hM_H_pos.ne']; ring
      linarith
    have hcb_B : Metric.closedBall x₀ (PaperLib.Optimization.kantorovichSmallerRoot η K) ⊆ B :=
      (Metric.closedBall_subset_closedBall
        ((PaperLib.Optimization.kantorovichSmallerRoot_le_two_mul_eta hη_nn hK_pos hKη).trans
          (by linarith))).trans (hx_ball_sub γ₁ hγ₁)
    have hkant : PaperLib.Optimization.HasKantorovichConditionOn B x₀ L₀ η K g := by
      refine ⟨hB_conv, hx₀_B, hη_nn, hK_pos, hKη, hcb_B, fun z _ ↦ hg_diff z,
        by rw [TauCeti.fderiv_gradient]; exact hL₀.symm, hstep_init, fun x hx y hy ↦ ?_⟩
      rw [TauCeti.fderiv_gradient, TauCeti.fderiv_gradient]
      exact (ContinuousLinearMap.opNorm_comp_le L₀Inv _).trans
        ((mul_le_mul hL₀_symm_norm ((hH_unif tStar htStar).2 x hx y hy)
          (norm_nonneg _) (by positivity)).trans_eq (by dsimp [K]; ring))
    have hdist_larger : ‖xStar - x₀‖ < PaperLib.Optimization.kantorovichLargerRoot η K := by
      rw [norm_sub_rev]
      have hd1 : ‖x₀ - xStar‖ < 1 / (4 * M₀ * M_H) := hdist.trans_le (min_le_left _ _)
      have hlt_inv : 1 / (4 * M₀ * M_H) < K⁻¹ := by
        dsimp [K]; rw [← one_div]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith [mul_pos hM₀_pos hM_H_pos])
      exact (hd1.trans hlt_inv).trans_le
        (PaperLib.Optimization.inv_le_kantorovichLargerRoot hK_pos)
    rw [hkant.eq_kantorovichLimit_of_apply_eq_zero hxStar_B hg_star hdist_larger]
    exact hkant.tendsto_newtonIter
  obtain ⟨δ_γ, hδ_γ_pos, hδ_γ_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont) δ_x hδ_x_pos
  set M : ℕ := ⌊1 / δ_γ⌋₊ + 1
  have hM_pos : 0 < (M : ℝ) := by dsimp [M]; positivity
  have hstep_lt : 1 / (M : ℝ) < δ_γ := by
    have hgt : 1 / δ_γ < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one (1 / δ_γ)
    exact (one_div_lt hM_pos hδ_γ_pos).mpr hgt
  let γSeq : Fin (M + 1) → ℝ := fun j ↦ (j : ℝ) / (M : ℝ)
  have hγ_mem : ∀ j : Fin (M + 1), γSeq j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj_le⟩
  refine ⟨M, γSeq, Nat.succ_le_succ (Nat.zero_le _), by simp [γSeq],
    by simp only [γSeq, Fin.val_last]; exact div_self hM_pos.ne',
    fun i j hij ↦ div_lt_div_of_pos_right (by exact_mod_cast hij) hM_pos, fun k ↦ ?_⟩
  refine ⟨⟨hx_int _ (hγ_mem k.castSucc), hx_int _ (hγ_mem k.succ)⟩,
    hstep_conv _ (hγ_mem k.castSucc) _ (hγ_mem k.succ) ?_⟩
  rw [← dist_eq_norm]
  refine hδ_γ_spec _ (hγ_mem k.castSucc) _ (hγ_mem k.succ) ?_
  have hdiff : γSeq k.succ - γSeq k.castSucc = 1 / (M : ℝ) := by
    simp only [γSeq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [Real.dist_eq, abs_sub_comm, hdiff, abs_of_pos (one_div_pos.mpr hM_pos)]
  exact hstep_lt

end Papers.arxiv_1612_05834
