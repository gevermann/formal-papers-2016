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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Nonexistence and Exterior Lower Bounds for Sublinear Choquard Equations

This module formalizes Section 2 (nonexistence via iterated polynomial lower decay bounds) and the
critical-hyperbola nonexistence boundary for Huyuan Chen and Feng Zhou, *"Isolated singularities of
positive solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`, in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `pos_of_isClassicalPuncturedChoquardSol`: strict positivity on `ℝ^N \ {0}` of any nonnegative
  nontrivial classical punctured solution.
* `laplacian_rpow_one_sub_le`, `rieszPotential_le_helmholtz_rpow_one_sub`: linearization of the
  sublinear Choquard PDE via `w = u ^ (1 - q)`, giving `-Δ w + (1 - q) w ≥ (1 - q) I_α[u^p]`.
* `le_of_exterior_helmholtz_le`, `le_of_exterior_helmholtz_le_of_tendsto`: exterior comparison
  principle for `-Δ + c` (`c ≥ 0`) on `{x | R₀ ≤ ‖x‖}` via compact annuli and `cocompact` tails.
* `exists_lower_bound_riesz_sublinear`, `exists_lower_bound_tauZero`: exterior polynomial lower
  bound `u(x) ≥ b₀ ‖x‖ ^ (-((N - α) / (1 - q)))` and its `τ₀` consequence without regime
  restrictions.
* `exists_lower_bound_tauSeq_succ`: one-step decay-exponent improvement from `τ_j < -α / p` to
  `τ_{j+1}`.
* `eq_zero_of_isClassicalPuncturedChoquardSol`: nonexistence of nonnegative nontrivial classical
  punctured solutions in the sublinear nonexistence regime.
* `eq_zero_of_critical_hyperbola`, `critical_hyperbola_counterexample_thm13`: nonexistence along
  the critical hyperbola `(1 - α / N) * p + q = 1` via iterated logarithmic lower bounds, refuting
  the existence statement on that boundary at `N = 3`, `α = 3 / 2`, `p = 2 / 3`, `q = 2 / 3`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Proposition 2.1, Remark 2.1: `exists_lower_bound_tauZero`,
  `exists_lower_bound_riesz_sublinear`, and `pos_of_isClassicalPuncturedChoquardSol`.
* Proposition 2.2: `exists_lower_bound_tauSeq_succ`.
* Theorem 1.1: `eq_zero_of_isClassicalPuncturedChoquardSol`.
* Theorem 1.3 (critical boundary `(1 - α / N) * p + q = 1` of Eq. (1.4)):
  `eq_zero_of_critical_hyperbola` and `critical_hyperbola_counterexample_thm13`.

## Formalization notes

* **Sign of `∂_t f` in the comparison steps of Propositions 2.1 and 2.2**: The proofs of
  Proposition 2.1 and Proposition 2.2 assert that `t ↦ A t^q - t` is decreasing on
  `(0, (A q) ^ (1 / (1 - q)))`; however, for `q ∈ (0, 1)`, `q - 1 < 0`, so `∂_t (A t^q - t) > 0`
  there and the function is strictly increasing. Passing to `w = u ^ (1 - q)` gives
  `-Δ w + (1 - q) w ≥ (1 - q) I_α[u^p]` (`rieszPotential_le_helmholtz_rpow_one_sub`), allowing a
  direct linear exterior comparison (`le_of_exterior_helmholtz_le`) without any `C²`
  sublevel-boundary assumption. Proposition 2.2 also writes `|τ_j(τ_j + N - 2)|` in place of
  `|τ_{j+1}(τ_{j+1} + N - 2)|` in the barrier Laplacian estimate; the `w = u ^ (1 - q)` route
  uses the exact exponent `(1 - q) τ_{j+1} = α + p τ_j`.
* **Nonexistence on the critical boundary `(1 - α / N) * p + q = 1` of Theorem 1.3**: Theorem
  1.3 assumes `(p, q) ∈ (0, N / (N - 2)) × (0, 1)`, Eq. (1.4), and `p + q < (N + α) / (N - 2)`
  and asserts existence of positive singular solutions for small `k > 0`. On the boundary hyperbola
  `(1 - α / N) * p + q = 1`, iterated logarithmic barriers yield `u(x) ≥ b_j ‖x‖ ^ (-N / p) *
  (log ‖x‖) ^ γ_j` with `γ_j` growing geometrically at ratio `p / (1 - q) > 1` while `-log b_j`
  grows at most proportionally to `(p / (1 - q)) ^ j`, forcing `u` to blow up at a sufficiently
  large radius (`eq_zero_of_critical_hyperbola`). In particular, `N = 3`, `α = 3 / 2`, `p = 2 / 3`,
  `q = 2 / 3` satisfies every hypothesis of Theorem 1.3 yet admits no positive classical
  solution (`critical_hyperbola_counterexample_thm13`).
-/

public section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set Topology
open scoped ContDiff Gradient

section MaximumAndComparison

/-- Unit vector along coordinate `0` in `EuclideanSpace ℝ (Fin N)` when `0 < N`. -/
private noncomputable def unitVec {N : ℕ} (hN : 0 < N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)

private lemma norm_unitVec {N : ℕ} (hN : 0 < N) : ‖unitVec hN‖ = 1 := by
  simp [unitVec]

private lemma unitVec_ne_zero {N : ℕ} (hN : 0 < N) : unitVec hN ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_unitVec hN, norm_zero] at this
  exact one_ne_zero this

/-- For `N > 0`, a function nonnegative away from `0` satisfies `0 ≤ u y ^ p` a.e. -/
private lemma ae_nonneg_rpow_of_ne_zero {N : ℕ} (hN : 0 < N) (p : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u y ^ p := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))] with y hy
  exact Real.rpow_nonneg (hnn y hy) p

/-- The Riesz integral over any set `S` is bounded above by `rieszPotentialReal` when `u` is
nonnegative away from `0` and Riesz integrable at `x`. -/
private lemma setIntegral_riesz_le_rieszPotentialReal {N : ℕ} (hN : 0 < N) {α p : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hnn : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 ≤ u y)
    {x : EuclideanSpace ℝ (Fin N)} (hint : IsRieszIntegrableAt α (fun y ↦ u y ^ p) x)
    {S : Set (EuclideanSpace ℝ (Fin N))} :
    ∫ y in S, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤
      rieszPotentialReal α (fun y ↦ u y ^ p) x := by
  rw [rieszPotentialReal_def]
  refine setIntegral_le_integral ((isRieszIntegrableAt_iff α _ x).mp hint) ?_
  filter_upwards [ae_nonneg_rpow_of_ne_zero hN p hnn] with y hy
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy

/-- A continuous function strictly positive on `ℝ^N \ {0}` attains a positive minimum on any
sphere of radius `r > 0` when `0 < N`. -/
private lemma exists_min_pos_on_sphere {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hwcont : ContinuousOn w ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hwpos : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 < w y) :
    ∃ m > 0, ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ = r → m ≤ w y := by
  have hsub :
      sphere (0 : EuclideanSpace ℝ (Fin N)) r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := by
    intro y hy
    rw [mem_sphere_iff_norm, sub_zero] at hy
    exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (hy ▸ hr))
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin N)) r).Nonempty := ⟨r • unitVec hN, by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_unitVec hN, mul_one,
      Real.norm_of_nonneg hr.le]⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) r).exists_isMinOn
    hne (hwcont.mono hsub)
  exact ⟨w y₀, hwpos y₀ (mem_compl_singleton_iff.mp (hsub hy₀)),
    fun y hy ↦ hmin (by simpa [mem_sphere_iff_norm] using hy)⟩

/-- A continuous function strictly positive on `ℝ^N \ {0}` attains a positive minimum on any
closed annulus `r₁ ≤ ‖y‖ ≤ r₂` with `0 < r₁ ≤ r₂` when `0 < N`. -/
private lemma exists_min_pos_on_annulus {N : ℕ} (hN : 0 < N) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hwcont : ContinuousOn w ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hwpos : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 < w y) :
    ∃ m > 0, ∀ y : EuclideanSpace ℝ (Fin N), r₁ ≤ ‖y‖ → ‖y‖ ≤ r₂ → m ≤ w y := by
  set K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 r₂ \ ball 0 r₁
  have hsub : K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (hr₁.trans_le (by
      simpa [mem_ball, dist_zero_right, not_lt] using hy.2)))
  have hne : K.Nonempty := by
    refine ⟨r₁ • unitVec hN, ?_⟩
    have hn : ‖r₁ • unitVec hN‖ = r₁ := by
      rw [norm_smul, norm_unitVec hN, mul_one, Real.norm_of_nonneg hr₁.le]
    exact ⟨by simpa [mem_closedBall, dist_zero_right, hn] using hr₁₂,
      by simp [mem_ball, dist_zero_right, hn]⟩
  obtain ⟨y₀, hy₀, hmin⟩ := ((isCompact_closedBall 0 r₂).diff isOpen_ball).exists_isMinOn
    hne (hwcont.mono hsub)
  refine ⟨w y₀, hwpos y₀ (mem_compl_singleton_iff.mp (hsub hy₀)), fun y hy₁ hy₂ ↦ hmin ⟨?_, ?_⟩⟩
  · simpa [mem_closedBall, dist_zero_right] using hy₂
  · simpa [mem_ball, dist_zero_right, not_lt] using hy₁

/-- Every nonnegative, nontrivial classical punctured solution of the Choquard equation in
dimension `N ≥ 3` is strictly positive everywhere on `ℝ^N \ {0}`. -/
theorem pos_of_isClassicalPuncturedChoquardSol {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hne : ∃ x₀ : EuclideanSpace ℝ (Fin N), x₀ ≠ 0 ∧ u x₀ ≠ 0) :
    ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x := by
  intro a ha; by_contra hle; push Not at hle
  have hua : u a = 0 := le_antisymm hle (hnn a ha)
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin N)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  have hconn : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
  have hae := ae_nonneg_rpow_of_ne_zero (by omega : 0 < N) p hnn
  have hsuper : ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))),
      Δ u x + fderiv ℝ u x 0 ≤ (1 : ℝ) * u x := fun x hx ↦ by
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    have hnonneg : 0 ≤ -Δ u x + u x := by
      rw [hu.eq hx0]
      exact mul_nonneg (rieszPotentialReal_nonneg_of_ae hae) (Real.rpow_nonneg (hnn x hx0) q)
    simp only [map_zero, add_zero, one_mul]; linarith
  have heq_zero := TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
    (c := fun _ ↦ (1 : ℝ)) (b := 0) isOpen_compl_singleton (mem_compl_singleton_iff.mpr ha)
    hconn (fun x hx ↦ (hu.contDiffOn x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx))
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ isBoundedUnder_const)
    (fun _ _ ↦ by simpa only [Pi.zero_apply, norm_zero] using isBoundedUnder_const)
    hsuper (hua ▸ le_rfl) (fun y hy ↦ by rw [hua]; exact hnn y (mem_compl_singleton_iff.mp hy))
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  exact hux₀ (by simpa [hua] using heq_zero (mem_compl_singleton_iff.mpr hx₀))

/-- Concave-power Laplacian inequality for `q ∈ [0, 1)`: if `u` is `C²` and strictly positive at
`x`, then `y ↦ u y ^ (1 - q)` is `C²` at `x` and
`(1 - q) * u x ^ (-q) * (-Δ u x) ≤ -Δ (fun y ↦ u y ^ (1 - q)) x`. -/
theorem laplacian_rpow_one_sub_le {N : ℕ} {q : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hucd : ContDiffAt ℝ 2 u x) (hupos : 0 < u x) :
    ContDiffAt ℝ 2 (fun y ↦ u y ^ (1 - q)) x ∧
      (1 - q) * u x ^ (-q) * (-Δ u x) ≤ -Δ (fun y ↦ u y ^ (1 - q)) x := by
  let F : ℝ → ℝ := fun t ↦ t ^ (1 - q)
  have hFcd : ContDiffAt ℝ 2 F (u x) := Real.contDiffAt_rpow_const_of_ne hupos.ne'
  refine ⟨hFcd.comp x hucd, ?_⟩
  have hcomp := hFcd.laplacian_comp hucd
  have hFderiv_ev : deriv F =ᶠ[𝓝 (u x)] fun t : ℝ ↦ (1 - q) * t ^ (-q) := by
    filter_upwards [Ioi_mem_nhds hupos] with t ht
    simpa [F, show (1 - q) - 1 = -q by ring] using
      (Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl ht.ne')).deriv
  have hFderiv : deriv F (u x) = (1 - q) * u x ^ (-q) := hFderiv_ev.self_of_nhds
  have hFderiv2 : deriv (deriv F) (u x) = -q * (1 - q) * u x ^ (-q - 1) := by
    rw [hFderiv_ev.deriv_eq]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hupos.ne')).const_mul (1 - q)).deriv
  have hFderiv2_nonpos : deriv (deriv F) (u x) ≤ 0 := by
    rw [hFderiv2]
    nlinarith [mul_nonneg hq₀ (sub_pos.mpr hq₁).le, Real.rpow_nonneg hupos.le (-q - 1)]
  have hterm : deriv (deriv F) (u x) * ‖∇ u x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hFderiv2_nonpos (sq_nonneg _)
  change -Δ (F ∘ u) x ≥ _; rw [hcomp, hFderiv]; linarith

/-- Linearized exterior differential inequality for positive punctured Choquard solutions when
`q ∈ [0, 1)`: setting `w = u ^ (1 - q)`, we have
`(1 - q) * I_α[u^p](x) ≤ -Δ w x + (1 - q) * w x` for every `x ≠ 0`. -/
theorem rieszPotential_le_helmholtz_rpow_one_sub {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    (1 - q) * rieszPotentialReal α (fun y ↦ u y ^ p) x ≤
      -Δ (fun y ↦ u y ^ (1 - q)) x + (1 - q) * u x ^ (1 - q) := by
  have hux : 0 < u x := hpos x hx
  have hucd : ContDiffAt ℝ 2 u x :=
    (hu.contDiffOn x (mem_compl_singleton_iff.mpr hx)).contDiffAt
      (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hx))
  have hlap := (laplacian_rpow_one_sub_le hq₀ hq₁ hucd hux).2
  have hpow1 : u x ^ (-q) * u x = u x ^ (1 - q) := by
    calc u x ^ (-q) * u x = u x ^ (-q) * u x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u x ^ (-q + 1) := (Real.rpow_add hux _ _).symm
      _ = u x ^ (1 - q) := by ring_nf
  have hpowq : u x ^ (-q) * u x ^ q = 1 := by
    rw [← Real.rpow_add hux, neg_add_cancel, Real.rpow_zero]
  calc (1 - q) * rieszPotentialReal α (fun y ↦ u y ^ p) x
      = (1 - q) * u x ^ (-q) * (rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) := by
        rw [mul_assoc, mul_left_comm (u x ^ (-q)), hpowq, mul_one]
    _ = (1 - q) * u x ^ (-q) * (-Δ u x + u x) := by rw [hu.eq hx]
    _ = (1 - q) * u x ^ (-q) * (-Δ u x) + (1 - q) * (u x ^ (-q) * u x) := by ring
    _ = (1 - q) * u x ^ (-q) * (-Δ u x) + (1 - q) * u x ^ (1 - q) := by rw [hpow1]
    _ ≤ -Δ (fun y ↦ u y ^ (1 - q)) x + (1 - q) * u x ^ (1 - q) := by linarith

/-- Continuity and `C²` regularity of `u ^ (1 - q)` on `{0}ᶜ` for positive solutions. -/
private lemma contDiffAt_and_continuousOn_rpow_one_sub {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x) :
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ContDiffAt ℝ 2 (fun y ↦ u y ^ (1 - q)) x) ∧
      ContinuousOn (fun y ↦ u y ^ (1 - q)) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := by
  have hcd : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      ContDiffAt ℝ 2 (fun y ↦ u y ^ (1 - q)) x := fun x hx ↦
    (laplacian_rpow_one_sub_le hq₀ hq₁
      ((hu.contDiffOn x (mem_compl_singleton_iff.mpr hx)).contDiffAt
        (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hx))) (hpos x hx)).1
  exact ⟨hcd, fun x hx ↦ (hcd x (mem_compl_singleton_iff.mp hx)).continuousAt.continuousWithinAt⟩

/-- Exterior comparison principle for the Helmholtz operator `-Δ + c` (`c ≥ 0`) on
`{x | R₀ ≤ ‖x‖}`: if `v` and `w` are continuous on `{x | R₀ ≤ ‖x‖}`, `C²` on `{x | R₀ < ‖x‖}`,
satisfy `-Δ v + c v ≤ -Δ w + c w` on `{x | R₀ < ‖x‖}`, `v ≤ w` on `‖x‖ = R₀`, and `v ≤ w + ε`
for sufficiently large `‖x‖`, then `v ≤ w` everywhere on `{x | R₀ ≤ ‖x‖}`. -/
theorem le_of_exterior_helmholtz_le {N : ℕ} {R₀ c : ℝ}
    {v w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 1 ≤ N) (hR₀ : 0 < R₀) (hc : 0 ≤ c)
    (hvcont : ContinuousOn v {x | R₀ ≤ ‖x‖})
    (hwcont : ContinuousOn w {x | R₀ ≤ ‖x‖})
    (hvcd : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hwcd : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ → ContDiffAt ℝ 2 w x)
    (hineq : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ →
      -Δ v x + c * v x ≤ -Δ w x + c * w x)
    (hbdry : ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ = R₀ → v x ≤ w x)
    (htail : ∀ ε > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → v x ≤ w x + ε) :
    ∀ x : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖x‖ → v x ≤ w x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simpa [finrank_euclideanSpace_fin] using (by omega : 0 < N))
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨R₁, _, hR₁⟩ := htail ε hε
  set R : ℝ := max (R₀ + 1) (max R₁ (‖x‖ + 1))
  have hR₁_le_R : R₁ ≤ R := (le_max_left R₁ (‖x‖ + 1)).trans (le_max_right _ _)
  set K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R \ ball 0 R₀
  have hK : IsCompact K := (isCompact_closedBall 0 R).diff isOpen_ball
  have hKsub : K ⊆ {y : EuclideanSpace ℝ (Fin N) | R₀ ≤ ‖y‖} := fun y hy ↦ by
    simpa [mem_ball, dist_zero_right, not_lt] using hy.2
  have hxK : x ∈ K := by
    refine ⟨?_, by simpa [mem_ball, dist_zero_right, not_lt] using hx⟩
    have hnorm_le : ‖x‖ ≤ R := by
      linarith [le_max_right R₁ (‖x‖ + 1), le_max_right (R₀ + 1) (max R₁ (‖x‖ + 1))]
    simpa [mem_closedBall, dist_zero_right] using hnorm_le
  have hint : ∀ ⦃y : EuclideanSpace ℝ (Fin N)⦄, y ∈ interior K → R₀ < ‖y‖ := by
    intro y hy
    have hsub_compl : K ⊆ (ball (0 : EuclideanSpace ℝ (Fin N)) R₀)ᶜ := fun _ h ↦ h.2
    have hyc : y ∈ interior ((ball (0 : EuclideanSpace ℝ (Fin N)) R₀)ᶜ) :=
      interior_mono hsub_compl hy
    rw [interior_compl, closure_ball (0 : EuclideanSpace ℝ (Fin N)) hR₀.ne'] at hyc
    simpa [mem_closedBall, dist_zero_right, not_le] using hyc
  have hfront : ∀ ⦃y : EuclideanSpace ℝ (Fin N)⦄, y ∈ frontier K → ‖y‖ = R₀ ∨ ‖y‖ = R := by
    intro y hy
    rw [(isClosed_closedBall.sdiff isOpen_ball).frontier_eq] at hy
    have hy_mem : R₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R :=
      ⟨hKsub hy.1, by simpa [mem_closedBall, dist_zero_right] using hy.1.1⟩
    set U : Set (EuclideanSpace ℝ (Fin N)) := {z | R₀ < ‖z‖ ∧ ‖z‖ < R}
    have hUK : U ⊆ K := fun z hz ↦ ⟨by simpa [mem_closedBall, dist_zero_right] using hz.2.le,
      by simpa [mem_ball, dist_zero_right, not_lt] using hz.1.le⟩
    have hyU : y ∉ U := fun h ↦ hy.2
      (interior_maximal hUK ((isOpen_Ioo (a := R₀) (b := R)).preimage continuous_norm) h)
    simp only [U, mem_ofPred_eq, not_and_or, not_lt] at hyU
    exact hyU.elim (fun h ↦ Or.inl (le_antisymm h hy_mem.1))
      (fun h ↦ Or.inr (le_antisymm hy_mem.2 h))
  have hle_diff : (v - w) x ≤ ε := by
    refine TauCeti.le_of_mul_le_laplacian_le_frontier (c := fun _ ↦ c) (f := v - w) hK hε.le
      ((hvcont.sub hwcont).mono hKsub) (fun y hy ↦ (hvcd y (hint hy)).sub (hwcd y (hint hy)))
      (fun _ _ ↦ hc) (fun y hy ↦ ?_) (fun y hy ↦ ?_) hxK
    · have hyR := hint hy
      rw [(hvcd y hyR).laplacian_sub (hwcd y hyR), Pi.sub_apply]
      linarith [hineq y hyR]
    · rw [Pi.sub_apply]
      exact (hfront hy).elim (fun h ↦ (sub_nonpos.mpr (hbdry y h)).trans hε.le)
        (fun h ↦ by linarith [hR₁ y (h ▸ hR₁_le_R)])
  rw [Pi.sub_apply] at hle_diff
  linarith

/-- Convenience form of `le_of_exterior_helmholtz_le` when `v` tends to `0` at infinity and `w` is
nonnegative on `{x | R₀ ≤ ‖x‖}`. -/
theorem le_of_exterior_helmholtz_le_of_tendsto {N : ℕ} {R₀ c : ℝ}
    {v w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 1 ≤ N) (hR₀ : 0 < R₀) (hc : 0 ≤ c)
    (hvcont : ContinuousOn v {x | R₀ ≤ ‖x‖})
    (hwcont : ContinuousOn w {x | R₀ ≤ ‖x‖})
    (hvcd : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hwcd : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ → ContDiffAt ℝ 2 w x)
    (hineq : ∀ x : EuclideanSpace ℝ (Fin N), R₀ < ‖x‖ →
      -Δ v x + c * v x ≤ -Δ w x + c * w x)
    (hbdry : ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ = R₀ → v x ≤ w x)
    (hv_tend : Tendsto v (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0))
    (hw_nn : ∀ x : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖x‖ → 0 ≤ w x) :
    ∀ x : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖x‖ → v x ≤ w x := by
  refine le_of_exterior_helmholtz_le hN hR₀ hc hvcont hwcont hvcd hwcd hineq hbdry ?_
  intro ε hε
  obtain ⟨R, _, hR⟩ := tendsto_cocompact_iff_forall_norm_le.mp hv_tend ε hε
  refine ⟨max R R₀, lt_of_lt_of_le hR₀ (le_max_right R R₀), fun x hx ↦ ?_⟩
  have hvx : v x < ε := (abs_lt.mp (by simpa using hR x ((le_max_left R R₀).trans hx))).2
  have hwx : 0 ≤ w x := hw_nn x ((le_max_right R R₀).trans hx)
  linarith

end MaximumAndComparison

section LowerDecayBounds

/-- Shared Helmholtz comparison step for exterior polynomial lower bounds: if `u > 0` on
`ℝ^N \ {0}` solves the punctured Choquard equation and `a * ‖x‖ ^ s ≤ I_α[u^p](x)` on
`‖x‖ ≥ 1` with `s < 0`, then `u(x) ≥ b * ‖x‖ ^ (s / (1 - q))` for all `‖x‖ ≥ 1` and some
`b > 0`. -/
private lemma rpow_lower_bound_of_riesz_lower {N : ℕ} {α p q s a : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hs : s < 0) (ha : 0 < a)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x)
    (hI : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      a * ‖x‖ ^ s ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x) :
    ∃ b > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → b * ‖x‖ ^ (s / (1 - q)) ≤ u x := by
  have hNpos : 0 < N := by omega
  have h1N : 1 ≤ N := by omega
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ (1 - q)
  obtain ⟨hwcd_all, hwcont⟩ := contDiffAt_and_continuousOn_rpow_one_sub hq₀ hq₁ hu hpos
  have hwpos : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 < w y :=
    fun y hy ↦ Real.rpow_pos_of_pos (hpos y hy) _
  obtain ⟨m₁, hm₁, hm₁_le⟩ := exists_min_pos_on_sphere hNpos zero_lt_one hwcont hwpos
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  set Kconst : ℝ := |s * (s + (N : ℝ) - 2)| + (1 - q)
  have hKconst : 0 < Kconst := add_pos_of_nonneg_of_pos (abs_nonneg _) h1q
  set B : ℝ := min m₁ (((1 - q) * a) / Kconst)
  have hB : 0 < B := lt_min hm₁ (div_pos (mul_pos h1q ha) hKconst)
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ B * ‖y‖ ^ s
  have hvcont : ContinuousOn v {y : EuclideanSpace ℝ (Fin N) | 1 ≤ ‖y‖} := fun y hy ↦
    (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hy)))))
      ).continuousWithinAt
  have hwcont1 : ContinuousOn w {y : EuclideanSpace ℝ (Fin N) | 1 ≤ ‖y‖} := hwcont.mono
    fun y hy ↦ mem_compl_singleton_iff.mpr (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hy))
  have hvcd : ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → ContDiffAt ℝ 2 v y := fun y hy ↦
    contDiffAt_const.mul ((contDiffAt_norm ℝ
      (norm_pos_iff.mp (zero_lt_one.trans hy))).rpow_const_of_ne
      (norm_ne_zero_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans hy))))
  have hwcd : ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → ContDiffAt ℝ 2 w y := fun y hy ↦
    hwcd_all y (norm_pos_iff.mp (zero_lt_one.trans hy))
  have hineq : ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ →
      -Δ v y + (1 - q) * v y ≤ -Δ w y + (1 - q) * w y := fun y hy ↦ by
    have hyn : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hy)
    have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyn
    have hΔv : Δ v y = B * (s * (s + (N : ℝ) - 2) * ‖y‖ ^ (s - 2)) := by
      have hsmul : Δ v y = B • Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ s) y :=
        laplacian_smul B ((contDiffAt_norm ℝ hyn).rpow_const_of_ne (norm_ne_zero_iff.mpr hyn))
      rw [hsmul, TauCeti.laplacian_norm_rpow_of_ne s hyn, finrank_euclideanSpace_fin, smul_eq_mul]
    have hpow2 : ‖y‖ ^ (s - 2) ≤ ‖y‖ ^ s := by
      calc ‖y‖ ^ (s - 2) = ‖y‖ ^ s * ‖y‖ ^ (-2 : ℝ) := by rw [← Real.rpow_add hnorm_pos]; ring_nf
        _ ≤ ‖y‖ ^ s * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hy.le (by norm_num))
            (Real.rpow_nonneg hnorm_pos.le _)
        _ = ‖y‖ ^ s := mul_one _
    have hneg_le : -(s * (s + (N : ℝ) - 2)) * ‖y‖ ^ (s - 2) ≤
        |s * (s + (N : ℝ) - 2)| * ‖y‖ ^ s :=
      (mul_le_mul_of_nonneg_right (neg_le_abs _) (Real.rpow_nonneg hnorm_pos.le _)).trans
        (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _))
    have hv_bound : -Δ v y + (1 - q) * v y ≤ B * Kconst * ‖y‖ ^ s := by
      rw [hΔv]; simp only [v, Kconst]; nlinarith [hB.le]
    have hB_le : B * Kconst ≤ (1 - q) * a :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hKconst.le).trans_eq
        (div_mul_cancel₀ _ hKconst.ne')
    calc -Δ v y + (1 - q) * v y ≤ B * Kconst * ‖y‖ ^ s := hv_bound
      _ ≤ (1 - q) * a * ‖y‖ ^ s :=
          mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hnorm_pos.le _)
      _ ≤ (1 - q) * rieszPotentialReal α (fun z ↦ u z ^ p) y := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hI y hy.le) h1q.le
      _ ≤ -Δ w y + (1 - q) * w y := rieszPotential_le_helmholtz_rpow_one_sub hq₀ hq₁ hu hpos hyn
  have hbdry : ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ = 1 → v y ≤ w y := fun y hy ↦ by
    simp only [v, hy, Real.one_rpow, mul_one]; exact (min_le_left _ _).trans (hm₁_le y hy)
  have hv_tend : Tendsto v (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    rw [tendsto_cocompact_iff_norm_atTop]
    exact (by simpa [mul_zero, neg_neg] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).const_mul B :
      Tendsto (fun r : ℝ ↦ B * r ^ s) atTop (𝓝 0)).comp tendsto_comap
  have hcomp := le_of_exterior_helmholtz_le_of_tendsto h1N zero_lt_one h1q.le hvcont hwcont1
    hvcd hwcd hineq hbdry hv_tend
    (fun y hy ↦ (hwpos y (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hy))).le)
  refine ⟨B ^ (1 - q)⁻¹, Real.rpow_pos_of_pos hB _, fun x hx ↦ ?_⟩
  have hnorm_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hpow := Real.rpow_le_rpow (mul_nonneg hB.le (Real.rpow_nonneg hnorm_pos.le _)) (hcomp x hx)
    (inv_pos.mpr h1q).le
  rwa [Real.mul_rpow hB.le (Real.rpow_nonneg hnorm_pos.le _),
    ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_mul (hpos x (norm_pos_iff.mp hnorm_pos)).le,
    mul_inv_cancel₀ h1q.ne', Real.rpow_one, ← div_eq_mul_inv] at hpow

/-- For a strictly positive classical punctured solution `u` with `3 ≤ N`, `α < N`, and `0 ≤ p`,
there is `c₂ > 0` such that `c₂ * ‖x‖ ^ (α - N) ≤ I_α[u^p](x)` for all `‖x‖ ≥ 1`. -/
private lemma rieszPotentialReal_lower_bound_unit {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hαN : α < (N : ℝ)) (hp : 0 ≤ p)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x) :
    ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      c₂ * ‖x‖ ^ (α - (N : ℝ)) ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x := by
  have hNpos : 0 < N := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  set x₀ : EuclideanSpace ℝ (Fin N) := unitVec hNpos
  set K₀ : Set (EuclideanSpace ℝ (Fin N)) := closedBall x₀ (1 / 2)
  have hK₀_sub : K₀ ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦ by
    have hdist : ‖x₀ - y‖ ≤ 1 / 2 := by simpa [K₀, mem_closedBall, dist_eq_norm'] using hy
    have htri := norm_sub_norm_le x₀ y; rw [norm_unitVec hNpos] at htri
    exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by linarith))
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall x₀ (1 / 2)).exists_isMinOn
    ⟨x₀, mem_closedBall_self (by norm_num)⟩ (hu.contDiffOn.continuousOn.mono hK₀_sub)
  have hm₀ : 0 < u y₀ := hpos y₀ (mem_compl_singleton_iff.mp (hK₀_sub hy₀))
  have hvol_pos : 0 < volume.real K₀ :=
    ENNReal.toReal_pos (lt_of_lt_of_le (measure_ball_pos volume x₀ (by norm_num))
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  set c₂ : ℝ := (5 / 2 : ℝ) ^ (α - (N : ℝ)) * u y₀ ^ p * volume.real K₀
  refine ⟨c₂, by positivity, fun x hx ↦ ?_⟩
  have hxne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hK₀_norm : ∀ y ∈ K₀, ‖y‖ ≤ 3 / 2 := fun y hy ↦ by
    have hdist : ‖y - x₀‖ ≤ 1 / 2 := by simpa [K₀, mem_closedBall, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by simp
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_unitVec hNpos]; linarith
  have hae_K₀ : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict K₀,
      ((5 / 2 : ℝ) ^ (α - (N : ℝ)) * u y₀ ^ p) * ‖x‖ ^ (α - (N : ℝ)) ≤
        ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hyx
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    have hxy_le : ‖x - y‖ ≤ 5 / 2 * ‖x‖ := (norm_sub_le x y).trans (by
      linarith [hK₀_norm y hy])
    have hk := Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (sub_nonpos.mpr hαN.le)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hk
    have hu_le : u y₀ ^ p ≤ u y ^ p := Real.rpow_le_rpow hm₀.le (hmin hy) hp
    calc ((5 / 2 : ℝ) ^ (α - (N : ℝ)) * u y₀ ^ p) * ‖x‖ ^ (α - (N : ℝ))
        = ((5 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖x‖ ^ (α - (N : ℝ))) * u y₀ ^ p := by ring
      _ ≤ ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := mul_le_mul hk hu_le (by positivity) (by positivity)
  have hmono := setIntegral_mono_ae_restrict (integrableOn_const measure_closedBall_lt_top.ne)
    ((isRieszIntegrableAt_iff α _ x).mp (hu.rieszIntegrable hxne)).integrableOn hae_K₀
  simp only [setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
  calc c₂ * ‖x‖ ^ (α - (N : ℝ))
      = volume.real K₀ * (((5 / 2 : ℝ) ^ (α - (N : ℝ)) * u y₀ ^ p) * ‖x‖ ^ (α - (N : ℝ))) := by
        simp only [c₂, Measure.real_def]; ring
    _ ≤ ∫ y in K₀, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := hmono
    _ ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x :=
        setIntegral_riesz_le_rieszPotentialReal hNpos (fun y hy ↦ (hpos y hy).le)
          (hu.rieszIntegrable hxne) (S := K₀)

/-- Sharp exterior lower bound for nonnegative nontrivial classical punctured solutions when
`3 ≤ N`, `α < N` (in particular `α ∈ (0, N)`), `0 < p`, and `q ∈ (0, 1)`:
`u(x) ≥ b₀ ‖x‖ ^ (-((N - α) / (1 - q)))` for all `‖x‖ ≥ 1` (without assuming the nonexistence
parameter regime). -/
theorem exists_lower_bound_riesz_sublinear {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hne : ∃ x₀ : EuclideanSpace ℝ (Fin N), x₀ ≠ 0 ∧ u x₀ ≠ 0) :
    ∃ b₀ > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      b₀ * ‖x‖ ^ (-(((N : ℝ) - α) / (1 - q))) ≤ u x := by
  have hpos := pos_of_isClassicalPuncturedChoquardSol hN hu hnn hne
  obtain ⟨c₂, hc₂, hI⟩ := rieszPotentialReal_lower_bound_unit hN hαN hp.le hu hpos
  obtain ⟨b₀, hb₀, hlow⟩ := rpow_lower_bound_of_riesz_lower hN hq₀.le hq₁ (sub_neg.mpr hαN) hc₂ hu
    hpos hI
  refine ⟨b₀, hb₀, fun x hx ↦ ?_⟩
  simpa only [show (α - (N : ℝ)) / (1 - q) = -(((N : ℝ) - α) / (1 - q)) by ring] using hlow x hx

/-- Any nonnegative nontrivial classical punctured solution satisfies
`u(x) ≥ b₀ ‖x‖ ^ tauZero N α q` for `‖x‖ ≥ 1`, without needing the nonexistence regime
hypotheses. -/
theorem exists_lower_bound_tauZero {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hne : ∃ x₀ : EuclideanSpace ℝ (Fin N), x₀ ≠ 0 ∧ u x₀ ≠ 0) :
    ∃ b₀ > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      b₀ * ‖x‖ ^ tauZero N α q ≤ u x := by
  obtain ⟨b₀, hb₀, h⟩ := exists_lower_bound_riesz_sublinear hN hαN hp hq₀ hq₁ hu hnn hne
  refine ⟨b₀, hb₀, fun x hx ↦ ?_⟩
  have hle_exp : tauZero N α q ≤ -(((N : ℝ) - α) / (1 - q)) := by
    rw [tauZero_def]; linarith [le_max_left (((N : ℝ) - α) / (1 - q)) ((N : ℝ) - 2)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hle_exp) hb₀.le).trans
    (h x hx)

/-- Exact exterior integral of `‖y‖ ^ s` over `(closedBall 0 R)ᶜ` in `ℝ^N` for `N ≥ 1`, `R > 0`,
and `s < -N`. -/
private lemma integral_compl_closedBall_norm_rpow {N : ℕ} (hN : 1 ≤ N) {R s : ℝ}
    (hR : 0 < R) (hs : s < -(N : ℝ)) :
    ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, ‖y‖ ^ s =
      (N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        (-R ^ ((N : ℝ) + s) / ((N : ℝ) + s)) := by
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
    Ioi_inter_Ioi, max_eq_right hR.le, integral_Ioi_rpow_of_lt (by linarith) hR]
  ring_nf

/-- One-step decay-exponent improvement: if `u(x) ≥ b_j ‖x‖ ^ τ_j` for `‖x‖ > 1` with
`τ_j < -α / p`, then `u(x) ≥ b_{j+1} ‖x‖ ^ τ_{j+1}` for all `‖x‖ ≥ 1` for some `b_{j+1} > 0`. -/
theorem exists_lower_bound_tauSeq_succ {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    {j : ℕ} {b_j : ℝ} (hbj : 0 < b_j) (htau : tauSeq N α p q j < -α / p)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
      b_j * ‖x‖ ^ tauSeq N α p q j ≤ u x) :
    ∃ b_next > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      b_next * ‖x‖ ^ tauSeq N α p q (j + 1) ≤ u x := by
  have hNpos : 0 < N := by omega
  have h1N : 1 ≤ N := by omega
  have hne : ∃ x₀ : EuclideanSpace ℝ (Fin N), x₀ ≠ 0 ∧ u x₀ ≠ 0 := by
    refine ⟨(2 : ℝ) • unitVec hNpos, ?_, ?_⟩
    · intro h0
      have := congrArg norm h0
      rw [norm_smul, norm_unitVec hNpos, mul_one, Real.norm_of_nonneg (by norm_num),
        norm_zero] at this
      norm_num at this
    · have h2norm : ‖(2 : ℝ) • unitVec hNpos‖ = 2 := by
        rw [norm_smul, norm_unitVec hNpos, mul_one, Real.norm_of_nonneg (by norm_num)]
      have hgt := hlower ((2 : ℝ) • unitVec hNpos) (by linarith)
      have hpos_rhs : 0 < b_j * ‖(2 : ℝ) • unitVec hNpos‖ ^ tauSeq N α p q j :=
        mul_pos hbj (Real.rpow_pos_of_pos (by linarith) _)
      linarith
  have hpos := pos_of_isClassicalPuncturedChoquardSol hN hu hnn hne
  set τ : ℝ := tauSeq N α p q j
  set s : ℝ := α + p * τ
  have hs_neg : s < 0 := by
    have := mul_lt_mul_of_pos_left htau hp
    rw [mul_div_cancel₀ _ hp.ne'] at this; linarith
  have hexp_int : α - (N : ℝ) + p * τ < -(N : ℝ) := by linarith
  set Iconst : ℝ := (N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
    (-(2 : ℝ) ^ s / s)
  have hIconst_pos : 0 < Iconst := by
    have hnum : 0 < -(2 : ℝ) ^ s / s := by
      rw [neg_div]
      exact neg_pos.mpr (div_neg_of_pos_of_neg (Real.rpow_pos_of_pos zero_lt_two s) hs_neg)
    exact mul_pos (mul_pos (by exact_mod_cast hNpos) (TauCeti.volume_real_unitBall_pos N)) hnum
  set a_j : ℝ := (3 / 2 : ℝ) ^ (α - (N : ℝ)) * b_j ^ p * Iconst
  have ha_j_pos : 0 < a_j :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hbj p))
      hIconst_pos
  have hI_lower : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      a_j * ‖x‖ ^ s ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hxne : x ≠ 0 := norm_pos_iff.mp hx_pos
    set R := 2 * ‖x‖
    have hR_pos : 0 < R := by linarith
    set S : Set (EuclideanSpace ℝ (Fin N)) := (closedBall 0 R)ᶜ
    have hS_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ((3 / 2 : ℝ) ^ (α - (N : ℝ)) * b_j ^ p) * ‖y‖ ^ (α - (N : ℝ) + p * τ)) S volume := by
      have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
      exact ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin N)) (mu := volume) (R := R) hR_pos).mpr
        (by simpa [finrank_euclideanSpace_fin] using hexp_int)).const_mul _
    have hint_sol : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) S volume :=
      ((isRieszIntegrableAt_iff α _ x).mp (hu.rieszIntegrable hxne)).integrableOn
    have hae_S : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict S,
        ((3 / 2 : ℝ) ^ (α - (N : ℝ)) * b_j ^ p) * ‖y‖ ^ (α - (N : ℝ) + p * τ) ≤
          ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := by
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      have hy_gt : 2 * ‖x‖ < ‖y‖ := by
        simpa [S, R, mem_closedBall, dist_zero_right, not_le] using hy
      have hy_pos : 0 < ‖y‖ := lt_trans (by positivity) hy_gt
      have hxy_pos : 0 < ‖x - y‖ := by
        have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
      have hxy_le : ‖x - y‖ ≤ 3 / 2 * ‖y‖ := by
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ (1 / 2) * ‖y‖ + ‖y‖ := by linarith
          _ = 3 / 2 * ‖y‖ := by ring
      have hk := Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (sub_nonpos.mpr hαN.le)
      rw [Real.mul_rpow (by norm_num) hy_pos.le] at hk
      have huy : b_j ^ p * ‖y‖ ^ (p * τ) ≤ u y ^ p := by
        have hrp := Real.rpow_le_rpow (by positivity : 0 ≤ b_j * ‖y‖ ^ τ)
          (hlower y (by linarith)) hp.le
        rwa [Real.mul_rpow hbj.le (by positivity), ← Real.rpow_mul hy_pos.le,
          mul_comm τ p] at hrp
      calc ((3 / 2 : ℝ) ^ (α - (N : ℝ)) * b_j ^ p) * ‖y‖ ^ (α - (N : ℝ) + p * τ)
          = ((3 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖y‖ ^ (α - (N : ℝ))) *
              (b_j ^ p * ‖y‖ ^ (p * τ)) := by rw [Real.rpow_add hy_pos]; ring
        _ ≤ ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := mul_le_mul hk huy (by positivity) (by positivity)
    have hmono := setIntegral_mono_ae_restrict hS_int hint_sol hae_S
    rw [integral_const_mul, integral_compl_closedBall_norm_rpow h1N hR_pos hexp_int] at hmono
    have hRpow : -R ^ ((N : ℝ) + (α - (N : ℝ) + p * τ)) / ((N : ℝ) + (α - (N : ℝ) + p * τ)) =
        (-(2 : ℝ) ^ s / s) * ‖x‖ ^ s := by
      have hexp_eq : (N : ℝ) + (α - (N : ℝ) + p * τ) = s := by simp only [s]; ring
      rw [hexp_eq, show R = 2 * ‖x‖ from rfl, Real.mul_rpow zero_le_two hx_pos.le]; ring
    rw [hRpow] at hmono
    calc a_j * ‖x‖ ^ s
        = ((3 / 2 : ℝ) ^ (α - (N : ℝ)) * b_j ^ p) *
            ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
              ((-(2 : ℝ) ^ s / s) * ‖x‖ ^ s)) := by simp only [a_j, Iconst]; ring
      _ ≤ ∫ y in S, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := hmono
      _ ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x :=
          setIntegral_riesz_le_rieszPotentialReal hNpos hnn (hu.rieszIntegrable hxne) (S := S)
  obtain ⟨b_next, hb_next, hlow⟩ := rpow_lower_bound_of_riesz_lower hN hq₀.le hq₁ hs_neg ha_j_pos
    hu hpos hI_lower
  refine ⟨b_next, hb_next, fun x hx ↦ ?_⟩
  have hexp : s / (1 - q) = tauSeq N α p q (j + 1) := by
    simp only [tauSeq_succ, τ, s]; field_simp [(sub_pos.mpr hq₁).ne']
  simpa only [hexp] using hlow x hx

end LowerDecayBounds

section SublinearNonexistence

/-- In the sublinear nonexistence regime `(1 - α / N) * p + q < 1` and
`p + q < 1 + α / (N - 2)`, every nonnegative classical punctured solution of
`-Δ u + u = I_α[u^p] u^q` in `ℝ^N \ {0}` vanishing at infinity vanishes identically on
`ℝ^N \ {0}`. -/
theorem eq_zero_of_isClassicalPuncturedChoquardSol {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hreg : IsSublinearNonexistRegime N α p q)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) :
    ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u x = 0 := by
  classical
  by_contra! hne_ex
  obtain ⟨x₀, hx₀, hux₀⟩ := hne_ex
  have hex : ∃ j : ℕ, -α / p ≤ tauSeq N α p q j :=
    exists_tauSeq_ge_neg_div hN hα₀ hp hq₁ hreg
  let j₀ : ℕ := Nat.find hex
  have hj₀_spec : -α / p ≤ tauSeq N α p q j₀ := Nat.find_spec hex
  have hind : ∀ m : ℕ, m ≤ j₀ →
      ∃ b > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        b * ‖x‖ ^ tauSeq N α p q m ≤ u x := fun m hm ↦ by
    induction m with
    | zero =>
        simpa [tauSeq_zero] using
          exists_lower_bound_tauZero hN hαN hp hq₀ hq₁ hu hnn ⟨x₀, hx₀, hux₀⟩
    | succ k ih =>
        obtain ⟨bk, hbk, hk_low⟩ := ih (Nat.le_of_succ_le hm)
        have hk_lt : tauSeq N α p q k < -α / p :=
          lt_of_not_ge (Nat.find_min hex (Nat.lt_of_succ_le hm))
        exact exists_lower_bound_tauSeq_succ hN hαN hp hq₀ hq₁ hu hnn hbk hk_lt
          fun x hx ↦ hk_low x hx.le
  obtain ⟨b, hb, hlower⟩ := hind j₀ le_rfl
  have hNpos : 0 < N := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  set e₁ : EuclideanSpace ℝ (Fin N) := unitVec hNpos
  have hint_e₁ : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖e₁ - y‖ ^ (α - (N : ℝ)) * u y ^ p) (closedBall 0 2)ᶜ volume :=
    ((isRieszIntegrableAt_iff α _ e₁).mp (hu.rieszIntegrable (unitVec_ne_zero hNpos))).integrableOn
  set s : ℝ := α - (N : ℝ) + p * tauSeq N α p q j₀
  have hint_dom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s)
      (closedBall 0 2)ᶜ volume := by
    have hconst_pos : 0 < (2 : ℝ) ^ (α - (N : ℝ)) * b ^ p := by positivity
    have hint_mul : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p) * ‖y‖ ^ s) (closedBall 0 2)ᶜ volume := by
      refine hint_e₁.mono' (measurable_const.mul
        (continuous_norm.measurable.pow_const s)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      have hy2 : 2 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hy
      have hy_pos : 0 < ‖y‖ := by linarith
      have hey_pos : 0 < ‖e₁ - y‖ := by
        have := norm_sub_norm_le y e₁; rw [norm_sub_rev, norm_unitVec hNpos] at this; linarith
      have hey_le : ‖e₁ - y‖ ≤ 2 * ‖y‖ := (norm_sub_le e₁ y).trans
        (by rw [norm_unitVec hNpos]; linarith)
      have hk := Real.rpow_le_rpow_of_nonpos hey_pos hey_le (sub_nonpos.mpr hαN.le)
      rw [Real.mul_rpow zero_le_two hy_pos.le] at hk
      have huy : b ^ p * ‖y‖ ^ (p * tauSeq N α p q j₀) ≤ u y ^ p := by
        have hrp := Real.rpow_le_rpow (by positivity : 0 ≤ b * ‖y‖ ^ tauSeq N α p q j₀)
          (hlower y (by linarith)) hp.le
        rwa [Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul hy_pos.le,
          mul_comm (tauSeq N α p q j₀) p] at hrp
      rw [Real.norm_of_nonneg (by positivity)]
      calc ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p) * ‖y‖ ^ s
          = ((2 : ℝ) ^ (α - (N : ℝ)) * ‖y‖ ^ (α - (N : ℝ))) *
              (b ^ p * ‖y‖ ^ (p * tauSeq N α p q j₀)) := by
            simp only [s]; rw [Real.rpow_add hy_pos]; ring
        _ ≤ ‖e₁ - y‖ ^ (α - (N : ℝ)) * u y ^ p := mul_le_mul hk huy (by positivity) (by positivity)
    exact IntegrableOn.congr_fun (hint_mul.const_mul (((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p)⁻¹))
      (fun y _ ↦ by field_simp [hconst_pos.ne']) isClosed_closedBall.measurableSet.compl
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 2) zero_lt_two,
    finrank_euclideanSpace_fin] at hint_dom
  have hlt : tauSeq N α p q j₀ < -α / p :=
    (div_lt_div_of_pos_right (by linarith : p * tauSeq N α p q j₀ < -α) hp).trans_eq'
      (mul_div_cancel_left₀ (tauSeq N α p q j₀) hp.ne')
  exact hlt.not_ge hj₀_spec

end SublinearNonexistence

section CriticalHyperbolaNonexistence

/-- Exact radial integral on `1 < ‖y‖ < R` (`R ≥ 1`) of `‖y‖ ^ (-N) * Real.log ‖y‖ ^ γ`. -/
private lemma integral_annulus_norm_neg_dim_mul_log_rpow {N : ℕ} (hN : 1 ≤ N)
    {R γ : ℝ} (hR : 1 ≤ R) (hγ : 0 ≤ γ) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 1,
        ‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ γ =
      (N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        (Real.log R ^ (γ + 1) / (γ + 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simpa [finrank_euclideanSpace_fin] using (by omega : 0 < N))
  set f : ℝ → ℝ := (Ioo 1 R).indicator fun ρ ↦ ρ ^ (-(N : ℝ)) * Real.log ρ ^ γ
  have hind : (fun y : EuclideanSpace ℝ (Fin N) ↦ f ‖y‖) =
      (ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 1).indicator
        (fun y ↦ ‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ γ) := by
    have hmem : ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ ∈ Ioo (1 : ℝ) R ↔
        y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 1 := fun y ↦ by
      simp only [Set.mem_Ioo, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le]
      exact and_comm
    funext y
    by_cases hy : ‖y‖ ∈ Ioo (1 : ℝ) R
    · simp only [f]; rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmem y).mp hy)]
    · simp only [f]; rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem ((hmem y).not.mp hy)]
  rw [← integral_indicator (measurableSet_ball.diff isClosed_closedBall.measurableSet), ← hind,
    MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have heq : EqOn (fun ρ : ℝ ↦ ρ ^ (N - 1) * f ρ)
      ((Ioo 1 R).indicator fun ρ ↦ ρ⁻¹ * Real.log ρ ^ γ) (Ioi 0) := by
    intro ρ _
    by_cases h : ρ ∈ Ioo 1 R
    · have hρ0 : 0 < ρ := zero_lt_one.trans h.1
      simp only [f, indicator_of_mem h]
      rw [← mul_assoc, ← Real.rpow_natCast ρ (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add hρ0, show (N : ℝ) - 1 + -(N : ℝ) = -1 by ring, Real.rpow_neg_one]
    · simp [f, h]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
    Ioi_inter_Ioo, max_eq_right zero_le_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR]
  have hderiv : ∀ ρ ∈ uIcc 1 R, HasDerivAt (fun t : ℝ ↦ Real.log t ^ (γ + 1) / (γ + 1))
      (ρ⁻¹ * Real.log ρ ^ γ) ρ := fun ρ hρ ↦ by
    rw [uIcc_of_le hR] at hρ
    have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ.1
    have hd := ((Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inr (by linarith))).comp ρ
      (Real.hasDerivAt_log hρpos.ne')).div_const (γ + 1)
    exact hd.congr_deriv (by rw [add_sub_cancel_right]; field_simp [(by linarith : γ + 1 ≠ 0)])
  have hcont : ContinuousOn (fun ρ : ℝ ↦ ρ⁻¹ * Real.log ρ ^ γ) (uIcc 1 R) := fun ρ hρ ↦ by
    rw [uIcc_of_le hR] at hρ
    have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ.1
    exact ((continuousAt_inv₀ hρpos.ne').mul
      ((Real.continuousAt_log hρpos.ne').rpow_const (Or.inr hγ))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.log_one, Real.zero_rpow (by linarith), zero_div, sub_zero]

/-- Logarithmic Riesz-potential lower bound on the critical hyperbola. -/
private lemma rieszPotentialReal_log_lower_bound {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hαN : α < (N : ℝ)) (hp : 0 < p)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x)
    {b γ : ℝ} (hb : 0 < b) (hγ : 0 ≤ γ)
    (hlow : ∀ y : EuclideanSpace ℝ (Fin N), 1 ≤ ‖y‖ →
      b * ‖y‖ ^ (-((N : ℝ) / p)) * Real.log ‖y‖ ^ γ ≤ u y)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 ≤ ‖x‖) :
    ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p * (N : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / (p * γ + 1)) *
      ‖x‖ ^ (α - (N : ℝ)) * Real.log ‖x‖ ^ (p * γ + 1) ≤
        rieszPotentialReal α (fun y ↦ u y ^ p) x := by
  have hNpos : 0 < N := by omega
  have h1N : 1 ≤ N := by omega
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  set S : Set (EuclideanSpace ℝ (Fin N)) := ball 0 ‖x‖ \ closedBall 0 1
  have hS_meas : MeasurableSet S := measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hS_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p * ‖x‖ ^ (α - (N : ℝ))) *
        (‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ (p * γ))) S volume := by
    have hbase : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦
        (1 : ℝ) * Real.log ‖x‖ ^ (p * γ)) S volume :=
      (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 ‖x‖)
        continuousOn_const).mono_set (Set.sdiff_subset.trans ball_subset_closedBall)
    refine (hbase.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_).const_mul _
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hy1 : 1 < ‖y‖ := by
      simpa [S, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le] using hy.2
    have hyR : ‖y‖ < ‖x‖ := by simpa [S, Set.mem_sdiff, mem_ball, dist_zero_right] using hy.1
    have hlog_nn : 0 ≤ Real.log ‖y‖ := (Real.log_pos hy1).le
    have hbd1 : ‖y‖ ^ (-(N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
    have hbd2 : Real.log ‖y‖ ^ (p * γ) ≤ Real.log ‖x‖ ^ (p * γ) := Real.rpow_le_rpow hlog_nn
      (Real.log_le_log (zero_lt_one.trans hy1) hyR.le) (mul_nonneg hp.le hγ)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul hbd1 hbd2 (by positivity) zero_le_one
  have hint_sol : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) S volume :=
    ((isRieszIntegrableAt_iff α _ x).mp (hu.rieszIntegrable hxne)).integrableOn
  have hae_S : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict S,
      ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p * ‖x‖ ^ (α - (N : ℝ))) *
        (‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ (p * γ)) ≤
          ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := by
    have hne_x : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict S, y ≠ x := by
      have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
      exact ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))
    filter_upwards [ae_restrict_mem hS_meas, hne_x] with y hy hyx
    have hy1 : 1 < ‖y‖ := by
      simpa [S, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le] using hy.2
    have hyR : ‖y‖ < ‖x‖ := by simpa [S, Set.mem_sdiff, mem_ball, dist_zero_right] using hy.1
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
    have hlog_pos : 0 < Real.log ‖y‖ := Real.log_pos hy1
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
    have hxy_le : ‖x - y‖ ≤ 2 * ‖x‖ := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ ‖x‖ + ‖x‖ := add_le_add_right hyR.le ‖x‖
        _ = 2 * ‖x‖ := by ring
    have hk := Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (sub_nonpos.mpr hαN.le)
    rw [Real.mul_rpow zero_le_two hxpos.le] at hk
    have huy : b ^ p * (‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ (p * γ)) ≤ u y ^ p := by
      have hrp := Real.rpow_le_rpow (by positivity : 0 ≤ b * ‖y‖ ^ (-((N : ℝ) / p)) *
        Real.log ‖y‖ ^ γ) (hlow y hy1.le) hp.le
      rwa [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul hy_pos.le,
        ← Real.rpow_mul hlog_pos.le, show -((N : ℝ) / p) * p = -(N : ℝ) by field_simp [hp.ne'],
        mul_comm γ p, mul_assoc] at hrp
    calc ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p * ‖x‖ ^ (α - (N : ℝ))) *
          (‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ (p * γ))
        = ((2 : ℝ) ^ (α - (N : ℝ)) * ‖x‖ ^ (α - (N : ℝ))) *
            (b ^ p * (‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ (p * γ))) := by ring
      _ ≤ ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p :=
          mul_le_mul hk huy (by positivity) (by positivity)
  have hmono := setIntegral_mono_ae_restrict hS_int hint_sol hae_S
  rw [integral_const_mul, integral_annulus_norm_neg_dim_mul_log_rpow h1N hx (mul_nonneg hp.le hγ)]
    at hmono
  calc ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p * (N : ℝ) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / (p * γ + 1)) *
        ‖x‖ ^ (α - (N : ℝ)) * Real.log ‖x‖ ^ (p * γ + 1)
      = ((2 : ℝ) ^ (α - (N : ℝ)) * b ^ p * ‖x‖ ^ (α - (N : ℝ))) *
          ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
            (Real.log ‖x‖ ^ (p * γ + 1) / (p * γ + 1))) := by ring
    _ ≤ ∫ y in S, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p := hmono
    _ ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x :=
        setIntegral_riesz_le_rieszPotentialReal hNpos
          (fun y hy ↦ (hpos y hy).le) (hu.rieszIntegrable hxne) (S := S)

/-- Radial Laplacian of `y ↦ ‖y‖ ^ s * Real.log ‖y‖ ^ β` for `1 < ‖x‖`. -/
private lemma laplacian_norm_rpow_mul_log_rpow {N : ℕ} (s β : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 < ‖x‖) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s * Real.log ‖y‖ ^ β) x ∧
      Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s * Real.log ‖y‖ ^ β) x =
        ‖x‖ ^ (s - 2) * (s * (s + (N : ℝ) - 2) * Real.log ‖x‖ ^ β +
          (2 * s + (N : ℝ) - 2) * β * Real.log ‖x‖ ^ (β - 1) +
          β * (β - 1) * Real.log ‖x‖ ^ (β - 2)) := by
  let F : ℝ → ℝ := fun ρ ↦ ρ ^ s * Real.log ρ ^ β
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  have hlog_pos : 0 < Real.log ‖x‖ := Real.log_pos hx
  have hFcd : ContDiffAt ℝ 2 F ‖x‖ :=
    (Real.contDiffAt_rpow_const_of_ne hxpos.ne').mul
      ((Real.contDiffAt_rpow_const_of_ne hlog_pos.ne').comp ‖x‖ (Real.contDiffAt_log.2 hxpos.ne'))
  refine ⟨hFcd.comp x (contDiffAt_norm ℝ hxne), ?_⟩
  change Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ F ‖y‖) x = _
  rw [hFcd.laplacian_comp_norm hxne, finrank_euclideanSpace_fin]
  have hF1_ev : deriv F =ᶠ[𝓝 ‖x‖] fun ρ : ℝ ↦
      s * ρ ^ (s - 1) * Real.log ρ ^ β + β * ρ ^ (s - 1) * Real.log ρ ^ (β - 1) := by
    filter_upwards [Ioi_mem_nhds hx] with ρ (hρ : 1 < ρ)
    have hρpos : 0 < ρ := zero_lt_one.trans hρ
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ s) (s * ρ ^ (s - 1)) ρ :=
      Real.hasDerivAt_rpow_const (Or.inl hρpos.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log t ^ β)
        (β * Real.log ρ ^ (β - 1) * ρ⁻¹) ρ :=
      (Real.hasDerivAt_rpow_const (Or.inl (Real.log_pos hρ).ne')).comp ρ
        (Real.hasDerivAt_log hρpos.ne')
    have hρpow : ρ ^ s * ρ⁻¹ = ρ ^ (s - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hρpos, sub_eq_add_neg]
    have hd := (hd1.mul hd2).deriv
    change deriv (fun t ↦ t ^ s * Real.log t ^ β) ρ = _ at hd
    rw [show F = fun t ↦ t ^ s * Real.log t ^ β from rfl, hd]
    linear_combination β * Real.log ρ ^ (β - 1) * hρpow
  have hF1 := hF1_ev.self_of_nhds
  have hF2 : deriv (deriv F) ‖x‖ =
      s * (s - 1) * ‖x‖ ^ (s - 2) * Real.log ‖x‖ ^ β +
        (s * β + β * (s - 1)) * ‖x‖ ^ (s - 2) * Real.log ‖x‖ ^ (β - 1) +
        β * (β - 1) * ‖x‖ ^ (s - 2) * Real.log ‖x‖ ^ (β - 2) := by
    rw [hF1_ev.deriv_eq]
    have hdA : HasDerivAt (fun ρ : ℝ ↦ s * ρ ^ (s - 1)) (s * (s - 1) * ‖x‖ ^ (s - 2)) ‖x‖ :=
      ((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hxpos.ne')).const_mul s).congr_deriv
        (by rw [show s - 1 - 1 = s - 2 by ring]; ring)
    have hdB : HasDerivAt (fun ρ : ℝ ↦ Real.log ρ ^ β)
        (β * Real.log ‖x‖ ^ (β - 1) * ‖x‖⁻¹) ‖x‖ :=
      (Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')).comp ‖x‖
        (Real.hasDerivAt_log hxpos.ne')
    have hdC : HasDerivAt (fun ρ : ℝ ↦ β * ρ ^ (s - 1)) (β * (s - 1) * ‖x‖ ^ (s - 2)) ‖x‖ :=
      ((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hxpos.ne')).const_mul β).congr_deriv
        (by rw [show s - 1 - 1 = s - 2 by ring]; ring)
    have hdD : HasDerivAt (fun ρ : ℝ ↦ Real.log ρ ^ (β - 1))
        ((β - 1) * Real.log ‖x‖ ^ (β - 2) * ‖x‖⁻¹) ‖x‖ :=
      ((Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hlog_pos.ne')).comp ‖x‖
        (Real.hasDerivAt_log hxpos.ne')).congr_deriv (by rw [show β - 1 - 1 = β - 2 by ring])
    have hpow_inv : ‖x‖ ^ (s - 1) * ‖x‖⁻¹ = ‖x‖ ^ (s - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hxpos, show s - 1 + -1 = s - 2 by ring]
    have hd := ((hdA.mul hdB).add (hdC.mul hdD)).deriv
    change deriv (fun ρ ↦ s * ρ ^ (s - 1) * Real.log ρ ^ β +
      β * ρ ^ (s - 1) * Real.log ρ ^ (β - 1)) ‖x‖ = _ at hd
    rw [hd]
    linear_combination
      (s * β * Real.log ‖x‖ ^ (β - 1) + β * (β - 1) * Real.log ‖x‖ ^ (β - 2)) * hpow_inv
  have hpow_div : ‖x‖ ^ (s - 1) / ‖x‖ = ‖x‖ ^ (s - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hxpos, show s - 1 + -1 = s - 2 by ring]
  rw [hF2, hF1]
  linear_combination ((N : ℝ) - 1) * (s * Real.log ‖x‖ ^ β + β * Real.log ‖x‖ ^ (β - 1)) * hpow_div

/-- Decay to `0` at infinity of `y ↦ ‖y‖ ^ s * Real.log ‖y‖ ^ β` whenever `s < 0`. -/
private lemma tendsto_norm_rpow_mul_log_rpow_cocompact {N : ℕ} {s β : ℝ} (hs : s < 0) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s * Real.log ‖y‖ ^ β)
      (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
  rw [tendsto_cocompact_iff_norm_atTop]
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β (-s) (neg_pos.mpr hs)
  have hev : (fun r : ℝ ↦ Real.log r ^ β * Real.exp (-(-s) * Real.log r)) =ᶠ[atTop]
      fun r : ℝ ↦ r ^ s * Real.log r ^ β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [neg_neg, mul_comm s, Real.exp_mul, Real.exp_log hr, mul_comm]
  exact ((h1.comp Real.tendsto_log_atTop).congr' hev).comp tendsto_comap

/-- Finite sum bound `∑ j ∈ range n, (j + 1) * x ^ (j + 1) ≤ x / (1 - x) ^ 2` for `x ∈ [0, 1)`. -/
private lemma sum_nat_add_one_mul_pow_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * x ^ (j + 1) ≤ x / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx₁
  have hsum_diff : (1 - x) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * x ^ j =
      (∑ j ∈ Finset.range n, x ^ j) - (n : ℝ) * x ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
        push_cast; rw [pow_succ']; ring
  have hgeom : ∑ j ∈ Finset.range n, x ^ j ≤ 1 / (1 - x) := by
    rw [geom_sum_eq hx₁.ne]
    have hx_nn : 0 ≤ x ^ n := pow_nonneg hx₀ n
    have : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
      field_simp [sub_ne_zero.mpr hx₁.ne, sub_ne_zero.mpr hx₁.ne.symm]; ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) h1x.le
  have hS_le : (1 - x) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * x ^ j ≤ 1 / (1 - x) := by
    have hn_nn : 0 ≤ (n : ℝ) * x ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx₀ n)
    linarith [hsum_diff, hgeom]
  have hS_bound : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * x ^ j ≤ 1 / (1 - x) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hS_le h1x.le
    rw [mul_div_cancel_left₀ _ h1x.ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [h1x.ne'])
  calc ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * x ^ (j + 1)
      = x * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * x ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    _ ≤ x * (1 / (1 - x) ^ 2) := mul_le_mul_of_nonneg_left hS_bound hx₀
    _ = x / (1 - x) ^ 2 := by ring

/-- One step of the logarithmic lower-bound iteration on the critical hyperbola
`(1 - α / N) * p + q = 1`. -/
private lemma log_step_lower_bound {N : ℕ} {α p q m_e m_comp : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcrit : (1 - α / (N : ℝ)) * p + q = 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x)
    (hm_e : 0 < m_e)
    (hm_e_le : ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ = Real.exp 1 → m_e ≤ u y ^ (1 - q))
    (hm_comp : 0 < m_comp)
    (hm_comp_le : ∀ y : EuclideanSpace ℝ (Fin N),
      1 ≤ ‖y‖ → ‖y‖ ≤ Real.exp 1 → m_comp ≤ u y ^ (1 - q))
    {b γ : ℝ} (hb : 0 < b) (hγ : 0 ≤ γ)
    (hlow : ∀ y : EuclideanSpace ℝ (Fin N), 1 ≤ ‖y‖ →
      b * ‖y‖ ^ (-((N : ℝ) / p)) * Real.log ‖y‖ ^ γ ≤ u y) :
    let s := α - (N : ℝ)
    let K₀ := (1 - q) + |s * (s + (N : ℝ) - 2)| + |2 * s + (N : ℝ) - 2| + 1
    let cStar := (min (m_e * Real.exp ((N : ℝ) - α)) m_comp) ^ (1 - q)⁻¹
    let Cstep := ((1 - q) * ((2 : ℝ) ^ s * (N : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) / K₀) ^ (1 - q)⁻¹
    ∃ b_next > 0,
      min cStar (Cstep * b ^ (p / (1 - q)) / (p * γ + 1) ^ (3 * (1 - q)⁻¹)) ≤ b_next ∧
      ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        b_next * ‖x‖ ^ (-((N : ℝ) / p)) * Real.log ‖x‖ ^ ((p * γ + 1) / (1 - q)) ≤ u x := by
  have hNpos : 0 < N := by omega
  have h1N : 1 ≤ N := by omega
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  set s : ℝ := α - (N : ℝ)
  have hs : s < 0 := sub_neg.mpr hαN
  have hs_crit : s * (1 - q)⁻¹ = -((N : ℝ) / p) := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have h1q_eq : 1 - q = ((N : ℝ) - α) / (N : ℝ) * p := by
      have : (1 - α / (N : ℝ)) * p = ((N : ℝ) - α) / (N : ℝ) * p := by field_simp [hN0]
      linarith [hcrit]
    rw [h1q_eq]; simp only [s]; field_simp [hN0, hp.ne', sub_ne_zero.mpr hαN.ne']; ring
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ (1 - q)
  obtain ⟨hwcd_all, hwcont⟩ := contDiffAt_and_continuousOn_rpow_one_sub hq₀.le hq₁ hu hpos
  have hwpos : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 < w y :=
    fun y hy ↦ Real.rpow_pos_of_pos (hpos y hy) _
  set β : ℝ := p * γ + 1
  have hβ : 1 ≤ β := by linarith [mul_nonneg hp.le hγ]
  have hβpos : 0 < β := by linarith
  set A₀ : ℝ := (2 : ℝ) ^ s * (N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hA₀ : 0 < A₀ := mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two s)
    (by exact_mod_cast hNpos)) (TauCeti.volume_real_unitBall_pos N)
  set K₀ : ℝ := (1 - q) + |s * (s + (N : ℝ) - 2)| + |2 * s + (N : ℝ) - 2| + 1
  have hK₀ : 0 < K₀ := by positivity
  set K_j : ℝ := (1 - q) + |s * (s + (N : ℝ) - 2)| + |2 * s + (N : ℝ) - 2| * β + β * |β - 1|
  have hK_j_pos : 0 < K_j := by positivity
  have hK_j_le : K_j ≤ K₀ * β ^ 2 := by
    have h1 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
    have hβ_le : β ≤ β ^ 2 := by nlinarith
    have habs : |β - 1| ≤ β := by rw [abs_of_nonneg (by linarith)]; linarith
    have hterm : β * |β - 1| ≤ β ^ 2 := by nlinarith
    simp only [K_j, K₀]
    nlinarith [abs_nonneg (s * (s + (N : ℝ) - 2)), abs_nonneg (2 * s + (N : ℝ) - 2), h1q.le]
  set a_const : ℝ := b ^ p * A₀ / β
  have ha_const : 0 < a_const := div_pos (mul_pos (Real.rpow_pos_of_pos hb p) hA₀) hβpos
  set B₁ : ℝ := min (m_e * Real.exp ((N : ℝ) - α)) (((1 - q) * a_const) / K_j)
  have hB₁ : 0 < B₁ := lt_min (mul_pos hm_e (Real.exp_pos _))
    (div_pos (mul_pos h1q ha_const) hK_j_pos)
  set M_bd : ℝ := min (m_e * Real.exp ((N : ℝ) - α)) m_comp
  have hM_bd : 0 < M_bd := lt_min (mul_pos hm_e (Real.exp_pos _)) hm_comp
  set B : ℝ := min M_bd (((1 - q) * a_const) / K_j)
  have hB : 0 < B := lt_min hM_bd (div_pos (mul_pos h1q ha_const) hK_j_pos)
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ B₁ * (‖y‖ ^ s * Real.log ‖y‖ ^ β)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hvcont : ContinuousOn v {y : EuclideanSpace ℝ (Fin N) | Real.exp 1 ≤ ‖y‖} := fun y hy ↦
    ((laplacian_norm_rpow_mul_log_rpow s β
      (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hy)).1.continuousAt.const_mul
      B₁).continuousWithinAt
  have hwcont_e : ContinuousOn w {y : EuclideanSpace ℝ (Fin N) | Real.exp 1 ≤ ‖y‖} :=
    hwcont.mono fun y hy ↦ mem_compl_singleton_iff.mpr (norm_pos_iff.mp (lt_of_lt_of_le he_pos hy))
  have hvcd : ∀ y : EuclideanSpace ℝ (Fin N), Real.exp 1 < ‖y‖ → ContDiffAt ℝ 2 v y := fun y hy ↦
    contDiffAt_const.mul (laplacian_norm_rpow_mul_log_rpow s β
      ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hy)).1
  have hwcd : ∀ y : EuclideanSpace ℝ (Fin N), Real.exp 1 < ‖y‖ → ContDiffAt ℝ 2 w y := fun y hy ↦
    hwcd_all y (norm_pos_iff.mp (he_pos.trans hy))
  have hineq : ∀ y : EuclideanSpace ℝ (Fin N), Real.exp 1 < ‖y‖ →
      -Δ v y + (1 - q) * v y ≤ -Δ w y + (1 - q) * w y := by
    intro y hy
    have hy1 : 1 < ‖y‖ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hy
    have hyn : y ≠ 0 := norm_pos_iff.mp (he_pos.trans hy)
    have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyn
    have hlog_ge : 1 ≤ Real.log ‖y‖ := by rw [← Real.log_exp 1]; exact Real.log_le_log he_pos hy.le
    have hlog_pos : 0 < Real.log ‖y‖ := lt_of_lt_of_le zero_lt_one hlog_ge
    have hL := laplacian_norm_rpow_mul_log_rpow s β hy1
    have hΔv : Δ v y =
        B₁ * Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ s * Real.log ‖z‖ ^ β) y := by
      change Δ (B₁ • fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ s * Real.log ‖z‖ ^ β) y = _
      rw [laplacian_smul B₁ hL.1, smul_eq_mul]
    have hpow_r : ‖y‖ ^ (s - 2) ≤ ‖y‖ ^ s := by
      calc ‖y‖ ^ (s - 2) = ‖y‖ ^ s * ‖y‖ ^ (-2 : ℝ) := by rw [← Real.rpow_add hnorm_pos]; ring_nf
        _ ≤ ‖y‖ ^ s * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by norm_num))
            (Real.rpow_nonneg hnorm_pos.le _)
        _ = ‖y‖ ^ s := mul_one _
    have hlog1 := Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith : β - 1 ≤ β)
    have hlog2 := Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith : β - 2 ≤ β)
    have habs_lap : |Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ s * Real.log ‖z‖ ^ β) y| ≤
        (|s * (s + (N : ℝ) - 2)| + |2 * s + (N : ℝ) - 2| * β + β * |β - 1|) *
          (‖y‖ ^ s * Real.log ‖y‖ ^ β) := by
      rw [hL.2, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnorm_pos _)]
      have h1 : |s * (s + (N : ℝ) - 2) * Real.log ‖y‖ ^ β| =
          |s * (s + (N : ℝ) - 2)| * Real.log ‖y‖ ^ β := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
      have h2 : |(2 * s + (N : ℝ) - 2) * β * Real.log ‖y‖ ^ (β - 1)| ≤
          |2 * s + (N : ℝ) - 2| * β * Real.log ‖y‖ ^ β := by
        rw [abs_mul, abs_mul, abs_of_pos hβpos, abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
        gcongr
      have h3 : |β * (β - 1) * Real.log ‖y‖ ^ (β - 2)| ≤ β * |β - 1| * Real.log ‖y‖ ^ β := by
        rw [abs_mul, abs_mul, abs_of_pos hβpos, abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
        gcongr
      have htri : |s * (s + (N : ℝ) - 2) * Real.log ‖y‖ ^ β +
            (2 * s + (N : ℝ) - 2) * β * Real.log ‖y‖ ^ (β - 1) +
            β * (β - 1) * Real.log ‖y‖ ^ (β - 2)| ≤
          (|s * (s + (N : ℝ) - 2)| + |2 * s + (N : ℝ) - 2| * β + β * |β - 1|) *
            Real.log ‖y‖ ^ β := by
        linarith [abs_add_le (s * (s + (N : ℝ) - 2) * Real.log ‖y‖ ^ β +
          (2 * s + (N : ℝ) - 2) * β * Real.log ‖y‖ ^ (β - 1))
          (β * (β - 1) * Real.log ‖y‖ ^ (β - 2)),
          abs_add_le (s * (s + (N : ℝ) - 2) * Real.log ‖y‖ ^ β)
          ((2 * s + (N : ℝ) - 2) * β * Real.log ‖y‖ ^ (β - 1))]
      exact (mul_le_mul hpow_r htri (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hv_bound : -Δ v y + (1 - q) * v y ≤ B₁ * K_j * (‖y‖ ^ s * Real.log ‖y‖ ^ β) := by
      rw [hΔv]; have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs_lap) hB₁.le
      simp only [v, K_j]; linarith
    have hB₁_le : B₁ * K_j ≤ (1 - q) * a_const :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hK_j_pos.le).trans_eq
        (div_mul_cancel₀ _ hK_j_pos.ne')
    have hI : a_const * (‖y‖ ^ s * Real.log ‖y‖ ^ β) ≤
        rieszPotentialReal α (fun z ↦ u z ^ p) y := by
      have ha_eq : a_const = (2 : ℝ) ^ (α - (N : ℝ)) * b ^ p * (N : ℝ) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / (p * γ + 1) := by
        simp only [a_const, A₀, β, s]; ring
      rw [ha_eq, ← mul_assoc]
      exact rieszPotentialReal_log_lower_bound hN hαN hp hu hpos hb hγ hlow hy1.le
    calc -Δ v y + (1 - q) * v y ≤ B₁ * K_j * (‖y‖ ^ s * Real.log ‖y‖ ^ β) := hv_bound
      _ ≤ (1 - q) * a_const * (‖y‖ ^ s * Real.log ‖y‖ ^ β) :=
          mul_le_mul_of_nonneg_right hB₁_le (by positivity)
      _ ≤ (1 - q) * rieszPotentialReal α (fun z ↦ u z ^ p) y := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hI h1q.le
      _ ≤ -Δ w y + (1 - q) * w y := rieszPotential_le_helmholtz_rpow_one_sub hq₀.le hq₁ hu hpos hyn
  have hbdry : ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ = Real.exp 1 → v y ≤ w y := fun y hy ↦ by
    have hpow_eq : Real.exp 1 ^ s = (Real.exp ((N : ℝ) - α))⁻¹ := by
      rw [← Real.exp_neg, neg_sub]; simp [s, Real.exp_one_rpow]
    calc v y = B₁ * (Real.exp 1 ^ s * 1 ^ β) := by simp only [v, hy, Real.log_exp]
      _ = B₁ * (Real.exp ((N : ℝ) - α))⁻¹ := by rw [Real.one_rpow, mul_one, hpow_eq]
      _ ≤ (m_e * Real.exp ((N : ℝ) - α)) * (Real.exp ((N : ℝ) - α))⁻¹ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = m_e := mul_inv_cancel_right₀ (Real.exp_pos _).ne' m_e
      _ ≤ w y := hm_e_le y hy
  have hv_tend : Tendsto v (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    simpa [v, mul_zero] using
      (tendsto_norm_rpow_mul_log_rpow_cocompact (N := N) (β := β) hs).const_mul B₁
  have hcomp := le_of_exterior_helmholtz_le_of_tendsto h1N he_pos h1q.le hvcont hwcont_e hvcd hwcd
    hineq hbdry hv_tend (fun y hy ↦ (hwpos y (norm_pos_iff.mp (he_pos.trans_le hy))).le)
  have hB_full : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      B * (‖x‖ ^ s * Real.log ‖x‖ ^ β) ≤ w x := fun x hx ↦ by
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hlog_nn : 0 ≤ Real.log ‖x‖ := Real.log_nonneg hx
    by_cases hx_e : Real.exp 1 ≤ ‖x‖
    · exact (mul_le_mul_of_nonneg_right
        (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))
        (by positivity)).trans (hcomp x hx_e)
    · push Not at hx_e
      have hpow_le1 : ‖x‖ ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx hs.le
      have hlog_pow_le1 : Real.log ‖x‖ ^ β ≤ 1 := Real.rpow_le_one hlog_nn
        (by rw [← Real.log_exp 1]; exact Real.log_le_log hxpos hx_e.le) hβpos.le
      calc B * (‖x‖ ^ s * Real.log ‖x‖ ^ β)
          ≤ B * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le1 hlog_pow_le1 (by positivity) zero_le_one) hB.le
        _ = B := by ring
        _ ≤ m_comp := (min_le_left _ _).trans (min_le_right _ _)
        _ ≤ w x := hm_comp_le x hx hx_e.le
  refine ⟨B ^ (1 - q)⁻¹, Real.rpow_pos_of_pos hB _, ?_, fun x hx ↦ ?_⟩
  · have hlow_step : ((1 - q) * A₀ / K₀) * b ^ p / β ^ 3 ≤ ((1 - q) * a_const) / K_j := by
      have hden3 : β * K_j ≤ K₀ * β ^ 3 := by nlinarith
      calc ((1 - q) * A₀ / K₀) * b ^ p / β ^ 3
          = (1 - q) * b ^ p * A₀ / (K₀ * β ^ 3) := by field_simp [hK₀.ne', hβpos.ne']
        _ ≤ (1 - q) * b ^ p * A₀ / (β * K_j) := div_le_div_of_nonneg_left
            (by positivity) (mul_pos hβpos hK_j_pos) hden3
        _ = ((1 - q) * a_const) / K_j := by
            simp only [a_const]; field_simp [hβpos.ne', hK_j_pos.ne']
    have hC_simp : (((1 - q) * A₀ / K₀) * b ^ p / β ^ 3) ^ (1 - q)⁻¹ =
        ((1 - q) * A₀ / K₀) ^ (1 - q)⁻¹ * b ^ (p / (1 - q)) / β ^ (3 * (1 - q)⁻¹) := by
      have hCnum_nn : 0 ≤ (1 - q) * A₀ / K₀ := div_nonneg (mul_nonneg h1q.le hA₀.le) hK₀.le
      rw [Real.div_rpow (mul_nonneg hCnum_nn (Real.rpow_nonneg hb.le p)) (pow_nonneg hβpos.le 3),
        Real.mul_rpow hCnum_nn (Real.rpow_nonneg hb.le p), ← Real.rpow_mul hb.le,
        ← Real.rpow_natCast β 3, ← Real.rpow_mul hβpos.le,
        show p * (1 - q)⁻¹ = p / (1 - q) by ring,
        show ((3 : ℕ) : ℝ) * (1 - q)⁻¹ = 3 * (1 - q)⁻¹ by norm_num]
    rcases le_total M_bd (((1 - q) * a_const) / K_j) with hle | hge
    · simp only [B]; rw [min_eq_left hle]; exact min_le_left _ _
    · refine min_le_of_right_le ?_
      simp only [B]; rw [min_eq_right hge, ← hC_simp]
      exact Real.rpow_le_rpow (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg h1q.le hA₀.le) hK₀.le)
        (Real.rpow_nonneg hb.le p)) (pow_nonneg hβpos.le 3)) hlow_step (inv_pos.mpr h1q).le
  · have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hlog_nn : 0 ≤ Real.log ‖x‖ := Real.log_nonneg hx
    have hpow := Real.rpow_le_rpow (mul_nonneg hB.le
      (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.rpow_nonneg hlog_nn _)))
      (hB_full x hx) (inv_pos.mpr h1q).le
    rw [Real.mul_rpow hB.le (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.rpow_nonneg hlog_nn _)),
      Real.mul_rpow (Real.rpow_nonneg hxpos.le _) (Real.rpow_nonneg hlog_nn _),
      ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hlog_nn,
      ← Real.rpow_mul (hpos x (norm_pos_iff.mp hxpos)).le, mul_inv_cancel₀ h1q.ne', Real.rpow_one,
      hs_crit, show β * (1 - q)⁻¹ = (p * γ + 1) / (1 - q) by ring] at hpow
    simpa only [mul_assoc, β] using hpow

/-- Telescoping lower bound on `log (βseq n) / r ^ n` for the critical-hyperbola auxiliary sequence
`βseq (j + 1) = C₄ * βseq j ^ r / D ^ j`. -/
private lemma log_beta_seq_bound {r C₄ D : ℝ} (hr : 1 < r) (hC₄₀ : 0 < C₄) (hC₄₁ : C₄ ≤ 1)
    (hD : 1 < D) {βseq : ℕ → ℝ} (hβ_pos : ∀ j : ℕ, 0 < βseq j)
    (hβ_rec : ∀ j : ℕ, βseq (j + 1) = C₄ * βseq j ^ r / D ^ j) {n : ℕ} :
    Real.log (βseq 0) + Real.log C₄ / (r - 1) - Real.log D * (r⁻¹ / (1 - r⁻¹) ^ 2) ≤
      Real.log (βseq n) / r ^ n := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have htel := (Finset.sum_range_sub (fun j ↦ Real.log (βseq j) / r ^ j) n).symm
  have hstep_log : ∀ j : ℕ, Real.log (βseq (j + 1)) / r ^ (j + 1) -
      Real.log (βseq j) / r ^ j =
      Real.log C₄ * (r⁻¹) ^ (j + 1) - Real.log D * ((j : ℝ) * (r⁻¹) ^ (j + 1)) := fun j ↦ by
    rw [hβ_rec j, Real.log_div (mul_pos hC₄₀ (Real.rpow_pos_of_pos (hβ_pos j) r)).ne'
        (pow_pos (zero_lt_one.trans hD) j).ne',
      Real.log_mul hC₄₀.ne' (Real.rpow_pos_of_pos (hβ_pos j) r).ne',
      Real.log_rpow (hβ_pos j), Real.log_pow, pow_succ' r j, inv_pow]
    field_simp [hr_pos.ne', pow_ne_zero j hr_pos.ne']; ring
  simp only [pow_zero, div_one] at htel
  rw [Finset.sum_congr rfl fun j _ ↦ hstep_log j, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at htel
  have hsum1 : ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) ≤ 1 / (r - 1) := by
    have hmul : ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) = r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    rw [hmul, geom_sum_eq (inv_lt_one_of_one_lt₀ hr).ne]
    have h1r_eq : r⁻¹ * (((r⁻¹) ^ n - 1) / (r⁻¹ - 1)) = (1 - (r⁻¹) ^ n) / (r - 1) := by
      have hsub : r⁻¹ - 1 = -(r - 1) / r := by field_simp [hr_pos.ne']; ring
      rw [hsub]; field_simp [hr_pos.ne', (sub_pos.mpr hr).ne']; ring
    rw [h1r_eq]; exact div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (inv_nonneg.mpr hr_pos.le) n]) (sub_pos.mpr hr).le
  have hsum2 : ∑ j ∈ Finset.range n, (j : ℝ) * (r⁻¹) ^ (j + 1) ≤ r⁻¹ / (1 - r⁻¹) ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by linarith)
      (pow_nonneg (inv_nonneg.mpr hr_pos.le) (j + 1))).trans
      (sum_nat_add_one_mul_pow_le (inv_nonneg.mpr hr_pos.le) (inv_lt_one_of_one_lt₀ hr) n)
  have hterm1 : Real.log C₄ / (r - 1) ≤ Real.log C₄ * ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) :=
    (by ring : Real.log C₄ / (r - 1) = Real.log C₄ * (1 / (r - 1))).symm ▸
      mul_le_mul_of_nonpos_left hsum1 (Real.log_nonpos hC₄₀.le hC₄₁)
  have hterm2 := mul_le_mul_of_nonneg_left hsum2 (Real.log_pos hD).le
  linarith

/-- Critical-hyperbola nonexistence: when `3 ≤ N`, `0 < α < N`, `0 < p`, `0 < q < 1`, and
`(1 - α / N) * p + q = 1`, every nonnegative classical punctured solution of
`-Δ u + u = I_α[u^p] u^q` vanishing at infinity vanishes identically on `ℝ^N \ {0}`. -/
theorem eq_zero_of_critical_hyperbola {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcrit : (1 - α / (N : ℝ)) * p + q = 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) :
    ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u x = 0 := by
  by_contra! hne_ex
  obtain ⟨x₀, hx₀, hux₀⟩ := hne_ex
  have hNpos : 0 < N := by omega
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hpos := pos_of_isClassicalPuncturedChoquardSol hN hu hnn ⟨x₀, hx₀, hux₀⟩
  obtain ⟨b₀, hb₀, hb₀_low⟩ :=
    exists_lower_bound_riesz_sublinear hN hαN hp hq₀ hq₁ hu hnn ⟨x₀, hx₀, hux₀⟩
  have hr_gt1 : 1 < p / (1 - q) := (one_lt_div h1q).mpr (by
    have : (α / (N : ℝ)) * p > 0 := mul_pos (div_pos hα₀ (by exact_mod_cast hNpos)) hp; linarith)
  set r : ℝ := p / (1 - q)
  set c₀ : ℝ := (1 - q)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr h1q
  have hexp0 : -(((N : ℝ) - α) / (1 - q)) = -((N : ℝ) / p) := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have h1q_eq : 1 - q = ((N : ℝ) - α) / (N : ℝ) * p := by
      have : (1 - α / (N : ℝ)) * p = ((N : ℝ) - α) / (N : ℝ) * p := by field_simp [hN0]
      linarith [hcrit]
    rw [h1q_eq]; field_simp [hN0, hp.ne', sub_ne_zero.mpr hαN.ne']
  have hb₀_crit : ∀ y : EuclideanSpace ℝ (Fin N), 1 ≤ ‖y‖ →
      b₀ * ‖y‖ ^ (-((N : ℝ) / p)) * Real.log ‖y‖ ^ (0 : ℝ) ≤ u y := fun y hy ↦ by
    simpa [Real.rpow_zero, mul_one, hexp0] using hb₀_low y hy
  let γ : ℕ → ℝ := Nat.rec 0 (fun _ g ↦ (p * g + 1) / (1 - q))
  have hγ_nonneg : ∀ j : ℕ, 0 ≤ γ j := fun j ↦ by
    induction j with | zero => exact le_rfl | succ k ih => exact div_nonneg (by positivity) h1q.le
  have hγ_rec : ∀ j : ℕ, γ (j + 1) = r * γ j + c₀ := fun j ↦ by
    change (p * γ j + 1) / (1 - q) = r * γ j + c₀; simp only [r, c₀]; ring
  have hγ_closed : ∀ j : ℕ, γ j = (c₀ / (r - 1)) * (r ^ j - 1) := fun j ↦ by
    induction j with
    | zero => simp [γ]
    | succ k ih => rw [hγ_rec, ih, pow_succ']; field_simp [(sub_pos.mpr hr_gt1).ne']; ring
  have hγ_upper : ∀ j : ℕ, γ j ≤ (c₀ / (r - 1)) * r ^ j := fun j ↦ by
    rw [hγ_closed]; exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
  have hγ_lower : ∀ j : ℕ, 1 ≤ j → (c₀ / r) * r ^ j ≤ γ j := fun j hj ↦ by
    induction j with
    | zero => omega
    | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk
        · rw [hγ_rec, pow_one]; change r * 0 + c₀ ≥ _
          simp [div_mul_cancel₀ _ (zero_lt_one.trans hr_gt1).ne']
        · have := ih (Nat.one_le_iff_ne_zero.mpr hk)
          rw [hγ_rec, pow_succ']; nlinarith [hr_gt1, hc₀_pos]
  obtain ⟨_, hwcont⟩ := contDiffAt_and_continuousOn_rpow_one_sub hq₀.le hq₁ hu hpos
  have hwpos : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 < u y ^ (1 - q) :=
    fun y hy ↦ Real.rpow_pos_of_pos (hpos y hy) _
  obtain ⟨m_e, hm_e, hm_e_le⟩ := exists_min_pos_on_sphere hNpos (Real.exp_pos 1) hwcont hwpos
  obtain ⟨m_comp, hm_comp, hm_comp_le⟩ :=
    exists_min_pos_on_annulus hNpos zero_lt_one (Real.one_le_exp zero_le_one) hwcont hwpos
  set s : ℝ := α - (N : ℝ)
  set K₀ : ℝ := (1 - q) + |s * (s + (N : ℝ) - 2)| + |2 * s + (N : ℝ) - 2| + 1
  set cStar : ℝ := (min (m_e * Real.exp ((N : ℝ) - α)) m_comp) ^ (1 - q)⁻¹
  have hcStar_pos : 0 < cStar :=
    Real.rpow_pos_of_pos (lt_min (mul_pos hm_e (Real.exp_pos _)) hm_comp) _
  set Cstep : ℝ := ((1 - q) * ((2 : ℝ) ^ s * (N : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) / K₀) ^ (1 - q)⁻¹
  have hK₀_pos : 0 < K₀ := by positivity
  have hCstep_pos : 0 < Cstep := Real.rpow_pos_of_pos (div_pos (mul_pos h1q
    (mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two s) (by exact_mod_cast hNpos))
      (TauCeti.volume_real_unitBall_pos N))) hK₀_pos) _
  set M_c : ℝ := r / (r - 1)
  have hM_c : 0 < M_c := div_pos (zero_lt_one.trans hr_gt1) (sub_pos.mpr hr_gt1)
  have hpg_le : ∀ j : ℕ, p * γ j + 1 ≤ M_c * r ^ j := fun j ↦ by
    have hrec : p * γ j + 1 = (1 - q) * γ (j + 1) := by
      have := hγ_rec j; simp only [r, c₀] at this ⊢; field_simp [h1q.ne'] at this ⊢; linarith
    rw [hrec]
    calc (1 - q) * γ (j + 1) ≤ (1 - q) * ((c₀ / (r - 1)) * r ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left (hγ_upper (j + 1)) h1q.le
      _ = M_c * r ^ j := by
          rw [pow_succ']; simp only [M_c, c₀]; field_simp [h1q.ne', (sub_pos.mpr hr_gt1).ne']
  set C₃ : ℝ := Cstep / M_c ^ (3 * c₀)
  have hC₃_pos : 0 < C₃ := div_pos hCstep_pos (Real.rpow_pos_of_pos hM_c _)
  set D : ℝ := r ^ (3 * c₀)
  have hD_gt1 : 1 < D := Real.one_lt_rpow hr_gt1 (by positivity)
  set C₄ : ℝ := min (1 / 2) (min cStar C₃)
  have hC₄_pos : 0 < C₄ := lt_min (by norm_num) (lt_min hcStar_pos hC₃_pos)
  let βseq : ℕ → ℝ := Nat.rec (min (1 / 2) (min cStar b₀)) (fun j βj ↦ C₄ * βj ^ r / D ^ j)
  have hβ_bounds : ∀ j : ℕ, 0 < βseq j ∧ βseq j ≤ 1 / 2 := fun j ↦ by
    induction j with
    | zero => exact ⟨lt_min (by norm_num) (lt_min hcStar_pos hb₀), min_le_left _ _⟩
    | succ k ih =>
        have hβpow := Real.rpow_le_one ih.1.le (by linarith [ih.2]) (zero_lt_one.trans hr_gt1).le
        refine ⟨div_pos (mul_pos hC₄_pos (Real.rpow_pos_of_pos ih.1 r))
          (pow_pos (zero_lt_one.trans hD_gt1) k), ?_⟩
        calc C₄ * βseq k ^ r / D ^ k ≤ C₄ * 1 / 1 := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hβpow hC₄_pos.le) zero_lt_one (one_le_pow₀ hD_gt1.le)
          _ ≤ 1 / 2 := by linarith [min_le_left (1 / 2) (min cStar C₃)]
  have hstep_seq : ∀ j : ℕ, ∃ b > 0, βseq j ≤ b ∧
      ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        b * ‖x‖ ^ (-((N : ℝ) / p)) * Real.log ‖x‖ ^ γ j ≤ u x := fun j ↦ by
    induction j with
    | zero => exact ⟨b₀, hb₀, (min_le_right _ _).trans (min_le_right _ _), hb₀_crit⟩
    | succ k ih =>
        obtain ⟨bk, hbk_pos, hβ_le_bk, hk_low⟩ := ih
        obtain ⟨b_next, hb_next_pos, hb_next_min, hnext_low⟩ :=
          log_step_lower_bound hN hαN hp hq₀ hq₁ hcrit hu hpos hm_e hm_e_le hm_comp hm_comp_le
            hbk_pos (hγ_nonneg k) hk_low
        refine ⟨b_next, hb_next_pos, ?_, fun x hx ↦ by simpa [γ] using hnext_low x hx⟩
        have hβpow := Real.rpow_le_one (hβ_bounds k).1.le
          (by linarith [(hβ_bounds k).2]) (zero_lt_one.trans hr_gt1).le
        have hβ_le_cStar : βseq (k + 1) ≤ cStar := (div_le_div₀ (by positivity)
          (mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) hβpow
            (Real.rpow_nonneg (hβ_bounds k).1.le r) hcStar_pos.le) zero_lt_one
          (one_le_pow₀ hD_gt1.le)).trans_eq (by ring)
        have hβ_le_main : βseq (k + 1) ≤
            Cstep * bk ^ (p / (1 - q)) / (p * γ k + 1) ^ (3 * (1 - q)⁻¹) := by
          have hpg_pos : 0 < p * γ k + 1 := by linarith [mul_nonneg hp.le (hγ_nonneg k)]
          have hden_eq : (M_c * r ^ k) ^ (3 * c₀) = M_c ^ (3 * c₀) * D ^ k := by
            rw [Real.mul_rpow hM_c.le (pow_nonneg (zero_lt_one.trans hr_gt1).le k)]
            congr 1; rw [← Real.rpow_natCast r k, ← Real.rpow_mul (zero_lt_one.trans hr_gt1).le,
              mul_comm (k : ℝ) (3 * c₀), Real.rpow_mul (zero_lt_one.trans hr_gt1).le,
              Real.rpow_natCast]
          calc βseq (k + 1) = C₄ * βseq k ^ r / D ^ k := rfl
            _ ≤ C₃ * bk ^ (p / (1 - q)) / D ^ k := div_le_div_of_nonneg_right
                (mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
                  (Real.rpow_le_rpow (hβ_bounds k).1.le hβ_le_bk (zero_lt_one.trans hr_gt1).le)
                  (Real.rpow_nonneg (hβ_bounds k).1.le r) hC₃_pos.le)
                (pow_pos (zero_lt_one.trans hD_gt1) k).le
            _ = Cstep * bk ^ (p / (1 - q)) / (M_c * r ^ k) ^ (3 * c₀) := by
                rw [hden_eq]; simp only [C₃]; ring
            _ ≤ Cstep * bk ^ (p / (1 - q)) / (p * γ k + 1) ^ (3 * (1 - q)⁻¹) :=
                div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hpg_pos _)
                  (Real.rpow_le_rpow hpg_pos.le (hpg_le k) (by positivity : 0 ≤ 3 * c₀))
        exact (le_min hβ_le_cStar hβ_le_main).trans hb_next_min
  set K_const : ℝ := -(Real.log (βseq 0) + Real.log C₄ / (r - 1) -
    Real.log D * (r⁻¹ / (1 - r⁻¹) ^ 2))
  set A_val : ℝ := (max K_const 0 + 1) * (r / c₀)
  have hA_pos : 0 < A_val := mul_pos (by positivity) (div_pos (zero_lt_one.trans hr_gt1) hc₀_pos)
  set R_pt : ℝ := Real.exp (Real.exp A_val)
  set x_pt : EuclideanSpace ℝ (Fin N) := R_pt • unitVec hNpos
  have hx_pt_norm : ‖x_pt‖ = R_pt := by
    rw [norm_smul, norm_unitVec hNpos, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (max (Real.log (u x_pt) + (N : ℝ) / p * Real.log R_pt + 1) 1) hr_gt1
  set n : ℕ := max m 1
  have hn1 : 1 ≤ n := le_max_right m 1
  have hn_big : Real.log (u x_pt) + (N : ℝ) / p * Real.log R_pt + 1 < r ^ n :=
    (lt_of_le_of_lt (le_max_left _ _) hm).trans_le (pow_le_pow_right₀ hr_gt1.le (le_max_left m 1))
  obtain ⟨bn, _, hβ_le_bn, hlow_n⟩ := hstep_seq n
  have hpt_ineq := hlow_n x_pt (by rw [hx_pt_norm]; exact Real.one_le_exp (Real.exp_pos A_val).le)
  have hlogR_pos : 0 < Real.log R_pt := by simp only [R_pt, Real.log_exp]; exact Real.exp_pos A_val
  have hlog_ineq : Real.log (βseq n) - (N : ℝ) / p * Real.log R_pt +
      γ n * Real.log (Real.log R_pt) ≤ Real.log (u x_pt) := by
    have hlhs_pos : 0 < βseq n * R_pt ^ (-((N : ℝ) / p)) * Real.log R_pt ^ γ n :=
      mul_pos (mul_pos (hβ_bounds n).1 (Real.rpow_pos_of_pos (Real.exp_pos _) _))
        (Real.rpow_pos_of_pos hlogR_pos _)
    have hle_pt : βseq n * R_pt ^ (-((N : ℝ) / p)) * Real.log R_pt ^ γ n ≤ u x_pt :=
      (by gcongr : βseq n * R_pt ^ (-((N : ℝ) / p)) * Real.log R_pt ^ γ n ≤
        bn * R_pt ^ (-((N : ℝ) / p)) * Real.log R_pt ^ γ n).trans
        (by rw [← hx_pt_norm]; exact hpt_ineq)
    have hlog := Real.log_le_log hlhs_pos hle_pt
    rw [Real.log_mul (mul_pos (hβ_bounds n).1 (Real.rpow_pos_of_pos (Real.exp_pos _) _)).ne'
        (Real.rpow_pos_of_pos hlogR_pos _).ne',
      Real.log_mul (hβ_bounds n).1.ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
      Real.log_rpow (Real.exp_pos _), Real.log_rpow hlogR_pos] at hlog
    linarith
  have hγ_term : (K_const + 1) * r ^ n ≤ γ n * Real.log (Real.log R_pt) := by
    rw [show Real.log (Real.log R_pt) = A_val by simp only [R_pt, Real.log_exp]]
    have hA_eq : (c₀ / r) * r ^ n * A_val = (max K_const 0 + 1) * r ^ n := by
      simp only [A_val]; field_simp [(zero_lt_one.trans hr_gt1).ne', hc₀_pos.ne']
    calc (K_const + 1) * r ^ n ≤ (max K_const 0 + 1) * r ^ n := by gcongr; exact le_max_left _ _
      _ = (c₀ / r) * r ^ n * A_val := hA_eq.symm
      _ ≤ γ n * A_val := mul_le_mul_of_nonneg_right (hγ_lower n hn1) hA_pos.le
  have hβ_term : -K_const * r ^ n ≤ Real.log (βseq n) := by
    have hrn_pos : 0 < r ^ n := pow_pos (zero_lt_one.trans hr_gt1) n
    have hb := log_beta_seq_bound hr_gt1 hC₄_pos (by linarith [min_le_left (1 / 2) (min cStar C₃)])
      hD_gt1 (fun j ↦ (hβ_bounds j).1) (fun _ ↦ rfl) (n := n)
    have hdiv : -K_const ≤ Real.log (βseq n) / r ^ n := by simp only [K_const]; linarith
    exact (mul_le_mul_of_nonneg_right hdiv hrn_pos.le).trans_eq (div_mul_cancel₀ _ hrn_pos.ne')
  linarith

/-- Counterexample on the critical hyperbola at `N = 3`, `α = 3 / 2`, `p = 2 / 3`, `q = 2 / 3`:
`(p, q) ∈ (0, N / (N - 2)) × (0, 1)`, `IsSingularClassifRegime`, and `IsSubcriticalDiracRegime`
all hold together with `(1 - α / N) * p + q = 1`, yet no nonnegative nontrivial classical
punctured solution of `-Δ u + u = I_α[u^p] u^q` exists, and in particular no `k > 0` admits a
positive singular solution satisfying the pole asymptotic. -/
theorem critical_hyperbola_counterexample_thm13 :
    (3 ≤ 3 ∧ 0 < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < 3 ∧
      0 < (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) < (3 : ℝ) / ((3 : ℝ) - 2) ∧
      0 < (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) < 1) ∧
    (1 - (3 / 2 : ℝ) / 3) * (2 / 3 : ℝ) + (2 / 3 : ℝ) = 1 ∧
    IsSingularClassifRegime 3 (3 / 2) (2 / 3) (2 / 3) ∧
    IsSubcriticalDiracRegime 3 (3 / 2) (2 / 3) (2 / 3) ∧
    (¬ ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsClassicalPuncturedChoquardSol (3 / 2) (2 / 3) (2 / 3) u ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 ≤ u x) ∧
        (∃ x₀ : EuclideanSpace ℝ (Fin 3), x₀ ≠ 0 ∧ u x₀ ≠ 0)) ∧
    (∀ k : ℝ, 0 < k → ¬ ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsClassicalPuncturedChoquardSol (3 / 2) (2 / 3) (2 / 3) u ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < u x) ∧
        IsDistributionalDiracChoquardSol (3 / 2) (2 / 3) (2 / 3) k u ∧
        Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ u x * ‖x‖ ^ ((3 : ℝ) - 2))
          (𝓝[≠] 0) (𝓝 (newtonianConst 3 * k))) := by
  have hno_sol : ¬ ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsClassicalPuncturedChoquardSol (3 / 2) (2 / 3) (2 / 3) u ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 ≤ u x) ∧
        (∃ x₀ : EuclideanSpace ℝ (Fin 3), x₀ ≠ 0 ∧ u x₀ ≠ 0) := by
    rintro ⟨u, hu, hnn, x₀, hx₀, hux₀⟩
    exact hux₀ (eq_zero_of_critical_hyperbola (N := 3) (α := 3 / 2) (p := 2 / 3) (q := 2 / 3)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hu hnn x₀ hx₀)
  refine ⟨by norm_num, by norm_num, by rw [isSingularClassifRegime_iff]; norm_num,
    by rw [isSubcriticalDiracRegime_iff]; norm_num, hno_sol, fun k _ ⟨u, hu, hpos, _, _⟩ ↦ ?_⟩
  have hx₀ := unitVec_ne_zero (N := 3) (by omega)
  exact hno_sol ⟨u, hu, fun x hx ↦ (hpos x hx).le, ⟨_, hx₀, (hpos _ hx₀).ne'⟩⟩

end CriticalHyperbolaNonexistence

end Papers.arxiv_1610_09062
