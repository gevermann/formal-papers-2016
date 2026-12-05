module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, "Emergence of the giant
   weak-component in directed random graphs with arbitrary degree distributions",
   arXiv:1607.03793, https://arxiv.org/abs/1607.03793v1, DOI:
   https://doi.org/10.1103/PhysRevE.94.012315. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_1607_03793.BoundedDegree

/-!
# Riccati Mean-Edge Process and Spot-Conversion Fractions

Complete formalization under standard Lean axioms of the Riccati ODE, global uniqueness,
asymptotic behavior, equal-bounds limit, and spot-conversion fraction API in Section III
of Ivan Kryven, *Emergence of the giant weak-component in directed random graphs with arbitrary
degree distributions* (`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.meanEdges_lt_min`, `hasDerivAt_meanEdges`,
  `strictMonoOn_meanEdges`, `meanEdges_pos`, `meanEdges_eq_of_riccati_ivp`,
  `tendsto_meanEdges_atTop`, `tendsto_meanEdges_eq_bounds`: exact Riccati initial-value
  problem `μ'(t) = (ν_{0,1} - μ(t))(ν_{1,0} - μ(t))`, `μ(0) = 0`, global uniqueness on
  `[0, ∞)`, asymptotic limit `min ν_{0,1} ν_{1,0}`, and equal-bounds limit `ν_{0,1} → ν_{1,0}`
  together with counterexamples to the printed squared-denominator formula.
- `Papers.arxiv_1607_03793.inSpotFraction_bounds`, `outSpotFraction_bounds`,
  `hasDerivAt_inSpotFraction`, `hasDerivAt_outSpotFraction`, `inSpotFraction_nonneg`,
  `outSpotFraction_nonneg`, `inSpotFraction_pos`, `outSpotFraction_pos`,
  `inSpotFraction_lt_min`, `outSpotFraction_lt_min`,
  `outSpotFraction_eq_mul_inSpotFraction`, `strictMonoOn_inSpotFraction`,
  `strictMonoOn_outSpotFraction`, `tendsto_inSpotFraction_atTop`,
  `tendsto_outSpotFraction_atTop`, `sSup_inSpotFraction_Ioi`,
  `sSup_outSpotFraction_Ioi`: bounds, ODEs, strict monotonicity, limits, and exact suprema
  of the in- and out-spot conversion fractions.

## Source correspondence

- `GWC.tex` lines 333-344, 395-397 (`eq:ode1000`, `eq:1000`): Riccati mean-edge ODE,
  closed-form solution, and equal-bounds limit.
- `GWC.tex` lines 443-460 (`eq:bounds`): spot-conversion fractions `c_n(t)`, `c_k(t)`,
  proportionality, monotonicity, and suprema.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal
open Filter Topology

/-! ### Riccati Mean-Edge Trajectory and Global Uniqueness -/

private lemma meanEdges_den_ne_zero {ν₀₁ ν₁₀ t : ℝ}
    (h₁₀ : 0 < ν₁₀) (hne : ν₀₁ ≠ ν₁₀) (ht : 0 ≤ t) :
    ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hexp : 1 ≤ Real.exp (t * (ν₁₀ - ν₀₁)) :=
      Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hlt.le))
    linarith [mul_le_mul_of_nonneg_left hexp h₁₀.le]
  · have hexp : Real.exp (t * (ν₁₀ - ν₀₁)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hgt.le))
    linarith [mul_le_mul_of_nonneg_left hexp h₁₀.le]

/-- Strict upper bound `meanEdges ν₀₁ ν₁₀ t < min ν₀₁ ν₁₀` for all `t ≥ 0` when
`0 < ν₀₁` and `0 < ν₁₀`. -/
theorem meanEdges_lt_min {ν₀₁ ν₁₀ t : ℝ}
    (h₀₁ : 0 < ν₀₁) (h₁₀ : 0 < ν₁₀) (ht : 0 ≤ t) :
    meanEdges ν₀₁ ν₁₀ t < min ν₀₁ ν₁₀ := by
  rw [meanEdges_def]
  by_cases heq : ν₀₁ = ν₁₀
  · subst heq
    simp only [↓reduceIte, min_self]
    have hden : 0 < 1 + ν₀₁ * t := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith
  · simp only [heq, ↓reduceIte]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · rw [min_eq_left hlt.le]
      have hΔ : 0 < ν₁₀ - ν₀₁ := sub_pos.mpr hlt
      have hexp : 1 ≤ Real.exp (t * (ν₁₀ - ν₀₁)) := Real.one_le_exp (by positivity)
      have hden : ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) < 0 := by nlinarith
      have hquot : 0 < ν₀₁ * (ν₀₁ - ν₁₀) / (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) :=
        div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₀₁ (sub_neg.mpr hlt)) hden
      linarith
    · rw [min_eq_right hgt.le]
      have hexp_le : Real.exp (t * (ν₁₀ - ν₀₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hgt.le))
      have hexp_pos : 0 < Real.exp (t * (ν₁₀ - ν₀₁)) := Real.exp_pos _
      have hden : 0 < ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) := by nlinarith
      have hquot : ν₀₁ - ν₁₀ <
          ν₀₁ * (ν₀₁ - ν₁₀) / (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) := by
        rw [lt_div_iff₀ hden]
        have hid : (ν₀₁ - ν₁₀) * (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) =
            ν₀₁ * (ν₀₁ - ν₁₀) - ν₁₀ * (ν₀₁ - ν₁₀) * Real.exp (t * (ν₁₀ - ν₀₁)) := by ring
        nlinarith [mul_pos h₁₀ (mul_pos (sub_pos.mpr hgt) hexp_pos)]
      linarith

/-- Exact Riccati differential equation `μ'(t) = (ν₀₁ - μ(t))(ν₁₀ - μ(t))` (`eq:ode1000`)
for `meanEdges` at every `t ≥ 0`. -/
theorem hasDerivAt_meanEdges {ν₀₁ ν₁₀ t : ℝ}
    (h₀₁ : 0 < ν₀₁) (h₁₀ : 0 < ν₁₀) (ht : 0 ≤ t) :
    HasDerivAt (meanEdges ν₀₁ ν₁₀)
      ((ν₀₁ - meanEdges ν₀₁ ν₁₀ t) * (ν₁₀ - meanEdges ν₀₁ ν₁₀ t)) t := by
  by_cases heq : ν₀₁ = ν₁₀
  · subst heq
    have hfn : meanEdges ν₀₁ ν₀₁ = fun s ↦ ν₀₁ ^ 2 * s / (1 + ν₀₁ * s) := by
      ext s; rw [meanEdges_def]; simp
    have hden : (1 + ν₀₁ * t) ≠ 0 := (by positivity : 0 < 1 + ν₀₁ * t).ne'
    have hnum_d : HasDerivAt (fun s ↦ ν₀₁ ^ 2 * s) (ν₀₁ ^ 2 * 1) t :=
      (hasDerivAt_id t).const_mul (ν₀₁ ^ 2)
    have hden_d : HasDerivAt (fun s ↦ 1 + ν₀₁ * s) (ν₀₁ * 1) t :=
      ((hasDerivAt_id t).const_mul ν₀₁).const_add 1
    have hd := hnum_d.div hden_d hden
    rw [hfn]
    refine hd.congr_deriv ?_
    dsimp only
    field_simp
    ring
  · have hfn : meanEdges ν₀₁ ν₁₀ = fun s ↦
        ν₀₁ - ν₀₁ * (ν₀₁ - ν₁₀) / (ν₀₁ - ν₁₀ * Real.exp (s * (ν₁₀ - ν₀₁))) := by
      ext s; rw [meanEdges_def]; simp [heq]
    have hden : ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) ≠ 0 :=
      meanEdges_den_ne_zero h₁₀ heq ht
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (s * (ν₁₀ - ν₀₁)))
        (Real.exp (t * (ν₁₀ - ν₀₁)) * (1 * (ν₁₀ - ν₀₁))) t :=
      (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).mul_const (ν₁₀ - ν₀₁))
    have hden_d : HasDerivAt (fun s ↦ ν₀₁ - ν₁₀ * Real.exp (s * (ν₁₀ - ν₀₁)))
        (-(ν₁₀ * (Real.exp (t * (ν₁₀ - ν₀₁)) * (1 * (ν₁₀ - ν₀₁))))) t :=
      (hexp_d.const_mul ν₁₀).const_sub ν₀₁
    have hdiv_d := (hasDerivAt_const t (ν₀₁ * (ν₀₁ - ν₁₀))).div hden_d hden
    have hd := hdiv_d.const_sub ν₀₁
    rw [hfn]
    refine hd.congr_deriv ?_
    dsimp only
    field_simp
    ring

/-- Strict monotonicity of `meanEdges ν₀₁ ν₁₀` on `[0, ∞)` when `0 < ν₀₁` and `0 < ν₁₀`. -/
theorem strictMonoOn_meanEdges {ν₀₁ ν₁₀ : ℝ} (h₀₁ : 0 < ν₀₁) (h₁₀ : 0 < ν₁₀) :
    StrictMonoOn (meanEdges ν₀₁ ν₁₀) (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) ?_
    (fun t ht ↦ (hasDerivAt_meanEdges h₀₁ h₁₀ (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ ?_)
  · intro t ht
    exact (hasDerivAt_meanEdges h₀₁ h₁₀ ht).continuousAt.continuousWithinAt
  · have hlt := meanEdges_lt_min h₀₁ h₁₀ (interior_subset ht)
    exact mul_pos (sub_pos.mpr (hlt.trans_le (min_le_left _ _)))
      (sub_pos.mpr (hlt.trans_le (min_le_right _ _)))

/-- Strict positivity `0 < meanEdges ν₀₁ ν₁₀ t` for all `t > 0` when `0 < ν₀₁` and
`0 < ν₁₀`. -/
theorem meanEdges_pos {ν₀₁ ν₁₀ t : ℝ} (h₀₁ : 0 < ν₀₁) (h₁₀ : 0 < ν₁₀) (ht : 0 < t) :
    0 < meanEdges ν₀₁ ν₁₀ t := by
  have hmem0 : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  simpa [meanEdges_zero] using strictMonoOn_meanEdges h₀₁ h₁₀ hmem0 (le_of_lt ht) ht

/-- Global uniqueness on `[0, ∞)` for the Riccati initial-value problem (`eq:ode1000`,
`eq:1000`): `μ'(t) = (ν₀₁ - μ(t))(ν₁₀ - μ(t))`, `μ(0) = 0`. -/
theorem meanEdges_eq_of_riccati_ivp {ν₀₁ ν₁₀ : ℝ} (h₀₁ : 0 < ν₀₁) (h₁₀ : 0 < ν₁₀)
    {μ : ℝ → ℝ} (hμ₀ : μ 0 = 0)
    (hμ' : ∀ t, 0 ≤ t → HasDerivWithinAt μ ((ν₀₁ - μ t) * (ν₁₀ - μ t)) (Set.Ici 0) t) :
    ∀ t, 0 ≤ t → μ t = meanEdges ν₀₁ ν₁₀ t := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [hμ₀, meanEdges_zero]
  · let m := meanEdges ν₀₁ ν₁₀
    let φ : ℝ → ℝ := fun s ↦ μ s - m s
    let ψ : ℝ → ℝ := fun s ↦ -(ν₀₁ + ν₁₀ - μ s - m s)
    have hμ_cont : ContinuousOn μ (Set.Icc 0 T) := fun s hs ↦
      (hμ' s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hm_cont : ContinuousOn m (Set.Icc 0 T) := fun s hs ↦
      (hasDerivAt_meanEdges h₀₁ h₁₀ hs.1).continuousAt.continuousWithinAt
    have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := hμ_cont.sub hm_cont
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
      (((continuousOn_const.sub hμ_cont).sub hm_cont).neg)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
    let M : ℝ := max C 0
    have hM_bound : ∀ s ∈ Set.Icc 0 T, ψ s ≤ M := fun s hs ↦
      (le_abs_self (ψ s)).trans ((Real.norm_eq_abs (ψ s) ▸ hC s hs).trans (le_max_left C 0))
    let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * M * s) * φ s ^ 2
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hφ_cont.pow 2)
    have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (f' := fun s ↦ 2 * Real.exp (-2 * M * s) * φ s ^ 2 * (ψ s - M)) hg_cont
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs' : s ∈ Set.Icc 0 T := interior_subset hs
        have hφ_d : HasDerivWithinAt φ (ψ s * φ s) (interior (Set.Icc 0 T)) s := by
          have hd1 : HasDerivWithinAt μ ((ν₀₁ - μ s) * (ν₁₀ - μ s))
              (interior (Set.Icc 0 T)) s :=
            (hμ' s hs'.1).mono (interior_subset.trans Set.Icc_subset_Ici_self)
          have hd2 := (hasDerivAt_meanEdges h₀₁ h₁₀ hs'.1).hasDerivWithinAt
            (s := interior (Set.Icc 0 T))
          refine (hd1.sub hd2).congr_deriv ?_
          dsimp [ψ, φ, m]
          ring
        have hsq_d : HasDerivWithinAt (fun u ↦ φ u ^ 2)
            (2 * φ s ^ 1 * (ψ s * φ s)) (interior (Set.Icc 0 T)) s := hφ_d.pow 2
        have hexp_d : HasDerivWithinAt (fun u ↦ Real.exp (-2 * M * u))
            (Real.exp (-2 * M * s) * (-2 * M * 1)) (interior (Set.Icc 0 T)) s :=
          ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-2 * M))).hasDerivWithinAt
        exact (hexp_d.mul hsq_d).congr_deriv (by ring)
      · have hs' : s ∈ Set.Icc 0 T := interior_subset hs
        have hle : ψ s - M ≤ 0 := sub_nonpos.mpr (hM_bound s hs')
        have hnn : 0 ≤ 2 * Real.exp (-2 * M * s) * φ s ^ 2 := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hnn hle
    have hg0 : g 0 = 0 := by simp [g, φ, m, hμ₀]
    have hgT_le : g T ≤ 0 :=
      hg0 ▸ hg_anti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
    have hgT_nn : 0 ≤ g T := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hgT_eq : Real.exp (-2 * M * T) * φ T ^ 2 = 0 := le_antisymm hgT_le hgT_nn
    have hsq0 : φ T ^ 2 = 0 :=
      (mul_eq_zero.mp hgT_eq).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Asymptotic convergence `lim_{t → ∞} meanEdges ν₀₁ ν₁₀ t = min ν₀₁ ν₁₀` when
`0 < ν₀₁` and `0 < ν₁₀`. -/
theorem tendsto_meanEdges_atTop {ν₀₁ ν₁₀ : ℝ} (h₀₁ : 0 < ν₀₁) (h₁₀ : 0 < ν₁₀) :
    Tendsto (meanEdges ν₀₁ ν₁₀) atTop (𝓝 (min ν₀₁ ν₁₀)) := by
  by_cases heq : ν₀₁ = ν₁₀
  · subst heq
    rw [min_self]
    have hlin : Tendsto (fun t : ℝ ↦ 1 + ν₀₁ * t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop h₀₁)
    have hinv : Tendsto (fun t : ℝ ↦ ν₀₁ / (1 + ν₀₁ * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlin
    have hsub : Tendsto (fun t : ℝ ↦ ν₀₁ - ν₀₁ / (1 + ν₀₁ * t)) atTop (𝓝 (ν₀₁ - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [meanEdges_def]; simp only [↓reduceIte]
    have hden : 1 + ν₀₁ * t ≠ 0 := (by positivity : 0 < 1 + ν₀₁ * t).ne'
    field_simp
    ring
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · rw [min_eq_left hlt.le]
      have hΔ : 0 < ν₁₀ - ν₀₁ := sub_pos.mpr hlt
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * (ν₁₀ - ν₀₁))) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hΔ)
      have hden : Tendsto (fun t : ℝ ↦ ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) - ν₀₁) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-ν₀₁) (hexp.const_mul_atTop h₁₀)
      have hdiv : Tendsto (fun t : ℝ ↦
          ν₀₁ * (ν₁₀ - ν₀₁) / (ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) - ν₀₁)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      have hsub := (tendsto_const_nhds (x := ν₀₁)).sub hdiv
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [meanEdges_def]; simp only [heq, ↓reduceIte]
      have hneg : ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) - ν₀₁ =
          -(ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) := by ring
      rw [hneg, div_neg]
      ring
    · rw [min_eq_right hgt.le]
      have hΔ : ν₁₀ - ν₀₁ < 0 := sub_neg.mpr hgt
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * (ν₁₀ - ν₀₁))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hΔ)
      have hden : Tendsto (fun t : ℝ ↦ ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)))
          atTop (𝓝 ν₀₁) := by
        simpa using tendsto_const_nhds.sub (hexp.const_mul ν₁₀)
      have hdiv := (tendsto_const_nhds (x := ν₀₁ * (ν₀₁ - ν₁₀))).div hden h₀₁.ne'
      have hsub := (tendsto_const_nhds (x := ν₀₁)).sub hdiv
      have hval : ν₀₁ - ν₀₁ * (ν₀₁ - ν₁₀) / ν₀₁ = ν₁₀ := by field_simp; ring
      rw [hval] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [meanEdges_def]; simp [heq]

/-- Repaired equal-bounds limit `lim_{ν₀₁ → ν₁₀} meanEdges ν₀₁ ν₁₀ t = ν₁₀ ^ 2 * t / (1 + ν₁₀ * t)`
for all `0 < ν₁₀` and `t ≥ 0` (correcting the printed squared-denominator formula). -/
theorem tendsto_meanEdges_eq_bounds {ν₁₀ t : ℝ} (h₁₀ : 0 < ν₁₀) (ht : 0 ≤ t) :
    Tendsto (fun ν₀₁ ↦ meanEdges ν₀₁ ν₁₀ t) (𝓝[≠] ν₁₀)
      (𝓝 (ν₁₀ ^ 2 * t / (1 + ν₁₀ * t))) := by
  have hd0 : HasDerivAt (fun u : ℝ ↦ Real.exp (t * u)) (Real.exp (t * 0) * (t * 1)) 0 :=
    (Real.hasDerivAt_exp _).comp 0 ((hasDerivAt_id 0).const_mul t)
  rw [mul_zero, Real.exp_zero, one_mul, mul_one] at hd0
  have hslope_zero : Tendsto (fun u : ℝ ↦ (Real.exp (t * u) - 1) / u) (𝓝[≠] 0) (𝓝 t) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd0).congr fun u ↦ by
      simp [div_eq_inv_mul]
  have hsub_map : Tendsto (fun x : ℝ ↦ ν₁₀ - x) (𝓝[≠] ν₁₀) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ ↦ ν₁₀ - x) := continuous_const.sub continuous_id
      simpa using hc.tendsto ν₁₀ |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_ne_zero.mpr (Ne.symm hx)
  let Q : ℝ → ℝ := fun x ↦ (Real.exp (t * (ν₁₀ - x)) - 1) / (ν₁₀ - x)
  have hQ : Tendsto Q (𝓝[≠] ν₁₀) (𝓝 t) := hslope_zero.comp hsub_map
  have hx_nhds : Tendsto (fun x : ℝ ↦ x) (𝓝[≠] ν₁₀) (𝓝 ν₁₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x : ℝ ↦ x * ν₁₀ * Q x) (𝓝[≠] ν₁₀) (𝓝 (ν₁₀ ^ 2 * t)) := by
    have := (hx_nhds.mul (tendsto_const_nhds (x := ν₁₀))).mul hQ
    simpa [sq] using this
  have hden : Tendsto (fun x : ℝ ↦ 1 + ν₁₀ * Q x) (𝓝[≠] ν₁₀) (𝓝 (1 + ν₁₀ * t)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hQ)
  have hden_ne : 1 + ν₁₀ * t ≠ 0 := (by positivity : 0 < 1 + ν₁₀ * t).ne'
  refine (hnum.div hden hden_ne).congr' ?_
  have hpos_mem : {x : ℝ | 0 < x} ∈ 𝓝[≠] ν₁₀ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds h₁₀)
  filter_upwards [self_mem_nhdsWithin, hpos_mem] with x hxne _
  rw [meanEdges_def]; simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hxne
  simp only [hxne, ↓reduceIte, Pi.div_apply, Q]
  set E := Real.exp (t * (ν₁₀ - x))
  have hd1 : x - ν₁₀ * E ≠ 0 := meanEdges_den_ne_zero h₁₀ hxne ht
  have hd2 : ν₁₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxne)
  have hden_eq : 1 + ν₁₀ * ((E - 1) / (ν₁₀ - x)) = -(x - ν₁₀ * E) / (ν₁₀ - x) := by
    field_simp
    ring
  rw [hden_eq]
  field_simp
  ring

/-- Erratum counterexamples to the printed equal-bounds formula
`ν₁₀ ^ 2 * t / (1 + ν₁₀ * t) ^ 2`: at `ν₁₀ = 1, t = 1` it gives `1 / 4` instead of
`meanEdges 1 1 1 = 1 / 2`, and as `t → ∞` it decays to `0` rather than `ν₁₀`. -/
theorem meanEdges_eq_bounds_erratum_counterexample {ν₁₀ : ℝ} (h₁₀ : 0 < ν₁₀) :
    meanEdges 1 1 1 = 1 / 2 ∧
      meanEdges 1 1 1 ≠ (1 : ℝ) ^ 2 * 1 / (1 + 1 * 1) ^ 2 ∧
      Tendsto (fun t : ℝ ↦ ν₁₀ ^ 2 * t / (1 + ν₁₀ * t) ^ 2) atTop (𝓝 0) := by
  refine ⟨by rw [meanEdges_def]; norm_num, by rw [meanEdges_def]; norm_num, ?_⟩
  have hlin : Tendsto (fun t : ℝ ↦ 1 + ν₁₀ * t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop h₁₀)
  have hinv : Tendsto (fun t : ℝ ↦ ν₁₀ / (1 + ν₁₀ * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlin
  have hinv2 : Tendsto (fun t : ℝ ↦ ν₁₀ / (1 + ν₁₀ * t) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin)
  have hdiff := hinv.sub hinv2
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hden : 1 + ν₁₀ * t ≠ 0 := (by positivity : 0 < 1 + ν₁₀ * t).ne'
  field_simp
  ring

/-! ### Spot-Conversion Fractions, ODEs, Monotonicity, and Suprema (`eq:bounds`) -/

/-- Unit-interval bounds `0 ≤ inSpotFraction P t ≤ 1` for `t ≥ 0`. -/
theorem inSpotFraction_bounds {P : PMF (ℕ × ℕ)} {t : ℝ}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) (ht : 0 ≤ t) :
    0 ≤ inSpotFraction P t ∧ inSpotFraction P t ≤ 1 := by
  rw [inSpotFraction_def]
  have b := meanEdges_bounds h₀₁ h₁₀ ht
  exact ⟨div_nonneg b.1 h₁₀.le, (div_le_one h₁₀).mpr (b.2.trans (min_le_right _ _))⟩

/-- Unit-interval bounds `0 ≤ outSpotFraction P t ≤ 1` for `t ≥ 0`. -/
theorem outSpotFraction_bounds {P : PMF (ℕ × ℕ)} {t : ℝ}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) (ht : 0 ≤ t) :
    0 ≤ outSpotFraction P t ∧ outSpotFraction P t ≤ 1 := by
  rw [outSpotFraction_def]
  have b := meanEdges_bounds h₀₁ h₁₀ ht
  exact ⟨div_nonneg b.1 h₀₁.le, (div_le_one h₀₁).mpr (b.2.trans (min_le_left _ _))⟩

/-- Exact ODE `c_n'(t) = (ν_{0,1} - μ(t))(1 - c_n(t))` for `inSpotFraction` at `t ≥ 0`. -/
theorem hasDerivAt_inSpotFraction (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (inSpotFraction P)
      ((moment P 0 1 - meanEdges (moment P 0 1) (moment P 1 0) t) *
        (1 - inSpotFraction P t)) t := by
  have hfn : inSpotFraction P =
      fun s ↦ meanEdges (moment P 0 1) (moment P 1 0) s / moment P 1 0 := by
    ext s; exact inSpotFraction_def P s
  have hd := (hasDerivAt_meanEdges h₀₁ h₁₀ ht).div_const (moment P 1 0)
  rw [hfn]
  refine hd.congr_deriv ?_
  dsimp only
  have hne : moment P 1 0 ≠ 0 := h₁₀.ne'
  field_simp

/-- Exact ODE `c_k'(t) = (ν_{1,0} - μ(t))(1 - c_k(t))` for `outSpotFraction` at `t ≥ 0`. -/
theorem hasDerivAt_outSpotFraction (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (outSpotFraction P)
      ((moment P 1 0 - meanEdges (moment P 0 1) (moment P 1 0) t) *
        (1 - outSpotFraction P t)) t := by
  have hfn : outSpotFraction P =
      fun s ↦ meanEdges (moment P 0 1) (moment P 1 0) s / moment P 0 1 := by
    ext s; exact outSpotFraction_def P s
  have hd := (hasDerivAt_meanEdges h₀₁ h₁₀ ht).div_const (moment P 0 1)
  rw [hfn]
  refine hd.congr_deriv ?_
  dsimp only
  have hne : moment P 0 1 ≠ 0 := h₀₁.ne'
  field_simp

/-- Nonnegativity of `inSpotFraction P t` for `t ≥ 0`. -/
theorem inSpotFraction_nonneg {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ inSpotFraction P t :=
  (inSpotFraction_bounds h₁₀ h₀₁ ht).1

/-- Nonnegativity of `outSpotFraction P t` for `t ≥ 0`. -/
theorem outSpotFraction_nonneg {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ outSpotFraction P t :=
  (outSpotFraction_bounds h₁₀ h₀₁ ht).1

/-- Strict positivity of `inSpotFraction P t` for `t > 0`. -/
theorem inSpotFraction_pos {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 < t) :
    0 < inSpotFraction P t := by
  rw [inSpotFraction_def]
  exact div_pos (meanEdges_pos h₀₁ h₁₀ ht) h₁₀

/-- Strict positivity of `outSpotFraction P t` for `t > 0`. -/
theorem outSpotFraction_pos {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 < t) :
    0 < outSpotFraction P t := by
  rw [outSpotFraction_def]
  exact div_pos (meanEdges_pos h₀₁ h₁₀ ht) h₀₁

/-- Strict upper bound `inSpotFraction P t < min 1 (ν_{0,1} / ν_{1,0})` at every `t ≥ 0`. -/
theorem inSpotFraction_lt_min {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    inSpotFraction P t < min 1 (moment P 0 1 / moment P 1 0) := by
  rw [inSpotFraction_def, lt_min_iff]
  have hlt := meanEdges_lt_min h₀₁ h₁₀ ht
  rw [lt_min_iff] at hlt
  exact ⟨(div_lt_one h₁₀).mpr hlt.2, div_lt_div_of_pos_right hlt.1 h₁₀⟩

/-- Strict upper bound `outSpotFraction P t < min 1 (ν_{1,0} / ν_{0,1})` at every `t ≥ 0`. -/
theorem outSpotFraction_lt_min {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    outSpotFraction P t < min 1 (moment P 1 0 / moment P 0 1) := by
  rw [outSpotFraction_def, lt_min_iff]
  have hlt := meanEdges_lt_min h₀₁ h₁₀ ht
  rw [lt_min_iff] at hlt
  exact ⟨(div_lt_one h₀₁).mpr hlt.1, div_lt_div_of_pos_right hlt.2 h₀₁⟩

/-- Stoichiometric proportionality `c_k(t) = (ν_{1,0} / ν_{0,1}) c_n(t)`. -/
theorem outSpotFraction_eq_mul_inSpotFraction {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (t : ℝ) :
    outSpotFraction P t = moment P 1 0 / moment P 0 1 * inSpotFraction P t := by
  rw [outSpotFraction_def, inSpotFraction_def]
  have hne : moment P 1 0 ≠ 0 := h₁₀.ne'
  field_simp

/-- Strict monotonicity of `inSpotFraction P` on `[0, ∞)`. -/
theorem strictMonoOn_inSpotFraction {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    StrictMonoOn (inSpotFraction P) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [inSpotFraction_def, inSpotFraction_def]
  exact div_lt_div_of_pos_right (strictMonoOn_meanEdges h₀₁ h₁₀ ht₁ ht₂ hlt) h₁₀

/-- Strict monotonicity of `outSpotFraction P` on `[0, ∞)`. -/
theorem strictMonoOn_outSpotFraction {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    StrictMonoOn (outSpotFraction P) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [outSpotFraction_def, outSpotFraction_def]
  exact div_lt_div_of_pos_right (strictMonoOn_meanEdges h₀₁ h₁₀ ht₁ ht₂ hlt) h₀₁

/-- Asymptotic limit of `inSpotFraction P t` as `t → ∞`. -/
theorem tendsto_inSpotFraction_atTop {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    Tendsto (inSpotFraction P) atTop
      (𝓝 (if moment P 0 1 ≥ moment P 1 0 then 1 else moment P 0 1 / moment P 1 0)) := by
  have hlim : min (moment P 0 1) (moment P 1 0) / moment P 1 0 =
      if moment P 0 1 ≥ moment P 1 0 then 1 else moment P 0 1 / moment P 1 0 := by
    by_cases hge : moment P 0 1 ≥ moment P 1 0
    · simp [hge, h₁₀.ne']
    · have hlt : moment P 0 1 < moment P 1 0 := lt_of_not_ge hge
      simp [hge, min_eq_left hlt.le]
  rw [← hlim]
  have h := (tendsto_meanEdges_atTop h₀₁ h₁₀).div_const (moment P 1 0)
  exact h.congr fun t ↦ (inSpotFraction_def P t).symm

/-- Asymptotic limit of `outSpotFraction P t` as `t → ∞`. -/
theorem tendsto_outSpotFraction_atTop {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    Tendsto (outSpotFraction P) atTop
      (𝓝 (if moment P 0 1 ≥ moment P 1 0 then moment P 1 0 / moment P 0 1 else 1)) := by
  have hlim : min (moment P 0 1) (moment P 1 0) / moment P 0 1 =
      if moment P 0 1 ≥ moment P 1 0 then moment P 1 0 / moment P 0 1 else 1 := by
    by_cases hge : moment P 0 1 ≥ moment P 1 0
    · simp [hge]
    · have hlt : moment P 0 1 < moment P 1 0 := lt_of_not_ge hge
      simp [hge, min_eq_left hlt.le, h₀₁.ne']
  rw [← hlim]
  have h := (tendsto_meanEdges_atTop h₀₁ h₁₀).div_const (moment P 0 1)
  exact h.congr fun t ↦ (outSpotFraction_def P t).symm

/-- Upper-boundedness of `{c_n(t) | t > 0}`. -/
theorem bddAbove_image_inSpotFraction {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    BddAbove (inSpotFraction P '' Set.Ioi 0) := by
  refine ⟨min 1 (moment P 0 1 / moment P 1 0), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (inSpotFraction_lt_min h₁₀ h₀₁ ht.le).le

private lemma sSup_image_Ioi_eq_of_lt_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hle : ∀ t, 0 < t → f t ≤ L) (htend : Tendsto f atTop (𝓝 L)) :
    sSup (f '' Set.Ioi 0) = L := by
  have hbdd : BddAbove (f '' Set.Ioi 0) := ⟨L, by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩
  apply le_antisymm
  · refine csSup_le ⟨f 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hle t ht
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev : ∀ᶠ t : ℝ in atTop, L - ε < f t :=
      htend.eventually (Ioi_mem_nhds (by linarith))
    rcases (hev.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨t, hlt, ht⟩
    have hmem : f t ≤ sSup (f '' Set.Ioi 0) := le_csSup hbdd ⟨t, ht, rfl⟩
    linarith

/-- Exact supremum `sup_{t > 0} c_n(t)` (`eq:bounds`). -/
theorem sSup_inSpotFraction_Ioi {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    sSup (inSpotFraction P '' Set.Ioi 0) =
      if moment P 0 1 ≥ moment P 1 0 then 1 else moment P 0 1 / moment P 1 0 := by
  set L := if moment P 0 1 ≥ moment P 1 0 then (1 : ℝ) else moment P 0 1 / moment P 1 0
  have hL_eq : L = min 1 (moment P 0 1 / moment P 1 0) := by
    by_cases hge : moment P 0 1 ≥ moment P 1 0
    · have h1 : 1 ≤ moment P 0 1 / moment P 1 0 := (one_le_div h₁₀).mpr hge
      simp [L, hge, min_eq_left h1]
    · have hlt : moment P 0 1 < moment P 1 0 := lt_of_not_ge hge
      have h1 : moment P 0 1 / moment P 1 0 ≤ 1 := (div_le_one h₁₀).mpr hlt.le
      simp [L, hge, min_eq_right h1]
  refine sSup_image_Ioi_eq_of_lt_tendsto (fun t ht ↦ ?_) (tendsto_inSpotFraction_atTop h₁₀ h₀₁)
  rw [hL_eq]
  exact (inSpotFraction_lt_min h₁₀ h₀₁ ht.le).le

/-- Upper-boundedness of `{c_k(t) | t > 0}`. -/
theorem bddAbove_image_outSpotFraction {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    BddAbove (outSpotFraction P '' Set.Ioi 0) := by
  refine ⟨min 1 (moment P 1 0 / moment P 0 1), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (outSpotFraction_lt_min h₁₀ h₀₁ ht.le).le

/-- Exact supremum `sup_{t > 0} c_k(t)` (`eq:bounds`). -/
theorem sSup_outSpotFraction_Ioi {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    sSup (outSpotFraction P '' Set.Ioi 0) =
      if moment P 0 1 ≥ moment P 1 0 then moment P 1 0 / moment P 0 1 else 1 := by
  set L := if moment P 0 1 ≥ moment P 1 0 then moment P 1 0 / moment P 0 1 else (1 : ℝ)
  have hL_eq : L = min 1 (moment P 1 0 / moment P 0 1) := by
    by_cases hge : moment P 0 1 ≥ moment P 1 0
    · have h1 : moment P 1 0 / moment P 0 1 ≤ 1 := (div_le_one h₀₁).mpr hge
      simp [L, hge, min_eq_right h1]
    · have hlt : moment P 0 1 < moment P 1 0 := lt_of_not_ge hge
      have h1 : 1 ≤ moment P 1 0 / moment P 0 1 := (one_le_div h₀₁).mpr hlt.le
      simp [L, hge, min_eq_left h1]
  refine sSup_image_Ioi_eq_of_lt_tendsto (fun t ht ↦ ?_) (tendsto_outSpotFraction_atTop h₁₀ h₀₁)
  rw [hL_eq]
  exact (outSpotFraction_lt_min h₁₀ h₀₁ ht.le).le

end Papers.arxiv_1607_03793
