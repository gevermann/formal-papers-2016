module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Montanaro, "Quantum states cannot be
   transmitted efficiently classically", arXiv:1612.06546, https://arxiv.org/abs/1612.06546,
   DOI: https://doi.org/10.22331/q-2019-06-28-154. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_06546.Defs
import Papers.arxiv_1612_06546.GaussianCosh
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Gaussian Skewed Anticoncentration (Theorem `thm:gaussian`, Section 4)

This module proves **Theorem `thm:gaussian`** (`commcomp-v7.tex:479-534`): for all `c, ε > 0`,
there exist `δ > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`, all `0 ≤ η ≤ c / √N`, all measurable
sets `A, B ⊆ ℝ^N` with `γ^N(A), γ^N(B) ≥ 2^{-δ N}`, and all `s ∈ ℝ`,
`(1 / 2) * (e^s Ξ_{-η}(A × B) + e^{-s} Ξ_η(A × B)) ≥ (1 - ε) γ^N(A) γ^N(B)`.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_1612_06546

/-! ### Step 3 helper: bounding the measure of the bad set `B''` -/

/-- Step 3 of Theorem `thm:gaussian`: the subset `B'' ⊆ B'` on which the conditioned `cosh`
expectation falls below `(1 - τ) * E₀` has Gaussian measure at most `τ * γ^N(B')`. -/
private theorem badSet_measure_le {N : ℕ} {c τ β₁ β₆ δ_cosh δ a s : ℝ}
    {A B A' B' : Set (EuclideanSpace ℝ (Fin N))}
    (hN_pos : (0 : ℝ) < (N : ℝ))
    (hτ_pos : 0 < τ) (hτ_le10 : τ ≤ 1 / 10)
    (hβ1_pos : 0 < β₁) (hβ1_le4 : β₁ ≤ 1 / 4) (h1β1_pos : 0 < 1 - β₁)
    (hβ6_pos : 0 < β₆) (hβ6_le : β₆ ≤ 1 / 2) (hβ6_c : 4 * c ^ 2 * β₆ ≤ τ / 4)
    (hδc_pos : 0 < δ_cosh) (hδ_pos : 0 < δ)
    (hδ_1 : δ ≤ (1 - (1 - β₆) ^ 2) * (1 - β₁) / 16)
    (hδ_2 : δ ≤ (1 - (1 - β₆) ^ 2) * (1 - β₁) * (τ / 4) * δ_cosh / 8)
    (ha_nonneg : 0 ≤ a) (ha_le : a ≤ 2 * c / Real.sqrt (N : ℝ))
    (hN_log1 : -Real.log (1 - τ) / δ < (N : ℝ))
    (hN_log2 : -Real.log (τ * (1 - τ)) / δ < (N : ℝ))
    (hA'_meas : MeasurableSet A') (hA'_pos : 0 < (stdGaussN N).real A')
    (hB'_pos : 0 < (stdGaussN N).real B')
    (hA_lb : (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ (stdGaussN N).real A)
    (hB_lb : (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ (stdGaussN N).real B)
    (hA'_lb : (1 - τ) * (stdGaussN N).real A ≤ (stdGaussN N).real A')
    (hB'_lb : (1 - τ) * (stdGaussN N).real B ≤ (stdGaussN N).real B')
    (hB'_shell : ∀ y ∈ B', (1 - β₁) * (N : ℝ) ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ (1 + β₁) * (N : ℝ))
    (hcosh : ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      InformationTheory.klDiv P (gaussianReal 0 1) < ENNReal.ofReal δ_cosh →
        ∀ z α : ℝ, 0 ≤ α → α ≤ 4 * c →
          ENNReal.ofReal (Real.exp (α ^ 2 / 2) - τ / 4) ≤
            ∫⁻ x, ENNReal.ofReal (Real.cosh (α * x + z)) ∂P) :
    (stdGaussN N).real
      {y ∈ B' | ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂(condOn (stdGaussN N) A') ≤
        ENNReal.ofReal ((1 - τ) * Real.exp (a ^ 2 * (1 - β₁) * (N : ℝ) / 2))} ≤
      τ * (stdGaussN N).real B' := by
  let E := EuclideanSpace ℝ (Fin N)
  let μA : Measure E := condOn (stdGaussN N) A'
  have : IsProbabilityMeasure μA := isProbabilityMeasure_condOn (stdGaussN N) hA'_pos
  let β₂ : ℝ := τ
  let β₃ : ℝ := τ
  let β₄ : ℝ := τ
  let β₅ : ℝ := τ / 4
  let β₇ : ℝ := τ / 4
  have hβ5_pos : 0 < β₅ := by positivity
  let θ : ℝ := 1 - (1 - β₆) ^ 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; nlinarith only [hβ6_pos, hβ6_le]
  let E₀ : ℝ := Real.exp (a ^ 2 * (1 - β₁) * (N : ℝ) / 2)
  have hE₀_ge1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  let B'' : Set E :=
    {y ∈ B' | ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA ≤
      ENNReal.ofReal ((1 - β₃) * E₀)}
  change (stdGaussN N).real B'' ≤ β₄ * (stdGaussN N).real B'
  by_contra hbig
  push Not at hbig
  let Good (m : ℕ) : Prop :=
    ∃ v : Fin m → E, Orthonormal ℝ v ∧
      ∀ j : Fin m, ENNReal.ofReal (β₅ * δ_cosh) <
        ∫⁻ w, InformationTheory.klDiv ((coordPairLaw μA v j).condKernel w) (gaussianReal 0 1)
          ∂(coordPairLaw μA v j).fst
  have hGood0 : Good 0 := ⟨Fin.elim0, by simp, fun j => Fin.elim0 j⟩
  have hGood_le (m : ℕ) (hm : Good m) : m ≤ N := by
    obtain ⟨v, hv, _⟩ := hm
    have h := hv.linearIndependent.fintype_card_le_finrank
    simpa [E] using h
  classical
  let Sgood : Finset ℕ := (Finset.range (N + 1)).filter Good
  have hSgood_ne : Sgood.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), hGood0⟩⟩
  let m : ℕ := Sgood.max' hSgood_ne
  have hm_good : Good m := (Finset.mem_filter.mp (Finset.max'_mem Sgood hSgood_ne)).2
  have hm_max : ¬ Good (m + 1) := by
    intro hsucc
    have hleN : m + 1 ≤ N := hGood_le (m + 1) hsucc
    have hmem : m + 1 ∈ Sgood :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hleN), hsucc⟩
    have hle := Finset.le_max' Sgood (m + 1) hmem
    omega
  obtain ⟨v, hv_orth, hv_kl⟩ := hm_good
  have hm_bound : (m : ℝ) * (β₅ * δ_cosh) ≤ 2 * δ * (N : ℝ) := by
    have hsum_gt : ENNReal.ofReal ((m : ℝ) * (β₅ * δ_cosh)) ≤
        ∑ j : Fin m,
          ∫⁻ w, InformationTheory.klDiv ((coordPairLaw μA v j).condKernel w) (gaussianReal 0 1)
            ∂(coordPairLaw μA v j).fst := by
      calc
        ENNReal.ofReal ((m : ℝ) * (β₅ * δ_cosh))
            = ∑ _j : Fin m, ENNReal.ofReal (β₅ * δ_cosh) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        _ ≤ ∑ j : Fin m,
              ∫⁻ w, InformationTheory.klDiv
                  ((coordPairLaw μA v j).condKernel w) (gaussianReal 0 1)
                  ∂(coordPairLaw μA v j).fst :=
              Finset.sum_le_sum fun j _ => (hv_kl j).le
    have hchain := hsum_gt.trans (sum_condKernel_klDiv_le μA hv_orth)
    rw [klDiv_condOn (stdGaussN N) hA'_meas hA'_pos] at hchain
    have hA'_le1 : (stdGaussN N).real A' ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hlog_nonneg : 0 ≤ -Real.log ((stdGaussN N).real A') :=
      neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg hA'_le1)
    have hreal : (m : ℝ) * (β₅ * δ_cosh) ≤ -Real.log ((stdGaussN N).real A') :=
      (ENNReal.ofReal_le_ofReal_iff hlog_nonneg).mp hchain
    have h1β2_pos : 0 < 1 - β₂ := by dsimp only [β₂]; linarith only [hτ_le10]
    have hA'_exp : (1 - β₂) * Real.exp (-δ * (N : ℝ)) ≤ (stdGaussN N).real A' := by
      have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hexp_2 : Real.exp (-δ * (N : ℝ)) ≤ (2 : ℝ) ^ (-δ * (N : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hlog2_lt.le (mul_pos hδ_pos hN_pos).le
        linarith only [hmul]
      calc
        (1 - β₂) * Real.exp (-δ * (N : ℝ)) ≤ (1 - β₂) * (2 : ℝ) ^ (-δ * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_2 h1β2_pos.le
        _ ≤ (1 - β₂) * (stdGaussN N).real A := mul_le_mul_of_nonneg_left hA_lb h1β2_pos.le
        _ ≤ (stdGaussN N).real A' := hA'_lb
    have hlog_le : -Real.log ((stdGaussN N).real A') ≤ 2 * δ * (N : ℝ) := by
      have h1 : Real.log ((1 - β₂) * Real.exp (-δ * (N : ℝ))) ≤
          Real.log ((stdGaussN N).real A') :=
        Real.log_le_log (mul_pos h1β2_pos (Real.exp_pos _)) hA'_exp
      rw [Real.log_mul h1β2_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : -Real.log (1 - β₂) < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_log1
      linarith only [h1, h2]
    exact hreal.trans hlog_le
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hex_y : ∃ y ∈ B'', (1 - β₆) * ‖y‖ ≤ ‖Wᗮ.starProjection y‖ := by
    by_contra hcone
    push Not at hcone
    have hB''_sub : B'' ⊆ {y : E | θ * (1 - β₁) * (N : ℝ) ≤ ‖W.starProjection y‖ ^ 2} := by
      intro y hy
      have hpyth : ‖W.starProjection y‖ ^ 2 + ‖Wᗮ.starProjection y‖ ^ 2 = ‖y‖ ^ 2 := by
        have horth : ⟪W.starProjection y, Wᗮ.starProjection y⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem y)
            (Wᗮ.starProjection_apply_mem y)
        have hsum := W.starProjection_add_starProjection_orthogonal y
        calc
          ‖W.starProjection y‖ ^ 2 + ‖Wᗮ.starProjection y‖ ^ 2
              = ‖W.starProjection y + Wᗮ.starProjection y‖ ^ 2 := by
                rw [norm_add_sq_real, horth]; ring
          _ = ‖y‖ ^ 2 := by rw [hsum]
      have hlt := hcone y hy
      have hsq : ‖Wᗮ.starProjection y‖ ^ 2 ≤ ((1 - β₆) * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      have hy_lo : (1 - β₁) * (N : ℝ) ≤ ‖y‖ ^ 2 := (hB'_shell y hy.1).1
      have h1 : θ * ‖y‖ ^ 2 ≤ ‖W.starProjection y‖ ^ 2 := by
        dsimp only [θ]
        nlinarith only [hpyth, hsq]
      have h2 : θ * ((1 - β₁) * (N : ℝ)) ≤ θ * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hy_lo hθ_pos.le
      exact (by rw [mul_assoc]; exact h2 : θ * (1 - β₁) * (N : ℝ) ≤ θ * ‖y‖ ^ 2).trans h1
    have hdim_le : Module.finrank ℝ W ≤ m := by
      have h : Module.finrank ℝ W ≤ (Set.range v).toFinset.card :=
        finrank_span_le_card (R := ℝ) (Set.range v)
      have hcard : (Set.range v).toFinset.card ≤ m := by
        calc
          (Set.range v).toFinset.card = (Finset.univ.image v).card := by
            congr 1; ext x; simp
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = m := by simp
      exact h.trans hcard
    have hB''_upper : (stdGaussN N).real B'' ≤ Real.exp (-2 * δ * (N : ℝ)) := by
      have hmapW : (stdGaussN N).map (fun x : E => ‖W.starProjection x‖ ^ 2) =
          TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W : ℝ) := by
        rw [stdGaussN_eq, Submodule.map_norm_sq_starProjection_stdGaussian W]
      have hpre : (stdGaussN N).real {y : E | θ * (1 - β₁) * (N : ℝ) ≤ ‖W.starProjection y‖ ^ 2} =
          (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W : ℝ)).real
            (Set.Ici (θ * (1 - β₁) * (N : ℝ))) := by
        simp only [Measure.real, ← hmapW,
          Measure.map_apply (by fun_prop : Measurable fun x : E => ‖W.starProjection x‖ ^ 2)
            measurableSet_Ici]
        rfl
      have hchi_le :
          (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W : ℝ)).real
              (Set.Ici (θ * (1 - β₁) * (N : ℝ))) ≤
            (2 : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-θ * (1 - β₁) * (N : ℝ) / 4) := by
        rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with h0 | hpos
        · exfalso
          have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
          have hne : B''.Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hbig
            linarith only [hbig, mul_pos hτ_pos hB'_pos]
          obtain ⟨y, hy⟩ := hne
          have hy0 := hB''_sub hy
          have hy0' : θ * (1 - β₁) * (N : ℝ) ≤ 0 := by
            simpa [hWbot] using hy0
          have hpos_prod : 0 < θ * (1 - β₁) * (N : ℝ) :=
            mul_pos (mul_pos hθ_pos h1β1_pos) hN_pos
          linarith only [hy0', hpos_prod]
        · have hmk := chiSquared_meas_ge_le hpos (t := 1 / 4) (a := θ * (1 - β₁) * (N : ℝ))
            (by norm_num) (by norm_num)
          have h12 : (1 - 2 * (1 / 4 : ℝ)) ^ (-(Module.finrank ℝ W : ℝ) / 2) =
              (2 : ℝ) ^ ((Module.finrank ℝ W : ℝ) / 2) := by
            rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; ring
          rw [h12] at hmk
          refine hmk.trans ?_
          have h2pow : (2 : ℝ) ^ ((Module.finrank ℝ W : ℝ) / 2) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
          have heq : -(1 / 4) * (θ * (1 - β₁) * (N : ℝ)) = -θ * (1 - β₁) * (N : ℝ) / 4 := by ring
          rw [heq]
          gcongr
      calc
        (stdGaussN N).real B''
            ≤ (stdGaussN N).real {y : E | θ * (1 - β₁) * (N : ℝ) ≤ ‖W.starProjection y‖ ^ 2} :=
              measureReal_mono hB''_sub
        _ = (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W : ℝ)).real
              (Set.Ici (θ * (1 - β₁) * (N : ℝ))) := hpre
        _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-θ * (1 - β₁) * (N : ℝ) / 4) := hchi_le
        _ ≤ Real.exp ((m : ℝ) / 2) * Real.exp (-θ * (1 - β₁) * (N : ℝ) / 4) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hlog2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
              gcongr
              have hmul := mul_le_mul_of_nonneg_right hlog2.le
                (div_nonneg (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) ≤ 2))
              linarith only [hmul]
        _ = Real.exp ((m : ℝ) / 2 - θ * (1 - β₁) * (N : ℝ) / 4) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-2 * δ * (N : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hm_le : (m : ℝ) / 2 ≤ θ * (1 - β₁) * (N : ℝ) / 8 := by
                have h1 : (m : ℝ) * (β₅ * δ_cosh) ≤ 2 * (θ * (1 - β₁) * β₅ * δ_cosh / 8) *
                    (N : ℝ) :=
                  hm_bound.trans (by gcongr)
                have hpos : 0 < β₅ * δ_cosh := by positivity
                have h2 : (m : ℝ) * (β₅ * δ_cosh) ≤
                    (θ * (1 - β₁) * (N : ℝ) / 4) * (β₅ * δ_cosh) := by
                  linarith only [h1]
                have h3 : (m : ℝ) ≤ θ * (1 - β₁) * (N : ℝ) / 4 :=
                  le_of_mul_le_mul_right h2 hpos
                linarith only [h3]
              have hδN : 2 * δ * (N : ℝ) ≤ θ * (1 - β₁) * (N : ℝ) / 8 := by
                have hmul := mul_le_mul_of_nonneg_right hδ_1 hN_pos.le
                linarith only [hmul]
              linarith only [hm_le, hδN]
    have hB''_lower : Real.exp (-2 * δ * (N : ℝ)) ≤ β₄ * (stdGaussN N).real B' := by
      have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hexp_2 : Real.exp (-δ * (N : ℝ)) ≤ (2 : ℝ) ^ (-δ * (N : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hlog2_lt.le (mul_pos hδ_pos hN_pos).le
        linarith only [hmul]
      have hfac : Real.exp (-δ * (N : ℝ)) ≤ β₄ * (1 - β₂) := by
        have h1 : -Real.log (β₄ * (1 - β₂)) < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_log2
        have h2 := Real.exp_le_exp.mpr
          (show -δ * (N : ℝ) ≤ Real.log (β₄ * (1 - β₂)) by linarith only [h1])
        rwa [Real.exp_log (mul_pos hτ_pos (by dsimp only [β₂]; linarith only [hτ_le10]))] at h2
      have hβ4_1β2 : 0 ≤ β₄ * (1 - β₂) :=
        mul_nonneg hτ_pos.le (by dsimp only [β₂]; linarith only [hτ_le10])
      calc
        Real.exp (-2 * δ * (N : ℝ))
            = Real.exp (-δ * (N : ℝ)) * Real.exp (-δ * (N : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ (β₄ * (1 - β₂)) * (2 : ℝ) ^ (-δ * (N : ℝ)) :=
              mul_le_mul hfac hexp_2 (Real.exp_pos _).le hβ4_1β2
        _ ≤ (β₄ * (1 - β₂)) * (stdGaussN N).real B :=
              mul_le_mul_of_nonneg_left hB_lb hβ4_1β2
        _ = β₄ * ((1 - β₂) * (stdGaussN N).real B) := by ring
        _ ≤ β₄ * (stdGaussN N).real B' := mul_le_mul_of_nonneg_left hB'_lb hτ_pos.le
    linarith only [hbig, hB''_upper, hB''_lower]
  obtain ⟨y, hy_mem, hy_perp_lb⟩ := hex_y
  set y_perp : E := Wᗮ.starProjection y
  set r_perp : ℝ := ‖y_perp‖
  have hy_norm_lo : Real.sqrt ((1 - β₁) * (N : ℝ)) ≤ ‖y‖ := by
    rw [Real.sqrt_le_iff]
    exact ⟨norm_nonneg y, (hB'_shell y hy_mem.1).1⟩
  have hy_norm_hi : ‖y‖ ≤ Real.sqrt ((1 + β₁) * (N : ℝ)) :=
    Real.le_sqrt_of_sq_le (hB'_shell y hy_mem.1).2
  have hr_pos : 0 < r_perp :=
    lt_of_lt_of_le (mul_pos (by linarith only [hβ6_le]) (Real.sqrt_pos.mpr (by positivity)))
      ((mul_le_mul_of_nonneg_left hy_norm_lo (by linarith only [hβ6_le])).trans hy_perp_lb)
  let u : E := r_perp⁻¹ • y_perp
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hu_orth (j : Fin m) : ⟪v j, u⟫ = 0 := by
    have hmem_W : v j ∈ W := Submodule.subset_span ⟨j, rfl⟩
    have hmem_Wo : u ∈ Wᗮ := Submodule.smul_mem Wᗮ _ (Wᗮ.starProjection_apply_mem y)
    exact Submodule.inner_right_of_mem_orthogonal hmem_W hmem_Wo
  let v' : Fin (m + 1) → E := Fin.snoc v u
  have hv'_orth : Orthonormal ℝ v' := by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · dsimp only [v']; rw [Fin.snoc_last]; exact hu_norm
      · dsimp only [v']; rw [Fin.snoc_castSucc]; exact hv_orth.1 k
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        dsimp only [v']
        rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]
        exact hu_orth j'
      · intro j
        refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
        · dsimp only [v']; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hu_orth i'
        · dsimp only [v']
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hv_orth.2 (fun heq => h (congrArg Fin.castSucc heq))
  have hkl_last :
      ∫⁻ w, InformationTheory.klDiv ((coordPairLaw μA v' (Fin.last m)).condKernel w)
          (gaussianReal 0 1) ∂(coordPairLaw μA v' (Fin.last m)).fst ≤
        ENNReal.ofReal (β₅ * δ_cosh) := by
    by_contra hgt
    push Not at hgt
    apply hm_max
    refine ⟨v', hv'_orth, fun j => ?_⟩
    refine Fin.lastCases hgt (fun k => ?_) j
    have heq_pair : coordPairLaw μA v' k.castSucc = coordPairLaw μA v k := by
      rw [coordPairLaw_eq, coordPairLaw_eq]
      congr 1
      funext x
      refine Prod.ext (funext fun i => ?_) ?_
      · simp only [coordProj_apply, v']
        have hcast : (⟨i.val, lt_trans i.2 (Nat.lt_succ_of_lt k.2)⟩ : Fin (m + 1)) =
            (⟨i.val, lt_trans i.2 k.2⟩ : Fin m).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      · dsimp only [v']
        rw [Fin.snoc_castSucc]
    simpa [heq_pair] using hv_kl k
  let ρ := coordPairLaw μA v' (Fin.last m)
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_coordPairLaw μA v' (Fin.last m)
  have : ProbabilityTheory.IsFiniteKernel
      (ProbabilityTheory.Kernel.const (Fin m → ℝ) (gaussianReal 0 1)) :=
    ⟨⟨1, ENNReal.one_lt_top, fun _ => by simp [measure_univ]⟩⟩
  have hkl_meas : Measurable fun w =>
      InformationTheory.klDiv (ρ.condKernel w) (gaussianReal 0 1) :=
    ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel
      (ProbabilityTheory.Kernel.const (Fin m → ℝ) (gaussianReal 0 1))
  let G : Set (Fin m → ℝ) :=
    {w | InformationTheory.klDiv (ρ.condKernel w) (gaussianReal 0 1) < ENNReal.ofReal δ_cosh}
  have hG_meas : MeasurableSet G := measurableSet_lt hkl_meas measurable_const
  have hG_compl_le : ρ.fst Gᶜ ≤ ENNReal.ofReal β₅ := by
    have hmarkov : ENNReal.ofReal δ_cosh * ρ.fst Gᶜ ≤
        ∫⁻ w, InformationTheory.klDiv (ρ.condKernel w) (gaussianReal 0 1) ∂ρ.fst := by
      calc
        ENNReal.ofReal δ_cosh * ρ.fst Gᶜ = ∫⁻ _ in Gᶜ, ENNReal.ofReal δ_cosh ∂ρ.fst := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ w in Gᶜ, InformationTheory.klDiv (ρ.condKernel w) (gaussianReal 0 1) ∂ρ.fst :=
          setLIntegral_mono' hG_meas.compl fun w hw => not_lt.mp hw
        _ ≤ ∫⁻ w, InformationTheory.klDiv (ρ.condKernel w) (gaussianReal 0 1) ∂ρ.fst :=
          setLIntegral_le_lintegral _ _
    have hle := hmarkov.trans hkl_last
    rw [ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal β₅)] at hle
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hδc_pos).ne'
      ENNReal.ofReal_ne_top).mp hle
  have hG_ge : ENNReal.ofReal (1 - β₅) ≤ ρ.fst G := by
    have hadd := measure_add_measure_compl (μ := ρ.fst) hG_meas
    rw [measure_univ] at hadd
    have h1 : ENNReal.ofReal (1 - β₅) + ENNReal.ofReal β₅ = 1 := by
      rw [← ENNReal.ofReal_add (by dsimp only [β₅]; linarith only [hτ_le10]) (by positivity),
        sub_add_cancel, ENNReal.ofReal_one]
    have h2 : ENNReal.ofReal (1 - β₅) + ρ.fst Gᶜ ≤ ρ.fst G + ρ.fst Gᶜ := by
      rw [hadd]
      calc
        ENNReal.ofReal (1 - β₅) + ρ.fst Gᶜ ≤ ENNReal.ofReal (1 - β₅) + ENNReal.ofReal β₅ := by
          gcongr
        _ = 1 := h1
    exact ENNReal.le_of_add_le_add_right (measure_ne_top _ _) h2
  let coeff : Fin m → ℝ := fun j => ⟪v j, y⟫
  have hinner_decomp (x : E) :
      ⟪x, y⟫ = r_perp * ⟪u, x⟫ + ∑ j : Fin m, coeff j * ⟪v j, x⟫ := by
    have hy_eq : y = (∑ j : Fin m, coeff j • v j) + r_perp • u := by
      have hsum := W.starProjection_add_starProjection_orthogonal y
      rw [starProjection_span_orthonormal hv_orth y] at hsum
      have hu_eq : r_perp • u = y_perp := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      rw [hu_eq]
      exact hsum.symm
    conv_lhs => rw [hy_eq]
    rw [inner_add_right, inner_sum, real_inner_smul_right, real_inner_comm x u]
    simp_rw [real_inner_smul_right, real_inner_comm x]
    ring
  let F : (Fin m → ℝ) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.cosh (a * r_perp * p.2 + (a * (∑ j : Fin m, coeff j * p.1 j) - s)))
  have hF_meas : Measurable F := by fun_prop
  have hlint_eq :
      ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA =
        ∫⁻ w, ∫⁻ t, F (w, t) ∂(ρ.condKernel w) ∂ρ.fst := by
    have hcomp :
        ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA = ∫⁻ p, F p ∂ρ := by
      have hρ_eq : ρ = μA.map (fun x =>
          (coordProj v' m (Nat.le_succ m) x, ⟪v' (Fin.last m), x⟫)) :=
        coordPairLaw_eq μA v' (Fin.last m)
      rw [hρ_eq]
      change ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA =
        ∫⁻ p : (Fin m → ℝ) × ℝ, F p ∂(μA.map fun x =>
          (coordProj v' m (Nat.le_succ m) x, ⟪v' (Fin.last m), x⟫))
      rw [lintegral_map hF_meas
        ((measurable_coordProj v' m (Nat.le_succ m)).prodMk
          (by fun_prop : Measurable fun x : E => ⟪v' (Fin.last m), x⟫))]
      refine lintegral_congr fun x => ?_
      dsimp only [F]
      congr 2
      rw [hinner_decomp x]
      have hv_eq : ∀ j : Fin m, coordProj v' m (Nat.le_succ m) x j = ⟪v j, x⟫ := fun j => by
        simp only [coordProj_apply, v']
        have hcast : (⟨j.val, lt_trans j.2 (Nat.lt_succ_self m)⟩ : Fin (m + 1)) = j.castSucc :=
          rfl
        rw [hcast, Fin.snoc_castSucc]
      simp_rw [hv_eq]
      simp only [v', Fin.snoc_last]
      ring
    have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
    rw [hcomp]
    conv_lhs => rw [← hdis]
    exact Measure.lintegral_compProd hF_meas
  have hα_nonneg : 0 ≤ a * r_perp := mul_nonneg ha_nonneg hr_pos.le
  have hα_le : a * r_perp ≤ 4 * c := by
    have hr_le_y : r_perp ≤ ‖y‖ := Submodule.norm_starProjection_apply_le Wᗮ y
    have hr_le_2N : r_perp ≤ 2 * Real.sqrt (N : ℝ) := by
      calc
        r_perp ≤ ‖y‖ := hr_le_y
        _ ≤ Real.sqrt ((1 + β₁) * (N : ℝ)) := hy_norm_hi
        _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt (by nlinarith only [hβ1_le4, hN_pos])
        _ = 2 * Real.sqrt (N : ℝ) := by
              rw [Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    calc
      a * r_perp ≤ (2 * c / Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul ha_le hr_le_2N hr_pos.le (ha_nonneg.trans ha_le)
      _ = 4 * c := by field_simp [(Real.sqrt_pos.mpr hN_pos).ne']; ring
  have honG : ∀ w ∈ G,
      ENNReal.ofReal (Real.exp ((a * r_perp) ^ 2 / 2) - β₇) ≤
        ∫⁻ t, F (w, t) ∂(ρ.condKernel w) := fun w hw =>
    hcosh (ρ.condKernel w) hw (a * (∑ j : Fin m, coeff j * w j) - s) (a * r_perp)
      hα_nonneg hα_le
  have hstrict :
      (1 - β₃) * E₀ < (1 - β₅) * (Real.exp ((a * r_perp) ^ 2 / 2) - β₇) := by
    have hsq_lb : a ^ 2 * (1 - β₆) ^ 2 * (1 - β₁) * (N : ℝ) / 2 ≤ (a * r_perp) ^ 2 / 2 := by
      have hr_sq : (1 - β₆) ^ 2 * ((1 - β₁) * (N : ℝ)) ≤ r_perp ^ 2 := by
        calc
          (1 - β₆) ^ 2 * ((1 - β₁) * (N : ℝ)) ≤ (1 - β₆) ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hB'_shell y hy_mem.1).1 (sq_nonneg _)
          _ = ((1 - β₆) * ‖y‖) ^ 2 := by ring
          _ ≤ r_perp ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by linarith only [hβ6_le]) (norm_nonneg y)) hy_perp_lb 2
      have hmul : a ^ 2 * ((1 - β₆) ^ 2 * ((1 - β₁) * (N : ℝ))) ≤ a ^ 2 * r_perp ^ 2 :=
        mul_le_mul_of_nonneg_left hr_sq (sq_nonneg a)
      linarith only [hmul, show (a * r_perp) ^ 2 = a ^ 2 * r_perp ^ 2 by ring]
    have hgap : a ^ 2 * (1 - β₁) * (N : ℝ) / 2 - a ^ 2 * (1 - β₆) ^ 2 * (1 - β₁) * (N : ℝ) / 2 ≤
        4 * c ^ 2 * β₆ := by
      have ha_sq : a ^ 2 * (N : ℝ) ≤ 4 * c ^ 2 := by
        calc
          a ^ 2 * (N : ℝ) ≤ (2 * c / Real.sqrt (N : ℝ)) ^ 2 * (N : ℝ) := by gcongr
          _ = 4 * c ^ 2 := by
                rw [div_pow, Real.sq_sqrt hN_pos.le]
                field_simp [hN_pos.ne']
                ring
      have hθ_le : 1 - (1 - β₆) ^ 2 ≤ 2 * β₆ := by nlinarith only [sq_nonneg β₆]
      have hθ_nn : 0 ≤ 1 - (1 - β₆) ^ 2 := hθ_pos.le
      have hfac : (1 - (1 - β₆) ^ 2) * (1 - β₁) / 2 ≤ β₆ := by
        nlinarith only [hθ_le, hθ_nn, hβ1_pos, h1β1_pos]
      have hfac_nn : 0 ≤ (1 - (1 - β₆) ^ 2) * (1 - β₁) / 2 :=
        div_nonneg (mul_nonneg hθ_nn h1β1_pos.le) (by norm_num)
      calc
        a ^ 2 * (1 - β₁) * (N : ℝ) / 2 - a ^ 2 * (1 - β₆) ^ 2 * (1 - β₁) * (N : ℝ) / 2
            = (a ^ 2 * (N : ℝ)) * ((1 - (1 - β₆) ^ 2) * (1 - β₁) / 2) := by ring
        _ ≤ (4 * c ^ 2) * β₆ := mul_le_mul ha_sq hfac hfac_nn (by positivity)
        _ = 4 * c ^ 2 * β₆ := by ring
    have hexp_ratio : (1 - τ / 4) * E₀ ≤ Real.exp ((a * r_perp) ^ 2 / 2) := by
      have h1 : Real.exp (-(4 * c ^ 2 * β₆)) * E₀ ≤ Real.exp ((a * r_perp) ^ 2 / 2) := by
        dsimp only [E₀]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hsq_lb, hgap])
      have h2 : 1 - τ / 4 ≤ Real.exp (-(4 * c ^ 2 * β₆)) := by
        linarith only [Real.add_one_le_exp (-(4 * c ^ 2 * β₆)), hβ6_c]
      calc
        (1 - τ / 4) * E₀ ≤ Real.exp (-(4 * c ^ 2 * β₆)) * E₀ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ Real.exp ((a * r_perp) ^ 2 / 2) := h1
    have hterm : (1 - τ / 2) * E₀ ≤ Real.exp ((a * r_perp) ^ 2 / 2) - β₇ := by
      dsimp only [β₇]
      nlinarith only [hexp_ratio, hE₀_ge1, hτ_pos]
    dsimp only [β₃, β₅]
    have hmul := mul_le_mul_of_nonneg_left hterm
      (by linarith only [hτ_le10] : (0 : ℝ) ≤ 1 - τ / 4)
    have hcoef : 1 - τ < (1 - τ / 4) * (1 - τ / 2) := by nlinarith only [hτ_pos, sq_nonneg τ]
    have hlt : (1 - τ) * E₀ < (1 - τ / 4) * ((1 - τ / 2) * E₀) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hcoef (by linarith only [hE₀_ge1])
    exact lt_of_lt_of_le hlt hmul
  have hgt_lint :
      ENNReal.ofReal ((1 - β₃) * E₀) <
        ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA := by
    have h1 : ENNReal.ofReal ((1 - β₅) * (Real.exp ((a * r_perp) ^ 2 / 2) - β₇)) ≤
        ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA := by
      rw [hlint_eq]
      calc
        ENNReal.ofReal ((1 - β₅) * (Real.exp ((a * r_perp) ^ 2 / 2) - β₇))
            = ENNReal.ofReal (1 - β₅) * ENNReal.ofReal (Real.exp ((a * r_perp) ^ 2 / 2) - β₇) :=
              ENNReal.ofReal_mul (by dsimp only [β₅]; linarith only [hτ_le10])
        _ ≤ ρ.fst G * ENNReal.ofReal (Real.exp ((a * r_perp) ^ 2 / 2) - β₇) := by gcongr
        _ = ∫⁻ _ in G, ENNReal.ofReal (Real.exp ((a * r_perp) ^ 2 / 2) - β₇) ∂ρ.fst := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ w in G, ∫⁻ t, F (w, t) ∂(ρ.condKernel w) ∂ρ.fst :=
              setLIntegral_mono' hG_meas honG
        _ ≤ ∫⁻ w, ∫⁻ t, F (w, t) ∂(ρ.condKernel w) ∂ρ.fst := setLIntegral_le_lintegral _ _
    have hrhs_pos : 0 < (1 - β₅) * (Real.exp ((a * r_perp) ^ 2 / 2) - β₇) :=
      lt_trans (by dsimp only [β₃]; nlinarith only [hE₀_ge1, hτ_le10]) hstrict
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hstrict) h1
  exact not_le.mpr hgt_lint hy_mem.2

/-- **Theorem `thm:gaussian`** (`commcomp-v7.tex:479-534`):
for all `c, ε > 0`, there exist `δ > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`, all
`0 ≤ η ≤ c / √N`, all measurable sets `A, B ⊆ ℝ^N` with `γ^N(A), γ^N(B) ≥ 2^{-δ N}`, and all
`s ∈ ℝ`,
`(1 / 2) * (e^s Ξ_{-η}(A × B) + e^{-s} Ξ_η(A × B)) ≥ (1 - ε) γ^N(A) γ^N(B)`. -/
theorem gaussian_skewed_anticoncentration {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ η : ℝ, 0 ≤ η → η ≤ c / Real.sqrt (N : ℝ) →
      ∀ (A B : Set (EuclideanSpace ℝ (Fin N))),
        MeasurableSet A → MeasurableSet B →
        (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ (stdGaussN N).real A →
        (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ (stdGaussN N).real B →
        ∀ s : ℝ,
          (1 - ε) * (stdGaussN N).real A * (stdGaussN N).real B ≤
            (1 / 2) * (Real.exp s * (gaussCorrelated N (-η)).real (A ×ˢ B) +
              Real.exp (-s) * (gaussCorrelated N η).real (A ×ˢ B)) := by
  let τ : ℝ := min (1 / 10) (ε / 10)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le10 : τ ≤ 1 / 10 := min_le_left _ _
  have hτ_leε : τ ≤ ε / 10 := min_le_right _ _
  let β₁ : ℝ := min (1 / 4) (τ / (3 * c ^ 2))
  have hβ1_pos : 0 < β₁ := lt_min (by norm_num) (by positivity)
  have hβ1_le4 : β₁ ≤ 1 / 4 := min_le_left _ _
  have h1β1_pos : 0 < 1 - β₁ := by linarith
  have hβ1_c : β₁ * (3 * c ^ 2) ≤ τ :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * c ^ 2)).mp (min_le_right (1 / 4) (τ / (3 * c ^ 2)))
  let β₂ : ℝ := τ
  let β₃ : ℝ := τ
  let β₄ : ℝ := τ
  let β₅ : ℝ := τ / 4
  let β₇ : ℝ := τ / 4
  have hβ5_pos : 0 < β₅ := by positivity
  let β₆ : ℝ := min (1 / 2) (τ / (16 * c ^ 2))
  have hβ6_pos : 0 < β₆ := lt_min (by norm_num) (by positivity)
  have hβ6_le : β₆ ≤ 1 / 2 := min_le_left _ _
  have hβ6_c : 4 * c ^ 2 * β₆ ≤ τ / 4 := by
    have h : β₆ * (16 * c ^ 2) ≤ τ :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * c ^ 2)).mp
        (min_le_right (1 / 2) (τ / (16 * c ^ 2)))
    linarith
  let θ : ℝ := 1 - (1 - β₆) ^ 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; nlinarith
  obtain ⟨δ_cosh, hδc_pos, hcosh⟩ := cosh_expect_ge_of_klDiv_lt (ε := β₇) (α₀ := 4 * c)
    (by positivity) (by positivity)
  let δ : ℝ := min (θ * (1 - β₁) / 16)
    (min (θ * (1 - β₁) * β₅ * δ_cosh / 8) (β₁ ^ 2 / 64))
  have hδ_pos : 0 < δ :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_1 : δ ≤ θ * (1 - β₁) / 16 := min_le_left _ _
  have hδ_2 : δ ≤ θ * (1 - β₁) * β₅ * δ_cosh / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_3 : δ ≤ β₁ ^ 2 / 64 := (min_le_right _ _).trans (min_le_right _ _)
  let R₀ : ℝ := max 1 (max (4 * c ^ 2)
    (max (4 * (1 + β₁) * c ^ 4 / τ)
      (max (Real.log (2 / β₂) / (β₁ ^ 2 / 32))
        (max (-Real.log (1 - β₂) / δ) (-Real.log (β₄ * (1 - β₂)) / δ)))))
  let N₀ : ℕ := Nat.ceil R₀ + 1
  refine ⟨δ, hδ_pos, N₀, fun N hN η hη0 hη_le A B hA hB hA_lb hB_lb s => ?_⟩
  let E := EuclideanSpace ℝ (Fin N)
  have hN_gt : R₀ < (N : ℝ) := by
    have h1 : R₀ ≤ (Nat.ceil R₀ : ℝ) := Nat.le_ceil R₀
    have h2 : (Nat.ceil R₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hN_gt)
  have hη_sq_le : η ^ 2 ≤ c ^ 2 / (N : ℝ) := by
    calc
      η ^ 2 ≤ (c / Real.sqrt (N : ℝ)) ^ 2 := by gcongr
      _ = c ^ 2 / (N : ℝ) := by rw [div_pow, Real.sq_sqrt hN_pos.le]
  have hη_sq_le_quarter : η ^ 2 ≤ 1 / 4 := by
    have h4c : 4 * c ^ 2 < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_gt
    calc
      η ^ 2 ≤ c ^ 2 / (N : ℝ) := hη_sq_le
      _ ≤ 1 / 4 := (div_le_iff₀ hN_pos).mpr (by linarith)
  have h1η_pos : 0 < 1 - η ^ 2 := by linarith
  -- Step 1: Restrict `A, B` to the thin shell `S`.
  let S : Set E := {x : E | (1 - β₁) * (N : ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (1 + β₁) * (N : ℝ)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const (by fun_prop : Measurable fun x : E => ‖x‖ ^ 2)).inter
      (measurableSet_le (by fun_prop : Measurable fun x : E => ‖x‖ ^ 2) measurable_const)
  let A' : Set E := A ∩ S
  let B' : Set E := B ∩ S
  have hA'_meas : MeasurableSet A' := hA.inter hS_meas
  have hB'_meas : MeasurableSet B' := hB.inter hS_meas
  have hSc_small : (stdGaussN N).real Sᶜ ≤ β₂ * (2 : ℝ) ^ (-δ * (N : ℝ)) := by
    have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hexp_2 : Real.exp (-δ * (N : ℝ)) ≤ (2 : ℝ) ^ (-δ * (N : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hmul : Real.log 2 * (δ * (N : ℝ)) ≤ 1 * (δ * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog2_lt.le (mul_pos hδ_pos hN_pos).le
      linarith only [hmul]
    have hN_log : Real.log (2 / β₂) / (β₁ ^ 2 / 32) < (N : ℝ) :=
      lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))) hN_gt
    have hexp_ratio : 2 * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) ≤ β₂ * Real.exp (-δ * (N : ℝ)) := by
      have harg : Real.log (2 / β₂) ≤ (β₁ ^ 2 / 16 - δ) * (N : ℝ) := by
        have h1 : Real.log (2 / β₂) < (N : ℝ) * (β₁ ^ 2 / 32) :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < β₁ ^ 2 / 32)).mp hN_log
        have h2 : β₁ ^ 2 / 32 ≤ β₁ ^ 2 / 16 - δ := by linarith only [hδ_3, sq_nonneg β₁]
        have h3 : (N : ℝ) * (β₁ ^ 2 / 32) ≤ (N : ℝ) * (β₁ ^ 2 / 16 - δ) :=
          mul_le_mul_of_nonneg_left h2 hN_pos.le
        linarith only [h1, h3]
      have hle := Real.exp_le_exp.mpr harg
      rw [Real.exp_log (by positivity)] at hle
      have hmul : 2 / β₂ * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) ≤ Real.exp (-δ * (N : ℝ)) := by
        calc
          2 / β₂ * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16)
              ≤ Real.exp ((β₁ ^ 2 / 16 - δ) * (N : ℝ)) * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) := by
                gcongr
          _ = Real.exp (-δ * (N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hβ2_pos : 0 < β₂ := hτ_pos
      calc
        2 * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16)
            = β₂ * (2 / β₂ * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16)) := by field_simp [hβ2_pos.ne']
        _ ≤ β₂ * Real.exp (-δ * (N : ℝ)) := by gcongr
    calc
      (stdGaussN N).real Sᶜ ≤ 2 * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) :=
        stdGaussN_thinShell_compl_le hβ1_pos hβ1_le4
      _ ≤ β₂ * Real.exp (-δ * (N : ℝ)) := hexp_ratio
      _ ≤ β₂ * (2 : ℝ) ^ (-δ * (N : ℝ)) := by gcongr
  have hA'_lb : (1 - β₂) * (stdGaussN N).real A ≤ (stdGaussN N).real A' := by
    have hsub : A ⊆ A' ∪ Sᶜ := fun x hx => by
      by_cases hxs : x ∈ S
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr hxs
    have hu : (stdGaussN N).real A ≤ (stdGaussN N).real A' + (stdGaussN N).real Sᶜ :=
      (measureReal_mono hsub).trans (measureReal_union_le A' Sᶜ)
    have hsc : (stdGaussN N).real Sᶜ ≤ β₂ * (stdGaussN N).real A :=
      hSc_small.trans (mul_le_mul_of_nonneg_left hA_lb hτ_pos.le)
    linarith only [hu, hsc]
  have hB'_lb : (1 - β₂) * (stdGaussN N).real B ≤ (stdGaussN N).real B' := by
    have hsub : B ⊆ B' ∪ Sᶜ := fun x hx => by
      by_cases hxs : x ∈ S
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr hxs
    have hu : (stdGaussN N).real B ≤ (stdGaussN N).real B' + (stdGaussN N).real Sᶜ :=
      (measureReal_mono hsub).trans (measureReal_union_le B' Sᶜ)
    have hsc : (stdGaussN N).real Sᶜ ≤ β₂ * (stdGaussN N).real B :=
      hSc_small.trans (mul_le_mul_of_nonneg_left hB_lb hτ_pos.le)
    linarith only [hu, hsc]
  have hA_pos : 0 < (stdGaussN N).real A :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hA_lb
  have hB_pos : 0 < (stdGaussN N).real B :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hB_lb
  have hA'_pos : 0 < (stdGaussN N).real A' :=
    lt_of_lt_of_le (mul_pos (by dsimp only [β₂]; linarith) hA_pos) hA'_lb
  have hB'_pos : 0 < (stdGaussN N).real B' :=
    lt_of_lt_of_le (mul_pos (by dsimp only [β₂]; linarith) hB_pos) hB'_lb
  -- Step 2: Density lower bound for `p_ζ` on `A' × B'` at `ζ = ±η`.
  let a : ℝ := η / (1 - η ^ 2)
  have ha_nonneg : 0 ≤ a := div_nonneg hη0 h1η_pos.le
  have ha_le : a ≤ 2 * c / Real.sqrt (N : ℝ) := by
    dsimp only [a]
    calc
      η / (1 - η ^ 2) ≤ (c / Real.sqrt (N : ℝ)) / (1 / 2) := by gcongr; linarith
      _ = 2 * c / Real.sqrt (N : ℝ) := by ring
  let C_shell : ℝ := (1 - η ^ 2) ^ (-(N : ℝ) / 2) *
    Real.exp (-η ^ 2 * (1 + β₁) * (N : ℝ) / (1 - η ^ 2))
  have hC_pos : 0 < C_shell := by positivity
  have hp_lb (ζ : ℝ) (hζ_sq : ζ ^ 2 = η ^ 2) :
      ENNReal.ofReal C_shell *
          ∫⁻ y in B', ∫⁻ x in A', ENNReal.ofReal (Real.exp (ζ * ⟪x, y⟫ / (1 - η ^ 2)))
            ∂(stdGaussN N) ∂(stdGaussN N) ≤
        gaussCorrelated N ζ (A ×ˢ B) := by
    have hζ_abs : |ζ| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, hζ_sq]; linarith
    have hmono : gaussCorrelated N ζ (A' ×ˢ B') ≤ gaussCorrelated N ζ (A ×ˢ B) :=
      measure_mono (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)
    refine le_trans ?_ hmono
    rw [gaussCorrelated_prod_eq_lintegral hζ_abs hA'_meas hB'_meas]
    have hswap :
        ∫⁻ y in B', ∫⁻ x in A',
            ENNReal.ofReal (C_shell * Real.exp (ζ * ⟪x, y⟫ / (1 - η ^ 2)))
            ∂(stdGaussN N) ∂(stdGaussN N) =
          ∫⁻ x in A', ∫⁻ y in B',
            ENNReal.ofReal (C_shell * Real.exp (ζ * ⟪x, y⟫ / (1 - η ^ 2)))
            ∂(stdGaussN N) ∂(stdGaussN N) := by
      have hm : Measurable (fun p : E × E =>
          ENNReal.ofReal (C_shell * Real.exp (ζ * ⟪p.1, p.2⟫ / (1 - η ^ 2)))) := by fun_prop
      exact (lintegral_lintegral_swap hm.aemeasurable).symm
    have hpull :
        ENNReal.ofReal C_shell *
            ∫⁻ y in B', ∫⁻ x in A', ENNReal.ofReal (Real.exp (ζ * ⟪x, y⟫ / (1 - η ^ 2)))
              ∂(stdGaussN N) ∂(stdGaussN N) =
          ∫⁻ y in B', ∫⁻ x in A',
            ENNReal.ofReal (C_shell * Real.exp (ζ * ⟪x, y⟫ / (1 - η ^ 2)))
            ∂(stdGaussN N) ∂(stdGaussN N) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hB'_meas fun y _ => ?_
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hA'_meas fun x _ => ?_
      rw [ENNReal.ofReal_mul hC_pos.le]
    rw [hpull, hswap]
    refine setLIntegral_mono' hA'_meas fun x hx => setLIntegral_mono' hB'_meas fun y hy => ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hζ_sq]
    dsimp only [C_shell]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hxy_norm : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * (1 + β₁) * (N : ℝ) := by linarith [hx.2.2, hy.2.2]
    have h1 :
        -η ^ 2 * (1 + β₁) * (N : ℝ) / (1 - η ^ 2) + ζ * ⟪x, y⟫ / (1 - η ^ 2) =
          (2 * ζ * ⟪x, y⟫ - η ^ 2 * (2 * (1 + β₁) * (N : ℝ))) / (2 * (1 - η ^ 2)) := by
      field_simp [h1η_pos.ne']; ring
    rw [h1]
    have hnum : 2 * ζ * ⟪x, y⟫ - η ^ 2 * (2 * (1 + β₁) * (N : ℝ)) ≤
        2 * ζ * ⟪x, y⟫ - η ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hxy_norm (sq_nonneg η)
      linarith only [hm]
    exact div_le_div_of_nonneg_right hnum (by linarith only [h1η_pos])
  -- Combine `ζ = -η` and `ζ = η` with skew weights `e^s` and `e^{-s}` into `cosh (a ⟪x, y⟫ - s)`.
  let μA : Measure E := condOn (stdGaussN N) A'
  have : IsProbabilityMeasure μA := isProbabilityMeasure_condOn (stdGaussN N) hA'_pos
  have hcosh_comb :
      ENNReal.ofReal C_shell * (stdGaussN N) A' *
          ∫⁻ y in B', ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA ∂(stdGaussN N) ≤
        ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal (Real.exp s) * gaussCorrelated N (-η) (A ×ˢ B) +
            ENNReal.ofReal (Real.exp (-s)) * gaussCorrelated N η (A ×ˢ B)) := by
    have hneg := hp_lb (-η) (by ring)
    have hpos := hp_lb η rfl
    have hmul_neg :
        ENNReal.ofReal (Real.exp s) *
            (ENNReal.ofReal C_shell *
              ∫⁻ y in B', ∫⁻ x in A',
                ENNReal.ofReal (Real.exp ((-η) * ⟪x, y⟫ / (1 - η ^ 2)))
                ∂(stdGaussN N) ∂(stdGaussN N)) ≤
          ENNReal.ofReal (Real.exp s) * gaussCorrelated N (-η) (A ×ˢ B) := by gcongr
    have hmul_pos :
        ENNReal.ofReal (Real.exp (-s)) *
            (ENNReal.ofReal C_shell *
              ∫⁻ y in B', ∫⁻ x in A',
                ENNReal.ofReal (Real.exp (η * ⟪x, y⟫ / (1 - η ^ 2)))
                ∂(stdGaussN N) ∂(stdGaussN N)) ≤
          ENNReal.ofReal (Real.exp (-s)) * gaussCorrelated N η (A ×ˢ B) := by gcongr
    have hsum :
        ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (Real.exp s) *
                (ENNReal.ofReal C_shell *
                  ∫⁻ y in B', ∫⁻ x in A',
                    ENNReal.ofReal (Real.exp ((-η) * ⟪x, y⟫ / (1 - η ^ 2)))
                    ∂(stdGaussN N) ∂(stdGaussN N)) +
              ENNReal.ofReal (Real.exp (-s)) *
                (ENNReal.ofReal C_shell *
                  ∫⁻ y in B', ∫⁻ x in A',
                    ENNReal.ofReal (Real.exp (η * ⟪x, y⟫ / (1 - η ^ 2)))
                    ∂(stdGaussN N) ∂(stdGaussN N))) ≤
          ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (Real.exp s) * gaussCorrelated N (-η) (A ×ˢ B) +
              ENNReal.ofReal (Real.exp (-s)) * gaussCorrelated N η (A ×ˢ B)) := by gcongr
    refine le_trans (le_of_eq ?_) hsum
    have hrew (y : E) :
        (stdGaussN N) A' * ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA =
          ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (Real.exp s) *
                ∫⁻ x in A', ENNReal.ofReal (Real.exp ((-η) * ⟪x, y⟫ / (1 - η ^ 2)))
                  ∂(stdGaussN N) +
              ENNReal.ofReal (Real.exp (-s)) *
                ∫⁻ x in A', ENNReal.ofReal (Real.exp (η * ⟪x, y⟫ / (1 - η ^ 2)))
                  ∂(stdGaussN N)) := by
      have hA'ne0 : (stdGaussN N) A' ≠ 0 := fun h => by simp [Measure.real, h] at hA'_pos
      have hA'top : (stdGaussN N) A' ≠ ⊤ := measure_ne_top _ _
      rw [show μA = ((stdGaussN N) A')⁻¹ • (stdGaussN N).restrict A' from condOn_eq _ _,
        lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hA'ne0 hA'top, one_mul]
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
        ← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hA'_meas fun x _ => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      have h1 : s + (-η) * ⟪x, y⟫ / (1 - η ^ 2) = -(a * ⟪x, y⟫ - s) := by dsimp only [a]; ring
      have h2 : -s + η * ⟪x, y⟫ / (1 - η ^ 2) = a * ⟪x, y⟫ - s := by dsimp only [a]; ring
      rw [h1, h2]
      ring
    calc
      ENNReal.ofReal C_shell * (stdGaussN N) A' *
          ∫⁻ y in B', ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA ∂(stdGaussN N)
          = ENNReal.ofReal C_shell *
              ∫⁻ y in B',
                (stdGaussN N) A' * ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA
                ∂(stdGaussN N) := by
            rw [mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
      _ = ENNReal.ofReal C_shell *
            ∫⁻ y in B',
              ENNReal.ofReal (1 / 2) *
                (ENNReal.ofReal (Real.exp s) *
                    ∫⁻ x in A', ENNReal.ofReal (Real.exp ((-η) * ⟪x, y⟫ / (1 - η ^ 2)))
                      ∂(stdGaussN N) +
                  ENNReal.ofReal (Real.exp (-s)) *
                    ∫⁻ x in A', ENNReal.ofReal (Real.exp (η * ⟪x, y⟫ / (1 - η ^ 2)))
                      ∂(stdGaussN N))
              ∂(stdGaussN N) := by
            congr 1
            exact setLIntegral_congr_fun hB'_meas fun y _ => hrew y
      _ = ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (Real.exp s) *
                (ENNReal.ofReal C_shell *
                  ∫⁻ y in B', ∫⁻ x in A',
                    ENNReal.ofReal (Real.exp ((-η) * ⟪x, y⟫ / (1 - η ^ 2)))
                    ∂(stdGaussN N) ∂(stdGaussN N)) +
              ENNReal.ofReal (Real.exp (-s)) *
                (ENNReal.ofReal C_shell *
                  ∫⁻ y in B', ∫⁻ x in A',
                    ENNReal.ofReal (Real.exp (η * ⟪x, y⟫ / (1 - η ^ 2)))
                    ∂(stdGaussN N) ∂(stdGaussN N))) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
              lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
            ring
  -- Step 3: Define the bad set `B'' ⊆ B'` and show `γ^N(B'') ≤ β₄ γ^N(B')`.
  let E₀ : ℝ := Real.exp (a ^ 2 * (1 - β₁) * (N : ℝ) / 2)
  have hE₀_ge1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  let B'' : Set E :=
    {y ∈ B' | ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA ≤
      ENNReal.ofReal ((1 - β₃) * E₀)}
  have hB''_meas : MeasurableSet B'' := by
    change MeasurableSet (B' ∩ {y : E | ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA ≤
      ENNReal.ofReal ((1 - β₃) * E₀)})
    refine hB'_meas.inter (measurableSet_le ?_ measurable_const)
    exact Measurable.lintegral_prod_left (by fun_prop : Measurable fun p : E × E =>
      ENNReal.ofReal (Real.cosh (a * ⟪p.1, p.2⟫ - s)))
  have hB''_small : (stdGaussN N).real B'' ≤ β₄ * (stdGaussN N).real B' := by
    have hN_log1 : -Real.log (1 - τ) / δ < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) hN_gt
    have hN_log2 : -Real.log (τ * (1 - τ)) / δ < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) hN_gt
    exact badSet_measure_le hN_pos hτ_pos hτ_le10 hβ1_pos hβ1_le4 h1β1_pos hβ6_pos hβ6_le hβ6_c
      hδc_pos hδ_pos hδ_1 hδ_2 ha_nonneg ha_le hN_log1 hN_log2 hA'_meas hA'_pos hB'_pos hA_lb
      hB_lb hA'_lb hB'_lb (fun _ hy => hy.2) hcosh
  -- Step 4: Integrate over `B' \ B''` and combine all multiplicative constants.
  have hBdiff_lb : (1 - β₄) * (stdGaussN N).real B' ≤ (stdGaussN N).real (B' \ B'') := by
    have hpart := measureReal_sdiff (μ := stdGaussN N) (s₂ := B'') (s₁ := B')
      (fun _ hx => hx.1) hB''_meas
    linarith only [hpart, hB''_small]
  have hlint_B' :
      ENNReal.ofReal ((1 - β₃) * E₀) * ENNReal.ofReal ((1 - β₄) * (stdGaussN N).real B') ≤
        ∫⁻ y in B', ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA ∂(stdGaussN N) := by
    have honDiff : ∀ y ∈ B' \ B'',
        ENNReal.ofReal ((1 - β₃) * E₀) ≤
          ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA := fun y hy => by
      have hnot : ¬ (∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA ≤
          ENNReal.ofReal ((1 - β₃) * E₀)) := fun hle => hy.2 ⟨hy.1, hle⟩
      exact (not_le.mp hnot).le
    calc
      ENNReal.ofReal ((1 - β₃) * E₀) * ENNReal.ofReal ((1 - β₄) * (stdGaussN N).real B')
          ≤ ENNReal.ofReal ((1 - β₃) * E₀) * (stdGaussN N) (B' \ B'') := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hBdiff_lb) (by positivity)
      _ = ∫⁻ _ in B' \ B'', ENNReal.ofReal ((1 - β₃) * E₀) ∂(stdGaussN N) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B' \ B'', ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA
            ∂(stdGaussN N) :=
            setLIntegral_mono' (hB'_meas.diff hB''_meas) honDiff
      _ ≤ ∫⁻ y in B', ∫⁻ x, ENNReal.ofReal (Real.cosh (a * ⟪x, y⟫ - s)) ∂μA
            ∂(stdGaussN N) :=
            lintegral_mono_set Set.sdiff_subset
  have hCE₀ : 1 - τ ≤ C_shell * E₀ := by
    have h1 : Real.exp ((N : ℝ) * η ^ 2 / 2) ≤ (1 - η ^ 2) ^ (-(N : ℝ) / 2) := by
      have hle : 1 - η ^ 2 ≤ Real.exp (-η ^ 2) := by linarith only [Real.add_one_le_exp (-η ^ 2)]
      have hpow : (Real.exp (-η ^ 2)) ^ (-(N : ℝ) / 2) ≤ (1 - η ^ 2) ^ (-(N : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos h1η_pos hle (by linarith only [hN_pos])
      rw [← Real.exp_mul] at hpow
      convert hpow using 2
      ring
    have hinv : 1 / (1 - η ^ 2) ≤ 1 + 2 * η ^ 2 := by
      rw [div_le_iff₀ h1η_pos]
      nlinarith only [hη_sq_le_quarter, sq_nonneg η]
    have hN_c4 : 4 * (1 + β₁) * c ^ 4 / τ < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN_gt
    have hexp_lb : -τ ≤ (N : ℝ) * η ^ 2 / 2 - η ^ 2 * (1 + β₁) * (N : ℝ) / (1 - η ^ 2) +
        a ^ 2 * (1 - β₁) * (N : ℝ) / 2 := by
      have hterm1 : (1 - β₁) * (N : ℝ) * η ^ 2 / 2 ≤ a ^ 2 * (1 - β₁) * (N : ℝ) / 2 := by
        have ha_sq : η ^ 2 ≤ a ^ 2 := by
          dsimp only [a]
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos h1η_pos)]
          exact mul_le_of_le_one_right (sq_nonneg η)
            (by nlinarith only [hη_sq_le_quarter, sq_nonneg η])
        have hnonneg : 0 ≤ (1 - β₁) * (N : ℝ) / 2 := by positivity
        have hm := mul_le_mul_of_nonneg_right ha_sq hnonneg
        linarith only [hm]
      have hterm2 : η ^ 2 * (1 + β₁) * (N : ℝ) / (1 - η ^ 2) ≤
          (1 + β₁) * (1 + 2 * η ^ 2) * ((N : ℝ) * η ^ 2) := by
        have h : η ^ 2 * (1 + β₁) * (N : ℝ) / (1 - η ^ 2) =
            (1 + β₁) * (1 / (1 - η ^ 2)) * ((N : ℝ) * η ^ 2) := by ring
        rw [h]
        have hnonneg : 0 ≤ (1 + β₁) * ((N : ℝ) * η ^ 2) := by positivity
        have hm := mul_le_mul_of_nonneg_right hinv hnonneg
        linarith only [hm]
      have hNη2 : (N : ℝ) * η ^ 2 ≤ c ^ 2 := by
        have := (le_div_iff₀ hN_pos).mp hη_sq_le
        linarith only [this]
      have h2_err : 2 * (1 + β₁) * η ^ 2 * ((N : ℝ) * η ^ 2) ≤ τ / 2 := by
        have h1' : 2 * (1 + β₁) * c ^ 4 / (N : ℝ) ≤ τ / 2 := by
          rw [div_le_iff₀ hN_pos]
          have := (div_lt_iff₀ hτ_pos).mp hN_c4
          linarith only [this]
        have h2' : η ^ 2 * ((N : ℝ) * η ^ 2) ≤ c ^ 4 / (N : ℝ) := by
          calc
            η ^ 2 * ((N : ℝ) * η ^ 2) ≤ (c ^ 2 / (N : ℝ)) * c ^ 2 := by gcongr
            _ = c ^ 4 / (N : ℝ) := by ring
        have hm := mul_le_mul_of_nonneg_left h2'
          (by linarith only [hβ1_pos] : (0 : ℝ) ≤ 2 * (1 + β₁))
        have hre1 : 2 * (1 + β₁) * η ^ 2 * ((N : ℝ) * η ^ 2) =
            2 * (1 + β₁) * (η ^ 2 * ((N : ℝ) * η ^ 2)) := by ring
        have hre2 : 2 * (1 + β₁) * (c ^ 4 / (N : ℝ)) = 2 * (1 + β₁) * c ^ 4 / (N : ℝ) := by ring
        linarith only [hm, h1', hre1, hre2]
      have hβ1_Nη2 : β₁ * ((N : ℝ) * η ^ 2) ≤ τ / 3 := by
        have hm := mul_le_mul_of_nonneg_left hNη2 hβ1_pos.le
        linarith only [hm, hβ1_c]
      linarith only [hterm1, hterm2, h2_err, hβ1_Nη2, hτ_pos]
    calc
      1 - τ ≤ Real.exp (-τ) := by linarith only [Real.add_one_le_exp (-τ)]
      _ ≤ Real.exp ((N : ℝ) * η ^ 2 / 2 - η ^ 2 * (1 + β₁) * (N : ℝ) / (1 - η ^ 2) +
            a ^ 2 * (1 - β₁) * (N : ℝ) / 2) := Real.exp_le_exp.mpr hexp_lb
      _ = Real.exp ((N : ℝ) * η ^ 2 / 2) *
            Real.exp (-η ^ 2 * (1 + β₁) * (N : ℝ) / (1 - η ^ 2)) * E₀ := by
          dsimp only [E₀]
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ C_shell * E₀ := by
          dsimp only [C_shell]
          gcongr
  have hfac5 : 1 - ε ≤ (1 - τ) * (1 - β₃) * (1 - β₄) * (1 - β₂) * (1 - β₂) := by
    dsimp only [β₂, β₃, β₄]
    have h2 : 1 - 2 * τ ≤ (1 - τ) ^ 2 := by nlinarith only [sq_nonneg τ]
    have h3 : 1 - 3 * τ ≤ (1 - τ) ^ 3 := by nlinarith only [h2, hτ_pos, hτ_le10]
    have h4 : 1 - 4 * τ ≤ (1 - τ) ^ 4 := by nlinarith only [h3, hτ_pos, hτ_le10]
    have h5 : 1 - 5 * τ ≤ (1 - τ) ^ 5 := by nlinarith only [h4, hτ_pos, hτ_le10]
    have hpow : (1 - τ) * (1 - τ) * (1 - τ) * (1 - τ) * (1 - τ) = (1 - τ) ^ 5 := by ring
    linarith only [h5, hpow, hτ_leε, hτ_pos]
  have h1β2 : 0 ≤ 1 - β₂ := by dsimp only [β₂]; linarith only [hτ_le10]
  have h1β3 : 0 ≤ 1 - β₃ := by dsimp only [β₃]; linarith only [hτ_le10]
  have h1β4 : 0 ≤ 1 - β₄ := by dsimp only [β₄]; linarith only [hτ_le10]
  have hlhs_le :
      ENNReal.ofReal ((1 - ε) * (stdGaussN N).real A * (stdGaussN N).real B) ≤
        ENNReal.ofReal C_shell * (stdGaussN N) A' *
          (ENNReal.ofReal ((1 - β₃) * E₀) * ENNReal.ofReal ((1 - β₄) * (stdGaussN N).real B')) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussN N) A'),
      ← ENNReal.ofReal_mul hC_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg h1β3 (by positivity)),
      ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le ENNReal.toReal_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    change (1 - ε) * (stdGaussN N).real A * (stdGaussN N).real B ≤
      C_shell * (stdGaussN N).real A' * ((1 - β₃) * E₀ * ((1 - β₄) * (stdGaussN N).real B'))
    calc
      (1 - ε) * (stdGaussN N).real A * (stdGaussN N).real B
          ≤ (1 - τ) * (1 - β₃) * (1 - β₄) * (1 - β₂) * (1 - β₂) *
              (stdGaussN N).real A * (stdGaussN N).real B := by gcongr
      _ = (1 - τ) * ((1 - β₂) * (stdGaussN N).real A) *
            ((1 - β₃) * ((1 - β₄) * ((1 - β₂) * (stdGaussN N).real B))) := by ring
      _ ≤ (C_shell * E₀) * (stdGaussN N).real A' *
            ((1 - β₃) * ((1 - β₄) * (stdGaussN N).real B')) := by
            have h1 : (1 - τ) * ((1 - β₂) * (stdGaussN N).real A) ≤
                (C_shell * E₀) * (stdGaussN N).real A' :=
              mul_le_mul hCE₀ hA'_lb (by positivity) (by positivity)
            have h2 : (1 - β₃) * ((1 - β₄) * ((1 - β₂) * (stdGaussN N).real B)) ≤
                (1 - β₃) * ((1 - β₄) * (stdGaussN N).real B') := by gcongr
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C_shell * (stdGaussN N).real A' *
            ((1 - β₃) * E₀ * ((1 - β₄) * (stdGaussN N).real B')) := by ring
  have hfinal_enn :
      ENNReal.ofReal ((1 - ε) * (stdGaussN N).real A * (stdGaussN N).real B) ≤
        ENNReal.ofReal ((1 / 2) * (Real.exp s * (gaussCorrelated N (-η)).real (A ×ˢ B) +
          Real.exp (-s) * (gaussCorrelated N η).real (A ×ˢ B))) := by
    conv_rhs =>
      rw [ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
        Measure.real, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hlhs_le.trans (le_trans (by gcongr) hcosh_comb)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal_enn

end Papers.arxiv_1612_06546
