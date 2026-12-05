/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Jan Heiland, "Exponential
   Stability and Stabilization of Extended Linearizations via Continuous Updates of Riccati
   Based Feedback", arXiv:1607.08441 (v1), https://arxiv.org/abs/1607.08441, DOI:
   https://doi.org/10.1002/rnc.3949. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1607_08441.Defs
public import Papers.arxiv_1607_08441.LocalStability
public import Papers.arxiv_1607_08441.RadialCounterexample
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Radial Counterexample: Dynamic Integral Quotient and Refutation Theorems

This module completes the `C^∞` radial counterexample from `RadialCounterexample` by proving
`radialSol_dynamicQuotient_le` and `exists_counterexample_locConExpDec_and_meanVldConsts_radial`,
refuting literal Theorem 3.3 and literal Lemma 3.4 (Eq. (17)) of `arXiv:1607.08441v1`.
-/

public section

namespace Papers.arxiv_1607_08441

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix.Norms.L2Operator Topology

section DynamicCounterexample

/-- Endpoint dynamic quotient bound `dynamicQuotient radialCounterA (1 / 4) ξ 648 648 ≤`
`504 / 404 ^ 2` for every solution `ξ` of `radialCounterA` on `[0, 648]` starting in the closed
unit ball. -/
theorem radialSol_dynamicQuotient_le
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : IsSDCSolIcc radialCounterA 648 ξ)
    (hx₀ : ξ 0 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    dynamicQuotient radialCounterA (1 / 4) ξ 648 648 ≤ 504 / 404 ^ 2 := by
  obtain ⟨hξ_cont, _⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have h0_norm : ‖ξ 0‖ ≤ 1 := mem_closedBall_zero_iff.1 hx₀
  have h0_sq : sqNorm2 (ξ 0) ≤ 1 := by
    rw [sqNorm2_eq_norm_sq]
    exact (sq_le_one_iff₀ (norm_nonneg _)).2 h0_norm
  rcases le_or_gt (sqNorm2 (ξ 0)) (1 / 125) with hsmall0 | hbig0
  · have hnum0 : (∫ s in (0 : ℝ)..648,
        Real.exp (-(1 / 4) * (648 - s)) *
          ‖radialCounterA (ξ s) - radialCounterA (ξ 648)‖ * ‖ξ s‖) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 648)] at hs
      have hsq_s : sqNorm2 (ξ s) ≤ 1 / 125 := by
        calc sqNorm2 (ξ s) ≤ Real.exp (-(1 / 50) * (s - 0)) * sqNorm2 (ξ 0) :=
              radialSol_sqNorm_upper hξ le_rfl hs.1 hs.2
          _ ≤ 1 * (1 / 125) := mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [hs.1]))
              hsmall0 (sqNorm2_nonneg _) zero_le_one
          _ = 1 / 125 := one_mul _
      have hsq_648 : sqNorm2 (ξ 648) ≤ 1 / 125 := by
        calc sqNorm2 (ξ 648) ≤ Real.exp (-(1 / 50) * (648 - 0)) * sqNorm2 (ξ 0) :=
              radialSol_sqNorm_upper hξ le_rfl (by norm_num) le_rfl
          _ ≤ 1 * (1 / 125) := mul_le_mul (Real.exp_le_one_iff.2 (by norm_num))
              hsmall0 (sqNorm2_nonneg _) zero_le_one
          _ = 1 / 125 := one_mul _
      have hAs : radialCounterA (ξ s) = -(1 / 4 : ℝ) • 1 :=
        radialCounterA_eq_of_sqNorm2_le hsq_s
      have hA648 : radialCounterA (ξ 648) = -(1 / 4 : ℝ) • 1 :=
        radialCounterA_eq_of_sqNorm2_le hsq_648
      simp [hAs, hA648]
    rw [dynamicQuotient_def, hnum0, zero_div]
    norm_num
  · obtain ⟨t_exit, ht_exit_icc, ht_exit_le, ht_exit_ge⟩ := radialSol_exists_exit hξ h0_sq
    have ht_exit_648 : t_exit ∈ Icc (0 : ℝ) 648 :=
      ⟨ht_exit_icc.1, ht_exit_icc.2.trans (by norm_num)⟩
    have hsq_exit : sqNorm2 (ξ t_exit) = Real.exp (-(1 / 50) * t_exit) * sqNorm2 (ξ 0) := by
      rcases ht_exit_ge with rfl | hge
      · simp
      · exact radialSol_sqNorm_eq_of_ge hξ ht_exit_icc.1 ht_exit_648.2 h0_sq hge
    have hnorm_exit : ‖ξ t_exit‖ = Real.exp (-(1 / 100) * t_exit) * ‖ξ 0‖ := by
      have hsq' : ‖ξ t_exit‖ ^ 2 = (Real.exp (-(1 / 100) * t_exit) * ‖ξ 0‖) ^ 2 := by
        rw [← sqNorm2_eq_norm_sq, hsq_exit, sqNorm2_eq_norm_sq, mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq'
    have h0_pos : 0 < ‖ξ 0‖ := by
      have : 0 < ‖ξ 0‖ ^ 2 := by
        rw [← sqNorm2_eq_norm_sq]
        linarith
      nlinarith [norm_nonneg (ξ 0)]
    have hexit_pos : 0 < ‖ξ t_exit‖ := by
      rw [hnorm_exit]
      positivity
    let C : ℝ := Real.exp (-(1 / 4) * (648 - t_exit)) * ‖ξ t_exit‖
    have hC_pos : 0 < C := by
      dsimp only [C]
      positivity
    let t_small : ℝ := t_exit + 1
    have ht_small_icc : t_small ∈ Icc (0 : ℝ) 244 :=
      ⟨by linarith [ht_exit_icc.1], by linarith [ht_exit_icc.2]⟩
    have ht_small_648 : t_small ∈ Icc (0 : ℝ) 648 :=
      ⟨ht_small_icc.1, ht_small_icc.2.trans (by norm_num)⟩
    have hsmall_sq : sqNorm2 (ξ t_small) ≤ 1 / 125 := by
      have hexp_le : Real.exp (-(1 / 50 : ℝ) * (t_small - t_exit)) ≤ 50 / 51 := by
        have h1 : t_small - t_exit = 1 := by dsimp only [t_small]; ring
        rw [h1, mul_one, Real.exp_neg]
        refine inv_le_of_inv_le₀ (by norm_num) ?_
        have hadd := Real.add_one_le_exp (1 / 50 : ℝ)
        linarith
      calc sqNorm2 (ξ t_small)
          ≤ Real.exp (-(1 / 50) * (t_small - t_exit)) * sqNorm2 (ξ t_exit) :=
            radialSol_sqNorm_upper hξ ht_exit_icc.1 (by dsimp only [t_small]; linarith)
              ht_small_648.2
        _ ≤ (50 / 51) * (101 / 12500) :=
            mul_le_mul hexp_le ht_exit_le (sqNorm2_nonneg _) (by norm_num)
        _ ≤ 1 / 125 := by norm_num
    have h648_sq : sqNorm2 (ξ 648) ≤ 1 / 125 := by
      calc sqNorm2 (ξ 648)
          ≤ Real.exp (-(1 / 50) * (648 - t_small)) * sqNorm2 (ξ t_small) :=
            radialSol_sqNorm_upper hξ ht_small_648.1 ht_small_648.2 le_rfl
        _ ≤ 1 * (1 / 125) :=
            mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [ht_small_648.2])) hsmall_sq
              (sqNorm2_nonneg _) zero_le_one
        _ = 1 / 125 := one_mul _
    have hA648 : radialCounterA (ξ 648) = -(1 / 4 : ℝ) • 1 :=
      radialCounterA_eq_of_sqNorm2_le h648_sq
    have hA_cont : ContinuousOn (fun s ↦ radialCounterA (ξ s)) (Icc 0 648) :=
      contDiff_radialCounterA.continuous.comp_continuousOn hξ_cont
    let fNum : ℝ → ℝ := fun s ↦
      Real.exp (-(1 / 4) * (648 - s)) * ‖radialCounterA (ξ s) - radialCounterA (ξ 648)‖ * ‖ξ s‖
    have hfNum_cont : ContinuousOn fNum (Icc 0 648) := by
      have hc1 : ContinuousOn (fun s ↦ Real.exp (-(1 / 4) * (648 - s))) (Icc 0 648) := by fun_prop
      have hc2 : ContinuousOn (fun s ↦ ‖radialCounterA (ξ s) - radialCounterA (ξ 648)‖)
          (Icc 0 648) := (hA_cont.sub continuousOn_const).norm
      exact (hc1.mul hc2).mul hξ_cont.norm
    have hfNum_int : IntervalIntegrable fNum volume 0 648 :=
      hfNum_cont.intervalIntegrable_of_Icc (by norm_num)
    have ht_small_uicc0 : t_small ∈ uIcc (0 : ℝ) 648 := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 648)]
      exact ht_small_648
    have ht_exit_uicc0 : t_exit ∈ uIcc (0 : ℝ) 648 := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 648)]
      exact ht_exit_648
    have hsplit1 : ∫ s in (0 : ℝ)..648, fNum s =
        (∫ s in (0 : ℝ)..t_small, fNum s) + (∫ s in t_small..648, fNum s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hfNum_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_small_uicc0))
        (hfNum_int.mono_set (uIcc_subset_uIcc ht_small_uicc0 right_mem_uIcc))).symm
    have hsplit2 : ∫ s in (0 : ℝ)..t_small, fNum s =
        (∫ s in (0 : ℝ)..t_exit, fNum s) + (∫ s in t_exit..t_small, fNum s) := by
      have ht_small_uicc : t_exit ∈ uIcc (0 : ℝ) t_small := by
        rw [uIcc_of_le ht_small_icc.1]
        exact ⟨ht_exit_icc.1, by dsimp only [t_small]; linarith⟩
      have hfNum_int_small : IntervalIntegrable fNum volume 0 t_small :=
        hfNum_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_small_uicc0)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hfNum_int_small.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_small_uicc))
        (hfNum_int_small.mono_set (uIcc_subset_uIcc ht_small_uicc right_mem_uIcc))).symm
    have hnum_tail : ∫ s in t_small..648, fNum s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le ht_small_648.2] at hs
      have hsq_s : sqNorm2 (ξ s) ≤ 1 / 125 := by
        calc sqNorm2 (ξ s)
            ≤ Real.exp (-(1 / 50) * (s - t_small)) * sqNorm2 (ξ t_small) :=
              radialSol_sqNorm_upper hξ ht_small_648.1 hs.1 hs.2
          _ ≤ 1 * (1 / 125) :=
              mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [hs.1])) hsmall_sq
                (sqNorm2_nonneg _) zero_le_one
          _ = 1 / 125 := one_mul _
      have hAs : radialCounterA (ξ s) = -(1 / 4 : ℝ) • 1 :=
        radialCounterA_eq_of_sqNorm2_le hsq_s
      simp [fNum, hAs, hA648]
    have hnum_part1 : ∫ s in (0 : ℝ)..t_exit, fNum s ≤ (25 / 2) * C := by
      let g₁ : ℝ → ℝ := fun s ↦ (3 * Real.exp (-162) * ‖ξ 0‖) * Real.exp ((6 / 25) * s)
      have hg₁_int : IntervalIntegrable g₁ volume 0 t_exit :=
        ((by fun_prop : Continuous g₁).intervalIntegrable 0 t_exit)
      have hfNum_int1 : IntervalIntegrable fNum volume 0 t_exit :=
        hfNum_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_exit_uicc0)
      have hmono1 : ∫ s in (0 : ℝ)..t_exit, fNum s ≤ ∫ s in (0 : ℝ)..t_exit, g₁ s := by
        refine intervalIntegral.integral_mono_on ht_exit_icc.1 hfNum_int1 hg₁_int fun s hs ↦ ?_
        have hs_648 : s ∈ Icc (0 : ℝ) 648 := ⟨hs.1, hs.2.trans ht_exit_648.2⟩
        have hdiff_le : ‖radialCounterA (ξ s) - radialCounterA (ξ 648)‖ ≤ 3 := by
          rw [hA648]
          exact radialCounterA_sub_neg_quarter_le (ξ s)
        have hnorm_s : ‖ξ s‖ ≤ Real.exp (-(1 / 100) * s) * ‖ξ 0‖ := by
          simpa using radialSol_norm_upper hξ le_rfl hs.1 hs_648.2
        have hexp_id : Real.exp (-(1 / 4) * (648 - s)) * (Real.exp (-(1 / 100) * s) * ‖ξ 0‖) =
            (Real.exp (-162) * ‖ξ 0‖) * Real.exp ((6 / 25) * s) := by
          have : Real.exp (-(1 / 4) * (648 - s)) * Real.exp (-(1 / 100) * s) =
              Real.exp (-162) * Real.exp ((6 / 25) * s) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc Real.exp (-(1 / 4) * (648 - s)) * (Real.exp (-(1 / 100) * s) * ‖ξ 0‖)
              = (Real.exp (-(1 / 4) * (648 - s)) * Real.exp (-(1 / 100) * s)) * ‖ξ 0‖ := by ring
            _ = (Real.exp (-162) * Real.exp ((6 / 25) * s)) * ‖ξ 0‖ := by rw [this]
            _ = (Real.exp (-162) * ‖ξ 0‖) * Real.exp ((6 / 25) * s) := by ring
        calc fNum s
            ≤ Real.exp (-(1 / 4) * (648 - s)) * 3 * (Real.exp (-(1 / 100) * s) * ‖ξ 0‖) := by
              dsimp only [fNum]
              gcongr
          _ = 3 * (Real.exp (-(1 / 4) * (648 - s)) * (Real.exp (-(1 / 100) * s) * ‖ξ 0‖)) := by
              ring
          _ = g₁ s := by
              rw [hexp_id]
              dsimp only [g₁]
              ring
      let G₁ : ℝ → ℝ := fun s ↦ (25 / 2) * Real.exp (-162) * ‖ξ 0‖ * Real.exp ((6 / 25) * s)
      have hG₁ : ∀ s : ℝ, HasDerivAt G₁ (g₁ s) s := by
        intro s
        have hd : HasDerivAt (fun u : ℝ ↦ (6 / 25) * u) (6 / 25) s := by
          simpa using (hasDerivAt_id s).const_mul (6 / 25 : ℝ)
        convert hd.exp.const_mul ((25 / 2) * Real.exp (-162) * ‖ξ 0‖) using 1
        dsimp only [g₁]
        ring
      have heval1 : ∫ s in (0 : ℝ)..t_exit, g₁ s = G₁ t_exit - G₁ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG₁ s) hg₁_int
      have hC_id : Real.exp (-162) * ‖ξ 0‖ * Real.exp ((6 / 25) * t_exit) = C := by
        dsimp only [C]
        rw [hnorm_exit]
        have : Real.exp (-162) * Real.exp ((6 / 25) * t_exit) =
            Real.exp (-(1 / 4) * (648 - t_exit)) * Real.exp (-(1 / 100) * t_exit) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-162) * ‖ξ 0‖ * Real.exp ((6 / 25) * t_exit)
            = (Real.exp (-162) * Real.exp ((6 / 25) * t_exit)) * ‖ξ 0‖ := by ring
          _ = (Real.exp (-(1 / 4) * (648 - t_exit)) * Real.exp (-(1 / 100) * t_exit)) * ‖ξ 0‖ := by
              rw [this]
          _ = Real.exp (-(1 / 4) * (648 - t_exit)) * (Real.exp (-(1 / 100) * t_exit) * ‖ξ 0‖) := by
              ring
      have hG0_nn : 0 ≤ G₁ 0 := by
        dsimp only [G₁]
        positivity
      calc ∫ s in (0 : ℝ)..t_exit, fNum s
          ≤ G₁ t_exit - G₁ 0 := hmono1.trans_eq heval1
        _ ≤ G₁ t_exit := by linarith
        _ = (25 / 2) * (Real.exp (-162) * ‖ξ 0‖ * Real.exp ((6 / 25) * t_exit)) := by
            dsimp only [G₁]
            ring
        _ = (25 / 2) * C := by rw [hC_id]
    have hnum_part2 : ∫ s in t_exit..t_small, fNum s ≤ 6 * C := by
      have hfNum_int2 : IntervalIntegrable fNum volume t_exit t_small := by
        have h1 : t_exit ∈ uIcc (0 : ℝ) 648 := by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 648)]
          exact ht_exit_648
        have h2 : t_small ∈ uIcc (0 : ℝ) 648 := by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 648)]
          exact ht_small_648
        exact hfNum_int.mono_set (uIcc_subset_uIcc h1 h2)
      have hmono2 : ∫ s in t_exit..t_small, fNum s ≤
          ∫ _ in t_exit..t_small, 6 * C := by
        refine intervalIntegral.integral_mono_on (by dsimp only [t_small]; linarith)
          hfNum_int2 intervalIntegrable_const fun s hs ↦ ?_
        have hs_648 : s ∈ Icc (0 : ℝ) 648 :=
          ⟨ht_exit_icc.1.trans hs.1, hs.2.trans ht_small_648.2⟩
        have hdiff_le : ‖radialCounterA (ξ s) - radialCounterA (ξ 648)‖ ≤ 3 := by
          rw [hA648]
          exact radialCounterA_sub_neg_quarter_le (ξ s)
        have hnorm_s : ‖ξ s‖ ≤ ‖ξ t_exit‖ := by
          calc ‖ξ s‖ ≤ Real.exp (-(1 / 100) * (s - t_exit)) * ‖ξ t_exit‖ :=
                radialSol_norm_upper hξ ht_exit_icc.1 hs.1 hs_648.2
            _ ≤ 1 * ‖ξ t_exit‖ :=
                mul_le_mul_of_nonneg_right
                  (Real.exp_le_one_iff.2 (by nlinarith [hs.1])) (norm_nonneg _)
            _ = ‖ξ t_exit‖ := one_mul _
        have hexp_s : Real.exp (-(1 / 4) * (648 - s)) ≤
            2 * Real.exp (-(1 / 4) * (648 - t_exit)) := by
          have hexp_split : Real.exp (-(1 / 4) * (648 - s)) =
              Real.exp ((1 / 4) * (s - t_exit)) * Real.exp (-(1 / 4) * (648 - t_exit)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hexp_le2 : Real.exp ((1 / 4) * (s - t_exit)) ≤ 2 := by
            have h1 : (1 / 4 : ℝ) * (s - t_exit) ≤ 1 / 4 := by
              have : s - t_exit ≤ 1 := by dsimp only [t_small] at hs; linarith [hs.2]
              linarith
            have hexp4 : (Real.exp ((1 / 4 : ℝ) * (s - t_exit))) ^ 4 ≤ 2 ^ 4 := by
              rw [← Real.exp_nat_mul]
              have hle1 : Real.exp ((4 : ℕ) * ((1 / 4 : ℝ) * (s - t_exit))) ≤ Real.exp 1 :=
                Real.exp_le_exp.2 (by linarith)
              linarith [Real.exp_one_lt_d9]
            exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num)
              (by norm_num : 4 ≠ 0)).1 hexp4
          rw [hexp_split]
          exact mul_le_mul_of_nonneg_right hexp_le2 (Real.exp_pos _).le
        calc fNum s
            ≤ (2 * Real.exp (-(1 / 4) * (648 - t_exit))) * 3 * ‖ξ t_exit‖ := by
              dsimp only [fNum]
              gcongr
          _ = 6 * C := by
              dsimp only [C]
              ring
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show t_small - t_exit = 1 by dsimp only [t_small]; ring, one_mul] at hmono2
      exact hmono2
    have hnum_le : ∫ s in (0 : ℝ)..648, fNum s ≤ 252 * C := by
      rw [hsplit1, hsplit2, hnum_tail, add_zero]
      linarith
    let fDen : ℝ → ℝ := fun s ↦
      Real.exp (-(1 / 4) * (648 - s)) * |s - 648| * ‖ξ s‖
    have hfDen_cont : ContinuousOn fDen (Icc 0 648) := by
      have hc1 : ContinuousOn (fun s ↦ Real.exp (-(1 / 4) * (648 - s))) (Icc 0 648) := by fun_prop
      have hc2 : ContinuousOn (fun s : ℝ ↦ |s - 648|) (Icc 0 648) := by fun_prop
      exact (hc1.mul hc2).mul hξ_cont.norm
    have hfDen_int : IntervalIntegrable fDen volume 0 648 :=
      hfDen_cont.intervalIntegrable_of_Icc (by norm_num)
    have h244_uicc : (244 : ℝ) ∈ uIcc (0 : ℝ) 648 := by
      rw [uIcc_of_le (by norm_num)]
      norm_num
    have hden_split : ∫ s in (0 : ℝ)..648, fDen s =
        (∫ s in (0 : ℝ)..244, fDen s) + (∫ s in (244 : ℝ)..648, fDen s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hfDen_int.mono_set (uIcc_subset_uIcc left_mem_uIcc h244_uicc))
        (hfDen_int.mono_set (uIcc_subset_uIcc h244_uicc right_mem_uIcc))).symm
    have hden_head_nn : 0 ≤ ∫ s in (0 : ℝ)..244, fDen s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ by
        dsimp only [fDen]
        positivity
    let g₂ : ℝ → ℝ := fun s ↦ C * (648 - s)
    have hg₂_int : IntervalIntegrable g₂ volume 244 648 :=
      ((by fun_prop : Continuous g₂).intervalIntegrable 244 648)
    have hden_tail : C * (404 ^ 2 / 2) ≤ ∫ s in (244 : ℝ)..648, fDen s := by
      have hmono_den : ∫ s in (244 : ℝ)..648, g₂ s ≤ ∫ s in (244 : ℝ)..648, fDen s := by
        refine intervalIntegral.integral_mono_on (by norm_num) hg₂_int
          (hfDen_int.mono_set (uIcc_subset_uIcc h244_uicc right_mem_uIcc)) fun s hs ↦ ?_
        have hts : t_exit ≤ s := ht_exit_icc.2.trans (by linarith [hs.1])
        have hnorm_low : Real.exp (-(1 / 4) * (s - t_exit)) * ‖ξ t_exit‖ ≤ ‖ξ s‖ :=
          radialSol_norm_lower hξ ht_exit_icc.1 hts hs.2
        have habs_s : |s - 648| = 648 - s := by
          rw [abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
        have hexp_comb : Real.exp (-(1 / 4) * (648 - s)) * Real.exp (-(1 / 4) * (s - t_exit)) =
            Real.exp (-(1 / 4) * (648 - t_exit)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc g₂ s = (Real.exp (-(1 / 4) * (648 - t_exit)) * ‖ξ t_exit‖) * (648 - s) := rfl
          _ = (Real.exp (-(1 / 4) * (648 - s)) * Real.exp (-(1 / 4) * (s - t_exit))) *
                ‖ξ t_exit‖ * (648 - s) := by rw [hexp_comb]
          _ = Real.exp (-(1 / 4) * (648 - s)) * (648 - s) *
                (Real.exp (-(1 / 4) * (s - t_exit)) * ‖ξ t_exit‖) := by ring
          _ ≤ Real.exp (-(1 / 4) * (648 - s)) * |s - 648| * ‖ξ s‖ := by
              rw [habs_s]
              exact mul_le_mul_of_nonneg_left hnorm_low
                (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hs.2))
      let G₂ : ℝ → ℝ := fun s ↦ -C * ((648 - s) ^ 2 / 2)
      have hG₂ : ∀ s : ℝ, HasDerivAt G₂ (g₂ s) s := by
        intro s
        have hd : HasDerivAt (fun u : ℝ ↦ (648 - u) ^ 2 / 2) (-(648 - s)) s := by
          have h1 : HasDerivAt (fun u : ℝ ↦ 648 - u) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub (648 : ℝ)
          convert ((h1.pow 2).div_const 2) using 1
          ring
        convert hd.const_mul (-C) using 1
        dsimp only [g₂]
        ring
      have heval2 : ∫ s in (244 : ℝ)..648, g₂ s = G₂ 648 - G₂ 244 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG₂ s) hg₂_int
      have heval2_eq : G₂ 648 - G₂ 244 = C * (404 ^ 2 / 2) := by
        dsimp only [G₂]
        ring
      linarith
    have hden_ge : C * (404 ^ 2 / 2) ≤ ∫ s in (0 : ℝ)..648, fDen s := by
      linarith
    have hden_pos : 0 < ∫ s in (0 : ℝ)..648, fDen s := by
      have : 0 < C * (404 ^ 2 / 2) := by positivity
      linarith
    rw [dynamicQuotient_def]
    change (∫ s in (0 : ℝ)..648, fNum s) / (∫ s in (0 : ℝ)..648, fDen s) ≤ 504 / 404 ^ 2
    rw [div_le_iff₀ hden_pos]
    calc ∫ s in (0 : ℝ)..648, fNum s
        ≤ 252 * C := hnum_le
      _ = (504 / 404 ^ 2) * (C * (404 ^ 2 / 2)) := by ring
      _ ≤ (504 / 404 ^ 2) * ∫ s in (0 : ℝ)..648, fDen s :=
          mul_le_mul_of_nonneg_left hden_ge (by norm_num)

/-- **Smooth radial counterexample to literal Theorem 3.3 and literal Lemma 3.4 (Eq. (17))**:
with `A = radialCounterA ∈ C^∞`, `X₀ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`,
`K = 3`, `L = 10 ^ 16`, `M_T = 1`, `ω = 1 / 4`, and `T = tstar = 648`:
1. `ContDiff ℝ (⊤ : ℕ∞) A`, `IsCompact X₀`, `Convex ℝ X₀`, `IsClosed X₀`, `0 ∈ X₀`,
   `IsLipInvariantOn A X₀`, `sdcReachSlice A X₀ tstar ⊆ X₀`, and
   `IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T)`.
2. For literal Theorem 3.3 with terminal-slice bound
   `M_tstar := sSup ((fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachSlice A X₀`
   `tstar)`, both `-ω_{tstar} := √(K * L * M_tstar * log 2) - ω < 0` and
   `-ω* := log K / tstar + (√(K * L * M_tstar * log 2) - ω) < 0` hold, yet there exists a global
   solution `ξ` with `ξ 0 ∈ X₀` violating `‖ξ tstar‖ ≤ ‖ξ 0‖ * exp (-ω* * tstar)`.
3. For literal Lemma 3.4 (Eq. (17)) with endpoint dynamic integral-mean bound
   `m_tstar := dynamicBound A X₀ ω tstar`, we have `0 ≤ m_tstar`,
   `√(K * m_tstar * log 2) - ω < 0`, and
   `-ω*_dyn := log K / tstar + (√(K * m_tstar * log 2) - ω) < 0`, yet the same global solution `ξ`
   violates `‖ξ tstar‖ ≤ ‖ξ 0‖ * exp (-ω*_dyn * tstar)`. -/
theorem exists_counterexample_locConExpDec_and_meanVldConsts_radial :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Set (EuclideanSpace ℝ (Fin 2))) (K L M_T ω T tstar : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) A ∧
      0 < T ∧ 0 < tstar ∧ tstar ≤ T ∧
      IsCompact X₀ ∧ Convex ℝ X₀ ∧ IsClosed X₀ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ X₀ ∧
      IsLipInvariantOn A X₀ ∧
      sdcReachSlice A X₀ tstar ⊆ X₀ ∧
      IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T) ∧
      (let M_tstar : ℝ := sSup
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachSlice A X₀ tstar)
       let neg_ωstar : ℝ :=
         Real.log K / tstar + (Real.sqrt (K * L * M_tstar * Real.log 2) - ω)
       Real.sqrt (K * L * M_tstar * Real.log 2) - ω < 0 ∧
       neg_ωstar < 0 ∧
       ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsSDCSolOn A ξ ∧ ξ 0 ∈ X₀ ∧
         ‖ξ 0‖ * Real.exp (neg_ωstar * tstar) < ‖ξ tstar‖) ∧
      (let m_tstar : ℝ := dynamicBound A X₀ ω tstar
       let neg_ωstar_dyn : ℝ :=
         Real.log K / tstar + (Real.sqrt (K * m_tstar * Real.log 2) - ω)
       0 ≤ m_tstar ∧
       Real.sqrt (K * m_tstar * Real.log 2) - ω < 0 ∧
       neg_ωstar_dyn < 0 ∧
       ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsSDCSolOn A ξ ∧ ξ 0 ∈ X₀ ∧
         ‖ξ 0‖ * Real.exp (neg_ωstar_dyn * tstar) < ‖ξ tstar‖) := by
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hinv : IsLipInvariantOn radialCounterA X₀ := by
    refine ⟨⟨10 ^ 16, radialCounterA_lipschitz⟩, isBounded_closedBall,
      fun T₀ hT₀ ξ hξ hx₀ t ht ↦ ?_⟩
    have h0_norm : ‖ξ 0‖ ≤ 1 := mem_closedBall_zero_iff.1 hx₀
    have h0_sq : sqNorm2 (ξ 0) ≤ 1 := by
      rw [sqNorm2_eq_norm_sq]
      exact (sq_le_one_iff₀ (norm_nonneg _)).2 h0_norm
    have hsq_t : sqNorm2 (ξ t) ≤ 1 := by
      calc sqNorm2 (ξ t) ≤ Real.exp (-(1 / 50) * (t - 0)) * sqNorm2 (ξ 0) :=
            radialSol_sqNorm_upper hξ le_rfl ht.1 ht.2
        _ ≤ 1 * 1 :=
            mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [ht.1])) h0_sq
              (sqNorm2_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [mem_closedBall_zero_iff]
    rw [sqNorm2_eq_norm_sq] at hsq_t
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 hsq_t
  have hex_glob : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsSDCSolOn radialCounterA ξ ∧
      ξ 0 = x₀ :=
    fun x₀ hx₀ ↦ (existsUnique_sdcSol_of_isLipInvariantOn hinv hx₀).1
  have hex_648 : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsSDCSolIcc radialCounterA 648 ξ ∧
      ξ 0 = x₀ :=
    fun x₀ hx₀ ↦ let ⟨ξ, hξ, h0⟩ := hex_glob x₀ hx₀; ⟨ξ, hξ.toIcc, h0⟩
  have hslice_sub : sdcReachSlice radialCounterA X₀ 648 ⊆ X₀ := by
    rw [sdcReachSlice_eq_of_forall_exists hex_648]
    rintro y ⟨ξ, hξ, hx₀, rfl⟩
    exact hinv.invariant 648 (by norm_num) ξ hξ hx₀ 648 ⟨by norm_num, le_rfl⟩
  have htube_sub : sdcReachTube radialCounterA X₀ 648 ⊆ X₀ := by
    rw [sdcReachTube_eq_of_forall_exists hex_648]
    rintro y ⟨ξ, hξ, hx₀, t, ht, rfl⟩
    exact hinv.invariant 648 (by norm_num) ξ hξ hx₀ t ht
  have hsklmot : IsInClassSKLMOT radialCounterA 3 (10 ^ 16) 1 (1 / 4)
      (sdcReachTube radialCounterA X₀ 648) := by
    refine ⟨⟨10 ^ 16, radialCounterA_lipschitz⟩, isBounded_closedBall.subset htube_sub,
      ⟨by norm_num, by positivity, by norm_num, fun x _ y _ ↦ ?_, fun x _ s hs ↦ ?_⟩,
      fun x hx ↦ ?_⟩
    · have hlip := radialCounterA_lipschitz.dist_le_mul x y
      rw [dist_eq_norm, dist_eq_norm] at hlip
      simpa using hlip
    · exact radialCounterA_expBound x hs
    · have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (htube_sub hx)
      exact (radialCounterA_field_norm_le x).trans hx_norm
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀_mem : x₀ ∈ X₀ := by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [x₀]
  obtain ⟨ξ₀, hξ₀_sol, hξ₀_zero⟩ := hex_glob x₀ hx₀_mem
  have hξ₀_norm0 : ‖ξ₀ 0‖ = 1 := by
    have hsq1 : ‖ξ₀ 0‖ ^ 2 = 1 := by
      rw [hξ₀_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    nlinarith [norm_nonneg (ξ₀ 0)]
  have hξ₀_sq0 : sqNorm2 (ξ₀ 0) = 1 := by
    rw [sqNorm2_eq_norm_sq, hξ₀_norm0, one_pow]
  have hξ₀_648_low : (1237 / 10 : ℝ) ^ 12 * (1 / 12) * Real.exp (-162) < ‖ξ₀ 648‖ := by
    obtain ⟨t_exit, ht_exit_icc, ht_exit_le, ht_exit_ge⟩ :=
      radialSol_exists_exit hξ₀_sol.toIcc (by linarith)
    have ht_exit_pos : 0 < t_exit := by
      rcases eq_or_lt_of_le ht_exit_icc.1 with h0 | hpos
      · have h1 : sqNorm2 (ξ₀ 0) ≤ 101 / 12500 := h0 ▸ ht_exit_le
        linarith
      · exact hpos
    have hge_exit : ∀ t ∈ Icc (0 : ℝ) t_exit, 101 / 12500 ≤ sqNorm2 (ξ₀ t) := by
      rcases ht_exit_ge with h0 | hge
      · linarith
      · exact hge
    have hsq_exit_ge : 101 / 12500 ≤ sqNorm2 (ξ₀ t_exit) :=
      hge_exit t_exit ⟨ht_exit_icc.1, le_rfl⟩
    have hsq_exit_eq : sqNorm2 (ξ₀ t_exit) = 101 / 12500 := le_antisymm ht_exit_le hsq_exit_ge
    have hsq_formula : sqNorm2 (ξ₀ t_exit) = Real.exp (-(1 / 50) * t_exit) := by
      have h := radialSol_sqNorm_eq_of_ge hξ₀_sol.toIcc ht_exit_icc.1
        (ht_exit_icc.2.trans (by norm_num : (243 : ℝ) ≤ 648)) (by linarith) hge_exit
      simpa [hξ₀_sq0] using h
    have hexp_50 : Real.exp (t_exit / 50) = 12500 / 101 := by
      have h1 : Real.exp (-(1 / 50) * t_exit) = 101 / 12500 := by linarith
      rw [show -(1 / 50 : ℝ) * t_exit = -(t_exit / 50) by ring, Real.exp_neg] at h1
      have h2 := congrArg Inv.inv h1
      simpa using h2
    have hexp_4_gt : (1237 / 10 : ℝ) ^ 12 < Real.exp (t_exit / 4) := by
      have hpow : (1237 / 10 : ℝ) ^ 12 < Real.exp (12 * (t_exit / 50)) := by
        rw [show (12 : ℝ) * (t_exit / 50) = (12 : ℕ) * (t_exit / 50) by norm_num,
          Real.exp_nat_mul, hexp_50]
        refine pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
      have hle : Real.exp (12 * (t_exit / 50)) ≤ Real.exp (t_exit / 4) :=
        Real.exp_le_exp.2 (by linarith [ht_exit_pos])
      linarith
    have hnorm_exit_gt : (1 / 12 : ℝ) < ‖ξ₀ t_exit‖ := by
      have hsq_gt : (1 / 12 : ℝ) ^ 2 < ‖ξ₀ t_exit‖ ^ 2 := by
        rw [← sqNorm2_eq_norm_sq, hsq_exit_eq]
        norm_num
      nlinarith [norm_nonneg (ξ₀ t_exit)]
    have hlow := radialSol_norm_lower hξ₀_sol.toIcc ht_exit_icc.1
      (ht_exit_icc.2.trans (by norm_num : (243 : ℝ) ≤ 648)) le_rfl
    have hexp_split : Real.exp (-(1 / 4) * (648 - t_exit)) =
        Real.exp (t_exit / 4) * Real.exp (-162) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split] at hlow
    have hprod_lt : (1237 / 10 : ℝ) ^ 12 * (1 / 12) < Real.exp (t_exit / 4) * ‖ξ₀ t_exit‖ :=
      mul_lt_mul'' hexp_4_gt hnorm_exit_gt (by positivity) (by positivity)
    calc (1237 / 10 : ℝ) ^ 12 * (1 / 12) * Real.exp (-162)
        < (Real.exp (t_exit / 4) * ‖ξ₀ t_exit‖) * Real.exp (-162) :=
          mul_lt_mul_of_pos_right hprod_lt (Real.exp_pos _)
      _ = Real.exp (t_exit / 4) * Real.exp (-162) * ‖ξ₀ t_exit‖ := by ring
      _ ≤ ‖ξ₀ 648‖ := hlow
  have hviol : ∀ s : ℝ, 0 ≤ s → s < 81 / 1000 →
      let neg_ω : ℝ := Real.log 3 / 648 + (s - 1 / 4)
      s - 1 / 4 < 0 ∧ neg_ω < 0 ∧ ‖ξ₀ 0‖ * Real.exp (neg_ω * 648) < ‖ξ₀ 648‖ := by
    intro s hs_nn hs_lt neg_ω
    have hlog3_lt : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h2 : (2.7182818283 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
      linarith
    have hs_sub : s - 1 / 4 < 0 := by linarith
    have hneg_lt : neg_ω < 0 := by
      dsimp only [neg_ω]
      linarith
    refine ⟨hs_sub, hneg_lt, ?_⟩
    have hexp_eq : Real.exp (neg_ω * 648) = 3 * Real.exp (s * 648) * Real.exp (-162) := by
      have harg : neg_ω * 648 = Real.log 3 + (s * 648 + -162) := by
        dsimp only [neg_ω]
        field_simp
        ring
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      ring
    have hexp_s_lt : Real.exp (s * 648) < (68 / 25 : ℝ) ^ 53 := by
      have hle : Real.exp (s * 648) ≤ Real.exp 53 :=
        Real.exp_le_exp.2 (by linarith)
      have h53 : Real.exp 53 < (68 / 25 : ℝ) ^ 53 := by
        rw [show (53 : ℝ) = (53 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
      linarith
    have hnum_cmp : 3 * (68 / 25 : ℝ) ^ 53 < (1237 / 10 : ℝ) ^ 12 * (1 / 12) := by
      norm_num
    rw [hξ₀_norm0, one_mul, hexp_eq]
    calc 3 * Real.exp (s * 648) * Real.exp (-162)
        < (3 * (68 / 25 : ℝ) ^ 53) * Real.exp (-162) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_s_lt (by norm_num))
            (Real.exp_pos _)
      _ < ((1237 / 10 : ℝ) ^ 12 * (1 / 12)) * Real.exp (-162) :=
          mul_lt_mul_of_pos_right hnum_cmp (Real.exp_pos _)
      _ < ‖ξ₀ 648‖ := hξ₀_648_low
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h1 : (10 : ℝ) * Real.log 2 < 7 := by
      rw [show (10 : ℝ) * Real.log 2 = Real.log (2 ^ 10) by
        rw [Real.log_pow]
        norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
      have h2 : (2.7182818283 : ℝ) ^ 7 < Real.exp 7 := by
        rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
      linarith
    linarith
  refine ⟨radialCounterA, X₀, 3, 10 ^ 16, 1, 1 / 4, 648, 648,
    contDiff_radialCounterA, by norm_num, by norm_num, le_rfl,
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    convex_closedBall 0 1, isClosed_closedBall,
    by simp [X₀], hinv, hslice_sub, hsklmot, ?_, ?_⟩
  · intro M_tstar neg_ωstar
    have hM_nn : 0 ≤ M_tstar := by
      have h0_slice : (0 : EuclideanSpace ℝ (Fin 2)) ∈ sdcReachSlice radialCounterA X₀ 648 := by
        rw [sdcReachSlice_eq_of_forall_exists hex_648]
        refine ⟨fun _ ↦ 0, (isSDCSolIcc_def _ _ _).2 ⟨continuousOn_const, fun t _ ↦ ?_⟩,
          by simp [X₀], rfl⟩
        simpa using (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt
      have hbdd : BddAbove
          ((fun x : EuclideanSpace ℝ (Fin 2) ↦
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA x) x‖) ''
            sdcReachSlice radialCounterA X₀ 648) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (radialCounterA_field_norm_le x).trans (mem_closedBall_zero_iff.1 (hslice_sub hx))
      exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, h0_slice, rfl⟩)
    have hM_le : M_tstar ≤ 10 ^ (-30 : ℤ) := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨y, hy, rfl⟩
      rw [sdcReachSlice_eq_of_forall_exists hex_648] at hy
      obtain ⟨ξ, hξ, hx₀, rfl⟩ := hy
      have h0_sq : sqNorm2 (ξ 0) ≤ 1 := by
        rw [sqNorm2_eq_norm_sq]
        exact (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 hx₀)
      obtain ⟨t_exit, ht_exit_icc, ht_exit_le, _⟩ := radialSol_exists_exit hξ h0_sq
      let t_small : ℝ := t_exit + 1
      have ht_small_648 : t_small ∈ Icc (0 : ℝ) 648 :=
        ⟨by linarith [ht_exit_icc.1], by linarith [ht_exit_icc.2]⟩
      have hsmall_sq : sqNorm2 (ξ t_small) ≤ 1 / 125 := by
        have hexp_le : Real.exp (-(1 / 50 : ℝ) * (t_small - t_exit)) ≤ 50 / 51 := by
          rw [show t_small - t_exit = 1 by dsimp only [t_small]; ring, mul_one, Real.exp_neg]
          refine inv_le_of_inv_le₀ (by norm_num) ?_
          linarith [Real.add_one_le_exp (1 / 50 : ℝ)]
        calc sqNorm2 (ξ t_small)
            ≤ Real.exp (-(1 / 50) * (t_small - t_exit)) * sqNorm2 (ξ t_exit) :=
              radialSol_sqNorm_upper hξ ht_exit_icc.1 (by dsimp only [t_small]; linarith)
                ht_small_648.2
          _ ≤ (50 / 51) * (101 / 12500) :=
              mul_le_mul hexp_le ht_exit_le (sqNorm2_nonneg _) (by norm_num)
          _ ≤ 1 / 125 := by norm_num
      have h648_eq := radialSol_sqNorm_eq_of_le hξ ht_small_648.1 ht_small_648.2 le_rfl hsmall_sq
      have hexp_202 : Real.exp (-(1 / 2) * (648 - t_small)) ≤ 1 / (2 ^ 202 : ℝ) := by
        have hle1 : Real.exp (-(1 / 2) * (648 - t_small)) ≤ Real.exp (-202) :=
          Real.exp_le_exp.2 (by dsimp only [t_small] at *; linarith [ht_exit_icc.2])
        have hle2 : Real.exp (-202 : ℝ) ≤ 1 / (2 ^ 202 : ℝ) := by
          rw [show (-202 : ℝ) = -(202 : ℝ) by norm_num, Real.exp_neg, one_div]
          refine inv_anti₀ (by positivity) ?_
          rw [show (202 : ℝ) = (202 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 202
        linarith
      have hsq_648_le : ‖ξ 648‖ ^ 2 ≤ (10 ^ (-30 : ℤ)) ^ 2 := by
        rw [← sqNorm2_eq_norm_sq, h648_eq]
        calc Real.exp (-(1 / 2) * (648 - t_small)) * sqNorm2 (ξ t_small)
            ≤ (1 / (2 ^ 202 : ℝ)) * (1 / 125) :=
              mul_le_mul hexp_202 hsmall_sq (sqNorm2_nonneg _) (by positivity)
          _ ≤ (10 ^ (-30 : ℤ)) ^ 2 := by norm_num
      have hnorm_648 : ‖ξ 648‖ ≤ 10 ^ (-30 : ℤ) :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_648_le
      exact (radialCounterA_field_norm_le (ξ 648)).trans hnorm_648
    have hsqrt_lt : Real.sqrt (3 * 10 ^ 16 * M_tstar * Real.log 2) < 81 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc 3 * 10 ^ 16 * M_tstar * Real.log 2
          ≤ 3 * 10 ^ 16 * (10 ^ (-30 : ℤ)) * (7 / 10) := by gcongr
        _ < (81 / 1000 : ℝ) ^ 2 := by norm_num
    obtain ⟨h1, h2, h3⟩ := hviol _ (Real.sqrt_nonneg _) hsqrt_lt
    exact ⟨h1, h2, ⟨ξ₀, hξ₀_sol, hξ₀_zero ▸ hx₀_mem, h3⟩⟩
  · intro m_tstar neg_ωstar_dyn
    let S_traj : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
      { ξ | IsSDCSolIcc radialCounterA 648 ξ ∧ ξ 0 ∈ X₀ }
    have hS_traj_ne : S_traj.Nonempty := ⟨fun _ ↦ 0,
      ⟨(isSDCSolIcc_def _ _ _).2 ⟨continuousOn_const, fun t _ ↦ by
        simpa using (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt⟩,
        by simp [X₀]⟩⟩
    have hquot_nn : ∀ ρ : ℝ, ∀ ξ ∈ S_traj, 0 ≤ dynamicQuotient radialCounterA (1 / 4) ξ 648 ρ := by
      intro ρ ξ _
      rw [dynamicQuotient_def]
      refine div_nonneg ?_ ?_
      · exact intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ by positivity
      · exact intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ by positivity
    have hsup_nn : ∀ ρ : ℝ,
        0 ≤ sSup ((fun ξ ↦ dynamicQuotient radialCounterA (1 / 4) ξ 648 ρ) '' S_traj) := by
      intro ρ
      obtain ⟨ξ₁, hξ₁⟩ := hS_traj_ne
      by_cases hbdd : BddAbove
          ((fun ξ ↦ dynamicQuotient radialCounterA (1 / 4) ξ 648 ρ) '' S_traj)
      · exact (hquot_nn ρ ξ₁ hξ₁).trans (le_csSup hbdd ⟨ξ₁, hξ₁, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove hbdd]
    have hm_nn : 0 ≤ m_tstar := by
      dsimp only [m_tstar]
      rw [dynamicBound_def]
      refine Real.sInf_nonneg ?_
      rintro _ ⟨ρ, _, rfl⟩
      exact hsup_nn ρ
    have hm_le : m_tstar ≤ 504 / 404 ^ 2 := by
      have hsup_648_le :
          sSup ((fun ξ ↦ dynamicQuotient radialCounterA (1 / 4) ξ 648 648) '' S_traj) ≤
            504 / 404 ^ 2 := by
        refine Real.sSup_le ?_ (by norm_num)
        rintro _ ⟨ξ, hξ, rfl⟩
        exact radialSol_dynamicQuotient_le hξ.1 hξ.2
      have hbdd_rho : BddBelow
          ((fun ρ : ℝ ↦ sSup ((fun ξ ↦
            dynamicQuotient radialCounterA (1 / 4) ξ 648 ρ) '' S_traj)) '' Ici 0) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨ρ, _, rfl⟩
        exact hsup_nn ρ
      dsimp only [m_tstar]
      rw [dynamicBound_def]
      exact (csInf_le hbdd_rho ⟨648, by norm_num, rfl⟩).trans hsup_648_le
    have hsqrt_lt : Real.sqrt (3 * m_tstar * Real.log 2) < 81 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc 3 * m_tstar * Real.log 2
          ≤ 3 * (504 / 404 ^ 2) * (7 / 10) := by gcongr
        _ < (81 / 1000 : ℝ) ^ 2 := by norm_num
    obtain ⟨h1, h2, h3⟩ := hviol _ (Real.sqrt_nonneg _) hsqrt_lt
    exact ⟨hm_nn, h1, h2, ⟨ξ₀, hξ₀_sol, hξ₀_zero ▸ hx₀_mem, h3⟩⟩

end DynamicCounterexample

end Papers.arxiv_1607_08441
