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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1607_08441.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Global Exponential Stability Estimates for State-Dependent Coefficient Systems

This module formalizes the global integral comparison estimates and exponential stability theorem
for State-Dependent Coefficient (SDC) systems $\dot{\xi}(t) = A(\xi(t))\xi(t)$ in
$\mathcal{S}_{(K, L, M, \omega; X)}$:

- **Duhamel integral estimate (`norm_sdcSol_le_integral_raw_Icc`, `norm_sdcSol_le_integral_Icc`,
  `norm_sdcSol_le_integral`)**: freezing $A_\rho = A(\xi(\rho))$ yields
  $\|\xi(t)\| \le K e^{-\omega t}\|\xi(0)\| + K L M \int_0^t |s - \rho| e^{-\omega(t-s)}
  \|\xi(s)\|\,ds$.
- **Scaled integral inequality (`scaledSDCNorm`, `scaledSDCNorm_le_one_add_integral_Icc`,
  `scaledSDCNorm_le_one_add_integral`)**: with $\alpha = \sqrt{KLM}$,
  $\zeta(t) = e^{\omega t/\alpha} \|\xi(t/\alpha)\| / (K \|\xi(0)\|)$ satisfies
  $\zeta(t) \le 1 + \int_0^t |s - r(t)| \zeta(s)\,ds$.
- **Integral supersolution comparison (`le_supersol_of_le_integral_sol`,
  `le_supersol_of_le_integral_supersol`, `expSqrtLogTwo_supersol`)**: Gronwall comparison for
  supersolutions $v(t) \ge 1 + \int_0^t |s - r(t)| v(s)\,ds$ and verification of the explicit
  Hinrichsen--Ilchmann supersolution $v_2(t) = e^{t\sqrt{\log 2}}$,
  $r_2(t) = \max\{0, t - \sqrt{\log 2}\}$.
- **Exponential growth bound and stability corollary (`norm_sdcSol_le_exp_Icc`,
  `norm_sdcSol_le_exp_of_bound`, `norm_sdcSol_le_exp`,
  `isUniformlyExpStableOn_of_mul_log_two_lt_sq`)**:
  $\|\xi(t)\| \le K e^{(\sqrt{KLM \log 2} - \omega) t} \|\xi(0)\|$ and uniform exponential
  stability on $X$ whenever $K L M \log 2 < \omega^2$.

## Source correspondence

- Compiled source: `arXiv:1607.08441v1` (`chapters/stabexlin.tex`, Section 2):
  - Lemma 2.9 (Eqs. (12)–(13)): `norm_sdcSol_le_integral_Icc`, `norm_sdcSol_le_integral`.
  - Lemma 2.10 (Eqs. (14)–(15)): `scaledSDCNorm`, `scaledSDCNorm_le_one_add_integral_Icc`,
    `scaledSDCNorm_le_one_add_integral`.
  - Lemma 2.11 (Eq. (16)): `le_supersol_of_le_integral_sol`,
    `le_supersol_of_le_integral_supersol`.
  - Theorem 2.7 (Eq. (10)): `norm_sdcSol_le_exp_Icc`, `norm_sdcSol_le_exp_of_bound`,
    `norm_sdcSol_le_exp`.
  - Corollary 2.8 (Eq. (11)): `isUniformlyExpStableOn_of_mul_log_two_lt_sq`.

## Formalization notes

- In Lemma 2.10 (Eqs. (14)–(15)), dividing by `α = √(K * L * M)` implicitly requires `0 < L`
  and `0 < M` (with `0 < K` from Assumption 2.4); `scaledSDCNorm_le_one_add_integral_Icc`,
  `scaledSDCNorm_le_one_add_integral`, and `le_supersol_of_le_integral_sol` carry explicit
  `0 < L` and `0 < M` guards, while Theorem 2.7 (`norm_sdcSol_le_exp_Icc`) handles the
  degenerate `K * L * M = 0` case directly from Lemma 2.9 without rescaling.
- In Lemma 2.11 (Eq. (16)), the integrand prints `ζ(s)` instead of the supersolution `v(s)`;
  both the literal inequality (`le_supersol_of_le_integral_sol`) and the non-circular
  supersolution comparison (`le_supersol_of_le_integral_supersol`) used in the proof of
  Theorem 2.7 are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_1607_08441

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix.Norms.L2Operator Topology

section GlobalEstimates

variable {n : ℕ}

private lemma toEuclideanCLM_exp_smul (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M)) =
      NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let z : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • M)) v
  let eval : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap :=
        { toFun := fun X ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) X v
          map_add' := fun X Y ↦ by simp
          map_smul' := fun c X ↦ by simp }
      cont := by
        have hcont : Continuous
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :
              Matrix (Fin n) (Fin n) ℝ →
                EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
          Matrix.continuous_toEuclideanCLM
        exact hcont.clm_apply continuous_const }
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (B (z s)) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M))
        (M * NormedSpace.exp (s • M)) s :=
      hasDerivAt_exp_smul_const' M s
    have hcomp := eval.hasFDerivAt.comp_hasDerivAt s hexp
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (M * NormedSpace.exp (s • M)) v =
        B (z s) := by
      rw [map_mul]
      rfl
    have hcomp' : HasDerivAt z
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (M * NormedSpace.exp (s • M)) v) s := hcomp
    rwa [hmul] at hcomp'
  have hz_cont : ContinuousOn z (Ici 0) :=
    (continuous_iff_continuousAt.2 fun s ↦ (hz_deriv s).continuousAt).continuousOn
  rcases le_total 0 t with ht | ht
  · have hpos := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_cont
      (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) ht
    simpa [z, B] using hpos
  · let zneg : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ z (-s)
    have hzneg_deriv : ∀ s : ℝ, HasDerivAt zneg ((-B) (zneg s)) s := by
      intro s
      have h1 := (hz_deriv (-s)).scomp s (hasDerivAt_neg s)
      convert h1 using 1 <;> [rfl; simp [zneg]]
    have hzneg_cont : ContinuousOn zneg (Ici 0) :=
      (continuous_iff_continuousAt.2 fun s ↦ (hzneg_deriv s).continuousAt).continuousOn
    have hneg := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hzneg_cont
      (fun s _ ↦ (hzneg_deriv s).hasDerivWithinAt) (neg_nonneg.2 ht)
    simpa [zneg, z, B, smul_neg, neg_smul] using hneg

private lemma l2_opNorm_exp_smul_clm (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
    ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M)‖ =
      ‖NormedSpace.exp (t • M)‖ := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  rw [← toEuclideanCLM_exp_smul M t, Matrix.l2_opNorm_toEuclideanCLM]

private lemma continuousOn_sdcComp {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {L T : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : ContinuousOn ξ (Icc 0 T))
    (hmem : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X) :
    ContinuousOn (fun s ↦ A (ξ s)) (Icc 0 T) := by
  refine ContinuousOn.comp ?_ hξ hmem
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    rw [dist_eq_norm]
    have h0 := hLip y hy x hx
    rw [zero_mul] at h0
    exact h0.trans_lt hε
  · refine ⟨ε / L, div_pos hε hL_pos, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    exact (hLip y hy x hx).trans_lt ((lt_div_iff₀' hL_pos).1 hxy)

private lemma intervalIntegrable_sdcDiffKernel
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {L ω T : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : ContinuousOn ξ (Icc 0 T))
    (hmem : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X) {t ρ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable
      (fun s ↦ ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖) volume 0 t := by
  have hA_cont := continuousOn_sdcComp hL hLip hξ hmem
  have h1 : ContinuousOn (fun s ↦ ‖A (ξ s) - A (ξ ρ)‖) (Icc 0 t) :=
    ((hA_cont.mono (Icc_subset_Icc le_rfl ht.2)).sub continuousOn_const).norm
  have h2 : ContinuousOn (fun s ↦ Real.exp (-ω * (t - s))) (Icc 0 t) := by fun_prop
  have hker : ContinuousOn
      (fun s ↦ ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖) (Icc 0 t) :=
    (h1.mul h2).mul (hξ.mono (Icc_subset_Icc le_rfl ht.2)).norm
  exact hker.intervalIntegrable_of_Icc ht.1

/-- Raw Duhamel variation-of-constants norm estimate on `[0, T]`: for any `t, ρ ∈ [0, T]`,
`‖ξ t‖ ≤ K * exp (-ω * t) * ‖ξ 0‖ +
K * ∫ s in 0..t, ‖A (ξ s) - A (ξ ρ)‖ * exp (-ω * (t - s)) * ‖ξ s‖`. -/
theorem norm_sdcSol_le_integral_raw_Icc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L ω T : ℝ}
    (hA : IsUnifLipStableOn A X K L ω)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A T ξ)
    (hmem : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X)
    {t ρ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hρ : ρ ∈ Icc (0 : ℝ) T) :
    ‖ξ t‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ +
      K * ∫ s in (0 : ℝ)..t, ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖ := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  obtain ⟨hξ_cont, hξ_deriv⟩ := (isSDCSolIcc_def A T ξ).1 hξ
  let Aρ : Matrix (Fin n) (Fin n) ℝ := A (ξ ρ)
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Aρ
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ NormedSpace.exp ((t - s) • B) (ξ s)
  let rhs : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ NormedSpace.exp ((t - s) • B) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ s) - Aρ) (ξ s))
  have hAρ_sko : IsInClassSKO Aρ K ω :=
    (isInClassSKO_def Aρ K ω).2 fun τ hτ ↦ hA.expBound (ξ ρ) (hmem ρ hρ) τ hτ
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (rhs s) (Icc 0 T) s := by
    intro s hs
    have hts : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hcomm : Commute (NormedSpace.exp ((t - s) • B)) B :=
      Commute.exp_left ((Commute.refl B).smul_left (t - s))
    have hexp0 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
        (NormedSpace.exp ((t - s) • B) * B) (t - s) := by
      convert hasDerivAt_exp_smul_const' B (t - s) using 1
      exact hcomm.eq
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • B))
        (-(NormedSpace.exp ((t - s) • B) * B)) s := by
      simpa only [Function.comp_def, neg_one_smul] using hexp0.scomp s hts
    have hprod := hexp.hasDerivWithinAt.clm_apply (hξ_deriv s hs)
    have heq : (-(NormedSpace.exp ((t - s) • B) * B)) (ξ s) +
        NormedSpace.exp ((t - s) • B) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ s)) (ξ s)) =
        rhs s := by
      change -(NormedSpace.exp ((t - s) • B) (B (ξ s))) +
          NormedSpace.exp ((t - s) • B) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ s)) (ξ s)) =
        rhs s
      rw [← map_neg, ← map_add]
      congr 1
      ext i
      simp [B, Aρ]
      ring
    simpa only [g, heq] using hprod
  have hA_cont := continuousOn_sdcComp hA.L_nonneg hA.lipOn hξ_cont hmem
  have hexp_c : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • B) :=
    (differentiable_exp_smul_const ℝ B).continuous.comp (continuous_const.sub continuous_id)
  have hg_cont : ContinuousOn g (Icc 0 T) := hexp_c.continuousOn.clm_apply hξ_cont
  have hrhs_cont : ContinuousOn rhs (Icc 0 T) := by
    have hdiff_c : ContinuousOn (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ s) - Aρ))
        (Icc 0 T) :=
      Matrix.continuous_toEuclideanCLM.comp_continuousOn (hA_cont.sub continuousOn_const)
    exact hexp_c.continuousOn.clm_apply (hdiff_c.clm_apply hξ_cont)
  have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hrhs_int : IntervalIntegrable rhs volume 0 t :=
    (hrhs_cont.mono hsub_icc).intervalIntegrable_of_Icc ht.1
  have hrep : ξ t = NormedSpace.exp (t • B) (ξ 0) + ∫ s in (0 : ℝ)..t, rhs s := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [rhs]
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hg_cont.mono hsub_icc)
        (fun s hs ↦ (hg_deriv s (hsub_icc (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        hrhs_int
      have hgt : g t = ξ t := by simp [g]
      have hg0 : g 0 = NormedSpace.exp (t • B) (ξ 0) := by simp [g]
      rw [← hgt, ← hg0]
      exact eq_add_of_sub_eq' hftc.symm
  have hnorm0 : ‖NormedSpace.exp (t • B) (ξ 0)‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ := by
    calc ‖NormedSpace.exp (t • B) (ξ 0)‖
        ≤ ‖NormedSpace.exp (t • B)‖ * ‖ξ 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖NormedSpace.exp (t • Aρ)‖ * ‖ξ 0‖ := by rw [l2_opNorm_exp_smul_clm]
      _ ≤ (K * Real.exp (-ω * t)) * ‖ξ 0‖ := by
        gcongr
        exact hAρ_sko.exp_norm_le_of_nonneg ht.1
  have hint_norm : ‖∫ s in (0 : ℝ)..t, rhs s‖ ≤
      K * ∫ s in (0 : ℝ)..t, ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖ := by
    have hpt : ∀ s ∈ Ioc (0 : ℝ) t,
        ‖rhs s‖ ≤ K * (‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖) := by
      intro s hs
      have hts_nn : 0 ≤ t - s := sub_nonneg.2 hs.2
      calc ‖rhs s‖
          ≤ ‖NormedSpace.exp ((t - s) • B)‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ s) - Aρ) (ξ s)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖NormedSpace.exp ((t - s) • Aρ)‖ *
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ s) - Aρ)‖ * ‖ξ s‖) := by
            rw [l2_opNorm_exp_smul_clm]
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖NormedSpace.exp ((t - s) • Aρ)‖ * (‖A (ξ s) - A (ξ ρ)‖ * ‖ξ s‖) := by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ (K * Real.exp (-ω * (t - s))) * (‖A (ξ s) - A (ξ ρ)‖ * ‖ξ s‖) := by
            gcongr
            exact hAρ_sko.exp_norm_le_of_nonneg hts_nn
        _ = K * (‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖) := by ring
    have hker_int := intervalIntegrable_sdcDiffKernel (ω := ω) (ρ := ρ)
      hA.L_nonneg hA.lipOn hξ_cont hmem ht
    have hbound_int := intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall hpt) (hker_int.const_mul K)
    rwa [intervalIntegral.integral_const_mul] at hbound_int
  calc ‖ξ t‖ = ‖NormedSpace.exp (t • B) (ξ 0) + ∫ s in (0 : ℝ)..t, rhs s‖ := by rw [hrep]
    _ ≤ ‖NormedSpace.exp (t • B) (ξ 0)‖ + ‖∫ s in (0 : ℝ)..t, rhs s‖ := norm_add_le _ _
    _ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ +
          K * ∫ s in (0 : ℝ)..t, ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖ :=
        add_le_add hnorm0 hint_norm

/-- Finite-horizon Duhamel integral estimate on `[0, T]` (Lemma 2.9, Eqs. (12)–(13)):
for `t, ρ ∈ [0, T]`,
`‖ξ t‖ ≤ K * exp (-ω * t) * ‖ξ 0‖ + K * L * M * ∫ s in 0..t, |s - ρ| * exp (-ω * (t - s)) * ‖ξ s‖`.
-/
theorem norm_sdcSol_le_integral_Icc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L M ω T : ℝ}
    (hA : IsUnifLipStableOn A X K L ω)
    (hbound : ∀ x ∈ X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A T ξ)
    (hmem : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X)
    {t ρ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hρ : ρ ∈ Icc (0 : ℝ) T) :
    ‖ξ t‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ +
      K * L * M * ∫ s in (0 : ℝ)..t, |s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖ := by
  have hξ_cont : ContinuousOn ξ (Icc 0 T) := ((isSDCSolIcc_def A T ξ).1 hξ).1
  have hraw := norm_sdcSol_le_integral_raw_Icc hA hξ hmem ht hρ
  have hlip_ξ := lipschitzOnWith_sdcSol_Icc hξ hmem hbound
  have hpt : ∀ s ∈ Icc (0 : ℝ) t,
      ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖ ≤
        L * M * (|s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 : ‖A (ξ s) - A (ξ ρ)‖ ≤ L * ‖ξ s - ξ ρ‖ :=
      hA.lipOn (ξ s) (hmem s hsT) (ξ ρ) (hmem ρ hρ)
    have h2 : ‖ξ s - ξ ρ‖ ≤ M * |s - ρ| := by
      simpa [norm_sub_rev, abs_sub_comm] using hlip_ξ s hsT ρ hρ
    have h3 : ‖A (ξ s) - A (ξ ρ)‖ ≤ L * (M * |s - ρ|) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hA.L_nonneg)
    calc ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖
        ≤ (L * (M * |s - ρ|)) * Real.exp (-ω * (t - s)) * ‖ξ s‖ := by
          gcongr
      _ = L * M * (|s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖) := by ring
  have hker_cont : ContinuousOn (fun s ↦ |s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖) (Icc 0 t) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ |s - ρ|) (Icc 0 t) := by fun_prop
    have h2 : ContinuousOn (fun s : ℝ ↦ Real.exp (-ω * (t - s))) (Icc 0 t) := by fun_prop
    exact (h1.mul h2).mul (hξ_cont.mono (Icc_subset_Icc le_rfl ht.2)).norm
  have hdiff_int := intervalIntegrable_sdcDiffKernel (ω := ω) (ρ := ρ)
    hA.L_nonneg hA.lipOn hξ_cont hmem ht
  have hint_le :
      (∫ s in (0 : ℝ)..t, ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖) ≤
        L * M * ∫ s in (0 : ℝ)..t, |s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1 hdiff_int
      ((hker_cont.const_mul (L * M)).intervalIntegrable_of_Icc ht.1) hpt
  have hK_nonneg : 0 ≤ K := le_of_lt hA.K_pos
  calc ‖ξ t‖
      ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ +
          K * ∫ s in (0 : ℝ)..t, ‖A (ξ s) - A (ξ ρ)‖ * Real.exp (-ω * (t - s)) * ‖ξ s‖ := hraw
    _ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ +
          K * (L * M * ∫ s in (0 : ℝ)..t, |s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖) := by
        gcongr
    _ = K * Real.exp (-ω * t) * ‖ξ 0‖ +
          K * L * M * ∫ s in (0 : ℝ)..t, |s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖ := by ring

/-- Global Duhamel integral estimate on `[0, ∞)` (Lemma 2.9, Eqs. (12)–(13)):
for any `A ∈ IsInClassSKLMOX A K L M ω X`, solution `ξ` with `ξ 0 ∈ X`, and `t, ρ ≥ 0`,
`‖ξ t‖ ≤ K * exp (-ω * t) * ‖ξ 0‖ + K * L * M * ∫ s in 0..t, |s - ρ| * exp (-ω * (t - s)) * ‖ξ s‖`.
-/
theorem norm_sdcSol_le_integral
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L M ω : ℝ}
    (hA : IsInClassSKLMOX A K L M ω X)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ) (hx₀ : ξ 0 ∈ X)
    {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ) :
    ‖ξ t‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ +
      K * L * M * ∫ s in (0 : ℝ)..t, |s - ρ| * Real.exp (-ω * (t - s)) * ‖ξ s‖ := by
  let T : ℝ := max (max t ρ) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  exact norm_sdcSol_le_integral_Icc hA.unifStab hA.fieldBound hξ.toIcc
    (fun s hs ↦ hA.lipInv.invariant T hT_pos ξ hξ.toIcc hx₀ s hs)
    ⟨ht, le_trans (le_max_left t ρ) (le_max_left _ 1)⟩
    ⟨hρ, le_trans (le_max_right t ρ) (le_max_left _ 1)⟩

/-- Time- and norm-rescaled trajectory norm `ζ(t)` from Lemma 2.10 (Eq. (14)):
with `α = √(K * L * M)`,
`scaledSDCNorm K L M ω ξ t = exp (ω * t / α) * ‖ξ (t / α)‖ / (K * ‖ξ 0‖)`. -/
noncomputable def scaledSDCNorm (K L M ω : ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  let α : ℝ := Real.sqrt (K * L * M)
  Real.exp (ω * t / α) * ‖ξ (t / α)‖ / (K * ‖ξ 0‖)

/-- Unfolding lemma for `scaledSDCNorm`. -/
theorem scaledSDCNorm_def (K L M ω : ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    scaledSDCNorm K L M ω ξ t =
      Real.exp (ω * t / Real.sqrt (K * L * M)) *
        ‖ξ (t / Real.sqrt (K * L * M))‖ / (K * ‖ξ 0‖) :=
  rfl

theorem scaledSDCNorm_nonneg {K L M ω : ℝ} (hK : 0 ≤ K)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 ≤ scaledSDCNorm K L M ω ξ t := by
  rw [scaledSDCNorm_def]
  positivity

private lemma continuousOn_scaledSDCNorm
    {K L M ω T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ContinuousOn ξ (Icc 0 T)) (hα_pos : 0 < Real.sqrt (K * L * M)) :
    ContinuousOn (scaledSDCNorm K L M ω ξ) (Icc 0 (Real.sqrt (K * L * M) * T)) := by
  let α : ℝ := Real.sqrt (K * L * M)
  have hα_pos' : 0 < α := hα_pos
  have hsub : ContinuousOn (fun s : ℝ ↦ ξ (s / α)) (Icc 0 (α * T)) := by
    refine hξ.comp (by fun_prop) fun s hs ↦ ?_
    exact ⟨div_nonneg hs.1 hα_pos'.le,
      (div_le_iff₀ hα_pos').2 (mul_comm α T ▸ hs.2)⟩
  have hnum : ContinuousOn (fun s : ℝ ↦ Real.exp (ω * s / α) * ‖ξ (s / α)‖) (Icc 0 (α * T)) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (ω * s / α)).continuousOn.mul hsub.norm
  exact hnum.div_const (K * ‖ξ 0‖)

/-- Finite-horizon scaled integral inequality (Lemma 2.10, Eqs. (14)–(15)):
for `0 < L`, `0 < M` (so `α = √(K * L * M) > 0`), `0 ≤ t ≤ α * T`, and `0 ≤ r t ≤ α * T`,
`scaledSDCNorm K L M ω ξ t ≤ 1 + ∫ s in 0..t, |s - r t| * scaledSDCNorm K L M ω ξ s`. -/
theorem scaledSDCNorm_le_one_add_integral_Icc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L M ω T : ℝ}
    (hA : IsUnifLipStableOn A X K L ω) (hL : 0 < L) (hM : 0 < M)
    (hbound : ∀ x ∈ X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A T ξ)
    (hmem : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X) (hx₀ : ξ 0 ≠ 0)
    (r : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ Real.sqrt (K * L * M) * T)
    (hr : 0 ≤ r t) (hrT : r t ≤ Real.sqrt (K * L * M) * T) :
    scaledSDCNorm K L M ω ξ t ≤
      1 + ∫ s in (0 : ℝ)..t, |s - r t| * scaledSDCNorm K L M ω ξ s := by
  let α : ℝ := Real.sqrt (K * L * M)
  have hK_pos : 0 < K := hA.K_pos
  have hx0_pos : 0 < ‖ξ 0‖ := norm_pos_iff.2 hx₀
  have hklm_pos : 0 < K * L * M := mul_pos (mul_pos hK_pos hL) hM
  have hα_pos : 0 < α := Real.sqrt_pos.2 hklm_pos
  have hα_sq : α ^ 2 = K * L * M := Real.sq_sqrt hklm_pos.le
  have ht_icc : t / α ∈ Icc (0 : ℝ) T :=
    ⟨div_nonneg ht (le_of_lt hα_pos), (div_le_iff₀ hα_pos).2 (by simpa [α, mul_comm] using htT)⟩
  have hr_icc : r t / α ∈ Icc (0 : ℝ) T :=
    ⟨div_nonneg hr (le_of_lt hα_pos), (div_le_iff₀ hα_pos).2 (by simpa [α, mul_comm] using hrT)⟩
  have hsol := norm_sdcSol_le_integral_Icc hA hbound hξ hmem ht_icc hr_icc
  have hexp_pos : 0 < Real.exp (ω * t / α) := Real.exp_pos _
  have hdenom_pos : 0 < K * ‖ξ 0‖ := mul_pos hK_pos hx0_pos
  have hscaled : scaledSDCNorm K L M ω ξ t ≤
      Real.exp (ω * t / α) *
        (K * Real.exp (-ω * (t / α)) * ‖ξ 0‖ +
          K * L * M * ∫ u in (0 : ℝ)..(t / α),
            |u - r t / α| * Real.exp (-ω * (t / α - u)) * ‖ξ u‖) /
        (K * ‖ξ 0‖) := by
    rw [scaledSDCNorm_def]
    dsimp only [α]
    gcongr
  have hfirst : Real.exp (ω * t / α) * (K * Real.exp (-ω * (t / α)) * ‖ξ 0‖) /
      (K * ‖ξ 0‖) = 1 := by
    have hexp1 : Real.exp (ω * t / α) * Real.exp (-ω * (t / α)) = 1 := by
      rw [← Real.exp_add]
      have : ω * t / α + -ω * (t / α) = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (ω * t / α) * (K * Real.exp (-ω * (t / α)) * ‖ξ 0‖) / (K * ‖ξ 0‖)
        = (Real.exp (ω * t / α) * Real.exp (-ω * (t / α))) *
            ((K * ‖ξ 0‖) / (K * ‖ξ 0‖)) := by ring
      _ = 1 := by rw [hexp1, div_self hdenom_pos.ne', mul_one]
  let g : ℝ → ℝ := fun u ↦ |u - r t / α| * Real.exp (-ω * (t / α - u)) * ‖ξ u‖
  have hcomp : ∫ u in (0 : ℝ)..(t / α), g u =
      α⁻¹ * ∫ s in (0 : ℝ)..t, g (s / α) := by
    rw [intervalIntegral.integral_comp_div g hα_pos.ne' (a := (0 : ℝ)) (b := t), zero_div,
      smul_eq_mul, inv_mul_cancel_left₀ hα_pos.ne']
  have hsecond : Real.exp (ω * t / α) *
      (K * L * M * ∫ u in (0 : ℝ)..(t / α), g u) / (K * ‖ξ 0‖) =
      ∫ s in (0 : ℝ)..t, |s - r t| * scaledSDCNorm K L M ω ξ s := by
    rw [hcomp]
    have hfactor : Real.exp (ω * t / α) *
        (K * L * M * (α⁻¹ * ∫ s in (0 : ℝ)..t, g (s / α))) / (K * ‖ξ 0‖) =
        ∫ s in (0 : ℝ)..t,
          (Real.exp (ω * t / α) * (K * L * M) * α⁻¹ / (K * ‖ξ 0‖)) * g (s / α) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hfactor]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g]
    rw [scaledSDCNorm_def]
    dsimp only [α]
    have habs : |s / α - r t / α| = |s - r t| / α := by
      rw [← sub_div, abs_div, abs_of_pos hα_pos]
    have hexp2 : Real.exp (ω * t / α) * Real.exp (-ω * (t / α - s / α)) =
        Real.exp (ω * s / α) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [habs]
    calc (Real.exp (ω * t / α) * (K * L * M) * α⁻¹ / (K * ‖ξ 0‖)) *
          (|s - r t| / α * Real.exp (-ω * (t / α - s / α)) * ‖ξ (s / α)‖)
        = (Real.exp (ω * t / α) * Real.exp (-ω * (t / α - s / α))) *
            ((K * L * M) / (α * α)) *
            (|s - r t| * ‖ξ (s / α)‖ / (K * ‖ξ 0‖)) := by ring
      _ = Real.exp (ω * s / α) * 1 * (|s - r t| * ‖ξ (s / α)‖ / (K * ‖ξ 0‖)) := by
          rw [hexp2, ← sq, hα_sq, div_self hklm_pos.ne']
      _ = |s - r t| * (Real.exp (ω * s / α) * ‖ξ (s / α)‖ / (K * ‖ξ 0‖)) := by ring
  calc scaledSDCNorm K L M ω ξ t
      ≤ Real.exp (ω * t / α) *
          (K * Real.exp (-ω * (t / α)) * ‖ξ 0‖ +
            K * L * M * ∫ u in (0 : ℝ)..(t / α), g u) / (K * ‖ξ 0‖) := hscaled
    _ = Real.exp (ω * t / α) * (K * Real.exp (-ω * (t / α)) * ‖ξ 0‖) / (K * ‖ξ 0‖) +
          Real.exp (ω * t / α) *
            (K * L * M * ∫ u in (0 : ℝ)..(t / α), g u) / (K * ‖ξ 0‖) := by ring
    _ = 1 + ∫ s in (0 : ℝ)..t, |s - r t| * scaledSDCNorm K L M ω ξ s := by
        rw [hfirst, hsecond]

/-- Global scaled integral inequality (Lemma 2.10, Eqs. (14)–(15)):
for `A ∈ IsInClassSKLMOX A K L M ω X` with `0 < L` and `0 < M` (so `α = √(K * L * M) > 0`),
any global solution `ξ` with `0 ≠ ξ 0 ∈ X`, and any `r : ℝ → ℝ` nonnegative on `[0, ∞)`,
`scaledSDCNorm K L M ω ξ t ≤ 1 + ∫ s in 0..t, |s - r t| * scaledSDCNorm K L M ω ξ s`
for all `t ≥ 0`. -/
theorem scaledSDCNorm_le_one_add_integral
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L M ω : ℝ}
    (hA : IsInClassSKLMOX A K L M ω X) (hL : 0 < L) (hM : 0 < M)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ)
    (hx₀X : ξ 0 ∈ X) (hx₀ : ξ 0 ≠ 0)
    (r : ℝ → ℝ) (hr : ∀ t ≥ (0 : ℝ), 0 ≤ r t)
    {t : ℝ} (ht : 0 ≤ t) :
    scaledSDCNorm K L M ω ξ t ≤
      1 + ∫ s in (0 : ℝ)..t, |s - r t| * scaledSDCNorm K L M ω ξ s := by
  let α : ℝ := Real.sqrt (K * L * M)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (mul_pos (mul_pos hA.unifStab.K_pos hL) hM)
  let T : ℝ := max (max (t / α) (r t / α)) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have htT : t ≤ Real.sqrt (K * L * M) * T := by
    have h1 : t / α ≤ T := le_trans (le_max_left _ _) (le_max_left _ 1)
    simpa [α, mul_comm] using (div_le_iff₀ hα_pos).1 h1
  have hrT : r t ≤ Real.sqrt (K * L * M) * T := by
    have h1 : r t / α ≤ T := le_trans (le_max_right _ _) (le_max_left _ 1)
    simpa [α, mul_comm] using (div_le_iff₀ hα_pos).1 h1
  exact scaledSDCNorm_le_one_add_integral_Icc hA.unifStab hL hM hA.fieldBound hξ.toIcc
    (fun s hs ↦ hA.lipInv.invariant T hT_pos ξ hξ.toIcc hx₀X s hs) hx₀ r
    ht htT (hr t ht) hrT

/-- Literal integral comparison statement (Lemma 2.11, Eq. (16)):
for `0 < L` and `0 < M`, if `v(t) ≥ 1 + ∫ s in 0..t, |s - r t| * scaledSDCNorm K L M ω ξ s`, then
`scaledSDCNorm K L M ω ξ t ≤ v(t)`. -/
theorem le_supersol_of_le_integral_sol
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L M ω : ℝ}
    (hA : IsInClassSKLMOX A K L M ω X) (hL : 0 < L) (hM : 0 < M)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ)
    (hx₀X : ξ 0 ∈ X) (hx₀ : ξ 0 ≠ 0)
    (r v : ℝ → ℝ) (hr : ∀ t ≥ (0 : ℝ), 0 ≤ r t)
    {t : ℝ} (ht : 0 ≤ t)
    (hv : 1 + ∫ s in (0 : ℝ)..t, |s - r t| * scaledSDCNorm K L M ω ξ s ≤ v t) :
    scaledSDCNorm K L M ω ξ t ≤ v t :=
  (scaledSDCNorm_le_one_add_integral hA hL hM hξ hx₀X hx₀ r hr ht).trans hv

private lemma eq_zero_of_le_mul_integral
    {T B C : ℝ} (hC : 0 ≤ C)
    {w : ℝ → ℝ} (hw_int : IntervalIntegrable w volume 0 T)
    (hw_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t)
    (hw_bdd : ∀ t ∈ Icc (0 : ℝ) T, w t ≤ B)
    (hw_gron : ∀ t ∈ Icc (0 : ℝ) T, w t ≤ C * ∫ s in (0 : ℝ)..t, w s) :
    ∀ t ∈ Icc (0 : ℝ) T, w t = 0 := by
  have hiter : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      w t ≤ B * ((C * t) ^ k / ((Nat.factorial k : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa using hw_bdd t ht
    | succ k ih =>
      intro t ht
      have htT : t ∈ uIcc (0 : ℝ) T := (uIcc_of_le (ht.1.trans ht.2)).symm ▸ ht
      have hint_w : IntervalIntegrable w volume 0 t :=
        hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc htT)
      have hint_pow : IntervalIntegrable
          (fun s : ℝ ↦ (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k) volume 0 t :=
        ((by fun_prop : Continuous fun s : ℝ ↦
          (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k).intervalIntegrable 0 t)
      have hmono : (∫ s in (0 : ℝ)..t, w s) ≤
          ∫ s in (0 : ℝ)..t, (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k := by
        refine intervalIntegral.integral_mono_on ht.1 hint_w hint_pow fun s hs ↦ ?_
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        calc w s ≤ B * ((C * s) ^ k / ((Nat.factorial k : ℕ) : ℝ)) := ih s hsT
          _ = (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k := by ring
      have hpow_deriv : ∀ s : ℝ,
          HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (s ^ k) s := by
        intro s
        convert (hasDerivAt_pow (k + 1) s).div_const ((k + 1 : ℕ) : ℝ) using 1
        push_cast
        field_simp
      have heval : ∫ s in (0 : ℝ)..t, (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k =
          (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hpow_deriv s)
            ((by fun_prop : Continuous fun s : ℝ ↦ s ^ k).intervalIntegrable 0 t)]
        simp [zero_pow (Nat.succ_ne_zero k)]
      have hstep : w t ≤
          C * ((B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) :=
        (hw_gron t ht).trans (mul_le_mul_of_nonneg_left (hmono.trans_eq heval) hC)
      refine hstep.trans_eq ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  intro t ht
  have htend : Tendsto (fun k : ℕ ↦ B * ((C * t) ^ k / ((Nat.factorial k : ℕ) : ℝ)))
      atTop (𝓝 (B * 0)) :=
    tendsto_const_nhds.mul (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero
  rw [mul_zero] at htend
  have hle : w t ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t ht)
  exact le_antisymm hle (hw_nonneg t ht)

private lemma intervalIntegrable_abs_sub_mul {t₀ t r_val : ℝ}
    (ht : t ∈ Icc (0 : ℝ) t₀) (ht₀ : 0 ≤ t₀)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t₀) :
    IntervalIntegrable (fun s ↦ |s - r_val| * f s) volume 0 t := by
  have htT : t ∈ uIcc (0 : ℝ) t₀ := (uIcc_of_le ht₀).symm ▸ ht
  have hf_t : IntervalIntegrable f volume 0 t :=
    hf.mono_set (uIcc_subset_uIcc left_mem_uIcc htT)
  exact hf_t.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ |s - r_val|).continuousOn

/-- Non-circular integral supersolution comparison (Lemma 2.11 / [HilI11, Lem. 5.5]):
if `ζ` and `v` are bounded and interval-integrable on `[0, t₀]`, `r` is bounded on `[0, t₀]`,
`ζ t ≤ 1 + ∫ s in 0..t, |s - r t| * ζ s`, and `1 + ∫ s in 0..t, |s - r t| * v s ≤ v t` for all
`t ∈ [0, t₀]`, then `ζ t ≤ v t` for all `t ∈ [0, t₀]`. -/
theorem le_supersol_of_le_integral_supersol
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ζ v r : ℝ → ℝ}
    (hζ_int : IntervalIntegrable ζ volume 0 t₀)
    (hv_int : IntervalIntegrable v volume 0 t₀)
    {Bζ Bv Br : ℝ}
    (hζ_bdd : ∀ t ∈ Icc (0 : ℝ) t₀, |ζ t| ≤ Bζ)
    (hv_bdd : ∀ t ∈ Icc (0 : ℝ) t₀, |v t| ≤ Bv)
    (hr_bdd : ∀ t ∈ Icc (0 : ℝ) t₀, |r t| ≤ Br)
    (hζ : ∀ t ∈ Icc (0 : ℝ) t₀, ζ t ≤ 1 + ∫ s in (0 : ℝ)..t, |s - r t| * ζ s)
    (hv : ∀ t ∈ Icc (0 : ℝ) t₀, 1 + ∫ s in (0 : ℝ)..t, |s - r t| * v s ≤ v t) :
    ∀ t ∈ Icc (0 : ℝ) t₀, ζ t ≤ v t := by
  let w : ℝ → ℝ := fun s ↦ max (ζ s - v s) 0
  have hw_nonneg : ∀ t ∈ Icc (0 : ℝ) t₀, 0 ≤ w t := fun t _ ↦ le_max_right _ _
  have hBζ_nn : 0 ≤ Bζ := le_trans (abs_nonneg _) (hζ_bdd 0 ⟨le_rfl, ht₀⟩)
  have hBv_nn : 0 ≤ Bv := le_trans (abs_nonneg _) (hv_bdd 0 ⟨le_rfl, ht₀⟩)
  have hBr_nn : 0 ≤ Br := le_trans (abs_nonneg _) (hr_bdd 0 ⟨le_rfl, ht₀⟩)
  let B : ℝ := Bζ + Bv
  let C : ℝ := t₀ + Br
  have hB_nn : 0 ≤ B := add_nonneg hBζ_nn hBv_nn
  have hC_nn : 0 ≤ C := add_nonneg ht₀ hBr_nn
  have hw_bdd : ∀ t ∈ Icc (0 : ℝ) t₀, w t ≤ B := by
    intro t ht
    have h1 : ζ t - v t ≤ B := by
      have hzt := (le_abs_self (ζ t)).trans (hζ_bdd t ht)
      have hvt := (neg_le_abs (v t)).trans (hv_bdd t ht)
      linarith
    exact max_le h1 hB_nn
  have hw_int : IntervalIntegrable w volume 0 t₀ := by
    have hsub : IntervalIntegrable (fun s ↦ ζ s - v s) volume 0 t₀ := hζ_int.sub hv_int
    have hmeas : AEStronglyMeasurable w (volume.restrict (uIoc 0 t₀)) := by
      rw [uIoc_of_le ht₀]
      exact (continuous_id.sup continuous_const).comp_aestronglyMeasurable
        hsub.1.aestronglyMeasurable
    refine IntervalIntegrable.mono_fun'
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ B) volume 0 t₀) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hs_icc : s ∈ Icc (0 : ℝ) t₀ := by
      rw [uIoc_of_le ht₀] at hs
      exact Ioc_subset_Icc_self hs
    rw [Real.norm_of_nonneg (hw_nonneg s hs_icc)]
    exact hw_bdd s hs_icc
  have hw_gron : ∀ t ∈ Icc (0 : ℝ) t₀, w t ≤ C * ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    have hint_nn : 0 ≤ C * ∫ s in (0 : ℝ)..t, w s := by
      refine mul_nonneg hC_nn (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_)
      exact hw_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
    refine max_le ?_ hint_nn
    have h1 : ζ t - v t ≤
        (∫ s in (0 : ℝ)..t, |s - r t| * ζ s) - (∫ s in (0 : ℝ)..t, |s - r t| * v s) := by
      linarith [hζ t ht, hv t ht]
    have hint_z : IntervalIntegrable (fun s ↦ |s - r t| * ζ s) volume 0 t :=
      intervalIntegrable_abs_sub_mul ht ht₀ hζ_int
    have hint_v : IntervalIntegrable (fun s ↦ |s - r t| * v s) volume 0 t :=
      intervalIntegrable_abs_sub_mul ht ht₀ hv_int
    have htT : t ∈ uIcc (0 : ℝ) t₀ := (uIcc_of_le ht₀).symm ▸ ht
    have hint_w : IntervalIntegrable w volume 0 t :=
      hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc htT)
    have h2 : (∫ s in (0 : ℝ)..t, |s - r t| * ζ s) - (∫ s in (0 : ℝ)..t, |s - r t| * v s) =
        ∫ s in (0 : ℝ)..t, |s - r t| * (ζ s - v s) := by
      rw [← intervalIntegral.integral_sub hint_z hint_v]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have hint_sub : IntervalIntegrable (fun s ↦ |s - r t| * (ζ s - v s)) volume 0 t :=
      intervalIntegrable_abs_sub_mul ht ht₀ (hζ_int.sub hv_int)
    have h3 : (∫ s in (0 : ℝ)..t, |s - r t| * (ζ s - v s)) ≤
        ∫ s in (0 : ℝ)..t, C * w s := by
      refine intervalIntegral.integral_mono_on ht.1 hint_sub (hint_w.const_mul C) fun s hs ↦ ?_
      have hs_icc : s ∈ Icc (0 : ℝ) t₀ := ⟨hs.1, hs.2.trans ht.2⟩
      have habs_le : |s - r t| ≤ C := by
        calc |s - r t| ≤ |s| + |r t| := abs_sub s (r t)
          _ ≤ t₀ + Br := add_le_add
              ((abs_of_nonneg hs.1).symm ▸ (hs.2.trans ht.2)) (hr_bdd t ht)
      calc |s - r t| * (ζ s - v s)
          ≤ |s - r t| * w s := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
        _ ≤ C * w s := mul_le_mul_of_nonneg_right habs_le (hw_nonneg s hs_icc)
    rw [intervalIntegral.integral_const_mul] at h3
    exact h1.trans (h2.trans_le h3)
  intro t ht
  have hw0 : w t = 0 := eq_zero_of_le_mul_integral hC_nn hw_int hw_nonneg hw_bdd hw_gron t ht
  have hle : ζ t - v t ≤ 0 := hw0 ▸ le_max_left (ζ t - v t) 0
  linarith

/-- Explicit Hinrichsen--Ilchmann supersolution (`[HilI11, Lem. 5.8]`):
for `c = √(log 2)`, `v₂(t) = exp (t * c)` and `r₂(t) = max 0 (t - c)` satisfy
`1 + ∫ s in 0..t, |s - r₂(t)| * v₂(s) ≤ v₂(t)` for all `t ≥ 0`. -/
theorem expSqrtLogTwo_supersol :
    let c : ℝ := Real.sqrt (Real.log 2)
    ∀ t ≥ (0 : ℝ),
      1 + ∫ s in (0 : ℝ)..t, |s - max 0 (t - c)| * Real.exp (s * c) ≤ Real.exp (t * c) := by
  intro c t ht
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := Real.sqrt_pos.2 hlog2_pos
  have hc_sq : c ^ 2 = Real.log 2 := Real.sq_sqrt (le_of_lt hlog2_pos)
  have hexp_sq : Real.exp (c ^ 2) = 2 := by rw [hc_sq, Real.exp_log (by norm_num)]
  have hexp_neg_sq : Real.exp (-c ^ 2) = 1 / 2 := by
    rw [Real.exp_neg, hexp_sq]
    norm_num
  have hlog2_lt_one : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith [Real.exp_one_gt_d9])
  have hc_sq_lt_one : c ^ 2 < 1 := hc_sq ▸ hlog2_lt_one
  have hone_sub_inv_sq : 1 - 1 / c ^ 2 ≤ 0 :=
    sub_nonpos.2 ((one_le_div (sq_pos_of_pos hc_pos)).2 (le_of_lt hc_sq_lt_one))
  let G : ℝ → ℝ := fun s ↦ (1 / c) * Real.exp (s * c)
  let H : ℝ → ℝ := fun s ↦ (s / c - 1 / c ^ 2) * Real.exp (s * c)
  have hG : ∀ s : ℝ, HasDerivAt G (Real.exp (s * c)) s := by
    intro s
    have hsc : HasDerivAt (fun u : ℝ ↦ u * c) c s := by
      simpa using (hasDerivAt_id s).mul_const c
    convert hsc.exp.const_mul (1 / c) using 1
    field_simp [hc_pos.ne']
  have hH : ∀ s : ℝ, HasDerivAt H (s * Real.exp (s * c)) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ u / c - 1 / c ^ 2) (1 / c) s := by
      simpa using ((hasDerivAt_id s).div_const c).sub_const (1 / c ^ 2)
    have hsc : HasDerivAt (fun u : ℝ ↦ u * c) c s := by
      simpa using (hasDerivAt_id s).mul_const c
    convert hlin.mul hsc.exp using 1
    field_simp [hc_pos.ne']
    ring
  have hint_sub_left : ∀ a b k : ℝ,
      ∫ s in a..b, (k - s) * Real.exp (s * c) = k * (G b - G a) - (H b - H a) := by
    intro a b k
    have hi1 : ∫ s in a..b, Real.exp (s * c) = G b - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG s)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s * c)).intervalIntegrable a b)
    have hi2 : ∫ s in a..b, s * Real.exp (s * c) = H b - H a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH s)
        ((by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (s * c)).intervalIntegrable a b)
    have hfun : (fun s : ℝ ↦ (k - s) * Real.exp (s * c)) =
        fun s ↦ k * Real.exp (s * c) - s * Real.exp (s * c) := by
      ext s
      ring
    rw [hfun, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s : ℝ ↦ k * Real.exp (s * c)).intervalIntegrable a b)
        ((by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (s * c)).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, hi1, hi2]
  have hint_sub_right : ∀ a b k : ℝ,
      ∫ s in a..b, (s - k) * Real.exp (s * c) = (H b - H a) - k * (G b - G a) := by
    intro a b k
    have hi1 : ∫ s in a..b, Real.exp (s * c) = G b - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG s)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s * c)).intervalIntegrable a b)
    have hi2 : ∫ s in a..b, s * Real.exp (s * c) = H b - H a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH s)
        ((by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (s * c)).intervalIntegrable a b)
    have hfun : (fun s : ℝ ↦ (s - k) * Real.exp (s * c)) =
        fun s ↦ s * Real.exp (s * c) - k * Real.exp (s * c) := by
      ext s
      ring
    rw [hfun, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (s * c)).intervalIntegrable a b)
        ((by fun_prop : Continuous fun s : ℝ ↦ k * Real.exp (s * c)).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, hi1, hi2]
  rcases le_or_gt t c with htc | hct
  · have hmax : max 0 (t - c) = 0 := max_eq_left (sub_nonpos.2 htc)
    rw [hmax]
    have hint_eq : ∫ s in (0 : ℝ)..t, |s - 0| * Real.exp (s * c) =
        ∫ s in (0 : ℝ)..t, s * Real.exp (s * c) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [sub_zero, abs_of_nonneg hs.1]
    have hi2 : ∫ s in (0 : ℝ)..t, s * Real.exp (s * c) = H t - H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH s)
        ((by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (s * c)).intervalIntegrable 0 t)
    rw [hint_eq, hi2]
    let φ : ℝ → ℝ := fun u ↦ Real.exp (u * c) - (1 + (H u - H 0))
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ ((c - u) * Real.exp (u * c)) u := by
      intro u
      have huc : HasDerivAt (fun x : ℝ ↦ x * c) c u := by
        simpa using (hasDerivAt_id u).mul_const c
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 + (H x - H 0)) (u * Real.exp (u * c)) u := by
        simpa using ((hH u).sub_const (H 0)).const_add 1
      convert huc.exp.sub hsub using 1
      ring
    have hφ_mono : MonotoneOn φ (Icc 0 c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
        (continuous_iff_continuousAt.2 fun u ↦ (hφ_deriv u).continuousAt).continuousOn
        (fun u _ ↦ (hφ_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      have hu_icc : u ∈ Icc (0 : ℝ) c := interior_subset hu
      rw [(hφ_deriv u).deriv]
      exact mul_nonneg (sub_nonneg.2 hu_icc.2) (Real.exp_pos _).le
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hle : φ 0 ≤ φ t := hφ_mono ⟨le_rfl, hc_pos.le⟩ ⟨ht, htc⟩ ht
    rw [hφ0] at hle
    dsimp only [φ] at hle
    linarith
  · let r : ℝ := t - c
    have hr_pos : 0 < r := sub_pos.2 hct
    have hr_lt_t : r < t := sub_lt_self t hc_pos
    have hmax : max 0 (t - c) = r := max_eq_right hr_pos.le
    rw [hmax]
    have hint_c : Continuous fun s : ℝ ↦ |s - r| * Real.exp (s * c) := by fun_prop
    have hsplit : ∫ s in (0 : ℝ)..t, |s - r| * Real.exp (s * c) =
        (∫ s in (0 : ℝ)..r, |s - r| * Real.exp (s * c)) +
          (∫ s in r..t, |s - r| * Real.exp (s * c)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_c.intervalIntegrable 0 r) (hint_c.intervalIntegrable r t)).symm
    have hint1 : ∫ s in (0 : ℝ)..r, |s - r| * Real.exp (s * c) =
        r * (G r - G 0) - (H r - H 0) := by
      rw [← hint_sub_left 0 r r]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr_pos.le] at hs
      rw [abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
    have hint2 : ∫ s in r..t, |s - r| * Real.exp (s * c) =
        (H t - H r) - r * (G t - G r) := by
      rw [← hint_sub_right r t r]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr_lt_t.le] at hs
      rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
    have hexp_r : Real.exp (r * c) = Real.exp (t * c) * (1 / 2) := by
      have harg : r * c = t * c + -c ^ 2 := by
        dsimp only [r]
        ring
      rw [harg, Real.exp_add, hexp_neg_sq]
    have hid : 1 + ((r * (G r - G 0) - (H r - H 0)) + ((H t - H r) - r * (G t - G r))) =
        Real.exp (t * c) + (1 - 1 / c ^ 2) - r / c := by
      dsimp only [G, H]
      rw [hexp_r]
      simp only [zero_div, zero_sub, zero_mul, Real.exp_zero, mul_one]
      have hr_def : r = t - c := rfl
      field_simp [hc_pos.ne']
      rw [hr_def]
      ring
    rw [hsplit, hint1, hint2, hid]
    have hr_div_nn : 0 ≤ r / c := div_nonneg hr_pos.le hc_pos.le
    linarith

/-- Finite-horizon exponential growth estimate on `[0, T]` (Theorem 2.7, Eq. (10)):
for any `t ∈ [0, T]`,
`‖ξ t‖ ≤ K * Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) * ‖ξ 0‖`. -/
theorem norm_sdcSol_le_exp_Icc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L M ω T : ℝ}
    (hA : IsUnifLipStableOn A X K L ω) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A T ξ)
    (hmem : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ξ t‖ ≤ K * Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) * ‖ξ 0‖ := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hK_nn : 0 ≤ K := le_of_lt hA.K_pos
  have hξ_cont : ContinuousOn ξ (Icc 0 T) := ((isSDCSolIcc_def A T ξ).1 hξ).1
  by_cases hx₀ : ξ 0 = 0
  · let w : ℝ → ℝ := fun s ↦ Real.exp (ω * s) * ‖ξ s‖
    have hw_nonneg : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ w s := fun s _ ↦ by positivity
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (ω * s)).continuousOn.mul hξ_cont.norm
    have hw_int : IntervalIntegrable w volume 0 T := hw_cont.intervalIntegrable_of_Icc hT_nn
    obtain ⟨B, hB_mem⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hw_cont
    let B₀ : ℝ := max B 0
    have hw_bdd : ∀ s ∈ Icc (0 : ℝ) T, w s ≤ B₀ :=
      fun s hs ↦ le_trans (hB_mem ⟨s, hs, rfl⟩) (le_max_left B 0)
    let C : ℝ := K * L * M * T
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg hK_nn hA.L_nonneg) hM) hT_nn
    have hw_gron : ∀ s ∈ Icc (0 : ℝ) T, w s ≤ C * ∫ u in (0 : ℝ)..s, w u := by
      intro s hs
      have hsol := norm_sdcSol_le_integral_Icc hA hbound hξ hmem hs ⟨le_rfl, hT_nn⟩
      rw [hx₀, norm_zero, mul_zero, zero_add] at hsol
      have hint_le : (∫ u in (0 : ℝ)..s, |u - 0| * Real.exp (-ω * (s - u)) * ‖ξ u‖) ≤
          T * Real.exp (-ω * s) * ∫ u in (0 : ℝ)..s, w u := by
        have hker : ContinuousOn
            (fun u ↦ |u - 0| * Real.exp (-ω * (s - u)) * ‖ξ u‖) (Icc 0 s) := by
          have h1 : ContinuousOn (fun u : ℝ ↦ |u - 0|) (Icc 0 s) := by fun_prop
          have h2 : ContinuousOn (fun u : ℝ ↦ Real.exp (-ω * (s - u))) (Icc 0 s) := by fun_prop
          exact (h1.mul h2).mul (hξ_cont.mono (Icc_subset_Icc le_rfl hs.2)).norm
        have hint1 := hker.intervalIntegrable_of_Icc (μ := volume) hs.1
        have hsT : s ∈ uIcc (0 : ℝ) T := (uIcc_of_le hT_nn).symm ▸ hs
        have hint2 := (hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hsT)).const_mul
          (T * Real.exp (-ω * s))
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hs.1 hint1 hint2 fun u hu ↦ ?_
        have huT : u ≤ T := hu.2.trans hs.2
        have habs : |u - 0| ≤ T := by
          rw [sub_zero, abs_of_nonneg hu.1]
          exact huT
        have hexp_eq : Real.exp (-ω * (s - u)) = Real.exp (-ω * s) * Real.exp (ω * u) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_eq]
        calc |u - 0| * (Real.exp (-ω * s) * Real.exp (ω * u)) * ‖ξ u‖
            = |u - 0| * (Real.exp (-ω * s) * w u) := by
              dsimp only [w]
              ring
          _ ≤ T * (Real.exp (-ω * s) * w u) := by
              gcongr
          _ = T * Real.exp (-ω * s) * w u := by ring
      have hklm_nn : 0 ≤ K * L * M := mul_nonneg (mul_nonneg hK_nn hA.L_nonneg) hM
      have hmul : ‖ξ s‖ ≤ Real.exp (-ω * s) * (C * ∫ u in (0 : ℝ)..s, w u) := by
        calc ‖ξ s‖
            ≤ K * L * M * ∫ u in (0 : ℝ)..s, |u - 0| * Real.exp (-ω * (s - u)) * ‖ξ u‖ := hsol
          _ ≤ K * L * M * (T * Real.exp (-ω * s) * ∫ u in (0 : ℝ)..s, w u) :=
              mul_le_mul_of_nonneg_left hint_le hklm_nn
          _ = Real.exp (-ω * s) * (C * ∫ u in (0 : ℝ)..s, w u) := by
              dsimp only [C]
              ring
      have hexp_cancel : Real.exp (ω * s) * Real.exp (-ω * s) = 1 := by
        rw [← Real.exp_add]
        have : ω * s + -ω * s = 0 := by ring
        rw [this, Real.exp_zero]
      calc w s = Real.exp (ω * s) * ‖ξ s‖ := rfl
        _ ≤ Real.exp (ω * s) * (Real.exp (-ω * s) * (C * ∫ u in (0 : ℝ)..s, w u)) := by
            gcongr
        _ = (Real.exp (ω * s) * Real.exp (-ω * s)) * (C * ∫ u in (0 : ℝ)..s, w u) := by ring
        _ = C * ∫ u in (0 : ℝ)..s, w u := by rw [hexp_cancel, one_mul]
    have hwt : w t = 0 :=
      eq_zero_of_le_mul_integral hC_nn hw_int hw_nonneg hw_bdd hw_gron t ht
    have hnorm0 : ‖ξ t‖ = 0 := (mul_eq_zero.1 hwt).resolve_left (Real.exp_pos _).ne'
    rw [hnorm0, hx₀, norm_zero, mul_zero]
  · by_cases hklm : K * L * M = 0
    · have hsqrt0 : Real.sqrt (K * L * M * Real.log 2) = 0 := by
        rw [hklm, zero_mul, Real.sqrt_zero]
      have hsol := norm_sdcSol_le_integral_Icc hA hbound hξ hmem ht ⟨le_rfl, hT_nn⟩
      rw [hklm, zero_mul, add_zero] at hsol
      simpa [hsqrt0] using hsol
    · have hklm_nn : 0 ≤ K * L * M := mul_nonneg (mul_nonneg hK_nn hA.L_nonneg) hM
      have hklm_pos : 0 < K * L * M := lt_of_le_of_ne hklm_nn (Ne.symm hklm)
      have hL_pos : 0 < L := lt_of_le_of_ne hA.L_nonneg fun h ↦ hklm (by simp [← h])
      have hM_pos : 0 < M := lt_of_le_of_ne hM fun h ↦ hklm (by simp [← h])
      let α : ℝ := Real.sqrt (K * L * M)
      have hα_pos : 0 < α := Real.sqrt_pos.2 hklm_pos
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let c : ℝ := Real.sqrt (Real.log 2)
      have hc_pos : 0 < c := Real.sqrt_pos.2 hlog2_pos
      let u : ℝ := α * t
      have hu_nn : 0 ≤ u := mul_nonneg hα_pos.le ht.1
      have huT : u ≤ Real.sqrt (K * L * M) * T := mul_le_mul_of_nonneg_left ht.2 hα_pos.le
      let r₂ : ℝ → ℝ := fun s ↦ max 0 (s - c)
      let v₂ : ℝ → ℝ := fun s ↦ Real.exp (s * c)
      have hζ_cont_T : ContinuousOn (scaledSDCNorm K L M ω ξ)
          (Icc 0 (Real.sqrt (K * L * M) * T)) :=
        continuousOn_scaledSDCNorm hξ_cont hα_pos
      have hζ_cont : ContinuousOn (scaledSDCNorm K L M ω ξ) (Icc 0 u) :=
        hζ_cont_T.mono (Icc_subset_Icc le_rfl huT)
      have hζ_int : IntervalIntegrable (scaledSDCNorm K L M ω ξ) volume 0 u :=
        hζ_cont.intervalIntegrable_of_Icc hu_nn
      have hv_cont : ContinuousOn v₂ (Icc 0 u) := by
        dsimp only [v₂]
        fun_prop
      have hv_int : IntervalIntegrable v₂ volume 0 u := hv_cont.intervalIntegrable_of_Icc hu_nn
      obtain ⟨Bζ, hBζ_mem⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u)).bddAbove_image hζ_cont.norm
      have hζ_bdd : ∀ s ∈ Icc (0 : ℝ) u, |scaledSDCNorm K L M ω ξ s| ≤ Bζ :=
        fun s hs ↦ hBζ_mem ⟨s, hs, rfl⟩
      have hv_bdd : ∀ s ∈ Icc (0 : ℝ) u, |v₂ s| ≤ Real.exp (u * c) := by
        intro s hs
        dsimp only [v₂]
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs.2 hc_pos.le)
      have hr_bdd : ∀ s ∈ Icc (0 : ℝ) u, |r₂ s| ≤ u := by
        intro s hs
        have hr_nn : 0 ≤ r₂ s := le_max_left _ _
        have hr_le : r₂ s ≤ u := max_le hu_nn (by linarith [hs.2, hc_pos])
        rwa [abs_of_nonneg hr_nn]
      have hζ_ineq : ∀ s ∈ Icc (0 : ℝ) u, scaledSDCNorm K L M ω ξ s ≤
          1 + ∫ τ in (0 : ℝ)..s, |τ - r₂ s| * scaledSDCNorm K L M ω ξ τ := by
        intro s hs
        have hsT : s ≤ Real.sqrt (K * L * M) * T := hs.2.trans huT
        have hrs_nn : 0 ≤ r₂ s := le_max_left _ _
        have hrs_le : r₂ s ≤ Real.sqrt (K * L * M) * T :=
          le_trans (max_le hu_nn (by linarith [hs.2, hc_pos])) huT
        exact scaledSDCNorm_le_one_add_integral_Icc hA hL_pos hM_pos hbound hξ hmem hx₀
          r₂ hs.1 hsT hrs_nn hrs_le
      have hv_ineq : ∀ s ∈ Icc (0 : ℝ) u,
          1 + ∫ τ in (0 : ℝ)..s, |τ - r₂ s| * v₂ τ ≤ v₂ s :=
        fun s hs ↦ expSqrtLogTwo_supersol s hs.1
      have hcmp := le_supersol_of_le_integral_supersol hu_nn hζ_int hv_int
        hζ_bdd hv_bdd hr_bdd hζ_ineq hv_ineq u ⟨hu_nn, le_rfl⟩
      rw [scaledSDCNorm_def] at hcmp
      have hu_div : u / Real.sqrt (K * L * M) = t := by
        dsimp only [u, α]
        field_simp [hα_pos.ne']
      have hu_exp : ω * u / Real.sqrt (K * L * M) = ω * t := by
        rw [mul_div_assoc, hu_div]
      rw [hu_div, hu_exp] at hcmp
      change Real.exp (ω * t) * ‖ξ t‖ / (K * ‖ξ 0‖) ≤ Real.exp (u * c) at hcmp
      have hdenom_pos : 0 < K * ‖ξ 0‖ := mul_pos hA.K_pos (norm_pos_iff.2 hx₀)
      have hstep1 : Real.exp (ω * t) * ‖ξ t‖ ≤ Real.exp (u * c) * (K * ‖ξ 0‖) :=
        (div_le_iff₀ hdenom_pos).1 hcmp
      have hstep2 : ‖ξ t‖ ≤ Real.exp (-ω * t) * (Real.exp (u * c) * (K * ‖ξ 0‖)) := by
        have hexp_cancel : Real.exp (-ω * t) * Real.exp (ω * t) = 1 := by
          rw [← Real.exp_add]
          have : -ω * t + ω * t = 0 := by ring
          rw [this, Real.exp_zero]
        calc ‖ξ t‖ = Real.exp (-ω * t) * (Real.exp (ω * t) * ‖ξ t‖) := by
              rw [← mul_assoc, hexp_cancel, one_mul]
          _ ≤ Real.exp (-ω * t) * (Real.exp (u * c) * (K * ‖ξ 0‖)) := by gcongr
      have hsqrt_prod : α * c = Real.sqrt (K * L * M * Real.log 2) := by
        dsimp only [α, c]
        exact (Real.sqrt_mul hklm_pos.le (Real.log 2)).symm
      refine hstep2.trans_eq ?_
      have hexp_comb : Real.exp (-ω * t) * Real.exp (u * c) =
          Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [u]
        rw [mul_assoc, mul_comm t c, ← mul_assoc, hsqrt_prod]
        ring
      calc Real.exp (-ω * t) * (Real.exp (u * c) * (K * ‖ξ 0‖))
          = K * (Real.exp (-ω * t) * Real.exp (u * c)) * ‖ξ 0‖ := by ring
        _ = K * Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) * ‖ξ 0‖ := by
            rw [hexp_comb]

/-- Global exponential growth estimate (Theorem 2.7, Eq. (10)) for any field bound `M`:
for `A` with `IsLipInvariantOn A X` and `IsUnifLipStableOn A X K L ω` and `‖A x x‖ ≤ M` on `X`,
every global SDC solution `ξ` starting in `X` satisfies
`‖ξ t‖ ≤ K * Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) * ‖ξ 0‖` for all `t ≥ 0`.
-/
theorem norm_sdcSol_le_exp_of_bound
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L M ω : ℝ}
    (hinv : IsLipInvariantOn A X) (hA : IsUnifLipStableOn A X K L ω)
    (hbound : ∀ x ∈ X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ) (hx₀ : ξ 0 ∈ X)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ξ t‖ ≤ K * Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) * ‖ξ 0‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hbound (ξ 0) hx₀)
  let T : ℝ := max t 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  exact norm_sdcSol_le_exp_Icc hA hM hbound hξ.toIcc
    (fun s hs ↦ hinv.invariant T hT_pos ξ hξ.toIcc hx₀ s hs) ⟨ht, le_max_left t 1⟩

/-- Global exponential growth estimate (Theorem 2.7, Eq. (10)):
under `IsLipInvariantOn A X` and `IsUnifLipStableOn A X K L ω`, with
`M := sSup ((fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X)`, every global SDC
solution `ξ` starting in `X` satisfies
`‖ξ t‖ ≤ K * Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) * ‖ξ 0‖` for all `t ≥ 0`.
-/
theorem norm_sdcSol_le_exp
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L ω : ℝ}
    (hinv : IsLipInvariantOn A X) (hA : IsUnifLipStableOn A X K L ω)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ) (hx₀ : ξ 0 ∈ X)
    {t : ℝ} (ht : 0 ≤ t) :
    let M : ℝ := sSup
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X)
    ‖ξ t‖ ≤ K * Real.exp ((Real.sqrt (K * L * M * Real.log 2) - ω) * t) * ‖ξ 0‖ := by
  intro M
  have hbdd := bddAbove_norm_sdcField hinv.isBounded hA
  exact norm_sdcSol_le_exp_of_bound hinv hA (fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩) hξ hx₀ ht

/-- Corollary 2.8 (Eq. (11)): under `IsLipInvariantOn A X` and
`IsUnifLipStableOn A X K L ω`, if `K * L * M * Real.log 2 < ω ^ 2` where
`M = sSup ((fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X)`, then the SDC system is
uniformly exponentially stable on `X`. -/
theorem isUniformlyExpStableOn_of_mul_log_two_lt_sq
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L ω : ℝ}
    (hinv : IsLipInvariantOn A X) (hA : IsUnifLipStableOn A X K L ω)
    (hcond :
      let M : ℝ := sSup
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X)
      K * L * M * Real.log 2 < ω ^ 2) :
    IsUniformlyExpStableOn A X := by
  let M : ℝ := sSup
    ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X)
  have hcond' : K * L * M * Real.log 2 < ω ^ 2 := hcond
  let ωglob : ℝ := ω - Real.sqrt (K * L * M * Real.log 2)
  have hsqrt_lt : Real.sqrt (K * L * M * Real.log 2) < ω :=
    (Real.sqrt_lt' hA.ω_pos).2 hcond'
  have hωglob_pos : 0 < ωglob := sub_pos.2 hsqrt_lt
  rw [isUniformlyExpStableOn_def]
  refine ⟨K, hA.K_pos, ωglob, hωglob_pos, fun ξ hξ hx₀ t ht ↦ ?_⟩
  have hexp := norm_sdcSol_le_exp hinv hA hξ hx₀ ht
  refine hexp.trans_eq ?_
  congr 3
  dsimp only [M, ωglob]
  ring

end GlobalEstimates

end Papers.arxiv_1607_08441
