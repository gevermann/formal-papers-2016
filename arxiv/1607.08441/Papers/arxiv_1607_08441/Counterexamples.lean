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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1607_08441.Defs
public import Papers.arxiv_1607_08441.GlobalStability
public import Papers.arxiv_1607_08441.LocalStability
public import Papers.arxiv_1607_08441.OscillatorExample
public import Papers.arxiv_1607_08441.RiccatiUpdate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Counterexamples to Literal Statements in `arXiv:1607.08441v1`

This module formalizes compiling counterexamples on canonical Euclidean and matrix carriers
demonstrating why the amendments in `LocalStability.lean`, `OscillatorExample.lean`, and
`RiccatiUpdate.lean` are necessary (alongside the smooth radial counterexample in
`DynamicCounterexample.lean`):

1. **Theorem 3.3 exit counterexample (`exists_counterexample_locConExpDec_exit`)**: exit-from-`X₀`
   counterexample to literal Theorem 3.3 on `ℝ²` (`X₀ = [0, 1] × {0}`, `T = tstar = 1`, `K = 1`,
   `L = 0`, `ω = 1 / 2`) where all literal hypotheses hold yet trajectories leave `X₀`
   (`¬ sdcReachSlice A X₀ tstar ⊆ X₀`) and `M_tstar < M_0`.
2. **Example 3.5 endpoint `α = 1` (`exists_counterexample_oscillator_endpoint_one`)**: at the
   parameter endpoint `α = 1 ∈ [-1, 1]` and origin `x₀ = 0` in Example 3.5 (Eq. (20)), the system
   matrix `A(0) = !![-1, -1; 1, 1]` has characteristic polynomial `X ^ 2`, all complex eigenvalues
   equal to `0` (`Im μ = 0`), `A(0) ^ 2 = 0`, and is not diagonalizable over `ℂ` or `ℝ`.
3. **Lemma 4.4 sign of `A_Δᵀ P` (`exists_counterexample_epsExistsSylvester_sign`)**: explicit
   `1 × 1` counterexample to Lemma 4.4 showing that Eq. (27) has the opposite sign on `-A_Δᵀ P`
   under the literal `+Aᵀ` block system Eq. (25): `Q_Δ_good = !![5 / 4]` solves the updated
   invariant-subspace equation Eq. (25) while failing Eq. (27), whereas `Q_Δ_bad = !![-(1 / 4)]`
   solves Eq. (27) while failing Eq. (25).
-/

@[expose] public section

namespace Papers.arxiv_1607_08441

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix.Norms.L2Operator Topology

section SharedHelpers

private lemma hasDerivAt_fin_two {f : ℝ → EuclideanSpace ℝ (Fin 2)} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt (fun s ↦ f s 0) d₀ t) (h₁ : HasDerivAt (fun s ↦ f s 1) d₁ t) :
    HasDerivAt f (WithLp.toLp 2 ![d₀, d₁]) t := by
  have hdecomp : f = fun s ↦
      (f s 0) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (f s 1) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    ext s i
    fin_cases i <;> simp
  have hd : HasDerivAt
      (fun s ↦ (f s 0) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (f s 1) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (d₀ • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        d₁ • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) t :=
    (h₀.smul_const _).add (h₁.smul_const _)
  rw [← hdecomp] at hd
  convert hd using 1
  ext i
  fin_cases i <;> simp

private lemma l2_opNorm_exp_smul_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
    ‖NormedSpace.exp (t • M)‖ =
      ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M)‖ := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  congr 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let z : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • M)) v
  let eval : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap :=
        { toFun := fun X ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) X v
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      cont := Matrix.continuous_toEuclideanCLM.clm_apply continuous_const }
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (B (z s)) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M))
        (M * NormedSpace.exp (s • M)) s := hasDerivAt_exp_smul_const' M s
    have hcomp := eval.hasFDerivAt.comp_hasDerivAt s hexp
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (M * NormedSpace.exp (s • M)) v = B (z s) := by
      rw [map_mul]
      rfl
    exact hmul ▸ hcomp
  have hz_cont : ContinuousOn z (Ici 0) :=
    (continuous_iff_continuousAt.2 fun s ↦ (hz_deriv s).continuousAt).continuousOn
  rcases le_total 0 t with ht | ht
  · simpa [z, B] using ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_cont
      (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) ht
  · let zneg : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ z (-s)
    have hzneg_deriv : ∀ s : ℝ, HasDerivAt zneg ((-B) (zneg s)) s := by
      intro s
      convert (hz_deriv (-s)).scomp s (hasDerivAt_neg s) using 1 <;> [rfl; simp [zneg]]
    have hzneg_cont : ContinuousOn zneg (Ici 0) :=
      (continuous_iff_continuousAt.2 fun s ↦ (hzneg_deriv s).continuousAt).continuousOn
    simpa [zneg, z, B, smul_neg, neg_smul] using
      ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hzneg_cont
        (fun s _ ↦ (hzneg_deriv s).hasDerivWithinAt) (neg_nonneg.2 ht)

private lemma exp_mul_le_of_hasDerivWithinAt {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Icc a b, ∃ d, HasDerivWithinAt f d (Icc a b) t ∧ d ≤ c * f t) :
    f b ≤ Real.exp (c * (b - a)) * f a := by
  let dFun : ℝ → ℝ := fun t ↦
    if ht : t ∈ Icc a b then (hf_deriv t ht).choose else 0
  have hdFun : ∀ t ∈ Icc a b, HasDerivWithinAt f (dFun t) (Icc a b) t ∧ dFun t ≤ c * f t := by
    intro t ht
    dsimp only [dFun]
    rw [dite_eq_left ht]
    exact (hf_deriv t ht).choose_spec
  let g : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * f t
  have hg_cont : ContinuousOn g (Icc a b) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * t)).continuousOn.mul hf_cont
  have hanti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ (-c * Real.exp (-c * t)) * f t + Real.exp (-c * t) * dFun t)
      (convex_Icc a b) hg_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-c * u)) (-c * Real.exp (-c * t))
          (Icc a b) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-c)).exp.hasDerivWithinAt
      exact (hexp.mul (hdFun t (interior_subset ht)).1).mono interior_subset
    · have hdc := (hdFun t (interior_subset ht)).2
      calc (-c * Real.exp (-c * t)) * f t + Real.exp (-c * t) * dFun t
          = Real.exp (-c * t) * (dFun t - c * f t) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hdc)
  have hle : Real.exp (-c * b) * f b ≤ Real.exp (-c * a) * f a :=
    hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  calc f b = Real.exp (c * b) * (Real.exp (-c * b) * f b) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (c * b) * (Real.exp (-c * a) * f a) := by gcongr
    _ = Real.exp (c * (b - a)) * f a := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma exp_mul_le_symm_of_hasDerivWithinAt {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Icc a b, ∃ d, HasDerivWithinAt f d (Icc a b) t ∧ c * f t ≤ d) :
    Real.exp (c * (b - a)) * f a ≤ f b := by
  have hneg := exp_mul_le_of_hasDerivWithinAt (f := fun t ↦ -f t) (c := c) hab hf_cont.neg
    fun t ht ↦ by
      obtain ⟨d, hd, hcd⟩ := hf_deriv t ht
      exact ⟨-d, hd.neg, by linarith⟩
  linarith

end SharedHelpers

section ExitCounterexample

private noncomputable def exitCounterA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, 1; -1, -1 / 2]

private noncomputable def exitSol (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-t / 2) •
    WithLp.toLp 2 ![x₀ 0 * Real.cos t + x₀ 1 * Real.sin t,
      -x₀ 0 * Real.sin t + x₀ 1 * Real.cos t]

private lemma exitSol_zero (x₀ : EuclideanSpace ℝ (Fin 2)) : exitSol x₀ 0 = x₀ := by
  ext i
  fin_cases i <;> simp [exitSol]

private lemma exitSol_hasDerivAt (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (exitSol x₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (exitSol x₀ t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) ((-1 / 2) * Real.exp (-t / 2)) t := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((hasDerivAt_id t).mul_const (-1 / 2 : ℝ)).exp
  have hc0 : HasDerivAt (fun s : ℝ ↦ x₀ 0 * Real.cos s + x₀ 1 * Real.sin s)
      (-x₀ 0 * Real.sin t + x₀ 1 * Real.cos t) t := by
    have h1 := (Real.hasDerivAt_cos t).const_mul (x₀ 0)
    have h2 := (Real.hasDerivAt_sin t).const_mul (x₀ 1)
    convert h1.add h2 using 1
    ring
  have hc1 : HasDerivAt (fun s : ℝ ↦ -x₀ 0 * Real.sin s + x₀ 1 * Real.cos s)
      (-(x₀ 0 * Real.cos t + x₀ 1 * Real.sin t)) t := by
    have h1 := (Real.hasDerivAt_sin t).const_mul (-x₀ 0)
    have h2 := (Real.hasDerivAt_cos t).const_mul (x₀ 1)
    convert h1.add h2 using 1
    ring
  have h0 : HasDerivAt (fun s ↦ exitSol x₀ s 0)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (exitSol x₀ t) 0) t := by
    have hp := hexp.mul hc0
    convert hp using 1
    · ext s; simp [exitSol]
    · simp [exitSol, exitCounterA]
      ring
  have h1 : HasDerivAt (fun s ↦ exitSol x₀ s 1)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (exitSol x₀ t) 1) t := by
    have hp := hexp.mul hc1
    convert hp using 1
    · ext s; simp [exitSol]
    · simp [exitSol, exitCounterA]
      ring
  have hvec := hasDerivAt_fin_two h0 h1
  convert hvec using 1
  ext i
  fin_cases i <;> rfl

private lemma exitSol_norm (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖exitSol x₀ t‖ = Real.exp (-t / 2) * ‖x₀‖ := by
  have hsq : ‖exitSol x₀ t‖ ^ 2 = (Real.exp (-t / 2) * ‖x₀‖) ^ 2 := by
    simp only [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, exitSol, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    calc Real.exp (-t / 2) ^ 2 * (x₀ 0 * Real.cos t + x₀ 1 * Real.sin t) ^ 2 +
          Real.exp (-t / 2) ^ 2 * (-x₀ 0 * Real.sin t + x₀ 1 * Real.cos t) ^ 2
        = Real.exp (-t / 2) ^ 2 * (x₀ 0 ^ 2 + x₀ 1 ^ 2) *
            (Real.cos t ^ 2 + Real.sin t ^ 2) := by
          ring
      _ = Real.exp (-t / 2) ^ 2 * (x₀ 0 ^ 2 + x₀ 1 ^ 2) := by rw [hcs, mul_one]
  have hnn1 : 0 ≤ ‖exitSol x₀ t‖ := norm_nonneg _
  have hnn2 : 0 ≤ Real.exp (-t / 2) * ‖x₀‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  nlinarith

/-- **Exit-from-`X₀` counterexample to literal Theorem 3.3**:
with `X₀ = { x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 = 0 }`, constant Hurwitz matrix
`A(x) = !![-1 / 2, 1; -1, -1 / 2]`, `K = 1`, `L = 0`, `M_T = 2`, `ω = 1 / 2`, and
`T = tstar = 1`, all literal hypotheses of Theorem 3.3 hold
(`A ∈ S_{K,L,M_T,ω}`, `-ω_{tstar} < 0`, `-ω* < 0`), yet trajectories starting in `X₀` exit `X₀` at
`tstar = 1` (`¬ sdcReachSlice A X₀ tstar ⊆ X₀`) and `M_tstar < M_0`. -/
theorem exists_counterexample_locConExpDec_exit :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Set (EuclideanSpace ℝ (Fin 2))) (K L M_T ω T tstar : ℝ),
      0 < T ∧ 0 < tstar ∧ tstar ≤ T ∧
      IsCompact X₀ ∧ Convex ℝ X₀ ∧ IsClosed X₀ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ X₀ ∧
      IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T) ∧
      (let M_tstar : ℝ := sSup
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachSlice A X₀ tstar)
       Real.sqrt (K * L * M_tstar * Real.log 2) - ω < 0 ∧
       Real.log K / tstar + (Real.sqrt (K * L * M_tstar * Real.log 2) - ω) < 0 ∧
       M_tstar < sSup
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X₀)) ∧
      ¬ (sdcReachSlice A X₀ tstar ⊆ X₀) := by
  let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ exitCounterA
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    { x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0 }
  refine ⟨A, X₀, 1, 0, 2, 1 / 2, 1, 1, zero_lt_one, zero_lt_one, le_rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have himg : X₀ = (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) '' Icc (0 : ℝ) 1 := by
      ext x
      simp only [X₀, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hx0, hx1⟩
        refine ⟨x 0, hx0, ?_⟩
        ext i
        fin_cases i <;> simp [hx1]
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, rfl⟩
    rw [himg]
    refine isCompact_Icc.image ?_
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    rw [EuclideanSpace.dist_eq]
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using hs
  · intro x hx y hy a b ha hb hab
    simp only [X₀, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩, ?_⟩
    rw [hx.2, hy.2, mul_zero, mul_zero, add_zero]
  · have h1 : IsClosed { x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 } :=
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    have h2 : IsClosed { x : EuclideanSpace ℝ (Fin 2) | x 1 = (0 : ℝ) } :=
      isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
    exact h1.inter h2
  · simp [X₀]
  · have hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsSDCSolIcc A 1 ξ ∧ ξ 0 = x₀ := by
      intro x₀ _
      exact ⟨exitSol x₀, (isSDCSolIcc_def _ _ _).2 ⟨(continuous_iff_continuousAt.2 fun t ↦
        (exitSol_hasDerivAt x₀ t).continuousAt).continuousOn,
        fun t _ ↦ (exitSol_hasDerivAt x₀ t).hasDerivWithinAt⟩, exitSol_zero x₀⟩
    have htube_sub : sdcReachTube A X₀ 1 ⊆ closedBall 0 1 := by
      rw [sdcReachTube_eq_of_forall_exists hex]
      rintro y ⟨ξ, hξ, hx₀, t, ht, rfl⟩
      obtain ⟨hξ_cont, hξ_deriv⟩ := (isSDCSolIcc_def _ _ _).1 hξ
      have hsol : IsSDCSolIcc A 1 (exitSol (ξ 0)) :=
        (isSDCSolIcc_def _ _ _).2 ⟨(continuous_iff_continuousAt.2 fun s ↦
          (exitSol_hasDerivAt (ξ 0) s).continuousAt).continuousOn,
          fun s _ ↦ (exitSol_hasDerivAt (ξ 0) s).hasDerivWithinAt⟩
      obtain ⟨hsol_cont, hsol_deriv⟩ := (isSDCSolIcc_def _ _ _).1 hsol
      have heq : EqOn ξ (exitSol (ξ 0)) (Icc 0 1) := by
        have hLv : LipschitzOnWith ⟨2, by norm_num⟩
            (fun x : EuclideanSpace ℝ (Fin 2) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x) univ := by
          refine lipschitzOnWith_iff_dist_le_mul.2 fun x _ y _ ↦ ?_
          rw [dist_eq_norm, dist_eq_norm]
          have hsub : Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x -
              Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) y =
              Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (x - y) := by
            ext i; fin_cases i <;> simp [A, exitCounterA]
          rw [hsub]
          have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (x - y)‖ ^ 2 ≤
              (2 * ‖x - y‖) ^ 2 := by
            simp only [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, exitCounterA,
              Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith [sq_nonneg ((x - y) 0), sq_nonneg ((x - y) 1)]
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).1 hsq
        exact ODE_solution_unique_of_mem_Icc_right
          (v := fun _ y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) y) (s := fun _ ↦ univ)
          (a := (0 : ℝ)) (b := 1) (fun _ _ ↦ hLv) hξ_cont
          (fun s hs ↦ ((hξ_deriv s (Ico_subset_Icc_self hs)).mono
            (Icc_subset_Icc hs.1 le_rfl)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2))
          (fun _ _ ↦ mem_univ _) hsol_cont
          (fun s hs ↦ ((hsol_deriv s (Ico_subset_Icc_self hs)).mono
            (Icc_subset_Icc hs.1 le_rfl)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2))
          (fun _ _ ↦ mem_univ _) (exitSol_zero (ξ 0)).symm
      rw [heq ht, mem_closedBall_zero_iff, exitSol_norm]
      have hexp_le : Real.exp (-t / 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [ht.1])
      have hx0_le : ‖ξ 0‖ ≤ 1 := by
        have hsq : ‖ξ 0‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          nlinarith [hx₀.1.1, hx₀.1.2, hx₀.2]
        nlinarith [norm_nonneg (ξ 0)]
      calc Real.exp (-t / 2) * ‖ξ 0‖ ≤ 1 * 1 :=
            mul_le_mul hexp_le hx0_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨⟨0, LipschitzWith.const' exitCounterA⟩, isBounded_closedBall.subset htube_sub,
      ⟨zero_lt_one, le_rfl, by norm_num, fun x _ y _ ↦ by simp [A], fun x _ s hs ↦ ?_⟩,
      fun x hx ↦ ?_⟩
    · let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
      rw [l2_opNorm_exp_smul_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hsol_v : ContinuousOn (exitSol v) (Ici 0) ∧
          ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (exitSol v)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (exitSol v t)) (Ici t) t :=
        ⟨(continuous_iff_continuousAt.2 fun t ↦
          (exitSol_hasDerivAt v t).continuousAt).continuousOn,
          fun t _ ↦ (exitSol_hasDerivAt v t).hasDerivWithinAt⟩
      have heq_v := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
        hsol_v.1 hsol_v.2 hs.le
      rw [exitSol_zero] at heq_v
      rw [← heq_v, exitSol_norm]
      have harg : -s / 2 = -(1 / 2) * s := by ring
      rw [harg, one_mul]
    · have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (htube_sub hx)
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ^ 2 ≤ 2 ^ 2 := by
        have hx2 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
          have hnx : ‖x‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx_norm
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at hnx
          exact hnx
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, A, exitCounterA,
          Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  · intro M_tstar
    refine ⟨by simp, by simp, ?_⟩
    have hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsSDCSolIcc A 1 ξ ∧ ξ 0 = x₀ :=
      fun x₀ _ ↦ ⟨exitSol x₀, (isSDCSolIcc_def _ _ _).2 ⟨(continuous_iff_continuousAt.2 fun t ↦
        (exitSol_hasDerivAt x₀ t).continuousAt).continuousOn,
        fun t _ ↦ (exitSol_hasDerivAt x₀ t).hasDerivWithinAt⟩, exitSol_zero x₀⟩
    have hfield_norm : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) y‖ = Real.sqrt (5 / 4) * ‖y‖ := by
      intro y
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) y‖ ^ 2 =
          (Real.sqrt (5 / 4) * ‖y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [A, exitCounterA, Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
        ring
      have h1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) y‖ := norm_nonneg _
      have h2 : 0 ≤ Real.sqrt (5 / 4) * ‖y‖ := by positivity
      nlinarith
    have hslice_le : M_tstar ≤ Real.sqrt (5 / 4) * Real.exp (-1 / 2) := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_sdcReachSlice_iff hex] at hy
      obtain ⟨ξ, hξ, hx₀, rfl⟩ := hy
      obtain ⟨hξ_cont, hξ_deriv⟩ := (isSDCSolIcc_def _ _ _).1 hξ
      have hsol : IsSDCSolIcc A 1 (exitSol (ξ 0)) :=
        (isSDCSolIcc_def _ _ _).2 ⟨(continuous_iff_continuousAt.2 fun s ↦
          (exitSol_hasDerivAt (ξ 0) s).continuousAt).continuousOn,
          fun s _ ↦ (exitSol_hasDerivAt (ξ 0) s).hasDerivWithinAt⟩
      obtain ⟨hsol_cont, hsol_deriv⟩ := (isSDCSolIcc_def _ _ _).1 hsol
      have hLv : LipschitzOnWith ⟨2, by norm_num⟩
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) z) univ := by
        refine lipschitzOnWith_iff_dist_le_mul.2 fun u _ w _ ↦ ?_
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : Matrix.toEuclideanCLM (𝕜 := ℝ) (A u) u -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (A w) w =
            Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (u - w) := by
          ext i; fin_cases i <;> simp [A, exitCounterA]
        rw [hsub]
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) exitCounterA (u - w)‖ ^ 2 ≤
            (2 * ‖u - w‖) ^ 2 := by
          simp only [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, exitCounterA,
            Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [sq_nonneg ((u - w) 0), sq_nonneg ((u - w) 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).1 hsq
      have heq : ξ 1 = exitSol (ξ 0) 1 :=
        ODE_solution_unique_of_mem_Icc_right
          (v := fun _ z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) z) (s := fun _ ↦ univ)
          (a := (0 : ℝ)) (b := 1) (fun _ _ ↦ hLv)
          hξ_cont (fun s hs ↦ ((hξ_deriv s (Ico_subset_Icc_self hs)).mono
            (Icc_subset_Icc hs.1 le_rfl)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2))
          (fun _ _ ↦ mem_univ _) hsol_cont
          (fun s hs ↦ ((hsol_deriv s (Ico_subset_Icc_self hs)).mono
            (Icc_subset_Icc hs.1 le_rfl)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2))
          (fun _ _ ↦ mem_univ _) (exitSol_zero (ξ 0)).symm ⟨zero_le_one, le_rfl⟩
      dsimp only
      rw [hfield_norm, heq, exitSol_norm]
      have hx0_le : ‖ξ 0‖ ≤ 1 := by
        have hsq : ‖ξ 0‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          nlinarith [hx₀.1.1, hx₀.1.2, hx₀.2]
        nlinarith [norm_nonneg (ξ 0)]
      calc Real.sqrt (5 / 4) * (Real.exp (-1 / 2) * ‖ξ 0‖)
          ≤ Real.sqrt (5 / 4) * (Real.exp (-1 / 2) * 1) := by gcongr
        _ = Real.sqrt (5 / 4) * Real.exp (-1 / 2) := by ring
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_mem : e₀ ∈ X₀ := ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [e₀]
      nlinarith [norm_nonneg e₀]
    have hbdd_X₀ : BddAbove
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X₀) := by
      refine ⟨Real.sqrt (5 / 4), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hfield_norm]
      have hx_le : ‖x‖ ≤ 1 := by
        have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          nlinarith [hx.1.1, hx.1.2, hx.2]
        nlinarith [norm_nonneg x]
      simpa using mul_le_mul_of_nonneg_left hx_le (Real.sqrt_nonneg (5 / 4))
    have hsup_X₀ : Real.sqrt (5 / 4) ≤ sSup
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X₀) := by
      have hval : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A e₀) e₀‖ = Real.sqrt (5 / 4) := by
        rw [hfield_norm, he₀_norm, mul_one]
      exact hval ▸ le_csSup hbdd_X₀ ⟨e₀, he₀_mem, rfl⟩
    have hexp_lt : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (5 / 4) := Real.sqrt_pos.2 (by norm_num)
    calc M_tstar ≤ Real.sqrt (5 / 4) * Real.exp (-1 / 2) := hslice_le
      _ < Real.sqrt (5 / 4) * 1 := mul_lt_mul_of_pos_left hexp_lt hsqrt_pos
      _ = Real.sqrt (5 / 4) := mul_one _
      _ ≤ sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X₀) := hsup_X₀
  · intro hsub
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_mem : e₀ ∈ X₀ := ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
    have hsol : IsSDCSolIcc A 1 (exitSol e₀) :=
      (isSDCSolIcc_def _ _ _).2 ⟨(continuous_iff_continuousAt.2 fun t ↦
        (exitSol_hasDerivAt e₀ t).continuousAt).continuousOn,
        fun t _ ↦ (exitSol_hasDerivAt e₀ t).hasDerivWithinAt⟩
    have hmem : exitSol e₀ 1 ∈ sdcReachSlice A X₀ 1 :=
      mem_sdcReachSlice_of_isSDCSolIcc hsol (by simpa [exitSol_zero] using he₀_mem)
    have hx1 : exitSol e₀ 1 ∈ X₀ := hsub hmem
    have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    have hzero : exitSol e₀ 1 1 = 0 := hx1.2
    simp only [exitSol, e₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, one_mul, zero_mul, add_zero, neg_one_mul] at hzero
    have hne : Real.exp (-1 / 2 : ℝ) * -Real.sin 1 ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.2 hsin_pos.ne')
    exact hne hzero

end ExitCounterexample

section OscillatorEndpointOne

/-- **Parameter endpoint `α = 1` in Example 3.5 (Eq. (20))**:
at `α = 1 ∈ [-1, 1]` and `x₀ = 0`, `oscillatorSDC 1 x₀ = !![-1, -1; 1, 1]` has characteristic
polynomial `X ^ 2`, all complex eigenvalues equal to `0` (`Im μ = 0`),
`(oscillatorSDC 1 x₀) ^ 2 = 0`, and is not diagonalizable over `ℂ` or `ℝ`. -/
theorem exists_counterexample_oscillator_endpoint_one :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := oscillatorSDC 1 x₀
    M = !![-1, -1; 1, 1] ∧
      M.charpoly = Polynomial.X ^ 2 ∧
      (∀ μ : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 → μ = 0 ∧ μ.im = 0) ∧
      M ^ 2 = 0 ∧
      ¬ Matrix.IsDiagonalizable (M.map (algebraMap ℝ ℂ)) ∧
      ¬ Matrix.IsDiagonalizable M := by
  intro x₀ M
  have hx₀0 : x₀ 0 = 0 := rfl
  have hM : M = !![-1, -1; 1, 1] := by
    dsimp only [M]
    rw [oscillatorSDC_eq_matrix, hx₀0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hchar : M.charpoly = Polynomial.X ^ 2 := by
    dsimp only [M]
    rw [oscillatorSDC_charpoly, hx₀0]
    simp
  have hM2 : M ^ 2 = 0 := by
    rw [hM, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.zero_apply] <;>
      norm_num
  refine ⟨hM, hchar, ?_, hM2, ?_, ?_⟩
  · intro μ hμ
    rw [Matrix.charpoly_map, hchar, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_pow, Polynomial.eval_X] at hμ
    have hμ0 : μ = 0 := sq_eq_zero_iff.1 hμ
    exact ⟨hμ0, by simp [hμ0]⟩
  · intro hdiag
    have hzero : M.map (algebraMap ℝ ℂ) = 0 :=
      hdiag.eq_zero_of_isNilpotent
        ⟨2, by rw [← Matrix.map_pow, hM2, Matrix.map_zero (algebraMap ℝ ℂ) (map_zero _)]⟩
    have h01 : (M.map (algebraMap ℝ ℂ)) 0 1 = 0 := by
      rw [hzero]
      rfl
    rw [hM] at h01
    simp at h01
  · intro hdiag
    have hzero : M = 0 := hdiag.eq_zero_of_isNilpotent ⟨2, hM2⟩
    have h01 : M 0 1 = 0 := by
      rw [hzero]
      rfl
    rw [hM] at h01
    norm_num at h01

end OscillatorEndpointOne

section EpsExistsSylvesterSign

open scoped Matrix

/-- **Sign of `A_Δᵀ P` in Lemma 4.4 (Eqs. (25) and (27))**:
explicit `1 × 1` counterexample (`A_x = !![0]`, `B = !![1]`, `Q = !![1]`, `R = !![1]`, `P = !![1]`,
`Z = !![-1]`, `A_Δ = !![1 / 2]`, `R_Δ = !![0]`, `E = !![-1 / 3]`, `c = 1 / 2`) showing that
`Q_Δ_good = !![5 / 4]` solves the updated invariant-subspace problem (`IsRiccatiUpdateSolution`)
while failing Eq. (27) (`-(Q * E) - Q_Δ_good * (1 + E) - A_Δᵀ * P ≠ 0`), whereas
`Q_Δ_bad = !![-1 / 4]` solves Eq. (27) while failing `IsRiccatiUpdateSolution`. -/
theorem exists_counterexample_epsExistsSylvester_sign :
    ∃ (A_x B Q R P Z A_Δ Q_Δ_good Q_Δ_bad R_Δ E : Matrix (Fin 1) (Fin 1) ℝ) (c : ℝ),
      R.PosDef ∧ Q.PosSemidef ∧ P.IsSymm ∧
      IsSDRE A_x B Q R P ∧ Z = A_x - B * R⁻¹ * Bᵀ * P ∧
      IsRiccatiInvariantSubspace A_x B Q R⁻¹ 0 P Z ∧
      0 < c ∧ c < 1 ∧ ‖E‖ < c ∧
      (A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P ∧
      IsRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ_good R_Δ E ∧
      -(Q * E) - Q_Δ_good * (1 + E) - A_Δᵀ * P ≠ 0 ∧
      -(Q * E) - Q_Δ_bad * (1 + E) - A_Δᵀ * P = 0 ∧
      ¬ IsRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ_bad R_Δ E := by
  let A_x : Matrix (Fin 1) (Fin 1) ℝ := !![0]
  let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Q : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let P : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Z : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
  let A_Δ : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
  let Q_Δ_good : Matrix (Fin 1) (Fin 1) ℝ := !![5 / 4]
  let Q_Δ_bad : Matrix (Fin 1) (Fin 1) ℝ := !![-(1 / 4)]
  let R_Δ : Matrix (Fin 1) (Fin 1) ℝ := !![0]
  let E : Matrix (Fin 1) (Fin 1) ℝ := !![-(1 / 3)]
  have hQ_one : Q = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hR_one : R = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hP_one : P = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hSDRE : IsSDRE A_x B Q R P := by
    rw [isSDRE_iff]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Fin.isValue, A_x, B, Q, R, P]
    norm_num
  have hZ_eq : Z = A_x - B * R⁻¹ * Bᵀ * P := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Fin.isValue, Z, A_x, B, R, P]
    norm_num
  have hric : IsRiccatiInvariantSubspace A_x B Q R⁻¹ 0 P Z := by
    rw [isRiccatiInvariantSubspace_iff]
    refine ⟨?_, ?_⟩ <;>
      · ext i j
        fin_cases i; fin_cases j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_one,
          Fin.isValue, A_x, B, Q, R, P, Z]
        norm_num
  have hE_norm : ‖E‖ < (1 / 2 : ℝ) := by
    have hE_smul : E = (-(1 / 3 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [E]
    rw [hE_smul, norm_smul, Real.norm_of_nonpos (by norm_num)]
    have h1_le : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith
  have hsylv : (A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one, Fin.isValue, A_x, B, P, Z, A_Δ, R_Δ, E]
    norm_num
  have hgood_upd : IsRiccatiUpdateSolution A_x B Q R P Z A_Δ (1 / 2) Q_Δ_good R_Δ E := by
    rw [riccatiUpdate_iff_sylvester_repaired hric]
    refine ⟨⟨hsylv, ?_⟩, hE_norm⟩
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_one,
      Fin.isValue, Q, P, A_Δ, Q_Δ_good, E]
    norm_num
  have hgood_ne : -(Q * E) - Q_Δ_good * (1 + E) - A_Δᵀ * P ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_one,
      Fin.isValue, Q, P, A_Δ, Q_Δ_good, E] at h00
    norm_num at h00
  have hbad_eq : -(Q * E) - Q_Δ_bad * (1 + E) - A_Δᵀ * P = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_one,
      Fin.isValue, Q, P, A_Δ, Q_Δ_bad, E]
    norm_num
  have hbad_not_upd : ¬ IsRiccatiUpdateSolution A_x B Q R P Z A_Δ (1 / 2) Q_Δ_bad R_Δ E := by
    rw [riccatiUpdate_iff_sylvester_repaired hric]
    rintro ⟨⟨_, hrep⟩, _⟩
    have h00 := congrFun (congrFun hrep 0) 0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_one,
      Fin.isValue, Q, P, A_Δ, Q_Δ_bad, E] at h00
    norm_num at h00
  have h1_quad : ∀ x : Fin 1 →₀ ℝ,
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j * xj) =
        x 0 * x 0 := by
    intro x
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [Finsupp.sum_fintype]
  have h1_psd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
    ⟨Matrix.isHermitian_one, fun x ↦ by rw [h1_quad]; exact mul_self_nonneg (x 0)⟩
  have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h)
    rw [h1_quad]
    exact mul_self_pos.2 hx0
  refine ⟨A_x, B, Q, R, P, Z, A_Δ, Q_Δ_good, Q_Δ_bad, R_Δ, E, 1 / 2,
    hR_one ▸ h1_pd, hQ_one ▸ h1_psd, hP_one ▸ Matrix.isSymm_one,
    hSDRE, hZ_eq, hric, by norm_num, by norm_num, hE_norm, hsylv,
    hgood_upd, hgood_ne, hbad_eq, hbad_not_upd⟩

end EpsExistsSylvesterSign

end Papers.arxiv_1607_08441
