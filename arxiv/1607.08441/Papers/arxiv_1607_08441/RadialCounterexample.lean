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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1607_08441.Defs
public import Papers.arxiv_1607_08441.GlobalStability
public import Papers.arxiv_1607_08441.LocalStability
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Smooth Radial Counterexample: Vector Field and Trajectory Estimates

This module constructs the smooth (`C^∞`), globally Lipschitz, forward-invariant radial
state-dependent coefficient matrix `radialCounterA` on `ℝ²` (`X₀ = Metric.closedBall 0 1`,
`T = 648`, `K = 3`, `ω = 1 / 4`) and establishes its regularity, Lipschitz continuity, matrix
exponential decay, radial norm bounds, and finite-time exit characterization used in
`DynamicCounterexample` to refute literal Theorem 3.3 and literal Lemma 3.4 (Eq. (17)) of
Benner and Heiland (`arXiv:1607.08441v1`).
-/

public section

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

private lemma antitoneOn_Icc_of_hasDerivWithinAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hf'₀ : ∀ s ∈ Ioo a b, f' s ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun s hs ↦ (hf' s (interior_Icc (a := a) (b := b) ▸ hs)).mono
      (interior_Icc (a := a) (b := b) ▸ Ioo_subset_Icc_self))
    (fun s hs ↦ hf'₀ s (interior_Icc (a := a) (b := b) ▸ hs))

private lemma exp_mul_le_of_hasDerivWithinAt {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Icc a b, ∃ d, HasDerivWithinAt f d (Icc a b) t ∧ d ≤ c * f t) :
    f b ≤ Real.exp (c * (b - a)) * f a := by
  classical
  let g : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * f t
  let d' : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc a b then (hf_deriv t ht).choose else 0
  have hg_cont : ContinuousOn g (Icc a b) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * t)).continuousOn.mul hf_cont
  have hanti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_Icc_of_hasDerivWithinAt
      (f' := fun t ↦ (-c * Real.exp (-c * t)) * f t + Real.exp (-c * t) * d' t)
      hg_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have hd : HasDerivWithinAt f (d' t) (Icc a b) t := by
        dsimp only [d']
        rw [dite_eq_left ht']
        exact (hf_deriv t ht').choose_spec.1
      have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-c * u)) (-c * Real.exp (-c * t))
          (Icc a b) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-c)).exp.hasDerivWithinAt
      exact hexp.mul hd
    · have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have hdc : d' t ≤ c * f t := by
        dsimp only [d']
        rw [dite_eq_left ht']
        exact (hf_deriv t ht').choose_spec.2
      have heq : (-c * Real.exp (-c * t)) * f t + Real.exp (-c * t) * d' t =
          Real.exp (-c * t) * (d' t - c * f t) := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hdc)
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


section RadialCounterexample

private def radialNilpN : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, -1]

private def radialRotJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private noncomputable def radialPertMat : Matrix (Fin 2) (Fin 2) ℝ :=
  -(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (99 / 100 : ℝ) • radialNilpN

private noncomputable def radialDenom (s : ℝ) : ℝ :=
  s * Real.smoothTransition (250 * s - 1) + (1 - Real.smoothTransition (250 * s - 1))

private noncomputable def radialChi (s : ℝ) : ℝ :=
  Real.smoothTransition (12500 * s - 100) * Real.smoothTransition (4 - 2 * s)

/-- Euclidean squared norm `(x 0)^2 + (x 1)^2` on `ℝ²`. -/
def sqNorm2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 + (x 1) ^ 2

/-- Nonnegativity of `sqNorm2`. -/
theorem sqNorm2_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ sqNorm2 x := by
  dsimp only [sqNorm2]; positivity

private def rotRaw (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0, -x 1; x 1, x 0]

/-- Smooth radial state-dependent coefficient matrix on `ℝ²` used for the Theorem 3.3 and
Lemma 3.4 counterexamples. -/
noncomputable def radialCounterA (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (radialChi (sqNorm2 x) / radialDenom (sqNorm2 x)) •
      (rotRaw x * radialPertMat * (rotRaw x).transpose)

/-- Equality `sqNorm2 x = ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sqNorm2_eq_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : sqNorm2 x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sqNorm2]

private lemma radialDenom_pos (s : ℝ) : 0 < radialDenom s := by
  dsimp only [radialDenom]
  set τ : ℝ := Real.smoothTransition (250 * s - 1)
  have hτ0 : 0 ≤ τ := Real.smoothTransition.nonneg _
  have hτ1 : τ ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt (250 * s - 1) 0 with hs | hs
  · have h0 : τ = 0 := Real.smoothTransition.zero_of_nonpos hs
    rw [h0]
    norm_num
  · have hs_pos : 0 < s := by linarith
    rcases le_or_gt s 1 with hs1 | hs1
    · have h1 : s * (1 - τ) ≤ 1 - τ := mul_le_of_le_one_left (sub_nonneg.2 hτ1) hs1
      linarith
    · have h1 : τ ≤ s * τ := le_mul_of_one_le_left hτ0 hs1.le
      linarith

private lemma radialDenom_eq_self {s : ℝ} (hs : 1 / 125 ≤ s) : radialDenom s = s := by
  have h1 : 1 ≤ 250 * s - 1 := by linarith
  simp [radialDenom, Real.smoothTransition.one_of_one_le h1]

private lemma radialChi_nonneg (s : ℝ) : 0 ≤ radialChi s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma radialChi_le_one (s : ℝ) : radialChi s ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

private lemma radialChi_eq_zero_of_le {s : ℝ} (hs : s ≤ 1 / 125) : radialChi s = 0 := by
  have h1 : 12500 * s - 100 ≤ 0 := by linarith
  simp [radialChi, Real.smoothTransition.zero_of_nonpos h1]

private lemma radialChi_eq_zero_of_ge {s : ℝ} (hs : 2 ≤ s) : radialChi s = 0 := by
  have h1 : 4 - 2 * s ≤ 0 := by linarith
  simp [radialChi, Real.smoothTransition.zero_of_nonpos h1]

private lemma radialChi_eq_one {s : ℝ} (hs1 : 101 / 12500 ≤ s) (hs2 : s ≤ 3 / 2) :
    radialChi s = 1 := by
  have h1 : 1 ≤ 12500 * s - 100 := by linarith
  have h2 : 1 ≤ 4 - 2 * s := by linarith
  simp [radialChi, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

private lemma rotRaw_mul_transpose (x : EuclideanSpace ℝ (Fin 2)) :
    rotRaw x * (rotRaw x).transpose = sqNorm2 x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotRaw, sqNorm2] <;> ring

private lemma rotRaw_transpose_mul (x : EuclideanSpace ℝ (Fin 2)) :
    (rotRaw x).transpose * rotRaw x = sqNorm2 x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotRaw, sqNorm2] <;> ring

private lemma rotRaw_poly_eq (x : EuclideanSpace ℝ (Fin 2)) :
    rotRaw x * radialPertMat * (rotRaw x).transpose =
      ((x 0) ^ 2) • radialPertMat +
        (x 0 * x 1) • (radialRotJ * radialPertMat - radialPertMat * radialRotJ) -
        ((x 1) ^ 2) • (radialRotJ * radialPertMat * radialRotJ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      rotRaw, radialRotJ, radialPertMat, radialNilpN, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
     norm_num
     ring)

/-- On the inner disk `sqNorm2 x ≤ 1 / 125`, `radialCounterA x = -(1 / 4) • 1`. -/
theorem radialCounterA_eq_of_sqNorm2_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : sqNorm2 x ≤ 1 / 125) :
    radialCounterA x = -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [radialCounterA, radialChi_eq_zero_of_le hx]

/-- Smoothness (`C^∞`) of `radialCounterA`. -/
theorem contDiff_radialCounterA : ContDiff ℝ (⊤ : ℕ∞) radialCounterA := by
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hsq : ContDiff ℝ (⊤ : ℕ∞) sqNorm2 := (hc0.pow 2).add (hc1.pow 2)
  have hden : ContDiff ℝ (⊤ : ℕ∞) radialDenom := by
    have hτ : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.smoothTransition (250 * s - 1)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact (contDiff_id.mul hτ).add (contDiff_const.sub hτ)
  have hchi : ContDiff ℝ (⊤ : ℕ∞) radialChi :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ radialChi (sqNorm2 x) / radialDenom (sqNorm2 x)) :=
    (hchi.comp hsq).div (hden.comp hsq) fun x ↦ (radialDenom_pos _).ne'
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      rotRaw x * radialPertMat * (rotRaw x).transpose) := by
    simp_rw [rotRaw_poly_eq]
    exact (((hc0.pow 2).smul contDiff_const).add
      ((hc0.mul hc1).smul contDiff_const)).sub ((hc1.pow 2).smul contDiff_const)
  exact contDiff_const.add (hcoeff.smul hpoly)

private lemma radialNilpN_sq : radialNilpN ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, radialNilpN]

private lemma radialNilpN_opNorm_le : ‖radialNilpN‖ ≤ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) radialNilpN x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [mul_pow]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, radialNilpN,
      Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + x 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma radialPertMat_opNorm_le : ‖radialPertMat‖ ≤ 3 := by
  dsimp only [radialPertMat]
  calc ‖-(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (99 / 100 : ℝ) • radialNilpN‖
      ≤ ‖-(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
          ‖(99 / 100 : ℝ) • radialNilpN‖ := norm_add_le _ _
    _ = (3 / 4 : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
          (99 / 100 : ℝ) * ‖radialNilpN‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonpos (by norm_num),
          Real.norm_of_nonneg (by norm_num)]
        ring
    _ ≤ (3 / 4 : ℝ) * 1 + (99 / 100 : ℝ) * 2 := by
        gcongr
        · exact Matrix.l2_opNorm_one_le
        · exact radialNilpN_opNorm_le
    _ ≤ 3 := by norm_num

private lemma exp_smul_nilpN (t : ℝ) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
    NormedSpace.exp (t • radialNilpN) = 1 + t • radialNilpN := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
  dsimp only
  rw [NormedSpace.exp_eq_tsum ℝ]
  have hpow : ∀ k : ℕ, 2 ≤ k → (t • radialNilpN) ^ k = 0 := by
    intro k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, add_comm, pow_add, smul_pow, smul_pow, radialNilpN_sq, smul_zero, mul_zero]
  have hsum : (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (t • radialNilpN) ^ k) =
      ∑ k ∈ Finset.range 2, ((Nat.factorial k : ℝ)⁻¹) • (t • radialNilpN) ^ k :=
    tsum_eq_sum fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [hpow k hk, smul_zero]
  dsimp only
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.factorial]

private lemma exp_smul_one_fin2 (c : ℝ) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
    NormedSpace.exp (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
  dsimp only
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  have hv : NormedSpace.exp (c • (1 : Fin 2 → ℝ)) = Real.exp c • (1 : Fin 2 → ℝ) := by
    ext i
    rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ,
      NormedSpace.exp_eq_tsum ℝ, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have hsum : Summable (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (c • (1 : Fin 2 → ℝ)) ^ k) := by
      have h1 : (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (c • (1 : Fin 2 → ℝ)) ^ k) =
          fun k : ℕ ↦ (c ^ k / (Nat.factorial k : ℝ)) • (1 : Fin 2 → ℝ) := by
        ext k j
        simp [smul_pow, div_eq_inv_mul]
      rw [h1]
      exact (Real.summable_pow_div_factorial c).smul_const (1 : Fin 2 → ℝ)
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).map_tsum hsum
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
      (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (c • (1 : Fin 2 → ℝ)) ^ k) = _
    rw [hproj]
    refine tsum_congr fun k ↦ ?_
    simp [smul_pow]
  change Matrix.diagonal (NormedSpace.exp (c • (1 : Fin 2 → ℝ))) =
    Real.exp c • Matrix.diagonal (1 : Fin 2 → ℝ)
  rw [hv, Matrix.diagonal_smul]

/-- Uniform matrix-exponential decay `‖exp (s • radialCounterA x)‖ ≤ 3 * exp (-s / 4)`. -/
theorem radialCounterA_expBound (x : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
    ‖NormedSpace.exp (s • radialCounterA x)‖ ≤ 3 * Real.exp (-(1 / 4) * s) := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
  dsimp only
  set r2 : ℝ := sqNorm2 x
  rcases le_or_gt r2 (1 / 125) with hr2 | hr2
  · have hA : radialCounterA x = -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [radialCounterA, r2, radialChi_eq_zero_of_le hr2]
    rw [hA, smul_smul, exp_smul_one_fin2, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (s * -(1 / 4 : ℝ)) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
        Real.exp (-(1 / 4 : ℝ) * s) * 1 :=
      mul_le_mul (Real.exp_le_exp.2 (by linarith)) Matrix.l2_opNorm_one_le
        (norm_nonneg _) (Real.exp_pos _).le
    linarith [Real.exp_pos (-(1 / 4 : ℝ) * s)]
  · have hden : radialDenom r2 = r2 := radialDenom_eq_self hr2.le
    have hr2_pos : 0 < r2 := lt_trans (by norm_num) hr2
    set r : ℝ := Real.sqrt r2
    have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
    have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
    set U : Matrix (Fin 2) (Fin 2) ℝ := r⁻¹ • rotRaw x
    have hUUT : U * U.transpose = 1 := by
      dsimp only [U]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, rotRaw_mul_transpose,
        smul_smul, smul_smul]
      have hinv : r⁻¹ * r⁻¹ * r2 = 1 := by
        field_simp [hr_pos.ne']
        exact hr_sq.symm
      rw [hinv, one_smul]
    have hUTU : U.transpose * U = 1 := by
      dsimp only [U]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, rotRaw_transpose_mul,
        smul_smul, smul_smul]
      have hinv : r⁻¹ * r⁻¹ * r2 = 1 := by
        field_simp [hr_pos.ne']
        exact hr_sq.symm
      rw [hinv, one_smul]
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2) ℝ := Matrix.mem_unitaryGroup_iff.2 hUUT
    let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨U, U.transpose, hUUT, hUTU⟩
    set θ : ℝ := radialChi r2
    have hθ0 : 0 ≤ θ := radialChi_nonneg r2
    have hθ1 : θ ≤ 1 := radialChi_le_one r2
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      (-(1 + 3 * θ) / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (99 / 100 * θ : ℝ) • radialNilpN
    have hconj : radialCounterA x = U * B * U.transpose := by
      have hrot_eq : (θ / r2) • (rotRaw x * radialPertMat * (rotRaw x).transpose) =
          θ • (U * radialPertMat * U.transpose) := by
        dsimp only [U]
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul]
        congr 1
        field_simp [hr_pos.ne', hr2_pos.ne']
        rw [hr_sq]
      dsimp only [radialCounterA, B]
      change -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (θ / radialDenom r2) • (rotRaw x * radialPertMat * (rotRaw x).transpose) =
        U * ((-(1 + 3 * θ) / 4 : ℝ) • 1 + (99 / 100 * θ : ℝ) • radialNilpN) * U.transpose
      rw [hden, hrot_eq]
      dsimp only [radialPertMat]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, hUUT, smul_add, smul_smul]
      rw [← add_assoc, ← add_smul]
      congr 1
      · congr 1
        ring
      · congr 1
        ring
    have hsA : s • radialCounterA x = (u : Matrix (Fin 2) (Fin 2) ℝ) * (s • B) *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hconj]
      change s • (U * B * U.transpose) = U * (s • B) * U.transpose
      simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsA, Matrix.exp_units_conj]
    have hconj_norm : ‖(U : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp (s • B) * U.transpose‖ =
        ‖NormedSpace.exp (s • B)‖ := by
      simpa using Matrix.l2_opNorm_unitary_conj ⟨U, hU_mem⟩ (NormedSpace.exp (s • B))
    change ‖U * NormedSpace.exp (s • B) * U.transpose‖ ≤ 3 * Real.exp (-(1 / 4) * s)
    rw [hconj_norm]
    have hcomm : Commute
        ((-(1 + 3 * θ) / 4 * s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((99 / 100 * θ * s : ℝ) • radialNilpN) := by
      simp [Commute, SemiconjBy, smul_smul, mul_comm]
    have hsB : s • B =
        (-(1 + 3 * θ) / 4 * s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (99 / 100 * θ * s : ℝ) • radialNilpN := by
      dsimp only [B]
      rw [smul_add, smul_smul, smul_smul]
      ring_nf
    rw [hsB, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_nilpN, exp_smul_one_fin2]
    have hnorm1 : ‖Real.exp (-(1 + 3 * θ) / 4 * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
        Real.exp (-(1 + 3 * θ) / 4 * s) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le Matrix.l2_opNorm_one_le
    have hnorm2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (99 / 100 * θ * s : ℝ) • radialNilpN‖ ≤
        1 + 2 * (θ * s) := by
      calc ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (99 / 100 * θ * s : ℝ) • radialNilpN‖
          ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖(99 / 100 * θ * s : ℝ) • radialNilpN‖ :=
            norm_add_le _ _
        _ ≤ 1 + (99 / 100 * θ * s) * 2 := by
            gcongr
            · exact Matrix.l2_opNorm_one_le
            · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left radialNilpN_opNorm_le (by positivity)
        _ ≤ 1 + 2 * (θ * s) := by nlinarith [mul_nonneg hθ0 hs.le]
    have hpoly_exp : 1 + 2 * (θ * s) ≤ 3 * Real.exp ((3 / 4 : ℝ) * (θ * s)) := by
      have hle := Real.add_one_le_exp ((3 / 4 : ℝ) * (θ * s))
      linarith [mul_nonneg hθ0 hs.le]
    calc ‖Real.exp (-(1 + 3 * θ) / 4 * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (1 + (99 / 100 * θ * s : ℝ) • radialNilpN)‖
        ≤ ‖Real.exp (-(1 + 3 * θ) / 4 * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ *
            ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (99 / 100 * θ * s : ℝ) • radialNilpN‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ Real.exp (-(1 + 3 * θ) / 4 * s) * (1 + 2 * (θ * s)) := by gcongr
      _ ≤ Real.exp (-(1 + 3 * θ) / 4 * s) * (3 * Real.exp ((3 / 4 : ℝ) * (θ * s))) := by gcongr
      _ = 3 * (Real.exp (-(1 + 3 * θ) / 4 * s) * Real.exp ((3 / 4 : ℝ) * (θ * s))) := by ring
      _ = 3 * Real.exp (-(1 / 4) * s) := by
          rw [← Real.exp_add]
          congr 2
          ring

private lemma radialCounterA_mulVec_eq (x : EuclideanSpace ℝ (Fin 2)) :
    let θ : ℝ := radialChi (sqNorm2 x)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA x) x 0 =
      (-1 / 4 + 24 / 100 * θ) * x 0 - 99 / 100 * θ * x 1) ∧
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA x) x 1 =
      (-1 / 4 + 24 / 100 * θ) * x 1 + 99 / 100 * θ * x 0) := by
  intro θ
  rcases le_or_gt (sqNorm2 x) (1 / 125) with hr2 | hr2
  · have hθ : θ = 0 := radialChi_eq_zero_of_le hr2
    have hθ' : radialChi (sqNorm2 x) = 0 := radialChi_eq_zero_of_le hr2
    simp only [radialCounterA, hθ, hθ', zero_div, zero_smul, add_zero,
      Matrix.toEuclideanCLM_apply_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero,
      ite_false, zero_ne_one]
    constructor <;> ring
  · have hden : radialDenom (sqNorm2 x) = sqNorm2 x := radialDenom_eq_self hr2.le
    have hs_ne : sqNorm2 x ≠ 0 := (lt_trans (by norm_num) hr2).ne'
    have hθ_eq : radialChi (sqNorm2 x) = θ := rfl
    simp only [radialCounterA, hden, hθ_eq, Matrix.toEuclideanCLM_apply_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      ite_true, one_ne_zero, ite_false, zero_ne_one, rotRaw, radialPertMat, radialNilpN,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : x 0 ^ 2 + x 1 ^ 2 = sqNorm2 x := rfl
    constructor
    · field_simp [hs_ne]
      rw [← hsq]
      ring
    · field_simp [hs_ne]
      rw [← hsq]
      ring

/-- Pointwise vector-field bound `‖radialCounterA x * x‖ ≤ ‖x‖`. -/
theorem radialCounterA_field_norm_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA x) x‖ ≤ ‖x‖ := by
  have hmv := radialCounterA_mulVec_eq x
  set θ : ℝ := radialChi (sqNorm2 x)
  have hθ0 : 0 ≤ θ := radialChi_nonneg _
  have hθ1 : θ ≤ 1 := radialChi_le_one _
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA x) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, hmv.1, hmv.2]
    have hid : ((-1 / 4 + 24 / 100 * θ) * x 0 - 99 / 100 * θ * x 1) ^ 2 +
        ((-1 / 4 + 24 / 100 * θ) * x 1 + 99 / 100 * θ * x 0) ^ 2 =
        ((-1 / 4 + 24 / 100 * θ) ^ 2 + (99 / 100 * θ) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    rw [hid]
    have hcoeff : (-1 / 4 + 24 / 100 * θ) ^ 2 + (99 / 100 * θ) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg θ, mul_nonneg hθ0 (sub_nonneg.2 hθ1)]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Operator-norm deviation bound `‖radialCounterA x - (-(1 / 4) • 1)‖ ≤ 3`. -/
theorem radialCounterA_sub_neg_quarter_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖radialCounterA x - (-(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ ≤ 3 := by
  set r2 : ℝ := sqNorm2 x
  rcases le_or_gt r2 (1 / 125) with hr2 | hr2
  · have hA : radialCounterA x = -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [radialCounterA, r2, radialChi_eq_zero_of_le hr2]
    rw [hA, sub_self, norm_zero]
    norm_num
  · have hden : radialDenom r2 = r2 := radialDenom_eq_self hr2.le
    have hr2_pos : 0 < r2 := lt_trans (by norm_num) hr2
    set r : ℝ := Real.sqrt r2
    have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
    have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
    set U : Matrix (Fin 2) (Fin 2) ℝ := r⁻¹ • rotRaw x
    have hUUT : U * U.transpose = 1 := by
      dsimp only [U]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, rotRaw_mul_transpose,
        smul_smul, smul_smul]
      have hinv : r⁻¹ * r⁻¹ * r2 = 1 := by
        field_simp [hr_pos.ne']
        exact hr_sq.symm
      rw [hinv, one_smul]
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2) ℝ := Matrix.mem_unitaryGroup_iff.2 hUUT
    have hdiff : radialCounterA x - (-(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        radialChi r2 • (U * radialPertMat * U.transpose) := by
      dsimp only [radialCounterA, r2]
      rw [add_sub_cancel_left, hden]
      dsimp only [U]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul]
      congr 1
      field_simp [hr_pos.ne', hr2_pos.ne']
      rw [hr_sq]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (radialChi_nonneg r2)]
    have hconj :
        ‖(U : Matrix (Fin 2) (Fin 2) ℝ) * radialPertMat * U.transpose‖ = ‖radialPertMat‖ := by
      simpa using Matrix.l2_opNorm_unitary_conj ⟨U, hU_mem⟩ radialPertMat
    rw [hconj]
    nlinarith [radialChi_nonneg r2, radialChi_le_one r2, radialPertMat_opNorm_le,
      norm_nonneg radialPertMat]

private lemma abs_deriv_smoothTransition_le (u : ℝ) :
    ‖deriv Real.smoothTransition u‖ ≤ 324 := by
  let f : ℝ → ℝ := expNegInvGlue
  let df : ℝ → ℝ := fun v ↦ (v⁻¹) ^ 2 * expNegInvGlue v
  have hdf : ∀ v : ℝ, HasDerivAt f (df v) v := fun v ↦ by
    simpa [f, df] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 v
  have hdf_bound : ∀ v : ℝ, 0 ≤ df v ∧ df v ≤ 2 := by
    intro v
    rcases le_or_gt v 0 with hv | hv
    · simp [df, expNegInvGlue.zero_of_nonpos hv]
    · have hpos : 0 < df v := mul_pos (sq_pos_of_pos (inv_pos.2 hv)) (expNegInvGlue.pos_of_pos hv)
      refine ⟨hpos.le, ?_⟩
      have hglue : expNegInvGlue v = (Real.exp v⁻¹)⁻¹ := by
        simp [expNegInvGlue, not_le.2 hv, Real.exp_neg]
      have hexp := Real.sum_le_exp_of_nonneg (inv_pos.2 hv).le 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp
      simp only [Nat.factorial, Nat.cast_one, div_one, pow_zero, pow_one] at hexp
      have hsq_le : (v⁻¹) ^ 2 ≤ 2 * Real.exp v⁻¹ := by
        linarith [inv_pos.2 hv]
      dsimp only [df]
      rw [hglue]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).2 (by linarith)
  have hf_le_one : ∀ v : ℝ, f v ≤ 1 := by
    intro v
    rcases le_or_gt v 0 with hv | hv
    · simp [f, expNegInvGlue.zero_of_nonpos hv]
    · simp only [f, expNegInvGlue, not_le.2 hv, ite_false]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_pos.2 hv).le)
  have hg_ge : (1 / 9 : ℝ) ≤ f u + f (1 - u) := by
    rcases le_or_gt (1 / 2 : ℝ) u with hu | hu
    · have hu_pos : 0 < u := by linarith
      have hinv : u⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-u⁻¹) := by
        have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have h2 : Real.exp (2 : ℝ) < 9 := by
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          nlinarith [Real.exp_pos 1]
        have hle2 : Real.exp u⁻¹ ≤ Real.exp 2 := Real.exp_le_exp.2 hinv
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
      have hfu : (1 / 9 : ℝ) ≤ f u := by
        simpa [f, expNegInvGlue, not_le.2 hu_pos] using hexp_ge
      linarith [expNegInvGlue.nonneg (1 - u)]
    · have hu_pos : 0 < 1 - u := by linarith
      have hinv : (1 - u)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-(1 - u)⁻¹) := by
        have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have h2 : Real.exp (2 : ℝ) < 9 := by
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          nlinarith [Real.exp_pos 1]
        have hle2 : Real.exp (1 - u)⁻¹ ≤ Real.exp 2 := Real.exp_le_exp.2 hinv
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
      have hfu : (1 / 9 : ℝ) ≤ f (1 - u) := by
        simpa [f, expNegInvGlue, not_le.2 hu_pos] using hexp_ge
      linarith [expNegInvGlue.nonneg u]
  have hf1 : HasDerivAt (fun v : ℝ ↦ f (1 - v)) (-df (1 - u)) u := by
    have hcomp : HasDerivAt (f ∘ fun v : ℝ ↦ 1 - v) (df (1 - u) * (-1)) u :=
      (hdf (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)
    simpa [Function.comp_def] using hcomp
  have hden_pos : 0 < f u + f (1 - u) := Real.smoothTransition.pos_denom u
  have hdiv : HasDerivAt (fun v : ℝ ↦ f v / (f v + f (1 - v)))
      ((df u * (f u + f (1 - u)) - f u * (df u + -df (1 - u))) / (f u + f (1 - u)) ^ 2) u :=
    (hdf u).div ((hdf u).add hf1) hden_pos.ne'
  have hst_eq : Real.smoothTransition = fun v ↦ f v / (f v + f (1 - v)) := rfl
  rw [hst_eq, hdiv.deriv, Real.norm_eq_abs]
  have hnum_eq : df u * (f u + f (1 - u)) - f u * (df u + -df (1 - u)) =
      df u * f (1 - u) + f u * df (1 - u) := by ring
  rw [hnum_eq, abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
  have hnum_le : |df u * f (1 - u) + f u * df (1 - u)| ≤ 4 := by
    have hnn : 0 ≤ df u * f (1 - u) + f u * df (1 - u) := by
      have := expNegInvGlue.nonneg u
      have := expNegInvGlue.nonneg (1 - u)
      have := (hdf_bound u).1
      have := (hdf_bound (1 - u)).1
      positivity
    rw [abs_of_nonneg hnn]
    nlinarith [(hdf_bound u).2, (hdf_bound (1 - u)).2, hf_le_one u, hf_le_one (1 - u),
      expNegInvGlue.nonneg u, expNegInvGlue.nonneg (1 - u), (hdf_bound u).1,
      (hdf_bound (1 - u)).1]
  have hden_sq : (1 / 81 : ℝ) ≤ (f u + f (1 - u)) ^ 2 := by nlinarith
  rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
  nlinarith

/-- Global Lipschitz continuity of `radialCounterA` with constant `10 ^ 16`. -/
theorem radialCounterA_lipschitz :
    LipschitzWith (10 ^ 16 : NNReal) radialCounterA := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hxy : 1 ≤ ‖x - y‖
  · have hdiff : ‖radialCounterA x - radialCounterA y‖ ≤ 6 := by
      have hsplit : radialCounterA x - radialCounterA y =
          (radialCounterA x - (-(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) -
            (radialCounterA y - (-(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
        abel
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by
        linarith [radialCounterA_sub_neg_quarter_le x, radialCounterA_sub_neg_quarter_le y])
    have hcoe : ((10 ^ 16 : NNReal) : ℝ) = (10 ^ 16 : ℝ) := by norm_num
    rw [hcoe]
    nlinarith
  · rw [not_le] at hxy
    by_cases hx3 : 3 ≤ ‖x‖
    · have hy2 : 2 ≤ ‖y‖ := by
        have : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
        linarith
      have hx_sq : 2 ≤ sqNorm2 x := by
        rw [sqNorm2_eq_norm_sq]
        nlinarith
      have hy_sq : 2 ≤ sqNorm2 y := by
        rw [sqNorm2_eq_norm_sq]
        nlinarith
      have hAx : radialCounterA x = -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [radialCounterA, radialChi_eq_zero_of_ge hx_sq]
      have hAy : radialCounterA y = -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [radialCounterA, radialChi_eq_zero_of_ge hy_sq]
      rw [hAx, hAy, sub_self, norm_zero]
      positivity
    · rw [not_le] at hx3
      have hy4 : ‖y‖ ≤ 4 := by
        have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
          simpa [add_sub_cancel] using norm_add_le x (y - x)
        rw [norm_sub_rev] at this
        linarith
      have hx4 : ‖x‖ ≤ 4 := by linarith
      let q : ℝ → ℝ := fun s ↦ radialChi s / radialDenom s
      have hst_diff : Differentiable ℝ Real.smoothTransition :=
        (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
      have hq_diff : Differentiable ℝ q := by
        have hden : Differentiable ℝ radialDenom := by
          have hτ : Differentiable ℝ (fun s : ℝ ↦ Real.smoothTransition (250 * s - 1)) :=
            hst_diff.comp ((differentiable_id.const_mul 250).sub_const 1)
          exact (differentiable_id.mul hτ).add ((differentiable_const 1).sub hτ)
        have hchi : Differentiable ℝ radialChi :=
          (hst_diff.comp ((differentiable_id.const_mul 12500).sub_const 100)).mul
            (hst_diff.comp ((differentiable_const 4).sub (differentiable_id.const_mul 2)))
        exact hchi.div hden fun s ↦ (radialDenom_pos s).ne'
      have hq_deriv_bound : ∀ s : ℝ, ‖deriv q s‖ ≤ 7 * 10 ^ 11 := by
        intro s
        rcases le_or_gt s (1 / 125) with hs1 | hs1
        · by_cases hs_lt : s < 1 / 125
          · have hev : q =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
              filter_upwards [gt_mem_nhds hs_lt] with u hu
              simp [q, radialChi_eq_zero_of_le hu.le]
            rw [hev.deriv_eq, deriv_const, norm_zero]
            norm_num
          · have hs_eq : s = 1 / 125 := le_antisymm hs1 (not_lt.1 hs_lt)
            subst hs_eq
            have hderiv0 : deriv q (1 / 125) = 0 := by
              have hwithin : HasDerivWithinAt q 0 (Iic (1 / 125)) (1 / 125) :=
                (hasDerivWithinAt_const (1 / 125) (Iic (1 / 125)) (0 : ℝ)).congr
                  (fun u hu ↦ by dsimp only [q]; rw [radialChi_eq_zero_of_le hu, zero_div])
                  (by dsimp only [q]; rw [radialChi_eq_zero_of_le le_rfl, zero_div])
              have heq := (uniqueDiffOn_Iic (1 / 125) (1 / 125) le_rfl).eq
                ((hq_diff (1 / 125)).hasDerivAt.hasDerivWithinAt (s := Iic (1 / 125))) hwithin
              simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
            rw [hderiv0, norm_zero]
            norm_num
        · rcases le_or_gt 2 s with hs2 | hs2
          · by_cases hs_gt : 2 < s
            · have hev : q =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
                filter_upwards [lt_mem_nhds hs_gt] with u hu
                simp [q, radialChi_eq_zero_of_ge hu.le]
              rw [hev.deriv_eq, deriv_const, norm_zero]
              norm_num
            · have hs_eq : s = 2 := le_antisymm (not_lt.1 hs_gt) hs2
              subst hs_eq
              have hderiv0 : deriv q 2 = 0 := by
                have hwithin : HasDerivWithinAt q 0 (Ici (2 : ℝ)) 2 :=
                  (hasDerivWithinAt_const (2 : ℝ) (Ici (2 : ℝ)) (0 : ℝ)).congr
                    (fun u hu ↦ by dsimp only [q]; rw [radialChi_eq_zero_of_ge hu, zero_div])
                    (by dsimp only [q]; rw [radialChi_eq_zero_of_ge le_rfl, zero_div])
                have heq := (uniqueDiffOn_Ici (2 : ℝ) 2 le_rfl).eq
                  ((hq_diff 2).hasDerivAt.hasDerivWithinAt (s := Ici (2 : ℝ))) hwithin
                simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
              rw [hderiv0, norm_zero]
              norm_num
          · have hev : q =ᶠ[𝓝 s] fun u ↦ radialChi u / u := by
              filter_upwards [lt_mem_nhds hs1] with u hu
              simp [q, radialDenom_eq_self hu.le]
            rw [hev.deriv_eq]
            have hd1 : HasDerivAt (fun u : ℝ ↦ Real.smoothTransition (12500 * u - 100))
                (deriv Real.smoothTransition (12500 * s - 100) * 12500) s :=
              (hst_diff _).hasDerivAt.comp s
                (by simpa using ((hasDerivAt_id s).const_mul 12500).sub_const 100)
            have hd2 : HasDerivAt (fun u : ℝ ↦ Real.smoothTransition (4 - 2 * u))
                (deriv Real.smoothTransition (4 - 2 * s) * (-2)) s :=
              (hst_diff _).hasDerivAt.comp s
                (by simpa using ((hasDerivAt_id s).const_mul 2).const_sub 4)
            have hd_chi : HasDerivAt radialChi
                ((deriv Real.smoothTransition (12500 * s - 100) * 12500) *
                  Real.smoothTransition (4 - 2 * s) +
                  Real.smoothTransition (12500 * s - 100) *
                    (deriv Real.smoothTransition (4 - 2 * s) * (-2))) s :=
              hd1.mul hd2
            have hs_ne : s ≠ 0 := (lt_trans (by norm_num) hs1).ne'
            have hd_div : HasDerivAt (fun u ↦ radialChi u / u)
                ((((deriv Real.smoothTransition (12500 * s - 100) * 12500) *
                  Real.smoothTransition (4 - 2 * s) +
                  Real.smoothTransition (12500 * s - 100) *
                    (deriv Real.smoothTransition (4 - 2 * s) * (-2))) * s -
                  radialChi s * 1) / s ^ 2) s :=
              hd_chi.div (hasDerivAt_id s) hs_ne
            rw [hd_div.deriv, Real.norm_eq_abs, abs_div,
              abs_of_pos (sq_pos_of_pos (lt_trans (by norm_num) hs1))]
            have hb1 := abs_deriv_smoothTransition_le (12500 * s - 100)
            have hb2 := abs_deriv_smoothTransition_le (4 - 2 * s)
            rw [Real.norm_eq_abs] at hb1 hb2
            have hchi_deriv_le : |deriv radialChi s| ≤ 5 * 10 ^ 6 := by
              rw [hd_chi.deriv]
              calc |(deriv Real.smoothTransition (12500 * s - 100) * 12500) *
                      Real.smoothTransition (4 - 2 * s) +
                      Real.smoothTransition (12500 * s - 100) *
                      (deriv Real.smoothTransition (4 - 2 * s) * (-2))|
                  ≤ |deriv Real.smoothTransition (12500 * s - 100) * 12500 *
                      Real.smoothTransition (4 - 2 * s)| +
                    |Real.smoothTransition (12500 * s - 100) *
                      (deriv Real.smoothTransition (4 - 2 * s) * (-2))| := abs_add_le _ _
                _ ≤ (324 * 12500) * 1 + 1 * (324 * 2) := by
                    rw [abs_mul, abs_mul, abs_mul, abs_mul,
                      abs_of_nonneg (Real.smoothTransition.nonneg _),
                      abs_of_nonneg (Real.smoothTransition.nonneg _)]
                    norm_num
                    nlinarith [Real.smoothTransition.le_one (4 - 2 * s),
                      Real.smoothTransition.le_one (12500 * s - 100),
                      Real.smoothTransition.nonneg (4 - 2 * s),
                      Real.smoothTransition.nonneg (12500 * s - 100)]
                _ ≤ 5 * 10 ^ 6 := by norm_num
            have hnum_le : |((deriv Real.smoothTransition (12500 * s - 100) * 12500) *
                  Real.smoothTransition (4 - 2 * s) +
                  Real.smoothTransition (12500 * s - 100) *
                  (deriv Real.smoothTransition (4 - 2 * s) * (-2))) * s -
                  radialChi s * 1| ≤ 5 * 10 ^ 6 * 2 + 1 := by
              rw [← hd_chi.deriv, mul_one]
              calc |deriv radialChi s * s - radialChi s|
                  ≤ |deriv radialChi s * s| + |radialChi s| := abs_sub _ _
                _ = |deriv radialChi s| * |s| + |radialChi s| := by rw [abs_mul]
                _ ≤ (5 * 10 ^ 6) * 2 + 1 := by
                    rw [abs_of_pos (lt_trans (by norm_num) hs1),
                      abs_of_nonneg (radialChi_nonneg s)]
                    nlinarith [radialChi_le_one s]
            have hs_sq_ge : (1 / 125 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
            rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
            nlinarith
      have hq_lip : |q (sqNorm2 x) - q (sqNorm2 y)| ≤ 7 * 10 ^ 11 * |sqNorm2 x - sqNorm2 y| := by
        simpa [Real.norm_eq_abs] using
          convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hq_diff z)
            (fun z _ ↦ hq_deriv_bound z) (mem_univ (sqNorm2 y)) (mem_univ (sqNorm2 x))
      have hx0 : |x 0| ≤ 4 := (PiLp.norm_apply_le x 0).trans hx4
      have hx1 : |x 1| ≤ 4 := (PiLp.norm_apply_le x 1).trans hx4
      have hy0 : |y 0| ≤ 4 := (PiLp.norm_apply_le y 0).trans hy4
      have hy1 : |y 1| ≤ 4 := (PiLp.norm_apply_le y 1).trans hy4
      have hdx0 : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa using PiLp.norm_apply_le (x - y) 0
      have hdx1 : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa using PiLp.norm_apply_le (x - y) 1
      have hsq_lip : |sqNorm2 x - sqNorm2 y| ≤ 16 * ‖x - y‖ := by
        have hsub : sqNorm2 x - sqNorm2 y =
            (x 0 - y 0) * (x 0 + y 0) + (x 1 - y 1) * (x 1 + y 1) := by
          simp only [sqNorm2]
          ring
        rw [hsub]
        calc |(x 0 - y 0) * (x 0 + y 0) + (x 1 - y 1) * (x 1 + y 1)|
            ≤ |(x 0 - y 0) * (x 0 + y 0)| + |(x 1 - y 1) * (x 1 + y 1)| := abs_add_le _ _
          _ = |x 0 - y 0| * |x 0 + y 0| + |x 1 - y 1| * |x 1 + y 1| := by rw [abs_mul, abs_mul]
          _ ≤ ‖x - y‖ * 8 + ‖x - y‖ * 8 := by
              gcongr
              · exact (abs_add_le _ _).trans (by linarith)
              · exact (abs_add_le _ _).trans (by linarith)
          _ = 16 * ‖x - y‖ := by ring
      let P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
        fun z ↦ rotRaw z * radialPertMat * (rotRaw z).transpose
      have hJ_op : ‖radialRotJ‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) radialRotJ z‖ ^ 2 ≤ (1 * ‖z‖) ^ 2 := by
          rw [mul_pow]
          simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, radialRotJ,
            Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
      have hJP_op : ‖radialRotJ * radialPertMat - radialPertMat * radialRotJ‖ ≤ 6 := by
        calc ‖radialRotJ * radialPertMat - radialPertMat * radialRotJ‖
            ≤ ‖radialRotJ * radialPertMat‖ + ‖radialPertMat * radialRotJ‖ := norm_sub_le _ _
          _ ≤ ‖radialRotJ‖ * ‖radialPertMat‖ + ‖radialPertMat‖ * ‖radialRotJ‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ ≤ 1 * 3 + 3 * 1 := by
              nlinarith [hJ_op, norm_nonneg radialRotJ, radialPertMat_opNorm_le,
                norm_nonneg radialPertMat]
          _ = 6 := by norm_num
      have hJPJ_op : ‖radialRotJ * radialPertMat * radialRotJ‖ ≤ 3 := by
        calc ‖radialRotJ * radialPertMat * radialRotJ‖
            ≤ ‖radialRotJ * radialPertMat‖ * ‖radialRotJ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖radialRotJ‖ * ‖radialPertMat‖) * ‖radialRotJ‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (1 * 3) * 1 :=
              mul_le_mul
                (mul_le_mul hJ_op radialPertMat_opNorm_le (norm_nonneg _) zero_le_one)
                hJ_op (norm_nonneg _) (by norm_num)
          _ = 3 := by norm_num
      have hPx_op : ‖P x‖ ≤ 200 := by
        dsimp only [P]
        rw [rotRaw_poly_eq]
        calc ‖((x 0) ^ 2) • radialPertMat +
              (x 0 * x 1) • (radialRotJ * radialPertMat - radialPertMat * radialRotJ) -
              ((x 1) ^ 2) • (radialRotJ * radialPertMat * radialRotJ)‖
            ≤ ‖((x 0) ^ 2) • radialPertMat‖ +
              ‖(x 0 * x 1) • (radialRotJ * radialPertMat - radialPertMat * radialRotJ)‖ +
              ‖((x 1) ^ 2) • (radialRotJ * radialPertMat * radialRotJ)‖ := by
                linarith [norm_sub_le (((x 0) ^ 2) • radialPertMat +
                  (x 0 * x 1) • (radialRotJ * radialPertMat - radialPertMat * radialRotJ))
                  (((x 1) ^ 2) • (radialRotJ * radialPertMat * radialRotJ)),
                  norm_add_le (((x 0) ^ 2) • radialPertMat)
                  ((x 0 * x 1) • (radialRotJ * radialPertMat - radialPertMat * radialRotJ))]
          _ = (x 0) ^ 2 * ‖radialPertMat‖ +
              |x 0 * x 1| * ‖radialRotJ * radialPertMat - radialPertMat * radialRotJ‖ +
              (x 1) ^ 2 * ‖radialRotJ * radialPertMat * radialRotJ‖ := by
                rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
                  Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ 16 * 3 + 16 * 6 + 16 * 3 := by
              have hx0_sq : x 0 ^ 2 ≤ 16 := by nlinarith [abs_le.1 hx0]
              have hx1_sq : x 1 ^ 2 ≤ 16 := by nlinarith [abs_le.1 hx1]
              have hx01 : |x 0 * x 1| ≤ 16 := by
                rw [abs_mul]
                nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
              nlinarith [hx0_sq, hx1_sq, hx01, sq_nonneg (x 0), sq_nonneg (x 1),
                abs_nonneg (x 0 * x 1), radialPertMat_opNorm_le, norm_nonneg radialPertMat,
                hJP_op, norm_nonneg (radialRotJ * radialPertMat - radialPertMat * radialRotJ),
                hJPJ_op, norm_nonneg (radialRotJ * radialPertMat * radialRotJ)]
          _ ≤ 200 := by norm_num
      have hP_lip : ‖P x - P y‖ ≤ 100 * ‖x - y‖ := by
        set Mcomm := radialRotJ * radialPertMat - radialPertMat * radialRotJ
        have hdiffP : P x - P y =
            (x 0 ^ 2 - y 0 ^ 2) • radialPertMat +
              (x 0 * x 1 - y 0 * y 1) • Mcomm -
              (x 1 ^ 2 - y 1 ^ 2) • (radialRotJ * radialPertMat * radialRotJ) := by
          dsimp only [P, Mcomm]
          rw [rotRaw_poly_eq x, rotRaw_poly_eq y]
          simp only [sub_smul]
          abel
        rw [hdiffP]
        have hdx0_sq : |x 0 ^ 2 - y 0 ^ 2| ≤ 8 * ‖x - y‖ := by
          rw [show x 0 ^ 2 - y 0 ^ 2 = (x 0 - y 0) * (x 0 + y 0) by ring, abs_mul]
          calc |x 0 - y 0| * |x 0 + y 0| ≤ ‖x - y‖ * 8 := by
                gcongr; exact (abs_add_le _ _).trans (by linarith)
            _ = 8 * ‖x - y‖ := by ring
        have hdx1_sq : |x 1 ^ 2 - y 1 ^ 2| ≤ 8 * ‖x - y‖ := by
          rw [show x 1 ^ 2 - y 1 ^ 2 = (x 1 - y 1) * (x 1 + y 1) by ring, abs_mul]
          calc |x 1 - y 1| * |x 1 + y 1| ≤ ‖x - y‖ * 8 := by
                gcongr; exact (abs_add_le _ _).trans (by linarith)
            _ = 8 * ‖x - y‖ := by ring
        have hdx01 : |x 0 * x 1 - y 0 * y 1| ≤ 8 * ‖x - y‖ := by
          rw [show x 0 * x 1 - y 0 * y 1 = (x 0 - y 0) * x 1 + y 0 * (x 1 - y 1) by ring]
          calc |(x 0 - y 0) * x 1 + y 0 * (x 1 - y 1)|
              ≤ |(x 0 - y 0) * x 1| + |y 0 * (x 1 - y 1)| := abs_add_le _ _
            _ = |x 0 - y 0| * |x 1| + |y 0| * |x 1 - y 1| := by rw [abs_mul, abs_mul]
            _ ≤ ‖x - y‖ * 4 + 4 * ‖x - y‖ := by gcongr
            _ = 8 * ‖x - y‖ := by ring
        calc ‖(x 0 ^ 2 - y 0 ^ 2) • radialPertMat +
              (x 0 * x 1 - y 0 * y 1) • Mcomm -
              (x 1 ^ 2 - y 1 ^ 2) • (radialRotJ * radialPertMat * radialRotJ)‖
            ≤ ‖(x 0 ^ 2 - y 0 ^ 2) • radialPertMat‖ +
                ‖(x 0 * x 1 - y 0 * y 1) • Mcomm‖ +
                ‖(x 1 ^ 2 - y 1 ^ 2) • (radialRotJ * radialPertMat * radialRotJ)‖ := by
                have h1 := norm_sub_le ((x 0 ^ 2 - y 0 ^ 2) • radialPertMat +
                  (x 0 * x 1 - y 0 * y 1) • Mcomm)
                  ((x 1 ^ 2 - y 1 ^ 2) • (radialRotJ * radialPertMat * radialRotJ))
                have h2 := norm_add_le ((x 0 ^ 2 - y 0 ^ 2) • radialPertMat)
                  ((x 0 * x 1 - y 0 * y 1) • Mcomm)
                linarith
          _ = |x 0 ^ 2 - y 0 ^ 2| * ‖radialPertMat‖ +
              |x 0 * x 1 - y 0 * y 1| * ‖Mcomm‖ +
              |x 1 ^ 2 - y 1 ^ 2| * ‖radialRotJ * radialPertMat * radialRotJ‖ := by
                simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ (8 * ‖x - y‖) * 3 + (8 * ‖x - y‖) * 6 + (8 * ‖x - y‖) * 3 := by
              nlinarith [hdx0_sq, hdx1_sq, hdx01, abs_nonneg (x 0 ^ 2 - y 0 ^ 2),
                abs_nonneg (x 1 ^ 2 - y 1 ^ 2), abs_nonneg (x 0 * x 1 - y 0 * y 1),
                radialPertMat_opNorm_le, norm_nonneg radialPertMat,
                hJP_op, norm_nonneg (radialRotJ * radialPertMat - radialPertMat * radialRotJ),
                hJPJ_op, norm_nonneg (radialRotJ * radialPertMat * radialRotJ)]
          _ ≤ 100 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
      have hqy_le : |q (sqNorm2 y)| ≤ 250 := by
        rcases le_or_gt (sqNorm2 y) (1 / 125) with hy125 | hy125
        · simp [q, radialChi_eq_zero_of_le hy125]
        · dsimp only [q]
          rw [radialDenom_eq_self hy125.le, abs_div,
            abs_of_nonneg (radialChi_nonneg _), abs_of_pos (by linarith)]
          rw [div_le_iff₀ (by linarith)]
          nlinarith [radialChi_le_one (sqNorm2 y)]
      have hA_split : radialCounterA x - radialCounterA y =
          (q (sqNorm2 x) - q (sqNorm2 y)) • P x + q (sqNorm2 y) • (P x - P y) := by
        simp only [radialCounterA, q, P]
        rw [add_sub_add_left_eq_sub, sub_smul, smul_sub]
        abel
      rw [hA_split]
      have hcoe : ((10 ^ 16 : NNReal) : ℝ) = (10 ^ 16 : ℝ) := by norm_num
      rw [hcoe]
      calc ‖(q (sqNorm2 x) - q (sqNorm2 y)) • P x + q (sqNorm2 y) • (P x - P y)‖
          ≤ ‖(q (sqNorm2 x) - q (sqNorm2 y)) • P x‖ + ‖q (sqNorm2 y) • (P x - P y)‖ :=
            norm_add_le _ _
        _ = |q (sqNorm2 x) - q (sqNorm2 y)| * ‖P x‖ + |q (sqNorm2 y)| * ‖P x - P y‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ (7 * 10 ^ 11 * (16 * ‖x - y‖)) * 200 + 250 * (100 * ‖x - y‖) := by
            gcongr
            exact hq_lip.trans (mul_le_mul_of_nonneg_left hsq_lip (by positivity))
        _ ≤ 10 ^ 16 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]

private lemma radialSol_sqNorm_hasDerivWithinAt {T : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : IsSDCSolIcc radialCounterA T ξ) :
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s ↦ sqNorm2 (ξ s))
        (2 * (-1 / 4 + 24 / 100 * radialChi (sqNorm2 (ξ t))) * sqNorm2 (ξ t)) (Icc 0 T) t := by
  intro t ht
  obtain ⟨_, hξ_deriv⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have h0 : HasDerivWithinAt (fun s ↦ ξ s 0)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA (ξ t)) (ξ t) 0) (Icc 0 T) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
      (hξ_deriv t ht)
  have h1 : HasDerivWithinAt (fun s ↦ ξ s 1)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA (ξ t)) (ξ t) 1) (Icc 0 T) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
      (hξ_deriv t ht)
  have hsum : HasDerivWithinAt (fun s ↦ ξ s 0 ^ 2 + ξ s 1 ^ 2)
      (2 * ξ t 0 * Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA (ξ t)) (ξ t) 0 +
        2 * ξ t 1 * Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCounterA (ξ t)) (ξ t) 1) (Icc 0 T) t := by
    convert (h0.pow 2).add (h1.pow 2) using 1
    ring
  have hmv := radialCounterA_mulVec_eq (ξ t)
  have hfun : (fun s ↦ sqNorm2 (ξ s)) = fun s ↦ ξ s 0 ^ 2 + ξ s 1 ^ 2 := rfl
  rw [hfun]
  convert hsum using 1
  rw [hmv.1, hmv.2]
  simp only [sqNorm2]
  ring

/-- Upper radial squared-norm bound along solutions of `radialCounterA`. -/
theorem radialSol_sqNorm_upper {T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : IsSDCSolIcc radialCounterA T ξ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ T) :
    sqNorm2 (ξ t₂) ≤ Real.exp (-(1 / 50) * (t₂ - t₁)) * sqNorm2 (ξ t₁) := by
  obtain ⟨hξ_cont, _⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁ ht₂
  refine exp_mul_le_of_hasDerivWithinAt (f := fun s ↦ sqNorm2 (ξ s)) (c := -(1 / 50))
    h12 ?_ fun t ht ↦ ?_
  · have h0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
    have h1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
    exact (h0.add h1).mono hsub
  · refine ⟨_, (radialSol_sqNorm_hasDerivWithinAt hξ t (hsub ht)).mono hsub, ?_⟩
    have hχ : radialChi (sqNorm2 (ξ t)) ≤ 1 := radialChi_le_one _
    have hr2 : 0 ≤ sqNorm2 (ξ t) := sqNorm2_nonneg _
    nlinarith

private lemma radialSol_sqNorm_lower {T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : IsSDCSolIcc radialCounterA T ξ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ T) :
    Real.exp (-(1 / 2) * (t₂ - t₁)) * sqNorm2 (ξ t₁) ≤ sqNorm2 (ξ t₂) := by
  obtain ⟨hξ_cont, _⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁ ht₂
  refine exp_mul_le_symm_of_hasDerivWithinAt (f := fun s ↦ sqNorm2 (ξ s)) (c := -(1 / 2))
    h12 ?_ fun t ht ↦ ?_
  · have h0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
    have h1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
    exact (h0.add h1).mono hsub
  · refine ⟨_, (radialSol_sqNorm_hasDerivWithinAt hξ t (hsub ht)).mono hsub, ?_⟩
    have hχ : 0 ≤ radialChi (sqNorm2 (ξ t)) := radialChi_nonneg _
    have hr2 : 0 ≤ sqNorm2 (ξ t) := sqNorm2_nonneg _
    nlinarith

/-- Upper Euclidean norm bound along solutions of `radialCounterA`. -/
theorem radialSol_norm_upper {T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : IsSDCSolIcc radialCounterA T ξ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ T) :
    ‖ξ t₂‖ ≤ Real.exp (-(1 / 100) * (t₂ - t₁)) * ‖ξ t₁‖ := by
  have hsq := radialSol_sqNorm_upper hξ ht₁ h12 ht₂
  rw [sqNorm2_eq_norm_sq, sqNorm2_eq_norm_sq] at hsq
  have hsq' : ‖ξ t₂‖ ^ 2 ≤ (Real.exp (-(1 / 100) * (t₂ - t₁)) * ‖ξ t₁‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    convert hsq using 3
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq'

/-- Lower Euclidean norm bound along solutions of `radialCounterA`. -/
theorem radialSol_norm_lower {T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : IsSDCSolIcc radialCounterA T ξ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ T) :
    Real.exp (-(1 / 4) * (t₂ - t₁)) * ‖ξ t₁‖ ≤ ‖ξ t₂‖ := by
  have hsq := radialSol_sqNorm_lower hξ ht₁ h12 ht₂
  rw [sqNorm2_eq_norm_sq, sqNorm2_eq_norm_sq] at hsq
  have hsq' : (Real.exp (-(1 / 4) * (t₂ - t₁)) * ‖ξ t₁‖) ^ 2 ≤ ‖ξ t₂‖ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    convert hsq using 3
    ring
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq'

/-- Exact inner-disk squared-norm decay `exp (-(1 / 2) * (t₂ - t₁)) * sqNorm2 (ξ t₁)`. -/
theorem radialSol_sqNorm_eq_of_le {T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : IsSDCSolIcc radialCounterA T ξ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ T) (hsmall : sqNorm2 (ξ t₁) ≤ 1 / 125) :
    sqNorm2 (ξ t₂) = Real.exp (-(1 / 2) * (t₂ - t₁)) * sqNorm2 (ξ t₁) := by
  obtain ⟨hξ_cont, _⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁ ht₂
  have hle : sqNorm2 (ξ t₂) ≤ Real.exp (-(1 / 2) * (t₂ - t₁)) * sqNorm2 (ξ t₁) := by
    refine exp_mul_le_of_hasDerivWithinAt (f := fun s ↦ sqNorm2 (ξ s)) (c := -(1 / 2))
      h12 ?_ fun t ht ↦ ?_
    · have h0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
      have h1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
      exact (h0.add h1).mono hsub
    · refine ⟨_, (radialSol_sqNorm_hasDerivWithinAt hξ t (hsub ht)).mono hsub, ?_⟩
      have ht_le : sqNorm2 (ξ t) ≤ 1 / 125 := by
        calc sqNorm2 (ξ t) ≤ Real.exp (-(1 / 50) * (t - t₁)) * sqNorm2 (ξ t₁) :=
              radialSol_sqNorm_upper hξ ht₁ ht.1 (ht.2.trans ht₂)
          _ ≤ 1 * (1 / 125) :=
              mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [ht.1])) hsmall
                (sqNorm2_nonneg _) zero_le_one
          _ = 1 / 125 := one_mul _
      rw [radialChi_eq_zero_of_le ht_le, mul_zero, add_zero]
      linarith
  exact le_antisymm hle (radialSol_sqNorm_lower hξ ht₁ h12 ht₂)

/-- Exact outer-annulus squared-norm decay `exp (-(1 / 50) * t₁) * sqNorm2 (ξ 0)`. -/
theorem radialSol_sqNorm_eq_of_ge {T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : IsSDCSolIcc radialCounterA T ξ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    (h0_le : sqNorm2 (ξ 0) ≤ 1)
    (hge : ∀ t ∈ Icc (0 : ℝ) t₁, 101 / 12500 ≤ sqNorm2 (ξ t)) :
    sqNorm2 (ξ t₁) = Real.exp (-(1 / 50) * t₁) * sqNorm2 (ξ 0) := by
  obtain ⟨hξ_cont, _⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₁T
  have hge' : Real.exp (-(1 / 50) * t₁) * sqNorm2 (ξ 0) ≤ sqNorm2 (ξ t₁) := by
    have h := exp_mul_le_symm_of_hasDerivWithinAt (f := fun s ↦ sqNorm2 (ξ s))
      (c := -(1 / 50)) ht₁ ?_ fun t ht ↦ ?_
    · simpa using h
    · have h0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
      have h1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2
      exact (h0.add h1).mono hsub
    · refine ⟨_, (radialSol_sqNorm_hasDerivWithinAt hξ t (hsub ht)).mono hsub, ?_⟩
      have ht_le : sqNorm2 (ξ t) ≤ 3 / 2 := by
        calc sqNorm2 (ξ t) ≤ Real.exp (-(1 / 50) * (t - 0)) * sqNorm2 (ξ 0) :=
              radialSol_sqNorm_upper hξ le_rfl ht.1 (ht.2.trans ht₁T)
          _ ≤ 1 * 1 :=
              mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [ht.1])) h0_le
                (sqNorm2_nonneg _) zero_le_one
          _ ≤ 3 / 2 := by norm_num
      rw [radialChi_eq_one (hge t ht) ht_le]
      linarith
  exact le_antisymm (by simpa using radialSol_sqNorm_upper hξ le_rfl ht₁ ht₁T) hge'

/-- Finite-time entry into `{x | sqNorm2 x ≤ 101 / 12500}` by `t = 243` for `‖ξ 0‖ ≤ 1`. -/
theorem radialSol_exists_exit
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : IsSDCSolIcc radialCounterA 648 ξ)
    (h0_sq : sqNorm2 (ξ 0) ≤ 1) :
    ∃ t_exit ∈ Icc (0 : ℝ) 243,
      sqNorm2 (ξ t_exit) ≤ 101 / 12500 ∧
      (t_exit = 0 ∨ ∀ t ∈ Icc (0 : ℝ) t_exit, 101 / 12500 ≤ sqNorm2 (ξ t)) := by
  obtain ⟨hξ_cont, _⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have hξ_cont : ContinuousOn (fun s ↦ sqNorm2 (ξ s)) (Icc 0 648) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hξ_cont).pow 2)
  have h243_lt : sqNorm2 (ξ 243) < 1 / 125 := by
    have hup := radialSol_sqNorm_upper hξ le_rfl (by norm_num : (0 : ℝ) ≤ 243)
      (by norm_num : (243 : ℝ) ≤ 648)
    have hexp_lt : Real.exp (-(1 / 50 : ℝ) * (243 - 0)) < 1 / 125 := by
      rw [show -(1 / 50 : ℝ) * (243 - 0) = -(243 / 50 : ℝ) by ring, Real.exp_neg]
      refine inv_lt_of_inv_lt₀ (by norm_num) ?_
      refine (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 50 ≠ 0)).1 ?_
      rw [← Real.exp_nat_mul]
      have h1 : (2.7182818283 : ℝ) ^ 243 < Real.exp 243 := by
        rw [show (243 : ℝ) = (243 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
      have h2 : ((1 / 125 : ℝ)⁻¹) ^ 50 < (2.7182818283 : ℝ) ^ 243 := by norm_num
      linarith
    have hexp_nn : 0 ≤ Real.exp (-(1 / 50 : ℝ) * (243 - 0)) := (Real.exp_pos _).le
    calc sqNorm2 (ξ 243) ≤ Real.exp (-(1 / 50) * (243 - 0)) * sqNorm2 (ξ 0) := hup
      _ ≤ Real.exp (-(1 / 50) * (243 - 0)) * 1 :=
          mul_le_mul_of_nonneg_left h0_sq hexp_nn
      _ = Real.exp (-(1 / 50) * (243 - 0)) := mul_one _
      _ < 1 / 125 := hexp_lt
  rcases le_or_gt (sqNorm2 (ξ 0)) (101 / 12500) with h0_le | h0_gt
  · exact ⟨0, ⟨le_rfl, by norm_num⟩, h0_le, Or.inl rfl⟩
  · let S : Set ℝ := { t ∈ Icc (0 : ℝ) 243 | sqNorm2 (ξ t) ≤ 101 / 12500 }
    have hS_ne : S.Nonempty := ⟨243, ⟨by norm_num, le_rfl⟩, by linarith⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_exit : ℝ := sInf S
    have ht_nn : 0 ≤ t_exit := le_csInf hS_ne fun t ht ↦ ht.1.1
    have ht_le : t_exit ≤ 243 := csInf_le hS_bdd ⟨⟨by norm_num, le_rfl⟩, by linarith⟩
    have ht_mem_S : t_exit ∈ S := by
      have hS_closed : IsClosed S := by
        have hpre : S = (Icc (0 : ℝ) 243) ∩
            ((Icc (0 : ℝ) 648) ∩ ((fun t ↦ sqNorm2 (ξ t)) ⁻¹' Iic (101 / 12500))) := by
          ext t
          simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
          constructor
          · rintro ⟨⟨h0, h243⟩, hsq⟩
            exact ⟨⟨h0, h243⟩, ⟨h0, by linarith⟩, hsq⟩
          · rintro ⟨⟨h0, h243⟩, _, hsq⟩
            exact ⟨⟨h0, h243⟩, hsq⟩
        rw [hpre]
        exact isClosed_Icc.inter (hξ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      exact hS_closed.csInf_mem hS_ne hS_bdd
    refine ⟨t_exit, ht_mem_S.1, ht_mem_S.2, Or.inr fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · by_contra hlt
      rw [not_le] at hlt
      have ht_pos : 0 < t_exit := by
        rcases eq_or_lt_of_le ht_nn with h0 | hpos
        · linarith [h0 ▸ hlt]
        · exact hpos
      have ht_in_nhds : Icc (0 : ℝ) 648 ∈ 𝓝 t_exit :=
        Icc_mem_nhds ht_pos (by linarith)
      have hcont_at : ContinuousAt (fun u ↦ sqNorm2 (ξ u)) t_exit :=
        hξ_cont.continuousAt ht_in_nhds
      have hev_lt : ∀ᶠ u in 𝓝 t_exit, sqNorm2 (ξ u) < 101 / 12500 :=
        hcont_at.eventually (Iio_mem_nhds hlt)
      have hev_pos : ∀ᶠ u in 𝓝 t_exit, 0 < u := Ioi_mem_nhds ht_pos
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hev_pos.and hev_lt)
      let u : ℝ := t_exit - min (δ / 2) (t_exit / 2)
      have hu_lt : u < t_exit := by
        dsimp only [u]
        have : 0 < min (δ / 2) (t_exit / 2) := lt_min (half_pos hδ_pos) (half_pos ht_pos)
        linarith
      have hu_dist : dist u t_exit < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hu_lt), neg_sub]
        dsimp only [u]
        linarith [min_le_left (δ / 2) (t_exit / 2), half_lt_self hδ_pos]
      obtain ⟨hu_pos, hu_sq⟩ := hδ hu_dist
      have hu_in_S : u ∈ S := ⟨⟨hu_pos.le, hu_lt.le.trans ht_le⟩, hu_sq.le⟩
      linarith [csInf_le hS_bdd hu_in_S]
    · by_contra hnot
      rw [not_le] at hnot
      have ht_in_S : t ∈ S := ⟨⟨ht.1, ht.2.trans ht_le⟩, hnot.le⟩
      linarith [csInf_le hS_bdd ht_in_S]

end RadialCounterexample

end Papers.arxiv_1607_08441
