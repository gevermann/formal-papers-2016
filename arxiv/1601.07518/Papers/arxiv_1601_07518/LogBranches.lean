module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.LinearAlgebra.Permanent.Multidimensional
public import Papers.arxiv_1601_07518.InterpPolys

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Thickening
import PaperLib.LinearAlgebra.Permanent.Hafnian
import Papers.arxiv_1601_07518.CumulantPolys

/-!
# Canonical Segment Logarithm and Logarithm Branches

This module builds the canonical segment logarithm `polySegmentLog` and the normalized logarithm
branches `logPerm`, `logHaf`, and `logMultiperm` on convex and star-shaped zero-free domains,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1601_07518.polySegmentLog`,
  `Papers.arxiv_1601_07518.polySegmentLog_eq_of_differentiableOn`,
  `Papers.arxiv_1601_07518.exp_polySegmentLog`,
  `Papers.arxiv_1601_07518.polySegmentLog_real`,
  `Papers.arxiv_1601_07518.differentiableOn_log_real_poly_eq`,
  `Papers.arxiv_1601_07518.differentiableOn_log_real_comp_eq`:
  canonical integral logarithm along `[0, 1]` and uniqueness/reality lemmas.
* `Papers.arxiv_1601_07518.logPerm`, `Papers.arxiv_1601_07518.logHaf`,
  `Papers.arxiv_1601_07518.logMultiperm`: canonical logarithm branches with normalization,
  exponentiation, continuity, real values, star-shaped uniqueness, and ball agreement.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
* Sections 1.1, 2.1, 3.1: `logPerm`, `logHaf`, `logMultiperm`.
* Sections 7.2–7.5: domain branch normalization, continuity, and agreement along the interpolation
  line.
-/

@[expose] public section

namespace Papers.arxiv_1601_07518

open Filter MeasureTheory Metric Set Topology
open scoped Nat

/-! ### 1. Canonical Segment Logarithm `polySegmentLog` -/

section SegmentLog

private theorem exists_map_ofReal_of_im_coeff_eq_zero {p : Polynomial ℂ}
    (hp : ∀ k : ℕ, (p.coeff k).im = 0) :
    ∃ q : Polynomial ℝ, p = q.map Complex.ofRealHom := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k).re * Polynomial.X ^ k, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ p.natDegree
  · have hmem : k ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right hbk.symm)
      (fun h ↦ False.elim (h hmem)), ite_eq_left rfl]
    exact Complex.ext rfl (hp k)
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (fun hbk ↦ by
      have hb' := Finset.mem_range.mp hb; omega),
      Complex.ofReal_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hk)]

private theorem im_coeff_comp_eq_zero {p q : Polynomial ℂ}
    (hp : ∀ k : ℕ, (p.coeff k).im = 0) (hq : ∀ k : ℕ, (q.coeff k).im = 0) (k : ℕ) :
    ((p.comp q).coeff k).im = 0 := by
  obtain ⟨p₀, rfl⟩ := exists_map_ofReal_of_im_coeff_eq_zero hp
  obtain ⟨q₀, rfl⟩ := exists_map_ofReal_of_im_coeff_eq_zero hq
  rw [← Polynomial.map_comp, Polynomial.coeff_map]; simp

/-- Canonical segment logarithm of a polynomial `g : Polynomial ℂ` along `[0, 1]`:
`Complex.log (g.eval 0) + ∫ t in 0..1, g'.eval t / g.eval t`. -/
noncomputable def polySegmentLog (g : Polynomial ℂ) : ℂ :=
  Complex.log (g.eval 0) +
    ∫ t in (0 : ℝ)..1, (Polynomial.derivative g).eval (t : ℂ) / g.eval (t : ℂ)

/-- Definitional expansion of `polySegmentLog`. -/
theorem polySegmentLog_def (g : Polynomial ℂ) :
    polySegmentLog g =
      Complex.log (g.eval 0) +
        ∫ t in (0 : ℝ)..1, (Polynomial.derivative g).eval (t : ℂ) / g.eval (t : ℂ) := rfl

/-- `polySegmentLog` of a constant polynomial is `Complex.log c`. -/
@[simp]
theorem polySegmentLog_const (c : ℂ) : polySegmentLog (Polynomial.C c) = Complex.log c := by
  simp [polySegmentLog_def]

/-- If `f` is any holomorphic logarithm of `g.eval` on an open set `U` containing `[0, 1]` with
`f 0 = Complex.log (g.eval 0)`, then `polySegmentLog g = f 1`. -/
theorem polySegmentLog_eq_of_differentiableOn {g : Polynomial ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfg : Set.EqOn (Complex.exp ∘ f) g.eval U)
    (hf0 : f 0 = Complex.log (g.eval 0)) :
    polySegmentLog g = f 1 := by
  let h : ℝ → ℂ := fun t ↦ (Polynomial.derivative g).eval (t : ℂ) / g.eval (t : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ f (s : ℂ)) (h t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
    have htU : (t : ℂ) ∈ U := hIcc t ht'
    have hft : DifferentiableAt ℂ f (t : ℂ) := (hf (t : ℂ) htU).differentiableAt (hU.mem_nhds htU)
    have hder_f : deriv f (t : ℂ) = h t := by
      have hev : (Complex.exp ∘ f) =ᶠ[nhds (t : ℂ)] g.eval := by
        filter_upwards [hU.mem_nhds htU] with z hz using hfg hz
      have hdg : HasDerivAt (Complex.exp ∘ f) (g.derivative.eval (t : ℂ)) (t : ℂ) :=
        (g.hasDerivAt (t : ℂ)).congr_of_eventuallyEq hev
      have hexp_eq : Complex.exp (f (t : ℂ)) * deriv f (t : ℂ) = g.derivative.eval (t : ℂ) := by
        rw [← (hft.hasDerivAt.cexp).deriv]; exact hdg.deriv
      have ht_eq : Complex.exp (f (t : ℂ)) = g.eval (t : ℂ) := hfg htU
      have hgne : g.eval (t : ℂ) ≠ 0 := by rw [← ht_eq]; exact Complex.exp_ne_zero _
      rw [ht_eq] at hexp_eq
      exact eq_div_of_mul_eq hgne (by rw [mul_comm]; exact hexp_eq)
    rw [← hder_f]
    exact (hft.hasDerivAt).comp_ofReal
  have hcont : ContinuousOn h (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.div
      ((g.derivative.continuous).comp Complex.continuous_ofReal).continuousOn
      (g.continuous.comp Complex.continuous_ofReal).continuousOn fun t ht ↦ ?_
    have ht_eq : Complex.exp (f (t : ℂ)) = g.eval (t : ℂ) := hfg (hIcc t ht)
    rw [← ht_eq]
    exact Complex.exp_ne_zero _
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [polySegmentLog_def, ← hf0]
  change f 0 + ∫ t in (0 : ℝ)..1, h t = f 1
  rw [hint]; simp

/-- If `g : Polynomial ℂ` has no zeros on `[0, 1]`, then
`Complex.exp (polySegmentLog g) = g.eval 1`. -/
theorem exp_polySegmentLog {g : Polynomial ℂ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g.eval (t : ℂ) ≠ 0) :
    Complex.exp (polySegmentLog g) = g.eval 1 := by
  have hV_open : IsOpen {t : ℝ | g.eval (t : ℂ) ≠ 0} :=
    (g.continuous.comp Complex.continuous_ofReal).isOpen_preimage _ isOpen_compl_singleton
  obtain ⟨δ, hδ0, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hV_open hg
  have hIoo_ne : ∀ t ∈ Set.Ioo (-δ) (1 + δ), g.eval (t : ℂ) ≠ 0 := fun t ht ↦ by
    refine hthick (Metric.mem_thickening_iff.mpr ?_)
    rcases le_total t 0 with ht0 | ht0
    · exact ⟨0, left_mem_Icc.mpr zero_le_one,
        by rw [Real.dist_eq, sub_zero, abs_of_nonpos ht0]; exact neg_lt.mp ht.1⟩
    · rcases le_total t 1 with ht1 | ht1
      · exact ⟨t, ⟨ht0, ht1⟩, by simpa⟩
      · exact ⟨1, right_mem_Icc.mpr zero_le_one,
          by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht.2]⟩
  let h : ℝ → ℂ := fun t ↦ (Polynomial.derivative g).eval (t : ℂ) / g.eval (t : ℂ)
  have hcont_Ioo : ContinuousOn h (Set.Ioo (-δ) (1 + δ)) :=
    ContinuousOn.div ((g.derivative.continuous).comp Complex.continuous_ofReal).continuousOn
      (g.continuous.comp Complex.continuous_ofReal).continuousOn hIoo_ne
  let F : ℝ → ℂ := fun t ↦ Complex.log (g.eval 0) + ∫ s in (0 : ℝ)..t, h s
  let H : ℝ → ℂ := fun t ↦ Complex.exp (-F t) * g.eval (t : ℂ)
  have hF_deriv : ∀ t ∈ Set.Ioo (-δ) (1 + δ), HasDerivAt F (h t) t := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.Ioo (-δ) (1 + δ) := fun s hs ↦ by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (intervalIntegral.integral_hasDerivAt_right (hcont_Ioo.mono hsub).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont_Ioo t ht)
      (hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add _
  have hH_deriv : ∀ t ∈ Set.Ioo (-δ) (1 + δ), HasDerivAt H 0 t := fun t ht ↦ by
    have hmul : HasDerivAt H (Complex.exp (-F t) * -h t * g.eval (t : ℂ) +
        Complex.exp (-F t) * g.derivative.eval (t : ℂ)) t :=
      (hF_deriv t ht).neg.cexp.mul ((g.hasDerivAt (t : ℂ)).comp_ofReal)
    have hzero : Complex.exp (-F t) * -h t * g.eval (t : ℂ) +
        Complex.exp (-F t) * g.derivative.eval (t : ℂ) = 0 := by
      have hgne : g.eval (t : ℂ) ≠ 0 := hIoo_ne t ht
      dsimp only [h]; field_simp [hgne]; ring
    rwa [hzero] at hmul
  have hH10 : H 1 = H 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hH_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hH_deriv t ht).deriv) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hg0 : g.eval 0 ≠ 0 := hg 0 (left_mem_Icc.mpr zero_le_one)
  have hH1 : Complex.exp (-F 1) * g.eval 1 = 1 :=
    hH10.trans (by simp [H, F, Complex.exp_neg, Complex.exp_log hg0, inv_mul_cancel₀ hg0])
  change Complex.exp (F 1) = g.eval 1
  calc Complex.exp (F 1) = Complex.exp (F 1) * (Complex.exp (-F 1) * g.eval 1) := by
        rw [hH1, mul_one]
    _ = (Complex.exp (F 1) * Complex.exp (-F 1)) * g.eval 1 := by ring
    _ = g.eval 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- If `g : Polynomial ℂ` has real coefficients, `(g.eval 0).re > 0`, and no zeros on `[0, 1]`,
then `g.eval 1` is positive real and `polySegmentLog g = Real.log (g.eval 1).re`. -/
theorem polySegmentLog_real {g : Polynomial ℂ} (hg0 : 0 < (g.eval 0).re)
    (hg_im : ∀ k : ℕ, (g.coeff k).im = 0)
    (hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g.eval (t : ℂ) ≠ 0) :
    0 < (g.eval 1).re ∧ (g.eval 1).im = 0 ∧ polySegmentLog g = (Real.log (g.eval 1).re : ℂ) := by
  obtain ⟨q, rfl⟩ := exists_map_ofReal_of_im_coeff_eq_zero hg_im
  let h : ℝ → ℝ := fun t ↦ q.eval t
  have heval_eq : ∀ t : ℝ, (q.map Complex.ofRealHom).eval (t : ℂ) = (h t : ℂ) := fun t ↦ by
    simpa [h, Complex.ofRealHom_eq_coe] using Polynomial.eval_map_apply Complex.ofRealHom t
  have hder_eq : ∀ t : ℝ, (q.map Complex.ofRealHom).derivative.eval (t : ℂ) =
      ((q.derivative.eval t : ℝ) : ℂ) := fun t ↦ by
    rw [Polynomial.derivative_map]
    simpa [Complex.ofRealHom_eq_coe] using
      Polynomial.eval_map_apply (p := q.derivative) Complex.ofRealHom t
  have h_pos_0 : 0 < h 0 := by simpa [heval_eq 0] using hg0
  have h_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≠ 0 := fun t ht h0 ↦
    hg_ne t ht (by rw [heval_eq t, h0, Complex.ofReal_zero])
  have h_pos_1 : 0 < h 1 := by
    by_contra hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one q.continuous.continuousOn
      ⟨not_lt.mp hle, h_pos_0.le⟩
    exact h_ne s hs hs0
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (Real.log (h s) : ℂ))
      ((q.map Complex.ofRealHom).derivative.eval (t : ℂ) /
        (q.map Complex.ofRealHom).eval (t : ℂ)) t := fun t ht ↦ by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
    have hcast : (((q.derivative.eval t / h t : ℝ) : ℂ)) =
        (q.map Complex.ofRealHom).derivative.eval (t : ℂ) /
          (q.map Complex.ofRealHom).eval (t : ℂ) := by
      rw [hder_eq t, heval_eq t]; push_cast; rfl
    rw [← hcast]
    exact ((q.hasDerivAt t).log (h_ne t ht')).ofReal_comp
  have hcont : ContinuousOn (fun t : ℝ ↦ (q.map Complex.ofRealHom).derivative.eval (t : ℂ) /
      (q.map Complex.ofRealHom).eval (t : ℂ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div
      (((q.map Complex.ofRealHom).derivative.continuous).comp
        Complex.continuous_ofReal).continuousOn
      ((q.map Complex.ofRealHom).continuous.comp Complex.continuous_ofReal).continuousOn hg_ne
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have h0_eval : (q.map Complex.ofRealHom).eval 0 = (h 0 : ℂ) := by simpa using heval_eq 0
  have h1_eval : (q.map Complex.ofRealHom).eval 1 = (h 1 : ℂ) := by simpa using heval_eq 1
  refine ⟨by rw [h1_eval]; simpa using h_pos_1, by rw [h1_eval]; simp, ?_⟩
  rw [polySegmentLog_def, hint, h0_eval, ← Complex.ofReal_log h_pos_0.le, h1_eval]; simp

/-- Agreement of holomorphic logarithm of a real-coefficient polynomial on an open neighborhood of
`[0, 1]` with `Real.log (g.eval 1).re`. -/
theorem differentiableOn_log_real_poly_eq {g : Polynomial ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ U) (hg0 : 0 < (g.eval 0).re)
    (hg_im : ∀ k : ℕ, (g.coeff k).im = 0) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) g.eval U) (hf0 : f 0 = (Real.log (g.eval 0).re : ℂ)) :
    0 < (g.eval 1).re ∧ (g.eval 1).im = 0 ∧ f 1 = (Real.log (g.eval 1).re : ℂ) := by
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g.eval (t : ℂ) ≠ 0 := fun t ht ↦ by
    have ht_eq : Complex.exp (f (t : ℂ)) = g.eval (t : ℂ) := hfg (hIcc t ht)
    rw [← ht_eq]; exact Complex.exp_ne_zero _
  have hlog0 : Complex.log (g.eval 0) = (Real.log (g.eval 0).re : ℂ) := by
    have hg0_eq : g.eval 0 = ((g.eval 0).re : ℂ) :=
      Complex.ext rfl (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hg_im 0)
    conv_lhs => rw [hg0_eq]
    exact (Complex.ofReal_log hg0.le).symm
  have hseg := polySegmentLog_eq_of_differentiableOn hU hIcc hf hfg (hf0.trans hlog0.symm)
  rcases polySegmentLog_real hg0 hg_im hg_ne with ⟨hre, him, hreal⟩
  exact ⟨hre, him, hseg.symm.trans hreal⟩

/-- Composition variant of `differentiableOn_log_real_poly_eq` for `r.comp ψ`. -/
theorem differentiableOn_log_real_comp_eq {r ψ : Polynomial ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ U) (hψ0 : ψ.eval 0 = 0)
    (hr0 : 0 < (r.eval 0).re) (hr_im : ∀ k : ℕ, (r.coeff k).im = 0)
    (hψ_im : ∀ k : ℕ, (ψ.coeff k).im = 0) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (fun z ↦ r.eval (ψ.eval z)) U)
    (hf0 : f 0 = (Real.log (r.eval 0).re : ℂ)) :
    0 < (r.eval (ψ.eval 1)).re ∧ (r.eval (ψ.eval 1)).im = 0 ∧
      f 1 = (Real.log (r.eval (ψ.eval 1)).re : ℂ) := by
  have hfg' : Set.EqOn (Complex.exp ∘ f) (r.comp ψ).eval U := fun z hz ↦ by
    dsimp only [Function.comp_apply] at hfg ⊢
    rw [Polynomial.eval_comp]; exact hfg hz
  have h0' : (r.comp ψ).eval 0 = r.eval 0 := by simp [Polynomial.eval_comp, hψ0]
  have hf0' : f 0 = (Real.log ((r.comp ψ).eval 0).re : ℂ) := by rw [h0']; exact hf0
  simpa only [Polynomial.eval_comp] using
    differentiableOn_log_real_poly_eq hU hIcc (by rwa [h0']) (im_coeff_comp_eq_zero hr_im hψ_im)
      hf hfg' hf0'

private theorem continuousOn_polySegmentLog {X : Type*} [TopologicalSpace X]
    {S : Set X} {P : X → Polynomial ℂ} {D : ℕ} {c₀ : ℂ}
    (hdeg : ∀ x : X, (P x).natDegree ≤ D)
    (hcoeff : ∀ k : ℕ, Continuous fun x ↦ (P x).coeff k)
    (hP0 : ∀ x ∈ S, (P x).eval 0 = c₀)
    (hP_ne : ∀ x ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (P x).eval (t : ℂ) ≠ 0) :
    ContinuousOn (fun x ↦ polySegmentLog (P x)) S := by
  have hcont_eval : Continuous (fun p : X × ℂ ↦ (P p.1).eval p.2) := by
    have heq : (fun p : X × ℂ ↦ (P p.1).eval p.2) =
        fun p ↦ ∑ k ∈ Finset.range (D + 1), (P p.1).coeff k * p.2 ^ k := by
      ext p; exact (P p.1).eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg p.1)) p.2
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦
      ((hcoeff k).comp continuous_fst).mul (continuous_snd.pow k)
  have hcont_deriv : Continuous (fun p : X × ℂ ↦ (P p.1).derivative.eval p.2) := by
    have heq : (fun p : X × ℂ ↦ (P p.1).derivative.eval p.2) = fun p ↦
        ∑ k ∈ Finset.range (D + 1), ((k + 1 : ℕ) : ℂ) * (P p.1).coeff (k + 1) * p.2 ^ k := by
      ext p
      have hdeg_d : (P p.1).derivative.natDegree < D + 1 :=
        Nat.lt_succ_of_le
          (((P p.1).natDegree_derivative_le.trans (Nat.sub_le _ _)).trans (hdeg p.1))
      rw [(P p.1).derivative.eval_eq_sum_range' hdeg_d p.2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_derivative]; push_cast; ring
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_const.mul ((hcoeff (k + 1)).comp continuous_fst)).mul (continuous_snd.pow k)
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let Φ : S → ℝ → ℂ := fun x t ↦
    (P x.1).derivative.eval (clamp t : ℂ) / (P x.1).eval (clamp t : ℂ)
  have hΦ_cont : Continuous Φ.uncurry :=
    (hcont_deriv.comp (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      (Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_snd)))).div
      (hcont_eval.comp (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        (Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_snd))))
      fun q ↦ hP_ne q.1.1 q.1.2 (clamp q.2) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hint_cont : Continuous fun x : S ↦ ∫ t in (0 : ℝ)..1, Φ x t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΦ_cont 0 1
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_const (y := Complex.log c₀) |>.add hint_cont).congr fun x ↦ ?_
  have hint_eq : (∫ t in (0 : ℝ)..1, Φ x t) =
      ∫ t in (0 : ℝ)..1, (P x.1).derivative.eval (t : ℂ) / (P x.1).eval (t : ℂ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [Φ, clamp, min_eq_right ht.2, max_eq_right ht.1]
  dsimp only [Pi.add_apply]
  rw [Set.domRestrict_apply, polySegmentLog_def, hP0 x.1 x.2, hint_eq]

private theorem eq_one_of_continuousOn_Icc_exp_eq {f₁ f₂ : ℝ → ℂ}
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 1)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 1))
    (hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (f₁ t) = Complex.exp (f₂ t))
    (h0 : f₁ 0 = f₂ 0) : f₁ 1 = f₂ 1 := by
  let A : Set ℝ := Set.Icc 0 1 ∩ {t : ℝ | f₁ t - f₂ t = 0}
  let B : Set ℝ := Set.Icc 0 1 ∩ {t : ℝ | 2 * Real.pi ≤ ‖f₁ t - f₂ t‖}
  have hdiff_cont : ContinuousOn (fun t ↦ f₁ t - f₂ t) (Set.Icc 0 1) := hf₁.sub hf₂
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t htA htB ↦ by
    have hnorm0 : ‖f₁ t - f₂ t‖ = 0 := by rw [htA.2, norm_zero]
    have hpi : 2 * Real.pi ≤ ‖f₁ t - f₂ t‖ := htB.2
    linarith [Real.pi_pos]
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := fun t ht ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp t ht)
    have hsub : f₁ t - f₂ t = (k : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hk
    by_cases hk0 : k = 0
    · exact Or.inl ⟨ht, by simp [hsub, hk0]⟩
    · refine Or.inr ⟨ht, ?_⟩
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hnorm : ‖f₁ t - f₂ t‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hsub, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_of_nonneg (by positivity), Complex.norm_ofNat]
      calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
        _ ≤ |(k : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right hk1 (by positivity)
        _ = ‖f₁ t - f₂ t‖ := hnorm.symm
  by_contra h1A
  have h1B : (1 : ℝ) ∈ B := (hcover (right_mem_Icc.mpr zero_le_one)).resolve_left fun h ↦
    h1A (sub_eq_zero.mp h.2)
  obtain ⟨_, _, hxA, hxB⟩ := (isPreconnected_closed_iff.mp isPreconnected_Icc) A B
    (hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    (hdiff_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    hcover ⟨0, left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one, sub_eq_zero.mpr h0⟩
    ⟨1, right_mem_Icc.mpr zero_le_one, h1B⟩
  exact Set.disjoint_left.mp hdisj hxA hxB

private theorem polySegmentLog_unique_on_starShaped {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E]
    {J : E} {S : Set E} {P : E → Polynomial ℂ} {F : E → ℂ} {c₀ : ℝ}
    (hP_one : ∀ Z, (P Z).eval 1 = F Z)
    (hseg : ∀ Z (s t : ℝ),
      (P (J + (t : ℂ) • (Z - J))).eval (s : ℂ) = F (J + ((s * t : ℝ) : ℂ) • (Z - J)))
    (hcont : ContinuousOn (fun Z ↦ polySegmentLog (P Z)) S)
    (hstar : ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, J + (t : ℂ) • (Z - J) ∈ S)
    (hne : ∀ Z ∈ S, F Z ≠ 0) (hJ_zero : ∀ Z, J + ((0 : ℝ) : ℂ) • (Z - J) = J)
    {L : E → ℂ} (hL_cont : ContinuousOn L S)
    (hL_exp : ∀ Z ∈ S, Complex.exp (L Z) = F Z) (hL_J : L J = (Real.log c₀ : ℂ))
    (hPJ : polySegmentLog (P J) = (Real.log c₀ : ℂ)) :
    Set.EqOn L (fun Z ↦ polySegmentLog (P Z)) S := fun Z hZ ↦ by
  let γ : ℝ → E := fun t ↦ J + (t : ℂ) • (Z - J)
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ hstar Z hZ t ht
  have hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (L (γ t)) = Complex.exp (polySegmentLog (P (γ t))) := fun t ht ↦ by
    rw [hL_exp _ (hγ_mem t ht), ← hP_one (γ t)]
    refine (exp_polySegmentLog fun s hs ↦ ?_).symm
    rw [hseg Z s t]
    exact hne _ (hγ_mem (s * t) ⟨mul_nonneg hs.1 ht.1,
      (mul_le_mul_of_nonneg_right hs.2 ht.1).trans (by linarith [ht.2])⟩)
  have h0 : (L ∘ γ) 0 = ((fun Z ↦ polySegmentLog (P Z)) ∘ γ) 0 := by
    dsimp only [Function.comp_apply, γ]; rw [hJ_zero Z, hL_J, hPJ]
  simpa [γ] using eq_one_of_continuousOn_Icc_exp_eq
    (hL_cont.comp hγ_cont.continuousOn hγ_mem) (hcont.comp hγ_cont.continuousOn hγ_mem) hexp h0

private theorem polySegmentLog_interp_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {J A : E} {P : E → Polynomial ℂ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hP0 : ∀ Z, (P Z).eval 0 = (c₀ : ℂ)) (hPJ : polySegmentLog (P J) = (Real.log c₀ : ℂ))
    (hP_aff : ∀ z : ℂ, P (J + z • (A - J)) = (P A).comp (Polynomial.C z * Polynomial.X))
    {β : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hfg : Set.EqOn (Complex.exp ∘ f) (P A).eval (Metric.ball 0 β))
    (hf0 : f 0 = (Real.log c₀ : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball 0 β) :
    polySegmentLog (P (J + z • (A - J))) = f z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hPJ, hf0]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzβ : ‖z‖ < β := by simpa [Metric.mem_ball, dist_zero_right] using hz
    let R : ℝ := β / ‖z‖
    have hR1 : 1 < R := (one_lt_div hzn).mpr hzβ
    let U : Set ℂ := Metric.ball 0 R
    have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ U := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg ht.1]; exact ht.2.trans_lt hR1
    let fz : ℂ → ℂ := fun w ↦ f (z * w)
    have hmap : Set.MapsTo (fun w : ℂ ↦ z * w) U (Metric.ball 0 β) := fun w hw ↦ by
      have hwR : ‖w‖ < R := by simpa [U, Metric.mem_ball, dist_zero_right] using hw
      rw [Metric.mem_ball, dist_zero_right, norm_mul]
      calc ‖z‖ * ‖w‖ < ‖z‖ * (β / ‖z‖) := mul_lt_mul_of_pos_left hwR hzn
        _ = β := mul_div_cancel₀ _ hzn.ne'
    have hfz_exp : Set.EqOn (Complex.exp ∘ fz) (P (J + z • (A - J))).eval U := fun w hw ↦ by
      dsimp only
      rw [hP_aff z, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      exact hfg (hmap hw)
    have hfz0 : fz 0 = Complex.log ((P (J + z • (A - J))).eval 0) := by
      simp only [fz, mul_zero, hf0, hP0, Complex.ofReal_log hc₀]
    simpa [fz] using polySegmentLog_eq_of_differentiableOn Metric.isOpen_ball hIcc
      (hf.comp (differentiable_id.const_mul z).differentiableOn hmap) hfz_exp hfz0

end SegmentLog

/-! ### 2. Canonical Branches `logPerm`, `logHaf`, `logMultiperm` on Convex/Star-Shaped Domains -/

section CanonicalBranches

/-- Canonical branch of `ln per A` normalized by `logPerm J_n = Real.log n!`. -/
noncomputable def logPerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  polySegmentLog (permInterpPoly A)

/-- Definitional expansion of `logPerm`. -/
theorem logPerm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    logPerm A = polySegmentLog (permInterpPoly A) := rfl

/-- Canonical branch of `ln haf A` normalized by `logHaf J_{2n} = Real.log ((2 * n - 1)‼)`. -/
noncomputable def logHaf {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : ℂ :=
  polySegmentLog (hafInterpPoly A)

/-- Definitional expansion of `logHaf`. -/
theorem logHaf_def {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    logHaf A = polySegmentLog (hafInterpPoly A) := rfl

/-- Canonical branch of `ln PER A` normalized by
`logMultiperm J_{n, d} = Real.log ((n!) ^ (d - 1))`. -/
noncomputable def logMultiperm {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) : ℂ :=
  polySegmentLog (multipermInterpPoly A)

/-- Definitional expansion of `logMultiperm`. -/
theorem logMultiperm_def {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) :
    logMultiperm A = polySegmentLog (multipermInterpPoly A) := rfl

/-- Normalization at `allOnesMatrix n`: `logPerm J_n = Real.log n!`. -/
@[simp]
theorem logPerm_allOnes (n : ℕ) :
    logPerm (allOnesMatrix n) = (Real.log n.factorial : ℂ) := by
  rw [logPerm_def, permInterpPoly_allOnes, polySegmentLog_const, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg _)]

/-- Normalization at `allOnesMatrix (2 * n)`: `logHaf J_{2n} = Real.log ((2 * n - 1)‼)`. -/
@[simp]
theorem logHaf_allOnes (n : ℕ) :
    logHaf (allOnesMatrix (2 * n)) = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ) := by
  rw [logHaf_def, hafInterpPoly_allOnes, polySegmentLog_const, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg _)]

/-- Normalization at `Hypermatrix.allOnesTensor d (Fin n)` for `1 ≤ d`:
`logMultiperm J_{n, d} = Real.log ((n!) ^ (d - 1))`. -/
theorem logMultiperm_allOnes {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    logMultiperm (Hypermatrix.allOnesTensor d (Fin n) : Hypermatrix d (Fin n) ℂ) =
      (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ) := by
  rw [logMultiperm_def, multipermInterpPoly_allOnes hd, polySegmentLog_const]
  have hcast : ((n.factorial : ℂ) ^ (d - 1)) = (((n.factorial : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, ← Complex.ofReal_log (by positivity)]

/-- Any `ℝ`-convex set of matrices containing `allOnesMatrix n` is star-shaped from `J_n`. -/
theorem starShaped_of_convex_matrix {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hS : Convex ℝ S) (hJ : allOnesMatrix n ∈ S) :
    ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, allOnesMatrix n + (t : ℂ) • (Z - allOnesMatrix n) ∈ S := by
  intro Z hZ t ht
  have heq : allOnesMatrix n + (t : ℂ) • (Z - allOnesMatrix n) =
      (1 - t) • allOnesMatrix n + t • Z := by
    ext i j; simp [Complex.real_smul]; ring
  rw [heq]; exact hS hJ hZ (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Any `ℝ`-convex set of hypermatrices containing `Hypermatrix.allOnesTensor d (Fin n)` is
star-shaped from `J_{n, d}`. -/
theorem starShaped_of_convex_tensor {d n : ℕ} {S : Set (Hypermatrix d (Fin n) ℂ)}
    (hS : Convex ℝ S) (hJ : (Hypermatrix.allOnesTensor d (Fin n) : Hypermatrix d (Fin n) ℂ) ∈ S) :
    ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Hypermatrix.allOnesTensor d (Fin n) +
        (t : ℂ) • (Z - Hypermatrix.allOnesTensor d (Fin n)) ∈ S := by
  intro Z hZ t ht
  have heq : Hypermatrix.allOnesTensor d (Fin n) +
        (t : ℂ) • (Z - Hypermatrix.allOnesTensor d (Fin n)) =
      (1 - t) • Hypermatrix.allOnesTensor d (Fin n) + t • Z := by
    funext idx; simp [Complex.real_smul]; ring
  rw [heq]; exact hS hJ hZ (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- `Complex.exp (logPerm A) = A.permanent` when `per` is nonzero along `[J_n, A]`. -/
theorem exp_logPerm_of_segment {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (allOnesMatrix n + (t : ℂ) • (A - allOnesMatrix n)).permanent ≠ 0) :
    Complex.exp (logPerm A) = A.permanent := by
  rw [logPerm_def, ← permInterpPoly_eval_one A]
  exact exp_polySegmentLog fun t ht ↦ by simpa [permInterpPoly_eval] using hseg t ht

/-- For real `A` with `per` nonzero along `[J_n, A]`, `A.permanent > 0` and
`logPerm A = Real.log A.permanent.re`. -/
theorem logPerm_real_of_segment {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, (A i j).im = 0)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (allOnesMatrix n + (t : ℂ) • (A - allOnesMatrix n)).permanent ≠ 0) :
    0 < A.permanent.re ∧ A.permanent.im = 0 ∧ logPerm A = (Real.log A.permanent.re : ℂ) := by
  have h0 : 0 < ((permInterpPoly A).eval 0).re := by
    rw [permInterpPoly_eval_zero]; exact_mod_cast Nat.factorial_pos n
  simpa [logPerm_def, permInterpPoly_eval_one] using
    polySegmentLog_real h0 (im_coeff_permInterpPoly_eq_zero hA) fun t ht ↦ by
      simpa [permInterpPoly_eval] using hseg t ht

/-- `logPerm` is continuous on any zero-free set star-shaped from `allOnesMatrix n`. -/
theorem continuousOn_logPerm {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hstar : ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      allOnesMatrix n + (t : ℂ) • (Z - allOnesMatrix n) ∈ S)
    (hne : ∀ Z ∈ S, Z.permanent ≠ 0) : ContinuousOn logPerm S := by
  refine continuousOn_polySegmentLog (D := n) (c₀ := (n.factorial : ℂ)) natDegree_permInterpPoly_le
    (fun k ↦ ?_) (fun Z _ ↦ permInterpPoly_eval_zero Z)
    (fun Z hZ t ht ↦ by simpa [permInterpPoly_eval] using hne _ (hstar Z hZ t ht))
  have heq : (fun Z : Matrix (Fin n) (Fin n) ℂ ↦ (permInterpPoly Z).coeff k) =
      fun Z ↦ MvPolynomial.eval (fun p : Fin n × Fin n ↦ Z p.1 p.2)
        (permInterpCoeffMvPoly n k) := funext fun Z ↦ (eval_permInterpCoeffMvPoly Z k).symm
  rw [heq]
  exact (MvPolynomial.continuous_eval (permInterpCoeffMvPoly n k)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

/-- Uniqueness of `logPerm` among continuous normalized branches on a star-shaped zero-free set. -/
theorem logPerm_unique {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hstar : ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      allOnesMatrix n + (t : ℂ) • (Z - allOnesMatrix n) ∈ S)
    (hne : ∀ Z ∈ S, Z.permanent ≠ 0) {L : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hL_cont : ContinuousOn L S) (hL_exp : ∀ Z ∈ S, Complex.exp (L Z) = Z.permanent)
    (hL_J : L (allOnesMatrix n) = (Real.log n.factorial : ℂ)) : Set.EqOn L logPerm S := by
  refine polySegmentLog_unique_on_starShaped permInterpPoly_eval_one (fun Z s t ↦ ?_)
    (continuousOn_logPerm hstar hne) hstar hne (fun Z ↦ by simp)
    hL_cont hL_exp hL_J (logPerm_allOnes n)
  rw [permInterpPoly_eval]; congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    allOnesMatrix_apply]; push_cast; ring

/-- Along `z ↦ J_n + z • (A - J_n)` in `Metric.ball 0 β`, `logPerm` agrees with any holomorphic
branch `f` of `log ∘ permInterpPoly A` satisfying `f 0 = Real.log n!`. -/
theorem logPerm_interp_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {β : ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hfg : Set.EqOn (Complex.exp ∘ f) (permInterpPoly A).eval (Metric.ball 0 β))
    (hf0 : f 0 = (Real.log n.factorial : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball 0 β) :
    logPerm (allOnesMatrix n + z • (A - allOnesMatrix n)) = f z :=
  polySegmentLog_interp_eq (Nat.cast_nonneg _)
    (fun Z ↦ by rw [permInterpPoly_eval_zero, Complex.ofReal_natCast]) (logPerm_allOnes n)
    (permInterpPoly_affine A) hf hfg hf0 hz

/-- At `z = 1`, `logPerm A = f 1` for any holomorphic branch `f` on `Metric.ball 0 β` (`1 < β`). -/
theorem logPerm_eq_of_differentiableOn_ball {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {β : ℝ}
    (hβ : 1 < β) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hfg : Set.EqOn (Complex.exp ∘ f) (permInterpPoly A).eval (Metric.ball 0 β))
    (hf0 : f 0 = (Real.log n.factorial : ℂ)) : logPerm A = f 1 := by
  have h1 : allOnesMatrix n + (1 : ℂ) • (A - allOnesMatrix n) = A := by rw [one_smul]; abel
  rw [← h1]
  exact logPerm_interp_eq A hf hfg hf0
    (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hβ)

/-- `Complex.exp (logHaf A) = A.hafnian` when `haf` is nonzero along `[J_{2n}, A]`. -/
theorem exp_logHaf_of_segment {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (allOnesMatrix (2 * n) + (t : ℂ) • (A - allOnesMatrix (2 * n))).hafnian ≠ 0) :
    Complex.exp (logHaf A) = A.hafnian := by
  rw [logHaf_def, ← hafInterpPoly_eval_one A]
  exact exp_polySegmentLog fun t ht ↦ by simpa [hafInterpPoly_eval] using hseg t ht

/-- For real `A` with `haf` nonzero along `[J_{2n}, A]`, `A.hafnian > 0` and
`logHaf A = Real.log A.hafnian.re`. -/
theorem logHaf_real_of_segment {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hA : ∀ i j, (A i j).im = 0)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (allOnesMatrix (2 * n) + (t : ℂ) • (A - allOnesMatrix (2 * n))).hafnian ≠ 0) :
    0 < A.hafnian.re ∧ A.hafnian.im = 0 ∧ logHaf A = (Real.log A.hafnian.re : ℂ) := by
  have h0 : 0 < ((hafInterpPoly A).eval 0).re := by
    rw [hafInterpPoly_eval_zero]; exact_mod_cast Nat.doubleFactorial_pos (2 * n - 1)
  simpa [logHaf_def, hafInterpPoly_eval_one] using
    polySegmentLog_real h0 (im_coeff_hafInterpPoly_eq_zero hA) fun t ht ↦ by
      simpa [hafInterpPoly_eval] using hseg t ht

/-- `logHaf` is continuous on any zero-free set star-shaped from `allOnesMatrix (2 * n)`. -/
theorem continuousOn_logHaf {n : ℕ} {S : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)}
    (hstar : ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      allOnesMatrix (2 * n) + (t : ℂ) • (Z - allOnesMatrix (2 * n)) ∈ S)
    (hne : ∀ Z ∈ S, Z.hafnian ≠ 0) : ContinuousOn logHaf S := by
  refine continuousOn_polySegmentLog (D := n) (c₀ := (((2 * n - 1)‼ : ℕ) : ℂ))
    natDegree_hafInterpPoly_le (fun k ↦ ?_) (fun Z _ ↦ hafInterpPoly_eval_zero Z)
    (fun Z hZ t ht ↦ by simpa [hafInterpPoly_eval] using hne _ (hstar Z hZ t ht))
  have heq : (fun Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ ↦ (hafInterpPoly Z).coeff k) =
      fun Z ↦ MvPolynomial.eval (fun p : Fin (2 * n) × Fin (2 * n) ↦ Z p.1 p.2)
        (hafInterpCoeffMvPoly n k) := funext fun Z ↦ (eval_hafInterpCoeffMvPoly Z k).symm
  rw [heq]
  exact (MvPolynomial.continuous_eval (hafInterpCoeffMvPoly n k)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

/-- Uniqueness of `logHaf` among continuous normalized branches on a star-shaped zero-free set. -/
theorem logHaf_unique {n : ℕ} {S : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)}
    (hstar : ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      allOnesMatrix (2 * n) + (t : ℂ) • (Z - allOnesMatrix (2 * n)) ∈ S)
    (hne : ∀ Z ∈ S, Z.hafnian ≠ 0) {L : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ → ℂ}
    (hL_cont : ContinuousOn L S) (hL_exp : ∀ Z ∈ S, Complex.exp (L Z) = Z.hafnian)
    (hL_J : L (allOnesMatrix (2 * n)) = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) :
    Set.EqOn L logHaf S := by
  refine polySegmentLog_unique_on_starShaped hafInterpPoly_eval_one (fun Z s t ↦ ?_)
    (continuousOn_logHaf hstar hne) hstar hne (fun Z ↦ by simp)
    hL_cont hL_exp hL_J (logHaf_allOnes n)
  rw [hafInterpPoly_eval]; congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    allOnesMatrix_apply]; push_cast; ring

/-- Along `z ↦ J_{2n} + z • (A - J_{2n})` in `Metric.ball 0 β`, `logHaf` agrees with any
holomorphic branch `f` of `log ∘ hafInterpPoly A` satisfying `f 0 = Real.log ((2 * n - 1)‼)`. -/
theorem logHaf_interp_eq {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) {β : ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hfg : Set.EqOn (Complex.exp ∘ f) (hafInterpPoly A).eval (Metric.ball 0 β))
    (hf0 : f 0 = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball 0 β) :
    logHaf (allOnesMatrix (2 * n) + z • (A - allOnesMatrix (2 * n))) = f z :=
  polySegmentLog_interp_eq (Nat.cast_nonneg _)
    (fun Z ↦ by rw [hafInterpPoly_eval_zero, Complex.ofReal_natCast]) (logHaf_allOnes n)
    (hafInterpPoly_affine A) hf hfg hf0 hz

/-- At `z = 1`, `logHaf A = f 1` for any holomorphic branch `f` on `Metric.ball 0 β` (`1 < β`). -/
theorem logHaf_eq_of_differentiableOn_ball {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    {β : ℝ} (hβ : 1 < β) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hfg : Set.EqOn (Complex.exp ∘ f) (hafInterpPoly A).eval (Metric.ball 0 β))
    (hf0 : f 0 = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) : logHaf A = f 1 := by
  have h1 : allOnesMatrix (2 * n) + (1 : ℂ) • (A - allOnesMatrix (2 * n)) = A := by
    rw [one_smul]; abel
  rw [← h1]
  exact logHaf_interp_eq A hf hfg hf0 (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hβ)

/-- `Complex.exp (logMultiperm A) = A.permanent` when `PER` is nonzero along `[J_{n, d}, A]`. -/
theorem exp_logMultiperm_of_segment {d n : ℕ} {A : Hypermatrix d (Fin n) ℂ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Hypermatrix.allOnesTensor d (Fin n) +
        (t : ℂ) • (A - Hypermatrix.allOnesTensor d (Fin n))).permanent ≠ 0) :
    Complex.exp (logMultiperm A) = A.permanent := by
  rw [logMultiperm_def, ← multipermInterpPoly_eval_one A]
  exact exp_polySegmentLog fun t ht ↦ by simpa [multipermInterpPoly_eval] using hseg t ht

/-- For real `A` (`1 ≤ d`) with `PER` nonzero along `[J_{n, d}, A]`, `A.permanent > 0` and
`logMultiperm A = Real.log A.permanent.re`. -/
theorem logMultiperm_real_of_segment {d n : ℕ} (hd : 1 ≤ d) {A : Hypermatrix d (Fin n) ℂ}
    (hA : ∀ idx, (A idx).im = 0)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Hypermatrix.allOnesTensor d (Fin n) +
        (t : ℂ) • (A - Hypermatrix.allOnesTensor d (Fin n))).permanent ≠ 0) :
    0 < A.permanent.re ∧ A.permanent.im = 0 ∧
      logMultiperm A = (Real.log A.permanent.re : ℂ) := by
  have h0 : 0 < ((multipermInterpPoly A).eval 0).re := by
    rw [multipermInterpPoly_eval_zero hd, show ((n.factorial : ℂ) ^ (d - 1)) =
      (((n.factorial : ℝ) ^ (d - 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    positivity
  simpa [logMultiperm_def, multipermInterpPoly_eval_one] using
    polySegmentLog_real h0 (im_coeff_multipermInterpPoly_eq_zero hA) fun t ht ↦ by
      simpa [multipermInterpPoly_eval] using hseg t ht

/-- For `1 ≤ d`, `logMultiperm` is continuous on any zero-free set star-shaped from
`Hypermatrix.allOnesTensor d (Fin n)`. -/
theorem continuousOn_logMultiperm {d n : ℕ} (hd : 1 ≤ d) {S : Set (Hypermatrix d (Fin n) ℂ)}
    (hstar : ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Hypermatrix.allOnesTensor d (Fin n) +
        (t : ℂ) • (Z - Hypermatrix.allOnesTensor d (Fin n)) ∈ S)
    (hne : ∀ Z ∈ S, Z.permanent ≠ 0) : ContinuousOn logMultiperm S := by
  refine continuousOn_polySegmentLog (D := n) (c₀ := (n.factorial : ℂ) ^ (d - 1))
    natDegree_multipermInterpPoly_le (fun k ↦ ?_) (fun Z _ ↦ multipermInterpPoly_eval_zero hd Z)
    (fun Z hZ t ht ↦ by simpa [multipermInterpPoly_eval] using hne _ (hstar Z hZ t ht))
  have heq : (fun Z : Hypermatrix d (Fin n) ℂ ↦ (multipermInterpPoly Z).coeff k) =
      fun Z ↦ MvPolynomial.eval Z (multipermInterpCoeffMvPoly d n k) :=
    funext fun Z ↦ (eval_multipermInterpCoeffMvPoly Z k).symm
  rw [heq]
  exact MvPolynomial.continuous_eval (multipermInterpCoeffMvPoly d n k)

/-- For `1 ≤ d`, uniqueness of `logMultiperm` among continuous normalized branches on a
star-shaped zero-free set. -/
theorem logMultiperm_unique {d n : ℕ} (hd : 1 ≤ d) {S : Set (Hypermatrix d (Fin n) ℂ)}
    (hstar : ∀ Z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Hypermatrix.allOnesTensor d (Fin n) +
        (t : ℂ) • (Z - Hypermatrix.allOnesTensor d (Fin n)) ∈ S)
    (hne : ∀ Z ∈ S, Z.permanent ≠ 0) {L : Hypermatrix d (Fin n) ℂ → ℂ}
    (hL_cont : ContinuousOn L S) (hL_exp : ∀ Z ∈ S, Complex.exp (L Z) = Z.permanent)
    (hL_J : L (Hypermatrix.allOnesTensor d (Fin n)) =
      (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)) :
    Set.EqOn L logMultiperm S := by
  refine polySegmentLog_unique_on_starShaped multipermInterpPoly_eval_one (fun Z s t ↦ ?_)
    (continuousOn_logMultiperm hd hstar hne) hstar hne (fun Z ↦ by simp)
    hL_cont hL_exp hL_J (logMultiperm_allOnes hd n)
  rw [multipermInterpPoly_eval]; congr 1; funext idx
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Hypermatrix.allOnesTensor_apply]
  push_cast; ring

/-- For `1 ≤ d`, along `z ↦ J_{n, d} + z • (A - J_{n, d})` in `Metric.ball 0 β`, `logMultiperm`
agrees with any holomorphic branch `f` of `log ∘ multipermInterpPoly A` satisfying
`f 0 = Real.log ((n!) ^ (d - 1))`. -/
theorem logMultiperm_interp_eq {d n : ℕ} (hd : 1 ≤ d) (A : Hypermatrix d (Fin n) ℂ) {β : ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hfg : Set.EqOn (Complex.exp ∘ f) (multipermInterpPoly A).eval (Metric.ball 0 β))
    (hf0 : f 0 = (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)) {z : ℂ}
    (hz : z ∈ Metric.ball 0 β) :
    logMultiperm (Hypermatrix.allOnesTensor d (Fin n) +
      z • (A - Hypermatrix.allOnesTensor d (Fin n))) = f z :=
  polySegmentLog_interp_eq (by positivity)
    (fun Z ↦ by rw [multipermInterpPoly_eval_zero hd]; push_cast; rfl)
    (logMultiperm_allOnes hd n) (multipermInterpPoly_affine A) hf hfg hf0 hz

/-- At `z = 1` (`1 ≤ d`), `logMultiperm A = f 1` for any holomorphic branch `f` on
`Metric.ball 0 β` (`1 < β`). -/
theorem logMultiperm_eq_of_differentiableOn_ball {d n : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n) ℂ) {β : ℝ} (hβ : 1 < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hfg : Set.EqOn (Complex.exp ∘ f) (multipermInterpPoly A).eval (Metric.ball 0 β))
    (hf0 : f 0 = (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)) : logMultiperm A = f 1 := by
  have h1 : Hypermatrix.allOnesTensor d (Fin n) +
      (1 : ℂ) • (A - Hypermatrix.allOnesTensor d (Fin n)) = A := by rw [one_smul]; abel
  rw [← h1]
  exact logMultiperm_interp_eq hd A hf hfg hf0
    (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hβ)

end CanonicalBranches

end Papers.arxiv_1601_07518
