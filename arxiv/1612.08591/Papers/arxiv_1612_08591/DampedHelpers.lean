module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Matabuena and Rosana Rodríguez-López, "A new approach to predict changes in physical
condition: A new extension of the classical Banister model", arXiv:1612.08591v1 (2016-12-24),
https://arxiv.org/abs/1612.08591. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Damped Linear Variation-of-Constants and Sum Helpers

Reusable lemmas for first-order damped linear equations $g'(t) = -r g(t) + F(t)$ on $[0, \infty)$
and discrete exponential-kernel `Finset.Ico` summations shared across the Banister models
(`arXiv:1612.08591v1`).

## Main declarations

* `Papers.arxiv_1612_08591.Icc_mem_nhdsWithin_Ici_of_lt`
* `Papers.arxiv_1612_08591.hasDerivWithinAt_integral_of_continuousOn_Ici`
* `Papers.arxiv_1612_08591.intervalIntegral_damped_sub_eq`
* `Papers.arxiv_1612_08591.intervalIntegral_damped_eq_of_sub`
* `Papers.arxiv_1612_08591.hasDerivWithinAt_of_global_damped_integral`
* `Papers.arxiv_1612_08591.hasDerivWithinAt_damped_sol_iff_global_integral`
* `Papers.arxiv_1612_08591.sum_Ico_shift_exp`
* `Papers.arxiv_1612_08591.sum_Ico_split_int`

## Source correspondence

* Shared internal analytical and discrete-summation infrastructure supporting Sections 2, 2.1,
  3.1, and 3.2 of `Banister_AMC.tex` (`arXiv:1612.08591v1`), instantiated at damping rate
  $r = 1 / \tau_1$ under $\tau_1 \neq 0$.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_1612_08591

/-- A closed interval `[a, b]` containing `t < b` is a neighborhood of `t` within `[a, ∞)`. -/
lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hb : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

/-- Forward fundamental theorem of calculus on `[0, ∞)` for a continuous integrand `F`. -/
lemma hasDerivWithinAt_integral_of_continuousOn_Ici {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, F s) (F t) (Ici 0) t := by
  have hF_Icc : ContinuousOn F (Icc 0 (t + 1)) := hF.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable F volume 0 t :=
    (hF_Icc.mono (uIcc_of_le ht ▸ Icc_subset_Icc_right (by linarith))).intervalIntegrable
  have : Fact (t ∈ Icc 0 (t + 1)) := ⟨⟨ht, by linarith⟩⟩
  have hd : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, F s) (F t) (Icc 0 (t + 1)) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      (hF_Icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hF_Icc t ⟨ht, by linarith⟩)
  exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

/-- Integrating factor identity on `[a, t]` for $g'(s) = -r g(s) + F(s)$. -/
lemma intervalIntegral_damped_sub_eq {r a t : ℝ} {F g : ℝ → ℝ}
    (hat : a ≤ t) (ha : 0 ≤ a) (hF : ContinuousOn F (Icc a t)) (hg : ContinuousOn g (Icc a t))
    (hderiv : ∀ s ∈ Ici 0, HasDerivWithinAt g (-r * g s + F s) (Ici 0) s) :
    g t * Real.exp (r * (t - a)) - g a =
      ∫ s in a..t, F s * Real.exp (r * (s - a)) := by
  let P : ℝ → ℝ := fun s ↦ g s * Real.exp (r * (s - a))
  have hP_cont : ContinuousOn P (Icc a t) :=
    hg.mul (Continuous.continuousOn (by fun_prop))
  have hP_deriv : ∀ s ∈ Ioo a t, HasDerivAt P (F s * Real.exp (r * (s - a))) s := by
    intro s hs
    have hs_pos : 0 < s := ha.trans_lt hs.1
    have hgs : HasDerivAt g (-r * g s + F s) s :=
      (hderiv s hs_pos.le).hasDerivAt (Ici_mem_nhds hs_pos)
    have hexp : HasDerivAt (fun u ↦ Real.exp (r * (u - a)))
        (r * Real.exp (r * (s - a))) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ r * (u - a)) r s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul r
      simpa [mul_comm] using hlin.exp
    refine (hgs.mul hexp).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun s ↦ F s * Real.exp (r * (s - a))) volume a t :=
    ((hF.mul (Continuous.continuousOn (by fun_prop))).mono
      (uIcc_of_le hat ▸ Subset.rfl)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hP_cont hP_deriv hint
  simpa [P] using hftc.symm

/-- Solving the integrating factor identity on `[a, t]` for $g(t)$. -/
lemma intervalIntegral_damped_eq_of_sub {r a t : ℝ} {F g : ℝ → ℝ}
    (h : g t * Real.exp (r * (t - a)) - g a =
      ∫ s in a..t, F s * Real.exp (r * (s - a))) :
    g t = g a * Real.exp (-r * (t - a)) +
      ∫ s in a..t, F s * Real.exp (-r * (t - s)) := by
  have h1 : g t * Real.exp (r * (t - a)) =
      g a + ∫ s in a..t, F s * Real.exp (r * (s - a)) := by linarith
  have hmul := congrArg (· * Real.exp (-r * (t - a))) h1
  have hlhs : g t * Real.exp (r * (t - a)) * Real.exp (-r * (t - a)) = g t := by
    rw [mul_assoc, ← Real.exp_add, show r * (t - a) + -r * (t - a) = 0 by ring,
      Real.exp_zero, mul_one]
  rw [hlhs, add_mul, ← intervalIntegral.integral_mul_const] at hmul
  refine hmul.trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Differentiating the global variation-of-constants formula on `[0, ∞)`. -/
lemma hasDerivWithinAt_of_global_damped_integral {r : ℝ} {F g : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0))
    (hg_int : ∀ t ≥ 0, g t = g 0 * Real.exp (-r * t) +
      ∫ s in (0 : ℝ)..t, F s * Real.exp (-r * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt g (-r * g t + F t) (Ici 0) t := by
  let I : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, F s * Real.exp (r * s)
  have hFexp : ContinuousOn (fun s ↦ F s * Real.exp (r * s)) (Ici 0) :=
    hF.mul (Continuous.continuousOn (by fun_prop))
  have hI_deriv : HasDerivWithinAt I (F t * Real.exp (r * t)) (Ici 0) t :=
    hasDerivWithinAt_integral_of_continuousOn_Ici hFexp ht
  let R : ℝ → ℝ := fun u ↦ Real.exp (-r * u) * (g 0 + I u)
  have hR_eq : ∀ u ≥ 0, g u = R u := fun u hu ↦ by
    rw [hg_int u hu]
    dsimp only [R, I]
    rw [mul_add, mul_comm (g 0),
      ← intervalIntegral.integral_const_mul (Real.exp (-r * u))
        (fun s ↦ F s * Real.exp (r * s))]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hexp_deriv : HasDerivWithinAt (fun u ↦ Real.exp (-r * u))
      (-r * Real.exp (-r * t)) (Ici 0) t := by
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ -r * u) (-r) (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul (-r)
    simpa [mul_comm] using hlin.exp
  have hd_prod := hexp_deriv.mul (hI_deriv.const_add (g 0))
  have hderiv_val : (-r * Real.exp (-r * t)) * (g 0 + I t) +
      Real.exp (-r * t) * (F t * Real.exp (r * t)) = -r * g t + F t := by
    have hcancel : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
      rw [← Real.exp_add, show -r * t + r * t = 0 by ring, Real.exp_zero]
    rw [hR_eq t ht]
    dsimp only [R]
    linear_combination F t * hcancel
  exact (hd_prod.congr_deriv hderiv_val).congr (fun u hu ↦ hR_eq u hu) (hR_eq t ht)

/-- Global variation-of-constants equivalence on `[0, ∞)` for a continuous forcing `F`. -/
lemma hasDerivWithinAt_damped_sol_iff_global_integral {r : ℝ} {F g : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    (∀ t ∈ Ici 0, HasDerivWithinAt g (-r * g t + F t) (Ici 0) t) ↔
      ∀ t ≥ 0, g t = g 0 * Real.exp (-r * t) +
        ∫ s in (0 : ℝ)..t, F s * Real.exp (-r * (t - s)) := by
  refine ⟨fun hderiv t ht ↦ ?_, fun hint t ht ↦ ?_⟩
  · have hsub := intervalIntegral_damped_sub_eq ht le_rfl
      (hF.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self) hderiv
    simpa using intervalIntegral_damped_eq_of_sub hsub
  · exact hasDerivWithinAt_of_global_damped_integral hF hint ht

/-- Exponential shift identity for `Finset.Ico (0 : ℤ) n` discrete convolutions. -/
lemma sum_Ico_shift_exp (r : ℝ) (n : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Ico (0 : ℤ) n, f i * Real.exp (-r * (((n + 1 : ℕ) : ℝ) - i)) =
      (∑ i ∈ Finset.Ico (0 : ℤ) n, f i * Real.exp (-r * ((n : ℝ) - i))) *
        Real.exp (-r) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- Splitting an integer `Finset.Ico a c` sum at an intermediate index `b`. -/
lemma sum_Ico_split_int {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Ico a c, f i = (∑ i ∈ Finset.Ico a b, f i) + ∑ i ∈ Finset.Ico b c, f i := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

end Papers.arxiv_1612_08591
