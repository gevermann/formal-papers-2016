module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sêcloka Lazare Guedezounme, Antonin Danvidé
   Kanfon, Dine Ousmane Samary, "Spherically symmetric potential in noncommutative spacetime
   with a compactified extra dimensions", arXiv:1602.04610, https://arxiv.org/abs/1602.04610v1,
   DOI: https://doi.org/10.1140/epjc/s10052-016-4359-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_04610.Defs

import PaperLib.Analysis.SpecialFunctions.PeriodicCylinderKernel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_1602_04610.CompactifiedLattice

/-!
# Higher-Dimensional `D = 6` Compactified Noncommutative Coulomb Potential

This module formalizes the `D = 6` compactified noncommutative Coulomb potential analysis in
Section 4 (`Discussion and conclusion`) of Guedezounme, Kanfon, and Samary (`arXiv:1602.04610`)
under standard Lean axioms:

1. **Closed-form radial derivative and periodic lattice-sum identities**: expresses both the
   commutative potential `V_0(r, w)` and the first-order noncommutative `\partial_0`-coefficient
   `V_1(r, w)` (including its double-angle trigonometric-hyperbolic numerator) in terms of radial
   derivatives of `compactifiedGradG` and `compactifiedGradF`, and equates both components to
   their periodic image lattice sums over `ℤ`.
2. **Exact `ℤ`-Fourier series and zero-mode radial Schrödinger equation**: establishes the exact
   `ℤ`-Fourier expansions of `V_0(r, w)` and `V_1(r, w)` and derives the `n = 0` radial
   Schrödinger differential equation with `1 / r^3` and `1 / r^4` potential terms.

## Main declarations

* `Papers.arxiv_1602_04610.compactifiedCoulomb6_v0_eq_deriv`,
  `Papers.arxiv_1602_04610.compactifiedCoulomb6_v0_eq_latticeSum`: radial-derivative and
  periodic lattice-sum identities for the commutative `D = 6` compactified Coulomb potential.
* `Papers.arxiv_1602_04610.compactifiedCoulomb6_v1_eq_deriv`,
  `Papers.arxiv_1602_04610.compactifiedCoulomb6_v1_eq_latticeSum`: radial-derivative and
  periodic lattice-sum identities for the first-order noncommutative `D = 6` potential component.
* `Papers.arxiv_1602_04610.compactifiedCoulomb6_fourier`,
  `Papers.arxiv_1602_04610.compactifiedCoulomb6_radial_ode_zero_mode`: exact `ℤ`-Fourier series
  expansions and `n = 0` radial Schrödinger equation for `D = 6`.

## Source correspondence

* `DLK-Reponse.tex` (`arXiv:1602.04610`):
  - Line 287 and `\label{show}` (lines 442-453): `compactifiedCoulomb6_v0_eq_deriv`,
    `compactifiedCoulomb6_v0_eq_latticeSum`, `compactifiedCoulomb6_v1_eq_deriv`,
    `compactifiedCoulomb6_v1_eq_latticeSum`.
  - `\label{V_{comp}}` (lines 455-464): `compactifiedCoulomb6_fourier`,
    `compactifiedCoulomb6_radial_ode_zero_mode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Real Filter Set
open scoped Topology

namespace Papers.arxiv_1602_04610

/-- Closed-form identity expressing the commutative `D = 6` compactified Coulomb potential
`V_0(r, w)` in terms of the radial derivative components `G(r) + F(r)` for `0 < r` and `0 < R`. -/
theorem compactifiedCoulomb6_v0_eq_deriv (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    (compactifiedCoulomb6ClosedForm q_e R r w).1 =
      (-q_e ^ 2) * (-(1 / (2 * r)) * (compactifiedGradG R r w + compactifiedGradF R r w)) := by
  have hden_ne : Real.cosh (r / R) - Real.cos (w / R) ≠ 0 :=
    (cosh_div_sub_cos_div_pos hr hR w).ne'
  simp only [compactifiedCoulomb6ClosedForm_def, compactifiedGradG_def, compactifiedGradF_def]
  field_simp [hr.ne', hR.ne', hden_ne]
  ring

/-- Lattice-sum representation of the commutative `D = 6` compactified Coulomb potential
`V_0(r, w) = -q_e^2 \sum_{n \in \mathbb{Z}} (r^2 + (w - 2 \pi n R)^2)^{-2}` for `0 < r` and
`0 < R`. -/
theorem compactifiedCoulomb6_v0_eq_latticeSum (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (w : ℝ) :
    (compactifiedCoulomb6ClosedForm q_e R r w).1 =
      (-q_e ^ 2) * ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 := by
  rw [compactifiedCoulomb6_v0_eq_deriv q_e hr hR w]
  congr 1
  have hsum := tsum_compactifiedCoulombKernel_sq_eq hr hR w
  have hpull : ∑' n : ℤ, 2 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 =
      (2 * r) * ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [hpull] at hsum
  have h2r : 2 * r ≠ 0 := by positivity
  calc
    -(1 / (2 * r)) * (compactifiedGradG R r w + compactifiedGradF R r w)
      = (1 / (2 * r)) * (-(compactifiedGradG R r w + compactifiedGradF R r w)) := by ring
    _ = (1 / (2 * r)) *
          ((2 * r) * ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2) := by
        rw [← hsum]
    _ = ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 := by
        rw [← mul_assoc, one_div_mul_cancel h2r, one_mul]

private lemma inv_mul_gradG_add_gradF_eq_quot {R ρ : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (w : ℝ) :
    (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w) =
      (-R * Real.sinh (ρ / R) * (Real.cosh (ρ / R) - Real.cos (w / R)) +
          ρ * (1 - Real.cosh (ρ / R) * Real.cos (w / R))) /
        (2 * R ^ 2 * ρ ^ 3 * (Real.cosh (ρ / R) - Real.cos (w / R)) ^ 2) := by
  have hden_ne : Real.cosh (ρ / R) - Real.cos (w / R) ≠ 0 :=
    (cosh_div_sub_cos_div_pos hρ hR w).ne'
  simp only [compactifiedGradG_def, compactifiedGradF_def]
  field_simp [hρ.ne', hR.ne', hden_ne]

private lemma hasDerivAt_inv_mul_gradG_add_gradF {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    HasDerivAt (fun ρ ↦ (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w))
      (((-2 * Real.sinh (r / R) ^ 2 - (r / R) * Real.sinh (r / R) * Real.cos (w / R)) *
            (2 * R ^ 2 * r ^ 3 * (Real.cosh (r / R) - Real.cos (w / R)) ^ 2) -
          (-R * Real.sinh (r / R) * (Real.cosh (r / R) - Real.cos (w / R)) +
              r * (1 - Real.cosh (r / R) * Real.cos (w / R))) *
            (6 * R ^ 2 * r ^ 2 * (Real.cosh (r / R) - Real.cos (w / R)) ^ 2 +
              4 * R * r ^ 3 * (Real.cosh (r / R) - Real.cos (w / R)) * Real.sinh (r / R))) /
        (2 * R ^ 2 * r ^ 3 * (Real.cosh (r / R) - Real.cos (w / R)) ^ 2) ^ 2) r := by
  have hden_pos : 0 < Real.cosh (r / R) - Real.cos (w / R) := cosh_div_sub_cos_div_pos hr hR w
  have hdivR : HasDerivAt (fun ρ : ℝ ↦ ρ / R) (1 / R) r := by
    simpa only [one_div] using (hasDerivAt_id' r).div_const R
  have hsinh : HasDerivAt (fun ρ : ℝ ↦ Real.sinh (ρ / R)) (Real.cosh (r / R) * (1 / R)) r := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sinh (r / R)).comp r hdivR
  have hcosh : HasDerivAt (fun ρ : ℝ ↦ Real.cosh (ρ / R)) (Real.sinh (r / R) * (1 / R)) r := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cosh (r / R)).comp r hdivR
  have hD : HasDerivAt (fun ρ : ℝ ↦ Real.cosh (ρ / R) - Real.cos (w / R))
      (Real.sinh (r / R) * (1 / R)) r :=
    hcosh.sub_const (Real.cos (w / R))
  have hnum : HasDerivAt
      (fun ρ : ℝ ↦ -R * Real.sinh (ρ / R) * (Real.cosh (ρ / R) - Real.cos (w / R)) +
        ρ * (1 - Real.cosh (ρ / R) * Real.cos (w / R)))
      (-2 * Real.sinh (r / R) ^ 2 - (r / R) * Real.sinh (r / R) * Real.cos (w / R)) r := by
    have h1 := (hsinh.const_mul (-R)).mul hD
    have h2 := (hasDerivAt_id' r).mul ((hcosh.mul_const (Real.cos (w / R))).const_sub 1)
    refine (h1.add h2).congr_deriv ?_
    have hid : Real.cosh (r / R) ^ 2 - Real.sinh (r / R) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (r / R)
    field_simp [hR.ne']
    linear_combination -R * hid
  have hden : HasDerivAt
      (fun ρ : ℝ ↦ 2 * R ^ 2 * ρ ^ 3 * (Real.cosh (ρ / R) - Real.cos (w / R)) ^ 2)
      (6 * R ^ 2 * r ^ 2 * (Real.cosh (r / R) - Real.cos (w / R)) ^ 2 +
        4 * R * r ^ 3 * (Real.cosh (r / R) - Real.cos (w / R)) * Real.sinh (r / R)) r := by
    have hr3 : HasDerivAt (fun ρ : ℝ ↦ 2 * R ^ 2 * ρ ^ 3) (2 * R ^ 2 * (3 * r ^ 2)) r := by
      simpa using ((hasDerivAt_pow 3 r).const_mul (2 * R ^ 2))
    have hD2 : HasDerivAt (fun ρ : ℝ ↦ (Real.cosh (ρ / R) - Real.cos (w / R)) ^ 2)
        (Real.sinh (r / R) * (1 / R) * (Real.cosh (r / R) - Real.cos (w / R)) +
          (Real.cosh (r / R) - Real.cos (w / R)) * (Real.sinh (r / R) * (1 / R))) r := by
      have hsq : (fun ρ : ℝ ↦ (Real.cosh (ρ / R) - Real.cos (w / R)) ^ 2) =
          fun ρ ↦ (Real.cosh (ρ / R) - Real.cos (w / R)) *
            (Real.cosh (ρ / R) - Real.cos (w / R)) := by
        ext ρ; ring
      rw [hsq]
      exact hD.mul hD
    refine (hr3.mul hD2).congr_deriv ?_
    field_simp [hR.ne']
    ring
  have hB_ne : 2 * R ^ 2 * r ^ 3 * (Real.cosh (r / R) - Real.cos (w / R)) ^ 2 ≠ 0 := by
    positivity
  have hquot := hnum.div hden hB_ne
  have hev : (fun ρ ↦ (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w)) =ᶠ[𝓝 r]
      fun ρ ↦ (-R * Real.sinh (ρ / R) * (Real.cosh (ρ / R) - Real.cos (w / R)) +
          ρ * (1 - Real.cosh (ρ / R) * Real.cos (w / R))) /
        (2 * R ^ 2 * ρ ^ 3 * (Real.cosh (ρ / R) - Real.cos (w / R)) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact inv_mul_gradG_add_gradF_eq_quot hρ hR w
  exact hquot.congr_of_eventuallyEq hev

/-- Closed-form identity verifying that the first-order noncommutative `\partial_0`-coefficient
`V_1(r, w)` of the `D = 6` compactified Coulomb potential equals
`(-q_e^2 / 2) \partial_r [(1 / r) (G(r) + F(r))]` for `0 < r` and `0 < R`. -/
theorem compactifiedCoulomb6_v1_eq_deriv (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    (compactifiedCoulomb6ClosedForm q_e R r w).2 =
      (-q_e ^ 2 / 2) *
        deriv (fun ρ ↦ (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w)) r := by
  rw [(hasDerivAt_inv_mul_gradG_add_gradF hr hR w).deriv]
  simp only [compactifiedCoulomb6ClosedForm_def]
  set x : ℝ := r / R
  set y : ℝ := w / R
  have hx_ne : x ≠ 0 := div_ne_zero hr.ne' hR.ne'
  have hden_pos : 0 < Real.cosh x - Real.cos y := cosh_div_sub_cos_div_pos hr hR w
  have hden_ne : Real.cosh x - Real.cos y ≠ 0 := hden_pos.ne'
  have hden_ne' : Real.cos y - Real.cosh x ≠ 0 := by linarith
  have hch2 : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
    rw [Real.cosh_two_mul]
    linear_combination -Real.cosh_sq_sub_sinh_sq x
  have hrx : r = R * x := by simp only [x]; field_simp [hR.ne']
  rw [Real.sinh_two_mul, hch2, Real.cos_two_mul, hrx]
  field_simp [hR.ne', hx_ne, hden_ne, hden_ne']
  ring

private lemma hasDerivAt_inv_mul_gradG_add_gradF_latticeSum {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (w : ℝ) :
    HasDerivAt (fun ρ ↦ (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w))
      (∑' n : ℤ, 8 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 3) r := by
  let a : ℝ := r / 2
  let b : ℝ := 2 * r
  have ha : 0 < a := by dsimp [a]; positivity
  have hr_mem : r ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let f : ℤ → ℝ → ℝ := fun n ρ ↦ (-2) / (ρ ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2
  let f' : ℤ → ℝ → ℝ := fun n ρ ↦ 8 * ρ / (ρ ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 3
  let u : ℤ → ℝ := fun n ↦
    (16 * r / a ^ 4) * (1 / (a ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2))
  have hu_sum : Summable u :=
    (summable_compactifiedCoulombKernel ha hR w).mul_left (16 * r / a ^ 4)
  have hf_deriv : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, HasDerivAt (f n) (f' n ρ) ρ := by
    intro n ρ hρ
    have hρ_pos : 0 < ρ := lt_trans ha hρ.1
    set c : ℝ := (w - 2 * Real.pi * (n : ℝ) * R) ^ 2
    have hden_pos : 0 < ρ ^ 2 + c := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + c) (2 * ρ) ρ := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
        (hasDerivAt_pow 2 ρ).add_const c
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + c) ^ 2)
        (2 * ρ * (ρ ^ 2 + c) + (ρ ^ 2 + c) * (2 * ρ)) ρ := by
      have hsq : (fun t : ℝ ↦ (t ^ 2 + c) ^ 2) = fun t ↦ (t ^ 2 + c) * (t ^ 2 + c) := by
        ext t; ring
      rw [hsq]
      exact hd1.mul hd1
    have hinv : HasDerivAt (fun t : ℝ ↦ ((t ^ 2 + c) ^ 2)⁻¹)
        (-(((ρ ^ 2 + c) ^ 2) ^ 2)⁻¹ * (2 * ρ * (ρ ^ 2 + c) + (ρ ^ 2 + c) * (2 * ρ))) ρ := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv (pow_ne_zero 2 hden_pos.ne')).comp ρ hd2
    have hfn : (fun t : ℝ ↦ (-2) * ((t ^ 2 + c) ^ 2)⁻¹) = f n := by
      ext t; simp [f, c, div_eq_mul_inv]
    rw [← hfn]
    refine (hinv.const_mul (-2)).congr_deriv ?_
    simp only [f', c]
    field_simp [hden_pos.ne']
    ring
  have hf'_bound : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, ‖f' n ρ‖ ≤ u n := by
    intro n ρ hρ
    have hρ_pos : 0 < ρ := lt_trans ha hρ.1
    set c : ℝ := (w - 2 * Real.pi * (n : ℝ) * R) ^ 2
    have hc : 0 ≤ c := sq_nonneg _
    have hden_a_pos : 0 < a ^ 2 + c := by positivity
    have hden_ρ_pos : 0 < ρ ^ 2 + c := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 8 * ρ),
      abs_of_pos (pow_pos hden_ρ_pos 3)]
    have hcube_ge : a ^ 4 * (a ^ 2 + c) ≤ (ρ ^ 2 + c) ^ 3 := by
      have ha2_le : a ^ 2 ≤ a ^ 2 + c := le_add_of_nonneg_right hc
      have ha4_le : a ^ 4 ≤ (a ^ 2 + c) ^ 2 := by nlinarith
      have hle_ρ : a ^ 2 + c ≤ ρ ^ 2 + c := by nlinarith [hρ.1]
      calc
        a ^ 4 * (a ^ 2 + c) ≤ (a ^ 2 + c) ^ 2 * (a ^ 2 + c) :=
          mul_le_mul_of_nonneg_right ha4_le hden_a_pos.le
        _ = (a ^ 2 + c) ^ 3 := by ring
        _ ≤ (ρ ^ 2 + c) ^ 3 := pow_le_pow_left₀ hden_a_pos.le hle_ρ 3
    calc
      8 * ρ / (ρ ^ 2 + c) ^ 3 ≤ (16 * r) / (a ^ 4 * (a ^ 2 + c)) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hcube_ge
        dsimp [b] at hρ
        linarith [hρ.2]
      _ = (16 * r / a ^ 4) * (1 / (a ^ 2 + c)) := by
        field_simp [ha.ne', hden_a_pos.ne']
  have hf_sum_r : Summable (fun n : ℤ ↦ f n r) := by
    have hdom : Summable (fun n : ℤ ↦
        (2 / r ^ 2) * (1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2))) :=
      (summable_compactifiedCoulombKernel hr hR w).mul_left (2 / r ^ 2)
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    set c : ℝ := (w - 2 * Real.pi * (n : ℝ) * R) ^ 2
    have hc : 0 ≤ c := sq_nonneg _
    have hden_pos : 0 < r ^ 2 + c := by positivity
    simp only [f, Real.norm_eq_abs, neg_div, abs_neg]
    rw [abs_of_pos (by positivity)]
    have hsq_ge : r ^ 2 * (r ^ 2 + c) ≤ (r ^ 2 + c) ^ 2 := by nlinarith
    calc
      2 / (r ^ 2 + c) ^ 2 ≤ 2 / (r ^ 2 * (r ^ 2 + c)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
      _ = (2 / r ^ 2) * (1 / (r ^ 2 + c)) := by field_simp [hr.ne', hden_pos.ne']
  have hd_tsum : HasDerivAt (fun ρ ↦ ∑' n : ℤ, f n ρ) (∑' n : ℤ, f' n r) r :=
    hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hf_deriv hf'_bound hr_mem hf_sum_r hr_mem
  have hev : (fun ρ ↦ ∑' n : ℤ, f n ρ) =ᶠ[𝓝 r]
      fun ρ ↦ (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    have hsum := tsum_compactifiedCoulombKernel_sq_eq hρ hR w
    have hpull : ∑' n : ℤ, 2 * ρ / (ρ ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 =
        (-ρ) * ∑' n : ℤ, f n ρ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [f]
      ring
    rw [hpull] at hsum
    calc
      ∑' n : ℤ, f n ρ = (1 / (-ρ)) * ((-ρ) * ∑' n : ℤ, f n ρ) := by
        rw [← mul_assoc, one_div_mul_cancel (neg_ne_zero.mpr hρ.ne'), one_mul]
      _ = (1 / (-ρ)) * (-(compactifiedGradG R ρ w + compactifiedGradF R ρ w)) := by rw [hsum]
      _ = (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w) := by
        field_simp [hρ.ne']
  exact hd_tsum.congr_of_eventuallyEq hev.symm

/-- Lattice-sum representation of the first-order noncommutative `\partial_0`-coefficient
`V_1(r, w) = -q_e^2 \sum_{n \in \mathbb{Z}} 4 r (r^2 + (w - 2 \pi n R)^2)^{-3}` of the `D = 6`
compactified Coulomb potential for `0 < r` and `0 < R`. -/
theorem compactifiedCoulomb6_v1_eq_latticeSum (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (w : ℝ) :
    (compactifiedCoulomb6ClosedForm q_e R r w).2 =
      (-q_e ^ 2) * ∑' n : ℤ, 4 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 3 := by
  rw [compactifiedCoulomb6_v1_eq_deriv q_e hr hR w,
    (hasDerivAt_inv_mul_gradG_add_gradF_latticeSum hr hR w).deriv]
  calc
    (-q_e ^ 2 / 2) * ∑' n : ℤ, 8 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 3
      = (-q_e ^ 2) *
          ((1 / 2) * ∑' n : ℤ, 8 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 3) := by
        ring
    _ = (-q_e ^ 2) * ∑' n : ℤ, 4 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 3 := by
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        ring

private lemma summable_quad_abs_mul_exp_neg_abs (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun n : ℤ ↦ (1 + α * (|n| : ℝ) + β * (|n| : ℝ) ^ 2) * Real.exp (-γ * (|n| : ℝ))) := by
  let p : ℝ := Real.exp (-γ)
  have hp_nonneg : 0 ≤ p := Real.exp_nonneg _
  have hp_lt : p < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have hp_norm : ‖p‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hp_nonneg] using hp_lt
  have hgeom0 : Summable (fun n : ℕ ↦ p ^ n) := summable_geometric_of_lt_one hp_nonneg hp_lt
  have hgeom1 : Summable (fun n : ℕ ↦ (n : ℝ) * p ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hp_norm
  have hgeom2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * p ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hp_norm
  have hnat : Summable (fun n : ℕ ↦
      (1 + α * ((n : ℤ) : ℝ) + β * ((n : ℤ) : ℝ) ^ 2) * Real.exp (-γ * ((n : ℤ) : ℝ))) := by
    have heq : (fun n : ℕ ↦
          (1 + α * ((n : ℤ) : ℝ) + β * ((n : ℤ) : ℝ) ^ 2) * Real.exp (-γ * ((n : ℤ) : ℝ))) =
        fun n : ℕ ↦ p ^ n + α * ((n : ℝ) * p ^ n) + β * ((n : ℝ) ^ 2 * p ^ n) := by
      ext n
      simp only [Int.cast_natCast, p, ← Real.exp_nat_mul]
      have : -γ * (n : ℝ) = (n : ℝ) * -γ := by ring
      rw [this]
      ring
    rw [heq]
    exact (hgeom0.add (hgeom1.mul_left α)).add (hgeom2.mul_left β)
  have hneg : Summable (fun n : ℕ ↦
      (1 + α * ((|(n : ℤ)| : ℝ)) + β * ((|(n : ℤ)| : ℝ)) ^ 2) *
        Real.exp (-γ * ((|(n : ℤ)| : ℝ)))) := by
    simpa [Int.cast_natCast] using hnat
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa [Int.cast_natCast] using hnat
  · simpa [abs_neg] using hneg

private lemma gradG_add_gradF_eq_fourier {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ((compactifiedGradG R r w + compactifiedGradF R r w : ℝ) : ℂ) =
      ∑' n : ℤ, (coulombFourierB 1 R r n : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  have hf := compactifiedCoulombFirstOrder_eq_fourier 1 hr hR w
  calc
    ((compactifiedGradG R r w + compactifiedGradF R r w : ℝ) : ℂ)
      = ((-1 ^ 2 : ℝ) : ℂ) * (-(compactifiedGradG R r w + compactifiedGradF R r w) : ℂ) := by
        push_cast
        ring
    _ = ∑' n : ℤ, (coulombFourierB 1 R r n : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := hf

private lemma compactifiedCoulomb6_v0_eq_fourier (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (w : ℝ) :
    ((compactifiedCoulomb6ClosedForm q_e R r w).1 : ℂ) =
      ∑' n : ℤ,
        (-(q_e ^ 2 / (2 * R * r) ^ 2) * (R / r + (|n| : ℝ)) *
            Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  have hv0 := congrArg (fun x : ℝ ↦ (x : ℂ)) (compactifiedCoulomb6_v0_eq_deriv q_e hr hR w)
  calc
    ((compactifiedCoulomb6ClosedForm q_e R r w).1 : ℂ)
      = ((q_e ^ 2 / (2 * r) : ℝ) : ℂ) *
          ((compactifiedGradG R r w + compactifiedGradF R r w : ℝ) : ℂ) := by
        rw [hv0]
        push_cast
        ring
    _ = ((q_e ^ 2 / (2 * r) : ℝ) : ℂ) *
          ∑' n : ℤ, (coulombFourierB 1 R r n : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
        rw [gradG_add_gradF_eq_fourier hr hR w]
    _ = ∑' n : ℤ,
          (-(q_e ^ 2 / (2 * R * r) ^ 2) * (R / r + (|n| : ℝ)) *
              Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        have hreal : (q_e ^ 2 / (2 * r)) * coulombFourierB 1 R r n =
            -(q_e ^ 2 / (2 * R * r) ^ 2) * (R / r + (|n| : ℝ)) *
              Real.exp (-((|n| : ℝ) * r / R)) := by
          simp only [coulombFourierB_def]
          field_simp [hr.ne', hR.ne']
        rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
        push_cast
        ring

private lemma hasDerivAt_inv_mul_coulombFourierB {R ρ : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (n : ℤ) :
    HasDerivAt (fun t : ℝ ↦ (1 / t) * coulombFourierB 1 R t n)
      ((2 / (2 * R * ρ) ^ 2) * (3 * R / ρ ^ 2 + 3 * (|n| : ℝ) / ρ + (n : ℝ) ^ 2 / R) *
        Real.exp (-((|n| : ℝ) * ρ / R))) ρ := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * R * t ^ 3) + (|n| : ℝ) / (2 * R ^ 2 * t ^ 2)))
      (3 / (2 * R * ρ ^ 4) + (|n| : ℝ) / (R ^ 2 * ρ ^ 3)) ρ := by
    have ht3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * ρ ^ 2) ρ := by simpa using hasDerivAt_pow 3 ρ
    have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
    have hterm1 : HasDerivAt (fun t : ℝ ↦ 1 / (2 * R * t ^ 3))
        (-((2 * R * ρ ^ 3) ^ 2)⁻¹ * (2 * R * (3 * ρ ^ 2))) ρ := by
      simpa only [Function.comp_def, one_div] using
        (hasDerivAt_inv (by positivity : 2 * R * ρ ^ 3 ≠ 0)).comp ρ (ht3.const_mul (2 * R))
    have hterm2 : HasDerivAt (fun t : ℝ ↦ (|n| : ℝ) / (2 * R ^ 2 * t ^ 2))
        ((|n| : ℝ) * (-((2 * R ^ 2 * ρ ^ 2) ^ 2)⁻¹ * (2 * R ^ 2 * (2 * ρ)))) ρ := by
      have hinv : HasDerivAt (fun t : ℝ ↦ (2 * R ^ 2 * t ^ 2)⁻¹)
          (-((2 * R ^ 2 * ρ ^ 2) ^ 2)⁻¹ * (2 * R ^ 2 * (2 * ρ))) ρ := by
        simpa only [Function.comp_def] using
          (hasDerivAt_inv (by positivity : 2 * R ^ 2 * ρ ^ 2 ≠ 0)).comp ρ
            (ht2.const_mul (2 * R ^ 2))
      have hdiv : (fun t : ℝ ↦ (|n| : ℝ) / (2 * R ^ 2 * t ^ 2)) =
          fun t ↦ (|n| : ℝ) * (2 * R ^ 2 * t ^ 2)⁻¹ := by
        ext t; rw [div_eq_mul_inv]
      rw [hdiv]
      exact hinv.const_mul (|n| : ℝ)
    refine (hterm1.add hterm2).neg.congr_deriv ?_
    field_simp [hR.ne', hρ.ne']
    ring
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -((|n| : ℝ) * t / R)) (-((|n| : ℝ) / R)) ρ := by
    have h1' : HasDerivAt (fun t : ℝ ↦ (|n| : ℝ) * t / R) ((|n| : ℝ) / R) ρ := by
      simpa only [mul_one] using ((hasDerivAt_id' ρ).const_mul (|n| : ℝ)).div_const R
    simpa only [Pi.neg_def] using h1'.neg
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-((|n| : ℝ) * t / R)))
      (Real.exp (-((|n| : ℝ) * ρ / R)) * (-((|n| : ℝ) / R))) ρ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp ρ hexp_arg
  have hfn : (fun t : ℝ ↦ -(1 / (2 * R * t ^ 3) + (|n| : ℝ) / (2 * R ^ 2 * t ^ 2)) *
        Real.exp (-((|n| : ℝ) * t / R))) =
      fun t ↦ (1 / t) * coulombFourierB 1 R t n := by
    ext t
    by_cases ht : t = 0
    · subst ht; simp [coulombFourierB_def]
    · simp only [coulombFourierB_def]
      field_simp [hR.ne', ht]
  rw [← hfn]
  refine (hpoly.mul hexp).congr_deriv ?_
  have hn_sq : (|n| : ℝ) ^ 2 = (n : ℝ) ^ 2 := sq_abs (n : ℝ)
  rw [← hn_sq]
  field_simp [hR.ne', hρ.ne']
  ring

private lemma norm_inv_mul_coulombFourierB_deriv_le {R r ρ : ℝ} (hR : 0 < R) (hr : 0 < r)
    (haρ : r / 2 ≤ ρ) (n : ℤ) :
    |(2 / (2 * R * ρ) ^ 2) * (3 * R / ρ ^ 2 + 3 * (|n| : ℝ) / ρ + (n : ℝ) ^ 2 / R) *
        Real.exp (-((|n| : ℝ) * ρ / R))| ≤
      (6 * R / (4 * R ^ 2 * (r / 2) ^ 4)) *
        ((1 + (2 * r / R) * (|n| : ℝ) + (2 * r / R) ^ 2 * (|n| : ℝ) ^ 2) *
          Real.exp (-((r / 2) / R) * (|n| : ℝ))) := by
  let a : ℝ := r / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hρ : 0 < ρ := lt_of_lt_of_le ha haρ
  rw [abs_of_nonneg (by positivity)]
  have hn_sq : (n : ℝ) ^ 2 = (|n| : ℝ) ^ 2 := (sq_abs (n : ℝ)).symm
  have ha4_le : a ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ ha.le haρ 4
  have ha3_le : a ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ ha.le haρ 3
  have ha2_le : a ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ ha.le haρ 2
  have h1 : 6 * R / (4 * R ^ 2 * ρ ^ 4) ≤ 6 * R / (4 * R ^ 2 * a ^ 4) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left ha4_le (by positivity))
  have h2 : 6 * (|n| : ℝ) / (4 * R ^ 2 * ρ ^ 3) ≤
      (6 * R / (4 * R ^ 2 * a ^ 4)) * ((2 * r / R) * (|n| : ℝ)) := by
    have hstep : 6 * (|n| : ℝ) / (4 * R ^ 2 * ρ ^ 3) ≤ 6 * (|n| : ℝ) / (4 * R ^ 2 * a ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left ha3_le (by positivity))
    have hRHS : (6 * R / (4 * R ^ 2 * a ^ 4)) * ((2 * r / R) * (|n| : ℝ)) =
        (6 * (|n| : ℝ) / (4 * R ^ 2 * a ^ 3)) * 4 := by
      dsimp [a]; field_simp [hR.ne', hr.ne']; ring
    rw [hRHS]; linarith [show (0 : ℝ) ≤ 6 * (|n| : ℝ) / (4 * R ^ 2 * a ^ 3) by positivity]
  have h3 : 2 * (|n| : ℝ) ^ 2 / (4 * R ^ 3 * ρ ^ 2) ≤
      (6 * R / (4 * R ^ 2 * a ^ 4)) * ((2 * r / R) ^ 2 * (|n| : ℝ) ^ 2) := by
    have hstep : 2 * (|n| : ℝ) ^ 2 / (4 * R ^ 3 * ρ ^ 2) ≤
        2 * (|n| : ℝ) ^ 2 / (4 * R ^ 3 * a ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left ha2_le (by positivity))
    have hRHS : (6 * R / (4 * R ^ 2 * a ^ 4)) * ((2 * r / R) ^ 2 * (|n| : ℝ) ^ 2) =
        (2 * (|n| : ℝ) ^ 2 / (4 * R ^ 3 * a ^ 2)) * 48 := by
      dsimp [a]; field_simp [hR.ne', hr.ne']; ring
    rw [hRHS]; linarith [show (0 : ℝ) ≤ 2 * (|n| : ℝ) ^ 2 / (4 * R ^ 3 * a ^ 2) by positivity]
  have hnum_le : (2 / (2 * R * ρ) ^ 2) * (3 * R / ρ ^ 2 + 3 * (|n| : ℝ) / ρ + (n : ℝ) ^ 2 / R) ≤
      (6 * R / (4 * R ^ 2 * a ^ 4)) *
        (1 + (2 * r / R) * (|n| : ℝ) + (2 * r / R) ^ 2 * (|n| : ℝ) ^ 2) := by
    rw [hn_sq]
    have hsplit : (2 / (2 * R * ρ) ^ 2) *
        (3 * R / ρ ^ 2 + 3 * (|n| : ℝ) / ρ + (|n| : ℝ) ^ 2 / R) =
        6 * R / (4 * R ^ 2 * ρ ^ 4) + 6 * (|n| : ℝ) / (4 * R ^ 2 * ρ ^ 3) +
          2 * (|n| : ℝ) ^ 2 / (4 * R ^ 3 * ρ ^ 2) := by
      field_simp [hR.ne', hρ.ne']
      ring
    rw [hsplit]; linarith
  have hexp_le : Real.exp (-((|n| : ℝ) * ρ / R)) ≤ Real.exp (-(a / R) * (|n| : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h1' : (a / R) * (|n| : ℝ) ≤ (|n| : ℝ) * ρ / R := by
      calc
        (a / R) * (|n| : ℝ) = (a * (|n| : ℝ)) / R := by ring
        _ ≤ (ρ * (|n| : ℝ)) / R :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right haρ (abs_nonneg _)) hR.le
        _ = (|n| : ℝ) * ρ / R := by ring
    linarith
  calc
    (2 / (2 * R * ρ) ^ 2) * (3 * R / ρ ^ 2 + 3 * (|n| : ℝ) / ρ + (n : ℝ) ^ 2 / R) *
        Real.exp (-((|n| : ℝ) * ρ / R))
      ≤ (6 * R / (4 * R ^ 2 * a ^ 4)) *
          (1 + (2 * r / R) * (|n| : ℝ) + (2 * r / R) ^ 2 * (|n| : ℝ) ^ 2) *
          Real.exp (-(a / R) * (|n| : ℝ)) :=
        mul_le_mul hnum_le hexp_le (Real.exp_nonneg _) (by positivity)
    _ = (6 * R / (4 * R ^ 2 * a ^ 4)) *
          ((1 + (2 * r / R) * (|n| : ℝ) + (2 * r / R) ^ 2 * (|n| : ℝ) ^ 2) *
            Real.exp (-(a / R) * (|n| : ℝ))) := by ring

private lemma summable_inv_mul_coulombFourierB_cexp {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    Summable (fun n : ℤ ↦
      (((1 / r) * coulombFourierB 1 R r n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) := by
  have hdom : Summable (fun n : ℤ ↦
      (1 / (2 * R * r ^ 3)) *
        ((1 + (r / R) * (|n| : ℝ) + 1 * (|n| : ℝ) ^ 2) * Real.exp (-(r / R) * (|n| : ℝ)))) :=
    (summable_quad_abs_mul_exp_neg_abs (r / R) 1 (div_pos hr hR)).mul_left (1 / (2 * R * r ^ 3))
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  have hphase : ‖Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))‖ = 1 := by
    have harg : Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ) =
        Complex.I * (((n : ℝ) * w / R : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp only [coulombFourierB_def, one_pow]
  have hnonpos : (1 / r) * (-(1 / (2 * R * r ^ 2)) * (1 + (|n| : ℝ) * r / R) *
      Real.exp (-((|n| : ℝ) * r / R))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [show 0 < 1 / (2 * R * r ^ 2) by positivity])
          (by positivity))
        (Real.exp_nonneg _))
  rw [abs_of_nonpos hnonpos]
  have hrew : -((1 / r) * (-(1 / (2 * R * r ^ 2)) * (1 + (|n| : ℝ) * r / R) *
      Real.exp (-((|n| : ℝ) * r / R)))) =
      (1 / (2 * R * r ^ 3)) * ((1 + (r / R) * (|n| : ℝ)) * Real.exp (-(r / R) * (|n| : ℝ))) := by
    have hexp : -((|n| : ℝ) * r / R) = -(r / R) * (|n| : ℝ) := by ring
    rw [hexp]
    field_simp [hr.ne', hR.ne']
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hsq : 0 ≤ (|n| : ℝ) ^ 2 := sq_nonneg _
  linarith

private lemma compactifiedCoulomb6_v1_eq_fourier (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (w : ℝ) :
    ((compactifiedCoulomb6ClosedForm q_e R r w).2 : ℂ) =
      ∑' n : ℤ,
        (-(q_e ^ 2 / (2 * R * r) ^ 2) *
            (3 * R / r ^ 2 + 3 * (|n| : ℝ) / r + (n : ℝ) ^ 2 / R) *
            Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  let a : ℝ := r / 2
  let b : ℝ := 2 * r
  have ha : 0 < a := by dsimp [a]; positivity
  have hr_mem : r ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let g : ℤ → ℝ → ℂ := fun n ρ ↦
    (((1 / ρ) * coulombFourierB 1 R ρ n : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))
  let g' : ℤ → ℝ → ℂ := fun n ρ ↦
    (((2 / (2 * R * ρ) ^ 2) * (3 * R / ρ ^ 2 + 3 * (|n| : ℝ) / ρ + (n : ℝ) ^ 2 / R) *
        Real.exp (-((|n| : ℝ) * ρ / R)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))
  let C : ℝ := 6 * R / (4 * R ^ 2 * a ^ 4)
  let u : ℤ → ℝ := fun n ↦
    C * ((1 + (2 * r / R) * (|n| : ℝ) + (2 * r / R) ^ 2 * (|n| : ℝ) ^ 2) *
      Real.exp (-(a / R) * (|n| : ℝ)))
  have hu_sum : Summable u :=
    (summable_quad_abs_mul_exp_neg_abs (2 * r / R) ((2 * r / R) ^ 2) (div_pos ha hR)).mul_left C
  have hg_deriv : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, HasDerivAt (g n) (g' n ρ) ρ := by
    intro n ρ hρ
    exact ((hasDerivAt_inv_mul_coulombFourierB (lt_trans ha hρ.1) hR n).ofReal_comp).mul_const
      (Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)))
  have hg'_bound : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, ‖g' n ρ‖ ≤ u n := by
    intro n ρ hρ
    have hphase : ‖Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))‖ = 1 := by
      have harg : Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ) =
          Complex.I * (((n : ℝ) * w / R : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact norm_inv_mul_coulombFourierB_deriv_le hR hr hρ.1.le n
  have hd_tsum : HasDerivAt (fun ρ ↦ ∑' n : ℤ, g n ρ) (∑' n : ℤ, g' n r) r :=
    hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound hr_mem (summable_inv_mul_coulombFourierB_cexp hr hR w) hr_mem
  have hev : (fun ρ ↦ ∑' n : ℤ, g n ρ) =ᶠ[𝓝 r]
      fun ρ ↦ (((1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w) : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    calc
      ∑' n : ℤ, g n ρ
        = ((1 / ρ : ℝ) : ℂ) * ∑' n : ℤ, (coulombFourierB 1 R ρ n : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          simp only [g, Complex.ofReal_mul, mul_assoc]
      _ = ((1 / ρ : ℝ) : ℂ) *
            ((compactifiedGradG R ρ w + compactifiedGradF R ρ w : ℝ) : ℂ) := by
          rw [← gradG_add_gradF_eq_fourier hρ hR w]
      _ = (((1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
  have hd_closed : HasDerivAt
      (fun ρ ↦ (((1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w) : ℝ) : ℂ))
      ((deriv (fun ρ ↦ (1 / ρ) * (compactifiedGradG R ρ w + compactifiedGradF R ρ w)) r : ℝ) : ℂ)
      r := by
    have hd1 := hasDerivAt_inv_mul_gradG_add_gradF hr hR w
    rw [← hd1.deriv] at hd1
    exact hd1.ofReal_comp
  have heq := (hd_tsum.congr_of_eventuallyEq hev.symm).unique hd_closed
  have hv1 := congrArg (fun x : ℝ ↦ (x : ℂ)) (compactifiedCoulomb6_v1_eq_deriv q_e hr hR w)
  calc
    ((compactifiedCoulomb6ClosedForm q_e R r w).2 : ℂ)
      = ((-q_e ^ 2 / 2 : ℝ) : ℂ) *
          ((deriv (fun ρ ↦ (1 / ρ) *
            (compactifiedGradG R ρ w + compactifiedGradF R ρ w)) r : ℝ) : ℂ) := by
        rw [hv1, Complex.ofReal_mul]
    _ = ((-q_e ^ 2 / 2 : ℝ) : ℂ) * ∑' n : ℤ, g' n r := by rw [← heq]
    _ = ∑' n : ℤ,
          (-(q_e ^ 2 / (2 * R * r) ^ 2) *
              (3 * R / r ^ 2 + 3 * (|n| : ℝ) / r + (n : ℝ) ^ 2 / R) *
              Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        simp only [g']
        have hreal : (-q_e ^ 2 / 2) *
            ((2 / (2 * R * r) ^ 2) *
              (3 * R / r ^ 2 + 3 * (|n| : ℝ) / r + (n : ℝ) ^ 2 / R) *
              Real.exp (-((|n| : ℝ) * r / R))) =
            -(q_e ^ 2 / (2 * R * r) ^ 2) *
              (3 * R / r ^ 2 + 3 * (|n| : ℝ) / r + (n : ℝ) ^ 2 / R) *
              Real.exp (-((|n| : ℝ) * r / R)) := by
          ring
        rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
        push_cast
        ring

/-- Exact `ℤ`-Fourier series expansions of both the commutative component `V_0(r, w)` and the
first-order noncommutative `\partial_0`-coefficient `V_1(r, w)` of the `D = 6` compactified
Coulomb potential for `0 < r` and `0 < R`. -/
theorem compactifiedCoulomb6_fourier (q_e : ℝ) {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    (((compactifiedCoulomb6ClosedForm q_e R r w).1 : ℂ) =
      ∑' n : ℤ,
        (-(q_e ^ 2 / (2 * R * r) ^ 2) * (R / r + (|n| : ℝ)) *
            Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) ∧
    (((compactifiedCoulomb6ClosedForm q_e R r w).2 : ℂ) =
      ∑' n : ℤ,
        (-(q_e ^ 2 / (2 * R * r) ^ 2) *
            (3 * R / r ^ 2 + 3 * (|n| : ℝ) / r + (n : ℝ) ^ 2 / R) *
            Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) :=
  ⟨compactifiedCoulomb6_v0_eq_fourier q_e hr hR w, compactifiedCoulomb6_v1_eq_fourier q_e hr hR w⟩

/-- Keeping the `n = 0` Fourier mode of the `D = 6` compactified Coulomb potential yields the
radial Schrödinger equation with `1 / r^3` and `1 / r^4` potential terms. -/
theorem compactifiedCoulomb6_radial_ode_zero_mode {m hbar R r : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (hR : R ≠ 0) (hr : r ≠ 0) (q_e E θ : ℝ) (ℓ : ℕ) (n : ℤ) (ψ : ℝ → ℝ) :
    let v0Zero := -(q_e ^ 2 / (2 * R * r) ^ 2) * (R / r + (|(0 : ℤ)| : ℝ)) *
      Real.exp (-((|(0 : ℤ)| : ℝ) * r / R))
    let v1Zero := -(q_e ^ 2 / (2 * R * r) ^ 2) *
      (3 * R / r ^ 2 + 3 * (|(0 : ℤ)| : ℝ) / r + ((0 : ℤ) : ℝ) ^ 2 / R) *
      Real.exp (-((|(0 : ℤ)| : ℝ) * r / R))
    (-(hbar ^ 2 / (2 * m)) *
        (deriv (deriv ψ) r + (2 / r) * deriv ψ r -
          hypersphericalEigenvalue 4 ℓ / r ^ 2 * ψ r + kkEigenvalue R n * ψ r) +
      (v0Zero + (θ * E / hbar) * v1Zero) * ψ r = E * ψ r ↔
      deriv (deriv ψ) r + (2 / r) * deriv ψ r +
        (-hypersphericalEigenvalue 4 ℓ / r ^ 2 - (n : ℝ) ^ 2 / R ^ 2 + 2 * m * E / hbar ^ 2 +
          2 * m * q_e ^ 2 / (4 * hbar ^ 2 * r ^ 3 * R) +
          3 * m * q_e ^ 2 * E * θ / (2 * hbar ^ 3 * r ^ 4 * R)) * ψ r = 0) := by
  intro v0Zero v1Zero
  have hv0 : v0Zero = -q_e ^ 2 / (4 * R * r ^ 3) := by
    dsimp [v0Zero]
    simp only [Int.cast_zero, abs_zero, add_zero, zero_mul, zero_div, neg_zero, Real.exp_zero,
      mul_one]
    field_simp [hR, hr]
    ring
  have hv1 : v1Zero = -3 * q_e ^ 2 / (4 * R * r ^ 4) := by
    dsimp [v1Zero]
    simp only [Int.cast_zero, abs_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, neg_zero, Real.exp_zero, mul_one]
    field_simp [hR, hr]
    ring
  rw [hv0, hv1, kkEigenvalue_def]
  constructor
  · intro h
    have hmul : (-2 * m / hbar ^ 2) *
        (-(hbar ^ 2 / (2 * m)) *
            (deriv (deriv ψ) r + (2 / r) * deriv ψ r -
              hypersphericalEigenvalue 4 ℓ / r ^ 2 * ψ r + -((n : ℝ) ^ 2 / R ^ 2) * ψ r) +
          (-q_e ^ 2 / (4 * R * r ^ 3) + (θ * E / hbar) * (-3 * q_e ^ 2 / (4 * R * r ^ 4))) *
            ψ r - E * ψ r) = 0 := by
      rw [sub_eq_zero.mpr h, mul_zero]
    convert hmul using 1
    field_simp [hm, hhbar, hR, hr]
    ring
  · intro h
    have hmul : (-hbar ^ 2 / (2 * m)) *
        (deriv (deriv ψ) r + (2 / r) * deriv ψ r +
          (-hypersphericalEigenvalue 4 ℓ / r ^ 2 - (n : ℝ) ^ 2 / R ^ 2 + 2 * m * E / hbar ^ 2 +
            2 * m * q_e ^ 2 / (4 * hbar ^ 2 * r ^ 3 * R) +
            3 * m * q_e ^ 2 * E * θ / (2 * hbar ^ 3 * r ^ 4 * R)) * ψ r) = 0 := by
      rw [h, mul_zero]
    apply sub_eq_zero.mp
    convert hmul using 1
    field_simp [hm, hhbar, hR, hr]
    ring

end Papers.arxiv_1602_04610
