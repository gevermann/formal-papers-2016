module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tillay, "Spectra of Half-Infinite
   Quantum Graph Tubes", arXiv:1601.05029 (v1), https://arxiv.org/abs/1601.05029. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1601_05029.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dispersion Polynomial Multiplicity and Branch Bounds

This module formalizes the polynomial and Laurent polynomial forms of the Floquet dispersion
equation (`arXiv:1601.05029v1`), the counterexample and disproof of the unguarded
simple-root claim at `α = β = 1, η = -1`, sharp simple-root repairs for `0 < α < β` and
`α = β = 1, η ≠ -1`, splitting and `2 * β` root counting, and `2 * β` branch bounds, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_1601_05029

section PolynomialAndLaurent

/-- Evaluation of `dispersionLaurent α β η μ` at a nonzero complex number `z`. -/
theorem dispersionLaurent_eval₂ {α β : ℕ} {η μ z : ℂ} (hz : z ≠ 0) :
    (dispersionLaurent α β η μ).eval₂ (RingHom.id ℂ) (Units.mk0 z hz) =
      z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α - 4 * Complex.cos μ := by
  rw [dispersionLaurent_def]
  simp only [map_add, map_sub, map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C,
    RingHom.id_apply, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    Units.val_mk0, inv_pow]

/-- Evaluation of `dispersionPoly α β η μ` at a nonzero `z` equals `z ^ β` times the Laurent
dispersion expression when `α ≤ β`. -/
theorem dispersionPoly_eval {α β : ℕ} (hαβ : α ≤ β) {η μ z : ℂ} (hz : z ≠ 0) :
    (dispersionPoly α β η μ).eval z =
      z ^ β * (z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α - 4 * Complex.cos μ) := by
  rw [dispersionPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  have h1 : z ^ β * z ^ β = z ^ (2 * β) := by rw [← pow_add, two_mul]
  have h2 : z ^ β * (z⁻¹) ^ β = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  have h3 : z ^ β * (η * z ^ α) = η * z ^ (β + α) := by rw [mul_left_comm, ← pow_add]
  have h4 : z ^ β * (η⁻¹ * (z⁻¹) ^ α) = η⁻¹ * z ^ (β - α) := by
    have hsplit : β = (β - α) + α := (Nat.sub_add_cancel hαβ).symm
    calc
      z ^ β * (η⁻¹ * (z⁻¹) ^ α) = η⁻¹ * (z ^ ((β - α) + α) * (z⁻¹) ^ α) := by
        rw [← hsplit]; ring
      _ = η⁻¹ * (z ^ (β - α) * (z * z⁻¹) ^ α) := by rw [pow_add, mul_pow]; ring
      _ = η⁻¹ * z ^ (β - α) := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]
  calc
    z ^ (2 * β) + η * z ^ (β + α) - 4 * Complex.cos μ * z ^ β + η⁻¹ * z ^ (β - α) + 1
        = z ^ β * z ^ β + z ^ β * (z⁻¹) ^ β + z ^ β * (η * z ^ α) +
            z ^ β * (η⁻¹ * (z⁻¹) ^ α) - z ^ β * (4 * Complex.cos μ) := by
          rw [h1, h2, h3, h4]; ring
    _ = z ^ β * (z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α - 4 * Complex.cos μ) := by
          ring

/-- Compatibility between `dispersionPoly` and `dispersionLaurent` at any `z ≠ 0` for `α ≤ β`. -/
theorem dispersionPoly_eval_eq_pow_mul_laurent {α β : ℕ} (hαβ : α ≤ β) {η μ z : ℂ}
    (hz : z ≠ 0) :
    (dispersionPoly α β η μ).eval z =
      z ^ β * (dispersionLaurent α β η μ).eval₂ (RingHom.id ℂ) (Units.mk0 z hz) := by
  rw [dispersionPoly_eval hαβ hz, dispersionLaurent_eval₂ hz]

/-- On `ℂ*`, roots of `dispersionPoly α β η μ` coincide with solutions of the single-variable
dispersion equation when `α ≤ β`. -/
theorem dispersionPoly_isRoot_iff {α β : ℕ} (hαβ : α ≤ β) {η μ z : ℂ} (hz : z ≠ 0) :
    (dispersionPoly α β η μ).IsRoot z ↔
      z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α = 4 * Complex.cos μ := by
  rw [Polynomial.IsRoot, dispersionPoly_eval hαβ hz, mul_eq_zero,
    or_iff_right (pow_ne_zero β hz), sub_eq_zero]

private theorem z_mul_derivative_X_pow (n : ℕ) (z : ℂ) :
    z * ((Polynomial.X ^ n : Polynomial ℂ).derivative.eval z) = (n : ℂ) * z ^ n := by
  rcases n with _ | n
  · simp
  · simp only [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_left_comm, ← pow_succ']

/-- Derivative formula at a nonzero root `z` of the single-variable dispersion equation. -/
theorem dispersionPoly_derivative_eval_of_isRoot {α β : ℕ} (hαβ : α ≤ β) {η μ z : ℂ}
    (hz : z ≠ 0)
    (hroot : z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α = 4 * Complex.cos μ) :
    z * (dispersionPoly α β η μ).derivative.eval z =
      z ^ β * ((β : ℂ) * (z ^ β - (z⁻¹) ^ β) +
        (α : ℂ) * (η * z ^ α - η⁻¹ * (z⁻¹) ^ α)) := by
  rw [dispersionPoly_def]
  have hderiv :
      z * (Polynomial.X ^ (2 * β) + Polynomial.C η * Polynomial.X ^ (β + α) -
        Polynomial.C (4 * Complex.cos μ) * Polynomial.X ^ β +
        Polynomial.C η⁻¹ * Polynomial.X ^ (β - α) + 1).derivative.eval z =
      ((2 * β : ℕ) : ℂ) * z ^ (2 * β) +
        η * ((β + α : ℕ) : ℂ) * z ^ (β + α) -
        4 * Complex.cos μ * (β : ℂ) * z ^ β +
        η⁻¹ * ((β - α : ℕ) : ℂ) * z ^ (β - α) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_one, add_zero, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_add, mul_sub, mul_add]
    simp only [mul_left_comm z]
    rw [z_mul_derivative_X_pow, z_mul_derivative_X_pow, z_mul_derivative_X_pow,
      z_mul_derivative_X_pow]
    ring
  rw [hderiv]
  have hsub : ((β - α : ℕ) : ℂ) = (β : ℂ) - (α : ℂ) := Nat.cast_sub hαβ
  have h1 : z ^ (2 * β) = z ^ β * z ^ β := by rw [two_mul, pow_add]
  have h3 : z ^ (β + α) = z ^ β * z ^ α := pow_add z β α
  have h4 : z ^ (β - α) = z ^ β * (z⁻¹) ^ α := by
    have hsplit : β = (β - α) + α := (Nat.sub_add_cancel hαβ).symm
    calc
      z ^ (β - α) = z ^ (β - α) * (z * z⁻¹) ^ α := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]
      _ = z ^ ((β - α) + α) * (z⁻¹) ^ α := by rw [pow_add, mul_pow]; ring
      _ = z ^ β * (z⁻¹) ^ α := by rw [← hsplit]
  rw [h1, h3, h4, ← hroot, hsub]
  push_cast
  ring

end PolynomialAndLaurent

section UnguardedClaimCounterexample

/-- Explicit counterexample at `α = 1, β = 1, δ = 2, ℓ = 1, μ = π / 2, z = 2`: all stated
hypotheses (including `sin μ ≠ 0`) hold, yet `dispersionPoly` is identically zero and
`rootMultiplicity z = 0 ≠ 1`. -/
theorem literal_zequation_simple_root_counterexample :
    let α : ℕ := 1
    let β : ℕ := 1
    let δ : ℕ := 2
    let ℓ : ℕ := 1
    let μ : ℂ := Real.pi / 2
    let z : ℂ := 2
    0 < α ∧ 0 < β ∧ Nat.Coprime α β ∧ 0 < δ ∧ ℓ < δ ∧ Complex.sin μ ≠ 0 ∧
      z ≠ 0 ∧ ‖z‖ ≠ 1 ∧
      z ^ β + (z⁻¹) ^ β + etaParam β δ ℓ * z ^ α + (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α =
        4 * Complex.cos μ ∧
      dispersionPoly α β (etaParam β δ ℓ) μ = 0 ∧
      (dispersionPoly α β (etaParam β δ ℓ) μ).rootMultiplicity z = 0 ∧
      (dispersionPoly α β (etaParam β δ ℓ) μ).rootMultiplicity z ≠ 1 ∧
      (β : ℂ) * (z ^ β - (z⁻¹) ^ β) +
        (α : ℂ) * (etaParam β δ ℓ * z ^ α - (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α) = 0 := by
  dsimp only
  have hη : etaParam 1 2 1 = -1 := by
    rw [etaParam_apply, chi_apply]
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * (((-(1 : ℕ) : ℝ) / ((1 : ℕ) * (2 : ℕ) : ℝ) : ℝ) : ℂ) =
          -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hsin : Complex.sin ((Real.pi : ℂ) / 2) ≠ 0 := by
    have hs : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by simp
    rw [hs]; exact one_ne_zero
  have hcos : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by simp
  have hpoly : dispersionPoly 1 1 (etaParam 1 2 1) (Real.pi / 2) = 0 := by
    rw [dispersionPoly_def]; dsimp only; rw [hη, hcos]
    simp only [mul_one, Nat.reduceAdd, Nat.sub_self, pow_zero, pow_one, inv_neg, inv_one,
      mul_zero, Polynomial.C_0, zero_mul, sub_zero, Polynomial.C_neg, Polynomial.C_1]
    ring
  have hnorm : ‖(2 : ℂ)‖ ≠ 1 := by norm_num
  refine ⟨by decide, by decide, by decide, by decide, by decide, hsin, by norm_num, hnorm, ?_,
    hpoly, ?_, ?_, ?_⟩
  · rw [hη, hcos]; norm_num
  · rw [hpoly, Polynomial.rootMultiplicity_zero]
  · rw [hpoly, Polynomial.rootMultiplicity_zero]; decide
  · rw [hη]; norm_num

/-- Direct negation of the unguarded simple-root assertion when `α = β` and `η = -1` are not
excluded, even with `Complex.sin μ ≠ 0`. -/
theorem not_literal_zequation_simple_root :
    ¬ (∀ α β δ ℓ : ℕ, 0 < α → 0 < β → Nat.Coprime α β → 0 < δ → ℓ < δ →
      ∀ μ z : ℂ, Complex.sin μ ≠ 0 → z ≠ 0 → ‖z‖ ≠ 1 →
        z ^ β + (z⁻¹) ^ β + etaParam β δ ℓ * z ^ α + (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α =
          4 * Complex.cos μ →
        (dispersionPoly α β (etaParam β δ ℓ) μ).rootMultiplicity z = 1) := by
  intro h
  rcases literal_zequation_simple_root_counterexample with
    ⟨hα, hβ, hcop, hδ, hℓ, hsin, hz0, hznorm, heq, _, _, hne, _⟩
  exact hne (h 1 1 2 1 hα hβ hcop hδ hℓ (Real.pi / 2) 2 hsin hz0 hznorm heq)

end UnguardedClaimCounterexample

section SimpleRootRepair

private lemma sum_pow_inv_pow_strictMono {t : ℝ} (ht : 1 < t) {α β : ℕ}
    (hα : 0 < α) (hαβ : α < β) :
    0 < t ^ α + t⁻¹ ^ α ∧ t ^ α + t⁻¹ ^ α < t ^ β + t⁻¹ ^ β := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hpowα : 1 < t ^ α := one_lt_pow₀ ht hα.ne'
  have hinvpowβ : t⁻¹ ^ β < 1 := pow_lt_one₀ (inv_nonneg.mpr ht0.le) hinv_lt (hα.trans hαβ).ne'
  have hdiff1 : 0 < t ^ α - t⁻¹ ^ β := sub_pos.mpr (hinvpowβ.trans hpowα)
  have hdiff2 : 0 < t ^ (β - α) - 1 := sub_pos.mpr (one_lt_pow₀ ht (Nat.sub_pos_of_lt hαβ).ne')
  have hsplit : α + (β - α) = β := Nat.add_sub_of_le hαβ.le
  have h1 : t ^ α * t ^ (β - α) = t ^ β := by rw [← pow_add, hsplit]
  have h2 : t⁻¹ ^ β * t ^ (β - α) = t⁻¹ ^ α := by
    calc
      t⁻¹ ^ β * t ^ (β - α) = t⁻¹ ^ (α + (β - α)) * t ^ (β - α) := by rw [hsplit]
      _ = t⁻¹ ^ α * (t⁻¹ * t) ^ (β - α) := by rw [pow_add, mul_pow]; ring
      _ = t⁻¹ ^ α := by rw [inv_mul_cancel₀ ht0.ne', one_pow, mul_one]
  have hid : (t ^ β + t⁻¹ ^ β) - (t ^ α + t⁻¹ ^ α) = (t ^ α - t⁻¹ ^ β) * (t ^ (β - α) - 1) := by
    calc
      (t ^ β + t⁻¹ ^ β) - (t ^ α + t⁻¹ ^ α)
          = (t ^ α * t ^ (β - α) + t⁻¹ ^ β) - (t ^ α + t⁻¹ ^ β * t ^ (β - α)) := by rw [h1, h2]
      _ = (t ^ α - t⁻¹ ^ β) * (t ^ (β - α) - 1) := by ring
  refine ⟨by positivity, sub_pos.mp ?_⟩
  rw [hid]; exact mul_pos hdiff1 hdiff2

private lemma sub_pow_inv_pow_strictMono {t : ℝ} (ht : 1 < t) {α β : ℕ}
    (hα : 0 < α) (hαβ : α < β) :
    0 < t ^ α - t⁻¹ ^ α ∧ t ^ α - t⁻¹ ^ α < t ^ β - t⁻¹ ^ β := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have h1 : t ^ α < t ^ β := pow_lt_pow_right₀ ht hαβ
  have h2 : t⁻¹ ^ β < t⁻¹ ^ α := pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr ht0) hinv_lt hαβ
  have h3 : t⁻¹ ^ α < 1 := pow_lt_one₀ (inv_nonneg.mpr ht0.le) hinv_lt hα.ne'
  exact ⟨sub_pos.mpr (h3.trans (one_lt_pow₀ ht hα.ne')), by linarith⟩

private lemma ellipse_radii_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {α β : ℕ}
    (hα : 0 < α) (hαβ : α < β) :
    0 ≤ (α : ℝ) * |r ^ α - r⁻¹ ^ α| ∧
      (α : ℝ) * |r ^ α - r⁻¹ ^ α| < (β : ℝ) * |r ^ β - r⁻¹ ^ β| ∧
      0 < (α : ℝ) * (r ^ α + r⁻¹ ^ α) ∧
      (α : ℝ) * (r ^ α + r⁻¹ ^ α) < (β : ℝ) * (r ^ β + r⁻¹ ^ β) := by
  have hαR : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have hαβR : (α : ℝ) < β := Nat.cast_lt.mpr hαβ
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · have ht : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hlt
    obtain ⟨hs0, hs⟩ := sum_pow_inv_pow_strictMono ht hα hαβ
    obtain ⟨hd0, hd⟩ := sub_pow_inv_pow_strictMono ht hα hαβ
    have ha_sum : r⁻¹ ^ α + (r⁻¹)⁻¹ ^ α = r ^ α + r⁻¹ ^ α := by rw [inv_inv, add_comm]
    have hb_sum : r⁻¹ ^ β + (r⁻¹)⁻¹ ^ β = r ^ β + r⁻¹ ^ β := by rw [inv_inv, add_comm]
    have ha_abs : |r ^ α - r⁻¹ ^ α| = r⁻¹ ^ α - (r⁻¹)⁻¹ ^ α := by
      rw [inv_inv, abs_sub_comm, abs_of_pos]; simpa [inv_inv] using hd0
    have hb_abs : |r ^ β - r⁻¹ ^ β| = r⁻¹ ^ β - (r⁻¹)⁻¹ ^ β := by
      rw [inv_inv, abs_sub_comm, abs_of_pos]; simpa [inv_inv] using hd0.trans hd
    rw [ha_sum] at hs0 hs; rw [hb_sum] at hs; rw [ha_abs, hb_abs]
    refine ⟨mul_nonneg hαR.le hd0.le, mul_lt_mul' hαβR.le hd hd0.le (hαR.trans hαβR),
      mul_pos hαR hs0, mul_lt_mul' hαβR.le hs hs0.le (hαR.trans hαβR)⟩
  · obtain ⟨hs0, hs⟩ := sum_pow_inv_pow_strictMono hgt hα hαβ
    obtain ⟨hd0, hd⟩ := sub_pow_inv_pow_strictMono hgt hα hαβ
    rw [abs_of_pos hd0, abs_of_pos (hd0.trans hd)]
    refine ⟨mul_nonneg hαR.le hd0.le, mul_lt_mul' hαβR.le hd hd0.le (hαR.trans hαβR),
      mul_pos hαR hs0, mul_lt_mul' hαβR.le hs hs0.le (hαR.trans hαβR)⟩

private lemma inv_eq_star_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u⁻¹ = star u := by
  have hmul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  exact inv_eq_of_mul_eq_one_right hmul

private lemma unit_circle_twist_split_pow {η w : ℂ} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (n : ℕ)
    (r : ℝ) :
    let z := (r : ℂ) * w
    let v := η * w ^ n
    v.re ^ 2 + v.im ^ 2 = 1 ∧
      (η * z ^ n - η⁻¹ * (z⁻¹) ^ n).re = (r ^ n - r⁻¹ ^ n) * v.re ∧
      (η * z ^ n - η⁻¹ * (z⁻¹) ^ n).im = (r ^ n + r⁻¹ ^ n) * v.im := by
  have hv_norm : ‖η * w ^ n‖ = 1 := by rw [norm_mul, norm_pow, hη, hw, one_pow, mul_one]
  have hcs : (η * w ^ n).re ^ 2 + (η * w ^ n).im ^ 2 = 1 := by
    have hns : Complex.normSq (η * w ^ n) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hv_norm, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  have hstar : η⁻¹ * (w⁻¹) ^ n = star (η * w ^ n) := by
    rw [inv_eq_star_of_norm_eq_one hη, inv_eq_star_of_norm_eq_one hw, ← star_pow, star_mul,
      mul_comm]
  have hterm1 : η * ((r : ℂ) * w) ^ n = ((r ^ n : ℝ) : ℂ) * (η * w ^ n) := by
    rw [mul_pow, Complex.ofReal_pow]; ring
  have hterm2 : η⁻¹ * (((r : ℂ) * w)⁻¹) ^ n = ((r⁻¹ ^ n : ℝ) : ℂ) * star (η * w ^ n) := by
    rw [mul_inv, mul_pow, ← Complex.ofReal_inv, Complex.ofReal_pow, ← hstar]; ring
  refine ⟨hcs, ?_, ?_⟩
  · rw [hterm1, hterm2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.star_def, Complex.conj_re]; ring
  · rw [hterm1, hterm2, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      Complex.star_def, Complex.conj_im]; ring

private lemma ellipse_nonintersect {A₁ B₁ A₂ B₂ c₁ s₁ c₂ s₂ : ℝ}
    (hA₂ : 0 ≤ A₂) (hAlt : A₂ < A₁) (hB₂ : 0 < B₂) (hBlt : B₂ < B₁)
    (hcs1 : c₁ ^ 2 + s₁ ^ 2 = 1) (hcs2 : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hsq_re : A₁ ^ 2 * c₁ ^ 2 = A₂ ^ 2 * c₂ ^ 2)
    (hsq_im : B₁ ^ 2 * s₁ ^ 2 = B₂ ^ 2 * s₂ ^ 2) : False := by
  have hA₁ : 0 < A₁ := hA₂.trans_lt hAlt
  have hB₁ : 0 < B₁ := hB₂.trans hBlt
  have hAsq : A₂ ^ 2 < A₁ ^ 2 := sq_lt_sq' (by linarith) hAlt
  have hBsq : B₂ ^ 2 < B₁ ^ 2 := sq_lt_sq' (by linarith) hBlt
  have hcomb : A₁ ^ 2 * B₁ ^ 2 = B₁ ^ 2 * (A₂ ^ 2 * c₂ ^ 2) + A₁ ^ 2 * (B₂ ^ 2 * s₂ ^ 2) := by
    calc
      A₁ ^ 2 * B₁ ^ 2 = A₁ ^ 2 * B₁ ^ 2 * (c₁ ^ 2 + s₁ ^ 2) := by rw [hcs1, mul_one]
      _ = B₁ ^ 2 * (A₁ ^ 2 * c₁ ^ 2) + A₁ ^ 2 * (B₁ ^ 2 * s₁ ^ 2) := by ring
      _ = B₁ ^ 2 * (A₂ ^ 2 * c₂ ^ 2) + A₁ ^ 2 * (B₂ ^ 2 * s₂ ^ 2) := by rw [hsq_re, hsq_im]
  have hrhs : B₁ ^ 2 * (A₁ ^ 2 * c₂ ^ 2) + A₁ ^ 2 * (B₁ ^ 2 * s₂ ^ 2) = A₁ ^ 2 * B₁ ^ 2 := by
    calc
      B₁ ^ 2 * (A₁ ^ 2 * c₂ ^ 2) + A₁ ^ 2 * (B₁ ^ 2 * s₂ ^ 2)
          = A₁ ^ 2 * B₁ ^ 2 * (c₂ ^ 2 + s₂ ^ 2) := by ring
      _ = A₁ ^ 2 * B₁ ^ 2 := by rw [hcs2, mul_one]
  have h1 : B₁ ^ 2 * (A₂ ^ 2 * c₂ ^ 2) ≤ B₁ ^ 2 * (A₁ ^ 2 * c₂ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAsq.le (sq_nonneg c₂)) (sq_nonneg B₁)
  have h2 : A₁ ^ 2 * (B₂ ^ 2 * s₂ ^ 2) ≤ A₁ ^ 2 * (B₁ ^ 2 * s₂ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBsq.le (sq_nonneg s₂)) (sq_nonneg A₁)
  by_cases hc0 : c₂ = 0
  · have hs0 : 0 < s₂ ^ 2 := by rw [hc0, zero_pow two_ne_zero, zero_add] at hcs2; linarith
    have h2lt : A₁ ^ 2 * (B₂ ^ 2 * s₂ ^ 2) < A₁ ^ 2 * (B₁ ^ 2 * s₂ ^ 2) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hBsq hs0) (sq_pos_of_pos hA₁)
    linarith
  · have hc0' : 0 < c₂ ^ 2 := sq_pos_of_ne_zero hc0
    have h1lt : B₁ ^ 2 * (A₂ ^ 2 * c₂ ^ 2) < B₁ ^ 2 * (A₁ ^ 2 * c₂ ^ 2) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hAsq hc0') (sq_pos_of_pos hB₁)
    linarith

/-- Non-intersection of the two derivative ellipses when `0 < α < β`, `‖η‖ = 1`, `z ≠ 0`, and
`‖z‖ ≠ 1`. -/
theorem zequation3_deriv_ne_zero_of_lt {α β : ℕ} (hα : 0 < α) (hαβ : α < β) {η z : ℂ}
    (hη : ‖η‖ = 1) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1) :
    (β : ℂ) * (z ^ β - (z⁻¹) ^ β) ≠ -(α : ℂ) * (η * z ^ α - η⁻¹ * (z⁻¹) ^ α) := by
  intro heq
  have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hw : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne']
  have hzw : z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) := by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')]
  obtain ⟨hcs1, hre1, him1⟩ := unit_circle_twist_split_pow norm_one hw β ‖z‖
  obtain ⟨hcs2, hre2, him2⟩ := unit_circle_twist_split_pow hη hw α ‖z‖
  simp only [one_mul, inv_one] at hcs1 hre1 him1
  rw [← hzw] at hre1 him1 hre2 him2
  obtain ⟨hA₂_nn, hA_lt, hB₂_pos, hB_lt⟩ := ellipse_radii_lt hr0 hz1 hα hαβ
  have hre_real : (β : ℝ) * (‖z‖ ^ β - ‖z‖⁻¹ ^ β) * ((z / (‖z‖ : ℂ)) ^ β).re =
      -((α : ℝ) * (‖z‖ ^ α - ‖z‖⁻¹ ^ α) * (η * (z / (‖z‖ : ℂ)) ^ α).re) := by
    have hre_eq := congrArg Complex.re heq
    have hl : ((β : ℂ) * (z ^ β - (z⁻¹) ^ β)).re =
        (β : ℝ) * (‖z‖ ^ β - ‖z‖⁻¹ ^ β) * ((z / (‖z‖ : ℂ)) ^ β).re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hre1]; ring
    have hr' : (-(α : ℂ) * (η * z ^ α - η⁻¹ * (z⁻¹) ^ α)).re =
        -((α : ℝ) * (‖z‖ ^ α - ‖z‖⁻¹ ^ α) * (η * (z / (‖z‖ : ℂ)) ^ α).re) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.re_ofReal_mul, hre2]; ring
    linarith
  have him_real : ((β : ℝ) * (‖z‖ ^ β + ‖z‖⁻¹ ^ β)) * ((z / (‖z‖ : ℂ)) ^ β).im =
      -(((α : ℝ) * (‖z‖ ^ α + ‖z‖⁻¹ ^ α)) * (η * (z / (‖z‖ : ℂ)) ^ α).im) := by
    have him_eq := congrArg Complex.im heq
    have hl : ((β : ℂ) * (z ^ β - (z⁻¹) ^ β)).im =
        ((β : ℝ) * (‖z‖ ^ β + ‖z‖⁻¹ ^ β)) * ((z / (‖z‖ : ℂ)) ^ β).im := by
      rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, him1]; ring
    have hr' : (-(α : ℂ) * (η * z ^ α - η⁻¹ * (z⁻¹) ^ α)).im =
        -(((α : ℝ) * (‖z‖ ^ α + ‖z‖⁻¹ ^ α)) * (η * (z / (‖z‖ : ℂ)) ^ α).im) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.im_ofReal_mul, him2]; ring
    linarith
  have hsq_re : ((β : ℝ) * |‖z‖ ^ β - ‖z‖⁻¹ ^ β|) ^ 2 * ((z / (‖z‖ : ℂ)) ^ β).re ^ 2 =
      ((α : ℝ) * |‖z‖ ^ α - ‖z‖⁻¹ ^ α|) ^ 2 * (η * (z / (‖z‖ : ℂ)) ^ α).re ^ 2 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hre_real
    simp only [mul_pow, sq_abs, neg_sq] at hsq ⊢
    exact hsq
  have hsq_im : ((β : ℝ) * (‖z‖ ^ β + ‖z‖⁻¹ ^ β)) ^ 2 * ((z / (‖z‖ : ℂ)) ^ β).im ^ 2 =
      ((α : ℝ) * (‖z‖ ^ α + ‖z‖⁻¹ ^ α)) ^ 2 * (η * (z / (‖z‖ : ℂ)) ^ α).im ^ 2 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) him_real
    simp only [mul_pow, neg_sq] at hsq ⊢
    exact hsq
  exact ellipse_nonintersect hA₂_nn hA_lt hB₂_pos hB_lt hcs1 hcs2 hsq_re hsq_im

private lemma natDegree_eq_of_coeff {p : Polynomial ℂ} {d : ℕ} (hd : p.coeff d ≠ 0)
    (hgt : ∀ k, d < k → p.coeff k = 0) : p ≠ 0 ∧ p.natDegree = d := by
  have hp0 : p ≠ 0 := fun h ↦ hd (by simp [h])
  have hle : p.natDegree ≤ d := by rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt
  exact ⟨hp0, le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hd)⟩

private lemma coeff_dispersionPoly (α β : ℕ) (η μ : ℂ) (k : ℕ) :
    (dispersionPoly α β η μ).coeff k =
      (if k = 2 * β then 1 else 0) + η * (if k = β + α then 1 else 0) -
        4 * Complex.cos μ * (if k = β then 1 else 0) +
        η⁻¹ * (if k = β - α then 1 else 0) + (if k = 0 then 1 else 0) := by
  rw [dispersionPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma coeff_dispersionPoly_eq_zero_of_gt {α β k : ℕ} (hk2 : 2 * β < k)
    (hk1 : β + α < k) (η μ : ℂ) : (dispersionPoly α β η μ).coeff k = 0 := by
  rw [coeff_dispersionPoly, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  ring

/-- Non-vanishing of `dispersionPoly α β η μ` whenever `α < β`. -/
theorem dispersionPoly_ne_zero_of_lt {α β : ℕ} (hαβ : α < β) (η μ : ℂ) :
    dispersionPoly α β η μ ≠ 0 := by
  have hne : (dispersionPoly α β η μ).coeff (2 * β) ≠ 0 := by
    rw [coeff_dispersionPoly, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    norm_num
  exact fun h ↦ hne (by simp [h])

/-- Exact degree `2 * β` of `dispersionPoly α β η μ` whenever `α < β`. -/
theorem dispersionPoly_natDegree_of_lt {α β : ℕ} (hαβ : α < β) (η μ : ℂ) :
    (dispersionPoly α β η μ).natDegree = 2 * β := by
  refine (natDegree_eq_of_coeff (d := 2 * β) ?_ ?_).2
  · rw [coeff_dispersionPoly, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    norm_num
  · intro k hk
    exact coeff_dispersionPoly_eq_zero_of_gt hk (by omega) η μ

/-- Over the algebraically closed field `ℂ`, `dispersionPoly α β η μ` splits into linear
factors. -/
theorem dispersionPoly_splits_of_lt (α β : ℕ) (η μ : ℂ) :
    (dispersionPoly α β η μ).Splits :=
  IsAlgClosed.splits _

/-- Counting with multiplicity, `dispersionPoly α β η μ` has `2 * β` complex roots when
`α < β`. -/
theorem card_roots_dispersionPoly_of_lt {α β : ℕ} (hαβ : α < β) (η μ : ℂ) :
    (dispersionPoly α β η μ).roots.card = 2 * β := by
  rw [← (dispersionPoly_splits_of_lt α β η μ).natDegree_eq_card_roots,
    dispersionPoly_natDegree_of_lt hαβ η μ]

private lemma dispersionPoly_rootMultiplicity_eq_one_of_deriv {α β : ℕ} (hαβ : α ≤ β)
    {η μ z : ℂ} (hp0 : dispersionPoly α β η μ ≠ 0) (hz0 : z ≠ 0)
    (hroot : z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α = 4 * Complex.cos μ)
    (hderiv : (β : ℂ) * (z ^ β - (z⁻¹) ^ β) ≠ -(α : ℂ) * (η * z ^ α - η⁻¹ * (z⁻¹) ^ α)) :
    (dispersionPoly α β η μ).IsRoot z ∧
      (dispersionPoly α β η μ).derivative.eval z ≠ 0 ∧
      (dispersionPoly α β η μ).rootMultiplicity z = 1 := by
  have hzr : (dispersionPoly α β η μ).IsRoot z := (dispersionPoly_isRoot_iff hαβ hz0).mpr hroot
  have hzd : (dispersionPoly α β η μ).derivative.eval z ≠ 0 := by
    intro hd
    have hmul := dispersionPoly_derivative_eval_of_isRoot hαβ hz0 hroot
    rw [hd, mul_zero] at hmul
    have hsum0 : (β : ℂ) * (z ^ β - (z⁻¹) ^ β) + (α : ℂ) * (η * z ^ α - η⁻¹ * (z⁻¹) ^ α) = 0 :=
      (mul_eq_zero.mp hmul.symm).resolve_left (pow_ne_zero β hz0)
    apply hderiv
    linear_combination hsum0
  have hpos : 0 < (dispersionPoly α β η μ).rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos hp0).mpr hzr
  have hnotlt : ¬(1 < (dispersionPoly α β η μ).rootMultiplicity z) := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0]
    rintro ⟨_, hd'⟩
    exact hzd hd'
  exact ⟨hzr, hzd, le_antisymm (Nat.not_lt.mp hnotlt) hpos⟩

/-- Sharp simple-root repair for `0 < α < β`, `‖η‖ = 1`, `z ≠ 0`, and `‖z‖ ≠ 1`. -/
theorem dispersionPoly_rootMultiplicity_eq_one_of_lt {α β : ℕ} (hα : 0 < α) (hαβ : α < β)
    {η μ z : ℂ} (hη : ‖η‖ = 1) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1)
    (hroot : z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α = 4 * Complex.cos μ) :
    (dispersionPoly α β η μ).IsRoot z ∧
      (dispersionPoly α β η μ).derivative.eval z ≠ 0 ∧
      (dispersionPoly α β η μ).rootMultiplicity z = 1 :=
  dispersionPoly_rootMultiplicity_eq_one_of_deriv hαβ.le
    (dispersionPoly_ne_zero_of_lt hαβ η μ) hz0 hroot
    (zequation3_deriv_ne_zero_of_lt hα hαβ hη hz0 hz1)

/-- Non-vanishing of `dispersionPoly 1 1 η μ` when `η ≠ -1`. -/
theorem dispersionPoly_ne_zero_of_one_one {η : ℂ} (hη : η ≠ -1) (μ : ℂ) :
    dispersionPoly 1 1 η μ ≠ 0 := by
  have h1η : 1 + η ≠ 0 := fun h ↦ hη (by linear_combination h)
  have hne : (dispersionPoly 1 1 η μ).coeff 2 ≠ 0 := by
    rw [coeff_dispersionPoly]
    norm_num
    simpa using h1η
  exact fun h ↦ hne (by simp [h])

/-- Degree `2` of `dispersionPoly 1 1 η μ` when `η ≠ -1`. -/
theorem dispersionPoly_natDegree_of_one_one {η : ℂ} (hη : η ≠ -1) (μ : ℂ) :
    (dispersionPoly 1 1 η μ).natDegree = 2 := by
  have h1η : 1 + η ≠ 0 := fun h ↦ hη (by linear_combination h)
  refine (natDegree_eq_of_coeff (d := 2) ?_ ?_).2
  · rw [coeff_dispersionPoly]
    norm_num
    simpa using h1η
  · intro k hk
    exact coeff_dispersionPoly_eq_zero_of_gt hk hk η μ

/-- Sharp simple-root repair for `α = β = 1` when `η ≠ -1`, `‖η‖ = 1`, `z ≠ 0`, and `‖z‖ ≠ 1`. -/
theorem dispersionPoly_rootMultiplicity_eq_one_of_one_one {η μ z : ℂ} (hη : ‖η‖ = 1)
    (hη_ne : η ≠ -1) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1)
    (hroot : z ^ 1 + (z⁻¹) ^ 1 + η * z ^ 1 + η⁻¹ * (z⁻¹) ^ 1 = 4 * Complex.cos μ) :
    (dispersionPoly 1 1 η μ).IsRoot z ∧
      (dispersionPoly 1 1 η μ).derivative.eval z ≠ 0 ∧
      (dispersionPoly 1 1 η μ).rootMultiplicity z = 1 := by
  have hderiv : ((1 : ℕ) : ℂ) * (z ^ 1 - (z⁻¹) ^ 1) ≠
      -((1 : ℕ) : ℂ) * (η * z ^ 1 - η⁻¹ * (z⁻¹) ^ 1) := by
    intro heq
    have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
    have h1η : 1 + η ≠ 0 := fun h ↦ hη_ne (by linear_combination h)
    have hfac : (1 + η) * (z - η⁻¹ * z⁻¹) = 0 := by
      have heq' : z - z⁻¹ + (η * z - η⁻¹ * z⁻¹) = 0 := by
        simp only [Nat.cast_one, one_mul, pow_one] at heq
        linear_combination heq
      calc
        (1 + η) * (z - η⁻¹ * z⁻¹) = z - η⁻¹ * z⁻¹ + η * z - (η * η⁻¹) * z⁻¹ := by ring
        _ = z - z⁻¹ + (η * z - η⁻¹ * z⁻¹) := by rw [mul_inv_cancel₀ hη0, one_mul]; ring
        _ = 0 := heq'
    have hzeq : z = η⁻¹ * z⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h1η)
    have hzsq : z ^ 2 = η⁻¹ := by
      calc
        z ^ 2 = z * z := sq z
        _ = (η⁻¹ * z⁻¹) * z := by rw [← hzeq]
        _ = η⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
    have hnorm : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hzsq, norm_inv, hη, inv_one]
    have hsq1 : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by linarith
    have hpos : 0 < ‖z‖ + 1 := by positivity
    exact hz1 (sub_eq_zero.mp ((mul_eq_zero.mp hsq1).resolve_right hpos.ne'))
  exact dispersionPoly_rootMultiplicity_eq_one_of_deriv le_rfl
    (dispersionPoly_ne_zero_of_one_one hη_ne μ) hz0 hroot hderiv

end SimpleRootRepair

section BranchBounds

private lemma dispersionBranch_subset_image_isRoot {α β δ : ℕ} (hαβ : α ≤ β) (μ : ℂ) (ℓ : ℕ) :
    dispersionBranch α β δ μ ℓ ⊆
      (fun z : ℂ ↦ (z ^ β, (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α)) ''
        {z : ℂ | (dispersionPoly α β (etaParam β δ ℓ) μ).IsRoot z} := by
  rintro ⟨z₁, z₂⟩ hp
  rw [mem_dispersionBranch] at hp
  rcases hp with ⟨z, hz0, hdisp, rfl, rfl⟩
  exact ⟨z, (dispersionPoly_isRoot_iff hαβ hz0).mpr hdisp, rfl⟩

private lemma ncard_dispersionBranch_le_natDegree {α β δ : ℕ} (hαβ : α ≤ β) (μ : ℂ) (ℓ : ℕ)
    (hp0 : dispersionPoly α β (etaParam β δ ℓ) μ ≠ 0) :
    (dispersionBranch α β δ μ ℓ).ncard ≤ (dispersionPoly α β (etaParam β δ ℓ) μ).natDegree := by
  classical
  set p := dispersionPoly α β (etaParam β δ ℓ) μ
  have hfin_roots : ({z : ℂ | p.IsRoot z}).Finite := Polynomial.finite_setOfPred_isRoot hp0
  have hfin_img : ((fun z : ℂ ↦ (z ^ β, (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α)) ''
      {z : ℂ | p.IsRoot z}).Finite := hfin_roots.image _
  have hsub := Set.ncard_le_ncard (dispersionBranch_subset_image_isRoot hαβ μ ℓ) hfin_img
  have himg := Set.ncard_image_le
    (f := fun z : ℂ ↦ (z ^ β, (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α)) hfin_roots
  have hroots_eq : {z : ℂ | p.IsRoot z} = (p.roots.toFinset : Set ℂ) := by
    ext z; simp [Polynomial.mem_roots hp0]
  have hncard_roots : ({z : ℂ | p.IsRoot z}).ncard ≤ p.natDegree := by
    rw [hroots_eq, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans p.card_roots'
  exact hsub.trans (himg.trans hncard_roots)

/-- Finiteness of each Floquet branch `dispersionBranch α β δ μ ℓ` under the sharp condition
`(0 < α ∧ α < β) ∨ (α = 1 ∧ β = 1 ∧ etaParam β δ ℓ ≠ -1)`. -/
theorem finite_dispersionBranch {α β δ : ℕ} (μ : ℂ) (ℓ : ℕ)
    (hcond : (0 < α ∧ α < β) ∨ (α = 1 ∧ β = 1 ∧ etaParam β δ ℓ ≠ -1)) :
    (dispersionBranch α β δ μ ℓ).Finite := by
  rcases hcond with ⟨_, hαβ⟩ | ⟨rfl, rfl, hη⟩
  · exact ((Polynomial.finite_setOfPred_isRoot
      (dispersionPoly_ne_zero_of_lt hαβ (etaParam β δ ℓ) μ)).image _).subset
      (dispersionBranch_subset_image_isRoot hαβ.le μ ℓ)
  · exact ((Polynomial.finite_setOfPred_isRoot
      (dispersionPoly_ne_zero_of_one_one hη μ)).image _).subset
      (dispersionBranch_subset_image_isRoot le_rfl μ ℓ)

/-- Each Floquet branch has at most `2 * β` pairs `(z₁, z₂)`. -/
theorem ncard_dispersionBranch_le {α β δ : ℕ} (μ : ℂ) (ℓ : ℕ)
    (hcond : (0 < α ∧ α < β) ∨ (α = 1 ∧ β = 1 ∧ etaParam β δ ℓ ≠ -1)) :
    (dispersionBranch α β δ μ ℓ).ncard ≤ 2 * β := by
  rcases hcond with ⟨_, hαβ⟩ | ⟨rfl, rfl, hη⟩
  · exact (ncard_dispersionBranch_le_natDegree hαβ.le μ ℓ
      (dispersionPoly_ne_zero_of_lt hαβ (etaParam β δ ℓ) μ)).trans_eq
      (dispersionPoly_natDegree_of_lt hαβ (etaParam β δ ℓ) μ)
  · exact (ncard_dispersionBranch_le_natDegree le_rfl μ ℓ
      (dispersionPoly_ne_zero_of_one_one hη μ)).trans_eq
      (by simpa using dispersionPoly_natDegree_of_one_one hη μ)

end BranchBounds

end Papers.arxiv_1601_05029
