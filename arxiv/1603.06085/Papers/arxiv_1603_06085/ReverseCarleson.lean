module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zipeng Wang, Xianfeng Zhao, "Toeplitz
   operators on the weighted harmonic Bergman spaces", arXiv:1603.06085v1,
   https://arxiv.org/abs/1603.06085v1, DOI: https://doi.org/10.1215/17358787-2017-0049. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1603_06085.Operators

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Weight-Agnostic Reverse Carleson Inequalities (`arXiv:1603.06085v1`)

Formalizes the weight-agnostic Luecking–Wang–Zhao reverse Carleson machinery from Section 5 of
Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*
(`arXiv:1603.06085v1`): Whitney-disc area and Schur estimates, Lemma 5.6 (uniform superlevel
area bound on Whitney discs), Lemma 5.7, Lemma 5.8 (including the interior gradient Claim), and
Lemma 5.5 in weight-agnostic Schur and Whitney-equivalence forms under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Whitney-Disc Geometry and Schur Integral Bounds -/

private lemma whitneyDisk_one_sub_norm_bounds {a z : ℂ} {r : ℝ} (hz : z ∈ whitneyDisk a r) :
    (1 - r) * (1 - ‖a‖) < 1 - ‖z‖ ∧ 1 - ‖z‖ < (1 + r) * (1 - ‖a‖) := by
  have hza : ‖z - a‖ < r * (1 - ‖a‖) := mem_ball_iff_norm.mp ((mem_whitneyDisk_iff a z r).mp hz).2
  have h1 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa only [sub_add_cancel] using norm_add_le (z - a) a
  have h2 : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have := norm_add_le (a - z) z
    rw [sub_add_cancel, norm_sub_rev] at this; linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma closedBall_whitney_subset_unitDisc {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.closedBall a (r * (1 - ‖a‖)) ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
  rw [mem_closedBall_iff_norm] at hz; rw [mem_ball_zero_iff]
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have htri : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa only [sub_add_cancel] using norm_add_le (z - a) a
  nlinarith [hr.1, hr.2]

private lemma pseudoDisk_one_sub_norm_lower {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ pseudoDisk a r) :
    (1 - r) / (1 + r) * (1 - ‖a‖) < 1 - ‖z‖ := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  rw [pseudoDisk_eq_ball ha hr.1.le hr.2.le, mem_ball_iff_norm] at hz
  set c := TauCeti.pseudoHyperbolicCenter a r
  set R := TauCeti.pseudoHyperbolicRadius a r
  have hD : 0 < 1 - r ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith [hr.1]) hr.2.le
  have htri : ‖z‖ < R + ‖c‖ :=
    (show ‖z‖ ≤ ‖z - c‖ + ‖c‖ by simpa only [sub_add_cancel] using norm_add_le (z - c) c).trans_lt
      (by linarith)
  have hc_norm : ‖c‖ = (1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) * ‖a‖ := by
    dsimp [c]; rw [TauCeti.pseudoHyperbolicCenter_def, norm_smul, Real.norm_of_nonneg]
    exact div_nonneg (by nlinarith [hr.1, hr.2]) hD.le
  have h1ra_pos : 0 < 1 - r * ‖a‖ := by nlinarith [hr.1, hr.2, norm_nonneg a]
  have h1ra_add : 0 < 1 + r * ‖a‖ := by linarith [mul_nonneg hr.1.le (norm_nonneg a)]
  have hRc : R + ‖c‖ = (‖a‖ + r) / (1 + r * ‖a‖) := by
    rw [hc_norm]; dsimp [R]; rw [TauCeti.pseudoHyperbolicRadius_def]
    field_simp [hD.ne', h1ra_add.ne']; ring
  have h1sub : 1 - (‖a‖ + r) / (1 + r * ‖a‖) = (1 - r) * (1 - ‖a‖) / (1 + r * ‖a‖) := by
    rw [one_sub_div h1ra_add.ne']; ring
  have hden_le : 1 + r * ‖a‖ ≤ 1 + r := by nlinarith [hr.1]
  have hdiv_le : (1 - r) * (1 - ‖a‖) / (1 + r) ≤ (1 - r) * (1 - ‖a‖) / (1 + r * ‖a‖) :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith [hr.2]) (by linarith)) h1ra_add hden_le
  linarith [show (1 - r) / (1 + r) * (1 - ‖a‖) = (1 - r) * (1 - ‖a‖) / (1 + r) by ring]

private lemma pseudoDisk_one_sub_norm_upper {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ pseudoDisk a r) :
    1 - ‖z‖ < (1 + r) / (1 - r) * (1 - ‖a‖) := by
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff a z r).mp hz).1
  have ha_mem : a ∈ pseudoDisk z r := (mem_pseudoDisk_comm hz1 ha r).mp hz
  have hlow := pseudoDisk_one_sub_norm_lower hz1 hr ha_mem
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  rw [← mul_lt_mul_iff_right₀ (div_pos h1pr h1mr)] at hlow
  calc 1 - ‖z‖ = (1 + r) / (1 - r) * ((1 - r) / (1 + r) * (1 - ‖z‖)) := by
        field_simp [h1mr.ne', h1pr.ne']
    _ < (1 + r) / (1 - r) * (1 - ‖a‖) := hlow

private lemma diskAreaMeasure_pseudoDisk_div_whitneyDisk_le {z a : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ pseudoDisk z r) :
    Complex.diskAreaMeasure (pseudoDisk z r) / Complex.diskAreaMeasure (whitneyDisk a r) ≤
      ENNReal.ofReal (4 / (1 - r) ^ 4) := by
  have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff z a r).mp ha).1
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  have hlow : (1 - r) / (1 + r) * (1 - ‖z‖) < 1 - ‖a‖ :=
    pseudoDisk_one_sub_norm_lower hz hr ha
  have hD_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hDz_pos : 0 < 1 - r ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg r, sq_nonneg ‖z‖, hr.1, hr.2, hz1, norm_nonneg z]
  have hD : 1 - r ^ 2 ≤ 1 - r ^ 2 * ‖z‖ ^ 2 := by
    have hzsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg r]
  have hR_le : (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) * r ≤
      2 * r * (1 - ‖z‖) / (1 - r ^ 2) := by
    have hnum : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
    have h1 : (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) ≤
        2 * (1 - ‖z‖) / (1 - r ^ 2 * ‖z‖ ^ 2) :=
      div_le_div_of_nonneg_right hnum hDz_pos.le
    have h2 : 2 * (1 - ‖z‖) / (1 - r ^ 2 * ‖z‖ ^ 2) ≤ 2 * (1 - ‖z‖) / (1 - r ^ 2) :=
      div_le_div_of_nonneg_left (by nlinarith) hD_pos hD
    calc (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) * r
      _ ≤ (2 * (1 - ‖z‖) / (1 - r ^ 2)) * r := mul_le_mul_of_nonneg_right (h1.trans h2) hr.1.le
      _ = 2 * r * (1 - ‖z‖) / (1 - r ^ 2) := by ring
  have hsq_R : ((1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) * r) ^ 2 ≤
      4 / (1 - r) ^ 4 * (r ^ 2 * (1 - ‖a‖) ^ 2) := by
    have hlow_sq : ((1 - r) / (1 + r) * (1 - ‖z‖)) ^ 2 ≤ (1 - ‖a‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow.le 2
    have hmul : 4 / (1 - r) ^ 4 * (r ^ 2 * ((1 - r) / (1 + r) * (1 - ‖z‖)) ^ 2) ≤
        4 / (1 - r) ^ 4 * (r ^ 2 * (1 - ‖a‖) ^ 2) := by gcongr
    have heq : (2 * r * (1 - ‖z‖) / (1 - r ^ 2)) ^ 2 =
        4 / (1 - r) ^ 4 * (r ^ 2 * ((1 - r) / (1 + r) * (1 - ‖z‖)) ^ 2) := by
      have h1r2 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [h1r2]; field_simp [h1mr.ne', h1pr.ne']; ring
    have hR0 : 0 ≤ (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) * r :=
      mul_nonneg (div_nonneg (by nlinarith [norm_nonneg z]) hDz_pos.le) hr.1.le
    exact (pow_le_pow_left₀ hR0 hR_le 2).trans (heq ▸ hmul)
  rw [diskAreaMeasure_pseudoDisk_explicit hz hr.1.le hr.2.le,
    diskAreaMeasure_whitneyDisk ha_ball hr.1.le hr.2.le]
  have hS_pos : 0 < Complex.diskAreaMeasure (whitneyDisk a r) :=
    diskAreaMeasure_whitneyDisk_pos ha_ball hr.1
  rw [diskAreaMeasure_whitneyDisk ha_ball hr.1.le hr.2.le] at hS_pos
  rw [ENNReal.div_le_iff_le_mul (Or.inl hS_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsq_R

/-- Pure-area Schur estimate on Whitney discs `S(a, r)`. -/
theorem lintegral_inv_diskAreaMeasure_whitneyDisk_le {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∫⁻ a in Metric.ball (0 : ℂ) 1,
        (whitneyDisk a r).indicator (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk a r))⁻¹) z
        ∂Complex.diskAreaMeasure ≤
      ENNReal.ofReal (4 / (1 - r) ^ 4) := by
  set C : ℝ≥0∞ := ENNReal.ofReal (4 / (1 - r) ^ 4)
  set D : ℝ≥0∞ := Complex.diskAreaMeasure (pseudoDisk z r)
  have hD_pos : 0 < D := diskAreaMeasure_pseudoDisk_pos hz hr.1
  have hD_ne : D ≠ ⊤ := (measure_lt_top _ _).ne
  have hpt : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      (whitneyDisk a r).indicator (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk a r))⁻¹) z ≤
        (pseudoDisk z r).indicator (fun _ ↦ C / D) a := fun a ha ↦ by
    by_cases hza : z ∈ whitneyDisk a r
    · rw [indicator_of_mem hza]
      have ha_pd : a ∈ pseudoDisk z r :=
        (mem_pseudoDisk_comm hz ha r).mp (whitneyDisk_subset_pseudoDisk ha hr.1 hr.2.le hza)
      rw [indicator_of_mem ha_pd]
      have hdiv := diskAreaMeasure_pseudoDisk_div_whitneyDisk_le hz hr ha_pd
      calc (Complex.diskAreaMeasure (whitneyDisk a r))⁻¹
        _ = (D / Complex.diskAreaMeasure (whitneyDisk a r)) / D := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm,
              ENNReal.mul_inv_cancel hD_pos.ne' hD_ne, one_mul]
        _ ≤ C / D := ENNReal.div_le_div_right hdiv D
    · rw [indicator_of_notMem hza]; exact bot_le
  calc ∫⁻ a in Metric.ball (0 : ℂ) 1,
        (whitneyDisk a r).indicator (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk a r))⁻¹) z
        ∂Complex.diskAreaMeasure
    _ ≤ ∫⁻ a in Metric.ball (0 : ℂ) 1, (pseudoDisk z r).indicator (fun _ ↦ C / D) a
          ∂Complex.diskAreaMeasure :=
        setLIntegral_mono_ae' isOpen_ball.measurableSet (Eventually.of_forall hpt)
    _ ≤ ∫⁻ a, (pseudoDisk z r).indicator (fun _ ↦ C / D) a ∂Complex.diskAreaMeasure :=
        setLIntegral_le_lintegral _ _
    _ = (C / D) * D := by
        rw [lintegral_indicator (measurableSet_pseudoDisk hz r), setLIntegral_const, mul_comm]
    _ = C := ENNReal.div_mul_cancel hD_pos.ne' hD_ne

/-- Any weight `w` bounded above on `z ∈ S(a, r)` by `C₂ * w z` satisfies the Whitney Schur
bound. -/
theorem schur_of_whitney_upper {r C₂ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC₂ : 0 < C₂)
    {w : ℂ → ℝ≥0∞}
    (h_upper : ∀ a ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ whitneyDisk a r,
      w a ≤ ENNReal.ofReal C₂ * w z) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal (C₂ * (4 / (1 - r) ^ 4)) * w z := fun z hz ↦ by
  by_cases hwz : w z = ∞
  · have hpos : 0 < C₂ * (4 / (1 - r) ^ 4) := mul_pos hC₂ (div_pos (by norm_num)
      (pow_pos (sub_pos.mpr hr.2) 4))
    rw [hwz, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']; exact le_top
  · have hpt : ∀ a ∈ Metric.ball (0 : ℂ) 1,
        (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z ≤
          (ENNReal.ofReal C₂ * w z) *
            (whitneyDisk a r).indicator
              (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk a r))⁻¹) z := fun a ha ↦ by
      by_cases hza : z ∈ whitneyDisk a r
      · rw [indicator_of_mem hza, indicator_of_mem hza, div_eq_mul_inv]
        exact mul_le_mul_left (h_upper a ha z hza) _
      · rw [indicator_of_notMem hza, indicator_of_notMem hza, mul_zero]
    calc ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure
      _ ≤ ∫⁻ a in Metric.ball (0 : ℂ) 1,
            (ENNReal.ofReal C₂ * w z) *
              (whitneyDisk a r).indicator
                (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk a r))⁻¹) z
            ∂Complex.diskAreaMeasure :=
          setLIntegral_mono_ae' isOpen_ball.measurableSet (Eventually.of_forall hpt)
      _ = (ENNReal.ofReal C₂ * w z) * ∫⁻ a in Metric.ball (0 : ℂ) 1,
            (whitneyDisk a r).indicator
              (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk a r))⁻¹) z
            ∂Complex.diskAreaMeasure :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwz)
      _ ≤ (ENNReal.ofReal C₂ * w z) * ENNReal.ofReal (4 / (1 - r) ^ 4) :=
          mul_le_mul_right (lintegral_inv_diskAreaMeasure_whitneyDisk_le hr hz) _
      _ = ENNReal.ofReal (C₂ * (4 / (1 - r) ^ 4)) * w z := by
          rw [ENNReal.ofReal_mul hC₂.le]; ring

/-- Chaining along the segment `[z, a]` turns a Whitney-disc lower equivalence `C₁ * w a ≤ w z`
on `a ∈ S(z, r)` into the Schur bound on `S(a, r)`. -/
theorem schur_of_whitney_lower {r C₁ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC₁ : 0 < C₁)
    {w : ℂ → ℝ≥0∞}
    (h_lower : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ a ∈ whitneyDisk z r,
      ENNReal.ofReal C₁ * w a ≤ w z) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal C₃ * w z := by
  set N : ℕ := Nat.ceil (1 / (1 - r)) + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hN_inv : 1 / (N : ℝ) < 1 - r := by
    have hgt : 1 / (1 - r) < (N : ℝ) := by
      have hc : 1 / (1 - r) ≤ Nat.ceil (1 / (1 - r)) := Nat.le_ceil _
      have : (N : ℝ) = (Nat.ceil (1 / (1 - r)) : ℝ) + 1 := by simp [N]
      linarith
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ h1mr).mp hgt |>.trans_eq (mul_comm _ _))
  have h_upper : ∀ a ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ whitneyDisk a r,
      w a ≤ ENNReal.ofReal ((C₁⁻¹) ^ N) * w z := by
    intro a ha z hza
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := whitneyDisk_subset_unitDisc a r hza
    have hza_norm : ‖z - a‖ < r * (1 - ‖a‖) :=
      mem_ball_iff_norm.mp ((mem_whitneyDisk_iff a z r).mp hza).2
    let x : ℕ → ℂ := fun k ↦ z + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) * (a - z)
    have hx_ball : ∀ k ≤ N, x k ∈ Metric.ball (0 : ℂ) 1 := fun k hk ↦ by
      rw [mem_ball_zero_iff]
      set t : ℝ := (k : ℝ) / (N : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      have hconv : x k = ((1 - t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * a := by
        dsimp [x, t]; push_cast; ring
      rw [hconv]
      calc ‖((1 - t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * a‖
        _ ≤ ‖((1 - t : ℝ) : ℂ) * z‖ + ‖((t : ℝ) : ℂ) * a‖ := norm_add_le _ _
        _ = (1 - t) * ‖z‖ + t * ‖a‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
        _ < (1 - t) * 1 + t * 1 := by
            have hz1 := mem_ball_zero_iff.mp hz_ball
            have ha1 := mem_ball_zero_iff.mp ha
            rcases eq_or_lt_of_le ht0 with h0 | h0p
            · rw [← h0]; linarith
            · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hz1.le (sub_nonneg.mpr ht1))
                (mul_lt_mul_of_pos_left ha1 h0p)
        _ = 1 := by ring
    have hx_dist : ∀ k ≤ N, 1 - ‖x k‖ > (1 - r) * (1 - ‖a‖) := fun k hk ↦ by
      set t : ℝ := (k : ℝ) / (N : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      have hxa : x k - a = (((1 - t : ℝ) : ℂ)) * (z - a) := by
        dsimp [x, t]; push_cast; ring
      have hnorm_xa : ‖x k - a‖ ≤ ‖z - a‖ := by
        rw [hxa, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have htri : ‖x k‖ ≤ ‖x k - a‖ + ‖a‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x k - a) a
      linarith
    have hstep : ∀ k, k < N → x (k + 1) ∈ whitneyDisk (x k) r := fun k hk ↦ by
      rw [mem_whitneyDisk_iff]; refine ⟨hx_ball (k + 1) hk, mem_ball_iff_norm.mpr ?_⟩
      have hdiff : x (k + 1) - x k = (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * (a - z) := by
        dsimp [x]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      have ha1 : 0 < 1 - ‖a‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha)
      have h1 : 1 / (N : ℝ) * ‖z - a‖ < 1 / (N : ℝ) * (r * (1 - ‖a‖)) :=
        mul_lt_mul_of_pos_left hza_norm (by positivity)
      have h2 : 1 / (N : ℝ) * (r * (1 - ‖a‖)) < (1 - r) * (r * (1 - ‖a‖)) :=
        mul_lt_mul_of_pos_right hN_inv (mul_pos hr.1 ha1)
      have h3 : r * ((1 - r) * (1 - ‖a‖)) < r * (1 - ‖x k‖) :=
        mul_lt_mul_of_pos_left (hx_dist k hk.le) hr.1
      linarith
    have hchain : ∀ k ≤ N, w (x k) ≤ ENNReal.ofReal ((C₁⁻¹) ^ k) * w z := fun k ↦ by
      induction k with
      | zero =>
        intro _; have : x 0 = z := by dsimp [x]; simp
        rw [this, pow_zero, ENNReal.ofReal_one, one_mul]
      | succ m ih =>
        intro hm
        have hstep_m := h_lower (x m) (hx_ball m (Nat.le_of_succ_le hm)) (x (m + 1)) (hstep m hm)
        have hm_le : w (x (m + 1)) ≤ ENNReal.ofReal C₁⁻¹ * w (x m) := by
          calc w (x (m + 1))
            _ = ENNReal.ofReal C₁⁻¹ * (ENNReal.ofReal C₁ * w (x (m + 1))) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hC₁).le,
                  inv_mul_cancel₀ hC₁.ne', ENNReal.ofReal_one, one_mul]
            _ ≤ ENNReal.ofReal C₁⁻¹ * w (x m) := mul_le_mul_right hstep_m _
        calc w (x (m + 1))
          _ ≤ ENNReal.ofReal C₁⁻¹ * w (x m) := hm_le
          _ ≤ ENNReal.ofReal C₁⁻¹ * (ENNReal.ofReal ((C₁⁻¹) ^ m) * w z) :=
              mul_le_mul_right (ih (Nat.le_of_succ_le hm)) _
          _ = ENNReal.ofReal ((C₁⁻¹) ^ (m + 1)) * w z := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hC₁).le, pow_succ']
    have hxN : x N = a := by
      dsimp [x]; rw [div_self hN_pos.ne', Complex.ofReal_one, one_mul, add_sub_cancel]
    simpa only [hxN] using hchain N le_rfl
  exact ⟨(C₁⁻¹) ^ N * (4 / (1 - r) ^ 4),
    mul_pos (pow_pos (inv_pos.mpr hC₁) N) (div_pos (by norm_num) (pow_pos h1mr 4)),
    schur_of_whitney_upper hr (pow_pos (inv_pos.mpr hC₁) N) h_upper⟩

/-! ### 2. Weight-Agnostic Reverse Carleson Theorem (Lemmas 5.6, 5.7, 5.8 + Claim, 5.5) -/

private noncomputable def whitneyMap (a : ℂ) (s : ℝ) (w : ℂ) : ℂ := a + (s : ℂ) * w

private lemma whitneyMap_hasDerivAt (a : ℂ) (s : ℝ) (w : ℂ) :
    HasDerivAt (whitneyMap a s) (s : ℂ) w := by
  have h := ((hasDerivAt_id w).const_mul (s : ℂ)).const_add a
  rw [mul_one] at h
  exact h

private lemma whitneyMap_differentiableAt (a : ℂ) (s : ℝ) (w : ℂ) :
    DifferentiableAt ℂ (whitneyMap a s) w :=
  (whitneyMap_hasDerivAt a s w).differentiableAt

private lemma whitneyMap_deriv (a : ℂ) (s : ℝ) (w : ℂ) : deriv (whitneyMap a s) w = (s : ℂ) :=
  (whitneyMap_hasDerivAt a s w).deriv

private lemma whitneyMap_injOn (a : ℂ) {s : ℝ} (hs : s ≠ 0) (U : Set ℂ) :
    InjOn (whitneyMap a s) U := fun _ _ _ _ h ↦
  mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs) (add_left_cancel h)

private lemma whitneyMap_image_ball {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    whitneyMap a (r * (1 - ‖a‖)) '' Metric.ball (0 : ℂ) 1 = whitneyDisk a r := by
  set s := r * (1 - ‖a‖)
  have hs : 0 < s := mul_pos hr.1 (sub_pos.mpr (mem_ball_zero_iff.mp ha))
  rw [whitneyDisk_eq_ball ha hr.2.le]; ext z; refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩; rw [mem_ball_iff_norm, whitneyMap, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hs.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hs
  · intro hz; refine ⟨((s : ℂ)⁻¹) * (z - a), mem_ball_zero_iff.mpr ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs,
        mul_one]
      exact mem_ball_iff_norm.mp hz
    · dsimp [whitneyMap]; rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul, add_sub_cancel]

private lemma diskAreaMeasure_whitneyMap_image {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {U : Set ℂ} (hU : U ⊆ Metric.ball (0 : ℂ) 1)
    (hUm : MeasurableSet U) :
    Complex.diskAreaMeasure (whitneyMap a (r * (1 - ‖a‖)) '' U) =
      Complex.diskAreaMeasure (whitneyDisk a r) * Complex.diskAreaMeasure U := by
  set s := r * (1 - ‖a‖)
  have hs : 0 < s := mul_pos hr.1 (sub_pos.mpr (mem_ball_zero_iff.mp ha))
  have himg_sub : whitneyMap a s '' U ⊆ Metric.ball (0 : ℂ) 1 :=
    (image_mono hU).trans ((whitneyMap_image_ball ha hr).symm ▸ whitneyDisk_subset_unitDisc a r)
  have hvol : volume (whitneyMap a s '' U) = ENNReal.ofReal (s ^ 2) * volume U := by
    rw [TauCeti.volume_image_eq_lintegral_enorm_deriv_sq
      (fun w _ ↦ whitneyMap_differentiableAt a s w) hUm.nullMeasurableSet
      (whitneyMap_injOn a hs.ne' U)]
    have hcon : ∀ w : ℂ, ‖deriv (whitneyMap a s) w‖ₑ ^ 2 = ENNReal.ofReal (s ^ 2) := fun w ↦ by
      rw [whitneyMap_deriv, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hs.le,
        ← ENNReal.ofReal_pow hs.le]
    simp_rw [hcon]; rw [setLIntegral_const]
  have himg_meas : Complex.diskAreaMeasure (whitneyMap a s '' U) =
      ENNReal.ofReal Real.pi⁻¹ * volume (whitneyMap a s '' U) := by
    rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' isOpen_ball.measurableSet, inter_eq_left.mpr himg_sub]
  have hU_meas : Complex.diskAreaMeasure U = ENNReal.ofReal Real.pi⁻¹ * volume U := by
    rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hUm,
      inter_eq_self_of_subset_left hU]
  rw [himg_meas, hU_meas, hvol, diskAreaMeasure_whitneyDisk ha hr.1.le hr.2.le,
    show s ^ 2 = r ^ 2 * (1 - ‖a‖) ^ 2 by dsimp [s]; ring]
  ring

private lemma diskAreaMeasure_real_whitneyMap_image {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {U : Set ℂ} (hU : U ⊆ Metric.ball (0 : ℂ) 1)
    (hUm : MeasurableSet U) :
    Complex.diskAreaMeasure.real (whitneyMap a (r * (1 - ‖a‖)) '' U) =
      Complex.diskAreaMeasure.real (whitneyDisk a r) * Complex.diskAreaMeasure.real U := by
  simp only [Measure.real_def, diskAreaMeasure_whitneyMap_image ha hr hU hUm, ENNReal.toReal_mul]

private lemma setIntegral_whitneyDisk_eq_integral_whitneyMap {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (g : ℂ → ℝ) :
    ∫ z in whitneyDisk a r, g z ∂Complex.diskAreaMeasure =
      Complex.diskAreaMeasure.real (whitneyDisk a r) *
        ∫ w, g (whitneyMap a (r * (1 - ‖a‖)) w) ∂Complex.diskAreaMeasure := by
  set s := r * (1 - ‖a‖)
  have hs : 0 < s := mul_pos hr.1 (sub_pos.mpr (mem_ball_zero_iff.mp ha))
  rw [Complex.setIntegral_diskAreaMeasure_eq (measurableSet_whitneyDisk a r),
    inter_eq_left.mpr (whitneyDisk_subset_unitDisc a r), ← whitneyMap_image_ball ha hr,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun w _ ↦ whitneyMap_differentiableAt a s w) isOpen_ball.measurableSet
      (whitneyMap_injOn a hs.ne' _)]
  have hcon : ∀ w : ℂ, ‖deriv (whitneyMap a s) w‖ ^ 2 = s ^ 2 := fun w ↦ by
    rw [whitneyMap_deriv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  simp_rw [hcon, smul_eq_mul]
  rw [integral_const_mul, Complex.integral_diskAreaMeasure_eq, smul_eq_mul, Measure.real_def,
    whitneyMap_image_ball ha hr, diskAreaMeasure_whitneyDisk ha hr.1.le hr.2.le,
    ENNReal.toReal_ofReal (by positivity),
    show s ^ 2 = r ^ 2 * (1 - ‖a‖) ^ 2 by dsimp [s]; ring]
  ring

private lemma harmonicOnNhd_comp_whitneyMap {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    InnerProductSpace.HarmonicOnNhd (fun w ↦ f (whitneyMap a (r * (1 - ‖a‖)) w))
      (Metric.ball (0 : ℂ) 1) :=
  Complex.harmonicOnNhd_comp_holomorphic isOpen_ball hf
    (fun _ _ ↦ (whitneyMap_differentiableAt a _ _).differentiableWithinAt)
    fun _ hw ↦ whitneyDisk_subset_unitDisc a r <|
      (whitneyMap_image_ball ha hr) ▸ mem_image_of_mem _ hw

private lemma integrable_sq_comp_whitneyMap {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun w ↦ ‖f (whitneyMap a (r * (1 - ‖a‖)) w)‖ ^ 2) Complex.diskAreaMeasure := by
  set s := r * (1 - ‖a‖)
  have hs0 : 0 ≤ s := mul_nonneg hr.1.le (sub_nonneg.mpr (mem_ball_zero_iff.mp ha).le)
  have hmaps : MapsTo (whitneyMap a s) (Metric.closedBall (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ closedBall_whitney_subset_unitDisc ha hr <| by
      rw [mem_closedBall_iff_norm, whitneyMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0]
      exact mul_le_of_le_one_right hs0 (mem_closedBall_zero_iff.mp hw)
  have hcm : Continuous (whitneyMap a s) :=
    show Continuous fun w ↦ a + (s : ℂ) * w from
      continuous_const.add (continuous_const.mul continuous_id)
  have hcont : ContinuousOn (fun w ↦ ‖f (whitneyMap a s w)‖ ^ 2) (Metric.closedBall (0 : ℂ) 1) :=
    ((hf.continuousOn.comp hcm.continuousOn hmaps).norm).pow 2
  exact Complex.integrable_diskAreaMeasure_iff.mpr
    ((hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall)

private lemma integrableOn_sq_whitneyDisk_of_harmonicOnNhd {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (whitneyDisk a r) Complex.diskAreaMeasure := by
  have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ 2)
      (Metric.closedBall a (r * (1 - ‖a‖))) :=
    (hf.continuousOn.mono (closedBall_whitney_subset_unitDisc ha hr)).norm.pow 2
  exact (hcont.integrableOn_compact (isCompact_closedBall a _)).mono_set
    ((whitneyDisk_eq_ball ha hr.2.le).symm ▸ Metric.ball_subset_closedBall)

private lemma diskAreaMeasure_real_whitneyDisk_pos {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Complex.diskAreaMeasure.real (whitneyDisk a r) := by
  rw [Measure.real_def, diskAreaMeasure_whitneyDisk ha hr.1.le hr.2.le,
    ENNReal.toReal_ofReal (by positivity)]
  exact mul_pos (sq_pos_of_pos hr.1) (sq_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp ha)))

/-- **Lemma 5.6** (`\label{measure estimate3}`): Luecking uniform superlevel-set area lower
bound on Whitney discs `S(a, r)`. -/
theorem harmonic_superlevel_whitneyDisk_gt {r ε δ' : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ {f : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) →
      ∀ {a : ℂ}, a ∈ Metric.ball (0 : ℂ) 1 →
      (ε ^ 2 / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
          ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure < ‖f a‖ ^ 2 →
      (1 - δ' / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) <
        Complex.diskAreaMeasure.real {z ∈ whitneyDisk a r | θ * ‖f a‖ < ‖f z‖} := by
  obtain ⟨θ, hθ, hsup⟩ := Complex.exists_harmonic_superlevel_diskAreaMeasure_gt hε.1 hδ'.1 hδ'.2
  refine ⟨θ, hθ, fun {f} hf {a} ha hratio ↦ ?_⟩
  set s := r * (1 - ‖a‖)
  set g : ℂ → ℂ := fun w ↦ f (whitneyMap a s w)
  have hg_harm : InnerProductSpace.HarmonicOnNhd g (Metric.ball (0 : ℂ) 1) :=
    harmonicOnNhd_comp_whitneyMap hf ha hr
  have hg_int : Integrable (fun w ↦ ‖g w‖ ^ 2) Complex.diskAreaMeasure :=
    integrable_sq_comp_whitneyMap hf ha hr
  have hS_pos := diskAreaMeasure_real_whitneyDisk_pos ha hr
  have hg0 : g 0 = f a := by dsimp [g, whitneyMap]; simp
  have hratio_g : ε ^ 2 * ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure < ‖g 0‖ ^ 2 := by
    rw [setIntegral_whitneyDisk_eq_integral_whitneyMap ha hr] at hratio
    rw [hg0]; dsimp [g, s]
    rwa [show (ε ^ 2 / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
        (Complex.diskAreaMeasure.real (whitneyDisk a r) *
          ∫ w, ‖f (whitneyMap a (r * (1 - ‖a‖)) w)‖ ^ 2 ∂Complex.diskAreaMeasure) =
        ε ^ 2 * ∫ w, ‖f (whitneyMap a (r * (1 - ‖a‖)) w)‖ ^ 2 ∂Complex.diskAreaMeasure by
      field_simp [hS_pos.ne']] at hratio
  have hsup_g := hsup g hg_harm hg_int hratio_g
  set U : Set ℂ := {w ∈ Metric.ball (0 : ℂ) 1 | θ * ‖g 0‖ < ‖g w‖}
  have hU_sub : U ⊆ Metric.ball (0 : ℂ) 1 := fun _ hw ↦ hw.1
  have hUm : MeasurableSet U := by
    have hU_eq : U = Metric.ball (0 : ℂ) 1 ∩ (fun w ↦ ‖g w‖ - θ * ‖g 0‖) ⁻¹' Ioi 0 := by
      ext w; simp [U, sub_pos]
    rw [hU_eq]
    exact ((hg_harm.continuousOn.norm.sub continuousOn_const).isOpen_inter_preimage
      isOpen_ball isOpen_Ioi).measurableSet
  have hU_img : whitneyMap a s '' U = {z ∈ whitneyDisk a r | θ * ‖f a‖ < ‖f z‖} := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hw, hgt⟩, rfl⟩
      exact ⟨(whitneyMap_image_ball ha hr) ▸ mem_image_of_mem _ hw,
        by simpa [g, hg0] using hgt⟩
    · rintro ⟨hz, hgt⟩
      obtain ⟨w, hw, rfl⟩ := (whitneyMap_image_ball ha hr).symm ▸ hz
      exact ⟨w, ⟨hw, by simpa [g, hg0] using hgt⟩, rfl⟩
  rw [← hU_img, diskAreaMeasure_real_whitneyMap_image ha hr hU_sub hUm, mul_comm (1 - δ' / 2)]
  exact mul_lt_mul_of_pos_left hsup_g hS_pos

/-- Superlevel set `E_θ(a) = {z ∈ S(a, r) : θ * ‖f a‖ < ‖f z‖}`. -/
def whitneySuperlevelSet (f : ℂ → ℂ) (a : ℂ) (r θ : ℝ) : Set ℂ :=
  {z ∈ whitneyDisk a r | θ * ‖f a‖ < ‖f z‖}

/-- Definitional expansion of `whitneySuperlevelSet`. -/
theorem whitneySuperlevelSet_def (f : ℂ → ℂ) (a : ℂ) (r θ : ℝ) :
    whitneySuperlevelSet f a r θ = {z ∈ whitneyDisk a r | θ * ‖f a‖ < ‖f z‖} := by
  unfold whitneySuperlevelSet; rfl

/-- Membership characterization for `whitneySuperlevelSet`. -/
@[simp] theorem mem_whitneySuperlevelSet_iff (f : ℂ → ℂ) (a z : ℂ) (r θ : ℝ) :
    z ∈ whitneySuperlevelSet f a r θ ↔ z ∈ whitneyDisk a r ∧ θ * ‖f a‖ < ‖f z‖ :=
  whitneySuperlevelSet_def f a r θ ▸ Iff.rfl

/-- Average `B_θ f(a) = |E_θ(a)|⁻¹ ∫_{E_θ(a)} ‖f z‖^2 dA(z)`. -/
noncomputable def whitneySuperlevelAvg (f : ℂ → ℂ) (r θ : ℝ) (a : ℂ) : ℝ :=
  (Complex.diskAreaMeasure.real (whitneySuperlevelSet f a r θ))⁻¹ *
    ∫ z in whitneySuperlevelSet f a r θ, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure

/-- Definitional expansion of `whitneySuperlevelAvg`. -/
theorem whitneySuperlevelAvg_def (f : ℂ → ℂ) (r θ : ℝ) :
    whitneySuperlevelAvg f r θ = fun a ↦
      (Complex.diskAreaMeasure.real (whitneySuperlevelSet f a r θ))⁻¹ *
        ∫ z in whitneySuperlevelSet f a r θ, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := by
  unfold whitneySuperlevelAvg; rfl

/-- Pointwise evaluation of `whitneySuperlevelAvg`. -/
@[simp] theorem whitneySuperlevelAvg_apply (f : ℂ → ℂ) (r θ : ℝ) (a : ℂ) :
    whitneySuperlevelAvg f r θ a =
      (Complex.diskAreaMeasure.real (whitneySuperlevelSet f a r θ))⁻¹ *
        ∫ z in whitneySuperlevelSet f a r θ, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure :=
  congrFun (whitneySuperlevelAvg_def f r θ) a

/-- Sublevel set `A_ε = {a ∈ 𝔻 : ‖f a‖^2 ≤ (ε / |S(a, r)|) ∫_{S(a, r)} ‖f z‖^2 dA(z)}`. -/
def whitneySublevelSet (f : ℂ → ℂ) (r ε : ℝ) : Set ℂ :=
  {a ∈ Metric.ball (0 : ℂ) 1 | ‖f a‖ ^ 2 ≤
    (ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
      ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure}

/-- Definitional expansion of `whitneySublevelSet`. -/
theorem whitneySublevelSet_def (f : ℂ → ℂ) (r ε : ℝ) :
    whitneySublevelSet f r ε = {a ∈ Metric.ball (0 : ℂ) 1 | ‖f a‖ ^ 2 ≤
      (ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
        ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure} := by
  unfold whitneySublevelSet; rfl

/-- Membership characterization for `whitneySublevelSet`. -/
@[simp] theorem mem_whitneySublevelSet_iff (f : ℂ → ℂ) (r ε : ℝ) (a : ℂ) :
    a ∈ whitneySublevelSet f r ε ↔ a ∈ Metric.ball (0 : ℂ) 1 ∧ ‖f a‖ ^ 2 ≤
      (ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
        ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure :=
  whitneySublevelSet_def f r ε ▸ Iff.rfl

/-- Average sublevel set `B_ε = {a ∈ 𝔻 : ‖f a‖^2 ≤ ε^2 * B_θ f(a)}`. -/
def whitneyAvgSublevelSet (f : ℂ → ℂ) (r ε θ : ℝ) : Set ℂ :=
  {a ∈ Metric.ball (0 : ℂ) 1 | ‖f a‖ ^ 2 ≤ ε ^ 2 * whitneySuperlevelAvg f r θ a}

/-- Definitional expansion of `whitneyAvgSublevelSet`. -/
theorem whitneyAvgSublevelSet_def (f : ℂ → ℂ) (r ε θ : ℝ) :
    whitneyAvgSublevelSet f r ε θ =
      {a ∈ Metric.ball (0 : ℂ) 1 | ‖f a‖ ^ 2 ≤ ε ^ 2 * whitneySuperlevelAvg f r θ a} := by
  unfold whitneyAvgSublevelSet; rfl

/-- Membership characterization for `whitneyAvgSublevelSet`. -/
@[simp] theorem mem_whitneyAvgSublevelSet_iff (f : ℂ → ℂ) (r ε θ : ℝ) (a : ℂ) :
    a ∈ whitneyAvgSublevelSet f r ε θ ↔
      a ∈ Metric.ball (0 : ℂ) 1 ∧ ‖f a‖ ^ 2 ≤ ε ^ 2 * whitneySuperlevelAvg f r θ a :=
  whitneyAvgSublevelSet_def f r ε θ ▸ Iff.rfl

private lemma isOpen_whitneySuperlevelSet {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1)) (a : ℂ) (r θ : ℝ) :
    IsOpen (whitneySuperlevelSet f a r θ) := by
  have heq : whitneySuperlevelSet f a r θ =
      whitneyDisk a r ∩ (fun z ↦ ‖f z‖ - θ * ‖f a‖) ⁻¹' Ioi 0 := by
    ext z; simp [whitneySuperlevelSet_def, sub_pos]
  rw [heq]
  exact ((hf.continuousOn.mono (whitneyDisk_subset_unitDisc a r)).norm.sub
    continuousOn_const).isOpen_inter_preimage (isOpen_whitneyDisk a r) isOpen_Ioi

private lemma whitneySuperlevelAvg_ge_whitney_avg {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (Complex.diskAreaMeasure.real (whitneyDisk a r))⁻¹ *
        ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure ≤
      whitneySuperlevelAvg f r θ a := by
  set E := whitneySuperlevelSet f a r θ
  set S := whitneyDisk a r
  have hS_pos := diskAreaMeasure_real_whitneyDisk_pos ha hr
  have hE_open : IsOpen E := isOpen_whitneySuperlevelSet hf a r θ
  have hE_sub : E ⊆ S := fun _ hz ↦ (mem_whitneySuperlevelSet_iff f a _ r θ).mp hz |>.1
  have hint_S : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) S Complex.diskAreaMeasure :=
    integrableOn_sq_whitneyDisk_of_harmonicOnNhd hf ha hr
  have hint_E : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) E Complex.diskAreaMeasure :=
    hint_S.mono_set hE_sub
  have hint_diff : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (S \ E) Complex.diskAreaMeasure :=
    hint_S.mono_set sdiff_subset
  by_cases hE_empty : E = ∅
  · have hfa0 : f a = 0 := by
      by_contra hne
      have ha_S : a ∈ S := (mem_whitneyDisk_iff a a r).mpr
        ⟨ha, mem_ball_iff_norm.mpr (by simpa using mul_pos hr.1 (sub_pos.mpr
          (mem_ball_zero_iff.mp ha)))⟩
      have ha_E : a ∈ E := (mem_whitneySuperlevelSet_iff f a a r θ).mpr
        ⟨ha_S, mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) (by linarith [hθ.2])⟩
      rw [hE_empty] at ha_E; exact ha_E
    have hzero : ∀ z ∈ S, ‖f z‖ ^ 2 = 0 := fun z hz ↦ by
      have hnot : z ∉ E := hE_empty ▸ notMem_empty z
      have hle : ‖f z‖ ≤ θ * ‖f a‖ := by
        by_contra hlt; push Not at hlt
        exact hnot ((mem_whitneySuperlevelSet_iff f a z r θ).mpr ⟨hz, hlt⟩)
      rw [hfa0, norm_zero, mul_zero] at hle
      rw [le_antisymm hle (norm_nonneg _), zero_pow (by norm_num)]
    rw [setIntegral_congr_fun (measurableSet_whitneyDisk a r) hzero, integral_zero, mul_zero,
      whitneySuperlevelAvg_apply]
    change 0 ≤ (Complex.diskAreaMeasure.real E)⁻¹ * ∫ z in E, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure
    rw [hE_empty, setIntegral_empty, mul_zero]
  · obtain ⟨z₀, hz₀⟩ := nonempty_iff_ne_empty.mpr hE_empty
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hE_open z₀ hz₀
    have hz₀_disc : z₀ ∈ Metric.ball (0 : ℂ) 1 := whitneyDisk_subset_unitDisc a r (hE_sub hz₀)
    set ρ' := min ρ ((1 - ‖z₀‖) / 2)
    have hρ' : 0 < ρ' := lt_min hρ (half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz₀_disc)))
    have hball' : Metric.ball z₀ ρ' ⊆ E := (Metric.ball_subset_ball (min_le_left _ _)).trans hball
    have hball_disc : Metric.ball z₀ ρ' ⊆ Metric.ball (0 : ℂ) 1 :=
      hball'.trans (hE_sub.trans (whitneyDisk_subset_unitDisc a r))
    have hE_pos : 0 < Complex.diskAreaMeasure.real E := by
      have harea : Complex.diskAreaMeasure.real (Metric.ball z₀ ρ') = ρ' ^ 2 := by
        rw [Measure.real_def, diskAreaMeasure_ball_of_subset hρ'.le hball_disc,
          ENNReal.toReal_ofReal (sq_nonneg _)]
      have hmono := ENNReal.toReal_mono (measure_lt_top Complex.diskAreaMeasure E).ne
        (measure_mono hball')
      rw [← Measure.real_def, ← Measure.real_def, harea] at hmono
      exact (sq_pos_of_pos hρ').trans_le hmono
    have hθ_le : θ ^ 2 * ‖f a‖ ^ 2 ≤ whitneySuperlevelAvg f r θ a := by
      have hpt : ∀ z ∈ E, θ ^ 2 * ‖f a‖ ^ 2 ≤ ‖f z‖ ^ 2 := fun z hz ↦ by
        have hlt := ((mem_whitneySuperlevelSet_iff f a z r θ).mp hz).2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hθ.1.le (norm_nonneg _)) hlt.le 2
      have hmono := setIntegral_mono_on (integrableOn_const (C := θ ^ 2 * ‖f a‖ ^ 2)
        (hs := (measure_lt_top _ E).ne)) hint_E hE_open.measurableSet hpt
      rw [setIntegral_const, smul_eq_mul] at hmono
      rw [whitneySuperlevelAvg_apply, le_inv_mul_iff₀ hE_pos]
      linarith
    have hdiff_le : ∫ z in S \ E, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure ≤
        Complex.diskAreaMeasure.real (S \ E) * whitneySuperlevelAvg f r θ a := by
      have hpt : ∀ z ∈ S \ E, ‖f z‖ ^ 2 ≤ whitneySuperlevelAvg f r θ a := fun z ⟨hzS, hzE⟩ ↦ by
        have hle : ‖f z‖ ≤ θ * ‖f a‖ := by
          by_contra hlt; push Not at hlt
          exact hzE ((mem_whitneySuperlevelSet_iff f a z r θ).mpr ⟨hzS, hlt⟩)
        have hsq : ‖f z‖ ^ 2 ≤ (θ * ‖f a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow] at hsq; exact hsq.trans hθ_le
      have hmono := setIntegral_mono_on hint_diff (integrableOn_const
        (C := whitneySuperlevelAvg f r θ a) (hs := (measure_lt_top _ _).ne))
        ((measurableSet_whitneyDisk a r).diff hE_open.measurableSet) hpt
      simpa only [setIntegral_const, smul_eq_mul] using hmono
    have hsplit_int : ∫ z in S, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure =
        ∫ z in E, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure +
          ∫ z in S \ E, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := by
      rw [← setIntegral_union (disjoint_sdiff_self_right)
        ((measurableSet_whitneyDisk a r).diff hE_open.measurableSet) hint_E hint_diff,
        union_sdiff_cancel hE_sub]
    have hsplit_area : Complex.diskAreaMeasure.real S =
        Complex.diskAreaMeasure.real E + Complex.diskAreaMeasure.real (S \ E) := by
      rw [← measureReal_union (disjoint_sdiff_self_right)
        ((measurableSet_whitneyDisk a r).diff hE_open.measurableSet), union_sdiff_cancel hE_sub]
    have hE_int : ∫ z in E, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure =
        Complex.diskAreaMeasure.real E * whitneySuperlevelAvg f r θ a := by
      rw [whitneySuperlevelAvg_apply, ← mul_assoc, mul_inv_cancel₀ hE_pos.ne', one_mul]
    rw [inv_mul_le_iff₀ hS_pos, hsplit_int, hE_int, hsplit_area, add_mul]
    linarith

private lemma measurable_diskHarmonicBergman {p : ℝ} {w : ℂ → ℝ≥0∞}
    (f : Complex.DiskMeasureHarmonicBergmanSpace p w) : Measurable (f : ℂ → ℂ) := by
  classical
  have hpw : (Metric.ball (0 : ℂ) 1).piecewise (f : ℂ → ℂ) 0 = (f : ℂ → ℂ) := by
    ext z; by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, Pi.zero_apply, f.eq_zero_of_notMem hz]
  rw [← hpw]
  exact f.continuousOn.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

private noncomputable def whitneyProdRegion (r : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ∈ Metric.ball (0 : ℂ) 1 ∧ p.2 ∈ whitneyDisk p.1 r}

private lemma isOpen_whitneyProdRegion (r : ℝ) : IsOpen (whitneyProdRegion r) := by
  have heq : whitneyProdRegion r =
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∩
        (fun p : ℂ × ℂ ↦ r * (1 - ‖p.1‖) - ‖p.2 - p.1‖) ⁻¹' Ioi 0 := by
    ext p; simp only [whitneyProdRegion, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage,
      mem_Ioi, sub_pos, mem_whitneyDisk_iff, mem_ball_iff_norm]; tauto
  rw [heq]
  exact (isOpen_ball.prod isOpen_ball).inter (isOpen_Ioi.preimage (by fun_prop))

private noncomputable def whitneySuperProdRegion (f : ℂ → ℂ) (r θ : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ∈ Metric.ball (0 : ℂ) 1 ∧ p.2 ∈ whitneySuperlevelSet f p.1 r θ}

private lemma isOpen_whitneySuperProdRegion {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) (r θ : ℝ) :
    IsOpen (whitneySuperProdRegion f r θ) := by
  have heq : whitneySuperProdRegion f r θ = whitneyProdRegion r ∩
      ((Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∩
        (fun p : ℂ × ℂ ↦ ‖f p.2‖ - θ * ‖f p.1‖) ⁻¹' Ioi 0) := by
    ext p; simp only [whitneySuperProdRegion, whitneyProdRegion, mem_ofPred_eq, mem_inter_iff,
      mem_prod, mem_preimage, mem_Ioi, sub_pos, mem_whitneySuperlevelSet_iff]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨⟨h1, whitneyDisk_subset_unitDisc p.1 r h2⟩, h3⟩⟩,
      fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]
  have h1 : ContinuousOn (fun p : ℂ × ℂ ↦ ‖f p.2‖)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
    (hf.comp (continuousOn_snd (s := Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
      fun _ hp ↦ (mem_prod.mp hp).2).norm
  have h2 : ContinuousOn (fun p : ℂ × ℂ ↦ θ * ‖f p.1‖)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
    continuousOn_const.mul
      (hf.comp (continuousOn_fst (s := Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
        fun _ hp ↦ (mem_prod.mp hp).1).norm
  exact (isOpen_whitneyProdRegion r).inter
    ((h1.sub h2).isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) isOpen_Ioi)

private lemma enorm_sq_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z)]

private lemma measurableSet_whitneySublevelSet {w : ℂ → ℝ≥0∞}
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 w) {r ε : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurableSet (whitneySublevelSet f r ε) := by
  have hm_f : Measurable (f : ℂ → ℂ) := measurable_diskHarmonicBergman f
  have hm_W : MeasurableSet (whitneyProdRegion r) := (isOpen_whitneyProdRegion r).measurableSet
  have hm_int : Measurable fun a : ℂ ↦
      (∫⁻ z, (whitneyProdRegion r).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)
        ∂Complex.diskAreaMeasure).toReal :=
    (Measurable.lintegral_prod_right (f := fun a z ↦
      (whitneyProdRegion r).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z))
      ((hm_f.comp measurable_snd).eNorm.pow_const 2 |>.indicator hm_W)).ennreal_toReal
  have hm_area : Measurable fun a : ℂ ↦ r ^ 2 * (1 - ‖a‖) ^ 2 := by fun_prop
  let g : ℂ → ℝ := fun a ↦
    (ε / (r ^ 2 * (1 - ‖a‖) ^ 2)) *
      (∫⁻ z, (whitneyProdRegion r).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)
        ∂Complex.diskAreaMeasure).toReal - ‖f a‖ ^ 2
  have hm_g : Measurable g :=
    ((measurable_const.div hm_area).mul hm_int).sub (hm_f.norm.pow_const 2)
  have heq : whitneySublevelSet f r ε = Metric.ball (0 : ℂ) 1 ∩ g ⁻¹' Ici 0 := by
    ext a; simp only [mem_whitneySublevelSet_iff, mem_inter_iff, mem_preimage, mem_Ici, g,
      sub_nonneg]
    refine and_congr_right fun ha ↦ ?_
    have harea : Complex.diskAreaMeasure.real (whitneyDisk a r) = r ^ 2 * (1 - ‖a‖) ^ 2 := by
      rw [Measure.real_def, diskAreaMeasure_whitneyDisk ha hr.1.le hr.2.le,
        ENNReal.toReal_ofReal (by positivity)]
    have hint : (∫⁻ z, (whitneyProdRegion r).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)
        ∂Complex.diskAreaMeasure).toReal =
        ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := by
      have hind : (fun z ↦ (whitneyProdRegion r).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)) =
          (whitneyDisk a r).indicator (fun z ↦ ‖f z‖ₑ ^ 2) := by
        ext z; by_cases hz : z ∈ whitneyDisk a r
        · have hp : (a, z) ∈ whitneyProdRegion r := ⟨ha, hz⟩
          rw [indicator_of_mem hp, indicator_of_mem hz]
        · have hp : (a, z) ∉ whitneyProdRegion r := fun h ↦ hz h.2
          rw [indicator_of_notMem hp, indicator_of_notMem hz]
      rw [hind, lintegral_indicator (measurableSet_whitneyDisk a r)]
      simp_rw [enorm_sq_eq_ofReal]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_sq_whitneyDisk_of_harmonicOnNhd f.harmonicOnNhd ha hr)
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_whitneyDisk a r)
          fun _ _ ↦ sq_nonneg _)]
    rw [harea, hint]
  rw [heq]; exact isOpen_ball.measurableSet.inter (hm_g measurableSet_Ici)

private lemma measurableSet_whitneyAvgSublevelSet {w : ℂ → ℝ≥0∞}
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 w) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ε θ : ℝ) : MeasurableSet (whitneyAvgSublevelSet f r ε θ) := by
  have hm_f : Measurable (f : ℂ → ℂ) := measurable_diskHarmonicBergman f
  have hm_E : MeasurableSet (whitneySuperProdRegion f r θ) :=
    (isOpen_whitneySuperProdRegion f.continuousOn r θ).measurableSet
  have hm_area : Measurable fun a : ℂ ↦
      (∫⁻ z, (whitneySuperProdRegion f r θ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z)
        ∂Complex.diskAreaMeasure).toReal :=
    (Measurable.lintegral_prod_right (f := fun a z ↦
      (whitneySuperProdRegion f r θ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z))
      (measurable_const.indicator hm_E)).ennreal_toReal
  have hm_int : Measurable fun a : ℂ ↦
      (∫⁻ z, (whitneySuperProdRegion f r θ).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)
        ∂Complex.diskAreaMeasure).toReal :=
    (Measurable.lintegral_prod_right (f := fun a z ↦
      (whitneySuperProdRegion f r θ).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z))
      ((hm_f.comp measurable_snd).eNorm.pow_const 2 |>.indicator hm_E)).ennreal_toReal
  let g : ℂ → ℝ := fun a ↦
    ε ^ 2 * ((∫⁻ z, (whitneySuperProdRegion f r θ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z)
      ∂Complex.diskAreaMeasure).toReal⁻¹ *
      (∫⁻ z, (whitneySuperProdRegion f r θ).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)
        ∂Complex.diskAreaMeasure).toReal) - ‖f a‖ ^ 2
  have hm_g : Measurable g :=
    (measurable_const.mul (hm_area.inv.mul hm_int)).sub (hm_f.norm.pow_const 2)
  have heq : whitneyAvgSublevelSet f r ε θ = Metric.ball (0 : ℂ) 1 ∩ g ⁻¹' Ici 0 := by
    ext a; simp only [mem_whitneyAvgSublevelSet_iff, mem_inter_iff, mem_preimage, mem_Ici, g,
      sub_nonneg, whitneySuperlevelAvg_apply]
    refine and_congr_right fun ha ↦ ?_
    have hE_meas : MeasurableSet (whitneySuperlevelSet f a r θ) :=
      (isOpen_whitneySuperlevelSet f.harmonicOnNhd a r θ).measurableSet
    have h1 : (fun z ↦ (whitneySuperProdRegion f r θ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z)) =
        (whitneySuperlevelSet f a r θ).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext z; by_cases hz : z ∈ whitneySuperlevelSet f a r θ
      · have hp : (a, z) ∈ whitneySuperProdRegion f r θ := ⟨ha, hz⟩
        rw [indicator_of_mem hp, indicator_of_mem hz]
      · have hp : (a, z) ∉ whitneySuperProdRegion f r θ := fun h ↦ hz h.2
        rw [indicator_of_notMem hp, indicator_of_notMem hz]
    have h2 : (fun z ↦ (whitneySuperProdRegion f r θ).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)) =
        (whitneySuperlevelSet f a r θ).indicator (fun z ↦ ‖f z‖ₑ ^ 2) := by
      ext z; by_cases hz : z ∈ whitneySuperlevelSet f a r θ
      · have hp : (a, z) ∈ whitneySuperProdRegion f r θ := ⟨ha, hz⟩
        rw [indicator_of_mem hp, indicator_of_mem hz]
      · have hp : (a, z) ∉ whitneySuperProdRegion f r θ := fun h ↦ hz h.2
        rw [indicator_of_notMem hp, indicator_of_notMem hz]
    have harea : (∫⁻ z, (whitneySuperProdRegion f r θ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z)
        ∂Complex.diskAreaMeasure).toReal =
        Complex.diskAreaMeasure.real (whitneySuperlevelSet f a r θ) := by
      rw [h1, lintegral_indicator hE_meas, setLIntegral_one, Measure.real_def]
    have hint_E : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (whitneySuperlevelSet f a r θ)
        Complex.diskAreaMeasure :=
      (integrableOn_sq_whitneyDisk_of_harmonicOnNhd f.harmonicOnNhd ha hr).mono_set
        fun _ hz ↦ ((mem_whitneySuperlevelSet_iff f a _ r θ).mp hz).1
    have hint : (∫⁻ z, (whitneySuperProdRegion f r θ).indicator (fun p ↦ ‖f p.2‖ₑ ^ 2) (a, z)
        ∂Complex.diskAreaMeasure).toReal =
        ∫ z in whitneySuperlevelSet f a r θ, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := by
      rw [h2, lintegral_indicator hE_meas]
      simp_rw [enorm_sq_eq_ofReal]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_E (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (setIntegral_nonneg hE_meas fun _ _ ↦ sq_nonneg _)]
    rw [harea, hint]
  rw [heq]; exact isOpen_ball.measurableSet.inter (hm_g measurableSet_Ici)

private lemma setIntegral_whitney_tonelli_of_bound {w : ℂ → ℝ≥0∞}
    [Complex.IsAdmissibleDiskWeight w] {r C₃ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC₃ : 0 < C₃)
    (h_schur : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal C₃ * w z)
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 w) {S G₀ : Set ℂ} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ Metric.ball (0 : ℂ) 1) (hG₀_meas : MeasurableSet G₀) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbd : ∀ a ∈ S, ‖f a‖ ^ 2 ≤ (κ / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
      ∫ z in G₀ ∩ whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure) :
    ∫ a in S, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤
      C₃ * κ * ∫ z in G₀, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w := by
  have hm_f : Measurable (f : ℂ → ℂ) := measurable_diskHarmonicBergman f
  have hm_W : MeasurableSet (whitneyProdRegion r) := (isOpen_whitneyProdRegion r).measurableSet
  have hm_prod : MeasurableSet (whitneyProdRegion r ∩ (S ×ˢ G₀)) :=
    hm_W.inter (hSm.prod hG₀_meas)
  let K : ℂ → ℂ → ℝ≥0∞ := fun a z ↦ w a * (whitneyProdRegion r ∩ (S ×ˢ G₀)).indicator
    (fun p ↦ (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹ * ‖f p.2‖ₑ ^ 2) (a, z)
  have hK_meas : AEMeasurable (Function.uncurry K)
      (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) :=
    Complex.IsAdmissibleDiskWeight.aemeasurable.comp_fst.mul
      (((ENNReal.measurable_ofReal.comp (by fun_prop)).inv.mul
        ((hm_f.comp measurable_snd).eNorm.pow_const 2)).indicator hm_prod).aemeasurable
  have hset_eq : ∀ {T : Set ℂ}, MeasurableSet T →
      ENNReal.ofReal (∫ x in T, ‖f x‖ ^ 2 ∂Complex.diskWeightMeasure w) =
        ∫⁻ x, T.indicator (fun x ↦ w x * ‖f x‖ₑ ^ 2) x ∂Complex.diskAreaMeasure :=
    fun {T} hTm ↦ by
    simp_rw [enorm_sq_eq_ofReal]
    rw [ofReal_integral_eq_lintegral_ofReal f.integrable_norm_sq.integrableOn
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← lintegral_indicator hTm, Complex.diskWeightMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ Complex.IsAdmissibleDiskWeight.aemeasurable
        ((Measurable.ennreal_ofReal (hm_f.norm.pow_const 2)).indicator hTm).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ T <;> simp [hx]
  have hL_eq := hset_eq hSm
  have hR_eq := (hset_eq hG₀_meas).symm
  have hrow : ∀ᵐ a ∂Complex.diskAreaMeasure,
      S.indicator (fun a ↦ w a * ‖f a‖ₑ ^ 2) a ≤
        ENNReal.ofReal κ * ∫⁻ z, K a z ∂Complex.diskAreaMeasure := by
    filter_upwards [Complex.IsAdmissibleDiskWeight.ae_lt_top (w := w)] with a hwa
    by_cases ha : a ∈ S
    · have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := hS_sub ha
      rw [indicator_of_mem ha]
      have harea_eq : Complex.diskAreaMeasure (whitneyDisk a r) =
          ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2) :=
        diskAreaMeasure_whitneyDisk ha_ball hr.1.le hr.2.le
      have hden_pos : 0 < ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2) := by
        rw [← harea_eq]; exact diskAreaMeasure_whitneyDisk_pos ha_ball hr.1
      have hVm : MeasurableSet (G₀ ∩ whitneyDisk a r) :=
        hG₀_meas.inter (measurableSet_whitneyDisk a r)
      have hint_eq : ∫⁻ z in G₀ ∩ whitneyDisk a r, ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure =
          ENNReal.ofReal (∫ z in G₀ ∩ whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure) := by
        simp_rw [enorm_sq_eq_ofReal]
        exact (ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_sq_whitneyDisk_of_harmonicOnNhd f.harmonicOnNhd ha_ball hr).mono_set
            inter_subset_right) (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      have hK_row : ∀ z : ℂ, K a z = w a * (ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2))⁻¹ *
          (G₀ ∩ whitneyDisk a r).indicator (fun z ↦ ‖f z‖ₑ ^ 2) z := fun z ↦ by
        dsimp [K]; by_cases hz : z ∈ G₀ ∩ whitneyDisk a r
        · have hp : (a, z) ∈ whitneyProdRegion r ∩ (S ×ˢ G₀) := ⟨⟨ha_ball, hz.2⟩, ha, hz.1⟩
          rw [indicator_of_mem hp, indicator_of_mem hz]; ring
        · have hp : (a, z) ∉ whitneyProdRegion r ∩ (S ×ˢ G₀) := fun h ↦ hz ⟨h.2.2, h.1.2⟩
          rw [indicator_of_notMem hp, indicator_of_notMem hz, mul_zero, mul_zero]
      have hne_top : w a * (ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2))⁻¹ ≠ ∞ :=
        ENNReal.mul_ne_top hwa.ne (ENNReal.inv_ne_top.mpr hden_pos.ne')
      simp_rw [hK_row]; rw [lintegral_const_mul' _ _ hne_top, lintegral_indicator hVm, hint_eq]
      have hS_pos := diskAreaMeasure_real_whitneyDisk_pos ha_ball hr
      have hbd_e := ENNReal.ofReal_le_ofReal (hbd a ha)
      rw [ENNReal.ofReal_mul (div_nonneg hκ hS_pos.le), ENNReal.ofReal_div_of_pos hS_pos,
        Measure.real_def, ENNReal.ofReal_toReal (measure_lt_top _ _).ne, harea_eq,
        div_eq_mul_inv, ← enorm_sq_eq_ofReal] at hbd_e
      calc w a * ‖f a‖ₑ ^ 2
        _ ≤ w a * (ENNReal.ofReal κ * (ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2))⁻¹ *
              ENNReal.ofReal
                (∫ z in G₀ ∩ whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure)) :=
            mul_le_mul_right hbd_e _
        _ = ENNReal.ofReal κ * (w a * (ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2))⁻¹ *
              ENNReal.ofReal
                (∫ z in G₀ ∩ whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure)) := by
            ring
    · rw [indicator_of_notMem ha]; exact bot_le
  have hcol : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∫⁻ a, K a z ∂Complex.diskAreaMeasure ≤
      G₀.indicator (fun z ↦ ENNReal.ofReal C₃ * (w z * ‖f z‖ₑ ^ 2)) z := fun z hz ↦ by
    by_cases hzG : z ∈ G₀
    · rw [indicator_of_mem hzG]
      have hpt : ∀ a : ℂ, K a z ≤ ‖f z‖ₑ ^ 2 * (Metric.ball (0 : ℂ) 1).indicator
          (fun a ↦ (whitneyDisk a r).indicator
            (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z) a := fun a ↦ by
        dsimp [K]; by_cases haS : a ∈ S
        · have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := hS_sub haS
          by_cases hza : z ∈ whitneyDisk a r
          · have hp : (a, z) ∈ whitneyProdRegion r ∩ (S ×ˢ G₀) := ⟨⟨ha_ball, hza⟩, haS, hzG⟩
            rw [indicator_of_mem hp, indicator_of_mem ha_ball, indicator_of_mem hza,
              ← diskAreaMeasure_whitneyDisk ha_ball hr.1.le hr.2.le, div_eq_mul_inv]
            ring_nf; exact le_rfl
          · have hp : (a, z) ∉ whitneyProdRegion r ∩ (S ×ˢ G₀) := fun h ↦ hza h.1.2
            rw [indicator_of_notMem hp, mul_zero]; exact bot_le
        · have hp : (a, z) ∉ whitneyProdRegion r ∩ (S ×ˢ G₀) := fun h ↦ haS h.2.1
          rw [indicator_of_notMem hp, mul_zero]; exact bot_le
      have hfz_ne : ‖f z‖ₑ ^ 2 ≠ ∞ := ENNReal.pow_ne_top eNorm_lt_top.ne
      calc ∫⁻ a, K a z ∂Complex.diskAreaMeasure
        _ ≤ ∫⁻ a, ‖f z‖ₑ ^ 2 * (Metric.ball (0 : ℂ) 1).indicator
              (fun a ↦ (whitneyDisk a r).indicator
                (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z) a
              ∂Complex.diskAreaMeasure := lintegral_mono hpt
        _ = ‖f z‖ₑ ^ 2 * ∫⁻ a in Metric.ball (0 : ℂ) 1, (whitneyDisk a r).indicator
              (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
              ∂Complex.diskAreaMeasure := by
            rw [lintegral_const_mul' _ _ hfz_ne, lintegral_indicator isOpen_ball.measurableSet]
        _ ≤ ‖f z‖ₑ ^ 2 * (ENNReal.ofReal C₃ * w z) := mul_le_mul_right (h_schur z hz) _
        _ = ENNReal.ofReal C₃ * (w z * ‖f z‖ₑ ^ 2) := by ring
    · rw [indicator_of_notMem hzG]
      have h0 : ∀ a : ℂ, K a z = 0 := fun a ↦ by
        have hp : (a, z) ∉ whitneyProdRegion r ∩ (S ×ˢ G₀) := fun h ↦ hzG h.2.2
        dsimp [K]; rw [indicator_of_notMem hp, mul_zero]
      simp_rw [h0, lintegral_zero]; exact le_rfl
  have hmain : ENNReal.ofReal (∫ a in S, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w) ≤
      ENNReal.ofReal (C₃ * κ * ∫ z in G₀, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w) := by
    calc ENNReal.ofReal (∫ a in S, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w)
      _ = ∫⁻ a, S.indicator (fun a ↦ w a * ‖f a‖ₑ ^ 2) a ∂Complex.diskAreaMeasure := hL_eq
      _ ≤ ∫⁻ a, ENNReal.ofReal κ * ∫⁻ z, K a z ∂Complex.diskAreaMeasure
            ∂Complex.diskAreaMeasure := lintegral_mono_ae hrow
      _ = ENNReal.ofReal κ * ∫⁻ a, ∫⁻ z, K a z ∂Complex.diskAreaMeasure
            ∂Complex.diskAreaMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal κ * ∫⁻ z, ∫⁻ a, K a z ∂Complex.diskAreaMeasure
            ∂Complex.diskAreaMeasure := by rw [lintegral_lintegral_swap hK_meas]
      _ ≤ ENNReal.ofReal κ * ∫⁻ z,
            G₀.indicator (fun z ↦ ENNReal.ofReal C₃ * (w z * ‖f z‖ₑ ^ 2)) z
            ∂Complex.diskAreaMeasure :=
          mul_le_mul_right (lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono hcol)) _
      _ = ENNReal.ofReal κ * (ENNReal.ofReal C₃ *
            ∫⁻ z, G₀.indicator (fun z ↦ w z * ‖f z‖ₑ ^ 2) z ∂Complex.diskAreaMeasure) := by
          have hind_eq : (fun z ↦ G₀.indicator
              (fun z ↦ ENNReal.ofReal C₃ * (w z * ‖f z‖ₑ ^ 2)) z) =
              fun z ↦ ENNReal.ofReal C₃ * G₀.indicator (fun z ↦ w z * ‖f z‖ₑ ^ 2) z := by
            ext z; by_cases hz : z ∈ G₀ <;> simp [hz]
          rw [hind_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (C₃ * κ * ∫ z in G₀, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w) := by
          rw [hR_eq, ← ENNReal.ofReal_mul hC₃.le, ← ENNReal.ofReal_mul hκ]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₃.le hκ)
    (setIntegral_nonneg hG₀_meas fun _ _ ↦ sq_nonneg _))).mp hmain

private lemma setIntegral_whitney_tonelli_ball {w : ℂ → ℝ≥0∞}
    [Complex.IsAdmissibleDiskWeight w] {r C₃ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC₃ : 0 < C₃)
    (h_schur : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal C₃ * w z)
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 w) {S : Set ℂ} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbd : ∀ a ∈ S, ‖f a‖ ^ 2 ≤ (κ / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
      ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure) :
    ∫ a in S, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤ C₃ * κ * ‖f‖ ^ 2 := by
  have hball_eq : ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w =
      ‖f‖ ^ 2 := by
    rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [f.eq_zero_of_notMem hz, norm_zero, zero_pow (by norm_num)]
  rw [← hball_eq]
  refine setIntegral_whitney_tonelli_of_bound hr hC₃ h_schur f hSm hS_sub
    isOpen_ball.measurableSet hκ fun a ha ↦ ?_
  rw [inter_eq_right.mpr (whitneyDisk_subset_unitDisc a r)]
  exact hbd a ha

/-- **Lemma 5.7** (`\label{the integral over A}`): bound on the integral of `‖f‖^2` over the
sublevel set `A_ε`. -/
theorem setIntegral_whitneySublevelSet_le {w : ℂ → ℝ≥0∞} [Complex.IsAdmissibleDiskWeight w]
    {r C₃ ε : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC₃ : 0 < C₃) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_schur : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal C₃ * w z)
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 w) :
    ∫ a in whitneySublevelSet f r ε, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤
      C₃ * ε * ‖f‖ ^ 2 :=
  setIntegral_whitney_tonelli_ball hr hC₃ h_schur f (measurableSet_whitneySublevelSet f hr)
    (fun _ ha ↦ ((mem_whitneySublevelSet_iff f r ε _).mp ha).1) hε.1.le
    fun _ ha ↦ ((mem_whitneySublevelSet_iff f r ε _).mp ha).2

private lemma harmonic_sub_eval_zero_le_integral :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {g : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd g (Metric.ball (0 : ℂ) 1) →
      Integrable (fun w ↦ ‖g w‖ ^ 2) Complex.diskAreaMeasure →
      ∀ {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) (1 / 16) →
      ‖g z - g 0‖ ≤ C₀ * ‖z‖ * (∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hsub⟩ := Complex.exists_fderiv_submean_diskAreaMeasure_const 1 one_pos
  refine ⟨64 * C, by positivity, fun {g} hg hint2 {z} hz ↦ ?_⟩
  have hint1 : Integrable (fun w ↦ ‖g w‖) Complex.diskAreaMeasure := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint2)
      (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg.continuousOn.norm)
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖g w‖ ≤ 1 + ‖g w‖ ^ 2
    nlinarith [sq_nonneg (‖g w‖ - 1)]
  have hcs : ∫ w, ‖g w‖ ∂Complex.diskAreaMeasure ≤
      (∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) := by
    set t : ℝ := ∫ w, ‖g w‖ ∂Complex.diskAreaMeasure
    have ht0 : 0 ≤ t := integral_nonneg fun _ ↦ norm_nonneg _
    have hnn : 0 ≤ ∫ w, (‖g w‖ - t) ^ 2 ∂Complex.diskAreaMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ w, (‖g w‖ - t) ^ 2 ∂Complex.diskAreaMeasure =
        ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure - t ^ 2 := by
      have heq : (fun w ↦ (‖g w‖ - t) ^ 2) =
          fun w ↦ (‖g w‖ ^ 2 - 2 * t * ‖g w‖) + t ^ 2 := by ext w; ring
      rw [heq, integral_add (f := fun w ↦ ‖g w‖ ^ 2 - 2 * t * ‖g w‖) (g := fun _ ↦ t ^ 2)
          (hint2.sub (hint1.const_mul (2 * t))) (integrable_const (t ^ 2)),
        integral_sub (f := fun w ↦ ‖g w‖ ^ 2) (g := fun w ↦ 2 * t * ‖g w‖)
          hint2 (hint1.const_mul (2 * t)),
        integral_const_mul, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, one_mul]
      dsimp only [t]; ring
    have hsq : t ^ 2 ≤ ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure := by linarith
    calc t = (t ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]; norm_num
      _ ≤ (∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg t) hsq (by norm_num)
  have hdiff : ∀ ξ ∈ Metric.closedBall (0 : ℂ) (1 / 16), DifferentiableAt ℝ g ξ := fun ξ hξ ↦
    (hg.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hξ))
  have hbound : ∀ ξ ∈ Metric.closedBall (0 : ℂ) (1 / 16),
      ‖fderiv ℝ g ξ‖ ≤ 64 * C * ∫ w, ‖g w‖ ∂Complex.diskAreaMeasure := fun ξ hξ ↦ by
    have hsub_disc : Metric.ball ξ (1 / 4) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have := norm_add_le (w - ξ) ξ; rw [sub_add_cancel] at this
      linarith [mem_ball_iff_norm.mp hw, mem_closedBall_zero_iff.mp hξ]
    have harea : Complex.diskAreaMeasure.real (Metric.ball ξ (1 / 4)) = 1 / 16 := by
      rw [Measure.real_def, diskAreaMeasure_ball_of_subset (by norm_num) hsub_disc,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hderiv := hsub g ξ (1 / 4) (by norm_num) hsub_disc (hg.mono hsub_disc)
      (by simpa only [Real.rpow_one] using hint1.integrableOn)
    simp only [Real.rpow_one] at hderiv
    rw [harea, show (1 / 4 : ℝ) ^ (-1 : ℝ) = 4 by norm_num, show (1 / 16 : ℝ)⁻¹ = 16 by norm_num]
      at hderiv
    calc ‖fderiv ℝ g ξ‖
      _ ≤ C * 4 * 16 * ∫ w in Metric.ball ξ (1 / 4), ‖g w‖ ∂Complex.diskAreaMeasure := hderiv
      _ ≤ C * 4 * 16 * ∫ w, ‖g w‖ ∂Complex.diskAreaMeasure :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint1 (Eventually.of_forall fun _ ↦ norm_nonneg _))
            (by positivity)
      _ = 64 * C * ∫ w, ‖g w‖ ∂Complex.diskAreaMeasure := by ring
  have hmv := (convex_closedBall (0 : ℂ) (1 / 16)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (mem_closedBall_self (by norm_num)) hz
  rw [sub_zero] at hmv
  calc ‖g z - g 0‖
    _ ≤ 64 * C * (∫ w, ‖g w‖ ∂Complex.diskAreaMeasure) * ‖z‖ := hmv
    _ = 64 * C * ‖z‖ * ∫ w, ‖g w‖ ∂Complex.diskAreaMeasure := by ring
    _ ≤ 64 * C * ‖z‖ * (∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) := by gcongr

/-- **Claim inside Lemma 5.8** (`main.tex:1555–1557`): for `a ∉ A_ε`, the superlevel set
`E_θ(a)` occupies at least `c₀ * ε * |S(a, r)|`. -/
theorem whitneySuperlevelSet_area_lower {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {f : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) →
      ∀ {ε θ : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → θ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∀ {a : ℂ}, a ∈ Metric.ball (0 : ℂ) 1 →
      (ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
          ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure < ‖f a‖ ^ 2 →
      c₀ * ε * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (whitneySuperlevelSet f a r θ) := by
  obtain ⟨C₀, hC₀, hgrad⟩ := harmonic_sub_eval_zero_le_integral
  set c₀ : ℝ := min ((r / 16) ^ 2) (1 / (4 * C₀ ^ 2))
  have hc₀ : 0 < c₀ := lt_min (sq_pos_of_pos (div_pos hr.1 (by norm_num)))
    (div_pos one_pos (by positivity))
  refine ⟨c₀, hc₀, fun {f} hf {ε θ} hε hθ {a} ha hratio ↦ ?_⟩
  set s := r * (1 - ‖a‖)
  set g : ℂ → ℂ := fun w ↦ f (whitneyMap a s w)
  have hg_harm := harmonicOnNhd_comp_whitneyMap hf ha hr
  have hg_int := integrable_sq_comp_whitneyMap hf ha hr
  have hS_pos := diskAreaMeasure_real_whitneyDisk_pos ha hr
  have hg0 : g 0 = f a := by dsimp [g, whitneyMap]; simp
  have hratio_g : ε * ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure < ‖g 0‖ ^ 2 := by
    rw [setIntegral_whitneyDisk_eq_integral_whitneyMap ha hr, ← hg0] at hratio
    change (ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
        (Complex.diskAreaMeasure.real (whitneyDisk a r) *
          ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) < ‖g 0‖ ^ 2 at hratio
    rwa [show (ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
        (Complex.diskAreaMeasure.real (whitneyDisk a r) *
          ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) =
        ε * ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure by field_simp [hS_pos.ne']] at hratio
  have hg0_pos : 0 < ‖g 0‖ := by
    have hnn : 0 ≤ ε * ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure :=
      mul_nonneg hε.1.le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsq : 0 < ‖g 0‖ ^ 2 := hnn.trans_lt hratio_g
    exact norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, sq, mul_zero] at hsq; exact lt_irrefl 0 hsq
  have hint_sqrt : (∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) ≤
      ‖g 0‖ / Real.sqrt ε := by
    have hint_le : ∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure ≤ ‖g 0‖ ^ 2 / ε :=
      (le_div_iff₀' hε.1).mpr hratio_g.le
    calc (∫ w, ‖g w‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ)
      _ ≤ (‖g 0‖ ^ 2 / ε) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hint_le (by norm_num)
      _ = ‖g 0‖ / Real.sqrt ε := by
          rw [Real.div_rpow (sq_nonneg _) hε.1.le, ← Real.rpow_natCast ‖g 0‖ 2,
            ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
            Real.rpow_one, Real.sqrt_eq_rpow]
  set ρ : ℝ := min (r / 16) (Real.sqrt ε / (2 * C₀))
  have hρ_pos : 0 < ρ := lt_min (div_pos hr.1 (by norm_num))
    (div_pos (Real.sqrt_pos.mpr hε.1) (by positivity))
  have hρ_16 : ρ ≤ 1 / 16 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right hr.2.le (by norm_num))
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_16 (by norm_num)
  have hball_sub : Metric.ball (0 : ℂ) ρ ⊆ {w ∈ Metric.ball (0 : ℂ) 1 | θ * ‖g 0‖ < ‖g w‖} := by
    intro w hw
    have hw_norm : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    refine ⟨mem_ball_zero_iff.mpr (hw_norm.trans hρ_lt1), ?_⟩
    have hw_16 : w ∈ Metric.closedBall (0 : ℂ) (1 / 16) :=
      mem_closedBall_zero_iff.mpr (hw_norm.le.trans hρ_16)
    have hdiff := hgrad hg_harm hg_int hw_16
    have hw_bd : ‖w‖ ≤ Real.sqrt ε / (2 * C₀) := hw_norm.le.trans (min_le_right _ _)
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
    have hstep : C₀ * ‖w‖ * (∫ u, ‖g u‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) ≤
        1 / 2 * ‖g 0‖ := by
      calc C₀ * ‖w‖ * (∫ u, ‖g u‖ ^ 2 ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ)
        _ ≤ C₀ * (Real.sqrt ε / (2 * C₀)) * (‖g 0‖ / Real.sqrt ε) := by gcongr
        _ = 1 / 2 * ‖g 0‖ := by field_simp [hC₀.ne', hsqrt_pos.ne']
    have htri : ‖g 0‖ ≤ ‖g w‖ + ‖g w - g 0‖ := by
      have := norm_add_le (g w) (g 0 - g w)
      rw [add_sub_cancel, norm_sub_rev] at this; exact this
    have hhalf : 1 / 2 * ‖g 0‖ ≤ ‖g w‖ := by linarith [hdiff.trans hstep]
    exact (mul_lt_mul_of_pos_right hθ.2 hg0_pos).trans_le hhalf
  have himg_sub : whitneyMap a s '' Metric.ball (0 : ℂ) ρ ⊆ whitneySuperlevelSet f a r θ := by
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨hw1, hgt⟩ := hball_sub hw
    exact (mem_whitneySuperlevelSet_iff f a _ r θ).mpr
      ⟨(whitneyMap_image_ball ha hr) ▸ mem_image_of_mem _ hw1, by simpa [g, hg0] using hgt⟩
  have harea_ball : Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) ρ) = ρ ^ 2 := by
    rw [Measure.real_def,
      diskAreaMeasure_ball_of_subset hρ_pos.le (Metric.ball_subset_ball hρ_lt1.le),
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have himg_area : Complex.diskAreaMeasure.real (whitneyMap a s '' Metric.ball (0 : ℂ) ρ) =
      ρ ^ 2 * Complex.diskAreaMeasure.real (whitneyDisk a r) := by
    rw [diskAreaMeasure_real_whitneyMap_image ha hr (Metric.ball_subset_ball hρ_lt1.le)
      isOpen_ball.measurableSet, harea_ball, mul_comm]
  have hc₀_le : c₀ * ε ≤ ρ ^ 2 := by
    dsimp [ρ]
    rcases le_total (r / 16) (Real.sqrt ε / (2 * C₀)) with hmin | hmin
    · rw [min_eq_left hmin]
      have h1 : c₀ ≤ (r / 16) ^ 2 := min_le_left _ _
      exact (mul_le_of_le_one_right hc₀.le hε.2.le).trans h1
    · rw [min_eq_right hmin, div_pow, Real.sq_sqrt hε.1.le]
      have h1 : c₀ ≤ 1 / (4 * C₀ ^ 2) := min_le_right _ _
      calc c₀ * ε ≤ (1 / (4 * C₀ ^ 2)) * ε := mul_le_mul_of_nonneg_right h1 hε.1.le
        _ = ε / (2 * C₀) ^ 2 := by ring
  have hmono := ENNReal.toReal_mono (measure_lt_top Complex.diskAreaMeasure _).ne
    (measure_mono (μ := Complex.diskAreaMeasure) himg_sub)
  rw [← Measure.real_def, ← Measure.real_def, himg_area] at hmono
  exact (mul_le_mul_of_nonneg_right hc₀_le hS_pos.le).trans hmono

/-- **Lemma 5.8** (`\label{the integral over B}`): bound on the integral of `‖f‖^2` over `B_ε`. -/
theorem setIntegral_whitneyAvgSublevelSet_le {w : ℂ → ℝ≥0∞} [Complex.IsAdmissibleDiskWeight w]
    {r C₃ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC₃ : 0 < C₃)
    (h_schur : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal C₃ * w z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε θ : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → θ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 w,
      ∫ a in whitneyAvgSublevelSet f r ε θ, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤
        C * ε * ‖f‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hclaim⟩ := whitneySuperlevelSet_area_lower hr
  refine ⟨C₃ * (1 + c₀⁻¹), by positivity, fun {ε θ} hε hθ f ↦ ?_⟩
  set A := whitneySublevelSet f r ε
  set B := whitneyAvgSublevelSet f r ε θ
  have hm_A := measurableSet_whitneySublevelSet f hr (ε := ε)
  have hm_B := measurableSet_whitneyAvgSublevelSet f hr ε θ
  have hsplit : ∫ a in B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤
      ∫ a in A, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w +
        ∫ a in B \ A, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w := by
    have hBA : B = (B ∩ A) ∪ (B \ A) := (inter_union_sdiff B A).symm
    have hint1 : IntegrableOn (fun a ↦ ‖f a‖ ^ 2) (B ∩ A) (Complex.diskWeightMeasure w) :=
      f.integrable_norm_sq.integrableOn
    have hint2 : IntegrableOn (fun a ↦ ‖f a‖ ^ 2) (B \ A) (Complex.diskWeightMeasure w) :=
      f.integrable_norm_sq.integrableOn
    have huni := setIntegral_union disjoint_inf_sdiff (hm_B.diff hm_A) hint1 hint2
    rw [← hBA] at huni; rw [huni]
    have hmono : ∫ a in B ∩ A, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤
        ∫ a in A, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w :=
      setIntegral_mono_set f.integrable_norm_sq.integrableOn
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall inter_subset_right)
    linarith
  have hA_le := setIntegral_whitneySublevelSet_le hr hC₃ hε h_schur f
  have hBA_le : ∫ a in B \ A, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤
      C₃ * (c₀⁻¹ * ε) * ‖f‖ ^ 2 := by
    refine setIntegral_whitney_tonelli_ball hr hC₃ h_schur f (hm_B.diff hm_A)
      (fun a ha ↦ ((mem_whitneyAvgSublevelSet_iff f r ε θ a).mp ha.1).1)
      (mul_pos (inv_pos.mpr hc₀) hε.1).le fun a ⟨haB, haA⟩ ↦ ?_
    have ha_ball := ((mem_whitneyAvgSublevelSet_iff f r ε θ a).mp haB).1
    have hfa_B := ((mem_whitneyAvgSublevelSet_iff f r ε θ a).mp haB).2
    have hnotA : (ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
        ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure < ‖f a‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact haA ((mem_whitneySublevelSet_iff f r ε a).mpr ⟨ha_ball, hle⟩)
    have hE_ge := hclaim f.harmonicOnNhd hε hθ ha_ball hnotA
    have hS_pos := diskAreaMeasure_real_whitneyDisk_pos ha_ball hr
    have hint_mono : ∫ z in whitneySuperlevelSet f a r θ, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure ≤
        ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure :=
      setIntegral_mono_set
        (integrableOn_sq_whitneyDisk_of_harmonicOnNhd f.harmonicOnNhd ha_ball hr)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hz ↦ ((mem_whitneySuperlevelSet_iff f a _ r θ).mp hz).1)
    have hinv_le : (Complex.diskAreaMeasure.real (whitneySuperlevelSet f a r θ))⁻¹ ≤
        (c₀ * ε * Complex.diskAreaMeasure.real (whitneyDisk a r))⁻¹ :=
      inv_anti₀ (mul_pos (mul_pos hc₀ hε.1) hS_pos) hE_ge
    have hE_meas : MeasurableSet (whitneySuperlevelSet f a r θ) :=
      (isOpen_whitneySuperlevelSet f.harmonicOnNhd a r θ).measurableSet
    rw [whitneySuperlevelAvg_apply] at hfa_B
    calc ‖f a‖ ^ 2
      _ ≤ ε ^ 2 * ((Complex.diskAreaMeasure.real (whitneySuperlevelSet f a r θ))⁻¹ *
            ∫ z in whitneySuperlevelSet f a r θ, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure) := hfa_B
      _ ≤ ε ^ 2 * ((c₀ * ε * Complex.diskAreaMeasure.real (whitneyDisk a r))⁻¹ *
            ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hinv_le hint_mono
            (setIntegral_nonneg hE_meas fun _ _ ↦ sq_nonneg _)
            (inv_nonneg.mpr (mul_nonneg (mul_nonneg hc₀.le hε.1.le) hS_pos.le))) (sq_nonneg ε)
      _ = (c₀⁻¹ * ε / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
            ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := by
          field_simp [hc₀.ne', hε.1.ne', hS_pos.ne']
  exact hsplit.trans ((add_le_add hA_le hBA_le).trans_eq (by ring))

/-- **Lemma 5.5** (`\label{the weight function w*}`), weight-agnostic Schur form: any admissible
weight satisfying the Whitney Schur bound satisfies the reverse Carleson inequality whenever
`G₀` has uniform Whitney density. -/
theorem reverseCarleson_of_whitney_schur {r C₃ δ₀ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hC₃ : 0 < C₃) (hδ₀ : 0 < δ₀) {w : ℂ → ℝ≥0∞} [Complex.IsAdmissibleDiskWeight w]
    (h_schur : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator (fun _ ↦ w a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal C₃ * w z)
    {G₀ : Set ℂ} (hG₀_meas : MeasurableSet G₀)
    (hG₀_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      δ₀ * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (G₀ ∩ whitneyDisk a r)) :
    IsReverseCarlesonSet w G₀ := by
  rw [isReverseCarlesonSet_iff]
  obtain ⟨C_B, hCB_pos, hB_bound⟩ := setIntegral_whitneyAvgSublevelSet_le hr hC₃ h_schur
  set ε : ℝ := min (1 / 2) (1 / (4 * C_B))
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos one_pos (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  have hCB_eps : C_B * ε ≤ 1 / 4 := by
    calc C_B * ε ≤ C_B * (1 / (4 * C_B)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCB_pos.le
      _ = 1 / 4 := by field_simp [hCB_pos.ne']
  set δ' : ℝ := min δ₀ (1 / 2)
  have hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨θ, hθ, h56⟩ := harmonic_superlevel_whitneyDisk_gt hr hε hδ'
  have hconst_pos : 0 < 4 * C₃ / (δ' * θ ^ 2) :=
    div_pos (mul_pos (by norm_num) hC₃) (mul_pos hδ'.1 (sq_pos_of_pos hθ.1))
  refine ⟨4 * C₃ / (δ' * θ ^ 2), hconst_pos, fun f ↦ ?_⟩
  set B := whitneyAvgSublevelSet f r ε θ
  set D_B := Metric.ball (0 : ℂ) 1 \ B
  have hm_B : MeasurableSet B := measurableSet_whitneyAvgSublevelSet f hr ε θ
  have hm_DB : MeasurableSet D_B := isOpen_ball.measurableSet.diff hm_B
  have hB_sub : B ⊆ Metric.ball (0 : ℂ) 1 := fun _ ha ↦
    ((mem_whitneyAvgSublevelSet_iff f r ε θ _).mp ha).1
  have hB_int : ∫ a in B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤ (1 / 4) * ‖f‖ ^ 2 :=
    (hB_bound hε hθ f).trans (mul_le_mul_of_nonneg_right hCB_eps (sq_nonneg _))
  have hDB_ge : (3 / 4 : ℝ) * ‖f‖ ^ 2 ≤ ∫ a in D_B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w := by
    have huni : Metric.ball (0 : ℂ) 1 = D_B ∪ B := by
      ext z; dsimp [D_B]
      refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hB_sub h2)⟩
      by_cases hzB : z ∈ B <;> simp [hz, hzB]
    have hI : ∫ a in D_B ∪ B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w =
        ∫ a in D_B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w +
          ∫ a in B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w :=
      setIntegral_union disjoint_sdiff_self_left hm_B
        f.integrable_norm_sq.integrableOn f.integrable_norm_sq.integrableOn
    rw [← huni] at hI
    have hball_eq : ∫ a in Metric.ball (0 : ℂ) 1, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w =
        ‖f‖ ^ 2 := by
      rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha ↦ by
        rw [f.eq_zero_of_notMem ha, norm_zero, zero_pow (by norm_num)]
    linarith
  have hDB_le : ∫ a in D_B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w ≤
      C₃ * (2 / (δ' * θ ^ 2)) * ∫ z in G₀, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w := by
    refine setIntegral_whitney_tonelli_of_bound hr hC₃ h_schur f hm_DB sdiff_subset
      hG₀_meas (div_pos (by norm_num) (mul_pos hδ'.1 (sq_pos_of_pos hθ.1))).le fun a ha ↦ ?_
    have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := ha.1
    have haB : a ∉ B := ha.2
    have hgt_B : ε ^ 2 * whitneySuperlevelAvg f r θ a < ‖f a‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact haB ((mem_whitneyAvgSublevelSet_iff f r ε θ a).mpr ⟨ha_ball, hle⟩)
    have hgt_W : (ε ^ 2 / Complex.diskAreaMeasure.real (whitneyDisk a r)) *
        ∫ z in whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure < ‖f a‖ ^ 2 := by
      have havg := whitneySuperlevelAvg_ge_whitney_avg f.harmonicOnNhd ha_ball hr hθ
      have hmul := mul_le_mul_of_nonneg_left havg (sq_nonneg ε)
      rw [← mul_assoc] at hmul; rw [div_eq_mul_inv]
      exact hmul.trans_lt hgt_B
    have hE_gt := h56 f.harmonicOnNhd ha_ball hgt_W
    set U := whitneySuperlevelSet f a r θ
    set V := G₀ ∩ whitneyDisk a r
    change (1 - δ' / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) <
        Complex.diskAreaMeasure.real U at hE_gt
    have hU_sub : U ⊆ whitneyDisk a r := fun _ hz ↦
      ((mem_whitneySuperlevelSet_iff f a _ r θ).mp hz).1
    have hV_sub : V ⊆ whitneyDisk a r := inter_subset_right
    have hUm : MeasurableSet U :=
      (isOpen_whitneySuperlevelSet f.harmonicOnNhd a r θ).measurableSet
    have hVm : MeasurableSet V := hG₀_meas.inter (measurableSet_whitneyDisk a r)
    have hUV_le : Complex.diskAreaMeasure.real (U ∪ V) ≤
        Complex.diskAreaMeasure.real (whitneyDisk a r) :=
      ENNReal.toReal_mono (measure_lt_top Complex.diskAreaMeasure _).ne
        (measure_mono (union_subset hU_sub hV_sub))
    have hadd := measureReal_union_add_inter (μ := Complex.diskAreaMeasure) (s := U) hVm
    have hV_ge : δ' * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real V :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg).trans
        (hG₀_dense a ha_ball)
    have hUV_ge : (δ' / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (U ∩ V) := by linarith
    have hint_UV : (δ' * θ ^ 2 / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) *
        ‖f a‖ ^ 2 ≤ ∫ z in U ∩ V, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := by
      have hint_U : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (U ∩ V) Complex.diskAreaMeasure :=
        (integrableOn_sq_whitneyDisk_of_harmonicOnNhd f.harmonicOnNhd ha_ball hr).mono_set
          (inter_subset_left.trans hU_sub)
      have hpt : ∀ z ∈ U ∩ V, θ ^ 2 * ‖f a‖ ^ 2 ≤ ‖f z‖ ^ 2 := fun z hz ↦ by
        have hlt := ((mem_whitneySuperlevelSet_iff f a z r θ).mp hz.1).2
        rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hθ.1.le (norm_nonneg _)) hlt.le 2
      have hm := setIntegral_mono_on (integrableOn_const (C := θ ^ 2 * ‖f a‖ ^ 2)
        (hs := (measure_lt_top Complex.diskAreaMeasure _).ne)) hint_U (hUm.inter hVm) hpt
      simp only [setIntegral_const, smul_eq_mul] at hm
      calc (δ' * θ ^ 2 / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) * ‖f a‖ ^ 2
        _ = ((δ' / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r)) *
              (θ ^ 2 * ‖f a‖ ^ 2) := by ring
        _ ≤ Complex.diskAreaMeasure.real (U ∩ V) * (θ ^ 2 * ‖f a‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hUV_ge (mul_nonneg (sq_nonneg θ) (sq_nonneg _))
        _ ≤ ∫ z in U ∩ V, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := hm
    have hint_GV : (δ' * θ ^ 2 / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) *
        ‖f a‖ ^ 2 ≤ ∫ z in G₀ ∩ whitneyDisk a r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure :=
      hint_UV.trans <| setIntegral_mono_set
        ((integrableOn_sq_whitneyDisk_of_harmonicOnNhd f.harmonicOnNhd ha_ball hr).mono_set
          inter_subset_right) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall inter_subset_right)
    have hS_pos := diskAreaMeasure_real_whitneyDisk_pos ha_ball hr
    rw [div_mul_eq_mul_div, le_div_iff₀ hS_pos]
    have hmul := mul_le_mul_of_nonneg_left hint_GV
      (div_nonneg (zero_le_two (α := ℝ)) (mul_pos hδ'.1 (sq_pos_of_pos hθ.1)).le)
    have hcancel : 2 / (δ' * θ ^ 2) * ((δ' * θ ^ 2 / 2) *
        Complex.diskAreaMeasure.real (whitneyDisk a r) * ‖f a‖ ^ 2) =
        ‖f a‖ ^ 2 * Complex.diskAreaMeasure.real (whitneyDisk a r) := by
      field_simp [hδ'.1.ne', hθ.1.ne']
    linarith
  have hG₀_nn : 0 ≤ ∫ z in G₀, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w :=
    setIntegral_nonneg hG₀_meas fun _ _ ↦ sq_nonneg _
  have hconst_le : (4 / 3 : ℝ) * (C₃ * (2 / (δ' * θ ^ 2))) ≤ 4 * C₃ / (δ' * θ ^ 2) := by
    have hnn : 0 ≤ C₃ / (δ' * θ ^ 2) :=
      div_nonneg hC₃.le (mul_pos hδ'.1 (sq_pos_of_pos hθ.1)).le
    linarith [show (4 / 3 : ℝ) * (C₃ * (2 / (δ' * θ ^ 2))) =
        (8 / 3) * (C₃ / (δ' * θ ^ 2)) by ring,
      show 4 * C₃ / (δ' * θ ^ 2) = 4 * (C₃ / (δ' * θ ^ 2)) by ring]
  calc ‖f‖ ^ 2
    _ ≤ 4 / 3 * ∫ a in D_B, ‖f a‖ ^ 2 ∂Complex.diskWeightMeasure w := by linarith
    _ ≤ 4 / 3 * (C₃ * (2 / (δ' * θ ^ 2)) *
          ∫ z in G₀, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w) := by gcongr
    _ ≤ 4 * C₃ / (δ' * θ ^ 2) * ∫ z in G₀, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure w := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hconst_le hG₀_nn

/-- **Weight-agnostic Luecking–Wang–Zhao theorem**: any admissible disc weight satisfying the
Whitney-disc equivalence bound `C₁ * w a ≤ w z` on `a ∈ S(z, r)` satisfies the reverse
Carleson inequality whenever `G₀` has uniform Whitney density. -/
theorem reverseCarleson_of_whitney_equiv {r C₁ δ₀ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hC₁ : 0 < C₁) (hδ₀ : 0 < δ₀) {w : ℂ → ℝ≥0∞} [Complex.IsAdmissibleDiskWeight w]
    (h_equiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ a ∈ whitneyDisk z r,
      ENNReal.ofReal C₁ * w a ≤ w z)
    {G₀ : Set ℂ} (hG₀_meas : MeasurableSet G₀)
    (hG₀_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      δ₀ * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (G₀ ∩ whitneyDisk a r)) :
    IsReverseCarlesonSet w G₀ := by
  obtain ⟨C₃, hC₃, h_schur⟩ := schur_of_whitney_lower hr hC₁ h_equiv
  exact reverseCarleson_of_whitney_schur hr hC₃ hδ₀ h_schur hG₀_meas hG₀_dense

end Papers.arxiv_1603_06085
