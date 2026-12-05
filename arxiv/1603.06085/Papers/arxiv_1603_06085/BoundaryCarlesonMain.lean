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

public import Papers.arxiv_1603_06085.BoundaryCarleson
public import Papers.arxiv_1603_06085.ReverseCarlesonWeight

/-!
# Lemma 4.3, Lemma 4.1, and Lemma 5.5 Reverse Carleson Theorems (`arXiv:1603.06085v1`)

Formalizes Lemma 4.3 (`\label{D-K}`), Lemma 4.1 (`\label{reverse Carleson measure1}`), and the
explicit `whitneyAvgWeight` specialization of Lemma 5.5 (`\label{the weight function w*}`) of
Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*
(`arXiv:1603.06085v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 1. Lemma 4.3 (`\label{D-K}`): Analytic and Harmonic Kernel Localization -/

/-- Restricting `Complex.diskAreaMeasure` to `𝔻 ∩ S` agrees with restricting to `S`. -/
theorem diskAreaMeasure_restrict_ball_inter (S : Set ℂ) :
    Complex.diskAreaMeasure.restrict (Metric.ball (0 : ℂ) 1 ∩ S) =
      Complex.diskAreaMeasure.restrict S := by
  rw [← Measure.restrict_restrict isOpen_ball.measurableSet,
    Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae Complex.ae_mem_ball_diskAreaMeasure)]

/-- Real `Complex.diskAreaMeasure` of `𝔻 ∩ S` equals that of `S`. -/
theorem diskAreaMeasure_real_ball_inter (S : Set ℂ) :
    Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ S) =
      Complex.diskAreaMeasure.real S := by
  have h := congrArg (fun μ : Measure ℂ ↦ (μ Set.univ).toReal)
    (diskAreaMeasure_restrict_ball_inter S)
  simpa only [Measure.restrict_apply_univ, Measure.real_def] using h

/-- Interior disc membership for the boundary test point `z₀ = 1 - s * t` (`s, t ∈ (0, 1)`). -/
theorem boundaryTestPoint_mem {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ 1 - s * t ∧ 1 - s * t < 1 ∧ ((1 - s * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  have ha0 : 0 ≤ 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have ha1 : 1 - s * t < 1 := by nlinarith [hs.1, ht.1]
  refine ⟨ha0, ha1, ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1

/-- **Lemma 4.3 (`\label{D-K}`), analytic kernel version**: boundary-ball localization of
`g_s(λ) = √(1 + α) K_{z₀}^α(λ) (1 - |z₀|^2)^{(2 + α)/2}`. -/
theorem exists_boundaryBall_test_analytic (α γ : ℝ) [Fact (-1 < α)]
    (hγ : α < 0 → γ ∈ Set.Ioo 1 (-α⁻¹)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
      ∀ (G : Set ℂ), MeasurableSet G →
      let β : ℝ := if 0 ≤ α then 1 else 1 - 1 / γ
      let z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
      let g : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
      (∫ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
          ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure < ε) ∧
        (∫ ζ in G ∩ Metric.ball (1 : ℂ) t,
          ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤
            C * (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) /
              Complex.diskAreaMeasure.real
                (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ β) := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < 1 + α := by linarith
  have hα2 : 0 < 2 + α := by linarith
  obtain ⟨K₁, hK₁, hcompl⟩ := boundaryBall_analytic_compl_bound α
  set r₀ : ℝ := (ε / (2 * K₁)) ^ (2 + α)⁻¹
  set s : ℝ := min (1 / 4) r₀
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  have hs_pos : 0 < s := lt_min (by norm_num) hr₀_pos
  have hs_half : s < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hs_lt1 : s < 1 := hs_half.trans (by norm_num)
  have hcompl_lt : K₁ * s ^ (2 + α) < ε := by
    have hs_le : s ^ (2 + α) ≤ r₀ ^ (2 + α) :=
      Real.rpow_le_rpow hs_pos.le (min_le_right _ _) hα2.le
    have hr₀_pow : r₀ ^ (2 + α) = ε / (2 * K₁) := by
      dsimp [r₀]; rw [← Real.rpow_mul (div_pos hε (by positivity)).le,
        inv_mul_cancel₀ hα2.ne', Real.rpow_one]
    calc K₁ * s ^ (2 + α) ≤ K₁ * (ε / (2 * K₁)) :=
          mul_le_mul_of_nonneg_left (hs_le.trans_eq hr₀_pow) hK₁.le
      _ = ε / 2 := by field_simp [hK₁.ne']
      _ < ε := half_lt_self hε
  set M_s : ℝ := (1 + α) * (2 : ℝ) ^ (2 + α) * s ^ (-(2 + α))
  have hMs_pos : 0 < M_s := by positivity
  -- Shared pointwise bound `‖g ζ‖^2 ≤ M_s * t ^ (-(2 + α))` on `𝔻`
  have hg_pt_bd : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      ((1 - s * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        ‖(Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α ((1 - s * t : ℝ) : ℂ) ζ *
          ((1 - ‖((1 - s * t : ℝ) : ℂ)‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 ≤
          M_s * t ^ (-(2 + α)) := fun {t} ht ↦ by
    set z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
    have ha0 : 0 ≤ 1 - s * t := by nlinarith [hs_pos, hs_lt1, ht.1, ht.2]
    have ha1 : 1 - s * t < 1 := by nlinarith [hs_pos, ht.1]
    have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1
    have hz₀_norm : ‖z₀‖ = 1 - s * t := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]
    have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by rw [hz₀_norm]; nlinarith
    have h1z₀_le : 1 - ‖z₀‖ ^ 2 ≤ 2 * (s * t) := by rw [hz₀_norm]; nlinarith
    refine ⟨hz₀_mem, fun ζ hζ ↦ ?_⟩
    have hK_le := norm_analyticStandardKernel_sq_le_of_real α ha0 ha1 hζ
    dsimp [M_s]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg h1z₀_pos.le _), mul_pow, mul_pow,
      Real.sq_sqrt hα1.le, ← Real.rpow_natCast ((1 - ‖z₀‖ ^ 2) ^ _) 2,
      ← Real.rpow_mul h1z₀_pos.le, show (2 + α) / 2 * (2 : ℕ) = 2 + α by push_cast; ring]
    calc (1 + α) * ‖Complex.analyticStandardKernel α z₀ ζ‖ ^ 2 * (1 - ‖z₀‖ ^ 2) ^ (2 + α)
      _ ≤ (1 + α) * (s * t) ^ (-2 * (2 + α)) * (2 * (s * t)) ^ (2 + α) := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow h1z₀_pos.le h1z₀_le hα2.le)
            (Real.rpow_nonneg h1z₀_pos.le _)
            (mul_nonneg hα1.le (Real.rpow_nonneg (mul_pos hs_pos ht.1).le _))
          refine mul_le_mul_of_nonneg_left ?_ hα1.le
          dsimp only [z₀]
          rw [show 1 - (1 - s * t) = s * t by ring] at hK_le
          exact hK_le
      _ = (1 + α) * (2 : ℝ) ^ (2 + α) * ((s * t) ^ (-2 * (2 + α)) * (s * t) ^ (2 + α)) := by
          rw [Real.mul_rpow two_pos.le (mul_pos hs_pos ht.1).le]; ring
      _ = (1 + α) * (2 : ℝ) ^ (2 + α) * (s * t) ^ (-(2 + α)) := by
          rw [← Real.rpow_add (mul_pos hs_pos ht.1)]; congr 2; ring
      _ = (1 + α) * (2 : ℝ) ^ (2 + α) * s ^ (-(2 + α)) * t ^ (-(2 + α)) := by
          rw [Real.mul_rpow hs_pos.le ht.1.le]; ring
  by_cases hα0 : 0 ≤ α
  · refine ⟨s, ⟨hs_pos, hs_lt1⟩, M_s, hMs_pos, fun t ht G hGm ↦ ?_⟩
    set z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
    set g : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
      ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
    refine ⟨(hcompl s t ⟨hs_pos, hs_half⟩ ht).trans_lt hcompl_lt, ?_⟩
    rcases hg_pt_bd ht with ⟨hz₀_mem, hg_bd⟩
    have hpt : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 ∩ (G ∩ Metric.ball (1 : ℂ) t),
        ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ≤ M_s * t ^ (-2 : ℝ) := fun ζ ⟨hζ_ball, _, hζK⟩ ↦ by
      have h1ζ_lt : 1 - ‖ζ‖ < t := by
        have htri := norm_sub_norm_le (1 : ℂ) ζ; rw [norm_one] at htri
        have hd := mem_ball_iff_norm.mp hζK; rw [norm_sub_rev] at hd; linarith
      have hw_le : (1 - ‖ζ‖) ^ α ≤ t ^ α :=
        Real.rpow_le_rpow (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ_ball).le) h1ζ_lt.le hα0
      calc ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α
        _ ≤ (M_s * t ^ (-(2 + α))) * t ^ α :=
            mul_le_mul (hg_bd ζ hζ_ball) hw_le (Real.rpow_nonneg (sub_nonneg.mpr
              (mem_ball_zero_iff.mp hζ_ball).le) _)
              (mul_nonneg hMs_pos.le (Real.rpow_nonneg ht.1.le _))
        _ = M_s * (t ^ (-(2 + α)) * t ^ α) := by ring
        _ = M_s * t ^ (-2 : ℝ) := by rw [← Real.rpow_add ht.1]; congr 2; ring
    have hsplit_eq : ∫ ζ in G ∩ Metric.ball (1 : ℂ) t, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α
          ∂Complex.diskAreaMeasure =
        ∫ ζ in Metric.ball (0 : ℂ) 1 ∩ (G ∩ Metric.ball (1 : ℂ) t),
          ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure := by
      rw [diskAreaMeasure_restrict_ball_inter]
    have hint_cap : IntegrableOn (fun ζ ↦ ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)
        (Metric.ball (0 : ℂ) 1 ∩ (G ∩ Metric.ball (1 : ℂ) t)) Complex.diskAreaMeasure :=
      (integrableOn_boundaryBall_test_analytic α hz₀_mem).mono_set inter_subset_left
    have hmono := setIntegral_mono_on hint_cap (integrableOn_const (C := M_s * t ^ (-2 : ℝ))
      (hs := (measure_lt_top Complex.diskAreaMeasure _).ne))
      (isOpen_ball.measurableSet.inter (hGm.inter isOpen_ball.measurableSet)) hpt
    rw [setIntegral_const, smul_eq_mul] at hmono
    have harea_eq : Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩
        (G ∩ Metric.ball (1 : ℂ) t)) =
        Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) :=
      diskAreaMeasure_real_ball_inter _
    have hDK_bounds := diskAreaMeasure_real_inter_ball_unit_bounds norm_one ht.1 ht.2.le
    have hDK_pos : 0 <
        Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t) :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos ht.1) (by norm_num)) hDK_bounds.1
    have ht_inv : t ^ (-2 : ℝ) ≤
        (Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t))⁻¹ := by
      rw [Real.rpow_neg ht.1.le, Real.rpow_two]; exact inv_anti₀ hDK_pos hDK_bounds.2
    change _ ≤ M_s * (_ / _) ^ (if 0 ≤ α then 1 else 1 - 1 / γ)
    rw [show (if 0 ≤ α then (1 : ℝ) else 1 - 1 / γ) = 1 by split_ifs; rfl, Real.rpow_one]
    calc ∫ ζ in G ∩ Metric.ball (1 : ℂ) t, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure
      _ = ∫ ζ in Metric.ball (0 : ℂ) 1 ∩ (G ∩ Metric.ball (1 : ℂ) t),
            ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure := hsplit_eq
      _ ≤ Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) * (M_s * t ^ (-2 : ℝ)) := by
          rwa [harea_eq] at hmono
      _ ≤ Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) *
            (M_s * (Complex.diskAreaMeasure.real
              (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t))⁻¹) := by gcongr
      _ = M_s * (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) /
            Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) := by
          rw [div_eq_mul_inv]; ring
  · push Not at hα0
    have hγ_mem := hγ hα0
    have hγ1 : 1 < γ := hγ_mem.1
    have hαγ : -1 < α * γ := by
      have h2 := mul_lt_mul_of_neg_left hγ_mem.2 hα0
      rwa [mul_neg, mul_inv_cancel₀ hα0.ne] at h2
    have hαγ0 : α * γ < 0 := mul_neg_of_neg_of_pos hα0 (by linarith)
    set q : ℝ := γ / (γ - 1)
    have hconj : γ.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      exact ⟨hγ1, by dsimp [q]; rw [inv_div, ← one_div γ, ← add_div,
        show 1 + (γ - 1) = γ by ring, div_self (by linarith)]⟩
    have hq_inv : q⁻¹ = 1 - 1 / γ := by rw [one_div]; linarith [hconj.inv_add_inv_eq_one]
    have hβ_pos : 0 < 1 - 1 / γ := by rw [one_div]; linarith [inv_lt_one_of_one_lt₀ hγ1]
    set C_γ : ℝ := (4 * (1 + α * γ)⁻¹) ^ γ⁻¹
    have hCγ_pos : 0 < C_γ :=
      Real.rpow_pos_of_pos (mul_pos (by norm_num) (inv_pos.mpr (by linarith))) _
    refine ⟨s, ⟨hs_pos, hs_lt1⟩, M_s * C_γ, mul_pos hMs_pos hCγ_pos, fun t ht G hGm ↦ ?_⟩
    set z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
    set g : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
      ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
    refine ⟨(hcompl s t ⟨hs_pos, hs_half⟩ ht).trans_lt hcompl_lt, ?_⟩
    rcases hg_pt_bd ht with ⟨hz₀_mem, hg_bd⟩
    set D_G : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ (G ∩ Metric.ball (1 : ℂ) t)
    have hDGm : MeasurableSet D_G :=
      isOpen_ball.measurableSet.inter (hGm.inter isOpen_ball.measurableSet)
    have hsplit_eq : ∫ ζ in G ∩ Metric.ball (1 : ℂ) t, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α
          ∂Complex.diskAreaMeasure =
        ∫ ζ in D_G, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure := by
      dsimp only [D_G]; rw [diskAreaMeasure_restrict_ball_inter]
    have hint_w : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖) ^ α) D_G Complex.diskAreaMeasure :=
      (integrable_one_sub_norm_rpow_diskAreaMeasure α).integrableOn
    have hint_DG : IntegrableOn (fun ζ ↦ ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α) D_G
        Complex.diskAreaMeasure :=
      (integrableOn_boundaryBall_test_analytic α hz₀_mem).mono_set inter_subset_left
    have hint_step1 : ∫ ζ in D_G, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤
        M_s * t ^ (-(2 + α)) * ∫ ζ in D_G, (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_DG (hint_w.const_mul _) hDGm fun ζ hζ ↦ ?_
      dsimp only [g, z₀]
      exact mul_le_mul_of_nonneg_right (hg_bd ζ hζ.1)
        (Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ.1).le) _)
    set μ_G : Measure ℂ := Complex.diskAreaMeasure.restrict D_G
    have : Fact (-1 < α * γ) := ⟨hαγ⟩
    have hhold_re : ∫ ζ in D_G, (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤
        (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t)) ^ (1 - 1 / γ) *
          (∫ ζ in Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t,
            (1 - ‖ζ‖) ^ (α * γ) ∂Complex.diskAreaMeasure) ^ γ⁻¹ := by
      set F_w : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ α)
      have hFw_m : AEMeasurable F_w μ_G :=
        ((continuous_const.sub continuous_norm).measurable.pow_const α).ennreal_ofReal.aemeasurable
      have hl_hold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ_G hconj.symm aemeasurable_const hFw_m
        (f := fun _ ↦ (1 : ℝ≥0∞))
      simp only [Pi.mul_def, one_mul, ENNReal.one_rpow, lintegral_const] at hl_hold
      rw [one_div γ, one_div q, hq_inv] at hl_hold
      have hmu_univ : μ_G Set.univ =
          ENNReal.ofReal (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t)) := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
          ← ENNReal.ofReal_toReal (measure_lt_top _ _).ne, ← Measure.real_def]
        dsimp only [D_G]; rw [diskAreaMeasure_real_ball_inter]
      have hint_dt : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖) ^ (α * γ))
          (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t) Complex.diskAreaMeasure :=
        (integrable_one_sub_norm_rpow_diskAreaMeasure (α * γ)).integrableOn
      have hnn_αγ : ∀ᵐ ζ ∂Complex.diskAreaMeasure, 0 ≤ (1 - ‖ζ‖) ^ (α * γ) :=
        Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦
          Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _
      have hl_αγ : ∫⁻ ζ, F_w ζ ^ γ ∂μ_G ≤ ENNReal.ofReal
          (∫ ζ in Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t,
            (1 - ‖ζ‖) ^ (α * γ) ∂Complex.diskAreaMeasure) := by
        have hcon_l : ∫⁻ ζ in D_G, F_w ζ ^ γ ∂Complex.diskAreaMeasure =
            ∫⁻ ζ in D_G, ENNReal.ofReal ((1 - ‖ζ‖) ^ (α * γ)) ∂Complex.diskAreaMeasure :=
          setLIntegral_congr_fun hDGm fun ζ hζ ↦ by
            dsimp only [F_w]
            have h1ζ : 0 ≤ 1 - ‖ζ‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp hζ.1).le
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1ζ α) (by linarith),
              ← Real.rpow_mul h1ζ]
        change ∫⁻ ζ in D_G, F_w ζ ^ γ ∂Complex.diskAreaMeasure ≤ _
        rw [hcon_l, ofReal_integral_eq_lintegral_ofReal hint_dt (ae_restrict_of_ae hnn_αγ)]
        exact lintegral_mono_set fun _ h ↦ ⟨h.1, h.2.2⟩
      have hl_lhs : ∫⁻ ζ, F_w ζ ∂μ_G =
          ENNReal.ofReal (∫ ζ in D_G, (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure) :=
        (ofReal_integral_eq_lintegral_ofReal hint_w
          (ae_restrict_of_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦
            Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _))).symm
      rw [hl_lhs, hmu_univ, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hβ_pos.le]
        at hl_hold
      have hle_enn : ENNReal.ofReal (∫ ζ in D_G, (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure) ≤
          ENNReal.ofReal ((Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t)) ^ (1 - 1 / γ) *
            (∫ ζ in Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t,
              (1 - ‖ζ‖) ^ (α * γ) ∂Complex.diskAreaMeasure) ^ γ⁻¹) := by
        refine hl_hold.trans ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg
            (integral_nonneg_of_ae (ae_restrict_of_ae hnn_αγ)) (inv_nonneg.mpr (by linarith))]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hl_αγ (inv_nonneg.mpr (by linarith)))
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hnn_αγ)) _))).mp hle_enn
    have hint_αγ_le := integral_one_sub_norm_rpow_inter_ball_one_le hαγ hαγ0 ht.1 ht.2
    have hpow_αγ : (∫ ζ in Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t,
          (1 - ‖ζ‖) ^ (α * γ) ∂Complex.diskAreaMeasure) ^ γ⁻¹ ≤
        C_γ * t ^ (2 * γ⁻¹ + α) := by
      have hnn_int : 0 ≤ ∫ ζ in Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t,
          (1 - ‖ζ‖) ^ (α * γ) ∂Complex.diskAreaMeasure :=
        setIntegral_nonneg (isOpen_ball.measurableSet.inter isOpen_ball.measurableSet)
          fun ζ hζ ↦ Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ.1).le) _
      calc (∫ ζ in Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t,
              (1 - ‖ζ‖) ^ (α * γ) ∂Complex.diskAreaMeasure) ^ γ⁻¹
          ≤ ((4 * (1 + α * γ)⁻¹) * t ^ (2 + α * γ)) ^ γ⁻¹ :=
            Real.rpow_le_rpow hnn_int hint_αγ_le (by positivity)
        _ = C_γ * t ^ (2 * γ⁻¹ + α) := by
            rw [Real.mul_rpow (mul_nonneg (by norm_num) (inv_nonneg.mpr (by linarith)))
              (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]
            congr 2; field_simp [(by linarith : γ ≠ 0)]
    have hDK_bounds := diskAreaMeasure_real_inter_ball_unit_bounds norm_one ht.1 ht.2.le
    have hDK_pos : 0 <
        Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t) :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos ht.1) (by norm_num)) hDK_bounds.1
    have ht_pow_le : t ^ (-(2 + α)) * t ^ (2 * γ⁻¹ + α) ≤
        (Complex.diskAreaMeasure.real
          (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ (-(1 - 1 / γ)) := by
      have hexp : t ^ (-(2 + α)) * t ^ (2 * γ⁻¹ + α) = (t ^ 2) ^ (-(1 - 1 / γ)) := by
        rw [← Real.rpow_add ht.1, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le]
        congr 1; push_cast; rw [one_div]; ring
      rw [hexp]
      exact Real.rpow_le_rpow_of_nonpos hDK_pos hDK_bounds.2 (neg_nonpos.mpr hβ_pos.le)
    change _ ≤ M_s * C_γ * (_ / _) ^ (if 0 ≤ α then 1 else 1 - 1 / γ)
    rw [show (if 0 ≤ α then (1 : ℝ) else 1 - 1 / γ) = 1 - 1 / γ by
      split_ifs with hc
      · linarith
      · rfl]
    calc ∫ ζ in G ∩ Metric.ball (1 : ℂ) t, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure
      _ = ∫ ζ in D_G, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure := hsplit_eq
      _ ≤ M_s * t ^ (-(2 + α)) *
            ((Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t)) ^ (1 - 1 / γ) *
              (C_γ * t ^ (2 * γ⁻¹ + α))) := by
          refine hint_step1.trans (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg hMs_pos.le (Real.rpow_nonneg ht.1.le _)))
          exact hhold_re.trans
            (mul_le_mul_of_nonneg_left hpow_αγ (Real.rpow_nonneg measureReal_nonneg _))
      _ = M_s * C_γ * (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t)) ^ (1 - 1 / γ) *
            (t ^ (-(2 + α)) * t ^ (2 * γ⁻¹ + α)) := by ring
      _ ≤ M_s * C_γ * (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t)) ^ (1 - 1 / γ) *
            (Complex.diskAreaMeasure.real
              (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ (-(1 - 1 / γ)) :=
          mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
      _ = M_s * C_γ * (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) /
            Complex.diskAreaMeasure.real
              (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ (1 - 1 / γ) := by
          rw [Real.div_rpow measureReal_nonneg hDK_pos.le, Real.rpow_neg hDK_pos.le,
            div_eq_mul_inv (Complex.diskAreaMeasure.real _ ^ _), mul_assoc]

/-- Pointwise domination of `harmonicStandardKernel α` by `analyticStandardKernel α` on `𝔻`. -/
theorem norm_harmonicStandardKernel_le_mul_analytic (α : ℝ) [Fact (-1 < α)] {z₀ ζ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.harmonicStandardKernel α z₀ ζ‖ ≤
      (2 + (2 : ℝ) ^ (2 + α)) * ‖Complex.analyticStandardKernel α z₀ ζ‖ := by
  have h1z : ‖1 - star z₀ * ζ‖ ≤ 2 := by
    calc ‖1 - star z₀ * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖star z₀ * ζ‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, norm_mul, norm_star]
          nlinarith [norm_nonneg z₀, norm_nonneg ζ, mem_ball_zero_iff.mp hz₀,
            mem_ball_zero_iff.mp hζ]
      _ = 2 := by norm_num
  have hne : 1 - star z₀ * ζ ≠ 0 := by
    intro h0; have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, norm_star] at this
    nlinarith [norm_nonneg z₀, norm_nonneg ζ, mem_ball_zero_iff.mp hz₀, mem_ball_zero_iff.mp hζ]
  have hlow : (2 : ℝ) ^ (-(2 + α)) ≤ ‖Complex.analyticStandardKernel α z₀ ζ‖ := by
    rw [Complex.analyticStandardKernel_def, Complex.norm_cpow_of_ne_zero hne]
    have him : (-((2 + α : ℝ) : ℂ)).im = 0 := by simp
    have hre : (-((2 + α : ℝ) : ℂ)).re = -(2 + α) := by simp
    rw [him, hre, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hne) h1z
      (by linarith [(Fact.out : -1 < α)])
  have hone : 1 ≤ (2 : ℝ) ^ (2 + α) * ‖Complex.analyticStandardKernel α z₀ ζ‖ := by
    have h2 : (2 : ℝ) ^ (2 + α) * (2 : ℝ) ^ (-(2 + α)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    exact h2 ▸ mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg two_pos.le _)
  have hadd := norm_add_le (Complex.analyticStandardKernel α z₀ ζ)
    (star (Complex.analyticStandardKernel α z₀ ζ))
  have hst := norm_star (Complex.analyticStandardKernel α z₀ ζ)
  calc ‖Complex.harmonicStandardKernel α z₀ ζ‖
      = ‖Complex.analyticStandardKernel α z₀ ζ + star (Complex.analyticStandardKernel α z₀ ζ) -
          1‖ := by rw [Complex.harmonicStandardKernel_def]
    _ ≤ ‖Complex.analyticStandardKernel α z₀ ζ + star (Complex.analyticStandardKernel α z₀ ζ)‖ +
          ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖Complex.analyticStandardKernel α z₀ ζ‖ + 1 := by rw [norm_one]; linarith
    _ ≤ (2 + (2 : ℝ) ^ (2 + α)) * ‖Complex.analyticStandardKernel α z₀ ζ‖ := by linarith

/-- **Lemma 4.3 (`\label{D-K}`, `main.tex:1061–1076`)**: boundary-ball localization of the
harmonic test function `f_s(λ) = √(1 + α) R_{z₀}^α(λ) (1 - |z₀|^2)^{(2 + α)/2}`. -/
theorem exists_boundaryBall_test_harmonic (α γ : ℝ) [Fact (-1 < α)]
    (hγ : α < 0 → γ ∈ Set.Ioo 1 (-α⁻¹)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
      ∀ (G : Set ℂ), MeasurableSet G →
      let β : ℝ := if 0 ≤ α then 1 else 1 - 1 / γ
      let z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
      let f : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.harmonicStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
      (∫ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
          ‖f ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure < ε) ∧
        (∫ ζ in G ∩ Metric.ball (1 : ℂ) t,
          ‖f ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤
            C * (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) /
              Complex.diskAreaMeasure.real
                (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ β) := by
  set M_α : ℝ := (2 + (2 : ℝ) ^ (2 + α)) ^ 2
  have hM_pos : 0 < M_α := by dsimp [M_α]; positivity
  obtain ⟨s, hs, C, hC, hbd⟩ := exists_boundaryBall_test_analytic α γ hγ (div_pos hε hM_pos)
  refine ⟨s, hs, M_α * C, mul_pos hM_pos hC, fun t ht G hGm ↦ ?_⟩
  set z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := (boundaryTestPoint_mem hs ht).2.2
  set g : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
    ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
  set f : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.harmonicStandardKernel α z₀ ζ *
    ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
  have hpt : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ‖f ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ≤ M_α * (‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α) := fun ζ hζ ↦ by
    have hnn : 0 ≤ (1 - ‖ζ‖) ^ α :=
      Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _
    have hker := norm_harmonicStandardKernel_le_mul_analytic α hz₀_mem hζ
    have hfg : ‖f ζ‖ ^ 2 ≤ M_α * ‖g ζ‖ ^ 2 := by
      dsimp only [f, g, M_α]; simp only [norm_mul, mul_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hker 2
      rw [mul_pow] at hsq
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hfg hnn).trans_eq (by ring)
  rcases hbd t ht G hGm with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · have hm_f := (integrableOn_boundaryBall_test_harmonic α hz₀_mem).mono_set
      (sdiff_subset : Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t ⊆ _)
    have hm_g := ((integrableOn_boundaryBall_test_analytic α hz₀_mem).mono_set
      (sdiff_subset : Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t ⊆ _)).const_mul M_α
    have hle := setIntegral_mono_on hm_f hm_g
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) fun ζ hζ ↦ hpt ζ hζ.1
    rw [integral_const_mul] at hle
    exact hle.trans_lt ((mul_lt_mul_of_pos_left h1 hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne'))
  · set D_G : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ (G ∩ Metric.ball (1 : ℂ) t)
    have hDGm : MeasurableSet D_G :=
      isOpen_ball.measurableSet.inter (hGm.inter isOpen_ball.measurableSet)
    have hcongr (h_fn : ℂ → ℝ) : ∫ ζ in G ∩ Metric.ball (1 : ℂ) t, h_fn ζ ∂Complex.diskAreaMeasure =
        ∫ ζ in D_G, h_fn ζ ∂Complex.diskAreaMeasure := by
      dsimp only [D_G]; rw [diskAreaMeasure_restrict_ball_inter]
    rw [mul_assoc]
    have hg_cap :=
      ((integrableOn_boundaryBall_test_analytic α hz₀_mem).mono_set
        (inter_subset_left : D_G ⊆ Metric.ball (0 : ℂ) 1)).const_mul M_α
    have hle := setIntegral_mono_on
      ((integrableOn_boundaryBall_test_harmonic α hz₀_mem).mono_set
        (inter_subset_left : D_G ⊆ Metric.ball (0 : ℂ) 1))
      hg_cap hDGm fun ζ hζ ↦ hpt ζ hζ.1
    rw [integral_const_mul,
      ← hcongr (fun ζ ↦ ‖f ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α),
      ← hcongr (fun ζ ↦ ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)

/-! ### 2. Lemma 4.1 (`\label{reverse Carleson measure1}`): Luecking's Reverse Carleson Theorem -/

private lemma whitney_density_of_hasBoundaryBallDensity {δ : ℝ} (hδ : 0 < δ)
    {G : Set ℂ} (_hGm : MeasurableSet G) (hbd : HasBoundaryBallDensity δ G) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ δ₀ > 0, ∀ a ∈ Metric.ball (0 : ℂ) 1,
      δ₀ * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (G ∩ whitneyDisk a r) := by
  set δ₁ : ℝ := min δ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁_le : δ₁ ≤ 1 / 2 := min_le_right _ _
  have hbd₁ : ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → 0 < t →
      δ₁ * Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤
        Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) := fun u t hu ht ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg).trans
      ((hasBoundaryBallDensity_iff_real hδ.le G).mp hbd u t hu ht)
  set τ : ℝ := δ₁ ^ 2 / 8192
  set η : ℝ := 2 * τ ^ 2
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτ_lt : τ < 1 / 8192 := by dsimp [τ]; nlinarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt : η < 1 / 2 := by dsimp [η]; nlinarith
  set r : ℝ := Real.sqrt (1 - η)
  have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_pos_of_pos (by linarith), ?_⟩
    by_contra hge
    have h1 : (1 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ zero_le_one (not_lt.mp hge) 2
    dsimp [r] at h1
    rw [Real.sq_sqrt (by linarith), one_pow] at h1
    linarith
  refine ⟨r, hr_oo, δ₁ * τ ^ 2 / 8, by positivity, fun a ha ↦ ?_⟩
  set d : ℝ := 1 - ‖a‖
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hd_pos : 0 < d := sub_pos.mpr ha_lt
  have hd_le1 : d ≤ 1 := by dsimp [d]; linarith [norm_nonneg a]
  set u : ℂ := if a = 0 then 1 else ((‖a‖⁻¹ : ℝ) : ℂ) * a
  have hu : ‖u‖ = 1 := by
    dsimp [u]; split_ifs with ha0
    · exact norm_one
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  have hau : ((1 - d : ℝ) : ℂ) * u = a := by
    have h1d : 1 - d = ‖a‖ := by dsimp [d]; ring
    rw [h1d]; dsimp [u]; split_ifs with ha0
    · simp [ha0]
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0),
        Complex.ofReal_one, one_mul]
  set t : ℝ := τ * d
  have ht0 : 0 < t := mul_pos hτ_pos hd_pos
  have ht1 : t < 1 := by dsimp [t]; nlinarith
  set D_K : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t
  set R_rim : Set ℂ := {w ∈ D_K | 1 - ‖w‖ < η * d}
  have hDKm : MeasurableSet D_K := isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
  have hR_meas : MeasurableSet R_rim :=
    hDKm.inter (measurableSet_lt (continuous_const.sub continuous_norm).measurable measurable_const)
  have hsub_whit : D_K \ R_rim ⊆ whitneyDisk a r := fun w ⟨⟨hw_b, hw_u⟩, hw_nrim⟩ ↦ by
    have hw_ge : η * d ≤ 1 - ‖w‖ := not_lt.mp fun hlt ↦ hw_nrim ⟨⟨hw_b, hw_u⟩, hlt⟩
    rw [mem_whitneyDisk_iff]
    refine ⟨hw_b, mem_ball_iff_norm.mpr ?_⟩
    set z : ℂ := u - w
    have hzn : ‖z‖ < τ * d := by dsimp [z]; rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hw_u
    have hw_eq : w = u - z := by dsimp [z]; ring
    have hwa : w - a = (d : ℂ) * u - z := by
      calc w - a = (u - z) - ((1 - d : ℝ) : ℂ) * u := by rw [hw_eq, hau]
        _ = (d : ℂ) * u - z := by push_cast; ring
    have hre_conj : (u * (starRingEnd ℂ) z).re = (star u * z).re := by
      rw [← Complex.conj_re (u * _), map_mul, Complex.conj_conj, Complex.star_def]
    have hid_u : ‖u - z‖ ^ 2 = 1 - 2 * (star u * z).re + ‖z‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hre_conj,
        show Complex.normSq u = ‖u‖ ^ 2 from Complex.normSq_eq_norm_sq u, hu, one_pow]
      ring
    have hid_d : ‖(d : ℂ) * u - z‖ ^ 2 = d ^ 2 - 2 * d * (star u * z).re + ‖z‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, map_mul,
        Complex.normSq_ofReal, show Complex.normSq u = ‖u‖ ^ 2 from Complex.normSq_eq_norm_sq u,
        hu, one_pow, mul_assoc, Complex.re_ofReal_mul, hre_conj]
      ring
    have hw_sq_le : ‖u - z‖ ^ 2 ≤ (1 - η * d) ^ 2 := by
      rw [← hw_eq]
      exact pow_le_pow_left₀ (norm_nonneg w) (by linarith) 2
    have h2re : -2 * (star u * z).re ≤ -2 * η * d + η ^ 2 * d ^ 2 - ‖z‖ ^ 2 := by linarith
    have hd_re : -2 * d * (star u * z).re ≤
        d * (-2 * η * d + η ^ 2 * d ^ 2 - ‖z‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left h2re hd_pos.le
      linarith
    have hwa_sq : ‖w - a‖ ^ 2 ≤ d ^ 2 * (1 - 2 * η + η ^ 2 + τ ^ 2) := by
      rw [hwa, hid_d]
      have hz2 : ‖z‖ ^ 2 < τ ^ 2 * d ^ 2 :=
        (pow_lt_pow_left₀ hzn (norm_nonneg z) (by norm_num)).trans_eq (mul_pow τ d 2)
      have h1d_z : (1 - d) * ‖z‖ ^ 2 ≤ 1 * (τ ^ 2 * d ^ 2) :=
        mul_le_mul (by linarith [hd_pos]) hz2.le (sq_nonneg _) zero_le_one
      have hηd : η ^ 2 * d ^ 3 ≤ η ^ 2 * d ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg η)
      nlinarith
    have hcoef_lt : 1 - 2 * η + η ^ 2 + τ ^ 2 < r ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      dsimp [η]
      have h1 : 4 * τ ^ 2 < 1 := by nlinarith [hτ_pos, hτ_lt]
      have hτ4 : 4 * τ ^ 4 < τ ^ 2 := by nlinarith [sq_pos_of_pos hτ_pos]
      linarith
    have hlt_sq : ‖w - a‖ ^ 2 < (r * d) ^ 2 := by
      calc ‖w - a‖ ^ 2 ≤ d ^ 2 * (1 - 2 * η + η ^ 2 + τ ^ 2) := hwa_sq
        _ < d ^ 2 * r ^ 2 := mul_lt_mul_of_pos_left hcoef_lt (sq_pos_of_pos hd_pos)
        _ = (r * d) ^ 2 := by ring
    exact (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hr_oo.1.le hd_pos.le)).mp hlt_sq
  have hrim_le : Complex.diskAreaMeasure.real R_rim ≤ (δ₁ * τ ^ 2 / 8) * d ^ 2 := by
    have hstar_u : ‖star u‖ = 1 := by rw [norm_star, hu]
    have hmp := measurePreserving_mul_unit_diskArea hstar_u
    set D_1 : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t
    set R_1 : Set ℂ := {ζ ∈ D_1 | 1 - ‖ζ‖ < η * d}
    have hR1m : MeasurableSet R_1 :=
      (isOpen_ball.measurableSet.inter isOpen_ball.measurableSet).inter
        (measurableSet_lt (continuous_const.sub continuous_norm).measurable measurable_const)
    have hpre_eq : (fun w : ℂ ↦ star u * w) ⁻¹' R_1 = R_rim := by
      ext w
      have hsu : star u * u = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
      have hw1 : ‖star u * w - 1‖ = ‖w - u‖ := by
        calc ‖star u * w - 1‖ = ‖star u * (w - u)‖ := by rw [mul_sub, hsu]
          _ = ‖w - u‖ := by rw [norm_mul, hstar_u, one_mul]
      simp only [R_1, D_1, R_rim, D_K, mem_preimage, Set.mem_ofPred_eq, mem_inter_iff,
        mem_ball_iff_norm, sub_zero, norm_mul, hstar_u, one_mul, hw1]
    have harea_eq : Complex.diskAreaMeasure.real R_rim = Complex.diskAreaMeasure.real R_1 := by
      simp only [Measure.real_def, ← hpre_eq, hmp.measure_preimage hR1m.nullMeasurableSet]
    have hint_D1 : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖) ^ (-(1 / 2 : ℝ))) D_1
        Complex.diskAreaMeasure := by
      have : Fact (-1 < -(1 / 2 : ℝ)) := ⟨by norm_num⟩
      exact (integrable_one_sub_norm_rpow_diskAreaMeasure (-(1 / 2 : ℝ))).integrableOn
    have hpt_R1 : ∀ ζ ∈ R_1, (η * d) ^ (-(1 / 2 : ℝ)) ≤ (1 - ‖ζ‖) ^ (-(1 / 2 : ℝ)) :=
      fun ζ ⟨⟨hζb, _⟩, hζr⟩ ↦ Real.rpow_le_rpow_of_nonpos
        (sub_pos.mpr (mem_ball_zero_iff.mp hζb)) hζr.le (by norm_num)
    have hR1_sub : R_1 ⊆ D_1 := fun _ h ↦ h.1
    have hm1 := setIntegral_mono_on
      (integrableOn_const (hs := (measure_lt_top Complex.diskAreaMeasure _).ne))
      (hint_D1.mono_set hR1_sub) hR1m hpt_R1
    rw [setIntegral_const, smul_eq_mul] at hm1
    have hm2 : ∫ ζ in R_1, (1 - ‖ζ‖) ^ (-(1 / 2 : ℝ)) ∂Complex.diskAreaMeasure ≤
        8 * t ^ (3 / 2 : ℝ) := by
      have hle_D1 := setIntegral_mono_set hint_D1
        (ae_restrict_of_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦
          Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) (-(1 / 2 : ℝ))))
        (Eventually.of_forall hR1_sub)
      have hub := integral_one_sub_norm_rpow_inter_ball_one_le (p := -(1 / 2 : ℝ))
        (by norm_num) (by norm_num) ht0 ht1
      exact hle_D1.trans (hub.trans_eq (by norm_num))
    have hcomb := hm1.trans hm2
    have hηd_pos : 0 < η * d := mul_pos hη_pos hd_pos
    have hmul_pos : 0 < (η * d) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hηd_pos _
    have h1 : Complex.diskAreaMeasure.real R_1 ≤
        8 * t ^ (3 / 2 : ℝ) * (η * d) ^ (1 / 2 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hcomb hmul_pos.le
      rwa [mul_assoc, ← Real.rpow_add hηd_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hm
    have hid_alg : 8 * t ^ (3 / 2 : ℝ) * (η * d) ^ (1 / 2 : ℝ) =
        (δ₁ * τ ^ 2 / 8) * d ^ 2 := by
      have hsq_eq : (8 * t ^ (3 / 2 : ℝ) * (η * d) ^ (1 / 2 : ℝ)) ^ 2 =
          ((δ₁ * τ ^ 2 / 8) * d ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht0.le,
          ← Real.rpow_natCast ((η * d) ^ _) 2, ← Real.rpow_mul hηd_pos.le,
          show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
          show (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        dsimp [t, η, τ]; ring
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
    rw [harea_eq]; exact h1.trans_eq hid_alg
  have hGDK_eq : Complex.diskAreaMeasure.real (G ∩ D_K) =
      Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) := by
    dsimp only [D_K]
    rw [Set.inter_left_comm G (Metric.ball (0 : ℂ) 1), diskAreaMeasure_real_ball_inter]
  have hGDK_ge : (δ₁ * τ ^ 2 / 4) * d ^ 2 ≤ Complex.diskAreaMeasure.real (G ∩ D_K) := by
    rw [hGDK_eq]
    have hdk_lo := (diskAreaMeasure_real_inter_ball_unit_bounds hu ht0 ht1.le).1
    calc (δ₁ * τ ^ 2 / 4) * d ^ 2 = δ₁ * (t ^ 2 / 4) := by dsimp [t]; ring
      _ ≤ δ₁ * Complex.diskAreaMeasure.real D_K :=
          mul_le_mul_of_nonneg_left hdk_lo hδ₁_pos.le
      _ ≤ Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) := hbd₁ u t hu ht0
  have hsub_union : G ∩ D_K ⊆ (G ∩ whitneyDisk a r) ∪ R_rim := fun w ⟨hwG, hwDK⟩ ↦ by
    by_cases hrim : w ∈ R_rim
    · exact Or.inr hrim
    · exact Or.inl ⟨hwG, hsub_whit ⟨hwDK, hrim⟩⟩
  have hunion_le : Complex.diskAreaMeasure.real (G ∩ D_K) ≤
      Complex.diskAreaMeasure.real (G ∩ whitneyDisk a r) +
        Complex.diskAreaMeasure.real R_rim :=
    (ENNReal.toReal_mono (measure_lt_top _ _).ne (measure_mono hsub_union)).trans
      (measureReal_union_le _ _)
  have hwhit_area : Complex.diskAreaMeasure.real (whitneyDisk a r) ≤ d ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_whitneyDisk ha hr_oo.1.le hr_oo.2.le,
      ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg d) (by nlinarith [hr_oo.1, hr_oo.2])
  have hw_mul := mul_le_mul_of_nonneg_left hwhit_area (show (0 : ℝ) ≤ δ₁ * τ ^ 2 / 8 by positivity)
  linarith

private lemma standardRadialWeight_whitney_equiv (α : ℝ) [Fact (-1 < α)]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ a ∈ whitneyDisk z r,
      ENNReal.ofReal C₁ * Complex.standardRadialWeight α a ≤
        Complex.standardRadialWeight α z := by
  have hα1 : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  set M_up : ℝ := max ((2 * (1 + r)) ^ α) (((1 - r) / 2) ^ α)
  have hM_pos : 0 < M_up :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) α) (le_max_left _ _)
  refine ⟨M_up⁻¹, inv_pos.mpr hM_pos, fun z hz a ha ↦ ?_⟩
  have ha_b : a ∈ Metric.ball (0 : ℂ) 1 := whitneyDisk_subset_unitDisc z r ha
  have hz_n : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha_n : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_b
  have haz : ‖a - z‖ < r * (1 - ‖z‖) := mem_ball_iff_norm.mp ((mem_whitneyDisk_iff z a r).mp ha).2
  have htri1 : ‖a‖ ≤ ‖a - z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (a - z) z
  have htri2 : ‖z‖ ≤ ‖a‖ + ‖a - z‖ := by
    have h := norm_add_le (z - a) a; rw [sub_add_cancel, norm_sub_rev] at h; linarith
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hlo : (1 - r) / 2 * (1 - ‖z‖ ^ 2) ≤ 1 - ‖a‖ ^ 2 := by
    have h1 : (1 - r) * (1 - ‖z‖) ≤ 1 - ‖a‖ := by nlinarith
    have h2 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
    have h3 : 1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    nlinarith
  have hhi : 1 - ‖a‖ ^ 2 ≤ 2 * (1 + r) * (1 - ‖z‖ ^ 2) := by
    have h1 : 1 - ‖a‖ ≤ (1 + r) * (1 - ‖z‖) := by nlinarith
    have h2 : 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) := by nlinarith [norm_nonneg a]
    have h3 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith
  have hrpow_le : (1 - ‖a‖ ^ 2) ^ α ≤ M_up * (1 - ‖z‖ ^ 2) ^ α := by
    by_cases hα0 : 0 ≤ α
    · calc (1 - ‖a‖ ^ 2) ^ α ≤ (2 * (1 + r) * (1 - ‖z‖ ^ 2)) ^ α :=
            Real.rpow_le_rpow h1a_pos.le hhi hα0
        _ = (2 * (1 + r)) ^ α * (1 - ‖z‖ ^ 2) ^ α :=
            Real.mul_rpow (by positivity) h1z_pos.le
        _ ≤ M_up * (1 - ‖z‖ ^ 2) ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1z_pos.le _)
    · push Not at hα0
      calc (1 - ‖a‖ ^ 2) ^ α ≤ ((1 - r) / 2 * (1 - ‖z‖ ^ 2)) ^ α :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα0.le
        _ = ((1 - r) / 2) ^ α * (1 - ‖z‖ ^ 2) ^ α :=
            Real.mul_rpow (by positivity) h1z_pos.le
        _ ≤ M_up * (1 - ‖z‖ ^ 2) ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1z_pos.le _)
  rw [Complex.standardRadialWeight_apply α a, Complex.standardRadialWeight_apply α z,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc M_up⁻¹ * ((1 + α) * (1 - ‖a‖ ^ 2) ^ α)
      ≤ M_up⁻¹ * ((1 + α) * (M_up * (1 - ‖z‖ ^ 2) ^ α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hα1.le)
          (inv_nonneg.mpr hM_pos.le)
    _ = (1 + α) * (1 - ‖z‖ ^ 2) ^ α := by
        calc M_up⁻¹ * ((1 + α) * (M_up * (1 - ‖z‖ ^ 2) ^ α))
            = (M_up⁻¹ * M_up) * ((1 + α) * (1 - ‖z‖ ^ 2) ^ α) := by ring
          _ = (1 + α) * (1 - ‖z‖ ^ 2) ^ α := by rw [inv_mul_cancel₀ hM_pos.ne', one_mul]

/-- Extend boundary-ball density from small radii `t ∈ (0, 1)` (`0 < δ_sm ≤ 1 / 2`) to all
`t > 0`. -/
theorem hasBoundaryBallDensity_of_forall_Ioo {δ_sm : ℝ} (hδ_pos : 0 < δ_sm)
    (hδ_le : δ_sm ≤ 1 / 2) {G : Set ℂ}
    (hsmall : ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      δ_sm * Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤
        Complex.diskAreaMeasure.real (G ∩ Metric.ball u t)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, HasBoundaryBallDensity δ G := by
  set δ : ℝ := δ_sm / 16
  have hδ_oo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  refine ⟨δ, hδ_oo, (hasBoundaryBallDensity_iff_real hδ_oo.1.le G).mpr fun u t hu ht ↦ ?_⟩
  by_cases ht1 : t < 1
  · exact (mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) measureReal_nonneg).trans
      (hsmall u t hu ⟨ht, ht1⟩)
  · push Not at ht1
    have hhalf_lo := hsmall u (1 / 2) hu ⟨by norm_num, by norm_num⟩
    have hdk_half : (1 / 16 : ℝ) ≤
        Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u (1 / 2)) := by
      have h := (diskAreaMeasure_real_inter_ball_unit_bounds hu (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).1
      linarith
    have hdk_t : Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤ 1 := by
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        ((measure_mono (subset_univ _)).trans_eq (by rw [measure_univ, ENNReal.ofReal_one]))
    have hmono_G : Complex.diskAreaMeasure.real (G ∩ Metric.ball u (1 / 2)) ≤
        Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) :=
      ENNReal.toReal_mono (measure_lt_top _ _).ne
        (measure_mono (inter_subset_inter_right G (Metric.ball_subset_ball (by linarith))))
    dsimp [δ]; nlinarith [(measureReal_nonneg :
      0 ≤ Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t))]

private lemma hasBoundaryBallDensity_of_isAnalyticReverseCarlesonSet (α : ℝ) [Fact (-1 < α)]
    {G : Set ℂ} (hGm : MeasurableSet G)
    (hrc : IsAnalyticReverseCarlesonSet (Complex.standardRadialWeight α) G) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, HasBoundaryBallDensity δ G := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < 1 + α := by linarith
  obtain ⟨C_rc, hC_rc, h_rc⟩ := (isAnalyticReverseCarlesonSet_iff _ G).mp hrc
  set M_fac : ℝ := max 1 ((2 : ℝ) ^ α)
  have hM_pos : 0 < M_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set γ : ℝ := if α < 0 then (1 + -α⁻¹) / 2 else 2
  have hγ_cond : α < 0 → γ ∈ Set.Ioo 1 (-α⁻¹) := fun hα_neg ↦ by
    have hinv1 : 1 < -α⁻¹ := by
      have hm := mul_lt_mul_of_neg_left (by linarith : -1 < α) (inv_lt_zero.mpr hα_neg)
      rw [mul_neg_one, inv_mul_cancel₀ hα_neg.ne] at hm
      linarith
    dsimp [γ]; rw [show (if α < 0 then (1 + -α⁻¹) / 2 else 2) = (1 + -α⁻¹) / 2 by split_ifs; rfl]
    exact ⟨by linarith, by linarith⟩
  set β : ℝ := if 0 ≤ α then 1 else 1 - 1 / γ
  have hβ_pos : 0 < β := by
    dsimp [β]; split_ifs with hα0
    · exact zero_lt_one
    · push Not at hα0
      rw [one_div]; linarith [inv_lt_one_of_one_lt₀ (hγ_cond hα0).1]
  set ε : ℝ := (2 * C_rc * M_fac)⁻¹
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s, hs, C_dk, hC_dk, hdk⟩ := exists_boundaryBall_test_analytic α γ hγ_cond hε_pos
  set δ_sm : ℝ := min (1 / 2) ((2 * C_rc * M_fac * C_dk) ^ (-β⁻¹))
  have hδ_sm_pos : 0 < δ_sm :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine hasBoundaryBallDensity_of_forall_Ioo hδ_sm_pos (min_le_left _ _) fun u t hu ht ↦ ?_
  set z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := (boundaryTestPoint_mem hs ht).2.2
  have huz₀_mem : u * z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz₀_mem
  have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by
    have hn := mem_ball_zero_iff.mp hz₀_mem; nlinarith [norm_nonneg z₀]
  set sc : ℝ := (1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2)
  set g_u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) :=
    sc • Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
      (Complex.standardRadialWeight α) (u * z₀)
  have hgu_norm : ‖g_u‖ ^ 2 = 1 := by
    dsimp only [g_u, sc]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1z₀_pos.le _),
      mul_pow, Complex.norm_sq_analyticReproducingKernel_standardRadialWeight α huz₀_mem,
      norm_mul, hu, one_mul]
    rw [← Real.rpow_natCast ((1 - ‖z₀‖ ^ 2) ^ _) 2, ← Real.rpow_mul h1z₀_pos.le,
      show (2 + α) / 2 * (2 : ℕ) = 2 + α by push_cast; ring, ← Real.rpow_add h1z₀_pos,
      add_neg_cancel, Real.rpow_zero]
  have hrc_gu := h_rc g_u
  rw [hgu_norm] at hrc_gu
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  set G_u : Set ℂ := (fun ζ : ℂ ↦ u * ζ) ⁻¹' G
  have hGum : MeasurableSet G_u := (continuous_const_mul u).measurable hGm
  have hmp_rad := measurePreserving_mul_unit_standardRadial α hu
  have hpull : ∫ w in G, ‖g_u w‖ ^ 2
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) =
      ∫ ζ in G_u, ‖g_u (u * ζ)‖ ^ 2
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
    rw [← integral_indicator hGm, ← integral_indicator hGum,
      ← hmp_rad.integral_comp (Homeomorph.mulLeft₀ u hu0).measurableEmbedding
        (G.indicator fun w ↦ ‖g_u w‖ ^ 2)]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    change (G.indicator fun w ↦ ‖g_u w‖ ^ 2) (u * ζ) =
      (G_u.indicator fun ζ ↦ ‖g_u (u * ζ)‖ ^ 2) ζ
    by_cases hζ : u * ζ ∈ G
    · have hζ' : ζ ∈ G_u := hζ
      simp [indicator_of_mem hζ, indicator_of_mem hζ']
    · have hζ' : ζ ∉ G_u := hζ
      simp [indicator_of_notMem hζ, indicator_of_notMem hζ']
  set g_43 : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
    ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
  have hker_rot : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ‖g_u (u * ζ)‖ ^ 2 * ((1 + α) * (1 - ‖ζ‖ ^ 2) ^ α) ≤
        M_fac * (‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α) := fun ζ hζ ↦ by
    have huζ : u * ζ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hζ
    have hus : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
    have hker_eq : Complex.analyticStandardKernel α (u * z₀) (u * ζ) =
        Complex.analyticStandardKernel α z₀ ζ := by
      simp only [Complex.analyticStandardKernel_def]
      congr 2
      calc star (u * z₀) * (u * ζ) = (u * star u) * (star z₀ * ζ) := by rw [star_mul']; ring
        _ = star z₀ * ζ := by rw [hus, one_mul]
    have hgu_val : g_u (u * ζ) = (sc : ℂ) * Complex.analyticStandardKernel α z₀ ζ := by
      dsimp only [g_u]
      rw [Complex.DiskMeasureBergmanSpace.real_smul_apply,
        Complex.analyticReproducingKernel_standardRadialWeight_apply α huz₀_mem huζ, hker_eq]
    have hg43_sq : ‖g_43 ζ‖ ^ 2 = (1 + α) * ‖g_u (u * ζ)‖ ^ 2 := by
      dsimp [g_43]; rw [hgu_val, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt hα1.le]; dsimp [sc]; ring
    have hw_fac := (one_sub_norm_rpow_le_factor α hζ).2
    calc ‖g_u (u * ζ)‖ ^ 2 * ((1 + α) * (1 - ‖ζ‖ ^ 2) ^ α)
        = ‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖ ^ 2) ^ α := by rw [hg43_sq]; ring
      _ ≤ ‖g_43 ζ‖ ^ 2 * (M_fac * (1 - ‖ζ‖) ^ α) :=
          mul_le_mul_of_nonneg_left hw_fac (sq_nonneg _)
      _ = M_fac * (‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α) := by ring
  have hint_Gu : ∫ ζ in G_u, ‖g_u (u * ζ)‖ ^ 2
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) ≤
      M_fac * (∫ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
          ‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure +
        ∫ ζ in G_u ∩ Metric.ball (1 : ℂ) t,
          ‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure) := by
    have hint_rad : Integrable (fun ζ ↦ ‖g_u (u * ζ)‖ ^ 2)
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
      hmp_rad.integrable_comp_of_integrable (g := fun w ↦ ‖g_u w‖ ^ 2)
        ((memLp_two_iff_integrable_sq_norm
          (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
            g_u.continuousOn)).mp (by simpa [ENNReal.ofReal_ofNat] using g_u.memLp))
    have hL : ENNReal.ofReal (∫ ζ in G_u, ‖g_u (u * ζ)‖ ^ 2
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
        ∫⁻ ζ in G_u, ENNReal.ofReal (‖g_u (u * ζ)‖ ^ 2 * ((1 + α) * (1 - ‖ζ‖ ^ 2) ^ α))
          ∂Complex.diskAreaMeasure := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_rad.integrableOn
          (Eventually.of_forall fun _ ↦ sq_nonneg _),
        Complex.diskWeightMeasure_def, MeasureTheory.restrict_withDensity hGum,
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
          (Complex.IsAdmissibleDiskWeight.aemeasurable
            (w := Complex.standardRadialWeight α)).restrict
          (ae_restrict_of_ae (Complex.IsAdmissibleDiskWeight.ae_lt_top
            (w := Complex.standardRadialWeight α)))]
      refine setLIntegral_congr_fun_ae hGum
        (Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ _ ↦ ?_)
      simp only [Pi.mul_apply, Complex.standardRadialWeight_apply α ζ]
      have h1z : 0 ≤ 1 - ‖ζ‖ ^ 2 := by
        have := mem_ball_zero_iff.mp hζ; nlinarith [norm_nonneg ζ]
      rw [← ENNReal.ofReal_mul (mul_nonneg hα1.le (Real.rpow_nonneg h1z _))]
      congr 1; ring
    have hsub_Gu : Metric.ball (0 : ℂ) 1 ∩ G_u ⊆
        (Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t) ∪ (G_u ∩ Metric.ball (1 : ℂ) t) :=
      fun ζ ⟨hζb, hζG⟩ ↦ by
        by_cases h1 : ζ ∈ Metric.ball (1 : ℂ) t
        · exact Or.inr ⟨hζG, h1⟩
        · exact Or.inl ⟨hζb, h1⟩
    have h1_int := (integrableOn_boundaryBall_test_analytic α hz₀_mem).mono_set
      (sdiff_subset : Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t ⊆ _)
    have h2_int : IntegrableOn (fun ζ ↦ ‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)
        (G_u ∩ Metric.ball (1 : ℂ) t) Complex.diskAreaMeasure := by
      unfold IntegrableOn; rw [← diskAreaMeasure_restrict_ball_inter]
      exact (integrableOn_boundaryBall_test_analytic α hz₀_mem).mono_set inter_subset_left
    have hnn_g43 : ∀ᵐ ζ ∂Complex.diskAreaMeasure, 0 ≤ ‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α :=
      Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦
        mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _)
    have hle_enn : ENNReal.ofReal (∫ ζ in G_u, ‖g_u (u * ζ)‖ ^ 2
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ≤
        ENNReal.ofReal (M_fac * (∫ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
            ‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure +
          ∫ ζ in G_u ∩ Metric.ball (1 : ℂ) t,
            ‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure)) := by
      rw [hL]
      have hcap : ∫⁻ ζ in G_u,
            ENNReal.ofReal (‖g_u (u * ζ)‖ ^ 2 * ((1 + α) * (1 - ‖ζ‖ ^ 2) ^ α))
              ∂Complex.diskAreaMeasure =
          ∫⁻ ζ in Metric.ball (0 : ℂ) 1 ∩ G_u,
            ENNReal.ofReal (‖g_u (u * ζ)‖ ^ 2 * ((1 + α) * (1 - ‖ζ‖ ^ 2) ^ α))
              ∂Complex.diskAreaMeasure := by
        rw [diskAreaMeasure_restrict_ball_inter]
      rw [hcap]
      calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1 ∩ G_u,
              ENNReal.ofReal (‖g_u (u * ζ)‖ ^ 2 * ((1 + α) * (1 - ‖ζ‖ ^ 2) ^ α))
                ∂Complex.diskAreaMeasure
          ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1 ∩ G_u,
              ENNReal.ofReal M_fac * ENNReal.ofReal (‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)
                ∂Complex.diskAreaMeasure :=
            setLIntegral_mono' (isOpen_ball.measurableSet.inter hGum) fun ζ hζ ↦ by
              rw [← ENNReal.ofReal_mul hM_pos.le]
              exact ENNReal.ofReal_le_ofReal (hker_rot ζ hζ.1)
        _ ≤ ∫⁻ ζ in (Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t) ∪
              (G_u ∩ Metric.ball (1 : ℂ) t),
              ENNReal.ofReal M_fac * ENNReal.ofReal (‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)
                ∂Complex.diskAreaMeasure := lintegral_mono_set hsub_Gu
        _ ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
              ENNReal.ofReal M_fac * ENNReal.ofReal (‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)
                ∂Complex.diskAreaMeasure +
            ∫⁻ ζ in G_u ∩ Metric.ball (1 : ℂ) t,
              ENNReal.ofReal M_fac * ENNReal.ofReal (‖g_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)
                ∂Complex.diskAreaMeasure := lintegral_union_le _ _ _
        _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal h1_int (ae_restrict_of_ae hnn_g43),
              ← ofReal_integral_eq_lintegral_ofReal h2_int (ae_restrict_of_ae hnn_g43),
              ← mul_add, ← ENNReal.ofReal_add (integral_nonneg_of_ae (ae_restrict_of_ae hnn_g43))
                (integral_nonneg_of_ae (ae_restrict_of_ae hnn_g43)),
              ← ENNReal.ofReal_mul hM_pos.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_pos.le (add_nonneg
      (integral_nonneg_of_ae (ae_restrict_of_ae hnn_g43))
      (integral_nonneg_of_ae (ae_restrict_of_ae hnn_g43))))).mp hle_enn
  rcases hdk t ht G_u hGum with ⟨hdk1, hdk2⟩
  have h1_le : 1 ≤ C_rc * M_fac * ε + C_rc * M_fac * C_dk *
      (Complex.diskAreaMeasure.real (G_u ∩ Metric.ball (1 : ℂ) t) /
        Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ β := by
    have hm := hrc_gu.trans (mul_le_mul_of_nonneg_left (hpull ▸ hint_Gu) hC_rc.le)
    have hm2 := add_le_add hdk1.le hdk2
    linarith [mul_le_mul_of_nonneg_left hm2 (mul_pos hC_rc hM_pos).le]
  have hhalf : C_rc * M_fac * ε = 1 / 2 := by
    dsimp [ε]; field_simp [hC_rc.ne', hM_pos.ne']
  have hpow_ge : (2 * C_rc * M_fac * C_dk)⁻¹ ≤
      (Complex.diskAreaMeasure.real (G_u ∩ Metric.ball (1 : ℂ) t) /
        Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ β := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hmp_area := measurePreserving_mul_unit_diskArea hu
  have hpre_GK : (fun ζ : ℂ ↦ u * ζ) ⁻¹' (G ∩ Metric.ball u t) =
      G_u ∩ Metric.ball (1 : ℂ) t := by
    ext ζ; simp only [G_u, mem_preimage, mem_inter_iff, mem_ball_iff_norm]
    rw [show u * ζ - u = u * (ζ - 1) by ring, norm_mul, hu, one_mul]
  have hpre_DK : (fun ζ : ℂ ↦ u * ζ) ⁻¹' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) =
      Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t := by
    ext ζ; simp only [mem_preimage, mem_inter_iff, mem_ball_iff_norm, sub_zero]
    rw [norm_mul, hu, one_mul, show u * ζ - u = u * (ζ - 1) by ring, norm_mul, hu, one_mul]
  have harea_GK : Complex.diskAreaMeasure.real (G_u ∩ Metric.ball (1 : ℂ) t) =
      Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) := by
    simp only [Measure.real_def, ← hpre_GK,
      hmp_area.measure_preimage (hGm.inter isOpen_ball.measurableSet).nullMeasurableSet]
  have harea_DK : Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t) =
      Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) := by
    simp only [Measure.real_def, ← hpre_DK,
      hmp_area.measure_preimage (isOpen_ball.measurableSet.inter
        isOpen_ball.measurableSet).nullMeasurableSet]
  rw [harea_GK, harea_DK] at hpow_ge
  set ratio : ℝ := Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) /
    Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t)
  have hrat_nn : 0 ≤ ratio := div_nonneg measureReal_nonneg measureReal_nonneg
  have hrat_ge : (2 * C_rc * M_fac * C_dk) ^ (-β⁻¹) ≤ ratio := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow_ge (inv_pos.mpr hβ_pos).le
    rwa [← Real.rpow_mul hrat_nn, mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h1
  have hDK_pos : 0 < Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos ht.1) (by norm_num))
      (diskAreaMeasure_real_inter_ball_unit_bounds hu ht.1 ht.2.le).1
  exact (le_div_iff₀ hDK_pos).mp ((min_le_right _ _).trans hrat_ge)

/-- **Lemma 4.1 (`\label{reverse Carleson measure1}`, `main.tex:1037–1045`)**:
for any measurable subset `G` of `𝔻` (`α > -1`), `χ_G dA` is a reverse Carleson measure for
`L_h^2(ω_α)` if and only if there exists `δ ∈ (0, 1)` such that `|G ∩ K| ≥ δ |𝔻 ∩ K|` for every
Euclidean ball `K` centered on `∂𝔻`. -/
theorem isReverseCarlesonSet_standardRadialWeight_iff (α : ℝ) [Fact (-1 < α)]
    {G : Set ℂ} (hG_meas : MeasurableSet G) :
    (∃ δ ∈ Set.Ioo (0 : ℝ) 1, HasBoundaryBallDensity δ G) ↔
      IsReverseCarlesonSet (Complex.standardRadialWeight α) G := by
  refine ⟨fun ⟨δ, hδ, hbd⟩ ↦ ?_, fun hrc ↦ ?_⟩
  · obtain ⟨r, hr, δ₀, hδ₀, hw_den⟩ := whitney_density_of_hasBoundaryBallDensity hδ.1 hG_meas hbd
    obtain ⟨C₁, hC₁, hw_eq⟩ := standardRadialWeight_whitney_equiv α hr
    exact reverseCarleson_of_whitney_equiv hr hC₁ hδ₀ hw_eq hG_meas hw_den
  · refine hasBoundaryBallDensity_of_isAnalyticReverseCarlesonSet α hG_meas ?_
    obtain ⟨C, hC, hbd⟩ := (isReverseCarlesonSet_iff _ G).mp hrc
    refine (isAnalyticReverseCarlesonSet_iff _ G).mpr ⟨C, hC, fun f ↦ ?_⟩
    simpa only [Complex.DiskMeasureBergmanSpace.norm_toHarmonic,
      Complex.DiskMeasureBergmanSpace.toHarmonic_apply] using hbd f.toHarmonic

/-- Analytic counterpart of **Lemma 4.1** for `L_a^2(ω_α)` (used in Theorem 4.4 `(3) ↔ (4)`). -/
theorem isAnalyticReverseCarlesonSet_standardRadialWeight_iff (α : ℝ) [Fact (-1 < α)]
    {G : Set ℂ} (hG_meas : MeasurableSet G) :
    (∃ δ ∈ Set.Ioo (0 : ℝ) 1, HasBoundaryBallDensity δ G) ↔
      IsAnalyticReverseCarlesonSet (Complex.standardRadialWeight α) G := by
  refine ⟨fun h ↦ ?_, hasBoundaryBallDensity_of_isAnalyticReverseCarlesonSet α hG_meas⟩
  obtain ⟨C, hC, hbd⟩ := (isReverseCarlesonSet_iff _ G).mp
    ((isReverseCarlesonSet_standardRadialWeight_iff α hG_meas).mp h)
  refine (isAnalyticReverseCarlesonSet_iff _ G).mpr ⟨C, hC, fun f ↦ ?_⟩
  simpa only [Complex.DiskMeasureBergmanSpace.norm_toHarmonic,
    Complex.DiskMeasureBergmanSpace.toHarmonic_apply] using hbd f.toHarmonic


/-! ### 3. Explicit `whitneyAvgWeight` Specialization of Lemma 5.5 -/

/-- **Lemma 5.5 (`\label{the weight function w*}`, `main.tex:1228–1236`)**:
for any `ω ∈ 𝒜_2`, `r ∈ (0, 1)`, and measurable subset `G₀ ⊆ 𝔻` satisfying
`|G₀ ∩ S(a, r)| ≥ δ₀ |S(a, r)|` for all `a ∈ 𝔻` (`δ₀ > 0`), `χ_{G₀} ω^* dA` is a reverse Carleson
measure for `L_h^2(ω^*)` (`whitneyAvgWeight ω r`). -/
theorem isReverseCarlesonSet_whitneyAvgWeight_of_whitney_density
    (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {r δ₀ : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hδ₀ : 0 < δ₀) {G₀ : Set ℂ} (hG₀_meas : MeasurableSet G₀)
    (hG₀_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      δ₀ * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (G₀ ∩ whitneyDisk a r)) :
    let _ : Complex.IsAdmissibleDiskWeight (whitneyAvgWeight ω r) :=
      isAdmissibleDiskWeight_whitneyAvgWeight ω hr
    IsReverseCarlesonSet (whitneyAvgWeight ω r) G₀ := by
  have : Complex.IsAdmissibleDiskWeight (whitneyAvgWeight ω r) :=
    isAdmissibleDiskWeight_whitneyAvgWeight ω hr
  obtain ⟨C₁, _, hC₁, _, heq⟩ := whitneyAvgWeight_equiv_of_mem_whitneyDisk ω hr
  exact reverseCarleson_of_whitney_equiv hr hC₁ hδ₀ (fun z hz a ha ↦ (heq z hz a ha).1)
    hG₀_meas hG₀_dense

end Papers.arxiv_1603_06085
