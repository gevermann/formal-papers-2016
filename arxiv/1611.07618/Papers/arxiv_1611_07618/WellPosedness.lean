module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang-an Zou, Bo Wang, "On the study of
   stochastic fractional-order differential equation systems", arXiv:1611.07618 (v1),
   https://arxiv.org/abs/1611.07618. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_07618.PicardIteration
public import Papers.arxiv_1611_07618.ChaoticModels

/-!
# Section 3 (Part IV) & Section 4: Global Well-Posedness (Theorem 3.1) and Concrete Systems

Completes the well-posedness proof for Caputo stochastic fractional-order differential equation
systems of order $\alpha > 1/2$ in a real separable Hilbert space $H$ under non-Lipschitz Osgood
conditions `(A1)`–`(A2)` (`arXiv:1611.07618v1`, Section 3 Lemma 3.4 and Theorem 3.1) and
instantiates Theorem 3.1 on infinite-dimensional $\ell^2(\mathbb{Z})$ systems with non-Lipschitz
logarithmic-power moduli and on the radius-$R$ ball-clamped stochastic fractional-order
Newton–Leipnik and Lorenz systems (Section 4), all under standard Lean axioms:

1. **Initial value and Picard difference estimates**: `picardIter_zero_ae` and
   `picardIter_succ_diff_le`.
2. **Uniform $L^2(\Omega, H)$ Cauchy convergence (`picardIter_cauchySeq_L2`, Lemma 3.4)**:
   proves $\sup_{t \in [0, T]} \mathbb{E}\|y_m(t) - y_n(t)\|^2 \to 0$ as $n, m \to \infty$ via
   equicontinuity, monotone dominated convergence, and `volterra_osgood_comparison_zero`.
3. **Global existence and pathwise uniqueness (`exists_unique_stochastic_fractional_volterra`,
   Theorem 3.1)**: constructs the $L^2$-continuous strongly progressive Volterra solution via
   `limProcess` and proves $L^2$-slice / almost-sure uniqueness via Osgood comparison.
4. **Concrete applications**:
   - `exists_unique_nonlipschitz_ell2Z`: global well-posedness in infinite-dimensional `ell2Z`
     under concave logarithmic-power Osgood moduli `logPowModulus θ` (`0 < θ ≤ 1`, and
     `θ * singularHolderExpQ α ≤ 1` when `α < 1`).
   - `newtonLeipnik_ballClamped_wellPosed` & `lorenz_ballClamped_wellPosed`: global well-posedness
     on `EuclideanSpace ℝ (Fin 3)` for the radius-$R$ ball-clamped stochastic fractional-order
     Newton–Leipnik and Lorenz systems.

## Main declarations

- `Papers.arxiv_1611_07618.picardIter_zero_ae`
- `Papers.arxiv_1611_07618.picardIter_succ_diff_le`
- `Papers.arxiv_1611_07618.picardIter_cauchySeq_L2`
- `Papers.arxiv_1611_07618.exists_unique_stochastic_fractional_volterra`
- `Papers.arxiv_1611_07618.exists_unique_nonlipschitz_ell2Z`
- `Papers.arxiv_1611_07618.newtonLeipnik_ballClamped_wellPosed`
- `Papers.arxiv_1611_07618.lorenz_ballClamped_wellPosed`

## Source correspondence

- Section 3, Lemma 3.4 (`SFOCS.tex`, lines 294–314): `picardIter_succ_diff_le`,
  `picardIter_cauchySeq_L2`.
- Section 3, Theorem 3.1 (`SFOCS.tex`, lines 316–331):
  `exists_unique_stochastic_fractional_volterra`, `exists_unique_nonlipschitz_ell2Z`.
- Section 4, Sections 4.1–4.2 (`SFOCS.tex`, lines 366–520):
  `newtonLeipnik_ballClamped_wellPosed`, `lorenz_ballClamped_wellPosed`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

section PicardConvergence

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem isL2ProgressiveOn_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {x y : ℝ≥0 → Ω → H} (hx : IsL2ProgressiveOn ℱ P T x) (hy : IsL2ProgressiveOn ℱ P T y) :
    IsL2ProgressiveOn ℱ P T (fun t ω ↦ x t ω - y t ω) := by
  have hy_neg : IsL2ProgressiveOn ℱ P T (fun t ω ↦ -y t ω) := by
    refine ⟨fun t ht ↦ (hy.1 t ht).neg, fun t ht ↦ (hy.2.1 t ht).neg, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := hy.2.2 ε hε
    refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
    have h1 := h s hs t ht hst
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans_lt h1
    dsimp only; rw [neg_sub_neg, norm_sub_rev]
  simpa only [sub_eq_add_neg] using hx.add hy_neg

/-- Every Picard iterate equals $y_0$ almost surely at $t = 0$. -/
theorem picardIter_zero_ae
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (n : ℕ) :
    picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n 0 =ᵐ[P] y₀ := by
  cases n with
  | zero => exact EventuallyEq.rfl
  | succ n =>
    have hstep := picardStateSeq_succ_ae hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n
      (t := 0) zero_le
    obtain ⟨hw_int, hw_eq⟩ :=
      (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).noiseModEnergy 0 zero_le
    simp only [NNReal.coe_zero, Ioo_self, setIntegral_empty, mul_zero] at hw_eq
    have hw0 :
        (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).wiener 0 0 =ᵐ[P] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hw_int).mp hw_eq] with ω hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    filter_upwards [hstep, hw0] with ω h1 h2
    change (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1)).proc 0 ω = y₀ ω
    rw [h1, h2, driftVolterra_zero]
    simp

/-- One-step $L^2(\Omega, H)$ difference bound between Picard iterates $y_{n+1}(t)$ and
$y_{k+1}(t)$ in terms of the admissible Osgood modulus $(m, \rho)$. -/
theorem picardIter_succ_diff_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ)
    (n k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1) t ω -
      picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (k + 1) t ω‖ ^ 2 ∂P ≤
      (2 * volterraKernelConst α T) *
        (∫ s in Ioo (0 : ℝ) t, m s *
          ρ (∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
            picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P)) +
      (2 * (Real.Gamma α ^ 2)⁻¹) *
        (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s *
          ρ (∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
            picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P))) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let st := picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨hm_meas, ⟨M_m, hMm_nn, hm_bd⟩, hρ_cont, hρ_mono, _, hρ0, _, _, _⟩ := hadm
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hstep_n := picardStateSeq_succ_ae hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n ht
  have hstep_k := picardStateSeq_succ_ae hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k ht
  obtain ⟨_, _, hf_n_prog, hσ_n_prog, _, _, _⟩ :=
    caratheodory_comp_moment_props hcara hgrowth hL_bd (st n).prog
  obtain ⟨_, _, hf_k_prog, hσ_k_prog, _, _, _⟩ :=
    caratheodory_comp_moment_props hcara hgrowth hL_bd (st k).prog
  obtain ⟨hd_int, hd_le⟩ :=
    driftVolterra_sub_norm_sq_le hα hcara hgrowth hL_bd (st n).prog (st k).prog t ht
  obtain ⟨hn_int, hn_eq⟩ :=
    noiseVolterra_sub_norm_sq_le hW hcara (st n).prog (st k).prog
      (st n).isWiener (st k).isWiener t ht
  have hae_diff : (fun ω ↦ ‖(st (n + 1)).proc t ω - (st (k + 1)).proc t ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖(driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω) +
        ((st n).wiener t t ω - (st k).wiener t t ω)‖ ^ 2 := by
    filter_upwards [hstep_n, hstep_k] with ω hn hk
    rw [hn, hk]; congr 1; dsimp only [st]; abel_nf
  have h2_split : ∫ ω, ‖(st (n + 1)).proc t ω - (st (k + 1)).proc t ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ ^ 2 ∂P) +
      2 * (∫ ω, ‖(st n).wiener t t ω - (st k).wiener t t ω‖ ^ 2 ∂P) := by
    rw [integral_congr_ae hae_diff, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hd_int.const_mul 2) (hn_int.const_mul 2)]
    have hint_lhs : Integrable (fun ω ↦
        ‖(driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω) +
          ((st n).wiener t t ω - (st k).wiener t t ω)‖ ^ 2) P :=
      ((((st (n + 1)).prog.2.1 t ht).sub ((st (k + 1)).prog.2.1 t ht)).norm.integrable_sq).congr
        (by filter_upwards [hae_diff] with ω hω; exact hω)
    refine integral_mono hint_lhs ((hd_int.const_mul 2).add (hn_int.const_mul 2)) fun ω ↦ ?_
    dsimp only [Pi.add_apply]
    have htri := norm_add_le
      (driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω)
      ((st n).wiener t t ω - (st k).wiener t t ω)
    have h1 : ‖(driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω) +
        ((st n).wiener t t ω - (st k).wiener t t ω)‖ ^ 2 ≤
        (‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ +
          ‖(st n).wiener t t ω - (st k).wiener t t ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg
      (‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ -
        ‖(st n).wiener t t ω - (st k).wiener t t ω‖)]
  let d : ℝ → ℝ := fun s ↦
    ∫ ω, ‖(st n).proc s.toNNReal ω - (st k).proc s.toNNReal ω‖ ^ 2 ∂P
  have hd_cont : ContinuousOn d (Icc (0 : ℝ) T) :=
    (isL2ProgressiveOn_sub (st n).prog (st k).prog).continuousOn_integral_norm_sq
  have hd_nn (s : ℝ) : 0 ≤ d s := integral_nonneg fun _ ↦ sq_nonneg _
  have hρd_cont : ContinuousOn (fun s ↦ ρ (d s)) (Icc (0 : ℝ) T) :=
    hρ_cont.comp hd_cont fun s _ ↦ hd_nn s
  obtain ⟨B_ρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρd_cont
  have hρd_bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : 0 ≤ ρ (d s) ∧ ρ (d s) ≤ B_ρ := by
    have h0 : 0 ≤ ρ (d s) := by rw [← hρ0]; exact hρ_mono le_rfl (hd_nn s) (hd_nn s)
    have hb := hBρ s hs; rw [Real.norm_of_nonneg h0] at hb; exact ⟨h0, hb⟩
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have hmρ_int_cc : IntegrableOn (fun s ↦ m s * ρ (d s)) (Icc (0 : ℝ) T) :=
    ((integrableOn_const (C := M_m * B_ρ) (hs := measure_Icc_lt_top.ne)).mono'
      (hm_meas.mul (hρd_cont.aestronglyMeasurable measurableSet_Icc))
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hm_bd s hs).1 (hρd_bd s hs).1)]
        exact mul_le_mul (hm_bd s hs).2 (hρd_bd s hs).2 (hρd_bd s hs).1 hMm_nn))
  have hmρ_int : IntegrableOn (fun s ↦ m s * ρ (d s)) (Ioo (0 : ℝ) t) :=
    hmρ_int_cc.mono_set hsub
  have hpt_diff (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      (∫ ω, ‖f s ((st n).proc s.toNNReal ω) - f s ((st k).proc s.toNNReal ω)‖ ^ 2 ∂P) ≤
        m s * ρ (d s) ∧
      (∫ ω, ‖σ s ((st n).proc s.toNNReal ω) - σ s ((st k).proc s.toNNReal ω)‖ ^ 2 ∂P) ≤
        m s * ρ (d s) := by
    have hs' := hsub hs
    have hsn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs'.2
    have hd_s := (hdiff s hs' ((st n).proc s.toNNReal) ((st k).proc s.toNNReal)
      ((st n).prog.2.1 s.toNNReal hsn) ((st k).prog.2.1 s.toNNReal hsn)).2.2
    exact ⟨(le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_s,
      (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_s⟩
  have hf_diff_int : IntegrableOn
      (fun s ↦ ∫ ω, ‖f s ((st n).proc s.toNNReal ω) - f s ((st k).proc s.toNNReal ω)‖ ^ 2 ∂P)
      (Ioo (0 : ℝ) t) := by
    refine hmρ_int.mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact (hpt_diff s hs).1)
    have hsp : IsStronglyProgressiveOn ℱ T
        (fun r ω ↦ ‖f (r : ℝ) ((st n).proc r ω) - f (r : ℝ) ((st k).proc r ω)‖ ^ 2) :=
      fun r hr ↦ (((hf_n_prog r hr).sub (hf_k_prog r hr)).norm).pow 2
    have h1 : StronglyMeasurable
        (fun s : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator
          (fun r : ℝ ↦ ‖f (r.toNNReal : ℝ) ((st n).proc r.toNNReal ω) -
            f (r.toNNReal : ℝ) ((st k).proc r.toNNReal ω)‖ ^ 2) s ∂P) :=
      hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
    refine (h1.aestronglyMeasurable.mono_set hsub).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs' := hsub hs
    have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs'.1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Set.indicator_of_mem hs', hcoe]
  have hσ_diff_int : IntegrableOn
      (fun s ↦ ∫ ω, ‖σ s ((st n).proc s.toNNReal ω) - σ s ((st k).proc s.toNNReal ω)‖ ^ 2 ∂P)
      (Ioo (0 : ℝ) t) := by
    refine hmρ_int.mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact (hpt_diff s hs).2)
    have hsp : IsStronglyProgressiveOn ℱ T
        (fun r ω ↦ ‖σ (r : ℝ) ((st n).proc r ω) - σ (r : ℝ) ((st k).proc r ω)‖ ^ 2) :=
      fun r hr ↦ (((hσ_n_prog r hr).sub (hσ_k_prog r hr)).norm).pow 2
    have h1 : StronglyMeasurable
        (fun s : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator
          (fun r : ℝ ↦ ‖σ (r.toNNReal : ℝ) ((st n).proc r.toNNReal ω) -
            σ (r.toNNReal : ℝ) ((st k).proc r.toNNReal ω)‖ ^ 2) s ∂P) :=
      hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
    refine (h1.aestronglyMeasurable.mono_set hsub).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs' := hsub hs
    have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs'.1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Set.indicator_of_mem hs', hcoe]
  have h1_le : ∫ ω, ‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ ^ 2 ∂P ≤
      volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, m s * ρ (d s) :=
    hd_le.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hf_diff_int hmρ_int measurableSet_Ioo fun s hs ↦ (hpt_diff s hs).1)
      (volterraKernelConst_nonneg hα T.coe_nonneg))
  obtain ⟨hk_int, _, _⟩ :=
    integral_sub_rpow_two_mul_le (T := T) hα ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hk_σ_int : IntegrableOn
      (fun s ↦ ((t : ℝ) - s) ^ (2 * α - 2) *
        ∫ ω, ‖σ s ((st n).proc s.toNNReal ω) - σ s ((st k).proc s.toNNReal ω)‖ ^ 2 ∂P)
      (Ioo (0 : ℝ) t) :=
    ((hk_int.const_mul (M_m * B_ρ)).mono'
      (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
        hσ_diff_int.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (integral_nonneg fun _ ↦ sq_nonneg _))]
        have h1 := (hpt_diff s hs).2.trans (mul_le_mul (hm_bd s (hsub hs)).2 (hρd_bd s (hsub hs)).2
          (hρd_bd s (hsub hs)).1 hMm_nn)
        calc ((t : ℝ) - s) ^ (2 * α - 2) *
              ∫ ω, ‖σ s ((st n).proc s.toNNReal ω) - σ s ((st k).proc s.toNNReal ω)‖ ^ 2 ∂P
            ≤ ((t : ℝ) - s) ^ (2 * α - 2) * (M_m * B_ρ) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          _ = M_m * B_ρ * ((t : ℝ) - s) ^ (2 * α - 2) := by ring))
  have hk_mρ_int : IntegrableOn
      (fun s ↦ ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (d s))) (Ioo (0 : ℝ) t) :=
    ((hk_int.const_mul (M_m * B_ρ)).mono'
      (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
        hmρ_int.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (mul_nonneg (hm_bd s (hsub hs)).1 (hρd_bd s (hsub hs)).1))]
        calc ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (d s))
            ≤ ((t : ℝ) - s) ^ (2 * α - 2) * (M_m * B_ρ) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hm_bd s (hsub hs)).2 (hρd_bd s (hsub hs)).2
                  (hρd_bd s (hsub hs)).1 hMm_nn)
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          _ = M_m * B_ρ * ((t : ℝ) - s) ^ (2 * α - 2) := by ring))
  have h2_le : ∫ ω, ‖(st n).wiener t t ω - (st k).wiener t t ω‖ ^ 2 ∂P ≤
      (Real.Gamma α ^ 2)⁻¹ *
        ∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (d s)) := by
    rw [hn_eq]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hk_σ_int hk_mρ_int measurableSet_Ioo
      fun s hs ↦ mul_le_mul_of_nonneg_left (hpt_diff s hs).2
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) (by positivity)
  calc ∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1) t ω -
        picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (k + 1) t ω‖ ^ 2 ∂P
      ≤ 2 * (∫ ω, ‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ ^ 2 ∂P) +
          2 * (∫ ω, ‖(st n).wiener t t ω - (st k).wiener t t ω‖ ^ 2 ∂P) := h2_split
    _ ≤ 2 * (volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, m s * ρ (d s)) +
          2 * ((Real.Gamma α ^ 2)⁻¹ *
            ∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (d s))) := by
        gcongr
    _ = (2 * volterraKernelConst α T) *
          (∫ s in Ioo (0 : ℝ) t, m s *
            ρ (∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
              picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P)) +
        (2 * (Real.Gamma α ^ 2)⁻¹) *
          (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s *
            ρ (∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
              picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P))) := by
        dsimp only [st, d]; simp only [picardIter_def]; ring

/-- **Lemma 3.4 (`arXiv:1611.07618v1`, Section 3)**: the Picard successive approximations
$\{y_n\}_{n \ge 0}$ form a uniform $L^2(\Omega, H)$-Cauchy sequence on $[0, T]$, i.e.,
$$\lim_{n, m \to \infty} \sup_{t \in [0, T]} \mathbb{E}\|y_m(t) - y_n(t)\|^2 = 0.$$ -/
theorem picardIter_cauchySeq_L2
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m_idx ≥ N, ∀ n_idx ≥ N, ∀ t ≤ T,
      ∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd m_idx t ω -
        picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n_idx t ω‖ ^ 2 ∂P < ε := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let y := picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hy_prog := picardIter_isL2ProgressiveOn hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    picardIter_L2_bounded hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨K_eq, hK_pos, hK_eq⟩ :=
    picardIter_l2_equicontinuous hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hadm_unpacked := hadm
  obtain ⟨hm_meas, ⟨M_m, hMm_nn, hm_bd⟩, hρ_cont, hρ_mono, _, hρ0, _, _, _⟩ := hadm_unpacked
  let d : ℕ → ℕ → ℝ → ℝ := fun n k t ↦
    ∫ ω, ‖y n t.toNNReal ω - y k t.toNNReal ω‖ ^ 2 ∂P
  have hd_nn (n k : ℕ) (t : ℝ) : 0 ≤ d n k t := integral_nonneg fun _ ↦ sq_nonneg _
  have hd_le_4C (n k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : d n k t ≤ 4 * C := by
    have htn : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have htri := integral_norm_sub_sq_tri_le ((hy_prog n).2.1 t.toNNReal htn)
      (MemLp.zero (p := 2) (μ := P)) ((hy_prog k).2.1 t.toNNReal htn)
    simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg] at htri
    linarith [hC_bd n t.toNNReal htn, hC_bd k t.toNNReal htn]
  let D_ker : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
    ∫ s in Ioo (0 : ℝ) T, (volterraKernel α t₁ s - volterraKernel α t₂ s) ^ 2
  have hD_nn (t₁ t₂ : ℝ) : 0 ≤ D_ker t₁ t₂ :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hD_sym (t₁ t₂ : ℝ) : D_ker t₂ t₁ = D_ker t₁ t₂ :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  let ω_mod : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
    Real.sqrt (4 * K_eq * D_ker t₁ t₂) * (Real.sqrt (4 * K_eq * D_ker t₁ t₂) + 4 * Real.sqrt C)
  have hω_nn (t₁ t₂ : ℝ) : 0 ≤ ω_mod t₁ t₂ := by dsimp only [ω_mod]; positivity
  have hω_sym (t₁ t₂ : ℝ) : ω_mod t₂ t₁ = ω_mod t₁ t₂ := by
    dsimp only [ω_mod]; rw [hD_sym t₁ t₂]
  have hd_equi (n k : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
      |d (n + 1) (k + 1) t₁ - d (n + 1) (k + 1) t₂| ≤ ω_mod t₁ t₂ := by
    have ht₁_nn : t₁.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht₁.2
    have ht₂_nn : t₂.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht₂.2
    have hf : MemLp (fun ω ↦ y (n + 1) t₁.toNNReal ω - y (k + 1) t₁.toNNReal ω) 2 P :=
      ((hy_prog (n + 1)).2.1 t₁.toNNReal ht₁_nn).sub ((hy_prog (k + 1)).2.1 t₁.toNNReal ht₁_nn)
    have hg : MemLp (fun ω ↦ y (n + 1) t₂.toNNReal ω - y (k + 1) t₂.toNNReal ω) 2 P :=
      ((hy_prog (n + 1)).2.1 t₂.toNNReal ht₂_nn).sub ((hy_prog (k + 1)).2.1 t₂.toNNReal ht₂_nn)
    have hcs := integral_sq_sub_integral_sq_le hf hg
    have hfg_le : ∫ ω, ‖(y (n + 1) t₁.toNNReal ω - y (k + 1) t₁.toNNReal ω) -
        (y (n + 1) t₂.toNNReal ω - y (k + 1) t₂.toNNReal ω)‖ ^ 2 ∂P ≤
        4 * K_eq * D_ker t₁ t₂ := by
      have heq_fn : (fun ω ↦ ‖(y (n + 1) t₁.toNNReal ω - y (k + 1) t₁.toNNReal ω) -
          (y (n + 1) t₂.toNNReal ω - y (k + 1) t₂.toNNReal ω)‖ ^ 2) =
          fun ω ↦ ‖(y (n + 1) t₁.toNNReal ω - y (n + 1) t₂.toNNReal ω) -
            (y (k + 1) t₁.toNNReal ω - y (k + 1) t₂.toNNReal ω)‖ ^ 2 := by
        ext ω; congr 1; abel_nf
      rw [heq_fn]
      have htri := integral_norm_sub_sq_tri_le
        (((hy_prog (n + 1)).2.1 t₁.toNNReal ht₁_nn).sub ((hy_prog (n + 1)).2.1 t₂.toNNReal ht₂_nn))
        (MemLp.zero (p := 2) (μ := P))
        (((hy_prog (k + 1)).2.1 t₁.toNNReal ht₁_nn).sub ((hy_prog (k + 1)).2.1 t₂.toNNReal ht₂_nn))
      simp only [Pi.zero_apply, Pi.sub_apply, sub_zero, zero_sub, norm_neg] at htri
      have hn1 := hK_eq n t₁.toNNReal ht₁_nn t₂.toNNReal ht₂_nn
      have hk1 := hK_eq k t₁.toNNReal ht₁_nn t₂.toNNReal ht₂_nn
      rw [Real.coe_toNNReal t₁ ht₁.1, Real.coe_toNNReal t₂ ht₂.1] at hn1 hk1
      dsimp only [y, D_ker] at hn1 hk1 ⊢
      simp only [mul_assoc] at hn1 hk1 ⊢
      linarith
    have hsq1 : Real.sqrt (∫ ω, ‖(y (n + 1) t₁.toNNReal ω - y (k + 1) t₁.toNNReal ω) -
        (y (n + 1) t₂.toNNReal ω - y (k + 1) t₂.toNNReal ω)‖ ^ 2 ∂P) ≤
        Real.sqrt (4 * K_eq * D_ker t₁ t₂) := Real.sqrt_le_sqrt hfg_le
    have hsq2 : 2 * Real.sqrt (d (n + 1) (k + 1) t₂) ≤ 4 * Real.sqrt C := by
      have h4 : Real.sqrt (4 * C) = 2 * Real.sqrt C := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      linarith [Real.sqrt_le_sqrt (hd_le_4C (n + 1) (k + 1) ht₂)]
    exact hcs.trans (mul_le_mul hsq1 (by linarith)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _))
  have hω_unif : ∀ η > 0, ∃ δ > 0, ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |t₁ - t₂| < δ → ω_mod t₁ t₂ < η := by
    intro η hη
    let r : ℝ := min 1 (η / (2 * (4 * Real.sqrt C + 1)))
    have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hη (by positivity))
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hr_le2 : r ≤ η / (2 * (4 * Real.sqrt C + 1)) := min_le_right _ _
    obtain ⟨δ, hδ, hker_δ⟩ := tendsto_kernel_diff_sq_integral hα T.coe_nonneg
      (r ^ 2 / (4 * K_eq)) (by positivity)
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hD_lt : 4 * K_eq * D_ker t₁ t₂ < r ^ 2 := by
      have h := hker_δ t₁ ht₁ t₂ ht₂ hdist
      calc 4 * K_eq * D_ker t₁ t₂ < 4 * K_eq * (r ^ 2 / (4 * K_eq)) :=
            mul_lt_mul_of_pos_left h (by positivity)
        _ = r ^ 2 := by field_simp [hK_pos.ne']
    have hsqrt_le : Real.sqrt (4 * K_eq * D_ker t₁ t₂) ≤ r :=
      (Real.sqrt_le_sqrt hD_lt.le).trans_eq (Real.sqrt_sq hr_pos.le)
    calc ω_mod t₁ t₂ ≤ r * (r + 4 * Real.sqrt C) :=
          mul_le_mul hsqrt_le (add_le_add_left hsqrt_le _) (by positivity) hr_pos.le
      _ ≤ r * (4 * Real.sqrt C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
      _ ≤ (η / (2 * (4 * Real.sqrt C + 1))) * (4 * Real.sqrt C + 1) :=
          mul_le_mul_of_nonneg_right hr_le2 (by positivity)
      _ = η / 2 := by field_simp [show (4 * Real.sqrt C + 1 : ℝ) ≠ 0 by positivity]
      _ < η := half_lt_self hη
  let ρ_seq : ℕ → ℝ → ℝ := fun n t ↦ ⨆ p : ℕ × ℕ, d (n + p.1) (n + p.2) t
  have hρ_bdd (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      BddAbove (range fun p : ℕ × ℕ ↦ d (n + p.1) (n + p.2) t) :=
    ⟨4 * C, mem_upperBounds.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ hd_le_4C _ _ ht⟩
  have hρ_nn (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ ρ_seq n t :=
    (hd_nn (n + 0) (n + 0) t).trans (le_ciSup (hρ_bdd n ht) (0, 0))
  have hρ_le_4C (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ρ_seq n t ≤ 4 * C :=
    ciSup_le fun p ↦ hd_le_4C _ _ ht
  have hρ_anti {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Antitone (fun n ↦ ρ_seq n t) :=
    antitone_nat_of_succ_le fun n ↦ ciSup_le fun p ↦ by
      have heq : d (n + 1 + p.1) (n + 1 + p.2) t = d (n + (p.1 + 1)) (n + (p.2 + 1)) t := by
        ring_nf
      rw [heq]; exact le_ciSup (hρ_bdd n ht) (p.1 + 1, p.2 + 1)
  let z : ℝ → ℝ := fun t ↦ ⨅ n : ℕ, ρ_seq n t
  have hz_tendsto {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      Tendsto (fun n ↦ ρ_seq n t) atTop (𝓝 (z t)) :=
    tendsto_atTop_ciInf (hρ_anti ht)
      ⟨0, mem_lowerBounds.mpr fun _ ⟨n, hn⟩ ↦ hn ▸ hρ_nn n ht⟩
  have hz_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ z t :=
    ge_of_tendsto' (hz_tendsto ht) fun n ↦ hρ_nn n ht
  have hz_le_4C {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : z t ≤ 4 * C :=
    le_of_tendsto' (hz_tendsto ht) fun n ↦ hρ_le_4C n ht
  have hρ_succ_equi (n : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
      |ρ_seq (n + 1) t₁ - ρ_seq (n + 1) t₂| ≤ ω_mod t₁ t₂ := by
    have h12 : ρ_seq (n + 1) t₁ ≤ ρ_seq (n + 1) t₂ + ω_mod t₁ t₂ :=
      ciSup_le fun p ↦ by
        have h1 : d (n + 1 + p.1) (n + 1 + p.2) t₁ ≤
            d (n + 1 + p.1) (n + 1 + p.2) t₂ + ω_mod t₁ t₂ := by
          have heq1 : n + 1 + p.1 = (n + p.1) + 1 := by ring
          have heq2 : n + 1 + p.2 = (n + p.2) + 1 := by ring
          rw [heq1, heq2]
          linarith [(abs_le.mp (hd_equi (n + p.1) (n + p.2) ht₁ ht₂)).2]
        exact h1.trans (add_le_add_left (le_ciSup (hρ_bdd (n + 1) ht₂) p) _)
    have h21 : ρ_seq (n + 1) t₂ ≤ ρ_seq (n + 1) t₁ + ω_mod t₁ t₂ := by
      rw [← hω_sym]
      exact ciSup_le fun p ↦ by
        have h1 : d (n + 1 + p.1) (n + 1 + p.2) t₂ ≤
            d (n + 1 + p.1) (n + 1 + p.2) t₁ + ω_mod t₂ t₁ := by
          have heq1 : n + 1 + p.1 = (n + p.1) + 1 := by ring
          have heq2 : n + 1 + p.2 = (n + p.2) + 1 := by ring
          rw [heq1, heq2]
          linarith [(abs_le.mp (hd_equi (n + p.1) (n + p.2) ht₂ ht₁)).2]
        exact h1.trans (add_le_add_left (le_ciSup (hρ_bdd (n + 1) ht₁) p) _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz_cont : ContinuousOn z (Icc (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ η hη
    obtain ⟨δ, hδ, hω_δ⟩ := hω_unif η hη
    refine ⟨δ, hδ, fun t₂ ht₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have ht_diff : Tendsto (fun n ↦ |ρ_seq (n + 1) t₁ - ρ_seq (n + 1) t₂|) atTop
        (𝓝 |z t₁ - z t₂|) :=
      (((hz_tendsto ht₁).comp (tendsto_add_atTop_nat 1)).sub
        ((hz_tendsto ht₂).comp (tendsto_add_atTop_nat 1))).abs
    have hle : |z t₂ - z t₁| ≤ ω_mod t₁ t₂ := by
      rw [abs_sub_comm]
      exact le_of_tendsto' ht_diff fun n ↦ hρ_succ_equi n ht₁ ht₂
    rw [abs_sub_comm] at hdist
    exact hle.trans_lt (hω_δ t₁ ht₁ t₂ ht₂ hdist)
  let ρ_ext : ℝ → ℝ := fun u ↦ ρ (max u 0)
  have hρ_ext_cont : Continuous ρ_ext :=
    hρ_cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hρ_ext_eq {u : ℝ} (hu : 0 ≤ u) : ρ_ext u = ρ u := by
    dsimp only [ρ_ext]; rw [max_eq_left hu]
  have hρ_seq_asm (n : ℕ) : AEStronglyMeasurable (ρ_seq n) (volume.restrict (Icc (0 : ℝ) T)) :=
    (AEMeasurable.iSup fun p : ℕ × ℕ ↦
      ((isL2ProgressiveOn_sub (hy_prog (n + p.1))
        (hy_prog (n + p.2))).continuousOn_integral_norm_sq.aestronglyMeasurable
        measurableSet_Icc).aemeasurable).aestronglyMeasurable
  let C₁ : ℝ := 2 * volterraKernelConst α T
  let C₂ : ℝ := 2 * (Real.Gamma α ^ 2)⁻¹
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (by norm_num) (volterraKernelConst_nonneg hα T.coe_nonneg)
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hz_volterra : ∀ t ∈ Icc (0 : ℝ) T,
      z t ≤ (C₁ * ∫ s in Ioo 0 t, m s * ρ (z s)) +
        (C₂ * ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s))) := by
    intro t ht
    have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have htn : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have htn_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    obtain ⟨hk_int, _, _⟩ := integral_sub_rpow_two_mul_le (T := T) hα ht
    have h4C_nn : 0 ≤ 4 * C := by positivity
    have hρ4C_nn : 0 ≤ ρ (4 * C) := by
      rw [← hρ0]; exact hρ_mono le_rfl h4C_nn h4C_nn
    have hmρ_n_int (n : ℕ) : IntegrableOn (fun s ↦ m s * ρ (ρ_seq n s)) (Ioo 0 t) := by
      have hρ_n_asm : AEStronglyMeasurable (fun s ↦ ρ (ρ_seq n s))
          (volume.restrict (Icc (0 : ℝ) T)) :=
        (hρ_ext_cont.comp_aestronglyMeasurable (hρ_seq_asm n)).congr
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hρ_ext_eq (hρ_nn n hs))
      refine ((integrableOn_const (C := M_m * ρ (4 * C)) (hs := measure_Ioo_lt_top.ne)).mono'
        ((hm_meas.mono_set hsub).mul (hρ_n_asm.mono_set hsub))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
      have hs' := hsub hs
      have h0 : 0 ≤ ρ (ρ_seq n s) := by
        rw [← hρ0]; exact hρ_mono le_rfl (hρ_nn n hs') (hρ_nn n hs')
      rw [Real.norm_of_nonneg (mul_nonneg (hm_bd s hs').1 h0)]
      exact mul_le_mul (hm_bd s hs').2
        (hρ_mono (hρ_nn n hs') h4C_nn (hρ_le_4C n hs')) h0 hMm_nn
    have hmρ_z_int : IntegrableOn (fun s ↦ m s * ρ (z s)) (Ioo 0 t) := by
      have hρz_cont : ContinuousOn (fun s ↦ ρ (z s)) (Icc (0 : ℝ) T) :=
        hρ_cont.comp hz_cont fun s hs ↦ hz_nn hs
      refine ((integrableOn_const (C := M_m * ρ (4 * C)) (hs := measure_Ioo_lt_top.ne)).mono'
        ((hm_meas.mono_set hsub).mul
          ((hρz_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
      have hs' := hsub hs
      have h0 : 0 ≤ ρ (z s) := by
        rw [← hρ0]; exact hρ_mono le_rfl (hz_nn hs') (hz_nn hs')
      rw [Real.norm_of_nonneg (mul_nonneg (hm_bd s hs').1 h0)]
      exact mul_le_mul (hm_bd s hs').2
        (hρ_mono (hz_nn hs') h4C_nn (hz_le_4C hs')) h0 hMm_nn
    have hρ_seq_step (n : ℕ) :
        ρ_seq (n + 1) t ≤ (C₁ * ∫ s in Ioo 0 t, m s * ρ (ρ_seq n s)) +
          (C₂ * ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s))) := by
      refine ciSup_le fun p ↦ ?_
      have heq1 : n + 1 + p.1 = (n + p.1) + 1 := by ring
      have heq2 : n + 1 + p.2 = (n + p.2) + 1 := by ring
      dsimp only [d]
      rw [heq1, heq2]
      have hstep := picardIter_succ_diff_le hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
        hdiff hadm (n + p.1) (n + p.2) htn
      rw [htn_coe] at hstep
      have hmono_pt (s : ℝ) (hs : s ∈ Ioo 0 t) :
          m s * ρ (d (n + p.1) (n + p.2) s) ≤ m s * ρ (ρ_seq n s) :=
        mul_le_mul_of_nonneg_left
          (hρ_mono (hd_nn _ _ s) (hρ_nn n (hsub hs)) (le_ciSup (hρ_bdd n (hsub hs)) p))
          (hm_bd s (hsub hs)).1
      have h1_p : (∫ s in Ioo 0 t, m s * ρ (d (n + p.1) (n + p.2) s)) ≤
          ∫ s in Ioo 0 t, m s * ρ (ρ_seq n s) :=
        setIntegral_mono_on
          ((hmρ_n_int n).mono'
            ((hm_meas.mono_set hsub).mul
              (((hρ_cont.comp (isL2ProgressiveOn_sub (hy_prog (n + p.1))
                (hy_prog (n + p.2))).continuousOn_integral_norm_sq
                fun s _ ↦ hd_nn _ _ s).mono hsub).aestronglyMeasurable measurableSet_Ioo))
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
              have h0 : 0 ≤ ρ (d (n + p.1) (n + p.2) s) := by
                rw [← hρ0]; exact hρ_mono le_rfl (hd_nn _ _ s) (hd_nn _ _ s)
              rw [Real.norm_of_nonneg (mul_nonneg (hm_bd s (hsub hs)).1 h0)]
              exact hmono_pt s hs))
          (hmρ_n_int n) measurableSet_Ioo hmono_pt
      have hk_dom_n : IntegrableOn
          (fun s ↦ (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s))) (Ioo 0 t) :=
        ((hk_int.const_mul (M_m * ρ (4 * C))).mono'
          (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
            (hmρ_n_int n).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
            have hs' := hsub hs
            have h0 : 0 ≤ ρ (ρ_seq n s) := by
              rw [← hρ0]; exact hρ_mono le_rfl (hρ_nn n hs') (hρ_nn n hs')
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
              (mul_nonneg (hm_bd s hs').1 h0))]
            calc (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s))
                ≤ (t - s) ^ (2 * α - 2) * (M_m * ρ (4 * C)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (hm_bd s hs').2
                      (hρ_mono (hρ_nn n hs') h4C_nn (hρ_le_4C n hs')) h0 hMm_nn)
                    (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
              _ = M_m * ρ (4 * C) * (t - s) ^ (2 * α - 2) := by ring))
      have hk_dom_p : IntegrableOn
          (fun s ↦ (t - s) ^ (2 * α - 2) * (m s * ρ (d (n + p.1) (n + p.2) s))) (Ioo 0 t) :=
        (hk_dom_n.mono'
          (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
            ((hm_meas.mono_set hsub).mul
              (((hρ_cont.comp (isL2ProgressiveOn_sub (hy_prog (n + p.1))
                (hy_prog (n + p.2))).continuousOn_integral_norm_sq
                fun s _ ↦ hd_nn _ _ s).mono hsub).aestronglyMeasurable measurableSet_Ioo)))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
            have h0 : 0 ≤ ρ (d (n + p.1) (n + p.2) s) := by
              rw [← hρ0]; exact hρ_mono le_rfl (hd_nn _ _ s) (hd_nn _ _ s)
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
              (mul_nonneg (hm_bd s (hsub hs)).1 h0))]
            exact mul_le_mul_of_nonneg_left (hmono_pt s hs)
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)))
      have h2_p : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (d (n + p.1) (n + p.2) s))) ≤
          ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s)) :=
        setIntegral_mono_on hk_dom_p hk_dom_n measurableSet_Ioo fun s hs ↦
          mul_le_mul_of_nonneg_left (hmono_pt s hs) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      calc ∫ ω, ‖y (n + p.1 + 1) t.toNNReal ω - y (n + p.2 + 1) t.toNNReal ω‖ ^ 2 ∂P
          ≤ (2 * volterraKernelConst α T) *
              (∫ s in Ioo 0 t, m s * ρ (d (n + p.1) (n + p.2) s)) +
            (2 * (Real.Gamma α ^ 2)⁻¹) *
              (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (d (n + p.1) (n + p.2) s))) := by
            dsimp only [y, d]; exact hstep
        _ ≤ (2 * volterraKernelConst α T) * (∫ s in Ioo 0 t, m s * ρ (ρ_seq n s)) +
            (2 * (Real.Gamma α ^ 2)⁻¹) *
              (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s))) := by
            have h1_c : 0 ≤ 2 * volterraKernelConst α T := hC₁_nn
            have h2_c : 0 ≤ 2 * (Real.Gamma α ^ 2)⁻¹ := hC₂_nn
            gcongr
    have hlim1 : Tendsto (fun n ↦ ∫ s in Ioo 0 t, m s * ρ (ρ_seq n s)) atTop
        (𝓝 (∫ s in Ioo 0 t, m s * ρ (z s))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_m * ρ (4 * C))
        (fun n ↦ (hmρ_n_int n).aestronglyMeasurable)
        (integrableOn_const (C := M_m * ρ (4 * C)) (hs := measure_Ioo_lt_top.ne))
        (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      · have hs' := hsub hs
        have h0 : 0 ≤ ρ (ρ_seq n s) := by
          rw [← hρ0]; exact hρ_mono le_rfl (hρ_nn n hs') (hρ_nn n hs')
        rw [Real.norm_of_nonneg (mul_nonneg (hm_bd s hs').1 h0)]
        exact mul_le_mul (hm_bd s hs').2
          (hρ_mono (hρ_nn n hs') h4C_nn (hρ_le_4C n hs')) h0 hMm_nn
      · have hs' := hsub hs
        have hlim_ρ : Tendsto (fun n ↦ ρ (ρ_seq n s)) atTop (𝓝 (ρ (z s))) := by
          have h1 : Tendsto (fun n ↦ ρ_ext (ρ_seq n s)) atTop (𝓝 (ρ_ext (z s))) :=
            (hρ_ext_cont.tendsto (z s)).comp (hz_tendsto hs')
          have h2 : (fun n ↦ ρ_ext (ρ_seq n s)) = fun n ↦ ρ (ρ_seq n s) :=
            funext fun n ↦ hρ_ext_eq (hρ_nn n hs')
          rwa [h2, hρ_ext_eq (hz_nn hs')] at h1
        exact hlim_ρ.const_mul (m s)
    have hlim2 : Tendsto
        (fun n ↦ ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s))) atTop
        (𝓝 (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ (t - s) ^ (2 * α - 2) * (M_m * ρ (4 * C)))
        (fun n ↦ ((measurable_const.sub measurable_id).pow_const
          (2 * α - 2)).aestronglyMeasurable.mul (hmρ_n_int n).aestronglyMeasurable)
        (hk_int.mul_const (M_m * ρ (4 * C)))
        (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      · have hs' := hsub hs
        have h0 : 0 ≤ ρ (ρ_seq n s) := by
          rw [← hρ0]; exact hρ_mono le_rfl (hρ_nn n hs') (hρ_nn n hs')
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (mul_nonneg (hm_bd s hs').1 h0))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hm_bd s hs').2
            (hρ_mono (hρ_nn n hs') h4C_nn (hρ_le_4C n hs')) h0 hMm_nn)
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      · have hs' := hsub hs
        have hlim_ρ : Tendsto (fun n ↦ ρ (ρ_seq n s)) atTop (𝓝 (ρ (z s))) := by
          have h1 : Tendsto (fun n ↦ ρ_ext (ρ_seq n s)) atTop (𝓝 (ρ_ext (z s))) :=
            (hρ_ext_cont.tendsto (z s)).comp (hz_tendsto hs')
          have h2 : (fun n ↦ ρ_ext (ρ_seq n s)) = fun n ↦ ρ (ρ_seq n s) :=
            funext fun n ↦ hρ_ext_eq (hρ_nn n hs')
          rwa [h2, hρ_ext_eq (hz_nn hs')] at h1
        exact (hlim_ρ.const_mul (m s)).const_mul ((t - s) ^ (2 * α - 2))
    exact le_of_tendsto_of_tendsto ((hz_tendsto ht).comp (tendsto_add_atTop_nat 1))
      ((hlim1.const_mul C₁).add (hlim2.const_mul C₂))
      (Eventually.of_forall hρ_seq_step)
  have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by
    rwa [Real.toNNReal_coe]
  have hz_zero : ∀ t ∈ Icc (0 : ℝ) T, z t = 0 :=
    volterra_osgood_comparison_zero hα T.coe_nonneg hC₁_nn hC₂_nn hadm' hz_cont
      (fun _ ht ↦ hz_nn ht) hz_volterra
  intro ε hε
  obtain ⟨δ, hδ, hω_δ⟩ := hω_unif (ε / 2) (half_pos hε)
  obtain ⟨S, hS_sub, hS_cov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun x : ℝ ↦ Metric.ball x δ) (fun x _ ↦ Metric.ball_mem_nhds x hδ)
  classical
  let N_pt : ℝ → ℕ := fun x ↦
    if hx : x ∈ Icc (0 : ℝ) T then
      Nat.find (eventually_atTop.mp
        (((hz_tendsto hx).comp (tendsto_add_atTop_nat 1)).eventually
          (Iio_mem_nhds (by rw [hz_zero x hx]; exact half_pos hε))))
    else 0
  let N₀ : ℕ := S.sup N_pt
  refine ⟨N₀ + 1, fun m_idx hm n_idx hn t ht ↦ ?_⟩
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  obtain ⟨x, hxS, htx⟩ := mem_iUnion₂.mp (hS_cov ht_mem)
  have hx_mem : x ∈ Icc (0 : ℝ) T := hS_sub x hxS
  have hx_lt : ρ_seq (N₀ + 1) x < ε / 2 := by
    have hle : N_pt x ≤ N₀ := Finset.le_sup hxS
    dsimp only [N_pt] at hle
    simp only [hx_mem, ↓reduceDIte] at hle
    exact Nat.find_spec (eventually_atTop.mp
      (((hz_tendsto hx_mem).comp (tendsto_add_atTop_nat 1)).eventually
        (Iio_mem_nhds (by rw [hz_zero x hx_mem]; exact half_pos hε)))) N₀ hle
  have hdist : |(t : ℝ) - x| < δ := by
    rw [Metric.mem_ball, Real.dist_eq] at htx
    exact htx
  have hρ_t_lt : ρ_seq (N₀ + 1) (t : ℝ) < ε := by
    have h1 := (abs_le.mp (hρ_succ_equi N₀ ht_mem hx_mem)).2
    have h2 := hω_δ (t : ℝ) ht_mem x hx_mem hdist
    linarith
  obtain ⟨p₁, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨p₂, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hd_le := le_ciSup (hρ_bdd (N₀ + 1) ht_mem) (p₁, p₂)
  simp only [y, d, ρ_seq, Real.toNNReal_coe] at hd_le hρ_t_lt ⊢
  exact hd_le.trans_lt hρ_t_lt

end PicardConvergence

/-! ### Theorem 3.1: Global Existence and Pathwise Uniqueness -/

section WellPosednessTheorem

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 3.1 (`arXiv:1611.07618v1`, Section 3)**: under Carathéodory regularity, affine
mean-square growth `(A1)` ($L(t, u) \le a + b u$), and an admissible non-Lipschitz Osgood
difference modulus `(A2)` ($K(t, u) = m(t) \rho(u)$), the Caputo stochastic fractional-order
differential equation system of order $\alpha > 1/2$ admits a unique $L^2$-continuous strongly
progressive mild Volterra solution $y$ on $[0, T]$ (unique in $L^2(\Omega, H)$ and almost surely
at every $t \in [0, T]$). -/
theorem exists_unique_stochastic_fractional_volterra
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ) :
    (∃ y : ℝ≥0 → Ω → H, IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → H,
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let st := picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  let y_seq := picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hy_prog := picardIter_isL2ProgressiveOn hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    picardIter_L2_bounded hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hcauchy := picardIter_cauchySeq_L2 hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd hdiff hadm
  have hadm_unpacked := hadm
  obtain ⟨hm_meas, ⟨M_m, hMm_nn, hm_bd⟩, hρ_cont, hρ_mono, _, hρ0, _, _, _⟩ := hadm_unpacked
  classical
  let N_step : ℕ → ℕ := fun j ↦
    Nat.find (hcauchy ((1 / 4 : ℝ) ^ j) (by positivity))
  have hN_spec (j : ℕ) {m_idx n_idx : ℕ} (hm : N_step j ≤ m_idx) (hn : N_step j ≤ n_idx)
      {t : ℝ≥0} (ht : t ≤ T) :
      ∫ ω, ‖y_seq m_idx t ω - y_seq n_idx t ω‖ ^ 2 ∂P < (1 / 4) ^ j := by
    dsimp only [N_step] at hm hn
    exact Nat.find_spec (hcauchy ((1 / 4 : ℝ) ^ j) (by positivity)) m_idx hm n_idx hn t ht
  let φ : ℕ → ℕ := Nat.rec (N_step 0) fun j prev ↦
    max (prev + 1) (max (N_step j) (N_step (j + 1)))
  have hφ_ge_N (j : ℕ) : N_step j ≤ φ j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact (le_max_right _ _).trans (le_max_right _ _)
  have hφ_succ_ge_N (j : ℕ) : N_step j ≤ φ (j + 1) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (le_max_left _ _)
  let Y : ℕ → ℝ≥0 → Ω → H := fun j ↦ y_seq (φ j)
  have hY_step (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 ∂P ≤ (1 / 4 : ℝ) ^ j :=
    (hN_spec j (hφ_succ_ge_N j) (hφ_ge_N j) ht).le
  obtain ⟨hlim_mem, hlim_L2, _⟩ :=
    limProcess_tendsto_L2 (fun j t ht ↦ (hy_prog (φ j)).2.1 t ht) hY_step
  let y_sol : ℝ≥0 → Ω → H := limProcess Y
  have hy_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
      ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P < ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 4) (by positivity)
    have h4pow : Tendsto (fun j : ℕ ↦ 4 * (1 / 4 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (4 : ℝ)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (h4pow.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
    let j₀ : ℕ := max J N₁
    refine ⟨N₁, fun n hn t ht ↦ ?_⟩
    have hφj₀ : N₁ ≤ φ j₀ := (le_max_right J N₁).trans (hφ_mono.id_le j₀)
    have htri := integral_norm_sub_sq_tri_le
      ((hy_prog n).2.1 t ht) ((hy_prog (φ j₀)).2.1 t ht) (hlim_mem t ht)
    have h1 : ∫ ω, ‖y_seq n t ω - Y j₀ t ω‖ ^ 2 ∂P < ε / 4 :=
      hN₁ n hn (φ j₀) hφj₀ t ht
    have h2 : ∫ ω, ‖Y j₀ t ω - y_sol t ω‖ ^ 2 ∂P < ε / 4 :=
      (hlim_L2 t ht j₀).trans_lt (hJ j₀ (le_max_left J N₁))
    linarith
  have hy_sol_prog : IsL2ProgressiveOn ℱ P T y_sol := by
    refine ⟨limProcess_isStronglyProgressiveOn fun j ↦ (hy_prog (φ j)).1, hlim_mem, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hy_unif (ε / 12) (by positivity)
    obtain ⟨δ, hδ, hcont_N⟩ := (hy_prog N).2.2 (ε / 12) (by positivity)
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have h1 := integral_norm_sub_sq_tri_le (hlim_mem t₁ ht₁) ((hy_prog N).2.1 t₁ ht₁)
      (hlim_mem t₂ ht₂)
    have h2 := integral_norm_sub_sq_tri_le ((hy_prog N).2.1 t₁ ht₁) ((hy_prog N).2.1 t₂ ht₂)
      (hlim_mem t₂ ht₂)
    have hsym : ∫ ω, ‖y_sol t₁ ω - y_seq N t₁ ω‖ ^ 2 ∂P =
        ∫ ω, ‖y_seq N t₁ ω - y_sol t₁ ω‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
    rw [hsym] at h1
    linarith [hN N le_rfl t₁ ht₁, hcont_N t₁ ht₁ t₂ ht₂ hdist, hN N le_rfl t₂ ht₂]
  have hy_sol_le_4C : ∀ t ≤ T, ∫ ω, ‖y_sol t ω‖ ^ 2 ∂P ≤ 4 * C := by
    intro t ht
    have hlim0 : Tendsto (fun n ↦ ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hy_unif ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hN n hn t ht
    have hlim2C : Tendsto
        (fun n ↦ 2 * ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P + 2 * C) atTop (𝓝 (2 * C)) := by
      simpa using (hlim0.const_mul 2).add_const (2 * C)
    have h2C : ∫ ω, ‖y_sol t ω‖ ^ 2 ∂P ≤ 2 * C := by
      refine ge_of_tendsto' hlim2C fun n ↦ ?_
      have htr := integral_norm_sub_sq_tri_le (hlim_mem t ht) ((hy_prog n).2.1 t ht)
        (MemLp.zero (p := 2) (μ := P))
      simp only [Pi.zero_apply, sub_zero] at htr
      have hsym : ∫ ω, ‖y_sol t ω - y_seq n t ω‖ ^ 2 ∂P =
          ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
      rw [hsym] at htr
      linarith [hC_bd n t ht]
    exact h2C.trans (by linarith [hC_nn])
  obtain ⟨I, z_noise, hI_wiener, hz_noise_prog, hz_noise_ae, _⟩ :=
    exists_noiseVolterra_props hW hα hcara hgrowth hL_bd hy_sol_prog
  obtain ⟨yd_sol, hyd_sol_prog, hyd_sol_ae, _⟩ :=
    driftVolterra_props hα hcara hgrowth hL_bd hy_sol_prog
  let ρ_ext : ℝ → ℝ := fun u ↦ ρ (max u 0)
  have hρ_ext_cont : Continuous ρ_ext :=
    hρ_cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hρ_ext_eq {u : ℝ} (hu : 0 ≤ u) : ρ_ext u = ρ u := by
    dsimp only [ρ_ext]; rw [max_eq_left hu]
  have hsol_eq : ∀ t ≤ T, y_sol t =ᵐ[P] fun ω ↦ y₀ ω + driftVolterra α f y_sol t ω + I t t ω := by
    intro t ht
    have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
    obtain ⟨hk_int, _, _⟩ :=
      integral_sub_rpow_two_mul_le (T := T) hα ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    let rhs_t : Ω → H := fun ω ↦ y₀ ω + driftVolterra α f y_sol t ω + I t t ω
    have hrhs_mem : MemLp rhs_t 2 P :=
      (hy₀_mem.add ((hyd_sol_prog.2.1 t ht).ae_eq (hyd_sol_ae t ht))).add
        ((hz_noise_prog.2.1 t ht).ae_eq (hz_noise_ae t ht))
    have h0 : ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      let dn (n : ℕ) (s : ℝ) : ℝ :=
        ∫ ω, ‖y_seq n s.toNNReal ω - y_sol s.toNNReal ω‖ ^ 2 ∂P
      have hdn_nn (n : ℕ) (s : ℝ) : 0 ≤ dn n s := integral_nonneg fun _ ↦ sq_nonneg _
      have hdn_le (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : dn n s ≤ 10 * C := by
        have hsn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have htr := integral_norm_sub_sq_tri_le ((hy_prog n).2.1 s.toNNReal hsn)
          (MemLp.zero (p := 2) (μ := P)) (hlim_mem s.toNNReal hsn)
        simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg] at htr
        linarith [hC_bd n s.toNNReal hsn, hy_sol_le_4C s.toNNReal hsn]
      have hdn_cont (n : ℕ) : ContinuousOn (dn n) (Icc (0 : ℝ) T) :=
        (isL2ProgressiveOn_sub (hy_prog n) hy_sol_prog).continuousOn_integral_norm_sq
      have hdn_tendsto {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
          Tendsto (fun n ↦ dn n s) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := hy_unif ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdn_nn n s)]
        exact hN n hn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have h10C_nn : 0 ≤ 10 * C := by positivity
      have hρ10C_nn : 0 ≤ ρ (10 * C) := by
        rw [← hρ0]; exact hρ_mono le_rfl h10C_nn h10C_nn
      have hmρ_dn_int (n : ℕ) : IntegrableOn (fun s ↦ m s * ρ (dn n s)) (Ioo (0 : ℝ) t) := by
        have hρ_cont_n : ContinuousOn (fun s ↦ ρ (dn n s)) (Icc (0 : ℝ) T) :=
          hρ_cont.comp (hdn_cont n) fun s _ ↦ hdn_nn n s
        refine ((integrableOn_const (C := M_m * ρ (10 * C)) (hs := measure_Ioo_lt_top.ne)).mono'
          ((hm_meas.mono_set hsub).mul
            ((hρ_cont_n.mono hsub).aestronglyMeasurable measurableSet_Ioo))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
        have hs' := hsub hs
        have h0 : 0 ≤ ρ (dn n s) := by
          rw [← hρ0]; exact hρ_mono le_rfl (hdn_nn n s) (hdn_nn n s)
        rw [Real.norm_of_nonneg (mul_nonneg (hm_bd s hs').1 h0)]
        exact mul_le_mul (hm_bd s hs').2
          (hρ_mono (hdn_nn n s) h10C_nn (hdn_le n hs')) h0 hMm_nn
      have h_step_bound (n : ℕ) :
          ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P ≤
            2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
            (4 * volterraKernelConst α T) * (∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s)) +
            (4 * (Real.Gamma α ^ 2)⁻¹) *
              (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))) := by
        obtain ⟨hd_int, hd_le⟩ :=
          driftVolterra_sub_norm_sq_le hα hcara hgrowth hL_bd (hy_prog n) hy_sol_prog t ht
        obtain ⟨hn_int, hn_eq⟩ := noiseVolterra_sub_norm_sq_le
          hW hcara (hy_prog n) hy_sol_prog (st n).isWiener hI_wiener t ht
        have h_1 : ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P ≤
            2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
            4 * (∫ ω, ‖driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω‖ ^ 2 ∂P) +
            4 * (∫ ω, ‖(st n).wiener t t ω - I t t ω‖ ^ 2 ∂P) := by
          obtain ⟨yd_n, hyd_n_prog, hyd_n_ae, _⟩ :=
            driftVolterra_props hα hcara hgrowth hL_bd (hy_prog n)
          have hmem_d : MemLp (fun ω ↦
              driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω) 2 P :=
            ((hyd_n_prog.2.1 t ht).ae_eq (hyd_n_ae t ht)).sub
              ((hyd_sol_prog.2.1 t ht).ae_eq (hyd_sol_ae t ht))
          have hmem_w : MemLp (fun ω ↦ (st n).wiener t t ω - I t t ω) 2 P :=
            (((st n).isWiener t ht).2.2.2.2.1.memLp_eval ht).sub
              ((hI_wiener t ht).2.2.2.2.1.memLp_eval ht)
          have htr1 := integral_norm_sub_sq_tri_le
            (hlim_mem t ht) ((hy_prog (n + 1)).2.1 t ht) hrhs_mem
          have hcongr_mid : ∫ ω, ‖y_seq (n + 1) t ω - rhs_t ω‖ ^ 2 ∂P =
              ∫ ω, ‖(driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω) +
                ((st n).wiener t t ω - I t t ω)‖ ^ 2 ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [picardStateSeq_succ_ae hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n ht]
              with ω hrec
            dsimp only [rhs_t, y_seq, st]; simp only [picardIter_def]
            rw [hrec]; congr 1; abel_nf
          have htr2 := integral_norm_sub_sq_tri_le hmem_d
            (MemLp.zero (p := 2) (μ := P)) hmem_w.neg
          simp only [Pi.zero_apply, Pi.neg_apply, sub_zero, zero_add, sub_neg_eq_add] at htr2
          rw [hcongr_mid] at htr1
          linarith
        obtain ⟨_, _, hf_n_prog, hσ_n_prog, _, _, _⟩ :=
          caratheodory_comp_moment_props hcara hgrowth hL_bd (hy_prog n)
        obtain ⟨_, _, hf_s_prog, hσ_s_prog, _, _, _⟩ :=
          caratheodory_comp_moment_props hcara hgrowth hL_bd hy_sol_prog
        have hpt_diff (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
            (∫ ω, ‖f s (y_seq n s.toNNReal ω) - f s (y_sol s.toNNReal ω)‖ ^ 2 ∂P) ≤
              m s * ρ (dn n s) ∧
            (∫ ω, ‖σ s (y_seq n s.toNNReal ω) - σ s (y_sol s.toNNReal ω)‖ ^ 2 ∂P) ≤
              m s * ρ (dn n s) := by
          have hs' := hsub hs
          have hsn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs'.2
          have hd_s := (hdiff s hs' (y_seq n s.toNNReal) (y_sol s.toNNReal)
            ((hy_prog n).2.1 s.toNNReal hsn) (hy_sol_prog.2.1 s.toNNReal hsn)).2.2
          exact ⟨(le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_s,
            (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_s⟩
        have hf_diff_int : IntegrableOn
            (fun s ↦ ∫ ω, ‖f s (y_seq n s.toNNReal ω) - f s (y_sol s.toNNReal ω)‖ ^ 2 ∂P)
            (Ioo (0 : ℝ) t) := by
          refine (hmρ_dn_int n).mono' ?_
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
              exact (hpt_diff s hs).1)
          have hsp : IsStronglyProgressiveOn ℱ T
              (fun r ω ↦ ‖f (r : ℝ) (y_seq n r ω) - f (r : ℝ) (y_sol r ω)‖ ^ 2) :=
            fun r hr ↦ (((hf_n_prog r hr).sub (hf_s_prog r hr)).norm).pow 2
          have h1 : StronglyMeasurable
              (fun s : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator
                (fun r : ℝ ↦ ‖f (r.toNNReal : ℝ) (y_seq n r.toNNReal ω) -
                  f (r.toNNReal : ℝ) (y_sol r.toNNReal ω)‖ ^ 2) s ∂P) :=
            hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
          refine (h1.aestronglyMeasurable.mono_set hsub).congr
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
          have hs' := hsub hs
          have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs'.1
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only; rw [Set.indicator_of_mem hs', hcoe]
        have hk_mρ_int : IntegrableOn
            (fun s ↦ ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))) (Ioo (0 : ℝ) t) :=
          ((hk_int.const_mul (M_m * ρ (10 * C))).mono'
            (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
              (hmρ_dn_int n).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
              have hs' := hsub hs
              have h0 : 0 ≤ ρ (dn n s) := by
                rw [← hρ0]; exact hρ_mono le_rfl (hdn_nn n s) (hdn_nn n s)
              rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
                (mul_nonneg (hm_bd s hs').1 h0))]
              calc ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))
                  ≤ ((t : ℝ) - s) ^ (2 * α - 2) * (M_m * ρ (10 * C)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul (hm_bd s hs').2
                        (hρ_mono (hdn_nn n s) h10C_nn (hdn_le n hs')) h0 hMm_nn)
                      (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
                _ = M_m * ρ (10 * C) * ((t : ℝ) - s) ^ (2 * α - 2) := by ring))
        have hk_σ_int : IntegrableOn
            (fun s ↦ ((t : ℝ) - s) ^ (2 * α - 2) *
              ∫ ω, ‖σ s (y_seq n s.toNNReal ω) - σ s (y_sol s.toNNReal ω)‖ ^ 2 ∂P)
            (Ioo (0 : ℝ) t) := by
          refine hk_mρ_int.mono' ?_
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
                (integral_nonneg fun _ ↦ sq_nonneg _))]
              exact mul_le_mul_of_nonneg_left (hpt_diff s hs).2
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
          have hsp : IsStronglyProgressiveOn ℱ T
              (fun r ω ↦ ‖σ (r : ℝ) (y_seq n r ω) - σ (r : ℝ) (y_sol r ω)‖ ^ 2) :=
            fun r hr ↦ (((hσ_n_prog r hr).sub (hσ_s_prog r hr)).norm).pow 2
          have h1 : StronglyMeasurable
              (fun s : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator
                (fun r : ℝ ↦ ‖σ (r.toNNReal : ℝ) (y_seq n r.toNNReal ω) -
                  σ (r.toNNReal : ℝ) (y_sol r.toNNReal ω)‖ ^ 2) s ∂P) :=
            hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
          refine ((measurable_const.sub measurable_id).pow_const
            (2 * α - 2)).aestronglyMeasurable.mul
            ((h1.aestronglyMeasurable.mono_set hsub).congr
              (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
          have hs' := hsub hs
          have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs'.1
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only; rw [Set.indicator_of_mem hs', hcoe]
        have hd_bound :
            ∫ ω, ‖driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω‖ ^ 2 ∂P ≤
              volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s) :=
          hd_le.trans (mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hf_diff_int (hmρ_dn_int n) measurableSet_Ioo
              fun s hs ↦ (hpt_diff s hs).1)
            (volterraKernelConst_nonneg hα T.coe_nonneg))
        have hw_bound : ∫ ω, ‖(st n).wiener t t ω - I t t ω‖ ^ 2 ∂P ≤
            (Real.Gamma α ^ 2)⁻¹ *
              ∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s)) := by
          rw [hn_eq]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hk_σ_int hk_mρ_int measurableSet_Ioo fun s hs ↦
              mul_le_mul_of_nonneg_left (hpt_diff s hs).2
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
            (by positivity)
        calc ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P
            ≤ 2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
                4 * (∫ ω, ‖driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω‖ ^ 2 ∂P) +
                4 * (∫ ω, ‖(st n).wiener t t ω - I t t ω‖ ^ 2 ∂P) := h_1
          _ ≤ 2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
                4 * (volterraKernelConst α T * (∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s))) +
                4 * ((Real.Gamma α ^ 2)⁻¹ *
                  (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s)))) := by
              gcongr
          _ = 2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
                (4 * volterraKernelConst α T) * (∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s)) +
                (4 * (Real.Gamma α ^ 2)⁻¹) *
                  (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))) := by
              ring
      have hlim_t1 : Tendsto (fun n ↦ ∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := hy_unif ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hsym : ∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P =
            ∫ ω, ‖y_seq (n + 1) t ω - y_sol t ω‖ ^ 2 ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hsym]
        exact hN (n + 1) (by omega) t ht
      have hlim_t2 : Tendsto (fun n ↦ ∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s)) atTop (𝓝 0) := by
        have h0_int : (∫ s in Ioo (0 : ℝ) t, (0 : ℝ)) = 0 := integral_zero _ _
        conv_rhs => rw [← h0_int]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_m * ρ (10 * C))
          (fun n ↦ (hmρ_dn_int n).aestronglyMeasurable)
          (integrableOn_const (C := M_m * ρ (10 * C)) (hs := measure_Ioo_lt_top.ne))
          (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
        · have hs' := hsub hs
          have h0 : 0 ≤ ρ (dn n s) := by
            rw [← hρ0]; exact hρ_mono le_rfl (hdn_nn n s) (hdn_nn n s)
          rw [Real.norm_of_nonneg (mul_nonneg (hm_bd s hs').1 h0)]
          exact mul_le_mul (hm_bd s hs').2
            (hρ_mono (hdn_nn n s) h10C_nn (hdn_le n hs')) h0 hMm_nn
        · have hs' := hsub hs
          have h1 : Tendsto (fun n ↦ ρ_ext (dn n s)) atTop (𝓝 (ρ_ext 0)) :=
            (hρ_ext_cont.tendsto 0).comp (hdn_tendsto hs')
          have h2 : (fun n ↦ ρ_ext (dn n s)) = fun n ↦ ρ (dn n s) :=
            funext fun n ↦ hρ_ext_eq (hdn_nn n s)
          rw [h2, hρ_ext_eq le_rfl, hρ0] at h1
          simpa using h1.const_mul (m s)
      have hlim_t3 : Tendsto
          (fun n ↦ ∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s)))
          atTop (𝓝 0) := by
        have h0_int : (∫ s in Ioo (0 : ℝ) t, (0 : ℝ)) = 0 := integral_zero _ _
        conv_rhs => rw [← h0_int]
        refine tendsto_integral_of_dominated_convergence
          (fun s ↦ (t - s) ^ (2 * α - 2) * (M_m * ρ (10 * C)))
          (fun n ↦ ((measurable_const.sub measurable_id).pow_const
            (2 * α - 2)).aestronglyMeasurable.mul (hmρ_dn_int n).aestronglyMeasurable)
          (hk_int.mul_const (M_m * ρ (10 * C)))
          (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
        · have hs' := hsub hs
          have h0 : 0 ≤ ρ (dn n s) := by
            rw [← hρ0]; exact hρ_mono le_rfl (hdn_nn n s) (hdn_nn n s)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            (mul_nonneg (hm_bd s hs').1 h0))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hm_bd s hs').2
              (hρ_mono (hdn_nn n s) h10C_nn (hdn_le n hs')) h0 hMm_nn)
            (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        · have hs' := hsub hs
          have h1 : Tendsto (fun n ↦ ρ_ext (dn n s)) atTop (𝓝 (ρ_ext 0)) :=
            (hρ_ext_cont.tendsto 0).comp (hdn_tendsto hs')
          have h2 : (fun n ↦ ρ_ext (dn n s)) = fun n ↦ ρ (dn n s) :=
            funext fun n ↦ hρ_ext_eq (hdn_nn n s)
          rw [h2, hρ_ext_eq le_rfl, hρ0] at h1
          simpa using (h1.const_mul (m s)).const_mul ((t - s) ^ (2 * α - 2))
      have h_rhs_zero : Tendsto (fun n ↦
          2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
          (4 * volterraKernelConst α T) * (∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s)) +
          (4 * (Real.Gamma α ^ 2)⁻¹) *
            (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))))
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using ((hlim_t1.const_mul 2).add
          (hlim_t2.const_mul (4 * volterraKernelConst α T))).add
          (hlim_t3.const_mul (4 * (Real.Gamma α ^ 2)⁻¹))
      exact ge_of_tendsto' h_rhs_zero h_step_bound
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hlim_mem t ht).sub hrhs_mem).norm.integrable_sq).mp h0] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  refine ⟨⟨y_sol, hy_sol_prog, I, hI_wiener, hsol_eq⟩, fun y₁ y₂ hsol₁ hsol₂ t ht ↦ ?_⟩
  obtain ⟨hy₁_prog, I₁, hI₁_wiener, hy₁_eq⟩ := hsol₁
  obtain ⟨hy₂_prog, I₂, hI₂_wiener, hy₂_eq⟩ := hsol₂
  let z_diff : ℝ → ℝ := fun s ↦ ∫ ω, ‖y₁ s.toNNReal ω - y₂ s.toNNReal ω‖ ^ 2 ∂P
  have hz_cont : ContinuousOn z_diff (Icc (0 : ℝ) T) :=
    (isL2ProgressiveOn_sub hy₁_prog hy₂_prog).continuousOn_integral_norm_sq
  have hz_nn (s : ℝ) (_ : s ∈ Icc (0 : ℝ) T) : 0 ≤ z_diff s :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hz_hle : ∀ s ∈ Icc (0 : ℝ) T,
      z_diff s ≤ ((2 * volterraKernelConst α T) * ∫ r in Ioo (0 : ℝ) s, m r * ρ (z_diff r)) +
        ((2 * (Real.Gamma α ^ 2)⁻¹) *
          ∫ r in Ioo (0 : ℝ) s, (s - r) ^ (2 * α - 2) * (m r * ρ (z_diff r))) := by
    intro s hs
    let sn : ℝ≥0 := s.toNNReal
    have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s hs.1
    have hsn_le : sn ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨hd_int, hd_le⟩ :=
      driftVolterra_sub_norm_sq_le hα hcara hgrowth hL_bd hy₁_prog hy₂_prog sn hsn_le
    obtain ⟨hn_int, hn_eq⟩ :=
      noiseVolterra_sub_norm_sq_le hW hcara hy₁_prog hy₂_prog hI₁_wiener hI₂_wiener sn hsn_le
    have hae_diff : (fun ω ↦ ‖y₁ sn ω - y₂ sn ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖(driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω) +
          (I₁ sn sn ω - I₂ sn sn ω)‖ ^ 2 := by
      filter_upwards [hy₁_eq sn hsn_le, hy₂_eq sn hsn_le] with ω h1 h2
      rw [h1, h2]; congr 1; abel_nf
    have h2_split : z_diff s ≤
        2 * (∫ ω, ‖driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω‖ ^ 2 ∂P) +
        2 * (∫ ω, ‖I₁ sn sn ω - I₂ sn sn ω‖ ^ 2 ∂P) := by
      dsimp only [z_diff]
      rw [integral_congr_ae hae_diff, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hd_int.const_mul 2) (hn_int.const_mul 2)]
      have hint_lhs : Integrable (fun ω ↦
          ‖(driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω) +
            (I₁ sn sn ω - I₂ sn sn ω)‖ ^ 2) P :=
        (((hy₁_prog.2.1 sn hsn_le).sub (hy₂_prog.2.1 sn hsn_le)).norm.integrable_sq).congr
          (by filter_upwards [hae_diff] with ω hω; exact hω)
      refine integral_mono hint_lhs ((hd_int.const_mul 2).add (hn_int.const_mul 2)) fun ω ↦ ?_
      dsimp only [Pi.add_apply]
      have htri := norm_add_le
        (driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω) (I₁ sn sn ω - I₂ sn sn ω)
      have h1 : ‖(driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω) +
          (I₁ sn sn ω - I₂ sn sn ω)‖ ^ 2 ≤
          (‖driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω‖ +
            ‖I₁ sn sn ω - I₂ sn sn ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg
        (‖driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω‖ - ‖I₁ sn sn ω - I₂ sn sn ω‖)]
    have hsub_s : Ioo (0 : ℝ) s ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    have hρz_cont : ContinuousOn (fun r ↦ ρ (z_diff r)) (Icc (0 : ℝ) T) :=
      hρ_cont.comp hz_cont fun r hr ↦ hz_nn r hr
    obtain ⟨B_ρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρz_cont
    have hρz_bd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : 0 ≤ ρ (z_diff r) ∧ ρ (z_diff r) ≤ B_ρ := by
      have h0 : 0 ≤ ρ (z_diff r) := by
        rw [← hρ0]; exact hρ_mono le_rfl (hz_nn r hr) (hz_nn r hr)
      have hb := hBρ r hr; rw [Real.norm_of_nonneg h0] at hb; exact ⟨h0, hb⟩
    have hmρ_int : IntegrableOn (fun r ↦ m r * ρ (z_diff r)) (Ioo (0 : ℝ) s) :=
      ((integrableOn_const (C := M_m * B_ρ) (hs := measure_Ioo_lt_top.ne)).mono'
        ((hm_meas.mono_set hsub_s).mul
          ((hρz_cont.mono hsub_s).aestronglyMeasurable measurableSet_Ioo))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have hr' := hsub_s hr
          rw [Real.norm_of_nonneg (mul_nonneg (hm_bd r hr').1 (hρz_bd r hr').1)]
          exact mul_le_mul (hm_bd r hr').2 (hρz_bd r hr').2 (hρz_bd r hr').1 hMm_nn))
    obtain ⟨_, _, hf₁_prog, hσ₁_prog, _, _, _⟩ :=
      caratheodory_comp_moment_props hcara hgrowth hL_bd hy₁_prog
    obtain ⟨_, _, hf₂_prog, hσ₂_prog, _, _, _⟩ :=
      caratheodory_comp_moment_props hcara hgrowth hL_bd hy₂_prog
    have hpt_diff (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s) :
        (∫ ω, ‖f r (y₁ r.toNNReal ω) - f r (y₂ r.toNNReal ω)‖ ^ 2 ∂P) ≤
          m r * ρ (z_diff r) ∧
        (∫ ω, ‖σ r (y₁ r.toNNReal ω) - σ r (y₂ r.toNNReal ω)‖ ^ 2 ∂P) ≤
          m r * ρ (z_diff r) := by
      have hr' := hsub_s hr
      have hrn : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr'.2
      have hd_r := (hdiff r hr' (y₁ r.toNNReal) (y₂ r.toNNReal)
        (hy₁_prog.2.1 r.toNNReal hrn) (hy₂_prog.2.1 r.toNNReal hrn)).2.2
      exact ⟨(le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_r,
        (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_r⟩
    have hf_diff_int : IntegrableOn
        (fun r ↦ ∫ ω, ‖f r (y₁ r.toNNReal ω) - f r (y₂ r.toNNReal ω)‖ ^ 2 ∂P)
        (Ioo (0 : ℝ) s) := by
      refine hmρ_int.mono' ?_
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact (hpt_diff r hr).1)
      have hsp : IsStronglyProgressiveOn ℱ T
          (fun u ω ↦ ‖f (u : ℝ) (y₁ u ω) - f (u : ℝ) (y₂ u ω)‖ ^ 2) :=
        fun u hu ↦ (((hf₁_prog u hu).sub (hf₂_prog u hu)).norm).pow 2
      have h1 : StronglyMeasurable
          (fun r : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator
            (fun u : ℝ ↦ ‖f (u.toNNReal : ℝ) (y₁ u.toNNReal ω) -
              f (u.toNNReal : ℝ) (y₂ u.toNNReal ω)‖ ^ 2) r ∂P) :=
        hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
      refine (h1.aestronglyMeasurable.mono_set hsub_s).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
      have hr' := hsub_s hr
      have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr'.1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [Set.indicator_of_mem hr', hcoe]
    obtain ⟨hk_s_int, _, _⟩ := integral_sub_rpow_two_mul_le (T := T) hα hs
    have hk_mρ_int : IntegrableOn
        (fun r ↦ (s - r) ^ (2 * α - 2) * (m r * ρ (z_diff r))) (Ioo (0 : ℝ) s) :=
      ((hk_s_int.const_mul (M_m * B_ρ)).mono'
        (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
          hmρ_int.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have hr' := hsub_s hr
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
            (mul_nonneg (hm_bd r hr').1 (hρz_bd r hr').1))]
          calc (s - r) ^ (2 * α - 2) * (m r * ρ (z_diff r))
              ≤ (s - r) ^ (2 * α - 2) * (M_m * B_ρ) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hm_bd r hr').2 (hρz_bd r hr').2 (hρz_bd r hr').1 hMm_nn)
                  (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
            _ = M_m * B_ρ * (s - r) ^ (2 * α - 2) := by ring))
    have hk_σ_int : IntegrableOn
        (fun r ↦ (s - r) ^ (2 * α - 2) *
          ∫ ω, ‖σ r (y₁ r.toNNReal ω) - σ r (y₂ r.toNNReal ω)‖ ^ 2 ∂P)
        (Ioo (0 : ℝ) s) := by
      refine hk_mρ_int.mono' ?_
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
            (integral_nonneg fun _ ↦ sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hpt_diff r hr).2
            (Real.rpow_nonneg (sub_pos.mpr hr.2).le _))
      have hsp : IsStronglyProgressiveOn ℱ T
          (fun u ω ↦ ‖σ (u : ℝ) (y₁ u ω) - σ (u : ℝ) (y₂ u ω)‖ ^ 2) :=
        fun u hu ↦ (((hσ₁_prog u hu).sub (hσ₂_prog u hu)).norm).pow 2
      have h1 : StronglyMeasurable
          (fun r : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator
            (fun u : ℝ ↦ ‖σ (u.toNNReal : ℝ) (y₁ u.toNNReal ω) -
              σ (u.toNNReal : ℝ) (y₂ u.toNNReal ω)‖ ^ 2) r ∂P) :=
        hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
      refine ((measurable_const.sub measurable_id).pow_const
        (2 * α - 2)).aestronglyMeasurable.mul
        ((h1.aestronglyMeasurable.mono_set hsub_s).congr
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_))
      have hr' := hsub_s hr
      have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr'.1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [Set.indicator_of_mem hr', hcoe]
    rw [hsn_coe] at hd_le hn_eq
    have hd1 := hd_le.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hf_diff_int hmρ_int measurableSet_Ioo fun r hr ↦ (hpt_diff r hr).1)
      (volterraKernelConst_nonneg hα T.coe_nonneg))
    have hn1 : ∫ ω, ‖I₁ sn sn ω - I₂ sn sn ω‖ ^ 2 ∂P ≤
        (Real.Gamma α ^ 2)⁻¹ *
          ∫ r in Ioo (0 : ℝ) s, (s - r) ^ (2 * α - 2) * (m r * ρ (z_diff r)) := by
      rw [hn_eq]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hk_σ_int hk_mρ_int measurableSet_Ioo fun r hr ↦
          mul_le_mul_of_nonneg_left (hpt_diff r hr).2 (Real.rpow_nonneg (sub_pos.mpr hr.2).le _))
        (by positivity)
    linarith
  have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by
    rw [Real.toNNReal_coe]; exact hadm
  have hz_zero : ∀ s ∈ Icc (0 : ℝ) T, z_diff s = 0 :=
    volterra_osgood_comparison_zero
      (C₁ := 2 * volterraKernelConst α T) (C₂ := 2 * (Real.Gamma α ^ 2)⁻¹)
      hα T.coe_nonneg
      (mul_nonneg (by norm_num) (volterraKernelConst_nonneg hα T.coe_nonneg))
      (by positivity) hadm' hz_cont hz_nn hz_hle
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hzt0 := hz_zero (t : ℝ) ht_mem
  dsimp only [z_diff] at hzt0
  rw [Real.toNNReal_coe] at hzt0
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((hy₁_prog.2.1 t ht).sub (hy₂_prog.2.1 t ht)).norm.integrable_sq).mp hzt0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

end WellPosednessTheorem

/-! ### Concrete Well-Posedness Instantiations (Section 3 Remark 3.1 & Section 4) -/

section ConcreteApplications

/-- **Infinite-dimensional non-Lipschitz well-posedness on $\ell^2(\mathbb{Z})$**: instantiates
Theorem 3.1 on `ell2Z` with the non-Lipschitz concave logarithmic-power modulus
$\rho_\theta(u) = u (-\log u)^\theta$ (`Remark 3.1(2)–(3)`), for every $0 < \theta \le 1$
satisfying $\theta \cdot \frac{2}{2\alpha - 1} \le 1$ when $\alpha < 1$. -/
theorem exists_unique_nonlipschitz_ell2Z
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α θ : ℝ} (hα : 1 / 2 < α) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hθq : α < 1 → θ * singularHolderExpQ α ≤ 1)
    {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → ell2Z} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → ell2Z → ell2Z} {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (hm_meas : AEStronglyMeasurable m (volume.restrict (Icc (0 : ℝ) T)))
    (hm_bd : ∃ M_m ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ m t ∧ m t ≤ M_m)
    (hpt_osg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : ell2Z,
      ‖f t x - f t y‖ ^ 2 + ‖σ t x - σ t y‖ ^ 2 ≤ m t * logPowModulus θ (‖x - y‖ ^ 2)) :
    (∃ y : ℝ≥0 → Ω → ell2Z, IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → ell2Z,
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases hm_bd with ⟨M_m, hMm_nn, hm_le⟩
  have hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * logPowModulus θ u) :=
    isScalarMomentDiffBoundOn_mul_of_concaveOn_osgood hcara.2.2.1 hcara.2.2.2
      (fun t ht ↦ (hm_le t ht).1) (isOsgoodModulus_logPowModulus hθ₀ hθ₁)
      (concaveOn_logPowModulus hθ₀ hθ₁) hpt_osg
  have hadm := isAdmissibleVolterraModulus_of_logPowModulus hα T hθ₀ hθ₁ hθq hm_meas
    ⟨M_m, hMm_nn, hm_le⟩
  exact exists_unique_stochastic_fractional_volterra hW hα hy₀_meas hy₀_mem
    hcara hgrowth hL_bd hdiff hadm

/-- **Section 4.1 (Radius-$R$ ball-clamped stochastic fractional-order Newton–Leipnik
system)**: global existence and uniqueness on `EuclideanSpace ℝ (Fin 3)` for every
$\alpha > 1/2$, $T \ge 0$, $R > 0$, and parameters $\beta, \rho, \mu \in \mathbb{R}$, driven by a
common scalar Brownian motion $W$ ($w_1 = w_2 = w_3 = W$). -/
theorem newtonLeipnik_ballClamped_wellPosed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (β ρ μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P) :
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ newtonLeipnikDrift β ρ (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ newtonLeipnikNoise μ (ProbabilityTheory.clampBall R x)
    (∃ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hcara, hgrowth, hdiff⟩ := newtonLeipnik_ballClamped_admissible P (T : ℝ) β ρ μ R hR
  have hM_nn : 0 ≤ newtonLeipnikDiffConst β ρ μ R := by
    rw [newtonLeipnikDiffConst_def]; positivity
  have hdiff' : IsScalarMomentDiffBoundOn P T
      (fun _ x ↦ newtonLeipnikDrift β ρ (ProbabilityTheory.clampBall R x))
      (fun _ x ↦ newtonLeipnikNoise μ (ProbabilityTheory.clampBall R x))
      (fun _ u ↦ newtonLeipnikDiffConst β ρ μ R * max u 0) := by
    intro t ht X Y hX hY
    have h0 := hdiff t ht X Y hX hY
    dsimp only
    rw [max_eq_left (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact h0
  have hadm := isAdmissibleVolterraModulus_of_lipschitz hα T
    (aestronglyMeasurable_const : AEStronglyMeasurable
      (fun _ : ℝ ↦ newtonLeipnikDiffConst β ρ μ R) (volume.restrict (Icc (0 : ℝ) T)))
    ⟨newtonLeipnikDiffConst β ρ μ R, hM_nn, fun _ _ ↦ ⟨hM_nn, le_rfl⟩⟩
  exact exists_unique_stochastic_fractional_volterra
    (a := newtonLeipnikGrowthConst β ρ μ R) (b := 0) hW hα hy₀_meas hy₀_mem
    hcara hgrowth
    (fun _ _ u _ ↦ ⟨by rw [newtonLeipnikGrowthConst_def]; positivity, by linarith⟩)
    hdiff' hadm

/-- **Section 4.2 (Radius-$R$ ball-clamped stochastic fractional-order Lorenz
system)**: global existence and uniqueness on `EuclideanSpace ℝ (Fin 3)` for every
$\alpha > 1/2$, $T \ge 0$, $R > 0$, and parameters $a, b, c, \mu \in \mathbb{R}$, driven by a common
scalar Brownian motion $W$ ($w_1 = w_2 = w_3 = W$). -/
theorem lorenz_ballClamped_wellPosed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (a b c μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P) :
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ lorenzDrift a b c (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ lorenzNoise μ (ProbabilityTheory.clampBall R x)
    (∃ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hcara, hgrowth, hdiff⟩ := lorenz_ballClamped_admissible P (T : ℝ) a b c μ R hR
  have hM_nn : 0 ≤ lorenzDiffConst a b c μ R := by rw [lorenzDiffConst_def]; positivity
  have hdiff' : IsScalarMomentDiffBoundOn P T
      (fun _ x ↦ lorenzDrift a b c (ProbabilityTheory.clampBall R x))
      (fun _ x ↦ lorenzNoise μ (ProbabilityTheory.clampBall R x))
      (fun _ u ↦ lorenzDiffConst a b c μ R * max u 0) := by
    intro t ht X Y hX hY
    have h0 := hdiff t ht X Y hX hY
    dsimp only
    rw [max_eq_left (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact h0
  have hadm := isAdmissibleVolterraModulus_of_lipschitz hα T
    (aestronglyMeasurable_const : AEStronglyMeasurable
      (fun _ : ℝ ↦ lorenzDiffConst a b c μ R) (volume.restrict (Icc (0 : ℝ) T)))
    ⟨lorenzDiffConst a b c μ R, hM_nn, fun _ _ ↦ ⟨hM_nn, le_rfl⟩⟩
  exact exists_unique_stochastic_fractional_volterra
    (a := lorenzGrowthConst a b c μ R) (b := 0) hW hα hy₀_meas hy₀_mem
    hcara hgrowth
    (fun _ _ u _ ↦ ⟨by rw [lorenzGrowthConst_def]; positivity, by linarith⟩)
    hdiff' hadm

/-- **Counterexample for Section 4, Eq. (4.3) (`arXiv:1611.07618v1`)**:
With the printed minus sign before $(n - j)^{\alpha + 1}$ in the interior fractional Adams
corrector weight
$a_{j, n+1} = (n - j + 2)^{\alpha + 1} - (n - j)^{\alpha + 1} - 2(n - j + 1)^{\alpha + 1}$
($1 \le j \le n$), for $\alpha = 1$ and $n = 2$ the quadrature sum $1 + \sum_{j=0}^2 a_{j, 3}$
equals $4$ instead of the exact consistency identity $(\alpha + 1)(n + 1)^\alpha = 6$
(`one_add_sum_adamsCorrectorWeight`). -/
theorem errata_eq_4_3_adams_weight_counterexample :
    let α : ℝ := 1
    let n : ℕ := 2
    let aPrinted (j : ℕ) : ℝ :=
      if j = 0 then (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n : ℝ) + 1) ^ α
      else if j ≤ n then
        ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) - ((n - j : ℕ) : ℝ) ^ (α + 1) -
          2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1)
      else if j = n + 1 then 1 else 0
    1 + (∑ j ∈ Finset.range (n + 1), aPrinted j) ≠ (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α := by
  intro α n aPrinted
  dsimp only [aPrinted, α, n]
  rw [show (2 + 1 : ℕ) = 3 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

end ConcreteApplications

end Papers.arxiv_1611_07618
