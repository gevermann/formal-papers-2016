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

public import Papers.arxiv_1611_07618.VolterraOperators

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 3 (Part I): Stochastic Fractional Volterra Drift and Diffusion Operators

Formalizes the mapping, progressive measurability, $L^2(\Omega, H)$-continuity, and energy
estimates for the deterministic Riemann–Liouville Volterra drift operator $G_1$ and the
stochastic fractional Volterra diffusion operator $G_2$ in Section 3 (Eqs. (3.6)–(3.11)) of
Guang-an Zou and Bo Wang, *On the study of stochastic fractional-order differential equation
systems* (`arXiv:1611.07618v1`), under standard Lean axioms:

1. **Wiener integral linearity and increment isometries**: `wienerIntegral_sub_isometry` and
   `wienerIntegral_increment_isometry`.
2. **Carathéodory moment-growth composition and product integrability**:
   `caratheodory_comp_moment_props` and `prod_integrable_of_stronglyProgressiveOn`.
3. **Volterra drift operator (`driftVolterra_props`, Eq. (3.10))**: maps `IsL2ProgressiveOn`
   processes to `IsL2ProgressiveOn` versions with the Cauchy–Schwarz energy bound
   $\mathbf{E}\|G_1(y)(t)\|^2 \le \frac{T^{2\alpha-1}}{\Gamma(\alpha)^2(2\alpha-1)}
   \int_0^t \mathbf{E}\|f(s, y(s))\|^2\,\mathrm{d}s$.
4. **Stochastic Volterra diffusion operator (`exists_noiseVolterra_props`, Eq. (3.11))**:
   constructs the cylindrical Hilbert–Schmidt Wiener integral $I_t(r)$ for each $t \in [0, T]$,
   extracts an `IsL2ProgressiveOn` diagonal modification $z(t) =_{\text{a.s.}} I_t(t)$, and
   proves the exact Itô-isometry energy formula
   $\mathbf{E}\|I_t(t)\|^2 = \Gamma(\alpha)^{-2} \int_0^t (t - s)^{2\alpha-2}
   \mathbf{E}\|\sigma(s, y(s))\|^2\,\mathrm{d}s$ for all $\alpha > 1/2$.

## Main declarations

- `Papers.arxiv_1611_07618.wienerIntegral_sub_isometry`,
  `Papers.arxiv_1611_07618.caratheodory_comp_moment_props`,
  `Papers.arxiv_1611_07618.prod_integrable_of_stronglyProgressiveOn`
- `Papers.arxiv_1611_07618.driftVolterra_props`,
  `Papers.arxiv_1611_07618.exists_noiseVolterra_props`

## Source correspondence

- Section 3, Eqs. (3.7), (3.10), and (3.11) (`SFOCS.tex`, lines 232–265):
  `driftVolterra_props`, `exists_noiseVolterra_props`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

/-! ### Wiener Integral Linearity, Increment Isometry, and Volterra Operator Estimates -/

section VolterraEstimates

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]

/-- Itô isometry for the difference of two scalar cylindrical Wiener integrals. -/
lemma wienerIntegral_sub_isometry [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P) {T : ℝ≥0} {v₁ v₂ I₁ I₂ : ℝ≥0 → Ω → H}
    (hv₁_prog : IsStronglyProgressiveOn ℱ T v₁)
    (hv₂_prog : IsStronglyProgressiveOn ℱ T v₂)
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (v₁ s ω)) I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (v₂ s ω)) I₂) :
    ∀ t ≤ T, ∫ ω, ‖I₁ t ω - I₂ t ω‖ ^ 2 ∂P =
      ∫ s in Icc (0 : ℝ) t, (∫ ω, ‖v₁ s.toNNReal ω - v₂ s.toNNReal ω‖ ^ 2 ∂P) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let hW_cyl : IsNormalCylindricalBrownian ℱ (fun _ : Unit ↦ W) P := hW
  let negOp : Ω → (H →L[ℝ] H) := fun _ ↦ -ContinuousLinearMap.id ℝ H
  have hneg := hI₂.indicator_Ioc_comp_left hW_cyl (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
    (L := negOp) stronglyMeasurable_const zero_le_one
    (fun _ ↦ by dsimp only [negOp]; rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
  have hsum := hI₁.wAdd hW_cyl hneg
  have hdiff_int : IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (v₁ s ω - v₂ s ω))
      (fun t ω ↦ I₁ t ω + negOp ω (I₂ (min (max t 0) T) ω - I₂ 0 ω)) := by
    refine hsum.congr_integrand_ae
      ((hv₁_prog.sub hv₂_prog).comp_continuous continuous_scalarNoiseOp)
      (fun s _ ω ↦ isHilbertSchmidt_scalarNoiseOp _) (Eventually.of_forall fun ω ↦ ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ))))]
      with s hs hne
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
    have hmem : s.toNNReal ∈ Ioc 0 T :=
      ⟨Real.toNNReal_pos.mpr hs_pos, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    simp only [hmem, ↓reduceIte, negOp]
    ext; simp [scalarNoiseOp_def, sub_eq_add_neg]
  intro t ht
  have heq_t : ∀ ω, I₁ t ω + negOp ω (I₂ (min (max t 0) T) ω - I₂ 0 ω) = I₁ t ω - I₂ t ω :=
    fun ω ↦ by simp [negOp, min_eq_left ht, hI₂.eval_zero ω, sub_eq_add_neg]
  have hiso := (ito_isometry_of_isCylindricalHSWienerIntegral_scalarNoiseOp hW
    (hv₁_prog.sub hv₂_prog) hdiff_int).2 t ht
  simp_rw [heq_t] at hiso
  exact hiso

theorem wienerIntegral_increment_isometry [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P) {T t₁ t₂ : ℝ≥0} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    {v I : ℝ≥0 → Ω → H} (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hI : IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (v s ω)) I)
    (hv_pt_int : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ‖v s.toNNReal ω‖ ^ 2) P)
    (hv_int : IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖v s.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) T)) :
    ∫ ω, ‖I t₂ ω - I t₁ ω‖ ^ 2 ∂P ≤
      ∫ s in Icc (t₁ : ℝ) t₂, (∫ ω, ‖v s.toNNReal ω‖ ^ 2 ∂P) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let hW_cyl : IsNormalCylindricalBrownian ℱ (fun _ : Unit ↦ W) P := hW
  let idOp : Ω → (H →L[ℝ] H) := fun _ ↦ ContinuousLinearMap.id ℝ H
  have hinc := hI.indicator_Ioc_comp_left hW_cyl ht₁₂ ht₂
    (L := idOp) stronglyMeasurable_const zero_le_one (fun _ ↦ ContinuousLinearMap.norm_id_le)
  let vInc : ℝ≥0 → Ω → H := fun s ω ↦ if s ∈ Ioc t₁ t₂ then v s ω else 0
  have hvInc_prog : IsStronglyProgressiveOn ℱ T vInc := by
    intro t ht
    let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
    have hset : @MeasurableSet (Iic t × Ω) mP {p : Iic t × Ω | p.1.1 ∈ Ioc t₁ t₂} :=
      measurableSet_Ioc.preimage (measurable_subtype_coe.comp (@measurable_fst (Iic t) Ω _ (ℱ t)))
    have heq : (fun p : Iic t × Ω ↦ vInc p.1 p.2) =
        {p : Iic t × Ω | p.1.1 ∈ Ioc t₁ t₂}.indicator (fun p ↦ v p.1 p.2) := by
      ext p
      by_cases hs : p.1.1 ∈ Ioc t₁ t₂
      · simp only [vInc, hs, ↓reduceIte,
          indicator_of_mem (show p ∈ {q : Iic t × Ω | q.1.1 ∈ Ioc t₁ t₂} from hs)]
      · simp only [vInc, hs, ↓reduceIte,
          indicator_of_notMem (show p ∉ {q : Iic t × Ω | q.1.1 ∈ Ioc t₁ t₂} from hs)]
    rw [heq]; exact (hv_prog t ht).indicator hset
  have hinc_sc : IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (vInc s ω))
      (fun t ω ↦ idOp ω (I (min (max t t₁) t₂) ω - I t₁ ω)) := by
    refine hinc.congr_integrand_ae (hvInc_prog.comp_continuous continuous_scalarNoiseOp)
      (fun s _ ω ↦ isHilbertSchmidt_scalarNoiseOp _) (Eventually.of_forall fun ω ↦ ?_)
    filter_upwards with s
    by_cases hs : s.toNNReal ∈ Ioc t₁ t₂
    · simp only [vInc, hs, ↓reduceIte, idOp, ContinuousLinearMap.id_comp]
    · simp only [vInc, hs, ↓reduceIte, scalarNoiseOp_zero]
  have hiso := (ito_isometry_of_isCylindricalHSWienerIntegral_scalarNoiseOp hW
    hvInc_prog hinc_sc).2 t₂ ht₂
  have heq_t₂ : ∀ ω, idOp ω (I (min (max t₂ t₁) t₂) ω - I t₁ ω) = I t₂ ω - I t₁ ω :=
    fun ω ↦ by simp [idOp, max_eq_left ht₁₂]
  simp_rw [heq_t₂] at hiso
  rw [hiso, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  conv_rhs =>
    rw [← inter_eq_right.mpr (Ioc_subset_Ioc_left t₁.coe_nonneg),
      ← setIntegral_indicator measurableSet_Ioc]
  have hsub1 : Ioc (0 : ℝ) t₂ ⊆ Icc (0 : ℝ) T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht₂))
  have hvInc_int : IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖vInc s.toNNReal ω‖ ^ 2 ∂P) (Ioc (0 : ℝ) t₂) := by
    have hsm_inc : AEStronglyMeasurable (fun s : ℝ ↦ ∫ ω, ‖vInc s.toNNReal ω‖ ^ 2 ∂P)
        (volume.restrict (Ioc (0 : ℝ) t₂)) := by
      have hsq : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖vInc s ω‖ ^ 2) :=
        fun r hr ↦ ((hvInc_prog r hr).norm).pow 2
      have h1 : AEStronglyMeasurable
          (fun s : ℝ ↦ ∫ ω, Set.indicator (Icc (0 : ℝ) T)
            (fun r ↦ ‖vInc r.toNNReal ω‖ ^ 2) s ∂P)
          (volume.restrict (Ioc (0 : ℝ) t₂)) :=
        ((hsq.stronglyMeasurable_indicator_Icc.integral_prod_right'
          (ν := P)).aestronglyMeasurable).restrict
      exact h1.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Set.indicator_of_mem (hsub1 hs)]))
    refine (hv_int.mono_set hsub1).mono' hsm_inc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hv_pt_int s (hsub1 hs)) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [vInc]; split_ifs <;> simp
  refine setIntegral_mono_on hvInc_int
    ((hv_int.mono_set hsub1).indicator measurableSet_Ioc) measurableSet_Ioc fun s _ ↦ ?_
  by_cases hm : s ∈ Ioc (t₁ : ℝ) t₂
  · have hm' : s.toNNReal ∈ Ioc t₁ t₂ :=
      ⟨Real.lt_toNNReal_iff_coe_lt.mpr hm.1, Real.toNNReal_le_iff_le_coe.mpr hm.2⟩
    dsimp only [vInc]
    split_ifs; simp [hm]
  · have hm' : s.toNNReal ∉ Ioc t₁ t₂ := fun h ↦ hm
      ⟨Real.lt_toNNReal_iff_coe_lt.mp h.1, Real.toNNReal_le_iff_le_coe.mp h.2⟩
    dsimp only [vInc]
    split_ifs; simp [hm]

private lemma exists_exp_weight_sub_rpow_le {β T C : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ∃ lam > 0, ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s : ℝ ↦ (t - s) ^ (β - 1) * Real.exp (lam * s)) (Ioo 0 t) ∧
      C * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Real.exp (lam * s) ≤
        (1 / 2 : ℝ) * Real.exp (lam * t) := by
  have hkern_int (a b t : ℝ) (hab : a ≤ b) (_ : b ≤ t) :
      IntegrableOn (fun s : ℝ ↦ (t - s) ^ (β - 1)) (Ioo a b) ∧
      (∫ s in Ioo a b, (t - s) ^ (β - 1)) = ((t - a) ^ β - (t - b) ^ β) / β := by
    rcases hab.eq_or_lt with rfl | hab_lt
    · simp
    · have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume (t - b) (t - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β - 1)) volume a b := by
        simpa using (h0.comp_sub_left t).symm
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab_lt.le).mp h1, ?_⟩
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab_lt.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) t,
        integral_rpow (Or.inl (by linarith)), show β - 1 + 1 = β by ring]
  have hprod_int (lam t : ℝ) (ht : 0 ≤ t) :
      IntegrableOn (fun s : ℝ ↦ (t - s) ^ (β - 1) * Real.exp (lam * s)) (Ioo 0 t) := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · obtain ⟨hk, _⟩ := hkern_int 0 t t ht le_rfl
      refine (hk.const_mul (Real.exp (max lam 0 * t))).mono'
        (hk.aestronglyMeasurable.mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.exp_pos _).le), mul_comm (Real.exp (max lam 0 * t))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        calc lam * s ≤ max lam 0 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1.le
          _ ≤ max lam 0 * t := mul_le_mul_of_nonneg_left hs.2.le (le_max_right _ _)))
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  rcases hC.eq_or_lt with rfl | hC_pos
  · refine ⟨1, zero_lt_one, fun t ht ↦ ⟨hprod_int 1 t ht.1, ?_⟩⟩
    simp only [zero_mul, one_mul]
    exact mul_nonneg (by norm_num) (Real.exp_pos t).le
  · rcases hT.eq_or_lt with rfl | hT_pos
    · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
      simp
    · let δ : ℝ := min T ((β / (4 * C)) ^ (1 / β))
      have hδ_pos : 0 < δ := lt_min hT_pos (Real.rpow_pos_of_pos (by positivity) _)
      have hδ_le_T : δ ≤ T := min_le_left _ _
      have hδ_pow : δ ^ β ≤ β / (4 * C) := by
        have h1 := Real.rpow_le_rpow hδ_pos.le (min_le_right T ((β / (4 * C)) ^ (1 / β))) hβ.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at h1
      let A : ℝ := 4 * C * T ^ β / β
      have hA_pos : 0 < A := by positivity
      let lam : ℝ := (Real.log (A + 1) + 1) / δ
      have hlam_pos : 0 < lam :=
        div_pos (by linarith [Real.log_pos (by linarith : 1 < A + 1)]) hδ_pos
      have hexp_neg : A * Real.exp (-lam * δ) ≤ 1 := by
        have hld : lam * δ = Real.log (A + 1) + 1 := div_mul_cancel₀ _ hδ_pos.ne'
        rw [show -lam * δ = -(lam * δ) by ring, hld, Real.exp_neg, Real.exp_add,
          Real.exp_log (by positivity)]
        have hge : A ≤ (A + 1) * Real.exp 1 := by
          nlinarith [Real.add_one_le_exp (1 : ℝ)]
        rw [mul_inv_le_iff₀ (by positivity)]
        linarith
      refine ⟨lam, hlam_pos, fun t ht ↦ ⟨hprod_int lam t ht.1, ?_⟩⟩
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      · rcases le_or_gt t δ with ht_le_δ | hδ_lt_t
        · obtain ⟨hk, hk_val⟩ := hkern_int 0 t t ht_pos.le le_rfl
          rw [sub_zero, sub_self, Real.zero_rpow hβ.ne', sub_zero] at hk_val
          have hmono := setIntegral_mono_on (hprod_int lam t ht_pos.le)
            (hk.const_mul (Real.exp (lam * t))) measurableSet_Ioo fun s hs ↦ by
            rw [mul_comm (Real.exp (lam * t))]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hlam_pos.le))
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          rw [integral_const_mul, hk_val] at hmono
          have htβ : t ^ β ≤ δ ^ β := Real.rpow_le_rpow ht_pos.le ht_le_δ hβ.le
          have hc1 : C * (t ^ β / β) ≤ 1 / 4 := by
            rw [← mul_div_assoc, div_le_iff₀ hβ]
            have h1 := mul_le_mul_of_nonneg_left (htβ.trans hδ_pow) hC_pos.le
            have h2 : C * (β / (4 * C)) = 1 / 4 * β := by field_simp [hC_pos.ne']
            linarith
          calc C * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Real.exp (lam * s)
              ≤ C * (Real.exp (lam * t) * (t ^ β / β)) :=
                mul_le_mul_of_nonneg_left hmono hC_pos.le
            _ = (C * (t ^ β / β)) * Real.exp (lam * t) := by ring
            _ ≤ (1 / 4 : ℝ) * Real.exp (lam * t) :=
                mul_le_mul_of_nonneg_right hc1 (Real.exp_pos _).le
            _ ≤ (1 / 2 : ℝ) * Real.exp (lam * t) := by linarith [Real.exp_pos (lam * t)]
        · let a : ℝ := t - δ
          have ha_pos : 0 < a := sub_pos.mpr hδ_lt_t
          have ha_lt_t : a < t := sub_lt_self t hδ_pos
          have hdisj : Disjoint (Ioo 0 a) (Ico a t) :=
            disjoint_iff_forall_ne.mpr (by rintro x hx y hy rfl; linarith [hx.2, hy.1])
          have hsplit : (∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Real.exp (lam * s)) =
              (∫ s in Ioo 0 a, (t - s) ^ (β - 1) * Real.exp (lam * s)) +
              (∫ s in Ico a t, (t - s) ^ (β - 1) * Real.exp (lam * s)) := by
            rw [← Ioo_union_Ico_eq_Ioo ha_pos ha_lt_t.le,
              setIntegral_union hdisj measurableSet_Ico
                ((hprod_int lam t ht_pos.le).mono_set (Ioo_subset_Ioo_right ha_lt_t.le))
                ((hprod_int lam t ht_pos.le).mono_set (Ico_subset_Ioo_left ha_pos))]
          rw [integral_Ico_eq_integral_Ioo] at hsplit
          obtain ⟨hk1, hk1_val⟩ := hkern_int 0 a t ha_pos.le ha_lt_t.le
          obtain ⟨hk2, hk2_val⟩ := hkern_int a t t ha_lt_t.le le_rfl
          have hk1_le : ∫ s in Ioo 0 a, (t - s) ^ (β - 1) ≤ T ^ β / β := by
            rw [hk1_val, sub_zero]
            exact div_le_div_of_nonneg_right
              ((sub_le_self _ (Real.rpow_nonneg (sub_pos.mpr ha_lt_t).le _)).trans
                (Real.rpow_le_rpow ht_pos.le ht.2 hβ.le)) hβ.le
          have hk2_eq : ∫ s in Ioo a t, (t - s) ^ (β - 1) = δ ^ β / β := by
            rw [hk2_val, sub_self, Real.zero_rpow hβ.ne', sub_zero]
            dsimp only [a]; rw [sub_sub_cancel]
          have hpart1 : C * ∫ s in Ioo 0 a, (t - s) ^ (β - 1) * Real.exp (lam * s) ≤
              (1 / 4 : ℝ) * Real.exp (lam * t) := by
            have hm1 := setIntegral_mono_on
              ((hprod_int lam t ht_pos.le).mono_set (Ioo_subset_Ioo_right ha_lt_t.le))
              (hk1.const_mul (Real.exp (lam * t) * Real.exp (-lam * δ))) measurableSet_Ioo
              fun s hs ↦ by
                rw [mul_comm (Real.exp (lam * t) * Real.exp (-lam * δ))]
                refine mul_le_mul_of_nonneg_left ?_
                  (Real.rpow_nonneg (sub_pos.mpr (hs.2.trans ha_lt_t)).le _)
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by
                  have := mul_le_mul_of_nonneg_left hs.2.le hlam_pos.le
                  dsimp only [a] at this; linarith)
            rw [integral_const_mul] at hm1
            calc C * ∫ s in Ioo 0 a, (t - s) ^ (β - 1) * Real.exp (lam * s)
                ≤ C * ((Real.exp (lam * t) * Real.exp (-lam * δ)) * (T ^ β / β)) :=
                  mul_le_mul_of_nonneg_left (hm1.trans
                    (mul_le_mul_of_nonneg_left hk1_le (by positivity))) hC_pos.le
              _ = (1 / 4 : ℝ) * (A * Real.exp (-lam * δ)) * Real.exp (lam * t) := by
                  dsimp only [A]; ring
              _ ≤ (1 / 4 : ℝ) * 1 * Real.exp (lam * t) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_neg (by norm_num)) (Real.exp_pos _).le
              _ = (1 / 4 : ℝ) * Real.exp (lam * t) := by ring
          have hpart2 : C * ∫ s in Ioo a t, (t - s) ^ (β - 1) * Real.exp (lam * s) ≤
              (1 / 4 : ℝ) * Real.exp (lam * t) := by
            have hm2 := setIntegral_mono_on
              ((hprod_int lam t ht_pos.le).mono_set (Ioo_subset_Ioo_left ha_pos.le))
              (hk2.const_mul (Real.exp (lam * t))) measurableSet_Ioo fun s hs ↦ by
                rw [mul_comm (Real.exp (lam * t))]
                exact mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hlam_pos.le))
                  (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            rw [integral_const_mul, hk2_eq] at hm2
            have hc2 : C * (δ ^ β / β) ≤ 1 / 4 := by
              rw [← mul_div_assoc, div_le_iff₀ hβ]
              have h1 := mul_le_mul_of_nonneg_left hδ_pow hC_pos.le
              have h2 : C * (β / (4 * C)) = 1 / 4 * β := by field_simp [hC_pos.ne']
              linarith
            calc C * ∫ s in Ioo a t, (t - s) ^ (β - 1) * Real.exp (lam * s)
                ≤ C * (Real.exp (lam * t) * (δ ^ β / β)) :=
                  mul_le_mul_of_nonneg_left hm2 hC_pos.le
              _ = (C * (δ ^ β / β)) * Real.exp (lam * t) := by ring
              _ ≤ (1 / 4 : ℝ) * Real.exp (lam * t) :=
                  mul_le_mul_of_nonneg_right hc2 (Real.exp_pos _).le
          rw [hsplit, mul_add]; linarith

/-- Progressive measurability and second-moment bounds for Carathéodory compositions along an
`IsL2ProgressiveOn` process. -/
theorem caratheodory_comp_moment_props
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {a b : ℝ}
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ} {y : ℝ≥0 → Ω → H}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (hy : IsL2ProgressiveOn ℱ P T y) :
    ∃ M ≥ 0,
      IsStronglyProgressiveOn ℱ T (fun s ω ↦ f (s : ℝ) (y s ω)) ∧
      IsStronglyProgressiveOn ℱ T (fun s ω ↦ σ (s : ℝ) (y s ω)) ∧
      (∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ‖f s (y s.toNNReal ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ ‖σ s (y s.toNNReal ω)‖ ^ 2) P ∧
        ∫ ω, ‖f s (y s.toNNReal ω)‖ ^ 2 ∂P ≤ M ∧
        ∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P ≤ M) ∧
      IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖f s (y s.toNNReal ω)‖ ^ 2 ∂P) (Icc (0 : ℝ) T) ∧
      IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P) (Icc (0 : ℝ) T) := by
  obtain ⟨My, hMy_nn, hMy⟩ := hy.exists_bounded_integral_norm_sq
  have ha_nn : 0 ≤ a := by have := hL_bd 0 ⟨le_rfl, T.coe_nonneg⟩ 0 le_rfl; linarith
  let b' : ℝ := max b 0
  have hb'_nn : 0 ≤ b' := le_max_right b 0
  let M : ℝ := a + b' * My
  have hM_nn : 0 ≤ M := by positivity
  have hf_prog := comp_caratheodory_isStronglyProgressiveOn hcara.1 hcara.2.2.1 hy.1
  have hσ_prog := comp_caratheodory_isStronglyProgressiveOn hcara.2.1 hcara.2.2.2 hy.1
  have hpt : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ‖f s (y s.toNNReal ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖σ s (y s.toNNReal ω)‖ ^ 2) P ∧
      ∫ ω, ‖f s (y s.toNNReal ω)‖ ^ 2 ∂P ≤ M ∧
      ∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P ≤ M := fun s hs ↦ by
    have hs_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨hf_int, hσ_int, hsum⟩ := hgrowth s hs (y s.toNNReal) (hy.2.1 s.toNNReal hs_le)
    have h1 : 0 ≤ ∫ ω, ‖f s (y s.toNNReal ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hu_nn : 0 ≤ ∫ ω, ‖y s.toNNReal ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hL_le := (hL_bd s hs _ hu_nn).2
    have hL_le' : L s (∫ ω, ‖y s.toNNReal ω‖ ^ 2 ∂P) ≤ M := by
      dsimp only [M]
      calc L s (∫ ω, ‖y s.toNNReal ω‖ ^ 2 ∂P)
          ≤ a + b * (∫ ω, ‖y s.toNNReal ω‖ ^ 2 ∂P) := hL_le
        _ ≤ a + b' * (∫ ω, ‖y s.toNNReal ω‖ ^ 2 ∂P) := by
            gcongr; exact le_max_left b 0
        _ ≤ a + b' * My := by gcongr; exact hMy s.toNNReal hs_le
    refine ⟨hf_int, hσ_int, ?_, ?_⟩ <;> linarith
  have mk_int {g : ℝ → H → H} (hg_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ g (s : ℝ) (y s ω)))
      (hg_bd : ∀ s ∈ Icc (0 : ℝ) T, ∫ ω, ‖g s (y s.toNNReal ω)‖ ^ 2 ∂P ≤ M) :
      IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖g s (y s.toNNReal ω)‖ ^ 2 ∂P) (Icc (0 : ℝ) T) := by
    have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖g (s : ℝ) (y s ω)‖ ^ 2) :=
      fun t ht ↦ ((hg_prog t ht).norm).pow 2
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ ∫ ω, ‖g s (y s.toNNReal ω)‖ ^ 2 ∂P)
        (volume.restrict (Icc (0 : ℝ) T)) := by
      have h1 : AEStronglyMeasurable
          (fun s : ℝ ↦ ∫ ω, Set.indicator (Icc (0 : ℝ) T)
            (fun r ↦ ‖g (r.toNNReal : ℝ) (y r.toNNReal ω)‖ ^ 2) s ∂P)
          (volume.restrict (Icc (0 : ℝ) T)) :=
        ((hsq_prog.stronglyMeasurable_indicator_Icc.integral_prod_right'
          (ν := P)).aestronglyMeasurable).restrict
      exact h1.congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Set.indicator_of_mem hs, Real.coe_toNNReal s hs.1]))
    refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' hsm
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hg_bd s hs
  refine ⟨M, hM_nn, hf_prog, hσ_prog, hpt,
    mk_int hf_prog (fun s hs ↦ (hpt s hs).2.2.1),
    mk_int hσ_prog (fun s hs ↦ (hpt s hs).2.2.2)⟩

/-- Product-space and pathwise Fubini integrability for squared norms of `IsStronglyProgressiveOn`
processes. -/
theorem prod_integrable_of_stronglyProgressiveOn
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {v : ℝ≥0 → Ω → H} (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_pt_int : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ‖v s.toNNReal ω‖ ^ 2) P)
    (hv_s_int : IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖v s.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) T)) :
    Integrable (fun p : ℝ × Ω ↦ ‖v p.1.toNNReal p.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖v s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖v s.toNNReal ω‖ ^ 2) P := by
  let μs : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  have _ : SigmaFinite μs := inferInstance
  have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖v s ω‖ ^ 2) :=
    fun t ht ↦ ((hv_prog t ht).norm).pow 2
  have hsm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ ‖v p.1.toNNReal p.2‖ ^ 2) (μs.prod P) := by
    refine hsq_prog.stronglyMeasurable_indicator_Icc.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    exact Set.indicator_of_mem hp (fun s : ℝ ↦ ‖v s.toNNReal p.2‖ ^ 2)
  have hprod : Integrable (fun p : ℝ × Ω ↦ ‖v p.1.toNNReal p.2‖ ^ 2) (μs.prod P) := by
    rw [integrable_prod_iff hsm]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hv_pt_int s hs, ?_⟩
    refine hv_s_int.congr (Eventually.of_forall fun s ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact (Real.norm_of_nonneg (sq_nonneg _)).symm
  obtain ⟨hae, hint⟩ := (integrable_prod_iff' hsm).mp hprod
  refine ⟨hprod, hae, hint.congr (Eventually.of_forall fun ω ↦ ?_)⟩
  exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ Real.norm_of_nonneg (sq_nonneg _)

end VolterraEstimates

section VolterraOperators

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem integral_mul_norm_sq_le_of_integrableOn {S : Set ℝ} {u : ℝ → ℝ} {v : ℝ → H}
    (hu_meas : AEStronglyMeasurable u (volume.restrict S))
    (hu_sq : IntegrableOn (fun s ↦ u s ^ 2) S)
    (hv_meas : AEStronglyMeasurable v (volume.restrict S))
    (hv_sq : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) S) :
    IntegrableOn (fun s ↦ u s • v s) S ∧
      ‖∫ s in S, u s • v s‖ ^ 2 ≤ (∫ s in S, u s ^ 2) * (∫ s in S, ‖v s‖ ^ 2) := by
  have hprod_bound (s : ℝ) : 2 * (|u s| * ‖v s‖) ≤ u s ^ 2 + ‖v s‖ ^ 2 := by
    nlinarith [sq_nonneg (|u s| - ‖v s‖), sq_abs (u s)]
  have hprod_int : IntegrableOn (fun s ↦ |u s| * ‖v s‖) S := by
    refine ((hu_sq.add hv_sq).const_mul (1 / 2)).mono' (hu_meas.norm.mul hv_meas.norm)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    dsimp only [Pi.add_apply]; linarith [hprod_bound s]
  have huv_int : IntegrableOn (fun s ↦ u s • v s) S := by
    refine hprod_int.mono' (hu_meas.smul hv_meas) (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  refine ⟨huv_int, ?_⟩
  let A : ℝ := ∫ s in S, u s ^ 2
  let B : ℝ := ∫ s in S, ‖v s‖ ^ 2
  let I : ℝ := ∫ s in S, |u s| * ‖v s‖
  have hA_nn : 0 ≤ A := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hI_nn : 0 ≤ I := setIntegral_nonneg_of_ae
    (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * I + B := fun r ↦ by
    have h1 : IntegrableOn (fun s ↦ (r * |u s| - ‖v s‖) ^ 2) S := by
      refine (((hu_sq.const_mul (r ^ 2)).sub (hprod_int.const_mul (2 * r))).add hv_sq).congr
        (Eventually.of_forall fun s ↦ ?_)
      dsimp only [Pi.add_apply, Pi.sub_apply]; nlinarith [sq_abs (u s)]
    have hnonneg : 0 ≤ ∫ s in S, (r * |u s| - ‖v s‖) ^ 2 :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hlin : (∫ s in S, (r * |u s| - ‖v s‖) ^ 2) = r ^ 2 * A - 2 * r * I + B := by
      have hc : (∫ s in S, (r * |u s| - ‖v s‖) ^ 2) =
          ∫ s in S, (r ^ 2 * u s ^ 2 - 2 * r * (|u s| * ‖v s‖) + ‖v s‖ ^ 2) :=
        integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; nlinarith [sq_abs (u s)])
      rw [hc, integral_add (f := fun s ↦ r ^ 2 * u s ^ 2 - 2 * r * (|u s| * ‖v s‖))
          (g := fun s ↦ ‖v s‖ ^ 2)
          ((hu_sq.const_mul (r ^ 2)).sub (hprod_int.const_mul (2 * r))) hv_sq,
        integral_sub (f := fun s ↦ r ^ 2 * u s ^ 2)
          (g := fun s ↦ 2 * r * (|u s| * ‖v s‖))
          (hu_sq.const_mul (r ^ 2)) (hprod_int.const_mul (2 * r)),
        integral_const_mul, integral_const_mul]
    linarith
  have hI2 : I ^ 2 ≤ A * B := by
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · rw [← hA0, zero_mul]
      have hI0 : I = 0 := by
        by_contra hne
        have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
        have hq := hquad ((B + 1) / (2 * I))
        rw [← hA0, mul_zero, zero_sub] at hq
        have hcancel : 2 * ((B + 1) / (2 * I)) * I = B + 1 := by field_simp [hI_pos.ne']
        linarith
      simp [hI0]
    · have hq := hquad (I / A)
      have hsimp : (I / A) ^ 2 * A - 2 * (I / A) * I + B = B - I ^ 2 / A := by
        field_simp [hA_pos.ne']; ring
      have hq' : I ^ 2 / A ≤ B := by linarith
      rwa [div_le_iff₀ hA_pos, mul_comm B A] at hq'
  have hnorm_le : ‖∫ s in S, u s • v s‖ ≤ I := by
    refine (norm_integral_le_of_norm_le hprod_int ?_).trans_eq rfl
    filter_upwards with s
    rw [norm_smul, Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hI2

/-- Mapping, $L^2(\Omega, H)$-continuity, adaptedness, and $L^2$ energy estimate for the
deterministic fractional Volterra drift operator `driftVolterra α f y` on $[0, T]$. -/
theorem driftVolterra_props
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {y : ℝ≥0 → Ω → H} (hy : IsL2ProgressiveOn ℱ P T y) :
    ∃ y_ae : ℝ≥0 → Ω → H,
      IsL2ProgressiveOn ℱ P T y_ae ∧
      (∀ t ≤ T, y_ae t =ᵐ[P] driftVolterra α f y t) ∧
      (∀ t ≤ T, Integrable (fun ω ↦ ‖driftVolterra α f y t ω‖ ^ 2) P ∧
        ∫ ω, ‖driftVolterra α f y t ω‖ ^ 2 ∂P ≤
          volterraKernelConst α T *
            ∫ s in Ioo (0 : ℝ) t, (∫ ω, ‖f s (y s.toNNReal ω)‖ ^ 2 ∂P)) := by
  obtain ⟨M, hM_nn, hf_prog, _, hpt, hf_s_int, _⟩ :=
    caratheodory_comp_moment_props hcara hgrowth hL_bd hy
  let g : ℝ≥0 → Ω → H := fun s ω ↦ f (s : ℝ) (y s ω)
  obtain ⟨hg_prod, hg_ae, hg_ω_int⟩ :=
    prod_integrable_of_stronglyProgressiveOn hf_prog
      (fun s hs ↦ by simpa only [Real.coe_toNNReal s hs.1] using (hpt s hs).1)
      (hf_s_int.congr_fun (fun s hs ↦ by dsimp only [g]; rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc)
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hmeas_slice (ω : Ω) :
      AEStronglyMeasurable (fun s : ℝ ↦ f s (y s.toNNReal ω))
        (volume.restrict (Icc (0 : ℝ) T)) := by
    have hsm : StronglyMeasurable
        (fun s : ℝ ↦ (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) :=
      (hf_prog.stronglyMeasurable_indicator_Icc).comp_measurable measurable_prodMk_right
    exact hsm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      dsimp only [g]; rw [Set.indicator_of_mem hs, Real.coe_toNNReal s hs.1])
  have hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (driftVolterra α f y t) := by
    intro t ht
    let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) t)
    let φ : ℝ × Ω → Iic t × Ω := fun p ↦ (⟨min p.1.toNNReal t, min_le_right _ _⟩, p.2)
    have hφ : @Measurable (ℝ × Ω) (Iic t × Ω) (Real.measurableSpace.prod (ℱ t))
        (Subtype.instMeasurableSpace.prod (ℱ t)) φ :=
      Measurable.prodMk
        (Measurable.subtype_mk
          ((Measurable.min measurable_real_toNNReal (measurable_const (a := t))).comp
            (@measurable_fst ℝ Ω Real.measurableSpace (ℱ t))))
        (@measurable_snd ℝ Ω Real.measurableSpace (ℱ t))
    let K : ℝ × Ω → H := fun p ↦
      ((Real.Gamma α)⁻¹ * ((t : ℝ) - p.1) ^ (α - 1)) •
        (fun q : Iic t × Ω ↦ g q.1 q.2) (φ p)
    have hK_sm : @StronglyMeasurable (ℝ × Ω) H _ (Real.measurableSpace.prod (ℱ t)) K := by
      have hsc : @Measurable (ℝ × Ω) ℝ (Real.measurableSpace.prod (ℱ t)) _
          (fun p ↦ (Real.Gamma α)⁻¹ * ((t : ℝ) - p.1) ^ (α - 1)) :=
        (measurable_const.mul ((measurable_const.sub measurable_id).pow_const (α - 1))).comp
          (@measurable_fst ℝ Ω Real.measurableSpace (ℱ t))
      exact hsc.stronglyMeasurable.smul ((hf_prog t ht).comp_measurable hφ)
    have hint_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s, K (s, ω) ∂μt) := by
      let _ : MeasurableSpace Ω := ℱ t
      exact StronglyMeasurable.integral_prod_right (ν := μt)
        (f := fun ω s ↦ K (s, ω)) (hK_sm.comp_measurable measurable_swap)
    have heq : (fun ω ↦ ∫ s, K (s, ω) ∂μt) = driftVolterra α f y t := by
      ext ω
      rw [driftVolterra_def, riemannLiouvilleIntegral_zero_base_eq, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hmin : min s.toNNReal t = s.toNNReal :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)
      dsimp only [K, φ, g]
      rw [hmin, Real.coe_toNNReal s hs.1.le, smul_smul]
    rwa [heq] at hint_sm
  have hg_ae' : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖f s (y s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T) :=
    hg_ae.mono fun ω hω ↦ hω.congr_fun
      (fun s hs ↦ by dsimp only; rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc
  have hg_ω_int' : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖f s (y s.toNNReal ω)‖ ^ 2) P :=
    hg_ω_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ by rw [Real.coe_toNNReal s hs.1])
  have hg_prod' : Integrable (fun p : ℝ × Ω ↦ ‖f p.1 (y p.1.toNNReal p.2)‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
    refine hg_prod.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    rw [Real.coe_toNNReal p.1 hp.1]
  have hbound : ∀ t ≤ T, Integrable (fun ω ↦ ‖driftVolterra α f y t ω‖ ^ 2) P ∧
      ∫ ω, ‖driftVolterra α f y t ω‖ ^ 2 ∂P ≤
        volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, (∫ ω, ‖f s (y s.toNNReal ω)‖ ^ 2 ∂P) := by
    intro t ht
    have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
    have hae_le : ∀ᵐ ω ∂P, ‖driftVolterra α f y t ω‖ ^ 2 ≤
        volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, ‖f s (y s.toNNReal ω)‖ ^ 2 := by
      filter_upwards [hg_ae'] with ω hω
      exact (norm_riemannLiouvilleIntegral_sq_le hα ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
        ((hmeas_slice ω).mono_set hsub) (hω.mono_set hsub)).2
    have hrhs_int : Integrable
        (fun ω ↦ volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, ‖f s (y s.toNNReal ω)‖ ^ 2) P := by
      have hsm_r : AEStronglyMeasurable
          (fun ω ↦ ∫ s in Ioo (0 : ℝ) t, ‖f s (y s.toNNReal ω)‖ ^ 2) P := by
        have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖g s ω‖ ^ 2) :=
          fun r hr ↦ ((hf_prog r hr).norm).pow 2
        have h1 : StronglyMeasurable (fun p : Ω × ℝ ↦
            (Ioo (0 : ℝ) t).indicator (fun r ↦ ‖g r.toNNReal p.1‖ ^ 2) p.2) := by
          have heq_fn : (fun p : Ω × ℝ ↦
              (Ioo (0 : ℝ) t).indicator (fun r ↦ ‖g r.toNNReal p.1‖ ^ 2) p.2) =
              ((Prod.snd ⁻¹' Ioo (0 : ℝ) t).indicator
                (fun p : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator
                  (fun s ↦ ‖g s.toNNReal p.1‖ ^ 2) p.2)) := by
            ext p
            by_cases hp : p.2 ∈ Ioo (0 : ℝ) t
            · simp [hp, Set.indicator_of_mem (hsub hp)]
            · simp [hp]
          rw [heq_fn]
          exact (hsq_prog.stronglyMeasurable_indicator_Icc.comp_measurable
            measurable_swap).indicator (measurableSet_Ioo.preimage measurable_snd)
        refine (StronglyMeasurable.integral_prod_right (ν := volume)
          (f := fun ω s ↦ (Ioo (0 : ℝ) t).indicator (fun r ↦ ‖g r.toNNReal ω‖ ^ 2) s)
          h1).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [integral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [g]; rw [Real.coe_toNNReal s hs.1.le]
      refine (hg_ω_int'.const_mul (volterraKernelConst α T)).mono'
        (hsm_r.const_mul (volterraKernelConst α T)) (hg_ae'.mono fun ω hω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (volterraKernelConst_nonneg hα T.coe_nonneg)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hω
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub))
        (volterraKernelConst_nonneg hα T.coe_nonneg)
    have hlhs_int : Integrable (fun ω ↦ ‖driftVolterra α f y t ω‖ ^ 2) P :=
      hrhs_int.mono' ((hadapt t ht).mono (ℱ.le t) |>.aestronglyMeasurable.norm.pow 2)
        (hae_le.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    have hprod_sub : Integrable (fun p : ℝ × Ω ↦ ‖f p.1 (y p.1.toNNReal p.2)‖ ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) t)).prod P) :=
      hg_prod'.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    refine ⟨hlhs_int, (integral_mono_ae hlhs_int hrhs_int hae_le).trans_eq ?_⟩
    rw [integral_const_mul,
      (integral_integral_swap (f := fun s ω ↦ ‖f s (y s.toNNReal ω)‖ ^ 2) hprod_sub).symm]
  have hcont : ∀ ε > 0, ∃ δ > 0, ∀ t₁ ≤ T, ∀ t₂ ≤ T, |(t₁ : ℝ) - (t₂ : ℝ)| < δ →
      ∫ ω, ‖driftVolterra α f y t₁ ω - driftVolterra α f y t₂ ω‖ ^ 2 ∂P < ε := by
    intro ε hε
    let K_const : ℝ := (Real.Gamma α ^ 2)⁻¹ * (M * (T : ℝ) + 1)
    have hK_pos : 0 < K_const := by positivity
    obtain ⟨δ, hδ, hkern_diff⟩ :=
      tendsto_kernel_diff_sq_integral hα T.coe_nonneg (ε / K_const) (div_pos hε hK_pos)
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hIoo_sub : Ioo (0 : ℝ) T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
    have hker_eq (t : ℝ≥0) (ht : t ≤ T) (ω : Ω)
        (hω : IntegrableOn (fun s ↦ ‖f s (y s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T)) :
        driftVolterra α f y t ω = (Real.Gamma α)⁻¹ •
          ∫ s in Ioo (0 : ℝ) T, volterraKernel α (t : ℝ) s • f s (y s.toNNReal ω) := by
      rw [driftVolterra_def, riemannLiouvilleIntegral_zero_base_eq]
      congr 1
      have hsub_t : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T :=
        Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht)
      have heq_ind : EqOn (fun s ↦ volterraKernel α (t : ℝ) s • f s (y s.toNNReal ω))
          ((Ioo (0 : ℝ) t).indicator fun s ↦ ((t : ℝ) - s) ^ (α - 1) • f s (y s.toNNReal ω))
          (Ioo (0 : ℝ) T) := fun s hs ↦ by
        by_cases hst : s < (t : ℝ)
        · have hm : s ∈ Ioo (0 : ℝ) t := ⟨hs.1, hst⟩
          simp [volterraKernel_def, hst, Set.indicator_of_mem hm]
        · have hm : s ∉ Ioo (0 : ℝ) t := fun h ↦ hst h.2
          simp [volterraKernel_def, hst, hm]
      rw [setIntegral_congr_fun measurableSet_Ioo heq_ind,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_t]
    have hae_diff : ∀ᵐ ω ∂P, ‖driftVolterra α f y t₁ ω - driftVolterra α f y t₂ ω‖ ^ 2 ≤
        (Real.Gamma α ^ 2)⁻¹ *
          (∫ s in Ioo (0 : ℝ) T, (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
          (∫ s in Ioo (0 : ℝ) T, ‖f s (y s.toNNReal ω)‖ ^ 2) := by
      filter_upwards [hg_ae'] with ω hω
      rw [hker_eq t₁ ht₁ ω hω, hker_eq t₂ ht₂ ω hω, ← smul_sub]
      have hint_ker : IntegrableOn
          (fun s ↦ (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2)
          (Ioo (0 : ℝ) T) := by
        refine (((integrableOn_volterraKernel_sq hα ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩).add
          (integrableOn_volterraKernel_sq hα
            ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩)).const_mul 2).mono'
          (((measurable_volterraKernel α t₁).sub (measurable_volterraKernel α t₂)).pow_const 2
            |>.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (volterraKernel α t₁ s + volterraKernel α t₂ s)]
      have hcs := integral_mul_norm_sq_le_of_integrableOn
        ((measurable_volterraKernel α t₁).sub (measurable_volterraKernel α t₂)
          |>.aestronglyMeasurable) hint_ker
        ((hmeas_slice ω).mono_set hIoo_sub) (hω.mono_set hIoo_sub)
      have hsub_int :
          (∫ s in Ioo (0 : ℝ) T, volterraKernel α (t₁ : ℝ) s • f s (y s.toNNReal ω)) -
          (∫ s in Ioo (0 : ℝ) T, volterraKernel α (t₂ : ℝ) s • f s (y s.toNNReal ω)) =
          ∫ s in Ioo (0 : ℝ) T,
            (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) • f s (y s.toNNReal ω) := by
        have hi1 := (integral_mul_norm_sq_le_of_integrableOn
          (measurable_volterraKernel α t₁).aestronglyMeasurable
          (integrableOn_volterraKernel_sq hα ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩)
          ((hmeas_slice ω).mono_set hIoo_sub) (hω.mono_set hIoo_sub)).1
        have hi2 := (integral_mul_norm_sq_le_of_integrableOn
          (measurable_volterraKernel α t₂).aestronglyMeasurable
          (integrableOn_volterraKernel_sq hα ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩)
          ((hmeas_slice ω).mono_set hIoo_sub) (hω.mono_set hIoo_sub)).1
        rw [← integral_sub hi1 hi2]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (sub_smul _ _ _).symm
      rw [hsub_int, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG_pos), mul_pow, inv_pow]
      calc (Real.Gamma α ^ 2)⁻¹ *
            ‖∫ s in Ioo (0 : ℝ) T,
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) •
                f s (y s.toNNReal ω)‖ ^ 2
          ≤ (Real.Gamma α ^ 2)⁻¹ *
              ((∫ s in Ioo (0 : ℝ) T,
                (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
               (∫ s in Ioo (0 : ℝ) T, ‖f s (y s.toNNReal ω)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs.2 (by positivity)
        _ = (Real.Gamma α ^ 2)⁻¹ *
              (∫ s in Ioo (0 : ℝ) T,
                (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
              (∫ s in Ioo (0 : ℝ) T, ‖f s (y s.toNNReal ω)‖ ^ 2) := by ring
    have hdiff_int :
        Integrable (fun ω ↦ ‖driftVolterra α f y t₁ ω - driftVolterra α f y t₂ ω‖ ^ 2) P := by
      refine (((hbound t₁ ht₁).1.add (hbound t₂ ht₂).1).const_mul 2).mono'
        ((((hadapt t₁ ht₁).mono (ℱ.le t₁)).sub
          ((hadapt t₂ ht₂).mono (ℱ.le t₂))).aestronglyMeasurable.norm.pow 2)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      have hsub_le := norm_sub_le (driftVolterra α f y t₁ ω) (driftVolterra α f y t₂ ω)
      nlinarith [sq_nonneg (‖driftVolterra α f y t₁ ω‖ - ‖driftVolterra α f y t₂ ω‖),
        norm_nonneg (driftVolterra α f y t₁ ω - driftVolterra α f y t₂ ω), hsub_le]
    let D : ℝ := ∫ s in Ioo (0 : ℝ) T,
      (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2
    have hD_lt : D < ε / K_const :=
      hkern_diff (t₁ : ℝ) ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩
        (t₂ : ℝ) ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩ hdist
    have hD_nn : 0 ≤ D := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hprod_oo : Integrable (fun p : ℝ × Ω ↦ ‖f p.1 (y p.1.toNNReal p.2)‖ ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) T)).prod P) :=
      hg_prod'.mono_measure (Measure.prod_mono (Measure.restrict_mono hIoo_sub le_rfl) le_rfl)
    have hω_oo_int : Integrable (fun ω ↦ ∫ s in Ioo (0 : ℝ) T, ‖f s (y s.toNNReal ω)‖ ^ 2) P := by
      refine ((integrable_prod_iff' hprod_oo.aestronglyMeasurable).mp hprod_oo).2.congr
        (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ Real.norm_of_nonneg (sq_nonneg _)
    have hswap_oo :=
      (integral_integral_swap (f := fun s ω ↦ ‖f s (y s.toNNReal ω)‖ ^ 2) hprod_oo).symm
    have h1_oo : (∫ s in Ioo (0 : ℝ) T, ∫ ω, ‖f s (y s.toNNReal ω)‖ ^ 2 ∂P) ≤
        ∫ _ in Ioo (0 : ℝ) T, M :=
      setIntegral_mono_on (hf_s_int.mono_set hIoo_sub)
        (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs ↦
          (hpt s (hIoo_sub hs)).2.2.1
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le T.coe_nonneg, sub_zero,
      mul_comm] at h1_oo
    have hB_le :
        (∫ ω, (∫ s in Ioo (0 : ℝ) T, ‖f s (y s.toNNReal ω)‖ ^ 2) ∂P) ≤ M * (T : ℝ) + 1 := by
      rw [hswap_oo]; linarith
    have hm := integral_mono_ae hdiff_int (hω_oo_int.const_mul ((Real.Gamma α ^ 2)⁻¹ * D)) hae_diff
    rw [integral_const_mul] at hm
    calc ∫ ω, ‖driftVolterra α f y t₁ ω - driftVolterra α f y t₂ ω‖ ^ 2 ∂P
        ≤ ((Real.Gamma α ^ 2)⁻¹ * D) *
            (∫ ω, (∫ s in Ioo (0 : ℝ) T, ‖f s (y s.toNNReal ω)‖ ^ 2) ∂P) := hm
      _ ≤ ((Real.Gamma α ^ 2)⁻¹ * D) * (M * (T : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = D * K_const := by dsimp only [K_const]; ring
      _ < (ε / K_const) * K_const := mul_lt_mul_of_pos_right hD_lt hK_pos
      _ = ε := div_mul_cancel₀ ε hK_pos.ne'
  have hmem : ∀ t ≤ T, MemLp (driftVolterra α f y t) 2 P := fun t ht ↦
    memLp_two_iff_integrable_sq_norm
      ((hadapt t ht).mono (ℱ.le t) |>.aestronglyMeasurable) |>.mpr (hbound t ht).1
  obtain ⟨y_ae, hy_ae_prog, hy_ae_eq⟩ :=
    exists_isStronglyProgressiveOn_ae_eq_of_l2Continuous (T := T) hadapt hmem hcont
  exact ⟨y_ae, hy_ae_prog, hy_ae_eq, hbound⟩

/-- Existence, $L^2(\Omega, H)$-continuity, adaptedness, and exact Itô-isometry energy formula for
the stochastic fractional Volterra diffusion operator $G_2(y)(t) = I_t(t)$ on $[0, T]$. -/
theorem exists_noiseVolterra_props
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {y : ℝ≥0 → Ω → H} (hy : IsL2ProgressiveOn ℱ P T y) :
    ∃ (I : ℝ≥0 → ℝ≥0 → Ω → H) (z : ℝ≥0 → Ω → H),
      (∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
        (fun s ω ↦ scalarNoiseOp (volterraDiffusionIntegrand α σ y t s ω)) (I t)) ∧
      IsL2ProgressiveOn ℱ P T z ∧
      (∀ t ≤ T, z t =ᵐ[P] I t t) ∧
      (∀ t ≤ T, Integrable (fun ω ↦ ‖I t t ω‖ ^ 2) P ∧
        ∫ ω, ‖I t t ω‖ ^ 2 ∂P =
          (Real.Gamma α ^ 2)⁻¹ *
            ∫ s in Ioo (0 : ℝ) t,
              ((t : ℝ) - s) ^ (2 * α - 2) * (∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P)) := by
  classical
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨M, hM_nn, _, hσ_prog, hpt, _, hσ_s_int⟩ :=
    caratheodory_comp_moment_props hcara hgrowth hL_bd hy
  let g : ℝ≥0 → Ω → H := fun s ω ↦ σ (s : ℝ) (y s ω)
  obtain ⟨hg_prod, _, _⟩ :=
    prod_integrable_of_stronglyProgressiveOn hσ_prog
      (fun s hs ↦ by simpa only [Real.coe_toNNReal s hs.1] using (hpt s hs).2.1)
      (hσ_s_int.congr_fun (fun s hs ↦ by dsimp only [g]; rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc)
  have hg_prod' : Integrable (fun p : ℝ × Ω ↦ ‖σ p.1 (y p.1.toNNReal p.2)‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
    refine hg_prod.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    rw [Real.coe_toNNReal p.1 hp.1]
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  let v : ℝ≥0 → ℝ≥0 → Ω → H := fun t ↦ volterraDiffusionIntegrand α σ y t
  have hv_prog (t : ℝ≥0) : IsStronglyProgressiveOn ℱ T (v t) := by
    intro r hr
    let mP : MeasurableSpace (Iic r × Ω) := Subtype.instMeasurableSpace.prod (ℱ r)
    have hfst : @Measurable (Iic r × Ω) ℝ≥0 mP _ (fun p : Iic r × Ω ↦ p.1.val) :=
      measurable_subtype_coe.comp (@measurable_fst (Iic r) Ω _ (ℱ r))
    have hsc : @Measurable (Iic r × Ω) ℝ mP _
        (fun p ↦ if (p.1.val : ℝ) < (t : ℝ) then ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α
          else 0) :=
      Measurable.ite (MeasurableSet.preimage measurableSet_Iio
        (NNReal.continuous_coe.measurable.comp hfst))
        (((measurable_const.sub (NNReal.continuous_coe.measurable.comp hfst)).pow_const
          (α - 1)).div_const _)
        measurable_const
    have heq : (fun p : Iic r × Ω ↦ v t p.1 p.2) =
        fun p : Iic r × Ω ↦
          (if (p.1.val : ℝ) < (t : ℝ) then ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α
            else 0) • g p.1 p.2 := by
      ext p; simp [v, volterraDiffusionIntegrand_def, g]
    rw [heq]
    exact hsc.stronglyMeasurable.smul (hσ_prog r hr)
  let k : ℝ → ℝ → ℝ := fun t s ↦ (Real.Gamma α ^ 2)⁻¹ * (volterraKernel α t s) ^ 2
  have hk_meas (t : ℝ) : Measurable (k t) :=
    measurable_const.mul ((measurable_volterraKernel α t).pow_const 2)
  have hk_int {t : ℝ≥0} (ht : t ≤ T) : IntegrableOn (k (t : ℝ)) (Icc (0 : ℝ) T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (integrableOn_volterraKernel_sq hα
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩).const_mul _
  have hv_prod {t : ℝ≥0} (ht : t ≤ T) :
      Integrable (fun p : ℝ × Ω ↦ ‖v t p.1.toNNReal p.2‖ ^ 2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
    let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    have hmaj_asm : AEStronglyMeasurable
        (fun p : ℝ × Ω ↦ k (t : ℝ) p.1 * ‖σ p.1 (y p.1.toNNReal p.2)‖ ^ 2) (μT.prod P) :=
      ((hk_meas (t : ℝ)).comp measurable_fst).aestronglyMeasurable.mul hg_prod'.aestronglyMeasurable
    have hmaj_int : Integrable
        (fun p : ℝ × Ω ↦ k (t : ℝ) p.1 * ‖σ p.1 (y p.1.toNNReal p.2)‖ ^ 2) (μT.prod P) := by
      refine ⟨hmaj_asm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p ↦ mul_nonneg
        (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)),
        lintegral_prod _ hmaj_asm.aemeasurable.ennreal_ofReal]
      calc ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (k (t : ℝ) s * ‖σ s (y s.toNNReal ω)‖ ^ 2) ∂P) ∂μT
          ≤ ∫⁻ s, ENNReal.ofReal (k (t : ℝ) s) * ENNReal.ofReal M ∂μT := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            have h_of :
                (fun ω ↦ ENNReal.ofReal (k (t : ℝ) s * ‖σ s (y s.toNNReal ω)‖ ^ 2)) =
                fun ω ↦
                  ENNReal.ofReal (k (t : ℝ) s) * ENNReal.ofReal (‖σ s (y s.toNNReal ω)‖ ^ 2) := by
              ext ω
              exact ENNReal.ofReal_mul (mul_nonneg (by positivity) (sq_nonneg _))
            rw [h_of, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal (hpt s hs).2.1
                (Eventually.of_forall fun _ ↦ sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (hpt s hs).2.2.2) zero_le
        _ = (∫⁻ s, ENNReal.ofReal (k (t : ℝ) s) ∂μT) * ENNReal.ofReal M :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top
            (by
              have hk2 := (hk_int ht).2
              rwa [hasFiniteIntegral_iff_ofReal
                (Eventually.of_forall fun s ↦ mul_nonneg (by positivity) (sq_nonneg _))] at hk2)
            ENNReal.ofReal_lt_top
    have hv_asm : AEStronglyMeasurable
        (fun p : ℝ × Ω ↦ ‖v t p.1.toNNReal p.2‖ ^ 2) (μT.prod P) := by
      have hv_sp : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖v t s ω‖ ^ 2) :=
        fun r hr ↦ ((hv_prog t r hr).norm).pow 2
      refine hv_sp.stronglyMeasurable_indicator_Icc.aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
        with p hp
      exact Set.indicator_of_mem hp _
    refine hmaj_int.mono' hv_asm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcoe : (p.1.toNNReal : ℝ) = p.1 := Real.coe_toNNReal p.1 hp.1
    by_cases hst : p.1 < (t : ℝ)
    · have hst' : p.1.toNNReal < t := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
      simp only [v, volterraDiffusionIntegrand_def, hst', ↓reduceIte, k, volterraKernel_def, hst,
        norm_smul, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
      have hp : ((t : ℝ) - (p.1.toNNReal : ℝ)) ^ (α - 1) = ((t : ℝ) - p.1) ^ (α - 1) := by
        rw [hcoe]
      rw [hp, hcoe]; ring_nf; exact le_rfl
    · have hst' : ¬ (p.1.toNNReal < t) := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
      simp [v, volterraDiffusionIntegrand_def, hst', k, volterraKernel_def, hst]
  have hv_ae {t : ℝ≥0} (ht : t ≤ T) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖v t s.toNNReal ω‖ ^ 2) (Icc 0 T) :=
    ((integrable_prod_iff' (hv_prod ht).aestronglyMeasurable).mp (hv_prod ht)).1
  have hv_int {t : ℝ≥0} (ht : t ≤ T) :
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖v t s.toNNReal ω‖ ^ 2) P := by
    refine ((integrable_prod_iff' (hv_prod ht).aestronglyMeasurable).mp (hv_prod ht)).2.congr
      (Eventually.of_forall fun ω ↦ ?_)
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ Real.norm_of_nonneg (sq_nonneg _)
  have hv_pt_int {t : ℝ≥0} (_ : t ≤ T) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      Integrable (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) P := by
    have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    by_cases hst : s.toNNReal < t
    · have heq : (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) =
          fun ω ↦ (((t : ℝ) - s) ^ (α - 1) / Real.Gamma α) ^ 2 * ‖σ s (y s.toNNReal ω)‖ ^ 2 := by
        ext ω
        simp only [v, volterraDiffusionIntegrand_def, hst, ↓reduceIte, hcoe, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq]; exact (hpt s hs).2.1.const_mul _
    · have heq : (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp [v, volterraDiffusionIntegrand_def, hst]
      rw [heq]; exact integrable_zero Ω ℝ P
  have hv_s_int {t : ℝ≥0} (ht : t ≤ T) :
      IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖v t s.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) T) := by
    refine ((integrable_prod_iff (hv_prod ht).aestronglyMeasurable).mp (hv_prod ht)).2.congr
      (Eventually.of_forall fun s ↦ ?_)
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ Real.norm_of_nonneg (sq_nonneg _))
  have hex (t : ℝ≥0) (ht : t ≤ T) :
      ∃ It : ℝ≥0 → Ω → H,
        IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
          (fun s ω ↦ scalarNoiseOp (v t s ω)) It ∧
        Martingale It ℱ P ∧
        ∀ r ≤ T, ∫ ω, ‖It r ω‖ ^ 2 ∂P =
          ∫ s in Icc (0 : ℝ) r, (∫ ω, ‖v t s.toNNReal ω‖ ^ 2 ∂P) := by
    have hΦ_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ scalarNoiseOp (v t s ω)) :=
      (hv_prog t).comp_continuous continuous_scalarNoiseOp
    have hΦ_hs : ∀ s ≤ T, ∀ ω, (scalarNoiseOp (v t s ω)).IsHilbertSchmidt :=
      fun s _ ω ↦ isHilbertSchmidt_scalarNoiseOp _
    have hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ ↦ (scalarNoiseOp (v t s.toNNReal ω)).hilbertSchmidtNorm ^ 2) (Icc 0 T) := by
      simpa only [hilbertSchmidtNorm_scalarNoiseOp] using hv_ae ht
    have hΦ_int : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          (scalarNoiseOp (v t s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P := by
      simpa only [hilbertSchmidtNorm_scalarNoiseOp] using hv_int ht
    obtain ⟨It, hIt_wiener, hIt_mart, _, _⟩ :=
      ProbabilityTheory.IsNormalCylindricalBrownian.exists_isCylindricalHSWienerIntegral
        hW unitHilbertBasis T hΦ_prog hΦ_hs hΦ_ae hΦ_int
    obtain ⟨_, hiso_swapped⟩ :=
      ito_isometry_of_isCylindricalHSWienerIntegral_scalarNoiseOp hW (hv_prog t) hIt_wiener
    exact ⟨It, hIt_wiener, hIt_mart, hiso_swapped⟩
  let I : ℝ≥0 → ℝ≥0 → Ω → H := fun t ↦ if ht : t ≤ T then (hex t ht).choose else 0
  have hI_wiener (t : ℝ≥0) (ht : t ≤ T) :
      IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
        (fun s ω ↦ scalarNoiseOp (v t s ω)) (I t) := by
    simp only [I, ht, ↓reduceDIte]; exact (hex t ht).choose_spec.1
  have hI_mart (t : ℝ≥0) (ht : t ≤ T) : Martingale (I t) ℱ P := by
    simp only [I, ht, ↓reduceDIte]; exact (hex t ht).choose_spec.2.1
  have hI_iso (t : ℝ≥0) (ht : t ≤ T) (r : ℝ≥0) (hr : r ≤ T) :
      ∫ ω, ‖I t r ω‖ ^ 2 ∂P = ∫ s in Icc (0 : ℝ) r, (∫ ω, ‖v t s.toNNReal ω‖ ^ 2 ∂P) := by
    simp only [I, ht, ↓reduceDIte]; exact (hex t ht).choose_spec.2.2 r hr
  have hbound : ∀ t ≤ T, Integrable (fun ω ↦ ‖I t t ω‖ ^ 2) P ∧
      ∫ ω, ‖I t t ω‖ ^ 2 ∂P =
        (Real.Gamma α ^ 2)⁻¹ *
          ∫ s in Ioo (0 : ℝ) t,
            ((t : ℝ) - s) ^ (2 * α - 2) * (∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P) := by
    intro t ht
    refine ⟨((hI_wiener t ht).2.2.2.2.1.memLp_eval ht).norm.integrable_sq, ?_⟩
    rw [hI_iso t ht t ht, integral_Icc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hst : s.toNNReal < t := by rw [← NNReal.coe_lt_coe, hcoe]; exact hs.2
    have hpt_eq : (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) =
        fun ω ↦ ((Real.Gamma α ^ 2)⁻¹ * ((t : ℝ) - s) ^ (2 * α - 2)) *
          ‖σ s (y s.toNNReal ω)‖ ^ 2 := by
      ext ω
      simp only [v, volterraDiffusionIntegrand_def, hst, ↓reduceIte, hcoe, norm_smul,
        Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
      have hp : (((t : ℝ) - s) ^ (α - 1)) ^ 2 = ((t : ℝ) - s) ^ (2 * α - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs.2).le]; congr 1; ring
      rw [hp]; ring
    rw [hpt_eq, integral_const_mul]; ring
  have hI_diag_eq_T {t : ℝ≥0} (ht : t ≤ T) : I t t =ᵐ[P] I t T := by
    have hinc := wienerIntegral_increment_isometry hW ht le_rfl (hv_prog t) (hI_wiener t ht)
      (hv_pt_int ht) (hv_s_int ht)
    rw [integral_Icc_eq_integral_Ioo] at hinc
    have hzero_int : (∫ s in Ioo (t : ℝ) T, ∫ ω, ‖v t s.toNNReal ω‖ ^ 2 ∂P) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s (t.coe_nonneg.trans hs.1.le)
      have hnot : ¬ (s.toNNReal < t) := by rw [← NNReal.coe_lt_coe, hcoe]; exact hs.1.not_gt
      simp [v, volterraDiffusionIntegrand_def, hnot]
    rw [hzero_int] at hinc
    have hnonneg : 0 ≤ ∫ ω, ‖I t T ω - I t t ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have heq0 : ∫ ω, ‖I t T ω - I t t ω‖ ^ 2 ∂P = 0 := le_antisymm hinc hnonneg
    have hint_diff : Integrable (fun ω ↦ ‖I t T ω - I t t ω‖ ^ 2) P :=
      (((hI_wiener t ht).2.2.2.2.1.memLp_eval le_rfl).sub
        ((hI_wiener t ht).2.2.2.2.1.memLp_eval ht)).norm.integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_diff).mp heq0] with ω hω
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm
  have hcont : ∀ ε > 0, ∃ δ > 0, ∀ t₁ ≤ T, ∀ t₂ ≤ T, |(t₁ : ℝ) - (t₂ : ℝ)| < δ →
      ∫ ω, ‖I t₁ t₁ ω - I t₂ t₂ ω‖ ^ 2 ∂P < ε := by
    intro ε hε
    let K_const : ℝ := (Real.Gamma α ^ 2)⁻¹ * (M + 1)
    have hK_pos : 0 < K_const := by positivity
    obtain ⟨δ, hδ, hkern_diff⟩ :=
      tendsto_kernel_diff_sq_integral hα T.coe_nonneg (ε / K_const) (div_pos hε hK_pos)
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hae_sub : (fun ω ↦ ‖I t₁ t₁ ω - I t₂ t₂ ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖I t₁ T ω - I t₂ T ω‖ ^ 2 := by
      filter_upwards [hI_diag_eq_T ht₁, hI_diag_eq_T ht₂] with ω h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hae_sub,
      wienerIntegral_sub_isometry hW (hv_prog t₁) (hv_prog t₂)
        (hI_wiener t₁ ht₁) (hI_wiener t₂ ht₂) T le_rfl,
      integral_Icc_eq_integral_Ioo]
    have hint_diff_s : IntegrableOn
        (fun s : ℝ ↦ ∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P) (Ioo (0 : ℝ) T) := by
      have hmaj_cc : IntegrableOn
          (fun s : ℝ ↦ 2 * ((∫ ω, ‖v t₁ s.toNNReal ω‖ ^ 2 ∂P) +
            (∫ ω, ‖v t₂ s.toNNReal ω‖ ^ 2 ∂P))) (Icc (0 : ℝ) T) :=
        ((hv_s_int ht₁).add (hv_s_int ht₂)).const_mul 2
      refine (hmaj_cc.mono_set Ioo_subset_Icc_self).mono' ?_
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      · have hv12_prod :
            Integrable (fun p : ℝ × Ω ↦ ‖v t₁ p.1.toNNReal p.2 - v t₂ p.1.toNNReal p.2‖ ^ 2)
              ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
          refine (((hv_prod ht₁).add (hv_prod ht₂)).const_mul 2).mono' ?_
            (Eventually.of_forall fun p ↦ ?_)
          · have hsp : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖v t₁ s ω - v t₂ s ω‖ ^ 2) :=
              fun r hr ↦ (((hv_prog t₁ r hr).sub (hv_prog t₂ r hr)).norm).pow 2
            refine hsp.stronglyMeasurable_indicator_Icc.aestronglyMeasurable.congr ?_
            filter_upwards
              [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
              with p hp
            exact Set.indicator_of_mem hp _
          · rw [Real.norm_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]
            have hsub := norm_sub_le (v t₁ p.1.toNNReal p.2) (v t₂ p.1.toNNReal p.2)
            nlinarith [sq_nonneg (‖v t₁ p.1.toNNReal p.2‖ - ‖v t₂ p.1.toNNReal p.2‖),
              norm_nonneg (v t₁ p.1.toNNReal p.2 - v t₂ p.1.toNNReal p.2), hsub]
        have h12_on : IntegrableOn
            (fun r : ℝ ↦ ∫ ω, ‖v t₁ r.toNNReal ω - v t₂ r.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) T) :=
          ((integrable_prod_iff hv12_prod.aestronglyMeasurable).mp hv12_prod).2.congr
            (Eventually.of_forall fun r ↦ integral_congr_ae (Eventually.of_forall fun ω ↦
              Real.norm_of_nonneg (sq_nonneg _)))
        exact (h12_on.mono_set Ioo_subset_Icc_self).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hs' : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
        have hs_nn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs'.2
        have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs'.1
        rw [← integral_add (hv_pt_int ht₁ s hs') (hv_pt_int ht₂ s hs'), ← integral_const_mul]
        have hmk : @Measurable Ω (Iic s.toNNReal × Ω) (ℱ s.toNNReal)
            (Subtype.instMeasurableSpace.prod (ℱ s.toNNReal))
            (fun ω ↦ (⟨s.toNNReal, le_rfl⟩, ω)) :=
          Measurable.prodMk measurable_const (@measurable_id Ω (ℱ s.toNNReal))
        have hσ_sm : StronglyMeasurable[ℱ s.toNNReal] (fun ω ↦ σ s (y s.toNNReal ω)) := by
          simpa only [Function.comp_def, hcoe] using (hσ_prog s.toNNReal hs_nn).comp_measurable hmk
        have hv_sm (t : ℝ≥0) : StronglyMeasurable[ℱ s.toNNReal] (fun ω ↦ v t s.toNNReal ω) := by
          have heq : (fun ω ↦ v t s.toNNReal ω) =
              fun ω ↦
                (if s.toNNReal < t then ((t : ℝ) - s) ^ (α - 1) / Real.Gamma α else 0) •
                  σ s (y s.toNNReal ω) := by
            ext ω; simp [v, volterraDiffusionIntegrand_def, hcoe]
          rw [heq]; exact hσ_sm.const_smul _
        have hm1 : MemLp (fun ω ↦ v t₁ s.toNNReal ω) 2 P :=
          memLp_two_iff_integrable_sq_norm
            ((hv_sm t₁).mono (ℱ.le _) |>.aestronglyMeasurable) |>.mpr (hv_pt_int ht₁ s hs')
        have hm2 : MemLp (fun ω ↦ v t₂ s.toNNReal ω) 2 P :=
          memLp_two_iff_integrable_sq_norm
            ((hv_sm t₂).mono (ℱ.le _) |>.aestronglyMeasurable) |>.mpr (hv_pt_int ht₂ s hs')
        refine integral_mono (hm1.sub hm2).norm.integrable_sq
          (((hv_pt_int ht₁ s hs').add (hv_pt_int ht₂ s hs')).const_mul 2) fun ω ↦ ?_
        dsimp only [Pi.add_apply]
        have hsub := norm_sub_le (v t₁ s.toNNReal ω) (v t₂ s.toNNReal ω)
        nlinarith [sq_nonneg (‖v t₁ s.toNNReal ω‖ - ‖v t₂ s.toNNReal ω‖),
          norm_nonneg (v t₁ s.toNNReal ω - v t₂ s.toNNReal ω), hsub]
    have hint_rhs : IntegrableOn
        (fun s : ℝ ↦ K_const * (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2)
        (Ioo (0 : ℝ) T) := by
      refine (((integrableOn_volterraKernel_sq hα ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩).add
        (integrableOn_volterraKernel_sq hα
          ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩)).const_mul (2 * K_const)).mono'
        (((measurable_volterraKernel α t₁).sub (measurable_volterraKernel α t₂)).pow_const 2
          |>.aestronglyMeasurable.const_mul K_const)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hK_pos.le (sq_nonneg _))]
      dsimp only [Pi.add_apply]
      have hsq_le : (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 ≤
          2 * ((volterraKernel α (t₁ : ℝ) s) ^ 2 + (volterraKernel α (t₂ : ℝ) s) ^ 2) := by
        nlinarith [sq_nonneg (volterraKernel α (t₁ : ℝ) s + volterraKernel α (t₂ : ℝ) s)]
      calc K_const * (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2
          ≤ K_const *
              (2 * ((volterraKernel α (t₁ : ℝ) s) ^ 2 + (volterraKernel α (t₂ : ℝ) s) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_le hK_pos.le
        _ = 2 * K_const *
              ((volterraKernel α (t₁ : ℝ) s) ^ 2 + (volterraKernel α (t₂ : ℝ) s) ^ 2) := by ring
    have hmono : (∫ s in Ioo (0 : ℝ) T, ∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P) ≤
        ∫ s in Ioo (0 : ℝ) T,
          K_const * (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 := by
      refine setIntegral_mono_on hint_diff_s hint_rhs measurableSet_Ioo fun s hs ↦ ?_
      have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have hdiff_pt (ω : Ω) :
          v t₁ s.toNNReal ω - v t₂ s.toNNReal ω =
            ((Real.Gamma α)⁻¹ * (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s)) •
              σ s (y s.toNNReal ω) := by
        have h1 : v t₁ s.toNNReal ω =
            ((Real.Gamma α)⁻¹ * volterraKernel α (t₁ : ℝ) s) • σ s (y s.toNNReal ω) := by
          by_cases hst : s < (t₁ : ℝ)
          · have hst' : s.toNNReal < t₁ := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp only [v, volterraDiffusionIntegrand_def, hst', ↓reduceIte,
              volterraKernel_def, hst, hcoe]
            ring_nf
          · have hst' : ¬ (s.toNNReal < t₁) := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp [v, volterraDiffusionIntegrand_def, hst', volterraKernel_def, hst]
        have h2 : v t₂ s.toNNReal ω =
            ((Real.Gamma α)⁻¹ * volterraKernel α (t₂ : ℝ) s) • σ s (y s.toNNReal ω) := by
          by_cases hst : s < (t₂ : ℝ)
          · have hst' : s.toNNReal < t₂ := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp only [v, volterraDiffusionIntegrand_def, hst', ↓reduceIte,
              volterraKernel_def, hst, hcoe]
            ring_nf
          · have hst' : ¬ (s.toNNReal < t₂) := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp [v, volterraDiffusionIntegrand_def, hst', volterraKernel_def, hst]
        rw [h1, h2, ← sub_smul]; congr 1; ring
      have heq_int : (∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P) =
          ((Real.Gamma α ^ 2)⁻¹ *
            (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
          (∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P) := by
        have hfn : (fun ω ↦ ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2) =
            fun ω ↦ ((Real.Gamma α ^ 2)⁻¹ *
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
              ‖σ s (y s.toNNReal ω)‖ ^ 2 := by
          ext ω
          rw [hdiff_pt ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow]
        rw [hfn, integral_const_mul]
      rw [heq_int]
      have hM_le : ∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P ≤ M + 1 := by
        linarith [(hpt s (Ioo_subset_Icc_self hs)).2.2.2]
      calc ((Real.Gamma α ^ 2)⁻¹ *
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
            (∫ ω, ‖σ s (y s.toNNReal ω)‖ ^ 2 ∂P)
          ≤ ((Real.Gamma α ^ 2)⁻¹ *
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) * (M + 1) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = K_const * (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 := by
            dsimp only [K_const]; ring
    rw [integral_const_mul] at hmono
    have hD_lt := hkern_diff (t₁ : ℝ) ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩
      (t₂ : ℝ) ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩ hdist
    calc ∫ s in Ioo (0 : ℝ) T, ∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P
        ≤ K_const * ∫ s in Ioo (0 : ℝ) T,
            (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 := hmono
      _ < K_const * (ε / K_const) := mul_lt_mul_of_pos_left hD_lt hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (I t t) := fun t ht ↦ (hI_mart t ht).1 t
  have hmem : ∀ t ≤ T, MemLp (I t t) 2 P := fun t ht ↦
    memLp_two_iff_integrable_sq_norm
      ((hadapt t ht).mono (ℱ.le t) |>.aestronglyMeasurable) |>.mpr (hbound t ht).1
  obtain ⟨z, hz_prog, hz_eq⟩ :=
    exists_isStronglyProgressiveOn_ae_eq_of_l2Continuous (T := T) hadapt hmem hcont
  exact ⟨I, z, hI_wiener, hz_prog, hz_eq, hbound⟩

end VolterraOperators

end Papers.arxiv_1611_07618
