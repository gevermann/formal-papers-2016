module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty,
   "Further investigations on a question of Zhang and Lü", arXiv:1608.02228v2,
   https://arxiv.org/abs/1608.02228, DOI: https://doi.org/10.1515/aupcsm-2015-0008. Original
   paper copyright (c) 2016 Abhijit Banerjee, Bikash Chakraborty, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02228.Defs
public import Papers.arxiv_1608_02228.RationalDichotomy
public import Papers.arxiv_1608_02228.RationalSmallError
public import Papers.arxiv_1608_02228.SecondMainSmallError
public import Papers.arxiv_1608_02228.SharingCounting
public import Papers.arxiv_1608_02228.SharingDefs
public import Papers.arxiv_1608_02228.DiffPolynomials
public import Mathlib.Analysis.Calculus.LogDeriv

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Auxiliary Function `H` and Shared-Value Lemmas (Lemmas 2.11–2.14)

Formalizes the proximity small-error bound for `auxH F G`, the repaired pole bound of
Lemma 2.11, the unnumbered pole bound in the proof of Lemma 2.14 (`main.tex:275-276`),
Lemma 2.12, Lemma 2.13, and Lemma 2.14 from `main.tex` (`arXiv:1608.02228v2`).

## Formalization notes

Lemma 2.11 (`main.tex:249-254`) omits simple poles when `F` and `G` do not share `(∞, 0)` and
treats simple poles assuming shared poles; see `README.md`.
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_1608_02228

/-! ### Auxiliary Function `u_F` and `H` Proximity and Divisor Structure -/

private noncomputable def auxU (F : ℂ → ℂ) (z : ℂ) : ℂ := deriv F z / (F z - 1) ^ 2

private lemma meromorphic_auxU {F : ℂ → ℂ} (hF : Meromorphic F) : Meromorphic (auxU F) :=
  hF.deriv.fun_div ((hF.fun_sub (Meromorphic.const 1)).fun_pow)

private lemma meromorphicOrderAt_const_ne {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun _ : ℂ ↦ c) z = 0 := by simp [meromorphicOrderAt_const, hc]

private lemma valDivisor_coe_eq_max {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) {z : ℂ} {m : ℤ}
    (hm : meromorphicOrderAt (fun w ↦ f w - c) z = m) :
    valDivisor f (c : WithTop ℂ) z = max m 0 := by
  rw [valDivisor_coe, Function.locallyFinsuppWithin.posPart_apply,
    divisor_apply (hf.fun_sub (.const c)).meromorphicOn (mem_univ z), hm, WithTop.untop₀_coe,
    posPart_def]

private lemma valDivisor_zero_eq_max {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ} {m : ℤ}
    (hm : meromorphicOrderAt f z = m) : valDivisor f 0 z = max m 0 :=
  WithTop.coe_zero (α := ℂ) ▸ valDivisor_coe_eq_max hf 0 (by simpa using hm)

private lemma valDivisor_top_eq_max {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ} {m : ℤ}
    (hm : meromorphicOrderAt f z = m) : valDivisor f ⊤ z = max (-m) 0 := by
  rw [valDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
    divisor_apply hf.meromorphicOn (mem_univ z), hm, WithTop.untop₀_coe, negPart_def]

private lemma meromorphicOrderAt_affine {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (z : ℂ) :
    Meromorphic (fun w ↦ c₁ * F w + c₂) ∧ meromorphicOrderAt (fun w ↦ c₁ * F w + c₂) z ≠ ⊤ ∧
      (meromorphicOrderAt F z < 0 →
        meromorphicOrderAt (fun w ↦ c₁ * F w + c₂) z = meromorphicOrderAt F z) ∧
      (0 ≤ meromorphicOrderAt F z → 0 ≤ meromorphicOrderAt (fun w ↦ c₁ * F w + c₂) z) ∧
      (0 < meromorphicOrderAt F z → c₂ ≠ 0 →
        meromorphicOrderAt (fun w ↦ c₁ * F w + c₂) z = 0) := by
  have hAt : MeromorphicAt (fun w ↦ c₁ * F w) z :=
    (MeromorphicAt.const c₁ z).mul (hF.meromorphic z)
  have hLm := ((Meromorphic.const c₁).fun_mul hF.meromorphic).fun_add (.const c₂)
  have hcF : meromorphicOrderAt (fun w ↦ c₁ * F w) z = meromorphicOrderAt F z := by
    change meromorphicOrderAt ((fun _ ↦ c₁) * F) z = _
    rw [meromorphicOrderAt_mul (.const c₁ z) (hF.meromorphic z),
      meromorphicOrderAt_const_ne hc₁ z, zero_add]
  have hc₂ : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ c₂) z :=
    analyticAt_const.meromorphicOrderAt_nonneg
  refine ⟨hLm, fun ht ↦ hF.not_const ⟨-c₂ / c₁,
    (hLm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, ht⟩).mono fun _ hw ↦ by
      have : c₁ * F _ + c₂ = 0 := hw; field_simp [hc₁]; linear_combination this⟩,
    fun h ↦ (meromorphicOrderAt_add_eq_left_of_lt (.const c₂ z)
      (hcF.symm ▸ h.trans_le hc₂)).trans hcF,
    fun h ↦ (le_min (hcF ▸ h) hc₂).trans (meromorphicOrderAt_add hAt (.const c₂ z)),
    fun h h2 ↦ (meromorphicOrderAt_add_eq_right_of_lt hAt
      (by rw [meromorphicOrderAt_const_ne h2 z, hcF]; exact h)).trans
      (meromorphicOrderAt_const_ne h2 z)⟩

private lemma meromorphicOrderAt_auxU_eq {F : ℂ → ℂ} (hF : Meromorphic F) (z : ℂ) :
    meromorphicOrderAt (auxU F) z =
      meromorphicOrderAt (deriv F) z - 2 * meromorphicOrderAt (fun w ↦ F w - 1) z := by
  have h1 : MeromorphicAt (fun w ↦ F w - 1) z := (hF z).fun_sub (.const 1 z)
  change meromorphicOrderAt (deriv F / (fun w ↦ F w - 1) ^ 2) z = _
  rw [meromorphicOrderAt_div (hF.deriv z) (h1.pow 2), meromorphicOrderAt_pow h1, Nat.cast_ofNat]

private lemma meromorphicOrderAt_auxU_ne_top {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (z : ℂ) : meromorphicOrderAt (auxU F) z ≠ ⊤ := by
  rw [meromorphicOrderAt_auxU_eq hF.meromorphic z]
  lift meromorphicOrderAt (deriv F) z to ℤ using hF.meromorphicOrderAt_deriv_ne_top z with d
  lift meromorphicOrderAt (fun w ↦ F w - 1) z to ℤ using hF.meromorphicOrderAt_sub_ne_top 1 z
    with p; exact WithTop.coe_ne_top

private lemma auxH_eq_logDeriv_div {F G : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (hG : IsNonconstantMeromorphic G) :
    auxH F G =ᶠ[codiscrete ℂ] logDeriv (fun z ↦ auxU F z / auxU G z) := by
  have hld (H : ℂ → ℂ) (z : ℂ) (hHa : AnalyticAt ℂ H z) (h1 : H z - 1 ≠ 0) (hd : deriv H z ≠ 0) :
      logDeriv (auxU H) z = deriv (deriv H) z / deriv H z - 2 * deriv H z / (H z - 1) := by
    have hd1 := hHa.differentiableAt.fun_sub (differentiableAt_const (1 : ℂ))
    rw [logDeriv_apply]
    change deriv (fun w ↦ deriv H w / (H w - 1) ^ 2) z / (deriv H z / (H z - 1) ^ 2) = _
    rw [deriv_fun_div hHa.deriv.differentiableAt (hd1.fun_pow 2) (pow_ne_zero 2 h1),
      deriv_fun_pow hd1 2, deriv_sub_const]; simp; field_simp [h1, hd]
  filter_upwards [hF.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin,
    hG.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin, hF.eventually_sub_ne_zero 1,
    hG.eventually_sub_ne_zero 1,
    codiscrete_ne_zero_of_meromorphic hF.meromorphic.deriv hF.not_deriv_codiscrete_zero,
    codiscrete_ne_zero_of_meromorphic hG.meromorphic.deriv hG.not_deriv_codiscrete_zero] with
      z hFa hGa hFm1 hGm1 hdFz hdGz
  rw [auxH_apply, ← hld F z hFa hFm1 hdFz, ← hld G z hGa hGm1 hdGz]
  exact (logDeriv_fun_div (f := auxU F) (g := auxU G) z (div_ne_zero hdFz (pow_ne_zero 2 hFm1))
    (div_ne_zero hdGz (pow_ne_zero 2 hGm1)) (hFa.deriv.div ((hFa.sub analyticAt_const).pow 2)
    (pow_ne_zero 2 hFm1)).differentiableAt (hGa.deriv.div ((hGa.sub analyticAt_const).pow 2)
    (pow_ne_zero 2 hGm1)).differentiableAt).symm

private lemma valDivisor_auxH_top {F G : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (hG : IsNonconstantMeromorphic G) (z : ℂ) :
    valDivisor (auxH F G) ⊤ z =
      if meromorphicOrderAt (auxU F) z = meromorphicOrderAt (auxU G) z then 0 else 1 := by
  have hQ := (meromorphic_auxU hF.meromorphic).fun_div (meromorphic_auxU hG.meromorphic)
  lift meromorphicOrderAt (auxU F) z to ℤ using meromorphicOrderAt_auxU_ne_top hF z with mF hmF
  lift meromorphicOrderAt (auxU G) z to ℤ using meromorphicOrderAt_auxU_ne_top hG z with mG hmG
  have hord : meromorphicOrderAt (fun w ↦ auxU F w / auxU G w) z = ((mF - mG : ℤ) : _) := by
    change meromorphicOrderAt (auxU F / auxU G) z = _
    rw [meromorphicOrderAt_div (meromorphic_auxU hF.meromorphic z)
      (meromorphic_auxU hG.meromorphic z), ← hmF, ← hmG]; rfl
  rw [valDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
    divisor_apply (meromorphic_auxH hF.meromorphic hG.meromorphic).meromorphicOn (mem_univ z),
    meromorphicOrderAt_congr (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.1
      (auxH_eq_logDeriv_div hF hG) z)]
  split_ifs with hEq
  · have := WithTop.untop₀_nonneg.mpr (meromorphicOrderAt_logDeriv_nonneg (hQ z)
      (by rw [hord, (by exact_mod_cast hEq : mF = mG), sub_self, WithTop.coe_zero]))
    rw [negPart_def]; change max (-(meromorphicOrderAt (logDeriv _) z).untop₀) 0 = 0; omega
  · have hne : meromorphicOrderAt (fun w ↦ auxU F w / auxU G w) z ≠ 0 :=
      hord ▸ WithTop.coe_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hEq (by rw [h]))
    rw [meromorphicOrderAt_logDeriv_eq_neg_one hne (hord ▸ WithTop.coe_ne_top),
      show (-1 : WithTop ℤ) = ((-1 : ℤ) : _) from rfl, WithTop.untop₀_coe, negPart_def]; norm_num

private lemma meromorphicOrderAt_auxU_cases {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (z : ℂ) :
    (0 < valDivisor F ⊤ z ∧ valDivisor F 1 z = 0 ∧ valDivisor F 0 z = 0 ∧
      meromorphicOrderAt (auxU F) z = ((valDivisor F ⊤ z - 1 : ℤ) : WithTop ℤ)) ∨
    (0 < valDivisor F 1 z ∧ valDivisor F ⊤ z = 0 ∧ valDivisor F 0 z = 0 ∧
      meromorphicOrderAt (auxU F) z = ((-((valDivisor F 1 z + 1) : ℤ) : ℤ) : WithTop ℤ)) ∨
    (valDivisor F ⊤ z = 0 ∧ valDivisor F 1 z = 0 ∧
      meromorphicOrderAt (auxU F) z = ((valDivisor (deriv F) 0 z : ℤ) : WithTop ℤ) ∧
      (0 < valDivisor (deriv F) 0 z → 2 ≤ valDivisor F 0 z ∨ valDivisor F 0 z = 0)) := by
  have hAff := meromorphicOrderAt_affine hF (c₁ := 1) (c₂ := -1) one_ne_zero z
  lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with m₀ hm₀
  lift meromorphicOrderAt (fun w ↦ 1 * F w + (-1)) z to ℤ using hAff.2.1 with m₁ hm₁
  lift meromorphicOrderAt (deriv F) z to ℤ using hF.meromorphicOrderAt_deriv_ne_top z with md hmd
  have hm₁' : meromorphicOrderAt (fun w ↦ F w - 1) z = m₁ :=
    (show (fun w ↦ F w - 1) = fun w ↦ 1 * F w + (-1) from funext fun _ ↦ by ring) ▸ hm₁.symm
  have hv_t := valDivisor_top_eq_max hF.meromorphic hm₀.symm
  have hv_z := valDivisor_zero_eq_max hF.meromorphic hm₀.symm
  have hv_o : valDivisor F 1 z = max m₁ 0 :=
    WithTop.coe_one (α := ℂ) ▸ valDivisor_coe_eq_max hF.meromorphic 1 hm₁'
  have hv_d := valDivisor_zero_eq_max hF.meromorphic.deriv hmd.symm
  have hord : meromorphicOrderAt (auxU F) z = ((md - 2 * m₁ : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_auxU_eq hF.meromorphic z, ← hmd, hm₁']; rfl
  rcases lt_or_ge m₀ 0 with hneg | hnn
  · have := WithTop.coe_inj.mp (hAff.2.2.1 (WithTop.coe_lt_coe.mpr hneg))
    have := WithTop.coe_inj.mp (hmd.trans (meromorphicOrderAt_deriv_eq_sub_one
      (Int.cast_ne_zero.mpr hneg.ne) hm₀.symm))
    exact Or.inl ⟨by omega, by omega, by omega, by rw [hord, hv_t]; congr 1; omega⟩
  · rcases lt_or_ge 0 m₁ with hpos | hle
    · have : m₀ = 0 := by_contra fun h ↦ hpos.ne' (WithTop.coe_inj.mp
        (hAff.2.2.2.2 (WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hnn (Ne.symm h))) (by norm_num)))
      have := WithTop.coe_inj.mp (hmd.trans ((funext fun _ ↦ deriv_sub_const 1 :
        deriv (fun w ↦ F w - 1) = deriv F) ▸
        meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hpos.ne') hm₁'))
      exact Or.inr <| Or.inl ⟨by omega, by omega, by omega, by rw [hord, hv_o]; congr 1; omega⟩
    · have := WithTop.coe_le_coe.mp (hAff.2.2.2.1 (WithTop.coe_le_coe.mpr hnn))
      have hmd_nn : (0 : ℤ) ≤ md := WithTop.coe_le_coe.mp <|
        (show (0 : WithTop ℤ) ≤ meromorphicOrderAt (deriv F) z from by
          rw [← iteratedDeriv_one (f := F)]
          exact meromorphicOrderAt_iteratedDeriv_nonneg hF.meromorphic
            (by rw [← hm₀]; exact WithTop.coe_le_coe.mpr hnn) 1).trans_eq hmd.symm
      refine Or.inr <| Or.inr ⟨by omega, by omega, by rw [hord, hv_d]; congr 1; omega, fun h ↦ ?_⟩
      by_cases hm₀1 : m₀ = 1
      · have := WithTop.coe_inj.mp
          (hmd.trans (meromorphicOrderAt_deriv_eq_sub_one (by rw [hm₀1]; norm_num) hm₀.symm))
        omega
      · omega

private lemma logCounting_zero_le_characteristic_top {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    logCounting f 0 r ≤ characteristic f ⊤ r +
      max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have h1 : logCounting f 0 r ≤ characteristic f⁻¹ ⊤ r := by
    rw [← logCounting_inv]; exact le_add_of_nonneg_left (proximity_nonneg r)
  linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1]

private lemma small_of_nonneg_le {F : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h1 : ∀ᶠ r in atTop, 0 ≤ S₁ r) (hle : ∀ᶠ r in atTop, S₁ r ≤ S₂ r)
    (h2 : IsFiniteMeasureSmallError F S₂) : IsFiniteMeasureSmallError F S₁ :=
  h2.of_abs_le ((h1.and hle).mono fun _ ⟨h0, hl⟩ ↦ by
    rw [abs_of_nonneg h0]; exact hl.trans (le_abs_self _))

private lemma isFiniteMeasureSmallError_proximity_logDeriv_deriv_sub {F : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) :
    IsFiniteMeasureSmallError F (fun r ↦
      proximity (fun z ↦ logDeriv (deriv F) z - 2 * logDeriv (fun w ↦ F w - 1) z) ⊤ r) := by
  have hd_sm : IsFiniteMeasureSmallError F (fun r ↦ proximity (logDeriv (deriv F)) ⊤ r) := by
    by_cases hc : ∃ c : ℂ, deriv F =ᶠ[codiscrete ℂ] fun _ ↦ c
    · obtain ⟨c, hc⟩ := hc; refine (IsFiniteMeasureSmallError.zero F).congr_eventually
        ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ by
          dsimp only; rw [proximity_congr_codiscrete ((logDeriv_congr_codiscrete hc).mono
            fun _ hz ↦ by simpa using hz) (zero_lt_one.trans_le hr1).ne', proximity_const]; simp)
    · obtain ⟨E, hEm, hEs, hEt, hbd⟩ :=
        (isFiniteMeasureSmallError_def _ _).mp (isFiniteMeasureSmallError_proximity_logDeriv hF)
      refine (isFiniteMeasureSmallError_proximity_logDeriv ((isNonconstantMeromorphic_def _).mpr
        ⟨hF.meromorphic.deriv, hc⟩)).of_characteristic_le (C := 3) (by norm_num)
        ⟨E, hEm, hEs, hEt, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ), hbd 1 one_pos] with r hr1 hr_bd hrE
      linarith [characteristic_deriv_top_le_add_proximity_logDeriv hF.meromorphic hr1,
        (abs_le.mp (hr_bd hrE)).2]
  let F₁ : ℂ → ℂ := fun w ↦ F w - 1
  have hF₁ : IsNonconstantMeromorphic F₁ := (isNonconstantMeromorphic_def _).mpr
    ⟨hF.meromorphic.fun_sub (.const 1), fun ⟨c, hc⟩ ↦ hF.not_const
      ⟨c + 1, hc.mono fun _ hz ↦ eq_add_of_sub_eq hz⟩⟩
  have hF₁_ld : IsFiniteMeasureSmallError F (fun r ↦ proximity (logDeriv F₁) ⊤ r) := by
    refine (isFiniteMeasureSmallError_proximity_logDeriv hF₁).of_characteristic_le (C := 2)
      (by norm_num) ⟨∅, MeasurableSet.empty, empty_subset _, by simp, ?_⟩
    filter_upwards [hF.tendsto_characteristic_top_atTop.eventually_ge_atTop
      (log⁺ ‖(1 : ℂ)‖ + Real.log 2)] with r _ _
    linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      (a₀ := (1 : ℂ)) (r := r) hF.meromorphic)).1]
  refine small_of_nonneg_le (Eventually.of_forall fun _ ↦ proximity_nonneg _)
    ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ ?_) ((hd_sm.add hF₁_ld).add
      (IsFiniteMeasureSmallError.of_const hF (log⁺ ‖(-2 : ℂ)‖ + Real.log 2)))
  have hadd := proximity_add_top_le hF.meromorphic.deriv.logDeriv
    ((Meromorphic.const (-2 : ℂ)).fun_mul hF₁.meromorphic.logDeriv) r
  have hmul := proximity_mul_top_le (.const (-2 : ℂ)) hF₁.meromorphic.logDeriv r
  simp only [proximity_const, Pi.add_apply] at hmul hadd
  rw [show (logDeriv (deriv F) + fun i ↦ -2 * logDeriv F₁ i) =
    fun z ↦ logDeriv (deriv F) z - 2 * logDeriv F₁ z from funext fun _ ↦ by simp; ring] at hadd
  change proximity (fun i ↦ -2 * logDeriv F₁ i) ⊤ r ≤ _ at hmul; linarith

/-- Small-error bound for `m(r, ∞; H)` (`main.tex:261`). -/
theorem isFiniteMeasureSmallError_proximity_auxH {F G : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (hG : IsNonconstantMeromorphic G) :
    ∃ R₁ R₂ : ℝ → ℝ, IsFiniteMeasureSmallError F R₁ ∧ IsFiniteMeasureSmallError G R₂ ∧
      ∀ᶠ r in atTop, proximity (auxH F G) ⊤ r ≤ R₁ r + R₂ r := by
  let A (H : ℂ → ℂ) : ℂ → ℂ := fun z ↦ logDeriv (deriv H) z - 2 * logDeriv (fun w ↦ H w - 1) z
  have hm (H : ℂ → ℂ) (hH : Meromorphic H) : Meromorphic (A H) := hH.deriv.logDeriv.fun_sub
    ((Meromorphic.const 2).fun_mul (hH.fun_sub (.const 1)).logDeriv)
  refine ⟨fun r ↦ proximity (A F) ⊤ r, fun r ↦ proximity (A G) ⊤ r + Real.log 2,
    isFiniteMeasureSmallError_proximity_logDeriv_deriv_sub hF,
    (isFiniteMeasureSmallError_proximity_logDeriv_deriv_sub hG).add
      (IsFiniteMeasureSmallError.of_const hG (Real.log 2)), Eventually.of_forall fun r ↦ ?_⟩
  rw [show auxH F G = A F + (-A G) from funext fun z ↦ by
    simp only [Pi.add_apply, Pi.neg_apply, auxH_apply, A, logDeriv_apply,
      deriv_sub_const (1 : ℂ)]; ring]
  have hadd := proximity_add_top_le (hm F hF.meromorphic) (hm G hG.meromorphic).neg r
  simp only [Pi.add_apply, show proximity (-A G) ⊤ r = proximity (A G) ⊤ r by
    simp [proximity_top]] at hadd; linarith

/-- If `a` is a small function of a non-constant meromorphic `F`, then
`N̄(r, 0; a) + N̄(r, ∞; a)` is `IsFiniteMeasureSmallError F`. -/
theorem isFiniteMeasureSmallError_truncatedLogCounting_zero_add_top {F a : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (ha : IsSmallFunction F a) :
    IsFiniteMeasureSmallError F
      (fun r ↦ truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  set Ca : ℝ := max |Real.log ‖a 0‖| |Real.log ‖meromorphicTrailingCoeffAt a 0‖|
  refine small_of_nonneg_le ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr1 ↦
    add_nonneg (truncatedLogCounting_nonneg hr1) (truncatedLogCounting_nonneg hr1))
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_)
    ((ha.isFiniteMeasureSmallError.const_mul 2).add (IsFiniteMeasureSmallError.of_const hF Ca))
  have := (truncatedLogCounting_le (f := a) (a := (0 : WithTop ℂ)) hr1).trans
    (logCounting_zero_le_characteristic_top ha.meromorphic r)
  have := (truncatedLogCounting_le (f := a) (a := ⊤) hr1).trans
    (le_add_of_nonneg_left (proximity_nonneg (f := a) (a := ⊤) r))
  linarith [show characteristic a ⊤ r = proximity a ⊤ r + logCounting a ⊤ r from rfl]

/-! ### Repaired Lemma 2.11 and Unnumbered Pole Bound in Proof of Lemma 2.14 (`main.tex:275-276`) -/

private lemma logCounting_le_add_truncZeroTop {a : ℂ → ℂ} (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) (D₁ D₂ : Function.locallyFinsupp ℂ ℤ) {r : ℝ} (hr : 1 ≤ r)
    (h0 : ∀ z, meromorphicOrderAt a z = 0 → D₁ z ≤ D₂ z)
    (h1 : ∀ z, meromorphicOrderAt a z ≠ 0 → D₁ z ≤ D₂ z + 1) :
    D₁.logCounting r ≤
      D₂.logCounting r + (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  rw [← truncatedLogCounting_valDivisor a 0, ← truncatedLogCounting_valDivisor a ⊤,
    ← Pi.add_apply, ← map_add, ← Pi.add_apply, ← map_add]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp fun htop ↦
    ha0 (ha.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  have htz : (valDivisor a 0).truncate₁ z + (valDivisor a ⊤).truncate₁ z =
      if meromorphicOrderAt a z = 0 then 0 else 1 := by
    simp only [Function.locallyFinsuppWithin.truncate_apply, valDivisor_zero_eq_max ha hn.symm,
      valDivisor_top_eq_max ha hn.symm, ← hn]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by exact_mod_cast hn0)]; omega
  change D₁ z ≤ D₂ z + ((valDivisor a 0).truncate₁ z + (valDivisor a ⊤).truncate₁ z)
  rw [htz]; split_ifs with hza <;> [simpa using h0 z hza; exact h1 z hza]

private lemma auxH_top_le_of_pointwise {F G a : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (R : Function.locallyFinsupp ℂ ℤ) (hR_nn : ∀ z, 0 ≤ R z)
    (hR_pt : ∀ z, meromorphicOrderAt a z = 0 →
      (valDivisor F ⊤ z ≠ valDivisor G ⊤ z → 1 ≤ R z) ∧
      (valDivisor F 1 z ≠ valDivisor G 1 z → 1 ≤ R z)) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (auxH F G) ⊤ r ≤ reducedCountingGe F 0 2 r + reducedCountingGe G 0 2 r +
      reducedZeroDerivAvoid F {0, 1} r + reducedZeroDerivAvoid G {0, 1} r +
      R.logCounting r + (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  obtain ⟨D_F2, hD_F2, hF2⟩ := exists_divisor_reducedCountingGe_two F 0
  obtain ⟨D_G2, hD_G2, hG2⟩ := exists_divisor_reducedCountingGe_two G 0
  obtain ⟨D_ZF, hD_ZF, hZF⟩ := exists_divisor_reducedZeroDerivAvoid F {0, 1}
  obtain ⟨D_ZG, hD_ZG, hZG⟩ := exists_divisor_reducedZeroDerivAvoid G {0, 1}
  rw [← logCounting_valDivisor, hF2, hG2, hZF, hZG]; simp only [← Pi.add_apply, ← map_add]
  have hnn (z) : 0 ≤ D_F2 z ∧ 0 ≤ D_G2 z ∧ 0 ≤ D_ZF z ∧ 0 ≤ D_ZG z ∧ 0 ≤ R z := by
    simp only [hD_F2 z, hD_G2 z, hD_ZF z, hD_ZG z]
    refine ⟨?_, ?_, ?_, ?_, hR_nn z⟩ <;> split_ifs <;> norm_num
  have hreg {H : ℂ → ℂ} {D2 DZ : Function.locallyFinsupp ℂ ℤ} {z : ℂ}
      (hD2 : D2 z = if 2 ≤ valDivisor H 0 z then 1 else 0) (h1z : valDivisor H 1 z = 0)
      (hDZ : DZ z = if 0 < valDivisor (deriv H) 0 z ∧
        ∀ c ∈ ({0, 1} : Finset ℂ), valDivisor H (c : WithTop ℂ) z = 0 then 1 else 0)
      (hp : 0 < valDivisor (deriv H) 0 z)
      (hc : 0 < valDivisor (deriv H) 0 z → 2 ≤ valDivisor H 0 z ∨ valDivisor H 0 z = 0) :
      1 ≤ D2 z + DZ z := by
    rw [hD2, hDZ]; simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, WithTop.coe_zero, WithTop.coe_one]
    rcases hc hp with h2 | h0 <;> split_ifs <;> omega
  refine logCounting_le_add_truncZeroTop ha ha0 _ _ hr (fun z hza ↦ ?_) (fun z _ ↦ ?_)
  · obtain ⟨_, _, _, _, _⟩ := hnn z
    change valDivisor (auxH F G) ⊤ z ≤ D_F2 z + D_G2 z + D_ZF z + D_ZG z + R z
    rw [valDivisor_auxH_top hF hG z]; split_ifs with hNe; · omega
    have hp := hR_pt z hza
    rcases meromorphicOrderAt_auxU_cases hF z with hFt | hFo | hFr <;>
      rcases meromorphicOrderAt_auxU_cases hG z with hGt | hGo | hGr <;> first
      | (have := hp.1 (by omega); omega) | (have := hp.2 (by omega); omega)
      | (have := hp.1 fun h ↦ hNe (by rw [hFt.2.2.2, hGt.2.2.2, h]); omega)
      | (have := hp.2 fun h ↦ hNe (by rw [hFo.2.2.2, hGo.2.2.2, h]); omega)
      | (have := valDivisor_apply_nonneg (deriv F) 0 z
         have := valDivisor_apply_nonneg (deriv G) 0 z
         have : valDivisor (deriv F) 0 z ≠ valDivisor (deriv G) 0 z :=
           fun h ↦ hNe (by rw [hFr.2.2.1, hGr.2.2.1, h])
         rcases (by omega : 0 < valDivisor (deriv F) 0 z ∨ 0 < valDivisor (deriv G) 0 z)
           with h1 | h2 <;> [have := hreg (hD_F2 z) hFr.2.1 (hD_ZF z) h1 hFr.2.2.2;
             have := hreg (hD_G2 z) hGr.2.1 (hD_ZG z) h2 hGr.2.2.2] <;> omega)
  · obtain ⟨_, _, _, _, _⟩ := hnn z
    change valDivisor (auxH F G) ⊤ z ≤ D_F2 z + D_G2 z + D_ZF z + D_ZG z + R z + 1
    rw [valDivisor_auxH_top hF hG z]; split_ifs <;> omega

private lemma one_le_left_divisor_sum {F G : ℂ → ℂ} {a : WithTop ℂ} {z : ℂ}
    {D₁ D₂ : Function.locallyFinsupp ℂ ℤ}
    (h1 : D₁ z = if 1 ≤ valDivisor G a z ∧ valDivisor G a z < valDivisor F a z then 1 else 0)
    (h2 : D₂ z = if 1 ≤ valDivisor F a z ∧ valDivisor F a z < valDivisor G a z then 1 else 0)
    (hFa : 0 < valDivisor F a z) (hGa : 0 < valDivisor G a z)
    (hne : valDivisor F a z ≠ valDivisor G a z) : 1 ≤ D₁ z + D₂ z := by
  rw [h1, h2]; rcases lt_or_gt_of_ne hne with hlt | hlt <;> split_ifs <;> omega

private lemma trunc_top_nonneg (F : ℂ → ℂ) (z : ℂ) : 0 ≤ (valDivisor F ⊤).truncate₁ z := by
  rw [Function.locallyFinsuppWithin.truncate_apply]
  exact le_min (valDivisor_apply_nonneg F ⊤ z) zero_le_one

private lemma auxH_top_le_one_shared {F G a : ℂ → ℂ} {l : ℕ∞}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0})
    (P : Function.locallyFinsupp ℂ ℤ) (hP_nn : ∀ z, 0 ≤ P z)
    (hP_pt : ∀ z, meromorphicOrderAt a z = 0 → valDivisor F ⊤ z ≠ valDivisor G ⊤ z → 1 ≤ P z)
    {r : ℝ} (hr : 1 ≤ r) :
    logCounting (auxH F G) ⊤ r ≤ P.logCounting r + reducedCountingGe F 0 2 r +
      reducedCountingGe G 0 2 r + reducedZeroDerivAvoid F {0, 1} r +
      reducedZeroDerivAvoid G {0, 1} r + reducedCountingLeft F G 1 r +
      reducedCountingLeft G F 1 r +
      (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G 1
  obtain ⟨D_LG, hD_LG, hLG⟩ := exists_divisor_reducedCountingLeft G F 1
  have him := (sharesWeightedOn_zero_iff F G 1 _).mp (hFG.mono_weight bot_le)
  have hLF_nn (z) : 0 ≤ D_LF z := by rw [hD_LF z]; split_ifs <;> norm_num
  have hLG_nn (z) : 0 ≤ D_LG z := by rw [hD_LG z]; split_ifs <;> norm_num
  have hle := auxH_top_le_of_pointwise hF hG ha ha0 (P + D_LF + D_LG)
    (fun z ↦ add_nonneg (add_nonneg (hP_nn z) (hLF_nn z)) (hLG_nn z)) (fun z hza ↦ ⟨
      fun hne ↦ le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (hP_pt z hza hne) (hLF_nn z)) (hLG_nn z),
      fun hne ↦ by
        have := hP_nn z; have := valDivisor_apply_nonneg F 1 z
        have := valDivisor_apply_nonneg G 1 z; have := (him z hza).mp; have := (him z hza).mpr
        have := one_le_left_divisor_sum (hD_LF z) (hD_LG z) (by omega) (by omega) hne
        change 1 ≤ P z + D_LF z + D_LG z; linarith⟩) hr
  simp only [map_add, Pi.add_apply, ← hLF, ← hLG] at hle; linarith

/-- Repaired Lemma 2.11 (general form without pole sharing, `main.tex:249-254`): holds for all
`1 ≤ r` for any non-constant meromorphic `F, G` sharing `(1, l)` outside the zeros and poles
of `a`. -/
theorem logCounting_auxH_top_le_general {F G a : ℂ → ℂ} {l : ℕ∞}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0}) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (auxH F G) ⊤ r ≤
      truncatedLogCounting F ⊤ r + truncatedLogCounting G ⊤ r +
        reducedCountingGe F 0 2 r + reducedCountingGe G 0 2 r +
        reducedZeroDerivAvoid F {0, 1} r + reducedZeroDerivAvoid G {0, 1} r +
        reducedCountingLeft F G 1 r + reducedCountingLeft G F 1 r +
        (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  simpa only [map_add, Pi.add_apply, truncatedLogCounting_valDivisor] using
    auxH_top_le_one_shared hF hG ha ha0 hFG
      ((valDivisor F ⊤).truncate₁ + (valDivisor G ⊤).truncate₁)
      (fun z ↦ add_nonneg (trunc_top_nonneg F z) (trunc_top_nonneg G z)) (fun z _ _ ↦ by
        change 1 ≤ (valDivisor F ⊤).truncate₁ z + (valDivisor G ⊤).truncate₁ z
        simp only [Function.locallyFinsuppWithin.truncate_apply]
        have := valDivisor_apply_nonneg F ⊤ z; have := valDivisor_apply_nonneg G ⊤ z; omega) hr

/-- Repaired Lemma 2.11 when `F` and `G` also share `(∞, 0)` away from `a`
(`main.tex:273, 289, 348`). -/
theorem logCounting_auxH_top_le_of_shares_top {F G a : ℂ → ℂ} {l : ℕ∞}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0})
    (hFG_top : SharesWeightedOn F G ⊤ 0 {z | meromorphicOrderAt a z = 0})
    {r : ℝ} (hr : 1 ≤ r) :
    logCounting (auxH F G) ⊤ r ≤
      truncatedLogCounting F ⊤ r +
        reducedCountingGe F 0 2 r + reducedCountingGe G 0 2 r +
        reducedZeroDerivAvoid F {0, 1} r + reducedZeroDerivAvoid G {0, 1} r +
        reducedCountingLeft F G 1 r + reducedCountingLeft G F 1 r +
        (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  have him := (sharesWeightedOn_zero_iff F G ⊤ _).mp hFG_top
  simpa only [truncatedLogCounting_valDivisor] using
    auxH_top_le_one_shared hF hG ha ha0 hFG (valDivisor F ⊤).truncate₁ (trunc_top_nonneg F)
      (fun z hza _ ↦ by
        have := valDivisor_apply_nonneg F ⊤ z; have := valDivisor_apply_nonneg G ⊤ z
        have := (him z hza).mp; have := (him z hza).mpr
        rw [Function.locallyFinsuppWithin.truncate_apply]; omega) hr

/-- Unnumbered pole bound in the proof of Lemma 2.14 (`main.tex:275-276`): pole counting bound for
`auxH F G` when `F` and `G` share
`(1, ∞)` and `(∞, 0)` outside the zeros and poles of `a`. -/
theorem logCounting_auxH_top_le_of_shares_one_top_and_poles {F G a : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 ⊤ {z | meromorphicOrderAt a z = 0})
    (hFG_top : SharesWeightedOn F G ⊤ 0 {z | meromorphicOrderAt a z = 0})
    {r : ℝ} (hr : 1 ≤ r) :
    logCounting (auxH F G) ⊤ r ≤
      reducedCountingGe F 0 2 r + reducedCountingGe G 0 2 r +
        reducedCountingLeft F G ⊤ r + reducedCountingLeft G F ⊤ r +
        reducedZeroDerivAvoid F {0, 1} r + reducedZeroDerivAvoid G {0, 1} r +
        (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  obtain ⟨D_LFt, hD_LFt, hLFt⟩ := exists_divisor_reducedCountingLeft F G ⊤
  obtain ⟨D_LGt, hD_LGt, hLGt⟩ := exists_divisor_reducedCountingLeft G F ⊤
  have him_one := (sharesWeightedOn_top_iff F G 1 _).mp hFG
  have him_top := (sharesWeightedOn_zero_iff F G ⊤ _).mp hFG_top
  have hle := auxH_top_le_of_pointwise hF hG ha ha0 (D_LFt + D_LGt)
    (fun z ↦ by change 0 ≤ D_LFt z + D_LGt z; rw [hD_LFt z, hD_LGt z]; split_ifs <;> norm_num)
    (fun z hza ↦ ⟨fun hne ↦ by
      have := valDivisor_apply_nonneg F ⊤ z; have := valDivisor_apply_nonneg G ⊤ z
      have := (him_top z hza).mp; have := (him_top z hza).mpr
      exact one_le_left_divisor_sum (hD_LFt z) (hD_LGt z) (by omega) (by omega) hne,
      fun hne ↦ absurd (him_one z hza) hne⟩) hr
  simp only [map_add, Pi.add_apply, ← hLFt, ← hLGt] at hle; linarith

/-! ### Lemma 2.12 -/

private lemma logCounting_logDeriv_zero_le {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F) :
    ∃ R : ℝ → ℝ, IsFiniteMeasureSmallError F R ∧ ∀ᶠ r in atTop,
      logCounting (logDeriv F) 0 r ≤
        truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r + R r := by
  set C : ℝ :=
    max |Real.log ‖logDeriv F 0‖| |Real.log ‖meromorphicTrailingCoeffAt (logDeriv F) 0‖|
  refine ⟨fun r ↦ proximity (logDeriv F) ⊤ r + C, (isFiniteMeasureSmallError_proximity_logDeriv
    hF).add (IsFiniteMeasureSmallError.of_const hF C), (eventually_ge_atTop (1 : ℝ)).mono
    fun r hr1 ↦ ?_⟩
  linarith [logCounting_zero_le_characteristic_top hF.meromorphic.logDeriv r,
    logCounting_logDeriv_top_le hF hr1, show characteristic (logDeriv F) ⊤ r =
      proximity (logDeriv F) ⊤ r + logCounting (logDeriv F) ⊤ r from rfl]

/-- Lemma 2.12 (`l ≥ 1` case, `main.tex:255`):
`N̄_L(r, 1; F) ≤ (1 / 2) N̄(r, ∞; F) + (1 / 2) N̄(r, 0; F) + S(r, F)`. -/
theorem reducedCountingLeft_one_le_of_one_le {F G a : ℂ → ℂ} {l : ℕ∞} (hl : 1 ≤ l)
    (hF : IsNonconstantMeromorphic F) (ha : IsSmallFunction F a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0}) :
    ∃ R : ℝ → ℝ, IsFiniteMeasureSmallError F R ∧ ∀ᶠ r in atTop,
      reducedCountingLeft F G 1 r ≤ (1 / 2 : ℝ) * truncatedLogCounting F ⊤ r +
        (1 / 2 : ℝ) * truncatedLogCounting F 0 r + R r := by
  obtain ⟨R₀, hR₀_sm, hR₀⟩ := logCounting_logDeriv_zero_le hF
  refine ⟨fun r ↦ (1 / 2 : ℝ) * (R₀ r + 2 * (truncatedLogCounting a 0 r +
      truncatedLogCounting a ⊤ r)), (hR₀_sm.add
    ((isFiniteMeasureSmallError_truncatedLogCounting_zero_add_top hF ha).const_mul 2)).const_mul
    (1 / 2), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR₀] with r hr1 _
  linarith [two_mul_reducedCountingLeft_le_logCounting_logDeriv_zero_of_one_le
    hl hF ha.meromorphic ha0 hFG hr1]

/-- Lemma 2.12 (`l = 0` / unconditional case, `main.tex:256`):
`N̄_L(r, 1; F) ≤ N̄(r, ∞; F) + N̄(r, 0; F) + S(r, F)`. -/
theorem reducedCountingLeft_one_le_of_zero {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (G : ℂ → ℂ) :
    ∃ R : ℝ → ℝ, IsFiniteMeasureSmallError F R ∧ ∀ᶠ r in atTop,
      reducedCountingLeft F G 1 r ≤
        truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r + R r := by
  obtain ⟨R₀, hR₀_sm, hR₀⟩ := logCounting_logDeriv_zero_le hF
  exact ⟨_, hR₀_sm, (eventually_ge_atTop (1 : ℝ)).and hR₀ |>.mono fun _ ⟨hr1, hr₀⟩ ↦
    (reducedCountingLeft_le_logCounting_logDeriv_zero hF hr1).trans hr₀⟩

/-! ### Simple Shared `1`-Points and Lemma 2.13 -/

private lemma auxU_local_simple_one {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F) {z : ℂ}
    (h1 : valDivisor F 1 z = 1) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z ∧ ψ z ≠ 0 ∧ deriv ψ z = 0 ∧
      auxU F =ᶠ[𝓝[≠] z] fun w ↦ ((w - z) ^ 2)⁻¹ * ψ w := by
  lift meromorphicOrderAt (fun w ↦ F w - 1) z to ℤ
    using hF.meromorphicOrderAt_sub_ne_top 1 z with p hp
  have hp1 : p = 1 := by
    have h1' := valDivisor_coe_eq_max hF.meromorphic 1 hp.symm
    change valDivisor F 1 z = max p 0 at h1'; omega
  obtain ⟨h, h_an, h_ne, h_ev⟩ :=
    (meromorphicOrderAt_eq_int_iff ((hF.meromorphic.fun_sub (.const 1)) z)).1 (by rw [← hp, hp1])
  let ψ : ℂ → ℂ := fun w ↦ (h w + (w - z) * deriv h w) / (h w) ^ 2
  refine ⟨ψ, (h_an.add ((analyticAt_id.sub analyticAt_const).mul h_an.deriv)).div
      (h_an.pow 2) (pow_ne_zero 2 h_ne), by simp [ψ, h_ne], ?_, ?_⟩
  · have hd := h_an.differentiableAt; have hdd := h_an.deriv.differentiableAt
    have hlin : DifferentiableAt ℂ (fun w ↦ w - z) z := by fun_prop
    rw [deriv_fun_div (hd.fun_add (hlin.fun_mul hdd)) (hd.fun_pow 2) (pow_ne_zero 2 h_ne),
      deriv_fun_add hd (hlin.fun_mul hdd), deriv_fun_mul hlin hdd, deriv_sub_const, deriv_id'',
      deriv_fun_pow hd 2, div_eq_zero_iff]; left; simp; ring
  · have h_ev' : (fun w ↦ F w - 1) =ᶠ[𝓝[≠] z] fun w ↦ (w - z) * h w :=
      h_ev.mono fun _ hw ↦ by simpa [zpow_one, smul_eq_mul] using hw
    filter_upwards [h_ev', h_ev'.nhdsNE_deriv, h_an.eventually_analyticAt.filter_mono
      nhdsWithin_le_nhds, (h_an.continuousAt.eventually_ne h_ne).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hwF hwdF hw_an hwh hwz
    have hdFw : deriv F w = h w + (w - z) * deriv h w := by
      rw [← deriv_sub_const (f := F) 1, hwdF]
      simpa using
        (((hasDerivAt_id w).sub_const z).fun_mul hw_an.differentiableAt.hasDerivAt).deriv
    simp only [auxU, hdFw, hwF, ψ]; field_simp [sub_ne_zero.mpr hwz, hwh]

private lemma one_le_valDivisor_auxH_zero_of_simple_one {F G : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (hH : ¬ auxH F G =ᶠ[codiscrete ℂ] 0) {z : ℂ}
    (h1F : valDivisor F 1 z = 1) (h1G : valDivisor G 1 z = 1) :
    1 ≤ valDivisor (auxH F G) 0 z := by
  obtain ⟨ψF, hψF_an, hψF_ne, hψF_d0, hψF_ev⟩ := auxU_local_simple_one hF h1F
  obtain ⟨ψG, hψG_an, hψG_ne, hψG_d0, hψG_ev⟩ := auxU_local_simple_one hG h1G
  let Φ : ℂ → ℂ := fun w ↦ ψF w / ψG w
  have hΦ_an : AnalyticAt ℂ Φ z := hψF_an.div hψG_an hψG_ne
  have hld : AnalyticAt ℂ (logDeriv Φ) z := hΦ_an.deriv.div hΦ_an (div_ne_zero hψF_ne hψG_ne)
  have hord : meromorphicOrderAt (auxH F G) z = meromorphicOrderAt (logDeriv Φ) z := by
    refine meromorphicOrderAt_congr ((eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.1
      (auxH_eq_logDeriv_div hF hG) z).trans (logDeriv_congr_nhdsNE ?_))
    filter_upwards [hψF_ev, hψG_ev, self_mem_nhdsWithin] with w hwF hwG hwz
    rw [hwF, hwG, mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hwz)))]
  have hne_top : analyticOrderAt (logDeriv Φ) z ≠ ⊤ := fun ht ↦ hH ((meromorphic_auxH
    hF.meromorphic hG.meromorphic).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
    ⟨z, hord.trans (by rw [hld.meromorphicOrderAt_eq, ht, ENat.map_top])⟩)
  have hne0 : analyticOrderAt (logDeriv Φ) z ≠ 0 := hld.analyticOrderAt_eq_zero.not.mpr (by
    rw [not_not, logDeriv_apply, (hψF_an.differentiableAt.hasDerivAt.fun_div
      hψG_an.differentiableAt.hasDerivAt hψG_ne).deriv, hψF_d0, hψG_d0]; simp)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have : n ≠ 0 := fun h0 ↦ hne0 (by rw [← hn, h0]; rfl)
  rw [valDivisor_zero_eq_max (meromorphic_auxH hF.meromorphic hG.meromorphic) (m := (n : ℤ))
    (by rw [hord, hld.meromorphicOrderAt_eq, ← hn, ENat.map_natCast])]; omega

/-- Lemma 2.13 (`main.tex:260`): exact form keeping `N̄(r, 0; a) + N̄(r, ∞; a)`
explicit under `Meromorphic a`. -/
theorem truncatedLogCounting_one_add_le_auxH {F G a : ℂ → ℂ} {l : ℕ∞}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0})
    (hH : ¬ auxH F G =ᶠ[codiscrete ℂ] 0) :
    ∃ R₁ R₂ : ℝ → ℝ, IsFiniteMeasureSmallError F R₁ ∧ IsFiniteMeasureSmallError G R₂ ∧
      ∀ᶠ r in atTop, truncatedLogCounting F 1 r + truncatedLogCounting G 1 r ≤
        logCounting (auxH F G) ⊤ r + reducedCountingEqualGeTwo F G 1 r +
          reducedCountingLeft F G 1 r + reducedCountingLeft G F 1 r +
          truncatedLogCounting G 1 r +
          (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) + R₁ r + R₂ r := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hprox⟩ := isFiniteMeasureSmallError_proximity_auxH hF hG
  set CH : ℝ := max |Real.log ‖auxH F G 0‖| |Real.log ‖meromorphicTrailingCoeffAt (auxH F G) 0‖|
  refine ⟨fun r ↦ R₁ r + CH, R₂, hR₁.add (IsFiniteMeasureSmallError.of_const hF CH), hR₂, ?_⟩
  obtain ⟨D_E1, hD_E1, hE1⟩ := exists_divisor_countingEqualOne F G 1
  filter_upwards [eventually_ge_atTop (1 : ℝ), hprox] with r hr1 hr_prox
  have hE1_le : countingEqualOne F G 1 r ≤ logCounting (auxH F G) 0 r := by
    rw [hE1, ← logCounting_valDivisor]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
    rw [hD_E1 z]; split_ifs with h1
    · exact one_le_valDivisor_auxH_zero_of_simple_one hF hG hH h1.1 h1.2
    · exact valDivisor_apply_nonneg (auxH F G) 0 z
  linarith [sharesWeightedOn_one_partition ha ha0 hFG hr1,
    logCounting_zero_le_characteristic_top (meromorphic_auxH hF.meromorphic hG.meromorphic) r,
    show characteristic (auxH F G) ⊤ r =
      proximity (auxH F G) ⊤ r + logCounting (auxH F G) ⊤ r from rfl]

/-- Variant of Lemma 2.13 absorbing `N̄(r, 0; a) + N̄(r, ∞; a)` into `R₁` when
`IsSmallFunction F a`. -/
theorem truncatedLogCounting_one_add_le_auxH_of_isSmallFunction {F G a : ℂ → ℂ} {l : ℕ∞}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : IsSmallFunction F a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0})
    (hH : ¬ auxH F G =ᶠ[codiscrete ℂ] 0) :
    ∃ R₁ R₂ : ℝ → ℝ, IsFiniteMeasureSmallError F R₁ ∧ IsFiniteMeasureSmallError G R₂ ∧
      ∀ᶠ r in atTop, truncatedLogCounting F 1 r + truncatedLogCounting G 1 r ≤
        logCounting (auxH F G) ⊤ r + reducedCountingEqualGeTwo F G 1 r +
          reducedCountingLeft F G 1 r + reducedCountingLeft G F 1 r +
          truncatedLogCounting G 1 r + R₁ r + R₂ r := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hbd⟩ :=
    truncatedLogCounting_one_add_le_auxH hF hG ha.meromorphic ha0 hFG hH
  exact ⟨fun r ↦ (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) + R₁ r, R₂,
    (isFiniteMeasureSmallError_truncatedLogCounting_zero_add_top hF ha).add hR₁, hR₂,
    hbd.mono fun _ _ ↦ by linarith⟩

/-! ### Lemma 2.14 -/

private lemma characteristic_fst_le_of_auxH_ne_zero {F G a : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG_one : SharesWeightedOn F G 1 ⊤ {z | meromorphicOrderAt a z = 0})
    (hFG_top : SharesWeightedOn F G ⊤ 0 {z | meromorphicOrderAt a z = 0})
    (hH : ¬ auxH F G =ᶠ[codiscrete ℂ] 0) :
    ∃ R₁ R₂ : ℝ → ℝ, IsFiniteMeasureSmallError F R₁ ∧ IsFiniteMeasureSmallError G R₂ ∧
      ∀ᶠ r in atTop,
        characteristic F ⊤ r ≤
          pTruncatedLogCounting F 0 2 r + pTruncatedLogCounting G 0 2 r +
            truncatedLogCounting F ⊤ r + truncatedLogCounting G ⊤ r +
            reducedCountingLeft F G ⊤ r + reducedCountingLeft G F ⊤ r +
            3 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) + R₁ r + R₂ r := by
  obtain ⟨RF, hRF, hF_smt⟩ := secondMainTheorem_ramification_isFiniteMeasureSmallError hF {0, 1}
  obtain ⟨RG, hRG, hG_smt⟩ := secondMainTheorem_ramification_isFiniteMeasureSmallError hG {0, 1}
  obtain ⟨R₁₃F, R₁₃G, hR₁₃F, hR₁₃G, h13⟩ :=
    truncatedLogCounting_one_add_le_auxH hF hG ha ha0 hFG_one hH
  obtain ⟨RG_fmt, hRG_fmt, hG_fmt⟩ := firstMainTheorem_isFiniteMeasureSmallError hG 1
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G 1
  have him_one := (sharesWeightedOn_top_iff F G 1 _).mp hFG_one
  refine ⟨fun r ↦ RF r + R₁₃F r, fun r ↦ RG r + R₁₃G r + RG_fmt r,
    hRF.add hR₁₃F, (hRG.add hR₁₃G).add hRG_fmt, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hF_smt, hG_smt, h13, hG_fmt] with
      r hr1 hrF hrG hr13 hrG_fmt
  rw [Finset.card_pair zero_ne_one, ← zeroDerivAvoid_eq_logCounting_deriv_sub hF,
    Finset.sum_pair zero_ne_one, WithTop.coe_zero, WithTop.coe_one] at hrF
  rw [Finset.card_pair zero_ne_one, ← zeroDerivAvoid_eq_logCounting_deriv_sub hG,
    Finset.sum_pair zero_ne_one, WithTop.coe_zero, WithTop.coe_one] at hrG
  norm_num at hrF hrG
  have hLF_a : reducedCountingLeft F G 1 r ≤
      truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r := by
    rw [hLF]; simpa using logCounting_le_add_truncZeroTop ha ha0 D_LF 0 hr1
      (fun z hza ↦ by change D_LF z ≤ 0; rw [hD_LF z]; have := him_one z hza; split_ifs <;> omega)
      (fun z _ ↦ by change D_LF z ≤ 0 + 1; rw [hD_LF z]; split_ifs <;> norm_num)
  have hNG : reducedCountingEqualGeTwo F G 1 r + reducedCountingLeft G F 1 r +
      truncatedLogCounting G 1 r ≤ characteristic G ⊤ r + RG_fmt r := by
    have : (0 : ℝ) ≤ proximity G 1 r := proximity_nonneg r
    linarith [reducedCountingEqualGeTwo_add_reducedCountingLeft_add_truncated_le F G hr1]
  linarith [logCounting_auxH_top_le_of_shares_one_top_and_poles hF hG ha ha0 hFG_one hFG_top hr1,
    reducedZeroDerivAvoid_le_zeroDerivAvoid F {0, 1} hr1,
    reducedZeroDerivAvoid_le_zeroDerivAvoid G {0, 1} hr1,
    pTruncatedLogCounting_two F 0 r, pTruncatedLogCounting_two G 0 r]

private lemma lemma_2_14_of_moebius_div_eq {F G : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (hG : IsNonconstantMeromorphic G) (hH : auxH F G =ᶠ[codiscrete ℂ] 0) {c : ℂ} (hc : c ≠ 0)
    {a₀ : WithTop ℂ} (ha₀ : a₀ = 0 ∨ a₀ = ⊤)
    (hdiv : valDivisor G (c : WithTop ℂ) = valDivisor F a₀) :
    ∃ R₁ R₂ : ℝ → ℝ, IsFiniteMeasureSmallError F R₁ ∧ IsFiniteMeasureSmallError G R₂ ∧
      ∀ᶠ r in atTop,
        max (characteristic F ⊤ r) (characteristic G ⊤ r) ≤
          pTruncatedLogCounting F 0 2 r + pTruncatedLogCounting G 0 2 r +
            truncatedLogCounting F ⊤ r + truncatedLogCounting G ⊤ r +
            reducedCountingLeft F G ⊤ r + reducedCountingLeft G F ⊤ r + R₁ r + R₂ r := by
  obtain ⟨RG_smt, hRG_smt, hG_smt⟩ :=
    secondMainTheorem_truncated_isFiniteMeasureSmallError hG {0, c}
  refine ⟨fun r ↦ |characteristic F ⊤ r - characteristic G ⊤ r|, RG_smt,
    (isFiniteMeasureSmallError_of_isBigO_one hF
      (auxH_eq_zero_imp_characteristic_sub_isBigO hF hG hH)).of_abs_le
      (Eventually.of_forall fun r ↦ by rw [abs_abs, abs_sub_comm]), hRG_smt, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hG_smt] with r hr1 hrG_smt
  rw [Finset.card_pair hc.symm, Finset.sum_pair hc.symm, WithTop.coe_zero] at hrG_smt
  norm_num at hrG_smt
  have hc_le : truncatedLogCounting G (c : WithTop ℂ) r ≤
      pTruncatedLogCounting F 0 2 r + truncatedLogCounting F ⊤ r := by
    rw [← truncatedLogCounting_valDivisor, hdiv, truncatedLogCounting_valDivisor]
    rcases ha₀ with rfl | rfl
    · exact le_add_of_le_of_nonneg (truncatedLogCounting_le_pTruncatedLogCounting F 0
        (by decide) hr1) (truncatedLogCounting_nonneg hr1)
    · exact le_add_of_nonneg_left (pTruncatedLogCounting_nonneg F 0 2 hr1)
  have := truncatedLogCounting_le_pTruncatedLogCounting G 0 (p := 2) (by decide) hr1
  have := pTruncatedLogCounting_nonneg F 0 2 hr1
  have := reducedCountingLeft_nonneg F G ⊤ hr1; have := reducedCountingLeft_nonneg G F ⊤ hr1
  exact max_le (by linarith [le_abs_self (characteristic F ⊤ r - characteristic G ⊤ r)])
    (by linarith [abs_nonneg (characteristic F ⊤ r - characteristic G ⊤ r)])

private lemma valDivisor_eq_zero_of_congr_mul_div {F G : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (hG : Meromorphic G) {c k : ℂ} (hc : c ≠ 0) (hk : k ≠ 0)
    (hcongr : (fun z ↦ G z - c) =ᶠ[codiscrete ℂ] fun z ↦ c * (F z / (k - F z))) :
    valDivisor G (c : WithTop ℂ) = valDivisor F 0 := by
  ext z; have hm_d : (fun w ↦ k - F w) = fun w ↦ (-1 : ℂ) * F w + k := funext fun _ ↦ by ring
  have hAff := meromorphicOrderAt_affine hF (c₁ := -1) (c₂ := k) (by norm_num) z
  have hord : meromorphicOrderAt (fun w ↦ G w - c) z =
      meromorphicOrderAt F z - meromorphicOrderAt (fun w ↦ (-1 : ℂ) * F w + k) z := by
    rw [meromorphicOrderAt_congr (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.1
      hcongr z), ← hm_d]; change meromorphicOrderAt ((fun _ ↦ c) * (F / fun w ↦ k - F w)) z = _
    rw [meromorphicOrderAt_mul (.const c z) ((hF.meromorphic z).div (hm_d ▸ hAff.1 z)),
      meromorphicOrderAt_const_ne hc z, zero_add,
      meromorphicOrderAt_div (hF.meromorphic z) (hm_d ▸ hAff.1 z)]
  lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with m hm
  lift meromorphicOrderAt (fun w ↦ (-1 : ℂ) * F w + k) z to ℤ using hAff.2.1 with d
  rw [valDivisor_coe_eq_max hG c (show meromorphicOrderAt (fun w ↦ G w - c) z = ((m - d : ℤ) : _)
    from hord ▸ rfl), valDivisor_zero_eq_max hF.meromorphic hm.symm]
  rcases lt_trichotomy m 0 with h | rfl | h
  · have hd := WithTop.coe_inj.mp (hAff.2.2.1 (WithTop.coe_lt_coe.mpr h)); omega
  · have hd := WithTop.coe_le_coe.mp (hAff.2.2.2.1 le_rfl); omega
  · have hd := WithTop.coe_inj.mp (hAff.2.2.2.2 (WithTop.coe_lt_coe.mpr h) hk); omega

private lemma valDivisor_eq_top_of_congr_mul_inv {F G : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (hG : Meromorphic G) {c k a b : ℂ} (ha : a ≠ 0) (hk : k ≠ 0)
    (hcongr : (fun z ↦ G z - c) =ᶠ[codiscrete ℂ] fun z ↦ k * (a * F z + b)⁻¹) :
    valDivisor G (c : WithTop ℂ) = valDivisor F ⊤ := by
  ext z; have hAff := meromorphicOrderAt_affine hF (c₁ := a) (c₂ := b) ha z
  have hord : meromorphicOrderAt (fun w ↦ G w - c) z =
      -meromorphicOrderAt (fun w ↦ a * F w + b) z := by
    rw [meromorphicOrderAt_congr (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.1
      hcongr z)]; change meromorphicOrderAt ((fun _ ↦ k) * (fun w ↦ a * F w + b)⁻¹) z = _
    rw [meromorphicOrderAt_mul (.const k z) (hAff.1.inv z), meromorphicOrderAt_const_ne hk z,
      zero_add, meromorphicOrderAt_inv]
  lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with m hm
  lift meromorphicOrderAt (fun w ↦ a * F w + b) z to ℤ using hAff.2.1 with d
  rw [valDivisor_coe_eq_max hG c (show meromorphicOrderAt (fun w ↦ G w - c) z = ((-d : ℤ) : _)
    from hord ▸ rfl), valDivisor_top_eq_max hF.meromorphic hm.symm]
  rcases lt_or_ge m 0 with h | h
  · have hd := WithTop.coe_inj.mp (hAff.2.2.1 (WithTop.coe_lt_coe.mpr h)); omega
  · have hd := WithTop.coe_le_coe.mp (hAff.2.2.2.1 (WithTop.coe_le_coe.mpr h)); omega

private lemma codiscrete_affine_ne_zero {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) : ∀ᶠ z in codiscrete ℂ, a * F z + b ≠ 0 := by
  by_cases ha : a = 0
  · subst ha; exact Eventually.of_forall fun _ ↦ by simpa using hab.resolve_left (by simp)
  · exact codiscrete_ne_zero_of_meromorphic (((Meromorphic.const a).fun_mul
      hF.meromorphic).fun_add (.const b)) fun h0 ↦ hF.not_const ⟨-b / a, h0.mono fun z hz ↦ by
        have : a * F z + b = 0 := hz; field_simp [ha]; linear_combination this⟩

private lemma moebius_sub_one_eq {F G : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (hG : IsNonconstantMeromorphic G) {A B : ℂ} (hA0 : A ≠ 0)
    (hEq : (fun z ↦ (G z - 1)⁻¹) =ᶠ[codiscrete ℂ] fun z ↦ A * (F z - 1)⁻¹ + B) :
    (fun z ↦ G z - 1) =ᶠ[codiscrete ℂ] fun z ↦ (F z - 1) / (B * F z + (A - B)) := by
  filter_upwards [hEq, hF.eventually_sub_ne_zero 1, hG.eventually_sub_ne_zero 1,
    codiscrete_affine_ne_zero hF (a := B) (b := A - B)
      (by_cases (fun h : B = 0 ↦ Or.inr (by simpa [h] using hA0)) Or.inl)] with z hz hFm1 _ _
  have hinv : (G z - 1)⁻¹ = (B * F z + (A - B)) / (F z - 1) := by rw [hz]; field_simp [hFm1]; ring
  simpa [inv_div, inv_inv] using congrArg Inv.inv hinv

/-- Lemma 2.14 (`main.tex:262-271`): when `F` and `G` share `(1, ∞)` and `(∞, 0)`
away from zeros and poles of a small function `a` of `F`, either `F =ᶠ G`, `F * G =ᶠ 1`, or
`max(T(r, F), T(r, G))` satisfies the truncated counting bound with small error `R₁ + R₂`. -/
theorem eq_or_mul_eq_one_or_characteristic_max_le {F G a : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) (hG : IsNonconstantMeromorphic G)
    (ha : IsSmallFunction F a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG_one : SharesWeightedOn F G 1 ⊤ {z | meromorphicOrderAt a z = 0})
    (hFG_top : SharesWeightedOn F G ⊤ 0 {z | meromorphicOrderAt a z = 0}) :
    F =ᶠ[codiscrete ℂ] G ∨ (F * G =ᶠ[codiscrete ℂ] 1) ∨
      ∃ R₁ R₂ : ℝ → ℝ, IsFiniteMeasureSmallError F R₁ ∧ IsFiniteMeasureSmallError G R₂ ∧
        ∀ᶠ r in atTop,
          max (characteristic F ⊤ r) (characteristic G ⊤ r) ≤
            pTruncatedLogCounting F 0 2 r + pTruncatedLogCounting G 0 2 r +
              truncatedLogCounting F ⊤ r + truncatedLogCounting G ⊤ r +
              reducedCountingLeft F G ⊤ r + reducedCountingLeft G F ⊤ r + R₁ r + R₂ r := by
  by_cases hH : auxH F G =ᶠ[codiscrete ℂ] 0
  · obtain ⟨A, B, hA0, hEq⟩ := auxH_eq_zero_imp_inv_sub_one_eq hF hG hH
    have hG1 := moebius_sub_one_eq hF hG hA0 hEq
    by_cases hB0 : B = 0
    · by_cases hA1 : A = 1
      · exact Or.inl (hG1.mono fun _ hz ↦ by
          dsimp only at hz; simp [hB0, hA1] at hz; linear_combination hz.symm)
      · right; right; refine lemma_2_14_of_moebius_div_eq hF hG hH
          (sub_ne_zero.mpr fun h ↦ hA1 (inv_eq_one.mp h.symm)) (Or.inl rfl) ?_
        have hcongr : (fun z ↦ G z - (1 - A⁻¹)) =ᶠ[codiscrete ℂ] fun z ↦ A⁻¹ * F z :=
          hG1.mono fun z hz ↦ by
            dsimp only; simp only [hB0, zero_mul, zero_add, sub_zero] at hz
            rw [show G z - (1 - A⁻¹) = (G z - 1) + A⁻¹ from by ring, hz]; field_simp [hA0]; ring
        rw [valDivisor_coe, valDivisor_zero, divisor_congr_codiscreteWithin hcongr isOpen_univ]
        simpa only [smul_eq_mul] using congrArg (fun d : Function.locallyFinsupp ℂ ℤ ↦ d⁺)
          (divisor_fun_const_smul (f := F) (inv_ne_zero hA0))
    · by_cases hBm1 : B = -1
      · by_cases hAm1 : A = -1
        · right; left; filter_upwards [hG1, codiscrete_ne_zero_of_meromorphic hF.meromorphic
            hF.not_codiscrete_zero] with z hz hF0
          simp only [hBm1, hAm1, show (-1 : ℂ) - -1 = 0 by ring, add_zero] at hz
          change F z * G z = 1
          rw [show F z * G z = F z * (G z - 1) + F z from by ring, hz]; field_simp [hF0]; ring
        · right; right; have hAp1 : A + 1 ≠ 0 := fun h ↦ hAm1 (eq_neg_of_add_eq_zero_left h)
          have hc : A / (A + 1) ≠ 0 := div_ne_zero hA0 hAp1
          refine lemma_2_14_of_moebius_div_eq hF hG hH hc (Or.inl rfl)
            (valDivisor_eq_zero_of_congr_mul_div hF hG.meromorphic hc hAp1 ?_)
          filter_upwards [hG1, hF.eventually_sub_ne_zero (A + 1)] with z hz hden
          have hden' : A + 1 - F z ≠ 0 := fun h ↦ hden (by linear_combination -h)
          simp only [hBm1, show (-1 : ℂ) * F z + (A - -1) = A + 1 - F z by ring] at hz
          rw [show G z - A / (A + 1) = (G z - 1) + (1 - A / (A + 1)) from by ring, hz]
          field_simp [hAp1, hden']; ring
      · right; right
        have hc : 1 + B⁻¹ ≠ 0 := fun h ↦ hBm1
          (by simpa using congrArg Inv.inv (show B⁻¹ = -1 by linear_combination h))
        refine lemma_2_14_of_moebius_div_eq hF hG hH hc (Or.inr rfl)
          (valDivisor_eq_top_of_congr_mul_inv hF hG.meromorphic (b := A - B) hB0
            (div_ne_zero (neg_ne_zero.mpr hA0) hB0) ?_)
        filter_upwards [hG1, codiscrete_affine_ne_zero hF (a := B) (b := A - B) (Or.inl hB0)]
          with z hz hden
        have h1 : (F z - 1) / (B * F z + (A - B)) - 1 / B =
            (-A) / (B * (B * F z + (A - B))) := by
          rw [div_sub_div _ _ hden hB0, mul_comm (B * F z + (A - B)) B]; congr 1; ring
        rw [show G z - (1 + B⁻¹) = (G z - 1) - 1 / B by rw [one_div]; ring, hz,
          h1, ← div_div, div_eq_mul_inv]
  · right; right
    have hH' : ¬ auxH G F =ᶠ[codiscrete ℂ] 0 := fun h0 ↦ hH (h0.mono fun z hz ↦ by
      have : -auxH F G z = auxH G F z := by simp only [auxH_apply]; ring
      rw [← this] at hz; exact neg_eq_zero.mp hz)
    obtain ⟨R₁F, R₂F, hR₁F, hR₂F, hbdF⟩ :=
      characteristic_fst_le_of_auxH_ne_zero hF hG ha.meromorphic ha0 hFG_one hFG_top hH
    obtain ⟨R₁G, R₂G, hR₁G, hR₂G, hbdG⟩ :=
      characteristic_fst_le_of_auxH_ne_zero hG hF ha.meromorphic ha0 hFG_one.symm hFG_top.symm hH'
    have abs_sm {H R} (h : IsFiniteMeasureSmallError H R) :
        IsFiniteMeasureSmallError H (fun r ↦ |R r|) :=
      h.of_abs_le (Eventually.of_forall fun _ ↦ by simp)
    refine ⟨fun r ↦ 3 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) +
        |R₁F r| + |R₂G r|, fun r ↦ |R₂F r| + |R₁G r|,
      ((isFiniteMeasureSmallError_truncatedLogCounting_zero_add_top hF ha).const_mul 3).add
        (abs_sm hR₁F) |>.add (abs_sm hR₂G), (abs_sm hR₂F).add (abs_sm hR₁G), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hbdF, hbdG] with r hr1 hrF hrG
    have := add_nonneg (truncatedLogCounting_nonneg (f := a) (a := (0 : WithTop ℂ)) hr1)
      (truncatedLogCounting_nonneg (f := a) (a := ⊤) hr1)
    exact max_le
      (by linarith [le_abs_self (R₁F r), le_abs_self (R₂F r), abs_nonneg (R₁G r),
        abs_nonneg (R₂G r)])
      (by linarith [le_abs_self (R₁G r), le_abs_self (R₂G r), abs_nonneg (R₁F r),
        abs_nonneg (R₂F r)])

end Papers.arxiv_1608_02228
