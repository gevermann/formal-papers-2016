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
public import Papers.arxiv_1608_02228.DiffPolynomials
public import Papers.arxiv_1608_02228.SharingDefs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Papers.arxiv_1608_02228.Examples
import Papers.arxiv_1608_02228.LemmasBasic
import Papers.arxiv_1608_02228.LemmasMonomial
import Papers.arxiv_1608_02228.LemmasShared
import Papers.arxiv_1608_02228.RationalDichotomy
import Papers.arxiv_1608_02228.RationalSmallError
import Papers.arxiv_1608_02228.SecondMainSmallError
import Papers.arxiv_1608_02228.SharingCounting
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Main Uniqueness Theorems (`Theorem 1.1`, `Theorem D`, `Theorem F`, `Theorem C`)

Formalizes the main theorem of Banerjee--Chakraborty (`arXiv:1608.02228v2`), `Theorem 1.1`
together with the deduced results `Theorem D`, `Theorem F`, `Theorem C`, and a
standing-hypothesis non-vacuity witness.

## Main declarations

* `Papers.arxiv_1608_02228.theorem_1_1`
* `Papers.arxiv_1608_02228.theorem_D`
* `Papers.arxiv_1608_02228.theorem_F`
* `Papers.arxiv_1608_02228.theorem_C`
* `Papers.arxiv_1608_02228.theorem_1_1_nonvacuous`

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Section 1, Theorem C (`main.tex:105-109`): `theorem_C`.
  - Section 1, Theorem D (`main.tex:115-121`): `theorem_D`.
  - Section 1, Theorem F (`main.tex:129-135`): `theorem_F`.
  - Section 1 & Section 3, Theorem 1.1 (`main.tex:167-174, 280-355`): `theorem_1_1`.

## Formalization notes

The proof of Case 1 (`H ≢ 0`) uses the repaired Lemma 2.11 (`logCounting_auxH_top_le_of_shares_top`)
from `LemmasShared.lean`, and Case 2 (`H ≡ 0`) restores the omitted `μ₂` factor in the
unnumbered display at `main.tex:352`; see `README.md`.
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_1608_02228

/-! ### Auxiliary Monomial, Small-Error, and Counting Helpers -/

private lemma diffMonomial_order_pos_bounds {k : ℕ} (hk : 1 ≤ k) (M : DiffMonomial)
    (hMk : M.order = k) (hM_exp : 1 ≤ M.exp k) :
    1 ≤ M.degree ∧ k ≤ M.lambda ∧ 1 ≤ M.lambda ∧ 2 ≤ M.weight ∧
      M.weight = M.degree + M.lambda := by
  have hk_mem : k ∈ Finset.range (M.order + 1) :=
    Finset.mem_range.mpr (by omega)
  have hdeg : 1 ≤ M.degree := by
    rw [DiffMonomial.degree_def]
    exact hM_exp.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk_mem)
  have hlam : k ≤ M.lambda := by
    rw [DiffMonomial.lambda_eq_sum]
    have hmul : k ≤ k * M.exp k := Nat.le_mul_of_pos_right k hM_exp
    exact hmul.trans (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (i * M.exp i)) hk_mem)
  exact ⟨hdeg, hlam, hk.trans hlam, by have := M.weight_eq_degree_add_lambda; omega,
    M.weight_eq_degree_add_lambda⟩

private lemma contradiction_of_pos_mul_characteristic_le_smallError {f : ℂ → ℂ} {S : ℝ → ℝ}
    (hf : IsNonconstantMeromorphic f) (hS : IsFiniteMeasureSmallError f S) {c : ℝ}
    (hc : 0 < c) (hle : ∀ᶠ r in atTop, c * characteristic f ⊤ r ≤ S r) : False := by
  have hcT : IsFiniteMeasureSmallError f (fun r ↦ c * characteristic f ⊤ r) := by
    refine hS.of_abs_le ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hle] with r hr1 hrle
    have hnn : 0 ≤ c * characteristic f ⊤ r := mul_nonneg hc.le (characteristic_nonneg hr1)
    rw [abs_of_nonneg hnn]
    exact hrle.trans (le_abs_self _)
  have hT : IsFiniteMeasureSmallError f (characteristic f ⊤) := by
    refine (hcT.const_mul c⁻¹).congr_eventually (Eventually.of_forall fun r ↦ ?_)
    field_simp [hc.ne']
  exact hf.not_isFiniteMeasureSmallError_characteristic hT

private lemma characteristic_pow_div_sub_isFiniteMeasureSmallError {f a : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (ha : IsSmallFunction f a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) (n : ℕ) :
    IsFiniteMeasureSmallError f
      (fun r ↦ characteristic (fun z ↦ f z ^ n / a z) ⊤ r - (n : ℝ) * characteristic f ⊤ r) := by
  let F : ℂ → ℂ := fun z ↦ f z ^ n / a z
  have hF_m : Meromorphic F := (hf.meromorphic.fun_pow (n := n)).fun_div ha.meromorphic
  set Ca : ℝ := max |Real.log ‖a 0‖| |Real.log ‖meromorphicTrailingCoeffAt a 0‖|
  have hCa_nn : 0 ≤ Ca := (abs_nonneg _).trans (le_max_left _ _)
  have hS : IsFiniteMeasureSmallError f (fun r ↦ characteristic a ⊤ r + Ca) :=
    ha.isFiniteMeasureSmallError.add (IsFiniteMeasureSmallError.of_const hf Ca)
  refine hS.of_abs_le ?_
  have hmul_eq : (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] F * a := by
    filter_upwards [codiscrete_ne_zero_of_meromorphic ha.meromorphic ha0] with z hz
    simp [F, div_mul_cancel₀ _ hz]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hpow_char : characteristic (fun z ↦ f z ^ n) ⊤ r = (n : ℝ) * characteristic f ⊤ r := by
    change characteristic (f ^ n) ⊤ r = _
    rw [characteristic_pow_top hf.meromorphic, Pi.smul_apply, nsmul_eq_mul]
  have hup : characteristic F ⊤ r ≤ (n : ℝ) * characteristic f ⊤ r + characteristic a⁻¹ ⊤ r := by
    rw [← hpow_char, show F = (f ^ n) * a⁻¹ from funext fun z ↦ by simp [F, div_eq_mul_inv]]
    exact characteristic_mul_top_le_add (hf.meromorphic.pow (n := n)) ha.meromorphic.inv hr1
  have hinv : characteristic a⁻¹ ⊤ r ≤ characteristic a ⊤ r + Ca := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le ha.meromorphic (R := r))).1]
  have hlo : (n : ℝ) * characteristic f ⊤ r ≤ characteristic F ⊤ r + characteristic a ⊤ r := by
    rw [← hpow_char, characteristic_congr_codiscrete hmul_eq hr0]
    exact characteristic_mul_top_le_add hF_m ha.meromorphic hr1
  have hnn : 0 ≤ characteristic a ⊤ r + Ca := add_nonneg (characteristic_nonneg hr1) hCa_nn
  rw [abs_of_nonneg hnn, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma isFiniteMeasureSmallError_of_diffMonomial_div {f a : ℂ → ℂ} (M : DiffMonomial)
    (hf : IsNonconstantMeromorphic f) (ha : IsSmallFunction f a) {S : ℝ → ℝ}
    (hS : IsFiniteMeasureSmallError (fun z ↦ M.eval f z / a z) S) :
    IsFiniteMeasureSmallError f S := by
  obtain ⟨RM, hRM, hM_bd⟩ := characteristic_diffMonomial_le hf M
  set Ca : ℝ := max |Real.log ‖a 0‖| |Real.log ‖meromorphicTrailingCoeffAt a 0‖|
  let Rtot : ℝ → ℝ := fun r ↦ RM r + characteristic a ⊤ r + Ca
  have hRtot : IsFiniteMeasureSmallError f Rtot :=
    (hRM.add ha.isFiniteMeasureSmallError).add (IsFiniteMeasureSmallError.of_const hf Ca)
  obtain ⟨E, hEm, hEs, hEt, hEbd⟩ := (isFiniteMeasureSmallError_def f Rtot).mp hRtot
  refine hS.of_characteristic_le (C := (M.weight : ℝ) + 1) (by positivity)
    ⟨E, hEm, hEs, hEt, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hM_bd, hEbd 1 one_pos] with r hr1 hrM hrE hnotE
  have hG_le : characteristic (fun z ↦ M.eval f z / a z) ⊤ r ≤
      characteristic (M.eval f) ⊤ r + characteristic a⁻¹ ⊤ r := by
    rw [show (fun z ↦ M.eval f z / a z) = M.eval f * a⁻¹ from
      funext fun z ↦ div_eq_mul_inv _ _]
    exact characteristic_mul_top_le_add (M.meromorphic_eval hf.meromorphic) ha.meromorphic.inv hr1
  have hinv : characteristic a⁻¹ ⊤ r ≤ characteristic a ⊤ r + Ca := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le ha.meromorphic (R := r))).1]
  have htr_le : truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r := by
    have hp : 0 ≤ proximity f ⊤ r := proximity_nonneg r
    have hl : truncatedLogCounting f ⊤ r ≤ logCounting f ⊤ r := truncatedLogCounting_le hr1
    change truncatedLogCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r
    linarith
  have hR_le : Rtot r ≤ characteristic f ⊤ r := by
    simpa [one_mul] using (abs_le.mp (hrE hnotE)).2
  dsimp only [Rtot] at hR_le
  have hwt : (M.weight : ℝ) = (M.degree : ℝ) + (M.lambda : ℝ) := by
    exact_mod_cast M.weight_eq_degree_add_lambda
  have hlam : (M.lambda : ℝ) * truncatedLogCounting f ⊤ r ≤
      (M.lambda : ℝ) * characteristic f ⊤ r :=
    mul_le_mul_of_nonneg_left htr_le (Nat.cast_nonneg _)
  have hsplit : ((M.weight : ℝ) + 1) * characteristic f ⊤ r =
      (M.degree : ℝ) * characteristic f ⊤ r + (M.lambda : ℝ) * characteristic f ⊤ r +
        characteristic f ⊤ r := by
    rw [hwt]; ring
  linarith

private lemma truncatedLogCounting_pow_div_top_le {f a : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) (n : ℕ) {r : ℝ} (hr1 : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ f z ^ n / a z) ⊤ r ≤
      truncatedLogCounting f ⊤ r + truncatedLogCounting a 0 r := by
  have hfn_m : Meromorphic (fun z ↦ f z ^ n) := hf.meromorphic.fun_pow
  have hFn0 : ¬ (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] 0 := fun h0 ↦ by
    have hbot : ∀ᶠ _ : ℂ in codiscrete ℂ, False := by
      filter_upwards [h0, codiscrete_ne_zero_of_meromorphic hf.meromorphic
        hf.not_codiscrete_zero] with z hz hfz
      exact pow_ne_zero n hfz hz
    exact (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp hbot 0)).elim
      fun _ hc ↦ hc
  have hF0 : ¬ (fun z ↦ f z ^ n / a z) =ᶠ[codiscrete ℂ] 0 := fun h0 ↦ hFn0 (by
    filter_upwards [h0, codiscrete_ne_zero_of_meromorphic ha ha0] with z hz haz
    exact (div_eq_zero_iff.mp hz).resolve_right haz)
  rw [← truncatedLogCounting_valDivisor, ← truncatedLogCounting_valDivisor f ⊤,
    ← truncatedLogCounting_valDivisor a 0, ← Pi.add_apply, ← map_add]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply, valDivisor_top, valDivisor_zero,
    Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.posPart_apply]
  simp only [negPart_def, posPart_def]
  have hne_F : meromorphicOrderAt (fun w ↦ f w ^ n / a w) z ≠ ⊤ := fun ht ↦
    hF0 (((hfn_m.fun_div ha).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
  have hne_a : meromorphicOrderAt a z ≠ ⊤ := fun ht ↦
    ha0 ((ha.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
  lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with m hm
  lift meromorphicOrderAt a z to ℤ using hne_a with k hk
  lift meromorphicOrderAt (fun w ↦ f w ^ n / a w) z to ℤ using hne_F with u hu
  have hord : u = (n : ℤ) * m - k := by
    have hpow : meromorphicOrderAt (f ^ n) z = (((n : ℤ) * m : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_pow (hf.meromorphic z), ← hm]; norm_cast
    have hdiv : meromorphicOrderAt ((f ^ n) / a) z = (((n : ℤ) * m - k : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_div ((hf.meromorphic z).pow n) (ha z), hpow, ← hk]; rfl
    exact_mod_cast hu.trans hdiv
  rw [divisor_apply (hfn_m.fun_div ha).meromorphicOn (mem_univ z), ← hu, WithTop.untop₀_coe,
    divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe,
    divisor_apply ha.meromorphicOn (mem_univ z), ← hk, WithTop.untop₀_coe]
  rcases le_or_gt 0 m with hm_nn | hm_neg
  · have hnm : 0 ≤ (n : ℤ) * m := mul_nonneg (Int.natCast_nonneg n) hm_nn
    omega
  · omega

private lemma truncatedLogCounting_diffMonomial_div_top_le {f a : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (M : DiffMonomial) {r : ℝ} (hr1 : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ M.eval f z / a z) ⊤ r ≤
      truncatedLogCounting f ⊤ r + truncatedLogCounting a 0 r := by
  by_cases hM0 : M.eval f =ᶠ[codiscrete ℂ] 0
  · have hG0 : (fun z ↦ M.eval f z / a z) =ᶠ[codiscrete ℂ] 0 :=
      hM0.mono fun z hz ↦ by dsimp only; rw [hz, Pi.zero_apply, zero_div]
    have hdz : valDivisor (0 : ℂ → ℂ) ⊤ = 0 := by
      rw [valDivisor_top]; change (divisor (fun _ : ℂ ↦ (0 : ℂ)) univ)⁻ = 0
      rw [divisor_const (0 : ℂ)]; simp
    rw [truncatedLogCounting_congr_codiscrete hG0, ← pTruncatedLogCounting_one,
      pTruncatedLogCounting_eq_truncate_logCounting, hdz,
      Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]
    exact add_nonneg (truncatedLogCounting_nonneg hr1) (truncatedLogCounting_nonneg hr1)
  · have hMm : Meromorphic (M.eval f) := M.meromorphic_eval hf.meromorphic
    have hG0 : ¬ (fun z ↦ M.eval f z / a z) =ᶠ[codiscrete ℂ] 0 := fun h0 ↦ hM0 (by
      filter_upwards [h0, codiscrete_ne_zero_of_meromorphic ha ha0] with z hz haz
      exact (div_eq_zero_iff.mp hz).resolve_right haz)
    rw [← truncatedLogCounting_valDivisor, ← truncatedLogCounting_valDivisor f ⊤,
      ← truncatedLogCounting_valDivisor a 0, ← Pi.add_apply, ← map_add]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate_apply, valDivisor_top, valDivisor_zero,
      Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.posPart_apply]
    simp only [negPart_def, posPart_def]
    have hne_G : meromorphicOrderAt (fun w ↦ M.eval f w / a w) z ≠ ⊤ := fun ht ↦
      hG0 (((hMm.fun_div ha).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
    have hne_M : meromorphicOrderAt (M.eval f) z ≠ ⊤ := fun ht ↦
      hM0 ((hMm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
    have hne_a : meromorphicOrderAt a z ≠ ⊤ := fun ht ↦
      ha0 ((ha.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
    lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with m hm
    lift meromorphicOrderAt (M.eval f) z to ℤ using hne_M with v hv
    lift meromorphicOrderAt a z to ℤ using hne_a with k hk
    lift meromorphicOrderAt (fun w ↦ M.eval f w / a w) z to ℤ using hne_G with u hu
    have hord : u = v - k := by
      have hdiv : meromorphicOrderAt (M.eval f / a) z = ((v - k : ℤ) : WithTop ℤ) := by
        rw [meromorphicOrderAt_div (hMm z) (ha z), ← hv, ← hk]; rfl
      exact_mod_cast hu.trans hdiv
    rw [divisor_apply (hMm.fun_div ha).meromorphicOn (mem_univ z), ← hu, WithTop.untop₀_coe,
      divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe,
      divisor_apply ha.meromorphicOn (mem_univ z), ← hk, WithTop.untop₀_coe]
    rcases le_or_gt 0 m with hm_nn | hm_neg
    · have hv_nn : 0 ≤ v := by
        have hMnn := M.meromorphicOrderAt_eval_of_nonneg hf.meromorphic
          (by rw [← hm]; exact_mod_cast hm_nn)
        simpa [← hv] using hMnn
      omega
    · omega

private lemma pTruncatedLogCounting_div_zero_le {g a : ℂ → ℂ} (hg : Meromorphic g)
    (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) (p : ℕ) {r : ℝ} (hr1 : 1 ≤ r) :
    pTruncatedLogCounting (fun z ↦ g z / a z) 0 p r ≤
      pTruncatedLogCounting g 0 p r + (p : ℝ) * truncatedLogCounting a ⊤ r := by
  by_cases hg0 : g =ᶠ[codiscrete ℂ] 0
  · have hq0 : (fun z ↦ g z / a z) =ᶠ[codiscrete ℂ] 0 :=
      hg0.mono fun z hz ↦ by dsimp only; rw [hz, Pi.zero_apply, zero_div]
    have hdz : valDivisor (0 : ℂ → ℂ) 0 = 0 := by
      rw [valDivisor_zero]; change (divisor (fun _ : ℂ ↦ (0 : ℂ)) univ)⁺ = 0
      rw [divisor_const (0 : ℂ)]; simp
    rw [pTruncatedLogCounting_congr_codiscrete hq0, pTruncatedLogCounting_eq_truncate_logCounting,
      hdz, Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]
    exact add_nonneg (pTruncatedLogCounting_nonneg g 0 p hr1)
      (mul_nonneg (Nat.cast_nonneg p) (truncatedLogCounting_nonneg hr1))
  · have hq0 : ¬ (fun z ↦ g z / a z) =ᶠ[codiscrete ℂ] 0 := fun h0 ↦ hg0 (by
      filter_upwards [h0, codiscrete_ne_zero_of_meromorphic ha ha0] with z hz haz
      exact (div_eq_zero_iff.mp hz).resolve_right haz)
    rw [pTruncatedLogCounting_eq_truncate_logCounting,
      pTruncatedLogCounting_eq_truncate_logCounting, ← truncatedLogCounting_valDivisor a ⊤]
    have hnsmul : (p : ℝ) * ((valDivisor a ⊤).truncate₁).logCounting r =
        (p • (valDivisor a ⊤).truncate₁).logCounting r := by
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    rw [hnsmul, ← Pi.add_apply, ← map_add]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
    have htr_at : (p • (valDivisor a ⊤).truncate₁) z = (p : ℤ) * min (valDivisor a ⊤ z) 1 := by
      rw [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
        Function.locallyFinsuppWithin.truncate_apply]
    change min (valDivisor (fun w ↦ g w / a w) 0 z) (p : ℤ) ≤
      min (valDivisor g 0 z) (p : ℤ) + (p • (valDivisor a ⊤).truncate₁) z
    rw [htr_at]
    have hne_g : meromorphicOrderAt g z ≠ ⊤ := fun ht ↦
      hg0 ((hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
    have hne_a : meromorphicOrderAt a z ≠ ⊤ := fun ht ↦
      ha0 ((ha.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
    have hne_q : meromorphicOrderAt (fun w ↦ g w / a w) z ≠ ⊤ := fun ht ↦
      hq0 (((hg.fun_div ha).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
    lift meromorphicOrderAt g z to ℤ using hne_g with m hm
    lift meromorphicOrderAt a z to ℤ using hne_a with k hk
    lift meromorphicOrderAt (fun w ↦ g w / a w) z to ℤ using hne_q with u hu
    have hord : u = m - k := by
      have hdiv : meromorphicOrderAt (g / a) z = ((m - k : ℤ) : WithTop ℤ) := by
        rw [meromorphicOrderAt_div (hg z) (ha z), ← hm, ← hk]; rfl
      exact_mod_cast hu.trans hdiv
    have hvq : valDivisor (fun w ↦ g w / a w) 0 z = max u 0 := by
      rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply (hg.fun_div ha).meromorphicOn (mem_univ z), ← hu, WithTop.untop₀_coe,
        posPart_def]
    have hvg : valDivisor g 0 z = max m 0 := by
      rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply hg.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe, posPart_def]
    have hva : valDivisor a ⊤ z = max (-k) 0 := by
      rw [valDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
        divisor_apply ha.meromorphicOn (mem_univ z), ← hk, WithTop.untop₀_coe, negPart_def]
    rw [hvq, hvg, hva]
    rcases le_or_gt 0 k with hk_nn | hk_neg
    · have hmin0 : min (max (-k) 0) 1 = 0 := by omega
      rw [hmin0, mul_zero, add_zero]
      omega
    · have hmin1 : min (max (-k) 0) 1 = 1 := by omega
      rw [hmin1, mul_one]
      omega

private lemma truncatedLogCounting_pow_zero_eq {f : ℂ → ℂ} (hf : Meromorphic f) {n : ℕ}
    (hn : 1 ≤ n) (r : ℝ) :
    truncatedLogCounting (fun z ↦ f z ^ n) 0 r = truncatedLogCounting f 0 r := by
  by_cases hf0 : f =ᶠ[codiscrete ℂ] 0
  · have hn0 : n ≠ 0 := by omega
    have hfn0 : (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] 0 := hf0.mono fun z hz ↦ by simp [hz, hn0]
    rw [truncatedLogCounting_congr_codiscrete hfn0, truncatedLogCounting_congr_codiscrete hf0]
  · have hdiv : (valDivisor (fun z ↦ f z ^ n) 0).truncate₁ = (valDivisor f 0).truncate₁ := by
      ext z
      simp only [Function.locallyFinsuppWithin.truncate_apply, valDivisor_zero,
        Function.locallyFinsuppWithin.posPart_apply]
      change min (max (divisor (f ^ n) univ z) 0) 1 = min (max (divisor f univ z) 0) 1
      rw [divisor_pow hf.meromorphicOn n, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
        nsmul_eq_mul]
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      rcases le_or_gt (divisor f univ z) 0 with hle | hpos
      · have hmul : (n : ℤ) * divisor f univ z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hle
        omega
      · have hmul : 1 ≤ (n : ℤ) * divisor f univ z := one_le_mul_of_one_le_of_one_le hn1 hpos
        omega
    rw [← truncatedLogCounting_valDivisor, ← truncatedLogCounting_valDivisor f 0, hdiv]

private lemma reducedCountingLeft_top_add_symm_le {F G a : ℂ → ℂ} (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG_top : SharesWeightedOn F G ⊤ 0 {z | meromorphicOrderAt a z = 0}) {r : ℝ}
    (hr1 : 1 ≤ r) :
    reducedCountingLeft F G ⊤ r + reducedCountingLeft G F ⊤ r ≤
      truncatedLogCounting F ⊤ r + (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G ⊤
  obtain ⟨D_LG, hD_LG, hLG⟩ := exists_divisor_reducedCountingLeft G F ⊤
  have him := (sharesWeightedOn_zero_iff F G ⊤ _).mp hFG_top
  rw [hLF, hLG, ← truncatedLogCounting_valDivisor F ⊤, ← truncatedLogCounting_valDivisor a 0,
    ← truncatedLogCounting_valDivisor a ⊤]
  simp only [← Pi.add_apply, ← map_add]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply, hD_LF z, hD_LG z]
  have hF_nn := valDivisor_apply_nonneg F ⊤ z
  have hG_nn := valDivisor_apply_nonneg G ⊤ z
  have ha0_tr : 0 ≤ min (valDivisor a 0 z) 1 := le_min (valDivisor_apply_nonneg a 0 z) zero_le_one
  have hat_tr : 0 ≤ min (valDivisor a ⊤ z) 1 := le_min (valDivisor_apply_nonneg a ⊤ z) zero_le_one
  by_cases hza : meromorphicOrderAt a z = 0
  · have hiff := him z hza
    split_ifs <;> omega
  · have hntop : meromorphicOrderAt a z ≠ ⊤ := fun ht ↦
      ha0 ((ha.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hntop
    have hm0 : m ≠ 0 := fun h0 ↦ hza (by rw [← hm, h0]; rfl)
    have hv0 : valDivisor a 0 z = max m 0 := by
      rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply ha.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe, posPart_def]
    have hvt : valDivisor a ⊤ z = max (-m) 0 := by
      rw [valDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
        divisor_apply ha.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe, negPart_def]
    rw [hv0, hvt]
    have hF_tr : 0 ≤ min (valDivisor F ⊤ z) 1 := le_min hF_nn zero_le_one
    split_ifs <;> omega

/-! ### Non-Constancy of `G = M[f] / a` and Deficiency Contradiction Helpers -/

private lemma theta_sum_le_two_sub_contradiction {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (M : DiffMonomial) (hMk : M.order = k)
    (hM_exp : 1 ≤ M.exp k) (hle : ramificationIndex ⊤ f + ramificationIndex 0 f ≤ 2 - (n : ℝ))
    {l : ℕ∞}
    (hcond :
      (2 ≤ l ∧ (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        3 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 1 ∧ (7 / 2 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (1 / 2 : ℝ) * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        4 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          2 * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f +
          (M.degree : ℝ) * deficiencyP (1 + k) 0 f >
        8 + 2 * (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ))) :
    False := by
  obtain ⟨hdeg1, _, hlam1, _, hwt⟩ := diffMonomial_order_pos_bounds hk M hMk hM_exp
  have hx0 : 0 ≤ ramificationIndex ⊤ f := ramificationIndex_nonneg hf ⊤
  have hy0 : 0 ≤ ramificationIndex 0 f := ramificationIndex_nonneg hf 0
  have hd_mu_le : deficiencyP (muStar n 2) 0 f ≤ ramificationIndex 0 f := by
    rw [ramificationIndex_eq_deficiencyP_one]
    exact deficiencyP_anti_mono_p hf 0 muStar_pos
  have hd_2k_le : deficiencyP (2 + k) 0 f ≤ ramificationIndex 0 f := by
    rw [ramificationIndex_eq_deficiencyP_one]
    exact deficiencyP_anti_mono_p hf 0 (by omega)
  have hd_1k_le : deficiencyP (1 + k) 0 f ≤ ramificationIndex 0 f := by
    rw [ramificationIndex_eq_deficiencyP_one]
    exact deficiencyP_anti_mono_p hf 0 (by omega)
  have hd_mu0 : 0 ≤ deficiencyP (muStar n 2) 0 f := deficiencyP_nonneg hf 0 _
  have hd_2k0 : 0 ≤ deficiencyP (2 + k) 0 f := deficiencyP_nonneg hf 0 _
  have hd_1k0 : 0 ≤ deficiencyP (1 + k) 0 f := deficiencyP_nonneg hf 0 _
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · have hmu1 : (mu 1 2 : ℝ) = 1 := by simp [mu_def]
    have hdeg_r : (1 : ℝ) ≤ (M.degree : ℝ) := by exact_mod_cast hdeg1
    have hlam_r : (1 : ℝ) ≤ (M.lambda : ℝ) := by exact_mod_cast hlam1
    have hwt_r : (M.weight : ℝ) = (M.degree : ℝ) + (M.lambda : ℝ) := by exact_mod_cast hwt
    have hdx0 : 0 ≤ (M.degree : ℝ) * ramificationIndex ⊤ f := mul_nonneg (by positivity) hx0
    have hly0 : 0 ≤ (M.lambda : ℝ) * ramificationIndex 0 f := mul_nonneg (by positivity) hy0
    simp only [Nat.cast_one] at hle
    rcases hcond with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
    · simp only [Nat.cast_one, hmu1, one_mul] at hc
      have h2 := mul_le_mul_of_nonneg_left hd_2k_le (Nat.cast_nonneg M.degree)
      have hmul := mul_le_mul_of_nonneg_left hle
        (by positivity : (0 : ℝ) ≤ 3 + (M.degree : ℝ) + (M.lambda : ℝ))
      have hexp : (3 + (M.degree : ℝ) + (M.lambda : ℝ)) *
            (ramificationIndex ⊤ f + ramificationIndex 0 f) =
          (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f + ramificationIndex 0 f +
            (M.degree : ℝ) * ramificationIndex 0 f +
            (M.degree : ℝ) * ramificationIndex ⊤ f +
            (M.lambda : ℝ) * ramificationIndex 0 f + 2 * ramificationIndex 0 f := by ring
      rw [hexp] at hmul
      linarith
    · simp only [Nat.cast_one, hmu1, one_mul] at hc
      have h2 := mul_le_mul_of_nonneg_left hd_2k_le (Nat.cast_nonneg M.degree)
      have hmul := mul_le_mul_of_nonneg_left hle
        (by positivity : (0 : ℝ) ≤ 4 + (M.degree : ℝ) + (M.lambda : ℝ))
      have hexp : (4 + (M.degree : ℝ) + (M.lambda : ℝ)) *
            (ramificationIndex ⊤ f + ramificationIndex 0 f) =
          (7 / 2 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
            (1 / 2 : ℝ) * ramificationIndex 0 f + ramificationIndex 0 f +
            (M.degree : ℝ) * ramificationIndex 0 f +
            (1 / 2 : ℝ) * ramificationIndex ⊤ f + (M.degree : ℝ) * ramificationIndex ⊤ f +
            (5 / 2 : ℝ) * ramificationIndex 0 f + (M.lambda : ℝ) * ramificationIndex 0 f := by
        ring
      rw [hexp] at hmul
      linarith
    · simp only [Nat.cast_one, hmu1, one_mul] at hc
      have h2 := mul_le_mul_of_nonneg_left hd_2k_le (Nat.cast_nonneg M.degree)
      have h3 := mul_le_mul_of_nonneg_left hd_1k_le (Nat.cast_nonneg M.degree)
      have hmul := mul_le_mul_of_nonneg_left hle
        (by positivity : (0 : ℝ) ≤ 8 + 2 * (M.degree : ℝ) + 2 * (M.lambda : ℝ))
      have hexp : (8 + 2 * (M.degree : ℝ) + 2 * (M.lambda : ℝ)) *
            (ramificationIndex ⊤ f + ramificationIndex 0 f) =
          (6 + 2 * (M.lambda : ℝ)) * ramificationIndex ⊤ f + 2 * ramificationIndex 0 f +
            ramificationIndex 0 f + (M.degree : ℝ) * ramificationIndex 0 f +
            (M.degree : ℝ) * ramificationIndex 0 f + 2 * ramificationIndex ⊤ f +
            2 * ((M.degree : ℝ) * ramificationIndex ⊤ f) + 5 * ramificationIndex 0 f +
            2 * ((M.lambda : ℝ) * ramificationIndex 0 f) := by
        ring
      rw [hexp] at hmul
      linarith
  · have hx_zero : ramificationIndex ⊤ f = 0 := by norm_num at hle; linarith
    have hy_zero : ramificationIndex 0 f = 0 := by norm_num at hle; linarith
    have hmu_zero : deficiencyP (muStar 2 2) 0 f = 0 := by linarith
    have h2k_zero : deficiencyP (2 + k) 0 f = 0 := by linarith
    have h1k_zero : deficiencyP (1 + k) 0 f = 0 := by linarith
    have hwt_r : (2 : ℝ) ≤ (M.weight : ℝ) := by exact_mod_cast (by omega : 2 ≤ M.weight)
    have hmu2 : (mu 2 2 : ℝ) = 2 := by simp [mu_def]
    rcases hcond with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;>
      · simp only [hx_zero, hy_zero, hmu_zero, h2k_zero, h1k_zero, hmu2] at hc
        linarith
  · have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith

private lemma isNonconstantMeromorphic_diffMonomial_div {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (M : DiffMonomial) (hMk : M.order = k)
    (hM_exp : 1 ≤ M.exp k) {a : ℂ → ℂ} (ha : IsSmallFunction f a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) {l : ℕ∞}
    (hshare : SharesSmallFunWeighted (fun z ↦ f z ^ n) (M.eval f) a l)
    (hcond :
      (2 ≤ l ∧ (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        3 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 1 ∧ (7 / 2 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (1 / 2 : ℝ) * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        4 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          2 * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f +
          (M.degree : ℝ) * deficiencyP (1 + k) 0 f >
        8 + 2 * (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ))) :
    IsNonconstantMeromorphic (fun z ↦ M.eval f z / a z) := by
  let F : ℂ → ℂ := fun z ↦ f z ^ n / a z
  let G : ℂ → ℂ := fun z ↦ M.eval f z / a z
  have hG_m : Meromorphic G := (M.meromorphic_eval hf.meromorphic).fun_div ha.meromorphic
  refine (isNonconstantMeromorphic_def G).mpr ⟨hG_m, ?_⟩
  rintro ⟨c, hc⟩
  have hF_prop := isFiniteMeasureSmallError_characteristic_smallFun_nonconstant hf ha ha0 hn
  have hF_nc : IsNonconstantMeromorphic F := (hF_prop (fun _ ↦ 0)).1
  have hval_c1 : valDivisor (fun _ : ℂ ↦ c) 1 = 0 := by
    change valDivisor (fun _ : ℂ ↦ c) ((1 : ℂ) : WithTop ℂ) = 0
    rw [valDivisor_coe, divisor_const (c - 1)]; simp
  have hval_G1 : valDivisor G 1 = 0 := (valDivisor_congr_codiscrete hc 1).trans hval_c1
  have hFG_10 : SharesWeightedOn F G 1 0 {z | meromorphicOrderAt a z = 0} :=
    (sharesWeightedOn_div_one_of_sharesSmallFunWeighted (hf.meromorphic.fun_pow (n := n))
      (M.meromorphic_eval hf.meromorphic) ha.meromorphic hshare).mono_weight bot_le
  have him := (sharesWeightedOn_zero_iff F G 1 _).mp hFG_10
  have hN1_F : ∀ {r : ℝ}, 1 ≤ r →
      truncatedLogCounting F 1 r ≤ truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r := by
    intro r hr1
    rw [← truncatedLogCounting_valDivisor F 1, ← truncatedLogCounting_valDivisor a 0,
      ← truncatedLogCounting_valDivisor a ⊤, ← Pi.add_apply, ← map_add]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate_apply]
    have ha0_tr : 0 ≤ min (valDivisor a 0 z) 1 := le_min (valDivisor_apply_nonneg a 0 z) zero_le_one
    have hat_tr : 0 ≤ min (valDivisor a ⊤ z) 1 := le_min (valDivisor_apply_nonneg a ⊤ z) zero_le_one
    by_cases hza : meromorphicOrderAt a z = 0
    · have h0 : valDivisor F 1 z ≤ 0 := by
        have hF_pos := (him z hza).mp
        rw [hval_G1, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] at hF_pos
        have := valDivisor_apply_nonneg F 1 z
        omega
      have := valDivisor_apply_nonneg F 1 z
      omega
    · have hntop : meromorphicOrderAt a z ≠ ⊤ := fun ht ↦
        ha0 ((ha.meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, ht⟩)
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hntop
      have hm0 : m ≠ 0 := fun h0 ↦ hza (by rw [← hm, h0]; rfl)
      have hv0 : valDivisor a 0 z = max m 0 := by
        rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply ha.meromorphic.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe,
          posPart_def]
      have hvt : valDivisor a ⊤ z = max (-m) 0 := by
        rw [valDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
          divisor_apply ha.meromorphic.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe,
          negPart_def]
      rw [hv0, hvt]
      omega
  obtain ⟨RF_smt, hRF_smt, hF_smt⟩ :=
    secondMainTheorem_truncated_isFiniteMeasureSmallError hF_nc {0, 1}
  have hRF_f : IsFiniteMeasureSmallError f RF_smt := ((hF_prop RF_smt).2).mpr hRF_smt
  have hF_char := characteristic_pow_div_sub_isFiniteMeasureSmallError hf ha ha0 n
  have ha_cnt := isFiniteMeasureSmallError_truncatedLogCounting_zero_add_top hf ha
  let Rtot : ℝ → ℝ := fun r ↦
    -(characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) +
      2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) + RF_smt r
  have hRtot : IsFiniteMeasureSmallError f Rtot :=
    (hF_char.neg.add (ha_cnt.const_mul 2)).add hRF_f
  have hmain_le : ∀ᶠ r in atTop,
      (n : ℝ) * characteristic f ⊤ r ≤
        truncatedLogCounting f ⊤ r + truncatedLogCounting f 0 r + Rtot r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hF_smt] with r hr1 hrF
    rw [Finset.card_pair zero_ne_one, Finset.sum_pair zero_ne_one, WithTop.coe_zero,
      WithTop.coe_one] at hrF
    norm_num at hrF
    have ht_top := truncatedLogCounting_pow_div_top_le hf ha.meromorphic ha0 n hr1
    have ht_zero := pTruncatedLogCounting_div_zero_le (hf.meromorphic.fun_pow (n := n))
      ha.meromorphic ha0 1 hr1
    simp only [pTruncatedLogCounting_one, Nat.cast_one, one_mul] at ht_zero
    rw [truncatedLogCounting_pow_zero_eq hf.meromorphic hn r] at ht_zero
    have ht_one := hN1_F hr1
    dsimp only [Rtot]
    linarith
  have hsum_le : ramificationIndex ⊤ f + ramificationIndex 0 f ≤ 2 - (n : ℝ) := by
    by_contra! hgt
    set Δ : ℝ := ramificationIndex ⊤ f + ramificationIndex 0 f - (2 - (n : ℝ))
    have hΔ : 0 < Δ := sub_pos.mpr hgt
    have hev_top := eventually_truncatedLogCounting_le_of_ramificationIndex hf ⊤ (ε := Δ / 4)
      (by linarith)
    have hev_zero := eventually_truncatedLogCounting_le_of_ramificationIndex hf 0 (ε := Δ / 4)
      (by linarith)
    refine contradiction_of_pos_mul_characteristic_le_smallError hf hRtot (c := Δ / 2)
      (by linarith) ?_
    filter_upwards [hmain_le, hev_top, hev_zero] with r hrm hrt hrz
    linarith
  exact theta_sum_le_two_sub_contradiction hk hn hf M hMk hM_exp hsum_le hcond

/-! ### Deficiency-vs-Counting Contradiction Helper -/

private lemma contradiction_of_deficiency_counting_lt {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    {n k : ℕ} {c_top c_zero c_mu c_p2 c_p1 : ℝ} (hc_top : 0 ≤ c_top) (hc_zero : 0 ≤ c_zero)
    (hc_mu : 0 ≤ c_mu) (hc_p2 : 0 ≤ c_p2) (hc_p1 : 0 ≤ c_p1) {S : ℝ → ℝ}
    (hS : IsFiniteMeasureSmallError f S)
    (hle : ∀ᶠ r in atTop,
      (n : ℝ) * characteristic f ⊤ r ≤
        c_top * truncatedLogCounting f ⊤ r + c_zero * truncatedLogCounting f 0 r +
          c_mu * pTruncatedLogCounting f 0 (muStar n 2) r +
          c_p2 * pTruncatedLogCounting f 0 (2 + k) r +
          c_p1 * pTruncatedLogCounting f 0 (1 + k) r + S r)
    (hlt :
      c_top * (1 - ramificationIndex ⊤ f) + c_zero * (1 - ramificationIndex 0 f) +
        c_mu * (1 - deficiencyP (muStar n 2) 0 f) + c_p2 * (1 - deficiencyP (2 + k) 0 f) +
        c_p1 * (1 - deficiencyP (1 + k) 0 f) < (n : ℝ)) :
    False := by
  set L : ℝ :=
    c_top * (1 - ramificationIndex ⊤ f) + c_zero * (1 - ramificationIndex 0 f) +
      c_mu * (1 - deficiencyP (muStar n 2) 0 f) + c_p2 * (1 - deficiencyP (2 + k) 0 f) +
      c_p1 * (1 - deficiencyP (1 + k) 0 f)
  set Δ : ℝ := (n : ℝ) - L
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  set K : ℝ := c_top + c_zero + c_mu + c_p2 + c_p1 + 1
  have hK : 0 < K := by linarith
  set ε : ℝ := Δ / (2 * K)
  have hε : 0 < ε := div_pos hΔ (by positivity)
  have hεK : (c_top + c_zero + c_mu + c_p2 + c_p1) * ε ≤ Δ / 2 := by
    have hK_le : c_top + c_zero + c_mu + c_p2 + c_p1 ≤ K := by dsimp [K]; linarith
    have h1 : (c_top + c_zero + c_mu + c_p2 + c_p1) * ε ≤ K * ε :=
      mul_le_mul_of_nonneg_right hK_le hε.le
    have hKε : K * ε = Δ / 2 := by dsimp only [ε]; field_simp [hK.ne']
    linarith
  refine contradiction_of_pos_mul_characteristic_le_smallError hf hS (c := Δ / 2)
    (by linarith) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hle,
    eventually_truncatedLogCounting_le_of_ramificationIndex hf ⊤ hε,
    eventually_truncatedLogCounting_le_of_ramificationIndex hf 0 hε,
    eventually_pTruncatedLogCounting_le_of_deficiencyP hf 0 (muStar n 2) hε,
    eventually_pTruncatedLogCounting_le_of_deficiencyP hf 0 (2 + k) hε,
    eventually_pTruncatedLogCounting_le_of_deficiencyP hf 0 (1 + k) hε] with
      r hr1 hr h1 h2 h3 h4 h5
  have m1 := mul_le_mul_of_nonneg_left h1 hc_top
  have m2 := mul_le_mul_of_nonneg_left h2 hc_zero
  have m3 := mul_le_mul_of_nonneg_left h3 hc_mu
  have m4 := mul_le_mul_of_nonneg_left h4 hc_p2
  have m5 := mul_le_mul_of_nonneg_left h5 hc_p1
  have hcomb : (c_top * (1 - ramificationIndex ⊤ f + ε) +
      c_zero * (1 - ramificationIndex 0 f + ε) +
      c_mu * (1 - deficiencyP (muStar n 2) 0 f + ε) +
      c_p2 * (1 - deficiencyP (2 + k) 0 f + ε) +
      c_p1 * (1 - deficiencyP (1 + k) 0 f + ε)) * characteristic f ⊤ r ≤
      ((n : ℝ) - Δ / 2) * characteristic f ⊤ r := by
    have hcoeff : c_top * (1 - ramificationIndex ⊤ f + ε) +
        c_zero * (1 - ramificationIndex 0 f + ε) +
        c_mu * (1 - deficiencyP (muStar n 2) 0 f + ε) +
        c_p2 * (1 - deficiencyP (2 + k) 0 f + ε) +
        c_p1 * (1 - deficiencyP (1 + k) 0 f + ε) ≤ (n : ℝ) - Δ / 2 := by
      dsimp only [Δ, L]; linarith
    have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
    exact mul_le_mul_of_nonneg_right hcoeff hT_nn
  linarith

/-! ### Main Theorem (`Theorem 1.1`) and Corollaries (`Theorem D`, `Theorem F`, `Theorem C`) -/

private lemma theorem_1_1_case_H_ne_zero {k n : ℕ} (hn : 1 ≤ n) {f a : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (M : DiffMonomial) (hMk : M.order = k)
    (ha : IsSmallFunction f a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hF_nc : IsNonconstantMeromorphic (fun z ↦ f z ^ n / a z))
    (hG_nc : IsNonconstantMeromorphic (fun z ↦ M.eval f z / a z))
    (hS_F2f : ∀ S, IsFiniteMeasureSmallError (fun z ↦ f z ^ n / a z) S →
      IsFiniteMeasureSmallError f S)
    (hS_G2f : ∀ S, IsFiniteMeasureSmallError (fun z ↦ M.eval f z / a z) S →
      IsFiniteMeasureSmallError f S)
    {l : ℕ∞}
    (hFG_one : SharesWeightedOn (fun z ↦ f z ^ n / a z) (fun z ↦ M.eval f z / a z) 1 l
      {z | meromorphicOrderAt a z = 0})
    (hFG_top : SharesWeightedOn (fun z ↦ f z ^ n / a z) (fun z ↦ M.eval f z / a z) ⊤ 0
      {z | meromorphicOrderAt a z = 0})
    (hH : ¬ auxH (fun z ↦ f z ^ n / a z) (fun z ↦ M.eval f z / a z) =ᶠ[codiscrete ℂ] 0)
    (hcond :
      (2 ≤ l ∧ (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        3 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 1 ∧ (7 / 2 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (1 / 2 : ℝ) * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        4 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          2 * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f +
          (M.degree : ℝ) * deficiencyP (1 + k) 0 f >
        8 + 2 * (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ))) :
    False := by
  let F : ℂ → ℂ := fun z ↦ f z ^ n / a z
  let G : ℂ → ℂ := fun z ↦ M.eval f z / a z
  have hwt := M.weight_eq_degree_add_lambda
  have ha_F : IsSmallFunction F a := (isSmallFunction_def F a).mpr
    ⟨ha.meromorphic, (isFiniteMeasureSmallError_characteristic_smallFun_nonconstant
      hf ha ha0 hn (characteristic a ⊤)).2.mp ha.isFiniteMeasureSmallError⟩
  obtain ⟨RF_smt, hRF_smt, hF_smt⟩ :=
    secondMainTheorem_ramification_isFiniteMeasureSmallError hF_nc {0, 1}
  obtain ⟨RG_smt, hRG_smt, hG_smt⟩ :=
    secondMainTheorem_ramification_isFiniteMeasureSmallError hG_nc {0, 1}
  obtain ⟨R₁₃F, R₁₃G, hR₁₃F, hR₁₃G, h13⟩ :=
    truncatedLogCounting_one_add_le_auxH_of_isSmallFunction hF_nc hG_nc ha_F ha0 hFG_one hH
  obtain ⟨RG_fmt, hRG_fmt, hG_fmt⟩ := firstMainTheorem_isFiniteMeasureSmallError hG_nc 1
  have ha_cnt := isFiniteMeasureSmallError_truncatedLogCounting_zero_add_top hf ha
  have hF_char := characteristic_pow_div_sub_isFiniteMeasureSmallError hf ha ha0 n
  obtain ⟨RM1, hRM1, hM_p1⟩ := pTruncatedLogCounting_diffMonomial_zero_le hf M 1
  obtain ⟨RM2, hRM2, hM_p2⟩ := pTruncatedLogCounting_diffMonomial_zero_le hf M 2
  rw [hMk] at hM_p1 hM_p2
  let R28 : ℝ → ℝ := fun r ↦
    RF_smt r + RG_smt r + R₁₃F r + R₁₃G r +
      (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r)
  have hR28 : IsFiniteMeasureSmallError f R28 :=
    ((((hS_F2f RF_smt hRF_smt).add (hS_G2f RG_smt hRG_smt)).add
      (hS_F2f R₁₃F hR₁₃F)).add (hS_G2f R₁₃G hR₁₃G)).add ha_cnt
  have h28 : ∀ᶠ r in atTop,
      characteristic F ⊤ r + characteristic G ⊤ r ≤
        2 * truncatedLogCounting F ⊤ r + truncatedLogCounting G ⊤ r +
          pTruncatedLogCounting F 0 2 r + pTruncatedLogCounting G 0 2 r +
          reducedCountingEqualGeTwo F G 1 r + 2 * reducedCountingLeft F G 1 r +
          2 * reducedCountingLeft G F 1 r + truncatedLogCounting G 1 r + R28 r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hF_smt, hG_smt, h13] with
        r hr1 hrF hrG hr13
    rw [Finset.card_pair zero_ne_one, ← zeroDerivAvoid_eq_logCounting_deriv_sub hF_nc,
      Finset.sum_pair zero_ne_one, WithTop.coe_zero, WithTop.coe_one] at hrF
    rw [Finset.card_pair zero_ne_one, ← zeroDerivAvoid_eq_logCounting_deriv_sub hG_nc,
      Finset.sum_pair zero_ne_one, WithTop.coe_zero, WithTop.coe_one] at hrG
    rw [show ((2 : ℕ) : ℝ) - 1 = 1 from by norm_num, one_mul] at hrF hrG
    change characteristic F ⊤ r ≤ truncatedLogCounting F ⊤ r +
      (truncatedLogCounting F 0 r + truncatedLogCounting F 1 r) -
      zeroDerivAvoid F {0, 1} r + RF_smt r at hrF
    change characteristic G ⊤ r ≤ truncatedLogCounting G ⊤ r +
      (truncatedLogCounting G 0 r + truncatedLogCounting G 1 r) -
      zeroDerivAvoid G {0, 1} r + RG_smt r at hrG
    have hH_bd := logCounting_auxH_top_le_of_shares_top hF_nc hG_nc ha.meromorphic ha0
      hFG_one hFG_top hr1
    have hZF := reducedZeroDerivAvoid_le_zeroDerivAvoid F {0, 1} hr1
    have hZG := reducedZeroDerivAvoid_le_zeroDerivAvoid G {0, 1} hr1
    have hp2F := pTruncatedLogCounting_two F 0 r
    have hp2G := pTruncatedLogCounting_two G 0 r
    dsimp only [R28]
    linarith
  have hG1_bd : ∀ᶠ r in atTop, logCounting G 1 r ≤ characteristic G ⊤ r + RG_fmt r := by
    filter_upwards [hG_fmt] with r hrG
    have hp : 0 ≤ proximity G 1 r := proximity_nonneg r
    linarith
  have hF_z2_bd : ∀ᶠ r in atTop,
      pTruncatedLogCounting F 0 2 r ≤
        (mu n 2 : ℝ) * pTruncatedLogCounting f 0 (muStar n 2) r +
          2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have h1 := pTruncatedLogCounting_div_zero_le (hf.meromorphic.fun_pow (n := n))
      ha.meromorphic ha0 2 hr1
    have h2 := pTruncatedLogCounting_pow_zero_le hf.meromorphic hn (by decide : 1 ≤ 2) hr1
    have hnn : 0 ≤ truncatedLogCounting a 0 r := truncatedLogCounting_nonneg hr1
    change pTruncatedLogCounting F 0 2 r ≤
      pTruncatedLogCounting (fun i ↦ f i ^ n) 0 2 r + (2 : ℕ) * truncatedLogCounting a ⊤ r at h1
    change pTruncatedLogCounting (fun i ↦ f i ^ n) 0 2 r ≤
      (mu n 2 : ℝ) * pTruncatedLogCounting f 0 (muStar n 2) r at h2
    push_cast at h1
    linarith
  have hG_z2_bd : ∀ᶠ r in atTop,
      pTruncatedLogCounting G 0 2 r ≤
        (M.degree : ℝ) * pTruncatedLogCounting f 0 (2 + k) r +
          (M.lambda : ℝ) * truncatedLogCounting f ⊤ r + RM2 r +
          2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hM_p2] with r hr1 hrM
    have h1 := pTruncatedLogCounting_div_zero_le (M.meromorphic_eval hf.meromorphic)
      ha.meromorphic ha0 2 hr1
    have hnn : 0 ≤ truncatedLogCounting a 0 r := truncatedLogCounting_nonneg hr1
    change pTruncatedLogCounting G 0 2 r ≤ _ at h1
    push_cast at h1
    linarith
  have hF_z1_bd : ∀ᶠ r in atTop,
      truncatedLogCounting F 0 r ≤
        truncatedLogCounting f 0 r + (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have h1 := pTruncatedLogCounting_div_zero_le (hf.meromorphic.fun_pow (n := n))
      ha.meromorphic ha0 1 hr1
    simp only [pTruncatedLogCounting_one, Nat.cast_one, one_mul] at h1
    change truncatedLogCounting F 0 r ≤ _ at h1
    rw [truncatedLogCounting_pow_zero_eq hf.meromorphic hn r] at h1
    have hnn : 0 ≤ truncatedLogCounting a 0 r := truncatedLogCounting_nonneg hr1
    linarith
  have hG_z1_bd : ∀ᶠ r in atTop,
      truncatedLogCounting G 0 r ≤
        (M.degree : ℝ) * pTruncatedLogCounting f 0 (1 + k) r +
          (M.lambda : ℝ) * truncatedLogCounting f ⊤ r + RM1 r +
          (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hM_p1] with r hr1 hrM
    have h1 := pTruncatedLogCounting_div_zero_le (M.meromorphic_eval hf.meromorphic)
      ha.meromorphic ha0 1 hr1
    simp only [pTruncatedLogCounting_one, Nat.cast_one, one_mul] at h1
    change truncatedLogCounting G 0 r ≤ _ at h1
    rw [pTruncatedLogCounting_one] at hrM
    have hnn : 0 ≤ truncatedLogCounting a 0 r := truncatedLogCounting_nonneg hr1
    linarith
  rcases hcond with ⟨hl2, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · let S : ℝ → ℝ := fun r ↦
      -(characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) + R28 r + RG_fmt r + RM2 r +
        9 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r)
    have hS : IsFiniteMeasureSmallError f S :=
      (((hF_char.neg.add hR28).add (hS_G2f RG_fmt hRG_fmt)).add hRM2).add (ha_cnt.const_mul 9)
    have hle : ∀ᶠ r in atTop,
        (n : ℝ) * characteristic f ⊤ r ≤
          (3 + (M.lambda : ℝ)) * truncatedLogCounting f ⊤ r +
            0 * truncatedLogCounting f 0 r +
            (mu n 2 : ℝ) * pTruncatedLogCounting f 0 (muStar n 2) r +
            (M.degree : ℝ) * pTruncatedLogCounting f 0 (2 + k) r +
            0 * pTruncatedLogCounting f 0 (1 + k) r + S r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), h28, hG1_bd, hF_z2_bd, hG_z2_bd] with
          r hr1 hr28 hrG1 hrFz2 hrGz2
      have hsh := reducedCountingEqualGeTwo_add_two_mul_left_add_two_mul_right_le_of_two_le hl2
        ha.meromorphic ha0 hFG_one hr1
      have hFt := truncatedLogCounting_pow_div_top_le hf ha.meromorphic ha0 n hr1
      have hGt := truncatedLogCounting_diffMonomial_div_top_le hf ha.meromorphic ha0 M hr1
      have hnn := truncatedLogCounting_nonneg (f := a) (a := ⊤) hr1
      dsimp only [S]
      linarith
    have hlt :
        (3 + (M.lambda : ℝ)) * (1 - ramificationIndex ⊤ f) +
          0 * (1 - ramificationIndex 0 f) +
          (mu n 2 : ℝ) * (1 - deficiencyP (muStar n 2) 0 f) +
          (M.degree : ℝ) * (1 - deficiencyP (2 + k) 0 f) +
          0 * (1 - deficiencyP (1 + k) 0 f) < (n : ℝ) := by
      have hwt_r : (M.weight : ℝ) = (M.degree : ℝ) + (M.lambda : ℝ) := by exact_mod_cast hwt
      linarith
    exact contradiction_of_deficiency_counting_lt hf (by positivity) le_rfl (by positivity)
      (by positivity) le_rfl hS hle hlt
  · obtain ⟨RLF, hRLF, hLF_bd⟩ :=
      reducedCountingLeft_one_le_of_one_le le_rfl hF_nc ha_F ha0 hFG_one
    let S : ℝ → ℝ := fun r ↦
      -(characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) + R28 r + RG_fmt r + RLF r +
        RM2 r + 10 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r)
    have hS : IsFiniteMeasureSmallError f S :=
      ((((hF_char.neg.add hR28).add (hS_G2f RG_fmt hRG_fmt)).add (hS_F2f RLF hRLF)).add hRM2).add
        (ha_cnt.const_mul 10)
    have hle : ∀ᶠ r in atTop,
        (n : ℝ) * characteristic f ⊤ r ≤
          (7 / 2 + (M.lambda : ℝ)) * truncatedLogCounting f ⊤ r +
            (1 / 2 : ℝ) * truncatedLogCounting f 0 r +
            (mu n 2 : ℝ) * pTruncatedLogCounting f 0 (muStar n 2) r +
            (M.degree : ℝ) * pTruncatedLogCounting f 0 (2 + k) r +
            0 * pTruncatedLogCounting f 0 (1 + k) r + S r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), h28, hG1_bd, hLF_bd, hF_z1_bd, hF_z2_bd,
          hG_z2_bd] with r hr1 hr28 hrG1 hrLF hrFz1 hrFz2 hrGz2
      have hsh := reducedCountingEqualGeTwo_add_left_add_two_mul_right_le_of_one_le le_rfl
        ha.meromorphic ha0 hFG_one hr1
      have hFt := truncatedLogCounting_pow_div_top_le hf ha.meromorphic ha0 n hr1
      have hGt := truncatedLogCounting_diffMonomial_div_top_le hf ha.meromorphic ha0 M hr1
      have hnn := truncatedLogCounting_nonneg (f := a) (a := ⊤) hr1
      dsimp only [S]
      linarith
    have hlt :
        (7 / 2 + (M.lambda : ℝ)) * (1 - ramificationIndex ⊤ f) +
          (1 / 2 : ℝ) * (1 - ramificationIndex 0 f) +
          (mu n 2 : ℝ) * (1 - deficiencyP (muStar n 2) 0 f) +
          (M.degree : ℝ) * (1 - deficiencyP (2 + k) 0 f) +
          0 * (1 - deficiencyP (1 + k) 0 f) < (n : ℝ) := by
      have hwt_r : (M.weight : ℝ) = (M.degree : ℝ) + (M.lambda : ℝ) := by exact_mod_cast hwt
      linarith
    exact contradiction_of_deficiency_counting_lt hf (by positivity) (by norm_num) (by positivity)
      (by positivity) le_rfl hS hle hlt
  · obtain ⟨RLF, hRLF, hLF_bd⟩ := reducedCountingLeft_one_le_of_zero hF_nc G
    obtain ⟨RLG, hRLG, hLG_bd⟩ := reducedCountingLeft_one_le_of_zero hG_nc F
    let S : ℝ → ℝ := fun r ↦
      -(characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) + R28 r + RG_fmt r +
        2 * RLF r + RLG r + RM1 r + RM2 r +
        14 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r)
    have hS : IsFiniteMeasureSmallError f S :=
      ((((((hF_char.neg.add hR28).add (hS_G2f RG_fmt hRG_fmt)).add
        ((hS_F2f RLF hRLF).const_mul 2)).add (hS_G2f RLG hRLG)).add hRM1).add hRM2).add
        (ha_cnt.const_mul 14)
    have hle : ∀ᶠ r in atTop,
        (n : ℝ) * characteristic f ⊤ r ≤
          (6 + 2 * (M.lambda : ℝ)) * truncatedLogCounting f ⊤ r +
            2 * truncatedLogCounting f 0 r +
            (mu n 2 : ℝ) * pTruncatedLogCounting f 0 (muStar n 2) r +
            (M.degree : ℝ) * pTruncatedLogCounting f 0 (2 + k) r +
            (M.degree : ℝ) * pTruncatedLogCounting f 0 (1 + k) r + S r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), h28, hG1_bd, hLF_bd, hLG_bd, hF_z1_bd, hF_z2_bd,
          hG_z1_bd, hG_z2_bd] with r hr1 hr28 hrG1 hrLF hrLG hrFz1 hrFz2 hrGz1 hrGz2
      have hsh := reducedCountingEqualGeTwo_add_reducedCountingLeft_add_truncated_le F G hr1
      have hFt := truncatedLogCounting_pow_div_top_le hf ha.meromorphic ha0 n hr1
      have hGt := truncatedLogCounting_diffMonomial_div_top_le hf ha.meromorphic ha0 M hr1
      have hnn := truncatedLogCounting_nonneg (f := a) (a := ⊤) hr1
      have hnn0 := truncatedLogCounting_nonneg (f := a) (a := (0 : WithTop ℂ)) hr1
      change reducedCountingLeft F G 1 r ≤
        truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r + RLF r at hrLF
      change reducedCountingLeft G F 1 r ≤
        truncatedLogCounting G ⊤ r + truncatedLogCounting G 0 r + RLG r at hrLG
      dsimp only [S]
      linarith
    have hlt :
        (6 + 2 * (M.lambda : ℝ)) * (1 - ramificationIndex ⊤ f) +
          2 * (1 - ramificationIndex 0 f) +
          (mu n 2 : ℝ) * (1 - deficiencyP (muStar n 2) 0 f) +
          (M.degree : ℝ) * (1 - deficiencyP (2 + k) 0 f) +
          (M.degree : ℝ) * (1 - deficiencyP (1 + k) 0 f) < (n : ℝ) := by
      have hwt_r : (M.weight : ℝ) = (M.degree : ℝ) + (M.lambda : ℝ) := by exact_mod_cast hwt
      linarith
    exact contradiction_of_deficiency_counting_lt hf (by positivity) (by norm_num) (by positivity)
      (by positivity) (by positivity) hS hle hlt

/-- **Theorem 1.1** (`main.tex:167-174`): if `k ≥ 1`, `n ≥ 1`, `f` is non-constant
meromorphic, `M` is a differential monomial of order `k` with `M.exp k ≥ 1`, `a` is a small
function of `f` not codiscretely zero, `f^n - a` and `M[f] - a` share `(0, l)`, and the
weighted-sharing deficiency condition `(1.15)` (`l ≥ 2`), `(1.16)` (`l = 1`), or `(1.17)`
(`l = 0`) holds, then `f^n =ᶠ[codiscrete ℂ] M.eval f`. -/
theorem theorem_1_1 {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (M : DiffMonomial) (hMk : M.order = k)
    (hM_exp : 1 ≤ M.exp k) {a : ℂ → ℂ} (ha : IsSmallFunction f a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) {l : ℕ∞}
    (hshare : SharesSmallFunWeighted (fun z ↦ f z ^ n) (M.eval f) a l)
    (hcond :
      (2 ≤ l ∧ (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        3 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 1 ∧ (7 / 2 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (1 / 2 : ℝ) * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        4 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          2 * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f +
          (M.degree : ℝ) * deficiencyP (1 + k) 0 f >
        8 + 2 * (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ))) :
    (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] M.eval f := by
  let F : ℂ → ℂ := fun z ↦ f z ^ n / a z
  let G : ℂ → ℂ := fun z ↦ M.eval f z / a z
  obtain ⟨hdeg1, _, _, _, hwt⟩ := diffMonomial_order_pos_bounds hk M hMk hM_exp
  have hF_prop := isFiniteMeasureSmallError_characteristic_smallFun_nonconstant hf ha ha0 hn
  have hF_nc : IsNonconstantMeromorphic F := (hF_prop (fun _ ↦ 0)).1
  have hG_nc : IsNonconstantMeromorphic G :=
    isNonconstantMeromorphic_diffMonomial_div hk hn hf M hMk hM_exp ha ha0 hshare hcond
  have hS_F2f : ∀ S, IsFiniteMeasureSmallError F S → IsFiniteMeasureSmallError f S :=
    fun S hS ↦ (hF_prop S).2.mpr hS
  have hS_G2f : ∀ S, IsFiniteMeasureSmallError G S → IsFiniteMeasureSmallError f S :=
    fun S hS ↦ isFiniteMeasureSmallError_of_diffMonomial_div M hf ha hS
  have hFG_one : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0} :=
    sharesWeightedOn_div_one_of_sharesSmallFunWeighted (hf.meromorphic.fun_pow (n := n))
      (M.meromorphic_eval hf.meromorphic) ha.meromorphic hshare
  have hFG_top : SharesWeightedOn F G ⊤ 0 {z | meromorphicOrderAt a z = 0} :=
    M.sharesWeightedOn_top_div_of_nonneg_deg hf ha.meromorphic ha0 hn hdeg1
  by_cases hH : auxH F G =ᶠ[codiscrete ℂ] 0
  · have hFG_one_top : SharesWeightedOn F G 1 ⊤ {z | meromorphicOrderAt a z = 0} :=
      (auxH_eq_zero_imp_sharesWeighted_one_top hF_nc hG_nc hH).sharesWeightedOn _
    have ha_F : IsSmallFunction F a := (isSmallFunction_def F a).mpr
      ⟨ha.meromorphic, (hF_prop (characteristic a ⊤)).2.mp ha.isFiniteMeasureSmallError⟩
    rcases eq_or_mul_eq_one_or_characteristic_max_le hF_nc hG_nc ha_F ha0 hFG_one_top hFG_top with
      hEq | hMul | ⟨R₁, R₂, hR₁, hR₂, hmax⟩
    · filter_upwards [hEq, codiscrete_ne_zero_of_meromorphic ha.meromorphic ha0] with z hz haz
      have hdiv : f z ^ n / a z = M.eval f z / a z := hz
      exact (div_left_inj₀ haz).mp hdiv
    · exact absurd hMul (not_div_mul_div_eq_one_codiscrete hf ha ha0 M hn)
    · exfalso
      have h112 :
          (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
            (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
            (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
          3 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ) := by
        have htop_le := ramificationIndex_le_one hf ⊤
        have hzero_le := ramificationIndex_le_one hf 0
        have h1k_le := deficiencyP_le_one hf 0 (1 + k)
        have hwt_r : (M.weight : ℝ) = (M.degree : ℝ) + (M.lambda : ℝ) := by exact_mod_cast hwt
        have h3lam : (0 : ℝ) ≤ (3 + (M.lambda : ℝ)) * (1 - ramificationIndex ⊤ f) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr htop_le)
        have hd1k : (0 : ℝ) ≤ (M.degree : ℝ) * (1 - deficiencyP (1 + k) 0 f) :=
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1k_le)
        rcases hcond with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
        · exact hc
        · linarith
        · linarith
      have ha_cnt := isFiniteMeasureSmallError_truncatedLogCounting_zero_add_top hf ha
      have hF_char := characteristic_pow_div_sub_isFiniteMeasureSmallError hf ha ha0 n
      obtain ⟨RM2, hRM2, hM_p2⟩ := pTruncatedLogCounting_diffMonomial_zero_le hf M 2
      rw [hMk] at hM_p2
      let S : ℝ → ℝ := fun r ↦
        -(characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) + R₁ r + R₂ r + RM2 r +
          7 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r)
      have hS : IsFiniteMeasureSmallError f S :=
        (((hF_char.neg.add (hS_F2f R₁ hR₁)).add (hS_G2f R₂ hR₂)).add hRM2).add
          (ha_cnt.const_mul 7)
      have hle : ∀ᶠ r in atTop,
          (n : ℝ) * characteristic f ⊤ r ≤
            (3 + (M.lambda : ℝ)) * truncatedLogCounting f ⊤ r +
              0 * truncatedLogCounting f 0 r +
              (mu n 2 : ℝ) * pTruncatedLogCounting f 0 (muStar n 2) r +
              (M.degree : ℝ) * pTruncatedLogCounting f 0 (2 + k) r +
              0 * pTruncatedLogCounting f 0 (1 + k) r + S r := by
        filter_upwards [eventually_ge_atTop (1 : ℝ), hmax, hM_p2] with r hr1 hrm hrM2
        have hFt := truncatedLogCounting_pow_div_top_le hf ha.meromorphic ha0 n hr1
        have hGt := truncatedLogCounting_diffMonomial_div_top_le hf ha.meromorphic ha0 M hr1
        have hL := reducedCountingLeft_top_add_symm_le ha.meromorphic ha0 hFG_top hr1
        have hF2 := pTruncatedLogCounting_div_zero_le (hf.meromorphic.fun_pow (n := n))
          ha.meromorphic ha0 2 hr1
        have hF2' := pTruncatedLogCounting_pow_zero_le hf.meromorphic hn (by decide : 1 ≤ 2) hr1
        have hG2 := pTruncatedLogCounting_div_zero_le (M.meromorphic_eval hf.meromorphic)
          ha.meromorphic ha0 2 hr1
        have hnn0 := truncatedLogCounting_nonneg (f := a) (a := (0 : WithTop ℂ)) hr1
        have hnnT := truncatedLogCounting_nonneg (f := a) (a := ⊤) hr1
        have hle_max : characteristic F ⊤ r ≤ max (characteristic F ⊤ r) (characteristic G ⊤ r) :=
          le_max_left _ _
        change pTruncatedLogCounting F 0 2 r ≤ _ at hF2
        change pTruncatedLogCounting (fun i ↦ f i ^ n) 0 2 r ≤ _ at hF2'
        change pTruncatedLogCounting G 0 2 r ≤ _ at hG2
        push_cast at hF2 hG2
        dsimp only [S]
        linarith
      have hlt :
          (3 + (M.lambda : ℝ)) * (1 - ramificationIndex ⊤ f) +
            0 * (1 - ramificationIndex 0 f) +
            (mu n 2 : ℝ) * (1 - deficiencyP (muStar n 2) 0 f) +
            (M.degree : ℝ) * (1 - deficiencyP (2 + k) 0 f) +
            0 * (1 - deficiencyP (1 + k) 0 f) < (n : ℝ) := by
        have hwt_r : (M.weight : ℝ) = (M.degree : ℝ) + (M.lambda : ℝ) := by exact_mod_cast hwt
        linarith
      exact contradiction_of_deficiency_counting_lt hf (by positivity) le_rfl (by positivity)
        (by positivity) le_rfl hS hle hlt
  · exact False.elim (theorem_1_1_case_H_ne_zero hn hf M hMk ha ha0 hF_nc hG_nc
      hS_F2f hS_G2f hFG_one hFG_top hH hcond)

/-- **Theorem D** (`main.tex:115-121`, Banerjee--Majumder 2010): deduced from `theorem_1_1`
via `M = derivMonomial k` and Lemma 2.1 (`theoremF_hyp_of_theoremD_one_hyp`). -/
theorem theorem_D {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) {a : ℂ → ℂ} (ha : IsSmallFunction f a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) {l : ℕ∞}
    (hshare : SharesSmallFunWeighted (fun z ↦ f z ^ n) (iteratedDeriv k f) a l)
    (hcond :
      (2 ≤ l ∧ (3 + (k : ℝ)) * ramificationIndex ⊤ f + 2 * ramificationIndex 0 f +
          deficiencyP (2 + k) 0 f > 6 + (k : ℝ) - (n : ℝ)) ∨
      (l = 1 ∧ (7 / 2 + (k : ℝ)) * ramificationIndex ⊤ f + (5 / 2 : ℝ) * ramificationIndex 0 f +
          deficiencyP (2 + k) 0 f > 7 + (k : ℝ) - (n : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (k : ℝ)) * ramificationIndex ⊤ f + 4 * ramificationIndex 0 f +
          deficiencyP (2 + k) 0 f + deficiencyP (1 + k) 0 f > 12 + 2 * (k : ℝ) - (n : ℝ))) :
    (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] iteratedDeriv k f := by
  let M := derivMonomial k
  have hM_eval : M.eval f = iteratedDeriv k f := derivMonomial_eval_def k f
  have hshare' : SharesSmallFunWeighted (fun z ↦ f z ^ n) (M.eval f) a l := by
    rwa [hM_eval]
  have hcond' :
      (2 ≤ l ∧ (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        3 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 1 ∧ (7 / 2 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (1 / 2 : ℝ) * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        4 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          2 * ramificationIndex 0 f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f +
          (M.degree : ℝ) * deficiencyP (1 + k) 0 f >
        8 + 2 * (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) := by
    simp only [M, derivMonomial_lambda, derivMonomial_degree, derivMonomial_weight, Nat.cast_add,
      Nat.cast_one]
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · have hmu1 : (mu 1 2 : ℝ) = 1 := by simp [mu_def]
      have hmuStar1 : muStar 1 2 = 2 := by simp [muStar_def, mu_def]
      have hcmp := theoremF_hyp_of_theoremD_one_hyp hf k
      simp only [hmu1, hmuStar1, Nat.cast_one]
      rcases hcond with ⟨hl, hc⟩ | ⟨hl, hc⟩ | ⟨hl, hc⟩
      · simp only [Nat.cast_one] at hc
        left; exact ⟨hl, by linarith [hcmp.1 (by linarith)]⟩
      · simp only [Nat.cast_one] at hc
        right; left; exact ⟨hl, by linarith [hcmp.2.1 (by linarith)]⟩
      · simp only [Nat.cast_one] at hc
        right; right; exact ⟨hl, by linarith [hcmp.2.2 (by linarith)]⟩
    · have hmu2 : (mu n 2 : ℝ) = 2 := by simp [mu_def, min_eq_right hn2]
      have hmuStar2 : muStar n 2 = 1 := by simp [muStar_def, mu_def, min_eq_right hn2]
      simp only [hmu2, hmuStar2, ← ramificationIndex_eq_deficiencyP_one]
      rcases hcond with ⟨hl, hc⟩ | ⟨hl, hc⟩ | ⟨hl, hc⟩
      · left; exact ⟨hl, by linarith⟩
      · right; left; exact ⟨hl, by linarith⟩
      · right; right; exact ⟨hl, by linarith⟩
  simpa [hM_eval] using
    theorem_1_1 hk hn hf M (derivMonomial_order k) (by simp [M]) ha ha0 hshare' hcond'

/-- **Theorem F** (`main.tex:129-135`, Li--Huang 2015): `n = 1` specialization of
`theorem_1_1` with `M = derivMonomial k`. -/
theorem theorem_F {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    {a : ℂ → ℂ} (ha : IsSmallFunction f a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) {l : ℕ∞}
    (hshare : SharesSmallFunWeighted f (iteratedDeriv k f) a l)
    (hcond :
      (2 ≤ l ∧ (3 + (k : ℝ)) * ramificationIndex ⊤ f + deficiencyP 2 0 f +
          deficiencyP (2 + k) 0 f > (k : ℝ) + 4) ∨
      (l = 1 ∧ (7 / 2 + (k : ℝ)) * ramificationIndex ⊤ f + (1 / 2 : ℝ) * ramificationIndex 0 f +
          deficiencyP 2 0 f + deficiencyP (2 + k) 0 f > (k : ℝ) + 5) ∨
      (l = 0 ∧ (6 + 2 * (k : ℝ)) * ramificationIndex ⊤ f + 2 * ramificationIndex 0 f +
          deficiencyP 2 0 f + deficiencyP (1 + k) 0 f + deficiencyP (2 + k) 0 f >
        2 * (k : ℝ) + 10)) :
    f =ᶠ[codiscrete ℂ] iteratedDeriv k f := by
  let M := derivMonomial k
  have hM_eval : M.eval f = iteratedDeriv k f := derivMonomial_eval_def k f
  have hshare' : SharesSmallFunWeighted (fun z ↦ f z ^ 1) (M.eval f) a l := by
    simpa [hM_eval, pow_one] using hshare
  have hmu1 : (mu 1 2 : ℝ) = 1 := by simp [mu_def]
  have hmuStar1 : muStar 1 2 = 2 := by simp [muStar_def, mu_def]
  have hcond' :
      (2 ≤ l ∧ (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        3 + (M.weight : ℝ) + (mu 1 2 : ℝ) - ((1 : ℕ) : ℝ)) ∨
      (l = 1 ∧ (7 / 2 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (1 / 2 : ℝ) * ramificationIndex 0 f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        4 + (M.weight : ℝ) + (mu 1 2 : ℝ) - ((1 : ℕ) : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          2 * ramificationIndex 0 f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f +
          (M.degree : ℝ) * deficiencyP (1 + k) 0 f >
        8 + 2 * (M.weight : ℝ) + (mu 1 2 : ℝ) - ((1 : ℕ) : ℝ)) := by
    rcases hcond with ⟨hl, hc⟩ | ⟨hl, hc⟩ | ⟨hl, hc⟩
    · left; refine ⟨hl, ?_⟩
      simp only [M, derivMonomial_lambda, derivMonomial_degree, derivMonomial_weight, Nat.cast_add,
        Nat.cast_one, hmu1, hmuStar1]
      linarith
    · right; left; refine ⟨hl, ?_⟩
      simp only [M, derivMonomial_lambda, derivMonomial_degree, derivMonomial_weight, Nat.cast_add,
        Nat.cast_one, hmu1, hmuStar1]
      linarith
    · right; right; refine ⟨hl, ?_⟩
      simp only [M, derivMonomial_lambda, derivMonomial_degree, derivMonomial_weight, Nat.cast_add,
        Nat.cast_one, hmu1, hmuStar1]
      linarith
  simpa [hM_eval, pow_one] using
    theorem_1_1 hk le_rfl hf M (derivMonomial_order k) (by simp [M]) ha ha0 hshare' hcond'

/-- **Theorem C** (`main.tex:105-109`, Zhang--Lü 2008): deduced from `theorem_D`. -/
theorem theorem_C {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) {a : ℂ → ℂ} (ha : IsSmallFunction f a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) {l : ℕ∞}
    (hshare : SharesSmallFunWeighted (fun z ↦ f z ^ n) (iteratedDeriv k f) a l)
    (hcond :
      (l = ⊤ ∧ (3 + (k : ℝ)) * ramificationIndex ⊤ f + 2 * ramificationIndex 0 f +
          deficiencyP (2 + k) 0 f > 6 + (k : ℝ) - (n : ℝ)) ∨
      (l = 0 ∧ (6 + 2 * (k : ℝ)) * ramificationIndex ⊤ f + 4 * ramificationIndex 0 f +
          2 * deficiencyP (2 + k) 0 f > 12 + 2 * (k : ℝ) - (n : ℝ))) :
    (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] iteratedDeriv k f := by
  have hanti : deficiencyP (2 + k) 0 f ≤ deficiencyP (1 + k) 0 f :=
    deficiencyP_anti_mono_p hf 0 (by omega)
  refine theorem_D hk hn hf ha ha0 hshare ?_
  rcases hcond with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · left; exact ⟨le_top, hc⟩
  · right; right; exact ⟨rfl, by linarith⟩

/-- Standing-hypothesis non-vacuity witness for `theorem_1_1`: `k = 1`, `n = 1`, `f = exp`,
`M = derivMonomial 1`, `a = 1`, and `l = ⊤` jointly satisfy all hypotheses and conclusion of
`theorem_1_1`. -/
theorem theorem_1_1_nonvacuous :
    ∃ k n : ℕ, ∃ f : ℂ → ℂ, ∃ M : DiffMonomial, ∃ a : ℂ → ℂ, ∃ l : ℕ∞,
      1 ≤ k ∧ 1 ≤ n ∧ IsNonconstantMeromorphic f ∧ M.order = k ∧ 1 ≤ M.exp k ∧
      IsSmallFunction f a ∧ ¬ a =ᶠ[codiscrete ℂ] 0 ∧
      SharesSmallFunWeighted (fun z ↦ f z ^ n) (M.eval f) a l ∧
      (2 ≤ l ∧ (3 + (M.lambda : ℝ)) * ramificationIndex ⊤ f +
          (mu n 2 : ℝ) * deficiencyP (muStar n 2) 0 f +
          (M.degree : ℝ) * deficiencyP (2 + k) 0 f >
        3 + (M.weight : ℝ) + (mu n 2 : ℝ) - (n : ℝ)) ∧
      (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] M.eval f := by
  let a1 : ℂ → ℂ := fun _ ↦ 1
  have ha_sm : IsSmallFunction ex3_f a1 := by
    refine (isSmallFunction_def _ _).mpr ⟨Meromorphic.const 1, ?_⟩
    exact (IsFiniteMeasureSmallError.zero ex3_f).congr_eventually
      (Eventually.of_forall fun r ↦ by simp [a1, characteristic_const])
  have ha0 : ¬ a1 =ᶠ[codiscrete ℂ] 0 := by
    intro h0
    have hbot : ∀ᶠ _ : ℂ in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0] with _ hz
      exact one_ne_zero hz
    exact hbot.exists.elim fun _ hc ↦ hc
  have hMeq : (derivMonomial 1).eval ex3_f = ex3_f := by
    rw [derivMonomial_eval_def, iteratedDeriv_one, ex3_f_def]
    exact Complex.deriv_exp
  have hsh : SharesSmallFunWeighted (fun z ↦ ex3_f z ^ 1) ((derivMonomial 1).eval ex3_f) a1 ⊤ := by
    rw [sharesSmallFunWeighted_def, hMeq]
    simp only [pow_one]
    rw [sharesWeighted_def, sharesWeightedOn_top_iff]
    intro _ _; rfl
  have hmu1 : (mu 1 2 : ℝ) = 1 := by simp [mu_def]
  have hmuStar1 : muStar 1 2 = 2 := by simp [muStar_def, mu_def]
  have hineq : 2 ≤ (⊤ : ℕ∞) ∧
      (3 + ((derivMonomial 1).lambda : ℝ)) * ramificationIndex ⊤ ex3_f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 ex3_f +
          ((derivMonomial 1).degree : ℝ) * deficiencyP (2 + 1) 0 ex3_f >
        3 + ((derivMonomial 1).weight : ℝ) + (mu 1 2 : ℝ) - ((1 : ℕ) : ℝ) := by
    refine ⟨le_top, ?_⟩
    simp only [derivMonomial_lambda, derivMonomial_degree, derivMonomial_weight, hmu1, hmuStar1,
      ex3_f_ramificationIndex_top, ex3_f_deficiencyP_zero, Nat.cast_one]
    norm_num
  have heq : (fun z ↦ ex3_f z ^ 1) =ᶠ[codiscrete ℂ] (derivMonomial 1).eval ex3_f := by
    filter_upwards with z; rw [pow_one, hMeq]
  exact ⟨1, 1, ex3_f, derivMonomial 1, a1, ⊤, le_rfl, le_rfl, ex3_f_isNonconstantMeromorphic,
    derivMonomial_order 1, by simp, ha_sm, ha0, hsh, hineq, heq⟩

end Papers.arxiv_1608_02228
