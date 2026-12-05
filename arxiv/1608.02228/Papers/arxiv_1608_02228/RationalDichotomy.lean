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
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Asymptotic
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Rational vs. Transcendental Dichotomy and Polynomial Counting

Establishes the rational-vs-transcendental dichotomy for all non-constant meromorphic functions
`f : ℂ → ℂ`, polynomial divisor and logarithmic counting identities, and the exact asymptotic
leading term of `characteristic (evalRatFunc r) ⊤ R`. Also exports shared polynomial and
codiscrete-equality utilities reused across downstream small-error modules.

## Main declarations

* `Papers.arxiv_1608_02228.analyticAt_poly_eval`,
  `Papers.arxiv_1608_02228.meromorphic_poly_eval`,
  `Papers.arxiv_1608_02228.finite_poly_roots_set`,
  `Papers.arxiv_1608_02228.codiscrete_poly_ne_zero`,
  `Papers.arxiv_1608_02228.meromorphicOrderAt_poly_ne_top`,
  `Papers.arxiv_1608_02228.codiscrete_ne_zero_of_meromorphic`,
  `Papers.arxiv_1608_02228.eventuallyEq_codiscrete_iteratedDeriv`.
* `Papers.arxiv_1608_02228.isNonconstantMeromorphic_evalRatFunc`,
  `Papers.arxiv_1608_02228.IsRationalFunction.not_isTranscendental`,
  `Papers.arxiv_1608_02228.IsTranscendental.isNonconstantMeromorphic`,
  `Papers.arxiv_1608_02228.isRationalFunction_or_isTranscendental`,
  `Papers.arxiv_1608_02228.exists_ratFunc_not_const_of_isNonconstantMeromorphic`.
* `Papers.arxiv_1608_02228.sum_posPart_divisor_poly`,
  `Papers.arxiv_1608_02228.logCounting_poly_eventuallyEq`,
  `Papers.arxiv_1608_02228.isBigO_characteristic_top_evalRatFunc_sub_natDegree_mul_log`.

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Section 1 (`S(r, f)`, rational vs. transcendental meromorphic functions):
    `isRationalFunction_or_isTranscendental`,
    `isBigO_characteristic_top_evalRatFunc_sub_natDegree_mul_log`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_1608_02228

/-! ### Shared Polynomial and Codiscrete Utilities -/

/-- Every complex polynomial `p : ℂ[X]` is analytic at every point of `ℂ`. -/
theorem analyticAt_poly_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ p.eval z :=
  p.differentiable.analyticAt z

/-- Every complex polynomial `p : ℂ[X]` is meromorphic on `ℂ`. -/
theorem meromorphic_poly_eval (p : ℂ[X]) : Meromorphic p.eval :=
  fun z ↦ (analyticAt_poly_eval p z).meromorphicAt

/-- Any nonzero complex polynomial `p : ℂ[X]` has finitely many roots in `ℂ`. -/
theorem finite_poly_roots_set {p : ℂ[X]} (hp : p ≠ 0) : {z : ℂ | p.eval z = 0}.Finite :=
  p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact hz

/-- Any nonzero complex polynomial `p : ℂ[X]` is nonzero codiscretely on `ℂ`. -/
theorem codiscrete_poly_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hopen : IsOpen ({w : ℂ | p.eval w = 0} \ {z})ᶜ :=
    ((finite_poly_roots_set hp).subset sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

/-- Any nonzero complex polynomial `p : ℂ[X]` has finite meromorphic order everywhere on `ℂ`. -/
theorem meromorphicOrderAt_poly_ne_top {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    meromorphicOrderAt p.eval z ≠ ⊤ := by
  intro htop
  have h0 := (meromorphic_poly_eval p).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
    ⟨z, htop⟩
  have hbot : ∀ᶠ _ : ℂ in codiscrete ℂ, False := by
    filter_upwards [h0, codiscrete_poly_ne_zero hp] with w hw hne
    exact hne hw
  exact (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp hbot 0)).elim
    fun _ hf ↦ hf

private lemma meromorphicOrderAt_ne_top_of_not_codiscrete_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ :=
  fun htop ↦ hf0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)

/-- Any meromorphic function `f : ℂ → ℂ` that does not vanish codiscretely is nonzero
codiscretely on `ℂ`. -/
theorem codiscrete_ne_zero_of_meromorphic {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) : ∀ᶠ z : ℂ in codiscrete ℂ, f z ≠ 0 :=
  hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
    meromorphicOrderAt_ne_top_of_not_codiscrete_zero hf hf0 z

/-- Iterated derivatives preserve codiscrete equality on `ℂ`. -/
theorem eventuallyEq_codiscrete_iteratedDeriv {f g : ℂ → ℂ}
    (h : f =ᶠ[codiscrete ℂ] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[codiscrete ℂ] iteratedDeriv k g := by
  induction k generalizing f g with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih => simpa only [iteratedDeriv_succ'] using ih h.codiscrete_deriv

/-! ### Section 1: Rational vs. Transcendental Dichotomy -/

/-- Any non-constant complex rational function defines a non-constant meromorphic function on
`ℂ`. -/
theorem isNonconstantMeromorphic_evalRatFunc {r : RatFunc ℂ} (hr : ¬ IsConstRatFunc r) :
    IsNonconstantMeromorphic (evalRatFunc r) :=
  (isNonconstantMeromorphic_def _).mpr
    ⟨meromorphic_evalRatFunc r, fun hc ↦ hr ((evalRatFunc_const_iff r).mpr hc)⟩

/-- Every rational function fails to be transcendental meromorphic. -/
theorem IsRationalFunction.not_isTranscendental {f : ℂ → ℂ} (hf : IsRationalFunction f) :
    ¬ IsTranscendental f :=
  not_isTranscendental_of_isBigO_log hf.isBigO_characteristic_log

/-- Every transcendental meromorphic function is non-constant meromorphic. -/
theorem IsTranscendental.isNonconstantMeromorphic {f : ℂ → ℂ} (hf : IsTranscendental f) :
    IsNonconstantMeromorphic f :=
  (isNonconstantMeromorphic_def _).mpr ⟨hf.meromorphic, hf.not_eventuallyEq_codiscrete_const⟩

private lemma finite_poles_of_frequently_characteristic_le_mul_log {f : ℂ → ℂ} {K : ℝ}
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ max R₀ 2, characteristic f ⊤ R ≤ K * Real.log R) :
    {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
  have hunint : ∀ r : ℝ, 1 ≤ r → unintegratedCounting f r ≤ 2 * K := by
    intro r hr1
    obtain ⟨R, hR_ge, hTR⟩ := hfreq (r ^ 2)
    have hrR2 : r ^ 2 ≤ R := (le_max_left _ _).trans hR_ge
    have hR2 : 2 ≤ R := (le_max_right _ _).trans hR_ge
    have hR_pos : 0 < R := by linarith
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrR : r ≤ R := (le_self_pow₀ hr1 two_ne_zero).trans hrR2
    have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
    have hlog_div : (1 / 2 : ℝ) * Real.log R ≤ Real.log (R / r) := by
      have hsq : R ≤ (R / r) ^ 2 := by
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hr_pos)]
        nlinarith
      have h1 : Real.log R ≤ Real.log ((R / r) ^ 2) := Real.log_le_log hR_pos hsq
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      linarith
    have hstieltjes := unintegratedCounting_mul_log_div_le_logCounting_sub f hr_pos hrR
    have hN_r_nn : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1
    have hN_R_le : logCounting f ⊤ R ≤ characteristic f ⊤ R := by
      have hm : 0 ≤ proximity f ⊤ R := proximity_nonneg R
      change logCounting f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R
      linarith
    have hmul : unintegratedCounting f r * ((1 / 2 : ℝ) * Real.log R) ≤ K * Real.log R :=
      (mul_le_mul_of_nonneg_left hlog_div (unintegratedCounting_nonneg f r)).trans
        (hstieltjes.trans (by linarith))
    have hmul' : (unintegratedCounting f r * (1 / 2 : ℝ)) * Real.log R ≤ K * Real.log R := by
      linarith
    have hle_K : unintegratedCounting f r * (1 / 2 : ℝ) ≤ K :=
      le_of_mul_le_mul_right hmul' hlogR_pos
    linarith
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K)
  obtain ⟨t, htsub, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  obtain ⟨R₀, hR₀⟩ := t.finite_toSet.isBounded.exists_norm_le
  set r : ℝ := max 1 R₀
  have hr1 : 1 ≤ r := le_max_left 1 R₀
  have ht_sub_ball : ∀ z ∈ t, z ∈ closedBall (0 : ℂ) r := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hR₀ z hz).trans (le_max_right 1 R₀)
  have hfin_supp :
      (closedBall (0 : ℂ) r ∩ Function.support fun z : ℂ ↦ (poleMultiplicity f z : ℝ)).Finite := by
    refine ((divisor f univ).toClosedBall r).finiteSupport
      (isCompact_closedBall 0 |r|) |>.subset ?_
    intro z ⟨hz_ball, hz_supp⟩
    have hzr : z ∈ closedBall (0 : ℂ) |r| :=
      closedBall_subset_closedBall (le_abs_self r) hz_ball
    rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
    intro hd0
    apply hz_supp
    simp [poleMultiplicity_def, hd0]
  have hsum_le : (N : ℝ) ≤ unintegratedCounting f r := by
    rw [unintegratedCounting_def, finsum_mem_eq_sum _ hfin_supp]
    have hsub_t : t ⊆ hfin_supp.toFinset := fun z hz ↦ by
      rw [Set.Finite.mem_toFinset]
      refine ⟨ht_sub_ball z hz, ?_⟩
      rw [Function.mem_support]
      exact_mod_cast (htsub hz).ne'
    calc (N : ℝ) = ∑ _z ∈ t, (1 : ℝ) := by simp [htcard]
      _ ≤ ∑ z ∈ t, (poleMultiplicity f z : ℝ) :=
          Finset.sum_le_sum fun z hz ↦ by exact_mod_cast Nat.succ_le_of_lt (htsub hz)
      _ ≤ ∑ z ∈ hfin_supp.toFinset, (poleMultiplicity f z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun z _ _ ↦ Nat.cast_nonneg _
  linarith [hunint r hr1]

/-- **Nevanlinna rational-vs-transcendental dichotomy**: every non-constant meromorphic function on
`ℂ` is either a complex rational function or transcendental meromorphic. -/
theorem isRationalFunction_or_isTranscendental {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) :
    IsRationalFunction f ∨ IsTranscendental f := by
  by_cases htrans : IsTranscendental f
  · exact Or.inr htrans
  · left
    have hnot_lim : ¬ Tendsto (fun r ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
      fun hlim ↦ htrans ((isTranscendental_def f).mpr
        ⟨hf.meromorphic, hf.eventually_characteristic_top_pos, hlim⟩)
    rw [Metric.tendsto_atTop] at hnot_lim
    push Not at hnot_lim
    obtain ⟨ε, hε, hfreq0⟩ := hnot_lim
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hf.eventually_characteristic_top_pos
    set K : ℝ := 1 / ε
    have hfreq : ∀ R₀ : ℝ, ∃ R ≥ max R₀ 2, characteristic f ⊤ R ≤ K * Real.log R := by
      intro R₀
      obtain ⟨R, hR_ge, hdist⟩ := hfreq0 (max (max R₀ 2) R₁)
      have hR_m : max R₀ 2 ≤ R := (le_max_left _ _).trans hR_ge
      have hR2 : 2 ≤ R := (le_max_right _ _).trans hR_m
      have hRR₁ : R₁ ≤ R := (le_max_right _ _).trans hR_ge
      have hT_pos : 0 < characteristic f ⊤ R := hR₁ R hRR₁
      have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le),
        le_div_iff₀ hT_pos] at hdist
      have hle : characteristic f ⊤ R ≤ K * Real.log R := by
        dsimp only [K]
        rw [one_div_mul_eq_div, le_div_iff₀ hε]
        linarith
      exact ⟨R, hR_m, hle⟩
    have hfin := finite_poles_of_frequently_characteristic_le_mul_log hfreq
    let S_p : Finset ℂ := hfin.toFinset
    let P : ℂ[X] := ∏ z ∈ S_p, (X - C z) ^ poleMultiplicity f z
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z)
    let pf : ℂ → ℂ := fun z ↦ P.eval z * f z
    have hpf_m : Meromorphic pf := (meromorphic_poly_eval P).fun_mul hf.meromorphic
    have hpf_ord_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt pf z := by
      intro z
      have hord_eq :
          meromorphicOrderAt pf z = meromorphicOrderAt P.eval z + meromorphicOrderAt f z :=
        meromorphicOrderAt_mul ((meromorphic_poly_eval P) z) (hf.meromorphic z)
      rw [hord_eq]
      rcases le_or_gt 0 (meromorphicOrderAt f z) with hf_nn | hf_neg
      · exact add_nonneg (analyticAt_poly_eval P z).meromorphicOrderAt_nonneg hf_nn
      · lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with m hm
        have hm_neg : m < 0 := by simpa [← hm] using hf_neg
        have hpm_pos : 0 < poleMultiplicity f z := by
          rw [poleMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z),
            ← hm, WithTop.untop₀_coe]
          omega
        have hz_mem : z ∈ S_p := hfin.mem_toFinset.mpr hpm_pos
        have hdvd : (X - C z) ^ poleMultiplicity f z ∣ P := Finset.dvd_prod_of_mem _ hz_mem
        obtain ⟨R_poly, hR_poly⟩ := hdvd
        have hP_eq : P.eval = fun w ↦ (w - z) ^ poleMultiplicity f z * R_poly.eval w := by
          ext w; rw [hR_poly]; simp
        have hord_pow : meromorphicOrderAt (fun w ↦ (w - z) ^ poleMultiplicity f z) z =
            ((poleMultiplicity f z : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_natCast]
          exact meromorphicOrderAt_pow_id_sub_const
        have hmul_ord :
            meromorphicOrderAt (fun w ↦ (w - z) ^ poleMultiplicity f z * R_poly.eval w) z =
              meromorphicOrderAt (fun w ↦ (w - z) ^ poleMultiplicity f z) z +
                meromorphicOrderAt R_poly.eval z :=
          meromorphicOrderAt_mul ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt
            ((meromorphic_poly_eval R_poly) z)
        have hord_P :
            ((poleMultiplicity f z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt P.eval z := by
          rw [hP_eq, hmul_ord, hord_pow]
          exact le_add_of_nonneg_right (analyticAt_poly_eval R_poly z).meromorphicOrderAt_nonneg
        have hpm_eq_neg_m : (poleMultiplicity f z : ℤ) = -m := by
          rw [poleMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z),
            ← hm, WithTop.untop₀_coe]
          omega
        have hsum_ge :
            (0 : WithTop ℤ) ≤ ((poleMultiplicity f z : ℤ) : WithTop ℤ) + (m : WithTop ℤ) := by
          rw [hpm_eq_neg_m, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
        exact hsum_ge.trans (add_le_add hord_P le_rfl)
    let g : ℂ → ℂ := toMeromorphicNFOn pf univ
    have hg_eq : pf =ᶠ[codiscrete ℂ] g := toMeromorphicNFOn_eqOn_codiscrete hpf_m.meromorphicOn
    have hg_nf : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn pf univ
    have hg_diff : Differentiable ℂ g := by
      intro z
      have hnhds : g =ᶠ[𝓝[≠] z] pf :=
        hpf_m.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
      have hord_g : 0 ≤ meromorphicOrderAt g z := by
        rw [meromorphicOrderAt_congr hnhds]
        exact hpf_ord_nn z
      exact ((hg_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        hord_g).differentiableAt
    have hg_not_trans : ¬ IsTranscendental g := by
      intro hg_tr
      obtain ⟨C_P, hC_P⟩ := (isBigO_characteristic_evalRatFunc_log
        (algebraMap ℂ[X] (RatFunc ℂ) P)).bound
      have hmul_le := characteristic_mul_top_eventuallyLE (meromorphic_poly_eval P)
        (meromorphicOrderAt_poly_ne_top hP0) hf.meromorphic hf.meromorphicOrderAt_ne_top
      set K' : ℝ := max C_P 0 + K + 1
      have hK'_pos : 0 < K' := by positivity
      obtain ⟨R_b, hR_b⟩ := eventually_atTop.mp (hC_P.and (hmul_le.and hg_tr.2.1))
      obtain ⟨R_l, hR_l⟩ := (Metric.tendsto_atTop.mp hg_tr.2.2) (1 / K') (one_div_pos.mpr hK'_pos)
      obtain ⟨R, hR_ge, hTR⟩ := hfreq (max R_b R_l)
      have hR_m : max R_b R_l ≤ R := (le_max_left _ _).trans hR_ge
      have hR2 : 2 ≤ R := (le_max_right _ _).trans hR_ge
      have hR1 : 1 ≤ R := by linarith
      obtain ⟨hCP_R, hmul_R, hg_pos⟩ := hR_b R ((le_max_left _ _).trans hR_m)
      have hdist := hR_l R ((le_max_right _ _).trans hR_m)
      have hlog_pos : 0 < Real.log R := Real.log_pos (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hg_pos.le),
        div_lt_iff₀ hg_pos] at hdist
      have hCP_R' : characteristic P.eval ⊤ R ≤ C_P * Real.log R := by
        have heval : P.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P) :=
          funext fun w ↦ (evalRatFunc_algebraMap P w).symm
        rw [← heval] at hCP_R
        rw [Real.norm_of_nonneg (characteristic_nonneg hR1),
          Real.norm_of_nonneg hlog_pos.le] at hCP_R
        exact hCP_R
      have hg_R : characteristic g ⊤ R ≤ K' * Real.log R := by
        rw [← characteristic_congr_codiscrete hg_eq (by linarith)]
        have h1 : characteristic (P.eval * f) ⊤ R ≤
            characteristic P.eval ⊤ R + characteristic f ⊤ R := hmul_R
        change characteristic pf ⊤ R ≤ K' * Real.log R
        have hpf_eq : pf = P.eval * f := rfl
        rw [hpf_eq]
        have hle_sum : characteristic P.eval ⊤ R + characteristic f ⊤ R ≤
            (max C_P 0 + K) * Real.log R := by
          nlinarith [le_max_left C_P 0]
        have hK'_le : (max C_P 0 + K) * Real.log R ≤ K' * Real.log R := by
          dsimp only [K']; nlinarith
        exact h1.trans (hle_sum.trans hK'_le)
      have hcontr : K' * Real.log R < K' * Real.log R := by
        calc K' * Real.log R = Real.log R / (1 / K') := by field_simp [hK'_pos.ne']
          _ < characteristic g ⊤ R := (div_lt_iff₀ (one_div_pos.mpr hK'_pos)).mpr
              (by simpa [mul_comm] using hdist)
          _ ≤ K' * Real.log R := hg_R
      exact lt_irrefl _ hcontr
    obtain ⟨Q, hQ⟩ := (exists_eq_polynomial_eval_or_isTranscendental hg_diff).resolve_right
      hg_not_trans
    refine (isRationalFunction_def f).mpr
      ⟨algebraMap ℂ[X] (RatFunc ℂ) Q / algebraMap ℂ[X] (RatFunc ℂ) P, ?_⟩
    have hdiv_eq := evalRatFunc_eq_div_eventuallyEq hP0
      (r := algebraMap _ _ Q / algebraMap _ _ P) rfl
    filter_upwards [hg_eq, codiscrete_poly_ne_zero hP0, hdiv_eq] with z hzg hPz hrz
    rw [hrz, ← congr_fun hQ z, ← hzg]
    dsimp only [pf]
    rw [mul_comm, mul_div_cancel_right₀ _ hPz]

/-- Every rational non-constant meromorphic function is represented codiscretely by a non-constant
nonzero `r : RatFunc ℂ` of degree `max r.num.natDegree r.denom.natDegree ≥ 1`. -/
theorem exists_ratFunc_not_const_of_isNonconstantMeromorphic {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (hrat : IsRationalFunction f) :
    ∃ r : RatFunc ℂ, ¬ IsConstRatFunc r ∧ r ≠ 0 ∧
      1 ≤ max r.num.natDegree r.denom.natDegree ∧ f =ᶠ[codiscrete ℂ] evalRatFunc r := by
  obtain ⟨r, hr⟩ := (isRationalFunction_def f).mp hrat
  have hnc : ¬ IsConstRatFunc r := fun hc ↦
    hf.not_const (by
      obtain ⟨c, hc'⟩ := (evalRatFunc_const_iff r).mp hc
      exact ⟨c, hr.trans hc'⟩)
  have hr0 : r ≠ 0 := fun h0 ↦ hnc (by rw [h0]; exact (isConstRatFunc_iff 0).mpr ⟨0, by simp⟩)
  have hdeg : 1 ≤ max r.num.natDegree r.denom.natDegree := by
    by_contra! hlt
    have hnum0 : r.num.natDegree = 0 := by omega
    have hden0 : r.denom.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := (RatFunc.eq_C_iff r).mpr ⟨hnum0, hden0⟩
    exact hnc ((isConstRatFunc_iff r).mpr ⟨c, hc⟩)
  exact ⟨r, hnc, hr0, hdeg, hr⟩

/-! ### Section 2: Polynomial Divisor and Counting Identities -/

private lemma divisor_linear_factor (z₀ : ℂ) :
    divisor (fun w : ℂ ↦ w - z₀) univ = Function.locallyFinsuppWithin.single z₀ (1 : ℤ) := by
  ext x
  by_cases hx : x = z₀
  · subst hx
    rw [divisor_sub_const_self (mem_univ x), Function.locallyFinsuppWithin.single_apply]
    simp
  · rw [divisor_sub_const_of_ne hx, Function.locallyFinsuppWithin.single_apply]
    simp [hx]

private lemma divisor_multiset_prod_linear (s : Multiset ℂ) :
    divisor (s.map fun α : ℂ ↦ fun w : ℂ ↦ w - α).prod univ =
      (s.map fun α : ℂ ↦ Function.locallyFinsuppWithin.single α (1 : ℤ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    have hne_lin : ∀ z : ℂ, meromorphicOrderAt (fun w : ℂ ↦ w - α) z ≠ ⊤ := fun z ↦ by
      have hlin : (fun w : ℂ ↦ w - α) = (X - C α).eval := by ext w; simp
      rw [hlin]
      exact meromorphicOrderAt_poly_ne_top (Polynomial.X_sub_C_ne_zero α) z
    have ht_poly : (t.map fun β : ℂ ↦ fun w : ℂ ↦ w - β).prod =
        (t.map fun β : ℂ ↦ X - C β).prod.eval := by
      ext w
      rw [Pi.multiset_prod_apply, Polynomial.eval_multiset_prod, Multiset.map_map,
        Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun β _ ↦ by simp
    have ht_ne0 : (t.map fun β : ℂ ↦ X - C β).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 ↦ by
        obtain ⟨β, _, hβ⟩ := Multiset.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero β hβ
    have hne_t :
        ∀ z : ℂ, meromorphicOrderAt (t.map fun β : ℂ ↦ fun w : ℂ ↦ w - β).prod z ≠ ⊤ :=
      fun z ↦ by rw [ht_poly]; exact meromorphicOrderAt_poly_ne_top ht_ne0 z
    have hm1 : MeromorphicOn (fun w : ℂ ↦ w - α) univ := fun _ _ ↦ by fun_prop
    have hm2 : MeromorphicOn (t.map fun β : ℂ ↦ fun w : ℂ ↦ w - β).prod univ := by
      rw [ht_poly]; exact (meromorphic_poly_eval _).meromorphicOn
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [divisor_mul hm1 hm2 (fun z _ ↦ hne_lin z) (fun z _ ↦ hne_t z),
      divisor_linear_factor α, ih]

private lemma divisor_poly_eq_sum_roots {A : ℂ[X]} (hA : A ≠ 0) :
    divisor A.eval univ =
      (A.roots.map fun α : ℂ ↦ Function.locallyFinsuppWithin.single α (1 : ℤ)).sum := by
  have hsplit : A.Splits := IsAlgClosed.splits A
  have heval : A.eval = A.leadingCoeff • (A.roots.map fun α : ℂ ↦ fun w ↦ w - α).prod := by
    ext w
    rw [hsplit.eval_eq_prod_roots, Pi.smul_apply, smul_eq_mul, Pi.multiset_prod_apply,
      Multiset.map_map]
    rfl
  rw [heval, divisor_const_smul (Polynomial.leadingCoeff_ne_zero.mpr hA),
    divisor_multiset_prod_linear]

private lemma divisor_poly_nonneg (A : ℂ[X]) : 0 ≤ divisor A.eval univ :=
  (AnalyticOnNhd.eval_polynomial A).divisor_nonneg

private lemma locallyFinsupp_multiset_sum_apply (m : Multiset (Function.locallyFinsupp ℂ ℤ))
    (z : ℂ) : m.sum z = (m.map fun D ↦ D z).sum := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons D t ih =>
    simp only [Multiset.sum_cons, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Multiset.map_cons, ih]

private lemma sum_finset_multiset_single (s : Finset ℂ) (m : Multiset ℂ) :
    ∑ z ∈ s, (m.map fun α : ℂ ↦ Function.locallyFinsuppWithin.single α (1 : ℤ) z).sum =
      (m.map fun α : ℂ ↦
        ∑ z ∈ s, Function.locallyFinsuppWithin.single α (1 : ℤ) z).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

/-- For a nonzero complex polynomial `A`, `(divisor A.eval univ)⁺` has finite support whose total
multiplicity sum equals `A.natDegree`. -/
theorem sum_posPart_divisor_poly {A : ℂ[X]} (hA : A ≠ 0) :
    ∃ hfin : (divisor A.eval univ)⁺.support.Finite,
      ∑ z ∈ hfin.toFinset, (divisor A.eval univ)⁺ z = (A.natDegree : ℤ) := by
  have hpos : (divisor A.eval univ)⁺ = divisor A.eval univ :=
    posPart_eq_self.mpr (divisor_poly_nonneg A)
  have hdiv := divisor_poly_eq_sum_roots hA
  have hfin : (divisor A.eval univ)⁺.support.Finite := by
    rw [hpos]
    exact (finite_poly_roots_set hA).subset fun z hz ↦ by
      by_contra hnz
      have hord0 : meromorphicOrderAt A.eval z = 0 := by
        have han := analyticAt_poly_eval A z
        rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hnz]
        simp
      rw [Function.mem_support, divisor_apply (meromorphic_poly_eval A).meromorphicOn (mem_univ z),
        hord0, WithTop.untop₀_zero] at hz
      exact hz rfl
  let S : Finset ℂ := hfin.toFinset
  have hmem_supp : ∀ α ∈ A.roots, α ∈ S := fun α hα ↦ by
    rw [Set.Finite.mem_toFinset, Function.mem_support, hpos, hdiv]
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hα
    rw [ht, Multiset.map_cons, Multiset.sum_cons, Function.locallyFinsuppWithin.coe_add,
      Pi.add_apply]
    simp only [Function.locallyFinsuppWithin.single_apply, ite_true]
    have hnn :
        ∀ x : Multiset ℂ,
          0 ≤ (x.map fun β : ℂ ↦ Function.locallyFinsuppWithin.single β (1 : ℤ)).sum α := by
      intro x
      induction x using Multiset.induction_on with
      | empty => simp
      | cons γ u ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Function.locallyFinsuppWithin.coe_add,
          Pi.add_apply]
        have h1 : 0 ≤ Function.locallyFinsuppWithin.single γ (1 : ℤ) α := by
          by_cases h : α = γ <;> simp [Function.locallyFinsuppWithin.single_apply, h]
        exact add_nonneg h1 ih
    linarith [hnn t]
  have hsum_eq : ∑ z ∈ S, (divisor A.eval univ)⁺ z = (A.natDegree : ℤ) := by
    have hsum_pos : ∑ z ∈ S, (divisor A.eval univ)⁺ z = ∑ z ∈ S, divisor A.eval univ z :=
      Finset.sum_congr rfl fun z _ ↦ by rw [hpos]
    rw [hsum_pos]
    simp_rw [hdiv, locallyFinsupp_multiset_sum_apply, Multiset.map_map, Function.comp_apply]
    rw [sum_finset_multiset_single]
    have hcongr :
        A.roots.map (fun α : ℂ ↦
            ∑ z ∈ S, Function.locallyFinsuppWithin.single α (1 : ℤ) z) =
          A.roots.map (fun _ ↦ (1 : ℤ)) := by
      refine Multiset.map_congr rfl fun α hα ↦ ?_
      rw [Finset.sum_eq_single α
        (fun b _ hba ↦ by simp [Function.locallyFinsuppWithin.single_apply, hba])
        (fun h ↦ absurd (hmem_supp α hα) h)]
      simp [Function.locallyFinsuppWithin.single_apply]
    rw [hcongr, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one,
      IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hfin, hsum_eq⟩

private lemma multiset_map_sub_sum (m : Multiset ℂ) (a : ℝ) (g : ℂ → ℝ) :
    (m.map fun α ↦ a - g α).sum = (m.card : ℝ) * a - (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- For any nonzero `A : ℂ[X]`, `(divisor A.eval univ)⁺.logCounting r = A.natDegree * log r - C`
eventually as `r → +∞`. -/
theorem logCounting_poly_eventuallyEq {A : ℂ[X]} (hA : A ≠ 0) :
    ∃ C : ℝ, ∀ᶠ r in atTop,
      (divisor A.eval univ)⁺.logCounting r = (A.natDegree : ℝ) * Real.log r - C := by
  have hpos : (divisor A.eval univ)⁺ = divisor A.eval univ :=
    posPart_eq_self.mpr (divisor_poly_nonneg A)
  have hdiv := divisor_poly_eq_sum_roots hA
  set C : ℝ := (A.roots.map fun α : ℂ ↦ Real.log ‖α‖).sum
  obtain ⟨R₀, hR₀⟩ := A.roots.toFinset.finite_toSet.isBounded.exists_norm_le
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with r hr
  rw [hpos, hdiv, map_multiset_sum (Function.locallyFinsuppWithin.logCounting (E := ℂ)),
    Pi.multiset_sum_apply, Multiset.map_map, Multiset.map_map]
  have hcongr :
      A.roots.map (fun α : ℂ ↦
          (Function.locallyFinsuppWithin.single α (1 : ℤ)).logCounting r) =
        A.roots.map (fun α : ℂ ↦ Real.log r - Real.log ‖α‖) := by
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hnorm : ‖α‖ ≤ r := (hR₀ α (Multiset.mem_toFinset.mpr hα)).trans hr
    simp [Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const hnorm]
  change (A.roots.map (fun α : ℂ ↦
    (Function.locallyFinsuppWithin.single α (1 : ℤ)).logCounting r)).sum = _
  rw [hcongr, multiset_map_sub_sum, IsAlgClosed.card_roots_eq_natDegree]

/-- Exact asymptotic leading term of `characteristic (evalRatFunc r) ⊤ R` for `r ≠ 0`. -/
theorem isBigO_characteristic_top_evalRatFunc_sub_natDegree_mul_log {r : RatFunc ℂ}
    (hr : r ≠ 0) :
    (fun R ↦ characteristic (evalRatFunc r) ⊤ R -
      (max r.num.natDegree r.denom.natDegree : ℝ) * Real.log R) =O[atTop] (1 : ℝ → ℝ) := by
  have hne : ¬ ∃ w : ℂ, (id : ℂ → ℂ) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rw [← isBigO_characteristic_top_one_iff Meromorphic.id]
    exact not_isBigO_characteristic_id_top_one
  have hid : characteristic (id : ℂ → ℂ) ⊤ =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hdiv : (divisor (id : ℂ → ℂ) univ)⁻ = 0 := negPart_eq_zero.mpr fun z ↦ by
      rw [divisor_apply Meromorphic.id.meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr analyticAt_id.meromorphicOrderAt_nonneg
    have hprox : proximity (id : ℂ → ℂ) ⊤ R = Real.log R := by
      rw [proximity_top]
      refine circleAverage_const_on_circle fun z hz ↦ ?_
      rw [mem_sphere_zero_iff_norm, abs_of_nonneg (zero_le_one.trans hR)] at hz
      simp only [id_eq, hz,
        posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hR)]; exact hR)]
    simp [characteristic, hprox, logCounting_top, hdiv]
  have hO := isBigO_characteristic_polynomial_div_comp_sub_of_coprime
    (RatFunc.num_ne_zero hr) (RatFunc.denom_ne_zero r) (RatFunc.isCoprime_num_denom r)
    Meromorphic.id hne
  have heval : (fun z ↦ r.num.eval (id z) / r.denom.eval (id z)) = evalRatFunc r :=
    funext fun z ↦ (evalRatFunc_def r z).symm
  rw [heval] at hO
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hid] with R hR
  simp [hR]

end Papers.arxiv_1608_02228
