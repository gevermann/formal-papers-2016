module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty, "On
   the Generalizations of Br\"{u}ck Conjecture", arXiv:1608.02543,
   https://arxiv.org/abs/1608.02543, DOI: https://doi.org/10.4134/CKMS.2016.31.2.311. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Papers.arxiv_1608_02543.CountingDefs

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Non-Constant Meromorphic Dichotomy and Small Error Helpers

Establishes the rational-vs-transcendental dichotomy for non-constant meromorphic functions on `ℂ`
and basic closure lemmas for `IsSmallErrorMeas` (`S(r, f)`).

## Main declarations

* `NonConstantMeromorphic.not_eventuallyEq_const`,
  `NonConstantMeromorphic.tendsto_characteristic_top_atTop`,
  `IsSmallErrorMeas.of_nonConstantMeromorphic_const`,
  `IsSmallErrorMeas.of_nonConstantMeromorphic_isBigO_one`,
  `IsSmallErrorMeas.proximity_top_of_isSmallErrorMeas_characteristic`,
  `IsSmallErrorMeas.logCounting_top_of_isSmallErrorMeas_characteristic`,
  `IsSmallErrorMeas.logCounting_zero_of_isSmallErrorMeas_characteristic`.
* `not_isTranscendental_of_isRationalFunction`,
  `isRationalFunction_or_isTranscendental`,
  `NonConstantMeromorphic.isRationalFunction_or_isTranscendental`,
  `NonConstantMeromorphic.isRationalFunction_iff_not_isTranscendental`.

## Source correspondence

* `main.tex`, Section 1 (lines 52–68) and Section 2 (lines
  183–185).
-/

public section

open Asymptotics Bornology Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
  ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Section 1: Private Polynomial and Unintegrated Counting Utilities -/

private lemma finite_poly_roots {p : ℂ[X]} (hp : p ≠ 0) : {z : ℂ | p.eval z = 0}.Finite :=
  p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
    exact hz

private lemma poly_eval_ne_zero_codiscrete {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hopen : IsOpen ({w : ℂ | p.eval w = 0} \ {z})ᶜ :=
    ((finite_poly_roots hp).subset sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

private lemma meromorphic_poly_eval (p : ℂ[X]) : Meromorphic fun w ↦ p.eval w :=
  fun z ↦ (p.differentiable.analyticAt z).meromorphicAt

private lemma meromorphicOrderAt_finset_prod_sub_pow (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ ∏ p ∈ s, (w - p) ^ m p) z =
      if z ∈ s then (m z : WithTop ℤ) else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [meromorphicOrderAt_const]
  | insert a s ha ih =>
    have hprod : (fun w ↦ ∏ p ∈ insert a s, (w - p) ^ m p) =
        fun w ↦ (w - a) ^ m a * ∏ p ∈ s, (w - p) ^ m p := by
      ext w
      exact Finset.prod_insert ha
    have ha_an : AnalyticAt ℂ (fun w ↦ w - a) z := analyticAt_id.sub analyticAt_const
    have hs_mero : MeromorphicAt (fun w ↦ ∏ p ∈ s, (w - p) ^ m p) z := by
      refine MeromorphicAt.fun_prod fun p _ ↦ ?_
      exact ((analyticAt_id.sub analyticAt_const).pow (m p)).meromorphicAt
    rw [hprod]
    change meromorphicOrderAt
      (((fun w ↦ w - a) ^ m a) * fun w ↦ ∏ p ∈ s, (w - p) ^ m p) z = _
    rw [meromorphicOrderAt_mul (ha_an.pow (m a)).meromorphicAt hs_mero,
      meromorphicOrderAt_pow ha_an.meromorphicAt, ih]
    by_cases hza : z = a
    · subst hza
      have h1 : meromorphicOrderAt (fun w : ℂ ↦ w - z) z = 1 := by
        have hza' : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z := analyticAt_id.sub analyticAt_const
        rw [hza'.meromorphicOrderAt_eq,
          hza'.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self z) (by simp)]
        simp
      rw [h1, mul_one]
      simp [ha]
    · have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
        rw [ha_an.meromorphicOrderAt_eq, ha_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]
        simp
      rw [h0, mul_zero, zero_add]
      simp [Finset.mem_insert, hza]

private lemma unintegratedCounting_ge_card_of_subset {f : ℂ → ℂ} {t : Finset ℂ} {R : ℝ}
    (ht : ∀ z ∈ t, z ∈ closedBall (0 : ℂ) R ∧ 0 < poleMultiplicity f z) :
    (t.card : ℝ) ≤ unintegratedCounting f R := by
  classical
  rw [unintegratedCounting_def, finsum_mem_def]
  let g : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator fun z ↦ (poleMultiplicity f z : ℝ)
  have hsupp : g.support.Finite := by
    refine ((divisor f univ).toClosedBall R |>.finiteSupport
      (isCompact_closedBall (0 : ℂ) |R|)).subset fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    have hmem : z ∈ closedBall (0 : ℂ) R := by
      by_contra hnot
      exact hz (Set.indicator_of_notMem hnot _)
    have hmem_abs : z ∈ closedBall (0 : ℂ) |R| := closedBall_subset_closedBall (le_abs_self R) hmem
    rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem_abs]
    intro h0
    apply hz
    dsimp only [g]
    rw [Set.indicator_of_mem hmem, poleMultiplicity_def, h0]
    simp
  have hgnn : ∀ z : ℂ, 0 ≤ g z := fun z ↦
    Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) z
  let T : Finset ℂ := t ∪ hsupp.toFinset
  have hfinsum : (∑ᶠ z, g z) = ∑ z ∈ T, g z := by
    refine finsum_eq_sum_of_support_subset g fun z hz ↦ ?_
    exact Finset.mem_coe.mpr (Finset.mem_union_right t (hsupp.mem_toFinset.mpr hz))
  have h1 : (t.card : ℝ) ≤ ∑ z ∈ t, g z := by
    rw [← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    dsimp only [g]
    rw [Set.indicator_of_mem (ht z hz).1]
    exact_mod_cast Nat.succ_le_of_lt (ht z hz).2
  have h2 : ∑ z ∈ t, g z ≤ ∑ z ∈ T, g z :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ hgnn _
  exact (h1.trans h2).trans_eq hfinsum.symm

/-! ### Section 2: Non-Constant Meromorphic Helpers and Rational-vs-Transcendental Dichotomy -/

/-- A non-constant meromorphic function is not codiscretely equal to any constant. -/
theorem NonConstantMeromorphic.not_eventuallyEq_const {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) :
    ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w :=
  ((nonConstantMeromorphic_def f).mp hf).2

/-- For every non-constant meromorphic function `f : ℂ → ℂ`, `characteristic f ⊤ r → ∞`. -/
theorem NonConstantMeromorphic.tendsto_characteristic_top_atTop {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) :
    Tendsto (characteristic f ⊤) atTop atTop :=
  ValueDistribution.tendsto_characteristic_top_atTop hf.meromorphic hf.not_eventuallyEq_const

/-- Any real constant is `S(r, f)` for a non-constant meromorphic function `f`. -/
theorem IsSmallErrorMeas.of_nonConstantMeromorphic_const {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (c : ℝ) : IsSmallErrorMeas f (fun _ ↦ c) :=
  IsSmallErrorMeas.of_const hf.tendsto_characteristic_top_atTop c

/-- Any bounded quantity `O(1)` is `S(r, f)` for a non-constant meromorphic function `f`. -/
theorem IsSmallErrorMeas.of_nonConstantMeromorphic_isBigO_one {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) {S : ℝ → ℝ} (hO : S =O[atTop] (1 : ℝ → ℝ)) :
    IsSmallErrorMeas f S :=
  IsSmallErrorMeas.of_isBigO_one hf.tendsto_characteristic_top_atTop hO

/-- If `T(r, g) = S(r, f)`, then `m(r, g) = S(r, f)`. -/
theorem IsSmallErrorMeas.proximity_top_of_isSmallErrorMeas_characteristic {f g : ℂ → ℂ}
    (hg : IsSmallErrorMeas f (characteristic g ⊤)) :
    IsSmallErrorMeas f (proximity g ⊤) := by
  refine hg.of_abs_le ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h1 : 0 ≤ proximity g ⊤ r := proximity_nonneg r
  have h2 : 0 ≤ logCounting g ⊤ r := logCounting_nonneg hr
  have h3 : characteristic g ⊤ r = proximity g ⊤ r + logCounting g ⊤ r := rfl
  rw [abs_of_nonneg h1, abs_of_nonneg (characteristic_nonneg hr), h3]
  linarith

/-- If `T(r, g) = S(r, f)`, then `N(r, ∞; g) = S(r, f)`. -/
theorem IsSmallErrorMeas.logCounting_top_of_isSmallErrorMeas_characteristic {f g : ℂ → ℂ}
    (hg : IsSmallErrorMeas f (characteristic g ⊤)) :
    IsSmallErrorMeas f (logCounting g ⊤) := by
  refine hg.of_abs_le ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h1 : 0 ≤ proximity g ⊤ r := proximity_nonneg r
  have h2 : 0 ≤ logCounting g ⊤ r := logCounting_nonneg hr
  have h3 : characteristic g ⊤ r = proximity g ⊤ r + logCounting g ⊤ r := rfl
  rw [abs_of_nonneg h2, abs_of_nonneg (characteristic_nonneg hr), h3]
  linarith

/-- If `T(r, g) = S(r, f)` and `g` is meromorphic, then `N(r, 0; g) = S(r, f)`. -/
theorem IsSmallErrorMeas.logCounting_zero_of_isSmallErrorMeas_characteristic {f g : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (hgm : Meromorphic g)
    (hg : IsSmallErrorMeas f (characteristic g ⊤)) :
    IsSmallErrorMeas f (logCounting g 0) := by
  set C : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  refine (hg.add (IsSmallErrorMeas.of_nonConstantMeromorphic_const hf C)).of_abs_le ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h1 : 0 ≤ logCounting g 0 r := logCounting_nonneg hr
  have h2 : logCounting g 0 r ≤ characteristic g⁻¹ ⊤ r := by
    rw [← logCounting_inv]
    exact le_add_of_nonneg_left (proximity_nonneg r)
  have h3 : characteristic g⁻¹ ⊤ r ≤ characteristic g ⊤ r + C := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hgm (R := r))).1]
  have hC : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hT : 0 ≤ characteristic g ⊤ r := characteristic_nonneg hr
  rw [abs_of_nonneg h1, abs_of_nonneg (add_nonneg hT hC)]
  exact h2.trans h3

/-- No rational function is transcendental in the Nevanlinna sense. -/
theorem not_isTranscendental_of_isRationalFunction {f : ℂ → ℂ} (hf : IsRationalFunction f) :
    ¬ IsTranscendental f :=
  not_isTranscendental_of_isBigO_log hf.isBigO_characteristic_log

/-- Every non-constant meromorphic function on `ℂ` is either a rational function or
transcendental in the Nevanlinna sense. -/
theorem isRationalFunction_or_isTranscendental {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) :
    IsRationalFunction f ∨ IsTranscendental f := by
  classical
  by_cases ht : IsTranscendental f
  · exact Or.inr ht
  · left
    have hnot_lim : ¬ Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
      fun hlim ↦ ht ((isTranscendental_def f).mpr ⟨hf.meromorphic,
        hf.tendsto_characteristic_top_atTop.eventually_gt_atTop 0, hlim⟩)
    rw [Metric.tendsto_atTop] at hnot_lim
    push Not at hnot_lim
    obtain ⟨ε, hε, hfreq⟩ := hnot_lim
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      (hf.tendsto_characteristic_top_atTop.eventually_gt_atTop 0)
    set M : ℝ := ε⁻¹
    have hseq : ∀ R₀ : ℝ, ∃ R ≥ R₀, 2 ≤ R ∧ characteristic f ⊤ R ≤ M * Real.log R := by
      intro R₀
      obtain ⟨R, hR_ge, hdist⟩ := hfreq (max R₀ (max R₁ 2))
      have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge
      have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
      have hR2 : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
      have hT_pos : 0 < characteristic f ⊤ R := hR₁ R hRR₁
      have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le),
        le_div_iff₀ hT_pos] at hdist
      exact ⟨R, hRR₀, hR2, (le_inv_mul_iff₀ hε).mpr (by linarith)⟩
    have hunint_le : ∀ r : ℝ, 1 ≤ r → unintegratedCounting f r ≤ M := by
      intro r hr1
      by_contra! hgt
      set u : ℝ := unintegratedCounting f r
      have hsub_pos : 0 < u - M := sub_pos.mpr hgt
      obtain ⟨R, hR_ge, _, hTR⟩ :=
        hseq (max (r + 1) (Real.exp ((u / (u - M)) * Real.log r + 1)))
      have hrR : r < R := by linarith [(le_max_left _ _).trans hR_ge]
      have hexp_le : Real.exp ((u / (u - M)) * Real.log r + 1) ≤ R :=
        (le_max_right _ _).trans hR_ge
      have hR_pos : 0 < R := (zero_lt_one.trans_le hr1).trans hrR
      have hlog_gt : (u / (u - M)) * Real.log r < Real.log R := by
        have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp] at h1
        linarith
      have hmul_gt : u * Real.log r < (u - M) * Real.log R := by
        have h1 := mul_lt_mul_of_pos_right hlog_gt hsub_pos
        rw [mul_right_comm, div_mul_cancel₀ _ hsub_pos.ne'] at h1
        linarith
      have hlog_div : M * Real.log R < u * Real.log (R / r) := by
        rw [Real.log_div hR_pos.ne' (zero_lt_one.trans_le hr1).ne']
        linarith
      have hstieltjes := unintegratedCounting_mul_log_div_le_logCounting_sub f
        (zero_lt_one.trans_le hr1) hrR.le
      have hN_le : logCounting f ⊤ R - logCounting f ⊤ r ≤ characteristic f ⊤ R := by
        have hNr : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1
        have hmR : 0 ≤ proximity f ⊤ R := proximity_nonneg R
        change logCounting f ⊤ R - logCounting f ⊤ r ≤ proximity f ⊤ R + logCounting f ⊤ R
        linarith
      linarith
    have hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
      by_contra hinf
      obtain ⟨n, hn⟩ := exists_nat_gt M
      obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf n
      set R : ℝ := 1 + ∑ z ∈ t, ‖z‖
      have hR1 : 1 ≤ R := by
        dsimp only [R]
        linarith [Finset.sum_nonneg (s := t) fun (z : ℂ) _ ↦ norm_nonneg z]
      have hcard_le := unintegratedCounting_ge_card_of_subset (f := f) (t := t) (R := R)
        fun z hz ↦ ⟨by
          rw [mem_closedBall_zero_iff]
          dsimp only [R]
          have hle := Finset.single_le_sum (f := fun w : ℂ ↦ ‖w‖) (fun _ _ ↦ norm_nonneg _) hz
          linarith, ht_sub hz⟩
      rw [ht_card] at hcard_le
      linarith [hunint_le R hR1]
    set poles : Finset ℂ := hfin.toFinset
    set Q : ℂ[X] := ∏ p ∈ poles, (X - C p) ^ poleMultiplicity f p
    have hQ0 : Q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero p)
    have hQ_eval : Q.eval = fun w ↦ ∏ p ∈ poles, (w - p) ^ poleMultiplicity f p := by
      ext w
      simp [Q, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    set g : ℂ → ℂ := fun w ↦ Q.eval w * f w
    have hg_mero : Meromorphic g := (meromorphic_poly_eval Q).mul hf.meromorphic
    have hg_ord : ∀ z : ℂ, 0 ≤ meromorphicOrderAt g z := fun z ↦ by
      have hQ_ord : meromorphicOrderAt Q.eval z = (poleMultiplicity f z : WithTop ℤ) := by
        rw [hQ_eval, meromorphicOrderAt_finset_prod_sub_pow]
        by_cases hz : z ∈ poles
        · simp [hz]
        · have hz0 : poleMultiplicity f z = 0 := by
            by_contra hne
            exact hz (hfin.mem_toFinset.mpr (Nat.pos_of_ne_zero hne))
          simp [hz, hz0]
      lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with n hn
      have hpm : poleMultiplicity f z = (-n).toNat := by
        rw [poleMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hn,
          WithTop.untop₀_coe]
      change 0 ≤ meromorphicOrderAt (Q.eval * f) z
      rw [meromorphicOrderAt_mul (meromorphic_poly_eval Q z) (hf.meromorphic z), hQ_ord, ← hn, hpm]
      exact_mod_cast (by omega : (0 : ℤ) ≤ ((-n).toNat : ℤ) + n)
    set g₀ : ℂ → ℂ := toMeromorphicNFOn g univ
    have hg₀_nf : MeromorphicNFOn g₀ univ := meromorphicNFOn_toMeromorphicNFOn g univ
    have hg_eq : g =ᶠ[codiscrete ℂ] g₀ := toMeromorphicNFOn_eqOn_codiscrete hg_mero.meromorphicOn
    have hg₀_diff : Differentiable ℂ g₀ := fun z ↦ by
      have han : AnalyticAt ℂ g₀ z := by
        rw [← (hg₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
          meromorphicOrderAt_toMeromorphicNFOn hg_mero.meromorphicOn (mem_univ z)]
        exact hg_ord z
      exact han.differentiableAt
    have hg₀_not_trans : ¬ IsTranscendental g₀ := by
      intro htr
      have hQ_eq : Q.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) Q) :=
        funext fun z ↦ (evalRatFunc_algebraMap Q z).symm
      have hQ_bigO : characteristic Q.eval ⊤ =O[atTop] Real.log := by
        rw [hQ_eq]
        exact isBigO_characteristic_evalRatFunc_log _
      obtain ⟨CQ, _, hCQ_ev⟩ := hQ_bigO.exists_pos
      set C' : ℝ := max (CQ + M) 1
      have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ 1)
      obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hCQ_ev.bound.and
        ((htr.tendsto_characteristic_top_atTop.eventually_gt_atTop 0).and
          (htr.2.2.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / (2 * C'))))))
      obtain ⟨R, hR_ge, hR2, hTR⟩ := hseq (max R₂ 2)
      obtain ⟨hCQ_R, hg₀_pos, hdist⟩ := hR₂ R ((le_max_left R₂ 2).trans hR_ge)
      have hR1 : 1 ≤ R := by linarith
      have hlog_pos : 0 < Real.log R := Real.log_pos (by linarith)
      have hTQ_le : characteristic Q.eval ⊤ R ≤ CQ * Real.log R := by
        rwa [Real.norm_of_nonneg (characteristic_nonneg hR1), Real.norm_of_nonneg hlog_pos.le] at
          hCQ_R
      have hTg₀_le : characteristic g₀ ⊤ R ≤ C' * Real.log R := by
        rw [characteristic_congr_codiscrete hg_eq.symm (by linarith)]
        have hmul := characteristic_mul_top_le_add (meromorphic_poly_eval Q) hf.meromorphic hR1
        have hC_le : CQ + M ≤ C' := le_max_left _ 1
        calc characteristic (Q.eval * f) ⊤ R
            ≤ characteristic Q.eval ⊤ R + characteristic f ⊤ R := hmul
          _ ≤ CQ * Real.log R + M * Real.log R := add_le_add hTQ_le hTR
          _ = (CQ + M) * Real.log R := by ring
          _ ≤ C' * Real.log R := mul_le_mul_of_nonneg_right hC_le hlog_pos.le
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg hlog_pos.le hg₀_pos.le), div_lt_iff₀ hg₀_pos] at hdist
      have hmul := mul_lt_mul_of_pos_left hdist (by positivity : (0 : ℝ) < 2 * C')
      have hsimp : (2 * C') * (1 / (2 * C') * characteristic g₀ ⊤ R) = characteristic g₀ ⊤ R := by
        field_simp [hC'_pos.ne']
      rw [hsimp] at hmul
      linarith
    obtain ⟨P, hP⟩ := (exists_eq_polynomial_eval_or_isTranscendental hg₀_diff).resolve_right
      hg₀_not_trans
    set r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
    refine (isRationalFunction_def f).mpr ⟨r, ?_⟩
    filter_upwards [hg_eq, poly_eval_ne_zero_codiscrete hQ0,
      evalRatFunc_eq_div_eventuallyEq hQ0 (rfl : r = _)] with z hgz hQz hrz
    rw [hrz, eq_div_iff hQz, mul_comm]
    change g z = P.eval z
    rw [hgz, hP]

/-- Dot-notation alias for `isRationalFunction_or_isTranscendental`. -/
theorem NonConstantMeromorphic.isRationalFunction_or_isTranscendental {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) : IsRationalFunction f ∨ IsTranscendental f :=
  Papers.arxiv_1608_02543.isRationalFunction_or_isTranscendental hf

/-- A non-constant meromorphic function is rational if and only if it is not transcendental. -/
theorem NonConstantMeromorphic.isRationalFunction_iff_not_isTranscendental {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) : IsRationalFunction f ↔ ¬ IsTranscendental f :=
  ⟨fun hrat ↦ not_isTranscendental_of_isRationalFunction hrat,
    fun hnot ↦ (hf.isRationalFunction_or_isTranscendental).resolve_right hnot⟩

end Papers.arxiv_1608_02543
