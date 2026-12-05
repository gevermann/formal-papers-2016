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

public import Papers.arxiv_1608_02543.CountingDefs
public import Papers.arxiv_1608_02543.DiffPolyDefs

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.Counting
import Papers.arxiv_1608_02543.ExampleHelpers
import Papers.arxiv_1608_02543.SpecialFuncHelpers

/-!
# Refutations of Literal Lemma 2.8

Formal disproofs under standard Lean axioms of the literal statement of Lemma 2.8 (`\label{l2.8}`
in `main.tex`, line 198), both at order `k = 0` (`f = sin`,
`P = Q = f`) and at genuine derivative order `k = 1` (`f = sin^2`, `P = Q = f'`).

## Main declarations

* `refutes_lemma_2_8`: disproves Lemma 2.8 at `k = 0` via `f = Complex.sin`, `P = Q = X 0`.
* `refutes_lemma_2_8_order_one`: disproves Lemma 2.8 at `k = 1` via `f(z) = sin(z) ^ 2`,
  `P = Q = X 1`.

## Source correspondence

* `main.tex`, Section 2 (lines 198–204).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-- Formal refutation of the literal Lemma 2.8 (`\label{l2.8}` in
`main.tex`, line 198), witnessed by `k = 0`, `f = Complex.sin`,
and `P = Q = MvPolynomial.X 0`. -/
theorem refutes_lemma_2_8 :
    ¬ ∀ (k : ℕ) (f : ℂ → ℂ) (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)),
      NonConstantMeromorphic f →
      IsSmallCoeffDiffPoly f P →
      IsSmallCoeffDiffPoly f Q →
      ¬ (evalDiffPoly P f =ᶠ[codiscrete ℂ] 0) →
      ¬ (evalDiffPoly Q f =ᶠ[codiscrete ℂ] 0) →
      0 < lowerDeg Q →
      ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
        ∀ᶠ r : ℝ in atTop,
          logCounting (evalDiffPoly P f) 0 r ≤
            ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) / (lowerDeg Q : ℝ) *
                proximity (evalDiffPoly Q f) 0 r +
              ((diffWeight P : ℝ) - (upperDeg P : ℝ)) * truncatedLogCounting f ⊤ r +
              ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * countingGe f 0 (k + 1) r +
              (muWeight P : ℝ) * reducedCountingGe f 0 (k + 1) r +
              (upperDeg P : ℝ) * countingLe f 0 k r + S r := by
  intro hlem
  let P : MvPolynomial (Fin 1) (ℂ → ℂ) := MvPolynomial.X 0
  have hsup : P.support = {Finsupp.single (0 : Fin 1) 1} := by
    rw [MvPolynomial.support_X]
  have hcoeff : IsSmallCoeffDiffPoly Complex.sin P := by
    rw [isSmallCoeffDiffPoly_iff]
    refine ⟨MvPolynomial.X_ne_zero 0, fun d hd ↦ ?_⟩
    rw [hsup, Finset.mem_singleton] at hd
    subst hd
    have hc : P.coeff (Finsupp.single (0 : Fin 1) 1) = fun _ ↦ (1 : ℂ) := by
      ext z
      simp [P, MvPolynomial.coeff_X]
    rw [hc]
    refine ⟨Meromorphic.const 1,
      not_eventuallyEq_zero_of_analyticAt_ne_zero (analyticAt_const (x := (0 : ℂ))) one_ne_zero,
      ?_⟩
    simp only [characteristic_const, norm_one, Real.posLog_one]
    exact IsSmallErrorMeas.zero Complex.sin
  have heval : evalDiffPoly P Complex.sin = Complex.sin := by
    ext z; simp [P]
  have hne0 : ¬ (evalDiffPoly P Complex.sin =ᶠ[codiscrete ℂ] 0) := by
    rw [heval]
    exact nonConstantMeromorphic_csin.not_eventuallyEq_zero
  have hdeg : 0 < lowerDeg P := by
    rw [lowerDeg_def]
    have hne : P.support.Nonempty := by rw [hsup]; exact Finset.singleton_nonempty _
    rw [dite_eq_left hne]
    simp only [hsup, Finset.inf'_singleton, monomialDeg_single, Nat.zero_lt_one]
  obtain ⟨S, hS_meas, hS_ev⟩ := hlem 0 Complex.sin P P nonConstantMeromorphic_csin
    hcoeff hcoeff hne0 hne0 hdeg
  have hu : upperDeg P = 1 := by rw [upperDeg_def, hsup]; simp
  have hl : lowerDeg P = 1 := by
    have hne : P.support.Nonempty := by rw [hsup]; exact Finset.singleton_nonempty _
    rw [lowerDeg_def, dite_eq_left hne]
    simp only [hsup, Finset.inf'_singleton, monomialDeg_single]
  have hw : diffWeight P = 1 := by rw [diffWeight_def, hsup]; simp
  have hmu : muWeight P = 0 := by rw [muWeight_def, hsup]; simp
  have hle0 : ∀ r : ℝ, countingLe Complex.sin 0 0 r = 0 := fun r ↦ by
    rw [countingLe_def,
      filterDivisor_eq_zero_of_pointwise (fun z hz ↦ by
        rw [← int_cast_valMult, show valMult Complex.sin 0 z = 0 from Nat.eq_zero_of_le_zero hz]
        rfl),
      map_zero, Pi.zero_apply]
  have hS_ge : ∀ᶠ r : ℝ in atTop, ValueDistribution.logCounting Complex.sin 0 r ≤ S r := by
    filter_upwards [hS_ev] with r hr
    rw [heval, hu, hl, hw, hmu, hle0] at hr
    simpa using hr
  rw [isSmallErrorMeas_def] at hS_meas
  obtain ⟨E, _, hE_fin, hE_bd⟩ := hS_meas
  have hfreq : ∃ᶠ r : ℝ in atTop, r ∉ E :=
    (hasZeroUpperDensity_of_measure_ne_top hE_fin.ne).frequently_notMem
  have hε : 0 < 1 / (8 * Real.pi) := by positivity
  have hbound : ∀ᶠ r : ℝ in atTop,
      4 * Real.pi ≤ r ∧ 1 ≤ r ∧
        (r ∉ E → |S r| ≤ 1 / (8 * Real.pi) * characteristic Complex.sin ⊤ r) ∧
        ValueDistribution.logCounting Complex.sin 0 r ≤ S r :=
    (eventually_ge_atTop (4 * Real.pi)).and ((eventually_ge_atTop 1).and
      ((hE_bd (1 / (8 * Real.pi)) hε).and hS_ge))
  obtain ⟨r, hrE, hr4pi, hr1, hrS, hsin_le⟩ := (hfreq.and_eventually hbound).exists
  have hT_le : characteristic Complex.sin ⊤ r ≤ 2 * r := by
    have h1 := characteristic_csin_top_le (zero_le_one.trans hr1)
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlow := logCounting_csin_zero_ge hr4pi
  have hS_up : S r ≤ r / (4 * Real.pi) := by
    have h1 := (abs_le.mp (hrS hrE)).2
    have h2 : 1 / (8 * Real.pi) * characteristic Complex.sin ⊤ r ≤ 1 / (8 * Real.pi) * (2 * r) :=
      mul_le_mul_of_nonneg_left hT_le hε.le
    linarith [h1, h2, show 1 / (8 * Real.pi) * (2 * r) = r / (4 * Real.pi) by ring]
  have hdiv : r / Real.pi = 4 * (r / (4 * Real.pi)) := by ring
  have hcontra : r / (4 * Real.pi) ≤ 1 / 2 := by linarith [hlow, hsin_le, hS_up, hdiv]
  have hbig : 1 ≤ r / (4 * Real.pi) := (one_le_div (by positivity : 0 < 4 * Real.pi)).mpr hr4pi
  linarith

/-- Formal refutation of Lemma 2.8 (`\label{l2.8}` in
`main.tex`, line 198) at genuine derivative order `k = 1` with
`ContainsDeriv P`, `ContainsDeriv Q`, and non-constant `P[f]` and `Q[f]`, witnessed by
`f(z) = sin(z) ^ 2` and `P = Q = MvPolynomial.X 1`. -/
theorem refutes_lemma_2_8_order_one :
    ¬ ∀ (k : ℕ) (f : ℂ → ℂ) (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)),
      1 ≤ k →
      NonConstantMeromorphic f →
      IsSmallCoeffDiffPoly f P →
      IsSmallCoeffDiffPoly f Q →
      ContainsDeriv P →
      ContainsDeriv Q →
      NonConstantMeromorphic (evalDiffPoly P f) →
      NonConstantMeromorphic (evalDiffPoly Q f) →
      0 < lowerDeg Q →
      ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
        ∀ᶠ r : ℝ in atTop,
          logCounting (evalDiffPoly P f) 0 r ≤
            ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) / (lowerDeg Q : ℝ) *
                proximity (evalDiffPoly Q f) 0 r +
              ((diffWeight P : ℝ) - (upperDeg P : ℝ)) * truncatedLogCounting f ⊤ r +
              ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * countingGe f 0 (k + 1) r +
              (muWeight P : ℝ) * reducedCountingGe f 0 (k + 1) r +
              (upperDeg P : ℝ) * countingLe f 0 k r + S r := by
  intro hlem
  let f : ℂ → ℂ := fun z ↦ Complex.sin z ^ 2
  let P : MvPolynomial (Fin 2) (ℂ → ℂ) := MvPolynomial.X 1
  have hsup : P.support = {Finsupp.single (1 : Fin 2) 1} := by
    rw [MvPolynomial.support_X]
  have hcoeff : IsSmallCoeffDiffPoly f P := by
    rw [isSmallCoeffDiffPoly_iff]
    refine ⟨MvPolynomial.X_ne_zero 1, fun d hd ↦ ?_⟩
    rw [hsup, Finset.mem_singleton] at hd
    subst hd
    have hc : P.coeff (Finsupp.single (1 : Fin 2) 1) = fun _ ↦ (1 : ℂ) := by
      ext z
      simp [P, MvPolynomial.coeff_X]
    rw [hc]
    refine ⟨Meromorphic.const 1,
      not_eventuallyEq_zero_of_analyticAt_ne_zero (analyticAt_const (x := (0 : ℂ))) one_ne_zero,
      ?_⟩
    simp only [characteristic_const, norm_one, Real.posLog_one]
    exact IsSmallErrorMeas.zero f
  have hcd : ContainsDeriv P := by
    rw [containsDeriv_iff]
    refine ⟨Finsupp.single (1 : Fin 2) 1, ?_, 1, by simp, by simp⟩
    rw [hsup]
    exact Finset.mem_singleton_self _
  have heval_eq : evalDiffPoly P f = fun z ↦ Complex.sin (2 * z) := by
    ext z
    rw [show evalDiffPoly P f z = iteratedDeriv 1 f z by simp [P], iteratedDeriv_one]
    have hd : HasDerivAt f (2 * Complex.sin z * Complex.cos z) z := by
      convert (Complex.hasDerivAt_sin z).fun_pow 2 using 1
      norm_num
    rw [hd.deriv, Complex.sin_two_mul]
  have hnonconst_eval : NonConstantMeromorphic (evalDiffPoly P f) := by
    rw [heval_eq]
    have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.sin (2 * z)) :=
      Complex.differentiable_sin.comp (differentiable_const 2 |>.mul differentiable_id)
    have hm : Meromorphic (fun z : ℂ ↦ Complex.sin (2 * z)) :=
      meromorphic_of_analyticOnNhd (hd.differentiableOn.analyticOnNhd isOpen_univ)
    refine nonConstantMeromorphic_of_values hm (hd.analyticAt 0) (hd.analyticAt (Real.pi / 4 : ℂ))
      ?_
    have harg : (2 : ℂ) * (Real.pi / 4 : ℂ) = (Real.pi / 2 : ℂ) := by ring
    rw [mul_zero, harg, Complex.sin_zero, Complex.sin_pi_div_two]
    exact zero_ne_one
  have hdeg : 0 < lowerDeg P := by
    have hne : P.support.Nonempty := by rw [hsup]; exact Finset.singleton_nonempty _
    rw [lowerDeg_def, dite_eq_left hne]
    simp only [hsup, Finset.inf'_singleton, monomialDeg_single, Nat.zero_lt_one]
  obtain ⟨S, hS_meas, hS_ev⟩ := hlem 1 f P P le_rfl nonConstantMeromorphic_csin_sq
    hcoeff hcoeff hcd hcd hnonconst_eval hnonconst_eval hdeg
  have hu : upperDeg P = 1 := by rw [upperDeg_def, hsup]; simp
  have hl : lowerDeg P = 1 := by
    have hne : P.support.Nonempty := by rw [hsup]; exact Finset.singleton_nonempty _
    rw [lowerDeg_def, dite_eq_left hne]
    simp only [hsup, Finset.inf'_singleton, monomialDeg_single]
  have hw : diffWeight P = 2 := by rw [diffWeight_def, hsup]; simp
  have hmu : muWeight P = 1 := by rw [muWeight_def, hsup]; simp
  have han_f : AnalyticOnNhd ℂ f univ :=
    (Complex.differentiable_sin.pow 2).differentiableOn.analyticOnNhd isOpen_univ
  have hdiv_f : divisor f univ = 2 • divisor Complex.sin univ := by
    have hf_pow : f = Complex.sin ^ 2 := rfl
    rw [hf_pow,
      MeromorphicOn.divisor_pow (meromorphic_of_analyticOnNhd analyticOnNhd_csin).meromorphicOn]
  have hmult_f : ∀ z : ℂ, valMult f 0 z = if Complex.sin z = 0 then 2 else 0 := fun z ↦ by
    rw [valMult_zero, zeroMultiplicity_def, hdiv_f, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.smul_apply, nsmul_eq_mul, analyticOnNhd_csin.divisor_apply (mem_univ z),
      analyticOrderAt_csin]
    by_cases hz : Complex.sin z = 0 <;> simp [hz]
  have htop_f : ∀ r : ℝ, truncatedLogCounting f ⊤ r = 0 := fun r ↦ by
    rw [truncatedLogCounting_top, divisor_negPart_eq_zero_of_analyticOnNhd han_f,
      Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
      map_zero, Pi.zero_apply]
  have hle1 : ∀ r : ℝ, countingLe f 0 1 r = 0 := fun r ↦ by
    rw [countingLe_def,
      filterDivisor_eq_zero_of_pointwise (fun z hz ↦ by
        have hm := hmult_f z
        have hz0 : valMult f 0 z = 0 := by split_ifs at hm <;> omega
        rw [← int_cast_valMult, hz0]
        rfl),
      map_zero, Pi.zero_apply]
  have hred2 : ∀ r : ℝ, reducedCountingGe f 0 2 r =
      ValueDistribution.logCounting Complex.sin 0 r := fun r ↦ by
    rw [reducedCountingGe_def, ValueDistribution.logCounting_zero]
    refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
    ext z
    rw [Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply]
    simp only [valDivisor_zero]
    rw [hmult_f z, hdiv_f, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
      Function.locallyFinsuppWithin.posPart_apply, posPart_def,
      Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
      analyticOnNhd_csin.divisor_apply (mem_univ z), analyticOrderAt_csin]
    by_cases hz : Complex.sin z = 0 <;> simp [hz]
  have hlhs : ∀ r : ℝ, ValueDistribution.logCounting (evalDiffPoly P f) 0 r =
      ValueDistribution.logCounting Complex.sin 0 r +
        ValueDistribution.logCounting Complex.cos 0 r := fun r ↦ by
    have hev2 : evalDiffPoly P f = (fun _ : ℂ ↦ (2 : ℂ)) * Complex.sin * Complex.cos := by
      rw [heval_eq]
      ext z
      rw [Complex.sin_two_mul, Pi.mul_apply, Pi.mul_apply]
    have hdiv_2 : divisor (fun _ : ℂ ↦ (2 : ℂ)) univ = 0 := by simp [divisor_const]
    have hm2 : MeromorphicOn (fun _ : ℂ ↦ (2 : ℂ)) univ :=
      (meromorphic_of_analyticOnNhd analyticOnNhd_const).meromorphicOn
    have hms : MeromorphicOn Complex.sin univ :=
      (meromorphic_of_analyticOnNhd analyticOnNhd_csin).meromorphicOn
    have hmc : MeromorphicOn Complex.cos univ :=
      (meromorphic_of_analyticOnNhd analyticOnNhd_ccos).meromorphicOn
    have hord2 : ∀ z ∈ (univ : Set ℂ), meromorphicOrderAt (fun _ : ℂ ↦ (2 : ℂ)) z ≠ ⊤ :=
      fun z _ ↦ by
        have han2 : AnalyticAt ℂ (fun _ : ℂ ↦ (2 : ℂ)) z := analyticAt_const
        rw [han2.meromorphicOrderAt_eq, han2.analyticOrderAt_eq_zero.mpr two_ne_zero]
        simp
    have hord_s : ∀ z ∈ (univ : Set ℂ), meromorphicOrderAt Complex.sin z ≠ ⊤ :=
      fun z _ ↦ nonConstantMeromorphic_csin.meromorphicOrderAt_ne_top z
    have hord_c : ∀ z ∈ (univ : Set ℂ), meromorphicOrderAt Complex.cos z ≠ ⊤ :=
      fun z _ ↦ nonConstantMeromorphic_ccos.meromorphicOrderAt_ne_top z
    have hord_2s : ∀ z ∈ (univ : Set ℂ),
        meromorphicOrderAt ((fun _ : ℂ ↦ (2 : ℂ)) * Complex.sin) z ≠ ⊤ :=
      fun z hz ↦ by
        rw [meromorphicOrderAt_mul (hm2 z hz) (hms z hz)]
        exact WithTop.add_ne_top.mpr ⟨hord2 z hz, hord_s z hz⟩
    have hdiv_eval : divisor (evalDiffPoly P f) univ =
        divisor Complex.sin univ + divisor Complex.cos univ := by
      rw [hev2, MeromorphicOn.divisor_mul (hm2.mul hms) hmc hord_2s hord_c,
        MeromorphicOn.divisor_mul hm2 hms hord2 hord_s, hdiv_2, zero_add]
    have hpos_eval : (divisor (evalDiffPoly P f) univ)⁺ =
        (divisor Complex.sin univ)⁺ + (divisor Complex.cos univ)⁺ := by
      have hs0 : 0 ≤ divisor Complex.sin univ := fun z ↦ by
        change (0 : ℤ) ≤ divisor Complex.sin univ z
        rw [analyticOnNhd_csin.divisor_apply (mem_univ z)]
        cases analyticOrderAt Complex.sin z <;> simp
      have hc0 : 0 ≤ divisor Complex.cos univ := fun z ↦ by
        change (0 : ℤ) ≤ divisor Complex.cos univ z
        rw [analyticOnNhd_ccos.divisor_apply (mem_univ z)]
        cases analyticOrderAt Complex.cos z <;> simp
      rw [hdiv_eval, posPart_eq_self.mpr (add_nonneg hs0 hc0), posPart_eq_self.mpr hs0,
        posPart_eq_self.mpr hc0]
    rw [ValueDistribution.logCounting_zero, hpos_eval, map_add, Pi.add_apply,
      ← ValueDistribution.logCounting_zero, ← ValueDistribution.logCounting_zero]
  have hcos_le_S : ∀ᶠ r : ℝ in atTop, ValueDistribution.logCounting Complex.cos 0 r ≤ S r := by
    filter_upwards [hS_ev] with r hr
    rw [hlhs r, hu, hl, hw, hmu, htop_f r, hle1 r, hred2 r] at hr
    linarith
  rw [isSmallErrorMeas_def] at hS_meas
  obtain ⟨E, _, hE_fin, hE_bd⟩ := hS_meas
  have hfreq : ∃ᶠ r : ℝ in atTop, r ∉ E :=
    (hasZeroUpperDensity_of_measure_ne_top hE_fin.ne).frequently_notMem
  have hε : 0 < 1 / (16 * Real.pi) := by positivity
  have hbound : ∀ᶠ r : ℝ in atTop,
      6 * Real.pi + 1 ≤ r ∧ 1 ≤ r ∧
        (r ∉ E → |S r| ≤ 1 / (16 * Real.pi) * characteristic f ⊤ r) ∧
        ValueDistribution.logCounting Complex.cos 0 r ≤ S r :=
    (eventually_ge_atTop (6 * Real.pi + 1)).and ((eventually_ge_atTop 1).and
      ((hE_bd (1 / (16 * Real.pi)) hε).and hcos_le_S))
  obtain ⟨r, hrE, hr6pi, hr1, hrS, hcos_le⟩ := (hfreq.and_eventually hbound).exists
  have hTf_le : characteristic f ⊤ r ≤ 4 * r := by
    have hpow : characteristic f ⊤ r = 2 * characteristic Complex.sin ⊤ r := by
      have hf_pow : f = Complex.sin ^ 2 := rfl
      rw [hf_pow, characteristic_pow_top (meromorphic_of_analyticOnNhd analyticOnNhd_csin)]
      simp
    have hsin_le := characteristic_csin_top_le (zero_le_one.trans hr1)
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlow := logCounting_ccos_zero_ge (by linarith [Real.pi_pos] : 4 * Real.pi ≤ r)
  have hS_up : S r ≤ r / (4 * Real.pi) := by
    have h1 := (abs_le.mp (hrS hrE)).2
    have h2 : 1 / (16 * Real.pi) * characteristic f ⊤ r ≤ 1 / (16 * Real.pi) * (4 * r) :=
      mul_le_mul_of_nonneg_left hTf_le hε.le
    linarith [h1, h2, show 1 / (16 * Real.pi) * (4 * r) = r / (4 * Real.pi) by ring]
  have hdiv : r / Real.pi = 4 * (r / (4 * Real.pi)) := by ring
  have hcontra : r / (4 * Real.pi) ≤ 3 / 2 := by linarith [hlow, hcos_le, hS_up, hdiv]
  have hbig : 3 / 2 < r / (4 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4 * Real.pi)]
    linarith
  linarith

end Papers.arxiv_1608_02543
