module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Bela Kish, Claes Goran Granqvist,
   "Comments On "A New Transient Attack On The Kish Key Distribution System"", arXiv:1606.02697,
   https://arxiv.org/abs/1606.02697, DOI: https://doi.org/10.1515/mms-2016-0039. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1606_02697.KLJN

import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Immunity of the RRRT-KLJN Scheme Against Transient Voltage Attacks

This module formalizes Section 2 and Figure 2 of Laszlo B. Kish and Claes G. Granqvist,
*Comments On "A New Transient Attack On The Kish Key Distribution System"* (`arXiv:1606.02697`,
`paper.md`, lines 31–41).

## Main definitions

- `Papers.arxiv_1606_02697.rrrtTemperature`: temperature `T = V / (4 k R Δf)` realizing an
  independent mean-square generator voltage `V` for resistance `R`.
- `Papers.arxiv_1606_02697.rrrtKeyBit`: relative-resistance key bit `decide (R_B ω < R_A ω)`
  (Figure 2, `paper.md:38`).
- `Papers.arxiv_1606_02697.rrrtCurrentPSD` and `rrrtVoltagePSD`: stationary wire current and
  voltage noise spectra under unequal independent temperatures `(T_A, T_B)`.

## Main results

- `rrrt_temperature_realization`: any positive resistance and independent mean-square voltage
  pair `(R, V)` is realized by a positive temperature `T` satisfying Johnson–Nyquist scaling.
- `rrrt_balanced_of_exchangeable` and `rrrt_guessing_prob_eq_half`: when `(R_A, R_B)` and the
  transient generator mean-square voltages `(V_A, V_B)` are independent and the key bit is
  balanced, every measurable decision rule `d : ℝ × ℝ → Bool` on `(V_A, V_B)` achieves guessing
  probability exactly `1 / 2` (`paper.md:41`).
- `rrrt_nonvacuity`: explicit continuum product-measure witness satisfying all hypotheses of
  `rrrt_balanced_of_exchangeable` and `rrrt_guessing_prob_eq_half`.
- `rrrt_pmf_posterior_eq_prior` and `rrrt_pmf_statisticallyClose_zero`: discrete-channel bridge
  to `Cslib.Probability.PMF.posteriorDist` and `Cslib.Probability.PMF.StatisticallyClose`.
- `rrrt_realize_spectra` and `rrrt_loopResistance_undetermined`: without public knowledge of
  temperatures `(T_A, T_B)`, stationary `(S_u, S_i)` does not determine `R_A + R_B` nor the
  relative-resistance key bit (Figure 2, `paper.md:38`).
-/

public section

namespace Papers.arxiv_1606_02697

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Section 2.1: Measure-Theoretic Independence and Zero Information Leak (`paper.md:41`) -/

/-- Temperature `T = V / (4 k R Δf)` required for a resistor `R` to exhibit mean-square Johnson
voltage `V` over bandwidth `Δf` (Figure 2, `paper.md:38`). -/
noncomputable def rrrtTemperature (k Δf R V : ℝ) : ℝ := V / (4 * k * R * Δf)

/-- For any positive `k, Δf, R, V`, `rrrtTemperature k Δf R V` is strictly positive and realizes
the exact Johnson–Nyquist mean-square voltage `4 k T R Δf = V`. -/
theorem rrrt_temperature_realization {k Δf R V : ℝ}
    (hk : 0 < k) (hΔf : 0 < Δf) (hR : 0 < R) (hV : 0 < V) :
    0 < rrrtTemperature k Δf R V ∧
      johnsonNoisePSD k (rrrtTemperature k Δf R V) R * Δf = V := by
  rw [rrrtTemperature, johnsonNoisePSD_eq_four_mul]
  have hden : 0 < 4 * k * R * Δf := by positivity
  refine ⟨div_pos hV hden, ?_⟩
  field_simp [hden.ne']

/-- Relative-resistance key bit in RRRT-KLJN: Alice's bit is `true` (`H`) iff `R_B < R_A`
(Figure 2, `paper.md:38`). -/
noncomputable def rrrtKeyBit {Ω : Type*} (R_A R_B : Ω → ℝ) (ω : Ω) : Bool := by
  classical
  exact decide (R_B ω < R_A ω)

/-- If `(R_A, R_B)` has an exchangeable distribution (`(R_A, R_B) =_d (R_B, R_A)`) and ties have
probability zero (`P {ω | R_A ω = R_B ω} = 0`), then the RRRT key bit is balanced:
`P {ω | R_B ω < R_A ω} = 1 / 2`. -/
theorem rrrt_balanced_of_exchangeable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R_A R_B : Ω → ℝ}
    (hRA : Measurable R_A) (hRB : Measurable R_B)
    (hexch : P.map (fun ω ↦ (R_A ω, R_B ω)) = P.map (fun ω ↦ (R_B ω, R_A ω)))
    (hnotie : P {ω | R_A ω = R_B ω} = 0) :
    P {ω | R_B ω < R_A ω} = 1 / 2 := by
  set Slt : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hSlt : MeasurableSet Slt := measurableSet_lt measurable_snd measurable_fst
  have hlt_eq : P {ω | R_B ω < R_A ω} = P {ω | R_A ω < R_B ω} := by
    have h1 : P.map (fun ω ↦ (R_A ω, R_B ω)) Slt = P {ω | R_B ω < R_A ω} :=
      Measure.map_apply (hRA.prodMk hRB) hSlt
    have h2 : P.map (fun ω ↦ (R_B ω, R_A ω)) Slt = P {ω | R_A ω < R_B ω} :=
      Measure.map_apply (hRB.prodMk hRA) hSlt
    rw [← h1, hexch, h2]
  have hA : MeasurableSet {ω | R_B ω < R_A ω} := measurableSet_lt hRB hRA
  have hB : MeasurableSet {ω | R_A ω < R_B ω} := measurableSet_lt hRA hRB
  have hE : MeasurableSet {ω | R_A ω = R_B ω} := measurableSet_eq_fun hRA hRB
  have hdisjAB : Disjoint {ω | R_B ω < R_A ω} {ω | R_A ω < R_B ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact lt_asymm h1 h2
  have hdisjE : Disjoint ({ω | R_B ω < R_A ω} ∪ {ω | R_A ω < R_B ω}) {ω | R_A ω = R_B ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with h1 | h1
    · exact ne_of_gt h1 h2
    · exact ne_of_lt h1 h2
  have huniv :
      ({ω | R_B ω < R_A ω} ∪ {ω | R_A ω < R_B ω}) ∪ {ω | R_A ω = R_B ω} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (R_A ω) (R_B ω) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hsum : P {ω | R_B ω < R_A ω} + P {ω | R_A ω < R_B ω} + P {ω | R_A ω = R_B ω} = 1 := by
    rw [← measure_union hdisjAB hB, ← measure_union hdisjE hE, huniv, measure_univ]
  rw [← hlt_eq, hnotie, add_zero] at hsum
  have htwo : (2 : ℝ≥0∞) * P {ω | R_B ω < R_A ω} = 1 := by
    rw [two_mul]
    exact hsum
  calc
    P {ω | R_B ω < R_A ω} = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * P {ω | R_B ω < R_A ω}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [htwo]
    _ = 1 / 2 := by simp [one_div]

/-- Immunity of RRRT-KLJN against GAA's transient voltage attack (`paper.md:41`): when the
generator mean-square voltages `(V_A, V_B)` are independent of the resistances `(R_A, R_B)` and
the relative-resistance key bit is balanced (`P {R_B < R_A} = 1 / 2`), EVERY measurable decision
rule `d : ℝ × ℝ → Bool` based on `(V_A, V_B)` guesses the key bit with probability exactly `1 / 2`
(zero information leak). -/
theorem rrrt_guessing_prob_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R_A R_B V_A V_B : Ω → ℝ}
    (hRA : Measurable R_A) (hRB : Measurable R_B)
    (hVA : Measurable V_A) (hVB : Measurable V_B)
    (hind : IndepFun (fun ω ↦ (R_A ω, R_B ω)) (fun ω ↦ (V_A ω, V_B ω)) P)
    (hbal : P {ω | R_B ω < R_A ω} = 1 / 2)
    {d : ℝ × ℝ → Bool} (hd : Measurable d) :
    P {ω | d (V_A ω, V_B ω) = rrrtKeyBit R_A R_B ω} = 1 / 2 := by
  classical
  set S_R : Set (ℝ × ℝ) := {p | p.2 < p.1}
  set S_d : Set (ℝ × ℝ) := d ⁻¹' {true}
  have hS_R : MeasurableSet S_R := measurableSet_lt measurable_snd measurable_fst
  have hS_d : MeasurableSet S_d := hd (measurableSet_singleton true)
  set A : Set Ω := (fun ω ↦ (R_A ω, R_B ω)) ⁻¹' S_R
  set D : Set Ω := (fun ω ↦ (V_A ω, V_B ω)) ⁻¹' S_d
  have hA_meas : MeasurableSet A := (hRA.prodMk hRB) hS_R
  have hD_meas : MeasurableSet D := (hVA.prodMk hVB) hS_d
  have hset :
      {ω | d (V_A ω, V_B ω) = rrrtKeyBit R_A R_B ω} = (A ∩ D) ∪ (Aᶜ ∩ Dᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_preimage, Set.mem_singleton_iff, A, D, S_R, S_d, rrrtKeyBit]
    cases hdω : d (V_A ω, V_B ω) <;> simp
  have hdisj : Disjoint (A ∩ D) (Aᶜ ∩ Dᶜ) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact h2.1 h1.1
  have hAD : P (A ∩ D) = P A * P D :=
    hind.measure_inter_preimage_eq_mul S_R S_d hS_R hS_d
  have hAcDc : P (Aᶜ ∩ Dᶜ) = P Aᶜ * P Dᶜ :=
    hind.measure_inter_preimage_eq_mul S_Rᶜ S_dᶜ hS_R.compl hS_d.compl
  have hPA : P A = 1 / 2 := hbal
  have hPAc : P Aᶜ = 1 / 2 := by
    rw [prob_compl_eq_one_sub hA_meas, hPA]
    have : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := by
      rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
    exact ENNReal.sub_eq_of_eq_add (by simp) this
  have hPDsum : P D + P Dᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hD_meas.compl, Set.union_compl_self, measure_univ]
  rw [hset, measure_union hdisj (hA_meas.compl.inter hD_meas.compl), hAD, hAcDc, hPA, hPAc,
    ← mul_add, hPDsum, mul_one]

/-- Non-vacuity witness: an explicit continuum probability space on `(ℝ × ℝ) × (ℝ × ℝ)`
(uniform on `(1, 2]⁴`) satisfying all hypotheses of `rrrt_balanced_of_exchangeable` and
`rrrt_guessing_prob_eq_half` with strictly positive resistances and voltages. -/
theorem rrrt_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (R_A R_B V_A V_B : Ω → ℝ),
      Measurable R_A ∧ Measurable R_B ∧ Measurable V_A ∧ Measurable V_B ∧
      (∀ᵐ ω ∂P, 0 < R_A ω ∧ 0 < R_B ω ∧ 0 < V_A ω ∧ 0 < V_B ω) ∧
      IndepFun (fun ω ↦ (R_A ω, R_B ω)) (fun ω ↦ (V_A ω, V_B ω)) P ∧
      P.map (fun ω ↦ (R_A ω, R_B ω)) = P.map (fun ω ↦ (R_B ω, R_A ω)) ∧
      P {ω | R_A ω = R_B ω} = 0 ∧
      P {ω | R_B ω < R_A ω} = 1 / 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) 2)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    constructor
    simp only [μ₀, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  let μR : Measure (ℝ × ℝ) := μ₀.prod μ₀
  let P : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := μR.prod μR
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let R_A : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.1.1
  let R_B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.1.2
  let V_A : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.1
  let V_B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.2
  have hRA : Measurable R_A := measurable_fst.comp measurable_fst
  have hRB : Measurable R_B := measurable_snd.comp measurable_fst
  have hVA : Measurable V_A := measurable_fst.comp measurable_snd
  have hVB : Measurable V_B := measurable_snd.comp measurable_snd
  have hmap_fst : P.map (fun ω ↦ (R_A ω, R_B ω)) = μR := by
    simp [P, R_A, R_B]
  have hmap_snd : P.map (fun ω ↦ (V_A ω, V_B ω)) = μR := by
    simp [P, V_A, V_B]
  have hind : IndepFun (fun ω ↦ (R_A ω, R_B ω)) (fun ω ↦ (V_A ω, V_B ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hRA.prodMk hRB).aemeasurable
      (hVA.prodMk hVB).aemeasurable]
    have hid : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((R_A ω, R_B ω), (V_A ω, V_B ω))) = id := rfl
    rw [hid, Measure.map_id, hmap_fst, hmap_snd]
  have hexch : P.map (fun ω ↦ (R_A ω, R_B ω)) = P.map (fun ω ↦ (R_B ω, R_A ω)) := by
    have hswap : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (R_B ω, R_A ω)) =
        Prod.swap ∘ (fun ω ↦ (R_A ω, R_B ω)) := rfl
    rw [hswap, ← Measure.map_map measurable_swap (hRA.prodMk hRB), hmap_fst,
      Measure.prod_swap]
  have hnotie : P {ω | R_A ω = R_B ω} = 0 := by
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h1 : P {ω | R_A ω = R_B ω} = μR {p : ℝ × ℝ | p.1 = p.2} := by
      rw [← hmap_fst, Measure.map_apply (hRA.prodMk hRB) hdiag]
      rfl
    rw [h1, Measure.prod_apply hdiag]
    have hzero : ∀ x : ℝ, μ₀ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro x
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y
        simp [eq_comm]
      rw [hset]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp))
    simp only [hzero, lintegral_zero]
  have hbal : P {ω | R_B ω < R_A ω} = 1 / 2 :=
    rrrt_balanced_of_exchangeable hRA hRB hexch hnotie
  have hpos_μ₀ : ∀ᵐ x ∂μ₀, (0 : ℝ) < x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx ↦ by linarith [hx.1]
  have hpos_μR : ∀ᵐ p ∂μR, (0 : ℝ) < p.1 ∧ (0 : ℝ) < p.2 :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hpos_μ₀).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hpos_μ₀)
  have hpos_P : ∀ᵐ ω ∂P, 0 < R_A ω ∧ 0 < R_B ω ∧ 0 < V_A ω ∧ 0 < V_B ω := by
    have h1 : ∀ᵐ ω ∂P, (0 : ℝ) < ω.1.1 ∧ (0 : ℝ) < ω.1.2 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μR) (ν := μR)) hpos_μR
    have h2 : ∀ᵐ ω ∂P, (0 : ℝ) < ω.2.1 ∧ (0 : ℝ) < ω.2.2 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μR) (ν := μR)) hpos_μR
    filter_upwards [h1, h2] with ω hω1 hω2
    exact ⟨hω1.1, hω1.2, hω2.1, hω2.2⟩
  exact ⟨(ℝ × ℝ) × (ℝ × ℝ), inferInstance, P, hP_prob, R_A, R_B, V_A, V_B,
    hRA, hRB, hVA, hVB, hpos_P, hind, hexch, hnotie, hbal⟩

/-! ### Section 2.2: `Cslib` Perfect-Secrecy and Statistical-Distance Bridge (`paper.md:41,53`) -/

/-- Discrete-channel RRRT-KLJN posterior invariance via `Cslib.Probability.PMF`: if Eve's transient
voltage observation channel `obs : Bool → PMF V` is independent of the key bit (`obs false =
obs true`), then conditioning on any observed value leaves Alice and Bob's key prior unchanged. -/
theorem rrrt_pmf_posterior_eq_prior {V : Type*} (keyPrior : PMF Bool) (obs : Bool → PMF V)
    (hind : ∀ b₀ b₁ : Bool, obs b₀ = obs b₁)
    (v : V) (hv : v ∈ (keyPrior.bind obs).support) :
    Cslib.Probability.PMF.posteriorDist keyPrior obs v hv = keyPrior :=
  Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist keyPrior obs hind v hv

/-- On any finite observation space `V`, an RRRT-KLJN transient channel independent of the key bit
has zero statistical distance (`StatisticallyClose ... 0`) between the `L` and `H` observation
distributions (`Cslib.Probability.StatisticalDistance`). -/
theorem rrrt_pmf_statisticallyClose_zero {V : Type*} [Fintype V] (obs : Bool → PMF V)
    (hind : obs false = obs true) :
    Cslib.Probability.PMF.StatisticallyClose (obs false) (obs true) 0 := by
  rw [Cslib.Probability.PMF.statisticallyClose_zero_iff]
  exact hind

/-- Any information-theoretic encryption scheme whose ciphertext/wire distribution does not depend
on the bit satisfies Shannon perfect secrecy (`Cslib.Crypto.Protocols.PerfectSecrecy`). -/
theorem rrrt_encScheme_perfectlySecret {K C : Type}
    (scheme : Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme Bool K C)
    (hind : scheme.CiphertextIndist) :
    scheme.PerfectlySecret :=
  (Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_iff_ciphertextIndist
    scheme).mpr hind

/-! ### Section 2.3: Indeterminacy of `R_A + R_B` from Stationary `(S_u, S_i)` (`paper.md:38`) -/

/-- Stationary wire current noise PSD in RRRT-KLJN when Alice and Bob have independent resistances
`rA, rB` and temperatures `tA, tB` (Figure 2, `paper.md:38`). -/
noncomputable def rrrtCurrentPSD (k rA rB tA tB : ℝ) : ℝ :=
  (johnsonNoisePSD k tA rA + johnsonNoisePSD k tB rB) / (rA + rB) ^ 2

/-- Stationary wire voltage noise PSD in RRRT-KLJN when Alice and Bob have independent resistances
`rA, rB` and temperatures `tA, tB` (Figure 2, `paper.md:38`). -/
noncomputable def rrrtVoltagePSD (k rA rB tA tB : ℝ) : ℝ :=
  (rB ^ 2 * johnsonNoisePSD k tA rA + rA ^ 2 * johnsonNoisePSD k tB rB) / (rA + rB) ^ 2

/-- Given any observed spectra `(Su, Si)` with `Si > 0` and any positive resistances `(rA, rB)`
straddling `√(Su / Si)` (`min (rA^2) (rB^2) < Su / Si < max (rA^2) (rB^2)`), there exist strictly
positive temperatures `(tA, tB)` realizing the exact same `(Su, Si)` (Figure 2, `paper.md:38`). -/
theorem rrrt_realize_spectra {k Su Si rA rB : ℝ}
    (hk : 0 < k) (hSi : 0 < Si) (hrA : 0 < rA) (hrB : 0 < rB)
    (hlo : min (rA ^ 2) (rB ^ 2) < Su / Si) (hhi : Su / Si < max (rA ^ 2) (rB ^ 2)) :
    ∃ tA tB : ℝ, 0 < tA ∧ 0 < tB ∧
      rrrtCurrentPSD k rA rB tA tB = Si ∧ rrrtVoltagePSD k rA rB tA tB = Su := by
  have hneq_sq : rB ^ 2 ≠ rA ^ 2 := by
    intro heq
    rw [heq, min_self] at hlo
    rw [heq, max_self] at hhi
    linarith
  have hdiff_ne : rB ^ 2 - rA ^ 2 ≠ 0 := sub_ne_zero.mpr hneq_sq
  set x : ℝ := (rA + rB) ^ 2 * (Su - rA ^ 2 * Si) / (rB ^ 2 - rA ^ 2)
  set y : ℝ := (rA + rB) ^ 2 * (rB ^ 2 * Si - Su) / (rB ^ 2 - rA ^ 2)
  have hx_pos : 0 < x := by
    dsimp only [x]
    rcases lt_or_gt_of_ne hneq_sq with hlt | hgt
    · rw [min_eq_right hlt.le] at hlo
      rw [max_eq_left hlt.le] at hhi
      have hnum : (rA + rB) ^ 2 * (Su - rA ^ 2 * Si) < 0 := by
        have h1 : Su < rA ^ 2 * Si := (div_lt_iff₀ hSi).mp hhi
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
      exact div_pos_of_neg_of_neg hnum (by linarith)
    · rw [min_eq_left hgt.le] at hlo
      rw [max_eq_right hgt.le] at hhi
      have hnum : 0 < (rA + rB) ^ 2 * (Su - rA ^ 2 * Si) := by
        have h1 : rA ^ 2 * Si < Su := (lt_div_iff₀ hSi).mp hlo
        exact mul_pos (by positivity) (by linarith)
      exact div_pos hnum (by linarith)
  have hy_pos : 0 < y := by
    dsimp only [y]
    rcases lt_or_gt_of_ne hneq_sq with hlt | hgt
    · rw [min_eq_right hlt.le] at hlo
      rw [max_eq_left hlt.le] at hhi
      have hnum : (rA + rB) ^ 2 * (rB ^ 2 * Si - Su) < 0 := by
        have h1 : rB ^ 2 * Si < Su := (lt_div_iff₀ hSi).mp hlo
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
      exact div_pos_of_neg_of_neg hnum (by linarith)
    · rw [min_eq_left hgt.le] at hlo
      rw [max_eq_right hgt.le] at hhi
      have hnum : 0 < (rA + rB) ^ 2 * (rB ^ 2 * Si - Su) := by
        have h1 : Su < rB ^ 2 * Si := (div_lt_iff₀ hSi).mp hhi
        exact mul_pos (by positivity) (by linarith)
      exact div_pos hnum (by linarith)
  refine ⟨x / (4 * k * rA), y / (4 * k * rB),
    div_pos hx_pos (by positivity), div_pos hy_pos (by positivity), ?_, ?_⟩
  · rw [rrrtCurrentPSD, johnsonNoisePSD_eq_four_mul, johnsonNoisePSD_eq_four_mul]
    have h4kA : 4 * k * rA ≠ 0 := by positivity
    have h4kB : 4 * k * rB ≠ 0 := by positivity
    have hsum : rA + rB ≠ 0 := by positivity
    have hJ1 : 4 * k * (x / (4 * k * rA)) * rA = x := by field_simp [h4kA]
    have hJ2 : 4 * k * (y / (4 * k * rB)) * rB = y := by field_simp [h4kB]
    rw [hJ1, hJ2]
    dsimp only [x, y]
    field_simp [hsum, hdiff_ne]
    ring
  · rw [rrrtVoltagePSD, johnsonNoisePSD_eq_four_mul, johnsonNoisePSD_eq_four_mul]
    have h4kA : 4 * k * rA ≠ 0 := by positivity
    have h4kB : 4 * k * rB ≠ 0 := by positivity
    have hsum : rA + rB ≠ 0 := by positivity
    have hJ1 : 4 * k * (x / (4 * k * rA)) * rA = x := by field_simp [h4kA]
    have hJ2 : 4 * k * (y / (4 * k * rB)) * rB = y := by field_simp [h4kB]
    rw [hJ1, hJ2]
    dsimp only [x, y]
    field_simp [hsum, hdiff_ne]
    ring

/-- Indeterminacy of the loop resistance `R_A + R_B` and key bit in RRRT-KLJN (Figure 2,
`paper.md:38`): for any positive spectra `(Su, Si)` and ANY target loop resistance
`R_sum > √(Su / Si)`, there exist both an `LH` configuration (`rA < rB`) and an `HL`
configuration (`rB < rA`) with `rA + rB = R_sum` producing the exact same `(Su, Si)`. -/
theorem rrrt_loopResistance_undetermined {k Su Si R_sum : ℝ}
    (hk : 0 < k) (hSu : 0 < Su) (hSi : 0 < Si) (hR : √(Su / Si) < R_sum) :
    (∃ rA rB tA tB : ℝ, 0 < rA ∧ 0 < rB ∧ 0 < tA ∧ 0 < tB ∧
        rA < rB ∧ rA + rB = R_sum ∧
        rrrtCurrentPSD k rA rB tA tB = Si ∧ rrrtVoltagePSD k rA rB tA tB = Su) ∧
    (∃ rA rB tA tB : ℝ, 0 < rA ∧ 0 < rB ∧ 0 < tA ∧ 0 < tB ∧
        rB < rA ∧ rA + rB = R_sum ∧
        rrrtCurrentPSD k rA rB tA tB = Si ∧ rrrtVoltagePSD k rA rB tA tB = Su) := by
  set s : ℝ := √(Su / Si)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hSu hSi)
  have hs_sq : s ^ 2 = Su / Si := Real.sq_sqrt (div_nonneg hSu.le hSi.le)
  set r₁ : ℝ := min (s / 2) ((R_sum - s) / 2)
  set r₂ : ℝ := R_sum - r₁
  have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by linarith)
  have hr₁_lt_s : r₁ < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₁_lt_diff : r₁ < R_sum - s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hs_lt_r₂ : s < r₂ := by dsimp only [r₂]; linarith
  have hr₂_pos : 0 < r₂ := lt_trans hs_pos hs_lt_r₂
  have hr₁_lt_r₂ : r₁ < r₂ := lt_trans hr₁_lt_s hs_lt_r₂
  have hsq₁ : r₁ ^ 2 < Su / Si := by
    rw [← hs_sq]
    exact sq_lt_sq' (by linarith) hr₁_lt_s
  have hsq₂ : Su / Si < r₂ ^ 2 := by
    rw [← hs_sq]
    exact sq_lt_sq' (by linarith) hs_lt_r₂
  have hlo₁ : min (r₁ ^ 2) (r₂ ^ 2) < Su / Si := lt_of_le_of_lt (min_le_left _ _) hsq₁
  have hhi₁ : Su / Si < max (r₁ ^ 2) (r₂ ^ 2) := lt_of_lt_of_le hsq₂ (le_max_right _ _)
  have hlo₂ : min (r₂ ^ 2) (r₁ ^ 2) < Su / Si := lt_of_le_of_lt (min_le_right _ _) hsq₁
  have hhi₂ : Su / Si < max (r₂ ^ 2) (r₁ ^ 2) := lt_of_lt_of_le hsq₂ (le_max_left _ _)
  obtain ⟨tA₁, tB₁, htA₁, htB₁, hSi₁, hSu₁⟩ :=
    rrrt_realize_spectra hk hSi hr₁_pos hr₂_pos hlo₁ hhi₁
  obtain ⟨tA₂, tB₂, htA₂, htB₂, hSi₂, hSu₂⟩ :=
    rrrt_realize_spectra hk hSi hr₂_pos hr₁_pos hlo₂ hhi₂
  refine ⟨⟨r₁, r₂, tA₁, tB₁, hr₁_pos, hr₂_pos, htA₁, htB₁, hr₁_lt_r₂, by dsimp [r₂]; ring,
      hSi₁, hSu₁⟩,
    ⟨r₂, r₁, tA₂, tB₂, hr₂_pos, hr₁_pos, htA₂, htB₂, hr₁_lt_r₂, by dsimp [r₂]; ring,
      hSi₂, hSu₂⟩⟩

end Papers.arxiv_1606_02697
