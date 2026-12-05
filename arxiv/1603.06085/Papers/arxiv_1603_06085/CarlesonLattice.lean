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

public import Papers.arxiv_1603_06085.DualityGeometry
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Carleson Measures, Lattice Measures, and Reverse Carleson (`arXiv:1603.06085v1`)

Formalizes the Section 2 Carleson, discrete lattice, double-integral oscillation, reverse
Carleson, and discrete norm-equivalence results from Zipeng Wang and Xianfeng Zhao,
*Toeplitz operators on weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), under standard
Lean axioms:
* Discrete lattice measure $\mu_\varepsilon$ (`latticeMeasure`, API, finiteness);
* Proposition 2.6 (`exists_carleson_const_of_pseudoDisk_le`,
  `isCarlesonMeasureFor_of_pseudoDisk_le`, Bochner corollaries,
  `latticeMeasure_pseudoDisk_le`, `latticeMeasure_isCarlesonMeasureFor`);
* Lemma 2.9 (`exists_double_integral_lattice_le`, `exists_double_lintegral_lattice_const`);
* Proposition 2.7 (`exists_eps_reverseCarleson_lattice`,
  `exists_eps_reverseCarleson_lattice_full`);
* Theorem 2.5 (`exists_eps_forall_pseudoLattice_norm_equiv`,
  `exists_pseudoLattice_norm_equiv`).
-/

public section

namespace Papers.arxiv_1603_06085

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 0. Internal Measurability and Measure Helpers -/

private lemma measurable_diskHarmonic {p : ℝ} {ω : ℂ → ℝ≥0∞}
    (f : Complex.DiskMeasureHarmonicBergmanSpace p ω) : Measurable (f : ℂ → ℂ) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have h1 : MeasurableSet (Metric.ball (0 : ℂ) 1 ∩ (f : ℂ → ℂ) ⁻¹' U) :=
    (f.continuousOn.isOpen_inter_preimage isOpen_ball hU).measurableSet
  have h2m : MeasurableSet ((Metric.ball (0 : ℂ) 1)ᶜ ∩ (f : ℂ → ℂ) ⁻¹' U) := by
    have h2 : (Metric.ball (0 : ℂ) 1)ᶜ ∩ (f : ℂ → ℂ) ⁻¹' U =
        if (0 : ℂ) ∈ U then (Metric.ball (0 : ℂ) 1)ᶜ else ∅ := by
      ext z; simp only [mem_inter_iff, mem_compl_iff, mem_preimage]; split_ifs with h0
      · exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, by rwa [f.eq_zero_of_notMem hz]⟩⟩
      · exact ⟨fun ⟨hz, hzU⟩ ↦ (h0 (by rwa [f.eq_zero_of_notMem hz] at hzU)).elim, False.elim⟩
    rw [h2]; split_ifs; exacts [isOpen_ball.measurableSet.compl, MeasurableSet.empty]
  have hun : (f : ℂ → ℂ) ⁻¹' U = (Metric.ball (0 : ℂ) 1 ∩ (f : ℂ → ℂ) ⁻¹' U) ∪
      ((Metric.ball (0 : ℂ) 1)ᶜ ∩ (f : ℂ → ℂ) ⁻¹' U) := by
    ext z; by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [hz]
  exact hun ▸ h1.union h2m

private lemma measurable_pseudoHyperbolicExpr :
    Measurable (fun p : ℂ × ℂ ↦ TauCeti.pseudoHyperbolicExpr p.1 p.2) := by
  have hfun : (fun p : ℂ × ℂ ↦ TauCeti.pseudoHyperbolicExpr p.1 p.2) =
      fun p : ℂ × ℂ ↦ ‖(p.1 - p.2) / (1 - starRingEnd ℂ p.2 * p.1)‖ :=
    funext fun p ↦ TauCeti.pseudoHyperbolicExpr_def p.1 p.2
  rw [hfun]
  exact measurable_norm.comp ((measurable_fst.sub measurable_snd).div
    (measurable_const.sub ((continuous_star.measurable.comp measurable_snd).mul measurable_fst)))

private lemma diskWeightMeasure_pseudoDisk_pos_real (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
  Measure.real_def _ _ ▸ ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz hr).ne'
    (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne

private lemma ofReal_real_diskWeightMeasure_pseudoDisk (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (z : ℂ) (r : ℝ) :
    ENNReal.ofReal ((Complex.diskWeightMeasure ω).real (pseudoDisk z r)) =
      Complex.diskWeightMeasure ω (pseudoDisk z r) := by
  rw [Measure.real_def, ENNReal.ofReal_toReal (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne]

private lemma diskWeightMeasure_pseudoDisk_inv_le_of_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z ξ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hξ : ξ ∈ Metric.ball (0 : ℂ) 1)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hle : (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) ≤
      C * (Complex.diskWeightMeasure ω).real (pseudoDisk z r)) :
    (Complex.diskWeightMeasure ω (pseudoDisk z r))⁻¹ ≤
      ENNReal.ofReal C * (Complex.diskWeightMeasure ω (pseudoDisk ξ r))⁻¹ := by
  have hz_pos := diskWeightMeasure_pseudoDisk_pos_real ω hz hr
  have hξ_pos := diskWeightMeasure_pseudoDisk_pos_real ω hξ hr
  have hof := ENNReal.ofReal_le_ofReal (show ((Complex.diskWeightMeasure ω).real
      (pseudoDisk z r))⁻¹ ≤ C * ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ r))⁻¹ by
    rw [inv_le_iff_one_le_mul₀ hz_pos, mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
      one_le_div hξ_pos]; exact hle)
  rwa [ENNReal.ofReal_inv_of_pos hz_pos, ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_inv_of_pos hξ_pos, ofReal_real_diskWeightMeasure_pseudoDisk,
    ofReal_real_diskWeightMeasure_pseudoDisk] at hof

private lemma ofReal_setIntegral_norm_sq {μ : Measure ℂ} {s : Set ℂ} {g : ℂ → ℂ}
    (hg : IntegrableOn (fun z ↦ ‖g z‖ ^ 2) s μ) :
    ENNReal.ofReal (∫ z in s, ‖g z‖ ^ 2 ∂μ) = ∫⁻ z in s, ‖g z‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma lintegral_enorm_sq_diskWeightMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral f, ← setLIntegral_univ,
    ← ofReal_setIntegral_norm_sq f.integrable_norm_sq.integrableOn, setIntegral_univ]

/-! ### 1. Discrete Lattice Measure `μ_ε` -/

/-- The discrete lattice measure
$\mu_\varepsilon = \sum_{n=0}^\infty |D(a_n, \varepsilon / 4)|_\omega \,\delta_{a_n}$
associated to a sequence `a : ℕ → ℂ` (`main.tex:328–331`). -/
noncomputable def latticeMeasure (ω : ℂ → ℝ≥0∞) (ε : ℝ) (a : ℕ → ℂ) : Measure ℂ :=
  Measure.sum fun n ↦
    Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) • Measure.dirac (a n)

/-- Definitional expansion of `latticeMeasure`. -/
theorem latticeMeasure_def (ω : ℂ → ℝ≥0∞) (ε : ℝ) (a : ℕ → ℂ) :
    latticeMeasure ω ε a =
      Measure.sum fun n ↦
        Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) • Measure.dirac (a n) := by
  unfold latticeMeasure; rfl

/-- Evaluation of `latticeMeasure ω ε a` on any set `s : Set ℂ`. -/
@[simp] theorem latticeMeasure_apply (ω : ℂ → ℝ≥0∞) (ε : ℝ) (a : ℕ → ℂ) (s : Set ℂ) :
    latticeMeasure ω ε a s =
      ∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) * s.indicator 1 (a n) := by
  rw [latticeMeasure_def, Measure.sum_apply_of_countable]
  exact tsum_congr fun n ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply]

/-- Lebesgue integral against `latticeMeasure ω ε a`. -/
theorem lintegral_latticeMeasure (ω : ℂ → ℝ≥0∞) (ε : ℝ) (a : ℕ → ℂ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂latticeMeasure ω ε a =
      ∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) * f (a n) := by
  rw [latticeMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun n ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Set Lebesgue integral against `latticeMeasure ω ε a` over a measurable set `s`. -/
theorem setLIntegral_latticeMeasure (ω : ℂ → ℝ≥0∞) (ε : ℝ) (a : ℕ → ℂ) (f : ℂ → ℝ≥0∞)
    {s : Set ℂ} (hs : MeasurableSet s) :
    ∫⁻ z in s, f z ∂latticeMeasure ω ε a =
      ∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) * s.indicator f (a n) := by
  rw [← lintegral_indicator hs, lintegral_latticeMeasure]

/-- When `∀ n, a n ∈ Metric.ball (0 : ℂ) 1`, restricting `latticeMeasure ω ε a` to
`Metric.ball (0 : ℂ) 1` leaves it unchanged. -/
theorem latticeMeasure_restrict_ball_eq (ω : ℂ → ℝ≥0∞) {ε : ℝ} {a : ℕ → ℂ}
    (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1) :
    (latticeMeasure ω ε a).restrict (Metric.ball (0 : ℂ) 1) = latticeMeasure ω ε a := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff, latticeMeasure_apply]
  exact tsum_eq_zero_iff.mpr fun n ↦ by
    rw [Set.indicator_of_notMem (fun h : a n ∉ Metric.ball (0 : ℂ) 1 ↦ h (ha n)), mul_zero]

/-- Total mass of `latticeMeasure ω ε a` is at most `Complex.diskWeightMeasure ω (ball 0 1)`
whenever `ε ∈ (0, 1)` and `IsPseudoLattice ε a`. -/
theorem latticeMeasure_univ_le (ω : ℂ → ℝ≥0∞) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {a : ℕ → ℂ} (ha : IsPseudoLattice ε a) :
    latticeMeasure ω ε a Set.univ ≤ Complex.diskWeightMeasure ω (Metric.ball (0 : ℂ) 1) := by
  have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
  calc latticeMeasure ω ε a Set.univ
    _ = ∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) := by
        simp [latticeMeasure_apply]
    _ = Complex.diskWeightMeasure ω (⋃ n : ℕ, pseudoDisk (a n) (ε / 4)) :=
        (measure_iUnion (ha.pairwise_disjoint_quarter hε.1 hε.2)
          fun n ↦ measurableSet_pseudoDisk (ha_mem n) (ε / 4)).symm
    _ ≤ Complex.diskWeightMeasure ω (Metric.ball (0 : ℂ) 1) :=
        measure_mono (iUnion_subset fun n ↦ pseudoDisk_subset_unitDisc (a n) (ε / 4))

/-- Finiteness of `latticeMeasure ω ε a` for `[IsDiskA2Weight ω]`, `ε ∈ (0, 1)`, and
`IsPseudoLattice ε a`. -/
theorem isFiniteMeasure_latticeMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {a : ℕ → ℂ} (ha : IsPseudoLattice ε a) :
    IsFiniteMeasure (latticeMeasure ω ε a) :=
  ⟨(latticeMeasure_univ_le ω hε ha).trans_lt (measure_lt_top _ _)⟩

/-- Every function `f : ℂ → E` into a pseudometrizable space is `AEStronglyMeasurable` with
respect to `latticeMeasure ω ε a`. -/
theorem aestronglyMeasurable_latticeMeasure (ω : ℂ → ℝ≥0∞) (ε : ℝ) (a : ℕ → ℂ) {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] (f : ℂ → E) :
    AEStronglyMeasurable f (latticeMeasure ω ε a) := by
  rw [latticeMeasure_def, aestronglyMeasurable_sum_measure_iff]
  exact fun _ ↦ (aestronglyMeasurable_dirac).smul_measure _

/-- Integrability characterization for `latticeMeasure ω ε a` under `[IsDiskA2Weight ω]`. -/
theorem integrable_latticeMeasure_iff (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ε : ℝ) (a : ℕ → ℂ)
    {E : Type*} [NormedAddCommGroup E] (f : ℂ → E) :
    Integrable f (latticeMeasure ω ε a) ↔
      Summable fun n : ℕ ↦
        (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) * ‖f (a n)‖ := by
  refine ⟨fun hf ↦ ?_, fun hsum ↦ ⟨aestronglyMeasurable_latticeMeasure ω ε a f, ?_⟩⟩
  · have hfin : ∫⁻ z, ‖f z‖ₑ ∂latticeMeasure ω ε a < ∞ := hf.hasFiniteIntegral
    rw [lintegral_latticeMeasure] at hfin
    exact (ENNReal.summable_toReal hfin.ne).congr fun n ↦ by
      rw [ENNReal.toReal_mul, ← Measure.real_def, toReal_eNorm]
  · rw [hasFiniteIntegral_iff_eNorm, lintegral_latticeMeasure]
    have hts : ∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) * ‖f (a n)‖ₑ =
        ENNReal.ofReal (∑' n : ℕ,
          (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) * ‖f (a n)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg _))
        hsum]
      exact tsum_congr fun n ↦ by
        rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_real_diskWeightMeasure_pseudoDisk,
          ofReal_norm]
    rw [hts]; exact ENNReal.ofReal_lt_top

/-- Bochner integral formula against `latticeMeasure ω ε a`. -/
theorem integral_latticeMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ} {a : ℕ → ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E}
    (hf : Summable fun n : ℕ ↦
      (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) * ‖f (a n)‖) :
    ∫ z, f z ∂latticeMeasure ω ε a =
      ∑' n : ℕ, (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) • f (a n) := by
  have hint := (integrable_latticeMeasure_iff ω ε a f).mpr hf
  rw [latticeMeasure_def] at hint ⊢; rw [integral_sum_measure hint]
  exact tsum_congr fun n ↦ by rw [integral_smul_measure, integral_dirac, Measure.real_def]

/-- Set Bochner integral formula against `latticeMeasure ω ε a` over `Metric.ball (0 : ℂ) 1`
when `∀ n, a n ∈ Metric.ball (0 : ℂ) 1`. -/
theorem setIntegral_latticeMeasure_ball (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ} {a : ℕ → ℂ}
    (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → E}
    (hf : Summable fun n : ℕ ↦
      (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) * ‖f (a n)‖) :
    ∫ z in Metric.ball (0 : ℂ) 1, f z ∂latticeMeasure ω ε a =
      ∑' n : ℕ, (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) • f (a n) := by
  rw [latticeMeasure_restrict_ball_eq ω ha]; exact integral_latticeMeasure ω hf

private lemma setIntegral_latticeMeasure_ball_real (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {ε : ℝ} {a : ℕ → ℂ} (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1) (g : ℂ → ℝ)
    (hg_nn : ∀ n, 0 ≤ g (a n))
    (hg : Summable fun n : ℕ ↦
      g (a n) * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) :
    ∫ z in Metric.ball (0 : ℂ) 1, g z ∂latticeMeasure ω ε a =
      ∑' n : ℕ, g (a n) * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) := by
  rw [setIntegral_latticeMeasure_ball ω ha (f := g)
    (hg.congr fun n ↦ by rw [Real.norm_of_nonneg (hg_nn n), mul_comm])]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, mul_comm]

/-! ### 2. Proposition 2.6: Carleson Sufficient Condition & Discrete Lattice Measure -/

private lemma sigmaFinite_restrict_ball_of_pseudoDisk_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) {r C : ℝ} (hr0 : 0 < r)
    (hν : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r)) :
    SigmaFinite (ν.restrict (Metric.ball (0 : ℂ) 1)) := by
  let B : ℕ → Set ℂ := fun n ↦ Metric.closedBall (0 : ℂ) (1 - ((n : ℝ) + 2)⁻¹)
  refine Measure.sigmaFinite_of_countable (S := insert (Metric.ball (0 : ℂ) 1)ᶜ (Set.range B))
    ((Set.countable_range B).insert _) (fun s hs ↦ ?_) ?_
  · rcases mem_insert_iff.mp hs with rfl | ⟨n, rfl⟩
    · rw [Measure.restrict_apply isOpen_ball.measurableSet.compl, compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    · have hBn_sub : B n ⊆ Metric.ball (0 : ℂ) 1 :=
        closedBall_subset_ball (sub_lt_self 1 (inv_pos.mpr (by positivity)))
      obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) (1 - ((n : ℝ) + 2)⁻¹)).elim_finite_subcover
        (fun z : B n ↦ pseudoDisk z.1 r) (fun z ↦ isOpen_pseudoDisk (hBn_sub z.2) r)
        (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, self_mem_pseudoDisk (hBn_sub hz) hr0⟩)
      exact (Measure.restrict_apply_le _ _).trans_lt <|
        ((measure_mono hF).trans (measure_biUnion_finset_le _ _)).trans_lt <|
          ENNReal.sum_lt_top.mpr fun z _ ↦ (hν z.1 (hBn_sub z.2)).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (diskWeightMeasure_pseudoDisk_lt_top ω _ _))
  · ext z; simp only [mem_sUnion, mem_insert_iff, mem_range, mem_univ, iff_true]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [mem_ball_zero_iff] at hz
      obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1 - ‖z‖))
      refine ⟨B n, Or.inr ⟨n, rfl⟩, mem_closedBall_zero_iff.mpr ?_⟩
      have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 - ‖z‖ := by
        rw [← one_div]; exact (one_div_le (sub_pos.mpr hz) (by positivity)).mp (by linarith)
      linarith
    · exact ⟨(Metric.ball (0 : ℂ) 1)ᶜ, Or.inl rfl, hz⟩

private lemma enorm_rpow_le_setLIntegral_pseudoDisk {p r : ℝ} (hp : 0 < p)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
      (f : Complex.DiskMeasureHarmonicBergmanSpace p ω) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      ‖f z‖ₑ ^ p ≤
        ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2 * diskA2Const ω) *
          (Complex.diskWeightMeasure ω (pseudoDisk z r))⁻¹ *
          ∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω := by
  obtain ⟨C₁, hC₁, hsub⟩ := exists_harmonic_submean_pseudoDisk (half_pos hp)
  refine ⟨C₁, hC₁, fun ω _ f z hz ↦ ?_⟩
  have ha2_pos := diskA2Const_pos ω
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hint_nn : 0 ≤ ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ (p / 2) ∂Complex.diskAreaMeasure :=
    setIntegral_nonneg (measurableSet_pseudoDisk hz r)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsq_r : ‖f z‖ ^ p ≤ (C₁ / (1 - r) ^ 2) ^ 2 *
      ((Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2)⁻¹ *
      (∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ (p / 2) ∂Complex.diskAreaMeasure) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _)
      (hsub f.harmonicOnNhd hz hr.1 hr.2) 2
    rw [← Real.rpow_natCast (‖f z‖ ^ (p / 2)) 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero] at h1
    exact h1.trans_eq (by rw [mul_pow, mul_pow, inv_pow])
  have hf_meas : Measurable (f : ℂ → ℂ) := measurable_diskHarmonic f
  have hcs_enn : (∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ (p / 2) ∂Complex.diskAreaMeasure) ^ (2 : ℝ) ≤
      (∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω) *
        Complex.diskWeightMeasure ω⁻¹ (pseudoDisk z r) := by
    set F₁ : ℂ → ℝ≥0∞ := fun ξ ↦ ‖f ξ‖ₑ ^ (p / 2) * (ω ξ) ^ (1 / 2 : ℝ)
    set F₂ : ℂ → ℝ≥0∞ := fun ξ ↦ (ω ξ)⁻¹ ^ (1 / 2 : ℝ)
    have hae : (fun ξ ↦ ‖f ξ‖ₑ ^ (p / 2)) =ᵐ[Complex.diskAreaMeasure.restrict (pseudoDisk z r)]
        F₁ * F₂ := by
      filter_upwards [ae_restrict_of_ae (IsDiskA2Weight.ae_pos (ω := ω)),
        ae_restrict_of_ae (IsDiskA2Weight.ae_lt_top (ω := ω))] with ξ hpξ htξ
      simp only [F₁, F₂, Pi.mul_apply, mul_assoc]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_inv_cancel hpξ.ne' htξ.ne, ENNReal.one_rpow, mul_one]
    have hpow := ENNReal.rpow_le_rpow ((lintegral_congr_ae hae).trans_le
      (ENNReal.lintegral_mul_le_Lp_mul_Lq (Complex.diskAreaMeasure.restrict (pseudoDisk z r))
        Real.HolderConjugate.two_two
        ((hf_meas.eNorm.pow_const _).mul (IsDiskA2Weight.measurable.pow_const _)).aemeasurable
        (IsDiskA2Weight.measurable.inv.pow_const _).aemeasurable)) zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    have hI1 : ∫⁻ ξ in pseudoDisk z r, F₁ ξ ^ (2 : ℝ) ∂Complex.diskAreaMeasure =
        ∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω := by
      rw [Complex.diskWeightMeasure_def,
        MeasureTheory.restrict_withDensity (measurableSet_pseudoDisk hz r),
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
          (IsDiskA2Weight.measurable.aemeasurable.mono_measure Measure.restrict_le_self)
          (ae_restrict_of_ae (IsDiskA2Weight.ae_lt_top (ω := ω)))]
      refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [F₁, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        div_mul_cancel₀ p two_ne_zero, mul_comm]
    have hI2 : ∫⁻ ξ in pseudoDisk z r, F₂ ξ ^ (2 : ℝ) ∂Complex.diskAreaMeasure =
        Complex.diskWeightMeasure ω⁻¹ (pseudoDisk z r) := by
      rw [diskWeightMeasure_apply_eq_setLIntegral _ (measurableSet_pseudoDisk hz r)]
      refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [F₂, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        Pi.inv_apply]
    rwa [hI1, hI2] at hpow
  have hofReal_int :
      ENNReal.ofReal ((∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ (p / 2) ∂Complex.diskAreaMeasure) ^ 2) =
        (∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ (p / 2) ∂Complex.diskAreaMeasure) ^ (2 : ℝ) := by
    have hcont : ContinuousOn (fun ξ ↦ ‖f ξ‖ ^ (p / 2))
        (Metric.closedBall (TauCeti.pseudoHyperbolicCenter z r)
          (TauCeti.pseudoHyperbolicRadius z r)) :=
      (f.continuousOn.mono
        (closedBall_pseudoHyperbolicCenter_subset_unitDisc hz hr.1.le hr.2)).norm.rpow_const
        fun _ _ ↦ Or.inr (half_pos hp).le
    have hint_dA : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ (p / 2)) (pseudoDisk z r)
        Complex.diskAreaMeasure :=
      (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ((pseudoDisk_eq_ball hz hr.1.le hr.2.le).symm ▸ Metric.ball_subset_closedBall)
    rw [ENNReal.ofReal_pow hint_nn, ofReal_integral_eq_lintegral_ofReal hint_dA
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ENNReal.rpow_two]
    congr 1; refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (half_pos hp).le, ofReal_norm]
  have harea_pos : 0 < Complex.diskAreaMeasure.real (pseudoDisk z r) :=
    Measure.real_def _ _ ▸ ENNReal.toReal_pos (diskAreaMeasure_pseudoDisk_pos hz hr.1).ne'
      (measure_lt_top _ _).ne
  have ha2_enn : (Complex.diskAreaMeasure (pseudoDisk z r) ^ 2)⁻¹ *
        Complex.diskWeightMeasure ω⁻¹ (pseudoDisk z r) ≤
      ENNReal.ofReal (diskA2Const ω) * (Complex.diskWeightMeasure ω (pseudoDisk z r))⁻¹ := by
    have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set c := TauCeti.pseudoHyperbolicCenter z r
    set R := TauCeti.pseudoHyperbolicRadius z r
    have hR_pos := TauCeti.pseudoHyperbolicRadius_pos hzn
      (TauCeti.one_sub_sq_mul_sq_norm_pos hzn (by linarith [hr.1]) hr.2.le) hr.1
    have hcR := TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one hzn
      hr.1.le hr.2
    have hps_eq : pseudoDisk z r = diskBall c R := by
      rw [pseudoDisk_eq_ball hz hr.1.le hr.2.le, diskBall_eq_ball_of_subset hcR.le]
    have ha2_r := hps_eq ▸ diskWeightMeasure_real_mul_inv_le_diskA2Const ω
      (mem_ball_zero_iff.mpr (by linarith [hcR, hR_pos])) ⟨hR_pos, by linarith [hcR, norm_nonneg c]⟩
    have hw_pos := diskWeightMeasure_pseudoDisk_pos_real ω hz hr.1
    have hof := ENNReal.ofReal_le_ofReal (show (Complex.diskAreaMeasure.real (pseudoDisk z r) ^
        2)⁻¹ * (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r) ≤
        diskA2Const ω * ((Complex.diskWeightMeasure ω).real (pseudoDisk z r))⁻¹ by
      rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos harea_pos), mul_assoc,
        mul_comm ((Complex.diskWeightMeasure ω).real _)⁻¹, ← mul_assoc,
        ← div_eq_mul_inv, le_div_iff₀ hw_pos, mul_comm ((Complex.diskWeightMeasure ω⁻¹).real _)]
      exact ha2_r)
    rwa [ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
      ENNReal.ofReal_inv_of_pos (sq_pos_of_pos harea_pos),
      ENNReal.ofReal_pow measureReal_nonneg, Measure.real_def,
      ENNReal.ofReal_toReal (measure_lt_top _ _).ne, Measure.real_def,
      ENNReal.ofReal_toReal (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ z r).ne,
      ENNReal.ofReal_mul ha2_pos.le, ENNReal.ofReal_inv_of_pos hw_pos,
      ofReal_real_diskWeightMeasure_pseudoDisk] at hof
  have harea_eq : ENNReal.ofReal ((Complex.diskAreaMeasure.real (pseudoDisk z r) ^ 2)⁻¹) =
      (Complex.diskAreaMeasure (pseudoDisk z r) ^ 2)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (sq_pos_of_pos harea_pos),
      ENNReal.ofReal_pow measureReal_nonneg, Measure.real_def,
      ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
  calc ‖f z‖ₑ ^ p
    _ = ENNReal.ofReal (‖f z‖ ^ p) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    _ ≤ ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2) *
          (Complex.diskAreaMeasure (pseudoDisk z r) ^ 2)⁻¹ *
          (∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ (p / 2) ∂Complex.diskAreaMeasure) ^ (2 : ℝ) := by
        rw [← hofReal_int, ← harea_eq, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hsq_r
    _ ≤ ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2) *
          (Complex.diskAreaMeasure (pseudoDisk z r) ^ 2)⁻¹ *
          ((∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω) *
            Complex.diskWeightMeasure ω⁻¹ (pseudoDisk z r)) := by gcongr
    _ = ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2) *
          ((Complex.diskAreaMeasure (pseudoDisk z r) ^ 2)⁻¹ *
            Complex.diskWeightMeasure ω⁻¹ (pseudoDisk z r)) *
          ∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω := by ring
    _ ≤ ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2) *
          (ENNReal.ofReal (diskA2Const ω) * (Complex.diskWeightMeasure ω (pseudoDisk z r))⁻¹) *
          ∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg _)]; ring

/-- **Quantitative Proposition 2.6 (`\label{mu Carleson measure}`, `main.tex:333–341`)**:
for any `0 < p` and `r ∈ (0, 1)`, there exists a constant `C₀ > 0` depending only on `p` and `r`
such that if `ν (pseudoDisk z r) ≤ C * |D(z, r)|_ω` on `𝔻`, then
`∫⁻ z in 𝔻, ‖f z‖ₑ ^ p ∂ν ≤ C₀ * [ω]_{𝒜_2}^2 * C * ∫⁻ z, ‖f z‖ₑ ^ p ∂|·|_ω`. -/
theorem exists_carleson_const_of_pseudoDisk_le {p : ℝ} (hp : 0 < p) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) {C : ℝ},
      0 < C →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r)) →
      ∀ f : Complex.DiskMeasureHarmonicBergmanSpace p ω,
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂ν ≤
          ENNReal.ofReal (C₀ * diskA2Const ω ^ 2 * C) *
            ∫⁻ z, ‖f z‖ₑ ^ p ∂Complex.diskWeightMeasure ω := by
  obtain ⟨C₁, hC₁, hsub⟩ := enorm_rpow_le_setLIntegral_pseudoDisk hp hr
  obtain ⟨Cdbl, hCdbl, hdbl⟩ := exists_const_diskWeightMeasure_pseudoDisk_le_of_mem hr.1 hr.2
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  refine ⟨(C₁ / (1 - r) ^ 2) ^ 2 * Cdbl, by positivity, fun ω _ ν {C} _hC hν f ↦ ?_⟩
  have ha2_pos := diskA2Const_pos ω
  have hsf : SigmaFinite (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
    sigmaFinite_restrict_ball_of_pseudoDisk_le ω ν hr.1 hν
  let E : Set (ℂ × ℂ) := (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∩
    {q : ℂ × ℂ | TauCeti.pseudoHyperbolicExpr q.1 q.2 < r}
  have hE_meas : MeasurableSet E :=
    (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet).inter
      (measurableSet_lt measurable_pseudoHyperbolicExpr measurable_const)
  have hE_iff {z ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) : (z, ξ) ∈ E ↔ z ∈ pseudoDisk ξ r :=
    ⟨fun h ↦ (mem_pseudoDisk_iff _ _ _).mpr ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨⟨(mem_pseudoDisk_iff _ _ _).mp h |>.1, hξ⟩,
        (mem_pseudoDisk_iff _ _ _).mp h |>.2⟩⟩
  let W : ℂ → ℝ≥0∞ := fun ξ ↦ ∫⁻ z, E.indicator (fun _ ↦ 1) (z, ξ) ∂Complex.diskWeightMeasure ω
  have hW_meas : Measurable W := (measurable_const.indicator hE_meas).lintegral_prod_left'
  have hW_eq : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, W ξ = Complex.diskWeightMeasure ω (pseudoDisk ξ r) :=
    fun ξ hξ ↦ by
      have hW' : (fun z ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, ξ)) =
          (pseudoDisk ξ r).indicator (fun _ ↦ 1) := by
        ext z; by_cases hz : z ∈ pseudoDisk ξ r
        · rw [indicator_of_mem ((hE_iff hξ).mpr hz), indicator_of_mem hz]
        · rw [indicator_of_notMem (mt (hE_iff hξ).mp hz), indicator_of_notMem hz]
      change ∫⁻ z, E.indicator (fun _ ↦ 1) (z, ξ) ∂Complex.diskWeightMeasure ω = _
      rw [hW', lintegral_indicator (measurableSet_pseudoDisk hξ r), setLIntegral_one]
  let F : ℂ → ℂ → ℝ≥0∞ := fun z ξ ↦ E.indicator (fun q ↦ (W q.2)⁻¹ * ‖f q.2‖ₑ ^ p) (z, ξ)
  have hf_meas : Measurable (f : ℂ → ℂ) := measurable_diskHarmonic f
  have hF_meas : Measurable (Function.uncurry F) :=
    (((hW_meas.comp measurable_snd).inv).mul
      ((hf_meas.eNorm.pow_const p).comp measurable_snd)).indicator hE_meas
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖f z‖ₑ ^ p ≤
        ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2 * diskA2Const ω * (Cdbl * diskA2Const ω)) *
          ∫⁻ ξ, F z ξ ∂Complex.diskWeightMeasure ω := fun z hz ↦ by
    have h2 : (Complex.diskWeightMeasure ω (pseudoDisk z r))⁻¹ *
          ∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω ≤
        ENNReal.ofReal (Cdbl * diskA2Const ω) * ∫⁻ ξ, F z ξ ∂Complex.diskWeightMeasure ω := by
      have hFz_meas : Measurable (fun ξ ↦ F z ξ) := hF_meas.comp measurable_prodMk_left
      rw [← lintegral_const_mul _ (hf_meas.eNorm.pow_const p),
        ← lintegral_indicator (measurableSet_pseudoDisk hz r), ← lintegral_const_mul _ hFz_meas]
      refine lintegral_mono fun ξ ↦ ?_
      by_cases hξ : ξ ∈ pseudoDisk z r
      · have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := (mem_pseudoDisk_iff z ξ r).mp hξ |>.1
        have hzm : z ∈ pseudoDisk ξ r := (mem_pseudoDisk_comm hξ_mem hz r).mp hξ
        rw [indicator_of_mem hξ]; dsimp [F]
        rw [indicator_of_mem ((hE_iff hξ_mem).mpr hzm), hW_eq ξ hξ_mem]
        have hdbl' := diskWeightMeasure_pseudoDisk_inv_le_of_le ω hz hξ_mem hr.1
          (mul_pos hCdbl ha2_pos) (hdbl ω hξ_mem hzm)
        calc (Complex.diskWeightMeasure ω (pseudoDisk z r))⁻¹ * ‖f ξ‖ₑ ^ p
          _ ≤ (ENNReal.ofReal (Cdbl * diskA2Const ω) *
                (Complex.diskWeightMeasure ω (pseudoDisk ξ r))⁻¹) * ‖f ξ‖ₑ ^ p := by gcongr
          _ = _ := by ring
      · rw [indicator_of_notMem hξ]; exact zero_le
    calc ‖f z‖ₑ ^ p
      _ ≤ ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2 * diskA2Const ω) *
            ((Complex.diskWeightMeasure ω (pseudoDisk z r))⁻¹ *
              ∫⁻ ξ in pseudoDisk z r, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω) := by
          simpa only [mul_assoc] using hsub ω f hz
      _ ≤ ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2 * diskA2Const ω) *
            (ENNReal.ofReal (Cdbl * diskA2Const ω) *
              ∫⁻ ξ, F z ξ ∂Complex.diskWeightMeasure ω) := by gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) ha2_pos.le)]
  have hint_z : ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂ν ≤
      ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2 * diskA2Const ω * (Cdbl * diskA2Const ω)) *
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ∫⁻ ξ, F z ξ ∂Complex.diskWeightMeasure ω ∂ν := by
    rw [← lintegral_const_mul _ hF_meas.lintegral_prod_right]
    exact setLIntegral_mono' isOpen_ball.measurableSet hpt
  have hinner : ∫⁻ ξ, ∫⁻ z in Metric.ball (0 : ℂ) 1, F z ξ ∂ν ∂Complex.diskWeightMeasure ω ≤
      ENNReal.ofReal C * ∫⁻ ξ, ‖f ξ‖ₑ ^ p ∂Complex.diskWeightMeasure ω := by
    rw [← lintegral_const_mul _ (hf_meas.eNorm.pow_const p)]
    refine lintegral_mono_ae ((Complex.ae_mem_ball_diskWeightMeasure ω).mono fun ξ hξ ↦ ?_)
    have hslice : (fun z ↦ F z ξ) =
        (pseudoDisk ξ r).indicator (fun _ ↦ (W ξ)⁻¹ * ‖f ξ‖ₑ ^ p) := by
      ext z; dsimp [F]
      by_cases hz : z ∈ pseudoDisk ξ r
      · rw [indicator_of_mem ((hE_iff hξ).mpr hz), indicator_of_mem hz]
      · rw [indicator_of_notMem (mt (hE_iff hξ).mp hz), indicator_of_notMem hz]
    rw [hslice, setLIntegral_indicator (measurableSet_pseudoDisk hξ r),
      inter_eq_left.mpr (pseudoDisk_subset_unitDisc ξ r), setLIntegral_const, hW_eq ξ hξ]
    calc (Complex.diskWeightMeasure ω (pseudoDisk ξ r))⁻¹ * ‖f ξ‖ₑ ^ p * ν (pseudoDisk ξ r)
      _ ≤ (Complex.diskWeightMeasure ω (pseudoDisk ξ r))⁻¹ * ‖f ξ‖ₑ ^ p *
            (ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk ξ r)) := by
          gcongr; exact hν ξ hξ
      _ = ENNReal.ofReal C * ‖f ξ‖ₑ ^ p *
            ((Complex.diskWeightMeasure ω (pseudoDisk ξ r))⁻¹ *
              Complex.diskWeightMeasure ω (pseudoDisk ξ r)) := by ring
      _ = ENNReal.ofReal C * ‖f ξ‖ₑ ^ p := by
          rw [ENNReal.inv_mul_cancel (diskWeightMeasure_pseudoDisk_pos ω hξ hr.1).ne'
            (diskWeightMeasure_pseudoDisk_lt_top ω ξ r).ne, mul_one]
  have hswap := lintegral_lintegral_swap (μ := ν.restrict (Metric.ball (0 : ℂ) 1))
    (ν := Complex.diskWeightMeasure ω) hF_meas.aemeasurable
  calc ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂ν
    _ ≤ ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2 * diskA2Const ω * (Cdbl * diskA2Const ω)) *
          (ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p ∂Complex.diskWeightMeasure ω) :=
        hint_z.trans (mul_le_mul_right (hswap ▸ hinner) _)
    _ = ENNReal.ofReal ((C₁ / (1 - r) ^ 2) ^ 2 * Cdbl * diskA2Const ω ^ 2 * C) *
          ∫⁻ z, ‖f z‖ₑ ^ p ∂Complex.diskWeightMeasure ω := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring

/-- **Proposition 2.6 (`\label{mu Carleson measure}`, `main.tex:333–337`)**:
sufficient condition for a Borel measure `ν` to be an `L_h^p(ω)` Carleson measure
(`0 < p < ∞`). -/
theorem isCarlesonMeasureFor_of_pseudoDisk_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) {p r C : ℝ} (hp : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hν : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r)) :
    IsCarlesonMeasureFor p ω ν := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_carleson_const_of_pseudoDisk_le hp hr
  exact (isCarlesonMeasureFor_iff p ω ν).mpr ⟨_, mul_pos (mul_pos hC₀
    (sq_pos_of_pos (diskA2Const_pos ω))) hC, hbd ω ν hC hν⟩

private lemma lintegral_enorm_rpow_lt_top {p : ℝ} {ω : ℂ → ℝ≥0∞} (hp : 0 < p)
    (f : Complex.DiskMeasureHarmonicBergmanSpace p ω) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂Complex.diskWeightMeasure ω < ∞ := by
  have hlt := f.memLp.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    f.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hlt
  by_contra htop; push Not at htop
  rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hlt
  exact lt_irrefl _ hlt

/-- Quantitative Bochner form of Proposition 2.6 for all `0 < p < ∞`. -/
theorem exists_integral_norm_rpow_le_of_pseudoDisk_le {p : ℝ} (hp : 0 < p) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) {C : ℝ},
      0 < C →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r)) →
      ∀ f : Complex.DiskMeasureHarmonicBergmanSpace p ω,
        IntegrableOn (fun z ↦ ‖f z‖ ^ p) (Metric.ball (0 : ℂ) 1) ν ∧
        Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.diskWeightMeasure ω) ∧
        ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ p ∂ν ≤
          C₀ * diskA2Const ω ^ 2 * C * ∫ z, ‖f z‖ ^ p ∂Complex.diskWeightMeasure ω := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_carleson_const_of_pseudoDisk_le hp hr
  refine ⟨C₀, hC₀, fun ω _ ν {C} hC hν f ↦ ?_⟩
  have heq_enn (z : ℂ) : ‖f z‖ₑ ^ p = ENNReal.ofReal (‖f z‖ ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hrhs_lt := lintegral_enorm_rpow_lt_top hp f
  have hbd_f := hbd ω ν hC hν f
  have hconst_pos : 0 < C₀ * diskA2Const ω ^ 2 * C :=
    mul_pos (mul_pos hC₀ (sq_pos_of_pos (diskA2Const_pos ω))) hC
  have hfin (μ : Measure ℂ) (hlt : ∫⁻ z, ‖f z‖ₑ ^ p ∂μ < ∞) : Integrable (fun z ↦ ‖f z‖ ^ p) μ :=
    ⟨((measurable_diskHarmonic f).norm.pow_const p).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]; refine (lintegral_mono fun z ↦ ?_).trans_lt hlt
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), heq_enn]⟩
  have hint_nu : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (Metric.ball (0 : ℂ) 1) ν :=
    hfin _ (hbd_f.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs_lt))
  have hint_w : Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.diskWeightMeasure ω) := hfin _ hrhs_lt
  have hof_int (μ : Measure ℂ) (hi : Integrable (fun z ↦ ‖f z‖ ^ p) μ) :
      ENNReal.ofReal (∫ z, ‖f z‖ ^ p ∂μ) = ∫⁻ z, ‖f z‖ₑ ^ p ∂μ := by
    simp_rw [heq_enn]
    exact ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨hint_nu, hint_w, ?_⟩
  rw [← hof_int _ hint_nu, ← hof_int _ hint_w, ← ENNReal.ofReal_mul hconst_pos.le] at hbd_f
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hconst_pos.le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))).mp hbd_f

/-- Convenient Bochner form of Proposition 2.6 for general `0 < p < ∞`. -/
theorem integral_norm_rpow_le_of_pseudoDisk_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) {p r C : ℝ} (hp : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hν : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r)) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace p ω,
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (Metric.ball (0 : ℂ) 1) ν ∧
      ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ p ∂ν ≤
        C_p * ∫ z, ‖f z‖ ^ p ∂Complex.diskWeightMeasure ω := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_norm_rpow_le_of_pseudoDisk_le hp hr
  exact ⟨C₀ * diskA2Const ω ^ 2 * C,
    mul_pos (mul_pos hC₀ (sq_pos_of_pos (diskA2Const_pos ω))) hC,
    fun f ↦ let h := hbd ω ν hC hν f; ⟨h.1, h.2.2⟩⟩

/-- Convenient Bochner `p = 2` corollary of Proposition 2.6. -/
theorem integral_norm_sq_le_of_pseudoDisk_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) {r C : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hν : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Metric.ball (0 : ℂ) 1) ν ∧
      ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂ν ≤ C₂ * ‖f‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hbd⟩ := integral_norm_rpow_le_of_pseudoDisk_le ω ν two_pos hr hC hν
  exact ⟨C₂, hC₂, fun f ↦ by
    simpa [Real.rpow_two,
      ← Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral f] using hbd f⟩

/-- Convenient Bochner `p = 1` corollary of Proposition 2.6. -/
theorem integral_norm_le_of_pseudoDisk_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) {r C : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hν : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 1 ω,
      IntegrableOn (fun z ↦ ‖f z‖) (Metric.ball (0 : ℂ) 1) ν ∧
      ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ∂ν ≤ C₁ * ∫ z, ‖f z‖ ∂Complex.diskWeightMeasure ω := by
  obtain ⟨C₁, hC₁, hbd⟩ := integral_norm_rpow_le_of_pseudoDisk_le ω ν one_pos hr hC hν
  exact ⟨C₁, hC₁, fun f ↦ by simpa [Real.rpow_one] using hbd f⟩

/-- Uniform `ε`-independent Carleson-disk bound for `latticeMeasure ω ε a` on `D(z, 1/4)`
(`main.tex:373–386`): `μ_ε(D(z, 1/4)) ≤ (625 / 16) * [ω]_{𝒜_2} * |D(z, 1/4)|_ω`. -/
theorem latticeMeasure_pseudoDisk_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) {a : ℕ → ℂ} (ha : IsPseudoLattice ε a)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    latticeMeasure ω ε a (pseudoDisk z (1 / 4)) ≤
      ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
        Complex.diskWeightMeasure ω (pseudoDisk z (1 / 4)) := by
  classical
  have ha2_pos := diskA2Const_pos ω
  have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
  let U : ℕ → Set ℂ := fun n ↦
    if a n ∈ pseudoDisk z (1 / 4) then pseudoDisk (a n) (ε / 4) else ∅
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦ by
    dsimp [U]; split_ifs; exacts [measurableSet_pseudoDisk (ha_mem n) (ε / 4), MeasurableSet.empty]
  have hU_disj : Pairwise (Function.onFun Disjoint U) := fun m n hmn ↦ by
    dsimp [Function.onFun, U]; split_ifs
    exacts [ha.pairwise_disjoint_quarter hε.1 (hε.2.trans (by norm_num)) hmn,
      disjoint_bot_right, disjoint_bot_left, disjoint_bot_left]
  have hU_sub : ⋃ n : ℕ, U n ⊆ pseudoDisk z (1 / 2) := iUnion_subset fun n w hw ↦ by
    dsimp [U] at hw; split_ifs at hw with han
    · rw [mem_pseudoDisk_iff] at han hw ⊢
      have htri := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp hw.1)
        (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp han.1)
      exact ⟨hw.1, by linarith [hw.2, han.2, hε.2]⟩
    · exact False.elim hw
  have hsum_eq : latticeMeasure ω ε a (pseudoDisk z (1 / 4)) =
      ∑' n : ℕ, Complex.diskWeightMeasure ω (U n) := by
    rw [latticeMeasure_apply]; refine tsum_congr fun n ↦ ?_; dsimp [U]; split_ifs with han
    · rw [Set.indicator_of_mem han, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem han, mul_zero, measure_empty]
  have hdoub_enn : Complex.diskWeightMeasure ω (pseudoDisk z (1 / 2)) ≤
      ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
        Complex.diskWeightMeasure ω (pseudoDisk z (1 / 4)) := by
    have hof := ENNReal.ofReal_le_ofReal (by
      simpa only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using
        (diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := 1 / 4) (by norm_num) le_rfl).le)
    rwa [ENNReal.ofReal_mul (by positivity), ofReal_real_diskWeightMeasure_pseudoDisk,
      ofReal_real_diskWeightMeasure_pseudoDisk] at hof
  calc latticeMeasure ω ε a (pseudoDisk z (1 / 4))
    _ = Complex.diskWeightMeasure ω (⋃ n : ℕ, U n) := by
        rw [hsum_eq, measure_iUnion hU_disj hU_meas]
    _ ≤ Complex.diskWeightMeasure ω (pseudoDisk z (1 / 2)) := measure_mono hU_sub
    _ ≤ ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
          Complex.diskWeightMeasure ω (pseudoDisk z (1 / 4)) := hdoub_enn

/-- Quantitative, `ε`- and `a`-independent `L_h^2(ω)` Carleson bound for `latticeMeasure`. -/
theorem exists_latticeMeasure_carleson_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) (1 / 16) → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
      ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        Summable (fun n : ℕ ↦
          ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) ∧
        ∑' n : ℕ, ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) ≤
          C₀ * diskA2Const ω ^ 3 * ‖f‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_norm_rpow_le_of_pseudoDisk_le (p := 2) two_pos
    (r := 1 / 4) ⟨by norm_num, by norm_num⟩
  refine ⟨C₀ * (625 / 16 : ℝ), by positivity, fun ω _ {ε} hε {a} ha f ↦ ?_⟩
  have ha2_pos := diskA2Const_pos ω
  have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
  rcases hbd ω (latticeMeasure ω ε a) (by positivity : 0 < (625 / 16 : ℝ) * diskA2Const ω)
    (fun z hz ↦ latticeMeasure_pseudoDisk_le ω hε ha hz) f with ⟨hint_nu, _, hle⟩
  have hhint' : Integrable (fun z ↦ ‖f z‖ ^ 2) (latticeMeasure ω ε a) := by
    rw [IntegrableOn, latticeMeasure_restrict_ball_eq ω ha_mem] at hint_nu
    simpa only [Real.rpow_two] using hint_nu
  have hsum : Summable fun n : ℕ ↦
      ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) :=
    ((integrable_latticeMeasure_iff ω ε a (fun z ↦ ‖f z‖ ^ 2)).mp hhint').congr
      fun n ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  refine ⟨hsum, ?_⟩
  have hle' : ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂latticeMeasure ω ε a ≤
      C₀ * diskA2Const ω ^ 2 * ((625 / 16 : ℝ) * diskA2Const ω) * ‖f‖ ^ 2 := by
    simpa only [Real.rpow_two,
      ← Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral f] using hle
  rw [setIntegral_latticeMeasure_ball_real ω ha_mem _ (fun _ ↦ sq_nonneg _) hsum] at hle'
  exact hle'.trans_eq (by ring)

/-- **Proposition 2.6 (Discrete lattice part, `main.tex:337–340`)**:
for any `ε ∈ (0, 1 / 16)` and any `ε`-lattice `a`, `latticeMeasure ω ε a` is an `L_h^2(ω)`
Carleson measure with a constant independent of `ε` and `a`. -/
theorem latticeMeasure_isCarlesonMeasureFor (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) {a : ℕ → ℂ} (ha : IsPseudoLattice ε a) :
    IsCarlesonMeasureFor 2 ω (latticeMeasure ω ε a) :=
  have ha2_pos := diskA2Const_pos ω
  isCarlesonMeasureFor_of_pseudoDisk_le ω (latticeMeasure ω ε a) two_pos
    ⟨by norm_num, by norm_num⟩ (by positivity : 0 < (625 / 16 : ℝ) * diskA2Const ω)
    fun _ hz ↦ latticeMeasure_pseudoDisk_le ω hε ha hz

/-! ### 3. Lemma 2.9: Double-Integral Oscillation Estimate -/

/-- **Lemma 2.9 (`\label{double intrgral estimation}`, `main.tex:463–473`)**, `ENNReal` form
with explicit `[ω]_{𝒜_2}^3` constant independent of `ω, ε, a, f`. -/
theorem exists_double_lintegral_lattice_const :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) (1 / 16) → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
      ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        ∑' n : ℕ,
          Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
            (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
            ∫⁻ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω ≤
          ENNReal.ofReal (C₀ * diskA2Const ω ^ 3 * ε ^ 2 * ‖f‖ ^ 2) := by
  obtain ⟨C₂, hC₂, hosc⟩ := norm_sub_sq_le_pseudoDisk_weight
  refine ⟨C₂ * (625 / 16 : ℝ) ^ 2, by positivity, fun ω _ {ε} hε {a} ha f ↦ ?_⟩
  have ha2_pos := diskA2Const_pos ω
  have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
  have hf_meas : Measurable (f : ℂ → ℂ) := measurable_diskHarmonic f
  have hterm : ∀ n : ℕ,
      Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
          ∫⁻ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω ≤
        ENNReal.ofReal (C₂ * diskA2Const ω * ε ^ 2) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
            (Complex.diskWeightMeasure ω (pseudoDisk (a n) (1 / 4)))⁻¹ *
            ∫⁻ ξ in pseudoDisk (a n) (1 / 4), ‖f ξ‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω) :=
    fun n ↦ by
      have han := ha_mem n
      have hpt : ∀ z ∈ pseudoDisk (a n) ε,
          ‖f z - f (a n)‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (C₂ * diskA2Const ω * ε ^ 2) *
              (Complex.diskWeightMeasure ω (pseudoDisk (a n) (1 / 4)))⁻¹ *
              ∫⁻ ξ in pseudoDisk (a n) (1 / 4), ‖f ξ‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω :=
        fun z hz ↦ by
          have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := (mem_pseudoDisk_iff (a n) z ε).mp hz |>.1
          have hof := ENNReal.ofReal_le_ofReal
            (hosc ω f.harmonicOnNhd hε hz_mem ((mem_pseudoDisk_comm hz_mem han ε).mp hz))
          have hw_pos :=
            diskWeightMeasure_pseudoDisk_pos_real ω han (by norm_num : (0 : ℝ) < 1 / 4)
          have hint_eq := ofReal_setIntegral_norm_sq
            (f.integrable_norm_sq.integrableOn :
              IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) (pseudoDisk (a n) (1 / 4)) _)
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rwa [div_eq_mul_inv, mul_assoc (C₂ * _ * ε ^ 2), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (inv_nonneg.mpr hw_pos.le), ENNReal.ofReal_inv_of_pos hw_pos,
            ofReal_real_diskWeightMeasure_pseudoDisk, hint_eq, ← mul_assoc] at hof
      refine (mul_le_mul_right
        (setLIntegral_mono' (measurableSet_pseudoDisk han ε) hpt) _).trans_eq ?_
      rw [setLIntegral_const]
      calc _ = Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
            ((Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
              Complex.diskWeightMeasure ω (pseudoDisk (a n) ε)) *
            (ENNReal.ofReal (C₂ * diskA2Const ω * ε ^ 2) *
              (Complex.diskWeightMeasure ω (pseudoDisk (a n) (1 / 4)))⁻¹ *
              ∫⁻ ξ in pseudoDisk (a n) (1 / 4), ‖f ξ‖ₑ ^ (2 : ℝ)
                ∂Complex.diskWeightMeasure ω) := by ring
        _ = _ := by
            rw [ENNReal.inv_mul_cancel (diskWeightMeasure_pseudoDisk_pos ω han hε.1).ne'
              (diskWeightMeasure_pseudoDisk_lt_top ω (a n) ε).ne, mul_one]; ring
  let g : ℕ → ℂ → ℝ≥0∞ := fun n ξ ↦
    (pseudoDisk (a n) (1 / 4)).indicator
      (fun ξ ↦ Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
        (Complex.diskWeightMeasure ω (pseudoDisk (a n) (1 / 4)))⁻¹ * ‖f ξ‖ₑ ^ (2 : ℝ)) ξ
  have hsum_swap :
      (∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) (1 / 4)))⁻¹ *
          ∫⁻ ξ in pseudoDisk (a n) (1 / 4), ‖f ξ‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω) =
        ∫⁻ ξ, ∑' n : ℕ, g n ξ ∂Complex.diskWeightMeasure ω := by
    rw [lintegral_tsum (f := g) fun n ↦ ((measurable_const.mul
      (hf_meas.eNorm.pow_const 2)).indicator
        (measurableSet_pseudoDisk (ha_mem n) (1 / 4))).aemeasurable]
    refine tsum_congr fun n ↦ ?_; dsimp [g]
    rw [lintegral_indicator (measurableSet_pseudoDisk (ha_mem n) (1 / 4)),
      ← lintegral_const_mul _ (hf_meas.eNorm.pow_const 2)]
  have hinner_pt : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      ∑' n : ℕ, g n ξ ≤ ENNReal.ofReal (((625 / 16 : ℝ) * diskA2Const ω) ^ 2) *
        ‖f ξ‖ₑ ^ (2 : ℝ) := fun ξ hξ ↦ by
    have hgn_le : ∀ n : ℕ, g n ξ ≤
        ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
          (Complex.diskWeightMeasure ω (pseudoDisk ξ (1 / 4)))⁻¹ * ‖f ξ‖ₑ ^ (2 : ℝ) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
            (pseudoDisk ξ (1 / 4)).indicator 1 (a n)) := fun n ↦ by
      dsimp [g]
      by_cases hξn : ξ ∈ pseudoDisk (a n) (1 / 4)
      · have han_in : a n ∈ pseudoDisk ξ (1 / 4) := (mem_pseudoDisk_comm hξ (ha_mem n) _).mp hξn
        rw [indicator_of_mem hξn, indicator_of_mem han_in, Pi.one_apply, mul_one]
        have hinv := diskWeightMeasure_pseudoDisk_inv_le_of_le ω (ha_mem n) hξ (by norm_num)
          (by positivity)
          (diskWeightMeasure_pseudoDisk_le_of_mem ω (by norm_num) le_rfl hξ han_in).le
        calc _ ≤ Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
                (ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
                  (Complex.diskWeightMeasure ω (pseudoDisk ξ (1 / 4)))⁻¹) *
                ‖f ξ‖ₑ ^ (2 : ℝ) := by gcongr
          _ = _ := by ring
      · rw [indicator_of_notMem hξn, indicator_of_notMem
          (fun h ↦ hξn ((mem_pseudoDisk_comm hξ (ha_mem n) _).mpr h)), mul_zero, mul_zero]
    calc ∑' n : ℕ, g n ξ
      _ ≤ ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
            (Complex.diskWeightMeasure ω (pseudoDisk ξ (1 / 4)))⁻¹ * ‖f ξ‖ₑ ^ (2 : ℝ) *
            latticeMeasure ω ε a (pseudoDisk ξ (1 / 4)) := by
          rw [latticeMeasure_apply, ← ENNReal.tsum_mul_left]; exact tsum_le_tsum hgn_le
      _ ≤ ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
            (Complex.diskWeightMeasure ω (pseudoDisk ξ (1 / 4)))⁻¹ * ‖f ξ‖ₑ ^ (2 : ℝ) *
            (ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω) *
              Complex.diskWeightMeasure ω (pseudoDisk ξ (1 / 4))) := by
          gcongr; exact latticeMeasure_pseudoDisk_le ω hε ha hξ
      _ = (ENNReal.ofReal ((625 / 16 : ℝ) * diskA2Const ω)) ^ 2 * ‖f ξ‖ₑ ^ (2 : ℝ) *
            ((Complex.diskWeightMeasure ω (pseudoDisk ξ (1 / 4)))⁻¹ *
              Complex.diskWeightMeasure ω (pseudoDisk ξ (1 / 4))) := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_pow (by positivity), ENNReal.inv_mul_cancel
            (diskWeightMeasure_pseudoDisk_pos ω hξ (by norm_num)).ne'
            (diskWeightMeasure_pseudoDisk_lt_top ω ξ (1 / 4)).ne, mul_one]
  calc ∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
          ∫⁻ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω
    _ ≤ ENNReal.ofReal (C₂ * diskA2Const ω * ε ^ 2) *
          ∫⁻ ξ, ∑' n : ℕ, g n ξ ∂Complex.diskWeightMeasure ω := by
        rw [← hsum_swap, ← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (C₂ * diskA2Const ω * ε ^ 2) *
          ∫⁻ ξ, ENNReal.ofReal (((625 / 16 : ℝ) * diskA2Const ω) ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ)
            ∂Complex.diskWeightMeasure ω :=
        mul_le_mul_right
          (lintegral_mono_ae ((Complex.ae_mem_ball_diskWeightMeasure ω).mono hinner_pt)) _
    _ = _ := by
        rw [lintegral_const_mul _ (hf_meas.eNorm.pow_const 2),
          lintegral_enorm_sq_diskWeightMeasure ω f, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Lemma 2.9 (`\label{double intrgral estimation}`, `main.tex:463–473`)**:
discrete sum / Bochner integral bound with constant `C` independent of `ε`, `a`, and `f`. -/
theorem exists_double_integral_lattice_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ C > 0, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 16) → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
      ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        Summable (fun n : ℕ ↦
          ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) /
            (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) *
            ∫ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ ^ 2 ∂Complex.diskWeightMeasure ω) ∧
        ∑' n : ℕ,
          ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) /
            (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) *
            ∫ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤
          C * ε ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_double_lintegral_lattice_const
  refine ⟨C₀ * diskA2Const ω ^ 3, mul_pos hC₀ (pow_pos (diskA2Const_pos ω) 3),
    fun {ε} hε {a} ha f ↦ ?_⟩
  have ha2_pos := diskA2Const_pos ω
  have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
  have hf_sub_int (n : ℕ) : IntegrableOn (fun z ↦ ‖f z - f (a n)‖ ^ 2) (pseudoDisk (a n) ε)
      (Complex.diskWeightMeasure ω) :=
    ((f.integrable_norm_sq.add (integrable_const (‖f (a n)‖ ^ 2))).const_mul 2).mono'
      (((measurable_diskHarmonic f).sub_const _).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f z) (f (a n))) 2
        nlinarith [sq_nonneg (‖f z‖ - ‖f (a n)‖)]) |>.integrableOn
  have heq_term (n : ℕ) :
      ENNReal.ofReal
          (((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) /
              (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) *
            ∫ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ ^ 2 ∂Complex.diskWeightMeasure ω) =
        Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
          ∫⁻ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ₑ ^ (2 : ℝ)
            ∂Complex.diskWeightMeasure ω := by
    have hw_pos := diskWeightMeasure_pseudoDisk_pos_real ω (ha_mem n) hε.1
    rw [ENNReal.ofReal_mul (div_nonneg measureReal_nonneg hw_pos.le), div_eq_mul_inv,
      ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_inv_of_pos hw_pos,
      ofReal_real_diskWeightMeasure_pseudoDisk, ofReal_real_diskWeightMeasure_pseudoDisk,
      ofReal_setIntegral_norm_sq (hf_sub_int n)]
  have hbd_f := hbd ω hε ha f
  have hterm_nn (n : ℕ) : 0 ≤
      ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) /
        (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) *
      ∫ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
    mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (setIntegral_nonneg (measurableSet_pseudoDisk (ha_mem n) ε) fun _ _ ↦ sq_nonneg _)
  have hsum' : Summable fun n : ℕ ↦
      ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) /
        (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) *
      ∫ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
    (ENNReal.summable_toReal (hbd_f.trans_lt ENNReal.ofReal_lt_top).ne).congr fun n ↦ by
      rw [← heq_term n, ENNReal.toReal_ofReal (hterm_nn n)]
  refine ⟨hsum', ?_⟩
  rw [← tsum_congr heq_term, ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum'] at hbd_f
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd_f).trans_eq (by ring)

/-- **Lemma 2.9 (`main.tex:465–466`)**, `latticeMeasure` integral form:
`∫ ξ in 𝔻, |D(ξ, ε)|_ω⁻¹ * ∫ z in D(ξ, ε), ‖f z - f ξ‖^2 d|·|_ω dμ_ε(ξ) ≤ C ε^2 ‖f‖^2`. -/
theorem exists_double_integral_latticeMeasure_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ C > 0, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 16) → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
      ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        ∫ ξ in Metric.ball (0 : ℂ) 1,
          ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε))⁻¹ *
            ∫ z in pseudoDisk ξ ε, ‖f z - f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω
          ∂latticeMeasure ω ε a ≤ C * ε ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := exists_double_integral_lattice_le ω
  refine ⟨C, hC, fun {ε} hε {a} ha f ↦ ?_⟩
  have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
  rcases hbd hε ha f with ⟨hsum, hle⟩
  rw [setIntegral_latticeMeasure_ball_real ω ha_mem _ (fun n ↦ mul_nonneg
    (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg (measurableSet_pseudoDisk (ha_mem n) ε) fun _ _ ↦ sq_nonneg _))
    (hsum.congr fun n ↦ by rw [div_eq_mul_inv]; ring)]
  exact (le_of_eq (tsum_congr fun n ↦ by rw [div_eq_mul_inv]; ring)).trans hle

/-! ### 4. Proposition 2.7: Reverse Carleson Inequality for `μ_ε` -/

/-- Double-doubling bound on `pseudoDisk`: for `0 < ε ≤ 1 / 2` and `z ∈ 𝔻`,
`|D(z, ε)|_ω < (625 / 16)^2 * [ω]_{𝒜_2}^2 * |D(z, ε / 4)|_ω`. -/
theorem diskWeightMeasure_pseudoDisk_lt_quarter (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 2) :
    (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) <
      (625 / 16 : ℝ) ^ 2 * diskA2Const ω ^ 2 *
        (Complex.diskWeightMeasure ω).real (pseudoDisk z (ε / 4)) := by
  have ha2_pos := diskA2Const_pos ω
  have h1 := diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := ε / 4) (by linarith) (by linarith)
  have h2 := diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := ε / 2) (by linarith) (by linarith)
  rw [show 2 * (ε / 4) = ε / 2 by ring] at h1; rw [show 2 * (ε / 2) = ε by ring] at h2
  exact h2.trans ((mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq (by ring))

private lemma tsum_pseudoDisk_le_of_quarter (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) {a : ℕ → ℂ} (ha : IsPseudoLattice ε a)
    {f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω}
    (hsum_q : Summable fun n : ℕ ↦
      ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) :
    Summable (fun n : ℕ ↦
      ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ∧
    ∑' n : ℕ, ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) ≤
      (625 / 16 : ℝ) ^ 2 * diskA2Const ω ^ 2 * ∑' n : ℕ,
        ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) := by
  have ha2_pos := diskA2Const_pos ω
  have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
  let K : ℝ := (625 / 16 : ℝ) ^ 2 * diskA2Const ω ^ 2
  have hpt : ∀ n : ℕ, ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) ≤
      K * (‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) :=
    fun n ↦ (mul_le_mul_of_nonneg_left (diskWeightMeasure_pseudoDisk_lt_quarter ω (ha_mem n)
      hε.1 (hε.2.le.trans (by norm_num))).le (sq_nonneg _)).trans_eq (by dsimp [K]; ring)
  have hsum_e : Summable fun n : ℕ ↦
      ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg) hpt
      (hsum_q.mul_left K)
  refine ⟨hsum_e, (hsum_e.tsum_le_tsum hpt (hsum_q.mul_left K)).trans_eq tsum_mul_left⟩

/-- **Proposition 2.7 (`\label{mu reverse Carleson measure}`, `main.tex:403–407, 500–547`)**:
there exists `ε₀ ∈ (0, 1 / 16)` and an `ε`-independent constant `C > 0` such that for all
`ε ∈ (0, ε₀]`, every `ε`-lattice `a`, and every `f ∈ L_h^2(ω)`, `latticeMeasure ω ε a` satisfies
the reverse Carleson inequality in `|D(a_n, ε / 4)|_ω`, `|D(a_n, ε)|_ω`, and measure form. -/
theorem exists_eps_reverseCarleson_lattice_full (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ C > 0,
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
        (∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          ‖f‖ ^ 2 ≤ C * ∑' n : ℕ,
            ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) ∧
        (∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          ‖f‖ ^ 2 ≤ C * ∑' n : ℕ,
            ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ∧
        IsReverseCarlesonMeasure ω (latticeMeasure ω ε a) := by
  obtain ⟨Clem, hClem, hlem⟩ := exists_double_lintegral_lattice_const
  obtain ⟨Ccarl, hCcarl, hcarl⟩ := exists_latticeMeasure_carleson_bound
  have ha2_pos := diskA2Const_pos ω
  let C_lo : ℝ := (16 / 625 : ℝ) ^ 2 * (diskA2Const ω)⁻¹ ^ 2
  have hC_lo : 0 < C_lo := by positivity
  let C_lem_w : ℝ := Clem * diskA2Const ω ^ 3
  have hC_lem_w : 0 < C_lem_w := mul_pos hClem (pow_pos ha2_pos 3)
  let ε₀ : ℝ := min (1 / 32 : ℝ) (Real.sqrt (C_lo / (4 * C_lem_w)))
  have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16) :=
    ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hC_lo (by positivity))),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨ε₀, hε₀_mem, 4 / C_lo, by positivity, fun {ε} hε {a} ha ↦ ?_⟩
  have hε_16 : ε ∈ Set.Ioo (0 : ℝ) (1 / 16) := ⟨hε.1, hε.2.trans_lt hε₀_mem.2⟩
  have hε_sq : ε ^ 2 ≤ C_lo / (4 * C_lem_w) :=
    (pow_le_pow_left₀ hε.1.le (hε.2.trans (min_le_right _ _)) 2).trans_eq
      (Real.sq_sqrt (div_nonneg hC_lo.le (by positivity)))
  have hstep1 : ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      ‖f‖ ^ 2 ≤ (4 / C_lo) * ∑' n : ℕ,
        ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) := by
    intro f
    have ha_mem : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := (isPseudoLattice_iff ε a).mp ha |>.1
    have ha_cov : Metric.ball (0 : ℂ) 1 ⊆ ⋃ n : ℕ, pseudoDisk (a n) ε :=
      (isPseudoLattice_iff ε a).mp ha |>.2.1
    have hf_meas : Measurable (f : ℂ → ℂ) := measurable_diskHarmonic f
    let g : ℕ → ℂ → ℝ≥0∞ := fun n z ↦
      (pseudoDisk (a n) ε).indicator (fun z ↦
        Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ * ‖f z‖ₑ ^ (2 : ℝ)) z
    have hlower_pt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal C_lo * ‖f z‖ₑ ^ (2 : ℝ) ≤ ∑' n : ℕ, g n z := fun z hz ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (ha_cov hz)
      have hdoub := diskWeightMeasure_pseudoDisk_lt_quarter ω (ha_mem j) hε_16.1
        (hε_16.2.le.trans (by norm_num))
      have hw_pos := diskWeightMeasure_pseudoDisk_pos_real ω (ha_mem j) hε_16.1
      have hratio_real : C_lo ≤
          (Complex.diskWeightMeasure ω).real (pseudoDisk (a j) (ε / 4)) *
            ((Complex.diskWeightMeasure ω).real (pseudoDisk (a j) ε))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hw_pos]
        exact (mul_le_mul_of_nonneg_left hdoub.le hC_lo.le).trans_eq
          (by dsimp [C_lo]; field_simp [ha2_pos.ne'])
      have hratio_enn : ENNReal.ofReal C_lo ≤
          Complex.diskWeightMeasure ω (pseudoDisk (a j) (ε / 4)) *
            (Complex.diskWeightMeasure ω (pseudoDisk (a j) ε))⁻¹ := by
        have hof := ENNReal.ofReal_le_ofReal hratio_real
        rwa [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_inv_of_pos hw_pos,
          ofReal_real_diskWeightMeasure_pseudoDisk,
          ofReal_real_diskWeightMeasure_pseudoDisk] at hof
      calc ENNReal.ofReal C_lo * ‖f z‖ₑ ^ (2 : ℝ)
        _ ≤ _ := mul_le_mul' hratio_enn le_rfl
        _ = g j z := by dsimp [g]; rw [indicator_of_mem hj]
        _ ≤ ∑' n : ℕ, g n z := le_tsum (fun n ↦ g n z) j
    have hI_lower : ENNReal.ofReal (C_lo * ‖f‖ ^ 2) ≤
        ∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
          (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
          ∫⁻ z in pseudoDisk (a n) ε, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω := by
      calc ENNReal.ofReal (C_lo * ‖f‖ ^ 2)
        _ = ∫⁻ z, ENNReal.ofReal C_lo * ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω := by
            rw [lintegral_const_mul _ (hf_meas.eNorm.pow_const 2),
              lintegral_enorm_sq_diskWeightMeasure ω f, ENNReal.ofReal_mul hC_lo.le]
        _ ≤ ∫⁻ z, ∑' n : ℕ, g n z ∂Complex.diskWeightMeasure ω :=
            lintegral_mono_ae ((Complex.ae_mem_ball_diskWeightMeasure ω).mono hlower_pt)
        _ = _ := (lintegral_tsum (f := g) fun n ↦ ((measurable_const.mul
            (hf_meas.eNorm.pow_const 2)).indicator
              (measurableSet_pseudoDisk (ha_mem n) ε)).aemeasurable).trans (tsum_congr fun n ↦ by
            dsimp [g]
            rw [lintegral_indicator (measurableSet_pseudoDisk (ha_mem n) ε),
              ← lintegral_const_mul _ (hf_meas.eNorm.pow_const 2)])
    have htri_pt (n : ℕ) (z : ℂ) :
        ‖f z‖ₑ ^ (2 : ℝ) ≤ 2 * ‖f z - f (a n)‖ₑ ^ (2 : ℝ) + 2 * ‖f (a n)‖ₑ ^ (2 : ℝ) := by
      have hof := ENNReal.ofReal_le_ofReal (show ‖f z‖ ^ 2 ≤
          2 * ‖f z - f (a n)‖ ^ 2 + 2 * ‖f (a n)‖ ^ 2 by
        have h1 := norm_add_le (f z - f (a n)) (f (a n)); rw [sub_add_cancel] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖f z - f (a n)‖ - ‖f (a n)‖)])
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_ofNat] at hof
      simpa only [ENNReal.rpow_two, ← ofReal_norm] using hof
    have hterm_upper : ∀ n : ℕ,
        Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
            (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
            ∫⁻ z in pseudoDisk (a n) ε, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω ≤
          2 * (Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
              (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
              ∫⁻ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ₑ ^ (2 : ℝ)
                ∂Complex.diskWeightMeasure ω) +
            2 * (Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
              ‖f (a n)‖ₑ ^ (2 : ℝ)) := fun n ↦ by
      have hfsub_meas : Measurable (fun z ↦ ‖f z - f (a n)‖ₑ ^ (2 : ℝ)) :=
        (hf_meas.sub_const _).eNorm.pow_const 2
      have hI : ∫⁻ z in pseudoDisk (a n) ε, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω ≤
          2 * ∫⁻ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ₑ ^ (2 : ℝ)
              ∂Complex.diskWeightMeasure ω +
            2 * (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε) * ‖f (a n)‖ₑ ^ (2 : ℝ)) := by
        refine (setLIntegral_mono' (measurableSet_pseudoDisk (ha_mem n) ε)
          fun z _ ↦ htri_pt n z).trans_eq ?_
        rw [lintegral_add_left (hfsub_meas.const_mul 2), lintegral_const_mul _ hfsub_meas,
          setLIntegral_const, mul_assoc (2 : ℝ≥0∞), mul_comm _ (‖f (a n)‖ₑ ^ (2 : ℝ))]
      refine (mul_le_mul_right hI _).trans_eq ?_
      rw [mul_add]; congr 1
      · ring
      · calc Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
                (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
                (2 * (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε) * ‖f (a n)‖ₑ ^ (2 : ℝ)))
          _ = 2 * (Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
                ((Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
                  Complex.diskWeightMeasure ω (pseudoDisk (a n) ε)) *
                ‖f (a n)‖ₑ ^ (2 : ℝ)) := by ring
          _ = _ := by
              rw [ENNReal.inv_mul_cancel
                (diskWeightMeasure_pseudoDisk_pos ω (ha_mem n) hε_16.1).ne'
                (diskWeightMeasure_pseudoDisk_lt_top ω (a n) ε).ne, mul_one]
    have hsum_f := (hcarl ω hε_16 ha f).1
    have hJ_eq : (∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
          ‖f (a n)‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∑' n : ℕ,
          ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg) hsum_f]
      exact tsum_congr fun n ↦ by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_real_diskWeightMeasure_pseudoDisk, ENNReal.rpow_two, ← ofReal_norm, mul_comm]
    have hlem_f := hlem ω hε_16 ha f
    have hsum_nn : 0 ≤ ∑' n : ℕ,
        ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) :=
      tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg
    have hcomb_enn : ENNReal.ofReal (C_lo * ‖f‖ ^ 2) ≤
        ENNReal.ofReal (2 * (C_lem_w * ε ^ 2 * ‖f‖ ^ 2) +
          2 * ∑' n : ℕ,
            ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) := by
      calc ENNReal.ofReal (C_lo * ‖f‖ ^ 2)
        _ ≤ 2 * (∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
                (Complex.diskWeightMeasure ω (pseudoDisk (a n) ε))⁻¹ *
                ∫⁻ z in pseudoDisk (a n) ε, ‖f z - f (a n)‖ₑ ^ (2 : ℝ)
                  ∂Complex.diskWeightMeasure ω) +
              2 * (∑' n : ℕ, Complex.diskWeightMeasure ω (pseudoDisk (a n) (ε / 4)) *
                ‖f (a n)‖ₑ ^ (2 : ℝ)) := by
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
            exact hI_lower.trans (tsum_le_tsum hterm_upper)
        _ ≤ 2 * ENNReal.ofReal (C_lem_w * ε ^ 2 * ‖f‖ ^ 2) +
              2 * ENNReal.ofReal (∑' n : ℕ, ‖f (a n)‖ ^ 2 *
                (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4))) := by
            rw [hJ_eq]; gcongr
        _ = _ := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity) (mul_nonneg zero_le_two hsum_nn)]
    have hcomb_real := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (by positivity) (mul_nonneg zero_le_two hsum_nn))).mp hcomb_enn
    have h2eps : 2 * (C_lem_w * ε ^ 2 * ‖f‖ ^ 2) ≤ (C_lo / 2) * ‖f‖ ^ 2 := by
      have h1 : 2 * C_lem_w * ε ^ 2 ≤ C_lo / 2 := (mul_le_mul_of_nonneg_left hε_sq
        (by positivity)).trans_eq (by field_simp [hC_lem_w.ne']; ring)
      nlinarith [sq_nonneg ‖f‖]
    have hhalf : (C_lo / 2) * ‖f‖ ^ 2 ≤ 2 * ∑' n : ℕ,
        ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) := by
      linarith
    exact ((mul_le_mul_of_nonneg_left hhalf (by positivity) : (2 / C_lo) * _ ≤ _).trans_eq
      (by ring)).trans_eq' (by field_simp [hC_lo.ne'])
  refine ⟨hstep1, fun f ↦ ?_, ?_⟩
  · have hsum_q := (hcarl ω hε_16 ha f).1
    have hts : ∑' n : ℕ,
          ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) ≤
        ∑' n : ℕ, ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) :=
      hsum_q.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (by
        rw [Measure.real_def, Measure.real_def]
        exact ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω (a n) ε).ne
          (measure_mono (pseudoDisk_mono (a n) (by linarith [hε_16.1])))) (sq_nonneg _))
        (tsum_pseudoDisk_le_of_quarter ω hε_16 ha hsum_q).1
    exact (hstep1 f).trans (mul_le_mul_of_nonneg_left hts (by positivity))
  · refine (isReverseCarlesonMeasure_iff ω (latticeMeasure ω ε a)).mpr ⟨4 / C_lo, by positivity,
      fun f ↦ ?_⟩
    rw [setIntegral_latticeMeasure_ball_real ω ((isPseudoLattice_iff ε a).mp ha |>.1) _
      (fun _ ↦ sq_nonneg _) (hcarl ω hε_16 ha f).1]
    exact hstep1 f

/-- **Proposition 2.7 (`\label{mu reverse Carleson measure}`, `main.tex:403–407, 500–547`)**:
there exists `ε ∈ (0, 1 / 16)` and `C > 0` such that for every `ε`-lattice `a` and every
`f ∈ L_h^2(ω)`, `‖f‖^2 ≤ C ∑_n |f(a_n)|^2 |D(a_n, ε / 4)|_ω`. -/
theorem exists_eps_reverseCarleson_lattice (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ C > 0,
      ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
        ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          ‖f‖ ^ 2 ≤ C * ∑' n : ℕ,
            ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (ε / 4)) := by
  obtain ⟨ε₀, hε₀, C, hC, hfull⟩ := exists_eps_reverseCarleson_lattice_full ω
  exact ⟨ε₀, hε₀, C, hC, fun {a} ha f ↦ (hfull ⟨hε₀.1, le_rfl⟩ ha).1 f⟩

/-! ### 5. Theorem 2.5: Discrete Lattice Norm Equivalence on `L_h^2(ω)` -/

/-- Strong form of **Theorem 2.5 (`\label{L:key00}`, `main.tex:294–305`)**:
there exists a threshold `ε₀ ∈ (0, 1 / 16)` and constants `0 < C₁, C₂` such that for EVERY
`ε ∈ (0, ε₀]` and EVERY `ε`-lattice `a`, the discrete `ℓ^2` norm with weights `|D(a_n, ε)|_ω`
is equivalent to `‖f‖_{L^2(ω)}^2`. -/
theorem exists_eps_forall_pseudoLattice_norm_equiv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
        ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          Summable (fun n : ℕ ↦
            ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ∧
          C₁ * ‖f‖ ^ 2 ≤ ∑' n : ℕ,
            ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) ∧
          ∑' n : ℕ, ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) ≤
            C₂ * ‖f‖ ^ 2 := by
  obtain ⟨ε₀, hε₀, Crev, hCrev, hfull⟩ := exists_eps_reverseCarleson_lattice_full ω
  obtain ⟨Ccarl, hCcarl, hcarl⟩ := exists_latticeMeasure_carleson_bound
  have ha2_pos := diskA2Const_pos ω
  let C₁ : ℝ := Crev⁻¹
  let C₂ : ℝ := (625 / 16 : ℝ) ^ 2 * diskA2Const ω ^ 2 * (Ccarl * diskA2Const ω ^ 3)
  refine ⟨ε₀, hε₀, C₁, C₂, inv_pos.mpr hCrev, by positivity, fun {ε} hε {a} ha f ↦ ?_⟩
  have hε_16 : ε ∈ Set.Ioo (0 : ℝ) (1 / 16) := ⟨hε.1, hε.2.trans_lt hε₀.2⟩
  rcases hcarl ω hε_16 ha f with ⟨hsum_q, hcarl_q⟩
  rcases tsum_pseudoDisk_le_of_quarter ω hε_16 ha hsum_q with ⟨hsum_e, htsum_le⟩
  refine ⟨hsum_e, ?_, htsum_le.trans ((mul_le_mul_of_nonneg_left hcarl_q
    (by positivity)).trans_eq (by dsimp [C₂]; ring))⟩
  dsimp [C₁]; rw [inv_mul_le_iff₀ hCrev]; exact (hfull hε ha).2.1 f

/-- **Theorem 2.5 (`\label{L:key00}`, `main.tex:294–305`)**:
for every `ω ∈ 𝒜_2`, there exist `ε ∈ (0, 1 / 16)`, an `ε`-lattice `a`, and constants
`0 < C₁, C₂` such that `C₁ ‖f‖^2 ≤ ∑_n |f(a_n)|^2 |D(a_n, ε)|_ω ≤ C₂ ‖f‖^2` for all
`f ∈ L_h^2(ω)`. -/
theorem exists_pseudoLattice_norm_equiv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ a : ℕ → ℂ, IsPseudoLattice ε a ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        Summable (fun n : ℕ ↦
          ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ∧
        C₁ * ‖f‖ ^ 2 ≤ ∑' n : ℕ,
          ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) ∧
        ∑' n : ℕ, ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) ≤
          C₂ * ‖f‖ ^ 2 := by
  obtain ⟨ε₀, hε₀, C₁, C₂, hC₁, hC₂, hbd⟩ := exists_eps_forall_pseudoLattice_norm_equiv ω
  obtain ⟨a, ha⟩ := exists_isPseudoLattice hε₀.1 (hε₀.2.trans (by norm_num))
  exact ⟨ε₀, hε₀, a, ha, C₁, C₂, hC₁, hC₂, hbd ⟨hε₀.1, le_rfl⟩ ha⟩

end Papers.arxiv_1603_06085
