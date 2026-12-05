module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chiarini, L. Cioletti, "Bounds on the
   Quenched Pressure and Main Eigenvalue of the Ruelle Operator for Brownian Type Potentials",
   arXiv:1603.00857 (v1), https://arxiv.org/abs/1603.00857v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1603_00857.BaseExpansionAndAmbiguity
public import Papers.arxiv_1603_00857.DualRuelleAndMeasurability
public import PaperLib.Probability.BrownianMotion.HolderMoment
public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Brownian Potentials, Random Ruelle–Perron–Frobenius Eigenpairs, and Phase Transitions

This module formalizes Section 2 and the general-$m$ Section 7 extension
(`ll. 1001–1008`) of Chiarini–Cioletti (`arXiv:1603.00857v1`):
- the Brownian potential $x \mapsto B_{t_m(x)}$ (`brownianPotential`, `binaryBrownianPotential`),
  spectral radius $\lambda_B$ (`brownianSpectralRadius`), and main eigenfunction $h_B$
  (`brownianEigenfunction`);
- measurable pathwise-continuous indistinguishable modification for any `IsBrownianReal B P`
  (`exists_measurable_continuous_brownianModification`), yielding a.e.-measurability without
  completeness and genuine measurability on complete probability spaces (Proposition 1);
- almost-sure $\gamma$-Hölder regularity of $x \mapsto B_{t_m(x)}$ for every $0 < \gamma < 1/2$,
  existence/strict positivity/uniqueness of the Ruelle–Perron–Frobenius eigenpair and dual
  eigenprobability, and measurability of $h_B(\cdot, x)$ (Proposition 2);
- phase transition predicate (Definition 2, `DoesNotPresentPhaseTransition`,
  `PresentsPhaseTransition`) and absence of phase transition for Brownian potentials (Section 2,
  Corollary 1).

## Main declarations

- `brownianPotential`, `binaryBrownianPotential`, `brownianSpectralRadius`,
  `binaryBrownianSpectralRadius`, `brownianEigenfunction`, `binaryBrownianEigenfunction`.
- `exists_measurable_continuous_brownianModification`, `aemeasurable_brownianSpectralRadius`,
  `measurable_brownianSpectralRadius`, `measurable_brownianSpectralRadius_of_continuous`.
- `ae_isHolderOnShift_brownianPotential`, `ae_brownianEigenpair_of_lt_half`,
  `aemeasurable_brownianEigenfunction`, `measurable_brownianEigenfunction`.
- `DoesNotPresentPhaseTransition`, `PresentsPhaseTransition`, `ruelleDualOp_eigenmeasure_iff`,
  `doesNotPresentPhaseTransition_brownianPotential`, `ae_unique_dualEigenmeasure_brownianPotential`.

## Source correspondence

- `ruellebrownian.tex` (`arXiv:1603.00857v1`), Section 2 (ll. 307–514) and
  Section 7 (`ll. 1001–1008`).

## Formalization notes

At `ruellebrownian.tex` l. 407, the proof of Proposition 2 writes $|t(x) - t(y)| \le d(x, y)$
rather than $|t(x) - t(y)| \le 2 d(x, y)$ under the 1-based metric $d(x, y) = 2^{-N}$; the factor
of $2$ enters only the Hölder constant and leaves every theorem statement unchanged.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_1603_00857

open scoped Papers.arxiv_1603_00857

/-! ### 1. Brownian Potential, Spectral Radius, and Canonical Eigenfunction -/

section BrownianPotentialDefs

/-- Brownian random potential $x \mapsto B_{t_m(x)}$ on `ShiftSpace m` (`2 ≤ m`). -/
noncomputable def brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) (x : ShiftSpace m) : ℝ :=
  B (unitInterval.toNNReal (baseExpand m hm x)) ψ

lemma brownianPotential_def (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ)
    (ψ : Ψ) (x : ShiftSpace m) :
    brownianPotential m hm B ψ x = B (unitInterval.toNNReal (baseExpand m hm x)) ψ := by
  rw [brownianPotential]

/-- Binary Brownian potential $x \mapsto B_{t(x)}$ on `BinaryShiftSpace`. -/
noncomputable def binaryBrownianPotential {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ)
    (x : BinaryShiftSpace) : ℝ :=
  brownianPotential 2 (by norm_num) B ψ x

lemma binaryBrownianPotential_def {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ)
    (x : BinaryShiftSpace) :
    binaryBrownianPotential B ψ x = brownianPotential 2 (by norm_num) B ψ x := by
  rw [binaryBrownianPotential]

theorem continuous_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} {B : ℝ≥0 → Ψ → ℝ}
    {ψ : Ψ} (hcont : Continuous (fun t : ℝ≥0 ↦ B t ψ)) :
    Continuous (brownianPotential m hm B ψ) :=
  hcont.comp (unitInterval.toNNReal_continuous.comp (continuous_baseExpand m hm))

/-- Spectral radius $\lambda_B$ of the random Ruelle operator $\mathscr{L}_{B_{t_m(\cdot)}}$. -/
noncomputable def brownianSpectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) : ℝ :=
  spectralRadiusOfCont m (brownianPotential m hm B) ψ

lemma brownianSpectralRadius_def (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ)
    (ψ : Ψ) :
    brownianSpectralRadius m hm B ψ = spectralRadiusOfCont m (brownianPotential m hm B) ψ := by
  rw [brownianSpectralRadius]

lemma brownianSpectralRadius_nonneg (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ)
    (ψ : Ψ) : 0 ≤ brownianSpectralRadius m hm B ψ :=
  spectralRadiusOfCont_nonneg m (brownianPotential m hm B) ψ

/-- Binary spectral radius $\lambda_B$ on `BinaryShiftSpace`. -/
noncomputable def binaryBrownianSpectralRadius {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) : ℝ :=
  brownianSpectralRadius 2 (by norm_num) B ψ

lemma binaryBrownianSpectralRadius_def {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) :
    binaryBrownianSpectralRadius B ψ = brownianSpectralRadius 2 (by norm_num) B ψ := by
  rw [binaryBrownianSpectralRadius]

/-- Canonical Perron–Frobenius eigenfunction $h_B$ associated to `brownianPotential m hm B`. -/
noncomputable def brownianEigenfunction (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) (x : ShiftSpace m) : ℝ :=
  eigenfunctionLimit m (brownianPotential m hm B) ψ x

lemma brownianEigenfunction_def (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ)
    (ψ : Ψ) (x : ShiftSpace m) :
    brownianEigenfunction m hm B ψ x = eigenfunctionLimit m (brownianPotential m hm B) ψ x := by
  rw [brownianEigenfunction]

/-- Binary canonical Perron–Frobenius eigenfunction $h_B$ on `BinaryShiftSpace`. -/
noncomputable def binaryBrownianEigenfunction {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ)
    (x : BinaryShiftSpace) : ℝ :=
  brownianEigenfunction 2 (by norm_num) B ψ x

lemma binaryBrownianEigenfunction_def {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ)
    (x : BinaryShiftSpace) :
    binaryBrownianEigenfunction B ψ x = brownianEigenfunction 2 (by norm_num) B ψ x := by
  rw [binaryBrownianEigenfunction]

end BrownianPotentialDefs

/-! ### 2. Measurable Pathwise-Continuous Brownian Modification -/

section BrownianModification

private noncomputable def timeOfPair (p : ℕ × ℕ) : ℝ≥0 :=
  (p.1 : ℝ≥0) / ((p.2 + 1 : ℕ) : ℝ≥0)

private noncomputable def pairApprox (t : ℝ≥0) (n : ℕ) : ℕ × ℕ :=
  (⌊(t : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊, n)

private lemma tendsto_timeOfPair_pairApprox (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ timeOfPair (pairApprox t n)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcast : ((timeOfPair (pairApprox t n) : ℝ≥0) : ℝ) =
      (⌊(t : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    simp [timeOfPair, pairApprox]
  rw [Real.dist_eq, hcast]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle : (⌊(t : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) * ((n + 1 : ℕ) : ℝ) :=
    Nat.floor_le (mul_nonneg t.2 hn_pos.le)
  have hlt : (t : ℝ) * ((n + 1 : ℕ) : ℝ) < (⌊(t : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiv_le : (⌊(t : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
    (div_le_iff₀ hn_pos).mpr hle
  have hsub_lt : (t : ℝ) - (⌊(t : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) <
      1 / ((n + 1 : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_pos]; linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
  have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr; exact_mod_cast (by omega : N + 1 ≤ n + 1)
  exact hsub_lt.trans_le (h1.trans hN.le)

/-- Every `IsBrownianReal B P` admits a modification `B'` that is strictly measurable at every
time `t : ℝ≥0`, everywhere continuous in `t`, satisfies `B' 0 ψ = 0` everywhere, and is
indistinguishable from `B` (`∀ᵐ ψ ∂P, ∀ t, B' t ψ = B t ψ`), without requiring `[P.IsComplete]`. -/
theorem exists_measurable_continuous_brownianModification {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∃ B' : ℝ≥0 → Ψ → ℝ,
      (∀ t : ℝ≥0, Measurable (B' t)) ∧
      (∀ ψ : Ψ, Continuous (fun t : ℝ≥0 ↦ B' t ψ)) ∧
      (∀ ψ : Ψ, B' 0 ψ = 0) ∧
      (∀ᵐ ψ ∂P, ∀ t : ℝ≥0, B' t ψ = B t ψ) := by
  let Bp : ℕ × ℕ → Ψ → ℝ := fun p ↦ (hB.aemeasurable (timeOfPair p)).mk (B (timeOfPair p))
  have hBp_meas (p : ℕ × ℕ) : Measurable (Bp p) := (hB.aemeasurable (timeOfPair p)).measurable_mk
  have hBp_ae : ∀ᵐ ψ ∂P, ∀ p : ℕ × ℕ, Bp p ψ = B (timeOfPair p) ψ :=
    ae_all_iff.mpr fun p ↦ (hB.aemeasurable (timeOfPair p)).ae_eq_mk.symm
  let S₀ : Set Ψ :=
    {ψ | Continuous (fun t : ℝ≥0 ↦ B t ψ) ∧ B 0 ψ = 0 ∧ ∀ p : ℕ × ℕ, Bp p ψ = B (timeOfPair p) ψ}
  have hS₀_ae : ∀ᵐ ψ ∂P, ψ ∈ S₀ := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, hBp_ae] with ψ hc h0 hp
    exact ⟨hc, h0, hp⟩
  have hS₀_null : NullMeasurableSet S₀ P :=
    NullMeasurableSet.compl_iff.mp (NullMeasurableSet.of_null (ae_iff.mp hS₀_ae))
  obtain ⟨S, hS_sub, hS_meas, hS_ae⟩ := hS₀_null.exists_measurable_subset_ae_eq
  classical
  let B' : ℝ≥0 → Ψ → ℝ := fun t ψ ↦ if ψ ∈ S then B t ψ else 0
  refine ⟨B', fun t ↦ ?_, fun ψ ↦ ?_, fun ψ ↦ ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable
      (f := fun n ψ ↦ if ψ ∈ S then Bp (pairApprox t n) ψ else 0)
      (fun n ↦ Measurable.ite hS_meas (hBp_meas _) measurable_const)
      (tendsto_pi_nhds.mpr fun ψ ↦ ?_)
    by_cases hψ : ψ ∈ S
    · dsimp only [B']; rw [ite_eq_left hψ]
      have hψ₀ := hS_sub hψ
      have heq : (fun n ↦ if ψ ∈ S then Bp (pairApprox t n) ψ else 0) =
          fun n ↦ B (timeOfPair (pairApprox t n)) ψ :=
        funext fun n ↦ by rw [ite_eq_left hψ, hψ₀.2.2 (pairApprox t n)]
      rw [heq]
      exact hψ₀.1.continuousAt.tendsto.comp (tendsto_timeOfPair_pairApprox t)
    · dsimp only [B']; rw [ite_eq_right hψ]
      have heq : (fun n ↦ if ψ ∈ S then Bp (pairApprox t n) ψ else 0) = fun _ ↦ 0 :=
        funext fun _ ↦ ite_eq_right hψ
      rw [heq]; exact tendsto_const_nhds
  · by_cases hψ : ψ ∈ S
    · have hfn : (fun t : ℝ≥0 ↦ B' t ψ) = fun t ↦ B t ψ :=
        funext fun t ↦ by dsimp only [B']; rw [ite_eq_left hψ]
      rw [hfn]; exact (hS_sub hψ).1
    · have hfn : (fun t : ℝ≥0 ↦ B' t ψ) = 0 :=
        funext fun t ↦ by dsimp only [B']; rw [ite_eq_right hψ]; rfl
      rw [hfn]; exact continuous_const
  · by_cases hψ : ψ ∈ S
    · dsimp only [B']; rw [ite_eq_left hψ]; exact (hS_sub hψ).2.1
    · dsimp only [B']; rw [ite_eq_right hψ]
  · have hS_mem : ∀ᵐ ψ ∂P, ψ ∈ S := by
      filter_upwards [hS₀_ae, Filter.eventuallyEqSet_iff.mp hS_ae] with ψ h0 hiff
      exact hiff.mpr h0
    filter_upwards [hS_mem] with ψ hψ t
    dsimp only [B']; rw [ite_eq_left hψ]

end BrownianModification

/-! ### 3. Random Potential & Proposition 1 -/

section BrownianSpectralRadiusMeasurability

theorem isRandomPotential_brownianPotential_of_measurable (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {B : ℝ≥0 → Ψ → ℝ} (hmeas : ∀ t : ℝ≥0, Measurable (B t)) :
    IsRandomPotential m (brownianPotential m hm B) := fun x ↦
  hmeas (unitInterval.toNNReal (baseExpand m hm x))

theorem isRandomPotential_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} [P.IsComplete] {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    IsRandomPotential m (brownianPotential m hm B) := fun x ↦
  (hB.aemeasurable
    (unitInterval.toNNReal (baseExpand m hm x))).nullMeasurable.measurable_of_complete

theorem isContinuousRandomPotential_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} [P.IsComplete] {B : ℝ≥0 → Ψ → ℝ}
    (hB : IsBrownianReal B P) :
    IsContinuousRandomPotential m P (brownianPotential m hm B) :=
  ⟨isRandomPotential_brownianPotential m hm hB,
    hB.cont.mono fun _ hcont ↦ continuous_brownianPotential m hm hcont⟩

private lemma spectralRadiusOfCont_congr_fun {m : ℕ} {Ψ : Type*}
    {X Y : Ψ → ShiftSpace m → ℝ} {ψ : Ψ} (hxy : X ψ = Y ψ) :
    spectralRadiusOfCont m X ψ = spectralRadiusOfCont m Y ψ := by
  by_cases hc : Continuous (X ψ)
  · have hc' : Continuous (Y ψ) := hxy ▸ hc
    rw [spectralRadiusOfCont_of_continuous hc, spectralRadiusOfCont_of_continuous hc']
    congr 2; ext z; exact congrFun hxy z
  · classical
    rw [spectralRadiusOfCont_def, spectralRadiusOfCont_def, dite_eq_right hc,
      dite_eq_right (fun h ↦ hc (hxy ▸ h))]

/-- `brownianSpectralRadius m hm B` is `P`-a.e.-measurable for every `IsBrownianReal B P`
(without completeness of `P`). -/
theorem aemeasurable_brownianSpectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (brownianSpectralRadius m hm B) P := by
  obtain ⟨B', hmeas', hcont', _, hae⟩ := exists_measurable_continuous_brownianModification hB
  have hmeas_rad : Measurable (brownianSpectralRadius m hm B') :=
    measurable_spectralRadiusOfCont_of_continuous (by omega)
      (isRandomPotential_brownianPotential_of_measurable m hm hmeas')
      fun ψ ↦ continuous_brownianPotential m hm (hcont' ψ)
  refine hmeas_rad.aemeasurable.congr ?_
  filter_upwards [hae] with ψ hψ
  rw [brownianSpectralRadius_def, brownianSpectralRadius_def]
  exact spectralRadiusOfCont_congr_fun (funext fun x ↦ hψ _)

theorem measurable_brownianSpectralRadius_of_continuous (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {B : ℝ≥0 → Ψ → ℝ} (hmeas : ∀ t : ℝ≥0, Measurable (B t))
    (hcont : ∀ ψ : Ψ, Continuous (fun t : ℝ≥0 ↦ B t ψ)) :
    Measurable (brownianSpectralRadius m hm B) :=
  measurable_spectralRadiusOfCont_of_continuous (by omega)
    (isRandomPotential_brownianPotential_of_measurable m hm hmeas)
    fun ψ ↦ continuous_brownianPotential m hm (hcont ψ)

/-- On a complete probability space, the spectral radius $\lambda_B$ of the random Ruelle operator
$\mathscr{L}_{B_{t_m(\cdot)}}$ (`2 ≤ m`) is measurable. -/
theorem measurable_brownianSpectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} [P.IsComplete] {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Measurable (brownianSpectralRadius m hm B) :=
  (aemeasurable_brownianSpectralRadius m hm hB).nullMeasurable.measurable_of_complete

/-- Binary specialization (`m = 2`) of `measurable_brownianSpectralRadius`. -/
theorem measurable_binaryBrownianSpectralRadius {Ψ : Type*} [MeasurableSpace Ψ] {P : Measure Ψ}
    [P.IsComplete] {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Measurable (binaryBrownianSpectralRadius B) :=
  measurable_brownianSpectralRadius 2 (by norm_num) hB

end BrownianSpectralRadiusMeasurability

/-! ### 4. Almost-Sure Hölder Regularity & Proposition 2 -/

section HolderAndEigenpair

/-- Almost-sure $\gamma$-Hölder regularity of the Brownian potential $x \mapsto B_{t_m(x)}$
for any $0 < \gamma < 1/2$ and any alphabet size $m \ge 2$. -/
theorem ae_isHolderOnShift_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) {γ : ℝ}
    (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∀ᵐ ψ ∂P, IsHolderOnShift m γ (brownianPotential m hm B ψ) := by
  let n : ℕ := max 2 (⌊1 / (1 - 2 * γ)⌋₊ + 1)
  have hn : 2 ≤ n := le_max_left _ _
  have hden_pos : 0 < 1 - 2 * γ := by linarith
  have hn_gt : 1 / (1 - 2 * γ) < (n : ℝ) := by
    have hfl : 1 / (1 - 2 * γ) < ((⌊1 / (1 - 2 * γ)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    exact hfl.trans_le (by exact_mod_cast le_max_right 2 (⌊1 / (1 - 2 * γ)⌋₊ + 1))
  have hmul_gt : 1 < (n : ℝ) * (1 - 2 * γ) := (div_lt_iff₀ hden_pos).mp hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
  have hγn : γ < ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  filter_upwards [hB.ae_abs_sub_le_brownianHolderConst (K := 1) (by norm_num) hγ0 hn hγn] with
    ψ hψ
  let C : ℝ := brownianHolderConst 1 γ B ψ
  have hC : 0 ≤ C := brownianHolderConst_nonneg 1 hγ0 B ψ
  have hIcc (x : ShiftSpace m) :
      unitInterval.toNNReal (baseExpand m hm x) ∈ Set.Icc (0 : ℝ≥0) (1 : ℕ) :=
    ⟨bot_le, Subtype.coe_le_coe.mp (by simpa using (baseExpand m hm x).2.2)⟩
  have h0_mem : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) (1 : ℕ) := ⟨le_rfl, by norm_num⟩
  refine ⟨hγ0, ⟨|B 0 ψ| + C, ?_⟩, ⟨C * (2 : ℝ) ^ γ, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    have hx := hψ (unitInterval.toNNReal (baseExpand m hm x)) (hIcc x) 0 h0_mem
    simp only [NNReal.coe_zero, sub_zero, unitInterval.coe_toNNReal, coe_baseExpand] at hx
    have hpow : |baseExpandVal m x| ^ γ ≤ 1 := Real.rpow_le_one (abs_nonneg _)
      (by rw [abs_of_nonneg (baseExpandVal_nonneg m x)]; exact baseExpandVal_le_one m hm x) hγ0.le
    calc |brownianPotential m hm B ψ x|
        = |B (unitInterval.toNNReal (baseExpand m hm x)) ψ| := by rw [brownianPotential_def]
      _ ≤ |B (unitInterval.toNNReal (baseExpand m hm x)) ψ - B 0 ψ| + |B 0 ψ| := by
          linarith [abs_sub_abs_le_abs_sub (B (unitInterval.toNNReal (baseExpand m hm x)) ψ)
            (B 0 ψ)]
      _ ≤ C * |baseExpandVal m x| ^ γ + |B 0 ψ| := by gcongr
      _ ≤ C * 1 + |B 0 ψ| := by gcongr
      _ = |B 0 ψ| + C := by ring
  · rintro _ ⟨x, y, hxy, rfl⟩
    have hd_pos : 0 < shiftDist m x y ^ γ := Real.rpow_pos_of_pos (shiftDist_pos hxy) γ
    rw [Real.norm_eq_abs, div_le_iff₀ hd_pos]
    have hxy_bd := hψ (unitInterval.toNNReal (baseExpand m hm x)) (hIcc x)
      (unitInterval.toNNReal (baseExpand m hm y)) (hIcc y)
    simp only [unitInterval.coe_toNNReal, coe_baseExpand] at hxy_bd
    have hlip : |baseExpandVal m x - baseExpandVal m y| ^ γ ≤
        (2 : ℝ) ^ γ * shiftDist m x y ^ γ := by
      calc |baseExpandVal m x - baseExpandVal m y| ^ γ
          ≤ (2 * shiftDist m x y) ^ γ := Real.rpow_le_rpow (abs_nonneg _)
            (abs_baseExpandVal_sub_le_two_mul_shiftDist m hm x y) hγ0.le
        _ = (2 : ℝ) ^ γ * shiftDist m x y ^ γ :=
            Real.mul_rpow zero_le_two (shiftDist_nonneg m x y)
    calc |brownianPotential m hm B ψ x - brownianPotential m hm B ψ y|
        = |B (unitInterval.toNNReal (baseExpand m hm x)) ψ -
            B (unitInterval.toNNReal (baseExpand m hm y)) ψ| := by
          rw [brownianPotential_def, brownianPotential_def]
      _ ≤ C * |baseExpandVal m x - baseExpandVal m y| ^ γ := hxy_bd
      _ ≤ C * ((2 : ℝ) ^ γ * shiftDist m x y ^ γ) := mul_le_mul_of_nonneg_left hlip hC
      _ = C * (2 : ℝ) ^ γ * shiftDist m x y ^ γ := by ring

/-- Binary specialization (`m = 2`) of almost-sure $\gamma$-Hölder regularity. -/
theorem ae_isHolderOnShift_binaryBrownianPotential {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) {γ : ℝ}
    (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∀ᵐ ψ ∂P, IsHolderOnShift 2 γ (binaryBrownianPotential B ψ) :=
  ae_isHolderOnShift_brownianPotential 2 (by norm_num) hB hγ0 hγhalf

/-- Almost surely, for every $0 < \gamma < 1/2$ and $m \ge 2$, $\lambda_B > 0$ is the main
eigenvalue of $\mathscr{L}_{B_{t_m(\cdot)}}$, $h_B$ is its strictly positive $\gamma$-Hölder
eigenfunction, $\nu_B$ is the unique dual eigenprobability, and
$\lambda_B^{-n} \mathscr{L}^n(\varphi)(x) \to h_B(x) \int \varphi \, d\nu_B$. -/
theorem ae_brownianEigenpair_of_lt_half (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) {γ : ℝ}
    (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∀ᵐ ψ ∂P,
      let lam := brownianSpectralRadius m hm B ψ
      let h₀ := brownianEigenfunction m hm B ψ
      0 < lam ∧ IsHolderOnShift m γ h₀ ∧ (∀ x, 0 < h₀ x) ∧
        (∀ x, ruelleOp m (brownianPotential m hm B ψ) h₀ x = lam * h₀ x) ∧
        (∀ x, Tendsto (fun n : ℕ ↦
            lam⁻¹ ^ n * (ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1) x)
          atTop (𝓝 (h₀ x))) ∧
        ∃ ν : ProbabilityMeasure (ShiftSpace m),
          ∫ x, h₀ x ∂(ν : Measure (ShiftSpace m)) = 1 ∧
          (∀ φ : C(ShiftSpace m, ℝ),
            ∫ x, ruelleOp m (brownianPotential m hm B ψ) φ x ∂(ν : Measure (ShiftSpace m)) =
              lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m))) ∧
          (∀ μ : ProbabilityMeasure (ShiftSpace m),
            (∀ φ : C(ShiftSpace m, ℝ),
              ∫ x, ruelleOp m (brownianPotential m hm B ψ) φ x ∂(μ : Measure (ShiftSpace m)) =
                lam * ∫ x, φ x ∂(μ : Measure (ShiftSpace m))) → μ = ν) ∧
          (∀ φ : C(ShiftSpace m, ℝ), ∀ x : ShiftSpace m,
            Tendsto (fun n : ℕ ↦
                lam⁻¹ ^ n * (ruelleOp m (brownianPotential m hm B ψ))^[n] φ x)
              atTop (𝓝 (h₀ x * ∫ y, φ y ∂(ν : Measure (ShiftSpace m))))) := by
  have : NeZero m := ⟨by omega⟩
  filter_upwards [ae_isHolderOnShift_brownianPotential m hm hB hγ0 hγhalf] with ψ hψ
  exact eigenfunctionLimit_spec_of_isHolder hψ

/-- For every `x : ShiftSpace m`, `ψ ↦ brownianEigenfunction m hm B ψ x` is a.e.-measurable
(without completeness of `P`). -/
theorem aemeasurable_brownianEigenfunction (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) (x : ShiftSpace m) :
    AEMeasurable (fun ψ ↦ brownianEigenfunction m hm B ψ x) P := by
  have : NeZero m := ⟨by omega⟩
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B', hmeas', hcont', _, hae⟩ := exists_measurable_continuous_brownianModification hB
  have hB' : IsBrownianReal B' P :=
    ⟨hB.toIsPreBrownianReal.congr fun t ↦ hae.mono fun _ h ↦ (h t).symm, .of_forall hcont'⟩
  have hlam' : AEMeasurable (spectralRadiusOfCont m (brownianPotential m hm B')) P :=
    (measurable_brownianSpectralRadius_of_continuous m hm hmeas' hcont').aemeasurable
  have hhold' : ∀ᵐ ψ ∂P, ∃ γ : ℝ, IsHolderOnShift m γ (brownianPotential m hm B' ψ) :=
    (ae_isHolderOnShift_brownianPotential m hm hB' (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2)).mono fun _ h ↦ ⟨1 / 4, h⟩
  have hae_B' := aemeasurable_eigenfunctionLimit_of_ae_isHolder
    (isRandomPotential_brownianPotential_of_measurable m hm hmeas') hlam' hhold' x
  refine hae_B'.congr ?_
  filter_upwards [hae] with ψ hψ
  have hpot : brownianPotential m hm B' ψ = brownianPotential m hm B ψ :=
    funext fun y ↦ hψ _
  change eigenfunctionLimit m (brownianPotential m hm B') ψ x =
    eigenfunctionLimit m (brownianPotential m hm B) ψ x
  rw [eigenfunctionLimit_def, eigenfunctionLimit_def, spectralRadiusOfCont_congr_fun hpot, hpot]

/-- On a complete probability space, `ψ ↦ brownianEigenfunction m hm B ψ x` is measurable for every
`x : ShiftSpace m` (`2 ≤ m`). -/
theorem measurable_brownianEigenfunction (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} [P.IsComplete] {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P)
    (x : ShiftSpace m) :
    Measurable (fun ψ ↦ brownianEigenfunction m hm B ψ x) :=
  (aemeasurable_brownianEigenfunction m hm hB x).nullMeasurable.measurable_of_complete

/-- Binary specialization (`m = 2`) of `measurable_brownianEigenfunction`. -/
theorem measurable_binaryBrownianEigenfunction {Ψ : Type*} [MeasurableSpace Ψ] {P : Measure Ψ}
    [P.IsComplete] {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) (x : BinaryShiftSpace) :
    Measurable (fun ψ ↦ binaryBrownianEigenfunction B ψ x) :=
  measurable_brownianEigenfunction 2 (by norm_num) hB x

end HolderAndEigenpair

/-! ### 5. Phase Transition Definition & Brownian Absence of Phase Transition -/

section PhaseTransition

/-- Dual Ruelle eigenmeasure equation $\mathscr{L}_f^*(\nu) = \lambda \nu$ on
`ProbabilityMeasure` is equivalent to the integral duality equation
$\int \mathscr{L}_f(\varphi)\,d\nu = \lambda \int \varphi\,d\nu$. -/
theorem ruelleDualOp_eigenmeasure_iff (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (ν : ProbabilityMeasure (ShiftSpace m)) (lam : ℝ) :
    ruelleDualOp m f (RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m))) =
        lam • RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m)) ↔
      ∀ φ : C(ShiftSpace m, ℝ),
        ∫ x, ruelleOpC m f φ x ∂(ν : Measure (ShiftSpace m)) =
          lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m)) := by
  constructor
  · intro heq φ
    have h1 := congrArg (fun γ ↦ (signedRieszMarkovEquiv (K := ShiftSpace m)).symm γ φ) heq
    rw [ruelleDualOp_duality_ofMeasure, ← LinearIsometryEquiv.coe_toLinearEquiv, map_smul,
      LinearIsometryEquiv.coe_toLinearEquiv] at h1
    change ∫ x, ruelleOpC m f φ x ∂(ν : Measure _) =
      lam • signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofMeasure (ν : Measure _)) φ at h1
    rwa [signedRieszMarkovEquiv_symm_ofMeasure, smul_eq_mul] at h1
  · intro hint
    apply (signedRieszMarkovEquiv (K := ShiftSpace m)).symm.injective
    ext φ
    rw [ruelleDualOp_duality_ofMeasure, ← LinearIsometryEquiv.coe_toLinearEquiv, map_smul,
      LinearIsometryEquiv.coe_toLinearEquiv]
    change ∫ x, ruelleOpC m f φ x ∂(ν : Measure _) =
      lam • signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofMeasure (ν : Measure _)) φ
    rw [signedRieszMarkovEquiv_symm_ofMeasure, smul_eq_mul, hint φ]

/-- A random potential `X` does not present phase transition with respect to `P` when almost surely
`X ψ` is continuous and the dual eigenvalue equation $\mathscr{L}_{X(\psi)}^* \nu = \lambda_X(\psi)
\nu$ admits a unique probability solution on `ShiftSpace m`. -/
def DoesNotPresentPhaseTransition (m : ℕ) {Ψ : Type*} [MeasurableSpace Ψ] (P : Measure Ψ)
    (X : Ψ → ShiftSpace m → ℝ) : Prop :=
  ∀ᵐ ψ ∂P, ∃ (hcont : Continuous (X ψ)),
    ∃! ν : ProbabilityMeasure (ShiftSpace m),
      ruelleDualOp m ⟨X ψ, hcont⟩ (RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m))) =
        spectralRadiusOfCont m X ψ •
          RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m))

lemma doesNotPresentPhaseTransition_def (m : ℕ) {Ψ : Type*} [MeasurableSpace Ψ] (P : Measure Ψ)
    (X : Ψ → ShiftSpace m → ℝ) :
    DoesNotPresentPhaseTransition m P X =
      ∀ᵐ ψ ∂P, ∃ (hcont : Continuous (X ψ)),
        ∃! ν : ProbabilityMeasure (ShiftSpace m),
          ruelleDualOp m ⟨X ψ, hcont⟩ (RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m))) =
            spectralRadiusOfCont m X ψ •
              RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m)) := by
  rw [DoesNotPresentPhaseTransition]

lemma doesNotPresentPhaseTransition_iff_integral {m : ℕ} {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {X : Ψ → ShiftSpace m → ℝ} :
    DoesNotPresentPhaseTransition m P X ↔
      ∀ᵐ ψ ∂P, ∃ (hcont : Continuous (X ψ)),
        ∃! ν : ProbabilityMeasure (ShiftSpace m),
          ∀ φ : C(ShiftSpace m, ℝ),
            ∫ x, ruelleOpC m ⟨X ψ, hcont⟩ φ x ∂(ν : Measure (ShiftSpace m)) =
              spectralRadiusOfCont m X ψ * ∫ x, φ x ∂(ν : Measure (ShiftSpace m)) := by
  refine eventually_congr (Eventually.of_forall fun ψ ↦ ?_)
  exact exists_congr fun hcont ↦ existsUnique_congr fun ν ↦
    ruelleDualOp_eigenmeasure_iff m ⟨X ψ, hcont⟩ ν (spectralRadiusOfCont m X ψ)

/-- A random potential presents phase transition when it does not satisfy
`DoesNotPresentPhaseTransition`. -/
def PresentsPhaseTransition (m : ℕ) {Ψ : Type*} [MeasurableSpace Ψ] (P : Measure Ψ)
    (X : Ψ → ShiftSpace m → ℝ) : Prop :=
  ¬ DoesNotPresentPhaseTransition m P X

lemma presentsPhaseTransition_iff {m : ℕ} {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {X : Ψ → ShiftSpace m → ℝ} :
    PresentsPhaseTransition m P X ↔ ¬ DoesNotPresentPhaseTransition m P X := Iff.rfl

/-- Almost surely, the dual Ruelle operator $\mathscr{L}^*_{B_{t_m(\cdot)}}$ (`2 ≤ m`) admits a
unique eigenprobability associated to $\lambda_B$. -/
theorem ae_unique_dualEigenmeasure_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P, ∃ (hcont : Continuous (brownianPotential m hm B ψ)),
      ∃! ν : ProbabilityMeasure (ShiftSpace m),
        ruelleDualOp m ⟨brownianPotential m hm B ψ, hcont⟩
            (RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m))) =
          brownianSpectralRadius m hm B ψ •
            RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m)) := by
  have : NeZero m := ⟨by omega⟩
  filter_upwards [ae_isHolderOnShift_brownianPotential m hm hB (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with ψ hψ
  have hcont : Continuous (brownianPotential m hm B ψ) := hψ.continuous
  obtain ⟨_, _, _, _, _, ν, _, hdual, huniq, _⟩ := eigenfunctionLimit_spec_of_isHolder hψ
  refine ⟨hcont, ν, ?_, fun μ hμ ↦ ?_⟩
  · exact (ruelleDualOp_eigenmeasure_iff m ⟨brownianPotential m hm B ψ, hcont⟩ ν _).mpr
      fun φ ↦ by simpa [ruelleOpC_apply, brownianSpectralRadius_def] using hdual φ
  · refine huniq μ fun φ ↦ ?_
    have hμ' := (ruelleDualOp_eigenmeasure_iff m ⟨brownianPotential m hm B ψ, hcont⟩ μ _).mp hμ φ
    simpa [ruelleOpC_apply, brownianSpectralRadius_def] using hμ'

/-- Absence of phase transition for the Brownian potential $x \mapsto B_{t_m(x)}$ (`2 ≤ m`). -/
theorem doesNotPresentPhaseTransition_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    DoesNotPresentPhaseTransition m P (brownianPotential m hm B) :=
  ae_unique_dualEigenmeasure_brownianPotential m hm hB

/-- Binary specialization (`m = 2`) of absence of phase transition for Brownian potentials. -/
theorem doesNotPresentPhaseTransition_binaryBrownianPotential {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    DoesNotPresentPhaseTransition 2 P (binaryBrownianPotential B) :=
  doesNotPresentPhaseTransition_brownianPotential 2 (by norm_num) hB

end PhaseTransition

end Papers.arxiv_1603_00857
