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

public import Papers.arxiv_1603_00857.BrownianFunctionalEq
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.FunctionalLimit.Donsker

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.FoldedNormal.Moments

/-!
# Expected Main Eigenvalue Bounds and Quenched Topological Pressure

This module formalizes Section 5, Section 6, and the Section 7 $m$-ary bounds (`ll. 1032–1042`) of
Chiarini–Cioletti (`arXiv:1603.00857v1`), together with a domain-authentic joint non-vacuity
witness on standard Brownian motion `(gluedWienerProcess, stdWienerInfinitePi)`:
- Theorem 2 (ll. 835–936) and its $m$-ary generalization
  (`ll. 1032–1040`): finite first moment `Integrable (brownianSpectralRadius m hm B) P` and the
  reflection-principle bounds $\exp(1/2) \le \mathbb{E}[\lambda_B] \le 2 m \exp(1/2)$ (and
  $\exp(1/2) \le \mathbb{E}[\lambda_B] \le 4 \exp(1/2)$ for $m = 2$);
- Section 6 (ll. 254–269, 938–997) and Section 7 (`ll. 1041–1042`):
  almost-sure variational identity
  $\log \lambda_B = P(B_{t_m(\cdot)}) = \sup_{\mu \in \mathscr{P}_\sigma(\Omega_m)}
  \{h(\mu) + \int B_{t_m(\cdot)}\,d\mu\}$, strict positivity $\log \lambda_B > 0$ a.s.,
  pointwise transfer-operator limit
  $\log \lambda_B = \lim_{n \to \infty} n^{-1} \log \mathscr{L}^n_{B_{t_m(\cdot)}}(1)(\sigma^n(x))$
  for all $x \in \Omega_m$, integrability of $\log \lambda_B$ and $P(B_{t_m(\cdot)})$, the
  quenched pressure `quenchedPressure` (`binaryQuenchedPressure`), its transfer-operator limit
  identities, and the Jensen bounds
  $0 < P^{\mathrm{quenched}}(B_{t_m(\cdot)}) = \mathbb{E}[\log \lambda_B]
  \le \log \mathbb{E}[\lambda_B] \le \log(2m) + 1/2$ (hence $0 \le P^{\mathrm{quenched}}$ and
  $\le \log 4 + 1/2$ in the binary case);
- joint concrete witness `exists_gluedWiener_brownianRuelle_witness`.

## Main declarations

- `ae_exp_eval_one_le_brownianSpectralRadius`, `ae_brownianSpectralRadius_le_mul_exp_runningMax`,
  `integrable_brownianSpectralRadius`, `integrable_binaryBrownianSpectralRadius`,
  `expected_brownianSpectralRadius_bounds`, `expected_binaryBrownianSpectralRadius_bounds`.
- `ae_one_lt_brownianSpectralRadius`, `ae_log_brownianSpectralRadius_eq_pressure`,
  `ae_tendsto_inv_mul_log_ruelleOp_iterate`, `integrable_log_brownianSpectralRadius`,
  `integrable_sftTopologicalPressure_brownianPotential`.
- `quenchedPressure`, `binaryQuenchedPressure`, `quenchedPressure_eq_integral_log_spectralRadius`,
  `quenchedPressure_eq_integral_limit_transferOp`, `quenchedPressure_bounds`,
  `binaryQuenchedPressure_bounds`, `quenchedPressure_pos`, `binaryQuenchedPressure_pos`.
- `exists_gluedWiener_brownianRuelle_witness`.

## Source correspondence

- `ruellebrownian.tex` (`arXiv:1603.00857v1`), Introduction (`ll. 254–269`), Section 5
  (`ll. 808–936`), Section 6 (`ll. 938–997`), and Section 7 (`ll. 1032–1042`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_1603_00857

open scoped Papers.arxiv_1603_00857

/-! ### 1. Expected Main Eigenvalue Bounds (Section 5, Theorem 2 & Section 7) -/

section ExpectedEigenvalueBounds

private lemma prependFull_constLast_eq {m L : ℕ} [NeZero m] :
    Dynamics.prependFull
        (fun _ : Fin L ↦ (⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ : Fin m))
        (constLast m) =
      constLast m := by
  refine Subtype.ext (funext fun k ↦ ?_)
  rw [Dynamics.prependFull_val_apply, constLast_val_apply]
  split_ifs <;> rfl

private lemma shift_iterate_constLast_eq {m : ℕ} [NeZero m] (j : ℕ) :
    (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j] (constLast m) = constLast m := by
  refine Subtype.ext (funext fun k ↦ ?_)
  rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, constLast_val_apply, constLast_val_apply]

private lemma birkhoffSum_constLast_eq {m : ℕ} [NeZero m] (f : ShiftSpace m → ℝ) (n : ℕ) :
    birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m))) f n (constLast m) =
      (n : ℝ) * f (constLast m) := by
  have hfix : Function.IsFixedPt (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))
      (constLast m) := shift_iterate_constLast_eq 1
  rw [hfix.birkhoffSum_eq, nsmul_eq_mul]

/-- Pointwise lower bound $\exp(B_1(\psi)) \le \lambda_B(\psi)$ on every continuous sample path
`t ↦ B t ψ` (`2 ≤ m`). -/
theorem exp_eval_one_le_brownianSpectralRadius_of_continuous (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    {B : ℝ≥0 → Ψ → ℝ} {ψ : Ψ} (hcont : Continuous (fun t : ℝ≥0 ↦ B t ψ)) :
    Real.exp (B 1 ψ) ≤ brownianSpectralRadius m hm B ψ := by
  have : NeZero m := ⟨by omega⟩
  have hpot_cont : Continuous (brownianPotential m hm B ψ) :=
    continuous_brownianPotential m hm hcont
  let fC : C(ShiftSpace m, ℝ) := ⟨brownianPotential m hm B ψ, hpot_cont⟩
  rw [brownianSpectralRadius_def, spectralRadiusOfCont_of_continuous hpot_cont]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_gelfandRadius (ruelleOpC m fC)) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hle_norm : (Real.exp (B 1 ψ)) ^ n ≤ ‖ruelleOpC m fC ^ n‖ := by
    rw [norm_ruelleOpC_pow_eq_norm_iterate_one]
    have hpt : (Real.exp (B 1 ψ)) ^ n ≤ (ruelleOpC m fC)^[n] 1 (constLast m) := by
      rw [ruelleOpC_iterate_apply]
      change (Real.exp (B 1 ψ)) ^ n ≤ (ruelleOp m fC)^[n] (fun _ ↦ 1) (constLast m)
      rw [ruelleOp_iterate_eq_sftTransferOp, Dynamics.sftTransferOp_iterate_fullRel_eq_sum]
      let wLast : Fin n → Fin m := fun _ ↦ ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
      have hsingle :
          Real.exp (birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))
            fC n (Dynamics.prependFull wLast (constLast m))) ≤
          ∑ w : Fin n → Fin m,
            Real.exp (birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))
              fC n (Dynamics.prependFull w (constLast m))) :=
        Finset.single_le_sum
          (f := fun w : Fin n → Fin m ↦
            Real.exp (birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))
              fC n (Dynamics.prependFull w (constLast m))))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ wLast)
      have hw : Dynamics.prependFull wLast (constLast m) = constLast m := prependFull_constLast_eq
      have hf1 : fC (constLast m) = B 1 ψ := by
        change brownianPotential m hm B ψ (constLast m) = B 1 ψ
        rw [brownianPotential_def, baseExpand_constLast m hm]
        simp
      rw [hw, birkhoffSum_constLast_eq, hf1, Real.exp_nat_mul] at hsingle
      exact hsingle
    exact hpt.trans (((ruelleOpC m fC)^[n] 1).apply_le_norm (constLast m))
  calc Real.exp (B 1 ψ)
      = ((Real.exp (B 1 ψ)) ^ n) ^ (n : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (Real.exp_pos _).le hn).symm
    _ ≤ ‖ruelleOpC m fC ^ n‖ ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hle_norm (by positivity)

/-- Almost-sure lower bound $\exp(B_1) \le \lambda_B$ (`2 ≤ m`). -/
theorem ae_exp_eval_one_le_brownianSpectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P, Real.exp (B 1 ψ) ≤ brownianSpectralRadius m hm B ψ :=
  hB.cont.mono fun _ hcont ↦ exp_eval_one_le_brownianSpectralRadius_of_continuous m hm hcont

/-- Pointwise upper bound $\lambda_B(\psi) \le m \exp(M_1(\psi))$ via the running maximum
$M_1 = \max_{0 \le t \le 1} B_t$ (`2 ≤ m`). -/
theorem brownianSpectralRadius_le_mul_exp_runningMax_of_continuous (m : ℕ) (hm : 2 ≤ m)
    {Ψ : Type*} {B : ℝ≥0 → Ψ → ℝ} {ψ : Ψ} (hcont : Continuous (fun t : ℝ≥0 ↦ B t ψ)) :
    brownianSpectralRadius m hm B ψ ≤
      (m : ℝ) * Real.exp (processRunningMax B 1 ψ) := by
  have : NeZero m := ⟨by omega⟩
  have hpot_cont : Continuous (brownianPotential m hm B ψ) :=
    continuous_brownianPotential m hm hcont
  let fC : C(ShiftSpace m, ℝ) := ⟨brownianPotential m hm B ψ, hpot_cont⟩
  rw [brownianSpectralRadius_def, spectralRadiusOfCont_of_continuous hpot_cont]
  have hup (n : ℕ) :
      ‖ruelleOpC m fC ^ n‖ ≤ (1 : ℝ) * ((m : ℝ) * Real.exp (processRunningMax B 1 ψ)) ^ n := by
    rw [one_mul, norm_ruelleOpC_pow_eq_norm_iterate_one,
      ContinuousMap.norm_le _ (by positivity)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (ruelleOpC_iterate_one_nonneg m fC n x),
      ruelleOpC_iterate_apply]
    change (ruelleOp m fC)^[n] (fun _ ↦ 1) x ≤
      ((m : ℝ) * Real.exp (processRunningMax B 1 ψ)) ^ n
    rw [ruelleOp_iterate_eq_sftTransferOp, Dynamics.sftTransferOp_iterate_fullRel_eq_sum]
    have hterm_le (w : Fin n → Fin m) :
        Real.exp (birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))
          fC n (Dynamics.prependFull w x)) ≤
        (Real.exp (processRunningMax B 1 ψ)) ^ n := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [birkhoffSum]
      calc (∑ j ∈ Finset.range n,
            fC ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j]
              (Dynamics.prependFull w x)))
          ≤ ∑ _j ∈ Finset.range n, processRunningMax B 1 ψ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            change brownianPotential m hm B ψ _ ≤ processRunningMax B 1 ψ
            rw [brownianPotential_def]
            refine le_processRunningMax_of_mem_Icc hcont ⟨bot_le, ?_⟩
            exact Subtype.coe_le_coe.mp (by simpa using (baseExpand m hm _).2.2)
        _ = (n : ℝ) * processRunningMax B 1 ψ := by simp
    calc (∑ w : Fin n → Fin m,
          Real.exp (birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))
            fC n (Dynamics.prependFull w x)))
        ≤ ∑ _w : Fin n → Fin m, (Real.exp (processRunningMax B 1 ψ)) ^ n :=
          Finset.sum_le_sum fun w _ ↦ hterm_le w
      _ = ((m : ℝ) ^ n) * (Real.exp (processRunningMax B 1 ψ)) ^ n := by
          simp
      _ = ((m : ℝ) * Real.exp (processRunningMax B 1 ψ)) ^ n := (mul_pow _ _ _).symm
  exact gelfandRadius_le_of_bound (by positivity) hup

/-- Almost-sure upper bound $\lambda_B \le m \exp(M_1)$ (`2 ≤ m`). -/
theorem ae_brownianSpectralRadius_le_mul_exp_runningMax (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P, brownianSpectralRadius m hm B ψ ≤
      (m : ℝ) * Real.exp (processRunningMax B 1 ψ) :=
  hB.cont.mono fun _ hcont ↦ brownianSpectralRadius_le_mul_exp_runningMax_of_continuous m hm hcont

private lemma exists_brownian_runningMax_mgf_bound {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∃ B' : ℝ≥0 → Ψ → ℝ,
      (∀ t : ℝ≥0, Measurable (B' t)) ∧
      (∀ ψ : Ψ, Continuous (fun t : ℝ≥0 ↦ B' t ψ)) ∧
      (∀ᵐ ψ ∂P, ∀ t : ℝ≥0, B' t ψ = B t ψ) ∧
      Integrable (fun ψ ↦ Real.exp (processRunningMax B' 1 ψ)) P ∧
      ∫ ψ, Real.exp (processRunningMax B' 1 ψ) ∂P ≤ 2 * Real.exp (1 / 2) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B', hmeas', hcont', h0', hae⟩ := exists_measurable_continuous_brownianModification hB
  have hpre' : IsPreBrownianReal B' P :=
    hB.toIsPreBrownianReal.congr fun t ↦ hae.mono fun _ h ↦ (h t).symm
  have hfilt : TauCeti.Probability.IsFilteredPreBrownianReal
      (Filtration.natural B' fun t ↦ (hmeas' t).stronglyMeasurable) B' P :=
    hpre'.isFilteredPreBrownianReal_natural fun t ↦ (hmeas' t).stronglyMeasurable
  have hlawM := hfilt.hasLaw_processRunningMax_foldedNormalMeasure hcont' h0'
    (zero_lt_one : (0 : ℝ≥0) < 1)
  have hs1 : Real.sqrt ((1 : ℝ≥0) : ℝ) = 1 := by simp
  rw [hs1] at hlawM
  have hint_exp : Integrable (fun ψ ↦ Real.exp (processRunningMax B' 1 ψ)) P := by
    simpa only [one_mul] using hlawM.integrable_exp_mul_foldedNormalMeasure 1
  have hmgf := hlawM.mgf_foldedNormalMeasure zero_lt_one 1
  have hint_le : ∫ ψ, Real.exp (processRunningMax B' 1 ψ) ∂P ≤ 2 * Real.exp (1 / 2) := by
    have hmgf_eq : ∫ ψ, Real.exp (processRunningMax B' 1 ψ) ∂P =
        mgf (processRunningMax B' 1) P 1 := by
      simp [mgf]
    rw [hmgf_eq, hmgf]
    have hcdf : cdf (gaussianReal 0 1) 1 ≤ 1 := cdf_le_one (μ := gaussianReal 0 1) 1
    have hexp_pos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
    have hsimp :
        Real.exp ((0 : ℝ) * 1 + 1 ^ 2 * 1 ^ 2 / 2) * cdf (gaussianReal 0 1) ((0 : ℝ) / 1 + 1 * 1) +
          Real.exp (-((0 : ℝ) * 1) + 1 ^ 2 * 1 ^ 2 / 2) *
            cdf (gaussianReal 0 1) (-(0 : ℝ) / 1 + 1 * 1) =
        2 * Real.exp (1 / 2) * cdf (gaussianReal 0 1) 1 := by
      have harg1 : (0 : ℝ) * 1 + 1 ^ 2 * 1 ^ 2 / 2 = 1 / 2 := by norm_num
      have harg2 : -((0 : ℝ) * 1) + 1 ^ 2 * 1 ^ 2 / 2 = 1 / 2 := by norm_num
      have harg3 : (0 : ℝ) / 1 + 1 * 1 = 1 := by norm_num
      have harg4 : -(0 : ℝ) / 1 + 1 * 1 = 1 := by norm_num
      rw [harg1, harg2, harg3, harg4]
      ring
    rw [hsimp]
    nlinarith
  exact ⟨B', hmeas', hcont', hae, hint_exp, hint_le⟩

private lemma integrable_and_integral_exp_eval_one {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Integrable (fun ψ ↦ Real.exp (B 1 ψ)) P ∧
      ∫ ψ, Real.exp (B 1 ψ) ∂P = Real.exp (1 / 2) := by
  have hlaw1 : HasLaw (B 1) (gaussianReal 0 1) P := hB.hasLaw_eval 1
  have hint : Integrable (fun ψ ↦ Real.exp (B 1 ψ)) P := by
    simpa only [Function.comp_def, one_mul] using
      hlaw1.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  have hmgf := mgf_gaussianReal hlaw1 1
  have heq : ∫ ψ, Real.exp (B 1 ψ) ∂P = mgf (B 1) P 1 := by simp [mgf]
  refine ⟨hint, ?_⟩
  rw [heq, hmgf]
  congr 1
  norm_num

/-- The random spectral radius $\lambda_B$ has finite first moment
(`Integrable (brownianSpectralRadius m hm B) P`) for any Brownian motion `IsBrownianReal B P` and
$m \ge 2$. -/
theorem integrable_brownianSpectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Integrable (brownianSpectralRadius m hm B) P := by
  obtain ⟨B', _, hcont', hae, hint_exp, _⟩ := exists_brownian_runningMax_mgf_bound hB
  refine (hint_exp.const_mul (m : ℝ)).mono'
    (aemeasurable_brownianSpectralRadius m hm hB).aestronglyMeasurable ?_
  filter_upwards [hae] with ψ hψ
  rw [Real.norm_eq_abs, abs_of_nonneg (brownianSpectralRadius_nonneg m hm B ψ)]
  have hrad_eq : brownianSpectralRadius m hm B ψ = brownianSpectralRadius m hm B' ψ := by
    have hpot : brownianPotential m hm B ψ = brownianPotential m hm B' ψ :=
      funext fun x ↦ by rw [brownianPotential_def, brownianPotential_def, hψ]
    have hc1 : Continuous (brownianPotential m hm B' ψ) :=
      continuous_brownianPotential m hm (hcont' ψ)
    have hc0 : Continuous (brownianPotential m hm B ψ) := hpot ▸ hc1
    rw [brownianSpectralRadius_def, brownianSpectralRadius_def,
      spectralRadiusOfCont_of_continuous hc0, spectralRadiusOfCont_of_continuous hc1]
    congr 2; ext x; exact congrFun hpot x
  rw [hrad_eq]
  exact brownianSpectralRadius_le_mul_exp_runningMax_of_continuous m hm (hcont' ψ)

/-- Binary specialization (`m = 2`) of `integrable_brownianSpectralRadius`. -/
theorem integrable_binaryBrownianSpectralRadius {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Integrable (binaryBrownianSpectralRadius B) P := by
  have heq : binaryBrownianSpectralRadius B = brownianSpectralRadius 2 (by norm_num) B :=
    funext fun ψ ↦ binaryBrownianSpectralRadius_def B ψ
  rw [heq]
  exact integrable_brownianSpectralRadius 2 (by norm_num) hB

/-- Reflection-principle bounds on the expected main eigenvalue: for every $m \ge 2$ and
`IsBrownianReal B P`, $\exp(1/2) \le \mathbb{E}[\lambda_B] \le 2 m \exp(1/2)$. -/
theorem expected_brownianSpectralRadius_bounds (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Real.exp (1 / 2) ≤ ∫ ψ, brownianSpectralRadius m hm B ψ ∂P ∧
      ∫ ψ, brownianSpectralRadius m hm B ψ ∂P ≤ 2 * (m : ℝ) * Real.exp (1 / 2) := by
  have hint_rad : Integrable (brownianSpectralRadius m hm B) P :=
    integrable_brownianSpectralRadius m hm hB
  obtain ⟨hint_B1, heq_B1⟩ := integrable_and_integral_exp_eval_one hB
  obtain ⟨B', _, hcont', hae, hint_exp, hint_le⟩ := exists_brownian_runningMax_mgf_bound hB
  refine ⟨?_, ?_⟩
  · rw [← heq_B1]
    exact integral_mono_ae hint_B1 hint_rad (ae_exp_eval_one_le_brownianSpectralRadius m hm hB)
  · have hae_le : ∀ᵐ ψ ∂P,
        brownianSpectralRadius m hm B ψ ≤ (m : ℝ) * Real.exp (processRunningMax B' 1 ψ) := by
      filter_upwards [hae] with ψ hψ
      have hpot : brownianPotential m hm B ψ = brownianPotential m hm B' ψ :=
        funext fun x ↦ by rw [brownianPotential_def, brownianPotential_def, hψ]
      have hc1 : Continuous (brownianPotential m hm B' ψ) :=
        continuous_brownianPotential m hm (hcont' ψ)
      have hc0 : Continuous (brownianPotential m hm B ψ) := hpot ▸ hc1
      have hrad_eq : brownianSpectralRadius m hm B ψ = brownianSpectralRadius m hm B' ψ := by
        rw [brownianSpectralRadius_def, brownianSpectralRadius_def,
          spectralRadiusOfCont_of_continuous hc0, spectralRadiusOfCont_of_continuous hc1]
        congr 2; ext x; exact congrFun hpot x
      rw [hrad_eq]
      exact brownianSpectralRadius_le_mul_exp_runningMax_of_continuous m hm (hcont' ψ)
    calc ∫ ψ, brownianSpectralRadius m hm B ψ ∂P
        ≤ ∫ ψ, (m : ℝ) * Real.exp (processRunningMax B' 1 ψ) ∂P :=
          integral_mono_ae hint_rad (hint_exp.const_mul (m : ℝ)) hae_le
      _ = (m : ℝ) * ∫ ψ, Real.exp (processRunningMax B' 1 ψ) ∂P := integral_const_mul _ _
      _ ≤ (m : ℝ) * (2 * Real.exp (1 / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg m)
      _ = 2 * (m : ℝ) * Real.exp (1 / 2) := by ring

/-- Binary expected main eigenvalue bounds (`m = 2`):
$\exp(1/2) \le \mathbb{E}[\lambda_B] \le 4 \exp(1/2)$. -/
theorem expected_binaryBrownianSpectralRadius_bounds {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Real.exp (1 / 2) ≤ ∫ ψ, binaryBrownianSpectralRadius B ψ ∂P ∧
      ∫ ψ, binaryBrownianSpectralRadius B ψ ∂P ≤ 4 * Real.exp (1 / 2) := by
  obtain ⟨hlo, hhi⟩ := expected_brownianSpectralRadius_bounds 2 (by norm_num) hB
  have heq : binaryBrownianSpectralRadius B = brownianSpectralRadius 2 (by norm_num) B :=
    funext fun ψ ↦ binaryBrownianSpectralRadius_def B ψ
  rw [heq]
  exact ⟨hlo, by linarith [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]⟩

end ExpectedEigenvalueBounds

/-! ### 2. Quenched Topological Pressure & Jensen Bounds (Section 6) -/

section QuenchedPressure

/-- Almost surely, $\lambda_B > 1$ and $\log \lambda_B > 0$ (`2 ≤ m`). -/
theorem ae_one_lt_brownianSpectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P, 1 < brownianSpectralRadius m hm B ψ ∧
      0 < Real.log (brownianSpectralRadius m hm B ψ) := by
  have : NeZero m := ⟨by omega⟩
  filter_upwards [ae_brownianSpectralRadius_ratio_eq m hm hB,
    ae_eigenProcess_spec m hm hB] with ψ hrat ⟨_, hpos, _⟩
  have h1_mem : (1 : Fin m) ∈ Finset.univ.erase (0 : Fin m) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h10
    have hval := congrArg Fin.val h10
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
    omega
  have hsum_pos : 0 < ∑ a ∈ Finset.univ.erase (0 : Fin m),
      Real.exp (B (((a : ℕ) : ℝ≥0) / m) ψ) *
        (eigenProcess m hm B (branchUnitInterval m hm a 0) ψ /
          eigenProcess m hm B 0 ψ) := by
    refine lt_of_lt_of_le
      (mul_pos (Real.exp_pos _) (div_pos (hpos _) (hpos 0)))
      (Finset.single_le_sum (fun a _ ↦ mul_nonneg (Real.exp_pos _).le
        (div_nonneg (hpos _).le (hpos 0).le)) h1_mem)
  have hlt1 : 1 < brownianSpectralRadius m hm B ψ := by linarith
  exact ⟨hlt1, Real.log_pos hlt1⟩

/-- Deterministic Ruelle–Gibbs pressure and variational formula for any $\gamma$-Hölder potential
`f : ShiftSpace m → ℝ` (`γ > 0`, `m ≥ 2`):
$\log \lambda_f = P(f) = \sup_{\mu \in \mathscr{P}_\sigma} (h(\mu) + \int f\,d\mu)$ and
$\lim_{n \to \infty} n^{-1} \log \mathscr{L}_f^n(1)(\sigma^n(x)) = \log \lambda_f$ for every
$x \in \Omega_m$. -/
theorem log_spectralRadius_eq_pressure_of_isHolder {m : ℕ} (hm : 2 ≤ m) {γ : ℝ}
    {f : ShiftSpace m → ℝ} (hf : IsHolderOnShift m γ f) :
    let lam := gelfandRadius (ruelleOpC m ⟨f, hf.continuous⟩)
    Real.log lam = Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m)) f ∧
      Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m)) f =
        sSup {r : ℝ | ∃ μ : Measure (ShiftSpace m),
          IsProbabilityMeasure μ ∧ MeasurePreserving (shiftMap m) μ μ ∧
            r = (MeasureTheory.kolmogorovSinaiEntropy (shiftMap m) μ).toReal +
              ∫ x, f x ∂μ} ∧
      (∀ x : ShiftSpace m,
        Tendsto (fun n : ℕ ↦
            (n : ℝ)⁻¹ * Real.log ((ruelleOp m f)^[n] (fun _ ↦ 1) ((shiftMap m)^[n] x)))
          atTop (𝓝 (Real.log lam))) := by
  have : NeZero m := ⟨by omega⟩
  have hγ0 : 0 < γ := hf.1
  let ρ : ℝ := (2 : ℝ) ^ (-γ)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two (-γ)
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hprim := Dynamics.isPrimitive_transitionMatrix_fullRel (A := Fin m)
  obtain ⟨lam₀, h₀, m_eig, ν, νHat, hRG⟩ :=
    Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hf.isOneSidedHolder
  have hh₀_hold : IsHolderOnShift m γ h₀ :=
    (isHolderOnShift_iff_isOneSidedHolder hγ0).mpr hRG.isOneSidedHolder_eigenfunc
  let hC : C(ShiftSpace m, ℝ) := ⟨h₀, hh₀_hold.continuous⟩
  let fC : C(ShiftSpace m, ℝ) := ⟨f, hf.continuous⟩
  have heigC : ruelleOpC m fC hC = lam₀ • hC :=
    ContinuousMap.ext fun x ↦ by
      rw [ruelleOpC_apply, ContinuousMap.coe_mk, ContinuousMap.coe_mk, ruelleOp_eq_sftTransferOp,
        ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
      exact hRG.sftTransferOp_eigenfunc x
  have hrad : gelfandRadius (ruelleOpC m fC) = lam₀ :=
    gelfandRadius_ruelleOpC_eq_of_eig m hRG.eigval_pos hRG.eigenfunc_pos heigC
  have hpress : Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m)) f = Real.log lam₀ :=
    hRG.sftTopologicalPressure_eq_log_eigval
  have hvar := Dynamics.sftTopologicalPressure_eq_sSup_measureFreeEnergy hprim hρ0 hρ1
    hf.isOneSidedHolder
  have hset_eq :
      {r : ℝ | ∃ μ : Measure (ShiftSpace m),
        IsProbabilityMeasure μ ∧
          MeasurePreserving (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m))) μ μ ∧
          r = Dynamics.measureFreeEnergy
            (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m))) f μ} =
      {r : ℝ | ∃ μ : Measure (ShiftSpace m),
        IsProbabilityMeasure μ ∧ MeasurePreserving (shiftMap m) μ μ ∧
          r = (MeasureTheory.kolmogorovSinaiEntropy (shiftMap m) μ).toReal + ∫ x, f x ∂μ} := by
    ext r
    simp only [Set.mem_ofPred_eq, Dynamics.measureFreeEnergy_def]
    rfl
  refine ⟨by rw [hrad, hpress], by rw [hvar, hset_eq], fun x ↦ ?_⟩
  rw [hrad]
  have hne : (Set.univ : Set (ShiftSpace m)).Nonempty := ⟨constZero m, mem_univ _⟩
  obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hC.continuous.continuousOn
  let c₀ := hC x₀
  have hc₀ : 0 < c₀ := hRG.eigenfunc_pos x₀
  let M := ‖hC‖
  have hM : 0 < M := hc₀.trans_le (hC.apply_le_norm x₀)
  have hLn_h (n : ℕ) : (ruelleOpC m fC)^[n] hC = (lam₀ ^ n) • hC := by
    induction n with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, heigC, smul_smul, pow_succ]
  have hmono {φ₁ φ₂ : C(ShiftSpace m, ℝ)} (h : ∀ z, φ₁ z ≤ φ₂ z) (n : ℕ) (z : ShiftSpace m) :
      (ruelleOpC m fC)^[n] φ₁ z ≤ (ruelleOpC m fC)^[n] φ₂ z := by
    induction n generalizing z with
    | zero => exact h z
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ruelleOpC_apply,
        ruelleOpC_apply, ruelleOp_def, ruelleOp_def]
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le
  have hsmul (c : ℝ) (φ : C(ShiftSpace m, ℝ)) (n : ℕ) :
      (ruelleOpC m fC)^[n] (c • φ) = c • (ruelleOpC m fC)^[n] φ := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
  have hbds (n : ℕ) (y : ShiftSpace m) :
      (c₀ / M) * lam₀ ^ n ≤ (ruelleOp m f)^[n] (fun _ ↦ 1) y ∧
        (ruelleOp m f)^[n] (fun _ ↦ 1) y ≤ (M / c₀) * lam₀ ^ n := by
    have heq1 : (ruelleOp m f)^[n] (fun _ ↦ 1) y = (ruelleOpC m fC)^[n] 1 y :=
      (ruelleOpC_iterate_apply m fC 1 n y).symm
    rw [heq1]
    refine ⟨?_, ?_⟩
    · have hm1 := hmono (φ₁ := M⁻¹ • hC) (φ₂ := 1) (fun z ↦ by
        rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply, inv_mul_eq_div,
          div_le_one hM]
        exact hC.apply_le_norm z) n y
      rw [hsmul, hLn_h n, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.smul_apply,
        smul_eq_mul] at hm1
      have hlo : (c₀ / M) * lam₀ ^ n ≤ M⁻¹ * (lam₀ ^ n * hC y) := by
        calc (c₀ / M) * lam₀ ^ n = M⁻¹ * (lam₀ ^ n * c₀) := by ring
          _ ≤ M⁻¹ * (lam₀ ^ n * hC y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin (mem_univ y))
              (pow_nonneg hRG.eigval_pos.le n)) (inv_nonneg.mpr hM.le)
      exact hlo.trans hm1
    · have hm2 := hmono (φ₁ := 1) (φ₂ := c₀⁻¹ • hC) (fun z ↦ by
        rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply, inv_mul_eq_div,
          one_le_div hc₀]
        exact hmin (mem_univ z)) n y
      rw [hsmul, hLn_h n, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.smul_apply,
        smul_eq_mul] at hm2
      calc (ruelleOpC m fC)^[n] 1 y ≤ c₀⁻¹ * (lam₀ ^ n * hC y) := hm2
        _ ≤ c₀⁻¹ * (lam₀ ^ n * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC.apply_le_norm y)
            (pow_nonneg hRG.eigval_pos.le n)) (inv_nonneg.mpr hc₀.le)
        _ = (M / c₀) * lam₀ ^ n := by ring
  have htend_const (c : ℝ) :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * c + Real.log lam₀) atTop (𝓝 (Real.log lam₀)) := by
    simpa [zero_mul, zero_add] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const c |>.add_const
        (Real.log lam₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (htend_const (Real.log (c₀ / M))) (htend_const (Real.log (M / c₀))) ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    obtain ⟨hlo, _⟩ := hbds n ((shiftMap m)^[n] x)
    have hpos_lo : 0 < (c₀ / M) * lam₀ ^ n :=
      mul_pos (div_pos hc₀ hM) (pow_pos hRG.eigval_pos n)
    have hlog := Real.log_le_log hpos_lo hlo
    rw [Real.log_mul (div_pos hc₀ hM).ne' (pow_pos hRG.eigval_pos n).ne', Real.log_pow] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
  · filter_upwards [eventually_ne_atTop 0] with n hn
    obtain ⟨hlo, hhi⟩ := hbds n ((shiftMap m)^[n] x)
    have hpos_val : 0 < (ruelleOp m f)^[n] (fun _ ↦ 1) ((shiftMap m)^[n] x) :=
      lt_of_lt_of_le (mul_pos (div_pos hc₀ hM) (pow_pos hRG.eigval_pos n)) hlo
    have hlog := Real.log_le_log hpos_val hhi
    rw [Real.log_mul (div_pos hM hc₀).ne' (pow_pos hRG.eigval_pos n).ne', Real.log_pow] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul

/-- Almost-sure variational principle and pressure identity (`2 ≤ m`):
$\log \lambda_B = P(B_{t_m(\cdot)}) =
\sup_{\mu \in \mathscr{P}_\sigma(\Omega_m)} \{h(\mu) + \int_{\Omega_m} B_{t_m(\cdot)}\,d\mu\}$. -/
theorem ae_log_brownianSpectralRadius_eq_pressure (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P,
      Real.log (brownianSpectralRadius m hm B ψ) =
        Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m))
          (brownianPotential m hm B ψ) ∧
      Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m))
          (brownianPotential m hm B ψ) =
        sSup {r : ℝ | ∃ μ : Measure (ShiftSpace m),
          IsProbabilityMeasure μ ∧ MeasurePreserving (shiftMap m) μ μ ∧
            r = (MeasureTheory.kolmogorovSinaiEntropy (shiftMap m) μ).toReal +
              ∫ x, brownianPotential m hm B ψ x ∂μ} := by
  filter_upwards [ae_isHolderOnShift_brownianPotential m hm hB (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with ψ hψ
  obtain ⟨hlog, hvar, _⟩ := log_spectralRadius_eq_pressure_of_isHolder hm hψ
  rw [brownianSpectralRadius_def, spectralRadiusOfCont_of_continuous hψ.continuous]
  exact ⟨hlog, hvar⟩

/-- Almost-sure transfer-operator pressure limit (`2 ≤ m`): for every $x \in \Omega_m$,
$\lim_{n \to \infty} n^{-1} \log \mathscr{L}^n_{B_{t_m(\cdot)}}(1)(\sigma^n(x)) =
\log \lambda_B$. -/
theorem ae_tendsto_inv_mul_log_ruelleOp_iterate (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P, ∀ x : ShiftSpace m,
      Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ * Real.log ((ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1)
            ((shiftMap m)^[n] x)))
        atTop (𝓝 (Real.log (brownianSpectralRadius m hm B ψ))) := by
  filter_upwards [ae_isHolderOnShift_brownianPotential m hm hB (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with ψ hψ x
  obtain ⟨_, _, htend⟩ := log_spectralRadius_eq_pressure_of_isHolder hm hψ
  rw [brownianSpectralRadius_def, spectralRadiusOfCont_of_continuous hψ.continuous]
  exact htend x

/-- Integrability of $\log \lambda_B$ with respect to `P` (`2 ≤ m`). -/
theorem integrable_log_brownianSpectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Integrable (fun ψ ↦ Real.log (brownianSpectralRadius m hm B ψ)) P := by
  refine (integrable_brownianSpectralRadius m hm hB).mono'
    (Real.measurable_log.comp_aemeasurable
      (aemeasurable_brownianSpectralRadius m hm hB)).aestronglyMeasurable ?_
  filter_upwards [ae_one_lt_brownianSpectralRadius m hm hB] with ψ ⟨hlt1, hlog_pos⟩
  rw [Real.norm_eq_abs, abs_of_pos hlog_pos]
  have hle := Real.log_le_sub_one_of_pos (zero_lt_one.trans hlt1)
  linarith

/-- Integrability of the random topological pressure $P(B_{t_m(\cdot)})$ (`2 ≤ m`). -/
theorem integrable_sftTopologicalPressure_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    Integrable (fun ψ ↦
      Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m))
        (brownianPotential m hm B ψ)) P :=
  (integrable_log_brownianSpectralRadius m hm hB).congr
    ((ae_log_brownianSpectralRadius_eq_pressure m hm hB).mono fun _ h ↦ h.1)

/-- Quenched topological pressure
$P^{\mathrm{quenched}}(B_{t_m(\cdot)}) = \mathbb{E}[P(B_{t_m(\cdot)})]$ (`2 ≤ m`). -/
noncomputable def quenchedPressure (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    (P : Measure Ψ) (B : ℝ≥0 → Ψ → ℝ) : ℝ :=
  ∫ ψ, Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m))
    (brownianPotential m hm B ψ) ∂P

lemma quenchedPressure_def (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    (P : Measure Ψ) (B : ℝ≥0 → Ψ → ℝ) :
    quenchedPressure m hm P B =
      ∫ ψ, Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin m))
        (brownianPotential m hm B ψ) ∂P := by
  rw [quenchedPressure]

/-- Binary quenched topological pressure (`m = 2`). -/
noncomputable def binaryQuenchedPressure {Ψ : Type*} [MeasurableSpace Ψ]
    (P : Measure Ψ) (B : ℝ≥0 → Ψ → ℝ) : ℝ :=
  quenchedPressure 2 (by norm_num) P B

lemma binaryQuenchedPressure_def {Ψ : Type*} [MeasurableSpace Ψ]
    (P : Measure Ψ) (B : ℝ≥0 → Ψ → ℝ) :
    binaryQuenchedPressure P B = quenchedPressure 2 (by norm_num) P B := by
  rw [binaryQuenchedPressure]

/-- Variational and spectral-radius integral identities for the quenched pressure (`2 ≤ m`):
$P^{\mathrm{quenched}}(B_{t_m(\cdot)}) = \mathbb{E}[\log \lambda_B] =
\mathbb{E}[\sup_{\mu \in \mathscr{P}_\sigma(\Omega_m)} \{h(\mu) + \int B_{t_m(\cdot)}\,d\mu\}]$. -/
theorem quenchedPressure_eq_integral_log_spectralRadius (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    quenchedPressure m hm P B = ∫ ψ, Real.log (brownianSpectralRadius m hm B ψ) ∂P ∧
      quenchedPressure m hm P B =
        ∫ ψ, sSup {r : ℝ | ∃ μ : Measure (ShiftSpace m),
          IsProbabilityMeasure μ ∧ MeasurePreserving (shiftMap m) μ μ ∧
            r = (MeasureTheory.kolmogorovSinaiEntropy (shiftMap m) μ).toReal +
              ∫ x, brownianPotential m hm B ψ x ∂μ} ∂P := by
  rw [quenchedPressure_def]
  have hae := ae_log_brownianSpectralRadius_eq_pressure m hm hB
  exact ⟨integral_congr_ae (hae.mono fun _ h ↦ h.1.symm),
    integral_congr_ae (hae.mono fun _ h ↦ h.2)⟩

/-- Transfer-operator limit representation of the quenched pressure (`2 ≤ m`): for every
$x \in \Omega_m$,
$P^{\mathrm{quenched}}(B_{t_m(\cdot)}) = \mathbb{E}[\lim_{n \to \infty} n^{-1}
\log \mathscr{L}^n_{B_{t_m(\cdot)}}(1)(\sigma^n(x))]$. -/
theorem quenchedPressure_eq_integral_limit_transferOp (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P)
    (x : ShiftSpace m) :
    quenchedPressure m hm P B =
      ∫ ψ, limUnder atTop (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log ((ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1)
          ((shiftMap m)^[n] x))) ∂P := by
  rw [(quenchedPressure_eq_integral_log_spectralRadius m hm hB).1]
  refine integral_congr_ae ?_
  filter_upwards [ae_tendsto_inv_mul_log_ruelleOp_iterate m hm hB] with ψ hψ
  exact (hψ x).limUnder_eq.symm

/-- Strict positivity $0 < P^{\mathrm{quenched}}(B_{t_m(\cdot)})$. -/
theorem quenchedPressure_pos (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    0 < quenchedPressure m hm P B := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [(quenchedPressure_eq_integral_log_spectralRadius m hm hB).1]
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_one_lt_brownianSpectralRadius m hm hB).mono fun _ h ↦ h.2.le)
    (integrable_log_brownianSpectralRadius m hm hB)).mpr ?_
  have hae : ∀ᵐ ψ ∂P, ψ ∈ Function.support
      (fun ψ ↦ Real.log (brownianSpectralRadius m hm B ψ)) :=
    (ae_one_lt_brownianSpectralRadius m hm hB).mono fun _ h ↦ h.2.ne'
  have hcompl : P (Function.support
      (fun ψ ↦ Real.log (brownianSpectralRadius m hm B ψ)))ᶜ = 0 :=
    ae_iff.mp hae
  have huniv : P Set.univ ≤
      P (Function.support (fun ψ ↦ Real.log (brownianSpectralRadius m hm B ψ))) +
        P (Function.support (fun ψ ↦ Real.log (brownianSpectralRadius m hm B ψ)))ᶜ := by
    rw [← Set.union_compl_self
      (Function.support fun ψ ↦ Real.log (brownianSpectralRadius m hm B ψ))]
    exact measure_union_le _ _
  rw [measure_univ, hcompl, add_zero] at huniv
  exact zero_lt_one.trans_le huniv

/-- Binary strict positivity $0 < P^{\mathrm{quenched}}(B_{t(\cdot)})$. -/
theorem binaryQuenchedPressure_pos {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    0 < binaryQuenchedPressure P B := by
  rw [binaryQuenchedPressure_def]
  exact quenchedPressure_pos 2 (by norm_num) hB

/-- Jensen bounds on the quenched topological pressure (`2 ≤ m`):
$0 \le P^{\mathrm{quenched}}(B_{t_m(\cdot)}) = \mathbb{E}[\log \lambda_B] \le
\log \mathbb{E}[\lambda_B] \le \log(2m) + 1/2$. -/
theorem quenchedPressure_bounds (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    0 ≤ quenchedPressure m hm P B ∧
      quenchedPressure m hm P B = ∫ ψ, Real.log (brownianSpectralRadius m hm B ψ) ∂P ∧
      quenchedPressure m hm P B ≤ Real.log (∫ ψ, brownianSpectralRadius m hm B ψ ∂P) ∧
      Real.log (∫ ψ, brownianSpectralRadius m hm B ψ ∂P) ≤
        Real.log (2 * (m : ℝ)) + 1 / 2 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hpos := quenchedPressure_pos m hm hB
  have heq := (quenchedPressure_eq_integral_log_spectralRadius m hm hB).1
  obtain ⟨hexp_lo, hexp_hi⟩ := expected_brownianSpectralRadius_bounds m hm hB
  have hint_log := integrable_log_brownianSpectralRadius m hm hB
  have hint_rad := integrable_brownianSpectralRadius m hm hB
  have hae_exp : (fun ψ ↦ Real.exp (Real.log (brownianSpectralRadius m hm B ψ))) =ᵐ[P]
      brownianSpectralRadius m hm B := by
    filter_upwards [ae_one_lt_brownianSpectralRadius m hm hB] with ψ ⟨hlt1, _⟩
    exact Real.exp_log (zero_lt_one.trans hlt1)
  have hint_comp :
      Integrable (Real.exp ∘ fun ψ ↦ Real.log (brownianSpectralRadius m hm B ψ)) P :=
    hint_rad.congr hae_exp.symm
  have hjensen_exp :
      Real.exp (∫ ψ, Real.log (brownianSpectralRadius m hm B ψ) ∂P) ≤
        ∫ ψ, brownianSpectralRadius m hm B ψ ∂P := by
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ mem_univ _) hint_log hint_comp
    exact hj.trans_eq (integral_congr_ae hae_exp)
  have hint_pos : 0 < ∫ ψ, brownianSpectralRadius m hm B ψ ∂P :=
    lt_of_lt_of_le (Real.exp_pos _) hexp_lo
  have hjensen :
      quenchedPressure m hm P B ≤ Real.log (∫ ψ, brownianSpectralRadius m hm B ψ ∂P) := by
    rw [heq, ← Real.log_exp (∫ ψ, Real.log (brownianSpectralRadius m hm B ψ) ∂P)]
    exact Real.log_le_log (Real.exp_pos _) hjensen_exp
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hlog_hi :
      Real.log (∫ ψ, brownianSpectralRadius m hm B ψ ∂P) ≤
        Real.log (2 * (m : ℝ)) + 1 / 2 := by
    calc Real.log (∫ ψ, brownianSpectralRadius m hm B ψ ∂P)
        ≤ Real.log (2 * (m : ℝ) * Real.exp (1 / 2)) := Real.log_le_log hint_pos hexp_hi
      _ = Real.log (2 * (m : ℝ)) + Real.log (Real.exp (1 / 2)) :=
          Real.log_mul hm_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log (2 * (m : ℝ)) + 1 / 2 := by rw [Real.log_exp]
  exact ⟨hpos.le, heq, hjensen, hlog_hi⟩

/-- Binary quenched topological pressure bounds (`m = 2`):
$0 \le P^{\mathrm{quenched}}(B_{t(\cdot)}) = \mathbb{E}[\log \lambda_B] \le
\log \mathbb{E}[\lambda_B] \le \log 4 + 1/2$. -/
theorem binaryQuenchedPressure_bounds {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    0 ≤ binaryQuenchedPressure P B ∧
      binaryQuenchedPressure P B = ∫ ψ, Real.log (binaryBrownianSpectralRadius B ψ) ∂P ∧
      binaryQuenchedPressure P B ≤ Real.log (∫ ψ, binaryBrownianSpectralRadius B ψ ∂P) ∧
      Real.log (∫ ψ, binaryBrownianSpectralRadius B ψ ∂P) ≤ Real.log 4 + 1 / 2 := by
  obtain ⟨h0, heq, hj, hhi⟩ := quenchedPressure_bounds 2 (by norm_num) hB
  have hrad : binaryBrownianSpectralRadius B = brownianSpectralRadius 2 (by norm_num) B :=
    funext fun ψ ↦ binaryBrownianSpectralRadius_def B ψ
  rw [binaryQuenchedPressure_def, hrad]
  have h24 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
  rw [h24] at hhi
  exact ⟨h0, heq, hj, hhi⟩

end QuenchedPressure

/-! ### 3. Domain-Authentic Joint Non-Vacuity Witness on Standard Brownian Motion -/

section ConcreteWitness

/-- Joint instantiation of the Skorokhod Banach isometry, absence of phase transition, stochastic
functional equation, expected main eigenvalue bounds, and quenched pressure bounds on the concrete
probability space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` carrying standard Brownian motion
`gluedWienerProcess` (for both `m = 2` and all $m \ge 2$). -/
theorem exists_gluedWiener_brownianRuelle_witness :
    IsProbabilityMeasure stdWienerInfinitePi ∧
    IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
    Nonempty (BinarySkorokhodAmbiguity ≃ₗᵢ[ℝ] C(BinaryShiftSpace, ℝ)) ∧
    DoesNotPresentPhaseTransition 2 stdWienerInfinitePi
      (binaryBrownianPotential gluedWienerProcess) ∧
    Integrable (binaryBrownianSpectralRadius gluedWienerProcess) stdWienerInfinitePi ∧
    Real.exp (1 / 2) ≤ ∫ ω, binaryBrownianSpectralRadius gluedWienerProcess ω
      ∂stdWienerInfinitePi ∧
    ∫ ω, binaryBrownianSpectralRadius gluedWienerProcess ω ∂stdWienerInfinitePi ≤
      4 * Real.exp (1 / 2) ∧
    0 < binaryQuenchedPressure stdWienerInfinitePi gluedWienerProcess ∧
    binaryQuenchedPressure stdWienerInfinitePi gluedWienerProcess ≤
      Real.log 4 + 1 / 2 ∧
    (∀ᵐ ω ∂stdWienerInfinitePi,
      binaryBrownianSpectralRadius gluedWienerProcess ω =
        1 + Real.exp (gluedWienerProcess (1 / 2) ω) *
          (binaryEigenProcess gluedWienerProcess ⟨1 / 2, by norm_num, by norm_num⟩ ω /
            binaryEigenProcess gluedWienerProcess 0 ω)) ∧
    (∀ (m : ℕ) (hm : 2 ≤ m),
      DoesNotPresentPhaseTransition m stdWienerInfinitePi
        (brownianPotential m hm gluedWienerProcess) ∧
      Real.exp (1 / 2) ≤ ∫ ω, brownianSpectralRadius m hm gluedWienerProcess ω
        ∂stdWienerInfinitePi ∧
      ∫ ω, brownianSpectralRadius m hm gluedWienerProcess ω ∂stdWienerInfinitePi ≤
        2 * (m : ℝ) * Real.exp (1 / 2) ∧
      0 < quenchedPressure m hm stdWienerInfinitePi gluedWienerProcess ∧
      quenchedPressure m hm stdWienerInfinitePi gluedWienerProcess ≤
        Real.log (2 * (m : ℝ)) + 1 / 2) := by
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  obtain ⟨hexp_lo, hexp_hi⟩ := expected_binaryBrownianSpectralRadius_bounds hB
  obtain ⟨_, _, hj2, hlog2⟩ := binaryQuenchedPressure_bounds hB
  refine ⟨inferInstance, hB, ⟨binaryThetaLinearIsometryEquiv⟩,
    doesNotPresentPhaseTransition_binaryBrownianPotential hB,
    integrable_binaryBrownianSpectralRadius hB,
    hexp_lo, hexp_hi,
    binaryQuenchedPressure_pos hB,
    hj2.trans hlog2,
    ae_binaryBrownianSpectralRadius_ratio_eq hB,
    fun m hm ↦ ?_⟩
  obtain ⟨hlo_m, hhi_m⟩ := expected_brownianSpectralRadius_bounds m hm hB
  obtain ⟨_, _, hj_m, hlog_m⟩ := quenchedPressure_bounds m hm hB
  exact ⟨doesNotPresentPhaseTransition_brownianPotential m hm hB,
    hlo_m, hhi_m, quenchedPressure_pos m hm hB, hj_m.trans hlog_m⟩

end ConcreteWitness

end Papers.arxiv_1603_00857
