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

public import Papers.arxiv_1603_00857.ShiftMetricAndRPF
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Random Spectral Radius Measurability, Dual Ruelle Operator, and Eigenfunction Limits

Section 2 general machinery for continuous random potentials on `ShiftSpace m` (`1 ≤ m`) in
Chiarini–Cioletti (`arXiv:1603.00857v1`): measurability of the random spectral radius
(`spectralRadiusOfCont`) via Gelfand's formula and the countable dense sequence `denseSeq`, the
Riesz–Markov dual Ruelle operator `ruelleDualOp` on signed Radon measures, Tychonoff–Schauder
existence of a dual eigenprobability measure (`ruelleDualMap`), uniform distortion proof identifying
every dual eigenprobability eigenvalue with `gelfandRadius (ruelleOpC m f)`, and the canonical
eigenfunction limit `eigenfunctionLimit`.

## Main declarations

- `spectralRadiusOfCont`, `aemeasurable_spectralRadiusOfCont_of_isContinuousRandomPotential`,
  `measurable_spectralRadiusOfCont_of_isContinuousRandomPotential`,
  `measurable_spectralRadiusOfCont_of_continuous`: measurability of the random spectral radius for
  general continuous random potentials (Section 2, ll. 357–393 and 483–491).
- `ruelleDualOp`, `ruelleDualOp_duality`, `ruelleDualOp_nonneg`, `ruelleDualMap`,
  `continuous_ruelleDualMap`, `exists_dualEigenmeasure_of_continuous`,
  `dualEigenvalue_eq_gelfandRadius_of_continuous`: Riesz–Markov dual operator, duality equation
  (Eq. (2)), Tychonoff–Schauder fixed point, and eigenvalue identification (ll. 436–482).
- `eigenfunctionLimit`, `eigenfunctionLimit_spec_of_isHolder`,
  `aemeasurable_eigenfunctionLimit_of_ae_isHolder`,
  `measurable_eigenfunctionLimit_of_ae_isHolder`: canonical Perron–Frobenius eigenfunction limit
  and its measurability (ll. 425–433).

## Source correspondence

- `ruellebrownian.tex` (`arXiv:1603.00857v1`), Section 2 (ll. 357–393, 425–491) and Section 7
  (ll. 1001–1008).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1603_00857

open scoped Papers.arxiv_1603_00857

/-! ### 1. Random Spectral Radius and Measurability (Gelfand Formula) -/

section SpectralRadiusMeasurability

/-- Spectral radius of `ruelleOpC m ⟨X ψ, h⟩` when `X ψ` is continuous, and `0` otherwise. -/
noncomputable def spectralRadiusOfCont (m : ℕ) {Ψ : Type*} (X : Ψ → ShiftSpace m → ℝ)
    (ψ : Ψ) : ℝ := by
  classical exact if h : Continuous (X ψ) then gelfandRadius (ruelleOpC m ⟨X ψ, h⟩) else 0

lemma spectralRadiusOfCont_def (m : ℕ) {Ψ : Type*} (X : Ψ → ShiftSpace m → ℝ) (ψ : Ψ) :
    spectralRadiusOfCont m X ψ =
      (by classical exact if h : Continuous (X ψ) then gelfandRadius (ruelleOpC m ⟨X ψ, h⟩)
        else 0) := by
  rw [spectralRadiusOfCont]

lemma spectralRadiusOfCont_of_continuous {m : ℕ} {Ψ : Type*} {X : Ψ → ShiftSpace m → ℝ}
    {ψ : Ψ} (h : Continuous (X ψ)) :
    spectralRadiusOfCont m X ψ = gelfandRadius (ruelleOpC m ⟨X ψ, h⟩) := by
  classical rw [spectralRadiusOfCont_def, dite_eq_left]

lemma spectralRadiusOfCont_nonneg (m : ℕ) {Ψ : Type*} (X : Ψ → ShiftSpace m → ℝ) (ψ : Ψ) :
    0 ≤ spectralRadiusOfCont m X ψ := by
  classical
  rw [spectralRadiusOfCont_def]
  split_ifs with h
  · exact gelfandRadius_nonneg _
  · exact le_rfl

/-- `spectralRadiusOfCont m X ψ` agrees with any strictly positive continuous eigenpair eigenvalue
of `ruelleOpC m`. -/
theorem spectralRadiusOfCont_eq_of_eig {m : ℕ} [NeZero m] {Ψ : Type*}
    {X : Ψ → ShiftSpace m → ℝ} {ψ : Ψ} (hcont : Continuous (X ψ))
    {φ : C(ShiftSpace m, ℝ)} {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x, 0 < φ x)
    (heig : ruelleOpC m ⟨X ψ, hcont⟩ φ = lam • φ) :
    spectralRadiusOfCont m X ψ = lam := by
  rw [spectralRadiusOfCont_of_continuous hcont]
  exact gelfandRadius_ruelleOpC_eq_of_eig m hlam hpos heig

private lemma ruelleOpC_iterate_abs_le' {m : ℕ} (f φ : C(ShiftSpace m, ℝ)) (n : ℕ)
    (x : ShiftSpace m) : |(ruelleOpC m f)^[n] φ x| ≤ ‖φ‖ * (ruelleOpC m f)^[n] 1 x := by
  induction n generalizing x with
  | zero => simpa using φ.norm_coe_le_norm x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ruelleOpC_apply,
      ruelleOpC_apply, ruelleOp_def, ruelleOp_def, Finset.mul_sum]
    calc |∑ a : Fin m, Real.exp (f (consShift a x)) * ((ruelleOpC m f)^[k] φ) (consShift a x)|
        ≤ ∑ a : Fin m, |Real.exp (f (consShift a x)) * ((ruelleOpC m f)^[k] φ) (consShift a x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, ‖φ‖ * (Real.exp (f (consShift a x)) *
            ((ruelleOpC m f)^[k] 1) (consShift a x)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (f (consShift a x)) * |((ruelleOpC m f)^[k] φ) (consShift a x)|
              ≤ Real.exp (f (consShift a x)) *
                  (‖φ‖ * ((ruelleOpC m f)^[k] 1) (consShift a x)) :=
                mul_le_mul_of_nonneg_left (ih (consShift a x)) (Real.exp_pos _).le
            _ = _ := by ring

lemma ruelleOpC_iterate_one_nonneg (m : ℕ) (f : C(ShiftSpace m, ℝ)) (n : ℕ) (x : ShiftSpace m) :
    0 ≤ (ruelleOpC m f)^[n] 1 x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ruelleOpC_apply, ruelleOp_def]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (Real.exp_pos _).le (ih _)

/-- Operator norm identity `‖ruelleOpC m f ^ n‖ = ‖(ruelleOpC m f)^[n] 1‖` (`1 ≤ m`). -/
theorem norm_ruelleOpC_pow_eq_norm_iterate_one (m : ℕ) [NeZero m] (f : C(ShiftSpace m, ℝ))
    (n : ℕ) : ‖ruelleOpC m f ^ n‖ = ‖(ruelleOpC m f)^[n] 1‖ := by
  have h1 : ‖(1 : C(ShiftSpace m, ℝ))‖ = 1 := by
    have hne : Nonempty (ShiftSpace m) := ⟨constZero m⟩
    rw [ContinuousMap.norm_eq_iSup_norm]; simp
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
    rw [ruelleOpC_pow_apply, ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x
    calc ‖((ruelleOpC m f)^[n] φ) x‖
        = |((ruelleOpC m f)^[n] φ) x| := Real.norm_eq_abs _
      _ ≤ ‖φ‖ * (ruelleOpC m f)^[n] 1 x := ruelleOpC_iterate_abs_le' f φ n x
      _ ≤ ‖φ‖ * ‖(ruelleOpC m f)^[n] 1‖ :=
          mul_le_mul_of_nonneg_left (((ruelleOpC m f)^[n] 1).apply_le_norm x) (norm_nonneg φ)
      _ = ‖(ruelleOpC m f)^[n] 1‖ * ‖φ‖ := mul_comm _ _
  · rw [← ruelleOpC_pow_apply]
    simpa only [h1, mul_one] using ContinuousLinearMap.le_opNorm (ruelleOpC m f ^ n) 1

private lemma norm_continuousMap_eq_iSup_denseSeq (m : ℕ) (hm : 1 ≤ m)
    (g : C(ShiftSpace m, ℝ)) :
    ‖g‖ = (⨆ k : ℕ, ENNReal.ofReal |g (denseSeq m hm k)|).toReal := by
  have hsup_le : (⨆ k : ℕ, ENNReal.ofReal |g (denseSeq m hm k)|) ≤ ENNReal.ofReal ‖g‖ :=
    iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (by
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (denseSeq m hm k))
  have hlt_top : (⨆ k : ℕ, ENNReal.ofReal |g (denseSeq m hm k)|) < ⊤ :=
    lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ ENNReal.toReal_nonneg]
    intro x
    rw [Real.norm_eq_abs, ← sub_nonpos]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuous_iff.mp g.continuous x ε hε
    obtain ⟨k, hk⟩ := (denseRange_denseSeq m hm).exists_dist_lt x hδ
    have hgx : |g x| ≤ |g (denseSeq m hm k)| + ε := by
      have h1 : |g x| - |g (denseSeq m hm k)| ≤ |g x - g (denseSeq m hm k)| :=
        abs_sub_abs_le_abs_sub _ _
      have h2 : |g x - g (denseSeq m hm k)| < ε := by
        rw [dist_comm] at hk
        simpa only [Real.dist_eq, abs_sub_comm] using hdist (denseSeq m hm k) hk
      linarith
    have hkd : |g (denseSeq m hm k)| ≤
        (⨆ j : ℕ, ENNReal.ofReal |g (denseSeq m hm j)|).toReal := by
      have hle := le_iSup (fun j : ℕ ↦ ENNReal.ofReal |g (denseSeq m hm j)|) k
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono hlt_top.ne hle
    linarith
  · simpa only [ENNReal.toReal_ofReal (norm_nonneg g)] using
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hsup_le

/-- For every fixed `φ : ShiftSpace m → ℝ`, `n : ℕ`, and `x : ShiftSpace m`, the map
`ψ ↦ (ruelleOp m (X ψ))^[n] φ x` is measurable whenever `X` is a random potential. -/
theorem measurable_ruelleOp_iterate {m : ℕ} {Ψ : Type*} [MeasurableSpace Ψ]
    {X : Ψ → ShiftSpace m → ℝ} (hX : IsRandomPotential m X) (φ : ShiftSpace m → ℝ) (n : ℕ) :
    ∀ x : ShiftSpace m, Measurable (fun ψ ↦ (ruelleOp m (X ψ))^[n] φ x) := by
  induction n with
  | zero => intro x; simp only [Function.iterate_zero_apply]; exact measurable_const
  | succ k ih =>
    intro x
    have heq : (fun ψ ↦ (ruelleOp m (X ψ))^[k + 1] φ x) =
        fun ψ ↦ ∑ a : Fin m, Real.exp (X ψ (consShift a x)) *
          (ruelleOp m (X ψ))^[k] φ (consShift a x) := by
      ext ψ; rw [Function.iterate_succ_apply', ruelleOp_def]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (Real.measurable_exp.comp (hX (consShift a x))).mul (ih (consShift a x))

private lemma measurable_spectralRadiusApprox {m : ℕ} (hm : 1 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {X : Ψ → ShiftSpace m → ℝ} (hX : IsRandomPotential m X) (n : ℕ) :
    Measurable fun ψ ↦
      ((⨆ k : ℕ, ENNReal.ofReal
        |(ruelleOp m (X ψ))^[n] (fun _ ↦ 1) (denseSeq m hm k)|).toReal) ^ (n : ℝ)⁻¹ :=
  ((Measurable.iSup fun k ↦ ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp
      (measurable_ruelleOp_iterate hX (fun _ ↦ 1) n (denseSeq m hm k)))).ennreal_toReal).pow_const
    (n : ℝ)⁻¹

private lemma spectralRadiusApprox_tendsto_of_continuous {m : ℕ} (hm : 1 ≤ m) {Ψ : Type*}
    {X : Ψ → ShiftSpace m → ℝ} (ψ : Ψ) (hcont : Continuous (X ψ)) :
    Tendsto (fun n : ℕ ↦
      ((⨆ k : ℕ, ENNReal.ofReal
        |(ruelleOp m (X ψ))^[n] (fun _ ↦ 1) (denseSeq m hm k)|).toReal) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (spectralRadiusOfCont m X ψ)) := by
  have : NeZero m := ⟨by omega⟩
  rw [spectralRadiusOfCont_of_continuous hcont]
  refine (tendsto_gelfandRadius (ruelleOpC m ⟨X ψ, hcont⟩)).congr fun n ↦ ?_
  rw [norm_ruelleOpC_pow_eq_norm_iterate_one, norm_continuousMap_eq_iSup_denseSeq m hm]
  congr 1; congr 1
  refine iSup_congr fun k ↦ ?_
  rw [ruelleOpC_iterate_apply]
  rfl

/-- For any continuous random potential `X` (`1 ≤ m`), the random spectral radius
`spectralRadiusOfCont m X` is `P`-a.e.-measurable (without requiring completeness of `P`). -/
theorem aemeasurable_spectralRadiusOfCont_of_isContinuousRandomPotential {m : ℕ} (hm : 1 ≤ m)
    {Ψ : Type*} [MeasurableSpace Ψ] {P : Measure Ψ} {X : Ψ → ShiftSpace m → ℝ}
    (hX : IsContinuousRandomPotential m P X) :
    AEMeasurable (spectralRadiusOfCont m X) P :=
  aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (measurable_spectralRadiusApprox hm hX.1 n).aemeasurable)
    (hX.2.mono fun ψ hcont ↦ spectralRadiusApprox_tendsto_of_continuous hm ψ hcont)

/-- On a complete probability space, the spectral radius `spectralRadiusOfCont m X` of the Ruelle
operator associated to any continuous random potential `X` (`1 ≤ m`) is measurable. -/
theorem measurable_spectralRadiusOfCont_of_isContinuousRandomPotential {m : ℕ} (hm : 1 ≤ m)
    {Ψ : Type*} [MeasurableSpace Ψ] {P : Measure Ψ} [P.IsComplete] {X : Ψ → ShiftSpace m → ℝ}
    (hX : IsContinuousRandomPotential m P X) :
    Measurable (spectralRadiusOfCont m X) :=
  (aemeasurable_spectralRadiusOfCont_of_isContinuousRandomPotential
    hm hX).nullMeasurable.measurable_of_complete

/-- If every sample path `X ψ` is continuous (no completeness needed), `spectralRadiusOfCont m X`
is strictly measurable. -/
theorem measurable_spectralRadiusOfCont_of_continuous {m : ℕ} (hm : 1 ≤ m)
    {Ψ : Type*} [MeasurableSpace Ψ] {X : Ψ → ShiftSpace m → ℝ}
    (hX : IsRandomPotential m X) (hcont : ∀ ψ : Ψ, Continuous (X ψ)) :
    Measurable (spectralRadiusOfCont m X) :=
  measurable_of_tendsto_metrizable (fun n ↦ measurable_spectralRadiusApprox hm hX n)
    (tendsto_pi_nhds.mpr fun ψ ↦ spectralRadiusApprox_tendsto_of_continuous hm ψ (hcont ψ))

end SpectralRadiusMeasurability

/-! ### 2. Riesz–Markov Dual Ruelle Operator & Tychonoff–Schauder Eigenmeasures -/

section DualRuelleOperator

/-- Continuous linear dual of `ruelleOpC m f` acting on `StrongDual ℝ C(ShiftSpace m, ℝ)`. -/
noncomputable def ruelleFunctionalDual (m : ℕ) (f : C(ShiftSpace m, ℝ)) :
    StrongDual ℝ C(ShiftSpace m, ℝ) →L[ℝ] StrongDual ℝ C(ShiftSpace m, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun Λ ↦ Λ.comp (ruelleOpC m f)
      map_add' := fun Λ₁ Λ₂ ↦ by ext φ; simp
      map_smul' := fun c Λ ↦ by ext φ; simp }
    ‖ruelleOpC m f‖
    (fun Λ ↦ (ContinuousLinearMap.opNorm_comp_le Λ (ruelleOpC m f)).trans_eq (mul_comm _ _))

@[simp] lemma ruelleFunctionalDual_apply (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (Λ : StrongDual ℝ C(ShiftSpace m, ℝ)) (φ : C(ShiftSpace m, ℝ)) :
    ruelleFunctionalDual m f Λ φ = Λ (ruelleOpC m f φ) := by
  rw [ruelleFunctionalDual]; rfl

/-- Riesz–Markov dual Ruelle operator $\mathscr{L}_f^*$ acting on signed Radon measures
`RadonSignedMeasure (ShiftSpace m)`. -/
noncomputable def ruelleDualOp (m : ℕ) (f : C(ShiftSpace m, ℝ)) :
    RadonSignedMeasure (ShiftSpace m) →L[ℝ] RadonSignedMeasure (ShiftSpace m) :=
  (signedRieszMarkovEquiv (K := ShiftSpace m)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ruelleFunctionalDual m f).comp
      (signedRieszMarkovEquiv
        (K := ShiftSpace m)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Duality identity for $\mathscr{L}_f^*$: for every signed Radon measure
$\gamma \in \mathscr{M}_s(\Omega_m)$ and $\varphi \in C(\Omega_m)$,
$\int_{\Omega_m} \varphi \, d(\mathscr{L}_f^* \gamma) =
\int_{\Omega_m} \mathscr{L}_f(\varphi) \, d\gamma$. -/
theorem ruelleDualOp_duality (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (γ : RadonSignedMeasure (ShiftSpace m)) (φ : C(ShiftSpace m, ℝ)) :
    signedRieszMarkovEquiv.symm (ruelleDualOp m f γ) φ =
      signedRieszMarkovEquiv.symm γ (ruelleOpC m f φ) := by
  simp [ruelleDualOp]

theorem ruelleDualOp_duality_ofMeasure (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (μ : Measure (ShiftSpace m)) [IsFiniteMeasure μ] (φ : C(ShiftSpace m, ℝ)) :
    signedRieszMarkovEquiv.symm (ruelleDualOp m f (RadonSignedMeasure.ofMeasure μ)) φ =
      ∫ x, ruelleOpC m f φ x ∂μ := by
  rw [ruelleDualOp_duality, signedRieszMarkovEquiv_symm_ofMeasure]

/-- Positivity of $\mathscr{L}_f^*$ on non-negative Radon signed measures. -/
theorem ruelleDualOp_nonneg (m : ℕ) (f : C(ShiftSpace m, ℝ))
    {γ : RadonSignedMeasure (ShiftSpace m)} (hγ : 0 ≤ γ) : 0 ≤ ruelleDualOp m f γ := by
  rw [signedRieszMarkovEquiv_symm_nonneg_iff] at hγ ⊢
  intro φ hφ
  rw [ruelleDualOp_duality]
  refine hγ (ruelleOpC m f φ) fun x ↦ ?_
  change 0 ≤ ruelleOpC m f φ x
  rw [ruelleOpC_apply, ruelleOp_def]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (Real.exp_pos _).le (hφ _)

private lemma ruelleOpC_one_pos_lowerBound (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (x : ShiftSpace m) : (m : ℝ) * Real.exp (-‖f‖) ≤ ruelleOpC m f 1 x := by
  rw [ruelleOpC_apply, ruelleOp_def]
  calc (m : ℝ) * Real.exp (-‖f‖) = ∑ _a : Fin m, Real.exp (-‖f‖) * 1 := by simp
    _ ≤ ∑ a : Fin m, Real.exp (f (consShift a x)) * (1 : C(ShiftSpace m, ℝ)) (consShift a x) :=
        Finset.sum_le_sum fun a _ ↦ by
          simp only [ContinuousMap.one_apply, mul_one, Real.exp_le_exp]
          linarith [neg_abs_le (f (consShift a x)),
            show |f (consShift a x)| ≤ ‖f‖ from f.norm_coe_le_norm _]

private lemma integral_ruelleOpC_one_pos {m : ℕ} (f : C(ShiftSpace m, ℝ))
    (μ : ProbabilityMeasure (ShiftSpace m)) :
    (m : ℝ) * Real.exp (-‖f‖) ≤ ∫ x, ruelleOpC m f 1 x ∂(μ : Measure (ShiftSpace m)) := by
  have hbd := integral_mono_of_nonneg (μ := (μ : Measure (ShiftSpace m)))
    (Eventually.of_forall fun _ ↦ by positivity)
    ((ruelleOpC m f 1).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall (ruelleOpC_one_pos_lowerBound m f))
  simpa using hbd

private noncomputable def ruelleDualUnnormMeasure (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (μ : ProbabilityMeasure (ShiftSpace m)) : Measure (ShiftSpace m) :=
  (ruelleDualOp m f
    (RadonSignedMeasure.ofMeasure
      (μ : Measure (ShiftSpace m)))).toSignedMeasure.toJordanDecomposition.posPart

private lemma ruelleDualUnnormMeasure_isFinite (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (μ : ProbabilityMeasure (ShiftSpace m)) :
    IsFiniteMeasure (ruelleDualUnnormMeasure m f μ) := by
  dsimp only [ruelleDualUnnormMeasure]; infer_instance

private lemma integral_ruelleDualUnnormMeasure (m : ℕ) (f : C(ShiftSpace m, ℝ))
    (μ : ProbabilityMeasure (ShiftSpace m)) (φ : C(ShiftSpace m, ℝ)) :
    ∫ x, φ x ∂ruelleDualUnnormMeasure m f μ =
      ∫ x, ruelleOpC m f φ x ∂(μ : Measure (ShiftSpace m)) := by
  let γ := ruelleDualOp m f (RadonSignedMeasure.ofMeasure (μ : Measure (ShiftSpace m)))
  have hγ : 0 ≤ γ := ruelleDualOp_nonneg m f (RadonSignedMeasure.ofMeasure_nonneg _)
  have hneg : γ.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
    RadonSignedMeasure.negPart_eq_zero_of_nonneg hγ
  have hsymm := signedRieszMarkovEquiv_symm_apply_apply γ φ
  rw [hneg, integral_zero_measure, sub_zero] at hsymm
  dsimp only [ruelleDualUnnormMeasure]
  rw [← hsymm]
  exact ruelleDualOp_duality_ofMeasure m f (μ : Measure (ShiftSpace m)) φ

/-- Normalized dual Ruelle map $\mu \mapsto \mathscr{L}_f^*(\mu) / (\mathscr{L}_f^*\mu)(1)$ sending
`ProbabilityMeasure (ShiftSpace m)` to itself (`[NeZero m]`). -/
noncomputable def ruelleDualMap (m : ℕ) [NeZero m] (f : C(ShiftSpace m, ℝ))
    (μ : ProbabilityMeasure (ShiftSpace m)) : ProbabilityMeasure (ShiftSpace m) :=
  let ρ := ruelleDualUnnormMeasure m f μ
  have : IsFiniteMeasure ρ := ruelleDualUnnormMeasure_isFinite m f μ
  let mass : ℝ := ∫ x, ruelleOpC m f 1 x ∂(μ : Measure (ShiftSpace m))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hmass_pos : 0 < mass :=
    lt_of_lt_of_le (by positivity) (integral_ruelleOpC_one_pos f μ)
  have hρ_univ : ρ Set.univ = ENNReal.ofReal mass := by
    have hr := integral_ruelleDualUnnormMeasure m f μ 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one,
      measureReal_def] at hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ), hr]
  ⟨(ENNReal.ofReal mass)⁻¹ • ρ, ⟨by
    simp [hρ_univ, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hmass_pos).ne',
      ENNReal.ofReal_ne_top]⟩⟩

theorem integral_ruelleDualMap (m : ℕ) [NeZero m] (f : C(ShiftSpace m, ℝ))
    (μ : ProbabilityMeasure (ShiftSpace m)) (φ : C(ShiftSpace m, ℝ)) :
    ∫ x, φ x ∂(ruelleDualMap m f μ : Measure (ShiftSpace m)) =
      (∫ x, ruelleOpC m f φ x ∂(μ : Measure (ShiftSpace m))) /
        ∫ x, ruelleOpC m f 1 x ∂(μ : Measure (ShiftSpace m)) := by
  let ρ := ruelleDualUnnormMeasure m f μ
  have : IsFiniteMeasure ρ := ruelleDualUnnormMeasure_isFinite m f μ
  let mass : ℝ := ∫ x, ruelleOpC m f 1 x ∂(μ : Measure (ShiftSpace m))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hmass_pos : 0 < mass :=
    lt_of_lt_of_le (by positivity) (integral_ruelleOpC_one_pos f μ)
  change ∫ x, φ x ∂((ENNReal.ofReal mass)⁻¹ • ρ) = _
  rw [integral_smul_measure, integral_ruelleDualUnnormMeasure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hmass_pos.le, smul_eq_mul, inv_mul_eq_div]

/-- Weak continuity of the normalized dual Ruelle map `ruelleDualMap m f` on
`ProbabilityMeasure (ShiftSpace m)`. -/
theorem continuous_ruelleDualMap (m : ℕ) [NeZero m] (f : C(ShiftSpace m, ℝ)) :
    Continuous (ruelleDualMap m f) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro φ
  simp_rw [integral_ruelleDualMap]
  refine Continuous.div (ProbabilityMeasure.continuous_integral_continuousMap (ruelleOpC m f φ))
    (ProbabilityMeasure.continuous_integral_continuousMap (ruelleOpC m f 1)) fun μ ↦ ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (integral_ruelleOpC_one_pos f μ))

/-- Existence of a dual eigenprobability via Tychonoff–Schauder: for any `f : C(ShiftSpace m, ℝ)`
(`[NeZero m]`), there exist `ν : ProbabilityMeasure (ShiftSpace m)` and `lam > 0` satisfying
$\mathscr{L}_f^* \nu = \lambda \nu$. -/
theorem exists_dualEigenmeasure_of_continuous (m : ℕ) [NeZero m] (f : C(ShiftSpace m, ℝ)) :
    ∃ (ν : ProbabilityMeasure (ShiftSpace m)) (lam : ℝ), 0 < lam ∧
      (∀ φ : C(ShiftSpace m, ℝ),
        ∫ x, ruelleOpC m f φ x ∂(ν : Measure (ShiftSpace m)) =
          lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m))) ∧
      ruelleDualOp m f (RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m))) =
        lam • RadonSignedMeasure.ofMeasure (ν : Measure (ShiftSpace m)) := by
  have hne : (Set.univ : Set (ProbabilityMeasure (ShiftSpace m))).Nonempty :=
    ⟨⟨Measure.dirac (constZero m), inferInstance⟩, Set.mem_univ _⟩
  have hconv : Convex ℝ≥0
      (((↑) : ProbabilityMeasure (ShiftSpace m) → Measure (ShiftSpace m)) '' Set.univ) := by
    rintro _ ⟨μ₁, _, rfl⟩ _ ⟨μ₂, _, rfl⟩ a b ha hb hab
    exact ⟨⟨(a : ℝ≥0∞) • (μ₁ : Measure _) + (b : ℝ≥0∞) • (μ₂ : Measure _), ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩, Set.mem_univ _, rfl⟩
  obtain ⟨ν, _, hfix⟩ := exists_isFixedPt_probabilityMeasure hne isCompact_univ hconv
    (continuous_ruelleDualMap m f).continuousOn (Set.mapsTo_univ _ _)
  let lam : ℝ := ∫ x, ruelleOpC m f 1 x ∂(ν : Measure (ShiftSpace m))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) (integral_ruelleOpC_one_pos f ν)
  have heig : ∀ φ : C(ShiftSpace m, ℝ),
      ∫ x, ruelleOpC m f φ x ∂(ν : Measure (ShiftSpace m)) =
        lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m)) := by
    intro φ
    have h1 := integral_ruelleDualMap m f ν φ
    rw [hfix.eq] at h1
    change ∫ x, φ x ∂(ν : Measure _) = (∫ x, ruelleOpC m f φ x ∂(ν : Measure _)) / lam at h1
    exact ((eq_div_iff hlam.ne').mp h1).symm.trans (mul_comm _ _)
  refine ⟨ν, lam, hlam, heig, ?_⟩
  apply (signedRieszMarkovEquiv (K := ShiftSpace m)).symm.injective
  ext φ
  rw [ruelleDualOp_duality_ofMeasure, ← LinearIsometryEquiv.coe_toLinearEquiv,
    map_smul, LinearIsometryEquiv.coe_toLinearEquiv]
  change _ = lam • signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofMeasure (ν : Measure _)) φ
  rw [signedRieszMarkovEquiv_symm_ofMeasure, smul_eq_mul, heig φ]

private lemma ruelleOpC_iterate_one_distortion (m : ℕ) (f : C(ShiftSpace m, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ x y : ShiftSpace m,
      (ruelleOpC m f)^[n] 1 x ≤
        Real.exp (2 * (N : ℝ) * ‖f‖ + (n : ℝ) * ε) * (ruelleOpC m f)^[n] 1 y := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n x y ↦ ?_⟩
  rw [ruelleOpC_iterate_apply, ruelleOpC_iterate_apply, ruelleOp_iterate_eq_sftTransferOp,
    ruelleOp_iterate_eq_sftTransferOp]
  change (Dynamics.sftTransferOp (Dynamics.FullRel (Fin m)) f)^[n] (fun _ ↦ 1) x ≤
    Real.exp (2 * (N : ℝ) * ‖f‖ + (n : ℝ) * ε) *
      (Dynamics.sftTransferOp (Dynamics.FullRel (Fin m)) f)^[n] (fun _ ↦ 1) y
  rw [Dynamics.sftTransferOp_iterate_fullRel_eq_sum,
    Dynamics.sftTransferOp_iterate_fullRel_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hterm (j : Fin n) :
      f ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w x)) -
        f ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w y)) ≤
        if j.1 + N ≤ n then ε else 2 * ‖f‖ := by
    split_ifs with hj
    · have hag : Dynamics.OneSidedAgreesUpTo N
          ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
            (Dynamics.prependFull w x))
          ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
            (Dynamics.prependFull w y)) := by
        rw [Dynamics.oneSidedAgreesUpTo_iff]
        intro k hk
        simp only [Dynamics.oneSidedMarkovShift_iterate_val_apply,
          Dynamics.prependFull_val_apply]
        have hkj : k + j.1 < n := by omega
        simp [hkj]
      have hdist : dist
          ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
            (Dynamics.prependFull w x))
          ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
            (Dynamics.prependFull w y)) < η :=
        (shiftDist_lt_iff_oneSidedAgreesUpTo.mpr hag).trans hN
      have hfd := huc hdist
      rw [Real.dist_eq] at hfd
      exact (le_abs_self _).trans hfd.le
    · have hf_abs (z : ShiftSpace m) : |f z| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z
      linarith [le_abs_self (f ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w x))),
        neg_abs_le (f ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w y))),
        hf_abs ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w x)),
        hf_abs ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w y))]
  have hsum : (∑ j : Fin n,
      (f ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w x)) -
        f ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)))^[j.1]
          (Dynamics.prependFull w y)))) ≤ 2 * (N : ℝ) * ‖f‖ + (n : ℝ) * ε := by
    calc _ ≤ ∑ j : Fin n, (if j.1 + N ≤ n then ε else 2 * ‖f‖) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ ∑ j : Fin n, ((if ¬ (j.1 + N ≤ n) then 2 * ‖f‖ else (0 : ℝ)) + ε) :=
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · linarith
            · linarith
      _ = (∑ j : Fin n, if ¬ (j.1 + N ≤ n) then 2 * ‖f‖ else (0 : ℝ)) + (n : ℝ) * ε := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ 2 * (N : ℝ) * ‖f‖ + (n : ℝ) * ε := by
          gcongr
          let S := Finset.univ.filter fun j : Fin n ↦ ¬ (j.1 + N ≤ n)
          have hcard : S.card ≤ N := by
            have hsub : S.image Fin.val ⊆ Finset.Ico (n - N) n := by
              intro k hk
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
              exact Finset.mem_Ico.mpr ⟨by omega, j.2⟩
            have hc1 := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc1
            omega
          calc (∑ j : Fin n, if ¬ (j.1 + N ≤ n) then 2 * ‖f‖ else (0 : ℝ))
              = ∑ _j ∈ S, (2 * ‖f‖) := by
                dsimp only [S]
                rw [← Finset.sum_filter]
            _ = (S.card : ℝ) * (2 * ‖f‖) := by simp
            _ ≤ (N : ℝ) * (2 * ‖f‖) := by
                gcongr
            _ = 2 * (N : ℝ) * ‖f‖ := by ring
  rw [birkhoffSum, birkhoffSum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- For every continuous potential `f : C(ShiftSpace m, ℝ)` (`[NeZero m]`), any dual
eigenprobability measure `ν` satisfying
$\int \mathscr{L}_f(\varphi)\,d\nu = \mathrm{lam} \int \varphi\,d\nu$ necessarily has `0 < lam`
and `lam = gelfandRadius (ruelleOpC m f)`. -/
theorem dualEigenvalue_eq_gelfandRadius_of_continuous (m : ℕ) [NeZero m] (f : C(ShiftSpace m, ℝ))
    {ν : ProbabilityMeasure (ShiftSpace m)} {lam : ℝ}
    (hν : ∀ φ : C(ShiftSpace m, ℝ),
      ∫ x, ruelleOpC m f φ x ∂(ν : Measure (ShiftSpace m)) =
        lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m))) :
    0 < lam ∧ lam = gelfandRadius (ruelleOpC m f) := by
  have hint_iter (n : ℕ) :
      ∫ x, (ruelleOpC m f)^[n] 1 x ∂(ν : Measure (ShiftSpace m)) = lam ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hν, ih, pow_succ']
  have hlam1 : lam = ∫ x, ruelleOpC m f 1 x ∂(ν : Measure (ShiftSpace m)) := by
    simpa using (hint_iter 1).symm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hlam_pos : 0 < lam := by
    rw [hlam1]
    exact lt_of_lt_of_le (by positivity) (integral_ruelleOpC_one_pos f ν)
  refine ⟨hlam_pos, le_antisymm ?_ ?_⟩
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_gelfandRadius (ruelleOpC m f)) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hle_norm : lam ^ n ≤ ‖ruelleOpC m f ^ n‖ := by
      rw [norm_ruelleOpC_pow_eq_norm_iterate_one, ← hint_iter n]
      refine (le_abs_self _).trans ?_
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        MeasureTheory.norm_integral_le_of_norm_le_const (μ := (ν : Measure (ShiftSpace m)))
          (.of_forall fun x ↦ ((ruelleOpC m f)^[n] 1).norm_coe_le_norm x)
    calc lam = (lam ^ n) ^ (n : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hlam_pos.le hn).symm
      _ ≤ ‖ruelleOpC m f ^ n‖ ^ (n : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hlam_pos.le n) hle_norm (by positivity)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := Real.log (1 + ε / lam)
    have hδ : 0 < δ := Real.log_pos (by linarith [div_pos hε hlam_pos])
    obtain ⟨N, hdist⟩ := ruelleOpC_iterate_one_distortion m f hδ
    have hup (n : ℕ) : ‖ruelleOpC m f ^ n‖ ≤ Real.exp (2 * (N : ℝ) * ‖f‖) *
        (Real.exp δ * lam) ^ n := by
      rw [norm_ruelleOpC_pow_eq_norm_iterate_one, ContinuousMap.norm_le _ (by positivity)]
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (ruelleOpC_iterate_one_nonneg m f n x)]
      have hint_dist : (ruelleOpC m f)^[n] 1 x ≤
          ∫ y, Real.exp (2 * (N : ℝ) * ‖f‖ + (n : ℝ) * δ) * (ruelleOpC m f)^[n] 1 y
            ∂(ν : Measure (ShiftSpace m)) := by
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_mono (μ := (ν : Measure (ShiftSpace m))) (integrable_const _)
            (((ruelleOpC m f)^[n] 1).continuous.const_mul _ |>.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hdist n x)
      rw [integral_const_mul, hint_iter n, Real.exp_add, Real.exp_nat_mul] at hint_dist
      calc (ruelleOpC m f)^[n] 1 x
          ≤ Real.exp (2 * (N : ℝ) * ‖f‖) * (Real.exp δ) ^ n * lam ^ n := hint_dist
        _ = Real.exp (2 * (N : ℝ) * ‖f‖) * (Real.exp δ * lam) ^ n := by rw [mul_pow, mul_assoc]
    have hrad := gelfandRadius_le_of_bound (by positivity) hup
    have hexpδ : Real.exp δ = 1 + ε / lam := Real.exp_log (by linarith [div_pos hε hlam_pos])
    rw [hexpδ] at hrad
    linarith [show (1 + ε / lam) * lam = lam + ε by field_simp [hlam_pos.ne']]

end DualRuelleOperator

/-! ### 3. Canonical Perron–Frobenius Eigenfunction Limit (Proposition 2) -/

section EigenfunctionLimit

/-- Canonical Perron–Frobenius normalized eigenfunction defined via the rescaled iterate limit
$h_X(x) = \lim_{n \to \infty} \lambda_X^{-n} \mathscr{L}_X^n(1)(x)$. -/
noncomputable def eigenfunctionLimit (m : ℕ) {Ψ : Type*} (X : Ψ → ShiftSpace m → ℝ)
    (ψ : Ψ) (x : ShiftSpace m) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    (spectralRadiusOfCont m X ψ)⁻¹ ^ n * (ruelleOp m (X ψ))^[n] (fun _ ↦ 1) x

lemma eigenfunctionLimit_def (m : ℕ) {Ψ : Type*} (X : Ψ → ShiftSpace m → ℝ)
    (ψ : Ψ) (x : ShiftSpace m) :
    eigenfunctionLimit m X ψ x = limUnder atTop fun n : ℕ ↦
      (spectralRadiusOfCont m X ψ)⁻¹ ^ n * (ruelleOp m (X ψ))^[n] (fun _ ↦ 1) x := by
  rw [eigenfunctionLimit]

/-- Whenever `X ψ` is `γ`-Hölder (`γ > 0`), `eigenfunctionLimit m X ψ` recovers the unique
normalized strictly positive continuous Ruelle–Perron–Frobenius eigenfunction and converges
uniformly from `λ_X^{-n} L_X^n(φ)`. -/
theorem eigenfunctionLimit_spec_of_isHolder {m : ℕ} [NeZero m] {γ : ℝ}
    {Ψ : Type*} {X : Ψ → ShiftSpace m → ℝ} {ψ : Ψ} (hX : IsHolderOnShift m γ (X ψ)) :
    let h₀ := eigenfunctionLimit m X ψ
    let lam := spectralRadiusOfCont m X ψ
    0 < lam ∧ IsHolderOnShift m γ h₀ ∧ (∀ x, 0 < h₀ x) ∧
      (∀ x, ruelleOp m (X ψ) h₀ x = lam * h₀ x) ∧
      (∀ x, Tendsto (fun n : ℕ ↦ lam⁻¹ ^ n * (ruelleOp m (X ψ))^[n] (fun _ ↦ 1) x)
        atTop (𝓝 (h₀ x))) ∧
      ∃ ν : ProbabilityMeasure (ShiftSpace m),
        ∫ x, h₀ x ∂(ν : Measure (ShiftSpace m)) = 1 ∧
        (∀ φ : C(ShiftSpace m, ℝ),
          ∫ x, ruelleOp m (X ψ) φ x ∂(ν : Measure (ShiftSpace m)) =
            lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m))) ∧
        (∀ μ : ProbabilityMeasure (ShiftSpace m),
          (∀ φ : C(ShiftSpace m, ℝ),
            ∫ x, ruelleOp m (X ψ) φ x ∂(μ : Measure (ShiftSpace m)) =
              lam * ∫ x, φ x ∂(μ : Measure (ShiftSpace m))) → μ = ν) ∧
        (∀ φ : C(ShiftSpace m, ℝ), ∀ x : ShiftSpace m,
          Tendsto (fun n : ℕ ↦ lam⁻¹ ^ n * (ruelleOp m (X ψ))^[n] φ x)
            atTop (𝓝 (h₀ x * ∫ y, φ y ∂(ν : Measure (ShiftSpace m))))) := by
  have hγ0 : 0 < γ := hX.1
  let fH : HolderContinuous m γ ℝ := HolderContinuous.ofIsHolderOnShift hX
  have hfH_eq : (fH : ShiftSpace m → ℝ) = X ψ :=
    funext fun y ↦ HolderContinuous.ofIsHolderOnShift_apply hX y
  obtain ⟨lam₀, hH, ν, hlam₀, hpos, hint_h, heig, hdual, huniq, _, _, _, _, hconv⟩ :=
    ruellePerronFrobenius_holder m hγ0 fH
  have hcont : Continuous (X ψ) := hX.continuous
  have hC_fun : (fH.toContinuousMap : ShiftSpace m → ℝ) = X ψ := by
    rw [HolderContinuous.coe_toContinuousMap, hfH_eq]
  have heigC : ruelleOpC m ⟨X ψ, hcont⟩ hH.toContinuousMap = lam₀ • hH.toContinuousMap :=
    ContinuousMap.ext fun x ↦ by
      have h1 := DFunLike.congr_fun heig x
      rw [ruelleOpH_apply, hfH_eq, HolderContinuous.smul_apply, smul_eq_mul] at h1
      simpa only [ruelleOpC_apply, ContinuousMap.coe_mk, HolderContinuous.coe_toContinuousMap,
        ContinuousMap.smul_apply, smul_eq_mul] using h1
  have hrad : spectralRadiusOfCont m X ψ = lam₀ :=
    spectralRadiusOfCont_eq_of_eig hcont hlam₀ hpos heigC
  have hconv_pt (φ : C(ShiftSpace m, ℝ)) (x : ShiftSpace m) :
      Tendsto (fun n : ℕ ↦
          (spectralRadiusOfCont m X ψ)⁻¹ ^ n * (ruelleOp m (X ψ))^[n] φ x)
        atTop (𝓝 (hH x * ∫ y, φ y ∂(ν : Measure (ShiftSpace m)))) := by
    have htend := hconv φ
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_norm := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn_norm
    have hpt := (((lam₀⁻¹ ^ n) • ((ruelleOpC m fH.toContinuousMap)^[n] φ) -
      (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • hH.toContinuousMap).norm_coe_le_norm x).trans_lt
        hn_norm
    rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ruelleOpC_iterate_apply, hC_fun] at hpt
    simpa only [Real.dist_eq, Real.norm_eq_abs, hrad, HolderContinuous.coe_toContinuousMap,
      mul_comm (∫ y, φ y ∂(ν : Measure (ShiftSpace m)))] using hpt
  have h0_eq (x : ShiftSpace m) : eigenfunctionLimit m X ψ x = hH x := by
    have hlim := hconv_pt 1 x
    simp only [ContinuousMap.coe_one, Pi.one_def, ContinuousMap.one_apply, integral_const,
      probReal_univ, smul_eq_mul, mul_one] at hlim
    change limUnder atTop (fun n ↦
      (spectralRadiusOfCont m X ψ)⁻¹ ^ n * (ruelleOp m (X ψ))^[n] (fun _ ↦ 1) x) = hH x
    exact hlim.limUnder_eq
  have heq_fn : eigenfunctionLimit m X ψ = hH := funext h0_eq
  have hcoe : (⇑(fH : C(ShiftSpace m, ℝ)) : ShiftSpace m → ℝ) = X ψ := hfH_eq
  refine ⟨hrad.symm ▸ hlam₀, heq_fn ▸ hH.isHolderOnShift hγ0, fun x ↦ (h0_eq x).symm ▸ hpos x,
    fun x ↦ ?_, fun x ↦ ?_, ν, ?_, fun φ ↦ ?_, fun μ hμ ↦ ?_, fun φ x ↦ ?_⟩
  · rw [heq_fn, hrad]
    have h1 := DFunLike.congr_fun heig x
    rwa [ruelleOpH_apply, hfH_eq, HolderContinuous.smul_apply, smul_eq_mul] at h1
  · rw [h0_eq x]
    simpa only [ContinuousMap.coe_one, Pi.one_def, ContinuousMap.one_apply, integral_const,
      probReal_univ, smul_eq_mul, mul_one] using hconv_pt 1 x
  · simpa only [heq_fn] using hint_h
  · rw [hrad]; simpa only [ruelleOpC_apply, hcoe] using hdual φ
  · exact huniq μ fun φ ↦ by
      simpa only [ruelleOpC_apply, hcoe, hrad] using hμ φ
  · rw [h0_eq x]; exact hconv_pt φ x

/-- For any random potential `X` whose paths are a.s. Hölder continuous,
`eigenfunctionLimit m X · x` is a.e.-measurable for every `x : ShiftSpace m`. -/
theorem aemeasurable_eigenfunctionLimit_of_ae_isHolder {m : ℕ} [NeZero m]
    {Ψ : Type*} [MeasurableSpace Ψ] {P : Measure Ψ} {X : Ψ → ShiftSpace m → ℝ}
    (hX : IsRandomPotential m X) (hlam : AEMeasurable (spectralRadiusOfCont m X) P)
    (hhold : ∀ᵐ ψ ∂P, ∃ γ : ℝ, IsHolderOnShift m γ (X ψ)) (x : ShiftSpace m) :
    AEMeasurable (fun ψ ↦ eigenfunctionLimit m X ψ x) P := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n ψ ↦ (spectralRadiusOfCont m X ψ)⁻¹ ^ n *
      (ruelleOp m (X ψ))^[n] (fun _ ↦ 1) x) (fun n ↦ ?_) ?_
  · exact ((by fun_prop : Measurable fun r : ℝ ↦ r ^ n).comp_aemeasurable hlam.inv).mul
      (measurable_ruelleOp_iterate hX (fun _ ↦ 1) n x).aemeasurable
  · filter_upwards [hhold] with ψ ⟨γ, hψ⟩
    exact (eigenfunctionLimit_spec_of_isHolder hψ).2.2.2.2.1 x

/-- On a complete probability space, for any random potential `X` whose sample paths are a.s.
Hölder continuous (`[NeZero m]`), `ψ ↦ eigenfunctionLimit m X ψ x` is measurable for every
`x : ShiftSpace m`. -/
theorem measurable_eigenfunctionLimit_of_ae_isHolder {m : ℕ} [NeZero m]
    {Ψ : Type*} [MeasurableSpace Ψ] {P : Measure Ψ} [P.IsComplete] {X : Ψ → ShiftSpace m → ℝ}
    (hX : IsRandomPotential m X) (hlam : AEMeasurable (spectralRadiusOfCont m X) P)
    (hhold : ∀ᵐ ψ ∂P, ∃ γ : ℝ, IsHolderOnShift m γ (X ψ)) (x : ShiftSpace m) :
    Measurable (fun ψ ↦ eigenfunctionLimit m X ψ x) :=
  (aemeasurable_eigenfunctionLimit_of_ae_isHolder
    hX hlam hhold x).nullMeasurable.measurable_of_complete

end EigenfunctionLimit

end Papers.arxiv_1603_00857
