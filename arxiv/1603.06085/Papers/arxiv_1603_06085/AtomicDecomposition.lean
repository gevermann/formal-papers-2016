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

public import Papers.arxiv_1603_06085.CarlesonLattice
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Atomic Decompositions on Weighted Harmonic Bergman Spaces (`arXiv:1603.06085v1`)

Proves Theorem 2.10 (`\label{Atomic Decomposition cor}`: atomic decomposition of $L_h^2(\omega)$ in
terms of the weighted reproducing kernels $K^\omega_{a_n}$) and Theorem 2.4
(`\label{Atomic Decomposition}`: atomic decomposition of $L_h^2(\omega)$ in terms of the unweighted
harmonic Bergman kernels $R_{a_n}$), together with norm density of bounded harmonic functions in
$L_h^2(\omega)$, from Section 2 of Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on the
weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 1. Normalized Weighted and Unweighted Kernel Atoms -/

/-- Weighted reproducing-kernel atom `|D(a_n, ε)|_ω^{1/2} K^ω_{a_n}` in `L_h^2(ω)` for Theorem 2.10
(`main.tex:551`). -/
noncomputable def weightedKernelAtom (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ε : ℝ) (a : ℕ → ℂ)
    (n : ℕ) : Complex.DiskMeasureHarmonicBergmanSpace 2 ω :=
  (((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (1 / 2 : ℝ)) •
    Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω (a n)

/-- Definitional expansion of `weightedKernelAtom`. -/
theorem weightedKernelAtom_def (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ε : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    weightedKernelAtom ω ε a n =
      (((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (1 / 2 : ℝ)) •
        Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω (a n) := by
  unfold weightedKernelAtom; rfl

/-- Unweighted reproducing-kernel atom `(1 - |a_n|^2)^2 |D(a_n, ε)|_ω^{-1/2} R_{a_n}` in `L_h^2(ω)`
for Theorem 2.4 (`main.tex:283`). -/
noncomputable def unweightedKernelAtom (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ε : ℝ) (a : ℕ → ℂ)
    (n : ℕ) : Complex.DiskMeasureHarmonicBergmanSpace 2 ω :=
  ((1 - ‖a n‖ ^ 2) ^ 2 *
      ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (-(1 / 2 : ℝ))) •
    unweightedKernelElem ω (a n)

/-- Definitional expansion of `unweightedKernelAtom`. -/
theorem unweightedKernelAtom_def (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ε : ℝ) (a : ℕ → ℂ)
    (n : ℕ) :
    unweightedKernelAtom ω ε a n =
      ((1 - ‖a n‖ ^ 2) ^ 2 *
          ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (-(1 / 2 : ℝ))) •
        unweightedKernelElem ω (a n) := by
  unfold unweightedKernelAtom; rfl

/-! ### 2. Theorem 2.10 (`\label{Atomic Decomposition cor}`): Weighted Kernel Decomposition -/

/-- Every sufficiently fine pseudohyperbolic lattice makes `weightedKernelAtom ω ε a` a Hilbert
frame in `L_h^2(ω)`. -/
theorem exists_eps_forall_pseudoLattice_isHilbertFrame_weightedKernelAtom
    (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
        InnerProductSpace.IsHilbertFrame ℂ (weightedKernelAtom ω ε a) A B := by
  obtain ⟨ε₀, hε₀, C₁, C₂, hC₁, hC₂, hbd⟩ := exists_eps_forall_pseudoLattice_norm_equiv ω
  refine ⟨ε₀, hε₀, C₁, max C₁ C₂, hC₁, le_max_left _ _, fun {ε} hε {a} ha ↦ ?_⟩
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨hC₁, le_max_left _ _, fun f ↦ ?_⟩
  have han : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := ((isPseudoLattice_iff ε a).mp ha).1
  have hterm : (fun n : ℕ ↦ ‖⟪weightedKernelAtom ω ε a n, f⟫_ℂ‖ ^ 2) =
      fun n : ℕ ↦ ‖f (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) := by
    ext n
    have hw_nn : 0 ≤ (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) :=
      measureReal_nonneg
    rw [weightedKernelAtom_def, show (((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^
          (1 / 2 : ℝ)) • Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω (a n) =
        ((((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω (a n) from rfl,
      inner_smul_left, Complex.conj_ofReal,
      Complex.DiskMeasureHarmonicBergmanSpace.inner_reproducingKernel_left (han n) f,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw_nn _), mul_pow,
      ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hw_nn,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_comm]
  rw [hterm]
  rcases hbd hε ha f with ⟨hsum, hlo, hhi⟩
  exact ⟨hsum, hlo, hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

/-- Strong form of **Theorem 2.10 (`\label{Atomic Decomposition cor}`, `main.tex:550–554`)**:
for every `ε ∈ (0, ε₀]` and every `ε`-lattice `a`, `f ∈ L_h^2(ω)` decomposes unconditionally as
`∑_n c_n |D(a_n, ε)|_ω^{1/2} K^ω_{a_n}` with `∑_n |c_n|^2 ≤ C ‖f‖^2`, and conversely every
`c ∈ ℓ^2` defines a norm-convergent series in `L_h^2(ω)`. -/
theorem exists_eps_forall_pseudoLattice_atomic_weightedKernel
    (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
        (∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          ∃ c : lp (fun _ : ℕ ↦ ℂ) 2,
            HasSum (fun n : ℕ ↦ c n • weightedKernelAtom ω ε a n) f ∧
              (∀ z ∈ Metric.ball (0 : ℂ) 1,
                HasSum (fun n : ℕ ↦ c n * weightedKernelAtom ω ε a n z) (f z)) ∧
              ∑' n : ℕ, ‖c n‖ ^ 2 ≤ C * ‖f‖ ^ 2) ∧
        (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
            HasSum (fun n : ℕ ↦ c n • weightedKernelAtom ω ε a n) f ∧
              ‖f‖ ^ 2 ≤ B * ‖c‖ ^ 2) := by
  obtain ⟨ε₀, hε₀, A, B, hA, hAB, hframe⟩ :=
    exists_eps_forall_pseudoLattice_isHilbertFrame_weightedKernelAtom ω
  have hB : 0 < B := hA.trans_le hAB
  refine ⟨ε₀, hε₀, A⁻¹, B, inv_pos.mpr hA, hB, fun {ε} hε {a} ha ↦ ?_⟩
  have hf := hframe hε ha
  refine ⟨fun f ↦ ?_, fun c ↦ ?_⟩
  · let c : lp (fun _ : ℕ ↦ ℂ) 2 := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM f
    have hsum : HasSum (fun n : ℕ ↦ c n • weightedKernelAtom ω ε a n) f := by
      have h := hf.isBesselFamily.hasSum_synthesisCLM c
      rwa [show hf.isBesselFamily.synthesisCLM c = f from
        hf.synthesisCLM_dualFamily_analysisCLM f] at h
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ c n * weightedKernelAtom ω ε a n z) (f z) := fun z hz ↦ by
      simpa only [Function.comp_def, Complex.DiskMeasureHarmonicBergmanSpace.evalCLM_apply,
        Complex.DiskMeasureHarmonicBergmanSpace.smul_apply] using
        hsum.map (Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω z hz)
          (Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω z hz).continuous
    have htsum : ∑' n : ℕ, ‖c n‖ ^ 2 ≤ A⁻¹ * ‖f‖ ^ 2 := by
      simpa only [c, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
        hf.isHilbertFrame_dualFamily.isBesselFamily.tsum_le f
    exact ⟨c, hsum, hpt, htsum⟩
  · refine ⟨hf.isBesselFamily.synthesisCLM c, hf.isBesselFamily.hasSum_synthesisCLM c, ?_⟩
    have hle : ‖hf.isBesselFamily.synthesisCLM c‖ ≤ Real.sqrt B * ‖c‖ :=
      (hf.isBesselFamily.synthesisCLM.le_opNorm c).trans
        (mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_synthesisCLM_le (norm_nonneg c))
    calc ‖hf.isBesselFamily.synthesisCLM c‖ ^ 2
        ≤ (Real.sqrt B * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = B * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]

/-- **Theorem 2.10 (`\label{Atomic Decomposition cor}`, `main.tex:550–554`)**:
for every `ω ∈ 𝒜_2`, there exist `ε ∈ (0, 1 / 16)`, an `ε`-lattice `a`, and constants `C, B > 0`
giving the two-sided `ℓ^2` atomic decomposition `f = ∑_n c_n |D(a_n, ε)|_ω^{1/2} K^ω_{a_n}` in
`L_h^2(ω)`. -/
theorem exists_atomic_decomposition_reproducingKernel (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ a : ℕ → ℂ, IsPseudoLattice ε a ∧
      ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
        (∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          ∃ c : lp (fun _ : ℕ ↦ ℂ) 2,
            HasSum (fun n : ℕ ↦ c n • weightedKernelAtom ω ε a n) f ∧
              (∀ z ∈ Metric.ball (0 : ℂ) 1,
                HasSum (fun n : ℕ ↦ c n * weightedKernelAtom ω ε a n z) (f z)) ∧
              ∑' n : ℕ, ‖c n‖ ^ 2 ≤ C * ‖f‖ ^ 2) ∧
        (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
            HasSum (fun n : ℕ ↦ c n • weightedKernelAtom ω ε a n) f ∧
              ‖f‖ ^ 2 ≤ B * ‖c‖ ^ 2) := by
  obtain ⟨ε₀, hε₀, C, B, hC, hB, hbd⟩ :=
    exists_eps_forall_pseudoLattice_atomic_weightedKernel ω
  obtain ⟨a, ha⟩ := exists_isPseudoLattice hε₀.1 (hε₀.2.trans (by norm_num))
  exact ⟨ε₀, hε₀, a, ha, C, B, hC, hB, hbd ⟨hε₀.1, le_rfl⟩ ha⟩

/-! ### 3. Theorem 2.4 (`\label{Atomic Decomposition}`): Unweighted Kernel Decomposition -/

private noncomputable def dualLinearEquiv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ ≃L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  let conjLI : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ ≃ₗᵢ⋆[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ :=
    { toFun := fun h ↦ h.«conj»
      invFun := fun h ↦ h.«conj»
      left_inv := fun h ↦ h.conj_conj
      right_inv := fun h ↦ h.conj_conj
      map_add' := fun h₁ h₂ ↦ h₁.conj_add h₂
      map_smul' := fun c h ↦ h.conj_smul c
      norm_map' := fun h ↦ h.norm_conj }
  exact conjLI.toContinuousLinearEquiv.trans
    ((diskDualEquiv ω).trans
      (InnerProductSpace.toDual ℂ
        (Complex.DiskMeasureHarmonicBergmanSpace 2 ω)).symm.toContinuousLinearEquiv)

private lemma inner_unweightedKernelElem_dualLinearEquiv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹) :
    ⟪unweightedKernelElem ω z, dualLinearEquiv ω h⟫_ℂ = h z := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  have h1 : ⟪dualLinearEquiv ω h, unweightedKernelElem ω z⟫_ℂ =
      (diskDualEquiv ω h.«conj») (unweightedKernelElem ω z) := by
    dsimp [dualLinearEquiv]
    exact InnerProductSpace.toDual_symm_apply
  have hh_int : Integrable (h.«conj» : ℂ → ℂ) Complex.diskAreaMeasure := by
    rw [diskAreaMeasure_eq_diskArea]
    exact Complex.integrable_diskArea_of_memLp_two_withDensity
      IsDiskA2Weight.measurable.inv.aemeasurable (IsDiskA2Weight.isBekolleBonamiBp ω⁻¹)
      (by simpa only [Complex.diskWeightMeasure_def, diskAreaMeasure_eq_diskArea] using
        h.«conj».memLp_two)
  have h2 : (diskDualEquiv ω h.«conj») (unweightedKernelElem ω z) = star (h z) := by
    rw [diskDualEquiv_apply]
    have hae : (fun ζ ↦ unweightedKernelElem ω z ζ * h.«conj» ζ) =ᵐ[Complex.diskAreaMeasure]
        fun ζ ↦ h.«conj» ζ * Complex.harmonicBergmanKernel z ζ :=
      Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦ by
        dsimp only
        rw [unweightedKernelElem_apply_of_mem ω hz hζ, mul_comm]
    rw [integral_congr_ae hae,
      Complex.integral_harmonicBergmanKernel_mul h.«conj».harmonicOnNhd hh_int hz,
      Complex.DiskMeasureHarmonicBergmanSpace.conj_apply]
  rw [← inner_conj_symm, h1, h2, ← Complex.star_def, star_star]

private lemma pseudoDisk_inv_weight_equiv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    (16 * ε ^ 4 * diskA2Const ω)⁻¹ * (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z ε) ≤
        (1 - ‖z‖ ^ 2) ^ 4 * ((Complex.diskWeightMeasure ω).real (pseudoDisk z ε))⁻¹ ∧
      (1 - ‖z‖ ^ 2) ^ 4 * ((Complex.diskWeightMeasure ω).real (pseudoDisk z ε))⁻¹ ≤
        (ε ^ 4)⁻¹ * (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z ε) := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans (by norm_num)
  have ha2_pos : 0 < diskA2Const ω := diskA2Const_pos ω
  set c := TauCeti.pseudoHyperbolicCenter z ε
  set R := TauCeti.pseudoHyperbolicRadius z ε
  have hcR : ‖c‖ + R < 1 :=
    TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one hzn hε0.le hε1
  have hR0 : 0 < R := TauCeti.pseudoHyperbolicRadius_pos hzn
    (TauCeti.one_sub_sq_mul_sq_norm_pos hzn (by linarith) hε1.le) hε0
  have hc_mem : c ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (by linarith [hcR, hR0])
  have hR_mem : R ∈ Set.Ioo (0 : ℝ) 1 := ⟨hR0, by linarith [hcR, norm_nonneg c]⟩
  have hps_db : pseudoDisk z ε = diskBall c R := by
    rw [pseudoDisk_eq_ball hz hε0.le hε1.le, diskBall_def,
      inter_eq_right.mpr (TauCeti.ball_pseudoHyperbolicCenter_subset_ball hzn hε0.le hε1.le)]
  have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) :=
    ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz hε0).ne'
      (diskWeightMeasure_pseudoDisk_lt_top ω z ε).ne
  have ha2 : (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) *
      (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z ε) ≤
      diskA2Const ω * (Complex.diskAreaMeasure.real (pseudoDisk z ε)) ^ 2 := by
    rw [hps_db]; exact diskWeightMeasure_real_mul_inv_le_diskA2Const ω hc_mem hR_mem
  have hcs_enn := diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω IsDiskA2Weight.measurable
    IsDiskA2Weight.ae_pos IsDiskA2Weight.ae_lt_top (measurableSet_pseudoDisk hz ε)
  have hcs : (Complex.diskAreaMeasure.real (pseudoDisk z ε)) ^ 2 ≤
      (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) *
        (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z ε) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (diskWeightMeasure_pseudoDisk_lt_top ω z ε).ne
        (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ z ε).ne) hcs_enn
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, Measure.real_def] using h
  have harea_eq : Complex.diskAreaMeasure.real (pseudoDisk z ε) =
      ((1 - ‖z‖ ^ 2) / (1 - ε ^ 2 * ‖z‖ ^ 2) * ε) ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_pseudoDisk_explicit hz hε0.le hε1.le,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have hdenom_pos : 0 < 1 - ε ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg ε, sq_nonneg ‖z‖, hε1]
  have hdenom_le : 1 - ε ^ 2 * ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ε * ‖z‖)]
  have harea_ge : ε ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 ≤
      Complex.diskAreaMeasure.real (pseudoDisk z ε) := by
    rw [harea_eq]
    have h1 : ε * (1 - ‖z‖ ^ 2) ≤ (1 - ‖z‖ ^ 2) / (1 - ε ^ 2 * ‖z‖ ^ 2) * ε := by
      rw [show (1 - ‖z‖ ^ 2) / (1 - ε ^ 2 * ‖z‖ ^ 2) * ε =
          ((1 - ‖z‖ ^ 2) * ε) / (1 - ε ^ 2 * ‖z‖ ^ 2) by ring, le_div_iff₀ hdenom_pos]
      exact (mul_le_of_le_one_right (by positivity) hdenom_le).trans_eq (by ring)
    exact (by ring_nf : ε ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 = (ε * (1 - ‖z‖ ^ 2)) ^ 2) ▸
      pow_le_pow_left₀ (by positivity) h1 2
  have harea_le : Complex.diskAreaMeasure.real (pseudoDisk z ε) ≤
      (2 * ε) ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 := by
    rw [harea_eq]
    have hhalf : (1 / 2 : ℝ) ≤ 1 - ε ^ 2 * ‖z‖ ^ 2 := by
      have hε2 : ε ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hε0.le hε.2.le 2
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith
    have h1 : (1 - ‖z‖ ^ 2) / (1 - ε ^ 2 * ‖z‖ ^ 2) * ε ≤ 2 * ε * (1 - ‖z‖ ^ 2) := by
      rw [show (1 - ‖z‖ ^ 2) / (1 - ε ^ 2 * ‖z‖ ^ 2) * ε =
        ((1 - ‖z‖ ^ 2) * ε) / (1 - ε ^ 2 * ‖z‖ ^ 2) by ring, div_le_iff₀ hdenom_pos]
      have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ε * (1 - ‖z‖ ^ 2))
      linarith
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have hsq_le : (Complex.diskAreaMeasure.real (pseudoDisk z ε)) ^ 2 ≤
        16 * ε ^ 4 * (1 - ‖z‖ ^ 2) ^ 4 :=
      (pow_le_pow_left₀ measureReal_nonneg harea_le 2).trans_eq (by ring)
    have hmul : (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) *
        (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z ε) ≤
        (16 * ε ^ 4 * diskA2Const ω) * (1 - ‖z‖ ^ 2) ^ 4 :=
      ha2.trans ((mul_le_mul_of_nonneg_left hsq_le ha2_pos.le).trans_eq (by ring))
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity),
      show (1 - ‖z‖ ^ 2) ^ 4 * ((Complex.diskWeightMeasure ω).real (pseudoDisk z ε))⁻¹ *
        (16 * ε ^ 4 * diskA2Const ω) =
        ((16 * ε ^ 4 * diskA2Const ω) * (1 - ‖z‖ ^ 2) ^ 4) /
          (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) by ring,
      le_div_iff₀ hw_pos, mul_comm]
    exact hmul
  · have hsq_ge : ε ^ 4 * (1 - ‖z‖ ^ 2) ^ 4 ≤
        (Complex.diskAreaMeasure.real (pseudoDisk z ε)) ^ 2 :=
      (by ring_nf : ε ^ 4 * (1 - ‖z‖ ^ 2) ^ 4 = (ε ^ 2 * (1 - ‖z‖ ^ 2) ^ 2) ^ 2) ▸
        pow_le_pow_left₀ (by positivity) harea_ge 2
    have hmul := hsq_ge.trans hcs
    rw [← div_eq_mul_inv, div_le_iff₀ hw_pos, inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < ε ^ 4)]
    linarith

/-- Every sufficiently fine pseudohyperbolic lattice makes `unweightedKernelAtom ω ε a` a Hilbert
frame in `L_h^2(ω)`. -/
theorem exists_eps_forall_pseudoLattice_isHilbertFrame_unweightedKernelAtom
    (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16),
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
          InnerProductSpace.IsHilbertFrame ℂ (unweightedKernelAtom ω ε a) A B := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  obtain ⟨ε₀, hε₀, C₁, C₂, hC₁, hC₂, hbd⟩ := exists_eps_forall_pseudoLattice_norm_equiv ω⁻¹
  have ha2_pos : 0 < diskA2Const ω := diskA2Const_pos ω
  set M₁ : ℝ := ‖(dualLinearEquiv ω).toContinuousLinearMap‖ + 1
  set M₂ : ℝ := ‖(dualLinearEquiv ω).symm.toContinuousLinearMap‖ + 1
  have hM₁ : 0 < M₁ := lt_add_of_le_of_pos (norm_nonneg _) zero_lt_one
  have hM₂ : 0 < M₂ := lt_add_of_le_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨ε₀, hε₀, fun {ε} hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε_16 : ε ∈ Set.Ioo (0 : ℝ) (1 / 16) := ⟨hε0, hε.2.trans_lt hε₀.2⟩
  set A : ℝ := (16 * ε ^ 4 * diskA2Const ω)⁻¹ * C₁ * (M₁ ^ 2)⁻¹
  set B₀ : ℝ := (ε ^ 4)⁻¹ * C₂ * M₂ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, max A B₀, hA, le_max_left _ _, fun {a} ha ↦ ?_⟩
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨hA, le_max_left _ _, fun f ↦ ?_⟩
  have han : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := ((isPseudoLattice_iff ε a).mp ha).1
  set h : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ := (dualLinearEquiv ω).symm f
  have hfh : f = dualLinearEquiv ω h := ((dualLinearEquiv ω).apply_symm_apply f).symm
  have hterm : ∀ n, ‖⟪unweightedKernelAtom ω ε a n, f⟫_ℂ‖ ^ 2 =
      ((1 - ‖a n‖ ^ 2) ^ 4 *
        ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹) * ‖h (a n)‖ ^ 2 :=
    fun n ↦ by
      have h1an : 0 ≤ 1 - ‖a n‖ ^ 2 := by
        have := mem_ball_zero_iff.mp (han n); nlinarith [norm_nonneg (a n)]
      have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) :=
        ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω (han n) hε0).ne'
          (diskWeightMeasure_pseudoDisk_lt_top ω (a n) ε).ne
      have hsc_nn : 0 ≤ (1 - ‖a n‖ ^ 2) ^ 2 *
          ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (-(1 / 2 : ℝ)) := by
        positivity
      rw [hfh, unweightedKernelAtom_def,
        show ((1 - ‖a n‖ ^ 2) ^ 2 *
              ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (-(1 / 2 : ℝ))) •
            unweightedKernelElem ω (a n) =
          (((1 - ‖a n‖ ^ 2) ^ 2 *
              ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
            unweightedKernelElem ω (a n) from rfl,
        inner_smul_left, Complex.conj_ofReal,
        inner_unweightedKernelElem_dualLinearEquiv ω (han n) h, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hsc_nn, mul_pow, mul_pow, ← pow_mul,
        ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hw_pos.le,
        show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rcases hbd hε ha h with ⟨hsum_h, hlo_h, hhi_h⟩
  have hsum_f : Summable fun n : ℕ ↦ ‖⟪unweightedKernelAtom ω ε a n, f⟫_ℂ‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (hsum_h.mul_left (ε ^ 4)⁻¹)
    rw [hterm n]
    have hup := (pseudoDisk_inv_weight_equiv ω (han n) hε_16).2
    nlinarith [sq_nonneg ‖h (a n)‖]
  have hnorm_lo : (M₁ ^ 2)⁻¹ * ‖f‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    have hle : ‖f‖ ≤ M₁ * ‖h‖ := by
      rw [hfh]
      exact ((dualLinearEquiv ω).toContinuousLinearMap.le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) (norm_nonneg h))
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hM₁), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg f) hle 2
  have hnorm_hi : ‖h‖ ^ 2 ≤ M₂ ^ 2 * ‖f‖ ^ 2 := by
    have hle : ‖h‖ ≤ M₂ * ‖f‖ :=
      ((dualLinearEquiv ω).symm.toContinuousLinearMap.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M₂]; linarith) (norm_nonneg f))
    exact (pow_le_pow_left₀ (norm_nonneg h) hle 2).trans_eq (mul_pow M₂ ‖f‖ 2)
  refine ⟨hsum_f, ?_, ?_⟩
  · have htsum_ge : (16 * ε ^ 4 * diskA2Const ω)⁻¹ *
        ∑' n : ℕ, ‖h (a n)‖ ^ 2 * (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk (a n) ε) ≤
        ∑' n : ℕ, ‖⟪unweightedKernelAtom ω ε a n, f⟫_ℂ‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (hsum_h.mul_left (16 * ε ^ 4 * diskA2Const ω)⁻¹) hsum_f
      rw [hterm n]
      have hlo := (pseudoDisk_inv_weight_equiv ω (han n) hε_16).1
      nlinarith [sq_nonneg ‖h (a n)‖]
    calc A * ‖f‖ ^ 2
        = (16 * ε ^ 4 * diskA2Const ω)⁻¹ * (C₁ * ((M₁ ^ 2)⁻¹ * ‖f‖ ^ 2)) := by dsimp [A]; ring
      _ ≤ (16 * ε ^ 4 * diskA2Const ω)⁻¹ * (C₁ * ‖h‖ ^ 2) := by gcongr
      _ ≤ (16 * ε ^ 4 * diskA2Const ω)⁻¹ *
            ∑' n : ℕ, ‖h (a n)‖ ^ 2 *
              (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk (a n) ε) := by gcongr
      _ ≤ ∑' n : ℕ, ‖⟪unweightedKernelAtom ω ε a n, f⟫_ℂ‖ ^ 2 := htsum_ge
  · have htsum_le : ∑' n : ℕ, ‖⟪unweightedKernelAtom ω ε a n, f⟫_ℂ‖ ^ 2 ≤
        (ε ^ 4)⁻¹ *
          ∑' n : ℕ, ‖h (a n)‖ ^ 2 *
            (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk (a n) ε) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_f (hsum_h.mul_left (ε ^ 4)⁻¹)
      rw [hterm n]
      have hup := (pseudoDisk_inv_weight_equiv ω (han n) hε_16).2
      nlinarith [sq_nonneg ‖h (a n)‖]
    calc ∑' n : ℕ, ‖⟪unweightedKernelAtom ω ε a n, f⟫_ℂ‖ ^ 2
        ≤ (ε ^ 4)⁻¹ * (C₂ * ‖h‖ ^ 2) :=
          htsum_le.trans (mul_le_mul_of_nonneg_left hhi_h (by positivity))
      _ ≤ (ε ^ 4)⁻¹ * (C₂ * (M₂ ^ 2 * ‖f‖ ^ 2)) := by gcongr
      _ = B₀ * ‖f‖ ^ 2 := by dsimp [B₀]; ring
      _ ≤ max A B₀ * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Strong form of **Theorem 2.4 (`\label{Atomic Decomposition}`, `main.tex:281–286`)**:
for every `ε ∈ (0, ε₀]` and every `ε`-lattice `a`, `f ∈ L_h^2(ω)` decomposes unconditionally as
`∑_n c_n (1 - |a_n|^2)^2 |D(a_n, ε)|_ω^{-1/2} R_{a_n}` with `∑_n |c_n|^2 ≤ C ‖f‖^2`, and
conversely every `c ∈ ℓ^2` defines a norm-convergent series in `L_h^2(ω)`. -/
theorem exists_eps_forall_pseudoLattice_atomic_unweightedKernel
    (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16),
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
        ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
          (∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
            ∃ c : lp (fun _ : ℕ ↦ ℂ) 2,
              HasSum (fun n : ℕ ↦ c n • unweightedKernelAtom ω ε a n) f ∧
                (∀ z ∈ Metric.ball (0 : ℂ) 1,
                  HasSum (fun n : ℕ ↦ c n * unweightedKernelAtom ω ε a n z) (f z)) ∧
                ∑' n : ℕ, ‖c n‖ ^ 2 ≤ C * ‖f‖ ^ 2) ∧
          (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
            ∃ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
              HasSum (fun n : ℕ ↦ c n • unweightedKernelAtom ω ε a n) f ∧
                ‖f‖ ^ 2 ≤ B * ‖c‖ ^ 2) := by
  obtain ⟨ε₀, hε₀, hframe⟩ := exists_eps_forall_pseudoLattice_isHilbertFrame_unweightedKernelAtom ω
  refine ⟨ε₀, hε₀, fun {ε} hε ↦ ?_⟩
  obtain ⟨A, B, hA, hAB, hf_all⟩ := hframe hε
  have hB : 0 < B := hA.trans_le hAB
  refine ⟨A⁻¹, B, inv_pos.mpr hA, hB, fun {a} ha ↦ ?_⟩
  have hf := hf_all ha
  refine ⟨fun f ↦ ?_, fun c ↦ ?_⟩
  · let c : lp (fun _ : ℕ ↦ ℂ) 2 := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM f
    have hsum : HasSum (fun n : ℕ ↦ c n • unweightedKernelAtom ω ε a n) f := by
      have h := hf.isBesselFamily.hasSum_synthesisCLM c
      rwa [show hf.isBesselFamily.synthesisCLM c = f from
        hf.synthesisCLM_dualFamily_analysisCLM f] at h
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ c n * unweightedKernelAtom ω ε a n z) (f z) := fun z hz ↦ by
      simpa only [Function.comp_def, Complex.DiskMeasureHarmonicBergmanSpace.evalCLM_apply,
        Complex.DiskMeasureHarmonicBergmanSpace.smul_apply] using
        hsum.map (Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω z hz)
          (Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω z hz).continuous
    have htsum : ∑' n : ℕ, ‖c n‖ ^ 2 ≤ A⁻¹ * ‖f‖ ^ 2 := by
      simpa only [c, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
        hf.isHilbertFrame_dualFamily.isBesselFamily.tsum_le f
    exact ⟨c, hsum, hpt, htsum⟩
  · refine ⟨hf.isBesselFamily.synthesisCLM c, hf.isBesselFamily.hasSum_synthesisCLM c, ?_⟩
    have hle : ‖hf.isBesselFamily.synthesisCLM c‖ ≤ Real.sqrt B * ‖c‖ :=
      (hf.isBesselFamily.synthesisCLM.le_opNorm c).trans
        (mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_synthesisCLM_le (norm_nonneg c))
    calc ‖hf.isBesselFamily.synthesisCLM c‖ ^ 2
        ≤ (Real.sqrt B * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = B * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]

/-- **Theorem 2.4 (`\label{Atomic Decomposition}`, `main.tex:281–286`)**:
for every `ω ∈ 𝒜_2`, there exist `ε ∈ (0, 1 / 16)`, an `ε`-lattice `a`, and constants `C, B > 0`
giving the two-sided `ℓ^2` atomic decomposition
`f(z) = ∑_n c_n (1 - |a_n|^2)^2 |D(a_n, ε)|_ω^{-1/2} R_{a_n}(z)` in `L_h^2(ω)`. -/
theorem exists_atomic_decomposition_unweightedKernel (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ a : ℕ → ℂ, IsPseudoLattice ε a ∧
      ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
        (∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          ∃ c : lp (fun _ : ℕ ↦ ℂ) 2,
            HasSum (fun n : ℕ ↦ c n • unweightedKernelAtom ω ε a n) f ∧
              (∀ z ∈ Metric.ball (0 : ℂ) 1,
                HasSum (fun n : ℕ ↦ c n * unweightedKernelAtom ω ε a n z) (f z)) ∧
              ∑' n : ℕ, ‖c n‖ ^ 2 ≤ C * ‖f‖ ^ 2) ∧
        (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
            HasSum (fun n : ℕ ↦ c n • unweightedKernelAtom ω ε a n) f ∧
              ‖f‖ ^ 2 ≤ B * ‖c‖ ^ 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_pseudoLattice_atomic_unweightedKernel ω
  obtain ⟨C, B, hC, hB, hall⟩ := hbd ⟨hε₀.1, le_rfl⟩
  obtain ⟨a, ha⟩ := exists_isPseudoLattice hε₀.1 (hε₀.2.trans (by norm_num))
  exact ⟨ε₀, hε₀, a, ha, C, B, hC, hB, hall ha⟩

/-! ### 4. Norm Density of Bounded Harmonic Functions in `L_h^2(ω)` -/

/-- Every unweighted kernel element `R_z` (`unweightedKernelElem ω z`) is bounded on `𝔻`. -/
theorem isBoundedOnDisc_unweightedKernelElem (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (z : ℂ) :
    IsBoundedOnDisc (unweightedKernelElem ω z) := by
  rw [isBoundedOnDisc_iff]
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · refine ⟨2 * (1 - ‖z‖)⁻¹ ^ 2 + 1, fun ζ hζ ↦ ?_⟩
    rw [unweightedKernelElem_apply_of_mem ω hz hζ]
    exact Complex.norm_harmonicBergmanKernel_le hz hζ
  · refine ⟨0, fun ζ _ ↦ ?_⟩
    rw [unweightedKernelElem_of_notMem ω hz,
      Complex.DiskMeasureHarmonicBergmanSpace.zero_apply, norm_zero]

private lemma isBoundedOnDisc_finset_sum (ω : ℂ → ℝ≥0∞) {ι : Type*}
    (s : Finset ι) (g : ι → Complex.DiskMeasureHarmonicBergmanSpace 2 ω)
    (hg : ∀ i ∈ s, IsBoundedOnDisc (g i)) :
    IsBoundedOnDisc ((∑ i ∈ s, g i : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) : ℂ → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, isBoundedOnDisc_iff]
    exact ⟨0, fun _ _ ↦ by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, isBoundedOnDisc_iff]
    obtain ⟨M₁, hM₁⟩ := (isBoundedOnDisc_iff _).mp (hg i (Finset.mem_insert_self i s))
    obtain ⟨M₂, hM₂⟩ := (isBoundedOnDisc_iff _).mp
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    refine ⟨M₁ + M₂, fun z hz ↦ ?_⟩
    rw [Complex.DiskMeasureHarmonicBergmanSpace.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ z hz) (hM₂ z hz))

/-- Bounded harmonic functions in `L_h^2(ω)` form a norm-dense subset of `L_h^2(ω)`. -/
theorem dense_isBoundedOnDisc (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Dense {f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω | IsBoundedOnDisc f} := by
  rw [Metric.dense_iff]
  intro f r hr
  obtain ⟨ε, _, a, _, _, _, _, _, ⟨hdecomp, _⟩⟩ :=
    exists_atomic_decomposition_unweightedKernel ω
  obtain ⟨c, hsum, _, _⟩ := hdecomp f
  have htend := hsum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend r hr
  refine ⟨∑ n ∈ Finset.range N, c n • unweightedKernelAtom ω ε a n, ?_, ?_⟩
  · rw [mem_ball]; exact hN N le_rfl
  · refine isBoundedOnDisc_finset_sum ω (Finset.range N) _ fun n _ ↦ ?_
    obtain ⟨M, hM⟩ := (isBoundedOnDisc_iff _).mp (isBoundedOnDisc_unweightedKernelElem ω (a n))
    rw [isBoundedOnDisc_iff]
    set sc : ℂ := c n * (((1 - ‖a n‖ ^ 2) ^ 2 *
      ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    refine ⟨‖sc‖ * M, fun z hz ↦ ?_⟩
    have heq : (c n • unweightedKernelAtom ω ε a n) z = sc * unweightedKernelElem ω (a n) z := by
      rw [unweightedKernelAtom_def, Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
        Complex.DiskMeasureHarmonicBergmanSpace.real_smul_apply, ← mul_assoc]
    rw [heq, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)

end Papers.arxiv_1603_06085

