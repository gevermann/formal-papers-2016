module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Alldredge, Tobias Kyrion, "Robust
   Inversion Methods for Aerosol Spectroscopy", arXiv:1606.01293v2,
   https://arxiv.org/abs/1606.01293. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# FASP Physical Model, Bayesian MAP Formulation, Discretization, and Size Distributions

Formalization of the physical Beer–Lambert model (Section 1), the Bayesian/Tikhonov MAP quadratic
program and $\chi^2(N_l)$ noise residual expectation (Section 2), the Galerkin piecewise-linear
triangular basis and composite trapezoidal discretization (Section 5.1), and the log-normal,
Rosin–Rammler–Sperling–Bennet (RRSB), and Hedrih model particle-size distributions with their
exact modal radii and tail-truncation characterizations (Section 5.2.2) from
`RobustMethods.tex` (`arXiv:1606.01293v2`).

## Main declarations

- **FASP Beer–Lambert model (Section 1)**:
  `faspPathLength`, `faspCleanedIntensity`, `faspExtinction`, `gap_distance_invariant`,
  `beerLambert_iff_integral_eq`.
- **Bayesian MAP & Tikhonov QP correspondence (Section 2)**:
  `tikhonovHessian`, `tikhonovGrad`, `tikhonovObj`, `tikhonovObj_eq_qpObj_add`,
  `tikhonov_isQPPrimalOpt_iff`, `tikhonovPosteriorDensity`, `argmax_posterior_iff_isQPPrimalOpt`,
  `stdNoiseWeightedSq_hasLaw_chiSquared`, `stdNoiseWeightedSq_expectation_eq_card`.
- **Galerkin triangular basis & trapezoidal rule (Section 5.1)**:
  `triangularBasisFun`, `triangularBasisFun_apply_grid`, `triangularBasisFun_nonneg`,
  `triangularBasisFun_le_one`, `sum_triangularBasisFun_eq_one`,
  `continuousOn_triangularBasisFun_Icc`, `compositeTrapezoidal`, `galerkinKernelEntry`.
- **Model size distributions (Section 5.2.2)**:
  `logNormalSizeDist`, `logNormalSizeDist_mode`, `logNormalSizeDist_tail_iff`,
  `rrsbSizeDist`, `rrsbSizeDist_mode`, `rrsbSizeDist_tail_iff`,
  `hedrihSizeDist`, `hedrihSizeDist_mode`, `hedrihSizeDist_strictMonoOn_tail`.

## Source correspondence

- Section 1 (Equations (1.1)–(1.2)): Beer–Lambert inversion and gap-distance invariance.
- Section 2 (Equations (2.1)–(2.5)): Tikhonov posterior, MAP QP equivalence, and $\chi^2(N_l)$
  residual law and expectation.
- Section 5.1 (Equations (5.1)–(5.3)): triangular basis functions and composite trapezoidal Galerkin
  matrix.
- Section 5.2.2 (Equations (5.4)–(5.7)): log-normal, RRSB, and Hedrih distributions, modal radii,
  and tail-truncation criteria.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1606_01293

/-! ### 1. FASP Measurement Device and Beer–Lambert Law (Section 1) -/

section FASPDevice

/-- Effective aerosol measurement path length `geomLen - gasLen` after subtracting the
protective-gas-floated fiber-end section `gasLen`. -/
def faspPathLength (geomLen gasLen : ℝ) : ℝ := geomLen - gasLen

lemma faspPathLength_def (geomLen gasLen : ℝ) :
    faspPathLength geomLen gasLen = geomLen - gasLen := rfl

/-- Intensity cleaned from ambient-radiation detector offset: `measured - offset`. -/
def faspCleanedIntensity (measured offset : ℝ) : ℝ := measured - offset

lemma faspCleanedIntensity_def (measured offset : ℝ) :
    faspCleanedIntensity measured offset = measured - offset := rfl

/-- Extinction data `e(l) = -(log I_long - log I_short) / (L_long - L_short)` from Beer–Lambert
intensities and path lengths. -/
noncomputable def faspExtinction (iLong iShort lLong lShort : ℝ) : ℝ :=
  -(Real.log iLong - Real.log iShort) / (lLong - lShort)

lemma faspExtinction_def (iLong iShort lLong lShort : ℝ) :
    faspExtinction iLong iShort lLong lShort =
      -(Real.log iLong - Real.log iShort) / (lLong - lShort) := rfl

/-- Subtracting the same protective-gas length `x` from both geometric paths leaves the
measurement gap `L_long - L_short` invariant. -/
theorem gap_distance_invariant (gLong gShort x : ℝ) :
    faspPathLength gLong x - faspPathLength gShort x = gLong - gShort := by
  simp only [faspPathLength_def]; ring

/-- Equivalence between the Beer–Lambert law and the linear extinction integral equation
`\int_0^\infty k(r, l) n(r) dr = e(l)` when intensities are positive and `lLong ≠ lShort`. -/
theorem beerLambert_iff_integral_eq {k n : ℝ → ℝ} {iLong iShort lLong lShort : ℝ}
    (hLong : 0 < iLong) (hShort : 0 < iShort) (hgap : lLong - lShort ≠ 0) :
    iLong = iShort * Real.exp (-(lLong - lShort) * ∫ r in Set.Ioi (0 : ℝ), k r * n r) ↔
      ∫ r in Set.Ioi (0 : ℝ), k r * n r = faspExtinction iLong iShort lLong lShort := by
  set I := ∫ r in Set.Ioi (0 : ℝ), k r * n r
  rw [faspExtinction_def, eq_div_iff hgap]
  constructor
  · intro h
    have hdiv : iLong / iShort = Real.exp (-(lLong - lShort) * I) := by
      rw [h, mul_div_cancel_left₀ _ hShort.ne']
    have hlog := congrArg Real.log hdiv
    rw [Real.log_div hLong.ne' hShort.ne', Real.log_exp] at hlog
    linarith
  · intro h
    have hexp : -(lLong - lShort) * I = Real.log iLong - Real.log iShort := by linarith
    calc
      iLong = iShort * (iLong / iShort) := by field_simp [hShort.ne']
      _ = iShort * Real.exp (Real.log (iLong / iShort)) := by
        rw [Real.exp_log (div_pos hLong hShort)]
      _ = iShort * Real.exp (Real.log iLong - Real.log iShort) := by
        rw [Real.log_div hLong.ne' hShort.ne']
      _ = iShort * Real.exp (-(lLong - lShort) * I) := by rw [← hexp]

end FASPDevice

/-! ### 2. Bayesian MAP Equivalence and Chi-Squared Residual Expectation (Section 2) -/

section BayesianMAP

variable {ι ι_l κ : Type*}

/-- Tikhonov Hessian `Kᵀ K + γ I` of the quadratic program (3.1). -/
noncomputable def tikhonovHessian [Fintype ι_l] [DecidableEq ι] (K : Matrix ι_l ι ℝ) (γ : ℝ) :
    Matrix ι ι ℝ :=
  Kᵀ * K + γ • (1 : Matrix ι ι ℝ)

lemma tikhonovHessian_def [Fintype ι_l] [DecidableEq ι] (K : Matrix ι_l ι ℝ) (γ : ℝ) :
    tikhonovHessian K γ = Kᵀ * K + γ • (1 : Matrix ι ι ℝ) := rfl

/-- Tikhonov linear gradient vector `-Kᵀ r` of the quadratic program (3.1). -/
def tikhonovGrad [Fintype ι_l] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ) : ι → ℝ := -(Kᵀ *ᵥ r)

lemma tikhonovGrad_def [Fintype ι_l] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ) :
    tikhonovGrad K r = -(Kᵀ *ᵥ r) := rfl

/-- The Tikhonov objective `(1/2) ‖K n - r‖₂² + (1/2) γ ‖n‖₂²` from Equation (3.1). -/
noncomputable def tikhonovObj [Fintype ι] [Fintype ι_l] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (γ : ℝ) (n : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ n - r)‖ ^ 2 + (1 / 2 : ℝ) * γ * ‖WithLp.toLp 2 n‖ ^ 2

lemma tikhonovObj_def [Fintype ι] [Fintype ι_l] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (γ : ℝ) (n : ι → ℝ) :
    tikhonovObj K r γ n =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ n - r)‖ ^ 2 + (1 / 2 : ℝ) * γ * ‖WithLp.toLp 2 n‖ ^ 2 :=
  rfl

/-- Exact algebraic identification between `tikhonovObj` and `Optimization.qpObj`, differing only
by the constant `(1/2) ‖r‖₂²`. -/
theorem tikhonovObj_eq_qpObj_add [Fintype ι] [Fintype ι_l] [DecidableEq ι] (K : Matrix ι_l ι ℝ)
    (r : ι_l → ℝ) (γ : ℝ) (n : ι → ℝ) :
    tikhonovObj K r γ n =
      Optimization.qpObj (tikhonovHessian K γ) (tikhonovGrad K r) n +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 r‖ ^ 2 := by
  have hnorm_res : ‖WithLp.toLp 2 (K *ᵥ n - r)‖ ^ 2 =
      n ⬝ᵥ ((Kᵀ * K) *ᵥ n) - 2 * ((Kᵀ *ᵥ r) ⬝ᵥ n) + r ⬝ᵥ r := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : ∑ i : ι_l, ‖(WithLp.toLp 2 (K *ᵥ n - r)).ofLp i‖ ^ 2 =
        (K *ᵥ n - r) ⬝ᵥ (K *ᵥ n - r) := by
      simp only [Real.norm_eq_abs, sq_abs, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ sq _
    rw [hdot, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have h1 : (K *ᵥ n) ⬝ᵥ (K *ᵥ n) = n ⬝ᵥ ((Kᵀ * K) *ᵥ n) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, dotProduct_comm]
    have h2 : r ⬝ᵥ (K *ᵥ n) = (Kᵀ *ᵥ r) ⬝ᵥ n := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    have h3 : (K *ᵥ n) ⬝ᵥ r = (Kᵀ *ᵥ r) ⬝ᵥ n := by
      rw [dotProduct_comm, h2]
    rw [h1, h2, h3]; ring
  have hnorm_n : ‖WithLp.toLp 2 n‖ ^ 2 = n ⬝ᵥ n := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  have hnorm_r : ‖WithLp.toLp 2 r‖ ^ 2 = r ⬝ᵥ r := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  rw [tikhonovObj_def, Optimization.qpObj_def, tikhonovHessian_def, tikhonovGrad_def,
    add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, neg_dotProduct,
    smul_eq_mul, hnorm_res, hnorm_n, hnorm_r]
  ring

/-- Minimizing `tikhonovObj K r γ` over the linear-inequality feasible set `C n ≤ b` is
equivalent to `Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b`. -/
theorem tikhonov_isQPPrimalOpt_iff [Fintype ι] [Fintype ι_l] [DecidableEq ι] (K : Matrix ι_l ι ℝ)
    (r : ι_l → ℝ) (γ : ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ι → ℝ) :
    Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b n ↔
      Optimization.IsQPFeasible C b n ∧
        ∀ m, Optimization.IsQPFeasible C b m → tikhonovObj K r γ n ≤ tikhonovObj K r γ m := by
  rw [Optimization.isQPPrimalOpt_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun m _ ↦ ?_
  rw [tikhonovObj_eq_qpObj_add, tikhonovObj_eq_qpObj_add]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Unnormalized Tikhonov posterior density (2.4) supported on `C n ≤ b`. -/
noncomputable def tikhonovPosteriorDensity [Fintype ι] [Fintype ι_l] (K : Matrix ι_l ι ℝ)
    (r : ι_l → ℝ) (γ : ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ι → ℝ) : ℝ := by
  classical
  exact if Optimization.IsQPFeasible C b n then Real.exp (-tikhonovObj K r γ n) else 0

lemma tikhonovPosteriorDensity_def [Fintype ι] [Fintype ι_l] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (γ : ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ι → ℝ) :
    tikhonovPosteriorDensity K r γ C b n =
      by classical
        exact if Optimization.IsQPFeasible C b n then Real.exp (-tikhonovObj K r γ n) else 0 :=
  rfl

/-- Maximizing the unnormalized posterior density (2.4) over `ℝ^ι` (at a feasible
candidate `n`) is equivalent to solving the MAP quadratic program (2.5). -/
theorem argmax_posterior_iff_isQPPrimalOpt [Fintype ι] [Fintype ι_l] [DecidableEq ι]
    (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ) (γ : ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ι → ℝ) :
    (Optimization.IsQPFeasible C b n ∧
      ∀ m, tikhonovPosteriorDensity K r γ C b m ≤ tikhonovPosteriorDensity K r γ C b n) ↔
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b n := by
  classical
  rw [tikhonov_isQPPrimalOpt_iff]
  refine and_congr_right fun hn ↦ ⟨fun hmax m hm ↦ ?_, fun hmin m ↦ ?_⟩
  · have hle := hmax m
    rw [tikhonovPosteriorDensity_def, tikhonovPosteriorDensity_def, ite_eq_left hm,
      ite_eq_left hn, Real.exp_le_exp, neg_le_neg_iff] at hle
    exact hle
  · by_cases hm : Optimization.IsQPFeasible C b m
    · rw [tikhonovPosteriorDensity_def, tikhonovPosteriorDensity_def, ite_eq_left hm,
        ite_eq_left hn, Real.exp_le_exp, neg_le_neg_iff]
      exact hmin m hm
    · rw [tikhonovPosteriorDensity_def, tikhonovPosteriorDensity_def, ite_eq_right hm,
        ite_eq_left hn]
      exact (Real.exp_pos _).le

/-- Standardized residual sum of squares of independent Gaussian measurements `e_i ~ N(μ_i, σ_i²)`
(`σ_i > 0`) follows the `χ²(N_l)` distribution (Section 2, following Equation (2.5)). -/
theorem stdNoiseWeightedSq_hasLaw_chiSquared [Fintype ι_l] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e : ι_l → Ω → ℝ} {μ σ : ι_l → ℝ} (hσ : ∀ i, 0 < σ i) (hindep : iIndepFun e P)
    (hlaw : ∀ i, HasLaw (e i) (gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω ↦ ∑ i : ι_l, ((e i ω - μ i) / σ i) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι_l)) P := by
  let Z : ι_l → Ω → ℝ := fun i ω ↦ (e i ω - μ i) / σ i
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun i x ↦ (x - μ i) / σ i) fun i ↦ by fun_prop
  have hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦ by
    have h1 := gaussianReal_div_const (gaussianReal_sub_const (hlaw i) (μ i)) (σ i)
    have hmean : (μ i - μ i) / σ i = 0 := by rw [sub_self, zero_div]
    have hne : NNReal.mk ((σ i) ^ 2) (sq_nonneg _) ≠ 0 := by
      intro h0
      exact pow_ne_zero 2 (hσ i).ne' (congrArg NNReal.toReal h0)
    have hvar : NNReal.mk ((σ i) ^ 2) (sq_nonneg _) / NNReal.mk ((σ i) ^ 2) (sq_nonneg _) = 1 :=
      div_self hne
    rw [hmean] at h1
    change HasLaw (Z i)
      (gaussianReal 0 (NNReal.mk ((σ i) ^ 2) (sq_nonneg _) / NNReal.mk ((σ i) ^ 2) (sq_nonneg _)))
      P at h1
    rwa [hvar] at h1
  exact TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hZ_indep hZ_law

/-- Expected standardized squared residual equals the number of wavelengths `N_l`
(Section 2, following Equation (2.5)). -/
theorem stdNoiseWeightedSq_expectation_eq_card [Fintype ι_l] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e : ι_l → Ω → ℝ} {μ σ : ι_l → ℝ} (hσ : ∀ i, 0 < σ i) (hindep : iIndepFun e P)
    (hlaw : ∀ i, HasLaw (e i) (gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg _⟩) P) :
    ∫ ω, (∑ i : ι_l, ((e i ω - μ i) / σ i) ^ 2) ∂P = (Fintype.card ι_l : ℝ) := by
  have hchi := stdNoiseWeightedSq_hasLaw_chiSquared hσ hindep hlaw
  rw [hchi.integral_eq, TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg _)]

end BayesianMAP

/-! ### 3. Galerkin Triangular Basis and Composite Trapezoidal Discretization (Section 5.1) -/

section GalerkinBasis

/-- Piecewise-linear triangular (hat) basis function `b_k(r)` on a strictly increasing collocation
grid `c : Fin m → ℝ`, supported on `[c_{k-1}, c_{k+1}] ∩ [c_0, c_{m-1}]`
(Equation (5.2)). -/
noncomputable def triangularBasisFun {m : ℕ} (c : Fin m → ℝ) (k : Fin m) (r : ℝ) : ℝ :=
  if r ≤ c k then
    if hk : 0 < k.1 then max 0 ((r - c ⟨k.1 - 1, by omega⟩) / (c k - c ⟨k.1 - 1, by omega⟩))
    else if r = c k then 1 else 0
  else
    if hkn : k.1 + 1 < m then max 0 ((c ⟨k.1 + 1, hkn⟩ - r) / (c ⟨k.1 + 1, hkn⟩ - c k))
    else 0

lemma triangularBasisFun_def {m : ℕ} (c : Fin m → ℝ) (k : Fin m) (r : ℝ) :
    triangularBasisFun c k r =
      if r ≤ c k then
        if hk : 0 < k.1 then max 0 ((r - c ⟨k.1 - 1, by omega⟩) / (c k - c ⟨k.1 - 1, by omega⟩))
        else if r = c k then 1 else 0
      else
        if hkn : k.1 + 1 < m then max 0 ((c ⟨k.1 + 1, hkn⟩ - r) / (c ⟨k.1 + 1, hkn⟩ - c k))
        else 0 := rfl

/-- Nonnegativity of the triangular basis function `b_k(r) ≥ 0`. -/
theorem triangularBasisFun_nonneg {m : ℕ} (c : Fin m → ℝ) (k : Fin m) (r : ℝ) :
    0 ≤ triangularBasisFun c k r := by
  rw [triangularBasisFun_def]
  split_ifs <;> simp

/-- Upper bound `b_k(r) ≤ 1` for strictly increasing grid nodes `c`. -/
theorem triangularBasisFun_le_one {m : ℕ} {c : Fin m → ℝ} (hc : StrictMono c)
    (k : Fin m) (r : ℝ) : triangularBasisFun c k r ≤ 1 := by
  rw [triangularBasisFun_def]
  split_ifs with hle hk heq hkn
  · refine max_le zero_le_one ?_
    have hden : 0 < c k - c ⟨k.1 - 1, by omega⟩ :=
      sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))
    rw [div_le_one hden]
    linarith
  · exact le_rfl
  · exact zero_le_one
  · refine max_le zero_le_one ?_
    have hden : 0 < c ⟨k.1 + 1, hkn⟩ - c k :=
      sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))
    rw [div_le_one hden]
    linarith
  · exact zero_le_one

/-- Kronecker delta property `b_k(c_j) = δ_{kj}` at the collocation grid points. -/
theorem triangularBasisFun_apply_grid {m : ℕ} {c : Fin m → ℝ} (hc : StrictMono c)
    (k j : Fin m) : triangularBasisFun c k (c j) = if k = j then 1 else 0 := by
  rw [triangularBasisFun_def]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hne : k ≠ j := hjk.ne'
    have hle : c j ≤ c k := (hc hjk).le
    rw [ite_eq_left hle, ite_eq_right hne]
    by_cases hk : 0 < k.1
    · rw [dite_eq_left hk]
      apply max_eq_left
      have hden : 0 < c k - c ⟨k.1 - 1, by omega⟩ :=
        sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))
      have hjle : j ≤ ⟨k.1 - 1, by omega⟩ := by
        change j.1 ≤ k.1 - 1
        exact Nat.le_sub_one_of_lt hjk
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc.monotone hjle)) hden.le
    · exfalso; change j.1 < k.1 at hjk; omega
  · rw [ite_eq_left (le_rfl : c j ≤ c j)]
    have h1 : (if j = j then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    rw [h1]
    by_cases hk : 0 < j.1
    · rw [dite_eq_left hk]
      have hden : c j - c ⟨j.1 - 1, by omega⟩ ≠ 0 :=
        (sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))).ne'
      rw [div_self hden, max_eq_right zero_le_one]
    · rw [dite_eq_right hk, ite_eq_left rfl]
  · have hne : k ≠ j := hkj.ne
    have hnot : ¬ c j ≤ c k := not_le_of_gt (hc hkj)
    rw [ite_eq_right hnot, ite_eq_right hne]
    by_cases hkn : k.1 + 1 < m
    · rw [dite_eq_left hkn]
      apply max_eq_left
      have hden : 0 < c ⟨k.1 + 1, hkn⟩ - c k :=
        sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))
      have hle : (⟨k.1 + 1, hkn⟩ : Fin m) ≤ j := by
        change k.1 + 1 ≤ j.1
        exact hkj
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc.monotone hle)) hden.le
    · rw [dite_eq_right hkn]

/-- Partition of unity: on `[c_0, c_{m-1}]` (`m ≥ 1`), the triangular basis functions sum to `1`.
-/
theorem sum_triangularBasisFun_eq_one {m : ℕ} (hm : 0 < m) {c : Fin m → ℝ} (hc : StrictMono c)
    {r : ℝ} (hr0 : c ⟨0, hm⟩ ≤ r) (hrm : r ≤ c ⟨m - 1, Nat.sub_lt hm one_pos⟩) :
    ∑ k : Fin m, triangularBasisFun c k r = 1 := by
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  by_cases hr_last : r = c lastIdx
  · subst hr_last
    simp_rw [triangularBasisFun_apply_grid hc]
    simp
  · have hlt : r < c lastIdx := lt_of_le_of_ne hrm hr_last
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≤ r
    have hSne : S.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
    let i := S.max' hSne
    have hi_isLt : i.1 < m := i.isLt
    have hi_le : c i ≤ r := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hi_lt_last : i.1 + 1 < m := by
      by_contra hge
      have hieq : i = lastIdx := Fin.ext (by change i.1 = m - 1; omega)
      rw [hieq] at hi_le
      linarith
    let i1 : Fin m := ⟨i.1 + 1, hi_lt_last⟩
    have hri1 : r < c i1 := by
      by_contra hnot
      push Not at hnot
      have hi1_mem : i1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle := S.le_max' i1 hi1_mem
      change i1.1 ≤ i.1 at hle
      have : i1.1 = i.1 + 1 := rfl
      omega
    have hzero : ∀ k : Fin m, k ≠ i → k ≠ i1 → triangularBasisFun c k r = 0 := by
      intro k hki hki1
      have hk_isLt : k.1 < m := k.isLt
      rw [triangularBasisFun_def]
      rcases lt_or_gt_of_ne hki with hk_lt | hk_gt
      · have hck_lt : c k < r := (hc hk_lt).trans_le hi_le
        rw [ite_eq_right (not_le_of_gt hck_lt)]
        by_cases hkn : k.1 + 1 < m
        · rw [dite_eq_left hkn]
          apply max_eq_left
          have hden : 0 < c ⟨k.1 + 1, hkn⟩ - c k :=
            sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))
          have hle_i : (⟨k.1 + 1, hkn⟩ : Fin m) ≤ i := by
            change k.1 + 1 ≤ i.1
            exact hk_lt
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hc.monotone hle_i).trans hi_le))
            hden.le
        · rw [dite_eq_right hkn]
      · have hk1_ge : i1 < k := Fin.mk_lt_mk.mpr (by
          have h1 : k.1 ≠ i.1 + 1 := fun heq ↦ hki1 (Fin.ext heq)
          have h2 : i.1 < k.1 := hk_gt
          omega)
        have hrc : r ≤ c k := (hri1.trans (hc hk1_ge)).le
        rw [ite_eq_left hrc]
        by_cases hk0 : 0 < k.1
        · rw [dite_eq_left hk0]
          apply max_eq_left
          have hden : 0 < c k - c ⟨k.1 - 1, by omega⟩ :=
            sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))
          have hi1_le : i1 ≤ ⟨k.1 - 1, by omega⟩ := by
            change i.1 + 1 ≤ k.1 - 1
            have h1 : i.1 + 1 < k.1 := hk1_ge
            omega
          exact div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (hri1.le.trans (hc.monotone hi1_le))) hden.le
        · exfalso
          have : i1.1 < k.1 := hk1_ge
          omega
    have hii1 : i ≠ i1 := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by change i.1 < i.1 + 1; omega))
    have hsum : ∑ k : Fin m, triangularBasisFun c k r =
        triangularBasisFun c i r + triangularBasisFun c i1 r := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k = i ∨ k = i1)]
      have hother : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ (k = i ∨ k = i1)),
          triangularBasisFun c k r = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hnot := (Finset.mem_filter.mp hk).2
          push Not at hnot
          exact hzero k hnot.1 hnot.2
      rw [hother, add_zero]
      have hpair : Finset.univ.filter (fun k ↦ k = i ∨ k = i1) = {i, i1} := by
        ext k; simp
      rw [hpair, Finset.sum_pair hii1]
    rw [hsum]
    rcases eq_or_lt_of_le hi_le with hri | hi_lt
    · rw [← hri]
      simp_rw [triangularBasisFun_apply_grid hc]
      simp [hii1.symm]
    · have hi_val : triangularBasisFun c i r = (c i1 - r) / (c i1 - c i) := by
        rw [triangularBasisFun_def, ite_eq_right (not_le_of_gt hi_lt), dite_eq_left hi_lt_last]
        apply max_eq_right
        exact div_nonneg (sub_nonneg.mpr hri1.le)
          (sub_nonneg.mpr (hc (Fin.mk_lt_mk.mpr (by change i.1 < i.1 + 1; omega))).le)
      have hi1_val : triangularBasisFun c i1 r = (r - c i) / (c i1 - c i) := by
        rw [triangularBasisFun_def, ite_eq_left hri1.le]
        rw [dite_eq_left (by change 0 < i.1 + 1; omega)]
        apply max_eq_right
        exact div_nonneg (sub_nonneg.mpr hi_lt.le)
          (sub_nonneg.mpr (hc (Fin.mk_lt_mk.mpr (by change i.1 < i.1 + 1; omega))).le)
      have hden : c i1 - c i ≠ 0 :=
        (sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by change i.1 < i.1 + 1; omega)))).ne'
      rw [hi_val, hi1_val, ← add_div]
      field_simp [hden]
      ring

/-- Continuity of `triangularBasisFun c k` on the interval `[c_0, c_{m-1}]`. -/
theorem continuousOn_triangularBasisFun_Icc {m : ℕ} (hm : 0 < m) {c : Fin m → ℝ}
    (hc : StrictMono c) (k : Fin m) :
    ContinuousOn (triangularBasisFun c k)
      (Set.Icc (c ⟨0, hm⟩) (c ⟨m - 1, Nat.sub_lt hm one_pos⟩)) := by
  let firstIdx : Fin m := ⟨0, hm⟩
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  let a := c firstIdx
  let b := c lastIdx
  have hk_isLt : k.1 < m := k.isLt
  have hL : ContinuousOn (triangularBasisFun c k) (Set.Icc a (c k)) := by
    by_cases hk : 0 < k.1
    · have heq : Set.EqOn (triangularBasisFun c k)
          (fun r ↦ max 0 ((r - c ⟨k.1 - 1, by omega⟩) / (c k - c ⟨k.1 - 1, by omega⟩)))
          (Set.Icc a (c k)) := fun r hr ↦ by
        rw [triangularBasisFun_def, ite_eq_left hr.2, dite_eq_left hk]
      exact ContinuousOn.congr (by fun_prop) heq
    · have hk0 : k = firstIdx := Fin.ext (by change k.1 = 0; omega)
      have heq : Set.EqOn (triangularBasisFun c k) (fun _ ↦ (1 : ℝ)) (Set.Icc a (c k)) := by
        intro r hr
        have hrk : r = c k := le_antisymm hr.2 (by simpa [a, hk0] using hr.1)
        rw [hrk, triangularBasisFun_apply_grid hc, ite_eq_left rfl]
      exact ContinuousOn.congr continuousOn_const heq
  have hR : ContinuousOn (triangularBasisFun c k) (Set.Icc (c k) b) := by
    by_cases hkn : k.1 + 1 < m
    · have heq : Set.EqOn (triangularBasisFun c k)
          (fun r ↦ max 0 ((c ⟨k.1 + 1, hkn⟩ - r) / (c ⟨k.1 + 1, hkn⟩ - c k)))
          (Set.Icc (c k) b) := fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hlt
        · dsimp only
          rw [triangularBasisFun_apply_grid hc, ite_eq_left rfl]
          have hden : c ⟨k.1 + 1, hkn⟩ - c k ≠ 0 :=
            (sub_pos.mpr (hc (Fin.mk_lt_mk.mpr (by omega)))).ne'
          rw [div_self hden, max_eq_right zero_le_one]
        · rw [triangularBasisFun_def, ite_eq_right (not_le_of_gt hlt), dite_eq_left hkn]
      exact ContinuousOn.congr (by fun_prop) heq
    · have hkm : k = lastIdx := Fin.ext (by change k.1 = m - 1; omega)
      have heq : Set.EqOn (triangularBasisFun c k) (fun _ ↦ (1 : ℝ)) (Set.Icc (c k) b) := by
        intro r hr
        have hrk : r = c k := le_antisymm (by simpa [b, hkm] using hr.2) hr.1
        rw [hrk, triangularBasisFun_apply_grid hc, ite_eq_left rfl]
      exact ContinuousOn.congr continuousOn_const heq
  have hack : a ≤ c k := hc.monotone (Fin.mk_le_mk.mpr (by omega))
  have hckb : c k ≤ b := hc.monotone (Fin.mk_le_mk.mpr (by change k.1 ≤ m - 1; omega))
  have hunion : Set.Icc a b = Set.Icc a (c k) ∪ Set.Icc (c k) b := by
    ext r; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro hr
      rcases le_total r (c k) with h | h
      · exact Or.inl ⟨hr.1, h⟩
      · exact Or.inr ⟨h, hr.2⟩
    · rintro (hr | hr)
      · exact ⟨hr.1, hr.2.trans hckb⟩
      · exact ⟨hack.trans hr.1, hr.2⟩
  rw [hunion]
  exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc

/-- Composite trapezoidal quadrature rule on an ordered integration grid `r : Fin (n + 1) → ℝ`. -/
noncomputable def compositeTrapezoidal {n : ℕ} (r : Fin (n + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ((r i.succ - r i.castSucc) / 2) * (f (r i.castSucc) + f (r i.succ))

lemma compositeTrapezoidal_def {n : ℕ} (r : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    compositeTrapezoidal r f =
      ∑ i : Fin n, ((r i.succ - r i.castSucc) / 2) * (f (r i.castSucc) + f (r i.succ)) := rfl

/-- Galerkin kernel matrix entry `(K_N)_{i, k}` obtained by applying the composite trapezoidal rule
on integration grid `r` to `k(·, l_i) * b_k(·)` for interior triangular basis functions `b_{k+1}`
with zero boundary conditions (`n_0 = n_{m-1} = 0`, Equations (5.2)–(5.3)). -/
noncomputable def galerkinKernelEntry {nr m : ℕ} (rGrid : Fin (nr + 1) → ℝ)
    (cGrid : Fin (m + 2) → ℝ) (kFun : ℝ → ℝ → ℝ) (wl : ℝ) (k : Fin m) : ℝ :=
  compositeTrapezoidal rGrid fun r ↦
    kFun r wl * triangularBasisFun cGrid ⟨k.1 + 1, by omega⟩ r

lemma galerkinKernelEntry_def {nr m : ℕ} (rGrid : Fin (nr + 1) → ℝ)
    (cGrid : Fin (m + 2) → ℝ) (kFun : ℝ → ℝ → ℝ) (wl : ℝ) (k : Fin m) :
    galerkinKernelEntry rGrid cGrid kFun wl k =
      compositeTrapezoidal rGrid fun r ↦
        kFun r wl * triangularBasisFun cGrid ⟨k.1 + 1, by omega⟩ r := rfl

end GalerkinBasis

/-! ### 4. Model Size Distributions, Modal Radii, and Tail Bounds (Section 5.2.2) -/

section ModelSizeDistributions

/-- Log-normal particle-size distribution (5.4) with amplitude `A`, log-scale
standard deviation `σ`, and geometric mean `μ`. -/
noncomputable def logNormalSizeDist (A σ μ r : ℝ) : ℝ :=
  A / (Real.sqrt (2 * Real.pi) * σ * r) *
    Real.exp (-((Real.log r - Real.log μ) ^ 2) / (2 * σ ^ 2))

lemma logNormalSizeDist_def (A σ μ r : ℝ) :
    logNormalSizeDist A σ μ r =
      A / (Real.sqrt (2 * Real.pi) * σ * r) *
        Real.exp (-((Real.log r - Real.log μ) ^ 2) / (2 * σ ^ 2)) := rfl

/-- Nonnegativity of `logNormalSizeDist` for positive parameters on `r > 0`. -/
theorem logNormalSizeDist_nonneg {A σ μ r : ℝ} (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hr : 0 ≤ r) :
    0 ≤ logNormalSizeDist A σ μ r := by
  rw [logNormalSizeDist_def]; positivity

/-- Global modal radius `r_mod = μ * exp (-σ²) = exp (log μ - σ²)` of `logNormalSizeDist` on
`(0, ∞)` (Section 5.2.2). -/
theorem logNormalSizeDist_mode {A σ μ r : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hμ : 0 < μ)
    (hr : 0 < r) :
    logNormalSizeDist A σ μ r ≤ logNormalSizeDist A σ μ (μ * Real.exp (-σ ^ 2)) := by
  rw [logNormalSizeDist_def, logNormalSizeDist_def]
  set C := A / (Real.sqrt (2 * Real.pi) * σ)
  have hC : 0 < C := div_pos hA (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)
  have hrw : ∀ t : ℝ, 0 < t →
      A / (Real.sqrt (2 * Real.pi) * σ * t) *
        Real.exp (-((Real.log t - Real.log μ) ^ 2) / (2 * σ ^ 2)) =
      C * Real.exp (-(Real.log t) - (Real.log t - Real.log μ) ^ 2 / (2 * σ ^ 2)) := by
    intro t ht
    rw [Real.exp_sub, Real.exp_neg, Real.exp_log ht, neg_div, Real.exp_neg]
    simp only [C]
    have hsq : Real.sqrt (2 * Real.pi) * σ ≠ 0 := by positivity
    field_simp [hsq, ht.ne']
  have hrmod : 0 < μ * Real.exp (-σ ^ 2) := mul_pos hμ (Real.exp_pos _)
  rw [hrw r hr, hrw _ hrmod]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hsq : 0 ≤ (Real.log r - (Real.log μ - σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by positivity
  have hid : -(Real.log μ + -σ ^ 2) - ((Real.log μ + -σ ^ 2) - Real.log μ) ^ 2 / (2 * σ ^ 2) -
      (-(Real.log r) - (Real.log r - Real.log μ) ^ 2 / (2 * σ ^ 2)) =
      (Real.log r - (Real.log μ - σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']; ring
  linarith

/-- Equivalence for the tail truncation criterion `n(r_max) ≤ Tol` (Equation (5.7), Section 5.2.2)
of `logNormalSizeDist` in the regime `0 < μ ≤ r_max` where `√(2π) * r_max * σ * Tol ≤ A`. -/
theorem logNormalSizeDist_tail_iff {A σ μ rMax tol : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (hμ : 0 < μ) (hrMax : 0 < rMax) (htol : 0 < tol) (hμ_le : μ ≤ rMax)
    (hbound : Real.sqrt (2 * Real.pi) * rMax * σ * tol ≤ A) :
    logNormalSizeDist A σ μ rMax ≤ tol ↔
      μ ≤ rMax * Real.exp (-Real.sqrt (-2 * σ ^ 2 *
        Real.log (Real.sqrt (2 * Real.pi) * rMax * σ * tol / A))) := by
  set P := Real.sqrt (2 * Real.pi) * σ * rMax
  have hP : 0 < P := mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ) hrMax
  set q := Real.sqrt (2 * Real.pi) * rMax * σ * tol / A
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 := (div_le_one hA).mpr hbound
  have hlog_np : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le)
  have harg_nn : 0 ≤ -2 * σ ^ 2 * Real.log q := by nlinarith [sq_nonneg σ]
  rw [logNormalSizeDist_def]
  have h1 : A / P * Real.exp (-((Real.log rMax - Real.log μ) ^ 2) / (2 * σ ^ 2)) ≤ tol ↔
      Real.exp (-((Real.log rMax - Real.log μ) ^ 2) / (2 * σ ^ 2)) ≤ q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hP, mul_comm A, ← le_div_iff₀ hA,
      show tol * P / A = q by simp only [P, q]; ring]
  have h2 : Real.exp (-((Real.log rMax - Real.log μ) ^ 2) / (2 * σ ^ 2)) ≤ q ↔
      -2 * σ ^ 2 * Real.log q ≤ (Real.log rMax - Real.log μ) ^ 2 := by
    rw [← Real.exp_log hq_pos, Real.exp_le_exp, Real.exp_log hq_pos, neg_div]
    constructor <;> intro h
    · have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * σ ^ 2)
      have hl : 2 * σ ^ 2 * -((Real.log rMax - Real.log μ) ^ 2 / (2 * σ ^ 2)) =
          -((Real.log rMax - Real.log μ) ^ 2) := by field_simp [hσ.ne']
      linarith
    · have hdiv := div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2 * σ ^ 2)
      have hl : (-2 * σ ^ 2 * Real.log q) / (2 * σ ^ 2) = -Real.log q := by field_simp [hσ.ne']
      linarith
  have hdiff_nn : 0 ≤ Real.log rMax - Real.log μ :=
    sub_nonneg.mpr (Real.log_le_log hμ hμ_le)
  have h3 : -2 * σ ^ 2 * Real.log q ≤ (Real.log rMax - Real.log μ) ^ 2 ↔
      Real.sqrt (-2 * σ ^ 2 * Real.log q) ≤ Real.log rMax - Real.log μ :=
    (Real.sqrt_le_left hdiff_nn).symm
  have h4 : Real.sqrt (-2 * σ ^ 2 * Real.log q) ≤ Real.log rMax - Real.log μ ↔
      μ ≤ rMax * Real.exp (-Real.sqrt (-2 * σ ^ 2 * Real.log q)) := by
    rw [← Real.log_le_log_iff hμ (by positivity),
      Real.log_mul hrMax.ne' (Real.exp_pos _).ne', Real.log_exp]
    constructor <;> intro h <;> linarith
  exact h1.trans (h2.trans (h3.trans h4))

/-- Rosin–Rammler–Sperling–Bennet (RRSB) particle-size distribution (5.5). -/
noncomputable def rrsbSizeDist (A N ν r : ℝ) : ℝ :=
  (A * N / ν) * (r / ν) ^ (N - 1) * Real.exp (-((r / ν) ^ N))

lemma rrsbSizeDist_def (A N ν r : ℝ) :
    rrsbSizeDist A N ν r = (A * N / ν) * (r / ν) ^ (N - 1) * Real.exp (-((r / ν) ^ N)) := rfl

/-- Modal radius `r_mod = ν ((N - 1) / N)^(1 / N)` of the RRSB distribution for `N > 1` on
`(0, ∞)` (Section 5.2.2). -/
theorem rrsbSizeDist_mode {A N ν r : ℝ} (hA : 0 < A) (hN : 1 < N) (hν : 0 < ν) (hr : 0 < r) :
    rrsbSizeDist A N ν r ≤ rrsbSizeDist A N ν (ν * ((N - 1) / N) ^ (1 / N)) := by
  have hNpos : 0 < N := by linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hc_pos : 0 < (N - 1) / N := div_pos hNm1 hNpos
  set rMod := ν * ((N - 1) / N) ^ (1 / N)
  have hrMod_pos : 0 < rMod := mul_pos hν (Real.rpow_pos_of_pos hc_pos _)
  rw [rrsbSizeDist_def, rrsbSizeDist_def]
  set u := (r / ν) ^ N
  set u₀ := (N - 1) / N
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hr hν) _
  have hu₀_eq : (rMod / ν) ^ N = u₀ := by
    simp only [rMod, u₀]
    rw [mul_div_cancel_left₀ _ hν.ne', ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hNpos.ne',
      Real.rpow_one]
  have hpow_eq : ∀ t : ℝ, 0 < t → (t / ν) ^ (N - 1) = ((t / ν) ^ N) ^ ((N - 1) / N) := by
    intro t ht
    rw [← Real.rpow_mul (div_pos ht hν).le]
    congr 1; field_simp [hNpos.ne']
  rw [hpow_eq r hr, hpow_eq rMod hrMod_pos, hu₀_eq, mul_assoc (A * N / ν), mul_assoc (A * N / ν)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hA.le hNpos.le) hν.le)
  have hlog : Real.log u - Real.log u₀ ≤ u / u₀ - 1 := by
    rw [← Real.log_div hu_pos.ne' hc_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu_pos hc_pos)
  have hlin : (N - 1) / N * (Real.log u - Real.log u₀) ≤ u - u₀ := by
    calc (N - 1) / N * (Real.log u - Real.log u₀)
        ≤ u₀ * (u / u₀ - 1) := mul_le_mul_of_nonneg_left hlog hc_pos.le
      _ = u - u₀ := by field_simp [hc_pos.ne']
  have hexp_pos : 0 < u ^ ((N - 1) / N) * Real.exp (-u) :=
    mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.exp_pos _)
  have hexp_pos0 : 0 < u₀ ^ ((N - 1) / N) * Real.exp (-u₀) :=
    mul_pos (Real.rpow_pos_of_pos hc_pos _) (Real.exp_pos _)
  rw [← Real.log_le_log_iff hexp_pos hexp_pos0,
    Real.log_mul (Real.rpow_pos_of_pos hu_pos _).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hc_pos _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hu_pos, Real.log_rpow hc_pos, Real.log_exp, Real.log_exp]
  linarith

/-- Equivalence for the tail truncation criterion `n(r_max) ≤ Tol` (Equation (5.7),
Section 5.2.2) of the RRSB distribution when `p_k > 1` solves
`p_k exp (-p_k) = r_max * Tol / (A * N)` and `0 < ν ≤ r_max`. -/
theorem rrsbSizeDist_tail_iff {A N ν rMax tol pk : ℝ} (hA : 0 < A) (hN : 0 < N)
    (hν : 0 < ν) (hrMax : 0 < rMax) (hν_le : ν ≤ rMax) (hpk : 1 < pk)
    (hpk_eq : pk * Real.exp (-pk) = rMax * tol / (A * N)) :
    rrsbSizeDist A N ν rMax ≤ tol ↔ ν ≤ rMax * pk ^ (-(1 / N)) := by
  set p := (rMax / ν) ^ N
  have hp_ge_one : 1 ≤ p :=
    Real.one_le_rpow ((one_le_div hν).mpr hν_le) hN.le
  have hr_eq : rrsbSizeDist A N ν rMax = (A * N / rMax) * (p * Real.exp (-p)) := by
    rw [rrsbSizeDist_def]
    have hpow : (rMax / ν) ^ (N - 1) = p / (rMax / ν) := by
      rw [Real.rpow_sub (div_pos hrMax hν), Real.rpow_one]
    rw [hpow, show -((rMax / ν) ^ N) = -p from rfl]
    field_simp [hrMax.ne', hν.ne']
  rw [hr_eq]
  have h1 : (A * N / rMax) * (p * Real.exp (-p)) ≤ tol ↔
      p * Real.exp (-p) ≤ pk * Real.exp (-pk) := by
    rw [hpk_eq]
    have hANr : 0 < A * N / rMax := div_pos (mul_pos hA hN) hrMax
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_left h (inv_pos.mpr hANr).le
      rwa [← mul_assoc, inv_mul_cancel₀ hANr.ne', one_mul,
        show (A * N / rMax)⁻¹ * tol = rMax * tol / (A * N) by
          field_simp [hA.ne', hN.ne', hrMax.ne']] at this
    · have := mul_le_mul_of_nonneg_left h hANr.le
      rwa [show A * N / rMax * (rMax * tol / (A * N)) = tol by
        field_simp [hA.ne', hN.ne', hrMax.ne']] at this
  have h2 : p * Real.exp (-p) ≤ pk * Real.exp (-pk) ↔ pk ≤ p := by
    have hanti : StrictAntiOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ici 1) := by
      intro x hx y hy hxy
      have hderiv : ∀ t ∈ Set.Icc x y,
          HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t := fun t _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
          (hasDerivAt_neg t).exp
        have hmul := hd1.mul hd2
        have heq : 1 * Real.exp (-t) + t * (Real.exp (-t) * (-1)) = (1 - t) * Real.exp (-t) := by
          ring
        exact heq ▸ hmul
      have hlt_sub : y * Real.exp (-y) - x * Real.exp (-x) < 0 := by
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s * Real.exp (-s))
          (fun s ↦ (1 - s) * Real.exp (-s)) hxy
          (continuousOn_id.mul (Real.continuous_exp.comp continuous_neg).continuousOn)
          (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
        have hc1 : 1 < c := lt_of_le_of_lt hx hc.1
        have hneg_d : (1 - c) * Real.exp (-c) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
        have hsub_pos : 0 < y - x := sub_pos.mpr hxy
        have hdiv : (y * Real.exp (-y) - x * Real.exp (-x)) / (y - x) < 0 := hce ▸ hneg_d
        exact (div_neg_iff.mp hdiv).elim (fun h ↦ absurd hsub_pos h.2.not_gt) (fun h ↦ h.1)
      linarith
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      exact (not_le_of_gt (hanti hp_ge_one hpk.le hlt)) hle
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hanti hpk.le hp_ge_one hlt).le
  have h3 : pk ≤ p ↔ ν ≤ rMax * pk ^ (-(1 / N)) := by
    have hpk_pos : 0 < pk := by linarith
    have hinvN : 0 < 1 / N := one_div_pos.mpr hN
    have hpow : (pk ≤ (rMax / ν) ^ N) ↔ pk ^ (1 / N) ≤ rMax / ν := by
      constructor <;> intro h
      · simpa only [← Real.rpow_mul (div_pos hrMax hν).le, mul_one_div_cancel hN.ne',
          Real.rpow_one] using Real.rpow_le_rpow hpk_pos.le h hinvN.le
      · simpa only [← Real.rpow_mul hpk_pos.le, one_div_mul_cancel hN.ne',
          Real.rpow_one] using Real.rpow_le_rpow (Real.rpow_pos_of_pos hpk_pos _).le h hN.le
    rw [hpow, le_div_iff₀ hν, Real.rpow_neg hpk_pos.le]
    have hpk_rpow : 0 < pk ^ (1 / N) := Real.rpow_pos_of_pos hpk_pos _
    constructor <;> intro h
    · exact (le_mul_inv_iff₀ hpk_rpow).mpr (by linarith)
    · linarith [(le_mul_inv_iff₀ hpk_rpow).mp h]
  exact h1.trans (h2.trans h3)

/-- Hedrih particle-size distribution (5.6) with amplitude `A` and scale `η`. -/
noncomputable def hedrihSizeDist (A η r : ℝ) : ℝ :=
  (128 * A * r ^ 3 / (3 * η ^ 4)) * Real.exp (-(4 * r) / η)

lemma hedrihSizeDist_def (A η r : ℝ) :
    hedrihSizeDist A η r = (128 * A * r ^ 3 / (3 * η ^ 4)) * Real.exp (-(4 * r) / η) := rfl

/-- Modal radius `r_mod = (3 / 4) * η` of the Hedrih distribution on `(0, ∞)`. -/
theorem hedrihSizeDist_mode {A η r : ℝ} (hA : 0 < A) (hη : 0 < η) (hr : 0 < r) :
    hedrihSizeDist A η r ≤ hedrihSizeDist A η ((3 / 4 : ℝ) * η) := by
  rw [hedrihSizeDist_def, hedrihSizeDist_def]
  set t := 4 * r / η
  have ht_pos : 0 < t := by positivity
  have ht_sub : Real.log t - Real.log 3 ≤ t / 3 - 1 := by
    rw [← Real.log_div ht_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hlog_ineq : 3 * Real.log t - t ≤ 3 * Real.log 3 - 3 := by linarith
  have hexp_ineq : t ^ 3 * Real.exp (-t) ≤ 3 ^ 3 * Real.exp (-3) := by
    have hp1 : 0 < t ^ 3 * Real.exp (-t) := mul_pos (pow_pos ht_pos 3) (Real.exp_pos _)
    have hp2 : 0 < (3 : ℝ) ^ 3 * Real.exp (-3) := mul_pos (by norm_num) (Real.exp_pos _)
    rw [← Real.log_le_log_iff hp1 hp2, Real.log_mul (pow_pos ht_pos 3).ne' (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow,
      Real.log_exp, Real.log_exp]
    push_cast; linarith
  have hrewrite1 : (128 * A * r ^ 3 / (3 * η ^ 4)) * Real.exp (-(4 * r) / η) =
      (2 * A / (3 * η)) * (t ^ 3 * Real.exp (-t)) := by
    simp only [t, neg_div]; field_simp [hη.ne']; ring
  have hrewrite2 : (128 * A * ((3 / 4 : ℝ) * η) ^ 3 / (3 * η ^ 4)) *
      Real.exp (-(4 * ((3 / 4 : ℝ) * η)) / η) =
      (2 * A / (3 * η)) * (3 ^ 3 * Real.exp (-3)) := by
    have hexp : -(4 * ((3 / 4 : ℝ) * η)) / η = -3 := by field_simp [hη.ne']
    rw [hexp]; field_simp [hη.ne']; ring
  rw [hrewrite1, hrewrite2]
  exact mul_le_mul_of_nonneg_left hexp_ineq (by positivity)

/-- For fixed `rMax > 0`, `η ↦ hedrihSizeDist A η rMax` is strictly increasing on
`(0, rMax]` (explaining the unique threshold `η_max` in Section 5.2.2). -/
theorem hedrihSizeDist_strictMonoOn_tail {A rMax : ℝ} (hA : 0 < A) (hrMax : 0 < rMax) :
    StrictMonoOn (fun η ↦ hedrihSizeDist A η rMax) (Set.Ioc 0 rMax) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h1pos : 0 < η₁ := hη₁.1
  have h2pos : 0 < η₂ := hη₂.1
  have h2le : η₂ ≤ rMax := hη₂.2
  have hf1 : 0 < hedrihSizeDist A η₁ rMax := by rw [hedrihSizeDist_def]; positivity
  have hf2 : 0 < hedrihSizeDist A η₂ rMax := by rw [hedrihSizeDist_def]; positivity
  rw [← Real.log_lt_log_iff hf1 hf2, hedrihSizeDist_def, hedrihSizeDist_def]
  have hlog : ∀ η : ℝ, 0 < η →
      Real.log ((128 * A * rMax ^ 3 / (3 * η ^ 4)) * Real.exp (-(4 * rMax) / η)) =
        Real.log (128 * A * rMax ^ 3 / 3) - 4 * Real.log η - 4 * (rMax / η) := by
    intro η hη
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      show 128 * A * rMax ^ 3 / (3 * η ^ 4) = (128 * A * rMax ^ 3 / 3) / η ^ 4 by ring,
      Real.log_div (by positivity) (pow_pos hη 4).ne', Real.log_pow]
    push_cast; ring
  rw [hlog η₁ h1pos, hlog η₂ h2pos]
  have hlog_bound : Real.log η₂ - Real.log η₁ < η₂ / η₁ - 1 := by
    rw [← Real.log_div h2pos.ne' h1pos.ne']
    exact Real.log_lt_sub_one_of_pos (div_pos h2pos h1pos)
      (ne_of_gt ((one_lt_div h1pos).mpr hlt))
  have hcmp : η₂ / η₁ - 1 ≤ rMax / η₁ - rMax / η₂ := by
    have hmul : (η₂ - η₁) * η₂ ≤ (η₂ - η₁) * rMax :=
      mul_le_mul_of_nonneg_left h2le (sub_nonneg.mpr hlt.le)
    have hdiv := div_le_div_of_nonneg_right hmul (mul_pos h1pos h2pos).le
    have hl : (η₂ - η₁) * η₂ / (η₁ * η₂) = η₂ / η₁ - 1 := by
      field_simp [h1pos.ne', h2pos.ne']
    have hr : (η₂ - η₁) * rMax / (η₁ * η₂) = rMax / η₁ - rMax / η₂ := by
      field_simp [h1pos.ne', h2pos.ne']
    linarith
  linarith

end ModelSizeDistributions

end Papers.arxiv_1606_01293
