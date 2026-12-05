module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Champagnat, Denis Villemonais,
   "Uniform convergence to the Q-process", arXiv:1611.02473v2,
   https://arxiv.org/abs/1611.02473. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_02473.AbsorbedProcess
public import Mathlib.MeasureTheory.Measure.Trim

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Survival Eigenfunction Convergence and Quantitative $Q$-Process Approximation

This module formalizes Theorem 2.1 and Section 3.1 of Nicolas Champagnat and Denis
Villemonais, *Uniform convergence to the $Q$-process* (`arXiv:1611.02473v2`,
`Q-proc-complement-v2.tex`).

Starting from uniform exponential convergence to a quasi-stationary distribution $\alpha$
(`UniformExpConvQSD`, Eq. (1.2)), we study the normalized survival profile
$\eta_t(x) = e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial)$, establish its uniform boundedness
and exponential convergence to the right eigenfunction
$\eta(x) = \lim_{t \to \infty} \eta_t(x) > 0$, and prove both parts of Theorem 2.1:

1. **Multiplicative survival eigenfunction bound (`thm_main1_eta_bound`, Eq. (2.1))**:
   $|e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial) - \eta(x)| \le
   a_1 e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial) e^{-\gamma t}$.
2. **Uniform total-variation convergence toward the $Q$-process on $\mathcal{F}_t$
   (`thm_main1_qproc_tv_rate`, Eq. (2.2))**:
   $\|\mathbb{Q}_x|_{\mathcal{F}_t} - \mathbb{P}_x(\cdot \mid T < \tau_\partial)|_{\mathcal{F}_t}
   \|_{\mathrm{TV}} \le a_2 e^{-\gamma(T - t)}$ for all $0 \le t \le T$.

## Main declarations

* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.etaApprox`: normalized survival profile
  $\eta_t(x) = e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial)$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.limitEta`: limiting right eigenfunction
  $\eta(x) = \lim_{t \to \infty} \eta_t(x)$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.qProcessPred`: Doob $h$-transform expression
  $e^{\lambda_0 t} \mathbb{E}_x[\mathbf{1}_\Gamma \eta(X_t)] / \eta(x)$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.IsQProcess`: characterization
  (Eq. (1.4)) of the $Q$-process $(\mathbb{Q}_x)_{x \in E}$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.thm_main1_eta_bound`,
  `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.thm_main1_qproc_tv_rate`: Theorem 2.1
  (Eqs. (2.1)–(2.2)).

## Source correspondence

* `Q-proc-complement-v2.tex` (`arXiv:1611.02473v2`):
  * lines 166–180 (Eqs. (1.3)–(1.4)): `etaApprox`, `limitEta`, `IsQProcess`.
  * lines 206–221 (Theorem 2.1, Eqs. (2.1)–(2.2)) and lines 294–376 (Section 3.1):
    `thm_main1_eta_bound`, `thm_main1_qproc_tv_rate`.
-/

@[expose] public section

namespace Papers.arxiv_1611_02473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section EigenfunctionConvergence

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

namespace AbsorbedMarkovProcess

variable (proc : AbsorbedMarkovProcess E Ω)

/-- **Normalized survival profile** $\eta_t(x) := e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial)$
(`line 298`). -/
noncomputable def etaApprox (lam0 : ℝ) (t : ℝ≥0) (x : E) : ℝ :=
  Real.exp (lam0 * (t : ℝ)) * (proc.P (Sum.inl x)).real (survEvent proc.X t)

/-- Definitional unfolding of `etaApprox`. -/
theorem etaApprox_def (lam0 : ℝ) (t : ℝ≥0) (x : E) :
    proc.etaApprox lam0 t x =
      Real.exp (lam0 * (t : ℝ)) * (proc.P (Sum.inl x)).real (survEvent proc.X t) :=
  rfl

/-- Positivity of $\eta_t(x)$ for all $t \ge 0$ and $x \in E$. -/
theorem etaApprox_pos (lam0 : ℝ) (t : ℝ≥0) (x : E) :
    0 < proc.etaApprox lam0 t x :=
  mul_pos (Real.exp_pos _) (proc.probReal_survEvent_pos x t)

/-- Measurability of $x \mapsto \eta_t(x)$ on $E$. -/
theorem measurable_etaApprox (lam0 : ℝ) (t : ℝ≥0) :
    Measurable (proc.etaApprox lam0 t) :=
  measurable_const.mul
    (((proc.P.measurable_coe (proc.measurableSet_survEvent t)).comp measurable_inl).ennreal_toReal)

/-- Pointwise bound $\eta_t(x) \le e^{\lambda_0 t}$. -/
theorem etaApprox_le_exp (lam0 : ℝ) (t : ℝ≥0) (x : E) :
    proc.etaApprox lam0 t x ≤ Real.exp (lam0 * (t : ℝ)) := by
  calc proc.etaApprox lam0 t x
      = Real.exp (lam0 * (t : ℝ)) * (proc.P (Sum.inl x)).real (survEvent proc.X t) := rfl
    _ ≤ Real.exp (lam0 * (t : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (proc.probReal_survEvent_le_one x t) (Real.exp_nonneg _)
    _ = Real.exp (lam0 * (t : ℝ)) := mul_one _

/-- Normalization $\int_E \eta_t(x) \, d\alpha(x) = 1$ (`line 311`) whenever $\alpha$ is a
quasi-stationary distribution with survival decay rate $\lambda_0$. -/
theorem integral_etaApprox_qsd {α : Measure E} [IsProbabilityMeasure α] {lam0 : ℝ}
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    (t : ℝ≥0) :
    ∫ x, proc.etaApprox lam0 t x ∂α = 1 := by
  simp only [etaApprox_def]
  rw [integral_const_mul, ← proc.initLaw_real_survEvent α t, hlam0 t, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

/-- Semigroup factorization $\eta_{t+s}(x) = \eta_t(x) \int_E \eta_s(y) \,
\mathbb{P}_x(X_t \in dy \mid t < \tau_\partial)$ (`lines 302–305`). -/
theorem etaApprox_add_eq (lam0 : ℝ) (t s : ℝ≥0) (x : E) :
    proc.etaApprox lam0 (t + s) x =
      proc.etaApprox lam0 t x *
        ∫ y, proc.etaApprox lam0 s y ∂(proc.condStateDist (proc.P (Sum.inl x)) t) := by
  have hpos_t : 0 < (proc.P (Sum.inl x)) (survEvent proc.X t) := proc.prob_surv_pos x t
  have hpos_tr : 0 < (proc.P (Sum.inl x)).real (survEvent proc.X t) :=
    proc.probReal_survEvent_pos x t
  have : IsProbabilityMeasure (proc.condSurvLaw (proc.P (Sum.inl x)) t) :=
    proc.isProbabilityMeasure_condSurvLaw hpos_t
  have hbdd_s : ∀ y : E, |proc.etaApprox lam0 s y| ≤ Real.exp (lam0 * (s : ℝ)) := fun y ↦ by
    rw [abs_of_pos (proc.etaApprox_pos lam0 s y)]
    exact proc.etaApprox_le_exp lam0 s y
  have hint_cond := proc.integral_condStateDist hpos_t (proc.measurable_etaApprox lam0 s) hbdd_s
  rw [hint_cond]
  have hcond_eval :
      (∫ ω, sumExtend (proc.etaApprox lam0 s) (proc.X t ω)
        ∂(proc.condSurvLaw (proc.P (Sum.inl x)) t)) =
      ((proc.P (Sum.inl x)).real (survEvent proc.X t))⁻¹ *
        ∫ ω in survEvent proc.X t,
          sumExtend (proc.etaApprox lam0 s) (proc.X t ω) ∂(proc.P (Sum.inl x)) := by
    rw [condSurvLaw_def, ProbabilityTheory.cond, integral_smul_measure]
    simp [Measure.real, smul_eq_mul]
  rw [hcond_eval]
  have hset_eq : ∫ ω in survEvent proc.X t,
      sumExtend (proc.etaApprox lam0 s) (proc.X t ω) ∂(proc.P (Sum.inl x)) =
      Real.exp (lam0 * (s : ℝ)) *
        ∫ ω in survEvent proc.X t,
          (proc.P (proc.X t ω)).real (survEvent proc.X s) ∂(proc.P (Sum.inl x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (proc.measurableSet_survEvent t) fun ω hω ↦ ?_
    obtain ⟨y, hy⟩ : ∃ y : E, proc.X t ω = Sum.inl y := by
      rw [proc.mem_survEvent_iff_ne_cemetery t ω] at hω
      cases hval : proc.X t ω with
      | inl y => exact ⟨y, rfl⟩
      | inr u => cases u; exact False.elim (hω hval)
    simp [hy, etaApprox_def]
  rw [hset_eq, ← proc.probReal_survEvent_add x t s]
  simp only [etaApprox_def, NNReal.coe_add]
  have hne : (proc.P (Sum.inl x)).real (survEvent proc.X t) ≠ 0 := hpos_tr.ne'
  calc Real.exp (lam0 * ((t : ℝ) + (s : ℝ))) *
          (proc.P (Sum.inl x)).real (survEvent proc.X (t + s))
      = Real.exp (lam0 * (t : ℝ)) * (Real.exp (lam0 * (s : ℝ)) *
          (proc.P (Sum.inl x)).real (survEvent proc.X (t + s))) := by
          rw [mul_add, Real.exp_add, mul_assoc]
    _ = (Real.exp (lam0 * (t : ℝ)) * (proc.P (Sum.inl x)).real (survEvent proc.X t)) *
          (((proc.P (Sum.inl x)).real (survEvent proc.X t))⁻¹ *
            (Real.exp (lam0 * (s : ℝ)) *
              (proc.P (Sum.inl x)).real (survEvent proc.X (t + s)))) := by
          field_simp [hne]

/-- **Uniform boundedness of $\eta_t(x)$** (`line 300`, `[Prop. 2.3, ChampagnatVillemonais2016]`):
under `UniformExpConvQSD`, there exists $M_\eta > 0$ such that $\eta_t(x) \le M_\eta$ for all
$t \ge 0$ and $x \in E$. -/
theorem exists_etaApprox_bdd {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    ∃ M_eta : ℝ, 0 < M_eta ∧ ∀ (t : ℝ≥0) (x : E), proc.etaApprox lam0 t x ≤ M_eta := by
  have hqsd := hconv.isQuasiStationaryDist
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  have hlam0_pos : 0 < lam0 := by
    obtain ⟨lam', ⟨hlam'_pos, hlam'_eq⟩, huniq⟩ := hqsd.existsUnique_decayRate
    have heq : lam0 = lam' := huniq lam0 ⟨by
      by_contra hle
      push Not at hle
      have h1 : (1 : ℝ) ≤ (proc.initLaw α).real (survEvent proc.X 1) := by
        rw [hlam0 1]
        exact Real.one_le_exp (by simp; linarith)
      have hlt1 : (proc.initLaw α).real (survEvent proc.X 1) < 1 := by
        rw [hlam'_eq 1]
        exact Real.exp_lt_one_iff.mpr (by simp [hlam'_pos])
      linarith, hlam0⟩
    rwa [heq]
  set r : ℝ := Real.exp (-γ)
  have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  set B : ℝ := 2 * Real.exp lam0 * C
  have hB_pos : 0 < B := by positivity
  set M_eta : ℝ := Real.exp lam0 * Real.exp (B / (1 - r))
  refine ⟨M_eta, mul_pos (Real.exp_pos _) (Real.exp_pos _), fun t x ↦ ?_⟩
  have hstep1 : ∀ (s : ℝ≥0) (y : E),
      proc.etaApprox lam0 (s + 1) y ≤ proc.etaApprox lam0 s y * Real.exp (B * r ^ (s : ℝ)) := by
    intro s y
    have hμy : IsProbabilityMeasure (proc.condStateDist (proc.P (Sum.inl y)) s) :=
      proc.isProbabilityMeasure_condStateDist (proc.prob_surv_pos y s)
    have hdirac : IsProbabilityMeasure (Measure.dirac y) := inferInstance
    have htv : tvDist (proc.condStateDist (proc.P (Sum.inl y)) s) α ≤
        C * Real.exp (-γ * (s : ℝ)) := by
      have h := hbound (Measure.dirac y) hdirac s
      rwa [proc.initLaw_dirac y] at h
    have hdiff :
        |(∫ z, proc.etaApprox lam0 1 z ∂(proc.condStateDist (proc.P (Sum.inl y)) s)) -
          (∫ z, proc.etaApprox lam0 1 z ∂α)| ≤
        2 * Real.exp lam0 * (C * Real.exp (-γ * (s : ℝ))) := by
      have h := abs_integral_sub_le_tvDist
        (proc.condStateDist (proc.P (Sum.inl y)) s) α
        (proc.measurable_etaApprox lam0 1) (M := Real.exp lam0) (Real.exp_nonneg lam0)
        (fun z ↦ by
          rw [abs_of_pos (proc.etaApprox_pos lam0 1 z)]
          have h1 := proc.etaApprox_le_exp lam0 1 z
          simp only [NNReal.coe_one, mul_one] at h1
          exact h1)
      exact h.trans (mul_le_mul_of_nonneg_left htv (by positivity))
    rw [proc.integral_etaApprox_qsd hlam0 1] at hdiff
    have hint_le :
        (∫ z, proc.etaApprox lam0 1 z ∂(proc.condStateDist (proc.P (Sum.inl y)) s)) ≤
        1 + B * r ^ (s : ℝ) := by
      have h1 : (∫ z, proc.etaApprox lam0 1 z ∂(proc.condStateDist (proc.P (Sum.inl y)) s)) ≤
          1 + 2 * Real.exp lam0 * (C * Real.exp (-γ * (s : ℝ))) := by
        linarith [(le_abs_self _).trans hdiff]
      have hrpow : r ^ (s : ℝ) = Real.exp (-γ * (s : ℝ)) := by rw [← Real.exp_mul]
      rw [hrpow]
      linarith [show B * Real.exp (-γ * (s : ℝ)) =
        2 * Real.exp lam0 * (C * Real.exp (-γ * (s : ℝ))) by simp [B, mul_assoc]]
    calc proc.etaApprox lam0 (s + 1) y
        = proc.etaApprox lam0 s y *
            ∫ z, proc.etaApprox lam0 1 z ∂(proc.condStateDist (proc.P (Sum.inl y)) s) :=
          proc.etaApprox_add_eq lam0 s 1 y
      _ ≤ proc.etaApprox lam0 s y * (1 + B * r ^ (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_le (proc.etaApprox_pos lam0 s y).le
      _ ≤ proc.etaApprox lam0 s y * Real.exp (B * r ^ (s : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (proc.etaApprox_pos lam0 s y).le
          linarith [Real.add_one_le_exp (B * r ^ (s : ℝ))]
  let k : ℕ := Nat.floor (t : ℝ)
  have hk_le : (k : ℝ) ≤ (t : ℝ) := Nat.floor_le t.coe_nonneg
  have ht_lt_k1 : (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let rem : ℝ≥0 := ⟨(t : ℝ) - (k : ℝ), sub_nonneg.mpr hk_le⟩
  have hrem_coe : (rem : ℝ) = (t : ℝ) - (k : ℝ) := rfl
  have hrem_le1 : rem ≤ 1 := by
    rw [← NNReal.coe_le_coe, hrem_coe, NNReal.coe_one]
    linarith
  have ht_eq : t = (k : ℝ≥0) + rem := by
    ext
    rw [NNReal.coe_add, NNReal.coe_natCast, hrem_coe]
    ring
  have hind : ∀ n : ℕ,
      proc.etaApprox lam0 ((n : ℝ≥0) + rem) x ≤
        proc.etaApprox lam0 rem x *
          Real.exp (B * ∑ j ∈ Finset.range n, r ^ j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : ((n + 1 : ℕ) : ℝ≥0) + rem = ((n : ℝ≥0) + rem) + 1 := by
        ext; push_cast; ring
      rw [hsplit]
      have hr_pow_le : r ^ (((n : ℝ≥0) + rem : ℝ≥0) : ℝ) ≤ r ^ n := by
        rw [← Real.rpow_natCast r n]
        refine Real.rpow_le_rpow_of_exponent_ge' hr_nonneg hr_lt_one.le (Nat.cast_nonneg n) ?_
        push_cast
        linarith [rem.coe_nonneg]
      calc proc.etaApprox lam0 (((n : ℝ≥0) + rem) + 1) x
          ≤ proc.etaApprox lam0 ((n : ℝ≥0) + rem) x *
              Real.exp (B * r ^ (((n : ℝ≥0) + rem : ℝ≥0) : ℝ)) := hstep1 _ x
        _ ≤ (proc.etaApprox lam0 rem x * Real.exp (B * ∑ j ∈ Finset.range n, r ^ j)) *
              Real.exp (B * r ^ n) := by
            refine mul_le_mul ih ?_ (Real.exp_nonneg _)
              (mul_nonneg (proc.etaApprox_pos _ _ _).le (Real.exp_nonneg _))
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_pow_le hB_pos.le)
        _ = proc.etaApprox lam0 rem x *
              Real.exp (B * ∑ j ∈ Finset.range (n + 1), r ^ j) := by
            rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add]
  have hgeom : ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt_one.ne]
    have h1 : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
      have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne
      have hne1' : -1 + r ≠ 0 := by linarith
      have hne2 : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
      field_simp [hne1, hne1', hne2]
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg k])
      (sub_pos.mpr hr_lt_one).le
  have hrem_eta : proc.etaApprox lam0 rem x ≤ Real.exp lam0 := by
    calc proc.etaApprox lam0 rem x
        ≤ Real.exp (lam0 * (rem : ℝ)) := proc.etaApprox_le_exp lam0 rem x
      _ ≤ Real.exp (lam0 * 1) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hrem_le1) hlam0_pos.le)
      _ = Real.exp lam0 := by ring_nf
  rw [ht_eq]
  calc proc.etaApprox lam0 ((k : ℝ≥0) + rem) x
      ≤ proc.etaApprox lam0 rem x * Real.exp (B * ∑ j ∈ Finset.range k, r ^ j) := hind k
    _ ≤ Real.exp lam0 * Real.exp (B / (1 - r)) := by
        refine mul_le_mul hrem_eta ?_ (Real.exp_nonneg _) (Real.exp_nonneg _)
        refine Real.exp_le_exp.mpr ?_
        calc B * ∑ j ∈ Finset.range k, r ^ j
            ≤ B * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hB_pos.le
          _ = B / (1 - r) := mul_one_div B (1 - r)

/-- Relative increment bound (`line 313`): there exists $a_1 > 0$ such that
$|\eta_{t+s}(x) / \eta_t(x) - 1| \le a_1 e^{-\gamma t}$ for all $x \in E$ and $s, t \ge 0$. -/
theorem exists_etaApprox_ratio_bound {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    ∃ a1 : ℝ, 0 < a1 ∧ ∀ (x : E) (t s : ℝ≥0),
      |proc.etaApprox lam0 (t + s) x / proc.etaApprox lam0 t x - 1| ≤
        a1 * Real.exp (-γ * (t : ℝ)) := by
  obtain ⟨M_eta, hM_pos, hM_bdd⟩ := proc.exists_etaApprox_bdd hconv hlam0
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  refine ⟨2 * M_eta * C, by positivity, fun x t s ↦ ?_⟩
  have hpos_t : 0 < proc.etaApprox lam0 t x := proc.etaApprox_pos lam0 t x
  have hμx : IsProbabilityMeasure (proc.condStateDist (proc.P (Sum.inl x)) t) :=
    proc.isProbabilityMeasure_condStateDist (proc.prob_surv_pos x t)
  have hratio :
      proc.etaApprox lam0 (t + s) x / proc.etaApprox lam0 t x =
        ∫ y, proc.etaApprox lam0 s y ∂(proc.condStateDist (proc.P (Sum.inl x)) t) := by
    rw [proc.etaApprox_add_eq lam0 t s x, mul_div_cancel_left₀ _ hpos_t.ne']
  rw [hratio, ← proc.integral_etaApprox_qsd hlam0 s]
  have htv : tvDist (proc.condStateDist (proc.P (Sum.inl x)) t) α ≤
      C * Real.exp (-γ * (t : ℝ)) := by
    have h := hbound (Measure.dirac x) inferInstance t
    rwa [proc.initLaw_dirac x] at h
  calc |(∫ y, proc.etaApprox lam0 s y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) -
          (∫ y, proc.etaApprox lam0 s y ∂α)|
      ≤ 2 * M_eta * tvDist (proc.condStateDist (proc.P (Sum.inl x)) t) α :=
        abs_integral_sub_le_tvDist _ _ (proc.measurable_etaApprox lam0 s) (M := M_eta) hM_pos.le
          (fun y ↦ by rw [abs_of_pos (proc.etaApprox_pos lam0 s y)]; exact hM_bdd s y)
    _ ≤ 2 * M_eta * (C * Real.exp (-γ * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left htv (by positivity)
    _ = (2 * M_eta * C) * Real.exp (-γ * (t : ℝ)) := by ring

/-- **Limiting right eigenfunction** $\eta(x) := \lim_{t \to +\infty} \eta_t(x)$ (line 166,
Eq. (1.3)). -/
noncomputable def limitEta (lam0 : ℝ) (x : E) : ℝ :=
  limUnder atTop (fun t : ℝ≥0 ↦ proc.etaApprox lam0 t x)

/-- Convergence $\lim_{t \to +\infty} \eta_t(x) = \eta(x)$ for every $x \in E$. -/
theorem tendsto_etaApprox_limitEta {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    (x : E) :
    Tendsto (fun t : ℝ≥0 ↦ proc.etaApprox lam0 t x) atTop (𝓝 (proc.limitEta lam0 x)) := by
  obtain ⟨M_eta, hM_pos, hM_bdd⟩ := proc.exists_etaApprox_bdd hconv hlam0
  obtain ⟨a1, ha1_pos, hratio⟩ := proc.exists_etaApprox_ratio_bound hconv hlam0
  rcases hconv with ⟨_, _, hγ, _⟩
  have hcauchy : CauchySeq (fun t : ℝ≥0 ↦ proc.etaApprox lam0 t x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcoe_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨⟨max b 0, le_max_right _ _⟩, fun t ht ↦ (le_max_left b 0).trans (NNReal.coe_le_coe.mpr ht)⟩
    have ht : Tendsto (fun t : ℝ≥0 ↦ a1 * M_eta * Real.exp (-γ * (t : ℝ))) atTop (𝓝 0) := by
      have h1 :=
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).comp
          hcoe_atTop
      simpa only [Function.comp_apply, id_eq, mul_zero] using h1.const_mul (a1 * M_eta)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨N, fun t1 ht1 t2 ht2 ↦ ?_⟩
    wlog hle : t1 ≤ t2 generalizing t1 t2
    · rw [dist_comm]
      exact this t2 ht2 t1 ht1 (le_of_not_ge hle)
    let s : ℝ≥0 := t2 - t1
    have ht2_eq : t2 = t1 + s := (add_tsub_cancel_of_le hle).symm
    have hpos1 : 0 < proc.etaApprox lam0 t1 x := proc.etaApprox_pos lam0 t1 x
    have hdiff_le : |proc.etaApprox lam0 t2 x - proc.etaApprox lam0 t1 x| ≤
        a1 * M_eta * Real.exp (-γ * (t1 : ℝ)) := by
      rw [ht2_eq]
      have h1 := hratio x t1 s
      rw [div_sub_one hpos1.ne', abs_div, abs_of_pos hpos1, div_le_iff₀ hpos1] at h1
      calc |proc.etaApprox lam0 (t1 + s) x - proc.etaApprox lam0 t1 x|
          ≤ a1 * Real.exp (-γ * (t1 : ℝ)) * proc.etaApprox lam0 t1 x := h1
        _ ≤ a1 * Real.exp (-γ * (t1 : ℝ)) * M_eta :=
            mul_le_mul_of_nonneg_left (hM_bdd t1 x)
              (mul_nonneg ha1_pos.le (Real.exp_nonneg _))
        _ = a1 * M_eta * Real.exp (-γ * (t1 : ℝ)) := by ring
    have hN1 := hN t1 ht1
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg ha1_pos.le hM_pos.le) (Real.exp_nonneg _))] at hN1
    rw [Real.dist_eq, abs_sub_comm]
    exact hdiff_le.trans_lt hN1
  exact hcauchy.tendsto_limUnder

/-- **Theorem 2.1, Part I** (Eq. (2.1), line 211):
under `UniformExpConvQSD`, there exists $a_1 > 0$ such that for all $x \in E$ and $t \ge 0$,
$|e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial) - \eta(x)| \le
a_1 e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial) e^{-\gamma t}$. -/
theorem thm_main1_eta_bound {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    ∃ a1 : ℝ, 0 < a1 ∧ ∀ (x : E) (t : ℝ≥0),
      |proc.etaApprox lam0 t x - proc.limitEta lam0 x| ≤
        a1 * proc.etaApprox lam0 t x * Real.exp (-γ * (t : ℝ)) := by
  obtain ⟨a1, ha1_pos, hratio⟩ := proc.exists_etaApprox_ratio_bound hconv hlam0
  refine ⟨a1, ha1_pos, fun x t ↦ ?_⟩
  have hpos_t : 0 < proc.etaApprox lam0 t x := proc.etaApprox_pos lam0 t x
  have htend_s : Tendsto (fun s : ℝ≥0 ↦ |proc.etaApprox lam0 t x - proc.etaApprox lam0 (t + s) x|)
      atTop (𝓝 |proc.etaApprox lam0 t x - proc.limitEta lam0 x|) := by
    have hshift : Tendsto (fun s : ℝ≥0 ↦ t + s) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun s hs ↦ hs.trans le_add_self⟩
    exact ((proc.tendsto_etaApprox_limitEta hconv hlam0 x).comp hshift
      |>.const_sub (proc.etaApprox lam0 t x)).abs
  refine le_of_tendsto' htend_s fun s ↦ ?_
  have h1 := hratio x t s
  rw [div_sub_one hpos_t.ne', abs_div, abs_of_pos hpos_t, div_le_iff₀ hpos_t, abs_sub_comm] at h1
  calc |proc.etaApprox lam0 t x - proc.etaApprox lam0 (t + s) x|
      ≤ a1 * Real.exp (-γ * (t : ℝ)) * proc.etaApprox lam0 t x := h1
    _ = a1 * proc.etaApprox lam0 t x * Real.exp (-γ * (t : ℝ)) := by ring

/-- Measurability of the limiting eigenfunction $\eta$. -/
theorem measurable_limitEta {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    Measurable (proc.limitEta lam0) :=
  measurable_of_tendsto_metrizable
    (fun n : ℕ ↦ proc.measurable_etaApprox lam0 (n : ℝ≥0))
    (tendsto_pi_nhds.mpr fun x ↦
      (proc.tendsto_etaApprox_limitEta hconv hlam0 x).comp tendsto_natCast_atTop_atTop)

/-- Strict positivity and uniform boundedness of $\eta$. -/
theorem limitEta_pos_and_bdd {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    (∀ x : E, 0 < proc.limitEta lam0 x) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ x : E, proc.limitEta lam0 x ≤ M := by
  obtain ⟨M_eta, hM_pos, hM_bdd⟩ := proc.exists_etaApprox_bdd hconv hlam0
  obtain ⟨a1, ha1_pos, hbound_eta⟩ := proc.thm_main1_eta_bound hconv hlam0
  have hγ : 0 < γ := hconv.2.2.1
  refine ⟨fun x ↦ ?_, M_eta, hM_pos, fun x ↦
    le_of_tendsto' (proc.tendsto_etaApprox_limitEta hconv hlam0 x) (fun t ↦ hM_bdd t x)⟩
  let t0 : ℝ≥0 := ⟨max (Real.log (2 * a1) / γ) 0 + 1, by positivity⟩
  have ht0_gt : Real.log (2 * a1) / γ < (t0 : ℝ) := by
    change Real.log (2 * a1) / γ < max (Real.log (2 * a1) / γ) 0 + 1
    linarith [le_max_left (Real.log (2 * a1) / γ) 0]
  have ha1_exp : a1 * Real.exp (-γ * (t0 : ℝ)) < 1 / 2 := by
    have hlog : Real.log (2 * a1) < γ * (t0 : ℝ) := by
      have h := (div_lt_iff₀ hγ).mp ht0_gt
      linarith
    have hexp : 2 * a1 < Real.exp (γ * (t0 : ℝ)) := by
      have h := Real.exp_lt_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at h
    have hneg : Real.exp (-γ * (t0 : ℝ)) = (Real.exp (γ * (t0 : ℝ)))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [hneg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) zero_lt_two]
    linarith
  have h1 := hbound_eta x t0
  have hpos_t0 : 0 < proc.etaApprox lam0 t0 x := proc.etaApprox_pos lam0 t0 x
  have hle : proc.etaApprox lam0 t0 x - proc.limitEta lam0 x ≤
      (1 / 2) * proc.etaApprox lam0 t0 x := by
    calc proc.etaApprox lam0 t0 x - proc.limitEta lam0 x
        ≤ |proc.etaApprox lam0 t0 x - proc.limitEta lam0 x| := le_abs_self _
      _ ≤ a1 * proc.etaApprox lam0 t0 x * Real.exp (-γ * (t0 : ℝ)) := h1
      _ = (a1 * Real.exp (-γ * (t0 : ℝ))) * proc.etaApprox lam0 t0 x := by ring
      _ ≤ (1 / 2) * proc.etaApprox lam0 t0 x :=
          mul_le_mul_of_nonneg_right ha1_exp.le hpos_t0.le
  linarith

/-- Normalization $\int_E \eta(x) \, d\alpha(x) = 1$ (`line 166`). -/
theorem integral_limitEta_qsd {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    ∫ x, proc.limitEta lam0 x ∂α = 1 := by
  obtain ⟨M_eta, hM_pos, hM_bdd⟩ := proc.exists_etaApprox_bdd hconv hlam0
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  have hconv' : proc.UniformExpConvQSD α C γ := ⟨hα_prob, hC, hγ, hbound⟩
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, proc.etaApprox lam0 (n : ℝ≥0) x ∂α) atTop
      (𝓝 (∫ x, proc.limitEta lam0 x ∂α)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M_eta)
      (fun n ↦ (proc.measurable_etaApprox lam0 (n : ℝ≥0)).aestronglyMeasurable)
      (integrable_const M_eta)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (proc.etaApprox_pos lam0 (n : ℝ≥0) x)]
        exact hM_bdd (n : ℝ≥0) x)
      (.of_forall fun x ↦
        (proc.tendsto_etaApprox_limitEta hconv' hlam0 x).comp tendsto_natCast_atTop_atTop)
  have hconst : (fun n : ℕ ↦ ∫ x, proc.etaApprox lam0 (n : ℝ≥0) x ∂α) = fun _ ↦ 1 :=
    funext fun n ↦ proc.integral_etaApprox_qsd hlam0 (n : ℝ≥0)
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma integral_etaApprox_markov_step
    (proc : AbsorbedMarkovProcess E Ω) (lam0 : ℝ) (x : E) (h : ℝ≥0) (n : ℕ) :
    (∫ ω, sumExtend (proc.etaApprox lam0 (n : ℝ≥0)) (proc.X h ω) ∂(proc.P (Sum.inl x))) =
      Real.exp (-lam0 * (h : ℝ)) * proc.etaApprox lam0 (h + (n : ℝ≥0)) x := by
  have hset_eq : (∫ ω, sumExtend (proc.etaApprox lam0 (n : ℝ≥0)) (proc.X h ω)
      ∂(proc.P (Sum.inl x))) =
      ∫ ω in survEvent proc.X h,
        sumExtend (proc.etaApprox lam0 (n : ℝ≥0)) (proc.X h ω) ∂(proc.P (Sum.inl x)) := by
    rw [← integral_indicator (proc.measurableSet_survEvent h)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ survEvent proc.X h
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω]
      have hc : proc.X h ω = Sum.inr () := by
        by_contra hne
        exact hω ((proc.mem_survEvent_iff_ne_cemetery h ω).mpr hne)
      simp [hc]
  rw [hset_eq]
  have hinner : ∫ ω in survEvent proc.X h,
      sumExtend (proc.etaApprox lam0 (n : ℝ≥0)) (proc.X h ω) ∂(proc.P (Sum.inl x)) =
      Real.exp (lam0 * (n : ℝ)) *
        ∫ ω in survEvent proc.X h,
          (proc.P (proc.X h ω)).real (survEvent proc.X (n : ℝ≥0)) ∂(proc.P (Sum.inl x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (proc.measurableSet_survEvent h) fun ω hω ↦ ?_
    obtain ⟨y, hy⟩ : ∃ y : E, proc.X h ω = Sum.inl y := by
      rw [proc.mem_survEvent_iff_ne_cemetery h ω] at hω
      cases hval : proc.X h ω with
      | inl y => exact ⟨y, rfl⟩
      | inr u => cases u; exact False.elim (hω hval)
    simp only [hy, sumExtend_inl, etaApprox_def, NNReal.coe_natCast]
  rw [hinner, ← proc.probReal_survEvent_add x h (n : ℝ≥0)]
  simp only [etaApprox_def, NNReal.coe_add, NNReal.coe_natCast]
  calc Real.exp (lam0 * (n : ℝ)) *
          (proc.P (Sum.inl x)).real (survEvent proc.X (h + (n : ℝ≥0)))
      = Real.exp (-lam0 * (h : ℝ)) *
          (Real.exp (lam0 * ((h : ℝ) + (n : ℝ))) *
            (proc.P (Sum.inl x)).real (survEvent proc.X (h + (n : ℝ≥0)))) := by
          rw [mul_add, Real.exp_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
          ring_nf
          rw [Real.exp_zero, mul_one]

/-- Right-eigenfunction identity $\mathbb{E}_x[\eta(X_h) \mathbf{1}_{\{h < \tau_\partial\}}] =
e^{-\lambda_0 h} \eta(x)$ (`line 369`, `[Prop. 2.3, ChampagnatVillemonais2016]`). -/
theorem integral_limitEta_markov {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    (x : E) (h : ℝ≥0) :
    ∫ ω, sumExtend (proc.limitEta lam0) (proc.X h ω) ∂(proc.P (Sum.inl x)) =
      Real.exp (-lam0 * (h : ℝ)) * proc.limitEta lam0 x := by
  obtain ⟨M_eta, hM_pos, hM_bdd⟩ := proc.exists_etaApprox_bdd hconv hlam0
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ Real.exp (-lam0 * (h : ℝ)) * proc.etaApprox lam0 (h + (n : ℝ≥0)) x)
      atTop
      (𝓝 (∫ ω, sumExtend (proc.limitEta lam0) (proc.X h ω) ∂(proc.P (Sum.inl x)))) := by
    have hfun : (fun n : ℕ ↦ Real.exp (-lam0 * (h : ℝ)) * proc.etaApprox lam0 (h + (n : ℝ≥0)) x) =
        fun n : ℕ ↦ ∫ ω, sumExtend (proc.etaApprox lam0 (n : ℝ≥0)) (proc.X h ω)
          ∂(proc.P (Sum.inl x)) :=
      funext fun n ↦ (integral_etaApprox_markov_step proc lam0 x h n).symm
    rw [hfun]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_eta)
      (fun n ↦ ((measurable_sumExtend (proc.measurable_etaApprox lam0 (n : ℝ≥0))).comp
        (proc.measurable_X h)).aestronglyMeasurable)
      (integrable_const M_eta)
      (fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ ?_)
    · cases proc.X h ω with
      | inr u => cases u; simp [hM_pos.le]
      | inl y =>
        simp only [sumExtend_inl, Real.norm_eq_abs,
          abs_of_pos (proc.etaApprox_pos lam0 (n : ℝ≥0) y)]
        exact hM_bdd (n : ℝ≥0) y
    · cases proc.X h ω with
      | inr u => cases u; simp
      | inl y =>
        simp only [sumExtend_inl]
        exact (proc.tendsto_etaApprox_limitEta hconv hlam0 y).comp tendsto_natCast_atTop_atTop
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ Real.exp (-lam0 * (h : ℝ)) * proc.etaApprox lam0 (h + (n : ℝ≥0)) x) atTop
      (𝓝 (Real.exp (-lam0 * (h : ℝ)) * proc.limitEta lam0 x)) := by
    have hshift : Tendsto (fun n : ℕ ↦ h + (n : ℝ≥0)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨Nat.ceil (b : ℝ), fun n hn ↦
          (NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))).trans le_add_self⟩
    exact ((proc.tendsto_etaApprox_limitEta hconv hlam0 x).comp hshift).const_mul _
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Doob $h$-transform formula for the $Q$-process on $\mathcal{F}_t$** (`line 374`,
`[Thm. 3.1(ii), ChampagnatVillemonais2016]`):
$\mathbb{Q}_x(\Gamma) = e^{\lambda_0 t} \mathbb{E}_x[\mathbf{1}_\Gamma \eta(X_t)] / \eta(x)$
for $\Gamma \in \mathcal{F}_t$. -/
noncomputable def qProcessPred (lam0 : ℝ) (x : E) (t : ℝ≥0) (Γ : Set Ω) : ℝ :=
  Real.exp (lam0 * (t : ℝ)) *
    (∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))) /
    proc.limitEta lam0 x

@[simp] theorem qProcessPred_def (lam0 : ℝ) (x : E) (t : ℝ≥0) (Γ : Set Ω) :
    proc.qProcessPred lam0 x t Γ =
      Real.exp (lam0 * (t : ℝ)) *
        (∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))) /
        proc.limitEta lam0 x := rfl

/-- **Characterization of the $Q$-process** (Eq. (1.4), line 176):
a family of probability measures $(\mathbb{Q}_x)_{x \in E}$ on $\Omega$ such that
$\lim_{T \to +\infty} \mathbb{P}_x(\Gamma \mid T < \tau_\partial) = \mathbb{Q}_x(\Gamma)$ for all
$x \in E$, $t \ge 0$, and $\Gamma \in \mathcal{F}_t$. -/
def IsQProcess (Q : E → Measure Ω) : Prop :=
  (∀ x : E, IsProbabilityMeasure (Q x)) ∧
    ∀ (x : E) (t : ℝ≥0) {Γ : Set Ω}, MeasurableSet[proc.filt t] Γ →
      Tendsto (fun T : ℝ≥0 ↦ (proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ)
        atTop (𝓝 ((Q x).real Γ))

/-- Core quantitative Doob $h$-transform approximation bound (`lines 333–373`):
there exists $a_2 > 0$ such that for all $x \in E$, $t \ge 0$, $\Gamma \in \mathcal{F}_t$, and
$T \ge t$,
$|\mathbb{P}_x(\Gamma \mid T < \tau_\partial) - \mathrm{qProcessPred}(x, t, \Gamma)| \le
\frac{a_2}{2} e^{-\gamma(T - t)}$. -/
theorem condSurvLaw_sub_qProcessPred_le {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    ∃ a2 : ℝ, 0 < a2 ∧ ∀ (x : E) (t T : ℝ≥0), t ≤ T →
      ∀ {Γ : Set Ω}, MeasurableSet[proc.filt t] Γ →
        |(proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ - proc.qProcessPred lam0 x t Γ| ≤
          (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by
  obtain ⟨a1, ha1_pos, heta_b⟩ := proc.thm_main1_eta_bound hconv hlam0
  obtain ⟨heta_pos, M_lim, hMlim_pos, heta_bdd⟩ := proc.limitEta_pos_and_bdd hconv hlam0
  have heta_meas : Measurable (proc.limitEta lam0) := proc.measurable_limitEta hconv hlam0
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  have hconv' : proc.UniformExpConvQSD α C γ := ⟨hα_prob, hC, hγ, hbound⟩
  let K0 : ℝ := max (Real.log (2 * a1) / γ) 0 + 1
  have ha1_small : ∀ u : ℝ, K0 ≤ u → a1 * Real.exp (-γ * u) ≤ 1 / 2 := by
    intro u hu
    have hgt : Real.log (2 * a1) / γ < u := by
      dsimp [K0] at hu; linarith [le_max_left (Real.log (2 * a1) / γ) 0]
    have hlog : Real.log (2 * a1) < γ * u := by
      have h := (div_lt_iff₀ hγ).mp hgt
      linarith
    have hexp : 2 * a1 < Real.exp (γ * u) := by
      have h := Real.exp_lt_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at h
    have hneg : Real.exp (-γ * u) = (Real.exp (γ * u))⁻¹ := by rw [neg_mul, Real.exp_neg]
    rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]
    linarith
  let a2 : ℝ := max (8 * a1) (2 * Real.exp (γ * K0))
  refine ⟨a2, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x t T htT Γ hΓ ↦ ?_⟩
  have hΓ_meas : MeasurableSet Γ := proc.filt.le t Γ hΓ
  have hq_nonneg : 0 ≤ proc.qProcessPred lam0 x t Γ := by
    dsimp [qProcessPred]
    refine div_nonneg (mul_nonneg (Real.exp_nonneg _) ?_) (heta_pos x).le
    refine setIntegral_nonneg hΓ_meas fun ω _ ↦ ?_
    cases proc.X t ω with
    | inr u => cases u; simp
    | inl y => exact (heta_pos y).le
  have hq_le_one : proc.qProcessPred lam0 x t Γ ≤ 1 := by
    dsimp [qProcessPred]
    rw [div_le_one (heta_pos x)]
    have hint_lim : Integrable (fun ω ↦ sumExtend (proc.limitEta lam0) (proc.X t ω))
        (proc.P (Sum.inl x)) := by
      refine Integrable.mono' (integrable_const M_lim)
        ((measurable_sumExtend heta_meas).comp (proc.measurable_X t)).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      cases proc.X t ω with
      | inr u => cases u; simp [hMlim_pos.le]
      | inl y =>
        simp only [sumExtend_inl, Real.norm_eq_abs, abs_of_pos (heta_pos y)]
        exact heta_bdd y
    have hint_le :
        (∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))) ≤
        ∫ ω, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)) := by
      refine setIntegral_le_integral hint_lim (.of_forall fun ω ↦ ?_)
      change (0 : ℝ) ≤ sumExtend (proc.limitEta lam0) (proc.X t ω)
      cases proc.X t ω with
      | inr u => cases u; simp
      | inl y => exact (heta_pos y).le
    calc Real.exp (lam0 * (t : ℝ)) *
            ∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))
        ≤ Real.exp (lam0 * (t : ℝ)) *
            ∫ ω, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg _)
      _ = Real.exp (lam0 * (t : ℝ)) *
            (Real.exp (-lam0 * (t : ℝ)) * proc.limitEta lam0 x) := by
          rw [proc.integral_limitEta_markov hconv' hlam0 x t]
      _ = proc.limitEta lam0 x := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          rw [Real.exp_zero, one_mul]
  have hcond_nonneg : 0 ≤ (proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ := measureReal_nonneg
  have : IsProbabilityMeasure (proc.condSurvLaw (proc.P (Sum.inl x)) T) :=
    proc.isProbabilityMeasure_condSurvLaw (proc.prob_surv_pos x T)
  have hcond_le_one : (proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ ≤ 1 :=
    (measureReal_mono (subset_univ Γ)).trans_eq (by simp [Measure.real])
  by_cases hlarge : K0 ≤ (T : ℝ) - (t : ℝ)
  · have hT_ge_K0 : K0 ≤ (T : ℝ) := by linarith [t.coe_nonneg]
    have h1_T : a1 * Real.exp (-γ * (T : ℝ)) ≤ 1 / 2 := ha1_small (T : ℝ) hT_ge_K0
    have h1_Tt : a1 * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) ≤ 1 / 2 :=
      ha1_small ((T : ℝ) - (t : ℝ)) hlarge
    have hetaT_pos : 0 < proc.etaApprox lam0 T x := proc.etaApprox_pos lam0 T x
    have hηx_pos : 0 < proc.limitEta lam0 x := heta_pos x
    have hratio_T : |proc.limitEta lam0 x / proc.etaApprox lam0 T x - 1| ≤
        a1 * Real.exp (-γ * (T : ℝ)) := by
      rw [div_sub_one hetaT_pos.ne', abs_div, abs_of_pos hetaT_pos, div_le_iff₀ hetaT_pos,
        abs_sub_comm]
      have h := heta_b x T
      linarith
    let midTerm : ℝ :=
      Real.exp (lam0 * (T : ℝ)) * (proc.P (Sum.inl x)).real (Γ ∩ survEvent proc.X T) /
        proc.limitEta lam0 x
    have hmid_nonneg : 0 ≤ midTerm :=
      div_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg) hηx_pos.le
    have hmid_le : midTerm ≤ 2 := by
      have hmono : (proc.P (Sum.inl x)).real (Γ ∩ survEvent proc.X T) ≤
          (proc.P (Sum.inl x)).real (survEvent proc.X T) :=
        measureReal_mono inter_subset_right
      calc midTerm
          ≤ Real.exp (lam0 * (T : ℝ)) * (proc.P (Sum.inl x)).real (survEvent proc.X T) /
              proc.limitEta lam0 x :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _))
              hηx_pos.le
        _ = (proc.limitEta lam0 x / proc.etaApprox lam0 T x)⁻¹ := by
            simp only [etaApprox_def, inv_div]
        _ ≤ 2 := by
            have hge_half : 1 / 2 ≤ proc.limitEta lam0 x / proc.etaApprox lam0 T x := by
              linarith [(neg_le_abs _).trans hratio_T]
            rw [inv_le_comm₀ (by positivity) zero_lt_two]
            linarith
    have hcond_eq : (proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ =
        midTerm * (proc.limitEta lam0 x / proc.etaApprox lam0 T x) := by
      rw [condSurvLaw_def, Measure.real,
        ProbabilityTheory.cond_apply (proc.measurableSet_survEvent T),
        ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm]
      dsimp [midTerm, etaApprox_def, Measure.real]
      have h1 : ((proc.P (Sum.inl x)) (survEvent proc.X T)).toReal ≠ 0 :=
        (proc.probReal_survEvent_pos x T).ne'
      have h2 : Real.exp (lam0 * (T : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have h3 : proc.limitEta lam0 x ≠ 0 := hηx_pos.ne'
      field_simp [h1, h2, h3]
    have hstepA : |(proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ - midTerm| ≤
        2 * a1 * Real.exp (-γ * (T : ℝ)) := by
      rw [hcond_eq, show midTerm * (proc.limitEta lam0 x / proc.etaApprox lam0 T x) - midTerm =
        midTerm * (proc.limitEta lam0 x / proc.etaApprox lam0 T x - 1) by ring,
        abs_mul, abs_of_nonneg hmid_nonneg]
      calc midTerm * |proc.limitEta lam0 x / proc.etaApprox lam0 T x - 1|
          ≤ 2 * (a1 * Real.exp (-γ * (T : ℝ))) :=
            mul_le_mul hmid_le hratio_T (abs_nonneg _) zero_le_two
        _ = 2 * a1 * Real.exp (-γ * (T : ℝ)) := by ring
    let s : ℝ≥0 := T - t
    have hT_eq : T = t + s := (add_tsub_cancel_of_le htT).symm
    have hs_coe : (s : ℝ) = (T : ℝ) - (t : ℝ) := NNReal.coe_sub htT
    have hmarkov_s : (proc.P (Sum.inl x)).real (Γ ∩ survEvent proc.X T) =
        ∫ ω in Γ, (proc.P (proc.X t ω)).real (survEvent proc.X s) ∂(proc.P (Sum.inl x)) := by
      have hmeas_cem : MeasurableSet ({Sum.inr ()} : Set (E ⊕ Unit)) :=
        measurableSet_sum_iff.mpr
          ⟨by convert MeasurableSet.empty; ext z; simp,
           by convert MeasurableSet.univ; ext u; cases u; simp⟩
      have hF_meas : Measurable fun ξ : ℝ≥0 → E ⊕ Unit ↦
          Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ξ :=
        measurable_const.indicator (show MeasurableSet
          ((fun ξ' : ℝ≥0 → E ⊕ Unit ↦ ξ' s) ⁻¹' {Sum.inr ()}ᶜ) from
          (measurable_pi_apply s) hmeas_cem.compl)
      have hF_bdd : ∀ ξ : ℝ≥0 → E ⊕ Unit,
          |Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ξ| ≤ 1 := by
        intro ξ
        by_cases hξ : ξ s ≠ Sum.inr ()
        · rw [indicator_of_mem hξ]; norm_num
        · rw [indicator_of_notMem hξ]; norm_num
      have hshift := proc.markov_shift (Sum.inl x) t hΓ hF_meas hF_bdd
      have hinner : ∀ ω : Ω,
          (∫ ω', Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ))
            (fun u ↦ proc.X u ω') ∂(proc.P (proc.X t ω))) =
          (proc.P (proc.X t ω)).real (survEvent proc.X s) := by
        intro ω
        have hset : {ω' : Ω | proc.X s ω' ≠ Sum.inr ()} = survEvent proc.X s :=
          (proc.survEvent_eq_ne_cemetery s).symm
        change (∫ ω', Set.indicator {ω' : Ω | proc.X s ω' ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ω'
          ∂(proc.P (proc.X t ω))) = _
        rw [hset]
        simp only [integral_indicator_const _ (proc.measurableSet_survEvent s),
          smul_eq_mul, mul_one]
      simp only [hinner] at hshift
      have hlhs : (∫ ω in Γ,
          Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ))
            (fun u ↦ proc.X (t + u) ω) ∂(proc.P (Sum.inl x))) =
          (proc.P (Sum.inl x)).real (Γ ∩ survEvent proc.X T) := by
        have hset : {ω : Ω | proc.X (t + s) ω ≠ Sum.inr ()} = survEvent proc.X T := by
          rw [← hT_eq]; exact (proc.survEvent_eq_ne_cemetery T).symm
        change (∫ ω in Γ,
          Set.indicator {ω : Ω | proc.X (t + s) ω ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ω
          ∂(proc.P (Sum.inl x))) = _
        rw [hset, integral_indicator (proc.measurableSet_survEvent T),
          Measure.restrict_restrict (proc.measurableSet_survEvent T), inter_comm]
        simp
      exact hlhs.symm.trans hshift
    have hmid_eq : midTerm =
        Real.exp (lam0 * (t : ℝ)) *
          (∫ ω in Γ, sumExtend (proc.etaApprox lam0 s) (proc.X t ω) ∂(proc.P (Sum.inl x))) /
          proc.limitEta lam0 x := by
      dsimp [midTerm]
      rw [hmarkov_s, hT_eq, NNReal.coe_add, mul_add, Real.exp_add, mul_assoc, ← integral_const_mul]
      congr 2
      refine setIntegral_congr_fun hΓ_meas fun ω _ ↦ ?_
      cases proc.X t ω with
      | inr u =>
        cases u
        rw [sumExtend_inr, proc.probReal_cemetery_survEvent s, mul_zero]
      | inl y => simp [etaApprox_def]
    have hptwise : ∀ ω : Ω,
        |sumExtend (proc.etaApprox lam0 s) (proc.X t ω) -
          sumExtend (proc.limitEta lam0) (proc.X t ω)| ≤
        2 * a1 * Real.exp (-γ * (s : ℝ)) * sumExtend (proc.limitEta lam0) (proc.X t ω) := by
      intro ω
      cases proc.X t ω with
      | inr u => cases u; simp
      | inl y =>
        simp only [sumExtend_inl]
        have h_etab := heta_b y s
        have h_pos_s : 0 < proc.etaApprox lam0 s y := proc.etaApprox_pos lam0 s y
        have h_le2 : proc.etaApprox lam0 s y ≤ 2 * proc.limitEta lam0 y := by
          have hsub : proc.etaApprox lam0 s y - proc.limitEta lam0 y ≤
              (1 / 2) * proc.etaApprox lam0 s y := by
            calc proc.etaApprox lam0 s y - proc.limitEta lam0 y
                ≤ |proc.etaApprox lam0 s y - proc.limitEta lam0 y| := le_abs_self _
              _ ≤ a1 * proc.etaApprox lam0 s y * Real.exp (-γ * (s : ℝ)) := h_etab
              _ = (a1 * Real.exp (-γ * (s : ℝ))) * proc.etaApprox lam0 s y := by ring
              _ ≤ (1 / 2) * proc.etaApprox lam0 s y :=
                  mul_le_mul_of_nonneg_right (by rwa [hs_coe]) h_pos_s.le
          linarith
        calc |proc.etaApprox lam0 s y - proc.limitEta lam0 y|
            ≤ a1 * proc.etaApprox lam0 s y * Real.exp (-γ * (s : ℝ)) := h_etab
          _ ≤ a1 * (2 * proc.limitEta lam0 y) * Real.exp (-γ * (s : ℝ)) := by gcongr
          _ = 2 * a1 * Real.exp (-γ * (s : ℝ)) * proc.limitEta lam0 y := by ring
    have hint_diff :
        |(∫ ω in Γ, sumExtend (proc.etaApprox lam0 s) (proc.X t ω) ∂(proc.P (Sum.inl x))) -
          (∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)))| ≤
        2 * a1 * Real.exp (-γ * (s : ℝ)) *
          ∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)) := by
      have hint1 : Integrable (fun ω ↦ sumExtend (proc.etaApprox lam0 s) (proc.X t ω))
          ((proc.P (Sum.inl x)).restrict Γ) := by
        refine Integrable.mono' (integrable_const (Real.exp (lam0 * (s : ℝ))))
          ((measurable_sumExtend (proc.measurable_etaApprox lam0 s)).comp
            (proc.measurable_X t)).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        cases proc.X t ω with
        | inr u => cases u; simp [Real.exp_nonneg]
        | inl y =>
          simp only [sumExtend_inl, Real.norm_eq_abs,
            abs_of_pos (proc.etaApprox_pos lam0 s y)]
          exact proc.etaApprox_le_exp lam0 s y
      have hint2 : Integrable (fun ω ↦ sumExtend (proc.limitEta lam0) (proc.X t ω))
          ((proc.P (Sum.inl x)).restrict Γ) := by
        refine Integrable.mono' (integrable_const M_lim)
          ((measurable_sumExtend heta_meas).comp (proc.measurable_X t)).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        cases proc.X t ω with
        | inr u => cases u; simp [hMlim_pos.le]
        | inl y =>
          simp only [sumExtend_inl, Real.norm_eq_abs, abs_of_pos (heta_pos y)]
          exact heta_bdd y
      rw [← integral_sub hint1 hint2, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun ω ↦ norm_nonneg _)
        (hint2.const_mul (2 * a1 * Real.exp (-γ * (s : ℝ))))
        (.of_forall fun ω ↦ by
          change ‖sumExtend (proc.etaApprox lam0 s) (proc.X t ω) -
            sumExtend (proc.limitEta lam0) (proc.X t ω)‖ ≤ _
          rw [Real.norm_eq_abs]
          exact hptwise ω))
    have hstepB : |midTerm - proc.qProcessPred lam0 x t Γ| ≤
        2 * a1 * Real.exp (-γ * (s : ℝ)) := by
      rw [hmid_eq]
      dsimp [qProcessPred]
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hηx_pos,
        div_le_iff₀ hηx_pos]
      calc Real.exp (lam0 * (t : ℝ)) *
              |(∫ ω in Γ, sumExtend (proc.etaApprox lam0 s) (proc.X t ω) ∂(proc.P (Sum.inl x))) -
                (∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)))|
          ≤ Real.exp (lam0 * (t : ℝ)) *
              (2 * a1 * Real.exp (-γ * (s : ℝ)) *
                ∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))) :=
            mul_le_mul_of_nonneg_left hint_diff (Real.exp_nonneg _)
        _ = (2 * a1 * Real.exp (-γ * (s : ℝ))) *
              (Real.exp (lam0 * (t : ℝ)) *
                ∫ ω in Γ, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))) := by
            ring
        _ ≤ (2 * a1 * Real.exp (-γ * (s : ℝ))) * proc.limitEta lam0 x := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hq1 := hq_le_one
            dsimp [qProcessPred] at hq1
            rwa [div_le_one hηx_pos] at hq1
    have hexp_T_le : Real.exp (-γ * (T : ℝ)) ≤ Real.exp (-γ * ((T : ℝ) - (t : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith [t.coe_nonneg])
    have ha1_le : 4 * a1 ≤ a2 / 2 := by
      have : 8 * a1 ≤ a2 := le_max_left _ _
      linarith
    calc |(proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ - proc.qProcessPred lam0 x t Γ|
        ≤ |(proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ - midTerm| +
            |midTerm - proc.qProcessPred lam0 x t Γ| := abs_sub_le _ _ _
      _ ≤ 2 * a1 * Real.exp (-γ * (T : ℝ)) + 2 * a1 * Real.exp (-γ * (s : ℝ)) :=
          add_le_add hstepA hstepB
      _ ≤ 2 * a1 * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) +
            2 * a1 * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by
          rw [hs_coe]
          gcongr
      _ = 4 * a1 * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by ring
      _ ≤ (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) :=
          mul_le_mul_of_nonneg_right ha1_le (Real.exp_nonneg _)
  · push Not at hlarge
    have habs_le1 : |(proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ -
        proc.qProcessPred lam0 x t Γ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hexp_ge : 1 ≤ Real.exp (γ * K0) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hlarge.le])
    have ha2_ge : Real.exp (γ * K0) ≤ a2 / 2 := by
      have : 2 * Real.exp (γ * K0) ≤ a2 := le_max_right _ _
      linarith
    calc |(proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ - proc.qProcessPred lam0 x t Γ|
        ≤ 1 := habs_le1
      _ ≤ Real.exp (γ * K0) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := hexp_ge
      _ ≤ (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) :=
          mul_le_mul_of_nonneg_right ha2_ge (Real.exp_nonneg _)

/-- On $\mathcal{F}_t$, any $Q$-process satisfying Eq. (1.4) agrees with the Doob
$h$-transform `qProcessPred` (line 374). -/
theorem qProcess_eq_qProcessPred {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    {Q : E → Measure Ω} (hQ : proc.IsQProcess Q)
    (x : E) (t : ℝ≥0) {Γ : Set Ω} (hΓ : MeasurableSet[proc.filt t] Γ) :
    (Q x).real Γ = proc.qProcessPred lam0 x t Γ := by
  obtain ⟨a2, ha2_pos, hbound⟩ := proc.condSurvLaw_sub_qProcessPred_le hconv hlam0
  rcases hconv with ⟨_, _, hγ, _⟩
  have h1 := hQ.2 x t hΓ
  have hcoe_atTop : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 0, le_max_right _ _⟩, fun T hT ↦ (le_max_left b 0).trans (NNReal.coe_le_coe.mpr hT)⟩
  have h2 : Tendsto (fun T : ℝ≥0 ↦ (proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ)
      atTop (𝓝 (proc.qProcessPred lam0 x t Γ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht : Tendsto (fun T : ℝ≥0 ↦ (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))))
        atTop (𝓝 0) := by
      have hshift : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ) - (t : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-(t : ℝ)) hcoe_atTop
      have hexp :=
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).comp
          hshift
      simpa only [Function.comp_apply, id_eq, mul_zero] using hexp.const_mul (a2 / 2)
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨max N0 t, fun T hT ↦ ?_⟩
    have hT_ge_t : t ≤ T := le_of_max_le_right hT
    have hT_ge_N0 : N0 ≤ T := le_of_max_le_left hT
    rw [Real.dist_eq]
    have hN0_T := hN0 T hT_ge_N0
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))] at hN0_T
    exact (hbound x t T hT_ge_t hΓ).trans_lt hN0_T
  exact tendsto_nhds_unique h1 h2

/-- **Theorem 2.1, Part II** (Eq. (2.2), lines 215–220):
under `UniformExpConvQSD`, there exists $a_2 > 0$ such that for all $x \in E$, $t \ge 0$, and
$T \ge t$, the total variation distance between $\mathbb{Q}_x$ and
$\mathbb{P}_x(\cdot \mid T < \tau_\partial)$ restricted to $\mathcal{F}_t$ satisfies
$\|\mathbb{Q}_x|_{\mathcal{F}_t} -
\mathbb{P}_x(\cdot \mid T < \tau_\partial)|_{\mathcal{F}_t}\|_{\mathrm{TV}} \le
a_2 e^{-\gamma(T - t)}$, and in particular
$|\mathbb{Q}_x(\Gamma) - \mathbb{P}_x(\Gamma \mid T < \tau_\partial)| \le a_2 e^{-\gamma(T - t)}$
for every $\Gamma \in \mathcal{F}_t$. -/
theorem thm_main1_qproc_tv_rate {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0,
      (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    {Q : E → Measure Ω} (hQ : proc.IsQProcess Q) :
    ∃ a2 : ℝ, 0 < a2 ∧ ∀ (x : E) (t T : ℝ≥0), t ≤ T →
      @tvDist Ω (proc.filt t) ((Q x).trim (proc.filt.le t))
        ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) ≤
          a2 * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) ∧
      ∀ {Γ : Set Ω}, MeasurableSet[proc.filt t] Γ →
        |(Q x).real Γ - (proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ| ≤
          a2 * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by
  obtain ⟨a2, ha2_pos, hbound⟩ := proc.condSurvLaw_sub_qProcessPred_le hconv hlam0
  refine ⟨a2, ha2_pos, fun x t T htT ↦ ?_⟩
  have hQx_prob : IsProbabilityMeasure (Q x) := hQ.1 x
  have hcond_prob : IsProbabilityMeasure (proc.condSurvLaw (proc.P (Sum.inl x)) T) :=
    proc.isProbabilityMeasure_condSurvLaw (proc.prob_surv_pos x T)
  have hptwise : ∀ {Γ : Set Ω}, MeasurableSet[proc.filt t] Γ →
      |(Q x).real Γ - (proc.condSurvLaw (proc.P (Sum.inl x)) T).real Γ| ≤
        (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by
    intro Γ hΓ
    rw [proc.qProcess_eq_qProcessPred hconv hlam0 hQ x t hΓ, abs_sub_comm]
    exact hbound x t T htT hΓ
  have htrim_apply : ∀ (μ : Measure Ω) {Γ : Set Ω},
      MeasurableSet[proc.filt t] Γ → (μ.trim (proc.filt.le t)) Γ = μ Γ :=
    fun μ _ hΓ ↦ trim_measurableSet_eq (proc.filt.le t) hΓ
  have htrim_Q : @IsProbabilityMeasure Ω (proc.filt t) ((Q x).trim (proc.filt.le t)) :=
    ⟨by rw [htrim_apply (Q x) (@MeasurableSet.univ Ω (proc.filt t)), measure_univ]⟩
  have htrim_C : @IsProbabilityMeasure Ω (proc.filt t)
      ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) :=
    ⟨by rw [htrim_apply (proc.condSurvLaw (proc.P (Sum.inl x)) T)
      (@MeasurableSet.univ Ω (proc.filt t)), measure_univ]⟩
  have hetv : @etvDist Ω (proc.filt t) ((Q x).trim (proc.filt.le t))
      ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) ≤
      2 * ENNReal.ofReal ((a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) := by
    have huniv_eq : ((Q x).trim (proc.filt.le t)) univ =
        ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) univ := by
      rw [htrim_apply (Q x) (@MeasurableSet.univ Ω (proc.filt t)),
        htrim_apply (proc.condSurvLaw (proc.P (Sum.inl x)) T)
          (@MeasurableSet.univ Ω (proc.filt t)),
        measure_univ, measure_univ]
    rw [@etvDist_le_two_mul_iff Ω (proc.filt t) _ _ _ huniv_eq]
    intro Γ hΓ
    have h1 : @Measure.real Ω (proc.filt t) ((Q x).trim (proc.filt.le t)) Γ ≤
        @Measure.real Ω (proc.filt t)
          ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) Γ +
        (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by
      change (((Q x).trim (proc.filt.le t)) Γ).toReal ≤
        (((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) Γ).toReal +
          (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ)))
      rw [htrim_apply (Q x) hΓ, htrim_apply (proc.condSurvLaw (proc.P (Sum.inl x)) T) hΓ]
      have hp := (le_abs_self _).trans (hptwise hΓ)
      simp only [Measure.real] at hp
      linarith
    have h2 := ENNReal.ofReal_le_ofReal h1
    have hnonneg : 0 ≤ (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by positivity
    rwa [ENNReal.ofReal_add (@measureReal_nonneg Ω (proc.filt t) _ _) hnonneg,
      ofReal_measureReal, ofReal_measureReal] at h2
  have htv : @tvDist Ω (proc.filt t) ((Q x).trim (proc.filt.le t))
      ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) ≤
      a2 * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    have hnonneg : 0 ≤ (a2 / 2) * Real.exp (-γ * ((T : ℝ) - (t : ℝ))) := by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnonneg] at htr
    change @tvDist Ω (proc.filt t) ((Q x).trim (proc.filt.le t))
      ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) ≤ _ at htr
    linarith
  refine ⟨htv, fun {Γ} hΓ ↦ (hptwise hΓ).trans ?_⟩
  have : a2 / 2 ≤ a2 := by linarith
  exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)

end AbsorbedMarkovProcess

end EigenfunctionConvergence

end Papers.arxiv_1611_02473
