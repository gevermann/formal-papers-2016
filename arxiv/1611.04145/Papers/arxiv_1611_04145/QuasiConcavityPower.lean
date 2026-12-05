module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Zheng, Lingyang Song, Dusit Niyato,
   Zhu Han, "Resource Allocation in Wireless Powered Relay Networks: A Bargaining Game
   Approach", arXiv:1611.04145 (v1), https://arxiv.org/abs/1611.04145. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_04145.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Concavity of Rate-Matched Data Transmission Power Control

Formalizes Section III.C and Appendix C of Zijie Zheng, Lingyang Song, Dusit Niyato, and Zhu Han,
*Resource Allocation in Wireless Powered Relay Networks: A Bargaining Game Approach*
(`arXiv:1611.04145v1`), analyzing the data transmission power subproblem with fixed energy
transmission power and time division.

## Main declarations

- `Papers.arxiv_1611_04145.reducedPowerObj`: one-dimensional rate-matched relay power objective
  $\Phi(P^r) = \left(\prod_{i=1}^N \frac{\log(1 + L_1^i P^r)}{L_3^i((1 + L_1^i P^r)^{L_2^i} - 1)
  + L_4^i}\right) (K_1 - K_2 P^r)$.
- `Papers.arxiv_1611_04145.powerCoeffL₁`–`Papers.arxiv_1611_04145.powerCoeffK₂`,
  `Papers.arxiv_1611_04145.rateMatchedStrategy`,
  `Papers.arxiv_1611_04145.nashObjective_eq_reducedPowerObj`: exact algebraic reduction from
  `nashObjective` under hop-rate equality `sourceRate = relayRate` to `reducedPowerObj`.
- `Papers.arxiv_1611_04145.deriv_reducedPowerObj_near_zero_pos`,
  `Papers.arxiv_1611_04145.deriv_reducedPowerObj_near_top_neg`: strict positivity of $\Phi'(P^r)$
  near $0^+$ (when at least one $L_4^i > 0$) and strict negativity near $(K_1 / K_2)^-$.
- `Papers.arxiv_1611_04145.quasiconcaveOn_reducedPowerObj`,
  `Papers.arxiv_1611_04145.quasiconcaveOn_nashObjective_rateMatched`: quasi-concavity of the
  rate-matched one-dimensional relay power objective on $(0, K_1 / K_2)$.
- `Papers.arxiv_1611_04145.lemma_quasipowerproof2_single`: single-factor second-derivative sign
  implication $\Phi''(P^r) \ge 0 \implies \Phi'(P^r) < 0$ for $N = 1$.
- `Papers.arxiv_1611_04145.counterexample_the_quasipower_joint`,
  `Papers.arxiv_1611_04145.counterexample_lem_quasipowerproof2`: concrete counterexamples showing
  that the unreduced joint power objective in $(\{P_i^{s0}\}, P^r)$ is not quasi-concave and that
  extending the second-derivative sign implication $\Phi''(P^r) \ge 0 \implies \Phi'(P^r) \le 0$
  to the coupled objective fails for $N = 2$.

## Source correspondence

- `arXiv:1611.04145v1`, Section III.C (Theorem 2) and Appendix C (equations `(23)`–`(30)`,
  Steps 1–2, Lemmas 2–3).

## Formalization notes

1. Before substituting the nonlinear hop-rate equality, the Nash bargaining objective with fixed
   $(\{P_i^{s1}\}, \{\alpha_i\}, \{\beta_i\}, \{\gamma_i\})$ is not jointly quasi-concave in
   $(\{P_i^{s0}\}, P^r)$ (`counterexample_the_quasipower_joint`); quasi-concavity holds for the
   rate-matched one-dimensional objective in $P^r$ (`quasiconcaveOn_reducedPowerObj`).
2. In equation `(24)`, $L_3^i$ writes ${h_i}^2$ for $|h_i|^2$, $L_4^i$ writes $P_0^s$ for general
   $P_i^{s1}$, $K_1$ omits $|h_i|^2$, and passing from `nashObjective` to `reducedPowerObj` factors
   out $\prod_{i=1}^N (\gamma_i T)$. In Lemma 2 (equation `(26)`), boundary singularities at $0$
   and $K_1 / K_2$ are formalized on open neighborhoods `(0, δ)` (requiring $\exists i_0, L_4^{i_0}
   > 0$) and `(K₁ / K₂ - δ, K₁ / K₂)`.
3. In Appendix C Step 2, Lemma 3 is stated for the decoupled single variable $P_1^r$; for $N = 1$
   the implication $\Phi'' \ge 0 \implies \Phi' < 0$ holds after correcting sign and factoring
   typos in equations `(28)`–`(29)` (`lemma_quasipowerproof2_single`). Step 1–2's variable-splitting
   reduction does not yield coupled multi-pair quasi-concavity, and the coupled $N = 2$ objective
   admits points on $(0, K_1 / K_2)$ with both $\Phi'(P^r) > 0$ and $\Phi''(P^r) > 0$
   (`counterexample_lem_quasipowerproof2`); general-$N$ quasi-concavity is proved via strict
   antitonicity of $P^r \Phi'(P^r) / \Phi(P^r)$. See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1611_04145

open scoped BigOperators

noncomputable section

public section

/-! ### One-Dimensional Rate-Matched Power Objective -/

/-- One-dimensional rate-matched relay power objective
$\Phi(P^r) = \left(\prod_{i=1}^N \frac{\log(1 + L_1^i P^r)}{L_3^i((1 + L_1^i P^r)^{L_2^i} - 1)
+ L_4^i}\right) (K_1 - K_2 P^r)$. -/
def reducedPowerObj (N : ℕ) (L₁ L₂ L₃ L₄ : Fin N → ℝ) (K₁ K₂ pr : ℝ) : ℝ :=
  (∏ i, Real.log (1 + L₁ i * pr) / (L₃ i * ((1 + L₁ i * pr) ^ L₂ i - 1) + L₄ i)) * (K₁ - K₂ * pr)

theorem reducedPowerObj_def (N : ℕ) (L₁ L₂ L₃ L₄ : Fin N → ℝ) (K₁ K₂ pr : ℝ) :
    reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ pr =
      (∏ i, Real.log (1 + L₁ i * pr) / (L₃ i * ((1 + L₁ i * pr) ^ L₂ i - 1) + L₄ i)) *
        (K₁ - K₂ * pr) := by
  unfold reducedPowerObj; rfl

/-- Second-hop SNR gain coefficient $L_1^i = |g_i|^2 / \sigma^2$. -/
def powerCoeffL₁ {N : ℕ} (p : NetworkParams N) (i : Fin N) : ℝ := p.gSq i / p.σSq

@[simp]
theorem powerCoeffL₁_apply {N : ℕ} (p : NetworkParams N) (i : Fin N) :
    powerCoeffL₁ p i = p.gSq i / p.σSq := by unfold powerCoeffL₁; rfl

/-- Second-to-first hop time ratio $L_2^i = \gamma_i / \beta_i$. -/
def powerCoeffL₂ {N : ℕ} (x : Strategy N) (i : Fin N) : ℝ := x.γ i / x.β i

@[simp]
theorem powerCoeffL₂_apply {N : ℕ} (x : Strategy N) (i : Fin N) :
    powerCoeffL₂ x i = x.γ i / x.β i := by unfold powerCoeffL₂; rfl

/-- First-hop data energy scaling coefficient $L_3^i = \beta_i T \sigma^2 / |h_i|^2$. -/
def powerCoeffL₃ {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  x.β i * p.T * p.σSq / p.hSq i

@[simp]
theorem powerCoeffL₃_apply {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    powerCoeffL₃ p x i = x.β i * p.T * p.σSq / p.hSq i := by unfold powerCoeffL₃; rfl

/-- Source energy-transfer expenditure coefficient $L_4^i = \alpha_i T P_i^{s1}$. -/
def powerCoeffL₄ {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  x.α i * p.T * x.ps1 i

@[simp]
theorem powerCoeffL₄_apply {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    powerCoeffL₄ p x i = x.α i * p.T * x.ps1 i := by unfold powerCoeffL₄; rfl

/-- Net harvested relay energy intercept
$K_1 = \eta T \sum_{i=1}^N \alpha_i P_i^{s1} |h_i|^2 - E_0$. -/
def powerCoeffK₁ {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℝ :=
  p.η * p.T * (∑ i, x.α i * x.ps1 i * p.hSq i) - p.E₀

@[simp]
theorem powerCoeffK₁_apply {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    powerCoeffK₁ p x = p.η * p.T * (∑ i, x.α i * x.ps1 i * p.hSq i) - p.E₀ := by
  unfold powerCoeffK₁; rfl

/-- Relay forwarding duration slope $K_2 = T \sum_{i=1}^N \gamma_i$. -/
def powerCoeffK₂ {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℝ := p.T * ∑ i, x.γ i

@[simp]
theorem powerCoeffK₂_apply {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    powerCoeffK₂ p x = p.T * ∑ i, x.γ i := by unfold powerCoeffK₂; rfl

/-- Source data transmission power
$P_i^{s0}(P^r) = \frac{\sigma^2}{|h_i|^2}\big((1 + \frac{|g_i|^2}{\sigma^2} P^r)^{\gamma_i/\beta_i}
- 1\big)$ determined by hop-rate equality for relay power `pr`. -/
def rateMatchedPs0 {N : ℕ} (p : NetworkParams N) (x : Strategy N) (pr : ℝ) (i : Fin N) : ℝ :=
  (p.σSq / p.hSq i) * ((1 + (p.gSq i / p.σSq) * pr) ^ (x.γ i / x.β i) - 1)

@[simp]
theorem rateMatchedPs0_apply {N : ℕ} (p : NetworkParams N) (x : Strategy N) (pr : ℝ) (i : Fin N) :
    rateMatchedPs0 p x pr i =
      (p.σSq / p.hSq i) * ((1 + (p.gSq i / p.σSq) * pr) ^ (x.γ i / x.β i) - 1) := by
  unfold rateMatchedPs0; rfl

/-- Strategy obtained from `x` by setting relay power to `pr` and source data powers to
`rateMatchedPs0 p x pr` while holding `(ps1, α, β, γ)` fixed. -/
def rateMatchedStrategy {N : ℕ} (p : NetworkParams N) (x : Strategy N) (pr : ℝ) : Strategy N :=
  { x with ps0 := rateMatchedPs0 p x pr, pr := pr }

/-- For nonnegative relay power `pr` and positive first-hop durations `x.β i > 0`,
`rateMatchedStrategy p x pr` satisfies hop-rate equality `sourceRate = relayRate` on every pair. -/
theorem sourceRate_rateMatchedStrategy_eq_relayRate {N : ℕ} (p : NetworkParams N)
    (x : Strategy N) {pr : ℝ} (hpr : 0 ≤ pr) (hβ : ∀ i, 0 < x.β i) (i : Fin N) :
    sourceRate p (rateMatchedStrategy p x pr) i = relayRate p (rateMatchedStrategy p x pr) i := by
  rw [sourceRate_def, relayRate_def]
  have hβi : x.β i ≠ 0 := (hβ i).ne'
  have hh : p.hSq i ≠ 0 := (p.hSq_pos i).ne'
  have hσ : p.σSq ≠ 0 := p.σSq_pos.ne'
  have hu : 0 < 1 + (p.gSq i / p.σSq) * pr := by
    have := p.gSq_pos i; have := p.σSq_pos; positivity
  have hinner : 1 + rateMatchedPs0 p x pr i * p.hSq i / p.σSq =
      (1 + (p.gSq i / p.σSq) * pr) ^ (x.γ i / x.β i) := by
    rw [rateMatchedPs0_apply]; field_simp [hh, hσ]; ring
  change x.β i * Real.log (1 + rateMatchedPs0 p x pr i * p.hSq i / p.σSq) =
    x.γ i * Real.log (1 + pr * p.gSq i / p.σSq)
  rw [hinner, Real.rpow_def_of_pos hu, Real.log_exp]
  have harg : (p.gSq i / p.σSq) * pr = pr * p.gSq i / p.σSq := by ring
  rw [harg]; field_simp [hβi]

/-- Under hop-rate equality `sourceRate p x i = relayRate p x i`, `nashObjective p x` equals
`reducedPowerObj` with network coefficients `powerCoeffL₁`–`powerCoeffK₂` up to the positive
time-scaling factor `∏ i, x.γ i * p.T`. -/
theorem nashObjective_eq_reducedPowerObj {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    (hβ : ∀ i, 0 < x.β i) (hps0 : ∀ i, 0 ≤ x.ps0 i) (hpr : 0 ≤ x.pr)
    (hrate : ∀ i, sourceRate p x i = relayRate p x i) :
    nashObjective p x =
      (∏ i, x.γ i * p.T) *
        reducedPowerObj N (powerCoeffL₁ p) (powerCoeffL₂ x) (powerCoeffL₃ p x)
          (powerCoeffL₄ p x) (powerCoeffK₁ p x) (powerCoeffK₂ p x) x.pr := by
  rw [nashObjective_def, reducedPowerObj_def, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sourceUtility_def, pairCapacity_def, hrate i, min_self, relayRate_def, sourceEnergy_def]
    have hβi : x.β i ≠ 0 := (hβ i).ne'
    have hT : p.T ≠ 0 := p.T_pos.ne'
    have hh : p.hSq i ≠ 0 := (p.hSq_pos i).ne'
    have hσ : p.σSq ≠ 0 := p.σSq_pos.ne'
    have hu1 : 0 < 1 + x.ps0 i * p.hSq i / p.σSq := by
      have := hps0 i; have := p.hSq_pos i; have := p.σSq_pos; positivity
    have hu2 : 0 < 1 + (p.gSq i / p.σSq) * x.pr := by
      have := p.gSq_pos i; have := p.σSq_pos; positivity
    have harg : x.pr * p.gSq i / p.σSq = (p.gSq i / p.σSq) * x.pr := by ring
    have hlog_eq : Real.log (1 + x.ps0 i * p.hSq i / p.σSq) =
        Real.log ((1 + (p.gSq i / p.σSq) * x.pr) ^ (x.γ i / x.β i)) := by
      have hr := hrate i
      rw [sourceRate_def, relayRate_def, harg] at hr
      rw [Real.rpow_def_of_pos hu2, Real.log_exp]
      have hdiv : Real.log (1 + x.ps0 i * p.hSq i / p.σSq) =
          x.γ i * Real.log (1 + p.gSq i / p.σSq * x.pr) / x.β i :=
        (eq_div_iff hβi).mpr (by linarith)
      rw [hdiv]; ring
    have hexp_eq : 1 + x.ps0 i * p.hSq i / p.σSq =
        (1 + (p.gSq i / p.σSq) * x.pr) ^ (x.γ i / x.β i) := by
      have := congrArg Real.exp hlog_eq
      rwa [Real.exp_log hu1, Real.exp_log (Real.rpow_pos_of_pos hu2 _)] at this
    have hps0_eq : x.ps0 i * x.β i =
        (x.β i * p.σSq / p.hSq i) * ((1 + (p.gSq i / p.σSq) * x.pr) ^ (x.γ i / x.β i) - 1) := by
      have hsub : x.ps0 i * p.hSq i / p.σSq =
          (1 + (p.gSq i / p.σSq) * x.pr) ^ (x.γ i / x.β i) - 1 := by linarith
      calc x.ps0 i * x.β i
          = (x.β i * p.σSq / p.hSq i) * (x.ps0 i * p.hSq i / p.σSq) := by field_simp [hh, hσ]
        _ = (x.β i * p.σSq / p.hSq i) *
              ((1 + (p.gSq i / p.σSq) * x.pr) ^ (x.γ i / x.β i) - 1) := by rw [hsub]
    have hden : p.T * (x.ps1 i * x.α i + x.ps0 i * x.β i) =
        powerCoeffL₃ p x i * ((1 + powerCoeffL₁ p i * x.pr) ^ powerCoeffL₂ x i - 1) +
          powerCoeffL₄ p x i := by
      simp only [powerCoeffL₁_apply, powerCoeffL₂_apply, powerCoeffL₃_apply, powerCoeffL₄_apply]
      rw [hps0_eq]; ring
    rw [← hden, harg, ← powerCoeffL₁_apply]
    by_cases hE : x.ps1 i * x.α i + x.ps0 i * x.β i = 0
    · simp [hE]
    · field_simp [hT, hE]
  · rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def, powerCoeffK₁_apply,
      powerCoeffK₂_apply]
    ring

/-- Specialization of `nashObjective_eq_reducedPowerObj` to any feasible rate-matched strategy. -/
theorem IsFeasible.nashObjective_eq_reducedPowerObj {N : ℕ} [NeZero N]
    {p : NetworkParams N} {x : Strategy N} (hx : IsFeasible p x)
    (hrate : ∀ i, sourceRate p x i = relayRate p x i) :
    nashObjective p x =
      (∏ i, x.γ i * p.T) *
        reducedPowerObj N (powerCoeffL₁ p) (powerCoeffL₂ x) (powerCoeffL₃ p x)
          (powerCoeffL₄ p x) (powerCoeffK₁ p x) (powerCoeffK₂ p x) x.pr :=
  Papers.arxiv_1611_04145.nashObjective_eq_reducedPowerObj p x hx.β_pos
    hx.powerValid.ps0_nonneg hx.powerValid.pr_nonneg hrate

/-! ### Logarithmic Derivative and Strict Antitonicity -/

private lemma one_lt_rpow_of_pos {u p : ℝ} (hu : 1 < u) (hp : 0 < p) : 1 < u ^ p := by
  rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hu)]
  exact Real.one_lt_exp_iff.mpr (mul_pos (Real.log_pos hu) hp)

private lemma sq_exp_sub_one_gt {t : ℝ} (ht : 0 < t) :
    t ^ 2 * Real.exp t < (Real.exp t - 1) ^ 2 := by
  let s := t / 2
  have hs : 0 < s := by positivity
  let φ : ℝ → ℝ := fun y ↦ Real.exp y - Real.exp (-y) - 2 * y
  have hderiv : ∀ y, HasDerivAt φ (Real.exp y + Real.exp (-y) - 2) y := fun y ↦ by
    have hd := ((Real.hasDerivAt_exp y).sub (hasDerivAt_id y).neg.exp).sub
      ((hasDerivAt_id y).const_mul (2 : ℝ))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hs
    (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) (fun y _ ↦ hderiv y)
  have hc_ne : Real.exp c - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hc.1).ne'
  have hφ'c : 0 < Real.exp c + Real.exp (-c) - 2 := by
    have hsq : 0 < Real.exp (-c) * (Real.exp c - 1) ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hc_ne)
    have hexp : Real.exp (-c) * Real.exp c = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hid : Real.exp (-c) * (Real.exp c - 1) ^ 2 = Real.exp c + Real.exp (-c) - 2 := by
      calc Real.exp (-c) * (Real.exp c - 1) ^ 2
          = (Real.exp (-c) * Real.exp c) * Real.exp c - 2 * (Real.exp (-c) * Real.exp c) +
              Real.exp (-c) := by ring
        _ = Real.exp c + Real.exp (-c) - 2 := by rw [hexp]; ring
    linarith
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφs : 0 < φ s := by
    rw [hφ0, sub_zero, sub_zero] at hslope
    exact (div_pos_iff_of_pos_right hs).mp (hslope ▸ hφ'c)
  have hexp_2s : Real.exp t = Real.exp s ^ 2 := by
    have ht_eq : t = s + s := by dsimp [s]; ring
    rw [ht_eq, Real.exp_add, sq]
  have hmul : 2 * s * Real.exp s < Real.exp t - 1 := by
    have hprod : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have : 0 < φ s * Real.exp s := mul_pos hφs (Real.exp_pos s)
    have hexpand : φ s * Real.exp s = Real.exp s ^ 2 - 1 - 2 * s * Real.exp s := by
      calc (Real.exp s - Real.exp (-s) - 2 * s) * Real.exp s
          = Real.exp s ^ 2 - Real.exp (-s) * Real.exp s - 2 * s * Real.exp s := by ring
        _ = Real.exp s ^ 2 - 1 - 2 * s * Real.exp s := by rw [hprod]
    linarith
  have hpos_lhs : 0 < 2 * s * Real.exp s := by positivity
  calc t ^ 2 * Real.exp t
      = (2 * s * Real.exp s) ^ 2 := by rw [hexp_2s]; dsimp [s]; ring
    _ < (Real.exp t - 1) ^ 2 := sq_lt_sq' (by linarith) hmul

private def scaledPowerAux (L₂ r u : ℝ) : ℝ :=
  ((u - 1) / u) * (1 / Real.log u - L₂ * u ^ L₂ / (u ^ L₂ - 1 + r))

private lemma strictAntiOn_scaledPowerAux {L₂ r : ℝ} (hL₂ : 0 < L₂) (hr : 0 ≤ r) :
    StrictAntiOn (scaledPowerAux L₂ r) (Set.Ioi 1) := by
  let g : ℝ → ℝ := fun w ↦ 1 / w - L₂ * Real.exp (L₂ * w) / (Real.exp (L₂ * w) - 1 + r)
  let f : ℝ → ℝ := fun w ↦ (1 - Real.exp (-w)) * g w
  have hf_deriv : ∀ w > 0, HasDerivAt f
      (Real.exp (-w) * (g w + (Real.exp w - 1) *
        (-1 / w ^ 2 - L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w) /
          (Real.exp (L₂ * w) - 1 + r) ^ 2))) w := by
    intro w hw
    have hw_ne : w ≠ 0 := hw.ne'
    have ht : 0 < L₂ * w := mul_pos hL₂ hw
    have hd_pos : 0 < Real.exp (L₂ * w) - 1 + r := by linarith [Real.one_lt_exp_iff.mpr ht]
    have hd_ne : Real.exp (L₂ * w) - 1 + r ≠ 0 := hd_pos.ne'
    have h1 : HasDerivAt (fun y ↦ 1 - Real.exp (-y)) (Real.exp (-w)) w := by
      refine ((hasDerivAt_id w).neg.exp.const_sub 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ rfl) |>.congr_deriv ?_
      dsimp; ring
    have hg1 : HasDerivAt (fun y ↦ 1 / y) (-1 / w ^ 2) w :=
      ((hasDerivAt_id w).inv hw_ne).congr_of_eventuallyEq (Filter.Eventually.of_forall one_div)
    have hep : HasDerivAt (fun y ↦ Real.exp (L₂ * y)) (L₂ * Real.exp (L₂ * w)) w := by
      refine ((hasDerivAt_id w).const_mul L₂).exp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ rfl) |>.congr_deriv ?_
      dsimp; ring
    have hnum : HasDerivAt (fun y ↦ L₂ * Real.exp (L₂ * y)) (L₂ ^ 2 * Real.exp (L₂ * w)) w :=
      (hep.const_mul L₂).congr_deriv (by ring)
    have hden : HasDerivAt (fun y ↦ Real.exp (L₂ * y) - 1 + r) (L₂ * Real.exp (L₂ * w)) w := by
      simpa using (hep.sub_const 1).add_const r
    have hg : HasDerivAt g
        (-1 / w ^ 2 - L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w) /
          (Real.exp (L₂ * w) - 1 + r) ^ 2) w := by
      refine (hg1.sub (hnum.div hden hd_ne)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ rfl) |>.congr_deriv ?_
      field_simp [hw_ne, hd_ne]; ring
    refine (h1.mul hg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl) |>.congr_deriv ?_
    have hp : Real.exp (-w) * Real.exp w = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_inv : 1 - Real.exp (-w) = Real.exp (-w) * (Real.exp w - 1) := by
      calc 1 - Real.exp (-w) = Real.exp (-w) * Real.exp w - Real.exp (-w) := by rw [hp]
        _ = Real.exp (-w) * (Real.exp w - 1) := by ring
    rw [hexp_inv]; ring
  have hf_anti : StrictAntiOn f (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun w hw ↦ (hf_deriv w hw).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro w hw
      have hw_pos : 0 < w := hw
      rw [(hf_deriv w hw_pos).deriv]
      have ht : 0 < L₂ * w := mul_pos hL₂ hw_pos
      have hw_ne : w ≠ 0 := hw_pos.ne'
      have hew_gt : 1 + w < Real.exp w := by linarith [Real.add_one_lt_exp hw_ne]
      have hew_pos : 0 < Real.exp w - 1 := by linarith
      have het_gt : 1 < Real.exp (L₂ * w) := Real.one_lt_exp_iff.mpr ht
      have het_pos : 0 < Real.exp (L₂ * w) - 1 := by linarith
      have hD_pos : 0 < Real.exp (L₂ * w) - 1 + r := by linarith
      have hD_ne : Real.exp (L₂ * w) - 1 + r ≠ 0 := hD_pos.ne'
      have het_lin : Real.exp (L₂ * w) - 1 - L₂ * w * Real.exp (L₂ * w) < 0 := by
        have hnt : 1 - L₂ * w < Real.exp (-(L₂ * w)) := by
          linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')]
        have hprod : Real.exp (-(L₂ * w)) * Real.exp (L₂ * w) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith [mul_lt_mul_of_pos_right hnt (Real.exp_pos (L₂ * w))]
      have hsq_t := sq_exp_sub_one_gt ht
      have hc2 : (1 + w - Real.exp w) * r ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)
      have hc1 : (2 * (1 + w - Real.exp w) * (Real.exp (L₂ * w) - 1) -
          L₂ * w * w * Real.exp (L₂ * w) -
          (Real.exp w - 1) * (L₂ * w) ^ 2 * Real.exp (L₂ * w)) * r ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg _ hr
        have : 0 < L₂ * w * w * Real.exp (L₂ * w) := by positivity
        have : 0 < (Real.exp w - 1) * (L₂ * w) ^ 2 * Real.exp (L₂ * w) := by positivity
        linarith [mul_neg_of_neg_of_pos (show 2 * (1 + w - Real.exp w) < 0 by linarith) het_pos]
      have hc0 : w * (Real.exp (L₂ * w) - 1) *
          (Real.exp (L₂ * w) - 1 - L₂ * w * Real.exp (L₂ * w)) -
          (Real.exp w - 1) * ((Real.exp (L₂ * w) - 1) ^ 2 - (L₂ * w) ^ 2 * Real.exp (L₂ * w)) <
          0 := by
        have hp1 := mul_neg_of_pos_of_neg (mul_pos hw_pos het_pos) het_lin
        have hp2 : 0 < (Real.exp w - 1) *
            ((Real.exp (L₂ * w) - 1) ^ 2 - (L₂ * w) ^ 2 * Real.exp (L₂ * w)) :=
          mul_pos hew_pos (by linarith)
        linarith
      have hid : w ^ 2 * (Real.exp (L₂ * w) - 1 + r) ^ 2 *
          (g w + (Real.exp w - 1) *
            (-1 / w ^ 2 - L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w) /
              (Real.exp (L₂ * w) - 1 + r) ^ 2)) =
          (1 + w - Real.exp w) * r ^ 2 +
            (2 * (1 + w - Real.exp w) * (Real.exp (L₂ * w) - 1) -
              L₂ * w * w * Real.exp (L₂ * w) -
              (Real.exp w - 1) * (L₂ * w) ^ 2 * Real.exp (L₂ * w)) * r +
            (w * (Real.exp (L₂ * w) - 1) *
              (Real.exp (L₂ * w) - 1 - L₂ * w * Real.exp (L₂ * w)) -
              (Real.exp w - 1) *
                ((Real.exp (L₂ * w) - 1) ^ 2 - (L₂ * w) ^ 2 * Real.exp (L₂ * w))) := by
        dsimp only [g]
        have hD2_ne : (Real.exp (L₂ * w) - 1 + r) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
        have h1 : w ^ 2 * (1 / w) = w := by field_simp [hw_ne]
        have h2 : (Real.exp (L₂ * w) - 1 + r) *
            (L₂ * Real.exp (L₂ * w) / (Real.exp (L₂ * w) - 1 + r)) = L₂ * Real.exp (L₂ * w) :=
          mul_div_cancel₀ _ hD_ne
        have h3 : w ^ 2 * (-1 / w ^ 2) = -1 := by field_simp [hw_ne]
        have h4 : (Real.exp (L₂ * w) - 1 + r) ^ 2 *
            (L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w) / (Real.exp (L₂ * w) - 1 + r) ^ 2) =
            L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w) :=
          mul_div_cancel₀ _ hD2_ne
        calc w ^ 2 * (Real.exp (L₂ * w) - 1 + r) ^ 2 *
              (1 / w - L₂ * Real.exp (L₂ * w) / (Real.exp (L₂ * w) - 1 + r) +
                (Real.exp w - 1) * (-1 / w ^ 2 - L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w) /
                  (Real.exp (L₂ * w) - 1 + r) ^ 2))
            = (Real.exp (L₂ * w) - 1 + r) ^ 2 * (w ^ 2 * (1 / w)) -
                w ^ 2 * (Real.exp (L₂ * w) - 1 + r) *
                  ((Real.exp (L₂ * w) - 1 + r) *
                    (L₂ * Real.exp (L₂ * w) / (Real.exp (L₂ * w) - 1 + r))) +
                (Real.exp w - 1) *
                  ((Real.exp (L₂ * w) - 1 + r) ^ 2 * (w ^ 2 * (-1 / w ^ 2)) -
                    w ^ 2 * ((Real.exp (L₂ * w) - 1 + r) ^ 2 *
                      (L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w) /
                        (Real.exp (L₂ * w) - 1 + r) ^ 2))) := by ring
          _ = (Real.exp (L₂ * w) - 1 + r) ^ 2 * w -
                w ^ 2 * (Real.exp (L₂ * w) - 1 + r) * (L₂ * Real.exp (L₂ * w)) +
                (Real.exp w - 1) *
                  ((Real.exp (L₂ * w) - 1 + r) ^ 2 * (-1) -
                    w ^ 2 * (L₂ ^ 2 * (r - 1) * Real.exp (L₂ * w))) := by
              rw [h1, h2, h3, h4]
          _ = _ := by ring
      have hpos_sq : 0 < w ^ 2 * (Real.exp (L₂ * w) - 1 + r) ^ 2 := by positivity
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith)
  intro u₁ hu₁ u₂ hu₂ hu_lt
  have hrew : ∀ u > 1, scaledPowerAux L₂ r u = f (Real.log u) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    have hexp_neg : Real.exp (-Real.log u) = 1 / u := by
      rw [Real.exp_neg, Real.exp_log hu_pos, one_div]
    have hrpow : u ^ L₂ = Real.exp (L₂ * Real.log u) := by
      rw [Real.rpow_def_of_pos hu_pos, mul_comm]
    simp only [scaledPowerAux, f, g, hexp_neg, hrpow]; field_simp [hu_pos.ne']
  rw [hrew u₁ hu₁, hrew u₂ hu₂]
  exact hf_anti (Real.log_pos hu₁) (Real.log_pos hu₂)
    (Real.log_lt_log (lt_trans zero_lt_one hu₁) hu_lt)

private def logFactorDeriv (L₁ L₂ L₃ L₄ x : ℝ) : ℝ :=
  L₁ / ((1 + L₁ * x) * Real.log (1 + L₁ * x)) -
    L₃ * L₂ * L₁ * (1 + L₁ * x) ^ L₂ /
      ((L₃ * ((1 + L₁ * x) ^ L₂ - 1) + L₄) * (1 + L₁ * x))

private def logPowerDeriv (N : ℕ) (L₁ L₂ L₃ L₄ : Fin N → ℝ) (K₁ K₂ x : ℝ) : ℝ :=
  (∑ i, logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x) - K₂ / (K₁ - K₂ * x)

private lemma mul_logFactorDeriv_eq_scaledAux {L₁ L₂ L₃ L₄ x : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hL₃ : 0 < L₃) (hL₄ : 0 ≤ L₄) (hx : 0 < x) :
    x * logFactorDeriv L₁ L₂ L₃ L₄ x = scaledPowerAux L₂ (L₄ / L₃) (1 + L₁ * x) := by
  have hu : 1 < 1 + L₁ * x := by linarith [mul_pos hL₁ hx]
  have hu_ne : 1 + L₁ * x ≠ 0 := (lt_trans zero_lt_one hu).ne'
  have hlog_ne : Real.log (1 + L₁ * x) ≠ 0 := (Real.log_pos hu).ne'
  have hrpow_gt : 1 < (1 + L₁ * x) ^ L₂ := one_lt_rpow_of_pos hu hL₂
  have hden1_pos : 0 < L₃ * ((1 + L₁ * x) ^ L₂ - 1) + L₄ := by
    linarith [mul_pos hL₃ (show 0 < (1 + L₁ * x) ^ L₂ - 1 by linarith)]
  have hden2_pos : 0 < (1 + L₁ * x) ^ L₂ - 1 + L₄ / L₃ := by
    linarith [div_nonneg hL₄ hL₃.le]
  simp only [logFactorDeriv, scaledPowerAux]
  field_simp [hu_ne, hlog_ne, hL₃.ne', hden1_pos.ne', hden2_pos.ne']; ring

private lemma strictAntiOn_mul_logPowerDeriv {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i) (hK₂ : 0 < K₂) :
    StrictAntiOn (fun x ↦ x * logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂ x) (Set.Ioo 0 (K₁ / K₂)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁_pos : 0 < x₁ := hx₁.1
  have hx₂_pos : 0 < x₂ := hx₂.1
  simp only [logPowerDeriv, mul_sub, Finset.mul_sum]
  have hsum_le : ∑ i, x₂ * logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x₂ ≤
      ∑ i, x₁ * logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x₁ :=
    Finset.sum_le_sum fun i _ ↦ by
      obtain ⟨hL₁, hL₂, hL₃, hL₄⟩ := hL i
      rw [mul_logFactorDeriv_eq_scaledAux hL₁ hL₂ hL₃ hL₄ hx₂_pos,
        mul_logFactorDeriv_eq_scaledAux hL₁ hL₂ hL₃ hL₄ hx₁_pos]
      exact (strictAntiOn_scaledPowerAux hL₂ (div_nonneg hL₄ hL₃.le)
        (Set.mem_Ioi.mpr (by linarith [mul_pos hL₁ hx₁_pos]))
        (Set.mem_Ioi.mpr (by linarith [mul_pos hL₁ hx₂_pos]))
        (by linarith [mul_lt_mul_of_pos_left hlt hL₁])).le
  have hR₁ : 0 < K₁ - K₂ * x₁ := by linarith [(lt_div_iff₀' hK₂).mp hx₁.2]
  have hR₂ : 0 < K₁ - K₂ * x₂ := by linarith [(lt_div_iff₀' hK₂).mp hx₂.2]
  have hK₁_pos : 0 < K₁ := by linarith [mul_pos hK₂ hx₁_pos]
  have htail_lt : x₁ * (K₂ / (K₁ - K₂ * x₁)) < x₂ * (K₂ / (K₁ - K₂ * x₂)) := by
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hR₁ hR₂]
    nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hK₁_pos hK₂)]
  linarith

private lemma reducedPowerObj_pos {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ x : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hK₂ : 0 < K₂) (hx : x ∈ Set.Ioo 0 (K₁ / K₂)) :
    0 < reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x := by
  rw [reducedPowerObj_def]
  refine mul_pos (Finset.prod_pos fun i _ ↦ ?_) (by linarith [(lt_div_iff₀' hK₂).mp hx.2])
  obtain ⟨hL₁, hL₂, hL₃, hL₄⟩ := hL i
  have hu : 1 < 1 + L₁ i * x := by linarith [mul_pos hL₁ hx.1]
  have hrpow : 1 < (1 + L₁ i * x) ^ L₂ i := one_lt_rpow_of_pos hu hL₂
  exact div_pos (Real.log_pos hu)
    (by linarith [mul_pos hL₃ (show 0 < (1 + L₁ i * x) ^ L₂ i - 1 by linarith)])

private def logReducedPowerObj (N : ℕ) (L₁ L₂ L₃ L₄ : Fin N → ℝ) (K₁ K₂ x : ℝ) : ℝ :=
  (∑ i, (Real.log (Real.log (1 + L₁ i * x)) -
    Real.log (L₃ i * ((1 + L₁ i * x) ^ L₂ i - 1) + L₄ i))) + Real.log (K₁ - K₂ * x)

private lemma exp_logReducedPowerObj_eq {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ x : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hK₂ : 0 < K₂) (hx : x ∈ Set.Ioo 0 (K₁ / K₂)) :
    Real.exp (logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x) =
      reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x := by
  simp only [logReducedPowerObj, reducedPowerObj_def]
  rw [Real.exp_add, Real.exp_sum, Real.exp_log (by linarith [(lt_div_iff₀' hK₂).mp hx.2])]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨hL₁, hL₂, hL₃, hL₄⟩ := hL i
  have hu : 1 < 1 + L₁ i * x := by linarith [mul_pos hL₁ hx.1]
  have hrpow : 1 < (1 + L₁ i * x) ^ L₂ i := one_lt_rpow_of_pos hu hL₂
  rw [Real.exp_sub, Real.exp_log (Real.log_pos hu),
    Real.exp_log (by linarith [mul_pos hL₃ (show 0 < (1 + L₁ i * x) ^ L₂ i - 1 by linarith)])]

private lemma hasDerivAt_logReducedPowerObj {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ x : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hK₂ : 0 < K₂) (hx : x ∈ Set.Ioo 0 (K₁ / K₂)) :
    HasDerivAt (logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂)
      (logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂ x) x := by
  have hsum : HasDerivAt
      (fun y ↦ ∑ i, (Real.log (Real.log (1 + L₁ i * y)) -
        Real.log (L₃ i * ((1 + L₁ i * y) ^ L₂ i - 1) + L₄ i)))
      (∑ i, logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x) x := by
    have hterm : ∀ i ∈ Finset.univ, HasDerivAt
        (fun y ↦ Real.log (Real.log (1 + L₁ i * y)) -
          Real.log (L₃ i * ((1 + L₁ i * y) ^ L₂ i - 1) + L₄ i))
        (logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x) x := fun i _ ↦ by
      obtain ⟨hL₁, hL₂, hL₃, hL₄⟩ := hL i
      have hu : 1 < 1 + L₁ i * x := by linarith [mul_pos hL₁ hx.1]
      have hu_pos : 0 < 1 + L₁ i * x := lt_trans zero_lt_one hu
      have hlog_pos : 0 < Real.log (1 + L₁ i * x) := Real.log_pos hu
      have hrpow : 1 < (1 + L₁ i * x) ^ L₂ i := one_lt_rpow_of_pos hu hL₂
      have hden_pos : 0 < L₃ i * ((1 + L₁ i * x) ^ L₂ i - 1) + L₄ i := by
        linarith [mul_pos hL₃ (show 0 < (1 + L₁ i * x) ^ L₂ i - 1 by linarith)]
      have hlin : HasDerivAt (fun y ↦ 1 + L₁ i * y) (L₁ i) x := by
        simpa using ((hasDerivAt_id x).const_mul (L₁ i)).const_add 1
      have h1 := (hlin.log hu_pos.ne').log hlog_pos.ne'
      have hp := hlin.rpow_const (p := L₂ i) (Or.inl hu_pos.ne')
      have hden_d : HasDerivAt (fun y ↦ L₃ i * ((1 + L₁ i * y) ^ L₂ i - 1) + L₄ i)
          (L₃ i * (L₁ i * L₂ i * (1 + L₁ i * x) ^ (L₂ i - 1))) x := by
        simpa using ((hp.sub_const 1).const_mul (L₃ i)).add_const (L₄ i)
      refine ((h1.sub (hden_d.log hden_pos.ne')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv ?_
      simp only [logFactorDeriv]
      rw [Real.rpow_sub_one hu_pos.ne']
      field_simp [hu_pos.ne', hlog_pos.ne', hden_pos.ne']
    exact (HasDerivAt.sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [Finset.sum_apply])
  have hR_pos : 0 < K₁ - K₂ * x := by linarith [(lt_div_iff₀' hK₂).mp hx.2]
  have hR_lin : HasDerivAt (fun y ↦ K₁ - K₂ * y) (-K₂) x := by
    simpa using ((hasDerivAt_id x).const_mul K₂).const_sub K₁
  refine ((hsum.add (hR_lin.log hR_pos.ne')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv ?_
  simp only [logPowerDeriv]; ring

private lemma hasDerivAt_reducedPowerObj {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ x : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hK₂ : 0 < K₂) (hx : x ∈ Set.Ioo 0 (K₁ / K₂)) :
    HasDerivAt (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂)
      (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x * logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂ x) x := by
  have hlog := (hasDerivAt_logReducedPowerObj hL hK₂ hx).exp
  rw [exp_logReducedPowerObj_eq hL hK₂ hx] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (exp_logReducedPowerObj_eq hL hK₂ hy).symm

/-! ### Boundary Derivative Signs and Repaired Quasi-Concavity -/

private lemma logFactorDeriv_ge_neg {L₁ L₂ L₃ L₄ b x : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) (hL₄ : 0 ≤ L₄)
    (hx : 0 < x) (hxb : x ≤ b) :
    -L₁ * L₂ * (1 + L₁ * b) ^ L₂ ≤ logFactorDeriv L₁ L₂ L₃ L₄ x := by
  have hu : 1 < 1 + L₁ * x := by linarith [mul_pos hL₁ hx]
  have hu_pos : 0 < 1 + L₁ * x := lt_trans zero_lt_one hu
  have hub_pos : 0 < 1 + L₁ * b := by linarith [mul_le_mul_of_nonneg_left hxb hL₁.le]
  have hlog : 0 < Real.log (1 + L₁ * x) := Real.log_pos hu
  let t := L₂ * Real.log (1 + L₁ * x)
  have ht : 0 < t := mul_pos hL₂ hlog
  have hrpow_eq : (1 + L₁ * x) ^ L₂ = Real.exp t := by
    rw [Real.rpow_def_of_pos hu_pos, mul_comm]
  have het_ge : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have het_le : Real.exp t - 1 ≤ t * Real.exp t := by
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
  have hden_ge : L₃ * t ≤ L₃ * ((1 + L₁ * x) ^ L₂ - 1) + L₄ := by rw [hrpow_eq]; nlinarith
  have hden_pos : 0 < L₃ * ((1 + L₁ * x) ^ L₂ - 1) + L₄ := lt_of_lt_of_le (mul_pos hL₃ ht) hden_ge
  have hterm2_le : L₃ * L₂ * L₁ * (1 + L₁ * x) ^ L₂ /
      ((L₃ * ((1 + L₁ * x) ^ L₂ - 1) + L₄) * (1 + L₁ * x)) ≤
      L₁ * Real.exp t / ((1 + L₁ * x) * Real.log (1 + L₁ * x)) := by
    rw [div_le_div_iff₀ (mul_pos hden_pos hu_pos) (mul_pos hu_pos hlog), hrpow_eq]
    have hexp_pos : 0 < L₁ * Real.exp t * (1 + L₁ * x) := by positivity
    have hm := mul_le_mul_of_nonneg_left hden_ge hexp_pos.le
    rw [hrpow_eq] at hm
    have hcomm₁ : L₃ * L₂ * L₁ * Real.exp t * ((1 + L₁ * x) * Real.log (1 + L₁ * x)) =
        L₁ * Real.exp t * (1 + L₁ * x) * (L₃ * t) := by dsimp [t]; ring
    have hcomm₂ : L₁ * Real.exp t * ((L₃ * (Real.exp t - 1) + L₄) * (1 + L₁ * x)) =
        L₁ * Real.exp t * (1 + L₁ * x) * (L₃ * (Real.exp t - 1) + L₄) := by ring
    linarith
  have hdiff_ge : -L₁ * L₂ * (1 + L₁ * x) ^ L₂ / (1 + L₁ * x) ≤
      L₁ / ((1 + L₁ * x) * Real.log (1 + L₁ * x)) -
        L₁ * Real.exp t / ((1 + L₁ * x) * Real.log (1 + L₁ * x)) := by
    rw [← sub_div, div_le_div_iff₀ hu_pos (mul_pos hu_pos hlog), hrpow_eq]
    have hmul := mul_le_mul_of_nonneg_left het_le (mul_pos hL₁ hu_pos).le
    dsimp [t] at hmul; nlinarith
  have hrpow_le : (1 + L₁ * x) ^ L₂ ≤ (1 + L₁ * b) ^ L₂ := by
    rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hub_pos]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Real.log_le_log hu_pos (by linarith [mul_le_mul_of_nonneg_left hxb hL₁.le])) hL₂.le)
  have hdiv_ge : -L₁ * L₂ * (1 + L₁ * b) ^ L₂ ≤ -L₁ * L₂ * (1 + L₁ * x) ^ L₂ / (1 + L₁ * x) := by
    rw [le_div_iff₀ hu_pos]
    have hp : 0 < (1 + L₁ * b) ^ L₂ := Real.rpow_pos_of_pos hub_pos L₂
    have : (1 + L₁ * x) ^ L₂ ≤ (1 + L₁ * b) ^ L₂ * (1 + L₁ * x) := by nlinarith
    nlinarith [mul_pos hL₁ hL₂]
  simp only [logFactorDeriv]; linarith

/-- When at least one source has strictly positive energy-transfer expenditure $L_4^{i_0} > 0$,
the derivative of `reducedPowerObj` is strictly positive on an open right-neighborhood $(0, \delta)$
of zero. -/
theorem deriv_reducedPowerObj_near_zero_pos {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hL₄_pos : ∃ i₀, 0 < L₄ i₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ δ > 0, δ ≤ K₁ / K₂ ∧
      ∀ pr ∈ Set.Ioo 0 δ, 0 < deriv (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂) pr := by
  obtain ⟨i₀, hi₀⟩ := hL₄_pos
  obtain ⟨hL₁₀, hL₂₀, hL₃₀, _⟩ := hL i₀
  let b := K₁ / (2 * K₂)
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < K₁ / K₂ := by
    dsimp [b]; rw [div_lt_div_iff₀ (by positivity) hK₂]; nlinarith
  let C_other := ∑ i ∈ Finset.univ.erase i₀, L₁ i * L₂ i * (1 + L₁ i * b) ^ L₂ i
  have hC_nonneg : 0 ≤ C_other := Finset.sum_nonneg fun i _ ↦ by
    obtain ⟨h1, h2, _, _⟩ := hL i
    have := Real.rpow_pos_of_pos (show 0 < 1 + L₁ i * b by positivity) (L₂ i)
    positivity
  let B₀ := L₃ i₀ * L₂ i₀ * L₁ i₀ * (1 + L₁ i₀ * b) ^ L₂ i₀ / L₄ i₀
  have hB₀_pos : 0 < B₀ := by
    have := Real.rpow_pos_of_pos (show 0 < 1 + L₁ i₀ * b by positivity) (L₂ i₀)
    positivity
  let M := C_other + 2 * B₀ + 2 * K₂ / K₁ + 1
  have hM_pos : 0 < M := by positivity
  let δ := min b (1 / ((1 + L₁ i₀ * b) * M))
  refine ⟨δ, lt_min hb_pos (by positivity), le_trans (min_le_left _ _) hb_lt.le, fun x hx ↦ ?_⟩
  have hx_le_b : x ≤ b := le_trans hx.2.le (min_le_left _ _)
  have hx_mem : x ∈ Set.Ioo 0 (K₁ / K₂) := ⟨hx.1, lt_of_le_of_lt hx_le_b hb_lt⟩
  rw [(hasDerivAt_reducedPowerObj hL hK₂ hx_mem).deriv]
  apply mul_pos (reducedPowerObj_pos hL hK₂ hx_mem)
  have hother : -C_other ≤
      ∑ i ∈ Finset.univ.erase i₀, logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x := by
    dsimp [C_other]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hL i
    linarith [logFactorDeriv_ge_neg h1 h2 h3 h4 hx.1 hx_le_b]
  have hi₀_gt : B₀ + C_other + 2 * K₂ / K₁ <
      logFactorDeriv (L₁ i₀) (L₂ i₀) (L₃ i₀) (L₄ i₀) x := by
    have hx_lt_inv : x < 1 / ((1 + L₁ i₀ * b) * M) := lt_of_lt_of_le hx.2 (min_le_right _ _)
    have hub_pos : 0 < 1 + L₁ i₀ * b := by positivity
    have hu : 1 < 1 + L₁ i₀ * x := by linarith [mul_pos hL₁₀ hx.1]
    have hu_pos : 0 < 1 + L₁ i₀ * x := lt_trans zero_lt_one hu
    have hu_le : 1 + L₁ i₀ * x ≤ 1 + L₁ i₀ * b := by
      linarith [mul_le_mul_of_nonneg_left hx_le_b hL₁₀.le]
    have hlog_pos : 0 < Real.log (1 + L₁ i₀ * x) := Real.log_pos hu
    have hlog_le : Real.log (1 + L₁ i₀ * x) ≤ L₁ i₀ * x := by
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hterm1 : M < L₁ i₀ / ((1 + L₁ i₀ * x) * Real.log (1 + L₁ i₀ * x)) := by
      rw [lt_div_iff₀ (mul_pos hu_pos hlog_pos)]
      have h1 := mul_le_mul hu_le hlog_le hlog_pos.le hub_pos.le
      have h2 := (lt_div_iff₀ (mul_pos hub_pos hM_pos)).mp hx_lt_inv
      nlinarith
    have hrpow_gt : 1 < (1 + L₁ i₀ * x) ^ L₂ i₀ := one_lt_rpow_of_pos hu hL₂₀
    have hrpow_le : (1 + L₁ i₀ * x) ^ L₂ i₀ ≤ (1 + L₁ i₀ * b) ^ L₂ i₀ := by
      rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hub_pos]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Real.log_le_log hu_pos hu_le) hL₂₀.le)
    have hden_gt : L₄ i₀ < L₃ i₀ * ((1 + L₁ i₀ * x) ^ L₂ i₀ - 1) + L₄ i₀ := by
      linarith [mul_pos hL₃₀ (show 0 < (1 + L₁ i₀ * x) ^ L₂ i₀ - 1 by linarith)]
    have hterm2 : L₃ i₀ * L₂ i₀ * L₁ i₀ * (1 + L₁ i₀ * x) ^ L₂ i₀ /
        ((L₃ i₀ * ((1 + L₁ i₀ * x) ^ L₂ i₀ - 1) + L₄ i₀) * (1 + L₁ i₀ * x)) ≤ B₀ := by
      dsimp [B₀]
      rw [div_le_div_iff₀ (mul_pos (lt_trans hi₀ hden_gt) hu_pos) hi₀]
      have hnum_le : L₃ i₀ * L₂ i₀ * L₁ i₀ * (1 + L₁ i₀ * x) ^ L₂ i₀ ≤
          L₃ i₀ * L₂ i₀ * L₁ i₀ * (1 + L₁ i₀ * b) ^ L₂ i₀ :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      have hden_lb : L₄ i₀ ≤
          (L₃ i₀ * ((1 + L₁ i₀ * x) ^ L₂ i₀ - 1) + L₄ i₀) * (1 + L₁ i₀ * x) := by nlinarith
      have hnum_b_pos : 0 ≤ L₃ i₀ * L₂ i₀ * L₁ i₀ * (1 + L₁ i₀ * b) ^ L₂ i₀ := by
        have := Real.rpow_pos_of_pos hub_pos (L₂ i₀); positivity
      exact mul_le_mul hnum_le hden_lb hi₀.le hnum_b_pos
    have h1 : B₀ + C_other + 2 * K₂ / K₁ < M - B₀ := by dsimp [M]; ring_nf; norm_num
    simp only [logFactorDeriv]; linarith
  have htail_le : K₂ / (K₁ - K₂ * x) ≤ 2 * K₂ / K₁ := by
    have hKb : K₁ - K₂ * b = K₁ / 2 := by dsimp [b]; field_simp [hK₂.ne']; ring
    have hKx_ge : K₁ / 2 ≤ K₁ - K₂ * x := by linarith [mul_le_mul_of_nonneg_left hx_le_b hK₂.le]
    rw [div_le_div_iff₀ (by linarith) hK₁]; nlinarith
  simp only [logPowerDeriv]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; linarith

/-- The derivative of `reducedPowerObj` is strictly negative on an open left-neighborhood
$(K_1 / K_2 - \delta, K_1 / K_2)$ of the upper relay power threshold $K_1 / K_2$. -/
theorem deriv_reducedPowerObj_near_top_neg {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ δ > 0, δ < K₁ / K₂ ∧
      ∀ pr ∈ Set.Ioo (K₁ / K₂ - δ) (K₁ / K₂),
        deriv (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂) pr < 0 := by
  let b := K₁ / (2 * K₂)
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < K₁ / K₂ := by
    dsimp [b]; rw [div_lt_div_iff₀ (by positivity) hK₂]; nlinarith
  let U := ∑ i, L₁ i / ((1 + L₁ i * b) * Real.log (1 + L₁ i * b))
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg fun i _ ↦ by
    obtain ⟨h1, _, _, _⟩ := hL i
    have hu : 1 < 1 + L₁ i * b := by linarith [mul_pos h1 hb_pos]
    have := lt_trans zero_lt_one hu; have := Real.log_pos hu; positivity
  let δ := min b (1 / (U + 1))
  refine ⟨δ, lt_min hb_pos (by positivity), lt_of_le_of_lt (min_le_left _ _) hb_lt, fun x hx ↦ ?_⟩
  have hb_le_x : b ≤ x := by
    have : K₁ / K₂ - b = b := by dsimp [b]; field_simp [hK₂.ne']; ring
    linarith [min_le_left b (1 / (U + 1)), hx.1]
  have hx_mem : x ∈ Set.Ioo 0 (K₁ / K₂) := ⟨lt_of_lt_of_le hb_pos hb_le_x, hx.2⟩
  rw [(hasDerivAt_reducedPowerObj hL hK₂ hx_mem).deriv]
  apply mul_neg_of_pos_of_neg (reducedPowerObj_pos hL hK₂ hx_mem)
  have hsum_le : ∑ i, logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x ≤ U :=
    Finset.sum_le_sum fun i _ ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hL i
      have hub : 1 < 1 + L₁ i * b := by linarith [mul_pos h1 hb_pos]
      have hub_pos : 0 < 1 + L₁ i * b := lt_trans zero_lt_one hub
      have hux_ge : 1 + L₁ i * b ≤ 1 + L₁ i * x := by
        linarith [mul_le_mul_of_nonneg_left hb_le_x h1.le]
      have hux_pos : 0 < 1 + L₁ i * x := lt_of_lt_of_le hub_pos hux_ge
      have hlog_b : 0 < Real.log (1 + L₁ i * b) := Real.log_pos hub
      have hlog_ge : Real.log (1 + L₁ i * b) ≤ Real.log (1 + L₁ i * x) :=
        Real.log_le_log hub_pos hux_ge
      have hlog_x : 0 < Real.log (1 + L₁ i * x) := lt_of_lt_of_le hlog_b hlog_ge
      have hrpow : 1 < (1 + L₁ i * x) ^ L₂ i :=
        one_lt_rpow_of_pos (lt_of_lt_of_le hub hux_ge) h2
      have hden_pos : 0 < L₃ i * ((1 + L₁ i * x) ^ L₂ i - 1) + L₄ i := by
        linarith [mul_pos h3 (show 0 < (1 + L₁ i * x) ^ L₂ i - 1 by linarith)]
      have hsub_nonneg : 0 ≤ L₃ i * L₂ i * L₁ i * (1 + L₁ i * x) ^ L₂ i /
          ((L₃ i * ((1 + L₁ i * x) ^ L₂ i - 1) + L₄ i) * (1 + L₁ i * x)) := by
        have := Real.rpow_pos_of_pos hux_pos (L₂ i); positivity
      have h1_le : L₁ i / ((1 + L₁ i * x) * Real.log (1 + L₁ i * x)) ≤
          L₁ i / ((1 + L₁ i * b) * Real.log (1 + L₁ i * b)) := by
        rw [div_le_div_iff₀ (mul_pos hux_pos hlog_x) (mul_pos hub_pos hlog_b)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hux_ge hlog_ge hlog_b.le hux_pos.le) h1.le
      simp only [logFactorDeriv]; linarith
  have hR_pos : 0 < K₁ - K₂ * x := by linarith [(lt_div_iff₀' hK₂).mp hx.2]
  have hR_lt : K₁ - K₂ * x < K₂ * δ := by
    have hsub : K₁ / K₂ - x < δ := by linarith [hx.1]
    have hmul := mul_lt_mul_of_pos_left hsub hK₂
    have hk : K₂ * (K₁ / K₂ - x) = K₁ - K₂ * x := by field_simp [hK₂.ne']
    linarith
  have htail_gt : U + 1 < K₂ / (K₁ - K₂ * x) := by
    rw [lt_div_iff₀ hR_pos]
    have hmul : (U + 1) * δ ≤ 1 :=
      (le_div_iff₀' (show 0 < U + 1 by positivity)).mp (min_le_right _ _)
    nlinarith [mul_lt_mul_of_pos_left hR_lt (show 0 < U + 1 by positivity)]
  simp only [logPowerDeriv]; linarith

private lemma min_le_reducedPowerObj_of_lt {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ x y a b : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i) (hK₂ : 0 < K₂)
    (hx : x ∈ Set.Ioo 0 (K₁ / K₂)) (hy : y ∈ Set.Ioo 0 (K₁ / K₂)) (hxy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    min (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x) (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ y) ≤
      reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ (a * x + b * y) := by
  let z := a * x + b * y
  have hx1 : a * x + b * x = x := by linear_combination x * hab
  have hy1 : a * y + b * y = y := by linear_combination y * hab
  have hxz : x < z := by dsimp [z]; linarith [mul_lt_mul_of_pos_left hxy hb]
  have hzy : z < y := by dsimp [z]; linarith [mul_lt_mul_of_pos_left hxy ha]
  have hz : z ∈ Set.Ioo 0 (K₁ / K₂) := ⟨lt_trans hx.1 hxz, lt_trans hzy hy.2⟩
  rw [← exp_logReducedPowerObj_eq hL hK₂ hx, ← exp_logReducedPowerObj_eq hL hK₂ hy,
    ← exp_logReducedPowerObj_eq hL hK₂ hz]
  suffices hlog_min : min (logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x)
      (logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ y) ≤ logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ z by
    rcases le_total (logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x)
        (logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ y) with hle | hle
    · rw [min_eq_left hle] at hlog_min
      rw [min_eq_left (Real.exp_le_exp.mpr hle)]
      exact Real.exp_le_exp.mpr hlog_min
    · rw [min_eq_right hle] at hlog_min
      rw [min_eq_right (Real.exp_le_exp.mpr hle)]
      exact Real.exp_le_exp.mpr hlog_min
  by_contra hlt_min
  push Not at hlt_min
  have hzx : logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ z <
      logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x := lt_of_lt_of_le hlt_min (min_le_left _ _)
  have hzy_val : logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ z <
      logReducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ y := lt_of_lt_of_le hlt_min (min_le_right _ _)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope _ _ hxz
    (fun t ht ↦ (hasDerivAt_logReducedPowerObj hL hK₂
      ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hz.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_logReducedPowerObj hL hK₂ ⟨lt_trans hx.1 ht.1, lt_trans ht.2 hz.2⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope _ _ hzy
    (fun t ht ↦ (hasDerivAt_logReducedPowerObj hL hK₂
      ⟨lt_of_lt_of_le hz.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_logReducedPowerObj hL hK₂ ⟨lt_trans hz.1 ht.1, lt_trans ht.2 hy.2⟩)
  have hpsi₁_neg : logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂ c₁ < 0 := by
    rw [hslope₁]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hpsi₂_pos : 0 < logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂ c₂ := by
    rw [hslope₂]; exact div_pos (by linarith) (by linarith)
  have hc₁_mem : c₁ ∈ Set.Ioo 0 (K₁ / K₂) := ⟨lt_trans hx.1 hc₁.1, lt_trans hc₁.2 hz.2⟩
  have hc₂_mem : c₂ ∈ Set.Ioo 0 (K₁ / K₂) := ⟨lt_trans hz.1 hc₂.1, lt_trans hc₂.2 hy.2⟩
  have hanti := strictAntiOn_mul_logPowerDeriv hL hK₂ hc₁_mem hc₂_mem (lt_trans hc₁.2 hc₂.1)
  have hm1 := mul_neg_of_pos_of_neg hc₁_mem.1 hpsi₁_neg
  have hm2 := mul_pos hc₂_mem.1 hpsi₂_pos
  linarith

/-- The one-dimensional rate-matched relay power objective `reducedPowerObj` is quasi-concave on
the open feasible interval $(0, K_1 / K_2)$. -/
theorem quasiconcaveOn_reducedPowerObj {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i) (hK₂ : 0 < K₂) :
    QuasiconcaveOn ℝ (Set.Ioo 0 (K₁ / K₂)) (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂) := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_Ioo 0 (K₁ / K₂), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact min_le_right _ _
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_mul, add_zero] at hab ⊢; rw [hab, one_mul]; exact min_le_left _ _
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact min_le_reducedPowerObj_of_lt hL hK₂ hx hy hxy ha_pos hb_pos hab
  · have : a * x + b * x = x := by linear_combination x * hab
    rw [this, min_self]
  · rw [min_comm, add_comm (a * x)]
    exact min_le_reducedPowerObj_of_lt hL hK₂ hy hx hyx hb_pos ha_pos (by linarith)

/-- Along the hop-rate-matched parameterization `rateMatchedStrategy p x`, the Nash bargaining
objective is quasi-concave in the relay transmit power on $(0, K_1 / K_2)$. -/
theorem quasiconcaveOn_nashObjective_rateMatched {N : ℕ} [NeZero N]
    (p : NetworkParams N) (x : Strategy N)
    (hβ : ∀ i, 0 < x.β i) (hγ : ∀ i, 0 < x.γ i) (hL₄ : ∀ i, 0 ≤ x.α i * x.ps1 i) :
    QuasiconcaveOn ℝ (Set.Ioo 0 (powerCoeffK₁ p x / powerCoeffK₂ p x))
      (fun pr ↦ nashObjective p (rateMatchedStrategy p x pr)) := by
  have hL : ∀ i, 0 < powerCoeffL₁ p i ∧ 0 < powerCoeffL₂ x i ∧
      0 < powerCoeffL₃ p x i ∧ 0 ≤ powerCoeffL₄ p x i := fun i ↦ by
    refine ⟨div_pos (p.gSq_pos i) p.σSq_pos, div_pos (hγ i) (hβ i), ?_, ?_⟩
    · simp only [powerCoeffL₃_apply]
      have := hβ i; have := p.T_pos; have := p.σSq_pos; have := p.hSq_pos i; positivity
    · simp only [powerCoeffL₄_apply]
      have : x.α i * p.T * x.ps1 i = p.T * (x.α i * x.ps1 i) := by ring
      rw [this]; exact mul_nonneg p.T_pos.le (hL₄ i)
  have hK₂ : 0 < powerCoeffK₂ p x := by
    simp only [powerCoeffK₂_apply]
    exact mul_pos p.T_pos (Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty)
  have hqc := quasiconcaveOn_reducedPowerObj (K₁ := powerCoeffK₁ p x) hL hK₂
  have hc_pos : 0 ≤ ∏ i, x.γ i * p.T :=
    Finset.prod_nonneg fun i _ ↦ mul_nonneg (hγ i).le p.T_pos.le
  have heq_on : ∀ pr ∈ Set.Ioo 0 (powerCoeffK₁ p x / powerCoeffK₂ p x),
      nashObjective p (rateMatchedStrategy p x pr) =
        (∏ i, x.γ i * p.T) *
          reducedPowerObj N (powerCoeffL₁ p) (powerCoeffL₂ x) (powerCoeffL₃ p x)
            (powerCoeffL₄ p x) (powerCoeffK₁ p x) (powerCoeffK₂ p x) pr := fun pr hpr ↦ by
    have hps0_nonneg : ∀ i, 0 ≤ (rateMatchedStrategy p x pr).ps0 i := fun i ↦ by
      change 0 ≤ rateMatchedPs0 p x pr i
      rw [rateMatchedPs0_apply]
      have hu : 1 < 1 + (p.gSq i / p.σSq) * pr := by
        linarith [mul_pos (div_pos (p.gSq_pos i) p.σSq_pos) hpr.1]
      have hrpow := one_lt_rpow_of_pos hu (div_pos (hγ i) (hβ i))
      exact mul_nonneg (div_pos p.σSq_pos (p.hSq_pos i)).le (by linarith)
    exact nashObjective_eq_reducedPowerObj p (rateMatchedStrategy p x pr) hβ hps0_nonneg
      hpr.1.le (sourceRate_rateMatchedStrategy_eq_relayRate p x hpr.1.le hβ)
  rw [quasiconcaveOn_iff_min_le] at hqc ⊢
  refine ⟨hqc.1, fun pr₁ h₁ pr₂ h₂ a b ha hb hab ↦ ?_⟩
  have hm := hqc.1 h₁ h₂ ha hb hab
  rw [heq_on pr₁ h₁, heq_on pr₂ h₂, heq_on _ hm, ← mul_min_of_nonneg _ _ hc_pos]
  exact mul_le_mul_of_nonneg_left (hqc.2 h₁ h₂ ha hb hab) hc_pos

/-! ### Second-Derivative Analysis and Counterexamples -/

private def logFactorSecondDeriv (L₁ L₂ L₃ L₄ x : ℝ) : ℝ :=
  -L₁ ^ 2 * (Real.log (1 + L₁ * x) + 1) / ((1 + L₁ * x) * Real.log (1 + L₁ * x)) ^ 2 -
    (L₃ * L₂ * L₁ * (1 + L₁ * x) ^ L₂ /
      ((L₃ * ((1 + L₁ * x) ^ L₂ - 1) + L₄) * (1 + L₁ * x))) *
      ((L₂ - 1) * L₁ / (1 + L₁ * x) -
        L₃ * L₂ * L₁ * (1 + L₁ * x) ^ L₂ /
          ((L₃ * ((1 + L₁ * x) ^ L₂ - 1) + L₄) * (1 + L₁ * x)))

private def logPowerSecondDeriv (N : ℕ) (L₁ L₂ L₃ L₄ : Fin N → ℝ) (K₁ K₂ x : ℝ) : ℝ :=
  (∑ i, logFactorSecondDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x) - K₂ ^ 2 / (K₁ - K₂ * x) ^ 2

private lemma second_deriv_reducedPowerObj_eq {N : ℕ} {L₁ L₂ L₃ L₄ : Fin N → ℝ} {K₁ K₂ x : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hK₂ : 0 < K₂) (hx : x ∈ Set.Ioo 0 (K₁ / K₂)) :
    deriv (deriv (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂)) x =
      reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ x *
        (logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂ x ^ 2 +
          logPowerSecondDeriv N L₁ L₂ L₃ L₄ K₁ K₂ x) := by
  have hd_psi : HasDerivAt (logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂)
      (logPowerSecondDeriv N L₁ L₂ L₃ L₄ K₁ K₂ x) x := by
    have hsum : HasDerivAt
        (fun y ↦ ∑ i, logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) y)
        (∑ i, logFactorSecondDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x) x := by
      have hterm : ∀ i ∈ Finset.univ, HasDerivAt
          (logFactorDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i))
          (logFactorSecondDeriv (L₁ i) (L₂ i) (L₃ i) (L₄ i) x) x := fun i _ ↦ by
        obtain ⟨hL₁, hL₂, hL₃, hL₄⟩ := hL i
        have hu : 1 < 1 + L₁ i * x := by linarith [mul_pos hL₁ hx.1]
        have hu_pos : 0 < 1 + L₁ i * x := lt_trans zero_lt_one hu
        have hlog_pos : 0 < Real.log (1 + L₁ i * x) := Real.log_pos hu
        have hrpow : 1 < (1 + L₁ i * x) ^ L₂ i := one_lt_rpow_of_pos hu hL₂
        have hden_pos : 0 < L₃ i * ((1 + L₁ i * x) ^ L₂ i - 1) + L₄ i := by
          linarith [mul_pos hL₃ (show 0 < (1 + L₁ i * x) ^ L₂ i - 1 by linarith)]
        have hlin : HasDerivAt (fun y ↦ 1 + L₁ i * y) (L₁ i) x := by
          simpa using ((hasDerivAt_id x).const_mul (L₁ i)).const_add 1
        have hprod_d : HasDerivAt (fun y ↦ (1 + L₁ i * y) * Real.log (1 + L₁ i * y))
            (L₁ i * (Real.log (1 + L₁ i * x) + 1)) x :=
          ((hlin.mul (hlin.log hu_pos.ne')).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv
            (by field_simp [hu_pos.ne'])
        have ha : HasDerivAt (fun y ↦ L₁ i / ((1 + L₁ i * y) * Real.log (1 + L₁ i * y)))
            (-L₁ i ^ 2 * (Real.log (1 + L₁ i * x) + 1) /
              ((1 + L₁ i * x) * Real.log (1 + L₁ i * x)) ^ 2) x :=
          (((hasDerivAt_const x (L₁ i)).div hprod_d (mul_pos hu_pos hlog_pos).ne'
            |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv
            (by ring))
        let bfn : ℝ → ℝ := fun y ↦ L₃ i * L₂ i * L₁ i * (1 + L₁ i * y) ^ L₂ i /
          ((L₃ i * ((1 + L₁ i * y) ^ L₂ i - 1) + L₄ i) * (1 + L₁ i * y))
        let lb : ℝ → ℝ := fun y ↦ Real.log (L₃ i * L₂ i * L₁ i) +
          (L₂ i - 1) * Real.log (1 + L₁ i * y) -
          Real.log (L₃ i * ((1 + L₁ i * y) ^ L₂ i - 1) + L₄ i)
        have hlb_eq : ∀ y > 0, Real.exp (lb y) = bfn y := fun y hy ↦ by
          have huy : 1 < 1 + L₁ i * y := by linarith [mul_pos hL₁ hy]
          have huy_pos : 0 < 1 + L₁ i * y := lt_trans zero_lt_one huy
          have hrpow_y : 1 < (1 + L₁ i * y) ^ L₂ i := one_lt_rpow_of_pos huy hL₂
          have hdy_pos : 0 < L₃ i * ((1 + L₁ i * y) ^ L₂ i - 1) + L₄ i := by
            linarith [mul_pos hL₃ (show 0 < (1 + L₁ i * y) ^ L₂ i - 1 by linarith)]
          simp only [lb, bfn]
          rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hdy_pos,
            mul_comm (L₂ i - 1), ← Real.rpow_def_of_pos huy_pos, Real.rpow_sub_one huy_pos.ne']
          field_simp [huy_pos.ne', hdy_pos.ne']
        have hp := hlin.rpow_const (p := L₂ i) (Or.inl hu_pos.ne')
        have hden_d : HasDerivAt (fun y ↦ L₃ i * ((1 + L₁ i * y) ^ L₂ i - 1) + L₄ i)
            (L₃ i * (L₁ i * L₂ i * (1 + L₁ i * x) ^ (L₂ i - 1))) x := by
          simpa using ((hp.sub_const 1).const_mul (L₃ i)).add_const (L₄ i)
        have hm1 := ((hlin.log hu_pos.ne').const_mul (L₂ i - 1)).const_add
          (Real.log (L₃ i * L₂ i * L₁ i))
        have hlb_d : HasDerivAt lb ((L₂ i - 1) * L₁ i / (1 + L₁ i * x) - bfn x) x :=
          ((hm1.sub (hden_d.log hden_pos.ne')).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv
            (by simp only [bfn, Real.rpow_sub_one hu_pos.ne']
                field_simp [hu_pos.ne', hden_pos.ne'])
        have hb : HasDerivAt bfn (bfn x * ((L₂ i - 1) * L₁ i / (1 + L₁ i * x) - bfn x)) x := by
          have hexp_d := hlb_d.exp
          rw [hlb_eq x hx.1] at hexp_d
          refine hexp_d.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioi.mem_nhds hx.1] with y hy
          exact (hlb_eq y hy).symm
        exact ((ha.sub hb).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv rfl
      exact (HasDerivAt.sum hterm).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [Finset.sum_apply])
    have hR_pos : 0 < K₁ - K₂ * x := by linarith [(lt_div_iff₀' hK₂).mp hx.2]
    have hR_lin : HasDerivAt (fun y ↦ K₁ - K₂ * y) (-K₂) x := by
      simpa using ((hasDerivAt_id x).const_mul K₂).const_sub K₁
    have hc : HasDerivAt (fun y ↦ K₂ / (K₁ - K₂ * y)) (K₂ ^ 2 / (K₁ - K₂ * x) ^ 2) x :=
      (((hasDerivAt_const x K₂).div hR_lin hR_pos.ne').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv (by ring)
    exact ((hsum.sub hc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv rfl
  have hprod := (hasDerivAt_reducedPowerObj hL hK₂ hx).mul hd_psi
  have heq_nhds : deriv (reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂) =ᶠ[nhds x]
      fun y ↦ reducedPowerObj N L₁ L₂ L₃ L₄ K₁ K₂ y * logPowerDeriv N L₁ L₂ L₃ L₄ K₁ K₂ y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_reducedPowerObj hL hK₂ hy).deriv
  rw [(hprod.congr_of_eventuallyEq heq_nhds).deriv]; ring

/-- For a single factor ($N = 1$), nonnegativity of the second derivative of `reducedPowerObj` at
any `pr ∈ (0, K₁ / K₂)` implies strict negativity of the first derivative. -/
theorem lemma_quasipowerproof2_single {L₁ L₂ L₃ L₄ : Fin 1 → ℝ} {K₁ K₂ pr : ℝ}
    (hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i)
    (hK₂ : 0 < K₂) (hpr : pr ∈ Set.Ioo 0 (K₁ / K₂))
    (hd2 : 0 ≤ deriv (deriv (reducedPowerObj 1 L₁ L₂ L₃ L₄ K₁ K₂)) pr) :
    deriv (reducedPowerObj 1 L₁ L₂ L₃ L₄ K₁ K₂) pr < 0 := by
  rw [(hasDerivAt_reducedPowerObj hL hK₂ hpr).deriv]
  have hphi_pos := reducedPowerObj_pos hL hK₂ hpr
  apply mul_neg_of_pos_of_neg hphi_pos
  rw [second_deriv_reducedPowerObj_eq hL hK₂ hpr] at hd2
  have hs2_nonneg := nonneg_of_mul_nonneg_right hd2 hphi_pos
  obtain ⟨hL₁, hL₂, hL₃, hL₄⟩ := hL 0
  have hu : 1 < 1 + L₁ 0 * pr := by linarith [mul_pos hL₁ hpr.1]
  have hu_pos : 0 < 1 + L₁ 0 * pr := lt_trans zero_lt_one hu
  have hlog_pos : 0 < Real.log (1 + L₁ 0 * pr) := Real.log_pos hu
  have hrpow : 1 < (1 + L₁ 0 * pr) ^ L₂ 0 := one_lt_rpow_of_pos hu hL₂
  have hden_pos : 0 < L₃ 0 * ((1 + L₁ 0 * pr) ^ L₂ 0 - 1) + L₄ 0 := by
    linarith [mul_pos hL₃ (show 0 < (1 + L₁ 0 * pr) ^ L₂ 0 - 1 by linarith)]
  have hR_pos : 0 < K₁ - K₂ * pr := by linarith [(lt_div_iff₀' hK₂).mp hpr.2]
  let a := L₁ 0 / ((1 + L₁ 0 * pr) * Real.log (1 + L₁ 0 * pr))
  let b := L₃ 0 * L₂ 0 * L₁ 0 * (1 + L₁ 0 * pr) ^ L₂ 0 /
    ((L₃ 0 * ((1 + L₁ 0 * pr) ^ L₂ 0 - 1) + L₄ 0) * (1 + L₁ 0 * pr))
  let c := K₂ / (K₁ - K₂ * pr)
  have hb_pos : 0 < b := by have := Real.rpow_pos_of_pos hu_pos (L₂ 0); positivity
  have hc_pos : 0 < c := div_pos hK₂ hR_pos
  have hid : logPowerDeriv 1 L₁ L₂ L₃ L₄ K₁ K₂ pr ^ 2 +
      logPowerSecondDeriv 1 L₁ L₂ L₃ L₄ K₁ K₂ pr =
      -(L₁ 0 / (1 + L₁ 0 * pr) + 2 * b + 2 * c) * (a - b) -
        L₂ 0 * L₁ 0 / (1 + L₁ 0 * pr) * b := by
    simp only [logPowerDeriv, logPowerSecondDeriv, Fin.sum_univ_one, logFactorDeriv,
      logFactorSecondDeriv]
    have ha_sq : -L₁ 0 ^ 2 * (Real.log (1 + L₁ 0 * pr) + 1) /
        ((1 + L₁ 0 * pr) * Real.log (1 + L₁ 0 * pr)) ^ 2 =
        -a ^ 2 - L₁ 0 / (1 + L₁ 0 * pr) * a := by
      dsimp [a]; field_simp [hu_pos.ne', hlog_pos.ne']; ring
    have hc_sq : K₂ ^ 2 / (K₁ - K₂ * pr) ^ 2 = c ^ 2 := by dsimp [c]; rw [div_pow]
    rw [ha_sq, hc_sq]; dsimp [a, b, c]; ring
  rw [hid] at hs2_nonneg
  have hxi_pos : 0 < L₁ 0 / (1 + L₁ 0 * pr) + 2 * b + 2 * c := by positivity
  have hrem_pos : 0 < L₂ 0 * L₁ 0 / (1 + L₁ 0 * pr) * b := by positivity
  have hzeta_neg : a - b < 0 := by nlinarith
  simp only [logPowerDeriv, Fin.sum_univ_one, logFactorDeriv]
  change a - b - c < 0; linarith

/-- Counterexample on the coupled two-pair objective ($N = 2$): there exist strictly positive
parameters `(L₁, L₂, L₃, L₄, K₁, K₂)` and `pr ∈ (0, K₁ / K₂)` at which both the first and second
derivatives of `reducedPowerObj 2` are strictly positive. -/
theorem counterexample_lem_quasipowerproof2 :
    ∃ (L₁ L₂ L₃ L₄ : Fin 2 → ℝ) (K₁ K₂ pr : ℝ),
      (∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 < L₄ i) ∧
      0 < K₁ ∧ 0 < K₂ ∧ pr ∈ Set.Ioo 0 (K₁ / K₂) ∧
      0 < deriv (reducedPowerObj 2 L₁ L₂ L₃ L₄ K₁ K₂) pr ∧
      0 < deriv (deriv (reducedPowerObj 2 L₁ L₂ L₃ L₄ K₁ K₂)) pr := by
  let L₁ : Fin 2 → ℝ := fun _ ↦ 1
  let L₂ : Fin 2 → ℝ := fun _ ↦ 1
  let L₃ : Fin 2 → ℝ := fun _ ↦ 1
  let L₄ : Fin 2 → ℝ := fun _ ↦ 10
  let K₁ : ℝ := 10
  let K₂ : ℝ := 1
  let pr : ℝ := 1 / 10
  have hL : ∀ i, 0 < L₁ i ∧ 0 < L₂ i ∧ 0 < L₃ i ∧ 0 ≤ L₄ i :=
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hK₂ : 0 < K₂ := by norm_num
  have hpr : pr ∈ Set.Ioo 0 (K₁ / K₂) := ⟨by norm_num, by norm_num⟩
  have hlog_pos : 0 < Real.log (11 / 10 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)]
  refine ⟨L₁, L₂, L₃, L₄, K₁, K₂, pr,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, hK₂, hpr, ?_, ?_⟩
  · rw [(hasDerivAt_reducedPowerObj hL hK₂ hpr).deriv]
    apply mul_pos (reducedPowerObj_pos hL hK₂ hpr)
    have hA : 100 / 11 ≤ 1 / ((11 / 10 : ℝ) * Real.log (11 / 10)) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hlog_pos)]; linarith
    simp only [logPowerDeriv, Fin.sum_univ_two, logFactorDeriv, L₁, L₂, L₃, L₄, K₁, K₂, pr,
      Real.rpow_one]
    norm_num at hA ⊢; linarith
  · rw [second_deriv_reducedPowerObj_eq hL hK₂ hpr]
    apply mul_pos (reducedPowerObj_pos hL hK₂ hpr)
    let L := (Real.log (11 / 10 : ℝ))⁻¹
    have hL_ge : 10 ≤ L := by
      dsimp [L]; rw [le_inv_comm₀ (by norm_num) hlog_pos, ← one_div]; exact hlog_le
    have hexpr : logPowerDeriv 2 L₁ L₂ L₃ L₄ K₁ K₂ pr ^ 2 +
        logPowerSecondDeriv 2 L₁ L₂ L₃ L₄ K₁ K₂ pr =
        (200 / 121) * L ^ 2 - (27400 / 9999) * L + 99800 / 1009899 := by
      simp only [logPowerDeriv, logPowerSecondDeriv, Fin.sum_univ_two, logFactorDeriv,
        logFactorSecondDeriv, L₁, L₂, L₃, L₄, K₁, K₂, pr, Real.rpow_one, L]
      have h11 : (1 + 1 * (1 / 10 : ℝ)) = 11 / 10 := by norm_num
      rw [h11]; field_simp [hlog_pos.ne']; ring
    rw [hexpr]; nlinarith

/-- Counterexample to joint quasi-concavity of the unreduced data transmission power subproblem:
there exist two-pair network parameters `p` and two feasible strategies `x₁, x₂` sharing the exact
same `(ps1, α, β, γ)` with `x₁.ps0 ≠ x₂.ps0` and `x₁.pr ≠ x₂.pr` whose midpoint strategy `xm`
is feasible yet satisfies `nashObjective p xm < min (nashObjective p x₁) (nashObjective p x₂)`. -/
theorem counterexample_the_quasipower_joint :
    ∃ (p : NetworkParams 2) (x₁ x₂ xm : Strategy 2),
      IsFeasible p x₁ ∧ IsFeasible p x₂ ∧ IsFeasible p xm ∧
      x₁.ps1 = x₂.ps1 ∧ x₁.α = x₂.α ∧ x₁.β = x₂.β ∧ x₁.γ = x₂.γ ∧
      xm.ps1 = x₁.ps1 ∧ xm.α = x₁.α ∧ xm.β = x₁.β ∧ xm.γ = x₁.γ ∧
      x₁.ps0 ≠ x₂.ps0 ∧ x₁.pr ≠ x₂.pr ∧
      xm.ps0 = (fun i ↦ (1 / 2 : ℝ) * x₁.ps0 i + (1 / 2 : ℝ) * x₂.ps0 i) ∧
      xm.pr = (1 / 2 : ℝ) * x₁.pr + (1 / 2 : ℝ) * x₂.pr ∧
      nashObjective p xm < min (nashObjective p x₁) (nashObjective p x₂) := by
  let p : NetworkParams 2 :=
    { T := 1, T_pos := by norm_num, θ₀ := 1 / 10, θ₀_pos := by norm_num,
      θ₀_total_lt := by norm_num, P₀s := 1, P₀s_pos := by norm_num,
      P₀r := 1, P₀r_pos := by norm_num, σSq := 1, σSq_pos := by norm_num,
      hSq := fun _ ↦ 100, hSq_pos := fun _ ↦ by norm_num,
      gSq := fun _ ↦ 10, gSq_pos := fun _ ↦ by norm_num,
      η := 1 / 2, η_pos := by norm_num, η_lt_one := by norm_num,
      E₀ := 1 / 100, E₀_nonneg := by norm_num }
  let x₁ : Strategy 2 :=
    { ps1 := fun _ ↦ 1, ps0 := ![1 / 50, 1], pr := 1 / 10,
      α := fun _ ↦ 1 / 50, β := fun _ ↦ 49 / 200, γ := fun _ ↦ 49 / 200 }
  let x₂ : Strategy 2 :=
    { ps1 := fun _ ↦ 1, ps0 := ![1, 1 / 50], pr := 3 / 25,
      α := fun _ ↦ 1 / 50, β := fun _ ↦ 49 / 200, γ := fun _ ↦ 49 / 200 }
  let xm : Strategy 2 :=
    { ps1 := fun _ ↦ 1, ps0 := fun _ ↦ 51 / 100, pr := 11 / 100,
      α := fun _ ↦ 1 / 50, β := fun _ ↦ 49 / 200, γ := fun _ ↦ 49 / 200 }
  have hts : ∀ y : Strategy 2, y.α = (fun _ ↦ (1 / 50 : ℝ)) →
      y.β = (fun _ ↦ (49 / 200 : ℝ)) → y.γ = (fun _ ↦ (49 / 200 : ℝ)) → IsTimeSplitting y := by
    intro y hα hβ hγ
    rw [isTimeSplitting_iff]
    refine ⟨fun i ↦ by rw [hα]; norm_num, fun i ↦ by rw [hβ]; norm_num,
      fun i ↦ by rw [hγ]; norm_num, ?_⟩
    have hmax : maxAlpha y = 1 / 50 := le_antisymm
      (maxAlpha_le_iff.mpr fun i ↦ by rw [hα])
      (by have h0 := le_maxAlpha y 0; rw [hα] at h0; exact h0)
    rw [hmax, Fin.sum_univ_two, hβ, hγ]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_11_5 : Real.log 2 < Real.log (11 / 5) := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog_21_10 : Real.log (21 / 10) < (4 / 3 : ℝ) * Real.log 2 := by
    have hpow : Real.log ((21 / 10 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow; norm_num at hpow; linarith
  have hcap₁ : ∀ i, pairCapacity p x₁ i = (49 / 200 : ℝ) * Real.log 2 := fun i ↦ by
    rw [pairCapacity_def, sourceRate_def, relayRate_def]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have h1 : 1 + x₁.ps0 0 * p.hSq 0 / p.σSq = 3 := by norm_num [p, x₁]
      have h2 : 1 + x₁.pr * p.gSq 0 / p.σSq = 2 := by norm_num [p, x₁]
      rw [h1, h2]
      exact min_eq_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num [x₁]))
    · have h1 : 1 + x₁.ps0 1 * p.hSq 1 / p.σSq = 101 := by norm_num [p, x₁]
      have h2 : 1 + x₁.pr * p.gSq 1 / p.σSq = 2 := by norm_num [p, x₁]
      rw [h1, h2]
      exact min_eq_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num [x₁]))
  have hcap₂ : ∀ i, pairCapacity p x₂ i = (49 / 200 : ℝ) * Real.log (11 / 5) := fun i ↦ by
    rw [pairCapacity_def, sourceRate_def, relayRate_def]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have h1 : 1 + x₂.ps0 0 * p.hSq 0 / p.σSq = 101 := by norm_num [p, x₂]
      have h2 : 1 + x₂.pr * p.gSq 0 / p.σSq = 11 / 5 := by norm_num [p, x₂]
      rw [h1, h2]
      exact min_eq_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num [x₂]))
    · have h1 : 1 + x₂.ps0 1 * p.hSq 1 / p.σSq = 3 := by norm_num [p, x₂]
      have h2 : 1 + x₂.pr * p.gSq 1 / p.σSq = 11 / 5 := by norm_num [p, x₂]
      rw [h1, h2]
      exact min_eq_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num [x₂]))
  have hcap_m : ∀ i, pairCapacity p xm i = (49 / 200 : ℝ) * Real.log (21 / 10) := fun i ↦ by
    rw [pairCapacity_def, sourceRate_def, relayRate_def]
    have h1 : 1 + xm.ps0 i * p.hSq i / p.σSq = 52 := by norm_num [p, xm]
    have h2 : 1 + xm.pr * p.gSq i / p.σSq = 21 / 10 := by norm_num [p, xm]
    rw [h1, h2]
    exact min_eq_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num [xm]))
  have hf₁ : IsFeasible p x₁ := by
    rw [isFeasible_iff, isQoSTime_iff, isPowerValid_iff]
    refine ⟨hts x₁ rfl rfl rfl, fun _ ↦ by norm_num [p, x₁], ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ ⟨by norm_num [x₁], by norm_num [p, x₁]⟩, fun i ↦ ?_,
        ⟨by norm_num [x₁], by norm_num [p, x₁]⟩⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        exact ⟨by norm_num [x₁], by norm_num [p, x₁]⟩
    · intro i; rw [sourceUtility_def, hcap₁ i, sourceEnergy_def]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        exact div_pos (mul_pos (by norm_num) hlog2) (by norm_num [x₁])
    · rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def, Fin.sum_univ_two,
        Fin.sum_univ_two]
      norm_num [p, x₁]
  have hf₂ : IsFeasible p x₂ := by
    rw [isFeasible_iff, isQoSTime_iff, isPowerValid_iff]
    refine ⟨hts x₂ rfl rfl rfl, fun _ ↦ by norm_num [p, x₂], ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ ⟨by norm_num [x₂], by norm_num [p, x₂]⟩, fun i ↦ ?_,
        ⟨by norm_num [x₂], by norm_num [p, x₂]⟩⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        exact ⟨by norm_num [x₂], by norm_num [p, x₂]⟩
    · intro i; rw [sourceUtility_def, hcap₂ i, sourceEnergy_def]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        exact div_pos (mul_pos (by norm_num) (lt_trans hlog2 hlog_11_5)) (by norm_num [x₂])
    · rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def, Fin.sum_univ_two,
        Fin.sum_univ_two]
      norm_num [p, x₂]
  have hfm : IsFeasible p xm := by
    rw [isFeasible_iff, isQoSTime_iff, isPowerValid_iff]
    refine ⟨hts xm rfl rfl rfl, fun _ ↦ by norm_num [p, xm],
      ⟨fun _ ↦ ⟨by norm_num [xm], by norm_num [p, xm]⟩,
        fun _ ↦ ⟨by norm_num [xm], by norm_num [p, xm]⟩,
        ⟨by norm_num [xm], by norm_num [p, xm]⟩⟩,
      fun i ↦ ?_, ?_⟩
    · rw [sourceUtility_def, hcap_m i, sourceEnergy_def]
      exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by norm_num [xm])
    · rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def, Fin.sum_univ_two,
        Fin.sum_univ_two]
      norm_num [p, xm]
  refine ⟨p, x₁, x₂, xm, hf₁, hf₂, hfm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 0; norm_num [x₁, x₂] at this
  · norm_num [x₁, x₂]
  · ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num [x₁, x₂, xm]
  · norm_num [x₁, x₂, xm]
  · have hobj₁ : nashObjective p x₁ =
        ((49 / 200 : ℝ) ^ 2 * (1294000 / 4399)) * Real.log 2 ^ 2 := by
      rw [nashObjective_def, Fin.prod_univ_two, sourceUtility_def, sourceUtility_def,
        hcap₁ 0, hcap₁ 1, sourceEnergy_def, sourceEnergy_def, relayUtility_def,
        harvestedEnergy_def, relayEnergyCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [p, x₁]; ring
    have hobj₂_gt : ((49 / 200 : ℝ) ^ 2 * (3862400 / 13197)) * Real.log 2 ^ 2 <
        nashObjective p x₂ := by
      have hobj₂ : nashObjective p x₂ =
          ((49 / 200 : ℝ) ^ 2 * (3862400 / 13197)) * Real.log (11 / 5) ^ 2 := by
        rw [nashObjective_def, Fin.prod_univ_two, sourceUtility_def, sourceUtility_def,
          hcap₂ 0, hcap₂ 1, sourceEnergy_def, sourceEnergy_def, relayUtility_def,
          harvestedEnergy_def, relayEnergyCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [p, x₂]; ring
      rw [hobj₂]
      exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hlog_11_5) (by norm_num)
    have hobj_m_lt : nashObjective p xm <
        ((49 / 200 : ℝ) ^ 2 * (12391040000 / 75637809)) * Real.log 2 ^ 2 := by
      have hobj_m : nashObjective p xm =
          ((49 / 200 : ℝ) ^ 2 * (774440000 / 8404201)) * Real.log (21 / 10) ^ 2 := by
        rw [nashObjective_def, Fin.prod_univ_two, sourceUtility_def, sourceUtility_def,
          hcap_m 0, hcap_m 1, sourceEnergy_def, sourceEnergy_def, relayUtility_def,
          harvestedEnergy_def, relayEnergyCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [p, xm]; ring
      rw [hobj_m]
      have hlog_21_pos : 0 < Real.log (21 / 10) := Real.log_pos (by norm_num)
      have hmul := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hlog_21_10)
        (show (0 : ℝ) < (49 / 200) ^ 2 * (774440000 / 8404201) by norm_num)
      calc ((49 / 200 : ℝ) ^ 2 * (774440000 / 8404201)) * Real.log (21 / 10) ^ 2
          < ((49 / 200 : ℝ) ^ 2 * (774440000 / 8404201)) * ((4 / 3 : ℝ) * Real.log 2) ^ 2 := hmul
        _ = ((49 / 200 : ℝ) ^ 2 * (12391040000 / 75637809)) * Real.log 2 ^ 2 := by ring
    have hlog2_sq : 0 < Real.log 2 ^ 2 := sq_pos_of_pos hlog2
    exact lt_min
      (hobj₁ ▸ lt_trans hobj_m_lt (mul_lt_mul_of_pos_right (by norm_num) hlog2_sq))
      (lt_trans hobj_m_lt (lt_trans (mul_lt_mul_of_pos_right (by norm_num) hlog2_sq) hobj₂_gt))

end

end

end Papers.arxiv_1611_04145
