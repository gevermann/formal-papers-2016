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
public import Papers.arxiv_1611_04145.RateMatchingAndConcavity
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Quasi-Concavity and Coordinate Concavity of the Time-Division Subproblem

Formalizes the reduced time-division objective, its partial quasi-concavity in the energy
harvesting duration $\alpha$, its coordinatewise strict concavity in each dedicator forwarding
duration $\gamma_i$, and the concrete 3-pair physical counterexample refuting joint quasi-concavity
of problem `(9)` on the time-division subproblem for Zijie Zheng, Lingyang Song, Dusit Niyato, and
Zhu Han, *Resource Allocation in Wireless Powered Relay Networks: A Bargaining Game Approach*
(`arXiv:1611.04145v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1611_04145.reducedTimeObj`, `Papers.arxiv_1611_04145.isDedicatorBool`,
  `Papers.arxiv_1611_04145.timeCoeffD₁`–`Papers.arxiv_1611_04145.timeCoeffD₅`,
  `Papers.arxiv_1611_04145.timeCoeffF₁`, `Papers.arxiv_1611_04145.timeCoeffF₂`: reduced
  rate-matched time-division objective and network-induced algebraic coefficients.
- `Papers.arxiv_1611_04145.nashObjective_eq_reducedTimeObj`: exact reduction of `nashObjective`
  to `reducedTimeObj` under rate matching, binary energy powers, and equal dedicator $\alpha_i$.
- `Papers.arxiv_1611_04145.lemma_quasialpha_second_deriv`,
  `Papers.arxiv_1611_04145.lemma_quasialpha_deriv_nonpos`: second-derivative sign implication
  $\Phi''(\alpha) \ge 0 \implies \Phi'(\alpha) < 0$ (and $\le 0$) on the positive-utility ray.
- `Papers.arxiv_1611_04145.quasiconcaveOn_reducedTimeObj_alpha`: quasi-concavity in $\alpha$.
- `Papers.arxiv_1611_04145.strictConcaveOn_reducedTimeObj_gamma_coord`: coordinatewise strict
  concavity in $\gamma_i > 0$ for each dedicator $i$.
- `Papers.arxiv_1611_04145.counterexample_the_concavetime_joint`: concrete 3-pair `NetworkParams 3`
  with feasible, rate-matched strategies refuting joint quasi-concavity of `nashObjective` in
  $(\{\alpha_i\}, \{\beta_i\}, \{\gamma_i\})$.

## Source correspondence

- `arXiv:1611.04145v1`, Section III.D (Theorem 3) and Appendix D (equations `(31)`–`(35)`, Lemma 4).

## Formalization notes

Appendix D proves partial quasi-concavity in $\alpha$ (Lemma 4) and coordinate concavity in each
$\gamma_i$, then concludes joint quasi-concavity in $(\{\alpha_i\}, \{\beta_i\}, \{\gamma_i\})$;
`counterexample_the_concavetime_joint` exhibits a 3-pair physical network (`NetworkParams 3`,
`IsFeasible`, `IsRateMatched`) refuting joint quasi-concavity of `nashObjective` directly on
problem `(9)`. The positivity hypothesis on $D_2^i$ is required only on dedicators
(`isDed i = true`), so `timeCoeffD₂ p x` plugs in directly when enjoyers are present. See
`README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1611_04145

open scoped BigOperators Topology

noncomputable section

public section

/-- Reduced time-division objective in $(\alpha, \gamma)$ for a fixed dedicator indicator `isDed`
and algebraic coefficients $(D_1, D_2, D_3, D_4, F_1, F_2)$, retaining the enjoyer constant
factors $D_1^i / D_3^i$. -/
def reducedTimeObj (N : ℕ) (isDed : Fin N → Bool) (D₁ D₂ D₃ D₄ : Fin N → ℝ)
    (F₁ F₂ α : ℝ) (γ : Fin N → ℝ) : ℝ :=
  (∏ i, if isDed i then D₁ i * γ i / (D₂ i * α + D₃ i * γ i) else D₁ i / D₃ i) *
    (F₁ * α - F₂ - ∑ i, D₄ i * γ i)

theorem reducedTimeObj_def (N : ℕ) (isDed : Fin N → Bool) (D₁ D₂ D₃ D₄ : Fin N → ℝ)
    (F₁ F₂ α : ℝ) (γ : Fin N → ℝ) :
    reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α γ =
      (∏ i, if isDed i then D₁ i * γ i / (D₂ i * α + D₃ i * γ i) else D₁ i / D₃ i) *
        (F₁ * α - F₂ - ∑ i, D₄ i * γ i) := by unfold reducedTimeObj; rfl

/-- Boolean indicator equal to `true` iff source $i$ transmits energy at power $P_0^s$. -/
def isDedicatorBool {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : Bool := by
  classical exact decide (x.ps1 i = p.P₀s)

@[simp]
theorem isDedicatorBool_eq_true_iff {N : ℕ} {p : NetworkParams N} {x : Strategy N} {i : Fin N} :
    isDedicatorBool p x i = true ↔ x.ps1 i = p.P₀s := by
  unfold isDedicatorBool; classical exact decide_eq_true_iff

@[simp]
theorem isDedicatorBool_eq_false_iff {N : ℕ} {p : NetworkParams N} {x : Strategy N} {i : Fin N} :
    isDedicatorBool p x i = false ↔ x.ps1 i ≠ p.P₀s := by
  unfold isDedicatorBool; classical exact decide_eq_false_iff_not

/-- Second-hop scaled link-rate coefficient $D_1^i = T \log(1 + P^r |g_i|^2 / \sigma^2)$. -/
def timeCoeffD₁ {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  p.T * Real.log (1 + x.pr * p.gSq i / p.σSq)
theorem timeCoeffD₁_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    timeCoeffD₁ p x i = p.T * Real.log (1 + x.pr * p.gSq i / p.σSq) := by unfold timeCoeffD₁; rfl

/-- Source energy-harvesting power coefficient $D_2^i = P_i^{s1} T$. -/
def timeCoeffD₂ {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ := x.ps1 i * p.T
theorem timeCoeffD₂_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    timeCoeffD₂ p x i = x.ps1 i * p.T := by unfold timeCoeffD₂; rfl

/-- Rate-matched source data-transmission energy coefficient $D_3^i$. -/
def timeCoeffD₃ {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  x.ps0 i * p.T *
    (Real.log (1 + x.pr * p.gSq i / p.σSq) / Real.log (1 + x.ps0 i * p.hSq i / p.σSq))
theorem timeCoeffD₃_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    timeCoeffD₃ p x i = x.ps0 i * p.T *
      (Real.log (1 + x.pr * p.gSq i / p.σSq) / Real.log (1 + x.ps0 i * p.hSq i / p.σSq)) := by
  unfold timeCoeffD₃; rfl

/-- Relay forwarding energy coefficient $D_4^i = P^r T$. -/
def timeCoeffD₄ {N : ℕ} (p : NetworkParams N) (x : Strategy N) : Fin N → ℝ := fun _ ↦ x.pr * p.T
theorem timeCoeffD₄_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    timeCoeffD₄ p x i = x.pr * p.T := by unfold timeCoeffD₄; rfl

/-- First-to-second-hop duration ratio $D_5^i$ under rate matching $\beta_i = D_5^i \gamma_i$. -/
def timeCoeffD₅ {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  Real.log (1 + x.pr * p.gSq i / p.σSq) / Real.log (1 + x.ps0 i * p.hSq i / p.σSq)
theorem timeCoeffD₅_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    timeCoeffD₅ p x i =
      Real.log (1 + x.pr * p.gSq i / p.σSq) / Real.log (1 + x.ps0 i * p.hSq i / p.σSq) := by
  unfold timeCoeffD₅; rfl

/-- Aggregate dedicator RF energy-harvesting slope $F_1$. -/
def timeCoeffF₁ {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℝ :=
  p.η * ∑ i, if isDedicatorBool p x i then p.P₀s * p.T * p.hSq i else 0
theorem timeCoeffF₁_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    timeCoeffF₁ p x = p.η * ∑ i, if isDedicatorBool p x i then p.P₀s * p.T * p.hSq i else 0 := by
  unfold timeCoeffF₁; rfl

/-- Fixed relay circuit energy constant $F_2 = E_0$. -/
def timeCoeffF₂ {N : ℕ} (p : NetworkParams N) : ℝ := p.E₀
theorem timeCoeffF₂_def {N : ℕ} (p : NetworkParams N) : timeCoeffF₂ p = p.E₀ := by
  unfold timeCoeffF₂; rfl

/-- Under rate matching on a feasible strategy, $\beta_i = D_5^i \gamma_i$. -/
theorem beta_eq_timeCoeffD₅_mul_gamma {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (hrate : ∀ i, sourceRate p x i = relayRate p x i) (i : Fin N) :
    x.β i = timeCoeffD₅ p x i * x.γ i := by
  have hi := hrate i; rw [sourceRate_def, relayRate_def] at hi
  have hs := hx.sourceRate_pos i; rw [sourceRate_def] at hs
  have hlog_ne : Real.log (1 + x.ps0 i * p.hSq i / p.σSq) ≠ 0 :=
    fun h0 ↦ lt_irrefl (0 : ℝ) (by rw [h0, mul_zero] at hs; exact hs)
  rw [timeCoeffD₅_def]; field_simp [hlog_ne]; linarith

/-- Exact reduction of `nashObjective` to `reducedTimeObj` when hop rates match, source energy
powers are binary ($P_i^{s1} \in \{P_0^s, 0\}$), dedicators transmit energy for the full harvesting
duration $\alpha$, and forwarding durations $\gamma_i$ are strictly positive. -/
theorem nashObjective_eq_reducedTimeObj {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hrate : ∀ i, sourceRate p x i = relayRate p x i)
    (hps1 : ∀ i, x.ps1 i = p.P₀s ∨ x.ps1 i = 0)
    (hα : ∀ i, x.ps1 i = p.P₀s → x.α i = maxAlpha x)
    (hγ : ∀ i, 0 < x.γ i) :
    nashObjective p x =
      reducedTimeObj N (isDedicatorBool p x)
        (timeCoeffD₁ p x) (timeCoeffD₂ p x) (timeCoeffD₃ p x) (timeCoeffD₄ p x)
        (timeCoeffF₁ p x) (timeCoeffF₂ p) (maxAlpha x) x.γ := by
  rw [nashObjective_def, reducedTimeObj_def]
  congr 1
  · apply Finset.prod_congr rfl; intro i _
    have hi := hrate i
    have hcap : pairCapacity p x i = relayRate p x i := by rw [pairCapacity_def, hi, min_self]
    rw [sourceUtility_def, hcap, relayRate_def, sourceEnergy_def, timeCoeffD₁_def, timeCoeffD₂_def,
      timeCoeffD₃_def]
    rw [sourceRate_def, relayRate_def] at hi
    have hT : p.T ≠ 0 := p.T_pos.ne'
    have hγi : x.γ i ≠ 0 := (hγ i).ne'
    rcases eq_or_ne (Real.log (1 + x.ps0 i * p.hSq i / p.σSq)) 0 with hlog0 | hlog_ne
    · rw [hlog0, mul_zero] at hi
      have hlogr : Real.log (1 + x.pr * p.gSq i / p.σSq) = 0 :=
        (mul_eq_zero.mp hi.symm).resolve_left hγi
      cases isDedicatorBool p x i <;> simp [hlogr]
    · have hβ : x.β i = x.γ i *
          (Real.log (1 + x.pr * p.gSq i / p.σSq) / Real.log (1 + x.ps0 i * p.hSq i / p.σSq)) := by
        field_simp [hlog_ne]; linarith
      rcases hps1 i with hded | henj
      · rw [isDedicatorBool_eq_true_iff.mpr hded]
        simp only [↓reduceIte, hded, hα i hded, hβ]; field_simp [hT]
      · rw [isDedicatorBool_eq_false_iff.mpr (henj ▸ p.P₀s_pos.ne)]
        simp only [Bool.false_eq_true, ↓reduceIte, henj, zero_mul, zero_add, hβ]
        field_simp [hT, hγi]
  · rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def, timeCoeffF₁_def,
      timeCoeffF₂_def]
    have hsum : (∑ i, x.α i * x.ps1 i * p.hSq i) =
        ∑ i, (if isDedicatorBool p x i then p.P₀s * p.hSq i else 0) * maxAlpha x := by
      apply Finset.sum_congr rfl; intro i _
      rcases hps1 i with hded | henj
      · rw [isDedicatorBool_eq_true_iff.mpr hded]; simp only [↓reduceIte, hded, hα i hded]; ring
      · rw [isDedicatorBool_eq_false_iff.mpr (henj ▸ p.P₀s_pos.ne), henj]; simp
    have hsumT : (∑ i, if isDedicatorBool p x i then p.P₀s * p.T * p.hSq i else 0) =
        p.T * ∑ i, if isDedicatorBool p x i then p.P₀s * p.hSq i else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      cases isDedicatorBool p x i <;> simp; ring
    have hcost : p.T * x.pr * ∑ i, x.γ i = ∑ i, timeCoeffD₄ p x i * x.γ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [timeCoeffD₄_def]; ring
    rw [hsum, ← Finset.sum_mul, hsumT, hcost]; ring

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ t, g t = f t) (hd : g' = f') : HasDerivAt g g' x :=
  hd ▸ hf.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t ↦ a * t + b) a x :=
  hasDerivAt_congr (((hasDerivAt_id x).const_mul a).add (hasDerivAt_const x b))
    (fun _ ↦ rfl) (by ring)

private def alphaFactor (isDed : Bool) (d₁ d₂ d₃ g α : ℝ) : ℝ :=
  if isDed then d₁ * g / (d₂ * α + d₃ * g) else d₁ / d₃

private def alphaMu (isDed : Bool) (d₂ d₃ g α : ℝ) : ℝ :=
  if isDed then d₂ / (d₂ * α + d₃ * g) else 0

private lemma hasDerivAt_alphaFactor (isDed : Bool) {d₁ d₂ d₃ g α : ℝ}
    (hden : isDed = true → d₂ * α + d₃ * g ≠ 0) :
    HasDerivAt (alphaFactor isDed d₁ d₂ d₃ g)
      (-alphaMu isDed d₂ d₃ g α * alphaFactor isDed d₁ d₂ d₃ g α) α := by
  cases isDed
  · exact hasDerivAt_congr (hasDerivAt_const α (d₁ / d₃)) (fun _ ↦ rfl) (by simp [alphaMu])
  · exact hasDerivAt_congr
      ((hasDerivAt_const α (d₁ * g)).fun_div (hasDerivAt_affine d₂ (d₃ * g) α) (hden rfl))
      (fun _ ↦ rfl) (by simp only [alphaFactor, alphaMu, ↓reduceIte]; field_simp [hden rfl]; ring)

private lemma hasDerivAt_alphaMu (isDed : Bool) {d₂ d₃ g α : ℝ}
    (hden : isDed = true → d₂ * α + d₃ * g ≠ 0) :
    HasDerivAt (alphaMu isDed d₂ d₃ g) (-(alphaMu isDed d₂ d₃ g α) ^ 2) α := by
  cases isDed
  · exact hasDerivAt_congr (hasDerivAt_const α (0 : ℝ)) (fun _ ↦ rfl) (by simp [alphaMu])
  · exact hasDerivAt_congr
      ((hasDerivAt_const α d₂).fun_div (hasDerivAt_affine d₂ (d₃ * g) α) (hden rfl))
      (fun _ ↦ rfl) (by simp only [alphaMu, ↓reduceIte]; field_simp [hden rfl]; ring)

private lemma hasDerivAt_finset_prod_log {ι : Type*} (s : Finset ι)
    (u : ι → ℝ → ℝ) (μ : ι → ℝ) {α : ℝ}
    (hu : ∀ i ∈ s, HasDerivAt (u i) (-μ i * u i α) α) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, u i x) ((-∑ i ∈ s, μ i) * ∏ i ∈ s, u i α) α := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasDerivAt_congr (hasDerivAt_const α (1 : ℝ)) (fun _ ↦ by simp) (by simp)
  | insert a t ha ih =>
    exact hasDerivAt_congr ((hu a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))) (fun _ ↦ Finset.prod_insert ha)
      (by rw [Finset.sum_insert ha, Finset.prod_insert ha]; ring)

private lemma alpha_pos_of_mem_domain {N : ℕ} {D₄ γ : Fin N → ℝ} {F₁ F₂ α : ℝ}
    (hγ : ∀ i, 0 < γ i) (hD₄ : ∀ i, 0 < D₄ i) (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂)
    (hα : F₂ + ∑ i, D₄ i * γ i < F₁ * α) : 0 < α := by
  have hsum : 0 ≤ ∑ i, D₄ i * γ i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD₄ i).le (hγ i).le
  exact (mul_pos_iff_of_pos_left hF₁).mp (by linarith)

private lemma reducedTimeObj_pos_of_mem_domain {N : ℕ} (isDed : Fin N → Bool)
    {D₁ D₂ D₃ D₄ γ : Fin N → ℝ} {F₁ F₂ α : ℝ}
    (hγ : ∀ i, 0 < γ i)
    (hD : ∀ i, 0 < D₁ i ∧ (isDed i = true → 0 < D₂ i) ∧ 0 < D₃ i ∧ 0 < D₄ i)
    (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂) (hα : F₂ + ∑ i, D₄ i * γ i < F₁ * α) :
    0 < reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α γ := by
  have hα_pos := alpha_pos_of_mem_domain hγ (fun i ↦ (hD i).2.2.2) hF₁ hF₂ hα
  rw [reducedTimeObj_def]
  refine mul_pos (Finset.prod_pos fun i _ ↦ ?_) (by linarith)
  obtain ⟨hd₁, hd₂, hd₃, _⟩ := hD i
  cases h : isDed i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact div_pos hd₁ hd₃
  · simp only [↓reduceIte]
    exact div_pos (mul_pos hd₁ (hγ i)) (add_pos (mul_pos (hd₂ h) hα_pos) (mul_pos hd₃ (hγ i)))

private def reducedTimeLogDeriv (N : ℕ) (isDed : Fin N → Bool) (D₂ D₃ D₄ : Fin N → ℝ)
    (F₁ F₂ α : ℝ) (γ : Fin N → ℝ) : ℝ :=
  -(∑ i, alphaMu (isDed i) (D₂ i) (D₃ i) (γ i) α) + F₁ / (F₁ * α - F₂ - ∑ i, D₄ i * γ i)

private lemma hasDerivAt_reducedTimeObj_alpha {N : ℕ} (isDed : Fin N → Bool)
    {D₁ D₂ D₃ D₄ γ : Fin N → ℝ} {F₁ F₂ α : ℝ}
    (hγ : ∀ i, 0 < γ i)
    (hD : ∀ i, 0 < D₁ i ∧ (isDed i = true → 0 < D₂ i) ∧ 0 < D₃ i ∧ 0 < D₄ i)
    (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂) (hα : F₂ + ∑ i, D₄ i * γ i < F₁ * α) :
    HasDerivAt (fun x ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ)
      (reducedTimeLogDeriv N isDed D₂ D₃ D₄ F₁ F₂ α γ *
        reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α γ) α := by
  have hα_pos := alpha_pos_of_mem_domain hγ (fun i ↦ (hD i).2.2.2) hF₁ hF₂ hα
  have hprod := hasDerivAt_finset_prod_log Finset.univ
    (fun i ↦ alphaFactor (isDed i) (D₁ i) (D₂ i) (D₃ i) (γ i))
    (fun i ↦ alphaMu (isDed i) (D₂ i) (D₃ i) (γ i) α) fun i _ ↦ by
      obtain ⟨_, hd₂, hd₃, _⟩ := hD i
      exact hasDerivAt_alphaFactor (isDed i) fun hi ↦
        (add_pos (mul_pos (hd₂ hi) hα_pos) (mul_pos hd₃ (hγ i))).ne'
  have hrel : HasDerivAt (fun x ↦ F₁ * x - F₂ - ∑ i, D₄ i * γ i) F₁ α :=
    hasDerivAt_congr (hasDerivAt_affine F₁ (-F₂ - ∑ i, D₄ i * γ i) α) (fun _ ↦ by ring) rfl
  have hR_ne : F₁ * α - F₂ - ∑ i, D₄ i * γ i ≠ 0 := by linarith
  exact hasDerivAt_congr (hprod.mul hrel) (fun _ ↦ by simp [reducedTimeObj_def, alphaFactor])
    (by simp only [reducedTimeLogDeriv, reducedTimeObj_def, alphaFactor]; field_simp [hR_ne])

private lemma hasDerivAt_reducedTimeLogDeriv_alpha {N : ℕ} (isDed : Fin N → Bool)
    {D₂ D₃ D₄ γ : Fin N → ℝ} {F₁ F₂ α : ℝ}
    (hγ : ∀ i, 0 < γ i) (hD₂ : ∀ i, isDed i = true → 0 < D₂ i)
    (hD₃ : ∀ i, 0 < D₃ i) (hD₄ : ∀ i, 0 < D₄ i)
    (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂) (hα : F₂ + ∑ i, D₄ i * γ i < F₁ * α) :
    HasDerivAt (fun x ↦ reducedTimeLogDeriv N isDed D₂ D₃ D₄ F₁ F₂ x γ)
      ((∑ i, (alphaMu (isDed i) (D₂ i) (D₃ i) (γ i) α) ^ 2) -
        (F₁ / (F₁ * α - F₂ - ∑ i, D₄ i * γ i)) ^ 2) α := by
  have hα_pos := alpha_pos_of_mem_domain hγ hD₄ hF₁ hF₂ hα
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
    hasDerivAt_alphaMu (isDed i) fun hi ↦
      (add_pos (mul_pos (hD₂ i hi) hα_pos) (mul_pos (hD₃ i) (hγ i))).ne'
  have hrel : HasDerivAt (fun x ↦ F₁ * x - F₂ - ∑ i, D₄ i * γ i) F₁ α :=
    hasDerivAt_congr (hasDerivAt_affine F₁ (-F₂ - ∑ i, D₄ i * γ i) α) (fun _ ↦ by ring) rfl
  have hR_ne : F₁ * α - F₂ - ∑ i, D₄ i * γ i ≠ 0 := by linarith
  exact hasDerivAt_congr (hsum.neg.add ((hasDerivAt_const α F₁).fun_div hrel hR_ne))
    (fun _ ↦ by simp [reducedTimeLogDeriv])
    (by rw [Finset.sum_neg_distrib]; field_simp [hR_ne]; ring)

private lemma hasDerivAt_deriv_reducedTimeObj_alpha {N : ℕ} (isDed : Fin N → Bool)
    {D₁ D₂ D₃ D₄ γ : Fin N → ℝ} {F₁ F₂ α : ℝ}
    (hγ : ∀ i, 0 < γ i)
    (hD : ∀ i, 0 < D₁ i ∧ (isDed i = true → 0 < D₂ i) ∧ 0 < D₃ i ∧ 0 < D₄ i)
    (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂) (hα : F₂ + ∑ i, D₄ i * γ i < F₁ * α) :
    HasDerivAt (deriv (fun x ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ))
      (((reducedTimeLogDeriv N isDed D₂ D₃ D₄ F₁ F₂ α γ) ^ 2 +
        (∑ i, (alphaMu (isDed i) (D₂ i) (D₃ i) (γ i) α) ^ 2) -
        (F₁ / (F₁ * α - F₂ - ∑ i, D₄ i * γ i)) ^ 2) *
          reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α γ) α := by
  have hopen : IsOpen {x : ℝ | F₂ + ∑ i, D₄ i * γ i < F₁ * x} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have heq : deriv (fun x ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ) =ᶠ[𝓝 α]
      fun x ↦ reducedTimeLogDeriv N isDed D₂ D₃ D₄ F₁ F₂ x γ *
        reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ := by
    filter_upwards [hopen.mem_nhds hα] with x hx
    exact (hasDerivAt_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂ hx).deriv
  have hd1 := hasDerivAt_reducedTimeLogDeriv_alpha isDed hγ
    (fun i ↦ (hD i).2.1) (fun i ↦ (hD i).2.2.1) (fun i ↦ (hD i).2.2.2) hF₁ hF₂ hα
  have hd2 := hasDerivAt_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂ hα
  exact (hasDerivAt_congr (hd1.mul hd2) (fun _ ↦ rfl) (by ring)).congr_of_eventuallyEq heq

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Second-derivative inflection test in $\alpha$ (`arXiv:1611.04145v1`, Appendix D, Lemma 4):
when at least one source is a dedicator, $D_1^i, D_3^i, D_4^i > 0$ for all $i$, and $D_2^i > 0$
for all dedicators on $\{\alpha \mid F_2 + \sum_i D_4^i \gamma_i < F_1 \alpha\}$,
$\Phi''(\alpha) \ge 0$ forces $\Phi'(\alpha) < 0$, ruling out local minima in $\alpha$. -/
theorem lemma_quasialpha_second_deriv {N : ℕ} {isDed : Fin N → Bool}
    {D₁ D₂ D₃ D₄ γ : Fin N → ℝ} {F₁ F₂ α : ℝ}
    (hDed : ∃ i, isDed i = true) (hγ : ∀ i, 0 < γ i)
    (hD : ∀ i, 0 < D₁ i ∧ (isDed i = true → 0 < D₂ i) ∧ 0 < D₃ i ∧ 0 < D₄ i)
    (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂) (hα : F₂ + ∑ i, D₄ i * γ i < F₁ * α)
    (hd2 : 0 ≤ deriv (deriv (fun x ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ)) α) :
    deriv (fun x ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ) α < 0 := by
  have hα_pos := alpha_pos_of_mem_domain hγ (fun i ↦ (hD i).2.2.2) hF₁ hF₂ hα
  have hobj_pos := reducedTimeObj_pos_of_mem_domain isDed hγ hD hF₁ hF₂ hα
  rw [(hasDerivAt_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂ hα).deriv]
  rw [(hasDerivAt_deriv_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂ hα).deriv] at hd2
  let μ : Fin N → ℝ := fun i ↦ alphaMu (isDed i) (D₂ i) (D₃ i) (γ i) α
  let Sμ : ℝ := ∑ i, μ i
  let ν : ℝ := F₁ / (F₁ * α - F₂ - ∑ i, D₄ i * γ i)
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    obtain ⟨_, hd₂, hd₃, _⟩ := hD i; dsimp [μ, alphaMu]
    cases h : isDed i
    · simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
    · simp only [↓reduceIte]
      exact div_nonneg (hd₂ h).le (add_pos (mul_pos (hd₂ h) hα_pos) (mul_pos hd₃ (hγ i))).le
  obtain ⟨i₀, hi₀⟩ := hDed
  obtain ⟨_, hd₂₀_fn, hd₃₀, _⟩ := hD i₀
  have hd₂₀ : 0 < D₂ i₀ := hd₂₀_fn hi₀
  have hgi₀ := hγ i₀
  have hden₀ : 0 < D₂ i₀ * α + D₃ i₀ * γ i₀ := by positivity
  have hμ_val : μ i₀ = D₂ i₀ / (D₂ i₀ * α + D₃ i₀ * γ i₀) := by simp [μ, alphaMu, hi₀]
  have hμ₀_pos : 0 < μ i₀ := hμ_val ▸ div_pos hd₂₀ hden₀
  let Rμ : ℝ := ∑ j ∈ Finset.univ.erase i₀, μ j
  have hRμ_nonneg : 0 ≤ Rμ := Finset.sum_nonneg fun j _ ↦ hμ_nonneg j
  have hSμ_split : Sμ = μ i₀ + Rμ := (Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i₀)).symm
  have hsq_le : (∑ i, (μ i) ^ 2) ≤ (μ i₀) ^ 2 + Rμ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (μ i) ^ 2) (Finset.mem_univ i₀)]
    exact add_le_add_right (sum_sq_le_sq_sum_nonneg _ fun j _ ↦ hμ_nonneg j) _
  have hH₂_nonneg : 0 ≤ F₂ + ∑ i, D₄ i * γ i :=
    add_nonneg hF₂ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD i).2.2.2.le (hγ i).le)
  have hR_pos : 0 < F₁ * α - F₂ - ∑ i, D₄ i * γ i := by linarith
  have hν_gt_μ₀ : μ i₀ < ν := by
    suffices 0 < ν - μ i₀ by linarith
    dsimp [ν]; rw [hμ_val, div_sub_div _ _ hR_pos.ne' hden₀.ne']
    exact div_pos (by nlinarith [mul_pos hF₁ (mul_pos hd₃₀ hgi₀), mul_nonneg hH₂_nonneg hd₂₀.le])
      (mul_pos hR_pos hden₀)
  have halg : (reducedTimeLogDeriv N isDed D₂ D₃ D₄ F₁ F₂ α γ) ^ 2 +
      (∑ i, (alphaMu (isDed i) (D₂ i) (D₃ i) (γ i) α) ^ 2) -
      (F₁ / (F₁ * α - F₂ - ∑ i, D₄ i * γ i)) ^ 2 = Sμ ^ 2 - 2 * Sμ * ν + ∑ i, (μ i) ^ 2 := by
    dsimp [reducedTimeLogDeriv, Sμ, μ, ν]; ring
  rw [halg] at hd2
  have hcoef_nonneg : 0 ≤ Sμ ^ 2 - 2 * Sμ * ν + ∑ i, (μ i) ^ 2 :=
    nonneg_of_mul_nonneg_left hd2 hobj_pos
  have hlt : -Sμ + ν < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos hlt hobj_pos

/-- Non-strict corollary of `lemma_quasialpha_second_deriv`: $\Phi''(\alpha) \ge 0$ implies
$\Phi'(\alpha) \le 0$ on the positive-utility ray whenever at least one source is a dedicator. -/
theorem lemma_quasialpha_deriv_nonpos {N : ℕ} {isDed : Fin N → Bool}
    {D₁ D₂ D₃ D₄ γ : Fin N → ℝ} {F₁ F₂ α : ℝ}
    (hDed : ∃ i, isDed i = true) (hγ : ∀ i, 0 < γ i)
    (hD : ∀ i, 0 < D₁ i ∧ (isDed i = true → 0 < D₂ i) ∧ 0 < D₃ i ∧ 0 < D₄ i)
    (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂) (hα : F₂ + ∑ i, D₄ i * γ i < F₁ * α)
    (hd2 : 0 ≤ deriv (deriv (fun x ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ)) α) :
    deriv (fun x ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ x γ) α ≤ 0 :=
  (lemma_quasialpha_second_deriv hDed hγ hD hF₁ hF₂ hα hd2).le

private lemma mem_Ioo_of_convex_comb {x y a b : ℝ} (hxy : x < y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : a * x + b * y ∈ Set.Ioo x y := by
  have hbx : b * x < b * y := mul_lt_mul_of_pos_left hxy hb
  have hay : a * x < a * y := mul_lt_mul_of_pos_left hxy ha
  have hx1 : a * x + b * x = x := by linear_combination x * hab
  have hy1 : a * y + b * y = y := by linear_combination y * hab
  exact ⟨by linarith, by linarith⟩

private lemma min_le_of_no_interior_min {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f s)
    (hno_min : ∀ ⦃x y m : ℝ⦄, x ∈ s → y ∈ s → m ∈ Set.Ioo x y →
      ¬ (IsMinOn f (Set.Icc x y) m ∧ f m < f x ∧ f m < f y))
    {u v z : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) (hz : z ∈ Set.Ioo u v) :
    min (f u) (f v) ≤ f z := by
  by_contra hlt; push Not at hlt
  have hsub : Set.Icc u v ⊆ s := hs.ordConnected.out hu hv
  obtain ⟨m, hm_cc, hm_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr huv.le)
    (hf_cont.mono hsub)
  have hmz : f m ≤ f z := hm_min (Set.Ioo_subset_Icc_self hz)
  have hmu : f m < f u := lt_of_le_of_lt hmz (lt_of_lt_of_le hlt (min_le_left _ _))
  have hmv : f m < f v := lt_of_le_of_lt hmz (lt_of_lt_of_le hlt (min_le_right _ _))
  have hm_oo : m ∈ Set.Ioo u v :=
    ⟨lt_of_le_of_ne hm_cc.1 (Ne.symm fun h ↦ (h ▸ hmu).false),
      lt_of_le_of_ne hm_cc.2 fun h ↦ (h ▸ hmv).false⟩
  exact hno_min hu hv hm_oo ⟨hm_min, hmu, hmv⟩

private lemma quasiconcaveOn_of_no_interior_strict_min {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f s)
    (hno_min : ∀ ⦃x y m : ℝ⦄, x ∈ s → y ∈ s → m ∈ Set.Ioo x y →
      ¬ (IsMinOn f (Set.Icc x y) m ∧ f m < f x ∧ f m < f y)) :
    QuasiconcaveOn ℝ s f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact min_le_of_no_interior_min hs hf_cont hno_min hx hy hxy
      (mem_Ioo_of_convex_comb hxy ha_pos hb_pos hab)
  · have hz : a • x + b • x = x := by simp only [smul_eq_mul]; linear_combination x * hab
    rw [hz, min_self]
  · rw [min_comm]
    have hcomm : a • x + b • y = b * y + a * x := by simp [smul_eq_mul, add_comm]
    rw [hcomm]
    exact min_le_of_no_interior_min hs hf_cont hno_min hy hx hyx
      (mem_Ioo_of_convex_comb hyx hb_pos ha_pos (add_comm a b ▸ hab))

/-- Partial quasi-concavity of the reduced time-division objective in the energy-harvesting
duration $\alpha$ on the positive-utility ray $\{\alpha \mid F_2 + \sum_i D_4^i \gamma_i < F_1
\alpha\}$ for fixed $\gamma > 0$, requiring $D_2^i > 0$ only on dedicators (`isDed i = true`). -/
theorem quasiconcaveOn_reducedTimeObj_alpha {N : ℕ} (isDed : Fin N → Bool)
    (D₁ D₂ D₃ D₄ γ : Fin N → ℝ) (F₁ F₂ : ℝ)
    (hγ : ∀ i, 0 < γ i)
    (hD : ∀ i, 0 < D₁ i ∧ (isDed i = true → 0 < D₂ i) ∧ 0 < D₃ i ∧ 0 < D₄ i)
    (hF₁ : 0 < F₁) (hF₂ : 0 ≤ F₂) :
    QuasiconcaveOn ℝ {α | F₂ + ∑ i, D₄ i * γ i < F₁ * α}
      (fun α ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α γ) := by
  let S : Set ℝ := {α | F₂ + ∑ i, D₄ i * γ i < F₁ * α}
  have hS_conv : Convex ℝ S := by
    have hS_eq : S = Set.Ioi ((F₂ + ∑ i, D₄ i * γ i) / F₁) := by
      ext α; simp [S, div_lt_iff₀ hF₁, mul_comm F₁ α]
    exact hS_eq ▸ convex_Ioi _
  by_cases hDed : ∃ i, isDed i = true
  · let f : ℝ → ℝ := fun α ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α γ
    have hf_cont : ContinuousOn f S := fun α hα ↦
      (hasDerivAt_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂ hα).continuousAt.continuousWithinAt
    apply quasiconcaveOn_of_no_interior_strict_min hS_conv hf_cont
    rintro x y m hx hy hm_oo ⟨hm_min, _, _⟩
    have hsub : Set.Icc x y ⊆ S := hS_conv.ordConnected.out hx hy
    have hm_S : m ∈ S := hsub (Set.Ioo_subset_Icc_self hm_oo)
    have hloc : IsLocalMin f m := hm_min.isLocalMin (Icc_mem_nhds hm_oo.1 hm_oo.2)
    have hd1_has := hasDerivAt_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂ hm_S
    have hd1_zero : deriv f m = 0 := hd1_has.deriv.trans (hloc.hasDerivAt_eq_zero hd1_has)
    have hd2_has := hasDerivAt_deriv_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂ hm_S
    have hd2_neg : deriv (deriv f) m < 0 := by
      by_contra hge; push Not at hge
      linarith [lemma_quasialpha_second_deriv hDed hγ hD hF₁ hF₂ hm_S hge]
    have hslope := (hd2_has.deriv ▸ hd2_has).tendsto_slope.eventually (gt_mem_nhds hd2_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hslope
    let δ : ℝ := min (δ₀ / 2) ((y - m) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos (sub_pos.mpr hm_oo.2))
    have hmδ_cc : Set.Icc m (m + δ) ⊆ Set.Icc x y := fun z hz ↦
      ⟨le_trans hm_oo.1.le hz.1, le_trans hz.2 (by linarith [min_le_right (δ₀ / 2) ((y - m) / 2)])⟩
    obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : m < m + δ)
      (hf_cont.mono (hmδ_cc.trans hsub)) fun z hz ↦ by
        have h := hasDerivAt_reducedTimeObj_alpha isDed hγ hD hF₁ hF₂
          (hsub (hmδ_cc (Set.Ioo_subset_Icc_self hz)))
        exact h.deriv ▸ h
    have hc_dist : dist c m < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_oo.1)]
      linarith [hc_oo.2, min_le_left (δ₀ / 2) ((y - m) / 2)]
    have hc_sl := hδ₀ hc_dist hc_oo.1.ne'
    rw [slope_def_field, hd1_zero, sub_zero, div_neg_iff] at hc_sl
    have hc_neg : deriv f c < 0 := hc_sl.elim (fun h ↦ by linarith [hc_oo.1]) And.left
    rw [hc_eq, add_sub_cancel_left, div_neg_iff] at hc_neg
    have hlt_m : f (m + δ) < f m := hc_neg.elim (fun h ↦ by linarith) (fun h ↦ by linarith)
    have hge_m : f m ≤ f (m + δ) := hm_min (hmδ_cc ⟨by linarith, le_rfl⟩)
    linarith
  · push Not at hDed
    have hfalse : ∀ i, isDed i = false := fun i ↦ by
      cases h : isDed i
      · rfl
      · exact False.elim (hDed i h)
    refine (?_ : MonotoneOn _ S).quasiconcaveOn hS_conv
    intro x _ y _ hxy
    simp only [reducedTimeObj_def, hfalse, Bool.false_eq_true, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (by nlinarith)
      (Finset.prod_nonneg fun i _ ↦ div_nonneg (hD i).1.le (hD i).2.2.1.le)

/-- Coordinatewise strict concavity of `reducedTimeObj` in $\gamma_i \in (0, \infty)$ for a
dedicator source $i$ (`isDed i = true`), holding $\alpha > 0$ and $\gamma_j > 0$ ($j \ne i$) fixed
with positive residual relay margin $F_1 \alpha - F_2 - \sum_{j \ne i} D_4^j \gamma_j > 0$ and
requiring $D_2^k > 0$ only on dedicators (`isDed k = true`). -/
theorem strictConcaveOn_reducedTimeObj_gamma_coord {N : ℕ} (isDed : Fin N → Bool)
    (D₁ D₂ D₃ D₄ γ : Fin N → ℝ) (F₁ F₂ α : ℝ) (i : Fin N)
    (hi : isDed i = true) (hα : 0 < α) (hγ : ∀ j, j ≠ i → 0 < γ j)
    (hD : ∀ k, 0 < D₁ k ∧ (isDed k = true → 0 < D₂ k) ∧ 0 < D₃ k ∧ 0 < D₄ k)
    (hmargin : 0 < F₁ * α - F₂ - ∑ j ∈ Finset.univ.erase i, D₄ j * γ j) :
    StrictConcaveOn ℝ (Set.Ioi 0)
      (fun g ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α (Function.update γ i g)) := by
  let K : ℝ := (∏ j ∈ Finset.univ.erase i,
    if isDed j then D₁ j * γ j / (D₂ j * α + D₃ j * γ j) else D₁ j / D₃ j) * D₁ i
  have hK_pos : 0 < K := by
    refine mul_pos (Finset.prod_pos fun j hj ↦ ?_) (hD i).1
    obtain ⟨hd₁, hd₂, hd₃, _⟩ := hD j
    have hgj := hγ j (Finset.ne_of_mem_erase hj)
    cases h : isDed j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact div_pos hd₁ hd₃
    · simp only [↓reduceIte]
      exact div_pos (mul_pos hd₁ hgj) (add_pos (mul_pos (hd₂ h) hα) (mul_pos hd₃ hgj))
  let a := D₂ i * α; let b := D₃ i; let c := D₄ i
  let M := F₁ * α - F₂ - ∑ j ∈ Finset.univ.erase i, D₄ j * γ j
  have ha_pos : 0 < a := mul_pos ((hD i).2.1 hi) hα
  have hb_pos : 0 < b := (hD i).2.2.1
  have hc_pos : 0 < c := (hD i).2.2.2
  let ψ : ℝ → ℝ := fun g ↦ reducedTimeObj N isDed D₁ D₂ D₃ D₄ F₁ F₂ α (Function.update γ i g)
  let ψ_pf : ℝ → ℝ := fun x ↦ K * (-(c / b ^ 2) * (a + b * x) + (b * M + 2 * a * c) / b ^ 2 -
      a * (b * M + a * c) / b ^ 2 / (a + b * x))
  have hpf : ∀ g > 0, ψ g = ψ_pf g := by
    intro g hg
    have hψ_eq : ψ g = K * (g * (M - c * g) / (a + b * g)) := by
      dsimp [ψ]
      rw [reducedTimeObj_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hp : (∏ j ∈ Finset.univ.erase i,
          if isDed j then D₁ j * Function.update γ i g j /
            (D₂ j * α + D₃ j * Function.update γ i g j) else D₁ j / D₃ j) =
          ∏ j ∈ Finset.univ.erase i,
            if isDed j then D₁ j * γ j / (D₂ j * α + D₃ j * γ j) else D₁ j / D₃ j :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      have hs : (∑ j ∈ Finset.univ.erase i, D₄ j * Function.update γ i g j) =
          ∑ j ∈ Finset.univ.erase i, D₄ j * γ j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hp, hs]; simp only [hi, ↓reduceIte, Function.update_self]; dsimp [K, a, b, c, M]; ring
    rw [hψ_eq]; dsimp [ψ_pf]
    field_simp [(add_pos ha_pos (mul_pos hb_pos hg)).ne', hb_pos.ne']; ring
  let ψ₁ : ℝ → ℝ := fun g ↦ K * (-(c / b) + a * (b * M + a * c) / b / (a + b * g) ^ 2)
  have hlin_at : ∀ g, HasDerivAt (fun x ↦ a + b * x) b g := fun g ↦
    hasDerivAt_congr (hasDerivAt_affine b a g) (fun x ↦ add_comm a (b * x)) rfl
  have hψ_deriv1 : ∀ g > 0, HasDerivAt ψ (ψ₁ g) g := fun g hg ↦ by
    have hden_pos : 0 < a + b * g := add_pos ha_pos (mul_pos hb_pos hg)
    have h1 := ((hlin_at g).const_mul (-(c / b ^ 2))).add
      (hasDerivAt_const g ((b * M + 2 * a * c) / b ^ 2))
    have h2 := (hasDerivAt_const g (a * (b * M + a * c) / b ^ 2)).fun_div (hlin_at g) hden_pos.ne'
    exact (hasDerivAt_congr ((h1.sub h2).const_mul K) (fun _ ↦ rfl)
      (by dsimp [ψ₁]; field_simp [hden_pos.ne', hb_pos.ne']; ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hg) fun x hx ↦ hpf x hx)
  have hψ_deriv2 : ∀ g > 0,
      HasDerivAt (deriv ψ) (-2 * K * a * (b * M + a * c) / (a + b * g) ^ 3) g := fun g hg ↦ by
    have hden_pos : 0 < a + b * g := add_pos ha_pos (mul_pos hb_pos hg)
    have hsq : HasDerivAt (fun x ↦ (a + b * x) ^ 2) (2 * (a + b * g) * b) g :=
      hasDerivAt_congr ((hlin_at g).mul (hlin_at g)) (fun x ↦ sq (a + b * x)) (by ring)
    have hdiv := (hasDerivAt_const g (a * (b * M + a * c) / b)).fun_div hsq
      (sq_pos_of_pos hden_pos).ne'
    exact (hasDerivAt_congr (((hasDerivAt_const g (-(c / b))).add hdiv).const_mul K) (fun _ ↦ rfl)
      (by field_simp [hden_pos.ne', hb_pos.ne']; ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hg) fun x hx ↦ (hψ_deriv1 x hx).deriv)
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi 0)
    (fun g hg ↦ (hψ_deriv1 g hg).continuousAt.continuousWithinAt)
  intro g hg; change deriv (deriv ψ) g < 0; rw [(hψ_deriv2 g hg).deriv]
  have hden3 : 0 < (a + b * g) ^ 3 := pow_pos (add_pos ha_pos (mul_pos hb_pos hg)) 3
  have hnum : 0 < 2 * K * a * (b * M + a * c) :=
    mul_pos (mul_pos (mul_pos zero_lt_two hK_pos) ha_pos)
      (add_pos (mul_pos hb_pos hmargin) (mul_pos ha_pos hc_pos))
  exact div_neg_of_neg_of_pos (by linarith) hden3

/-- Concrete 3-pair physical counterexample (`arXiv:1611.04145v1`, Section III.D, Theorem 3)
refuting joint quasi-concavity of the time-division subproblem directly on problem `(9)`: there
exist a 3-pair network `p` with strictly positive circuit energy `0 < p.E₀` and two feasible,
rate-matched strategies `x₁, x₂` sharing identical powers `(ps1, ps0, pr)` whose feasible,
rate-matched midpoint `xm = (1/2) • x₁ + (1/2) • x₂` satisfies
`nashObjective p xm < min (nashObjective p x₁) (nashObjective p x₂)`, refuting `QuasiconcaveOn`
on the fixed-power feasible slice. -/
theorem counterexample_the_concavetime_joint :
    ∃ (p : NetworkParams 3) (x₁ x₂ xm : Strategy 3),
      0 < p.E₀ ∧
      IsFeasible p x₁ ∧ IsFeasible p x₂ ∧ IsFeasible p xm ∧
      IsRateMatched p x₁ ∧ IsRateMatched p x₂ ∧ IsRateMatched p xm ∧
      x₁.ps1 = x₂.ps1 ∧ x₁.ps0 = x₂.ps0 ∧ x₁.pr = x₂.pr ∧
      xm = (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∧
      nashObjective p xm < min (nashObjective p x₁) (nashObjective p x₂) ∧
      ¬ QuasiconcaveOn ℝ
          {x | IsFeasible p x ∧ x.ps1 = x₁.ps1 ∧ x.ps0 = x₁.ps0 ∧ x.pr = x₁.pr}
          (nashObjective p) := by
  let p : NetworkParams 3 :=
    { T := 1, T_pos := by norm_num, θ₀ := 1 / 100, θ₀_pos := by norm_num,
      θ₀_total_lt := by norm_num, P₀s := 1, P₀s_pos := by norm_num,
      P₀r := 1, P₀r_pos := by norm_num, σSq := 1, σSq_pos := by norm_num,
      hSq := ![1000, 1, 1000], hSq_pos := fun i ↦ by fin_cases i <;> norm_num,
      gSq := ![1, 1, 1], gSq_pos := fun i ↦ by fin_cases i <;> norm_num,
      η := 1 / 2, η_pos := by norm_num, η_lt_one := by norm_num,
      E₀ := 1 / 10, E₀_nonneg := by norm_num }
  let x₁ : Strategy 3 :=
    { ps1 := ![1, 0, 1], ps0 := ![1 / 1000, 1, 1 / 1000], pr := 1,
      α := ![1 / 50, 1 / 50, 1 / 50], β := ![1 / 50, 9 / 20, 1 / 50],
      γ := ![1 / 50, 9 / 20, 1 / 50] }
  let x₂ : Strategy 3 :=
    { ps1 := ![1, 0, 1], ps0 := ![1 / 1000, 1, 1 / 1000], pr := 1,
      α := ![1 / 2, 1 / 2, 1 / 2], β := ![1 / 10, 1 / 20, 1 / 10],
      γ := ![1 / 10, 1 / 20, 1 / 10] }
  let xm : Strategy 3 := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrm1 : IsRateMatched p x₁ := isRateMatched_iff.mpr fun i ↦ by
    fin_cases i <;> simp only [sourceRate_def, relayRate_def, p, x₁] <;> norm_num
  have hrm2 : IsRateMatched p x₂ := isRateMatched_iff.mpr fun i ↦ by
    fin_cases i <;> simp only [sourceRate_def, relayRate_def, p, x₂] <;> norm_num
  have hrmm : IsRateMatched p xm := isRateMatched_iff.mpr fun i ↦ by
    fin_cases i <;> simp only [sourceRate_def, relayRate_def, p, xm, x₁, x₂,
      Strategy.add_ps0, Strategy.add_pr, Strategy.add_β, Strategy.add_γ,
      Strategy.smul_ps0, Strategy.smul_pr, Strategy.smul_β, Strategy.smul_γ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num
  have hfeas1 : IsFeasible p x₁ := by
    have hm : maxAlpha x₁ = 1 / 50 := le_antisymm
      (maxAlpha_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₁]) (le_maxAlpha x₁ 0)
    rw [isFeasible_iff, isTimeSplitting_iff, isQoSTime_iff, isPowerValid_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x₁],
      fun i ↦ by fin_cases i <;> norm_num [x₁],
      fun i ↦ by fin_cases i <;> norm_num [x₁],
      by rw [hm, Fin.sum_univ_three]; norm_num [x₁]⟩,
      fun i ↦ by fin_cases i <;> norm_num [p, x₁],
      ⟨fun i ↦ by fin_cases i <;> norm_num [p, x₁],
       fun i ↦ by fin_cases i <;> norm_num [p, x₁],
       by norm_num [p, x₁]⟩,
      fun i ↦ by
        fin_cases i <;> simp only [sourceUtility_def, pairCapacity_def, sourceRate_def,
          relayRate_def, sourceEnergy_def, p, x₁] <;> norm_num <;> positivity,
      by
        simp only [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def,
          Fin.sum_univ_three, p, x₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num⟩
  have hfeas2 : IsFeasible p x₂ := by
    have hm : maxAlpha x₂ = 1 / 2 := le_antisymm
      (maxAlpha_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₂]) (le_maxAlpha x₂ 0)
    rw [isFeasible_iff, isTimeSplitting_iff, isQoSTime_iff, isPowerValid_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x₂],
      fun i ↦ by fin_cases i <;> norm_num [x₂],
      fun i ↦ by fin_cases i <;> norm_num [x₂],
      by rw [hm, Fin.sum_univ_three]; norm_num [x₂]⟩,
      fun i ↦ by fin_cases i <;> norm_num [p, x₂],
      ⟨fun i ↦ by fin_cases i <;> norm_num [p, x₂],
       fun i ↦ by fin_cases i <;> norm_num [p, x₂],
       by norm_num [p, x₂]⟩,
      fun i ↦ by
        fin_cases i <;> simp only [sourceUtility_def, pairCapacity_def, sourceRate_def,
          relayRate_def, sourceEnergy_def, p, x₂] <;> norm_num <;> positivity,
      by
        simp only [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def,
          Fin.sum_univ_three, p, x₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num⟩
  have hfeasm : IsFeasible p xm := by
    have hm : maxAlpha xm = 13 / 50 := le_antisymm
      (maxAlpha_le_iff.mpr fun i ↦ by
        fin_cases i <;> simp only [xm, x₁, x₂, Strategy.add_α, Strategy.smul_α,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num)
      (by
        have h0 := le_maxAlpha xm 0
        simp only [xm, x₁, x₂, Strategy.add_α, Strategy.smul_α, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero] at h0
        linarith)
    rw [isFeasible_iff, isTimeSplitting_iff, isQoSTime_iff, isPowerValid_iff]
    refine ⟨⟨fun i ↦ by
        fin_cases i <;> simp only [xm, x₁, x₂, Strategy.add_α, Strategy.smul_α,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num,
      fun i ↦ by
        fin_cases i <;> simp only [xm, x₁, x₂, Strategy.add_β, Strategy.smul_β,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num,
      fun i ↦ by
        fin_cases i <;> simp only [xm, x₁, x₂, Strategy.add_γ, Strategy.smul_γ,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num,
      by
        rw [hm, Fin.sum_univ_three]
        simp only [xm, x₁, x₂, Strategy.add_β, Strategy.add_γ, Strategy.smul_β, Strategy.smul_γ,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num⟩,
      fun i ↦ by
        fin_cases i <;> simp only [p, xm, x₁, x₂, Strategy.add_β, Strategy.add_γ,
          Strategy.smul_β, Strategy.smul_γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num,
      ⟨fun i ↦ by
          fin_cases i <;> simp only [p, xm, x₁, x₂, Strategy.add_ps1, Strategy.smul_ps1,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num,
       fun i ↦ by
          fin_cases i <;> simp only [p, xm, x₁, x₂, Strategy.add_ps0, Strategy.smul_ps0,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num,
       by simp only [p, xm, x₁, x₂, Strategy.add_pr, Strategy.smul_pr]; norm_num⟩,
      fun i ↦ by
        fin_cases i <;> simp only [sourceUtility_def, pairCapacity_def, sourceRate_def,
          relayRate_def, sourceEnergy_def, p, xm, x₁, x₂,
          Strategy.add_ps1, Strategy.add_ps0, Strategy.add_pr,
          Strategy.add_α, Strategy.add_β, Strategy.add_γ,
          Strategy.smul_ps1, Strategy.smul_ps0, Strategy.smul_pr,
          Strategy.smul_α, Strategy.smul_β, Strategy.smul_γ,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num <;> positivity,
      by
        simp only [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def,
          Fin.sum_univ_three, p, xm, x₁, x₂,
          Strategy.add_ps1, Strategy.add_pr, Strategy.add_α, Strategy.add_γ,
          Strategy.smul_ps1, Strategy.smul_pr, Strategy.smul_α, Strategy.smul_γ,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num⟩
  have hΦ1 : nashObjective p x₁ = (1000 / 1001 : ℝ) ^ 2 * (1941 / 100) * Real.log 2 ^ 3 := by
    simp only [nashObjective_def, Fin.prod_univ_three, sourceUtility_def, pairCapacity_def,
      sourceRate_def, relayRate_def, sourceEnergy_def, relayUtility_def, harvestedEnergy_def,
      relayEnergyCost_def, Fin.sum_univ_three, p, x₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hΦ2 : nashObjective p x₂ = (1000 / 5001 : ℝ) ^ 2 * (9993 / 20) * Real.log 2 ^ 3 := by
    simp only [nashObjective_def, Fin.prod_univ_three, sourceUtility_def, pairCapacity_def,
      sourceRate_def, relayRate_def, sourceEnergy_def, relayUtility_def, harvestedEnergy_def,
      relayEnergyCost_def, Fin.sum_univ_three, p, x₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hΦm : nashObjective p xm = (3000 / 13003 : ℝ) ^ 2 * (25953 / 100) * Real.log 2 ^ 3 := by
    simp only [nashObjective_def, Fin.prod_univ_three, sourceUtility_def, pairCapacity_def,
      sourceRate_def, relayRate_def, sourceEnergy_def, relayUtility_def, harvestedEnergy_def,
      relayEnergyCost_def, Fin.sum_univ_three, p, xm, x₁, x₂,
      Strategy.add_ps1, Strategy.add_ps0, Strategy.add_pr,
      Strategy.add_α, Strategy.add_β, Strategy.add_γ,
      Strategy.smul_ps1, Strategy.smul_ps0, Strategy.smul_pr,
      Strategy.smul_α, Strategy.smul_β, Strategy.smul_γ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hstrict : nashObjective p xm < min (nashObjective p x₁) (nashObjective p x₂) := by
    rw [hΦ1, hΦ2, hΦm, lt_min_iff]
    constructor <;> exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos hlog2 3)
  refine ⟨p, x₁, x₂, xm, by norm_num [p], hfeas1, hfeas2, hfeasm, hrm1, hrm2, hrmm,
    rfl, rfl, rfl, rfl, hstrict, fun hqc ↦ ?_⟩
  have hmin := (quasiconcaveOn_iff_min_le.mp hqc).2
    ⟨hfeas1, rfl, rfl, rfl⟩ ⟨hfeas2, rfl, rfl, rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact not_lt_of_ge hmin hstrict

end

end

end Papers.arxiv_1611_04145
