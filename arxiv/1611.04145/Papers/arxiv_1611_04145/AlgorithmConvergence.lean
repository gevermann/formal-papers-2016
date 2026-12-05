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
public import Papers.arxiv_1611_04145.Dedicators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Alternating Power Control and Time-Division Algorithm: Dedicator Pruning, Duals, and Convergence

Formalizes the outer-loop dedicator enumeration reductions, Lagrangian dual functions,
simplex-preserving inner time-division updates, uniform upper bound on the Nash bargaining
objective over the feasible zone, and convergence of the alternating optimization objective and
stopping criterion for Zijie Zheng, Lingyang Song, Dusit Niyato, and Zhu Han, *Resource Allocation
in Wireless Powered Relay Networks: A Bargaining Game Approach* (`arXiv:1611.04145v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1611_04145.dedicatorCount`: number of sources transmitting energy at maximum
  power $P_0^s$.
- `Papers.arxiv_1611_04145.exists_feasible_eq_dedicatorCount_of_le`,
  `Papers.arxiv_1611_04145.not_feasible_lt_dedicators_of_not_feasible`: upward feasibility
  monotonicity over binary-energy strategies (`IsBinaryEnergy`), showing that infeasibility of all
  $K$-dedicator binary configurations implies infeasibility of all binary configurations with fewer
  than $K$ dedicators.
- `Papers.arxiv_1611_04145.topChannelDedicators`,
  `Papers.arxiv_1611_04145.card_topChannelDedicators`,
  `Papers.arxiv_1611_04145.hSq_ge_of_mem_topChannelDedicators`: deterministic greedy selection of
  the $\min(K, N)$ sources with largest source-to-relay channel gains $|h_i|^2$.
- `Papers.arxiv_1611_04145.lagrangianPower`, `Papers.arxiv_1611_04145.lagrangianTime`:
  Lagrangian functions for the data-transmission power and time-division subproblems, with weak
  duality bounds.
- `Papers.arxiv_1611_04145.innerTimeAlphaNext`, `Papers.arxiv_1611_04145.innerTimeGammaNext`,
  `Papers.arxiv_1611_04145.innerTimeStep_preserves_simplex_and_qos`: primal gradient-step
  updates preserving the weighted time-splitting simplex under the $(1 + D_5^i)$-weighted step
  balance condition and strict QoS margin.
- `Papers.arxiv_1611_04145.nashObjective_bddAbove_feasible`: uniform finite upper bound on
  `nashObjective` across all feasible strategies.
- `Papers.arxiv_1611_04145.alternating_objective_tendsto`,
  `Papers.arxiv_1611_04145.exists_stopping_criterion_met`: monotonic convergence of the
  alternating objective values and finite-time satisfaction of the relative stopping criterion.

## Source correspondence

- `arXiv:1611.04145v1`, Section IV (Algorithm 1, Remarks 1–2, equations `(12)`–`(17)`, Theorem 4)
  and Appendices E–F (equations `(36)`–`(47)`).

## Formalization notes

In Appendix F, equation `(45)` omits the $(1 + D_5^i)$ simplex weights in the inner gradient
step-balance equation; `innerTimeStep_preserves_simplex_and_qos` proves invariance under the
weighted balance condition $\kappa_1 g_\alpha + \sum_i (1 + D_5^i)\kappa_2^i g_{\gamma_i} = 0$,
and `unweighted_step_breaks_simplex` exhibits a concrete $N = 1$ step where the unweighted sum
violates the simplex constraint. See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1611_04145

open scoped BigOperators Topology

noncomputable section

public section

/-- Number of dedicator sources satisfying $P_i^{s1} = P_0^s$ in strategy $x$. -/
def dedicatorCount {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ x.ps1 i = p.P₀s).card

theorem dedicatorCount_eq_card_filter {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    [DecidablePred fun i ↦ x.ps1 i = p.P₀s] :
    dedicatorCount p x = (Finset.univ.filter fun i ↦ x.ps1 i = p.P₀s).card := by
  unfold dedicatorCount
  congr 2

theorem dedicatorCount_le {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    dedicatorCount p x ≤ N := by
  classical
  rw [dedicatorCount_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

private lemma exists_feasible_dedicatorCount_succ {N : ℕ} [NeZero N] {p : NetworkParams N}
    {y : Strategy N} (hy : IsFeasible p y) (hbin : IsBinaryEnergy p y)
    (hlt : dedicatorCount p y < N) :
    ∃ y', IsFeasible p y' ∧ IsBinaryEnergy p y' ∧ dedicatorCount p y' = dedicatorCount p y + 1 := by
  classical
  have hex : ∃ i₀ : Fin N, y.ps1 i₀ ≠ p.P₀s := by
    by_contra hall
    push Not at hall
    have hcard : dedicatorCount p y = N := by
      rw [dedicatorCount_eq_card_filter, Finset.filter_true_of_mem fun i _ ↦ hall i,
        Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  let y' : Strategy N := { y with ps1 := Function.update y.ps1 i₀ p.P₀s }
  refine ⟨y', ?_, ?_, ?_⟩
  · rw [isFeasible_iff]
    have hmax : maxAlpha y' = maxAlpha y := by
      rw [maxAlpha_def, maxAlpha_def]
    have hts : IsTimeSplitting y' := by
      rw [isTimeSplitting_iff, hmax]
      exact ⟨hy.timeSplitting.α_nonneg, hy.timeSplitting.β_nonneg, hy.timeSplitting.γ_nonneg,
        hy.timeSplitting.sum_eq_one⟩
    have hqos : IsQoSTime p y' := by
      rw [isQoSTime_iff]
      exact (isQoSTime_iff (x := y)).mp hy.qosTime
    have hpv : IsPowerValid p y' := by
      rw [isPowerValid_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ⟨hy.powerValid.ps0_nonneg i, hy.powerValid.ps0_le i⟩,
        ⟨hy.powerValid.pr_nonneg, hy.powerValid.pr_le⟩⟩
      by_cases h : i = i₀
      · subst h
        simp [y', p.P₀s_pos.le]
      · simp [y', h, hy.powerValid.ps1_nonneg i, hy.powerValid.ps1_le i]
    refine ⟨hts, hqos, hpv, ?_, ?_⟩
    · intro i
      have hcap : pairCapacity p y' i = pairCapacity p y i := by
        rw [pairCapacity_def, pairCapacity_def, sourceRate_def, sourceRate_def, relayRate_def,
          relayRate_def]
      rw [sourceUtility_def, hcap]
      apply div_pos (hy.pairCapacity_pos i)
      rw [sourceEnergy_def]
      have h1 : 0 ≤ y'.ps1 i * y'.α i :=
        mul_nonneg (hpv.ps1_nonneg i) (hts.α_nonneg i)
      have h2 : 0 < y'.ps0 i * y'.β i :=
        mul_pos (hy.ps0_pos i) (hy.β_pos i)
      linarith
    · apply lt_of_lt_of_le hy.relayUtility_pos
      rw [relayUtility_def, relayUtility_def, relayEnergyCost_def, relayEnergyCost_def,
        harvestedEnergy_def, harvestedEnergy_def]
      have hsum_le : ∑ i, y.α i * y.ps1 i * p.hSq i ≤ ∑ i, y'.α i * y'.ps1 i * p.hSq i := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i = i₀
        · subst h
          simp only [y', Function.update_self]
          have hps : y.ps1 i ≤ p.P₀s := hy.powerValid.ps1_le i
          have hα0 : 0 ≤ y.α i := hy.timeSplitting.α_nonneg i
          have hh0 : 0 ≤ p.hSq i := (p.hSq_pos i).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hps hα0) hh0
        · simp [y', h]
      have hηT : 0 ≤ p.η * p.T := mul_nonneg p.η_pos.le p.T_pos.le
      have hE_le : p.η * p.T * ∑ i, y.α i * y.ps1 i * p.hSq i ≤
          p.η * p.T * ∑ i, y'.α i * y'.ps1 i * p.hSq i :=
        mul_le_mul_of_nonneg_left hsum_le hηT
      dsimp [y'] at hE_le ⊢
      linarith
  · rw [isBinaryEnergy_iff]
    intro i
    by_cases h : i = i₀
    · subst h
      exact Or.inl (isDedicator_iff.mpr (by simp [y']))
    · simpa [y', isDedicator_iff, isEnjoyer_iff, h] using isBinaryEnergy_iff.mp hbin i
  · rw [dedicatorCount_eq_card_filter, dedicatorCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i ↦ y'.ps1 i = p.P₀s) =
        insert i₀ (Finset.univ.filter fun i ↦ y.ps1 i = p.P₀s) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, y']
      by_cases h : i = i₀
      · subst h; simp
      · simp [h]
    have hnotmem : i₀ ∉ Finset.univ.filter fun i ↦ y.ps1 i = p.P₀s := by
      simp [hi₀]
    rw [hfilt, Finset.card_insert_of_notMem hnotmem]

/-- Any feasible binary-energy strategy (`IsBinaryEnergy`) with at most $K \le N$ dedicators can be
promoted to a feasible binary-energy strategy with exactly $K$ dedicators by switching enjoyers
($P_i^{s1} = 0$) to maximum harvesting power $P_0^s$ (`arXiv:1611.04145v1`, Section IV.A,
Remark 1). -/
theorem exists_feasible_eq_dedicatorCount_of_le {N : ℕ} [NeZero N] {p : NetworkParams N}
    {y : Strategy N} (hy : IsFeasible p y) (hbin : IsBinaryEnergy p y) {K : ℕ}
    (hKy : dedicatorCount p y ≤ K) (hKN : K ≤ N) :
    ∃ x, IsFeasible p x ∧ IsBinaryEnergy p x ∧ dedicatorCount p x = K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hKy
  induction m generalizing y with
  | zero => exact ⟨y, hy, hbin, by omega⟩
  | succ m ih =>
    have hlt : dedicatorCount p y < N := by omega
    obtain ⟨y', hy', hbin', hcnt⟩ := exists_feasible_dedicatorCount_succ hy hbin hlt
    have hKN' : dedicatorCount p y' + m ≤ N := by omega
    obtain ⟨x, hx, hx_bin, hx_cnt⟩ := ih hy' hbin' (Nat.le_add_right _ _) hKN'
    exact ⟨x, hx, hx_bin, by omega⟩

/-- Upward feasibility pruning rule (`arXiv:1611.04145v1`, Section IV.A, Remark 1): if no
binary-energy strategy with $K \le N$ dedicators is feasible, then no binary-energy strategy with
strictly fewer than $K$ dedicators is feasible. -/
theorem not_feasible_lt_dedicators_of_not_feasible {N : ℕ} [NeZero N] {p : NetworkParams N}
    {K : ℕ} (hKN : K ≤ N)
    (hnoK : ¬ ∃ x, IsFeasible p x ∧ IsBinaryEnergy p x ∧ dedicatorCount p x = K) :
    ¬ ∃ y, IsFeasible p y ∧ IsBinaryEnergy p y ∧ dedicatorCount p y < K := by
  rintro ⟨y, hy, hbin, hlt⟩
  exact hnoK (exists_feasible_eq_dedicatorCount_of_le hy hbin hlt.le hKN)

/-- Deterministic tie-broken total order sorting sources by non-increasing channel gain $|h_i|^2$,
breaking ties by smaller source index. -/
def channelGainOrder {N : ℕ} (p : NetworkParams N) (i j : Fin N) : Prop :=
  p.hSq j < p.hSq i ∨ (p.hSq i = p.hSq j ∧ i ≤ j)

theorem channelGainOrder_def {N : ℕ} (p : NetworkParams N) (i j : Fin N) :
    channelGainOrder p i j = (p.hSq j < p.hSq i ∨ (p.hSq i = p.hSq j ∧ i ≤ j)) := by
  unfold channelGainOrder; rfl

local instance instIsTransChannelGainOrder {N : ℕ} (p : NetworkParams N) :
    IsTrans (Fin N) (channelGainOrder p) where
  trans i j k hij hjk := by
    rw [channelGainOrder_def] at hij hjk ⊢
    rcases hij with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases hjk with hlt₂ | ⟨heq₂, hle₂⟩
    · exact Or.inl (lt_trans hlt₂ hlt₁)
    · exact Or.inl (heq₂ ▸ hlt₁)
    · exact Or.inl (heq₁.symm ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, le_trans hle₁ hle₂⟩

local instance instAntisymmChannelGainOrder {N : ℕ} (p : NetworkParams N) :
    Std.Antisymm (channelGainOrder p) where
  antisymm i j hij hji := by
    rw [channelGainOrder_def] at hij hji
    rcases hij with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases hji with hlt₂ | ⟨heq₂, hle₂⟩
    · exact False.elim (lt_asymm hlt₁ hlt₂)
    · exact False.elim (hlt₁.ne heq₂)
    · exact False.elim (hlt₂.ne heq₁)
    · exact le_antisymm hle₁ hle₂

local instance instTotalChannelGainOrder {N : ℕ} (p : NetworkParams N) :
    Std.Total (channelGainOrder p) where
  total i j := by
    rw [channelGainOrder_def, channelGainOrder_def]
    rcases lt_trichotomy (p.hSq i) (p.hSq j) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq, hij⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
    · exact Or.inl (Or.inl hgt)

/-- Deterministic greedy selection of the $\min(K, N)$ sources with largest source-to-relay channel
power gains $|h_i|^2$, reducing $\binom{N}{K}$ subsets to a single candidate set. -/
def topChannelDedicators {N : ℕ} (p : NetworkParams N) (K : ℕ) : Finset (Fin N) := by
  classical
  exact (((Finset.univ : Finset (Fin N)).sort (channelGainOrder p)).take K).toFinset

theorem topChannelDedicators_eq {N : ℕ} (p : NetworkParams N) (K : ℕ)
    [DecidableRel (channelGainOrder p)] :
    topChannelDedicators p K =
      (((Finset.univ : Finset (Fin N)).sort (channelGainOrder p)).take K).toFinset := by
  unfold topChannelDedicators
  congr 3

/-- Cardinality of `topChannelDedicators p K` equals $\min(K, N)$. -/
@[simp]
theorem card_topChannelDedicators {N : ℕ} (p : NetworkParams N) (K : ℕ) :
    (topChannelDedicators p K).card = min K N := by
  classical
  rw [topChannelDedicators_eq]
  have hnodup : (((Finset.univ : Finset (Fin N)).sort (channelGainOrder p)).take K).Nodup :=
    (Finset.sort_nodup _ _).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort, Finset.card_univ,
    Fintype.card_fin]

/-- Every source selected in `topChannelDedicators p K` has source-to-relay channel gain $|h_i|^2$
at least as large as every unselected source. -/
theorem hSq_ge_of_mem_topChannelDedicators {N : ℕ} (p : NetworkParams N) (K : ℕ)
    {i j : Fin N} (hi : i ∈ topChannelDedicators p K) (hj : j ∉ topChannelDedicators p K) :
    p.hSq j ≤ p.hSq i := by
  classical
  rw [topChannelDedicators_eq, List.mem_toFinset] at hi hj
  let l := (Finset.univ : Finset (Fin N)).sort (channelGainOrder p)
  have hpair : List.Pairwise (channelGainOrder p) l := Finset.pairwise_sort _ _
  have hj_mem : j ∈ l := (Finset.mem_sort (channelGainOrder p)).mpr (Finset.mem_univ j)
  rw [← List.take_append_drop K l] at hpair hj_mem
  have hj_drop : j ∈ l.drop K := (List.mem_append.mp hj_mem).resolve_left hj
  have hrel : channelGainOrder p i j := (List.pairwise_append.mp hpair).2.2 i hi j hj_drop
  rw [channelGainOrder_def] at hrel
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- Lagrangian function $\mathcal{L}_1^k(P^r, \rho_1, \rho_2) = -\Phi_1^k(P^r) + \rho_1(0 - P^r) +
\rho_2(P^r - P_{r,\max})$ for the data-transmission power optimization subproblem. -/
def lagrangianPower (Φ₁ : ℝ → ℝ) (prMax pr ρ₁ ρ₂ : ℝ) : ℝ :=
  -Φ₁ pr + ρ₁ * (0 - pr) + ρ₂ * (pr - prMax)

theorem lagrangianPower_def (Φ₁ : ℝ → ℝ) (prMax pr ρ₁ ρ₂ : ℝ) :
    lagrangianPower Φ₁ prMax pr ρ₁ ρ₂ = -Φ₁ pr + ρ₁ * (0 - pr) + ρ₂ * (pr - prMax) := by
  unfold lagrangianPower; rfl

/-- Weak duality bound for `lagrangianPower`: for nonnegative multipliers $\rho_1, \rho_2 \ge 0$
and any primal feasible relay power $0 \le P^r \le P_{r,\max}$,
$\mathcal{L}_1^k(P^r, \rho_1, \rho_2) \le -\Phi_1^k(P^r)$. -/
theorem lagrangianPower_le_neg_obj (Φ₁ : ℝ → ℝ) {prMax pr ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hpr₀ : 0 ≤ pr) (hpr_max : pr ≤ prMax) :
    lagrangianPower Φ₁ prMax pr ρ₁ ρ₂ ≤ -Φ₁ pr := by
  rw [lagrangianPower_def]
  nlinarith

/-- Lagrangian function $\mathcal{L}_2^k(\alpha, \gamma, \varrho_1, \varrho_2)$ for the
time-division subproblem with equality multiplier $\varrho_1$ on $\alpha + \sum_i (1 + D_5^i)
\gamma_i = 1$ and inequality multipliers $\varrho_2^i$ on $\theta_0 T \le (1 + D_5^i)\gamma_i T$.
-/
def lagrangianTime {N : ℕ} (Φ₂ : ℝ → (Fin N → ℝ) → ℝ) (D₅ : Fin N → ℝ) (θ₀ T α : ℝ)
    (γ : Fin N → ℝ) (ϱ₁ : ℝ) (ϱ₂ : Fin N → ℝ) : ℝ :=
  -Φ₂ α γ + ϱ₁ * (α + ∑ i, (1 + D₅ i) * γ i - 1) +
    ∑ i, ϱ₂ i * (θ₀ * T - (1 + D₅ i) * γ i * T)

theorem lagrangianTime_def {N : ℕ} (Φ₂ : ℝ → (Fin N → ℝ) → ℝ) (D₅ : Fin N → ℝ) (θ₀ T α : ℝ)
    (γ : Fin N → ℝ) (ϱ₁ : ℝ) (ϱ₂ : Fin N → ℝ) :
    lagrangianTime Φ₂ D₅ θ₀ T α γ ϱ₁ ϱ₂ =
      -Φ₂ α γ + ϱ₁ * (α + ∑ i, (1 + D₅ i) * γ i - 1) +
        ∑ i, ϱ₂ i * (θ₀ * T - (1 + D₅ i) * γ i * T) := by
  unfold lagrangianTime; rfl

/-- Weak duality bound for `lagrangianTime`: for nonnegative inequality multipliers
$\varrho_2^i \ge 0$ and any primal feasible $(\alpha, \gamma)$ on the weighted simplex satisfying
the QoS duration constraints, $\mathcal{L}_2^k(\alpha, \gamma, \varrho_1, \varrho_2) \le
-\Phi_2^k(\alpha, \gamma)$. -/
theorem lagrangianTime_le_neg_obj {N : ℕ} (Φ₂ : ℝ → (Fin N → ℝ) → ℝ) (D₅ : Fin N → ℝ)
    {θ₀ T α : ℝ} {γ : Fin N → ℝ} (ϱ₁ : ℝ) {ϱ₂ : Fin N → ℝ}
    (hϱ₂ : ∀ i, 0 ≤ ϱ₂ i)
    (hsimplex : α + ∑ i, (1 + D₅ i) * γ i = 1)
    (hqos : ∀ i, θ₀ * T ≤ (1 + D₅ i) * γ i * T) :
    lagrangianTime Φ₂ D₅ θ₀ T α γ ϱ₁ ϱ₂ ≤ -Φ₂ α γ := by
  rw [lagrangianTime_def, hsimplex, sub_self, mul_zero, add_zero]
  have hsum_nonpos : ∑ i, ϱ₂ i * (θ₀ * T - (1 + D₅ i) * γ i * T) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hϱ₂ i) (sub_nonpos.mpr (hqos i))
  linarith

/-- Inner primal gradient update $\alpha^{\vartheta + 1} = \alpha^\vartheta - \kappa_1 g_\alpha$
for the harvesting duration $\alpha$. -/
def innerTimeAlphaNext (α κ₁ gα : ℝ) : ℝ :=
  α - κ₁ * gα

theorem innerTimeAlphaNext_def (α κ₁ gα : ℝ) :
    innerTimeAlphaNext α κ₁ gα = α - κ₁ * gα := by
  unfold innerTimeAlphaNext; rfl

/-- Inner primal gradient update $\gamma_i^{\vartheta + 1} = \gamma_i^\vartheta - \kappa_2^i
g_{\gamma_i}$ for each forwarding duration $\gamma_i$. -/
def innerTimeGammaNext {N : ℕ} (γ κ₂ gγ : Fin N → ℝ) (i : Fin N) : ℝ :=
  γ i - κ₂ i * gγ i

theorem innerTimeGammaNext_def {N : ℕ} (γ κ₂ gγ : Fin N → ℝ) (i : Fin N) :
    innerTimeGammaNext γ κ₂ gγ i = γ i - κ₂ i * gγ i := by
  unfold innerTimeGammaNext; rfl

/-- Simplex invariance and strict QoS preservation for the inner time-division step under the
corrected $(1 + D_5^i)$-weighted step-size balance condition
$\kappa_1 g_\alpha + \sum_{i=1}^N (1 + D_5^i)\kappa_2^i g_{\gamma_i} = 0$. -/
theorem innerTimeStep_preserves_simplex_and_qos {N : ℕ} {D₅ γ κ₂ gγ : Fin N → ℝ}
    {θ₀ α κ₁ gα : ℝ}
    (hbal : κ₁ * gα + ∑ i, (1 + D₅ i) * (κ₂ i * gγ i) = 0)
    (hqos : ∀ i, θ₀ / (1 + D₅ i) < γ i - κ₂ i * gγ i) :
    innerTimeAlphaNext α κ₁ gα + ∑ i, (1 + D₅ i) * innerTimeGammaNext γ κ₂ gγ i =
      α + ∑ i, (1 + D₅ i) * γ i ∧
    ∀ i, θ₀ / (1 + D₅ i) < innerTimeGammaNext γ κ₂ gγ i := by
  refine ⟨?_, fun i ↦ by rw [innerTimeGammaNext_def]; exact hqos i⟩
  rw [innerTimeAlphaNext_def]
  have hsum : (∑ i, (1 + D₅ i) * innerTimeGammaNext γ κ₂ gγ i) =
      (∑ i, (1 + D₅ i) * γ i) - ∑ i, (1 + D₅ i) * (κ₂ i * gγ i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [innerTimeGammaNext_def]
    ring
  rw [hsum]
  linarith

/-- Concrete 1-pair example showing that the unweighted inner step-balance equation
$\kappa_1 g_\alpha + \sum_i \kappa_2^i g_{\gamma_i} = 0$ fails to preserve the weighted simplex
$\alpha + \sum_i (1 + D_5^i)\gamma_i = 1$ when $D_5^0 > 0$ and $\kappa_2^0 g_{\gamma_0} \ne 0$. -/
theorem unweighted_step_breaks_simplex :
    ∃ (D₅ γ κ₂ gγ : Fin 1 → ℝ) (α κ₁ gα : ℝ),
      0 < D₅ 0 ∧
      α + ∑ i, (1 + D₅ i) * γ i = 1 ∧
      κ₁ * gα + ∑ i, κ₂ i * gγ i = 0 ∧
      innerTimeAlphaNext α κ₁ gα + ∑ i, (1 + D₅ i) * innerTimeGammaNext γ κ₂ gγ i ≠ 1 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1 / 4, fun _ ↦ 1 / 10, fun _ ↦ 1, 1 / 2, 1 / 10, -1,
    by norm_num, ?_, ?_, ?_⟩
  · simp; norm_num
  · simp
  · simp [innerTimeAlphaNext_def, innerTimeGammaNext_def]; norm_num

/-- Every feasible strategy satisfies the uniform source-utility upper bound
$U_i^S \le |h_i|^2 / \sigma^2$. -/
theorem sourceUtility_le_hSq_div_σSq {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) :
    sourceUtility p x i ≤ p.hSq i / p.σSq := by
  rw [sourceUtility_def, div_le_iff₀ (hx.sourceEnergy_pos i)]
  have hcap_le : pairCapacity p x i ≤ sourceRate p x i := by
    rw [pairCapacity_def]
    exact min_le_left _ _
  have hu_pos : 0 < 1 + x.ps0 i * p.hSq i / p.σSq := by
    have := hx.ps0_pos i
    have := p.hSq_pos i
    have := p.σSq_pos
    positivity
  have hlog_le : Real.log (1 + x.ps0 i * p.hSq i / p.σSq) ≤ x.ps0 i * p.hSq i / p.σSq := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hrate_le : sourceRate p x i ≤ x.β i * (x.ps0 i * p.hSq i / p.σSq) := by
    rw [sourceRate_def]
    exact mul_le_mul_of_nonneg_left hlog_le (hx.β_pos i).le
  have hps1α_nonneg : 0 ≤ x.ps1 i * x.α i :=
    mul_nonneg (hx.powerValid.ps1_nonneg i) (hx.timeSplitting.α_nonneg i)
  have hgain_pos : 0 ≤ p.hSq i / p.σSq := div_nonneg (p.hSq_pos i).le p.σSq_pos.le
  have halg : x.β i * (x.ps0 i * p.hSq i / p.σSq) = (p.hSq i / p.σSq) * (x.ps0 i * x.β i) := by
    ring
  have hen_le : (p.hSq i / p.σSq) * (x.ps0 i * x.β i) ≤ (p.hSq i / p.σSq) * sourceEnergy x i := by
    rw [sourceEnergy_def]
    exact mul_le_mul_of_nonneg_left (by linarith) hgain_pos
  exact hcap_le.trans (hrate_le.trans (halg.le.trans hen_le))

/-- Every feasible strategy satisfies the uniform relay-utility upper bound
$U^R \le \eta T \sum_{i=1}^N P_0^s |h_i|^2$. -/
theorem relayUtility_le_max_harvested {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) :
    relayUtility p x ≤ p.η * p.T * ∑ i, p.P₀s * p.hSq i := by
  rw [relayUtility_def]
  have hcost_nonneg : 0 ≤ relayEnergyCost p x := by
    rw [relayEnergyCost_def]
    have := p.T_pos
    have := hx.powerValid.pr_nonneg
    have hsum : 0 ≤ ∑ i, x.γ i := Finset.sum_nonneg fun i _ ↦ hx.timeSplitting.γ_nonneg i
    have := p.E₀_nonneg
    positivity
  have hharv_le : harvestedEnergy p x ≤ p.η * p.T * ∑ i, p.P₀s * p.hSq i := by
    rw [harvestedEnergy_def]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.η_pos.le p.T_pos.le)
    apply Finset.sum_le_sum
    intro i _
    have hα_le : x.α i ≤ 1 := (le_maxAlpha x i).trans hx.timeSplitting.maxAlpha_le_one
    have hα0 : 0 ≤ x.α i := hx.timeSplitting.α_nonneg i
    have hps0 : 0 ≤ x.ps1 i := hx.powerValid.ps1_nonneg i
    have hps_le : x.ps1 i ≤ p.P₀s := hx.powerValid.ps1_le i
    have hh_pos : 0 ≤ p.hSq i := (p.hSq_pos i).le
    have hprod_le : x.α i * x.ps1 i ≤ 1 * p.P₀s :=
      mul_le_mul hα_le hps_le hps0 zero_le_one
    nlinarith
  linarith

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hprod0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hih hprod0 (ha0.trans hag)

/-- The Nash bargaining objective $\Phi$ has a finite uniform upper bound across the entire
feasible zone (`IsFeasible p`). -/
theorem nashObjective_bddAbove_feasible {N : ℕ} [NeZero N] (p : NetworkParams N) :
    ∃ M, ∀ x, IsFeasible p x → nashObjective p x ≤ M := by
  refine ⟨(∏ i, (p.hSq i / p.σSq)) * (p.η * p.T * ∑ i, p.P₀s * p.hSq i), fun x hx ↦ ?_⟩
  rw [nashObjective_def]
  have hprod_le : (∏ i, sourceUtility p x i) ≤ ∏ i, (p.hSq i / p.σSq) :=
    finset_prod_le_prod_nonneg Finset.univ (fun i _ ↦ (hx.sourceUtility_pos i).le)
      (fun i _ ↦ sourceUtility_le_hSq_div_σSq hx i)
  have hprod_nonneg : 0 ≤ ∏ i, (p.hSq i / p.σSq) :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (p.hSq_pos i).le p.σSq_pos.le
  exact mul_le_mul hprod_le (relayUtility_le_max_harvested hx) hx.relayUtility_pos.le hprod_nonneg

/-- Convergence of the alternating optimization objective: for any sequence of feasible strategies
$x_k$ and intermediate power-updated strategies $x_{\mathrm{mid}, k}$ satisfying
$\Phi(x_k) \le \Phi(x_{\mathrm{mid}, k}) \le \Phi(x_{k+1})$, `nashObjective p (x k)` is monotone
non-decreasing and both sequences converge to a common strictly positive limit $L > 0$. -/
theorem alternating_objective_tendsto {N : ℕ} [NeZero N] (p : NetworkParams N)
    (x xMid : ℕ → Strategy N)
    (hx : ∀ k, IsFeasible p (x k))
    (hstep1 : ∀ k, nashObjective p (x k) ≤ nashObjective p (xMid k))
    (hstep2 : ∀ k, nashObjective p (xMid k) ≤ nashObjective p (x (k + 1))) :
    Monotone (fun k ↦ nashObjective p (x k)) ∧
      ∃ L > 0,
        Filter.Tendsto (fun k ↦ nashObjective p (x k)) Filter.atTop (𝓝 L) ∧
        Filter.Tendsto (fun k ↦ nashObjective p (xMid k)) Filter.atTop (𝓝 L) := by
  have hmono : Monotone (fun k ↦ nashObjective p (x k)) :=
    monotone_nat_of_le_succ fun k ↦ (hstep1 k).trans (hstep2 k)
  obtain ⟨M, hM⟩ := nashObjective_bddAbove_feasible p
  have hbdd : BddAbove (Set.range fun k ↦ nashObjective p (x k)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM (x k) (hx k)
  let L : ℝ := ⨆ k, nashObjective p (x k)
  have htend_x : Filter.Tendsto (fun k ↦ nashObjective p (x k)) Filter.atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono hbdd
  have htend_x_succ : Filter.Tendsto (fun k ↦ nashObjective p (x (k + 1))) Filter.atTop (𝓝 L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend_x
  have htend_mid : Filter.Tendsto (fun k ↦ nashObjective p (xMid k)) Filter.atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htend_x htend_x_succ hstep1 hstep2
  have hL_pos : 0 < L :=
    lt_of_lt_of_le (hx 0).nashObjective_pos (le_ciSup hbdd 0)
  exact ⟨hmono, L, hL_pos, htend_x, htend_mid⟩

private lemma tendsto_rel_diff_zero {u : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hu : Filter.Tendsto u Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun k ↦ |u (k + 1) - u k| / u k) Filter.atTop (𝓝 0) := by
  have hu_succ : Filter.Tendsto (fun k ↦ u (k + 1)) Filter.atTop (𝓝 L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hu
  have hnum : Filter.Tendsto (fun k ↦ |u (k + 1) - u k|) Filter.atTop (𝓝 (|L - L|)) :=
    (hu_succ.sub hu).abs
  have hdiv : Filter.Tendsto (fun k ↦ |u (k + 1) - u k| / u k) Filter.atTop (𝓝 (|L - L| / L)) :=
    hnum.div hu hL
  have hzero : |L - L| / L = 0 := by simp
  rwa [hzero] at hdiv

/-- Finite-time satisfaction of the alternating stopping criterion: for any feasible alternating
trajectory $\Phi(x_k) \le \Phi_1(k) \le \Phi_2(k) = \Phi(x_{k+1})$ and any tolerance $\varepsilon >
0$, there exists an iteration $k$ where
$\max\left(\frac{|\Phi_1(k+1) - \Phi_1(k)|}{\Phi_1(k)},
\frac{|\Phi_2(k+1) - \Phi_2(k)|}{\Phi_2(k)}\right) < \varepsilon$. -/
theorem exists_stopping_criterion_met {N : ℕ} [NeZero N] (p : NetworkParams N)
    (x xMid : ℕ → Strategy N)
    (hx : ∀ k, IsFeasible p (x k))
    (hstep1 : ∀ k, nashObjective p (x k) ≤ nashObjective p (xMid k))
    (hstep2 : ∀ k, nashObjective p (xMid k) ≤ nashObjective p (x (k + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    let Φ₁ : ℕ → ℝ := fun k ↦ nashObjective p (xMid k)
    let Φ₂ : ℕ → ℝ := fun k ↦ nashObjective p (x (k + 1))
    ∃ k, max (|Φ₁ (k + 1) - Φ₁ k| / Φ₁ k) (|Φ₂ (k + 1) - Φ₂ k| / Φ₂ k) < ε := by
  intro Φ₁ Φ₂
  obtain ⟨_, L, hL_pos, htend_x, htend_mid⟩ := alternating_objective_tendsto p x xMid hx hstep1
    hstep2
  have htend_2 : Filter.Tendsto Φ₂ Filter.atTop (𝓝 L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend_x
  have hr1 : Filter.Tendsto (fun k ↦ |Φ₁ (k + 1) - Φ₁ k| / Φ₁ k) Filter.atTop (𝓝 0) :=
    tendsto_rel_diff_zero hL_pos.ne' htend_mid
  have hr2 : Filter.Tendsto (fun k ↦ |Φ₂ (k + 1) - Φ₂ k| / Φ₂ k) Filter.atTop (𝓝 0) :=
    tendsto_rel_diff_zero hL_pos.ne' htend_2
  have hmax : Filter.Tendsto
      (fun k ↦ max (|Φ₁ (k + 1) - Φ₁ k| / Φ₁ k) (|Φ₂ (k + 1) - Φ₂ k| / Φ₂ k))
      Filter.atTop (𝓝 (max (0 : ℝ) 0)) :=
    hr1.max hr2
  rw [max_self] at hmax
  exact (hmax.eventually (gt_mem_nhds hε)).exists

end

end

end Papers.arxiv_1611_04145
