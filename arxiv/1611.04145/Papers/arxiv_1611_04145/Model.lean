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

public import PaperLib.Optimization.GameTheory.Bargaining
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Wireless Powered Relay Network System Model and Nash Bargaining Formulation

Formalizes Section II (`System Model`) of Zijie Zheng, Lingyang Song, Dusit Niyato, and Zhu Han,
*Resource Allocation in Wireless Powered Relay Networks: A Bargaining Game Approach*
(`arXiv:1611.04145v1`), covering the time-switching relaying (TSR) protocol constraints,
source-destination and relay utility functions, the consensus Nash bargaining problem, and a
concrete non-vacuity witness.

## Main declarations

- `Papers.arxiv_1611_04145.NetworkParams`: physical channel, power, efficiency, and QoS parameters
  for an $N$-pair wireless powered decode-and-forward relay network.
- `Papers.arxiv_1611_04145.Strategy`: consensus resource allocation strategy
  $(\{P_i^{s1}\}, \{P_i^{s0}\}, P^r, \{\alpha_i\}, \{\beta_i\}, \{\gamma_i\})$.
- `Papers.arxiv_1611_04145.IsTimeSplitting`, `Papers.arxiv_1611_04145.IsQoSTime`,
  `Papers.arxiv_1611_04145.IsPowerValid`, `Papers.arxiv_1611_04145.IsFeasible`: TSR time
  division, minimum QoS transmission duration, transmit power caps, and individual rationality.
- `Papers.arxiv_1611_04145.pairCapacity`, `Papers.arxiv_1611_04145.sourceUtility`,
  `Papers.arxiv_1611_04145.harvestedEnergy`, `Papers.arxiv_1611_04145.relayEnergyCost`,
  `Papers.arxiv_1611_04145.relayUtility`, `Papers.arxiv_1611_04145.nashObjective`: link
  capacity, node utilities, and Nash bargaining product objective.
- `Papers.arxiv_1611_04145.isNashBargainingSol_iff_maximizer`: equivalence between
  `GameTheory.IsNashBargainingSol` with zero disagreement point and global maximization of
  `nashObjective` over `IsFeasible`.
- `Papers.arxiv_1611_04145.exists_concrete_feasible`: concrete 2-pair parameter and strategy
  witness establishing joint satisfiability of `IsFeasible`.

## Source correspondence

- `arXiv:1611.04145v1`, Section II, equations `(1)`–`(9)` (time splitting `(1)`, QoS duration `(2)`,
  source utility and link capacity `(3)`, power constraints `(4)`, harvested energy `(5)`, relay
  energy cost `(6)`, relay utility `(7)`, player strategy `(8)`, and bargaining objective `(9)`).

## Formalization notes

Section II is formalized directly from equations `(1)`–`(9)`; downstream formalization notes for
Sections III–IV and Appendices A–F are collected in `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1611_04145

open scoped BigOperators

noncomputable section

public section

/-- Physical parameters of an $N$-pair wireless powered decode-and-forward relay network
(`arXiv:1611.04145v1`, Section II, equations `(1)`–`(7)`). Channel power gains `hSq i` and `gSq i`
represent $|h_i|^2$ and $|g_i|^2$, and `σSq` represents the noise variance $\sigma^2$. -/
@[ext]
structure NetworkParams (N : ℕ) where
  /-- Duration $T > 0$ of each transmission block. -/
  T : ℝ
  /-- Positivity of block duration $T$. -/
  T_pos : 0 < T
  /-- Minimum data transmission time fraction $\theta_0 > 0$ per source-destination pair. -/
  θ₀ : ℝ
  /-- Positivity of minimum QoS time fraction $\theta_0$. -/
  θ₀_pos : 0 < θ₀
  /-- Strict feasibility margin $N \theta_0 < 1$ allowing positive energy harvesting time. -/
  θ₀_total_lt : (N : ℝ) * θ₀ < 1
  /-- Maximum transmit power $P_0^s > 0$ of each source node. -/
  P₀s : ℝ
  /-- Positivity of maximum source power $P_0^s$. -/
  P₀s_pos : 0 < P₀s
  /-- Maximum transmit power $P_0^r > 0$ of the relay node. -/
  P₀r : ℝ
  /-- Positivity of maximum relay power $P_0^r$. -/
  P₀r_pos : 0 < P₀r
  /-- Receiver noise power $\sigma^2 > 0$. -/
  σSq : ℝ
  /-- Positivity of noise power $\sigma^2$. -/
  σSq_pos : 0 < σSq
  /-- Source-to-relay channel power gains $|h_i|^2 > 0$. -/
  hSq : Fin N → ℝ
  /-- Positivity of source-to-relay channel gains $|h_i|^2$. -/
  hSq_pos : ∀ i, 0 < hSq i
  /-- Relay-to-destination channel power gains $|g_i|^2 > 0$. -/
  gSq : Fin N → ℝ
  /-- Positivity of relay-to-destination channel gains $|g_i|^2$. -/
  gSq_pos : ∀ i, 0 < gSq i
  /-- RF-to-DC energy conversion efficiency $\eta \in (0, 1)$. -/
  η : ℝ
  /-- Positivity of energy conversion efficiency $\eta$. -/
  η_pos : 0 < η
  /-- Upper bound $\eta < 1$ on energy conversion efficiency. -/
  η_lt_one : η < 1
  /-- Relay circuit decoding and recoding energy cost $E_0 \ge 0$ per block. -/
  E₀ : ℝ
  /-- Nonnegativity of relay circuit energy cost $E_0$. -/
  E₀_nonneg : 0 ≤ E₀

/-- Consensus resource allocation strategy
$\Upsilon = (\{P_i^{s1}\}, \{P_i^{s0}\}, P^r, \{\alpha_i\}, \{\beta_i\}, \{\gamma_i\})$
(`arXiv:1611.04145v1`, Section II.D, equations `(8)`–`(9)`). -/
@[ext]
structure Strategy (N : ℕ) where
  /-- Source energy transmission power $P_i^{s1}$. -/
  ps1 : Fin N → ℝ
  /-- Source data transmission power $P_i^{s0}$. -/
  ps0 : Fin N → ℝ
  /-- Relay data forwarding power $P^r$. -/
  pr : ℝ
  /-- Source energy transmission time fraction $\alpha_i$. -/
  α : Fin N → ℝ
  /-- Source-to-relay data transmission time fraction $\beta_i$. -/
  β : Fin N → ℝ
  /-- Relay-to-destination data forwarding time fraction $\gamma_i$. -/
  γ : Fin N → ℝ

/-- Effective energy-harvesting time fraction $\alpha = \max_{i} \alpha_i$ at the relay
(`arXiv:1611.04145v1`, Section II.B, equation `(1)`). -/
def maxAlpha {N : ℕ} [NeZero N] (x : Strategy N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x.α

theorem maxAlpha_def {N : ℕ} [NeZero N] (x : Strategy N) :
    maxAlpha x = Finset.univ.sup' Finset.univ_nonempty x.α := by
  unfold maxAlpha; rfl

@[simp]
theorem le_maxAlpha {N : ℕ} [NeZero N] (x : Strategy N) (i : Fin N) :
    x.α i ≤ maxAlpha x := by
  rw [maxAlpha_def]
  exact Finset.le_sup' x.α (Finset.mem_univ i)

theorem maxAlpha_le_iff {N : ℕ} [NeZero N] {x : Strategy N} {b : ℝ} :
    maxAlpha x ≤ b ↔ ∀ i, x.α i ≤ b := by
  simp [maxAlpha_def]

theorem exists_eq_maxAlpha {N : ℕ} [NeZero N] (x : Strategy N) :
    ∃ i, x.α i = maxAlpha x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x.α
  rw [maxAlpha_def]
  exact ⟨i, hi.symm⟩

/-- Time-splitting constraint $\max_i \alpha_i + \sum_{i=1}^N (\beta_i + \gamma_i) = 1$ with
nonnegative time fractions (`arXiv:1611.04145v1`, equation `(1)`). -/
def IsTimeSplitting {N : ℕ} [NeZero N] (x : Strategy N) : Prop :=
  (∀ i, 0 ≤ x.α i) ∧ (∀ i, 0 ≤ x.β i) ∧ (∀ i, 0 ≤ x.γ i) ∧
    maxAlpha x + ∑ i, (x.β i + x.γ i) = 1

theorem isTimeSplitting_def {N : ℕ} [NeZero N] (x : Strategy N) :
    IsTimeSplitting x = ((∀ i, 0 ≤ x.α i) ∧ (∀ i, 0 ≤ x.β i) ∧ (∀ i, 0 ≤ x.γ i) ∧
      maxAlpha x + ∑ i, (x.β i + x.γ i) = 1) := by
  unfold IsTimeSplitting; rfl

@[simp]
theorem isTimeSplitting_iff {N : ℕ} [NeZero N] {x : Strategy N} :
    IsTimeSplitting x ↔ (∀ i, 0 ≤ x.α i) ∧ (∀ i, 0 ≤ x.β i) ∧ (∀ i, 0 ≤ x.γ i) ∧
      maxAlpha x + ∑ i, (x.β i + x.γ i) = 1 := by
  rw [isTimeSplitting_def]

theorem IsTimeSplitting.α_nonneg {N : ℕ} [NeZero N] {x : Strategy N}
    (hx : IsTimeSplitting x) (i : Fin N) : 0 ≤ x.α i :=
  (isTimeSplitting_iff.mp hx).1 i

theorem IsTimeSplitting.β_nonneg {N : ℕ} [NeZero N] {x : Strategy N}
    (hx : IsTimeSplitting x) (i : Fin N) : 0 ≤ x.β i :=
  (isTimeSplitting_iff.mp hx).2.1 i

theorem IsTimeSplitting.γ_nonneg {N : ℕ} [NeZero N] {x : Strategy N}
    (hx : IsTimeSplitting x) (i : Fin N) : 0 ≤ x.γ i :=
  (isTimeSplitting_iff.mp hx).2.2.1 i

theorem IsTimeSplitting.sum_eq_one {N : ℕ} [NeZero N] {x : Strategy N}
    (hx : IsTimeSplitting x) : maxAlpha x + ∑ i, (x.β i + x.γ i) = 1 :=
  (isTimeSplitting_iff.mp hx).2.2.2

theorem IsTimeSplitting.maxAlpha_nonneg {N : ℕ} [NeZero N] {x : Strategy N}
    (hx : IsTimeSplitting x) : 0 ≤ maxAlpha x :=
  le_trans (hx.α_nonneg ⟨0, NeZero.pos N⟩) (le_maxAlpha x _)

theorem IsTimeSplitting.maxAlpha_le_one {N : ℕ} [NeZero N] {x : Strategy N}
    (hx : IsTimeSplitting x) : maxAlpha x ≤ 1 := by
  have hsum : 0 ≤ ∑ i, (x.β i + x.γ i) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (hx.β_nonneg i) (hx.γ_nonneg i)
  linarith [hx.sum_eq_one]

/-- Minimum quality-of-service data transmission time constraint $\beta_i + \gamma_i \ge \theta_0$
for every source-destination pair (`arXiv:1611.04145v1`, equation `(2)`). -/
def IsQoSTime {N : ℕ} (p : NetworkParams N) (x : Strategy N) : Prop :=
  ∀ i, p.θ₀ ≤ x.β i + x.γ i

theorem isQoSTime_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    IsQoSTime p x = ∀ i, p.θ₀ ≤ x.β i + x.γ i := by
  unfold IsQoSTime; rfl

@[simp]
theorem isQoSTime_iff {N : ℕ} {p : NetworkParams N} {x : Strategy N} :
    IsQoSTime p x ↔ ∀ i, p.θ₀ ≤ x.β i + x.γ i := by
  rw [isQoSTime_def]

/-- Transmit power box constraints $0 \le P_i^{s1} \le P_0^s$, $0 \le P_i^{s0} \le P_0^s$, and
$0 \le P^r \le P_0^r$ (`arXiv:1611.04145v1`, equation `(4)`). -/
def IsPowerValid {N : ℕ} (p : NetworkParams N) (x : Strategy N) : Prop :=
  (∀ i, 0 ≤ x.ps1 i ∧ x.ps1 i ≤ p.P₀s) ∧
  (∀ i, 0 ≤ x.ps0 i ∧ x.ps0 i ≤ p.P₀s) ∧
  (0 ≤ x.pr ∧ x.pr ≤ p.P₀r)

theorem isPowerValid_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    IsPowerValid p x = ((∀ i, 0 ≤ x.ps1 i ∧ x.ps1 i ≤ p.P₀s) ∧
      (∀ i, 0 ≤ x.ps0 i ∧ x.ps0 i ≤ p.P₀s) ∧ (0 ≤ x.pr ∧ x.pr ≤ p.P₀r)) := by
  unfold IsPowerValid; rfl

@[simp]
theorem isPowerValid_iff {N : ℕ} {p : NetworkParams N} {x : Strategy N} :
    IsPowerValid p x ↔ (∀ i, 0 ≤ x.ps1 i ∧ x.ps1 i ≤ p.P₀s) ∧
      (∀ i, 0 ≤ x.ps0 i ∧ x.ps0 i ≤ p.P₀s) ∧ (0 ≤ x.pr ∧ x.pr ≤ p.P₀r) := by
  rw [isPowerValid_def]

theorem IsPowerValid.ps1_nonneg {N : ℕ} {p : NetworkParams N} {x : Strategy N}
    (hx : IsPowerValid p x) (i : Fin N) : 0 ≤ x.ps1 i :=
  ((isPowerValid_iff.mp hx).1 i).1

theorem IsPowerValid.ps1_le {N : ℕ} {p : NetworkParams N} {x : Strategy N}
    (hx : IsPowerValid p x) (i : Fin N) : x.ps1 i ≤ p.P₀s :=
  ((isPowerValid_iff.mp hx).1 i).2

theorem IsPowerValid.ps0_nonneg {N : ℕ} {p : NetworkParams N} {x : Strategy N}
    (hx : IsPowerValid p x) (i : Fin N) : 0 ≤ x.ps0 i :=
  ((isPowerValid_iff.mp hx).2.1 i).1

theorem IsPowerValid.ps0_le {N : ℕ} {p : NetworkParams N} {x : Strategy N}
    (hx : IsPowerValid p x) (i : Fin N) : x.ps0 i ≤ p.P₀s :=
  ((isPowerValid_iff.mp hx).2.1 i).2

theorem IsPowerValid.pr_nonneg {N : ℕ} {p : NetworkParams N} {x : Strategy N}
    (hx : IsPowerValid p x) : 0 ≤ x.pr :=
  (isPowerValid_iff.mp hx).2.2.1

theorem IsPowerValid.pr_le {N : ℕ} {p : NetworkParams N} {x : Strategy N}
    (hx : IsPowerValid p x) : x.pr ≤ p.P₀r :=
  (isPowerValid_iff.mp hx).2.2.2

/-- First-hop (source $s_i$ to relay $r$) normalized data rate
$\beta_i \log(1 + P_i^{s0}|h_i|^2/\sigma^2)$ (`arXiv:1611.04145v1`, equation `(3)`). -/
def sourceRate {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  x.β i * Real.log (1 + x.ps0 i * p.hSq i / p.σSq)

theorem sourceRate_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    sourceRate p x i = x.β i * Real.log (1 + x.ps0 i * p.hSq i / p.σSq) := by
  unfold sourceRate; rfl

/-- Second-hop (relay $r$ to destination $d_i$) normalized data rate
$\gamma_i \log(1 + P^r |g_i|^2/\sigma^2)$ (`arXiv:1611.04145v1`, equation `(3)`). -/
def relayRate {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  x.γ i * Real.log (1 + x.pr * p.gSq i / p.σSq)

theorem relayRate_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    relayRate p x i = x.γ i * Real.log (1 + x.pr * p.gSq i / p.σSq) := by
  unfold relayRate; rfl

/-- Decode-and-forward link capacity $C_i$ for source-destination pair $(s_i, d_i)$
(`arXiv:1611.04145v1`, equation `(3)`). -/
def pairCapacity {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  min (sourceRate p x i) (relayRate p x i)

theorem pairCapacity_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    pairCapacity p x i = min (sourceRate p x i) (relayRate p x i) := by
  unfold pairCapacity; rfl

/-- Normalized energy expenditure $P_i^{s1}\alpha_i + P_i^{s0}\beta_i$ of source $s_i$
(`arXiv:1611.04145v1`, equation `(3)`). -/
def sourceEnergy {N : ℕ} (x : Strategy N) (i : Fin N) : ℝ :=
  x.ps1 i * x.α i + x.ps0 i * x.β i

theorem sourceEnergy_def {N : ℕ} (x : Strategy N) (i : Fin N) :
    sourceEnergy x i = x.ps1 i * x.α i + x.ps0 i * x.β i := by
  unfold sourceEnergy; rfl

/-- Data transmission efficiency utility $U_i^S = C_i / (P_i^{s1}\alpha_i + P_i^{s0}\beta_i)$ of
source-destination pair $(s_i, d_i)$ (`arXiv:1611.04145v1`, equation `(3)`). -/
def sourceUtility {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : ℝ :=
  pairCapacity p x i / sourceEnergy x i

theorem sourceUtility_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    sourceUtility p x i = pairCapacity p x i / sourceEnergy x i := by
  unfold sourceUtility; rfl

/-- Harvested RF energy $E = \eta T \sum_{i=1}^N \alpha_i P_i^{s1} |h_i|^2$ at the relay
(`arXiv:1611.04145v1`, equation `(5)`). -/
def harvestedEnergy {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℝ :=
  p.η * p.T * ∑ i, x.α i * x.ps1 i * p.hSq i

theorem harvestedEnergy_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    harvestedEnergy p x = p.η * p.T * ∑ i, x.α i * x.ps1 i * p.hSq i := by
  unfold harvestedEnergy; rfl

/-- Relay energy cost $\varphi = \sum_{i=1}^N \gamma_i T P^r + E_0$ per block
(`arXiv:1611.04145v1`, equation `(6)`). -/
def relayEnergyCost {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℝ :=
  p.T * x.pr * ∑ i, x.γ i + p.E₀

theorem relayEnergyCost_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    relayEnergyCost p x = p.T * x.pr * ∑ i, x.γ i + p.E₀ := by
  unfold relayEnergyCost; rfl

/-- Residual harvested energy utility $U^R = E - \varphi$ of the relay node
(`arXiv:1611.04145v1`, equation `(7)`). -/
def relayUtility {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℝ :=
  harvestedEnergy p x - relayEnergyCost p x

theorem relayUtility_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    relayUtility p x = harvestedEnergy p x - relayEnergyCost p x := by
  unfold relayUtility; rfl

/-- Nash bargaining product objective $\Phi = \left(\prod_{i=1}^N U_i^S\right) U^R$
(`arXiv:1611.04145v1`, equation `(9)`). -/
def nashObjective {N : ℕ} (p : NetworkParams N) (x : Strategy N) : ℝ :=
  (∏ i, sourceUtility p x i) * relayUtility p x

theorem nashObjective_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    nashObjective p x = (∏ i, sourceUtility p x i) * relayUtility p x := by
  unfold nashObjective; rfl

/-- Full feasibility predicate for the Nash bargaining problem (`arXiv:1611.04145v1`,
equation `(9)`): time splitting `(1)`, QoS duration `(2)`, power bounds `(4)`, and strict
individual rationality $U_i^S > 0$, $U^R > 0$. -/
def IsFeasible {N : ℕ} [NeZero N] (p : NetworkParams N) (x : Strategy N) : Prop :=
  IsTimeSplitting x ∧ IsQoSTime p x ∧ IsPowerValid p x ∧
    (∀ i, 0 < sourceUtility p x i) ∧ 0 < relayUtility p x

theorem isFeasible_def {N : ℕ} [NeZero N] (p : NetworkParams N) (x : Strategy N) :
    IsFeasible p x = (IsTimeSplitting x ∧ IsQoSTime p x ∧ IsPowerValid p x ∧
      (∀ i, 0 < sourceUtility p x i) ∧ 0 < relayUtility p x) := by
  unfold IsFeasible; rfl

@[simp]
theorem isFeasible_iff {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N} :
    IsFeasible p x ↔ IsTimeSplitting x ∧ IsQoSTime p x ∧ IsPowerValid p x ∧
      (∀ i, 0 < sourceUtility p x i) ∧ 0 < relayUtility p x := by
  rw [isFeasible_def]

theorem IsFeasible.timeSplitting {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) : IsTimeSplitting x :=
  (isFeasible_iff.mp hx).1

theorem IsFeasible.qosTime {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) : IsQoSTime p x :=
  (isFeasible_iff.mp hx).2.1

theorem IsFeasible.powerValid {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) : IsPowerValid p x :=
  (isFeasible_iff.mp hx).2.2.1

theorem IsFeasible.sourceUtility_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < sourceUtility p x i :=
  (isFeasible_iff.mp hx).2.2.2.1 i

theorem IsFeasible.relayUtility_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) : 0 < relayUtility p x :=
  (isFeasible_iff.mp hx).2.2.2.2

theorem sourceEnergy_nonneg {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (ht : IsTimeSplitting x) (hp : IsPowerValid p x) (i : Fin N) : 0 ≤ sourceEnergy x i := by
  rw [sourceEnergy_def]
  exact add_nonneg (mul_nonneg (hp.ps1_nonneg i) (ht.α_nonneg i))
    (mul_nonneg (hp.ps0_nonneg i) (ht.β_nonneg i))

theorem IsFeasible.sourceEnergy_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < sourceEnergy x i := by
  have hu := hx.sourceUtility_pos i
  rw [sourceUtility_def] at hu
  have hne : sourceEnergy x i ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hu
    exact lt_irrefl 0 hu
  exact lt_of_le_of_ne (sourceEnergy_nonneg hx.timeSplitting hx.powerValid i) (Ne.symm hne)

theorem IsFeasible.pairCapacity_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < pairCapacity p x i := by
  have hu := hx.sourceUtility_pos i
  rw [sourceUtility_def, div_pos_iff_of_pos_right (hx.sourceEnergy_pos i)] at hu
  exact hu

theorem IsFeasible.sourceRate_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < sourceRate p x i :=
  lt_of_lt_of_le (hx.pairCapacity_pos i) (min_le_left _ _)

theorem IsFeasible.relayRate_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < relayRate p x i :=
  lt_of_lt_of_le (hx.pairCapacity_pos i) (min_le_right _ _)

theorem IsFeasible.β_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < x.β i := by
  have hr := hx.sourceRate_pos i
  rw [sourceRate_def] at hr
  have hlog_nonneg : 0 ≤ Real.log (1 + x.ps0 i * p.hSq i / p.σSq) := by
    apply Real.log_nonneg
    have : 0 ≤ x.ps0 i * p.hSq i / p.σSq := by
      have := hx.powerValid.ps0_nonneg i
      have := p.hSq_pos i
      have := p.σSq_pos
      positivity
    linarith
  exact (mul_pos_iff_of_pos_right (lt_of_le_of_ne hlog_nonneg (by
    intro h0
    rw [← h0, mul_zero] at hr
    exact lt_irrefl 0 hr))).mp hr

theorem IsFeasible.γ_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < x.γ i := by
  have hr := hx.relayRate_pos i
  rw [relayRate_def] at hr
  have hlog_nonneg : 0 ≤ Real.log (1 + x.pr * p.gSq i / p.σSq) := by
    apply Real.log_nonneg
    have : 0 ≤ x.pr * p.gSq i / p.σSq := by
      have := hx.powerValid.pr_nonneg
      have := p.gSq_pos i
      have := p.σSq_pos
      positivity
    linarith
  exact (mul_pos_iff_of_pos_right (lt_of_le_of_ne hlog_nonneg (by
    intro h0
    rw [← h0, mul_zero] at hr
    exact lt_irrefl 0 hr))).mp hr

theorem IsFeasible.ps0_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < x.ps0 i := by
  have hr := hx.sourceRate_pos i
  rw [sourceRate_def] at hr
  have hlog := (mul_pos_iff_of_pos_left (hx.β_pos i)).mp hr
  have h1 : 1 < 1 + x.ps0 i * p.hSq i / p.σSq := by
    by_contra hle
    push Not at hle
    have hpos : 0 < 1 + x.ps0 i * p.hSq i / p.σSq := by
      have := hx.powerValid.ps0_nonneg i
      have := p.hSq_pos i
      have := p.σSq_pos
      positivity
    linarith [Real.log_nonpos hpos.le hle]
  have hfrac : 0 < x.ps0 i * p.hSq i / p.σSq := by linarith
  rw [div_pos_iff_of_pos_right p.σSq_pos] at hfrac
  exact (mul_pos_iff_of_pos_right (p.hSq_pos i)).mp hfrac

theorem IsFeasible.pr_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) : 0 < x.pr := by
  have i : Fin N := ⟨0, NeZero.pos N⟩
  have hr := hx.relayRate_pos i
  rw [relayRate_def] at hr
  have hlog := (mul_pos_iff_of_pos_left (hx.γ_pos i)).mp hr
  have h1 : 1 < 1 + x.pr * p.gSq i / p.σSq := by
    by_contra hle
    push Not at hle
    have hpos : 0 < 1 + x.pr * p.gSq i / p.σSq := by
      have := hx.powerValid.pr_nonneg
      have := p.gSq_pos i
      have := p.σSq_pos
      positivity
    linarith [Real.log_nonpos hpos.le hle]
  have hfrac : 0 < x.pr * p.gSq i / p.σSq := by linarith
  rw [div_pos_iff_of_pos_right p.σSq_pos] at hfrac
  exact (mul_pos_iff_of_pos_right (p.gSq_pos i)).mp hfrac

theorem IsFeasible.nashObjective_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) : 0 < nashObjective p x := by
  rw [nashObjective_def]
  exact mul_pos (Finset.prod_pos fun i _ ↦ hx.sourceUtility_pos i) hx.relayUtility_pos

theorem IsFeasible.maxAlpha_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) : 0 < maxAlpha x := by
  by_contra hle
  push Not at hle
  have hα0 : ∀ i, x.α i = 0 := fun i ↦
    le_antisymm (le_trans (le_maxAlpha x i) hle) (hx.timeSplitting.α_nonneg i)
  have hE : harvestedEnergy p x = 0 := by
    rw [harvestedEnergy_def]
    simp [hα0]
  have hcost : 0 ≤ relayEnergyCost p x := by
    rw [relayEnergyCost_def]
    have := p.T_pos
    have := hx.powerValid.pr_nonneg
    have hsum : 0 ≤ ∑ i, x.γ i := Finset.sum_nonneg fun i _ ↦ hx.timeSplitting.γ_nonneg i
    have := p.E₀_nonneg
    positivity
  have hUR := hx.relayUtility_pos
  rw [relayUtility_def, hE] at hUR
  linarith

/-- Joint utility vector
$(U_1^S, \dots, U_N^S, U^R) \in \mathbb{R}^{\mathrm{Option}(\mathrm{Fin}\,N)}$
for the $(N+1)$-player Nash bargaining game (`arXiv:1611.04145v1`, Section II.D). -/
def utilityVector {N : ℕ} (p : NetworkParams N) (x : Strategy N) : Option (Fin N) → ℝ
  | some i => sourceUtility p x i
  | none => relayUtility p x

@[simp]
theorem utilityVector_some {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    utilityVector p x (some i) = sourceUtility p x i := by
  unfold utilityVector; rfl

@[simp]
theorem utilityVector_none {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    utilityVector p x none = relayUtility p x := by
  unfold utilityVector; rfl

/-- Set of achievable utility profiles under feasible strategies (`arXiv:1611.04145v1`,
equation `(9)`). -/
def feasibleUtilitySet {N : ℕ} [NeZero N] (p : NetworkParams N) :
    Set (Option (Fin N) → ℝ) :=
  {u | ∃ x, IsFeasible p x ∧ utilityVector p x = u}

/-- The Nash bargaining objective $\Phi(x)$ equals `GameTheory.nashProduct` at zero disagreement
point (`arXiv:1611.04145v1`, equation `(9)`). -/
theorem nashObjective_eq_nashProduct {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    nashObjective p x = GameTheory.nashProduct 0 (utilityVector p x) := by
  rw [nashObjective_def, GameTheory.nashProduct_def, Fintype.prod_option]
  simp [mul_comm]

/-- A feasible strategy $x$ induces a Nash bargaining solution (`GameTheory.IsNashBargainingSol`)
at zero disagreement point if and only if $x$ globally maximizes `nashObjective` over
`IsFeasible` (`arXiv:1611.04145v1`, equation `(9)`). -/
theorem isNashBargainingSol_iff_maximizer {N : ℕ} [NeZero N]
    {p : NetworkParams N} {x : Strategy N} (hx : IsFeasible p x) :
    GameTheory.IsNashBargainingSol (feasibleUtilitySet p) 0 (utilityVector p x) ↔
      ∀ y, IsFeasible p y → nashObjective p y ≤ nashObjective p x := by
  rw [GameTheory.isNashBargainingSol_iff]
  constructor
  · rintro ⟨_, hmax⟩ y hy
    rw [nashObjective_eq_nashProduct, nashObjective_eq_nashProduct]
    apply hmax (utilityVector p y)
    rw [GameTheory.mem_individuallyRationalSet_iff]
    refine ⟨⟨y, hy, rfl⟩, fun k ↦ ?_⟩
    cases k with
    | some i => exact le_of_lt (hy.sourceUtility_pos i)
    | none => exact le_of_lt hy.relayUtility_pos
  · intro hmax
    refine ⟨?_, ?_⟩
    · rw [GameTheory.mem_individuallyRationalSet_iff]
      refine ⟨⟨x, hx, rfl⟩, fun k ↦ ?_⟩
      cases k with
      | some i => exact le_of_lt (hx.sourceUtility_pos i)
      | none => exact le_of_lt hx.relayUtility_pos
    · rintro u ⟨⟨y, hy, rfl⟩, _⟩
      rw [← nashObjective_eq_nashProduct, ← nashObjective_eq_nashProduct]
      exact hmax y hy

/-- Non-vacuity witness: there exists a 2-pair network parameter configuration and a feasible
strategy satisfying all constraints of `IsFeasible`. -/
theorem exists_concrete_feasible : ∃ (p : NetworkParams 2) (x : Strategy 2), IsFeasible p x := by
  let p : NetworkParams 2 := {
    T := 1
    T_pos := by norm_num
    θ₀ := 1 / 10
    θ₀_pos := by norm_num
    θ₀_total_lt := by norm_num
    P₀s := 1
    P₀s_pos := by norm_num
    P₀r := 1
    P₀r_pos := by norm_num
    σSq := 1
    σSq_pos := by norm_num
    hSq := fun _ ↦ 2
    hSq_pos := fun _ ↦ by norm_num
    gSq := fun _ ↦ 2
    gSq_pos := fun _ ↦ by norm_num
    η := 1 / 2
    η_pos := by norm_num
    η_lt_one := by norm_num
    E₀ := 1 / 10
    E₀_nonneg := by norm_num
  }
  let x : Strategy 2 := {
    ps1 := fun _ ↦ 1
    ps0 := fun _ ↦ 1 / 2
    pr := 1 / 10
    α := fun _ ↦ 1 / 2
    β := fun _ ↦ 1 / 8
    γ := fun _ ↦ 1 / 8
  }
  refine ⟨p, x, ?_⟩
  rw [isFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isTimeSplitting_iff]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
    have hmax : maxAlpha x = 1 / 2 := by
      apply le_antisymm
      · rw [maxAlpha_le_iff]; intro _; norm_num [x]
      · exact le_maxAlpha x 0
    rw [hmax, Fin.sum_univ_two]
    norm_num [x]
  · intro i; norm_num [p, x]
  · refine ⟨fun _ ↦ ⟨by norm_num [x], by norm_num [p, x]⟩,
      fun _ ↦ ⟨by norm_num [x], by norm_num [p, x]⟩, ⟨by norm_num [x], by norm_num [p, x]⟩⟩
  · intro i
    rw [sourceUtility_def, pairCapacity_def, sourceRate_def, relayRate_def, sourceEnergy_def]
    have hlog1 : 0 < Real.log (1 + (1 / 2 : ℝ) * 2 / 1) := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log (1 + (1 / 10 : ℝ) * 2 / 1) := Real.log_pos (by norm_num)
    have hmin : 0 < min ((1 / 8 : ℝ) * Real.log (1 + (1 / 2 : ℝ) * 2 / 1))
        ((1 / 8 : ℝ) * Real.log (1 + (1 / 10 : ℝ) * 2 / 1)) :=
      lt_min (mul_pos (by norm_num) hlog1) (mul_pos (by norm_num) hlog2)
    have hden : 0 < (1 : ℝ) * (1 / 2) + (1 / 2) * (1 / 8) := by norm_num
    simpa [p, x] using div_pos hmin hden
  · rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [p, x]

end

end

end Papers.arxiv_1611_04145
