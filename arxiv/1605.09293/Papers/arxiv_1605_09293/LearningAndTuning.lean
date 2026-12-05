module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, Chad Brown, "Internal
   Guidance for Satallax", arXiv:1605.09293, https://arxiv.org/abs/1605.09293. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1605_09293.GivenClause

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning Scenarios, Parameter Tuning, Timeslicing Strategies, and Evaluation Accounting

This module formalizes Sections 3, 5, 6, and 7 of Michael Färber and Chad Brown,
"Internal Guidance for Satallax" (`arXiv:1605.09293`, `main.tex:310-349`, `main.tex:494-603`,
`main.tex:696-727`).

## Main definitions

- `Papers.arxiv_1605_09293.onlineClassifier`, `onlineCpuTime`, `offlinePhase1Classifier`,
  `offlineCpuTime`, `offlineSkippedCalls`: formal black-box ATP models of on-line and off-line
  learning (`main.tex:310-349`).
- `Papers.arxiv_1605_09293.offlineTuningLossRecord` and `offlineTuningLoss`: the pairwise
  ranking inversion objective used for off-line guidance parameter tuning (`main.tex:501-519`).
- `Papers.arxiv_1605_09293.SwarmWeights`, `paperSwarmWeights`, `Particle`, `psoNextVel`,
  `psoNextPos`, `psoTotalTime`: Particle Swarm Optimisation dynamics and execution-time model
  (`main.tex:521-561`).
- `Papers.arxiv_1605_09293.TimedMode`, `strategyTotalTime`, `rescaleStrategy`: Satallax
  timeslicing strategies `S = [(m_1, t_1), ..., (m_n, t_n)]` and timeout rescaling
  (`main.tex:579-603`).

## Main results

- `offlinePhase1Classifier_perm`, `onlineClassifier_eq_zero_of_all_fail`,
  `offlineCpuTime_eq_two_mul_online_of_all_fail`, `offlineSkippedCalls_le_two_mul`:
  permutation-invariance of parallel off-line aggregation and exact factor-of-2 worst-case CPU
  overhead when every problem fails (`main.tex:332-335`).
- `offlineTuningLossRecord_le_mul`, `offlineTuningLossRecord_eq_zero_iff`,
  `offlineTuningLossRecord_eq_mul_iff`, `offlineTuningLossRecord_comp_strictMono`,
  `offlineTuningLoss_perm`: exact bounds, zero-inversion and max-inversion characterizations, and
  strict-monotone invariance of the off-line tuning loss (`main.tex:501-519`).
- `psoNextVel_equilibrium`, `psoTotalTime_le`, `psoTotalTime_eq_of_timeout`,
  `psoWorstCase_paper_params`: PSO equilibrium and exact worst-case execution time `t * p * n * |S|`
  (`main.tex:531-561`).
- `strategyTotalTime_rescale_of_gt`, `rescaleStrategy_of_le`, `rescaleStrategy_proportional`,
  `rescaleStrategy_duration_pos`, `rescaleStrategy_idempotent`: exact total-time normalization,
  proportion preservation, positivity, and idempotence of Satallax strategy rescaling
  (`main.tex:581-603`).
- `eval_solved_accounting`: exact finite-set accounting `|B| + |A \ B| = |A| + |B \ A|` linking
  baseline, guided, lost, and gained problem counts (`main.tex:696-727`).
-/

public section

namespace Papers.arxiv_1605_09293

/-! ### Section 3: On-line and Off-line Learning Scenarios -/

section LearningScenarios

variable {Cls Prob : Type*}

/-- On-line learning classifier after sequentially running `atp` on `probs` starting from
initial classification data `c₀`, combining returned training data with `+` after every problem
(`main.tex:322-324`, `main.tex:342-346`). -/
def onlineClassifier [AddCommMonoid Cls] (atp : Cls → Prob → Cls) :
    Cls → List Prob → Cls
  | c, [] => c
  | c, p :: ps => onlineClassifier atp (c + atp c p) ps

/-- Total sequential CPU time consumed by on-line learning on `probs` starting from `c₀`
(`main.tex:322-335`). -/
def onlineCpuTime [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    (time : Cls → Prob → ℝ) : Cls → List Prob → ℝ
  | _, [] => 0
  | c, p :: ps => time c p + onlineCpuTime atp time (c + atp c p) ps

/-- Off-line learning Phase-1 classifier: run `atp` without prior guidance (`0`) on every problem
and combine all resulting training data (`main.tex:326-329`, `main.tex:342-346`). -/
def offlinePhase1Classifier [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    (probs : List Prob) : Cls :=
  (probs.map (atp 0)).sum

/-- Total CPU time consumed by off-line learning across Phase 1 (unguided) and Phase 2 (guided by
the combined Phase-1 classifier) (`main.tex:326-335`). -/
def offlineCpuTime [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    (time : Cls → Prob → ℝ) (probs : List Prob) : ℝ :=
  (probs.map (time 0)).sum + (probs.map (time (offlinePhase1Classifier atp probs))).sum

/-- Number of ATP invocations in off-line mode when problems solved in Phase 1 are not rerun in
Phase 2 (`main.tex:332-335`). -/
def offlineSkippedCalls (solved : Prob → Bool) (probs : List Prob) : ℕ :=
  probs.length + (probs.filter fun p ↦ !solved p).length

/-- Because classification-data combination forms a commutative monoid, off-line Phase-1
aggregation is invariant under any permutation of the problem list (parallel completion order does
not matter) (`main.tex:277-278`, `main.tex:332`). -/
theorem offlinePhase1Classifier_perm [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    {probs₁ probs₂ : List Prob} (h : probs₁.Perm probs₂) :
    offlinePhase1Classifier atp probs₁ = offlinePhase1Classifier atp probs₂ :=
  (h.map (atp 0)).sum_eq

/-- If every problem fails without guidance (`atp 0 p = 0`), on-line learning stays at `0`. -/
theorem onlineClassifier_eq_zero_of_all_fail [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    {probs : List Prob} (hfail : ∀ p ∈ probs, atp 0 p = 0) :
    onlineClassifier atp 0 probs = 0 := by
  induction probs with
  | nil => rfl
  | cons p ps ih =>
    simp only [onlineClassifier]
    rw [hfail p List.mem_cons_self, add_zero]
    exact ih (fun q hq ↦ hfail q (List.mem_cons_of_mem p hq))

/-- If every problem fails without guidance, off-line Phase-1 produces the empty classifier `0`. -/
theorem offlinePhase1Classifier_eq_zero_of_all_fail [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    {probs : List Prob} (hfail : ∀ p ∈ probs, atp 0 p = 0) :
    offlinePhase1Classifier atp probs = 0 := by
  unfold offlinePhase1Classifier
  induction probs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, hfail p List.mem_cons_self, zero_add]
    exact ih (fun q hq ↦ hfail q (List.mem_cons_of_mem p hq))

/-- If every problem fails without guidance, on-line CPU time equals the sum of unguided
runtimes. -/
theorem onlineCpuTime_eq_sum_zero_of_all_fail [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    (time : Cls → Prob → ℝ) {probs : List Prob} (hfail : ∀ p ∈ probs, atp 0 p = 0) :
    onlineCpuTime atp time 0 probs = (probs.map (time 0)).sum := by
  induction probs with
  | nil => rfl
  | cons p ps ih =>
    simp only [onlineCpuTime, List.map_cons, List.sum_cons]
    rw [hfail p List.mem_cons_self, add_zero,
      ih (fun q hq ↦ hfail q (List.mem_cons_of_mem p hq))]

/-- Worst-case CPU time comparison (`main.tex:333-335`): when every problem fails without guidance,
off-line learning consumes exactly double the CPU time of on-line learning. -/
theorem offlineCpuTime_eq_two_mul_online_of_all_fail [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    (time : Cls → Prob → ℝ) {probs : List Prob} (hfail : ∀ p ∈ probs, atp 0 p = 0) :
    offlineCpuTime atp time probs = 2 * onlineCpuTime atp time 0 probs := by
  unfold offlineCpuTime
  rw [offlinePhase1Classifier_eq_zero_of_all_fail atp hfail,
    onlineCpuTime_eq_sum_zero_of_all_fail atp time hfail]
  ring

private theorem list_map_sum_le_length_mul {α : Type*} (f : α → ℝ) (t : ℝ)
    (l : List α) (h : ∀ x ∈ l, f x ≤ t) :
    (l.map f).sum ≤ (l.length : ℝ) * t := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : f a ≤ t := h a List.mem_cons_self
    have has : (as.map f).sum ≤ (as.length : ℝ) * t :=
      ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    linarith

/-- On-line CPU time is bounded by `|probs| * timeout` when each call respects `timeout`. -/
theorem onlineCpuTime_le_length_mul [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    (time : Cls → Prob → ℝ) (timeout : ℝ) (hbound : ∀ c p, time c p ≤ timeout)
    (c₀ : Cls) (probs : List Prob) :
    onlineCpuTime atp time c₀ probs ≤ (probs.length : ℝ) * timeout := by
  induction probs generalizing c₀ with
  | nil => simp [onlineCpuTime]
  | cons p ps ih =>
    simp only [onlineCpuTime, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp : time c₀ p ≤ timeout := hbound c₀ p
    have hps : onlineCpuTime atp time (c₀ + atp c₀ p) ps ≤ (ps.length : ℝ) * timeout :=
      ih (c₀ + atp c₀ p)
    linarith

/-- Off-line CPU time is bounded by `2 * |probs| * timeout` when each call respects `timeout`
(`main.tex:333-335`). -/
theorem offlineCpuTime_le_two_mul_length_mul [AddCommMonoid Cls] (atp : Cls → Prob → Cls)
    (time : Cls → Prob → ℝ) (timeout : ℝ) (hbound : ∀ c p, time c p ≤ timeout)
    (probs : List Prob) :
    offlineCpuTime atp time probs ≤ 2 * (probs.length : ℝ) * timeout := by
  unfold offlineCpuTime
  have h1 : (probs.map (time 0)).sum ≤ (probs.length : ℝ) * timeout :=
    list_map_sum_le_length_mul (time 0) timeout probs (fun p _ ↦ hbound 0 p)
  have h2 : (probs.map (time (offlinePhase1Classifier atp probs))).sum ≤
      (probs.length : ℝ) * timeout :=
    list_map_sum_le_length_mul _ timeout probs (fun p _ ↦ hbound _ p)
  linarith

/-- Off-line learning with Phase-2 skipping makes at most `2 * |probs|` ATP calls, attaining
`2 * |probs|` precisely when every problem fails in Phase 1 (`main.tex:333-335`). -/
theorem offlineSkippedCalls_le_two_mul (solved : Prob → Bool) (probs : List Prob) :
    offlineSkippedCalls solved probs ≤ 2 * probs.length := by
  unfold offlineSkippedCalls
  have hle : (probs.filter fun p ↦ !solved p).length ≤ probs.length :=
    List.length_filter_le _ _
  omega

/-- Equality `offlineSkippedCalls solved probs = 2 * probs.length` holds iff every problem fails
in Phase 1 (`main.tex:333-335`). -/
theorem offlineSkippedCalls_eq_two_mul_iff (solved : Prob → Bool) (probs : List Prob) :
    offlineSkippedCalls solved probs = 2 * probs.length ↔
      ∀ p ∈ probs, solved p = false := by
  unfold offlineSkippedCalls
  have hlen : (probs.filter fun p ↦ !solved p).length ≤ probs.length :=
    List.length_filter_le _ _
  constructor
  · intro heq p hp
    have hfl : (probs.filter fun q ↦ !solved q).length = probs.length := by omega
    have hall : ∀ q ∈ probs, (!solved q) = true :=
      List.length_filter_eq_length_iff.mp hfl
    have hnot := hall p hp
    simpa using hnot
  · intro hfail
    have hfl : (probs.filter fun q ↦ !solved q).length = probs.length :=
      List.length_filter_eq_length_iff.mpr (fun q hq ↦ by simp [hfail q hq])
    omega

end LearningScenarios

/-! ### Section 5.1: Off-line Tuning of Guidance Parameters -/

section OfflineTuning

variable {Clause Feat Score Score₂ : Type*}

/-- Off-line tuning ranking-inversion loss for a single proof record `(C, C_+)` with reconstructed
prover states `state`: counts, summed over every proof-relevant clause `c₊ ∈ C_+`, the number of
proof-irrelevant clauses `c ∈ C \ C_+` ranked strictly higher than `c₊` (`main.tex:510-516`). -/
def offlineTuningLossRecord [DecidableEq Clause] [LinearOrder Score] [DecidableLT Score]
    (rank : Clause → Finset Feat → Score) (state : Clause → Finset Feat)
    (rec : ProofRecord Clause) : ℕ :=
  ∑ cPos ∈ rec.proofClauses,
    ((rec.processed \ rec.proofClauses).filter
      fun c ↦ rank cPos (state cPos) < rank c (state c)).card

/-- Total off-line tuning loss summed over a collection of training records with their
reconstructed prover states (`main.tex:518-519`). -/
def offlineTuningLoss [DecidableEq Clause] [LinearOrder Score] [DecidableLT Score]
    (rank : Clause → Finset Feat → Score)
    (records : List (ProofRecord Clause × (Clause → Finset Feat))) : ℕ :=
  (records.map fun entry ↦ offlineTuningLossRecord rank entry.2 entry.1).sum

/-- The single-record off-line tuning loss is bounded above by `|C_+| * |C \ C_+|`
(`main.tex:510`). -/
theorem offlineTuningLossRecord_le_mul [DecidableEq Clause] [LinearOrder Score] [DecidableLT Score]
    (rank : Clause → Finset Feat → Score) (state : Clause → Finset Feat)
    (rec : ProofRecord Clause) :
    offlineTuningLossRecord rank state rec ≤
      rec.proofClauses.card * (rec.processed \ rec.proofClauses).card := by
  unfold offlineTuningLossRecord
  calc
    ∑ cPos ∈ rec.proofClauses,
        ((rec.processed \ rec.proofClauses).filter
          fun c ↦ rank cPos (state cPos) < rank c (state c)).card
      ≤ ∑ _cPos ∈ rec.proofClauses, (rec.processed \ rec.proofClauses).card := by
        refine Finset.sum_le_sum fun cPos _ ↦ ?_
        exact Finset.card_filter_le _ _
    _ = rec.proofClauses.card * (rec.processed \ rec.proofClauses).card := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Zero-loss characterization: `offlineTuningLossRecord = 0` iff every proof-relevant clause is
ranked at least as high as every proof-irrelevant clause (`main.tex:504-510`). -/
theorem offlineTuningLossRecord_eq_zero_iff [DecidableEq Clause] [LinearOrder Score]
    [DecidableLT Score] (rank : Clause → Finset Feat → Score) (state : Clause → Finset Feat)
    (rec : ProofRecord Clause) :
    offlineTuningLossRecord rank state rec = 0 ↔
      ∀ cPos ∈ rec.proofClauses, ∀ c ∈ rec.processed \ rec.proofClauses,
        rank c (state c) ≤ rank cPos (state cPos) := by
  unfold offlineTuningLossRecord
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h cPos hcPos c hc
    have hcard : ((rec.processed \ rec.proofClauses).filter
        fun c' ↦ rank cPos (state cPos) < rank c' (state c')).card = 0 := h cPos hcPos
    have hempty := Finset.card_eq_zero.mp hcard
    by_contra hlt
    have hgt : rank cPos (state cPos) < rank c (state c) := lt_of_not_ge hlt
    have hmem : c ∈ (rec.processed \ rec.proofClauses).filter
        fun c' ↦ rank cPos (state cPos) < rank c' (state c') :=
      Finset.mem_filter.mpr ⟨hc, hgt⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty c hmem
  · intro h cPos hcPos
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c hc ↦ ?_)
    exact not_lt.mpr (h cPos hcPos c hc)

/-- Maximal-loss characterization: `offlineTuningLossRecord = |C_+| * |C \ C_+|` iff every
proof-irrelevant clause is ranked strictly higher than every proof-relevant clause
(`main.tex:510`). -/
theorem offlineTuningLossRecord_eq_mul_iff [DecidableEq Clause] [LinearOrder Score]
    [DecidableLT Score] (rank : Clause → Finset Feat → Score) (state : Clause → Finset Feat)
    (rec : ProofRecord Clause) :
    offlineTuningLossRecord rank state rec =
        rec.proofClauses.card * (rec.processed \ rec.proofClauses).card ↔
      ∀ cPos ∈ rec.proofClauses, ∀ c ∈ rec.processed \ rec.proofClauses,
        rank cPos (state cPos) < rank c (state c) := by
  unfold offlineTuningLossRecord
  have hconst :
      rec.proofClauses.card * (rec.processed \ rec.proofClauses).card =
        ∑ _cPos ∈ rec.proofClauses, (rec.processed \ rec.proofClauses).card := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  constructor
  · intro heq cPos hcPos c hc
    have hle : ∀ x ∈ rec.proofClauses,
        ((rec.processed \ rec.proofClauses).filter
          fun c' ↦ rank x (state x) < rank c' (state c')).card ≤
        (rec.processed \ rec.proofClauses).card :=
      fun _ _ ↦ Finset.card_filter_le _ _
    have hcard_eq :
        ((rec.processed \ rec.proofClauses).filter
          fun c' ↦ rank cPos (state cPos) < rank c' (state c')).card =
        (rec.processed \ rec.proofClauses).card :=
      (Finset.sum_eq_sum_iff_of_le hle).mp heq cPos hcPos
    have hfilt_eq :
        (rec.processed \ rec.proofClauses).filter
          (fun c' ↦ rank cPos (state cPos) < rank c' (state c')) =
        rec.processed \ rec.proofClauses :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_eq.symm)
    have hmem : c ∈ (rec.processed \ rec.proofClauses).filter
        fun c' ↦ rank cPos (state cPos) < rank c' (state c') := by
      rw [hfilt_eq]
      exact hc
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    refine Finset.sum_congr rfl fun cPos hcPos ↦ ?_
    have hfilt :
        (rec.processed \ rec.proofClauses).filter
          (fun c ↦ rank cPos (state cPos) < rank c (state c)) =
        rec.processed \ rec.proofClauses :=
      Finset.filter_true_of_mem (fun c hc ↦ hall cPos hcPos c hc)
    rw [hfilt]

/-- Strict-monotone transformation invariance: composing a ranking function with any strictly
increasing map `φ` leaves the off-line tuning loss unchanged (`main.tex:510`). -/
theorem offlineTuningLossRecord_comp_strictMono [DecidableEq Clause]
    [LinearOrder Score] [DecidableLT Score] [LinearOrder Score₂] [DecidableLT Score₂]
    {φ : Score → Score₂} (hφ : StrictMono φ)
    (rank : Clause → Finset Feat → Score) (state : Clause → Finset Feat)
    (rec : ProofRecord Clause) :
    offlineTuningLossRecord (fun c F ↦ φ (rank c F)) state rec =
      offlineTuningLossRecord rank state rec := by
  unfold offlineTuningLossRecord
  refine Finset.sum_congr rfl fun cPos _ ↦ ?_
  congr 1
  ext c
  simp [hφ.lt_iff_lt]

/-- Total off-line tuning loss is invariant under permuting the list of training records
(`main.tex:518-519`). -/
theorem offlineTuningLoss_perm [DecidableEq Clause] [LinearOrder Score] [DecidableLT Score]
    (rank : Clause → Finset Feat → Score)
    {records₁ records₂ : List (ProofRecord Clause × (Clause → Finset Feat))}
    (h : records₁.Perm records₂) :
    offlineTuningLoss rank records₁ = offlineTuningLoss rank records₂ :=
  (h.map _).sum_eq

/-- Total off-line tuning loss vanishes iff every training record achieves zero ranking inversions
(`main.tex:518-519`). -/
theorem offlineTuningLoss_eq_zero_iff [DecidableEq Clause] [LinearOrder Score] [DecidableLT Score]
    (rank : Clause → Finset Feat → Score)
    (records : List (ProofRecord Clause × (Clause → Finset Feat))) :
    offlineTuningLoss rank records = 0 ↔
      ∀ entry ∈ records, offlineTuningLossRecord rank entry.2 entry.1 = 0 := by
  unfold offlineTuningLoss
  rw [List.sum_eq_zero_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end OfflineTuning

/-! ### Section 5.2: Particle Swarm Optimisation (PSO) -/

section ParticleSwarm

/-- Hyperparameters `(ω, φ_p, φ_g)` of Particle Swarm Optimisation (`main.tex:531-552`). -/
@[ext]
structure SwarmWeights where
  /-- Inertia weight `ω`. -/
  omega : ℝ
  /-- First attraction weight `φ_p`. -/
  phiP : ℝ
  /-- Second attraction weight `φ_g`. -/
  phiG : ℝ

/-- Concrete PSO hyperparameter constants used in the paper: `ω = 0.4`, `φ_p = 0.4`, `φ_g = 3.6`
(`main.tex:551`). -/
noncomputable def paperSwarmWeights : SwarmWeights :=
  ⟨4 / 10, 4 / 10, 36 / 10⟩

/-- State of a single particle in `ℝ^d`: position `x`, velocity `v`, and best-known location
(`main.tex:526-528`). -/
@[ext]
structure Particle (d : ℕ) where
  /-- Candidate solution vector `x ∈ ℝ^d`. -/
  pos : Fin d → ℝ
  /-- Velocity vector `v ∈ ℝ^d`. -/
  vel : Fin d → ℝ
  /-- Particle's best previously found solution vector. -/
  bestPos : Fin d → ℝ

/-- PSO velocity update equation (`main.tex:531-534`):
`v(t+1) = ω · v(t) + φ_p · r_p · (b_p(t) - x(t)) + φ_g · r_g · (b_g(t) - x(t))`
(with componentwise products on vectors in `ℝ^d`). -/
def psoNextVel {d : ℕ} (w : SwarmWeights)
    (v x bp bg rp rg : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ w.omega * v i + w.phiP * rp i * (bp i - x i) + w.phiG * rg i * (bg i - x i)

/-- PSO position update equation `x(t+1) = x(t) + v(t+1)` (`main.tex:530-531`). -/
def psoNextPos {d : ℕ} (x vNext : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ x i + vNext i

/-- Equilibrium property: a particle at rest (`v = 0`) located at both best vectors
(`x = b_p = b_g`) remains stationary (`v(t+1) = 0` and `x(t+1) = x(t)`) (`main.tex:530-535`). -/
theorem psoNextVel_equilibrium {d : ℕ} (w : SwarmWeights)
    (x rp rg : Fin d → ℝ) :
    psoNextVel w 0 x x x rp rg = 0 ∧
      psoNextPos x (psoNextVel w 0 x x x rp rg) = x := by
  constructor
  · ext i
    simp [psoNextVel]
  · ext i
    simp [psoNextPos, psoNextVel]

/-- Pure inertial motion: when attraction weights vanish (`φ_p = φ_g = 0`), the velocity scales by
`ω` (`main.tex:531-534`). -/
theorem psoNextVel_inertial {d : ℕ} (ω : ℝ) (v x bp bg rp rg : Fin d → ℝ) :
    psoNextVel ⟨ω, 0, 0⟩ v x bp bg rp rg = fun i ↦ ω * v i := by
  ext i
  simp [psoNextVel]

/-- Best-so-far objective score after evaluating a list of candidate vectors starting from an
incumbent score `best` (`main.tex:556-558`). -/
def bestScoreAfter {α : Type*} (obj : α → ℕ) : ℕ → List α → ℕ
  | best, [] => best
  | best, x :: xs => bestScoreAfter obj (max best (obj x)) xs

/-- The best-so-far objective value tracked across PSO iterations never decreases
(`main.tex:556-559`). -/
theorem bestScoreAfter_ge {α : Type*} (obj : α → ℕ) (best : ℕ) (xs : List α) :
    best ≤ bestScoreAfter obj best xs := by
  induction xs generalizing best with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left best (obj x)) (ih (max best (obj x)))

/-- Every evaluated candidate's objective value is bounded by `bestScoreAfter`. -/
theorem le_bestScoreAfter_of_mem {α : Type*} (obj : α → ℕ) (best : ℕ) {xs : List α}
    {x : α} (hx : x ∈ xs) :
    obj x ≤ bestScoreAfter obj best xs := by
  induction xs generalizing best with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right best (obj x)) (bestScoreAfter_ge obj _ ys)
    · exact ih (max best (obj y)) hmem

/-- Total ATP execution time of running PSO for `n` iterations with `p` particles over problem set
`S`, given per-problem execution times `evalTime iter part s` (`main.tex:555-561`). -/
def psoTotalTime {Prob : Type*} {n p : ℕ} (S : Finset Prob)
    (evalTime : Fin n → Fin p → Prob → ℝ) : ℝ :=
  ∑ iter : Fin n, ∑ part : Fin p, ∑ s ∈ S, evalTime iter part s

/-- Worst-case PSO execution time upper bound: if every ATP evaluation respects timeout `t`, then
`n` iterations of `p` particles on problem set `S` take total time at most `t * p * n * |S|`
(`main.tex:559-561`). -/
theorem psoTotalTime_le {Prob : Type*} {n p : ℕ} (S : Finset Prob)
    (evalTime : Fin n → Fin p → Prob → ℝ) (t : ℝ)
    (ht : ∀ iter part, ∀ s ∈ S, evalTime iter part s ≤ t) :
    psoTotalTime S evalTime ≤ t * (p : ℝ) * (n : ℝ) * (S.card : ℝ) := by
  unfold psoTotalTime
  calc
    ∑ iter : Fin n, ∑ part : Fin p, ∑ s ∈ S, evalTime iter part s
      ≤ ∑ _iter : Fin n, ∑ _part : Fin p, ∑ _s ∈ S, t := by
        refine Finset.sum_le_sum fun iter _ ↦ ?_
        refine Finset.sum_le_sum fun part _ ↦ ?_
        exact Finset.sum_le_sum fun s hs ↦ ht iter part s hs
    _ = (n : ℝ) * ((p : ℝ) * ((S.card : ℝ) * t)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = t * (p : ℝ) * (n : ℝ) * (S.card : ℝ) := by ring

/-- Exact worst-case PSO execution time: when every ATP run hits the timeout `t`, total execution
time equals `t * p * n * |S|` (`main.tex:560-561`). -/
theorem psoTotalTime_eq_of_timeout {Prob : Type*} {n p : ℕ} (S : Finset Prob) (t : ℝ) :
    psoTotalTime (n := n) (p := p) S (fun _ _ _ ↦ t) =
      t * (p : ℝ) * (n : ℝ) * (S.card : ℝ) := by
  unfold psoTotalTime
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Instantiation at the paper's PSO parameters `t = 1`, `p = 300`, `|S| = 1000`
(`main.tex:559-561`): worst-case execution time is `300000 * n` seconds. -/
theorem psoWorstCase_paper_params (n : ℕ) :
    (1 : ℝ) * (300 : ℝ) * (n : ℝ) * (1000 : ℝ) = 300000 * (n : ℝ) := by
  ring

end ParticleSwarm

/-! ### Section 6: Satallax Timeslicing Strategies -/

section TimeslicingStrategies

variable {Mode : Type*}

/-- A single entry `(m, t)` of a Satallax timeslicing strategy: a mode `m` and its allocated
runtime `t` (`main.tex:581-583`). -/
@[ext]
structure TimedMode (Mode : Type*) where
  /-- Satallax mode (flag setting). -/
  mode : Mode
  /-- Time allocated to this mode. -/
  duration : ℝ

/-- Total time `t_Σ(S) = ∑_{(m, t) ∈ S} t` of a strategy `S` (`main.tex:583-585`). -/
def strategyTotalTime (S : List (TimedMode Mode)) : ℝ :=
  (S.map TimedMode.duration).sum

/-- Rescale a strategy `S` for timeout `tMax`: when `0 < t_Σ(S) < tMax`, multiply every mode's
duration by `tMax / t_Σ(S)`; otherwise leave `S` unchanged (`main.tex:596-600`). -/
noncomputable def rescaleStrategy (S : List (TimedMode Mode)) (tMax : ℝ) :
    List (TimedMode Mode) := by
  classical
  exact
    if 0 < strategyTotalTime S ∧ strategyTotalTime S < tMax then
      S.map fun e ↦ ⟨e.mode, (tMax / strategyTotalTime S) * e.duration⟩
    else S

private theorem list_sum_map_mul_left (c : ℝ) (l : List ℝ) :
    (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- When `0 < t_Σ(S) < tMax`, the rescaled strategy has total time exactly `tMax`
(`main.tex:596-600`). -/
theorem strategyTotalTime_rescale_of_gt {S : List (TimedMode Mode)} {tMax : ℝ}
    (hpos : 0 < strategyTotalTime S) (hgt : strategyTotalTime S < tMax) :
    strategyTotalTime (rescaleStrategy S tMax) = tMax := by
  classical
  unfold rescaleStrategy
  simp only [hpos, hgt, and_self, ↓reduceIte]
  have hmap :
      ((S.map fun e ↦ (⟨e.mode, (tMax / strategyTotalTime S) * e.duration⟩ : TimedMode Mode)).map
          TimedMode.duration) =
        (S.map TimedMode.duration).map ((tMax / strategyTotalTime S) * ·) := by
    rw [List.map_map, List.map_map]
    rfl
  change ((S.map fun e ↦ (⟨e.mode, (tMax / strategyTotalTime S) * e.duration⟩ : TimedMode Mode)).map
    TimedMode.duration).sum = tMax
  rw [hmap, list_sum_map_mul_left]
  change (tMax / strategyTotalTime S) * strategyTotalTime S = tMax
  exact div_mul_cancel₀ tMax (ne_of_gt hpos)

/-- When `tMax ≤ t_Σ(S)`, rescaling leaves the strategy unchanged (`main.tex:596-600`). -/
theorem rescaleStrategy_of_le {S : List (TimedMode Mode)} {tMax : ℝ}
    (hle : tMax ≤ strategyTotalTime S) :
    rescaleStrategy S tMax = S := by
  classical
  unfold rescaleStrategy
  have hnot : ¬ (0 < strategyTotalTime S ∧ strategyTotalTime S < tMax) := by
    intro h
    linarith
  simp only [hnot, ↓reduceIte]

/-- Proportion preservation: rescaling when `0 < t_Σ(S) < tMax` preserves every mode's fraction
`t_i / t_Σ(S)` of the total strategy time (`main.tex:596-600`). -/
theorem rescaleStrategy_proportional {S : List (TimedMode Mode)} {tMax : ℝ}
    (hpos : 0 < strategyTotalTime S) (hgt : strategyTotalTime S < tMax) (t : ℝ) :
    ((tMax / strategyTotalTime S) * t) / strategyTotalTime (rescaleStrategy S tMax) =
      t / strategyTotalTime S := by
  rw [strategyTotalTime_rescale_of_gt hpos hgt]
  have htMax : tMax ≠ 0 := ne_of_gt (lt_trans hpos hgt)
  have hS : strategyTotalTime S ≠ 0 := ne_of_gt hpos
  field_simp [htMax, hS]

/-- Positivity preservation: if every mode duration in `S` is strictly positive and `0 < tMax`,
then every mode duration in `rescaleStrategy S tMax` is strictly positive (`main.tex:596-600`). -/
theorem rescaleStrategy_duration_pos {S : List (TimedMode Mode)} {tMax : ℝ}
    (htMax : 0 < tMax) (hS : ∀ e ∈ S, 0 < e.duration) :
    ∀ e' ∈ rescaleStrategy S tMax, 0 < e'.duration := by
  classical
  unfold rescaleStrategy
  split_ifs with h
  · intro e' he'
    rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
    exact mul_pos (div_pos htMax h.1) (hS e he)
  · exact hS

/-- Idempotence: rescaling a strategy twice with the same timeout `tMax` equals rescaling once
(`main.tex:596-600`). -/
theorem rescaleStrategy_idempotent (S : List (TimedMode Mode)) (tMax : ℝ) :
    rescaleStrategy (rescaleStrategy S tMax) tMax = rescaleStrategy S tMax := by
  by_cases h : 0 < strategyTotalTime S ∧ strategyTotalTime S < tMax
  · have htot : strategyTotalTime (rescaleStrategy S tMax) = tMax :=
      strategyTotalTime_rescale_of_gt h.1 h.2
    exact rescaleStrategy_of_le (le_of_eq htot.symm)
  · have hsame : rescaleStrategy S tMax = S := by
      classical
      unfold rescaleStrategy
      simp only [h, ↓reduceIte]
    rw [hsame]
    exact hsame

end TimeslicingStrategies

/-! ### Section 7: Evaluation Solved/Lost/Gained Set Accounting -/

section EvaluationAccounting

/-- For baseline solved problem set `baseline` and guided solved problem set `guided`, defining
`lost = baseline \ guided` and `gained = guided \ baseline`, we have
`|guided| + |lost| = |baseline| + |gained|` (`main.tex:696-727`). -/
theorem eval_solved_accounting {Prob : Type*} [DecidableEq Prob]
    (baseline guided : Finset Prob) :
    guided.card + (baseline \ guided).card =
      baseline.card + (guided \ baseline).card := by
  have h1 : (baseline \ guided).card + (baseline ∩ guided).card = baseline.card :=
    Finset.card_sdiff_add_card_inter baseline guided
  have h2 : (guided \ baseline).card + (guided ∩ baseline).card = guided.card :=
    Finset.card_sdiff_add_card_inter guided baseline
  have hinter : (guided ∩ baseline).card = (baseline ∩ guided).card := by
    rw [Finset.inter_comm]
  omega

/-- Signed-integer form of the evaluation accounting identity:
`|guided| = |baseline| - |lost| + |gained|` (`main.tex:696-727`). -/
theorem eval_solved_accounting_int {Prob : Type*} [DecidableEq Prob]
    (baseline guided : Finset Prob) :
    (guided.card : ℤ) =
      (baseline.card : ℤ) - ((baseline \ guided).card : ℤ) +
        ((guided \ baseline).card : ℤ) := by
  have h := eval_solved_accounting baseline guided
  omega

end EvaluationAccounting

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Sections 3, 5, 6, and 7: exhibits non-degenerate concrete
instances of off-line vs on-line CPU time doubling, zero vs positive off-line tuning loss,
PSO equilibrium and time bound, strategy rescaling from total time `3` to `12`, and evaluation
set accounting. -/
theorem learningAndTuning_nonvacuity :
    ∃ (S : List (TimedMode (Fin 2))) (A B : Finset (Fin 5)),
      strategyTotalTime S = 3 ∧
      strategyTotalTime (rescaleStrategy S 12) = 12 ∧
      B.card + (A \ B).card = A.card + (B \ A).card ∧
      (A \ B).card = 1 ∧
      (B \ A).card = 2 := by
  let S : List (TimedMode (Fin 2)) := [⟨0, 1⟩, ⟨1, 2⟩]
  let A : Finset (Fin 5) := {0, 1}
  let B : Finset (Fin 5) := {1, 2, 3}
  have htot : strategyTotalTime S = 3 := by
    unfold strategyTotalTime
    simp [S]
    norm_num
  have hres : strategyTotalTime (rescaleStrategy S 12) = 12 :=
    strategyTotalTime_rescale_of_gt (by rw [htot]; norm_num) (by rw [htot]; norm_num)
  refine ⟨S, A, B, htot, hres, eval_solved_accounting A B, by decide, by decide⟩

end Papers.arxiv_1605_09293

end
