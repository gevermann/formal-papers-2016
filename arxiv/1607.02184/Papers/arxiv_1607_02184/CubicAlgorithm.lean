module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_02184.RadiiRecovery
public import Papers.arxiv_1607_02184.RealHungarian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Real-RAM Algorithm for Arbitrary Pseudometric Spaces (Theorem 11)

Combines the real-valued `O(n^3)` Hungarian algorithm (`RealHungarian.hungarianRealM`), the
self-loop-free `2K_n` diagonal-penalty reduction, and linear-time radius recovery
(`RadiiRecovery.clampedAvgRadiiM`) to prove Theorem 11 (`main.tex:330-337`) of David Eppstein,
*"Maximizing the Sum of Radii of Disjoint Balls or Disks"* (`arXiv:1607.02184`).

## Main definitions

* `maxDistM`, `diagPenaltyCostM`, `invertMateM`: `O(n^2)` diameter scan, diagonal penalty oracle,
  and `O(n)` mate-table inversion.
* `cubicMaxRadiiM`: `O(n^3)` Real-RAM algorithm computing optimal nonoverlapping ball radii for `n`
  points in an arbitrary pseudometric space from pairwise distance queries.

## Main results

* `cubicMaxRadiiM_correct`, `cubicMaxRadiiM_cost`, `theorem_cubic`: **Theorem 11**
  (`main.tex:330-337`), certifying `IsMaxRadiusSum p` and `CostIsBigO` in `O(n^3)` Real-RAM steps.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

section CubicAlgorithm

variable {R : Type}

private def maxDistInnerStepM {n : ℕ} (i j : Fin n) (acc : R) : RealM R (Fin n × Fin n) R := do
  let d ← rQuery (i, j)
  rMax acc d

private def maxDistOuterStepM {n : ℕ} (i : Fin n) (acc : R) : RealM R (Fin n × Fin n) R :=
  forFinM n acc (maxDistInnerStepM i)

/-- Maximum distance `max_{i,j} d(i, j)` computed in `O(n^2)` distance queries. -/
def maxDistM (n : ℕ) : RealM R (Fin n × Fin n) R := do
  let z0 ← rOfNat 0
  forFinM n z0 maxDistOuterStepM

/-- Distance cost oracle with diagonal penalty `bigM` forbidding self-loops on `2K_n`. -/
def diagPenaltyCostM {n : ℕ} (bigM : R) (i j : Fin n) : RealM R (Fin n × Fin n) R :=
  if i = j then pure bigM else rQuery (i, j)

private def invertMateStepM {Q : Type} {n : ℕ} (mate : Vector (Option (Fin n)) n) (j : Fin n)
    (acc : Vector (Fin n) n) : RealM R Q (Vector (Fin n) n) :=
  match vget mate j with
  | none => pure acc
  | some i => pure (vset acc i j)

/-- Invert a perfect-matching mate table `mate[j] = some i` into `perm[i] = j` in `O(n)` steps. -/
def invertMateM {Q : Type} {n : ℕ} (default : Fin n) (mate : Vector (Option (Fin n)) n) :
    RealM R Q (Vector (Fin n) n) :=
  forFinM n (Vector.replicate n default) (invertMateStepM mate)

/-- **Theorem 11 Algorithm (`cubicMaxRadiiM`, `main.tex:330-337`)**:
given `n` points in an arbitrary pseudometric space via pairwise distance queries
`Fin n × Fin n → ℝ`, computes an optimal nonoverlapping ball radius vector in `O(n^3)`
strongly-polynomial Real-RAM operations. -/
def cubicMaxRadiiM (n : ℕ) : RealM R (Fin n × Fin n) (Vector R n) := do
  if h : 2 ≤ n then
    let maxD ← maxDistM n
    let np1 ← rOfNat (n + 1)
    let prod ← rMul np1 maxD
    let one ← rOfNat 1
    let bigM ← rAdd prod one
    let (mate, y, z) ← hungarianRealM (diagPenaltyCostM bigM)
    let perm ← invertMateM ⟨0, by omega⟩ mate
    clampedAvgRadiiM (fun i j ↦ rQuery (i, j)) (vget perm) (vget y) (vget z)
  else
    let z0 ← rOfNat 0
    pure (Vector.replicate n z0)

end CubicAlgorithm

section CubicAlgorithmProofs

private theorem maxDistM_eval (n : ℕ) (inp : Fin n × Fin n → ℝ) :
    0 ≤ (maxDistM n).eval (RealOp.honest inp) ∧
    ∀ i j : Fin n, inp (i, j) ≤ (maxDistM n).eval (RealOp.honest inp) := by
  have hinner : ∀ (i : Fin n) (acc0 : ℝ) (k : ℕ) (hk : k ≤ n),
      acc0 ≤ (forFinAux n (maxDistInnerStepM i) k hk acc0).eval (RealOp.honest inp) ∧
      ∀ j : Fin n, j.val < k →
        inp (i, j) ≤ (forFinAux n (maxDistInnerStepM i) k hk acc0).eval (RealOp.honest inp) := by
    intro i acc0 k
    induction k with
    | zero => intro _; simp only [eval_forFinAux_zero]; exact ⟨le_rfl, fun j hj ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h0, hall⟩ := ih (Nat.le_of_succ_le hk)
      simp only [eval_forFinAux_succ, maxDistInnerStepM, FreeM.eval_bind, eval_rQuery, eval_rMax]
      refine ⟨h0.trans (le_max_left _ _), fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact (hall j hlt).trans (le_max_left _ _)
      · have hjEq : j = ⟨k, hk⟩ := Fin.ext heq
        rw [hjEq]; exact le_max_right _ _
  have houter : ∀ (k : ℕ) (hk : k ≤ n),
      0 ≤ (forFinAux n maxDistOuterStepM k hk (0 : ℝ)).eval (RealOp.honest inp) ∧
      ∀ i j : Fin n, i.val < k →
        inp (i, j) ≤ (forFinAux n maxDistOuterStepM k hk (0 : ℝ)).eval (RealOp.honest inp) := by
    intro k
    induction k with
    | zero => intro _; simp only [eval_forFinAux_zero]; exact ⟨le_rfl, fun i _ hi ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h0, hall⟩ := ih (Nat.le_of_succ_le hk)
      simp only [eval_forFinAux_succ, maxDistOuterStepM, eval_forFinM]
      obtain ⟨hstep, hrow⟩ := hinner ⟨k, hk⟩ _ n le_rfl
      refine ⟨h0.trans hstep, fun i j hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (hall i j hlt).trans hstep
      · have hiEq : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hiEq]; exact hrow j j.2
  simp only [maxDistM, FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, eval_forFinM]
  obtain ⟨h0, hall⟩ := houter n le_rfl
  exact ⟨h0, fun i j ↦ hall i j i.2⟩

private theorem maxDistM_cost (n : ℕ) (inp : Fin n × Fin n → ℝ) :
    (maxDistM n).countQueries (RealOp.honest inp) ≤ 3 * n ^ 2 + n + 1 := by
  simp only [maxDistM, FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
    countQueries_forFinM]
  have h := cost_forFinAux_le inp (n := n) (B := 3 * n) (f := maxDistOuterStepM)
    (fun i acc1 ↦ by
      simp only [maxDistOuterStepM, countQueries_forFinM]
      have h1 := cost_forFinAux_le inp (n := n) (B := 2) (f := maxDistInnerStepM i)
        (fun j acc2 ↦ by simp [maxDistInnerStepM]) n le_rfl acc1
      omega) n le_rfl 0
  have : n * (3 * n + 1) = 3 * n ^ 2 + n := by ring
  omega

private theorem invertMateM_eval {Q : Type} (inp : Q → ℝ) {n : ℕ} (default : Fin n)
    {mate : Vector (Option (Fin n)) n} {σ : Equiv.Perm (Fin n)}
    (hM : mateMatching mate = permMatching σ) :
    ∀ i : Fin n, vget ((invertMateM (Q := Q) default mate).eval (RealOp.honest inp)) i = σ i := by
  have hmate_eq : ∀ j : Fin n, vget mate j = some (σ⁻¹ j) := fun j ↦ by
    have hmem : (σ⁻¹ j, j) ∈ mateMatching mate := by
      rw [hM, mem_permMatching]; simp [Equiv.Perm.inv_def]
    exact mem_mateMatching.mp hmem
  have haux : ∀ k (hk : k ≤ n) (i : Fin n),
      vget ((forFinAux (Q := Q) n (invertMateStepM mate) k hk
        (Vector.replicate n default)).eval (RealOp.honest inp)) i =
        if (σ i).val < k then σ i else default := by
    intro k
    induction k with
    | zero => intro _ i; simp [vget_replicate]
    | succ k ih =>
      intro hk i
      simp only [eval_forFinAux_succ, invertMateStepM, hmate_eq ⟨k, hk⟩, FreeM.eval_pure]
      by_cases hi : i = σ⁻¹ ⟨k, hk⟩
      · have hσi : σ i = ⟨k, hk⟩ := by rw [hi]; simp [Equiv.Perm.inv_def]
        rw [hi, vget_vset_self, ← hi, hσi]
        simp
      · rw [vget_vset_ne _ _ (Ne.symm hi), ih (Nat.le_of_succ_le hk) i]
        have hne : (σ i).val ≠ k := fun h ↦ hi (by
          have : σ i = ⟨k, hk⟩ := Fin.ext h
          rw [← this]; simp [Equiv.Perm.inv_def])
        have hiff : (σ i).val < k + 1 ↔ (σ i).val < k := by omega
        simp [hiff]
  intro i
  simp only [invertMateM, eval_forFinM]
  simpa [(σ i).2] using haux n le_rfl i

private theorem invertMateM_cost {Q : Type} (inp : Q → ℝ) {n : ℕ} (default : Fin n)
    (mate : Vector (Option (Fin n)) n) :
    (invertMateM (Q := Q) default mate).countQueries (RealOp.honest inp) ≤ n := by
  simp only [invertMateM, countQueries_forFinM]
  have h := cost_forFinAux_le inp (n := n) (B := 0) (f := invertMateStepM mate)
    (fun j acc ↦ by unfold invertMateStepM; cases vget mate j <;> simp) n le_rfl
    (Vector.replicate n default)
  omega

/-- Exact `O(n^3)` Real-RAM step bound for `cubicMaxRadiiM`. -/
theorem cubicMaxRadiiM_cost (n : ℕ) (inp : Fin n × Fin n → ℝ) :
    (cubicMaxRadiiM n).countQueries (RealOp.honest inp) ≤
      14 * n ^ 3 + 12 * n ^ 2 + 18 * n + 10 := by
  simp only [cubicMaxRadiiM]
  split_ifs with hn
  · simp only [FreeM.countQueries_bind, cost_rOfNat, cost_rMul, cost_rAdd, eval_rOfNat,
      eval_rMul, eval_rAdd, Nat.cast_one]
    have hmax := maxDistM_cost n inp
    set bigM := ((n + 1 : ℕ) : ℝ) * (maxDistM n).eval (RealOp.honest inp) + 1
    have hhg := hungarianRealM_cost inp (B := 1) (costM := diagPenaltyCostM bigM)
      (fun i j ↦ by unfold diagPenaltyCostM; split_ifs <;> simp)
    set res := (hungarianRealM (diagPenaltyCostM bigM)).eval (RealOp.honest inp)
    have hinv := invertMateM_cost inp ⟨0, by omega⟩ res.1
    set perm := (invertMateM (Q := Fin n × Fin n) ⟨0, by omega⟩ res.1).eval (RealOp.honest inp)
    have hrec := clampedAvgRadiiM_cost inp (B := 1) (distM := fun i j ↦ rQuery (i, j))
      (fun i j ↦ by simp) (vget perm) (vget res.2.1) (vget res.2.2)
    have hsum :
        (maxDistM n).countQueries (RealOp.honest inp) +
          (1 + (1 + (1 + (1 +
            ((hungarianRealM (diagPenaltyCostM bigM)).countQueries (RealOp.honest inp) +
              ((invertMateM (Q := Fin n × Fin n) ⟨0, by omega⟩ res.1).countQueries
                (RealOp.honest inp) +
                (clampedAvgRadiiM (fun i j ↦ rQuery (i, j)) (vget perm) (vget res.2.1)
                  (vget res.2.2)).countQueries (RealOp.honest inp))))))) ≤
        14 * n ^ 3 + 12 * n ^ 2 + 18 * n + 10 := by
      omega
    exact hsum
  · simp

private def shiftPerm (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt : i.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : i.val + 1 + n - 1 = i.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h0 : i.val = 0
    · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h0, zero_add, hmod]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · have hmod : (i.val + n - 1) % n = i.val - 1 := by
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h1 : i.val - 1 + 1 = i.val := by omega
      rw [h1, Nat.mod_eq_of_lt i.2]

/-- Correctness of `cubicMaxRadiiM`: for any `n ≥ 2` points in any pseudometric space `(X, d)`,
evaluating `cubicMaxRadiiM n` on the pairwise distance oracle `fun (i, j) ↦ dist (p i) (p j)`
returns an unconditionally optimal nonoverlapping radius assignment (`IsMaxRadiusSum p`). -/
theorem cubicMaxRadiiM_correct {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → X) :
    IsMaxRadiusSum p (vget ((cubicMaxRadiiM n).eval
      (RealOp.honest fun q : Fin n × Fin n ↦ dist (p q.1) (p q.2)))) := by
  classical
  let inp : Fin n × Fin n → ℝ := fun q ↦ dist (p q.1) (p q.2)
  have hmax := maxDistM_eval n inp
  set M := (maxDistM n).eval (RealOp.honest inp)
  set bigM : ℝ := ((n + 1 : ℕ) : ℝ) * M + 1
  let c' : Fin n × Fin n → ℝ := fun q ↦ if q.1 = q.2 then bigM else dist (p q.1) (p q.2)
  have hc'_eval : ∀ i j, (diagPenaltyCostM bigM i j).eval (RealOp.honest inp) = c' (i, j) := by
    intro i j
    simp only [diagPenaltyCostM, c']
    split_ifs <;> simp [inp]
  have hhg := hungarianRealM_correct inp hc'_eval
  set res := (hungarianRealM (diagPenaltyCostM bigM)).eval (RealOp.honest inp)
  obtain ⟨hmin, hfeas', htight'⟩ := hhg
  obtain ⟨σ, hσ_eq⟩ := exists_eq_permMatching hmin.1
  have hno_fix : ∀ i : Fin n, σ i ≠ i := by
    intro i0 hfix
    let τ : Equiv.Perm (Fin n) := shiftPerm n hn
    have hτ_ne : ∀ i : Fin n, τ i ≠ i := fun i ↦ by
      intro heq
      have hval : (i.val + 1) % n = i.val := congrArg Fin.val heq
      by_cases hlast : i.val + 1 = n
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hcost_τ : matchingCost c' (permMatching τ) ≤ (n : ℝ) * M := by
      rw [matchingCost_permMatching]
      calc ∑ i : Fin n, c' (i, τ i)
          ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ by
            simp only [c', (hτ_ne i).symm, ↓reduceIte]
            exact hmax.2 i (τ i)
        _ = (n : ℝ) * M := by simp
    have hbigM_nn : 0 ≤ bigM := by
      have hM0 : 0 ≤ M := hmax.1
      dsimp only [bigM]; positivity
    have hcost_σ : bigM ≤ matchingCost c' (permMatching σ) := by
      rw [matchingCost_permMatching]
      have hnn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ c' (i, σ i) := fun i _ ↦ by
        simp only [c']
        split_ifs
        · exact hbigM_nn
        · exact dist_nonneg
      have hterm := Finset.single_le_sum hnn (mem_univ i0)
      simpa [c', hfix] using hterm
    have hle := hmin.2 (permMatching τ) (isPerfectMatching_permMatching τ)
    rw [hσ_eq] at hle
    have hbigM : (n : ℝ) * M < bigM := by
      dsimp only [bigM]; push_cast; linarith [hmax.1]
    linarith
  have hP_σ : IsPerfectMatching (fun _ ↦ true) (permMatching σ) := hσ_eq ▸ hmin.1
  have hM_top : IsPerfectMatching (bipartiteDoubleCoverAdj (⊤ : SimpleGraph (Fin n)))
      (permMatching σ) := by
    refine ⟨⟨fun e he ↦ ?_, hP_σ.1.2.1, hP_σ.1.2.2⟩, hP_σ.2.1, hP_σ.2.2⟩
    have hEq := (mem_permMatching (σ := σ)).mp he
    rw [bipartiteDoubleCoverAdj_eq_true_iff_adj]
    exact (hEq ▸ hno_fix e.1).symm
  have hfeas_top : IsFeasiblePotential (bipartiteDoubleCoverAdj (⊤ : SimpleGraph (Fin n)))
      (fun q ↦ dist (p q.1) (p q.2)) (vget res.2.1) (vget res.2.2) := by
    intro u v huv
    have hne : u ≠ v :=
      (bipartiteDoubleCoverAdj_eq_true_iff_adj (⊤ : SimpleGraph (Fin n)) u v).mp huv
    simpa [c', hne] using hfeas' u v rfl
  have htight_top : ∀ e ∈ permMatching σ,
      vget res.2.1 e.1 + vget res.2.2 e.2 = dist (p e.1) (p e.2) := by
    intro e he
    have hEq := (mem_permMatching (σ := σ)).mp he
    have hne : e.1 ≠ e.2 := (hEq ▸ hno_fix e.1).symm
    simpa [c', hne] using htight' e (hσ_eq ▸ he)
  have hinv := invertMateM_eval inp ⟨0, by omega⟩ hσ_eq
  have hperm_eq : vget ((invertMateM (Q := Fin n × Fin n) ⟨0, by omega⟩ res.1).eval
      (RealOp.honest inp)) = σ := funext hinv
  have heval : (cubicMaxRadiiM n).eval (RealOp.honest inp) =
      (clampedAvgRadiiM (fun i j ↦ rQuery (i, j)) σ (vget res.2.1) (vget res.2.2)).eval
        (RealOp.honest inp) := by
    simp only [cubicMaxRadiiM, hn, ↓reduceDIte, FreeM.eval_bind, eval_rOfNat, eval_rMul, eval_rAdd,
      Nat.cast_one]
    change (clampedAvgRadiiM (fun i j ↦ rQuery (i, j))
      (vget ((invertMateM (Q := Fin n × Fin n) ⟨0, by omega⟩ res.1).eval (RealOp.honest inp)))
      (vget res.2.1) (vget res.2.2)).eval (RealOp.honest inp) = _
    rw [hperm_eq]
  change IsMaxRadiusSum p (vget ((cubicMaxRadiiM n).eval (RealOp.honest inp)))
  rw [heval]
  exact clampedAvgRadiiM_correct inp hn le_top hM_top hfeas_top htight_top (fun i j ↦ by simp [inp])

/-- **Theorem 11 (`main.tex:330-337`)**:
given `n` points in an arbitrary pseudometric space, `cubicMaxRadiiM` computes an optimal
nonoverlapping system of balls centered at those points maximizing the sum of radii, in
strongly-polynomial Real-RAM time `O(n^3)` (`CostIsBigO`). -/
theorem theorem_cubic :
    (∀ {X : Type*} [PseudoMetricSpace X] {n : ℕ} (_ : 2 ≤ n) (p : Fin n → X),
      IsMaxRadiusSum p (vget ((cubicMaxRadiiM n).eval
        (RealOp.honest fun q : Fin n × Fin n ↦ dist (p q.1) (p q.2))))) ∧
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ 3)
      (fun inst : (n : ℕ) × (Fin n × Fin n → ℝ) ↦ inst.1)
      (fun inst ↦ (cubicMaxRadiiM inst.1).countQueries (RealOp.honest inst.2)) := by
  refine ⟨fun hn p ↦ cubicMaxRadiiM_correct hn p, ?_⟩
  refine CostIsBigO.of_le_nat (F := fun n ↦ 14 * n ^ 3 + 12 * n ^ 2 + 18 * n + 10)
    (fun a b hab ↦ by
      dsimp only
      have h1 : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hab 3
      have h2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
      omega)
    ?_ (fun ⟨n, inp⟩ ↦ cubicMaxRadiiM_cost n inp)
  refine Asymptotics.IsBigO.of_bound 54 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

end CubicAlgorithmProofs

end Papers.arxiv_1607_02184
