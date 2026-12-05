module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Aborot, Henry Adorna, Jhoirene
   Clemente, "On Self-Reducibility and Reoptimization of Closest Substring Problem",
   arXiv:1603.02457, https://arxiv.org/abs/1603.02457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1603_02457.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Greedy Alignment Algorithms (`BEST-ALIGN`, `K-BEST-ALIGN`) and Example 1

This module formalizes Sections 4.1–4.2 (`main.tex:260–373`) of Aborot, Adorna, and Clemente,
*"On Self-Reducibility and Reoptimization of Closest Substring Problem"* (`arXiv:1603.02457`).

## Main definitions

* `Papers.arxiv_1603_02457.bestAlign`: Algorithm 2 (`BEST-ALIGN`, `main.tex:266–284`),
  extending a solution `SOL` of `S` by aligning the closest substring of `S_{t+1}` to
  `consensus(SOL)`.
* `Papers.arxiv_1603_02457.kBestAlign`: Algorithm 3 (`K-BEST-ALIGN`, `main.tex:345–364`),
  extending `SOL` to `k` additional sequences `{S_{t+1}, ..., S_{t+k}}`.
* `Papers.arxiv_1603_02457.example1Orig`, `Papers.arxiv_1603_02457.example1S5`:
  the exact `5`-sequence binary instance from Example 1 (`ex:1`, `main.tex:291–306`).

## Main results

* `Papers.arxiv_1603_02457.bestAlign_cost_le_opt_add_dist` and
  `Papers.arxiv_1603_02457.bestAlign_cost_le_opt_add_patLen`: additive error bounds
  `cost(SOL') ≤ cost(OPT') + d(v_opt, y_{t+1}) ≤ cost(OPT') + l` (`main.tex:328–329`).
* `Papers.arxiv_1603_02457.kBestAlign_cost_le_opt_add_contrib` and
  `Papers.arxiv_1603_02457.kBestAlign_cost_le_opt_add_mul`: generalized additive error bounds
  `cost(SOL') ≤ cost(OPT') + cost(Y) ≤ cost(OPT') + k * l` (`main.tex:369–371`).
* `Papers.arxiv_1603_02457.bestAlign_isOptimal_of_same_consensus` and
  `Papers.arxiv_1603_02457.kBestAlign_isOptimal_of_same_consensus`: exact optimality when
  `v_opt` remains an optimal pattern for the modified instance (`main.tex:368`).
* `Papers.arxiv_1603_02457.example1_summary`: complete verification of Example 1
  (`cost(OPT) = 0`, `cost(SOL') = 4`, `cost(OPT') = 1`, `main.tex:291–306`) and its reverse
  restriction (`main.tex:433`).
* `Papers.arxiv_1603_02457.bestAlign_cost_strict_lt_add_dist`: counterexample showing that the
  cost bound in `main.tex:326` is in general a strict inequality when consensus shifts.
-/

public section

namespace Papers.arxiv_1603_02457

/-! ### Algorithm 2: `BEST-ALIGN` (`main.tex:266–284`) -/

/-- Algorithm 2 (`BEST-ALIGN`, `main.tex:266–284`): given a solution `sol` of `I` and a new
sequence `sNew`, compute `v_sol = consensus(sol)`, find a closest length-`l` substring `y_{t+1}`
in `sNew`, and return `SOL' = (y_1, ..., y_t, y_{t+1})`. -/
noncomputable def bestAlign {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) (sNew : Fin I.seqLen → α) :
    CSPSolution (I.addSeq sNew) :=
  Fin.snoc sol (bestAlignPos sNew I.patLen_le (consensus (I.occ sol)))

/-- Operation count model for `BEST-ALIGN`: comparing `v_sol` of length `l` against each of the
`n - l + 1` substrings of `sNew` takes `l * (n - l + 1) ≤ l * (n + 1)` character comparisons
(`O(ln)`, `main.tex:330`). -/
@[expose] def bestAlignOps (n l : ℕ) : ℕ := l * numSubstrings n l

/-- `BEST-ALIGN` runs in `O(l * n)` character comparisons (`main.tex:330`). -/
theorem bestAlignOps_le (n l : ℕ) : bestAlignOps n l ≤ l * (n + 1) := by
  unfold bestAlignOps
  exact Nat.mul_le_mul_left l (numSubstrings_le_succ n l)

/-- Total Hamming distance of `bestAlign I sol sNew` with respect to `v_sol = consensus(sol)`
equals `cspCost I sol + bestAlignDist sNew _ v_sol`. -/
theorem totalHammingDist_bestAlign {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) (sNew : Fin I.seqLen → α) :
    totalHammingDist (I.addSeq sNew) (consensus (I.occ sol)) (bestAlign I sol sNew) =
      cspCost I sol + bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) := by
  rw [totalHammingDist_eq_sum, cspCost_eq_totalHammingDist_consensus, totalHammingDist_eq_sum,
    bestAlignDist_eq_hammingDist]
  simp_rw [CSPInstance.occ_apply]
  change ∑ i : Fin (I.numSeqs + 1),
      hammingDist (consensus (I.occ sol))
        (substringAt ((I.addSeq sNew).seqs i) I.patLen_le (bestAlign I sol sNew i)) = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CSPInstance.addSeq_seqs_castSucc]
    unfold bestAlign
    have h2 := Fin.snoc_castSucc (α := fun _ ↦ Fin (numSubstrings I.seqLen I.patLen))
      (bestAlignPos sNew I.patLen_le (consensus (I.occ sol))) sol i
    exact congrArg (fun p ↦ hammingDist _ (substringAt (I.seqs i) I.patLen_le p)) h2
  · rw [CSPInstance.addSeq_seqs_last]
    unfold bestAlign
    have h2 := Fin.snoc_last (α := fun _ ↦ Fin (numSubstrings I.seqLen I.patLen))
      (bestAlignPos sNew I.patLen_le (consensus (I.occ sol))) sol
    exact congrArg (fun p ↦ hammingDist _ (substringAt sNew I.patLen_le p)) h2

/-- Upper bound on the cost of `BEST-ALIGN`:
`cost(SOL') ≤ cost(SOL) + d(v_sol, y_{t+1})`. -/
theorem bestAlign_cost_le_add_dist {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) (sNew : Fin I.seqLen → α) :
    cspCost (I.addSeq sNew) (bestAlign I sol sNew) ≤
      cspCost I sol + bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) := by
  calc cspCost (I.addSeq sNew) (bestAlign I sol sNew)
      ≤ totalHammingDist (I.addSeq sNew) (consensus (I.occ sol)) (bestAlign I sol sNew) :=
        cspCost_le_totalHammingDist _ _ _
    _ = cspCost I sol + bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) :=
        totalHammingDist_bestAlign I sol sNew

/-- Additive approximation bound for `BEST-ALIGN` (`main.tex:328`):
`cost(SOL') ≤ cost(OPT') + d(v_opt, y_{t+1})`. -/
theorem bestAlign_cost_le_opt_add_dist {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) (sNew : Fin I.seqLen → α)
    (hopt : IsOptimalSolution I sol) :
    cspCost (I.addSeq sNew) (bestAlign I sol sNew) ≤
      cspOptCost (I.addSeq sNew) + bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) := by
  have h1 := bestAlign_cost_le_add_dist I sol sNew
  have h2 : cspCost I sol = cspOptCost I := (isOptimalSolution_iff I sol).mp hopt
  have h3 := cspOptCost_le_addSeq I sNew
  omega

/-- Worst-case additive bound for `BEST-ALIGN` (`main.tex:329`):
`cost(SOL') ≤ cost(OPT') + l`. -/
theorem bestAlign_cost_le_opt_add_patLen {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) (sNew : Fin I.seqLen → α)
    (hopt : IsOptimalSolution I sol) :
    cspCost (I.addSeq sNew) (bestAlign I sol sNew) ≤
      cspOptCost (I.addSeq sNew) + I.patLen := by
  have h1 := bestAlign_cost_le_opt_add_dist I sol sNew hopt
  have h2 := bestAlignDist_le_patLen sNew I.patLen_le (consensus (I.occ sol))
  omega

/-- Optimality of `BEST-ALIGN` when `v_opt` remains an optimal pattern for `S'` (`main.tex:368`).
-/
theorem bestAlign_isOptimal_of_same_consensus {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) (sNew : Fin I.seqLen → α)
    (hopt : IsOptimalSolution I sol)
    (hsame : IsOptimalPattern (I.addSeq sNew) (consensus (I.occ sol))) :
    IsOptimalSolution (I.addSeq sNew) (bestAlign I sol sNew) := by
  rw [isOptimalSolution_iff]
  have hvopt : IsOptimalPattern I (consensus (I.occ sol)) :=
    isOptimalPattern_consensus_of_isOptimalSolution hopt
  have hle : cspCost (I.addSeq sNew) (bestAlign I sol sNew) ≤ cspOptCost (I.addSeq sNew) := by
    calc cspCost (I.addSeq sNew) (bestAlign I sol sNew)
        ≤ cspCost I sol + bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) :=
          bestAlign_cost_le_add_dist I sol sNew
      _ = patternCost I (consensus (I.occ sol)) +
            bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) := by
          have hc : cspCost I sol = cspOptCost I := (isOptimalSolution_iff I sol).mp hopt
          have hp : patternCost I (consensus (I.occ sol)) = cspOptCost I :=
            (isOptimalPattern_iff I _).mp hvopt
          omega
      _ = patternCost (I.addSeq sNew) (consensus (I.occ sol)) :=
          (patternCost_addSeq I sNew (consensus (I.occ sol))).symm
      _ = cspOptCost (I.addSeq sNew) := (isOptimalPattern_iff _ _).mp hsame
  exact le_antisymm hle (cspOptCost_le_cspCost _ _)

/-! ### Algorithm 3: `K-BEST-ALIGN` (`main.tex:345–364`) -/

/-- Algorithm 3 (`K-BEST-ALIGN`, `main.tex:345–364`): given a solution `sol` of `I` and `k`
additional sequences `extra`, align each `extra j` to `v_sol = consensus(sol)` and append the
resulting `k` substring positions to `sol`. -/
noncomputable def kBestAlign {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) : CSPSolution (I.addKSeqs extra) :=
  Fin.append sol (fun j ↦ bestAlignPos (extra j) I.patLen_le (consensus (I.occ sol)))

/-- On the original `I.numSeqs` sequences, `kBestAlign` preserves the given positions `sol`. -/
theorem kBestAlign_castAdd {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (i : Fin I.numSeqs) :
    kBestAlign I sol extra (Fin.castAdd k i) = sol i :=
  Fin.append_left sol _ i

/-- On the `k` added sequences, `kBestAlign` aligns each `extra j` to `consensus (I.occ sol)`. -/
theorem kBestAlign_natAdd {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (j : Fin k) :
    kBestAlign I sol extra (Fin.natAdd I.numSeqs j) =
      bestAlignPos (extra j) I.patLen_le (consensus (I.occ sol)) :=
  Fin.append_right sol _ j

/-- Total alignment contribution `cost(Y) = ∑_{j=1}^k d(v_sol, y_{t+j})` of the `k` added
sequences (`main.tex:367`). -/
noncomputable def kBestAlignContrib {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) : ℕ :=
  ∑ j : Fin k, bestAlignDist (extra j) I.patLen_le (consensus (I.occ sol))

/-- Operation count model for `K-BEST-ALIGN` (`O(kln)`, `main.tex:372`). -/
@[expose] def kBestAlignOps (k n l : ℕ) : ℕ := k * bestAlignOps n l

/-- `K-BEST-ALIGN` runs in `O(k * l * n)` character comparisons (`main.tex:372`). -/
theorem kBestAlignOps_le (k n l : ℕ) : kBestAlignOps k n l ≤ k * l * (n + 1) := by
  unfold kBestAlignOps
  calc k * bestAlignOps n l
      ≤ k * (l * (n + 1)) := Nat.mul_le_mul_left k (bestAlignOps_le n l)
    _ = k * l * (n + 1) := (Nat.mul_assoc k l (n + 1)).symm

/-- Total Hamming distance of `kBestAlign I sol extra` with respect to `v_sol = consensus(sol)`
equals `cspCost I sol + kBestAlignContrib I sol extra`. -/
theorem totalHammingDist_kBestAlign {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) :
    totalHammingDist (I.addKSeqs extra) (consensus (I.occ sol)) (kBestAlign I sol extra) =
      cspCost I sol + kBestAlignContrib I sol extra := by
  rw [totalHammingDist_eq_sum, cspCost_eq_totalHammingDist_consensus, totalHammingDist_eq_sum]
  simp_rw [CSPInstance.occ_apply]
  change ∑ i : Fin (I.numSeqs + k),
      hammingDist (consensus (I.occ sol))
        (substringAt ((I.addKSeqs extra).seqs i) I.patLen_le (kBestAlign I sol extra i)) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CSPInstance.addKSeqs_seqs_castAdd, kBestAlign_castAdd]
    rfl
  · unfold kBestAlignContrib
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bestAlignDist_eq_hammingDist, CSPInstance.addKSeqs_seqs_natAdd, kBestAlign_natAdd]
    rfl

/-- Upper bound on the cost of `K-BEST-ALIGN`:
`cost(SOL') ≤ cost(SOL) + cost(Y)`. -/
theorem kBestAlign_cost_le_add_contrib {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) :
    cspCost (I.addKSeqs extra) (kBestAlign I sol extra) ≤
      cspCost I sol + kBestAlignContrib I sol extra := by
  calc cspCost (I.addKSeqs extra) (kBestAlign I sol extra)
      ≤ totalHammingDist (I.addKSeqs extra) (consensus (I.occ sol)) (kBestAlign I sol extra) :=
        cspCost_le_totalHammingDist _ _ _
    _ = cspCost I sol + kBestAlignContrib I sol extra :=
        totalHammingDist_kBestAlign I sol extra

/-- Additive approximation bound for `K-BEST-ALIGN` (`main.tex:369`):
`cost(SOL') ≤ cost(OPT') + cost(Y)`. -/
theorem kBestAlign_cost_le_opt_add_contrib {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (hopt : IsOptimalSolution I sol) :
    cspCost (I.addKSeqs extra) (kBestAlign I sol extra) ≤
      cspOptCost (I.addKSeqs extra) + kBestAlignContrib I sol extra := by
  have h1 := kBestAlign_cost_le_add_contrib I sol extra
  have h2 : cspCost I sol = cspOptCost I := (isOptimalSolution_iff I sol).mp hopt
  have h3 := cspOptCost_le_addKSeqs I extra
  omega

/-- Worst-case additive bound for `K-BEST-ALIGN` (`main.tex:371`):
`cost(SOL') ≤ cost(OPT') + k * l`. -/
theorem kBestAlign_cost_le_opt_add_mul {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (hopt : IsOptimalSolution I sol) :
    cspCost (I.addKSeqs extra) (kBestAlign I sol extra) ≤
      cspOptCost (I.addKSeqs extra) + k * I.patLen := by
  have h1 := kBestAlign_cost_le_opt_add_contrib I sol extra hopt
  have h2 : kBestAlignContrib I sol extra ≤ k * I.patLen := by
    unfold kBestAlignContrib
    calc ∑ j : Fin k, bestAlignDist (extra j) I.patLen_le (consensus (I.occ sol))
        ≤ ∑ _j : Fin k, I.patLen :=
          Finset.sum_le_sum fun j _ ↦ bestAlignDist_le_patLen _ _ _
      _ = k * I.patLen := by simp
  omega

/-- Optimality of `K-BEST-ALIGN` when `v_opt` remains an optimal pattern for `S'`
(`main.tex:368`). -/
theorem kBestAlign_isOptimal_of_same_consensus
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α)
    (hopt : IsOptimalSolution I sol)
    (hsame : IsOptimalPattern (I.addKSeqs extra) (consensus (I.occ sol))) :
    IsOptimalSolution (I.addKSeqs extra) (kBestAlign I sol extra) := by
  rw [isOptimalSolution_iff]
  have hvopt : IsOptimalPattern I (consensus (I.occ sol)) :=
    isOptimalPattern_consensus_of_isOptimalSolution hopt
  have hle : cspCost (I.addKSeqs extra) (kBestAlign I sol extra) ≤
      cspOptCost (I.addKSeqs extra) := by
    calc cspCost (I.addKSeqs extra) (kBestAlign I sol extra)
        ≤ cspCost I sol + kBestAlignContrib I sol extra :=
          kBestAlign_cost_le_add_contrib I sol extra
      _ = patternCost I (consensus (I.occ sol)) + kBestAlignContrib I sol extra := by
          have hc : cspCost I sol = cspOptCost I := (isOptimalSolution_iff I sol).mp hopt
          have hp : patternCost I (consensus (I.occ sol)) = cspOptCost I :=
            (isOptimalPattern_iff I _).mp hvopt
          omega
      _ = patternCost (I.addKSeqs extra) (consensus (I.occ sol)) :=
          (patternCost_addKSeqs I extra (consensus (I.occ sol))).symm
      _ = cspOptCost (I.addKSeqs extra) := (isOptimalPattern_iff _ _).mp hsame
  exact le_antisymm hle (cspOptCost_le_cspCost _ _)

/-! ### Example 1 (`ex:1`, `main.tex:291–306`) -/

/-- Original `4`-sequence instance `S = {S₁, S₂, S₃, S₄}` of Example 1 (`main.tex:291–299`) over
alphabet `Fin 2` (`0 = A`, `1 = B`), with `n = 8` and `l = 4`:
* `S₁ = AAAABBBB`
* `S₂ = BBBBAAAA`
* `S₃ = AAAABBBA`
* `S₄ = BBBBAAAA` -/
@[expose] def example1Orig : CSPInstance (Fin 2) where
  numSeqs := 4
  seqLen := 8
  patLen := 4
  patLen_le := by decide
  seqs i j :=
    match i.1 with
    | 0 => if j.1 < 4 then 0 else 1
    | 1 => if j.1 < 4 then 1 else 0
    | 2 => if j.1 < 4 then 0 else if j.1 < 7 then 1 else 0
    | _ => if j.1 < 4 then 1 else 0

/-- Additional sequence `S₅ = BBBBBBBB` of Example 1 (`main.tex:301`). -/
@[expose] def example1S5 : Fin example1Orig.seqLen → Fin 2 := fun _ ↦ 1

/-- Optimal solution `OPT` of `example1Orig` selecting `AAAA` from each of `S₁, S₂, S₃, S₄`. -/
@[expose] def example1OptSol : CSPSolution example1Orig :=
  fun i ↦ match i.1 with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨4, by decide⟩

/-- Pattern `AAAA` (`0000`). -/
@[expose] def patAAAA : Fin example1Orig.patLen → Fin 2 := fun _ ↦ 0

/-- Pattern `BBBB` (`1111`). -/
@[expose] def patBBBB : Fin example1Orig.patLen → Fin 2 := fun _ ↦ 1

private theorem example1OptSol_occ (i : Fin example1Orig.numSeqs) :
    example1Orig.occ example1OptSol i = patAAAA := by
  funext j
  have hi : i.1 < 4 := i.2
  have hj : j.1 < 4 := j.2
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have hiv4 : iv < 4 := hi
  have hjv4 : jv < 4 := hj
  match iv, hiv4, jv, hjv4 with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl

/-- The consensus of `example1OptSol` is uniquely `AAAA`. -/
theorem example1OptSol_consensus :
    consensus (example1Orig.occ example1OptSol) = patAAAA := by
  funext j
  have hcount0 : colCount (example1Orig.occ example1OptSol) j 0 = 4 := by
    rw [colCount_eq_card]
    have h : (Finset.univ.filter fun i : Fin example1Orig.numSeqs ↦
        example1Orig.occ example1OptSol i j = 0) = Finset.univ := by
      ext i
      simp [example1OptSol_occ, patAAAA]
    rw [h]
    decide
  have hcount1 : colCount (example1Orig.occ example1OptSol) j 1 = 0 := by
    rw [colCount_eq_card]
    have h : (Finset.univ.filter fun i : Fin example1Orig.numSeqs ↦
        example1Orig.occ example1OptSol i j = 1) = ∅ := by
      ext i
      simp [example1OptSol_occ, patAAAA]
    rw [h]
    rfl
  have hge := colCount_le_consensus (example1Orig.occ example1OptSol) j 0
  have hfin : consensus (example1Orig.occ example1OptSol) j = 0 ∨
      consensus (example1Orig.occ example1OptSol) j = 1 := by
    generalize consensus (example1Orig.occ example1OptSol) j = c
    fin_cases c <;> simp
  rcases hfin with h0 | h1
  · exact h0
  · rw [h1, hcount1, hcount0] at hge
    omega

/-- In Example 1, `example1OptSol` (with consensus `AAAA`) is optimal for `S` with cost `0`. -/
theorem example1_orig_opt :
    cspCost example1Orig example1OptSol = 0 ∧
    cspOptCost example1Orig = 0 ∧
    IsOptimalSolution example1Orig example1OptSol ∧
    IsOptimalPattern example1Orig patAAAA := by
  have hc : cspCost example1Orig example1OptSol = 0 := by
    rw [cspCost_eq_totalHammingDist_consensus, totalHammingDist_eq_sum, example1OptSol_consensus]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [example1OptSol_occ, hammingDist_self]
  have hopt0 : cspOptCost example1Orig = 0 := by
    have hle := cspOptCost_le_cspCost example1Orig example1OptSol
    omega
  have hisOpt : IsOptimalSolution example1Orig example1OptSol :=
    (isOptimalSolution_iff _ _).mpr (hc.trans hopt0.symm)
  have hpat := isOptimalPattern_consensus_of_isOptimalSolution hisOpt
  rw [example1OptSol_consensus] at hpat
  exact ⟨hc, hopt0, hisOpt, hpat⟩

/-- In Example 1, `BEST-ALIGN(OPT, S₅)` produces a solution `SOL'` with `cost(SOL') = 4`
(`main.tex:305`). -/
theorem example1_bestAlign_cost :
    cspCost (example1Orig.addSeq example1S5)
      (bestAlign example1Orig example1OptSol example1S5) = 4 := by
  let I' := example1Orig.addSeq example1S5
  let sol' := bestAlign example1Orig example1OptSol example1S5
  have hocc_lt : ∀ i : Fin 4, I'.occ sol' i.castSucc = patAAAA := by
    intro i
    have h := example1OptSol_occ i
    funext j
    have hseq : I'.seqs i.castSucc = example1Orig.seqs i :=
      Fin.snoc_castSucc (α := fun _ ↦ Fin example1Orig.seqLen → Fin 2) example1S5
        example1Orig.seqs i
    have hpos : sol' i.castSucc = example1OptSol i :=
      Fin.snoc_castSucc
        (α := fun _ ↦ Fin (numSubstrings example1Orig.seqLen example1Orig.patLen))
        (bestAlignPos example1S5 example1Orig.patLen_le
          (consensus (example1Orig.occ example1OptSol)))
        example1OptSol i
    change substringAt (I'.seqs i.castSucc) I'.patLen_le (sol' i.castSucc) j = patAAAA j
    rw [hseq, hpos]
    exact congrFun h j
  have hocc_last : I'.occ sol' (Fin.last 4) = patBBBB := by
    funext j
    have hseq5 : I'.seqs (Fin.last 4) = example1S5 :=
      Fin.snoc_last (α := fun _ ↦ Fin example1Orig.seqLen → Fin 2) example1S5 example1Orig.seqs
    change substringAt (I'.seqs (Fin.last 4)) I'.patLen_le (sol' (Fin.last 4)) j = patBBBB j
    rw [hseq5]
    rfl
  have hcol0 : ∀ j : Fin I'.patLen, colCount (I'.occ sol') j 0 = 4 := by
    intro j
    rw [colCount_eq_card]
    change (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ sol' i j = 0).card = 4
    have hfilt : (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ sol' i j = 0) =
        Finset.univ.image Fin.castSucc := by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.castSucc_ne_last, and_false, exists_false, iff_false]
        have hl : I'.occ sol' (Fin.last 4) j = 1 := by
          rw [hocc_last]; rfl
        rw [hl]; decide
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        have hk : I'.occ sol' k.castSucc j = 0 := by
          rw [hocc_lt k]; rfl
        exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ hk⟩
    rw [hfilt, Finset.card_image_of_injective _ (Fin.castSucc_injective 4)]
    decide
  have hcol1 : ∀ j : Fin I'.patLen, colCount (I'.occ sol') j 1 = 1 := by
    intro j
    rw [colCount_eq_card]
    change (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ sol' i j = 1).card = 1
    have hfilt : (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ sol' i j = 1) =
        {Fin.last 4} := by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
        rw [hocc_last]; rfl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hk : I'.occ sol' k.castSucc j = 0 := by
          rw [hocc_lt k]; rfl
        rw [hk]
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (Fin.castSucc_ne_last k)⟩
    rw [hfilt, Finset.card_singleton]
  let patA' : Fin I'.patLen → Fin 2 := fun _ ↦ 0
  let patB' : Fin I'.patLen → Fin 2 := fun _ ↦ 1
  have hcons : consensus (I'.occ sol') = patA' := by
    funext j
    have hge := colCount_le_consensus (I'.occ sol') j 0
    have hfin : consensus (I'.occ sol') j = 0 ∨ consensus (I'.occ sol') j = 1 := by
      generalize consensus (I'.occ sol') j = c
      fin_cases c <;> simp
    rcases hfin with h0 | h1
    · exact h0
    · rw [h1, hcol1 j, hcol0 j] at hge
      omega
  rw [cspCost_eq_totalHammingDist_consensus, totalHammingDist_eq_sum, hcons]
  change ∑ i : Fin (4 + 1), hammingDist patA' (I'.occ sol' i) = 4
  rw [Fin.sum_univ_castSucc]
  have hsum4 : ∑ i : Fin 4, hammingDist patA' (I'.occ sol' i.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : I'.occ sol' i.castSucc = patA' := hocc_lt i
    rw [hi, hammingDist_self]
  have hlast : hammingDist patA' (I'.occ sol' (Fin.last 4)) = 4 := by
    have hl : I'.occ sol' (Fin.last 4) = patB' := hocc_last
    rw [hl]
    decide
  omega

/-- In Example 1, `v'_opt = BBBB` is optimal for `S' = S ∪ {S₅}` with `cost(OPT') = 1`
(`main.tex:305`). -/
theorem example1_modified_opt :
    cspOptCost (example1Orig.addSeq example1S5) = 1 ∧
    IsOptimalPattern (example1Orig.addSeq example1S5) patBBBB := by
  let I' := example1Orig.addSeq example1S5
  -- Upper bound: patternCost I' patBBBB ≤ 1 (positions 4, 0, 3, 0, 0 give 0 + 0 + 1 + 0 + 0 = 1).
  have hupper : patternCost I' patBBBB ≤ 1 := by
    let solB : CSPSolution I' := fun i ↦
      match i.1 with
      | 0 => ⟨4, by decide⟩
      | 1 => ⟨0, by decide⟩
      | 2 => ⟨3, by decide⟩
      | 3 => ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
    have htot : totalHammingDist I' patBBBB solB = 1 := by decide
    exact le_trans (patternCost_le_totalHammingDist I' patBBBB solB) (le_of_eq htot)
  -- Lower bound: no pattern v has patternCost I' v = 0, since S₅ only has BBBB and S₃ has none.
  have hlower : 1 ≤ cspOptCost I' := by
    obtain ⟨v, hv⟩ := exists_isOptimalPattern I'
    by_contra hlt
    have hzero : patternCost I' v = 0 := by
      have : patternCost I' v = cspOptCost I' := (isOptimalPattern_iff I' v).mp hv
      omega
    have hall := (patternCost_eq_zero_iff I' v).mp hzero
    have hlast : bestAlignDist (I'.seqs (Fin.last 4)) I'.patLen_le v = 0 := hall (Fin.last 4)
    obtain ⟨p5, hp5⟩ := (bestAlignDist_eq_zero_iff _ _ _).mp hlast
    have hvB : v = patBBBB := by
      funext j
      have hj := congrFun hp5 j
      have hseq5 : I'.seqs (Fin.last 4) = example1S5 :=
        Fin.snoc_last (α := fun _ ↦ Fin example1Orig.seqLen → Fin 2) example1S5 example1Orig.seqs
      rw [← hj, substringAt_apply, hseq5]
      rfl
    subst hvB
    have h2 : bestAlignDist (I'.seqs ⟨2, by decide⟩) I'.patLen_le patBBBB = 0 :=
      hall ⟨2, by decide⟩
    obtain ⟨p2, hp2⟩ := (bestAlignDist_eq_zero_iff _ _ _).mp h2
    have hnot : ∀ p : Fin 5,
        substringAt (example1Orig.seqs ⟨2, by decide⟩) example1Orig.patLen_le p ≠ patBBBB := by
      intro p
      fin_cases p <;> intro heq
      · exact absurd (congrFun heq ⟨0, by decide⟩) (by decide)
      · exact absurd (congrFun heq ⟨0, by decide⟩) (by decide)
      · exact absurd (congrFun heq ⟨0, by decide⟩) (by decide)
      · exact absurd (congrFun heq ⟨0, by decide⟩) (by decide)
      · exact absurd (congrFun heq ⟨3, by decide⟩) (by decide)
    exact hnot p2 hp2
  have hopt1 : cspOptCost I' = 1 :=
    le_antisymm (le_trans (cspOptCost_le_patternCost I' patBBBB) hupper) hlower
  have hpatB : IsOptimalPattern I' patBBBB := by
    refine (isOptimalPattern_iff I' patBBBB).mpr ?_
    have hle := cspOptCost_le_patternCost I' patBBBB
    omega
  exact ⟨hopt1, hpatB⟩

/-- Complete summary of **Example 1** (`ex:1`, `main.tex:291–306`) and its reverse-restriction
observation (`main.tex:433`):
* `cost(OPT) = 0` on `S`, achieved by `AAAA`;
* `BEST-ALIGN(OPT, S₅)` outputs `SOL'` with `cost(SOL') = 4`;
* `cost(OPT') = 1` on `S'`, achieved by `BBBB`;
* restricting `BBBB` back to `S` gives `patternCost S BBBB = 1 > 0 = cost(OPT)`. -/
theorem example1_summary :
    cspOptCost example1Orig = 0 ∧
    cspCost (example1Orig.addSeq example1S5)
      (bestAlign example1Orig example1OptSol example1S5) = 4 ∧
    cspOptCost (example1Orig.addSeq example1S5) = 1 ∧
    patternCost example1Orig patBBBB = 1 := by
  refine ⟨example1_orig_opt.2.1, example1_bestAlign_cost, example1_modified_opt.1, ?_⟩
  have h1 : patternCost (example1Orig.addSeq example1S5) patBBBB = 1 := by
    have hpat := (isOptimalPattern_iff _ _).mp example1_modified_opt.2
    rw [hpat, example1_modified_opt.1]
  have hadd := patternCost_addSeq example1Orig example1S5 patBBBB
  have hs5 : bestAlignDist example1S5 example1Orig.patLen_le patBBBB = 0 := by
    refine (bestAlignDist_eq_zero_iff example1S5 example1Orig.patLen_le patBBBB).mpr ?_
    exact ⟨⟨0, by decide⟩, by funext j; rfl⟩
  omega

/-! ### Formalization-note counterexamples for prose claims (`main.tex:326`) -/

/-- Counterexample to the literal equality `cost(SOL') = cost(OPT) + d(v_opt, y_{t+1})` stated
in `main.tex:326` (the proof of the additive bound only needs `≤`, which holds unconditionally in
`bestAlign_cost_le_add_dist`). On `S = {[0], [1]}` over `Fin 2` (`l = n = 1`), appending the
complement of `v_opt` flips the consensus and yields `cost(SOL') = 1 < 2 = cost(OPT) + 1`. -/
theorem bestAlign_cost_strict_lt_add_dist :
    ∃ (I : CSPInstance (Fin 2)) (sol : CSPSolution I) (sNew : Fin I.seqLen → Fin 2),
      IsOptimalSolution I sol ∧
      cspCost (I.addSeq sNew) (bestAlign I sol sNew) <
        cspCost I sol + bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) := by
  let I : CSPInstance (Fin 2) :=
    { numSeqs := 2, seqLen := 1, patLen := 1, patLen_le := le_rfl
      seqs := fun i _ ↦ if i.1 = 0 then 0 else 1 }
  let sol : CSPSolution I := fun _ ↦ ⟨0, by decide⟩
  generalize hv0 : consensus (I.occ sol) ⟨0, by decide⟩ = b
  let other : Fin 2 := 1 - b
  let sNew : Fin I.seqLen → Fin 2 := fun _ ↦ other
  have hne : b ≠ other := by
    dsimp only [other]
    fin_cases b <;> decide
  have hsol_cost : cspCost I sol = 1 := by
    rw [cspCost_two_seqs I rfl sol]
    decide
  have hopt : IsOptimalSolution I sol := by
    rw [isOptimalSolution_iff]
    apply le_antisymm
    · obtain ⟨s, hs⟩ := exists_isOptimalSolution I
      have heq : s = sol := by
        funext i
        have h1 : (s i).1 < 1 := (s i).2
        have h0 : (s i).1 = 0 := by omega
        exact Fin.ext h0
      rw [← (isOptimalSolution_iff I s).mp hs, heq]
    · exact cspOptCost_le_cspCost I sol
  have hdist : bestAlignDist sNew I.patLen_le (consensus (I.occ sol)) = 1 := by
    rw [bestAlignDist_eq_hammingDist]
    have hp : bestAlignPos sNew I.patLen_le (consensus (I.occ sol)) = ⟨0, by decide⟩ := by
      have h1 : (bestAlignPos sNew I.patLen_le (consensus (I.occ sol))).1 < 1 :=
        (bestAlignPos sNew I.patLen_le (consensus (I.occ sol))).2
      have h0 : (bestAlignPos sNew I.patLen_le (consensus (I.occ sol))).1 = 0 := by omega
      exact Fin.ext h0
    rw [hp]
    unfold hammingDist
    have hfilt : (Finset.univ.filter fun j : Fin I.patLen ↦
        consensus (I.occ sol) j ≠ substringAt sNew I.patLen_le ⟨0, by decide⟩ j) =
        {⟨0, by decide⟩} := by
      ext j
      have hj : j = ⟨0, by decide⟩ := by
        have h1 : j.1 < 1 := j.2
        have h0 : j.1 = 0 := by omega
        exact Fin.ext h0
      subst hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      change consensus (I.occ sol) ⟨0, by decide⟩ ≠ other
      rw [hv0]
      exact hne
    rw [hfilt, Finset.card_singleton]
  have hcost' : cspCost (I.addSeq sNew) (bestAlign I sol sNew) ≤ 1 := by
    let vOther : Fin (I.addSeq sNew).patLen → Fin 2 := fun _ ↦ other
    calc cspCost (I.addSeq sNew) (bestAlign I sol sNew)
        ≤ totalHammingDist (I.addSeq sNew) vOther (bestAlign I sol sNew) :=
          cspCost_le_totalHammingDist _ _ _
      _ = 1 := by
          rw [totalHammingDist_eq_sum]
          change ∑ i : Fin (2 + 1),
            hammingDist vOther ((I.addSeq sNew).occ (bestAlign I sol sNew) i) = 1
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
          have h0 : (I.addSeq sNew).occ (bestAlign I sol sNew) (Fin.castSucc 0) = fun _ ↦ 0 := by
            funext j; rfl
          have h1 : (I.addSeq sNew).occ (bestAlign I sol sNew) (Fin.castSucc 1) = fun _ ↦ 1 := by
            funext j; rfl
          have h2 : (I.addSeq sNew).occ (bestAlign I sol sNew) (Fin.last 2) = vOther := by
            funext j; rfl
          rw [h0, h1, h2, hammingDist_self, add_zero]
          dsimp only [vOther, other]
          fin_cases b <;> decide
  exact ⟨I, sol, sNew, hopt, by omega⟩

end Papers.arxiv_1603_02457
