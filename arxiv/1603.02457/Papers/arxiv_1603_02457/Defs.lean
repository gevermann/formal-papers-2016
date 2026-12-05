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

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Definitions for Closest Substring Problem and Reoptimization

This module formalizes the core mathematical definitions from Sections 2 and 4 of
Aborot, Adorna, and Clemente, *"On Self-Reducibility and Reoptimization of Closest Substring
Problem"* (`arXiv:1603.02457`).

## Main definitions

* `Papers.arxiv_1603_02457.CSPInstance`: an instance of the Closest Substring Problem
  (Consensus Pattern Problem) consisting of `numSeqs` strings of length `seqLen` over an alphabet
  `α` and a pattern length `patLen ≤ seqLen`.
* `Papers.arxiv_1603_02457.CSPSolution`: a feasible solution selecting one `patLen`-length
  substring occurrence per input sequence.
* `Papers.arxiv_1603_02457.consensus`: the columnwise plurality (most-frequent symbol) string
  of a tuple of equal-length strings.
* `Papers.arxiv_1603_02457.cspCost`, `Papers.arxiv_1603_02457.patternCost`, and
  `Papers.arxiv_1603_02457.cspOptCost`: total Hamming distance cost of a solution, minimum
  alignment cost of a candidate pattern, and optimal CSP cost.
* `Papers.arxiv_1603_02457.IsModPlus`, `Papers.arxiv_1603_02457.IsModKPlus`,
  `Papers.arxiv_1603_02457.ReoptCSPPlusInstance`, and
  `Papers.arxiv_1603_02457.ReoptCSPKPlusInstance`: the single- and `k`-sequence-addition
  modification relations (`M_+`, `M_{k^+}`) and reoptimization instances (Definitions 1 and 2).

## Main results

* `Papers.arxiv_1603_02457.familyHammingDist_consensus_le`: the consensus string minimizes
  total Hamming distance over all candidate patterns `v : Fin l → α` (`main.tex:70`).
* `Papers.arxiv_1603_02457.patternCost_le_totalHammingDist`: aligning each sequence to its
  closest substring minimizes total Hamming distance for a fixed pattern `v` (`main.tex:70`).
* `Papers.arxiv_1603_02457.cspOptCost_eq_min_patternCost`: optimizing over feasible substring
  tuples yields the same optimum as optimizing over candidate patterns `v`.
* `Papers.arxiv_1603_02457.cspOptCost_le_addKSeqs`: adding sequences cannot decrease the
  optimal CSP cost (`main.tex:327, 369`).
-/

public section

namespace Papers.arxiv_1603_02457

/-! ### Closest Substring Problem (Section 2) -/

/-- An instance of the Closest Substring Problem (total Hamming distance / Consensus Pattern
formulation, `main.tex:66`): `numSeqs` input sequences of uniform length `seqLen` over an
alphabet `α`, together with a pattern length `patLen ≤ seqLen`. -/
@[ext]
structure CSPInstance (α : Type*) where
  /-- Number of input sequences `t`. -/
  numSeqs : ℕ
  /-- Uniform length `n` of each input sequence. -/
  seqLen : ℕ
  /-- Target pattern length `l`. -/
  patLen : ℕ
  /-- Feasibility condition `l ≤ n`. -/
  patLen_le : patLen ≤ seqLen
  /-- The `t` input sequences `S_1, ..., S_t ∈ α^n`. -/
  seqs : Fin numSeqs → Fin seqLen → α

/-- Number of length-`l` substring starting positions in a string of length `n`. -/
abbrev numSubstrings (n l : ℕ) : ℕ := n - l + 1

/-- Every string of length `n` has at most `n + 1` length-`l` substrings. -/
theorem numSubstrings_le_succ (n l : ℕ) : numSubstrings n l ≤ n + 1 := by
  dsimp only [numSubstrings]
  omega

/-- Extract the contiguous substring of length `l` starting at position `p` in `s : Fin n → α`. -/
@[expose] def substringAt {α : Type*} {n l : ℕ} (s : Fin n → α) (hl : l ≤ n)
    (p : Fin (numSubstrings n l)) : Fin l → α :=
  fun j ↦ s ⟨p.1 + j.1, by have hp : p.1 < n - l + 1 := p.2; omega⟩

/-- Pointwise evaluation of `substringAt`. -/
theorem substringAt_apply {α : Type*} {n l : ℕ} (s : Fin n → α) (hl : l ≤ n)
    (p : Fin (numSubstrings n l)) (j : Fin l) :
    substringAt s hl p j = s ⟨p.1 + j.1, by have hp : p.1 < n - l + 1 := p.2; omega⟩ := rfl

/-- A feasible solution `SOL = (y_1, ..., y_t)` represented by choosing one starting position
`p_i ∈ {0, ..., n - l}` in each input sequence `S_i` (`main.tex:68`). -/
abbrev CSPSolution {α : Type*} (I : CSPInstance α) : Type :=
  Fin I.numSeqs → Fin (numSubstrings I.seqLen I.patLen)

/-- The `i`-th selected length-`l` substring `y_i` of a feasible solution `sol`. -/
@[expose] def CSPInstance.occ {α : Type*} (I : CSPInstance α) (sol : CSPSolution I)
    (i : Fin I.numSeqs) : Fin I.patLen → α :=
  substringAt (I.seqs i) I.patLen_le (sol i)

/-- Pointwise formula for `CSPInstance.occ`. -/
theorem CSPInstance.occ_apply {α : Type*} (I : CSPInstance α) (sol : CSPSolution I)
    (i : Fin I.numSeqs) :
    I.occ sol i = substringAt (I.seqs i) I.patLen_le (sol i) := rfl

/-- Total Hamming distance `∑ i, d(v, y_i)` between a pattern `v` and a family of strings `ys`. -/
@[expose] def familyHammingDist {α : Type*} [DecidableEq α] {t l : ℕ}
    (v : Fin l → α) (ys : Fin t → Fin l → α) : ℕ :=
  ∑ i : Fin t, hammingDist v (ys i)

/-- Sum formula for `familyHammingDist`. -/
theorem familyHammingDist_eq_sum {α : Type*} [DecidableEq α] {t l : ℕ}
    (v : Fin l → α) (ys : Fin t → Fin l → α) :
    familyHammingDist v ys = ∑ i : Fin t, hammingDist v (ys i) := rfl

/-- Total Hamming distance `∑ i, d(v, y_i)` for a pattern `v` and a CSP solution `sol`. -/
@[expose] def totalHammingDist {α : Type*} [DecidableEq α] (I : CSPInstance α)
    (v : Fin I.patLen → α) (sol : CSPSolution I) : ℕ :=
  familyHammingDist v (I.occ sol)

/-- Relation between `totalHammingDist` and `familyHammingDist`. -/
theorem totalHammingDist_eq_familyHammingDist {α : Type*} [DecidableEq α] (I : CSPInstance α)
    (v : Fin I.patLen → α) (sol : CSPSolution I) :
    totalHammingDist I v sol = familyHammingDist v (I.occ sol) := rfl

/-- Sum formula for `totalHammingDist`. -/
theorem totalHammingDist_eq_sum {α : Type*} [DecidableEq α] (I : CSPInstance α)
    (v : Fin I.patLen → α) (sol : CSPSolution I) :
    totalHammingDist I v sol = ∑ i : Fin I.numSeqs, hammingDist v (I.occ sol i) := rfl

/-- Frequency of symbol `a` in column `j` across a family `ys : Fin t → Fin l → α`. -/
@[expose] def colCount {α : Type*} [DecidableEq α] {t l : ℕ}
    (ys : Fin t → Fin l → α) (j : Fin l) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin t ↦ ys i j = a).card

/-- Cardinality formula for `colCount`. -/
theorem colCount_eq_card {α : Type*} [DecidableEq α] {t l : ℕ}
    (ys : Fin t → Fin l → α) (j : Fin l) (a : α) :
    colCount ys j a = (Finset.univ.filter fun i : Fin t ↦ ys i j = a).card := rfl

/-- Columnwise mismatch count `|{i | ys i j ≠ a}|` equals `t - colCount ys j a`. -/
theorem card_ne_eq_sub_colCount {α : Type*} [DecidableEq α] {t l : ℕ}
    (ys : Fin t → Fin l → α) (j : Fin l) (a : α) :
    (Finset.univ.filter fun i : Fin t ↦ ys i j ≠ a).card = t - colCount ys j a := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin t ↦ ys i j = a)
      (Finset.univ.filter fun i : Fin t ↦ ys i j ≠ a) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h2 h1
  have hunion : (Finset.univ.filter fun i : Fin t ↦ ys i j = a) ∪
      (Finset.univ.filter fun i : Fin t ↦ ys i j ≠ a) = Finset.univ := by
    ext i
    simp [em]
  have hsum : colCount ys j a + (Finset.univ.filter fun i : Fin t ↦ ys i j ≠ a).card = t := by
    rw [colCount, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Frequency of any symbol in a column is at most `t`. -/
theorem colCount_le {α : Type*} [DecidableEq α] {t l : ℕ}
    (ys : Fin t → Fin l → α) (j : Fin l) (a : α) :
    colCount ys j a ≤ t := by
  calc colCount ys j a
      ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
    _ = t := by simp

/-- Columnwise decomposition of total Hamming distance:
`∑ i, d(v, ys i) = ∑ j, (t - colCount ys j (v j))`. -/
theorem familyHammingDist_eq_sum_sub_colCount {α : Type*} [DecidableEq α] {t l : ℕ}
    (v : Fin l → α) (ys : Fin t → Fin l → α) :
    familyHammingDist v ys = ∑ j : Fin l, (t - colCount ys j (v j)) := by
  unfold familyHammingDist
  simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← card_ne_eq_sub_colCount ys j (v j), Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : v j = ys i j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Maximum symbol frequency in column `j` of a family `ys`. -/
@[expose] noncomputable def maxColCount {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t l : ℕ} (ys : Fin t → Fin l → α) (j : Fin l) : ℕ :=
  (Finset.univ.image (colCount ys j)).max' (Finset.Nonempty.image Finset.univ_nonempty _)

/-- A plurality (most-frequent) symbol in column `j` of `ys`. -/
noncomputable def consensusChar {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t l : ℕ} (ys : Fin t → Fin l → α) (j : Fin l) : α :=
  (Finset.exists_max_image Finset.univ (colCount ys j) Finset.univ_nonempty).choose

/-- `consensusChar` maximizes column frequency over all symbols in `α`. -/
theorem colCount_le_consensusChar {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t l : ℕ} (ys : Fin t → Fin l → α) (j : Fin l) (a : α) :
    colCount ys j a ≤ colCount ys j (consensusChar ys j) :=
  (Finset.exists_max_image Finset.univ (colCount ys j) Finset.univ_nonempty).choose_spec.2
    a (Finset.mem_univ a)

/-- The column frequency of `consensusChar` equals `maxColCount`. -/
theorem colCount_consensusChar_eq_maxColCount {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {t l : ℕ} (ys : Fin t → Fin l → α) (j : Fin l) :
    colCount ys j (consensusChar ys j) = maxColCount ys j := by
  apply le_antisymm
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · apply Finset.max'_le
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
    exact colCount_le_consensusChar ys j a

/-- The consensus string of a family `ys : Fin t → Fin l → α`, formed by choosing a plurality
symbol in each column (`main.tex:70`). -/
noncomputable def consensus {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t l : ℕ} (ys : Fin t → Fin l → α) : Fin l → α :=
  fun j ↦ consensusChar ys j

/-- Every symbol's column frequency is at most the consensus symbol's column frequency. -/
theorem colCount_le_consensus {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t l : ℕ} (ys : Fin t → Fin l → α) (j : Fin l) (a : α) :
    colCount ys j a ≤ colCount ys j (consensus ys j) :=
  colCount_le_consensusChar ys j a

/-- Consensus optimality (`main.tex:70`): the consensus string of `ys` minimizes total Hamming
distance over all patterns `v : Fin l → α`. -/
theorem familyHammingDist_consensus_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t l : ℕ} (ys : Fin t → Fin l → α) (v : Fin l → α) :
    familyHammingDist (consensus ys) ys ≤ familyHammingDist v ys := by
  rw [familyHammingDist_eq_sum_sub_colCount, familyHammingDist_eq_sum_sub_colCount]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := colCount_le_consensus ys j (v j)
  omega

/-- Exact column-frequency formula for the consensus distance of `ys`. -/
theorem familyHammingDist_consensus_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t l : ℕ} (ys : Fin t → Fin l → α) :
    familyHammingDist (consensus ys) ys = ∑ j : Fin l, (t - maxColCount ys j) := by
  rw [familyHammingDist_eq_sum_sub_colCount]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [consensus, colCount_consensusChar_eq_maxColCount]

/-- Total Hamming distance of a feasible solution `sol` under its consensus string (`main.tex:70`).
-/
noncomputable def cspCost {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) : ℕ :=
  totalHammingDist I (consensus (I.occ sol)) sol

/-- Semantic characterization of `cspCost` via the consensus string. -/
theorem cspCost_eq_totalHammingDist_consensus {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) :
    cspCost I sol = totalHammingDist I (consensus (I.occ sol)) sol := by
  unfold cspCost
  rfl

/-- The solution cost `cspCost I sol` is at most `totalHammingDist I v sol` for every pattern `v`.
-/
theorem cspCost_le_totalHammingDist {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) (v : Fin I.patLen → α) :
    cspCost I sol ≤ totalHammingDist I v sol :=
  familyHammingDist_consensus_le (I.occ sol) v

/-- `cspCost I sol = 0` iff all selected substrings equal the consensus string. -/
theorem cspCost_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) :
    cspCost I sol = 0 ↔ ∀ i : Fin I.numSeqs, I.occ sol i = consensus (I.occ sol) := by
  unfold cspCost totalHammingDist familyHammingDist
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i
    exact (hammingDist_eq_zero.mp (h i (Finset.mem_univ i))).symm
  · intro h i _
    rw [h i, hammingDist_self]

/-- For a `1`-sequence CSP instance, every feasible solution has cost `0`. -/
theorem cspCost_eq_zero_of_numSeqs_eq_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (h1 : I.numSeqs = 1) (sol : CSPSolution I) :
    cspCost I sol = 0 := by
  let i0 : Fin I.numSeqs := ⟨0, by omega⟩
  have hle := cspCost_le_totalHammingDist I sol (I.occ sol i0)
  have hzero : totalHammingDist I (I.occ sol i0) sol = 0 := by
    unfold totalHammingDist familyHammingDist
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i = i0 := Fin.ext (by omega)
    rw [hi, hammingDist_self]
  omega

/-- For a `2`-sequence CSP instance, the cost of `(y_0, y_1)` equals `d(y_0, y_1)`. -/
theorem cspCost_two_seqs {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (h2 : I.numSeqs = 2) (sol : CSPSolution I) :
    cspCost I sol =
      hammingDist (I.occ sol ⟨0, by omega⟩) (I.occ sol ⟨1, by omega⟩) := by
  let i0 : Fin I.numSeqs := ⟨0, by omega⟩
  let i1 : Fin I.numSeqs := ⟨1, by omega⟩
  have huniv : (Finset.univ : Finset (Fin I.numSeqs)) = {i0, i1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases i with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  apply le_antisymm
  · calc cspCost I sol
        ≤ totalHammingDist I (I.occ sol i0) sol := cspCost_le_totalHammingDist I sol _
      _ = ∑ i ∈ ({i0, i1} : Finset (Fin I.numSeqs)),
            hammingDist (I.occ sol i0) (I.occ sol i) := by
          unfold totalHammingDist familyHammingDist; rw [huniv]
      _ = hammingDist (I.occ sol i0) (I.occ sol i0) +
            hammingDist (I.occ sol i0) (I.occ sol i1) := Finset.sum_pair hne
      _ = hammingDist (I.occ sol i0) (I.occ sol i1) := by simp
  · calc hammingDist (I.occ sol i0) (I.occ sol i1)
        ≤ hammingDist (I.occ sol i0) (consensus (I.occ sol)) +
            hammingDist (consensus (I.occ sol)) (I.occ sol i1) := hammingDist_triangle _ _ _
      _ = hammingDist (consensus (I.occ sol)) (I.occ sol i0) +
            hammingDist (consensus (I.occ sol)) (I.occ sol i1) := by rw [hammingDist_comm]
      _ = cspCost I sol := by
          unfold cspCost totalHammingDist familyHammingDist
          rw [huniv, Finset.sum_pair hne]

/-! ### Best-aligning substrings and pattern cost -/

/-- A starting position in `s : Fin n → α` minimizing Hamming distance to `v : Fin l → α`. -/
noncomputable def bestAlignPos {α : Type*} [DecidableEq α] {n l : ℕ}
    (s : Fin n → α) (hl : l ≤ n) (v : Fin l → α) : Fin (numSubstrings n l) :=
  (Finset.exists_min_image Finset.univ
    (fun p : Fin (numSubstrings n l) ↦ hammingDist v (substringAt s hl p))
    Finset.univ_nonempty).choose

/-- `bestAlignPos` minimizes Hamming distance to `v` among all length-`l` substrings of `s`. -/
theorem hammingDist_bestAlignPos_le {α : Type*} [DecidableEq α] {n l : ℕ}
    (s : Fin n → α) (hl : l ≤ n) (v : Fin l → α) (p : Fin (numSubstrings n l)) :
    hammingDist v (substringAt s hl (bestAlignPos s hl v)) ≤
      hammingDist v (substringAt s hl p) :=
  (Finset.exists_min_image Finset.univ
    (fun q : Fin (numSubstrings n l) ↦ hammingDist v (substringAt s hl q))
    Finset.univ_nonempty).choose_spec.2 p (Finset.mem_univ p)

/-- Minimum Hamming distance from pattern `v` to any length-`l` substring of `s`. -/
noncomputable def bestAlignDist {α : Type*} [DecidableEq α] {n l : ℕ}
    (s : Fin n → α) (hl : l ≤ n) (v : Fin l → α) : ℕ :=
  hammingDist v (substringAt s hl (bestAlignPos s hl v))

/-- Semantic formula for `bestAlignDist`. -/
theorem bestAlignDist_eq_hammingDist {α : Type*} [DecidableEq α] {n l : ℕ}
    (s : Fin n → α) (hl : l ≤ n) (v : Fin l → α) :
    bestAlignDist s hl v = hammingDist v (substringAt s hl (bestAlignPos s hl v)) := by
  unfold bestAlignDist
  rfl

/-- `bestAlignDist s hl v = 0` iff `v` occurs verbatim as a length-`l` substring of `s`. -/
theorem bestAlignDist_eq_zero_iff {α : Type*} [DecidableEq α] {n l : ℕ}
    (s : Fin n → α) (hl : l ≤ n) (v : Fin l → α) :
    bestAlignDist s hl v = 0 ↔ ∃ p : Fin (numSubstrings n l), substringAt s hl p = v := by
  constructor
  · intro h
    refine ⟨bestAlignPos s hl v, (hammingDist_eq_zero.mp h).symm⟩
  · rintro ⟨p, hp⟩
    have hle := hammingDist_bestAlignPos_le s hl v p
    rw [hp, hammingDist_self] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- `bestAlignDist s hl v` is at most `d(v, substringAt s hl p)` for every position `p`. -/
theorem bestAlignDist_le {α : Type*} [DecidableEq α] {n l : ℕ}
    (s : Fin n → α) (hl : l ≤ n) (v : Fin l → α) (p : Fin (numSubstrings n l)) :
    bestAlignDist s hl v ≤ hammingDist v (substringAt s hl p) :=
  hammingDist_bestAlignPos_le s hl v p

/-- Every `bestAlignDist` is bounded above by the pattern length `l`. -/
theorem bestAlignDist_le_patLen {α : Type*} [DecidableEq α] {n l : ℕ}
    (s : Fin n → α) (hl : l ≤ n) (v : Fin l → α) :
    bestAlignDist s hl v ≤ l := by
  unfold bestAlignDist hammingDist
  calc (Finset.univ.filter fun j : Fin l ↦ v j ≠ substringAt s hl (bestAlignPos s hl v) j).card
      ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_filter_le _ _
    _ = l := by simp

/-- The feasible solution aligning each sequence `S_i` in `I` to its closest substring to `v`. -/
noncomputable def bestAlignSolution {α : Type*} [DecidableEq α]
    (I : CSPInstance α) (v : Fin I.patLen → α) : CSPSolution I :=
  fun i ↦ bestAlignPos (I.seqs i) I.patLen_le v

/-- Total alignment cost `∑ i, min_{y_i ∈ S_i} d(v, y_i)` of a candidate pattern `v` on `I`. -/
noncomputable def patternCost {α : Type*} [DecidableEq α]
    (I : CSPInstance α) (v : Fin I.patLen → α) : ℕ :=
  ∑ i : Fin I.numSeqs, bestAlignDist (I.seqs i) I.patLen_le v

/-- Semantic sum formula for `patternCost`. -/
theorem patternCost_eq_sum {α : Type*} [DecidableEq α]
    (I : CSPInstance α) (v : Fin I.patLen → α) :
    patternCost I v = ∑ i : Fin I.numSeqs, bestAlignDist (I.seqs i) I.patLen_le v := by
  unfold patternCost
  rfl

/-- `patternCost I v = 0` iff every sequence in `I` contains `v` as a substring. -/
theorem patternCost_eq_zero_iff {α : Type*} [DecidableEq α]
    (I : CSPInstance α) (v : Fin I.patLen → α) :
    patternCost I v = 0 ↔ ∀ i : Fin I.numSeqs, bestAlignDist (I.seqs i) I.patLen_le v = 0 := by
  rw [patternCost_eq_sum, Finset.sum_eq_zero_iff]
  simp

/-- `patternCost I v` equals `totalHammingDist I v (bestAlignSolution I v)`. -/
theorem patternCost_eq_totalHammingDist {α : Type*} [DecidableEq α]
    (I : CSPInstance α) (v : Fin I.patLen → α) :
    patternCost I v = totalHammingDist I v (bestAlignSolution I v) := by
  unfold patternCost totalHammingDist familyHammingDist bestAlignDist bestAlignSolution
    CSPInstance.occ
  rfl

/-- Given a pattern `v`, `bestAlignSolution I v` minimizes total Hamming distance over all
feasible solutions (`main.tex:70`). -/
theorem patternCost_le_totalHammingDist {α : Type*} [DecidableEq α]
    (I : CSPInstance α) (v : Fin I.patLen → α) (sol : CSPSolution I) :
    patternCost I v ≤ totalHammingDist I v sol := by
  unfold patternCost totalHammingDist familyHammingDist
  exact Finset.sum_le_sum fun i _ ↦ bestAlignDist_le (I.seqs i) I.patLen_le v (sol i)

/-- The CSP cost of `bestAlignSolution I v` is at most `patternCost I v`. -/
theorem cspCost_bestAlignSolution_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (v : Fin I.patLen → α) :
    cspCost I (bestAlignSolution I v) ≤ patternCost I v :=
  cspCost_le_totalHammingDist I (bestAlignSolution I v) v

/-- Optimal CSP cost of instance `I`, defined as the minimum of `cspCost I sol` over all feasible
solutions `sol : CSPSolution I`. -/
noncomputable def cspOptCost {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) : ℕ :=
  (Finset.univ.image (cspCost I)).min' (Finset.Nonempty.image Finset.univ_nonempty _)

/-- Predicate stating that `sol` is an optimal feasible solution for `I`. -/
def IsOptimalSolution {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) : Prop :=
  cspCost I sol = cspOptCost I

/-- Semantic characterization of `IsOptimalSolution`. -/
theorem isOptimalSolution_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) :
    IsOptimalSolution I sol ↔ cspCost I sol = cspOptCost I := Iff.rfl

/-- Predicate stating that `v` is an optimal closest substring pattern for `I`. -/
def IsOptimalPattern {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (v : Fin I.patLen → α) : Prop :=
  patternCost I v = cspOptCost I

/-- Semantic characterization of `IsOptimalPattern`. -/
theorem isOptimalPattern_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (v : Fin I.patLen → α) :
    IsOptimalPattern I v ↔ patternCost I v = cspOptCost I := Iff.rfl

/-- Every feasible solution has cost at least `cspOptCost I`. -/
theorem cspOptCost_le_cspCost {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) :
    cspOptCost I ≤ cspCost I sol :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ sol))

/-- Every candidate pattern `v` has alignment cost at least `cspOptCost I`. -/
theorem cspOptCost_le_patternCost {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (v : Fin I.patLen → α) :
    cspOptCost I ≤ patternCost I v :=
  le_trans (cspOptCost_le_cspCost I (bestAlignSolution I v))
    (cspCost_bestAlignSolution_le I v)

/-- Every CSP instance attains its optimal cost at some feasible solution `sol`. -/
theorem exists_isOptimalSolution {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) : ∃ sol : CSPSolution I, IsOptimalSolution I sol := by
  have hmem := Finset.min'_mem (Finset.univ.image (cspCost I))
    (Finset.Nonempty.image Finset.univ_nonempty _)
  rcases Finset.mem_image.mp hmem with ⟨sol, _, hsol⟩
  exact ⟨sol, hsol⟩

/-- The consensus of any optimal solution is an optimal closest substring pattern (`main.tex:70`).
-/
theorem isOptimalPattern_consensus_of_isOptimalSolution
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {I : CSPInstance α} {sol : CSPSolution I} (hopt : IsOptimalSolution I sol) :
    IsOptimalPattern I (consensus (I.occ sol)) := by
  apply le_antisymm
  · calc patternCost I (consensus (I.occ sol))
        ≤ totalHammingDist I (consensus (I.occ sol)) sol :=
          patternCost_le_totalHammingDist I _ sol
      _ = cspCost I sol := rfl
      _ = cspOptCost I := hopt
  · exact cspOptCost_le_patternCost I _

/-- Every CSP instance has an optimal closest substring pattern `v`. -/
theorem exists_isOptimalPattern {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) : ∃ v : Fin I.patLen → α, IsOptimalPattern I v := by
  obtain ⟨sol, hsol⟩ := exists_isOptimalSolution I
  exact ⟨consensus (I.occ sol), isOptimalPattern_consensus_of_isOptimalSolution hsol⟩

/-- Aligning all sequences to an optimal pattern yields an optimal solution (`main.tex:70`). -/
theorem isOptimalSolution_bestAlignSolution_of_isOptimalPattern
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {I : CSPInstance α} {v : Fin I.patLen → α} (hopt : IsOptimalPattern I v) :
    IsOptimalSolution I (bestAlignSolution I v) := by
  apply le_antisymm
  · calc cspCost I (bestAlignSolution I v)
        ≤ patternCost I v := cspCost_bestAlignSolution_le I v
      _ = cspOptCost I := hopt
  · exact cspOptCost_le_cspCost I _

/-- Equivalence between optimizing over solutions and optimizing over patterns (`main.tex:70`):
`cspOptCost I` is the minimum of `patternCost I v` over all `v : Fin I.patLen → α`. -/
theorem cspOptCost_eq_min_patternCost {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) :
    cspOptCost I =
      (Finset.univ.image (patternCost I)).min'
        (Finset.Nonempty.image Finset.univ_nonempty _) := by
  apply le_antisymm
  · apply Finset.le_min'
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
    exact cspOptCost_le_patternCost I v
  · obtain ⟨v, hv⟩ := exists_isOptimalPattern I
    rw [← hv]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

/-! ### Sequence-Addition Modifications and Reoptimization (Section 4) -/

/-- Append a single new sequence `sNew` to a CSP instance `I`. -/
@[expose] def CSPInstance.addSeq {α : Type*} (I : CSPInstance α)
    (sNew : Fin I.seqLen → α) : CSPInstance α where
  numSeqs := I.numSeqs + 1
  seqLen := I.seqLen
  patLen := I.patLen
  patLen_le := I.patLen_le
  seqs := Fin.snoc I.seqs sNew

/-- Sequences of `I.addSeq sNew` at original indices. -/
theorem CSPInstance.addSeq_seqs_castSucc {α : Type*} (I : CSPInstance α)
    (sNew : Fin I.seqLen → α) (i : Fin I.numSeqs) :
    (I.addSeq sNew).seqs i.castSucc = I.seqs i :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin I.seqLen → α) sNew I.seqs i

/-- Last sequence of `I.addSeq sNew`. -/
theorem CSPInstance.addSeq_seqs_last {α : Type*} (I : CSPInstance α)
    (sNew : Fin I.seqLen → α) :
    (I.addSeq sNew).seqs (Fin.last I.numSeqs) = sNew :=
  Fin.snoc_last (α := fun _ ↦ Fin I.seqLen → α) sNew I.seqs

/-- Append `k` new sequences `extra : Fin k → Fin I.seqLen → α` to a CSP instance `I`. -/
@[expose] def CSPInstance.addKSeqs {α : Type*} (I : CSPInstance α) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) : CSPInstance α where
  numSeqs := I.numSeqs + k
  seqLen := I.seqLen
  patLen := I.patLen
  patLen_le := I.patLen_le
  seqs := Fin.append I.seqs extra

/-- Sequences of `I.addKSeqs extra` at original indices. -/
theorem CSPInstance.addKSeqs_seqs_castAdd {α : Type*} (I : CSPInstance α) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (i : Fin I.numSeqs) :
    (I.addKSeqs extra).seqs (Fin.castAdd k i) = I.seqs i :=
  Fin.append_left I.seqs extra i

/-- Sequences of `I.addKSeqs extra` at newly appended indices. -/
theorem CSPInstance.addKSeqs_seqs_natAdd {α : Type*} (I : CSPInstance α) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (j : Fin k) :
    (I.addKSeqs extra).seqs (Fin.natAdd I.numSeqs j) = extra j :=
  Fin.append_right I.seqs extra j

/-- Single-sequence-addition modification relation `M_+` (`main.tex:239`):
`I'` is obtained from `I` by appending one new sequence not already present in `I`. -/
def IsModPlus {α : Type*} (I I' : CSPInstance α) : Prop :=
  ∃ sNew : Fin I.seqLen → α, (∀ i : Fin I.numSeqs, I.seqs i ≠ sNew) ∧ I' = I.addSeq sNew

/-- `k`-sequence-addition modification relation `M_{k^+}` (`main.tex:239`):
`I'` is obtained from `I` by appending `k` pairwise distinct sequences not already in `I`. -/
def IsModKPlus {α : Type*} (k : ℕ) (I I' : CSPInstance α) : Prop :=
  ∃ extra : Fin k → Fin I.seqLen → α,
    Function.Injective extra ∧
    (∀ (j : Fin k) (i : Fin I.numSeqs), I.seqs i ≠ extra j) ∧
    I' = I.addKSeqs extra

/-- An instance of `Reopt-CSP_{M_+}` (Definition 1, `main.tex:242–245`): original instance `orig`,
an optimal closest substring `optPat` of `orig`, and a single added sequence `newSeq`. -/
@[ext]
structure ReoptCSPPlusInstance (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] where
  /-- Original CSP instance `S`. -/
  orig : CSPInstance α
  /-- Given optimal closest substring `v_opt` of `orig`. -/
  optPat : Fin orig.patLen → α
  /-- Witness that `optPat` is optimal for `orig`. -/
  optPat_isOptimal : IsOptimalPattern orig optPat
  /-- New sequence `S_{t+1}` added to form `S'`. -/
  newSeq : Fin orig.seqLen → α
  /-- Novelty condition `S_{t+1} ∉ S` from `M_+`. -/
  newSeq_not_mem : ∀ i : Fin orig.numSeqs, orig.seqs i ≠ newSeq

/-- The modified CSP instance `S'` of a `Reopt-CSP_{M_+}` instance. -/
@[expose] def ReoptCSPPlusInstance.modified {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (R : ReoptCSPPlusInstance α) : CSPInstance α :=
  R.orig.addSeq R.newSeq

/-- An instance of `Reopt-CSP_{M_{k^+}}` (Definition 2, `main.tex:339–342`): original instance
`orig`, an optimal closest substring `optPat` of `orig`, and `k` new sequences `extra`. -/
@[ext]
structure ReoptCSPKPlusInstance (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (k : ℕ) where
  /-- Original CSP instance `S`. -/
  orig : CSPInstance α
  /-- Given optimal closest substring `v_opt` of `orig`. -/
  optPat : Fin orig.patLen → α
  /-- Witness that `optPat` is optimal for `orig`. -/
  optPat_isOptimal : IsOptimalPattern orig optPat
  /-- The `k` additional sequences `{S_{t+1}, ..., S_{t+k}}`. -/
  extra : Fin k → Fin orig.seqLen → α
  /-- The `k` additional sequences are pairwise distinct. -/
  extra_injective : Function.Injective extra
  /-- Novelty condition `S_{t+j} ∉ S` from `M_{k^+}`. -/
  extra_not_mem : ∀ (j : Fin k) (i : Fin orig.numSeqs), orig.seqs i ≠ extra j

/-- The modified CSP instance `S'` of a `Reopt-CSP_{M_{k^+}}` instance. -/
@[expose] def ReoptCSPKPlusInstance.modified {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {k : ℕ} (R : ReoptCSPKPlusInstance α k) : CSPInstance α :=
  R.orig.addKSeqs R.extra

/-- `patternCost` splits additively when appending `k` sequences. -/
theorem patternCost_addKSeqs {α : Type*} [DecidableEq α]
    (I : CSPInstance α) {k : ℕ} (extra : Fin k → Fin I.seqLen → α)
    (v : Fin I.patLen → α) :
    patternCost (I.addKSeqs extra) v =
      patternCost I v + ∑ j : Fin k, bestAlignDist (extra j) I.patLen_le v := by
  unfold patternCost CSPInstance.addKSeqs
  dsimp only
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.append_right]

/-- `patternCost` splits additively when appending a single sequence. -/
theorem patternCost_addSeq {α : Type*} [DecidableEq α]
    (I : CSPInstance α) (sNew : Fin I.seqLen → α) (v : Fin I.patLen → α) :
    patternCost (I.addSeq sNew) v = patternCost I v + bestAlignDist sNew I.patLen_le v := by
  unfold patternCost CSPInstance.addSeq
  dsimp only
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

/-- Monotonicity of optimal cost under `k`-sequence addition (`main.tex:327, 369`):
`cost(OPT) ≤ cost(OPT')`. -/
theorem cspOptCost_le_addKSeqs {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) {k : ℕ} (extra : Fin k → Fin I.seqLen → α) :
    cspOptCost I ≤ cspOptCost (I.addKSeqs extra) := by
  obtain ⟨v', hv'⟩ := exists_isOptimalPattern (I.addKSeqs extra)
  have hcost : patternCost (I.addKSeqs extra) v' = cspOptCost (I.addKSeqs extra) := hv'
  let v : Fin I.patLen → α := v'
  rw [← hcost]
  change cspOptCost I ≤ patternCost (I.addKSeqs extra) v
  rw [patternCost_addKSeqs]
  exact le_trans (cspOptCost_le_patternCost I v) (Nat.le_add_right _ _)

/-- Monotonicity of optimal cost under single-sequence addition (`main.tex:327`):
`cost(OPT) ≤ cost(OPT')`. -/
theorem cspOptCost_le_addSeq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sNew : Fin I.seqLen → α) :
    cspOptCost I ≤ cspOptCost (I.addSeq sNew) := by
  obtain ⟨v', hv'⟩ := exists_isOptimalPattern (I.addSeq sNew)
  have hcost : patternCost (I.addSeq sNew) v' = cspOptCost (I.addSeq sNew) := hv'
  let v : Fin I.patLen → α := v'
  rw [← hcost]
  change cspOptCost I ≤ patternCost (I.addSeq sNew) v
  rw [patternCost_addSeq]
  exact le_trans (cspOptCost_le_patternCost I v) (Nat.le_add_right _ _)

end Papers.arxiv_1603_02457
