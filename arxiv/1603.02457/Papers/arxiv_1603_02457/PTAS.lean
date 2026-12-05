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
public import Papers.arxiv_1603_02457.BestAlign
public import Papers.arxiv_1603_02457.PTASBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PTAS for CSP (Algorithm 1) and Reoptimization PTAS (Algorithm 4, Theorem 3)

This module formalizes Algorithm 1 (`alg:ptas_csp`, `main.tex:119–146`, Li–Ma–Wang), Algorithm 4
(`alg:imptas`, `main.tex:383–412`), and **Theorem 3** (`thm:imptas`, `main.tex:414–423`) of
Aborot, Adorna, and Clemente, *"On Self-Reducibility and Reoptimization of Closest Substring
Problem"* (`arXiv:1603.02457`), together with formalization-note witnesses for prose steps in
`main.tex:420` and `main.tex:422`.

## Main definitions

* `Papers.arxiv_1603_02457.RSample`: an `r`-sample (`main.tex:115–116`) choosing an `r`-element
  subset of distinct sequences together with one length-`l` substring position per chosen sequence.
* `Papers.arxiv_1603_02457.ptasCSP`: Algorithm 1 (`alg:ptas_csp`, `main.tex:119–146`), taking
  the minimum-cost alignment over all `r`-samples in `R(S)`.
* `Papers.arxiv_1603_02457.imptasSolA`, `Papers.arxiv_1603_02457.imptasSolB`, and
  `Papers.arxiv_1603_02457.imptasReopt`: Algorithm 4 (`alg:imptas`, `main.tex:383–412`),
  combining `K-BEST-ALIGN(OPT, {S_{r+1}, ..., S_t})` (`SOL_A'`) with the best `r`-sample alignment
  over `R(S') \ R(S)` (`SOL_B'`).
* `Papers.arxiv_1603_02457.ptasCSPOps` and `Papers.arxiv_1603_02457.imptasReoptOps`:
  exact character-comparison operation counts for Algorithms 1 and 4.

## Main results

* `Papers.arxiv_1603_02457.ptasCSP_approx_ratio`: Algorithm 1 achieves the Li–Ma–Wang ratio
  `1 + (4|Σ| - 4) / (√e * (√(4r + 1) - 3))` for every `r ≥ 3` and `t ≥ r` (`main.tex:378`).
* `Papers.arxiv_1603_02457.imptasReopt_approx_ratio` (**Theorem 3**, approximation ratio,
  `main.tex:416`): Algorithm 4 achieves the exact Li–Ma–Wang ratio
  `1 + (4|Σ| - 4) / (√e * (√(4r + 1) - 3))` for every `r ≥ 3` and `k ≥ 1` (`t = r + k > r`).
* `Papers.arxiv_1603_02457.imptasReoptOps_le` (**Theorem 3**, fixed-`r` running time,
  `main.tex:416`): for every fixed `r ≥ 1` and `k ≥ 1` (`t = r + k`),
  `imptasReoptOps r k n l ≤ ((r + 1)^r + 1) * (l * t * (n + 1) * (k * (n + 1))^r)`.
* `Papers.arxiv_1603_02457.imptas_solA_gt_min_RS`: witness (via Example 1) that the proof claim
  `cost(SOL_A) = min_{R(S)}` in `main.tex:420` is false in general, even though Theorem 3 still
  holds unconditionally via `SOL_B'`.
* `Papers.arxiv_1603_02457.imptas_freshmans_dream_fails`: witness that the uniform-in-`r`
  bound `((t.choose r) - 1) ≤ C * (t - r)^r` and `(tn)^r - (rn)^r ≤ ((t - r)n)^r` (`main.tex:422`)
  fail when `r` is not held fixed.
* `Papers.arxiv_1603_02457.lmwApproxRatio_nonpos_denom_of_r_le_two`: witness showing why `r ≥ 3`
  is required (`√(4r + 1) - 3 ≤ 0` for `r ∈ {1, 2}`).
* `Papers.arxiv_1603_02457.imptasReopt_nonvacuity_witness`: concrete non-degenerate witness
  instantiating all hypotheses of Theorem 3 jointly.
-/

public section

namespace Papers.arxiv_1603_02457

/-! ### `r`-samples (`main.tex:115–116`) -/

/-- An `r`-sample (`main.tex:115–116`) from a CSP instance `I`: an `r`-element subset of distinct
sequence indices `subset ⊆ Fin I.numSeqs` together with a length-`l` substring starting position
for each selected sequence (ordered by index via `orderEmbOfFin`). -/
@[ext] structure RSample {α : Type*} (I : CSPInstance α) (r : ℕ) where
  /-- The `r` distinct sequence indices chosen from `I`. -/
  subset : Finset (Fin I.numSeqs)
  /-- Cardinality constraint `|subset| = r`. -/
  card_eq : subset.card = r
  /-- Substring starting position in each chosen sequence. -/
  pos : Fin r → Fin (numSubstrings I.seqLen I.patLen)

/-- Finite equivalence identifying `RSample I r` with pairs `(U, pos)` where
`U ∈ univ.powersetCard r` and `pos : Fin r → Fin (numSubstrings n l)`. -/
def rSampleEquiv {α : Type*} (I : CSPInstance α) (r : ℕ) :
    RSample I r ≃
      ({U : Finset (Fin I.numSeqs) // U ∈ (Finset.univ : Finset (Fin I.numSeqs)).powersetCard r} ×
        (Fin r → Fin (numSubstrings I.seqLen I.patLen))) where
  toFun s :=
    (⟨s.subset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.card_eq⟩⟩, s.pos)
  invFun p :=
    { subset := p.1.1
      card_eq := (Finset.mem_powersetCard.mp p.1.2).2
      pos := p.2 }
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨⟨U, hU⟩, pos⟩; rfl

/-- `RSample I r` is finite. -/
noncomputable instance instFintypeRSample {α : Type*} (I : CSPInstance α) (r : ℕ) :
    Fintype (RSample I r) :=
  Fintype.ofEquiv _ (rSampleEquiv I r).symm

/-- The exact number of `r`-samples in `R(S)` is `C(t, r) * (n - l + 1)^r`
(`main.tex:117`). -/
theorem card_rSample {α : Type*} (I : CSPInstance α) (r : ℕ) :
    Fintype.card (RSample I r) =
      I.numSeqs.choose r * numSubstrings I.seqLen I.patLen ^ r := by
  rw [Fintype.card_congr (rSampleEquiv I r), Fintype.card_prod, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- The `r` selected length-`l` substrings of an `r`-sample `s`. -/
def RSample.substrings {α : Type*} {I : CSPInstance α} {r : ℕ}
    (s : RSample I r) : Fin r → Fin I.patLen → α :=
  fun k ↦ substringAt (I.seqs (s.subset.orderEmbOfFin s.card_eq k)) I.patLen_le (s.pos k)

/-- The consensus string computed from the `r` substrings in `s` (`main.tex:126`). -/
noncomputable def RSample.consensus {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {I : CSPInstance α} {r : ℕ} (s : RSample I r) : Fin I.patLen → α :=
  Papers.arxiv_1603_02457.consensus s.substrings

/-- The feasible solution obtained by aligning `s.consensus` to every sequence in `I`
(`main.tex:128–131`). -/
noncomputable def RSample.alignedSolution {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {I : CSPInstance α} {r : ℕ} (s : RSample I r) : CSPSolution I :=
  bestAlignSolution I s.consensus

/-- Restrict a CSP solution `sol` to an `r`-element subset `U` of sequence indices, yielding an
`r`-sample `solSample I sol U hU ∈ R(S)`. -/
def solSample {α : Type*} (I : CSPInstance α) (sol : CSPSolution I) {r : ℕ}
    (U : Finset (Fin I.numSeqs)) (hU : U.card = r) : RSample I r where
  subset := U
  card_eq := hU
  pos := fun k ↦ sol (U.orderEmbOfFin hU k)

private theorem solSample_colCount_eq {α : Type*} [DecidableEq α] (I : CSPInstance α)
    (sol : CSPSolution I) {r : ℕ} (U : Finset (Fin I.numSeqs)) (hU : U.card = r)
    (j : Fin I.patLen) (a : α) :
    colCount (solSample I sol U hU).substrings j a =
      (U.filter fun i ↦ I.occ sol i j = a).card := by
  unfold RSample.substrings solSample
  rw [colCount_eq_card]
  simp only [CSPInstance.occ_apply]
  refine Finset.card_bij (fun k _ ↦ U.orderEmbOfFin hU k) ?_ ?_ ?_
  · intro k hk
    have hEq := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem U hU k, hEq⟩
  · intro k₁ _ k₂ _ hEq
    exact (U.orderEmbOfFin hU).injective hEq
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiU, hiEq⟩
    have hrange : i ∈ Set.range (U.orderEmbOfFin hU) := by
      rw [Finset.range_orderEmbOfFin U hU]
      exact hiU
    rcases hrange with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hiEq⟩, rfl⟩

/-- Key bridge lemma: for any optimal solution `optSol` of `I` and any `r`-subset `U`,
`cspCost I (solSample I optSol U hU).alignedSolution` is bounded above by the columnwise mismatch
sum of `(solSample I optSol U hU).consensus` against `I.occ optSol`. -/
private theorem solSample_aligned_cost_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) {r : ℕ}
    (U : Finset (Fin I.numSeqs)) (hU : U.card = r) :
    cspCost I (solSample I sol U hU).alignedSolution ≤
      ∑ j : Fin I.patLen,
        (I.numSeqs - colCount (I.occ sol) j ((solSample I sol U hU).consensus j)) := by
  calc cspCost I (solSample I sol U hU).alignedSolution
      ≤ patternCost I (solSample I sol U hU).consensus := cspCost_bestAlignSolution_le I _
    _ ≤ totalHammingDist I (solSample I sol U hU).consensus sol :=
        patternCost_le_totalHammingDist I _ sol
    _ = ∑ j : Fin I.patLen,
          (I.numSeqs - colCount (I.occ sol) j ((solSample I sol U hU).consensus j)) :=
        familyHammingDist_eq_sum_sub_colCount _ _

/-- Summing columnwise excesses of `solSample I optSol U hU` across all `r`-subsets `U` and all
`l` columns yields the master averaging bound with the `r / (r + 1)` slack factor. -/
private theorem sum_solSample_excess_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) {r : ℕ} (hr : 3 ≤ r) (hrt : r ≤ I.numSeqs)
    (optSol : CSPSolution I) (hopt : IsOptimalSolution I optSol) :
    ∑ U : {U : Finset (Fin I.numSeqs) //
        U ∈ (Finset.univ : Finset (Fin I.numSeqs)).powersetCard r},
        (((cspCost I (solSample I optSol U.1
            (Finset.mem_powersetCard.mp U.2).2).alignedSolution : ℕ) : ℝ) -
          (cspOptCost I : ℝ)) ≤
      (I.numSeqs.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
        lmwExcessFactor (Fintype.card α) r * (cspOptCost I : ℝ) := by
  set P := (Finset.univ : Finset (Fin I.numSeqs)).powersetCard r
  have hopt_eq : cspOptCost I = ∑ j : Fin I.patLen, (I.numSeqs - maxColCount (I.occ optSol) j) := by
    rw [← (isOptimalSolution_iff I optSol).mp hopt, cspCost_eq_totalHammingDist_consensus,
      totalHammingDist_eq_familyHammingDist, familyHammingDist_consensus_eq]
  have hcast_opt : (cspOptCost I : ℝ) =
      ∑ j : Fin I.patLen, ((I.numSeqs - maxColCount (I.occ optSol) j : ℕ) : ℝ) := by
    rw [hopt_eq, Nat.cast_sum]
  -- Pick function returning the sample consensus symbol in column `j`.
  let pickCol : Fin I.patLen → Finset (Fin I.numSeqs) → α := fun j U ↦
    if h : U.card = r then (solSample I optSol U h).consensus j else consensus (I.occ optSol) j
  have hterm_le : ∀ U : {U : Finset (Fin I.numSeqs) // U ∈ P},
      (((cspCost I (solSample I optSol U.1
          (Finset.mem_powersetCard.mp U.2).2).alignedSolution : ℕ) : ℝ) - (cspOptCost I : ℝ)) ≤
        ∑ j : Fin I.patLen,
          (((I.numSeqs - colCount (I.occ optSol) j (pickCol j U.1) : ℕ) : ℝ) -
            ((I.numSeqs - maxColCount (I.occ optSol) j : ℕ) : ℝ)) := by
    intro U
    have hUcard : U.1.card = r := (Finset.mem_powersetCard.mp U.2).2
    have hle := solSample_aligned_cost_le I optSol U.1 hUcard
    have hle' : (cspCost I (solSample I optSol U.1 hUcard).alignedSolution : ℝ) ≤
        ∑ j : Fin I.patLen,
          ((I.numSeqs - colCount (I.occ optSol) j (pickCol j U.1) : ℕ) : ℝ) := by
      have hcast : (cspCost I (solSample I optSol U.1 hUcard).alignedSolution : ℝ) ≤
          ∑ j : Fin I.patLen,
            ((I.numSeqs - colCount (I.occ optSol) j
              ((solSample I optSol U.1 hUcard).consensus j) : ℕ) : ℝ) := by
        exact_mod_cast hle
      refine le_trans hcast (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      simp [pickCol, hUcard]
    rw [Finset.sum_sub_distrib, ← hcast_opt]
    linarith
  calc ∑ U : {U : Finset (Fin I.numSeqs) // U ∈ P},
          (((cspCost I (solSample I optSol U.1
              (Finset.mem_powersetCard.mp U.2).2).alignedSolution : ℕ) : ℝ) -
            (cspOptCost I : ℝ))
      ≤ ∑ U : {U : Finset (Fin I.numSeqs) // U ∈ P},
          ∑ j : Fin I.patLen,
            (((I.numSeqs - colCount (I.occ optSol) j (pickCol j U.1) : ℕ) : ℝ) -
              ((I.numSeqs - maxColCount (I.occ optSol) j : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun U _ ↦ hterm_le U
    _ = ∑ j : Fin I.patLen,
          ∑ U ∈ P,
            (((I.numSeqs - colCount (I.occ optSol) j (pickCol j U) : ℕ) : ℝ) -
              ((I.numSeqs - maxColCount (I.occ optSol) j : ℕ) : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Finset.sum_coe_sort P fun U ↦
          (((I.numSeqs - colCount (I.occ optSol) j (pickCol j U) : ℕ) : ℝ) -
            ((I.numSeqs - maxColCount (I.occ optSol) j : ℕ) : ℝ))
    _ ≤ ∑ j : Fin I.patLen,
          ((I.numSeqs.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
            lmwExcessFactor (Fintype.card α) r *
            ((I.numSeqs - maxColCount (I.occ optSol) j : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcol := sum_column_excess_le_lmw hr hrt
          (fun i ↦ I.occ optSol i j) (consensusChar (I.occ optSol) j)
          (fun b ↦ colCount_le_consensusChar (I.occ optSol) j b)
          (pickCol j)
          (fun U hUP a ↦ by
            have hUcard : U.card = r := (Finset.mem_powersetCard.mp hUP).2
            have h1 := solSample_colCount_eq I optSol U hUcard j a
            have h2 := solSample_colCount_eq I optSol U hUcard j
              ((solSample I optSol U hUcard).consensus j)
            have h3 := colCount_le_consensus (solSample I optSol U hUcard).substrings j a
            simp only [pickCol, hUcard, ↓reduceDIte]
            change colCount (solSample I optSol U hUcard).substrings j a ≤
              colCount (solSample I optSol U hUcard).substrings j
                ((solSample I optSol U hUcard).consensus j) at h3
            omega)
        have hmax : (Finset.univ.filter fun i : Fin I.numSeqs ↦
            I.occ optSol i j = consensusChar (I.occ optSol) j).card =
            maxColCount (I.occ optSol) j :=
          colCount_consensusChar_eq_maxColCount (I.occ optSol) j
        simpa only [colCount_eq_card, hmax] using hcol
    _ = (I.numSeqs.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
          lmwExcessFactor (Fintype.card α) r * (cspOptCost I : ℝ) := by
        rw [← Finset.mul_sum, ← hcast_opt]

/-! ### Algorithm 1: Li–Ma–Wang PTAS for CSP (`alg:ptas_csp`, `main.tex:119–146`) -/

/-- Nonemptiness of `RSample I r` whenever `r ≤ I.numSeqs`. -/
theorem rSample_nonempty {α : Type*} (I : CSPInstance α) {r : ℕ} (hr : r ≤ I.numSeqs) :
    Nonempty (RSample I r) := by
  have hpos : 0 < I.numSeqs.choose r := Nat.choose_pos hr
  have hcard : 0 < ((Finset.univ : Finset (Fin I.numSeqs)).powersetCard r).card := by
    simpa [Finset.card_powersetCard] using hpos
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hcard
  exact ⟨{ subset := U
           card_eq := (Finset.mem_powersetCard.mp hU).2
           pos := fun _ ↦ ⟨0, Nat.succ_pos _⟩ }⟩

private theorem choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  calc n.choose r ≤ n.choose r * r.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
    _ = n.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    _ ≤ n ^ r := Nat.descFactorial_le_pow n r

/-- **Algorithm 1** (`alg:ptas_csp`, `main.tex:119–146`, Li–Ma–Wang): enumerate all `r`-samples
in `R(S)`, compute each sample's consensus string and best alignment across `S`, and return a
solution minimizing `cspCost I`. -/
noncomputable def ptasCSP {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (r : ℕ) (hr : r ≤ I.numSeqs) : CSPSolution I :=
  ((Finset.exists_min_image Finset.univ
    (fun s : RSample I r ↦ cspCost I s.alignedSolution)
    (@Finset.univ_nonempty _ _ (rSample_nonempty I hr))).choose).alignedSolution

/-- `ptasCSP` achieves cost at most that of every `r`-sample `s ∈ R(S)`. -/
theorem ptasCSP_cost_le_sample {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) {r : ℕ} (hr : r ≤ I.numSeqs) (s : RSample I r) :
    cspCost I (ptasCSP I r hr) ≤ cspCost I s.alignedSolution :=
  (Finset.exists_min_image Finset.univ
    (fun s' : RSample I r ↦ cspCost I s'.alignedSolution)
    (@Finset.univ_nonempty _ _ (rSample_nonempty I hr))).choose_spec.2 s (Finset.mem_univ s)

/-- Operation count model for **Algorithm 1** (`ptasCSP`, `main.tex:378`): aligning each of the
`C(t, r) * (n - l + 1)^r` samples across `t` sequences costs `t * l * (n - l + 1)` character
comparisons per sample. -/
@[expose] def ptasCSPOps (t n l r : ℕ) : ℕ :=
  (t.choose r * numSubstrings n l ^ r) * (t * l * numSubstrings n l)

/-- **Algorithm 1** runs in `O(l * (t * n)^(r + 1))` character comparisons (`main.tex:378`). -/
theorem ptasCSPOps_le (t n l r : ℕ) :
    ptasCSPOps t n l r ≤ l * (t * (n + 1)) ^ (r + 1) := by
  unfold ptasCSPOps
  have hch : t.choose r ≤ t ^ r := choose_le_pow t r
  have hsub : numSubstrings n l ≤ n + 1 := numSubstrings_le_succ n l
  have hpow : numSubstrings n l ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left hsub r
  calc (t.choose r * numSubstrings n l ^ r) * (t * l * numSubstrings n l)
      ≤ (t ^ r * (n + 1) ^ r) * (t * l * (n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hch hpow) (Nat.mul_le_mul_left (t * l) hsub)
    _ = l * ((t * (n + 1)) ^ r * (t * (n + 1))) := by rw [mul_pow]; ring
    _ = l * (t * (n + 1)) ^ (r + 1) := by rw [pow_succ]

/-- **Approximation guarantee for Algorithm 1** (`main.tex:378`, Li–Ma–Wang): for every `r ≥ 3`
and `t ≥ r`, `cost(ptasCSP I r) ≤ (1 + (4|Σ| - 4) / (√e * (√(4r + 1) - 3))) * cost(OPT)`. -/
theorem ptasCSP_approx_ratio {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) {r : ℕ} (hr3 : 3 ≤ r) (hrt : r ≤ I.numSeqs) :
    (cspCost I (ptasCSP I r hrt) : ℝ) ≤
      lmwApproxRatio (Fintype.card α) r * (cspOptCost I : ℝ) := by
  obtain ⟨optSol, hopt⟩ := exists_isOptimalSolution I
  set P := (Finset.univ : Finset (Fin I.numSeqs)).powersetCard r
  have hPcard : (P.card : ℝ) = (I.numSeqs.choose r : ℝ) := by
    simp [P, Finset.card_powersetCard]
  have hch_pos : (0 : ℝ) < (I.numSeqs.choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrt)
  have hsum_ge :
      (I.numSeqs.choose r : ℝ) * ((cspCost I (ptasCSP I r hrt) : ℝ) - (cspOptCost I : ℝ)) ≤
        ∑ U : {U : Finset (Fin I.numSeqs) // U ∈ P},
          (((cspCost I (solSample I optSol U.1
              (Finset.mem_powersetCard.mp U.2).2).alignedSolution : ℕ) : ℝ) -
            (cspOptCost I : ℝ)) := by
    have hconst : (I.numSeqs.choose r : ℝ) *
          ((cspCost I (ptasCSP I r hrt) : ℝ) - (cspOptCost I : ℝ)) =
        ∑ _U : {U : Finset (Fin I.numSeqs) // U ∈ P},
          ((cspCost I (ptasCSP I r hrt) : ℝ) - (cspOptCost I : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hPcard]
    rw [hconst]
    refine Finset.sum_le_sum fun U _ ↦ ?_
    have hle : (cspCost I (ptasCSP I r hrt) : ℝ) ≤
        (cspCost I (solSample I optSol U.1
          (Finset.mem_powersetCard.mp U.2).2).alignedSolution : ℝ) := by
      exact_mod_cast ptasCSP_cost_le_sample I hrt
        (solSample I optSol U.1 (Finset.mem_powersetCard.mp U.2).2)
    linarith
  have hsum_le := sum_solSample_excess_le I hr3 hrt optSol hopt
  have hfac_le : ((r : ℝ) / ((r : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hex_nn : 0 ≤ lmwExcessFactor (Fintype.card α) r :=
    lmwExcessFactor_nonneg Fintype.card_pos hr3
  have hcomb :
      (I.numSeqs.choose r : ℝ) * ((cspCost I (ptasCSP I r hrt) : ℝ) - (cspOptCost I : ℝ)) ≤
        (I.numSeqs.choose r : ℝ) * (lmwExcessFactor (Fintype.card α) r * (cspOptCost I : ℝ)) := by
    calc (I.numSeqs.choose r : ℝ) * ((cspCost I (ptasCSP I r hrt) : ℝ) - (cspOptCost I : ℝ))
        ≤ (I.numSeqs.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
            lmwExcessFactor (Fintype.card α) r * (cspOptCost I : ℝ) :=
          le_trans hsum_ge hsum_le
      _ ≤ (I.numSeqs.choose r : ℝ) * 1 *
            lmwExcessFactor (Fintype.card α) r * (cspOptCost I : ℝ) := by gcongr
      _ = (I.numSeqs.choose r : ℝ) * (lmwExcessFactor (Fintype.card α) r * (cspOptCost I : ℝ)) := by
          ring
  have hsub : (cspCost I (ptasCSP I r hrt) : ℝ) - (cspOptCost I : ℝ) ≤
      lmwExcessFactor (Fintype.card α) r * (cspOptCost I : ℝ) :=
    le_of_mul_le_mul_left hcomb hch_pos
  rw [lmwApproxRatio_eq_one_add]
  linarith

/-! ### Algorithm 4 (`alg:imptas`, `main.tex:383–412`) and Theorem 3 (`thm:imptas`) -/

/-- The subset `U₀ = {0, ..., r - 1} ⊆ Fin (r + k)` corresponding to the original instance
`S = {S_1, ..., S_r}` inside `S' = {S_1, ..., S_{r + k}}` (`main.tex:376, 387`). -/
@[expose] def origSubset (r k : ℕ) : Finset (Fin (r + k)) :=
  Finset.univ.image (Fin.castAdd k)

/-- `origSubset r k` has cardinality `r`. -/
theorem card_origSubset (r k : ℕ) : (origSubset r k).card = r := by
  unfold origSubset
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective r k), Finset.card_univ,
    Fintype.card_fin]

/-- The set of `r`-samples in `R(S') \ R(S)`, i.e., all `r`-samples of `I' = I.addKSeqs extra`
whose chosen sequence subset is not equal to `origSubset I.numSeqs k` (`main.tex:395`). -/
noncomputable def newRSamples {α : Type*} (I : CSPInstance α) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) : Finset (RSample (I.addKSeqs extra) I.numSeqs) :=
  @Finset.filter _ (fun s ↦ s.subset ≠ origSubset I.numSeqs k)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Membership characterization for `newRSamples`. -/
theorem mem_newRSamples {α : Type*} (I : CSPInstance α) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (s : RSample (I.addKSeqs extra) I.numSeqs) :
    s ∈ newRSamples I extra ↔ s.subset ≠ origSubset I.numSeqs k := by
  unfold newRSamples
  rw [@Finset.mem_filter]
  simp

/-- Whenever `1 ≤ I.numSeqs` and `1 ≤ k`, `R(S') \ R(S)` is nonempty. -/
theorem newRSamples_nonempty {α : Type*} (I : CSPInstance α) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (hr : 1 ≤ I.numSeqs) (hk : 1 ≤ k) :
    (newRSamples I extra).Nonempty := by
  set r := I.numSeqs
  set P := (Finset.univ : Finset (Fin (r + k))).powersetCard r
  have hch : r + 1 ≤ (r + k).choose r := by
    calc r + 1 = (r + 1).choose r := by rw [Nat.choose_succ_self_right]
      _ ≤ (r + k).choose r := Nat.choose_le_choose r (by omega)
  have hPcard : 2 ≤ P.card := by
    simp only [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    omega
  have hU0_mem : origSubset r k ∈ P :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_origSubset r k⟩
  have herase : 0 < (P.erase (origSubset r k)).card := by
    rw [Finset.card_erase_of_mem hU0_mem]
    omega
  obtain ⟨U, hU⟩ := Finset.card_pos.mp herase
  rcases Finset.mem_erase.mp hU with ⟨hne, hUP⟩
  let s : RSample (I.addKSeqs extra) r :=
    { subset := U
      card_eq := (Finset.mem_powersetCard.mp hUP).2
      pos := fun _ ↦ ⟨0, Nat.succ_pos _⟩ }
  exact ⟨s, (mem_newRSamples I extra s).mpr hne⟩

/-- Line 1 of **Algorithm 4** (`main.tex:391`):
`SOL_A' = K-BEST-ALIGN(OPT, {S_{r+1}, ..., S_t})`. -/
noncomputable def imptasSolA {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (optSol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) : CSPSolution (I.addKSeqs extra) :=
  kBestAlign I optSol extra

/-- Lines 2–10 of **Algorithm 4** (`main.tex:393–404`): `SOL_B'` minimizes `cspCost I'` over
all `r`-samples in `R(S') \ R(S)`. -/
noncomputable def imptasSolB {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) {k : ℕ} (extra : Fin k → Fin I.seqLen → α)
    (hr : 1 ≤ I.numSeqs) (hk : 1 ≤ k) : CSPSolution (I.addKSeqs extra) :=
  ((Finset.exists_min_image (newRSamples I extra)
    (fun s ↦ cspCost (I.addKSeqs extra) s.alignedSolution)
    (newRSamples_nonempty I extra hr hk)).choose).alignedSolution

/-- `imptasSolB` achieves cost at most every sample in `R(S') \ R(S)`. -/
theorem imptasSolB_cost_le_sample {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) {k : ℕ} (extra : Fin k → Fin I.seqLen → α)
    (hr : 1 ≤ I.numSeqs) (hk : 1 ≤ k)
    (s : RSample (I.addKSeqs extra) I.numSeqs) (hs : s.subset ≠ origSubset I.numSeqs k) :
    cspCost (I.addKSeqs extra) (imptasSolB I extra hr hk) ≤
      cspCost (I.addKSeqs extra) s.alignedSolution :=
  (Finset.exists_min_image (newRSamples I extra)
    (fun s' ↦ cspCost (I.addKSeqs extra) s'.alignedSolution)
    (newRSamples_nonempty I extra hr hk)).choose_spec.2 s
    ((mem_newRSamples I extra s).mpr hs)

/-- **Algorithm 4** (`alg:imptas`, `main.tex:383–412`): reoptimization PTAS for
`Reopt-CSP_{M_{k^+}}`, returning whichever of `SOL_A'` and `SOL_B'` has smaller cost. -/
noncomputable def imptasReopt {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (optSol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (hr : 1 ≤ I.numSeqs) (hk : 1 ≤ k) :
    CSPSolution (I.addKSeqs extra) :=
  if cspCost (I.addKSeqs extra) (imptasSolA I optSol extra) <
      cspCost (I.addKSeqs extra) (imptasSolB I extra hr hk) then
    imptasSolA I optSol extra
  else
    imptasSolB I extra hr hk

/-- The cost of `imptasReopt` is `min(cost(SOL_A'), cost(SOL_B'))`. -/
theorem imptasReopt_cost_eq_min {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (optSol : CSPSolution I) {k : ℕ}
    (extra : Fin k → Fin I.seqLen → α) (hr : 1 ≤ I.numSeqs) (hk : 1 ≤ k) :
    cspCost (I.addKSeqs extra) (imptasReopt I optSol extra hr hk) =
      min (cspCost (I.addKSeqs extra) (imptasSolA I optSol extra))
        (cspCost (I.addKSeqs extra) (imptasSolB I extra hr hk)) := by
  unfold imptasReopt
  split_ifs with h <;> omega

/-- Strong approximation guarantee for `SOL_B'` alone: even without relying on `SOL_A'` (whose
alignment does not in general equal `min_{R(S)}`), averaging over the `C(r + k, r) - 1` subsets
in `R(S') \ R(S)` achieves the exact Li–Ma–Wang ratio for all `r ≥ 3` and `k ≥ 1`. -/
theorem imptasSolB_approx_ratio {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) {k : ℕ} (extra : Fin k → Fin I.seqLen → α)
    (hr3 : 3 ≤ I.numSeqs) (hk : 1 ≤ k) :
    (cspCost (I.addKSeqs extra) (imptasSolB I extra (by omega) hk) : ℝ) ≤
      lmwApproxRatio (Fintype.card α) I.numSeqs * (cspOptCost (I.addKSeqs extra) : ℝ) := by
  set r := I.numSeqs
  set I' := I.addKSeqs extra
  obtain ⟨optSol', hopt'⟩ := exists_isOptimalSolution I'
  set P := (Finset.univ : Finset (Fin (r + k))).powersetCard r
  set U₀ := origSubset r k
  have hU0_mem : U₀ ∈ P :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_origSubset r k⟩
  set P' := P.erase U₀
  have hch_ge : r + 1 ≤ (r + k).choose r := by
    calc r + 1 = (r + 1).choose r := by rw [Nat.choose_succ_self_right]
      _ ≤ (r + k).choose r := Nat.choose_le_choose r (by omega)
  have hPcard : P.card = (r + k).choose r := by
    simp [P, Finset.card_powersetCard]
  have hP'card : P'.card = (r + k).choose r - 1 := by
    rw [Finset.card_erase_of_mem hU0_mem, hPcard]
  have hP'pos : (0 : ℝ) < (P'.card : ℝ) := by
    rw [hP'card]; exact Nat.cast_pos.mpr (by omega)
  -- Express excess sum over all of `P` using the subtype form from `sum_solSample_excess_le`.
  have hsum_all := sum_solSample_excess_le I' hr3 (by change r ≤ r + k; omega) optSol' hopt'
  let f : Finset (Fin (r + k)) → ℝ := fun U ↦
    if h : U.card = r then
      ((cspCost I' (solSample I' optSol' U h).alignedSolution : ℕ) : ℝ) - (cspOptCost I' : ℝ)
    else 0
  have hf_nn : ∀ U ∈ P, 0 ≤ f U := by
    intro U hU
    have hUcard : U.card = r := (Finset.mem_powersetCard.mp hU).2
    simp only [f, hUcard, ↓reduceDIte]
    have hle : (cspOptCost I' : ℝ) ≤
        (cspCost I' (solSample I' optSol' U hUcard).alignedSolution : ℝ) := by
      exact_mod_cast cspOptCost_le_cspCost I' _
    linarith
  have hsum_eq : ∑ U ∈ P, f U =
      ∑ U : {U : Finset (Fin I'.numSeqs) //
          U ∈ (Finset.univ : Finset (Fin I'.numSeqs)).powersetCard r},
        (((cspCost I' (solSample I' optSol' U.1
            (Finset.mem_powersetCard.mp U.2).2).alignedSolution : ℕ) : ℝ) -
          (cspOptCost I' : ℝ)) := by
    rw [← Finset.sum_coe_sort P f]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hUcard : U.1.card = r := (Finset.mem_powersetCard.mp U.2).2
    simp [f, hUcard]
  have hsum_P'_le : ∑ U ∈ P', f U ≤ ∑ U ∈ P, f U :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset U₀ P) fun U hU _ ↦ hf_nn U hU
  have hsum_P'_ge :
      (P'.card : ℝ) * ((cspCost I' (imptasSolB I extra (by omega) hk) : ℝ) -
          (cspOptCost I' : ℝ)) ≤ ∑ U ∈ P', f U := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun U hU ↦ ?_
    rcases Finset.mem_erase.mp hU with ⟨hne, hUP⟩
    have hUcard : U.card = r := (Finset.mem_powersetCard.mp hUP).2
    simp only [f, hUcard, ↓reduceDIte]
    have hle : (cspCost I' (imptasSolB I extra (by omega) hk) : ℝ) ≤
        (cspCost I' (solSample I' optSol' U hUcard).alignedSolution : ℝ) := by
      exact_mod_cast imptasSolB_cost_le_sample I extra (by omega) hk
        (solSample I' optSol' U hUcard) hne
    linarith
  -- Key cancellation: `C(r + k, r) * (r / (r + 1)) ≤ C(r + k, r) - 1 = P'.card`.
  have hcancel :
      ((r + k).choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) ≤ (P'.card : ℝ) := by
    rw [hP'card, Nat.cast_sub (by omega : 1 ≤ (r + k).choose r), Nat.cast_one]
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hr1_pos]
    have hch_r : (r : ℝ) + 1 ≤ ((r + k).choose r : ℝ) := by exact_mod_cast hch_ge
    nlinarith
  have hex_nn : 0 ≤ lmwExcessFactor (Fintype.card α) r * (cspOptCost I' : ℝ) :=
    mul_nonneg (lmwExcessFactor_nonneg Fintype.card_pos hr3) (Nat.cast_nonneg _)
  have hcomb :
      (P'.card : ℝ) * ((cspCost I' (imptasSolB I extra (by omega) hk) : ℝ) - (cspOptCost I' : ℝ)) ≤
        (P'.card : ℝ) * (lmwExcessFactor (Fintype.card α) r * (cspOptCost I' : ℝ)) := by
    calc (P'.card : ℝ) * ((cspCost I' (imptasSolB I extra (by omega) hk) : ℝ) -
            (cspOptCost I' : ℝ))
        ≤ ∑ U ∈ P', f U := hsum_P'_ge
      _ ≤ ∑ U ∈ P, f U := hsum_P'_le
      _ ≤ ((r + k).choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
            lmwExcessFactor (Fintype.card α) r * (cspOptCost I' : ℝ) := by
          rw [hsum_eq]; exact hsum_all
      _ = (((r + k).choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1))) *
            (lmwExcessFactor (Fintype.card α) r * (cspOptCost I' : ℝ)) := by ring
      _ ≤ (P'.card : ℝ) * (lmwExcessFactor (Fintype.card α) r * (cspOptCost I' : ℝ)) :=
          mul_le_mul_of_nonneg_right hcancel hex_nn
  have hsub : (cspCost I' (imptasSolB I extra (by omega) hk) : ℝ) - (cspOptCost I' : ℝ) ≤
      lmwExcessFactor (Fintype.card α) r * (cspOptCost I' : ℝ) :=
    le_of_mul_le_mul_left hcomb hP'pos
  rw [lmwApproxRatio_eq_one_add]
  linarith

/-- **Theorem 3** (`thm:imptas`, approximation ratio, `main.tex:414–416`):
for every `Reopt-CSP_{M_{k^+}}` instance (`r = |S| ≥ 3`, `k = |S' \ S| ≥ 1`, `t = r + k`),
Algorithm 4 (`imptasReopt`) outputs a feasible solution satisfying the Li–Ma–Wang ratio
`cost(SOL') ≤ (1 + (4|Σ| - 4) / (√e * (√(4r + 1) - 3))) * cost(OPT')`. -/
theorem imptasReopt_approx_ratio {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {k : ℕ} (inst : ReoptCSPKPlusInstance α k) (hr3 : 3 ≤ inst.orig.numSeqs) (hk : 1 ≤ k) :
    (cspCost (inst.orig.addKSeqs inst.extra)
        (imptasReopt inst.orig (bestAlignSolution inst.orig inst.optPat)
          inst.extra (by omega) hk) : ℝ) ≤
      lmwApproxRatio (Fintype.card α) inst.orig.numSeqs *
        (cspOptCost (inst.orig.addKSeqs inst.extra) : ℝ) := by
  have hmin : cspCost (inst.orig.addKSeqs inst.extra)
        (imptasReopt inst.orig (bestAlignSolution inst.orig inst.optPat)
          inst.extra (by omega) hk) ≤
      cspCost (inst.orig.addKSeqs inst.extra)
        (imptasSolB inst.orig inst.extra (by omega) hk) := by
    rw [imptasReopt_cost_eq_min]
    exact min_le_right _ _
  have hmin' : (cspCost (inst.orig.addKSeqs inst.extra)
        (imptasReopt inst.orig (bestAlignSolution inst.orig inst.optPat)
          inst.extra (by omega) hk) : ℝ) ≤
      (cspCost (inst.orig.addKSeqs inst.extra)
        (imptasSolB inst.orig inst.extra (by omega) hk) : ℝ) := by exact_mod_cast hmin
  exact le_trans hmin' (imptasSolB_approx_ratio inst.orig inst.extra hr3 hk)

/-- Operation count model for **Algorithm 4** (`imptasReopt`, `main.tex:416, 422`):
`K-BEST-ALIGN` for `SOL_A'` (`k * l * (n - l + 1)`) plus enumerating all
`(C(r + k, r) - 1) * (n - l + 1)^r` samples in `R(S') \ R(S)` and aligning each across `t = r + k`
sequences (`(r + k) * l * (n - l + 1)` comparisons per sample). -/
@[expose] def imptasReoptOps (r k n l : ℕ) : ℕ :=
  kBestAlignOps k n l +
    (((r + k).choose r - 1) * numSubstrings n l ^ r) * ((r + k) * l * numSubstrings n l)

/-- **Theorem 3** (`thm:imptas`, fixed-`r` running time, `main.tex:416`):
for any fixed sampling size `r ≥ 1` and any `k ≥ 1` (`t = r + k`, so `k = t - r`), Algorithm 4
performs at most `((r + 1)^r + 1) * (l * t * (n + 1) * ((t - r) * (n + 1))^r)` character
comparisons, i.e., `O_r(l * t * n * ((t - r) * n)^r)`. -/
theorem imptasReoptOps_le {r k : ℕ} (hk : 1 ≤ k) (n l : ℕ) :
    imptasReoptOps r k n l ≤
      ((r + 1) ^ r + 1) * (l * (r + k) * (n + 1) * (k * (n + 1)) ^ r) := by
  unfold imptasReoptOps
  have hsub : numSubstrings n l ≤ n + 1 := numSubstrings_le_succ n l
  have hA : kBestAlignOps k n l ≤ l * (r + k) * (n + 1) * (k * (n + 1)) ^ r := by
    have hkA := kBestAlignOps_le k n l
    have hpow1 : 1 ≤ (k * (n + 1)) ^ r := Nat.one_le_pow r _ (Nat.mul_pos hk (Nat.succ_pos n))
    have hkr : k ≤ r + k := Nat.le_add_left k r
    calc kBestAlignOps k n l
        ≤ k * l * (n + 1) := hkA
      _ = l * k * (n + 1) := by ring
      _ ≤ l * (r + k) * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left l hkr)
      _ = l * (r + k) * (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ l * (r + k) * (n + 1) * (k * (n + 1)) ^ r :=
          Nat.mul_le_mul_left _ hpow1
  have hB : (((r + k).choose r - 1) * numSubstrings n l ^ r) * ((r + k) * l * numSubstrings n l) ≤
      (r + 1) ^ r * (l * (r + k) * (n + 1) * (k * (n + 1)) ^ r) := by
    have hch1 : (r + k).choose r - 1 ≤ (r + k).choose r := Nat.sub_le _ 1
    have hch2 : (r + k).choose r ≤ (r + k) ^ r := choose_le_pow (r + k) r
    have htk : r + k ≤ (r + 1) * k := by
      have : r ≤ r * k := Nat.le_mul_of_pos_right r hk
      nlinarith
    have hch3 : (r + k).choose r - 1 ≤ (r + 1) ^ r * k ^ r := by
      calc (r + k).choose r - 1 ≤ (r + k) ^ r := le_trans hch1 hch2
        _ ≤ ((r + 1) * k) ^ r := Nat.pow_le_pow_left htk r
        _ = (r + 1) ^ r * k ^ r := mul_pow _ _ _
    have hpow : numSubstrings n l ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left hsub r
    calc (((r + k).choose r - 1) * numSubstrings n l ^ r) * ((r + k) * l * numSubstrings n l)
        ≤ (((r + 1) ^ r * k ^ r) * (n + 1) ^ r) * ((r + k) * l * (n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hch3 hpow) (Nat.mul_le_mul_left ((r + k) * l) hsub)
      _ = (r + 1) ^ r * (l * (r + k) * (n + 1) * (k * (n + 1)) ^ r) := by
          rw [mul_pow]; ring
  calc kBestAlignOps k n l +
          (((r + k).choose r - 1) * numSubstrings n l ^ r) * ((r + k) * l * numSubstrings n l)
      ≤ l * (r + k) * (n + 1) * (k * (n + 1)) ^ r +
          (r + 1) ^ r * (l * (r + k) * (n + 1) * (k * (n + 1)) ^ r) := Nat.add_le_add hA hB
    _ = ((r + 1) ^ r + 1) * (l * (r + k) * (n + 1) * (k * (n + 1)) ^ r) := by ring

/-- Combined **Theorem 3** (`thm:imptas`, `main.tex:414–416`): both the exact Li–Ma–Wang
approximation ratio and the fixed-`r` running-time bound `O_r(l * t * n * ((t - r) * n)^r)`. -/
theorem theorem3_imptas {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {k : ℕ} (inst : ReoptCSPKPlusInstance α k) (hr3 : 3 ≤ inst.orig.numSeqs) (hk : 1 ≤ k) :
    (cspCost (inst.orig.addKSeqs inst.extra)
        (imptasReopt inst.orig (bestAlignSolution inst.orig inst.optPat)
          inst.extra (by omega) hk) : ℝ) ≤
      lmwApproxRatio (Fintype.card α) inst.orig.numSeqs *
        (cspOptCost (inst.orig.addKSeqs inst.extra) : ℝ) ∧
    imptasReoptOps inst.orig.numSeqs k inst.orig.seqLen inst.orig.patLen ≤
      ((inst.orig.numSeqs + 1) ^ inst.orig.numSeqs + 1) *
        (inst.orig.patLen * (inst.orig.numSeqs + k) * (inst.orig.seqLen + 1) *
          (k * (inst.orig.seqLen + 1)) ^ inst.orig.numSeqs) :=
  ⟨imptasReopt_approx_ratio inst hr3 hk,
    imptasReoptOps_le hk inst.orig.seqLen inst.orig.patLen⟩

/-! ### Formalization-note witnesses for Section 4.3 (`main.tex:416, 420, 422`) -/

/-- Witness refuting the intermediate proof claim in `main.tex:420` that
`cost(SOL_A) = min_{s ∈ R(S)} cost(align(S', s))`. Using the exact 5-sequence binary instance of
Example 1 (`r = 4`, `k = 1`, `main.tex:291–306`), `SOL_A' = K-BEST-ALIGN(OPT, {S_5})` has cost
`4`, while an explicit `4`-sample `s ∈ R(S)` (`subset = origSubset 4 1`) has consensus `BBBB` and
aligned cost `≤ 1 < 4` on `S'`. (Theorem 3's approximation ratio nevertheless holds
unconditionally via `SOL_B'`.) -/
theorem imptas_solA_gt_min_RS :
    ∃ (I : CSPInstance (Fin 2)) (optSol : CSPSolution I)
      (extra : Fin 1 → Fin I.seqLen → Fin 2) (s : RSample (I.addKSeqs extra) I.numSeqs),
      I.numSeqs = 4 ∧ IsOptimalSolution I optSol ∧
      s.subset = origSubset I.numSeqs 1 ∧
      cspCost (I.addKSeqs extra) s.alignedSolution <
        cspCost (I.addKSeqs extra) (imptasSolA I optSol extra) := by
  let I : CSPInstance (Fin 2) :=
    { numSeqs := 4
      seqLen := 8
      patLen := 4
      patLen_le := by decide
      seqs := fun i j ↦
        match i.1 with
        | 0 => if j.1 < 4 then 0 else 1
        | 1 => if j.1 < 4 then 1 else 0
        | 2 => if j.1 < 4 then 0 else if j.1 < 7 then 1 else 0
        | _ => if j.1 < 4 then 1 else 0 }
  let optSol : CSPSolution I := fun i ↦
    match i.1 with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨4, by decide⟩
  let extra : Fin 1 → Fin I.seqLen → Fin 2 := fun _ _ ↦ 1
  let I' := I.addKSeqs extra
  let patA : Fin 4 → Fin 2 := fun _ ↦ 0
  let patB : Fin 4 → Fin 2 := fun _ ↦ 1
  have hocc_opt : ∀ i : Fin 4, I.occ optSol i = patA := by
    intro i; fin_cases i <;> funext j <;> fin_cases j <;> decide
  have hopt_cost0 : cspCost I optSol = 0 := by
    have hle : cspCost I optSol ≤ totalHammingDist I patA optSol :=
      cspCost_le_totalHammingDist I optSol patA
    have h0 : totalHammingDist I patA optSol = 0 := by
      rw [totalHammingDist_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hocc_opt i, hammingDist_self]
    omega
  have hisOpt : IsOptimalSolution I optSol := by
    rw [isOptimalSolution_iff]
    have h1 := cspOptCost_le_cspCost I optSol
    omega
  have hcons_opt : consensus (I.occ optSol) = patA := by
    funext j
    have h1 : colCount (I.occ optSol) j 0 = 4 := by
      rw [colCount_eq_card]
      have hf : (Finset.univ.filter fun i : Fin 4 ↦ I.occ optSol i j = 0) = Finset.univ := by
        ext i; simp [hocc_opt i, patA]
      rw [hf]; decide
    have h2 : colCount (I.occ optSol) j 1 = 0 := by
      rw [colCount_eq_card]
      have hf : (Finset.univ.filter fun i : Fin 4 ↦ I.occ optSol i j = 1) = ∅ := by
        ext i; simp [hocc_opt i, patA]
      rw [hf]; decide
    have hge := colCount_le_consensus (I.occ optSol) j 0
    have hfin : consensus (I.occ optSol) j = 0 ∨ consensus (I.occ optSol) j = 1 := by
      generalize consensus (I.occ optSol) j = c; fin_cases c <;> simp
    rcases hfin with h0 | h1'
    · exact h0
    · rw [h1', h2, h1] at hge; omega
  let posB : Fin 4 → Fin (numSubstrings 8 4) := fun i ↦
    match i.1 with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  let s : RSample I' I.numSeqs :=
    { subset := origSubset I.numSeqs 1
      card_eq := card_origSubset I.numSeqs 1
      pos := posB }
  refine ⟨I, optSol, extra, s, rfl, hisOpt, rfl, ?_⟩
  have hemb : (origSubset 4 1).orderEmbOfFin (card_origSubset 4 1) =
      Fin.castAddOrderEmb (n := 4) (m := 1) :=
    (Finset.orderEmbOfFin_unique' (f := Fin.castAddOrderEmb (n := 4) (m := 1))
      (card_origSubset 4 1)
      (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))).symm
  have hconsB : s.consensus = patB := by
    funext j
    have hsub_eq : ∀ k : Fin 4,
        s.substrings k = substringAt (I.seqs k) I.patLen_le (posB k) := by
      intro k
      unfold RSample.substrings
      change substringAt (I'.seqs ((origSubset 4 1).orderEmbOfFin (card_origSubset 4 1) k))
          I'.patLen_le (posB k) = _
      rw [hemb]
      change substringAt (Fin.append I.seqs extra (Fin.castAdd 1 k)) I.patLen_le (posB k) = _
      rw [Fin.append_left]
    have hcol1 : 3 ≤ colCount s.substrings j 1 := by
      have heq : colCount s.substrings j 1 =
          (Finset.univ.filter fun k : Fin 4 ↦
            substringAt (I.seqs k) I.patLen_le (posB k) j = 1).card := by
        rw [colCount_eq_card]; congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_eq k]
      rw [heq]; fin_cases j <;> decide
    have hcol0 : colCount s.substrings j 0 ≤ 1 := by
      have heq : colCount s.substrings j 0 =
          (Finset.univ.filter fun k : Fin 4 ↦
            substringAt (I.seqs k) I.patLen_le (posB k) j = 0).card := by
        rw [colCount_eq_card]; congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_eq k]
      rw [heq]; fin_cases j <;> decide
    have hge : colCount s.substrings j 1 ≤ colCount s.substrings j (s.consensus j) :=
      colCount_le_consensus s.substrings j 1
    have hfin : s.consensus j = 0 ∨ s.consensus j = 1 := by
      generalize s.consensus j = c; fin_cases c <;> simp
    rcases hfin with h0 | h1
    · rw [h0] at hge; omega
    · exact h1
  have hs_le1 : cspCost I' s.alignedSolution ≤ 1 := by
    calc cspCost I' s.alignedSolution
        ≤ patternCost I' s.consensus := cspCost_bestAlignSolution_le I' _
      _ = patternCost I' patB := by rw [hconsB]
      _ ≤ 1 := by
          let solB : CSPSolution I' := fun i ↦
            match i.1 with
            | 0 => ⟨4, by decide⟩
            | 1 => ⟨0, by decide⟩
            | 2 => ⟨3, by decide⟩
            | 3 => ⟨0, by decide⟩
            | _ => ⟨0, by decide⟩
          have htot : totalHammingDist I' patB solB = 1 := by decide
          exact le_trans (patternCost_le_totalHammingDist I' patB solB) (le_of_eq htot)
  -- `imptasSolA` keeps the `4` copies of `AAAA` and appends `BBBB` from `S_5`, giving cost `4`.
  have hsolA_eq4 : cspCost I' (imptasSolA I optSol extra) = 4 := by
    let solA := imptasSolA I optSol extra
    have hocc_lt : ∀ i : Fin 4, I'.occ solA (Fin.castAdd 1 i) = patA := by
      intro i
      change substringAt ((I.addKSeqs extra).seqs (Fin.castAdd 1 i)) I.patLen_le
          (kBestAlign I optSol extra (Fin.castAdd 1 i)) = patA
      rw [CSPInstance.addKSeqs_seqs_castAdd, kBestAlign_castAdd]
      exact hocc_opt i
    have hocc_last : I'.occ solA (Fin.natAdd 4 (0 : Fin 1)) = patB := by
      funext j
      change substringAt ((I.addKSeqs extra).seqs (Fin.natAdd 4 0)) I.patLen_le
          (kBestAlign I optSol extra (Fin.natAdd 4 0)) j = patB j
      rw [CSPInstance.addKSeqs_seqs_natAdd]
      rfl
    have hcol0 : ∀ j : Fin 4, colCount (I'.occ solA) j 0 = 4 := by
      intro j
      change (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ solA i j = 0).card = 4
      have hf : (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ solA i j = 0) =
          Finset.univ.image (Fin.castAdd 1) := by
        ext i
        refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          have hk : I'.occ solA (Fin.castAdd 1 k) j = 0 := congrFun (hocc_lt k) j
          exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ hk⟩
        · have hk0 : k = 0 := Subsingleton.elim k 0
          subst hk0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          have hl : I'.occ solA (Fin.natAdd 4 0) j = 1 := congrFun hocc_last j
          rw [hl]
          refine ⟨fun h ↦ absurd h (by decide), ?_⟩
          rintro ⟨m, hm⟩
          have := congrArg Fin.val hm
          simp at this
          omega
      rw [hf, Finset.card_image_of_injective _ (Fin.castAdd_injective 4 1)]
      decide
    have hcol1 : ∀ j : Fin 4, colCount (I'.occ solA) j 1 = 1 := by
      intro j
      change (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ solA i j = 1).card = 1
      have hf : (Finset.univ.filter fun i : Fin (4 + 1) ↦ I'.occ solA i j = 1) =
          {Fin.natAdd 4 (0 : Fin 1)} := by
        ext i
        refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          have hk : I'.occ solA (Fin.castAdd 1 k) j = 0 := congrFun (hocc_lt k) j
          rw [hk]
          refine ⟨fun h ↦ absurd h (by decide), fun hm ↦ ?_⟩
          have := congrArg Fin.val hm
          simp at this
          omega
        · have hk0 : k = 0 := Subsingleton.elim k 0
          subst hk0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
          exact congrFun hocc_last j
      rw [hf, Finset.card_singleton]
    have hconsA : consensus (I'.occ solA) = patA := by
      funext j
      have hge := colCount_le_consensus (I'.occ solA) j 0
      have hfin : consensus (I'.occ solA) j = 0 ∨ consensus (I'.occ solA) j = 1 := by
        generalize consensus (I'.occ solA) j = c; fin_cases c <;> simp
      rcases hfin with h0 | h1
      · exact h0
      · rw [h1, hcol1 j, hcol0 j] at hge; omega
    rw [cspCost_eq_totalHammingDist_consensus, totalHammingDist_eq_familyHammingDist,
      familyHammingDist_eq_sum_sub_colCount, hconsA]
    have hsum : ∑ j : Fin 4, (5 - colCount (I'.occ solA) j (patA j)) = ∑ _j : Fin 4, 1 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [patA]; rw [hcol0 j]
    change ∑ j : Fin 4, (5 - colCount (I'.occ solA) j (patA j)) = 4
    rw [hsum]
    decide
  change cspCost I' s.alignedSolution < cspCost I' (imptasSolA I optSol extra)
  omega

/-- Witness showing that the uniform-in-`r` freshman's-dream step `(tn)^r - (rn)^r = O(((t-r)n)^r)`
in `main.tex:422` fails when `r` is not held fixed: at `k = t - r = 1`, the number of non-original
`r`-subsets is `C(r + 1, r) - 1 = r`, which exceeds `C * 1^r` for every constant `C`; and
`((r + 1) * n)^r - (r * n)^r > n^r` for every `r ≥ 2, n ≥ 1`. -/
theorem imptas_freshmans_dream_fails :
    (∀ C : ℕ, ∃ r : ℕ, 3 ≤ r ∧ C * ((r + 1) - r) ^ r < (r + 1).choose r - 1) ∧
    (∀ r n : ℕ, 2 ≤ r → 1 ≤ n → ((r + 1 - r) * n) ^ r < ((r + 1) * n) ^ r - (r * n) ^ r) := by
  constructor
  · intro C
    refine ⟨C + 3, by omega, ?_⟩
    have hsub : C + 3 + 1 - (C + 3) = 1 := by omega
    rw [hsub, one_pow, mul_one, Nat.choose_succ_self_right]
    omega
  · intro r n hr hn
    have hsub : r + 1 - r = 1 := by omega
    rw [hsub, one_mul]
    have hpow_pos : 0 < n ^ r := Nat.pow_pos hn
    have hgt_gen : ∀ k m : ℕ, 2 ≤ k → 2 ≤ m → m ^ k + 1 < (m + 1) ^ k := by
      intro k
      induction k with
      | zero => intro _ hk; omega
      | succ k ih =>
        intro m hk hm
        by_cases hk1 : k = 1
        · subst hk1; change m ^ 2 + 1 < (m + 1) ^ 2; nlinarith
        · have hprev := ih m (by omega) hm
          have h1 : (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := pow_succ' _ _
          have h2 : m ^ (k + 1) = m * m ^ k := pow_succ' _ _
          have h3 : 1 ≤ m ^ k := Nat.one_le_pow k m (by omega)
          nlinarith
    have hgt : r ^ r + 1 < (r + 1) ^ r := hgt_gen r r hr hr
    have hmul : (r ^ r + 1) * n ^ r < (r + 1) ^ r * n ^ r :=
      Nat.mul_lt_mul_of_pos_right hgt hpow_pos
    rw [add_mul, one_mul] at hmul
    rw [mul_pow, mul_pow]
    exact Nat.lt_sub_of_add_lt (by omega)

/-- Witness showing why `r ≥ 3` is required in the Li–Ma–Wang formula (`main.tex:378, 416`):
for `r = 1` the denominator factor `√(4r + 1) - 3` is strictly negative, and for `r = 2` it
vanishes (`√9 - 3 = 0`). -/
theorem lmwApproxRatio_nonpos_denom_of_r_le_two :
    Real.sqrt (4 * (1 : ℝ) + 1) - 3 < 0 ∧ Real.sqrt (4 * (2 : ℝ) + 1) - 3 = 0 := by
  constructor
  · have hlt : Real.sqrt (4 * (1 : ℝ) + 1) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · have h9 : 4 * (2 : ℝ) + 1 = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num), sub_self]

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3** (`theorem3_imptas`):
a concrete binary instance (`|Σ| = 2`, `r = 3`, `k = 1`, `n = 4`, `l = 2`) with positive optimal
cost `cspOptCost I' > 0`, satisfying all hypotheses of `theorem3_imptas`. -/
theorem imptasReopt_nonvacuity_witness :
    ∃ (inst : ReoptCSPKPlusInstance (Fin 2) 1),
      3 ≤ inst.orig.numSeqs ∧ 1 ≤ 1 ∧ 0 < cspOptCost (inst.orig.addKSeqs inst.extra) := by
  let I : CSPInstance (Fin 2) :=
    { numSeqs := 3
      seqLen := 4
      patLen := 2
      patLen_le := by decide
      seqs := fun i j ↦
        if i.1 = 0 then (if j.1 < 2 then 0 else 1)
        else if i.1 = 1 then 0
        else 1 }
  obtain ⟨optPat, hopt⟩ := exists_isOptimalPattern I
  let extra : Fin 1 → Fin I.seqLen → Fin 2 := fun _ j ↦ if j.1 = 0 then 0 else 1
  have hinj : Function.Injective extra := fun a b _ ↦ Subsingleton.elim a b
  have hnotmem : ∀ (j : Fin 1) (i : Fin I.numSeqs), I.seqs i ≠ extra j := by
    intro j i heq
    fin_cases i
    · exact absurd (congrFun heq ⟨1, by decide⟩) (by decide)
    · exact absurd (congrFun heq ⟨1, by decide⟩) (by decide)
    · exact absurd (congrFun heq ⟨0, by decide⟩) (by decide)
  refine ⟨⟨I, optPat, hopt, extra, hinj, hnotmem⟩, le_rfl, le_rfl, ?_⟩
  let I' := I.addKSeqs extra
  change 0 < cspOptCost I'
  obtain ⟨v, hv⟩ := exists_isOptimalPattern I'
  by_contra hnot
  have hzero : patternCost I' v = 0 := by
    have : patternCost I' v = cspOptCost I' := (isOptimalPattern_iff I' v).mp hv
    omega
  have hall := (patternCost_eq_zero_iff I' v).mp hzero
  obtain ⟨p1, hp1⟩ := (bestAlignDist_eq_zero_iff _ _ _).mp (hall ⟨1, by decide⟩)
  obtain ⟨p2, hp2⟩ := (bestAlignDist_eq_zero_iff _ _ _).mp (hall ⟨2, by decide⟩)
  have hv0 : v ⟨0, by decide⟩ = 0 := by
    have h := congrFun hp1 ⟨0, by decide⟩
    have hseq : I'.seqs ⟨1, by decide⟩ = I.seqs ⟨1, by decide⟩ := by
      change Fin.append I.seqs extra (Fin.castAdd 1 ⟨1, by decide⟩) = _
      rw [Fin.append_left]
    rw [← h, substringAt_apply, hseq]; rfl
  have hv1 : v ⟨0, by decide⟩ = 1 := by
    have h := congrFun hp2 ⟨0, by decide⟩
    have hseq : I'.seqs ⟨2, by decide⟩ = I.seqs ⟨2, by decide⟩ := by
      change Fin.append I.seqs extra (Fin.castAdd 1 ⟨2, by decide⟩) = _
      rw [Fin.append_left]
    rw [← h, substringAt_apply, hseq]; rfl
  exact absurd (hv0.symm.trans hv1) (by decide)

end Papers.arxiv_1603_02457
