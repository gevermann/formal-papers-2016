module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vangipuram Radhakrishna, P. V. Kumar, V.
   Janaki, "A Novel Approach for Mining Similarity Profiled Temporal Association Patterns",
   arXiv:1604.05272, https://arxiv.org/abs/1604.05272. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1604_05272.Defs
public import Papers.arxiv_1604_05272.SupportBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ULB/LLB/LB Distance Bounds, Anti-Monotone Pruning, Single-Scan Algorithm, and Formalization Notes

Formalizes the ULB, LLB, and LB distance bounds (§3.7.2–3.7.4), the anti-monotone ULB pruning
principle, the level-wise single-scan candidate-mining algorithm (§3.5–3.6), and compiling
counterexamples plus sharp repairs for the three mathematical discrepancies identified in
`arXiv:1604.05272`.

## Main definitions

* `levelRetained`: level-`k` ULB-retained candidate itemsets constructed recursively from
  singleton support sequences alone (§3.5 Steps 3–5).
* `mineCandidates`: full repaired single-scan candidate output across levels `k = 1, ..., |I|`
  (§3.5 Steps 3–6, using the sharp Euclidean lower bound `euclideanLbDist`).

## Main results

* `ulbDist_eq_sqrt_sum_filter`, `llbDist_eq_sqrt_sum_filter`: exact equivalence of `ulbDist` and
  `llbDist` with Euclidean distances on the filtered subsequences `{t | U t < R t}` and
  `{t | R t < L t}` (§3.7.2–3.7.3).
* `euclideanLbDist_le_dist`, `exists_mem_Icc_dist_eq_euclideanLbDist`: soundness and exact
  attainability of `euclideanLbDist R L U = √(ULB² + LLB²)` as the box distance from `R` to
  `[L, U]`.
* `dist_le_euclideanUbDist`: sound single-scan upper distance bound certifying true similarity.
* `paperLbDist_eq_euclideanLbDist_of_zero`, `euclideanLbDist_le_paperLbDist`,
  `paperLbDist_le_sqrt_two_mul_euclideanLbDist`: exact comparison between Equation (10)
  `ULB + LLB` and `√(ULB² + LLB²)`.
* `TemporalDatabase.not_isTemporallySimilar_of_ulbDist_gt`: soundness of ULB anti-monotone
  superset pruning.
* `mem_levelRetained_iff`, `mem_mineCandidates_iff`, `isTemporallySimilar_mem_mineCandidates`,
  `mem_mineCandidates_singleton_iff`: complete characterization and 100% recall (zero false
  negatives) of the repaired single-scan mining algorithm.
* `paperLbDist_not_lower_bound`: compiling counterexample on a 2-item, 2-slot database refuting
  Equation (10) (`LB = ULB + LLB`) as a lower bound on Euclidean distance (`paper.md:194,237`).
* `temporal_similarity_not_downward_closed` and `llb_exceeds_threshold_not_anti_monotone`:
  compiling counterexamples refuting downward closure of true temporal similarity and of `LB ≤ θ`
  (`paper.md:82,198-200,539`).
* `single_scan_indistinguishability` and `lb_le_threshold_not_sufficient_for_similarity`:
  compiling proof that two databases with identical positive and negative singleton support
  sequences can disagree on the true similarity of a size-2 pattern, showing `LB ≤ θ` is
  necessary but not sufficient without verifying true support (`paper.md:119-120,145,163`).
-/

public section

namespace Papers.arxiv_1604_05272

universe u v

private lemma euclideanSpace_le_iff {τ : Type v} {u v : EuclideanSpace ℝ τ} :
    u ≤ v ↔ ∀ t : τ, u t ≤ v t := by
  rfl

section DistanceProperties

variable {τ : Type v} [Fintype τ]

/-- Exact subsequence characterization of `ulbDist` (§3.7.2): Euclidean distance restricted to
time slots where `R t > U t`. -/
public theorem ulbDist_eq_sqrt_sum_filter (R U : EuclideanSpace ℝ τ) :
    ulbDist R U =
      Real.sqrt (∑ t ∈ Finset.univ.filter (fun t : τ ↦ U t < R t), (R t - U t) ^ 2) := by
  classical
  rw [ulbDist_eq_sqrt_sum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro t _
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), zero_pow (by norm_num)]

/-- Exact subsequence characterization of `llbDist` (§3.7.3): Euclidean distance restricted to
time slots where `R t < L t`. -/
public theorem llbDist_eq_sqrt_sum_filter (R L : EuclideanSpace ℝ τ) :
    llbDist R L =
      Real.sqrt (∑ t ∈ Finset.univ.filter (fun t : τ ↦ R t < L t), (L t - R t) ^ 2) := by
  classical
  rw [llbDist_eq_sqrt_sum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro t _
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), zero_pow (by norm_num)]

/-- Squared formula for `ulbDist`. -/
public theorem ulbDist_sq (R U : EuclideanSpace ℝ τ) :
    ulbDist R U ^ 2 = ∑ t : τ, (max (R t - U t) 0) ^ 2 := by
  rw [ulbDist_eq_sqrt_sum]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

/-- Squared formula for `llbDist`. -/
public theorem llbDist_sq (R L : EuclideanSpace ℝ τ) :
    llbDist R L ^ 2 = ∑ t : τ, (max (L t - R t) 0) ^ 2 := by
  rw [llbDist_eq_sqrt_sum]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

/-- Squared formula for `euclideanLbDist`. -/
public theorem euclideanLbDist_sq (R L U : EuclideanSpace ℝ τ) :
    euclideanLbDist R L U ^ 2 =
      ∑ t : τ, ((max (R t - U t) 0) ^ 2 + (max (L t - R t) 0) ^ 2) := by
  rw [euclideanLbDist_eq_sqrt, Real.sq_sqrt (by positivity), ulbDist_sq, llbDist_sq,
    Finset.sum_add_distrib]

/-- Anti-monotonicity of `ulbDist` in the upper-bound sequence `U`: smaller `U` produces larger
`ULB` distance. -/
public theorem ulbDist_antitone (R : EuclideanSpace ℝ τ) {U₁ U₂ : EuclideanSpace ℝ τ}
    (hU : U₁ ≤ U₂) :
    ulbDist R U₂ ≤ ulbDist R U₁ := by
  rw [euclideanSpace_le_iff] at hU
  rw [ulbDist_eq_sqrt_sum, ulbDist_eq_sqrt_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum ?_)
  intro t _
  have hmax : max (R t - U₂ t) 0 ≤ max (R t - U₁ t) 0 :=
    max_le_max_right 0 (by linarith [hU t])
  exact pow_le_pow_left₀ (le_max_right _ _) hmax 2

/-- Monotonicity of `llbDist` in the lower-bound sequence `L`: larger `L` produces larger `LLB`
distance. -/
public theorem llbDist_mono (R : EuclideanSpace ℝ τ) {L₁ L₂ : EuclideanSpace ℝ τ}
    (hL : L₁ ≤ L₂) :
    llbDist R L₁ ≤ llbDist R L₂ := by
  rw [euclideanSpace_le_iff] at hL
  rw [llbDist_eq_sqrt_sum, llbDist_eq_sqrt_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum ?_)
  intro t _
  have hmax : max (L₁ t - R t) 0 ≤ max (L₂ t - R t) 0 :=
    max_le_max_right 0 (by linarith [hL t])
  exact pow_le_pow_left₀ (le_max_right _ _) hmax 2

/-- **Soundness of `euclideanLbDist`** (repaired Equation 10): for any support sequence `S`
satisfying `L ≤ S ≤ U`, the Euclidean box lower bound satisfies
`euclideanLbDist R L U ≤ dist S R`. -/
public theorem euclideanLbDist_le_dist {R L S U : EuclideanSpace ℝ τ}
    (hLS : L ≤ S) (hSU : S ≤ U) :
    euclideanLbDist R L U ≤ dist S R := by
  rw [euclideanSpace_le_iff] at hLS hSU
  rw [euclideanLbDist_eq_sqrt, ulbDist_sq, llbDist_sq, ← Finset.sum_add_distrib,
    EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum ?_)
  intro t _
  rw [Real.dist_eq, sq_abs]
  have h1 : L t ≤ S t := hLS t
  have h2 : S t ≤ U t := hSU t
  by_cases hRU : U t < R t
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_pow (by norm_num), add_zero]
    have hle : R t - U t ≤ R t - S t := by linarith
    have hsq : (R t - U t) ^ 2 ≤ (R t - S t) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hle 2
    nlinarith
  · by_cases hLR : R t < L t
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_pow (by norm_num), zero_add]
      have hle : L t - R t ≤ S t - R t := by linarith
      exact pow_le_pow_left₀ (by linarith) hle 2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith

/-- Soundness of `ulbDist` as a lower bound on true Euclidean distance when `S ≤ U`. -/
public theorem ulbDist_le_dist {R S U : EuclideanSpace ℝ τ} (hSU : S ≤ U) :
    ulbDist R U ≤ dist S R := by
  have h1 : ulbDist R U ≤ euclideanLbDist R S U := by
    rw [euclideanLbDist_eq_sqrt]
    calc
      ulbDist R U = Real.sqrt (ulbDist R U ^ 2) := (Real.sqrt_sq (ulbDist_nonneg R U)).symm
      _ ≤ Real.sqrt (ulbDist R U ^ 2 + llbDist R S ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact h1.trans (euclideanLbDist_le_dist le_rfl hSU)

/-- Soundness of `llbDist` as a lower bound on true Euclidean distance when `L ≤ S`. -/
public theorem llbDist_le_dist {R L S : EuclideanSpace ℝ τ} (hLS : L ≤ S) :
    llbDist R L ≤ dist S R := by
  have h1 : llbDist R L ≤ euclideanLbDist R L S := by
    rw [euclideanLbDist_eq_sqrt]
    calc
      llbDist R L = Real.sqrt (llbDist R L ^ 2) := (Real.sqrt_sq (llbDist_nonneg R L)).symm
      _ ≤ Real.sqrt (ulbDist R S ^ 2 + llbDist R L ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact h1.trans (euclideanLbDist_le_dist hLS le_rfl)

/-- When `L = U = S`, `euclideanLbDist R S S` equals the exact Euclidean distance `dist S R`. -/
public theorem euclideanLbDist_self (R S : EuclideanSpace ℝ τ) :
    euclideanLbDist R S S = dist S R := by
  rw [euclideanLbDist_eq_sqrt, ulbDist_sq, llbDist_sq, ← Finset.sum_add_distrib,
    EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Real.dist_eq, sq_abs]
  rcases le_total (R t) (S t) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- **Tightness (Box Projection Theorem)**: for any `L ≤ U`, there exists `S*` in the box
`[L, U]` achieving `dist S* R = euclideanLbDist R L U` (namely the coordinatewise projection of
`R` onto `[L, U]`). -/
public theorem exists_mem_Icc_dist_eq_euclideanLbDist {R L U : EuclideanSpace ℝ τ}
    (hLU : L ≤ U) :
    ∃ S : EuclideanSpace ℝ τ, L ≤ S ∧ S ≤ U ∧ dist S R = euclideanLbDist R L U := by
  rw [euclideanSpace_le_iff] at hLU
  refine ⟨WithLp.toLp 2 (fun t ↦ min (max (R t) (L t)) (U t)), ?_, ?_, ?_⟩
  · rw [euclideanSpace_le_iff]
    intro t
    exact le_min (le_max_right _ _) (hLU t)
  · rw [euclideanSpace_le_iff]
    intro t
    exact min_le_right _ _
  · rw [EuclideanSpace.dist_eq, euclideanLbDist_eq_sqrt, ulbDist_sq, llbDist_sq,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [Real.dist_eq, sq_abs]
    change (min (max (R t) (L t)) (U t) - R t) ^ 2 =
      (max (R t - U t) 0) ^ 2 + (max (L t - R t) 0) ^ 2
    have hlt := hLU t
    by_cases hRU : U t < R t
    · rw [max_eq_left (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · by_cases hLR : R t < L t
      · rw [max_eq_right (by linarith), min_eq_left hlt,
          max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), min_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]
        ring

/-- **Soundness of `euclideanUbDist`**: for any support sequence `S ∈ [L, U]`,
`dist S R ≤ euclideanUbDist R L U`. -/
public theorem dist_le_euclideanUbDist {R L S U : EuclideanSpace ℝ τ}
    (hLS : L ≤ S) (hSU : S ≤ U) :
    dist S R ≤ euclideanUbDist R L U := by
  rw [euclideanSpace_le_iff] at hLS hSU
  rw [EuclideanSpace.dist_eq, euclideanUbDist_eq_sqrt_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum ?_)
  intro t _
  rw [Real.dist_eq]
  have habs : |S t - R t| ≤ max |R t - L t| |R t - U t| := by
    rw [abs_le]
    have h1 : L t ≤ S t := hLS t
    have h2 : S t ≤ U t := hSU t
    have haL : R t - L t ≤ |R t - L t| := le_abs_self _
    have hbU : -(R t - U t) ≤ |R t - U t| := neg_le_abs _
    constructor
    · have hmax : |R t - L t| ≤ max |R t - L t| |R t - U t| := le_max_left _ _
      linarith [h1, haL, hmax]
    · have hmax : |R t - U t| ≤ max |R t - L t| |R t - U t| := le_max_right _ _
      linarith [h2, hbU, hmax]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Whenever at least one of `ulbDist` or `llbDist` vanishes (as in all tables of Section 4),
Equation (10) `paperLbDist = ULB + LLB` coincides with `euclideanLbDist = √(ULB² + LLB²)`. -/
public theorem paperLbDist_eq_euclideanLbDist_of_zero {R L U : EuclideanSpace ℝ τ}
    (h : ulbDist R U = 0 ∨ llbDist R L = 0) :
    paperLbDist R L U = euclideanLbDist R L U := by
  rw [paperLbDist_eq_add, euclideanLbDist_eq_sqrt]
  rcases h with hU | hL
  · rw [hU, zero_add, zero_pow (by norm_num), zero_add, Real.sqrt_sq (llbDist_nonneg R L)]
  · rw [hL, add_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq (ulbDist_nonneg R U)]

/-- Equation (10) `paperLbDist` is always at least `euclideanLbDist`. -/
public theorem euclideanLbDist_le_paperLbDist (R L U : EuclideanSpace ℝ τ) :
    euclideanLbDist R L U ≤ paperLbDist R L U := by
  rw [euclideanLbDist_eq_sqrt, paperLbDist_eq_add]
  have hnn : 0 ≤ ulbDist R U + llbDist R L :=
    add_nonneg (ulbDist_nonneg R U) (llbDist_nonneg R L)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hmul : 0 ≤ 2 * ulbDist R U * llbDist R L :=
    mul_nonneg (mul_nonneg (by norm_num) (ulbDist_nonneg R U)) (llbDist_nonneg R L)
  nlinarith

/-- Whenever both `ulbDist > 0` and `llbDist > 0`, Equation (10) strictly overestimates
`euclideanLbDist`. -/
public theorem euclideanLbDist_lt_paperLbDist {R L U : EuclideanSpace ℝ τ}
    (hU : 0 < ulbDist R U) (hL : 0 < llbDist R L) :
    euclideanLbDist R L U < paperLbDist R L U := by
  rw [euclideanLbDist_eq_sqrt, paperLbDist_eq_add]
  have hnn : 0 ≤ ulbDist R U + llbDist R L := by linarith
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  nlinarith

/-- Quantitative overestimate bound: `paperLbDist ≤ √2 * euclideanLbDist`. -/
public theorem paperLbDist_le_sqrt_two_mul_euclideanLbDist (R L U : EuclideanSpace ℝ τ) :
    paperLbDist R L U ≤ Real.sqrt 2 * euclideanLbDist R L U := by
  rw [paperLbDist_eq_add, euclideanLbDist_eq_sqrt, ← Real.sqrt_mul (by norm_num)]
  have hnn : 0 ≤ ulbDist R U + llbDist R L :=
    add_nonneg (ulbDist_nonneg R U) (llbDist_nonneg R L)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg (ulbDist R U - llbDist R L)]

end DistanceProperties

section PruningAndAlgorithm

variable {α : Type u} {τ : Type v} [Fintype τ]

/-- Anti-monotonicity of true-support `ulbDist`: `P ⊆ Q` implies `ULB(R, S_P) ≤ ULB(R, S_Q)`. -/
public theorem TemporalDatabase.ulbDist_positiveSupportSeq_mono
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) {P Q : Finset α} (hPQ : P ⊆ Q) :
    ulbDist R (D.positiveSupportSeq P) ≤ ulbDist R (D.positiveSupportSeq Q) :=
  ulbDist_antitone R (D.positiveSupportSeq_antitone hPQ)

/-- Anti-monotonicity of single-scan `frechetUpperSeq` `ulbDist`: `P ⊆ Q` implies
`ULB(R, U_P) ≤ ULB(R, U_Q)`. -/
public theorem TemporalDatabase.ulbDist_frechetUpperSeq_mono
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) {P Q : Finset α} (hPQ : P ⊆ Q) :
    ulbDist R (frechetUpperSeq D P) ≤ ulbDist R (frechetUpperSeq D Q) :=
  ulbDist_antitone R (frechetUpperSeq_antitone D hPQ)

/-- Single-scan `ulbDist` lower-bounds true Euclidean distance. -/
public theorem TemporalDatabase.ulbDist_frechetUpperSeq_le_dist
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (P : Finset α) :
    ulbDist R (frechetUpperSeq D P) ≤ dist (D.positiveSupportSeq P) R :=
  ulbDist_le_dist (positiveSupportSeq_le_frechetUpperSeq D P)

/-- **Soundness of ULB anti-monotone pruning** (§3.5 Steps 3–5): if `ULB(R, U_P) > θ`, then no
superset `Q ⊇ P` can be temporally similar to `R` within threshold `θ`. -/
public theorem TemporalDatabase.not_isTemporallySimilar_of_ulbDist_gt
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) {θ : ℝ} {P Q : Finset α}
    (hPQ : P ⊆ Q) (hgt : θ < ulbDist R (frechetUpperSeq D P)) :
    ¬ D.IsTemporallySimilar R θ Q := by
  rw [D.isTemporallySimilar_iff]
  have h1 : ulbDist R (frechetUpperSeq D P) ≤ ulbDist R (frechetUpperSeq D Q) :=
    D.ulbDist_frechetUpperSeq_mono R hPQ
  have h2 : ulbDist R (frechetUpperSeq D Q) ≤ dist (D.positiveSupportSeq Q) R :=
    D.ulbDist_frechetUpperSeq_le_dist R Q
  linarith

/-- Soundness of the single-scan repaired lower-bound distance `euclideanLbDist` for any itemset
`P`. -/
public theorem TemporalDatabase.euclideanLbDist_frechet_le_dist
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (P : Finset α) :
    euclideanLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) ≤
      dist (D.positiveSupportSeq P) R :=
  euclideanLbDist_le_dist (frechetLowerSeq_le_positiveSupportSeq D P)
    (positiveSupportSeq_le_frechetUpperSeq D P)

/-- Soundness of the single-scan upper-bound distance `euclideanUbDist` for any itemset `P`. -/
public theorem TemporalDatabase.dist_le_euclideanUbDist_frechet
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (P : Finset α) :
    dist (D.positiveSupportSeq P) R ≤
      euclideanUbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) :=
  dist_le_euclideanUbDist (frechetLowerSeq_le_positiveSupportSeq D P)
    (positiveSupportSeq_le_frechetUpperSeq D P)

/-- Sufficient single-scan certification: if `euclideanUbDist ≤ θ`, then `P` is guaranteed to be
truly temporally similar without any second database scan. -/
public theorem TemporalDatabase.isTemporallySimilar_of_euclideanUbDist_le
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) {θ : ℝ} {P : Finset α}
    (h : euclideanUbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) ≤ θ) :
    D.IsTemporallySimilar R θ P := by
  rw [D.isTemporallySimilar_iff]
  exact (D.dist_le_euclideanUbDist_frechet R P).trans h

/-- Level-`k` ULB-retained itemsets (§3.5 Steps 3–5): level 1 retains singletons `{x} ⊆ D.items`
with `ULB(R, S_P({x})) ≤ θ`, and level `k + 2` extends each level-`(k + 1)` retained itemset by
level-1 retained singletons `y ∉ P` and retains those satisfying `ULB(R, U_{insert y P}) ≤ θ`.
Only singleton positive/negative support sequences are accessed (single database scan). -/
public noncomputable def levelRetained [DecidableEq α]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) : ℕ → Finset (Finset α)
  | 0 => ∅
  | 1 =>
    let _ := Classical.decPred (fun x : α ↦ ulbDist R (D.positiveSupportSeq {x}) ≤ θ)
    (D.items.filter (fun x ↦ ulbDist R (D.positiveSupportSeq {x}) ≤ θ)).image
      (fun x ↦ ({x} : Finset α))
  | k + 2 =>
    let _ := Classical.decPred (fun x : α ↦ ulbDist R (D.positiveSupportSeq {x}) ≤ θ)
    let _ := Classical.decPred (fun Q : Finset α ↦ ulbDist R (frechetUpperSeq D Q) ≤ θ)
    let prev := levelRetained D R θ (k + 1)
    let singletons := D.items.filter (fun x ↦ ulbDist R (D.positiveSupportSeq {x}) ≤ θ)
    (prev.biUnion (fun P ↦ (singletons.filter (fun y ↦ y ∉ P)).image (fun y ↦ insert y P))).filter
      (fun Q ↦ ulbDist R (frechetUpperSeq D Q) ≤ θ)

/-- Exact characterization of level-`k` ULB-retained itemsets for every `k ≥ 1`. -/
public theorem mem_levelRetained_iff [DecidableEq α]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (Q : Finset α) :
    Q ∈ levelRetained D R θ k ↔
      Q.card = k ∧ Q ⊆ D.items ∧ ulbDist R (frechetUpperSeq D Q) ≤ θ := by
  classical
  induction k generalizing Q with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [levelRetained, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxI, hxU⟩, rfl⟩
        refine ⟨Finset.card_singleton x, Finset.singleton_subset_iff.mpr hxI, ?_⟩
        rwa [frechetUpperSeq_singleton]
      · rintro ⟨hcard, hsub, hulb⟩
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        refine ⟨x, ⟨Finset.singleton_subset_iff.mp hsub, ?_⟩, rfl⟩
        rwa [← frechetUpperSeq_singleton]
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      simp only [levelRetained, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨P, hP, y, ⟨⟨hyI, _⟩, hyP⟩, rfl⟩, hQulb⟩
        rw [ih hm P] at hP
        rcases hP with ⟨hPcard, hPsub, _⟩
        refine ⟨?_, Finset.insert_subset hyI hPsub, hQulb⟩
        rw [Finset.card_insert_of_notMem hyP, hPcard]
      · rintro ⟨hQcard, hQsub, hQulb⟩
        have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨y, hyQ⟩ := hQne
        let P := Q.erase y
        have hyP : y ∉ P := Finset.notMem_erase y Q
        have hPQ : P ⊆ Q := Finset.erase_subset y Q
        have hinsert : insert y P = Q := Finset.insert_erase hyQ
        have hPcard : P.card = m + 1 := by
          have herase : P.card = Q.card - 1 := Finset.card_erase_of_mem hyQ
          omega
        have hPsub : P ⊆ D.items := hPQ.trans hQsub
        have hPulb : ulbDist R (frechetUpperSeq D P) ≤ θ :=
          (D.ulbDist_frechetUpperSeq_mono R hPQ).trans hQulb
        have hyulb : ulbDist R (D.positiveSupportSeq {y}) ≤ θ := by
          rw [← frechetUpperSeq_singleton]
          exact (D.ulbDist_frechetUpperSeq_mono R (Finset.singleton_subset_iff.mpr hyQ)).trans hQulb
        refine ⟨⟨P, (ih hm P).mpr ⟨hPcard, hPsub, hPulb⟩, y, ⟨⟨hQsub hyQ, hyulb⟩, hyP⟩, hinsert⟩,
          hQulb⟩

/-- Full candidate output of the repaired single-scan level-wise mining algorithm across levels
`k = 1, ..., |I|` (§3.5 Steps 3–6, with Equation (10) repaired to `euclideanLbDist`): level 1 tests
exact distance `dist (S_P({x})) R ≤ θ`, and levels `k ≥ 2` filter ULB-retained itemsets by
`euclideanLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) ≤ θ`. -/
public noncomputable def mineCandidates [DecidableEq α]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) : Finset (Finset α) :=
  let _ := Classical.decPred (fun x : α ↦ dist (D.positiveSupportSeq {x}) R ≤ θ)
  let _ := Classical.decPred
    (fun P : Finset α ↦ euclideanLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) ≤ θ)
  let level1 := (D.items.filter (fun x ↦ dist (D.positiveSupportSeq {x}) R ≤ θ)).image
    (fun x ↦ ({x} : Finset α))
  let higher := ((Finset.Icc 2 D.items.card).biUnion (fun k ↦ levelRetained D R θ k)).filter
    (fun P ↦ euclideanLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) ≤ θ)
  level1 ∪ higher

/-- Complete characterization of `mineCandidates`: `P ∈ mineCandidates D R θ` iff `P` is a
nonempty subset of `D.items` satisfying `euclideanLbDist R L_P U_P ≤ θ`. -/
public theorem mem_mineCandidates_iff [DecidableEq α]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) (P : Finset α) :
    P ∈ mineCandidates D R θ ↔
      P.Nonempty ∧ P ⊆ D.items ∧
        euclideanLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) ≤ θ := by
  classical
  simp only [mineCandidates, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro (⟨x, ⟨hxI, hxdist⟩, rfl⟩ | ⟨⟨k, ⟨hk2, _⟩, hPk⟩, hPlb⟩)
    · refine ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxI, ?_⟩
      rwa [frechetLowerSeq_singleton, frechetUpperSeq_singleton, euclideanLbDist_self]
    · rw [mem_levelRetained_iff D R θ (by omega) P] at hPk
      exact ⟨Finset.card_pos.mp (by omega), hPk.2.1, hPlb⟩
  · rintro ⟨hPne, hPsub, hPlb⟩
    have hcard_pos : 1 ≤ P.card := Finset.card_pos.mpr hPne
    have hcard_le : P.card ≤ D.items.card := Finset.card_le_card hPsub
    by_cases h1 : P.card = 1
    · left
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨x, ⟨Finset.singleton_subset_iff.mp hPsub, ?_⟩, rfl⟩
      rwa [frechetLowerSeq_singleton, frechetUpperSeq_singleton, euclideanLbDist_self] at hPlb
    · right
      have h2 : 2 ≤ P.card := by omega
      have hulb : ulbDist R (frechetUpperSeq D P) ≤ θ := by
        have hle : ulbDist R (frechetUpperSeq D P) ≤
            euclideanLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) := by
          rw [euclideanLbDist_eq_sqrt]
          calc
            ulbDist R (frechetUpperSeq D P)
                = Real.sqrt (ulbDist R (frechetUpperSeq D P) ^ 2) :=
                  (Real.sqrt_sq (ulbDist_nonneg _ _)).symm
            _ ≤ Real.sqrt
                  (ulbDist R (frechetUpperSeq D P) ^ 2 + llbDist R (frechetLowerSeq D P) ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        exact hle.trans hPlb
      refine ⟨⟨P.card, ⟨h2, hcard_le⟩, ?_⟩, hPlb⟩
      rw [mem_levelRetained_iff D R θ (by omega) P]
      exact ⟨rfl, hPsub, hulb⟩

/-- **100% Recall (Zero False Negatives) of the Repaired Single-Scan Mining Algorithm**:
every truly temporally similar nonempty itemset `P ⊆ D.items` is returned in
`mineCandidates D R θ`. -/
public theorem isTemporallySimilar_mem_mineCandidates [DecidableEq α]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) {P : Finset α}
    (hPne : P.Nonempty) (hPsub : P ⊆ D.items) (hsim : D.IsTemporallySimilar R θ P) :
    P ∈ mineCandidates D R θ := by
  rw [mem_mineCandidates_iff]
  rw [D.isTemporallySimilar_iff] at hsim
  exact ⟨hPne, hPsub, (D.euclideanLbDist_frechet_le_dist R P).trans hsim⟩

/-- Exactness of `mineCandidates` on singleton itemsets (`|P| = 1`, Step 3). -/
public theorem mem_mineCandidates_singleton_iff [DecidableEq α]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) {x : α} (hx : x ∈ D.items) :
    ({x} : Finset α) ∈ mineCandidates D R θ ↔ D.IsTemporallySimilar R θ {x} := by
  rw [mem_mineCandidates_iff, D.isTemporallySimilar_iff, frechetLowerSeq_singleton,
    frechetUpperSeq_singleton, euclideanLbDist_self]
  simp [hx]

end PruningAndAlgorithm

section FormalizationNoteCounterexamples

private noncomputable def halfSeq2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ) / 2)

private lemma halfSeq2_apply (t : Fin 2) : halfSeq2 t = (1 : ℝ) / 2 := by
  rfl

/-- Concrete 2-item, 2-time-slot temporal database (10 transactions per slot) witnessing the
failure of Equation (10) (`LB = ULB + LLB`) via a 3–4–5 Pythagorean triple:
slot 0 has `1` `{false, true}` and `9` `∅`, giving `S_P = 0.1`, `U = 0.1`, `L = 0`;
slot 1 has `8` `{false, true}`, `1` `{false}`, `1` `{true}`, giving `S_P = 0.8`, `U = 0.9`,
`L = 0.8`. -/
public def eq10CounterexampleDB : TemporalDatabase Bool (Fin 2) where
  items := Finset.univ
  slots
    | ⟨0, _⟩ => List.replicate 1 ({false, true} : Finset Bool) ++ List.replicate 9 ∅
    | ⟨1, _⟩ =>
      List.replicate 8 ({false, true} : Finset Bool) ++
        List.replicate 1 ({false} : Finset Bool) ++
        List.replicate 1 ({true} : Finset Bool)
  slots_nonempty := fun t ↦ by fin_cases t <;> decide
  mem_items := fun _ d _ ↦ Finset.subset_univ d

private lemma eq10_supp_eval (P : Finset Bool) (n0 n1 : ℕ)
    (h0 : (eq10CounterexampleDB.slots 0).countP (fun d ↦ decide (P ⊆ d)) = n0)
    (h1 : (eq10CounterexampleDB.slots 1).countP (fun d ↦ decide (P ⊆ d)) = n1) (t : Fin 2) :
    eq10CounterexampleDB.positiveSupport P t =
      if t = 0 then (n0 : ℝ) / 10 else (n1 : ℝ) / 10 := by
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.positiveCount_eq_countP]
  fin_cases t
  · change ((eq10CounterexampleDB.slots 0).countP (fun d ↦ decide (P ⊆ d)) : ℝ) /
        ((eq10CounterexampleDB.slots 0).length : ℝ) = if (0 : Fin 2) = 0 then _ else _
    rw [h0]
    simp [eq10CounterexampleDB]
  · change ((eq10CounterexampleDB.slots 1).countP (fun d ↦ decide (P ⊆ d)) : ℝ) /
        ((eq10CounterexampleDB.slots 1).length : ℝ) = if (1 : Fin 2) = 0 then _ else _
    rw [h1]
    simp [eq10CounterexampleDB]

private lemma eq10_supp_false (t : Fin 2) :
    eq10CounterexampleDB.positiveSupport {false} t = if t = 0 then (1 : ℝ) / 10 else 9 / 10 := by
  simpa using eq10_supp_eval {false} 1 9 (by decide) (by decide) t

private lemma eq10_supp_true (t : Fin 2) :
    eq10CounterexampleDB.positiveSupport {true} t = if t = 0 then (1 : ℝ) / 10 else 9 / 10 := by
  simpa using eq10_supp_eval {true} 1 9 (by decide) (by decide) t

private lemma eq10_supp_pair (t : Fin 2) :
    eq10CounterexampleDB.positiveSupport {false, true} t =
      if t = 0 then (1 : ℝ) / 10 else 8 / 10 := by
  simpa using eq10_supp_eval {false, true} 1 8 (by decide) (by decide) t

private lemma eq10_bounds_and_dists :
    let P : Finset Bool := {false, true}
    dist (eq10CounterexampleDB.positiveSupportSeq P) halfSeq2 = (5 : ℝ) / 10 ∧
      ulbDist halfSeq2 (frechetUpperSeq eq10CounterexampleDB P) = (4 : ℝ) / 10 ∧
      llbDist halfSeq2 (frechetLowerSeq eq10CounterexampleDB P) = (3 : ℝ) / 10 := by
  let P : Finset Bool := {false, true}
  have hL0 : frechetLowerSeq eq10CounterexampleDB P 0 = 0 := by
    rw [frechetLowerSeq_apply_eq_sum_sub_card]
    have hcard : P.card = 2 := by decide
    have hsum : ∑ x ∈ P, eq10CounterexampleDB.positiveSupport {x} 0 = (2 : ℝ) / 10 := by
      rw [show P = {false, true} from rfl, Finset.sum_pair (by decide),
        eq10_supp_false 0, eq10_supp_true 0]
      norm_num
    rw [hsum, hcard]
    norm_num
  have hL1 : frechetLowerSeq eq10CounterexampleDB P 1 = (8 : ℝ) / 10 := by
    rw [frechetLowerSeq_apply_eq_sum_sub_card]
    have hcard : P.card = 2 := by decide
    have hsum : ∑ x ∈ P, eq10CounterexampleDB.positiveSupport {x} 1 = (18 : ℝ) / 10 := by
      rw [show P = {false, true} from rfl, Finset.sum_pair (by decide),
        eq10_supp_false 1, eq10_supp_true 1]
      norm_num
    rw [hsum, hcard]
    norm_num
  have hU0 : frechetUpperSeq eq10CounterexampleDB P 0 = (1 : ℝ) / 10 := by
    rw [frechetUpperSeq_apply_of_nonempty _ (by decide : P.Nonempty)]
    have hinf :
        P.inf' (by decide) (fun x ↦ eq10CounterexampleDB.positiveSupport {x} 0) =
          min (eq10CounterexampleDB.positiveSupport {false} 0)
            (eq10CounterexampleDB.positiveSupport {true} 0) := by
      simp [P]
    rw [hinf, eq10_supp_false 0, eq10_supp_true 0]
    norm_num
  have hU1 : frechetUpperSeq eq10CounterexampleDB P 1 = (9 : ℝ) / 10 := by
    rw [frechetUpperSeq_apply_of_nonempty _ (by decide : P.Nonempty)]
    have hinf :
        P.inf' (by decide) (fun x ↦ eq10CounterexampleDB.positiveSupport {x} 1) =
          min (eq10CounterexampleDB.positiveSupport {false} 1)
            (eq10CounterexampleDB.positiveSupport {true} 1) := by
      simp [P]
    rw [hinf, eq10_supp_false 1, eq10_supp_true 1]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      eq10CounterexampleDB.positiveSupportSeq_apply, eq10CounterexampleDB.positiveSupportSeq_apply,
      eq10_supp_pair 0, eq10_supp_pair 1, halfSeq2_apply, halfSeq2_apply,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  · rw [ulbDist_eq_sqrt_sum, Fin.sum_univ_two, hU0, hU1, halfSeq2_apply, halfSeq2_apply,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  · rw [llbDist_eq_sqrt_sum, Fin.sum_univ_two, hL0, hL1, halfSeq2_apply, halfSeq2_apply,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num

/-- **Disproof of Equation (10) (`paper.md:194,237`) as a valid lower bound on Euclidean distance**:
on the genuine 2-item, 2-slot database `eq10CounterexampleDB` with reference `R = ⟨0.5, 0.5⟩` and
threshold `θ = 0.6`, the itemset `P = {false, true}` has `ULB = 0.4`, `LLB = 0.3`, true Euclidean
distance `dist(S_P, R) = 0.5 = euclideanLbDist ≤ 0.6 = θ` (so `P` is truly temporally similar),
yet the paper's additive formula gives `paperLbDist = 0.7 > 0.6 > 0.5 = dist(S_P, R)` and falsely
prunes `P`. -/
public theorem paperLbDist_not_lower_bound :
    ∃ (D : TemporalDatabase Bool (Fin 2)) (R : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
      (P : Finset Bool),
      P.Nonempty ∧ P ⊆ D.items ∧
        D.IsTemporallySimilar R θ P ∧
        dist (D.positiveSupportSeq P) R <
          paperLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) ∧
        θ < paperLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) := by
  obtain ⟨hdist, hulb, hllb⟩ := eq10_bounds_and_dists
  refine ⟨eq10CounterexampleDB, halfSeq2, (6 : ℝ) / 10, {false, true}, by decide,
    Finset.subset_univ _, ?_, ?_, ?_⟩
  · rw [TemporalDatabase.isTemporallySimilar_iff, hdist]
    norm_num
  · rw [paperLbDist_eq_add, hdist, hulb, hllb]
    norm_num
  · rw [paperLbDist_eq_add, hulb, hllb]
    norm_num

/-- Concrete 3-item, 2-slot database (10 transactions per slot) witnessing that neither true
temporal similarity nor `euclideanLbDist ≤ θ` is downward-closed (anti-monotone): in both slots,
`5` transactions contain `{0, 1, 2}` and `5` contain `{0, 1}`. -/
public def nonAntimonotoneDB : TemporalDatabase (Fin 3) (Fin 2) where
  items := Finset.univ
  slots _ :=
    List.replicate 5 ({(0 : Fin 3), 1, 2} : Finset (Fin 3)) ++
      List.replicate 5 ({(0 : Fin 3), 1} : Finset (Fin 3))
  slots_nonempty := fun _ ↦ by decide
  mem_items := fun _ d _ ↦ Finset.subset_univ d

private lemma nonAntimonotone_supp_eval (P : Finset (Fin 3)) (n : ℕ)
    (h : (nonAntimonotoneDB.slots 0).countP (fun d ↦ decide (P ⊆ d)) = n) (t : Fin 2) :
    nonAntimonotoneDB.positiveSupport P t = (n : ℝ) / 10 := by
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.positiveCount_eq_countP]
  have hslot : nonAntimonotoneDB.slots t = nonAntimonotoneDB.slots 0 := rfl
  rw [hslot, h]
  simp [nonAntimonotoneDB]

private lemma nonAntimonotone_supp_0 (t : Fin 2) :
    nonAntimonotoneDB.positiveSupport {(0 : Fin 3)} t = 1 := by
  rw [nonAntimonotone_supp_eval {0} 10 (by decide) t]
  norm_num

private lemma nonAntimonotone_supp_1 (t : Fin 2) :
    nonAntimonotoneDB.positiveSupport {(1 : Fin 3)} t = 1 := by
  rw [nonAntimonotone_supp_eval {1} 10 (by decide) t]
  norm_num

private lemma nonAntimonotone_supp_01 (t : Fin 2) :
    nonAntimonotoneDB.positiveSupport {(0 : Fin 3), 1} t = 1 := by
  rw [nonAntimonotone_supp_eval {0, 1} 10 (by decide) t]
  norm_num

private lemma nonAntimonotone_supp_012 (t : Fin 2) :
    nonAntimonotoneDB.positiveSupport {(0 : Fin 3), 1, 2} t = (1 : ℝ) / 2 := by
  rw [nonAntimonotone_supp_eval {0, 1, 2} 5 (by decide) t]
  norm_num

/-- **Disproof of downward closure of temporal similarity and of `LB ≤ θ`
(`paper.md:82,198-200,539`)**: on `nonAntimonotoneDB` with `R = ⟨0.5, 0.5⟩` and `θ = 0.1`, the
3-itemset `Q = {0, 1, 2}` has `dist(S_Q, R) = 0 ≤ 0.1` (truly similar), while its subset
`P = {0, 1}` is dissimilar AND has `euclideanLbDist R L_P U_P > θ` (caused by `LLB > θ`, while
`ULB = 0 ≤ θ`). Thus only `ULB > θ` (not `LB > θ` or dissimilarity of subsets) soundly prunes
supersets. -/
public theorem temporal_similarity_not_downward_closed :
    ∃ (D : TemporalDatabase (Fin 3) (Fin 2)) (R : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
      (P Q : Finset (Fin 3)),
      P.Nonempty ∧ P ⊆ Q ∧ Q ⊆ D.items ∧
        D.IsTemporallySimilar R θ Q ∧
        ¬ D.IsTemporallySimilar R θ P ∧
        θ < euclideanLbDist R (frechetLowerSeq D P) (frechetUpperSeq D P) := by
  let P : Finset (Fin 3) := {0, 1}
  let Q : Finset (Fin 3) := {0, 1, 2}
  refine ⟨nonAntimonotoneDB, halfSeq2, (1 : ℝ) / 10, P, Q, by decide, by decide,
    Finset.subset_univ Q, ?_, ?_, ?_⟩
  · rw [TemporalDatabase.isTemporallySimilar_iff, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, nonAntimonotoneDB.positiveSupportSeq_apply,
      nonAntimonotoneDB.positiveSupportSeq_apply, nonAntimonotone_supp_012 0,
      nonAntimonotone_supp_012 1, halfSeq2_apply, halfSeq2_apply]
    norm_num
  · rw [TemporalDatabase.isTemporallySimilar_iff, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, nonAntimonotoneDB.positiveSupportSeq_apply,
      nonAntimonotoneDB.positiveSupportSeq_apply, nonAntimonotone_supp_01 0,
      nonAntimonotone_supp_01 1, halfSeq2_apply, halfSeq2_apply, not_le,
      Real.lt_sqrt (by norm_num)]
    norm_num
  · have hL : ∀ t : Fin 2, frechetLowerSeq nonAntimonotoneDB P t = 1 := by
      intro t
      rw [frechetLowerSeq_apply_eq_sum_sub_card]
      have hcard : P.card = 2 := by decide
      have hsum : ∑ x ∈ P, nonAntimonotoneDB.positiveSupport {x} t = 2 := by
        rw [show P = {0, 1} from rfl, Finset.sum_pair (by decide),
          nonAntimonotone_supp_0 t, nonAntimonotone_supp_1 t]
        norm_num
      rw [hsum, hcard]
      norm_num
    have hllb :
        llbDist halfSeq2 (frechetLowerSeq nonAntimonotoneDB P) = Real.sqrt ((1 : ℝ) / 2) := by
      rw [llbDist_eq_sqrt_sum, Fin.sum_univ_two, hL 0, hL 1, halfSeq2_apply, halfSeq2_apply]
      norm_num
    have hlb_ge : llbDist halfSeq2 (frechetLowerSeq nonAntimonotoneDB P) ≤
        euclideanLbDist halfSeq2 (frechetLowerSeq nonAntimonotoneDB P)
          (frechetUpperSeq nonAntimonotoneDB P) := by
      rw [euclideanLbDist_eq_sqrt]
      calc
        llbDist halfSeq2 (frechetLowerSeq nonAntimonotoneDB P)
            = Real.sqrt (llbDist halfSeq2 (frechetLowerSeq nonAntimonotoneDB P) ^ 2) :=
              (Real.sqrt_sq (llbDist_nonneg _ _)).symm
        _ ≤ Real.sqrt (ulbDist halfSeq2 (frechetUpperSeq nonAntimonotoneDB P) ^ 2 +
              llbDist halfSeq2 (frechetLowerSeq nonAntimonotoneDB P) ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hlt : (1 : ℝ) / 10 < Real.sqrt ((1 : ℝ) / 2) := by
      rw [show (1 : ℝ) / 10 = Real.sqrt ((1 : ℝ) / 100) by
        rw [show (1 : ℝ) / 100 = ((1 : ℝ) / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- First database of the single-scan indistinguishability pair: in both time slots, `5`
transactions contain `{false, true}` and `5` are empty (`S(false) = S(true) = S(false,true) =
0.5`). -/
public def indistDB1 : TemporalDatabase Bool (Fin 2) where
  items := Finset.univ
  slots _ := List.replicate 5 ({false, true} : Finset Bool) ++ List.replicate 5 ∅
  slots_nonempty := fun _ ↦ by decide
  mem_items := fun _ d _ ↦ Finset.subset_univ d

/-- Second database of the single-scan indistinguishability pair: in both time slots, `5`
transactions contain `{false}` and `5` contain `{true}` (`S(false) = S(true) = 0.5`, identical to
`indistDB1`, while `S(false,true) = 0`). -/
public def indistDB2 : TemporalDatabase Bool (Fin 2) where
  items := Finset.univ
  slots _ :=
    List.replicate 5 ({false} : Finset Bool) ++ List.replicate 5 ({true} : Finset Bool)
  slots_nonempty := fun _ ↦ by decide
  mem_items := fun _ d _ ↦ Finset.subset_univ d

private lemma indist1_supp_eval (P : Finset Bool) (n : ℕ)
    (h : (indistDB1.slots 0).countP (fun d ↦ decide (P ⊆ d)) = n) (t : Fin 2) :
    indistDB1.positiveSupport P t = (n : ℝ) / 10 := by
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.positiveCount_eq_countP]
  have hslot : indistDB1.slots t = indistDB1.slots 0 := rfl
  rw [hslot, h]
  simp [indistDB1]

private lemma indist2_supp_eval (P : Finset Bool) (n : ℕ)
    (h : (indistDB2.slots 0).countP (fun d ↦ decide (P ⊆ d)) = n) (t : Fin 2) :
    indistDB2.positiveSupport P t = (n : ℝ) / 10 := by
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.positiveCount_eq_countP]
  have hslot : indistDB2.slots t = indistDB2.slots 0 := rfl
  rw [hslot, h]
  simp [indistDB2]

private lemma indist1_supp_singleton (x : Bool) (t : Fin 2) :
    indistDB1.positiveSupport {x} t = (1 : ℝ) / 2 := by
  cases x
  · rw [indist1_supp_eval {false} 5 (by decide) t]; norm_num
  · rw [indist1_supp_eval {true} 5 (by decide) t]; norm_num

private lemma indist2_supp_singleton (x : Bool) (t : Fin 2) :
    indistDB2.positiveSupport {x} t = (1 : ℝ) / 2 := by
  cases x
  · rw [indist2_supp_eval {false} 5 (by decide) t]; norm_num
  · rw [indist2_supp_eval {true} 5 (by decide) t]; norm_num

private lemma indist1_supp_pair (t : Fin 2) :
    indistDB1.positiveSupport {false, true} t = (1 : ℝ) / 2 := by
  rw [indist1_supp_eval {false, true} 5 (by decide) t]
  norm_num

private lemma indist2_supp_pair (t : Fin 2) :
    indistDB2.positiveSupport {false, true} t = 0 := by
  rw [indist2_supp_eval {false, true} 0 (by decide) t]
  norm_num

/-- **Single-scan indistinguishability and false-positive witness (`paper.md:119-120,145,163`)**:
`indistDB1` and `indistDB2` share the same item universe, identical positive singleton support
sequences, and identical negative singleton support sequences; with `R = ⟨0.5, 0.5⟩` and
`θ = 0.1`, `{false, true}` has `LB = ULB = LLB = 0 ≤ 0.1` in both databases (passing both
`paperLbDist ≤ θ` and `euclideanLbDist ≤ θ`), yet `{false, true}` is truly temporally similar in
`indistDB1` (`dist = 0`) and truly temporally dissimilar in `indistDB2` (`dist = √(1/2) > 0.1`).
Hence exact classification of size-`≥ 2` patterns cannot be decided from singleton supports alone
without either false positives or false negatives. -/
public theorem single_scan_indistinguishability :
    ∃ (D₁ D₂ : TemporalDatabase Bool (Fin 2)) (R : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
      (P : Finset Bool),
      D₁.items = D₂.items ∧
        (∀ x, D₁.positiveSupportSeq {x} = D₂.positiveSupportSeq {x}) ∧
        (∀ x, D₁.negativeSupportSeq {x} = D₂.negativeSupportSeq {x}) ∧
        P.Nonempty ∧ P ⊆ D₁.items ∧
        paperLbDist R (frechetLowerSeq D₂ P) (frechetUpperSeq D₂ P) ≤ θ ∧
        euclideanLbDist R (frechetLowerSeq D₂ P) (frechetUpperSeq D₂ P) ≤ θ ∧
        D₁.IsTemporallySimilar R θ P ∧
        ¬ D₂.IsTemporallySimilar R θ P := by
  let P : Finset Bool := {false, true}
  have hU : ∀ t : Fin 2, frechetUpperSeq indistDB2 P t = (1 : ℝ) / 2 := by
    intro t
    rw [frechetUpperSeq_apply_of_nonempty _ (by decide : P.Nonempty)]
    have hinf :
        P.inf' (by decide) (fun x ↦ indistDB2.positiveSupport {x} t) =
          min (indistDB2.positiveSupport {false} t) (indistDB2.positiveSupport {true} t) := by
      simp [P]
    rw [hinf, indist2_supp_singleton, indist2_supp_singleton, min_self]
  have hL : ∀ t : Fin 2, frechetLowerSeq indistDB2 P t = 0 := by
    intro t
    rw [frechetLowerSeq_apply_eq_sum_sub_card]
    have hcard : P.card = 2 := by decide
    have hsum : ∑ x ∈ P, indistDB2.positiveSupport {x} t = 1 := by
      rw [show P = {false, true} from rfl, Finset.sum_pair (by decide),
        indist2_supp_singleton, indist2_supp_singleton]
      norm_num
    rw [hsum, hcard]
    norm_num
  refine ⟨indistDB1, indistDB2, halfSeq2, (1 : ℝ) / 10, P, rfl, ?_, ?_, by decide,
    Finset.subset_univ P, ?_, ?_, ?_, ?_⟩
  · intro x
    ext t
    rw [indistDB1.positiveSupportSeq_apply, indistDB2.positiveSupportSeq_apply,
      indist1_supp_singleton, indist2_supp_singleton]
  · intro x
    rw [indistDB1.negativeSupportSeq_eq_oneSeq_sub, indistDB2.negativeSupportSeq_eq_oneSeq_sub]
    congr 1
    ext t
    rw [indistDB1.positiveSupportSeq_apply, indistDB2.positiveSupportSeq_apply,
      indist1_supp_singleton, indist2_supp_singleton]
  · rw [paperLbDist_eq_add, ulbDist_eq_sqrt_sum, llbDist_eq_sqrt_sum, Fin.sum_univ_two,
      Fin.sum_univ_two, hU 0, hU 1, hL 0, hL 1, halfSeq2_apply, halfSeq2_apply]
    norm_num
  · rw [euclideanLbDist_eq_sqrt, ulbDist_sq, llbDist_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      hU 0, hU 1, hL 0, hL 1, halfSeq2_apply, halfSeq2_apply]
    norm_num
  · rw [TemporalDatabase.isTemporallySimilar_iff, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, indistDB1.positiveSupportSeq_apply,
      indistDB1.positiveSupportSeq_apply, indist1_supp_pair 0, indist1_supp_pair 1,
      halfSeq2_apply, halfSeq2_apply]
    norm_num
  · rw [TemporalDatabase.isTemporallySimilar_iff, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, indistDB2.positiveSupportSeq_apply,
      indistDB2.positiveSupportSeq_apply, indist2_supp_pair 0, indist2_supp_pair 1,
      halfSeq2_apply, halfSeq2_apply, not_le, Real.lt_sqrt (by norm_num)]
    norm_num

/-- **Typographical discrepancy witness for Equation (9) (`paper.md:222`)**: on the paper's own
Section 4A values `S_P(X, t_2) = 0.4` and `S_N(Y, t_2) = 0.3`, the literal final `\min` printed in
Equation (9) evaluates to `-0.3 < 0`, whereas the intended `\max` evaluates to `0.0` (matching
line 468 and Table 8). -/
public theorem eq9_trailing_min_typo_witness :
    min ((4 : ℝ) / 10 + 3 / 10 - 1) 0 < 0 ∧ max ((4 : ℝ) / 10 + 3 / 10 - 1) 0 = 0 := by
  norm_num

/-- **Unconditional non-degenerate joint-hypothesis non-vacuity witness**: there exists a
non-degenerate temporal database (`10` transactions in each of `2` slots, `2` items), reference
sequence, threshold, and itemset `P` of cardinality `2` simultaneously satisfying all hypotheses
of the single-scan bounds and mining completeness theorems with strictly positive `ULB` and `LLB`
and strict interior interval bounds (`L < U`). -/
public theorem nonvacuity_temporal_mining :
    ∃ (D : TemporalDatabase Bool (Fin 2)) (R : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
      (P : Finset Bool),
      P.card = 2 ∧ P ⊆ D.items ∧
        0 < ulbDist R (frechetUpperSeq D P) ∧
        0 < llbDist R (frechetLowerSeq D P) ∧
        D.IsTemporallySimilar R θ P ∧
        P ∈ mineCandidates D R θ := by
  obtain ⟨hdist, hulb, hllb⟩ := eq10_bounds_and_dists
  have hsim : eq10CounterexampleDB.IsTemporallySimilar halfSeq2 ((6 : ℝ) / 10) {false, true} := by
    rw [TemporalDatabase.isTemporallySimilar_iff, hdist]
    norm_num
  refine ⟨eq10CounterexampleDB, halfSeq2, (6 : ℝ) / 10, {false, true}, by decide,
    Finset.subset_univ _, ?_, ?_, hsim,
    isTemporallySimilar_mem_mineCandidates _ _ _ (by decide) (Finset.subset_univ _) hsim⟩
  · rw [hulb]; norm_num
  · rw [hllb]; norm_num

end FormalizationNoteCounterexamples

end Papers.arxiv_1604_05272

end
