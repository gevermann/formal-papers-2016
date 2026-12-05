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
public import Papers.arxiv_1604_05272.DistancePruning

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Complete Formal Verification of the Section 4 Case Study (Tables 1–13)

Formally encodes the 3-item (`X, Y, Z`), 2-time-slot, 20-transaction sample temporal database of
Section 4 (`arXiv:1604.05272`, Tables 1–13) and proves every support time
sequence, Venn-diagram bound, four-branch Equation (2) candidate, ULB/LLB/LB distance, true
Euclidean distance, and final pattern classification.

## Main definitions

* `CaseItem`: the 3-item universe `{X, Y, Z}` (§4).
* `seq2`: helper constructing a 2-slot support sequence `⟨a, b⟩` in `EuclideanSpace ℝ (Fin 2)`.
* `caseStudyDB`: the exact 20-transaction temporal database of Table 1 (`D_1`, `D_2`).
* `caseStudyRef`: the reference sequence `⟨0.4, 0.6⟩` of Table 3.
* `caseStudyThreshold`: the user-specified threshold `θ = 0.22` (§4).

## Main results

* `caseStudy_table2`: exact verification of all 7 true support sequences in Table 2.
* `caseStudy_table4_5`: exact verification of all 6 positive/negative singleton support sequences
  in Tables 4–5.
* `caseStudy_table6`: Level-1 ULB distances, retention verdicts, exact Euclidean distances, and
  similarity verdicts in Table 6.
* `caseStudy_table7_8_XY`, `caseStudy_table9_10_XZ`, `caseStudy_table11_12_YZ`: Level-2 Venn
  bounds (including the symmetric check `Y - X̄Y` of §4A), ULB/LLB/LB distances, and true
  distances in Tables 7–12.
* `caseStudy_table13_XYZ`: all four Equation (2) branches, `dpBounds`, ULB/LLB/LB distances, and
  true distance for `XYZ` in Step 5 and Table 13.
* `caseStudy_isTemporallySimilar_iff` and `caseStudy_mineCandidates_eq`: exact classification
  showing that both the true temporally similar nonempty patterns and `mineCandidates` equal
  `{{Y}, {X, Z}, {Y, Z}}` (§4 Step 5).
* `caseStudy_XZ_refutes_subset_similarity`: direct refutation on Table 1 itself of the §3.4 prose
  claim that temporal similarity is downward closed (`{X, Z}` is similar while `{X}` and `{Z}`
  are both dissimilar).
-/

public section

namespace Papers.arxiv_1604_05272

/-- The three singleton items `{X, Y, Z}` of the Section 4 case study (§4). -/
public inductive CaseItem : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- `Fintype` instance for `CaseItem`. -/
public instance instFintypeCaseItem : Fintype CaseItem where
  elems := {.X, .Y, .Z}
  complete := fun i ↦ by cases i <;> decide

/-- Construct a 2-slot support sequence `⟨a, b⟩` in `EuclideanSpace ℝ (Fin 2)`. -/
public noncomputable def seq2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun t : Fin 2 ↦ if t = 0 then a else b)

/-- Evaluation of `seq2` at slot `0` (`t_1`). -/
public theorem seq2_zero (a b : ℝ) : seq2 a b 0 = a := by
  rfl

/-- Evaluation of `seq2` at slot `1` (`t_2`). -/
public theorem seq2_one (a b : ℝ) : seq2 a b 1 = b := by
  rfl

/-- Extensionality for `EuclideanSpace ℝ (Fin 2)` against `seq2`. -/
private lemma eq_seq2_iff {u : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    u = seq2 a b ↔ u 0 = a ∧ u 1 = b := by
  constructor
  · rintro rfl
    exact ⟨seq2_zero a b, seq2_one a b⟩
  · rintro ⟨h0, h1⟩
    ext t
    fin_cases t
    · exact h0
    · exact h1

/-- **Table 1** (§4): the sample temporal database over `{X, Y, Z}` with 10
transactions in time slot `T_1` (`0`) and 10 transactions in time slot `T_2` (`1`). -/
public def caseStudyDB : TemporalDatabase CaseItem (Fin 2) where
  items := Finset.univ
  slots
    | ⟨0, _⟩ =>
      [ {.X}, {.X, .Y, .Z}, {.X, .Z}, {.X}, {.X, .Y, .Z},
        {.Z}, {.Z}, {.X, .Y, .Z}, {.Z}, {.Z} ]
    | ⟨1, _⟩ =>
      [ {.Y, .Z}, {.Y}, {.X, .Y, .Z}, {.X, .Y, .Z}, {.Z},
        {.X, .Y, .Z}, {.X, .Z}, {.Z}, {.Y}, {.Y, .Z} ]
  slots_nonempty := fun t ↦ by fin_cases t <;> decide
  mem_items := fun _ d _ ↦ Finset.subset_univ d

/-- The item universe of `caseStudyDB` is all three items `{X, Y, Z}`. -/
public theorem caseStudyDB_items : caseStudyDB.items = Finset.univ := by
  rfl

/-- **Table 3** (§4): reference support time sequence `⟨0.4, 0.6⟩`. -/
public noncomputable def caseStudyRef : EuclideanSpace ℝ (Fin 2) :=
  seq2 ((4 : ℝ) / 10) ((6 : ℝ) / 10)

/-- User-specified dissimilarity threshold `θ = 0.22` (§4). -/
public noncomputable def caseStudyThreshold : ℝ :=
  (22 : ℝ) / 100

private lemma caseStudyRef_zero : caseStudyRef 0 = (4 : ℝ) / 10 := by
  rfl

private lemma caseStudyRef_one : caseStudyRef 1 = (6 : ℝ) / 10 := by
  rfl

private lemma caseStudy_supp_eval (P : Finset CaseItem) (n0 n1 : ℕ)
    (h0 : (caseStudyDB.slots 0).countP (fun d ↦ decide (P ⊆ d)) = n0)
    (h1 : (caseStudyDB.slots 1).countP (fun d ↦ decide (P ⊆ d)) = n1) :
    caseStudyDB.positiveSupportSeq P = seq2 ((n0 : ℝ) / 10) ((n1 : ℝ) / 10) := by
  rw [eq_seq2_iff]
  constructor
  · rw [caseStudyDB.positiveSupportSeq_apply, TemporalDatabase.positiveSupport_eq_div,
      TemporalDatabase.positiveCount_eq_countP, h0]
    simp [caseStudyDB]
  · rw [caseStudyDB.positiveSupportSeq_apply, TemporalDatabase.positiveSupport_eq_div,
      TemporalDatabase.positiveCount_eq_countP, h1]
    simp [caseStudyDB]

private lemma caseStudy_dist_seq2 (a b c d : ℝ) :
    dist (seq2 a b) (seq2 c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, seq2_zero, seq2_zero, seq2_one, seq2_one]

private lemma caseStudy_ulb_seq2 (r0 r1 u0 u1 : ℝ) :
    ulbDist (seq2 r0 r1) (seq2 u0 u1) =
      Real.sqrt ((max (r0 - u0) 0) ^ 2 + (max (r1 - u1) 0) ^ 2) := by
  rw [ulbDist_eq_sqrt_sum, Fin.sum_univ_two, seq2_zero, seq2_zero, seq2_one, seq2_one]

private lemma caseStudy_llb_seq2 (r0 r1 l0 l1 : ℝ) :
    llbDist (seq2 r0 r1) (seq2 l0 l1) =
      Real.sqrt ((max (l0 - r0) 0) ^ 2 + (max (l1 - r1) 0) ^ 2) := by
  rw [llbDist_eq_sqrt_sum, Fin.sum_univ_two, seq2_zero, seq2_zero, seq2_one, seq2_one]

private lemma caseStudy_ubsts_seq2 (a0 a1 b0 b1 : ℝ) :
    ubsts (seq2 a0 a1) (seq2 b0 b1) = seq2 (min a0 b0) (min a1 b1) := by
  rw [eq_seq2_iff]
  exact ⟨by rw [ubsts_apply, seq2_zero, seq2_zero], by rw [ubsts_apply, seq2_one, seq2_one]⟩

private lemma caseStudy_lbsts_seq2 (a0 a1 b0 b1 : ℝ) :
    lbsts (seq2 a0 a1) (seq2 b0 b1) = seq2 (max (a0 + b0 - 1) 0) (max (a1 + b1 - 1) 0) := by
  rw [eq_seq2_iff]
  exact ⟨by rw [lbsts_apply, seq2_zero, seq2_zero], by rw [lbsts_apply, seq2_one, seq2_one]⟩

private lemma caseStudy_vennMin_seq2 (a0 a1 b0 b1 : ℝ) :
    vennMinSeq (seq2 a0 a1) (seq2 b0 b1) = seq2 (a0 - min a0 b0) (a1 - min a1 b1) := by
  rw [eq_seq2_iff]
  exact ⟨by rw [vennMinSeq_apply, seq2_zero, seq2_zero],
    by rw [vennMinSeq_apply, seq2_one, seq2_one]⟩

private lemma caseStudy_vennMax_seq2 (a0 a1 b0 b1 : ℝ) :
    vennMaxSeq (seq2 a0 a1) (seq2 b0 b1) =
      seq2 (a0 - max (a0 + b0 - 1) 0) (a1 - max (a1 + b1 - 1) 0) := by
  rw [eq_seq2_iff]
  exact ⟨by rw [vennMaxSeq_apply, seq2_zero, seq2_zero],
    by rw [vennMaxSeq_apply, seq2_one, seq2_one]⟩

/-- **Table 2** (§4): exact verification of all seven true support time sequences
of `caseStudyDB`. -/
public theorem caseStudy_table2 :
    caseStudyDB.positiveSupportSeq {.X} = seq2 (6 / 10) (4 / 10) ∧
      caseStudyDB.positiveSupportSeq {.Y} = seq2 (3 / 10) (7 / 10) ∧
      caseStudyDB.positiveSupportSeq {.Z} = seq2 (8 / 10) (8 / 10) ∧
      caseStudyDB.positiveSupportSeq {.X, .Y} = seq2 (3 / 10) (3 / 10) ∧
      caseStudyDB.positiveSupportSeq {.X, .Z} = seq2 (4 / 10) (4 / 10) ∧
      caseStudyDB.positiveSupportSeq {.Y, .Z} = seq2 (3 / 10) (5 / 10) ∧
      caseStudyDB.positiveSupportSeq {.X, .Y, .Z} = seq2 (3 / 10) (3 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using caseStudy_supp_eval {.X} 6 4 (by decide) (by decide)
  · simpa using caseStudy_supp_eval {.Y} 3 7 (by decide) (by decide)
  · simpa using caseStudy_supp_eval {.Z} 8 8 (by decide) (by decide)
  · simpa using caseStudy_supp_eval {.X, .Y} 3 3 (by decide) (by decide)
  · simpa using caseStudy_supp_eval {.X, .Z} 4 4 (by decide) (by decide)
  · simpa using caseStudy_supp_eval {.Y, .Z} 3 5 (by decide) (by decide)
  · simpa using caseStudy_supp_eval {.X, .Y, .Z} 3 3 (by decide) (by decide)

/-- **Tables 4 and 5** (§4): exact positive and negative support time
sequences of all singleton items `X, Y, Z`. -/
public theorem caseStudy_table4_5 :
    caseStudyDB.negativeSupportSeq {.X} = seq2 (4 / 10) (6 / 10) ∧
      caseStudyDB.negativeSupportSeq {.Y} = seq2 (7 / 10) (3 / 10) ∧
      caseStudyDB.negativeSupportSeq {.Z} = seq2 (2 / 10) (2 / 10) := by
  obtain ⟨hX, hY, hZ, _⟩ := caseStudy_table2
  refine ⟨?_, ?_, ?_⟩
  · rw [caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hX, eq_seq2_iff]
    constructor <;> simp [PiLp.sub_apply, oneSeq_apply, seq2_zero, seq2_one] <;> norm_num
  · rw [caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hY, eq_seq2_iff]
    constructor <;> simp [PiLp.sub_apply, oneSeq_apply, seq2_zero, seq2_one] <;> norm_num
  · rw [caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hZ, eq_seq2_iff]
    constructor <;> simp [PiLp.sub_apply, oneSeq_apply, seq2_zero, seq2_one] <;> norm_num

/-- **Table 6** (§4, Step 3): Level-1 ULB distances (`0.2, 0.1, 0.0`, all `≤ 0.22`
so all three singletons are retained for Level 2), exact true Euclidean distances
(`√0.08, √0.02, √0.20`), and Level-1 similarity verdicts (`Y` similar; `X` and `Z` dissimilar). -/
public theorem caseStudy_table6 :
    ulbDist caseStudyRef (caseStudyDB.positiveSupportSeq {.X}) = 2 / 10 ∧
      ulbDist caseStudyRef (caseStudyDB.positiveSupportSeq {.Y}) = 1 / 10 ∧
      ulbDist caseStudyRef (caseStudyDB.positiveSupportSeq {.Z}) = 0 ∧
      dist (caseStudyDB.positiveSupportSeq {.X}) caseStudyRef = Real.sqrt (8 / 100) ∧
      dist (caseStudyDB.positiveSupportSeq {.Y}) caseStudyRef = Real.sqrt (2 / 100) ∧
      dist (caseStudyDB.positiveSupportSeq {.Z}) caseStudyRef = Real.sqrt (20 / 100) ∧
      ¬ caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.X} ∧
      caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.Y} ∧
      ¬ caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.Z} := by
  obtain ⟨hX, hY, hZ, _⟩ := caseStudy_table2
  have hUX : ulbDist caseStudyRef (caseStudyDB.positiveSupportSeq {.X}) = 2 / 10 := by
    rw [hX, caseStudyRef, caseStudy_ulb_seq2,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  have hUY : ulbDist caseStudyRef (caseStudyDB.positiveSupportSeq {.Y}) = 1 / 10 := by
    rw [hY, caseStudyRef, caseStudy_ulb_seq2,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  have hUZ : ulbDist caseStudyRef (caseStudyDB.positiveSupportSeq {.Z}) = 0 := by
    rw [hZ, caseStudyRef, caseStudy_ulb_seq2]
    norm_num
  have hDX : dist (caseStudyDB.positiveSupportSeq {.X}) caseStudyRef = Real.sqrt (8 / 100) := by
    rw [hX, caseStudyRef, caseStudy_dist_seq2]
    norm_num
  have hDY : dist (caseStudyDB.positiveSupportSeq {.Y}) caseStudyRef = Real.sqrt (2 / 100) := by
    rw [hY, caseStudyRef, caseStudy_dist_seq2]
    norm_num
  have hDZ : dist (caseStudyDB.positiveSupportSeq {.Z}) caseStudyRef = Real.sqrt (20 / 100) := by
    rw [hZ, caseStudyRef, caseStudy_dist_seq2]
    norm_num
  refine ⟨hUX, hUY, hUZ, hDX, hDY, hDZ, ?_, ?_, ?_⟩
  · rw [TemporalDatabase.isTemporallySimilar_iff, hDX, caseStudyThreshold]
    intro hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [TemporalDatabase.isTemporallySimilar_iff, hDY, caseStudyThreshold]
    rw [show (22 : ℝ) / 100 = Real.sqrt (((22 : ℝ) / 100) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [TemporalDatabase.isTemporallySimilar_iff, hDZ, caseStudyThreshold]
    intro hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- **Tables 7 and 8 & Section 4A (`[XY]`, §4A)**:
verifies `XȲ_UBSTS = ⟨0.6, 0.3⟩`, `XȲ_LBSTS = ⟨0.3, 0.0⟩`, `XY_min = ⟨0.0, 0.1⟩`,
`XY_max = ⟨0.3, 0.4⟩` (and that the alternate form `Y - X̄Y` gives the exact same sequences),
`ULB = LB = √0.05 > 0.22`, `LLB = 0`, and true distance `√0.10 > 0.22` (dissimilar & pruned). -/
public theorem caseStudy_table7_8_XY :
    ubsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 (6 / 10) (3 / 10) ∧
      lbsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 (3 / 10) 0 ∧
      vennMinSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 0 (1 / 10) ∧
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 (3 / 10) (4 / 10) ∧
      vennMinSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.X}) =
        seq2 0 (1 / 10) ∧
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.X}) =
        seq2 (3 / 10) (4 / 10) ∧
      ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Y}) = Real.sqrt (5 / 100) ∧
      llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y}) = 0 ∧
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y})
          (frechetUpperSeq caseStudyDB {.X, .Y}) = Real.sqrt (5 / 100) ∧
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y})
          (frechetUpperSeq caseStudyDB {.X, .Y}) = Real.sqrt (5 / 100) ∧
      caseStudyThreshold < ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Y}) ∧
      dist (caseStudyDB.positiveSupportSeq {.X, .Y}) caseStudyRef = Real.sqrt (10 / 100) ∧
      ¬ caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.X, .Y} := by
  obtain ⟨hX, _, _, hXY, _⟩ := caseStudy_table2
  obtain ⟨_, hnY, _⟩ := caseStudy_table4_5
  have hU_mix :
      ubsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 (6 / 10) (3 / 10) := by
    rw [hX, hnY, caseStudy_ubsts_seq2]; norm_num
  have hL_mix :
      lbsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 (3 / 10) 0 := by
    rw [hX, hnY, caseStudy_lbsts_seq2]; norm_num
  have hMin :
      vennMinSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 0 (1 / 10) := by
    rw [hX, hnY, caseStudy_vennMin_seq2]; norm_num
  have hMax :
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Y}) =
        seq2 (3 / 10) (4 / 10) := by
    rw [hX, hnY, caseStudy_vennMax_seq2]; norm_num
  have hMinAlt :
      vennMinSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.X}) =
        seq2 0 (1 / 10) := by
    rw [caseStudyDB.negativeSupportSeq_eq_oneSeq_sub {.X}, vennMinSeq_oneSeq_sub_comm,
      ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub {.Y}, hMin]
  have hMaxAlt :
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.X}) =
        seq2 (3 / 10) (4 / 10) := by
    rw [caseStudyDB.negativeSupportSeq_eq_oneSeq_sub {.X}, vennMaxSeq_oneSeq_sub_comm,
      ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub {.Y}, hMax]
  have hFL : frechetLowerSeq caseStudyDB {.X, .Y} = seq2 0 (1 / 10) := by
    have hinsert : ({CaseItem.X, CaseItem.Y} : Finset CaseItem) = insert .Y {.X} := by decide
    rw [hinsert, frechetLowerSeq_insert caseStudyDB (by decide), frechetLowerSeq_singleton,
      ← vennMinSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMin]
  have hFU : frechetUpperSeq caseStudyDB {.X, .Y} = seq2 (3 / 10) (4 / 10) := by
    have hinsert : ({CaseItem.X, CaseItem.Y} : Finset CaseItem) = insert .Y {.X} := by decide
    rw [hinsert, frechetUpperSeq_insert caseStudyDB, frechetUpperSeq_singleton,
      ← vennMaxSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMax]
  have hulb : ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Y}) =
      Real.sqrt (5 / 100) := by
    rw [hFU, caseStudyRef, caseStudy_ulb_seq2]; norm_num
  have hllb : llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y}) = 0 := by
    rw [hFL, caseStudyRef, caseStudy_llb_seq2]; norm_num
  have hplb :
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y})
          (frechetUpperSeq caseStudyDB {.X, .Y}) = Real.sqrt (5 / 100) := by
    rw [paperLbDist_eq_add, hulb, hllb, add_zero]
  have helb :
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y})
          (frechetUpperSeq caseStudyDB {.X, .Y}) = Real.sqrt (5 / 100) := by
    rw [← paperLbDist_eq_euclideanLbDist_of_zero (Or.inr hllb), hplb]
  have hgt : caseStudyThreshold < ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Y}) := by
    rw [hulb, caseStudyThreshold, show (22 : ℝ) / 100 = Real.sqrt (((22 : ℝ) / 100) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdist : dist (caseStudyDB.positiveSupportSeq {.X, .Y}) caseStudyRef =
      Real.sqrt (10 / 100) := by
    rw [hXY, caseStudyRef, caseStudy_dist_seq2]; norm_num
  refine ⟨hU_mix, hL_mix, hMin, hMax, hMinAlt, hMaxAlt, hulb, hllb, hplb, helb, hgt, hdist,
    caseStudyDB.not_isTemporallySimilar_of_ulbDist_gt caseStudyRef Finset.Subset.rfl hgt⟩

/-- **Tables 9 and 10 & Section 4B (`[XZ]`, §4B)**:
verifies `XZ̄_UBSTS = ⟨0.2, 0.2⟩`, `XZ̄_LBSTS = ⟨0.0, 0.0⟩`, `XZ_min = ⟨0.4, 0.2⟩`,
`XZ_max = ⟨0.6, 0.4⟩`, `ULB = LB = 0.2 ≤ 0.22`, `LLB = 0`, and true distance `0.2 ≤ 0.22`
(temporally similar & retained for Level 3). -/
public theorem caseStudy_table9_10_XZ :
    ubsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (2 / 10) (2 / 10) ∧
      lbsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 0 0 ∧
      vennMinSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (4 / 10) (2 / 10) ∧
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (6 / 10) (4 / 10) ∧
      ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Z}) = 2 / 10 ∧
      llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Z}) = 0 ∧
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Z}) = 2 / 10 ∧
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Z}) = 2 / 10 ∧
      dist (caseStudyDB.positiveSupportSeq {.X, .Z}) caseStudyRef = 2 / 10 ∧
      caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.X, .Z} := by
  obtain ⟨hX, _, _, _, hXZ, _⟩ := caseStudy_table2
  obtain ⟨_, _, hnZ⟩ := caseStudy_table4_5
  have hU_mix :
      ubsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (2 / 10) (2 / 10) := by
    rw [hX, hnZ, caseStudy_ubsts_seq2]; norm_num
  have hL_mix :
      lbsts (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 0 0 := by
    rw [hX, hnZ, caseStudy_lbsts_seq2]; norm_num
  have hMin :
      vennMinSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (4 / 10) (2 / 10) := by
    rw [hX, hnZ, caseStudy_vennMin_seq2]; norm_num
  have hMax :
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.X}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (6 / 10) (4 / 10) := by
    rw [hX, hnZ, caseStudy_vennMax_seq2]; norm_num
  have hFL : frechetLowerSeq caseStudyDB {.X, .Z} = seq2 (4 / 10) (2 / 10) := by
    have hinsert : ({CaseItem.X, CaseItem.Z} : Finset CaseItem) = insert .Z {.X} := by decide
    rw [hinsert, frechetLowerSeq_insert caseStudyDB (by decide), frechetLowerSeq_singleton,
      ← vennMinSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMin]
  have hFU : frechetUpperSeq caseStudyDB {.X, .Z} = seq2 (6 / 10) (4 / 10) := by
    have hinsert : ({CaseItem.X, CaseItem.Z} : Finset CaseItem) = insert .Z {.X} := by decide
    rw [hinsert, frechetUpperSeq_insert caseStudyDB, frechetUpperSeq_singleton,
      ← vennMaxSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMax]
  have hulb : ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Z}) = 2 / 10 := by
    rw [hFU, caseStudyRef, caseStudy_ulb_seq2,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  have hllb : llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Z}) = 0 := by
    rw [hFL, caseStudyRef, caseStudy_llb_seq2]; norm_num
  have hplb :
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Z}) = 2 / 10 := by
    rw [paperLbDist_eq_add, hulb, hllb, add_zero]
  have helb :
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Z}) = 2 / 10 := by
    rw [← paperLbDist_eq_euclideanLbDist_of_zero (Or.inr hllb), hplb]
  have hdist : dist (caseStudyDB.positiveSupportSeq {.X, .Z}) caseStudyRef = 2 / 10 := by
    rw [hXZ, caseStudyRef, caseStudy_dist_seq2,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  refine ⟨hU_mix, hL_mix, hMin, hMax, hulb, hllb, hplb, helb, hdist, ?_⟩
  rw [TemporalDatabase.isTemporallySimilar_iff, hdist, caseStudyThreshold]
  norm_num

/-- **Tables 11 and 12 & Section 4C (`[YZ]`, §4C)**:
verifies `YZ̄_UBSTS = ⟨0.2, 0.2⟩`, `YZ̄_LBSTS = ⟨0.0, 0.0⟩`, `YZ_min = ⟨0.1, 0.5⟩`,
`YZ_max = ⟨0.3, 0.7⟩`, `ULB = LB = 0.1 ≤ 0.22`, `LLB = 0`, and true distance `√0.02 ≤ 0.22`
(temporally similar & retained for Level 3). -/
public theorem caseStudy_table11_12_YZ :
    ubsts (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (2 / 10) (2 / 10) ∧
      lbsts (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 0 0 ∧
      vennMinSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (1 / 10) (5 / 10) ∧
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (3 / 10) (7 / 10) ∧
      ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.Y, .Z}) = 1 / 10 ∧
      llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.Y, .Z}) = 0 ∧
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.Y, .Z})
          (frechetUpperSeq caseStudyDB {.Y, .Z}) = 1 / 10 ∧
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.Y, .Z})
          (frechetUpperSeq caseStudyDB {.Y, .Z}) = 1 / 10 ∧
      dist (caseStudyDB.positiveSupportSeq {.Y, .Z}) caseStudyRef = Real.sqrt (2 / 100) ∧
      caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.Y, .Z} := by
  obtain ⟨_, hY, _, _, _, hYZ, _⟩ := caseStudy_table2
  obtain ⟨_, _, hnZ⟩ := caseStudy_table4_5
  have hU_mix :
      ubsts (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (2 / 10) (2 / 10) := by
    rw [hY, hnZ, caseStudy_ubsts_seq2]; norm_num
  have hL_mix :
      lbsts (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 0 0 := by
    rw [hY, hnZ, caseStudy_lbsts_seq2]; norm_num
  have hMin :
      vennMinSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (1 / 10) (5 / 10) := by
    rw [hY, hnZ, caseStudy_vennMin_seq2]; norm_num
  have hMax :
      vennMaxSeq (caseStudyDB.positiveSupportSeq {.Y}) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (3 / 10) (7 / 10) := by
    rw [hY, hnZ, caseStudy_vennMax_seq2]; norm_num
  have hFL : frechetLowerSeq caseStudyDB {.Y, .Z} = seq2 (1 / 10) (5 / 10) := by
    have hinsert : ({CaseItem.Y, CaseItem.Z} : Finset CaseItem) = insert .Z {.Y} := by decide
    rw [hinsert, frechetLowerSeq_insert caseStudyDB (by decide), frechetLowerSeq_singleton,
      ← vennMinSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMin]
  have hFU : frechetUpperSeq caseStudyDB {.Y, .Z} = seq2 (3 / 10) (7 / 10) := by
    have hinsert : ({CaseItem.Y, CaseItem.Z} : Finset CaseItem) = insert .Z {.Y} := by decide
    rw [hinsert, frechetUpperSeq_insert caseStudyDB, frechetUpperSeq_singleton,
      ← vennMaxSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMax]
  have hulb : ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.Y, .Z}) = 1 / 10 := by
    rw [hFU, caseStudyRef, caseStudy_ulb_seq2,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  have hllb : llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.Y, .Z}) = 0 := by
    rw [hFL, caseStudyRef, caseStudy_llb_seq2]; norm_num
  have hplb :
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.Y, .Z})
          (frechetUpperSeq caseStudyDB {.Y, .Z}) = 1 / 10 := by
    rw [paperLbDist_eq_add, hulb, hllb, add_zero]
  have helb :
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.Y, .Z})
          (frechetUpperSeq caseStudyDB {.Y, .Z}) = 1 / 10 := by
    rw [← paperLbDist_eq_euclideanLbDist_of_zero (Or.inr hllb), hplb]
  have hdist : dist (caseStudyDB.positiveSupportSeq {.Y, .Z}) caseStudyRef =
      Real.sqrt (2 / 100) := by
    rw [hYZ, caseStudyRef, caseStudy_dist_seq2]; norm_num
  refine ⟨hU_mix, hL_mix, hMin, hMax, hulb, hllb, hplb, helb, hdist, ?_⟩
  rw [TemporalDatabase.isTemporallySimilar_iff, hdist, caseStudyThreshold]
  rw [show (22 : ℝ) / 100 = Real.sqrt (((22 : ℝ) / 100) ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- **Table 13 & Step 5 (`[XYZ]`, §4 Step 5)**: verifies all four Equation (2) candidate
sequences (`⟨0.0, 0.0⟩`, `⟨0.0, 0.1⟩`, `⟨0.1, 0.2⟩`, `⟨0.3, 0.4⟩`), the resulting single-scan DP
bounds `dpBounds caseStudyDB .X [.Y, .Z] = (⟨0.0, 0.0⟩, ⟨0.3, 0.4⟩)`, `ULB = LB = √0.05 > 0.22`,
`LLB = 0`, and true distance `√0.10 > 0.22` (dissimilar). -/
public theorem caseStudy_table13_XYZ :
    eq2Case1 (seq2 0 (1 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) = seq2 0 0 ∧
      eq2Case2 (seq2 0 (1 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) = seq2 0 (1 / 10) ∧
      eq2Case3 (seq2 (3 / 10) (4 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (1 / 10) (2 / 10) ∧
      eq2Case4 (seq2 (3 / 10) (4 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (3 / 10) (4 / 10) ∧
      dpBounds caseStudyDB .X [.Y, .Z] = (seq2 0 0, seq2 (3 / 10) (4 / 10)) ∧
      ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Y, .Z}) = Real.sqrt (5 / 100) ∧
      llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y, .Z}) = 0 ∧
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Y, .Z}) = Real.sqrt (5 / 100) ∧
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Y, .Z}) = Real.sqrt (5 / 100) ∧
      dist (caseStudyDB.positiveSupportSeq {.X, .Y, .Z}) caseStudyRef = Real.sqrt (10 / 100) ∧
      ¬ caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.X, .Y, .Z} := by
  obtain ⟨_, _, _, _, _, _, hXYZ⟩ := caseStudy_table2
  obtain ⟨_, _, hnZ⟩ := caseStudy_table4_5
  have hXY_dp : dpBounds caseStudyDB .X [.Y] = (seq2 0 (1 / 10), seq2 (3 / 10) (4 / 10)) := by
    have hnodup : ([CaseItem.X, .Y] : List CaseItem).Nodup := by decide
    rw [dpBounds_eq_frechet caseStudyDB .X [.Y] hnodup]
    have hto : ([CaseItem.X, .Y] : List CaseItem).toFinset = {.X, .Y} := by decide
    rw [hto]
    obtain ⟨_, _, hMin, hMax, _⟩ := caseStudy_table7_8_XY
    have hinsert : ({CaseItem.X, CaseItem.Y} : Finset CaseItem) = insert .Y {.X} := by decide
    refine Prod.ext ?_ ?_
    · rw [hinsert, frechetLowerSeq_insert caseStudyDB (by decide), frechetLowerSeq_singleton,
        ← vennMinSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMin]
    · rw [hinsert, frechetUpperSeq_insert caseStudyDB, frechetUpperSeq_singleton,
        ← vennMaxSeq_oneSeq_sub, ← caseStudyDB.negativeSupportSeq_eq_oneSeq_sub, hMax]
  have hc1 : eq2Case1 (seq2 0 (1 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) = seq2 0 0 := by
    rw [eq2Case1_eq, hnZ, caseStudy_vennMin_seq2]; norm_num
  have hc2 :
      eq2Case2 (seq2 0 (1 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) = seq2 0 (1 / 10) := by
    rw [eq2Case2_eq, hnZ, caseStudy_vennMax_seq2]; norm_num
  have hc3 :
      eq2Case3 (seq2 (3 / 10) (4 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (1 / 10) (2 / 10) := by
    rw [eq2Case3_eq, hnZ, caseStudy_vennMin_seq2]; norm_num
  have hc4 :
      eq2Case4 (seq2 (3 / 10) (4 / 10)) (caseStudyDB.negativeSupportSeq {.Z}) =
        seq2 (3 / 10) (4 / 10) := by
    rw [eq2Case4_eq, hnZ, caseStudy_vennMax_seq2]; norm_num
  have hdp3 : dpBounds caseStudyDB .X [.Y, .Z] = (seq2 0 0, seq2 (3 / 10) (4 / 10)) := by
    rw [show ([CaseItem.Y, .Z] : List CaseItem) = [.Y] ++ [.Z] from rfl, dpBounds_concat, hXY_dp]
    refine Prod.ext ?_ ?_
    · rw [eq_seq2_iff]
      constructor
      · rw [stepMin_apply, hc1, hc2, hc3, hc4, seq2_zero, seq2_zero, seq2_zero, seq2_zero]
        norm_num
      · rw [stepMin_apply, hc1, hc2, hc3, hc4, seq2_one, seq2_one, seq2_one, seq2_one]
        norm_num
    · rw [eq_seq2_iff]
      constructor
      · rw [stepMax_apply, hc1, hc2, hc3, hc4, seq2_zero, seq2_zero, seq2_zero, seq2_zero]
        norm_num
      · rw [stepMax_apply, hc1, hc2, hc3, hc4, seq2_one, seq2_one, seq2_one, seq2_one]
        norm_num
  have hto3 : ([CaseItem.X, .Y, .Z] : List CaseItem).toFinset = {.X, .Y, .Z} := by decide
  have hFL3 : frechetLowerSeq caseStudyDB {.X, .Y, .Z} = seq2 0 0 := by
    rw [← hto3, ← dpBounds_fst_eq_frechetLowerSeq caseStudyDB .X [.Y, .Z] (by decide), hdp3]
  have hFU3 : frechetUpperSeq caseStudyDB {.X, .Y, .Z} = seq2 (3 / 10) (4 / 10) := by
    rw [← hto3, ← dpBounds_snd_eq_frechetUpperSeq caseStudyDB .X [.Y, .Z] (by decide), hdp3]
  have hulb : ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Y, .Z}) =
      Real.sqrt (5 / 100) := by
    rw [hFU3, caseStudyRef, caseStudy_ulb_seq2]; norm_num
  have hllb : llbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y, .Z}) = 0 := by
    rw [hFL3, caseStudyRef, caseStudy_llb_seq2]; norm_num
  have hplb :
      paperLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Y, .Z}) = Real.sqrt (5 / 100) := by
    rw [paperLbDist_eq_add, hulb, hllb, add_zero]
  have helb :
      euclideanLbDist caseStudyRef (frechetLowerSeq caseStudyDB {.X, .Y, .Z})
          (frechetUpperSeq caseStudyDB {.X, .Y, .Z}) = Real.sqrt (5 / 100) := by
    rw [← paperLbDist_eq_euclideanLbDist_of_zero (Or.inr hllb), hplb]
  have hdist : dist (caseStudyDB.positiveSupportSeq {.X, .Y, .Z}) caseStudyRef =
      Real.sqrt (10 / 100) := by
    rw [hXYZ, caseStudyRef, caseStudy_dist_seq2]; norm_num
  have hgt : caseStudyThreshold <
      ulbDist caseStudyRef (frechetUpperSeq caseStudyDB {.X, .Y, .Z}) := by
    rw [hulb, caseStudyThreshold, show (22 : ℝ) / 100 = Real.sqrt (((22 : ℝ) / 100) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hc1, hc2, hc3, hc4, hdp3, hulb, hllb, hplb, helb, hdist,
    caseStudyDB.not_isTemporallySimilar_of_ulbDist_gt caseStudyRef Finset.Subset.rfl hgt⟩

/-- Complete enumeration of the 7 nonempty subsets of `CaseItem`. -/
private lemma caseItem_nonempty_cases {P : Finset CaseItem} (hP : P.Nonempty) :
    P = {.X} ∨ P = {.Y} ∨ P = {.Z} ∨
      P = {.X, .Y} ∨ P = {.X, .Z} ∨ P = {.Y, .Z} ∨ P = {.X, .Y, .Z} := by
  have hmem : ∀ s : Finset CaseItem, s.Nonempty →
      s = {.X} ∨ s = {.Y} ∨ s = {.Z} ∨
        s = {.X, .Y} ∨ s = {.X, .Z} ∨ s = {.Y, .Z} ∨ s = {.X, .Y, .Z} := by
    decide
  exact hmem P hP

/-- **Section 4 Final Classification Theorem (§4 Step 5)**: among all nonempty itemsets in
Table 1, the truly temporally similar patterns with respect to `⟨0.4, 0.6⟩` and `θ = 0.22` are
precisely `{Y}`, `{X, Z}`, and `{Y, Z}`. -/
public theorem caseStudy_isTemporallySimilar_iff {P : Finset CaseItem} (hP : P.Nonempty) :
    caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold P ↔
      P = {.Y} ∨ P = {.X, .Z} ∨ P = {.Y, .Z} := by
  obtain ⟨_, _, _, _, _, _, hnX, hY, hnZ⟩ := caseStudy_table6
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnXY⟩ := caseStudy_table7_8_XY
  obtain ⟨_, _, _, _, _, _, _, _, _, hXZ⟩ := caseStudy_table9_10_XZ
  obtain ⟨_, _, _, _, _, _, _, _, _, hYZ⟩ := caseStudy_table11_12_YZ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hnXYZ⟩ := caseStudy_table13_XYZ
  rcases caseItem_nonempty_cases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h ↦ absurd h hnX, fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hY⟩
  · exact ⟨fun h ↦ absurd h hnZ, fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h hnXY, fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hXZ⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ hYZ⟩
  · exact ⟨fun h ↦ absurd h hnXYZ, fun h ↦ absurd h (by decide)⟩

/-- **Exact output of the single-scan mining algorithm on Table 1**: `mineCandidates` returns
precisely `{{Y}, {X, Z}, {Y, Z}}`, with zero false positives and zero false negatives on the
Section 4 case study. -/
public theorem caseStudy_mineCandidates_eq :
    mineCandidates caseStudyDB caseStudyRef caseStudyThreshold =
      {{.Y}, {.X, .Z}, {.Y, .Z}} := by
  obtain ⟨_, _, _, _, _, _, hnX, hY, hnZ⟩ := caseStudy_table6
  obtain ⟨_, _, _, _, _, _, _, _, _, hXY_lb, _, _⟩ := caseStudy_table7_8_XY
  obtain ⟨_, _, _, _, _, _, _, _, _, hXZ⟩ := caseStudy_table9_10_XZ
  obtain ⟨_, _, _, _, _, _, _, _, _, hYZ⟩ := caseStudy_table11_12_YZ
  obtain ⟨_, _, _, _, _, _, _, _, hXYZ_lb, _⟩ := caseStudy_table13_XYZ
  have hitems : caseStudyDB.items = Finset.univ := rfl
  have hlt : caseStudyThreshold < Real.sqrt (5 / 100) := by
    rw [caseStudyThreshold, show (22 : ℝ) / 100 = Real.sqrt (((22 : ℝ) / 100) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  ext P
  rw [mem_mineCandidates_iff, hitems]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hP : P.Nonempty
  · rcases caseItem_nonempty_cases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · rintro ⟨_, _, hlb⟩
        rw [frechetLowerSeq_singleton, frechetUpperSeq_singleton, euclideanLbDist_self] at hlb
        exact absurd ((caseStudyDB.isTemporallySimilar_iff _ _ _).mpr hlb) hnX
      · intro h; exact absurd h (by decide)
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦
        ⟨by decide, Finset.subset_univ _, by
          rw [frechetLowerSeq_singleton, frechetUpperSeq_singleton, euclideanLbDist_self]
          exact (caseStudyDB.isTemporallySimilar_iff _ _ _).mp hY⟩⟩
    · constructor
      · rintro ⟨_, _, hlb⟩
        rw [frechetLowerSeq_singleton, frechetUpperSeq_singleton, euclideanLbDist_self] at hlb
        exact absurd ((caseStudyDB.isTemporallySimilar_iff _ _ _).mpr hlb) hnZ
      · intro h; exact absurd h (by decide)
    · constructor
      · rintro ⟨_, _, hlb⟩
        rw [hXY_lb] at hlb
        linarith [hlt]
      · intro h; exact absurd h (by decide)
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦
        ⟨by decide, Finset.subset_univ _,
          (caseStudyDB.euclideanLbDist_frechet_le_dist caseStudyRef {.X, .Z}).trans
            ((caseStudyDB.isTemporallySimilar_iff _ _ _).mp hXZ)⟩⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦
        ⟨by decide, Finset.subset_univ _,
          (caseStudyDB.euclideanLbDist_frechet_le_dist caseStudyRef {.Y, .Z}).trans
            ((caseStudyDB.isTemporallySimilar_iff _ _ _).mp hYZ)⟩⟩
    · constructor
      · rintro ⟨_, _, hlb⟩
        rw [hXYZ_lb] at hlb
        linarith [hlt]
      · intro h; exact absurd h (by decide)
  · constructor
    · rintro ⟨h, _⟩; exact absurd h hP
    · rintro (rfl | rfl | rfl) <;> exact absurd (by decide) hP

/-- **Direct case-study witness against §3.4 subset-similarity prose (§3.4, §4 Step 5)**:
in Table 1 itself, `{X, Z}` is temporally similar while both of its nonempty proper subsets
`{X}` and `{Z}` are temporally dissimilar. -/
public theorem caseStudy_XZ_refutes_subset_similarity :
    caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.X, .Z} ∧
      ¬ caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.X} ∧
      ¬ caseStudyDB.IsTemporallySimilar caseStudyRef caseStudyThreshold {.Z} := by
  obtain ⟨_, _, _, _, _, _, hnX, _, hnZ⟩ := caseStudy_table6
  obtain ⟨_, _, _, _, _, _, _, _, _, hXZ⟩ := caseStudy_table9_10_XZ
  exact ⟨hXZ, hnX, hnZ⟩

end Papers.arxiv_1604_05272

end
