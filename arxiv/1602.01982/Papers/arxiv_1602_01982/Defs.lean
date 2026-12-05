module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony V. Mampilly, Srikrishna Bhashyam,
   "On the Capacity of the Half-Duplex MIMO Gaussian Diamond Channel", arXiv:1602.01982 (v1),
   https://arxiv.org/abs/1602.01982. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Definitions for the Half-Duplex MIMO Gaussian Diamond Channel

Core definitions and foundational properties for the 2-relay half-duplex MIMO Gaussian diamond
channel from Mampilly and Bhashyam (`arXiv:1602.01982v1`).

## Main declarations
- `spectraplexOf`, `spectraplex`, `mimoRateBits`, `mimoRateNats`, `mimoCapacity`, `optimalCov`:
  positive semidefinite trace-constrained covariance sets, point-to-point MIMO Gaussian rates
  (in bits and nats), capacity, and optimal transmit covariance attainment.
- `DiamondChannel`, `H012`, `H123`, `C01`, `C02`, `C13`, `C23`, `C012`, `C123`, `deltaParam`:
  channel structure, stacked hop matrices, link/cut capacities, optimal covariances, and the
  hop-product parameter $\Delta = C_{01} C_{02} - C_{13} C_{23}$.
- `cutSetCapacity`: half-duplex cut-set capacity upper bound over the four relaying states.
- `inMacPentagon`, `inMacCapacityRegion`, `Csum`, `mdfMacRate`, `K23'`, `K13'`, `Cmac1'`, `Cmac2'`:
  MIMO MAC rate regions, MDF-MAC achievable rate optimization, and one-step iterative
  waterfilling covariances and sum rates.

## Source correspondence
- Section II (`antony-isit16.tex`, lines 148–244): channel model (Eq. (1)), link/cut capacities, and
  MDF-MAC achievable rate formula (Eq. (2)).
- Section III (`antony-isit16.tex`, lines 258–368): MAC pentagons (Eq. (3)), linear program
  (Eqs. (6)–(10)), and one-step iterative waterfilling covariances.
-/

namespace Papers.arxiv_1602_01982

open Matrix
open scoped MatrixOrder

public section

noncomputable section

/-! ### Spectraplex and Point-to-Point MIMO Capacity -/

/-- The spectraplex of real positive semidefinite matrices indexed by `ι` with trace at most `P`. -/
def spectraplexOf (ι : Type*) [Fintype ι] (P : ℝ) : Set (Matrix ι ι ℝ) :=
  {Q | Q.PosSemidef ∧ Q.trace ≤ P}

/-- Definitional unfolding lemma for `spectraplexOf`. -/
theorem spectraplexOf_def (ι : Type*) [Fintype ι] (P : ℝ) :
    spectraplexOf ι P = {Q | Q.PosSemidef ∧ Q.trace ≤ P} := by
  unfold spectraplexOf; rfl

@[simp]
theorem mem_spectraplexOf_iff {ι : Type*} [Fintype ι] {P : ℝ} {Q : Matrix ι ι ℝ} :
    Q ∈ spectraplexOf ι P ↔ Q.PosSemidef ∧ Q.trace ≤ P := by
  rw [spectraplexOf_def]; rfl

/-- The spectraplex of `k × k` real positive semidefinite matrices with trace at most `P`. -/
def spectraplex (k : ℕ) (P : ℝ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  spectraplexOf (Fin k) P

/-- Definitional unfolding lemma for `spectraplex`. -/
theorem spectraplex_def (k : ℕ) (P : ℝ) :
    spectraplex k P = {Q | Q.PosSemidef ∧ Q.trace ≤ P} := by
  unfold spectraplex spectraplexOf; rfl

@[simp]
theorem mem_spectraplex_iff {k : ℕ} {P : ℝ} {Q : Matrix (Fin k) (Fin k) ℝ} :
    Q ∈ spectraplex k P ↔ Q.PosSemidef ∧ Q.trace ≤ P := by
  rw [spectraplex_def]; rfl

/-- The zero covariance matrix belongs to `spectraplexOf ι P` whenever `0 ≤ P`. -/
theorem zero_mem_spectraplexOf {ι : Type*} [Fintype ι] {P : ℝ} (hP : 0 ≤ P) :
    (0 : Matrix ι ι ℝ) ∈ spectraplexOf ι P := by
  rw [mem_spectraplexOf_iff]
  exact ⟨Matrix.PosSemidef.zero, by simp [hP]⟩

/-- The zero covariance matrix belongs to `spectraplex k P` whenever `0 ≤ P`. -/
theorem zero_mem_spectraplex {k : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    (0 : Matrix (Fin k) (Fin k) ℝ) ∈ spectraplex k P :=
  zero_mem_spectraplexOf hP

/-- `spectraplexOf ι P` is nonempty whenever `0 ≤ P`. -/
theorem nonempty_spectraplexOf {ι : Type*} [Fintype ι] {P : ℝ} (hP : 0 ≤ P) :
    (spectraplexOf ι P).Nonempty :=
  ⟨0, zero_mem_spectraplexOf hP⟩

/-- `spectraplex k P` is nonempty whenever `0 ≤ P`. -/
theorem nonempty_spectraplex {k : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    (spectraplex k P).Nonempty :=
  nonempty_spectraplexOf hP

private lemma sum_ite_two {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j)
    (f : ι → ℝ) (hf : ∀ c, c ≠ i → c ≠ j → f c = 0) :
    ∑ c : ι, f c = f i + f j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
  · simp [Finset.sum_pair hij]
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hf c hc.1 hc.2

private lemma posSemidef_entry_sq_le {ι : Type*} [Finite ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (i j : ι) :
    Q i j ^ 2 ≤ Q i i * Q j j := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  by_cases hij : i = j
  · subst hij; exact (sq (Q i i)).le
  · have hquad : ∀ a b : ℝ,
        0 ≤ a ^ 2 * Q i i + 2 * a * b * Q i j + b ^ 2 * Q j j := by
      intro a b
      let x : ι → ℝ := fun t ↦ if t = i then a else if t = j then b else 0
      have hx := hQ.dotProduct_mulVec_nonneg x
      have hsym : Q j i = Q i j := by
        simpa using (hQ.isHermitian.apply j i).symm
      have hcalc : star x ⬝ᵥ (Q *ᵥ x) =
          a ^ 2 * Q i i + 2 * a * b * Q i j + b ^ 2 * Q j j := by
        dsimp only [x]
        simp only [star_trivial, dotProduct, mulVec]
        rw [sum_ite_two hij _ (fun c hci hcj ↦ by simp [hci, hcj])]
        simp only [↓reduceIte, Ne.symm hij]
        rw [sum_ite_two hij _ (fun c hci hcj ↦ by simp [hci, hcj]),
          sum_ite_two hij _ (fun c hci hcj ↦ by simp [hci, hcj])]
        simp only [↓reduceIte, Ne.symm hij, hsym]
        ring
      linarith
    by_cases hjj : Q j j = 0
    · have h0 : Q i j = 0 := by
        by_contra hne
        have := hquad 1 (-(Q i i + 1) / (2 * Q i j))
        rw [hjj] at this
        have hmul : 2 * 1 * (-(Q i i + 1) / (2 * Q i j)) * Q i j = -(Q i i + 1) := by
          field_simp [hne]
        linarith
      simp [h0, hjj]
    · have hjj_pos : 0 < Q j j := lt_of_le_of_ne hQ.diag_nonneg (Ne.symm hjj)
      have := hquad (Q j j) (-Q i j)
      have halg : Q j j ^ 2 * Q i i + 2 * Q j j * (-Q i j) * Q i j + (-Q i j) ^ 2 * Q j j =
          Q j j * (Q i i * Q j j - Q i j ^ 2) := by ring
      rw [halg] at this
      have hdiff : 0 ≤ Q i i * Q j j - Q i j ^ 2 := nonneg_of_mul_nonneg_right this hjj_pos
      linarith

private lemma posSemidef_abs_entry_le_trace {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (i j : ι) :
    |Q i j| ≤ Q.trace := by
  have hdiag_le : ∀ l : ι, Q l l ≤ Q.trace := fun l ↦
    Finset.single_le_sum (fun m _ ↦ hQ.diag_nonneg (i := m)) (Finset.mem_univ l)
  have hsq : Q i j ^ 2 ≤ Q.trace ^ 2 := by
    calc Q i j ^ 2 ≤ Q i i * Q j j := posSemidef_entry_sq_le hQ i j
      _ ≤ Q.trace * Q.trace :=
        mul_le_mul (hdiag_le i) (hdiag_le j) hQ.diag_nonneg hQ.trace_nonneg
      _ = Q.trace ^ 2 := (sq Q.trace).symm
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hQ.trace_nonneg)

/-- `spectraplexOf ι P` is compact in `Matrix ι ι ℝ` for every `P : ℝ`. -/
theorem isCompact_spectraplexOf (ι : Type*) [Fintype ι] (P : ℝ) :
    IsCompact (spectraplexOf ι P) := by
  have htrace_cont : Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
    unfold Matrix.trace
    fun_prop
  have hclosed : IsClosed (spectraplexOf ι P) :=
    isClosed_setOfPred_posSemidef.inter (isClosed_le htrace_cont continuous_const)
  let B : Set (Matrix ι ι ℝ) :=
    {Q | ∀ i : ι, Q i ∈ {r : ι → ℝ | ∀ j : ι, r j ∈ Set.Icc (-max P 0) (max P 0)}}
  have hB : IsCompact B :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  refine hB.of_isClosed_subset hclosed fun Q hQ ↦ ?_
  rw [mem_spectraplexOf_iff] at hQ
  intro i j
  rw [Set.mem_Icc]
  exact abs_le.mp ((posSemidef_abs_entry_le_trace hQ.1 i j).trans (hQ.2.trans (le_max_left P 0)))

/-- `spectraplex k P` is compact in `Matrix (Fin k) (Fin k) ℝ` for every `P : ℝ`. -/
theorem isCompact_spectraplex (k : ℕ) (P : ℝ) :
    IsCompact (spectraplex k P) :=
  isCompact_spectraplexOf (Fin k) P

/-- Point-to-point MIMO Gaussian mutual information rate in bits per channel use:
`R(H, Q) = (1 / 2) log₂ det(I + H Q Hᵀ)`. -/
def mimoRateBits {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (Q : Matrix κ κ ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (1 + H * Q * Hᵀ).det

/-- Definitional unfolding lemma for `mimoRateBits`. -/
theorem mimoRateBits_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (Q : Matrix κ κ ℝ) :
    mimoRateBits H Q = (1 / 2) * Real.logb 2 (1 + H * Q * Hᵀ).det := by
  unfold mimoRateBits; rfl

/-- Point-to-point MIMO Gaussian mutual information rate in nats per channel use:
`R_nats(H, Q) = (1 / 2) ln det(I + H Q Hᵀ)`. -/
def mimoRateNats {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (Q : Matrix κ κ ℝ) : ℝ :=
  (1 / 2) * Real.log (1 + H * Q * Hᵀ).det

/-- Definitional unfolding lemma for `mimoRateNats`. -/
theorem mimoRateNats_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (Q : Matrix κ κ ℝ) :
    mimoRateNats H Q = (1 / 2) * Real.log (1 + H * Q * Hᵀ).det := by
  unfold mimoRateNats; rfl

/-- Conversion between `mimoRateBits` and `mimoRateNats`. -/
theorem mimoRateBits_eq_mimoRateNats_div_log_two {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (Q : Matrix κ κ ℝ) :
    mimoRateBits H Q = mimoRateNats H Q / Real.log 2 := by
  rw [mimoRateBits_def, mimoRateNats_def, Real.logb]
  ring

/-- For any positive semidefinite `Q`, `1 ≤ det(I + H Q Hᵀ)`. -/
theorem one_le_det_one_add_mul_transpose {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) :
    1 ≤ (1 + H * Q * Hᵀ).det := by
  have hHQH : (H * Q * Hᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.mul_mul_conjTranspose_same H
  exact hHQH.one_le_det_one_add

/-- `mimoRateBits H Q` is nonnegative whenever `Q` is positive semidefinite. -/
theorem mimoRateBits_nonneg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) :
    0 ≤ mimoRateBits H Q := by
  rw [mimoRateBits_def]
  refine mul_nonneg (by norm_num) ?_
  exact Real.logb_nonneg (by norm_num) (one_le_det_one_add_mul_transpose H hQ)

@[simp]
theorem mimoRateBits_zero {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) :
    mimoRateBits H 0 = 0 := by
  simp [mimoRateBits_def]

/-- `mimoRateBits H` is continuous on `spectraplexOf κ P`. -/
theorem continuousOn_mimoRateBits {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (P : ℝ) :
    ContinuousOn (mimoRateBits H) (spectraplexOf κ P) := by
  have hdet : Continuous (fun Q : Matrix κ κ ℝ ↦ (1 + H * Q * Hᵀ).det) := by
    fun_prop
  have hlog : ContinuousOn (fun Q : Matrix κ κ ℝ ↦ Real.log (1 + H * Q * Hᵀ).det)
      (spectraplexOf κ P) :=
    Real.continuousOn_log.comp hdet.continuousOn fun Q hQ ↦
      (zero_lt_one.trans_le (one_le_det_one_add_mul_transpose H hQ.1)).ne'
  have heq : mimoRateBits H =
      fun Q ↦ (1 / 2) * (Real.log (1 + H * Q * Hᵀ).det / Real.log 2) := by
    ext Q; rw [mimoRateBits_def, Real.logb]
  rw [heq]
  exact continuousOn_const.mul (hlog.div_const _)

/-- Point-to-point MIMO Gaussian capacity under trace power constraint `P`:
`C(H, P) = sup_{Q ⪰ 0, tr(Q) ≤ P} (1 / 2) log₂ det(I + H Q Hᵀ)`. -/
def mimoCapacity {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (P : ℝ) : ℝ :=
  sSup (mimoRateBits H '' spectraplexOf κ P)

/-- Definitional unfolding lemma for `mimoCapacity`. -/
theorem mimoCapacity_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (P : ℝ) :
    mimoCapacity H P = sSup (mimoRateBits H '' spectraplexOf κ P) := by
  unfold mimoCapacity; rfl

/-- The image of `spectraplexOf κ P` under `mimoRateBits H` is bounded above. -/
theorem bddAbove_mimoRateBits_spectraplexOf {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (P : ℝ) :
    BddAbove (mimoRateBits H '' spectraplexOf κ P) :=
  ((isCompact_spectraplexOf κ P).image_of_continuousOn (continuousOn_mimoRateBits H P)).bddAbove

/-- Every feasible covariance in `spectraplexOf κ P` achieves rate at most `mimoCapacity H P`. -/
theorem mimoRateBits_le_mimoCapacity {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} {Q : Matrix κ κ ℝ} (hQ : Q ∈ spectraplexOf κ P) :
    mimoRateBits H Q ≤ mimoCapacity H P := by
  rw [mimoCapacity_def]
  exact le_csSup (bddAbove_mimoRateBits_spectraplexOf H P) ⟨Q, hQ, rfl⟩

/-- Attainment of `mimoCapacity H P` on `spectraplexOf κ P` for `0 ≤ P`. -/
theorem exists_optimalCov {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∃ K ∈ spectraplexOf κ P, mimoRateBits H K = mimoCapacity H P ∧
      ∀ Q ∈ spectraplexOf κ P, mimoRateBits H Q ≤ mimoCapacity H P := by
  obtain ⟨K, hK, hmax⟩ := (isCompact_spectraplexOf κ P).exists_isMaxOn
    (nonempty_spectraplexOf hP) (continuousOn_mimoRateBits H P)
  have hle : ∀ Q ∈ spectraplexOf κ P, mimoRateBits H Q ≤ mimoCapacity H P :=
    fun Q hQ ↦ mimoRateBits_le_mimoCapacity H hQ
  have heq : mimoRateBits H K = mimoCapacity H P := by
    refine le_antisymm (hle K hK) ?_
    rw [mimoCapacity_def]
    refine csSup_le ((nonempty_spectraplexOf hP).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmax hQ
  exact ⟨K, hK, heq, hle⟩

/-- A chosen capacity-achieving covariance matrix in `spectraplexOf κ P` (and `0` if `P < 0`). -/
def optimalCov {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (P : ℝ) : Matrix κ κ ℝ := by
  classical
  exact if hP : 0 ≤ P then (exists_optimalCov H hP).choose else 0

/-- `optimalCov H P` belongs to `spectraplexOf κ P` when `0 ≤ P`. -/
theorem optimalCov_mem_spectraplexOf {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    optimalCov H P ∈ spectraplexOf κ P := by
  classical
  simp only [optimalCov]
  split_ifs
  exact (exists_optimalCov H hP).choose_spec.1

/-- `optimalCov H P` is positive semidefinite when `0 ≤ P`. -/
theorem optimalCov_posSemidef {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    (optimalCov H P).PosSemidef :=
  (mem_spectraplexOf_iff.mp (optimalCov_mem_spectraplexOf H hP)).1

/-- `optimalCov H P` has trace at most `P` when `0 ≤ P`. -/
theorem optimalCov_trace_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    (optimalCov H P).trace ≤ P :=
  (mem_spectraplexOf_iff.mp (optimalCov_mem_spectraplexOf H hP)).2

/-- `optimalCov H P` achieves `mimoCapacity H P` when `0 ≤ P`. -/
theorem optimalCov_rate_eq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    mimoRateBits H (optimalCov H P) = mimoCapacity H P := by
  classical
  simp only [optimalCov]
  split_ifs
  exact (exists_optimalCov H hP).choose_spec.2.1

/-- `mimoCapacity H P` is nonnegative whenever `0 ≤ P`. -/
theorem mimoCapacity_nonneg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ mimoCapacity H P := by
  calc 0 = mimoRateBits H 0 := (mimoRateBits_zero H).symm
    _ ≤ mimoCapacity H P := mimoRateBits_le_mimoCapacity H (zero_mem_spectraplexOf hP)

/-- Every positive semidefinite matrix `Q` satisfies `Q ≤ Q.trace • 1` in the Loewner order. -/
theorem posSemidef_le_trace_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    Q ≤ Q.trace • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hQ.isHermitian.eq]
  · intro x
    have hquad : x ⬝ᵥ (Q *ᵥ x) ≤ Q.trace * (x ⬝ᵥ x) := by
      have hterm : ∀ i j : ι,
          x i * (Q i j * x j) ≤ (|x i| * Real.sqrt (Q i i)) * (|x j| * Real.sqrt (Q j j)) := by
        intro i j
        have h1 : x i * (Q i j * x j) ≤ |x i| * |Q i j| * |x j| := by
          calc x i * (Q i j * x j) ≤ |x i * (Q i j * x j)| := le_abs_self _
            _ = |x i| * |Q i j| * |x j| := by simp [abs_mul, mul_assoc]
        have h2 : |Q i j| ≤ Real.sqrt (Q i i) * Real.sqrt (Q j j) := by
          rw [← Real.sqrt_mul hQ.diag_nonneg]
          exact Real.abs_le_sqrt (posSemidef_entry_sq_le hQ i j)
        calc x i * (Q i j * x j) ≤ |x i| * |Q i j| * |x j| := h1
          _ ≤ |x i| * (Real.sqrt (Q i i) * Real.sqrt (Q j j)) * |x j| := by
            gcongr
          _ = (|x i| * Real.sqrt (Q i i)) * (|x j| * Real.sqrt (Q j j)) := by ring
      have hcs : (∑ i : ι, |x i| * Real.sqrt (Q i i)) ^ 2 ≤
          (∑ i : ι, x i ^ 2) * (∑ i : ι, Q i i) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun i ↦ |x i|) (fun i ↦ Real.sqrt (Q i i))
        simpa [sq_abs, Real.sq_sqrt hQ.diag_nonneg] using this
      calc x ⬝ᵥ (Q *ᵥ x) = ∑ i : ι, ∑ j : ι, x i * (Q i j * x j) := by
            simp [dotProduct, mulVec, Finset.mul_sum]
        _ ≤ ∑ i : ι, ∑ j : ι,
              (|x i| * Real.sqrt (Q i i)) * (|x j| * Real.sqrt (Q j j)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (∑ i : ι, |x i| * Real.sqrt (Q i i)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
        _ ≤ (∑ i : ι, x i ^ 2) * (∑ i : ι, Q i i) := hcs
        _ = Q.trace * (x ⬝ᵥ x) := by
            simp [Matrix.trace, dotProduct, sq, mul_comm]
    have hlin : star x ⬝ᵥ ((Q.trace • (1 : Matrix ι ι ℝ) - Q) *ᵥ x) =
        Q.trace * (x ⬝ᵥ x) - x ⬝ᵥ (Q *ᵥ x) := by
      simp [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith

/-- Upper bound `C(H, P) ≤ (1 / 2) log₂ det(I + P H Hᵀ)` for `0 ≤ P`. -/
theorem mimoCapacity_le_logb_det_one_add_smul {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    mimoCapacity H P ≤ (1 / 2) * Real.logb 2 (1 + P • (H * Hᵀ)).det := by
  classical
  rw [← optimalCov_rate_eq H hP, mimoRateBits_def]
  have hdet_opt : 1 ≤ (1 + H * optimalCov H P * Hᵀ).det :=
    one_le_det_one_add_mul_transpose H (optimalCov_posSemidef H hP)
  have hdet_le : (1 + H * optimalCov H P * Hᵀ).det ≤ (1 + P • (H * Hᵀ)).det := by
    have hpsd : (1 + H * optimalCov H P * Hᵀ).PosSemidef := by
      have h1 : (H * optimalCov H P * Hᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (optimalCov_posSemidef H hP).mul_mul_conjTranspose_same H
      exact Matrix.PosSemidef.one.add h1
    refine hpsd.det_le_det ?_
    rw [Matrix.le_iff]
    have hQle : optimalCov H P ≤ P • (1 : Matrix κ κ ℝ) := by
      refine (posSemidef_le_trace_smul_one (optimalCov_posSemidef H hP)).trans ?_
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (optimalCov_trace_le H hP))
    have hdiff : (P • (1 : Matrix κ κ ℝ) - optimalCov H P).PosSemidef :=
      Matrix.le_iff.mp hQle
    have hcongr :
        (1 + P • (H * Hᵀ)) - (1 + H * optimalCov H P * Hᵀ) =
          H * (P • (1 : Matrix κ κ ℝ) - optimalCov H P) * Hᵀ := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hcongr]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same H
  have hlog : Real.logb 2 (1 + H * optimalCov H P * Hᵀ).det ≤
      Real.logb 2 (1 + P • (H * Hᵀ)).det :=
    Real.logb_le_logb_of_le (by norm_num) (zero_lt_one.trans_le hdet_opt) hdet_le
  linarith

/-- Lower bound `(1 / 2) log₂ det(I + (P / |κ|) H Hᵀ) ≤ C(H, P)` for `Nonempty κ` and `0 ≤ P`. -/
theorem logb_det_one_add_div_card_smul_le_mimoCapacity {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (H : Matrix ι κ ℝ) {P : ℝ} (hP : 0 ≤ P) :
    (1 / 2) * Real.logb 2 (1 + (P / Fintype.card κ) • (H * Hᵀ)).det ≤ mimoCapacity H P := by
  classical
  have hk_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hmem : ((P / Fintype.card κ) • (1 : Matrix κ κ ℝ)) ∈ spectraplexOf κ P := by
    rw [mem_spectraplexOf_iff]
    refine ⟨Matrix.PosSemidef.one.smul (div_nonneg hP hk_pos.le), ?_⟩
    simp [Matrix.trace, mul_div_cancel₀ P hk_pos.ne']
  have hrate := mimoRateBits_le_mimoCapacity H hmem
  rw [mimoRateBits_def] at hrate
  simpa [Matrix.mul_smul, Matrix.smul_mul] using hrate

/-! ### 2-Relay MIMO Gaussian Diamond Channel -/

/-- A 2-relay half-duplex MIMO Gaussian diamond channel with `n` antennas at each node
(`S`, `R₁`, `R₂`, `D`) and real channel matrices `H01`, `H02`, `H13`, `H23`. -/
@[ext]
structure DiamondChannel (n : ℕ) where
  /-- Source-to-relay-1 channel matrix `H₀₁`. -/
  H01 : Matrix (Fin n) (Fin n) ℝ
  /-- Source-to-relay-2 channel matrix `H₀₂`. -/
  H02 : Matrix (Fin n) (Fin n) ℝ
  /-- Relay-1-to-destination channel matrix `H₁₃`. -/
  H13 : Matrix (Fin n) (Fin n) ℝ
  /-- Relay-2-to-destination channel matrix `H₂₃`. -/
  H23 : Matrix (Fin n) (Fin n) ℝ

/-- Stacked broadcast cut matrix `H₀₁₂` with `H₀₁₂ᵀ = [H₀₁ᵀ  H₀₂ᵀ]`. -/
def H012 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows ch.H01 ch.H02

/-- Definitional unfolding lemma for `H012`. -/
theorem H012_def {n : ℕ} (ch : DiamondChannel n) :
    H012 ch = Matrix.fromRows ch.H01 ch.H02 := by
  unfold H012; rfl

/-- Stacked multiple-access cut matrix `H₁₂₃ = [H₁₃  H₂₃]`. -/
def H123 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromCols ch.H13 ch.H23

/-- Definitional unfolding lemma for `H123`. -/
theorem H123_def {n : ℕ} (ch : DiamondChannel n) :
    H123 ch = Matrix.fromCols ch.H13 ch.H23 := by
  unfold H123; rfl

/-- Point-to-point capacity `C₀₁ = C(H₀₁, 1)` in bits. -/
def C01 {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoCapacity ch.H01 1

theorem C01_def {n : ℕ} (ch : DiamondChannel n) : C01 ch = mimoCapacity ch.H01 1 := by
  unfold C01; rfl

/-- Point-to-point capacity `C₀₂ = C(H₀₂, 1)` in bits. -/
def C02 {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoCapacity ch.H02 1

theorem C02_def {n : ℕ} (ch : DiamondChannel n) : C02 ch = mimoCapacity ch.H02 1 := by
  unfold C02; rfl

/-- Point-to-point capacity `C₁₃ = C(H₁₃, 1)` in bits. -/
def C13 {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoCapacity ch.H13 1

theorem C13_def {n : ℕ} (ch : DiamondChannel n) : C13 ch = mimoCapacity ch.H13 1 := by
  unfold C13; rfl

/-- Point-to-point capacity `C₂₃ = C(H₂₃, 1)` in bits. -/
def C23 {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoCapacity ch.H23 1

theorem C23_def {n : ℕ} (ch : DiamondChannel n) : C23 ch = mimoCapacity ch.H23 1 := by
  unfold C23; rfl

/-- Broadcast-cut capacity `C₀₁₂ = C(H₀₁₂, 1)` in bits. -/
def C012 {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoCapacity (H012 ch) 1

theorem C012_def {n : ℕ} (ch : DiamondChannel n) : C012 ch = mimoCapacity (H012 ch) 1 := by
  unfold C012; rfl

/-- Multiple-access-cut capacity `C₁₂₃ = C(H₁₂₃, 2)` in bits. -/
def C123 {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoCapacity (H123 ch) 2

theorem C123_def {n : ℕ} (ch : DiamondChannel n) : C123 ch = mimoCapacity (H123 ch) 2 := by
  unfold C123; rfl

/-- Optimal transmit covariance `K₀₁` for link `S → R₁`. -/
def K01 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n) ℝ := optimalCov ch.H01 1

/-- Optimal transmit covariance `K₀₂` for link `S → R₂`. -/
def K02 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n) ℝ := optimalCov ch.H02 1

/-- Optimal transmit covariance `K₁₃` for link `R₁ → D`. -/
def K13 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n) ℝ := optimalCov ch.H13 1

/-- Optimal transmit covariance `K₂₃` for link `R₂ → D`. -/
def K23 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n) ℝ := optimalCov ch.H23 1

/-- Optimal transmit covariance `K₀₁₂` for the broadcast cut `H₀₁₂`. -/
def K012 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n) ℝ := optimalCov (H012 ch) 1

/-- Optimal transmit covariance `K₁₂₃` for the multiple-access cut `H₁₂₃`. -/
def K123 {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  optimalCov (H123 ch) 2

/-- Hop-product asymmetry parameter `Δ = C₀₁ C₀₂ - C₁₃ C₂₃`. -/
def deltaParam {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  C01 ch * C02 ch - C13 ch * C23 ch

theorem deltaParam_def {n : ℕ} (ch : DiamondChannel n) :
    deltaParam ch = C01 ch * C02 ch - C13 ch * C23 ch := by
  unfold deltaParam; rfl

theorem C01_nonneg {n : ℕ} (ch : DiamondChannel n) : 0 ≤ C01 ch :=
  mimoCapacity_nonneg ch.H01 zero_le_one

theorem C02_nonneg {n : ℕ} (ch : DiamondChannel n) : 0 ≤ C02 ch :=
  mimoCapacity_nonneg ch.H02 zero_le_one

theorem C13_nonneg {n : ℕ} (ch : DiamondChannel n) : 0 ≤ C13 ch :=
  mimoCapacity_nonneg ch.H13 zero_le_one

theorem C23_nonneg {n : ℕ} (ch : DiamondChannel n) : 0 ≤ C23 ch :=
  mimoCapacity_nonneg ch.H23 zero_le_one

theorem C012_nonneg {n : ℕ} (ch : DiamondChannel n) : 0 ≤ C012 ch :=
  mimoCapacity_nonneg (H012 ch) zero_le_one

theorem C123_nonneg {n : ℕ} (ch : DiamondChannel n) : 0 ≤ C123 ch :=
  mimoCapacity_nonneg (H123 ch) zero_le_two

theorem K13_mem_spectraplex {n : ℕ} (ch : DiamondChannel n) : K13 ch ∈ spectraplex n 1 :=
  optimalCov_mem_spectraplexOf ch.H13 zero_le_one

theorem K13_posSemidef {n : ℕ} (ch : DiamondChannel n) : (K13 ch).PosSemidef :=
  optimalCov_posSemidef ch.H13 zero_le_one

theorem K13_trace_le {n : ℕ} (ch : DiamondChannel n) : (K13 ch).trace ≤ 1 :=
  optimalCov_trace_le ch.H13 zero_le_one

theorem K13_rate_eq {n : ℕ} (ch : DiamondChannel n) : mimoRateBits ch.H13 (K13 ch) = C13 ch :=
  optimalCov_rate_eq ch.H13 zero_le_one

theorem K23_mem_spectraplex {n : ℕ} (ch : DiamondChannel n) : K23 ch ∈ spectraplex n 1 :=
  optimalCov_mem_spectraplexOf ch.H23 zero_le_one

theorem K23_posSemidef {n : ℕ} (ch : DiamondChannel n) : (K23 ch).PosSemidef :=
  optimalCov_posSemidef ch.H23 zero_le_one

theorem K23_trace_le {n : ℕ} (ch : DiamondChannel n) : (K23 ch).trace ≤ 1 :=
  optimalCov_trace_le ch.H23 zero_le_one

theorem K23_rate_eq {n : ℕ} (ch : DiamondChannel n) : mimoRateBits ch.H23 (K23 ch) = C23 ch :=
  optimalCov_rate_eq ch.H23 zero_le_one

/-- Identity `H₁₂₃ H₁₂₃ᵀ = H₁₃ H₁₃ᵀ + H₂₃ H₂₃ᵀ`. -/
theorem H123_mul_transpose {n : ℕ} (ch : DiamondChannel n) :
    H123 ch * (H123 ch)ᵀ = ch.H13 * ch.H13ᵀ + ch.H23 * ch.H23ᵀ := by
  rw [H123_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

private lemma posSemidef_fromBlocks_diag {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · have hAT : Aᵀ = A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hDT : Dᵀ = D := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.isHermitian.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hAT, hDT]
    simp
  · intro x
    have hcalc : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [Fintype.sum_sum_type, dotProduct, mulVec, Matrix.fromBlocks]
    rw [hcalc]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- `C₁₃ ≤ C₁₂₃`. -/
theorem C13_le_C123 {n : ℕ} (ch : DiamondChannel n) : C13 ch ≤ C123 ch := by
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks (K13 ch) 0 0 0
  have hQ : Q ∈ spectraplexOf (Fin n ⊕ Fin n) 2 := by
    rw [mem_spectraplexOf_iff]
    refine ⟨posSemidef_fromBlocks_diag (K13_posSemidef ch) Matrix.PosSemidef.zero, ?_⟩
    have htr : Q.trace = (K13 ch).trace := by
      simp [Q, Matrix.trace, Fintype.sum_sum_type]
    rw [htr]
    exact (K13_trace_le ch).trans one_le_two
  have hmul : H123 ch * Q * (H123 ch)ᵀ = ch.H13 * K13 ch * ch.H13ᵀ := by
    rw [H123_def, Matrix.transpose_fromCols]
    ext i j
    simp [Q, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  have hrate : mimoRateBits (H123 ch) Q = C13 ch := by
    rw [mimoRateBits_def, hmul, ← mimoRateBits_def, K13_rate_eq]
  calc C13 ch = mimoRateBits (H123 ch) Q := hrate.symm
    _ ≤ mimoCapacity (H123 ch) 2 := mimoRateBits_le_mimoCapacity (H123 ch) hQ
    _ = C123 ch := (C123_def ch).symm

/-- `C₂₃ ≤ C₁₂₃`. -/
theorem C23_le_C123 {n : ℕ} (ch : DiamondChannel n) : C23 ch ≤ C123 ch := by
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 0 0 (K23 ch)
  have hQ : Q ∈ spectraplexOf (Fin n ⊕ Fin n) 2 := by
    rw [mem_spectraplexOf_iff]
    refine ⟨posSemidef_fromBlocks_diag Matrix.PosSemidef.zero (K23_posSemidef ch), ?_⟩
    have htr : Q.trace = (K23 ch).trace := by
      simp [Q, Matrix.trace, Fintype.sum_sum_type]
    rw [htr]
    exact (K23_trace_le ch).trans one_le_two
  have hmul : H123 ch * Q * (H123 ch)ᵀ = ch.H23 * K23 ch * ch.H23ᵀ := by
    rw [H123_def, Matrix.transpose_fromCols]
    ext i j
    simp [Q, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  have hrate : mimoRateBits (H123 ch) Q = C23 ch := by
    rw [mimoRateBits_def, hmul, ← mimoRateBits_def, K23_rate_eq]
  calc C23 ch = mimoRateBits (H123 ch) Q := hrate.symm
    _ ≤ mimoCapacity (H123 ch) 2 := mimoRateBits_le_mimoCapacity (H123 ch) hQ
    _ = C123 ch := (C123_def ch).symm

/-- Subadditivity of broadcast-cut capacity: `C₀₁₂ ≤ C₀₁ + C₀₂`. -/
theorem C012_le_C01_add_C02 {n : ℕ} (ch : DiamondChannel n) :
    C012 ch ≤ C01 ch + C02 ch := by
  let K := K012 ch
  have hK : K ∈ spectraplexOf (Fin n) 1 := optimalCov_mem_spectraplexOf (H012 ch) zero_le_one
  have hK_psd : K.PosSemidef := (mem_spectraplexOf_iff.mp hK).1
  have hKT : Kᵀ = K := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK_psd.isHermitian.eq
  let A := 1 + ch.H01 * K * ch.H01ᵀ
  let B := ch.H01 * K * ch.H02ᵀ
  let D := 1 + ch.H02 * K * ch.H02ᵀ
  have hblocks : 1 + H012 ch * K * (H012 ch)ᵀ = Matrix.fromBlocks A B Bᴴ D := by
    have hBH : Bᴴ = ch.H02 * K * ch.H01ᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [B, Matrix.transpose_mul, Matrix.mul_assoc, hKT]
    rw [H012_def, Matrix.transpose_fromRows, hBH]
    ext (i | i) (j | j) <;>
      simp [A, B, D, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
  have hM_psd : (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
    rw [← hblocks]
    have h1 : (H012 ch * K * (H012 ch)ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hK_psd.mul_mul_conjTranspose_same (H012 ch)
    exact Matrix.PosSemidef.one.add h1
  have hdetA : 1 ≤ A.det := one_le_det_one_add_mul_transpose ch.H01 hK_psd
  have hdetD : 1 ≤ D.det := one_le_det_one_add_mul_transpose ch.H02 hK_psd
  have hdetM_pos : 0 < (1 + H012 ch * K * (H012 ch)ᵀ).det :=
    zero_lt_one.trans_le (one_le_det_one_add_mul_transpose (H012 ch) hK_psd)
  have hdet_le : (1 + H012 ch * K * (H012 ch)ᵀ).det ≤ A.det * D.det := by
    rw [hblocks]
    exact hM_psd.det_fromBlocks_le
  have hlog : Real.logb 2 (1 + H012 ch * K * (H012 ch)ᵀ).det ≤
      Real.logb 2 A.det + Real.logb 2 D.det := by
    calc Real.logb 2 (1 + H012 ch * K * (H012 ch)ᵀ).det
        ≤ Real.logb 2 (A.det * D.det) :=
          Real.logb_le_logb_of_le (by norm_num) hdetM_pos hdet_le
      _ = Real.logb 2 A.det + Real.logb 2 D.det :=
          Real.logb_mul (zero_lt_one.trans_le hdetA).ne' (zero_lt_one.trans_le hdetD).ne'
  calc C012 ch = mimoRateBits (H012 ch) K := (optimalCov_rate_eq (H012 ch) zero_le_one).symm
    _ ≤ mimoRateBits ch.H01 K + mimoRateBits ch.H02 K := by
        rw [mimoRateBits_def, mimoRateBits_def, mimoRateBits_def]
        linarith
    _ ≤ C01 ch + C02 ch :=
        add_le_add (mimoRateBits_le_mimoCapacity ch.H01 hK) (mimoRateBits_le_mimoCapacity ch.H02 hK)

/-! ### Half-Duplex Cut-Set Capacity Bound -/

/-- Cut-set objective evaluated at relaying schedule `(t₁, t₂, t₃, t₄)`. -/
def cutSetVal {n : ℕ} (ch : DiamondChannel n) (t1 t2 t3 t4 : ℝ) : ℝ :=
  min (t1 * C01 ch + t2 * C02 ch + t4 * C012 ch)
    (min (t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch)
      (min (t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch)
        (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch)))

theorem cutSetVal_def {n : ℕ} (ch : DiamondChannel n) (t1 t2 t3 t4 : ℝ) :
    cutSetVal ch t1 t2 t3 t4 =
      min (t1 * C01 ch + t2 * C02 ch + t4 * C012 ch)
        (min (t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch)
          (min (t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch)
            (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch))) := by
  unfold cutSetVal; rfl

/-- Half-duplex cut-set capacity upper bound maximized over all valid time-sharing schedules
`t₁, t₂, t₃, t₄ ≥ 0` with `t₁ + t₂ + t₃ + t₄ = 1`. -/
def cutSetCapacity {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  sSup {r | ∃ t1 t2 t3 t4, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
    t1 + t2 + t3 + t4 = 1 ∧ r = cutSetVal ch t1 t2 t3 t4}

theorem cutSetCapacity_def {n : ℕ} (ch : DiamondChannel n) :
    cutSetCapacity ch =
      sSup {r | ∃ t1 t2 t3 t4, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ r = cutSetVal ch t1 t2 t3 t4} := by
  unfold cutSetCapacity; rfl

/-- The set of cut-set objective values over valid schedules is bounded above. -/
theorem bddAbove_cutSetVal {n : ℕ} (ch : DiamondChannel n) :
    BddAbove {r | ∃ t1 t2 t3 t4, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
      t1 + t2 + t3 + t4 = 1 ∧ r = cutSetVal ch t1 t2 t3 t4} := by
  refine ⟨C01 ch + C02 ch + C012 ch, ?_⟩
  rintro _ ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, hsum, rfl⟩
  have h1 : t1 ≤ 1 := by linarith
  have h2 : t2 ≤ 1 := by linarith
  have h4 : t4 ≤ 1 := by linarith
  calc cutSetVal ch t1 t2 t3 t4
      ≤ t1 * C01 ch + t2 * C02 ch + t4 * C012 ch := min_le_left _ _
    _ ≤ 1 * C01 ch + 1 * C02 ch + 1 * C012 ch := by
        gcongr
        · exact C01_nonneg ch
        · exact C02_nonneg ch
        · exact C012_nonneg ch
    _ = C01 ch + C02 ch + C012 ch := by ring

/-- Any valid time-sharing schedule achieves at most `cutSetCapacity ch`. -/
theorem cutSetVal_le_cutSetCapacity {n : ℕ} (ch : DiamondChannel n)
    {t1 t2 t3 t4 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hsum : t1 + t2 + t3 + t4 = 1) :
    cutSetVal ch t1 t2 t3 t4 ≤ cutSetCapacity ch := by
  rw [cutSetCapacity_def]
  exact le_csSup (bddAbove_cutSetVal ch) ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, hsum, rfl⟩

/-! ### MAC Rate Region, MDF-MAC Protocol & 1-Step Iterative Waterfilling -/

/-- Multiple-access sum rate `(1 / 2) log₂ det(I + H₁₃ Q₁ H₁₃ᵀ + H₂₃ Q₂ H₂₃ᵀ)` in bits. -/
def macSumRate {n : ℕ} (ch : DiamondChannel n)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (1 + ch.H13 * Q1 * ch.H13ᵀ + ch.H23 * Q2 * ch.H23ᵀ).det

theorem macSumRate_def {n : ℕ} (ch : DiamondChannel n)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℝ) :
    macSumRate ch Q1 Q2 =
      (1 / 2) * Real.logb 2 (1 + ch.H13 * Q1 * ch.H13ᵀ + ch.H23 * Q2 * ch.H23ᵀ).det := by
  unfold macSumRate; rfl

theorem continuousOn_macSumRate {n : ℕ} (ch : DiamondChannel n) :
    ContinuousOn (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      macSumRate ch p.1 p.2) (spectraplex n 1 ×ˢ spectraplex n 1) := by
  have hdet : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (1 + ch.H13 * p.1 * ch.H13ᵀ + ch.H23 * p.2 * ch.H23ᵀ).det) := by
    fun_prop
  have hlog : ContinuousOn (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      Real.log (1 + ch.H13 * p.1 * ch.H13ᵀ + ch.H23 * p.2 * ch.H23ᵀ).det)
      (spectraplex n 1 ×ˢ spectraplex n 1) := by
    refine Real.continuousOn_log.comp hdet.continuousOn fun p hp ↦ ?_
    have h1 : (ch.H13 * p.1 * ch.H13ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hp.1.1.mul_mul_conjTranspose_same ch.H13
    have h2 : (ch.H23 * p.2 * ch.H23ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hp.2.1.mul_mul_conjTranspose_same ch.H23
    have hdet1 : 1 ≤ (1 + ch.H13 * p.1 * ch.H13ᵀ + ch.H23 * p.2 * ch.H23ᵀ).det := by
      rw [add_assoc]
      exact (h1.add h2).one_le_det_one_add
    exact (zero_lt_one.trans_le hdet1).ne'
  have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      macSumRate ch p.1 p.2) =
      fun p ↦ (1 / 2) * (Real.log (1 + ch.H13 * p.1 * ch.H13ᵀ + ch.H23 * p.2 * ch.H23ᵀ).det /
        Real.log 2) := by
    ext p; rw [macSumRate_def, Real.logb]
  rw [heq]
  exact continuousOn_const.mul (hlog.div_const _)

/-- Rate pair `(R₁, R₂)` lies in the MAC pentagon `𝒞'_MAC(Q₁, Q₂)` for covariances `(Q₁, Q₂)`. -/
def inMacPentagon {n : ℕ} (ch : DiamondChannel n)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℝ) (R1 R2 : ℝ) : Prop :=
  R1 ≤ mimoRateBits ch.H13 Q1 ∧
    R2 ≤ mimoRateBits ch.H23 Q2 ∧
    R1 + R2 ≤ macSumRate ch Q1 Q2

@[simp]
theorem inMacPentagon_iff {n : ℕ} (ch : DiamondChannel n)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℝ) (R1 R2 : ℝ) :
    inMacPentagon ch Q1 Q2 R1 R2 ↔
      R1 ≤ mimoRateBits ch.H13 Q1 ∧
      R2 ≤ mimoRateBits ch.H23 Q2 ∧
      R1 + R2 ≤ macSumRate ch Q1 Q2 := by
  unfold inMacPentagon; rfl

/-- Rate pair `(R₁, R₂)` lies in the MIMO MAC capacity region `𝒞_MAC` (union over feasible
`(Q₁, Q₂)` in `spectraplex n 1`). -/
def inMacCapacityRegion {n : ℕ} (ch : DiamondChannel n) (R1 R2 : ℝ) : Prop :=
  ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1, inMacPentagon ch Q1 Q2 R1 R2

@[simp]
theorem inMacCapacityRegion_iff {n : ℕ} (ch : DiamondChannel n) (R1 R2 : ℝ) :
    inMacCapacityRegion ch R1 R2 ↔
      ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1, inMacPentagon ch Q1 Q2 R1 R2 := by
  unfold inMacCapacityRegion; rfl

/-- MIMO MAC sum capacity `C_sum = max_{Q₁, Q₂ ∈ spectraplex n 1} macSumRate ch Q₁ Q₂` in bits. -/
def Csum {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  sSup {r | ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1, r = macSumRate ch Q1 Q2}

theorem Csum_def {n : ℕ} (ch : DiamondChannel n) :
    Csum ch =
      sSup {r | ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1, r = macSumRate ch Q1 Q2} := by
  unfold Csum; rfl

theorem bddAbove_macSumRate {n : ℕ} (ch : DiamondChannel n) :
    BddAbove {r | ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1, r = macSumRate ch Q1 Q2} := by
  have hcomp : IsCompact (spectraplex n 1 ×ˢ spectraplex n 1) :=
    (isCompact_spectraplex n 1).prod (isCompact_spectraplex n 1)
  have hsub : {r | ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1, r = macSumRate ch Q1 Q2} ⊆
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        macSumRate ch p.1 p.2) '' (spectraplex n 1 ×ˢ spectraplex n 1) := by
    rintro _ ⟨Q1, hQ1, Q2, hQ2, rfl⟩
    exact ⟨(Q1, Q2), ⟨hQ1, hQ2⟩, rfl⟩
  exact (hcomp.image_of_continuousOn (continuousOn_macSumRate ch)).bddAbove.mono hsub

theorem macSumRate_le_Csum {n : ℕ} (ch : DiamondChannel n)
    {Q1 Q2 : Matrix (Fin n) (Fin n) ℝ} (hQ1 : Q1 ∈ spectraplex n 1) (hQ2 : Q2 ∈ spectraplex n 1) :
    macSumRate ch Q1 Q2 ≤ Csum ch := by
  rw [Csum_def]
  exact le_csSup (bddAbove_macSumRate ch) ⟨Q1, hQ1, Q2, hQ2, rfl⟩

/-- Attainment of `Csum ch` by a feasible pair `(Q₁, Q₂)` in `spectraplex n 1`. -/
theorem exists_optimalMacCov {n : ℕ} (ch : DiamondChannel n) :
    ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1,
      macSumRate ch Q1 Q2 = Csum ch ∧
        ∀ P1 ∈ spectraplex n 1, ∀ P2 ∈ spectraplex n 1, macSumRate ch P1 P2 ≤ Csum ch := by
  obtain ⟨⟨Q1, Q2⟩, hmem, hmax⟩ :=
    ((isCompact_spectraplex n 1).prod (isCompact_spectraplex n 1)).exists_isMaxOn
      ((nonempty_spectraplex zero_le_one).prod (nonempty_spectraplex zero_le_one))
      (continuousOn_macSumRate ch)
  obtain ⟨hQ1, hQ2⟩ := Set.mem_prod.mp hmem
  have heq : macSumRate ch Q1 Q2 = Csum ch := by
    refine le_antisymm (macSumRate_le_Csum ch hQ1 hQ2) ?_
    rw [Csum_def]
    refine csSup_le ⟨macSumRate ch Q1 Q2, Q1, hQ1, Q2, hQ2, rfl⟩ ?_
    rintro _ ⟨P1, hP1, P2, hP2, rfl⟩
    have hle : macSumRate ch (P1, P2).1 (P1, P2).2 ≤ macSumRate ch (Q1, Q2).1 (Q1, Q2).2 :=
      hmax (Set.mk_mem_prod hP1 hP2)
    dsimp only at hle
    exact hle
  exact ⟨Q1, hQ1, Q2, hQ2, heq, fun P1 hP1 P2 hP2 ↦ macSumRate_le_Csum ch hP1 hP2⟩

/-- MAC sum capacity is bounded by the cooperative MAC cut capacity: `C_sum ≤ C₁₂₃`. -/
theorem Csum_le_C123 {n : ℕ} (ch : DiamondChannel n) : Csum ch ≤ C123 ch := by
  obtain ⟨Q1, hQ1, Q2, hQ2, heq, _⟩ := exists_optimalMacCov ch
  rw [← heq]
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks Q1 0 0 Q2
  have hQ : Q ∈ spectraplexOf (Fin n ⊕ Fin n) 2 := by
    rw [mem_spectraplexOf_iff]
    refine ⟨posSemidef_fromBlocks_diag (mem_spectraplex_iff.mp hQ1).1
      (mem_spectraplex_iff.mp hQ2).1, ?_⟩
    have htr : Q.trace = Q1.trace + Q2.trace := by
      simp [Q, Matrix.trace, Fintype.sum_sum_type]
    rw [htr]
    linarith [(mem_spectraplex_iff.mp hQ1).2, (mem_spectraplex_iff.mp hQ2).2]
  have hmul : H123 ch * Q * (H123 ch)ᵀ = ch.H13 * Q1 * ch.H13ᵀ + ch.H23 * Q2 * ch.H23ᵀ := by
    rw [H123_def, Matrix.transpose_fromCols]
    ext i j
    simp [Q, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  have hrate : macSumRate ch Q1 Q2 = mimoRateBits (H123 ch) Q := by
    rw [macSumRate_def, mimoRateBits_def, hmul, add_assoc]
  rw [hrate, C123_def]
  exact mimoRateBits_le_mimoCapacity (H123 ch) hQ

/-- Objective of the MDF-MAC scheme for schedule `(t₁, t₂)` and MAC rates `(R₁, R₂)`. -/
def mdfMacRateForSchedule {n : ℕ} (ch : DiamondChannel n) (t1 t2 R1 R2 : ℝ) : ℝ :=
  min (t1 * C01 ch) (t2 * C13 ch + R1) + min (t2 * C02 ch) (t1 * C23 ch + R2)

theorem mdfMacRateForSchedule_def {n : ℕ} (ch : DiamondChannel n) (t1 t2 R1 R2 : ℝ) :
    mdfMacRateForSchedule ch t1 t2 R1 R2 =
      min (t1 * C01 ch) (t2 * C13 ch + R1) + min (t2 * C02 ch) (t1 * C23 ch + R2) := by
  unfold mdfMacRateForSchedule; rfl

/-- Maximum MDF-MAC achievable rate for fixed MAC transmit covariances `(Q₁, Q₂)`. -/
def mdfMacRateAtCov {n : ℕ} (ch : DiamondChannel n)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r | ∃ t1 t2 t3 R1 R2, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
    R1 ≤ t3 * mimoRateBits ch.H13 Q1 ∧ R2 ≤ t3 * mimoRateBits ch.H23 Q2 ∧
    R1 + R2 ≤ t3 * macSumRate ch Q1 Q2 ∧ r = mdfMacRateForSchedule ch t1 t2 R1 R2}

theorem mdfMacRateAtCov_def {n : ℕ} (ch : DiamondChannel n)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℝ) :
    mdfMacRateAtCov ch Q1 Q2 =
      sSup {r | ∃ t1 t2 t3 R1 R2, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
        R1 ≤ t3 * mimoRateBits ch.H13 Q1 ∧ R2 ≤ t3 * mimoRateBits ch.H23 Q2 ∧
        R1 + R2 ≤ t3 * macSumRate ch Q1 Q2 ∧ r = mdfMacRateForSchedule ch t1 t2 R1 R2} := by
  unfold mdfMacRateAtCov; rfl

/-- Overall maximum achievable rate `R_MAC` of the MDF-MAC protocol over all feasible
`(Q₁, Q₂)` in `spectraplex n 1`. -/
def mdfMacRate {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  sSup {r | ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1, r = mdfMacRateAtCov ch Q1 Q2}

theorem mdfMacRate_def {n : ℕ} (ch : DiamondChannel n) :
    mdfMacRate ch =
      sSup {r | ∃ Q1 ∈ spectraplex n 1, ∃ Q2 ∈ spectraplex n 1,
        r = mdfMacRateAtCov ch Q1 Q2} := by
  unfold mdfMacRate; rfl

private lemma mdfMacRateAtCov_le_C01_add_C02 {n : ℕ} (ch : DiamondChannel n)
    {Q1 Q2 : Matrix (Fin n) (Fin n) ℝ} (hQ1 : Q1 ∈ spectraplex n 1) (hQ2 : Q2 ∈ spectraplex n 1) :
    mdfMacRateAtCov ch Q1 Q2 ≤ C01 ch + C02 ch := by
  rw [mdfMacRateAtCov_def]
  have h1 : (ch.H13 * Q1 * ch.H13ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ1.1.mul_mul_conjTranspose_same ch.H13
  have h2 : (ch.H23 * Q2 * ch.H23ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ2.1.mul_mul_conjTranspose_same ch.H23
  have hsum_nonneg : 0 ≤ macSumRate ch Q1 Q2 := by
    rw [macSumRate_def]
    refine mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) ?_)
    rw [add_assoc]
    exact (h1.add h2).one_le_det_one_add
  refine csSup_le ⟨0, 0, 0, 1, 0, 0, le_rfl, le_rfl, zero_le_one, by norm_num,
    by simp [mimoRateBits_nonneg ch.H13 hQ1.1],
    by simp [mimoRateBits_nonneg ch.H23 hQ2.1],
    by simp [hsum_nonneg], by simp [mdfMacRateForSchedule_def]⟩ ?_
  rintro _ ⟨t1, t2, t3, R1, R2, ht1, ht2, ht3, hsum, _, _, _, rfl⟩
  have ht1_le : t1 ≤ 1 := by linarith
  have ht2_le : t2 ≤ 1 := by linarith
  calc mdfMacRateForSchedule ch t1 t2 R1 R2
      ≤ t1 * C01 ch + t2 * C02 ch := add_le_add (min_le_left _ _) (min_le_left _ _)
    _ ≤ 1 * C01 ch + 1 * C02 ch := by
        gcongr
        · exact C01_nonneg ch
        · exact C02_nonneg ch
    _ = C01 ch + C02 ch := by ring

/-- Any feasible schedule and MAC rate pair achieves at most `mdfMacRateAtCov ch Q₁ Q₂`. -/
theorem mdfMacRateForSchedule_le_mdfMacRateAtCov {n : ℕ} (ch : DiamondChannel n)
    {Q1 Q2 : Matrix (Fin n) (Fin n) ℝ} {t1 t2 t3 R1 R2 : ℝ}
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (hsum : t1 + t2 + t3 = 1)
    (hR1 : R1 ≤ t3 * mimoRateBits ch.H13 Q1) (hR2 : R2 ≤ t3 * mimoRateBits ch.H23 Q2)
    (hR12 : R1 + R2 ≤ t3 * macSumRate ch Q1 Q2) :
    mdfMacRateForSchedule ch t1 t2 R1 R2 ≤ mdfMacRateAtCov ch Q1 Q2 := by
  rw [mdfMacRateAtCov_def]
  refine le_csSup ⟨C01 ch + C02 ch, ?_⟩
    ⟨t1, t2, t3, R1, R2, ht1, ht2, ht3, hsum, hR1, hR2, hR12, rfl⟩
  rintro _ ⟨s1, s2, s3, S1, S2, hs1, hs2, hs3, hssum, _, _, _, rfl⟩
  have hs1_le : s1 ≤ 1 := by linarith
  have hs2_le : s2 ≤ 1 := by linarith
  calc mdfMacRateForSchedule ch s1 s2 S1 S2
      ≤ s1 * C01 ch + s2 * C02 ch := add_le_add (min_le_left _ _) (min_le_left _ _)
    _ ≤ 1 * C01 ch + 1 * C02 ch := by
        gcongr
        · exact C01_nonneg ch
        · exact C02_nonneg ch
    _ = C01 ch + C02 ch := by ring

/-- For any feasible covariances `(Q₁, Q₂)`, `mdfMacRateAtCov ch Q₁ Q₂ ≤ mdfMacRate ch`. -/
theorem mdfMacRateAtCov_le_mdfMacRate {n : ℕ} (ch : DiamondChannel n)
    {Q1 Q2 : Matrix (Fin n) (Fin n) ℝ} (hQ1 : Q1 ∈ spectraplex n 1) (hQ2 : Q2 ∈ spectraplex n 1) :
    mdfMacRateAtCov ch Q1 Q2 ≤ mdfMacRate ch := by
  rw [mdfMacRate_def]
  refine le_csSup ⟨C01 ch + C02 ch, ?_⟩ ⟨Q1, hQ1, Q2, hQ2, rfl⟩
  rintro _ ⟨P1, hP1, P2, hP2, rfl⟩
  exact mdfMacRateAtCov_le_C01_add_C02 ch hP1 hP2

/-- Existence of a one-step waterfilling covariance `K'₂₃` maximizing `macSumRate ch K₁₃ Q₂`. -/
theorem exists_waterfillCov2 {n : ℕ} (ch : DiamondChannel n) :
    ∃ K ∈ spectraplex n 1, ∀ Q2 ∈ spectraplex n 1,
      macSumRate ch (K13 ch) Q2 ≤ macSumRate ch (K13 ch) K := by
  have hcont : ContinuousOn (fun Q2 : Matrix (Fin n) (Fin n) ℝ ↦ macSumRate ch (K13 ch) Q2)
      (spectraplex n 1) := by
    have hcomp := (continuousOn_macSumRate ch).comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun Q2 hQ2 ↦ Set.mk_mem_prod (K13_mem_spectraplex ch) hQ2)
    simpa [Function.comp_def] using hcomp
  exact (isCompact_spectraplex n 1).exists_isMaxOn
    (nonempty_spectraplex zero_le_one) hcont

/-- One-step iterative waterfilling covariance `K'₂₃` at relay `R₂` given `Q₁ = K₁₃`. -/
def K23' {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n) ℝ :=
  (exists_waterfillCov2 ch).choose

theorem K23'_mem_spectraplex {n : ℕ} (ch : DiamondChannel n) :
    K23' ch ∈ spectraplex n 1 :=
  (exists_waterfillCov2 ch).choose_spec.1

theorem K23'_posSemidef {n : ℕ} (ch : DiamondChannel n) :
    (K23' ch).PosSemidef :=
  (mem_spectraplex_iff.mp (K23'_mem_spectraplex ch)).1

theorem K23'_trace_le {n : ℕ} (ch : DiamondChannel n) :
    (K23' ch).trace ≤ 1 :=
  (mem_spectraplex_iff.mp (K23'_mem_spectraplex ch)).2

theorem macSumRate_le_K23' {n : ℕ} (ch : DiamondChannel n)
    {Q2 : Matrix (Fin n) (Fin n) ℝ} (hQ2 : Q2 ∈ spectraplex n 1) :
    macSumRate ch (K13 ch) Q2 ≤ macSumRate ch (K13 ch) (K23' ch) :=
  (exists_waterfillCov2 ch).choose_spec.2 Q2 hQ2

/-- Existence of a one-step waterfilling covariance `K'₁₃` maximizing `macSumRate ch Q₁ K₂₃`. -/
theorem exists_waterfillCov1 {n : ℕ} (ch : DiamondChannel n) :
    ∃ K ∈ spectraplex n 1, ∀ Q1 ∈ spectraplex n 1,
      macSumRate ch Q1 (K23 ch) ≤ macSumRate ch K (K23 ch) := by
  have hcont : ContinuousOn (fun Q1 : Matrix (Fin n) (Fin n) ℝ ↦ macSumRate ch Q1 (K23 ch))
      (spectraplex n 1) := by
    have hcomp := (continuousOn_macSumRate ch).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun Q1 hQ1 ↦ Set.mk_mem_prod hQ1 (K23_mem_spectraplex ch))
    simpa [Function.comp_def] using hcomp
  exact (isCompact_spectraplex n 1).exists_isMaxOn
    (nonempty_spectraplex zero_le_one) hcont

/-- One-step iterative waterfilling covariance `K'₁₃` at relay `R₁` given `Q₂ = K₂₃`. -/
def K13' {n : ℕ} (ch : DiamondChannel n) : Matrix (Fin n) (Fin n) ℝ :=
  (exists_waterfillCov1 ch).choose

theorem K13'_mem_spectraplex {n : ℕ} (ch : DiamondChannel n) :
    K13' ch ∈ spectraplex n 1 :=
  (exists_waterfillCov1 ch).choose_spec.1

theorem K13'_posSemidef {n : ℕ} (ch : DiamondChannel n) :
    (K13' ch).PosSemidef :=
  (mem_spectraplex_iff.mp (K13'_mem_spectraplex ch)).1

theorem K13'_trace_le {n : ℕ} (ch : DiamondChannel n) :
    (K13' ch).trace ≤ 1 :=
  (mem_spectraplex_iff.mp (K13'_mem_spectraplex ch)).2

theorem macSumRate_le_K13' {n : ℕ} (ch : DiamondChannel n)
    {Q1 : Matrix (Fin n) (Fin n) ℝ} (hQ1 : Q1 ∈ spectraplex n 1) :
    macSumRate ch Q1 (K23 ch) ≤ macSumRate ch (K13' ch) (K23 ch) :=
  (exists_waterfillCov1 ch).choose_spec.2 Q1 hQ1

/-- Single-user rate `C'₂₃` at relay `R₂` under covariance `K'₂₃`. -/
def C23' {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoRateBits ch.H23 (K23' ch)

theorem C23'_def {n : ℕ} (ch : DiamondChannel n) : C23' ch = mimoRateBits ch.H23 (K23' ch) := by
  unfold C23'; rfl

/-- MAC sum rate `C'_MAC1` achieved by `(K₁₃, K'₂₃)`. -/
def Cmac1' {n : ℕ} (ch : DiamondChannel n) : ℝ := macSumRate ch (K13 ch) (K23' ch)

theorem Cmac1'_def {n : ℕ} (ch : DiamondChannel n) :
    Cmac1' ch = macSumRate ch (K13 ch) (K23' ch) := by
  unfold Cmac1'; rfl

/-- Single-user rate `C'₁₃` at relay `R₁` under covariance `K'₁₃`. -/
def C13' {n : ℕ} (ch : DiamondChannel n) : ℝ := mimoRateBits ch.H13 (K13' ch)

theorem C13'_def {n : ℕ} (ch : DiamondChannel n) : C13' ch = mimoRateBits ch.H13 (K13' ch) := by
  unfold C13'; rfl

/-- MAC sum rate `C'_MAC2` achieved by `(K'₁₃, K₂₃)`. -/
def Cmac2' {n : ℕ} (ch : DiamondChannel n) : ℝ := macSumRate ch (K13' ch) (K23 ch)

theorem Cmac2'_def {n : ℕ} (ch : DiamondChannel n) :
    Cmac2' ch = macSumRate ch (K13' ch) (K23 ch) := by
  unfold Cmac2'; rfl

/-- `C₁₃ ≤ C'_MAC1`. -/
theorem C13_le_Cmac1' {n : ℕ} (ch : DiamondChannel n) : C13 ch ≤ Cmac1' ch := by
  have h0 : macSumRate ch (K13 ch) 0 = C13 ch := by
    rw [macSumRate_def, ← K13_rate_eq ch, mimoRateBits_def]
    simp
  rw [← h0, Cmac1'_def]
  exact macSumRate_le_K23' ch (zero_mem_spectraplex zero_le_one)

/-- `C₂₃ ≤ C'_MAC2`. -/
theorem C23_le_Cmac2' {n : ℕ} (ch : DiamondChannel n) : C23 ch ≤ Cmac2' ch := by
  have h0 : macSumRate ch 0 (K23 ch) = C23 ch := by
    rw [macSumRate_def, ← K23_rate_eq ch, mimoRateBits_def]
    simp
  rw [← h0, Cmac2'_def]
  exact macSumRate_le_K13' ch (zero_mem_spectraplex zero_le_one)

/-- `C'_MAC1 ≤ C_sum`. -/
theorem Cmac1'_le_Csum {n : ℕ} (ch : DiamondChannel n) : Cmac1' ch ≤ Csum ch :=
  macSumRate_le_Csum ch (K13_mem_spectraplex ch) (K23'_mem_spectraplex ch)

/-- `C'_MAC2 ≤ C_sum`. -/
theorem Cmac2'_le_Csum {n : ℕ} (ch : DiamondChannel n) : Cmac2' ch ≤ Csum ch :=
  macSumRate_le_Csum ch (K13'_mem_spectraplex ch) (K23_mem_spectraplex ch)

private lemma logb_det_one_add_add_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (1 / 2) * Real.logb 2 (1 + A + B).det ≤
      (1 / 2) * Real.logb 2 (1 + A).det + (1 / 2) * Real.logb 2 (1 + B).det := by
  have hA0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hB0 : 0 ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  let sA := CFC.sqrt A
  let sB := CFC.sqrt B
  have hsA_psd : sA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsB_psd : sB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hsAT : sAᵀ = sA := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsA_psd.isHermitian.eq
  have hsBT : sBᵀ = sB := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsB_psd.isHermitian.eq
  have hsA_sq : sA * sA = A := CFC.sqrt_mul_sqrt_self A hA0
  have hsB_sq : sB * sB = B := CFC.sqrt_mul_sqrt_self B hB0
  let X : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.fromRows sA sB
  have hXXT : 1 + X * Xᵀ = Matrix.fromBlocks (1 + A) (sA * sB) (sA * sB)ᴴ (1 + B) := by
    have hXH : (sA * sB)ᴴ = sB * sA := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hsAT, hsBT]
    have h11 : sA * sAᵀ = A := by rw [hsAT, hsA_sq]
    have h12 : sA * sBᵀ = sA * sB := by rw [hsBT]
    have h21 : sB * sAᵀ = sB * sA := by rw [hsAT]
    have h22 : sB * sBᵀ = B := by rw [hsBT, hsB_sq]
    rw [hXH]
    dsimp only [X]
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, h11, h12, h21, h22]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hXTX : 1 + Xᵀ * X = 1 + A + B := by
    dsimp only [X]
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, hsAT, hsBT, hsA_sq, hsB_sq,
      add_assoc]
  have hdet_eq :
      (1 + A + B).det = (Matrix.fromBlocks (1 + A) (sA * sB) (sA * sB)ᴴ (1 + B)).det := by
    rw [← hXTX, ← hXXT, Matrix.det_one_add_mul_comm]
  have hblk_psd : (Matrix.fromBlocks (1 + A) (sA * sB) (sA * sB)ᴴ (1 + B)).PosSemidef := by
    rw [← hXXT]
    have hX : (X * Xᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose X
    exact Matrix.PosSemidef.one.add hX
  have hdet_pos : 0 < (1 + A + B).det := by
    rw [add_assoc]
    exact zero_lt_one.trans_le (hA.add hB).one_le_det_one_add
  have hdetA : 1 ≤ (1 + A).det := hA.one_le_det_one_add
  have hdetB : 1 ≤ (1 + B).det := hB.one_le_det_one_add
  have hdet_le : (1 + A + B).det ≤ (1 + A).det * (1 + B).det := by
    rw [hdet_eq]
    exact hblk_psd.det_fromBlocks_le
  have hlog : Real.logb 2 (1 + A + B).det ≤ Real.logb 2 (1 + A).det + Real.logb 2 (1 + B).det := by
    calc Real.logb 2 (1 + A + B).det
        ≤ Real.logb 2 ((1 + A).det * (1 + B).det) :=
          Real.logb_le_logb_of_le (by norm_num) hdet_pos hdet_le
      _ = Real.logb 2 (1 + A).det + Real.logb 2 (1 + B).det :=
          Real.logb_mul (zero_lt_one.trans_le hdetA).ne' (zero_lt_one.trans_le hdetB).ne'
  linarith

/-- Subadditivity of MAC sum rate at `(K₁₃, K'₂₃)`: `C'_MAC1 ≤ C₁₃ + C'₂₃`. -/
theorem Cmac1'_le_C13_add_C23' {n : ℕ} (ch : DiamondChannel n) :
    Cmac1' ch ≤ C13 ch + C23' ch := by
  rw [Cmac1'_def, macSumRate_def, ← K13_rate_eq ch, mimoRateBits_def, C23'_def, mimoRateBits_def]
  have hA : (ch.H13 * K13 ch * ch.H13ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (K13_posSemidef ch).mul_mul_conjTranspose_same ch.H13
  have hB : (ch.H23 * K23' ch * ch.H23ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (K23'_posSemidef ch).mul_mul_conjTranspose_same ch.H23
  exact logb_det_one_add_add_le hA hB

/-- Subadditivity of MAC sum rate at `(K'₁₃, K₂₃)`: `C'_MAC2 ≤ C'₁₃ + C₂₃`. -/
theorem Cmac2'_le_C13'_add_C23 {n : ℕ} (ch : DiamondChannel n) :
    Cmac2' ch ≤ C13' ch + C23 ch := by
  rw [Cmac2'_def, macSumRate_def, C13'_def, mimoRateBits_def, ← K23_rate_eq ch, mimoRateBits_def]
  have hA : (ch.H13 * K13' ch * ch.H13ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (K13'_posSemidef ch).mul_mul_conjTranspose_same ch.H13
  have hB : (ch.H23 * K23 ch * ch.H23ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (K23_posSemidef ch).mul_mul_conjTranspose_same ch.H23
  exact logb_det_one_add_add_le hA hB

end

end

end Papers.arxiv_1602_01982
