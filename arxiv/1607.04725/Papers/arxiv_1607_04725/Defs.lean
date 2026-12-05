module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Claridge, Ioannis Chatzigeorgiou,
   "Probability of Partially Decoding Network-Coded Messages", arXiv:1607.04725 (v1),
   https://arxiv.org/abs/1607.04725, DOI: https://doi.org/10.1109/LCOMM.2017.2704110. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Definitions for Partial Decoding Probabilities in Random Linear Network Coding

This module defines the algebraic and probabilistic objects from Sections 2–4 of
Claridge and Chatzigeorgiou (`arXiv:1607.04725v1`):
- Integer-lower-index Gaussian $q$-binomial coefficients `qBinomZ`, extending `qBinom` by $0$ on
  negative lower indices so alternating sums over $j \in \{0, \dots, k - x\}$ match standard
  mathematical convention.
- Coding matrix rowspaces `rowSpace`, standard unit coding vectors `unitVec`, recoverable source
  packet index sets `recoveredIndices` and `subspaceRecoveredIndices`, and systematic RLNC coding
  matrices `sysCodingMatrix` / `sysReceivedMatrix`.
- Exact finite-ensemble recovery probabilities `condProbExactRank`, `condProbAtLeastRank`,
  `nonSysProbAtLeast`, `sysProbAtLeast`, and broadcast erasure channel recovery probabilities
  `becFullSum` and `becProbAtLeast`.
- Closed-form analytical expressions `condExactFormula`, `condAtLeastFormula`, `nonSysFormula`,
  `sysFormula`, and `sysInitFormula`.

## Main declarations

- `qBinomZ`, `qBinomZ_def`, `qBinomZ_ofNat`, `qBinomZ_of_lt_zero`, `qBinomZ_sub_of_le`,
  `qBinomZ_sub_of_gt`: integer-lower-index Gaussian binomial coefficient.
- `rowSpace`, `rowSpace_def`, `row_mem_rowSpace`, `mem_rowSpace_iff`,
  `finrank_rowSpace_eq_rank`: rowspace of an $n \times k$ coding matrix over a finite field.
- `unitVec`, `unitVec_def`, `unitVec_apply`, `linearIndependent_unitVec`: $i$-th standard basis
  coding vector of length $k$.
- `recoveredIndices`, `subspaceRecoveredIndices`, `card_recoveredIndices_le_rank`: set of
  recoverable source packet indices $X = \{i : \mathbf{e}_i \in \mathrm{Row}(\mathbf{M})\}$.
- `sysCodingMatrix`, `sysReceivedMatrix`: systematic RLNC encoding matrix and received submatrix.
- `condProbExactRank`, `condProbAtLeastRank`, `nonSysProbAtLeast`, `sysProbAtLeast`,
  `becFullSum`, `becProbAtLeast`: exact finite-ensemble and erasure-channel probabilities.
- `condExactFormula`, `condAtLeastFormula`, `nonSysFormula`, `sysFormula`, `sysInitFormula`:
  analytical closed-form formulas from Eqs. (1), (6), (7), (11), and (14).

## Source correspondence

- Claridge and Chatzigeorgiou (`arXiv:1607.04725v1`, `nonIEEE_final_version.tex`):
  - Section 2: `rowSpace`, `unitVec`, `recoveredIndices`, `sysCodingMatrix`,
    `sysReceivedMatrix`.
  - Section 3, Eqs. (1), (6), (7), (11), and (14): `condExactFormula`, `condAtLeastFormula`,
    `nonSysFormula`, `sysFormula`, `sysInitFormula`.
  - Section 4, Eq. (15): `becFullSum`, `becProbAtLeast`.
-/

@[expose] public section

namespace Papers.arxiv_1607_04725

/-- Integer-lower-index Gaussian $q$-binomial coefficient $\binom{n}{m}_q$, equal to `qBinom q n m`
for $m \ge 0$ and $0$ for $m < 0$. -/
def qBinomZ {R : Type*} [Semiring R] (q : R) (n : ℕ) (m : ℤ) : R :=
  if 0 ≤ m then qBinom q n m.toNat else 0

theorem qBinomZ_def {R : Type*} [Semiring R] (q : R) (n : ℕ) (m : ℤ) :
    qBinomZ q n m = if 0 ≤ m then qBinom q n m.toNat else 0 := rfl

@[simp]
theorem qBinomZ_ofNat {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qBinomZ q n (k : ℤ) = qBinom q n k := by
  simp [qBinomZ]

@[simp]
theorem qBinomZ_of_lt_zero {R : Type*} [Semiring R] (q : R) (n : ℕ) {m : ℤ} (hm : m < 0) :
    qBinomZ q n m = 0 := by
  simp [qBinomZ, not_le.mpr hm]

@[simp]
theorem qBinomZ_sub_of_le {R : Type*} [Semiring R] (q : R) (n : ℕ) {a b : ℕ} (hab : b ≤ a) :
    qBinomZ q n ((a : ℤ) - (b : ℤ)) = qBinom q n (a - b) := by
  have h0 : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
  have hto : ((a : ℤ) - (b : ℤ)).toNat = a - b := by omega
  rw [qBinomZ_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), hto]

theorem qBinomZ_sub_of_gt {R : Type*} [Semiring R] (q : R) (n : ℕ) {a b : ℕ} (hab : a < b) :
    qBinomZ q n ((a : ℤ) - (b : ℤ)) = 0 := by
  have hm : (a : ℤ) - (b : ℤ) < 0 := by omega
  exact qBinomZ_of_lt_zero q n hm

/-- The rowspace $\mathrm{Row}(\mathbf{M}) \le F^k$ of an $n \times k$ matrix $\mathbf{M}$ over
$F$, defined as the $F$-span of its rows. -/
def rowSpace {F : Type*} [CommRing F] {n k : ℕ} (M : Matrix (Fin n) (Fin k) F) :
    Submodule F (Fin k → F) :=
  Submodule.span F (Set.range M)

theorem rowSpace_def {F : Type*} [CommRing F] {n k : ℕ} (M : Matrix (Fin n) (Fin k) F) :
    rowSpace M = Submodule.span F (Set.range M) := rfl

theorem row_mem_rowSpace {F : Type*} [CommRing F] {n k : ℕ} (M : Matrix (Fin n) (Fin k) F)
    (i : Fin n) :
    M i ∈ rowSpace M :=
  Submodule.subset_span ⟨i, rfl⟩

@[simp]
theorem mem_rowSpace_iff {F : Type*} [CommRing F] {n k : ℕ} (M : Matrix (Fin n) (Fin k) F)
    (v : Fin k → F) :
    v ∈ rowSpace M ↔ ∃ c : Fin n → F, Matrix.vecMul c M = v := by
  constructor
  · intro hv
    rw [rowSpace_def] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    | zero =>
      refine ⟨0, ?_⟩
      ext j
      simp [Matrix.vecMul]
    | add x y _ _ hx hy =>
      obtain ⟨c₁, rfl⟩ := hx
      obtain ⟨c₂, rfl⟩ := hy
      refine ⟨c₁ + c₂, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
    | smul a x _ hx =>
      obtain ⟨c, rfl⟩ := hx
      refine ⟨a • c, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum]
  · rintro ⟨c, rfl⟩
    have hv : Matrix.vecMul c M = ∑ i : Fin n, c i • M i := by
      ext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (row_mem_rowSpace M i)

theorem finrank_rowSpace_eq_rank {F : Type*} [Field F] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) F) :
    Module.finrank F (rowSpace M) = M.rank := by
  rw [rowSpace_def, Matrix.rank_eq_finrank_span_row]
  rfl

/-- The $i$-th standard unit coding vector $\mathbf{e}_i \in F^k$ representing the $i$-th source
packet. -/
def unitVec (F : Type*) [Zero F] [One F] (k : ℕ) (i : Fin k) : Fin k → F :=
  Pi.single i 1

theorem unitVec_def (F : Type*) [Zero F] [One F] (k : ℕ) (i : Fin k) :
    unitVec F k i = Pi.single i 1 := rfl

@[simp]
theorem unitVec_apply (F : Type*) [Zero F] [One F] (k : ℕ) (i j : Fin k) :
    unitVec F k i j = if j = i then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

theorem linearIndependent_unitVec {F : Type*} [Ring F] (k : ℕ) :
    LinearIndependent F (unitVec F k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Finset.sum_apply, unitVec_apply] using h

/-- The set of source packet indices
$X(\mathbf{M}) = \{i : \mathbf{e}_i \in \mathrm{Row}(\mathbf{M})\}$ recoverable from the
rowspace of $\mathbf{M}$. -/
noncomputable def recoveredIndices {F : Type*} [CommRing F] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) F) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i : Fin k ↦ unitVec F k i ∈ rowSpace M)

theorem recoveredIndices_def {F : Type*} [CommRing F] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) F) :
    recoveredIndices M =
      @Finset.filter (Fin k) (fun i ↦ unitVec F k i ∈ rowSpace M) (Classical.decPred _)
        Finset.univ := rfl

theorem mem_recoveredIndices_iff {F : Type*} [CommRing F] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) F) (i : Fin k) :
    i ∈ recoveredIndices M ↔ unitVec F k i ∈ rowSpace M := by
  classical
  simp [recoveredIndices]

/-- The set of unit-vector indices contained in a subspace $W \le F^k$. -/
noncomputable def subspaceRecoveredIndices {F : Type*} [Semiring F] {k : ℕ}
    (W : Submodule F (Fin k → F)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i : Fin k ↦ unitVec F k i ∈ W)

theorem subspaceRecoveredIndices_def {F : Type*} [Semiring F] {k : ℕ}
    (W : Submodule F (Fin k → F)) :
    subspaceRecoveredIndices W =
      @Finset.filter (Fin k) (fun i ↦ unitVec F k i ∈ W) (Classical.decPred _)
        Finset.univ := rfl

@[simp]
theorem mem_subspaceRecoveredIndices_iff {F : Type*} [Semiring F] {k : ℕ}
    (W : Submodule F (Fin k → F)) (i : Fin k) :
    i ∈ subspaceRecoveredIndices W ↔ unitVec F k i ∈ W := by
  classical
  simp [subspaceRecoveredIndices]

@[simp]
theorem recoveredIndices_eq_subspaceRecoveredIndices {F : Type*} [CommRing F] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) F) :
    recoveredIndices M = subspaceRecoveredIndices (rowSpace M) := by
  ext i
  simp [mem_recoveredIndices_iff]

theorem card_subspaceRecoveredIndices_le_finrank {F : Type*} [DivisionRing F] {k : ℕ}
    (W : Submodule F (Fin k → F)) :
    (subspaceRecoveredIndices W).card ≤ Module.finrank F W := by
  have hli : LinearIndependent F (fun i : subspaceRecoveredIndices W ↦
      (⟨unitVec F k i.1, (mem_subspaceRecoveredIndices_iff W i.1).mp i.2⟩ : W)) := by
    have hcomp : LinearIndependent F (fun i : subspaceRecoveredIndices W ↦ unitVec F k i.1) :=
      (linearIndependent_unitVec k).comp Subtype.val Subtype.val_injective
    exact LinearIndependent.of_comp W.subtype hcomp
  simpa using hli.fintype_card_le_finrank

theorem card_recoveredIndices_le_rank {F : Type*} [Field F] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) F) :
    (recoveredIndices M).card ≤ M.rank := by
  rw [recoveredIndices_eq_subspaceRecoveredIndices, ← finrank_rowSpace_eq_rank]
  exact card_subspaceRecoveredIndices_le_finrank (rowSpace M)

/-- The $n_\mathrm{T} \times k$ systematic RLNC transmitted coding matrix whose first
$\min(n_\mathrm{T}, k)$ rows are the standard unit vectors $\mathbf{e}_0, \mathbf{e}_1, \dots$
and whose remaining $n_\mathrm{T} - k$ rows are the rows of $\mathbf{C}$. -/
def sysCodingMatrix {F : Type*} [Zero F] [One F] (k nT : ℕ)
    (C : Matrix (Fin (nT - k)) (Fin k) F) : Matrix (Fin nT) (Fin k) F :=
  fun i j ↦ if h : i.1 < k then unitVec F k ⟨i.1, h⟩ j else C ⟨i.1 - k, by omega⟩ j

theorem sysCodingMatrix_def {F : Type*} [Zero F] [One F] (k nT : ℕ)
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    sysCodingMatrix k nT C =
      fun i j ↦ if h : i.1 < k then unitVec F k ⟨i.1, h⟩ j else C ⟨i.1 - k, by omega⟩ j := rfl

@[simp]
theorem sysCodingMatrix_row_of_lt {F : Type*} [Zero F] [One F] {k nT : ℕ}
    (C : Matrix (Fin (nT - k)) (Fin k) F) (i : Fin nT) (h : i.1 < k) :
    sysCodingMatrix k nT C i = unitVec F k ⟨i.1, h⟩ := by
  ext j
  simp [sysCodingMatrix, h]

@[simp]
theorem sysCodingMatrix_row_of_ge {F : Type*} [Zero F] [One F] {k nT : ℕ}
    (C : Matrix (Fin (nT - k)) (Fin k) F) (i : Fin nT) (h : k ≤ i.1) :
    sysCodingMatrix k nT C i = C ⟨i.1 - k, by omega⟩ := by
  ext j
  simp [sysCodingMatrix, not_lt.mpr h]

/-- The $n \times k$ submatrix of coding vectors collected when an $n$-element subset $T$ of the
$n_\mathrm{T}$ transmitted packets is received in systematic RLNC. -/
def sysReceivedMatrix {F : Type*} [Zero F] [One F] {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) : Matrix (Fin n) (Fin k) F :=
  (sysCodingMatrix k nT C).submatrix (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2) id

theorem sysReceivedMatrix_def {F : Type*} [Zero F] [One F] {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    sysReceivedMatrix T C =
      (sysCodingMatrix k nT C).submatrix
        (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2) id := rfl

/-- Conditional probability $P(|X| = x \mid R = r, N = n)$ that a uniformly random $n \times k$
matrix $\mathbf{M}$ over $F$ of rank $r$ recovers exactly $x$ source packets. -/
noncomputable def condProbExactRank (F : Type*) [Field F] (n k r x : ℕ) : ℝ :=
  ((Nat.card { M : Matrix (Fin n) (Fin k) F //
      M.rank = r ∧ (recoveredIndices M).card = x } : ℕ) : ℝ) /
    ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ)

theorem condProbExactRank_def (F : Type*) [Field F] (n k r x : ℕ) :
    condProbExactRank F n k r x =
      ((Nat.card { M : Matrix (Fin n) (Fin k) F //
          M.rank = r ∧ (recoveredIndices M).card = x } : ℕ) : ℝ) /
        ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ) := rfl

/-- Conditional probability $P(|X| \ge x \mid R = r, N = n)$ that a uniformly random $n \times k$
matrix $\mathbf{M}$ over $F$ of rank $r$ recovers at least $x$ source packets. -/
noncomputable def condProbAtLeastRank (F : Type*) [Field F] (n k r x : ℕ) : ℝ :=
  ((Nat.card { M : Matrix (Fin n) (Fin k) F //
      M.rank = r ∧ x ≤ (recoveredIndices M).card } : ℕ) : ℝ) /
    ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ)

theorem condProbAtLeastRank_def (F : Type*) [Field F] (n k r x : ℕ) :
    condProbAtLeastRank F n k r x =
      ((Nat.card { M : Matrix (Fin n) (Fin k) F //
          M.rank = r ∧ x ≤ (recoveredIndices M).card } : ℕ) : ℝ) /
        ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ) := rfl

/-- Probability $P_{\mathrm{ns}}(|X| \ge x \mid N = n)$ that a receiving node collecting $n$
uniformly random linear combinations of $k$ source packets over $F$ recovers at least $x$ source
packets. -/
noncomputable def nonSysProbAtLeast (F : Type*) [Field F] [Fintype F] (n k x : ℕ) : ℝ :=
  ((Nat.card { M : Matrix (Fin n) (Fin k) F // x ≤ (recoveredIndices M).card } : ℕ) : ℝ) /
    ((Fintype.card F : ℝ) ^ (n * k))

theorem nonSysProbAtLeast_def (F : Type*) [Field F] [Fintype F] (n k x : ℕ) :
    nonSysProbAtLeast F n k x =
      ((Nat.card { M : Matrix (Fin n) (Fin k) F // x ≤ (recoveredIndices M).card } : ℕ) : ℝ) /
        ((Fintype.card F : ℝ) ^ (n * k)) := rfl

/-- Probability $P_{\mathrm{s}}(|X| \ge x \mid N = n)$ that a receiving node collecting $n$ of
$n_\mathrm{T}$ transmitted packets under systematic RLNC over $F$ recovers at least $x$ source
packets. -/
noncomputable def sysProbAtLeast (F : Type*) [Field F] [Fintype F] (nT n k x : ℕ) : ℝ :=
  ((Nat.card { p : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
        Matrix (Fin (nT - k)) (Fin k) F //
      x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } : ℕ) : ℝ) /
    ((nT.choose n : ℝ) * (Fintype.card F : ℝ) ^ ((nT - k) * k))

theorem sysProbAtLeast_def (F : Type*) [Field F] [Fintype F] (nT n k x : ℕ) :
    sysProbAtLeast F nT n k x =
      ((Nat.card { p : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
            Matrix (Fin (nT - k)) (Fin k) F //
          x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } : ℕ) : ℝ) /
        ((nT.choose n : ℝ) * (Fintype.card F : ℝ) ^ ((nT - k) * k)) := rfl

/-- Full binomial expectation $\sum_{n=0}^{n_\mathrm{T}} \binom{n_\mathrm{T}}{n} (1 - \varepsilon)^n
\varepsilon^{n_\mathrm{T} - n} P(|X| \ge x \mid N = n)$ over a broadcast erasure channel with
packet erasure probability $\varepsilon$. -/
def becFullSum (nT : ℕ) (ε : ℝ) (condProb : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (nT + 1),
    (nT.choose n : ℝ) * (1 - ε) ^ n * ε ^ (nT - n) * condProb n

theorem becFullSum_def (nT : ℕ) (ε : ℝ) (condProb : ℕ → ℝ) :
    becFullSum nT ε condProb =
      ∑ n ∈ Finset.range (nT + 1),
        (nT.choose n : ℝ) * (1 - ε) ^ n * ε ^ (nT - n) * condProb n := rfl

/-- Closed-form broadcast erasure channel recovery probability
$\sum_{n=x}^{n_\mathrm{T}} \binom{n_\mathrm{T}}{n} (1 - \varepsilon)^n
\varepsilon^{n_\mathrm{T} - n} P(|X| \ge x \mid N = n)$ from Eq. (15). -/
def becProbAtLeast (nT x : ℕ) (ε : ℝ) (condProb : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc x nT,
    (nT.choose n : ℝ) * (1 - ε) ^ n * ε ^ (nT - n) * condProb n

theorem becProbAtLeast_def (nT x : ℕ) (ε : ℝ) (condProb : ℕ → ℝ) :
    becProbAtLeast nT x ε condProb =
      ∑ n ∈ Finset.Icc x nT,
        (nT.choose n : ℝ) * (1 - ε) ^ n * ε ^ (nT - n) * condProb n := rfl

/-- Analytical expression for $P(|X| = x \mid R = r, N = n)$ from Eq. (1). -/
noncomputable def condExactFormula (q k r x : ℕ) : ℝ :=
  ((k.choose x : ℝ) / (qBinom q k r : ℝ)) *
    ∑ j ∈ Finset.range (k - x + 1),
      (-1 : ℝ) ^ j * ((k - x).choose j : ℝ) *
        (qBinomZ q (k - x - j) ((r : ℤ) - x - j) : ℝ)

theorem condExactFormula_def (q k r x : ℕ) :
    condExactFormula q k r x =
      ((k.choose x : ℝ) / (qBinom q k r : ℝ)) *
        ∑ j ∈ Finset.range (k - x + 1),
          (-1 : ℝ) ^ j * ((k - x).choose j : ℝ) *
            (qBinomZ q (k - x - j) ((r : ℤ) - x - j) : ℝ) := rfl

/-- Analytical expression for $P(|X| \ge x \mid R = r, N = n)$ from Eq. (6). -/
noncomputable def condAtLeastFormula (q k r x : ℕ) : ℝ :=
  (1 / (qBinom q k r : ℝ)) *
    ∑ i ∈ Finset.Icc x r, (k.choose i : ℝ) *
      ∑ j ∈ Finset.range (k - i + 1),
        (-1 : ℝ) ^ j * ((k - i).choose j : ℝ) *
          (qBinomZ q (k - i - j) ((r : ℤ) - i - j) : ℝ)

theorem condAtLeastFormula_def (q k r x : ℕ) :
    condAtLeastFormula q k r x =
      (1 / (qBinom q k r : ℝ)) *
        ∑ i ∈ Finset.Icc x r, (k.choose i : ℝ) *
          ∑ j ∈ Finset.range (k - i + 1),
            (-1 : ℝ) ^ j * ((k - i).choose j : ℝ) *
              (qBinomZ q (k - i - j) ((r : ℤ) - i - j) : ℝ) := rfl

/-- Analytical expression for $P_{\mathrm{ns}}(|X| \ge x \mid N = n)$ from Eq. (7). -/
noncomputable def nonSysFormula (q n k x : ℕ) : ℝ :=
  (1 / (q : ℝ) ^ (n * k)) *
    ∑ r ∈ Finset.Icc x (min n k),
      (∑ i ∈ Finset.Icc x r, (k.choose i : ℝ) *
        ∑ j ∈ Finset.range (k - i + 1),
          (-1 : ℝ) ^ j * ((k - i).choose j : ℝ) *
            (qBinomZ q (k - i - j) ((r : ℤ) - i - j) : ℝ)) *
      (∏ l ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ l))

theorem nonSysFormula_def (q n k x : ℕ) :
    nonSysFormula q n k x =
      (1 / (q : ℝ) ^ (n * k)) *
        ∑ r ∈ Finset.Icc x (min n k),
          (∑ i ∈ Finset.Icc x r, (k.choose i : ℝ) *
            ∑ j ∈ Finset.range (k - i + 1),
              (-1 : ℝ) ^ j * ((k - i).choose j : ℝ) *
                (qBinomZ q (k - i - j) ((r : ℤ) - i - j) : ℝ)) *
          (∏ l ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ l)) := rfl

/-- Analytical expression for $P_{\mathrm{s}}(|X| \ge x \mid N = n)$ when $n_\mathrm{T} \ge k$
from Eq. (11). -/
noncomputable def sysFormula (q nT n k x : ℕ) : ℝ :=
  (1 / (nT.choose n : ℝ)) *
    ∑ r ∈ Finset.Icc x (min n k),
      ∑ h ∈ Finset.Icc (max 0 (n + k - nT)) r,
        (k.choose h : ℝ) * ((nT - k).choose (n - h) : ℝ) *
          (q : ℝ) ^ (-(((n - h) * (k - h) : ℕ) : ℤ)) *
          (∏ l ∈ Finset.range (r - h), ((q : ℝ) ^ (n - h) - (q : ℝ) ^ l)) *
          (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
            ((k - h).choose i : ℝ) *
              ∑ j ∈ Finset.range (k - h - i + 1),
                (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                  (qBinomZ q (k - h - i - j) (((r - h : ℕ) : ℤ) - i - j) : ℝ))

theorem sysFormula_def (q nT n k x : ℕ) :
    sysFormula q nT n k x =
      (1 / (nT.choose n : ℝ)) *
        ∑ r ∈ Finset.Icc x (min n k),
          ∑ h ∈ Finset.Icc (max 0 (n + k - nT)) r,
            (k.choose h : ℝ) * ((nT - k).choose (n - h) : ℝ) *
              (q : ℝ) ^ (-(((n - h) * (k - h) : ℕ) : ℤ)) *
              (∏ l ∈ Finset.range (r - h), ((q : ℝ) ^ (n - h) - (q : ℝ) ^ l)) *
              (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
                ((k - h).choose i : ℝ) *
                  ∑ j ∈ Finset.range (k - h - i + 1),
                    (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                      (qBinomZ q (k - h - i - j) (((r - h : ℕ) : ℤ) - i - j) : ℝ)) := rfl

/-- Analytical expression for $P_{\mathrm{s}}(|X| \ge x \mid N = n)$ during the systematic
initialization phase $n_\mathrm{T} \le k$ from Eq. (14). -/
def sysInitFormula (n x : ℕ) : ℝ :=
  if x ≤ n then 1 else 0

theorem sysInitFormula_def (n x : ℕ) :
    sysInitFormula n x = if x ≤ n then 1 else 0 := rfl

@[simp]
theorem sysInitFormula_of_le {n x : ℕ} (hx : x ≤ n) : sysInitFormula n x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem sysInitFormula_of_gt {n x : ℕ} (hx : n < x) : sysInitFormula n x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

end Papers.arxiv_1607_04725
