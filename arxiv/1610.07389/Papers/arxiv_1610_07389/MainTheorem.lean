module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akihiro Munemasa and Pritta Etriana Putri, "Transforming a matrix into a standard form",
arXiv:1610.07389 (v1), https://arxiv.org/abs/1610.07389. Original paper copyright (c) 2016
Akihiro Munemasa and Pritta Etriana Putri, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1610_07389.Counterexample
public import Papers.arxiv_1610_07389.Defs
public import Papers.arxiv_1610_07389.LemmaP2
public import Papers.arxiv_1610_07389.WeighingMatrix

/-!
# Main Theorem, Unit Weighing Matrix Corollary, and Boundary Counterexamples

This module formalizes Theorem 2.3 and Corollary 2.4 of Akihiro Munemasa and
Pritta Etriana Putri, *"Transforming a matrix into a standard form"* (`arXiv:1610.07389v1`,
Section 2, lines 331–343), together with sharp boundary counterexamples documenting two minor
edge-case discrepancies in the source text and a joint non-vacuity witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_1610_07389`:

- **Theorem 2.3**:
  - `exists_isMonomialEquiv_isWeakStandardForm`: every $W \in T_0^{m \times n}$ is monomially
    equivalent to a matrix in weak standard form `(S1), (S2), (S3)', (S4)` (including $W = 0$).
  - `exists_isMonomialEquiv_isStandardForm`: every nonzero $W \in T_0^{m \times n}$ is monomially
    equivalent to a matrix in standard form `(S1)–(S4)`.
  - `exists_isMonomialEquiv_isStandardForm_of_defaultOrder`: same without an externally supplied
    order on $T_0$, using `defaultTZeroLinearOrder T`.
- **Corollary 2.4**:
  - `exists_isMonomialEquiv_unitWeighingMatrix_isWeakStandardForm`: every unit weighing matrix is
    monomially equivalent to a unit weighing matrix in weak standard form.
  - `exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm`: every unit weighing matrix of
    positive weight $w > 0$ is monomially equivalent to a unit weighing matrix in standard form
    whose rows are in *strict* lexicographical order.
  - `exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm_canonical`: Corollary 2.4 with the
    canonical order `unitCircleLinearOrder` on $S^1 \cup \{0\}$.
- **Boundary counterexamples (documented in `README.md`)**:
  - `not_exists_isMonomialEquiv_isStandardForm_zero`: for nontrivial $R$ and $m > 0$, the zero
    matrix $0 \in T_0^{m \times n}$ is not monomially equivalent to any matrix satisfying `(S3)`
    with at least one leading $1$.
  - `not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_zero`: for $m \ge 2$, the zero matrix
    $0 \in T_0^{m \times n}$ is not monomially equivalent to any matrix with strictly increasing
    rows (`main.tex`, line 102).
  - `not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_ones_bot`: for nontrivial $R$ and
    $T = \{1\} \le R^\times$, the nonzero $2 \times 1$ all-ones matrix is not monomially
    equivalent to any matrix with strictly increasing rows.
- **Joint non-vacuity**:
  - `standing_hypotheses_nonvacuous`: witnesses that all standing hypotheses hold jointly on
    $\mathbb{C}$, `unitCircleSubgroup`, `unitCircleLinearOrder`, and the $6 \times 6$ weight-$4$
    unit weighing matrix `counterexampleW`.

## Source correspondence

- `main.tex` (`arXiv:1610.07389v1`):
  - Section 1, line 102 (strict `<` typo in row lexicographical order): refuted by
    `not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_zero` and
    `not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_ones_bot`.
  - Section 2, Theorem 2.3 (lines 331–336):
    `exists_isMonomialEquiv_isWeakStandardForm`, `exists_isMonomialEquiv_isStandardForm`,
    `exists_isMonomialEquiv_isStandardForm_of_defaultOrder`, and boundary counterexample
    `not_exists_isMonomialEquiv_isStandardForm_zero`.
  - Section 2, Corollary 2.4 (lines 338–343):
    `exists_isMonomialEquiv_unitWeighingMatrix_isWeakStandardForm`,
    `exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm`,
    `exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm_canonical`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the two boundary discrepancies (`main.tex` line 102
strict `<` vs. weak `≤` in `(S4)`, and `W = 0` in Theorem 2.3 / Corollary 2.4 under `(S3)` vs.
`(S3)'`).
-/

public section

namespace Papers.arxiv_1610_07389

section MainTheorem

variable {R : Type*} [CommRing R]

private lemma hcat_zero_left_hasRowFirstNonzeroOne {m n : ℕ}
    {A₀ : Matrix (Fin m) (Fin 0) R} {B : Matrix (Fin m) (Fin n) R}
    (hS1 : HasRowFirstNonzeroOne (hcat A₀ B)) :
    HasRowFirstNonzeroOne B := by
  intro i j hne hprev
  have hne' : hcat A₀ B i (Fin.natAdd 0 j) ≠ 0 := by
    rwa [hcat_apply_natAdd]
  have hprev' : ∀ j' : Fin (0 + n), j' < Fin.natAdd 0 j → hcat A₀ B i j' = 0 := by
    intro j' hj'
    let k : Fin n := ⟨j'.val, by simpa using j'.isLt⟩
    have hj'_eq : j' = Fin.natAdd 0 k := Fin.ext (by simp [k])
    rw [hj'_eq, hcat_apply_natAdd]
    exact hprev k (Fin.lt_def.mpr (by simpa [k] using Fin.lt_def.mp hj'))
  have h1 := hS1 i (Fin.natAdd 0 j) hne' hprev'
  rwa [hcat_apply_natAdd] at h1

private lemma hcat_zero_left_hasRowsLexOrdered {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    {m n : ℕ} {A₀ : Matrix (Fin m) (Fin 0) R} {B : Matrix (Fin m) (Fin n) R}
    (hS4 : HasRowsLexOrdered T (hcat A₀ B)) :
    HasRowsLexOrdered T B := by
  intro i₁ i₂ hi
  rcases hS4 i₁ i₂ hi with ⟨j, hprev, h1, h2, hlt⟩ | heq
  · left
    let k : Fin n := ⟨j.val, by simpa using j.isLt⟩
    have hj_eq : j = Fin.natAdd 0 k := Fin.ext (by simp [k])
    have h1' : B i₁ k ∈ unitSubgroupWithZero T := by
      have h := h1; rwa [hj_eq, hcat_apply_natAdd] at h
    have h2' : B i₂ k ∈ unitSubgroupWithZero T := by
      have h := h2; rwa [hj_eq, hcat_apply_natAdd] at h
    have hlt' : TZero.mk (B i₁ k) h1' < TZero.mk (B i₂ k) h2' := by
      have heq1 : TZero.mk (hcat A₀ B i₁ j) h1 = TZero.mk (B i₁ k) h1' :=
        TZero.ext (by change hcat A₀ B i₁ j = B i₁ k; rw [hj_eq, hcat_apply_natAdd])
      have heq2 : TZero.mk (hcat A₀ B i₂ j) h2 = TZero.mk (B i₂ k) h2' :=
        TZero.ext (by change hcat A₀ B i₂ j = B i₂ k; rw [hj_eq, hcat_apply_natAdd])
      rwa [heq1, heq2] at hlt
    refine ⟨k, fun k' hk' ↦ ?_, h1', h2', hlt'⟩
    have hlt_j : Fin.natAdd 0 k' < j := by
      rw [hj_eq]
      exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hk')
    have h := hprev (Fin.natAdd 0 k') hlt_j
    rwa [hcat_apply_natAdd, hcat_apply_natAdd] at h
  · right
    funext k
    have h := congrFun heq (Fin.natAdd 0 k)
    rwa [hcat_apply_natAdd, hcat_apply_natAdd] at h

/-- **Theorem 2.3, weak standard form (all matrices including `W = 0`)**:
Every matrix $W \in T_0^{m \times n}$ is monomially equivalent to a matrix $W' \in T_0^{m \times n}$
satisfying `(S1)`, `(S2)`, `(S3)'`, and `(S4)`.

Proved by applying Lemma 2.2 (`lemma_P2`) with $A_1 = \varnothing$ ($n_1 = 0$) and $A_2 = W$,
matching `main.tex`, lines 331–336. -/
theorem exists_isMonomialEquiv_isWeakStandardForm {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {m n : ℕ} {W : Matrix (Fin m) (Fin n) R}
    (hW : W ∈ tZeroMatrices T m n) :
    ∃ W' ∈ tZeroMatrices T m n, IsMonomialEquiv T W W' ∧ IsWeakStandardForm T W' := by
  have hA₁ : (0 : Matrix (Fin m) (Fin 0) R) ∈ tZeroMatrices T m 0 := zero_mem_tZeroMatrices T m 0
  rcases lemma_P2 hord hA₁ hW with ⟨M₁, hM₁, M₂, hM₂, hS1, hS4, hS2, hS3'⟩
  refine ⟨M₁ * W * M₂,
    mul_mem_tZeroMatrices_right (mul_mem_tZeroMatrices_left hM₁ hW) hM₂,
    ⟨M₁, hM₁, M₂, hM₂, rfl⟩,
    ⟨hcat_zero_left_hasRowFirstNonzeroOne hS1, hS2, hS3',
      hcat_zero_left_hasRowsLexOrdered hS4⟩⟩

/-- **Theorem 2.3, full standard form**:
Every nonzero matrix $W \in T_0^{m \times n}$ is monomially equivalent to a matrix
$W' \in T_0^{m \times n}$ in standard form `(S1)–(S4)` (`main.tex`, lines 331–336). -/
theorem exists_isMonomialEquiv_isStandardForm {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {m n : ℕ} {W : Matrix (Fin m) (Fin n) R}
    (hW : W ∈ tZeroMatrices T m n) (hW_ne : W ≠ 0) :
    ∃ W' ∈ tZeroMatrices T m n, IsMonomialEquiv T W W' ∧ IsStandardForm T W' := by
  rcases exists_isMonomialEquiv_isWeakStandardForm hord hW with ⟨W', hW'_mem, heq, hweak⟩
  have hW'_ne : W' ≠ 0 := (heq.ne_zero_iff).mp hW_ne
  exact ⟨W', hW'_mem, heq, hweak.isStandardForm_of_ne_zero hord hW'_ne⟩

/-- **Theorem 2.3** without an externally supplied linear order on $T_0$: for any
commutative ring $R$ and subgroup $T \le R^\times$, equipping $T_0$ with `defaultTZeroLinearOrder T`
puts every nonzero $W \in T_0^{m \times n}$ into standard form. -/
theorem exists_isMonomialEquiv_isStandardForm_of_defaultOrder {T : Subgroup Rˣ} {m n : ℕ}
    {W : Matrix (Fin m) (Fin n) R} (hW : W ∈ tZeroMatrices T m n) (hW_ne : W ≠ 0) :
    ∃ W' ∈ tZeroMatrices T m n, IsMonomialEquiv T W W' ∧
      @IsStandardForm R _ T (defaultTZeroLinearOrder T) m n W' := by
  let _ : LinearOrder (TZero T) := defaultTZeroLinearOrder T
  exact exists_isMonomialEquiv_isStandardForm (isTZeroLinearOrder_default T) hW hW_ne

/-- **Corollary 2.4 (all weights, including $w = 0$)**: Every unit weighing matrix $W$ of order $n$
and weight $w$ is monomially equivalent to a unit weighing matrix $W'$ of order $n$ and weight $w$
in weak standard form for any linear order on $S^1 \cup \{0\}$ with $\min = 1$ and $\max = 0$
(`main.tex`, lines 338–343). -/
theorem exists_isMonomialEquiv_unitWeighingMatrix_isWeakStandardForm
    (ord : LinearOrder (TZero unitCircleSubgroup))
    (hord : @IsTZeroLinearOrder ℂ _ unitCircleSubgroup ord) {n w : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsUnitWeighingMatrix w W) :
    ∃ W' : Matrix (Fin n) (Fin n) ℂ,
      IsUnitWeighingMatrix w W' ∧
      IsMonomialEquiv unitCircleSubgroup W W' ∧
      @IsWeakStandardForm ℂ _ unitCircleSubgroup ord n n W' := by
  let _ : LinearOrder (TZero unitCircleSubgroup) := ord
  rcases exists_isMonomialEquiv_isWeakStandardForm hord hW.1 with ⟨W', _, heq, hweak⟩
  exact ⟨W', hW.of_isMonomialEquiv heq, heq, hweak⟩

/-- **Corollary 2.4 (positive weight $w > 0$)**: Every unit weighing matrix $W$ of order $n$ and
weight $w > 0$ is monomially equivalent to a unit weighing matrix $W'$ of order $n$ and weight $w$
in standard form `(S1)–(S4)`, whose rows are moreover in *strict* lexicographical order, for any
linear order on $S^1 \cup \{0\}$ with $\min = 1$ and $\max = 0$ (`main.tex`, lines 338–343). -/
theorem exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm
    (ord : LinearOrder (TZero unitCircleSubgroup))
    (hord : @IsTZeroLinearOrder ℂ _ unitCircleSubgroup ord) {n w : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsUnitWeighingMatrix w W) (hw : 0 < w) :
    ∃ W' : Matrix (Fin n) (Fin n) ℂ,
      IsUnitWeighingMatrix w W' ∧
      IsMonomialEquiv unitCircleSubgroup W W' ∧
      @IsStandardForm ℂ _ unitCircleSubgroup ord n n W' ∧
      @HasRowsStrictLexOrdered ℂ _ unitCircleSubgroup ord n n W' := by
  let _ : LinearOrder (TZero unitCircleSubgroup) := ord
  rcases exists_isMonomialEquiv_unitWeighingMatrix_isWeakStandardForm ord hord hW with
    ⟨W', hW', heq, hweak⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨W', hW', heq, ⟨hweak.1, hweak.2.1, fun h0 ↦ (Nat.lt_irrefl 0 h0).elim, hweak.2.2.2⟩,
      fun i₁ _ _ ↦ i₁.elim0⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hW'_ne : W' ≠ 0 := (hW'.ne_zero_iff_pos_weight hn_pos).mpr hw
    have hstd : IsStandardForm unitCircleSubgroup W' :=
      hweak.isStandardForm_of_ne_zero hord hW'_ne
    have hstrict : HasRowsStrictLexOrdered unitCircleSubgroup W' :=
      hstd.2.2.2.hasRowsStrictLexOrdered_of_row_injective (hW'.row_injective_of_pos_weight hw)
    exact ⟨W', hW', heq, hstd, hstrict⟩

/-- **Corollary 2.4** instantiated with the explicit intended-domain linear order
`unitCircleLinearOrder` on $S^1 \cup \{0\}$. -/
theorem exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm_canonical {n w : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsUnitWeighingMatrix w W) (hw : 0 < w) :
    ∃ W' : Matrix (Fin n) (Fin n) ℂ,
      IsUnitWeighingMatrix w W' ∧
      IsMonomialEquiv unitCircleSubgroup W W' ∧
      @IsStandardForm ℂ _ unitCircleSubgroup unitCircleLinearOrder n n W' ∧
      @HasRowsStrictLexOrdered ℂ _ unitCircleSubgroup unitCircleLinearOrder n n W' :=
  exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm
    unitCircleLinearOrder isTZeroLinearOrder_unitCircle hW hw

end MainTheorem

section BoundaryCounterexamples

variable {R : Type*} [CommRing R]

/-- **Boundary counterexample for `(S3)` at `W = 0`** (documented in `README.md`):
In any nontrivial commutative ring `R`, for `0 < m` and any `n`, the zero matrix
$0 \in T_0^{m \times n}$ is not monomially equivalent to any matrix satisfying `IsStandardForm`
(since `(S3)` requires a nonempty leading block of ones in row $0$, matching `main.tex` line 193
that `(S3)'` is strictly weaker than `(S3)`). -/
theorem not_exists_isMonomialEquiv_isStandardForm_zero [Nontrivial R]
    {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ} (hm : 0 < m) :
    ¬ ∃ W' : Matrix (Fin m) (Fin n) R,
      IsMonomialEquiv T (0 : Matrix (Fin m) (Fin n) R) W' ∧ IsStandardForm T W' := by
  rintro ⟨W', heq, hstd⟩
  have hW'0 : W' = 0 := isMonomialEquiv_zero_left_iff.mp heq
  subst hW'0
  rcases hstd.2.2.1 hm with ⟨k, hk1, hkn, h1, _⟩
  have h0_lt : 0 < n := by omega
  have h01 : (0 : R) = 1 := h1 ⟨0, h0_lt⟩ (by change (0 : ℕ) < k; omega)
  exact zero_ne_one h01

/-- **Boundary counterexample for literal strict `<` in `(S4)` at `W = 0`**
(documented in `README.md`):
For `2 ≤ m` and any `n`, the zero matrix $0 \in T_0^{m \times n}$ is not monomially equivalent to
any matrix whose rows are in *strict* lexicographical order (`main.tex`, line 102). -/
theorem not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_zero
    {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ W' : Matrix (Fin m) (Fin n) R,
      IsMonomialEquiv T (0 : Matrix (Fin m) (Fin n) R) W' ∧ HasRowsStrictLexOrdered T W' := by
  rintro ⟨W', heq, hstrict⟩
  have hW'0 : W' = 0 := isMonomialEquiv_zero_left_iff.mp heq
  subst hW'0
  have hlt : RowLexLT T ((0 : Matrix (Fin m) (Fin n) R) ⟨0, by omega⟩)
      ((0 : Matrix (Fin m) (Fin n) R) ⟨1, by omega⟩) :=
    hstrict ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by change (0 : ℕ) < 1; omega))
  rcases hlt with ⟨k, _, hk1, hk2, hkl⟩
  exact (lt_irrefl (TZero.mk (0 : R) hk1)) hkl

/-- **Nonzero counterexample for literal strict `<` in `(S4)`** (documented in `README.md`):
In any nontrivial commutative ring `R` with `T = ⊥ = {1} ≤ Rˣ`, the nonzero $2 \times 1$ all-ones
matrix $J = \begin{bmatrix} 1 \\ 1 \end{bmatrix} \in T_0^{2 \times 1}$ is not monomially equivalent
to any matrix with strictly increasing rows (`main.tex`, line 102), because every monomial
$T_0$-matrix over $T = \{1\}$ is a permutation matrix and fixes $J$. -/
theorem not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_ones_bot [Nontrivial R]
    [LinearOrder (TZero (⊥ : Subgroup Rˣ))] :
    let J : Matrix (Fin 2) (Fin 1) R := Matrix.of fun _ _ ↦ 1
    J ∈ tZeroMatrices (⊥ : Subgroup Rˣ) 2 1 ∧ J ≠ 0 ∧
      ¬ ∃ W' : Matrix (Fin 2) (Fin 1) R,
        IsMonomialEquiv (⊥ : Subgroup Rˣ) J W' ∧
        HasRowsStrictLexOrdered (⊥ : Subgroup Rˣ) W' := by
  intro J
  refine ⟨fun _ _ ↦ Or.inl ⟨1, Subgroup.one_mem _, rfl⟩, ?_, ?_⟩
  · intro h0
    have h10 : (1 : R) = 0 := congrFun (congrFun h0 0) 0
    exact one_ne_zero h10
  · rintro ⟨W', ⟨M₁, hM₁, M₂, hM₂, hW'⟩, hstrict⟩
    have hdiag_one : ∀ {k : ℕ} {D : Matrix (Fin k) (Fin k) R},
        D ∈ diagTMatrices (⊥ : Subgroup Rˣ) k → D = 1 := by
      intro k D hD
      rcases hD with ⟨d, hd, rfl⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        have hd1 : d i = 1 := Subgroup.mem_bot.mp (hd i)
        simp [hd1]
      · simp [hij]
    have hM₁_perm : ∃ σ : Equiv.Perm (Fin 2), M₁ = σ.permMatrix R := by
      rw [monomialTMatrices_eq_perm_mul_diag] at hM₁
      rcases hM₁ with ⟨P, ⟨σ, rfl⟩, D, hD, rfl⟩
      exact ⟨σ, by dsimp only; rw [hdiag_one hD, Matrix.mul_one]⟩
    have hM₂_perm : ∃ τ : Equiv.Perm (Fin 1), M₂ = τ.permMatrix R := by
      rw [monomialTMatrices_eq_perm_mul_diag] at hM₂
      rcases hM₂ with ⟨P, ⟨τ, rfl⟩, D, hD, rfl⟩
      exact ⟨τ, by dsimp only; rw [hdiag_one hD, Matrix.mul_one]⟩
    rcases hM₁_perm with ⟨σ, rfl⟩
    rcases hM₂_perm with ⟨τ, rfl⟩
    have hW'_eq : ∀ i j, W' i j = 1 := by
      intro i j
      rw [← hW']
      have hτ : τ = 1 := Subsingleton.elim τ 1
      have hj : j = 0 := Subsingleton.elim j 0
      subst hτ hj
      simp [J, Matrix.mul_apply]
    have hlt : RowLexLT (⊥ : Subgroup Rˣ) (W' 0) (W' 1) :=
      hstrict 0 1 (Fin.lt_def.mpr (by omega))
    rcases hlt with ⟨k, _, hk1, hk2, hkl⟩
    have heq : TZero.mk (W' 0 k) hk1 = TZero.mk (W' 1 k) hk2 :=
      TZero.ext (by change W' 0 k = W' 1 k; rw [hW'_eq 0 k, hW'_eq 1 k])
    rw [heq] at hkl
    exact lt_irrefl _ hkl

end BoundaryCounterexamples

section NonVacuity

/-- **Joint non-vacuity witness**: All standing hypotheses of Theorem 2.3 and Corollary 2.4 hold
simultaneously on the genuine complex unit-circle setting (`ℂ`, `unitCircleSubgroup`,
`unitCircleLinearOrder`, and the $6 \times 6$ weight-$4$ unit weighing matrix `counterexampleW`),
yielding a monomially equivalent unit weighing matrix in standard form with strictly lex-ordered
rows. -/
theorem standing_hypotheses_nonvacuous :
    @IsTZeroLinearOrder ℂ _ unitCircleSubgroup unitCircleLinearOrder ∧
    IsUnitWeighingMatrix 4 counterexampleW ∧
    counterexampleW ∈ tZeroMatrices unitCircleSubgroup 6 6 ∧
    counterexampleW ≠ 0 ∧
    (∃ W' : Matrix (Fin 6) (Fin 6) ℂ,
      IsUnitWeighingMatrix 4 W' ∧
      IsMonomialEquiv unitCircleSubgroup counterexampleW W' ∧
      @IsStandardForm ℂ _ unitCircleSubgroup unitCircleLinearOrder 6 6 W' ∧
      @HasRowsStrictLexOrdered ℂ _ unitCircleSubgroup unitCircleLinearOrder 6 6 W') := by
  have hW : IsUnitWeighingMatrix 4 counterexampleW := isUnitWeighingMatrix_counterexampleW
  have hne : counterexampleW ≠ 0 :=
    (hW.ne_zero_iff_pos_weight (by omega)).mpr (by omega)
  exact ⟨isTZeroLinearOrder_unitCircle, hW, hW.1, hne,
    exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm_canonical hW (by omega)⟩

end NonVacuity

end Papers.arxiv_1610_07389

end
