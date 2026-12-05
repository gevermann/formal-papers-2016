module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akihiro Munemasa and Pritta Etriana Putri, "Transforming a matrix into a standard form",
arXiv:1610.07389 (v1), https://arxiv.org/abs/1610.07389. Original paper copyright (c) 2016
Akihiro Munemasa and Pritta Etriana Putri, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1610_07389.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Block Matrix, Sorting, and Partition Infrastructure

Reusable block-matrix operations (`vcat`, `blockDiag`, `blockPerm`), index-set partitioning,
lexicographical row sorting, support-size invariance under monomial actions, and preservation of
standard-form conditions `(S1)`–`(S4)` and `(S3)'` under block concatenation, supporting Lemmas
2.1 and 2.2 of `arXiv:1610.07389v1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1610_07389`:

- **Vertical concatenation and block-diagonal matrices**: `vcat`, `blockDiag`, `blockPerm`,
  `hcat_vcat`, `blockDiag_mul_vcat`, `hcat_mul_blockDiag`, `blockDiag_mem_permMatrices`,
  `blockDiag_mem_monomialTMatrices`, `permMatrices_cast`, `monomialTMatrices_cast`.
- **Sorting, partitioning, and row normalization**: `exists_perm_hasRowsLexOrdered`,
  `exists_perm_partition`, `exists_monomial_row_onesZeros`, `card_row_support_mul_monomial`,
  `rowLexLE_of_onesZeros_le_support`.
- **Block preservation of `(S1)`, `(S2)`, `(S3)'`, `(S4)`**: `hasRowsLexOrdered_hcat_zero_right`,
  `hasRowsLexOrdered_hcat_zero_left`, `hasRowFirstNonzeroOne_hcat_zero_left`,
  `rowLexLT_hcat_of_left`, `rowLexLE_hcat_right`, `hasRowsLexOrdered_vcat`,
  `hasColFirstNonzeroOne_vcat_zero`, `hasFirstNonzeroRowOnesZeros_vcat_zero`,
  `hasFirstNonzeroRowOnesZeros_hcat_zero_right`.

## Source correspondence

Supporting block-matrix and order algebra for Section 2 (`main.tex`, lines 186–343).
-/

public section

open scoped Matrix

namespace Papers.arxiv_1610_07389

section BlockOps

variable {α : Type*}

/-- Vertical concatenation $\begin{bmatrix} A \\ B \end{bmatrix}$ in
$\alpha^{(m_1 + m_2) \times n}$ placing the $m_1$ rows of $A$ above the $m_2$ rows of $B$. -/
def vcat {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) α) (B : Matrix (Fin m₂) (Fin n) α) :
    Matrix (Fin (m₁ + m₂)) (Fin n) α :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i

@[simp]
theorem vcat_apply_castAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) α)
    (B : Matrix (Fin m₂) (Fin n) α) (i : Fin m₁) (j : Fin n) :
    vcat A B (Fin.castAdd m₂ i) j = A i j := by
  simp [vcat]

@[simp]
theorem vcat_apply_natAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) α)
    (B : Matrix (Fin m₂) (Fin n) α) (i : Fin m₂) (j : Fin n) :
    vcat A B (Fin.natAdd m₁ i) j = B i j := by
  simp [vcat]

@[simp]
theorem vcat_row_castAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) α)
    (B : Matrix (Fin m₂) (Fin n) α) (i : Fin m₁) :
    vcat A B (Fin.castAdd m₂ i) = A i :=
  funext fun j ↦ vcat_apply_castAdd A B i j

@[simp]
theorem vcat_row_natAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) α)
    (B : Matrix (Fin m₂) (Fin n) α) (i : Fin m₂) :
    vcat A B (Fin.natAdd m₁ i) = B i :=
  funext fun j ↦ vcat_apply_natAdd A B i j

theorem hcat_row {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) α) (A₂ : Matrix (Fin m) (Fin n₂) α)
    (i : Fin m) :
    hcat A₁ A₂ i = Fin.addCases (A₁ i) (A₂ i) := by
  funext j
  cases j using Fin.addCases <;> simp

theorem hcat_vcat {m₁ m₂ n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) α) (B₁ : Matrix (Fin m₂) (Fin n₁) α)
    (A₂ : Matrix (Fin m₁) (Fin n₂) α) (B₂ : Matrix (Fin m₂) (Fin n₂) α) :
    hcat (vcat A₁ B₁) (vcat A₂ B₂) = vcat (hcat A₁ A₂) (hcat B₁ B₂) := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp

/-- Block-diagonal matrix $\mathrm{diag}(X, Y) \in R^{(a + b) \times (a + b)}$. -/
def blockDiag {R : Type*} [Zero R] {a b : ℕ}
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ X i₁ j₁) (fun _ ↦ 0) j)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ Y i₂ j₂) j)
      i

@[simp]
theorem blockDiag_apply_castAdd_castAdd {R : Type*} [Zero R] {a b : ℕ}
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i j : Fin a) :
    blockDiag X Y (Fin.castAdd b i) (Fin.castAdd b j) = X i j := by
  simp [blockDiag]

@[simp]
theorem blockDiag_apply_castAdd_natAdd {R : Type*} [Zero R] {a b : ℕ}
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i : Fin a) (j : Fin b) :
    blockDiag X Y (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  simp [blockDiag]

@[simp]
theorem blockDiag_apply_natAdd_castAdd {R : Type*} [Zero R] {a b : ℕ}
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i : Fin b) (j : Fin a) :
    blockDiag X Y (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [blockDiag]

@[simp]
theorem blockDiag_apply_natAdd_natAdd {R : Type*} [Zero R] {a b : ℕ}
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i j : Fin b) :
    blockDiag X Y (Fin.natAdd a i) (Fin.natAdd a j) = Y i j := by
  simp [blockDiag]

/-- Block-diagonal left product on vertical concatenations:
$\mathrm{diag}(X, Y) \begin{bmatrix} A \\ B \end{bmatrix} =
\begin{bmatrix} XA \\ YB \end{bmatrix}$. -/
@[simp]
theorem blockDiag_mul_vcat {R : Type*} [CommRing R] {a b n : ℕ}
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R)
    (A : Matrix (Fin a) (Fin n) R) (B : Matrix (Fin b) (Fin n) R) :
    blockDiag X Y * vcat A B = vcat (X * A) (Y * B) := by
  ext i j
  cases i using Fin.addCases <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp [Matrix.mul_apply]

/-- Block-diagonal right product on horizontal concatenations:
$\begin{bmatrix} A & B \end{bmatrix} \mathrm{diag}(X, Y) =
\begin{bmatrix} AX & BY \end{bmatrix}$. -/
@[simp]
theorem hcat_mul_blockDiag {R : Type*} [CommRing R] {m a b : ℕ}
    (A : Matrix (Fin m) (Fin a) R) (B : Matrix (Fin m) (Fin b) R)
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    hcat A B * blockDiag X Y = hcat (A * X) (B * Y) := by
  ext i j
  cases j using Fin.addCases <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp [Matrix.mul_apply]

/-- Block-diagonal permutation built from `σ₁ : Equiv.Perm (Fin a)` and
`σ₂ : Equiv.Perm (Fin b)`. -/
def blockPerm {a b : ℕ} (σ₁ : Equiv.Perm (Fin a)) (σ₂ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)

@[simp]
theorem blockPerm_castAdd {a b : ℕ} (σ₁ : Equiv.Perm (Fin a)) (σ₂ : Equiv.Perm (Fin b))
    (i : Fin a) :
    blockPerm σ₁ σ₂ (Fin.castAdd b i) = Fin.castAdd b (σ₁ i) := by
  simp [blockPerm, ← finSumFinEquiv_apply_left]

@[simp]
theorem blockPerm_natAdd {a b : ℕ} (σ₁ : Equiv.Perm (Fin a)) (σ₂ : Equiv.Perm (Fin b))
    (i : Fin b) :
    blockPerm σ₁ σ₂ (Fin.natAdd a i) = Fin.natAdd a (σ₂ i) := by
  simp [blockPerm, ← finSumFinEquiv_apply_right]

theorem blockDiag_mem_permMatrices {R : Type*} [CommRing R] {a b : ℕ}
    {P₁ : Matrix (Fin a) (Fin a) R} {P₂ : Matrix (Fin b) (Fin b) R}
    (h₁ : P₁ ∈ permMatrices R a) (h₂ : P₂ ∈ permMatrices R b) :
    blockDiag P₁ P₂ ∈ permMatrices R (a + b) := by
  rcases h₁ with ⟨σ₁, rfl⟩
  rcases h₂ with ⟨σ₂, rfl⟩
  refine ⟨blockPerm σ₁ σ₂, ?_⟩
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; omega
  · simp

theorem blockDiag_mem_monomialTMatrices {R : Type*} [CommRing R] {T : Subgroup Rˣ} {a b : ℕ}
    {M₁ : Matrix (Fin a) (Fin a) R} {M₂ : Matrix (Fin b) (Fin b) R}
    (h₁ : M₁ ∈ monomialTMatrices T a) (h₂ : M₂ ∈ monomialTMatrices T b) :
    blockDiag M₁ M₂ ∈ monomialTMatrices T (a + b) := by
  rcases h₁ with ⟨σ₁, u₁, hu₁, hM₁⟩
  rcases h₂ with ⟨σ₂, u₂, hu₂, hM₂⟩
  refine ⟨blockPerm σ₁ σ₂, Fin.addCases u₁ u₂, fun i ↦ ?_, fun i j ↦ ?_⟩
  · cases i using Fin.addCases with
    | left i₁ => simpa using hu₁ i₁
    | right i₂ => simpa using hu₂ i₂
  · cases i using Fin.addCases with
    | left i₁ =>
      cases j using Fin.addCases with
      | left j₁ => simp [hM₁ i₁ j₁]
      | right j₂ => simp [Fin.ext_iff]; omega
    | right i₂ =>
      cases j using Fin.addCases with
      | left j₁ => simp [Fin.ext_iff]; omega
      | right j₂ => simp [hM₂ i₂ j₂]

/-- Casting a permutation matrix along `h : a = b`. -/
theorem permMatrices_cast {R : Type*} [CommRing R] {a b : ℕ} (h : a = b)
    {P : Matrix (Fin a) (Fin a) R} (hP : P ∈ permMatrices R a) :
    Matrix.reindex (finCongr h) (finCongr h) P ∈ permMatrices R b := by
  subst h
  simpa using hP

/-- Casting a monomial matrix along `h : a = b`. -/
theorem monomialTMatrices_cast {R : Type*} [CommRing R] {T : Subgroup Rˣ} {a b : ℕ} (h : a = b)
    {M : Matrix (Fin a) (Fin a) R} (hM : M ∈ monomialTMatrices T a) :
    Matrix.reindex (finCongr h) (finCongr h) M ∈ monomialTMatrices T b := by
  subst h
  simpa using hM

end BlockOps

section SortingAndPartition

variable {R : Type*} [CommRing R]

/-- Every matrix in $T_0^{m \times n}$ can be left-multiplied by a permutation matrix so that its
rows are in lexicographical order `(S4)`. -/
theorem exists_perm_hasRowsLexOrdered {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : A ∈ tZeroMatrices T m n) :
    ∃ P ∈ permMatrices R m, HasRowsLexOrdered T (P * A) := by
  let rowKey : Fin m → Lex (Fin n → TZero T) :=
    fun i ↦ toLex (fun j ↦ TZero.mk (A i j) (hA i j))
  let τ : Equiv.Perm (Fin m) := _root_.Tuple.sort rowKey
  have hmono : Monotone (rowKey ∘ τ) := _root_.Tuple.monotone_sort rowKey
  refine ⟨τ.permMatrix R, permMatrix_mem_permMatrices τ, ?_⟩
  have hPA : τ.permMatrix R * A ∈ tZeroMatrices T m n :=
    mul_mem_tZeroMatrices_left
      (permMatrices_subset_monomialTMatrices T m (permMatrix_mem_permMatrices τ)) hA
  rw [hasRowsLexOrdered_iff_monotone hPA]
  intro a b hab
  have hstep : rowKey (τ a) ≤ rowKey (τ b) := hmono hab
  have ha_eq : (toLex fun j : Fin n ↦ TZero.mk ((τ.permMatrix R * A) a j) (hPA a j)) =
      rowKey (τ a) := by
    congr 1
    funext j
    exact TZero.ext (permMatrix_mul_apply τ A a j)
  have hb_eq : (toLex fun j : Fin n ↦ TZero.mk ((τ.permMatrix R * A) b j) (hPA b j)) =
      rowKey (τ b) := by
    congr 1
    funext j
    exact TZero.ext (permMatrix_mul_apply τ A b j)
  dsimp only
  rw [ha_eq, hb_eq]
  exact hstep

/-- For any predicate `p : Fin n → Prop`, there exists a permutation `σ : Equiv.Perm (Fin n)`
moving all indices satisfying `p` to the initial segment `{j | j.val < k}` where
`k = |{i | p i}|`. -/
theorem exists_perm_partition {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ j : Fin n, p (σ j) ↔ (j : ℕ) < (Finset.univ.filter p).card := by
  let S : Finset (Fin n) := Finset.univ.filter p
  let Sc : Finset (Fin n) := Finset.univ.filter (fun i ↦ ¬ p i)
  have hcard : S.card + Sc.card = n := by
    simp only [S, Sc, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ x : Fin n, ((if p x then 1 else 0) + (if ¬ p x then 1 else 0)) =
        ∑ _x : Fin n, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : p x <;> simp [hx]
    rw [h1]
    simp
  let e1 : Fin S.card ≃ {i : Fin n // i ∈ S} := S.orderIsoOfFin rfl |>.toEquiv
  let e2 : Fin Sc.card ≃ {i : Fin n // i ∈ Sc} := Sc.orderIsoOfFin rfl |>.toEquiv
  let e1' : Fin S.card ≃ {i : Fin n // p i} :=
    e1.trans (Equiv.subtypeEquivRight fun i ↦ by simp [S])
  let e2' : Fin Sc.card ≃ {i : Fin n // ¬ p i} :=
    e2.trans (Equiv.subtypeEquivRight fun i ↦ by simp [Sc])
  let σ : Equiv.Perm (Fin n) :=
    (finCongr hcard.symm).trans <|
      finSumFinEquiv.symm.trans <|
        (Equiv.sumCongr e1' e2').trans (Equiv.sumCompl p)
  refine ⟨σ, fun j ↦ ?_⟩
  by_cases hlt : (j : ℕ) < S.card
  · have hcast : finCongr hcard.symm j = Fin.castAdd Sc.card ⟨j.val, hlt⟩ := by
      ext; simp
    have hσ : σ j = (e1' ⟨j.val, hlt⟩).val := by
      simp [σ, hcast, ← finSumFinEquiv_apply_left]
    rw [hσ]
    exact ⟨fun _ ↦ hlt, fun _ ↦ (e1' ⟨j.val, hlt⟩).prop⟩
  · have hsub : j.val - S.card < Sc.card := by omega
    have hcast : finCongr hcard.symm j = Fin.natAdd S.card ⟨j.val - S.card, hsub⟩ := by
      ext; simp; omega
    have hσ : σ j = (e2' ⟨j.val - S.card, hsub⟩).val := by
      simp [σ, hcast, ← finSumFinEquiv_apply_right]
    rw [hσ]
    exact ⟨fun hp ↦ ((e2' ⟨j.val - S.card, hsub⟩).prop hp).elim, fun h ↦ (hlt h).elim⟩

/-- Any row vector `v : Fin n → R` with entries in $T_0$ can be transformed by a monomial
$T_0$-matrix `M` into `s` ones followed by `n - s` zeros, where `s` is the number of nonzero
entries of `v`. -/
theorem exists_monomial_row_onesZeros {T : Subgroup Rˣ} {n : ℕ} [DecidableEq R]
    {v : Fin n → R} (hv : ∀ j, v j ∈ unitSubgroupWithZero T) :
    ∃ M ∈ monomialTMatrices T n,
      ∀ j : Fin n, ∑ k : Fin n, v k * M k j =
        if (j : ℕ) < (Finset.univ.filter fun k : Fin n ↦ v k ≠ 0).card then 1 else 0 := by
  obtain ⟨τ, hτ⟩ := exists_perm_partition (fun k : Fin n ↦ v k ≠ 0)
  have hu_ex : ∀ k : Fin n, ∃ u : Rˣ, u ∈ T ∧ (v k ≠ 0 → v k * (u : R) = 1) := by
    intro k
    by_cases hvk : v k = 0
    · exact ⟨1, T.one_mem, fun hc ↦ (hc hvk).elim⟩
    · rcases exists_unit_of_mem_unitSubgroupWithZero_of_ne_zero (hv k) hvk with ⟨u, huT, huk⟩
      refine ⟨u⁻¹, T.inv_mem huT, fun _ ↦ ?_⟩
      rw [← huk, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  choose u huT huv using hu_ex
  let M : Matrix (Fin n) (Fin n) R := monomialMatrix τ.symm u
  refine ⟨M, monomialMatrix_mem_monomialTMatrices τ.symm huT, fun j ↦ ?_⟩
  have hsum : ∑ k : Fin n, v k * M k j = v (τ j) * (u (τ j) : R) := by
    have hrow : ∑ k : Fin n, v k * M k j =
        (Matrix.of (fun _ : Fin 1 ↦ v) * M) 0 j := rfl
    rw [hrow, mul_monomialMatrix_apply]
    simp
  rw [hsum]
  by_cases hlt : (j : ℕ) < (Finset.univ.filter fun k : Fin n ↦ v k ≠ 0).card
  · simp only [hlt, ↓reduceIte]
    exact huv (τ j) ((hτ j).mpr hlt)
  · simp only [hlt, ↓reduceIte]
    have hv0 : v (τ j) = 0 := not_not.mp fun hne ↦ hlt ((hτ j).mp hne)
    rw [hv0, zero_mul]

/-- Right-multiplying a matrix by a monomial $T_0$-matrix preserves the number of nonzero entries
in every row. -/
theorem card_row_support_mul_monomial {T : Subgroup Rˣ} {m n : ℕ} [DecidableEq R]
    {A : Matrix (Fin m) (Fin n) R} {M : Matrix (Fin n) (Fin n) R}
    (hM : M ∈ monomialTMatrices T n) (i : Fin m) :
    (Finset.univ.filter fun j : Fin n ↦ (A * M) i j ≠ 0).card =
      (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card := by
  rcases hM with ⟨σ, u, _, hMe⟩
  have hMeq : M = monomialMatrix σ u := Matrix.ext hMe
  rw [hMeq]
  refine Finset.card_bij (fun j _ ↦ σ.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_monomialMatrix_apply] at hj ⊢
    intro h0
    exact hj (by rw [h0, zero_mul])
  · intro j₁ _ j₂ _ heq
    exact σ.symm.injective heq
  · intro k hk
    refine ⟨σ k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_monomialMatrix_apply,
      Equiv.symm_apply_apply] at hk ⊢
    intro h0
    have hmul : A i k * (u k : R) * ((u k)⁻¹ : Rˣ) = 0 * ((u k)⁻¹ : Rˣ) :=
      congrArg (fun x : R ↦ x * ((u k)⁻¹ : Rˣ)) h0
    simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      at hmul
    exact hk hmul

/-- Cardinality of `{j : Fin n | j.val < s}` equals `s` when `s ≤ n`. -/
theorem card_filter_lt_eq {n s : ℕ} (hsn : s ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < s).card = s := by
  have hbij : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < s).card =
      (Finset.univ : Finset (Fin s)).card := by
    refine Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin s))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
    intro k _
    exact ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hsn⟩, by simp [k.isLt], by ext; rfl⟩
  simpa using hbij

/-- Key comparison lemma: if `u` has `s` ones followed by `n - s` zeros (`s ≤ n`) and `v` is any
$T_0$-row with at most `s` nonzero entries, then `RowLexLE T u v`. -/
theorem rowLexLE_of_onesZeros_le_support {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {n s : ℕ} [DecidableEq R] (hsn : s ≤ n)
    {u v : Fin n → R} (hv : ∀ j, v j ∈ unitSubgroupWithZero T)
    (hu : ∀ j : Fin n, u j = if (j : ℕ) < s then 1 else 0)
    (hcard : (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card ≤ s) :
    RowLexLE T u v := by
  by_cases hall : ∀ j : Fin n, (j : ℕ) < s → v j = 1
  · right
    by_cases hsub : Subsingleton R
    · funext j
      exact Subsingleton.elim _ _
    · have hnt : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
      let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < s
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ v j ≠ 0
      have hsub_IS : I ⊆ S := by
        intro j hj
        simp only [I, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [hall j hj]
        exact one_ne_zero
      have hcard_I : I.card = s := card_filter_lt_eq hsn
      have hcard_S : S.card ≤ I.card := hcard_I.symm ▸ hcard
      have hIS : I = S := Finset.eq_of_subset_of_card_le hsub_IS hcard_S
      funext j
      rw [hu j]
      by_cases hlt : (j : ℕ) < s
      · simp only [hlt, ↓reduceIte, hall j hlt]
      · simp only [hlt, ↓reduceIte]
        have hjnot : j ∉ S := by
          rw [← hIS]
          simp [I, hlt]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnot
        exact hjnot.symm
  · left
    push Not at hall
    let D : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < s ∧ v j ≠ 1
    have hDne : D.Nonempty := by
      rcases hall with ⟨j, hjs, hvj⟩
      exact ⟨j, by simp [D, hjs, hvj]⟩
    let k : Fin n := D.min' hDne
    have hk_mem : (k : ℕ) < s ∧ v k ≠ 1 := by
      have hm := Finset.min'_mem D hDne
      simpa [D] using hm
    have hpre : ∀ j : Fin n, j < k → u j = v j := by
      intro j hjk
      have hjs : (j : ℕ) < s := Nat.lt_trans hjk hk_mem.1
      rw [hu j]
      simp only [hjs, ↓reduceIte]
      by_contra hne
      have hjD : j ∈ D := by simp [D, hjs, Ne.symm hne]
      exact not_le_of_gt hjk (Finset.min'_le D j hjD)
    have huk : u k = 1 := by rw [hu k]; simp [hk_mem.1]
    refine ⟨k, hpre, huk ▸ one_mem_unitSubgroupWithZero T, hv k, ?_⟩
    have hmk1 : TZero.mk (u k) (huk ▸ one_mem_unitSubgroupWithZero T) = (1 : TZero T) :=
      TZero.ext huk
    rw [hmk1]
    exact hord.one_lt_of_ne_one fun h ↦ hk_mem.2 (congrArg TZero.val h)

end SortingAndPartition

section BlockStandardForm

variable {R : Type*} [CommRing R]

/-- Appending zero columns on the right preserves `(S4)`. -/
theorem hasRowsLexOrdered_hcat_zero_right {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    {m n₁ n₂ : ℕ} {A₁ : Matrix (Fin m) (Fin n₁) R}
    (hlex : HasRowsLexOrdered T A₁) :
    HasRowsLexOrdered T (hcat A₁ (0 : Matrix (Fin m) (Fin n₂) R)) := by
  intro i₁ i₂ hi
  rcases hlex i₁ i₂ hi with ⟨k, hpre, ha, hb, hlt⟩ | heq
  · left
    refine ⟨Fin.castAdd n₂ k, fun j hj ↦ ?_,
      by simpa using ha, by simpa using hb, by simpa using hlt⟩
    have hjn₁ : (j : ℕ) < n₁ := Nat.lt_trans hj k.isLt
    have hj_eq : j = Fin.castAdd n₂ ⟨j.val, hjn₁⟩ := Fin.ext rfl
    rw [hj_eq, hcat_apply_castAdd, hcat_apply_castAdd]
    exact hpre ⟨j.val, hjn₁⟩ hj
  · right
    funext j
    cases j using Fin.addCases with
    | left j₁ => simpa using congrFun heq j₁
    | right _ => simp

/-- Prepending zero columns on the left preserves `(S4)`. -/
theorem hasRowsLexOrdered_hcat_zero_left {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    {m n₁ n₂ : ℕ} {A₂ : Matrix (Fin m) (Fin n₂) R}
    (hlex : HasRowsLexOrdered T A₂) :
    HasRowsLexOrdered T (hcat (0 : Matrix (Fin m) (Fin n₁) R) A₂) := by
  intro i₁ i₂ hi
  rcases hlex i₁ i₂ hi with ⟨k, hpre, ha, hb, hlt⟩ | heq
  · left
    refine ⟨Fin.natAdd n₁ k, fun j hj ↦ ?_,
      by simpa using ha, by simpa using hb, by simpa using hlt⟩
    cases j using Fin.addCases with
    | left _ => simp
    | right j₂ =>
      simp only [hcat_apply_natAdd]
      exact hpre j₂ (Fin.lt_def.mpr (by
        have h' : n₁ + j₂.val < n₁ + k.val := Fin.lt_def.mp hj
        omega))
  · right
    funext j
    cases j using Fin.addCases with
    | left _ => simp
    | right j₂ => simpa using congrFun heq j₂

/-- Prepending zero columns on the left preserves `(S1)`. -/
theorem hasRowFirstNonzeroOne_hcat_zero_left {m n₁ n₂ : ℕ} {A₂ : Matrix (Fin m) (Fin n₂) R}
    (hS1 : HasRowFirstNonzeroOne A₂) :
    HasRowFirstNonzeroOne (hcat (0 : Matrix (Fin m) (Fin n₁) R) A₂) := by
  intro i j hne hprev
  cases j using Fin.addCases with
  | left _ => exact (hne (by simp)).elim
  | right j₂ =>
    simp only [hcat_apply_natAdd] at hne ⊢
    refine hS1 i j₂ hne fun j' hj' ↦ ?_
    have hlt : Fin.natAdd n₁ j' < Fin.natAdd n₁ j₂ :=
      Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hj') n₁)
    simpa using hprev (Fin.natAdd n₁ j') hlt

/-- If `RowLexLT T a₁ b₁`, then extending on the right preserves strict lex order. -/
theorem rowLexLT_hcat_of_left {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n₁ n₂ : ℕ}
    {a₁ b₁ : Fin n₁ → R} {a₂ b₂ : Fin n₂ → R} (h : RowLexLT T a₁ b₁) :
    RowLexLT T (Fin.addCases a₁ a₂) (Fin.addCases b₁ b₂) := by
  rcases h with ⟨k, hpre, ha, hb, hlt⟩
  refine ⟨Fin.castAdd n₂ k, fun j hj ↦ ?_,
    by simpa using ha, by simpa using hb, by simpa using hlt⟩
  cases j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    exact hpre j₁ (Fin.lt_def.mpr (Fin.lt_def.mp hj))
  | right j₂ =>
    have h' : n₁ + j₂.val < k.val := Fin.lt_def.mp hj
    omega

/-- If the left parts of two rows agree and the right parts satisfy `RowLexLE`, then the
concatenated rows satisfy `RowLexLE`. -/
theorem rowLexLE_hcat_right {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n₁ n₂ : ℕ}
    {a₁ : Fin n₁ → R} {a₂ b₂ : Fin n₂ → R} (h : RowLexLE T a₂ b₂) :
    RowLexLE T (Fin.addCases a₁ a₂) (Fin.addCases a₁ b₂) := by
  rcases h with ⟨k, hpre, ha, hb, hlt⟩ | rfl
  · left
    refine ⟨Fin.natAdd n₁ k, fun j hj ↦ ?_,
      by simpa using ha, by simpa using hb, by simpa using hlt⟩
    cases j using Fin.addCases with
    | left _ => simp
    | right j₂ =>
      simp only [Fin.addCases_right]
      exact hpre j₂ (Fin.lt_def.mpr (by
        have h' : n₁ + j₂.val < n₁ + k.val := Fin.lt_def.mp hj
        omega))
  · exact Or.inr rfl

/-- Vertical concatenation preserves `(S4)` when both blocks satisfy `(S4)` and every top row is
lexicographically $\le$ every bottom row. -/
theorem hasRowsLexOrdered_vcat {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m₁ m₂ n : ℕ}
    {A : Matrix (Fin m₁) (Fin n) R} {B : Matrix (Fin m₂) (Fin n) R}
    (hA : HasRowsLexOrdered T A) (hB : HasRowsLexOrdered T B)
    (hAB : ∀ (i₁ : Fin m₁) (i₂ : Fin m₂), RowLexLE T (A i₁) (B i₂)) :
    HasRowsLexOrdered T (vcat A B) := by
  intro i j hij
  cases i using Fin.addCases with
  | left i₁ =>
    cases j using Fin.addCases with
    | left j₁ =>
      have hle : i₁ ≤ j₁ := Fin.le_def.mpr (Fin.le_def.mp hij)
      simpa only [vcat_row_castAdd] using hA i₁ j₁ hle
    | right j₂ =>
      simpa only [vcat_row_castAdd, vcat_row_natAdd] using hAB i₁ j₂
  | right i₂ =>
    cases j using Fin.addCases with
    | left j₁ =>
      have h' : m₁ + i₂.val ≤ j₁.val := Fin.le_def.mp hij
      omega
    | right j₂ =>
      have h' : m₁ + i₂.val ≤ m₁ + j₂.val := Fin.le_def.mp hij
      have hle : i₂ ≤ j₂ := Fin.le_def.mpr (by omega)
      simpa only [vcat_row_natAdd] using hB i₂ j₂ hle

/-- Prepending zero rows preserves `(S2)`. -/
theorem hasColFirstNonzeroOne_vcat_zero {m₁ m₂ n : ℕ} {B : Matrix (Fin m₂) (Fin n) R}
    (hB : HasColFirstNonzeroOne B) :
    HasColFirstNonzeroOne (vcat (0 : Matrix (Fin m₁) (Fin n) R) B) := by
  intro j i hne hprev
  cases i using Fin.addCases with
  | left _ => exact (hne (by simp)).elim
  | right i₂ =>
    simp only [vcat_apply_natAdd] at hne ⊢
    refine hB j i₂ hne fun i' hi' ↦ ?_
    have hlt : Fin.natAdd m₁ i' < Fin.natAdd m₁ i₂ :=
      Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hi') m₁)
    simpa using hprev (Fin.natAdd m₁ i') hlt

/-- Prepending zero rows preserves `(S3)'`. -/
theorem hasFirstNonzeroRowOnesZeros_vcat_zero {m₁ m₂ n : ℕ} {B : Matrix (Fin m₂) (Fin n) R}
    (hB : HasFirstNonzeroRowOnesZeros B) :
    HasFirstNonzeroRowOnesZeros (vcat (0 : Matrix (Fin m₁) (Fin n) R) B) := by
  intro i hne hprev
  cases i using Fin.addCases with
  | left _ =>
    exfalso
    apply hne
    funext j
    simp
  | right i₂ =>
    rw [vcat_row_natAdd] at hne ⊢
    refine hB i₂ hne fun i' hi' ↦ ?_
    have hlt : Fin.natAdd m₁ i' < Fin.natAdd m₁ i₂ :=
      Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hi') m₁)
    simpa only [vcat_row_natAdd] using hprev (Fin.natAdd m₁ i') hlt

/-- Appending zero columns on the right preserves `(S3)'`. -/
theorem hasFirstNonzeroRowOnesZeros_hcat_zero_right {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) R} (hA : HasFirstNonzeroRowOnesZeros A) :
    HasFirstNonzeroRowOnesZeros (hcat A (0 : Matrix (Fin m) (Fin n₂) R)) := by
  intro i hne hprev
  have hAi_ne : A i ≠ 0 := by
    intro h0
    apply hne
    funext j
    cases j using Fin.addCases with
    | left j₁ => simpa using congrFun h0 j₁
    | right _ => simp
  have hAi_prev : ∀ i' : Fin m, i' < i → A i' = 0 := by
    intro i' hi'
    have h0 := hprev i' hi'
    funext j₁
    simpa using congrFun h0 (Fin.castAdd n₂ j₁)
  rcases hA i hAi_ne hAi_prev with ⟨k, hk1, hkn, h1, h0⟩
  refine ⟨k, hk1, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hlt : (j : ℕ) < n₁ := Nat.lt_of_lt_of_le hj hkn
    have hj_eq : j = Fin.castAdd n₂ ⟨j.val, hlt⟩ := Fin.ext rfl
    rw [hj_eq, hcat_apply_castAdd]
    exact h1 ⟨j.val, hlt⟩ hj
  · cases j using Fin.addCases with
    | left j₁ =>
      simp only [hcat_apply_castAdd]
      exact h0 j₁ (by simpa using hj)
    | right _ => simp

end BlockStandardForm

end Papers.arxiv_1610_07389

end
