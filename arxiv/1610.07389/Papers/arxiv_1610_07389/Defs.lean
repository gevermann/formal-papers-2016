module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akihiro Munemasa and Pritta Etriana Putri, "Transforming a matrix into a standard form",
arXiv:1610.07389 (v1), https://arxiv.org/abs/1610.07389. Original paper copyright (c) 2016
Akihiro Munemasa and Pritta Etriana Putri, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Order.PiLex
public import TauCeti.LinearAlgebra.Monomial

import Mathlib.Order.WellFoundedSet

/-!
# Subgroup-Zero Matrix Alphabets, Monomial Equivalence, and Standard Form

Foundational definitions and algebraic/order infrastructure for transforming matrices over a
subgroup-with-zero alphabet $T_0 = T \cup \{0\}$ of a commutative ring $R$ into standard form
under monomial equivalence (`arXiv:1610.07389v1`, Section 1 and beginning of Section 2).

## Main declarations

All declarations live in `namespace Papers.arxiv_1610_07389`:

- **Subgroup-with-zero alphabet and matrix sets**:
  - `unitSubgroupWithZero`: $T_0 = T \cup \{0\} \subseteq R$ for a subgroup $T \le R^\times$.
  - `TZero`: carrier type of $T_0$ (isolated from ambient ring order instances to avoid order
    diamonds).
  - `tZeroMatrices`: the set $T_0^{m \times n}$ of $m \times n$ matrices with entries in $T_0$.
  - `hcat`: horizontal block matrix $\begin{bmatrix} A_1 & A_2 \end{bmatrix} \in
    R^{m \times (n_1 + n_2)}$.
- **Total orders on $T_0$ and lexicographical row ordering**:
  - `IsTZeroLinearOrder`: linear order on $T_0$ with $\min(T_0) = 1$ and $\max(T_0) = 0$.
  - `defaultTZeroLinearOrder`, `isTZeroLinearOrder_default`: canonical existence of a valid linear
    order on $T_0$ for any commutative ring $R$ and subgroup $T \le R^\times$.
  - `RowLexLT`, `RowLexLE`: lexicographical row comparisons $\boldsymbol{a} < \boldsymbol{b}$ and
    $\boldsymbol{a} \le \boldsymbol{b}$ bridged to `Pi.Lex`.
- **Standard-form conditions `(S1)`–`(S4)` and `(S3)'`**:
  - `IsOnesFollowedByZeros`: row vectors consisting of $k \ge 1$ ones followed by $n - k$ zeros.
  - `HasRowFirstNonzeroOne` (`(S1)`), `HasColFirstNonzeroOne` (`(S2)`),
    `HasFirstRowOnesZeros` (`(S3)`), `HasFirstNonzeroRowOnesZeros` (`(S3)'`),
    `HasRowsLexOrdered` (`(S4)`), `HasRowsStrictLexOrdered`.
  - `IsStandardForm`, `IsWeakStandardForm`, `IsWeakStandardForm.isStandardForm_of_ne_zero`.
- **Permutation, diagonal, and monomial $T_0$-matrices and equivalence**:
  - `permMatrices` ($\mathbb{P}_m$), `diagTMatrices` ($\mathbb{D}_m$),
    `monomialTMatrices` ($\mathbb{M}_m$), `monomialTMatrices_eq_perm_mul_diag`
    ($\mathbb{M}_m = \mathbb{P}_m \mathbb{D}_m$), `IsMonomialEquiv`.

## Source correspondence

- `main.tex` (`arXiv:1610.07389v1`):
  - Section 1, lines 84–102 ($T_0 = T \cup \{0\}$, $T_0^{m \times n}$, $\min(T_0) = 1$,
    $\max(T_0) = 0$, lexicographical order): `unitSubgroupWithZero`, `TZero`, `tZeroMatrices`,
    `IsTZeroLinearOrder`, `RowLexLT`, `RowLexLE`.
  - Definition 1.1 (lines 104–113): `HasRowFirstNonzeroOne`,
    `HasColFirstNonzeroOne`, `HasFirstRowOnesZeros`, `HasRowsLexOrdered`, `IsStandardForm`.
  - Section 1, lines 115–123 ($\mathbb{P}_m, \mathbb{D}_m, \mathbb{M}_m$,
    $\mathbb{M}_m = \mathbb{P}_m \mathbb{D}_m$, Definition 1.2 equivalence): `permMatrices`,
    `diagTMatrices`, `monomialTMatrices`, `monomialTMatrices_eq_perm_mul_diag`, `IsMonomialEquiv`.
  - Section 2, lines 188–194 (condition `(S3)'` and comparison with `(S3)`):
    `HasFirstNonzeroRowOnesZeros`, `HasFirstRowOnesZeros.hasFirstNonzeroRowOnesZeros`,
    `IsWeakStandardForm`.

## Formalization notes

In `main.tex` line 102, lexicographical row order `(S4)` is written with strict inequality
$\boldsymbol{a}_1 < \cdots < \boldsymbol{a}_m$ (leaving $\boldsymbol{a} \le \boldsymbol{b}$ from
line 100 unused), whereas Lemma 2.1 (lines 206–213) explicitly allows repeated rows under `(S4)`;
`HasRowsLexOrdered` models the intended weak order $\boldsymbol{a}_1 \le \cdots \le
\boldsymbol{a}_m$, while `HasRowsStrictLexOrdered` records strict row order. See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1610_07389

section HorizontalConcat

variable {α : Type*}

/-- Horizontal concatenation $\begin{bmatrix} A_1 & A_2 \end{bmatrix}$ in
$\alpha^{m \times (n_1 + n_2)}$ placing the $n_1$ columns of $A_1$ before the $n_2$ columns of
$A_2$. -/
def hcat {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) α) (A₂ : Matrix (Fin m) (Fin n₂) α) :
    Matrix (Fin m) (Fin (n₁ + n₂)) α :=
  Matrix.of fun i ↦ Fin.addCases (A₁ i) (A₂ i)

theorem hcat_def {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) α)
    (A₂ : Matrix (Fin m) (Fin n₂) α) :
    hcat A₁ A₂ = Matrix.of fun i ↦ Fin.addCases (A₁ i) (A₂ i) := rfl

@[simp]
theorem hcat_apply_castAdd {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) α)
    (A₂ : Matrix (Fin m) (Fin n₂) α) (i : Fin m) (j : Fin n₁) :
    hcat A₁ A₂ i (Fin.castAdd n₂ j) = A₁ i j := by
  simp [hcat]

@[simp]
theorem hcat_apply_natAdd {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) α)
    (A₂ : Matrix (Fin m) (Fin n₂) α) (i : Fin m) (j : Fin n₂) :
    hcat A₁ A₂ i (Fin.natAdd n₁ j) = A₂ i j := by
  simp [hcat]

end HorizontalConcat

section Alphabet

variable {R : Type*} [CommRing R]

/-- The subset $T_0 = T \cup \{0\} \subseteq R$ associated with a subgroup $T \le R^\times$. -/
def unitSubgroupWithZero (T : Subgroup Rˣ) : Set R :=
  Units.val '' (T : Set Rˣ) ∪ {0}

theorem unitSubgroupWithZero_def (T : Subgroup Rˣ) :
    unitSubgroupWithZero T = Units.val '' (T : Set Rˣ) ∪ {0} := rfl

@[grind =]
theorem mem_unitSubgroupWithZero_iff {T : Subgroup Rˣ} {x : R} :
    x ∈ unitSubgroupWithZero T ↔ (∃ u ∈ T, (u : R) = x) ∨ x = 0 := by
  simp [unitSubgroupWithZero, or_comm]

@[simp]
theorem zero_mem_unitSubgroupWithZero (T : Subgroup Rˣ) :
    (0 : R) ∈ unitSubgroupWithZero T :=
  mem_unitSubgroupWithZero_iff.mpr (Or.inr rfl)

@[simp]
theorem one_mem_unitSubgroupWithZero (T : Subgroup Rˣ) :
    (1 : R) ∈ unitSubgroupWithZero T :=
  mem_unitSubgroupWithZero_iff.mpr (Or.inl ⟨1, T.one_mem, Units.val_one⟩)

theorem coe_mem_unitSubgroupWithZero {T : Subgroup Rˣ} {u : Rˣ} (hu : u ∈ T) :
    (u : R) ∈ unitSubgroupWithZero T :=
  mem_unitSubgroupWithZero_iff.mpr (Or.inl ⟨u, hu, rfl⟩)

theorem mul_mem_unitSubgroupWithZero {T : Subgroup Rˣ} {x y : R}
    (hx : x ∈ unitSubgroupWithZero T) (hy : y ∈ unitSubgroupWithZero T) :
    x * y ∈ unitSubgroupWithZero T := by
  rcases mem_unitSubgroupWithZero_iff.mp hx with ⟨u, hu, rfl⟩ | rfl
  · rcases mem_unitSubgroupWithZero_iff.mp hy with ⟨v, hv, rfl⟩ | rfl
    · exact mem_unitSubgroupWithZero_iff.mpr (Or.inl ⟨u * v, T.mul_mem hu hv, Units.val_mul u v⟩)
    · simp
  · simp

theorem exists_unit_of_mem_unitSubgroupWithZero_of_ne_zero {T : Subgroup Rˣ} {x : R}
    (hx : x ∈ unitSubgroupWithZero T) (hne : x ≠ 0) :
    ∃ u ∈ T, (u : R) = x :=
  (mem_unitSubgroupWithZero_iff.mp hx).resolve_right hne

/-- Carrier type for the alphabet $T_0 = T \cup \{0\}$, defined as a semireducible wrapper around
the subtype `↥(unitSubgroupWithZero T)` so custom linear orders with $\min(T_0) = 1$ and
$\max(T_0) = 0$ never collide with ambient ring orders on `R`. -/
def TZero (T : Subgroup Rˣ) : Type _ :=
  {x : R // x ∈ unitSubgroupWithZero T}

/-- Underlying ring element of `x : TZero T`. -/
def TZero.val {T : Subgroup Rˣ} (x : TZero T) : R :=
  Subtype.val x

/-- Membership proof `x.val ∈ unitSubgroupWithZero T` for `x : TZero T`. -/
theorem TZero.prop {T : Subgroup Rˣ} (x : TZero T) : x.val ∈ unitSubgroupWithZero T :=
  Subtype.property x

/-- Constructor for `TZero T` from an element of `R` and its membership proof. -/
def TZero.mk {T : Subgroup Rˣ} (x : R) (hx : x ∈ unitSubgroupWithZero T) : TZero T :=
  ⟨x, hx⟩

@[simp]
theorem TZero.val_mk {T : Subgroup Rˣ} (x : R) (hx : x ∈ unitSubgroupWithZero T) :
    (TZero.mk x hx).val = x := rfl

@[simp]
theorem TZero.mk_val {T : Subgroup Rˣ} (x : TZero T) :
    TZero.mk x.val x.prop = x := rfl

@[ext]
theorem TZero.ext {T : Subgroup Rˣ} {x y : TZero T} (h : x.val = y.val) : x = y :=
  Subtype.ext h

theorem TZero.val_injective (T : Subgroup Rˣ) : Function.Injective (@TZero.val R _ T) :=
  fun _ _ ↦ TZero.ext

/-- Zero element of `TZero T`. -/
instance instZeroTZero (T : Subgroup Rˣ) : Zero (TZero T) :=
  ⟨TZero.mk 0 (zero_mem_unitSubgroupWithZero T)⟩

/-- Identity element `1` of `TZero T`. -/
instance instOneTZero (T : Subgroup Rˣ) : One (TZero T) :=
  ⟨TZero.mk 1 (one_mem_unitSubgroupWithZero T)⟩

/-- Multiplication on `TZero T`. -/
instance instMulTZero (T : Subgroup Rˣ) : Mul (TZero T) :=
  ⟨fun x y ↦ TZero.mk (x.val * y.val) (mul_mem_unitSubgroupWithZero x.prop y.prop)⟩

/-- Decidable equality on `TZero T` inherited from `R`. -/
instance instDecidableEqTZero (T : Subgroup Rˣ) [DecidableEq R] : DecidableEq (TZero T) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) TZero.ext_iff.symm

@[simp]
theorem TZero.val_zero (T : Subgroup Rˣ) : (0 : TZero T).val = 0 := rfl

@[simp]
theorem TZero.val_one (T : Subgroup Rˣ) : (1 : TZero T).val = 1 := rfl

@[simp]
theorem TZero.val_mul {T : Subgroup Rˣ} (x y : TZero T) : (x * y).val = x.val * y.val := rfl

@[simp]
theorem TZero.mk_zero (T : Subgroup Rˣ) (h : (0 : R) ∈ unitSubgroupWithZero T) :
    TZero.mk 0 h = 0 := rfl

@[simp]
theorem TZero.mk_one (T : Subgroup Rˣ) (h : (1 : R) ∈ unitSubgroupWithZero T) :
    TZero.mk 1 h = 1 := rfl

theorem TZero.one_ne_zero (T : Subgroup Rˣ) [Nontrivial R] : (1 : TZero T) ≠ (0 : TZero T) := by
  intro h
  exact _root_.one_ne_zero (congrArg TZero.val h)

/-- The set $T_0^{m \times n}$ of $m \times n$ matrices over $R$ with entries in $T_0$. -/
def tZeroMatrices (T : Subgroup Rˣ) (m n : ℕ) : Set (Matrix (Fin m) (Fin n) R) :=
  {A | ∀ i j, A i j ∈ unitSubgroupWithZero T}

theorem tZeroMatrices_def (T : Subgroup Rˣ) (m n : ℕ) :
    tZeroMatrices T m n = {A | ∀ i j, A i j ∈ unitSubgroupWithZero T} := rfl

@[grind =]
theorem mem_tZeroMatrices_iff {T : Subgroup Rˣ} {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} :
    A ∈ tZeroMatrices T m n ↔ ∀ i j, A i j ∈ unitSubgroupWithZero T := Iff.rfl

@[simp]
theorem zero_mem_tZeroMatrices (T : Subgroup Rˣ) (m n : ℕ) :
    (0 : Matrix (Fin m) (Fin n) R) ∈ tZeroMatrices T m n :=
  fun _ _ ↦ zero_mem_unitSubgroupWithZero T

@[simp]
theorem one_mem_tZeroMatrices (T : Subgroup Rˣ) (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R) ∈ tZeroMatrices T n n := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem submatrix_mem_tZeroMatrices {T : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : A ∈ tZeroMatrices T m n)
    (r : Fin m' → Fin m) (c : Fin n' → Fin n) :
    A.submatrix r c ∈ tZeroMatrices T m' n' :=
  fun i j ↦ hA (r i) (c j)

@[simp]
theorem mul_hcat {m' m n₁ n₂ : ℕ} (X : Matrix (Fin m') (Fin m) R)
    (A₁ : Matrix (Fin m) (Fin n₁) R) (A₂ : Matrix (Fin m) (Fin n₂) R) :
    X * hcat A₁ A₂ = hcat (X * A₁) (X * A₂) := by
  ext i j
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp [Matrix.mul_apply]

@[simp]
theorem hcat_mem_tZeroMatrices_iff {T : Subgroup Rˣ} {m n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin m) (Fin n₁) R} {A₂ : Matrix (Fin m) (Fin n₂) R} :
    hcat A₁ A₂ ∈ tZeroMatrices T m (n₁ + n₂) ↔
      A₁ ∈ tZeroMatrices T m n₁ ∧ A₂ ∈ tZeroMatrices T m n₂ := by
  constructor
  · intro h
    exact ⟨fun i j ↦ by simpa using h i (Fin.castAdd n₂ j),
      fun i j ↦ by simpa using h i (Fin.natAdd n₁ j)⟩
  · rintro ⟨h₁, h₂⟩ i j
    exact Fin.addCases (fun j₁ ↦ by simpa using h₁ i j₁) (fun j₂ ↦ by simpa using h₂ i j₂) j

end Alphabet

section OrderAndStandardForm

variable {R : Type*} [CommRing R]

/-- A linear order on `TZero T` satisfies the paper's standing order requirement if
$\min(T_0) = 1$ and $\max(T_0) = 0$. -/
def IsTZeroLinearOrder (T : Subgroup Rˣ) [LinearOrder (TZero T)] : Prop :=
  (∀ x : TZero T, (1 : TZero T) ≤ x) ∧ (∀ x : TZero T, x ≤ (0 : TZero T))

theorem isTZeroLinearOrder_def (T : Subgroup Rˣ) [LinearOrder (TZero T)] :
    IsTZeroLinearOrder T =
      ((∀ x : TZero T, (1 : TZero T) ≤ x) ∧ (∀ x : TZero T, x ≤ (0 : TZero T))) := rfl

@[simp, grind =]
theorem isTZeroLinearOrder_iff (T : Subgroup Rˣ) [LinearOrder (TZero T)] :
    IsTZeroLinearOrder T ↔
      (∀ x : TZero T, (1 : TZero T) ≤ x) ∧ (∀ x : TZero T, x ≤ (0 : TZero T)) := Iff.rfl

theorem IsTZeroLinearOrder.one_le {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) (x : TZero T) : (1 : TZero T) ≤ x :=
  hord.1 x

theorem IsTZeroLinearOrder.le_zero {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) (x : TZero T) : x ≤ (0 : TZero T) :=
  hord.2 x

theorem IsTZeroLinearOrder.one_lt_of_ne_one {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {x : TZero T} (hx : x ≠ 1) : (1 : TZero T) < x :=
  lt_of_le_of_ne (hord.one_le x) hx.symm

theorem IsTZeroLinearOrder.lt_zero_of_ne_zero {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {x : TZero T} (hx : x ≠ 0) : x < (0 : TZero T) :=
  lt_of_le_of_ne (hord.le_zero x) hx

/-- Strict lexicographical comparison $\boldsymbol{a} < \boldsymbol{b}$ of row vectors
`a, b : Fin n → R` with respect to a linear order on `TZero T`. -/
def RowLexLT (T : Subgroup Rˣ) [LinearOrder (TZero T)] {n : ℕ} (a b : Fin n → R) : Prop :=
  ∃ k : Fin n, (∀ j : Fin n, j < k → a j = b j) ∧
    ∃ (ha : a k ∈ unitSubgroupWithZero T) (hb : b k ∈ unitSubgroupWithZero T),
      TZero.mk (a k) ha < TZero.mk (b k) hb

theorem rowLexLT_def (T : Subgroup Rˣ) [LinearOrder (TZero T)] {n : ℕ} (a b : Fin n → R) :
    RowLexLT T a b =
      (∃ k : Fin n, (∀ j : Fin n, j < k → a j = b j) ∧
        ∃ (ha : a k ∈ unitSubgroupWithZero T) (hb : b k ∈ unitSubgroupWithZero T),
          TZero.mk (a k) ha < TZero.mk (b k) hb) := rfl

@[grind =]
theorem rowLexLT_iff {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ} {a b : Fin n → R} :
    RowLexLT T a b ↔
      ∃ k : Fin n, (∀ j : Fin n, j < k → a j = b j) ∧
        ∃ (ha : a k ∈ unitSubgroupWithZero T) (hb : b k ∈ unitSubgroupWithZero T),
          TZero.mk (a k) ha < TZero.mk (b k) hb := Iff.rfl

/-- Weak lexicographical comparison $\boldsymbol{a} \le \boldsymbol{b}$ (`RowLexLT T a b ∨ a = b`).
-/
def RowLexLE (T : Subgroup Rˣ) [LinearOrder (TZero T)] {n : ℕ} (a b : Fin n → R) : Prop :=
  RowLexLT T a b ∨ a = b

theorem rowLexLE_def (T : Subgroup Rˣ) [LinearOrder (TZero T)] {n : ℕ} (a b : Fin n → R) :
    RowLexLE T a b = (RowLexLT T a b ∨ a = b) := rfl

@[grind =]
theorem rowLexLE_iff {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ} {a b : Fin n → R} :
    RowLexLE T a b ↔ RowLexLT T a b ∨ a = b := Iff.rfl

/-- Equivalence between `RowLexLT` and `Pi.Lex` on `Lex (Fin n → TZero T)` for rows in $T_0^n$. -/
theorem rowLexLT_iff_toLex_lt {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ}
    {a b : Fin n → R} (ha : ∀ j, a j ∈ unitSubgroupWithZero T)
    (hb : ∀ j, b j ∈ unitSubgroupWithZero T) :
    RowLexLT T a b ↔
      toLex (fun j ↦ TZero.mk (a j) (ha j)) < toLex (fun j ↦ TZero.mk (b j) (hb j)) := by
  constructor
  · rintro ⟨k, hpre, ha', hb', hlt⟩
    exact ⟨k, fun j hj ↦ TZero.ext (hpre j hj), hlt⟩
  · rintro ⟨k, hpre, hlt⟩
    exact ⟨k, fun j hj ↦ congrArg TZero.val (hpre j hj), ha k, hb k, hlt⟩

/-- Equivalence between `RowLexLE` and `≤` on `Lex (Fin n → TZero T)` for rows in $T_0^n$. -/
theorem rowLexLE_iff_toLex_le {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ}
    {a b : Fin n → R} (ha : ∀ j, a j ∈ unitSubgroupWithZero T)
    (hb : ∀ j, b j ∈ unitSubgroupWithZero T) :
    RowLexLE T a b ↔
      toLex (fun j ↦ TZero.mk (a j) (ha j)) ≤ toLex (fun j ↦ TZero.mk (b j) (hb j)) := by
  rw [RowLexLE, le_iff_lt_or_eq, rowLexLT_iff_toLex_lt ha hb]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    rfl
  · funext j
    exact congrArg TZero.val (congrFun (ofLex_inj.mpr h) j)

@[simp]
theorem RowLexLE.refl {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ} (a : Fin n → R) :
    RowLexLE T a a :=
  Or.inr rfl

theorem RowLexLT.irrefl {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ} (a : Fin n → R) :
    ¬ RowLexLT T a a := by
  rintro ⟨k, _, _, _, hlt⟩
  exact lt_irrefl _ hlt

theorem RowLexLT.ne {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ} {a b : Fin n → R}
    (h : RowLexLT T a b) : a ≠ b := by
  rintro rfl
  exact RowLexLT.irrefl a h

theorem RowLexLT.trans {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ} {a b c : Fin n → R}
    (hab : RowLexLT T a b) (hbc : RowLexLT T b c) : RowLexLT T a c := by
  rcases hab with ⟨k₁, hp₁, ha₁, hb₁, hlt₁⟩
  rcases hbc with ⟨k₂, hp₂, hb₂, hc₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
  · have hbc_k₁ : b k₁ = c k₁ := hp₂ k₁ hk
    have hc₁ : c k₁ ∈ unitSubgroupWithZero T := hbc_k₁ ▸ hb₁
    refine ⟨k₁, fun j hj ↦ (hp₁ j hj).trans (hp₂ j (hj.trans hk)), ha₁, hc₁, ?_⟩
    have hmk : TZero.mk (b k₁) hb₁ = TZero.mk (c k₁) hc₁ := TZero.ext hbc_k₁
    exact hmk ▸ hlt₁
  · exact ⟨k₁, fun j hj ↦ (hp₁ j hj).trans (hp₂ j hj), ha₁, hc₂, hlt₁.trans hlt₂⟩
  · have hab_k₂ : a k₂ = b k₂ := hp₁ k₂ hk
    have ha₂ : a k₂ ∈ unitSubgroupWithZero T := hab_k₂.symm ▸ hb₂
    refine ⟨k₂, fun j hj ↦ (hp₁ j (hj.trans hk)).trans (hp₂ j hj), ha₂, hc₂, ?_⟩
    have hmk : TZero.mk (a k₂) ha₂ = TZero.mk (b k₂) hb₂ := TZero.ext hab_k₂
    exact hmk.symm ▸ hlt₂

theorem RowLexLE.trans {T : Subgroup Rˣ} [LinearOrder (TZero T)] {n : ℕ} {a b c : Fin n → R}
    (hab : RowLexLE T a b) (hbc : RowLexLE T b c) : RowLexLE T a c := by
  rcases hab with hab | rfl
  · rcases hbc with hbc | rfl
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl hab
  · exact hbc

/-- A row vector `v : Fin n → R` is *ones followed by zeros* if there is a count `1 ≤ k ≤ n`
such that the first `k` entries equal `1` and the remaining `n - k` entries equal `0`. -/
def IsOnesFollowedByZeros {n : ℕ} (v : Fin n → R) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (∀ j : Fin n, (j : ℕ) < k → v j = 1) ∧
    (∀ j : Fin n, k ≤ (j : ℕ) → v j = 0)

theorem isOnesFollowedByZeros_def {n : ℕ} (v : Fin n → R) :
    IsOnesFollowedByZeros v =
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (∀ j : Fin n, (j : ℕ) < k → v j = 1) ∧
        (∀ j : Fin n, k ≤ (j : ℕ) → v j = 0)) := rfl

@[simp, grind =]
theorem isOnesFollowedByZeros_iff {n : ℕ} {v : Fin n → R} :
    IsOnesFollowedByZeros v ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (∀ j : Fin n, (j : ℕ) < k → v j = 1) ∧
        (∀ j : Fin n, k ≤ (j : ℕ) → v j = 0) := Iff.rfl

theorem not_isOnesFollowedByZeros_zero [Nontrivial R] (n : ℕ) :
    ¬ IsOnesFollowedByZeros (0 : Fin n → R) := by
  rintro ⟨k, hk1, hkn, h1, _⟩
  have hk0 : 0 < k := by omega
  have h0 : (0 : Fin n → R) ⟨0, by omega⟩ = 1 := h1 ⟨0, by omega⟩ hk0
  exact zero_ne_one h0

theorem IsOnesFollowedByZeros.ne_zero [Nontrivial R] {n : ℕ} {v : Fin n → R}
    (hv : IsOnesFollowedByZeros v) : v ≠ 0 := by
  rintro rfl
  exact not_isOnesFollowedByZeros_zero n hv

theorem IsOnesFollowedByZeros.pos_len {n : ℕ} {v : Fin n → R}
    (hv : IsOnesFollowedByZeros v) : 0 < n := by
  rcases hv with ⟨k, hk1, hkn, _, _⟩
  omega

/-- Condition `(S1)`: the first nonzero entry (if any) in each row of `A` equals `1`. -/
def HasRowFirstNonzeroOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (i : Fin m) (j : Fin n), A i j ≠ 0 → (∀ j' : Fin n, j' < j → A i j' = 0) → A i j = 1

theorem hasRowFirstNonzeroOne_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    HasRowFirstNonzeroOne A =
      (∀ (i : Fin m) (j : Fin n), A i j ≠ 0 → (∀ j' : Fin n, j' < j → A i j' = 0) →
        A i j = 1) := rfl

@[simp, grind =]
theorem hasRowFirstNonzeroOne_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} :
    HasRowFirstNonzeroOne A ↔
      ∀ (i : Fin m) (j : Fin n), A i j ≠ 0 → (∀ j' : Fin n, j' < j → A i j' = 0) →
        A i j = 1 := Iff.rfl

/-- Condition `(S2)`: the first nonzero entry (if any) in each column of `A` equals `1`. -/
def HasColFirstNonzeroOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (j : Fin n) (i : Fin m), A i j ≠ 0 → (∀ i' : Fin m, i' < i → A i' j = 0) → A i j = 1

theorem hasColFirstNonzeroOne_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    HasColFirstNonzeroOne A =
      (∀ (j : Fin n) (i : Fin m), A i j ≠ 0 → (∀ i' : Fin m, i' < i → A i' j = 0) →
        A i j = 1) := rfl

@[simp, grind =]
theorem hasColFirstNonzeroOne_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} :
    HasColFirstNonzeroOne A ↔
      ∀ (j : Fin n) (i : Fin m), A i j ≠ 0 → (∀ i' : Fin m, i' < i → A i' j = 0) →
        A i j = 1 := Iff.rfl

/-- Condition `(S3)`: the first row of `A` (when `0 < m`) is ones followed by zeros. -/
def HasFirstRowOnesZeros {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ hm : 0 < m, IsOnesFollowedByZeros (A ⟨0, hm⟩)

theorem hasFirstRowOnesZeros_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    HasFirstRowOnesZeros A = (∀ hm : 0 < m, IsOnesFollowedByZeros (A ⟨0, hm⟩)) := rfl

@[simp, grind =]
theorem hasFirstRowOnesZeros_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} :
    HasFirstRowOnesZeros A ↔ ∀ hm : 0 < m, IsOnesFollowedByZeros (A ⟨0, hm⟩) := Iff.rfl

/-- Condition `(S3)'`: the first nonzero row of `A` (if any) is ones followed by zeros. -/
def HasFirstNonzeroRowOnesZeros {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ i : Fin m, A i ≠ 0 → (∀ i' : Fin m, i' < i → A i' = 0) → IsOnesFollowedByZeros (A i)

theorem hasFirstNonzeroRowOnesZeros_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    HasFirstNonzeroRowOnesZeros A =
      (∀ i : Fin m, A i ≠ 0 → (∀ i' : Fin m, i' < i → A i' = 0) →
        IsOnesFollowedByZeros (A i)) := rfl

@[simp, grind =]
theorem hasFirstNonzeroRowOnesZeros_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} :
    HasFirstNonzeroRowOnesZeros A ↔
      ∀ i : Fin m, A i ≠ 0 → (∀ i' : Fin m, i' < i → A i' = 0) →
        IsOnesFollowedByZeros (A i) := Iff.rfl

/-- Condition `(S3)'` is weaker than condition `(S3)` (`main.tex`, Section 2, line 193). -/
theorem HasFirstRowOnesZeros.hasFirstNonzeroRowOnesZeros {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hS3 : HasFirstRowOnesZeros A) :
    HasFirstNonzeroRowOnesZeros A := by
  intro i hi hprev
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have h0 : IsOnesFollowedByZeros (A ⟨0, hm⟩) := hS3 hm
  by_cases hi0 : i = ⟨0, hm⟩
  · subst hi0
    exact h0
  · have hlt : (⟨0, hm⟩ : Fin m) < i :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv))
    have hA0 : A ⟨0, hm⟩ = 0 := hprev ⟨0, hm⟩ hlt
    rcases h0 with ⟨k, hk1, hkn, h1, _⟩
    have h01 : (0 : R) = 1 := by
      have hj : (0 : ℕ) < n := by omega
      have hk0 : (0 : ℕ) < k := by omega
      have := h1 ⟨0, hj⟩ hk0
      simpa [hA0] using this
    have hsub : Subsingleton R := subsingleton_of_zero_eq_one h01
    exact (hi (Subsingleton.elim _ _)).elim

/-- Condition `(S4)`: the rows of `A` are in weak lexicographical order
$\boldsymbol{a}_1 \le \cdots \le \boldsymbol{a}_m$ according to $\prec$. -/
def HasRowsLexOrdered (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ ≤ i₂ → RowLexLE T (A i₁) (A i₂)

theorem hasRowsLexOrdered_def (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    HasRowsLexOrdered T A = (∀ i₁ i₂ : Fin m, i₁ ≤ i₂ → RowLexLE T (A i₁) (A i₂)) := rfl

@[simp, grind =]
theorem hasRowsLexOrdered_iff {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} :
    HasRowsLexOrdered T A ↔ ∀ i₁ i₂ : Fin m, i₁ ≤ i₂ → RowLexLE T (A i₁) (A i₂) := Iff.rfl

theorem hasRowsLexOrdered_iff_monotone {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : A ∈ tZeroMatrices T m n) :
    HasRowsLexOrdered T A ↔
      Monotone (fun i : Fin m ↦ toLex (fun j : Fin n ↦ TZero.mk (A i j) (hA i j))) := by
  constructor
  · intro h a b hab
    exact (rowLexLE_iff_toLex_le (fun j ↦ hA a j) (fun j ↦ hA b j)).mp (h a b hab)
  · intro h i₁ i₂ hij
    exact (rowLexLE_iff_toLex_le (fun j ↦ hA i₁ j) (fun j ↦ hA i₂ j)).mpr (h hij)

/-- Strict lexicographical row ordering $\boldsymbol{a}_1 < \cdots < \boldsymbol{a}_m$. -/
def HasRowsStrictLexOrdered (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → RowLexLT T (A i₁) (A i₂)

theorem hasRowsStrictLexOrdered_def (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    HasRowsStrictLexOrdered T A = (∀ i₁ i₂ : Fin m, i₁ < i₂ → RowLexLT T (A i₁) (A i₂)) := rfl

@[simp, grind =]
theorem hasRowsStrictLexOrdered_iff {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} :
    HasRowsStrictLexOrdered T A ↔ ∀ i₁ i₂ : Fin m, i₁ < i₂ → RowLexLT T (A i₁) (A i₂) := Iff.rfl

theorem hasRowsStrictLexOrdered_iff_strictMono {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : A ∈ tZeroMatrices T m n) :
    HasRowsStrictLexOrdered T A ↔
      StrictMono (fun i : Fin m ↦ toLex (fun j : Fin n ↦ TZero.mk (A i j) (hA i j))) := by
  constructor
  · intro h a b hab
    exact (rowLexLT_iff_toLex_lt (fun j ↦ hA a j) (fun j ↦ hA b j)).mp (h a b hab)
  · intro h i₁ i₂ hij
    exact (rowLexLT_iff_toLex_lt (fun j ↦ hA i₁ j) (fun j ↦ hA i₂ j)).mpr (h hij)

theorem HasRowsStrictLexOrdered.hasRowsLexOrdered {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} (h : HasRowsStrictLexOrdered T A) :
    HasRowsLexOrdered T A := by
  intro i₁ i₂ hi
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact Or.inr rfl
  · exact Or.inl (h i₁ i₂ hlt)

theorem HasRowsLexOrdered.hasRowsStrictLexOrdered_of_row_injective {T : Subgroup Rˣ}
    [LinearOrder (TZero T)] {m n : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hlex : HasRowsLexOrdered T A) (hinj : Function.Injective fun i : Fin m ↦ A i) :
    HasRowsStrictLexOrdered T A := by
  intro i₁ i₂ hlt
  exact (hlex i₁ i₂ hlt.le).resolve_right fun heq ↦ hlt.ne (hinj heq)

/-- Definition 1.1: `A` is in *standard form* with respect to `T` and the linear
order on `TZero T` if it satisfies `(S1)`, `(S2)`, `(S3)`, and `(S4)`. -/
def IsStandardForm (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  HasRowFirstNonzeroOne A ∧ HasColFirstNonzeroOne A ∧ HasFirstRowOnesZeros A ∧
    HasRowsLexOrdered T A

theorem isStandardForm_def (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    IsStandardForm T A =
      (HasRowFirstNonzeroOne A ∧ HasColFirstNonzeroOne A ∧ HasFirstRowOnesZeros A ∧
        HasRowsLexOrdered T A) := rfl

@[simp, grind =]
theorem isStandardForm_iff {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} :
    IsStandardForm T A ↔
      HasRowFirstNonzeroOne A ∧ HasColFirstNonzeroOne A ∧ HasFirstRowOnesZeros A ∧
        HasRowsLexOrdered T A := Iff.rfl

/-- Weak standard form replacing `(S3)` by `(S3)'` (`(S1) ∧ (S2) ∧ (S3)' ∧ (S4)`), satisfied
unconditionally by the output of Lemma 2.2 even when `A = 0`. -/
def IsWeakStandardForm (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  HasRowFirstNonzeroOne A ∧ HasColFirstNonzeroOne A ∧ HasFirstNonzeroRowOnesZeros A ∧
    HasRowsLexOrdered T A

theorem isWeakStandardForm_def (T : Subgroup Rˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    IsWeakStandardForm T A =
      (HasRowFirstNonzeroOne A ∧ HasColFirstNonzeroOne A ∧ HasFirstNonzeroRowOnesZeros A ∧
        HasRowsLexOrdered T A) := rfl

@[simp, grind =]
theorem isWeakStandardForm_iff {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} :
    IsWeakStandardForm T A ↔
      HasRowFirstNonzeroOne A ∧ HasColFirstNonzeroOne A ∧ HasFirstNonzeroRowOnesZeros A ∧
        HasRowsLexOrdered T A := Iff.rfl

theorem IsStandardForm.isWeakStandardForm {T : Subgroup Rˣ} [LinearOrder (TZero T)] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (h : IsStandardForm T A) :
    IsWeakStandardForm T A :=
  ⟨h.1, h.2.1, h.2.2.1.hasFirstNonzeroRowOnesZeros, h.2.2.2⟩

/-- Because $\max(T_0) = 0$, any nonzero matrix satisfying weak standard form
`(S1), (S2), (S3)', (S4)` has a nonzero first row and hence satisfies full standard form
`(S1)–(S4)`. -/
theorem IsWeakStandardForm.isStandardForm_of_ne_zero {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {m n : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hw : IsWeakStandardForm T A) (hne : A ≠ 0) :
    IsStandardForm T A := by
  refine ⟨hw.1, hw.2.1, fun hm ↦ ?_, hw.2.2.2⟩
  have hrow0_ne : A ⟨0, hm⟩ ≠ 0 := by
    intro h0
    apply hne
    ext i j
    have h0le : (⟨0, hm⟩ : Fin m) ≤ i := Fin.le_def.mpr (Nat.zero_le i.val)
    have hle : RowLexLE T (A ⟨0, hm⟩) (A i) := hw.2.2.2 ⟨0, hm⟩ i h0le
    rw [h0] at hle
    rcases hle with ⟨k, _, hk0, hki, hlt⟩ | heq
    · have hk_le : TZero.mk (A i k) hki ≤ (0 : TZero T) := hord.le_zero _
      exact (not_lt_of_ge hk_le hlt).elim
    · exact congrFun heq.symm j
  exact hw.2.2.1 ⟨0, hm⟩ hrow0_ne (fun i' hi' ↦ (Nat.not_lt_zero i'.val hi').elim)

end OrderAndStandardForm

section MonomialMatrices

/-- The set $\mathbb{P}_m \subseteq T_0^{m \times m}$ of $m \times m$ permutation matrices over $R$.
-/
def permMatrices (R : Type*) [CommRing R] (m : ℕ) : Set (Matrix (Fin m) (Fin m) R) :=
  {P | ∃ σ : Equiv.Perm (Fin m), σ.permMatrix R = P}

theorem permMatrices_def (R : Type*) [CommRing R] (m : ℕ) :
    permMatrices R m = {P | ∃ σ : Equiv.Perm (Fin m), σ.permMatrix R = P} := rfl

variable {R : Type*} [CommRing R]

@[grind =]
theorem mem_permMatrices_iff {m : ℕ} {P : Matrix (Fin m) (Fin m) R} :
    P ∈ permMatrices R m ↔ ∃ σ : Equiv.Perm (Fin m), σ.permMatrix R = P := Iff.rfl

theorem permMatrix_mem_permMatrices {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ.permMatrix R ∈ permMatrices R m :=
  ⟨σ, rfl⟩

/-- Entry `(i, j)` of the permutation matrix `σ.permMatrix R`. -/
theorem permMatrix_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq]

@[scoped simp]
theorem permMatrix_mul_apply {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (σ.permMatrix R * A) i j = A (σ i) j := by
  simp [Matrix.mul_apply]

@[scoped simp]
theorem mul_permMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
    (A * σ.permMatrix R) i j = A i (σ.symm j) := by
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin n, A i k * σ.permMatrix R k j =
      ∑ k : Fin n, if k = σ.symm j then A i k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [permMatrix_apply]
    by_cases hk : σ k = j
    · have hk' : k = σ.symm j := by rw [← hk]; simp
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hk).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hk').elim, mul_one]
    · have hk' : k ≠ σ.symm j := fun hc ↦ hk (by rw [hc]; simp)
      rw [ite_eq_right_iff.mpr fun hc ↦ (hk hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hk' hc).elim, mul_zero]
  rw [hsum]
  simp

@[simp]
theorem one_mem_permMatrices (m : ℕ) : (1 : Matrix (Fin m) (Fin m) R) ∈ permMatrices R m :=
  ⟨1, Matrix.permMatrix_one⟩

theorem mul_mem_permMatrices {m : ℕ} {P₁ P₂ : Matrix (Fin m) (Fin m) R}
    (h₁ : P₁ ∈ permMatrices R m) (h₂ : P₂ ∈ permMatrices R m) :
    P₁ * P₂ ∈ permMatrices R m := by
  rcases h₁ with ⟨σ₁, rfl⟩
  rcases h₂ with ⟨σ₂, rfl⟩
  exact ⟨σ₂ * σ₁, Matrix.permMatrix_mul σ₂ σ₁⟩

theorem permMatrices_subset_tZeroMatrices (T : Subgroup Rˣ) (m : ℕ) :
    permMatrices R m ⊆ tZeroMatrices T m m := by
  rintro P ⟨σ, rfl⟩ i j
  rw [permMatrix_apply]
  split_ifs <;> simp

/-- The set $\mathbb{D}_m \subseteq T_0^{m \times m}$ of nonsingular diagonal $T_0$-matrices. -/
def diagTMatrices (T : Subgroup Rˣ) (m : ℕ) : Set (Matrix (Fin m) (Fin m) R) :=
  {D | ∃ u : Fin m → Rˣ, (∀ i, u i ∈ T) ∧ Matrix.diagonal (fun i ↦ (u i : R)) = D}

theorem diagTMatrices_def (T : Subgroup Rˣ) (m : ℕ) :
    diagTMatrices T m =
      {D | ∃ u : Fin m → Rˣ, (∀ i, u i ∈ T) ∧ Matrix.diagonal (fun i ↦ (u i : R)) = D} := rfl

@[grind =]
theorem mem_diagTMatrices_iff {T : Subgroup Rˣ} {m : ℕ} {D : Matrix (Fin m) (Fin m) R} :
    D ∈ diagTMatrices T m ↔
      ∃ u : Fin m → Rˣ, (∀ i, u i ∈ T) ∧ Matrix.diagonal (fun i ↦ (u i : R)) = D := Iff.rfl

/-- Characterization of $\mathbb{D}_m$ as the nonsingular diagonal matrices in $T_0^{m \times m}$.
-/
theorem mem_diagTMatrices_iff_diagonal_and_isUnit {T : Subgroup Rˣ} {m : ℕ}
    {D : Matrix (Fin m) (Fin m) R} :
    D ∈ diagTMatrices T m ↔
      D ∈ tZeroMatrices T m m ∧ (∃ d : Fin m → R, Matrix.diagonal d = D) ∧ IsUnit D := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, ⟨fun i ↦ (u i : R), rfl⟩, ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst hij
        simpa using coe_mem_unitSubgroupWithZero (hu i)
      · simp [Matrix.diagonal_apply_ne _ hij]
    · refine isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal (fun i ↦ ((u i)⁻¹ : Rˣ)), ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
  · rintro ⟨hT0, ⟨d, rfl⟩, hunit⟩
    rcases isUnit_iff_exists_inv.mp hunit with ⟨B, hB⟩
    by_cases hsub : Subsingleton R
    · refine ⟨fun _ ↦ 1, fun _ ↦ T.one_mem, ?_⟩
      ext i j
      exact Subsingleton.elim _ _
    · have hnt : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
      have hex : ∀ i : Fin m, ∃ u ∈ T, (u : R) = d i := by
        intro i
        have hmul : d i * B i i = 1 := by
          have hii := congrArg (fun M ↦ M i i) hB
          simpa [Matrix.diagonal_mul] using hii
        have hdi_unit : IsUnit (d i) := isUnit_iff_exists_inv.mpr ⟨B i i, hmul⟩
        have hdi_ne : d i ≠ 0 := hdi_unit.ne_zero
        have hdi_mem : d i ∈ unitSubgroupWithZero T := by simpa using hT0 i i
        exact exists_unit_of_mem_unitSubgroupWithZero_of_ne_zero hdi_mem hdi_ne
      choose u huT hud using hex
      refine ⟨u, huT, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hud i]
      · simp [Matrix.diagonal_apply_ne _ hij]

/-- The set $\mathbb{M}_m \subseteq T_0^{m \times m}$ of monomial $T_0$-matrices. -/
def monomialTMatrices (T : Subgroup Rˣ) (m : ℕ) : Set (Matrix (Fin m) (Fin m) R) :=
  {M | ∃ (σ : Equiv.Perm (Fin m)) (u : Fin m → Rˣ), (∀ i, u i ∈ T) ∧
    ∀ i j, M i j = if σ i = j then (u i : R) else 0}

theorem monomialTMatrices_def (T : Subgroup Rˣ) (m : ℕ) :
    monomialTMatrices T m =
      {M | ∃ (σ : Equiv.Perm (Fin m)) (u : Fin m → Rˣ), (∀ i, u i ∈ T) ∧
        ∀ i j, M i j = if σ i = j then (u i : R) else 0} := rfl

@[grind =]
theorem mem_monomialTMatrices_iff {T : Subgroup Rˣ} {m : ℕ} {M : Matrix (Fin m) (Fin m) R} :
    M ∈ monomialTMatrices T m ↔
      ∃ (σ : Equiv.Perm (Fin m)) (u : Fin m → Rˣ), (∀ i, u i ∈ T) ∧
        ∀ i j, M i j = if σ i = j then (u i : R) else 0 := Iff.rfl

/-- Constructor building a monomial $T_0$-matrix from a row permutation and $T$-valued row units:
`monomialMatrix σ u = diagonal u * permMatrix σ`. -/
def monomialMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) (u : Fin m → Rˣ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if σ i = j then (u i : R) else 0

@[simp]
theorem monomialMatrix_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (u : Fin m → Rˣ) (i j : Fin m) :
    monomialMatrix σ u i j = if σ i = j then (u i : R) else 0 := rfl

theorem monomialMatrix_eq_diagonal_mul_permMatrix {m : ℕ} (σ : Equiv.Perm (Fin m))
    (u : Fin m → Rˣ) :
    monomialMatrix σ u = Matrix.diagonal (fun i ↦ (u i : R)) * σ.permMatrix R := by
  ext i j
  simp [monomialMatrix, Matrix.diagonal_mul]

theorem monomialMatrix_eq_permMatrix_mul_diagonal {m : ℕ} (σ : Equiv.Perm (Fin m))
    (u : Fin m → Rˣ) :
    monomialMatrix σ u =
      σ.permMatrix R * Matrix.diagonal (fun j ↦ (u (σ.symm j) : R)) := by
  ext i j
  rw [monomialMatrix_apply, Matrix.mul_diagonal, permMatrix_apply]
  by_cases h : σ i = j
  · subst h
    simp
  · simp [h]

theorem monomialMatrix_mem_monomialTMatrices {T : Subgroup Rˣ} {m : ℕ}
    (σ : Equiv.Perm (Fin m)) {u : Fin m → Rˣ} (hu : ∀ i, u i ∈ T) :
    monomialMatrix σ u ∈ monomialTMatrices T m :=
  ⟨σ, u, hu, fun _ _ ↦ rfl⟩

@[simp]
theorem monomialMatrix_mul_apply {m n : ℕ} (σ : Equiv.Perm (Fin m)) (u : Fin m → Rˣ)
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (monomialMatrix σ u * A) i j = (u i : R) * A (σ i) j := by
  rw [monomialMatrix_eq_diagonal_mul_permMatrix, Matrix.mul_assoc, Matrix.diagonal_mul,
    permMatrix_mul_apply]

@[simp]
theorem mul_monomialMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) (u : Fin n → Rˣ) (i : Fin m) (j : Fin n) :
    (A * monomialMatrix σ u) i j = A i (σ.symm j) * (u (σ.symm j) : R) := by
  rw [monomialMatrix_eq_permMatrix_mul_diagonal, ← Matrix.mul_assoc, Matrix.mul_diagonal,
    mul_permMatrix_apply]

/-- Factorization $\mathbb{M}_m = \mathbb{P}_m \mathbb{D}_m$ of monomial $T_0$-matrices into
permutation matrices and nonsingular diagonal $T_0$-matrices. -/
theorem monomialTMatrices_eq_perm_mul_diag (T : Subgroup Rˣ) (m : ℕ) :
    monomialTMatrices T m = Set.image2 (· * ·) (permMatrices R m) (diagTMatrices T m) := by
  ext M
  constructor
  · rintro ⟨σ, u, hu, hM⟩
    have hMeq : M = monomialMatrix σ u := Matrix.ext hM
    rw [hMeq, monomialMatrix_eq_permMatrix_mul_diagonal]
    exact ⟨σ.permMatrix R, ⟨σ, rfl⟩,
      Matrix.diagonal (fun j ↦ (u (σ.symm j) : R)),
      ⟨fun j ↦ u (σ.symm j), fun j ↦ hu _, rfl⟩, rfl⟩
  · rintro ⟨P, ⟨σ, rfl⟩, D, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨σ, fun i ↦ u (σ i), fun i ↦ hu _, fun i j ↦ ?_⟩
    change (σ.permMatrix R * Matrix.diagonal (fun k ↦ (u k : R))) i j = _
    rw [Matrix.mul_diagonal, permMatrix_apply]
    by_cases h : σ i = j
    · subst h
      simp
    · simp [h]

/-- Dual factorization $\mathbb{M}_m = \mathbb{D}_m \mathbb{P}_m$. -/
theorem monomialTMatrices_eq_diag_mul_perm (T : Subgroup Rˣ) (m : ℕ) :
    monomialTMatrices T m = Set.image2 (· * ·) (diagTMatrices T m) (permMatrices R m) := by
  ext M
  constructor
  · rintro ⟨σ, u, hu, hM⟩
    have hMeq : M = monomialMatrix σ u := Matrix.ext hM
    rw [hMeq, monomialMatrix_eq_diagonal_mul_permMatrix]
    exact ⟨Matrix.diagonal (fun i ↦ (u i : R)), ⟨u, hu, rfl⟩, σ.permMatrix R, ⟨σ, rfl⟩, rfl⟩
  · rintro ⟨D, ⟨u, hu, rfl⟩, P, ⟨σ, rfl⟩, rfl⟩
    refine ⟨σ, u, hu, fun i j ↦ ?_⟩
    change (Matrix.diagonal (fun k ↦ (u k : R)) * σ.permMatrix R) i j = _
    simp [Matrix.diagonal_mul]

theorem permMatrices_subset_monomialTMatrices (T : Subgroup Rˣ) (m : ℕ) :
    permMatrices R m ⊆ monomialTMatrices T m := by
  rintro P ⟨σ, rfl⟩
  exact ⟨σ, fun _ ↦ 1, fun _ ↦ T.one_mem, fun i j ↦ by simp⟩

theorem diagTMatrices_subset_monomialTMatrices (T : Subgroup Rˣ) (m : ℕ) :
    diagTMatrices T m ⊆ monomialTMatrices T m := by
  rintro D ⟨u, hu, rfl⟩
  refine ⟨1, u, hu, fun i j ↦ ?_⟩
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem monomialTMatrices_subset_tZeroMatrices (T : Subgroup Rˣ) (m : ℕ) :
    monomialTMatrices T m ⊆ tZeroMatrices T m m := by
  rintro M ⟨σ, u, hu, hM⟩ i j
  rw [hM i j]
  split_ifs
  · exact coe_mem_unitSubgroupWithZero (hu i)
  · exact zero_mem_unitSubgroupWithZero T

@[simp]
theorem one_mem_monomialTMatrices (T : Subgroup Rˣ) (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) R) ∈ monomialTMatrices T m :=
  permMatrices_subset_monomialTMatrices T m (one_mem_permMatrices m)

theorem mul_mem_monomialTMatrices {T : Subgroup Rˣ} {m : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin m) R}
    (h₁ : M₁ ∈ monomialTMatrices T m) (h₂ : M₂ ∈ monomialTMatrices T m) :
    M₁ * M₂ ∈ monomialTMatrices T m := by
  rcases h₁ with ⟨σ₁, u₁, hu₁, hM₁⟩
  rcases h₂ with ⟨σ₂, u₂, hu₂, hM₂⟩
  have h1eq : M₁ = monomialMatrix σ₁ u₁ := Matrix.ext hM₁
  have h2eq : M₂ = monomialMatrix σ₂ u₂ := Matrix.ext hM₂
  rw [h1eq, h2eq]
  refine ⟨σ₁.trans σ₂, fun i ↦ u₁ i * u₂ (σ₁ i), fun i ↦ T.mul_mem (hu₁ i) (hu₂ (σ₁ i)),
    fun i j ↦ ?_⟩
  rw [monomialMatrix_mul_apply, monomialMatrix_apply]
  by_cases h : σ₂ (σ₁ i) = j
  · simp [Equiv.trans_apply, h, Units.val_mul]
  · simp [Equiv.trans_apply, h]

theorem exists_inv_mem_monomialTMatrices {T : Subgroup Rˣ} {m : ℕ}
    {M : Matrix (Fin m) (Fin m) R} (hM : M ∈ monomialTMatrices T m) :
    ∃ N ∈ monomialTMatrices T m, M * N = 1 ∧ N * M = 1 := by
  rcases hM with ⟨σ, u, hu, hMe⟩
  have hMeq : M = monomialMatrix σ u := Matrix.ext hMe
  refine ⟨monomialMatrix σ.symm (fun i ↦ (u (σ.symm i))⁻¹),
    monomialMatrix_mem_monomialTMatrices σ.symm (fun i ↦ T.inv_mem (hu _)), ?_, ?_⟩ <;>
    ext i j <;> rw [hMeq]
  · rw [monomialMatrix_mul_apply, monomialMatrix_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  · rw [monomialMatrix_mul_apply, monomialMatrix_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

theorem mul_mem_tZeroMatrices_left {T : Subgroup Rˣ} {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) R} {A : Matrix (Fin m) (Fin n) R}
    (hM : M ∈ monomialTMatrices T m) (hA : A ∈ tZeroMatrices T m n) :
    M * A ∈ tZeroMatrices T m n := by
  rcases hM with ⟨σ, u, hu, hMe⟩
  have hMeq : M = monomialMatrix σ u := Matrix.ext hMe
  rw [hMeq]
  intro i j
  rw [monomialMatrix_mul_apply]
  exact mul_mem_unitSubgroupWithZero (coe_mem_unitSubgroupWithZero (hu i)) (hA (σ i) j)

theorem mul_mem_tZeroMatrices_right {T : Subgroup Rˣ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {M : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ tZeroMatrices T m n) (hM : M ∈ monomialTMatrices T n) :
    A * M ∈ tZeroMatrices T m n := by
  rcases hM with ⟨σ, u, hu, hMe⟩
  have hMeq : M = monomialMatrix σ u := Matrix.ext hMe
  rw [hMeq]
  intro i j
  rw [mul_monomialMatrix_apply]
  exact mul_mem_unitSubgroupWithZero (hA i (σ.symm j))
    (coe_mem_unitSubgroupWithZero (hu (σ.symm j)))

/-- Bridge to `TauCeti.monomialEquiv`: the matrix of any `TauCeti.monomialEquiv` with unit
multipliers in `T` belongs to `monomialTMatrices T m`. -/
theorem toMatrix'_monomialEquiv_mem_monomialTMatrices {T : Subgroup Rˣ} {m : ℕ}
    (u : Fin m → Rˣ) (hu : ∀ i, u i ∈ T) (e : Equiv.Perm (Fin m)) :
    LinearMap.toMatrix' (TauCeti.monomialEquiv u e : (Fin m → R) →ₗ[R] Fin m → R) ∈
      monomialTMatrices T m := by
  refine ⟨e.symm, fun i ↦ u (e.symm i), fun i ↦ hu _, fun i j ↦ ?_⟩
  rw [TauCeti.toMatrix'_monomialEquiv]
  by_cases h : e j = i
  · have h' : e.symm i = j := e.symm_apply_eq.mpr h.symm
    simp [h, h']
  · have h' : e.symm i ≠ j := fun hc ↦ h (by rw [← hc]; exact e.apply_symm_apply i)
    simp [h, h']

/-- Matrices `A, B : Matrix (Fin m) (Fin n) R` are *monomially equivalent* with respect to `T` if
`M₁ * A * M₂ = B` for some monomial $T_0$-matrices `M₁ ∈ 𝕄_m` and `M₂ ∈ 𝕄_n`. -/
def IsMonomialEquiv (T : Subgroup Rˣ) {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ M₁ ∈ monomialTMatrices T m, ∃ M₂ ∈ monomialTMatrices T n, M₁ * A * M₂ = B

theorem isMonomialEquiv_def (T : Subgroup Rˣ) {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) :
    IsMonomialEquiv T A B =
      (∃ M₁ ∈ monomialTMatrices T m, ∃ M₂ ∈ monomialTMatrices T n, M₁ * A * M₂ = B) := rfl

@[grind =]
theorem isMonomialEquiv_iff {T : Subgroup Rˣ} {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) R} :
    IsMonomialEquiv T A B ↔
      ∃ M₁ ∈ monomialTMatrices T m, ∃ M₂ ∈ monomialTMatrices T n, M₁ * A * M₂ = B := Iff.rfl

@[refl]
theorem IsMonomialEquiv.refl (T : Subgroup Rˣ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    IsMonomialEquiv T A A :=
  ⟨1, one_mem_monomialTMatrices T m, 1, one_mem_monomialTMatrices T n, by simp⟩

@[symm]
theorem IsMonomialEquiv.symm {T : Subgroup Rˣ} {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R}
    (h : IsMonomialEquiv T A B) : IsMonomialEquiv T B A := by
  rcases h with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  rcases exists_inv_mem_monomialTMatrices hM₁ with ⟨N₁, hN₁, _, hN₁M₁⟩
  rcases exists_inv_mem_monomialTMatrices hM₂ with ⟨N₂, hN₂, hM₂N₂, _⟩
  refine ⟨N₁, hN₁, N₂, hN₂, ?_⟩
  calc
    N₁ * (M₁ * A * M₂) * N₂ = (N₁ * M₁) * A * (M₂ * N₂) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [hN₁M₁, hM₂N₂, Matrix.one_mul, Matrix.mul_one]

@[trans]
theorem IsMonomialEquiv.trans {T : Subgroup Rˣ} {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) R}
    (h₁ : IsMonomialEquiv T A B) (h₂ : IsMonomialEquiv T B C) :
    IsMonomialEquiv T A C := by
  rcases h₁ with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  rcases h₂ with ⟨N₁, hN₁, N₂, hN₂, rfl⟩
  refine ⟨N₁ * M₁, mul_mem_monomialTMatrices hN₁ hM₁,
    M₂ * N₂, mul_mem_monomialTMatrices hM₂ hN₂, ?_⟩
  simp only [Matrix.mul_assoc]

/-- Monomial equivalence is an equivalence relation on `Matrix (Fin m) (Fin n) R`. -/
theorem equivalence_isMonomialEquiv (T : Subgroup Rˣ) (m n : ℕ) :
    Equivalence (@IsMonomialEquiv R _ T m n) :=
  ⟨IsMonomialEquiv.refl T, IsMonomialEquiv.symm, IsMonomialEquiv.trans⟩

theorem IsMonomialEquiv.mem_tZeroMatrices {T : Subgroup Rˣ} {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) R} (hA : A ∈ tZeroMatrices T m n)
    (heq : IsMonomialEquiv T A B) : B ∈ tZeroMatrices T m n := by
  rcases heq with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  exact mul_mem_tZeroMatrices_right (mul_mem_tZeroMatrices_left hM₁ hA) hM₂

@[simp]
theorem isMonomialEquiv_zero_left_iff {T : Subgroup Rˣ} {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) R} :
    IsMonomialEquiv T 0 B ↔ B = 0 := by
  constructor
  · rintro ⟨M₁, _, M₂, _, rfl⟩
    simp
  · rintro rfl
    exact IsMonomialEquiv.refl T 0

theorem IsMonomialEquiv.ne_zero_iff {T : Subgroup Rˣ} {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) R} (heq : IsMonomialEquiv T A B) :
    A ≠ 0 ↔ B ≠ 0 := by
  constructor
  · intro hA hB
    subst hB
    exact hA (isMonomialEquiv_zero_left_iff.mp heq.symm)
  · intro hB hA
    subst hA
    exact hB (isMonomialEquiv_zero_left_iff.mp heq)

end MonomialMatrices

end Papers.arxiv_1610_07389

end

public section

namespace Papers.arxiv_1610_07389

section DefaultOrder

variable {R : Type*} [CommRing R]

private structure TZeroWellOrderCopy (T : Subgroup Rˣ) where
  val : TZero T

private noncomputable local instance instLinearOrderTZeroWellOrderCopy (T : Subgroup Rˣ) :
    LinearOrder (TZeroWellOrderCopy T) :=
  @linearOrderOfSTO (TZeroWellOrderCopy T) WellOrderingRel inferInstance (Classical.decRel _)

private noncomputable local instance instDecidableEqWithBotWithTop (α : Type*) :
    DecidableEq (WithBot (WithTop α)) :=
  Classical.decEq _

private noncomputable def defaultTZeroEmbed (T : Subgroup Rˣ) (x : TZero T) :
    WithBot (WithTop (TZeroWellOrderCopy T)) :=
  @ite _ (x = 1) (Classical.propDecidable _) ⊥
    (@ite _ (x = 0) (Classical.propDecidable _)
      (WithBot.some (⊤ : WithTop (TZeroWellOrderCopy T)))
      (WithBot.some (WithTop.some ⟨x⟩)))

private lemma defaultTZeroEmbed_one (T : Subgroup Rˣ) :
    defaultTZeroEmbed T 1 = ⊥ :=
  (@ite_eq_left_iff _ (1 = 1) (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim

private lemma defaultTZeroEmbed_zero_of_ne_one {T : Subgroup Rˣ} (h01 : (0 : TZero T) ≠ 1) :
    defaultTZeroEmbed T 0 = WithBot.some (⊤ : WithTop (TZeroWellOrderCopy T)) := by
  dsimp only [defaultTZeroEmbed]
  rw [(@ite_eq_right_iff _ ((0 : TZero T) = 1) (Classical.propDecidable _) _ _).mpr
    fun h ↦ (h01 h).elim]
  exact (@ite_eq_left_iff _ ((0 : TZero T) = 0) (Classical.propDecidable _) _ _).mpr
    fun h ↦ (h rfl).elim

private lemma defaultTZeroEmbed_of_ne {T : Subgroup Rˣ} {x : TZero T}
    (hx1 : x ≠ 1) (hx0 : x ≠ 0) :
    defaultTZeroEmbed T x =
      WithBot.some (WithTop.some (⟨x⟩ : TZeroWellOrderCopy T)) := by
  dsimp only [defaultTZeroEmbed]
  rw [(@ite_eq_right_iff _ (x = 1) (Classical.propDecidable _) _ _).mpr fun h ↦ (hx1 h).elim]
  exact (@ite_eq_right_iff _ (x = 0) (Classical.propDecidable _) _ _).mpr fun h ↦ (hx0 h).elim

private lemma defaultTZeroEmbed_injective (T : Subgroup Rˣ) :
    Function.Injective (defaultTZeroEmbed T) := by
  intro x y hxy
  by_cases hx1 : x = 1
  · subst hx1
    rw [defaultTZeroEmbed_one] at hxy
    by_cases hy1 : y = 1
    · exact hy1.symm
    · by_cases hy0 : y = 0
      · subst hy0
        rw [defaultTZeroEmbed_zero_of_ne_one hy1] at hxy
        cases hxy
      · rw [defaultTZeroEmbed_of_ne hy1 hy0] at hxy
        cases hxy
  · by_cases hx0 : x = 0
    · subst hx0
      rw [defaultTZeroEmbed_zero_of_ne_one hx1] at hxy
      by_cases hy1 : y = 1
      · subst hy1
        rw [defaultTZeroEmbed_one] at hxy
        cases hxy
      · by_cases hy0 : y = 0
        · exact hy0.symm
        · rw [defaultTZeroEmbed_of_ne hy1 hy0] at hxy
          cases WithBot.coe_inj.mp hxy
    · rw [defaultTZeroEmbed_of_ne hx1 hx0] at hxy
      by_cases hy1 : y = 1
      · subst hy1
        rw [defaultTZeroEmbed_one] at hxy
        cases hxy
      · by_cases hy0 : y = 0
        · subst hy0
          rw [defaultTZeroEmbed_zero_of_ne_one hy1] at hxy
          cases WithBot.coe_inj.mp hxy
        · rw [defaultTZeroEmbed_of_ne hy1 hy0] at hxy
          exact congrArg TZeroWellOrderCopy.val (WithTop.coe_inj.mp (WithBot.coe_inj.mp hxy))

/-- Canonical linear order on `TZero T` for any commutative ring `R` and subgroup `T ≤ Rˣ`, placing
`1` at the minimum and `0` at the maximum. -/
@[instance_reducible]
noncomputable def defaultTZeroLinearOrder (T : Subgroup Rˣ) : LinearOrder (TZero T) :=
  LinearOrder.lift' (defaultTZeroEmbed T) (defaultTZeroEmbed_injective T)

/-- Every commutative ring `R` and subgroup `T ≤ Rˣ` admits a `LinearOrder (TZero T)` satisfying
`IsTZeroLinearOrder T` (`min(T₀) = 1` and `max(T₀) = 0`). -/
theorem isTZeroLinearOrder_default (T : Subgroup Rˣ) :
    @IsTZeroLinearOrder R _ T (defaultTZeroLinearOrder T) := by
  let _ : LinearOrder (TZero T) := defaultTZeroLinearOrder T
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change defaultTZeroEmbed T 1 ≤ defaultTZeroEmbed T x
    rw [defaultTZeroEmbed_one]
    exact bot_le
  · change defaultTZeroEmbed T x ≤ defaultTZeroEmbed T 0
    by_cases h10 : (0 : TZero T) = 1
    · have hx1 : x = 1 := by
        have hsub : Subsingleton R := subsingleton_of_zero_eq_one (congrArg TZero.val h10)
        exact TZero.ext (Subsingleton.elim _ _)
      rw [hx1, h10]
    · rw [defaultTZeroEmbed_zero_of_ne_one h10]
      by_cases hx1 : x = 1
      · rw [hx1, defaultTZeroEmbed_one]
        exact bot_le
      · by_cases hx0 : x = 0
        · rw [hx0, defaultTZeroEmbed_zero_of_ne_one h10]
        · rw [defaultTZeroEmbed_of_ne hx1 hx0]
          exact WithBot.coe_le_coe.mpr le_top

end DefaultOrder

end Papers.arxiv_1610_07389

end
