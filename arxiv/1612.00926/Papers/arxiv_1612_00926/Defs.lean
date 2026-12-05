module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Complex
   Hadamard matrices attached to even orthogonal schemes of class 4", arXiv:1612.00926v1
   (2016-12-03), https://arxiv.org/abs/1612.00926. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import PaperLib.Combinatorics.HadamardMatrix.TypeII
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_1612_00926.SymplecticTrace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Definitions and Scheme Reconstruction for Even Orthogonal Schemes of Class 4

Defines the Bose--Mesner matrix $W = \sum_{j=0}^d w_j A_j$, the Type-II polynomial equations
$e_k$, the $10$-variable polynomial ring $R = \mathbb{C}[X_{0,1}, \dots, X_{3,4}]$ and ideals
$\mathcal{I}, \mathcal{I}_1, \mathcal{I}_2, \mathcal{I}_3, \mathcal{I}_4$, the closed-form
parameters $a_{0,1}, a_{0,2}, a_{1,2}, w_2$, and the rational intersection-number tables
$B_0, \dots, B_4$, and reconstructs $|X| = q^{2m} - 1$, valencies, and intersection numbers for
any $4$-class symmetric association scheme realizing `sympTraceEigenmatrix q m` ($q \ge 4$,
$m \ge 2$). All proofs use only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_1612_00926

open AssociationScheme Matrix
open scoped BigOperators

/-! ### Section 1: Bose--Mesner Matrices and Polynomial Ideals -/

section PolynomialIdeals

/-- The Bose--Mesner linear combination $W = \sum_{j} w_j A_j$. -/
def schemeMatrix {X I : Type*} [Fintype I] (w : I → ℂ) (A : I → Matrix X X ℂ) :
    Matrix X X ℂ :=
  ∑ j : I, w j • A j

/-- Definitional unfolding of `schemeMatrix`. -/
theorem schemeMatrix_def {X I : Type*} [Fintype I] (w : I → ℂ) (A : I → Matrix X X ℂ) :
    schemeMatrix w A = ∑ j : I, w j • A j := by rfl

/-- Entrywise evaluation of `schemeMatrix`. -/
@[simp, grind =] theorem schemeMatrix_apply {X I : Type*} [Fintype I] (w : I → ℂ)
    (A : I → Matrix X X ℂ) (x y : X) :
    schemeMatrix w A x y = ∑ j : I, w j * A j x y := by
  simp [schemeMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Entry of `schemeMatrix w A` at a pair `(x, y)` belonging to relation `j` (`A j x y = 1`). -/
theorem schemeMatrix_apply_of_apply_eq_one {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) (w : I → ℂ) {j : I}
    {x y : X} (hj : A j x y = 1) : schemeMatrix w A x y = w j := by
  classical
  rw [schemeMatrix_apply, Finset.sum_eq_single j]
  · rw [hj, mul_one]
  · intro k _ hkj
    rw [AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix
      hA.sum_eq_allOnes hj hkj, mul_zero]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Every weight `w j` of a complex Hadamard matrix `schemeMatrix w A` has unit modulus. -/
theorem norm_eq_one_of_isHadamard_schemeMatrix {X I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) {w : I → ℂ}
    (hW : (schemeMatrix w A).IsHadamard) (j : I) : ‖w j‖ = 1 := by
  classical
  have hnz : A j ≠ 0 := hA.ne_zero j
  obtain ⟨x, y, hxy⟩ : ∃ x y : X, A j x y ≠ 0 := by
    by_contra! h; exact hnz (Matrix.ext fun x y ↦ h x y)
  have h1 : A j x y = 1 := ((hA.isZeroOneMatrix j x y)).resolve_left hxy
  rw [← schemeMatrix_apply_of_apply_eq_one hA w h1]
  exact (Matrix.isHadamard_iff_isTypeII_and_norm_eq_one.mp hW).2 x y

/-- Any linear combination `schemeMatrix w A` of symmetric adjacency matrices is symmetric. -/
theorem schemeMatrix_isSymm {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I}
    {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A) (w : I → ℂ) :
    (schemeMatrix w A).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, schemeMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.transpose_apply (A j) x y, (hsym.isSymm j).eq]

/-- Nomura's Type-II polynomial $e_k$ evaluated on symmetric matrix coordinates `X`. -/
def typeIIPoly {d : ℕ} (P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (n : ℂ) (k : Fin (d + 1))
    (X : Fin (d + 1) → Fin (d + 1) → ℂ) : ℂ :=
  (∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j, P k i * P k j * X i j) +
    (∑ i : Fin (d + 1), P k i ^ 2) - n

/-- Definitional unfolding of `typeIIPoly`. -/
theorem typeIIPoly_def {d : ℕ} (P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (n : ℂ) :
    typeIIPoly P n = fun k X ↦
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j, P k i * P k j * X i j) +
        (∑ i : Fin (d + 1), P k i ^ 2) - n := by rfl

/-- Evaluation of `typeIIPoly`. -/
@[simp, grind =] theorem typeIIPoly_apply {d : ℕ} (P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (n : ℂ) (k : Fin (d + 1)) (X : Fin (d + 1) → Fin (d + 1) → ℂ) :
    typeIIPoly P n k X =
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j, P k i * P k j * X i j) +
        (∑ i : Fin (d + 1), P k i ^ 2) - n := by rfl

/-- Specialized Type-II polynomial $e_k$ for the 4-class scheme with eigenmatrix
`sympTraceEigenmatrix q m` and order $n = q^{2m} - 1$. -/
noncomputable def schemeTypeIIPoly (q m : ℕ) (k : Fin 5) (X : Fin 5 → Fin 5 → ℂ) : ℂ :=
  typeIIPoly (sympTraceEigenmatrix q m) ((q : ℂ) ^ (2 * m) - 1) k X

/-- Definitional unfolding of `schemeTypeIIPoly`. -/
theorem schemeTypeIIPoly_def (q m : ℕ) :
    schemeTypeIIPoly q m =
      fun k X ↦ typeIIPoly (sympTraceEigenmatrix q m) ((q : ℂ) ^ (2 * m) - 1) k X := by rfl

/-- Evaluation of `schemeTypeIIPoly`. -/
@[simp, grind =] theorem schemeTypeIIPoly_apply (q m : ℕ) (k : Fin 5)
    (X : Fin 5 → Fin 5 → ℂ) :
    schemeTypeIIPoly q m k X =
      typeIIPoly (sympTraceEigenmatrix q m) ((q : ℂ) ^ (2 * m) - 1) k X := by rfl

/-- Index type of the 10 upper-triangular pairs `(i, j)` with `i < j` in `Fin 5`. -/
abbrev PairIdx5 : Type := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- Symmetric lookup into a 10-tuple indexed by `PairIdx5`, returning `2` on the diagonal. -/
def symLookup (x : PairIdx5 → ℂ) (i j : Fin 5) : ℂ :=
  if h : i < j then x ⟨(i, j), h⟩ else if h' : j < i then x ⟨(j, i), h'⟩ else 2

/-- Definitional unfolding of `symLookup`. -/
theorem symLookup_def (x : PairIdx5 → ℂ) :
    symLookup x = fun i j ↦
      if h : i < j then x ⟨(i, j), h⟩ else if h' : j < i then x ⟨(j, i), h'⟩ else 2 := by rfl

/-- Evaluation of `symLookup` on `i < j`. -/
theorem symLookup_of_lt (x : PairIdx5 → ℂ) {i j : Fin 5} (hij : i < j) :
    symLookup x i j = x ⟨(i, j), hij⟩ := by
  rw [symLookup_def]; exact dite_eq_left_of_eq_true (eq_true hij)

/-- Diagonal evaluation of `symLookup`. -/
@[simp, grind =] theorem symLookup_self (x : PairIdx5 → ℂ) (i : Fin 5) :
    symLookup x i i = 2 := by
  rw [symLookup_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl i)),
    dite_eq_right_of_eq_false (eq_false (lt_irrefl i))]

/-- Symmetry of `symLookup`. -/
theorem symLookup_comm (x : PairIdx5 → ℂ) (i j : Fin 5) : symLookup x i j = symLookup x j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : symLookup x i j = x ⟨(i, j), hij⟩ := symLookup_of_lt x hij
    have h2 : symLookup x j i = x ⟨(i, j), hij⟩ := by
      rw [symLookup_def]
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hij.not_gt),
        dite_eq_left_of_eq_true (eq_true hij)]
    exact h1.trans h2.symm
  · rfl
  · have h1 : symLookup x j i = x ⟨(j, i), hji⟩ := symLookup_of_lt x hji
    have h2 : symLookup x i j = x ⟨(j, i), hji⟩ := by
      rw [symLookup_def]
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hji.not_gt),
        dite_eq_left_of_eq_true (eq_true hji)]
    exact h2.trans h1.symm

/-- The 10-tuple of pairwise ratio sums `(w j / w i + w i / w j)_{0 ≤ i < j ≤ 4}`. -/
noncomputable def pairRatioTuple (w : Fin 5 → ℂ) : PairIdx5 → ℂ :=
  fun p ↦ pairRatioSum w p.1.1 p.1.2

/-- Definitional unfolding of `pairRatioTuple`. -/
theorem pairRatioTuple_def (w : Fin 5 → ℂ) :
    pairRatioTuple w = fun p ↦ pairRatioSum w p.1.1 p.1.2 := by rfl

/-- Evaluation of `pairRatioTuple`. -/
@[simp, grind =] theorem pairRatioTuple_apply (w : Fin 5 → ℂ) (p : PairIdx5) :
    pairRatioTuple w p = pairRatioSum w p.1.1 p.1.2 := by rfl

/-- For nowhere-zero `w : Fin 5 → ℂ`, `symLookup (pairRatioTuple w) i j = pairRatioSum w i j`. -/
@[simp] theorem symLookup_pairRatioTuple {w : Fin 5 → ℂ} (hw : ∀ i, w i ≠ 0) (i j : Fin 5) :
    symLookup (pairRatioTuple w) i j = pairRatioSum w i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [symLookup_of_lt _ hij]
  · rw [symLookup_self, pairRatioSum_self (hw _)]
  · rw [symLookup_comm, symLookup_of_lt _ hji, pairRatioTuple_apply, pairRatioSum_comm]

/-- Symmetric coordinate indeterminate $X_{i,j}$ in `MvPolynomial PairIdx5 ℂ`. -/
noncomputable def symVar (i j : Fin 5) : MvPolynomial PairIdx5 ℂ :=
  if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
  else if h' : j < i then MvPolynomial.X ⟨(j, i), h'⟩ else MvPolynomial.C 2

/-- Definitional unfolding of `symVar`. -/
theorem symVar_def (i j : Fin 5) :
    symVar i j =
      if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
      else if h' : j < i then MvPolynomial.X ⟨(j, i), h'⟩ else MvPolynomial.C 2 := by rfl

/-- Evaluation of `symVar` on `i < j`. -/
theorem symVar_of_lt {i j : Fin 5} (hij : i < j) :
    symVar i j = MvPolynomial.X ⟨(i, j), hij⟩ := by
  rw [symVar_def]; exact dite_eq_left_of_eq_true (eq_true hij)

/-- Diagonal evaluation of `symVar`. -/
@[simp, grind =] theorem symVar_self (i : Fin 5) : symVar i i = MvPolynomial.C 2 := by
  rw [symVar_def]
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl i)),
    dite_eq_right_of_eq_false (eq_false (lt_irrefl i))]

/-- Symmetry of `symVar`. -/
theorem symVar_comm (i j : Fin 5) : symVar i j = symVar j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : symVar i j = MvPolynomial.X ⟨(i, j), hij⟩ := symVar_of_lt hij
    have h2 : symVar j i = MvPolynomial.X ⟨(i, j), hij⟩ := by
      rw [symVar_def]
      rw [dite_eq_right_of_eq_false (eq_false hij.not_gt),
        dite_eq_left_of_eq_true (eq_true hij)]
    exact h1.trans h2.symm
  · rfl
  · have h1 : symVar j i = MvPolynomial.X ⟨(j, i), hji⟩ := symVar_of_lt hji
    have h2 : symVar i j = MvPolynomial.X ⟨(j, i), hji⟩ := by
      rw [symVar_def]
      rw [dite_eq_right_of_eq_false (eq_false hji.not_gt),
        dite_eq_left_of_eq_true (eq_true hji)]
    exact h2.trans h1.symm

/-- Evaluation of `symVar i j` at `x` equals `symLookup x i j`. -/
@[simp] theorem eval_symVar (x : PairIdx5 → ℂ) (i j : Fin 5) :
    MvPolynomial.eval x (symVar i j) = symLookup x i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [symVar_of_lt hij, symLookup_of_lt x hij, MvPolynomial.eval_X]
  · rw [symVar_self, symLookup_self, MvPolynomial.eval_C]
  · rw [symVar_comm, symVar_of_lt hji, symLookup_comm, symLookup_of_lt x hji, MvPolynomial.eval_X]

/-- Three-variable ratio polynomial $g(X_{i,j}, X_{j,k}, X_{i,k})$ in `MvPolynomial PairIdx5 ℂ`. -/
noncomputable def triRatioMvPoly (i j k : Fin 5) : MvPolynomial PairIdx5 ℂ :=
  triRatioPoly (symVar i j) (symVar j k) (symVar i k)

/-- Definitional unfolding of `triRatioMvPoly`. -/
theorem triRatioMvPoly_def (i j k : Fin 5) :
    triRatioMvPoly i j k = triRatioPoly (symVar i j) (symVar j k) (symVar i k) := by rfl

/-- Evaluation of `triRatioMvPoly`. -/
@[simp] theorem eval_triRatioMvPoly (x : PairIdx5 → ℂ) (i j k : Fin 5) :
    MvPolynomial.eval x (triRatioMvPoly i j k) =
      triRatioPoly (symLookup x i j) (symLookup x j k) (symLookup x i k) := by
  simp [triRatioMvPoly, triRatioPoly_apply]

/-- Four-point determinant polynomial $h(X_{i,j}, X_{i,k}, X_{i,l}, X_{j,k}, X_{j,l}, X_{k,l})$
in `MvPolynomial PairIdx5 ℂ`. -/
noncomputable def quadRatioMvPoly (i j k l : Fin 5) : MvPolynomial PairIdx5 ℂ :=
  quadRatioPoly (symVar i j) (symVar i k) (symVar i l) (symVar j k) (symVar j l) (symVar k l)

/-- Definitional unfolding of `quadRatioMvPoly`. -/
theorem quadRatioMvPoly_def (i j k l : Fin 5) :
    quadRatioMvPoly i j k l =
      quadRatioPoly (symVar i j) (symVar i k) (symVar i l)
        (symVar j k) (symVar j l) (symVar k l) := by rfl

/-- Evaluation of `quadRatioMvPoly`. -/
@[simp] theorem eval_quadRatioMvPoly (x : PairIdx5 → ℂ) (i j k l : Fin 5) :
    MvPolynomial.eval x (quadRatioMvPoly i j k l) =
      quadRatioPoly (symLookup x i j) (symLookup x i k) (symLookup x i l)
        (symLookup x j k) (symLookup x j l) (symLookup x k l) := by
  simp [quadRatioMvPoly, quadRatioPoly_apply]

/-- Type-II linear polynomial $e_k$ in `MvPolynomial PairIdx5 ℂ` for `sympTraceEigenmatrix q m`. -/
noncomputable def typeIIMvPoly (q m : ℕ) (k : Fin 5) : MvPolynomial PairIdx5 ℂ :=
  (∑ i : Fin 5, ∑ j : Fin 5 with i < j,
    MvPolynomial.C (sympTraceEigenmatrix q m k i * sympTraceEigenmatrix q m k j) * symVar i j) +
    MvPolynomial.C ((∑ i : Fin 5, sympTraceEigenmatrix q m k i ^ 2) - ((q : ℂ) ^ (2 * m) - 1))

/-- Definitional unfolding of `typeIIMvPoly`. -/
theorem typeIIMvPoly_def (q m : ℕ) (k : Fin 5) :
    typeIIMvPoly q m k =
      (∑ i : Fin 5, ∑ j : Fin 5 with i < j,
        MvPolynomial.C (sympTraceEigenmatrix q m k i * sympTraceEigenmatrix q m k j) *
          symVar i j) +
        MvPolynomial.C
          ((∑ i : Fin 5, sympTraceEigenmatrix q m k i ^ 2) - ((q : ℂ) ^ (2 * m) - 1)) := by rfl

/-- Evaluation of `typeIIMvPoly`. -/
@[simp] theorem eval_typeIIMvPoly (x : PairIdx5 → ℂ) (q m : ℕ) (k : Fin 5) :
    MvPolynomial.eval x (typeIIMvPoly q m k) = schemeTypeIIPoly q m k (symLookup x) := by
  simp only [typeIIMvPoly, schemeTypeIIPoly_apply, typeIIPoly_apply, map_add, map_sum, map_mul,
    MvPolynomial.eval_C, eval_symVar]
  ring

/-- Generating set of the ideal $\mathcal{I} \subset \mathbb{C}[X_{0,1}, \dots, X_{3,4}]$. -/
noncomputable def schemeIdealGens (q m : ℕ) : Set (MvPolynomial PairIdx5 ℂ) :=
  {f | (∃ i j k : Fin 5, i < j ∧ j < k ∧ f = triRatioMvPoly i j k) ∨
    (∃ i j k l : Fin 5, i < j ∧ j < k ∧ k < l ∧ f = quadRatioMvPoly i j k l) ∨
    (∃ k : Fin 5, k ≠ 0 ∧ f = typeIIMvPoly q m k)}

/-- Definitional unfolding of `schemeIdealGens`. -/
theorem schemeIdealGens_def (q m : ℕ) :
    schemeIdealGens q m =
      {f | (∃ i j k : Fin 5, i < j ∧ j < k ∧ f = triRatioMvPoly i j k) ∨
        (∃ i j k l : Fin 5, i < j ∧ j < k ∧ k < l ∧ f = quadRatioMvPoly i j k l) ∨
        (∃ k : Fin 5, k ≠ 0 ∧ f = typeIIMvPoly q m k)} := by rfl

/-- The polynomial ideal $\mathcal{I}$ generated by $g$, $h$, and $e_1, \dots, e_4$. -/
noncomputable def schemeIdeal (q m : ℕ) : Ideal (MvPolynomial PairIdx5 ℂ) :=
  Ideal.span (schemeIdealGens q m)

/-- Definitional unfolding of `schemeIdeal`. -/
theorem schemeIdeal_def (q m : ℕ) :
    schemeIdeal q m = Ideal.span (schemeIdealGens q m) := by rfl

/-- The ideal $\mathcal{I}_1 = \langle \mathcal{I}, X_{0,4} - 2 \rangle$. -/
noncomputable def schemeIdealOne (q m : ℕ) : Ideal (MvPolynomial PairIdx5 ℂ) :=
  Ideal.span (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m))

/-- Definitional unfolding of `schemeIdealOne`. -/
theorem schemeIdealOne_def (q m : ℕ) :
    schemeIdealOne q m =
      Ideal.span (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m)) := by rfl

/-- The ideal $\mathcal{I}_2 = \langle \mathcal{I}_1, X_{0,1} - 2 \rangle$. -/
noncomputable def schemeIdealTwo (q m : ℕ) : Ideal (MvPolynomial PairIdx5 ℂ) :=
  Ideal.span (insert (symVar 0 1 - MvPolynomial.C 2)
    (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m)))

/-- Definitional unfolding of `schemeIdealTwo`. -/
theorem schemeIdealTwo_def (q m : ℕ) :
    schemeIdealTwo q m =
      Ideal.span (insert (symVar 0 1 - MvPolynomial.C 2)
        (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m))) := by rfl

/-- Every `triRatioMvPoly i j k` (`i < j < k`) lies in `schemeIdeal q m`. -/
theorem triRatioMvPoly_mem_schemeIdeal (q m : ℕ) {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    triRatioMvPoly i j k ∈ schemeIdeal q m :=
  Ideal.subset_span (Or.inl ⟨i, j, k, hij, hjk, rfl⟩)

/-- Every `quadRatioMvPoly i j k l` (`i < j < k < l`) lies in `schemeIdeal q m`. -/
theorem quadRatioMvPoly_mem_schemeIdeal (q m : ℕ) {i j k l : Fin 5} (hij : i < j)
    (hjk : j < k) (hkl : k < l) : quadRatioMvPoly i j k l ∈ schemeIdeal q m :=
  Ideal.subset_span (Or.inr (Or.inl ⟨i, j, k, l, hij, hjk, hkl, rfl⟩))

/-- Every `typeIIMvPoly q m k` (`k ≠ 0`) lies in `schemeIdeal q m`. -/
theorem typeIIMvPoly_mem_schemeIdeal (q m : ℕ) {k : Fin 5} (hk : k ≠ 0) :
    typeIIMvPoly q m k ∈ schemeIdeal q m :=
  Ideal.subset_span (Or.inr (Or.inr ⟨k, hk, rfl⟩))

/-- The generator `symVar 0 4 - MvPolynomial.C 2` lies in `schemeIdealOne q m`. -/
theorem symVar_04_sub_mem_schemeIdealOne (q m : ℕ) :
    symVar 0 4 - MvPolynomial.C 2 ∈ schemeIdealOne q m :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- The generator `symVar 0 1 - MvPolynomial.C 2` lies in `schemeIdealTwo q m`. -/
theorem symVar_01_sub_mem_schemeIdealTwo (q m : ℕ) :
    symVar 0 1 - MvPolynomial.C 2 ∈ schemeIdealTwo q m :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- Common-zero characterization for `schemeIdeal`. -/
theorem eval_mem_schemeIdeal_iff {q m : ℕ} {x : PairIdx5 → ℂ} :
    (∀ f ∈ schemeIdeal q m, MvPolynomial.eval x f = 0) ↔
      (∀ i j k : Fin 5, i < j → j < k →
        triRatioPoly (symLookup x i j) (symLookup x j k) (symLookup x i k) = 0) ∧
      (∀ i j k l : Fin 5, i < j → j < k → k < l →
        quadRatioPoly (symLookup x i j) (symLookup x i k) (symLookup x i l)
          (symLookup x j k) (symLookup x j l) (symLookup x k l) = 0) ∧
      (∀ k : Fin 5, k ≠ 0 → schemeTypeIIPoly q m k (symLookup x) = 0) := by
  have hker : (∀ f ∈ Ideal.span (schemeIdealGens q m), MvPolynomial.eval x f = 0) ↔
      ∀ f ∈ schemeIdealGens q m, MvPolynomial.eval x f = 0 :=
    ⟨fun h f hf ↦ h f (Ideal.subset_span hf), fun h f hf ↦
      (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval x))).mpr (fun g hg ↦ h g hg) hf⟩
  rw [schemeIdeal, hker]
  simp only [schemeIdealGens, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i j k hij hjk ↦ ?_, fun i j k l hij hjk hkl ↦ ?_, fun k hk ↦ ?_⟩
    · simpa using h _ (Or.inl ⟨i, j, k, hij, hjk, rfl⟩)
    · simpa using h _ (Or.inr (Or.inl ⟨i, j, k, l, hij, hjk, hkl, rfl⟩))
    · simpa using h _ (Or.inr (Or.inr ⟨k, hk, rfl⟩))
  · rintro ⟨hg, hh, he⟩ f (⟨i, j, k, hij, hjk, rfl⟩ |
      ⟨i, j, k, l, hij, hjk, hkl, rfl⟩ | ⟨k, hk, rfl⟩)
    · simpa using hg i j k hij hjk
    · simpa using hh i j k l hij hjk hkl
    · simpa using he k hk

/-- Common-zero characterization for `schemeIdealOne`. -/
theorem eval_mem_schemeIdealOne_iff {q m : ℕ} {x : PairIdx5 → ℂ} :
    (∀ f ∈ schemeIdealOne q m, MvPolynomial.eval x f = 0) ↔
      (∀ f ∈ schemeIdeal q m, MvPolynomial.eval x f = 0) ∧ symLookup x 0 4 = 2 := by
  have hker : (∀ f ∈ Ideal.span (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m)),
      MvPolynomial.eval x f = 0) ↔
      MvPolynomial.eval x (symVar 0 4 - MvPolynomial.C 2) = 0 ∧
        ∀ f ∈ schemeIdealGens q m, MvPolynomial.eval x f = 0 :=
    ⟨fun h ↦ ⟨h _ (Ideal.subset_span (Set.mem_insert _ _)),
        fun f hf ↦ h f (Ideal.subset_span (Set.mem_insert_of_mem _ hf))⟩,
      fun ⟨h0, hs⟩ f hf ↦ (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval x))).mpr
        (by rintro g (rfl | hg); exacts [h0, hs g hg]) hf⟩
  have hker0 : (∀ f ∈ schemeIdeal q m, MvPolynomial.eval x f = 0) ↔
      ∀ f ∈ schemeIdealGens q m, MvPolynomial.eval x f = 0 :=
    ⟨fun h f hf ↦ h f (Ideal.subset_span hf), fun h f hf ↦
      (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval x))).mpr (fun g hg ↦ h g hg) hf⟩
  rw [schemeIdealOne, hker, hker0, and_comm]
  simp [sub_eq_zero]

/-- Common-zero characterization for `schemeIdealTwo`. -/
theorem eval_mem_schemeIdealTwo_iff {q m : ℕ} {x : PairIdx5 → ℂ} :
    (∀ f ∈ schemeIdealTwo q m, MvPolynomial.eval x f = 0) ↔
      (∀ f ∈ schemeIdealOne q m, MvPolynomial.eval x f = 0) ∧ symLookup x 0 1 = 2 := by
  have hker : (∀ f ∈ Ideal.span (insert (symVar 0 1 - MvPolynomial.C 2)
      (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m))),
      MvPolynomial.eval x f = 0) ↔
      MvPolynomial.eval x (symVar 0 1 - MvPolynomial.C 2) = 0 ∧
        ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval x f = 0 :=
    ⟨fun h ↦ ⟨h _ (Ideal.subset_span (Set.mem_insert _ _)),
        fun f hf ↦ h f (Ideal.span_mono (Set.subset_insert _ _) hf)⟩,
      fun ⟨h0, hs⟩ f hf ↦ (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval x))).mpr
        (by rintro g (rfl | hg); exacts [h0, hs _ (Ideal.subset_span hg)]) hf⟩
  rw [schemeIdealTwo, hker, and_comm]
  simp [sub_eq_zero]

/-- Containment `schemeIdeal q m ≤ schemeIdealOne q m`. -/
theorem schemeIdeal_le_schemeIdealOne (q m : ℕ) : schemeIdeal q m ≤ schemeIdealOne q m :=
  Ideal.span_mono (Set.subset_insert _ _)

/-- Containment `schemeIdealOne q m ≤ schemeIdealTwo q m`. -/
theorem schemeIdealOne_le_schemeIdealTwo (q m : ℕ) :
    schemeIdealOne q m ≤ schemeIdealTwo q m :=
  Ideal.span_mono (Set.subset_insert _ _)

end PolynomialIdeals

/-! ### Section 2: Closed-Form Case Parameters -/

section Parameters

/-- The Case (ii) value of $a_{0,1}$. -/
noncomputable def paramA01 (q m : ℕ) : ℂ :=
  2 * ((q : ℂ) ^ (4 * m - 2) - ((q : ℂ) + 2) * (q : ℂ) ^ (2 * m - 1) + 2) /
    (((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2) * (q : ℂ) ^ (2 * m - 1))

/-- Definitional unfolding of `paramA01`. -/
theorem paramA01_def (q m : ℕ) :
    paramA01 q m =
      2 * ((q : ℂ) ^ (4 * m - 2) - ((q : ℂ) + 2) * (q : ℂ) ^ (2 * m - 1) + 2) /
        (((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2) * (q : ℂ) ^ (2 * m - 1)) := by rfl

/-- The Case (ii) value of $a_{0,2}$. -/
noncomputable def paramA02 (q m : ℕ) : ℂ :=
  -(2 * ((q : ℂ) ^ (2 * m) - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2)) /
    ((q : ℂ) * ((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2))

/-- Definitional unfolding of `paramA02`. -/
theorem paramA02_def (q m : ℕ) :
    paramA02 q m =
      -(2 * ((q : ℂ) ^ (2 * m) - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2)) /
        ((q : ℂ) * ((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2)) := by rfl

/-- The universal value $a_{1,2} = -\frac{2(q^{2m} - 2)}{q^{2m}}$. -/
noncomputable def paramA12 (q m : ℕ) : ℂ :=
  -(2 * ((q : ℂ) ^ (2 * m) - 2)) / (q : ℂ) ^ (2 * m)

/-- Definitional unfolding of `paramA12`. -/
theorem paramA12_def (q m : ℕ) :
    paramA12 q m = -(2 * ((q : ℂ) ^ (2 * m) - 2)) / (q : ℂ) ^ (2 * m) := by rfl

/-- The Case (ii) formula for $w_2$ in terms of $w_1$. -/
noncomputable def paramW2 (q m : ℕ) (w₁ : ℂ) : ℂ :=
  -(((q : ℂ) - 1) * (q : ℂ) ^ (2 * m - 1) * w₁ + (q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2) /
    (((q : ℂ) ^ (2 * m - 1) - 1) * (q : ℂ))

/-- Definitional unfolding of `paramW2`. -/
theorem paramW2_def (q m : ℕ) (w₁ : ℂ) :
    paramW2 q m w₁ =
      -(((q : ℂ) - 1) * (q : ℂ) ^ (2 * m - 1) * w₁ + (q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2) /
        (((q : ℂ) ^ (2 * m - 1) - 1) * (q : ℂ)) := by rfl

/-- The ideal $\mathcal{I}_3 = \langle \mathcal{I}_1, X_{0,1} - a_{0,1} \rangle$. -/
noncomputable def schemeIdealThree (q m : ℕ) : Ideal (MvPolynomial PairIdx5 ℂ) :=
  Ideal.span (insert (symVar 0 1 - MvPolynomial.C (paramA01 q m))
    (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m)))

/-- Definitional unfolding of `schemeIdealThree`. -/
theorem schemeIdealThree_def (q m : ℕ) :
    schemeIdealThree q m =
      Ideal.span (insert (symVar 0 1 - MvPolynomial.C (paramA01 q m))
        (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m))) := by rfl

/-- The ideal $\mathcal{I}_4 = \langle \mathcal{I}_3, p_1(X_{0,2}) \rangle$. -/
noncomputable def schemeIdealFour (q m : ℕ) : Ideal (MvPolynomial PairIdx5 ℂ) :=
  Ideal.span (insert
    (MvPolynomial.C ((q : ℂ) * ((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2)) * symVar 0 2 +
      MvPolynomial.C (2 * ((q : ℂ) ^ (2 * m) - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2)))
    (insert (symVar 0 1 - MvPolynomial.C (paramA01 q m))
      (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m))))

/-- Definitional unfolding of `schemeIdealFour`. -/
theorem schemeIdealFour_def (q m : ℕ) :
    schemeIdealFour q m =
      Ideal.span (insert
        (MvPolynomial.C ((q : ℂ) * ((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2)) * symVar 0 2 +
          MvPolynomial.C (2 * ((q : ℂ) ^ (2 * m) - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2)))
        (insert (symVar 0 1 - MvPolynomial.C (paramA01 q m))
          (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m)))) := by rfl

/-- The generator `symVar 0 1 - MvPolynomial.C (paramA01 q m)` lies in
`schemeIdealThree q m`. -/
theorem symVar_01_sub_paramA01_mem_schemeIdealThree (q m : ℕ) :
    symVar 0 1 - MvPolynomial.C (paramA01 q m) ∈ schemeIdealThree q m :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- The defining linear polynomial of $a_{0,2}$ lies in `schemeIdealFour q m`. -/
theorem paramA02_poly_mem_schemeIdealFour (q m : ℕ) :
    MvPolynomial.C ((q : ℂ) * ((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2)) * symVar 0 2 +
      MvPolynomial.C (2 * ((q : ℂ) ^ (2 * m) - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2)) ∈
        schemeIdealFour q m :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- Containment `schemeIdealOne q m ≤ schemeIdealThree q m`. -/
theorem schemeIdealOne_le_schemeIdealThree (q m : ℕ) :
    schemeIdealOne q m ≤ schemeIdealThree q m :=
  Ideal.span_mono (Set.subset_insert _ _)

/-- Containment `schemeIdealThree q m ≤ schemeIdealFour q m`. -/
theorem schemeIdealThree_le_schemeIdealFour (q m : ℕ) :
    schemeIdealThree q m ≤ schemeIdealFour q m :=
  Ideal.span_mono (Set.subset_insert _ _)

/-- Common-zero characterization for `schemeIdealThree`. -/
theorem eval_mem_schemeIdealThree_iff {q m : ℕ} {x : PairIdx5 → ℂ} :
    (∀ f ∈ schemeIdealThree q m, MvPolynomial.eval x f = 0) ↔
      (∀ f ∈ schemeIdealOne q m, MvPolynomial.eval x f = 0) ∧
        symLookup x 0 1 = paramA01 q m := by
  have hker : (∀ f ∈ Ideal.span (insert (symVar 0 1 - MvPolynomial.C (paramA01 q m))
      (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m))),
      MvPolynomial.eval x f = 0) ↔
      MvPolynomial.eval x (symVar 0 1 - MvPolynomial.C (paramA01 q m)) = 0 ∧
        ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval x f = 0 :=
    ⟨fun h ↦ ⟨h _ (Ideal.subset_span (Set.mem_insert _ _)),
        fun f hf ↦ h f (Ideal.span_mono (Set.subset_insert _ _) hf)⟩,
      fun ⟨h0, hs⟩ f hf ↦ (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval x))).mpr
        (by rintro g (rfl | hg); exacts [h0, hs _ (Ideal.subset_span hg)]) hf⟩
  rw [schemeIdealThree, hker, and_comm]
  simp [sub_eq_zero]

/-- Common-zero characterization for `schemeIdealFour`. -/
theorem eval_mem_schemeIdealFour_iff {q m : ℕ} {x : PairIdx5 → ℂ} :
    (∀ f ∈ schemeIdealFour q m, MvPolynomial.eval x f = 0) ↔
      (∀ f ∈ schemeIdealThree q m, MvPolynomial.eval x f = 0) ∧
        ((q : ℂ) * ((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2)) * symLookup x 0 2 +
          2 * ((q : ℂ) ^ (2 * m) - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2) = 0 := by
  let p := MvPolynomial.C ((q : ℂ) * ((q : ℂ) ^ (2 * m - 1) + (q : ℂ) - 2)) * symVar 0 2 +
    MvPolynomial.C (2 * ((q : ℂ) ^ (2 * m) - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2))
  have hker : (∀ f ∈ Ideal.span (insert p
      (insert (symVar 0 1 - MvPolynomial.C (paramA01 q m))
        (insert (symVar 0 4 - MvPolynomial.C 2) (schemeIdealGens q m)))),
      MvPolynomial.eval x f = 0) ↔
      MvPolynomial.eval x p = 0 ∧ ∀ f ∈ schemeIdealThree q m, MvPolynomial.eval x f = 0 :=
    ⟨fun h ↦ ⟨h _ (Ideal.subset_span (Set.mem_insert _ _)),
        fun f hf ↦ h f (Ideal.span_mono (Set.subset_insert _ _) hf)⟩,
      fun ⟨h0, hs⟩ f hf ↦ (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval x))).mpr
        (by rintro g (rfl | hg); exacts [h0, hs _ (Ideal.subset_span hg)]) hf⟩
  rw [schemeIdealFour]
  change (∀ f ∈ Ideal.span (insert p _), MvPolynomial.eval x f = 0) ↔ _
  rw [hker, and_comm]
  simp [p]

/-- Bounds on $s = q^{2m - 2}$ and real expressions for $q \ge 4, m \ge 2$. -/
theorem pow_two_mul_sub_two_ge {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) :
    16 ≤ (q : ℝ) ^ (2 * m - 2) := by
  have h1 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  calc (16 : ℝ) = 4 ^ 2 := by norm_num
    _ ≤ (q : ℝ) ^ 2 := by nlinarith
    _ ≤ (q : ℝ) ^ (2 * m - 2) := pow_le_pow_right₀ (by linarith) (by omega)

/-- For $q \ge 4$ and $m \ge 2$, the real parameter $a_{0,1}$ lies in $(0, 2)$. -/
theorem paramA01_re_bounds {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) :
    (paramA01 q m).im = 0 ∧ 0 < (paramA01 q m).re ∧ (paramA01 q m).re < 2 := by
  let qr : ℝ := (q : ℝ)
  let sr : ℝ := qr ^ (2 * m - 2)
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs16 : (16 : ℝ) ≤ (q : ℝ) ^ (2 * m - 2) := pow_two_mul_sub_two_ge hq hm
  have hqsr : 60 ≤ qr * (sr - 1) := by nlinarith [hq4, hs16]
  have hqsr2 : 64 ≤ qr * sr := by nlinarith [hq4, hs16]
  have h2m1 : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * ((q : ℂ) ^ (2 * m - 2)) := by
    rw [← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have h4m2 : (q : ℂ) ^ (4 * m - 2) = ((q : ℂ) ^ (2 * m - 1)) ^ 2 := by
    rw [← pow_mul, show (2 * m - 1) * 2 = 4 * m - 2 by omega]
  have hreal : paramA01 q m =
      (((2 * ((qr * sr) ^ 2 - (qr + 2) * (qr * sr) + 2)) /
        ((qr * sr + qr - 2) * (qr * sr)) : ℝ) : ℂ) := by
    rw [paramA01_def, h4m2, h2m1]
    simp only [qr, sr, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  have hnum : 0 < (qr * sr) ^ 2 - (qr + 2) * (qr * sr) + 2 := by
    rw [show (qr * sr) ^ 2 - (qr + 2) * (qr * sr) + 2 =
      (qr * sr) * (qr * (sr - 1) - 2) + 2 by ring]
    nlinarith
  have hden : 0 < (qr * sr + qr - 2) * (qr * sr) := by nlinarith
  refine ⟨rfl, div_pos (by linarith) hden, ?_⟩
  rw [div_lt_iff₀ hden]
  nlinarith [hq4, hqsr2]

/-- For $q \ge 4$ and $m \ge 2$, `paramA12 q m` is real and lies in `(-2, 0)`. -/
theorem paramA12_re_bounds {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) :
    (paramA12 q m).im = 0 ∧ -2 < (paramA12 q m).re ∧ (paramA12 q m).re < 0 := by
  let qr : ℝ := (q : ℝ)
  let sr : ℝ := qr ^ (2 * m - 2)
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs16 : (16 : ℝ) ≤ (q : ℝ) ^ (2 * m - 2) := pow_two_mul_sub_two_ge hq hm
  have h2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * m - 2)) := by
    rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  have hreal : paramA12 q m = (((-(2 * (qr ^ 2 * sr - 2)) / (qr ^ 2 * sr) : ℝ) : ℂ)) := by
    rw [paramA12_def, h2m]
    simp only [qr, sr, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  have hq2s : 256 ≤ qr ^ 2 * sr := by nlinarith [hq4, hs16]
  have hden : 0 < qr ^ 2 * sr := by linarith
  refine ⟨rfl, ?_, div_neg_of_neg_of_pos (by linarith) hden⟩
  rw [lt_div_iff₀ hden]; linarith

end Parameters

/-! ### Section 3: Rational Intersection Numbers and Scheme Reconstruction -/

section RationalIntersection

/-- Rational intersection numbers $p_{i,j}^k \in \mathbb{C}$ (entry `(j, k)` of $B_i$, with
repaired $B_1[4, 2] = (q - 2) / 2$). -/
noncomputable def sympTraceIntRational (q m : ℕ) (i j k : Fin 5) : ℂ :=
  let qc : ℂ := q
  let a : ℂ := qc ^ (2 * m - 2)
  let b : ℂ := qc ^ (2 * m - 1)
  let c : ℂ := qc ^ (2 * m)
  match i with
  | 0 => if j = k then 1 else 0
  | 1 => ![ ![0, 1, 0, 0, 0],
    ![(qc - 2) * b / 2, (qc - 2) ^ 2 * a / 4, (qc - 2) ^ 2 * a / 4,
      (qc - 2) ^ 2 * a / 4, (qc - 4) * b / 4],
    ![0, (qc - 2) * b / 4, (qc - 2) * b / 4, (qc - 2) * b / 4, c / 4],
    ![0, (qc - 2) * (a - 1) / 2, (qc - 2) * (a - 1) / 2, (qc - 2) * a / 2, 0],
    ![0, (qc - 4) / 2, (qc - 2) / 2, 0, 0] ] j k
  | 2 => ![ ![0, 0, 1, 0, 0],
    ![0, (qc - 2) * b / 4, (qc - 2) * b / 4, (qc - 2) * b / 4, c / 4],
    ![c / 2, c / 4, c / 4, c / 4, c / 4],
    ![0, qc * (a - 1) / 2, qc * (a - 1) / 2, b / 2, 0],
    ![0, qc / 2, (qc - 2) / 2, 0, 0] ] j k
  | 3 => ![ ![0, 0, 0, 1, 0],
    ![0, (qc - 2) * (a - 1) / 2, (qc - 2) * (a - 1) / 2, (qc - 2) * a / 2, 0],
    ![0, qc * (a - 1) / 2, qc * (a - 1) / 2, b / 2, 0],
    ![qc * (a - 1), a - 1, a - 1, a - 2 * qc + 1, qc * (a - 1)],
    ![0, 0, 0, qc - 2, 0] ] j k
  | 4 => ![ ![0, 0, 0, 0, 1],
    ![0, (qc - 4) / 2, (qc - 2) / 2, 0, 0],
    ![0, qc / 2, (qc - 2) / 2, 0, 0],
    ![0, 0, 0, qc - 2, 0],
    ![qc - 2, 0, 0, 0, qc - 3] ] j k

/-- Definitional unfolding of `sympTraceIntRational`. -/
theorem sympTraceIntRational_def (q m : ℕ) (i j k : Fin 5) :
    sympTraceIntRational q m i j k =
      let qc : ℂ := q
      let a : ℂ := qc ^ (2 * m - 2)
      let b : ℂ := qc ^ (2 * m - 1)
      let c : ℂ := qc ^ (2 * m)
      match i with
      | 0 => if j = k then 1 else 0
      | 1 => ![ ![0, 1, 0, 0, 0],
        ![(qc - 2) * b / 2, (qc - 2) ^ 2 * a / 4, (qc - 2) ^ 2 * a / 4,
          (qc - 2) ^ 2 * a / 4, (qc - 4) * b / 4],
        ![0, (qc - 2) * b / 4, (qc - 2) * b / 4, (qc - 2) * b / 4, c / 4],
        ![0, (qc - 2) * (a - 1) / 2, (qc - 2) * (a - 1) / 2, (qc - 2) * a / 2, 0],
        ![0, (qc - 4) / 2, (qc - 2) / 2, 0, 0] ] j k
      | 2 => ![ ![0, 0, 1, 0, 0],
        ![0, (qc - 2) * b / 4, (qc - 2) * b / 4, (qc - 2) * b / 4, c / 4],
        ![c / 2, c / 4, c / 4, c / 4, c / 4],
        ![0, qc * (a - 1) / 2, qc * (a - 1) / 2, b / 2, 0],
        ![0, qc / 2, (qc - 2) / 2, 0, 0] ] j k
      | 3 => ![ ![0, 0, 0, 1, 0],
        ![0, (qc - 2) * (a - 1) / 2, (qc - 2) * (a - 1) / 2, (qc - 2) * a / 2, 0],
        ![0, qc * (a - 1) / 2, qc * (a - 1) / 2, b / 2, 0],
        ![qc * (a - 1), a - 1, a - 1, a - 2 * qc + 1, qc * (a - 1)],
        ![0, 0, 0, qc - 2, 0] ] j k
      | 4 => ![ ![0, 0, 0, 0, 1],
        ![0, (qc - 4) / 2, (qc - 2) / 2, 0, 0],
        ![0, qc / 2, (qc - 2) / 2, 0, 0],
        ![0, 0, 0, qc - 2, 0],
        ![qc - 2, 0, 0, 0, qc - 3] ] j k := by rfl

/-- Entrywise evaluation of `sympTraceIntRational` rewritten in terms of $q$ and
$s = q^{2m - 2}$ when $m \ge 2$. -/
theorem sympTraceIntRational_eq_s {q m : ℕ} (hm : 2 ≤ m) (i j k : Fin 5) :
    let qc : ℂ := q
    let a : ℂ := qc ^ (2 * m - 2)
    sympTraceIntRational q m i j k =
      match i with
      | 0 => if j = k then 1 else 0
      | 1 => ![ ![0, 1, 0, 0, 0],
        ![(qc - 2) * (qc * a) / 2, (qc - 2) ^ 2 * a / 4, (qc - 2) ^ 2 * a / 4,
          (qc - 2) ^ 2 * a / 4, (qc - 4) * (qc * a) / 4],
        ![0, (qc - 2) * (qc * a) / 4, (qc - 2) * (qc * a) / 4,
          (qc - 2) * (qc * a) / 4, qc ^ 2 * a / 4],
        ![0, (qc - 2) * (a - 1) / 2, (qc - 2) * (a - 1) / 2, (qc - 2) * a / 2, 0],
        ![0, (qc - 4) / 2, (qc - 2) / 2, 0, 0] ] j k
      | 2 => ![ ![0, 0, 1, 0, 0],
        ![0, (qc - 2) * (qc * a) / 4, (qc - 2) * (qc * a) / 4,
          (qc - 2) * (qc * a) / 4, qc ^ 2 * a / 4],
        ![qc ^ 2 * a / 2, qc ^ 2 * a / 4, qc ^ 2 * a / 4, qc ^ 2 * a / 4, qc ^ 2 * a / 4],
        ![0, qc * (a - 1) / 2, qc * (a - 1) / 2, qc * a / 2, 0],
        ![0, qc / 2, (qc - 2) / 2, 0, 0] ] j k
      | 3 => ![ ![0, 0, 0, 1, 0],
        ![0, (qc - 2) * (a - 1) / 2, (qc - 2) * (a - 1) / 2, (qc - 2) * a / 2, 0],
        ![0, qc * (a - 1) / 2, qc * (a - 1) / 2, qc * a / 2, 0],
        ![qc * (a - 1), a - 1, a - 1, a - 2 * qc + 1, qc * (a - 1)],
        ![0, 0, 0, qc - 2, 0] ] j k
      | 4 => ![ ![0, 0, 0, 0, 1],
        ![0, (qc - 4) / 2, (qc - 2) / 2, 0, 0],
        ![0, qc / 2, (qc - 2) / 2, 0, 0],
        ![0, 0, 0, qc - 2, 0],
        ![qc - 2, 0, 0, 0, qc - 3] ] j k := by
  have hb : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have hc : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sympTraceIntRational, hb, hc]

private lemma fin5_cases' (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

/-- Symmetry $p_{i,j}^k = p_{j,i}^k$ of `sympTraceIntRational`. -/
theorem sympTraceIntRational_comm (q m : ℕ) (i j k : Fin 5) :
    sympTraceIntRational q m i j k = sympTraceIntRational q m j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Universal eigenmatrix identity $P L_i = \mathrm{diag}(P_{\cdot, i}) P$ over $\mathbb{C}$ for
`sympTraceEigenmatrix q m` and `sympTraceIntRational q m`, valid for all `q` and `m ≥ 2`. -/
theorem sympTraceEigenmatrix_mul_sympTraceIntRational {q m : ℕ} (hm : 2 ≤ m) (i k s : Fin 5) :
    ∑ r : Fin 5, sympTraceEigenmatrix q m k r * sympTraceIntRational q m i s r =
      sympTraceEigenmatrix q m k i * sympTraceEigenmatrix q m k s := by
  let r : ℂ := (q : ℂ) ^ (m - 1)
  have ha : (q : ℂ) ^ (2 * m - 2) = r ^ 2 := by
    dsimp [r]; rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
  have hb : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * r ^ 2 := by
    rw [← ha, ← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have hc : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * r ^ 2 := by
    rw [← ha, ← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  have hrm : (q : ℂ) ^ m = (q : ℂ) * r := by
    dsimp [r]; rw [← pow_succ', show m - 1 + 1 = m by omega]
  rcases fin5_cases' i with rfl | rfl | rfl | rfl | rfl
  · rcases fin5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases' s with rfl | rfl | rfl | rfl | rfl <;>
      simp [sympTraceIntRational, sympTraceEigenmatrix_apply]
  all_goals
    rcases fin5_cases' k with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases' s with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_five, sympTraceEigenmatrix_apply, sympTraceIntRational,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ha, hb, hc, hrm] <;> ring

/-- For any symmetric association scheme realizing `sympTraceEigenmatrix q m`,
`∑ i, sympTraceEigenmatrix q m 0 i = (q : ℂ) ^ (2 * m) - 1`. -/
theorem sum_valency_sympTrace {q m : ℕ} (hm : 2 ≤ m) :
    ∑ i : Fin 5, sympTraceEigenmatrix q m 0 i = (q : ℂ) ^ (2 * m) - 1 := by
  have hb : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have hc : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  simp only [Fin.sum_univ_five, sympTraceEigenmatrix_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hb, hc]
  ring

/-- Vertex count $|X| = q^{2m} - 1$ for any symmetric association scheme with first eigenmatrix
`sympTraceEigenmatrix q m` ($q \ge 4$, $m \ge 2$). -/
theorem card_eq_of_firstEigenmatrix {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} {E : Fin 5 → Matrix X X ℂ}
    (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) :
    (Fintype.card X : ℂ) = (q : ℂ) ^ (2 * m) - 1 ∧ Fintype.card X = q ^ (2 * m) - 1 := by
  have h1 : (Fintype.card X : ℂ) = (q : ℂ) ^ (2 * m) - 1 := by
    calc (Fintype.card X : ℂ) = ∑ i : Fin 5, (valency A i : ℂ) := by
          norm_cast; exact hS.isAssociationScheme.sum_valency.symm
      _ = ∑ i : Fin 5, firstEigenmatrix A E 0 i :=
          Finset.sum_congr rfl fun i _ ↦ (hE.firstEigenmatrix_j₀ i).symm
      _ = ∑ i : Fin 5, sympTraceEigenmatrix q m 0 i := by rw [hP]
      _ = (q : ℂ) ^ (2 * m) - 1 := sum_valency_sympTrace hm
  refine ⟨h1, ?_⟩
  have hle : 1 ≤ q ^ (2 * m) ∨ q = 0 := by
    rcases eq_or_ne q 0 with rfl | hq0; · right; rfl
    left; exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0)
  rcases hle with h1le | rfl
  · refine Nat.cast_injective (R := ℂ) ?_
    rw [h1, Nat.cast_sub h1le, Nat.cast_pow]
    norm_num
  · simp only [Nat.cast_zero, zero_pow (show 2 * m ≠ 0 by omega), zero_sub] at h1
    have hre := congr_arg Complex.re h1
    have hnn : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    linarith

/-- Valencies $(k_i : \mathbb{C}) = P_{0,i}$ under
`firstEigenmatrix A E = sympTraceEigenmatrix q m`. -/
theorem valency_eq_of_firstEigenmatrix {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} {E : Fin 5 → Matrix X X ℂ}
    (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) (i : Fin 5) :
    (valency A i : ℂ) = sympTraceEigenmatrix q m 0 i := by
  rw [← hE.firstEigenmatrix_j₀ i, hP]

/-- Exact reconstruction $(p_{i,j}^k : \mathbb{C}) = \mathrm{sympTraceIntRational}\,q\,m\,i\,j\,k$
for any 4-class symmetric association scheme realizing `sympTraceEigenmatrix q m` ($q \ge 4$,
$m \ge 2$). -/
theorem intersectionNumber_eq_sympTraceIntRational {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} {E : Fin 5 → Matrix X X ℂ}
    (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m)
    (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) (i j k : Fin 5) :
    (intersectionNumber A i j k : ℂ) = sympTraceIntRational q m i j k := by
  let P := firstEigenmatrix A E
  let Q := secondEigenmatrix A E
  let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun r s ↦ sympTraceIntRational q m i s r
  have hPM : P * M = Matrix.diagonal (fun l ↦ P l i) * P := by
    ext l s
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [P, M, Matrix.of_apply, hP]
    exact sympTraceEigenmatrix_mul_sympTraceIntRational hm i l s
  have hPL : P * intersectionMatrix A i = P * M := by
    rw [hE.firstEigenmatrix_mul_intersectionMatrix i, hPM]
  have hQP : Q * P = (Fintype.card X : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) :=
    hE.secondEigenmatrix_mul_firstEigenmatrix
  have hQL : (Fintype.card X : ℂ) • intersectionMatrix A i = (Fintype.card X : ℂ) • M := by
    calc (Fintype.card X : ℂ) • intersectionMatrix A i
        = (Q * P) * intersectionMatrix A i := by rw [hQP, Matrix.smul_mul, Matrix.one_mul]
      _ = Q * (P * intersectionMatrix A i) := Matrix.mul_assoc _ _ _
      _ = Q * (P * M) := by rw [hPL]
      _ = (Q * P) * M := (Matrix.mul_assoc _ _ _).symm
      _ = (Fintype.card X : ℂ) • M := by rw [hQP, Matrix.smul_mul, Matrix.one_mul]
  have hcard : Fintype.card X = q ^ (2 * m) - 1 :=
    (card_eq_of_firstEigenmatrix hS hE hm hP).2
  have hpow : 16 ≤ q ^ (2 * m) := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      _ ≤ q ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLM := smul_right_injective (Matrix (Fin 5) (Fin 5) ℂ) hcard_ne hQL
  have hkj := congr_fun (congr_fun hLM k) j
  simpa [M, intersectionMatrix_apply] using hkj

/-- Fiber cardinality formula for $z$ with $A_i x z = 1$ and $A_j z y = 1$ when $A_k x y = 1$. -/
theorem card_filter_eq_sympTraceIntRational {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} {E : Fin 5 → Matrix X X ℂ}
    (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m)
    (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {i j k : Fin 5} {x y : X} (hk : A k x y = 1)
    [DecidablePred fun z : X ↦ A i x z = 1 ∧ A j z y = 1] :
    ((Finset.univ.filter fun z : X ↦ A i x z = 1 ∧ A j z y = 1).card : ℂ) =
      sympTraceIntRational q m i j k := by
  rw [hS.isAssociationScheme.card_filter_eq_intersectionNumber hk,
    intersectionNumber_eq_sympTraceIntRational hS hE hq hm hP i j k]

end RationalIntersection

end Papers.arxiv_1612_00926
