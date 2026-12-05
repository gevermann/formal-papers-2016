module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import PaperLib.Analysis.Complex.LogTaylorSleeve
public import PaperLib.LinearAlgebra.Permanent.Hafnian
public import PaperLib.LinearAlgebra.Permanent.Multidimensional

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# All-Ones Carriers, Block Hafnian Reduction, and Affine Interpolation Polynomials

This module defines the all-ones complex matrix carrier, proves Barvinok's Section 2.1
block-matrix reduction of `Matrix.permanent` to `Matrix.hafnian`, and develops the univariate
affine-line interpolation polynomials `permInterpPoly`, `hafInterpPoly`, and
`multipermInterpPoly` with evaluation, degree, and real-coefficient APIs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1601_07518.allOnesMatrix`, `Papers.arxiv_1601_07518.allOnesMatrix_permanent`,
  `Papers.arxiv_1601_07518.allOnesMatrix_hafnian`: all-ones matrices with exact permanent and
  hafnian evaluations (reusing `Hypermatrix.allOnesTensor` for multidimensional tensors).
* `Papers.arxiv_1601_07518.hafnian_fromBlocks_zero_transpose`,
  `Papers.arxiv_1601_07518.hafnian_fromBlocks_zero_transpose_fin`: Section 2.1 block-matrix
  identity `haf [[0, A], [Aᵀ, 0]] = per A`.
* `Papers.arxiv_1601_07518.permInterpPoly`, `Papers.arxiv_1601_07518.hafInterpPoly`,
  `Papers.arxiv_1601_07518.multipermInterpPoly`: univariate affine-line interpolation
  polynomials with evaluation, degree, and real-coefficient APIs, plus
  `Papers.arxiv_1601_07518.im_coeff_sleevePoly_eq_zero`.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
* Section 2.1: `hafnian_fromBlocks_zero_transpose`, `hafnian_fromBlocks_zero_transpose_fin`.
* Sections 7.2–7.5: `permInterpPoly`, `hafInterpPoly`, `multipermInterpPoly`.
* Lemma 8.1: `im_coeff_sleevePoly_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1601_07518

open scoped Matrix Nat

/-! ### 1. All-Ones Matrix Carrier -/

section AllOnes

/-- The `n × n` all-ones complex matrix `J_n`. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnesMatrix`. -/
theorem allOnesMatrix_def (n : ℕ) : allOnesMatrix n = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp, grind =] theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) : allOnesMatrix n i j = 1 := rfl

/-- `allOnesMatrix n` is symmetric. -/
theorem allOnesMatrix_isSymm (n : ℕ) : (allOnesMatrix n).IsSymm := by ext i j; simp

/-- The permanent of `allOnesMatrix n` equals `n!`. -/
@[simp] theorem allOnesMatrix_permanent (n : ℕ) :
    (allOnesMatrix n).permanent = (n.factorial : ℂ) := by
  simp [Matrix.permanent, Fintype.card_perm]

/-- The hafnian of `allOnesMatrix (2 * n)` equals `(2 * n - 1)‼`. -/
@[simp] theorem allOnesMatrix_hafnian (n : ℕ) :
    (allOnesMatrix (2 * n)).hafnian = (((2 * n - 1)‼ : ℕ) : ℂ) :=
  Matrix.hafnian_allOnes_eq_doubleFactorial n

end AllOnes

/-! ### 2. Block-Matrix Reduction from Permanents to Hafnians -/

section BlockHafnian

private def bipartiteMatching {α : Type*}
    (σ : Equiv.Perm α) : TauCeti.PerfectMatching (α ⊕ α) :=
  let f : Equiv.Perm (α ⊕ α) :=
    { toFun := Sum.elim (fun i ↦ Sum.inr (σ.symm i)) (fun j ↦ Sum.inl (σ j))
      invFun := Sum.elim (fun i ↦ Sum.inr (σ.symm i)) (fun j ↦ Sum.inl (σ j))
      left_inv := fun x ↦ by rcases x with i | j <;> simp
      right_inv := fun x ↦ by rcases x with i | j <;> simp }
  TauCeti.PerfectMatching.mk f
    (fun x ↦ by rcases x with i | j <;> simp [f])
    (fun x ↦ by rcases x with i | j <;> simp [f])

private theorem bipartiteMatching_val_inl {α : Type*}
    (σ : Equiv.Perm α) (i : α) :
    (bipartiteMatching σ).val (Sum.inl i) = Sum.inr (σ.symm i) := by
  simp [bipartiteMatching]

private theorem bipartiteMatching_val_inr {α : Type*}
    (σ : Equiv.Perm α) (j : α) :
    (bipartiteMatching σ).val (Sum.inr j) = Sum.inl (σ j) := by
  simp [bipartiteMatching]

private theorem matchingPairs_bipartiteMatching {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Matrix.matchingPairs (bipartiteMatching σ) =
      Finset.univ.image (fun j : α ↦ s(Sum.inr j, Sum.inl (σ j))) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [Matrix.mk_mem_matchingPairs_iff, Finset.mem_image]
    constructor
    · intro h
      rcases x with i | j
      · rw [bipartiteMatching_val_inl] at h
        refine ⟨σ.symm i, Finset.mem_univ _, ?_⟩
        rw [← h, Equiv.apply_symm_apply, Sym2.eq_swap]
      · rw [bipartiteMatching_val_inr] at h
        exact ⟨j, Finset.mem_univ _, by rw [h]⟩
    · rintro ⟨j, _, hj⟩
      rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact bipartiteMatching_val_inr σ j
      · simp [bipartiteMatching_val_inl]

/-- Block-matrix reduction of the permanent to the hafnian (Section 2.1):
`haf [[0, A], [Aᵀ, 0]] = per A`. -/
theorem hafnian_fromBlocks_zero_transpose {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (A : Matrix α α R) :
    (Matrix.fromBlocks (0 : Matrix α α R) A Aᵀ (0 : Matrix α α R)).hafnian = A.permanent := by
  classical
  let W : Matrix (α ⊕ α) (α ⊕ α) R := Matrix.fromBlocks 0 A Aᵀ 0
  have hW : W.IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_transpose]
  let isBip : TauCeti.PerfectMatching (α ⊕ α) → Prop :=
    fun ν ↦ ∀ i : α, (ν.val (Sum.inl i)).isRight
  rw [Matrix.hafnian_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ isBip]
  have hzero :
      ∑ ν ∈ Finset.univ.filter (fun ν ↦ ¬isBip ν),
        ∏ e ∈ Matrix.matchingPairs ν, Matrix.hafnianPairWeight W e = 0 := by
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hnot : ¬∀ i : α, (ν.val (Sum.inl i)).isRight := (Finset.mem_filter.mp hν).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    cases hval : ν.val (Sum.inl i) with
    | inr j => simp [hval] at hi
    | inl i' =>
      refine Finset.prod_eq_zero (Matrix.mk_mem_matchingPairs_iff.mpr hval) ?_
      rw [Matrix.hafnianPairWeight_symm_apply hW]
      simp [W]
  rw [hzero, add_zero, Matrix.permanent]
  symm
  refine Finset.sum_bij (fun σ _ ↦ bipartiteMatching σ) ?_ ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    rw [bipartiteMatching_val_inl]
    exact rfl
  · intro σ₁ _ σ₂ _ hEq
    ext j
    have hj := congrArg (fun ν : TauCeti.PerfectMatching (α ⊕ α) ↦ ν.val (Sum.inr j)) hEq
    rw [bipartiteMatching_val_inr, bipartiteMatching_val_inr] at hj
    exact Sum.inl.inj hj
  · intro ν hν
    have hbip : ∀ i : α, (ν.val (Sum.inl i)).isRight := (Finset.mem_filter.mp hν).2
    let g : α → α := fun i ↦ match ν.val (Sum.inl i) with | Sum.inr j => j | Sum.inl _ => i
    have hg : ∀ i : α, Sum.inr (g i) = ν.val (Sum.inl i) := fun i ↦ by
      have hi := hbip i
      cases h : ν.val (Sum.inl i) with
      | inl _ => simp [h] at hi
      | inr j => simp [g, h]
    have hginj : Function.Injective g := fun i₁ i₂ heq ↦
      Sum.inl.inj (ν.val.injective ((hg i₁).symm.trans (congrArg Sum.inr heq |>.trans (hg i₂))))
    let τ : Equiv.Perm α := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨τ.symm, Finset.mem_univ _, Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
    rcases x with i | j
    · rw [bipartiteMatching_val_inl, Equiv.symm_symm]
      exact hg i
    · rw [bipartiteMatching_val_inr]
      have hpre : ν.val (Sum.inl (τ.symm j)) = Sum.inr j := by
        rw [← hg (τ.symm j)]
        exact congrArg Sum.inr (τ.apply_symm_apply j)
      exact ((ν.apply_eq_of_apply_eq hpre).symm)
  · intro σ _
    rw [matchingPairs_bipartiteMatching, Finset.prod_image]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Matrix.hafnianPairWeight_symm_apply hW]
      simp [W]
    · intro j₁ _ j₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h1
      · exact False.elim (Sum.inr_ne_inl h1)

/-- Block-matrix reduction of the permanent to the hafnian on `Fin (2 * n)` via
`finSumFinEquiv` and `finCongr (two_mul n).symm`. -/
theorem hafnian_fromBlocks_zero_transpose_fin {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
    ((Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) A Aᵀ 0).submatrix
      e.symm e.symm).hafnian = A.permanent := by
  intro e
  have hsymm : (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) A Aᵀ 0).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_transpose]
  rw [Matrix.hafnian_submatrix_equiv e.symm hsymm, hafnian_fromBlocks_zero_transpose]

end BlockHafnian

/-! ### 3. Univariate Affine-Line Interpolation Polynomials -/

section InterpPolys

private theorem ringHom_map_permanent {α R S : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] [CommSemiring S] (ψ : R →+* S) (A : Matrix α α R) :
    ψ A.permanent = (A.map ψ).permanent := by
  simp [Matrix.permanent, map_sum, map_prod]

private theorem natDegree_one_add_C_mul_X_le (c : ℂ) :
    (Polynomial.C 1 + Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add])

private theorem im_coeff_sum_prod_eq_zero {α ι : Type*} (S : Finset α)
    (T : α → Finset ι) (c : α → ι → ℂ) (hc : ∀ a i, (c a i).im = 0) (k : ℕ) :
    ((∑ a ∈ S, ∏ i ∈ T a,
      (Polynomial.C 1 + Polynomial.C (c a i - 1) * Polynomial.X)).coeff k).im = 0 := by
  let P : Polynomial ℝ := ∑ a ∈ S, ∏ i ∈ T a,
    (Polynomial.C 1 + Polynomial.C ((c a i).re - 1) * Polynomial.X)
  have hmap :
      ∑ a ∈ S, ∏ i ∈ T a, (Polynomial.C 1 + Polynomial.C (c a i - 1) * Polynomial.X) =
        P.map Complex.ofRealHom := by
    simp only [P, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_one, map_sub]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hci : ((c a i).re : ℂ) = c a i := Complex.ext rfl (hc a i).symm
    simp [hci]
  rw [hmap, Polynomial.coeff_map]; simp

/-- Univariate interpolation polynomial `g(z) = per (J_n + z (A - J_n))`. -/
noncomputable def permInterpPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Polynomial ℂ :=
  (Matrix.of fun i j : Fin n ↦
    Polynomial.C 1 + Polynomial.C (A i j - 1) * Polynomial.X).permanent

/-- Definitional expansion of `permInterpPoly`. -/
theorem permInterpPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : permInterpPoly A =
    (Matrix.of fun i j : Fin n ↦
      Polynomial.C 1 + Polynomial.C (A i j - 1) * Polynomial.X).permanent := rfl

/-- Sum-product expansion of `permInterpPoly`. -/
theorem permInterpPoly_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : permInterpPoly A =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
      (Polynomial.C 1 + Polynomial.C (A (σ i) i - 1) * Polynomial.X) := rfl

/-- Evaluation of `permInterpPoly A` at `z` equals `per (J_n + z • (A - J_n))`. -/
@[simp] theorem permInterpPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (permInterpPoly A).eval z = (allOnesMatrix n + z • (A - allOnesMatrix n)).permanent := by
  rw [permInterpPoly_def, ← Polynomial.coe_evalRingHom, ringHom_map_permanent]
  congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, allOnesMatrix_apply]; ring

/-- `permInterpPoly A` evaluates to `n!` at `0`. -/
theorem permInterpPoly_eval_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (permInterpPoly A).eval 0 = (n.factorial : ℂ) := by simp

/-- `permInterpPoly A` evaluates to `A.permanent` at `1`. -/
theorem permInterpPoly_eval_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (permInterpPoly A).eval 1 = A.permanent := by simp

/-- `permInterpPoly (allOnesMatrix n)` is the constant polynomial `n!`. -/
@[simp] theorem permInterpPoly_allOnes (n : ℕ) :
    permInterpPoly (allOnesMatrix n) = Polynomial.C (n.factorial : ℂ) := by
  simp [permInterpPoly_eq_sum, Fintype.card_perm]

/-- Affine reparametrization of `permInterpPoly`. -/
theorem permInterpPoly_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    permInterpPoly (allOnesMatrix n + z • (A - allOnesMatrix n)) =
      (permInterpPoly A).comp (Polynomial.C z * Polynomial.X) := by
  apply Polynomial.funext; intro w
  rw [Polynomial.eval_comp, permInterpPoly_eval, permInterpPoly_eval]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    allOnesMatrix_apply]; ring

/-- Degree bound `(permInterpPoly A).natDegree ≤ n`. -/
theorem natDegree_permInterpPoly_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (permInterpPoly A).natDegree ≤ n := by
  rw [permInterpPoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
    (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum :
      ∑ i : Fin n, (Polynomial.C 1 + Polynomial.C (A (σ i) i - 1) * Polynomial.X).natDegree ≤
        ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ natDegree_one_add_C_mul_X_le _
  simpa using hsum

/-- If `A` has real entries, every coefficient of `permInterpPoly A` has zero imaginary part. -/
theorem im_coeff_permInterpPoly_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, (A i j).im = 0) (k : ℕ) : ((permInterpPoly A).coeff k).im = 0 := by
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) := Matrix.of fun i j ↦
    Polynomial.C 1 + Polynomial.C ((A i j).re - 1) * Polynomial.X
  have hmap : permInterpPoly A = M.permanent.map Complex.ofRealHom := by
    rw [← Polynomial.coe_mapRingHom, ringHom_map_permanent, permInterpPoly_def]
    congr 1; ext i j
    simp only [M, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
    have h1 : Complex.ofRealHom (1 : ℝ) = 1 := map_one _
    have h2 : Complex.ofRealHom ((A i j).re - 1) = A i j - 1 :=
      Complex.ext (by simp) (by simp [hA i j])
    rw [h1, h2]
  rw [hmap, Polynomial.coeff_map]; simp

/-- Univariate interpolation polynomial `g(z) = haf (J_{2n} + z (A - J_{2n}))`. -/
noncomputable def hafInterpPoly {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    Polynomial ℂ :=
  (Matrix.of fun i j : Fin (2 * n) ↦
    Polynomial.C 1 + Polynomial.C (A i j - 1) * Polynomial.X).hafnian

/-- Definitional expansion of `hafInterpPoly`. -/
theorem hafInterpPoly_def {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : hafInterpPoly A =
    (Matrix.of fun i j : Fin (2 * n) ↦
      Polynomial.C 1 + Polynomial.C (A i j - 1) * Polynomial.X).hafnian := rfl

/-- Sum-product expansion of `hafInterpPoly` over `Matrix.matchingPairs`. -/
theorem hafInterpPoly_eq_sum {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    hafInterpPoly A =
      ∑ ν : TauCeti.PerfectMatching (Fin (2 * n)),
        ∏ e ∈ Matrix.matchingPairs ν,
          (Polynomial.C 1 + Polynomial.C (Matrix.hafnianPairWeight A e - 1) * Polynomial.X) := by
  rw [hafInterpPoly_def, Matrix.hafnian_def]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Matrix.hafnianPairWeight_def, Matrix.hafnianPairWeight_def]
  rfl

/-- Evaluation of `hafInterpPoly A` at `z` equals `haf (J_{2n} + z • (A - J_{2n}))`. -/
@[simp] theorem hafInterpPoly_eval {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (z : ℂ) :
    (hafInterpPoly A).eval z =
      (allOnesMatrix (2 * n) + z • (A - allOnesMatrix (2 * n))).hafnian := by
  rw [hafInterpPoly_def, ← Polynomial.coe_evalRingHom, ← Matrix.hafnian_map]
  congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, allOnesMatrix_apply]; ring

/-- `hafInterpPoly A` evaluates to `(2 * n - 1)‼` at `0`. -/
theorem hafInterpPoly_eval_zero {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    (hafInterpPoly A).eval 0 = (((2 * n - 1)‼ : ℕ) : ℂ) := by simp

/-- `hafInterpPoly A` evaluates to `A.hafnian` at `1`. -/
theorem hafInterpPoly_eval_one {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    (hafInterpPoly A).eval 1 = A.hafnian := by simp

/-- `hafInterpPoly (allOnesMatrix (2 * n))` is the constant polynomial `(2 * n - 1)‼`. -/
@[simp] theorem hafInterpPoly_allOnes (n : ℕ) :
    hafInterpPoly (allOnesMatrix (2 * n)) = Polynomial.C (((2 * n - 1)‼ : ℕ) : ℂ) := by
  have hp : ∀ e : Sym2 (Fin (2 * n)), Matrix.hafnianPairWeight (allOnesMatrix (2 * n)) e = 1 :=
    fun _ ↦ by rw [Matrix.hafnianPairWeight_def]; rfl
  simp [hafInterpPoly_eq_sum, hp, TauCeti.card_perfectMatching _ (Fintype.card_fin (2 * n))]

/-- Affine reparametrization of `hafInterpPoly`. -/
theorem hafInterpPoly_affine {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (z : ℂ) :
    hafInterpPoly (allOnesMatrix (2 * n) + z • (A - allOnesMatrix (2 * n))) =
      (hafInterpPoly A).comp (Polynomial.C z * Polynomial.X) := by
  apply Polynomial.funext; intro w
  rw [Polynomial.eval_comp, hafInterpPoly_eval, hafInterpPoly_eval]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    allOnesMatrix_apply]; ring

/-- Degree bound `(hafInterpPoly A).natDegree ≤ n`. -/
theorem natDegree_hafInterpPoly_le {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    (hafInterpPoly A).natDegree ≤ n := by
  rw [hafInterpPoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ν _ ↦
    (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum :
      ∑ e ∈ Matrix.matchingPairs ν, (Polynomial.C 1 +
          Polynomial.C (Matrix.hafnianPairWeight A e - 1) * Polynomial.X).natDegree ≤
        ∑ _e ∈ Matrix.matchingPairs ν, 1 :=
    Finset.sum_le_sum fun e _ ↦ natDegree_one_add_C_mul_X_le _
  refine hsum.trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Matrix.card_matchingPairs, Fintype.card_fin]
  omega

/-- If `A` has real entries, every coefficient of `hafInterpPoly A` has zero imaginary part. -/
theorem im_coeff_hafInterpPoly_eq_zero {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hA : ∀ i j, (A i j).im = 0) (k : ℕ) : ((hafInterpPoly A).coeff k).im = 0 := by
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Polynomial ℝ) := Matrix.of fun i j ↦
    Polynomial.C 1 + Polynomial.C ((A i j).re - 1) * Polynomial.X
  have hmap : hafInterpPoly A = M.hafnian.map Complex.ofRealHom := by
    rw [← Polynomial.coe_mapRingHom, ← Matrix.hafnian_map, hafInterpPoly_def]
    congr 1; ext i j
    simp only [M, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
    have h1 : Complex.ofRealHom (1 : ℝ) = 1 := map_one _
    have h2 : Complex.ofRealHom ((A i j).re - 1) = A i j - 1 :=
      Complex.ext (by simp) (by simp [hA i j])
    rw [h1, h2]
  rw [hmap, Polynomial.coeff_map]; simp

/-- Univariate interpolation polynomial `g(z) = PER (J_{n, d} + z (A - J_{n, d}))`. -/
noncomputable def multipermInterpPoly {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) : Polynomial ℂ :=
  Hypermatrix.permanent fun idx : Fin d → Fin n ↦
    Polynomial.C 1 + Polynomial.C (A idx - 1) * Polynomial.X

/-- Definitional expansion of `multipermInterpPoly`. -/
theorem multipermInterpPoly_def {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) : multipermInterpPoly A =
    Hypermatrix.permanent fun idx : Fin d → Fin n ↦
      Polynomial.C 1 + Polynomial.C (A idx - 1) * Polynomial.X := rfl

/-- Diagonal-sum expansion of `multipermInterpPoly`. -/
theorem multipermInterpPoly_eq_sum {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) :
    multipermInterpPoly A =
      ∑ D ∈ Hypermatrix.diagonals d n, ∏ idx ∈ D,
        (Polynomial.C 1 + Polynomial.C (A idx - 1) * Polynomial.X) := rfl

/-- Evaluation of `multipermInterpPoly A` at `z` equals `PER (J_{n, d} + z • (A - J_{n, d}))`. -/
@[simp] theorem multipermInterpPoly_eval {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (z : ℂ) :
    (multipermInterpPoly A).eval z =
      (Hypermatrix.allOnesTensor d (Fin n) +
        z • (A - Hypermatrix.allOnesTensor d (Fin n))).permanent := by
  rw [multipermInterpPoly_def, ← Polynomial.coe_evalRingHom, ← Hypermatrix.permanent_map]
  congr 1; funext idx
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Hypermatrix.allOnesTensor_apply]; ring

/-- For `1 ≤ d`, `multipermInterpPoly A` evaluates to `(n!) ^ (d - 1)` at `0`. -/
theorem multipermInterpPoly_eval_zero {d n : ℕ} (hd : 1 ≤ d) (A : Hypermatrix d (Fin n) ℂ) :
    (multipermInterpPoly A).eval 0 = (n.factorial : ℂ) ^ (d - 1) := by
  simp [Hypermatrix.permanent_allOnesTensor hd]

/-- `multipermInterpPoly A` evaluates to `A.permanent` at `1`. -/
theorem multipermInterpPoly_eval_one {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) :
    (multipermInterpPoly A).eval 1 = A.permanent := by simp

/-- For `1 ≤ d`, `multipermInterpPoly (Hypermatrix.allOnesTensor d (Fin n))` is the constant
polynomial `(n!) ^ (d - 1)`. -/
theorem multipermInterpPoly_allOnes {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    multipermInterpPoly (Hypermatrix.allOnesTensor d (Fin n)) =
      Polynomial.C ((n.factorial : ℂ) ^ (d - 1)) := by
  simp [multipermInterpPoly_def, Hypermatrix.allOnesTensor_apply,
    Hypermatrix.permanent_const_one hd]

/-- Affine reparametrization of `multipermInterpPoly`. -/
theorem multipermInterpPoly_affine {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (z : ℂ) :
    multipermInterpPoly (Hypermatrix.allOnesTensor d (Fin n) +
        z • (A - Hypermatrix.allOnesTensor d (Fin n))) =
      (multipermInterpPoly A).comp (Polynomial.C z * Polynomial.X) := by
  apply Polynomial.funext; intro w
  rw [Polynomial.eval_comp, multipermInterpPoly_eval, multipermInterpPoly_eval]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1; funext idx
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Hypermatrix.allOnesTensor_apply]; ring

/-- Degree bound `(multipermInterpPoly A).natDegree ≤ n`. -/
theorem natDegree_multipermInterpPoly_le {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) :
    (multipermInterpPoly A).natDegree ≤ n := by
  rw [multipermInterpPoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun D hD ↦
    (Polynomial.natDegree_prod_le _ _).trans ?_
  have hcard : D.card = n :=
    ((Hypermatrix.isDiagonal_iff D).mp (Hypermatrix.mem_diagonals_iff.mp hD)).1
  have hsum : ∑ idx ∈ D,
      (Polynomial.C 1 + Polynomial.C (A idx - 1) * Polynomial.X).natDegree ≤ ∑ _idx ∈ D, 1 :=
    Finset.sum_le_sum fun idx _ ↦ natDegree_one_add_C_mul_X_le _
  simpa [hcard] using hsum

/-- If `A` has real entries, every coefficient of `multipermInterpPoly A` has zero imaginary
part. -/
theorem im_coeff_multipermInterpPoly_eq_zero {d n : ℕ} {A : Hypermatrix d (Fin n) ℂ}
    (hA : ∀ idx, (A idx).im = 0) (k : ℕ) : ((multipermInterpPoly A).coeff k).im = 0 := by
  rw [multipermInterpPoly_eq_sum]
  exact im_coeff_sum_prod_eq_zero (Hypermatrix.diagonals d n) id (fun _ idx ↦ A idx)
    (fun _ _ ↦ hA _) k

/-- Every coefficient of `Complex.sleevePoly ρ` has zero imaginary part. -/
theorem im_coeff_sleevePoly_eq_zero (ρ : ℝ) (k : ℕ) :
    ((Complex.sleevePoly ρ).coeff k).im = 0 := by
  rw [Complex.sleevePoly_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [← Complex.ofReal_inv]
  have hsum_eq :
      (∑ x ∈ Finset.Icc 1 (Complex.sleeveDeg ρ),
          if k = x then (((Complex.sleeveAlpha ρ ^ x / (x : ℝ) : ℝ) : ℂ)) else 0) =
        ((∑ x ∈ Finset.Icc 1 (Complex.sleeveDeg ρ),
            if k = x then Complex.sleeveAlpha ρ ^ x / (x : ℝ) else 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_eq, ← Complex.ofReal_mul, Complex.ofReal_im]

end InterpPolys

end Papers.arxiv_1601_07518
