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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.Complex.LogTaylorSleeve
public import PaperLib.LinearAlgebra.Permanent.Hafnian
public import PaperLib.LinearAlgebra.Permanent.Multidimensional
public import Papers.arxiv_1601_07518.InterpPolys

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Multivariate Cumulant, Coefficient, and Sleeve Approximating Polynomials

This module builds the degree-bounded multivariate polynomials representing interpolation
coefficients, cumulant Taylor approximants, sleeve-composed Taylor approximants, and real-part
projections for permanents, hafnians, and multidimensional permanents, together with Barvinok's
Lemma 7.1 and Section 7.1 cumulant-recurrence wrappers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1601_07518.permInterpCoeffMvPoly`,
  `Papers.arxiv_1601_07518.hafInterpCoeffMvPoly`,
  `Papers.arxiv_1601_07518.multipermInterpCoeffMvPoly`: coefficient multivariate polynomials.
* `Papers.arxiv_1601_07518.permInterpDerivMvPoly`,
  `Papers.arxiv_1601_07518.hafInterpDerivMvPoly`,
  `Papers.arxiv_1601_07518.multipermInterpDerivMvPoly`,
  `Papers.arxiv_1601_07518.reMvPoly`: derivative and real-projection polynomials.
* `Papers.arxiv_1601_07518.permTaylorMvPoly`, `Papers.arxiv_1601_07518.hafTaylorMvPoly`,
  `Papers.arxiv_1601_07518.multipermTaylorMvPoly`,
  `Papers.arxiv_1601_07518.permSleeveTaylorMvPoly`,
  `Papers.arxiv_1601_07518.hafSleeveTaylorMvPoly`,
  `Papers.arxiv_1601_07518.multipermSleeveTaylorMvPoly`: cumulant and sleeve-composed Taylor
  approximating polynomials.
* `Papers.arxiv_1601_07518.log_poly_taylor_bound`,
  `Papers.arxiv_1601_07518.exists_log_poly_taylor_bound`,
  `Papers.arxiv_1601_07518.cumulant_deriv_recurrence`,
  `Papers.arxiv_1601_07518.cumulant_taylor_mvPoly_eval`: Lemma 7.1 and Section 7.1 wrappers.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
* Lemma 7.1 and Section 7.1: `log_poly_taylor_bound`, `exists_log_poly_taylor_bound`,
  `cumulant_deriv_recurrence`, `cumulant_taylor_mvPoly_eval`.
* Sections 7.2–7.5: `permTaylorMvPoly`, `hafTaylorMvPoly`, `multipermTaylorMvPoly`.
* Sections 8.1–8.3: `permSleeveTaylorMvPoly`, `hafSleeveTaylorMvPoly`,
  `multipermSleeveTaylorMvPoly`, `reMvPoly`.
-/

@[expose] public section

namespace Papers.arxiv_1601_07518

open scoped Nat

/-! ### 1. Multivariate Coefficient, Cumulant, and Sleeve Polynomials -/

section MvPolys

private theorem totalDegree_prod_coeff_le {ι σ : Type*} (s : Finset ι)
    (P : ι → Polynomial (MvPolynomial σ ℂ))
    (hP : ∀ i ∈ s, ∀ c : ℕ, ((P i).coeff c).totalDegree ≤ c) :
    ∀ k : ℕ, ((∏ i ∈ s, P i).coeff k).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    refine MvPolynomial.totalDegree_finsetSum_le fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    have h1 := hP a (Finset.mem_insert_self a s) p.1
    have h2 := ih (fun i hi c ↦ hP i (Finset.mem_insert_of_mem hi) c) p.2
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private theorem totalDegree_sum_prod_coeff_le {α ι σ : Type*} (S : Finset α)
    (T : α → Finset ι) (idx : α → ι → σ) (k : ℕ) :
    ((∑ a ∈ S, ∏ i ∈ T a,
      (Polynomial.C 1 +
        Polynomial.C ((MvPolynomial.X (idx a i) : MvPolynomial σ ℂ) - 1) *
          Polynomial.X)).coeff k).totalDegree ≤ k := by
  rw [Polynomial.finsetSum_coeff]
  refine MvPolynomial.totalDegree_finsetSum_le fun a _ ↦ ?_
  refine totalDegree_prod_coeff_le (T a) _ (fun i _ c ↦ ?_) k
  rcases c with _ | _ | c
  · simp
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  · simp [Polynomial.coeff_C_succ, Polynomial.coeff_mul_X, Polynomial.coeff_one]

private theorem map_sum_prod_interp {α ι σ : Type*} (S : Finset α) (T : α → Finset ι)
    (idx : α → ι → σ) (v : σ → ℂ) :
    (∑ a ∈ S, ∏ i ∈ T a,
      (Polynomial.C 1 +
        Polynomial.C ((MvPolynomial.X (idx a i) : MvPolynomial σ ℂ) - 1) * Polynomial.X)).map
        (MvPolynomial.eval v) =
      ∑ a ∈ S, ∏ i ∈ T a, (Polynomial.C 1 + Polynomial.C (v (idx a i) - 1) * Polynomial.X) := by
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]

/-- Multivariate polynomial representing `(permInterpPoly A).coeff k` in the entries of `A`. -/
noncomputable def permInterpCoeffMvPoly (n k : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (Polynomial.C 1 +
    Polynomial.C ((MvPolynomial.X (σ i, i) : MvPolynomial (Fin n × Fin n) ℂ) - 1) *
      Polynomial.X)).coeff k

/-- Definitional expansion of `permInterpCoeffMvPoly`. -/
theorem permInterpCoeffMvPoly_def (n k : ℕ) : permInterpCoeffMvPoly n k =
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (Polynomial.C 1 +
      Polynomial.C ((MvPolynomial.X (σ i, i) : MvPolynomial (Fin n × Fin n) ℂ) - 1) *
        Polynomial.X)).coeff k := rfl

/-- Degree bound `(permInterpCoeffMvPoly n k).totalDegree ≤ k`. -/
theorem totalDegree_permInterpCoeffMvPoly_le (n k : ℕ) :
    (permInterpCoeffMvPoly n k).totalDegree ≤ k :=
  totalDegree_sum_prod_coeff_le _ _ _ k

/-- Evaluation of `permInterpCoeffMvPoly n k` gives `(permInterpPoly A).coeff k`. -/
theorem eval_permInterpCoeffMvPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ A p.1 p.2) (permInterpCoeffMvPoly n k) =
      (permInterpPoly A).coeff k := by
  rw [permInterpCoeffMvPoly_def, ← Polynomial.coeff_map, map_sum_prod_interp,
    permInterpPoly_eq_sum]

/-- Multivariate polynomial representing `iteratedDeriv k (permInterpPoly A).eval 0`. -/
noncomputable def permInterpDerivMvPoly (n k : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  MvPolynomial.C (k.factorial : ℂ) * permInterpCoeffMvPoly n k

/-- Degree bound `(permInterpDerivMvPoly n k).totalDegree ≤ k`. -/
theorem totalDegree_permInterpDerivMvPoly_le (n k : ℕ) :
    (permInterpDerivMvPoly n k).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_mul _ _).trans <| by
    rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_permInterpCoeffMvPoly_le n k

/-- Evaluation of `permInterpDerivMvPoly n k` gives `iteratedDeriv k (permInterpPoly A).eval 0`. -/
theorem eval_permInterpDerivMvPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ A p.1 p.2) (permInterpDerivMvPoly n k) =
      iteratedDeriv k (permInterpPoly A).eval 0 := by
  rw [permInterpDerivMvPoly, map_mul, MvPolynomial.eval_C, eval_permInterpCoeffMvPoly,
    Polynomial.iteratedDeriv_eval_zero]

/-- Multivariate polynomial representing `(hafInterpPoly A).coeff k` in the entries of `A`. -/
noncomputable def hafInterpCoeffMvPoly (n k : ℕ) :
    MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℂ :=
  (∑ ν : TauCeti.PerfectMatching (Fin (2 * n)),
    ∏ e ∈ Matrix.matchingPairs ν, (Polynomial.C 1 + Polynomial.C
      ((MvPolynomial.X (Quot.out e) : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℂ) - 1) *
      Polynomial.X)).coeff k

/-- Definitional expansion of `hafInterpCoeffMvPoly`. -/
theorem hafInterpCoeffMvPoly_def (n k : ℕ) : hafInterpCoeffMvPoly n k =
    (∑ ν : TauCeti.PerfectMatching (Fin (2 * n)),
      ∏ e ∈ Matrix.matchingPairs ν, (Polynomial.C 1 + Polynomial.C
        ((MvPolynomial.X (Quot.out e) : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℂ) - 1) *
        Polynomial.X)).coeff k := rfl

/-- Degree bound `(hafInterpCoeffMvPoly n k).totalDegree ≤ k`. -/
theorem totalDegree_hafInterpCoeffMvPoly_le (n k : ℕ) :
    (hafInterpCoeffMvPoly n k).totalDegree ≤ k :=
  totalDegree_sum_prod_coeff_le _ _ _ k

/-- Evaluation of `hafInterpCoeffMvPoly n k` gives `(hafInterpPoly A).coeff k`. -/
theorem eval_hafInterpCoeffMvPoly {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (k : ℕ) :
    MvPolynomial.eval (fun p : Fin (2 * n) × Fin (2 * n) ↦ A p.1 p.2)
        (hafInterpCoeffMvPoly n k) = (hafInterpPoly A).coeff k := by
  rw [hafInterpCoeffMvPoly_def, ← Polynomial.coeff_map, map_sum_prod_interp, hafInterpPoly_eq_sum]
  simp_rw [Matrix.hafnianPairWeight_def]

/-- Multivariate polynomial representing `iteratedDeriv k (hafInterpPoly A).eval 0`. -/
noncomputable def hafInterpDerivMvPoly (n k : ℕ) :
    MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℂ :=
  MvPolynomial.C (k.factorial : ℂ) * hafInterpCoeffMvPoly n k

/-- Degree bound `(hafInterpDerivMvPoly n k).totalDegree ≤ k`. -/
theorem totalDegree_hafInterpDerivMvPoly_le (n k : ℕ) :
    (hafInterpDerivMvPoly n k).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_mul _ _).trans <| by
    rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_hafInterpCoeffMvPoly_le n k

/-- Evaluation of `hafInterpDerivMvPoly n k` gives `iteratedDeriv k (hafInterpPoly A).eval 0`. -/
theorem eval_hafInterpDerivMvPoly {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (k : ℕ) :
    MvPolynomial.eval (fun p : Fin (2 * n) × Fin (2 * n) ↦ A p.1 p.2)
        (hafInterpDerivMvPoly n k) = iteratedDeriv k (hafInterpPoly A).eval 0 := by
  rw [hafInterpDerivMvPoly, map_mul, MvPolynomial.eval_C, eval_hafInterpCoeffMvPoly,
    Polynomial.iteratedDeriv_eval_zero]

/-- Multivariate polynomial representing `(multipermInterpPoly A).coeff k`. -/
noncomputable def multipermInterpCoeffMvPoly (d n k : ℕ) : MvPolynomial (Fin d → Fin n) ℂ :=
  (∑ D ∈ Hypermatrix.diagonals d n, ∏ idx ∈ D, (Polynomial.C 1 +
    Polynomial.C ((MvPolynomial.X idx : MvPolynomial (Fin d → Fin n) ℂ) - 1) *
      Polynomial.X)).coeff k

/-- Definitional expansion of `multipermInterpCoeffMvPoly`. -/
theorem multipermInterpCoeffMvPoly_def (d n k : ℕ) : multipermInterpCoeffMvPoly d n k =
    (∑ D ∈ Hypermatrix.diagonals d n, ∏ idx ∈ D, (Polynomial.C 1 +
      Polynomial.C ((MvPolynomial.X idx : MvPolynomial (Fin d → Fin n) ℂ) - 1) *
        Polynomial.X)).coeff k := rfl

/-- Degree bound `(multipermInterpCoeffMvPoly d n k).totalDegree ≤ k`. -/
theorem totalDegree_multipermInterpCoeffMvPoly_le (d n k : ℕ) :
    (multipermInterpCoeffMvPoly d n k).totalDegree ≤ k :=
  totalDegree_sum_prod_coeff_le _ _ _ k

/-- Evaluation of `multipermInterpCoeffMvPoly d n k` gives `(multipermInterpPoly A).coeff k`. -/
theorem eval_multipermInterpCoeffMvPoly {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (k : ℕ) :
    MvPolynomial.eval A (multipermInterpCoeffMvPoly d n k) = (multipermInterpPoly A).coeff k := by
  rw [multipermInterpCoeffMvPoly_def, ← Polynomial.coeff_map, map_sum_prod_interp,
    multipermInterpPoly_eq_sum]

/-- Multivariate polynomial representing `iteratedDeriv k (multipermInterpPoly A).eval 0`. -/
noncomputable def multipermInterpDerivMvPoly (d n k : ℕ) : MvPolynomial (Fin d → Fin n) ℂ :=
  MvPolynomial.C (k.factorial : ℂ) * multipermInterpCoeffMvPoly d n k

/-- Degree bound `(multipermInterpDerivMvPoly d n k).totalDegree ≤ k`. -/
theorem totalDegree_multipermInterpDerivMvPoly_le (d n k : ℕ) :
    (multipermInterpDerivMvPoly d n k).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_mul _ _).trans <| by
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_multipermInterpCoeffMvPoly_le d n k

/-- Evaluation of `multipermInterpDerivMvPoly d n k` gives
`iteratedDeriv k (multipermInterpPoly A).eval 0`. -/
theorem eval_multipermInterpDerivMvPoly {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (k : ℕ) :
    MvPolynomial.eval A (multipermInterpDerivMvPoly d n k) =
      iteratedDeriv k (multipermInterpPoly A).eval 0 := by
  rw [multipermInterpDerivMvPoly, map_mul, MvPolynomial.eval_C, eval_multipermInterpCoeffMvPoly,
    Polynomial.iteratedDeriv_eval_zero]

/-- Real-part projection of a complex multivariate polynomial, preserving `totalDegree`. -/
noncomputable def reMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).re

/-- Definitional expansion of `reMvPoly`. -/
theorem reMvPoly_def {σ : Type*} (p : MvPolynomial σ ℂ) :
    reMvPoly p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).re := rfl

/-- `reMvPoly` does not increase `totalDegree`. -/
theorem totalDegree_reMvPoly_le {σ : Type*} (p : MvPolynomial σ ℂ) :
    (reMvPoly p).totalDegree ≤ p.totalDegree := by
  rw [reMvPoly_def]
  exact MvPolynomial.totalDegree_finsetSum_le fun s hs ↦
    (MvPolynomial.totalDegree_monomial_le s _).trans (MvPolynomial.le_totalDegree hs)

/-- Evaluating `reMvPoly p` on real arguments equals the real part of evaluating `p`. -/
theorem eval_reMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) (a : σ → ℝ) :
    MvPolynomial.eval a (reMvPoly p) = (MvPolynomial.eval (fun x ↦ (a x : ℂ)) p).re := by
  rw [reMvPoly_def]; conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e ↦ (a i : ℂ) ^ e) = ((s.prod fun i e ↦ a i ^ e : ℝ) : ℂ) := by
    simp [Finsupp.prod]
  rw [hprod, Complex.re_mul_ofReal]

/-- Degree-`m` Taylor polynomial in the entries of an `n × n` matrix approximating `ln per`. -/
noncomputable def permTaylorMvPoly (n m : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  MvPolynomial.cumulantTaylorMvPoly (n.factorial : ℂ) (Real.log n.factorial : ℂ)
    (permInterpDerivMvPoly n) m

/-- Degree bound `(permTaylorMvPoly n m).totalDegree ≤ m`. -/
theorem totalDegree_permTaylorMvPoly_le (n m : ℕ) : (permTaylorMvPoly n m).totalDegree ≤ m :=
  MvPolynomial.totalDegree_cumulantTaylorMvPoly_le _ _ fun j _ _ ↦
    totalDegree_permInterpDerivMvPoly_le n j

/-- Evaluation of `permTaylorMvPoly n m` matches the `m`-th Taylor polynomial of `f`. -/
theorem eval_permTaylorMvPoly {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (permInterpPoly A).eval U)
    (hf0 : f 0 = (Real.log n.factorial : ℂ)) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ A p.1 p.2) (permTaylorMvPoly n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [permTaylorMvPoly, ← permInterpPoly_eval_zero A, ← hf0]
  exact MvPolynomial.eval_cumulantTaylorMvPoly_eq hU h0 hf hfg _ fun k _ _ ↦
    eval_permInterpDerivMvPoly A k

/-- Degree-`m` Taylor polynomial in the entries of a `2n × 2n` matrix approximating `ln haf`. -/
noncomputable def hafTaylorMvPoly (n m : ℕ) : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℂ :=
  MvPolynomial.cumulantTaylorMvPoly (((2 * n - 1)‼ : ℕ) : ℂ)
    (Real.log ((2 * n - 1)‼ : ℕ) : ℂ) (hafInterpDerivMvPoly n) m

/-- Degree bound `(hafTaylorMvPoly n m).totalDegree ≤ m`. -/
theorem totalDegree_hafTaylorMvPoly_le (n m : ℕ) : (hafTaylorMvPoly n m).totalDegree ≤ m :=
  MvPolynomial.totalDegree_cumulantTaylorMvPoly_le (g0 := (((2 * n - 1)‼ : ℕ) : ℂ))
    (f0 := (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) fun j _ _ ↦
    totalDegree_hafInterpDerivMvPoly_le n j

/-- Evaluation of `hafTaylorMvPoly n m` matches the `m`-th Taylor polynomial of `f`. -/
theorem eval_hafTaylorMvPoly {n m : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (hafInterpPoly A).eval U)
    (hf0 : f 0 = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) :
    MvPolynomial.eval (fun p : Fin (2 * n) × Fin (2 * n) ↦ A p.1 p.2) (hafTaylorMvPoly n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [hafTaylorMvPoly, ← hafInterpPoly_eval_zero A, ← hf0]
  exact MvPolynomial.eval_cumulantTaylorMvPoly_eq hU h0 hf hfg _ fun k _ _ ↦
    eval_hafInterpDerivMvPoly A k

/-- Degree-`m` Taylor polynomial in tensor entries approximating `ln PER`. -/
noncomputable def multipermTaylorMvPoly (d n m : ℕ) : MvPolynomial (Fin d → Fin n) ℂ :=
  MvPolynomial.cumulantTaylorMvPoly ((n.factorial : ℂ) ^ (d - 1))
    (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ) (multipermInterpDerivMvPoly d n) m

/-- Degree bound `(multipermTaylorMvPoly d n m).totalDegree ≤ m`. -/
theorem totalDegree_multipermTaylorMvPoly_le (d n m : ℕ) :
    (multipermTaylorMvPoly d n m).totalDegree ≤ m :=
  MvPolynomial.totalDegree_cumulantTaylorMvPoly_le _ _ fun j _ _ ↦
    totalDegree_multipermInterpDerivMvPoly_le d n j

/-- Evaluation of `multipermTaylorMvPoly d n m` matches the `m`-th Taylor polynomial of `f`. -/
theorem eval_multipermTaylorMvPoly {d n m : ℕ} (hd : 1 ≤ d) (A : Hypermatrix d (Fin n) ℂ)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (multipermInterpPoly A).eval U)
    (hf0 : f 0 = (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)) :
    MvPolynomial.eval A (multipermTaylorMvPoly d n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [multipermTaylorMvPoly, ← multipermInterpPoly_eval_zero hd A, ← hf0]
  exact MvPolynomial.eval_cumulantTaylorMvPoly_eq hU h0 hf hfg _ fun k _ _ ↦
    eval_multipermInterpDerivMvPoly A k

/-- Degree-`m` sleeve-composed Taylor polynomial for `ln per` along `ψ`. -/
noncomputable def permSleeveTaylorMvPoly (ψ : Polynomial ℂ) (n m : ℕ) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  MvPolynomial.cumulantTaylorMvPoly (n.factorial : ℂ) (Real.log n.factorial : ℂ)
    (MvPolynomial.compDerivMvPoly ψ (permInterpCoeffMvPoly n)) m

/-- Degree bound `(permSleeveTaylorMvPoly ψ n m).totalDegree ≤ m`. -/
theorem totalDegree_permSleeveTaylorMvPoly_le (ψ : Polynomial ℂ) (n m : ℕ) :
    (permSleeveTaylorMvPoly ψ n m).totalDegree ≤ m :=
  MvPolynomial.totalDegree_cumulantTaylorMvPoly_le _ _ fun _ _ _ ↦
    MvPolynomial.totalDegree_compDerivMvPoly_le ψ fun j _ ↦
      totalDegree_permInterpCoeffMvPoly_le n j

/-- Evaluation of `permSleeveTaylorMvPoly ψ n m` matches the `m`-th Taylor polynomial of `f`. -/
theorem eval_permSleeveTaylorMvPoly {ψ : Polynomial ℂ} (hψ : ψ.eval 0 = 0) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (fun z ↦ (permInterpPoly A).eval (ψ.eval z)) U)
    (hf0 : f 0 = (Real.log n.factorial : ℂ)) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ A p.1 p.2) (permSleeveTaylorMvPoly ψ n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  have hg0 : (fun z ↦ (permInterpPoly A).eval (ψ.eval z)) 0 = (n.factorial : ℂ) := by simp [hψ]
  rw [permSleeveTaylorMvPoly, ← hg0, ← hf0]
  exact MvPolynomial.eval_cumulantTaylorMvPoly_eq hU h0 hf hfg _ fun k _ _ ↦
    (MvPolynomial.eval_compDerivMvPoly_eq_iteratedDeriv hψ _
      (fun j _ ↦ (eval_permInterpCoeffMvPoly A j).symm)).symm

/-- Degree-`m` sleeve-composed Taylor polynomial for `ln haf` along `ψ`. -/
noncomputable def hafSleeveTaylorMvPoly (ψ : Polynomial ℂ) (n m : ℕ) :
    MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℂ :=
  MvPolynomial.cumulantTaylorMvPoly (((2 * n - 1)‼ : ℕ) : ℂ)
    (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)
    (MvPolynomial.compDerivMvPoly ψ (hafInterpCoeffMvPoly n)) m

/-- Degree bound `(hafSleeveTaylorMvPoly ψ n m).totalDegree ≤ m`. -/
theorem totalDegree_hafSleeveTaylorMvPoly_le (ψ : Polynomial ℂ) (n m : ℕ) :
    (hafSleeveTaylorMvPoly ψ n m).totalDegree ≤ m :=
  MvPolynomial.totalDegree_cumulantTaylorMvPoly_le (g0 := (((2 * n - 1)‼ : ℕ) : ℂ))
    (f0 := (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) fun _ _ _ ↦
    MvPolynomial.totalDegree_compDerivMvPoly_le ψ fun j _ ↦
      totalDegree_hafInterpCoeffMvPoly_le n j

/-- Evaluation of `hafSleeveTaylorMvPoly ψ n m` matches the `m`-th Taylor polynomial of `f`. -/
theorem eval_hafSleeveTaylorMvPoly {ψ : Polynomial ℂ} (hψ : ψ.eval 0 = 0) {n m : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (fun z ↦ (hafInterpPoly A).eval (ψ.eval z)) U)
    (hf0 : f 0 = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) :
    MvPolynomial.eval (fun p : Fin (2 * n) × Fin (2 * n) ↦ A p.1 p.2)
        (hafSleeveTaylorMvPoly ψ n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  have hg0 : (fun z ↦ (hafInterpPoly A).eval (ψ.eval z)) 0 = (((2 * n - 1)‼ : ℕ) : ℂ) := by
    simp [hψ]
  rw [hafSleeveTaylorMvPoly, ← hg0, ← hf0]
  exact MvPolynomial.eval_cumulantTaylorMvPoly_eq hU h0 hf hfg _ fun k _ _ ↦
    (MvPolynomial.eval_compDerivMvPoly_eq_iteratedDeriv hψ _
      (fun j _ ↦ (eval_hafInterpCoeffMvPoly A j).symm)).symm

/-- Degree-`m` sleeve-composed Taylor polynomial for `ln PER` along `ψ`. -/
noncomputable def multipermSleeveTaylorMvPoly (ψ : Polynomial ℂ) (d n m : ℕ) :
    MvPolynomial (Fin d → Fin n) ℂ :=
  MvPolynomial.cumulantTaylorMvPoly ((n.factorial : ℂ) ^ (d - 1))
    (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)
    (MvPolynomial.compDerivMvPoly ψ (multipermInterpCoeffMvPoly d n)) m

/-- Degree bound `(multipermSleeveTaylorMvPoly ψ d n m).totalDegree ≤ m`. -/
theorem totalDegree_multipermSleeveTaylorMvPoly_le (ψ : Polynomial ℂ) (d n m : ℕ) :
    (multipermSleeveTaylorMvPoly ψ d n m).totalDegree ≤ m :=
  MvPolynomial.totalDegree_cumulantTaylorMvPoly_le _ _ fun _ _ _ ↦
    MvPolynomial.totalDegree_compDerivMvPoly_le ψ fun j _ ↦
      totalDegree_multipermInterpCoeffMvPoly_le d n j

/-- Evaluation of `multipermSleeveTaylorMvPoly ψ d n m` matches the `m`-th Taylor polynomial of
`f`. -/
theorem eval_multipermSleeveTaylorMvPoly {ψ : Polynomial ℂ} (hψ : ψ.eval 0 = 0) {d n m : ℕ}
    (hd : 1 ≤ d) (A : Hypermatrix d (Fin n) ℂ) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (fun z ↦ (multipermInterpPoly A).eval (ψ.eval z)) U)
    (hf0 : f 0 = (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)) :
    MvPolynomial.eval A (multipermSleeveTaylorMvPoly ψ d n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  have hg0 : (fun z ↦ (multipermInterpPoly A).eval (ψ.eval z)) 0 = (n.factorial : ℂ) ^ (d - 1) :=
    by simp [hψ, multipermInterpPoly_eval_zero hd]
  rw [multipermSleeveTaylorMvPoly, ← hg0, ← hf0]
  exact MvPolynomial.eval_cumulantTaylorMvPoly_eq hU h0 hf hfg _ fun k _ _ ↦
    (MvPolynomial.eval_compDerivMvPoly_eq_iteratedDeriv hψ _
      (fun j _ ↦ (eval_multipermInterpCoeffMvPoly A j).symm)).symm

/-- **Logarithmic Taylor approximation for zero-free polynomials.** -/
theorem log_poly_taylor_bound (g : Polynomial ℂ) {β : ℝ} (hβ : 1 < β)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → g.eval z ≠ 0) {f : ℂ → ℂ} {β' : ℝ} (hβ' : 1 < β')
    (hf : DifferentiableOn ℂ f (Metric.ball 0 β'))
    (hfg : Set.EqOn (Complex.exp ∘ f) g.eval (Metric.closedBall 0 1)) (m : ℕ) :
    ‖f 1 - ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤
      (g.natDegree : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) :=
  Polynomial.norm_sub_taylor_log_le g hβ hg₀ hβ' hf hfg m

/-- Existential holomorphic branch and Taylor approximation wrapper for zero-free polynomials. -/
theorem exists_log_poly_taylor_bound (g : Polynomial ℂ) {β : ℝ} (hβ : 1 < β)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → g.eval z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 β) ∧
      Set.EqOn (Complex.exp ∘ f) g.eval (Metric.ball 0 β) ∧
      f 0 = Complex.log (g.eval 0) ∧
      ∀ m : ℕ,
        ‖f 1 - ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤
          (g.natDegree : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) :=
  Polynomial.exists_differentiableOn_log_taylor_bound g hβ hg₀

/-- **Holomorphic cumulant derivative recurrence.** -/
theorem cumulant_deriv_recurrence {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfg : Set.EqOn (Complex.exp ∘ f) g U)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k g 0 =
      ∑ j ∈ Finset.range k,
        (((k - 1).choose j : ℕ) : ℂ) * iteratedDeriv j g 0 * iteratedDeriv (k - j) f 0 :=
  Complex.iteratedDeriv_eq_sum_binomial_mul_iteratedDeriv_log hU h0 hf hfg hk

/-- Evaluation of `MvPolynomial.cumulantTaylorMvPoly` at derivative assignments. -/
theorem cumulant_taylor_mvPoly_eval {σ : Type*} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfg : Set.EqOn (Complex.exp ∘ f) g U)
    {G : ℕ → MvPolynomial σ ℂ} (a : σ → ℂ) {m : ℕ}
    (hg_eval : ∀ k, 1 ≤ k → k ≤ m → MvPolynomial.eval a (G k) = iteratedDeriv k g 0) :
    MvPolynomial.eval a (MvPolynomial.cumulantTaylorMvPoly (g 0) (f 0) G m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) :=
  MvPolynomial.eval_cumulantTaylorMvPoly_eq hU h0 hf hfg a hg_eval

end MvPolys

end Papers.arxiv_1601_07518
