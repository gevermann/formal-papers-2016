module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Vladimir Lysikov,
"On degeneration of tensors and algebras", arXiv:1606.04253 (arXiv:1606.04253v1),
https://arxiv.org/abs/1606.04253 (MFCS 2016, LIPIcs vol. 58, pp. 19:1–19:11, 2016,
DOI: 10.4230/LIPIcs.MFCS.2016.19). Copyright © 2016 Markus Bläser and Vladimir Lysikov,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1606_04253.CoppersmithWinogradAlgebra

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Degeneration Matrices, Smoothability of `A_CW`, and Evaluation-Interpolation

This module formalizes the second half of Section 3.4 (lines 402–446) of Bläser and Lysikov
(`arXiv:1606.04253v1`), constructing the explicit algebraic degeneration matrices `M_1(ε)`, `M_2(ε)`
(Eq. (3)), their `id + O(ε)` simplifying matrix `P`, the inverse `M_2(ε)⁻¹`, smoothability of
`CWAlg k q`, and the evaluation-interpolation algorithm (`cwEvalPt`, `cwEvalMatAlg`,
`cwEvalEquivAlg`).

## Main declarations

* `Papers.arxiv_1606_04253.cwMat₁`, `Papers.arxiv_1606_04253.cwMat₂`,
  `Papers.arxiv_1606_04253.cwSimplifyingMat`, `Papers.arxiv_1606_04253.cwInvMat₂`,
  `cwMat₁_mul_cwSimplifyingMat`, `cwInvMat₂_mul_cwMat₂`, `cwMat₂_mul_cwInvMat₂`:
  degeneration matrices `M_1(ε)`, `M_2(ε)` (Eq. (3)), simplifying matrix `P`, and `M_2(ε)⁻¹`.
* `Papers.arxiv_1606_04253.cwSimplifyingOp`, `Papers.arxiv_1606_04253.cwSimplifyingEquiv`,
  `Papers.arxiv_1606_04253.cwEquiv₂`, `Papers.arxiv_1606_04253.cwEquiv₁`,
  `Papers.arxiv_1606_04253.isDegenerationOp_cwEquiv₂`,
  `Papers.arxiv_1606_04253.isDegenerationOp_cwEquiv₁`,
  `Papers.arxiv_1606_04253.isSmoothableAlgebra_cwAlg`,
  `Papers.arxiv_1606_04253.hasMinimalBorderRank_algTensor_cwAlg`: algebraic degeneration operators
  and smoothability of `CWAlg k q`.
* `Papers.arxiv_1606_04253.cwEvalPt`, `Papers.arxiv_1606_04253.cwEvalMatAlg`,
  `Papers.arxiv_1606_04253.cwEvalMatAlg_mulVec_eq_eval`,
  `Papers.arxiv_1606_04253.cwEvalEquivAlg`,
  `Papers.arxiv_1606_04253.cwEvalMatAlg_det_ne_zero`,
  `Papers.arxiv_1606_04253.isDegenerationOp_cwEvalEquivAlg`,
  `Papers.arxiv_1606_04253.isAlgDegeneration_of_cwEvalEquivAlg`: evaluation-interpolation
  operator at `q + 2` points in `k(ε)^q`.

## Source correspondence

* Section 3.4 (lines 402–446, Eq. (3)) of `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

section SmoothabilityAndEval
variable (k : Type*) [Field k]

private lemma cwRowSum_eq {M : Type*} [AddCommMonoid M] (q : ℕ) (f : Fin (q + 2) → M) :
    (∑ x : Fin (q + 2), f x) = (∑ i : Fin q, f i.castSucc.castSucc) +
      f (Fin.last q).castSucc + f (Fin.last (q + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
@[elab_as_elim] private lemma cwRow_cases {q : ℕ} {P : Fin (q + 2) → Prop}
    (h1 : ∀ i : Fin q, P i.castSucc.castSucc) (hq : P (Fin.last q).castSucc)
    (hlast : P (Fin.last (q + 1))) (r : Fin (q + 2)) : P r :=
  Fin.lastCases hlast (Fin.lastCases hq h1) r
private lemma cwLastCases_cw0 {α : Type*} {q : ℕ} (a : α) (b : Fin (q + 1) → α) :
    Fin.lastCases a b (cw0 q) = b 0 := by rw [cw0_eq_castSucc]; exact Fin.lastCases_castSucc 0
private lemma cwLastCases_cw1 {α : Type*} {q : ℕ} (a : α) (b : Fin (q + 1) → α) (j : Fin q) :
    Fin.lastCases a b (cw1 j) = b j.succ := by
  rw [cw1_eq_castSucc]; exact Fin.lastCases_castSucc j.succ
private lemma cwLastCases_cw2 {α : Type*} {q : ℕ} (a : α) (b : Fin (q + 1) → α) :
    Fin.lastCases a b (cw2 q) = a := by rw [cw2_eq_last]; exact Fin.lastCases_last

/-- Explicit matrix `M_1(ε)` (`20-blaeser-lysikov.tex`, lines 411–420) relative to
`cwAlgBasis k hq` and the standard basis of `k^{q+2}`. -/
noncomputable def cwMat₁ (q : ℕ) : Matrix (Fin (q + 2)) (Fin (q + 2)) (RatFunc k) :=
  Matrix.of fun r c ↦ Fin.lastCases (Fin.lastCases 0 (fun _ ↦ -(RatFunc.X ^ 3)) r)
    (Fin.cases (1 : RatFunc k) (fun j ↦ Fin.lastCases 0 (Fin.lastCases (RatFunc.X ^ 2)
      fun i ↦ if i = j then RatFunc.X - ((q : RatFunc k) - 1) * RatFunc.X ^ 2
        else RatFunc.X ^ 2) r)) c
private lemma cwMat₁_def (q : ℕ) : cwMat₁ k q = Matrix.of fun r c ↦ Fin.lastCases
    (Fin.lastCases 0 (fun _ ↦ -(RatFunc.X ^ 3)) r) (Fin.cases (1 : RatFunc k) (fun j ↦
      Fin.lastCases 0 (Fin.lastCases (RatFunc.X ^ 2) fun i ↦ if i = j then
        RatFunc.X - ((q : RatFunc k) - 1) * RatFunc.X ^ 2 else RatFunc.X ^ 2) r)) c := by rfl
@[simp] theorem cwMat₁_apply_cw0 (q : ℕ) (r : Fin (q + 2)) : cwMat₁ k q r (cw0 q) = 1 := by
  rw [cwMat₁_def]; simp [cwLastCases_cw0]
@[simp] theorem cwMat₁_castSucc_cw1 {q : ℕ} (i j : Fin q) : cwMat₁ k q i.castSucc.castSucc
    (cw1 j) = if i = j then RatFunc.X - ((q : RatFunc k) - 1) * RatFunc.X ^ 2
      else RatFunc.X ^ 2 := by rw [cwMat₁_def]; simp [cwLastCases_cw1]
@[simp] theorem cwMat₁_penult_cw1 {q : ℕ} (j : Fin q) : cwMat₁ k q (Fin.last q).castSucc
    (cw1 j) = RatFunc.X ^ 2 := by rw [cwMat₁_def]; simp [cwLastCases_cw1]
@[simp] theorem cwMat₁_last_cw1 {q : ℕ} (j : Fin q) : cwMat₁ k q (Fin.last (q + 1)) (cw1 j) =
    0 := by rw [cwMat₁_def]; simp [cwLastCases_cw1]
@[simp] theorem cwMat₁_castSucc_cw2 (q : ℕ) (i : Fin q) : cwMat₁ k q i.castSucc.castSucc
    (cw2 q) = -(RatFunc.X ^ 3) := by rw [cwMat₁_def]; simp [cwLastCases_cw2]
@[simp] theorem cwMat₁_penult_cw2 (q : ℕ) : cwMat₁ k q (Fin.last q).castSucc (cw2 q) =
    -(RatFunc.X ^ 3) := by rw [cwMat₁_def]; simp [cwLastCases_cw2]
@[simp] theorem cwMat₁_last_cw2 (q : ℕ) : cwMat₁ k q (Fin.last (q + 1)) (cw2 q) = 0 := by
  rw [cwMat₁_def]; simp [cwLastCases_cw2]

/-- Simplified degeneration matrix `M_2(ε)` (Eq. (3), lines 424–435). -/
noncomputable def cwMat₂ (q : ℕ) : Matrix (Fin (q + 2)) (Fin (q + 2)) (RatFunc k) :=
  Matrix.of fun r c ↦ Fin.lastCases (Fin.lastCases 0 (fun _ ↦ -(RatFunc.X ^ 3)) r)
    (Fin.cases (1 : RatFunc k) (fun j ↦ Fin.lastCases 0 (Fin.lastCases (RatFunc.X ^ 2)
      fun i ↦ if i = j then RatFunc.X else 0) r)) c
private lemma cwMat₂_def (q : ℕ) : cwMat₂ k q = Matrix.of fun r c ↦ Fin.lastCases
    (Fin.lastCases 0 (fun _ ↦ -(RatFunc.X ^ 3)) r) (Fin.cases (1 : RatFunc k) (fun j ↦
      Fin.lastCases 0 (Fin.lastCases (RatFunc.X ^ 2)
        fun i ↦ if i = j then RatFunc.X else 0) r)) c := by rfl
@[simp] theorem cwMat₂_apply_cw0 (q : ℕ) (r : Fin (q + 2)) : cwMat₂ k q r (cw0 q) = 1 := by
  rw [cwMat₂_def]; simp [cwLastCases_cw0]
@[simp] theorem cwMat₂_castSucc_cw1 {q : ℕ} (i j : Fin q) :
    cwMat₂ k q i.castSucc.castSucc (cw1 j) = if i = j then RatFunc.X else 0 := by
  rw [cwMat₂_def]; simp [cwLastCases_cw1]
@[simp] theorem cwMat₂_penult_cw1 {q : ℕ} (j : Fin q) : cwMat₂ k q (Fin.last q).castSucc
    (cw1 j) = RatFunc.X ^ 2 := by rw [cwMat₂_def]; simp [cwLastCases_cw1]
@[simp] theorem cwMat₂_last_cw1 {q : ℕ} (j : Fin q) : cwMat₂ k q (Fin.last (q + 1)) (cw1 j) =
    0 := by rw [cwMat₂_def]; simp [cwLastCases_cw1]
@[simp] theorem cwMat₂_castSucc_cw2 (q : ℕ) (i : Fin q) : cwMat₂ k q i.castSucc.castSucc
    (cw2 q) = -(RatFunc.X ^ 3) := by rw [cwMat₂_def]; simp [cwLastCases_cw2]
@[simp] theorem cwMat₂_penult_cw2 (q : ℕ) : cwMat₂ k q (Fin.last q).castSucc (cw2 q) =
    -(RatFunc.X ^ 3) := by rw [cwMat₂_def]; simp [cwLastCases_cw2]
@[simp] theorem cwMat₂_last_cw2 (q : ℕ) : cwMat₂ k q (Fin.last (q + 1)) (cw2 q) = 0 := by
  rw [cwMat₂_def]; simp [cwLastCases_cw2]

/-- Simplifying `id + O(ε)` change-of-basis matrix `P` with `cwMat₁ k q * P = cwMat₂ k q`. -/
noncomputable def cwSimplifyingMat (q : ℕ) : Matrix (Fin (q + 2)) (Fin (q + 2)) (RatFunc k) :=
  Matrix.of fun r c ↦ Fin.lastCases (cwVec₂ (RatFunc k) q r) (Fin.cases (cwVec₀ (RatFunc k) q r)
    (fun j ↦ Fin.lastCases 0 (Fin.cases 0 fun l ↦ ((if l = j then (1 : RatFunc k) else 0) -
      RatFunc.X) * (1 - (q : RatFunc k) * RatFunc.X)⁻¹) r)) c
theorem cwSimplifyingMat_def (q : ℕ) : cwSimplifyingMat k q =
    Matrix.of fun r c ↦ Fin.lastCases (cwVec₂ (RatFunc k) q r) (Fin.cases (cwVec₀ (RatFunc k) q r)
      (fun j ↦ Fin.lastCases 0 (Fin.cases 0 fun l ↦ ((if l = j then (1 : RatFunc k) else 0) -
        RatFunc.X) * (1 - (q : RatFunc k) * RatFunc.X)⁻¹) r)) c := by rfl
@[simp] theorem cwSimplifyingMat_apply_cw0 (q : ℕ) (r : Fin (q + 2)) :
    cwSimplifyingMat k q r (cw0 q) = cwVec₀ (RatFunc k) q r := by
  rw [cwSimplifyingMat_def]; simp [cwLastCases_cw0]
@[simp] theorem cwSimplifyingMat_apply_cw2 (q : ℕ) (r : Fin (q + 2)) :
    cwSimplifyingMat k q r (cw2 q) = cwVec₂ (RatFunc k) q r := by
  rw [cwSimplifyingMat_def]; simp [cwLastCases_cw2]
@[simp] theorem cwSimplifyingMat_cw0_cw1 {q : ℕ} (j : Fin q) : cwSimplifyingMat k q (cw0 q)
    (cw1 j) = 0 := by rw [cwSimplifyingMat_def]; simp [cwLastCases_cw1, cwLastCases_cw0]
@[simp] theorem cwSimplifyingMat_cw1_cw1 {q : ℕ} (l j : Fin q) :
    cwSimplifyingMat k q (cw1 l) (cw1 j) = ((if l = j then (1 : RatFunc k) else 0) - RatFunc.X) *
      (1 - (q : RatFunc k) * RatFunc.X)⁻¹ := by
  rw [cwSimplifyingMat_def]; simp [cwLastCases_cw1]
@[simp] theorem cwSimplifyingMat_cw2_cw1 {q : ℕ} (j : Fin q) : cwSimplifyingMat k q (cw2 q)
    (cw1 j) = 0 := by rw [cwSimplifyingMat_def]; simp [cwLastCases_cw1, cwLastCases_cw2]

private lemma cwU_reg (q : ℕ) : IsRegularAtZero (1 - (q : RatFunc k) * RatFunc.X) :=
  isRegularAtZero_one.sub ((isRegularAtZero_natCast q).mul isRegularAtZero_X)
private lemma cwU_eval (q : ℕ) : evalAtZero (1 - (q : RatFunc k) * RatFunc.X) = 1 := by
  rw [evalAtZero_sub isRegularAtZero_one ((isRegularAtZero_natCast q).mul isRegularAtZero_X),
    evalAtZero_one, evalAtZero_mul (isRegularAtZero_natCast q) isRegularAtZero_X]; simp
private lemma cwU_ne_zero (q : ℕ) : (1 - (q : RatFunc k) * RatFunc.X : RatFunc k) ≠ 0 :=
  ne_zero_of_evalAtZero_ne_zero (by rw [cwU_eval]; exact one_ne_zero)

/-- Matrix identity `M_1(ε) * P = M_2(ε)`. -/
theorem cwMat₁_mul_cwSimplifyingMat (q : ℕ) : cwMat₁ k q * cwSimplifyingMat k q = cwMat₂ k q := by
  have hU := cwU_ne_zero k q; have hU' : (1 - RatFunc.X * (q : RatFunc k) : RatFunc k) ≠ 0 := by
    rwa [mul_comm]
  ext r c; rw [Matrix.mul_apply, cwSum_eq]
  refine cwCol_cases (by simp) (fun j ↦ ?_) (by refine cwRow_cases ?_ ?_ ?_ r <;> simp) c
  have hcol (x : Fin q) : cwSimplifyingMat k q (cw1 x) (cw1 j) = (if x = j then
      (1 - (q : RatFunc k) * RatFunc.X)⁻¹ else 0) - RatFunc.X * (1 - (q : RatFunc k) * RatFunc.X)⁻¹
      := by simp only [cwSimplifyingMat_cw1_cw1]; split_ifs <;> ring
  simp only [cwSimplifyingMat_cw0_cw1, cwSimplifyingMat_cw2_cw1, mul_zero, zero_add, add_zero]
  refine cwRow_cases (fun i ↦ ?_) (by
    simp only [cwMat₁_penult_cw1, cwMat₂_penult_cw1, hcol, mul_sub, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; field_simp [hU, hU']) (by simp) r
  have hrow (x : Fin q) : cwMat₁ k q i.castSucc.castSucc (cw1 x) =
      (if i = x then RatFunc.X - (q : RatFunc k) * RatFunc.X ^ 2 else 0) + RatFunc.X ^ 2 := by
    simp only [cwMat₁_castSucc_cw1]; split_ifs <;> ring
  simp only [cwMat₂_castSucc_cw1, hrow, hcol, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]; split_ifs <;> field_simp [hU, hU'] <;> ring

/-- Explicit inverse `M_2(ε)⁻¹` of `cwMat₂ k q` over `RatFunc k`. -/
noncomputable def cwInvMat₂ (q : ℕ) : Matrix (Fin (q + 2)) (Fin (q + 2)) (RatFunc k) :=
  Matrix.of fun r c ↦ Fin.lastCases (Fin.lastCases ((RatFunc.X : RatFunc k)⁻¹ ^ 3) (Fin.lastCases
      (-((RatFunc.X : RatFunc k) ^ 3 * (1 - (q : RatFunc k) * RatFunc.X))⁻¹)
      fun _ ↦ ((RatFunc.X : RatFunc k) ^ 2 * (1 - (q : RatFunc k) * RatFunc.X))⁻¹) c)
    (Fin.cases (Fin.lastCases 1 (fun _ ↦ 0) c) (fun i ↦ Fin.lastCases 0 (Fin.lastCases
      (-((RatFunc.X : RatFunc k) * (1 - (q : RatFunc k) * RatFunc.X))⁻¹) fun l ↦
      (if i = l then (RatFunc.X : RatFunc k)⁻¹ else 0) +
        (1 - (q : RatFunc k) * RatFunc.X)⁻¹) c)) r
private lemma cwInvMat₂_def (q : ℕ) : cwInvMat₂ k q = Matrix.of fun r c ↦ Fin.lastCases
    (Fin.lastCases ((RatFunc.X : RatFunc k)⁻¹ ^ 3) (Fin.lastCases
      (-((RatFunc.X : RatFunc k) ^ 3 * (1 - (q : RatFunc k) * RatFunc.X))⁻¹)
      fun _ ↦ ((RatFunc.X : RatFunc k) ^ 2 * (1 - (q : RatFunc k) * RatFunc.X))⁻¹) c)
    (Fin.cases (Fin.lastCases 1 (fun _ ↦ 0) c) (fun i ↦ Fin.lastCases 0 (Fin.lastCases
      (-((RatFunc.X : RatFunc k) * (1 - (q : RatFunc k) * RatFunc.X))⁻¹) fun l ↦
      (if i = l then (RatFunc.X : RatFunc k)⁻¹ else 0) +
        (1 - (q : RatFunc k) * RatFunc.X)⁻¹) c)) r := by rfl
@[simp] theorem cwInvMat₂_cw0_castSucc (q : ℕ) (l : Fin q) :
    cwInvMat₂ k q (cw0 q) l.castSucc.castSucc = 0 := by rw [cwInvMat₂_def]; simp [cwLastCases_cw0]
@[simp] theorem cwInvMat₂_cw0_penult (q : ℕ) : cwInvMat₂ k q (cw0 q) (Fin.last q).castSucc =
    0 := by rw [cwInvMat₂_def]; simp [cwLastCases_cw0]
@[simp] theorem cwInvMat₂_cw0_last (q : ℕ) :
    cwInvMat₂ k q (cw0 q) (Fin.last (q + 1)) = 1 := by rw [cwInvMat₂_def]; simp [cwLastCases_cw0]
@[simp] theorem cwInvMat₂_cw1_castSucc {q : ℕ} (i l : Fin q) :
    cwInvMat₂ k q (cw1 i) l.castSucc.castSucc = (if i = l then (RatFunc.X : RatFunc k)⁻¹ else 0) +
      (1 - (q : RatFunc k) * RatFunc.X)⁻¹ := by rw [cwInvMat₂_def]; simp [cwLastCases_cw1]
@[simp] theorem cwInvMat₂_cw1_penult {q : ℕ} (i : Fin q) :
    cwInvMat₂ k q (cw1 i) (Fin.last q).castSucc = -((RatFunc.X : RatFunc k) *
      (1 - (q : RatFunc k) * RatFunc.X))⁻¹ := by rw [cwInvMat₂_def]; simp [cwLastCases_cw1]
@[simp] theorem cwInvMat₂_cw1_last {q : ℕ} (i : Fin q) :
    cwInvMat₂ k q (cw1 i) (Fin.last (q + 1)) = 0 := by rw [cwInvMat₂_def]; simp [cwLastCases_cw1]
@[simp] theorem cwInvMat₂_cw2_castSucc (q : ℕ) (l : Fin q) : cwInvMat₂ k q (cw2 q)
    l.castSucc.castSucc = ((RatFunc.X : RatFunc k) ^ 2 *
      (1 - (q : RatFunc k) * RatFunc.X))⁻¹ := by rw [cwInvMat₂_def]; simp [cwLastCases_cw2]
@[simp] theorem cwInvMat₂_cw2_penult (q : ℕ) : cwInvMat₂ k q (cw2 q) (Fin.last q).castSucc =
    -((RatFunc.X : RatFunc k) ^ 3 * (1 - (q : RatFunc k) * RatFunc.X))⁻¹ := by
  rw [cwInvMat₂_def]; simp [cwLastCases_cw2]
@[simp] theorem cwInvMat₂_cw2_last (q : ℕ) : cwInvMat₂ k q (cw2 q) (Fin.last (q + 1)) =
    (RatFunc.X : RatFunc k)⁻¹ ^ 3 := by rw [cwInvMat₂_def]; simp [cwLastCases_cw2]

theorem cwInvMat₂_mul_cwMat₂ (q : ℕ) : cwInvMat₂ k q * cwMat₂ k q = 1 := by
  have hX := RatFunc.X_ne_zero (K := k); have hU := cwU_ne_zero k q
  have hU' : (1 - RatFunc.X * (q : RatFunc k) : RatFunc k) ≠ 0 := by rwa [mul_comm]
  ext r c; rw [Matrix.mul_apply, cwRowSum_eq, Matrix.one_apply]; refine cwCol_cases ?_ ?_ ?_ r
  · refine cwCol_cases (by simp) (fun j ↦ ?_) (by simp) c
    rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp) (by simp)]; simp
  · intro i; refine cwCol_cases (by
      simp only [cwInvMat₂_cw1_castSucc, cwMat₂_apply_cw0, mul_one, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, cwInvMat₂_cw1_penult, cwInvMat₂_cw1_last, add_zero, cw1_ne_cw0]
      field_simp [hX, hU, hU']; ring) (fun j ↦ by
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [cwInvMat₂_cw1_castSucc, cwMat₂_castSucc_cw1, ↓reduceIte, cwInvMat₂_cw1_penult,
        cwMat₂_penult_cw1, cwInvMat₂_cw1_last, cwMat₂_last_cw1, mul_zero, add_zero, cw1_inj]
      split_ifs <;> field_simp [hX, hU, hU'] <;> ring) (by
      simp only [cwInvMat₂_cw1_castSucc, cwMat₂_castSucc_cw2, Finset.sum_add_distrib,
        ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, cwInvMat₂_cw1_penult, cwMat₂_penult_cw2,
        cwInvMat₂_cw1_last, cwMat₂_last_cw2, mul_zero, add_zero, cw1_ne_cw2]
      field_simp [hX, hU, hU']; ring) c
  · refine cwCol_cases (by simp only [cwInvMat₂_cw2_castSucc, cwMat₂_apply_cw0, mul_one,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, cwInvMat₂_cw2_penult, cwInvMat₂_cw2_last,
      cw2_ne_cw0, ↓reduceIte]; field_simp [hX, hU, hU']; ring) (fun j ↦ by
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [cwInvMat₂_cw2_castSucc, cwMat₂_castSucc_cw1, ↓reduceIte, cwInvMat₂_cw2_penult,
        cwMat₂_penult_cw1, cwInvMat₂_cw2_last, cwMat₂_last_cw1, mul_zero, add_zero, cw2_ne_cw1]
      field_simp [hX, hU, hU']; ring) (by
      simp only [cwInvMat₂_cw2_castSucc, cwMat₂_castSucc_cw2, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, cwInvMat₂_cw2_penult, cwMat₂_penult_cw2, cwInvMat₂_cw2_last,
        cwMat₂_last_cw2, mul_zero, add_zero, ↓reduceIte]; field_simp [hX, hU, hU']; ring) c

theorem cwMat₂_mul_cwInvMat₂ (q : ℕ) : cwMat₂ k q * cwInvMat₂ k q = 1 := by
  have h := cwInvMat₂_mul_cwMat₂ k q; rw [← Matrix.inv_eq_left_inv h]
  exact Matrix.mul_nonsing_inv (cwMat₂ k q) (Matrix.isUnit_det_of_left_inverse h)

private lemma toLin_baseChange_toEps {U W I J : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [Fintype I] [Fintype J] [DecidableEq I]
    (bU : Module.Basis I k U) (bW : Module.Basis J k W) (M : Matrix J I (RatFunc k)) (c : I) :
    Matrix.toLin (bU.baseChange (RatFunc k)) (bW.baseChange (RatFunc k)) M (toEps k (bU c)) =
      ∑ r : J, M r c • toEps k (bW r) := by
  rw [toEps_apply, ← Module.Basis.baseChange_apply, Matrix.toLin_self]
  simp [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul]

private lemma isOpLimitAtZero_toLin_id {V ι : Type*} [AddCommGroup V] [Module k V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) (M : Matrix ι ι (RatFunc k))
    (hreg : ∀ i j, IsRegularAtZero (M i j))
    (hev : ∀ i j, evalAtZero (M i j) = (1 : Matrix ι ι k) i j) : IsOpLimitAtZero
      (Matrix.toLin (b.baseChange (RatFunc k)) (b.baseChange (RatFunc k)) M) LinearMap.id := by
  rw [isOpLimitAtZero_iff]; intro v; rw [← b.sum_repr v, map_sum, map_sum, LinearMap.id_apply]
  refine HasLimitAtZero.sum Finset.univ fun j _ ↦ ?_
  rw [(toEps k).map_smul, LinearMap.map_smul_of_tower]; refine HasLimitAtZero.smul_scalar _ ?_
  rw [toLin_baseChange_toEps k b b M j, hasLimitAtZero_basis_sum_iff b]
  exact ⟨fun i ↦ hreg i j, by simp [hev, Matrix.one_apply]⟩

/-- Simplifying `id + O(ε)` endomorphism `cwSimplifyingOp` on `EpsSpace k (CWAlg k q)`. -/
noncomputable def cwSimplifyingOp {q : ℕ} (hq : 1 ≤ q) :
    EpsSpace k (CWAlg k q) →ₗ[RatFunc k] EpsSpace k (CWAlg k q) :=
  Matrix.toLin ((cwAlgBasis k hq).baseChange (RatFunc k))
    ((cwAlgBasis k hq).baseChange (RatFunc k)) (cwSimplifyingMat k q)

theorem isOpLimitAtZero_cwSimplifyingOp {q : ℕ} (hq : 1 ≤ q) :
    IsOpLimitAtZero (cwSimplifyingOp k hq) LinearMap.id := by
  have hUr := cwU_reg k q; have hUe := cwU_eval k q
  have hUinv_r : IsRegularAtZero ((1 - (q : RatFunc k) * RatFunc.X)⁻¹) := hUr.inv (by simp [hUe])
  have hUinv_e : evalAtZero ((1 - (q : RatFunc k) * RatFunc.X)⁻¹) = 1 := by
    rw [evalAtZero_inv hUr (by simp [hUe]), hUe, inv_one]
  have hr1 (l j : Fin q) : IsRegularAtZero (if l = j then (1 : RatFunc k) else 0) := by
    split_ifs <;> simp
  have he1 (l j : Fin q) : evalAtZero (if l = j then (1 : RatFunc k) else 0) =
      if l = j then 1 else 0 := by split_ifs <;> simp
  refine isOpLimitAtZero_toLin_id k (cwAlgBasis k hq) (cwSimplifyingMat k q) (fun i j ↦ by
    refine cwCol_cases ?_ ?_ ?_ j <;> (try intro l) <;> refine cwCol_cases ?_ ?_ ?_ i <;>
      (try intro m) <;> (try (simp; done))
    rw [cwSimplifyingMat_cw1_cw1]; exact ((hr1 _ _).sub isRegularAtZero_X).mul hUinv_r)
    (fun i j ↦ by
      refine cwCol_cases ?_ ?_ ?_ j <;> (try intro l) <;> refine cwCol_cases ?_ ?_ ?_ i <;>
        (try intro m) <;> (try (simp [Matrix.one_apply]; done))
      rw [cwSimplifyingMat_cw1_cw1, evalAtZero_mul ((hr1 _ _).sub isRegularAtZero_X) hUinv_r,
        evalAtZero_sub (hr1 _ _) isRegularAtZero_X, he1, evalAtZero_X, hUinv_e]
      simp [Matrix.one_apply])

/-- Invertible `id + O(ε)` equivalence on `EpsSpace k (CWAlg k q)` extending `cwSimplifyingOp`. -/
noncomputable def cwSimplifyingEquiv {q : ℕ} (hq : 1 ≤ q) :
    EpsSpace k (CWAlg k q) ≃ₗ[RatFunc k] EpsSpace k (CWAlg k q) :=
  (exists_linearEquiv_of_isOpLimitAtZero_id (isOpLimitAtZero_cwSimplifyingOp k hq)).choose
theorem cwSimplifyingEquiv_toLinearMap {q : ℕ} (hq : 1 ≤ q) :
    (cwSimplifyingEquiv k hq).toLinearMap = cwSimplifyingOp k hq :=
  (exists_linearEquiv_of_isOpLimitAtZero_id (isOpLimitAtZero_cwSimplifyingOp k hq)).choose_spec.1
theorem isOpLimitAtZero_cwSimplifyingEquiv_symm {q : ℕ} (hq : 1 ≤ q) :
    IsOpLimitAtZero (cwSimplifyingEquiv k hq).symm.toLinearMap LinearMap.id :=
  (exists_linearEquiv_of_isOpLimitAtZero_id (isOpLimitAtZero_cwSimplifyingOp k hq)).choose_spec.2

/-- Explicit `RatFunc k`-linear equivalence `S_2 : CWAlg(ε) ≃ k(ε)^{q+2}` given by `M_2(ε)`. -/
noncomputable def cwEquiv₂ {q : ℕ} (hq : 1 ≤ q) :
    EpsSpace k (CWAlg k q) ≃ₗ[RatFunc k] EpsSpace k (Fin (q + 2) → k) :=
  let bCW' := (cwAlgBasis k hq).baseChange (RatFunc k)
  let bFun' := (Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k)
  LinearEquiv.ofLinearMap (Matrix.toLin bCW' bFun' (cwMat₂ k q))
    (Matrix.toLin bFun' bCW' (cwInvMat₂ k q))
    (by rw [← Matrix.toLin_mul bFun' bCW' bFun', cwMat₂_mul_cwInvMat₂, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul bCW' bFun' bCW', cwInvMat₂_mul_cwMat₂, Matrix.toLin_one])
theorem cwEquiv₂_toLinearMap {q : ℕ} (hq : 1 ≤ q) :
    (cwEquiv₂ k hq).toLinearMap = Matrix.toLin ((cwAlgBasis k hq).baseChange (RatFunc k))
      ((Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k)) (cwMat₂ k q) := by rfl
theorem cwEquiv₂_symm_toLinearMap {q : ℕ} (hq : 1 ≤ q) : (cwEquiv₂ k hq).symm.toLinearMap =
    Matrix.toLin ((Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k))
      ((cwAlgBasis k hq).baseChange (RatFunc k)) (cwInvMat₂ k q) := by rfl

/-- Explicit `RatFunc k`-linear equivalence `S_1 : CWAlg(ε) ≃ k(ε)^{q+2}` given by `M_1(ε)`. -/
noncomputable def cwEquiv₁ {q : ℕ} (hq : 1 ≤ q) :
    EpsSpace k (CWAlg k q) ≃ₗ[RatFunc k] EpsSpace k (Fin (q + 2) → k) :=
  (cwSimplifyingEquiv k hq).symm.trans (cwEquiv₂ k hq)
theorem cwEquiv₁_toLinearMap {q : ℕ} (hq : 1 ≤ q) :
    (cwEquiv₁ k hq).toLinearMap = Matrix.toLin ((cwAlgBasis k hq).baseChange (RatFunc k))
      ((Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k)) (cwMat₁ k q) := by
  let bCW' := (cwAlgBasis k hq).baseChange (RatFunc k)
  let bFun' := (Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k)
  have hcomp : Matrix.toLin bCW' bFun' (cwMat₁ k q) ∘ₗ (cwSimplifyingEquiv k hq).toLinearMap =
      (cwEquiv₂ k hq).toLinearMap := by
    rw [cwSimplifyingEquiv_toLinearMap, cwSimplifyingOp, ← Matrix.toLin_mul bCW' bCW' bFun',
      cwMat₁_mul_cwSimplifyingMat, cwEquiv₂_toLinearMap]
  change (cwEquiv₂ k hq).toLinearMap ∘ₗ (cwSimplifyingEquiv k hq).symm.toLinearMap = _
  rw [← hcomp, LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]

private lemma toEps_mul {A : Type*} [Ring A] [Algebra k A] (x y : A) :
    toEps k x * toEps k y = toEps k (x * y) := by
  rw [← bilinEps_algMulBilin, bilinEps_toEps, algMulBilin_apply]
private lemma toEps_piSingle_mul (n : ℕ) (r s : Fin n) :
    toEps k (Pi.single r 1 : Fin n → k) * toEps k (Pi.single s 1 : Fin n → k) =
      if r = s then toEps k (Pi.single r 1 : Fin n → k) else 0 := by
  rw [toEps_mul]; split_ifs with h
  · subst h; rw [← Pi.single_mul, one_mul]
  · rw [← map_zero (toEps k)]; congr 1; ext t
    by_cases ht : t = r <;> simp [Pi.single_apply, ht, h]
private lemma cwEquiv₂_toEps_cwAlgBasis {q : ℕ} (hq : 1 ≤ q) (c : Fin (q + 2)) :
    cwEquiv₂ k hq (toEps k (cwAlgBasis k hq c)) =
      ∑ r, cwMat₂ k q r c • toEps k (Pi.single r 1 : Fin (q + 2) → k) := by
  change (cwEquiv₂ k hq).toLinearMap (toEps k (cwAlgBasis k hq c)) = _; rw [cwEquiv₂_toLinearMap]
  simpa [Pi.basisFun_apply] using
    toLin_baseChange_toEps k (cwAlgBasis k hq) (Pi.basisFun k (Fin (q + 2))) (cwMat₂ k q) c
private lemma cwEquiv₂_toEps_one {q : ℕ} (hq : 1 ≤ q) :
    cwEquiv₂ k hq (toEps k (1 : CWAlg k q)) = (1 : EpsSpace k (Fin (q + 2) → k)) := by
  rw [← cwAlgBasis_cw0 k hq, cwEquiv₂_toEps_cwAlgBasis]
  have hsum : (∑ r : Fin (q + 2), (Pi.single r (1 : k) : Fin (q + 2) → k)) = 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  simp only [cwMat₂_apply_cw0, one_smul, ← map_sum, hsum]; rw [toEps_apply]
  exact (Algebra.TensorProduct.one_def (R := k) (A := RatFunc k) (B := Fin (q + 2) → k)).symm
private lemma cwEquiv₂_toEps_cw1 {q : ℕ} (hq : 1 ≤ q) (m : Fin q) :
    cwEquiv₂ k hq (toEps k (cwAlgBasis k hq (cw1 m))) =
      (RatFunc.X : RatFunc k) • toEps k (Pi.single m.castSucc.castSucc 1 : Fin (q + 2) → k) +
        (RatFunc.X ^ 2 : RatFunc k) •
          toEps k (Pi.single (Fin.last q).castSucc 1 : Fin (q + 2) → k) := by
  rw [cwEquiv₂_toEps_cwAlgBasis, cwRowSum_eq]; simp [Finset.sum_ite_eq']

theorem hasLimitAtZero_cwEquiv₂ {q : ℕ} (hq : 1 ≤ q) (x y : CWAlg k q) :
    HasLimitAtZero ((cwEquiv₂ k hq).symm (bilinEps (piMulBilin k (q + 2))
      (cwEquiv₂ k hq (toEps k x)) (cwEquiv₂ k hq (toEps k y)))) (x * y) := by
  let bCW := cwAlgBasis k hq; let bFun := Pi.basisFun k (Fin (q + 2))
  have hinv (r : Fin (q + 2)) :
      (cwEquiv₂ k hq).symm (toEps k (Pi.single r 1 : Fin (q + 2) → k)) =
        ∑ c, cwInvMat₂ k q c r • toEps k (bCW c) := by
    rw [show (Pi.single r (1 : k) : Fin (q + 2) → k) = bFun r by simp [bFun]]
    change (cwEquiv₂ k hq).symm.toLinearMap (toEps k (bFun r)) = _
    rw [cwEquiv₂_symm_toLinearMap]
    simpa [bFun, Pi.basisFun_apply] using toLin_baseChange_toEps k bFun bCW (cwInvMat₂ k q) r
  let u0 : Fin (q + 2) → k := fun r ↦ if r = Fin.last (q + 1) then 0 else 1
  have hu0_idem : u0 * u0 = u0 := by ext s; by_cases hs : s = Fin.last (q + 1) <;> simp [u0, hs]
  have hu0_single {r : Fin (q + 2)} (hr : r ≠ Fin.last (q + 1)) :
      u0 * (Pi.single r 1 : Fin (q + 2) → k) = Pi.single r 1 := by
    ext s; by_cases hs : s = r <;> simp [u0, hs, hr]
  have h1q (i : Fin q) : i.castSucc.castSucc ≠ (Fin.last q).castSucc :=
    ne_of_apply_ne Fin.val i.isLt.ne
  have h1l (i : Fin q) : i.castSucc.castSucc ≠ Fin.last (q + 1) :=
    ne_of_apply_ne Fin.val (Nat.lt_succ_of_lt i.isLt).ne
  have hql : (Fin.last q).castSucc ≠ Fin.last (q + 1) := ne_of_apply_ne Fin.val q.lt_succ_self.ne
  have hcol2 :
      cwEquiv₂ k hq (toEps k (bCW (cw2 q))) = -(RatFunc.X ^ 3 : RatFunc k) • toEps k u0 := by
    have hu : (∑ i : Fin q, (Pi.single i.castSucc.castSucc 1 : Fin (q + 2) → k)) +
        Pi.single (Fin.last q).castSucc 1 = u0 := funext fun r ↦ cwRow_cases (fun i ↦ by
      simp only [u0, Finset.sum_apply, Pi.add_apply, Pi.single_apply, h1q i, h1l i, ↓reduceIte,
        add_zero]
      rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [Fin.ext_iff, Fin.val_ne_of_ne hj.symm])
        (by simp)]; simp)
      (by simp [u0, Finset.sum_apply, hql, fun i : Fin q ↦ (h1q i).symm])
      (by simp [u0, Finset.sum_apply, hql.symm, fun i : Fin q ↦ (h1l i).symm]) r
    rw [cwEquiv₂_toEps_cwAlgBasis, cwRowSum_eq]
    simp only [cwMat₂_castSucc_cw2, cwMat₂_penult_cw2, cwMat₂_last_cw2, zero_smul, add_zero,
      ← Finset.smul_sum, ← smul_add, ← map_sum, ← map_add, hu]
  have hX := RatFunc.X_ne_zero (K := k); have hU := cwU_ne_zero k q
  have hU' : (1 - RatFunc.X * (q : RatFunc k) : RatFunc k) ≠ 0 := by rwa [mul_comm]
  have hXr := isRegularAtZero_X (k := k); have hUr := cwU_reg k q; have hUe := cwU_eval k q
  have hUinv_r : IsRegularAtZero ((1 - (q : RatFunc k) * RatFunc.X)⁻¹) := hUr.inv (by simp [hUe])
  have hUinv_e : evalAtZero ((1 - (q : RatFunc k) * RatFunc.X)⁻¹) = 1 := by
    rw [evalAtZero_inv hUr (by simp [hUe]), hUe, inv_one]
  have hlim_q4 : HasLimitAtZero ((RatFunc.X : RatFunc k) ^ 4 •
      (cwEquiv₂ k hq).symm (toEps k (Pi.single (Fin.last q).castSucc 1 : Fin (q + 2) → k))) 0 := by
    rw [hinv, Finset.smul_sum]; simp_rw [smul_smul]; rw [hasLimitAtZero_basis_sum_iff bCW]
    have hq1 (l : Fin q) : (RatFunc.X : RatFunc k) ^ 4 * cwInvMat₂ k q (cw1 l)
        (Fin.last q).castSucc = -(RatFunc.X ^ 3) * (1 - (q : RatFunc k) * RatFunc.X)⁻¹ := by
      simp only [cwInvMat₂_cw1_penult]; field_simp [hX, hU, hU']
    have hq2 : (RatFunc.X : RatFunc k) ^ 4 * cwInvMat₂ k q (cw2 q) (Fin.last q).castSucc =
        -RatFunc.X * (1 - (q : RatFunc k) * RatFunc.X)⁻¹ := by
      simp only [cwInvMat₂_cw2_penult]; field_simp [hX, hU, hU']
    exact ⟨fun c ↦ cwCol_cases (by simp) (fun l ↦ hq1 l ▸ (hXr.pow 3).neg.mul hUinv_r)
        (hq2 ▸ hXr.neg.mul hUinv_r) c, (Finset.sum_eq_zero fun c _ ↦ cwCol_cases (by simp)
      (fun l ↦ by rw [hq1 l, evalAtZero_mul (hXr.pow 3).neg hUinv_r, evalAtZero_neg,
        evalAtZero_pow hXr, evalAtZero_X]; simp)
      (by rw [hq2, evalAtZero_mul hXr.neg hUinv_r, evalAtZero_neg, evalAtZero_X]; simp) c).symm⟩
  have hlim_i2 (i : Fin q) : HasLimitAtZero ((RatFunc.X : RatFunc k) ^ 2 •
      (cwEquiv₂ k hq).symm (toEps k (Pi.single i.castSucc.castSucc 1 : Fin (q + 2) → k)))
        (bCW (cw2 q)) := by
    rw [hinv, Finset.smul_sum]; simp_rw [smul_smul]; rw [hasLimitAtZero_basis_sum_iff bCW]
    have hi1 (l : Fin q) : (RatFunc.X : RatFunc k) ^ 2 * cwInvMat₂ k q (cw1 l)
        i.castSucc.castSucc = (if l = i then RatFunc.X else 0) +
          RatFunc.X ^ 2 * (1 - (q : RatFunc k) * RatFunc.X)⁻¹ := by
      simp only [cwInvMat₂_cw1_castSucc]; split_ifs <;> field_simp [hX, hU, hU']; ring
    have hi2 : (RatFunc.X : RatFunc k) ^ 2 * cwInvMat₂ k q (cw2 q) i.castSucc.castSucc =
        (1 - (q : RatFunc k) * RatFunc.X)⁻¹ := by
      simp only [cwInvMat₂_cw2_castSucc]; field_simp [hX, hU, hU']
    have hr_ite (l : Fin q) : IsRegularAtZero (if l = i then (RatFunc.X : RatFunc k) else 0) := by
      split_ifs <;> simp [hXr]
    refine ⟨fun c ↦ cwCol_cases (by simp)
      (fun l ↦ hi1 l ▸ (hr_ite l).add ((hXr.pow 2).mul hUinv_r)) (hi2 ▸ hUinv_r) c, ?_⟩
    rw [cwSum_eq]; simp only [cwInvMat₂_cw0_castSucc, mul_zero, evalAtZero_zero, zero_smul, hi2,
      hUinv_e, one_smul, zero_add]
    rw [Finset.sum_eq_zero fun l _ ↦ by
      rw [hi1 l, evalAtZero_add (hr_ite l) ((hXr.pow 2).mul hUinv_r),
        evalAtZero_mul (hXr.pow 2) hUinv_r, evalAtZero_pow hXr, evalAtZero_X]
      split_ifs <;> simp, zero_add]
  have hnegX3 (z : CWAlg k q) :
      HasLimitAtZero ((cwEquiv₂ k hq).symm ((-(RatFunc.X : RatFunc k) ^ 3) •
        cwEquiv₂ k hq (toEps k z))) 0 := by
    rw [map_smul, (cwEquiv₂ k hq).symm_apply_apply]
    simpa [evalAtZero_pow hXr] using (hasLimitAtZero_toEps z).smul_ratFunc (hXr.pow 3).neg
  have h12 (i : Fin q) : HasLimitAtZero ((cwEquiv₂ k hq).symm (cwEquiv₂ k hq (toEps k (bCW (cw1 i)))
      * cwEquiv₂ k hq (toEps k (bCW (cw2 q))))) (bCW (cw1 i) * bCW (cw2 q)) := by
    have hprod : cwEquiv₂ k hq (toEps k (bCW (cw1 i))) * cwEquiv₂ k hq (toEps k (bCW (cw2 q))) =
        (-(RatFunc.X : RatFunc k) ^ 3) • cwEquiv₂ k hq (toEps k (bCW (cw1 i))) := by
      rw [cwEquiv₂_toEps_cw1, hcol2, add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, toEps_mul, toEps_mul, mul_comm (Pi.single i.castSucc.castSucc 1),
        mul_comm (Pi.single (Fin.last q).castSucc 1), hu0_single (h1l i), hu0_single hql,
        smul_smul, smul_smul, mul_comm _ (-(RatFunc.X : RatFunc k) ^ 3),
        mul_comm _ (-(RatFunc.X : RatFunc k) ^ 3), ← smul_smul, ← smul_smul, ← smul_add]
    rw [hprod, show bCW (cw1 i) * bCW (cw2 q) = 0 by simp [bCW, cwAlgGen_mul_sq_zero]]
    exact hnegX3 _
  have h0L (z : CWAlg k q) : HasLimitAtZero ((cwEquiv₂ k hq).symm
      (cwEquiv₂ k hq (toEps k (bCW (cw0 q))) * cwEquiv₂ k hq (toEps k z))) (bCW (cw0 q) * z) := by
    rw [cwAlgBasis_cw0, cwEquiv₂_toEps_one, one_mul, one_mul, (cwEquiv₂ k hq).symm_apply_apply]
    exact hasLimitAtZero_toEps _
  have hbasis (c₁ c₂ : Fin (q + 2)) : HasLimitAtZero ((cwEquiv₂ k hq).symm
      (cwEquiv₂ k hq (toEps k (bCW c₁)) * cwEquiv₂ k hq (toEps k (bCW c₂)))) (bCW c₁ * bCW c₂) := by
    refine cwCol_cases (h0L _)
      (fun i ↦ cwCol_cases (by rw [mul_comm (cwEquiv₂ k hq _), mul_comm (bCW _)]; exact h0L _)
        (fun j ↦ ?_) (h12 i) c₂)
      (cwCol_cases (by rw [mul_comm (cwEquiv₂ k hq _), mul_comm (bCW _)]; exact h0L _)
        (fun j ↦ by rw [mul_comm (cwEquiv₂ k hq _), mul_comm (bCW _)]; exact h12 j) (by
        have hprod : cwEquiv₂ k hq (toEps k (bCW (cw2 q))) *
            cwEquiv₂ k hq (toEps k (bCW (cw2 q))) =
            (-(RatFunc.X : RatFunc k) ^ 3) • cwEquiv₂ k hq (toEps k (bCW (cw2 q))) := by
          rw [hcol2, smul_mul_assoc, mul_smul_comm, toEps_mul, hu0_idem, smul_smul]
        rw [hprod, show bCW (cw2 q) * bCW (cw2 q) = 0 by simp [bCW, cwAlgGen_sq_mul_sq_zero]]
        exact hnegX3 _) c₂) c₁
    have hmul : cwEquiv₂ k hq (toEps k (bCW (cw1 i))) * cwEquiv₂ k hq (toEps k (bCW (cw1 j))) =
        (if i = j then (RatFunc.X : RatFunc k) ^ 2 •
            toEps k (Pi.single i.castSucc.castSucc 1 : Fin (q + 2) → k) else 0) +
          (RatFunc.X : RatFunc k) ^ 4 •
            toEps k (Pi.single (Fin.last q).castSucc 1 : Fin (q + 2) → k) := by
      rw [cwEquiv₂_toEps_cw1, cwEquiv₂_toEps_cw1, add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, toEps_piSingle_mul,
        show (i.castSucc.castSucc = j.castSucc.castSucc) ↔ i = j by simp [Fin.ext_iff],
        h1q i, (h1q j).symm, ↓reduceIte, smul_zero, add_zero, zero_add]
      split_ifs with hij
      · subst hij; congr 2 <;> ring
      · congr 1; ring
    by_cases hij : i = j
    · subst hij; rw [hmul]; simp only [↓reduceIte, map_add, map_smul]
      simpa [bCW, ← pow_two, cwAlgGen_sq_eq k i ⟨0, hq⟩] using (hlim_i2 i).add hlim_q4
    · rw [hmul]; simp only [hij, ↓reduceIte, zero_add, map_smul]
      simpa [bCW, cwAlgGen_mul_ne k hij] using hlim_q4
  have hS₂ (c : k) (z) : cwEquiv₂ k hq (c • z) = c • cwEquiv₂ k hq z :=
    (cwEquiv₂ k hq).toLinearMap.map_smul_of_tower c z
  have hS₂' (c : k) (z) : (cwEquiv₂ k hq).symm (c • z) = c • (cwEquiv₂ k hq).symm z :=
    (cwEquiv₂ k hq).symm.toLinearMap.map_smul_of_tower c z
  rw [← bCW.sum_repr x]; simp only [map_sum, LinearMap.map_smul_of_tower, hS₂, hS₂',
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul, smul_mul_assoc]
  refine HasLimitAtZero.sum Finset.univ fun c₁ _ ↦ HasLimitAtZero.smul_scalar _ ?_
  rw [← bCW.sum_repr y]
  simp only [map_sum, LinearMap.map_smul_of_tower, hS₂, hS₂', Finset.mul_sum, mul_smul_comm]
  refine HasLimitAtZero.sum Finset.univ fun c₂ _ ↦ HasLimitAtZero.smul_scalar _ ?_
  simpa [piMulBilin_def, bilinEps_algMulBilin] using hbasis c₁ c₂

theorem isDegenerationOp_cwEquiv₂ {q : ℕ} (hq : 1 ≤ q) :
    IsDegenerationOp (algTensor k (CWAlg k q)) (piAlgTensor k (q + 2))
      (epsTranspose (cwEquiv₂ k hq).toLinearMap) (epsTranspose (cwEquiv₂ k hq).toLinearMap)
      (cwEquiv₂ k hq).symm.toLinearMap := by
  rw [piAlgTensor_def, algTensor_def, algTensor_def, ← piMulBilin_def,
    isDegenerationOp_bilinEquivTensor_iff]
  intro x y; rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, algMulBilin_apply]
  convert hasLimitAtZero_cwEquiv₂ k hq x y

private lemma isDegenerationOp_trans_cwEquiv₂ {q : ℕ} (hq : 1 ≤ q)
    (Q : EpsSpace k (CWAlg k q) ≃ₗ[RatFunc k] EpsSpace k (CWAlg k q))
    (hQ : IsOpLimitAtZero Q.toLinearMap LinearMap.id)
    (hQ' : IsOpLimitAtZero Q.symm.toLinearMap LinearMap.id) :
    IsDegenerationOp (algTensor k (CWAlg k q)) (piAlgTensor k (q + 2))
      (epsTranspose (Q.trans (cwEquiv₂ k hq)).toLinearMap)
      (epsTranspose (Q.trans (cwEquiv₂ k hq)).toLinearMap)
      (Q.trans (cwEquiv₂ k hq)).symm.toLinearMap := by
  have htr : IsOpLimitAtZero (epsTransposeEquiv Q).toLinearMap LinearMap.id := by
    rw [epsTransposeEquiv_toLinearMap]; exact hQ.epsTranspose
  have hg : (epsTransposeEquiv Q, epsTransposeEquiv Q, Q.symm) ∈ epsPerturbGroup k
      (Module.Dual k (CWAlg k q)) (Module.Dual k (CWAlg k q)) (CWAlg k q) :=
    mem_epsPerturbGroup_iff.mpr ⟨htr, htr, hQ'⟩
  have h := (isDegenerationOp_cwEquiv₂ k hq).act_epsPerturbGroup hg
  dsimp only at h; rwa [epsTransposeEquiv_toLinearMap, ← epsTranspose_comp] at h

private lemma hasLimitAtZero_of_isDegenerationOp {q : ℕ}
    {S : EpsSpace k (CWAlg k q) ≃ₗ[RatFunc k] EpsSpace k (Fin (q + 2) → k)}
    (h : IsDegenerationOp (algTensor k (CWAlg k q)) (piAlgTensor k (q + 2))
      (epsTranspose S.toLinearMap) (epsTranspose S.toLinearMap) S.symm.toLinearMap)
    (x y : CWAlg k q) : HasLimitAtZero
      (S.symm (bilinEps (piMulBilin k (q + 2)) (S (toEps k x)) (S (toEps k y)))) (x * y) := by
  rw [piAlgTensor_def, algTensor_def, algTensor_def, ← piMulBilin_def,
    isDegenerationOp_bilinEquivTensor_iff] at h
  have hxy := h x y; rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, algMulBilin_apply] at hxy
  convert hxy

theorem isDegenerationOp_cwEquiv₁ {q : ℕ} (hq : 1 ≤ q) :
    IsDegenerationOp (algTensor k (CWAlg k q)) (piAlgTensor k (q + 2))
      (epsTranspose (cwEquiv₁ k hq).toLinearMap) (epsTranspose (cwEquiv₁ k hq).toLinearMap)
      (cwEquiv₁ k hq).symm.toLinearMap :=
  isDegenerationOp_trans_cwEquiv₂ k hq (cwSimplifyingEquiv k hq).symm
    (isOpLimitAtZero_cwSimplifyingEquiv_symm k hq) (by
      rw [LinearEquiv.symm_symm, cwSimplifyingEquiv_toLinearMap]
      exact isOpLimitAtZero_cwSimplifyingOp k hq)
theorem hasLimitAtZero_cwEquiv₁ {q : ℕ} (hq : 1 ≤ q) (x y : CWAlg k q) :
    HasLimitAtZero ((cwEquiv₁ k hq).symm (bilinEps (piMulBilin k (q + 2))
      (cwEquiv₁ k hq (toEps k x)) (cwEquiv₁ k hq (toEps k y)))) (x * y) :=
  hasLimitAtZero_of_isDegenerationOp k (isDegenerationOp_cwEquiv₁ k hq) x y

/-- Over any infinite field `k` and `1 ≤ q`, `CWAlg k q` is a smoothable algebra. -/
theorem isSmoothableAlgebra_cwAlg [Infinite k] {q : ℕ} (hq : 1 ≤ q) :
    IsSmoothableAlgebra k (CWAlg k q) := by
  rw [isSmoothableAlgebra_def, finrank_cwAlg k hq]
  exact isAlgDegeneration_of_exists_epsLinearEquiv ⟨cwEquiv₂ k hq, fun x y ↦ by
    rw [algMulBilin_apply]; convert hasLimitAtZero_cwEquiv₂ k hq x y⟩
/-- Over any algebraically closed field `k` and `1 ≤ q`, `algTensor k (CWAlg k q)` has minimal
border rank. -/
theorem hasMinimalBorderRank_algTensor_cwAlg [IsAlgClosed k] {q : ℕ} (hq : 1 ≤ q) :
    HasMinimalBorderRank (algTensor k (CWAlg k q)) := by
  rw [algTensor_def, hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin
    (algMulBilin_def k (CWAlg k q) ▸ isUnitalBilin_mul)]
  exact (isSmoothableAlgebra_cwAlg k hq).isSmoothableBilin

/-- The `q + 2` evaluation points in `k(ε)^q` read from the middle columns of `M_2(ε)`. -/
noncomputable def cwEvalPt (q : ℕ) : Fin (q + 2) → (Fin q → RatFunc k) :=
  Fin.lastCases 0 (Fin.lastCases (fun _ ↦ RatFunc.X ^ 2) fun i ↦ Pi.single i RatFunc.X)
theorem cwEvalPt_def (q : ℕ) : cwEvalPt k q = Fin.lastCases 0
    (Fin.lastCases (fun _ ↦ RatFunc.X ^ 2) fun i ↦ Pi.single i RatFunc.X) := by rfl
@[simp] theorem cwEvalPt_castSucc {q : ℕ} (i : Fin q) :
    cwEvalPt k q i.castSucc.castSucc = Pi.single i RatFunc.X := by simp [cwEvalPt_def]
@[simp] theorem cwEvalPt_penult (q : ℕ) :
    cwEvalPt k q (Fin.last q).castSucc = fun _ ↦ RatFunc.X ^ 2 := by simp [cwEvalPt_def]
@[simp] theorem cwEvalPt_last (q : ℕ) :
    cwEvalPt k q (Fin.last (q + 1)) = 0 := by simp [cwEvalPt_def]

/-- Evaluation matrix at `cwEvalPt k q` of polynomials `a₀ + ∑ a₁ j x_j + a₂ x_0^2`. -/
noncomputable def cwEvalMatAlg {q : ℕ} (hq : 1 ≤ q) :
    Matrix (Fin (q + 2)) (Fin (q + 2)) (RatFunc k) :=
  Matrix.of fun r c ↦ Fin.lastCases (Fin.lastCases 0 (Fin.lastCases (RatFunc.X ^ 4)
    fun i ↦ if i = ⟨0, hq⟩ then RatFunc.X ^ 2 else 0) r)
    (Fin.cases (1 : RatFunc k) (fun j ↦ cwEvalPt k q r j)) c
theorem cwEvalMatAlg_def {q : ℕ} (hq : 1 ≤ q) : cwEvalMatAlg k hq =
    Matrix.of fun r c ↦ Fin.lastCases (Fin.lastCases 0 (Fin.lastCases (RatFunc.X ^ 4)
      fun i ↦ if i = ⟨0, hq⟩ then RatFunc.X ^ 2 else 0) r)
      (Fin.cases (1 : RatFunc k) (fun j ↦ cwEvalPt k q r j)) c := by rfl
@[simp] theorem cwEvalMatAlg_apply_cw0 {q : ℕ} (hq : 1 ≤ q) (r : Fin (q + 2)) :
    cwEvalMatAlg k hq r (cw0 q) = 1 := by rw [cwEvalMatAlg_def]; simp [cwLastCases_cw0]
@[simp] theorem cwEvalMatAlg_apply_cw1 {q : ℕ} (hq : 1 ≤ q) (r : Fin (q + 2)) (j : Fin q) :
    cwEvalMatAlg k hq r (cw1 j) = cwEvalPt k q r j := by
  rw [cwEvalMatAlg_def]; simp [cwLastCases_cw1]
@[simp] theorem cwEvalMatAlg_castSucc_cw2 {q : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    cwEvalMatAlg k hq i.castSucc.castSucc (cw2 q) = if i = ⟨0, hq⟩ then RatFunc.X ^ 2 else 0 := by
  rw [cwEvalMatAlg_def]; simp [cwLastCases_cw2]
@[simp] theorem cwEvalMatAlg_penult_cw2 {q : ℕ} (hq : 1 ≤ q) :
    cwEvalMatAlg k hq (Fin.last q).castSucc (cw2 q) = RatFunc.X ^ 4 := by
  rw [cwEvalMatAlg_def]; simp [cwLastCases_cw2]
@[simp] theorem cwEvalMatAlg_last_cw2 {q : ℕ} (hq : 1 ≤ q) :
    cwEvalMatAlg k hq (Fin.last (q + 1)) (cw2 q) = 0 := by
  rw [cwEvalMatAlg_def]; simp [cwLastCases_cw2]

theorem cwEvalMatAlg_mulVec_eq_eval {q : ℕ} (hq : 1 ≤ q) (a : Fin (q + 2) → RatFunc k)
    (r : Fin (q + 2)) : (cwEvalMatAlg k hq).mulVec a r = MvPolynomial.eval (cwEvalPt k q r)
      (MvPolynomial.C (a (cw0 q)) + (∑ j : Fin q, MvPolynomial.C (a (cw1 j)) * MvPolynomial.X j) +
        MvPolynomial.C (a (cw2 q)) * MvPolynomial.X ⟨0, hq⟩ ^ 2) := by
  rw [Matrix.mulVec, dotProduct, cwSum_eq]
  simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    cwEvalMatAlg_apply_cw0, cwEvalMatAlg_apply_cw1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring)
    (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)) (cwRow_cases (fun i ↦ ?_) ?_ (by simp) r)
  · simp only [cwEvalMatAlg_castSucc_cw2, cwEvalPt_castSucc]
    by_cases hi : i = ⟨0, hq⟩ <;> simp [hi, mul_comm]
  · simp only [cwEvalMatAlg_penult_cw2, cwEvalPt_penult]; ring

private noncomputable def cwEvalPerturbOp {q : ℕ} (hq : 1 ≤ q) :
    EpsSpace k (CWAlg k q) →ₗ[RatFunc k] EpsSpace k (CWAlg k q) :=
  (cwEquiv₂ k hq).symm.toLinearMap ∘ₗ Matrix.toLin ((cwAlgBasis k hq).baseChange (RatFunc k))
    ((Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k)) (cwEvalMatAlg k hq)
private lemma isOpLimitAtZero_cwEvalPerturbOp {q : ℕ} (hq : 1 ≤ q) :
    IsOpLimitAtZero (cwEvalPerturbOp k hq) LinearMap.id := by
  let bCW := cwAlgBasis k hq; let bFun := Pi.basisFun k (Fin (q + 2))
  rw [isOpLimitAtZero_iff]; intro v; rw [← bCW.sum_repr v, map_sum, map_sum, LinearMap.id_apply]
  refine HasLimitAtZero.sum Finset.univ fun c _ ↦ ?_
  rw [(toEps k).map_smul, LinearMap.map_smul_of_tower]; refine HasLimitAtZero.smul_scalar _ ?_
  have heval (c' : Fin (q + 2)) : cwEvalPerturbOp k hq (toEps k (bCW c')) = (cwEquiv₂ k hq).symm
      (∑ r, cwEvalMatAlg k hq r c' • toEps k (Pi.single r 1 : Fin (q + 2) → k)) := by
    simp only [cwEvalPerturbOp, LinearMap.comp_apply, LinearEquiv.coe_coe]; congr 1
    simpa [bFun, Pi.basisFun_apply] using toLin_baseChange_toEps k bCW bFun (cwEvalMatAlg k hq) c'
  refine cwCol_cases (by
    rw [heval, show (∑ r, cwEvalMatAlg k hq r (cw0 q) •
        toEps k (Pi.single r 1 : Fin (q + 2) → k)) = cwEquiv₂ k hq (toEps k (bCW (cw0 q))) by
      rw [cwEquiv₂_toEps_cwAlgBasis]; simp, (cwEquiv₂ k hq).symm_apply_apply]
    exact hasLimitAtZero_toEps _) (fun j ↦ by
    rw [heval, show (∑ r, cwEvalMatAlg k hq r (cw1 j) •
        toEps k (Pi.single r 1 : Fin (q + 2) → k)) = cwEquiv₂ k hq (toEps k (bCW (cw1 j))) by
      rw [cwEquiv₂_toEps_cwAlgBasis, cwRowSum_eq, cwRowSum_eq, Finset.sum_eq_single j
        (fun i _ hi ↦ by simp [hi.symm]) (by simp)]; simp [Finset.sum_ite_eq'],
      (cwEquiv₂ k hq).symm_apply_apply]; exact hasLimitAtZero_toEps _) ?_ c
  have hne0q : (⟨0, hq⟩ : Fin q).castSucc.castSucc ≠ (Fin.last q).castSucc :=
    ne_of_apply_ne Fin.val (⟨0, hq⟩ : Fin q).isLt.ne
  rw [heval, show (∑ r, cwEvalMatAlg k hq r (cw2 q) • toEps k (Pi.single r 1 : Fin (q + 2) → k)) =
      bilinEps (piMulBilin k (q + 2)) (cwEquiv₂ k hq (toEps k (bCW (cw1 ⟨0, hq⟩))))
        (cwEquiv₂ k hq (toEps k (bCW (cw1 ⟨0, hq⟩)))) by
    rw [piMulBilin_def, bilinEps_algMulBilin, cwEquiv₂_toEps_cw1, cwRowSum_eq, add_mul, mul_add,
      mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, toEps_piSingle_mul, hne0q, hne0q.symm,
      ↓reduceIte, smul_zero, zero_smul, add_zero, zero_add, cwEvalMatAlg_castSucc_cw2,
      cwEvalMatAlg_penult_cw2, cwEvalMatAlg_last_cw2]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hq⟩ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp [← pow_two]
    · congr 1; ring]
  simpa [bCW, ← pow_two] using hasLimitAtZero_cwEquiv₂ k hq (bCW (cw1 ⟨0, hq⟩)) (bCW (cw1 ⟨0, hq⟩))
private noncomputable def cwEvalPerturbEquiv {q : ℕ} (hq : 1 ≤ q) :
    EpsSpace k (CWAlg k q) ≃ₗ[RatFunc k] EpsSpace k (CWAlg k q) :=
  (exists_linearEquiv_of_isOpLimitAtZero_id (isOpLimitAtZero_cwEvalPerturbOp k hq)).choose

/-- Algorithmic evaluation-interpolation linear equivalence `S_eval : CWAlg(ε) ≃ k(ε)^{q+2}`. -/
noncomputable def cwEvalEquivAlg {q : ℕ} (hq : 1 ≤ q) :
    EpsSpace k (CWAlg k q) ≃ₗ[RatFunc k] EpsSpace k (Fin (q + 2) → k) :=
  (cwEvalPerturbEquiv k hq).trans (cwEquiv₂ k hq)
theorem cwEvalEquivAlg_toLinearMap {q : ℕ} (hq : 1 ≤ q) :
    (cwEvalEquivAlg k hq).toLinearMap = Matrix.toLin ((cwAlgBasis k hq).baseChange (RatFunc k))
      ((Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k)) (cwEvalMatAlg k hq) := by
  have hQ : (cwEvalPerturbEquiv k hq).toLinearMap = cwEvalPerturbOp k hq :=
    (exists_linearEquiv_of_isOpLimitAtZero_id
      (isOpLimitAtZero_cwEvalPerturbOp k hq)).choose_spec.1
  change (cwEquiv₂ k hq).toLinearMap ∘ₗ (cwEvalPerturbEquiv k hq).toLinearMap = _
  rw [hQ, cwEvalPerturbOp, ← LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.id_comp]
theorem cwEvalMatAlg_det_ne_zero {q : ℕ} (hq : 1 ≤ q) : (cwEvalMatAlg k hq).det ≠ 0 := by
  let bCW' := (cwAlgBasis k hq).baseChange (RatFunc k)
  let bFun' := (Pi.basisFun k (Fin (q + 2))).baseChange (RatFunc k)
  have hmul : cwEvalMatAlg k hq *
      LinearMap.toMatrix bFun' bCW' (cwEvalEquivAlg k hq).symm.toLinearMap = 1 := by
    apply (Matrix.toLin bFun' bFun').injective
    rw [Matrix.toLin_mul bFun' bCW' bFun', ← cwEvalEquivAlg_toLinearMap,
      Matrix.toLin_toMatrix, LinearEquiv.comp_symm, Matrix.toLin_one]
  exact (Matrix.isUnit_det_of_right_inverse hmul).ne_zero
theorem cwEvalMatAlg_mul_inv {q : ℕ} (hq : 1 ≤ q) :
    cwEvalMatAlg k hq * (cwEvalMatAlg k hq)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (cwEvalMatAlg k hq) (cwEvalMatAlg_det_ne_zero k hq).isUnit
theorem isDegenerationOp_cwEvalEquivAlg {q : ℕ} (hq : 1 ≤ q) :
    IsDegenerationOp (algTensor k (CWAlg k q)) (piAlgTensor k (q + 2))
      (epsTranspose (cwEvalEquivAlg k hq).toLinearMap)
      (epsTranspose (cwEvalEquivAlg k hq).toLinearMap) (cwEvalEquivAlg k hq).symm.toLinearMap :=
  have hspec := (exists_linearEquiv_of_isOpLimitAtZero_id
    (isOpLimitAtZero_cwEvalPerturbOp k hq)).choose_spec
  isDegenerationOp_trans_cwEquiv₂ k hq (cwEvalPerturbEquiv k hq)
    (hspec.1 ▸ isOpLimitAtZero_cwEvalPerturbOp k hq) hspec.2
theorem hasLimitAtZero_cwEvalEquivAlg {q : ℕ} (hq : 1 ≤ q) (x y : CWAlg k q) :
    HasLimitAtZero ((cwEvalEquivAlg k hq).symm (bilinEps (piMulBilin k (q + 2))
      (cwEvalEquivAlg k hq (toEps k x)) (cwEvalEquivAlg k hq (toEps k y)))) (x * y) :=
  hasLimitAtZero_of_isDegenerationOp k (isDegenerationOp_cwEvalEquivAlg k hq) x y
theorem isAlgDegeneration_of_cwEvalEquivAlg [Infinite k] {q : ℕ} (hq : 1 ≤ q) :
    IsAlgDegeneration (algMulBilin k (CWAlg k q)) (piMulBilin k (q + 2)) :=
  isAlgDegeneration_of_exists_epsLinearEquiv ⟨cwEvalEquivAlg k hq, fun x y ↦ by
    rw [algMulBilin_apply]; convert hasLimitAtZero_cwEvalEquivAlg k hq x y⟩
end SmoothabilityAndEval
end Papers.arxiv_1606_04253
