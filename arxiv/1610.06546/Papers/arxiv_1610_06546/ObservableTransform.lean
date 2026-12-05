module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Isaac L. Chuang,
   "Hamiltonian Simulation by Qubitization", arXiv:1610.06546, https://arxiv.org/abs/1610.06546,
   DOI: https://doi.org/10.22331/q-2019-07-12-163. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_06546.Qubitization
public import Papers.arxiv_1610_06546.PolynomialFactorization

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Achievable Observable Transformations (Theorem 4)

Formalizes Section 4.1 (`Sec:Observable_Transformation`, Theorem 4 `thm:AchievableAB`) of
Guang Hao Low and Isaac L. Chuang, *"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`),
together with `SU(2)` phase synthesis used by Section 4.2 (`QSP.lean`).

## Main definitions

* `su2Mat`, `su2MatTheta`: explicit `2 × 2` matrix templates for `SU(2)` phased-iterate products.
* `phasedIterateSeq`: product `W_{φ_L} ⋯ W_{φ_2} W_{φ_1}` of phased qubitization iterates.

## Main results

* `exists_su2_phases_of_unitary_polys`: `SU(2)` phase extraction for unitary polynomial pairs
  `(P, Q)` satisfying `P P* + (1 - X²) Q Q* = 1`.
* `achievable_observable_transformations_iff` (`thm:AchievableAB`, `main.tex:491-503`): full
  necessary and sufficient characterization of achievable observable transformations `(A, B)`.
* `signalOp_phasedIterateSeq_eq` (`Eq:WSequence`, `main.tex:486`): lifting `su2Seq` to the
  operator transformation `⟨G | W_{φ⃗} | G⟩ = A[H] + i B[H]`.
* `literal_achievableAB_counterexample`: witnesses the printed `A(x) = 1` typo and exact-degree
  wording at `main.tex:494-496`.
-/

public section

open scoped ComplexOrder Matrix ComplexConjugate Polynomial
open Cslib.Quantum

namespace Papers.arxiv_1610_06546

section SU2Synthesis

/-- `SU(2)` matrix template parameterized by polynomials `(P, Q)` on `x ∈ [-1, 1]`
(`arXiv:1610.06546`, Sec. 4.1, Eq. 13). -/
noncomputable def su2Mat (P Q : ℂ[X]) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then P.eval (x : ℂ)
    else if i = 0 ∧ j = 1 then -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) *
      (Q.map (starRingEnd ℂ)).eval (x : ℂ)
    else if i = 1 ∧ j = 0 then -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ)
    else (P.map (starRingEnd ℂ)).eval (x : ℂ)

/-- `SU(2)` matrix template parameterized by `(P, Q)` in the angle variable `θ`
(`arXiv:1610.06546`, Sec. 4.2, Eq. 17). -/
noncomputable def su2MatTheta (P Q : ℂ[X]) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then P.eval (Real.cos (θ / 2) : ℂ)
    else if i = 0 ∧ j = 1 then -Complex.I * (Real.sin (θ / 2) : ℂ) *
      (Q.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ)
    else if i = 1 ∧ j = 0 then -Complex.I * (Real.sin (θ / 2) : ℂ) *
      Q.eval (Real.cos (θ / 2) : ℂ)
    else (P.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ)

/-- Entrywise formula for `su2Mat`. -/
theorem su2Mat_apply (P Q : ℂ[X]) (x : ℝ) (i j : Fin 2) :
    su2Mat P Q x i j =
      if i = 0 ∧ j = 0 then P.eval (x : ℂ)
      else if i = 0 ∧ j = 1 then -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) *
        (Q.map (starRingEnd ℂ)).eval (x : ℂ)
      else if i = 1 ∧ j = 0 then -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ)
      else (P.map (starRingEnd ℂ)).eval (x : ℂ) := by
  rfl

/-- Entrywise formula for `su2MatTheta`. -/
theorem su2MatTheta_apply (P Q : ℂ[X]) (θ : ℝ) (i j : Fin 2) :
    su2MatTheta P Q θ i j =
      if i = 0 ∧ j = 0 then P.eval (Real.cos (θ / 2) : ℂ)
      else if i = 0 ∧ j = 1 then -Complex.I * (Real.sin (θ / 2) : ℂ) *
        (Q.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ)
      else if i = 1 ∧ j = 0 then -Complex.I * (Real.sin (θ / 2) : ℂ) *
        Q.eval (Real.cos (θ / 2) : ℂ)
      else (P.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) := by
  rfl

private theorem poly_conj_mul_step (P Q : ℂ[X]) (φ : ℝ) :
    let P' := Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φ)) *
      (1 - Polynomial.X ^ 2) * Q
    let Q' := Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q
    P' * P'.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q' * Q'.map (starRingEnd ℂ)) =
      P * P.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) := by
  dsimp only
  have hconjP : (Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φ)) *
      (1 - Polynomial.X ^ 2) * Q).map (starRingEnd ℂ) =
      Polynomial.X * P.map (starRingEnd ℂ) - Polynomial.C (Complex.exp (Complex.I * φ)) *
        (1 - Polynomial.X ^ 2) * Q.map (starRingEnd ℂ) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_one, Polynomial.map_pow, ← Complex.exp_conj]
    simp
  have hconjQ : (Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q).map
      (starRingEnd ℂ) =
      Polynomial.C (Complex.exp (-Complex.I * φ)) * P.map (starRingEnd ℂ) +
        Polynomial.X * Q.map (starRingEnd ℂ) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      ← Complex.exp_conj]
    simp
  have hce : Polynomial.C (Complex.exp (Complex.I * φ)) *
      Polynomial.C (Complex.exp (-Complex.I * φ)) = (1 : ℂ[X]) := by
    rw [← map_mul, ← Complex.exp_add]
    have h0 : Complex.I * (φ : ℂ) + -(Complex.I * (φ : ℂ)) = 0 := by ring
    rw [show -Complex.I * (φ : ℂ) = -(Complex.I * (φ : ℂ)) by ring, h0, Complex.exp_zero, map_one]
  rw [hconjP, hconjQ]
  linear_combination (1 - Polynomial.X ^ 2) ^ 2 * Q * Q.map (starRingEnd ℂ) * hce +
    (1 - Polynomial.X ^ 2) * P * P.map (starRingEnd ℂ) * hce

private theorem su2Rot_mul_su2Mat (φ : ℝ) (P Q : ℂ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    su2Rot φ x * su2Mat P Q x =
      su2Mat (Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φ)) *
        (1 - Polynomial.X ^ 2) * Q)
        (Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q) x := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; rfl
  have hconjP : ((Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φ)) *
      (1 - Polynomial.X ^ 2) * Q).map (starRingEnd ℂ)).eval (x : ℂ) =
      (x : ℂ) * (P.map (starRingEnd ℂ)).eval (x : ℂ) -
        Complex.exp (Complex.I * φ) * (1 - (x : ℂ) ^ 2) * (Q.map (starRingEnd ℂ)).eval (x : ℂ) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow,
      ← Complex.exp_conj]
    simp
  have hconjQ : ((Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q).map
      (starRingEnd ℂ)).eval (x : ℂ) =
      Complex.exp (-Complex.I * φ) * (P.map (starRingEnd ℂ)).eval (x : ℂ) +
        (x : ℂ) * (Q.map (starRingEnd ℂ)).eval (x : ℂ) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      ← Complex.exp_conj]
    simp
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [su2Rot_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliPhi_apply,
    su2Mat_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, and_self,
      and_false, false_and, mul_one, mul_zero, sub_zero, zero_sub,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow]
  · linear_combination Complex.exp (-Complex.I * φ) * Q.eval (x : ℂ) *
      (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq -
      Complex.exp (-Complex.I * φ) * Q.eval (x : ℂ) * hsq
  · rw [hconjQ]; ring
  · ring
  · rw [hconjP]
    linear_combination Complex.exp (Complex.I * φ) * (Q.map (starRingEnd ℂ)).eval (x : ℂ) *
      (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq -
      Complex.exp (Complex.I * φ) * (Q.map (starRingEnd ℂ)).eval (x : ℂ) * hsq

private theorem su2RotTheta_mul_su2MatTheta (φ : ℝ) (P Q : ℂ[X]) (θ : ℝ) :
    su2RotTheta φ θ * su2MatTheta P Q θ =
      su2MatTheta (Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φ)) *
        (1 - Polynomial.X ^ 2) * Q)
        (Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q) θ := by
  have hsq : (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 - (Real.cos (θ / 2) : ℂ) ^ 2 := by
    have h : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [← sq]; exact_mod_cast h
  have hconjP : ((Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φ)) *
      (1 - Polynomial.X ^ 2) * Q).map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) =
      (Real.cos (θ / 2) : ℂ) * (P.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) -
        Complex.exp (Complex.I * φ) * (1 - (Real.cos (θ / 2) : ℂ) ^ 2) *
          (Q.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow,
      ← Complex.exp_conj]
    simp
  have hconjQ : ((Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q).map
      (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) =
      Complex.exp (-Complex.I * φ) * (P.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) +
        (Real.cos (θ / 2) : ℂ) * (Q.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      ← Complex.exp_conj]
    simp
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [su2RotTheta_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliPhi_apply,
    su2MatTheta_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, and_self,
      and_false, false_and, mul_one, mul_zero, sub_zero, zero_sub,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow]
  · linear_combination Complex.exp (-Complex.I * φ) * Q.eval (Real.cos (θ / 2) : ℂ) *
      (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq -
      Complex.exp (-Complex.I * φ) * Q.eval (Real.cos (θ / 2) : ℂ) * hsq
  · rw [hconjQ]; ring
  · ring
  · rw [hconjP]
    linear_combination Complex.exp (Complex.I * φ) *
      (Q.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) *
      (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq -
      Complex.exp (Complex.I * φ) * (Q.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) * hsq

private theorem su2Rot_mul_add_pi (φ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    su2Rot φ x * su2Rot (φ + Real.pi) x = 1 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1x]; push_cast; rfl
  rw [su2Rot_eq, su2Rot_eq, pauliPhi_add_pi]
  simp only [smul_neg, sub_neg_eq_add]
  rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  simp only [Matrix.one_mul, Matrix.mul_one, pauliPhi_mul_self, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    linear_combination -(Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq + hsq
  · simp only [hij, ↓reduceIte, mul_zero]; ring

private theorem su2RotTheta_mul_add_pi (φ θ : ℝ) :
    su2RotTheta φ θ * su2RotTheta (φ + Real.pi) θ = 1 := by
  have hsq : (Real.sin (θ / 2) : ℂ) ^ 2 = 1 - (Real.cos (θ / 2) : ℂ) ^ 2 := by
    have h : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    exact_mod_cast h
  rw [su2RotTheta_eq, su2RotTheta_eq, pauliPhi_add_pi]
  simp only [smul_neg, sub_neg_eq_add]
  rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  simp only [Matrix.one_mul, Matrix.mul_one, pauliPhi_mul_self, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    linear_combination -(Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq + hsq
  · simp only [hij, ↓reduceIte, mul_zero]; ring

private theorem coeff_comp_neg_X {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : R) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      show Polynomial.C a * ((-1 : R[X]) ^ n * Polynomial.X ^ n) =
        Polynomial.C (a * (-1 : R) ^ n) * Polynomial.X ^ n by
        rw [map_mul, map_pow, map_neg, map_one]; ring,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [hkn]

/-- Helper: if `P` has parity `L` (`P(-X) = (-1)^L • P`), then `P.coeff k = 0` whenever
`k` has opposite parity to `L`. -/
private theorem coeff_eq_zero_of_parity {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P : R[X]} {L k : ℕ} (hpar : P.comp (-Polynomial.X) = ((-1 : R) ^ L) • P)
    (hodd : k % 2 ≠ L % 2) : P.coeff k = 0 := by
  have h1 : (P.comp (-Polynomial.X)).coeff k = (-1 : R) ^ k * P.coeff k :=
    coeff_comp_neg_X P k
  rw [hpar, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h1
  have hsign : (-1 : R) ^ L = -((-1 : R) ^ k) := by
    rcases Nat.even_or_odd L with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Nat.even_or_odd k with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exfalso; omega
    · rw [← two_mul, pow_mul, pow_add, pow_mul]; norm_num
    · rw [← two_mul, pow_mul, pow_add, pow_mul]; norm_num
    · exfalso; omega
  rw [hsign] at h1
  have h2 : (2 : R) * ((-1 : R) ^ k * P.coeff k) = 0 := by linear_combination -h1
  have h2ne : (2 : R) ≠ 0 := by norm_num
  have hpowne : (-1 : R) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)).resolve_left hpowne

/-- Every sequence `phis : List ℝ` of length `L` yields a polynomial pair `(P, Q)` satisfying
the `SU(2)` degree, parity, normalization, and unitarity invariants, representing both `su2Seq`
on `[-1, 1]` and `su2SeqTheta` on `ℝ`. -/
theorem su2Seq_eq_su2Mat (phis : List ℝ) :
    ∃ P Q : ℂ[X],
      P.natDegree ≤ phis.length ∧
      (phis.length = 0 → Q = 0) ∧
      (phis.length ≠ 0 → Q.natDegree ≤ phis.length - 1) ∧
      P.comp (-Polynomial.X) = ((-1 : ℂ) ^ phis.length) • P ∧
      (phis.length ≠ 0 → Q.comp (-Polynomial.X) = ((-1 : ℂ) ^ (phis.length - 1)) • Q) ∧
      P.eval 1 = 1 ∧
      P * P.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, su2Seq phis x = su2Mat P Q x) ∧
      (∀ θ : ℝ, su2SeqTheta phis θ = su2MatTheta P Q θ) := by
  induction phis using List.reverseRecOn with
  | nil =>
    refine ⟨1, 0, by simp, fun _ => rfl, fun h => (h rfl).elim, by simp, fun h => (h rfl).elim,
      by simp, by simp, fun x _ => ?_, fun θ => ?_⟩
    · ext i j
      simp only [su2Seq_nil, Matrix.one_apply, su2Mat_apply, Polynomial.eval_one,
        Polynomial.map_zero, Polynomial.eval_zero, Polynomial.map_one, mul_zero]
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      simp only [su2SeqTheta_nil, Matrix.one_apply, su2MatTheta_apply, Polynomial.eval_one,
        Polynomial.map_zero, Polynomial.eval_zero, Polynomial.map_one, mul_zero]
      fin_cases i <;> fin_cases j <;> simp
  | append_singleton rest φ ih =>
    obtain ⟨P, Q, hPdeg, hQ0, hQdeg, hPpar, hQpar, hP1, hunit, hseqX, hseqT⟩ := ih
    let P' := Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φ)) *
      (1 - Polynomial.X ^ 2) * Q
    let Q' := Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q
    refine ⟨P', Q', ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by simp; omega)
      · by_cases hr : rest.length = 0
        · rw [hQ0 hr, mul_zero]; simp
        · calc (Polynomial.C (Complex.exp (-Complex.I * φ)) * (1 - Polynomial.X ^ 2) * Q).natDegree
              ≤ (Polynomial.C (Complex.exp (-Complex.I * φ)) * (1 - Polynomial.X ^ 2)).natDegree +
                  Q.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (0 + 2) + (rest.length - 1) := by
                gcongr
                · refine Polynomial.natDegree_mul_le.trans ?_
                  simp only [Polynomial.natDegree_C]
                  gcongr
                  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
                · exact hQdeg hr
            _ = rest.length + 1 := by omega
    · intro _
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by simp; omega)
      · by_cases hr : rest.length = 0
        · rw [hQ0 hr, mul_zero]; simp
        · exact Polynomial.natDegree_mul_le.trans (by simp; have := hQdeg hr; omega)
    · rw [List.length_append, List.length_singleton]
      dsimp only [P']
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp,
        Polynomial.one_comp, Polynomial.pow_comp, neg_sq, hPpar]
      by_cases hr : rest.length = 0
      · rw [hQ0 hr, Polynomial.zero_comp, mul_zero, sub_zero, hr]
        simp [neg_mul]
      · rw [hQpar hr]
        have hpow1 : (-1 : ℂ) ^ (rest.length + 1) = -((-1 : ℂ) ^ rest.length) := by
          rw [pow_succ]; ring
        have hpow2 : (-1 : ℂ) ^ (rest.length + 1) = (-1 : ℂ) ^ (rest.length - 1) := by
          have : rest.length + 1 = (rest.length - 1) + 2 := by omega
          rw [this, pow_add]; ring
        rw [smul_sub, hpow1, mul_smul_comm, neg_mul, smul_neg, neg_smul, ← hpow1, hpow2,
          mul_smul_comm]
    · intro _
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      dsimp only [Q']
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp,
        hPpar]
      by_cases hr : rest.length = 0
      · rw [hQ0 hr, Polynomial.zero_comp, mul_zero, mul_zero, add_zero, add_zero]
        rw [mul_smul_comm]
      · rw [hQpar hr]
        have hpow : (-1 : ℂ) ^ rest.length = -((-1 : ℂ) ^ (rest.length - 1)) := by
          have h1 : rest.length = (rest.length - 1) + 1 := by omega
          nth_rw 1 [h1]
          rw [pow_succ]; ring
        rw [smul_add, mul_smul_comm, mul_smul_comm, neg_mul, smul_neg, ← neg_smul, ← hpow]
    · simp [P', hP1]
    · rw [poly_conj_mul_step P Q φ, hunit]
    · intro x hx
      rw [su2Seq_append, su2Seq_cons, su2Seq_nil, Matrix.one_mul, hseqX x hx,
        su2Rot_mul_su2Mat φ P Q hx]
    · intro θ
      rw [su2SeqTheta_append, su2SeqTheta_cons, su2SeqTheta_nil, Matrix.one_mul, hseqT θ,
        su2RotTheta_mul_su2MatTheta φ P Q θ]

/-- **SU(2) phase synthesis (Low–Yoder–Chuang / `arXiv:1610.06546` Sec. 4.1–4.2)**:
Any polynomial pair `(P, Q) ∈ ℂ[X]²` of degrees `≤ L` and `≤ L - 1` with parities `L` and `L - 1`,
normalization `P(1) = 1`, and unitarity `P P* + (1 - X²) Q Q* = 1` is realized by a phase list
`phis : List ℝ` of length `L` in both `su2Seq` (on `[-1, 1]`) and `su2SeqTheta` (on `ℝ`). -/
theorem exists_su2_phases_of_unitary_polys (L : ℕ) (P Q : ℂ[X])
    (hPdeg : P.natDegree ≤ L) (hQ0 : L = 0 → Q = 0) (hQdeg : L ≠ 0 → Q.natDegree ≤ L - 1)
    (hPpar : P.comp (-Polynomial.X) = ((-1 : ℂ) ^ L) • P)
    (hQpar : L ≠ 0 → Q.comp (-Polynomial.X) = ((-1 : ℂ) ^ (L - 1)) • Q)
    (hP1 : P.eval 1 = 1)
    (hunit : P * P.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1) :
    ∃ phis : List ℝ, phis.length = L ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, su2Seq phis x = su2Mat P Q x) ∧
      (∀ θ : ℝ, su2SeqTheta phis θ = su2MatTheta P Q θ) := by
  induction L using Nat.strong_induction_on generalizing P Q with
  | ind L ih =>
    rcases L with _ | m
    · have hPeq : P = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hPdeg)
        have hc0 : P.coeff 0 = 1 := by rw [hC, Polynomial.eval_C] at hP1; exact hP1
        rw [hC, hc0, map_one]
      have hQeq : Q = 0 := hQ0 rfl
      refine ⟨[], rfl, fun x _ => ?_, fun θ => ?_⟩
      · ext i j
        simp only [su2Seq_nil, Matrix.one_apply, su2Mat_apply, hPeq, hQeq, Polynomial.eval_one,
          Polynomial.map_zero, Polynomial.eval_zero, Polynomial.map_one, mul_zero]
        fin_cases i <;> fin_cases j <;> simp
      · ext i j
        simp only [su2SeqTheta_nil, Matrix.one_apply, su2MatTheta_apply, hPeq, hQeq,
          Polynomial.eval_one, Polynomial.map_zero, Polynomial.eval_zero, Polynomial.map_one,
          mul_zero]
        fin_cases i <;> fin_cases j <;> simp
    · set pL := P.coeff (m + 1)
      set qM := Q.coeff m
      have hQdeg_m : Q.natDegree ≤ m := by simpa using hQdeg (Nat.succ_ne_zero m)
      have hQpar_m : Q.comp (-Polynomial.X) = ((-1 : ℂ) ^ m) • Q := by
        simpa using hQpar (Nat.succ_ne_zero m)
      have hlead_norm : pL * conj pL = qM * conj qM := by
        have hc := congr_arg (fun F : ℂ[X] => F.coeff (2 * m + 2)) hunit
        rw [Polynomial.coeff_add, Polynomial.coeff_one] at hc
        have h2m2 : 2 * m + 2 ≠ 0 := by omega
        simp only [h2m2, ↓reduceIte] at hc
        have hcP : (P * P.map (starRingEnd ℂ)).coeff (2 * m + 2) = pL * conj pL := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (m + 1, m + 1)]
          · rw [Polynomial.coeff_map]
          · rintro ⟨a, b⟩ hab hne
            rw [Finset.mem_antidiagonal] at hab
            rw [ne_eq, Prod.mk.injEq, not_and_or] at hne
            by_cases ha : m + 1 < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg ha), zero_mul]
            · have hb : m + 1 < b := by omega
              rw [Polynomial.coeff_map,
                Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hb), map_zero,
                mul_zero]
          · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr (by ring))
        have hcQ : ((1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ))).coeff (2 * m + 2) =
            -(qM * conj qM) := by
          rw [sub_mul, one_mul, Polynomial.coeff_sub]
          have hQQ_deg : (Q * Q.map (starRingEnd ℂ)).natDegree ≤ 2 * m := by
            refine Polynomial.natDegree_mul_le.trans ?_
            have hmc : (Q.map (starRingEnd ℂ)).natDegree ≤ m :=
              Polynomial.natDegree_map_le.trans hQdeg_m
            omega
          have h0 : (Q * Q.map (starRingEnd ℂ)).coeff (2 * m + 2) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h0, zero_sub, Polynomial.coeff_X_pow_mul]
          congr 1
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, m)]
          · rw [Polynomial.coeff_map]
          · rintro ⟨a, b⟩ hab hne
            rw [Finset.mem_antidiagonal] at hab
            rw [ne_eq, Prod.mk.injEq, not_and_or] at hne
            by_cases ha : m < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg_m ha), zero_mul]
            · have hb : m < b := by omega
              rw [Polynomial.coeff_map,
                Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg_m hb), map_zero,
                mul_zero]
          · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr (by ring))
        rw [hcP, hcQ] at hc
        linear_combination hc
      have hnorm_eq : ‖pL‖ = ‖qM‖ := by
        have hsq : ‖pL‖ ^ 2 = ‖qM‖ ^ 2 := by
          have h1 : ((‖pL‖ ^ 2 : ℝ) : ℂ) = ((‖qM‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.mul_conj',
              hlead_norm]
          exact Complex.ofReal_injective h1
        nlinarith [norm_nonneg pL, norm_nonneg qM]
      by_cases hp0 : pL = 0
      · have hq0 : qM = 0 := norm_eq_zero.mp (by rw [← hnorm_eq, hp0, norm_zero])
        rcases m with _ | k
        · exfalso
          have hP0 : P = 0 := by
            ext j
            match j with
            | 0 => exact coeff_eq_zero_of_parity hPpar (by decide)
            | 1 => exact hp0
            | r + 2 => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hP0, Polynomial.eval_zero] at hP1
          exact zero_ne_one hP1
        · have hPdeg_k : P.natDegree ≤ k := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
            by_cases hj1 : j = k + 1
            · subst hj1; exact coeff_eq_zero_of_parity hPpar (by omega)
            · by_cases hj2 : j = k + 2
              · subst hj2; exact hp0
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQ0_k : k = 0 → Q = 0 := fun hk0 => by
            subst hk0
            ext j
            match j with
            | 0 => exact coeff_eq_zero_of_parity hQpar_m (by decide)
            | 1 => exact hq0
            | r + 2 => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQdeg_k : k ≠ 0 → Q.natDegree ≤ k - 1 := fun hk0 => by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
            by_cases hj1 : j = k
            · subst hj1; exact coeff_eq_zero_of_parity hQpar_m (by omega)
            · by_cases hj2 : j = k + 1
              · subst hj2; exact hq0
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hPpar_k : P.comp (-Polynomial.X) = ((-1 : ℂ) ^ k) • P := by
            rw [hPpar]; congr 1; rw [pow_succ, pow_succ]; ring
          have hQpar_k : k ≠ 0 → Q.comp (-Polynomial.X) = ((-1 : ℂ) ^ (k - 1)) • Q := fun hk0 => by
            rw [hQpar_m]; congr 1
            have : k + 1 = (k - 1) + 2 := by omega
            rw [this, pow_add]; ring
          obtain ⟨phis, hlen, hseqX, hseqT⟩ :=
            ih k (by omega) P Q hPdeg_k hQ0_k hQdeg_k hPpar_k hQpar_k hP1 hunit
          refine ⟨phis ++ [Real.pi, 0], by simp [hlen], fun x hx => ?_, fun θ => ?_⟩
          · rw [su2Seq_append, su2Seq_cons, su2Seq_cons, su2Seq_nil, Matrix.one_mul,
              show Real.pi = 0 + Real.pi by ring, su2Rot_mul_add_pi 0 hx, Matrix.one_mul,
              hseqX x hx]
          · rw [su2SeqTheta_append, su2SeqTheta_cons, su2SeqTheta_cons, su2SeqTheta_nil,
              Matrix.one_mul, show Real.pi = 0 + Real.pi by ring, su2RotTheta_mul_add_pi 0 θ,
              Matrix.one_mul, hseqT θ]
      · have hq0 : qM ≠ 0 := fun h => hp0 (norm_eq_zero.mp (by rw [hnorm_eq, h, norm_zero]))
        set u : ℂ := pL / qM
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]; rw [norm_div, hnorm_eq, div_self (norm_pos_iff.mpr hq0).ne']
        let φ : ℝ := -Complex.arg u
        have he_neg : Complex.exp (-Complex.I * φ) = u := by
          dsimp only [φ]
          have harg := Complex.norm_mul_exp_arg_mul_I u
          rw [hu_norm, Complex.ofReal_one, one_mul] at harg
          rw [show -Complex.I * ((-Complex.arg u : ℝ) : ℂ) = (Complex.arg u : ℂ) * Complex.I by
            push_cast; ring]
          exact harg
        have he_pos : Complex.exp (Complex.I * φ) = qM / pL := by
          have hmul : Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ) = 1 := by
            rw [← Complex.exp_add]
            have h0 : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
            rw [h0, Complex.exp_zero]
          rw [he_neg] at hmul
          have : Complex.exp (Complex.I * φ) = u⁻¹ := eq_inv_of_mul_eq_one_left hmul
          rw [this]; dsimp only [u]; rw [inv_div]
        let P' := Polynomial.X * P + Polynomial.C (Complex.exp (-Complex.I * φ)) *
          (1 - Polynomial.X ^ 2) * Q
        let Q' := -Polynomial.C (Complex.exp (Complex.I * φ)) * P + Polynomial.X * Q
        let φPi : ℝ := φ + Real.pi
        have hP'_eq : P' = Polynomial.X * P - Polynomial.C (Complex.exp (-Complex.I * φPi)) *
            (1 - Polynomial.X ^ 2) * Q := by
          dsimp only [P']
          have hexp_pi : Complex.exp (-Complex.I * (φPi : ℂ)) =
              -Complex.exp (-Complex.I * (φ : ℂ)) := by
            have h1 : -Complex.I * (φPi : ℂ) =
                -Complex.I * (φ : ℂ) + (-Real.pi : ℂ) * Complex.I := by
              dsimp only [φPi]; push_cast; ring
            rw [h1, Complex.exp_add, Complex.exp_mul_I]
            simp
          rw [hexp_pi, map_neg]; ring
        have hQ'_eq : Q' = Polynomial.C (Complex.exp (Complex.I * φPi)) * P +
            Polynomial.X * Q := by
          dsimp only [Q']
          have hexp_pi : Complex.exp (Complex.I * (φPi : ℂ)) =
              -Complex.exp (Complex.I * (φ : ℂ)) := by
            have h1 : Complex.I * (φPi : ℂ) =
                Complex.I * (φ : ℂ) + (Real.pi : ℂ) * Complex.I := by
              dsimp only [φPi]; push_cast; ring
            rw [h1, Complex.exp_add, Complex.exp_mul_I]
            simp
          rw [hexp_pi, map_neg]
        have hP'par : P'.comp (-Polynomial.X) = ((-1 : ℂ) ^ m) • P' := by
          dsimp only [P']
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp,
            Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, neg_sq, hPpar, hQpar_m]
          rw [pow_succ, smul_add, mul_smul_comm, mul_smul_comm, neg_mul, smul_neg, ← neg_smul]
          have hsign : -((-1 : ℂ) ^ m * (-1 : ℂ)) = (-1 : ℂ) ^ m := by ring
          rw [hsign]
        have hQ'par : Q'.comp (-Polynomial.X) = ((-1 : ℂ) ^ (m + 1)) • Q' := by
          dsimp only [Q']
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.neg_comp,
            Polynomial.X_comp, Polynomial.C_comp, hPpar, hQpar_m, pow_succ, smul_add,
            mul_smul_comm, neg_mul, smul_neg]
          congr 1
          rw [← neg_smul, show -((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m * (-1 : ℂ) by ring]
        have hP'deg : P'.natDegree ≤ m := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
          by_cases hj1 : j = m + 1
          · subst hj1; exact coeff_eq_zero_of_parity hP'par (by omega)
          · by_cases hj2 : j = m + 2
            · subst hj2
              dsimp only [P']
              rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, mul_sub, mul_one, sub_mul,
                Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg_m (by omega)),
                mul_zero, zero_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul,
                he_neg]
              dsimp only [u, pL, qM]
              have hq0' : Q.coeff m ≠ 0 := hq0
              rw [div_mul_cancel₀ _ hq0']; ring
            · have hgt : m + 2 < j := by omega
              dsimp only [P']
              have hP'_le : P'.natDegree ≤ m + 2 := by
                refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · exact Polynomial.natDegree_mul_le.trans (by simp; omega)
                · refine Polynomial.natDegree_mul_le.trans ?_
                  have h1 : (Polynomial.C (Complex.exp (-Complex.I * φ)) *
                      (1 - Polynomial.X ^ 2)).natDegree ≤ 2 := by
                    refine Polynomial.natDegree_mul_le.trans ?_
                    simp only [Polynomial.natDegree_C, zero_add]
                    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
                  omega
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP'_le hgt)
        have hQ'coeff_m1 : Q'.coeff (m + 1) = 0 := by
          dsimp only [Q']
          rw [Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul, he_pos]
          dsimp only [pL, qM]
          have hp0' : P.coeff (m + 1) ≠ 0 := hp0
          rw [div_mul_cancel₀ _ hp0']; ring
        have hQ'_le : Q'.natDegree ≤ m + 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · rw [neg_mul, Polynomial.natDegree_neg]
            exact Polynomial.natDegree_mul_le.trans (by simp; omega)
          · exact Polynomial.natDegree_mul_le.trans (by simp; omega)
        have hQ'0 : m = 0 → Q' = 0 := fun hm0 => by
          subst hm0
          ext j
          match j with
          | 0 => exact coeff_eq_zero_of_parity hQ'par (by decide)
          | 1 => exact hQ'coeff_m1
          | r + 2 => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hQ'deg : m ≠ 0 → Q'.natDegree ≤ m - 1 := fun hm0 => by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
          by_cases hj1 : j = m
          · subst hj1; exact coeff_eq_zero_of_parity hQ'par (by omega)
          · by_cases hj2 : j = m + 1
            · subst hj2; exact hQ'coeff_m1
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hQ'par' : m ≠ 0 → Q'.comp (-Polynomial.X) = ((-1 : ℂ) ^ (m - 1)) • Q' := fun hm0 => by
          rw [hQ'par]; congr 1
          have : m + 1 = (m - 1) + 2 := by omega
          rw [this, pow_add]; ring
        have hP'1 : P'.eval 1 = 1 := by simp [P', hP1]
        have hunit' : P' * P'.map (starRingEnd ℂ) +
            (1 - Polynomial.X ^ 2) * (Q' * Q'.map (starRingEnd ℂ)) = 1 := by
          rw [hP'_eq, hQ'_eq, poly_conj_mul_step P Q φPi, hunit]
        obtain ⟨phis, hlen, hseqX, hseqT⟩ :=
          ih m (Nat.lt_succ_self m) P' Q' hP'deg hQ'0 hQ'deg hP'par hQ'par' hP'1 hunit'
        refine ⟨phis ++ [φ], by simp [hlen], fun x hx => ?_, fun θ => ?_⟩
        · rw [su2Seq_append, su2Seq_cons, su2Seq_nil, Matrix.one_mul, hseqX x hx, hP'_eq, hQ'_eq,
            ← su2Rot_mul_su2Mat φPi P Q hx, ← Matrix.mul_assoc,
            show φPi = φ + Real.pi from rfl, su2Rot_mul_add_pi φ hx, Matrix.one_mul]
        · rw [su2SeqTheta_append, su2SeqTheta_cons, su2SeqTheta_nil, Matrix.one_mul, hseqT θ,
            hP'_eq, hQ'_eq, ← su2RotTheta_mul_su2MatTheta φPi P Q θ, ← Matrix.mul_assoc,
            show φPi = φ + Real.pi from rfl, su2RotTheta_mul_add_pi φ θ, Matrix.one_mul]

end SU2Synthesis

section Theorem4ObservableTransformations

/-- Decomposition of an even polynomial `p(X) = q(X²)` with `2 * q.natDegree ≤ p.natDegree`. -/
private theorem exists_comp_sq_of_even_poly {p : ℝ[X]} (heven : p.comp (-Polynomial.X) = p) :
    ∃ q : ℝ[X], p = q.comp (Polynomial.X ^ 2) ∧ 2 * q.natDegree ≤ p.natDegree := by
  let q : ℝ[X] := ∑ k ∈ Finset.range (p.natDegree / 2 + 1),
    Polynomial.C (p.coeff (2 * k)) * Polynomial.X ^ k
  have hp_eq : p = q.comp (Polynomial.X ^ 2) := by
    have hcomp : q.comp (Polynomial.X ^ 2) =
        ∑ k ∈ Finset.range (p.natDegree / 2 + 1),
          Polynomial.C (p.coeff (2 * k)) * Polynomial.X ^ (2 * k) := by
      dsimp only [q]
      have hsum : ∀ s : Finset ℕ,
          (∑ k ∈ s, Polynomial.C (p.coeff (2 * k)) * Polynomial.X ^ k).comp (Polynomial.X ^ 2) =
          ∑ k ∈ s, (Polynomial.C (p.coeff (2 * k)) * Polynomial.X ^ k).comp (Polynomial.X ^ 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Polynomial.zero_comp]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul]
    rw [hcomp]
    ext n
    have hcoeff : (∑ k ∈ Finset.range (p.natDegree / 2 + 1),
          Polynomial.C (p.coeff (2 * k)) * Polynomial.X ^ (2 * k)).coeff n =
        ∑ k ∈ Finset.range (p.natDegree / 2 + 1),
          (Polynomial.C (p.coeff (2 * k)) * Polynomial.X ^ (2 * k)).coeff n :=
      map_sum (Polynomial.lcoeff ℝ n) _ _
    rw [hcoeff]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      by_cases hk : k < p.natDegree / 2 + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          rw [Polynomial.coeff_C_mul_X_pow]
          simp only [show 2 * k ≠ 2 * j by omega, ↓reduceIte]
        · intro h; exfalso; exact h (Finset.mem_range.mpr hk)
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Polynomial.coeff_C_mul_X_pow]
          simp only [show 2 * k ≠ 2 * j by omega, ↓reduceIte]
    · have hodd0 : p.coeff (2 * k + 1) = 0 :=
        coeff_eq_zero_of_parity (L := 0) (by simpa using heven) (by omega)
      rw [hodd0]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      simp only [show 2 * k + 1 ≠ 2 * j by omega, ↓reduceIte]
  refine ⟨q, hp_eq, ?_⟩
  have hq_le : q.natDegree ≤ p.natDegree / 2 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact Polynomial.natDegree_mul_le.trans (by simp; omega)
  omega

/-- Over `ℝ`, the leading terms of `U²` and `V²` cannot cancel, so
`(U² + V²).natDegree = max (2 * U.natDegree) (2 * V.natDegree)`. -/
private theorem natDegree_sq_add_sq (P1 P2 : ℝ[X]) :
    (P1 ^ 2 + P2 ^ 2).natDegree = max (2 * P1.natDegree) (2 * P2.natDegree) := by
  by_cases h1 : P1 = 0
  · by_cases h2 : P2 = 0
    · simp [h1, h2]
    · simp [h1, Polynomial.natDegree_pow]
  · by_cases h2 : P2 = 0
    · simp [h2, Polynomial.natDegree_pow]
    · have hd1 : (P1 ^ 2).natDegree = 2 * P1.natDegree := Polynomial.natDegree_pow _ _
      have hd2 : (P2 ^ 2).natDegree = 2 * P2.natDegree := Polynomial.natDegree_pow _ _
      rcases lt_trichotomy (P1 ^ 2).natDegree (P2 ^ 2).natDegree with hlt | heq | hgt
      · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hd2, max_eq_right (by omega)]
      · have hlc_pos : 0 < (P1 ^ 2).leadingCoeff + (P2 ^ 2).leadingCoeff := by
          rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow]
          have hc1 := Polynomial.leadingCoeff_ne_zero.mpr h1
          have hc2 := Polynomial.leadingCoeff_ne_zero.mpr h2
          nlinarith [sq_pos_of_ne_zero hc1, sq_pos_of_ne_zero hc2]
        have hne_sum : (P1 ^ 2).coeff (P1 ^ 2).natDegree +
            (P2 ^ 2).coeff (P1 ^ 2).natDegree ≠ 0 := by
          rw [heq, Polynomial.coeff_natDegree, ← heq, Polynomial.coeff_natDegree]
          exact hlc_pos.ne'
        have hge : (P1 ^ 2).natDegree ≤ (P1 ^ 2 + P2 ^ 2).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_add]; exact hne_sum)
        have hle' : (P1 ^ 2 + P2 ^ 2).natDegree ≤ (P1 ^ 2).natDegree :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (le_refl _) heq.ge)
        omega
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt, hd1, max_eq_left (by omega)]

/-- For an even real polynomial `p`, evaluating `p` at `i x` yields a real number equal to
`q(-x²)` where `p = q(X²)`. -/
private theorem aeval_I_mul_of_even_poly {p q : ℝ[X]} (hp : p = q.comp (Polynomial.X ^ 2)) (x : ℝ) :
    Polynomial.aeval (Complex.I * (x : ℂ)) p = ((q.eval (-(x ^ 2)) : ℝ) : ℂ) := by
  rw [hp, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have hsq : (Complex.I * (x : ℂ)) ^ 2 = ((-(x ^ 2) : ℝ) : ℂ) := by
    push_cast; linear_combination (x : ℂ) ^ 2 * Complex.I_sq
  rw [hsq, show ((-(x ^ 2) : ℝ) : ℂ) = algebraMap ℝ ℂ (-(x ^ 2)) from rfl,
    Polynomial.aeval_algebraMap_apply]
  rfl

/-- For an odd real polynomial `p`, `p(i x)` is purely imaginary so `p(i x)²` is nonpositive. -/
private theorem aeval_I_mul_sq_of_odd_poly {p : ℝ[X]} (hodd : p.comp (-Polynomial.X) = -p) (x : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ (Polynomial.aeval (Complex.I * (x : ℂ)) p) ^ 2 = ((-r : ℝ) : ℂ) := by
  have hp0 : p.eval 0 = 0 := by
    have h := congr_arg (Polynomial.eval 0) hodd
    simp at h; linarith
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
  rw [map_zero, sub_zero] at hq
  have hq_even : q.comp (-Polynomial.X) = q := by
    have h := hodd
    rw [hq, Polynomial.mul_comp, Polynomial.X_comp, neg_mul] at h
    have hX : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
    exact mul_left_cancel₀ hX (by linear_combination -h)
  obtain ⟨r, hr, _⟩ := exists_comp_sq_of_even_poly hq_even
  refine ⟨x ^ 2 * (r.eval (-(x ^ 2))) ^ 2, by positivity, ?_⟩
  rw [hq, map_mul, Polynomial.aeval_X, aeval_I_mul_of_even_poly hr x]
  push_cast
  linear_combination (x : ℂ) ^ 2 * ((r.eval (-(x ^ 2)) : ℝ) : ℂ) ^ 2 * Complex.I_sq

/-- **Theorem 4 (`thm:AchievableAB`, `main.tex:491-503`): Achievable Observable Transformations.**
A pair of real polynomials `(A, B)` is implemented as the `(0, 0)` block entry `A(x) + i B(x)` of
an `L`-step phased-iterate sequence `su2Seq phis x` for some `phis ∈ ℝ^L` if and only if:
(1) `A, B` have degree `≤ L` and parity `L`;
(2) `A(1) = 1`;
(3) `∀ x ∈ [-1, 1], A(x)² + B(x)² ≤ 1`;
(4) `∀ x ≥ 1, A(x)² + B(x)² ≥ 1`;
(5) if `L` is even, `∀ x ≥ 0, A(i x)² + B(i x)² ≥ 1`.
(See `README.md` Formalization Notes and `literal_achievableAB_counterexample` for the printed
`A(x) = 1` typo and degree-`L` vs. degree-`≤ L` wording at `main.tex:494-496`.) -/
theorem achievable_observable_transformations_iff (L : ℕ) (A B : ℝ[X]) :
    (∃ phis : List ℝ, phis.length = L ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        su2Seq phis x 0 0 = ((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) ↔
    (A.natDegree ≤ L ∧ B.natDegree ≤ L ∧
     A.comp (-Polynomial.X) = ((-1 : ℝ) ^ L) • A ∧
     B.comp (-Polynomial.X) = ((-1 : ℝ) ^ L) • B ∧
     A.eval 1 = 1 ∧
     (∀ x ∈ Set.Icc (-1 : ℝ) 1, A.eval x ^ 2 + B.eval x ^ 2 ≤ 1) ∧
     (∀ x : ℝ, 1 ≤ x → 1 ≤ A.eval x ^ 2 + B.eval x ^ 2) ∧
     (Even L → ∀ x : ℝ, 0 ≤ x →
       1 ≤ (Polynomial.aeval (Complex.I * (x : ℂ)) A) ^ 2 +
           (Polynomial.aeval (Complex.I * (x : ℂ)) B) ^ 2)) := by
  constructor
  · rintro ⟨phis, rfl, hseq⟩
    obtain ⟨P, Q, hPdeg, hQ0_len, _, hPpar, hQpar_len, hP1, hunit, hmat, _⟩ := su2Seq_eq_su2Mat phis
    have hP_eq : P = A.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ) := by
      let diff : ℂ[X] :=
        P - (A.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ))
      have hzero : ∀ x ∈ Set.Icc (-1 : ℝ) 1, diff.eval (x : ℂ) = 0 := fun x hx => by
        have h1 := hseq x hx
        rw [hmat x hx, su2Mat_apply] at h1
        simp only [↓reduceIte, and_self] at h1
        simp only [diff, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval_map_apply]
        change P.eval (x : ℂ) - (((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) = 0
        rw [h1, sub_self]
      have hdiff0 : diff = 0 := by
        by_contra hne
        have hfin : (diff.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
        have hinf : ((fun x : ℝ => (x : ℂ)) '' Set.Icc (-1 : ℝ) 1).Infinite :=
          (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
        obtain ⟨z, ⟨x, hx, rfl⟩, hz_not⟩ := (hinf.sdiff hfin).nonempty
        exact hz_not (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hne).mpr (hzero x hx)))
      exact sub_eq_zero.mp hdiff0
    have hP_re : ∀ k, (P.coeff k).re = A.coeff k := fun k => by
      rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_map]
      simp [show (algebraMap ℝ ℂ) (A.coeff k) = (A.coeff k : ℂ) from rfl,
        show (algebraMap ℝ ℂ) (B.coeff k) = (B.coeff k : ℂ) from rfl]
    have hP_im : ∀ k, (P.coeff k).im = B.coeff k := fun k => by
      rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_map]
      simp [show (algebraMap ℝ ℂ) (A.coeff k) = (A.coeff k : ℂ) from rfl,
        show (algebraMap ℝ ℂ) (B.coeff k) = (B.coeff k : ℂ) from rfl]
    have hAdeg : A.natDegree ≤ phis.length :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [← hP_re k, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hk),
          Complex.zero_re]
    have hBdeg : B.natDegree ≤ phis.length :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [← hP_im k, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hk),
          Complex.zero_im]
    have hApar : A.comp (-Polynomial.X) = ((-1 : ℝ) ^ phis.length) • A := by
      ext k
      have h1 : (P.comp (-Polynomial.X)).coeff k = ((-1 : ℂ) ^ phis.length) * P.coeff k := by
        rw [hPpar, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rw [coeff_comp_neg_X] at h1
      have hre := congr_arg Complex.re h1
      rw [show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
        show (-1 : ℂ) ^ phis.length = (((-1 : ℝ) ^ phis.length : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, hP_re] at hre
      rw [coeff_comp_neg_X, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hre]
    have hBpar : B.comp (-Polynomial.X) = ((-1 : ℝ) ^ phis.length) • B := by
      ext k
      have h1 : (P.comp (-Polynomial.X)).coeff k = ((-1 : ℂ) ^ phis.length) * P.coeff k := by
        rw [hPpar, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rw [coeff_comp_neg_X] at h1
      have him := congr_arg Complex.im h1
      rw [show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
        show (-1 : ℂ) ^ phis.length = (((-1 : ℝ) ^ phis.length : ℝ) : ℂ) by push_cast; rfl,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul, hP_im] at him
      rw [coeff_comp_neg_X, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, him]
    have hA1 : A.eval 1 = 1 := by
      rw [hP_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        show (1 : ℂ) = algebraMap ℝ ℂ 1 from rfl, Polynomial.eval_map_apply,
        Polynomial.eval_map_apply] at hP1
      have hre := congr_arg Complex.re hP1
      simpa using hre
    have hPP_real : ∀ x : ℝ,
        (A.eval x ^ 2 + B.eval x ^ 2 : ℝ) +
          (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1 := fun x => by
      have h := congr_arg (Polynomial.eval (x : ℂ)) hunit
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X] at h
      have hPconj : (P.map (starRingEnd ℂ)).eval (x : ℂ) = conj (P.eval (x : ℂ)) := by
        nth_rw 1 [← Complex.conj_ofReal x]
        exact Polynomial.eval_map_apply (f := starRingEnd ℂ) (x := (x : ℂ))
      have hQconj : (Q.map (starRingEnd ℂ)).eval (x : ℂ) = conj (Q.eval (x : ℂ)) := by
        nth_rw 1 [← Complex.conj_ofReal x]
        exact Polynomial.eval_map_apply (f := starRingEnd ℂ) (x := (x : ℂ))
      have hPval : P.eval (x : ℂ) = ((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ) := by
        rw [hP_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval_map_apply,
          Polynomial.eval_map_apply]
        rfl
      have hPP : P.eval (x : ℂ) * (P.map (starRingEnd ℂ)).eval (x : ℂ) =
          ((A.eval x ^ 2 + B.eval x ^ 2 : ℝ) : ℂ) := by
        rw [hPconj, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, hPval,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
          zero_mul, add_zero, one_mul]
        push_cast; ring
      have hQQ : Q.eval (x : ℂ) * (Q.map (starRingEnd ℂ)).eval (x : ℂ) =
          ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hQconj, Complex.mul_conj', Complex.ofReal_pow]
      rw [hPP, hQQ] at h
      exact Complex.ofReal_injective (by
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow]
        simpa only [Complex.ofReal_add, Complex.ofReal_pow] using h)
    refine ⟨hAdeg, hBdeg, hApar, hBpar, hA1, ?_, ?_, ?_⟩
    · intro x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h := hPP_real x
      nlinarith [sq_nonneg ‖Q.eval (x : ℂ)‖]
    · intro x hx
      have h1x : 1 - x ^ 2 ≤ 0 := by nlinarith
      have h := hPP_real x
      nlinarith [sq_nonneg ‖Q.eval (x : ℂ)‖]
    · intro heven x _
      rcases heven with ⟨m, hm⟩
      have hAparE : A.comp (-Polynomial.X) = A := by
        rw [hApar, hm, ← two_mul, pow_mul]; simp
      have hBparE : B.comp (-Polynomial.X) = B := by
        rw [hBpar, hm, ← two_mul, pow_mul]; simp
      obtain ⟨A2, hA2, _⟩ := exists_comp_sq_of_even_poly hAparE
      obtain ⟨B2, hB2, _⟩ := exists_comp_sq_of_even_poly hBparE
      rw [aeval_I_mul_of_even_poly hA2 x, aeval_I_mul_of_even_poly hB2 x]
      have hreal : (1 : ℂ) ≤ ((A2.eval (-(x ^ 2)) ^ 2 + B2.eval (-(x ^ 2)) ^ 2 : ℝ) : ℂ) ↔
          1 ≤ A2.eval (-(x ^ 2)) ^ 2 + B2.eval (-(x ^ 2)) ^ 2 := by
        rw [Complex.le_def]
        simp only [Complex.one_re, Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, and_true]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hreal]
      have h := congr_arg (Polynomial.eval (Complex.I * (x : ℂ))) hunit
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X] at h
      have hPval : P.eval (Complex.I * (x : ℂ)) =
          ((A2.eval (-(x ^ 2)) : ℝ) : ℂ) + Complex.I * ((B2.eval (-(x ^ 2)) : ℝ) : ℂ) := by
        rw [hP_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def,
          ← Polynomial.aeval_def, aeval_I_mul_of_even_poly hA2 x, aeval_I_mul_of_even_poly hB2 x]
      have hPconj_val : (P.map (starRingEnd ℂ)).eval (Complex.I * (x : ℂ)) =
          ((A2.eval (-(x ^ 2)) : ℝ) : ℂ) - Complex.I * ((B2.eval (-(x ^ 2)) : ℝ) : ℂ) := by
        have hPconj_poly : P.map (starRingEnd ℂ) =
            A.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ) := by
          rw [hP_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
            Polynomial.map_map]
          have hc : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
            ext t; simp
          rw [hc, Complex.conj_I, map_neg]; ring
        rw [hPconj_poly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def,
          ← Polynomial.aeval_def, aeval_I_mul_of_even_poly hA2 x, aeval_I_mul_of_even_poly hB2 x]
      have hPP_ix : P.eval (Complex.I * (x : ℂ)) *
          (P.map (starRingEnd ℂ)).eval (Complex.I * (x : ℂ)) =
          ((A2.eval (-(x ^ 2)) ^ 2 + B2.eval (-(x ^ 2)) ^ 2 : ℝ) : ℂ) := by
        rw [hPval, hPconj_val]
        push_cast
        linear_combination -((B2.eval (-(x ^ 2)) : ℝ) : ℂ) ^ 2 * Complex.I_sq
      have hQQ_ix : Q.eval (Complex.I * (x : ℂ)) *
          (Q.map (starRingEnd ℂ)).eval (Complex.I * (x : ℂ)) =
          -((‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        by_cases hL0 : phis.length = 0
        · rw [hQ0_len hL0]; simp
        · have hQodd : Q.comp (-Polynomial.X) = -Q := by
            rw [hQpar_len hL0]
            have hodd_pow : (-1 : ℂ) ^ (phis.length - 1) = -1 := by
              have : phis.length - 1 = 2 * (m - 1) + 1 := by omega
              rw [this, pow_add, pow_mul]; norm_num
            rw [hodd_pow, neg_one_smul]
          have hconj_ix : conj (Complex.I * (x : ℂ)) = -(Complex.I * (x : ℂ)) := by simp
          have hQconj_ix : (Q.map (starRingEnd ℂ)).eval (Complex.I * (x : ℂ)) =
              -conj (Q.eval (Complex.I * (x : ℂ))) := by
            have h1 : conj (Q.eval (Complex.I * (x : ℂ))) =
                (Q.map (starRingEnd ℂ)).eval (-(Complex.I * (x : ℂ))) := by
              rw [← hconj_ix, Polynomial.eval_map_apply]
            have h2 : (Q.map (starRingEnd ℂ)).comp (-Polynomial.X) = -(Q.map (starRingEnd ℂ)) := by
              have h := congr_arg (Polynomial.map (starRingEnd ℂ)) hQodd
              simpa [Polynomial.map_comp] using h
            have h3 := congr_arg (Polynomial.eval (Complex.I * (x : ℂ))) h2
            simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at h3
            rw [h1, h3]; ring
          rw [hQconj_ix, mul_neg, Complex.mul_conj', Complex.ofReal_pow]
      have h1x2 : 1 - (Complex.I * (x : ℂ)) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -(x : ℂ) ^ 2 * Complex.I_sq
      rw [hPP_ix, hQQ_ix, h1x2] at h
      have hreal_eq : (A2.eval (-(x ^ 2)) ^ 2 + B2.eval (-(x ^ 2)) ^ 2) -
          (1 + x ^ 2) * ‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2 = 1 :=
        Complex.ofReal_injective (by
          rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
          linear_combination h)
      nlinarith [sq_nonneg x, sq_nonneg ‖Q.eval (Complex.I * (x : ℂ))‖]
  · rintro ⟨hAdeg, hBdeg, hApar, hBpar, hA1, hIcc, hGe1, hEven⟩
    let F : ℝ[X] := 1 - A ^ 2 - B ^ 2
    have hB1 : B.eval 1 = 0 := by
      have h := hIcc 1 ⟨by norm_num, le_refl 1⟩
      rw [hA1] at h
      nlinarith [sq_nonneg (B.eval 1)]
    have hFeven : F.comp (-Polynomial.X) = F := by
      dsimp only [F]
      simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, hApar, hBpar,
        smul_pow, ← pow_mul]
      have h2L : (-1 : ℝ) ^ (L * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      rw [h2L, one_smul, one_smul]
    have hF1 : F.eval 1 = 0 := by simp [F, hA1, hB1]
    have hFm1 : F.eval (-1) = 0 := by
      have := congr_arg (Polynomial.eval 1) hFeven
      simpa [hF1] using this
    have h1X2_dvd : (1 - Polynomial.X ^ 2) ∣ F := by
      obtain ⟨F1, hF1_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hF1
      have hF1_m1 : F1.eval (-1) = 0 := by
        have h := hFm1
        rw [hF1_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at h
        have hne : (-1 : ℝ) - 1 ≠ 0 := by norm_num
        exact (mul_eq_zero.mp h).resolve_left hne
      obtain ⟨F2, hF2_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hF1_m1
      refine ⟨-F2, ?_⟩
      rw [hF1_eq, hF2_eq]
      have hC1 : (Polynomial.C (-1 : ℝ) : ℝ[X]) = -1 := map_neg _ _
      have hC1' : (Polynomial.C (1 : ℝ) : ℝ[X]) = 1 := map_one _
      rw [hC1, hC1']; ring
    obtain ⟨G, hG_eq⟩ := h1X2_dvd
    have h1X2_ne : (1 - Polynomial.X ^ 2 : ℝ[X]) ≠ 0 := by
      intro hz; have := congr_arg (Polynomial.eval 0) hz; simp at this
    have hP_def : ∃ R S : ℝ[X],
        (L = 0 → R = 0 ∧ S = 0) ∧
        (L ≠ 0 → R.natDegree ≤ L - 1 ∧ S.natDegree ≤ L - 1 ∧
          R.comp (-Polynomial.X) = ((-1 : ℝ) ^ (L - 1)) • R ∧
          S.comp (-Polynomial.X) = ((-1 : ℝ) ^ (L - 1)) • S) ∧
        R ^ 2 + S ^ 2 = G := by
      by_cases hG0 : G = 0
      · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun _ => by simp, by simp [hG0]⟩
      have hF_deg : F.natDegree ≤ 2 * L := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact Polynomial.natDegree_pow_le.trans (by omega)
        · exact Polynomial.natDegree_pow_le.trans (by omega)
      have h1X2_deg : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := by
        have heq : (1 - Polynomial.X ^ 2 : ℝ[X]) = -(Polynomial.X ^ 2 - 1) := by ring
        rw [heq, Polynomial.natDegree_neg]
        have hlt : (1 : ℝ[X]).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by
          rw [Polynomial.degree_one, Polynomial.degree_pow, Polynomial.degree_X]; decide
        exact Polynomial.natDegree_eq_of_degree_eq_some
          (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_pow,
            Polynomial.degree_X]; rfl)
      have hG_deg : G.natDegree + 2 ≤ 2 * L := by
        nth_rw 1 [← h1X2_deg]
        rw [add_comm, ← Polynomial.natDegree_mul h1X2_ne hG0, ← hG_eq]
        exact hF_deg
      have hL_ne : L ≠ 0 := by omega
      have hG_even : G.comp (-Polynomial.X) = G := by
        have h := hFeven
        rw [hG_eq, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
          Polynomial.pow_comp, Polynomial.X_comp, neg_sq] at h
        exact mul_left_cancel₀ h1X2_ne h
      obtain ⟨H, hH_eq, hH_deg2⟩ := exists_comp_sq_of_even_poly hG_even
      have hH_deg : H.natDegree ≤ L - 1 := by omega
      have hH_nonneg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ H.eval t := by
        intro t ht
        by_cases ht1 : t = 1
        · subst ht1
          by_contra hneg; push Not at hneg
          have hcont := H.continuous.continuousAt (x := 1)
          rw [Metric.continuousAt_iff] at hcont
          obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-H.eval 1 / 2) (by linarith)
          have hdist : dist (1 + δ / 2) 1 < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
          have hclose := hδ hdist; rw [Real.dist_eq, abs_lt] at hclose
          have hH_neg : H.eval (1 + δ / 2) < 0 := by linarith
          have hpos_x : 1 < Real.sqrt (1 + δ / 2) := by
            rw [Real.lt_sqrt (by norm_num)]; linarith
          have hGe := hGe1 (Real.sqrt (1 + δ / 2)) hpos_x.le
          have hFval : F.eval (Real.sqrt (1 + δ / 2)) =
              (1 - (1 + δ / 2)) * H.eval (1 + δ / 2) := by
            rw [hG_eq, hH_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
              Polynomial.eval_X, Real.sq_sqrt (by linarith)]
          have hFle : F.eval (Real.sqrt (1 + δ / 2)) ≤ 0 := by
            simp only [F, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]; linarith
          nlinarith
        · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
          · have hI := hIcc (Real.sqrt t)
              ⟨by linarith [Real.sqrt_nonneg t], Real.sqrt_le_one.mpr hlt1.le⟩
            have hFval : F.eval (Real.sqrt t) = (1 - t) * H.eval t := by
              rw [hG_eq, hH_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
                Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
                Polynomial.eval_X, Real.sq_sqrt ht]
            have hFge : 0 ≤ F.eval (Real.sqrt t) := by
              simp only [F, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]; linarith
            rw [hFval] at hFge
            exact nonneg_of_mul_nonneg_right hFge (by linarith)
          · have hGe := hGe1 (Real.sqrt t) (Real.one_le_sqrt.mpr hgt1.le)
            have hFval : F.eval (Real.sqrt t) = (1 - t) * H.eval t := by
              rw [hG_eq, hH_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
                Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
                Polynomial.eval_X, Real.sq_sqrt ht]
            have hFle : F.eval (Real.sqrt t) ≤ 0 := by
              simp only [F, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]; linarith
            rw [hFval] at hFle
            nlinarith
      rcases Nat.even_or_odd L with hLeven | hLodd
      · have hH_nonpos_neg : ∀ t : ℝ, t < 0 → H.eval t ≤ 0 := by
          intro t ht
          set y := Real.sqrt (-t)
          have hy_pos : 0 ≤ y := Real.sqrt_nonneg _
          have hy_sq : -(y ^ 2) = t := by dsimp only [y]; rw [Real.sq_sqrt (by linarith)]; ring
          have h5 := hEven hLeven y hy_pos
          have hF_ix : Polynomial.aeval (Complex.I * (y : ℂ)) F =
              ((1 + y ^ 2 : ℝ) : ℂ) * ((H.eval t : ℝ) : ℂ) := by
            rw [hG_eq, map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X,
              aeval_I_mul_of_even_poly hH_eq y, hy_sq]
            push_cast; linear_combination -(y : ℂ) ^ 2 * ((H.eval t : ℝ) : ℂ) * Complex.I_sq
          have hF_ix' : Polynomial.aeval (Complex.I * (y : ℂ)) F =
              1 - (Polynomial.aeval (Complex.I * (y : ℂ)) A) ^ 2 -
                (Polynomial.aeval (Complex.I * (y : ℂ)) B) ^ 2 := by
            simp [F]
          have hle0 : ((1 + y ^ 2 : ℝ) : ℂ) * ((H.eval t : ℝ) : ℂ) ≤ 0 := by
            rw [← hF_ix, hF_ix']
            have h1 : 1 - (Polynomial.aeval (Complex.I * (y : ℂ)) A) ^ 2 -
                (Polynomial.aeval (Complex.I * (y : ℂ)) B) ^ 2 =
                1 - ((Polynomial.aeval (Complex.I * (y : ℂ)) A) ^ 2 +
                  (Polynomial.aeval (Complex.I * (y : ℂ)) B) ^ 2) := by ring
            rw [h1]
            exact sub_nonpos.mpr h5
          rw [← Complex.ofReal_mul, Complex.le_def] at hle0
          simp only [Complex.ofReal_re, Complex.zero_re] at hle0
          nlinarith [sq_nonneg y]
        have hH0 : H.eval 0 = 0 := by
          have hge : 0 ≤ H.eval 0 := hH_nonneg_nonneg 0 (le_refl 0)
          have hle : H.eval 0 ≤ 0 := by
            by_contra hpos; push Not at hpos
            have hcont := H.continuous.continuousAt (x := 0)
            rw [Metric.continuousAt_iff] at hcont
            obtain ⟨δ, hδ_pos, hδ⟩ := hcont (H.eval 0 / 2) (by linarith)
            have hdist : dist (-(δ / 2)) 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
            have hclose := hδ hdist; rw [Real.dist_eq, abs_lt] at hclose
            linarith [hH_nonpos_neg (-(δ / 2)) (by linarith)]
          linarith
        obtain ⟨Ht, hHt_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hH0
        rw [map_zero, sub_zero] at hHt_eq
        have hHt_ne : Ht ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hHt_eq; rw [hHt_eq, Polynomial.zero_comp] at hH_eq
          exact hG0 hH_eq
        have hHt_deg : Ht.natDegree ≤ L - 2 := by
          have hd : H.natDegree = 1 + Ht.natDegree := by
            rw [hHt_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hHt_ne,
              Polynomial.natDegree_X]
          omega
        have hHt_nn : ∀ t : ℝ, 0 ≤ Ht.eval t := by
          intro t
          rcases lt_trichotomy t 0 with hneg | rfl | hpos
          · have h := hH_nonpos_neg t hneg
            rw [hHt_eq, Polynomial.eval_mul, Polynomial.eval_X] at h
            nlinarith
          · by_contra hneg; push Not at hneg
            have hcont := Ht.continuous.continuousAt (x := 0)
            rw [Metric.continuousAt_iff] at hcont
            obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-Ht.eval 0 / 2) (by linarith)
            have hdist : dist (δ / 2) 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
            have hclose := hδ hdist; rw [Real.dist_eq, abs_lt] at hclose
            have h := hH_nonneg_nonneg (δ / 2) (by linarith)
            rw [hHt_eq, Polynomial.eval_mul, Polynomial.eval_X] at h
            nlinarith
          · have h := hH_nonneg_nonneg t hpos.le
            rw [hHt_eq, Polynomial.eval_mul, Polynomial.eval_X] at h
            exact nonneg_of_mul_nonneg_right h hpos
        obtain ⟨U, V, hUV⟩ := nonneg_real_poly_eq_sum_two_squares Ht hHt_nn
        have hUV_deg : 2 * U.natDegree ≤ Ht.natDegree ∧ 2 * V.natDegree ≤ Ht.natDegree := by
          have h := natDegree_sq_add_sq U V
          rw [← hUV] at h
          exact ⟨by omega, by omega⟩
        let R : ℝ[X] := Polynomial.X * U.comp (Polynomial.X ^ 2)
        let S : ℝ[X] := Polynomial.X * V.comp (Polynomial.X ^ 2)
        have hodd_sign : (-1 : ℝ) ^ (L - 1) = -1 := by
          rcases hLeven with ⟨k, rfl⟩
          have : k + k - 1 = 2 * (k - 1) + 1 := by omega
          rw [this, pow_add, pow_mul]; norm_num
        have hL2 : 2 ≤ L := by rcases hLeven with ⟨k, rfl⟩; omega
        refine ⟨R, S, fun h0 => (hL_ne h0).elim, fun _ => ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · by_cases hU0 : U = 0
            · simp [R, hU0]
            · calc R.natDegree ≤ 1 + (U.comp (Polynomial.X ^ 2)).natDegree :=
                    Polynomial.natDegree_mul_le.trans (by simp)
                _ ≤ 1 + U.natDegree * 2 := by
                    gcongr; exact Polynomial.natDegree_comp_le.trans (by simp)
                _ ≤ L - 1 := by omega
          · by_cases hV0 : V = 0
            · simp [S, hV0]
            · calc S.natDegree ≤ 1 + (V.comp (Polynomial.X ^ 2)).natDegree :=
                    Polynomial.natDegree_mul_le.trans (by simp)
                _ ≤ 1 + V.natDegree * 2 := by
                    gcongr; exact Polynomial.natDegree_comp_le.trans (by simp)
                _ ≤ L - 1 := by omega
          · rw [hodd_sign, neg_one_smul]
            simp [R, Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.pow_comp]
          · rw [hodd_sign, neg_one_smul]
            simp [S, Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.pow_comp]
        · dsimp only [R, S]
          rw [hH_eq, hHt_eq, hUV, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.add_comp,
            Polynomial.pow_comp, Polynomial.pow_comp]
          ring
      · have hAodd : A.comp (-Polynomial.X) = -A := by
          rw [hApar]; rcases hLodd with ⟨k, rfl⟩
          rw [pow_add, pow_mul]; norm_num
        have hBodd : B.comp (-Polynomial.X) = -B := by
          rw [hBpar]; rcases hLodd with ⟨k, rfl⟩
          rw [pow_add, pow_mul]; norm_num
        have hH_nn : ∀ t : ℝ, 0 ≤ H.eval t := by
          intro t
          by_cases ht0 : 0 ≤ t
          · exact hH_nonneg_nonneg t ht0
          · push Not at ht0
            set y := Real.sqrt (-t)
            have hy_sq : -(y ^ 2) = t := by dsimp only [y]; rw [Real.sq_sqrt (by linarith)]; ring
            obtain ⟨rA, hrA, hA_ix⟩ := aeval_I_mul_sq_of_odd_poly hAodd y
            obtain ⟨rB, hrB, hB_ix⟩ := aeval_I_mul_sq_of_odd_poly hBodd y
            have hF_ix : Polynomial.aeval (Complex.I * (y : ℂ)) F =
                ((1 + y ^ 2 : ℝ) : ℂ) * ((H.eval t : ℝ) : ℂ) := by
              rw [hG_eq, map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X,
                aeval_I_mul_of_even_poly hH_eq y, hy_sq]
              push_cast; linear_combination -(y : ℂ) ^ 2 * ((H.eval t : ℝ) : ℂ) * Complex.I_sq
            have hF_ix' : Polynomial.aeval (Complex.I * (y : ℂ)) F =
                ((1 + rA + rB : ℝ) : ℂ) := by
              simp only [F, map_sub, map_one, map_pow, hA_ix, hB_ix]
              push_cast; ring
            have hreal_eq : (1 + y ^ 2) * H.eval t = 1 + rA + rB :=
              Complex.ofReal_injective (by
                rw [Complex.ofReal_mul]
                exact hF_ix.symm.trans hF_ix')
            nlinarith [sq_nonneg y]
        obtain ⟨U, V, hUV⟩ := nonneg_real_poly_eq_sum_two_squares H hH_nn
        have hUV_deg : 2 * U.natDegree ≤ H.natDegree ∧ 2 * V.natDegree ≤ H.natDegree := by
          have h := natDegree_sq_add_sq U V
          rw [← hUV] at h
          exact ⟨by omega, by omega⟩
        let R : ℝ[X] := U.comp (Polynomial.X ^ 2)
        let S : ℝ[X] := V.comp (Polynomial.X ^ 2)
        have heven_sign : (-1 : ℝ) ^ (L - 1) = 1 := by
          rcases hLodd with ⟨k, rfl⟩
          rw [Nat.add_sub_cancel, pow_mul]; norm_num
        refine ⟨R, S, fun h0 => (hL_ne h0).elim, fun _ => ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · exact Polynomial.natDegree_comp_le.trans (by simp; omega)
          · exact Polynomial.natDegree_comp_le.trans (by simp; omega)
          · rw [heven_sign, one_smul]
            simp [R, Polynomial.comp_assoc, Polynomial.pow_comp]
          · rw [heven_sign, one_smul]
            simp [S, Polynomial.comp_assoc, Polynomial.pow_comp]
        · dsimp only [R, S]
          rw [hH_eq, hUV, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.pow_comp]
    obtain ⟨R, S, hRS0, hRS, hRS_sq⟩ := hP_def
    let P : ℂ[X] := A.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ)
    let Q : ℂ[X] := R.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * S.map (algebraMap ℝ ℂ)
    have hPdeg : P.natDegree ≤ L := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_map_le.trans hAdeg
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_map_le.trans hBdeg
    have hQ0 : L = 0 → Q = 0 := fun h0 => by
      obtain ⟨hR0, hS0⟩ := hRS0 h0
      simp [Q, hR0, hS0]
    have hQdeg : L ≠ 0 → Q.natDegree ≤ L - 1 := fun hne => by
      obtain ⟨hRd, hSd, _, _⟩ := hRS hne
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_map_le.trans hRd
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_map_le.trans hSd
    have hmap_par : ∀ (T : ℝ[X]) (k : ℕ), T.comp (-Polynomial.X) = ((-1 : ℝ) ^ k) • T →
        (T.map (algebraMap ℝ ℂ)).comp (-Polynomial.X) =
          ((-1 : ℂ) ^ k) • T.map (algebraMap ℝ ℂ) := fun T k hT => by
      have h1 := congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hT
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_smul] at h1
      simpa [show ((algebraMap ℝ ℂ) ((-1 : ℝ) ^ k)) = (-1 : ℂ) ^ k by push_cast; rfl] using h1
    have hPpar : P.comp (-Polynomial.X) = ((-1 : ℂ) ^ L) • P := by
      dsimp only [P]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        hmap_par A L hApar, hmap_par B L hBpar, smul_add, mul_smul_comm]
    have hQpar : L ≠ 0 → Q.comp (-Polynomial.X) = ((-1 : ℂ) ^ (L - 1)) • Q := fun hne => by
      obtain ⟨_, _, hRp, hSp⟩ := hRS hne
      dsimp only [Q]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        hmap_par R (L - 1) hRp, hmap_par S (L - 1) hSp, smul_add, mul_smul_comm]
    have hP1 : P.eval 1 = 1 := by
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        show (1 : ℂ) = algebraMap ℝ ℂ 1 from rfl, Polynomial.eval_map_apply,
        Polynomial.eval_map_apply, hA1, hB1]
      simp
    have hunit : P * P.map (starRingEnd ℂ) +
        (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 := by
      have hc : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext t; simp
      have hPP : P * P.map (starRingEnd ℂ) = (A ^ 2 + B ^ 2).map (algebraMap ℝ ℂ) := by
        dsimp only [P]
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
          Polynomial.map_map, hc, Complex.conj_I, map_neg]
        simp only [Polynomial.map_add, Polynomial.map_pow]
        have hI2 : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
          rw [← Polynomial.C_pow, Complex.I_sq, map_neg, map_one]
        linear_combination -(B.map (algebraMap ℝ ℂ)) ^ 2 * hI2
      have hQQ : Q * Q.map (starRingEnd ℂ) = G.map (algebraMap ℝ ℂ) := by
        rw [← hRS_sq]
        dsimp only [Q]
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
          Polynomial.map_map, hc, Complex.conj_I, map_neg]
        simp only [Polynomial.map_add, Polynomial.map_pow]
        have hI2 : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
          rw [← Polynomial.C_pow, Complex.I_sq, map_neg, map_one]
        linear_combination -(S.map (algebraMap ℝ ℂ)) ^ 2 * hI2
      rw [hPP, hQQ]
      have hF_map := congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hG_eq
      simp only [F, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_X] at hF_map
      simp only [Polynomial.map_add, Polynomial.map_pow]
      linear_combination -hF_map
    obtain ⟨phis, hlen, hseqX, _⟩ :=
      exists_su2_phases_of_unitary_polys L P Q hPdeg hQ0 hQdeg hPpar hQpar hP1 hunit
    refine ⟨phis, hlen, fun x hx => ?_⟩
    rw [hseqX x hx, su2Mat_apply]
    simp only [↓reduceIte, and_self, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval_map_apply]
    rfl

end Theorem4ObservableTransformations

section OperatorLifting

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]

/-- Sequence of phased qubitization iterates `W_{φ_L} ⋯ W_{φ_2} W_{φ_1}`
(`arXiv:1610.06546`, Sec. 4.1, Eq. 13). Lists are ordered `[φ₁, ..., φ_L]`. -/
noncomputable def phasedIterateSeq (G : EuclideanSpace ℂ α) (W : Matrix (α × σ) (α × σ) ℂ) :
    List ℝ → Matrix (α × σ) (α × σ) ℂ
  | [] => 1
  | φ :: rest => phasedIterateSeq G W rest * phasedIterate G W φ

@[simp]
theorem phasedIterateSeq_nil (G : EuclideanSpace ℂ α) (W : Matrix (α × σ) (α × σ) ℂ) :
    phasedIterateSeq G W [] = 1 := by rfl

@[simp]
theorem phasedIterateSeq_cons (G : EuclideanSpace ℂ α) (W : Matrix (α × σ) (α × σ) ℂ)
    (φ : ℝ) (rest : List ℝ) :
    phasedIterateSeq G W (φ :: rest) = phasedIterateSeq G W rest * phasedIterate G W φ := by rfl

/-- Action of `phasedIterateSeq G (walkIterate G S U) phis` on each 2D eigenstate subspace
`H_{λ_j}` matches `su2Seq phis λ_j` (`arXiv:1610.06546`, Sec. 4.1, Eq. 13). -/
theorem phasedIterateSeq_block_action
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1)
    (hSU : signalOp G (S * U) = H) (hSU2 : signalOp G (S * U * (S * U)) = 1)
    (phis : List ℝ) (j : σ) :
    let lam := hH.eigenvalues j
    let Wseq := phasedIterateSeq G (walkIterate G S U) phis
    Matrix.toEuclideanCLM (𝕜 := ℂ) Wseq (eigenSubspaceVec G hH j) =
      su2Seq phis lam 0 0 • eigenSubspaceVec G hH j +
        su2Seq phis lam 1 0 • eigenSubspacePerp G S U hH j ∧
    (|lam| < 1 →
      Matrix.toEuclideanCLM (𝕜 := ℂ) Wseq (eigenSubspacePerp G S U hH j) =
        su2Seq phis lam 0 1 • eigenSubspaceVec G hH j +
          su2Seq phis lam 1 1 • eigenSubspacePerp G S U hH j) := by
  dsimp only
  set lam := hH.eigenvalues j
  have hlam_le : |lam| ≤ 1 := abs_eigenvalues_le_one hH hH_norm j
  induction phis with
  | nil =>
    refine ⟨?_, fun _ => ?_⟩ <;> simp [map_one, one_apply_eq_self]
  | cons φ rest ih =>
    have hstep := (phased_iterate_block_form hG hS hU hH hH_norm hSU hSU2 φ).1 j
    dsimp only at hstep
    have hrot00 : su2Rot φ lam 0 0 = (lam : ℂ) := by
      simp [su2Rot_eq, pauliPhi_apply]
    have hrot10 : su2Rot φ lam 1 0 =
        -Complex.I * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sqrt (1 - lam ^ 2) : ℂ) := by
      simp [su2Rot_eq, pauliPhi_apply]; ring
    have hrot01 : su2Rot φ lam 0 1 =
        -Complex.I * Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sqrt (1 - lam ^ 2) : ℂ) := by
      simp [su2Rot_eq, pauliPhi_apply]; ring
    have hrot11 : su2Rot φ lam 1 1 = (lam : ℂ) := by
      simp [su2Rot_eq, pauliPhi_apply]
    refine ⟨?_, fun hlt => ?_⟩
    · rw [phasedIterateSeq_cons, map_mul, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (phasedIterateSeq G (walkIterate G S U) rest)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (phasedIterate G (walkIterate G S U) φ)
          (eigenSubspaceVec G hH j)) = _
      rw [hstep.1, map_add, map_smul, map_smul, ih.1]
      by_cases hlt : |lam| < 1
      · rw [ih.2 hlt]
        simp only [su2Seq_cons, Matrix.mul_apply, Fin.sum_univ_two, hrot00, hrot10]
        module
      · have hlam2 : lam ^ 2 = 1 := by
          have : |lam| = 1 := le_antisymm hlam_le (not_lt.mp hlt)
          rw [← sq_abs, this, one_pow]
        have hg0 : Real.sqrt (1 - lam ^ 2) = 0 := by simp [hlam2]
        have hg0' : Real.sqrt (1 - hH.eigenvalues j ^ 2) = 0 := hg0
        simp only [su2Seq_cons, Matrix.mul_apply, Fin.sum_univ_two, hrot00, hrot10, hg0, hg0',
          Complex.ofReal_zero, mul_zero, add_zero]
        module
    · rw [phasedIterateSeq_cons, map_mul, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (phasedIterateSeq G (walkIterate G S U) rest)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (phasedIterate G (walkIterate G S U) φ)
          (eigenSubspacePerp G S U hH j)) = _
      rw [hstep.2 hlt, map_add, map_smul, map_smul, ih.1, ih.2 hlt]
      simp only [su2Seq_cons, Matrix.mul_apply, Fin.sum_univ_two, hrot01, hrot11]
      module

/-- **Operator lifting of Theorem 4 (`Eq:WSequence`, `main.tex:486-503`)**:
If `phis` implements `(A, B)` in `su2Seq`, then `⟨G | W_{φ⃗} | G⟩ = A[H] + i B[H]`. -/
theorem signalOp_phasedIterateSeq_eq
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1)
    (hSU : signalOp G (S * U) = H) (hSU2 : signalOp G (S * U * (S * U)) = 1)
    (phis : List ℝ) (A B : ℝ[X])
    (hAB : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      su2Seq phis x 0 0 = ((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) :
    signalOp G (phasedIterateSeq G (walkIterate G S U) phis) =
      hermitianFunc hH
        (fun lam => ((A.eval lam : ℝ) : ℂ) + Complex.I * ((B.eval lam : ℝ) : ℂ)) := by
  have hblk := (hermitian_qubitization_iff hG hS hU hH hH_norm).mp ⟨hSU, hSU2⟩
  have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ)
      (signalOp G (phasedIterateSeq G (walkIterate G S U) phis)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (hermitianFunc hH
          (fun lam => ((A.eval lam : ℝ) : ℂ) + Complex.I * ((B.eval lam : ℝ) : ℂ))) := by
    refine ContinuousLinearMap.coe_inj.mp ?_
    refine hH.eigenvectorBasis.toBasis.ext fun j => ?_
    have hlam_mem : hH.eigenvalues j ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (abs_eigenvalues_le_one hH hH_norm j)
    have hact := (phasedIterateSeq_block_action hG hS hU hH hH_norm hSU hSU2 phis j).1
    have hproj : prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (signalOp G (phasedIterateSeq G (walkIterate G S U) phis)) (hH.eigenvectorBasis j)) =
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (hermitianFunc hH
            (fun lam => ((A.eval lam : ℝ) : ℂ) + Complex.I * ((B.eval lam : ℝ) : ℂ)))
          (hH.eigenvectorBasis j)) := by
      rw [← signalProj_mulVec_apply_prodState, ← eigenSubspaceVec_eq G hH j, hact, map_add,
        map_smul, map_smul, eigenSubspaceVec_eq, signalProj_mulVec_prodState hG,
        hAB (hH.eigenvalues j) hlam_mem]
      have hperp0 : su2Seq phis (hH.eigenvalues j) 1 0 •
          Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) (eigenSubspacePerp G S U hH j) = 0 := by
        by_cases hlt : |hH.eigenvalues j| < 1
        · rw [(hblk j).2.2 hlt, smul_zero]
        · have hlam2 : hH.eigenvalues j ^ 2 = 1 := by
            have : |hH.eigenvalues j| = 1 :=
              le_antisymm (abs_eigenvalues_le_one hH hH_norm j) (not_lt.mp hlt)
            rw [← sq_abs, this, one_pow]
          obtain ⟨P, Q, _, _, _, _, _, _, _, hmat, _⟩ := su2Seq_eq_su2Mat phis
          rw [hmat (hH.eigenvalues j) hlam_mem, su2Mat_apply]
          simp [hlam2]
      rw [hperp0, add_zero, hermitianFunc_mulVec_eigenvectorBasis]
      ext p
      simp [prodState_apply, mul_left_comm]
    have hGne : ∃ a : α, G.ofLp a ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : G = 0 := by ext a; exact h a
      rw [h0, norm_zero] at hG
      norm_num at hG
    obtain ⟨a, ha⟩ := hGne
    ext i
    have hpi := congr_arg (fun v : EuclideanSpace ℂ (α × σ) => v.ofLp (a, i)) hproj
    simp only [prodState_apply] at hpi
    exact mul_left_cancel₀ ha hpi
  exact Matrix.toEuclideanCLM.injective hlin

/-- Counterexample witnessing the literal typos at `main.tex:494-496` in Theorem 4
(`thm:AchievableAB`): for `L = 1` and `phis = [0]`, the realized pair is `(A, B) = (X, 0)`,
which violates both the literal printed condition `A(x) = 1` (at `x = 0`, `A(0) = 0 ≠ 1`) and
literal exact degree `natDegree B = L` (`natDegree 0 = 0 ≠ 1`). -/
theorem literal_achievableAB_counterexample :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      su2Seq [0] x 0 0 =
        (((Polynomial.X : ℝ[X]).eval x : ℝ) : ℂ) +
          Complex.I * (((0 : ℝ[X]).eval x : ℝ) : ℂ)) ∧
    (Polynomial.X : ℝ[X]).eval 0 ≠ 1 ∧
    (0 : ℝ[X]).natDegree ≠ 1 := by
  refine ⟨fun x _ => ?_, by simp, by simp⟩
  simp [su2Seq_cons, su2Seq_nil, su2Rot_eq, pauliPhi_apply]

end OperatorLifting

end Papers.arxiv_1610_06546
