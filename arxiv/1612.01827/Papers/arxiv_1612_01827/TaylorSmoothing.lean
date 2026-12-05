module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Pfister, Dorin Popescu,
   "Construction of Neron Desingularization for Two Dimensional Rings", arXiv:1612.01827v1,
   https://arxiv.org/abs/1612.01827. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Quotient

import PaperLib.RingTheory.Smooth.Henselian
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Smooth.Jacobian

/-!
# Multivariate Taylor–Jacobian Smoothing for Two-Dimensional Néron Desingularization

This module formalizes the two-step multivariate Taylor–Jacobian smoothing construction of
Gerhard Pfister and Dorin Popescu, *Construction of Neron Desingularization for Two Dimensional
Rings*, `arXiv:1612.01827v1`, Section 2 (`main.tex` lines 285–395), under standard Lean axioms.

Given a flat local homomorphism `A → A'` into a Henselian local ring `A'`, elements `d, d'` in
the maximal ideal of `A` with `d'` regular modulo `(d ^ 3)` and `d` regular on `A`, a finitely
presented quotient `B = A[Y₁, ..., Yₙ] ⧸ I` with an `A`-algebra morphism `v : B →ₐ[A] A'`
approximated in `A` modulo `(d ^ 3, d' ^ 3) A'`, and completed Jacobian minor decompositions for
`d'` and `d`:

1. We establish the adjugate–Jacobian top-row identity (`adjugate_mul_jacobian_top`) for square
   completions of the `r × n` Jacobian matrix `(∂fₐ / ∂Yⱼ)`.
2. Over an arbitrary commutative ring `R` and modulus ideal `𝔞`, we develop the exact
   multivariate Taylor expansion around an approximate root `y₀` and construct the linear and
   perturbed relations `(h, g)` together with the auxiliary localization elements `s'` and `s''`
   that simultaneously make the localized quotient standard smooth over `R` and annihilate the
   presentation ideal modulo `𝔞` via flatness and regularity.
3. Specializing to `R = A` and `𝔞 = (d ^ 3)` and lifting along the Henselian pair
   `(A', d ^ 3 A')`, we obtain the intermediate standard smooth `A`-algebra `D` through which
   `v` factors modulo `d ^ 3` (`exists_standardSmooth_henselian_lift_mod_dCube` and
   `exists_standardSmooth_mod_dCube_factorization`).
4. Base-changing the Jacobian data to `D` and applying the same smoothing step with `𝔞 = ⊥` and
   regular element `d`, we obtain a standard smooth `A`-algebra `B'` through which `v` factors
   (`exists_standardSmooth_factorization_of_completedJacobian`).

## Main declarations

- `Papers.arxiv_1612_01827.adjugate_mul_jacobian_top`: top-`r`-row identity
  `(∂f / ∂Y) · (L • adj(H)) = (det(H) L · Iᵣ | 0)` for a completed Jacobian matrix `H`.
- `Papers.arxiv_1612_01827.exists_standardSmooth_henselian_lift_mod_dCube`: construction of a
  standard smooth `A`-algebra `D`, an `A`-algebra morphism `ω : D →ₐ[A] A'`, and coordinates
  `Y' : Fin n → D` killing `I` modulo `d ^ 3 D` and approximating `v(Y)` modulo `d ^ 3 A'`.
- `Papers.arxiv_1612_01827.exists_standardSmooth_mod_dCube_factorization`: factorization of
  `v̄ = (A ⧸ (d ^ 3)) ⊗_A v` through `(A ⧸ (d ^ 3)) ⊗_A D` for a standard smooth `A`-algebra `D`.
- `Papers.arxiv_1612_01827.exists_standardSmooth_factorization_of_completedJacobian`: full
  two-step factorization of `v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A'` through a standard
  smooth `A`-algebra `B'`.

## Source correspondence

- `main.tex` (`arXiv:1612.01827v1`, Section 2):
  - Equations (1) and (5) (lines 315–316 and 369): `adjugate_mul_jacobian_top`.
  - Lemma 4 (lines 296–349): `exists_standardSmooth_mod_dCube_factorization` and
    `exists_standardSmooth_henselian_lift_mod_dCube`.
  - Second smoothing step completing Theorem 2 (lines 351–395):
    `exists_standardSmooth_factorization_of_completedJacobian`.

## Formalization notes

At the end of the proof of Lemma 4 (`main.tex`, lines 347–348 of `arXiv:1612.01827v1`), the
intermediate `A`-algebra `D` is written as `(A[Y, T] / (I, h, g))_{s s' s''}` instead of
`(A[Y, T] / (h, g))_{s s' s''}`. In that proof, `I` is only shown to lie in
`(d ^ 3, h, g) A[Y, T]_{s s' s''}` (lines 343–344), not in `(h, g) A[Y, T]_{s s' s''}`, and
line 356 uses only that `I(Y') ≡ 0` modulo `d ^ 3 D` rather than `I(Y') = 0` in `D`. Defining
`D` using the ideal `(h, g)` localized at the Jacobian and colon multipliers yields an
`A`-standard smooth algebra whose reduction modulo `d ^ 3` coincides with `E_{s s' s''}` and
through which `v̄` factors as claimed. See `ErrataCounterexample.lean` and `README.md`
(section `Formalization Notes`) for details.
-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_1612_01827

universe u

/-! ### Completed Jacobian Adjugate Identities -/

/-- If `H` is an `n × n` polynomial matrix whose top `r` rows coincide with the Jacobian rows
`∂fₐ / ∂Yⱼ` (`r ≤ n`), then multiplying those Jacobian rows against the scaled adjugate
`L • H.adjugate` yields `(H.det * L)` along the top-left `r × r` diagonal and `0` elsewhere. -/
theorem adjugate_mul_jacobian_top {R : Type*} [CommRing R] {n r : ℕ} (hr : r ≤ n)
    (f : Fin r → MvPolynomial (Fin n) R) (L : MvPolynomial (Fin n) R)
    (H : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hH : ∀ (a : Fin r) (j : Fin n), H (Fin.castLE hr a) j = MvPolynomial.pderiv j (f a))
    (a : Fin r) (k : Fin n) :
    ∑ j : Fin n, MvPolynomial.pderiv j (f a) * (L • H.adjugate) j k =
      if (Fin.castLE hr a : Fin n) = k then H.det * L else 0 := by
  have hrow : ∑ j : Fin n, MvPolynomial.pderiv j (f a) * (L • H.adjugate) j k =
      (H * (L • H.adjugate)) (Fin.castLE hr a) k := by simp [Matrix.mul_apply, hH]
  rw [hrow, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm L H.det]
  simp [Matrix.one_apply]

private lemma adjugate_mul_completed_apply {R : Type*} [CommRing R] {n : ℕ}
    (L : MvPolynomial (Fin n) R) (H : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (j₀ j : Fin n) :
    ∑ k : Fin n, (L • H.adjugate) j₀ k * H k j = if j₀ = j then H.det * L else 0 := by
  have hentry : ∑ k : Fin n, (L • H.adjugate) j₀ k * H k j = ((L • H.adjugate) * H) j₀ j := by
    simp [Matrix.mul_apply]
  rw [hentry, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm L H.det]
  simp [Matrix.one_apply]

/-! ### Multivariate Taylor Shift and Vanishing-Order Helpers -/

private noncomputable def taylorShift {R : Type*} [CommRing R] {n : ℕ} (y₀ : Fin n → R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun j ↦ MvPolynomial.C (y₀ j) + MvPolynomial.X j

private lemma aeval_taylorShift {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (y₀ : Fin n → R) (w : Fin n → S) (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval w (taylorShift y₀ F) =
      MvPolynomial.aeval (fun j ↦ algebraMap R S (y₀ j) + w j) F := by
  have hcomp : (MvPolynomial.aeval w).comp (taylorShift y₀) =
      MvPolynomial.aeval (fun j ↦ algebraMap R S (y₀ j) + w j) := by ext j; simp [taylorShift]
  exact AlgHom.congr_fun hcomp F

private lemma rename_inl_eq_aeval_sub_taylorShift {R : Type*} [CommRing R] {n : ℕ} {τ : Type*}
    (y₀ : Fin n → R) (F : MvPolynomial (Fin n) R) :
    MvPolynomial.rename (@Sum.inl (Fin n) τ) F =
      MvPolynomial.aeval (fun j : Fin n ↦ MvPolynomial.X (Sum.inl j) - MvPolynomial.C (y₀ j))
        (taylorShift y₀ F) := by
  rw [aeval_taylorShift]
  have hcomp : MvPolynomial.aeval (fun j : Fin n ↦
      algebraMap R (MvPolynomial (Fin n ⊕ τ) R) (y₀ j) +
        (MvPolynomial.X (Sum.inl j) - MvPolynomial.C (y₀ j))) =
      MvPolynomial.rename (@Sum.inl (Fin n) τ) := by ext j; simp [MvPolynomial.algebraMap_eq]
  exact (AlgHom.congr_fun hcomp F).symm

private lemma coeff_zero_taylorShift {R : Type*} [CommRing R] {n : ℕ} (y₀ : Fin n → R)
    (F : MvPolynomial (Fin n) R) :
    (taylorShift y₀ F).coeff 0 = MvPolynomial.eval y₀ F := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  simpa [MvPolynomial.coe_aeval_eq_eval] using aeval_taylorShift (S := R) y₀ 0 F

private lemma pderiv_taylorShift {R : Type*} [CommRing R] {n : ℕ} (y₀ : Fin n → R) (j : Fin n)
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (taylorShift y₀ F) = taylorShift y₀ (MvPolynomial.pderiv j F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [taylorShift]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hP]
    by_cases hkj : k = j
    · subst hkj; simp [taylorShift]
    · simp [taylorShift, MvPolynomial.pderiv_X_of_ne hkj]

private lemma coeff_single_one_taylorShift {R : Type*} [CommRing R] {n : ℕ} (y₀ : Fin n → R)
    (j : Fin n) (F : MvPolynomial (Fin n) R) :
    (taylorShift y₀ F).coeff (Finsupp.single j 1) =
      MvPolynomial.eval y₀ (MvPolynomial.pderiv j F) := by
  have hc := MvPolynomial.coeff_pderiv (i := j) (taylorShift y₀ F) 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at hc
  rw [← hc, pderiv_taylorShift, coeff_zero_taylorShift]

private lemma totalDegree_taylorShift_le {R : Type*} [CommRing R] {n : ℕ} (y₀ : Fin n → R)
    (F : MvPolynomial (Fin n) R) : (taylorShift y₀ F).totalDegree ≤ F.totalDegree := by
  classical
  have hdeg_var : ∀ j : Fin n,
      (MvPolynomial.C (y₀ j) + MvPolynomial.X j : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
    intro j; refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    have hX : (MvPolynomial.X j : MvPolynomial (Fin n) R) =
        MvPolynomial.monomial (Finsupp.single j 1) 1 := rfl
    rw [hX]; simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : R)
  conv_lhs => rw [F.as_sum]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  have hmon : taylorShift y₀ (MvPolynomial.monomial d (F.coeff d)) = MvPolynomial.C (F.coeff d) *
      ∏ j ∈ d.support, (MvPolynomial.C (y₀ j) + MvPolynomial.X j) ^ d j := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp only [taylorShift, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow,
      MvPolynomial.aeval_X]
  have hprod : (∏ j ∈ d.support,
      (MvPolynomial.C (y₀ j) + MvPolynomial.X j : MvPolynomial (Fin n) R) ^ d j).totalDegree ≤
      d.sum fun _ e ↦ e :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hdeg_var j))).trans_eq
        (by simp [Finsupp.sum])
  rw [hmon]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]; exact hprod.trans (MvPolynomial.le_totalDegree hd)

private lemma finsupp_sum_eq_zero_iff {ι : Type*} (d : ι →₀ ℕ) :
    (d.sum fun _ e ↦ e) = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hj
  have hle : d j ≤ ∑ k ∈ d.support, d k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
  rw [Finsupp.sum] at h; have := Nat.pos_of_ne_zero hj; omega

private lemma finsupp_sum_eq_one_iff {ι : Type*} (d : ι →₀ ℕ) :
    (d.sum fun _ e ↦ e) = 1 ↔ ∃ j : ι, d = Finsupp.single j 1 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ by subst hj; simp⟩
  rw [Finsupp.sum] at h
  obtain ⟨j, hj⟩ : d.support.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at h; omega
  have hdj_pos : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have hother : ∀ k, k ≠ j → d k = 0 := fun k hkj ↦ by
    by_contra hdk
    have hsub : ({j, k} : Finset ι) ⊆ d.support := fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hj
      · exact (Finset.mem_singleton.mp hm') ▸ Finsupp.mem_support_iff.mpr hdk
    have hpair : d j + d k ≤ ∑ m ∈ d.support, d m :=
      (Finset.sum_pair hkj.symm).symm.trans_le (Finset.sum_le_sum_of_subset hsub)
    have := Nat.one_le_iff_ne_zero.mpr hdk; omega
  have hsum_eq : ∑ m ∈ d.support, d m = d j :=
    Finset.sum_eq_single j (fun k _ hkj ↦ hother k hkj) (fun hnot ↦ (hnot hj).elim)
  refine ⟨j, Finsupp.ext fun k ↦ ?_⟩
  by_cases hkj : k = j
  · subst hkj; simp [show d k = 1 by omega]
  · rw [hother k hkj, Finsupp.single_apply, ite_eq_right_iff.mpr fun hc ↦ (hkj hc.symm).elim]

private noncomputable def posOrder {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ d ∈ G.support with 1 ≤ d.sum (fun _ e ↦ e), MvPolynomial.monomial d (G.coeff d)

private noncomputable def higherOrder {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ d ∈ G.support with 2 ≤ d.sum (fun _ e ↦ e), MvPolynomial.monomial d (G.coeff d)

private lemma eq_const_add_posOrder {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin n) R) : G = MvPolynomial.C (G.coeff 0) + posOrder G := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [← Finset.sum_filter_add_sum_filter_not G.support (fun d ↦ d = 0)]
  congr 1
  · by_cases h0 : (0 : Fin n →₀ ℕ) ∈ G.support
    · have hfilt : {d ∈ G.support | d = 0} = {0} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
      rw [hfilt, Finset.sum_singleton, MvPolynomial.monomial_zero']
    · have hfilt : {d ∈ G.support | d = 0} = ∅ := by
        ext d; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hd, rfl⟩; exact h0 hd
      rw [hfilt, Finset.sum_empty, MvPolynomial.notMem_support_iff.mp h0, map_zero]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    rw [← finsupp_sum_eq_zero_iff]; omega

private lemma eq_const_add_linear_add_higherOrder {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin n) R) :
    G = MvPolynomial.C (G.coeff 0) +
        (∑ j : Fin n, MvPolynomial.C (G.coeff (Finsupp.single j 1)) * MvPolynomial.X j) +
        higherOrder G := by
  classical
  conv_lhs => rw [eq_const_add_posOrder G]
  rw [add_assoc]; congr 1; dsimp [posOrder, higherOrder]
  rw [← Finset.sum_filter_add_sum_filter_not
    {d ∈ G.support | 1 ≤ d.sum (fun _ e ↦ e)} (fun d ↦ d.sum (fun _ e ↦ e) = 1)]
  congr 1
  · let S₁ := {d ∈ G.support | 1 ≤ d.sum (fun _ e ↦ e) ∧ d.sum (fun _ e ↦ e) = 1}
    have hfilt1 :
        {d ∈ {d ∈ G.support | 1 ≤ d.sum (fun _ e ↦ e)} | d.sum (fun _ e ↦ e) = 1} = S₁ := by
      ext d; simp [S₁, and_assoc]
    have hinj : Function.Injective (fun j : Fin n ↦ (Finsupp.single j 1 : Fin n →₀ ℕ)) := by
      intro j₁ j₂ h; have := Finsupp.ext_iff.mp h j₁; by_contra hne; simp [hne] at this
    have hsub : S₁ ⊆ Finset.univ.image (fun j : Fin n ↦ Finsupp.single j 1) := fun d hd ↦ by
      obtain ⟨j, rfl⟩ := (finsupp_sum_eq_one_iff d).mp (Finset.mem_filter.mp hd).2.2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [hfilt1, Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
      exact Finset.sum_congr rfl fun j _ ↦ MvPolynomial.C_mul_X_eq_monomial.symm
    · intro d hd hnot; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
      have hnot_supp : Finsupp.single j 1 ∉ G.support := fun hmem ↦ hnot (by simp [S₁, hmem])
      rw [MvPolynomial.notMem_support_iff.mp hnot_supp, map_zero]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hsupp, _⟩, hne1⟩ ↦ ⟨hsupp, by omega⟩,
      fun ⟨hsupp, h2⟩ ↦ ⟨⟨hsupp, by omega⟩, by omega⟩⟩

private lemma finset_prod_pow_mem_pow {S ι : Type*} [CommRing S] (J : Ideal S) (s : Finset ι)
    (u : ι → S) (e : ι → ℕ) (hu : ∀ i ∈ s, u i ∈ J) :
    (∏ i ∈ s, u i ^ e i) ∈ J ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hu a (Finset.mem_insert_self a s)) (e a))
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma constantCoeff_finsupp_prod_eq_zero {R : Type*} [CommRing R] {n : ℕ} {τ : Type*}
    (u : Fin n → MvPolynomial τ R) (hu : ∀ j, MvPolynomial.constantCoeff (u j) = 0)
    {d : Fin n →₀ ℕ} (hd : 1 ≤ d.sum (fun _ e ↦ e)) :
    MvPolynomial.constantCoeff (d.prod fun j e ↦ u j ^ e) = 0 := by
  have hne0 : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, d j₀ ≠ 0 := by by_contra! hall; exact hne0 (Finsupp.ext hall)
  rw [Finsupp.prod, map_prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj₀) (by rw [map_pow, hu j₀, zero_pow hj₀])

private lemma finsupp_prod_mem_ker_constantCoeff_sq {R : Type*} [CommRing R] {n : ℕ} {τ : Type*}
    (u : Fin n → MvPolynomial τ R) (hu : ∀ j, MvPolynomial.constantCoeff (u j) = 0)
    {d : Fin n →₀ ℕ} (hd : 2 ≤ d.sum (fun _ e ↦ e)) :
    (d.prod fun j e ↦ u j ^ e) ∈
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial τ R →+* R)) ^ 2 := by
  refine Ideal.pow_le_pow_right hd ?_
  rw [Finsupp.prod, Finsupp.sum]
  exact finset_prod_pow_mem_pow _ d.support u d fun j _ ↦ hu j

private lemma constantCoeff_pderiv_eq_zero_of_mem_ker_sq {R : Type*} [CommRing R] {τ : Type*}
    (v : τ) {Q : MvPolynomial τ R}
    (hQ : Q ∈ (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial τ R →+* R)) ^ 2) :
    MvPolynomial.constantCoeff (MvPolynomial.pderiv v Q) = 0 := by
  let J : Ideal (MvPolynomial τ R) := RingHom.ker MvPolynomial.constantCoeff
  rw [sq] at hQ; change MvPolynomial.pderiv v Q ∈ J
  refine Submodule.mul_induction_on hQ (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [MvPolynomial.pderiv_mul]
    exact Ideal.add_mem J (Ideal.mul_mem_left J _ hy) (Ideal.mul_mem_right _ J hx)
  · rw [map_add]; exact Ideal.add_mem J hx hy

private lemma aeval_mem_maximalIdeal_of_constantCoeff_eq_zero {R A' : Type*} [CommRing R]
    [CommRing A'] [IsLocalRing A'] [Algebra R A'] {τ : Type*} (t : τ → A')
    (ht : ∀ v : τ, t v ∈ IsLocalRing.maximalIdeal A') {Q : MvPolynomial τ R}
    (hQ : MvPolynomial.constantCoeff Q = 0) :
    MvPolynomial.aeval t Q ∈ IsLocalRing.maximalIdeal A' := by
  classical
  rw [MvPolynomial.constantCoeff_eq] at hQ
  rw [Q.as_sum, map_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hd_ne : d ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.mp hd) hQ
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : τ, d v₀ ≠ 0 := by by_contra! hall; exact hd_ne (Finsupp.ext hall)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Finset.mul_prod_erase d.support _ (Finsupp.mem_support_iff.mpr hv₀)]
  refine Ideal.mul_mem_right _ _ ?_; rw [map_pow, MvPolynomial.aeval_X]
  exact Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal A') (ht v₀) _ (Nat.pos_of_ne_zero hv₀)

private lemma isUnit_of_sub_mem_maximalIdeal {A' : Type*} [CommRing A'] [IsLocalRing A']
    {x u : A'} (hu : IsUnit u) (h : x - u ∈ IsLocalRing.maximalIdeal A') : IsUnit x := by
  by_contra hx
  have hx_mem : x ∈ IsLocalRing.maximalIdeal A' := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hu_mem : u ∈ IsLocalRing.maximalIdeal A' := by
    simpa using Ideal.sub_mem (IsLocalRing.maximalIdeal A') hx_mem h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hu_mem; exact hu_mem hu

/-! ### Auxiliary Polynomial Relations `(h, g)` and Taylor–Jacobian Congruences -/

private abbrev auxIdx (r q n : ℕ) : Type := Fin r ⊕ (Fin q × Fin (n - r))

private noncomputable def tVar {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n) (i : Fin q)
    (k : Fin n) : MvPolynomial (auxIdx r q n) R :=
  if hk : k.1 < r then MvPolynomial.X (Sum.inl ⟨k.1, hk⟩)
  else MvPolynomial.X (Sum.inr (i, ⟨k.1 - r, by omega⟩))

private lemma constantCoeff_tVar {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n) (i : Fin q)
    (k : Fin n) : MvPolynomial.constantCoeff (tVar (R := R) hr i k) = 0 := by
  dsimp [tVar]; split_ifs <;> simp

private lemma tVar_castLE {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n) (i : Fin q)
    (a : Fin r) : tVar (R := R) hr i (Fin.castLE hr a) = MvPolynomial.X (Sum.inl a) := by
  simp [tVar, a.2]

private noncomputable def linComb {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (j : Fin n) :
    MvPolynomial (auxIdx r q n) R :=
  ∑ i : Fin q, ∑ k : Fin n,
    MvPolynomial.C (MvPolynomial.eval y₀ ((L i • (H i).adjugate) j k)) * tVar hr i k

private lemma constantCoeff_linComb {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (j : Fin n) :
    MvPolynomial.constantCoeff (linComb hr y₀ L H j) = 0 := by
  simp [linComb, constantCoeff_tVar]

private noncomputable def hRel {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (j : Fin n) :
    MvPolynomial (Fin n ⊕ auxIdx r q n) R :=
  MvPolynomial.C s * (MvPolynomial.X (Sum.inl j) - MvPolynomial.C (y₀ j)) -
    MvPolynomial.C δ * MvPolynomial.rename Sum.inr (linComb hr y₀ L H j)

private lemma monomial_sub_mem_span_hRel {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R)
    (d : Fin n →₀ ℕ) (c : R) :
    let k := d.sum fun _ e ↦ e
    let Δ_inl : Fin n → MvPolynomial (Fin n ⊕ auxIdx r q n) R :=
      fun j ↦ MvPolynomial.X (Sum.inl j) - MvPolynomial.C (y₀ j)
    MvPolynomial.C (s ^ k) * MvPolynomial.aeval Δ_inl (MvPolynomial.monomial d c) -
      MvPolynomial.C (c * δ ^ k) *
        MvPolynomial.rename Sum.inr (d.prod fun j e ↦ linComb hr y₀ L H j ^ e) ∈
      Ideal.span (Set.range (hRel hr y₀ L H δ s)) := by
  intro k Δ_inl
  let J_h := Ideal.span (Set.range (hRel hr y₀ L H δ s))
  have hstep : ∀ j : Fin n, Ideal.Quotient.mk J_h (MvPolynomial.C s * Δ_inl j) =
      Ideal.Quotient.mk J_h
        (MvPolynomial.C δ * MvPolynomial.rename Sum.inr (linComb hr y₀ L H j)) := fun j ↦
    Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hlhs : MvPolynomial.C (s ^ k) * MvPolynomial.aeval Δ_inl (MvPolynomial.monomial d c) =
      MvPolynomial.C c * ∏ j ∈ d.support, (MvPolynomial.C s * Δ_inl j) ^ d j := by
    have hk_eq : s ^ k = ∏ j ∈ d.support, s ^ d j := by
      dsimp [k]; rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    have haev : MvPolynomial.aeval Δ_inl (MvPolynomial.monomial d c) =
        MvPolynomial.C c * ∏ j ∈ d.support, Δ_inl j ^ d j := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod, map_prod]
      simp only [map_pow, MvPolynomial.aeval_X]
    rw [haev, mul_left_comm (MvPolynomial.C (s ^ k)), hk_eq, map_prod, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, mul_pow]
  have hrhs : (MvPolynomial.C (c * δ ^ k) : MvPolynomial (Fin n ⊕ auxIdx r q n) R) *
        MvPolynomial.rename (@Sum.inr (Fin n) (auxIdx r q n))
          (d.prod fun j e ↦ linComb hr y₀ L H j ^ e) =
      MvPolynomial.C c * ∏ j ∈ d.support,
        ((MvPolynomial.C δ : MvPolynomial (Fin n ⊕ auxIdx r q n) R) *
          MvPolynomial.rename (@Sum.inr (Fin n) (auxIdx r q n)) (linComb hr y₀ L H j)) ^ d j := by
    have hk_eq : δ ^ k = ∏ j ∈ d.support, δ ^ d j := by
      dsimp [k]; rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    rw [map_mul MvPolynomial.C c (δ ^ k), mul_assoc, Finsupp.prod, hk_eq, map_prod, map_prod,
      ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, map_pow, mul_pow]
  rw [← Ideal.Quotient.eq, hlhs, hrhs, map_mul, map_mul, map_prod, map_prod]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, map_pow, hstep j]

private noncomputable def posRem {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R)
    (P : MvPolynomial (Fin n) R) : MvPolynomial (auxIdx r q n) R :=
  let G := taylorShift y₀ P
  let m := P.totalDegree
  ∑ d ∈ G.support with 1 ≤ d.sum (fun _ e ↦ e),
    MvPolynomial.C (G.coeff d * s ^ (m - d.sum (fun _ e ↦ e)) * δ ^ (d.sum (fun _ e ↦ e) - 1)) *
      (d.prod fun j e ↦ linComb hr y₀ L H j ^ e)

private lemma constantCoeff_posRem {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R)
    (P : MvPolynomial (Fin n) R) : MvPolynomial.constantCoeff (posRem hr y₀ L H δ s P) = 0 := by
  dsimp [posRem]; rw [map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [map_mul, constantCoeff_finsupp_prod_eq_zero _ (constantCoeff_linComb hr y₀ L H)
    (Finset.mem_filter.mp hd).2, mul_zero]

private lemma taylor_congr_pos {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (𝔞 : Ideal R)
    (P : MvPolynomial (Fin n) R) (hP_eval : MvPolynomial.eval y₀ P - δ * s ∈ 𝔞) :
    let m := P.totalDegree
    let s'' : MvPolynomial (auxIdx r q n) R :=
      MvPolynomial.C (s ^ (m + 1)) + posRem hr y₀ L H δ s P
    MvPolynomial.C (s ^ m) * MvPolynomial.rename Sum.inl P -
        MvPolynomial.C δ * MvPolynomial.rename Sum.inr s'' ∈
      Ideal.span (Set.range (hRel hr y₀ L H δ s)) ⊔ 𝔞.map MvPolynomial.C := by
  intro m s''
  let G := taylorShift y₀ P
  let Δ_inl : Fin n → MvPolynomial (Fin n ⊕ auxIdx r q n) R :=
    fun j ↦ MvPolynomial.X (Sum.inl j) - MvPolynomial.C (y₀ j)
  let J_h := Ideal.span (Set.range (hRel hr y₀ L H δ s))
  let K := J_h ⊔ 𝔞.map MvPolynomial.C
  have hsplit : MvPolynomial.C (s ^ m) * MvPolynomial.rename Sum.inl P =
      MvPolynomial.C (s ^ m * MvPolynomial.eval y₀ P) +
        MvPolynomial.C (s ^ m) * MvPolynomial.aeval Δ_inl (posOrder G) := by
    rw [rename_inl_eq_aeval_sub_taylorShift y₀ P]
    change MvPolynomial.C (s ^ m) * MvPolynomial.aeval Δ_inl G = _
    conv_lhs => rw [eq_const_add_posOrder G]
    rw [map_add, coeff_zero_taylorShift, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      mul_add, ← map_mul]
  have hconst_mem : MvPolynomial.C (s ^ m * MvPolynomial.eval y₀ P) -
      MvPolynomial.C δ * MvPolynomial.rename Sum.inr (MvPolynomial.C (s ^ (m + 1))) ∈ K := by
    have ha : s ^ m * MvPolynomial.eval y₀ P - δ * s ^ (m + 1) ∈ 𝔞 := by
      convert Ideal.mul_mem_left 𝔞 (s ^ m) hP_eval using 1; ring
    rw [MvPolynomial.rename_C, ← map_mul, ← map_sub]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem MvPolynomial.C ha)
  have hpos_mem : MvPolynomial.C (s ^ m) * MvPolynomial.aeval Δ_inl (posOrder G) -
      MvPolynomial.C δ * MvPolynomial.rename Sum.inr (posRem hr y₀ L H δ s P) ∈ K := by
    refine Ideal.mem_sup_left ?_; dsimp [posOrder, posRem]
    rw [map_sum, Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem J_h fun d hd ↦ ?_
    obtain ⟨hd_supp, hd1⟩ := Finset.mem_filter.mp hd
    have hkm : (d.sum fun _ e ↦ e) ≤ m :=
      (MvPolynomial.le_totalDegree hd_supp).trans (totalDegree_taylorShift_le y₀ P)
    have hsm : s ^ m = s ^ (m - d.sum fun _ e ↦ e) * s ^ (d.sum fun _ e ↦ e) := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    have hδk : δ ^ (d.sum fun _ e ↦ e) = δ * δ ^ ((d.sum fun _ e ↦ e) - 1) := by
      rw [← mul_comm (δ ^ _), ← pow_succ, Nat.sub_add_cancel hd1]
    have hbase := monomial_sub_mem_span_hRel hr y₀ L H δ s d (G.coeff d)
    dsimp only at hbase
    convert Ideal.mul_mem_left J_h (MvPolynomial.C (s ^ (m - d.sum fun _ e ↦ e))) hbase using 1
    rw [hsm, hδk]; simp only [map_mul, MvPolynomial.rename_C]; ring
  convert Ideal.add_mem K hconst_mem hpos_mem using 1
  simp only [hsplit, s'', map_add, mul_add]; ring

private noncomputable def quadRem {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (p : ℕ)
    (F : MvPolynomial (Fin n) R) : MvPolynomial (auxIdx r q n) R :=
  let G := taylorShift y₀ F
  ∑ d ∈ G.support with 2 ≤ d.sum (fun _ e ↦ e),
    MvPolynomial.C (G.coeff d * s ^ (p - d.sum (fun _ e ↦ e)) * δ ^ (d.sum (fun _ e ↦ e) - 2)) *
      (d.prod fun j e ↦ linComb hr y₀ L H j ^ e)

private lemma quadRem_mem_ker_constantCoeff_sq {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (p : ℕ)
    (F : MvPolynomial (Fin n) R) :
    quadRem hr y₀ L H δ s p F ∈
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (auxIdx r q n) R →+* R)) ^ 2 := by
  dsimp [quadRem]; refine Ideal.sum_mem _ fun d hd ↦ Ideal.mul_mem_left _ _ ?_
  exact finsupp_prod_mem_ker_constantCoeff_sq _ (constantCoeff_linComb hr y₀ L H)
    (Finset.mem_filter.mp hd).2

private noncomputable def gRel {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (f : Fin r → MvPolynomial (Fin n) R) (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (b : Fin r → R)
    (p : ℕ) (a : Fin r) : MvPolynomial (auxIdx r q n) R :=
  MvPolynomial.C (s ^ p * b a) + MvPolynomial.C (s ^ p) * MvPolynomial.X (Sum.inl a) +
    quadRem hr y₀ L H δ s p (f a)

private lemma taylor_congr_f {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (f : Fin r → MvPolynomial (Fin n) R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hH : ∀ (i : Fin q) (a : Fin r) (j : Fin n),
      H i (Fin.castLE hr a) j = MvPolynomial.pderiv j (f a))
    (y₀ : Fin n → R) (δ s : R) (b : Fin r → R) (𝔞 : Ideal R)
    (hP_eval : MvPolynomial.eval y₀ (∑ i : Fin q, (H i).det * L i) - δ * s ∈ 𝔞)
    (hf_eval : ∀ a : Fin r, MvPolynomial.eval y₀ (f a) - δ ^ 2 * b a ∈ 𝔞)
    {p : ℕ} (hp1 : 1 ≤ p) (hfp : ∀ a : Fin r, (f a).totalDegree ≤ p) (a : Fin r) :
    MvPolynomial.C (s ^ p) * MvPolynomial.rename Sum.inl (f a) -
      MvPolynomial.C (δ ^ 2) * MvPolynomial.rename Sum.inr (gRel hr f y₀ L H δ s b p a) ∈
      Ideal.span (Set.range (hRel hr y₀ L H δ s)) ⊔ 𝔞.map MvPolynomial.C := by
  let G := taylorShift y₀ (f a)
  let Δ_inl : Fin n → MvPolynomial (Fin n ⊕ auxIdx r q n) R :=
    fun j ↦ MvPolynomial.X (Sum.inl j) - MvPolynomial.C (y₀ j)
  let J_h := Ideal.span (Set.range (hRel hr y₀ L H δ s))
  let K := J_h ⊔ 𝔞.map MvPolynomial.C
  have hsplit : MvPolynomial.C (s ^ p) * MvPolynomial.rename Sum.inl (f a) =
      MvPolynomial.C (s ^ p * MvPolynomial.eval y₀ (f a)) +
        (∑ j : Fin n,
          MvPolynomial.C (s ^ (p - 1) * MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
            (MvPolynomial.C s * Δ_inl j)) +
        MvPolynomial.C (s ^ p) * MvPolynomial.aeval Δ_inl (higherOrder G) := by
    have hsp : s ^ p = s ^ (p - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [rename_inl_eq_aeval_sub_taylorShift y₀ (f a)]
    change MvPolynomial.C (s ^ p) * MvPolynomial.aeval Δ_inl G = _
    conv_lhs => rw [eq_const_add_linear_add_higherOrder G]
    rw [coeff_zero_taylorShift y₀ (f a), map_add, map_add, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, map_sum, mul_add, mul_add, ← map_mul, Finset.mul_sum]
    congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_single_one_taylorShift y₀ j (f a), map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, hsp]
    simp only [map_mul]; ring
  have hconst_mem : MvPolynomial.C (s ^ p * MvPolynomial.eval y₀ (f a)) -
      MvPolynomial.C (δ ^ 2) * MvPolynomial.rename Sum.inr (MvPolynomial.C (s ^ p * b a)) ∈ K := by
    have ha_mem : s ^ p * MvPolynomial.eval y₀ (f a) - δ ^ 2 * (s ^ p * b a) ∈ 𝔞 := by
      convert Ideal.mul_mem_left 𝔞 (s ^ p) (hf_eval a) using 1; ring
    rw [MvPolynomial.rename_C, ← map_mul, ← map_sub]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem MvPolynomial.C ha_mem)
  have hjac_lin : ∑ j : Fin n,
        MvPolynomial.C (MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
          linComb hr y₀ L H j =
      MvPolynomial.C (MvPolynomial.eval y₀ (∑ i : Fin q, (H i).det * L i)) *
        MvPolynomial.X (Sum.inl a) := by
    have hstep1 : ∑ j : Fin n,
          MvPolynomial.C (MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
            linComb hr y₀ L H j =
        ∑ i : Fin q, ∑ k : Fin n,
          MvPolynomial.C (MvPolynomial.eval y₀
            (∑ j : Fin n, MvPolynomial.pderiv j (f a) * (L i • (H i).adjugate) j k)) *
            tVar hr i k := by
      dsimp only [linComb]
      trans ∑ j : Fin n, ∑ i : Fin q, ∑ k : Fin n,
          MvPolynomial.C (MvPolynomial.eval y₀
            (MvPolynomial.pderiv j (f a) * (L i • (H i).adjugate) j k)) * tVar hr i k
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← map_mul MvPolynomial.C, ← map_mul (MvPolynomial.eval y₀)]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum MvPolynomial.C, ← map_sum (MvPolynomial.eval y₀)]
    have hstep2 : ∀ i : Fin q,
        ∑ k : Fin n,
            MvPolynomial.C (MvPolynomial.eval y₀
              (∑ j : Fin n, MvPolynomial.pderiv j (f a) * (L i • (H i).adjugate) j k)) *
              tVar hr i k =
          MvPolynomial.C (MvPolynomial.eval y₀ ((H i).det * L i)) *
            MvPolynomial.X (Sum.inl a) := fun i ↦ by
      rw [Finset.sum_eq_single (Fin.castLE hr a)]
      · rw [adjugate_mul_jacobian_top hr f (L i) (H i) (hH i) a,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, tVar_castLE]
      · intro k _ hk_ne
        rw [adjugate_mul_jacobian_top hr f (L i) (H i) (hH i) a,
          ite_eq_right_iff.mpr fun h ↦ (hk_ne h.symm).elim, map_zero, map_zero, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hstep1, Finset.sum_congr rfl fun i _ ↦ hstep2 i, ← Finset.sum_mul,
      ← map_sum MvPolynomial.C, ← map_sum (MvPolynomial.eval y₀)]
  have hlin_step1 :
      (∑ j : Fin n,
          MvPolynomial.C (s ^ (p - 1) * MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
            (MvPolynomial.C s * Δ_inl j)) -
        MvPolynomial.C (δ * s ^ (p - 1) *
            MvPolynomial.eval y₀ (∑ i : Fin q, (H i).det * L i)) *
          MvPolynomial.rename Sum.inr (MvPolynomial.X (Sum.inl a)) ∈ K := by
    refine Ideal.mem_sup_left ?_
    have hdiff :
        (∑ j : Fin n,
            MvPolynomial.C (s ^ (p - 1) * MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
              (MvPolynomial.C s * Δ_inl j)) -
          ∑ j : Fin n,
            MvPolynomial.C (s ^ (p - 1) * MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
              (MvPolynomial.C δ * MvPolynomial.rename Sum.inr (linComb hr y₀ L H j)) ∈ J_h := by
      rw [← Finset.sum_sub_distrib]; refine Ideal.sum_mem J_h fun j _ ↦ ?_
      rw [← mul_sub]; exact Ideal.mul_mem_left J_h _ (Ideal.subset_span ⟨j, rfl⟩)
    have hrhs_eq :
        (∑ j : Fin n,
            MvPolynomial.C (s ^ (p - 1) * MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
              (MvPolynomial.C δ *
                MvPolynomial.rename (@Sum.inr (Fin n) (auxIdx r q n)) (linComb hr y₀ L H j))) =
          MvPolynomial.C (δ * s ^ (p - 1) *
              MvPolynomial.eval y₀ (∑ i : Fin q, (H i).det * L i)) *
            MvPolynomial.rename (@Sum.inr (Fin n) (auxIdx r q n)) (MvPolynomial.X (Sum.inl a)) := by
      trans MvPolynomial.C (δ * s ^ (p - 1)) *
          MvPolynomial.rename (@Sum.inr (Fin n) (auxIdx r q n))
            (∑ j : Fin n, MvPolynomial.C (MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) *
              linComb hr y₀ L H j)
      · rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
          simp only [map_mul, MvPolynomial.rename_C]; ring
      · rw [hjac_lin, map_mul (MvPolynomial.rename Sum.inr), MvPolynomial.rename_C,
          ← mul_assoc, ← map_mul]
    rwa [hrhs_eq] at hdiff
  have hlin_step2 :
      MvPolynomial.C (δ * s ^ (p - 1) *
          MvPolynomial.eval y₀ (∑ i : Fin q, (H i).det * L i)) *
        MvPolynomial.rename Sum.inr (MvPolynomial.X (Sum.inl a)) -
      MvPolynomial.C (δ ^ 2) *
        MvPolynomial.rename Sum.inr (MvPolynomial.C (s ^ p) * MvPolynomial.X (Sum.inl a)) ∈ K := by
    have hsp : s ^ (p - 1) * s = s ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp1]
    have ha_mem : δ * s ^ (p - 1) * MvPolynomial.eval y₀ (∑ i : Fin q, (H i).det * L i) -
        δ ^ 2 * s ^ p ∈ 𝔞 := by
      convert Ideal.mul_mem_left 𝔞 (δ * s ^ (p - 1)) hP_eval using 1; rw [← hsp]; ring
    refine Ideal.mem_sup_right ?_
    rw [map_mul (MvPolynomial.rename Sum.inr), MvPolynomial.rename_C, ← mul_assoc, ← map_mul,
      ← sub_mul, ← map_sub]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem MvPolynomial.C ha_mem)
  have hhigh_mem : MvPolynomial.C (s ^ p) * MvPolynomial.aeval Δ_inl (higherOrder G) -
      MvPolynomial.C (δ ^ 2) *
        MvPolynomial.rename Sum.inr (quadRem hr y₀ L H δ s p (f a)) ∈ K := by
    refine Ideal.mem_sup_left ?_; dsimp [higherOrder, quadRem]
    rw [map_sum, Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem J_h fun d hd ↦ ?_
    obtain ⟨hd_supp, hd2⟩ := Finset.mem_filter.mp hd
    have hkp : (d.sum fun _ e ↦ e) ≤ p :=
      (MvPolynomial.le_totalDegree hd_supp).trans
        ((totalDegree_taylorShift_le y₀ (f a)).trans (hfp a))
    have hsp : s ^ p = s ^ (p - d.sum fun _ e ↦ e) * s ^ (d.sum fun _ e ↦ e) := by
      rw [← pow_add, Nat.sub_add_cancel hkp]
    have hδk : δ ^ (d.sum fun _ e ↦ e) = δ ^ 2 * δ ^ ((d.sum fun _ e ↦ e) - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hd2]
    have hbase := monomial_sub_mem_span_hRel hr y₀ L H δ s d (G.coeff d)
    dsimp only at hbase
    convert Ideal.mul_mem_left J_h (MvPolynomial.C (s ^ (p - d.sum fun _ e ↦ e))) hbase using 1
    rw [hsp, hδk]; simp only [map_mul, MvPolynomial.rename_C]; ring
  convert Ideal.add_mem K (Ideal.add_mem K hconst_mem (Ideal.add_mem K hlin_step1 hlin_step2))
    hhigh_mem using 1
  simp only [hsplit, gRel, map_add, mul_add]; ring

private noncomputable def sPrime {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (f : Fin r → MvPolynomial (Fin n) R) (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (b : Fin r → R)
    (p : ℕ) : MvPolynomial (auxIdx r q n) R :=
  (Matrix.of fun a₁ a₂ : Fin r ↦
    MvPolynomial.pderiv (Sum.inl a₂) (gRel hr f y₀ L H δ s b p a₁)).det

private lemma constantCoeff_sPrime_sub {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (f : Fin r → MvPolynomial (Fin n) R) (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (b : Fin r → R)
    (p : ℕ) :
    MvPolynomial.constantCoeff
        (sPrime hr f y₀ L H δ s b p - MvPolynomial.C (s ^ (r * p))) = 0 := by
  classical
  dsimp [sPrime]; rw [map_sub, MvPolynomial.constantCoeff_C, RingHom.map_det]
  have hmat : MvPolynomial.constantCoeff.mapMatrix
        (Matrix.of fun a₁ a₂ : Fin r ↦
          MvPolynomial.pderiv (Sum.inl a₂) (gRel hr f y₀ L H δ s b p a₁)) =
      Matrix.diagonal fun _ : Fin r ↦ s ^ p := by
    ext a₁ a₂
    have hq0 := constantCoeff_pderiv_eq_zero_of_mem_ker_sq (Sum.inl a₂)
      (quadRem_mem_ker_constantCoeff_sq hr y₀ L H δ s p (f a₁))
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, gRel, map_add,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      Sum.inl.injEq, hq0, add_zero, map_mul, MvPolynomial.constantCoeff_C, Matrix.diagonal_apply]
    by_cases h : a₂ = a₁
    · subst h; simp
    · simp [Ne.symm h]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm p r, sub_self]

private lemma pderiv_inl_rename_inr {R : Type*} [CommRing R] {σ τ : Type*} (i : σ)
    (Q : MvPolynomial τ R) :
    MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.rename (@Sum.inr σ τ) Q) = 0 := by
  classical
  refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  have hsub := MvPolynomial.vars_rename (@Sum.inr σ τ) Q hmem; simp at hsub

private lemma smoothing_naive_jacobiMatrix_det {R : Type*} [CommRing R] {n r q : ℕ} (hr : r ≤ n)
    (f : Fin r → MvPolynomial (Fin n) R) (y₀ : Fin n → R) (L : Fin q → MvPolynomial (Fin n) R)
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (δ s : R) (b : Fin r → R)
    (p : ℕ) :
    let rel : Fin n ⊕ Fin r → MvPolynomial (Fin n ⊕ auxIdx r q n) R :=
      Sum.elim (hRel hr y₀ L H δ s)
        (fun a ↦ MvPolynomial.rename Sum.inr (gRel hr f y₀ L H δ s b p a))
    let sel : Fin n ⊕ Fin r → Fin n ⊕ auxIdx r q n := Sum.map id Sum.inl
    have hsel : Function.Injective sel :=
      Function.Injective.sumMap Function.injective_id Sum.inl_injective
    (Algebra.PreSubmersivePresentation.naive (v := rel) sel hsel).jacobiMatrix.det =
      MvPolynomial.C (s ^ n) *
        MvPolynomial.rename Sum.inr (sPrime hr f y₀ L H δ s b p) := by
  classical
  intro rel sel hsel
  let Poly := MvPolynomial (Fin n ⊕ auxIdx r q n) R
  let M := (Algebra.PreSubmersivePresentation.naive (v := rel) sel hsel).jacobiMatrix
  let A_blk : Matrix (Fin n) (Fin n) Poly := Matrix.diagonal fun _ : Fin n ↦ MvPolynomial.C s
  let C_blk : Matrix (Fin r) (Fin n) Poly := Matrix.of fun a j ↦ M (Sum.inr a) (Sum.inl j)
  let D_blk : Matrix (Fin r) (Fin r) Poly :=
    (Matrix.of fun a₁ a₂ : Fin r ↦
      MvPolynomial.rename Sum.inr
        (MvPolynomial.pderiv (Sum.inl a₂) (gRel hr f y₀ L H δ s b p a₁)))ᵀ
  have hblocks : M = Matrix.fromBlocks A_blk (0 : Matrix (Fin n) (Fin r) Poly) C_blk D_blk := by
    refine Matrix.ext fun x y ↦ ?_; cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [M, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, sel, Sum.map_inl,
          id_eq, rel, Sum.elim_inl, hRel, map_sub, MvPolynomial.pderiv_C_mul, pderiv_inl_rename_inr,
          mul_zero, sub_zero, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply,
          Sum.inl.injEq, Matrix.fromBlocks_apply₁₁, A_blk, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      | inr b_idx =>
        simp [M, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, sel, rel,
          pderiv_inl_rename_inr]
    | inr a_idx =>
      cases y with
      | inl j => rfl
      | inr b_idx =>
        simp only [M, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, sel, Sum.map_inr, rel,
          Sum.elim_inr, Matrix.fromBlocks_apply₂₂, D_blk, Matrix.transpose_apply, Matrix.of_apply]
        exact MvPolynomial.pderiv_rename (@Sum.inr_injective (Fin n) (auxIdx r q n))
          (Sum.inl a_idx) (gRel hr f y₀ L H δ s b p b_idx)
  have hdetA : A_blk.det = MvPolynomial.C (s ^ n) := by simp [A_blk, Matrix.det_diagonal]
  have hdetD : D_blk.det = MvPolynomial.rename Sum.inr (sPrime hr f y₀ L H δ s b p) := by
    rw [Matrix.det_transpose]; dsimp [sPrime]
    rw [← AlgHom.coe_toRingHom (MvPolynomial.rename Sum.inr), RingHom.map_det]; rfl
  change M.det = _; rw [hblocks, Matrix.det_fromBlocks_zero₁₂, hdetA, hdetD]

/-! ### Unified Single-Step Taylor–Jacobian Smoothing over `(R, A')` -/

private theorem exists_standardSmooth_step_over_ring {R A' : Type u} [CommRing R] [CommRing A']
    [IsLocalRing A'] [Algebra R A'] {n r q : ℕ} (hr : r ≤ n)
    (I_R : Ideal (MvPolynomial (Fin n) R)) (f : Fin r → MvPolynomial (Fin n) R)
    (hf : ∀ a : Fin r, f a ∈ I_R) (L : Fin q → MvPolynomial (Fin n) R)
    (hL : ∀ i : Fin q, L i ∈ (Ideal.span (Set.range f)).colon (I_R : Set (MvPolynomial (Fin n) R)))
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hH : ∀ (i : Fin q) (a : Fin r) (j : Fin n),
      H i (Fin.castLE hr a) j = MvPolynomial.pderiv j (f a))
    (δ : R) (hδ_max : algebraMap R A' δ ∈ IsLocalRing.maximalIdeal A') (𝔞 : Ideal R)
    (hδ_reg_R : ∀ x : R, δ * x ∈ 𝔞 → x ∈ 𝔞)
    (hδ_reg_A' : ∀ z : A',
      algebraMap R A' δ * z ∈ 𝔞.map (algebraMap R A') → z ∈ 𝔞.map (algebraMap R A'))
    (y₀ : Fin n → R) (s : R) (hs_sub : s - 1 ∈ Ideal.span {δ}) (b : Fin r → R)
    (hP_eval : MvPolynomial.eval y₀ (∑ i : Fin q, (H i).det * L i) - δ * s ∈ 𝔞)
    (hf_eval : ∀ a : Fin r, MvPolynomial.eval y₀ (f a) - δ ^ 2 * b a ∈ 𝔞)
    (y : Fin n → A') (hy_I : ∀ p_I ∈ I_R, MvPolynomial.aeval y p_I = 0)
    (ε : Fin n → A') (hε : ∀ j : Fin n, ε j ∈ Ideal.span {algebraMap R A' δ})
    (hy_approx : ∀ j : Fin n,
      y j - algebraMap R A' (y₀ j) - (algebraMap R A' δ) ^ 2 * ε j ∈
        𝔞.map (algebraMap R A')) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra R W) (Y_W : Fin n → W)
      (ψ_W : W →ₐ[R] A' ⧸ 𝔞.map (algebraMap R A')),
      Algebra.IsStandardSmooth R W ∧
      (∀ p_I ∈ I_R, MvPolynomial.aeval Y_W p_I ∈ 𝔞.map (algebraMap R W)) ∧
      (∀ j : Fin n, ψ_W (Y_W j) = Ideal.Quotient.mk (𝔞.map (algebraMap R A')) (y j)) := by
  classical
  let P : MvPolynomial (Fin n) R := ∑ i : Fin q, (H i).det * L i
  let p : ℕ := max 1 (Finset.univ.sup fun a : Fin r ↦ (f a).totalDegree)
  have hp1 : 1 ≤ p := le_max_left 1 _
  have hfp : ∀ a : Fin r, (f a).totalDegree ≤ p := fun a ↦
    (Finset.le_sup (f := fun a : Fin r ↦ (f a).totalDegree) (Finset.mem_univ a)).trans
      (le_max_right 1 _)
  let m : ℕ := P.totalDegree
  let h := hRel hr y₀ L H δ s
  let g := gRel hr f y₀ L H δ s b p
  let s' := sPrime hr f y₀ L H δ s b p
  let s'' : MvPolynomial (auxIdx r q n) R :=
    MvPolynomial.C (s ^ (m + 1)) + posRem hr y₀ L H δ s P
  let rel : Fin n ⊕ Fin r → MvPolynomial (Fin n ⊕ auxIdx r q n) R :=
    Sum.elim h (fun a ↦ MvPolynomial.rename Sum.inr (g a))
  let sel : Fin n ⊕ Fin r → Fin n ⊕ auxIdx r q n := Sum.map id Sum.inl
  have hsel : Function.Injective sel :=
    Function.Injective.sumMap Function.injective_id Sum.inl_injective
  let J_hg : Ideal (MvPolynomial (Fin n ⊕ auxIdx r q n) R) := Ideal.span (Set.range rel)
  let S₀ : Type u := MvPolynomial (Fin n ⊕ auxIdx r q n) R ⧸ J_hg
  let P_pres : Algebra.PreSubmersivePresentation R S₀ (Fin n ⊕ auxIdx r q n) (Fin n ⊕ Fin r) :=
    Algebra.PreSubmersivePresentation.naive (v := rel) sel hsel
  have hjac_eq : P_pres.jacobian =
      Ideal.Quotient.mk J_hg (MvPolynomial.C (s ^ n) * MvPolynomial.rename Sum.inr s') := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact congrArg (algebraMap _ S₀) (smoothing_naive_jacobiMatrix_det hr f y₀ L H δ s b p)
  let V : Type u := Localization.Away P_pres.jacobian
  have : Algebra.IsStandardSmoothOfRelativeDimension P_pres.dimension R V :=
    P_pres.isStandardSmoothOfRelativeDimension_localizationAway V
  have : Algebra.IsStandardSmooth R V :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth P_pres.dimension
  let u₁ : V :=
    algebraMap S₀ V (Ideal.Quotient.mk J_hg (MvPolynomial.C s * MvPolynomial.rename Sum.inr s''))
  let W : Type u := Localization.Away u₁
  have : Algebra.IsStandardSmooth V W := Algebra.IsStandardSmooth.localization_away u₁
  have hSmoothW : Algebra.IsStandardSmooth R W := Algebra.IsStandardSmooth.trans R V W
  let κ : MvPolynomial (Fin n ⊕ auxIdx r q n) R →ₐ[R] W :=
    (IsScalarTower.toAlgHom R V W).comp
      ((IsScalarTower.toAlgHom R S₀ V).comp (Ideal.Quotient.mkₐ R J_hg))
  let Y_W : Fin n → W := fun j ↦ κ (MvPolynomial.X (Sum.inl j))
  have haeval_YW : MvPolynomial.aeval Y_W = κ.comp (MvPolynomial.rename Sum.inl) := by
    ext j; simp [Y_W]
  have hκ_C : ∀ r₀ : R, κ (MvPolynomial.C r₀) = algebraMap R W r₀ := fun r₀ ↦ by
    rw [← MvPolynomial.algebraMap_eq]; exact κ.commutes r₀
  have hκ_J : ∀ q_rel ∈ J_hg, κ q_rel = 0 := fun q_rel hq ↦ by
    change algebraMap V W (algebraMap S₀ V (Ideal.Quotient.mk J_hg q_rel)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero, map_zero]
  have hκ_K : ∀ q_rel ∈ J_hg ⊔ 𝔞.map MvPolynomial.C, κ q_rel ∈ 𝔞.map (algebraMap R W) := by
    intro q_rel hq; rw [Submodule.mem_sup] at hq; obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
    rw [map_add, hκ_J q₁ hq₁, zero_add]
    have hmap : (𝔞.map MvPolynomial.C).map κ.toRingHom ≤ 𝔞.map (algebraMap R W) := by
      rw [Ideal.map_map,
        show κ.toRingHom.comp MvPolynomial.C = algebraMap R W from RingHom.ext hκ_C]
    exact hmap (Ideal.mem_map_of_mem κ.toRingHom hq₂)
  have hJh_le : Ideal.span (Set.range h) ≤ J_hg :=
    Ideal.span_mono fun _ ⟨j, hj⟩ ↦ ⟨Sum.inl j, hj⟩
  have hg_mem_Jhg : ∀ a : Fin r, MvPolynomial.rename Sum.inr (g a) ∈ J_hg := fun a ↦
    Ideal.subset_span ⟨Sum.inr a, rfl⟩
  have hf_in_K : ∀ q_f ∈ Ideal.span (Set.range f),
      MvPolynomial.C (s ^ p) * MvPolynomial.rename Sum.inl q_f ∈ J_hg ⊔ 𝔞.map MvPolynomial.C := by
    intro q_f hqf; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hqf
    · rintro _ ⟨a, rfl⟩
      have hcong' := (sup_le_sup_right hJh_le _)
        (taylor_congr_f hr f L H hH y₀ δ s b 𝔞 hP_eval hf_eval hp1 hfp a)
      have hg_in : MvPolynomial.C (δ ^ 2) * MvPolynomial.rename Sum.inr (g a) ∈
          J_hg ⊔ 𝔞.map MvPolynomial.C :=
        Ideal.mem_sup_left (Ideal.mul_mem_left J_hg _ (hg_mem_Jhg a))
      have hsum := Ideal.add_mem _ hcong' hg_in; rwa [sub_add_cancel] at hsum
    · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add, mul_add]; exact Ideal.add_mem _ hx₁ hx₂
    · intro r_poly x₁ _ hx₁; rw [smul_eq_mul, map_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ hx₁
  have hprod_unit : IsUnit (algebraMap R W s * κ (MvPolynomial.rename Sum.inr s'')) := by
    have hu₁_unit : IsUnit (algebraMap V W u₁) := IsLocalization.Away.algebraMap_isUnit u₁
    rwa [show algebraMap R W s * κ (MvPolynomial.rename Sum.inr s'') = algebraMap V W u₁ by
      rw [← hκ_C s, ← map_mul]; rfl]
  have hs_unit_W : IsUnit (algebraMap R W s) := isUnit_of_mul_isUnit_left hprod_unit
  have hs''_unit_W : IsUnit (κ (MvPolynomial.rename Sum.inr s'')) :=
    isUnit_of_mul_isUnit_right hprod_unit
  have hYW_I : ∀ p_I ∈ I_R, MvPolynomial.aeval Y_W p_I ∈ 𝔞.map (algebraMap R W) := by
    let Rbar := R ⧸ 𝔞
    let Wbar := Rbar ⊗[R] W
    have : Algebra.IsStandardSmooth Rbar Wbar := inferInstance
    have : Algebra.Smooth Rbar Wbar := inferInstance
    have : Module.Flat Rbar Wbar := inferInstance
    have hδ_reg_Rbar : IsSMulRegular Rbar (Ideal.Quotient.mk 𝔞 δ) := by
      intro x₁ x₂ hx
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      simp only [smul_eq_mul, ← map_mul] at hx; rw [Ideal.Quotient.eq, ← mul_sub] at hx
      exact Ideal.Quotient.eq.mpr (hδ_reg_R _ hx)
    have hδ_reg_Wbar : IsSMulRegular Wbar (algebraMap Rbar Wbar (Ideal.Quotient.mk 𝔞 δ)) :=
      IsSMulRegular.of_flat hδ_reg_Rbar
    intro p_I hp_I
    have hPp_mem : P * p_I ∈ Ideal.span (Set.range f) := by
      dsimp [P]; rw [Finset.sum_mul]; refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (by simpa using Submodule.mem_colon.mp (hL i) p_I hp_I)
    have h1_mul := Ideal.mul_mem_left (J_hg ⊔ 𝔞.map MvPolynomial.C) (MvPolynomial.C (s ^ m))
      (hf_in_K (P * p_I) hPp_mem)
    have hP_cong := (sup_le_sup_right hJh_le _) (taylor_congr_pos hr y₀ L H δ s 𝔞 P hP_eval)
    have h2_mul := Ideal.mul_mem_right (MvPolynomial.C (s ^ p) * MvPolynomial.rename Sum.inl p_I)
      (J_hg ⊔ 𝔞.map MvPolynomial.C) hP_cong
    have htarget_K : MvPolynomial.C δ * MvPolynomial.C (s ^ p) * MvPolynomial.rename Sum.inr s'' *
        MvPolynomial.rename Sum.inl p_I ∈ J_hg ⊔ 𝔞.map MvPolynomial.C := by
      convert Ideal.sub_mem (J_hg ⊔ 𝔞.map MvPolynomial.C) h1_mul h2_mul using 1
      simp only [map_mul]; ring
    have hκ_mem := hκ_K _ htarget_K
    let π_Wbar : W →ₐ[R] Wbar := Algebra.TensorProduct.includeRight
    have hzero_Wbar : π_Wbar (κ (MvPolynomial.C δ * MvPolynomial.C (s ^ p) *
        MvPolynomial.rename Sum.inr s'' * MvPolynomial.rename Sum.inl p_I)) = 0 := by
      have hsymm : (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W 𝔞)
          (Ideal.Quotient.mk (𝔞.map (algebraMap R W))
            (κ (MvPolynomial.C δ * MvPolynomial.C (s ^ p) *
              MvPolynomial.rename Sum.inr s'' * MvPolynomial.rename Sum.inl p_I))) =
          π_Wbar (κ (MvPolynomial.C δ * MvPolynomial.C (s ^ p) *
            MvPolynomial.rename Sum.inr s'' * MvPolynomial.rename Sum.inl p_I)) := rfl
      rw [← hsymm, Ideal.Quotient.eq_zero_iff_mem.mpr hκ_mem, map_zero]
    have hsmul_eq : algebraMap Rbar Wbar (Ideal.Quotient.mk 𝔞 δ) •
        (π_Wbar (algebraMap R W s ^ p * κ (MvPolynomial.rename Sum.inr s'')) *
          π_Wbar (MvPolynomial.aeval Y_W p_I)) = 0 := by
      rw [smul_eq_mul]
      have halg : algebraMap Rbar Wbar (Ideal.Quotient.mk 𝔞 δ) = π_Wbar (algebraMap R W δ) := by
        change (Ideal.Quotient.mk 𝔞 δ) ⊗ₜ[R] (1 : W) = (1 : Rbar) ⊗ₜ[R] algebraMap R W δ
        have hmk : δ • (1 : Rbar) = Ideal.Quotient.mk 𝔞 δ := by rw [Algebra.smul_def, mul_one]; rfl
        rw [← hmk, TensorProduct.smul_tmul δ 1 1, Algebra.smul_def, mul_one]
      have hpI_eq : MvPolynomial.aeval Y_W p_I = κ (MvPolynomial.rename Sum.inl p_I) :=
        AlgHom.congr_fun haeval_YW p_I
      have hsp_eq : algebraMap R W s ^ p = κ (MvPolynomial.C (s ^ p)) := by
        rw [hκ_C (s ^ p), map_pow]
      rw [halg, ← hκ_C δ, hpI_eq, hsp_eq, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, ← mul_assoc, ← mul_assoc]
      exact hzero_Wbar
    have hprod_zero := hδ_reg_Wbar (hsmul_eq.trans (smul_zero _).symm)
    have hunit_Wbar :
        IsUnit (π_Wbar (algebraMap R W s ^ p * κ (MvPolynomial.rename Sum.inr s''))) :=
      ((hs_unit_W.pow p).mul hs''_unit_W).map π_Wbar
    have hp_zero := (hunit_Wbar.mul_right_eq_zero).mp hprod_zero
    exact Ideal.Quotient.eq_zero_iff_mem.mp <|
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W 𝔞).injective
        (hp_zero.trans (map_zero _).symm)
  let tAssgn : auxIdx r q n → A' := fun v ↦
    match v with
    | Sum.inl a =>
      ∑ j : Fin n, algebraMap R A' (MvPolynomial.eval y₀ (MvPolynomial.pderiv j (f a))) * ε j
    | Sum.inr (i, m_idx) =>
      ∑ j : Fin n, algebraMap R A' (MvPolynomial.eval y₀ (H i ⟨r + m_idx.1, by omega⟩ j)) * ε j
  have htAssgn_tVar : ∀ (i : Fin q) (k : Fin n),
      MvPolynomial.aeval tAssgn (tVar (R := R) hr i k) =
        ∑ j : Fin n, algebraMap R A' (MvPolynomial.eval y₀ (H i k j)) * ε j := by
    intro i k; dsimp [tVar]; split_ifs with hk
    · simp only [MvPolynomial.aeval_X, tAssgn]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hH i ⟨k.1, hk⟩ j, show Fin.castLE hr ⟨k.1, hk⟩ = k from Fin.ext rfl]
    · simp only [MvPolynomial.aeval_X, tAssgn]
      rw [show (⟨r + (k.1 - r), by omega⟩ : Fin n) = k from Fin.ext (by dsimp; omega)]
  have htAssgn_max : ∀ v : auxIdx r q n, tAssgn v ∈ IsLocalRing.maximalIdeal A' := by
    have hε_max : ∀ j : Fin n, ε j ∈ IsLocalRing.maximalIdeal A' := fun j ↦
      (Ideal.span_singleton_le_iff_mem _).mpr hδ_max (hε j)
    intro v; rcases v with a | ⟨i, m_idx⟩ <;>
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hε_max j)
  let φ : MvPolynomial (Fin n ⊕ auxIdx r q n) R →ₐ[R] A' :=
    MvPolynomial.aeval (Sum.elim y tAssgn)
  have hφ_inr : ∀ Q : MvPolynomial (auxIdx r q n) R,
      φ (MvPolynomial.rename Sum.inr Q) = MvPolynomial.aeval tAssgn Q := by
    have hcomp : φ.comp (MvPolynomial.rename Sum.inr) = MvPolynomial.aeval tAssgn :=
      MvPolynomial.algHom_ext fun v ↦ by simp [φ]
    exact AlgHom.congr_fun hcomp
  have hφ_inl : ∀ Q : MvPolynomial (Fin n) R,
      φ (MvPolynomial.rename Sum.inl Q) = MvPolynomial.aeval y Q := by
    have hcomp : φ.comp (MvPolynomial.rename Sum.inl) = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun j ↦ by simp [φ]
    exact AlgHom.congr_fun hcomp
  let 𝔞' : Ideal A' := 𝔞.map (algebraMap R A')
  have hφ_h : ∀ j₀ : Fin n, φ (h j₀) ∈ 𝔞' := by
    intro j₀
    have hsum_eval : φ (MvPolynomial.rename Sum.inr (linComb hr y₀ L H j₀)) =
        algebraMap R A' (MvPolynomial.eval y₀ P) * ε j₀ := by
      rw [hφ_inr]; dsimp only [linComb]; rw [map_sum]
      have h_per_i : ∀ i : Fin q,
          (MvPolynomial.aeval tAssgn)
              (∑ k : Fin n,
                MvPolynomial.C (MvPolynomial.eval y₀ ((L i • (H i).adjugate) j₀ k)) *
                  tVar hr i k) =
            algebraMap R A' (MvPolynomial.eval y₀ ((H i).det * L i)) * ε j₀ := by
        intro i; rw [map_sum]
        have hstep_a : ∑ k : Fin n,
              (MvPolynomial.aeval tAssgn)
                (MvPolynomial.C (MvPolynomial.eval y₀ ((L i • (H i).adjugate) j₀ k)) *
                  tVar hr i k) =
            ∑ j : Fin n,
              algebraMap R A' (MvPolynomial.eval y₀
                (∑ k : Fin n, (L i • (H i).adjugate) j₀ k * H i k j)) * ε j := by
          trans ∑ k : Fin n, ∑ j : Fin n,
              algebraMap R A'
                (MvPolynomial.eval y₀ ((L i • (H i).adjugate) j₀ k * H i k j)) * ε j
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, MvPolynomial.aeval_C, htAssgn_tVar, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, ← map_mul (algebraMap R A'), ← map_mul (MvPolynomial.eval y₀)]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_mul, ← map_sum (algebraMap R A'), ← map_sum (MvPolynomial.eval y₀)]
        rw [hstep_a, Finset.sum_eq_single j₀]
        · rw [adjugate_mul_completed_apply (L i) (H i) j₀,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        · intro j _ hj
          rw [adjugate_mul_completed_apply (L i) (H i) j₀,
            ite_eq_right_iff.mpr fun h ↦ (hj h.symm).elim, map_zero, map_zero, zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
      rw [Finset.sum_congr rfl fun i _ ↦ h_per_i i, ← Finset.sum_mul,
        ← map_sum (algebraMap R A'), ← map_sum (MvPolynomial.eval y₀)]
    have hφ_eq : φ (h j₀) = algebraMap R A' s * (y j₀ - algebraMap R A' (y₀ j₀)) -
        algebraMap R A' δ * (algebraMap R A' (MvPolynomial.eval y₀ P) * ε j₀) := by
      simp [h, hRel, φ, hsum_eval]
    rw [hφ_eq]
    have h1 := Ideal.mul_mem_left 𝔞' (algebraMap R A' s) (hy_approx j₀)
    have hP_A' : algebraMap R A' (MvPolynomial.eval y₀ P) -
        algebraMap R A' δ * algebraMap R A' s ∈ 𝔞' := by
      have hm := Ideal.mem_map_of_mem (algebraMap R A') hP_eval; rwa [map_sub, map_mul] at hm
    have h2 := Ideal.mul_mem_right (ε j₀) 𝔞' (Ideal.mul_mem_left 𝔞' (algebraMap R A' δ) hP_A')
    convert Ideal.sub_mem 𝔞' h1 h2 using 1; ring
  have hφ_g : ∀ a : Fin r, φ (MvPolynomial.rename Sum.inr (g a)) ∈ 𝔞' := by
    intro a
    have hcong := taylor_congr_f hr f L H hH y₀ δ s b 𝔞 hP_eval hf_eval hp1 hfp a
    have hφ_sup : ∀ q_rel ∈ Ideal.span (Set.range h) ⊔ 𝔞.map MvPolynomial.C, φ q_rel ∈ 𝔞' := by
      intro q_rel hq; rw [Submodule.mem_sup] at hq; obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
      have hle_h : Ideal.span (Set.range h) ≤ 𝔞'.comap φ.toRingHom := by
        rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hφ_h j
      have hq₁_mem : φ q₁ ∈ 𝔞' := hle_h hq₁
      rw [map_add]; refine Ideal.add_mem 𝔞' hq₁_mem ?_
      have hmap : (𝔞.map MvPolynomial.C).map φ.toRingHom ≤ 𝔞' := by
        rw [Ideal.map_map]
        have hcomp : φ.toRingHom.comp MvPolynomial.C = algebraMap R A' := by
          ext r₀; change φ (MvPolynomial.C r₀) = _
          rw [← MvPolynomial.algebraMap_eq]; exact φ.commutes r₀
        rw [hcomp]
      exact hmap (Ideal.mem_map_of_mem φ.toRingHom hq₂)
    have hval := hφ_sup _ hcong
    rw [map_sub, map_mul, map_mul, hφ_inl, hy_I (f a) (hf a), mul_zero, zero_sub,
      Ideal.neg_mem_iff] at hval
    have hval' :
        algebraMap R A' δ * (algebraMap R A' δ * φ (MvPolynomial.rename Sum.inr (g a))) ∈ 𝔞' := by
      simpa [MvPolynomial.aeval_C, map_pow, sq, mul_assoc] using hval
    exact hδ_reg_A' _ (hδ_reg_A' _ hval')
  have hJhg_ker : J_hg ≤ RingHom.ker ((Ideal.Quotient.mkₐ R 𝔞').comp φ) := by
    rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    rcases idx with j | a
    · exact hφ_h j
    · exact hφ_g a
  let ψ_S₀ : S₀ →ₐ[R] A' ⧸ 𝔞' :=
    Ideal.Quotient.liftₐ J_hg ((Ideal.Quotient.mkₐ R 𝔞').comp φ) hJhg_ker
  have hψ_S₀_mk : ∀ q_poly : MvPolynomial (Fin n ⊕ auxIdx r q n) R,
      ψ_S₀ (Ideal.Quotient.mk J_hg q_poly) = Ideal.Quotient.mk 𝔞' (φ q_poly) := fun _ ↦ rfl
  have hs_unit_A' : IsUnit (algebraMap R A' s) := by
    refine isUnit_of_sub_mem_maximalIdeal isUnit_one ?_
    have hmem : algebraMap R A' (s - 1) ∈ Ideal.span {algebraMap R A' δ} := by
      have := Ideal.mem_map_of_mem (algebraMap R A') hs_sub
      rwa [Ideal.map_span, Set.image_singleton] at this
    simpa using (Ideal.span_singleton_le_iff_mem _).mpr hδ_max hmem
  have hs'_unit_A' : IsUnit (φ (MvPolynomial.rename Sum.inr s')) := by
    rw [hφ_inr]; refine isUnit_of_sub_mem_maximalIdeal (hs_unit_A'.pow (r * p)) ?_
    simpa [map_sub, map_pow] using aeval_mem_maximalIdeal_of_constantCoeff_eq_zero tAssgn
      htAssgn_max (constantCoeff_sPrime_sub hr f y₀ L H δ s b p)
  have hs''_unit_A' : IsUnit (φ (MvPolynomial.rename Sum.inr s'')) := by
    rw [hφ_inr]; refine isUnit_of_sub_mem_maximalIdeal (hs_unit_A'.pow (m + 1)) ?_
    have hc : MvPolynomial.constantCoeff (s'' - MvPolynomial.C (s ^ (m + 1))) = 0 := by
      simp [s'', constantCoeff_posRem]
    simpa [map_sub, map_pow] using
      aeval_mem_maximalIdeal_of_constantCoeff_eq_zero tAssgn htAssgn_max hc
  have hjac_unit : IsUnit (ψ_S₀ P_pres.jacobian) := by
    rw [hjac_eq, hψ_S₀_mk, map_mul, MvPolynomial.aeval_C, map_pow]
    exact ((hs_unit_A'.pow n).mul hs'_unit_A').map (Ideal.Quotient.mk 𝔞')
  let ψ_V : V →ₐ[R] A' ⧸ 𝔞' :=
    IsLocalization.Away.liftAlgHom P_pres.jacobian (f := ψ_S₀) hjac_unit
  have hu₁_unit_quot : IsUnit (ψ_V u₁) := by
    have heq_u₁ : ψ_V u₁ =
        ψ_S₀ (Ideal.Quotient.mk J_hg (MvPolynomial.C s * MvPolynomial.rename Sum.inr s'')) :=
      IsLocalization.Away.lift_eq P_pres.jacobian hjac_unit _
    rw [heq_u₁, hψ_S₀_mk, map_mul, MvPolynomial.aeval_C]
    exact (hs_unit_A'.mul hs''_unit_A').map (Ideal.Quotient.mk 𝔞')
  let ψ_W : W →ₐ[R] A' ⧸ 𝔞' :=
    IsLocalization.Away.liftAlgHom u₁ (f := ψ_V) hu₁_unit_quot
  refine ⟨W, inferInstance, inferInstance, Y_W, ψ_W, hSmoothW, hYW_I, fun j ↦ ?_⟩
  have h1 : ψ_W (Y_W j) =
      ψ_V (algebraMap S₀ V (Ideal.Quotient.mk J_hg (MvPolynomial.X (Sum.inl j)))) :=
    IsLocalization.Away.lift_eq u₁ hu₁_unit_quot _
  have h2 : ψ_V (algebraMap S₀ V (Ideal.Quotient.mk J_hg (MvPolynomial.X (Sum.inl j)))) =
      ψ_S₀ (Ideal.Quotient.mk J_hg (MvPolynomial.X (Sum.inl j))) :=
    IsLocalization.Away.lift_eq P_pres.jacobian hjac_unit _
  rw [h1, h2, hψ_S₀_mk]; simp [φ, 𝔞']

/-! ### Main Theorems: Modulo `d ^ 3` Smoothing and Full Two-Step Smoothing -/

private lemma eval_mem_span_pair_of_approx {A A' : Type u} [CommRing A] [IsLocalRing A]
    [CommRing A'] [IsLocalRing A'] [Algebra A A'] [Module.Flat A A']
    [IsLocalHom (algebraMap A A')] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (J : Ideal A) (y' : Fin n → A)
    (hy' : ∀ j : Fin n,
      v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
        J.map (algebraMap A A'))
    {q_poly : MvPolynomial (Fin n) A} (hq : q_poly ∈ I) :
    MvPolynomial.eval y' q_poly ∈ J := by
  have : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J' := J.map (algebraMap A A')
  let y : Fin n → A' := fun j ↦ v (Ideal.Quotient.mk I (MvPolynomial.X j))
  have hy_zero : MvPolynomial.aeval y q_poly = 0 := by
    have hcomp : MvPolynomial.aeval y = v.comp (Ideal.Quotient.mkₐ A I) := by ext j; simp [y]
    rw [AlgHom.congr_fun hcomp q_poly, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  have hhom_eq :
      ((Ideal.Quotient.mkₐ A J').comp (Algebra.ofId A A')).comp (MvPolynomial.aeval y') =
        (Ideal.Quotient.mkₐ A J').comp (MvPolynomial.aeval y) := by
    ext j; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Algebra.ofId_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr (hy' j)).symm
  have hmk_eq := AlgHom.congr_fun hhom_eq q_poly
  simp only [AlgHom.comp_apply, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk, hy_zero, map_zero,
    Ideal.Quotient.eq_zero_iff_mem] at hmk_eq
  rw [MvPolynomial.aeval_def y' q_poly] at hmk_eq
  have hcomap : MvPolynomial.eval y' q_poly ∈ J'.comap (algebraMap A A') := hmk_eq
  rwa [J.comap_map_eq_self_of_faithfullyFlat] at hcomap

private lemma reg_mod_ideal_on_flat_target {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] [Module.Flat A A'] (J : Ideal A) {d' : A}
    (hd'_reg : ∀ x : A, d' * x ∈ J → x ∈ J) :
    ∀ z : A', algebraMap A A' d' * z ∈ J.map (algebraMap A A') →
      z ∈ J.map (algebraMap A A') := by
  let Abar := A ⧸ J
  have : Module.Flat Abar (Abar ⊗[A] A') := inferInstance
  have hreg_bar : IsSMulRegular Abar (Ideal.Quotient.mk J d') := by
    intro x₁ x₂ hx
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    simp only [smul_eq_mul, ← map_mul] at hx; rw [Ideal.Quotient.eq, ← mul_sub] at hx
    exact Ideal.Quotient.eq.mpr (hd'_reg _ hx)
  have hreg_tensor : IsSMulRegular ((A ⧸ J) ⊗[A] A')
      (algebraMap (A ⧸ J) ((A ⧸ J) ⊗[A] A') (Ideal.Quotient.mk J d')) :=
    IsSMulRegular.of_flat hreg_bar
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' J
  intro z hz
  have hsmul : algebraMap (A ⧸ J) ((A ⧸ J) ⊗[A] A') (Ideal.Quotient.mk J d') •
      e (Ideal.Quotient.mk _ z) = 0 := by
    rw [smul_eq_mul]
    have heq : algebraMap (A ⧸ J) ((A ⧸ J) ⊗[A] A') (Ideal.Quotient.mk J d') *
        e (Ideal.Quotient.mk _ z) = e (Ideal.Quotient.mk _ (algebraMap A A' d' * z)) := by
      change (Ideal.Quotient.mk J d' ⊗ₜ[A] (1 : A')) * ((1 : A ⧸ J) ⊗ₜ[A] z) =
        (1 : A ⧸ J) ⊗ₜ[A] (algebraMap A A' d' * z)
      have hmk : d' • (1 : A ⧸ J) = Ideal.Quotient.mk J d' := by rw [Algebra.smul_def, mul_one]; rfl
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← hmk,
        TensorProduct.smul_tmul d' 1 z, Algebra.smul_def]
    rw [heq, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  have hzero := hreg_tensor (hsmul.trans (smul_zero _).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hzero.trans (map_zero _).symm))

private lemma map_mem_maximalIdeal_of_isLocalHom {A A' : Type*} [CommRing A] [IsLocalRing A]
    [CommRing A'] [IsLocalRing A'] (φ : A →+* A') [IsLocalHom φ] {x : A}
    (hx : x ∈ IsLocalRing.maximalIdeal A) : φ x ∈ IsLocalRing.maximalIdeal A' := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  exact fun hu ↦ hx (isUnit_of_map_unit φ x hu)

/-- Given a flat local homomorphism `A → A'` into a Henselian local ring `A'`, elements `d, d'` in
the maximal ideal of `A` with `d'` regular on `A ⧸ Ideal.span {d ^ 3}`, an approximation `y'` in
`A` to `v(Y)` modulo `(d ^ 3, d' ^ 3) A'`, and completed Jacobian minor data `(f', L', H')` for
`d'`, there exist a standard smooth `A`-algebra `D`, an `A`-algebra homomorphism `ω : D →ₐ[A] A'`,
and coordinates `Y' : Fin n → D` sending `I` into `d ^ 3 D` and matching `v(Y)` modulo
`d ^ 3 A'`. -/
theorem exists_standardSmooth_henselian_lift_mod_dCube {A A' : Type u} [CommRing A]
    [IsLocalRing A] [CommRing A'] [HenselianLocalRing A'] [Algebra A A'] [Module.Flat A A']
    [IsLocalHom (algebraMap A A')] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (d d' : A)
    (hd_mem : d ∈ IsLocalRing.maximalIdeal A) (hd'_mem : d' ∈ IsLocalRing.maximalIdeal A)
    (hd'_reg : ∀ x : A, d' * x ∈ Ideal.span {d ^ 3} → x ∈ Ideal.span {d ^ 3}) (y' : Fin n → A)
    (hy' : ∀ j : Fin n, v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
      (Ideal.span {d ^ 3, d' ^ 3} : Ideal A).map (algebraMap A A'))
    {r' q' : ℕ} (hr' : r' ≤ n) (f' : Fin r' → MvPolynomial (Fin n) A)
    (hf' : ∀ a : Fin r', f' a ∈ I) (L' : Fin q' → MvPolynomial (Fin n) A)
    (hL' : ∀ i : Fin q',
      L' i ∈ (Ideal.span (Set.range f')).colon (I : Set (MvPolynomial (Fin n) A)))
    (H' : Fin q' → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A))
    (hH' : ∀ (i : Fin q') (a : Fin r') (j : Fin n),
      H' i (Fin.castLE hr' a) j = MvPolynomial.pderiv j (f' a))
    (hP' : (∑ i : Fin q', (H' i).det * L' i) - MvPolynomial.C d' ∈ I) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A D) (ω : D →ₐ[A] A') (Y' : Fin n → D),
      Algebra.IsStandardSmooth A D ∧
      (∀ p_I ∈ I, MvPolynomial.aeval Y' p_I ∈ (Ideal.span {d ^ 3} : Ideal A).map (algebraMap A D)) ∧
      (∀ j : Fin n, v (Ideal.Quotient.mk I (MvPolynomial.X j)) - ω (Y' j) ∈
        (Ideal.span {d ^ 3} : Ideal A).map (algebraMap A A')) := by
  let J₃ : Ideal A := Ideal.span {d ^ 3}
  let J₃' : Ideal A' := J₃.map (algebraMap A A')
  let J_pair : Ideal A := Ideal.span {d ^ 3, d' ^ 3}
  let P' : MvPolynomial (Fin n) A := ∑ i : Fin q', (H' i).det * L' i
  have hP'_eval_pair : MvPolynomial.eval y' P' - d' ∈ J_pair := by
    have hmem := eval_mem_span_pair_of_approx I v J_pair y' hy' hP'
    rwa [map_sub, MvPolynomial.eval_C] at hmem
  obtain ⟨u₀, w₀, huw₀⟩ := Ideal.mem_span_pair.mp hP'_eval_pair
  let s : A := 1 + d' ^ 2 * w₀
  have hs_sub : s - 1 ∈ Ideal.span {d'} := Ideal.mem_span_singleton.mpr ⟨d' * w₀, by ring⟩
  have hP'_eval : MvPolynomial.eval y' P' - d' * s ∈ J₃ := by
    refine Ideal.mem_span_singleton.mpr ⟨u₀, ?_⟩; dsimp [s]; linear_combination -huw₀
  have hf'_pair : ∀ a : Fin r', ∃ b_a : A, MvPolynomial.eval y' (f' a) - d' ^ 2 * b_a ∈ J₃ :=
    fun a ↦ by
      obtain ⟨u_a, w_a, huwa⟩ :=
        Ideal.mem_span_pair.mp (eval_mem_span_pair_of_approx I v J_pair y' hy' (hf' a))
      exact ⟨d' * w_a, Ideal.mem_span_singleton.mpr ⟨u_a, by linear_combination -huwa⟩⟩
  choose b' hb' using hf'_pair
  let y : Fin n → A' := fun j ↦ v (Ideal.Quotient.mk I (MvPolynomial.X j))
  have hy_I : ∀ p_I ∈ I, MvPolynomial.aeval y p_I = 0 := by
    have hcomp : MvPolynomial.aeval y = v.comp (Ideal.Quotient.mkₐ A I) := by ext j; simp [y]
    intro p_I hp_I
    rw [AlgHom.congr_fun hcomp p_I, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp_I, map_zero]
  have hy_eps : ∀ j : Fin n,
      ∃ ε_j : A', ε_j ∈ Ideal.span {algebraMap A A' d'} ∧
        y j - algebraMap A A' (y' j) - (algebraMap A A' d') ^ 2 * ε_j ∈ J₃' := fun j ↦ by
    have hj_mem : y j - algebraMap A A' (y' j) ∈
        Ideal.span {algebraMap A A' (d ^ 3), algebraMap A A' (d' ^ 3)} := by
      have := hy' j; rwa [Ideal.map_span, Set.image_pair] at this
    obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.mp hj_mem
    refine ⟨algebraMap A A' d' * c₂, Ideal.mem_span_singleton.mpr ⟨c₂, rfl⟩, ?_⟩
    rw [show J₃' = Ideal.span {algebraMap A A' (d ^ 3)} by simp [J₃', J₃, Ideal.map_span]]
    refine Ideal.mem_span_singleton.mpr ⟨c₁, ?_⟩
    rw [map_pow (algebraMap A A') d' 3] at hc; linear_combination -hc
  choose ε hε_mem hy_approx using hy_eps
  have hd'_max_A' := map_mem_maximalIdeal_of_isLocalHom (algebraMap A A') hd'_mem
  have hd'_reg_A' := reg_mod_ideal_on_flat_target (A' := A') J₃ hd'_reg
  obtain ⟨D, instRingD, instAlgAD, Y', ψ_D, hSmoothD, hY'_I, hψ_Y'⟩ :=
    exists_standardSmooth_step_over_ring hr' I f' hf' L' hL' H' hH' d' hd'_max_A' J₃ hd'_reg
      hd'_reg_A' y' s hs_sub b' hP'_eval hb' y hy_I ε hε_mem hy_approx
  have hJ₃'_le_max : J₃' ≤ IsLocalRing.maximalIdeal A' := by
    have hd_max_A' := map_mem_maximalIdeal_of_isLocalHom (algebraMap A A') hd_mem
    have hd3_max : algebraMap A A' (d ^ 3) ∈ IsLocalRing.maximalIdeal A' := by
      rw [map_pow]; exact Ideal.pow_mem_of_mem _ hd_max_A' 3 (by omega)
    rwa [show J₃' = Ideal.span {algebraMap A A' (d ^ 3)} by simp [J₃', J₃, Ideal.map_span],
      Ideal.span_singleton_le_iff_mem]
  have : HenselianRing A' J₃' := Ideal.henselianRing_of_le hJ₃'_le_max
  obtain ⟨ω, hω⟩ := TauCeti.HenselianRing.comp_surjective_of_isStandardSmooth J₃' ψ_D
  refine ⟨D, instRingD, instAlgAD, ω, Y', hSmoothD, hY'_I, fun j ↦ ?_⟩
  have hj_eq : Ideal.Quotient.mk J₃' (ω (Y' j)) = Ideal.Quotient.mk J₃' (y j) := by
    simpa [hψ_Y' j] using AlgHom.congr_fun hω (Y' j)
  exact Ideal.Quotient.eq.mp hj_eq.symm

/-- Modulo `d ^ 3`, under the hypotheses of `exists_standardSmooth_henselian_lift_mod_dCube`,
there exists a standard smooth `A`-algebra `D` such that the base-changed morphism
`v̄ : (A ⧸ Ideal.span {d ^ 3}) ⊗[A] (MvPolynomial (Fin n) A ⧸ I) →ₐ[A ⧸ Ideal.span {d ^ 3}]
  A' ⧸ (Ideal.span {d ^ 3}).map (algebraMap A A')`
factors through `(A ⧸ Ideal.span {d ^ 3}) ⊗[A] D`. -/
theorem exists_standardSmooth_mod_dCube_factorization {A A' : Type u} [CommRing A]
    [IsLocalRing A] [CommRing A'] [HenselianLocalRing A'] [Algebra A A'] [Module.Flat A A']
    [IsLocalHom (algebraMap A A')] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (d d' : A)
    (hd_mem : d ∈ IsLocalRing.maximalIdeal A) (hd'_mem : d' ∈ IsLocalRing.maximalIdeal A)
    (hd'_reg : ∀ x : A, d' * x ∈ Ideal.span {d ^ 3} → x ∈ Ideal.span {d ^ 3}) (y' : Fin n → A)
    (hy' : ∀ j : Fin n, v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
      (Ideal.span {d ^ 3, d' ^ 3} : Ideal A).map (algebraMap A A'))
    {r' q' : ℕ} (hr' : r' ≤ n) (f' : Fin r' → MvPolynomial (Fin n) A)
    (hf' : ∀ a : Fin r', f' a ∈ I) (L' : Fin q' → MvPolynomial (Fin n) A)
    (hL' : ∀ i : Fin q',
      L' i ∈ (Ideal.span (Set.range f')).colon (I : Set (MvPolynomial (Fin n) A)))
    (H' : Fin q' → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A))
    (hH' : ∀ (i : Fin q') (a : Fin r') (j : Fin n),
      H' i (Fin.castLE hr' a) j = MvPolynomial.pderiv j (f' a))
    (hP' : (∑ i : Fin q', (H' i).det * L' i) - MvPolynomial.C d' ∈ I) :
    let J₃ : Ideal A := Ideal.span {d ^ 3}
    let Abar := A ⧸ J₃
    let vbar : Abar ⊗[A] (MvPolynomial (Fin n) A ⧸ I) →ₐ[Abar]
        A' ⧸ J₃.map (algebraMap A A') :=
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' J₃).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id Abar Abar) v)
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A D)
      (αbar : Abar ⊗[A] (MvPolynomial (Fin n) A ⧸ I) →ₐ[Abar] Abar ⊗[A] D)
      (ωbar : Abar ⊗[A] D →ₐ[Abar] A' ⧸ J₃.map (algebraMap A A')),
      Algebra.IsStandardSmooth A D ∧ ωbar.comp αbar = vbar := by
  intro J₃ Abar vbar
  obtain ⟨D, instRingD, instAlgAD, ω, Y', hSmoothD, hY'_I, hω_Y'⟩ :=
    exists_standardSmooth_henselian_lift_mod_dCube I v d d' hd_mem hd'_mem hd'_reg y' hy'
      hr' f' hf' L' hL' H' hH' hP'
  let incD : D →ₐ[A] Abar ⊗[A] D := Algebra.TensorProduct.includeRight
  have hker_I : I ≤ RingHom.ker (incD.comp (MvPolynomial.aeval Y')) := by
    intro p_I hp_I; rw [RingHom.mem_ker, AlgHom.comp_apply]
    have hsymm : (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D J₃)
        (Ideal.Quotient.mk (J₃.map (algebraMap A D)) (MvPolynomial.aeval Y' p_I)) =
        incD (MvPolynomial.aeval Y' p_I) := rfl
    rw [← hsymm, Ideal.Quotient.eq_zero_iff_mem.mpr (hY'_I p_I hp_I), map_zero]
  let α₀ : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] Abar ⊗[A] D :=
    Ideal.Quotient.liftₐ I (incD.comp (MvPolynomial.aeval Y')) hker_I
  let αbar : Abar ⊗[A] (MvPolynomial (Fin n) A ⧸ I) →ₐ[Abar] Abar ⊗[A] D :=
    Algebra.TensorProduct.lift (Algebra.ofId Abar (Abar ⊗[A] D)) α₀ fun _ _ ↦ Commute.all _ _
  let ωbar : Abar ⊗[A] D →ₐ[Abar] A' ⧸ J₃.map (algebraMap A A') :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' J₃).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id Abar Abar) ω)
  refine ⟨D, instRingD, instAlgAD, αbar, ωbar, hSmoothD, ?_⟩
  apply Algebra.TensorProduct.ext
  · ext
  · apply Ideal.Quotient.algHom_ext; ext j
    have heq_mk := (Ideal.Quotient.eq.mpr (hω_Y' j)).symm
    have hα₀ : α₀ (Ideal.Quotient.mk I (MvPolynomial.X j)) = (1 : Abar) ⊗ₜ[A] Y' j := by
      change (incD.comp (MvPolynomial.aeval Y')) (MvPolynomial.X j) = _; simp [incD]
    have hlhs : ωbar (αbar ((1 : Abar) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.X j))) =
        Ideal.Quotient.mk (J₃.map (algebraMap A A')) (ω (Y' j)) := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hα₀]
      change (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' J₃).symm
        ((1 : Abar) ⊗ₜ[A] ω (Y' j)) = _
      rw [← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk A' J₃ (ω (Y' j)),
        AlgEquiv.symm_apply_apply]
    have hrhs : vbar ((1 : Abar) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.X j)) =
        Ideal.Quotient.mk (J₃.map (algebraMap A A'))
          (v (Ideal.Quotient.mk I (MvPolynomial.X j))) := by
      change (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' J₃).symm
        ((1 : Abar) ⊗ₜ[A] v (Ideal.Quotient.mk I (MvPolynomial.X j))) = _
      rw [← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk A' J₃
        (v (Ideal.Quotient.mk I (MvPolynomial.X j))), AlgEquiv.symm_apply_apply]
    change ωbar (αbar ((1 : Abar) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.X j))) =
      vbar ((1 : Abar) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.X j))
    rw [hlhs, hrhs, heq_mk]

/-- **Two-step multivariate Taylor–Jacobian smoothing**: given a flat local homomorphism
`A → A'` into a Henselian local ring `A'`, elements `d, d'` in the maximal ideal of `A` with `d`
regular on `A` and `d'` regular on `A ⧸ Ideal.span {d ^ 3}`, an approximation `y'` in `A` to
`v(Y)` modulo `(d ^ 3, d' ^ 3) A'`, and completed Jacobian minor decompositions for both `d'` and
`d`, the `A`-algebra homomorphism `v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A'` factors through a
standard smooth `A`-algebra `B'`. -/
theorem exists_standardSmooth_factorization_of_completedJacobian {A A' : Type u} [CommRing A]
    [IsLocalRing A] [CommRing A'] [HenselianLocalRing A'] [Algebra A A'] [Module.Flat A A']
    [IsLocalHom (algebraMap A A')] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (d d' : A)
    (hd_mem : d ∈ IsLocalRing.maximalIdeal A) (hd'_mem : d' ∈ IsLocalRing.maximalIdeal A)
    (hd_reg : IsSMulRegular A d)
    (hd'_reg : ∀ x : A, d' * x ∈ Ideal.span {d ^ 3} → x ∈ Ideal.span {d ^ 3}) (y' : Fin n → A)
    (hy' : ∀ j : Fin n, v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
      (Ideal.span {d ^ 3, d' ^ 3} : Ideal A).map (algebraMap A A'))
    {r' q' : ℕ} (hr' : r' ≤ n) (f' : Fin r' → MvPolynomial (Fin n) A)
    (hf' : ∀ a : Fin r', f' a ∈ I) (L' : Fin q' → MvPolynomial (Fin n) A)
    (hL' : ∀ i : Fin q',
      L' i ∈ (Ideal.span (Set.range f')).colon (I : Set (MvPolynomial (Fin n) A)))
    (H' : Fin q' → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A))
    (hH' : ∀ (i : Fin q') (a : Fin r') (j : Fin n),
      H' i (Fin.castLE hr' a) j = MvPolynomial.pderiv j (f' a))
    (hP' : (∑ i : Fin q', (H' i).det * L' i) - MvPolynomial.C d' ∈ I)
    {r q : ℕ} (hr : r ≤ n) (f : Fin r → MvPolynomial (Fin n) A)
    (hf : ∀ a : Fin r, f a ∈ I) (L : Fin q → MvPolynomial (Fin n) A)
    (hL : ∀ i : Fin q,
      L i ∈ (Ideal.span (Set.range f)).colon (I : Set (MvPolynomial (Fin n) A)))
    (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A))
    (hH : ∀ (i : Fin q) (a : Fin r) (j : Fin n),
      H i (Fin.castLE hr a) j = MvPolynomial.pderiv j (f a))
    (hP : (∑ i : Fin q, (H i).det * L i) - MvPolynomial.C d ∈ I) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B')
      (α : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B') (β : B' →ₐ[A] A'),
      Algebra.IsStandardSmooth A B' ∧ β.comp α = v := by
  obtain ⟨D, instRingD, instAlgAD, ω, Y', hSmoothD, hY'_I, hω_Y'⟩ :=
    exists_standardSmooth_henselian_lift_mod_dCube I v d d' hd_mem hd'_mem hd'_reg y' hy'
      hr' f' hf' L' hL' H' hH' hP'
  have : Algebra.Smooth A D := inferInstance
  have : Module.Flat A D := inferInstance
  let δ_D : D := algebraMap A D d
  have hδ_reg_D : IsSMulRegular D δ_D := IsSMulRegular.of_flat hd_reg
  have hδ_reg_A' : IsSMulRegular A' (algebraMap A A' d) := IsSMulRegular.of_flat hd_reg
  let algDA' : Algebra D A' := ω.toRingHom.toAlgebra
  have : IsScalarTower A D A' := IsScalarTower.of_algebraMap_eq' ω.comp_algebraMap.symm
  let φ_AD : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) D :=
    MvPolynomial.map (algebraMap A D)
  let I_D : Ideal (MvPolynomial (Fin n) D) := I.map φ_AD
  let f_D : Fin r → MvPolynomial (Fin n) D := fun a ↦ φ_AD (f a)
  have hf_D : ∀ a : Fin r, f_D a ∈ I_D := fun a ↦ Ideal.mem_map_of_mem φ_AD (hf a)
  let L_D : Fin q → MvPolynomial (Fin n) D := fun i ↦ φ_AD (L i)
  have hL_D : ∀ i : Fin q,
      L_D i ∈ (Ideal.span (Set.range f_D)).colon (I_D : Set (MvPolynomial (Fin n) D)) := by
    intro i; rw [Submodule.mem_colon]
    have hle : I_D ≤ (Ideal.span (Set.range f_D)).colon {L_D i} := by
      rw [Ideal.map_le_iff_le_comap]; intro p_I hp_I
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      have hmul_A : L i * p_I ∈ Ideal.span (Set.range f) := by
        simpa using Submodule.mem_colon.mp (hL i) p_I hp_I
      rw [← show (Ideal.span (Set.range f)).map φ_AD = Ideal.span (Set.range f_D) by
        rw [Ideal.map_span, ← Set.range_comp]; rfl]
      simpa [L_D, map_mul] using Ideal.mem_map_of_mem φ_AD hmul_A
    intro q_D hq_D; have hmem := hle hq_D
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hmem
    simpa [smul_eq_mul, mul_comm] using hmem
  let H_D : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) D) :=
    fun i ↦ φ_AD.mapMatrix (H i)
  have hH_D : ∀ (i : Fin q) (a : Fin r) (j : Fin n),
      H_D i (Fin.castLE hr a) j = MvPolynomial.pderiv j (f_D a) := fun i a j ↦ by
    simp only [H_D, RingHom.mapMatrix_apply, Matrix.map_apply, f_D, hH i a j]
    exact (MvPolynomial.pderiv_map (i := j)).symm
  let P_D : MvPolynomial (Fin n) D := ∑ i : Fin q, (H_D i).det * L_D i
  have hP_D_eq : P_D = φ_AD (∑ i : Fin q, (H i).det * L i) := by
    dsimp [P_D, H_D, L_D]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, RingHom.map_det]
  have hY'_eval_I : ∀ p_I ∈ I, MvPolynomial.eval Y' (φ_AD p_I) ∈ Ideal.span {δ_D ^ 3} := by
    intro p_I hp_I; have hmem := hY'_I p_I hp_I
    rw [show (Ideal.span {d ^ 3} : Ideal A).map (algebraMap A D) = Ideal.span {δ_D ^ 3} by
      simp [Ideal.map_span, δ_D, map_pow]] at hmem
    simpa [φ_AD, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using hmem
  have hPD_sub : MvPolynomial.eval Y' P_D - δ_D ∈ Ideal.span {δ_D ^ 3} := by
    have hmem := hY'_eval_I _ hP
    rw [map_sub, ← hP_D_eq, map_sub,
      show MvPolynomial.eval Y' (φ_AD (MvPolynomial.C d)) = δ_D by simp [φ_AD, δ_D]] at hmem
    exact hmem
  obtain ⟨w₀, hw₀⟩ := Ideal.mem_span_singleton.mp hPD_sub
  let s_tilde : D := 1 + δ_D ^ 2 * w₀
  have hs_tilde_sub : s_tilde - 1 ∈ Ideal.span {δ_D} :=
    Ideal.mem_span_singleton.mpr ⟨δ_D * w₀, by ring⟩
  have hPD_eval : MvPolynomial.eval Y' P_D - δ_D * s_tilde ∈ (⊥ : Ideal D) := by
    rw [Ideal.mem_bot]; dsimp [s_tilde]; linear_combination hw₀
  have hfD_pair : ∀ a : Fin r,
      ∃ b_a : D, MvPolynomial.eval Y' (f_D a) - δ_D ^ 2 * b_a ∈ (⊥ : Ideal D) := fun a ↦ by
    obtain ⟨w_a, hwa⟩ := Ideal.mem_span_singleton.mp (hY'_eval_I (f a) (hf a))
    exact ⟨δ_D * w_a, Ideal.mem_bot.mpr (by dsimp [f_D]; linear_combination hwa)⟩
  choose b_tilde hb_tilde using hfD_pair
  let y : Fin n → A' := fun j ↦ v (Ideal.Quotient.mk I (MvPolynomial.X j))
  have hy_ID : ∀ q_D ∈ I_D, (MvPolynomial.aeval (R := D) (S₁ := A') y) q_D = 0 := by
    have hker : I_D ≤ RingHom.ker (MvPolynomial.aeval (R := D) (S₁ := A') y).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]; intro p_I hp_I; rw [Ideal.mem_comap, RingHom.mem_ker]
      have hcomp_eq : (MvPolynomial.aeval (R := D) (S₁ := A') y).toRingHom.comp φ_AD =
          (v.comp (Ideal.Quotient.mkₐ A I)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a_r
          simp only [RingHom.comp_apply, φ_AD, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, MvPolynomial.aeval_C, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
          exact (ω.commutes a_r).trans (v.commutes a_r).symm
        · intro j; simp [φ_AD, y]
      simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hp_I] using RingHom.congr_fun hcomp_eq p_I
    exact fun q_D hq_D ↦ hker hq_D
  have hy_nu : ∀ j : Fin n,
      ∃ ν_j : A', ν_j ∈ Ideal.span {algebraMap D A' δ_D} ∧
        y j - algebraMap D A' (Y' j) - (algebraMap D A' δ_D) ^ 2 * ν_j ∈
          (⊥ : Ideal D).map (algebraMap D A') := fun j ↦ by
    have halg_d : algebraMap D A' δ_D = algebraMap A A' d := ω.commutes d
    have hj_mem : y j - ω (Y' j) ∈ Ideal.span {(algebraMap A A' d) ^ 3} := by
      have := hω_Y' j; rwa [Ideal.map_span, Set.image_singleton, map_pow] at this
    obtain ⟨c_j, hcj⟩ := Ideal.mem_span_singleton.mp hj_mem
    refine ⟨algebraMap D A' δ_D * c_j, Ideal.mem_span_singleton.mpr ⟨c_j, rfl⟩, ?_⟩
    rw [Ideal.map_bot, Ideal.mem_bot]
    change y j - ω (Y' j) - (algebraMap D A' δ_D) ^ 2 * (algebraMap D A' δ_D * c_j) = 0
    rw [halg_d]; linear_combination hcj
  choose ν hν_mem hy_nu_approx using hy_nu
  have hδ_max_A' : algebraMap D A' δ_D ∈ IsLocalRing.maximalIdeal A' := by
    rw [show algebraMap D A' δ_D = algebraMap A A' d from ω.commutes d]
    exact map_mem_maximalIdeal_of_isLocalHom (algebraMap A A') hd_mem
  have hδ_bot_D : ∀ x : D, δ_D * x ∈ (⊥ : Ideal D) → x ∈ (⊥ : Ideal D) := fun x hx ↦ by
    rw [Ideal.mem_bot] at hx ⊢; exact hδ_reg_D (hx.trans (smul_zero _).symm)
  have hδ_bot_A' : ∀ z : A',
      algebraMap D A' δ_D * z ∈ (⊥ : Ideal D).map (algebraMap D A') →
        z ∈ (⊥ : Ideal D).map (algebraMap D A') := fun z hz ↦ by
    rw [Ideal.map_bot, Ideal.mem_bot] at hz ⊢
    rw [show algebraMap D A' δ_D = algebraMap A A' d from ω.commutes d] at hz
    exact hδ_reg_A' (hz.trans (smul_zero _).symm)
  obtain ⟨B', instRingB', instAlgDB', Y'', ψ_B', hSmoothDB', hY''_ID, hψ_Y''⟩ :=
    exists_standardSmooth_step_over_ring hr I_D f_D hf_D L_D hL_D H_D hH_D δ_D hδ_max_A'
      (⊥ : Ideal D) hδ_bot_D hδ_bot_A' Y' s_tilde hs_tilde_sub b_tilde hPD_eval hb_tilde y
      hy_ID ν hν_mem hy_nu_approx
  let instAlgAB' : Algebra A B' := ((algebraMap D B').comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D B' := IsScalarTower.of_algebraMap_eq' rfl
  have hSmoothAB' : Algebra.IsStandardSmooth A B' := Algebra.IsStandardSmooth.trans A D B'
  have hker_I_B' : I ≤ RingHom.ker (MvPolynomial.aeval (R := A) (S₁ := B') Y'') := by
    intro p_I hp_I; rw [RingHom.mem_ker]
    have hmem_bot := hY''_ID (φ_AD p_I) (Ideal.mem_map_of_mem φ_AD hp_I)
    rw [Ideal.map_bot, Ideal.mem_bot] at hmem_bot
    have hcomp_eq : (MvPolynomial.aeval (R := D) (S₁ := B') Y'').toRingHom.comp φ_AD =
        (MvPolynomial.aeval (R := A) (S₁ := B') Y'').toRingHom :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [φ_AD]; rfl) (fun _ ↦ by simp [φ_AD])
    exact (RingHom.congr_fun hcomp_eq p_I).symm.trans hmem_bot
  let α : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B' :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval (R := A) (S₁ := B') Y'') hker_I_B'
  let bot_A' : Ideal A' := (⊥ : Ideal D).map (algebraMap D A')
  let unquot : A' ⧸ bot_A' →ₐ[A] A' :=
    Ideal.Quotient.liftₐ bot_A' (AlgHom.id A A') (by simp [bot_A', Ideal.map_bot])
  let β : B' →ₐ[A] A' := unquot.comp (ψ_B'.restrictScalars A)
  refine ⟨B', instRingB', instAlgAB', α, β, hSmoothAB', ?_⟩
  apply Ideal.Quotient.algHom_ext; ext j
  have hα_j : α (Ideal.Quotient.mk I (MvPolynomial.X j)) = Y'' j := by
    change (MvPolynomial.aeval (R := A) (S₁ := B') Y'') (MvPolynomial.X j) = Y'' j; simp
  have hunquot_j : unquot (Ideal.Quotient.mk bot_A' (y j)) = y j := rfl
  change unquot (ψ_B' (α (Ideal.Quotient.mk I (MvPolynomial.X j)))) = y j
  rw [hα_j, hψ_Y'' j, hunquot_j]

end Papers.arxiv_1612_01827
