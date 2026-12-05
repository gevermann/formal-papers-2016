module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1604_01936.Defs

import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Normal-Form Decomposition and Unique Singular Point (`arXiv:1604.01936`)

This module formalizes the decomposition `f_{W_s} = F_q x_n + F_{q+1}` and the unique singular
point `P_0 = [0 : … : 0 : 1]` of the normal-form hypersurfaces `X_s` from §2
(`Thesis.tex:580-585`) of Thanh Hoai Hoang, *"Degeneration of Fermat hypersurfaces in positive
characteristic"* (`arXiv:1604.01936`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.normalFormTailRestricted`,
  `Papers.arxiv_1604_01936.normalFormBaseRestricted`,
  `Papers.arxiv_1604_01936.normalFormTailPoly`,
  `Papers.arxiv_1604_01936.normalFormBasePoly`,
  `Papers.arxiv_1604_01936.hermitianPoly_normalFormMatrix_eq`:
  decomposition `f_{W_s} = F_q x_n + F_{q+1}`.
- `Papers.arxiv_1604_01936.basePoint`,
  `Papers.arxiv_1604_01936.basePoint_mem_hermitianLocus`,
  `Papers.arxiv_1604_01936.pderiv_hermitianPoly_normalFormMatrix_eq_zero_iff`:
  characterization of `P_0 = [0 : … : 0 : 1]` as the unique singular point of `X_s`.
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

section Decomposition

/-- Restricted tail polynomial `F_q` in `Fin n` variables: `0` if `s = n`, `(X ⟨n - 1, _⟩) ^ q`
if `s < n`. -/
noncomputable def normalFormTailRestricted (R : Type*) [CommSemiring R] (q n s : ℕ) :
    MvPolynomial (Fin n) R :=
  if h : s < n then (X ⟨n - 1, by omega⟩ : MvPolynomial (Fin n) R) ^ q else 0

/-- Definitional unfolding of `normalFormTailRestricted`. -/
theorem normalFormTailRestricted_def (R : Type*) [CommSemiring R] (q n s : ℕ) :
    normalFormTailRestricted R q n s =
      if h : s < n then (X ⟨n - 1, by omega⟩ : MvPolynomial (Fin n) R) ^ q else 0 := by
  rfl

/-- `normalFormTailRestricted` vanishes when `s = n`. -/
@[simp]
theorem normalFormTailRestricted_self (R : Type*) [CommSemiring R] (q n : ℕ) :
    normalFormTailRestricted R q n n = 0 := by
  simp [normalFormTailRestricted_def]

/-- `normalFormTailRestricted` for `s < n`. -/
@[simp]
theorem normalFormTailRestricted_of_lt (R : Type*) [CommSemiring R] (q : ℕ) {n s : ℕ}
    (hs : s < n) :
    normalFormTailRestricted R q n s =
      (X ⟨n - 1, by omega⟩ : MvPolynomial (Fin n) R) ^ q := by
  simp [normalFormTailRestricted_def, hs]

/-- Evaluation of `normalFormTailRestricted`. -/
@[simp, grind =]
theorem eval_normalFormTailRestricted (R : Type*) [CommSemiring R] (q n s : ℕ) (v : Fin n → R) :
    eval v (normalFormTailRestricted R q n s) =
      if h : s < n then v ⟨n - 1, by omega⟩ ^ q else 0 := by
  by_cases hs : s < n
  · simp [hs]
  · simp [normalFormTailRestricted_def, hs]

/-- Homogeneity of `normalFormTailRestricted`. -/
theorem isHomogeneous_normalFormTailRestricted (R : Type*) [CommSemiring R] (q n s : ℕ) :
    (normalFormTailRestricted R q n s).IsHomogeneous q := by
  by_cases hs : s < n
  · simp [hs, isHomogeneous_X_pow]
  · simp [normalFormTailRestricted_def, hs, isHomogeneous_zero]

/-- Restricted base polynomial `F_{q+1}` in `Fin n` variables (`Thesis.tex:584`). -/
noncomputable def normalFormBaseRestricted (R : Type*) [CommSemiring R] (q n s : ℕ) :
    MvPolynomial (Fin n) R :=
  if s = n then ∑ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (q + 1)
  else
    ∑ i : Fin n,
      if (i : ℕ) < s then (X i : MvPolynomial (Fin n) R) ^ (q + 1)
      else if h : (i : ℕ) + 1 < n then
        (X ⟨(i : ℕ) + 1, h⟩ : MvPolynomial (Fin n) R) * (X i : MvPolynomial (Fin n) R) ^ q
      else 0

/-- Definitional unfolding of `normalFormBaseRestricted`. -/
theorem normalFormBaseRestricted_def (R : Type*) [CommSemiring R] (q n s : ℕ) :
    normalFormBaseRestricted R q n s =
      if s = n then ∑ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (q + 1)
      else
        ∑ i : Fin n,
          if (i : ℕ) < s then (X i : MvPolynomial (Fin n) R) ^ (q + 1)
          else if h : (i : ℕ) + 1 < n then
            (X ⟨(i : ℕ) + 1, h⟩ : MvPolynomial (Fin n) R) * (X i : MvPolynomial (Fin n) R) ^ q
          else 0 := by
  rfl

/-- `normalFormBaseRestricted` for `s = n` equals `fermatPoly (q + 1) n`. -/
@[simp]
theorem normalFormBaseRestricted_self (R : Type*) [CommSemiring R] (q n : ℕ) :
    normalFormBaseRestricted R q n n = fermatPoly (q + 1) n := by
  simp [normalFormBaseRestricted_def, fermatPoly_def]

/-- `normalFormBaseRestricted` for `s ≠ n`. -/
theorem normalFormBaseRestricted_of_ne (R : Type*) [CommSemiring R] (q : ℕ) {n s : ℕ}
    (hs : s ≠ n) :
    normalFormBaseRestricted R q n s =
      ∑ i : Fin n,
        if (i : ℕ) < s then (X i : MvPolynomial (Fin n) R) ^ (q + 1)
        else if h : (i : ℕ) + 1 < n then
          (X ⟨(i : ℕ) + 1, h⟩ : MvPolynomial (Fin n) R) * (X i : MvPolynomial (Fin n) R) ^ q
        else 0 := by
  simp [normalFormBaseRestricted_def, hs]

/-- Evaluation of `normalFormBaseRestricted`. -/
@[simp, grind =]
theorem eval_normalFormBaseRestricted (R : Type*) [CommSemiring R] (q n s : ℕ) (v : Fin n → R) :
    eval v (normalFormBaseRestricted R q n s) =
      if s = n then ∑ i : Fin n, v i ^ (q + 1)
      else
        ∑ i : Fin n,
          if (i : ℕ) < s then v i ^ (q + 1)
          else if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ * v i ^ q
          else 0 := by
  by_cases hsn : s = n
  · subst hsn; simp
  · rw [normalFormBaseRestricted_of_ne R q hsn, ite_eq_right_iff.mpr (fun h ↦ (hsn h).elim),
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Homogeneity of `normalFormBaseRestricted`. -/
theorem isHomogeneous_normalFormBaseRestricted (R : Type*) [CommSemiring R] (q n s : ℕ) :
    (normalFormBaseRestricted R q n s).IsHomogeneous (q + 1) := by
  by_cases hsn : s = n
  · rw [hsn]; simpa using isHomogeneous_fermatPoly (q + 1) n
  · rw [normalFormBaseRestricted_of_ne R q hsn]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact isHomogeneous_X_pow i (q + 1)
    · have hX : (X ⟨(i : ℕ) + 1, h2⟩ : MvPolynomial (Fin n) R).IsHomogeneous 1 :=
        isHomogeneous_X R _
      simpa [add_comm 1 q] using hX.mul (isHomogeneous_X_pow i q)
    · exact isHomogeneous_zero (Fin n) R (q + 1)

/-- Tail polynomial `F_q` in `Fin (n + 1)` variables (`rename Fin.castSucc` of
`normalFormTailRestricted`). -/
noncomputable def normalFormTailPoly (R : Type*) [CommSemiring R] (q n s : ℕ) :
    MvPolynomial (Fin (n + 1)) R :=
  rename Fin.castSucc (normalFormTailRestricted R q n s)

/-- Definitional unfolding of `normalFormTailPoly`. -/
theorem normalFormTailPoly_def (R : Type*) [CommSemiring R] (q n s : ℕ) :
    normalFormTailPoly R q n s = rename Fin.castSucc (normalFormTailRestricted R q n s) := by
  rfl

/-- `normalFormTailPoly` vanishes when `s = n`. -/
@[simp]
theorem normalFormTailPoly_self (R : Type*) [CommSemiring R] (q n : ℕ) :
    normalFormTailPoly R q n n = 0 := by
  simp [normalFormTailPoly_def]

/-- `normalFormTailPoly` for `s < n`. -/
@[simp]
theorem normalFormTailPoly_of_lt (R : Type*) [CommSemiring R] (q : ℕ) {n s : ℕ} (hs : s < n) :
    normalFormTailPoly R q n s =
      (X ⟨n - 1, by omega⟩ : MvPolynomial (Fin (n + 1)) R) ^ q := by
  simp [normalFormTailPoly_def, hs]

/-- Evaluation of `normalFormTailPoly`. -/
@[simp, grind =]
theorem eval_normalFormTailPoly (R : Type*) [CommSemiring R] (q n s : ℕ)
    (v : Fin (n + 1) → R) :
    eval v (normalFormTailPoly R q n s) =
      if h : s < n then v ⟨n - 1, by omega⟩ ^ q else 0 := by
  rw [normalFormTailPoly_def, eval_rename, eval_normalFormTailRestricted]
  rfl

/-- Homogeneity of `normalFormTailPoly`. -/
theorem isHomogeneous_normalFormTailPoly (R : Type*) [CommSemiring R] (q n s : ℕ) :
    (normalFormTailPoly R q n s).IsHomogeneous q :=
  (isHomogeneous_normalFormTailRestricted R q n s).rename_isHomogeneous

/-- `X (Fin.last n)` does not occur in `normalFormTailPoly`. -/
theorem notMem_vars_normalFormTailPoly_last (R : Type*) [CommSemiring R] (q n s : ℕ) :
    Fin.last n ∉ (normalFormTailPoly R q n s).vars := by
  classical
  intro hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc _ hmem)
  exact Fin.castSucc_ne_last i hi

/-- Base polynomial `F_{q+1}` in `Fin (n + 1)` variables (`rename Fin.castSucc` of
`normalFormBaseRestricted`). -/
noncomputable def normalFormBasePoly (R : Type*) [CommSemiring R] (q n s : ℕ) :
    MvPolynomial (Fin (n + 1)) R :=
  rename Fin.castSucc (normalFormBaseRestricted R q n s)

/-- Definitional unfolding of `normalFormBasePoly`. -/
theorem normalFormBasePoly_def (R : Type*) [CommSemiring R] (q n s : ℕ) :
    normalFormBasePoly R q n s = rename Fin.castSucc (normalFormBaseRestricted R q n s) := by
  rfl

/-- `normalFormBasePoly` for `s = n`. -/
@[simp]
theorem normalFormBasePoly_self (R : Type*) [CommSemiring R] (q n : ℕ) :
    normalFormBasePoly R q n n = ∑ i : Fin n, (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^
      (q + 1) := by
  simp [normalFormBasePoly_def, fermatPoly_def]

/-- Evaluation of `normalFormBasePoly`. -/
@[simp, grind =]
theorem eval_normalFormBasePoly (R : Type*) [CommSemiring R] (q n s : ℕ)
    (v : Fin (n + 1) → R) :
    eval v (normalFormBasePoly R q n s) =
      eval (v ∘ Fin.castSucc) (normalFormBaseRestricted R q n s) := by
  rw [normalFormBasePoly_def, eval_rename]

/-- Homogeneity of `normalFormBasePoly`. -/
theorem isHomogeneous_normalFormBasePoly (R : Type*) [CommSemiring R] (q n s : ℕ) :
    (normalFormBasePoly R q n s).IsHomogeneous (q + 1) :=
  (isHomogeneous_normalFormBaseRestricted R q n s).rename_isHomogeneous

/-- `X (Fin.last n)` does not occur in `normalFormBasePoly`. -/
theorem notMem_vars_normalFormBasePoly_last (R : Type*) [CommSemiring R] (q n s : ℕ) :
    Fin.last n ∉ (normalFormBasePoly R q n s).vars := by
  classical
  intro hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc _ hmem)
  exact Fin.castSucc_ne_last i hi

/-- Decomposition `f_{W_s} = F_q x_n + F_{q+1}` (`Thesis.tex:581-584`). -/
theorem hermitianPoly_normalFormMatrix_eq (R : Type*) [CommSemiring R] (q : ℕ) {n s : ℕ}
    (hs : s ≤ n) :
    hermitianPoly q (normalFormMatrix R n s) =
      normalFormTailPoly R q n s * X (Fin.last n) + normalFormBasePoly R q n s := by
  classical
  rw [hermitianPoly_def, Fin.sum_univ_castSucc]
  have hlast :
      (∑ j : Fin (n + 1), C (normalFormMatrix R n s (Fin.last n) j) * X (Fin.last n) * X j ^ q) =
        normalFormTailPoly R q n s * X (Fin.last n) := by
    by_cases hsn : s = n
    · subst hsn
      rw [normalFormTailPoly_self, zero_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 := normalFormMatrix_row_s R (le_refl s) j
      change normalFormMatrix R s s (Fin.last s) j = 0 at h0
      rw [h0, map_zero, zero_mul, zero_mul]
    · have hlt : s < n := lt_of_le_of_ne hs hsn
      let j₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hw : normalFormMatrix R n s (Fin.last n) j₀ = 1 := by
          rw [normalFormMatrix_apply, ite_eq_right (by simp; omega),
            ite_eq_left ⟨by simp [j₀]; omega, by simp [j₀]; omega⟩]
        rw [hw, map_one, one_mul, mul_comm, normalFormTailPoly_of_lt R q hlt]
      · intro j _ hjj₀
        have hw : normalFormMatrix R n s (Fin.last n) j = 0 := by
          rw [normalFormMatrix_apply, ite_eq_right (by simp; omega), ite_eq_right]
          rintro ⟨_, hj⟩
          apply hjj₀
          ext; simp only [Fin.val_last] at hj; simp only [j₀]; omega
        rw [hw, map_zero, zero_mul, zero_mul]
      · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
  have hbody :
      (∑ i : Fin n, ∑ j : Fin (n + 1),
          C (normalFormMatrix R n s i.castSucc j) * X i.castSucc * X j ^ q) =
        normalFormBasePoly R q n s := by
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin (n + 1), C (normalFormMatrix R n s i.castSucc j) * X i.castSucc * X j ^ q) =
          if (i : ℕ) < s then (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
          else if h : s < (i : ℕ) then
            X i.castSucc * (X (⟨(i : ℕ) - 1, by omega⟩ : Fin n).castSucc) ^ q
          else 0 := by
      intro i
      rw [Fin.sum_univ_castSucc, normalFormMatrix_last_col R hs, map_zero, zero_mul, zero_mul,
        add_zero]
      split_ifs with his hsi
      · rw [Finset.sum_eq_single i]
        · have hw : normalFormMatrix R n s i.castSucc i.castSucc = 1 := by
            rw [normalFormMatrix_apply, ite_eq_left (by simpa using his), ite_eq_left rfl]
          rw [hw, map_one, one_mul, ← pow_succ']
        · intro j _ hji
          have hw : normalFormMatrix R n s i.castSucc j.castSucc = 0 := by
            rw [normalFormMatrix_apply, ite_eq_left (by simpa using his),
              ite_eq_right (fun h ↦ hji (Fin.castSucc_injective n h.symm))]
          rw [hw, map_zero, zero_mul, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · let j₀ : Fin n := ⟨(i : ℕ) - 1, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · have hw : normalFormMatrix R n s i.castSucc j₀.castSucc = 1 := by
            rw [normalFormMatrix_apply, ite_eq_right (by simpa using his),
              ite_eq_left ⟨by simp [j₀]; omega, by simp [j₀]; omega⟩]
          rw [hw, map_one, one_mul]
        · intro j _ hjj₀
          have hw : normalFormMatrix R n s i.castSucc j.castSucc = 0 := by
            rw [normalFormMatrix_apply, ite_eq_right (by simpa using his), ite_eq_right]
            rintro ⟨_, hj⟩
            apply hjj₀
            ext; simp only [Fin.val_castSucc] at hj; simp only [j₀]; omega
          rw [hw, map_zero, zero_mul, zero_mul]
        · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hw : normalFormMatrix R n s i.castSucc j.castSucc = 0 := by
          rw [normalFormMatrix_apply, ite_eq_right (by simpa using his), ite_eq_right]
          rintro ⟨h1, h2⟩
          simp only [Fin.val_castSucc] at h1 h2
          omega
        rw [hw, map_zero, zero_mul, zero_mul]
    simp_rw [hsplit]
    by_cases hsn : s = n
    · rw [hsn, normalFormBasePoly_self]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < n := i.isLt
      simp [hi]
    · rw [normalFormBasePoly_def, normalFormBaseRestricted_of_ne R q hsn, map_sum]
      have hterm : ∀ j : Fin n,
          rename Fin.castSucc (if (j : ℕ) < s then (X j : MvPolynomial (Fin n) R) ^ (q + 1)
            else if h : (j : ℕ) + 1 < n then
              (X ⟨(j : ℕ) + 1, h⟩ : MvPolynomial (Fin n) R) * (X j : MvPolynomial (Fin n) R) ^ q
            else 0) =
            if (j : ℕ) < s then (X j.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
            else if h : (j : ℕ) + 1 < n then
              X (⟨(j : ℕ) + 1, h⟩ : Fin n).castSucc * X j.castSucc ^ q
            else 0 := by
        intro j
        split_ifs <;> simp
      simp_rw [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < s)
        (fun i : Fin n ↦
          if (i : ℕ) < s then (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
          else if h : s < (i : ℕ) then
            X i.castSucc * (X (⟨(i : ℕ) - 1, by omega⟩ : Fin n).castSucc) ^ q
          else 0)]
      conv_rhs =>
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < s)
          (fun j : Fin n ↦
            if (j : ℕ) < s then (X j.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
            else if h : (j : ℕ) + 1 < n then
              X (⟨(j : ℕ) + 1, h⟩ : Fin n).castSucc * X j.castSucc ^ q
            else 0)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have his : (i : ℕ) < s := (Finset.mem_filter.mp hi).2
        simp [his]
      · have hlhs :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < s),
              if (i : ℕ) < s then (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
              else if h : s < (i : ℕ) then
                X i.castSucc * (X (⟨(i : ℕ) - 1, by omega⟩ : Fin n).castSucc) ^ q
              else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < (i : ℕ)),
                X i.castSucc * (X (⟨(i : ℕ) - 1, by omega⟩ : Fin n).castSucc) ^ q := by
          have hsub : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < s)).filter
              (fun i : Fin n ↦ s < (i : ℕ)) = Finset.univ.filter (fun i : Fin n ↦ s < (i : ℕ)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← hsub, ← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < s))
            (fun i : Fin n ↦ s < (i : ℕ))]
          have hz : (∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < s)).filter
              (fun i : Fin n ↦ ¬ s < (i : ℕ)),
              if (i : ℕ) < s then (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
              else if h : s < (i : ℕ) then
                X i.castSucc * (X (⟨(i : ℕ) - 1, by omega⟩ : Fin n).castSucc) ^ q
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [ite_eq_right_iff.mpr (fun h ↦ (hi.1 h).elim),
              dite_eq_right_iff.mpr (fun h ↦ (hi.2 h).elim)]
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [ite_eq_right_iff.mpr (fun h ↦ (hi.1 h).elim), dite_eq_left hi.2]
        have hrhs :
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < s),
              if (j : ℕ) < s then (X j.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
              else if h : (j : ℕ) + 1 < n then
                X (⟨(j : ℕ) + 1, h⟩ : Fin n).castSucc * X j.castSucc ^ q
              else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n),
                if h : (j : ℕ) + 1 < n then
                  X (⟨(j : ℕ) + 1, h⟩ : Fin n).castSucc * X j.castSucc ^ q
                else 0 := by
          have hsub : (Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < s)).filter
              (fun j : Fin n ↦ (j : ℕ) + 1 < n) =
              Finset.univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← hsub, ← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < s))
            (fun j : Fin n ↦ (j : ℕ) + 1 < n)]
          have hz : (∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < s)).filter
              (fun j : Fin n ↦ ¬ (j : ℕ) + 1 < n),
              if (j : ℕ) < s then (X j.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (q + 1)
              else if h : (j : ℕ) + 1 < n then
                X (⟨(j : ℕ) + 1, h⟩ : Fin n).castSucc * X j.castSucc ^ q
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [ite_eq_right_iff.mpr (fun h ↦ (hj.1 h).elim),
              dite_eq_right_iff.mpr (fun h ↦ (hj.2 h).elim)]
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [ite_eq_right_iff.mpr (fun h ↦ (hj.1 h).elim)]
        rw [hlhs, hrhs]
        refine Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ) - 1, by
          have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hsi : s < (i : ℕ) := (Finset.mem_filter.mp hi).2
          have := i.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro a ha b hb hab
          have ha' : s < (a : ℕ) := (Finset.mem_filter.mp ha).2
          have hb' : s < (b : ℕ) := (Finset.mem_filter.mp hb).2
          ext
          have := congrArg Fin.val hab
          simp only at this
          omega
        · intro j hj
          obtain ⟨hsj, hjn⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨⟨(j : ℕ) + 1, hjn⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_⟩
          ext; simp
        · intro i hi
          have hsi : s < (i : ℕ) := (Finset.mem_filter.mp hi).2
          have hlt : ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1 < n := by
            have := i.isLt; simp; omega
          rw [dite_eq_left hlt]
          have hisucc : ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1 = i := by simp; omega
          congr 2
          ext; exact hisucc.symm
  rw [hbody, hlast, add_comm (normalFormBasePoly R q n s)]

end Decomposition

section SingularPoint

private lemma single_last_ne_zero (k : Type*) [Field k] (n : ℕ) :
    (Pi.single (Fin.last n) (1 : k) : Fin (n + 1) → k) ≠ 0 := by
  intro h0
  have h1 : (1 : k) = 0 := by simpa using congrFun h0 (Fin.last n)
  exact one_ne_zero h1

/-- The base point `P_0 = [0 : … : 0 : 1] ∈ ℙ k (Fin (n + 1) → k)` (`Thesis.tex:585`). -/
noncomputable def basePoint (k : Type*) [Field k] (n : ℕ) : ℙ k (Fin (n + 1) → k) :=
  Projectivization.mk k (Pi.single (Fin.last n) (1 : k)) (single_last_ne_zero k n)

/-- Definitional unfolding of `basePoint`. -/
theorem basePoint_def (k : Type*) [Field k] (n : ℕ) :
    basePoint k n =
      Projectivization.mk k (Pi.single (Fin.last n) (1 : k)) (fun h0 ↦
        one_ne_zero (α := k) (by simpa using congrFun h0 (Fin.last n))) := by
  rfl

/-- `[v] = P_0` iff all coordinates except the last vanish. -/
theorem mk_eq_basePoint_iff {k : Type*} [Field k] {n : ℕ} {v : Fin (n + 1) → k} (hv : v ≠ 0) :
    Projectivization.mk k v hv = basePoint k n ↔ ∀ j : Fin (n + 1), (j : ℕ) < n → v j = 0 := by
  rw [basePoint_def, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩ j hj
    have hne : j ≠ Fin.last n := fun h ↦ by simp [h] at hj
    have hcj := congrFun hc j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero] at hcj
    exact hcj.symm
  · intro hv0
    have hlast : v (Fin.last n) ≠ 0 := by
      intro h0
      apply hv
      ext j
      by_cases hj : (j : ℕ) < n
      · exact hv0 j hj
      · have := j.isLt
        have hj' : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hj'; exact h0
    refine ⟨v (Fin.last n), funext fun j ↦ ?_⟩
    by_cases hj : (j : ℕ) < n
    · have hne : j ≠ Fin.last n := fun h ↦ by simp [h] at hj
      simp [Pi.single_eq_of_ne hne, hv0 j hj]
    · have := j.isLt
      have hj' : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj'; simp

/-- `P_0 = [0 : … : 0 : 1]` lies on `X_s` for all `0 < q` and `s ≤ n`. -/
@[simp]
theorem basePoint_mem_hermitianLocus {k : Type*} [Field k] {q : ℕ} (hq : 0 < q) {n s : ℕ}
    (hs : s ≤ n) :
    basePoint k n ∈ hermitianLocus q (normalFormMatrix k n s) := by
  rw [basePoint_def, mk_mem_hermitianLocus_iff]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = Fin.last n
  · subst hj; rw [normalFormMatrix_last_col k hs, zero_mul, zero_mul]
  · simp [Pi.single_eq_of_ne hj, zero_pow hq.ne']

/-- The partial derivatives of `f_{W_s}` vanish at `[v]` iff `[v] = P_0` (`Thesis.tex:585`). -/
theorem pderiv_hermitianPoly_normalFormMatrix_eq_zero_iff {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n s : ℕ} (hs : s ≤ n)
    {v : Fin (n + 1) → k} (hv : v ≠ 0) :
    (∀ i : Fin (n + 1),
      eval v (pderiv i (hermitianPoly (p ^ e) (normalFormMatrix k n s))) = 0) ↔
      Projectivization.mk k v hv = basePoint k n := by
  have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
  have hq0 : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  simp_rw [eval_pderiv_hermitianPoly hpq]
  have hvec : (∀ i, (normalFormMatrix k n s *ᵥ (fun j ↦ v j ^ (p ^ e))) i = 0) ↔
      normalFormMatrix k n s *ᵥ (fun j ↦ v j ^ (p ^ e)) = 0 :=
    ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  rw [hvec, normalFormMatrix_mulVec_eq_zero_iff hs, mk_eq_basePoint_iff hv]
  refine forall₂_congr fun j _ ↦ ?_
  exact pow_eq_zero_iff hq0

/-- `P_0` is the unique singular point of `X_s`. -/
theorem exists_pderiv_hermitianPoly_normalFormMatrix_ne_zero_iff {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n s : ℕ} (hs : s ≤ n)
    {v : Fin (n + 1) → k} (hv : v ≠ 0) :
    (∃ i : Fin (n + 1),
      eval v (pderiv i (hermitianPoly (p ^ e) (normalFormMatrix k n s))) ≠ 0) ↔
      Projectivization.mk k v hv ≠ basePoint k n := by
  simpa only [not_forall] using
    not_congr (pderiv_hermitianPoly_normalFormMatrix_eq_zero_iff p he hs hv)

end SingularPoint

end Papers.arxiv_1604_01936
