module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Induction and Analogy in a
   Problem of Finite Sums", arXiv:1608.04006 (v2), https://arxiv.org/abs/1608.04006. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_04006.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Faulhaber Polynomials and Proofs of the Paper's General Patterns

Unconditional proofs under standard Lean axioms of the general Faulhaber factorizations,
Pascal-triangle recurrences, and basis expansions from *Induction and Analogy in a Problem of
Finite Sums* (`arXiv:1608.04006v2`).

## Main declarations

- `add_one_pow_sub_sub_one_pow`, `sum_oddCoeff`, `sum_evenCoeff`, `sum_evenCoeff_split`,
  `sum_oddRowCoeff`, `sum_evenRowCoeff`, `sum_choose_even_indices`, `sum_choose_odd_indices`,
  `sum_choose_even_pair_even`, `sum_choose_even_pair_odd`: Pascal-triangle coefficient sum
  identities from Section 18.
- `telescoping_odd_powerSum`, `telescoping_even_powerSum`, `sum_Icc_sq_eq`, `sum_Icc_cube_eq`,
  `sum_Icc_pow_odd`, `sum_Icc_pow_even`, `sum_Icc_pow_odd_div`, `sum_Icc_pow_even_div`,
  `oddFaulhaberPoly_unique`, `evenFaulhaberPoly_unique`: telescoping recurrences and
  unconditional proof of the general Faulhaber factorizations together with polynomial uniqueness.
- `sum_oddRowCoeff_mul_oddFaulhaberPoly`, `sum_evenRowCoeff_mul_evenFaulhaberPoly`,
  `sum_evenRowCoeff_mul_evenFaulhaberPoly_split`: polynomial linear recurrence relations.
- `oddFaulhaberPoly_eval_one`, `evenFaulhaberPoly_eval_one`, `oddFaulhaberPoly_natDegree_le`,
  `evenFaulhaberPoly_natDegree_le`, `oddFaulhaberPoly_coeff_top`,
  `evenFaulhaberPoly_coeff_top`, `oddFaulhaberPoly_coeff_one_eq`,
  `evenFaulhaberPoly_coeff_one_eq`, `oddFinalCoeff`, `evenFinalCoeff`,
  `mul_oddFaulhaberPoly_basis_expansion`, `mul_evenFaulhaberPoly_basis_expansion`,
  `final_remarks_odd_formula`, `final_remarks_even_formula`: degree, leading/low-degree
  coefficient structure, and the Section 23 (Final Remarks) alternating basis expansion.

## Source correspondence

- `main.tex` Sections 8, 12, 17, 23: `sum_Icc_pow_odd`, `sum_Icc_pow_even`,
  `sum_Icc_pow_odd_div`, `sum_Icc_pow_even_div`, `oddFaulhaberPoly_unique`,
  `evenFaulhaberPoly_unique`.
- `main.tex` Sections 14, 18, 22, Eqs. (63)–(66): `sum_oddCoeff`, `sum_evenCoeff`,
  `sum_evenCoeff_split`, `sum_oddRowCoeff`, `sum_evenRowCoeff`, `sum_choose_even_indices`,
  `sum_choose_odd_indices`, `sum_choose_even_pair_even`, `sum_choose_even_pair_odd`,
  `sum_oddRowCoeff_mul_oddFaulhaberPoly`, `sum_evenRowCoeff_mul_evenFaulhaberPoly`,
  `sum_evenRowCoeff_mul_evenFaulhaberPoly_split`.
- `main.tex` Section 23 (Final Remarks): `oddFinalCoeff`, `evenFinalCoeff`,
  `mul_oddFaulhaberPoly_basis_expansion`, `mul_evenFaulhaberPoly_basis_expansion`,
  `final_remarks_odd_formula`, `final_remarks_even_formula`.

## Formalization notes

No statement discrepancies in the results of this module.
-/

public section

namespace Papers.arxiv_1608_04006

open Finset Polynomial

/-! ### Private reindexing and telescoping helpers -/

private theorem sum_range_split_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    ∑ i ∈ range (r + 1), f i = f 0 + ∑ i ∈ Icc 1 r, f i := by
  have hsub : range (r + 1) = insert 0 (Icc 1 r) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hsub, sum_insert (by simp)]

private theorem sum_Icc_eq_sum_range_half {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ → M) (hf : ∀ i, m / 2 < i → f i = 0) :
    ∑ k ∈ Icc 1 m, f (m - k) = ∑ i ∈ range (m / 2 + 1), f i := by
  have hrev : ∑ k ∈ Icc 1 m, f (m - k) = ∑ i ∈ range m, f i :=
    Finset.sum_bij (fun k _ => m - k)
      (fun k hk => mem_range.mpr (by have := mem_Icc.mp hk; omega))
      (fun a ha b hb hab => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
      (fun i hi => ⟨m - i, mem_Icc.mpr (by have := mem_range.mp hi; omega), by
        have := mem_range.mp hi; omega⟩)
      fun _ _ => rfl
  rw [hrev]
  symm
  exact Finset.sum_subset (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
    fun i _ hi => hf i (by rw [mem_range] at hi; omega)

private theorem sum_Icc_telescope {R : Type*} [AddCommGroup R] (F : ℕ → R) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (F k - F (k - 1)) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (fun k => F k - F (k - 1)), ih, Nat.add_sub_cancel]
    abel

/-! ### Odd-index binomial expansion and Pascal-triangle coefficient sums -/

/-- Odd-index binomial expansion: `(x + 1)^(m + 1) - (x - 1)^(m + 1)` equals twice the sum of
odd-indexed binomial terms `((m + 1).choose (2 * i + 1)) * x^(m - 2 * i)`. -/
theorem add_one_pow_sub_sub_one_pow {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    (x + 1) ^ (m + 1) - (x - 1) ^ (m + 1) =
      2 * ∑ i ∈ range (m / 2 + 1), ((m + 1).choose (2 * i + 1) : R) * x ^ (m - 2 * i) := by
  have h1 : (x + 1) ^ (m + 1) =
      ∑ j ∈ range (m + 2), ((m + 1).choose j : R) * x ^ (m + 1 - j) := by
    rw [add_comm x 1, add_pow]
    exact Finset.sum_congr rfl fun j _ => by rw [one_pow, one_mul, mul_comm]
  have h2 : (x - 1) ^ (m + 1) =
      ∑ j ∈ range (m + 2), (-1 : R) ^ j * ((m + 1).choose j : R) * x ^ (m + 1 - j) := by
    rw [show x - 1 = (-1 : R) + x by ring, add_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hsub :
      ∑ j ∈ range (m + 2),
          (((m + 1).choose j : R) * x ^ (m + 1 - j) -
            (-1 : R) ^ j * ((m + 1).choose j : R) * x ^ (m + 1 - j)) =
        ∑ j ∈ (range (m / 2 + 1)).image (fun i => 2 * i + 1),
          (((m + 1).choose j : R) * x ^ (m + 1 - j) -
            (-1 : R) ^ j * ((m + 1).choose j : R) * x ^ (m + 1 - j)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      rcases mem_image.mp hj with ⟨i, hi, rfl⟩
      exact mem_range.mpr (by have := mem_range.mp hi; omega)
    · intro j hj hnot
      have hj' := mem_range.mp hj
      have heven : Even j := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        obtain ⟨k, rfl⟩ := hodd
        exact hnot (mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩)
      rw [heven.neg_one_pow, one_mul, sub_self]
  rw [hsub, Finset.sum_image (fun a _ b _ hab => by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Odd.neg_one_pow ⟨i, rfl⟩, show m + 1 - (2 * i + 1) = m - 2 * i by omega]
  ring

/-- The sum of the odd Faulhaber recurrence coefficients in row `m` equals `2 ^ m`. -/
theorem sum_oddCoeff (m : ℕ) : ∑ i ∈ range (m / 2 + 1), oddCoeff m i = 2 ^ m := by
  have h := add_one_pow_sub_sub_one_pow (R := ℤ) 1 m
  have hpow : ((1 + 1 : ℤ) ^ (m + 1) - (1 - 1 : ℤ) ^ (m + 1)) = 2 * (2 : ℤ) ^ m := by
    rw [show (1 + 1 : ℤ) = 2 by ring, sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero,
      pow_succ']
  rw [hpow] at h
  have hsum :
      ∑ i ∈ range (m / 2 + 1), ((m + 1).choose (2 * i + 1) : ℤ) * (1 : ℤ) ^ (m - 2 * i) =
        (2 : ℤ) ^ m := by
    linarith
  have hnat : ((∑ i ∈ range (m / 2 + 1), oddCoeff m i : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by
    push_cast
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ => by rw [oddCoeff_def, one_pow, mul_one]
  exact_mod_cast hnat

/-- Split form of the even Faulhaber coefficient sum: `∑ evenCoeff m i = 2 ^ (m - 1) + 2 ^ m`. -/
theorem sum_evenCoeff_split {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ range (m / 2 + 1), evenCoeff m i = 2 ^ (m - 1) + 2 ^ m := by
  have hsplit :
      ∑ i ∈ range (m / 2 + 1), evenCoeff m i =
        (∑ i ∈ range (m / 2 + 1), oddCoeff m i) +
          ∑ i ∈ range (m / 2 + 1), oddCoeff (m - 1) i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => evenCoeff_eq_add_oddCoeff hm i
  have hprev :
      ∑ i ∈ range (m / 2 + 1), oddCoeff (m - 1) i =
        ∑ i ∈ range ((m - 1) / 2 + 1), oddCoeff (m - 1) i := by
    symm
    refine Finset.sum_subset (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
      fun i _ hi => ?_
    rw [oddCoeff_def]
    exact Nat.choose_eq_zero_of_lt (by rw [mem_range] at hi; omega)
  rw [hsplit, hprev, sum_oddCoeff m, sum_oddCoeff (m - 1), add_comm]

/-- The sum of the even Faulhaber recurrence coefficients in row `m` equals `3 * 2 ^ (m - 1)`. -/
theorem sum_evenCoeff {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ range (m / 2 + 1), evenCoeff m i = 3 * 2 ^ (m - 1) := by
  rw [sum_evenCoeff_split hm]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ']
  omega

/-- Index-aligned row sum of odd Faulhaber coefficients over `Icc 1 m`. -/
theorem sum_oddRowCoeff {m : ℕ} (hm : 1 ≤ m) : ∑ k ∈ Icc 1 m, oddRowCoeff m k = 2 ^ m := by
  calc
    ∑ k ∈ Icc 1 m, oddRowCoeff m k = ∑ k ∈ Icc 1 m, oddCoeff m (m - k) :=
      Finset.sum_congr rfl fun k hk => oddRowCoeff_of_le (mem_Icc.mp hk).2
    _ = ∑ i ∈ range (m / 2 + 1), oddCoeff m i :=
      sum_Icc_eq_sum_range_half hm (oddCoeff m) fun i hi => by
        rw [oddCoeff_def]; exact Nat.choose_eq_zero_of_lt (by omega)
    _ = 2 ^ m := sum_oddCoeff m

/-- Index-aligned row sum of even Faulhaber coefficients over `Icc 1 m`. -/
theorem sum_evenRowCoeff {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, evenRowCoeff m k = 3 * 2 ^ (m - 1) := by
  calc
    ∑ k ∈ Icc 1 m, evenRowCoeff m k = ∑ k ∈ Icc 1 m, evenCoeff m (m - k) :=
      Finset.sum_congr rfl fun k hk => evenRowCoeff_of_le (mem_Icc.mp hk).2
    _ = ∑ i ∈ range (m / 2 + 1), evenCoeff m i :=
      sum_Icc_eq_sum_range_half hm (evenCoeff m) fun i hi => by
        rw [evenCoeff_def, Nat.choose_eq_zero_of_lt (by omega),
          Nat.choose_eq_zero_of_lt (by omega), add_zero]
    _ = 3 * 2 ^ (m - 1) := sum_evenCoeff hm

/-- Sum of even-indexed binomial coefficients in row `2 * r + 1` of Pascal's triangle. -/
theorem sum_choose_even_indices (r : ℕ) :
    ∑ j ∈ range (r + 1), (2 * r + 1).choose (2 * j) = 2 ^ (2 * r) := by
  have hrev :
      ∑ j ∈ range (r + 1), (2 * r + 1).choose (2 * j) =
        ∑ i ∈ range ((2 * r) / 2 + 1), oddCoeff (2 * r) i := by
    refine Finset.sum_bij (fun j _ => r - j)
      (fun j hj => mem_range.mpr (by have := mem_range.mp hj; omega))
      (fun a ha b hb hab => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
      (fun i hi => ⟨r - i, mem_range.mpr (by have := mem_range.mp hi; omega), by
        have := mem_range.mp hi; omega⟩) fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [oddCoeff_def, ← Nat.choose_symm (show 2 * j ≤ 2 * r + 1 by omega)]
    congr 1
    omega
  rw [hrev, sum_oddCoeff (2 * r)]

/-- Sum of odd-indexed binomial coefficients in row `2 * r + 2` of Pascal's triangle. -/
theorem sum_choose_odd_indices (r : ℕ) :
    ∑ j ∈ range (r + 1), (2 * r + 2).choose (2 * j + 1) = 2 ^ (2 * r + 1) := by
  have h := sum_oddCoeff (2 * r + 1)
  rw [show (2 * r + 1) / 2 + 1 = r + 1 by omega] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => (oddCoeff_def _ _).symm

/-- Paired Pascal-triangle sum for even `m = 2 * r` (`1 ≤ r`). -/
theorem sum_choose_even_pair_even {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r + 1).choose 0) +
        ∑ j ∈ range r, ((2 * r).choose (2 * j + 1) + (2 * r + 1).choose (2 * j + 2)) =
      3 * 2 ^ (2 * r - 1) := by
  rw [Finset.sum_add_distrib]
  have heven :
      (2 * r + 1).choose 0 + ∑ j ∈ range r, (2 * r + 1).choose (2 * j + 2) = 2 ^ (2 * r) := by
    rw [← sum_choose_even_indices r, Finset.sum_range_succ', mul_zero, add_comm]
    simp only [mul_add, mul_one]
  have hodd : ∑ j ∈ range r, (2 * r).choose (2 * j + 1) = 2 ^ (2 * r - 1) := by
    have h := sum_choose_odd_indices (r - 1)
    rw [show r - 1 + 1 = r by omega, show 2 * (r - 1) + 2 = 2 * r by omega,
      show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at h
    exact h
  have hpow : 2 ^ (2 * r) = 2 * 2 ^ (2 * r - 1) := by
    conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega]
    rw [pow_succ']
  omega

/-- Paired Pascal-triangle sum for odd `m = 2 * r + 1`. -/
theorem sum_choose_even_pair_odd (r : ℕ) :
    ∑ j ∈ range (r + 1), ((2 * r + 1).choose (2 * j) + (2 * r + 2).choose (2 * j + 1)) =
      3 * 2 ^ (2 * r) := by
  rw [Finset.sum_add_distrib, sum_choose_even_indices r, sum_choose_odd_indices r, pow_succ']
  omega

/-! ### Telescoping power-sum recurrences and proof of the Faulhaber identities -/

/-- Telescoping recurrence expressing `2 ^ m * tri n ^ (m + 1)` as a Pascal-weighted linear
combination of odd power sums. -/
theorem telescoping_odd_powerSum (m n : ℕ) :
    ∑ i ∈ range (m / 2 + 1),
        (oddCoeff m i : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * (m - i) + 1) =
      (2 : ℚ) ^ m * tri n ^ (m + 1) := by
  let F : ℕ → ℚ := fun k => (2 * tri k) ^ (m + 1)
  have htel : ∑ k ∈ Icc 1 n, (F k - F (k - 1)) = (2 * tri n) ^ (m + 1) := by
    rw [sum_Icc_telescope]
    simp [F]
  have hstep : ∀ k ∈ Icc 1 n,
      F k - F (k - 1) =
        2 * ∑ i ∈ range (m / 2 + 1), (oddCoeff m i : ℚ) * (k : ℚ) ^ (2 * (m - i) + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have htk : 2 * tri k = (k : ℚ) * ((k : ℚ) + 1) := two_mul_tri k
    have htk1 : 2 * tri (k - 1) = (k : ℚ) * ((k : ℚ) - 1) := by
      rw [two_mul_tri, Nat.cast_sub hk1, Nat.cast_one]; ring
    calc
      F k - F (k - 1)
          = (k : ℚ) ^ (m + 1) * (((k : ℚ) + 1) ^ (m + 1) - ((k : ℚ) - 1) ^ (m + 1)) := by
            simp only [F, htk, htk1]; rw [mul_pow, mul_pow, mul_sub]
      _ = 2 * ∑ i ∈ range (m / 2 + 1),
            (oddCoeff m i : ℚ) * (k : ℚ) ^ (2 * (m - i) + 1) := by
            rw [add_one_pow_sub_sub_one_pow, ← mul_assoc, mul_comm ((k : ℚ) ^ (m + 1)) 2,
              mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' := mem_range.mp hi
            rw [oddCoeff_def, ← mul_assoc, mul_comm ((k : ℚ) ^ (m + 1)), mul_assoc, ← pow_add,
              show m + 1 + (m - 2 * i) = 2 * (m - i) + 1 by omega]
  have hsum :
      2 * ∑ i ∈ range (m / 2 + 1),
          (oddCoeff m i : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * (m - i) + 1) =
        (2 * tri n) ^ (m + 1) := by
    rw [← htel, Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
    exact congr_arg (2 * ·) (Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..)
  have hrhs : (2 * tri n) ^ (m + 1) = 2 * ((2 : ℚ) ^ m * tri n ^ (m + 1)) := by
    rw [mul_pow, pow_succ']; ring
  linarith

/-- Telescoping recurrence expressing `3 * 2 ^ (m - 1) * tri n ^ (m - 1) * ((2*n + 1)/3 * tri n)`
as a Pascal-weighted linear combination of even power sums. -/
theorem telescoping_even_powerSum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ i ∈ range (m / 2 + 1),
        (evenCoeff m i : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * (m - i)) =
      3 * (2 : ℚ) ^ (m - 1) * tri n ^ (m - 1) * ((2 * n + 1 : ℚ) / 3 * tri n) := by
  let G : ℕ → ℚ := fun k => (2 * (k : ℚ) + 1) * (2 * tri k) ^ m
  have htel : ∑ k ∈ Icc 1 n, (G k - G (k - 1)) = (2 * (n : ℚ) + 1) * (2 * tri n) ^ m := by
    rw [sum_Icc_telescope]
    simp [G, zero_pow (by omega : m ≠ 0)]
  have hstep : ∀ k ∈ Icc 1 n,
      G k - G (k - 1) =
        2 * ∑ i ∈ range (m / 2 + 1), (evenCoeff m i : ℚ) * (k : ℚ) ^ (2 * (m - i)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have htk : 2 * tri k = (k : ℚ) * ((k : ℚ) + 1) := two_mul_tri k
    have htk1 : 2 * tri (k - 1) = (k : ℚ) * ((k : ℚ) - 1) := by
      rw [two_mul_tri, Nat.cast_sub hk1, Nat.cast_one]; ring
    have hlin : 2 * ((k - 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    have hsplit :
        (2 * (k : ℚ) + 1) * ((k : ℚ) + 1) ^ m - (2 * (k : ℚ) - 1) * ((k : ℚ) - 1) ^ m =
          (((k : ℚ) + 1) ^ (m + 1) - ((k : ℚ) - 1) ^ (m + 1)) +
            (k : ℚ) * (((k : ℚ) + 1) ^ m - ((k : ℚ) - 1) ^ m) := by
      rw [pow_succ', pow_succ']; ring
    have hsecond :
        (k : ℚ) * (((k : ℚ) + 1) ^ m - ((k : ℚ) - 1) ^ m) =
          2 * ∑ i ∈ range (m / 2 + 1), (m.choose (2 * i + 1) : ℚ) * (k : ℚ) ^ (m - 2 * i) := by
      have hm' : (m - 1) + 1 = m := Nat.sub_add_cancel hm
      conv_lhs => rw [← hm']
      rw [add_one_pow_sub_sub_one_pow, hm', ← mul_assoc, mul_comm (k : ℚ) 2, mul_assoc,
        Finset.mul_sum]
      congr 1
      have hext :
          ∑ i ∈ range ((m - 1) / 2 + 1),
              (k : ℚ) * ((m.choose (2 * i + 1) : ℚ) * (k : ℚ) ^ (m - 1 - 2 * i)) =
            ∑ i ∈ range (m / 2 + 1),
              (k : ℚ) * ((m.choose (2 * i + 1) : ℚ) * (k : ℚ) ^ (m - 1 - 2 * i)) :=
        Finset.sum_subset (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
          fun i _ hi => by
            rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hi; omega)]
            simp
      rw [hext]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hle : 2 * i + 1 ≤ m
      · rw [← mul_assoc, mul_comm (k : ℚ), mul_assoc, ← pow_succ',
          show m - 1 - 2 * i + 1 = m - 2 * i by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    calc
      G k - G (k - 1)
          = (k : ℚ) ^ m *
              ((2 * (k : ℚ) + 1) * ((k : ℚ) + 1) ^ m -
                (2 * (k : ℚ) - 1) * ((k : ℚ) - 1) ^ m) := by
            simp only [G, htk, htk1, hlin]; rw [mul_pow, mul_pow]; ring
      _ = (k : ℚ) ^ m *
            (2 * ∑ i ∈ range (m / 2 + 1), (evenCoeff m i : ℚ) * (k : ℚ) ^ (m - 2 * i)) := by
            rw [hsplit, add_one_pow_sub_sub_one_pow, hsecond, ← mul_add, ← Finset.sum_add_distrib]
            congr 2
            exact Finset.sum_congr rfl fun i _ => by rw [evenCoeff_def, Nat.cast_add, add_mul]
      _ = 2 * ∑ i ∈ range (m / 2 + 1), (evenCoeff m i : ℚ) * (k : ℚ) ^ (2 * (m - i)) := by
            rw [← mul_assoc, mul_comm ((k : ℚ) ^ m) 2, mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' := mem_range.mp hi
            rw [← mul_assoc, mul_comm ((k : ℚ) ^ m), mul_assoc, ← pow_add,
              show m + (m - 2 * i) = 2 * (m - i) by omega]
  have hsum :
      2 * ∑ i ∈ range (m / 2 + 1),
          (evenCoeff m i : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * (m - i)) =
        (2 * (n : ℚ) + 1) * (2 * tri n) ^ m := by
    rw [← htel, Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
    exact congr_arg (2 * ·) (Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..)
  have hrhs :
      (2 * (n : ℚ) + 1) * (2 * tri n) ^ m =
        2 * (3 * (2 : ℚ) ^ (m - 1) * tri n ^ (m - 1) * ((2 * n + 1 : ℚ) / 3 * tri n)) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [mul_pow, pow_succ', pow_succ]
    ring
  linarith

/-- Closed form for the sum of squares via the `m = 1` telescoping identity. -/
theorem sum_Icc_sq_eq (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 = (2 * n + 1 : ℚ) / 3 * tri n := by
  have h := telescoping_even_powerSum (m := 1) le_rfl n
  simp only [Nat.reduceDiv, zero_add, range_one, sum_singleton, evenCoeff_zero, Nat.reduceAdd,
    tsub_zero, tsub_self, pow_zero, mul_one, Nat.cast_ofNat] at h
  linarith

/-- Closed form for the sum of cubes via the `m = 1` telescoping identity. -/
theorem sum_Icc_cube_eq (n : ℕ) : ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 = tri n ^ 2 := by
  have h := telescoping_odd_powerSum 1 n
  simp only [Nat.reduceDiv, zero_add, range_one, sum_singleton, oddCoeff_zero, Nat.reduceAdd,
    tsub_zero, Nat.reduceMul, pow_one, Nat.cast_ofNat] at h
  linarith

/-- Every odd power sum `∑ k ∈ Icc 1 n, k ^ (2 * m + 1)` (`1 ≤ m`) equals
`(oddFaulhaberPoly m).eval (tri n) * ∑ k ∈ Icc 1 n, k ^ 3`. -/
theorem sum_Icc_pow_odd {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m + 1) =
      (oddFaulhaberPoly m).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htel := telescoping_odd_powerSum m n
    rw [sum_range_split_zero, oddCoeff_zero, tsub_zero] at htel
    have hlower :
        ∑ i ∈ Icc 1 (m / 2),
            (oddCoeff m i : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * (m - i) + 1) =
          (∑ i ∈ Icc 1 (m / 2),
              ((oddCoeff m i : ℕ) : ℚ) * (oddFaulhaberPoly (m - i)).eval (tri n)) *
            ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.mp hi
      rw [ih (m - i) (by omega) (by omega), mul_assoc]
    have hpow :
        (2 : ℚ) ^ m * tri n ^ (m + 1) =
          ((2 : ℚ) ^ m * tri n ^ (m - 1)) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
      rw [sum_Icc_cube_eq, mul_assoc, ← pow_add, show m - 1 + 2 = m + 1 by omega]
    have heval :=
      congr_arg (· * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) (eval_oddFaulhaberPoly_rec hm (tri n))
    rw [sub_mul, ← hpow, ← hlower] at heval
    refine mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0) ?_
    rw [← mul_assoc, heval]
    linarith

/-- Every even power sum `∑ k ∈ Icc 1 n, k ^ (2 * m)` (`1 ≤ m`) equals
`(evenFaulhaberPoly m).eval (tri n) * ∑ k ∈ Icc 1 n, k ^ 2`. -/
theorem sum_Icc_pow_even {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m) =
      (evenFaulhaberPoly m).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htel := telescoping_even_powerSum hm n
    rw [sum_range_split_zero, evenCoeff_zero, tsub_zero] at htel
    have hlower :
        ∑ i ∈ Icc 1 (m / 2),
            (evenCoeff m i : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * (m - i)) =
          (∑ i ∈ Icc 1 (m / 2),
              ((evenCoeff m i : ℕ) : ℚ) * (evenFaulhaberPoly (m - i)).eval (tri n)) *
            ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.mp hi
      rw [ih (m - i) (by omega) (by omega), mul_assoc]
    have hpow :
        3 * (2 : ℚ) ^ (m - 1) * tri n ^ (m - 1) * ((2 * n + 1 : ℚ) / 3 * tri n) =
          (3 * (2 : ℚ) ^ (m - 1) * tri n ^ (m - 1)) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
      rw [sum_Icc_sq_eq]
    have heval :=
      congr_arg (· * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) (eval_evenFaulhaberPoly_rec hm (tri n))
    rw [sub_mul, ← hpow, ← hlower] at heval
    refine mul_left_cancel₀ (by positivity : ((2 * m + 1 : ℕ) : ℚ) ≠ 0) ?_
    rw [← mul_assoc, heval]
    linarith

private theorem sum_Icc_cube_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 ≠ 0 := by
  rw [sum_Icc_cube_eq]
  exact pow_ne_zero 2 (tri_ne_zero hn)

private theorem sum_Icc_sq_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 ≠ 0 := by
  rw [sum_Icc_sq_eq]
  exact ne_of_gt (mul_pos (by positivity) (tri_pos hn))

/-- Division form of the odd Faulhaber identity for `1 ≤ n`. -/
theorem sum_Icc_pow_odd_div {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m + 1)) / (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) =
      (oddFaulhaberPoly m).eval (tri n) := by
  rw [sum_Icc_pow_odd hm n]
  exact mul_div_cancel_right₀ _ (sum_Icc_cube_ne_zero hn)

/-- Division form of the even Faulhaber identity for `1 ≤ n`. -/
theorem sum_Icc_pow_even_div {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m)) / (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) =
      (evenFaulhaberPoly m).eval (tri n) := by
  rw [sum_Icc_pow_even hm n]
  exact mul_div_cancel_right₀ _ (sum_Icc_sq_ne_zero hn)

private theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun n => by
    rw [tri_succ]
    have hpos : (0 : ℚ) < (n + 1 : ℚ) := by positivity
    linarith

private theorem poly_eq_of_eval_tri_eq {p q : ℚ[X]}
    (h : ∀ n : ℕ, 1 ≤ n → p.eval (tri n) = q.eval (tri n)) : p = q := by
  by_contra hne
  have hr : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Icc 1 ((p - q).natDegree + 1)).image tri
  have hcard : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ tri_strictMono.injective]; simp
  have hsub : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    rcases mem_image.mp hx with ⟨n, hn, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hr, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h n (mem_Icc.mp hn).1, sub_self]
  have hle : S.card ≤ (p - q).natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q)))
  omega

/-- Uniqueness of the odd Faulhaber polynomial `oddFaulhaberPoly m` in `ℚ[X]`. -/
theorem oddFaulhaberPoly_unique {m : ℕ} (hm : 1 ≤ m) {p : ℚ[X]}
    (hp : ∀ n : ℕ,
      ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m + 1) = p.eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) :
    p = oddFaulhaberPoly m :=
  poly_eq_of_eval_tri_eq fun n hn =>
    mul_right_cancel₀ (sum_Icc_cube_ne_zero hn) ((hp n).symm.trans (sum_Icc_pow_odd hm n))

/-- Uniqueness of the even Faulhaber polynomial `evenFaulhaberPoly m` in `ℚ[X]`. -/
theorem evenFaulhaberPoly_unique {m : ℕ} (hm : 1 ≤ m) {p : ℚ[X]}
    (hp : ∀ n : ℕ,
      ∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m) = p.eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) :
    p = evenFaulhaberPoly m :=
  poly_eq_of_eval_tri_eq fun n hn =>
    mul_right_cancel₀ (sum_Icc_sq_ne_zero hn) ((hp n).symm.trans (sum_Icc_pow_even hm n))

/-! ### Polynomial linear recurrences -/

/-- Polynomial-level linear recurrence for the odd Faulhaber polynomials over `Icc 1 m`. -/
theorem sum_oddRowCoeff_mul_oddFaulhaberPoly {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, C (oddRowCoeff m k : ℚ) * oddFaulhaberPoly k =
      C ((2 : ℚ) ^ m) * X ^ (m - 1) := by
  calc
    ∑ k ∈ Icc 1 m, C (oddRowCoeff m k : ℚ) * oddFaulhaberPoly k
        = ∑ k ∈ Icc 1 m, C (oddCoeff m (m - k) : ℚ) * oddFaulhaberPoly (m - (m - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hkm := (mem_Icc.mp hk).2
            rw [oddRowCoeff_of_le hkm, Nat.sub_sub_self hkm]
    _ = ∑ i ∈ range (m / 2 + 1), C (oddCoeff m i : ℚ) * oddFaulhaberPoly (m - i) :=
          sum_Icc_eq_sum_range_half hm
            (fun i => C (oddCoeff m i : ℚ) * oddFaulhaberPoly (m - i)) fun i hi => by
              rw [oddCoeff_def, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero,
                zero_mul]
    _ = C ((2 : ℚ) ^ m) * X ^ (m - 1) := by
          rw [sum_range_split_zero, oddCoeff_zero, tsub_zero, mul_oddFaulhaberPoly_rec hm,
            sub_add_cancel]

/-- Polynomial-level linear recurrence for the even Faulhaber polynomials over `Icc 1 m`. -/
theorem sum_evenRowCoeff_mul_evenFaulhaberPoly {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, C (evenRowCoeff m k : ℚ) * evenFaulhaberPoly k =
      C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) := by
  calc
    ∑ k ∈ Icc 1 m, C (evenRowCoeff m k : ℚ) * evenFaulhaberPoly k
        = ∑ k ∈ Icc 1 m, C (evenCoeff m (m - k) : ℚ) * evenFaulhaberPoly (m - (m - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hkm := (mem_Icc.mp hk).2
            rw [evenRowCoeff_of_le hkm, Nat.sub_sub_self hkm]
    _ = ∑ i ∈ range (m / 2 + 1), C (evenCoeff m i : ℚ) * evenFaulhaberPoly (m - i) :=
          sum_Icc_eq_sum_range_half hm
            (fun i => C (evenCoeff m i : ℚ) * evenFaulhaberPoly (m - i)) fun i hi => by
              rw [evenCoeff_def, Nat.choose_eq_zero_of_lt (by omega),
                Nat.choose_eq_zero_of_lt (by omega), add_zero, Nat.cast_zero, map_zero, zero_mul]
    _ = C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) := by
          rw [sum_range_split_zero, evenCoeff_zero, tsub_zero, mul_evenFaulhaberPoly_rec hm,
            sub_add_cancel]

/-- Split-coefficient form of the even Faulhaber polynomial recurrence over `Icc 1 m`. -/
theorem sum_evenRowCoeff_mul_evenFaulhaberPoly_split {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, C (evenRowCoeff m k : ℚ) * evenFaulhaberPoly k =
      C ((2 : ℚ) ^ (m - 1) + (2 : ℚ) ^ m) * X ^ (m - 1) := by
  rw [sum_evenRowCoeff_mul_evenFaulhaberPoly hm]
  congr 2
  have hpow : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ']
  linarith

/-! ### Structural properties and basis expansion -/

/-- Evaluation of `oddFaulhaberPoly m` at `1` equals `1` for all `1 ≤ m`. -/
theorem oddFaulhaberPoly_eval_one {m : ℕ} (hm : 1 ≤ m) : (oddFaulhaberPoly m).eval 1 = 1 := by
  have h := sum_Icc_pow_odd hm 1
  simp only [Icc_self, sum_singleton, Nat.cast_one, one_pow, tri_one, mul_one] at h
  exact h.symm

/-- Evaluation of `evenFaulhaberPoly m` at `1` equals `1` for all `1 ≤ m`. -/
theorem evenFaulhaberPoly_eval_one {m : ℕ} (hm : 1 ≤ m) : (evenFaulhaberPoly m).eval 1 = 1 := by
  have h := sum_Icc_pow_even hm 1
  simp only [Icc_self, sum_singleton, Nat.cast_one, one_pow, tri_one, mul_one] at h
  exact h.symm

private theorem faulhaber_natDegree_le {P : ℕ → ℚ[X]} {d : ℕ → ℕ} {c : ℕ → ℚ}
    {a : ℕ → ℕ → ℕ} (hd : ∀ m, 1 ≤ m → 0 < d m)
    (hrec : ∀ m, 1 ≤ m → C ((d m : ℕ) : ℚ) * P m =
      C (c m) * X ^ (m - 1) - ∑ i ∈ Icc 1 (m / 2), C ((a m i : ℕ) : ℚ) * P (m - i))
    {m : ℕ} (hm : 1 ≤ m) : (P m).natDegree ≤ m - 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hne : ((d m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd m hm))
    have hmul : P m = C (((d m : ℕ) : ℚ)⁻¹) * (C ((d m : ℕ) : ℚ) * P m) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    rw [hmul, hrec m hm]
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_sub_le _ _) (max_le ?_ ?_))
    · exact le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le _)
    · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have hi' := mem_Icc.mp hi
      exact le_trans (natDegree_C_mul_le _ _)
        (le_trans (ih (m - i) (by omega) (by omega)) (by omega))

private theorem faulhaber_coeff_top {P : ℕ → ℚ[X]} {d : ℕ → ℕ} {c : ℕ → ℚ}
    {a : ℕ → ℕ → ℕ} (hd : ∀ m, 1 ≤ m → 0 < d m)
    (hrec : ∀ m, 1 ≤ m → C ((d m : ℕ) : ℚ) * P m =
      C (c m) * X ^ (m - 1) - ∑ i ∈ Icc 1 (m / 2), C ((a m i : ℕ) : ℚ) * P (m - i))
    {m : ℕ} (hm : 1 ≤ m) : (P m).coeff (m - 1) = c m / (d m : ℚ) := by
  have h := congr_arg (fun p => p.coeff (m - 1)) (hrec m hm)
  simp only [coeff_C_mul, coeff_sub, coeff_X_pow, ↓reduceIte, mul_one, finsetSum_coeff] at h
  have hsum : ∑ i ∈ Icc 1 (m / 2), ((a m i : ℕ) : ℚ) * (P (m - i)).coeff (m - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := mem_Icc.mp hi
    have hlt : (P (m - i)).natDegree < m - 1 :=
      lt_of_le_of_lt (faulhaber_natDegree_le hd hrec (by omega)) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  rw [hsum, sub_zero] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd m hm))), mul_comm]
  exact h

private theorem faulhaber_coeff_one_eq {P : ℕ → ℚ[X]} {d : ℕ → ℕ} {c : ℕ → ℚ}
    {a : ℕ → ℕ → ℕ} {r : ℚ} (hd : ∀ m, 1 ≤ m → 0 < d m)
    (hrec : ∀ m, 1 ≤ m → C ((d m : ℕ) : ℚ) * P m =
      C (c m) * X ^ (m - 1) - ∑ i ∈ Icc 1 (m / 2), C ((a m i : ℕ) : ℚ) * P (m - i))
    (hbase : (P 2).coeff 1 = r * (P 2).coeff 0) {m : ℕ} (hm : 2 ≤ m) :
    (P m).coeff 1 = r * (P m).coeff 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm2 : m = 2
    · exact hm2 ▸ hbase
    · have hm3 : 3 ≤ m := by omega
      have h0 := congr_arg (fun p => p.coeff 0) (hrec m (by omega))
      have h1 := congr_arg (fun p => p.coeff 1) (hrec m (by omega))
      simp only [coeff_C_mul, coeff_sub, coeff_X_pow, finsetSum_coeff] at h0 h1
      rw [ite_eq_right_iff.mpr (by omega), mul_zero, zero_sub] at h0
      rw [ite_eq_right_iff.mpr (by omega), mul_zero, zero_sub] at h1
      have hsum :
          ∑ i ∈ Icc 1 (m / 2), ((a m i : ℕ) : ℚ) * (P (m - i)).coeff 1 =
            r * ∑ i ∈ Icc 1 (m / 2), ((a m i : ℕ) : ℚ) * (P (m - i)).coeff 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := mem_Icc.mp hi
        rw [ih (m - i) (by omega) (by omega)]
        ring
      rw [hsum] at h1
      refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd m (by omega)))) ?_
      rw [h1, show ((d m : ℕ) : ℚ) * (r * (P m).coeff 0) =
          r * (((d m : ℕ) : ℚ) * (P m).coeff 0) by ring, h0]
      ring

/-- Upper bound `natDegree (oddFaulhaberPoly m) ≤ m - 1` for `1 ≤ m`. -/
theorem oddFaulhaberPoly_natDegree_le {m : ℕ} (hm : 1 ≤ m) :
    (oddFaulhaberPoly m).natDegree ≤ m - 1 :=
  faulhaber_natDegree_le (fun _ _ => by omega) (fun _ h => mul_oddFaulhaberPoly_rec h) hm

/-- Upper bound `natDegree (evenFaulhaberPoly m) ≤ m - 1` for `1 ≤ m`. -/
theorem evenFaulhaberPoly_natDegree_le {m : ℕ} (hm : 1 ≤ m) :
    (evenFaulhaberPoly m).natDegree ≤ m - 1 :=
  faulhaber_natDegree_le (fun _ _ => by omega) (fun _ h => mul_evenFaulhaberPoly_rec h) hm

/-- Leading coefficient formula `(oddFaulhaberPoly m).coeff (m - 1) = 2 ^ m / (m + 1)`. -/
theorem oddFaulhaberPoly_coeff_top {m : ℕ} (hm : 1 ≤ m) :
    (oddFaulhaberPoly m).coeff (m - 1) = (2 : ℚ) ^ m / (m + 1 : ℚ) := by
  have h := faulhaber_coeff_top (fun _ _ => by omega) (fun _ h => mul_oddFaulhaberPoly_rec h) hm
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- Leading coefficient formula
`(evenFaulhaberPoly m).coeff (m - 1) = 3 * 2 ^ (m - 1) / (2 * m + 1)`. -/
theorem evenFaulhaberPoly_coeff_top {m : ℕ} (hm : 1 ≤ m) :
    (evenFaulhaberPoly m).coeff (m - 1) = 3 * (2 : ℚ) ^ (m - 1) / (2 * m + 1 : ℚ) := by
  have h := faulhaber_coeff_top (fun _ _ => by omega) (fun _ h => mul_evenFaulhaberPoly_rec h) hm
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- Low-degree proportionality `(oddFaulhaberPoly m).coeff 1 = -4 * (oddFaulhaberPoly m).coeff 0`
for all `2 ≤ m`. -/
theorem oddFaulhaberPoly_coeff_one_eq {m : ℕ} (hm : 2 ≤ m) :
    (oddFaulhaberPoly m).coeff 1 = -4 * (oddFaulhaberPoly m).coeff 0 := by
  refine faulhaber_coeff_one_eq (fun _ _ => by omega)
    (fun _ h => mul_oddFaulhaberPoly_rec h) ?_ hm
  have hrec := mul_oddFaulhaberPoly_rec (m := 2) (by decide)
  have h0 := congr_arg (fun p => p.coeff 0) hrec
  have h1 := congr_arg (fun p => p.coeff 1) hrec
  have hc : oddCoeff 2 1 = 1 := by rw [oddCoeff_def]; decide
  simp only [coeff_C_mul, coeff_sub, coeff_X_pow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
    Icc_self, sum_singleton, oddFaulhaberPoly_one, hc, coeff_one, zero_ne_one, one_ne_zero,
    ↓reduceIte] at h0 h1
  norm_num at h0 h1; linarith

/-- Low-degree proportionality
`(evenFaulhaberPoly m).coeff 1 = -6 * (evenFaulhaberPoly m).coeff 0` for all `2 ≤ m`. -/
theorem evenFaulhaberPoly_coeff_one_eq {m : ℕ} (hm : 2 ≤ m) :
    (evenFaulhaberPoly m).coeff 1 = -6 * (evenFaulhaberPoly m).coeff 0 := by
  refine faulhaber_coeff_one_eq (fun _ _ => by omega)
    (fun _ h => mul_evenFaulhaberPoly_rec h) ?_ hm
  have hrec := mul_evenFaulhaberPoly_rec (m := 2) (by decide)
  have h0 := congr_arg (fun p => p.coeff 0) hrec
  have h1 := congr_arg (fun p => p.coeff 1) hrec
  have hc : evenCoeff 2 1 = 1 := by rw [evenCoeff_def]; decide
  simp only [coeff_C_mul, coeff_sub, coeff_X_pow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceDiv, Icc_self, sum_singleton, evenFaulhaberPoly_one, hc, coeff_one, zero_ne_one,
    one_ne_zero, ↓reduceIte] at h0 h1
  norm_num at h0 h1; linarith

/-- Canonical basis coefficient `b_{j + 1}` in the alternating expansion of
`(m + 1) * oddFaulhaberPoly m` over `{X^(m-1), ..., X^2, (1/3)(4*X - 1)}`. -/
noncomputable def oddFinalCoeff (m j : ℕ) : ℚ :=
  if j < m - 2 then
    (-1 : ℚ) ^ j * ((m + 1 : ℚ) * (oddFaulhaberPoly m).coeff (m - 1 - j))
  else if j = m - 2 then
    (-1 : ℚ) ^ (m - 2) * (-3 * ((m + 1 : ℚ) * (oddFaulhaberPoly m).coeff 0))
  else 0

theorem oddFinalCoeff_def (m j : ℕ) :
    oddFinalCoeff m j =
      if j < m - 2 then
        (-1 : ℚ) ^ j * ((m + 1 : ℚ) * (oddFaulhaberPoly m).coeff (m - 1 - j))
      else if j = m - 2 then
        (-1 : ℚ) ^ (m - 2) * (-3 * ((m + 1 : ℚ) * (oddFaulhaberPoly m).coeff 0))
      else 0 := by rw [oddFinalCoeff]

theorem oddFinalCoeff_of_lt {m j : ℕ} (hj : j < m - 2) :
    oddFinalCoeff m j =
      (-1 : ℚ) ^ j * ((m + 1 : ℚ) * (oddFaulhaberPoly m).coeff (m - 1 - j)) := by
  rw [oddFinalCoeff_def]; simp [hj]

theorem oddFinalCoeff_last (m : ℕ) :
    oddFinalCoeff m (m - 2) =
      (-1 : ℚ) ^ (m - 2) * (-3 * ((m + 1 : ℚ) * (oddFaulhaberPoly m).coeff 0)) := by
  rw [oddFinalCoeff_def]; simp

theorem oddFinalCoeff_of_gt {m j : ℕ} (hj : m - 2 < j) : oddFinalCoeff m j = 0 := by
  rw [oddFinalCoeff_def]; split_ifs <;> first | rfl | omega

/-- Canonical basis coefficient `a_{j + 1}` in the alternating expansion of
`(2 * m + 1) * evenFaulhaberPoly m` over `{X^(m-1), ..., X^2, (1/5)(6*X - 1)}`. -/
noncomputable def evenFinalCoeff (m j : ℕ) : ℚ :=
  if j < m - 2 then
    (-1 : ℚ) ^ j * ((2 * m + 1 : ℚ) * (evenFaulhaberPoly m).coeff (m - 1 - j))
  else if j = m - 2 then
    (-1 : ℚ) ^ (m - 2) * (-5 * ((2 * m + 1 : ℚ) * (evenFaulhaberPoly m).coeff 0))
  else 0

theorem evenFinalCoeff_def (m j : ℕ) :
    evenFinalCoeff m j =
      if j < m - 2 then
        (-1 : ℚ) ^ j * ((2 * m + 1 : ℚ) * (evenFaulhaberPoly m).coeff (m - 1 - j))
      else if j = m - 2 then
        (-1 : ℚ) ^ (m - 2) * (-5 * ((2 * m + 1 : ℚ) * (evenFaulhaberPoly m).coeff 0))
      else 0 := by rw [evenFinalCoeff]

theorem evenFinalCoeff_of_lt {m j : ℕ} (hj : j < m - 2) :
    evenFinalCoeff m j =
      (-1 : ℚ) ^ j * ((2 * m + 1 : ℚ) * (evenFaulhaberPoly m).coeff (m - 1 - j)) := by
  rw [evenFinalCoeff_def]; simp [hj]

theorem evenFinalCoeff_last (m : ℕ) :
    evenFinalCoeff m (m - 2) =
      (-1 : ℚ) ^ (m - 2) * (-5 * ((2 * m + 1 : ℚ) * (evenFaulhaberPoly m).coeff 0)) := by
  rw [evenFinalCoeff_def]; simp

theorem evenFinalCoeff_of_gt {m j : ℕ} (hj : m - 2 < j) : evenFinalCoeff m j = 0 := by
  rw [evenFinalCoeff_def]; split_ifs <;> first | rfl | omega

private theorem poly_basis_expansion {m : ℕ} (hm : 2 ≤ m) {p : ℚ[X]} {s a : ℚ}
    (ha : a - 1 ≠ 0) (hdeg : p.natDegree ≤ m - 1) (hc1 : p.coeff 1 = -a * p.coeff 0) :
    C s * p =
      (∑ j ∈ range (m - 2), C (s * p.coeff (m - 1 - j)) * X ^ (m - 1 - j)) +
        C (-(a - 1) * (s * p.coeff 0)) * (C (1 / (a - 1)) * (C a * X - 1)) := by
  ext d
  simp only [coeff_C_mul, coeff_add, finsetSum_coeff, coeff_X_pow, coeff_sub, coeff_X, coeff_one]
  rcases d with _ | _ | d
  · have hsum :
        ∑ j ∈ range (m - 2),
            s * p.coeff (m - 1 - j) * (if 0 = m - 1 - j then (1 : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right_iff.mpr (by have := mem_range.mp hj; omega), mul_zero]
    rw [hsum, zero_add]
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, zero_sub]
    rw [show -(a - 1) * (s * p.coeff 0) * (1 / (a - 1) * -1) =
        s * p.coeff 0 * ((a - 1) * (1 / (a - 1))) by ring, mul_one_div_cancel ha, mul_one]
  · have hsum :
        ∑ j ∈ range (m - 2),
            s * p.coeff (m - 1 - j) * (if 1 = m - 1 - j then (1 : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right_iff.mpr (by have := mem_range.mp hj; omega), mul_zero]
    rw [hsum, hc1]
    simp only [↓reduceIte, mul_one, one_ne_zero, sub_zero, zero_add]
    rw [show -(a - 1) * (s * p.coeff 0) * (1 / (a - 1) * a) =
        s * (-a * p.coeff 0) * ((a - 1) * (1 / (a - 1))) by ring, mul_one_div_cancel ha, mul_one]
  · have htail :
        a * (if 1 = d + 2 then (1 : ℚ) else 0) - (if d + 2 = 0 then (1 : ℚ) else 0) = 0 := by simp
    rw [htail, mul_zero, mul_zero, add_zero]
    by_cases hle : d + 2 ≤ m - 1
    · rw [Finset.sum_eq_single (m - 1 - (d + 2))]
      · rw [show m - 1 - (m - 1 - (d + 2)) = d + 2 by omega]; simp
      · intro j hj hne
        rw [ite_eq_right_iff.mpr (by have := mem_range.mp hj; omega), mul_zero]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    · have hsum :
          ∑ j ∈ range (m - 2),
              s * p.coeff (m - 1 - j) * (if d + 2 = m - 1 - j then (1 : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [ite_eq_right_iff.mpr (by have := mem_range.mp hj; omega), mul_zero]
      rw [hsum, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private theorem neg_one_pow_mul_self (j : ℕ) (x : ℚ) :
    (-1 : ℚ) ^ j * ((-1 : ℚ) ^ j * x) = x := by
  rw [← mul_assoc, ← pow_add, show j + j = 2 * j by omega, Even.neg_one_pow ⟨j, by omega⟩,
    one_mul]

/-- Alternating polynomial basis expansion of `(m + 1) * oddFaulhaberPoly m` for `2 ≤ m`. -/
theorem mul_oddFaulhaberPoly_basis_expansion {m : ℕ} (hm : 2 ≤ m) :
    C ((m + 1 : ℕ) : ℚ) * oddFaulhaberPoly m =
      (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * oddFinalCoeff m j) * X ^ (m - 1 - j)) +
        C ((-1 : ℚ) ^ (m - 2) * oddFinalCoeff m (m - 2)) * (C (1 / 3 : ℚ) * (C 4 * X - 1)) := by
  have h := poly_basis_expansion hm (p := oddFaulhaberPoly m) (s := ((m + 1 : ℕ) : ℚ)) (a := 4)
    (by norm_num) (oddFaulhaberPoly_natDegree_le (by omega)) (oddFaulhaberPoly_coeff_one_eq hm)
  rw [h]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [oddFinalCoeff_of_lt (mem_range.mp hj), neg_one_pow_mul_self]; push_cast; rfl
  · rw [oddFinalCoeff_last, neg_one_pow_mul_self]; push_cast; norm_num

/-- Alternating polynomial basis expansion of `(2 * m + 1) * evenFaulhaberPoly m` for `2 ≤ m`. -/
theorem mul_evenFaulhaberPoly_basis_expansion {m : ℕ} (hm : 2 ≤ m) :
    C ((2 * m + 1 : ℕ) : ℚ) * evenFaulhaberPoly m =
      (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * evenFinalCoeff m j) * X ^ (m - 1 - j)) +
        C ((-1 : ℚ) ^ (m - 2) * evenFinalCoeff m (m - 2)) * (C (1 / 5 : ℚ) * (C 6 * X - 1)) := by
  have h := poly_basis_expansion hm (p := evenFaulhaberPoly m) (s := ((2 * m + 1 : ℕ) : ℚ))
    (a := 6) (by norm_num) (evenFaulhaberPoly_natDegree_le (by omega))
    (evenFaulhaberPoly_coeff_one_eq hm)
  rw [h]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [evenFinalCoeff_of_lt (mem_range.mp hj), neg_one_pow_mul_self]; push_cast; rfl
  · rw [evenFinalCoeff_last, neg_one_pow_mul_self]; push_cast; norm_num

/-- Evaluated division form of the alternating odd power-sum expansion for `2 ≤ m` and `1 ≤ n`. -/
theorem final_remarks_odd_formula {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (m + 1 : ℚ) * ((∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m + 1)) / (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3)) =
      (∑ j ∈ range (m - 2), (-1 : ℚ) ^ j * oddFinalCoeff m j * tri n ^ (m - 1 - j)) +
        (-1 : ℚ) ^ (m - 2) * oddFinalCoeff m (m - 2) * ((1 / 3 : ℚ) * (4 * tri n - 1)) := by
  rw [sum_Icc_pow_odd_div (by omega) hn]
  have h := congr_arg (Polynomial.eval (tri n)) (mul_oddFaulhaberPoly_basis_expansion hm)
  simpa [Polynomial.eval_finsetSum, Nat.cast_add, Nat.cast_one] using h

/-- Evaluated division form of the alternating even power-sum expansion for `2 ≤ m` and `1 ≤ n`.
-/
theorem final_remarks_even_formula {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (2 * m + 1 : ℚ) * ((∑ k ∈ Icc 1 n, (k : ℚ) ^ (2 * m)) / (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2)) =
      (∑ j ∈ range (m - 2), (-1 : ℚ) ^ j * evenFinalCoeff m j * tri n ^ (m - 1 - j)) +
        (-1 : ℚ) ^ (m - 2) * evenFinalCoeff m (m - 2) * ((1 / 5 : ℚ) * (6 * tri n - 1)) := by
  rw [sum_Icc_pow_even_div (by omega) hn]
  have h := congr_arg (Polynomial.eval (tri n)) (mul_evenFaulhaberPoly_basis_expansion hm)
  simpa [Polynomial.eval_finsetSum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] using h

end Papers.arxiv_1608_04006
