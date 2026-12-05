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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Definitions and Core Summation Identities

Core definitions and Part 1 foundational identities for *Induction and Analogy in a Problem of
Finite Sums* (`arXiv:1608.04006v2`).

## Main declarations

- `tri`: the triangular number `n (n + 1) / 2` in `ℚ`.
- `sum_Icc_id_nat`, `sum_Icc_id`: the antiquity proof of `∑ k ∈ Icc 1 n, k = n (n + 1) / 2`.
- `iterated_powerSum_identity`, `powerSum_succ_eq_sub_iterated`: the induction identity
  `∑ k ∈ Icc 1 n, k ^ (m + 1) + ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, l ^ m = (n + 1) * ∑ k ∈ Icc 1 n, k^m`.
- `sum_Icc_eval_poly`: polynomial iterated-sum evaluation principle.
- `oddCoeff`, `evenCoeff`, `oddRowCoeff`, `evenRowCoeff`: Pascal-triangle recurrence coefficients.
- `oddFaulhaberPoly`, `evenFaulhaberPoly`: recursive definitions of the Faulhaber polynomials
  `O_{2m+1}` and `E_{2m}` in `ℚ[X]` as functions of `X = n (n + 1) / 2`.

## Source correspondence

- `main.tex` Section 2, Eqs. (1)–(2): `sum_Icc_id_five`, `sum_Icc_id_nat`, `sum_Icc_id`,
  `sum_Icc_pow_four_antiquity`.
- `main.tex` Section 3, Eq. (3): `iterated_powerSum_identity`, `powerSum_succ_eq_sub_iterated`.
- `main.tex` Section 5: `sum_Icc_eval_poly`.
- `main.tex` Sections 8, 14, 18: `oddCoeff`, `evenCoeff`, `oddRowCoeff`, `evenRowCoeff`,
  `oddFaulhaberPoly`, `evenFaulhaberPoly`.

## Formalization notes

No statement discrepancies in the results of this module.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_1608_04006

/-! ### Triangular numbers and the antiquity proof -/

/-- The `n`-th triangular number `n (n + 1) / 2` viewed in `ℚ`. -/
def tri (n : ℕ) : ℚ :=
  (n : ℚ) * (n + 1) / 2

theorem tri_def (n : ℕ) : tri n = (n : ℚ) * (n + 1) / 2 := by
  rw [tri]

@[simp]
theorem tri_zero : tri 0 = 0 := by
  simp [tri]

@[simp]
theorem tri_one : tri 1 = 1 := by
  norm_num [tri]

theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1 : ℚ) := by
  simp only [tri, Nat.cast_add, Nat.cast_one]
  ring

theorem two_mul_tri (n : ℕ) : 2 * tri n = (n : ℚ) * (n + 1) := by
  simp only [tri]
  ring

theorem tri_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tri n := by
  rw [tri_def]
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hprod : (0 : ℚ) < (n : ℚ) * (n + 1) := by nlinarith
  linarith

theorem tri_ne_zero {n : ℕ} (hn : 1 ≤ n) : tri n ≠ 0 :=
  ne_of_gt (tri_pos hn)

/-- The concrete antiquity identity `1 + 2 + 3 + 4 + 5 = 5 * 6 / 2` in `ℚ`. -/
theorem sum_Icc_id_five : ∑ k ∈ Icc (1 : ℕ) 5, (k : ℚ) = 5 * 6 / 2 := by
  rw [show Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]
  norm_num

/-- The antiquity doubling argument in `ℕ`: two triangular arrays of sizes `1, …, n` tile an
`n × (n + 1)` rectangle. -/
theorem sum_Icc_id_nat (n : ℕ) : 2 * ∑ k ∈ Icc 1 n, k = n * (n + 1) := by
  have hrev : ∑ k ∈ Icc 1 n, k = ∑ k ∈ Icc 1 n, (n + 1 - k) := by
    refine Finset.sum_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_Icc] at hk ⊢
      omega
    · intro a ha b hb hab
      rw [mem_Icc] at ha hb
      omega
    · intro b hb
      refine ⟨n + 1 - b, ?_, ?_⟩
      · rw [mem_Icc] at hb ⊢
        omega
      · rw [mem_Icc] at hb
        omega
    · intro k hk
      rw [mem_Icc] at hk
      omega
  have hadd :
      (∑ k ∈ Icc 1 n, k) + ∑ k ∈ Icc 1 n, (n + 1 - k) = ∑ _k ∈ Icc 1 n, (n + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    omega
  rw [two_mul]
  calc
    (∑ k ∈ Icc 1 n, k) + ∑ k ∈ Icc 1 n, k
        = (∑ k ∈ Icc 1 n, k) + ∑ k ∈ Icc 1 n, (n + 1 - k) := by rw [← hrev]
    _ = ∑ _k ∈ Icc 1 n, (n + 1) := hadd
    _ = n * (n + 1) := by simp

/-- Closed form for the sum of the first `n` positive integers:
`∑ k ∈ Icc 1 n, (k : ℚ) = n (n + 1) / 2`. -/
theorem sum_Icc_id (n : ℕ) : ∑ k ∈ Icc 1 n, (k : ℚ) = (n : ℚ) * (n + 1) / 2 := by
  have hnat : (2 * ∑ k ∈ Icc 1 n, k : ℕ) = n * (n + 1) := sum_Icc_id_nat n
  have hq : ((2 * ∑ k ∈ Icc 1 n, k : ℕ) : ℚ) = ((n * (n + 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq
  linarith

theorem tri_eq_sum_Icc (n : ℕ) : tri n = ∑ k ∈ Icc 1 n, (k : ℚ) := by
  rw [tri_def, sum_Icc_id]

/-! ### The core induction identity and iterated-sum principle -/

/-- Helper splitting the top term `n + 1` off `Icc 1 (n + 1)`. -/
theorem sum_Icc_succ_top {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Icc 1 (n + 1), f k = (∑ k ∈ Icc 1 n, f k) + f (n + 1) := by
  have hsub : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsub, sum_insert (by simp), add_comm]

/-- Fundamental summation-by-parts identity proved by induction on `n`:
`∑ k ∈ Icc 1 n, k^(m+1) + ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, l^m = (n + 1) * ∑ k ∈ Icc 1 n, k^m`. -/
theorem iterated_powerSum_identity {R : Type*} [CommSemiring R] (m n : ℕ) :
    (∑ k ∈ Icc 1 n, (k : R) ^ (m + 1)) +
      (∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : R) ^ m) =
      (n + 1 : R) * ∑ k ∈ Icc 1 n, (k : R) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (fun k => (k : R) ^ (m + 1)),
      sum_Icc_succ_top (fun k => ∑ l ∈ Icc 1 k, (l : R) ^ m)]
    calc
      (∑ k ∈ Icc 1 n, (k : R) ^ (m + 1)) + ((n + 1 : ℕ) : R) ^ (m + 1) +
          ((∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : R) ^ m) +
            ∑ l ∈ Icc 1 (n + 1), (l : R) ^ m)
          = ((∑ k ∈ Icc 1 n, (k : R) ^ (m + 1)) +
              ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : R) ^ m) +
            ((n + 1 : ℕ) : R) ^ (m + 1) + ∑ l ∈ Icc 1 (n + 1), (l : R) ^ m := by ring
      _ = (n + 1 : R) * (∑ k ∈ Icc 1 n, (k : R) ^ m) +
            ((n + 1 : ℕ) : R) ^ (m + 1) + ∑ l ∈ Icc 1 (n + 1), (l : R) ^ m := by rw [ih]
      _ = (n + 1 : R) * ((∑ k ∈ Icc 1 n, (k : R) ^ m) + ((n + 1 : ℕ) : R) ^ m) +
            ∑ l ∈ Icc 1 (n + 1), (l : R) ^ m := by
            push_cast
            rw [pow_succ']
            ring
      _ = (n + 1 : R) * (∑ k ∈ Icc 1 (n + 1), (k : R) ^ m) +
            ∑ l ∈ Icc 1 (n + 1), (l : R) ^ m := by
            rw [← sum_Icc_succ_top (fun k => (k : R) ^ m)]
      _ = (((n + 1 : ℕ) : R) + 1) * ∑ k ∈ Icc 1 (n + 1), (k : R) ^ m := by
            push_cast
            ring

/-- Ring-rearranged form of `iterated_powerSum_identity`:
`∑ k ∈ Icc 1 n, k^(m+1) = (n + 1) * ∑ k ∈ Icc 1 n, k^m - ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, l^m`. -/
theorem powerSum_succ_eq_sub_iterated {R : Type*} [CommRing R] (m n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : R) ^ (m + 1) =
      (n + 1 : R) * (∑ k ∈ Icc 1 n, (k : R) ^ m) -
        ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : R) ^ m := by
  have h := iterated_powerSum_identity (R := R) m n
  exact eq_sub_of_add_eq h

/-- The fourth-power antiquity reduction formula:
`∑ k ∈ Icc 1 n, k^(3+1) = (n + 1) * ∑ k ∈ Icc 1 n, k^3 - ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, l^3`. -/
theorem sum_Icc_pow_four_antiquity (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ (3 + 1) =
      (n + 1 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) -
        ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 3 :=
  powerSum_succ_eq_sub_iterated 3 n

/-- General polynomial iterated-sum justification: if `∑ l ∈ Icc 1 k, l^m = p.eval k` for all
`1 ≤ k`, then summing over `k ∈ Icc 1 n` replaces each monomial `k^j` by `∑ k ∈ Icc 1 n, k^j`. -/
theorem sum_Icc_eval_poly {R : Type*} [CommSemiring R] (p : R[X]) (m n : ℕ)
    (hp : ∀ k : ℕ, 1 ≤ k → ∑ l ∈ Icc 1 k, (l : R) ^ m = p.eval (k : R)) :
    ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : R) ^ m =
      ∑ j ∈ range (p.natDegree + 1), p.coeff j * ∑ k ∈ Icc 1 n, (k : R) ^ j := by
  have hcongr :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : R) ^ m =
        ∑ k ∈ Icc 1 n, ∑ j ∈ range (p.natDegree + 1), p.coeff j * (k : R) ^ j := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hp k (mem_Icc.mp hk).1, Polynomial.eval_eq_sum_range]
  rw [hcongr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-! ### Pascal-triangle recurrence coefficients -/

/-- The `i`-th Pascal-triangle coefficient `Nat.choose (m + 1) (2 * i + 1)` in the `m`-th odd
Faulhaber recurrence (multiplying `O_{2(m - i) + 1}`). -/
def oddCoeff (m i : ℕ) : ℕ :=
  (m + 1).choose (2 * i + 1)

theorem oddCoeff_def (m i : ℕ) : oddCoeff m i = (m + 1).choose (2 * i + 1) := by
  rw [oddCoeff]

@[simp]
theorem oddCoeff_zero (m : ℕ) : oddCoeff m 0 = m + 1 := by
  simp [oddCoeff]

/-- The `i`-th Pascal-triangle coefficient
`Nat.choose (m + 1) (2 * i + 1) + Nat.choose m (2 * i + 1)` in the `m`-th even Faulhaber
recurrence (multiplying `E_{2(m - i)}`). -/
def evenCoeff (m i : ℕ) : ℕ :=
  (m + 1).choose (2 * i + 1) + m.choose (2 * i + 1)

theorem evenCoeff_def (m i : ℕ) :
    evenCoeff m i = (m + 1).choose (2 * i + 1) + m.choose (2 * i + 1) := by
  rw [evenCoeff]

@[simp]
theorem evenCoeff_zero (m : ℕ) : evenCoeff m 0 = 2 * m + 1 := by
  simp only [evenCoeff, mul_zero, zero_add, Nat.choose_one_right]
  omega

theorem evenCoeff_eq_add_oddCoeff {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    evenCoeff m i = oddCoeff m i + oddCoeff (m - 1) i := by
  simp only [evenCoeff, oddCoeff, Nat.sub_add_cancel hm]

/-- The coefficient of `O_{2k + 1}` in the `m`-th odd Faulhaber relation, indexed by `k`. -/
def oddRowCoeff (m k : ℕ) : ℕ :=
  if k ≤ m then (m + 1).choose (2 * (m - k) + 1) else 0

theorem oddRowCoeff_def (m k : ℕ) :
    oddRowCoeff m k = if k ≤ m then (m + 1).choose (2 * (m - k) + 1) else 0 := by
  rw [oddRowCoeff]

@[simp]
theorem oddRowCoeff_self (m : ℕ) : oddRowCoeff m m = m + 1 := by
  simp [oddRowCoeff]

theorem oddRowCoeff_of_le {m k : ℕ} (hk : k ≤ m) :
    oddRowCoeff m k = oddCoeff m (m - k) := by
  simp [oddRowCoeff, oddCoeff, hk]

theorem oddRowCoeff_eq_zero_of_lt {m k : ℕ} (hk : 2 * k < m) : oddRowCoeff m k = 0 := by
  rw [oddRowCoeff_def]
  split_ifs with h
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- The coefficient of `E_{2k}` in the `m`-th even Faulhaber relation, indexed by `k`. -/
def evenRowCoeff (m k : ℕ) : ℕ :=
  if k ≤ m then (m + 1).choose (2 * (m - k) + 1) + m.choose (2 * (m - k) + 1) else 0

theorem evenRowCoeff_def (m k : ℕ) :
    evenRowCoeff m k =
      if k ≤ m then (m + 1).choose (2 * (m - k) + 1) + m.choose (2 * (m - k) + 1) else 0 := by
  rw [evenRowCoeff]

@[simp]
theorem evenRowCoeff_self (m : ℕ) : evenRowCoeff m m = 2 * m + 1 := by
  simp only [evenRowCoeff, le_refl, ↓reduceIte, Nat.sub_self, mul_zero, zero_add,
    Nat.choose_one_right]
  omega

theorem evenRowCoeff_of_le {m k : ℕ} (hk : k ≤ m) :
    evenRowCoeff m k = evenCoeff m (m - k) := by
  simp [evenRowCoeff, evenCoeff, hk]

theorem evenRowCoeff_eq_zero_of_lt {m k : ℕ} (hk : 2 * k < m) : evenRowCoeff m k = 0 := by
  rw [evenRowCoeff_def]
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  · rfl

/-- Pascal-triangle relation expressing the `m`-th even row coefficients in terms of consecutive odd
row coefficients: `evenRowCoeff m k = oddRowCoeff (m - 1) (k - 1) + oddRowCoeff m k` for all
`2 ≤ m` and `1 ≤ k ≤ m`. -/
theorem evenRowCoeff_eq_add_oddRowCoeff {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    evenRowCoeff m k = oddRowCoeff (m - 1) (k - 1) + oddRowCoeff m k := by
  have hk' : k - 1 ≤ m - 1 := by omega
  have hsub : m - 1 - (k - 1) = m - k := by omega
  have hm1 : m - 1 + 1 = m := by omega
  simp only [evenRowCoeff, oddRowCoeff, hkm, hk', ↓reduceIte, hsub, hm1]
  omega

/-! ### Recursive definitions of the Faulhaber polynomials `O_{2m+1}` and `E_{2m}` -/

/-- The odd Faulhaber polynomial `O_{2m + 1} ∈ ℚ[X]` (for `m ≥ 1`, with `oddFaulhaberPoly 0 = 0`),
defined recursively via the Pascal-triangle recurrence so that
`∑ k ∈ Icc 1 n, k ^ (2 * m + 1) = (oddFaulhaberPoly m).eval (tri n) * ∑ k ∈ Icc 1 n, k ^ 3`. -/
noncomputable def oddFaulhaberPoly : ℕ → ℚ[X]
  | 0 => 0
  | m + 1 =>
    C (((m + 2 : ℕ) : ℚ)⁻¹) *
      (C ((2 : ℚ) ^ (m + 1)) * X ^ m -
        ∑ i ∈ (Icc 1 ((m + 1) / 2)).attach,
          C ((oddCoeff (m + 1) i.1 : ℕ) : ℚ) * oddFaulhaberPoly (m + 1 - i.1))
termination_by m => m
decreasing_by
  have hi := (mem_Icc.mp i.2).1
  omega

/-- The even Faulhaber polynomial `E_{2m} ∈ ℚ[X]` (for `m ≥ 1`, with `evenFaulhaberPoly 0 = 0`),
defined recursively via the Pascal-triangle recurrence so that
`∑ k ∈ Icc 1 n, k ^ (2 * m) = (evenFaulhaberPoly m).eval (tri n) * ∑ k ∈ Icc 1 n, k ^ 2`. -/
noncomputable def evenFaulhaberPoly : ℕ → ℚ[X]
  | 0 => 0
  | m + 1 =>
    C (((2 * (m + 1) + 1 : ℕ) : ℚ)⁻¹) *
      (C (3 * (2 : ℚ) ^ m) * X ^ m -
        ∑ i ∈ (Icc 1 ((m + 1) / 2)).attach,
          C ((evenCoeff (m + 1) i.1 : ℕ) : ℚ) * evenFaulhaberPoly (m + 1 - i.1))
termination_by m => m
decreasing_by
  have hi := (mem_Icc.mp i.2).1
  omega

@[simp]
theorem oddFaulhaberPoly_zero : oddFaulhaberPoly 0 = 0 := by
  rw [oddFaulhaberPoly]

@[simp]
theorem evenFaulhaberPoly_zero : evenFaulhaberPoly 0 = 0 := by
  rw [evenFaulhaberPoly]

/-- Unfolded recurrence equation for `oddFaulhaberPoly m` (`1 ≤ m`). -/
theorem oddFaulhaberPoly_rec {m : ℕ} (hm : 1 ≤ m) :
    oddFaulhaberPoly m =
      C (((m + 1 : ℕ) : ℚ)⁻¹) *
        (C ((2 : ℚ) ^ m) * X ^ (m - 1) -
          ∑ i ∈ Icc 1 (m / 2),
            C ((oddCoeff m i : ℕ) : ℚ) * oddFaulhaberPoly (m - i)) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [oddFaulhaberPoly]
    have hsum :
        (∑ i ∈ (Icc 1 ((k + 1) / 2)).attach,
            C ((oddCoeff (k + 1) i.1 : ℕ) : ℚ) * oddFaulhaberPoly (k + 1 - i.1)) =
          ∑ i ∈ Icc 1 ((k + 1) / 2),
            C ((oddCoeff (k + 1) i : ℕ) : ℚ) * oddFaulhaberPoly (k + 1 - i) :=
      Finset.sum_attach (Icc 1 ((k + 1) / 2))
        (fun i => C ((oddCoeff (k + 1) i : ℕ) : ℚ) * oddFaulhaberPoly (k + 1 - i))
    rw [hsum]
    simp only [Nat.add_sub_cancel]

/-- Unfolded recurrence equation for `evenFaulhaberPoly m` (`1 ≤ m`). -/
theorem evenFaulhaberPoly_rec {m : ℕ} (hm : 1 ≤ m) :
    evenFaulhaberPoly m =
      C (((2 * m + 1 : ℕ) : ℚ)⁻¹) *
        (C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) -
          ∑ i ∈ Icc 1 (m / 2),
            C ((evenCoeff m i : ℕ) : ℚ) * evenFaulhaberPoly (m - i)) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [evenFaulhaberPoly]
    have hsum :
        (∑ i ∈ (Icc 1 ((k + 1) / 2)).attach,
            C ((evenCoeff (k + 1) i.1 : ℕ) : ℚ) * evenFaulhaberPoly (k + 1 - i.1)) =
          ∑ i ∈ Icc 1 ((k + 1) / 2),
            C ((evenCoeff (k + 1) i : ℕ) : ℚ) * evenFaulhaberPoly (k + 1 - i) :=
      Finset.sum_attach (Icc 1 ((k + 1) / 2))
        (fun i => C ((evenCoeff (k + 1) i : ℕ) : ℚ) * evenFaulhaberPoly (k + 1 - i))
    rw [hsum]
    simp only [Nat.add_sub_cancel]

@[simp]
theorem oddFaulhaberPoly_one : oddFaulhaberPoly 1 = 1 := by
  rw [oddFaulhaberPoly_rec (by decide)]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, pow_one, tsub_self, pow_zero, mul_one, Nat.reduceDiv,
    show Icc 1 0 = ∅ from rfl, sum_empty, sub_zero, ← C_mul]
  norm_num

@[simp]
theorem evenFaulhaberPoly_one : evenFaulhaberPoly 1 = 1 := by
  rw [evenFaulhaberPoly_rec (by decide)]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, tsub_self, pow_zero, mul_one,
    Nat.reduceDiv, show Icc 1 0 = ∅ from rfl, sum_empty, sub_zero, ← C_mul]
  norm_num

/-- Cleared-denominator recurrence for `oddFaulhaberPoly m` (`1 ≤ m`). -/
theorem mul_oddFaulhaberPoly_rec {m : ℕ} (hm : 1 ≤ m) :
    C ((m + 1 : ℕ) : ℚ) * oddFaulhaberPoly m =
      C ((2 : ℚ) ^ m) * X ^ (m - 1) -
        ∑ i ∈ Icc 1 (m / 2), C ((oddCoeff m i : ℕ) : ℚ) * oddFaulhaberPoly (m - i) := by
  rw [oddFaulhaberPoly_rec hm, ← mul_assoc, ← C_mul]
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, map_one, one_mul]

/-- Cleared-denominator recurrence for `evenFaulhaberPoly m` (`1 ≤ m`). -/
theorem mul_evenFaulhaberPoly_rec {m : ℕ} (hm : 1 ≤ m) :
    C ((2 * m + 1 : ℕ) : ℚ) * evenFaulhaberPoly m =
      C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) -
        ∑ i ∈ Icc 1 (m / 2), C ((evenCoeff m i : ℕ) : ℚ) * evenFaulhaberPoly (m - i) := by
  rw [evenFaulhaberPoly_rec hm, ← mul_assoc, ← C_mul]
  have hne : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, map_one, one_mul]

/-- Evaluation form of `mul_oddFaulhaberPoly_rec`. -/
theorem eval_oddFaulhaberPoly_rec {m : ℕ} (hm : 1 ≤ m) (x : ℚ) :
    ((m + 1 : ℕ) : ℚ) * (oddFaulhaberPoly m).eval x =
      (2 : ℚ) ^ m * x ^ (m - 1) -
        ∑ i ∈ Icc 1 (m / 2), ((oddCoeff m i : ℕ) : ℚ) * (oddFaulhaberPoly (m - i)).eval x := by
  have h := congr_arg (Polynomial.eval x) (mul_oddFaulhaberPoly_rec hm)
  simpa [Polynomial.eval_finsetSum] using h

/-- Evaluation form of `mul_evenFaulhaberPoly_rec`. -/
theorem eval_evenFaulhaberPoly_rec {m : ℕ} (hm : 1 ≤ m) (x : ℚ) :
    ((2 * m + 1 : ℕ) : ℚ) * (evenFaulhaberPoly m).eval x =
      3 * (2 : ℚ) ^ (m - 1) * x ^ (m - 1) -
        ∑ i ∈ Icc 1 (m / 2), ((evenCoeff m i : ℕ) : ℚ) * (evenFaulhaberPoly (m - i)).eval x := by
  have h := congr_arg (Polynomial.eval x) (mul_evenFaulhaberPoly_rec hm)
  simpa [Polynomial.eval_finsetSum] using h

end Papers.arxiv_1608_04006
