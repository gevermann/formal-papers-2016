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

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_1608_04006.Basic
public import Papers.arxiv_1608_04006.GeneralFaulhaber

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix Exercises and Discrepancy Witnesses

Complete formalization under standard Lean axioms of the Appendix A.2 and Appendix A.3 exercises
and compiling counterexamples for the two minor typographical discrepancies in *Induction and
Analogy in a Problem of Finite Sums* (`arXiv:1608.04006v2`).

## Main declarations

- `prime_two_mul_add_one_dvd_sum_sq`, `not_prime_two_mul_add_one_dvd_sum_sq_at_one`,
  `not_prime_two_mul_add_one_dvd_sum_sq_all`, `dvd_sum_sq_examples`: complete resolution of the
  divisibility exercise for `p = 2 * m + 1` dividing `∑ k ∈ Icc 1 m, k ^ 2`.
- `o11_alternating_sum_invariant`, `o11WrongCandidate`, `o11WrongCandidate_eval_one`,
  `o11WrongCandidate_ne_true`, `o11WrongCandidate_eq_candidate`: the `O_{11}` alternating-sum
  invariance and wrong-choice polynomial.
- `sum_alt_oddFinalCoeff`, `sum_alt_evenFinalCoeff`, `candidate_odd_eval_one`,
  `candidate_even_eval_one`, `candidate_odd_alternating_sum`, `candidate_even_alternating_sum`,
  `candidate_odd_structure`, `candidate_odd_exists_basis`, `candidate_even_structure`,
  `candidate_even_exists_basis`: general alternating-sum invariance and basis-expansion existence
  for all `O_{2m+1}` and `E_{2m}` candidate families.
- `erratum_sec15_sign_counterexample`, `sec15_sign_repaired`,
  `erratum_sec18_binom_counterexample`, `sec18_binom_repaired`: counterexamples and repaired
  identities for the two minor source discrepancies.

## Source correspondence

- `main.tex` Appendix A.2: `prime_two_mul_add_one_dvd_sum_sq`,
  `not_prime_two_mul_add_one_dvd_sum_sq_at_one`, `not_prime_two_mul_add_one_dvd_sum_sq_all`,
  `dvd_sum_sq_examples`.
- `main.tex` Appendix A.3, Eqs. (81)–(84): `o11_alternating_sum_invariant`, `o11WrongCandidate`,
  `o11WrongCandidate_eval_one`, `o11WrongCandidate_ne_true`, `o11WrongCandidate_eq_candidate`,
  `sum_alt_oddFinalCoeff`, `sum_alt_evenFinalCoeff`, `candidate_odd_alternating_sum`,
  `candidate_even_alternating_sum`, `candidate_odd_structure`, `candidate_odd_exists_basis`,
  `candidate_even_structure`, `candidate_even_exists_basis`.
- `main.tex` Section 15.2 (line 1864) and Section 18 (line 2163):
  `erratum_sec15_sign_counterexample`, `sec15_sign_repaired`,
  `erratum_sec18_binom_counterexample`, `sec18_binom_repaired`.

## Formalization notes

Two minor typographical discrepancies in `arXiv:1608.04006v2` are witnessed by compiling
counterexamples and proved repaired statements in this module: the reversed difference sign in the
Section 15.2 item 2 parity remark (`main.tex` line 1864) and two inline binomial values in
Section 18 (`main.tex` line 2163). See `README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_1608_04006

open Finset Polynomial

/-! ### Divisibility of sums of squares by odd primes -/

private theorem six_mul_sum_Icc_sq (m : ℕ) :
    6 * ∑ k ∈ Icc 1 m, k ^ 2 = m * (m + 1) * (2 * m + 1) := by
  have hq : ((6 * ∑ k ∈ Icc 1 m, k ^ 2 : ℕ) : ℚ) =
      ((m * (m + 1) * (2 * m + 1) : ℕ) : ℚ) := by
    push_cast
    rw [sum_Icc_sq_eq, tri_def]
    ring
  exact_mod_cast hq

/-- Every prime of the form `p = 2 * m + 1` with `2 ≤ m` (i.e. `p > 3`) divides
`∑ k ∈ Icc 1 m, k ^ 2`. -/
theorem prime_two_mul_add_one_dvd_sum_sq {m : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime (2 * m + 1)) :
    (2 * m + 1) ∣ ∑ k ∈ Icc 1 m, k ^ 2 := by
  have hnotdvd : ¬ (2 * m + 1 ∣ 6) := by
    intro hdvd
    have hle : 2 * m + 1 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hm2 : m = 2 := by omega
    subst hm2
    norm_num at hdvd
  have hcop : Nat.Coprime (2 * m + 1) 6 := hp.coprime_iff_not_dvd.mpr hnotdvd
  refine hcop.dvd_of_dvd_mul_left ⟨m * (m + 1), ?_⟩
  rw [six_mul_sum_Icc_sq]
  ring

/-- At `m = 1`, `2 * 1 + 1 = 3` is prime yet does not divide `∑ k ∈ Icc 1 1, k ^ 2 = 1`. -/
theorem not_prime_two_mul_add_one_dvd_sum_sq_at_one :
    Nat.Prime (2 * 1 + 1) ∧ ¬ ((2 * 1 + 1) ∣ ∑ k ∈ Icc 1 1, k ^ 2) := by
  refine ⟨by decide, ?_⟩
  simp

/-- The unrestricted divisibility claim for all `1 ≤ m` with `2 * m + 1` prime is false because of
the single counterexample `m = 1`, `p = 3`. -/
theorem not_prime_two_mul_add_one_dvd_sum_sq_all :
    ¬ (∀ m : ℕ, 1 ≤ m → Nat.Prime (2 * m + 1) → (2 * m + 1) ∣ ∑ k ∈ Icc 1 m, k ^ 2) := by
  intro h
  exact not_prime_two_mul_add_one_dvd_sum_sq_at_one.2
    (h 1 le_rfl not_prime_two_mul_add_one_dvd_sum_sq_at_one.1)

/-- Concrete divisibility checks for small sums of squares (`m = 2, 3, 4, 5`). -/
theorem dvd_sum_sq_examples :
    (5 ∣ ∑ k ∈ Icc 1 2, k ^ 2) ∧ (7 ∣ ∑ k ∈ Icc 1 3, k ^ 2) ∧
      (3 ∣ ∑ k ∈ Icc 1 4, k ^ 2) ∧ (11 ∣ ∑ k ∈ Icc 1 5, k ^ 2) := by
  decide

/-! ### Alternating-sum invariance for `O_{11}` and wrong-choice candidate -/

/-- For any rational parameters `o5, o7, o9` summing to `26`, the linear system defining the basis
coefficients `b2, b3, b4` forces `32 - b2 + b3 - b4 = 6`. -/
theorem o11_alternating_sum_invariant {o5 o7 o9 b2 b3 b4 : ℚ}
    (hsum : o5 + o7 + o9 = 26)
    (hb2 : -b2 + o9 * (32 / 10) = 0)
    (hb3 : b3 - o9 * (40 / 10) + o7 * (6 / 3) = 0)
    (hb4 : -b4 + o9 * (18 / 10) - o7 * (3 / 3) + o5 = 0) :
    32 - b2 + b3 - b4 = 6 := by
  linarith

/-- Wrong candidate polynomial for `O_{11}` in Appendix A.3 Eq. (84), arising from the incorrect
row-sum choice `o5 = 24, o7 = 1, o9 = 1`, yielding `b2 = 16 / 5, b3 = 2, b4 = 124 / 5`. -/
noncomputable def o11WrongCandidate : ℚ[X] :=
  C (1 / 6 : ℚ) *
    (C 32 * X ^ 4 - C (16 / 5 : ℚ) * X ^ 3 + C 2 * X ^ 2 -
      C (124 / 5 : ℚ) * oddFaulhaberPoly 2)

theorem o11WrongCandidate_def :
    o11WrongCandidate =
      C (1 / 6 : ℚ) *
        (C 32 * X ^ 4 - C (16 / 5 : ℚ) * X ^ 3 + C 2 * X ^ 2 -
          C (124 / 5 : ℚ) * oddFaulhaberPoly 2) := by
  rw [o11WrongCandidate]

/-- Despite coming from incorrect coefficients, `o11WrongCandidate` still evaluates to `1` at
`1`. -/
theorem o11WrongCandidate_eval_one : o11WrongCandidate.eval 1 = 1 := by
  rw [o11WrongCandidate_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, oddFaulhaberPoly_eval_one (by decide : 1 ≤ 2)]
  norm_num

/-- The candidate polynomial `o11WrongCandidate` differs from the true Faulhaber polynomial
`oddFaulhaberPoly 5`, as witnessed by evaluating both at `tri 2 = 3`. -/
theorem o11WrongCandidate_ne_true : o11WrongCandidate ≠ oddFaulhaberPoly 5 := by
  intro h
  have htri : tri 2 = 3 := by rw [tri_def]; norm_num
  have h2 := sum_Icc_pow_odd (m := 2) (by decide) 2
  have h5 := sum_Icc_pow_odd (m := 5) (by decide) 2
  have hIcc : Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, htri] at h2 h5
  norm_num at h2 h5
  have hev := congr_arg (Polynomial.eval 3) h
  rw [o11WrongCandidate_def] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hev
  linarith

private theorem oddFaulhaberPoly_three_aux :
    oddFaulhaberPoly 3 = C 2 * X ^ 2 - oddFaulhaberPoly 2 := by
  have h := mul_oddFaulhaberPoly_rec (m := 3) (by decide)
  have hc : oddCoeff 3 1 = 4 := by rw [oddCoeff_def]; decide
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Icc_self, sum_singleton, hc,
    Nat.cast_ofNat] at h
  have hmul := congr_arg (C (1 / 4 : ℚ) * ·) h
  rw [← mul_assoc, ← C_mul, mul_sub, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul] at hmul
  norm_num at hmul
  exact hmul

private theorem oddFaulhaberPoly_four_aux :
    oddFaulhaberPoly 4 = C (16 / 5 : ℚ) * X ^ 3 - C 4 * X ^ 2 + C (9 / 5 : ℚ) *
      oddFaulhaberPoly 2 := by
  have h := mul_oddFaulhaberPoly_rec (m := 4) (by decide)
  have hIcc : Icc (1 : ℕ) (4 / 2) = {1, 2} := by decide
  have hc1 : oddCoeff 4 1 = 10 := by rw [oddCoeff_def]; decide
  have hc2 : oddCoeff 4 2 = 1 := by rw [oddCoeff_def]; decide
  rw [hIcc, sum_pair (by decide : (1 : ℕ) ≠ 2), hc1, hc2] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_one, one_mul,
    oddFaulhaberPoly_three_aux] at h
  have hmul := congr_arg (C (1 / 5 : ℚ) * ·) h
  have h16 : (C (1 / 5 : ℚ) : ℚ[X]) * C ((2 : ℚ) ^ 4) = C (16 / 5 : ℚ) := by
    rw [← C_mul]; norm_num
  have h20 : (C (1 / 5 : ℚ) : ℚ[X]) * (C 10 * C 2) = C 4 := by
    rw [← C_mul, ← C_mul]; norm_num
  have h9 : (C (1 / 5 : ℚ) : ℚ[X]) * (C 10 - 1) = C (9 / 5 : ℚ) := by
    rw [← map_one C, ← C_sub, ← C_mul]; norm_num
  rw [← mul_assoc, ← C_mul] at hmul
  have h5 : (1 / 5 : ℚ) * 5 = 1 := by norm_num
  rw [h5, map_one, one_mul] at hmul
  rw [hmul]
  calc
    C (1 / 5 : ℚ) * (C ((2 : ℚ) ^ 4) * X ^ 3 -
        (C 10 * (C 2 * X ^ 2 - oddFaulhaberPoly 2) + oddFaulhaberPoly 2))
        = (C (1 / 5 : ℚ) * C ((2 : ℚ) ^ 4)) * X ^ 3 -
            (C (1 / 5 : ℚ) * (C 10 * C 2)) * X ^ 2 +
            (C (1 / 5 : ℚ) * (C 10 - 1)) * oddFaulhaberPoly 2 := by ring
    _ = C (16 / 5 : ℚ) * X ^ 3 - C 4 * X ^ 2 + C (9 / 5 : ℚ) * oddFaulhaberPoly 2 := by
          rw [h16, h20, h9]

/-- The polynomial `o11WrongCandidate` is the exact candidate determined by the row-sum choice
`o5 = 24, o7 = 1, o9 = 1`. -/
theorem o11WrongCandidate_eq_candidate :
    C ((5 + 1 : ℕ) : ℚ) * o11WrongCandidate =
      C ((2 : ℚ) ^ 5) * X ^ (5 - 1) -
        ∑ r ∈ Icc 2 (5 - 1), C (if r = 2 then (24 : ℚ) else 1) * oddFaulhaberPoly r := by
  rw [o11WrongCandidate_def, ← mul_assoc, ← C_mul]
  have h6 : (((5 + 1 : ℕ) : ℚ) * (1 / 6 : ℚ)) = 1 := by norm_num
  rw [h6, map_one, one_mul]
  have hIcc : Icc 2 (5 - 1) = {2, 3, 4} := by decide
  rw [hIcc, sum_insert (by decide), sum_pair (by decide : (3 : ℕ) ≠ 4)]
  simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide, map_one, one_mul,
    oddFaulhaberPoly_three_aux, oddFaulhaberPoly_four_aux]
  have h32 : ((2 : ℚ) ^ 5) = 32 := by norm_num
  have h2 : (C 4 : ℚ[X]) - C 2 = C 2 := by rw [← C_sub]; norm_num
  have h124 : (C 24 : ℚ[X]) - 1 + C (9 / 5 : ℚ) = C (124 / 5 : ℚ) := by
    rw [← map_one C, ← C_sub, ← C_add]; norm_num
  rw [h32]
  conv_lhs => rw [← h2, ← h124]
  ring

/-! ### General alternating-sum invariance and candidate basis expansion -/

private theorem sum_alt_of_basis_expansion {m : ℕ} (hm : 2 ≤ m) {p : ℚ[X]} {s c₀ α : ℚ}
    (hc₀ : c₀ * (α - 1) = 1) (hp1 : p.eval 1 = 1) {b : ℕ → ℚ}
    (hbasis : C s * p =
      (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * b j) * X ^ (m - 1 - j)) +
        C ((-1 : ℚ) ^ (m - 2) * b (m - 2)) * (C c₀ * (C α * X - 1))) :
    ∑ j ∈ range (m - 1), (-1 : ℚ) ^ j * b j = s := by
  have hev := congr_arg (Polynomial.eval 1) hbasis
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, one_pow, mul_one, hp1] at hev
  rw [hc₀, mul_one] at hev
  rw [show m - 1 = (m - 2) + 1 by omega, Finset.sum_range_succ, ← hev]

/-- The alternating sum of the canonical basis coefficients of `(m + 1) * oddFaulhaberPoly m`
equals `m + 1` for all `2 ≤ m`. -/
theorem sum_alt_oddFinalCoeff {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ range (m - 1), (-1 : ℚ) ^ j * oddFinalCoeff m j = (m + 1 : ℚ) := by
  have h := sum_alt_of_basis_expansion hm (by norm_num : (1 / 3 : ℚ) * (4 - 1) = 1)
    (oddFaulhaberPoly_eval_one (by omega : 1 ≤ m)) (mul_oddFaulhaberPoly_basis_expansion hm)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- The alternating sum of the canonical basis coefficients of `(2 * m + 1) * evenFaulhaberPoly m`
equals `2 * m + 1` for all `2 ≤ m`. -/
theorem sum_alt_evenFinalCoeff {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ range (m - 1), (-1 : ℚ) ^ j * evenFinalCoeff m j = (2 * m + 1 : ℚ) := by
  have h := sum_alt_of_basis_expansion hm (by norm_num : (1 / 5 : ℚ) * (6 - 1) = 1)
    (evenFaulhaberPoly_eval_one (by omega : 1 ≤ m)) (mul_evenFaulhaberPoly_basis_expansion hm)
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- Any odd candidate polynomial `P` defined from coefficients `c` over `Icc 1 (m - 1)` (`1 ≤ m`)
satisfying the row-sum condition automatically satisfies `P.eval 1 = 1`. -/
theorem candidate_odd_eval_one {m : ℕ} (hm : 1 ≤ m) (c : ℕ → ℚ)
    (hsum : (∑ r ∈ Icc 1 (m - 1), c r) + (m + 1 : ℚ) = (2 : ℚ) ^ m) (P : ℚ[X])
    (hP : C ((m + 1 : ℕ) : ℚ) * P =
      C ((2 : ℚ) ^ m) * X ^ (m - 1) - ∑ r ∈ Icc 1 (m - 1), C (c r) * oddFaulhaberPoly r) :
    P.eval 1 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsum hP
  have hev := congr_arg (Polynomial.eval 1) hP
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at hev
  have hcongr :
      ∑ r ∈ Icc 1 k, c r * (oddFaulhaberPoly r).eval 1 = ∑ r ∈ Icc 1 k, c r :=
    Finset.sum_congr rfl fun r hr => by
      rw [oddFaulhaberPoly_eval_one (mem_Icc.mp hr).1, mul_one]
  rw [hcongr] at hev
  refine mul_left_cancel₀ (by positivity : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0) ?_
  rw [hev, mul_one]
  push_cast at hsum ⊢
  linarith

/-- Any even candidate polynomial `Q` defined from coefficients `d` over `Icc 1 (m - 1)` (`1 ≤ m`)
satisfying the row-sum condition automatically satisfies `Q.eval 1 = 1`. -/
theorem candidate_even_eval_one {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℚ)
    (hsum : (∑ r ∈ Icc 1 (m - 1), d r) + (2 * m + 1 : ℚ) = 3 * (2 : ℚ) ^ (m - 1)) (Q : ℚ[X])
    (hQ : C ((2 * m + 1 : ℕ) : ℚ) * Q =
      C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) -
        ∑ r ∈ Icc 1 (m - 1), C (d r) * evenFaulhaberPoly r) :
    Q.eval 1 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsum hQ
  have hev := congr_arg (Polynomial.eval 1) hQ
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at hev
  have hcongr :
      ∑ r ∈ Icc 1 k, d r * (evenFaulhaberPoly r).eval 1 = ∑ r ∈ Icc 1 k, d r :=
    Finset.sum_congr rfl fun r hr => by
      rw [evenFaulhaberPoly_eval_one (mem_Icc.mp hr).1, mul_one]
  rw [hcongr] at hev
  refine mul_left_cancel₀ (by positivity : ((2 * (k + 1) + 1 : ℕ) : ℚ) ≠ 0) ?_
  rw [hev, mul_one]
  push_cast at hsum ⊢
  linarith

/-- General alternating-sum invariance for odd candidate polynomials: for any `2 ≤ m` and any
coefficients `c` over `Icc 1 (m - 1)` satisfying the row-sum condition, the basis coefficients `b`
of the resulting candidate `P` satisfy `∑ j ∈ range (m - 1), (-1) ^ j * b j = m + 1`. -/
theorem candidate_odd_alternating_sum {m : ℕ} (hm : 2 ≤ m) (c : ℕ → ℚ)
    (hsum : (∑ r ∈ Icc 1 (m - 1), c r) + (m + 1 : ℚ) = (2 : ℚ) ^ m) (P : ℚ[X])
    (hP : C ((m + 1 : ℕ) : ℚ) * P =
      C ((2 : ℚ) ^ m) * X ^ (m - 1) - ∑ r ∈ Icc 1 (m - 1), C (c r) * oddFaulhaberPoly r)
    (b : ℕ → ℚ)
    (hbasis : C ((m + 1 : ℕ) : ℚ) * P =
      (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * b j) * X ^ (m - 1 - j)) +
        C ((-1 : ℚ) ^ (m - 2) * b (m - 2)) * (C (1 / 3 : ℚ) * (C 4 * X - 1))) :
    ∑ j ∈ range (m - 1), (-1 : ℚ) ^ j * b j = (m + 1 : ℚ) := by
  have h := sum_alt_of_basis_expansion hm (by norm_num : (1 / 3 : ℚ) * (4 - 1) = 1)
    (candidate_odd_eval_one (by omega) c hsum P hP) hbasis
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- General alternating-sum invariance for even candidate polynomials: for any `2 ≤ m` and any
coefficients `d` over `Icc 1 (m - 1)` satisfying the row-sum condition, the basis coefficients `a`
of the resulting candidate `Q` satisfy `∑ j ∈ range (m - 1), (-1) ^ j * a j = 2 * m + 1`. -/
theorem candidate_even_alternating_sum {m : ℕ} (hm : 2 ≤ m) (d : ℕ → ℚ)
    (hsum : (∑ r ∈ Icc 1 (m - 1), d r) + (2 * m + 1 : ℚ) = 3 * (2 : ℚ) ^ (m - 1)) (Q : ℚ[X])
    (hQ : C ((2 * m + 1 : ℕ) : ℚ) * Q =
      C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) -
        ∑ r ∈ Icc 1 (m - 1), C (d r) * evenFaulhaberPoly r)
    (a : ℕ → ℚ)
    (hbasis : C ((2 * m + 1 : ℕ) : ℚ) * Q =
      (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * a j) * X ^ (m - 1 - j)) +
        C ((-1 : ℚ) ^ (m - 2) * a (m - 2)) * (C (1 / 5 : ℚ) * (C 6 * X - 1))) :
    ∑ j ∈ range (m - 1), (-1 : ℚ) ^ j * a j = (2 * m + 1 : ℚ) := by
  have h := sum_alt_of_basis_expansion hm (by norm_num : (1 / 5 : ℚ) * (6 - 1) = 1)
    (candidate_even_eval_one (by omega) d hsum Q hQ) hbasis
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

private theorem candidate_structure_aux {m : ℕ} (hm : 3 ≤ m) {F : ℕ → ℚ[X]} {s L α : ℚ}
    (hs : s ≠ 0) (hdegF : ∀ r, 2 ≤ r → (F r).natDegree ≤ r - 1)
    (hc1F : ∀ r, 2 ≤ r → (F r).coeff 1 = -α * (F r).coeff 0) (c : ℕ → ℚ) {P : ℚ[X]}
    (hP : C s * P = C L * X ^ (m - 1) - ∑ r ∈ Icc 2 (m - 1), C (c r) * F r) :
    P.natDegree ≤ m - 1 ∧ P.coeff 1 = -α * P.coeff 0 := by
  constructor
  · have hmul : P = C s⁻¹ * (C s * P) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, map_one, one_mul]
    rw [hmul, hP]
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_sub_le _ _) (max_le ?_ ?_))
    · exact le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le _)
    · refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
      have hr' := mem_Icc.mp hr
      exact le_trans (natDegree_C_mul_le _ _) (le_trans (hdegF r hr'.1) (by omega))
  · have h0 := congr_arg (fun p => p.coeff 0) hP
    have h1 := congr_arg (fun p => p.coeff 1) hP
    simp only [coeff_C_mul, coeff_sub, coeff_X_pow, finsetSum_coeff] at h0 h1
    rw [ite_eq_right_iff.mpr (by omega), mul_zero, zero_sub] at h0
    rw [ite_eq_right_iff.mpr (by omega), mul_zero, zero_sub] at h1
    have hsum :
        ∑ r ∈ Icc 2 (m - 1), c r * (F r).coeff 1 =
          -α * ∑ r ∈ Icc 2 (m - 1), c r * (F r).coeff 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hc1F r (mem_Icc.mp hr).1]
      ring
    rw [hsum] at h1
    refine mul_left_cancel₀ hs ?_
    rw [h1, show s * (-α * P.coeff 0) = -α * (s * P.coeff 0) by ring, h0]
    ring

private theorem exists_basis_expansion_aux {m : ℕ} (hm : 2 ≤ m) {p : ℚ[X]} {s c₀ α : ℚ}
    (hc₀ : (α - 1) * c₀ = 1) (hdeg : p.natDegree ≤ m - 1) (hc1 : p.coeff 1 = -α * p.coeff 0) :
    ∃ b : ℕ → ℚ,
      C s * p =
        (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * b j) * X ^ (m - 1 - j)) +
          C ((-1 : ℚ) ^ (m - 2) * b (m - 2)) * (C c₀ * (C α * X - 1)) := by
  have hsq : ∀ (j : ℕ) (x : ℚ), (-1 : ℚ) ^ j * ((-1 : ℚ) ^ j * x) = x := fun j x => by
    rw [← mul_assoc, ← pow_add, show j + j = 2 * j by omega, Even.neg_one_pow ⟨j, by omega⟩,
      one_mul]
  refine ⟨fun j =>
    if j < m - 2 then (-1 : ℚ) ^ j * (s * p.coeff (m - 1 - j))
    else (-1 : ℚ) ^ (m - 2) * (-(α - 1) * (s * p.coeff 0)), ?_⟩
  have hsum_eq :
      ∑ j ∈ range (m - 2),
          C ((-1 : ℚ) ^ j *
            (if j < m - 2 then (-1 : ℚ) ^ j * (s * p.coeff (m - 1 - j))
              else (-1 : ℚ) ^ (m - 2) * (-(α - 1) * (s * p.coeff 0)))) * X ^ (m - 1 - j) =
        ∑ j ∈ range (m - 2), C (s * p.coeff (m - 1 - j)) * X ^ (m - 1 - j) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [mem_range.mp hj, ↓reduceIte, hsq]
  rw [hsum_eq]
  simp only [lt_irrefl, ↓reduceIte, hsq]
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
    rw [show -(α - 1) * (s * p.coeff 0) * (c₀ * -1) = s * p.coeff 0 * ((α - 1) * c₀) by ring,
      hc₀, mul_one]
  · have hsum :
        ∑ j ∈ range (m - 2),
            s * p.coeff (m - 1 - j) * (if 1 = m - 1 - j then (1 : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right_iff.mpr (by have := mem_range.mp hj; omega), mul_zero]
    rw [hsum, hc1]
    simp only [↓reduceIte, mul_one, one_ne_zero, sub_zero, zero_add]
    rw [show -(α - 1) * (s * p.coeff 0) * (c₀ * α) = s * (-α * p.coeff 0) * ((α - 1) * c₀) by
      ring, hc₀, mul_one]
  · have htail :
        α * (if 1 = d + 2 then (1 : ℚ) else 0) - (if d + 2 = 0 then (1 : ℚ) else 0) = 0 := by simp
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

/-- For every `3 ≤ m` and arbitrary coefficients `c : ℕ → ℚ`, any odd candidate polynomial `P`
satisfies `P.natDegree ≤ m - 1` and the low-degree proportionality `P.coeff 1 = -4 * P.coeff 0`.
-/
theorem candidate_odd_structure {m : ℕ} (hm : 3 ≤ m) (c : ℕ → ℚ) (P : ℚ[X])
    (hP : C ((m + 1 : ℕ) : ℚ) * P =
      C ((2 : ℚ) ^ m) * X ^ (m - 1) - ∑ r ∈ Icc 2 (m - 1), C (c r) * oddFaulhaberPoly r) :
    P.natDegree ≤ m - 1 ∧ P.coeff 1 = -4 * P.coeff 0 :=
  candidate_structure_aux hm (by positivity)
    (fun _ hr => oddFaulhaberPoly_natDegree_le (by omega))
    (fun _ hr => oddFaulhaberPoly_coeff_one_eq hr) c hP

/-- Every odd candidate polynomial `P` for `3 ≤ m` admits a basis expansion over
`{X^(m-1), …, X^2, (1/3)(4*X - 1)}`, confirming non-vacuity of `candidate_odd_alternating_sum`. -/
theorem candidate_odd_exists_basis {m : ℕ} (hm : 3 ≤ m) (c : ℕ → ℚ) (P : ℚ[X])
    (hP : C ((m + 1 : ℕ) : ℚ) * P =
      C ((2 : ℚ) ^ m) * X ^ (m - 1) - ∑ r ∈ Icc 2 (m - 1), C (c r) * oddFaulhaberPoly r) :
    ∃ b : ℕ → ℚ,
      C ((m + 1 : ℕ) : ℚ) * P =
        (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * b j) * X ^ (m - 1 - j)) +
          C ((-1 : ℚ) ^ (m - 2) * b (m - 2)) * (C (1 / 3 : ℚ) * (C 4 * X - 1)) := by
  obtain ⟨hdeg, hc1⟩ := candidate_odd_structure hm c P hP
  exact exists_basis_expansion_aux (by omega : 2 ≤ m) (by norm_num : (4 - 1 : ℚ) * (1 / 3) = 1)
    hdeg hc1

/-- For every `3 ≤ m` and arbitrary coefficients `d : ℕ → ℚ`, any even candidate polynomial `Q`
satisfies `Q.natDegree ≤ m - 1` and the low-degree proportionality `Q.coeff 1 = -6 * Q.coeff 0`.
-/
theorem candidate_even_structure {m : ℕ} (hm : 3 ≤ m) (d : ℕ → ℚ) (Q : ℚ[X])
    (hQ : C ((2 * m + 1 : ℕ) : ℚ) * Q =
      C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) -
        ∑ r ∈ Icc 2 (m - 1), C (d r) * evenFaulhaberPoly r) :
    Q.natDegree ≤ m - 1 ∧ Q.coeff 1 = -6 * Q.coeff 0 :=
  candidate_structure_aux hm (by positivity)
    (fun _ hr => evenFaulhaberPoly_natDegree_le (by omega))
    (fun _ hr => evenFaulhaberPoly_coeff_one_eq hr) d hQ

/-- Every even candidate polynomial `Q` for `3 ≤ m` admits a basis expansion over
`{X^(m-1), …, X^2, (1/5)(6*X - 1)}`, confirming non-vacuity of
`candidate_even_alternating_sum`. -/
theorem candidate_even_exists_basis {m : ℕ} (hm : 3 ≤ m) (d : ℕ → ℚ) (Q : ℚ[X])
    (hQ : C ((2 * m + 1 : ℕ) : ℚ) * Q =
      C (3 * (2 : ℚ) ^ (m - 1)) * X ^ (m - 1) -
        ∑ r ∈ Icc 2 (m - 1), C (d r) * evenFaulhaberPoly r) :
    ∃ a : ℕ → ℚ,
      C ((2 * m + 1 : ℕ) : ℚ) * Q =
        (∑ j ∈ range (m - 2), C ((-1 : ℚ) ^ j * a j) * X ^ (m - 1 - j)) +
          C ((-1 : ℚ) ^ (m - 2) * a (m - 2)) * (C (1 / 5 : ℚ) * (C 6 * X - 1)) := by
  obtain ⟨hdeg, hc1⟩ := candidate_even_structure hm d Q hQ
  exact exists_basis_expansion_aux (by omega : 2 ≤ m) (by norm_num : (6 - 1 : ℚ) * (1 / 5) = 1)
    hdeg hc1

/-! ### Counterexamples and repaired statements for source discrepancies -/

/-- Counterexample (`o7 = 6, o9 = 20, b3 = 68`) disproving the reversed-sign equivalence
`o9 * 4 - o7 * 2 = b3 ↔ 2 * (o7 - 2 * o9) = b3`. -/
theorem erratum_sec15_sign_counterexample :
    ¬ (∀ o7 o9 b3 : ℤ, o9 * 4 - o7 * 2 = b3 ↔ 2 * (o7 - 2 * o9) = b3) := by
  intro h
  have h1 := (h 6 20 68).mp (by norm_num)
  norm_num at h1

/-- Repaired algebraic equivalence with the factored difference in the correct order. -/
theorem sec15_sign_repaired (o7 o9 b3 : ℤ) :
    o9 * 4 - o7 * 2 = b3 ↔ 2 * (2 * o9 - o7) = b3 := by
  omega

/-- Counterexample witnessing that `Nat.choose 4 1 ≠ 2` and `Nat.choose 4 4 ≠ 4`. -/
theorem erratum_sec18_binom_counterexample :
    Nat.choose 4 1 ≠ 2 ∧ Nat.choose 4 4 ≠ 4 := by
  decide

/-- Repaired binomial coefficient values in row 4 of Pascal's triangle. -/
theorem sec18_binom_repaired :
    Nat.choose 4 1 = 4 ∧ Nat.choose 4 4 = 1 ∧ Nat.choose 4 3 = 4 := by
  decide

end Papers.arxiv_1608_04006
