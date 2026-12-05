module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishe Feng, "Matrices about the lattice
   paths", arXiv:1609.06976v1, https://arxiv.org/abs/1609.06976v1. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Schroder
public import Papers.arxiv_1609_06976.DelannoyPaths

import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination

/-!
# Subdiagonal HVD-Lattice Paths and Large Schröder Numbers

Formalization of Section 5 of Jishe Feng, "Matrices about the lattice paths"
(`arXiv:1609.06976v1`), proved under standard Lean axioms on `Combinatorics.subdiagDelannoyPaths`,
`Nat.trinomial`, and `Nat.largeSchroder`:

1. **Reflection principle and explicit expansions for `R(p, q)`**: reflection subtraction
   `R(p, q) = g(p, q) - g(p + 1, q - 1)`, trinomial/factorial-difference expansion, asymmetric
   binomial-difference expansion, weighted central binomial-difference expansion, and the single-sum
   ballot-trinomial formula `R(p, q) = ∑ r ≤ q, ((p - q + 1) / (p - r + 1)) * ...` for `q ≤ p`.
2. **Large Schröder numbers `S_n = R(n, n)`**: identification with `Nat.largeSchroder n`, the
   ballot-trinomial and factorial closed form, and the repaired closed form
   `S_n = 2 ^ n + ∑ r < n, (r * 2 ^ r) / ((n - r) * (n - r + 1)) * n.choose r * (n - 1).choose r`.
3. **Recurrences for `R(p, q)` and `S_n`**: three-term grid recurrence, diagonal reduction
   `S_n = R(n - 1, n - 1) + R(n, n - 1)`, column-sum recurrences, the Catalan-type convolution
   recurrence `S_n = S_{n-1} + ∑ i < n, S_i * S_{n - 1 - i}`, and the repaired linear three-term
   P-recurrence `(n + 3) * S_{n + 2} = 3 * (2 * n + 3) * S_{n + 1} - n * S_n` (equivalently
   `(n + 2) * S_{n + 1} = 3 * (2 * n + 1) * S_n - (n - 1) * S_{n - 1}` for `1 ≤ n`).

## Main declarations

- `Papers.arxiv_1609_06976.subdiagDelannoy_reflection_sub`
- `Papers.arxiv_1609_06976.subdiagDelannoy_eq_sub_trinomial`
- `Papers.arxiv_1609_06976.subdiagDelannoy_eq_sub_factorial_div`
- `Papers.arxiv_1609_06976.subdiagDelannoy_eq_sub_choose_add`
- `Papers.arxiv_1609_06976.subdiagDelannoy_eq_sub_choose_mul_two_pow`
- `Papers.arxiv_1609_06976.subdiagDelannoy_eq_sum_ballot_trinomial`
- `Papers.arxiv_1609_06976.subdiagDelannoy_eq_sum_ballot_factorial`
- `Papers.arxiv_1609_06976.largeSchroder_eq_sum_ballot_trinomial`
- `Papers.arxiv_1609_06976.largeSchroder_eq_sum_ballot_factorial`
- `Papers.arxiv_1609_06976.largeSchroder_eq_two_pow_add_sum_repaired`
- `Papers.arxiv_1609_06976.subdiagDelannoy_recurrence`
- `Papers.arxiv_1609_06976.largeSchroder_eq_diag_add_pred`
- `Papers.arxiv_1609_06976.subdiagDelannoy_eq_two_mul_sum_add`
- `Papers.arxiv_1609_06976.largeSchroder_eq_two_mul_sum`
- `Papers.arxiv_1609_06976.largeSchroder_catalan_conv_recurrence`
- `Papers.arxiv_1609_06976.largeSchroder_three_term_recurrence_repaired`
- `Papers.arxiv_1609_06976.largeSchroder_three_term_recurrence_shifted`

## Source correspondence

- `main.tex` (`arXiv:1609.06976v1`, Section 5):
  - Table 4: `table4_subdiagDelannoy_witnesses`.
  - Reflection subtraction (`main.tex:486-491`): `subdiagDelannoy_reflection_sub`,
    `subdiagDelannoy_reflection_int`.
  - Theorem 10 (Eqs. (18)–(21), reading the typographical slip `$q \geq q$` as `$p \geq q$`
    per line 460): `subdiagDelannoy_eq_sub_trinomial`, `subdiagDelannoy_eq_sub_factorial_div`,
    `subdiagDelannoy_eq_sub_choose_add`, `subdiagDelannoy_eq_sub_choose_mul_two_pow`,
    `subdiagDelannoy_eq_sum_ballot_trinomial`, `subdiagDelannoy_eq_sum_ballot_factorial`.
  - Eq. (22): `largeSchroder_eq_sum_ballot_trinomial`,
    `largeSchroder_eq_sum_ballot_factorial`.
  - Eq. (23) (repaired): `largeSchroder_eq_two_pow_add_sum_repaired`.
  - Proposition 11 (Eqs. (24)–(29)): `subdiagDelannoy_recurrence`,
    `largeSchroder_eq_diag_add_pred`, `subdiagDelannoy_eq_two_mul_sum_add`,
    `largeSchroder_eq_two_mul_sum`, `largeSchroder_catalan_conv_recurrence`, and (repaired
    Eq. (29)) `largeSchroder_three_term_recurrence_repaired`,
    `largeSchroder_three_term_recurrence_shifted`.

## Formalization notes

- Eq. (23) omits the factor `(n - r)` in the denominator of the sum (fails at `n = 3`);
  repaired in `largeSchroder_eq_two_pow_add_sum_repaired`.
- Eq. (29) mis-aligns the polynomial coefficients with `S_{n+2}, S_{n+1}, S_n` (fails
  at `n = 0, 1, 2`); repaired in `largeSchroder_three_term_recurrence_repaired` and
  `largeSchroder_three_term_recurrence_shifted`.
- See `README.md` (`## Formalization Notes`) and `Errata.lean`.
-/

public section

open PaperLib
open scoped Nat

namespace Papers.arxiv_1609_06976

/-! ### Reflection formulas and Table 4 witnesses -/

/-- Representative Table 4 entries for subdiagonal HVD-lattice path counts and large Schröder
numbers. -/
theorem table4_subdiagDelannoy_witnesses :
    (Combinatorics.subdiagDelannoyPaths 3 2).card = 16 ∧
      (Combinatorics.subdiagDelannoyPaths 3 3).card = 22 ∧
      (Combinatorics.subdiagDelannoyPaths 4 4).card = 90 ∧
      (Combinatorics.subdiagDelannoyPaths 5 5).card = 394 := by
  have h32 : (Combinatorics.subdiagDelannoyPaths 3 2).card = 16 := by
    rw [Combinatorics.card_subdiagDelannoyPaths_eq_sub (by decide) (by decide)]
    simp only [Nat.delannoyNumber_def]
    decide
  rw [Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder,
    Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder,
    Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder]
  have h3 : Nat.largeSchroder 3 = 22 := by
    rw [Nat.largeSchroder_succ, ← Finset.Iio_add_one_eq_Iic, Nat.Iio_eq_range]
    simp [Finset.sum_range_succ, Nat.largeSchroder_zero, Nat.largeSchroder_one,
      Nat.largeSchroder_two]
  have h4 : Nat.largeSchroder 4 = 90 := by
    rw [Nat.largeSchroder_succ, ← Finset.Iio_add_one_eq_Iic, Nat.Iio_eq_range]
    simp [Finset.sum_range_succ, Nat.largeSchroder_zero, Nat.largeSchroder_one,
      Nat.largeSchroder_two, h3]
  have h5 : Nat.largeSchroder 5 = 394 := by
    rw [Nat.largeSchroder_succ, ← Finset.Iio_add_one_eq_Iic, Nat.Iio_eq_range]
    simp [Finset.sum_range_succ, Nat.largeSchroder_zero, Nat.largeSchroder_one,
      Nat.largeSchroder_two, h3, h4]
  exact ⟨h32, h3, h4, h5⟩

/-- Lower bound comparing Delannoy counts along the reflection shift (`1 ≤ q ≤ p`):
`g(p + 1, q - 1) ≤ g(p, q)`. -/
theorem delannoyPaths_pred_le {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.delannoyPaths (p + 1) (q - 1)).card ≤
      (Combinatorics.delannoyPaths p q).card := by
  rw [Combinatorics.card_delannoyPaths_eq_delannoyNumber,
    Combinatorics.card_delannoyPaths_eq_delannoyNumber]
  exact Combinatorics.delannoyNumber_add_one_sub_one_le hq hqp

/-- Reflection subtraction formula for subdiagonal HVD-lattice paths (`1 ≤ q ≤ p`):
`R(p, q) = g(p, q) - g(p + 1, q - 1)`. -/
theorem subdiagDelannoy_reflection_sub {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagDelannoyPaths p q).card =
      (Combinatorics.delannoyPaths p q).card -
        (Combinatorics.delannoyPaths (p + 1) (q - 1)).card := by
  rw [Combinatorics.card_subdiagDelannoyPaths_eq_sub hq hqp,
    Combinatorics.card_delannoyPaths_eq_delannoyNumber,
    Combinatorics.card_delannoyPaths_eq_delannoyNumber]

/-- Integer reflection subtraction formula (`1 ≤ q ≤ p`):
`(R(p, q) : ℤ) = g(p, q) - g(p + 1, q - 1)`. -/
theorem subdiagDelannoy_reflection_int {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    ((Combinatorics.subdiagDelannoyPaths p q).card : ℤ) =
      ((Combinatorics.delannoyPaths p q).card : ℤ) -
        ((Combinatorics.delannoyPaths (p + 1) (q - 1)).card : ℤ) := by
  have hle := delannoyPaths_pred_le hq hqp
  rw [subdiagDelannoy_reflection_sub hq hqp, Int.ofNat_sub hle]

/-! ### Explicit formulas for `R(p, q)` -/

/-- Trinomial-difference expansion for subdiagonal HVD-lattice paths (`1 ≤ q ≤ p`):
`R(p, q) = ∑ r ≤ min p q, trinomial (p+q-r) (p-r) (q-r) - ∑ r ≤ min (p+1) (q-1), ...`. -/
theorem subdiagDelannoy_eq_sub_trinomial {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagDelannoyPaths p q).card =
      (∑ r ∈ Finset.range (min p q + 1), Nat.trinomial (p + q - r) (p - r) (q - r)) -
        ∑ r ∈ Finset.range (min (p + 1) (q - 1) + 1),
          Nat.trinomial (p + q - r) (p + 1 - r) (q - 1 - r) := by
  rw [subdiagDelannoy_reflection_sub hq hqp, delannoy_trinomial_sum p q,
    delannoy_trinomial_sum (p + 1) (q - 1), show p + 1 + (q - 1) = p + q by omega]

/-- Factorial-quotient difference expansion over `ℕ` (`1 ≤ q ≤ p`):
`R(p, q) = ∑ r ≤ min p q, (p+q-r)!/((p-r)!(q-r)!r!) - ∑ r ≤ min (p+1) (q-1), ...`. -/
theorem subdiagDelannoy_eq_sub_factorial_div {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagDelannoyPaths p q).card =
      (∑ r ∈ Finset.range (min p q + 1), (p + q - r)! / ((p - r)! * (q - r)! * r !)) -
        ∑ r ∈ Finset.range (min (p + 1) (q - 1) + 1),
          (p + q - r)! / ((p + 1 - r)! * (q - 1 - r)! * r !) := by
  rw [subdiagDelannoy_reflection_sub hq hqp, delannoy_factorial_div_sum p q,
    delannoy_factorial_div_sum (p + 1) (q - 1), show p + 1 + (q - 1) = p + q by omega]

/-- Asymmetric binomial-difference expansion for subdiagonal HVD-lattice paths (`1 ≤ q ≤ p`):
`R(p, q) = ∑ r ≤ p, p.choose r * (q + r).choose p - ∑ r ≤ p + 1, ...`. -/
theorem subdiagDelannoy_eq_sub_choose_add {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagDelannoyPaths p q).card =
      (∑ r ∈ Finset.range (p + 1), p.choose r * (q + r).choose p) -
        ∑ r ∈ Finset.range (p + 1 + 1), (p + 1).choose r * (q - 1 + r).choose (p + 1) := by
  rw [subdiagDelannoy_reflection_sub hq hqp, delannoy_choose_add_sum p q,
    delannoy_choose_add_sum (p + 1) (q - 1)]

/-- Weighted central binomial-difference expansion for subdiagonal HVD-lattice paths
(`1 ≤ q ≤ p`):
`R(p, q) = ∑ r ≤ min p q, p.choose r * q.choose r * 2 ^ r - ∑ r ≤ min (p+1) (q-1), ...`. -/
theorem subdiagDelannoy_eq_sub_choose_mul_two_pow {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagDelannoyPaths p q).card =
      (∑ r ∈ Finset.range (min p q + 1), p.choose r * q.choose r * 2 ^ r) -
        ∑ r ∈ Finset.range (min (p + 1) (q - 1) + 1),
          (p + 1).choose r * (q - 1).choose r * 2 ^ r := by
  rw [subdiagDelannoy_reflection_sub hq hqp, delannoy_choose_mul_two_pow_sum p q,
    delannoy_choose_mul_two_pow_sum (p + 1) (q - 1)]

/-- Single-sum ballot-trinomial expansion over `ℚ` for subdiagonal HVD-lattice paths (`q ≤ p`):
`R(p, q) = ∑ r ≤ q, ((p - q + 1) / (p - r + 1)) * Nat.trinomial (p + q - r) (p - r) (q - r)`. -/
theorem subdiagDelannoy_eq_sum_ballot_trinomial {p q : ℕ} (hqp : q ≤ p) :
    ((Combinatorics.subdiagDelannoyPaths p q).card : ℚ) =
      ∑ r ∈ Finset.range (q + 1),
        ((p : ℚ) - q + 1) / (p - r + 1) *
          (Nat.trinomial (p + q - r) (p - r) (q - r) : ℚ) :=
  Combinatorics.cast_card_subdiagDelannoyPaths_eq_sum_trinomial hqp

/-- Single-sum ballot-factorial expansion over `ℚ` for subdiagonal HVD-lattice paths (`q ≤ p`):
`R(p, q) = ∑ r ≤ q, ((p - q + 1) / (p - r + 1)) * ((p + q - r)! / ((p - r)! * (q - r)! * r!))`.
-/
theorem subdiagDelannoy_eq_sum_ballot_factorial {p q : ℕ} (hqp : q ≤ p) :
    ((Combinatorics.subdiagDelannoyPaths p q).card : ℚ) =
      ∑ r ∈ Finset.range (q + 1),
        ((p : ℚ) - q + 1) / (p - r + 1) *
          (((p + q - r)! : ℚ) / (((p - r)! : ℚ) * ((q - r)! : ℚ) * (r ! : ℚ))) := by
  rw [subdiagDelannoy_eq_sum_ballot_trinomial hqp]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hle : (p - r) + (q - r) ≤ p + q - r := by omega
  have hsub : p + q - r - (p - r) - (q - r) = r := by omega
  have hm := congrArg (Nat.cast : ℕ → ℚ) (Nat.trinomial_mul_factorial_eq_factorial hle)
  rw [hsub] at hm
  push_cast at hm
  have hpos : (((p - r)! : ℚ) * ((q - r)! : ℚ) * (r ! : ℚ)) ≠ 0 := by positivity
  congr 1
  rw [eq_div_iff hpos]
  linarith

/-! ### Large Schröder numbers: closed forms and recurrences -/

/-- Ballot-trinomial closed form for large Schröder numbers `S_n = R(n, n)`:
`S_n = ∑ r ≤ n, (1 / (n - r + 1)) * Nat.trinomial (2 * n - r) (n - r) (n - r)`. -/
theorem largeSchroder_eq_sum_ballot_trinomial (n : ℕ) :
    (Nat.largeSchroder n : ℚ) =
      ((Combinatorics.subdiagDelannoyPaths n n).card : ℚ) ∧
      ((Combinatorics.subdiagDelannoyPaths n n).card : ℚ) =
        ∑ r ∈ Finset.range (n + 1),
          (1 : ℚ) / (n - r + 1) * (Nat.trinomial (2 * n - r) (n - r) (n - r) : ℚ) := by
  refine ⟨by rw [Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder], ?_⟩
  rw [Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder]
  exact Nat.largeSchroder_eq_sum_trinomial_div n

/-- Ballot-factorial closed form for large Schröder numbers `S_n = R(n, n)`. -/
theorem largeSchroder_eq_sum_ballot_factorial (n : ℕ) :
    (Nat.largeSchroder n : ℚ) =
      ∑ r ∈ Finset.range (n + 1),
        (1 : ℚ) / (n - r + 1) *
          (((2 * n - r)! : ℚ) / (((n - r)! : ℚ) * ((n - r)! : ℚ) * (r ! : ℚ))) := by
  rw [← Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder,
    subdiagDelannoy_eq_sum_ballot_factorial (le_refl n)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sub_self, zero_add, two_mul]

/-- Repaired closed form for the large Schröder numbers `S_n = R(n, n)` with denominator
`(n - r) * (n - r + 1)` inside the sum (correcting the missing factor `(n - r)`). -/
theorem largeSchroder_eq_two_pow_add_sum_repaired (n : ℕ) :
    (Nat.largeSchroder n : ℚ) =
      ((Combinatorics.subdiagDelannoyPaths n n).card : ℚ) ∧
      ((Combinatorics.subdiagDelannoyPaths n n).card : ℚ) =
        (2 : ℚ) ^ n +
          ∑ r ∈ Finset.range n,
            ((r : ℚ) * (2 : ℚ) ^ r) / (((n : ℚ) - r) * ((n : ℚ) - r + 1)) *
              (n.choose r : ℚ) * ((n - 1).choose r : ℚ) := by
  refine ⟨by rw [Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder], ?_⟩
  rw [Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder]
  exact Nat.largeSchroder_eq_two_pow_add_sum n

/-- Three-term recurrence for subdiagonal HVD-lattice paths (`1 ≤ q ≤ p`):
`R(p, q) = R(p - 1, q - 1) + R(p - 1, q) + R(p, q - 1)`. -/
theorem subdiagDelannoy_recurrence {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagDelannoyPaths p q).card =
      (Combinatorics.subdiagDelannoyPaths (p - 1) (q - 1)).card +
        (Combinatorics.subdiagDelannoyPaths (p - 1) q).card +
        (Combinatorics.subdiagDelannoyPaths p (q - 1)).card :=
  Combinatorics.card_subdiagDelannoyPaths_succ_succ hq hqp

/-- Diagonal step-reduction for large Schröder numbers (`1 ≤ n`):
`S_n = R(n, n) = R(n - 1, n - 1) + R(n, n - 1)`. -/
theorem largeSchroder_eq_diag_add_pred {n : ℕ} (hn : 1 ≤ n) :
    Nat.largeSchroder n = (Combinatorics.subdiagDelannoyPaths n n).card ∧
      (Combinatorics.subdiagDelannoyPaths n n).card =
        (Combinatorics.subdiagDelannoyPaths (n - 1) (n - 1)).card +
          (Combinatorics.subdiagDelannoyPaths n (n - 1)).card :=
  ⟨(Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder n).symm,
    Combinatorics.card_subdiagDelannoyPaths_diag_succ hn⟩

/-- Column-sum recurrence for strictly subdiagonal HVD-lattice paths (`q < p`):
`R(p, q) = 2 * ∑ i < q, R(p - 1, i) + R(p - 1, q)`. -/
theorem subdiagDelannoy_eq_two_mul_sum_add {p q : ℕ} (hqp : q < p) :
    (Combinatorics.subdiagDelannoyPaths p q).card =
      2 * (∑ i ∈ Finset.range q, (Combinatorics.subdiagDelannoyPaths (p - 1) i).card) +
        (Combinatorics.subdiagDelannoyPaths (p - 1) q).card :=
  Combinatorics.card_subdiagDelannoyPaths_eq_two_mul_sum_add hqp

/-- Diagonal column-sum identity (`1 ≤ n`):
`R(n, n) = 2 * ∑ i < n, R(n - 1, i)`. -/
theorem largeSchroder_eq_two_mul_sum {n : ℕ} (hn : 1 ≤ n) :
    (Combinatorics.subdiagDelannoyPaths n n).card =
      2 * ∑ i ∈ Finset.range n, (Combinatorics.subdiagDelannoyPaths (n - 1) i).card :=
  Combinatorics.card_subdiagDelannoyPaths_diag_eq_two_mul_sum hn

/-- Catalan-type convolution recurrence for large Schröder numbers (`1 ≤ n`):
`S_n = S_{n - 1} + ∑ i < n, S_i * S_{n - 1 - i}`. -/
theorem largeSchroder_catalan_conv_recurrence {n : ℕ} (hn : 1 ≤ n) :
    Nat.largeSchroder n =
      Nat.largeSchroder (n - 1) +
        ∑ i ∈ Finset.range n, Nat.largeSchroder i * Nat.largeSchroder (n - 1 - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Nat.largeSchroder_succ]
  congr 1
  rw [← Nat.Iio_eq_range, Finset.Iio_add_one_eq_Iic]

/-- Repaired linear three-term P-recurrence for large Schröder numbers over `ℤ` for all `n : ℕ`:
`(n + 3) * S_{n + 2} = 3 * (2 * n + 3) * S_{n + 1} - n * S_n`. -/
theorem largeSchroder_three_term_recurrence_repaired (n : ℕ) :
    ((n : ℤ) + 3) * (Nat.largeSchroder (n + 2) : ℤ) =
      3 * (2 * (n : ℤ) + 3) * (Nat.largeSchroder (n + 1) : ℤ) -
        (n : ℤ) * (Nat.largeSchroder n : ℤ) := by
  simpa using Nat.largeSchroder_three_term_recurrence_int n

/-- Index-shifted form of the repaired three-term P-recurrence for `1 ≤ n`:
`(n + 2) * S_{n + 1} = 3 * (2 * n + 1) * S_n - (n - 1) * S_{n - 1}`. -/
theorem largeSchroder_three_term_recurrence_shifted {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℤ) + 2) * (Nat.largeSchroder (n + 1) : ℤ) =
      3 * (2 * (n : ℤ) + 1) * (Nat.largeSchroder n : ℤ) -
        ((n : ℤ) - 1) * (Nat.largeSchroder (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := largeSchroder_three_term_recurrence_repaired m
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  linarith

end Papers.arxiv_1609_06976

end
