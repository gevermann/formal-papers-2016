module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishe Feng, "Matrices about the lattice
   paths", arXiv:1609.06976v1, https://arxiv.org/abs/1609.06976v1. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Subdiagonal
public import Papers.arxiv_1609_06976.RectangularPaths

import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination

/-!
# Subdiagonal Rectangular Lattice Paths and Catalan Numbers

Formalization of Section 3 of Jishe Feng, "Matrices about the lattice paths"
(`arXiv:1609.06976v1`), proved under standard Lean axioms on `Combinatorics.subdiagRectPaths`
and `catalan`:

1. **Subdiagonal reflection and ballot formula**: boundary values, diagonal reduction
   `C(n, n) = C(n, n - 1)`, the reflection difference `C(p, q) = b(p, q) - b(p + 1, q - 1)`,
   and the ballot formula `C(p, q) = ((p - q + 1) / (p + 1)) * (p + q).choose q` for `q ≤ p`.
2. **Subdiagonal Pascal and column-sum recurrences**: `C(p, q) = C(p - 1, q) + C(p, q - 1)`
   and `C(p + 1, q) = ∑ k ≤ q, C(p, k)`.
3. **Catalan numbers and derived identities**: identification `C(n, n) = catalan n`, the split
   identity `C_n = C(n, n - 1) = (1 / n) * (2n - 2).choose (n - 1) + (3 / (n + 1)) * ...`,
   the column-sum Catalan identity, and the ratio recurrence `C_n = (2(2n - 1)/(n + 1)) C_{n-1}`.

## Main declarations

- `Papers.arxiv_1609_06976.subdiagRect_reflection_sub`
- `Papers.arxiv_1609_06976.subdiagRect_ballot_rat`
- `Papers.arxiv_1609_06976.subdiagRect_ballot_nat`
- `Papers.arxiv_1609_06976.subdiagRect_recurrence`
- `Papers.arxiv_1609_06976.subdiagRect_col_sum`
- `Papers.arxiv_1609_06976.subdiagRect_diag_eq_catalan`
- `Papers.arxiv_1609_06976.catalan_eq_subdiagRect_pred`
- `Papers.arxiv_1609_06976.catalan_eq_split_choose_rat`
- `Papers.arxiv_1609_06976.catalan_eq_sum_ballot_rat`
- `Papers.arxiv_1609_06976.catalan_eq_two_div_choose_rat`

## Source correspondence

- `main.tex` (`arXiv:1609.06976v1`, Section 3):
  - Boundary & Table 2: `subdiagRect_zero_right`, `subdiagRect_one_one`,
    `subdiagRect_diag_eq_pred`, `table2_subdiagRect_witnesses`.
  - Reflection subtraction: `subdiagRect_reflection_sub`.
  - Theorem 5 (Eq. (7)): `subdiagRect_ballot_rat`, `subdiagRect_ballot_nat`.
  - Eq. (8): `subdiagRect_recurrence`, `subdiagRect_above_diag_eq_zero`.
  - Eq. (9): `subdiagRect_col_sum`.
  - Diagonal Catalan identification: `subdiagRect_diag_eq_catalan`, `catalan_eq_div_centralBinom`.
  - Eq. (10): `catalan_eq_subdiagRect_pred`, `catalan_eq_split_choose_rat`.
  - Eq. (11): `catalan_eq_sum_ballot_rat`.
  - Eq. (12): `catalan_eq_two_div_choose_rat`, `succ_mul_catalan_eq_two_mul_pred`.
-/

public section

namespace Papers.arxiv_1609_06976

/-! ### Subdiagonal rectangular paths and the reflection formula -/

/-- Along the vertical axis (`q = 0`), there is a unique subdiagonal rectangular lattice path
from `(0, 0)` to `(p, 0)`. -/
theorem subdiagRect_zero_right (p : ℕ) : (Combinatorics.subdiagRectPaths p 0).card = 1 :=
  Combinatorics.card_subdiagRectPaths_zero_right p

/-- At `(1, 1)`, the unique subdiagonal rectangular path comes from `(1, 0)`. -/
theorem subdiagRect_one_one :
    (Combinatorics.subdiagRectPaths 1 1).card = (Combinatorics.subdiagRectPaths 1 0).card := by
  simp [Combinatorics.card_subdiagRectPaths_diag, Combinatorics.card_subdiagRectPaths_zero_right]

/-- Above the diagonal (`p < q`), no subdiagonal rectangular lattice paths exist. -/
theorem subdiagRect_above_diag_eq_zero {p q : ℕ} (hpq : p < q) :
    (Combinatorics.subdiagRectPaths p q).card = 0 := by
  rw [Combinatorics.subdiagRectPaths_eq_empty_of_lt hpq, Finset.card_empty]

/-- Reflection subtraction formula for subdiagonal rectangular paths when `1 ≤ q ≤ p`:
`C(p, q) = b(p, q) - b(p + 1, q - 1) = (p + q).choose q - (p + q).choose (q - 1)`. -/
theorem subdiagRect_reflection_sub {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagRectPaths p q).card =
      (Combinatorics.rectPaths p q).card - (Combinatorics.rectPaths (p + 1) (q - 1)).card := by
  rw [Combinatorics.card_subdiagRectPaths_eq_sub hq hqp, rectPath_count_eq_choose,
    rectPath_count_eq_choose, show p + 1 + (q - 1) = p + q by omega]

/-- Ballot formula over `ℚ` for subdiagonal rectangular lattice paths (`q ≤ p`):
`C(p, q) = ((p - q + 1) / (p + 1)) * (p + q).choose q`. -/
theorem subdiagRect_ballot_rat {p q : ℕ} (hqp : q ≤ p) :
    ((Combinatorics.subdiagRectPaths p q).card : ℚ) =
      ((p : ℚ) - q + 1) / (p + 1) * ((p + q).choose q : ℚ) :=
  Combinatorics.cast_card_subdiagRectPaths_eq hqp

/-- Cleared-denominator ballot formula over `ℕ` (`q ≤ p`):
`(p + 1) * C(p, q) = (p - q + 1) * (p + q).choose q`. -/
theorem subdiagRect_ballot_nat {p q : ℕ} (hqp : q ≤ p) :
    (p + 1) * (Combinatorics.subdiagRectPaths p q).card = (p - q + 1) * (p + q).choose q :=
  Combinatorics.succ_mul_card_subdiagRectPaths hqp

/-- Pascal recurrence for subdiagonal rectangular paths (`1 ≤ q ≤ p`):
`C(p, q) = C(p - 1, q) + C(p, q - 1)`. -/
theorem subdiagRect_recurrence {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (Combinatorics.subdiagRectPaths p q).card =
      (Combinatorics.subdiagRectPaths (p - 1) q).card +
        (Combinatorics.subdiagRectPaths p (q - 1)).card :=
  Combinatorics.card_subdiagRectPaths_succ_succ hq hqp

/-- On the diagonal (`1 ≤ n`), every subdiagonal rectangular path arrives from `(n, n - 1)`,
so `C(n, n) = C(n, n - 1)`. -/
theorem subdiagRect_diag_eq_pred {n : ℕ} (hn : 1 ≤ n) :
    (Combinatorics.subdiagRectPaths n n).card =
      (Combinatorics.subdiagRectPaths n (n - 1)).card := by
  have h := subdiagRect_recurrence hn (le_refl n)
  rw [subdiagRect_above_diag_eq_zero (by omega : n - 1 < n), zero_add] at h
  exact h

/-- Column-sum identity for subdiagonal rectangular paths (`q ≤ p + 1`):
`C(p + 1, q) = ∑ k ≤ q, C(p, k)`. -/
theorem subdiagRect_col_sum {p q : ℕ} (hq : q ≤ p + 1) :
    (Combinatorics.subdiagRectPaths (p + 1) q).card =
      ∑ k ∈ Finset.range (q + 1), (Combinatorics.subdiagRectPaths p k).card :=
  Combinatorics.card_subdiagRectPaths_succ_left hq

/-- Representative Table 2 entries for subdiagonal rectangular lattice paths. -/
theorem table2_subdiagRect_witnesses :
    (Combinatorics.subdiagRectPaths 4 2).card = 9 ∧
      (Combinatorics.subdiagRectPaths 5 3).card = 28 ∧
      (Combinatorics.subdiagRectPaths 7 7).card = 429 := by
  have h1 := subdiagRect_ballot_nat (p := 4) (q := 2) (by decide)
  have h2 := subdiagRect_ballot_nat (p := 5) (q := 3) (by decide)
  have h3 := subdiagRect_ballot_nat (p := 7) (q := 7) (by decide)
  norm_num [Nat.choose] at h1 h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-! ### Catalan specialization and derived identities -/

/-- Diagonal subdiagonal rectangular paths from `(0, 0)` to `(n, n)` count `catalan n`. -/
theorem subdiagRect_diag_eq_catalan (n : ℕ) :
    (Combinatorics.subdiagRectPaths n n).card = catalan n :=
  Combinatorics.card_subdiagRectPaths_diag n

/-- Rational closed form for the `n`-th Catalan number: `(1 / (n + 1)) * (2n).choose n`. -/
theorem catalan_eq_div_centralBinom (n : ℕ) :
    (catalan n : ℚ) = (1 : ℚ) / (n + 1) * ((2 * n).choose n : ℚ) := by
  rw [← subdiagRect_diag_eq_catalan, subdiagRect_ballot_rat (le_refl n)]
  simp [two_mul]

/-- For `1 ≤ n`, `catalan n` equals the sub-diagonal entry `C(n, n - 1)`. -/
theorem catalan_eq_subdiagRect_pred {n : ℕ} (hn : 1 ≤ n) :
    catalan n = (Combinatorics.subdiagRectPaths n (n - 1)).card := by
  rw [← subdiagRect_diag_eq_catalan, subdiagRect_diag_eq_pred hn]

/-- Splitting `C_n = C(n, n - 1)` by one step gives, for `2 ≤ n`,
`C_n = (1 / n) * (2n - 2).choose (n - 1) + (3 / (n + 1)) * (2n - 2).choose (n - 2)`. -/
theorem catalan_eq_split_choose_rat {n : ℕ} (hn : 2 ≤ n) :
    (catalan n : ℚ) =
      (1 : ℚ) / n * ((2 * n - 2).choose (n - 1) : ℚ) +
        (3 : ℚ) / (n + 1) * ((2 * n - 2).choose (n - 2) : ℚ) := by
  rw [catalan_eq_subdiagRect_pred (by omega : 1 ≤ n),
    subdiagRect_recurrence (by omega : 1 ≤ n - 1) (by omega : n - 1 ≤ n)]
  push_cast
  rw [subdiagRect_ballot_rat (le_refl (n - 1)),
    subdiagRect_ballot_rat (by omega : n - 1 - 1 ≤ n)]
  have hsub1 : (n - 1 : ℕ) + (n - 1) = 2 * n - 2 := by omega
  have hsub2 : n + (n - 1 - 1) = 2 * n - 2 := by omega
  have hsub3 : n - 1 - 1 = n - 2 := by omega
  have hc1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hc2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub hn]; ring
  rw [hsub1, hsub2, hsub3, hc1, hc2]
  ring_nf

/-- Column-sum Catalan identity for `1 ≤ n`:
`C_n = C(n, n) = ∑ k < n, ((n - k) / n) * (n + k - 1).choose k = (1 / (n + 1)) * (2n).choose n`.
-/
theorem catalan_eq_sum_ballot_rat {n : ℕ} (hn : 1 ≤ n) :
    (catalan n : ℚ) = ((Combinatorics.subdiagRectPaths n n).card : ℚ) ∧
      ((Combinatorics.subdiagRectPaths n n).card : ℚ) =
        ∑ k ∈ Finset.range n, ((n : ℚ) - k) / n * ((n + k - 1).choose k : ℚ) ∧
      (∑ k ∈ Finset.range n, ((n : ℚ) - k) / n * ((n + k - 1).choose k : ℚ)) =
        (1 : ℚ) / (n + 1) * ((2 * n).choose n : ℚ) := by
  have hdiag : (catalan n : ℚ) = ((Combinatorics.subdiagRectPaths n n).card : ℚ) := by
    rw [subdiagRect_diag_eq_catalan]
  have hsum :
      ((Combinatorics.subdiagRectPaths n n).card : ℚ) =
        ∑ k ∈ Finset.range n, ((n : ℚ) - k) / n * ((n + k - 1).choose k : ℚ) := by
    rw [subdiagRect_diag_eq_pred hn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    rw [subdiagRect_col_sum (Nat.le_succ m), Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [subdiagRect_ballot_rat hkm, show m + 1 + k - 1 = m + k by omega]
    push_cast
    ring_nf
  have hbinom :
      (∑ k ∈ Finset.range n, ((n : ℚ) - k) / n * ((n + k - 1).choose k : ℚ)) =
        (1 : ℚ) / (n + 1) * ((2 * n).choose n : ℚ) := by
    rw [← hsum, ← hdiag, catalan_eq_div_centralBinom]
  exact ⟨hdiag, hsum, hbinom⟩

/-- Cleared-denominator two-term Catalan recurrence for `1 ≤ n`:
`(n + 1) * catalan n = 2 * (2 * n - 1) * catalan (n - 1)`. -/
theorem succ_mul_catalan_eq_two_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) * catalan n = 2 * (2 * n - 1) * catalan (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have h1 := succ_mul_catalan_eq_centralBinom (m + 1)
  have h2 := succ_mul_catalan_eq_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at h1 h2
  have hch1 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
    have hsym : (2 * m + 1).choose m.succ = (2 * m + 1).choose m := by
      rw [show m.succ = 2 * m + 1 - m by omega, Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
    ring
  have hch2 : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
    have h := Nat.choose_mul_succ_eq (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at h
    linarith
  rw [h1, hch1]
  have hmul : (m + 1) * (2 * (2 * m + 1).choose m) =
      2 * (2 * m + 1) * ((m + 1) * catalan m) := by
    nlinarith [hch2, h2]
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2m]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (by linarith)

/-- Rational Catalan identities for `1 ≤ n`:
`C_n = C(n, n) = (2 / (n + 1)) * (2n - 1).choose (n - 1) = (2(2n - 1)/(n + 1)) * C_{n-1}`. -/
theorem catalan_eq_two_div_choose_rat {n : ℕ} (hn : 1 ≤ n) :
    (catalan n : ℚ) = ((Combinatorics.subdiagRectPaths n n).card : ℚ) ∧
      ((Combinatorics.subdiagRectPaths n n).card : ℚ) =
        (2 : ℚ) / (n + 1) * ((2 * n - 1).choose (n - 1) : ℚ) ∧
      (2 : ℚ) / (n + 1) * ((2 * n - 1).choose (n - 1) : ℚ) =
        2 * (2 * (n : ℚ) - 1) / (n + 1) * (catalan (n - 1) : ℚ) := by
  have hdiag : (catalan n : ℚ) = ((Combinatorics.subdiagRectPaths n n).card : ℚ) := by
    rw [subdiagRect_diag_eq_catalan]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hch1 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
    have hsym : (2 * m + 1).choose m.succ = (2 * m + 1).choose m := by
      rw [show m.succ = 2 * m + 1 - m by omega, Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
    ring
  have hmid : ((Combinatorics.subdiagRectPaths (m + 1) (m + 1)).card : ℚ) =
      (2 : ℚ) / ((m + 1 : ℕ) + 1) * ((2 * (m + 1) - 1).choose (m + 1 - 1) : ℚ) := by
    rw [← hdiag, catalan_eq_div_centralBinom, hch1,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel]
    push_cast
    ring
  have hrec := congrArg (Nat.cast : ℕ → ℚ) (succ_mul_catalan_eq_two_mul_pred (by omega : 1 ≤ m + 1))
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))] at hrec
  have hne : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
  have hrhs : (2 : ℚ) / ((m + 1 : ℕ) + 1) * ((2 * (m + 1) - 1).choose (m + 1 - 1) : ℚ) =
      2 * (2 * ((m + 1 : ℕ) : ℚ) - 1) / ((m + 1 : ℕ) + 1) * (catalan (m + 1 - 1) : ℚ) := by
    rw [← hmid, ← hdiag]
    have hmul : (catalan (m + 1) : ℚ) * ((m : ℚ) + 1 + 1) =
        2 * (2 * ((m : ℚ) + 1) - 1) * (catalan m : ℚ) := by
      linarith
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc
      (catalan (m + 1) : ℚ)
        = (catalan (m + 1) : ℚ) * ((m : ℚ) + 1 + 1) / ((m : ℚ) + 1 + 1) := by
          field_simp
      _ = 2 * (2 * ((m : ℚ) + 1) - 1) * (catalan m : ℚ) / ((m : ℚ) + 1 + 1) := by
          rw [hmul]
      _ = 2 * (2 * ((m : ℚ) + 1) - 1) / ((m : ℚ) + 1 + 1) * (catalan m : ℚ) := by
          ring
  exact ⟨hdiag, hmid, hrhs⟩

end Papers.arxiv_1609_06976

end
