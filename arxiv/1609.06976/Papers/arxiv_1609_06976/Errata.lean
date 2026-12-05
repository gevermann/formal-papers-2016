module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishe Feng, "Matrices about the lattice
   paths", arXiv:1609.06976v1, https://arxiv.org/abs/1609.06976v1. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1609_06976.SubdiagonalSchroder

/-!
# Source Discrepancy Counterexamples for `arXiv:1609.06976v1`

Compiling counterexamples on `Nat.largeSchroder` and `Combinatorics.subdiagDelannoyPaths`
witnessing the two mathematical discrepancies in Section 5 of `main.tex` (`arXiv:1609.06976v1`),
paired with the repaired statements in `SubdiagonalSchroder.lean`:

1. **Missing `(n - r)` denominator factor in Eq. (23) (`main.tex:547`)**: the printed
   formula happens to agree for `n = 0, 1, 2` (since `(n - r) = 1` at the single nonzero term
   `r = 1` when `n = 2`), but evaluates to `24` instead of `S_3 = 22` at `n = 3`.
2. **Mis-aligned indices in Eq. (29) (`main.tex:573`)**: the printed identity
   `(n + 2) S_{n + 2} = 3 (2n + 1) S_{n + 1} - (n - 1) S_n` fails already at `n = 0` (`12 ≠ 7`),
   `n = 1` (`66 ≠ 54`), and `n = 2` (`360 ≠ 324`).

## Main declarations

- `Papers.arxiv_1609_06976.gf2_source_counterexample_at_three`
- `Papers.arxiv_1609_06976.gf2_source_matches_le_two`
- `Papers.arxiv_1609_06976.s32_source_counterexample_at_zero`
- `Papers.arxiv_1609_06976.s32_source_counterexample_at_one`
- `Papers.arxiv_1609_06976.s32_source_counterexample_at_two`

## Source correspondence

- `main.tex` (`arXiv:1609.06976v1`, lines 547 and 573; Eqs. (23) and (29)).

## Formalization notes

Documents and disproves the two Section 5 formula discrepancies detailed in `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1609_06976

private lemma largeSchroder_three_val : Nat.largeSchroder 3 = 22 :=
  (Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder 3).symm.trans
    table4_subdiagDelannoy_witnesses.2.1

private lemma largeSchroder_four_val : Nat.largeSchroder 4 = 90 :=
  (Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder 4).symm.trans
    table4_subdiagDelannoy_witnesses.2.2.1

/-- Counterexample disproving the printed closed form without the `(n - r)` denominator factor at
`n = 3`: the printed expression evaluates to `24`, whereas `Nat.largeSchroder 3 = 22`. -/
theorem gf2_source_counterexample_at_three :
    (Nat.largeSchroder 3 : ℚ) = 22 ∧
      ((2 : ℚ) ^ 3 +
        ∑ r ∈ Finset.range 3,
          ((r : ℚ) * (2 : ℚ) ^ r) / ((3 : ℚ) - r + 1) *
            ((3 : ℕ).choose r : ℚ) * ((2 : ℕ).choose r : ℚ)) = 24 ∧
      (Nat.largeSchroder 3 : ℚ) ≠
        (2 : ℚ) ^ 3 +
          ∑ r ∈ Finset.range 3,
            ((r : ℚ) * (2 : ℚ) ^ r) / ((3 : ℚ) - r + 1) *
              ((3 : ℕ).choose r : ℚ) * ((2 : ℕ).choose r : ℚ) := by
  have h3 : (Nat.largeSchroder 3 : ℚ) = 22 := by exact_mod_cast largeSchroder_three_val
  have hrhs :
      ((2 : ℚ) ^ 3 +
        ∑ r ∈ Finset.range 3,
          ((r : ℚ) * (2 : ℚ) ^ r) / ((3 : ℚ) - r + 1) *
            ((3 : ℕ).choose r : ℚ) * ((2 : ℕ).choose r : ℚ)) = 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]
  exact ⟨h3, hrhs, by rw [h3, hrhs]; norm_num⟩

/-- Coincidence check showing why the missing `(n - r)` factor passes unnoticed for `n ≤ 2`. -/
theorem gf2_source_matches_le_two :
    ∀ n ∈ ({0, 1, 2} : Finset ℕ),
      (Nat.largeSchroder n : ℚ) =
        (2 : ℚ) ^ n +
          ∑ r ∈ Finset.range n,
            ((r : ℚ) * (2 : ℚ) ^ r) / ((n : ℚ) - r + 1) *
              (n.choose r : ℚ) * ((n - 1).choose r : ℚ) := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · simp
  · simp
  · rw [Nat.largeSchroder_two]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]

/-- Counterexample disproving `(n + 2) * S_{n + 2} = 3 * (2n + 1) * S_{n + 1} - (n - 1) * S_n`
at `n = 0`: `2 * S_2 = 12` whereas `3 * 1 * S_1 - (-1) * S_0 = 7`. -/
theorem s32_source_counterexample_at_zero :
    (((0 : ℤ) + 2) * (Nat.largeSchroder (0 + 2) : ℤ)) = 12 ∧
      (3 * (2 * (0 : ℤ) + 1) * (Nat.largeSchroder (0 + 1) : ℤ) -
        ((0 : ℤ) - 1) * (Nat.largeSchroder 0 : ℤ)) = 7 ∧
      (((0 : ℤ) + 2) * (Nat.largeSchroder (0 + 2) : ℤ)) ≠
        3 * (2 * (0 : ℤ) + 1) * (Nat.largeSchroder (0 + 1) : ℤ) -
          ((0 : ℤ) - 1) * (Nat.largeSchroder 0 : ℤ) := by
  simp only [zero_add, Nat.largeSchroder_two, Nat.largeSchroder_one, Nat.largeSchroder_zero]
  norm_num

/-- Counterexample disproving `(n + 2) * S_{n + 2} = 3 * (2n + 1) * S_{n + 1} - (n - 1) * S_n`
at `n = 1`: `3 * S_3 = 66` whereas `3 * 3 * S_2 - 0 * S_1 = 54`. -/
theorem s32_source_counterexample_at_one :
    (((1 : ℤ) + 2) * (Nat.largeSchroder (1 + 2) : ℤ)) = 66 ∧
      (3 * (2 * (1 : ℤ) + 1) * (Nat.largeSchroder (1 + 1) : ℤ) -
        ((1 : ℤ) - 1) * (Nat.largeSchroder 1 : ℤ)) = 54 ∧
      (((1 : ℤ) + 2) * (Nat.largeSchroder (1 + 2) : ℤ)) ≠
        3 * (2 * (1 : ℤ) + 1) * (Nat.largeSchroder (1 + 1) : ℤ) -
          ((1 : ℤ) - 1) * (Nat.largeSchroder 1 : ℤ) := by
  have h3 : (Nat.largeSchroder 3 : ℤ) = 22 := by exact_mod_cast largeSchroder_three_val
  rw [show (1 + 2 : ℕ) = 3 by rfl, show (1 + 1 : ℕ) = 2 by rfl, h3, Nat.largeSchroder_two]
  norm_num

/-- Counterexample disproving `(n + 2) * S_{n + 2} = 3 * (2n + 1) * S_{n + 1} - (n - 1) * S_n`
at `n = 2`: `4 * S_4 = 360` whereas `3 * 5 * S_3 - 1 * S_2 = 324`. -/
theorem s32_source_counterexample_at_two :
    (((2 : ℤ) + 2) * (Nat.largeSchroder (2 + 2) : ℤ)) = 360 ∧
      (3 * (2 * (2 : ℤ) + 1) * (Nat.largeSchroder (2 + 1) : ℤ) -
        ((2 : ℤ) - 1) * (Nat.largeSchroder 2 : ℤ)) = 324 ∧
      (((2 : ℤ) + 2) * (Nat.largeSchroder (2 + 2) : ℤ)) ≠
        3 * (2 * (2 : ℤ) + 1) * (Nat.largeSchroder (2 + 1) : ℤ) -
          ((2 : ℤ) - 1) * (Nat.largeSchroder 2 : ℤ) := by
  have h3 : (Nat.largeSchroder 3 : ℤ) = 22 := by exact_mod_cast largeSchroder_three_val
  have h4 : (Nat.largeSchroder 4 : ℤ) = 90 := by exact_mod_cast largeSchroder_four_val
  rw [show (2 + 2 : ℕ) = 4 by rfl, show (2 + 1 : ℕ) = 3 by rfl, h4, h3, Nat.largeSchroder_two]
  norm_num

end Papers.arxiv_1609_06976

end
