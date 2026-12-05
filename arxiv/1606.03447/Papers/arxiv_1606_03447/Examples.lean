module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Yilmaz, Tomohiro Sogabe, Emrullah
   Kirklar, "On Pfaffian and determinant of one type of skew centrosymmetric matrices",
   arXiv:1606.03447 (v1), https://arxiv.org/abs/1606.03447. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_1606_03447.Pfaffian

import Mathlib.Tactic.NormNum

/-!
# Section 4 Examples: Fibonacci, Pell, and Jacobsthal Evaluations

Section 4 specialization theorems and concrete tabular evaluations (Tables 1 and 2) for Fatih
Yilmaz, Tomohiro Sogabe, and Emrullah Kirklar, *On Pfaffian and determinant of one type of skew
centrosymmetric matrices* (`arXiv:1606.03447v1`, `main.tex`), proved under standard Lean axioms.

## Main declarations

- **General commutative-ring specializations**:
  - Fibonacci ($b = 1$, $a^2 = -1$): `pfaffian_skewCentroF_fib_of_sq_eq_neg_one`,
    `pfaffian_skewCentroF_fib_of_mod_four_zero_one`,
    `pfaffian_skewCentroF_fib_of_mod_four_two_three`, `det_skewCentroF_fib_of_sq_eq_neg_one`, and
    companion `skewCentroG` versions.
  - Pell ($b = 2$, $a^2 = -1$): `pfaffian_skewCentroF_pell_of_sq_eq_neg_one`,
    `pfaffian_skewCentroF_pell_of_mod_four_zero_one`,
    `pfaffian_skewCentroF_pell_of_mod_four_two_three`, `det_skewCentroF_pell_of_sq_eq_neg_one`, and
    companion `skewCentroG` versions.
  - Jacobsthal ($b = 1$, $a^2 = -2$): `pfaffian_skewCentroF_jacobsthal_of_sq_eq_neg_two`,
    `pfaffian_skewCentroF_jacobsthal_of_mod_four_zero_one`,
    `pfaffian_skewCentroF_jacobsthal_of_mod_four_two_three`,
    `det_skewCentroF_jacobsthal_of_sq_eq_neg_two`, and companion `skewCentroG` versions.
- **Complex parameter evaluations**:
  - `pfaffian_skewCentroF_complex_fib`, `pfaffian_skewCentroF_complex_fib_mod_four_01`,
    `pfaffian_skewCentroF_complex_fib_mod_four_23`, `det_skewCentroF_complex_fib` ($a = i, b = 1$).
  - `pfaffian_skewCentroF_complex_pell`, `pfaffian_skewCentroF_complex_pell_mod_four_01`,
    `pfaffian_skewCentroF_complex_pell_mod_four_23`, `det_skewCentroF_complex_pell`
    ($a = i, b = 2$).
  - `pfaffian_skewCentroF_complex_jacobsthal`,
    `pfaffian_skewCentroF_complex_jacobsthal_mod_four_01`,
    `pfaffian_skewCentroF_complex_jacobsthal_mod_four_23`,
    `det_skewCentroF_complex_jacobsthal` ($a = i\sqrt{2}, b = 1$), together with companion
    `skewCentroG` complex evaluations.
- **Concrete Table 1 and Table 2 evaluations ($k = 1, \dots, 8$ and general $t$)**:
  - `table1_fib_cases`, `table1_pell_cases`, `table1_jacobsthal_cases`, `table1_summary`, and
    `table1_companion_summary`.
  - `table2_fib_cases`, `table2_pell_cases`, `table2_jacobsthal_cases`, `table2_symbolic_cases`,
    `table2_summary`, and `table2_companion_summary`.

## Source correspondence

- Section 4, Table 1 (`main.tex`, lines 435–477): `pfaffian_skewCentroF_complex_fib`,
  `pfaffian_skewCentroF_complex_pell`, `pfaffian_skewCentroF_complex_jacobsthal`, mod-$4$ sign
  variants, `table1_fib_cases`, `table1_pell_cases`, `table1_jacobsthal_cases`, `table1_summary`.
- Section 4, Table 2 (`main.tex`, lines 478–507): `det_skewCentroF_complex_fib`,
  `det_skewCentroF_complex_pell`, `det_skewCentroF_complex_jacobsthal`, `table2_fib_cases`,
  `table2_pell_cases`, `table2_jacobsthal_cases`, `table2_symbolic_cases`, `table2_summary`.
-/

public section

namespace Papers.arxiv_1606_03447

/-! ### Private Sign, Lucas-Sequence, and Small-Value Helpers -/

private lemma neg_one_pow_div_two_of_mod_four_01 {R : Type*} [Ring R] {k : ℕ}
    (hk : k % 4 = 0 ∨ k % 4 = 1) : (-1 : R) ^ (k / 2) = 1 := by
  rw [neg_one_pow_div_two_eq_ite]
  split_ifs
  rfl

private lemma neg_one_pow_div_two_of_mod_four_23 {R : Type*} [Ring R] {k : ℕ}
    (hk : k % 4 = 2 ∨ k % 4 = 3) : (-1 : R) ^ (k / 2) = -1 := by
  rw [neg_one_pow_div_two_eq_ite]
  split_ifs with h
  · omega
  · rfl

private lemma lucasU_two_neg_one_eq_pell {R : Type*} [CommRing R] (n : ℕ) :
    LinearRecurrence.lucasU (2 : R) (-1) n = (Nat.pell n : R) := by
  rw [← Polynomial.eval_fibonacciPoly_eq_lucasU, Polynomial.eval_two_fibonacciPoly]

private lemma complex_I_mul_sqrt_two_sq :
    (Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 = (-2 : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma fib_table_vals :
    Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧
    Nat.fib 6 = 8 ∧ Nat.fib 7 = 13 ∧ Nat.fib 8 = 21 ∧ Nat.fib 9 = 34 := by
  have h2 : Nat.fib 2 = 1 := Nat.fib_two
  have h3 : Nat.fib 3 = 2 := by rw [Nat.fib_add_two, Nat.fib_one, h2]
  have h4 : Nat.fib 4 = 3 := by rw [Nat.fib_add_two, h2, h3]
  have h5 : Nat.fib 5 = 5 := by rw [Nat.fib_add_two, h3, h4]
  have h6 : Nat.fib 6 = 8 := by rw [Nat.fib_add_two, h4, h5]
  have h7 : Nat.fib 7 = 13 := by rw [Nat.fib_add_two, h5, h6]
  have h8 : Nat.fib 8 = 21 := by rw [Nat.fib_add_two, h6, h7]
  have h9 : Nat.fib 9 = 34 := by rw [Nat.fib_add_two, h7, h8]
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma pell_table_vals :
    Nat.pell 2 = 2 ∧ Nat.pell 3 = 5 ∧ Nat.pell 4 = 12 ∧ Nat.pell 5 = 29 ∧
    Nat.pell 6 = 70 ∧ Nat.pell 7 = 169 ∧ Nat.pell 8 = 408 ∧ Nat.pell 9 = 985 := by
  have h2 : Nat.pell 2 = 2 := Nat.pell_two
  have h3 : Nat.pell 3 = 5 := Nat.pell_three
  have h4 : Nat.pell 4 = 12 := by rw [Nat.pell_add_two, h2, h3]
  have h5 : Nat.pell 5 = 29 := by rw [Nat.pell_add_two, h3, h4]
  have h6 : Nat.pell 6 = 70 := by rw [Nat.pell_add_two, h4, h5]
  have h7 : Nat.pell 7 = 169 := by rw [Nat.pell_add_two, h5, h6]
  have h8 : Nat.pell 8 = 408 := by rw [Nat.pell_add_two, h6, h7]
  have h9 : Nat.pell 9 = 985 := by rw [Nat.pell_add_two, h7, h8]
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma jacobsthal_table_vals :
    Nat.jacobsthal 2 = 1 ∧ Nat.jacobsthal 3 = 3 ∧ Nat.jacobsthal 4 = 5 ∧
    Nat.jacobsthal 5 = 11 ∧ Nat.jacobsthal 6 = 21 ∧ Nat.jacobsthal 7 = 43 ∧
    Nat.jacobsthal 8 = 85 ∧ Nat.jacobsthal 9 = 171 := by
  have h2 : Nat.jacobsthal 2 = 1 := Nat.jacobsthal_two
  have h3 : Nat.jacobsthal 3 = 3 := Nat.jacobsthal_three
  have h4 : Nat.jacobsthal 4 = 5 := by rw [Nat.jacobsthal_add_two, h2, h3]
  have h5 : Nat.jacobsthal 5 = 11 := by rw [Nat.jacobsthal_add_two, h3, h4]
  have h6 : Nat.jacobsthal 6 = 21 := by rw [Nat.jacobsthal_add_two, h4, h5]
  have h7 : Nat.jacobsthal 7 = 43 := by rw [Nat.jacobsthal_add_two, h5, h6]
  have h8 : Nat.jacobsthal 8 = 85 := by rw [Nat.jacobsthal_add_two, h6, h7]
  have h9 : Nat.jacobsthal 9 = 171 := by rw [Nat.jacobsthal_add_two, h7, h8]
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### General Commutative-Ring Specializations -/

/-- Fibonacci Pfaffian formula over any commutative ring with $a^2 = -1$:
$\mathrm{Pf}(\mathcal{F}_{2k}(a, 1)) = (-1)^{\lfloor k/2 \rfloor} F_{k+1}$. -/
theorem pfaffian_skewCentroF_fib_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) :
    (skewCentroF k a 1).pfaffian = (-1 : R) ^ (k / 2) * (Nat.fib (k + 1) : R) := by
  rw [pfaffian_skewCentroF_eq_signed_lucasU, ha, LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- For $k \equiv 0, 1 \pmod 4$ and $a^2 = -1$, $\mathrm{Pf}(\mathcal{F}_{2k}(a, 1)) = F_{k+1}$. -/
theorem pfaffian_skewCentroF_fib_of_mod_four_zero_one {R : Type*} [CommRing R] {k : ℕ} {a : R}
    (ha : a ^ 2 = -1) (hk : k % 4 = 0 ∨ k % 4 = 1) :
    (skewCentroF k a 1).pfaffian = (Nat.fib (k + 1) : R) := by
  rw [pfaffian_skewCentroF_fib_of_sq_eq_neg_one k ha, neg_one_pow_div_two_of_mod_four_01 hk,
    one_mul]

/-- For $k \equiv 2, 3 \pmod 4$ and $a^2 = -1$,
$\mathrm{Pf}(\mathcal{F}_{2k}(a, 1)) = -F_{k+1}$. -/
theorem pfaffian_skewCentroF_fib_of_mod_four_two_three {R : Type*} [CommRing R] {k : ℕ} {a : R}
    (ha : a ^ 2 = -1) (hk : k % 4 = 2 ∨ k % 4 = 3) :
    (skewCentroF k a 1).pfaffian = -(Nat.fib (k + 1) : R) := by
  rw [pfaffian_skewCentroF_fib_of_sq_eq_neg_one k ha, neg_one_pow_div_two_of_mod_four_23 hk,
    neg_one_mul]

/-- Fibonacci determinant over any commutative ring with $a^2 = -1$:
$\det(\mathcal{F}_{2k}(a, 1)) = F_{k+1}^2$. -/
theorem det_skewCentroF_fib_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) : (skewCentroF k a 1).det = (Nat.fib (k + 1) : R) ^ 2 := by
  rw [det_skewCentroF_eq_lucasU_sq, ha, LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- Pell Pfaffian formula over any commutative ring with $a^2 = -1$:
$\mathrm{Pf}(\mathcal{F}_{2k}(a, 2)) = (-1)^{\lfloor k/2 \rfloor} P_{k+1}$. -/
theorem pfaffian_skewCentroF_pell_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) :
    (skewCentroF k a 2).pfaffian = (-1 : R) ^ (k / 2) * (Nat.pell (k + 1) : R) := by
  rw [pfaffian_skewCentroF_eq_signed_lucasU, ha, lucasU_two_neg_one_eq_pell]

/-- For $k \equiv 0, 1 \pmod 4$ and $a^2 = -1$, $\mathrm{Pf}(\mathcal{F}_{2k}(a, 2)) = P_{k+1}$. -/
theorem pfaffian_skewCentroF_pell_of_mod_four_zero_one {R : Type*} [CommRing R] {k : ℕ} {a : R}
    (ha : a ^ 2 = -1) (hk : k % 4 = 0 ∨ k % 4 = 1) :
    (skewCentroF k a 2).pfaffian = (Nat.pell (k + 1) : R) := by
  rw [pfaffian_skewCentroF_pell_of_sq_eq_neg_one k ha, neg_one_pow_div_two_of_mod_four_01 hk,
    one_mul]

/-- For $k \equiv 2, 3 \pmod 4$ and $a^2 = -1$,
$\mathrm{Pf}(\mathcal{F}_{2k}(a, 2)) = -P_{k+1}$. -/
theorem pfaffian_skewCentroF_pell_of_mod_four_two_three {R : Type*} [CommRing R] {k : ℕ} {a : R}
    (ha : a ^ 2 = -1) (hk : k % 4 = 2 ∨ k % 4 = 3) :
    (skewCentroF k a 2).pfaffian = -(Nat.pell (k + 1) : R) := by
  rw [pfaffian_skewCentroF_pell_of_sq_eq_neg_one k ha, neg_one_pow_div_two_of_mod_four_23 hk,
    neg_one_mul]

/-- Pell determinant over any commutative ring with $a^2 = -1$:
$\det(\mathcal{F}_{2k}(a, 2)) = P_{k+1}^2$. -/
theorem det_skewCentroF_pell_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) : (skewCentroF k a 2).det = (Nat.pell (k + 1) : R) ^ 2 := by
  rw [det_skewCentroF_eq_lucasU_sq, ha, lucasU_two_neg_one_eq_pell]

/-- Jacobsthal Pfaffian formula over any commutative ring with $a^2 = -2$:
$\mathrm{Pf}(\mathcal{F}_{2k}(a, 1)) = (-1)^{\lfloor k/2 \rfloor} J_{k+1}$. -/
theorem pfaffian_skewCentroF_jacobsthal_of_sq_eq_neg_two {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -2) :
    (skewCentroF k a 1).pfaffian = (-1 : R) ^ (k / 2) * (Nat.jacobsthal (k + 1) : R) := by
  rw [pfaffian_skewCentroF_eq_signed_lucasU, ha, ← Nat.cast_jacobsthal_eq_lucasU]

/-- For $k \equiv 0, 1 \pmod 4$ and $a^2 = -2$, $\mathrm{Pf}(\mathcal{F}_{2k}(a, 1)) = J_{k+1}$. -/
theorem pfaffian_skewCentroF_jacobsthal_of_mod_four_zero_one {R : Type*} [CommRing R] {k : ℕ}
    {a : R} (ha : a ^ 2 = -2) (hk : k % 4 = 0 ∨ k % 4 = 1) :
    (skewCentroF k a 1).pfaffian = (Nat.jacobsthal (k + 1) : R) := by
  rw [pfaffian_skewCentroF_jacobsthal_of_sq_eq_neg_two k ha,
    neg_one_pow_div_two_of_mod_four_01 hk, one_mul]

/-- For $k \equiv 2, 3 \pmod 4$ and $a^2 = -2$,
$\mathrm{Pf}(\mathcal{F}_{2k}(a, 1)) = -J_{k+1}$. -/
theorem pfaffian_skewCentroF_jacobsthal_of_mod_four_two_three {R : Type*} [CommRing R] {k : ℕ}
    {a : R} (ha : a ^ 2 = -2) (hk : k % 4 = 2 ∨ k % 4 = 3) :
    (skewCentroF k a 1).pfaffian = -(Nat.jacobsthal (k + 1) : R) := by
  rw [pfaffian_skewCentroF_jacobsthal_of_sq_eq_neg_two k ha,
    neg_one_pow_div_two_of_mod_four_23 hk, neg_one_mul]

/-- Jacobsthal determinant over any commutative ring with $a^2 = -2$:
$\det(\mathcal{F}_{2k}(a, 1)) = J_{k+1}^2$. -/
theorem det_skewCentroF_jacobsthal_of_sq_eq_neg_two {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -2) : (skewCentroF k a 1).det = (Nat.jacobsthal (k + 1) : R) ^ 2 := by
  rw [det_skewCentroF_eq_lucasU_sq, ha, ← Nat.cast_jacobsthal_eq_lucasU]

/-- Companion Fibonacci Pfaffian over any commutative ring with $a^2 = -1$:
$\mathrm{Pf}(\mathcal{G}_{2k}(a, 1)) = (-1)^{\lfloor (k+1)/2 \rfloor} F_{k+1}$. -/
theorem pfaffian_skewCentroG_fib_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) :
    (skewCentroG k a 1).pfaffian = (-1 : R) ^ ((k + 1) / 2) * (Nat.fib (k + 1) : R) := by
  rw [pfaffian_skewCentroG_eq_signed_lucasU, ha, LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- Companion Fibonacci determinant over any commutative ring with $a^2 = -1$:
$\det(\mathcal{G}_{2k}(a, 1)) = F_{k+1}^2$. -/
theorem det_skewCentroG_fib_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) : (skewCentroG k a 1).det = (Nat.fib (k + 1) : R) ^ 2 := by
  rw [det_skewCentroG_eq_lucasU_sq, ha, LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- Companion Pell Pfaffian over any commutative ring with $a^2 = -1$:
$\mathrm{Pf}(\mathcal{G}_{2k}(a, 2)) = (-1)^{\lfloor (k+1)/2 \rfloor} P_{k+1}$. -/
theorem pfaffian_skewCentroG_pell_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) :
    (skewCentroG k a 2).pfaffian = (-1 : R) ^ ((k + 1) / 2) * (Nat.pell (k + 1) : R) := by
  rw [pfaffian_skewCentroG_eq_signed_lucasU, ha, lucasU_two_neg_one_eq_pell]

/-- Companion Pell determinant over any commutative ring with $a^2 = -1$:
$\det(\mathcal{G}_{2k}(a, 2)) = P_{k+1}^2$. -/
theorem det_skewCentroG_pell_of_sq_eq_neg_one {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -1) : (skewCentroG k a 2).det = (Nat.pell (k + 1) : R) ^ 2 := by
  rw [det_skewCentroG_eq_lucasU_sq, ha, lucasU_two_neg_one_eq_pell]

/-- Companion Jacobsthal Pfaffian over any commutative ring with $a^2 = -2$:
$\mathrm{Pf}(\mathcal{G}_{2k}(a, 1)) = (-1)^{\lfloor (k+1)/2 \rfloor} J_{k+1}$. -/
theorem pfaffian_skewCentroG_jacobsthal_of_sq_eq_neg_two {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -2) :
    (skewCentroG k a 1).pfaffian =
      (-1 : R) ^ ((k + 1) / 2) * (Nat.jacobsthal (k + 1) : R) := by
  rw [pfaffian_skewCentroG_eq_signed_lucasU, ha, ← Nat.cast_jacobsthal_eq_lucasU]

/-- Companion Jacobsthal determinant over any commutative ring with $a^2 = -2$:
$\det(\mathcal{G}_{2k}(a, 1)) = J_{k+1}^2$. -/
theorem det_skewCentroG_jacobsthal_of_sq_eq_neg_two {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : a ^ 2 = -2) : (skewCentroG k a 1).det = (Nat.jacobsthal (k + 1) : R) ^ 2 := by
  rw [det_skewCentroG_eq_lucasU_sq, ha, ← Nat.cast_jacobsthal_eq_lucasU]

/-! ### Complex Parameter Evaluations -/

/-- Complex Fibonacci Pfaffian $\mathrm{Pf}(\mathcal{F}_{2k}(i, 1)) = (-1)^{\lfloor k/2 \rfloor}
F_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_fib (k : ℕ) :
    (skewCentroF k Complex.I 1).pfaffian = (-1 : ℂ) ^ (k / 2) * (Nat.fib (k + 1) : ℂ) :=
  pfaffian_skewCentroF_fib_of_sq_eq_neg_one k Complex.I_sq

/-- Complex Fibonacci Pfaffian for $k \equiv 0, 1 \pmod 4$:
$\mathrm{Pf}(\mathcal{F}_{2k}(i, 1)) = F_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_fib_mod_four_01 {k : ℕ} (hk : k % 4 = 0 ∨ k % 4 = 1) :
    (skewCentroF k Complex.I 1).pfaffian = (Nat.fib (k + 1) : ℂ) :=
  pfaffian_skewCentroF_fib_of_mod_four_zero_one Complex.I_sq hk

/-- Complex Fibonacci Pfaffian for $k \equiv 2, 3 \pmod 4$:
$\mathrm{Pf}(\mathcal{F}_{2k}(i, 1)) = -F_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_fib_mod_four_23 {k : ℕ} (hk : k % 4 = 2 ∨ k % 4 = 3) :
    (skewCentroF k Complex.I 1).pfaffian = -(Nat.fib (k + 1) : ℂ) :=
  pfaffian_skewCentroF_fib_of_mod_four_two_three Complex.I_sq hk

/-- Complex Fibonacci determinant $\det(\mathcal{F}_{2k}(i, 1)) = F_{k+1}^2$. -/
theorem det_skewCentroF_complex_fib (k : ℕ) :
    (skewCentroF k Complex.I 1).det = (Nat.fib (k + 1) : ℂ) ^ 2 :=
  det_skewCentroF_fib_of_sq_eq_neg_one k Complex.I_sq

/-- Complex Pell Pfaffian $\mathrm{Pf}(\mathcal{F}_{2k}(i, 2)) = (-1)^{\lfloor k/2 \rfloor}
P_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_pell (k : ℕ) :
    (skewCentroF k Complex.I 2).pfaffian = (-1 : ℂ) ^ (k / 2) * (Nat.pell (k + 1) : ℂ) :=
  pfaffian_skewCentroF_pell_of_sq_eq_neg_one k Complex.I_sq

/-- Complex Pell Pfaffian for $k \equiv 0, 1 \pmod 4$:
$\mathrm{Pf}(\mathcal{F}_{2k}(i, 2)) = P_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_pell_mod_four_01 {k : ℕ} (hk : k % 4 = 0 ∨ k % 4 = 1) :
    (skewCentroF k Complex.I 2).pfaffian = (Nat.pell (k + 1) : ℂ) :=
  pfaffian_skewCentroF_pell_of_mod_four_zero_one Complex.I_sq hk

/-- Complex Pell Pfaffian for $k \equiv 2, 3 \pmod 4$:
$\mathrm{Pf}(\mathcal{F}_{2k}(i, 2)) = -P_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_pell_mod_four_23 {k : ℕ} (hk : k % 4 = 2 ∨ k % 4 = 3) :
    (skewCentroF k Complex.I 2).pfaffian = -(Nat.pell (k + 1) : ℂ) :=
  pfaffian_skewCentroF_pell_of_mod_four_two_three Complex.I_sq hk

/-- Complex Pell determinant $\det(\mathcal{F}_{2k}(i, 2)) = P_{k+1}^2$. -/
theorem det_skewCentroF_complex_pell (k : ℕ) :
    (skewCentroF k Complex.I 2).det = (Nat.pell (k + 1) : ℂ) ^ 2 :=
  det_skewCentroF_pell_of_sq_eq_neg_one k Complex.I_sq

/-- Complex Jacobsthal Pfaffian
$\mathrm{Pf}(\mathcal{F}_{2k}(i\sqrt{2}, 1)) = (-1)^{\lfloor k/2 \rfloor} J_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_jacobsthal (k : ℕ) :
    (skewCentroF k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
      (-1 : ℂ) ^ (k / 2) * (Nat.jacobsthal (k + 1) : ℂ) :=
  pfaffian_skewCentroF_jacobsthal_of_sq_eq_neg_two k complex_I_mul_sqrt_two_sq

/-- Complex Jacobsthal Pfaffian for $k \equiv 0, 1 \pmod 4$:
$\mathrm{Pf}(\mathcal{F}_{2k}(i\sqrt{2}, 1)) = J_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_jacobsthal_mod_four_01 {k : ℕ}
    (hk : k % 4 = 0 ∨ k % 4 = 1) :
    (skewCentroF k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
      (Nat.jacobsthal (k + 1) : ℂ) :=
  pfaffian_skewCentroF_jacobsthal_of_mod_four_zero_one complex_I_mul_sqrt_two_sq hk

/-- Complex Jacobsthal Pfaffian for $k \equiv 2, 3 \pmod 4$:
$\mathrm{Pf}(\mathcal{F}_{2k}(i\sqrt{2}, 1)) = -J_{k+1}$. -/
theorem pfaffian_skewCentroF_complex_jacobsthal_mod_four_23 {k : ℕ}
    (hk : k % 4 = 2 ∨ k % 4 = 3) :
    (skewCentroF k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
      -(Nat.jacobsthal (k + 1) : ℂ) :=
  pfaffian_skewCentroF_jacobsthal_of_mod_four_two_three complex_I_mul_sqrt_two_sq hk

/-- Complex Jacobsthal determinant $\det(\mathcal{F}_{2k}(i\sqrt{2}, 1)) = J_{k+1}^2$. -/
theorem det_skewCentroF_complex_jacobsthal (k : ℕ) :
    (skewCentroF k (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal (k + 1) : ℂ) ^ 2 :=
  det_skewCentroF_jacobsthal_of_sq_eq_neg_two k complex_I_mul_sqrt_two_sq

/-- Complex companion Fibonacci Pfaffian:
$\mathrm{Pf}(\mathcal{G}_{2k}(i, 1)) = (-1)^{\lfloor (k+1)/2 \rfloor} F_{k+1}$. -/
theorem pfaffian_skewCentroG_complex_fib (k : ℕ) :
    (skewCentroG k Complex.I 1).pfaffian =
      (-1 : ℂ) ^ ((k + 1) / 2) * (Nat.fib (k + 1) : ℂ) :=
  pfaffian_skewCentroG_fib_of_sq_eq_neg_one k Complex.I_sq

/-- Complex companion Fibonacci determinant $\det(\mathcal{G}_{2k}(i, 1)) = F_{k+1}^2$. -/
theorem det_skewCentroG_complex_fib (k : ℕ) :
    (skewCentroG k Complex.I 1).det = (Nat.fib (k + 1) : ℂ) ^ 2 :=
  det_skewCentroG_fib_of_sq_eq_neg_one k Complex.I_sq

/-- Complex companion Pell Pfaffian:
$\mathrm{Pf}(\mathcal{G}_{2k}(i, 2)) = (-1)^{\lfloor (k+1)/2 \rfloor} P_{k+1}$. -/
theorem pfaffian_skewCentroG_complex_pell (k : ℕ) :
    (skewCentroG k Complex.I 2).pfaffian =
      (-1 : ℂ) ^ ((k + 1) / 2) * (Nat.pell (k + 1) : ℂ) :=
  pfaffian_skewCentroG_pell_of_sq_eq_neg_one k Complex.I_sq

/-- Complex companion Pell determinant $\det(\mathcal{G}_{2k}(i, 2)) = P_{k+1}^2$. -/
theorem det_skewCentroG_complex_pell (k : ℕ) :
    (skewCentroG k Complex.I 2).det = (Nat.pell (k + 1) : ℂ) ^ 2 :=
  det_skewCentroG_pell_of_sq_eq_neg_one k Complex.I_sq

/-- Complex companion Jacobsthal Pfaffian:
$\mathrm{Pf}(\mathcal{G}_{2k}(i\sqrt{2}, 1)) = (-1)^{\lfloor (k+1)/2 \rfloor} J_{k+1}$. -/
theorem pfaffian_skewCentroG_complex_jacobsthal (k : ℕ) :
    (skewCentroG k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
      (-1 : ℂ) ^ ((k + 1) / 2) * (Nat.jacobsthal (k + 1) : ℂ) :=
  pfaffian_skewCentroG_jacobsthal_of_sq_eq_neg_two k complex_I_mul_sqrt_two_sq

/-- Complex companion Jacobsthal determinant:
$\det(\mathcal{G}_{2k}(i\sqrt{2}, 1)) = J_{k+1}^2$. -/
theorem det_skewCentroG_complex_jacobsthal (k : ℕ) :
    (skewCentroG k (Complex.I * (Real.sqrt 2 : ℂ)) 1).det =
      (Nat.jacobsthal (k + 1) : ℂ) ^ 2 :=
  det_skewCentroG_jacobsthal_of_sq_eq_neg_two k complex_I_mul_sqrt_two_sq

/-! ### Table 1: Concrete Pfaffians for $k = 1, \dots, 8$ and General Mod-4 Summary -/

/-- Table 1 (Column 1, $a = i, b = 1$): Pfaffians $\mathrm{Pf}(\mathcal{F}_{2k}(i, 1))$ for
$k = 1, \dots, 8$, equal to $(1, -2, -3, 5, 8, -13, -21, 34)$. -/
theorem table1_fib_cases :
    (skewCentroF 1 Complex.I 1).pfaffian = 1 ∧ (skewCentroF 2 Complex.I 1).pfaffian = -2 ∧
    (skewCentroF 3 Complex.I 1).pfaffian = -3 ∧ (skewCentroF 4 Complex.I 1).pfaffian = 5 ∧
    (skewCentroF 5 Complex.I 1).pfaffian = 8 ∧ (skewCentroF 6 Complex.I 1).pfaffian = -13 ∧
    (skewCentroF 7 Complex.I 1).pfaffian = -21 ∧ (skewCentroF 8 Complex.I 1).pfaffian = 34 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := fib_table_vals
  simp only [pfaffian_skewCentroF_complex_fib, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Table 1 (Column 2, $a = i, b = 2$): Pfaffians $\mathrm{Pf}(\mathcal{F}_{2k}(i, 2))$ for
$k = 1, \dots, 8$, equal to $(2, -5, -12, 29, 70, -169, -408, 985)$. -/
theorem table1_pell_cases :
    (skewCentroF 1 Complex.I 2).pfaffian = 2 ∧ (skewCentroF 2 Complex.I 2).pfaffian = -5 ∧
    (skewCentroF 3 Complex.I 2).pfaffian = -12 ∧ (skewCentroF 4 Complex.I 2).pfaffian = 29 ∧
    (skewCentroF 5 Complex.I 2).pfaffian = 70 ∧ (skewCentroF 6 Complex.I 2).pfaffian = -169 ∧
    (skewCentroF 7 Complex.I 2).pfaffian = -408 ∧ (skewCentroF 8 Complex.I 2).pfaffian = 985 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := pell_table_vals
  simp only [pfaffian_skewCentroF_complex_pell, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Table 1 (Column 3, $a = i\sqrt{2}, b = 1$): Pfaffians
$\mathrm{Pf}(\mathcal{F}_{2k}(i\sqrt{2}, 1))$ for $k = 1, \dots, 8$, equal to
$(1, -3, -5, 11, 21, -43, -85, 171)$. -/
theorem table1_jacobsthal_cases :
    (skewCentroF 1 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = 1 ∧
    (skewCentroF 2 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = -3 ∧
    (skewCentroF 3 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = -5 ∧
    (skewCentroF 4 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = 11 ∧
    (skewCentroF 5 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = 21 ∧
    (skewCentroF 6 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = -43 ∧
    (skewCentroF 7 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = -85 ∧
    (skewCentroF 8 (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian = 171 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := jacobsthal_table_vals
  simp only [pfaffian_skewCentroF_complex_jacobsthal, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Table 1 general $\bmod 4$ summary rows for all $k \in \mathbb{N}$:
when $k \equiv 0, 1 \pmod 4$, the three Pfaffians equal $F_{k+1}, P_{k+1}, J_{k+1}$;
when $k \equiv 2, 3 \pmod 4$, they equal $-F_{k+1}, -P_{k+1}, -J_{k+1}$. -/
theorem table1_summary (k : ℕ) :
    ((k % 4 = 0 ∨ k % 4 = 1) →
      (skewCentroF k Complex.I 1).pfaffian = (Nat.fib (k + 1) : ℂ) ∧
      (skewCentroF k Complex.I 2).pfaffian = (Nat.pell (k + 1) : ℂ) ∧
      (skewCentroF k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
        (Nat.jacobsthal (k + 1) : ℂ)) ∧
    ((k % 4 = 2 ∨ k % 4 = 3) →
      (skewCentroF k Complex.I 1).pfaffian = -(Nat.fib (k + 1) : ℂ) ∧
      (skewCentroF k Complex.I 2).pfaffian = -(Nat.pell (k + 1) : ℂ) ∧
      (skewCentroF k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
        -(Nat.jacobsthal (k + 1) : ℂ)) :=
  ⟨fun hk ↦ ⟨pfaffian_skewCentroF_complex_fib_mod_four_01 hk,
      pfaffian_skewCentroF_complex_pell_mod_four_01 hk,
      pfaffian_skewCentroF_complex_jacobsthal_mod_four_01 hk⟩,
   fun hk ↦ ⟨pfaffian_skewCentroF_complex_fib_mod_four_23 hk,
      pfaffian_skewCentroF_complex_pell_mod_four_23 hk,
      pfaffian_skewCentroF_complex_jacobsthal_mod_four_23 hk⟩⟩

/-- Companion Table 1 $\bmod 4$ summary for $\mathcal{G}_{2k}$:
when $k \equiv 0, 3 \pmod 4$, the three Pfaffians equal $F_{k+1}, P_{k+1}, J_{k+1}$;
when $k \equiv 1, 2 \pmod 4$, they equal $-F_{k+1}, -P_{k+1}, -J_{k+1}$. -/
theorem table1_companion_summary (k : ℕ) :
    ((k % 4 = 0 ∨ k % 4 = 3) →
      (skewCentroG k Complex.I 1).pfaffian = (Nat.fib (k + 1) : ℂ) ∧
      (skewCentroG k Complex.I 2).pfaffian = (Nat.pell (k + 1) : ℂ) ∧
      (skewCentroG k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
        (Nat.jacobsthal (k + 1) : ℂ)) ∧
    ((k % 4 = 1 ∨ k % 4 = 2) →
      (skewCentroG k Complex.I 1).pfaffian = -(Nat.fib (k + 1) : ℂ) ∧
      (skewCentroG k Complex.I 2).pfaffian = -(Nat.pell (k + 1) : ℂ) ∧
      (skewCentroG k (Complex.I * (Real.sqrt 2 : ℂ)) 1).pfaffian =
        -(Nat.jacobsthal (k + 1) : ℂ)) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hs : (-1 : ℂ) ^ ((k + 1) / 2) = 1 :=
      neg_one_pow_div_two_of_mod_four_01 (by omega)
    simp only [pfaffian_skewCentroG_complex_fib, pfaffian_skewCentroG_complex_pell,
      pfaffian_skewCentroG_complex_jacobsthal, hs, one_mul, and_self]
  · have hs : (-1 : ℂ) ^ ((k + 1) / 2) = -1 :=
      neg_one_pow_div_two_of_mod_four_23 (by omega)
    simp only [pfaffian_skewCentroG_complex_fib, pfaffian_skewCentroG_complex_pell,
      pfaffian_skewCentroG_complex_jacobsthal, hs, neg_one_mul, and_self]

/-! ### Table 2: Concrete Determinants for $k = 1, \dots, 8$ and General Row $t$ -/

/-- Table 2 (Column 1, $a = i, b = 1$): numeric determinant values for $k = 1, \dots, 8$,
equal to $(1, 4, 9, 25, 64, 169, 441, 1156)$. -/
theorem table2_fib_cases :
    (skewCentroF 1 Complex.I 1).det = 1 ∧ (skewCentroF 2 Complex.I 1).det = 4 ∧
    (skewCentroF 3 Complex.I 1).det = 9 ∧ (skewCentroF 4 Complex.I 1).det = 25 ∧
    (skewCentroF 5 Complex.I 1).det = 64 ∧ (skewCentroF 6 Complex.I 1).det = 169 ∧
    (skewCentroF 7 Complex.I 1).det = 441 ∧ (skewCentroF 8 Complex.I 1).det = 1156 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := fib_table_vals
  simp only [det_skewCentroF_complex_fib, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Table 2 (Column 2, $a = i, b = 2$): numeric determinant values for $k = 1, \dots, 8$,
equal to $(4, 25, 144, 841, 4900, 28561, 166464, 970225)$. -/
theorem table2_pell_cases :
    (skewCentroF 1 Complex.I 2).det = 4 ∧ (skewCentroF 2 Complex.I 2).det = 25 ∧
    (skewCentroF 3 Complex.I 2).det = 144 ∧ (skewCentroF 4 Complex.I 2).det = 841 ∧
    (skewCentroF 5 Complex.I 2).det = 4900 ∧ (skewCentroF 6 Complex.I 2).det = 28561 ∧
    (skewCentroF 7 Complex.I 2).det = 166464 ∧ (skewCentroF 8 Complex.I 2).det = 970225 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := pell_table_vals
  simp only [det_skewCentroF_complex_pell, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Table 2 (Column 3, $a = i\sqrt{2}, b = 1$): numeric determinant values for $k = 1, \dots, 8$,
equal to $(1, 9, 25, 121, 441, 1849, 7225, 29241)$. -/
theorem table2_jacobsthal_cases :
    (skewCentroF 1 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 1 ∧
    (skewCentroF 2 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 9 ∧
    (skewCentroF 3 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 25 ∧
    (skewCentroF 4 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 121 ∧
    (skewCentroF 5 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 441 ∧
    (skewCentroF 6 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 1849 ∧
    (skewCentroF 7 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 7225 ∧
    (skewCentroF 8 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = 29241 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := jacobsthal_table_vals
  simp only [det_skewCentroF_complex_jacobsthal, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Table 2 symbolic squared values $F_{k+1}^2$, $P_{k+1}^2$, and $J_{k+1}^2$ for all
$k = 1, \dots, 8$. -/
theorem table2_symbolic_cases :
    ((skewCentroF 1 Complex.I 1).det = (Nat.fib 2 : ℂ) ^ 2 ∧
     (skewCentroF 2 Complex.I 1).det = (Nat.fib 3 : ℂ) ^ 2 ∧
     (skewCentroF 3 Complex.I 1).det = (Nat.fib 4 : ℂ) ^ 2 ∧
     (skewCentroF 4 Complex.I 1).det = (Nat.fib 5 : ℂ) ^ 2 ∧
     (skewCentroF 5 Complex.I 1).det = (Nat.fib 6 : ℂ) ^ 2 ∧
     (skewCentroF 6 Complex.I 1).det = (Nat.fib 7 : ℂ) ^ 2 ∧
     (skewCentroF 7 Complex.I 1).det = (Nat.fib 8 : ℂ) ^ 2 ∧
     (skewCentroF 8 Complex.I 1).det = (Nat.fib 9 : ℂ) ^ 2) ∧
    ((skewCentroF 1 Complex.I 2).det = (Nat.pell 2 : ℂ) ^ 2 ∧
     (skewCentroF 2 Complex.I 2).det = (Nat.pell 3 : ℂ) ^ 2 ∧
     (skewCentroF 3 Complex.I 2).det = (Nat.pell 4 : ℂ) ^ 2 ∧
     (skewCentroF 4 Complex.I 2).det = (Nat.pell 5 : ℂ) ^ 2 ∧
     (skewCentroF 5 Complex.I 2).det = (Nat.pell 6 : ℂ) ^ 2 ∧
     (skewCentroF 6 Complex.I 2).det = (Nat.pell 7 : ℂ) ^ 2 ∧
     (skewCentroF 7 Complex.I 2).det = (Nat.pell 8 : ℂ) ^ 2 ∧
     (skewCentroF 8 Complex.I 2).det = (Nat.pell 9 : ℂ) ^ 2) ∧
    ((skewCentroF 1 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 2 : ℂ) ^ 2 ∧
     (skewCentroF 2 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 3 : ℂ) ^ 2 ∧
     (skewCentroF 3 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 4 : ℂ) ^ 2 ∧
     (skewCentroF 4 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 5 : ℂ) ^ 2 ∧
     (skewCentroF 5 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 6 : ℂ) ^ 2 ∧
     (skewCentroF 6 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 7 : ℂ) ^ 2 ∧
     (skewCentroF 7 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 8 : ℂ) ^ 2 ∧
     (skewCentroF 8 (Complex.I * (Real.sqrt 2 : ℂ)) 1).det = (Nat.jacobsthal 9 : ℂ) ^ 2) :=
  ⟨⟨det_skewCentroF_complex_fib 1, det_skewCentroF_complex_fib 2,
      det_skewCentroF_complex_fib 3, det_skewCentroF_complex_fib 4,
      det_skewCentroF_complex_fib 5, det_skewCentroF_complex_fib 6,
      det_skewCentroF_complex_fib 7, det_skewCentroF_complex_fib 8⟩,
   ⟨det_skewCentroF_complex_pell 1, det_skewCentroF_complex_pell 2,
      det_skewCentroF_complex_pell 3, det_skewCentroF_complex_pell 4,
      det_skewCentroF_complex_pell 5, det_skewCentroF_complex_pell 6,
      det_skewCentroF_complex_pell 7, det_skewCentroF_complex_pell 8⟩,
   ⟨det_skewCentroF_complex_jacobsthal 1, det_skewCentroF_complex_jacobsthal 2,
      det_skewCentroF_complex_jacobsthal 3, det_skewCentroF_complex_jacobsthal 4,
      det_skewCentroF_complex_jacobsthal 5, det_skewCentroF_complex_jacobsthal 6,
      det_skewCentroF_complex_jacobsthal 7, det_skewCentroF_complex_jacobsthal 8⟩⟩

/-- Table 2 general row $t$ summary: for all $t \in \mathbb{N}$, the determinants in the three
columns equal $F_{t+1}^2$, $P_{t+1}^2$, and $J_{t+1}^2$. -/
theorem table2_summary (t : ℕ) :
    (skewCentroF t Complex.I 1).det = (Nat.fib (t + 1) : ℂ) ^ 2 ∧
    (skewCentroF t Complex.I 2).det = (Nat.pell (t + 1) : ℂ) ^ 2 ∧
    (skewCentroF t (Complex.I * (Real.sqrt 2 : ℂ)) 1).det =
      (Nat.jacobsthal (t + 1) : ℂ) ^ 2 :=
  ⟨det_skewCentroF_complex_fib t, det_skewCentroF_complex_pell t,
    det_skewCentroF_complex_jacobsthal t⟩

/-- Companion Table 2 general row $t$ summary for $\mathcal{G}_{2t}$: for all $t \in \mathbb{N}$,
the determinants in the three columns equal $F_{t+1}^2$, $P_{t+1}^2$, and $J_{t+1}^2$. -/
theorem table2_companion_summary (t : ℕ) :
    (skewCentroG t Complex.I 1).det = (Nat.fib (t + 1) : ℂ) ^ 2 ∧
    (skewCentroG t Complex.I 2).det = (Nat.pell (t + 1) : ℂ) ^ 2 ∧
    (skewCentroG t (Complex.I * (Real.sqrt 2 : ℂ)) 1).det =
      (Nat.jacobsthal (t + 1) : ℂ) ^ 2 :=
  ⟨det_skewCentroG_complex_fib t, det_skewCentroG_complex_pell t,
    det_skewCentroG_complex_jacobsthal t⟩

end Papers.arxiv_1606_03447
