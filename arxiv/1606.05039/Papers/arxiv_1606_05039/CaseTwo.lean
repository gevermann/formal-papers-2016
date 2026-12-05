module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua You, Yafei Chen, Pingzhi Yuan, and
   Jieqin Shen, "A characterization of arithmetic functions satisfying
   $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$", arXiv:1606.05039v1,
   https://arxiv.org/abs/1606.05039.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1606_05039.Threshold

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Classification for $k = 2$ (`arXiv:1606.05039v1`)

This module formalizes Section 3 ($k = 2$) of Lihua You, Yafei Chen, Pingzhi Yuan, and Jieqin Shen,
*"A characterization of arithmetic functions satisfying $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$"*
(`arXiv:1606.05039v1`), determining the squares $f(3)^2, \dots, f(6)^2$ in terms of $f(1)$ and
$f(2)$, restricting $f(1)$ to $\{0, 1, -1, 1/3, -1/3\}$, classifying all solutions on
$1 \le n \le 6$, and establishing the global classification theorem for $k = 2$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1606_05039.lemma302`: formulas for $f(3)^2, f(4)^2, f(5)^2, f(6)^2$ in terms of
  $f(1)$ and $f(2)$ (Lemma 3.1, Eqs. (3.2)--(3.5)).
- `Papers.arxiv_1606_05039.lemma303`: determination of $f(1) \in \{0, 1, -1, 1/3, -1/3\}$
  (Lemma 3.2).
- `Papers.arxiv_1606_05039.corollary304`: three-family classification on $1 \le n \le 6$ for
  $k = 2$ (Corollary 3.3).
- `Papers.arxiv_1606_05039.theorem301`: proof of `conjecture202At 2` (Theorem 3.4).

## Source correspondence

- `main.tex` (`arXiv:1606.05039v1`, Section 3):
  - Lemma 3.1: `Papers.arxiv_1606_05039.lemma302`.
  - Lemma 3.2: `Papers.arxiv_1606_05039.lemma303`.
  - Corollary 3.3: `Papers.arxiv_1606_05039.corollary304`.
  - Theorem 3.4: `Papers.arxiv_1606_05039.theorem301`.
-/

public section

namespace Papers.arxiv_1606_05039

private lemma eval_eq_two {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 2 f) (u v n : ℕ+)
    (h : (u : ℕ) ^ 2 + 2 * (v : ℕ) ^ 2 = (n : ℕ)) :
    f n = f u ^ 2 + 2 * f v ^ 2 := by
  have hfn := (satisfiesQuadFormEq_iff 2 f).mp hf u v
  have huv : u ^ 2 + 2 * v ^ 2 = n := PNat.coe_injective (by simpa using h)
  rw [huv] at hfn
  simpa using hfn

private lemma pair_eq_two {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 2 f) (u1 v1 u2 v2 : ℕ+)
    (h : (u1 : ℕ) ^ 2 + 2 * (v1 : ℕ) ^ 2 = (u2 : ℕ) ^ 2 + 2 * (v2 : ℕ) ^ 2) :
    f u1 ^ 2 + 2 * f v1 ^ 2 = f u2 ^ 2 + 2 * f v2 ^ 2 := by
  simpa using hf.pair_eq (PNat.coe_injective h)

private lemma pnat_le_six_cases {P : ℕ+ → Prop}
    (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (n : ℕ+) (hn : (n : ℕ) ≤ 6) : P n := by
  have hpos : 1 ≤ (n : ℕ) := n.pos
  interval_cases h : (n : ℕ)
  · exact (PNat.coe_injective (by simpa using h) : n = 1) ▸ h1
  · exact (PNat.coe_injective (by simpa using h) : n = 2) ▸ h2
  · exact (PNat.coe_injective (by simpa using h) : n = 3) ▸ h3
  · exact (PNat.coe_injective (by simpa using h) : n = 4) ▸ h4
  · exact (PNat.coe_injective (by simpa using h) : n = 5) ▸ h5
  · exact (PNat.coe_injective (by simpa using h) : n = 6) ▸ h6

private lemma not_rep_two_of_le_six {n : ℕ+} (hn : (n : ℕ) ≤ 6)
    (hn36 : (n : ℕ) ∉ ({3, 6} : Finset ℕ)) :
    ¬ IsQuadFormRepresented 2 n := by
  refine not_isQuadFormRepresented_of_forall ?_
  have hpos : 1 ≤ (n : ℕ) := n.pos
  interval_cases h : (n : ℕ)
  · decide
  · decide
  · simp_all
  · decide
  · decide
  · simp_all

/-- Lemma 3.1: squares of `f 3`, `f 4`, `f 5`, and `f 6` expressed in terms of `f 1` and `f 2` for
any solution `f : ℕ+ → ℂ` of `f (u ^ 2 + 2 * v ^ 2) = f u ^ 2 + 2 * f v ^ 2`. -/
theorem lemma302 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 2 f) :
    f 3 ^ 2 = 9 * f 1 ^ 4 ∧
    f 4 ^ 2 = (27 * f 1 ^ 4 - 3 * f 1 ^ 2 + 2 * f 2 ^ 2) / 2 ∧
    f 5 ^ 2 = 27 * f 1 ^ 4 - 2 * f 1 ^ 2 ∧
    f 6 ^ 2 = 36 * f 1 ^ 4 - 4 * f 1 ^ 2 + f 2 ^ 2 := by
  have h3 : f 3 = f 1 ^ 2 + 2 * f 1 ^ 2 := eval_eq_two hf 1 1 3 (by decide)
  have hf3 : f 3 ^ 2 = 9 * f 1 ^ 4 := by
    rw [h3]
    ring
  have h27 : f 3 ^ 2 + 2 * f 3 ^ 2 = f 5 ^ 2 + 2 * f 1 ^ 2 :=
    pair_eq_two hf 3 3 5 1 (by decide)
  have hf5 : f 5 ^ 2 = 27 * f 1 ^ 4 - 2 * f 1 ^ 2 := by
    linear_combination -h27 + 3 * hf3
  have h33 : f 1 ^ 2 + 2 * f 4 ^ 2 = f 5 ^ 2 + 2 * f 2 ^ 2 :=
    pair_eq_two hf 1 4 5 2 (by decide)
  have hf4 : f 4 ^ 2 = (27 * f 1 ^ 4 - 3 * f 1 ^ 2 + 2 * f 2 ^ 2) / 2 := by
    field_simp
    linear_combination h33 + hf5
  have h54 : f 2 ^ 2 + 2 * f 5 ^ 2 = f 6 ^ 2 + 2 * f 3 ^ 2 :=
    pair_eq_two hf 2 5 6 3 (by decide)
  have hf6 : f 6 ^ 2 = 36 * f 1 ^ 4 - 4 * f 1 ^ 2 + f 2 ^ 2 := by
    linear_combination -h54 + 2 * hf5 - 2 * hf3
  exact ⟨hf3, hf4, hf5, hf6⟩

private lemma quadForm_two_b_sq_rel {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 2 f) :
    (12 * f 1 ^ 2 - 4) * f 2 ^ 2 = 39 * f 1 ^ 4 - 7 * f 1 ^ 2 := by
  obtain ⟨hf3, _, hf5, hf6⟩ := lemma302 f hf
  have h6 : f 6 = f 2 ^ 2 + 2 * f 1 ^ 2 := eval_eq_two hf 2 1 6 (by decide)
  have h9 : f 9 = f 1 ^ 2 + 2 * f 2 ^ 2 := eval_eq_two hf 1 2 9 (by decide)
  have h51 : f 1 ^ 2 + 2 * f 5 ^ 2 = f 7 ^ 2 + 2 * f 1 ^ 2 :=
    pair_eq_two hf 1 5 7 1 (by decide)
  have h99 : f 1 ^ 2 + 2 * f 7 ^ 2 = f 9 ^ 2 + 2 * f 3 ^ 2 :=
    pair_eq_two hf 1 7 9 3 (by decide)
  have hf6_eq : (f 2 ^ 2 + 2 * f 1 ^ 2) ^ 2 = 36 * f 1 ^ 4 - 4 * f 1 ^ 2 + f 2 ^ 2 := by
    rw [← h6, hf6]
  have hf9_eq : (f 1 ^ 2 + 2 * f 2 ^ 2) ^ 2 = 90 * f 1 ^ 4 - 9 * f 1 ^ 2 := by
    rw [← h9]
    linear_combination -h99 - 2 * h51 + 4 * hf5 - 2 * hf3
  linear_combination 4 * hf6_eq - hf9_eq

/-- Lemma 3.2: for every solution `f : ℕ+ → ℂ` of `f (u ^ 2 + 2 * v ^ 2) = f u ^ 2 + 2 * f v ^ 2`,
the value `f 1` lies in `{0, 1, -1, 1 / 3, -(1 / 3)}`. -/
theorem lemma303 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 2 f) :
    f 1 ∈ ({0, 1, -1, 1 / 3, -(1 / 3)} : Set ℂ) := by
  set a : ℂ := f 1
  set b : ℂ := f 2
  obtain ⟨_, hf4, _, hf6⟩ := lemma302 f hf
  have hb2 : (12 * a ^ 2 - 4) * b ^ 2 = 39 * a ^ 4 - 7 * a ^ 2 :=
    quadForm_two_b_sq_rel hf
  have h6 : f 6 = b ^ 2 + 2 * a ^ 2 := eval_eq_two hf 2 1 6 (by decide)
  have hf6_eq : (b ^ 2 + 2 * a ^ 2) ^ 2 = 36 * a ^ 4 - 4 * a ^ 2 + b ^ 2 := by
    rw [← h6, hf6]
  have hpoly9 :
      9 * (4 * a ^ 2 * (a - 1) * (a + 1) * (3 * a - 1) * (3 * a + 1) * (15 * a ^ 2 - 4)) = 0 := by
    linear_combination
      -4 * (12 * a ^ 2 - 4) ^ 2 * hf6_eq +
      4 * ((12 * a ^ 2 - 4) * b ^ 2 + (39 * a ^ 4 - 7 * a ^ 2) +
        (4 * a ^ 2 - 1) * (12 * a ^ 2 - 4)) * hb2
  have hpoly :
      4 * a ^ 2 * (a - 1) * (a + 1) * (3 * a - 1) * (3 * a + 1) * (15 * a ^ 2 - 4) = 0 := by
    linear_combination hpoly9 / 9
  have h12 : f 12 = b ^ 2 + 2 * b ^ 2 := eval_eq_two hf 2 2 12 (by decide)
  have hf12_a : f 12 ^ 2 = 9 * b ^ 4 := by
    rw [h12]
    ring
  have h108 : f 10 ^ 2 + 2 * b ^ 2 = f 6 ^ 2 + 2 * f 6 ^ 2 :=
    pair_eq_two hf 10 2 6 6 (by decide)
  have h216 : f 4 ^ 2 + 2 * f 10 ^ 2 = f 12 ^ 2 + 2 * f 6 ^ 2 :=
    pair_eq_two hf 4 10 12 6 (by decide)
  have hf12_b : 2 * f 12 ^ 2 = 315 * a ^ 4 - 35 * a ^ 2 + 2 * b ^ 2 := by
    linear_combination -2 * h216 + 4 * h108 + 2 * hf4 + 8 * hf6
  have ha15_ne : 15 * a ^ 2 - 4 ≠ 0 := by
    intro ha15
    have hb15_mul : 12 * (15 * b ^ 2 + 17) = 0 := by
      linear_combination (180 * b ^ 2 - 585 * a ^ 2 - 51) * ha15 - 225 * hb2
    have hb15 : 15 * b ^ 2 + 17 = 0 := by
      linear_combination hb15_mul / 12
    have hfalse : (2772 : ℂ) = 0 := by
      linear_combination -450 * hf12_a + 225 * hf12_b -
        18 * (15 * b ^ 2 - 17) * hb15 +
        (315 * (15 * a ^ 2 + 4) - 525) * ha15 + 30 * hb15
    exact absurd hfalse (by norm_num)
  have hdeg6 : a ^ 2 * (a - 1) * (a + 1) * (3 * a - 1) * (3 * a + 1) = 0 := by
    rcases mul_eq_zero.mp hpoly with hleft | hright
    · linear_combination hleft / 4
    · exact absurd hright ha15_ne
  exact mem_five_of_poly_eq_zero a 3 (by norm_num) hdeg6

/-- Corollary 3.3: local characterization on `1 ≤ n ≤ 6` for solutions `f : ℕ+ → ℂ` of
`f (u ^ 2 + 2 * v ^ 2) = f u ^ 2 + 2 * f v ^ 2`. -/
theorem corollary304 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 2 f) :
    (∀ n : ℕ+, (n : ℕ) ≤ 6 → f n = 0) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 6 →
      if (n : ℕ) ∈ ({3, 6} : Finset ℕ) then f n = ((n : ℕ) : ℂ)
      else f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 6 →
      if (n : ℕ) ∈ ({3, 6} : Finset ℕ) then f n = 1 / 3
      else f n = 1 / 3 ∨ f n = -(1 / 3)) := by
  have ha : f 1 ∈ ({0, 1, -1, 1 / 3, -(1 / 3)} : Set ℂ) := lemma303 f hf
  obtain ⟨_, hf4, hf5, _⟩ := lemma302 f hf
  have h2f4 : 2 * f 4 ^ 2 = 27 * f 1 ^ 4 - 3 * f 1 ^ 2 + 2 * f 2 ^ 2 := by
    linear_combination 2 * hf4
  have h3 : f 3 = 3 * f 1 ^ 2 := by
    rw [eval_eq_two hf 1 1 3 (by decide)]
    ring
  have h6 : f 6 = f 2 ^ 2 + 2 * f 1 ^ 2 := eval_eq_two hf 2 1 6 (by decide)
  have hb2 : (12 * f 1 ^ 2 - 4) * f 2 ^ 2 = 39 * f 1 ^ 4 - 7 * f 1 ^ 2 :=
    quadForm_two_b_sq_rel hf
  have hcases : f 1 = 0 ∨ f 1 ^ 2 = 1 ∨ 9 * f 1 ^ 2 = 1 := by
    rcases ha with h | h | h | h | h <;> rw [h] <;> norm_num
  rcases hcases with ha0 | ha1 | ha9
  · have hb_sq : f 2 ^ 2 = 0 := by
      rw [ha0] at hb2
      linear_combination -hb2 / 4
    have h2 : f 2 = 0 := sq_eq_zero_iff.mp hb_sq
    have h3' : f 3 = 0 := by
      rw [h3, ha0]
      norm_num
    have h4' : f 4 = 0 := sq_eq_zero_iff.mp (by rw [ha0, hb_sq] at hf4; simpa using hf4)
    have h5' : f 5 = 0 := sq_eq_zero_iff.mp (by rw [ha0] at hf5; simpa using hf5)
    have h6' : f 6 = 0 := by
      rw [h6, ha0, hb_sq]
      norm_num
    exact Or.inl (pnat_le_six_cases ha0 h2 h3' h4' h5' h6')
  · have ha4 : f 1 ^ 4 = 1 := by linear_combination (f 1 ^ 2 + 1) * ha1
    have h1 : f 1 = ((1 : ℕ) : ℂ) ∨ f 1 = -((1 : ℕ) : ℂ) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using ha1)
    have hb_sq : f 2 ^ 2 = ((2 : ℕ) : ℂ) ^ 2 := by
      linear_combination (hb2 - (12 * f 2 ^ 2 + 7) * ha1 + 39 * ha4) / 8
    have h2 : f 2 = ((2 : ℕ) : ℂ) ∨ f 2 = -((2 : ℕ) : ℂ) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq
    have h3' : f 3 = ((3 : ℕ) : ℂ) := by
      rw [h3, ha1]
      norm_num
    have h4' : f 4 = ((4 : ℕ) : ℂ) ∨ f 4 = -((4 : ℕ) : ℂ) := by
      refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
      linear_combination (h2f4 + 27 * ha4 - 3 * ha1 + 2 * hb_sq) / 2
    have h5' : f 5 = ((5 : ℕ) : ℂ) ∨ f 5 = -((5 : ℕ) : ℂ) := by
      refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
      linear_combination hf5 + 27 * ha4 - 2 * ha1
    have h6' : f 6 = ((6 : ℕ) : ℂ) := by
      rw [h6, ha1, hb_sq]
      norm_num
    exact Or.inr (Or.inl (pnat_le_six_cases (by simpa using h1) (by simpa using h2)
      (by simpa using h3') (by simpa using h4') (by simpa using h5') (by simpa using h6')))
  · have ha81 : 81 * f 1 ^ 4 = 1 := by linear_combination (9 * f 1 ^ 2 + 1) * ha9
    have ha_sq : f 1 ^ 2 = (1 / 3 : ℂ) ^ 2 := by
      linear_combination ha9 / 9
    have h1 : f 1 = 1 / 3 ∨ f 1 = -(1 / 3) := sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq
    have hb9 : 9 * f 2 ^ 2 = 1 := by
      linear_combination -(27 * hb2 - (36 * f 2 ^ 2 + 21) * ha9 + 13 * ha81) / 8
    have hb_sq : f 2 ^ 2 = (1 / 3 : ℂ) ^ 2 := by
      linear_combination hb9 / 9
    have h2 : f 2 = 1 / 3 ∨ f 2 = -(1 / 3) := sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq
    have h3' : f 3 = 1 / 3 := by
      linear_combination (3 * h3 + ha9) / 3
    have h4' : f 4 = 1 / 3 ∨ f 4 = -(1 / 3) := by
      refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
      linear_combination (9 * h2f4 + 3 * ha81 - 3 * ha9 + 2 * hb9) / 18
    have h5' : f 5 = 1 / 3 ∨ f 5 = -(1 / 3) := by
      refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
      linear_combination (9 * hf5 + 3 * ha81 - 2 * ha9) / 9
    have h6' : f 6 = 1 / 3 := by
      linear_combination (9 * h6 + hb9 + 2 * ha9) / 9
    exact Or.inr (Or.inr (pnat_le_six_cases (by simpa using h1) (by simpa using h2)
      (by simpa using h3') (by simpa using h4') (by simpa using h5') (by simpa using h6')))

/-- Theorem 3.4: global classification of solutions `f : ℕ+ → ℂ` to
`f (u ^ 2 + 2 * v ^ 2) = f u ^ 2 + 2 * f v ^ 2`. -/
theorem theorem301 : conjecture202At 2 := by
  refine (conjecture202At_def 2).mpr fun f hf ↦ ?_
  refine theorem201_or 2 le_rfl f hf ?_
  rcases corollary304 f hf with hzero | hlin | hrec
  · exact Or.inl fun n hn ↦ hzero n (by simpa using hn)
  · refine Or.inr (Or.inl fun n hn ↦ ?_)
    have hn6 : (n : ℕ) ≤ 6 := by simpa using hn
    have hn' := hlin n hn6
    split_ifs at hn' with hmem
    · exact isQuadFormLinearAt_of_eq hn'
    · exact isQuadFormLinearAt_of_not_rep (not_rep_two_of_le_six hn6 hmem) hn'
  · refine Or.inr (Or.inr fun n hn ↦ ?_)
    have hn6 : (n : ℕ) ≤ 6 := by simpa using hn
    have hn' := hrec n hn6
    have hthird : (1 / 3 : ℂ) = 1 / ((((2 : ℕ+) : ℕ) : ℂ) + 1) := by norm_num
    split_ifs at hn' with hmem
    · exact isQuadFormReciprocalAt_of_eq (hn'.trans hthird)
    · rw [hthird] at hn'
      exact isQuadFormReciprocalAt_of_not_rep (not_rep_two_of_le_six hn6 hmem) hn'

end Papers.arxiv_1606_05039
