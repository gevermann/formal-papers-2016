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
# Sections 4 and 5: Classification for $k = 3$ and $k = 4$ (`arXiv:1606.05039v1`)

This module formalizes Sections 4 ($k = 3$) and 5 ($k = 4$) of Lihua You, Yafei Chen, Pingzhi Yuan,
and Jieqin Shen, *"A characterization of arithmetic functions satisfying
$f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$"* (`arXiv:1606.05039v1`), determining the polynomial relations
for $f(3)^2, \dots, f(7)^2$ (and $f(8)^2$ for $k = 4$) in terms of $f(1)$ and $f(2)$, solving for
$f(1)$, classifying solutions on the initial intervals $1 \le n \le 7$ and $1 \le n \le 8$, and
deducing the full classification conjecture at $k = 3$ and $k = 4$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1606_05039.lemma402`: quadratic formulas for $f(3)^2, \dots, f(7)^2$ when $k = 3$
  (Lemma 4.1, Eqs. (4.2)--(4.6)).
- `Papers.arxiv_1606_05039.lemma403`: determination of $f(1) \in \{0, 1, -1, 1/4, -1/4\}$ when
  $k = 3$ (Lemma 4.2).
- `Papers.arxiv_1606_05039.corollary404`: classification of $f(n)$ for $1 \le n \le 7$ when
  $k = 3$ (Corollary 4.3).
- `Papers.arxiv_1606_05039.theorem401`: proof of `conjecture202At 3` (Theorem 4.4).
- `Papers.arxiv_1606_05039.lemma502`: quadratic formulas for $f(3)^2, \dots, f(8)^2$ when $k = 4$
  (Lemma 5.1, Eqs. (4.2)--(4.6) and (5.2)).
- `Papers.arxiv_1606_05039.lemma503`: determination of $f(1) \in \{0, 1, -1, 1/5, -1/5\}$ when
  $k = 4$ (Lemma 5.2).
- `Papers.arxiv_1606_05039.corollary504`: classification of $f(n)$ for $1 \le n \le 8$ when
  $k = 4$ (Corollary 5.3).
- `Papers.arxiv_1606_05039.theorem501`: proof of `conjecture202At 4` (Theorem 5.4).

## Source correspondence

- `main.tex` (`arXiv:1606.05039v1`, Sections 4 and 5):
  - Lemma 4.1: `Papers.arxiv_1606_05039.lemma402`.
  - Lemma 4.2: `Papers.arxiv_1606_05039.lemma403`.
  - Corollary 4.3: `Papers.arxiv_1606_05039.corollary404`.
  - Theorem 4.4: `Papers.arxiv_1606_05039.theorem401`.
  - Lemma 5.1: `Papers.arxiv_1606_05039.lemma502`.
  - Lemma 5.2: `Papers.arxiv_1606_05039.lemma503`.
  - Corollary 5.3: `Papers.arxiv_1606_05039.corollary504`.
  - Theorem 5.4: `Papers.arxiv_1606_05039.theorem501`.
-/

public section

namespace Papers.arxiv_1606_05039

/-! ### Shared Algebraic and Threshold Helpers -/

private lemma eval_one_add_k {k m : ℕ+} {c : ℂ} {f : ℕ+ → ℂ}
    (hf : satisfiesQuadFormEq k f) (hm : 1 + k = m)
    (hc : 1 + ((k : ℕ) : ℂ) = c) :
    f m = c * f 1 ^ 2 := by
  have h := hf 1 1
  have harg : (1 : ℕ+) ^ 2 + k * 1 ^ 2 = m :=
    hm ▸ PNat.coe_injective (by dsimp; ring)
  rw [harg] at h
  linear_combination h + f 1 ^ 2 * hc

private lemma eval_four_add_k {k m : ℕ+} {c : ℂ} {f : ℕ+ → ℂ}
    (hf : satisfiesQuadFormEq k f) (hm : 4 + k = m)
    (hc : ((k : ℕ) : ℂ) = c) :
    f m = f 2 ^ 2 + c * f 1 ^ 2 := by
  have h := hf 2 1
  have harg : (2 : ℕ+) ^ 2 + k * 1 ^ 2 = m :=
    hm ▸ PNat.coe_injective (by dsimp; ring)
  rw [harg, hc] at h
  linear_combination h

private lemma eval_four_add_four_mul_k {k m : ℕ+} {c : ℂ} {f : ℕ+ → ℂ}
    (hf : satisfiesQuadFormEq k f) (hm : 4 + 4 * k = m)
    (hc : 1 + ((k : ℕ) : ℂ) = c) :
    f m = c * f 2 ^ 2 := by
  have h := hf 2 2
  have harg : (2 : ℕ+) ^ 2 + k * 2 ^ 2 = m :=
    hm ▸ PNat.coe_injective (by dsimp; ring)
  rw [harg] at h
  linear_combination h + f 2 ^ 2 * hc

private lemma mem_five_of_scaled_poly_mul_ne_zero (a m s q : ℂ)
    (hm : m ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0)
    (h : s * a ^ 2 * (a - 1) * (a + 1) * (m * a - 1) * (m * a + 1) * q = 0) :
    a ∈ ({0, 1, -1, 1 / m, -(1 / m)} : Set ℂ) := by
  obtain h1 | hq0 := mul_eq_zero.mp h
  · have hmul : s * (a ^ 2 * (a - 1) * (a + 1) * (m * a - 1) * (m * a + 1)) = 0 := by
      linear_combination h1
    exact mem_five_of_poly_eq_zero a m hm ((mul_eq_zero.mp hmul).resolve_left hs)
  · exact absurd hq0 hq

private lemma trichotomy_of_mem_five (a r : ℂ)
    (ha : a ∈ ({0, 1, -1, r, -r} : Set ℂ)) :
    a = 0 ∨ a ^ 2 = 1 ∨ a ^ 2 = r ^ 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr (by ring))

private lemma ite_linear_of_sq_eq {f : ℕ+ → ℂ} {n : ℕ+} {rep : Finset ℕ}
    (hmem : (n : ℕ) ∉ rep) (hsq : f n ^ 2 = ((n : ℕ) : ℂ) ^ 2) :
    if (n : ℕ) ∈ rep then f n = ((n : ℕ) : ℂ)
    else f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ) := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma ite_reciprocal_of_sq_eq {f : ℕ+ → ℂ} {n : ℕ+} {rep : Finset ℕ} {r : ℂ}
    (hmem : (n : ℕ) ∉ rep) (hsq : f n ^ 2 = r ^ 2) :
    if (n : ℕ) ∈ rep then f n = r else f n = r ∨ f n = -r := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma pnat_eq_of_le_seven {n : ℕ+} (hn : (n : ℕ) ≤ 7) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
  rcases n with ⟨m, hm⟩
  change m ≤ 7 at hn
  interval_cases m <;> simp

private lemma pnat_eq_of_le_eight {n : ℕ+} (hn : (n : ℕ) ≤ 8) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
  rcases n with ⟨m, hm⟩
  change m ≤ 8 at hn
  interval_cases m <;> simp

private theorem conjecture202At_of_threshold_cases (k : ℕ+) (hk : 2 ≤ (k : ℕ))
    (A : ℕ) (hA : thresholdA k = A) (rep : Finset ℕ)
    (hnotrep : ∀ n : ℕ+, (n : ℕ) ≤ A → (n : ℕ) ∉ rep → ¬ IsQuadFormRepresented k n)
    (hcor : ∀ f : ℕ+ → ℂ, satisfiesQuadFormEq k f →
      (∀ n : ℕ+, (n : ℕ) ≤ A → f n = 0) ∨
      (∀ n : ℕ+, (n : ℕ) ≤ A →
        if (n : ℕ) ∈ rep then f n = ((n : ℕ) : ℂ)
        else f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∨
      (∀ n : ℕ+, (n : ℕ) ≤ A →
        if (n : ℕ) ∈ rep then f n = 1 / (((k : ℕ) : ℂ) + 1)
        else f n = 1 / (((k : ℕ) : ℂ) + 1) ∨
          f n = -(1 / (((k : ℕ) : ℂ) + 1)))) :
    conjecture202At k := by
  rw [conjecture202At_def]
  intro f hf
  refine theorem201_or k hk f hf ?_
  rcases hcor f hf with h0 | hlin | hrec
  · exact Or.inl fun n hn ↦ h0 n (hA ▸ hn)
  · refine Or.inr (Or.inl fun n hn ↦ ?_)
    have hnA : (n : ℕ) ≤ A := hA ▸ hn
    have hfn := hlin n hnA
    split_ifs at hfn with hmem
    · exact isQuadFormLinearAt_of_eq hfn
    · exact isQuadFormLinearAt_of_not_rep (hnotrep n hnA hmem) hfn
  · refine Or.inr (Or.inr fun n hn ↦ ?_)
    have hnA : (n : ℕ) ≤ A := hA ▸ hn
    have hfn := hrec n hnA
    split_ifs at hfn with hmem
    · exact isQuadFormReciprocalAt_of_eq hfn
    · exact isQuadFormReciprocalAt_of_not_rep (hnotrep n hnA hmem) hfn

/-! ### Section 4: The Case $k = 3$ -/

/-- Lemma 4.1: quadratic expressions for `f 3 ^ 2`, `f 4 ^ 2`, `f 5 ^ 2`, `f 6 ^ 2`, and `f 7 ^ 2`
in terms of `f 1` and `f 2` for any solution `f : ℕ+ → ℂ` of
`f (u ^ 2 + 3 * v ^ 2) = f u ^ 2 + 3 * f v ^ 2`. -/
theorem lemma402 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 3 f) :
    let a := f 1
    let b := f 2
    f 3 ^ 2 = (8 * b ^ 2 - 5 * a ^ 2) / 3 ∧
      f 4 ^ 2 = 5 * b ^ 2 - 4 * a ^ 2 ∧
      f 5 ^ 2 = 8 * b ^ 2 - 7 * a ^ 2 ∧
      f 6 ^ 2 = (35 * b ^ 2 - 32 * a ^ 2) / 3 ∧
      f 7 ^ 2 = 16 * b ^ 2 - 15 * a ^ 2 := by
  intro a b
  have e28a := hf.pair_eq (u1 := 5) (v1 := 1) (u2 := 1) (v2 := 3) (by decide)
  have e28b := hf.pair_eq (u1 := 1) (v1 := 3) (u2 := 4) (v2 := 2) (by decide)
  have e52 := hf.pair_eq (u1 := 2) (v1 := 4) (u2 := 5) (v2 := 3) (by decide)
  have e84 := hf.pair_eq (u1 := 6) (v1 := 4) (u2 := 3) (v2 := 5) (by decide)
  have e124 := hf.pair_eq (u1 := 7) (v1 := 5) (u2 := 4) (v2 := 6) (by decide)
  change f 5 ^ 2 + 3 * a ^ 2 = a ^ 2 + 3 * f 3 ^ 2 at e28a
  change a ^ 2 + 3 * f 3 ^ 2 = f 4 ^ 2 + 3 * b ^ 2 at e28b
  change b ^ 2 + 3 * f 4 ^ 2 = f 5 ^ 2 + 3 * f 3 ^ 2 at e52
  change f 6 ^ 2 + 3 * f 4 ^ 2 = f 3 ^ 2 + 3 * f 5 ^ 2 at e84
  change f 7 ^ 2 + 3 * f 5 ^ 2 = f 4 ^ 2 + 3 * f 6 ^ 2 at e124
  have h3 : f 3 ^ 2 = (8 * b ^ 2 - 5 * a ^ 2) / 3 := by
    field_simp
    linear_combination e52 + 3 * e28b + e28a
  have h4 : f 4 ^ 2 = 5 * b ^ 2 - 4 * a ^ 2 := by
    linear_combination 3 * h3 - e28b
  have h5 : f 5 ^ 2 = 8 * b ^ 2 - 7 * a ^ 2 := by
    linear_combination e28a + 3 * h3
  have h6 : f 6 ^ 2 = (35 * b ^ 2 - 32 * a ^ 2) / 3 := by
    field_simp
    linear_combination 3 * e84 + 3 * h3 + 9 * h5 - 9 * h4
  have h7 : f 7 ^ 2 = 16 * b ^ 2 - 15 * a ^ 2 := by
    linear_combination e124 + h4 + 3 * h6 - 3 * h5
  exact ⟨h3, h4, h5, h6, h7⟩

private lemma k3_five_mul_b_sq (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 3 f) :
    5 * f 2 ^ 2 = 16 * f 1 ^ 4 + 4 * f 1 ^ 2 := by
  have h4 : f 4 = 4 * f 1 ^ 2 := eval_one_add_k hf rfl (by norm_num)
  have h4sq := (lemma402 f hf).2.1
  rw [h4] at h4sq
  linear_combination -h4sq

/-- Lemma 4.2: for any solution `f : ℕ+ → ℂ` of `f (u ^ 2 + 3 * v ^ 2) = f u ^ 2 + 3 * f v ^ 2`,
we have `f 1 ∈ {0, 1, -1, 1 / 4, -(1 / 4)}`. -/
theorem lemma403 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 3 f) :
    f 1 ∈ ({0, 1, -1, 1 / 4, -(1 / 4)} : Set ℂ) := by
  obtain ⟨_, h4_lem, _, h6, h7⟩ := lemma402 f hf
  have h16 : f 16 = 4 * f 2 ^ 2 := eval_four_add_four_mul_k hf rfl (by norm_num)
  have hf7 : f 7 = f 2 ^ 2 + 3 * f 1 ^ 2 := eval_four_add_k hf rfl (by norm_num)
  have hb2_raw := k3_five_mul_b_sq f hf
  have e112 := hf.pair_eq (u1 := 10) (v1 := 2) (u2 := 2) (v2 := 6) (by decide)
  have e208 := hf.pair_eq (u1 := 14) (v1 := 2) (u2 := 10) (v2 := 6) (by decide)
  have e304 := hf.pair_eq (u1 := 16) (v1 := 4) (u2 := 14) (v2 := 6) (by decide)
  obtain ⟨a, ha⟩ : ∃ a, f 1 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, f 2 = b := ⟨_, rfl⟩
  rw [ha] at h4_lem h6 h7 hf7 hb2_raw ⊢
  rw [hb] at h4_lem h6 h7 h16 hf7 hb2_raw e112 e208
  have hb2 : 5 * b ^ 2 - (16 * a ^ 4 + 4 * a ^ 2) = 0 := sub_eq_zero.mpr hb2_raw
  have h16sq : f 16 ^ 2 = 16 * b ^ 4 := by rw [h16]; ring
  change f 10 ^ 2 + 3 * b ^ 2 = b ^ 2 + 3 * f 6 ^ 2 at e112
  change f 14 ^ 2 + 3 * b ^ 2 = f 10 ^ 2 + 3 * f 6 ^ 2 at e208
  change f 16 ^ 2 + 3 * f 4 ^ 2 = f 14 ^ 2 + 3 * f 6 ^ 2 at e304
  have h16_lin : f 16 ^ 2 = 85 * b ^ 2 - 84 * a ^ 2 := by
    linear_combination e304 + e208 + e112 + 9 * h6 - 3 * h4_lem
  have hb4 : 85 * b ^ 2 - 84 * a ^ 2 - 16 * b ^ 4 = 0 := by
    linear_combination -h16_lin + h16sq
  have hpoly : -16 * a ^ 2 * (a - 1) * (a + 1) * (4 * a - 1) * (4 * a + 1) *
      (16 * a ^ 2 + 25) = 0 := by
    linear_combination 25 * hb4 + (16 * (5 * b ^ 2 + 16 * a ^ 4 + 4 * a ^ 2) - 425) * hb2
  refine mem_five_of_scaled_poly_mul_ne_zero a 4 (-16) (16 * a ^ 2 + 25)
    (by norm_num) (by norm_num) (fun hq ↦ ?_) hpoly
  have ha2 : 16 * a ^ 2 = -25 := eq_neg_of_add_eq_zero_left hq
  have hb2_val : 16 * b ^ 2 = 105 := by
    have hmul : 80 * b ^ 2 = 525 := by
      linear_combination 16 * hb2 + (16 * a ^ 2 - 21) * ha2
    linear_combination (1 / 5 : ℂ) * hmul
  have h7eq : (b ^ 2 + 3 * a ^ 2) ^ 2 = 16 * b ^ 2 - 15 * a ^ 2 := by
    rw [← hf7]
    exact h7
  have hcontra : (32880 : ℂ) = 900 := by
    linear_combination -256 * h7eq + (16 * b ^ 2 + 48 * a ^ 2 + 30) * (hb2_val + 3 * ha2) -
      16 * (16 * hb2_val - 15 * ha2)
  norm_num at hcontra

/-- Corollary 4.3: classification on the initial segment `1 ≤ n ≤ 7` for `k = 3`; every solution
`f : ℕ+ → ℂ` of `f (u ^ 2 + 3 * v ^ 2) = f u ^ 2 + 3 * f v ^ 2` vanishes identically on
`1 ≤ n ≤ 7`, agrees with the linear family with positive signs on `{4, 7}`, or agrees with the
`1 / 4` reciprocal family with positive signs on `{4, 7}`. -/
theorem corollary404 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 3 f) :
    (∀ n : ℕ+, (n : ℕ) ≤ 7 → f n = 0) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 7 →
      if (n : ℕ) ∈ ({4, 7} : Finset ℕ) then f n = ((n : ℕ) : ℂ)
      else f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 7 →
      if (n : ℕ) ∈ ({4, 7} : Finset ℕ) then f n = 1 / 4
      else f n = 1 / 4 ∨ f n = -(1 / 4)) := by
  obtain ⟨h3, _, h5, h6, _⟩ := lemma402 f hf
  have hb2 := k3_five_mul_b_sq f hf
  have h4 : f 4 = 4 * f 1 ^ 2 := eval_one_add_k hf rfl (by norm_num)
  have h7 : f 7 = f 2 ^ 2 + 3 * f 1 ^ 2 := eval_four_add_k hf rfl (by norm_num)
  rcases trichotomy_of_mem_five (f 1) (1 / 4) (lemma403 f hf) with ha0 | ha1 | har
  · have hb0 : f 2 = 0 := by
      rw [ha0] at hb2
      exact sq_eq_zero_iff.mp (by linear_combination (1 / 5 : ℂ) * hb2)
    refine Or.inl fun n hn ↦ ?_
    rcases pnat_eq_of_le_seven hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha0
    · exact hb0
    · exact sq_eq_zero_iff.mp (by rw [h3, ha0, hb0]; norm_num)
    · rw [h4, ha0]; norm_num
    · exact sq_eq_zero_iff.mp (by rw [h5, ha0, hb0]; norm_num)
    · exact sq_eq_zero_iff.mp (by rw [h6, ha0, hb0]; norm_num)
    · rw [h7, ha0, hb0]; norm_num
  · have hb : f 2 ^ 2 = 4 := by
      linear_combination (1 / 5 : ℂ) * (hb2 + (16 * f 1 ^ 2 + 20) * ha1)
    refine Or.inr (Or.inl fun n hn ↦ ?_)
    rcases pnat_eq_of_le_seven hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ite_linear_of_sq_eq (by decide) (by simpa using ha1)
    · exact ite_linear_of_sq_eq (by decide) (by rw [hb]; norm_num)
    · exact ite_linear_of_sq_eq (by decide) (by rw [h3, ha1, hb]; norm_num)
    · simp [h4, ha1]
    · exact ite_linear_of_sq_eq (by decide) (by rw [h5, ha1, hb]; norm_num)
    · exact ite_linear_of_sq_eq (by decide) (by rw [h6, ha1, hb]; norm_num)
    · simp [h7, ha1, hb]; norm_num
  · have hb : f 2 ^ 2 = (1 / 4 : ℂ) ^ 2 := by
      linear_combination (1 / 5 : ℂ) * (hb2 + (16 * f 1 ^ 2 + 5) * har)
    refine Or.inr (Or.inr fun n hn ↦ ?_)
    rcases pnat_eq_of_le_seven hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ite_reciprocal_of_sq_eq (by decide) har
    · exact ite_reciprocal_of_sq_eq (by decide) hb
    · exact ite_reciprocal_of_sq_eq (by decide) (by rw [h3, har, hb]; norm_num)
    · simp [h4, har]; norm_num
    · exact ite_reciprocal_of_sq_eq (by decide) (by rw [h5, har, hb]; norm_num)
    · exact ite_reciprocal_of_sq_eq (by decide) (by rw [h6, har, hb]; norm_num)
    · simp [h7, har, hb]; norm_num

/-- Theorem 4.4: main classification theorem for `k = 3`; every solution `f : ℕ+ → ℂ` of
`f (u ^ 2 + 3 * v ^ 2) = f u ^ 2 + 3 * f v ^ 2` belongs globally to the zero family, the linear
family, or the `1 / 4` reciprocal family. -/
theorem theorem401 : conjecture202At 3 := by
  refine conjecture202At_of_threshold_cases 3 (by decide) 7 thresholdA_three {4, 7} ?_ ?_
  · intro n hn hmem
    refine not_isQuadFormRepresented_of_forall ?_
    rcases pnat_eq_of_le_seven hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (by decide) hmem | decide
  · intro f hf
    have hdiv : (1 : ℂ) / ((((3 : ℕ+) : ℕ) : ℂ) + 1) = 1 / 4 := by norm_num
    rw [hdiv]
    exact corollary404 f hf

/-! ### Section 5: The Case $k = 4$ -/

/-- Lemma 5.1: quadratic expressions for `f 3 ^ 2`, `f 4 ^ 2`, `f 5 ^ 2`, `f 6 ^ 2`, `f 7 ^ 2`,
and `f 8 ^ 2` in terms of `f 1` and `f 2` for any solution `f : ℕ+ → ℂ` of
`f (u ^ 2 + 4 * v ^ 2) = f u ^ 2 + 4 * f v ^ 2`. -/
theorem lemma502 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 4 f) :
    let a := f 1
    let b := f 2
    f 3 ^ 2 = (8 * b ^ 2 - 5 * a ^ 2) / 3 ∧
      f 4 ^ 2 = 5 * b ^ 2 - 4 * a ^ 2 ∧
      f 5 ^ 2 = 8 * b ^ 2 - 7 * a ^ 2 ∧
      f 6 ^ 2 = (35 * b ^ 2 - 32 * a ^ 2) / 3 ∧
      f 7 ^ 2 = 16 * b ^ 2 - 15 * a ^ 2 ∧
      f 8 ^ 2 = 21 * b ^ 2 - 20 * a ^ 2 := by
  intro a b
  have e20 := hf.pair_eq (u1 := 4) (v1 := 1) (u2 := 2) (v2 := 2) (by decide)
  have e65 := hf.pair_eq (u1 := 7) (v1 := 2) (u2 := 1) (v2 := 4) (by decide)
  have e68 := hf.pair_eq (u1 := 8) (v1 := 1) (u2 := 2) (v2 := 4) (by decide)
  have e200 := hf.pair_eq (u1 := 10) (v1 := 5) (u2 := 2) (v2 := 7) (by decide)
  have e104 := hf.pair_eq (u1 := 10) (v1 := 1) (u2 := 2) (v2 := 5) (by decide)
  have e100 := hf.pair_eq (u1 := 6) (v1 := 4) (u2 := 8) (v2 := 3) (by decide)
  have e265 := hf.pair_eq (u1 := 3) (v1 := 8) (u2 := 11) (v2 := 6) (by decide)
  have e125 := hf.pair_eq (u1 := 11) (v1 := 1) (u2 := 5) (v2 := 5) (by decide)
  change f 4 ^ 2 + 4 * a ^ 2 = b ^ 2 + 4 * b ^ 2 at e20
  change f 7 ^ 2 + 4 * b ^ 2 = a ^ 2 + 4 * f 4 ^ 2 at e65
  change f 8 ^ 2 + 4 * a ^ 2 = b ^ 2 + 4 * f 4 ^ 2 at e68
  change f 10 ^ 2 + 4 * f 5 ^ 2 = b ^ 2 + 4 * f 7 ^ 2 at e200
  change f 10 ^ 2 + 4 * a ^ 2 = b ^ 2 + 4 * f 5 ^ 2 at e104
  change f 6 ^ 2 + 4 * f 4 ^ 2 = f 8 ^ 2 + 4 * f 3 ^ 2 at e100
  change f 3 ^ 2 + 4 * f 8 ^ 2 = f 11 ^ 2 + 4 * f 6 ^ 2 at e265
  change f 11 ^ 2 + 4 * a ^ 2 = f 5 ^ 2 + 4 * f 5 ^ 2 at e125
  have h4 : f 4 ^ 2 = 5 * b ^ 2 - 4 * a ^ 2 := by
    linear_combination e20
  have h7 : f 7 ^ 2 = 16 * b ^ 2 - 15 * a ^ 2 := by
    linear_combination e65 + 4 * h4
  have h8 : f 8 ^ 2 = 21 * b ^ 2 - 20 * a ^ 2 := by
    linear_combination e68 + 4 * h4
  have h5 : f 5 ^ 2 = 8 * b ^ 2 - 7 * a ^ 2 := by
    linear_combination (1 / 8 : ℂ) * (e200 - e104 + 4 * h7)
  have h3 : f 3 ^ 2 = (8 * b ^ 2 - 5 * a ^ 2) / 3 := by
    field_simp
    linear_combination (1 / 5 : ℂ) * (-4 * e100 - e265 - e125 + 16 * h4 - 5 * h5)
  have h6 : f 6 ^ 2 = (35 * b ^ 2 - 32 * a ^ 2) / 3 := by
    field_simp
    linear_combination 3 * e100 + 3 * h8 + 12 * h3 - 12 * h4
  exact ⟨h3, h4, h5, h6, h7, h8⟩

private lemma k4_eight_mul_b_sq (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 4 f) :
    8 * f 2 ^ 2 = 25 * f 1 ^ 4 + 7 * f 1 ^ 2 := by
  have h5 : f 5 = 5 * f 1 ^ 2 := eval_one_add_k hf rfl (by norm_num)
  have h5sq := (lemma502 f hf).2.2.1
  rw [h5] at h5sq
  linear_combination -h5sq

/-- Lemma 5.2: for any solution `f : ℕ+ → ℂ` of `f (u ^ 2 + 4 * v ^ 2) = f u ^ 2 + 4 * f v ^ 2`,
we have `f 1 ∈ {0, 1, -1, 1 / 5, -(1 / 5)}`. -/
theorem lemma503 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 4 f) :
    f 1 ∈ ({0, 1, -1, 1 / 5, -(1 / 5)} : Set ℂ) := by
  set a := f 1
  set b := f 2
  obtain ⟨_, _, h5, _, _, h8⟩ := lemma502 f hf
  have hb2 : 8 * b ^ 2 - (25 * a ^ 4 + 7 * a ^ 2) = 0 :=
    sub_eq_zero.mpr (k4_eight_mul_b_sq f hf)
  have e404 := hf.pair_eq (u1 := 20) (v1 := 1) (u2 := 2) (v2 := 10) (by decide)
  have e104 := hf.pair_eq (u1 := 10) (v1 := 1) (u2 := 2) (v2 := 5) (by decide)
  have h20 : f 20 = 5 * b ^ 2 := eval_four_add_four_mul_k hf rfl (by norm_num)
  have h20sq : f 20 ^ 2 = 25 * b ^ 4 := by rw [h20]; ring
  change f 20 ^ 2 + 4 * a ^ 2 = b ^ 2 + 4 * f 10 ^ 2 at e404
  change f 10 ^ 2 + 4 * a ^ 2 = b ^ 2 + 4 * f 5 ^ 2 at e104
  have h20_lin : f 20 ^ 2 = 133 * b ^ 2 - 132 * a ^ 2 := by
    linear_combination e404 + 4 * e104 + 16 * h5
  have hb4 : 133 * b ^ 2 - 132 * a ^ 2 - 25 * b ^ 4 = 0 := by
    linear_combination -h20_lin + h20sq
  have hpoly : -125 * a ^ 2 * (a - 1) * (a + 1) * (5 * a - 1) * (5 * a + 1) *
      (5 * a ^ 2 + 8) = 0 := by
    linear_combination 64 * hb4 + (25 * (8 * b ^ 2 + 25 * a ^ 4 + 7 * a ^ 2) - 1064) * hb2
  refine mem_five_of_scaled_poly_mul_ne_zero a 5 (-125) (5 * a ^ 2 + 8)
    (by norm_num) (by norm_num) (fun hq ↦ ?_) hpoly
  have ha2 : 5 * a ^ 2 = -8 := eq_neg_of_add_eq_zero_left hq
  have hb2_val : 5 * b ^ 2 = 33 := by
    have hmul : 40 * b ^ 2 = 264 := by
      linear_combination 5 * hb2 + (5 * (5 * a ^ 2) - 33) * ha2
    linear_combination (1 / 8 : ℂ) * hmul
  have hf8 : f 8 = b ^ 2 + 4 * a ^ 2 := eval_four_add_k hf rfl (by norm_num)
  have h8eq : (b ^ 2 + 4 * a ^ 2) ^ 2 = 21 * b ^ 2 - 20 * a ^ 2 := by
    rw [← hf8]
    exact h8
  have hcontra : (4265 : ℂ) = 1 := by
    linear_combination -25 * h8eq + (5 * b ^ 2 + 20 * a ^ 2 + 1) * (hb2_val + 4 * ha2) -
      5 * (21 * hb2_val - 20 * ha2)
  norm_num at hcontra

/-- Corollary 5.3: classification on the initial segment `1 ≤ n ≤ 8` for `k = 4`; every solution
`f : ℕ+ → ℂ` of `f (u ^ 2 + 4 * v ^ 2) = f u ^ 2 + 4 * f v ^ 2` vanishes identically on
`1 ≤ n ≤ 8`, agrees with the linear family with positive signs on `{5, 8}`, or agrees with the
`1 / 5` reciprocal family with positive signs on `{5, 8}`. -/
theorem corollary504 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 4 f) :
    (∀ n : ℕ+, (n : ℕ) ≤ 8 → f n = 0) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 8 →
      if (n : ℕ) ∈ ({5, 8} : Finset ℕ) then f n = ((n : ℕ) : ℂ)
      else f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 8 →
      if (n : ℕ) ∈ ({5, 8} : Finset ℕ) then f n = 1 / 5
      else f n = 1 / 5 ∨ f n = -(1 / 5)) := by
  obtain ⟨h3, h4, _, h6, h7, _⟩ := lemma502 f hf
  have hb2 := k4_eight_mul_b_sq f hf
  have h5 : f 5 = 5 * f 1 ^ 2 := eval_one_add_k hf rfl (by norm_num)
  have h8 : f 8 = f 2 ^ 2 + 4 * f 1 ^ 2 := eval_four_add_k hf rfl (by norm_num)
  rcases trichotomy_of_mem_five (f 1) (1 / 5) (lemma503 f hf) with ha0 | ha1 | har
  · have hb0 : f 2 = 0 := by
      rw [ha0] at hb2
      exact sq_eq_zero_iff.mp (by linear_combination (1 / 8 : ℂ) * hb2)
    refine Or.inl fun n hn ↦ ?_
    rcases pnat_eq_of_le_eight hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha0
    · exact hb0
    · exact sq_eq_zero_iff.mp (by rw [h3, ha0, hb0]; norm_num)
    · exact sq_eq_zero_iff.mp (by rw [h4, ha0, hb0]; norm_num)
    · rw [h5, ha0]; norm_num
    · exact sq_eq_zero_iff.mp (by rw [h6, ha0, hb0]; norm_num)
    · exact sq_eq_zero_iff.mp (by rw [h7, ha0, hb0]; norm_num)
    · rw [h8, ha0, hb0]; norm_num
  · have hb : f 2 ^ 2 = 4 := by
      linear_combination (1 / 8 : ℂ) * (hb2 + (25 * f 1 ^ 2 + 32) * ha1)
    refine Or.inr (Or.inl fun n hn ↦ ?_)
    rcases pnat_eq_of_le_eight hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ite_linear_of_sq_eq (by decide) (by simpa using ha1)
    · exact ite_linear_of_sq_eq (by decide) (by rw [hb]; norm_num)
    · exact ite_linear_of_sq_eq (by decide) (by rw [h3, ha1, hb]; norm_num)
    · exact ite_linear_of_sq_eq (by decide) (by rw [h4, ha1, hb]; norm_num)
    · simp [h5, ha1]
    · exact ite_linear_of_sq_eq (by decide) (by rw [h6, ha1, hb]; norm_num)
    · exact ite_linear_of_sq_eq (by decide) (by rw [h7, ha1, hb]; norm_num)
    · simp [h8, ha1, hb]; norm_num
  · have hb : f 2 ^ 2 = (1 / 5 : ℂ) ^ 2 := by
      linear_combination (1 / 8 : ℂ) * (hb2 + (25 * f 1 ^ 2 + 8) * har)
    refine Or.inr (Or.inr fun n hn ↦ ?_)
    rcases pnat_eq_of_le_eight hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ite_reciprocal_of_sq_eq (by decide) har
    · exact ite_reciprocal_of_sq_eq (by decide) hb
    · exact ite_reciprocal_of_sq_eq (by decide) (by rw [h3, har, hb]; norm_num)
    · exact ite_reciprocal_of_sq_eq (by decide) (by rw [h4, har, hb]; norm_num)
    · simp [h5, har]; norm_num
    · exact ite_reciprocal_of_sq_eq (by decide) (by rw [h6, har, hb]; norm_num)
    · exact ite_reciprocal_of_sq_eq (by decide) (by rw [h7, har, hb]; norm_num)
    · simp [h8, har, hb]; norm_num

/-- Theorem 5.4: main classification theorem for `k = 4`; every solution `f : ℕ+ → ℂ` of
`f (u ^ 2 + 4 * v ^ 2) = f u ^ 2 + 4 * f v ^ 2` belongs globally to the zero family, the linear
family, or the `1 / 5` reciprocal family. -/
theorem theorem501 : conjecture202At 4 := by
  refine conjecture202At_of_threshold_cases 4 (by decide) 8
    (thresholdA_of_four_le (by decide)) {5, 8} ?_ ?_
  · intro n hn hmem
    refine not_isQuadFormRepresented_of_forall ?_
    rcases pnat_eq_of_le_eight hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (by decide) hmem | decide
  · intro f hf
    have hdiv : (1 : ℂ) / ((((4 : ℕ+) : ℕ) : ℂ) + 1) = 1 / 5 := by norm_num
    rw [hdiv]
    exact corollary504 f hf

end Papers.arxiv_1606_05039
