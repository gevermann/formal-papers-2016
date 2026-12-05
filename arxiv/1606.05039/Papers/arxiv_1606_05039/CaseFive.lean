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
# Section 6: Proof of the Conjecture for $k = 5$ (`arXiv:1606.05039v1`)

This module formalizes Section 6 of Lihua You, Yafei Chen, Pingzhi Yuan, and Jieqin Shen,
*"A characterization of arithmetic functions satisfying $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$"*
(`arXiv:1606.05039v1`), establishing the classification conjecture for $k = 5$ together with
formal verification of the repaired identity for $f^2(24)$ in the proof of Lemma 6.2
(Eqs. (6.8)--(6.9)) and intended-domain non-vacuity witnesses across all three solution families.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1606_05039.lemma602`: closed-form expressions for $f(3)^2, \dots, f(10)^2$ in
  terms of $a = f(1)$ and $b = f(2)$ when $f$ satisfies $f(u^2 + 5 v^2) = f(u)^2 + 5 f(v)^2$
  (Lemma 6.1, Eqs. (4.2)--(4.6), (5.2), (6.2)--(6.3)).
- `Papers.arxiv_1606_05039.eq608_repaired`: the repaired identity
  $f(24)^2 = \frac{1}{3}(575 f(2)^2 - 572 f(1)^2)$ for any solution at $k = 5$ (Eq. (6.8)).
- `Papers.arxiv_1606_05039.eq608_counterexample`: counterexample on $f(n) = n$ showing that
  $f(24)^2 \ne \frac{1}{3}(575 f(1)^4 - 572 f(1)^2)$ ($576 \ne 1$).
- `Papers.arxiv_1606_05039.lemma603`: restriction
  $f(1) \in \{0, 1, -1, \frac{1}{6}, -\frac{1}{6}\}$ (Lemma 6.2).
- `Papers.arxiv_1606_05039.corollary604`: three-way classification on $1 \le n \le 10$ with
  represented set $\{6, 9\}$ (Corollary 6.3).
- `Papers.arxiv_1606_05039.theorem601`: proof of `conjecture202At 5` (Theorem 6.4).
- `Papers.arxiv_1606_05039.section6_nonvacuity`: non-vacuity witnesses across all three
  solution families (zero, signed linear with $f(1) = -1$, and constant reciprocal
  $1 / (k + 1)$) for `satisfiesQuadFormEq k f`.

## Source correspondence

- `main.tex` (`arXiv:1606.05039v1`, Section 6):
  - Lemma 6.1: `Papers.arxiv_1606_05039.lemma602`.
  - Eqs. (6.8)--(6.9) (proof of Lemma 6.2): `Papers.arxiv_1606_05039.eq608_counterexample`,
    `Papers.arxiv_1606_05039.eq608_repaired`.
  - Lemma 6.2: `Papers.arxiv_1606_05039.lemma603`.
  - Corollary 6.3: `Papers.arxiv_1606_05039.corollary604`.
  - Theorem 6.4: `Papers.arxiv_1606_05039.theorem601`.

## Formalization notes

- In the proof of Lemma 6.2 (`main.tex`, lines 608 and 611, Eqs. (6.8)--(6.9)), combining
  $f^2(9) = \frac{1}{3}(80 b^2 - 77 a^2)$ and $f^2(10) = 33 b^2 - 32 a^2$ from Lemma 6.1 in
  $f^2(24) = f^2(9) + 5 f^2(10) - 5 f^2(1)$ yields $\frac{1}{3}(575 b^2 - 572 a^2)$ rather
  than $\frac{1}{3}(575 a^4 - 572 a^2)$ (which fails on the linear solution $f(n) = n$, where
  $f(24)^2 = 576 \ne 1$). Using the repaired identity $f^2(24) = \frac{1}{3}(575 b^2 - 572 a^2)
  = 36 b^4$ still rules out $36 a^2 = -175$ ($36 b^2 = 2465$) and preserves Lemma 6.2,
  Corollary 6.3, and Theorem 6.4.
-/

public section

namespace Papers.arxiv_1606_05039

private lemma quad5_pair {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 5 f)
    (u1 v1 u2 v2 : ℕ+) (h : u1 ^ 2 + 5 * v1 ^ 2 = u2 ^ 2 + 5 * v2 ^ 2) :
    f u1 ^ 2 + 5 * f v1 ^ 2 = f u2 ^ 2 + 5 * f v2 ^ 2 := by
  simpa using hf.pair_eq h

/-- Lemma 6.1: closed-form expressions for `f 3 ^ 2` through `f 10 ^ 2` in terms of `f 1` and
`f 2` for any solution `f : ℕ+ → ℂ` of `f (u ^ 2 + 5 * v ^ 2) = f u ^ 2 + 5 * f v ^ 2`. -/
theorem lemma602 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 5 f) :
    f 3 ^ 2 = (8 * f 2 ^ 2 - 5 * f 1 ^ 2) / 3 ∧
    f 4 ^ 2 = 5 * f 2 ^ 2 - 4 * f 1 ^ 2 ∧
    f 5 ^ 2 = 8 * f 2 ^ 2 - 7 * f 1 ^ 2 ∧
    f 6 ^ 2 = (35 * f 2 ^ 2 - 32 * f 1 ^ 2) / 3 ∧
    f 7 ^ 2 = 16 * f 2 ^ 2 - 15 * f 1 ^ 2 ∧
    f 8 ^ 2 = 21 * f 2 ^ 2 - 20 * f 1 ^ 2 ∧
    f 9 ^ 2 = (80 * f 2 ^ 2 - 77 * f 1 ^ 2) / 3 ∧
    f 10 ^ 2 = 33 * f 2 ^ 2 - 32 * f 1 ^ 2 := by
  have e21 := quad5_pair hf 4 1 1 2 (by decide)
  have e84 := quad5_pair hf 8 2 2 4 (by decide)
  have e69 := quad5_pair hf 7 2 8 1 (by decide)
  have e129 := quad5_pair hf 7 4 2 5 (by decide)
  have e345 := quad5_pair hf 10 7 5 8 (by decide)
  have e54 := quad5_pair hf 3 3 7 1 (by decide)
  have e81 := quad5_pair hf 6 3 1 4 (by decide)
  have e126 := quad5_pair hf 9 3 1 5 (by decide)
  have h4 : f 4 ^ 2 = 5 * f 2 ^ 2 - 4 * f 1 ^ 2 := by linear_combination e21
  have h8 : f 8 ^ 2 = 21 * f 2 ^ 2 - 20 * f 1 ^ 2 := by linear_combination e84 + 5 * h4
  have h7 : f 7 ^ 2 = 16 * f 2 ^ 2 - 15 * f 1 ^ 2 := by linear_combination e69 + h8
  have h5 : f 5 ^ 2 = 8 * f 2 ^ 2 - 7 * f 1 ^ 2 := by linear_combination (h7 + 5 * h4 - e129) / 5
  have h10 : f 10 ^ 2 = 33 * f 2 ^ 2 - 32 * f 1 ^ 2 := by
    linear_combination e345 + h5 + 5 * h8 - 5 * h7
  have h3 : f 3 ^ 2 = (8 * f 2 ^ 2 - 5 * f 1 ^ 2) / 3 := by linear_combination (e54 + h7) / 6
  have h6 : f 6 ^ 2 = (35 * f 2 ^ 2 - 32 * f 1 ^ 2) / 3 := by
    linear_combination e81 + 5 * h4 - 5 * h3
  have h9 : f 9 ^ 2 = (80 * f 2 ^ 2 - 77 * f 1 ^ 2) / 3 := by
    linear_combination e126 + 5 * h5 - 5 * h3
  exact ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Repaired Eq. (6.8) identity for `f 24 ^ 2` when `f : ℕ+ → ℂ` satisfies
`satisfiesQuadFormEq 5 f`: `f 24 ^ 2 = (575 * f 2 ^ 2 - 572 * f 1 ^ 2) / 3`. -/
theorem eq608_repaired (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 5 f) :
    f 24 ^ 2 = (575 * f 2 ^ 2 - 572 * f 1 ^ 2) / 3 := by
  obtain ⟨_, _, _, _, _, _, h9, h10⟩ := lemma602 f hf
  have e581 := quad5_pair hf 24 1 9 10 (by decide)
  linear_combination e581 + h9 + 5 * h10

/-- Counterexample showing that the printed Eq. (6.8) formula
`f 24 ^ 2 = (575 * f 1 ^ 4 - 572 * f 1 ^ 2) / 3` fails on the genuine linear solution
`f n = n` of `satisfiesQuadFormEq 5 f` (`576 ≠ 1`). -/
theorem eq608_counterexample :
    let f : ℕ+ → ℂ := fun n ↦ ((n : ℕ) : ℂ)
    satisfiesQuadFormEq 5 f ∧
      f 24 ^ 2 ≠ (575 * f 1 ^ 4 - 572 * f 1 ^ 2) / 3 := by
  refine ⟨satisfiesQuadFormEq_of_linear fun n ↦ isQuadFormLinearAt_of_eq rfl, ?_⟩
  norm_num

private lemma quad5_val6 {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 5 f) :
    f 6 = 6 * f 1 ^ 2 := by
  have h := hf 1 1
  rw [show (1 : ℕ+) ^ 2 + 5 * (1 : ℕ+) ^ 2 = (6 : ℕ+) by decide] at h
  norm_num at h
  linear_combination h

private lemma quad5_val9 {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 5 f) :
    f 9 = f 2 ^ 2 + 5 * f 1 ^ 2 := by
  have h := hf 2 1
  rw [show (2 : ℕ+) ^ 2 + 5 * (1 : ℕ+) ^ 2 = (9 : ℕ+) by decide] at h
  norm_num at h
  linear_combination h

private lemma quad5_val24 {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 5 f) :
    f 24 = 6 * f 2 ^ 2 := by
  have h := hf 2 2
  rw [show (2 : ℕ+) ^ 2 + 5 * (2 : ℕ+) ^ 2 = (24 : ℕ+) by decide] at h
  norm_num at h
  linear_combination h

private lemma quad5_b_sq_rel {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 5 f) :
    35 * f 2 ^ 2 = 108 * f 1 ^ 4 + 32 * f 1 ^ 2 := by
  obtain ⟨_, _, _, h6, _, _, _, _⟩ := lemma602 f hf
  have hv6 := quad5_val6 hf
  linear_combination -3 * h6 + 3 * (f 6 + 6 * f 1 ^ 2) * hv6

/-- Lemma 6.2: evaluation of `f 1` for any solution `f : ℕ+ → ℂ` of `satisfiesQuadFormEq 5 f`:
`f 1 ∈ {0, 1, -1, 1 / 6, -(1 / 6)}`. -/
theorem lemma603 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 5 f) :
    f 1 ∈ ({0, 1, -1, 1 / 6, -(1 / 6)} : Set ℂ) := by
  obtain ⟨_, _, _, _, _, _, h9, _⟩ := lemma602 f hf
  have hv9 := quad5_val9 hf
  have hb2 := quad5_b_sq_rel hf
  set a : ℂ := f 1
  set b : ℂ := f 2
  have h9_poly : 3 * (b ^ 2 + 5 * a ^ 2) ^ 2 = 80 * b ^ 2 - 77 * a ^ 2 := by
    linear_combination 3 * h9 - 3 * (f 9 + (b ^ 2 + 5 * a ^ 2)) * hv9
  have hpoly :
      27 * a ^ 2 * (a - 1) * (a + 1) * (6 * a - 1) * (6 * a + 1) * (36 * a ^ 2 + 175) = 0 := by
    linear_combination
      1225 * h9_poly - (3 * (35 * b ^ 2 - (108 * a ^ 4 + 32 * a ^ 2)) +
        648 * a ^ 4 + 1242 * a ^ 2 - 2800) * hb2
  have hne : 36 * a ^ 2 + 175 ≠ 0 := by
    intro hbad
    have hb_bad : 36 * b ^ 2 = 2465 := by
      linear_combination (36 * hb2 + (108 * a ^ 2 - 493) * hbad) / 35
    have hv24 := quad5_val24 hf
    have h24_rep := eq608_repaired f hf
    have h24_eq : 108 * b ^ 4 = 575 * b ^ 2 - 572 * a ^ 2 := by
      linear_combination 3 * h24_rep - 3 * (f 24 + 6 * b ^ 2) * hv24
    have ha2_val : a ^ 2 = -(175 / 36) := by linear_combination hbad / 36
    have hb2_val : b ^ 2 = 2465 / 36 := by linear_combination hb_bad / 36
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, ha2_val, hb2_val] at h24_eq
    norm_num at h24_eq
  have hdeg6 : a ^ 2 * (a - 1) * (a + 1) * (6 * a - 1) * (6 * a + 1) = 0 := by
    rcases mul_eq_zero.mp hpoly with hleft | hright
    · linear_combination hleft / 27
    · exact absurd hright hne
  exact mem_five_of_poly_eq_zero a 6 (by norm_num) hdeg6

private noncomputable def targetSq (u v : ℂ) (n : ℕ) : ℂ :=
  if n = 1 then u else
  if n = 2 then v else
  if n = 3 then (8 * v - 5 * u) / 3 else
  if n = 4 then 5 * v - 4 * u else
  if n = 5 then 8 * v - 7 * u else
  if n = 6 then (35 * v - 32 * u) / 3 else
  if n = 7 then 16 * v - 15 * u else
  if n = 8 then 21 * v - 20 * u else
  if n = 9 then (80 * v - 77 * u) / 3 else
  33 * v - 32 * u

private lemma pnat_eq_of_val_eq {n k : ℕ+} (h : (n : ℕ) = (k : ℕ)) : n = k :=
  PNat.coe_injective h

private lemma pnat_le_ten_elim {P : ℕ+ → Prop}
    (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10)
    (n : ℕ+) (hn : (n : ℕ) ≤ 10) : P n := by
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  interval_cases h : (n : ℕ)
  · exact pnat_eq_of_val_eq (k := 1) h ▸ h1
  · exact pnat_eq_of_val_eq (k := 2) h ▸ h2
  · exact pnat_eq_of_val_eq (k := 3) h ▸ h3
  · exact pnat_eq_of_val_eq (k := 4) h ▸ h4
  · exact pnat_eq_of_val_eq (k := 5) h ▸ h5
  · exact pnat_eq_of_val_eq (k := 6) h ▸ h6
  · exact pnat_eq_of_val_eq (k := 7) h ▸ h7
  · exact pnat_eq_of_val_eq (k := 8) h ▸ h8
  · exact pnat_eq_of_val_eq (k := 9) h ▸ h9
  · exact pnat_eq_of_val_eq (k := 10) h ▸ h10

private lemma quad5_sq_eq_targetSq {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 5 f)
    {u v : ℂ} (ha : f 1 ^ 2 = u) (hb : f 2 ^ 2 = v) :
    ∀ n : ℕ+, (n : ℕ) ≤ 10 → f n ^ 2 = targetSq u v n := by
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩ := lemma602 f hf
  refine pnat_le_ten_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [targetSq, ha, hb, h3, h4, h5, h6, h7, h8, h9, h10]

private lemma quad5_mem69_val {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq 5 f)
    {u v : ℂ} (ha : f 1 ^ 2 = u) (hb : f 2 ^ 2 = v)
    {n : ℕ+} (hmem : (n : ℕ) ∈ ({6, 9} : Set ℕ)) :
    ((n : ℕ) = 6 ∧ f n = 6 * u) ∨ ((n : ℕ) = 9 ∧ f n = v + 5 * u) := by
  rcases hmem with h6 | h9
  · have hn6 : n = 6 := PNat.coe_injective h6
    subst hn6
    exact Or.inl ⟨rfl, by rw [quad5_val6 hf, ha]⟩
  · have hn9 : n = 9 := PNat.coe_injective (by simpa using h9)
    subst hn9
    exact Or.inr ⟨rfl, by rw [quad5_val9 hf, ha, hb]⟩

/-- Corollary 6.3: three-way classification on `1 ≤ n ≤ 10` for any solution `f : ℕ+ → ℂ` of
`satisfiesQuadFormEq 5 f`, with represented set `{6, 9}`. -/
theorem corollary604 (f : ℕ+ → ℂ) (hf : satisfiesQuadFormEq 5 f) :
    (∀ n : ℕ+, (n : ℕ) ≤ 10 → f n = 0) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 10 →
      (f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∧
        ((n : ℕ) ∈ ({6, 9} : Set ℕ) → f n = ((n : ℕ) : ℂ))) ∨
    (∀ n : ℕ+, (n : ℕ) ≤ 10 →
      (f n = 1 / 6 ∨ f n = -(1 / 6)) ∧
        ((n : ℕ) ∈ ({6, 9} : Set ℕ) → f n = 1 / 6)) := by
  have ha_cases : f 1 ^ 2 = 0 ∨ f 1 ^ 2 = 1 ∨ f 1 ^ 2 = 1 / 36 := by
    have hmem := lemma603 f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h]
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (by norm_num))
    · exact Or.inr (Or.inr (by norm_num))
  have hb_rel := quad5_b_sq_rel hf
  rw [show f 1 ^ 4 = (f 1 ^ 2) ^ 2 by ring] at hb_rel
  rcases ha_cases with ha0 | ha1 | ha36
  · have hb0 : f 2 ^ 2 = 0 := by rw [ha0] at hb_rel; linear_combination hb_rel / 35
    have hsq := quad5_sq_eq_targetSq hf ha0 hb0
    refine Or.inl fun n hn ↦ sq_eq_zero_iff.mp ?_
    rw [hsq n hn]
    have hn1 : 1 ≤ (n : ℕ) := n.pos
    interval_cases (n : ℕ) <;> norm_num [targetSq]
  · have hb4 : f 2 ^ 2 = 4 := by rw [ha1] at hb_rel; linear_combination hb_rel / 35
    have hsq := quad5_sq_eq_targetSq hf ha1 hb4
    refine Or.inr (Or.inl fun n hn ↦ ⟨sq_eq_sq_iff_eq_or_eq_neg.mp ?_, fun hmem ↦ ?_⟩)
    · rw [hsq n hn]
      have hn1 : 1 ≤ (n : ℕ) := n.pos
      interval_cases hval : (n : ℕ) <;> norm_num [targetSq, hval]
    · rcases quad5_mem69_val hf ha1 hb4 hmem with ⟨hn6, hfn⟩ | ⟨hn9, hfn⟩
      · rw [hn6, hfn]; norm_num
      · rw [hn9, hfn]; norm_num
  · have hb36 : f 2 ^ 2 = 1 / 36 := by rw [ha36] at hb_rel; linear_combination hb_rel / 35
    have hsq := quad5_sq_eq_targetSq hf ha36 hb36
    refine Or.inr (Or.inr fun n hn ↦ ⟨sq_eq_sq_iff_eq_or_eq_neg.mp ?_, fun hmem ↦ ?_⟩)
    · rw [hsq n hn]
      have hn1 : 1 ≤ (n : ℕ) := n.pos
      interval_cases (n : ℕ) <;> norm_num [targetSq]
    · rcases quad5_mem69_val hf ha36 hb36 hmem with ⟨_, hfn⟩ | ⟨_, hfn⟩
      · rw [hfn]; norm_num
      · rw [hfn]; norm_num

private lemma not_rep5_of_not_mem69 {n : ℕ+} (hn : (n : ℕ) ≤ 10)
    (hmem : (n : ℕ) ∉ ({6, 9} : Set ℕ)) :
    ¬ IsQuadFormRepresented 5 n := by
  refine not_isQuadFormRepresented_of_forall ?_
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  interval_cases (n : ℕ)
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd (by simp) hmem
  · decide
  · decide
  · exact absurd (by simp) hmem
  · decide

/-- Theorem 6.4: classification theorem at `k = 5`; every solution `f : ℕ+ → ℂ` of
`f (u ^ 2 + 5 * v ^ 2) = f u ^ 2 + 5 * f v ^ 2` belongs globally to the zero family, the linear
family, or the reciprocal family. -/
theorem theorem601 : conjecture202At 5 := by
  intro f hf
  refine theorem201_or 5 (by decide) f hf ?_
  have hthresh : thresholdA ((5 : ℕ+) : ℕ) = 10 := by simp
  rw [hthresh]
  rcases corollary604 f hf with hzero | hlin | hrec
  · exact Or.inl hzero
  · refine Or.inr (Or.inl fun n hn ↦ ?_)
    by_cases hmem : (n : ℕ) ∈ ({6, 9} : Set ℕ)
    · exact isQuadFormLinearAt_of_eq ((hlin n hn).2 hmem)
    · exact isQuadFormLinearAt_of_not_rep (not_rep5_of_not_mem69 hn hmem) (hlin n hn).1
  · refine Or.inr (Or.inr fun n hn ↦ ?_)
    have hnorm : (1 : ℂ) / 6 = 1 / (((5 : ℕ) : ℂ) + 1) := by norm_num
    by_cases hmem : (n : ℕ) ∈ ({6, 9} : Set ℕ)
    · exact isQuadFormReciprocalAt_of_eq (hnorm ▸ (hrec n hn).2 hmem)
    · refine isQuadFormReciprocalAt_of_not_rep (not_rep5_of_not_mem69 hn hmem) ?_
      rcases (hrec n hn).1 with hp | hm
      · exact Or.inl (hnorm ▸ hp)
      · exact Or.inr (hnorm ▸ hm)

/-- Intended-domain non-vacuity witnesses across all three solution families (zero, signed linear
with mixed sign `f 1 = -1`, and constant reciprocal `1 / (k + 1)`) for `satisfiesQuadFormEq k f`. -/
theorem section6_nonvacuity (k : ℕ+) :
    (let f0 : ℕ+ → ℂ := fun _ ↦ 0
     satisfiesQuadFormEq k f0 ∧ ∀ n : ℕ+, IsQuadFormZeroAt f0 n) ∧
    (let f1 : ℕ+ → ℂ := fun n ↦ if n = 1 then -1 else ((n : ℕ) : ℂ)
     satisfiesQuadFormEq k f1 ∧ ∀ n : ℕ+, IsQuadFormLinearAt k f1 n) ∧
    (let f2 : ℕ+ → ℂ := fun _ ↦ 1 / (((k : ℕ) : ℂ) + 1)
     satisfiesQuadFormEq k f2 ∧ ∀ n : ℕ+, IsQuadFormReciprocalAt k f2 n) := by
  dsimp only
  refine ⟨⟨satisfiesQuadFormEq_zero k, fun _ ↦ rfl⟩,
    ⟨satisfiesQuadFormEq_signedLinear k, ?_⟩,
    ⟨satisfiesQuadFormEq_of_reciprocal fun _ ↦ isQuadFormReciprocalAt_of_eq rfl,
      fun _ ↦ isQuadFormReciprocalAt_of_eq rfl⟩⟩
  intro n
  by_cases hn : n = 1
  · subst hn
    refine isQuadFormLinearAt_of_not_rep ?_ (Or.inr (by norm_num))
    rintro ⟨u, v, huv⟩
    have hcoe : (1 : ℕ) = (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2 := by
      simpa using congrArg PNat.val huv
    have hu2 : 0 < (u : ℕ) ^ 2 := sq_pos_of_pos u.pos
    have hkv : 0 < (k : ℕ) * (v : ℕ) ^ 2 := Nat.mul_pos k.pos (sq_pos_of_pos v.pos)
    omega
  · exact isQuadFormLinearAt_of_eq (ite_eq_right_iff.mpr fun h ↦ absurd h hn)

end Papers.arxiv_1606_05039
