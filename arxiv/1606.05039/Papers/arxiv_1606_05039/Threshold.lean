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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 2: Threshold Extension Theorem and Main Conjecture (`arXiv:1606.05039v1`)

This module formalizes Section 2 of Lihua You, Yafei Chen, Pingzhi Yuan, and Jieqin Shen,
*"A characterization of arithmetic functions satisfying $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$"*
(`arXiv:1606.05039v1`), establishing the Brahmagupta--Fibonacci four-square relation, the
threshold-extension characterization (Theorem 2.1) for $k \ge 2$, and the general classification
conjecture (Conjecture 2.2), together with converse solution-family validity and formal
verification of the repaired parameter choice in Case 2, Subcase 2.2 (Eq. (2.7)).

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1606_05039.satisfiesQuadFormEq`: the functional equation
  $f(u^2 + k v^2) = f(u)^2 + k f(v)^2$ for all $u, v \in \mathbb{N}_+$ (Eq. (2.1)).
- `Papers.arxiv_1606_05039.IsQuadFormRepresented`, `Papers.arxiv_1606_05039.IsQuadFormZeroAt`,
  `Papers.arxiv_1606_05039.IsQuadFormLinearAt`,
  `Papers.arxiv_1606_05039.IsQuadFormReciprocalAt`: representation predicate and pointwise solution
  family predicates.
- `Papers.arxiv_1606_05039.thresholdA`: the threshold bound $A(k)$ ($6$ for $k = 2$, $7$ for
  $k = 3$, and $2k$ for $k \ge 4$).
- `Papers.arxiv_1606_05039.brahmaguptaIdentity`,
  `Papers.arxiv_1606_05039.functionalEqBrahmagupta`: the four-square algebraic identity
  (Eq. (2.2)) and its functional equation consequence (Eq. (2.3)).
- `Papers.arxiv_1606_05039.theorem201`, `Papers.arxiv_1606_05039.theorem201_or`: the main
  threshold-extension theorem (Theorem 2.1) for $k \ge 2$.
- `Papers.arxiv_1606_05039.conjecture202At`, `Papers.arxiv_1606_05039.conjecture202`: the
  classification conjecture (Conjecture 2.2) for all $k \in \mathbb{N}_+$.
- `Papers.arxiv_1606_05039.satisfiesQuadFormEq_zero`,
  `Papers.arxiv_1606_05039.satisfiesQuadFormEq_of_linear`,
  `Papers.arxiv_1606_05039.satisfiesQuadFormEq_of_reciprocal`,
  `Papers.arxiv_1606_05039.satisfiesQuadFormEq_signedLinear`: converse validity across all three
  solution families (including independent sign choices on unrepresented positive integers).
- `Papers.arxiv_1606_05039.subcase22_unit_b_counterexample`,
  `Papers.arxiv_1606_05039.subcase22_eq207_repaired`: verification of the Case 2, Subcase 2.2
  parameter repair ($b = 2$ rather than $b = 1$) for Eq. (2.7).

## Source correspondence

- `main.tex` (`arXiv:1606.05039v1`, Section 2):
  - Eq. (2.1): `Papers.arxiv_1606_05039.satisfiesQuadFormEq`.
  - Eq. (2.2): `Papers.arxiv_1606_05039.brahmaguptaIdentity`.
  - Eq. (2.3): `Papers.arxiv_1606_05039.functionalEqBrahmagupta`.
  - Theorem 2.1: `Papers.arxiv_1606_05039.theorem201`, `Papers.arxiv_1606_05039.theorem201_or`.
  - Conjecture 2.2: `Papers.arxiv_1606_05039.conjecture202At`,
    `Papers.arxiv_1606_05039.conjecture202`.
  - Eq. (2.7) (Subcase 2.2 proof step):
    `Papers.arxiv_1606_05039.subcase22_unit_b_counterexample`,
    `Papers.arxiv_1606_05039.subcase22_eq207_repaired`.

## Formalization notes

- In the proof of Theorem 2.1, Case 2, Subcase 2.2 (`main.tex`, line 193, Eq. (2.7)), the
  parameter choice $a = l - k/2$, $b = c = d = 1$ yields $ab + kcd = l + k/2 \ne 2l = n$ (for
  instance at $k = 2, n = 8, l = 4$, giving $5 \ne 8$); taking $b = 2$ (with
  $a = l - k/2, c = d = 1$) yields $ab + kcd = 2l = n$ and establishes Eq. (2.7) without affecting
  the truth of Theorem 2.1.
- In the proof of Theorem 2.1, Subcases 1.1.2/1.1.3 and 1.2.2/1.2.3 (`main.tex`, lines 128--143
  and 157--173), the internal case labels (2) and (3) are transposed relative to the statement.
-/

public section

namespace Papers.arxiv_1606_05039

/-! ### 1. Functional Equation, Solution Families, and Threshold Bound -/

/-- Functional equation $f(u^2 + k v^2) = f(u)^2 + k f(v)^2$ for all $u, v \in \mathbb{N}_+$
(Eq. (2.1)). -/
@[expose] def satisfiesQuadFormEq (k : ℕ+) (f : ℕ+ → ℂ) : Prop :=
  ∀ u v : ℕ+, f (u ^ 2 + k * v ^ 2) = f u ^ 2 + ((k : ℕ) : ℂ) * f v ^ 2

/-- Definitional unfolding of `satisfiesQuadFormEq`. -/
theorem satisfiesQuadFormEq_def (k : ℕ+) (f : ℕ+ → ℂ) :
    satisfiesQuadFormEq k f ↔
      ∀ u v : ℕ+, f (u ^ 2 + k * v ^ 2) = f u ^ 2 + ((k : ℕ) : ℂ) * f v ^ 2 :=
  Iff.rfl

/-- Unfolding equivalence for `satisfiesQuadFormEq`. -/
theorem satisfiesQuadFormEq_iff (k : ℕ+) (f : ℕ+ → ℂ) :
    satisfiesQuadFormEq k f ↔
      ∀ u v : ℕ+, f (u ^ 2 + k * v ^ 2) = f u ^ 2 + ((k : ℕ) : ℂ) * f v ^ 2 :=
  Iff.rfl

/-- Predicate asserting that `n : ℕ+` is represented by `u ^ 2 + k * v ^ 2` with `u, v : ℕ+`. -/
@[expose] def IsQuadFormRepresented (k n : ℕ+) : Prop :=
  ∃ u v : ℕ+, n = u ^ 2 + k * v ^ 2

/-- Definitional unfolding of `IsQuadFormRepresented`. -/
theorem isQuadFormRepresented_def (k n : ℕ+) :
    IsQuadFormRepresented k n ↔ ∃ u v : ℕ+, n = u ^ 2 + k * v ^ 2 :=
  Iff.rfl

/-- Pointwise zero-solution condition `f n = 0`. -/
@[expose] def IsQuadFormZeroAt (f : ℕ+ → ℂ) (n : ℕ+) : Prop :=
  f n = 0

/-- Definitional unfolding of `IsQuadFormZeroAt`. -/
theorem isQuadFormZeroAt_def (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormZeroAt f n ↔ f n = 0 :=
  Iff.rfl

/-- Pointwise linear-family condition at `n : ℕ+`: `f n = n` if `n = u ^ 2 + k * v ^ 2` for some
`u, v : ℕ+`, and `f n = ±n` otherwise. -/
@[expose] def IsQuadFormLinearAt (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) : Prop :=
  (f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∧
    (IsQuadFormRepresented k n → f n = ((n : ℕ) : ℂ))

/-- Definitional unfolding of `IsQuadFormLinearAt`. -/
theorem isQuadFormLinearAt_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormLinearAt k f n ↔
      (f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∧
        (IsQuadFormRepresented k n → f n = ((n : ℕ) : ℂ)) :=
  Iff.rfl

/-- Conditional `if ... then ... else ...` characterization of `IsQuadFormLinearAt`. -/
theorem isQuadFormLinearAt_iff_ite (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+)
    [Decidable (IsQuadFormRepresented k n)] :
    IsQuadFormLinearAt k f n ↔
      if IsQuadFormRepresented k n then
        f n = ((n : ℕ) : ℂ)
      else
        f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ) := by
  split_ifs with h
  · exact ⟨fun hlin ↦ hlin.2 h, fun heq ↦ ⟨Or.inl heq, fun _ ↦ heq⟩⟩
  · exact ⟨fun hlin ↦ hlin.1, fun hor ↦ ⟨hor, fun hrep ↦ absurd hrep h⟩⟩

/-- Pointwise reciprocal-family condition at `n : ℕ+`: `f n = 1 / (k + 1)` if
`n = u ^ 2 + k * v ^ 2` for some `u, v : ℕ+`, and `f n = ±(1 / (k + 1))` otherwise. -/
@[expose] def IsQuadFormReciprocalAt (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) : Prop :=
  (f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1))) ∧
    (IsQuadFormRepresented k n → f n = 1 / (((k : ℕ) : ℂ) + 1))

/-- Definitional unfolding of `IsQuadFormReciprocalAt`. -/
theorem isQuadFormReciprocalAt_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormReciprocalAt k f n ↔
      (f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1))) ∧
        (IsQuadFormRepresented k n → f n = 1 / (((k : ℕ) : ℂ) + 1)) :=
  Iff.rfl

/-- Conditional `if ... then ... else ...` characterization of `IsQuadFormReciprocalAt`. -/
theorem isQuadFormReciprocalAt_iff_ite (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+)
    [Decidable (IsQuadFormRepresented k n)] :
    IsQuadFormReciprocalAt k f n ↔
      if IsQuadFormRepresented k n then
        f n = 1 / (((k : ℕ) : ℂ) + 1)
      else
        f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1)) := by
  split_ifs with h
  · exact ⟨fun hrec ↦ hrec.2 h, fun heq ↦ ⟨Or.inl heq, fun _ ↦ heq⟩⟩
  · exact ⟨fun hrec ↦ hrec.1, fun hor ↦ ⟨hor, fun hrep ↦ absurd hrep h⟩⟩

/-- Threshold bound $A(k)$ equal to $6$ when $k = 2$, $7$ when $k = 3$, and $2k$ when $k \ge 4$. -/
@[expose] def thresholdA (k : ℕ) : ℕ :=
  if k = 2 then 6 else if k = 3 then 7 else 2 * k

/-- Definitional unfolding of `thresholdA`. -/
theorem thresholdA_def (k : ℕ) :
    thresholdA k = if k = 2 then 6 else if k = 3 then 7 else 2 * k :=
  rfl

/-- Value `thresholdA 2 = 6`. -/
@[simp, grind =]
theorem thresholdA_two : thresholdA 2 = 6 := rfl

/-- Value `thresholdA 3 = 7`. -/
@[simp, grind =]
theorem thresholdA_three : thresholdA 3 = 7 := rfl

/-- Value `thresholdA k = 2 * k` for `k ≥ 4`. -/
@[simp, grind =]
theorem thresholdA_of_four_le {k : ℕ} (hk : 4 ≤ k) : thresholdA k = 2 * k := by
  have hk2 : k ≠ 2 := by omega
  have hk3 : k ≠ 3 := by omega
  rw [thresholdA_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk3)]

/-! ### 2. Shared Algebraic and Representation Helpers -/

/-- Helper for equating `f u1 ^ 2 + k * f v1 ^ 2 = f u2 ^ 2 + k * f v2 ^ 2` whenever
`u1 ^ 2 + k * v1 ^ 2 = u2 ^ 2 + k * v2 ^ 2` in `ℕ+`. -/
theorem satisfiesQuadFormEq.pair_eq {k : ℕ+} {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq k f)
    {u1 v1 u2 v2 : ℕ+} (h : u1 ^ 2 + k * v1 ^ 2 = u2 ^ 2 + k * v2 ^ 2) :
    f u1 ^ 2 + ((k : ℕ) : ℂ) * f v1 ^ 2 = f u2 ^ 2 + ((k : ℕ) : ℂ) * f v2 ^ 2 := by
  have h1 := hf u1 v1
  have h2 := hf u2 v2
  rw [h] at h1
  exact h1.symm.trans h2

/-- Root extraction helper for degree-6 factored polynomials over `ℂ`. -/
theorem mem_five_of_poly_eq_zero (a m : ℂ) (hm : m ≠ 0)
    (h : a ^ 2 * (a - 1) * (a + 1) * (m * a - 1) * (m * a + 1) = 0) :
    a ∈ ({0, 1, -1, 1 / m, -(1 / m)} : Set ℂ) := by
  obtain h1234 | ha4 := mul_eq_zero.mp h
  · obtain h123 | ha3 := mul_eq_zero.mp h1234
    · obtain h12 | ha2 := mul_eq_zero.mp h123
      · obtain ha0 | ha1 := mul_eq_zero.mp h12
        · simp [sq_eq_zero_iff.mp ha0]
        · simp [sub_eq_zero.mp ha1]
      · simp [add_eq_zero_iff_eq_neg.mp ha2]
    · have hma : m * a = 1 := sub_eq_zero.mp ha3
      have ha : a = 1 / m := by
        field_simp
        exact mul_comm m a ▸ hma
      simp [ha]
  · have hma : m * a = -1 := add_eq_zero_iff_eq_neg.mp ha4
    have ha : a = -(1 / m) := by
      field_simp
      rw [mul_comm a m, hma]
    simp [ha]

/-- Bounded finite check establishing `¬ IsQuadFormRepresented k n`. -/
theorem not_isQuadFormRepresented_of_forall {k n : ℕ+}
    (h : ∀ u ∈ Finset.Icc 1 (n : ℕ), ∀ v ∈ Finset.Icc 1 (n : ℕ),
      (n : ℕ) ≠ u ^ 2 + (k : ℕ) * v ^ 2) :
    ¬ IsQuadFormRepresented k n := by
  rintro ⟨u, v, huv⟩
  have hcoe : (n : ℕ) = (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2 := by
    simpa using congrArg PNat.val huv
  have hu1 : 1 ≤ (u : ℕ) := u.pos
  have hv1 : 1 ≤ (v : ℕ) := v.pos
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hu2 : (u : ℕ) ≤ (u : ℕ) ^ 2 := Nat.le_self_pow (by decide) u
  have hv2 : (v : ℕ) ≤ (k : ℕ) * (v : ℕ) ^ 2 := by
    have hvs : (v : ℕ) ≤ (v : ℕ) ^ 2 := Nat.le_self_pow (by decide) v
    calc (v : ℕ) = 1 * (v : ℕ) := (one_mul _).symm
      _ ≤ (k : ℕ) * (v : ℕ) ^ 2 := Nat.mul_le_mul hk1 hvs
  exact h u (Finset.mem_Icc.mpr ⟨hu1, by omega⟩) v (Finset.mem_Icc.mpr ⟨hv1, by omega⟩) hcoe

/-- Construct `IsQuadFormLinearAt k f n` from `f n = n`. -/
theorem isQuadFormLinearAt_of_eq {k : ℕ+} {f : ℕ+ → ℂ} {n : ℕ+}
    (h : f n = ((n : ℕ) : ℂ)) : IsQuadFormLinearAt k f n :=
  ⟨Or.inl h, fun _ ↦ h⟩

/-- Construct `IsQuadFormLinearAt k f n` on an unrepresented integer from `f n = ±n`. -/
theorem isQuadFormLinearAt_of_not_rep {k : ℕ+} {f : ℕ+ → ℂ} {n : ℕ+}
    (hnrep : ¬ IsQuadFormRepresented k n)
    (h : f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) :
    IsQuadFormLinearAt k f n :=
  ⟨h, fun hrep ↦ absurd hrep hnrep⟩

/-- Construct `IsQuadFormReciprocalAt k f n` from `f n = 1 / (k + 1)`. -/
theorem isQuadFormReciprocalAt_of_eq {k : ℕ+} {f : ℕ+ → ℂ} {n : ℕ+}
    (h : f n = 1 / (((k : ℕ) : ℂ) + 1)) : IsQuadFormReciprocalAt k f n :=
  ⟨Or.inl h, fun _ ↦ h⟩

/-- Construct `IsQuadFormReciprocalAt k f n` on an unrepresented integer from `f n = ±1/(k+1)`. -/
theorem isQuadFormReciprocalAt_of_not_rep {k : ℕ+} {f : ℕ+ → ℂ} {n : ℕ+}
    (hnrep : ¬ IsQuadFormRepresented k n)
    (h : f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1))) :
    IsQuadFormReciprocalAt k f n :=
  ⟨h, fun hrep ↦ absurd hrep hnrep⟩

/-! ### 3. Brahmagupta--Fibonacci Identity and Threshold Extension (Theorem 2.1) -/

/-- Brahmagupta--Fibonacci four-square identity over `ℤ` (Eq. (2.2)). -/
theorem brahmaguptaIdentity (k a b c d : ℤ) :
    (a * b + k * c * d) ^ 2 + k * (a * d - b * c) ^ 2 =
      (a * b - k * c * d) ^ 2 + k * (a * d + b * c) ^ 2 := by
  ring

private lemma quadForm_four_squares_nat (k a b c d : ℕ)
    (hab : k * c * d < a * b) (had : b * c < a * d) :
    (a * b + k * c * d) ^ 2 + k * (a * d - b * c) ^ 2 =
      (a * b - k * c * d) ^ 2 + k * (a * d + b * c) ^ 2 := by
  zify [hab.le, had.le]
  ring

/-- Four-square consequence of the functional equation for positive integers `a, b, c, d` with
`k * c * d < a * b` and `b * c < a * d` (Eq. (2.3)). -/
theorem functionalEqBrahmagupta {k : ℕ+} {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq k f)
    (a b c d : ℕ+) (hab : (k : ℕ) * c * d < a * b) (had : (b : ℕ) * c < a * d) :
    let x1 : ℕ+ := ⟨a * b + k * c * d, by positivity⟩
    let x2 : ℕ+ := ⟨a * d - b * c, Nat.sub_pos_of_lt had⟩
    let y1 : ℕ+ := ⟨a * b - k * c * d, Nat.sub_pos_of_lt hab⟩
    let y2 : ℕ+ := ⟨a * d + b * c, by positivity⟩
    f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 = f y1 ^ 2 + ((k : ℕ) : ℂ) * f y2 ^ 2 := by
  intro x1 x2 y1 y2
  have hnat : (x1 : ℕ) ^ 2 + k * (x2 : ℕ) ^ 2 = (y1 : ℕ) ^ 2 + k * (y2 : ℕ) ^ 2 :=
    quadForm_four_squares_nat k a b c d hab had
  have hpnat : x1 ^ 2 + k * x2 ^ 2 = y1 ^ 2 + k * y2 ^ 2 := PNat.coe_injective hnat
  exact hf.pair_eq hpnat

private lemma exists_quadForm_reduction_step_of_param (k n : ℕ+) (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : (k : ℕ) * c * d < a * b) (had : b * c < a * d)
    (hn : a * b + (k : ℕ) * c * d = (n : ℕ))
    (hy1 : a * b - (k : ℕ) * c * d < (n : ℕ))
    (hy2 : a * d + b * c < (n : ℕ))
    (hx2 : a * d - b * c < (n : ℕ)) :
    ∃ x1 x2 x3 : ℕ+,
      (x1 : ℕ) < n ∧ (x2 : ℕ) < n ∧ (x3 : ℕ) < n ∧
      (n : ℕ) ^ 2 + k * (x3 : ℕ) ^ 2 = (x1 : ℕ) ^ 2 + k * (x2 : ℕ) ^ 2 ∧
      ∀ f : ℕ+ → ℂ, satisfiesQuadFormEq k f →
        f n ^ 2 + ((k : ℕ) : ℂ) * f x3 ^ 2 = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := by
  let aP : ℕ+ := ⟨a, ha⟩
  let bP : ℕ+ := ⟨b, hb⟩
  let cP : ℕ+ := ⟨c, hc⟩
  let dP : ℕ+ := ⟨d, hd⟩
  let y1 : ℕ+ := ⟨a * b - (k : ℕ) * c * d, Nat.sub_pos_of_lt hab⟩
  let y2 : ℕ+ := ⟨a * d + b * c, by positivity⟩
  let x2 : ℕ+ := ⟨a * d - b * c, Nat.sub_pos_of_lt had⟩
  refine ⟨y1, y2, x2, hy1, hy2, hx2, ?_, ?_⟩
  · have hnat := quadForm_four_squares_nat k a b c d hab had
    simpa [hn, y1, y2, x2] using hnat
  · intro f hf
    have h4 := functionalEqBrahmagupta hf aP bP cP dP hab had
    have hx1 : (⟨(aP : ℕ) * bP + k * cP * dP, by positivity⟩ : ℕ+) = n :=
      PNat.coe_injective (by simpa [aP, bP, cP, dP] using hn)
    dsimp only at h4
    rw [hx1] at h4
    exact h4

private lemma threshold_lt_lower_bound {k n : ℕ} (hk : 2 ≤ k) (hn : thresholdA k < n) :
    (k = 2 → 6 < n) ∧ (k = 3 → 7 < n) ∧ (4 ≤ k → 2 * k < n) := by
  refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · subst h2; simpa using hn
  · subst h3; simpa using hn
  · rwa [thresholdA_of_four_le h4] at hn

private lemma exists_quadForm_reduction_step (k n : ℕ+)
    (hk : 2 ≤ (k : ℕ)) (hn : thresholdA k < n) :
    ∃ x1 x2 x3 : ℕ+,
      (x1 : ℕ) < n ∧ (x2 : ℕ) < n ∧ (x3 : ℕ) < n ∧
      (n : ℕ) ^ 2 + k * (x3 : ℕ) ^ 2 = (x1 : ℕ) ^ 2 + k * (x2 : ℕ) ^ 2 ∧
      ∀ f : ℕ+ → ℂ, satisfiesQuadFormEq k f →
        f n ^ 2 + ((k : ℕ) : ℂ) * f x3 ^ 2 = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := by
  obtain ⟨h2, h3, h4⟩ := threshold_lt_lower_bound hk hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (k : ℕ) = 2 * m + 1 ∨ (k : ℕ) = 2 * m :=
    ⟨(k : ℕ) / 2, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (n : ℕ) = 2 * l + 1 ∨ (n : ℕ) = 2 * l :=
    ⟨(n : ℕ) / 2, by omega⟩
  rcases hm with hk_odd | hk_even
  · rcases hl with hn_odd | hn_even
    · have hbd : 2 * m + 1 ≤ l ∧ m + 2 < l := by
        by_cases hk3 : (k : ℕ) = 3
        · have := h3 hk3; omega
        · have := h4 (by omega); omega
      exact exists_quadForm_reduction_step_of_param k n (l - m) 2 1 1
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hthresh : 2 * (k : ℕ) < n := by
        by_cases hk3 : (k : ℕ) = 3
        · have := h3 hk3; omega
        · exact h4 (by omega)
      exact exists_quadForm_reduction_step_of_param k n (2 * l - k) 1 1 1
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases hl with hn_odd | hn_even
    · have hbd : (k : ℕ) < 2 * l - k + 1 := by
        by_cases hk2 : (k : ℕ) = 2
        · have := h2 hk2; omega
        · have := h4 (by omega); omega
      exact exists_quadForm_reduction_step_of_param k n (2 * l - k + 1) 1 1 1
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hbd : 2 * m < l ∧ m + 2 < l := by
        by_cases hk2 : (k : ℕ) = 2
        · have := h2 hk2; omega
        · have := h4 (by omega); omega
      exact exists_quadForm_reduction_step_of_param k n (l - m) 2 1 1
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma pnat_lt_of_repr {k : ℕ+} (hk : 2 ≤ (k : ℕ)) (u v : ℕ+) :
    (u : ℕ) < (u ^ 2 + k * v ^ 2 : ℕ+) ∧ (v : ℕ) < (u ^ 2 + k * v ^ 2 : ℕ+) := by
  have hu : 1 ≤ (u : ℕ) := u.pos
  have hv : 1 ≤ (v : ℕ) := v.pos
  have hu_sq : (u : ℕ) ≤ (u : ℕ) ^ 2 := Nat.le_self_pow (by decide) u
  have hv_le : (v : ℕ) ≤ (k : ℕ) * (v : ℕ) ^ 2 := by nlinarith
  have hkv : 2 ≤ (k : ℕ) * (v : ℕ) ^ 2 := by nlinarith
  have hu_sq_pos : 1 ≤ (u : ℕ) ^ 2 := by nlinarith
  change (u : ℕ) < (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2 ∧
    (v : ℕ) < (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2
  exact ⟨by omega, by omega⟩

private lemma sq_eq_of_eq_or_eq_neg {x y : ℂ} (h : x = y ∨ x = -y) : x ^ 2 = y ^ 2 := by
  rcases h with rfl | rfl <;> ring

private lemma pnat_strong_induction {P : ℕ+ → Prop}
    (hstep : ∀ n : ℕ+, (∀ y : ℕ+, (y : ℕ) < n → P y) → P n) :
    ∀ n : ℕ+, P n := by
  suffices hstrong : ∀ m : ℕ, ∀ n : ℕ+, (n : ℕ) ≤ m → P n from
    fun n ↦ hstrong n n le_rfl
  intro m
  induction m with
  | zero =>
    intro n hn
    have hpos : 1 ≤ (n : ℕ) := n.pos
    omega
  | succ m ih =>
    intro n hn
    exact hstep n fun y hy ↦ ih y (by omega)

private theorem eq_zero_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq k f)
    (hbase : ∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → f n = 0) :
    ∀ n : ℕ+, f n = 0 := by
  refine pnat_strong_induction fun n ih ↦ ?_
  by_cases hle : (n : ℕ) ≤ thresholdA (k : ℕ)
  · exact hbase n hle
  · obtain ⟨x1, x2, x3, hx1, hx2, hx3, _, hfn⟩ :=
      exists_quadForm_reduction_step k n hk (Nat.lt_of_not_ge hle)
    have hfn := hfn f hf
    rw [ih x1 hx1, ih x2 hx2, ih x3 hx3] at hfn
    have hsq : f n ^ 2 = 0 := by simpa using hfn
    exact sq_eq_zero_iff.mp hsq

private theorem linear_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq k f)
    (hbase : ∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → IsQuadFormLinearAt k f n) :
    ∀ n : ℕ+, IsQuadFormLinearAt k f n := by
  refine pnat_strong_induction fun n ih ↦ ?_
  by_cases hle : (n : ℕ) ≤ thresholdA (k : ℕ)
  · exact hbase n hle
  · have hpm : f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ) := by
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn⟩ :=
        exists_quadForm_reduction_step k n hk (Nat.lt_of_not_ge hle)
      have hfn := hfn f hf
      have hs1 := sq_eq_of_eq_or_eq_neg (ih x1 hx1).1
      have hs2 := sq_eq_of_eq_or_eq_neg (ih x2 hx2).1
      have hs3 := sq_eq_of_eq_or_eq_neg (ih x3 hx3).1
      have hcast : ((n : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 =
          ((x1 : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x2 : ℕ) : ℂ) ^ 2 := by
        exact_mod_cast hnat
      have hadd : f n ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 =
          ((n : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 := by
        calc f n ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2
            = f n ^ 2 + ((k : ℕ) : ℂ) * f x3 ^ 2 := by rw [hs3]
          _ = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := hfn
          _ = ((x1 : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x2 : ℕ) : ℂ) ^ 2 := by rw [hs1, hs2]
          _ = ((n : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 := hcast.symm
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hadd)
    refine ⟨hpm, ?_⟩
    rintro ⟨u, v, rfl⟩
    obtain ⟨hu, hv⟩ := pnat_lt_of_repr hk u v
    have hsu := sq_eq_of_eq_or_eq_neg (ih u hu).1
    have hsv := sq_eq_of_eq_or_eq_neg (ih v hv).1
    rw [hf u v, hsu, hsv]
    push_cast
    ring

private theorem reciprocal_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : satisfiesQuadFormEq k f)
    (hbase : ∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → IsQuadFormReciprocalAt k f n) :
    ∀ n : ℕ+, IsQuadFormReciprocalAt k f n := by
  refine pnat_strong_induction fun n ih ↦ ?_
  by_cases hle : (n : ℕ) ≤ thresholdA (k : ℕ)
  · exact hbase n hle
  · let r : ℂ := 1 / (((k : ℕ) : ℂ) + 1)
    have hpm : f n = r ∨ f n = -r := by
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, _, hfn⟩ :=
        exists_quadForm_reduction_step k n hk (Nat.lt_of_not_ge hle)
      have hfn := hfn f hf
      have hs1 := sq_eq_of_eq_or_eq_neg (ih x1 hx1).1
      have hs2 := sq_eq_of_eq_or_eq_neg (ih x2 hx2).1
      have hs3 := sq_eq_of_eq_or_eq_neg (ih x3 hx3).1
      have hadd : f n ^ 2 + ((k : ℕ) : ℂ) * r ^ 2 = r ^ 2 + ((k : ℕ) : ℂ) * r ^ 2 := by
        calc f n ^ 2 + ((k : ℕ) : ℂ) * r ^ 2
            = f n ^ 2 + ((k : ℕ) : ℂ) * f x3 ^ 2 := by rw [hs3]
          _ = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := hfn
          _ = r ^ 2 + ((k : ℕ) : ℂ) * r ^ 2 := by rw [hs1, hs2]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hadd)
    refine ⟨hpm, ?_⟩
    rintro ⟨u, v, rfl⟩
    obtain ⟨hu, hv⟩ := pnat_lt_of_repr hk u v
    have hsu := sq_eq_of_eq_or_eq_neg (ih u hu).1
    have hsv := sq_eq_of_eq_or_eq_neg (ih v hv).1
    have hk_ne : (((k : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k : ℕ) + 1 ≠ 0)
    rw [hf u v, hsu, hsv]
    field_simp
    ring

/-- Main threshold-extension theorem (Theorem 2.1): for `k ≥ 2` and any solution `f : ℕ+ → ℂ` of
`f (u ^ 2 + k * v ^ 2) = f u ^ 2 + k * f v ^ 2`, if any one of the three families (zero, linear
with positive signs on represented numbers, or reciprocal `1 / (k + 1)` with positive signs on
represented numbers) holds for all `1 ≤ n ≤ thresholdA k`, then the corresponding family holds for
all `n : ℕ+`. -/
theorem theorem201 (k : ℕ+) (hk : 2 ≤ (k : ℕ)) (f : ℕ+ → ℂ)
    (hf : satisfiesQuadFormEq k f) :
    ((∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → f n = 0) → ∀ n : ℕ+, f n = 0) ∧
    ((∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → IsQuadFormLinearAt k f n) →
      ∀ n : ℕ+, IsQuadFormLinearAt k f n) ∧
    ((∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → IsQuadFormReciprocalAt k f n) →
      ∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :=
  ⟨eq_zero_of_le_threshold hk hf, linear_of_le_threshold hk hf, reciprocal_of_le_threshold hk hf⟩

/-- Disjunctive form of Theorem 2.1: if at least one of the three families holds on
`1 ≤ n ≤ thresholdA k`, then at least one holds for all `n : ℕ+`. -/
theorem theorem201_or (k : ℕ+) (hk : 2 ≤ (k : ℕ)) (f : ℕ+ → ℂ)
    (hf : satisfiesQuadFormEq k f)
    (hbase :
      (∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → f n = 0) ∨
      (∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → IsQuadFormLinearAt k f n) ∨
      (∀ n : ℕ+, (n : ℕ) ≤ thresholdA k → IsQuadFormReciprocalAt k f n)) :
    (∀ n : ℕ+, f n = 0) ∨
    (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
    (∀ n : ℕ+, IsQuadFormReciprocalAt k f n) := by
  rcases hbase with h1 | h2 | h3
  · exact Or.inl (eq_zero_of_le_threshold hk hf h1)
  · exact Or.inr (Or.inl (linear_of_le_threshold hk hf h2))
  · exact Or.inr (Or.inr (reciprocal_of_le_threshold hk hf h3))

/-! ### 4. Classification Conjecture (Conjecture 2.2) and Converse Validity -/

/-- Conjecture 2.2 at a fixed parameter `k : ℕ+`: every solution `f : ℕ+ → ℂ` of
`f (u ^ 2 + k * v ^ 2) = f u ^ 2 + k * f v ^ 2` belongs globally to the zero family, the linear
family, or the reciprocal family. -/
@[expose] def conjecture202At (k : ℕ+) : Prop :=
  ∀ f : ℕ+ → ℂ, satisfiesQuadFormEq k f →
    (∀ n : ℕ+, f n = 0) ∨
    (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
    (∀ n : ℕ+, IsQuadFormReciprocalAt k f n)

/-- Definitional unfolding of `conjecture202At`. -/
theorem conjecture202At_def (k : ℕ+) :
    conjecture202At k ↔
      ∀ f : ℕ+ → ℂ, satisfiesQuadFormEq k f →
        (∀ n : ℕ+, f n = 0) ∨
        (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
        (∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :=
  Iff.rfl

/-- Full Conjecture 2.2 across all `k : ℕ+`. -/
@[expose] def conjecture202 : Prop :=
  ∀ k : ℕ+, conjecture202At k

/-- Definitional unfolding of `conjecture202`. -/
theorem conjecture202_def :
    conjecture202 ↔ ∀ k : ℕ+, conjecture202At k :=
  Iff.rfl

/-- The identically zero function satisfies `satisfiesQuadFormEq k` for every `k : ℕ+`. -/
theorem satisfiesQuadFormEq_zero (k : ℕ+) :
    satisfiesQuadFormEq k (fun _ ↦ 0) := by
  intro u v
  simp

/-- Every function belonging to the linear solution family (with arbitrary independent sign choices
on unrepresented positive integers) satisfies `satisfiesQuadFormEq k`. -/
theorem satisfiesQuadFormEq_of_linear {k : ℕ+} {f : ℕ+ → ℂ}
    (hf : ∀ n : ℕ+, IsQuadFormLinearAt k f n) :
    satisfiesQuadFormEq k f := by
  intro u v
  have hrep : IsQuadFormRepresented k (u ^ 2 + k * v ^ 2) := ⟨u, v, rfl⟩
  have hlhs : f (u ^ 2 + k * v ^ 2) = (((u ^ 2 + k * v ^ 2 : ℕ+) : ℕ) : ℂ) :=
    (hf (u ^ 2 + k * v ^ 2)).2 hrep
  have hsu := sq_eq_of_eq_or_eq_neg (hf u).1
  have hsv := sq_eq_of_eq_or_eq_neg (hf v).1
  rw [hlhs, hsu, hsv]
  push_cast
  ring

/-- Every function belonging to the reciprocal solution family (with arbitrary independent sign
choices on unrepresented positive integers) satisfies `satisfiesQuadFormEq k`. -/
theorem satisfiesQuadFormEq_of_reciprocal {k : ℕ+} {f : ℕ+ → ℂ}
    (hf : ∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :
    satisfiesQuadFormEq k f := by
  intro u v
  have hrep : IsQuadFormRepresented k (u ^ 2 + k * v ^ 2) := ⟨u, v, rfl⟩
  have hlhs : f (u ^ 2 + k * v ^ 2) = 1 / (((k : ℕ) : ℂ) + 1) :=
    (hf (u ^ 2 + k * v ^ 2)).2 hrep
  have hsu := sq_eq_of_eq_or_eq_neg (hf u).1
  have hsv := sq_eq_of_eq_or_eq_neg (hf v).1
  have hk_ne : (((k : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k : ℕ) + 1 ≠ 0)
  rw [hlhs, hsu, hsv]
  field_simp
  ring

/-- Mixed-sign solution: flipping the sign at the unrepresented integer `n = 1` in the linear
family (`f 1 = -1` and `f n = n` for `n ≥ 2`) produces a genuine solution of
`satisfiesQuadFormEq k` for every `k : ℕ+`. -/
theorem satisfiesQuadFormEq_signedLinear (k : ℕ+) :
    satisfiesQuadFormEq k (fun n ↦ if n = 1 then -1 else ((n : ℕ) : ℂ)) := by
  refine satisfiesQuadFormEq_of_linear fun n ↦ ?_
  by_cases hn : n = 1
  · subst hn
    refine ⟨Or.inr (by norm_num), ?_⟩
    rintro ⟨u, v, huv⟩
    have hcoe : (1 : ℕ) = (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2 := by
      simpa using congrArg PNat.val huv
    have hu : 1 ≤ (u : ℕ) := u.pos
    have hv : 1 ≤ (v : ℕ) := v.pos
    have hk : 1 ≤ (k : ℕ) := k.pos
    nlinarith
  · exact isQuadFormLinearAt_of_eq (ite_eq_right_iff.mpr fun h ↦ absurd h hn)

/-! ### 5. Verification of Subcase 2.2 Parameter Repair (Eq. (2.7)) -/

/-- Counterexample showing that the unedited Subcase 2.2 proof-step parameter assignment
`a = l - k / 2, b = c = d = 1` at `k = 2, n = 8, l = 4` yields first square argument
`3 * 1 + 2 * 1 * 1 = 5 ≠ 8`. -/
theorem subcase22_unit_b_counterexample :
    let k : ℕ := 2
    let l : ℕ := 4
    let a : ℕ := l - k / 2
    let b : ℕ := 1
    let c : ℕ := 1
    let d : ℕ := 1
    a * b + k * c * d ≠ 2 * l := by
  decide

/-- Repaired Subcase 2.2 recurrence identity (Eq. (2.7)): for even `k = 2 * m` (`m ≥ 1`) and even
`n = 2 * l` with `thresholdA k < n`, taking `a = l - m, b = 2, c = 1, d = 1` in Eq. (2.3) yields
`f n ^ 2 = f x1 ^ 2 + k * f x2 ^ 2 - k * f x3 ^ 2` with all arguments positive and strictly less
than `n`. -/
theorem subcase22_eq207_repaired (m l : ℕ) (hm : 1 ≤ m)
    (hl : thresholdA (2 * m) < 2 * l) (f : ℕ+ → ℂ)
    (hf : satisfiesQuadFormEq ⟨2 * m, by omega⟩ f) :
    ∃ x1 x2 x3 : ℕ+,
      (x1 : ℕ) = 2 * l - 4 * m ∧
      (x2 : ℕ) = l - m + 2 ∧
      (x3 : ℕ) = l - m - 2 ∧
      (x1 : ℕ) < 2 * l ∧ (x2 : ℕ) < 2 * l ∧ (x3 : ℕ) < 2 * l ∧
      f ⟨2 * l, by omega⟩ ^ 2 =
        f x1 ^ 2 + ((2 * m : ℕ) : ℂ) * f x2 ^ 2 - ((2 * m : ℕ) : ℂ) * f x3 ^ 2 := by
  have ⟨h2ml, h2plus⟩ : 2 * m < l ∧ 2 + m < l := by
    by_cases hm1 : m = 1
    · subst hm1
      rw [show 2 * 1 = 2 by rfl, thresholdA_two] at hl
      omega
    · have h4 : 4 ≤ 2 * m := by omega
      rw [thresholdA_of_four_le h4] at hl
      omega
  have hml : m ≤ l := by omega
  have ha : 0 < l - m := by omega
  have hab : (2 * m) * 1 * 1 < (l - m) * 2 := by omega
  have had : 2 * 1 < (l - m) * 1 := by omega
  let kP : ℕ+ := ⟨2 * m, by omega⟩
  let aP : ℕ+ := ⟨l - m, ha⟩
  let n : ℕ+ := ⟨2 * l, by omega⟩
  let x1 : ℕ+ := ⟨2 * l - 4 * m, by omega⟩
  let x2 : ℕ+ := ⟨l - m + 2, by omega⟩
  let x3 : ℕ+ := ⟨l - m - 2, by omega⟩
  refine ⟨x1, x2, x3, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp [x1]; omega
  · dsimp [x2]; omega
  · dsimp [x3]; omega
  · have h4 := functionalEqBrahmagupta hf aP 2 1 1 hab had
    have hn_eq : (⟨(aP : ℕ) * (2 : ℕ+) + (kP : ℕ) * (1 : ℕ+) * (1 : ℕ+), by positivity⟩ : ℕ+) =
        n := PNat.coe_injective (by change (l - m) * 2 + (2 * m) * 1 * 1 = 2 * l; omega)
    have hx1_eq : (⟨(aP : ℕ) * (2 : ℕ+) - (kP : ℕ) * (1 : ℕ+) * (1 : ℕ+),
        Nat.sub_pos_of_lt hab⟩ : ℕ+) = x1 :=
      PNat.coe_injective (by change (l - m) * 2 - (2 * m) * 1 * 1 = 2 * l - 4 * m; omega)
    have hx2_eq : (⟨(aP : ℕ) * (1 : ℕ+) + (2 : ℕ+) * (1 : ℕ+), by positivity⟩ : ℕ+) = x2 :=
      PNat.coe_injective (by change (l - m) * 1 + 2 * 1 = l - m + 2; omega)
    have hx3_eq : (⟨(aP : ℕ) * (1 : ℕ+) - (2 : ℕ+) * (1 : ℕ+),
        Nat.sub_pos_of_lt had⟩ : ℕ+) = x3 :=
      PNat.coe_injective (by change (l - m) * 1 - 2 * 1 = l - m - 2; omega)
    dsimp only at h4
    rw [hn_eq, hx1_eq, hx2_eq, hx3_eq] at h4
    change f n ^ 2 + ((2 * m : ℕ) : ℂ) * f x3 ^ 2 =
      f x1 ^ 2 + ((2 * m : ℕ) : ℂ) * f x2 ^ 2 at h4
    exact eq_sub_of_add_eq h4

end Papers.arxiv_1606_05039
