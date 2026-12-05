module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Montanaro, "Quantum states cannot be
   transmitted efficiently classically", arXiv:1612.06546, https://arxiv.org/abs/1612.06546,
   DOI: https://doi.org/10.22331/q-2019-06-28-154. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_06546.Defs

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Lower Bound on Deterministic Query Complexity of Fourier Sampling (Appendix B)

This module formalizes Appendix B (`commcomp-v7.tex:714-757`) of Ashley Montanaro,
*Quantum states cannot be transmitted efficiently classically* (`arXiv:1612.06546`):

- Elementary Rademacher moment identities `𝔼[Z²] = m`, `𝔼[Z⁴] = 3 m² - 2 m`, and
  `𝔼[Z⁶] ≤ 15 m³` for a sum `Z = ∑_{j=1}^m z_j` of uniform `±1` signs.
- `L¹`–`L²`–`L³` anticoncentration of `Z²` around any constant `q : ℝ`:
  `𝔼[|q - Z²|] ≥ m / 60` for all `m ≥ 2` (`expect_abs_sub_pmSum_sq_ge`).
- **Appendix B Proposition** (`det_query_fourier_sampling_lower_bound`): for sufficiently small
  constant `ε > 0` (explicitly `ε < 1 / 200`), any adaptive deterministic classical query
  algorithm (`DetQuerySampler (BitString n) (BitString n)`) solving Fourier Sampling on
  `N = 2 ^ n` input bits (`n ≥ 2`) must make at least `Ω(N)` queries (explicitly
  `depth > N / 100000`).
-/

public section

open scoped BigOperators ENNReal
open Cslib Cslib.BitString Cslib.Probability

namespace Papers.arxiv_1612_06546

/-! ### Rademacher moments and anticoncentration of `Z²` -/

/-- The `±1` sum `∑ i, signVal (z i)` of a bit string `z : BitString m`. -/
noncomputable def pmSum {m : ℕ} (z : BitString m) : ℝ :=
  ∑ i : Fin m, signVal (z i)

/-- Splitting a uniform sum over `BitString (m + 1)` into head bit and tail string. -/
private theorem sum_bitString_succ {m : ℕ} (f : BitString (m + 1) → ℝ) :
    ∑ z : BitString (m + 1), f z =
      ∑ z : BitString m, (f (Fin.cons false z) + f (Fin.cons true z)) := by
  let e : (Bool × BitString m) ≃ BitString (m + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun z => (z 0, Fin.tail z)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun z => Fin.cons_self_tail z }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- `pmSum (Fin.cons b z) = signVal b + pmSum z`. -/
private theorem pmSum_cons {m : ℕ} (b : Bool) (z : BitString m) :
    pmSum (Fin.cons b z) = signVal b + pmSum z := by
  unfold pmSum
  rw [Fin.sum_univ_succ]
  simp

/-- Second moment of a Rademacher sum: `∑_z (pmSum z)² = 2^m * m`. -/
theorem sum_pmSum_sq (m : ℕ) :
    ∑ z : BitString m, (pmSum z) ^ 2 = (2 : ℝ) ^ m * (m : ℝ) := by
  induction m with
  | zero =>
    simp [pmSum]
  | succ m ih =>
    rw [sum_bitString_succ]
    have hstep (z : BitString m) :
        (pmSum (Fin.cons false z)) ^ 2 + (pmSum (Fin.cons true z)) ^ 2 =
          2 * (pmSum z) ^ 2 + 2 := by
      rw [pmSum_cons, pmSum_cons, signVal_false, signVal_true]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- Fourth moment of a Rademacher sum: `∑_z (pmSum z)⁴ = 2^m * (3 m² - 2 m)`. -/
theorem sum_pmSum_pow_four (m : ℕ) :
    ∑ z : BitString m, (pmSum z) ^ 4 = (2 : ℝ) ^ m * (3 * (m : ℝ) ^ 2 - 2 * (m : ℝ)) := by
  induction m with
  | zero =>
    simp [pmSum]
  | succ m ih =>
    rw [sum_bitString_succ]
    have hstep (z : BitString m) :
        (pmSum (Fin.cons false z)) ^ 4 + (pmSum (Fin.cons true z)) ^ 4 =
          2 * (pmSum z) ^ 4 + 12 * (pmSum z) ^ 2 + 2 := by
      rw [pmSum_cons, pmSum_cons, signVal_false, signVal_true]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_pmSum_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- Sixth-moment upper bound for a Rademacher sum: `∑_z (pmSum z)⁶ ≤ 2^m * (15 m³)`. -/
theorem sum_pmSum_pow_six_le (m : ℕ) :
    ∑ z : BitString m, (pmSum z) ^ 6 ≤ (2 : ℝ) ^ m * (15 * (m : ℝ) ^ 3) := by
  induction m with
  | zero =>
    simp [pmSum]
  | succ m ih =>
    rw [sum_bitString_succ]
    have hstep (z : BitString m) :
        (pmSum (Fin.cons false z)) ^ 6 + (pmSum (Fin.cons true z)) ^ 6 =
          2 * (pmSum z) ^ 6 + 30 * (pmSum z) ^ 4 + 30 * (pmSum z) ^ 2 + 2 := by
      rw [pmSum_cons, pmSum_cons, signVal_false, signVal_true]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pmSum_pow_four, sum_pmSum_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hrem :
        (2 : ℝ) ^ (m + 1) * (15 * ((m : ℝ) + 1) ^ 3) -
          (2 * ((2 : ℝ) ^ m * (15 * (m : ℝ) ^ 3)) +
            30 * ((2 : ℝ) ^ m * (3 * (m : ℝ) ^ 2 - 2 * (m : ℝ))) +
            30 * ((2 : ℝ) ^ m * (m : ℝ)) + (2 : ℝ) ^ m * 2) =
          (2 : ℝ) ^ m * (120 * (m : ℝ) + 28) := by
      rw [pow_succ]
      ring
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m * (120 * (m : ℝ) + 28) := by positivity
    linarith

/-- Uniform `L¹` anticoncentration of `Z²` around any real number `q`: for every `m ≥ 2` and
every `q : ℝ`, `2^{-m} ∑_z |q - (pmSum z)²| ≥ m / 60`. -/
theorem expect_abs_sub_pmSum_sq_ge {m : ℕ} (hm : 2 ≤ m) (q : ℝ) :
    (m : ℝ) / 60 ≤ (∑ z : BitString m, |q - (pmSum z) ^ 2|) / (2 : ℝ) ^ m := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  set X : BitString m × BitString m → ℝ := fun zz => |(pmSum zz.1) ^ 2 - (pmSum zz.2) ^ 2|
  -- Step 1: `∑_{z, z'} X(z, z')² = 4^m * 4 m (m - 1) ≥ 4^m * 2 m²`.
  have hX2 :
      ∑ zz : BitString m × BitString m, X zz ^ 2 =
        ((2 : ℝ) ^ m) ^ 2 * (4 * (m : ℝ) * ((m : ℝ) - 1)) := by
    rw [Fintype.sum_prod_type]
    have hinner (z : BitString m) :
        ∑ z' : BitString m, X (z, z') ^ 2 =
          (2 : ℝ) ^ m * (pmSum z) ^ 4 -
            (2 * ((2 : ℝ) ^ m * (m : ℝ))) * (pmSum z) ^ 2 +
            (2 : ℝ) ^ m * (3 * (m : ℝ) ^ 2 - 2 * (m : ℝ)) := by
      have hexp (z' : BitString m) :
          X (z, z') ^ 2 =
            (pmSum z) ^ 4 - (2 * (pmSum z) ^ 2) * (pmSum z') ^ 2 + (pmSum z') ^ 4 := by
        dsimp only [X]
        rw [sq_abs]
        ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pmSum_sq,
        sum_pmSum_pow_four, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_pmSum_pow_four, sum_pmSum_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- Step 2: `∑_{z, z'} X(z, z')³ ≤ 4^m * 120 m³`.
  have hX3 :
      ∑ zz : BitString m × BitString m, X zz ^ 3 ≤
        ((2 : ℝ) ^ m) ^ 2 * (120 * (m : ℝ) ^ 3) := by
    have hpt (zz : BitString m × BitString m) :
        X zz ^ 3 ≤ 4 * ((pmSum zz.1) ^ 6 + (pmSum zz.2) ^ 6) := by
      have ha : 0 ≤ (pmSum zz.1) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (pmSum zz.2) ^ 2 := sq_nonneg _
      have hle : X zz ≤ (pmSum zz.1) ^ 2 + (pmSum zz.2) ^ 2 := by
        dsimp only [X]
        rw [abs_le]
        constructor <;> linarith
      have hcube : X zz ^ 3 ≤ ((pmSum zz.1) ^ 2 + (pmSum zz.2) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 3
      have h4 : ((pmSum zz.1) ^ 2 + (pmSum zz.2) ^ 2) ^ 3 ≤
          4 * ((pmSum zz.1) ^ 6 + (pmSum zz.2) ^ 6) := by
        have hdiff :
            4 * ((pmSum zz.1) ^ 6 + (pmSum zz.2) ^ 6) -
              ((pmSum zz.1) ^ 2 + (pmSum zz.2) ^ 2) ^ 3 =
            3 * ((pmSum zz.1) ^ 2 + (pmSum zz.2) ^ 2) *
              ((pmSum zz.1) ^ 2 - (pmSum zz.2) ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg ((pmSum zz.1) ^ 2 - (pmSum zz.2) ^ 2)]
      linarith
    calc
      ∑ zz : BitString m × BitString m, X zz ^ 3
          ≤ ∑ zz : BitString m × BitString m, 4 * ((pmSum zz.1) ^ 6 + (pmSum zz.2) ^ 6) :=
            Finset.sum_le_sum fun zz _ => hpt zz
      _ = 4 * ((2 : ℝ) ^ m * ∑ z : BitString m, (pmSum z) ^ 6 +
              (2 : ℝ) ^ m * ∑ z : BitString m, (pmSum z) ^ 6) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum]
            congr 1
            have hinner (z : BitString m) :
                ∑ z' : BitString m, ((pmSum z) ^ 6 + (pmSum z') ^ 6) =
                  (2 : ℝ) ^ m * (pmSum z) ^ 6 + ∑ z' : BitString m, (pmSum z') ^ 6 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              rfl
            simp_rw [hinner]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rfl
      _ ≤ 4 * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (15 * (m : ℝ) ^ 3)) +
              (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (15 * (m : ℝ) ^ 3))) := by
            have h6 := sum_pmSum_pow_six_le m
            gcongr
      _ = ((2 : ℝ) ^ m) ^ 2 * (120 * (m : ℝ) ^ 3) := by ring
  -- Step 3: Cauchy–Schwarz `(∑ X²)² ≤ (∑ X) * (∑ X³)`.
  have hCS :
      (∑ zz : BitString m × BitString m, X zz ^ 2) ^ 2 ≤
        (∑ zz : BitString m × BitString m, X zz) *
          (∑ zz : BitString m × BitString m, X zz ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BitString m × BitString m))
      (fun zz => Real.sqrt (X zz)) (fun zz => X zz * Real.sqrt (X zz))
    have hlhs :
        ∑ zz : BitString m × BitString m, Real.sqrt (X zz) * (X zz * Real.sqrt (X zz)) =
          ∑ zz : BitString m × BitString m, X zz ^ 2 := by
      refine Finset.sum_congr rfl fun zz _ => ?_
      have hx0 : 0 ≤ X zz := abs_nonneg _
      calc
        Real.sqrt (X zz) * (X zz * Real.sqrt (X zz))
            = X zz * (Real.sqrt (X zz) * Real.sqrt (X zz)) := by ring
        _ = X zz * X zz := by rw [Real.mul_self_sqrt hx0]
        _ = X zz ^ 2 := by ring
    have hr1 :
        ∑ zz : BitString m × BitString m, (Real.sqrt (X zz)) ^ 2 =
          ∑ zz : BitString m × BitString m, X zz :=
      Finset.sum_congr rfl fun zz _ => Real.sq_sqrt (abs_nonneg _)
    have hr2 :
        ∑ zz : BitString m × BitString m, (X zz * Real.sqrt (X zz)) ^ 2 =
          ∑ zz : BitString m × BitString m, X zz ^ 3 := by
      refine Finset.sum_congr rfl fun zz _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rwa [hlhs, hr1, hr2] at h
  -- Step 4: triangle inequality `∑_{z, z'} X(z, z') ≤ 2 * 2^m * ∑_z |q - (pmSum z)²|`.
  have htri :
      ∑ zz : BitString m × BitString m, X zz ≤
        2 * (2 : ℝ) ^ m * ∑ z : BitString m, |q - (pmSum z) ^ 2| := by
    have hpt (zz : BitString m × BitString m) :
        X zz ≤ |q - (pmSum zz.1) ^ 2| + |q - (pmSum zz.2) ^ 2| := by
      dsimp only [X]
      have heq : (pmSum zz.1) ^ 2 - (pmSum zz.2) ^ 2 =
          -(q - (pmSum zz.1) ^ 2) + (q - (pmSum zz.2) ^ 2) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    calc
      ∑ zz : BitString m × BitString m, X zz
          ≤ ∑ zz : BitString m × BitString m,
              (|q - (pmSum zz.1) ^ 2| + |q - (pmSum zz.2) ^ 2|) :=
            Finset.sum_le_sum fun zz _ => hpt zz
      _ = 2 * (2 : ℝ) ^ m * ∑ z : BitString m, |q - (pmSum z) ^ 2| := by
            rw [Fintype.sum_prod_type]
            have hinner (z : BitString m) :
                ∑ z' : BitString m, (|q - (pmSum z) ^ 2| + |q - (pmSum z') ^ 2|) =
                  (2 : ℝ) ^ m * |q - (pmSum z) ^ 2| + ∑ z' : BitString m, |q - (pmSum z') ^ 2| := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              rfl
            simp_rw [hinner]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
  -- Combine Steps 1–4.
  have hX2_ge :
      ((2 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) ^ 2) ≤ ∑ zz : BitString m × BitString m, X zz ^ 2 := by
    rw [hX2]
    have : 2 * (m : ℝ) ^ 2 ≤ 4 * (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    gcongr
  have hmain :
      (((2 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) ^ 2)) ^ 2 ≤
        (2 * (2 : ℝ) ^ m * ∑ z : BitString m, |q - (pmSum z) ^ 2|) *
          (((2 : ℝ) ^ m) ^ 2 * (120 * (m : ℝ) ^ 3)) := by
    calc
      (((2 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) ^ 2)) ^ 2
          ≤ (∑ zz : BitString m × BitString m, X zz ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hX2_ge 2
      _ ≤ (∑ zz : BitString m × BitString m, X zz) *
            (∑ zz : BitString m × BitString m, X zz ^ 3) := hCS
      _ ≤ (2 * (2 : ℝ) ^ m * ∑ z : BitString m, |q - (pmSum z) ^ 2|) *
            (((2 : ℝ) ^ m) ^ 2 * (120 * (m : ℝ) ^ 3)) :=
            mul_le_mul htri hX3 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  rw [le_div_iff₀ h2m_pos]
  have hC : (0 : ℝ) < 240 * ((2 : ℝ) ^ m) ^ 3 * (m : ℝ) ^ 3 := by positivity
  have hscaled :
      (240 * ((2 : ℝ) ^ m) ^ 3 * (m : ℝ) ^ 3) * ((m : ℝ) / 60 * (2 : ℝ) ^ m) ≤
        (240 * ((2 : ℝ) ^ m) ^ 3 * (m : ℝ) ^ 3) * ∑ z : BitString m, |q - (pmSum z) ^ 2| := by
    calc
      (240 * ((2 : ℝ) ^ m) ^ 3 * (m : ℝ) ^ 3) * ((m : ℝ) / 60 * (2 : ℝ) ^ m)
          = (((2 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) ^ 2)) ^ 2 := by ring
      _ ≤ (2 * (2 : ℝ) ^ m * ∑ z : BitString m, |q - (pmSum z) ^ 2|) *
            (((2 : ℝ) ^ m) ^ 2 * (120 * (m : ℝ) ^ 3)) := hmain
      _ = (240 * ((2 : ℝ) ^ m) ^ 3 * (m : ℝ) ^ 3) * ∑ z : BitString m, |q - (pmSum z) ^ 2| := by
            ring
  exact le_of_mul_le_mul_left hscaled hC

/-! ### Adaptive deterministic decision tree lower bound -/

/-- Patch a fixed assignment `a` on `S` with a free assignment `z` on `Sᶜ`. -/
private def patchSubcube {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → Bool)
    (z : {i : ι // i ∉ S} → Bool) : ι → Bool :=
  fun i => if h : i ∈ S then a i else z ⟨i, h⟩

/-- Sum of `signVal` over the coordinates queried by `T` (including those already in `S`). -/
private noncomputable def queriedSignSum {ι : Type*} [DecidableEq ι] :
    DecisionTree ι ℝ → Finset ι → (ι → Bool) → (ι → Bool) → ℝ
  | .leaf _, S, a, _ => ∑ i ∈ S, signVal (a i)
  | .node i₀ t₀ t₁, S, a, x =>
    if i₀ ∈ S then
      if a i₀ then queriedSignSum t₁ S a x else queriedSignSum t₀ S a x
    else
      if x i₀ then
        queriedSignSum t₁ (insert i₀ S) (Function.update a i₀ true) x
      else
        queriedSignSum t₀ (insert i₀ S) (Function.update a i₀ false) x

/-- Splitting a sum over `{i // i ∉ S} → Bool` along one unqueried coordinate `i₀ ∉ S`. -/
private theorem sum_subcube_insert {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ S) (a : ι → Bool) (f : (ι → Bool) → ℝ) :
    ∑ z : {i : ι // i ∉ S} → Bool, f (patchSubcube S a z) =
      ∑ z' : {i : ι // i ∉ insert i₀ S} → Bool,
        (f (patchSubcube (insert i₀ S) (Function.update a i₀ false) z') +
         f (patchSubcube (insert i₀ S) (Function.update a i₀ true) z')) := by
  let e : (Bool × ({i : ι // i ∉ insert i₀ S} → Bool)) ≃ ({i : ι // i ∉ S} → Bool) :=
    { toFun := fun ⟨b, z'⟩ ⟨i, hi⟩ =>
        if h : i = i₀ then b
        else z' ⟨i, by simp [Finset.mem_insert, h, hi]⟩
      invFun := fun z =>
        (z ⟨i₀, hi₀⟩, fun ⟨i, hi⟩ => z ⟨i, fun hmem => hi (Finset.mem_insert_of_mem hmem)⟩)
      left_inv := fun ⟨b, z'⟩ => by
        ext
        · simp
        · rename_i j
          have hj : j.1 ≠ i₀ := fun heq => j.2 (by rw [heq]; exact Finset.mem_insert_self i₀ S)
          simp [hj]
      right_inv := fun z => by
        funext ⟨i, hi⟩
        by_cases h : i = i₀
        · subst h; simp
        · simp [h] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [Fintype.sum_bool, add_comm]
  have hpatch (b : Bool) :
      patchSubcube S a (e (b, z')) =
        patchSubcube (insert i₀ S) (Function.update a i₀ b) z' := by
    funext i
    by_cases hS : i ∈ S
    · have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hS)
      simp [patchSubcube, hS, Finset.mem_insert_of_mem hS, Function.update_of_ne hne]
    · by_cases h0 : i = i₀
      · subst h0
        simp [patchSubcube, e, hS]
      · simp [patchSubcube, e, hS, h0]
  rw [hpatch false, hpatch true]

/-- Second moment of `queriedSignSum` on a subcube `(S, a)`:
`𝔼_z [(queriedSignSum T S a (patch S a z))²] ≤ (∑_{i ∈ S} a_i)² + T.depth`. -/
private theorem expect_queriedSignSum_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : DecisionTree ι ℝ) (S : Finset ι) (a : ι → Bool) :
    (∑ z : {i : ι // i ∉ S} → Bool, (queriedSignSum T S a (patchSubcube S a z)) ^ 2) /
        (2 : ℝ) ^ (Fintype.card ι - S.card) ≤
      (∑ i ∈ S, signVal (a i)) ^ 2 + (T.depth : ℝ) := by
  induction T generalizing S a with
  | leaf q =>
    have hcard : Fintype.card ({i : ι // i ∉ S} → Bool) = 2 ^ (Fintype.card ι - S.card) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe]
    simp only [queriedSignSum, DecisionTree.depth_leaf, Nat.cast_zero, add_zero, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_div_cancel_left₀ _ (by positivity)]
  | node i₀ t₀ t₁ ih₀ ih₁ =>
    by_cases hi₀ : i₀ ∈ S
    · have hstep : ∀ z : {i : ι // i ∉ S} → Bool,
          queriedSignSum (.node i₀ t₀ t₁) S a (patchSubcube S a z) =
            if a i₀ then queriedSignSum t₁ S a (patchSubcube S a z)
            else queriedSignSum t₀ S a (patchSubcube S a z) := by
        intro z; simp [queriedSignSum, hi₀]
      simp_rw [hstep]
      cases ha : a i₀
      · simp only [Bool.false_eq_true, ite_false]
        have h := ih₀ S a
        have hd : (t₀.depth : ℝ) ≤ ((DecisionTree.node i₀ t₀ t₁).depth : ℝ) := by
          simp only [DecisionTree.depth_node]
          exact_mod_cast (le_max_left t₀.depth t₁.depth).trans (Nat.le_succ _)
        linarith
      · simp only [ite_true]
        have h := ih₁ S a
        have hd : (t₁.depth : ℝ) ≤ ((DecisionTree.node i₀ t₀ t₁).depth : ℝ) := by
          simp only [DecisionTree.depth_node]
          exact_mod_cast (le_max_right t₀.depth t₁.depth).trans (Nat.le_succ _)
        linarith
    · rw [sum_subcube_insert hi₀ a
        (f := fun x => (queriedSignSum (.node i₀ t₀ t₁) S a x) ^ 2)]
      have hcard_lt : S.card < Fintype.card ι := by
        have h := Finset.card_lt_card ((Finset.ssubset_univ_iff (s := S)).mpr
          fun huniv => hi₀ (by rw [huniv]; exact Finset.mem_univ i₀))
        simpa using h
      have hcard_ins : (insert i₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hi₀
      have hsub : Fintype.card ι - S.card = (Fintype.card ι - (insert i₀ S).card) + 1 := by omega
      have hterm0 (z' : {i : ι // i ∉ insert i₀ S} → Bool) :
          queriedSignSum (.node i₀ t₀ t₁) S a
            (patchSubcube (insert i₀ S) (Function.update a i₀ false) z') =
          queriedSignSum t₀ (insert i₀ S) (Function.update a i₀ false)
            (patchSubcube (insert i₀ S) (Function.update a i₀ false) z') := by
        simp [queriedSignSum, hi₀, patchSubcube]
      have hterm1 (z' : {i : ι // i ∉ insert i₀ S} → Bool) :
          queriedSignSum (.node i₀ t₀ t₁) S a
            (patchSubcube (insert i₀ S) (Function.update a i₀ true) z') =
          queriedSignSum t₁ (insert i₀ S) (Function.update a i₀ true)
            (patchSubcube (insert i₀ S) (Function.update a i₀ true) z') := by
        simp [queriedSignSum, hi₀, patchSubcube]
      simp_rw [hterm0, hterm1, Finset.sum_add_distrib]
      have hpow : (2 : ℝ) ^ (Fintype.card ι - S.card) =
          2 * (2 : ℝ) ^ (Fintype.card ι - (insert i₀ S).card) := by
        rw [hsub, pow_succ, mul_comm]
      rw [hpow, add_div, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
      have h0 := ih₀ (insert i₀ S) (Function.update a i₀ false)
      have h1 := ih₁ (insert i₀ S) (Function.update a i₀ true)
      have hsum_upd (b : Bool) :
          ∑ i ∈ insert i₀ S, signVal (Function.update a i₀ b i) =
            signVal b + ∑ i ∈ S, signVal (a i) := by
        rw [Finset.sum_insert hi₀, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (fun heq => hi₀ (by rw [← heq]; exact hi))]
      rw [hsum_upd false, signVal_false] at h0
      rw [hsum_upd true, signVal_true] at h1
      have hd0 : (t₀.depth : ℝ) ≤ (max t₀.depth t₁.depth : ℕ) := by exact_mod_cast le_max_left _ _
      have hd1 : (t₁.depth : ℝ) ≤ (max t₀.depth t₁.depth : ℕ) := by exact_mod_cast le_max_right _ _
      have hdn : ((DecisionTree.node i₀ t₀ t₁).depth : ℝ) = (max t₀.depth t₁.depth : ℕ) + 1 := by
        simp [DecisionTree.depth_node]
      linarith

/-- Core subcube error lower bound for any adaptive deterministic decision tree `T`
(`commcomp-v7.tex:738-756`). -/
private theorem expect_abs_sub_sq_sum_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : DecisionTree ι ℝ) (S : Finset ι) (a : ι → Bool)
    (hfree : S.card + T.depth + 2 ≤ Fintype.card ι) :
    ((Fintype.card ι : ℝ) - ((S.card : ℝ) + (T.depth : ℝ))) / 60 -
        2 * Real.sqrt (Fintype.card ι : ℝ) *
          ((∑ z : {i : ι // i ∉ S} → Bool, |queriedSignSum T S a (patchSubcube S a z)|) /
            (2 : ℝ) ^ (Fintype.card ι - S.card)) ≤
      (∑ z : {i : ι // i ∉ S} → Bool,
        |T.eval (patchSubcube S a z) - (∑ i : ι, signVal (patchSubcube S a z i)) ^ 2|) /
          (2 : ℝ) ^ (Fintype.card ι - S.card) := by
  induction T generalizing S a with
  | leaf q =>
    set m : ℕ := Fintype.card ι - S.card
    have hm : 2 ≤ m := by
      simp only [DecisionTree.depth_leaf, add_zero] at hfree
      omega
    have hm_le : (m : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    set A : ℝ := ∑ i ∈ S, signVal (a i)
    -- Reindex `{i : ι // i ∉ S} → Bool` to `BitString m`.
    let eCompl : {i : ι // i ∈ Sᶜ} ≃ {i : ι // i ∉ S} :=
      { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_compl.mp hi⟩
        invFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    let eIdx : Fin m ≃ {i : ι // i ∈ Sᶜ} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, Finset.card_compl])).symm
    let eFun : BitString m ≃ ({i : ι // i ∉ S} → Bool) :=
      Equiv.arrowCongr (eIdx.trans eCompl) (Equiv.refl Bool)
    have hsum_split (w : BitString m) :
        ∑ i : ι, signVal (patchSubcube S a (eFun w) i) = A + pmSum w := by
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [patchSubcube, hi]
      · unfold pmSum
        rw [← Finset.sum_coe_sort Sᶜ, ← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : (eIdx j).1 ∉ S := Finset.mem_compl.mp (eIdx j).2
        have hsub : (eFun w) ⟨(eIdx j).1, hnot⟩ = w j := by
          change w ((eIdx.trans eCompl).symm (eCompl (eIdx j))) = w j
          simp
        have hval : patchSubcube S a (eFun w) (eIdx j).1 = w j := by
          simp only [patchSubcube, hnot, dite_false]
          exact hsub
        exact congrArg signVal hval
    -- Reverse triangle inequality pointwise:
    -- `|(q - A²) - Z²| - 2 |A| |Z| ≤ |q - (A + Z)²|`.
    have hpt (w : BitString m) :
        |(q - A ^ 2) - (pmSum w) ^ 2| - 2 * |A| * |pmSum w| ≤
          |q - (A + pmSum w) ^ 2| := by
      have heq : (q - A ^ 2) - (pmSum w) ^ 2 =
          (q - (A + pmSum w) ^ 2) + 2 * A * pmSum w := by ring
      rw [heq]
      have htri := abs_add_le (q - (A + pmSum w) ^ 2) (2 * A * pmSum w)
      have habs : |2 * A * pmSum w| = 2 * |A| * |pmSum w| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hZ_avg :
        (∑ w : BitString m, |pmSum w|) / (2 : ℝ) ^ m ≤ Real.sqrt (m : ℝ) := by
      -- By Cauchy–Schwarz, `(∑ |Z|)² ≤ 2^m * ∑ Z² = 4^m * m`.
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BitString m))
        (fun _ => (1 : ℝ)) (fun w => |pmSum w|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs, sum_pmSum_sq] at hcs
      rw [div_le_iff₀ h2m_pos]
      have hsq :
          (∑ w : BitString m, |pmSum w|) ^ 2 ≤ (Real.sqrt (m : ℝ) * (2 : ℝ) ^ m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        push_cast at hcs
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hmain_m :
        (m : ℝ) / 60 - 2 * Real.sqrt (m : ℝ) * |A| ≤
          (∑ w : BitString m, |q - (A + pmSum w) ^ 2|) / (2 : ℝ) ^ m := by
      have h1 := expect_abs_sub_pmSum_sq_ge hm (q - A ^ 2)
      have hsum_le :
          (∑ w : BitString m, |(q - A ^ 2) - (pmSum w) ^ 2|) / (2 : ℝ) ^ m -
            2 * |A| * ((∑ w : BitString m, |pmSum w|) / (2 : ℝ) ^ m) ≤
          (∑ w : BitString m, |q - (A + pmSum w) ^ 2|) / (2 : ℝ) ^ m := by
        rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => by
          simpa [mul_assoc] using hpt w) h2m_pos.le
      have h2 : 2 * |A| * ((∑ w : BitString m, |pmSum w|) / (2 : ℝ) ^ m) ≤
          2 * |A| * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_left hZ_avg (by positivity)
      linarith
    -- Match back with `patchSubcube` and `queriedSignSum`.
    have hlhs_eq :
        (∑ z : {i : ι // i ∉ S} → Bool, |queriedSignSum (.leaf q) S a (patchSubcube S a z)|) /
            (2 : ℝ) ^ (Fintype.card ι - S.card) = |A| := by
      have hcard : Fintype.card ({i : ι // i ∉ S} → Bool) = 2 ^ m := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe]
      simp only [queriedSignSum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel_left₀ _ h2m_pos.ne'
    have hrhs_eq :
        ∑ z : {i : ι // i ∉ S} → Bool,
            |(DecisionTree.leaf q).eval (patchSubcube S a z) -
              (∑ i : ι, signVal (patchSubcube S a z i)) ^ 2| =
          ∑ w : BitString m, |q - (A + pmSum w) ^ 2| := by
      rw [← Equiv.sum_comp eFun]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [DecisionTree.eval_leaf, hsum_split w]
    rw [hlhs_eq, hrhs_eq]
    have hm_cast :
        (m : ℝ) = (Fintype.card ι : ℝ) -
          ((S.card : ℝ) + ((DecisionTree.leaf q : DecisionTree ι ℝ).depth : ℝ)) := by
      simp only [DecisionTree.depth_leaf, Nat.cast_zero, add_zero, m]
      rw [Nat.cast_sub (by omega : S.card ≤ Fintype.card ι)]
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_le_sqrt hm_le
    rw [← hm_cast]
    nlinarith [abs_nonneg A]
  | node i₀ t₀ t₁ ih₀ ih₁ =>
    by_cases hi₀ : i₀ ∈ S
    · have hfree0 : S.card + t₀.depth + 2 ≤ Fintype.card ι := by
        simp only [DecisionTree.depth_node] at hfree; omega
      have hfree1 : S.card + t₁.depth + 2 ≤ Fintype.card ι := by
        simp only [DecisionTree.depth_node] at hfree; omega
      have hval (z : {i : ι // i ∉ S} → Bool) : patchSubcube S a z i₀ = a i₀ := by
        simp [patchSubcube, hi₀]
      cases ha : a i₀
      · have hq (z : {i : ι // i ∉ S} → Bool) :
            queriedSignSum (.node i₀ t₀ t₁) S a (patchSubcube S a z) =
              queriedSignSum t₀ S a (patchSubcube S a z) := by
          simp [queriedSignSum, hi₀, ha]
        have hev (z : {i : ι // i ∉ S} → Bool) :
            (DecisionTree.node i₀ t₀ t₁).eval (patchSubcube S a z) =
              t₀.eval (patchSubcube S a z) := by
          simp [DecisionTree.eval_node, hval, ha]
        simp_rw [hq, hev]
        have h := ih₀ S a hfree0
        have hd : (t₀.depth : ℝ) ≤ ((DecisionTree.node i₀ t₀ t₁).depth : ℝ) := by
          simp only [DecisionTree.depth_node]
          exact_mod_cast (le_max_left t₀.depth t₁.depth).trans (Nat.le_succ _)
        linarith
      · have hq (z : {i : ι // i ∉ S} → Bool) :
            queriedSignSum (.node i₀ t₀ t₁) S a (patchSubcube S a z) =
              queriedSignSum t₁ S a (patchSubcube S a z) := by
          simp [queriedSignSum, hi₀, ha]
        have hev (z : {i : ι // i ∉ S} → Bool) :
            (DecisionTree.node i₀ t₀ t₁).eval (patchSubcube S a z) =
              t₁.eval (patchSubcube S a z) := by
          simp [DecisionTree.eval_node, hval, ha]
        simp_rw [hq, hev]
        have h := ih₁ S a hfree1
        have hd : (t₁.depth : ℝ) ≤ ((DecisionTree.node i₀ t₀ t₁).depth : ℝ) := by
          simp only [DecisionTree.depth_node]
          exact_mod_cast (le_max_right t₀.depth t₁.depth).trans (Nat.le_succ _)
        linarith
    · have hcard_ins : (insert i₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hi₀
      have hfree0 : (insert i₀ S).card + t₀.depth + 2 ≤ Fintype.card ι := by
        simp only [DecisionTree.depth_node] at hfree; omega
      have hfree1 : (insert i₀ S).card + t₁.depth + 2 ≤ Fintype.card ι := by
        simp only [DecisionTree.depth_node] at hfree; omega
      have hsub : Fintype.card ι - S.card = (Fintype.card ι - (insert i₀ S).card) + 1 := by omega
      have hpow : (2 : ℝ) ^ (Fintype.card ι - S.card) =
          2 * (2 : ℝ) ^ (Fintype.card ι - (insert i₀ S).card) := by
        rw [hsub, pow_succ, mul_comm]
      rw [sum_subcube_insert hi₀ a
          (f := fun x => |queriedSignSum (.node i₀ t₀ t₁) S a x|),
        sum_subcube_insert hi₀ a
          (f := fun x => |(DecisionTree.node i₀ t₀ t₁).eval x - (∑ i : ι, signVal (x i)) ^ 2|)]
      have hq0 (z' : {i : ι // i ∉ insert i₀ S} → Bool) :
          queriedSignSum (.node i₀ t₀ t₁) S a
            (patchSubcube (insert i₀ S) (Function.update a i₀ false) z') =
          queriedSignSum t₀ (insert i₀ S) (Function.update a i₀ false)
            (patchSubcube (insert i₀ S) (Function.update a i₀ false) z') := by
        simp [queriedSignSum, hi₀, patchSubcube]
      have hq1 (z' : {i : ι // i ∉ insert i₀ S} → Bool) :
          queriedSignSum (.node i₀ t₀ t₁) S a
            (patchSubcube (insert i₀ S) (Function.update a i₀ true) z') =
          queriedSignSum t₁ (insert i₀ S) (Function.update a i₀ true)
            (patchSubcube (insert i₀ S) (Function.update a i₀ true) z') := by
        simp [queriedSignSum, hi₀, patchSubcube]
      have he0 (z' : {i : ι // i ∉ insert i₀ S} → Bool) :
          (DecisionTree.node i₀ t₀ t₁).eval
            (patchSubcube (insert i₀ S) (Function.update a i₀ false) z') =
          t₀.eval (patchSubcube (insert i₀ S) (Function.update a i₀ false) z') := by
        simp [DecisionTree.eval_node, patchSubcube]
      have he1 (z' : {i : ι // i ∉ insert i₀ S} → Bool) :
          (DecisionTree.node i₀ t₀ t₁).eval
            (patchSubcube (insert i₀ S) (Function.update a i₀ true) z') =
          t₁.eval (patchSubcube (insert i₀ S) (Function.update a i₀ true) z') := by
        simp [DecisionTree.eval_node, patchSubcube]
      simp_rw [hq0, hq1, he0, he1, Finset.sum_add_distrib]
      rw [hpow, add_div, add_div, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap,
        div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
      have h0 := ih₀ (insert i₀ S) (Function.update a i₀ false) hfree0
      have h1 := ih₁ (insert i₀ S) (Function.update a i₀ true) hfree1
      have hd0 : ((insert i₀ S).card : ℝ) + (t₀.depth : ℝ) ≤
          (S.card : ℝ) + ((DecisionTree.node i₀ t₀ t₁).depth : ℝ) := by
        rw [hcard_ins, DecisionTree.depth_node]
        push_cast
        have : (t₀.depth : ℝ) ≤ max (t₀.depth : ℝ) (t₁.depth : ℝ) := le_max_left _ _
        linarith
      have hd1 : ((insert i₀ S).card : ℝ) + (t₁.depth : ℝ) ≤
          (S.card : ℝ) + ((DecisionTree.node i₀ t₀ t₁).depth : ℝ) := by
        rw [hcard_ins, DecisionTree.depth_node]
        push_cast
        have : (t₁.depth : ℝ) ≤ max (t₀.depth : ℝ) (t₁.depth : ℝ) := le_max_right _ _
        linarith
      linarith

/-- Transform a deterministic query sampler by XORing queried bits with `parityOn S₀` and
evaluating the leaf PMF at `s₀` scaled by `(2 ^ n)²`. -/
private noncomputable def shiftTree {n : ℕ} (s₀ : BitString n) :
    DetQuerySampler (BitString n) (BitString n) → DecisionTree (BitString n) ℝ
  | .leaf p => .leaf (((2 ^ n : ℕ) : ℝ) ^ 2 * (p s₀).toReal)
  | .node x t₀ t₁ =>
      if parityOn (bitStringEquivFinset n s₀) x then
        .node x (shiftTree s₀ t₁) (shiftTree s₀ t₀)
      else
        .node x (shiftTree s₀ t₀) (shiftTree s₀ t₁)

private theorem shiftTree_depth {n : ℕ} (s₀ : BitString n)
    (t : DetQuerySampler (BitString n) (BitString n)) :
    (shiftTree s₀ t).depth = t.depth := by
  induction t with
  | leaf p => rfl
  | node x t₀ t₁ ih₀ ih₁ =>
    unfold shiftTree
    split_ifs <;> simp [DecisionTree.depth_node, ih₀, ih₁, max_comm]

private theorem shiftTree_eval {n : ℕ} (s₀ : BitString n)
    (t : DetQuerySampler (BitString n) (BitString n)) (h : BooleanFunction n) :
    (shiftTree s₀ t).eval h =
      (((2 ^ n : ℕ) : ℝ) ^ 2) *
        (t.eval (fun x => xor (h x) (parityOn (bitStringEquivFinset n s₀) x)) s₀).toReal := by
  induction t with
  | leaf p => rfl
  | node x t₀ t₁ ih₀ ih₁ =>
    unfold shiftTree
    cases hp : parityOn (bitStringEquivFinset n s₀) x <;> cases hh : h x <;>
      simp [DecisionTree.eval_node, hp, hh, ih₀, ih₁]

/-- **Appendix B Proposition** (`commcomp-v7.tex:719-757`): for any `ε < 1 / 200` and `n ≥ 2`
(`N = 2 ^ n`), any deterministic classical query algorithm `T : DetQuerySampler (BitString n)
(BitString n)` solving Fourier Sampling with `ℓ₁` inaccuracy `ε` must make more than `N / 100000`
queries (so its query complexity is `Ω(N)`). -/
theorem det_query_fourier_sampling_lower_bound {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ε < 1 / 200) {T : DetQuerySampler (BitString n) (BitString n)}
    (hsol : SolvesFourierSamplingDet n ε T) :
    ((2 ^ n : ℝ) / 100000) < (T.depth : ℝ) := by
  classical
  set N : ℕ := 2 ^ n
  have hN4 : 4 ≤ N := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa [N] using this
  have hNcast : (N : ℝ) = (2 : ℝ) ^ n := by simp [N]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  by_contra hle
  push Not at hle
  have hle' : (T.depth : ℝ) ≤ (N : ℝ) / 100000 := by rwa [hNcast]
  -- Step 1: By averaging `l1Dist (T.eval h) (fourierSamplingDist n h) ≤ ε` over uniform `h`,
  -- pick `s₀ : BitString n` with average error `≤ ε / N`.
  let U := PMF.uniformOfFintype (BooleanFunction n)
  have havg :
      ∑ s : BitString n,
        ∑ h : BooleanFunction n,
          (U h).toReal * |(T.eval h s).toReal - (fourierSamplingDist n h s).toReal| ≤ ε := by
    rw [Finset.sum_comm]
    calc
      ∑ h : BooleanFunction n, ∑ s : BitString n,
          (U h).toReal * |(T.eval h s).toReal - (fourierSamplingDist n h s).toReal|
          = ∑ h : BooleanFunction n,
              (U h).toReal * l1Dist (T.eval h) (fourierSamplingDist n h) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← Finset.mul_sum, l1Dist_eq_sum]
      _ ≤ ∑ h : BooleanFunction n, (U h).toReal * ε :=
            Finset.sum_le_sum fun h _ =>
              mul_le_mul_of_nonneg_left (hsol h) ENNReal.toReal_nonneg
      _ = ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hex_s₀ :
      ∃ s₀ : BitString n,
        ∑ h : BooleanFunction n,
            (U h).toReal * |(T.eval h s₀).toReal - (fourierSamplingDist n h s₀).toReal| ≤
          ε / (N : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hstrict :
        ∑ _s : BitString n, (ε / (N : ℝ)) <
          ∑ s : BitString n, ∑ h : BooleanFunction n,
            (U h).toReal * |(T.eval h s).toReal - (fourierSamplingDist n h s).toReal| :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hnone s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← hNcast, mul_div_cancel₀ _ hN_pos.ne'] at hstrict
    linarith
  obtain ⟨s₀, hs₀⟩ := hex_s₀
  -- Step 2: Shifted real-valued tree `T' = shiftTree s₀ T`.
  let S₀ : Finset (Fin n) := bitStringEquivFinset n s₀
  let shiftH : BooleanFunction n ≃ BooleanFunction n :=
    { toFun := fun h x => xor (h x) (parityOn S₀ x)
      invFun := fun h x => xor (h x) (parityOn S₀ x)
      left_inv := fun h => by
        funext x; dsimp only; cases h x <;> cases parityOn S₀ x <;> rfl
      right_inv := fun h => by
        funext x; dsimp only; cases h x <;> cases parityOn S₀ x <;> rfl }
  -- Upper bound on `𝔼_h [|(shiftTree s₀ T).eval h - (∑_x signVal (h x))²|] / N²`.
  have hupper :
      (∑ h : BooleanFunction n,
        |(shiftTree s₀ T).eval h - (∑ x : BitString n, signVal (h x)) ^ 2|) /
          (2 : ℝ) ^ N ≤
        (N : ℝ) * ε := by
    have hcard : Fintype.card (BooleanFunction n) = 2 ^ N := by
      simp [N]
    have hterm (h : BooleanFunction n) :
        |(shiftTree s₀ T).eval h - (∑ x : BitString n, signVal (h x)) ^ 2| =
          (N : ℝ) ^ 2 *
            |(T.eval (shiftH h) s₀).toReal - (fourierSamplingDist n (shiftH h) s₀).toReal| := by
      rw [shiftTree_eval]
      have hfs :
          (fourierSamplingDist n (shiftH h) s₀).toReal =
            ((∑ x : BitString n, signVal (h x)) / (N : ℝ)) ^ 2 := by
        rw [toReal_fourierSamplingDist_apply, fourierCoeff_eq_sum, Fintype.card_fin, ← hNcast]
        congr 2
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [shiftH, Equiv.coe_fn_mk, signVal_xor, chi_eq_signVal_parityOn, S₀]
        calc
          signVal (h x) * signVal (parityOn S₀ x) * signVal (parityOn S₀ x)
              = signVal (h x) * (signVal (parityOn S₀ x) * signVal (parityOn S₀ x)) := by ring
          _ = signVal (h x) := by rw [signVal_mul_self, mul_one]
      rw [hfs, div_pow]
      have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      change |(N : ℝ) ^ 2 * (T.eval (shiftH h) s₀).toReal -
        (∑ x : BitString n, signVal (h x)) ^ 2| = _
      calc
        |(N : ℝ) ^ 2 * (T.eval (shiftH h) s₀).toReal - (∑ x : BitString n, signVal (h x)) ^ 2|
            = |(N : ℝ) ^ 2 * ((T.eval (shiftH h) s₀).toReal -
                (∑ x : BitString n, signVal (h x)) ^ 2 / (N : ℝ) ^ 2)| := by
              congr 1; field_simp [hN_pos.ne']
        _ = (N : ℝ) ^ 2 * |(T.eval (shiftH h) s₀).toReal -
              (∑ x : BitString n, signVal (h x)) ^ 2 / (N : ℝ) ^ 2| := by
              rw [abs_mul, abs_of_pos hN2]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Equiv.sum_comp shiftH
      (fun h => |(T.eval h s₀).toReal - (fourierSamplingDist n h s₀).toReal|)]
    have hU :
        ∑ h : BooleanFunction n,
            (U h).toReal * |(T.eval h s₀).toReal - (fourierSamplingDist n h s₀).toReal| =
          (∑ h : BooleanFunction n,
            |(T.eval h s₀).toReal - (fourierSamplingDist n h s₀).toReal|) / (2 : ℝ) ^ N := by
      have hu (h : BooleanFunction n) : (U h).toReal = ((2 : ℝ) ^ N)⁻¹ := by
        simp only [U, PMF.uniformOfFintype_apply, hcard]
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
        norm_cast
      simp_rw [hu, ← Finset.mul_sum, div_eq_inv_mul]
    have hs₀' :
        (∑ h : BooleanFunction n,
            |(T.eval h s₀).toReal - (fourierSamplingDist n h s₀).toReal|) / (2 : ℝ) ^ N ≤
          ε / (N : ℝ) := by
      rwa [← hU]
    calc
      (N : ℝ) ^ 2 *
          (∑ h : BooleanFunction n, |(T.eval h s₀).toReal - (fourierSamplingDist n h s₀).toReal|) /
          (2 : ℝ) ^ N
          = (N : ℝ) ^ 2 *
              ((∑ h : BooleanFunction n,
                |(T.eval h s₀).toReal - (fourierSamplingDist n h s₀).toReal|) / (2 : ℝ) ^ N) := by
            ring
      _ ≤ (N : ℝ) ^ 2 * (ε / (N : ℝ)) := by gcongr
      _ = (N : ℝ) * ε := by field_simp [hN_pos.ne']
  -- Step 3: Apply the adaptive subcube lower bound at `S = ∅`.
  have hT'_depth : (shiftTree s₀ T).depth = T.depth := shiftTree_depth s₀ T
  have hfree : (∅ : Finset (BitString n)).card + (shiftTree s₀ T).depth + 2 ≤
      Fintype.card (BitString n) := by
    have hcardN : Fintype.card (BitString n) = N := by simp [N]
    rw [Finset.card_empty, zero_add, hT'_depth, hcardN]
    have h1 : (T.depth : ℝ) + 2 ≤ (N : ℝ) := by
      have hN4' : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    exact_mod_cast h1
  have hlower_raw := expect_abs_sub_sq_sum_ge (shiftTree s₀ T) ∅ (fun _ => false) hfree
  have hsq_raw := expect_queriedSignSum_sq_le (shiftTree s₀ T) ∅ (fun _ => false)
  -- Identify `{i : BitString n // i ∉ ∅} → Bool` with `BooleanFunction n`.
  let eEmpty : ({i : BitString n // i ∉ (∅ : Finset (BitString n))} → Bool) ≃ BooleanFunction n :=
    { toFun := fun z x => z ⟨x, Finset.notMem_empty x⟩
      invFun := fun h ⟨x, _⟩ => h x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpatch_empty (z : {i : BitString n // i ∉ (∅ : Finset (BitString n))} → Bool) :
      patchSubcube ∅ (fun _ => false) z = eEmpty z := by
    funext x; simp [patchSubcube, eEmpty]
  have hcard_empty : Fintype.card (BitString n) - (∅ : Finset (BitString n)).card = N := by
    simp [N]
  have hcardN : Fintype.card (BitString n) = N := by simp [N]
  rw [hcard_empty, hcardN, Finset.card_empty, Nat.cast_zero, zero_add, hT'_depth] at hlower_raw
  rw [hcard_empty, Finset.sum_empty, zero_pow two_ne_zero, zero_add, hT'_depth] at hsq_raw
  simp_rw [hpatch_empty] at hlower_raw hsq_raw
  rw [Equiv.sum_comp eEmpty
    (fun h => |(shiftTree s₀ T).eval h - (∑ x : BitString n, signVal (h x)) ^ 2|)] at hlower_raw
  rw [Equiv.sum_comp eEmpty (fun h => |queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h|)]
    at hlower_raw
  rw [Equiv.sum_comp eEmpty (fun h => (queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h) ^ 2)]
    at hsq_raw
  -- By Cauchy–Schwarz, `𝔼 |queriedSignSum| ≤ √(T.depth)`.
  have hq_avg :
      (∑ h : BooleanFunction n, |queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h|) /
          (2 : ℝ) ^ N ≤ Real.sqrt (T.depth : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BooleanFunction n))
      (fun _ => (1 : ℝ)) (fun h => |queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h|)
    have hcardBF : Fintype.card (BooleanFunction n) = 2 ^ N := by simp [N]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, hcardBF, nsmul_eq_mul,
      mul_one, sq_abs] at hcs
    have hsum_sq :
        ∑ h : BooleanFunction n, (queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h) ^ 2 ≤
          (2 : ℝ) ^ N * (T.depth : ℝ) := by
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N), mul_comm] at hsq_raw
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    have hsq :
        (∑ h : BooleanFunction n, |queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h|) ^ 2 ≤
          (Real.sqrt (T.depth : ℝ) * (2 : ℝ) ^ N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast at hcs
      have h1 : (2 : ℝ) ^ N *
          ∑ h : BooleanFunction n, (queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h) ^ 2 ≤
          (2 : ℝ) ^ N * ((2 : ℝ) ^ N * (T.depth : ℝ)) := by gcongr
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  -- Final arithmetic contradiction:
  -- `(N - T.depth)/60 - 2 √(N * T.depth) ≤ N * ε` fails for `T.depth ≤ N/100000`, `ε < 1/200`.
  have hsqrt_prod :
      2 * Real.sqrt (N : ℝ) * Real.sqrt (T.depth : ℝ) ≤ (N : ℝ) / 100 := by
    have h1 : Real.sqrt (T.depth : ℝ) ≤ Real.sqrt ((N : ℝ) / 100000) := Real.sqrt_le_sqrt hle'
    have h2 : Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) / 100000) ≤ (N : ℝ) / 200 := by
      rw [← Real.sqrt_mul hN_pos.le]
      have hle2 : (N : ℝ) * ((N : ℝ) / 100000) ≤ ((N : ℝ) / 200) ^ 2 := by
        nlinarith
      calc
        Real.sqrt ((N : ℝ) * ((N : ℝ) / 100000)) ≤ Real.sqrt (((N : ℝ) / 200) ^ 2) :=
          Real.sqrt_le_sqrt hle2
        _ = (N : ℝ) / 200 := Real.sqrt_sq (by positivity)
    have h3 : Real.sqrt (N : ℝ) * Real.sqrt (T.depth : ℝ) ≤
        Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) / 100000) := by gcongr
    linarith
  have hcomb : ((N : ℝ) - (T.depth : ℝ)) / 60 - (N : ℝ) / 100 ≤ (N : ℝ) * ε := by
    have h2 : 2 * Real.sqrt (N : ℝ) *
        ((∑ h : BooleanFunction n, |queriedSignSum (shiftTree s₀ T) ∅ (fun _ => false) h|) /
          (2 : ℝ) ^ N) ≤ 2 * Real.sqrt (N : ℝ) * Real.sqrt (T.depth : ℝ) := by gcongr
    linarith
  have hNε : (N : ℝ) * ε < (N : ℝ) / 200 := by nlinarith
  linarith [hle', hN_pos]

end Papers.arxiv_1612_06546
