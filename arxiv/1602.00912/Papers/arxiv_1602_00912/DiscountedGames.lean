module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fareed Arif, "From $\mu$-Calculus to
   Alternating Tree Automata using Parity Games", arXiv:1602.00912,
   https://arxiv.org/abs/1602.00912. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_00912.TotalizeCompress
public import Mathlib.Data.Rat.Defs

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jurdziński (1998) Discounted-Payoff Reduction for Finite Parity Games

Formalizes the polynomial-size unique-fixed-point discounted-game reduction of Jurdziński (1998)
that places finite parity-game solving in `UP ∩ coUP`:

1. Exact rational discount parameters `discBase`, `discDenom`, `discGamma`, and `discWeight`.
2. Exact rational discounted payoff `funcVal` for any functional graph `σ : Fin M → Fin M`,
   with closed-form rational values having denominator `≤ D ^ (2 * M)` and numerator
   `≤ B ^ (2 * M) * D ^ (2 * M)`, strictly positive iff the reachable cycle has even maximum
   priority and strictly negative iff odd (with explicit gap `≥ 1 / (4 * M * (M + 1))`).
3. Finite-strategy Howard/Shapley best-response construction establishing existence, uniqueness,
   sign separation, and polynomial bit-size bounds of the unique rational Bellman fixed point
   `x* : Fin M → ℚ` satisfying `IsBellmanFixedPoint`.

## Main definitions

- `discBase`, `discDenom`, `discGamma`, `discWeight`: exact rational discount parameters.
- `IsBellmanFixedPoint`: exact rational Bellman optimality equation for a total parity game.

## Main results

- `bellmanFixedPoint_unique`: uniqueness of any rational Bellman fixed point via `γ`-contraction.
- `exists_unique_bellmanFixedPoint`: existence, uniqueness, sign separation
  (`x* v > 0 ↔ Player 0 wins`, `x* v < 0 ↔ Player 1 wins`), and exact `ℚ` numerator/denominator
  bounds `den ≤ D ^ (2 * M)`, `|num| ≤ B ^ (2 * M) * D ^ (2 * M)`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-! ### Part 1: Discounted-Game Parameters and Exact Functional-Graph Lasso Payoffs -/

/-- Base `B = M + 1` for priority weights. -/
@[expose] def discBase (M : ℕ) : ℕ := M + 1

/-- Discount denominator `D = 4 * M^2 * (M + 1) * (M + 1)^(2 * M)`. -/
@[expose] def discDenom (M : ℕ) : ℕ := 4 * M ^ 2 * (M + 1) * (M + 1) ^ (2 * M)

/-- Discount factor `γ = (D - 1) / D ∈ (0, 1)`. -/
@[expose] def discGamma (M : ℕ) : ℚ := ((discDenom M - 1 : ℕ) : ℚ) / (discDenom M : ℚ)

/-- Priority weight `w(p) = (-B)^p ∈ ℚ`. -/
@[expose] def discWeight (M p : ℕ) : ℚ := (-(discBase M : ℚ)) ^ p

theorem discBase_eq_succ (M : ℕ) : discBase M = M + 1 := rfl
theorem discDenom_eq_mul (M : ℕ) :
    discDenom M = 4 * M ^ 2 * (M + 1) * (M + 1) ^ (2 * M) := rfl
theorem discGamma_eq_div (M : ℕ) :
    discGamma M = ((discDenom M - 1 : ℕ) : ℚ) / (discDenom M : ℚ) := rfl
theorem discWeight_eq_pow (M p : ℕ) : discWeight M p = (-(discBase M : ℚ)) ^ p := rfl

theorem discDenom_pos {M : ℕ} (hM : 1 ≤ M) : 32 ≤ discDenom M := by
  simp only [discDenom]
  have h1 : 1 ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul hM hM
  have h2 : 2 ≤ M + 1 := by omega
  have h3 : 4 ≤ (M + 1) ^ (2 * M) :=
    (Nat.pow_le_pow_left h2 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    32 = 4 * 1 * 2 * 4 := by norm_num
    _ ≤ 4 * M ^ 2 * (M + 1) * (M + 1) ^ (2 * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2) h3

theorem discGamma_pos {M : ℕ} (hM : 1 ≤ M) : 0 < discGamma M := by
  have hD := discDenom_pos hM
  simp only [discGamma]
  have hnum : (0 : ℚ) < ((discDenom M - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < discDenom M - 1 by omega)
  have hden : (0 : ℚ) < (discDenom M : ℚ) := by
    exact_mod_cast (show 0 < discDenom M by omega)
  exact div_pos hnum hden

theorem discGamma_lt_one {M : ℕ} (hM : 1 ≤ M) : discGamma M < 1 := by
  have hD := discDenom_pos hM
  simp only [discGamma]
  have hden : (0 : ℚ) < (discDenom M : ℚ) := by
    exact_mod_cast (show 0 < discDenom M by omega)
  rw [div_lt_one hden]
  exact_mod_cast (show discDenom M - 1 < discDenom M by omega)

theorem one_sub_discGamma {M : ℕ} (hM : 1 ≤ M) :
    1 - discGamma M = 1 / (discDenom M : ℚ) := by
  have hD := discDenom_pos hM
  have hD0 : (discDenom M : ℚ) ≠ 0 := by
    exact_mod_cast (show discDenom M ≠ 0 by omega)
  simp only [discGamma]
  have hsub : ((discDenom M - 1 : ℕ) : ℚ) = (discDenom M : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub]
  field_simp [hD0]
  ring

private theorem geom_sum_mul_one_sub (γ : ℚ) :
    ∀ n : ℕ, (∑ r ∈ Finset.range n, γ ^ r) * (1 - γ) = 1 - γ ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub γ n, pow_succ]
    ring

private theorem one_sub_mul_geom_sum (γ : ℚ) (n : ℕ) :
    (1 - γ) * (∑ r ∈ Finset.range n, γ ^ r) = 1 - γ ^ n := by
  rw [mul_comm, geom_sum_mul_one_sub]

/-- Bernoulli inequality on `ℚ`: `(1 - ε) ^ k ≥ 1 - k * ε` for `0 ≤ ε ≤ 1`. -/
private theorem bernoulli_sub_rat {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℚ) * ε ≤ (1 - ε) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_sub_rat h0 h1 k
    have hnn : 0 ≤ 1 - ε := by linarith
    have hmul : (1 - (k : ℚ) * ε) * (1 - ε) ≤ (1 - ε) ^ k * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih hnn
    have hquad : 1 - ((k + 1 : ℕ) : ℚ) * ε ≤ (1 - (k : ℚ) * ε) * (1 - ε) := by
      push_cast
      have hke : 0 ≤ (k : ℚ) * ε ^ 2 := by positivity
      nlinarith
    rw [pow_succ]
    exact hquad.trans hmul

/-- Every finite functional graph `σ : Fin M → Fin M` reaches a simple cycle from any `v` within
`M` steps: `∃ s L, 1 ≤ L ∧ s + L ≤ M ∧ σ^[s + L] v = σ^[s] v`. -/
private theorem exists_lasso {M : ℕ} (σ : Fin M → Fin M) (v : Fin M) :
    ∃ s L : ℕ, 1 ≤ L ∧ s + L ≤ M ∧ σ^[s + L] v = σ^[s] v := by
  have hnotinj : ¬ Function.Injective fun i : Fin (M + 1) => σ^[i.1] v := fun hinj => by
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · refine ⟨a.1, b.1 - a.1, by omega, by omega, ?_⟩
    have : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [this]; exact hab.symm
  · refine ⟨b.1, a.1 - b.1, by omega, by omega, ?_⟩
    have : b.1 + (a.1 - b.1) = a.1 := by omega
    rw [this]; exact hab

/-- Exact closed-form rational discounted payoff of following a lasso `(s, L)` in functional graph
`σ` from vertex `v`. -/
private def lassoVal {M : ℕ} (G : FinParityGame M) (σ : Fin M → Fin M) (v : Fin M)
    (s L : ℕ) : ℚ :=
  let γ := discGamma M
  (1 - γ) * (∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))) +
    γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
      (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)))

private theorem one_sub_gamma_pow_pos {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    0 < 1 - discGamma M ^ L := by
  have h0 : 0 ≤ discGamma M := le_of_lt (discGamma_pos hM)
  have h1 : discGamma M < 1 := discGamma_lt_one hM
  have hpow : discGamma M ^ L < 1 := pow_lt_one₀ h0 h1 (by omega)
  linarith

/-- One-step Bellman shift invariance of `lassoVal`: if `σ^[s + L] v = σ^[s] v` and `1 ≤ L`, then
`lassoVal` is independent of the choice of `(s, L)` and satisfies the one-step Bellman equation. -/
private theorem lassoVal_indep_and_step {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (σ : Fin M → Fin M) :
    (∀ v s₁ L₁ s₂ L₂, 1 ≤ L₁ → 1 ≤ L₂ →
      σ^[s₁ + L₁] v = σ^[s₁] v → σ^[s₂ + L₂] v = σ^[s₂] v →
      lassoVal G σ v s₁ L₁ = lassoVal G σ v s₂ L₂) ∧
    (∀ v s L, 1 ≤ L → σ^[s + L] v = σ^[s] v →
      ∃ s' L', 1 ≤ L' ∧ σ^[s' + L'] (σ v) = σ^[s'] (σ v) ∧
        lassoVal G σ v s L =
          (1 - discGamma M) * discWeight M (G.prio v) +
          discGamma M * lassoVal G σ (σ v) s' L') := by
  set γ := discGamma M
  have hshift_one : ∀ v s L, 1 ≤ L → σ^[s + L] v = σ^[s] v →
      lassoVal G σ v (s + 1) L = lassoVal G σ v s L := by
    intro v s L hL hcyc
    have hden_ne : 1 - γ ^ L ≠ 0 := ne_of_gt (one_sub_gamma_pow_pos hM hL)
    have hstem : ∑ k ∈ Finset.range (s + 1), γ ^ k * discWeight M (G.prio (σ^[k] v)) =
        (∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))) +
        γ ^ s * discWeight M (G.prio (σ^[s] v)) := Finset.sum_range_succ _ s
    have hcyc_sum :
        γ * (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + 1 + r] v))) +
          (1 - γ ^ L) * discWeight M (G.prio (σ^[s] v)) =
        ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) := by
      have hL1 : L = (L - 1) + 1 := by omega
      have hmul_sum : γ * (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + 1 + r] v))) =
          ∑ r ∈ Finset.range L, γ ^ (r + 1) * discWeight M (G.prio (σ^[s + (r + 1)] v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hidx : s + 1 + r = s + (r + 1) := by omega
        rw [hidx, pow_succ']; ring
      rw [hmul_sum]
      conv_rhs => rw [hL1, Finset.sum_range_succ']
      conv_lhs => rw [hL1, Finset.sum_range_succ]
      simp only [pow_zero, one_mul, add_zero]
      have hwrap : σ^[s + (L - 1 + 1)] v = σ^[s] v := by
        have : s + (L - 1 + 1) = s + L := by omega
        rw [this]; exact hcyc
      rw [hwrap, ← hL1]
      ring
    dsimp only [lassoVal]
    change (1 - γ) * (∑ k ∈ Finset.range (s + 1), γ ^ k * discWeight M (G.prio (σ^[k] v))) +
        γ ^ (s + 1) * ((1 - γ) / (1 - γ ^ L)) *
          (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + 1 + r] v))) =
      (1 - γ) * (∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))) +
        γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
          (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)))
    rw [hstem, pow_succ]
    field_simp [hden_ne]
    rw [← hcyc_sum]
    ring
  have hshift_add : ∀ v s L d, 1 ≤ L → σ^[s + L] v = σ^[s] v →
      lassoVal G σ v (s + d) L = lassoVal G σ v s L := by
    intro v s L d hL hcyc
    induction d with
    | zero => simp
    | succ k ihk =>
      have hcyc_k : σ^[s + k + L] v = σ^[s + k] v := by
        have h1 : s + k + L = k + (s + L) := by omega
        have h2 : s + k = k + s := by omega
        rw [h1, h2]
        simp only [Function.iterate_add_apply, hcyc]
      rw [← Nat.add_assoc, hshift_one v (s + k) L hL hcyc_k, ihk]
  have hmul_L : ∀ v s L m, 1 ≤ L → 1 ≤ m → σ^[s + L] v = σ^[s] v →
      lassoVal G σ v s (m * L) = lassoVal G σ v s L := by
    intro v s L m hL hm hcyc
    have hdenL : 1 - γ ^ L ≠ 0 := ne_of_gt (one_sub_gamma_pow_pos hM hL)
    have hdenmL : 1 - γ ^ (m * L) ≠ 0 :=
      ne_of_gt (one_sub_gamma_pow_pos hM (Nat.mul_pos hm hL))
    have hper : ∀ q r, σ^[s + (q * L + r)] v = σ^[s + r] v := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q' ihq =>
        intro r
        have h1 : s + ((q' + 1) * L + r) = (q' * L + r) + (s + L) := by ring
        have h2 : s + (q' * L + r) = (q' * L + r) + s := by ring
        rw [h1, Function.iterate_add_apply, hcyc, ← Function.iterate_add_apply, ← h2, ihq r]
    have hblock : ∀ k : ℕ,
        ∑ i ∈ Finset.range (k * L), γ ^ i * discWeight M (G.prio (σ^[s + i] v)) =
          (∑ q ∈ Finset.range k, (γ ^ L) ^ q) *
            (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v))) := by
      intro k
      induction k with
      | zero => simp
      | succ k' ihk =>
        have hmul : (k' + 1) * L = k' * L + L := by ring
        rw [hmul, Finset.sum_range_add, ihk, Finset.sum_range_succ, add_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hper k' r, pow_add, pow_mul]
        ring
    have hgeom : (∑ q ∈ Finset.range m, (γ ^ L) ^ q) * (1 - γ ^ L) = 1 - γ ^ (m * L) := by
      rw [geom_sum_mul_one_sub (γ ^ L) m, ← pow_mul, mul_comm L m]
    dsimp only [lassoVal]
    change (1 - γ) * (∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))) +
        γ ^ s * ((1 - γ) / (1 - γ ^ (m * L))) *
          (∑ r ∈ Finset.range (m * L), γ ^ r * discWeight M (G.prio (σ^[s + r] v))) =
      (1 - γ) * (∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))) +
        γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
          (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)))
    rw [hblock m]
    field_simp [hdenL, hdenmL]
    rw [← hgeom]
    ring
  refine ⟨?_, ?_⟩
  · intro v s₁ L₁ s₂ L₂ hL₁ hL₂ hc₁ hc₂
    let s := s₁ + s₂
    have h1 : lassoVal G σ v s L₁ = lassoVal G σ v s₁ L₁ := hshift_add v s₁ L₁ s₂ hL₁ hc₁
    have h2 : lassoVal G σ v s L₂ = lassoVal G σ v s₂ L₂ := by
      have : s = s₂ + s₁ := Nat.add_comm s₁ s₂
      rw [this]; exact hshift_add v s₂ L₂ s₁ hL₂ hc₂
    have hcs1 : σ^[s + L₁] v = σ^[s] v := by
      have ha : s + L₁ = s₂ + (s₁ + L₁) := by omega
      have hb : s = s₂ + s₁ := by omega
      rw [ha, hb]; simp only [Function.iterate_add_apply, hc₁]
    have hcs2 : σ^[s + L₂] v = σ^[s] v := by
      have ha : s + L₂ = s₁ + (s₂ + L₂) := by omega
      have hb : s = s₁ + s₂ := rfl
      rw [ha, hb]; simp only [Function.iterate_add_apply, hc₂]
    have hm1 := hmul_L v s L₁ L₂ hL₁ hL₂ hcs1
    have hm2 := hmul_L v s L₂ L₁ hL₂ hL₁ hcs2
    rw [mul_comm L₂ L₁] at hm1
    rw [← h1, ← h2, ← hm1, hm2]
  · intro v s L hL hcyc
    have hstep1 : lassoVal G σ v (s + 1) L = lassoVal G σ v s L := hshift_one v s L hL hcyc
    refine ⟨s, L, hL, ?_, ?_⟩
    · rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply', Function.iterate_succ_apply', hcyc]
    · rw [← hstep1]
      simp only [lassoVal, Finset.sum_range_succ', pow_zero, one_mul, Function.iterate_zero_apply]
      have hsum_stem :
          (∑ k ∈ Finset.range s, γ ^ (k + 1) * discWeight M (G.prio (σ^[k + 1] v))) =
          γ * ∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] (σ v))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', Function.iterate_succ_apply]; ring
      have hsum_cyc :
          (∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + 1 + r] v))) =
          ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] (σ v))) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hidx : s + 1 + r = (s + r) + 1 := by omega
        rw [hidx, Function.iterate_succ_apply]
      rw [hsum_stem, hsum_cyc, pow_succ']
      ring

/-- Canonical rational discounted payoff of a functional graph `σ : Fin M → Fin M` at `v`. -/
private noncomputable def funcVal {M : ℕ} (G : FinParityGame M)
    (σ : Fin M → Fin M) (v : Fin M) : ℚ :=
  let h := exists_lasso σ v
  lassoVal G σ v h.choose h.choose_spec.choose

private theorem funcVal_eq_lassoVal {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (σ : Fin M → Fin M) (v : Fin M) {s L : ℕ} (hL : 1 ≤ L) (hcyc : σ^[s + L] v = σ^[s] v) :
    funcVal G σ v = lassoVal G σ v s L := by
  dsimp only [funcVal]
  have hspec := (exists_lasso σ v).choose_spec.choose_spec
  exact (lassoVal_indep_and_step hM G σ).1 v _ _ s L hspec.1 hL hspec.2.2 hcyc

private theorem funcVal_eq_step {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (σ : Fin M → Fin M) (v : Fin M) :
    funcVal G σ v =
      (1 - discGamma M) * discWeight M (G.prio v) + discGamma M * funcVal G σ (σ v) := by
  obtain ⟨s, L, hL, _, hcyc⟩ := exists_lasso σ v
  obtain ⟨s', L', hL', hcyc', heq⟩ := (lassoVal_indep_and_step hM G σ).2 v s L hL hcyc
  rw [funcVal_eq_lassoVal hM G σ v hL hcyc, funcVal_eq_lassoVal hM G σ (σ v) hL' hcyc']
  exact heq

/-- Contraction comparison principle for a functional graph `σ`. -/
private theorem le_funcVal_of_le_step {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (σ : Fin M → Fin M) (y : Fin M → ℚ)
    (hstep : ∀ v, y v ≤ (1 - discGamma M) * discWeight M (G.prio v) + discGamma M * y (σ v)) :
    ∀ v, y v ≤ funcVal G σ v := by
  have hγ_nn : 0 ≤ discGamma M := le_of_lt (discGamma_pos hM)
  have hγ_lt1 : discGamma M < 1 := discGamma_lt_one hM
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨v₀, _, hv₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun v => y v - funcVal G σ v) hne
  have hδ_le : y v₀ - funcVal G σ v₀ ≤ 0 := by
    have h1 := hstep v₀
    have h2 := funcVal_eq_step hM G σ v₀
    have h3 := hv₀_max (σ v₀) (Finset.mem_univ _)
    have h4 : y v₀ - funcVal G σ v₀ ≤ discGamma M * (y (σ v₀) - funcVal G σ (σ v₀)) := by
      linarith
    have h5 : discGamma M * (y (σ v₀) - funcVal G σ (σ v₀)) ≤
        discGamma M * (y v₀ - funcVal G σ v₀) := mul_le_mul_of_nonneg_left h3 hγ_nn
    nlinarith
  intro v
  have := hv₀_max v (Finset.mem_univ _)
  linarith

private theorem funcVal_le_of_step_le {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (σ : Fin M → Fin M) (y : Fin M → ℚ)
    (hstep : ∀ v, (1 - discGamma M) * discWeight M (G.prio v) + discGamma M * y (σ v) ≤ y v) :
    ∀ v, funcVal G σ v ≤ y v := by
  have hγ_nn : 0 ≤ discGamma M := le_of_lt (discGamma_pos hM)
  have hγ_lt1 : discGamma M < 1 := discGamma_lt_one hM
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨v₀, _, hv₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun v => funcVal G σ v - y v) hne
  have hδ_le : funcVal G σ v₀ - y v₀ ≤ 0 := by
    have h1 := hstep v₀
    have h2 := funcVal_eq_step hM G σ v₀
    have h3 := hv₀_max (σ v₀) (Finset.mem_univ _)
    have h4 : funcVal G σ v₀ - y v₀ ≤ discGamma M * (funcVal G σ (σ v₀) - y (σ v₀)) := by
      linarith
    have h5 : discGamma M * (funcVal G σ (σ v₀) - y (σ v₀)) ≤
        discGamma M * (funcVal G σ v₀ - y v₀) := mul_le_mul_of_nonneg_left h3 hγ_nn
    nlinarith
  intro v
  have := hv₀_max v (Finset.mem_univ _)
  linarith

/-- Sign separation of `funcVal`: if all priorities are `< 2 * M`, then `funcVal G σ v ≥ gap` iff
the cycle of `σ` from `v` has even maximum priority, and `≤ -gap` otherwise. -/
private theorem funcVal_sign_separation {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (hprio : ∀ u, G.prio u < 2 * M) (σ : Fin M → Fin M) (v : Fin M) :
    (⟨fun k => σ^[k] v⟩ ∈ MaxParityWin G.prio →
        (1 : ℚ) / (4 * M * (M + 1)) ≤ funcVal G σ v) ∧
    (⟨fun k => σ^[k] v⟩ ∉ MaxParityWin G.prio →
        funcVal G σ v ≤ -((1 : ℚ) / (4 * M * (M + 1)))) := by
  obtain ⟨s, L, hL, hsL, hcyc⟩ := exists_lasso σ v
  rw [funcVal_eq_lassoVal hM G σ v hL hcyc]
  set B : ℕ := discBase M
  set D : ℕ := discDenom M
  set γ : ℚ := discGamma M
  have hD32 : 32 ≤ D := discDenom_pos hM
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (show 0 < D by omega)
  have hB2 : 2 ≤ B := by simp only [B, discBase]; omega
  have hB_pos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have h1γ : 1 - γ = 1 / (D : ℚ) := one_sub_discGamma hM
  have h1γ_pos : 0 < 1 - γ := by rw [h1γ]; exact div_pos zero_lt_one hD_pos
  have hγ_pos : 0 < γ := discGamma_pos hM
  have hγ_le1 : γ ≤ 1 := le_of_lt (discGamma_lt_one hM)
  have hγ_pow_ge : ∀ k : ℕ, 1 - (k : ℚ) / (D : ℚ) ≤ γ ^ k := fun k => by
    have hγ_eq : γ = 1 - 1 / (D : ℚ) := by linarith [h1γ]
    rw [hγ_eq]
    have h0 : (0 : ℚ) ≤ 1 / (D : ℚ) := div_nonneg zero_le_one (le_of_lt hD_pos)
    have h1 : (1 : ℚ) / (D : ℚ) ≤ 1 := by
      rw [div_le_one hD_pos]; exact_mod_cast (by omega : 1 ≤ D)
    have hb := bernoulli_sub_rat h0 h1 k
    rwa [mul_one_div] at hb
  have hγ_pow_le1 : ∀ k : ℕ, γ ^ k ≤ 1 := fun k => pow_le_one₀ (le_of_lt hγ_pos) hγ_le1
  have hw_abs : ∀ u : Fin M, |discWeight M (G.prio u)| = (B : ℚ) ^ (G.prio u) := fun u => by
    simp only [discWeight, B, abs_pow, abs_neg, abs_of_pos hB_pos]
  have hw_le_top : ∀ u : Fin M, |discWeight M (G.prio u)| ≤ (B : ℚ) ^ (2 * M) := fun u => by
    rw [hw_abs u]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ B)) (Nat.le_of_lt (hprio u))
  have hstem_abs : |(1 - γ) * ∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))| ≤
      (1 : ℚ) / (4 * M * (M + 1)) := by
    rw [abs_mul, abs_of_pos h1γ_pos]
    have hsum_le : |∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))| ≤
        (M : ℚ) * (B : ℚ) ^ (2 * M) := by
      calc
        |∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))|
            ≤ ∑ k ∈ Finset.range s, |γ ^ k * discWeight M (G.prio (σ^[k] v))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range s, (B : ℚ) ^ (2 * M) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hγ_pos) k)]
          calc
            γ ^ k * |discWeight M (G.prio (σ^[k] v))| ≤ 1 * (B : ℚ) ^ (2 * M) :=
              mul_le_mul (hγ_pow_le1 k) (hw_le_top _) (abs_nonneg _) zero_le_one
            _ = (B : ℚ) ^ (2 * M) := one_mul _
        _ = (s : ℚ) * (B : ℚ) ^ (2 * M) := by simp
        _ ≤ (M : ℚ) * (B : ℚ) ^ (2 * M) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s ≤ M)) (by positivity)
    have hstep : (1 - γ) * ((M : ℚ) * (B : ℚ) ^ (2 * M)) = (1 : ℚ) / (4 * M * (M + 1)) := by
      rw [h1γ]
      have hD_eq : (D : ℚ) = 4 * (M : ℚ) ^ 2 * ((M : ℚ) + 1) * (B : ℚ) ^ (2 * M) := by
        simp only [D, discDenom, B, discBase]; push_cast; ring
      rw [hD_eq]
      have hM_ne : (M : ℚ) ≠ 0 := ne_of_gt hM_pos
      have hM1_ne : ((M : ℚ) + 1) ≠ 0 := by positivity
      have hB_ne : (B : ℚ) ^ (2 * M) ≠ 0 := by positivity
      field_simp [hM_ne, hM1_ne, hB_ne]
    exact (mul_le_mul_of_nonneg_left hsum_le (le_of_lt h1γ_pos)).trans_eq hstep
  have hne_L : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hL⟩
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    Finset.exists_max_image (Finset.range L) (fun r => G.prio (σ^[s + r] v)) hne_L
  set pstar := G.prio (σ^[s + r₀] v)
  have hr₀_lt : r₀ < L := Finset.mem_range.mp hr₀_mem
  have hcyc_per : ∀ q r, σ^[s + (q * L + r)] v = σ^[s + r] v := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q' ihq =>
      intro r
      have h1 : s + ((q' + 1) * L + r) = (q' * L + r) + (s + L) := by ring
      have h2 : s + (q' * L + r) = (q' * L + r) + s := by ring
      rw [h1, Function.iterate_add_apply, hcyc, ← Function.iterate_add_apply, ← h2, ihq r]
  have hmax_seq_iff : (⟨fun k => σ^[k] v⟩ : ωSequence (Fin M)) ∈ MaxParityWin G.prio ↔
    Even pstar := by
    have hfreq : ∃ᶠ k in Filter.atTop, G.prio (σ^[k] v) = pstar := by
      rw [Filter.frequently_atTop]
      intro K
      refine ⟨s + (K * L + r₀), ?_, ?_⟩
      · have : K ≤ K * L := Nat.le_mul_of_pos_right K hL; omega
      · rw [hcyc_per K r₀]
    have hev : ∀ᶠ k in Filter.atTop, G.prio (σ^[k] v) ≤ pstar := by
      rw [Filter.eventually_atTop]
      refine ⟨s, fun k hk => ?_⟩
      have hdiv : k = s + ((k - s) / L * L + (k - s) % L) := by
        have := Nat.div_add_mod (k - s) L
        rw [mul_comm] at this; omega
      rw [hdiv, hcyc_per]
      exact hr₀_max _ (Finset.mem_range.mpr (Nat.mod_lt _ hL))
    constructor
    · intro hwin
      by_contra hodd
      have hloss := (not_mem_maxParityWin_iff_of_bdd G.prio_le_maxPrio ⟨fun k => σ^[k] v⟩).mpr
        ⟨pstar, Nat.not_even_iff_odd.mp hodd, hfreq, hev⟩
      exact hloss hwin
    · intro heven
      exact (mem_maxParityWin_iff_of_bdd G.prio_le_maxPrio ⟨fun k => σ^[k] v⟩).mpr
        ⟨pstar, heven, hfreq, hev⟩
  have hMD_nat : 4 * M * (M + 1) ≤ D := by
    have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
    have hpow : 1 ≤ (M + 1) ^ (2 * M) := Nat.one_le_pow _ _ (by omega)
    simp only [D, discDenom]
    calc
      4 * M * (M + 1) = 4 * M * (M + 1) * 1 := by ring
      _ ≤ 4 * M ^ 2 * (M + 1) * (M + 1) ^ (2 * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (M + 1) (Nat.mul_le_mul_left 4 hM2)) hpow
  have hcoef_ge : (1 : ℚ) / (2 * M) ≤ γ ^ s * ((1 - γ) / (1 - γ ^ L)) := by
    have hγs_ge : (1 : ℚ) / 2 ≤ γ ^ s := by
      have h1 := hγ_pow_ge s
      have h2 : (s : ℚ) / (D : ℚ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℚ) < 2)]
        have hs_le : s * 2 ≤ 1 * D := by nlinarith
        exact_mod_cast hs_le
      linarith
    have h1γL_le : 1 - γ ^ L ≤ (M : ℚ) * (1 - γ) := by
      rw [← geom_sum_mul_one_sub γ L]
      have hsum_le : ∑ r ∈ Finset.range L, γ ^ r ≤ (M : ℚ) := by
        calc
          ∑ r ∈ Finset.range L, γ ^ r ≤ ∑ _r ∈ Finset.range L, (1 : ℚ) :=
            Finset.sum_le_sum fun r _ => hγ_pow_le1 r
          _ = (L : ℚ) := by simp
          _ ≤ (M : ℚ) := by exact_mod_cast (show L ≤ M by omega)
      exact mul_le_mul_of_nonneg_right hsum_le (le_of_lt h1γ_pos)
    have hfrac_ge : (1 : ℚ) / (M : ℚ) ≤ (1 - γ) / (1 - γ ^ L) := by
      rw [div_le_div_iff₀ hM_pos (one_sub_gamma_pow_pos hM hL)]
      linarith
    have hmul := mul_le_mul hγs_ge hfrac_ge (div_nonneg zero_le_one (le_of_lt hM_pos))
      (pow_nonneg (le_of_lt hγ_pos) s)
    calc
      (1 : ℚ) / (2 * M) = (1 / 2) * (1 / (M : ℚ)) := by ring
      _ ≤ γ ^ s * ((1 - γ) / (1 - γ ^ L)) := hmul
  have hMD_le : (M : ℚ) / (D : ℚ) ≤ 1 / (M + 1 : ℚ) := by
    have hM1_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    rw [div_le_div_iff₀ hD_pos hM1_pos]
    have h1 : M * (M + 1) ≤ 1 * D := by nlinarith
    exact_mod_cast h1
  have hcyc_signed :
      (Even pstar → (1 : ℚ) / (M + 1 : ℚ) ≤
        ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v))) ∧
      (¬ Even pstar →
        ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) ≤
          -((1 : ℚ) / (M + 1 : ℚ))) := by
    have hsplit : ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) =
        γ ^ r₀ * discWeight M pstar +
          ∑ r ∈ (Finset.range L).erase r₀, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) := by
      exact (Finset.add_sum_erase (Finset.range L)
        (fun r => γ ^ r * discWeight M (G.prio (σ^[s + r] v))) hr₀_mem).symm
    have hB_pow_ge1 : (1 : ℚ) ≤ (B : ℚ) ^ pstar :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ B))
    have hγr₀_ge : 1 - (M : ℚ) / (D : ℚ) ≤ γ ^ r₀ := by
      have h1 := hγ_pow_ge r₀
      have h2 : (r₀ : ℚ) / (D : ℚ) ≤ (M : ℚ) / (D : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show r₀ ≤ M by omega)) (le_of_lt hD_pos)
      linarith
    have htail_bound : ∀ (sign : ℚ), (sign = 1 ∧ Even pstar ∨ sign = -1 ∧ ¬ Even pstar) →
        (1 : ℚ) / (M + 1 : ℚ) * (B : ℚ) ^ pstar ≤
          sign * ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) := by
      intro sign hsign
      have hlead : sign * discWeight M pstar = (B : ℚ) ^ pstar := by
        simp only [discWeight, B]
        rcases hsign with ⟨rfl, hev⟩ | ⟨rfl, hodd⟩
        · rw [one_mul, hev.neg_pow]
        · rw [neg_one_mul, (Nat.not_even_iff_odd.mp hodd).neg_pow, neg_neg]
      have hother : ∀ r ∈ (Finset.range L).erase r₀,
          -((B : ℚ) ^ pstar / (B : ℚ)) ≤ sign * (γ ^ r * discWeight M (G.prio (σ^[s + r] v))) := by
        intro r hr
        have hrmem := Finset.mem_of_mem_erase hr
        have hle := hr₀_max r hrmem
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hB_eq : (B : ℚ) ^ (G.prio (σ^[s + r] v)) ≤ (B : ℚ) ^ pstar / (B : ℚ) := by
            rw [le_div_iff₀ hB_pos, ← pow_succ]
            exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ B)) (Nat.succ_le_of_lt hlt)
          have habs : |sign * (γ ^ r * discWeight M (G.prio (σ^[s + r] v)))| ≤
              (B : ℚ) ^ pstar / (B : ℚ) := by
            have hsign_abs : |sign| = 1 := by rcases hsign with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
            rw [abs_mul, hsign_abs, one_mul, abs_mul,
              abs_of_nonneg (pow_nonneg (le_of_lt hγ_pos) r), hw_abs]
            calc
              γ ^ r * (B : ℚ) ^ (G.prio (σ^[s + r] v)) ≤ 1 * ((B : ℚ) ^ pstar / (B : ℚ)) :=
                mul_le_mul (hγ_pow_le1 r) hB_eq (by positivity) zero_le_one
              _ = (B : ℚ) ^ pstar / (B : ℚ) := one_mul _
          exact neg_le_of_abs_le habs
        · have hpos : 0 ≤ sign * (γ ^ r * discWeight M (G.prio (σ^[s + r] v))) := by
            rw [heq, mul_left_comm, hlead]; positivity
          have hneg : -((B : ℚ) ^ pstar / (B : ℚ)) ≤ 0 := by
            have : (0 : ℚ) ≤ (B : ℚ) ^ pstar / (B : ℚ) := by positivity
            linarith
          exact hneg.trans hpos
      have hcard_er : (((Finset.range L).erase r₀).card : ℚ) ≤ (M : ℚ) - 1 := by
        rw [Finset.card_erase_of_mem hr₀_mem, Finset.card_range]
        have h1 : L - 1 ≤ M - 1 := by omega
        have h2 : ((L - 1 : ℕ) : ℚ) ≤ ((M - 1 : ℕ) : ℚ) := by exact_mod_cast h1
        rw [Nat.cast_sub hM, Nat.cast_one] at h2
        exact h2
      have hsum_er :
          -(((M : ℚ) - 1) * ((B : ℚ) ^ pstar / (B : ℚ))) ≤
            ∑ r ∈ (Finset.range L).erase r₀,
              sign * (γ ^ r * discWeight M (G.prio (σ^[s + r] v))) := by
        have h1 := Finset.sum_le_sum hother
        simp only [Finset.sum_const, nsmul_eq_mul] at h1
        have hneg_le : -(((M : ℚ) - 1) * ((B : ℚ) ^ pstar / (B : ℚ))) ≤
            (((Finset.range L).erase r₀).card : ℚ) * (-((B : ℚ) ^ pstar / (B : ℚ))) := by
          have : (((Finset.range L).erase r₀).card : ℚ) * ((B : ℚ) ^ pstar / (B : ℚ)) ≤
              ((M : ℚ) - 1) * ((B : ℚ) ^ pstar / (B : ℚ)) :=
            mul_le_mul_of_nonneg_right hcard_er (by positivity)
          linarith
        exact hneg_le.trans h1
      rw [hsplit, mul_add, Finset.mul_sum, mul_left_comm sign (γ ^ r₀), hlead]
      have h1 : (1 - (M : ℚ) / (D : ℚ)) * (B : ℚ) ^ pstar ≤ γ ^ r₀ * (B : ℚ) ^ pstar :=
        mul_le_mul_of_nonneg_right hγr₀_ge (by positivity)
      have hB_eq_M1 : (B : ℚ) = (M : ℚ) + 1 := by simp [B, discBase]
      have hcomb : (1 : ℚ) / (M + 1 : ℚ) * (B : ℚ) ^ pstar ≤
          (1 - (M : ℚ) / (D : ℚ)) * (B : ℚ) ^ pstar -
            ((M : ℚ) - 1) * ((B : ℚ) ^ pstar / (B : ℚ)) := by
        have hM1_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
        have hdiff : (1 : ℚ) / (M + 1 : ℚ) ≤ 1 - (M : ℚ) / (D : ℚ) - ((M : ℚ) - 1) / (B : ℚ) := by
          rw [hB_eq_M1]
          have hfrac : 1 - ((M : ℚ) - 1) / ((M : ℚ) + 1) = 2 * (1 / ((M : ℚ) + 1)) := by
            field_simp [ne_of_gt hM1_pos]; ring
          linarith [hMD_le, hfrac]
        have := mul_le_mul_of_nonneg_right hdiff (by positivity : (0 : ℚ) ≤ (B : ℚ) ^ pstar)
        calc
          1 / ((M : ℚ) + 1) * (B : ℚ) ^ pstar
              ≤ (1 - (M : ℚ) / (D : ℚ) - ((M : ℚ) - 1) / (B : ℚ)) * (B : ℚ) ^ pstar := this
          _ = (1 - (M : ℚ) / (D : ℚ)) * (B : ℚ) ^ pstar -
                ((M : ℚ) - 1) * ((B : ℚ) ^ pstar / (B : ℚ)) := by ring
      linarith
    refine ⟨fun hev => ?_, fun hodd => ?_⟩
    · have h := htail_bound 1 (Or.inl ⟨rfl, hev⟩)
      rw [one_mul] at h
      have h1 : (1 : ℚ) / (M + 1 : ℚ) ≤ (1 : ℚ) / (M + 1 : ℚ) * (B : ℚ) ^ pstar := by
        simpa using mul_le_mul_of_nonneg_left hB_pow_ge1 (by positivity : (0 : ℚ) ≤ 1 / (M + 1 : ℚ))
      exact h1.trans h
    · have h := htail_bound (-1) (Or.inr ⟨rfl, hodd⟩)
      have h1 : (1 : ℚ) / (M + 1 : ℚ) ≤ (1 : ℚ) / (M + 1 : ℚ) * (B : ℚ) ^ pstar := by
        simpa using mul_le_mul_of_nonneg_left hB_pow_ge1 (by positivity : (0 : ℚ) ≤ 1 / (M + 1 : ℚ))
      linarith
  have hstem_bounds := abs_le.mp hstem_abs
  have hcoef_nn : 0 ≤ γ ^ s * ((1 - γ) / (1 - γ ^ L)) :=
    mul_nonneg (pow_nonneg (le_of_lt hγ_pos) s)
      (div_nonneg (le_of_lt h1γ_pos) (le_of_lt (one_sub_gamma_pow_pos hM hL)))
  have hM_ne : (M : ℚ) ≠ 0 := ne_of_gt hM_pos
  have hM1_ne : (M : ℚ) + 1 ≠ 0 := by positivity
  refine ⟨fun hwin => ?_, fun hloss => ?_⟩
  · have hcs := hcyc_signed.1 (hmax_seq_iff.mp hwin)
    have hmul : (1 : ℚ) / (2 * M * (M + 1)) ≤
        γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
          ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) := by
      calc
        (1 : ℚ) / (2 * M * (M + 1)) = ((1 : ℚ) / (2 * M)) * ((1 : ℚ) / (M + 1 : ℚ)) := by
          field_simp [hM_ne, hM1_ne]
        _ ≤ γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
              ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) :=
          mul_le_mul hcoef_ge hcs (by positivity) hcoef_nn
    have hhalf : (1 : ℚ) / (2 * M * (M + 1)) - (1 : ℚ) / (4 * M * (M + 1)) =
        (1 : ℚ) / (4 * M * (M + 1)) := by field_simp [hM_ne, hM1_ne]; ring
    dsimp only [lassoVal]
    linarith [hstem_bounds.1, hmul, hhalf]
  · have hcs := hcyc_signed.2 (fun hev => hloss (hmax_seq_iff.mpr hev))
    have hmul : γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
        ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v)) ≤
        -((1 : ℚ) / (2 * M * (M + 1))) := by
      have hneg_cs : (1 : ℚ) / (M + 1 : ℚ) ≤
          -(∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v))) := by linarith
      have h1 := mul_le_mul hcoef_ge hneg_cs (by positivity) hcoef_nn
      have h2 : (1 : ℚ) / (2 * M) * ((1 : ℚ) / (M + 1 : ℚ)) =
          (1 : ℚ) / (2 * M * (M + 1)) := by field_simp [hM_ne, hM1_ne]
      linarith
    have hhalf : (1 : ℚ) / (4 * M * (M + 1)) - (1 : ℚ) / (2 * M * (M + 1)) =
        -((1 : ℚ) / (4 * M * (M + 1))) := by field_simp [hM_ne, hM1_ne]; ring
    dsimp only [lassoVal]
    linarith [hstem_bounds.2, hmul, hhalf]

/-- If `q * d = z` for positive `d : ℕ` and `z : ℤ`, then `q.den ≤ d`. -/
private theorem rat_den_le_of_mul_eq_int {q : ℚ} {d : ℕ} {z : ℤ} (hd : 0 < d)
    (h : q * (d : ℚ) = (z : ℚ)) : q.den ≤ d := by
  have hdvd : q.den ∣ d := by
    have hq_eq : (q.num : ℚ) * (d : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast (show q.den ≠ 0 from q.den_nz)
      have hnd := Rat.num_div_den q
      rw [← hnd] at h
      field_simp [hden0] at h
      exact h.trans (mul_comm _ _)
    have hint : q.num * (d : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hq_eq
    have hnat : q.num.natAbs * d = z.natAbs * q.den := by
      have habs := congrArg Int.natAbs hint
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
    have hdiv_prod : q.den ∣ q.num.natAbs * d := ⟨z.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdiv_prod
  exact Nat.le_of_dvd hd hdvd

/-- Polynomial numerator/denominator bit-size bound on `funcVal G σ v`. -/
private theorem funcVal_rat_bounds {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (hprio : ∀ u, G.prio u < 2 * M) (σ : Fin M → Fin M) (v : Fin M) :
    (funcVal G σ v).den ≤ (discDenom M) ^ (2 * M) ∧
    (funcVal G σ v).num.natAbs ≤ (discBase M) ^ (2 * M) * (discDenom M) ^ (2 * M) := by
  obtain ⟨s, L, hL, hsL, hcyc⟩ := exists_lasso σ v
  rw [funcVal_eq_lassoVal hM G σ v hL hcyc]
  set B : ℕ := discBase M
  set D : ℕ := discDenom M
  have hD32 : 32 ≤ D := discDenom_pos hM
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (show 0 < D by omega)
  have h1γ : 1 - discGamma M = 1 / (D : ℚ) := one_sub_discGamma hM
  set Q : ℕ := D ^ L - (D - 1) ^ L
  have hD1_lt : (D - 1) ^ L < D ^ L := Nat.pow_lt_pow_left (by omega) (by omega)
  have hQ_pos : 0 < Q := Nat.sub_pos_of_lt hD1_lt
  have hQ_le : Q ≤ D ^ L := Nat.sub_le _ _
  have hQ_cast : (Q : ℚ) = (D : ℚ) ^ L - ((D - 1 : ℕ) : ℚ) ^ L := by
    simp only [Q, Nat.cast_sub (le_of_lt hD1_lt), Nat.cast_pow]
  have hγ_def : discGamma M = ((D - 1 : ℕ) : ℚ) / (D : ℚ) := rfl
  have hw_def : ∀ p, discWeight M p = (-(B : ℚ)) ^ p := fun _ => rfl
  have h1γL : 1 - (discGamma M) ^ L = (Q : ℚ) / (D : ℚ) ^ L := by
    rw [hγ_def, div_pow]
    have hDL_ne : (D : ℚ) ^ L ≠ 0 := by positivity
    rw [hQ_cast]
    field_simp [hDL_ne]
  let denN : ℕ := D ^ s * Q
  have hdenN_pos : 0 < denN := Nat.mul_pos (Nat.pow_pos (by omega)) hQ_pos
  have hdenN_le : denN ≤ D ^ (2 * M) := by
    calc
      D ^ s * Q ≤ D ^ s * D ^ L := Nat.mul_le_mul_left _ hQ_le
      _ = D ^ (s + L) := (pow_add D s L).symm
      _ ≤ D ^ (2 * M) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul_int : ∃ z : ℤ, lassoVal G σ v s L * (denN : ℚ) = (z : ℚ) := by
    let numStem : ℤ :=
      (Q : ℤ) * ∑ k ∈ Finset.range s,
        ((D - 1 : ℕ) : ℤ) ^ k * (D : ℤ) ^ (s - 1 - k) * (-(B : ℤ)) ^ G.prio (σ^[k] v)
    let numCyc : ℤ :=
      ((D - 1 : ℕ) : ℤ) ^ s * ∑ r ∈ Finset.range L,
        ((D - 1 : ℕ) : ℤ) ^ r * (D : ℤ) ^ (L - 1 - r) * (-(B : ℤ)) ^ G.prio (σ^[s + r] v)
    refine ⟨numStem + numCyc, ?_⟩
    have hD_ne : (D : ℚ) ≠ 0 := ne_of_gt hD_pos
    have hQ_ne : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    have hstem_eq :
        (1 - discGamma M) *
          (∑ k ∈ Finset.range s, (discGamma M) ^ k * discWeight M (G.prio (σ^[k] v))) *
          (denN : ℚ) = (numStem : ℚ) := by
      rw [h1γ]
      simp only [numStem, denN, hγ_def, hw_def]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < s := Finset.mem_range.mp hk
      have hs_eq : (D : ℚ) ^ s = (D : ℚ) * (D : ℚ) ^ k * (D : ℚ) ^ (s - 1 - k) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [div_pow, hs_eq]
      field_simp [hD_ne]
    have hcyc_eq :
        (discGamma M) ^ s * ((1 - discGamma M) / (1 - (discGamma M) ^ L)) *
          (∑ r ∈ Finset.range L, (discGamma M) ^ r * discWeight M (G.prio (σ^[s + r] v))) *
          (denN : ℚ) = (numCyc : ℚ) := by
      rw [h1γ, h1γL]
      simp only [numCyc, denN, hγ_def, hw_def]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt : r < L := Finset.mem_range.mp hr
      have hL_eq : (D : ℚ) ^ L = (D : ℚ) * (D : ℚ) ^ r * (D : ℚ) ^ (L - 1 - r) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [div_pow, div_pow, hL_eq]
      field_simp [hD_ne, hQ_ne]
    simp only [lassoVal, add_mul, Int.cast_add, hstem_eq, hcyc_eq]
  obtain ⟨z, hz⟩ := hmul_int
  have hden_le : (lassoVal G σ v s L).den ≤ denN := rat_den_le_of_mul_eq_int hdenN_pos hz
  have hval_abs_le : |lassoVal G σ v s L| ≤ (B : ℚ) ^ (2 * M) := by
    have hγ_pos := discGamma_pos hM
    have hγ_lt1 := discGamma_lt_one hM
    set γ := discGamma M
    have hB_ge1 : 1 ≤ B := by simp only [B, discBase]; omega
    have hw_le : ∀ u : Fin M, |discWeight M (G.prio u)| ≤ (B : ℚ) ^ (2 * M) := fun u => by
      have hB_pos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
      simp only [hw_def, abs_pow, abs_neg, abs_of_pos hB_pos]
      exact pow_le_pow_right₀ (by exact_mod_cast hB_ge1) (Nat.le_of_lt (hprio u))
    have h1 : |(1 - γ) * ∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))| ≤
        (1 - γ ^ s) * (B : ℚ) ^ (2 * M) := by
      rw [abs_mul, abs_of_pos (by linarith)]
      calc
        (1 - γ) * |∑ k ∈ Finset.range s, γ ^ k * discWeight M (G.prio (σ^[k] v))|
            ≤ (1 - γ) * ∑ k ∈ Finset.range s, |γ ^ k * discWeight M (G.prio (σ^[k] v))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
        _ ≤ (1 - γ) * ∑ k ∈ Finset.range s, γ ^ k * (B : ℚ) ^ (2 * M) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by linarith)
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hγ_pos) k)]
          exact mul_le_mul_of_nonneg_left (hw_le _) (pow_nonneg (le_of_lt hγ_pos) k)
        _ = (1 - γ ^ s) * (B : ℚ) ^ (2 * M) := by
          rw [← Finset.sum_mul, ← mul_assoc, one_sub_mul_geom_sum]
    have h2 : |γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
          ∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v))| ≤
        γ ^ s * (B : ℚ) ^ (2 * M) := by
      have hc_nn : 0 ≤ γ ^ s * ((1 - γ) / (1 - γ ^ L)) :=
        mul_nonneg (pow_nonneg (le_of_lt hγ_pos) s)
          (div_nonneg (by linarith) (le_of_lt (one_sub_gamma_pow_pos hM hL)))
      rw [abs_mul, abs_of_nonneg hc_nn]
      calc
        γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
            |∑ r ∈ Finset.range L, γ ^ r * discWeight M (G.prio (σ^[s + r] v))|
            ≤ γ ^ s * ((1 - γ) / (1 - γ ^ L)) *
              ∑ r ∈ Finset.range L, γ ^ r * (B : ℚ) ^ (2 * M) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ => ?_)) hc_nn
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hγ_pos) r)]
          exact mul_le_mul_of_nonneg_left (hw_le _) (pow_nonneg (le_of_lt hγ_pos) r)
        _ = γ ^ s * (B : ℚ) ^ (2 * M) := by
          rw [← Finset.sum_mul]
          have hden_ne : 1 - γ ^ L ≠ 0 := ne_of_gt (one_sub_gamma_pow_pos hM hL)
          have h1L : (1 - γ) / (1 - γ ^ L) * ∑ r ∈ Finset.range L, γ ^ r = 1 := by
            rw [div_mul_eq_mul_div, one_sub_mul_geom_sum, div_self hden_ne]
          calc
            γ ^ s * ((1 - γ) / (1 - γ ^ L)) * ((∑ r ∈ Finset.range L, γ ^ r) * (B : ℚ) ^ (2 * M))
                = γ ^ s * ((1 - γ) / (1 - γ ^ L) * ∑ r ∈ Finset.range L, γ ^ r) *
                    (B : ℚ) ^ (2 * M) := by ring
            _ = γ ^ s * (B : ℚ) ^ (2 * M) := by rw [h1L, mul_one]
    dsimp only [lassoVal]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨hden_le.trans hdenN_le, ?_⟩
  have hnum_q : ((lassoVal G σ v s L).num.natAbs : ℚ) =
      |lassoVal G σ v s L| * ((lassoVal G σ v s L).den : ℚ) := by
    have hq := Rat.num_div_den (lassoVal G σ v s L)
    have hden_pos_q : (0 : ℚ) < ((lassoVal G σ v s L).den : ℚ) := by
      exact_mod_cast (lassoVal G σ v s L).pos
    have habs : |lassoVal G σ v s L| =
      |((lassoVal G σ v s L).num : ℚ)| / ((lassoVal G σ v s L).den : ℚ) := by
      conv_lhs => rw [← hq]
      rw [abs_div, abs_of_pos hden_pos_q]
    rw [habs, div_mul_cancel₀ _ (ne_of_gt hden_pos_q), ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast]
  have hnum_le_q : ((lassoVal G σ v s L).num.natAbs : ℚ) ≤
      ((B ^ (2 * M) * D ^ (2 * M) : ℕ) : ℚ) := by
    rw [hnum_q]
    push_cast
    exact mul_le_mul hval_abs_le (by exact_mod_cast (hden_le.trans hdenN_le))
      (by positivity) (by positivity)
  exact_mod_cast hnum_le_q

/-! ### Part 2: Unique Rational Bellman Fixed Point via Strategy Improvement -/

/-- Exact rational Bellman optimality condition for a total parity game `G` on `Fin M`:
for every vertex `v`, `x v = (1 - γ) * w(prio v) + γ * opt_{u ∈ G.adj v} x u`, where `opt` is
`max` at Player-0 vertices and `min` at Player-1 vertices. -/
@[expose] def IsBellmanFixedPoint {M : ℕ} (G : FinParityGame M) (x : Fin M → ℚ) : Prop :=
  ∀ v : Fin M,
    match G.owner v with
    | .zero =>
        (∀ u ∈ G.adj v, (1 - discGamma M) * discWeight M (G.prio v) + discGamma M * x u ≤ x v) ∧
        (∃ u ∈ G.adj v, (1 - discGamma M) * discWeight M (G.prio v) + discGamma M * x u = x v)
    | .one =>
        (∀ u ∈ G.adj v, x v ≤ (1 - discGamma M) * discWeight M (G.prio v) + discGamma M * x u) ∧
        (∃ u ∈ G.adj v, (1 - discGamma M) * discWeight M (G.prio v) + discGamma M * x u = x v)

/-- **Uniqueness of the rational Bellman fixed point** via `γ`-contraction. -/
theorem bellmanFixedPoint_unique {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    {x y : Fin M → ℚ} (hx : IsBellmanFixedPoint G x) (hy : IsBellmanFixedPoint G y) :
    x = y := by
  have hγ_nn : 0 ≤ discGamma M := le_of_lt (discGamma_pos hM)
  have hγ_lt1 : discGamma M < 1 := discGamma_lt_one hM
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v => |x v - y v|) hne
  have hbound : |x v₀ - y v₀| ≤ discGamma M * |x v₀ - y v₀| := by
    have hxv := hx v₀
    have hyv := hy v₀
    cases ho : G.owner v₀ with
    | zero =>
      rw [ho] at hxv hyv
      obtain ⟨ux, hux_mem, hux_eq⟩ := hxv.2
      obtain ⟨uy, huy_mem, huy_eq⟩ := hyv.2
      have h1 : x v₀ - y v₀ ≤ discGamma M * (x ux - y ux) := by
        have := hyv.1 ux hux_mem; linarith
      have h2 : y v₀ - x v₀ ≤ discGamma M * (y uy - x uy) := by
        have := hxv.1 uy huy_mem; linarith
      have hab1 : x v₀ - y v₀ ≤ discGamma M * |x v₀ - y v₀| :=
        h1.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv₀_max ux (Finset.mem_univ _)))
          hγ_nn)
      have hab2 : -(x v₀ - y v₀) ≤ discGamma M * |x v₀ - y v₀| := by
        have hyx : y uy - x uy ≤ |x v₀ - y v₀| := by
          have := hv₀_max uy (Finset.mem_univ _)
          rw [abs_sub_comm] at this
          exact (le_abs_self _).trans this
        linarith [mul_le_mul_of_nonneg_left hyx hγ_nn]
      exact abs_le.mpr ⟨by linarith, hab1⟩
    | one =>
      rw [ho] at hxv hyv
      obtain ⟨ux, hux_mem, hux_eq⟩ := hxv.2
      obtain ⟨uy, huy_mem, huy_eq⟩ := hyv.2
      have h1 : x v₀ - y v₀ ≤ discGamma M * (x uy - y uy) := by
        have := hxv.1 uy huy_mem; linarith
      have h2 : y v₀ - x v₀ ≤ discGamma M * (y ux - x ux) := by
        have := hyv.1 ux hux_mem; linarith
      have hab1 : x v₀ - y v₀ ≤ discGamma M * |x v₀ - y v₀| :=
        h1.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv₀_max uy (Finset.mem_univ _)))
          hγ_nn)
      have hab2 : -(x v₀ - y v₀) ≤ discGamma M * |x v₀ - y v₀| := by
        have hyx : y ux - x ux ≤ |x v₀ - y v₀| := by
          have := hv₀_max ux (Finset.mem_univ _)
          rw [abs_sub_comm] at this
          exact (le_abs_self _).trans this
        linarith [mul_le_mul_of_nonneg_left hyx hγ_nn]
      exact abs_le.mpr ⟨by linarith, hab1⟩
  have hzero : |x v₀ - y v₀| = 0 := by
    have hnn := abs_nonneg (x v₀ - y v₀)
    nlinarith
  funext v
  have hv := hv₀_max v (Finset.mem_univ _)
  rw [hzero] at hv
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hv)

/-- Helper: if `σ : Fin M → Fin M` follows a valid memoryless strategy `m` on all `p`-owned
vertices in a dead-end-free game `G`, then the orbit `k ↦ σ^[k] v` conforms to `m`. -/
private theorem isConformPlay_of_func {M : ℕ} (G : FinParityGame M) (htot : ∀ v, G.adj v ≠ [])
    (p : Player) (m : MemorylessStrategy (Fin M)) (v : Fin M)
    (hm : IsStrategyOn G.toParityGame.toGame.arena p m.toStrategy {v})
    (σ : Fin M → Fin M) (hstep : ∀ u, σ u ∈ G.adj u)
    (hmatch : ∀ u w, G.owner u = p → m u = some w → w ∈ G.adj u → σ u = w) :
    IsConformPlay G.toParityGame.toGame.arena p m.toStrategy
      (Play.infinite ⟨fun k => σ^[k] v⟩ fun k => by
        change σ^[k + 1] v ∈ G.adj (σ^[k] v)
        rw [Function.iterate_succ_apply']
        exact hstep (σ^[k] v)) := by
  let seq : ωSequence (Fin M) := ⟨fun k => σ^[k] v⟩
  have hseq_step : ∀ k, seq (k + 1) = σ (seq k) := fun k => Function.iterate_succ_apply' σ k v
  have hget : ∀ k i (hi : i < (seq.take k ++ [seq k]).length),
      (seq.take k ++ [seq k])[i]'hi = seq i := by
    intro k i hi
    have hlen : (seq.take k).length = k := ωSequence.length_take k seq
    by_cases hik : i < k
    · rw [List.getElem_append_left (by omega), take_getElem_eq]
    · have hie : i = k := by simp at hi; omega
      subst hie
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
  have hpref : ∀ k, IsConformPrefix G.toParityGame.toGame.arena p m.toStrategy {v}
      (seq.take k) (seq k) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, fun i hi => by simp at hi, fun i hi _ => by simp at hi⟩
    | succ r ihr =>
      have hr_conf : G.owner (seq r) = p → m (seq r) = some (seq (r + 1)) := fun hor => by
        have hnd : ¬ G.toParityGame.arena.IsDeadEnd (seq r) := fun hd =>
          absurd (List.exists_mem_of_ne_nil _ (htot (seq r))) (by push Not; exact hd)
        obtain ⟨w, hmw, hedw⟩ := hm (seq.take r) (seq r) ihr hor hnd
        change m (seq r) = some w at hmw
        change w ∈ G.adj (seq r) at hedw
        have hseq_r1 : seq (r + 1) = w := by
          rw [hseq_step r]; exact hmatch (seq r) w hor hmw hedw
        rw [hseq_r1]; exact hmw
      refine ⟨?_, ?_, ?_⟩
      · rw [hget (r + 1) 0 (by simp)]; rfl
      · intro i hi
        rw [hget (r + 1) i (by omega), hget (r + 1) (i + 1) hi]
        change seq (i + 1) ∈ G.adj (seq i)
        rw [hseq_step i]; exact hstep (seq i)
      · intro i hi hoi
        simp only [MemorylessStrategy.toStrategy_apply]
        rw [hget (r + 1) i (by omega)] at hoi ⊢
        rw [hget (r + 1) (i + 1) hi]
        have hi_le : i ≤ r := by simp [ωSequence.length_take] at hi; omega
        rcases lt_or_eq_of_le hi_le with hir | rfl
        · have hprev := ihr.2.2 i (by simp [ωSequence.length_take]; omega)
            (by rw [hget r i (by simp [ωSequence.length_take]; omega)]; exact hoi)
          simp only [MemorylessStrategy.toStrategy_apply] at hprev
          rw [hget r i (by simp [ωSequence.length_take]; omega),
            hget r (i + 1) (by simp [ωSequence.length_take]; omega)] at hprev
          exact hprev
        · exact hr_conf hoi
  intro k ho
  have hnd : ¬ G.toParityGame.arena.IsDeadEnd (seq k) := fun hd =>
    absurd (List.exists_mem_of_ne_nil _ (htot (seq k))) (by push Not; exact hd)
  obtain ⟨w, hmw, hedw⟩ := hm (seq.take k) (seq k) (hpref k) ho hnd
  change m (seq k) = some w at hmw
  change w ∈ G.adj (seq k) at hedw
  have hseq_k1 : seq (k + 1) = w := by
    rw [hseq_step k]; exact hmatch (seq k) w ho hmw hedw
  change m (seq k) = some (seq (k + 1))
  rw [hseq_k1]; exact hmw

/-- **Jurdziński (1998) Unique Rational Bellman Fixed Point Theorem**:
Every dead-end-free finite parity game `G` on `Fin M` (`1 ≤ M`) with compressed priorities `< 2 * M`
admits a unique rational Bellman fixed point `x* : Fin M → ℚ` such that:
1. `x* v > 0` iff Player 0 wins `G` from `v` (and `x* v < 0` iff Player 1 wins);
2. Every coordinate has denominator `≤ D ^ (2 * M)` and numerator
   `|num| ≤ B ^ (2 * M) * D ^ (2 * M)`. -/
theorem exists_unique_bellmanFixedPoint {M : ℕ} (hM : 1 ≤ M) (G : FinParityGame M)
    (htot : ∀ v, G.adj v ≠ []) (hprio : ∀ v, G.prio v < 2 * M) :
    ∃! x : Fin M → ℚ,
      IsBellmanFixedPoint G x ∧
      (∀ v, (0 < x v ↔ PlayerWinsOn G.toParityGame.toGame .zero {v}) ∧
        (x v < 0 ↔ ¬ PlayerWinsOn G.toParityGame.toGame .zero {v}) ∧
        (x v).den ≤ (discDenom M) ^ (2 * M) ∧
        (x v).num.natAbs ≤ (discBase M) ^ (2 * M) * (discDenom M) ^ (2 * M)) := by
  classical
  let Strat0 := { f : Fin M → Fin M // ∀ v, G.owner v = .zero → f v ∈ G.adj v }
  let Strat1 := { g : Fin M → Fin M // ∀ v, G.owner v = .one → g v ∈ G.adj v }
  have hne0 : Nonempty Strat0 :=
    ⟨⟨fun v => (List.exists_mem_of_ne_nil _ (htot v)).choose,
      fun v _ => (List.exists_mem_of_ne_nil _ (htot v)).choose_spec⟩⟩
  have hne1 : Nonempty Strat1 :=
    ⟨⟨fun v => (List.exists_mem_of_ne_nil _ (htot v)).choose,
      fun v _ => (List.exists_mem_of_ne_nil _ (htot v)).choose_spec⟩⟩
  let comb (f : Strat0) (g : Strat1) : Fin M → Fin M := fun v =>
    match G.owner v with | .zero => f.1 v | .one => g.1 v
  have hcomb_edge : ∀ f g v, comb f g v ∈ G.adj v := fun f g v => by
    dsimp only [comb]
    cases ho : G.owner v with
    | zero => exact f.2 v ho
    | one => exact g.2 v ho
  have hbest1 : ∀ f : Strat0, ∃ g : Strat1,
      ∀ v, G.owner v = .one →
        ∀ u ∈ G.adj v,
          funcVal G (comb f g) v ≤
            (1 - discGamma M) * discWeight M (G.prio v) +
            discGamma M * funcVal G (comb f g) u := by
    intro f
    have : Nonempty Strat1 := hne1
    obtain ⟨g, _, hg_min⟩ := Finset.exists_min_image (Finset.univ : Finset Strat1)
      (fun g => ∑ z : Fin M, funcVal G (comb f g) z) Finset.univ_nonempty
    refine ⟨g, fun v ho u hu => ?_⟩
    by_contra hlt
    push Not at hlt
    let g' : Strat1 := ⟨Function.update g.1 v u, fun z hz => by
      by_cases hzv : z = v
      · subst hzv; simp [Function.update_self, hu]
      · simp [Function.update_of_ne hzv, g.2 z hz]⟩
    have hstep_le : ∀ z,
        (1 - discGamma M) * discWeight M (G.prio z) +
          discGamma M * funcVal G (comb f g) (comb f g' z) ≤
        funcVal G (comb f g) z := by
      intro z
      by_cases hzv : z = v
      · subst hzv
        have hcg' : comb f g' z = u := by simp [comb, ho, g', Function.update_self]
        rw [hcg']; exact le_of_lt hlt
      · have hcg' : comb f g' z = comb f g z := by
          simp only [comb]
          cases G.owner z <;> simp [g', Function.update_of_ne hzv]
        rw [hcg', ← funcVal_eq_step hM G (comb f g) z]
    have hle_all := funcVal_le_of_step_le hM G (comb f g') (funcVal G (comb f g)) hstep_le
    have hlt_v : funcVal G (comb f g') v < funcVal G (comb f g) v := by
      rw [funcVal_eq_step hM G (comb f g') v]
      have hcg' : comb f g' v = u := by simp [comb, ho, g', Function.update_self]
      rw [hcg']
      have hmul := mul_le_mul_of_nonneg_left (hle_all u) (le_of_lt (discGamma_pos hM))
      linarith
    have hsum_lt : ∑ z : Fin M, funcVal G (comb f g') z <
        ∑ z : Fin M, funcVal G (comb f g) z :=
      Finset.sum_lt_sum (fun z _ => hle_all z) ⟨v, Finset.mem_univ v, hlt_v⟩
    exact not_lt_of_ge (hg_min g' (Finset.mem_univ _)) hsum_lt
  let br1 (f : Strat0) : Strat1 := (hbest1 f).choose
  have hbr1_spec (f : Strat0) := (hbest1 f).choose_spec
  have : Nonempty Strat0 := hne0
  obtain ⟨fstar, _, hfstar_max⟩ := Finset.exists_max_image (Finset.univ : Finset Strat0)
    (fun f => ∑ z : Fin M, funcVal G (comb f (br1 f)) z) Finset.univ_nonempty
  let gstar := br1 fstar
  let xstar : Fin M → ℚ := funcVal G (comb fstar gstar)
  have hx_bellman : IsBellmanFixedPoint G xstar := by
    intro v
    cases ho : G.owner v with
    | one =>
      refine ⟨hbr1_spec fstar v ho, gstar.1 v, gstar.2 v ho, ?_⟩
      have hcg : comb fstar gstar v = gstar.1 v := by simp [comb, ho]
      rw [← hcg, ← funcVal_eq_step hM G (comb fstar gstar) v]
    | zero =>
      refine ⟨fun u hu => ?_, fstar.1 v, fstar.2 v ho, ?_⟩
      · by_contra hlt
        push Not at hlt
        let f' : Strat0 := ⟨Function.update fstar.1 v u, fun z hz => by
          by_cases hzv : z = v
          · subst hzv; simp [Function.update_self, hu]
          · simp [Function.update_of_ne hzv, fstar.2 z hz]⟩
        have hstep_ge : ∀ z,
            xstar z ≤ (1 - discGamma M) * discWeight M (G.prio z) +
              discGamma M * xstar (comb f' (br1 f') z) := by
          intro z
          cases hoz : G.owner z with
          | one =>
            have hcz : comb f' (br1 f') z = (br1 f').1 z := by simp [comb, hoz]
            rw [hcz]
            exact hbr1_spec fstar z hoz ((br1 f').1 z) ((br1 f').2 z hoz)
          | zero =>
            by_cases hzv : z = v
            · subst hzv
              have hcz : comb f' (br1 f') z = u := by simp [comb, ho, f', Function.update_self]
              rw [hcz]; exact le_of_lt hlt
            · have hcz : comb f' (br1 f') z = comb fstar gstar z := by
                simp [comb, hoz, f', Function.update_of_ne hzv]
              rw [hcz]; exact le_of_eq (funcVal_eq_step hM G (comb fstar gstar) z)
        have hge_all := le_funcVal_of_le_step hM G (comb f' (br1 f')) xstar hstep_ge
        have hgt_v : xstar v < funcVal G (comb f' (br1 f')) v := by
          rw [funcVal_eq_step hM G (comb f' (br1 f')) v]
          have hcz : comb f' (br1 f') v = u := by simp [comb, ho, f', Function.update_self]
          rw [hcz]
          have hmul := mul_le_mul_of_nonneg_left (hge_all u) (le_of_lt (discGamma_pos hM))
          linarith
        have hsum_gt : ∑ z : Fin M, xstar z <
            ∑ z : Fin M, funcVal G (comb f' (br1 f')) z :=
          Finset.sum_lt_sum (fun z _ => hge_all z) ⟨v, Finset.mem_univ v, hgt_v⟩
        exact not_lt_of_ge (hfstar_max f' (Finset.mem_univ _)) hsum_gt
      · have hcf : comb fstar gstar v = fstar.1 v := by simp [comb, ho]
        rw [← hcf, ← funcVal_eq_step hM G (comb fstar gstar) v]
  have hx_le_fstar : ∀ (g : Strat1) (v : Fin M), xstar v ≤ funcVal G (comb fstar g) v := by
    intro g
    refine le_funcVal_of_le_step hM G (comb fstar g) xstar fun z => ?_
    have hbz := hx_bellman z
    cases ho : G.owner z with
    | zero =>
      have hcz : comb fstar g z = fstar.1 z := by simp [comb, ho]
      have hcg : comb fstar gstar z = fstar.1 z := by simp [comb, ho]
      rw [hcz, ← hcg]; exact le_of_eq (funcVal_eq_step hM G (comb fstar gstar) z)
    | one =>
      rw [ho] at hbz
      have hcz : comb fstar g z = g.1 z := by simp [comb, ho]
      rw [hcz]; exact hbz.1 (g.1 z) (g.2 z ho)
  have hx_ge_gstar : ∀ (f : Strat0) (v : Fin M), funcVal G (comb f gstar) v ≤ xstar v := by
    intro f
    refine funcVal_le_of_step_le hM G (comb f gstar) xstar fun z => ?_
    have hbz := hx_bellman z
    cases ho : G.owner z with
    | zero =>
      rw [ho] at hbz
      have hcz : comb f gstar z = f.1 z := by simp [comb, ho]
      rw [hcz]; exact hbz.1 (f.1 z) (f.2 z ho)
    | one =>
      have hcz : comb f gstar z = gstar.1 z := by simp [comb, ho]
      have hcg : comb fstar gstar z = gstar.1 z := by simp [comb, ho]
      rw [hcz, ← hcg]; exact le_of_eq (funcVal_eq_step hM G (comb fstar gstar) z).symm
  have hsign : ∀ v, (0 < xstar v ↔ PlayerWinsOn G.toParityGame.toGame .zero {v}) ∧
      (xstar v < 0 ↔ ¬ PlayerWinsOn G.toParityGame.toGame .zero {v}) := by
    intro v
    have hpos_imp : 0 < xstar v → PlayerWinsOn G.toParityGame.toGame .zero {v} := by
      intro hpos
      rcases parityGame_determined_vertex G.toParityGame G.prio_le_maxPrio v with h0 | h1
      · exact h0
      · exfalso
        obtain ⟨m₁, hm₁⟩ :=
          (playerWinsOn_iff_memoryless_of_bdd G.toParityGame G.prio_le_maxPrio .one v).mp h1
        let g : Strat1 := ⟨fun u => match m₁ u with
          | some w => if w ∈ G.adj u then w else (List.exists_mem_of_ne_nil _ (htot u)).choose
          | none => (List.exists_mem_of_ne_nil _ (htot u)).choose,
          fun u _ => by
            dsimp only
            cases m₁ u with
            | none => exact (List.exists_mem_of_ne_nil _ (htot u)).choose_spec
            | some w =>
              dsimp only
              split_ifs with h
              · exact h
              · exact (List.exists_mem_of_ne_nil _ (htot u)).choose_spec⟩
        let σ := comb fstar g
        have hconf1 := isConformPlay_of_func G htot .one m₁ v hm₁.1 σ (hcomb_edge fstar g)
          (fun u w ho hmw hedw => by simp [σ, comb, ho, g, hmw, hedw])
        have hloss : (⟨fun k => σ^[k] v⟩ : ωSequence (Fin M)) ∉ MaxParityWin G.prio :=
          hm₁.2 (Play.infinite ⟨fun k => σ^[k] v⟩ fun k => by
            change σ^[k + 1] v ∈ G.adj (σ^[k] v)
            rw [Function.iterate_succ_apply']
            exact hcomb_edge fstar g (σ^[k] v)) rfl hconf1
        have hneg := (funcVal_sign_separation hM G hprio σ v).2 hloss
        have hge := hx_le_fstar g v
        have hgap_pos : (0 : ℚ) < 1 / (4 * M * (M + 1)) := by positivity
        linarith
    have hneg_imp : xstar v < 0 → ¬ PlayerWinsOn G.toParityGame.toGame .zero {v} := by
      intro hneg h0
      obtain ⟨m₀, hm₀⟩ :=
        (playerWinsOn_iff_memoryless_of_bdd G.toParityGame G.prio_le_maxPrio .zero v).mp h0
      let f : Strat0 := ⟨fun u => match m₀ u with
        | some w => if w ∈ G.adj u then w else (List.exists_mem_of_ne_nil _ (htot u)).choose
        | none => (List.exists_mem_of_ne_nil _ (htot u)).choose,
        fun u _ => by
          dsimp only
          cases m₀ u with
          | none => exact (List.exists_mem_of_ne_nil _ (htot u)).choose_spec
          | some w =>
            dsimp only
            split_ifs with h
            · exact h
            · exact (List.exists_mem_of_ne_nil _ (htot u)).choose_spec⟩
      let σ := comb f gstar
      have hconf0 := isConformPlay_of_func G htot .zero m₀ v hm₀.1 σ (hcomb_edge f gstar)
        (fun u w ho hmw hedw => by simp [σ, comb, ho, f, hmw, hedw])
      have hwin : (⟨fun k => σ^[k] v⟩ : ωSequence (Fin M)) ∈ MaxParityWin G.prio :=
        hm₀.2 (Play.infinite ⟨fun k => σ^[k] v⟩ fun k => by
          change σ^[k + 1] v ∈ G.adj (σ^[k] v)
          rw [Function.iterate_succ_apply']
          exact hcomb_edge f gstar (σ^[k] v)) rfl hconf0
      have hpos := (funcVal_sign_separation hM G hprio σ v).1 hwin
      have hle := hx_ge_gstar f v
      have hgap_pos : (0 : ℚ) < 1 / (4 * M * (M + 1)) := by positivity
      linarith
    have hne0 : xstar v ≠ 0 := by
      have hgap_pos : (0 : ℚ) < 1 / (4 * M * (M + 1)) := by positivity
      by_cases hw : (⟨fun k => (comb fstar gstar)^[k] v⟩ : ωSequence (Fin M)) ∈ MaxParityWin G.prio
      · linarith [(funcVal_sign_separation hM G hprio (comb fstar gstar) v).1 hw]
      · linarith [(funcVal_sign_separation hM G hprio (comb fstar gstar) v).2 hw]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact ⟨⟨fun hp => absurd hp (not_lt_of_gt hlt), fun h0 => absurd h0 (hneg_imp hlt)⟩,
        ⟨fun _ => hneg_imp hlt, fun _ => hlt⟩⟩
    · exact ⟨⟨fun _ => hpos_imp hgt, fun _ => hgt⟩,
        ⟨fun hn => absurd hn (not_lt_of_gt hgt), fun hn0 => absurd (hpos_imp hgt) hn0⟩⟩
  refine ⟨xstar, ⟨hx_bellman, fun v => ?_⟩, fun y ⟨hy_bellman, _⟩ =>
    bellmanFixedPoint_unique hM G hy_bellman hx_bellman⟩
  have hb := funcVal_rat_bounds hM G hprio (comb fstar gstar) v
  exact ⟨(hsign v).1, (hsign v).2, hb.1, hb.2⟩

end Papers.arxiv_1602_00912
