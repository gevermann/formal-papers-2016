module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös and Thomas Watson, "Communication
   Complexity of Set-Disjointness for All Probabilities", toc-v012a009, DOI:
   https://doi.org/10.4086/toc.2016.v012a009. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Papers.toc_v012a009.Defs
public import Papers.toc_v012a009.USBPLowerBound
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Formulations for Maximum-Clique via Entrywise Powers of `ε`-UDISJ Matrices

This module formalizes Section 5 of *Communication Complexity of Set-Disjointness for All
Probabilities* by Mika Göös and Thomas Watson (`toc-v012a009`, DOI:
`10.4086/toc.2016.v012a009`):

1. **Submultiplicativity of nonnegative rank under entrywise powers** (`nonnegRank_hadamardPow_le`):
   for every matrix `M` over an ordered commutative semiring and every `k : ℕ`,
   `rank_+(M^{(k)}) ≤ rank_+(M)^k`.
2. **Section 5 Bootstrapping Theorem** (`nonnegRank_epsUDISJ_bootstrap`): any `2^{Ω(n)}` lower
   bound on the nonnegative rank of `c`-UDISJ matrices (`c ≥ 1/2`) bootstraps via entrywise
   `⌈1 / ε⌉`-th powers to `rank_+(M) ≥ 2^{Ω(ε n)}` for all `ε`-UDISJ matrices.
3. **Unconditional `2^{Ω(ε n)}` lower bound** (`nonnegRank_epsUDISJ_lower`): converting a
   nonnegative factorization of size `r` into a private-coin `UDISJ_n` protocol of depth
   `⌈log₂ r⌉ + 2` and invoking the unique-intersection USBP lower bound (`usbp_udisj_lower`,
   Section 4) yields `rank_+(M) ≥ 2^{ε n / 45000 - 1}` unconditionally under standard Lean axioms.
4. **Non-degenerate joint non-vacuity witnesses** on `n ≥ 2` for `IsEpsUDISJMatrix`, `IsBalanced`,
   `IsBiasedRect`, `PubSolvesGap`, and `PrivSolvesGap`.

## Main results

* `Papers.toc_v012a009.nonnegRank_hadamardPow_le`:
  `(hadamardPow M k).nonnegRank ≤ M.nonnegRank ^ k`.
* `Papers.toc_v012a009.isEpsUDISJMatrix_hadamardPow`: entrywise powers boost `ε` to
  `1 - (1 - ε) ^ k`.
* `Papers.toc_v012a009.nonnegRank_epsUDISJ_bootstrap`: bootstrapping from constant-gap to
  `ε`-UDISJ matrices.
* `Papers.toc_v012a009.nonnegRank_epsUDISJ_lower`: unconditional `2^{Ω(ε n)}` lower bound.
-/

public section

namespace Papers.toc_v012a009

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Entrywise powers and submultiplicativity of nonnegative rank -/

section HadamardPower

variable {R m n : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- A nonnegative factorization of `M` of width `ρ` lifts to a nonnegative factorization of the
entrywise `k`-th power `hadamardPow M k` of width `Fin k → ρ`. -/
theorem HasNonnegFactorization.hadamardPow {M : Matrix m n R} {ρ : Type*} [Fintype ρ]
    (h : M.HasNonnegFactorization ρ) (k : ℕ) :
    (hadamardPow M k).HasNonnegFactorization (Fin k → ρ) := by
  classical
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  refine ⟨Matrix.of fun i f => ∏ l : Fin k, U i (f l),
    Matrix.of fun f j => ∏ l : Fin k, V (f l) j,
    fun i f => by simp only [Matrix.of_apply]; exact Finset.prod_nonneg fun l _ => hU i (f l),
    fun f j => by simp only [Matrix.of_apply]; exact Finset.prod_nonneg fun l _ => hV (f l) j, ?_⟩
  ext i j
  rw [Matrix.mul_apply, hadamardPow_apply, ← hUV, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  calc ∑ f : Fin k → ρ, (∏ l : Fin k, U i (f l)) * ∏ l : Fin k, V (f l) j
      = ∑ f : Fin k → ρ, ∏ l : Fin k, (U i (f l) * V (f l) j) :=
        Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
    _ = ∏ _l : Fin k, ∑ t : ρ, U i t * V t j := (Fintype.prod_sum fun _ t => U i t * V t j).symm
    _ = (∑ t : ρ, U i t * V t j) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Section 5 elementary fact**: `rank_+(M^{(k)}) ≤ rank_+(M)^k` for every matrix `M` over an
ordered commutative semiring and every `k : ℕ`. -/
theorem nonnegRank_hadamardPow_le (M : Matrix m n R) (k : ℕ) :
    (hadamardPow M k).nonnegRank ≤ M.nonnegRank ^ k := by
  cases h : M.nonnegRank using ENat.recTopCoe with
  | top =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero]
      have h1 : (hadamardPow M 0).HasNonnegFactorization (Fin 1) := by
        refine ⟨Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1,
          fun _ _ => zero_le_one, fun _ _ => zero_le_one, ?_⟩
        ext i j
        simp [Matrix.mul_apply, hadamardPow]
      simpa using h1.nonnegRank_le
    · rw [ENat.top_pow hk.ne']
      exact le_top
  | coe r =>
    have hfac : M.HasNonnegFactorization (Fin r) := Matrix.nonnegRank_le_iff.mp h.le
    have hpow := (HasNonnegFactorization.hadamardPow hfac k).nonnegRank_le
    simpa [Fintype.card_fun, Fintype.card_fin] using hpow

end HadamardPower

/-! ### `ε`-UDISJ matrices under entrywise powering and Section 5 bootstrapping -/

/-- Entrywise `k`-th powering transforms an `ε`-UDISJ matrix into a `(1 - (1 - ε)^k)`-UDISJ
matrix (Section 5). -/
theorem isEpsUDISJMatrix_hadamardPow {n : ℕ} {ε : ℝ}
    {M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ}
    (hM : IsEpsUDISJMatrix n ε M) (k : ℕ) :
    IsEpsUDISJMatrix n (1 - (1 - ε) ^ k) (hadamardPow M k) := by
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, fun x y => ?_⟩
  · rw [hadamardPow_apply, hM.1 x y hxy, one_pow]
  · rw [hadamardPow_apply, hM.2.1 x y hxy]; ring
  · rw [hadamardPow_apply]; exact pow_nonneg (hM.2.2 x y) k

/-- For `0 < ε ≤ 1` and `k = ⌈1 / ε⌉₊`, `(1 - ε) ^ k ≤ 1 / 2`. -/
private theorem one_sub_pow_ceil_inv_le_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 - ε) ^ ⌈1 / ε⌉₊ ≤ 1 / 2 := by
  set k := ⌈1 / ε⌉₊
  have h1e : 0 ≤ 1 - ε := by linarith
  have hk_ge : 1 / ε ≤ (k : ℝ) := Nat.le_ceil _
  have hεk : 1 ≤ ε * (k : ℝ) := by
    rwa [div_le_iff₀ hε0, mul_comm] at hk_ge
  have hexp1 : 1 - ε ≤ Real.exp (-ε) := by
    linarith [Real.add_one_le_exp (-ε)]
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (1 - ε) ^ k ≤ (Real.exp (-ε)) ^ k := pow_le_pow_left₀ h1e hexp1 k
    _ = Real.exp (-(ε * k)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos hexp2

/-- **Section 5 Bootstrapping Theorem**: if every `c`-UDISJ matrix with `c ≥ 1 / 2` has nonnegative
rank at least `2 ^ (C * n)`, then every `ε`-UDISJ matrix (`0 < ε ≤ 1`) has nonnegative rank at
least `2 ^ (C * ε * n / 2)`. -/
theorem nonnegRank_epsUDISJ_bootstrap {n : ℕ} {C ε : ℝ} (hC : 0 ≤ C)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ} (hM : IsEpsUDISJMatrix n ε M)
    (hbase : ∀ (c : ℝ) (N : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ),
      1 / 2 ≤ c → IsEpsUDISJMatrix n c N → (2 : ℝ) ^ (C * (n : ℝ)) ≤ (N.nonnegRank.toNat : ℝ)) :
    (2 : ℝ) ^ (C * ε * (n : ℝ) / 2) ≤ (M.nonnegRank.toNat : ℝ) := by
  set k := ⌈1 / ε⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hk_le : (k : ℝ) ≤ 2 / ε := by
    have h1 : (k : ℝ) ≤ 1 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
    linarith [show 1 / ε + 1 / ε = 2 / ε by ring]
  have hc_ge : 1 / 2 ≤ 1 - (1 - ε) ^ k := by
    linarith [one_sub_pow_ceil_inv_le_half hε0 hε1]
  have hMk : IsEpsUDISJMatrix n (1 - (1 - ε) ^ k) (hadamardPow M k) :=
    isEpsUDISJMatrix_hadamardPow hM k
  have hbase_k := hbase (1 - (1 - ε) ^ k) (hadamardPow M k) hc_ge hMk
  have hM_ne_top : M.nonnegRank ≠ ⊤ := Matrix.nonnegRank_ne_top_iff.mpr hM.2.2
  have hMk_ne_top : (hadamardPow M k).nonnegRank ≠ ⊤ :=
    Matrix.nonnegRank_ne_top_iff.mpr hMk.2.2
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hM_ne_top
  obtain ⟨rk, hrk⟩ := ENat.ne_top_iff_exists.mp hMk_ne_top
  have hrk_le : rk ≤ r ^ k := by
    have hpow := nonnegRank_hadamardPow_le M k
    rw [← hr, ← hrk] at hpow
    exact_mod_cast hpow
  rw [← hr, ENat.toNat_natCast]
  rw [← hrk, ENat.toNat_natCast] at hbase_k
  have hrkR : (rk : ℝ) ≤ (r : ℝ) ^ k := by exact_mod_cast hrk_le
  have h2_le : (2 : ℝ) ^ (C * (n : ℝ)) ≤ (r : ℝ) ^ k := hbase_k.trans hrkR
  have hpow_rpow :
      ((2 : ℝ) ^ (C * (n : ℝ))) ^ ((1 : ℝ) / k) ≤ ((r : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using h2_le) (by positivity)
  rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul (Nat.cast_nonneg r),
    mul_one_div_cancel hkR_pos.ne', Real.rpow_one] at hpow_rpow
  refine le_trans ?_ hpow_rpow
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [mul_one_div, le_div_iff₀ hkR_pos]
  have hmul : C * ε * (n : ℝ) / 2 * k ≤ C * ε * (n : ℝ) / 2 * (2 / ε) :=
    mul_le_mul_of_nonneg_left hk_le (by positivity)
  have hsimp : C * ε * (n : ℝ) / 2 * (2 / ε) = C * (n : ℝ) := by
    field_simp [hε0.ne']
  linarith

/-! ### Unconditional `2^{Ω(ε n)}` lower bound via nonnegative-rank-to-USBP reduction -/

/-- Auxiliary: nonnegative-factorization-to-private-coin reduction for `c`-UDISJ matrices with
`3 / 4 ≤ c` (so disjoint entries equal `1` and uniquely intersecting entries are `≤ 1 / 4`). -/
theorem exists_privSolvesUDISJ_of_nonnegFactorization {n r : ℕ} {c : ℝ}
    {M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ}
    (hc : 3 / 4 ≤ c) (hM : IsEpsUDISJMatrix n c M) (hfac : M.HasNonnegFactorization (Fin r)) :
    ∃ (a b : ℕ) (P : PrivateCoin a b (BitString n) (BitString n) Bool) (α : ℝ),
      0 < α ∧ PrivSolvesUDISJ P α (α / 2) ∧ P.depth ≤ Nat.clog 2 r + 2 := by
  classical
  obtain ⟨U, V, hU, hV, hUV⟩ := hfac
  -- `r ≥ 1` because `M ∅ ∅ = 1`.
  have hM00 : M ∅ ∅ = 1 := hM.1 ∅ ∅ (Finset.disjoint_empty_left ∅)
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    have h0 : M ∅ ∅ = 0 := by rw [← hUV, Matrix.mul_apply]; simp
    linarith
  let toSet : BitString n → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i = true
  have hcard_inter (x y : BitString n) :
      (toSet x ∩ toSet y).card =
        (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card := by
    congr 1; ext i; simp [toSet]
  have hdisj_iff (x y : BitString n) :
      Disjoint (toSet x) (toSet y) ↔
        (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, hcard_inter]
  -- Row-sum bound `S_A` on `U` and entry bound `S_B` on `V`.
  let rowSum (x : Finset (Fin n)) : ℝ := ∑ t : Fin r, U x t
  let S_A : ℝ := (Finset.univ.image rowSum).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  let S_B : ℝ := (Finset.univ.image fun ty : Fin r × Finset (Fin n) => V ty.1 ty.2).max'
    (Finset.image_nonempty.mpr ⟨(⟨0, hr_pos⟩, ∅), Finset.mem_univ _⟩)
  have hrow_le (x : Finset (Fin n)) : rowSum x ≤ S_A :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem rowSum (Finset.mem_univ x))
  have hV_le (t : Fin r) (y : Finset (Fin n)) : V t y ≤ S_B :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun ty : Fin r × Finset (Fin n) => V ty.1 ty.2)
      (Finset.mem_univ (t, y)))
  have hSA_nn : 0 ≤ S_A :=
    (Finset.sum_nonneg fun t _ => hU ∅ t).trans (hrow_le ∅)
  have hSB_nn : 0 ≤ S_B :=
    (hV ⟨0, hr_pos⟩ ∅).trans (hV_le ⟨0, hr_pos⟩ ∅)
  have hM00_le : 1 ≤ S_A * S_B := by
    rw [← hM00, ← hUV, Matrix.mul_apply]
    calc ∑ t : Fin r, U ∅ t * V t ∅
        ≤ ∑ t : Fin r, U ∅ t * S_B :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hV_le t ∅) (hU ∅ t)
      _ = rowSum ∅ * S_B := (Finset.sum_mul _ _ _).symm
      _ ≤ S_A * S_B := mul_le_mul_of_nonneg_right (hrow_le ∅) hSB_nn
  have hSA_pos : 0 < S_A := by
    by_contra hle; have h0 : S_A = 0 := le_antisymm (not_lt.mp hle) hSA_nn; nlinarith
  have hSB_pos : 0 < S_B := by
    by_contra hle; have h0 : S_B = 0 := le_antisymm (not_lt.mp hle) hSB_nn; nlinarith
  let α₀ : ℝ := 1 / (S_A * S_B)
  have hα₀_pos : 0 < α₀ := by positivity
  let p (x : BitString n) (t : Fin r) : ℝ := U (toSet x) t / S_A
  let q (t : Fin r) (y : BitString n) : ℝ := V t (toSet y) / S_B
  have hp_nn (x : BitString n) (t : Fin r) : 0 ≤ p x t := div_nonneg (hU _ t) hSA_pos.le
  have hq_nn (t : Fin r) (y : BitString n) : 0 ≤ q t y := div_nonneg (hV t _) hSB_pos.le
  have hq_le1 (t : Fin r) (y : BitString n) : q t y ≤ 1 :=
    (div_le_one hSB_pos).mpr (hV_le t _)
  have hp_sum (x : BitString n) : ∑ t : Fin r, p x t ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hSA_pos]
    exact hrow_le (toSet x)
  have hpq_eq (x y : BitString n) : ∑ t : Fin r, p x t * q t y = M (toSet x) (toSet y) * α₀ := by
    rw [← hUV, Matrix.mul_apply]
    simp only [p, q, α₀, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp [hSA_pos.ne', hSB_pos.ne']
  -- Choose coin lengths `a, b` so discretization error is `≤ α₀ / 4`.
  set mA := ⌈8 * (r : ℝ) / α₀⌉₊
  set mB := ⌈8 / α₀⌉₊
  set a := Nat.clog 2 mA
  set b := Nat.clog 2 mB
  have ha_pow : (mA : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.le_pow_clog one_lt_two mA
  have hb_pow : (mB : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast Nat.le_pow_clog one_lt_two mB
  have ha_ge : 8 * (r : ℝ) / α₀ ≤ (2 : ℝ) ^ a := (Nat.le_ceil _).trans ha_pow
  have hb_ge : 8 / α₀ ≤ (2 : ℝ) ^ b := (Nat.le_ceil _).trans hb_pow
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have herr_a : (r : ℝ) / (2 : ℝ) ^ a ≤ α₀ / 8 := by
    rw [div_le_iff₀ h2a_pos]
    have h := (div_le_iff₀ hα₀_pos).mp ha_ge
    linarith
  have herr_b : (1 : ℝ) / (2 : ℝ) ^ b ≤ α₀ / 8 := by
    rw [div_le_iff₀ h2b_pos]
    have h := (div_le_iff₀ hα₀_pos).mp hb_ge
    linarith
  -- Discretize `p x t` and `q t y` into integer coin counts.
  let cnt (x : BitString n) (t : Fin r) : ℕ := ⌊p x t * (2 : ℝ) ^ a⌋₊
  let bcnt (t : Fin r) (y : BitString n) : ℕ := ⌊q t y * (2 : ℝ) ^ b⌋₊
  let pref (x : BitString n) (t : Fin r) : ℕ := ∑ s : Fin r with s < t, cnt x s
  have hcnt_sum (x : BitString n) : ∑ t : Fin r, cnt x t ≤ 2 ^ a := by
    have hR : (∑ t : Fin r, (cnt x t : ℝ)) ≤ (2 : ℝ) ^ a :=
      calc ∑ t : Fin r, (cnt x t : ℝ)
          ≤ ∑ t : Fin r, p x t * (2 : ℝ) ^ a :=
            Finset.sum_le_sum fun t _ => Nat.floor_le (mul_nonneg (hp_nn x t) h2a_pos.le)
        _ = (∑ t : Fin r, p x t) * (2 : ℝ) ^ a := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 : ℝ) ^ a := mul_le_mul_of_nonneg_right (hp_sum x) h2a_pos.le
        _ = (2 : ℝ) ^ a := one_mul _
    exact_mod_cast
      (by simpa [Nat.cast_sum] using hR : ((∑ t : Fin r, cnt x t : ℕ) : ℝ) ≤ (2 : ℝ) ^ a)
  have hbcnt_le (t : Fin r) (y : BitString n) : bcnt t y ≤ 2 ^ b := by
    have hR : (bcnt t y : ℝ) ≤ (2 : ℝ) ^ b :=
      (Nat.floor_le (mul_nonneg (hq_nn t y) h2b_pos.le)).trans
        ((mul_le_mul_of_nonneg_right (hq_le1 t y) h2b_pos.le).trans_eq (one_mul _))
    exact_mod_cast hR
  have hpref_mono (x : BitString n) {t₁ t₂ : Fin r} (hlt : t₁ < t₂) :
      pref x t₁ + cnt x t₁ ≤ pref x t₂ := by
    have hsub : insert t₁ (Finset.univ.filter fun s : Fin r => s < t₁) ⊆
        Finset.univ.filter fun s : Fin r => s < t₂ := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rcases hs with rfl | hs
      · exact hlt
      · exact lt_trans hs hlt
    have hnotmem : t₁ ∉ Finset.univ.filter fun s : Fin r => s < t₁ := by simp
    have hsum := Finset.sum_le_sum_of_subset hsub (f := cnt x)
    rw [Finset.sum_insert hnotmem] at hsum
    dsimp only [pref]
    omega
  have hpref_add_le (x : BitString n) (t : Fin r) : pref x t + cnt x t ≤ 2 ^ a := by
    have hsub : insert t (Finset.univ.filter fun s : Fin r => s < t) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnotmem : t ∉ Finset.univ.filter fun s : Fin r => s < t := by simp
    have hsum := Finset.sum_le_sum_of_subset hsub (f := cnt x)
    rw [Finset.sum_insert hnotmem] at hsum
    have := hcnt_sum x
    dsimp only [pref]
    omega
  -- Enumerate Alice's and Bob's coin strings and encode `Fin r` into `BitString (Nat.clog 2 r)`.
  let eA : BitString a ≃ Fin (2 ^ a) := Fintype.equivFinOfCardEq BitString.card
  let eB : BitString b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq BitString.card
  let cBits := Nat.clog 2 r
  have hr_le_pow : r ≤ 2 ^ cBits := Nat.le_pow_clog one_lt_two r
  let eMsg : BitString cBits ≃ Fin (2 ^ cBits) := Fintype.equivFinOfCardEq BitString.card
  let encodeT : Fin r → BitString cBits := fun t => eMsg.symm (Fin.castLE hr_le_pow t)
  let decodeT : BitString cBits → Fin r := fun m =>
    if h : (eMsg m).val < r then ⟨(eMsg m).val, h⟩ else ⟨0, hr_pos⟩
  have hdec_enc (t : Fin r) : decodeT (encodeT t) = t := by
    simp [decodeT, encodeT, t.isLt]
  -- Alice's bucket function on `(x, w_A)`.
  let bucket (x : BitString n) (w : BitString a) : Option (Fin r) :=
    if h : ∃ t : Fin r, pref x t ≤ (eA w).val ∧ (eA w).val < pref x t + cnt x t then
      some (Classical.choose h)
    else none
  have hbucket_iff (x : BitString n) (w : BitString a) (t : Fin r) :
      bucket x w = some t ↔ pref x t ≤ (eA w).val ∧ (eA w).val < pref x t + cnt x t := by
    constructor
    · intro hb
      by_cases hex : ∃ t' : Fin r, pref x t' ≤ (eA w).val ∧ (eA w).val < pref x t' + cnt x t'
      · simp only [bucket, hex, ↓reduceDIte] at hb
        have heq : Classical.choose hex = t := Option.some.inj hb
        rw [← heq]
        exact Classical.choose_spec hex
      · simp only [bucket, hex, ↓reduceDIte] at hb
        cases hb
    · intro hrange
      have hex : ∃ t' : Fin r, pref x t' ≤ (eA w).val ∧ (eA w).val < pref x t' + cnt x t' :=
        ⟨t, hrange⟩
      simp only [bucket, hex, ↓reduceDIte]
      congr 1
      have hspec := Classical.choose_spec hex
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hpref_mono x hlt; omega
      · have := hpref_mono x hgt; omega
  -- Construct the private-coin protocol `P` of depth `≤ cBits + 2`.
  let P : PrivateCoin a b (BitString n) (BitString n) Bool :=
    Protocol.alice
      (fun xw => (bucket xw.1 xw.2).isSome)
      (Protocol.output false)
      (Protocol.aliceSend cBits
        (fun xw => encodeT ((bucket xw.1 xw.2).getD ⟨0, hr_pos⟩))
        (fun m =>
          Protocol.bob
            (fun yw => decide ((eB yw.2).val < bcnt (decodeT m) yw.1))
            (Protocol.output false)
            (Protocol.output true)))
  have hP_depth : P.depth ≤ cBits + 2 := by
    simp only [P, Protocol.depth_alice, Protocol.depth_output, Nat.zero_max]
    have hsend : (Protocol.aliceSend cBits
        (fun xw : BitString n × BitString a => encodeT ((bucket xw.1 xw.2).getD ⟨0, hr_pos⟩))
        (fun m => Protocol.bob
          (fun yw : BitString n × BitString b => decide ((eB yw.2).val < bcnt (decodeT m) yw.1))
          (Protocol.output false) (Protocol.output true))).depth ≤ cBits + 1 :=
      Protocol.depth_aliceSend_le fun _ => by simp
    omega
  -- Exact acceptance probability of `P`.
  have hP_prob (x y : BitString n) :
      privAcceptProb P x y =
        ∑ t : Fin r, ((cnt x t : ℝ) / (2 : ℝ) ^ a) * ((bcnt t y : ℝ) / (2 : ℝ) ^ b) := by
    rw [privAcceptProb_eq_card]
    have hrun (rA : BitString a) (rB : BitString b) :
        P.run (x, rA) (y, rB) = true ↔
          ∃ t : Fin r, bucket x rA = some t ∧ (eB rB).val < bcnt t y := by
      cases hb : bucket x rA with
      | none => simp [P, hb]
      | some t =>
        simp [P, hb, Protocol.run_aliceSend, hdec_enc]
    have hcard_tot : (Finset.univ.filter fun rw : BitString a × BitString b =>
          P.run (x, rw.1) (y, rw.2) = true).card =
        ∑ t : Fin r, cnt x t * bcnt t y := by
      have hdisj_biUnion : (Finset.univ.filter fun rw : BitString a × BitString b =>
            P.run (x, rw.1) (y, rw.2) = true) =
          Finset.univ.biUnion fun t : Fin r =>
            (Finset.univ.filter fun rA : BitString a => bucket x rA = some t) ×ˢ
            (Finset.univ.filter fun rB : BitString b => (eB rB).val < bcnt t y) := by
        ext ⟨rA, rB⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, hrun]
      rw [hdisj_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.card_product]
        congr 1
        · -- `#{rA | bucket x rA = some t} = cnt x t`.
          have h1 : (Finset.univ.filter fun rA : BitString a => bucket x rA = some t).card =
              (Finset.univ.filter fun j : Fin (2 ^ a) =>
                pref x t ≤ j.val ∧ j.val < pref x t + cnt x t).card := by
            refine Finset.card_bij (fun rA _ => eA rA) ?_ ?_ ?_
            · intro rA hrA
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrA ⊢
              exact (hbucket_iff x rA t).mp hrA
            · intro r₁ _ r₂ _ h; exact eA.injective h
            · intro j hj
              refine ⟨eA.symm j, ?_, eA.apply_symm_apply j⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact (hbucket_iff x (eA.symm j) t).mpr (by simpa using hj)
          rw [h1]
          have h2 : (Finset.univ.filter fun j : Fin (2 ^ a) =>
                pref x t ≤ j.val ∧ j.val < pref x t + cnt x t).card =
              (Finset.Ico (pref x t) (pref x t + cnt x t)).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢
              exact hj
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro m hm
              simp only [Finset.mem_Ico] at hm
              have hm_lt : m < 2 ^ a := lt_of_lt_of_le hm.2 (hpref_add_le x t)
              refine ⟨⟨m, hm_lt⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hm
          rw [h2, Nat.card_Ico]
          omega
        · -- `#{rB | (eB rB).val < bcnt t y} = bcnt t y`.
          have h1 : (Finset.univ.filter fun rB : BitString b => (eB rB).val < bcnt t y).card =
              (Finset.univ.filter fun j : Fin (2 ^ b) => j.val < bcnt t y).card := by
            refine Finset.card_bij (fun rB _ => eB rB) ?_ ?_ ?_
            · intro rB hrB; simpa using hrB
            · intro r₁ _ r₂ _ h; exact eB.injective h
            · intro j hj
              refine ⟨eB.symm j, ?_, eB.apply_symm_apply j⟩
              simpa using hj
          rw [h1]
          have h2 : (Finset.univ.filter fun j : Fin (2 ^ b) => j.val < bcnt t y).card =
              (Finset.range (bcnt t y)).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; simpa [Finset.mem_range] using hj
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro m hm
              simp only [Finset.mem_range] at hm
              have hm_lt : m < 2 ^ b := lt_of_lt_of_le hm (hbcnt_le t y)
              exact ⟨⟨m, hm_lt⟩, by simpa using hm, rfl⟩
          rw [h2, Finset.card_range]
      · intro t₁ _ t₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro ⟨rA, rB⟩ h₁ h₂
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (Option.some.inj (h₁.1.symm.trans h₂.1))
    rw [hcard_tot, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_mul, mul_div_mul_comm]
  -- Verify `(3/4 * α₀, 3/8 * α₀)` correctness on `UDISJ_n`.
  refine ⟨a, b, P, 3 / 4 * α₀, by positivity, ?_, hP_depth⟩
  constructor <;> intro x y hcard
  · -- Disjoint case: `M (toSet x) (toSet y) = 1`.
    have hdisj : Disjoint (toSet x) (toSet y) := (hdisj_iff x y).mpr hcard
    have hsum_exact : ∑ t : Fin r, p x t * q t y = α₀ := by
      rw [hpq_eq, hM.1 _ _ hdisj, one_mul]
    rw [hP_prob]
    have hdiff : ∑ t : Fin r, p x t * q t y -
        ∑ t : Fin r, ((cnt x t : ℝ) / (2 : ℝ) ^ a) * ((bcnt t y : ℝ) / (2 : ℝ) ^ b) ≤
        α₀ / 4 := by
      rw [← Finset.sum_sub_distrib]
      have hterm (t : Fin r) :
          p x t * q t y - ((cnt x t : ℝ) / (2 : ℝ) ^ a) * ((bcnt t y : ℝ) / (2 : ℝ) ^ b) ≤
            (1 / (2 : ℝ) ^ a) * q t y + p x t * (1 / (2 : ℝ) ^ b) := by
        have hpa_le : (cnt x t : ℝ) / (2 : ℝ) ^ a ≤ p x t :=
          (div_le_iff₀ h2a_pos).mpr (Nat.floor_le (mul_nonneg (hp_nn x t) h2a_pos.le))
        have hqb_le : (bcnt t y : ℝ) / (2 : ℝ) ^ b ≤ q t y :=
          (div_le_iff₀ h2b_pos).mpr (Nat.floor_le (mul_nonneg (hq_nn t y) h2b_pos.le))
        have hpa_ge : p x t - 1 / (2 : ℝ) ^ a ≤ (cnt x t : ℝ) / (2 : ℝ) ^ a := by
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2a_pos]
          linarith [Nat.lt_floor_add_one (p x t * (2 : ℝ) ^ a)]
        have hqb_ge : q t y - 1 / (2 : ℝ) ^ b ≤ (bcnt t y : ℝ) / (2 : ℝ) ^ b := by
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2b_pos]
          linarith [Nat.lt_floor_add_one (q t y * (2 : ℝ) ^ b)]
        have h1 : (p x t - (cnt x t : ℝ) / (2 : ℝ) ^ a) * q t y ≤
            (1 / (2 : ℝ) ^ a) * q t y :=
          mul_le_mul_of_nonneg_right (by linarith) (hq_nn t y)
        have h2 : ((cnt x t : ℝ) / (2 : ℝ) ^ a) * (q t y - (bcnt t y : ℝ) / (2 : ℝ) ^ b) ≤
            p x t * (1 / (2 : ℝ) ^ b) :=
          mul_le_mul hpa_le (by linarith) (sub_nonneg.mpr hqb_le) (hp_nn x t)
        linarith
      calc ∑ t : Fin r,
            (p x t * q t y - ((cnt x t : ℝ) / (2 : ℝ) ^ a) * ((bcnt t y : ℝ) / (2 : ℝ) ^ b))
          ≤ ∑ t : Fin r, ((1 / (2 : ℝ) ^ a) * q t y + p x t * (1 / (2 : ℝ) ^ b)) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (1 / (2 : ℝ) ^ a) * (∑ t : Fin r, q t y) +
              (∑ t : Fin r, p x t) * (1 / (2 : ℝ) ^ b) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ (1 / (2 : ℝ) ^ a) * r + 1 * (1 / (2 : ℝ) ^ b) := by
            have hqsum : ∑ t : Fin r, q t y ≤ (r : ℝ) :=
              (Finset.sum_le_sum fun t _ => hq_le1 t y).trans_eq (by simp)
            gcongr
            exact hp_sum x
        _ = (r : ℝ) / (2 : ℝ) ^ a + 1 / (2 : ℝ) ^ b := by ring
        _ ≤ α₀ / 8 + α₀ / 8 := add_le_add herr_a herr_b
        _ = α₀ / 4 := by ring
    linarith
  · -- Unique-intersection case: `M (toSet x) (toSet y) = 1 - c ≤ 1 / 4`.
    have hinter : (toSet x ∩ toSet y).card = 1 := by rw [hcard_inter, hcard]
    have hsum_exact : ∑ t : Fin r, p x t * q t y ≤ α₀ / 4 := by
      rw [hpq_eq, hM.2.1 _ _ hinter]
      nlinarith
    rw [hP_prob]
    have hle : ∑ t : Fin r, ((cnt x t : ℝ) / (2 : ℝ) ^ a) * ((bcnt t y : ℝ) / (2 : ℝ) ^ b) ≤
        ∑ t : Fin r, p x t * q t y := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hpa : (cnt x t : ℝ) / (2 : ℝ) ^ a ≤ p x t :=
        (div_le_iff₀ h2a_pos).mpr (Nat.floor_le (mul_nonneg (hp_nn x t) h2a_pos.le))
      have hqb : (bcnt t y : ℝ) / (2 : ℝ) ^ b ≤ q t y :=
        (div_le_iff₀ h2b_pos).mpr (Nat.floor_le (mul_nonneg (hq_nn t y) h2b_pos.le))
      exact mul_le_mul hpa hqb (by positivity) (hp_nn x t)
    linarith

/-- Base `2^{Ω(n)}` nonnegative rank lower bound for `c`-UDISJ matrices with `3 / 4 ≤ c`, proved
unconditionally under standard Lean axioms from `usbp_udisj_lower` (Section 4). -/
theorem nonnegRank_udisj_base_lower {n : ℕ} {c : ℝ}
    {M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ}
    (hc : 3 / 4 ≤ c) (hM : IsEpsUDISJMatrix n c M) :
    (2 : ℝ) ^ ((n : ℝ) / 15000 - 3) ≤ (M.nonnegRank.toNat : ℝ) := by
  have hne : M.nonnegRank ≠ ⊤ := Matrix.nonnegRank_ne_top_iff.mpr hM.2.2
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hr, ENat.toNat_natCast]
  have hfac : M.HasNonnegFactorization (Fin r) := Matrix.nonnegRank_le_iff.mp hr.symm.le
  obtain ⟨a, b, P, α, hα, hP, hdepth⟩ :=
    exists_privSolvesUDISJ_of_nonnegFactorization hc hM hfac
  have hlow := usbp_udisj_lower hα hP
  have hdepR : (P.depth : ℝ) ≤ (Nat.clog 2 r : ℝ) + 2 := by exact_mod_cast hdepth
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    obtain ⟨U, V, _, _, hUV⟩ := hfac
    have h0 : M ∅ ∅ = 0 := by rw [← hUV, Matrix.mul_apply]; simp
    have h1 : M ∅ ∅ = 1 := hM.1 ∅ ∅ (Finset.disjoint_empty_left ∅)
    linarith
  have hclog_le : (Nat.clog 2 r : ℝ) ≤ Real.logb 2 (r : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 r) with hc0 | hcpos
    · rw [hc0, Nat.cast_zero]
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
      linarith [Real.logb_nonneg one_lt_two h1]
    · have hr1 : 1 < r := by
        by_contra hle
        have hr1' : r = 1 := by omega
        subst hr1'
        simp at hcpos
      have hlt : (2 : ℝ) ^ (Nat.clog 2 r - 1) < (r : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 hr1
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hlt.le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Nat.cast_sub hcpos, Nat.cast_one] at hlog
      linarith
  have hlog_ge : (n : ℝ) / 15000 - 3 ≤ Real.logb 2 (r : ℝ) := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two hlog_ge
  rwa [Real.rpow_logb two_pos one_lt_two.ne' (by exact_mod_cast hr_pos)] at hpow

/-- **Unconditional Section 5 lower bound**: for every `0 < ε ≤ 1` and every `ε`-UDISJ matrix `M`,
`rank_+(M) ≥ 2 ^ (ε * n / 60000 - 1)` (proved unconditionally under standard Lean axioms via
entrywise powering + `usbp_udisj_lower`). -/
theorem nonnegRank_epsUDISJ_lower {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ} (hM : IsEpsUDISJMatrix n ε M) :
    (2 : ℝ) ^ (ε * (n : ℝ) / 60000 - 1) ≤ (M.nonnegRank.toNat : ℝ) := by
  set k := ⌈3 / ε⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hk_ge : 3 / ε ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ 4 / ε := by
    have h1 : (k : ℝ) ≤ 3 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
    linarith [show 3 / ε + 1 / ε = 4 / ε by ring]
  have h1e_pow : (1 - ε) ^ k ≤ 1 / 4 := by
    have h1e : 0 ≤ 1 - ε := by linarith
    have hεk : 3 ≤ ε * (k : ℝ) := by
      rwa [div_le_iff₀ hε0, mul_comm] at hk_ge
    have hexp1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc (1 - ε) ^ k ≤ (Real.exp (-ε)) ^ k := pow_le_pow_left₀ h1e hexp1 k
      _ = Real.exp (-(ε * k)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hexp2
  have hMk := isEpsUDISJMatrix_hadamardPow hM k
  have hbase := nonnegRank_udisj_base_lower (by linarith : 3 / 4 ≤ 1 - (1 - ε) ^ k) hMk
  have hM_ne_top : M.nonnegRank ≠ ⊤ := Matrix.nonnegRank_ne_top_iff.mpr hM.2.2
  have hMk_ne_top : (hadamardPow M k).nonnegRank ≠ ⊤ :=
    Matrix.nonnegRank_ne_top_iff.mpr hMk.2.2
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hM_ne_top
  obtain ⟨rk, hrk⟩ := ENat.ne_top_iff_exists.mp hMk_ne_top
  have hrk_le : rk ≤ r ^ k := by
    have hpow := nonnegRank_hadamardPow_le M k
    rw [← hr, ← hrk] at hpow
    exact_mod_cast hpow
  rw [← hr, ENat.toNat_natCast]
  rw [← hrk, ENat.toNat_natCast] at hbase
  have h2_le : (2 : ℝ) ^ ((n : ℝ) / 15000 - 3) ≤ (r : ℝ) ^ k :=
    hbase.trans (by exact_mod_cast hrk_le)
  have hpow_rpow :
      ((2 : ℝ) ^ ((n : ℝ) / 15000 - 3)) ^ ((1 : ℝ) / k) ≤ ((r : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using h2_le) (by positivity)
  rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul (Nat.cast_nonneg r),
    mul_one_div_cancel hkR_pos.ne', Real.rpow_one] at hpow_rpow
  refine le_trans ?_ hpow_rpow
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [mul_one_div, le_div_iff₀ hkR_pos]
  have h3k : (3 : ℝ) ≤ k := by
    have h3 : (3 : ℝ) ≤ 3 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    linarith
  have hterm1 : (ε * (n : ℝ) / 60000) * k ≤ (n : ℝ) / 15000 := by
    have h := mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ ε * (n : ℝ) / 60000)
    have hsimp : (ε * (n : ℝ) / 60000) * (4 / ε) = (n : ℝ) / 15000 := by
      field_simp [hε0.ne']
      ring
    linarith
  linarith

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate witness that the canonical `ε`-UDISJ matrix exists for every `n` and
`0 ≤ ε ≤ 1`. -/
theorem exists_isEpsUDISJMatrix {n : ℕ} {ε : ℝ} (hε1 : ε ≤ 1) :
    ∃ M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ, IsEpsUDISJMatrix n ε M := by
  classical
  refine ⟨Matrix.of fun x y =>
    if Disjoint x y then 1 else if (x ∩ y).card = 1 then 1 - ε else 0, ?_, ?_, ?_⟩
  · intro x y h; simp [h]
  · intro x y h
    have hnd : ¬Disjoint x y := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      intro hempty
      rw [hempty, Finset.card_empty] at h
      exact Nat.zero_ne_one h
    simp [hnd, h]
  · intro x y
    simp only [Matrix.of_apply]
    split_ifs <;> linarith

/-- Non-degenerate witness that `DISJ_2` admits a balanced distribution `μ`, a nonempty
`1/8`-biased rectangle of positive mass `1/2`, and a `PubSolvesGap`/`PrivSolvesGap` protocol. -/
theorem joint_nonvacuity_disj2 :
    ∃ (μ : PMF (BitString 2 × BitString 2)) (A B : Finset (BitString 2))
      (P : PrivateCoin 0 0 (BitString 2) (BitString 2) Bool),
      IsBalanced μ disjointness ∧
      IsBiasedRect μ disjointness (1 / 8) A B ∧
      0 < rectMass μ A B ∧
      PrivSolvesGap P 1 0 disjointness ∧
      PubSolvesGap P.toPublicCoin 1 0 disjointness := by
  let x₁ : BitString 2 := fun _ => false
  let y₁ : BitString 2 := fun _ => false
  let x₀ : BitString 2 := fun _ => true
  let y₀ : BitString 2 := fun _ => true
  have h1 : disjointness x₁ y₁ = true := by decide
  have h0 : disjointness x₀ y₀ = false := by decide
  let μ : PMF (BitString 2 × BitString 2) :=
    (PMF.uniformOfFintype Bool).map fun b => if b then (x₁, y₁) else (x₀, y₀)
  have hbal : IsBalanced μ disjointness := by
    rw [isBalanced_iff, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal,
      Fintype.sum_bool]
    simp [PMF.uniformOfFintype_apply, h1, h0, ENNReal.toReal_inv]
  have hmass : (μ (x₁, y₁)).toReal = 1 / 2 := by
    have hne : (x₁, y₁) ≠ (x₀, y₀) := by decide
    simp [μ, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, hne, ENNReal.toReal_inv]
  have hbias : IsBiasedRect μ disjointness (1 / 8) {x₁} {y₁} := by
    simp only [isBiasedRect_iff, rectMassOf_singleton, rectMass_singleton, h1, Bool.true_eq_false,
      ↓reduceIte, hmass]
    norm_num
  have hpos : 0 < rectMass μ {x₁} {y₁} := by
    simp only [rectMass_singleton, hmass]
    norm_num
  let Pdet : Protocol (BitString 2) (BitString 2) Bool :=
    Protocol.aliceSend 2 id fun x => Protocol.bob (fun y => disjointness x y)
      (Protocol.output false) (Protocol.output true)
  let Ppriv : PrivateCoin 0 0 (BitString 2) (BitString 2) Bool :=
    Pdet.comap Prod.fst Prod.fst
  have hPpriv : PrivSolvesGap Ppriv 1 0 disjointness := by
    have hrun (x y : BitString 2) : Pdet.run x y = disjointness x y := by
      simp only [Pdet, Protocol.run_aliceSend, id_eq, Protocol.run_bob, Protocol.run_output]
      cases disjointness x y <;> rfl
    constructor <;> intro x y hxy <;>
      simp [Ppriv, privAcceptProb_comap_fst, hrun, hxy]
  exact ⟨μ, {x₁}, {y₁}, Ppriv, hbal, hbias, hpos, hPpriv, hPpriv.toPublicCoin⟩

end Papers.toc_v012a009
