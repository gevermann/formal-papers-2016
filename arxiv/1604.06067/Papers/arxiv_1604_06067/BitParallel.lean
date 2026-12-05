module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Cuckoo Filter:
   Simplification and Analysis", arXiv:1604.06067v1, https://arxiv.org/abs/1604.06067v1. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1604_06067.Defs
public import CslibFrontier.DataStructure.PackedLane
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Parallel Querying for Cuckoo Filters (Section 6, Theorem 6.1)

Formalization of Section 6 (`main.tex:241-258`) of David Eppstein,
*"Cuckoo Filter: Simplification and Analysis"* (`arXiv:1604.06067v1`).

## Main definitions

* `Papers.arxiv_1604_06067.packedOnes`: the lane-indicator constant
  `F = ∑ i ∈ range b, 2 ^ (i * f)` (`main.tex:246`).
* `Papers.arxiv_1604_06067.bitParallelComplement`: `f`-bit bitwise complement
  `fp ^^^ (2 ^ f - 1)` (`main.tex:246`).
* `Papers.arxiv_1604_06067.bitParallelQ`: lanewise XOR `q = w ^^^ ((fp ^^^ (2 ^ f - 1)) * F)`
  (`main.tex:246`).
* `Papers.arxiv_1604_06067.bitParallelCarryMask`: carry-detection word
  `r = ((q + F) ^^^ q ^^^ F) &&& (2 ^ f * F)` (`main.tex:246`).
* `Papers.arxiv_1604_06067.bitParallelFirstMatch`: position mask
  `(r &&& ((2 ^ W - 1) ^^^ (r - 1))) >>> f` locating the first matching lane (`main.tex:253`).
* `Papers.arxiv_1604_06067.cuckooFilterQueryCode`: concrete `Cslib.WordRAM.Code .standard`
  program querying two `B`-word cells in `24 * B + 13` steps (`main.tex:256-258`).

## Main results

* `Papers.arxiv_1604_06067.bitParallelCarryMask_eq_zero_iff`: `r = 0` iff no lane matches `fp`.
* `Papers.arxiv_1604_06067.bitParallelFirstMatch_eq_pow`: when a match exists with least lane
  `i₀ < b`, `(r &&& ~(r - 1)) >>> f = 2 ^ (i₀ * f)` (`main.tex:253-254`).
* `Papers.arxiv_1604_06067.theorem_bit_parallel_query_time`: **Theorem 6.1** (`main.tex:256-258`),
  proving that `cuckooFilterQueryCode` executes within `24 * B + 13` Word-RAM steps on two `B`-word
  cells (with `bWord * f + 1 ≤ w`) and outputs `1` iff some lane in either cell equals `fp`.
-/

public section

namespace Papers.arxiv_1604_06067

open Cslib.DataStructure

/-! ### Bit-level carry and lane identities -/

/-- Exact carry-bit identity for binary addition: bit `m` of `(a + b) ^^^ a ^^^ b` is `true` if
and only if adding the low `m` bits of `a` and `b` produces a carry (`2 ^ m ≤ a % 2^m + b % 2^m`).
-/
theorem testBit_add_xor_xor (a b m : ℕ) :
    ((a + b) ^^^ a ^^^ b).testBit m = decide (2 ^ m ≤ a % 2 ^ m + b % 2 ^ m) := by
  have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
  have ha : a = 2 ^ m * (a / 2 ^ m) + a % 2 ^ m := (Nat.div_add_mod a (2 ^ m)).symm
  have hb : b = 2 ^ m * (b / 2 ^ m) + b % 2 ^ m := (Nat.div_add_mod b (2 ^ m)).symm
  have ha_lt : a % 2 ^ m < 2 ^ m := Nat.mod_lt a hpow
  have hb_lt : b % 2 ^ m < 2 ^ m := Nat.mod_lt b hpow
  have hdiv : (a + b) / 2 ^ m = a / 2 ^ m + b / 2 ^ m + (a % 2 ^ m + b % 2 ^ m) / 2 ^ m := by
    have hsplit : a + b = 2 ^ m * (a / 2 ^ m + b / 2 ^ m) + (a % 2 ^ m + b % 2 ^ m) := by
      rw [mul_add]; omega
    rw [hsplit, Nat.mul_add_div hpow]
  have hcarry : (a % 2 ^ m + b % 2 ^ m) / 2 ^ m = if 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m then 1 else 0 :=
    by
    split_ifs with hle
    · have hlt2 : a % 2 ^ m + b % 2 ^ m < 2 * 2 ^ m := by omega
      have hge1 : 1 ≤ (a % 2 ^ m + b % 2 ^ m) / 2 ^ m := (Nat.le_div_iff_mul_le hpow).mpr (by omega)
      have hlt2' : (a % 2 ^ m + b % 2 ^ m) / 2 ^ m < 2 :=
        (Nat.div_lt_iff_lt_mul hpow).mpr (by omega)
      omega
    · exact Nat.div_eq_of_lt (by omega)
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv, hcarry]
  have hpar : ∀ x y z : ℕ,
      (decide ((x + y + z) % 2 = 1) ^^ decide (x % 2 = 1) ^^ decide (y % 2 = 1)) =
        decide (z % 2 = 1) := by
    intro x y z
    have hx : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    have hy : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
    have hz : z % 2 = 0 ∨ z % 2 = 1 := Nat.mod_two_eq_zero_or_one z
    have hmod : (x + y + z) % 2 = (x % 2 + y % 2 + z % 2) % 2 := by omega
    rw [hmod]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      simp [hx, hy, hz]
  rw [hpar]
  split_ifs with hle <;> simp [hle]

/-- Bitwise isolation of the least significant set bit: if `0 < r < 2 ^ W` and `k` is the least
bit index with `r.testBit k = true`, then `r &&& ((2 ^ W - 1) ^^^ (r - 1)) = 2 ^ k`. -/
theorem and_not_sub_one_eq_two_pow {W r k : ℕ} (hrW : r < 2 ^ W)
    (hk : r.testBit k = true) (hmin : ∀ j < k, r.testBit j = false) :
    r &&& ((2 ^ W - 1) ^^^ (r - 1)) = 2 ^ k := by
  have hr_mod : r % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hjk : j < k
    · simp [hjk, hmin j hjk]
    · simp [hjk]
  have hr_div_odd : (r / 2 ^ k) % 2 = 1 := by
    have hk' := hk
    rw [Nat.testBit_eq_decide_div_mod_eq] at hk'
    exact of_decide_eq_true hk'
  set t := (r / 2 ^ k) / 2
  have hr_eq : r = 2 ^ (k + 1) * t + 2 ^ k := by
    have h1 : r = 2 ^ k * (r / 2 ^ k) := by
      have := Nat.div_add_mod r (2 ^ k)
      omega
    have h2 : r / 2 ^ k = 2 * t + 1 := by
      have := Nat.div_add_mod (r / 2 ^ k) 2
      omega
    rw [h1, h2, Nat.pow_succ]
    ring
  have hr_sub : r - 1 = 2 ^ (k + 1) * t + (2 ^ k - 1) := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hr_sub_bit : ∀ m, (r - 1).testBit m =
      if m < k then true else if m = k then false else r.testBit m := by
    intro m
    have hpow_k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hlow_lt : 2 ^ k - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    by_cases hmk : m < k
    · simp only [hmk, ↓reduceIte]
      have hdiv_r : (r - 1) / 2 ^ m = 2 ^ (k + 1 - m) * t + (2 ^ k - 1) / 2 ^ m := by
        rw [hr_sub, show 2 ^ (k + 1) = 2 ^ m * 2 ^ (k + 1 - m) by
          rw [← Nat.pow_add]; congr 1; omega, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos m)]
      have h2even : (2 ^ (k + 1 - m) * t) % 2 = 0 := by
        have h1 : 1 ≤ k + 1 - m := by omega
        rw [show 2 ^ (k + 1 - m) = 2 * 2 ^ (k + 1 - m - 1) by
          rw [← Nat.pow_succ']; congr 1; omega, mul_assoc]
        omega
      have htest_ones : (2 ^ k - 1).testBit m = true := by
        rw [Nat.testBit_two_pow_sub_one]; simp [hmk]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_r]
      rw [Nat.testBit_eq_decide_div_mod_eq] at htest_ones
      have hodd : ((2 ^ k - 1) / 2 ^ m) % 2 = 1 := of_decide_eq_true htest_ones
      exact decide_eq_true (by omega)
    · by_cases hmeq : m = k
      · subst hmeq
        simp only [lt_irrefl, ↓reduceIte]
        have hmul_rew : 2 ^ (m + 1) * t = 2 ^ m * (2 * t) := by rw [Nat.pow_succ]; ring
        rw [Nat.testBit_eq_decide_div_mod_eq, hr_sub, hmul_rew, Nat.mul_add_div hpow_k,
          Nat.div_eq_of_lt (by omega : 2 ^ m - 1 < 2 ^ m), add_zero]
        exact decide_eq_false (by omega)
      · have hgt : k + 1 ≤ m := by omega
        simp only [hmk, hmeq, ↓reduceIte]
        have hpow_m : 2 ^ m = 2 ^ (k + 1) * 2 ^ (m - (k + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hsplit_r : r / 2 ^ m = t / 2 ^ (m - (k + 1)) := by
          rw [hr_eq, hpow_m, ← Nat.div_div_eq_div_mul,
            Nat.mul_add_div (Nat.two_pow_pos (k + 1)),
            Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega : 2 ^ k < 2 ^ (k + 1)), add_zero]
        have hsplit_s : (r - 1) / 2 ^ m = t / 2 ^ (m - (k + 1)) := by
          rw [hr_sub, hpow_m, ← Nat.div_div_eq_div_mul,
            Nat.mul_add_div (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hlow_lt, add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hsplit_r, hsplit_s]
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hr_sub_bit m,
    Nat.testBit_two_pow]
  by_cases hmk : m < k
  · simp [hmk, hmin m hmk, show k ≠ m by omega]
  · by_cases hmeq : m = k
    · subst hmeq
      have hkW : m < W := by
        by_contra hge
        have : r.testBit m = false :=
          Nat.testBit_lt_two_pow (hrW.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this] at hk
        cases hk
      simp [hk, hkW]
    · simp only [hmk, hmeq, ↓reduceIte, show k ≠ m by omega, decide_false]
      cases hrb : r.testBit m
      · simp
      · have hmW : m < W := by
          by_contra hge
          have : r.testBit m = false :=
            Nat.testBit_lt_two_pow (hrW.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [this] at hrb
          cases hrb
        simp [hmW]

/-! ### Eppstein's bit-parallel fingerprint search formulas (`main.tex:246-254`) -/

/-- The lane-indicator constant `F = ∑ i ∈ range b, 2 ^ (i * f)`, having a `1` in the lowest bit
of each of the `b` lanes of width `f` (`main.tex:246`). -/
def packedOnes (f b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, 2 ^ (i * f)

/-- The `f`-bit bitwise complement `fp ^^^ (2 ^ f - 1)` of a fingerprint `fp` (`main.tex:246`). -/
def bitParallelComplement (f fp : ℕ) : ℕ :=
  fp ^^^ (2 ^ f - 1)

/-- The lanewise XOR `q = w ^^^ ((fp ^^^ (2 ^ f - 1)) * F)` (`main.tex:246`). Lane `i` of `q` is
all-ones (`2 ^ f - 1`) if and only if lane `i` of `w` equals `fp`. -/
def bitParallelQ (f b fp w : ℕ) : ℕ :=
  w ^^^ (bitParallelComplement f fp * packedOnes f b)

/-- The carry-detection word `r = ((q + F) ^^^ q ^^^ F) &&& (2 ^ f * F)` (`main.tex:246`). -/
def bitParallelCarryMask (f b fp w : ℕ) : ℕ :=
  let F := packedOnes f b
  let q := bitParallelQ f b fp w
  ((q + F) ^^^ q ^^^ F) &&& (2 ^ f * F)

/-- Position mask `(r &&& ((2 ^ W - 1) ^^^ (r - 1))) >>> f` locating the first matching lane in a
`W`-bit word (`main.tex:253`). -/
def bitParallelFirstMatch (W f r : ℕ) : ℕ :=
  (r &&& ((2 ^ W - 1) ^^^ (r - 1))) >>> f

theorem packedOnes_zero (f : ℕ) : packedOnes f 0 = 0 := by
  simp [packedOnes]

theorem packedOnes_succ (f b : ℕ) :
    packedOnes f (b + 1) = packedOnes f b + 2 ^ (b * f) := by
  simp [packedOnes, Finset.sum_range_succ]

/-- Replicating a constant `c < 2 ^ f` via `c * packedOnes f b` places `c` in every lane `i < b`
and `0` in lanes `i ≥ b`. -/
theorem laneGet_mul_packedOnes {f b c : ℕ} (hc : c < 2 ^ f) (i : ℕ) :
    laneGet f (c * packedOnes f b) i = if i < b then c else 0 := by
  have hsum : c * packedOnes f b = ∑ j ∈ Finset.range b, c * 2 ^ (j * f) := by
    simp only [packedOnes, Finset.mul_sum]
  rw [hsum]
  exact laneGet_sum_mul_pow (fun _ _ => hc) i

theorem mul_packedOnes_lt {f b c : ℕ} (hc : c < 2 ^ f) :
    c * packedOnes f b < 2 ^ (b * f) := by
  induction b with
  | zero => simp [packedOnes]
  | succ k ih =>
    rw [packedOnes_succ, mul_add]
    have h1 : c * 2 ^ (k * f) ≤ (2 ^ f - 1) * 2 ^ (k * f) :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hc)
    have h2 : 2 ^ (k * f) + (2 ^ f - 1) * 2 ^ (k * f) = 2 ^ ((k + 1) * f) := by
      have hpos : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, mul_comm (2 ^ (k * f)) (2 ^ f)]
      have : 1 + (2 ^ f - 1) = 2 ^ f := by omega
      calc 2 ^ (k * f) + (2 ^ f - 1) * 2 ^ (k * f)
          = (1 + (2 ^ f - 1)) * 2 ^ (k * f) := by ring
        _ = 2 ^ f * 2 ^ (k * f) := by rw [this]
    omega

theorem packedOnes_lt_two_pow_mul {f b : ℕ} (hf : 0 < f) :
    packedOnes f b < 2 ^ (b * f) := by
  have h1 : (1 : ℕ) < 2 ^ f := Nat.one_lt_two_pow hf.ne'
  simpa only [one_mul] using mul_packedOnes_lt (b := b) h1

/-- Exact tight upper bound `packedOnes f (k + 1) < 2 ^ (k * f + 1)` for `0 < f`, ensuring
`2 ^ f * packedOnes f b < 2 ^ (b * f + 1)`. -/
theorem packedOnes_succ_lt {f : ℕ} (hf : 0 < f) :
    ∀ k : ℕ, packedOnes f (k + 1) < 2 ^ (k * f + 1)
  | 0 => by simp [packedOnes]
  | k + 1 => by
      have ih := packedOnes_succ_lt hf k
      rw [packedOnes_succ]
      have hle : k * f + 1 ≤ (k + 1) * f := by nlinarith
      have hpow : 2 ^ (k * f + 1) ≤ 2 ^ ((k + 1) * f) := Nat.pow_le_pow_right (by decide) hle
      rw [Nat.pow_succ]
      omega

/-- Word-fit bound for the shifted mask `2 ^ f * F < 2 ^ (b * f + 1)` (`main.tex:251`). -/
theorem two_pow_mul_packedOnes_lt {f b : ℕ} (hf : 0 < f) :
    2 ^ f * packedOnes f b < 2 ^ (b * f + 1) := by
  cases b with
  | zero => simp [packedOnes]
  | succ k =>
    have hlt := packedOnes_succ_lt hf k
    calc 2 ^ f * packedOnes f (k + 1)
        < 2 ^ f * 2 ^ (k * f + 1) := Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos f)
      _ = 2 ^ ((k + 1) * f + 1) := by
          rw [← Nat.pow_add]
          congr 1
          ring

theorem bitParallelComplement_lt {f fp : ℕ} (hfp : fp < 2 ^ f) :
    bitParallelComplement f fp < 2 ^ f := by
  unfold bitParallelComplement
  exact Nat.xor_lt_two_pow hfp (Nat.sub_lt (Nat.two_pow_pos f) Nat.one_pos)

theorem bitParallelQ_lt {f b fp w : ℕ} (hfp : fp < 2 ^ f) (hw : w < 2 ^ (b * f)) :
    bitParallelQ f b fp w < 2 ^ (b * f) := by
  unfold bitParallelQ
  exact Nat.xor_lt_two_pow hw (mul_packedOnes_lt (bitParallelComplement_lt hfp))

theorem bitParallelQ_add_packedOnes_lt {f b fp w : ℕ} (hf : 0 < f) (hfp : fp < 2 ^ f)
    (hw : w < 2 ^ (b * f)) :
    bitParallelQ f b fp w + packedOnes f b < 2 ^ (b * f + 1) := by
  have hq := bitParallelQ_lt hfp hw
  have hF := packedOnes_lt_two_pow_mul (b := b) hf
  rw [Nat.pow_succ]
  omega

theorem bitParallelCarryMask_lt {f b fp w : ℕ} (hf : 0 < f) :
    bitParallelCarryMask f b fp w < 2 ^ (b * f + 1) := by
  unfold bitParallelCarryMask
  exact Nat.and_le_right.trans_lt (two_pow_mul_packedOnes_lt hf)

/-- Bitwise characterization of `2 ^ f * packedOnes f b`: bit `m` is set iff `m = (i + 1) * f`
for some `i < b`. -/
theorem testBit_two_pow_mul_packedOnes {f b : ℕ} (hf : 0 < f) (m : ℕ) :
    (2 ^ f * packedOnes f b).testBit m = true ↔ ∃ i < b, m = (i + 1) * f := by
  have h1 : (1 : ℕ) < 2 ^ f := Nat.one_lt_two_pow hf.ne'
  have hF_lane : ∀ i, laneGet f (packedOnes f b) i = if i < b then 1 else 0 := by
    intro i
    simpa only [one_mul] using laneGet_mul_packedOnes (b := b) h1 i
  have hF_bit : ∀ t, (packedOnes f b).testBit t = true ↔ ∃ i < b, t = i * f := by
    intro t
    have hlt_mod : t % f < f := Nat.mod_lt t hf
    have htb := testBit_laneGet f (packedOnes f b) (t / f) (t % f)
    rw [hF_lane (t / f), show (t / f) * f + t % f = t by
      rw [mul_comm]; exact Nat.div_add_mod t f] at htb
    simp only [hlt_mod, decide_true, Bool.true_and] at htb
    rw [← htb]
    constructor
    · intro ht
      by_cases hdiv : t / f < b
      · simp only [hdiv, ↓reduceIte] at ht
        have hrem : t % f = 0 := by
          by_contra hne
          have hlt2 : 1 < 2 ^ (t % f) := Nat.one_lt_two_pow hne
          rw [Nat.testBit_lt_two_pow hlt2] at ht
          cases ht
        exact ⟨t / f, hdiv, by rw [mul_comm]; have := Nat.div_add_mod t f; omega⟩
      · simp [hdiv] at ht
    · rintro ⟨i, hib, rfl⟩
      have hdiv : i * f / f = i := Nat.mul_div_cancel i hf
      have hrem : i * f % f = 0 := Nat.mul_mod_left i f
      simp [hdiv, hrem, hib]
  have hshift : (2 ^ f * packedOnes f b).testBit m =
      (decide (f ≤ m) && (packedOnes f b).testBit (m - f)) := by
    rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  rw [hshift, Bool.and_eq_true, decide_eq_true_eq, hF_bit]
  constructor
  · rintro ⟨hle, i, hib, heq⟩
    exact ⟨i, hib, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
  · rintro ⟨i, hib, rfl⟩
    refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, i, hib, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Lane `i < b` of `bitParallelQ f b fp w` is all-ones (`2 ^ f - 1`) iff lane `i` of `w` equals
`fp` (`main.tex:246`). -/
theorem laneGet_bitParallelQ_eq_allOnes_iff {f b fp w i : ℕ} (hfp : fp < 2 ^ f) (hi : i < b) :
    laneGet f (bitParallelQ f b fp w) i = 2 ^ f - 1 ↔ laneGet f w i = fp := by
  have hlane_xor : laneGet f (bitParallelQ f b fp w) i =
      laneGet f w i ^^^ bitParallelComplement f fp := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_laneGet, Nat.testBit_xor, testBit_laneGet]
    by_cases hkf : k < f
    · have hrep := testBit_laneGet f (bitParallelComplement f fp * packedOnes f b) i k
      rw [laneGet_mul_packedOnes (bitParallelComplement_lt hfp) i,
        show (if i < b then bitParallelComplement f fp else 0) = bitParallelComplement f fp by
          simp [hi]] at hrep
      simp only [hkf, decide_true, Bool.true_and] at hrep ⊢
      rw [bitParallelQ, Nat.testBit_xor, ← hrep]
    · have hlt_comp : bitParallelComplement f fp < 2 ^ k :=
        (bitParallelComplement_lt hfp).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hkf, Nat.testBit_lt_two_pow hlt_comp]
  rw [hlane_xor]
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro k
    have hbit := congrArg (fun n => n.testBit k) heq
    simp only [Nat.testBit_xor, bitParallelComplement, Nat.testBit_two_pow_sub_one] at hbit
    by_cases hkf : k < f
    · simp only [hkf, decide_true] at hbit
      cases h1 : (laneGet f w i).testBit k <;> cases h2 : fp.testBit k <;> simp_all
    · have h1 : (laneGet f w i).testBit k = false :=
        Nat.testBit_lt_two_pow
          ((laneGet_lt f w i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : fp.testBit k = false :=
        Nat.testBit_lt_two_pow (hfp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h2]
  · intro heq
    rw [heq]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [bitParallelComplement, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hkf : k < f
    · simp only [hkf, decide_true]
      cases fp.testBit k <;> rfl
    · have h2 : fp.testBit k = false :=
        Nat.testBit_lt_two_pow (hfp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hkf, h2]

/-- Prefix modulo decomposition along lane boundaries:
`n % 2 ^ ((k + 1) * f) = n % 2 ^ (k * f) + laneGet f n k * 2 ^ (k * f)`. -/
private theorem mod_two_pow_succ_mul (f n k : ℕ) :
    n % 2 ^ ((k + 1) * f) = n % 2 ^ (k * f) + laneGet f n k * 2 ^ (k * f) := by
  rw [laneGet_eq_div_mod, show (k + 1) * f = k * f + f by ring, Nat.pow_add, Nat.mod_mul,
    mul_comm (2 ^ (k * f)) ((n / 2 ^ (k * f)) % 2 ^ f)]

/-- No-carry prefix invariant: if no lane `j < k` (`k ≤ b`) of `q` is all-ones (`2 ^ f - 1`), then
`q % 2 ^ (k * f) + F % 2 ^ (k * f) < 2 ^ (k * f)`. -/
private theorem prefix_add_lt_of_no_match {f b fp w : ℕ} (hf : 0 < f) (hfp : fp < 2 ^ f) :
    ∀ k ≤ b, (∀ j < k, laneGet f w j ≠ fp) →
      bitParallelQ f b fp w % 2 ^ (k * f) + packedOnes f b % 2 ^ (k * f) < 2 ^ (k * f)
  | 0, _, _ => by simp [Nat.mod_one]
  | k + 1, hkb, hnomatch => by
      have ih := prefix_add_lt_of_no_match (b := b) (w := w) hf hfp k (by omega)
        (fun j hj => hnomatch j (by omega : j < k + 1))
      have hq_mod := mod_two_pow_succ_mul f (bitParallelQ f b fp w) k
      have hF_mod := mod_two_pow_succ_mul f (packedOnes f b) k
      have hF_lane : laneGet f (packedOnes f b) k = 1 := by
        have h1 : (1 : ℕ) < 2 ^ f := Nat.one_lt_two_pow hf.ne'
        have := laneGet_mul_packedOnes (b := b) h1 k
        simpa only [one_mul, show k < b by omega, ↓reduceIte] using this
      have hq_ne : laneGet f (bitParallelQ f b fp w) k ≠ 2 ^ f - 1 := by
        intro heq
        exact hnomatch k (Nat.lt_succ_self k)
          ((laneGet_bitParallelQ_eq_allOnes_iff hfp (by omega)).mp heq)
      have hq_lt : laneGet f (bitParallelQ f b fp w) k < 2 ^ f := laneGet_lt f _ k
      have hq_le : laneGet f (bitParallelQ f b fp w) k + 1 ≤ 2 ^ f - 1 := by omega
      have hmul : (laneGet f (bitParallelQ f b fp w) k + 1) * 2 ^ (k * f) ≤
          (2 ^ f - 1) * 2 ^ (k * f) := Nat.mul_le_mul_right _ hq_le
      have htop : 2 ^ (k * f) + (2 ^ f - 1) * 2 ^ (k * f) = 2 ^ ((k + 1) * f) := by
        have hpos : 1 ≤ 2 ^ f := Nat.one_le_two_pow
        have hadd : 1 + (2 ^ f - 1) = 2 ^ f := by omega
        calc 2 ^ (k * f) + (2 ^ f - 1) * 2 ^ (k * f)
            = (1 + (2 ^ f - 1)) * 2 ^ (k * f) := by ring
          _ = 2 ^ f * 2 ^ (k * f) := by rw [hadd]
          _ = 2 ^ ((k + 1) * f) := by rw [← Nat.pow_add]; congr 1; ring
      rw [hq_mod, hF_mod, hF_lane]
      have : laneGet f (bitParallelQ f b fp w) k * 2 ^ (k * f) + 1 * 2 ^ (k * f) =
          (laneGet f (bitParallelQ f b fp w) k + 1) * 2 ^ (k * f) := by ring
      omega

/-- **Exact carry-mask correctness (`main.tex:246-254`)**: `bitParallelCarryMask f b fp w = 0`
if and only if none of the `b` lanes of width `f` in `w` contains `fp`. -/
theorem bitParallelCarryMask_eq_zero_iff {f b fp w : ℕ} (hf : 0 < f) (hfp : fp < 2 ^ f) :
    bitParallelCarryMask f b fp w = 0 ↔ ∀ i < b, laneGet f w i ≠ fp := by
  constructor
  · intro hr i hib heq
    have hq_all : laneGet f (bitParallelQ f b fp w) i = 2 ^ f - 1 :=
      (laneGet_bitParallelQ_eq_allOnes_iff hfp hib).mpr heq
    have hF_lane : laneGet f (packedOnes f b) i = 1 := by
      have h1 : (1 : ℕ) < 2 ^ f := Nat.one_lt_two_pow hf.ne'
      have := laneGet_mul_packedOnes (b := b) h1 i
      simpa only [one_mul, hib, ↓reduceIte] using this
    have hcarry : 2 ^ ((i + 1) * f) ≤
        bitParallelQ f b fp w % 2 ^ ((i + 1) * f) + packedOnes f b % 2 ^ ((i + 1) * f) := by
      rw [mod_two_pow_succ_mul, mod_two_pow_succ_mul, hq_all, hF_lane]
      have hpos : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      have hsum : (2 ^ f - 1) * 2 ^ (i * f) + 1 * 2 ^ (i * f) = 2 ^ ((i + 1) * f) := by
        have hadd : (2 ^ f - 1) + 1 = 2 ^ f := by omega
        calc (2 ^ f - 1) * 2 ^ (i * f) + 1 * 2 ^ (i * f)
            = ((2 ^ f - 1) + 1) * 2 ^ (i * f) := by ring
          _ = 2 ^ f * 2 ^ (i * f) := by rw [hadd]
          _ = 2 ^ ((i + 1) * f) := by rw [← Nat.pow_add]; congr 1; ring
      omega
    have hbit : (bitParallelCarryMask f b fp w).testBit ((i + 1) * f) = true := by
      unfold bitParallelCarryMask
      rw [Nat.testBit_and, testBit_add_xor_xor, decide_eq_true hcarry,
        (testBit_two_pow_mul_packedOnes hf _).mpr ⟨i, hib, rfl⟩]
      rfl
    rw [hr, Nat.zero_testBit] at hbit
    cases hbit
  · intro hnomatch
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.zero_testBit]
    unfold bitParallelCarryMask
    rw [Nat.testBit_and]
    cases hmask : (2 ^ f * packedOnes f b).testBit m
    · simp
    · obtain ⟨i, hib, rfl⟩ := (testBit_two_pow_mul_packedOnes hf m).mp hmask
      have hlt := prefix_add_lt_of_no_match (b := b) (w := w) hf hfp (i + 1) (by omega)
        (fun j hj => hnomatch j (by omega : j < b))
      rw [testBit_add_xor_xor, decide_eq_false (by omega)]
      rfl

/-- **First-match position extraction (`main.tex:253-254`)**: if `i₀ < b` is the least lane of `w`
matching `fp` and `b * f + 1 ≤ W`, then `(r &&& ~(r - 1)) >>> f = 2 ^ (i₀ * f)`. -/
theorem bitParallelFirstMatch_eq_pow {W f b fp w i₀ : ℕ} (hf : 0 < f) (hfp : fp < 2 ^ f)
    (hW : b * f + 1 ≤ W) (hi₀ : i₀ < b) (hmatch : laneGet f w i₀ = fp)
    (hleast : ∀ j < i₀, laneGet f w j ≠ fp) :
    bitParallelFirstMatch W f (bitParallelCarryMask f b fp w) = 2 ^ (i₀ * f) := by
  set r := bitParallelCarryMask f b fp w
  have hrW : r < 2 ^ W :=
    (bitParallelCarryMask_lt (b := b) (fp := fp) (w := w) hf).trans_le
      (Nat.pow_le_pow_right (by decide) hW)
  have hbit_hi : r.testBit ((i₀ + 1) * f) = true := by
    have hq_all : laneGet f (bitParallelQ f b fp w) i₀ = 2 ^ f - 1 :=
      (laneGet_bitParallelQ_eq_allOnes_iff hfp hi₀).mpr hmatch
    have hF_lane : laneGet f (packedOnes f b) i₀ = 1 := by
      have h1 : (1 : ℕ) < 2 ^ f := Nat.one_lt_two_pow hf.ne'
      have := laneGet_mul_packedOnes (b := b) h1 i₀
      simpa only [one_mul, hi₀, ↓reduceIte] using this
    have hcarry : 2 ^ ((i₀ + 1) * f) ≤
        bitParallelQ f b fp w % 2 ^ ((i₀ + 1) * f) + packedOnes f b % 2 ^ ((i₀ + 1) * f) := by
      rw [mod_two_pow_succ_mul, mod_two_pow_succ_mul, hq_all, hF_lane]
      have hpos : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      have hadd : (2 ^ f - 1) + 1 = 2 ^ f := by omega
      have hsum : (2 ^ f - 1) * 2 ^ (i₀ * f) + 1 * 2 ^ (i₀ * f) = 2 ^ ((i₀ + 1) * f) := by
        calc (2 ^ f - 1) * 2 ^ (i₀ * f) + 1 * 2 ^ (i₀ * f)
            = ((2 ^ f - 1) + 1) * 2 ^ (i₀ * f) := by ring
          _ = 2 ^ f * 2 ^ (i₀ * f) := by rw [hadd]
          _ = 2 ^ ((i₀ + 1) * f) := by rw [← Nat.pow_add]; congr 1; ring
      omega
    dsimp only [r, bitParallelCarryMask]
    rw [Nat.testBit_and, testBit_add_xor_xor, decide_eq_true hcarry,
      (testBit_two_pow_mul_packedOnes hf _).mpr ⟨i₀, hi₀, rfl⟩]
    rfl
  have hmin : ∀ m < (i₀ + 1) * f, r.testBit m = false := by
    intro m hm
    dsimp only [r, bitParallelCarryMask]
    rw [Nat.testBit_and]
    cases hmask : (2 ^ f * packedOnes f b).testBit m
    · simp
    · obtain ⟨j, hjb, rfl⟩ := (testBit_two_pow_mul_packedOnes hf m).mp hmask
      have hji : j < i₀ := by nlinarith
      have hlt := prefix_add_lt_of_no_match (b := b) (w := w) hf hfp (j + 1) (by omega)
        (fun l hl => hleast l (by omega : l < i₀))
      rw [testBit_add_xor_xor, decide_eq_false (by omega)]
      rfl
  unfold bitParallelFirstMatch
  rw [and_not_sub_one_eq_two_pow hrW hbit_hi hmin, Nat.shiftRight_eq_div_pow,
    show (i₀ + 1) * f = i₀ * f + f by ring, Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos f)]

/-! ### Word-RAM formalization of Theorem 6.1 (`main.tex:256-258`) -/

open Cslib.WordRAM

/-- Register `0`: base address of cell 1's `B` packed words. -/
abbrev regAddr1 : Fin 14 := 0
/-- Register `1`: base address of cell 2's `B` packed words. -/
abbrev regAddr2 : Fin 14 := 1
/-- Register `2`: number of words `B` per cell. -/
abbrev regB : Fin 14 := 2
/-- Register `3`: query fingerprint `fp`. -/
abbrev regFp : Fin 14 := 3
/-- Register `4`: single-lane all-ones mask `2 ^ f - 1`. -/
abbrev regAllOnesLane : Fin 14 := 4
/-- Register `5`: lane-indicator constant `F = packedOnes f bWord`. -/
abbrev regF : Fin 14 := 5
/-- Register `6`: shifted mask `2 ^ f * F`. -/
abbrev regShiftedF : Fin 14 := 6
/-- Register `7`: replicated complemented fingerprint `(fp ^^^ (2^f - 1)) * F`. -/
abbrev regRepComp : Fin 14 := 7
/-- Register `8`: loop index `j`. -/
abbrev regIdx : Fin 14 := 8
/-- Register `9`: current word memory address `addr + j`. -/
abbrev regPtr : Fin 14 := 9
/-- Register `10`: loaded packed word and intermediate `q`. -/
abbrev regW : Fin 14 := 10
/-- Register `11`: scratch temporary for carry mask `r` and constants. -/
abbrev regTmp : Fin 14 := 11
/-- Register `12`: bitwise-OR accumulator of carry masks across all scanned words. -/
abbrev regAcc : Fin 14 := 12
/-- Register `13`: query output (`1` if a matching fingerprint was found, `0` otherwise). -/
abbrev regOut : Fin 14 := 13

/-- One word-scanning iteration of Eppstein's bit-parallel cuckoo-filter query (`main.tex:246-258`):
loads word `*(addrReg + regIdx)`, evaluates `bitParallelCarryMask`, ORs it into `regAcc`, and
increments `regIdx`. -/
def cuckooQueryLoopBody (addrReg : Fin 14) : Code .standard 14 := ram[
  regPtr ← addrReg + regIdx;
  regW ← *regPtr;
  regW ← regW ^^^ regRepComp;
  regTmp ← regW + regF;
  regTmp ← regTmp ^^^ regW;
  regTmp ← regTmp ^^^ regF;
  regTmp ← regTmp &&& regShiftedF;
  regAcc ← regAcc ||| regTmp;
  regTmp ← #1;
  regIdx ← regIdx + regTmp
]

/-- Complete `Cslib.WordRAM` program for querying two `B`-word cells in a cuckoo filter
(`main.tex:246-258`). -/
def cuckooFilterQueryCode : Code .standard 14 := ram[
  regRepComp ← regFp ^^^ regAllOnesLane;
  regRepComp ← regRepComp * regF;
  regAcc ← #0;
  regIdx ← #0;
  while regIdx < regB do [ ⟪cuckooQueryLoopBody regAddr1⟫ ];
  regIdx ← #0;
  while regIdx < regB do [ ⟪cuckooQueryLoopBody regAddr2⟫ ];
  regTmp ← #0;
  if regAcc = regTmp then [
    regOut ← #0
  ] else [
    regOut ← #1
  ]
]

private theorem cuckooQueryLoop_exec {w f bWord B addr fp : ℕ} {addrReg : Fin 14}
    (hreg_ne : addrReg = regAddr1 ∨ addrReg = regAddr2)
    (hf : 0 < f) (hfp : fp < 2 ^ f) (hfit : bWord * f + 1 ≤ w)
    (hB_fit : Fits w B) (haddr_fit : Fits w (addr + B))
    {x : Data 14}
    (hmem_lt : ∀ j < B, x.mem (addr + j) < 2 ^ (bWord * f))
    (haddr : x.regs addrReg = addr)
    (hB : x.regs regB = B)
    (hF : x.regs regF = packedOnes f bWord)
    (hSF : x.regs regShiftedF = 2 ^ f * packedOnes f bWord)
    (hRC : x.regs regRepComp = bitParallelComplement f fp * packedOnes f bWord)
    (hIdx : x.regs regIdx = 0)
    (hAcc_lt : x.regs regAcc < 2 ^ (bWord * f + 1)) :
    ∃ y : Data 14,
      ExecWithin w (.loop (.lt regIdx regB) (cuckooQueryLoopBody addrReg)) x y (12 * B + 2) ∧
      y.mem = x.mem ∧
      y.regs regAddr1 = x.regs regAddr1 ∧
      y.regs regAddr2 = x.regs regAddr2 ∧
      y.regs regB = B ∧
      y.regs regF = packedOnes f bWord ∧
      y.regs regShiftedF = 2 ^ f * packedOnes f bWord ∧
      y.regs regRepComp = bitParallelComplement f fp * packedOnes f bWord ∧
      y.regs regAcc < 2 ^ (bWord * f + 1) ∧
      (y.regs regAcc = 0 ↔
        x.regs regAcc = 0 ∧
          ∀ j < B, bitParallelCarryMask f bWord fp (x.mem (addr + j)) = 0) := by
  have h2pow_le : 2 ^ (bWord * f + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hfit
  have h1_fit : Fits w 1 := by
    change 1 < 2 ^ w
    have : 2 ≤ 2 ^ (bWord * f + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (bWord * f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let P : ℕ → Data 14 → Prop := fun k s =>
    s.mem = x.mem ∧
    s.regs addrReg = addr ∧
    s.regs regAddr1 = x.regs regAddr1 ∧
    s.regs regAddr2 = x.regs regAddr2 ∧
    s.regs regB = B ∧
    s.regs regF = packedOnes f bWord ∧
    s.regs regShiftedF = 2 ^ f * packedOnes f bWord ∧
    s.regs regRepComp = bitParallelComplement f fp * packedOnes f bWord ∧
    s.regs regAcc < 2 ^ (bWord * f + 1) ∧
    (s.regs regAcc = 0 ↔
      x.regs regAcc = 0 ∧ ∀ j < k, bitParallelCarryMask f bWord fp (x.mem (addr + j)) = 0)
  have hloop := ExecWithin.loop_count (w := w) (N := B) (T := 10) (index := regIdx)
    (limit := regB) (body := cuckooQueryLoopBody addrReg) P
    (fun s hs => hs.2.2.2.2.1)
    (fun s hs hlt => by
      rcases hs with ⟨hsmem, hsaddr, hs1, hs2, hsB, hsF, hsSF, hsRC, hsAcc_lt, hsAcc_iff⟩
      set k := s.regs regIdx
      have hkB : k < B := hlt
      have hptr_fit : Fits w (addr + k) := by
        change addr + k < 2 ^ w
        have : addr + B < 2 ^ w := haddr_fit
        omega
      set word := x.mem (addr + k)
      have hword_lt : word < 2 ^ (bWord * f) := hmem_lt k hkB
      have hq_eq : word ^^^ (bitParallelComplement f fp * packedOnes f bWord) =
          bitParallelQ f bWord fp word := rfl
      have hq_lt : bitParallelQ f bWord fp word < 2 ^ (bWord * f) :=
        bitParallelQ_lt hfp hword_lt
      have hq_fit : Fits w (bitParallelQ f bWord fp word) := by
        change bitParallelQ f bWord fp word < 2 ^ w
        have : 2 ^ (bWord * f) ≤ 2 ^ (bWord * f + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hsum_lt : bitParallelQ f bWord fp word + packedOnes f bWord < 2 ^ (bWord * f + 1) :=
        bitParallelQ_add_packedOnes_lt hf hfp hword_lt
      have hsum_fit : Fits w (bitParallelQ f bWord fp word + packedOnes f bWord) :=
        hsum_lt.trans_le h2pow_le
      have hq_lt1 : bitParallelQ f bWord fp word < 2 ^ (bWord * f + 1) :=
        hq_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hF_lt1 : packedOnes f bWord < 2 ^ (bWord * f + 1) :=
        (packedOnes_lt_two_pow_mul (b := bWord) hf).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hx1_lt : ((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^
          bitParallelQ f bWord fp word) < 2 ^ (bWord * f + 1) :=
        Nat.xor_lt_two_pow hsum_lt hq_lt1
      have hx1_fit : Fits w ((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^
          bitParallelQ f bWord fp word) := hx1_lt.trans_le h2pow_le
      have hx2_lt : (((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^
          bitParallelQ f bWord fp word) ^^^ packedOnes f bWord) < 2 ^ (bWord * f + 1) :=
        Nat.xor_lt_two_pow hx1_lt hF_lt1
      have hx2_fit : Fits w (((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^
          bitParallelQ f bWord fp word) ^^^ packedOnes f bWord) := hx2_lt.trans_le h2pow_le
      have hr_lt : bitParallelCarryMask f bWord fp word < 2 ^ (bWord * f + 1) :=
        bitParallelCarryMask_lt hf
      have hr_fit : Fits w (bitParallelCarryMask f bWord fp word) := hr_lt.trans_le h2pow_le
      have hor_lt : (s.regs regAcc ||| bitParallelCarryMask f bWord fp word) <
          2 ^ (bWord * f + 1) := Nat.or_lt_two_pow hsAcc_lt hr_lt
      have hor_fit : Fits w (s.regs regAcc ||| bitParallelCarryMask f bWord fp word) :=
        hor_lt.trans_le h2pow_le
      have hk1_fit : Fits w (k + 1) := by
        change k + 1 < 2 ^ w
        have : B < 2 ^ w := hB_fit
        omega
      -- Step through the 10-instruction body explicitly using `ExecWithin`.
      let s1 := s.set regPtr (addr + k)
      have h1 : ExecWithin w (.op (.bin .add regPtr addrReg regIdx)) s s1 1 := by
        simpa only [BinOp.eval, hsaddr, s1] using
          ExecWithin.bin (w := w) (x := s) (f := .add) (d := regPtr)
            (i := addrReg) (j := regIdx) (by simpa only [BinOp.eval, hsaddr] using hptr_fit)
      let s2 := s1.set regW word
      have h2 : ExecWithin (B := .standard) w (.op (.load regW regPtr)) s1 s2 1 := by
        simpa only [s2, s1, Data.set_regs, Function.update_self, Data.set_mem, hsmem, word] using
          ExecWithin.load (B := .standard) (w := w) (x := s1) (d := regW) (a := regPtr)
      let s3 := s2.set regW (bitParallelQ f bWord fp word)
      have h3 : ExecWithin w (.op (.bin .xor regW regW regRepComp)) s2 s3 1 := by
        have hregs : s2.regs regW = word ∧ s2.regs regRepComp =
            bitParallelComplement f fp * packedOnes f bWord := by
          simp [s2, s1, Data.set_regs, hsRC, regW, regPtr, regRepComp]
        simpa only [BinOp.eval, hregs.1, hregs.2, hq_eq, s3] using
          ExecWithin.bin (w := w) (x := s2) (f := .xor) (d := regW)
            (i := regW) (j := regRepComp)
            (by simpa only [BinOp.eval, hregs.1, hregs.2, hq_eq] using hq_fit)
      let s4 := s3.set regTmp (bitParallelQ f bWord fp word + packedOnes f bWord)
      have h4 : ExecWithin w (.op (.bin .add regTmp regW regF)) s3 s4 1 := by
        have hregs : s3.regs regW = bitParallelQ f bWord fp word ∧
            s3.regs regF = packedOnes f bWord := by
          simp [s3, s2, s1, Data.set_regs, hsF, regW, regPtr, regF]
        simpa only [BinOp.eval, hregs.1, hregs.2, s4] using
          ExecWithin.bin (w := w) (x := s3) (f := .add) (d := regTmp)
            (i := regW) (j := regF)
            (by simpa only [BinOp.eval, hregs.1, hregs.2] using hsum_fit)
      let s5 := s4.set regTmp
        ((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^ bitParallelQ f bWord fp word)
      have h5 : ExecWithin w (.op (.bin .xor regTmp regTmp regW)) s4 s5 1 := by
        have hregs : s4.regs regTmp = bitParallelQ f bWord fp word + packedOnes f bWord ∧
            s4.regs regW = bitParallelQ f bWord fp word := by
          simp [s4, s3, s2, s1, Data.set_regs, regTmp, regW]
        simpa only [BinOp.eval, hregs.1, hregs.2, s5] using
          ExecWithin.bin (w := w) (x := s4) (f := .xor) (d := regTmp)
            (i := regTmp) (j := regW)
            (by simpa only [BinOp.eval, hregs.1, hregs.2] using hx1_fit)
      let s6 := s5.set regTmp
        (((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^
          bitParallelQ f bWord fp word) ^^^ packedOnes f bWord)
      have h6 : ExecWithin w (.op (.bin .xor regTmp regTmp regF)) s5 s6 1 := by
        have hregs : s5.regs regTmp = ((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^
            bitParallelQ f bWord fp word) ∧ s5.regs regF = packedOnes f bWord := by
          simp [s5, s4, s3, s2, s1, Data.set_regs, hsF, regTmp, regW, regPtr, regF]
        simpa only [BinOp.eval, hregs.1, hregs.2, s6] using
          ExecWithin.bin (w := w) (x := s5) (f := .xor) (d := regTmp)
            (i := regTmp) (j := regF)
            (by simpa only [BinOp.eval, hregs.1, hregs.2] using hx2_fit)
      let s7 := s6.set regTmp (bitParallelCarryMask f bWord fp word)
      have h7 : ExecWithin w (.op (.bin .and regTmp regTmp regShiftedF)) s6 s7 1 := by
        have hregs : s6.regs regTmp = (((bitParallelQ f bWord fp word + packedOnes f bWord) ^^^
            bitParallelQ f bWord fp word) ^^^ packedOnes f bWord) ∧
            s6.regs regShiftedF = 2 ^ f * packedOnes f bWord := by
          simp [s6, s5, s4, s3, s2, s1, Data.set_regs, hsSF, regTmp, regW, regPtr, regShiftedF]
        simpa only [BinOp.eval, hregs.1, hregs.2, s7, bitParallelCarryMask] using
          ExecWithin.bin (w := w) (x := s6) (f := .and) (d := regTmp)
            (i := regTmp) (j := regShiftedF)
            (by simpa only [BinOp.eval, hregs.1, hregs.2, bitParallelCarryMask] using hr_fit)
      let s8 := s7.set regAcc (s.regs regAcc ||| bitParallelCarryMask f bWord fp word)
      have h8 : ExecWithin w (.op (.bin .or regAcc regAcc regTmp)) s7 s8 1 := by
        have hregs : s7.regs regAcc = s.regs regAcc ∧
            s7.regs regTmp = bitParallelCarryMask f bWord fp word := by
          simp [s7, s6, s5, s4, s3, s2, s1, Data.set_regs, regAcc, regTmp, regW, regPtr]
        simpa only [BinOp.eval, hregs.1, hregs.2, s8] using
          ExecWithin.bin (w := w) (x := s7) (f := .or) (d := regAcc)
            (i := regAcc) (j := regTmp)
            (by simpa only [BinOp.eval, hregs.1, hregs.2] using hor_fit)
      let s9 := s8.set regTmp 1
      have h9 : ExecWithin (B := .standard) w (.op (.const regTmp 1)) s8 s9 1 :=
        ExecWithin.const (B := .standard) (w := w) (x := s8) (d := regTmp) h1_fit
      let s10 := s9.set regIdx (k + 1)
      have h10 : ExecWithin w (.op (.bin .add regIdx regIdx regTmp)) s9 s10 1 := by
        have hregs : s9.regs regIdx = k ∧ s9.regs regTmp = 1 := by
          simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, regIdx, regTmp, regAcc, regW,
            regPtr, k]
        simpa only [BinOp.eval, hregs.1, hregs.2, s10] using
          ExecWithin.bin (w := w) (x := s9) (f := .add) (d := regIdx)
            (i := regIdx) (j := regTmp)
            (by simpa only [BinOp.eval, hregs.1, hregs.2] using hk1_fit)
      have hexec : ExecWithin w (cuckooQueryLoopBody addrReg) s s10 10 := by
        unfold cuckooQueryLoopBody
        exact h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq h10))))))))
      have haddr_pres : s10.regs addrReg = addr := by
        rcases hreg_ne with rfl | rfl <;>
          simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, hsaddr, regAddr1,
            regAddr2, regIdx, regTmp, regAcc, regW, regPtr]
      refine ⟨s10, hexec, ?_, ?_⟩
      · refine ⟨?_, haddr_pres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_mem] using hsmem
        · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, hs1, regAddr1, regIdx,
            regTmp, regAcc, regW, regPtr]
        · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, hs2, regAddr2, regIdx,
            regTmp, regAcc, regW, regPtr]
        · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, hsB, regB, regIdx,
            regTmp, regAcc, regW, regPtr]
        · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, hsF, regF, regIdx,
            regTmp, regAcc, regW, regPtr]
        · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, hsSF, regShiftedF, regIdx,
            regTmp, regAcc, regW, regPtr]
        · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, hsRC, regRepComp, regIdx,
            regTmp, regAcc, regW, regPtr]
        · simpa [s10, s9, s8, Data.set_regs, regAcc, regIdx, regTmp] using hor_lt
        · have hs10_acc : s10.regs regAcc =
              (s.regs regAcc ||| bitParallelCarryMask f bWord fp word) := by
            simp [s10, s9, s8, Data.set_regs, regAcc, regIdx, regTmp]
          rw [hs10_acc, Nat.or_eq_zero_iff, hsAcc_iff]
          constructor
          · rintro ⟨⟨hx0, hall⟩, hcur⟩
            refine ⟨hx0, fun j hj => ?_⟩
            by_cases hjk : j < k
            · exact hall j hjk
            · have : j = k := by omega
              subst this
              exact hcur
          · rintro ⟨hx0, hall⟩
            exact ⟨⟨hx0, fun j hj => hall j (by omega)⟩, hall k (Nat.lt_succ_self k)⟩
      · simp [s10, Data.set_regs, k])
    (by rw [hIdx]; exact Nat.zero_le B)
    (by
      rw [hIdx]
      exact ⟨rfl, haddr, rfl, rfl, hB, hF, hSF, hRC, hAcc_lt,
        ⟨fun h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => h.1⟩⟩)
  obtain ⟨y, hy_exec, hyP, _⟩ := hloop
  rw [hIdx, Nat.sub_zero, show B * (10 + 2) + 2 = 12 * B + 2 by ring] at hy_exec
  exact ⟨y, hy_exec, hyP.1, hyP.2.2.1, hyP.2.2.2.1, hyP.2.2.2.2.1, hyP.2.2.2.2.2.1,
    hyP.2.2.2.2.2.2.1, hyP.2.2.2.2.2.2.2.1, hyP.2.2.2.2.2.2.2.2.1, hyP.2.2.2.2.2.2.2.2.2⟩

/-- **Theorem 6.1 (Bit-parallel querying in `O(B)` Word-RAM time, `main.tex:256-258`)**:
When each cell of a cuckoo filter is stored in `B` words of width `w ≥ bWord * f + 1`, with each
word packing `bWord` fingerprints of width `f` (`Cslib.DataStructure.laneGet`), the Word-RAM
program `cuckooFilterQueryCode` executes in at most `24 * B + 13` steps, leaves memory unchanged,
and sets `y.regs regOut = 1` if and only if some lane in cell 1 (`addr1 .. addr1 + B - 1`) or
cell 2 (`addr2 .. addr2 + B - 1`) equals `fp` (and `0` otherwise). -/
theorem theorem_bit_parallel_query_time {w f bWord B addr1 addr2 fp : ℕ}
    (hf : 0 < f) (hbWord : 0 < bWord) (hfp : fp < 2 ^ f) (hfit : bWord * f + 1 ≤ w)
    (hB_fit : Fits w B) (haddr1_fit : Fits w (addr1 + B)) (haddr2_fit : Fits w (addr2 + B))
    (x : Data 14)
    (hmem1 : ∀ j < B, x.mem (addr1 + j) < 2 ^ (bWord * f))
    (hmem2 : ∀ j < B, x.mem (addr2 + j) < 2 ^ (bWord * f))
    (haddr1 : x.regs regAddr1 = addr1) (haddr2 : x.regs regAddr2 = addr2)
    (hB : x.regs regB = B) (hFp : x.regs regFp = fp)
    (hAllOnes : x.regs regAllOnesLane = 2 ^ f - 1)
    (hF : x.regs regF = packedOnes f bWord)
    (hSF : x.regs regShiftedF = 2 ^ f * packedOnes f bWord) :
    ∃ y : Data 14,
      ExecWithin w cuckooFilterQueryCode x y (24 * B + 13) ∧
      y.mem = x.mem ∧
      (y.regs regOut = 0 ∨ y.regs regOut = 1) ∧
      (y.regs regOut = 1 ↔
        ∃ j < B,
          (∃ i < bWord, laneGet f (x.mem (addr1 + j)) i = fp) ∨
          (∃ i < bWord, laneGet f (x.mem (addr2 + j)) i = fp)) := by
  have h2pow_le : 2 ^ (bWord * f + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hfit
  have h0_fit : Fits w 0 := Nat.two_pow_pos w
  have h1_fit : Fits w 1 := by
    change 1 < 2 ^ w
    have : 2 ≤ 2 ^ (bWord * f + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (bWord * f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcomp_fit : Fits w (bitParallelComplement f fp) := by
    change bitParallelComplement f fp < 2 ^ w
    have hlt := bitParallelComplement_lt hfp
    have hle : 2 ^ f ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact hlt.trans_le hle
  have hrep_fit : Fits w (bitParallelComplement f fp * packedOnes f bWord) := by
    change bitParallelComplement f fp * packedOnes f bWord < 2 ^ w
    have hlt := mul_packedOnes_lt (b := bWord) (bitParallelComplement_lt hfp)
    have hle : 2 ^ (bWord * f) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    exact hlt.trans_le hle
  -- Setup: 4 instructions (`^`, `*`, `#0`, `#0`).
  let s1 := x.set regRepComp (bitParallelComplement f fp)
  have h1 : ExecWithin w (.op (.bin .xor regRepComp regFp regAllOnesLane)) x s1 1 := by
    simpa only [BinOp.eval, hFp, hAllOnes, bitParallelComplement, s1] using
      ExecWithin.bin (w := w) (x := x) (f := .xor) (d := regRepComp)
        (i := regFp) (j := regAllOnesLane)
        (by simpa only [BinOp.eval, hFp, hAllOnes, bitParallelComplement] using hcomp_fit)
  let s2 := s1.set regRepComp (bitParallelComplement f fp * packedOnes f bWord)
  have h2 : ExecWithin w (.op (.bin .mul regRepComp regRepComp regF)) s1 s2 1 := by
    have hregs : s1.regs regRepComp = bitParallelComplement f fp ∧
        s1.regs regF = packedOnes f bWord := by
      simp [s1, Data.set_regs, hF, regRepComp, regF]
    simpa only [BinOp.eval, hregs.1, hregs.2, s2] using
      ExecWithin.bin (w := w) (x := s1) (f := .mul) (d := regRepComp)
        (i := regRepComp) (j := regF)
        (by simpa only [BinOp.eval, hregs.1, hregs.2] using hrep_fit)
  let s3 := s2.set regAcc 0
  have h3 : ExecWithin (B := .standard) w (.op (.const regAcc 0)) s2 s3 1 :=
    ExecWithin.const (B := .standard) (w := w) (x := s2) (d := regAcc) h0_fit
  let s4 := s3.set regIdx 0
  have h4 : ExecWithin (B := .standard) w (.op (.const regIdx 0)) s3 s4 1 :=
    ExecWithin.const (B := .standard) (w := w) (x := s3) (d := regIdx) h0_fit
  have hs4_mem : s4.mem = x.mem := by simp [s4, s3, s2, s1, Data.set_mem]
  -- Loop 1 over cell 1 (`addr1 .. addr1 + B - 1`).
  obtain ⟨s5, h5, hs5_mem, hs5_a1, hs5_a2, hs5_B, hs5_F, hs5_SF, hs5_RC, hs5_acc_lt, hs5_acc_iff⟩ :=
    cuckooQueryLoop_exec (Or.inl rfl) hf hfp hfit hB_fit haddr1_fit
      (x := s4) (by simpa only [hs4_mem] using hmem1)
      (by simp [s4, s3, s2, s1, Data.set_regs, haddr1, regAddr1, regIdx, regAcc, regRepComp])
      (by simp [s4, s3, s2, s1, Data.set_regs, hB, regB, regIdx, regAcc, regRepComp])
      (by simp [s4, s3, s2, s1, Data.set_regs, hF, regF, regIdx, regAcc, regRepComp])
      (by simp [s4, s3, s2, s1, Data.set_regs, hSF, regShiftedF, regIdx, regAcc, regRepComp])
      (by simp [s4, s3, s2, s1, Data.set_regs, regRepComp, regIdx, regAcc])
      (by simp [s4, Data.set_regs, regIdx])
      (by simp [s4, s3, Data.set_regs, regAcc, regIdx])
  -- Reset `regIdx ← #0` before loop 2.
  let s6 := s5.set regIdx 0
  have h6 : ExecWithin (B := .standard) w (.op (.const regIdx 0)) s5 s6 1 :=
    ExecWithin.const (B := .standard) (w := w) (x := s5) (d := regIdx) h0_fit
  have hs6_mem : s6.mem = x.mem := by simpa only [s6, Data.set_mem, hs4_mem] using hs5_mem
  have hs5_a2_eq : s5.regs regAddr2 = addr2 := by
    rw [hs5_a2]
    simp [s4, s3, s2, s1, Data.set_regs, haddr2, regAddr2, regIdx, regAcc, regRepComp]
  -- Loop 2 over cell 2 (`addr2 .. addr2 + B - 1`).
  obtain ⟨s7, h7, hs7_mem, _, _, _, _, _, _, _, hs7_acc_iff⟩ :=
    cuckooQueryLoop_exec (Or.inr rfl) hf hfp hfit hB_fit haddr2_fit
      (x := s6) (by simpa only [hs6_mem] using hmem2)
      (by simp [s6, Data.set_regs, hs5_a2_eq, regAddr2, regIdx])
      (by simp [s6, Data.set_regs, hs5_B, regB, regIdx])
      (by simp [s6, Data.set_regs, hs5_F, regF, regIdx])
      (by simp [s6, Data.set_regs, hs5_SF, regShiftedF, regIdx])
      (by simp [s6, Data.set_regs, hs5_RC, regRepComp, regIdx])
      (by simp [s6, Data.set_regs, regIdx])
      (by simpa [s6, Data.set_regs, regAcc, regIdx] using hs5_acc_lt)
  -- Final test: `regTmp ← #0; if regAcc = regTmp then [regOut ← #0] else [regOut ← #1]`.
  let s8 := s7.set regTmp 0
  have h8 : ExecWithin (B := .standard) w (.op (.const regTmp 0)) s7 s8 1 :=
    ExecWithin.const (B := .standard) (w := w) (x := s7) (d := regTmp) h0_fit
  have hacc_zero_iff : s7.regs regAcc = 0 ↔
      (∀ j < B, ∀ i < bWord, laneGet f (x.mem (addr1 + j)) i ≠ fp) ∧
      (∀ j < B, ∀ i < bWord, laneGet f (x.mem (addr2 + j)) i ≠ fp) := by
    rw [hs7_acc_iff]
    have hs6_acc : s6.regs regAcc = s5.regs regAcc := by simp [s6, Data.set_regs, regAcc, regIdx]
    have hs4_acc : s4.regs regAcc = 0 := by simp [s4, s3, Data.set_regs, regAcc, regIdx]
    rw [hs6_acc, hs5_acc_iff, hs4_acc, hs4_mem, hs6_mem]
    simp only [true_and, bitParallelCarryMask_eq_zero_iff hf hfp]
  have hs8_acc : s8.regs regAcc = s7.regs regAcc := by simp [s8, Data.set_regs, regAcc, regTmp]
  have hs8_tmp : s8.regs regTmp = 0 := by simp [s8, Data.set_regs, regTmp]
  have hbranch : ∃ y : Data 14,
      ExecWithin (B := .standard) w
        (.branch (.eq regAcc regTmp) (.op (.const regOut 0)) (.op (.const regOut 1)))
        s8 y 3 ∧
      y.mem = x.mem ∧
      (y.regs regOut = 0 ∨ y.regs regOut = 1) ∧
      (y.regs regOut = 1 ↔ s7.regs regAcc ≠ 0) := by
    by_cases hzero : s7.regs regAcc = 0
    · refine ⟨s8.set regOut 0, ?_, ?_, Or.inl (by simp [Data.set_regs]), ?_⟩
      · exact (ExecWithin.branch_pos (by simp [Cond.holds_eq, hs8_acc, hs8_tmp, hzero])
          (ExecWithin.const (B := .standard) (w := w) (x := s8) (d := regOut) h0_fit)).mono
            (by omega)
      · simpa only [Data.set_mem, s8, hs6_mem] using hs7_mem
      · simp [Data.set_regs, hzero]
    · refine ⟨s8.set regOut 1, ?_, ?_, Or.inr (by simp [Data.set_regs]), ?_⟩
      · exact ExecWithin.branch_neg (by simp [Cond.holds_eq, hs8_acc, hs8_tmp, hzero])
          (ExecWithin.const (B := .standard) (w := w) (x := s8) (d := regOut) h1_fit)
      · simpa only [Data.set_mem, s8, hs6_mem] using hs7_mem
      · simp [Data.set_regs, hzero]
  obtain ⟨y, h9, hy_mem, hy_bit, hy_one⟩ := hbranch
  have htotal : ExecWithin w cuckooFilterQueryCode x y (24 * B + 13) := by
    unfold cuckooFilterQueryCode
    have hseq := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9)))))))
    exact hseq.mono (by omega)
  refine ⟨y, htotal, hy_mem, hy_bit, ?_⟩
  rw [hy_one, ne_eq, hacc_zero_iff]
  push Not
  constructor
  · intro h
    by_cases h1m : ∃ j < B, ∃ i < bWord, laneGet f (x.mem (addr1 + j)) i = fp
    · obtain ⟨j, hjB, i, hib, heq⟩ := h1m
      exact ⟨j, hjB, Or.inl ⟨i, hib, heq⟩⟩
    · push Not at h1m
      obtain ⟨j, hjB, i, hib, heq⟩ := h h1m
      exact ⟨j, hjB, Or.inr ⟨i, hib, heq⟩⟩
  · rintro ⟨j, hjB, (⟨i, hib, heq⟩ | ⟨i, hib, heq⟩)⟩ h1m
    · exact absurd heq (h1m j hjB i hib)
    · exact ⟨j, hjB, i, hib, heq⟩

/-- **Non-degenerate joint-hypothesis witness for Theorem 6.1**: with `f = 4`, `bWord = 4`
fingerprints per word, `B = 2` words per cell (`b = 8` slots/cell), word size `w = 20 ≥ 17`,
cell 1 at addresses `10..11`, cell 2 at `20..21`, and query fingerprint `fp = 5` matching lane `2`
of word `1` in cell 2, `cuckooFilterQueryCode` executes in `≤ 61` steps and outputs `1` (and
`bitParallelFirstMatch` isolates `2 ^ 8 = 256`). -/
theorem witness_bitParallel_theorem5 :
    let w : ℕ := 20
    let f : ℕ := 4
    let bWord : ℕ := 4
    let B : ℕ := 2
    let fp : ℕ := 5
    let wordHit : ℕ := 3 + 7 * 2 ^ 4 + 5 * 2 ^ 8 + 11 * 2 ^ 12
    let mem : ℕ → ℕ := fun a => if a = 21 then wordHit else 0
    let regs : Fin 14 → ℕ := fun i =>
      match i.1 with
      | 0 => 10
      | 1 => 20
      | 2 => B
      | 3 => fp
      | 4 => 2 ^ f - 1
      | 5 => packedOnes f bWord
      | 6 => 2 ^ f * packedOnes f bWord
      | _ => 0
    let x : Data 14 := ⟨regs, mem⟩
    (∃ y : Data 14, ExecWithin w cuckooFilterQueryCode x y (24 * B + 13) ∧ y.regs regOut = 1) ∧
    bitParallelFirstMatch w f (bitParallelCarryMask f bWord fp wordHit) = 2 ^ (2 * f) := by
  intro w f bWord B fp wordHit mem regs x
  have hwordHit_lt : wordHit < 2 ^ (bWord * f) := by decide
  have hlane2 : laneGet f wordHit 2 = fp := by decide
  have hlane0 : laneGet f wordHit 0 ≠ fp := by decide
  have hlane1 : laneGet f wordHit 1 ≠ fp := by decide
  constructor
  · obtain ⟨y, hexec, _, _, hiff⟩ := theorem_bit_parallel_query_time (w := w) (f := f)
      (bWord := bWord) (B := B) (addr1 := 10) (addr2 := 20) (fp := fp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      x
      (fun j hj => by
        have : 10 + j ≠ 21 := by omega
        simp [x, mem, this])
      (fun j hj => by
        by_cases hj1 : j = 1
        · subst hj1; simpa [x, mem] using hwordHit_lt
        · have : 20 + j ≠ 21 := by omega
          simp [x, mem, this])
      rfl rfl rfl rfl rfl rfl rfl
    refine ⟨y, hexec, hiff.mpr ⟨1, by decide, Or.inr ⟨2, by decide, ?_⟩⟩⟩
    simpa [x, mem] using hlane2
  · exact bitParallelFirstMatch_eq_pow (by decide) (by decide) (by decide) (by decide) hlane2
      (fun j hj => by
        interval_cases j
        · exact hlane0
        · exact hlane1)

end Papers.arxiv_1604_06067
