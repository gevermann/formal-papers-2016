module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Muła, Nathan Kurz, Daniel Lemire,
   "Faster Population Counts Using AVX2 Instructions", arXiv:1611.07612,
   https://arxiv.org/abs/1611.07612, DOI: https://doi.org/10.1093/comjnl/bxx046. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_07612.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.BitVec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar Population Count Algorithms (`arXiv:1611.07612`, Section 2)

Formalization of all scalar population-count algorithms from Section 2 (`main.tex:196-380`):

- Bit-by-bit loop (`main.tex:198`).
- 4-bit tree of adders (`Fig. 1`, `fig:tree-of-adders`, `main.tex:201-232`).
- 64-bit naive tree of adders (`Fig. 2`, `fig:tradd`, `main.tex:236-258`).
- Wilkes–Wheeler–Gill (WWG) 64-bit algorithm and all three proof steps
  (`Fig. 3`, `fig:wwg`, `main.tex:261-294`).
- Wegner's lowest-set-bit-clearing algorithm and high-density negation optimization
  (`Fig. 4`, `fig:wegner`, `main.tex:297-322`).
- Tabulation on `k`-bit subwords and the lookup/memory tradeoff (`main.tex:325-330`).
- Lauradoux's 12-word merged tree-of-adders (`Fig. 5`, `fig:lauradoux`, `main.tex:333-379`),
  including a compiling counterexample showing that the literal C listing at `main.tex:373-374`
  omits the final 32-bit mask `&&& 0x00000000FFFFFFFF`, an exact characterization of the raw
  output, and the sharp masked repair.

## Main definitions

- `Papers.arxiv_1611_07612.laneNat`: `j`-th `k`-bit lane value of a bit vector.
- `Papers.arxiv_1611_07612.naiveBitLoop64`: bit-by-bit population count.
- `Papers.arxiv_1611_07612.treeOfAdders4`, `Papers.arxiv_1611_07612.naiveTreeOfAdders64`:
  4-bit and 64-bit tree-of-adders functions.
- `Papers.arxiv_1611_07612.wwg64`: Wilkes–Wheeler–Gill 64-bit population count.
- `Papers.arxiv_1611_07612.wegner`: Wegner's `x &= x - 1` population count.
- `Papers.arxiv_1611_07612.tabulatedPopcount`: `k`-bit table-lookup population count.
- `Papers.arxiv_1611_07612.lauradoux12Raw`, `Papers.arxiv_1611_07612.lauradoux12`:
  literal `Fig. 5` Lauradoux function and its 32-bit masked repair.

## Main results

- `Papers.arxiv_1611_07612.naiveBitLoop64_eq_popcount`
- `Papers.arxiv_1611_07612.treeOfAdders4_eq_popcount`
- `Papers.arxiv_1611_07612.naiveTreeOfAdders64_eq_popcount`
- `Papers.arxiv_1611_07612.wwg_two_bit_cases`
- `Papers.arxiv_1611_07612.wwg64_eq_popcount`
- `Papers.arxiv_1611_07612.wegner_eq_popcount`
- `Papers.arxiv_1611_07612.tabulatedPopcount_eq_popcount`
- `Papers.arxiv_1611_07612.lauradoux12Raw_counterexample`
- `Papers.arxiv_1611_07612.lauradoux12Raw_exact`
- `Papers.arxiv_1611_07612.lauradoux12_eq_popcount`
-/

public section

namespace Papers.arxiv_1611_07612

/-! ### General SWAR (lane-parallel) arithmetic helpers -/

/-- Value of the `j`-th `k`-bit lane of a `w`-bit word, as a natural number `< 2 ^ k`. -/
def laneNat {w : ℕ} (k : ℕ) (x : BitVec w) (j : ℕ) : ℕ :=
  (BitVec.extractLsb' (j * k) k x).toNat

/-- Every `k`-bit lane value is strictly less than `2 ^ k`. -/
theorem laneNat_lt {w : ℕ} (k : ℕ) (x : BitVec w) (j : ℕ) : laneNat k x j < 2 ^ k := by
  unfold laneNat
  exact BitVec.isLt _

/-- Express `laneNat k x j` via `toNat`, division, and modulo. -/
theorem laneNat_eq_div_mod {w : ℕ} (k : ℕ) (x : BitVec w) (j : ℕ) :
    laneNat k x j = (x.toNat / 2 ^ (j * k)) % 2 ^ k := by
  unfold laneNat
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- Two `(m * k)`-bit words with identical `k`-bit lanes are equal. -/
theorem bitVec_eq_of_laneNat_eq {m k : ℕ} {x y : BitVec (m * k)}
    (h : ∀ j : Fin m, laneNat k x j.val = laneNat k y j.val) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    omega
  have hj : i / k < m := (Nat.div_lt_iff_lt_mul hk).2 hi
  have hr : i % k < k := Nat.mod_lt i hk
  have hlane := h ⟨i / k, hj⟩
  unfold laneNat at hlane
  have hbit := congrArg (fun v : ℕ ↦ v.testBit (i % k)) hlane
  simp only [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', decide_eq_true hr,
    Bool.true_and] at hbit
  have hidx : i / k * k + i % k = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i k
  simpa [hidx] using hbit

private theorem getLsbD_eq_false_of_ge {w i : ℕ} (x : BitVec w) (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow
    (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem base_sum_lt (B : ℕ) (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ j < m, f j < B) → ∑ j ∈ Finset.range m, f j * B ^ j < B ^ m := by
  intro m hf
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlt := ih (fun j hj ↦ hf j (by omega))
    have hfm := hf m (by omega)
    have h1 : ∑ j ∈ Finset.range m, f j * B ^ j + f m * B ^ m <
        B ^ m + f m * B ^ m := Nat.add_lt_add_right hlt _
    have h2 : B ^ m + f m * B ^ m = (f m + 1) * B ^ m := by ring
    have h3 : (f m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ hfm
    have h4 : B * B ^ m = B ^ m * B := Nat.mul_comm _ _
    omega

private theorem base_digit_unique (B : ℕ) (hB : 0 < B) (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ j < m, f j < B) → ∀ j < m,
      (∑ i ∈ Finset.range m, f i * B ^ i) / B ^ j % B = f j := by
  intro m hf j hj
  have hsplit : ∑ i ∈ Finset.range m, f i * B ^ i =
      ∑ i ∈ Finset.range j, f i * B ^ i +
        f j * B ^ j +
        (∑ r ∈ Finset.range (m - (j + 1)), f (j + 1 + r) * B ^ r) * B ^ (j + 1) := by
    have h1 : m = j + (m - j) := by omega
    have h2 : m - j = 1 + (m - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, h2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, Nat.add_zero]
    rw [← Nat.add_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hidx : j + (1 + r) = j + 1 + r := by omega
    have hpow : B ^ (j + 1 + r) = B ^ r * B ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hidx, hpow, Nat.mul_assoc]
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range j, f i * B ^ i
  set hi := ∑ r ∈ Finset.range (m - (j + 1)), f (j + 1 + r) * B ^ r
  have hlo : lo < B ^ j := base_sum_lt B f j (fun i hi' ↦ hf i (by omega))
  have hBj : 0 < B ^ j := pow_pos hB j
  have hrew : lo + f j * B ^ j + hi * B ^ (j + 1) = lo + (f j + hi * B) * B ^ j := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hBj, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf j hj)]

private theorem toNat_eq_sum_laneNat (m k : ℕ) (x : BitVec (m * k)) :
    x.toNat = ∑ j ∈ Finset.range m, laneNat k x j * (2 ^ k) ^ j := by
  have hgen : ∀ (n : ℕ) (v : ℕ), v < (2 ^ k) ^ n →
      v = ∑ j ∈ Finset.range n, ((v / (2 ^ k) ^ j) % 2 ^ k) * (2 ^ k) ^ j := by
    intro n
    induction n with
    | zero =>
      intro v hv
      simp only [pow_zero, Nat.lt_one_iff] at hv
      simp [hv]
    | succ n ih =>
      intro v hv
      have hdiv : v / 2 ^ k < (2 ^ k) ^ n := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
        simpa [pow_succ, Nat.mul_comm] using hv
      have hrec := ih (v / 2 ^ k) hdiv
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, Nat.mul_one]
      have hshift :
          ∑ j ∈ Finset.range n, (v / (2 ^ k) ^ (j + 1) % 2 ^ k) * (2 ^ k) ^ (j + 1) =
            (∑ j ∈ Finset.range n, ((v / 2 ^ k) / (2 ^ k) ^ j % 2 ^ k) * (2 ^ k) ^ j) *
              2 ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ', Nat.div_div_eq_div_mul]
        ring
      rw [hshift, ← hrec, Nat.mul_comm, Nat.div_add_mod]
  have hpow : (2 ^ k) ^ m = 2 ^ (m * k) := by rw [← pow_mul, Nat.mul_comm]
  have hlt : x.toNat < (2 ^ k) ^ m := by
    rw [hpow]
    exact x.isLt
  have h := hgen m x.toNat hlt
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hjpow : (2 ^ k) ^ j = 2 ^ (j * k) := by rw [← pow_mul, Nat.mul_comm]
  rw [laneNat_eq_div_mod, hjpow]

/-- No-carry lane addition: if `laneNat k a j + laneNat k b j < 2 ^ k` for every lane `j < m`,
then `a + b` adds each lane independently without carry or wraparound. -/
theorem laneNat_add_of_lt {m k : ℕ} {a b : BitVec (m * k)}
    (hlt : ∀ j < m, laneNat k a j + laneNat k b j < 2 ^ k) :
    ∀ j < m, laneNat k (a + b) j = laneNat k a j + laneNat k b j := by
  have hsum : a.toNat + b.toNat =
      ∑ j ∈ Finset.range m, (laneNat k a j + laneNat k b j) * (2 ^ k) ^ j := by
    rw [toNat_eq_sum_laneNat m k a, toNat_eq_sum_laneNat m k b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hpowm : 2 ^ (m * k) = (2 ^ k) ^ m := by rw [← pow_mul, Nat.mul_comm]
  have hnoov : a.toNat + b.toNat < 2 ^ (m * k) := by
    rw [hsum, hpowm]
    exact base_sum_lt (2 ^ k) (fun j ↦ laneNat k a j + laneNat k b j) m hlt
  intro j hj
  rw [laneNat_eq_div_mod, BitVec.toNat_add, Nat.mod_eq_of_lt hnoov, hsum]
  have hpow : 2 ^ (j * k) = (2 ^ k) ^ j := by rw [← pow_mul, Nat.mul_comm]
  rw [hpow]
  exact base_digit_unique (2 ^ k) (Nat.two_pow_pos k)
    (fun i ↦ laneNat k a i + laneNat k b i) m hlt j hj

/-- No-borrow lane subtraction: if `laneNat k b j ≤ laneNat k a j` for every lane `j < m`,
then `a - b` subtracts each lane independently without borrow. -/
theorem laneNat_sub_of_le {m k : ℕ} {a b : BitVec (m * k)}
    (hle : ∀ j < m, laneNat k b j ≤ laneNat k a j) :
    ∀ j < m, laneNat k (a - b) j = laneNat k a j - laneNat k b j := by
  set dNat := ∑ j ∈ Finset.range m, (laneNat k a j - laneNat k b j) * (2 ^ k) ^ j
  have hd_lt : ∀ j < m, laneNat k a j - laneNat k b j < 2 ^ k := fun j _ ↦
    lt_of_le_of_lt (Nat.sub_le _ _) (laneNat_lt k a j)
  have hpowm : 2 ^ (m * k) = (2 ^ k) ^ m := by rw [← pow_mul, Nat.mul_comm]
  have hd_bound : dNat < 2 ^ (m * k) := by
    rw [hpowm]
    exact base_sum_lt (2 ^ k) (fun j ↦ laneNat k a j - laneNat k b j) m hd_lt
  set d : BitVec (m * k) := BitVec.ofNat (m * k) dNat
  have hd_lane : ∀ j < m, laneNat k d j = laneNat k a j - laneNat k b j := by
    intro j hj
    rw [laneNat_eq_div_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_bound]
    have hpow : 2 ^ (j * k) = (2 ^ k) ^ j := by rw [← pow_mul, Nat.mul_comm]
    rw [hpow]
    exact base_digit_unique (2 ^ k) (Nat.two_pow_pos k)
      (fun i ↦ laneNat k a i - laneNat k b i) m hd_lt j hj
  have hdb : d + b = a := by
    apply bitVec_eq_of_laneNat_eq (m := m) (k := k)
    intro j
    rw [laneNat_add_of_lt (fun i hi ↦ by
      rw [hd_lane i hi, Nat.sub_add_cancel (hle i hi)]
      exact laneNat_lt k a i) j.val j.isLt, hd_lane j.val j.isLt,
      Nat.sub_add_cancel (hle j.val j.isLt)]
  have hsub : a - b = d := by
    rw [← hdb]
    exact add_sub_cancel_right d b
  intro j hj
  rw [hsub, hd_lane j hj]

/-- Exact lane formula for masking a `2 * s`-bit lane to its lower `s` bits. -/
private theorem laneNat_and_lowMask {w s : ℕ} (x mask : BitVec w) (j : ℕ)
    (hmask : BitVec.extractLsb' (j * (2 * s)) (2 * s) mask =
      BitVec.ofNat (2 * s) (2 ^ s - 1)) :
    laneNat (2 * s) (x &&& mask) j = laneNat s x (2 * j) := by
  unfold laneNat
  have hbit : BitVec.extractLsb' (j * (2 * s)) (2 * s) (x &&& mask) =
      BitVec.setWidth (2 * s) (BitVec.extractLsb' (2 * j * s) s x) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    have hm := congrArg (fun v : BitVec (2 * s) ↦ v.getLsbD i) hmask
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and] at hm
    rw [hm, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_ofNat, decide_eq_true hi,
      Bool.true_and, Nat.testBit_two_pow_sub_one]
    by_cases his : i < s
    · simp only [decide_eq_true his, Bool.and_true, BitVec.getLsbD_extractLsb', Bool.true_and]
      congr 1
      ring
    · simp [his]
  rw [hbit, BitVec.toNat_setWidth]
  have hlt : (BitVec.extractLsb' (2 * j * s) s x).toNat < 2 ^ (2 * s) :=
    lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.mod_eq_of_lt hlt

/-- Exact lane formula for shifting right by `s` bits and masking each `2 * s`-bit lane
to its lower `s` bits. -/
private theorem laneNat_shr_and_lowMask {w s : ℕ} (x mask : BitVec w) (j : ℕ)
    (hmask : BitVec.extractLsb' (j * (2 * s)) (2 * s) mask =
      BitVec.ofNat (2 * s) (2 ^ s - 1)) :
    laneNat (2 * s) ((x >>> s) &&& mask) j = laneNat s x (2 * j + 1) := by
  rw [laneNat_and_lowMask (x >>> s) mask j hmask]
  unfold laneNat
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    decide_eq_true hi, Bool.true_and, Bool.true_and]
  have hidx : s + (2 * j * s + i) = (2 * j + 1) * s + i := by ring
  rw [hidx]

/-- Generic SWAR pair-merge step: `(y &&& mask) + ((y >>> s) &&& mask)` sums adjacent `s`-bit
sub-lanes into `2 * s`-bit lanes whenever each pair sum is `< 2 ^ (2 * s)`. -/
private theorem laneNat_merge_halves {m s : ℕ} (y mask : BitVec (m * (2 * s)))
    (hmask : ∀ j < m, BitVec.extractLsb' (j * (2 * s)) (2 * s) mask =
      BitVec.ofNat (2 * s) (2 ^ s - 1))
    (hlt : ∀ j < m, laneNat s y (2 * j) + laneNat s y (2 * j + 1) < 2 ^ (2 * s)) :
    ∀ j < m, laneNat (2 * s) ((y &&& mask) + ((y >>> s) &&& mask)) j =
      laneNat s y (2 * j) + laneNat s y (2 * j + 1) := by
  intro j hj
  have hlo : ∀ i < m, laneNat (2 * s) (y &&& mask) i = laneNat s y (2 * i) := fun i hi ↦
    laneNat_and_lowMask (s := s) y mask i (hmask i hi)
  have hhi : ∀ i < m, laneNat (2 * s) ((y >>> s) &&& mask) i = laneNat s y (2 * i + 1) :=
    fun i hi ↦ laneNat_shr_and_lowMask (s := s) y mask i (hmask i hi)
  have hadd := laneNat_add_of_lt (m := m) (k := 2 * s) (a := y &&& mask)
    (b := (y >>> s) &&& mask) (fun i hi ↦ by rw [hlo i hi, hhi i hi]; exact hlt i hi) j hj
  rw [hadd, hlo j hj, hhi j hj]

/-- Exact lane formula for `(x + (x >>> s)) &&& mask` when every `s`-bit sub-lane of `x` is
strictly below `2 ^ (s - 1)` (so `s`-bit lane addition never carries across sub-lane boundaries). -/
private theorem laneNat_add_shr_and_lowMask {m s : ℕ} (hs : 0 < s) (x mask : BitVec (m * (2 * s)))
    (hx : ∀ r < 2 * m, laneNat s x r < 2 ^ (s - 1))
    (hmask : ∀ j < m, BitVec.extractLsb' (j * (2 * s)) (2 * s) mask =
      BitVec.ofNat (2 * s) (2 ^ s - 1)) :
    ∀ j < m, laneNat (2 * s) ((x + (x >>> s)) &&& mask) j =
      laneNat s x (2 * j) + laneNat s x (2 * j + 1) := by
  have hw : m * (2 * s) = (2 * m) * s := by ring
  let x' : BitVec ((2 * m) * s) := x.cast hw
  have hcast_lane : ∀ (v : BitVec (m * (2 * s))) (r : ℕ),
      laneNat s (v.cast hw) r = laneNat s v r := by
    intro v r
    unfold laneNat
    congr 1
  have hshr_lane : ∀ r < 2 * m, laneNat s (x >>> s) r =
      if r + 1 < 2 * m then laneNat s x (r + 1) else 0 := by
    intro r hr
    unfold laneNat
    split_ifs with hlt
    · congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
        decide_eq_true hi, Bool.true_and, Bool.true_and]
      have hidx : s + (r * s + i) = (r + 1) * s + i := by ring
      rw [hidx]
    · have hzero : BitVec.extractLsb' (r * s) s (x >>> s) = 0#s := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
          decide_eq_true hi, Bool.true_and]
        have hge : m * (2 * s) ≤ s + (r * s + i) := by
          have hr1 : 2 * m ≤ r + 1 := by omega
          nlinarith
        exact getLsbD_eq_false_of_ge x hge
      rw [hzero, BitVec.toNat_zero]
  have hadd_s : ∀ r < 2 * m,
      laneNat s (x + (x >>> s)) r =
        laneNat s x r + if r + 1 < 2 * m then laneNat s x (r + 1) else 0 := by
    intro r hr
    have hlt' : ∀ t < 2 * m, laneNat s x' t + laneNat s ((x >>> s).cast hw) t < 2 ^ s := by
      intro t ht
      rw [hcast_lane, hcast_lane, hshr_lane t ht]
      have h1 := hx t ht
      have hpow2 : 2 ^ (s - 1) + 2 ^ (s - 1) = 2 ^ s := by
        have : s = (s - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        omega
      split_ifs with ht1
      · have h2 := hx (t + 1) ht1
        omega
      · omega
    have hstep := laneNat_add_of_lt (m := 2 * m) (k := s) (a := x')
      (b := (x >>> s).cast hw) hlt' r hr
    have hcast_add : x' + (x >>> s).cast hw = (x + (x >>> s)).cast hw := by
      apply BitVec.eq_of_toNat_eq
      simp [x', hw]
    rw [hcast_add, hcast_lane, hcast_lane, hcast_lane, hshr_lane r hr] at hstep
    exact hstep
  intro j hj
  rw [laneNat_and_lowMask (x + (x >>> s)) mask j (hmask j hj), hadd_s (2 * j) (by omega)]
  have hlt2 : 2 * j + 1 < 2 * m := by omega
  simp [hlt2]

private theorem mask64_extract_c1 (j : ℕ) (hj : j < 32) :
    BitVec.extractLsb' (j * 2) 2 (0x5555555555555555#64) = BitVec.ofNat 2 1 := by
  interval_cases j <;> rfl

private theorem mask64_extract_c2 (j : ℕ) (hj : j < 16) :
    BitVec.extractLsb' (j * 4) 4 (0x3333333333333333#64) = BitVec.ofNat 4 3 := by
  interval_cases j <;> rfl

private theorem mask64_extract_c4 (j : ℕ) (hj : j < 8) :
    BitVec.extractLsb' (j * 8) 8 (0x0F0F0F0F0F0F0F0F#64) = BitVec.ofNat 8 15 := by
  interval_cases j <;> rfl

private theorem mask64_extract_c8 (j : ℕ) (hj : j < 4) :
    BitVec.extractLsb' (j * 16) 16 (0x00FF00FF00FF00FF#64) = BitVec.ofNat 16 255 := by
  interval_cases j <;> rfl

private theorem mask64_extract_c16 (j : ℕ) (hj : j < 2) :
    BitVec.extractLsb' (j * 32) 32 (0x0000FFFF0000FFFF#64) = BitVec.ofNat 32 65535 := by
  interval_cases j <;> rfl

private theorem mask64_extract_c32 (j : ℕ) (hj : j < 1) :
    BitVec.extractLsb' (j * 64) 64 (0x00000000FFFFFFFF#64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by
  interval_cases j
  rfl

/-- Merging two adjacent `s`-bit lane popcounts into a `2 * s`-bit lane popcount. -/
private theorem popcount_extractLsb'_double {w : ℕ} (s : ℕ) (x : BitVec w) (j : ℕ) :
    popcount (BitVec.extractLsb' (j * (2 * s)) (2 * s) x) =
      popcount (BitVec.extractLsb' (2 * j * s) s x) +
        popcount (BitVec.extractLsb' ((2 * j + 1) * s) s x) := by
  simp only [popcount_eq_sum_range]
  have hrange : Finset.range (2 * s) = Finset.range (s + s) := by congr 1; omega
  rw [hrange, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi2 : i < 2 * s := by omega
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      decide_eq_true hi2, decide_eq_true hi, Bool.true_and, Bool.true_and]
    have hidx : j * (2 * s) + i = 2 * j * s + i := by ring
    rw [hidx]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi2 : s + i < 2 * s := by omega
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      decide_eq_true hi2, decide_eq_true hi, Bool.true_and, Bool.true_and]
    have hidx : j * (2 * s) + (s + i) = (2 * j + 1) * s + i := by ring
    rw [hidx]

/-! ### 1. Bit-by-bit loop (`main.tex:198`) -/

/-- Conceptual bit-by-bit population count (`main.tex:198`):
`count += (word >> i) & 1` for `i = 0, ..., 63`. -/
def naiveBitLoop64 (word : BitVec 64) : ℕ :=
  ∑ i ∈ Finset.range 64, ((word >>> i) &&& 1#64).toNat

/-- Correctness of the naive bit-by-bit loop (`main.tex:198`). -/
theorem naiveBitLoop64_eq_popcount (word : BitVec 64) :
    naiveBitLoop64 word = popcount word := by
  unfold naiveBitLoop64
  rw [popcount_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have heq : ((word >>> i) &&& 1#64) =
      if word.getLsbD i then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · cases word.getLsbD i <;> simp
    · have h1 : (1#64 : BitVec 64).getLsbD b = false := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and]
        cases b with
        | zero => omega
        | succ b' => simp [Nat.testBit_succ]
      cases word.getLsbD i <;> simp [h1]
  rw [heq]
  cases word.getLsbD i <;> rfl

/-! ### 2. 4-bit Tree of Adders (`Fig. 1`, `main.tex:201-232`) -/

/-- Two-step tree-of-adders population count on a 4-bit word (`Fig. 1`, `main.tex:228-231`). -/
def treeOfAdders4 (x : BitVec 4) : BitVec 4 :=
  let y := (x &&& 0b0101#4) + ((x >>> 1) &&& 0b0101#4)
  (y &&& 0b0011#4) + ((y >>> 2) &&& 0b0011#4)

/-- Correctness of the 4-bit tree of adders (`Fig. 1`, `main.tex:228-231`). -/
theorem treeOfAdders4_eq_popcount (x : BitVec 4) :
    (treeOfAdders4 x).toNat = popcount x := by
  have hx : x = BitVec.ofNat 4 x.toNat := by simp
  rw [hx]
  have hlt : x.toNat < 16 := x.isLt
  generalize x.toNat = n at hlt
  interval_cases n <;> (rw [popcount_eq_sum_range]; decide)

/-! ### 3. 64-bit Naive Tree of Adders (`Fig. 2`, `main.tex:236-258`) -/

private abbrev c1 : BitVec 64 := 0x5555555555555555#64
private abbrev c2 : BitVec 64 := 0x3333333333333333#64
private abbrev c4 : BitVec 64 := 0x0F0F0F0F0F0F0F0F#64
private abbrev c8 : BitVec 64 := 0x00FF00FF00FF00FF#64
private abbrev c16 : BitVec 64 := 0x0000FFFF0000FFFF#64
private abbrev c32 : BitVec 64 := 0x00000000FFFFFFFF#64

/-- Naive 64-bit tree-of-adders population count (`Fig. 2`, `fig:tradd`, `main.tex:246-253`;
fixing the stray closing parenthesis typo at `main.tex:251`). -/
def naiveTreeOfAdders64 (x : BitVec 64) : BitVec 64 :=
  let x1 := (x &&& c1) + ((x >>> 1) &&& c1)
  let x2 := (x1 &&& c2) + ((x1 >>> 2) &&& c2)
  let x3 := (x2 &&& c4) + ((x2 >>> 4) &&& c4)
  let x4 := (x3 &&& c8) + ((x3 >>> 8) &&& c8)
  let x5 := (x4 &&& c16) + ((x4 >>> 16) &&& c16)
  (x5 &&& c32) + ((x5 >>> 32) &&& c32)

private theorem step1_tree64 (x : BitVec 64) (j : ℕ) (hj : j < 32) :
    laneNat 2 ((x &&& c1) + ((x >>> 1) &&& c1)) j =
      popcount (BitVec.extractLsb' (j * 2) 2 x) := by
  have h1 : ∀ r < 64, laneNat 1 x r = popcount (BitVec.extractLsb' (r * 1) 1 x) := fun r _ ↦
    (popcount_one_bit _).symm
  have hm := laneNat_merge_halves (m := 32) (s := 1) x c1 mask64_extract_c1 (fun i hi ↦ by
    rw [h1 (2 * i) (by omega), h1 (2 * i + 1) (by omega)]
    have ha := popcount_le (BitVec.extractLsb' (2 * i * 1) 1 x)
    have hb := popcount_le (BitVec.extractLsb' ((2 * i + 1) * 1) 1 x)
    omega) j hj
  rw [hm, h1 (2 * j) (by omega), h1 (2 * j + 1) (by omega), ← popcount_extractLsb'_double 1 x j]

private theorem step_tree64 {m s : ℕ} {x y mask : BitVec (m * (2 * s))}
    (hy : ∀ r < 2 * m, laneNat s y r = popcount (BitVec.extractLsb' (r * s) s x))
    (hmask : ∀ j < m, BitVec.extractLsb' (j * (2 * s)) (2 * s) mask =
      BitVec.ofNat (2 * s) (2 ^ s - 1)) :
    ∀ j < m, laneNat (2 * s) ((y &&& mask) + ((y >>> s) &&& mask)) j =
      popcount (BitVec.extractLsb' (j * (2 * s)) (2 * s) x) := by
  intro j hj
  have hlt : ∀ i < m, laneNat s y (2 * i) + laneNat s y (2 * i + 1) < 2 ^ (2 * s) := by
    intro i hi
    rw [hy (2 * i) (by omega), hy (2 * i + 1) (by omega)]
    have ha := popcount_le (BitVec.extractLsb' (2 * i * s) s x)
    have hb := popcount_le (BitVec.extractLsb' ((2 * i + 1) * s) s x)
    have hpow : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
    omega
  rw [laneNat_merge_halves y mask hmask hlt j hj,
    hy (2 * j) (by omega), hy (2 * j + 1) (by omega), ← popcount_extractLsb'_double s x j]

/-- Correctness of the naive 64-bit tree of adders (`Fig. 2`, `main.tex:236-258`). -/
theorem naiveTreeOfAdders64_eq_popcount (x : BitVec 64) :
    (naiveTreeOfAdders64 x).toNat = popcount x := by
  unfold naiveTreeOfAdders64
  set x1 := (x &&& c1) + ((x >>> 1) &&& c1)
  set x2 := (x1 &&& c2) + ((x1 >>> 2) &&& c2)
  set x3 := (x2 &&& c4) + ((x2 >>> 4) &&& c4)
  set x4 := (x3 &&& c8) + ((x3 >>> 8) &&& c8)
  set x5 := (x4 &&& c16) + ((x4 >>> 16) &&& c16)
  have h1 := step1_tree64 x
  have h2 := step_tree64 (m := 16) (s := 2) h1 mask64_extract_c2
  have h3 := step_tree64 (m := 8) (s := 4) h2 mask64_extract_c4
  have h4 := step_tree64 (m := 4) (s := 8) h3 mask64_extract_c8
  have h5 := step_tree64 (m := 2) (s := 16) h4 mask64_extract_c16
  have h6 := step_tree64 (m := 1) (s := 32) h5 mask64_extract_c32 0 (by omega)
  have hlane64 : laneNat 64 ((x5 &&& c32) + ((x5 >>> 32) &&& c32)) 0 =
      ((x5 &&& c32) + ((x5 >>> 32) &&& c32)).toNat := by
    rw [laneNat_eq_div_mod, Nat.zero_mul, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hextract : BitVec.extractLsb' 0 64 x = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [← hlane64, h6, Nat.zero_mul, hextract]

/-! ### 4. Wilkes–Wheeler–Gill (WWG) Algorithm (`Fig. 3`, `main.tex:261-294`) -/

/-- Wilkes–Wheeler–Gill 64-bit population count (`Fig. 3`, `fig:wwg`, `main.tex:268-274`). -/
def wwg64 (x : BitVec 64) : BitVec 64 :=
  let x1 := x - ((x >>> 1) &&& c1)
  let x2 := ((x1 >>> 2) &&& c2) + (x1 &&& c2)
  let x3 := (x2 + (x2 >>> 4)) &&& c4
  let x4 := x3 * 0x0101010101010101#64
  x4 >>> 56

private theorem twoBit_lane_decomp (x : BitVec 64) (j : ℕ) :
    (BitVec.extractLsb' (j * 2) 2 x).toNat =
      (BitVec.extractLsb' (2 * j * 1) 1 x).toNat +
        2 * (BitVec.extractLsb' ((2 * j + 1) * 1) 1 x).toNat := by
  have h2 := toNat_eq_sum_laneNat 2 1 (BitVec.extractLsb' (j * 2) 2 x)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, pow_zero, pow_one,
    Nat.mul_one] at h2
  have h0 : laneNat 1 (BitVec.extractLsb' (j * 2) 2 x) 0 =
      (BitVec.extractLsb' (2 * j * 1) 1 x).toNat := by
    unfold laneNat
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi2 : i < 2 := by omega
    simp [hi, hi2, Nat.mul_comm]
  have h1 : laneNat 1 (BitVec.extractLsb' (j * 2) 2 x) 1 =
      (BitVec.extractLsb' ((2 * j + 1) * 1) 1 x).toNat := by
    unfold laneNat
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi2 : 1 + i < 2 := by omega
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      decide_eq_true hi, decide_eq_true hi2, Bool.true_and, Bool.true_and, Bool.true_and]
    have hidx : j * 2 + (1 + i) = (2 * j + 1) * 1 + i := by ring
    rw [hidx]
  rw [h2, h0, h1]
  ring

/-- WWG Step 1 optimization (`main.tex:283-289`): subtracting `((x >>> 1) &&& 0x5555555555555555)`
computes the exact 2-bit population counts in parallel. -/
theorem wwg64_step1_eq (x : BitVec 64) :
    x - ((x >>> 1) &&& 0x5555555555555555#64) =
      (x &&& 0x5555555555555555#64) + ((x >>> 1) &&& 0x5555555555555555#64) := by
  have hle : ∀ j < 32, laneNat 2 ((x >>> 1) &&& c1) j ≤ laneNat 2 x j := fun j hj ↦ by
    rw [laneNat_shr_and_lowMask (s := 1) x c1 j (mask64_extract_c1 j hj)]
    unfold laneNat
    have hdec := twoBit_lane_decomp x j
    omega
  apply bitVec_eq_of_laneNat_eq (m := 32) (k := 2)
  intro j
  rw [laneNat_sub_of_le hle j.val j.isLt, step1_tree64 x j.val j.isLt,
    laneNat_shr_and_lowMask (s := 1) x c1 j.val (mask64_extract_c1 j.val j.isLt),
    popcount_extractLsb'_double 1 x j.val, popcount_one_bit, popcount_one_bit]
  unfold laneNat
  have hdec := twoBit_lane_decomp x j.val
  omega

/-- WWG Step 1 four-case 2-bit verification (`main.tex:285-288`). -/
theorem wwg_two_bit_cases :
    (0b11#2 - 0b01#2 = 2#2) ∧ (0b10#2 - 0b01#2 = 1#2) ∧
      (0b01#2 - 0b00#2 = 1#2) ∧ (0b00#2 - 0b00#2 = 0#2) := by
  decide

/-- WWG Step 4 byte-summing multiplication (`main.tex:291-293`): if every byte of `y` is at most
`8`, multiplying by `0x0101010101010101` places the sum of all 8 bytes into the top byte
`(y * 0x0101010101010101) >>> 56`. -/
theorem mul_0x0101010101010101_shr56 (y : BitVec 64)
    (hy : ∀ j < 8, laneNat 8 y j ≤ 8) :
    ((y * 0x0101010101010101#64) >>> 56).toNat = ∑ j ∈ Finset.range 8, laneNat 8 y j := by
  have hy_sum : y.toNat = ∑ j ∈ Finset.range 8, laneNat 8 y j * 256 ^ j := by
    simpa using toNat_eq_sum_laneNat 8 8 y
  have hmul_const : (0x0101010101010101#64 : BitVec 64).toNat = ∑ i ∈ Finset.range 8, 256 ^ i := by
    decide
  have hprod :
      y.toNat * (0x0101010101010101#64 : BitVec 64).toNat =
        (∑ k ∈ Finset.range 8, (∑ j ∈ Finset.range (k + 1), laneNat 8 y j) * 256 ^ k) +
          (∑ k ∈ Finset.range 7,
            (∑ j ∈ Finset.range (7 - k), laneNat 8 y (k + 1 + j)) * 256 ^ k) * 2 ^ 64 := by
    rw [hy_sum, hmul_const]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
    ring
  have hprefix_lt : ∀ k < 8, ∑ j ∈ Finset.range (k + 1), laneNat 8 y j < 256 := by
    intro k hk
    have hle : ∑ j ∈ Finset.range (k + 1), laneNat 8 y j ≤ ∑ _j ∈ Finset.range (k + 1), 8 :=
      Finset.sum_le_sum fun j hj ↦ hy j (by rw [Finset.mem_range] at hj; omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    omega
  have hlo_lt :
      ∑ k ∈ Finset.range 8, (∑ j ∈ Finset.range (k + 1), laneNat 8 y j) * 256 ^ k < 2 ^ 64 := by
    have : (256 : ℕ) ^ 8 = 2 ^ 64 := by norm_num
    rw [← this]
    exact base_sum_lt 256 (fun k ↦ ∑ j ∈ Finset.range (k + 1), laneNat 8 y j) 8 hprefix_lt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hprod,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
  have hdiv := base_digit_unique 256 (by omega)
    (fun k ↦ ∑ j ∈ Finset.range (k + 1), laneNat 8 y j) 8 hprefix_lt 7 (by omega)
  have h56 : (2 : ℕ) ^ 56 = 256 ^ 7 := by norm_num
  have hlt256 : (∑ k ∈ Finset.range 8,
      (∑ j ∈ Finset.range (k + 1), laneNat 8 y j) * 256 ^ k) / 256 ^ 7 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    have : 256 * 256 ^ 7 = 2 ^ 64 := by norm_num
    omega
  rw [h56, ← Nat.mod_eq_of_lt hlt256, hdiv]

/-- Correctness of the Wilkes–Wheeler–Gill 64-bit algorithm (`Fig. 3`, `main.tex:261-294`). -/
theorem wwg64_eq_popcount (x : BitVec 64) : (wwg64 x).toNat = popcount x := by
  unfold wwg64
  rw [wwg64_step1_eq]
  set x1 := (x &&& c1) + ((x >>> 1) &&& c1)
  set x2 := ((x1 >>> 2) &&& c2) + (x1 &&& c2)
  set x3 := (x2 + (x2 >>> 4)) &&& c4
  have h1 := step1_tree64 x
  have h2 : ∀ j < 16, laneNat 4 x2 j = popcount (BitVec.extractLsb' (j * 4) 4 x) := by
    intro j hj
    have hcomm : x2 = (x1 &&& c2) + ((x1 >>> 2) &&& c2) := add_comm _ _
    rw [hcomm]
    exact step_tree64 (m := 16) (s := 2) h1 mask64_extract_c2 j hj
  have h2_lt : ∀ r < 16, laneNat 4 x2 r < 2 ^ (4 - 1) := fun r hr ↦ by
    rw [h2 r hr]
    have := popcount_le (BitVec.extractLsb' (r * 4) 4 x)
    omega
  have h3 : ∀ j < 8, laneNat 8 x3 j = popcount (BitVec.extractLsb' (j * 8) 8 x) := fun j hj ↦ by
    have hstep := laneNat_add_shr_and_lowMask (m := 8) (s := 4) (by omega) x2 c4 h2_lt
      mask64_extract_c4 j hj
    rw [hstep, h2 (2 * j) (by omega), h2 (2 * j + 1) (by omega),
      ← popcount_extractLsb'_double 4 x j]
  have h3_le : ∀ j < 8, laneNat 8 x3 j ≤ 8 := fun j hj ↦ by
    rw [h3 j hj]
    exact popcount_le _
  rw [mul_0x0101010101010101_shr56 x3 h3_le, popcount_extractLsb'_sum 8 8 x,
    Fin.sum_univ_eq_sum_range (fun j ↦ popcount (BitVec.extractLsb' (j * 8) 8 x)) 8]
  exact Finset.sum_congr rfl fun j hj ↦ h3 j (Finset.mem_range.1 hj)

/-! ### 5. Wegner's Algorithm (`Fig. 4`, `main.tex:297-322`) -/

private theorem testBit_mul_pow_two_add_of_lt (q r m i : ℕ) (hi : i < m) :
    (q * 2 ^ m + r).testBit i = r.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hm : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add]; congr 1; omega
  have hrew : q * 2 ^ m + r = r + (q * 2 ^ (m - i)) * 2 ^ i := by rw [hm]; ring
  have hdiv : (q * 2 ^ m + r) / 2 ^ i = q * 2 ^ (m - i) + r / 2 ^ i := by
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
  have heven : 2 ∣ 2 ^ (m - i) := by
    have : m - i = (m - i - 1) + 1 := by omega
    rw [this, pow_succ]
    exact dvd_mul_left 2 _
  rw [hdiv, Nat.add_mod]
  obtain ⟨t, ht⟩ := heven
  have hq : q * 2 ^ (m - i) = (q * t) * 2 := by rw [ht]; ring
  rw [hq, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]

private theorem testBit_mul_pow_two_add_of_ge (q r m i : ℕ) (hr : r < 2 ^ m) (hi : m ≤ i) :
    (q * 2 ^ m + r).testBit i = q.testBit (i - m) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
    Nat.div_eq_of_lt hr, Nat.zero_add]

/-- For a nonzero `w`-bit word `x`, there is a smallest index `k < w` where bit `k` is set. -/
private theorem exists_lsb_set {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    ∃ k < w, x.getLsbD k = true ∧ ∀ i < k, x.getLsbD i = false := by
  have hex : ∃ k, k < w ∧ x.getLsbD k = true := by
    by_contra hall
    push Not at hall
    apply hx
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := hall i hi
    simp only [BitVec.getLsbD_zero]
    cases h : x.getLsbD i <;> simp_all
  classical
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  refine ⟨k, hk.1, hk.2, fun i hik ↦ ?_⟩
  have hnot := Nat.find_min hex hik
  have hilt : i < w := lt_trans hik hk.1
  cases h : x.getLsbD i with
  | false => rfl
  | true => exact absurd ⟨hilt, h⟩ hnot

/-- Core insight behind Wegner's algorithm (`main.tex:297`): `x &&& (x - 1)` clears exactly
the least significant set bit of `x`, and leaves every other bit unchanged. -/
theorem getLsbD_and_sub_one {w : ℕ} {x : BitVec w} {k : ℕ} (hkw : k < w)
    (hk : x.getLsbD k = true) (hlo : ∀ i < k, x.getLsbD i = false) :
    ∀ i < w, (x &&& (x - 1#w)).getLsbD i = if i = k then false else x.getLsbD i := by
  have hxpos : 0 < x.toNat := by
    by_contra h0
    have hxz : x.toNat = 0 := by omega
    have hbit : x.getLsbD k = false := by
      rw [← BitVec.testBit_toNat, hxz, Nat.zero_testBit]
    simp [hbit] at hk
  have hxdiv : 2 ^ k ∣ x.toNat := by
    rw [Nat.dvd_iff_mod_eq_zero]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases hik : i < k
    · simp only [decide_eq_true hik, Bool.true_and, BitVec.testBit_toNat]
      exact hlo i hik
    · simp [hik]
  have hodd : (x.toNat / 2 ^ k) % 2 = 1 := by
    have htest : x.toNat.testBit k = decide (x.toNat / 2 ^ k % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    rw [BitVec.testBit_toNat, hk] at htest
    exact of_decide_eq_true htest.symm
  set q := x.toNat / 2 ^ (k + 1)
  have hx_eq : x.toNat = q * 2 ^ (k + 1) + 2 ^ k := by
    have h1 : x.toNat = (x.toNat / 2 ^ k) * 2 ^ k := (Nat.div_mul_cancel hxdiv).symm
    have h2 : x.toNat / 2 ^ k = 2 * q + 1 := by
      have : x.toNat / 2 ^ k / 2 = q := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      omega
    rw [h1, h2, pow_succ]
    ring
  have hxsub_toNat : (x - 1#w).toNat = x.toNat - 1 := by
    have h1lt : (1#w : BitVec w).toNat = 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    rw [BitVec.toNat_sub, h1lt]
    have hlt : x.toNat < 2 ^ w := x.isLt
    have hrew : 2 ^ w - 1 + x.toNat = 2 ^ w + (x.toNat - 1) := by omega
    rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hxsub_eq : (x - 1#w).toNat = q * 2 ^ (k + 1) + (2 ^ k - 1) := by
    rw [hxsub_toNat, hx_eq]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hsub_bit : ∀ i < w, (x - 1#w).getLsbD i =
      if i < k then true else if i = k then false else x.getLsbD i := by
    intro i _
    rw [← BitVec.testBit_toNat, hxsub_eq]
    have hlt_sub : 2 ^ k - 1 < 2 ^ (k + 1) := by
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [pow_succ]
      omega
    split_ifs with hik hiek
    · rw [testBit_mul_pow_two_add_of_lt q (2 ^ k - 1) (k + 1) i (by omega),
        Nat.testBit_two_pow_sub_one, decide_eq_true hik]
    · subst hiek
      rw [testBit_mul_pow_two_add_of_lt q (2 ^ i - 1) (i + 1) i (by omega),
        Nat.testBit_two_pow_sub_one, decide_eq_false (Nat.lt_irrefl i)]
    · have hge : k + 1 ≤ i := by omega
      have hlt_pow : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
      rw [← BitVec.testBit_toNat, hx_eq,
        testBit_mul_pow_two_add_of_ge q (2 ^ k - 1) (k + 1) i hlt_sub hge,
        testBit_mul_pow_two_add_of_ge q (2 ^ k) (k + 1) i hlt_pow hge]
  intro i hi
  rw [BitVec.getLsbD_and, hsub_bit i hi]
  by_cases h1 : i < k
  · have hne : i ≠ k := by omega
    rw [ite_eq_left h1, ite_eq_right hne, hlo i h1]
    rfl
  · rw [ite_eq_right h1]
    by_cases h2 : i = k
    · rw [ite_eq_left h2]
      exact Bool.and_false _
    · rw [ite_eq_right h2]
      exact Bool.and_self _

/-- Wegner's termination measure: `x &&& (x - 1)` is strictly smaller than `x` for `x ≠ 0`. -/
theorem toNat_and_sub_one_lt {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    (x &&& (x - 1#w)).toNat < x.toNat := by
  obtain ⟨k, hkw, hk, hlo⟩ := exists_lsb_set hx
  have hbits := getLsbD_and_sub_one hkw hk hlo
  have hle : (x &&& (x - 1#w)).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  have hne : x &&& (x - 1#w) ≠ x := by
    intro heq
    have hkb := congrArg (fun v : BitVec w ↦ v.getLsbD k) heq
    rw [hbits k hkw, ite_eq_left rfl, hk] at hkb
    exact Bool.false_ne_true hkb
  exact lt_of_le_of_ne hle (fun heq ↦ hne (BitVec.eq_of_toNat_eq heq))

/-- Wegner's invariant: for `x ≠ 0`, `popcount (x &&& (x - 1)) + 1 = popcount x`
(`main.tex:297`). -/
theorem popcount_and_sub_one_add_one {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    popcount (x &&& (x - 1#w)) + 1 = popcount x := by
  obtain ⟨k, hkw, hk, hlo⟩ := exists_lsb_set hx
  have hbits := getLsbD_and_sub_one hkw hk hlo
  rw [popcount_eq_sum_range, popcount_eq_sum_range]
  have hkmem : k ∈ Finset.range w := Finset.mem_range.2 hkw
  rw [← Finset.add_sum_erase _ _ hkmem, ← Finset.add_sum_erase _ _ hkmem]
  have hrest :
      ∑ i ∈ (Finset.range w).erase k, ((x &&& (x - 1#w)).getLsbD i).toNat =
        ∑ i ∈ (Finset.range w).erase k, (x.getLsbD i).toNat := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hi
    rw [hbits i hi.2, ite_eq_right hi.1]
  rw [hrest, hbits k hkw, ite_eq_left rfl, hk]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
  omega

/-- Wegner's population count (`Fig. 4`, `fig:wegner`, `main.tex:311-318`), generalized to
arbitrary bit-width `w`. -/
def wegner {w : ℕ} (x : BitVec w) : ℕ :=
  if h : x = 0#w then 0
  else wegner (x &&& (x - 1#w)) + 1
termination_by x.toNat
decreasing_by exact toNat_and_sub_one_lt h

/-- Correctness of Wegner's algorithm (`Fig. 4`, `main.tex:297-322`): `wegner x = popcount x`. -/
theorem wegner_eq_popcount {w : ℕ} (x : BitVec w) : wegner x = popcount x := by
  induction hn : x.toNat using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    unfold wegner
    split_ifs with hx
    · subst hx
      simp
    · have hlt : (x &&& (x - 1#w)).toNat < n := by
        rw [← hn]
        exact toNat_and_sub_one_lt hx
      rw [ih _ hlt (x &&& (x - 1#w)) rfl, popcount_and_sub_one_add_one hx]

/-- High-density Wegner optimization (`main.tex:297`): when `x` has many set bits, negate `x`
and subtract `wegner (~~~x)` from `w`. -/
theorem wegner_complement_eq_popcount {w : ℕ} (x : BitVec w) :
    w - wegner (~~~x) = popcount x := by
  rw [wegner_eq_popcount, popcount_not]
  have hle := popcount_le x
  omega

/-! ### 6. Tabulation (`main.tex:325-330`) -/

/-- Population-count lookup table for `k`-bit subwords (`2 ^ k` entries, `main.tex:325-328`). -/
def popcountLookupTable (k : ℕ) : Fin (2 ^ k) → ℕ :=
  fun v ↦ popcount (BitVec.ofFin v)

/-- Tabulated population count partitioning an `(m * k)`-bit word into `m` `k`-bit lookups
(`main.tex:325-330`). -/
def tabulatedPopcount (m k : ℕ) (x : BitVec (m * k)) : ℕ :=
  ∑ j : Fin m, popcountLookupTable k (BitVec.extractLsb' (j.val * k) k x).toFin

/-- Correctness of tabulation (`main.tex:325-328`), covering 8-bit (`m = 8, k = 8`, 256-entry
table) and 16-bit (`m = 4, k = 16`, 65536-entry table) 64-bit population counts. -/
theorem tabulatedPopcount_eq_popcount (m k : ℕ) (x : BitVec (m * k)) :
    tabulatedPopcount m k x = popcount x := by
  unfold tabulatedPopcount popcountLookupTable
  rw [popcount_extractLsb'_sum m k x]

/-- Tabulation scaling tradeoff (`main.tex:328`): doubling the chunk bit-width from `k` to `2 * k`
halves the number of lookups (`2 * m` to `m`) and squares the table size (`2 ^ (2 * k) =
(2 ^ k) ^ 2`). -/
theorem tabulation_doubling_tradeoff (m k : ℕ) :
    (2 * m) * k = m * (2 * k) ∧ 2 ^ (2 * k) = (2 ^ k) ^ 2 := by
  constructor
  · ring
  · rw [Nat.mul_comm, pow_mul]

/-! ### 7. Lauradoux's 12-Word Merged Tree-of-Adders (`Fig. 5`, `main.tex:333-379`) -/

/-- Single 3-word merge step from the loop body of Lauradoux's algorithm (`Fig. 5`,
`main.tex:354-369`). Returns a 64-bit word whose 8 bytes each hold the sum of the corresponding
8-bit population counts across `w0`, `w1`, and `w2` (each in `[0, 24]`). -/
def lauradouxTripleStep (w0 w1 w2 : BitVec 64) : BitVec 64 :=
  let half1 := w2 &&& c1
  let half2 := (w2 >>> 1) &&& c1
  let count1 := (w0 - ((w0 >>> 1) &&& c1)) + half1
  let count2 := (w1 - ((w1 >>> 1) &&& c1)) + half2
  let merged := ((count1 &&& c2) + ((count1 >>> 2) &&& c2)) +
    ((count2 &&& c2) + ((count2 >>> 2) &&& c2))
  (merged &&& c4) + ((merged >>> 4) &&& c4)

/-- Byte-wise correctness of one 3-word Lauradoux merge step (`main.tex:338-340, 354-369`):
every byte `j < 8` holds the exact sum of the `j`-th byte population counts of `w0`, `w1`, `w2`. -/
theorem lauradouxTripleStep_byte (w0 w1 w2 : BitVec 64) (j : ℕ) (hj : j < 8) :
    laneNat 8 (lauradouxTripleStep w0 w1 w2) j =
      popcount (BitVec.extractLsb' (j * 8) 8 w0) +
        popcount (BitVec.extractLsb' (j * 8) 8 w1) +
        popcount (BitVec.extractLsb' (j * 8) 8 w2) := by
  unfold lauradouxTripleStep
  rw [wwg64_step1_eq w0, wwg64_step1_eq w1]
  set half1 := w2 &&& c1
  set half2 := (w2 >>> 1) &&& c1
  set p0 := (w0 &&& c1) + ((w0 >>> 1) &&& c1)
  set p1 := (w1 &&& c1) + ((w1 >>> 1) &&& c1)
  set count1 := p0 + half1
  set count2 := p1 + half2
  have hhalf1 : ∀ i < 32, laneNat 2 half1 i =
      popcount (BitVec.extractLsb' (2 * i * 1) 1 w2) := fun i hi ↦ by
    rw [laneNat_and_lowMask (s := 1) w2 c1 i (mask64_extract_c1 i hi)]
    exact (popcount_one_bit _).symm
  have hhalf2 : ∀ i < 32, laneNat 2 half2 i =
      popcount (BitVec.extractLsb' ((2 * i + 1) * 1) 1 w2) := fun i hi ↦ by
    rw [laneNat_shr_and_lowMask (s := 1) w2 c1 i (mask64_extract_c1 i hi)]
    exact (popcount_one_bit _).symm
  have hc1 : ∀ i < 32, laneNat 2 count1 i =
      popcount (BitVec.extractLsb' (i * 2) 2 w0) +
        popcount (BitVec.extractLsb' (2 * i * 1) 1 w2) := fun i hi ↦ by
    have hadd := laneNat_add_of_lt (m := 32) (k := 2) (a := p0) (b := half1)
      (fun t ht ↦ by
        rw [step1_tree64 w0 t ht, hhalf1 t ht]
        have ha := popcount_le (BitVec.extractLsb' (t * 2) 2 w0)
        have hb := popcount_le (BitVec.extractLsb' (2 * t * 1) 1 w2)
        omega) i hi
    rw [hadd, step1_tree64 w0 i hi, hhalf1 i hi]
  have hc2 : ∀ i < 32, laneNat 2 count2 i =
      popcount (BitVec.extractLsb' (i * 2) 2 w1) +
        popcount (BitVec.extractLsb' ((2 * i + 1) * 1) 1 w2) := fun i hi ↦ by
    have hadd := laneNat_add_of_lt (m := 32) (k := 2) (a := p1) (b := half2)
      (fun t ht ↦ by
        rw [step1_tree64 w1 t ht, hhalf2 t ht]
        have ha := popcount_le (BitVec.extractLsb' (t * 2) 2 w1)
        have hb := popcount_le (BitVec.extractLsb' ((2 * t + 1) * 1) 1 w2)
        omega) i hi
    rw [hadd, step1_tree64 w1 i hi, hhalf2 i hi]
  set m1 := (count1 &&& c2) + ((count1 >>> 2) &&& c2)
  set m2 := (count2 &&& c2) + ((count2 >>> 2) &&& c2)
  have hm1 : ∀ i < 16, laneNat 4 m1 i =
      popcount (BitVec.extractLsb' (i * 4) 4 w0) +
        popcount (BitVec.extractLsb' (2 * (2 * i) * 1) 1 w2) +
        popcount (BitVec.extractLsb' (2 * (2 * i + 1) * 1) 1 w2) := fun i hi ↦ by
    have hm := laneNat_merge_halves (m := 16) (s := 2) count1 c2 mask64_extract_c2 (fun t ht ↦ by
      rw [hc1 (2 * t) (by omega), hc1 (2 * t + 1) (by omega)]
      have ha := popcount_le (BitVec.extractLsb' (2 * t * 2) 2 w0)
      have hb := popcount_le (BitVec.extractLsb' ((2 * t + 1) * 2) 2 w0)
      have hc := popcount_le (BitVec.extractLsb' (2 * (2 * t) * 1) 1 w2)
      have hd := popcount_le (BitVec.extractLsb' (2 * (2 * t + 1) * 1) 1 w2)
      omega) i hi
    rw [hm, hc1 (2 * i) (by omega), hc1 (2 * i + 1) (by omega), popcount_extractLsb'_double 2 w0 i]
    ring
  have hm2 : ∀ i < 16, laneNat 4 m2 i =
      popcount (BitVec.extractLsb' (i * 4) 4 w1) +
        popcount (BitVec.extractLsb' ((2 * (2 * i) + 1) * 1) 1 w2) +
        popcount (BitVec.extractLsb' ((2 * (2 * i + 1) + 1) * 1) 1 w2) := fun i hi ↦ by
    have hm := laneNat_merge_halves (m := 16) (s := 2) count2 c2 mask64_extract_c2 (fun t ht ↦ by
      rw [hc2 (2 * t) (by omega), hc2 (2 * t + 1) (by omega)]
      have ha := popcount_le (BitVec.extractLsb' (2 * t * 2) 2 w1)
      have hb := popcount_le (BitVec.extractLsb' ((2 * t + 1) * 2) 2 w1)
      have hc := popcount_le (BitVec.extractLsb' ((2 * (2 * t) + 1) * 1) 1 w2)
      have hd := popcount_le (BitVec.extractLsb' ((2 * (2 * t + 1) + 1) * 1) 1 w2)
      omega) i hi
    rw [hm, hc2 (2 * i) (by omega), hc2 (2 * i + 1) (by omega), popcount_extractLsb'_double 2 w1 i]
    ring
  have hmerged : ∀ i < 16, laneNat 4 (m1 + m2) i =
      popcount (BitVec.extractLsb' (i * 4) 4 w0) +
        popcount (BitVec.extractLsb' (i * 4) 4 w1) +
        popcount (BitVec.extractLsb' (i * 4) 4 w2) := fun i hi ↦ by
    have hadd := laneNat_add_of_lt (m := 16) (k := 4) (a := m1) (b := m2) (fun t ht ↦ by
      rw [hm1 t ht, hm2 t ht]
      have ha := popcount_le (BitVec.extractLsb' (t * 4) 4 w0)
      have hb := popcount_le (BitVec.extractLsb' (t * 4) 4 w1)
      have h0 := popcount_le (BitVec.extractLsb' (2 * (2 * t) * 1) 1 w2)
      have h1 := popcount_le (BitVec.extractLsb' (2 * (2 * t + 1) * 1) 1 w2)
      have h2 := popcount_le (BitVec.extractLsb' ((2 * (2 * t) + 1) * 1) 1 w2)
      have h3 := popcount_le (BitVec.extractLsb' ((2 * (2 * t + 1) + 1) * 1) 1 w2)
      omega) i hi
    rw [hadd, hm1 i hi, hm2 i hi,
      popcount_extractLsb'_double 2 w2 i,
      popcount_extractLsb'_double 1 w2 (2 * i),
      popcount_extractLsb'_double 1 w2 (2 * i + 1)]
    ring
  have hfinal := laneNat_merge_halves (m := 8) (s := 4) (m1 + m2) c4 mask64_extract_c4
    (fun t ht ↦ by
      rw [hmerged (2 * t) (by omega), hmerged (2 * t + 1) (by omega)]
      have h0a := popcount_le (BitVec.extractLsb' (2 * t * 4) 4 w0)
      have h0b := popcount_le (BitVec.extractLsb' ((2 * t + 1) * 4) 4 w0)
      have h1a := popcount_le (BitVec.extractLsb' (2 * t * 4) 4 w1)
      have h1b := popcount_le (BitVec.extractLsb' ((2 * t + 1) * 4) 4 w1)
      have h2a := popcount_le (BitVec.extractLsb' (2 * t * 4) 4 w2)
      have h2b := popcount_le (BitVec.extractLsb' ((2 * t + 1) * 4) 4 w2)
      omega) j hj
  rw [hfinal, hmerged (2 * j) (by omega), hmerged (2 * j + 1) (by omega),
    popcount_extractLsb'_double 4 w0 j, popcount_extractLsb'_double 4 w1 j,
    popcount_extractLsb'_double 4 w2 j]
  ring

/-- Literal translation of the Lauradoux 12-word population count C listing in `Fig. 5`
(`fig:lauradoux`, `main.tex:346-375`). Because lines `373-374` return `acc + (acc >> 32)`
without masking the upper 32 bits, the upper 32-bit lane retains the population count of the
upper half (bits 32..63) of the 12 input words. -/
def lauradoux12Raw (input : Fin 12 → BitVec 64) : BitVec 64 :=
  let acc0 := lauradouxTripleStep (input 0) (input 1) (input 2)
  let acc1 := acc0 + lauradouxTripleStep (input 3) (input 4) (input 5)
  let acc2 := acc1 + lauradouxTripleStep (input 6) (input 7) (input 8)
  let acc := acc2 + lauradouxTripleStep (input 9) (input 10) (input 11)
  let a1 := (acc &&& c8) + ((acc >>> 8) &&& c8)
  let a2 := (a1 + (a1 >>> 16)) &&& c16
  a2 + (a2 >>> 32)

/-- Repaired 12-word Lauradoux population count masking the final `uint64_t` result to the
low 32 bits (`&&& 0x00000000FFFFFFFF`), matching the true total population count (in `[0, 768]`). -/
def lauradoux12 (input : Fin 12 → BitVec 64) : BitVec 64 :=
  lauradoux12Raw input &&& c32

private theorem sum_fin12_eq (f : Fin 12 → ℕ) :
    ∑ i : Fin 12, f i =
      (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) + (f 9 + f 10 + f 11) := by
  let g : ℕ → ℕ := fun k ↦ f ⟨k % 12, Nat.mod_lt k (by omega)⟩
  have hlhs : ∑ i : Fin 12, f i = ∑ k ∈ Finset.range 12, g k := by
    rw [← Fin.sum_univ_eq_sum_range g 12]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, Nat.mod_eq_of_lt i.isLt]
  rw [hlhs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, g]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 = _
  ring

/-- Exact characterization of the literal `Fig. 5` Lauradoux listing (`main.tex:346-375`):
its low 32 bits hold the total population count across all 12 words, while its high 32 bits
hold the population count of bits `32..63` across all 12 words. -/
theorem lauradoux12Raw_exact (input : Fin 12 → BitVec 64) :
    laneNat 32 (lauradoux12Raw input) 0 = (∑ i : Fin 12, popcount (input i)) ∧
      laneNat 32 (lauradoux12Raw input) 1 =
        (∑ i : Fin 12, popcount (BitVec.extractLsb' 32 32 (input i))) := by
  unfold lauradoux12Raw
  dsimp only
  set t0 := lauradouxTripleStep (input 0) (input 1) (input 2)
  set t1 := lauradouxTripleStep (input 3) (input 4) (input 5)
  set t2 := lauradouxTripleStep (input 6) (input 7) (input 8)
  set t3 := lauradouxTripleStep (input 9) (input 10) (input 11)
  set acc1 := t0 + t1
  set acc2 := acc1 + t2
  set acc := acc2 + t3
  have ht_le : ∀ (a b c : BitVec 64) (i : ℕ), i < 8 →
      laneNat 8 (lauradouxTripleStep a b c) i ≤ 24 := fun a b c i hi ↦ by
    rw [lauradouxTripleStep_byte a b c i hi]
    have ha := popcount_le (BitVec.extractLsb' (i * 8) 8 a)
    have hb := popcount_le (BitVec.extractLsb' (i * 8) 8 b)
    have hc := popcount_le (BitVec.extractLsb' (i * 8) 8 c)
    omega
  have hacc1 : ∀ j < 8, laneNat 8 acc1 j = laneNat 8 t0 j + laneNat 8 t1 j := fun j hj ↦
    laneNat_add_of_lt (m := 8) (k := 8) (a := t0) (b := t1) (fun i hi ↦ by
      have h0 : laneNat 8 t0 i ≤ 24 := ht_le _ _ _ i hi
      have h1 : laneNat 8 t1 i ≤ 24 := ht_le _ _ _ i hi
      omega) j hj
  have hacc2 : ∀ j < 8, laneNat 8 acc2 j =
      laneNat 8 t0 j + laneNat 8 t1 j + laneNat 8 t2 j := fun j hj ↦ by
    have hadd := laneNat_add_of_lt (m := 8) (k := 8) (a := acc1) (b := t2) (fun i hi ↦ by
      rw [hacc1 i hi]
      have h0 : laneNat 8 t0 i ≤ 24 := ht_le _ _ _ i hi
      have h1 : laneNat 8 t1 i ≤ 24 := ht_le _ _ _ i hi
      have h2 : laneNat 8 t2 i ≤ 24 := ht_le _ _ _ i hi
      omega) j hj
    rw [hadd, hacc1 j hj]
  have hacc : ∀ j < 8, laneNat 8 acc j =
      ∑ i : Fin 12, popcount (BitVec.extractLsb' (j * 8) 8 (input i)) := fun j hj ↦ by
    have hadd := laneNat_add_of_lt (m := 8) (k := 8) (a := acc2) (b := t3) (fun i hi ↦ by
      rw [hacc2 i hi]
      have h0 : laneNat 8 t0 i ≤ 24 := ht_le _ _ _ i hi
      have h1 : laneNat 8 t1 i ≤ 24 := ht_le _ _ _ i hi
      have h2 : laneNat 8 t2 i ≤ 24 := ht_le _ _ _ i hi
      have h3 : laneNat 8 t3 i ≤ 24 := ht_le _ _ _ i hi
      omega) j hj
    rw [hadd, hacc2 j hj, lauradouxTripleStep_byte _ _ _ j hj, lauradouxTripleStep_byte _ _ _ j hj,
      lauradouxTripleStep_byte _ _ _ j hj, lauradouxTripleStep_byte _ _ _ j hj, sum_fin12_eq]
  set a1 := (acc &&& c8) + ((acc >>> 8) &&& c8)
  have ha1 : ∀ j < 4, laneNat 16 a1 j =
      ∑ i : Fin 12, popcount (BitVec.extractLsb' (j * 16) 16 (input i)) := fun j hj ↦ by
    have hle_byte : ∀ r < 8, laneNat 8 acc r ≤ 96 := fun r hr ↦ by
      rw [hacc r hr]
      calc ∑ i : Fin 12, popcount (BitVec.extractLsb' (r * 8) 8 (input i))
          ≤ ∑ _i : Fin 12, 8 := Finset.sum_le_sum fun i _ ↦ popcount_le _
        _ = 96 := by simp
    have hm := laneNat_merge_halves (m := 4) (s := 8) acc c8 mask64_extract_c8 (fun t ht ↦ by
      have ha := hle_byte (2 * t) (by omega)
      have hb := hle_byte (2 * t + 1) (by omega)
      omega) j hj
    rw [hm, hacc (2 * j) (by omega), hacc (2 * j + 1) (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (popcount_extractLsb'_double 8 (input i) j).symm
  set a2 := (a1 + (a1 >>> 16)) &&& c16
  have ha1_lt : ∀ r < 4, laneNat 16 a1 r < 2 ^ (16 - 1) := fun r hr ↦ by
    rw [ha1 r hr]
    have hle : ∑ i : Fin 12, popcount (BitVec.extractLsb' (r * 16) 16 (input i)) ≤ 192 := by
      calc ∑ i : Fin 12, popcount (BitVec.extractLsb' (r * 16) 16 (input i))
          ≤ ∑ _i : Fin 12, 16 := Finset.sum_le_sum fun i _ ↦ popcount_le _
        _ = 192 := by simp
    omega
  have ha2 : ∀ j < 2, laneNat 32 a2 j =
      ∑ i : Fin 12, popcount (BitVec.extractLsb' (j * 32) 32 (input i)) := fun j hj ↦ by
    have hstep := laneNat_add_shr_and_lowMask (m := 2) (s := 16) (by omega) a1 c16 ha1_lt
      mask64_extract_c16 j hj
    rw [hstep, ha1 (2 * j) (by omega), ha1 (2 * j + 1) (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (popcount_extractLsb'_double 16 (input i) j).symm
  have hshr32_0 : laneNat 32 (a2 >>> 32) 0 = laneNat 32 a2 1 := by
    unfold laneNat
    congr 1
  have hshr32_1 : laneNat 32 (a2 >>> 32) 1 = 0 := by
    unfold laneNat
    have hz : BitVec.extractLsb' 32 32 (a2 >>> 32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
        decide_eq_true hi, Bool.true_and]
      exact getLsbD_eq_false_of_ge a2 (by omega)
    rw [hz, BitVec.toNat_zero]
  have ha2_le : ∀ j < 2, laneNat 32 a2 j ≤ 384 := fun j hj ↦ by
    rw [ha2 j hj]
    calc ∑ i : Fin 12, popcount (BitVec.extractLsb' (j * 32) 32 (input i))
        ≤ ∑ _i : Fin 12, 32 := Finset.sum_le_sum fun i _ ↦ popcount_le _
      _ = 384 := by simp
  have hfinal := laneNat_add_of_lt (m := 2) (k := 32) (a := a2) (b := a2 >>> 32) (fun j hj ↦ by
    interval_cases j
    · rw [hshr32_0]
      have h0 := ha2_le 0 (by omega)
      have h1 := ha2_le 1 (by omega)
      omega
    · rw [hshr32_1]
      have h1 := ha2_le 1 (by omega)
      omega)
  constructor
  · rw [hfinal 0 (by omega), hshr32_0, ha2 0 (by omega), ha2 1 (by omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦
      (popcount_split (w := 64) (k := 32) (m := 32) rfl (input i)).symm
  · rw [hfinal 1 (by omega), hshr32_1, Nat.add_zero, ha2 1 (by omega)]

/-- Counterexample to the unmasked `Fig. 5` Lauradoux C listing (`main.tex:373-374`):
on a 12-word input with only bit 63 of word 0 set, the true population count is `1`,
whereas `lauradoux12Raw` returns `2 ^ 32 + 1 = 0x0000000100000001`. -/
theorem lauradoux12Raw_counterexample :
    let input : Fin 12 → BitVec 64 := fun i ↦ if i.val = 0 then 0x8000000000000000#64 else 0#64
    (lauradoux12Raw input).toNat = 2 ^ 32 + 1 ∧
      (∑ i : Fin 12, popcount (input i)) = 1 ∧
      (lauradoux12Raw input).toNat ≠ ∑ i : Fin 12, popcount (input i) := by
  intro input
  have hp : ∑ i : Fin 12, popcount (input i) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 12)]
    · simp only [input, Fin.val_zero, ↓reduceIte, popcount_eq_sum_range]
      decide
    · intro b _ hb
      simp [input, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp_hi : ∑ i : Fin 12, popcount (BitVec.extractLsb' 32 32 (input i)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 12)]
    · simp only [input, Fin.val_zero, ↓reduceIte, popcount_eq_sum_range]
      decide
    · intro b _ hb
      have h0 : input b = 0#64 := by simp [input, hb]
      rw [h0]
      simp [popcount_eq_sum_range]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hraw : (lauradoux12Raw input).toNat = 2 ^ 32 + 1 := by
    have hex := lauradoux12Raw_exact input
    have hsum := toNat_eq_sum_laneNat 2 32 (lauradoux12Raw input)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, pow_zero, pow_one,
      Nat.mul_one] at hsum
    rw [hsum, hex.1, hex.2, hp, hp_hi]
    omega
  exact ⟨hraw, hp, by omega⟩

/-- Correctness of the sharp 32-bit-masked Lauradoux 12-word population count
(`Fig. 5`, `main.tex:333-379`). -/
theorem lauradoux12_eq_popcount (input : Fin 12 → BitVec 64) :
    (lauradoux12 input).toNat = ∑ i : Fin 12, popcount (input i) := by
  unfold lauradoux12
  have hlane : laneNat 64 (lauradoux12Raw input &&& c32) 0 =
      laneNat 32 (lauradoux12Raw input) 0 :=
    laneNat_and_lowMask (s := 32) (lauradoux12Raw input) c32 0 (mask64_extract_c32 0 (by omega))
  have htoNat : laneNat 64 (lauradoux12Raw input &&& c32) 0 =
      (lauradoux12Raw input &&& c32).toNat := by
    rw [laneNat_eq_div_mod, Nat.zero_mul, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [← htoNat, hlane, (lauradoux12Raw_exact input).1]

end Papers.arxiv_1611_07612
