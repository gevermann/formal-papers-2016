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

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.Support.Weight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Bitsets and Population Counts (`arXiv:1611.07612`, Section 1)

Core definitions and semantic API for fixed-width bit vectors (`BitVec w`), multi-word bitsets
(`List (BitVec w)`), set-support correspondences, and population counts (Hamming weight),
built directly on the canonical upstream carriers `BitVec`, `Cslib.BitString.equivBitVec`,
`Cslib.BitString.weight`, and `Cslib.BitString.natSupport`.

## Main definitions

- `Papers.arxiv_1611_07612.popcount`: population count (Hamming weight) of a `w`-bit word.
- `Papers.arxiv_1611_07612.wordSupport`: finite subset of `{0, ..., w - 1}` represented by a word.
- `Papers.arxiv_1611_07612.bitsetSupport`: finite subset represented by an array of `w`-bit words.
- `Papers.arxiv_1611_07612.bitsetPopcount`: total population count of an array of `w`-bit words.
- `Papers.arxiv_1611_07612.wordCountForUniverse`: `⌈n / 64⌉` 64-bit words for `{0, ..., n - 1}`.

## Main results

- `Papers.arxiv_1611_07612.popcount_eq_sum_getLsbD`: sum-of-bits characterization.
- `Papers.arxiv_1611_07612.popcount_not`: complement identity `popcount (~~~x) = w - popcount x`.
- `Papers.arxiv_1611_07612.popcount_and_add_popcount_or`: inclusion-exclusion for bitwise AND/OR.
- `Papers.arxiv_1611_07612.popcount_extractLsb'_sum`: decomposition of `popcount` into equal
  lanes.
- `Papers.arxiv_1611_07612.card_wordSupport`, `Papers.arxiv_1611_07612.card_bitsetSupport`:
  bitset cardinality equals population count.
- `Papers.arxiv_1611_07612.wordSupport_and`, `Papers.arxiv_1611_07612.wordSupport_or`,
  `Papers.arxiv_1611_07612.bitsetSupport_zipWith_and`,
  `Papers.arxiv_1611_07612.bitsetSupport_zipWith_or`: bitwise AND/OR correspond to intersection
  and union (`main.tex:138-161`).
-/

public section

namespace Papers.arxiv_1611_07612

open Cslib.BitString

/-- Population count (Hamming weight / sideways sum) of a `w`-bit word, defined via
`Cslib.BitString.weight` across `Cslib.BitString.equivBitVec`. -/
def popcount {w : ℕ} (x : BitVec w) : ℕ :=
  Cslib.BitString.weight (Cslib.BitString.equivBitVec.symm x)

/-- Population count equals the sum of bit indicators over `Fin w`. -/
theorem popcount_eq_sum_getLsbD {w : ℕ} (x : BitVec w) :
    popcount x = ∑ i : Fin w, (x.getLsbD i.val).toNat := by
  unfold popcount
  rw [Cslib.BitString.weight_eq_sum_toNat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Cslib.BitString.equivBitVec_symm_apply]
  rfl

/-- Population count equals the sum of bit indicators over `Finset.range w`. -/
theorem popcount_eq_sum_range {w : ℕ} (x : BitVec w) :
    popcount x = ∑ i ∈ Finset.range w, (x.getLsbD i).toNat := by
  rw [popcount_eq_sum_getLsbD, Fin.sum_univ_eq_sum_range (fun i ↦ (x.getLsbD i).toNat) w]

/-- Population count is bounded above by the word width `w`. -/
theorem popcount_le {w : ℕ} (x : BitVec w) : popcount x ≤ w := by
  unfold popcount
  exact Cslib.BitString.weight_le_length _

/-- Population count of the zero word is `0`. -/
@[simp] theorem popcount_zero (w : ℕ) : popcount (0#w) = 0 := by
  rw [popcount_eq_sum_getLsbD]
  simp

/-- Population count of the all-ones word is `w`. -/
@[simp] theorem popcount_allOnes (w : ℕ) : popcount (BitVec.allOnes w) = w := by
  rw [popcount_eq_sum_getLsbD]
  simp

/-- A word has population count `0` if and only if it is `0`. -/
theorem popcount_eq_zero_iff {w : ℕ} {x : BitVec w} : popcount x = 0 ↔ x = 0#w := by
  rw [popcount_eq_sum_getLsbD, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 := h ⟨i, hi⟩ (Finset.mem_univ _)
    simp only [Bool.toNat_eq_zero] at hi0
    simpa [BitVec.getLsbD_zero] using hi0
  · intro hx i _
    subst hx
    simp

/-- Population count of a 1-bit word equals its `toNat` value. -/
theorem popcount_one_bit (x : BitVec 1) : popcount x = x.toNat := by
  rw [popcount_eq_sum_getLsbD, Fin.sum_univ_one]
  cases hx : x.getLsbD 0 with
  | false =>
    have h0 : x = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have : i = 0 := by omega
      subst this
      simpa using hx
    subst h0
    rfl
  | true =>
    have h1 : x = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have : i = 0 := by omega
      subst this
      simpa using hx
    subst h1
    rfl

/-- Population count of bitwise negation (`main.tex:297`): `popcount (~~~x) = w - popcount x`. -/
theorem popcount_not {w : ℕ} (x : BitVec w) : popcount (~~~x) = w - popcount x := by
  have hsum : popcount (~~~x) + popcount x = w := by
    rw [popcount_eq_sum_getLsbD, popcount_eq_sum_getLsbD, ← Finset.sum_add_distrib]
    have hbit : ∀ i : Fin w, ((~~~x).getLsbD i.val).toNat + (x.getLsbD i.val).toNat = 1 := by
      intro i
      rw [BitVec.getLsbD_not, decide_eq_true i.isLt, Bool.true_and]
      cases x.getLsbD i.val <;> rfl
    simp_rw [hbit]
    simp
  omega

/-- Bitwise inclusion-exclusion:
`popcount (x &&& y) + popcount (x ||| y) = popcount x + popcount y`. -/
theorem popcount_and_add_popcount_or {w : ℕ} (x y : BitVec w) :
    popcount (x &&& y) + popcount (x ||| y) = popcount x + popcount y := by
  simp only [popcount_eq_sum_getLsbD, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> rfl

/-- Bitwise half-adder identity:
`popcount (x ^^^ y) + 2 * popcount (x &&& y) = popcount x + popcount y`. -/
theorem popcount_xor_add_two_mul_and {w : ℕ} (x y : BitVec w) :
    popcount (x ^^^ y) + 2 * popcount (x &&& y) = popcount x + popcount y := by
  simp only [popcount_eq_sum_getLsbD, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> rfl

/-- Population count splits additively across a `k`-bit low prefix and `m`-bit high suffix. -/
theorem popcount_split {w k m : ℕ} (h : w = k + m) (x : BitVec w) :
    popcount x = popcount (BitVec.extractLsb' 0 k x) + popcount (BitVec.extractLsb' k m x) := by
  subst h
  rw [popcount_eq_sum_range, popcount_eq_sum_range, popcount_eq_sum_range, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]

/-- Population count of an `(m * k)`-bit word is the sum of population counts of its `m`
non-overlapping `k`-bit lanes. -/
theorem popcount_extractLsb'_sum (m k : ℕ) (x : BitVec (m * k)) :
    popcount x = ∑ j : Fin m, popcount (BitVec.extractLsb' (j.val * k) k x) := by
  rw [popcount_eq_sum_range]
  simp only [popcount_eq_sum_range]
  have hinner : ∀ j : Fin m,
      ∑ r ∈ Finset.range k, ((BitVec.extractLsb' (j.val * k) k x).getLsbD r).toNat =
        ∑ r ∈ Finset.range k, (x.getLsbD (j.val * k + r)).toNat := by
    intro j
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ r ∈ Finset.range k, (x.getLsbD (j * k + r)).toNat) m]
  have hgen : ∀ (f : ℕ → ℕ) (n : ℕ),
      ∑ i ∈ Finset.range (n * k), f i =
        ∑ j ∈ Finset.range n, ∑ r ∈ Finset.range k, f (j * k + r) := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  exact hgen (fun i ↦ (x.getLsbD i).toNat) m

/-- Population count of a `BitVec.append` is the sum of the two population counts. -/
theorem popcount_append {w₁ w₂ : ℕ} (hi : BitVec w₁) (lo : BitVec w₂) :
    popcount (hi ++ lo) = popcount hi + popcount lo := by
  rw [popcount_eq_sum_range, popcount_eq_sum_range, popcount_eq_sum_range]
  have hrange : Finset.range (w₁ + w₂) = Finset.range (w₂ + w₁) := by rw [Nat.add_comm]
  rw [hrange, Finset.sum_range_add, Nat.add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [Finset.mem_range] at hi'
    rw [BitVec.getLsbD_append]
    have hnot : ¬ (w₂ + i < w₂) := by omega
    simp [hnot]
  · refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [Finset.mem_range] at hi'
    rw [BitVec.getLsbD_append]
    simp [hi']

/-- Population count of `BitVec.ofNat w n` when `n < 2 ^ w` equals the sum of bits of `n`
in positions `< w`. -/
theorem popcount_ofNat (w n : ℕ) :
    popcount (BitVec.ofNat w n) = ∑ i ∈ Finset.range w, (n.testBit i).toNat := by
  rw [popcount_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]

/-- Population count of a single-bit word `BitVec.ofNat w (2 ^ k)` for `k < w` is `1`. -/
theorem popcount_twoPow {w k : ℕ} (hk : k < w) :
    popcount (BitVec.ofNat w (2 ^ k)) = 1 := by
  rw [popcount_ofNat]
  rw [Finset.sum_eq_single k]
  · simp [Nat.testBit_two_pow_self]
  · intro i _ hik
    simp [hik.symm]
  · intro hk'
    exact absurd (Finset.mem_range.2 hk) hk'

/-- The subset of `{0, ..., w - 1}` represented by a `w`-bit word (`main.tex:138-139`),
defined directly via `Cslib.BitString.natSupport`. -/
def wordSupport {w : ℕ} (x : BitVec w) : Finset ℕ :=
  Cslib.BitString.natSupport (Cslib.BitString.equivBitVec.symm x)

/-- Membership in `wordSupport x`. -/
theorem mem_wordSupport {w : ℕ} (x : BitVec w) (k : ℕ) :
    k ∈ wordSupport x ↔ k < w ∧ x.getLsbD k = true := by
  unfold wordSupport
  constructor
  · intro hk
    have hlt : k < w := Finset.mem_range.1 (Cslib.BitString.natSupport_subset_range _ hk)
    refine ⟨hlt, ?_⟩
    have hmem := (Cslib.BitString.mem_natSupport (Cslib.BitString.equivBitVec.symm x) ⟨k, hlt⟩).1 hk
    rw [Cslib.BitString.equivBitVec_symm_apply] at hmem
    exact hmem
  · rintro ⟨hlt, hbit⟩
    have hmem : (⟨k, hlt⟩ : Fin w).val ∈
        Cslib.BitString.natSupport (Cslib.BitString.equivBitVec.symm x) := by
      rw [Cslib.BitString.mem_natSupport]
      rw [Cslib.BitString.equivBitVec_symm_apply]
      exact hbit
    exact hmem

/-- The cardinality of the set represented by a word equals its population count
(`main.tex:150`). -/
theorem card_wordSupport {w : ℕ} (x : BitVec w) : (wordSupport x).card = popcount x :=
  Cslib.BitString.card_natSupport (Cslib.BitString.equivBitVec.symm x)

/-- Bitwise AND computes set intersection (`main.tex:141-143, 158-161`). -/
theorem wordSupport_and {w : ℕ} (x y : BitVec w) :
    wordSupport (x &&& y) = wordSupport x ∩ wordSupport y := by
  ext k
  simp only [mem_wordSupport, Finset.mem_inter, BitVec.getLsbD_and, Bool.and_eq_true]
  tauto

/-- Bitwise OR computes set union (`main.tex:141-143`). -/
theorem wordSupport_or {w : ℕ} (x y : BitVec w) :
    wordSupport (x ||| y) = wordSupport x ∪ wordSupport y := by
  ext k
  simp only [mem_wordSupport, Finset.mem_union, BitVec.getLsbD_or, Bool.or_eq_true]
  tauto

/-- Cardinality of intersection equals population count of bitwise AND (`main.tex:155-161`). -/
theorem card_inter_wordSupport {w : ℕ} (x y : BitVec w) :
    (wordSupport x ∩ wordSupport y).card = popcount (x &&& y) := by
  rw [← wordSupport_and, card_wordSupport]

/-- Cardinality of union equals population count of bitwise OR (`main.tex:155-157`). -/
theorem card_union_wordSupport {w : ℕ} (x y : BitVec w) :
    (wordSupport x ∪ wordSupport y).card = popcount (x ||| y) := by
  rw [← wordSupport_or, card_wordSupport]

/-- Total population count of a multi-word bitset (`List (BitVec w)`). -/
def bitsetPopcount {w : ℕ} (words : List (BitVec w)) : ℕ :=
  (words.map popcount).sum

@[simp] theorem bitsetPopcount_nil (w : ℕ) : bitsetPopcount ([] : List (BitVec w)) = 0 := by
  unfold bitsetPopcount
  rfl

@[simp] theorem bitsetPopcount_cons {w : ℕ} (x : BitVec w) (xs : List (BitVec w)) :
    bitsetPopcount (x :: xs) = popcount x + bitsetPopcount xs := by
  unfold bitsetPopcount
  rfl

/-- `bitsetPopcount` distributes over list append. -/
theorem bitsetPopcount_append {w : ℕ} (xs ys : List (BitVec w)) :
    bitsetPopcount (xs ++ ys) = bitsetPopcount xs + bitsetPopcount ys := by
  simp [bitsetPopcount]

/-- `bitsetPopcount` equals the sum over indices `Fin words.length`. -/
theorem bitsetPopcount_eq_sum_fin {w : ℕ} (words : List (BitVec w)) :
    bitsetPopcount words = ∑ i : Fin words.length, popcount words[i] := by
  induction words with
  | nil => simp
  | cons x xs ih =>
    simp [Fin.sum_univ_succ, ih]

/-- Upper bound `bitsetPopcount words ≤ w * words.length`. -/
theorem bitsetPopcount_le {w : ℕ} (words : List (BitVec w)) :
    bitsetPopcount words ≤ w * words.length := by
  induction words with
  | nil => simp
  | cons x xs ih =>
    simp only [bitsetPopcount_cons, List.length_cons]
    have hx := popcount_le x
    nlinarith

/-- The finite set of natural numbers represented by a multi-word bitset `words : List (BitVec w)`
(`main.tex:144-145`): element `w * k + r` (`r < w`) belongs to `bitsetSupport words` iff bit `r`
of word `k` is set. -/
def bitsetSupport {w : ℕ} (words : List (BitVec w)) : Finset ℕ :=
  (Finset.univ : Finset (Fin words.length)).biUnion fun k ↦
    (wordSupport words[k]).image (fun r ↦ w * k.val + r)

/-- Membership in `bitsetSupport words` for `0 < w`. -/
theorem mem_bitsetSupport {w : ℕ} (hw : 0 < w) (words : List (BitVec w)) (n : ℕ) :
    n ∈ bitsetSupport words ↔
      ∃ hk : n / w < words.length, (words[n / w]).getLsbD (n % w) = true := by
  unfold bitsetSupport
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_wordSupport]
  constructor
  · rintro ⟨k, r, ⟨hrw, hbit⟩, rfl⟩
    have hdiv : (w * k.val + r) / w = k.val := by
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrw, Nat.add_zero]
    have hmod : (w * k.val + r) % w = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
    refine ⟨by omega, ?_⟩
    simpa [hdiv, hmod] using hbit
  · rintro ⟨hk, hbit⟩
    refine ⟨⟨n / w, hk⟩, n % w, ⟨Nat.mod_lt n hw, hbit⟩, ?_⟩
    exact Nat.div_add_mod n w

/-- The cardinality of the set represented by a multi-word bitset equals its total population
count (`main.tex:150-152`). -/
theorem card_bitsetSupport {w : ℕ} (words : List (BitVec w)) :
    (bitsetSupport words).card = bitsetPopcount words := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hw0 : ∀ x : BitVec 0, wordSupport x = ∅ := fun x ↦ by
      ext k
      simp [mem_wordSupport]
    have hp0 : ∀ x : BitVec 0, popcount x = 0 := fun x ↦ by
      simp [popcount_eq_sum_range]
    have hb0 : bitsetSupport words = ∅ := by
      ext n
      simp [bitsetSupport, hw0]
    rw [hb0, bitsetPopcount_eq_sum_fin]
    simp [hp0]
  · unfold bitsetSupport
    rw [Finset.card_biUnion]
    · rw [bitsetPopcount_eq_sum_fin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), card_wordSupport]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hni hnj
      simp only [Finset.mem_image, mem_wordSupport] at hni hnj
      rcases hni with ⟨r₁, ⟨hr₁, _⟩, rfl⟩
      rcases hnj with ⟨r₂, ⟨hr₂, _⟩, heq⟩
      have hdiv₁ : (w * i.val + r₁) / w = i.val := by
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr₁, Nat.add_zero]
      have hdiv₂ : (w * j.val + r₂) / w = j.val := by
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr₂, Nat.add_zero]
      have : i.val = j.val := by rw [← hdiv₁, ← heq, hdiv₂]
      exact hij (Fin.ext this)

/-- Bitwise AND of equal-length multi-word bitsets computes set intersection
(`main.tex:155-157`). -/
theorem bitsetSupport_zipWith_and {w : ℕ} (hw : 0 < w) {xs ys : List (BitVec w)}
    (hlen : xs.length = ys.length) :
    bitsetSupport (List.zipWith (· &&& ·) xs ys) = bitsetSupport xs ∩ bitsetSupport ys := by
  ext n
  simp only [mem_bitsetSupport hw, Finset.mem_inter, List.length_zipWith, hlen, min_self]
  constructor
  · rintro ⟨hk, hbit⟩
    rw [List.getElem_zipWith, BitVec.getLsbD_and, Bool.and_eq_true] at hbit
    exact ⟨⟨by omega, hbit.1⟩, ⟨hk, hbit.2⟩⟩
  · rintro ⟨⟨hx, hbx⟩, ⟨hy, hby⟩⟩
    refine ⟨hy, ?_⟩
    rw [List.getElem_zipWith, BitVec.getLsbD_and, Bool.and_eq_true]
    exact ⟨hbx, hby⟩

/-- Bitwise OR of equal-length multi-word bitsets computes set union (`main.tex:155-157`). -/
theorem bitsetSupport_zipWith_or {w : ℕ} (hw : 0 < w) {xs ys : List (BitVec w)}
    (hlen : xs.length = ys.length) :
    bitsetSupport (List.zipWith (· ||| ·) xs ys) = bitsetSupport xs ∪ bitsetSupport ys := by
  ext n
  simp only [mem_bitsetSupport hw, Finset.mem_union, List.length_zipWith, hlen, min_self]
  constructor
  · rintro ⟨hk, hbit⟩
    rw [List.getElem_zipWith, BitVec.getLsbD_or, Bool.or_eq_true] at hbit
    rcases hbit with hbx | hby
    · exact Or.inl ⟨by omega, hbx⟩
    · exact Or.inr ⟨hk, hby⟩
  · rintro (⟨hx, hbx⟩ | ⟨hy, hby⟩)
    · refine ⟨by omega, ?_⟩
      rw [List.getElem_zipWith, BitVec.getLsbD_or, Bool.or_eq_true]
      exact Or.inl hbx
    · refine ⟨hy, ?_⟩
      rw [List.getElem_zipWith, BitVec.getLsbD_or, Bool.or_eq_true]
      exact Or.inr hby

/-- Number of 64-bit words `⌈n / 64⌉` needed to represent any subset of `{0, ..., n - 1}`
(`main.tex:144`). -/
def wordCountForUniverse (n : ℕ) : ℕ :=
  (n + 63) / 64

/-- Any subset `S ⊆ {0, ..., n - 1}` is represented by a multi-word bitset of
`⌈n / 64⌉` 64-bit words (`main.tex:144`). -/
theorem exists_bitset_of_subset_range (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n) :
    ∃ words : List (BitVec 64),
      words.length = wordCountForUniverse n ∧ bitsetSupport words = S := by
  refine ⟨List.ofFn fun k : Fin (wordCountForUniverse n) ↦
    Cslib.BitString.equivBitVec (fun r : Fin 64 ↦ decide (64 * k.val + r.val ∈ S)),
    by simp, ?_⟩
  ext m
  rw [mem_bitsetSupport (by omega)]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨hk, hbit⟩
    have hlt : m % 64 < 64 := Nat.mod_lt m (by omega)
    have heq : (Cslib.BitString.equivBitVec
        (fun r : Fin 64 ↦ decide (64 * (m / 64) + r.val ∈ S))).getLsbD (m % 64) =
        decide (64 * (m / 64) + m % 64 ∈ S) := by
      simpa using Cslib.BitString.getLsbD_equivBitVec
        (fun r : Fin 64 ↦ decide (64 * (m / 64) + r.val ∈ S)) ⟨m % 64, hlt⟩
    rw [heq, decide_eq_true_eq, Nat.div_add_mod] at hbit
    exact hbit
  · intro hm
    have hmn : m < n := Finset.mem_range.1 (hS hm)
    have hk : m / 64 < wordCountForUniverse n := by
      unfold wordCountForUniverse
      omega
    refine ⟨hk, ?_⟩
    have hlt : m % 64 < 64 := Nat.mod_lt m (by omega)
    have heq : (Cslib.BitString.equivBitVec
        (fun r : Fin 64 ↦ decide (64 * (m / 64) + r.val ∈ S))).getLsbD (m % 64) =
        decide (64 * (m / 64) + m % 64 ∈ S) := by
      simpa using Cslib.BitString.getLsbD_equivBitVec
        (fun r : Fin 64 ↦ decide (64 * (m / 64) + r.val ∈ S)) ⟨m % 64, hlt⟩
    rw [heq, decide_eq_true_eq, Nat.div_add_mod]
    exact hm

/-- Introduction example (`main.tex:139`): `0xAA` represents `{1, 3, 5, 7}`. -/
theorem wordSupport_0xAA : wordSupport (0xAA#64) = {1, 3, 5, 7} := by
  ext k
  rw [mem_wordSupport]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hbit⟩
    interval_cases k <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Introduction examples (`main.tex:154`): population counts of `0xFFFF`, `0xAA`, and `0x00`. -/
theorem popcount_intro_examples :
    popcount (0xFFFF#64) = 16 ∧ popcount (0xAA#64) = 4 ∧ popcount (0x00#64) = 0 := by
  simp only [popcount_eq_sum_range]
  decide

/-- Introduction intersection example (`main.tex:158-161`):
`|{4,5,6,7} ∩ {1,3,5,7}| = popcount (0xF0 AND 0xAA) = popcount (0xA0) = 2`. -/
theorem intro_intersection_example :
    wordSupport (0xF0#64) = {4, 5, 6, 7} ∧
      (wordSupport (0xF0#64) ∩ wordSupport (0xAA#64)).card = popcount (0xF0#64 &&& 0xAA#64) ∧
      popcount (0xF0#64 &&& 0xAA#64) = 2 := by
  refine ⟨?_, card_inter_wordSupport _ _, ?_⟩
  · ext k
    rw [mem_wordSupport]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hbit⟩
      interval_cases k <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  · rw [popcount_eq_sum_range]
    decide

end Papers.arxiv_1611_07612
