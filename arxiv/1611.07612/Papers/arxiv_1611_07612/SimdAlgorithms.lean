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

public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Papers.arxiv_1611_07612.CarrySaveAdder
public import Papers.arxiv_1611_07612.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.BitVec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vectorized SIMD Population Counts and Jaccard Index (`arXiv:1611.07612`, §§2.1, 3, 4)

Formalization of the vectorized SIMD algorithms and Jaccard similarity application on exact
bit-level 128-bit (`BitVec 128`, SSE2/SSSE3) and 256-bit (`BitVec 256`, AVX2) register models:

- Exact Intel SSE2/SSSE3 intrinsics (`Table 2`, `ref:sseinstructions`): `mmSetrEpi8`, `mmSet1Epi8`,
  `mmAndSi128`, `mmSrliEpi16` (`psrlw`), `mmShuffleEpi8` (`pshufb`, including MSB-7 zeroing and
  the identity/reversal/broadcast examples at `main.tex:595-596`), `mmAddEpi8` (`paddb`), and
  `mmSadEpu8` (`psadbw`).
- SSE Muła nibble-lookup algorithm (`Fig. 9`, `fig:mula`, `main.tex:587-632`), 31-call
  overflow-free accumulation bound, and sharpness at 32 calls.
- Exact Intel AVX2 intrinsics (`Section 3`): `mm256SetrEpi8`, `mm256Set1Epi8`, `mm256AndSi256`,
  `mm256OrSi256`, `mm256XorSi256`, `mm256SrliEpi32` (`vpsrld`), `mm256ShuffleEpi8` (`vpshufb`,
  exact two independent 128-bit lanes), `mm256AddEpi8`, `mm256SadEpu8`, `mm256AddEpi64`,
  `mm256SlliEpi64`, and `mm256ExtractEpi64`.
- AVX2 Muła algorithm (`Fig. 10`, `fig:avxmula`, `main.tex:672-705`), batched 16-call and 31-call
  accumulation, and sharpness at 32 calls.
- AVX2 CSA (`Fig. 11`, `fig:avxcsa`, `main.tex:712-723`) and AVX2 Harley–Seal (`Fig. 12`,
  `fig:avxhs`, `main.tex:728-774`) proved via per-64-bit-lane CSA invariants.
- Jaccard similarity via `popcnt` (`Fig. 13`, `fig:popcntjaccard`, `main.tex:790-823`) and via
  AVX2 Harley–Seal, connected directly to `Cslib.Probability.jaccard`, with a non-degenerate
  16-vector (`4096`-bit) joint-hypothesis witness.

## Main definitions

- `Papers.arxiv_1611_07612.sseMulaCountBytes`, `Papers.arxiv_1611_07612.sseMulaBatch`:
  SSE Muła byte-wise and batched population count (`Fig. 9`).
- `Papers.arxiv_1611_07612.avx2MulaCountBytes`, `Papers.arxiv_1611_07612.avx2MulaCount`,
  `Papers.arxiv_1611_07612.avx2MulaBatch`: AVX2 Muła algorithms (`Fig. 10`).
- `Papers.arxiv_1611_07612.avx2CSA`, `Papers.arxiv_1611_07612.avx2HarleySeal`:
  AVX2 CSA (`Fig. 11`) and 16-vector AVX2 Harley–Seal (`Fig. 12`).
- `Papers.arxiv_1611_07612.popcntJaccardIndex`,
  `Papers.arxiv_1611_07612.avx2HarleySealJaccardIndex`: Jaccard index computations (`Fig. 13`).

## Main results

- `Papers.arxiv_1611_07612.sseMulaCountBytes_byte`,
  `Papers.arxiv_1611_07612.sseMulaBatch_eq_popcount`,
  `Papers.arxiv_1611_07612.sseMulaBatch_overflow_at_32`
- `Papers.arxiv_1611_07612.avx2MulaCountBytes_byte`,
  `Papers.arxiv_1611_07612.avx2MulaCount_lane64`,
  `Papers.arxiv_1611_07612.avx2MulaCount_sum_lanes`,
  `Papers.arxiv_1611_07612.avx2MulaBatch_eq_popcount`,
  `Papers.arxiv_1611_07612.avx2MulaBatch_overflow_at_32`
- `Papers.arxiv_1611_07612.avx2CSA_eq_csa`,
  `Papers.arxiv_1611_07612.avx2HarleySeal_mod`,
  `Papers.arxiv_1611_07612.avx2HarleySeal_eq_popcount`
- `Papers.arxiv_1611_07612.popcntJaccardIndex_eq_jaccard`,
  `Papers.arxiv_1611_07612.avx2HarleySealJaccardIndex_eq_jaccard`,
  `Papers.arxiv_1611_07612.avx2HarleySealJaccardIndex_nonvacuity`
-/

public section

namespace Papers.arxiv_1611_07612

/-! ### 1. Exact Lane Views on `BitVec 128` and `BitVec 256` -/

/-- Extract byte `i` (`0 ≤ i < 16`) from a 128-bit SSE register. -/
def byte128 (v : BitVec 128) (i : Fin 16) : BitVec 8 :=
  BitVec.extractLsb' (i.val * 8) 8 v

/-- Assemble a 128-bit SSE register from 16 bytes (`_mm_setr_epi8`). -/
def ofBytes128 (bs : Fin 16 → BitVec 8) : BitVec 128 :=
  Cslib.BitString.equivBitVec fun idx : Fin 128 ↦ (bs ⟨idx.val / 8, by omega⟩).getLsbD (idx.val % 8)

/-- Extract 64-bit lane `q` (`0 ≤ q < 2`) from a 128-bit SSE register. -/
def lane64Of128 (v : BitVec 128) (q : Fin 2) : BitVec 64 :=
  BitVec.extractLsb' (q.val * 64) 64 v

/-- Assemble a 128-bit SSE register from two 64-bit lanes. -/
def ofLanes64Of128 (ls : Fin 2 → BitVec 64) : BitVec 128 :=
  Cslib.BitString.equivBitVec fun idx : Fin 128 ↦
    (ls ⟨idx.val / 64, by omega⟩).getLsbD (idx.val % 64)

/-- Extract byte `i` (`0 ≤ i < 32`) from a 256-bit AVX2 register. -/
def byte256 (v : BitVec 256) (i : Fin 32) : BitVec 8 :=
  BitVec.extractLsb' (i.val * 8) 8 v

/-- Assemble a 256-bit AVX2 register from 32 bytes (`_mm256_setr_epi8`). -/
def ofBytes256 (bs : Fin 32 → BitVec 8) : BitVec 256 :=
  Cslib.BitString.equivBitVec fun idx : Fin 256 ↦ (bs ⟨idx.val / 8, by omega⟩).getLsbD (idx.val % 8)

/-- Extract 64-bit lane `q` (`0 ≤ q < 4`) from a 256-bit AVX2 register. -/
def lane64Of256 (v : BitVec 256) (q : Fin 4) : BitVec 64 :=
  BitVec.extractLsb' (q.val * 64) 64 v

/-- Assemble a 256-bit AVX2 register from four 64-bit lanes. -/
def ofLanes64Of256 (ls : Fin 4 → BitVec 64) : BitVec 256 :=
  Cslib.BitString.equivBitVec fun idx : Fin 256 ↦
    (ls ⟨idx.val / 64, by omega⟩).getLsbD (idx.val % 64)

theorem byte128_ofBytes128 (bs : Fin 16 → BitVec 8) (i : Fin 16) :
    byte128 (ofBytes128 bs) i = bs i := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  unfold byte128 ofBytes128
  have hlt : i.val * 8 + r < 128 := by omega
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  have hget := Cslib.BitString.getLsbD_equivBitVec
    (fun idx : Fin 128 ↦ (bs ⟨idx.val / 8, by omega⟩).getLsbD (idx.val % 8))
    ⟨i.val * 8 + r, hlt⟩
  rw [hget]
  have hdiv : (i.val * 8 + r) / 8 = i.val := by omega
  have hmod : (i.val * 8 + r) % 8 = r := by omega
  simp [hdiv, hmod]

theorem lane64Of128_ofLanes64Of128 (ls : Fin 2 → BitVec 64) (q : Fin 2) :
    lane64Of128 (ofLanes64Of128 ls) q = ls q := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  unfold lane64Of128 ofLanes64Of128
  have hlt : q.val * 64 + r < 128 := by omega
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  have hget := Cslib.BitString.getLsbD_equivBitVec
    (fun idx : Fin 128 ↦ (ls ⟨idx.val / 64, by omega⟩).getLsbD (idx.val % 64))
    ⟨q.val * 64 + r, hlt⟩
  rw [hget]
  have hdiv : (q.val * 64 + r) / 64 = q.val := by omega
  have hmod : (q.val * 64 + r) % 64 = r := by omega
  simp [hdiv, hmod]

theorem byte256_ofBytes256 (bs : Fin 32 → BitVec 8) (i : Fin 32) :
    byte256 (ofBytes256 bs) i = bs i := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  unfold byte256 ofBytes256
  have hlt : i.val * 8 + r < 256 := by omega
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  have hget := Cslib.BitString.getLsbD_equivBitVec
    (fun idx : Fin 256 ↦ (bs ⟨idx.val / 8, by omega⟩).getLsbD (idx.val % 8))
    ⟨i.val * 8 + r, hlt⟩
  rw [hget]
  have hdiv : (i.val * 8 + r) / 8 = i.val := by omega
  have hmod : (i.val * 8 + r) % 8 = r := by omega
  simp [hdiv, hmod]

theorem lane64Of256_ofLanes64Of256 (ls : Fin 4 → BitVec 64) (q : Fin 4) :
    lane64Of256 (ofLanes64Of256 ls) q = ls q := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  unfold lane64Of256 ofLanes64Of256
  have hlt : q.val * 64 + r < 256 := by omega
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  have hget := Cslib.BitString.getLsbD_equivBitVec
    (fun idx : Fin 256 ↦ (ls ⟨idx.val / 64, by omega⟩).getLsbD (idx.val % 64))
    ⟨q.val * 64 + r, hlt⟩
  rw [hget]
  have hdiv : (q.val * 64 + r) / 64 = q.val := by omega
  have hmod : (q.val * 64 + r) % 64 = r := by omega
  simp [hdiv, hmod]

private theorem bitsetPopcount_eq_map_sum {w : ℕ} (xs : List (BitVec w)) :
    bitsetPopcount xs = (xs.map popcount).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem bitsetPopcount_replicate {w : ℕ} (n : ℕ) (x : BitVec w) :
    bitsetPopcount (List.replicate n x) = n * popcount x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, bitsetPopcount_cons, ih, Nat.succ_mul]
    omega

theorem bitVec128_eq_of_byte128_eq {a b : BitVec 128}
    (h : ∀ i : Fin 16, byte128 a i = byte128 b i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hi := congrArg (fun v : BitVec 8 ↦ v.getLsbD (k % 8)) (h ⟨k / 8, by omega⟩)
  unfold byte128 at hi
  have hmod : k % 8 < 8 := Nat.mod_lt k (by omega)
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hmod, Bool.true_and] at hi
  have hidx : k / 8 * 8 + k % 8 = k := by omega
  simpa [hidx] using hi

theorem byte128_and (a b : BitVec 128) (i : Fin 16) :
    byte128 (a &&& b) i = byte128 a i &&& byte128 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  unfold byte128
  simp [BitVec.getLsbD_and, hr]

theorem byte256_and (a b : BitVec 256) (i : Fin 32) :
    byte256 (a &&& b) i = byte256 a i &&& byte256 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  unfold byte256
  simp [BitVec.getLsbD_and, hr]

/-- Exact 4-bit nibble popcount table `[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4]`
(`main.tex:598, 614, 683`). -/
def nibblePopcountTable : Fin 16 → BitVec 8 :=
  ![0#8, 1#8, 1#8, 2#8, 1#8, 2#8, 2#8, 3#8, 1#8, 2#8, 2#8, 3#8, 2#8, 3#8, 3#8, 4#8]

/-- Every entry `k` of `nibblePopcountTable` equals the population count of the 4-bit word `k`. -/
theorem nibblePopcountTable_spec (k : Fin 16) :
    (nibblePopcountTable k).toNat = popcount (BitVec.ofFin (w := 4) k) := by
  fin_cases k <;> (rw [popcount_eq_sum_range]; decide)

/-- Splitting an 8-bit byte into low and high 4-bit nibbles preserves population count. -/
private theorem byte_popcount_nibble_lookup (b : BitVec 8) :
    (nibblePopcountTable ⟨(b &&& 0x0f#8).toNat, by
        have h : (b &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
          rw [BitVec.toNat_and]; exact Nat.and_le_right
        exact lt_of_le_of_lt h (by decide)⟩ +
      nibblePopcountTable ⟨((b >>> 4) &&& 0x0f#8).toNat, by
        have h : ((b >>> 4) &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
          rw [BitVec.toNat_and]; exact Nat.and_le_right
        exact lt_of_le_of_lt h (by decide)⟩).toNat = popcount b := by
  have hlo_eq : BitVec.ofFin ⟨(b &&& 0x0f#8).toNat, by
      have h : (b &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
        rw [BitVec.toNat_and]; exact Nat.and_le_right
      exact lt_of_le_of_lt h (by decide)⟩ = BitVec.extractLsb' 0 4 b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ofFin, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
      Nat.zero_add]
    have hi8 : i < 8 := by omega
    rw [BitVec.testBit_toNat, BitVec.getLsbD_and]
    have hm : (0x0f#8 : BitVec 8).getLsbD i = true := by interval_cases i <;> rfl
    rw [hm, Bool.and_true]
  have hhi_eq : BitVec.ofFin ⟨((b >>> 4) &&& 0x0f#8).toNat, by
      have h : ((b >>> 4) &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
        rw [BitVec.toNat_and]; exact Nat.and_le_right
      exact lt_of_le_of_lt h (by decide)⟩ = BitVec.extractLsb' 4 4 b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ofFin, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    have hm : (0x0f#8 : BitVec 8).getLsbD i = true := by interval_cases i <;> rfl
    rw [hm, Bool.and_true]
  rw [BitVec.toNat_add, nibblePopcountTable_spec, nibblePopcountTable_spec, hlo_eq, hhi_eq]
  have hle1 := popcount_le (BitVec.extractLsb' 0 4 b)
  have hle2 := popcount_le (BitVec.extractLsb' 4 4 b)
  rw [Nat.mod_eq_of_lt (by omega), ← popcount_split (w := 8) (k := 4) (m := 4) rfl b]

/-! ### 2. Exact Intel SSE2/SSSE3 Intrinsics & SSE Muła (`Table 2`, `Fig. 9`, `main.tex:584-665`) -/

/-- `_mm_setr_epi8`: construct a 128-bit vector from 16 bytes. -/
def mmSetrEpi8 (bs : Fin 16 → BitVec 8) : BitVec 128 := ofBytes128 bs

/-- `_mm_set1_epi8`: broadcast one byte across all 16 lanes of a 128-bit vector. -/
def mmSet1Epi8 (b : BitVec 8) : BitVec 128 := ofBytes128 fun _ ↦ b

/-- `_mm_and_si128` (`pand`): 128-bit bitwise AND (`Table 2`). -/
def mmAndSi128 (a b : BitVec 128) : BitVec 128 := a &&& b

/-- `_mm_srli_epi16` (`psrlw`): shift each of the eight 16-bit lanes right logically by `imm` bits
(`Table 2`, `main.tex:618, 652`). -/
def mmSrliEpi16 (v : BitVec 128) (imm : ℕ) : BitVec 128 :=
  Cslib.BitString.equivBitVec fun idx : Fin 128 ↦
    ((BitVec.extractLsb' ((idx.val / 16) * 16) 16 v) >>> imm).getLsbD (idx.val % 16)

/-- `_mm_shuffle_epi8` (`pshufb`): exact Intel SSSE3 byte-shuffle semantics (`Table 2`,
`main.tex:590-597, 647`): for each byte `i < 16`, if bit 7 of `m_i` is set then `0`, else
`a[m_i & 0x0f]`. -/
def mmShuffleEpi8 (a m : BitVec 128) : BitVec 128 :=
  ofBytes128 fun i ↦
    let mi := byte128 m i
    if mi.getLsbD 7 then 0#8 else byte128 a ⟨mi.toNat % 16, Nat.mod_lt _ (by omega)⟩

/-- `_mm_add_epi8` (`paddb`): lane-wise 8-bit modular addition across 16 bytes (`Table 2`). -/
def mmAddEpi8 (a b : BitVec 128) : BitVec 128 :=
  ofBytes128 fun i ↦ byte128 a i + byte128 b i

/-- `_mm_sad_epu8` (`psadbw`): sum of absolute unsigned byte differences into the low 16 bits
of each 64-bit lane (`Table 2`, `main.tex:631, 661`). -/
def mmSadEpu8 (a b : BitVec 128) : BitVec 128 :=
  ofLanes64Of128 fun q ↦
    BitVec.ofNat 64 (∑ r : Fin 8,
      Int.natAbs ((byte128 a ⟨8 * q.val + r.val, by omega⟩).toNat -
        (byte128 b ⟨8 * q.val + r.val, by omega⟩).toNat))

/-- `pshufb` examples from `main.tex:595-596`:
1. Mask `(0, 1, ..., 15)` is the identity function.
2. Mask `(15, 14, ..., 0)` reverses byte order.
3. Mask `(0, 0, ..., 0)` repeats byte `0` sixteen times. -/
theorem pshufb_prose_examples (v : BitVec 128) :
    mmShuffleEpi8 v (mmSetrEpi8 fun i ↦ BitVec.ofNat 8 i.val) = v ∧
      (∀ i : Fin 16,
        byte128 (mmShuffleEpi8 v (mmSetrEpi8 fun j ↦ BitVec.ofNat 8 (15 - j.val))) i =
          byte128 v ⟨15 - i.val, by omega⟩) ∧
      (∀ i : Fin 16, byte128 (mmShuffleEpi8 v (mmSet1Epi8 0#8)) i = byte128 v 0) := by
  refine ⟨?_, ?_, ?_⟩
  · apply bitVec128_eq_of_byte128_eq
    intro i
    unfold mmShuffleEpi8 mmSetrEpi8
    simp only [byte128_ofBytes128]
    have h7 : (BitVec.ofNat 8 i.val).getLsbD 7 = false := by
      fin_cases i <;> rfl
    have hmod : (BitVec.ofNat 8 i.val).toNat % 16 = i.val := by
      have h1 : i.val % 2 ^ 8 = i.val := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt i.isLt]
    simp only [h7, Bool.false_eq_true, ↓reduceIte, hmod, Fin.eta]
  · intro i
    unfold mmShuffleEpi8 mmSetrEpi8
    simp only [byte128_ofBytes128]
    have h7 : (BitVec.ofNat 8 (15 - i.val)).getLsbD 7 = false := by
      fin_cases i <;> rfl
    have hmod : (BitVec.ofNat 8 (15 - i.val)).toNat % 16 = 15 - i.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [h7, Bool.false_eq_true, ↓reduceIte, hmod]
  · intro i
    unfold mmShuffleEpi8 mmSet1Epi8
    simp only [byte128_ofBytes128]
    rfl

/-- Hardware shift-and-mask identity for `psrlw` (`_mm_srli_epi16(v, 4) & 0x0f`, `Fig. 9`,
`main.tex:617-618`): even though `psrlw` shifts 16-bit lanes and spills the low nibble of each
odd byte into the high nibble of the preceding even byte, masking by `0x0f` recovers the exact
high nibble `(byte128 v i) >>> 4` of every byte `i : Fin 16`. -/
theorem byte128_srli16_and_0x0f (v : BitVec 128) (i : Fin 16) :
    byte128 (mmAndSi128 (mmSrliEpi16 v 4) (mmSet1Epi8 0x0f#8)) i =
      (byte128 v i >>> 4) &&& 0x0f#8 := by
  unfold mmAndSi128 mmSet1Epi8
  rw [byte128_and, byte128_ofBytes128]
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hr4 : r < 4
  · have hm : (0x0f#8 : BitVec 8).getLsbD r = true := by interval_cases r <;> rfl
    rw [hm, Bool.and_true, Bool.and_true]
    unfold byte128 mmSrliEpi16
    have hlt128 : i.val * 8 + r < 128 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
    have hget := Cslib.BitString.getLsbD_equivBitVec
      (fun idx : Fin 128 ↦
        ((BitVec.extractLsb' ((idx.val / 16) * 16) 16 v) >>> 4).getLsbD (idx.val % 16))
      ⟨i.val * 8 + r, hlt128⟩
    rw [hget, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    have hr4_8 : 4 + r < 8 := by omega
    have hrem16 : 4 + (i.val * 8 + r) % 16 < 16 := by omega
    rw [decide_eq_true hrem16, decide_eq_true hr4_8, Bool.true_and, Bool.true_and]
    congr 1
    dsimp only
    omega
  · have hm : (0x0f#8 : BitVec 8).getLsbD r = false := by interval_cases r <;> rfl
    simp [hm]

/-- Exact translation of Muła's 128-bit SSE byte-wise population count (`Fig. 9`, `fig:mula`,
`main.tex:613-624`). -/
def sseMulaCountBytes (v : BitVec 128) : BitVec 128 :=
  let lookup := mmSetrEpi8 nibblePopcountTable
  let lowMask := mmSet1Epi8 0x0f#8
  let lo := mmAndSi128 v lowMask
  let hi := mmAndSi128 (mmSrliEpi16 v 4) lowMask
  let cnt1 := mmShuffleEpi8 lookup lo
  let cnt2 := mmShuffleEpi8 lookup hi
  mmAddEpi8 cnt1 cnt2

/-- Byte-wise correctness of SSE Muła (`Fig. 9`, `main.tex:601-624`): each of the 16 output bytes
equals the population count of the corresponding input byte (in `[0, 8]`). -/
theorem sseMulaCountBytes_byte (v : BitVec 128) (i : Fin 16) :
    (byte128 (sseMulaCountBytes v) i).toNat = popcount (byte128 v i) := by
  unfold sseMulaCountBytes mmAddEpi8 mmShuffleEpi8
  rw [byte128_ofBytes128]
  simp only [byte128_ofBytes128, mmSetrEpi8]
  have hlo : byte128 (mmAndSi128 v (mmSet1Epi8 0x0f#8)) i = byte128 v i &&& 0x0f#8 := by
    unfold mmAndSi128 mmSet1Epi8; rw [byte128_and, byte128_ofBytes128]
  have hhi := byte128_srli16_and_0x0f v i
  simp only [hlo, hhi]
  have h7_lo : (byte128 v i &&& 0x0f#8).getLsbD 7 = false := by
    rw [BitVec.getLsbD_and]; simp
  have h7_hi : ((byte128 v i >>> 4) &&& 0x0f#8).getLsbD 7 = false := by
    rw [BitVec.getLsbD_and]; simp
  have hlt_lo : (byte128 v i &&& 0x0f#8).toNat < 16 := by
    have h : (byte128 v i &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt h (by decide)
  have hlt_hi : ((byte128 v i >>> 4) &&& 0x0f#8).toNat < 16 := by
    have h : ((byte128 v i >>> 4) &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt h (by decide)
  simp only [h7_lo, h7_hi, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt hlt_lo, Nat.mod_eq_of_lt hlt_hi]
  exact byte_popcount_nibble_lookup (byte128 v i)

/-- Batched SSE Muła (`main.tex:631`): accumulate `sseMulaCountBytes` across `vs` using `paddb`,
then horizontally sum bytes into two 64-bit lanes via `psadbw(..., 0)`. -/
def sseMulaBatch (vs : List (BitVec 128)) : BitVec 128 :=
  let acc := vs.foldl (fun s v ↦ mmAddEpi8 s (sseMulaCountBytes v)) 0#128
  mmSadEpu8 acc 0#128

private theorem foldl_mmAddEpi8_byte (vs : List (BitVec 128)) (init : BitVec 128) (i : Fin 16) :
    (byte128 (vs.foldl (fun s v ↦ mmAddEpi8 s (sseMulaCountBytes v)) init) i).toNat =
      ((byte128 init i).toNat + (vs.map fun v ↦ popcount (byte128 v i)).sum) % 256 := by
  induction vs generalizing init with
  | nil => simp [Nat.mod_eq_of_lt (byte128 init i).isLt]
  | cons v vs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    unfold mmAddEpi8
    rw [byte128_ofBytes128, BitVec.toNat_add, sseMulaCountBytes_byte, Nat.mod_add_mod,
      Nat.add_assoc]

/-- 31-call overflow-free accumulation theorem for SSE Muła (`main.tex:631`):
summing up to 31 calls to `sseMulaCountBytes` with `_mm_add_epi8` and reducing with
`_mm_sad_epu8(..., 0)` yields exact 64-bit half-vector counts whose sum equals
`bitsetPopcount vs`. -/
theorem sseMulaBatch_eq_popcount (vs : List (BitVec 128)) (hlen : vs.length ≤ 31) :
    (lane64Of128 (sseMulaBatch vs) 0).toNat + (lane64Of128 (sseMulaBatch vs) 1).toNat =
      bitsetPopcount vs := by
  have hbyte_sum_le :
      ∀ i : Fin 16, (vs.map fun v ↦ popcount (byte128 v i)).sum ≤ 8 * vs.length := by
    clear hlen
    intro i
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hv := popcount_le (byte128 v i)
      omega
  have hbyte_exact : ∀ i : Fin 16,
      (byte128 (vs.foldl (fun s v ↦ mmAddEpi8 s (sseMulaCountBytes v)) 0#128) i).toNat =
        (vs.map fun v ↦ popcount (byte128 v i)).sum := fun i ↦ by
    rw [foldl_mmAddEpi8_byte]
    have h0 : byte128 0#128 i = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold byte128; simp [hr]
    rw [h0, BitVec.toNat_zero, Nat.zero_add, Nat.mod_eq_of_lt]
    have := hbyte_sum_le i
    omega
  have hsad_lane : ∀ q : Fin 2,
      (lane64Of128 (sseMulaBatch vs) q).toNat =
        ∑ r : Fin 8, (vs.map fun v ↦ popcount (byte128 v ⟨8 * q.val + r.val, by omega⟩)).sum := by
    intro q
    unfold sseMulaBatch mmSadEpu8
    rw [lane64Of128_ofLanes64Of128, BitVec.toNat_ofNat]
    have h0 : ∀ i : Fin 16, (byte128 0#128 i).toNat = 0 := fun i ↦ by
      have : byte128 0#128 i = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold byte128; simp [hr]
      simp [this]
    have hsum_eq :
        ∑ r : Fin 8, Int.natAbs
            ((byte128 (vs.foldl (fun s v ↦ mmAddEpi8 s (sseMulaCountBytes v)) 0#128)
              ⟨8 * q.val + r.val, by omega⟩).toNat -
              (byte128 0#128 ⟨8 * q.val + r.val, by omega⟩).toNat) =
          ∑ r : Fin 8,
            (vs.map fun v ↦ popcount (byte128 v ⟨8 * q.val + r.val, by omega⟩)).sum := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [h0, hbyte_exact]
      simp only [Int.ofNat_zero, sub_zero, Int.natAbs_natCast]
    rw [hsum_eq, Nat.mod_eq_of_lt]
    have hle :
        ∑ r : Fin 8, (vs.map fun v ↦ popcount (byte128 v ⟨8 * q.val + r.val, by omega⟩)).sum ≤
          ∑ _r : Fin 8, 248 :=
      Finset.sum_le_sum fun r _ ↦ le_trans (hbyte_sum_le _) (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  rw [hsad_lane 0, hsad_lane 1]
  have h16 : ∀ f : Fin 16 → ℕ,
      (∑ r : Fin 8, f ⟨8 * (0 : Fin 2).val + r.val, by omega⟩) +
        (∑ r : Fin 8, f ⟨8 * (1 : Fin 2).val + r.val, by omega⟩) =
        ∑ i : Fin 16, f i := by
    intro f
    let g : ℕ → ℕ := fun k ↦ f ⟨k % 16, Nat.mod_lt k (by omega)⟩
    have h0 : ∑ r : Fin 8, f ⟨8 * (0 : Fin 2).val + r.val, by omega⟩ =
        ∑ k ∈ Finset.range 8, g k := by
      rw [← Fin.sum_univ_eq_sum_range g 8]
      refine Finset.sum_congr rfl fun r _ ↦ by
        simp [g, Nat.mod_eq_of_lt (by omega : r.val < 16)]
    have h1 : ∑ r : Fin 8, f ⟨8 * (1 : Fin 2).val + r.val, by omega⟩ =
        ∑ k ∈ Finset.range 8, g (8 + k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (8 + k)) 8]
      refine Finset.sum_congr rfl fun r _ ↦ by
        simp [g, Nat.mod_eq_of_lt (by omega : 8 + r.val < 16)]
    have htot : ∑ i : Fin 16, f i = ∑ k ∈ Finset.range 16, g k := by
      rw [← Fin.sum_univ_eq_sum_range g 16]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [g, Nat.mod_eq_of_lt i.isLt]
    rw [h0, h1, htot, show (16 : ℕ) = 8 + 8 by rfl, Finset.sum_range_add]
  rw [h16 (fun i ↦ (vs.map fun v ↦ popcount (byte128 v i)).sum)]
  clear hbyte_sum_le hbyte_exact hsad_lane h16 hlen
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, bitsetPopcount_cons]
    exact congrArg (· + bitsetPopcount vs) (popcount_extractLsb'_sum 16 8 v).symm

/-- Sharpness of the 31-call SSE accumulation bound (`main.tex:631`): at `32` all-ones 128-bit
vectors, every 8-bit lane sums to `8 * 32 = 256 ≡ 0 (mod 256)`, overflowing to `0 ≠ 4096`. -/
theorem sseMulaBatch_overflow_at_32 :
    let vs := List.replicate 32 (BitVec.allOnes 128)
    sseMulaBatch vs = 0#128 ∧ bitsetPopcount vs = 4096 := by
  intro vs
  have hbyte_allOnes : ∀ i : Fin 16, byte128 (BitVec.allOnes 128) i = BitVec.allOnes 8 := fun i ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    unfold byte128
    have hlt : i.val * 8 + r < 128 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_allOnes, decide_eq_true hlt, decide_eq_true hr]
  have hacc0 : vs.foldl (fun s v ↦ mmAddEpi8 s (sseMulaCountBytes v)) 0#128 = 0#128 := by
    apply bitVec128_eq_of_byte128_eq
    intro i
    apply BitVec.eq_of_toNat_eq
    rw [foldl_mmAddEpi8_byte]
    have h0 : byte128 0#128 i = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold byte128; simp [hr]
    rw [h0, BitVec.toNat_zero, Nat.zero_add]
    have hmap : (vs.map fun v ↦ popcount (byte128 v i)).sum = 256 := by
      dsimp only [vs]
      rw [List.map_replicate, List.sum_replicate, hbyte_allOnes, popcount_allOnes]
      rfl
    rw [hmap]
  constructor
  · unfold sseMulaBatch
    rw [hacc0]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    unfold mmSadEpu8 ofLanes64Of128
    have hget := Cslib.BitString.getLsbD_equivBitVec
      (fun idx : Fin 128 ↦
        (BitVec.ofNat 64 (∑ r : Fin 8,
          Int.natAbs ((byte128 0#128 ⟨8 * (idx.val / 64) + r.val, by omega⟩).toNat -
            (byte128 0#128 ⟨8 * (idx.val / 64) + r.val, by omega⟩).toNat))).getLsbD
          (idx.val % 64))
      ⟨k, hk⟩
    rw [hget]
    have h0 : ∀ i : Fin 16, (byte128 0#128 i).toNat = 0 := fun i ↦ by
      have : byte128 0#128 i = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold byte128; simp [hr]
      simp [this]
    simp [h0]
  · dsimp only [vs]
    rw [bitsetPopcount_replicate, popcount_allOnes]

/-! ### 3. Exact Intel AVX2 Intrinsics & AVX2 Muła (`Section 3`, `Fig. 10`, `main.tex:667-705`) -/

/-- `_mm256_setr_epi8`: construct a 256-bit AVX2 vector from 32 bytes. -/
def mm256SetrEpi8 (bs : Fin 32 → BitVec 8) : BitVec 256 := ofBytes256 bs

/-- `_mm256_set1_epi8`: broadcast one byte across all 32 bytes of a 256-bit AVX2 vector. -/
def mm256Set1Epi8 (b : BitVec 8) : BitVec 256 := ofBytes256 fun _ ↦ b

/-- `_mm256_setzero_si256`: zero 256-bit AVX2 vector. -/
def mm256SetzeroSi256 : BitVec 256 := 0#256

/-- `_mm256_and_si256` (`vpand`): 256-bit bitwise AND. -/
def mm256AndSi256 (a b : BitVec 256) : BitVec 256 := a &&& b

/-- `_mm256_or_si256` (`vpor`): 256-bit bitwise OR. -/
def mm256OrSi256 (a b : BitVec 256) : BitVec 256 := a ||| b

/-- `_mm256_xor_si256` (`vpxor`): 256-bit bitwise XOR. -/
def mm256XorSi256 (a b : BitVec 256) : BitVec 256 := a ^^^ b

/-- `_mm256_srli_epi32` (`vpsrld`): shift each of the eight 32-bit lanes right logically by `imm`
bits (`Fig. 10`, `main.tex:686`). -/
def mm256SrliEpi32 (v : BitVec 256) (imm : ℕ) : BitVec 256 :=
  Cslib.BitString.equivBitVec fun idx : Fin 256 ↦
    ((BitVec.extractLsb' ((idx.val / 32) * 32) 32 v) >>> imm).getLsbD (idx.val % 32)

/-- `_mm256_shuffle_epi8` (`vpshufb`): exact Intel AVX2 two-lane 128-bit byte shuffle
(`Fig. 10`, `main.tex:687-688`): bytes `0..15` shuffle independently within the low 128-bit lane
(`a[0..15]`), bytes `16..31` shuffle independently within the high 128-bit lane (`a[16..31]`),
and bit 7 of any control byte zeroes the output byte. -/
def mm256ShuffleEpi8 (a m : BitVec 256) : BitVec 256 :=
  ofBytes256 fun i ↦
    let mi := byte256 m i
    if mi.getLsbD 7 then 0#8
    else
      let laneBase := (i.val / 16) * 16
      byte256 a ⟨laneBase + mi.toNat % 16, by omega⟩

/-- `_mm256_add_epi8` (`vpaddb`): lane-wise 8-bit modular addition across 32 bytes (`Fig. 10`). -/
def mm256AddEpi8 (a b : BitVec 256) : BitVec 256 :=
  ofBytes256 fun i ↦ byte256 a i + byte256 b i

/-- `_mm256_sad_epu8` (`vpsadbw`): sum of absolute unsigned byte differences into the low 16 bits
of each of the four 64-bit lanes (`Fig. 10`, `main.tex:690`). -/
def mm256SadEpu8 (a b : BitVec 256) : BitVec 256 :=
  ofLanes64Of256 fun q ↦
    BitVec.ofNat 64 (∑ r : Fin 8,
      Int.natAbs ((byte256 a ⟨8 * q.val + r.val, by omega⟩).toNat -
        (byte256 b ⟨8 * q.val + r.val, by omega⟩).toNat))

/-- `_mm256_add_epi64` (`vpaddq`): lane-wise 64-bit modular addition across 4 lanes (`Fig. 12`). -/
def mm256AddEpi64 (a b : BitVec 256) : BitVec 256 :=
  ofLanes64Of256 fun q ↦ lane64Of256 a q + lane64Of256 b q

/-- `_mm256_slli_epi64` (`vpsllq`): lane-wise 64-bit logical left shift across 4 lanes
(`Fig. 12`). -/
def mm256SlliEpi64 (a : BitVec 256) (imm : ℕ) : BitVec 256 :=
  ofLanes64Of256 fun q ↦ lane64Of256 a q <<< imm

/-- `_mm256_extract_epi64`: extract 64-bit lane `q` (`0 ≤ q < 4`, `Fig. 12`). -/
def mm256ExtractEpi64 (a : BitVec 256) (q : Fin 4) : BitVec 64 :=
  lane64Of256 a q

/-- Hardware shift-and-mask identity for `vpsrld` (`_mm256_srli_epi32(v, 4) & 0x0f`, `Fig. 10`,
`main.tex:686`): masking with `0x0f` discards inter-byte spill inside each 32-bit lane and recovers
the exact high nibble `(byte256 v i) >>> 4` of every byte `i : Fin 32`. -/
theorem byte256_srli32_and_0x0f (v : BitVec 256) (i : Fin 32) :
    byte256 (mm256AndSi256 (mm256SrliEpi32 v 4) (mm256Set1Epi8 0x0f#8)) i =
      (byte256 v i >>> 4) &&& 0x0f#8 := by
  unfold mm256AndSi256 mm256Set1Epi8
  rw [byte256_and, byte256_ofBytes256]
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hr4 : r < 4
  · have hm : (0x0f#8 : BitVec 8).getLsbD r = true := by interval_cases r <;> rfl
    rw [hm, Bool.and_true, Bool.and_true]
    unfold byte256 mm256SrliEpi32
    have hlt256 : i.val * 8 + r < 256 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
    have hget := Cslib.BitString.getLsbD_equivBitVec
      (fun idx : Fin 256 ↦
        ((BitVec.extractLsb' ((idx.val / 32) * 32) 32 v) >>> 4).getLsbD (idx.val % 32))
      ⟨i.val * 8 + r, hlt256⟩
    rw [hget, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    have hr4_8 : 4 + r < 8 := by omega
    have hrem32 : 4 + (i.val * 8 + r) % 32 < 32 := by omega
    rw [decide_eq_true hrem32, decide_eq_true hr4_8, Bool.true_and, Bool.true_and]
    congr 1
    dsimp only
    omega
  · have hm : (0x0f#8 : BitVec 8).getLsbD r = false := by interval_cases r <;> rfl
    simp [hm]

/-- Duplicated 32-byte lookup table for AVX2 `vpshufb` (`Fig. 10`, `main.tex:683`), repeating
`nibblePopcountTable` across both 128-bit lanes. -/
def avx2LookupTable : Fin 32 → BitVec 8 :=
  fun i ↦ nibblePopcountTable ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩

/-- Byte-wise phase of AVX2 Muła (`Fig. 10`, `main.tex:682-689`), returning 32 byte counts
in `[0, 8]` prior to `_mm256_sad_epu8`. -/
def avx2MulaCountBytes (v : BitVec 256) : BitVec 256 :=
  let lookup := mm256SetrEpi8 avx2LookupTable
  let lowMask := mm256Set1Epi8 0x0f#8
  let lo := mm256AndSi256 v lowMask
  let hi := mm256AndSi256 (mm256SrliEpi32 v 4) lowMask
  let popcnt1 := mm256ShuffleEpi8 lookup lo
  let popcnt2 := mm256ShuffleEpi8 lookup hi
  mm256AddEpi8 popcnt1 popcnt2

/-- Exact translation of AVX2 Muła `count(__m256i v)` (`Fig. 10`, `fig:avxmula`,
`main.tex:681-691`), returning four 64-bit population counts in the four 64-bit lanes. -/
def avx2MulaCount (v : BitVec 256) : BitVec 256 :=
  mm256SadEpu8 (avx2MulaCountBytes v) mm256SetzeroSi256

/-- Byte-wise correctness of AVX2 Muła (`Fig. 10`, `main.tex:699-700`): each of the 32 bytes
equals `popcount (byte256 v i)` (in `[0, 8]`). -/
theorem avx2MulaCountBytes_byte (v : BitVec 256) (i : Fin 32) :
    (byte256 (avx2MulaCountBytes v) i).toNat = popcount (byte256 v i) := by
  unfold avx2MulaCountBytes mm256AddEpi8 mm256ShuffleEpi8
  rw [byte256_ofBytes256]
  simp only [byte256_ofBytes256, mm256SetrEpi8]
  have hlo : byte256 (mm256AndSi256 v (mm256Set1Epi8 0x0f#8)) i = byte256 v i &&& 0x0f#8 := by
    unfold mm256AndSi256 mm256Set1Epi8; rw [byte256_and, byte256_ofBytes256]
  have hhi := byte256_srli32_and_0x0f v i
  simp only [hlo, hhi]
  have h7_lo : (byte256 v i &&& 0x0f#8).getLsbD 7 = false := by
    rw [BitVec.getLsbD_and]; simp
  have h7_hi : ((byte256 v i >>> 4) &&& 0x0f#8).getLsbD 7 = false := by
    rw [BitVec.getLsbD_and]; simp
  have hlt_lo : (byte256 v i &&& 0x0f#8).toNat < 16 := by
    have h : (byte256 v i &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt h (by decide)
  have hlt_hi : ((byte256 v i >>> 4) &&& 0x0f#8).toNat < 16 := by
    have h : ((byte256 v i >>> 4) &&& 0x0f#8).toNat ≤ (0x0f#8 : BitVec 8).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt h (by decide)
  have hmod_lane : ∀ (n : ℕ), n < 16 → (i.val / 16 * 16 + n) % 16 = n := fun n hn ↦ by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hn]
  simp only [h7_lo, h7_hi, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt hlt_lo, Nat.mod_eq_of_lt hlt_hi,
    avx2LookupTable, hmod_lane _ hlt_lo, hmod_lane _ hlt_hi]
  exact byte_popcount_nibble_lookup (byte256 v i)

/-- Per-64-bit-lane correctness of `Fig. 10` (`avx2MulaCount`, `main.tex:674, 681-695`):
each of the four 64-bit lanes `q : Fin 4` equals the population count of the `q`-th 64-bit word
of `v` (and lies in `[0, 64]`). -/
theorem avx2MulaCount_lane64 (v : BitVec 256) (q : Fin 4) :
    (mm256ExtractEpi64 (avx2MulaCount v) q).toNat = popcount (lane64Of256 v q) ∧
      (mm256ExtractEpi64 (avx2MulaCount v) q).toNat ≤ 64 := by
  have h0 : ∀ i : Fin 32, (byte256 0#256 i).toNat = 0 := fun i ↦ by
    have : byte256 0#256 i = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold byte256; simp [hr]
    simp [this]
  have hlane : (mm256ExtractEpi64 (avx2MulaCount v) q).toNat = popcount (lane64Of256 v q) := by
    unfold mm256ExtractEpi64 avx2MulaCount mm256SadEpu8 mm256SetzeroSi256
    rw [lane64Of256_ofLanes64Of256, BitVec.toNat_ofNat]
    have hsum :
        ∑ r : Fin 8, Int.natAbs
            ((byte256 (avx2MulaCountBytes v) ⟨8 * q.val + r.val, by omega⟩).toNat -
              (byte256 0#256 ⟨8 * q.val + r.val, by omega⟩).toNat) =
          popcount (lane64Of256 v q) := by
      rw [popcount_extractLsb'_sum 8 8 (lane64Of256 v q)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [h0, avx2MulaCountBytes_byte]
      simp only [Int.ofNat_zero, sub_zero, Int.natAbs_natCast]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      unfold byte256 lane64Of256
      have hb64 : r.val * 8 + b < 8 * 8 := by omega
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
        decide_eq_true hb, decide_eq_true hb64, Bool.true_and, Bool.true_and]
      congr 1
      dsimp only
      ring
    rw [hsum, Nat.mod_eq_of_lt (lt_of_le_of_lt (popcount_le _) (by norm_num))]
  exact ⟨hlane, hlane ▸ popcount_le _⟩

/-- Summing the four 64-bit output lanes of `avx2MulaCount v` equals `popcount v` (`Fig. 10`). -/
theorem avx2MulaCount_sum_lanes (v : BitVec 256) :
    (∑ q : Fin 4, (mm256ExtractEpi64 (avx2MulaCount v) q).toNat) = popcount v := by
  rw [popcount_extractLsb'_sum 4 64 v]
  exact Finset.sum_congr rfl fun q _ ↦ (avx2MulaCount_lane64 v q).1

/-- Batched AVX2 Muła (`main.tex:698-702`): accumulate `avx2MulaCountBytes` with `vpaddb` across
`vs` (e.g. 16 vectors = 512 B, or up to 31 vectors since `8 * 31 = 248 < 256`), then reduce once
with `vpsadbw(..., 0)`. -/
def avx2MulaBatch (vs : List (BitVec 256)) : BitVec 256 :=
  let acc := vs.foldl (fun s v ↦ mm256AddEpi8 s (avx2MulaCountBytes v)) mm256SetzeroSi256
  mm256SadEpu8 acc mm256SetzeroSi256

private theorem foldl_mm256AddEpi8_byte (vs : List (BitVec 256)) (init : BitVec 256) (i : Fin 32) :
    (byte256 (vs.foldl (fun s v ↦ mm256AddEpi8 s (avx2MulaCountBytes v)) init) i).toNat =
      ((byte256 init i).toNat + (vs.map fun v ↦ popcount (byte256 v i)).sum) % 256 := by
  induction vs generalizing init with
  | nil => simp [Nat.mod_eq_of_lt (byte256 init i).isLt]
  | cons v vs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    unfold mm256AddEpi8
    rw [byte256_ofBytes256, BitVec.toNat_add, avx2MulaCountBytes_byte, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Batched AVX2 Muła correctness for `vs.length ≤ 31` (covering both the 16-vector 512 B block
`8 * 16 = 128 < 256` and the maximum 31-vector bound `8 * 31 = 248 < 256`, `main.tex:698-702`). -/
theorem avx2MulaBatch_eq_popcount (vs : List (BitVec 256)) (hlen : vs.length ≤ 31) :
    (∑ q : Fin 4, (mm256ExtractEpi64 (avx2MulaBatch vs) q).toNat) = bitsetPopcount vs := by
  have hbyte_sum_le :
      ∀ i : Fin 32, (vs.map fun v ↦ popcount (byte256 v i)).sum ≤ 8 * vs.length := by
    clear hlen
    intro i
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hv := popcount_le (byte256 v i)
      omega
  have h0 : ∀ i : Fin 32, (byte256 0#256 i).toNat = 0 := fun i ↦ by
    have : byte256 0#256 i = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold byte256; simp [hr]
    simp [this]
  have hbyte_exact : ∀ i : Fin 32,
      (byte256 (vs.foldl (fun s v ↦ mm256AddEpi8 s (avx2MulaCountBytes v)) 0#256) i).toNat =
        (vs.map fun v ↦ popcount (byte256 v i)).sum := fun i ↦ by
    rw [foldl_mm256AddEpi8_byte, h0, Nat.zero_add, Nat.mod_eq_of_lt]
    have := hbyte_sum_le i
    omega
  have hlane : ∀ q : Fin 4,
      (mm256ExtractEpi64 (avx2MulaBatch vs) q).toNat =
        ∑ r : Fin 8, (vs.map fun v ↦ popcount (byte256 v ⟨8 * q.val + r.val, by omega⟩)).sum := by
    intro q
    unfold mm256ExtractEpi64 avx2MulaBatch mm256SadEpu8 mm256SetzeroSi256
    rw [lane64Of256_ofLanes64Of256, BitVec.toNat_ofNat]
    have hsum_eq :
        ∑ r : Fin 8, Int.natAbs
            ((byte256 (vs.foldl (fun s v ↦ mm256AddEpi8 s (avx2MulaCountBytes v)) 0#256)
              ⟨8 * q.val + r.val, by omega⟩).toNat -
              (byte256 0#256 ⟨8 * q.val + r.val, by omega⟩).toNat) =
          ∑ r : Fin 8,
            (vs.map fun v ↦ popcount (byte256 v ⟨8 * q.val + r.val, by omega⟩)).sum := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [h0, hbyte_exact]
      simp only [Int.ofNat_zero, sub_zero, Int.natAbs_natCast]
    rw [hsum_eq, Nat.mod_eq_of_lt]
    have hle :
        ∑ r : Fin 8, (vs.map fun v ↦ popcount (byte256 v ⟨8 * q.val + r.val, by omega⟩)).sum ≤
          ∑ _r : Fin 8, 248 :=
      Finset.sum_le_sum fun r _ ↦ le_trans (hbyte_sum_le _) (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  simp_rw [hlane]
  have h32 : ∀ f : Fin 32 → ℕ,
      (∑ q : Fin 4, ∑ r : Fin 8, f ⟨8 * q.val + r.val, by omega⟩) = ∑ i : Fin 32, f i := by
    intro f
    let g : ℕ → ℕ := fun k ↦ f ⟨k % 32, Nat.mod_lt k (by omega)⟩
    have hinner : ∀ q : Fin 4,
        ∑ r : Fin 8, f ⟨8 * q.val + r.val, by omega⟩ = ∑ r ∈ Finset.range 8, g (q.val * 8 + r) := by
      intro q
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ g (q.val * 8 + r)) 8]
      refine Finset.sum_congr rfl fun r _ ↦ by
        have hlt : q.val * 8 + r.val < 32 := by omega
        have hidx : 8 * q.val + r.val = q.val * 8 + r.val := by omega
        simp [g, Nat.mod_eq_of_lt hlt, hidx]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun q ↦ ∑ r ∈ Finset.range 8, g (q * 8 + r)) 4]
    have htot : ∑ i : Fin 32, f i = ∑ k ∈ Finset.range 32, g k := by
      rw [← Fin.sum_univ_eq_sum_range g 32]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [g, Nat.mod_eq_of_lt i.isLt]
    rw [htot]
    have hgen : ∀ n : ℕ, ∑ k ∈ Finset.range (n * 8), g k =
        ∑ q ∈ Finset.range n, ∑ r ∈ Finset.range 8, g (q * 8 + r) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_range_succ]
    exact (hgen 4).symm
  rw [h32 (fun i ↦ (vs.map fun v ↦ popcount (byte256 v i)).sum)]
  clear hbyte_sum_le h0 hbyte_exact hlane h32 hlen
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, bitsetPopcount_cons]
    exact congrArg (· + bitsetPopcount vs) (popcount_extractLsb'_sum 32 8 v).symm

/-- Sharpness of the 31-call AVX2 accumulation bound (`main.tex:702`): at `32` all-ones 256-bit
vectors, every 8-bit lane wraps `8 * 32 = 256 ≡ 0 (mod 256)`, yielding `0 ≠ 8192`. -/
theorem avx2MulaBatch_overflow_at_32 :
    let vs := List.replicate 32 (BitVec.allOnes 256)
    avx2MulaBatch vs = 0#256 ∧ bitsetPopcount vs = 8192 := by
  intro vs
  have hbyte_allOnes : ∀ i : Fin 32, byte256 (BitVec.allOnes 256) i = BitVec.allOnes 8 := fun i ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    unfold byte256
    have hlt : i.val * 8 + r < 256 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_allOnes, decide_eq_true hlt, decide_eq_true hr]
  have h0 : ∀ i : Fin 32, byte256 0#256 i = 0#8 := fun i ↦ by
    apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold byte256; simp [hr]
  have hacc0 : vs.foldl (fun s v ↦ mm256AddEpi8 s (avx2MulaCountBytes v)) 0#256 = 0#256 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hlane : byte256 (vs.foldl (fun s v ↦ mm256AddEpi8 s (avx2MulaCountBytes v)) 0#256)
        ⟨k / 8, by omega⟩ = 0#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [foldl_mm256AddEpi8_byte, h0, BitVec.toNat_zero, Nat.zero_add]
      have hmap : (vs.map fun v ↦ popcount (byte256 v ⟨k / 8, by omega⟩)).sum = 256 := by
        dsimp only [vs]
        rw [List.map_replicate, List.sum_replicate, hbyte_allOnes, popcount_allOnes]
        rfl
      rw [hmap]
    have hbit := congrArg (fun v : BitVec 8 ↦ v.getLsbD (k % 8)) hlane
    unfold byte256 at hbit
    have hmod : k % 8 < 8 := Nat.mod_lt k (by omega)
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true hmod, Bool.true_and,
      BitVec.getLsbD_zero] at hbit
    have hidx : k / 8 * 8 + k % 8 = k := by omega
    simpa [hidx] using hbit
  constructor
  · unfold avx2MulaBatch mm256SetzeroSi256
    rw [hacc0]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    unfold mm256SadEpu8 ofLanes64Of256
    have hget := Cslib.BitString.getLsbD_equivBitVec
      (fun idx : Fin 256 ↦
        (BitVec.ofNat 64 (∑ r : Fin 8,
          Int.natAbs ((byte256 0#256 ⟨8 * (idx.val / 64) + r.val, by omega⟩).toNat -
            (byte256 0#256 ⟨8 * (idx.val / 64) + r.val, by omega⟩).toNat))).getLsbD
          (idx.val % 64))
      ⟨k, hk⟩
    rw [hget]
    simp [h0]
  · dsimp only [vs]
    rw [bitsetPopcount_replicate, popcount_allOnes]

/-! ### 4. AVX2 CSA (`Fig. 11`) & AVX2 Harley–Seal (`Fig. 12`, `main.tex:707-787`) -/

/-- Exact translation of the AVX2 carry-save adder (`Fig. 11`, `fig:avxcsa`, `main.tex:715-719`). -/
def avx2CSA (a b c : BitVec 256) : BitVec 256 × BitVec 256 :=
  let u := mm256XorSi256 a b
  (mm256OrSi256 (mm256AndSi256 a b) (mm256AndSi256 u c), mm256XorSi256 u c)

/-- `avx2CSA` is identical to the 256-bit specialization of `csa`. -/
theorem avx2CSA_eq_csa (a b c : BitVec 256) : avx2CSA a b c = csa a b c := by
  ext1
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [(csa_getLsbD a b c i).1, csaBitHigh_eq_maj3]
    unfold avx2CSA mm256OrSi256 mm256AndSi256 mm256XorSi256 Cslib.Circuits.Boolean.maj3
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [(csa_getLsbD a b c i).2]
    unfold avx2CSA mm256XorSi256
    simp only [BitVec.getLsbD_xor]
    generalize a.getLsbD i = x
    generalize b.getLsbD i = y
    generalize c.getLsbD i = z
    have h1 := csaBit_spec x y z
    rw [csaBitHigh_eq_maj3] at h1
    cases hL : csaBitLow x y z <;> cases x <;> cases y <;> cases z <;>
      simp_all [Cslib.Circuits.Boolean.maj3]

private def avx2HarleySealLoop :
    List (BitVec 256) → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 →
      BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256 × List (BitVec 256)
  | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 ::
    d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest,
    ones, twos, fours, eights, total =>
    let blk : Fin 16 → BitVec 256 :=
      ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
    let (ones', twos', fours', eights', sixteens) := harleySeal16Block ones twos fours eights blk
    avx2HarleySealLoop rest ones' twos' fours' eights'
      (mm256AddEpi64 total (avx2MulaCount sixteens))
  | rem, ones, twos, fours, eights, total => (ones, twos, fours, eights, total, rem)

/-- Exact translation of the 16-vector AVX2 Harley–Seal algorithm (`Fig. 12`, `fig:avxhs`,
`main.tex:731-770`), assuming input length in 256-bit vectors is divisible by `16`. -/
def avx2HarleySeal (d : List (BitVec 256)) : BitVec 64 :=
  let (ones, twos, fours, eights, total, _rem) :=
    avx2HarleySealLoop d mm256SetzeroSi256 mm256SetzeroSi256 mm256SetzeroSi256
      mm256SetzeroSi256 mm256SetzeroSi256
  let t1 := mm256SlliEpi64 total 4
  let t2 := mm256AddEpi64 t1 (mm256SlliEpi64 (avx2MulaCount eights) 3)
  let t3 := mm256AddEpi64 t2 (mm256SlliEpi64 (avx2MulaCount fours) 2)
  let t4 := mm256AddEpi64 t3 (mm256SlliEpi64 (avx2MulaCount twos) 1)
  let t5 := mm256AddEpi64 t4 (avx2MulaCount ones)
  mm256ExtractEpi64 t5 0 + mm256ExtractEpi64 t5 1 +
    mm256ExtractEpi64 t5 2 + mm256ExtractEpi64 t5 3

private theorem sum_fin16_256 (f : BitVec 256 → ℕ)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 256) :
    ∑ j : Fin 16, f (![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] j) =
      f d0 + f d1 + f d2 + f d3 + f d4 + f d5 + f d6 + f d7 +
      f d8 + f d9 + f d10 + f d11 + f d12 + f d13 + f d14 + f d15 := by
  let v : Fin 16 → BitVec 256 :=
    ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
  let g : ℕ → ℕ := fun k ↦ f (v ⟨k % 16, Nat.mod_lt k (by omega)⟩)
  have hlhs : ∑ j : Fin 16, f (v j) = ∑ k ∈ Finset.range 16, g k := by
    rw [← Fin.sum_univ_eq_sum_range g 16]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [g, Nat.mod_eq_of_lt i.isLt]
  rw [hlhs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, g, v]
  rfl

/-- Unconditional modular correctness of AVX2 Harley–Seal (`Fig. 12`, `main.tex:728-774`):
whenever `16 ∣ d.length`, its `uint64_t` output equals `bitsetPopcount d % 2 ^ 64`. -/
theorem avx2HarleySeal_mod (d : List (BitVec 256)) (hdiv : 16 ∣ d.length) :
    (avx2HarleySeal d).toNat = bitsetPopcount d % 2 ^ 64 := by
  have hloop_lane : ∀ (q : Fin 4) (n : ℕ) (xs : List (BitVec 256)), xs.length = n →
      ∀ (ones twos fours eights total : BitVec 256),
        16 ∣ xs.length →
        let (ones', twos', fours', eights', total', _rem) :=
          avx2HarleySealLoop xs ones twos fours eights total
        (16 * (lane64Of256 total' q).toNat +
            8 * popcount (lane64Of256 eights' q) +
            4 * popcount (lane64Of256 fours' q) +
            2 * popcount (lane64Of256 twos' q) +
            popcount (lane64Of256 ones' q)) % 2 ^ 64 =
          (16 * (lane64Of256 total q).toNat +
            8 * popcount (lane64Of256 eights q) +
            4 * popcount (lane64Of256 fours q) +
            2 * popcount (lane64Of256 twos q) +
            popcount (lane64Of256 ones q) +
            (xs.map fun v ↦ popcount (lane64Of256 v q)).sum) % 2 ^ 64 := by
    intro q n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro xs hlen ones twos fours eights total hxs
      by_cases h0 : xs.length = 0
      · obtain rfl := List.eq_nil_of_length_eq_zero h0
        simp [avx2HarleySealLoop]
      · have hge16 : 16 ≤ xs.length := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hxs
        rcases xs with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7,
          _ | ⟨d8, _ | ⟨d9, _ | ⟨d10, _ | ⟨d11, _ | ⟨d12, _ | ⟨d13, _ | ⟨d14, _ |
            ⟨d15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp only [List.length_nil, List.length_cons] at hge16; omega)
        have hlt : rest.length < n := by simp only [List.length_cons] at hlen; omega
        have hrest : 16 ∣ rest.length := by
          simp only [List.length_cons] at hxs
          omega
        unfold avx2HarleySealLoop
        dsimp only
        let v : Fin 16 → BitVec 256 :=
          ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
        set blk := harleySeal16Block ones twos fours eights v
        have hrec := ih rest.length hlt rest rfl blk.1 blk.2.1 blk.2.2.1 blk.2.2.2.1
          (mm256AddEpi64 total (avx2MulaCount blk.2.2.2.2)) hrest
        dsimp only at hrec
        rw [hrec]
        have hstep := harleySeal16Block_extractLsb'_popcount (q.val * 64) 64
          ones twos fours eights v
        dsimp only at hstep
        have hlane_eq : ∀ x : BitVec 256, BitVec.extractLsb' (q.val * 64) 64 x = lane64Of256 x q :=
          fun _ ↦ rfl
        simp_rw [hlane_eq] at hstep
        rw [sum_fin16_256 (fun x ↦ popcount (lane64Of256 x q))] at hstep
        have htot :
            (lane64Of256 (mm256AddEpi64 total (avx2MulaCount blk.2.2.2.2)) q).toNat =
              ((lane64Of256 total q).toNat + popcount (lane64Of256 blk.2.2.2.2 q)) % 2 ^ 64 := by
          unfold mm256AddEpi64
          rw [lane64Of256_ofLanes64Of256, BitVec.toNat_add]
          have hm := (avx2MulaCount_lane64 blk.2.2.2.2 q).1
          unfold mm256ExtractEpi64 at hm
          rw [hm]
        rw [htot]
        have hmod :
            (16 * (((lane64Of256 total q).toNat + popcount (lane64Of256 blk.2.2.2.2 q)) % 2 ^ 64) +
                8 * popcount (lane64Of256 blk.2.2.2.1 q) +
                4 * popcount (lane64Of256 blk.2.2.1 q) +
                2 * popcount (lane64Of256 blk.2.1 q) +
                popcount (lane64Of256 blk.1 q) +
                (rest.map fun x ↦ popcount (lane64Of256 x q)).sum) % 2 ^ 64 =
            (16 * ((lane64Of256 total q).toNat + popcount (lane64Of256 blk.2.2.2.2 q)) +
                8 * popcount (lane64Of256 blk.2.2.2.1 q) +
                4 * popcount (lane64Of256 blk.2.2.1 q) +
                2 * popcount (lane64Of256 blk.2.1 q) +
                popcount (lane64Of256 blk.1 q) +
                (rest.map fun x ↦ popcount (lane64Of256 x q)).sum) % 2 ^ 64 := by
          simp [Nat.add_mod, Nat.mul_mod]
        rw [hmod]
        exact congrArg (· % 2 ^ 64) (by simp only [List.map_cons, List.sum_cons]; linarith)
  unfold avx2HarleySeal mm256SetzeroSi256
  dsimp only
  set res := avx2HarleySealLoop d 0#256 0#256 0#256 0#256 0#256
  have ht5_lane : ∀ q : Fin 4,
      (mm256ExtractEpi64
        (mm256AddEpi64
          (mm256AddEpi64
            (mm256AddEpi64
              (mm256AddEpi64 (mm256SlliEpi64 res.2.2.2.2.1 4)
                (mm256SlliEpi64 (avx2MulaCount res.2.2.2.1) 3))
              (mm256SlliEpi64 (avx2MulaCount res.2.2.1) 2))
            (mm256SlliEpi64 (avx2MulaCount res.2.1) 1))
          (avx2MulaCount res.1)) q).toNat =
        (d.map fun v ↦ popcount (lane64Of256 v q)).sum % 2 ^ 64 := by
    intro q
    have hshift : ∀ (x : BitVec 64) (s : ℕ), (x <<< s).toNat = (x.toNat * 2 ^ s) % 2 ^ 64 := by
      intro x s
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold mm256ExtractEpi64 mm256AddEpi64 mm256SlliEpi64
    simp only [lane64Of256_ofLanes64Of256, BitVec.toNat_add, hshift]
    have h1 := (avx2MulaCount_lane64 res.1 q).1
    have h2 := (avx2MulaCount_lane64 res.2.1 q).1
    have h4 := (avx2MulaCount_lane64 res.2.2.1 q).1
    have h8 := (avx2MulaCount_lane64 res.2.2.2.1 q).1
    unfold mm256ExtractEpi64 at h1 h2 h4 h8
    rw [h1, h2, h4, h8]
    have hinv := hloop_lane q d.length d rfl 0#256 0#256 0#256 0#256 0#256 hdiv
    dsimp only [res] at hinv ⊢
    have h0lane : lane64Of256 0#256 q = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr; unfold lane64Of256; simp [hr]
    rw [h0lane, BitVec.toNat_zero, popcount_zero] at hinv
    simp only [Nat.mul_zero, Nat.zero_add] at hinv
    rw [← hinv]
    have hpow4 : (2 : ℕ) ^ 4 = 16 := rfl
    have hpow3 : (2 : ℕ) ^ 3 = 8 := rfl
    have hpow2 : (2 : ℕ) ^ 2 = 4 := rfl
    have hpow1 : (2 : ℕ) ^ 1 = 2 := rfl
    rw [hpow4, hpow3, hpow2, hpow1]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    exact congrArg (· % 2 ^ 64) (by ring)
  simp only [BitVec.toNat_add, ht5_lane, Nat.add_mod_mod, Nat.mod_add_mod]
  have hsum4 :
      (d.map fun v ↦ popcount (lane64Of256 v 0)).sum +
        (d.map fun v ↦ popcount (lane64Of256 v 1)).sum +
        (d.map fun v ↦ popcount (lane64Of256 v 2)).sum +
        (d.map fun v ↦ popcount (lane64Of256 v 3)).sum = bitsetPopcount d := by
    clear ht5_lane hloop_lane hdiv res
    induction d with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, bitsetPopcount_cons]
      have hv := popcount_extractLsb'_sum 4 64 v
      rw [Fin.sum_univ_four] at hv
      have hq : ∀ q : Fin 4, BitVec.extractLsb' (q.val * 64) 64 v = lane64Of256 v q := fun _ ↦ rfl
      simp_rw [hq] at hv
      linarith
  rw [hsum4]

/-- Main headline theorem (`Fig. 12`, `fig:avxhs`, `main.tex:728-774`):
for any list `d` of 256-bit AVX2 vectors with `16 ∣ d.length` and `256 * d.length < 2 ^ 64`
(no `uint64_t` overflow), `(avx2HarleySeal d).toNat = bitsetPopcount d`. -/
theorem avx2HarleySeal_eq_popcount (d : List (BitVec 256))
    (hdiv : 16 ∣ d.length) (hlen : 256 * d.length < 2 ^ 64) :
    (avx2HarleySeal d).toNat = bitsetPopcount d := by
  rw [avx2HarleySeal_mod d hdiv, Nat.mod_eq_of_lt (lt_of_le_of_lt (bitsetPopcount_le d) hlen)]

/-! ### 5. Section 4: Jaccard Similarity (`Fig. 13`, `main.tex:790-823`) -/

/-- Exact rational formulation of `popcnt_jaccard_index` (`Fig. 13`, `fig:popcntjaccard`,
`main.tex:805-813`) over equal-length arrays of 64-bit words. -/
def popcntJaccardIndex (A B : List (BitVec 64)) : ℚ :=
  ((List.zipWith (· &&& ·) A B).map popcount).sum /
    ((List.zipWith (· ||| ·) A B).map popcount).sum

/-- Correctness of `Fig. 13` (`popcnt_jaccard_index`, `main.tex:793-816`):
for equal-length 64-bit bitset arrays whose union is nonempty, `popcntJaccardIndex A B` equals
the canonical Jaccard similarity `Cslib.Probability.jaccard (bitsetSupport A) (bitsetSupport B)`. -/
theorem popcntJaccardIndex_eq_jaccard (A B : List (BitVec 64))
    (hlen : A.length = B.length) (hne : (bitsetSupport A ∪ bitsetSupport B).Nonempty) :
    popcntJaccardIndex A B = Cslib.Probability.jaccard (bitsetSupport A) (bitsetSupport B) := by
  rw [Cslib.Probability.jaccard_eq_div hne]
  unfold popcntJaccardIndex
  rw [← bitsetSupport_zipWith_and (by omega) hlen,
    ← bitsetSupport_zipWith_or (by omega) hlen,
    card_bitsetSupport, card_bitsetSupport,
    bitsetPopcount_eq_map_sum, bitsetPopcount_eq_map_sum]

/-- AVX2 Harley–Seal Jaccard similarity computation (`main.tex:820-823`):
computes the intersection and union bitset population counts using `avx2HarleySeal` on
256-bit vectorized `vpand` and `vpor` streams. -/
def avx2HarleySealJaccardIndex (A B : List (BitVec 256)) : ℚ :=
  ((avx2HarleySeal (List.zipWith mm256AndSi256 A B)).toNat : ℚ) /
    ((avx2HarleySeal (List.zipWith mm256OrSi256 A B)).toNat : ℚ)

/-- Correctness of AVX2 Harley–Seal Jaccard similarity (`Section 4`, `main.tex:790-823`):
for equal-length 256-bit vector bitsets with `16 ∣ A.length`, `256 * A.length < 2 ^ 64`, and
nonempty union, `avx2HarleySealJaccardIndex A B` equals
`Cslib.Probability.jaccard (bitsetSupport A) (bitsetSupport B)`. -/
theorem avx2HarleySealJaccardIndex_eq_jaccard (A B : List (BitVec 256))
    (hlen : A.length = B.length) (hdiv : 16 ∣ A.length) (hbound : 256 * A.length < 2 ^ 64)
    (hne : (bitsetSupport A ∪ bitsetSupport B).Nonempty) :
    avx2HarleySealJaccardIndex A B =
      Cslib.Probability.jaccard (bitsetSupport A) (bitsetSupport B) := by
  rw [Cslib.Probability.jaccard_eq_div hne]
  unfold avx2HarleySealJaccardIndex
  have hlen_and : (List.zipWith mm256AndSi256 A B).length = A.length := by simp [hlen]
  have hlen_or : (List.zipWith mm256OrSi256 A B).length = A.length := by simp [hlen]
  rw [avx2HarleySeal_eq_popcount _ (hlen_and ▸ hdiv) (hlen_and ▸ hbound),
    avx2HarleySeal_eq_popcount _ (hlen_or ▸ hdiv) (hlen_or ▸ hbound)]
  have hand_eq : List.zipWith mm256AndSi256 A B = List.zipWith (· &&& ·) A B := rfl
  have hor_eq : List.zipWith mm256OrSi256 A B = List.zipWith (· ||| ·) A B := rfl
  rw [hand_eq, hor_eq, ← card_bitsetSupport, ← card_bitsetSupport,
    bitsetSupport_zipWith_and (by omega) hlen, bitsetSupport_zipWith_or (by omega) hlen]

/-- Concrete non-degenerate joint-hypothesis witness for `avx2HarleySeal_eq_popcount` and
`avx2HarleySealJaccardIndex_eq_jaccard` on two distinct 16-vector (`4096`-bit) bitsets with
non-trivial overlap (`0xF0` vs `0xAA` replicated across 16 vectors, giving intersection count
`16 * 2 = 32`, union count `16 * 6 = 96`, and Jaccard similarity `1 / 3`). -/
theorem avx2HarleySealJaccardIndex_nonvacuity :
    let A := List.replicate 16 (0xF0#256)
    let B := List.replicate 16 (0xAA#256)
    A.length = B.length ∧ 16 ∣ A.length ∧ 256 * A.length < 2 ^ 64 ∧
      (bitsetSupport A ∪ bitsetSupport B).Nonempty ∧
      avx2HarleySealJaccardIndex A B = 1 / 3 ∧
      Cslib.Probability.jaccard (bitsetSupport A) (bitsetSupport B) = 1 / 3 := by
  intro A B
  have hlen : A.length = B.length := rfl
  have hdiv : 16 ∣ A.length := by simp [A]
  have hbound : 256 * A.length < 2 ^ 64 := by simp [A]
  have hne : (bitsetSupport A ∪ bitsetSupport B).Nonempty := by
    refine ⟨4, Finset.mem_union_left _ ?_⟩
    rw [mem_bitsetSupport (by omega)]
    refine ⟨by simp [A], ?_⟩
    simp [A]
  have heq := avx2HarleySealJaccardIndex_eq_jaccard A B hlen hdiv hbound hne
  have hp_and : bitsetPopcount (List.zipWith (· &&& ·) A B) = 32 := by
    have hzip : List.zipWith (· &&& ·) A B = List.replicate 16 (0xF0#256 &&& 0xAA#256) := by
      simp [A, B]
    rw [hzip, bitsetPopcount_replicate]
    have hp : popcount (0xF0#256 &&& 0xAA#256) = 2 := by
      rw [popcount_split (w := 256) (k := 8) (m := 248) rfl]
      have hlo : BitVec.extractLsb' 0 8 (0xF0#256 &&& 0xAA#256) = 0xA0#8 := rfl
      have hhi : BitVec.extractLsb' 8 248 (0xF0#256 &&& 0xAA#256) = 0#248 := rfl
      rw [hlo, hhi, popcount_zero, Nat.add_zero, popcount_eq_sum_range]
      decide
    rw [hp]
  have hp_or : bitsetPopcount (List.zipWith (· ||| ·) A B) = 96 := by
    have hzip : List.zipWith (· ||| ·) A B = List.replicate 16 (0xF0#256 ||| 0xAA#256) := by
      simp [A, B]
    rw [hzip, bitsetPopcount_replicate]
    have hp : popcount (0xF0#256 ||| 0xAA#256) = 6 := by
      rw [popcount_split (w := 256) (k := 8) (m := 248) rfl]
      have hlo : BitVec.extractLsb' 0 8 (0xF0#256 ||| 0xAA#256) = 0xFA#8 := rfl
      have hhi : BitVec.extractLsb' 8 248 (0xF0#256 ||| 0xAA#256) = 0#248 := rfl
      rw [hlo, hhi, popcount_zero, Nat.add_zero, popcount_eq_sum_range]
      decide
    rw [hp]
  have hval : avx2HarleySealJaccardIndex A B = 1 / 3 := by
    unfold avx2HarleySealJaccardIndex
    have hlen_and : (List.zipWith mm256AndSi256 A B).length = A.length := by simp [hlen]
    have hlen_or : (List.zipWith mm256OrSi256 A B).length = A.length := by simp [hlen]
    rw [avx2HarleySeal_eq_popcount _ (hlen_and ▸ hdiv) (hlen_and ▸ hbound),
      avx2HarleySeal_eq_popcount _ (hlen_or ▸ hdiv) (hlen_or ▸ hbound)]
    change (bitsetPopcount (List.zipWith (· &&& ·) A B) : ℚ) /
      (bitsetPopcount (List.zipWith (· ||| ·) A B) : ℚ) = 1 / 3
    rw [hp_and, hp_or]
    norm_num
  exact ⟨hlen, hdiv, hbound, hne, hval, heq.symm.trans hval⟩

end Papers.arxiv_1611_07612
