module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarbajit Manna, Saurabh Dutta, "Proposing A
   Ciphering Protocol", arXiv:1605.02954v1, https://arxiv.org/abs/1605.02954v1. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for "Proposing A Ciphering Protocol" (`arXiv:1605.02954v1`)

This module formalizes the core data structures and algorithmic components of the bit-level
symmetric-key ciphering protocol proposed by Sarbajit Manna and Saurabh Dutta
(`arXiv:1605.02954v1`, Sections 2.1–2.2 and Section 5).

## Main definitions

- `Papers.arxiv_1605_02954.sOP`, `Papers.arxiv_1605_02954.sEP`: odd-position (`{1, 3, 5, 7}`)
  and even-position (`{0, 2, 4, 6}`) bit-weight sums of an 8-bit plaintext byte (§2.1.2).
- `Papers.arxiv_1605_02954.SymmetricKey`: the 32-bit symmetric key structured as five blocks of
  widths `(8, 7, 1, 8, 8)` bits, together with its equivalence to `BitVec 32` and big-endian
  4-byte serialization into `Cslib.Crypto.FixedBytes 4` (§2.1.2).
- `Papers.arxiv_1605_02954.keyGen`, `Papers.arxiv_1605_02954.recoverPlaintextFromKey`:
  dynamic symmetric-key generation from a plaintext byte and direct plaintext recovery from the
  key blocks (§2.1.2, §2.2.2).
- `Papers.arxiv_1605_02954.kthEven`, `Papers.arxiv_1605_02954.kthOdd`: the `k`-th even or odd
  integer strictly greater than a base value `n` (with `k = 0` fixing `n`), alongside the
  closed-form variants `kthEvenFormula` and `kthOddFormula` (§2.1.3).
- `Papers.arxiv_1605_02954.senderKeyValue`, `Papers.arxiv_1605_02954.receiverKeyValue`:
  GCD-based symmetric key values computed by sender and receiver (§2.1.3, §2.2.2).
- `Papers.arxiv_1605_02954.toByteBlocksBE`, `Papers.arxiv_1605_02954.foldXorBlocks`:
  big-endian 8-bit zero-padded block decomposition and successive XOR folding (§2.1.4–§2.1.5,
  §2.2.2–§2.2.3).
- `Papers.arxiv_1605_02954.encryptByte`, `Papers.arxiv_1605_02954.decryptByte`,
  `Papers.arxiv_1605_02954.encryptStream`, `Papers.arxiv_1605_02954.decryptStream`:
  byte-level and stream-level encryption and decryption (§2.1–§2.2, §3).
- `Papers.arxiv_1605_02954.generalizedEncryptByte`,
  `Papers.arxiv_1605_02954.generalizedDecryptByte`, `Papers.arxiv_1605_02954.lcmEncryptByte`,
  `Papers.arxiv_1605_02954.lcmDecryptByte`: generalizations to arbitrary key-value combiners
  (including `Nat.lcm`) and reversible byte permutations `Equiv.Perm (BitVec 8)` (§5).
-/

public section

namespace Papers.arxiv_1605_02954

/-! ### Section 2.1.2: Odd and Even Bit-Position Weight Sums -/

/-- Sum of positional weights at odd bit positions `{1, 3, 5, 7}` of an 8-bit byte (§2.1.2). -/
@[expose] def sOP (pt : BitVec 8) : ℕ :=
  ∑ i : Fin 4, if pt.getLsbD (2 * i.val + 1) then 2 ^ (2 * i.val + 1) else 0

/-- Sum of positional weights at even bit positions `{0, 2, 4, 6}` of an 8-bit byte (§2.1.2). -/
@[expose] def sEP (pt : BitVec 8) : ℕ :=
  ∑ i : Fin 4, if pt.getLsbD (2 * i.val) then 2 ^ (2 * i.val) else 0

/-- Expanded sum formula for `sOP` across the four odd bit positions `1, 3, 5, 7`. -/
theorem sOP_eq_sum_four (pt : BitVec 8) :
    sOP pt =
      (if pt.getLsbD 1 then 2 else 0) + (if pt.getLsbD 3 then 8 else 0) +
      (if pt.getLsbD 5 then 32 else 0) + (if pt.getLsbD 7 then 128 else 0) := by
  simp only [sOP, Fin.sum_univ_four]
  norm_num

/-- Expanded sum formula for `sEP` across the four even bit positions `0, 2, 4, 6`. -/
theorem sEP_eq_sum_four (pt : BitVec 8) :
    sEP pt =
      (if pt.getLsbD 0 then 1 else 0) + (if pt.getLsbD 2 then 4 else 0) +
      (if pt.getLsbD 4 then 16 else 0) + (if pt.getLsbD 6 then 64 else 0) := by
  simp only [sEP, Fin.sum_univ_four]
  norm_num

private theorem ite_mod_two_eq (n w : ℕ) : (if n % 2 = 1 then w else 0) = w * (n % 2) := by
  have : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

private theorem toNat_eq_bit_sum (x : BitVec 8) :
    x.toNat =
      (if x.getLsbD 0 then 1 else 0) + (if x.getLsbD 1 then 2 else 0) +
      (if x.getLsbD 2 then 4 else 0) + (if x.getLsbD 3 then 8 else 0) +
      (if x.getLsbD 4 then 16 else 0) + (if x.getLsbD 5 then 32 else 0) +
      (if x.getLsbD 6 then 64 else 0) + (if x.getLsbD 7 then 128 else 0) := by
  have hlt : x.toNat < 256 := x.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  norm_num only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  simp only [ite_mod_two_eq]
  omega

/-- `sOP pt` equals the unsigned value obtained by masking `pt` with `0xAA` (`10101010₂`). -/
theorem sOP_eq_and_mask (pt : BitVec 8) : sOP pt = (pt &&& 0xAA#8).toNat := by
  rw [sOP_eq_sum_four, toNat_eq_bit_sum]
  simp only [BitVec.getLsbD_and]
  have h0 : (0xAA#8).getLsbD 0 = false := rfl
  have h1 : (0xAA#8).getLsbD 1 = true := rfl
  have h2 : (0xAA#8).getLsbD 2 = false := rfl
  have h3 : (0xAA#8).getLsbD 3 = true := rfl
  have h4 : (0xAA#8).getLsbD 4 = false := rfl
  have h5 : (0xAA#8).getLsbD 5 = true := rfl
  have h6 : (0xAA#8).getLsbD 6 = false := rfl
  have h7 : (0xAA#8).getLsbD 7 = true := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte, zero_add, add_zero]

/-- `sEP pt` equals the unsigned value obtained by masking `pt` with `0x55` (`01010101₂`). -/
theorem sEP_eq_and_mask (pt : BitVec 8) : sEP pt = (pt &&& 0x55#8).toNat := by
  rw [sEP_eq_sum_four, toNat_eq_bit_sum]
  simp only [BitVec.getLsbD_and]
  have h0 : (0x55#8).getLsbD 0 = true := rfl
  have h1 : (0x55#8).getLsbD 1 = false := rfl
  have h2 : (0x55#8).getLsbD 2 = true := rfl
  have h3 : (0x55#8).getLsbD 3 = false := rfl
  have h4 : (0x55#8).getLsbD 4 = true := rfl
  have h5 : (0x55#8).getLsbD 5 = false := rfl
  have h6 : (0x55#8).getLsbD 6 = true := rfl
  have h7 : (0x55#8).getLsbD 7 = false := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte, add_zero]

/-- `sOP pt` is bounded above by `170` (`2 + 8 + 32 + 128`), so it fits in 8 bits. -/
theorem sOP_le (pt : BitVec 8) : sOP pt ≤ 170 := by
  rw [sOP_eq_sum_four]
  split_ifs <;> omega

/-- `sOP pt` strictly fits inside an 8-bit unsigned integer (`< 256`). -/
theorem sOP_lt_256 (pt : BitVec 8) : sOP pt < 256 :=
  Nat.lt_of_le_of_lt (sOP_le pt) (by decide)

/-- `sEP pt` is bounded above by `85` (`1 + 4 + 16 + 64`), so it fits in 7 bits. -/
theorem sEP_le (pt : BitVec 8) : sEP pt ≤ 85 := by
  rw [sEP_eq_sum_four]
  split_ifs <;> omega

/-- `sEP pt` strictly fits inside a 7-bit unsigned integer (`< 128`). -/
theorem sEP_lt_128 (pt : BitVec 8) : sEP pt < 128 :=
  Nat.lt_of_le_of_lt (sEP_le pt) (by decide)

/-- `sEP pt` strictly fits inside an 8-bit unsigned integer (`< 256`). -/
theorem sEP_lt_256 (pt : BitVec 8) : sEP pt < 256 :=
  Nat.lt_of_le_of_lt (sEP_le pt) (by decide)

/-- Every odd-position bit weight is even, so `sOP pt` is always even. -/
theorem sOP_even (pt : BitVec 8) : Even (sOP pt) := by
  rw [sOP_eq_sum_four]
  refine ⟨(if pt.getLsbD 1 then 1 else 0) + (if pt.getLsbD 3 then 4 else 0) +
    (if pt.getLsbD 5 then 16 else 0) + (if pt.getLsbD 7 then 64 else 0), ?_⟩
  split_ifs <;> omega

/-- `sEP pt` never lies in the gap `[22, 63]` because the subset sums of `{1, 4, 16}` are at most
`21` while setting bit 6 contributes `64`. -/
theorem sEP_not_mem_gap (pt : BitVec 8) : ¬ (22 ≤ sEP pt ∧ sEP pt ≤ 63) := by
  rw [sEP_eq_sum_four]
  split_ifs <;> omega

/-- Exact additive decomposition of a byte into its odd- and even-position weight sums:
`S_OP(pt) + S_EP(pt) = pt` (used by the receiver in Table 2, §3). -/
theorem sOP_add_sEP (pt : BitVec 8) : sOP pt + sEP pt = pt.toNat := by
  rw [sOP_eq_sum_four, sEP_eq_sum_four, toNat_eq_bit_sum]
  omega

/-- The parity of `sEP pt` coincides with the parity of `pt.toNat`. -/
theorem sEP_odd_iff (pt : BitVec 8) : Odd (sEP pt) ↔ Odd pt.toNat := by
  rw [← sOP_add_sEP pt]
  obtain ⟨k, hk⟩ := sOP_even pt
  rw [hk]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨k + m, by omega⟩
  · rintro ⟨m, hm⟩
    exact ⟨m - k, by omega⟩

/-- Bitwise `sOP` and `sEP` masks are disjoint (`S_OP(pt) &&& S_EP(pt) = 0`). -/
theorem sOP_and_sEP (pt : BitVec 8) :
    BitVec.ofNat 8 (sOP pt) &&& BitVec.ofNat 8 (sEP pt) = 0#8 := by
  rw [sOP_eq_and_mask, sEP_eq_and_mask, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  have hmask : ((0xAA#8).getLsbD i && (0x55#8).getLsbD i) = false := by
    interval_cases i <;> rfl
  calc
    ((pt.getLsbD i && (0xAA#8).getLsbD i) && (pt.getLsbD i && (0x55#8).getLsbD i))
        = (pt.getLsbD i && ((0xAA#8).getLsbD i && (0x55#8).getLsbD i)) := by
          cases pt.getLsbD i <;> cases (0xAA#8).getLsbD i <;> cases (0x55#8).getLsbD i <;> rfl
    _ = false := by rw [hmask, Bool.and_false]

/-- Bitwise `sOP` and `sEP` reconstruct `pt` via XOR (`S_OP(pt) ^^^ S_EP(pt) = pt`). -/
theorem sOP_xor_sEP (pt : BitVec 8) :
    BitVec.ofNat 8 (sOP pt) ^^^ BitVec.ofNat 8 (sEP pt) = pt := by
  rw [sOP_eq_and_mask, sEP_eq_and_mask, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  interval_cases i <;> cases pt.getLsbD _ <;> rfl

/-- Because odd and even bit positions are disjoint, `sOP pt = sEP pt` holds if and only if
`pt = 0`. -/
theorem sOP_eq_sEP_iff (pt : BitVec 8) : sOP pt = sEP pt ↔ pt = 0#8 := by
  constructor
  · intro h
    have hand := sOP_and_sEP pt
    rw [h, BitVec.and_self] at hand
    have hep : sEP pt = 0 := by
      have := congrArg BitVec.toNat hand
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sEP_lt_256 pt)] using this
    have hpt : pt.toNat = 0 := by
      rw [← sOP_add_sEP pt, h, hep]
    exact BitVec.eq_of_toNat_eq hpt
  · rintro rfl
    decide

/-! ### Section 2.1.2: The 32-Bit Five-Block Symmetric Key -/

/-- The 32-bit symmetric key of Manna–Dutta (§2.1.2), consisting of five blocks of bit-lengths
`8, 7, 1, 8, 8` respectively. -/
@[ext]
structure SymmetricKey where
  /-- 1st block (8 bits): `S_OP`, sum of odd-position bit weights. -/
  block1 : BitVec 8
  /-- 2nd block (7 bits): `S_EP`, sum of even-position bit weights. -/
  block2 : BitVec 7
  /-- 3rd block (1 bit): `1` when `S_OP > S_EP`, `0` otherwise. -/
  block3 : BitVec 1
  /-- 4th block (8 bits): `S_OP` if `block3 = 1`, else `S_EP`. -/
  block4 : BitVec 8
  /-- 5th block (8 bits): `S_EP` if `block3 = 1`, else `S_OP`. -/
  block5 : BitVec 8
deriving DecidableEq, Repr

/-- Pack a five-block `SymmetricKey` into a 32-bit vector (`8 + 7 + 1 + 8 + 8 = 32` bits),
placing `block1` in the most significant bits and `block5` in the least significant bits. -/
@[expose] def SymmetricKey.toBitVec32 (k : SymmetricKey) : BitVec 32 :=
  (((k.block1 ++ k.block2) ++ k.block3) ++ k.block4) ++ k.block5

/-- Unpack a 32-bit vector into the five blocks of `SymmetricKey`. -/
@[expose] def SymmetricKey.ofBitVec32 (w : BitVec 32) : SymmetricKey where
  block1 := w.extractLsb' 24 8
  block2 := w.extractLsb' 17 7
  block3 := w.extractLsb' 16 1
  block4 := w.extractLsb' 8 8
  block5 := w.extractLsb' 0 8

/-- Unpacking cancels packing on `SymmetricKey`. -/
@[simp]
theorem SymmetricKey.ofBitVec32_toBitVec32 (k : SymmetricKey) :
    SymmetricKey.ofBitVec32 k.toBitVec32 = k := by
  apply SymmetricKey.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [SymmetricKey.ofBitVec32, SymmetricKey.toBitVec32, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  · have h1 : ¬ (24 + i < 8) := by omega
    have h2 : ¬ (24 + i - 8 < 8) := by omega
    have h3 : ¬ (24 + i - 8 - 8 < 1) := by omega
    have h4 : ¬ (24 + i - 8 - 8 - 1 < 7) := by omega
    have h5 : 24 + i - 8 - 8 - 1 - 7 = i := by omega
    simp [h1, h2, h3, h4, h5]
  · have h1 : ¬ (17 + i < 8) := by omega
    have h2 : ¬ (17 + i - 8 < 8) := by omega
    have h3 : ¬ (17 + i - 8 - 8 < 1) := by omega
    have h4 : 17 + i - 8 - 8 - 1 = i := by omega
    simp [h1, h2, h3, h4, hi]
  · have h1 : ¬ (16 + i < 8) := by omega
    have h2 : ¬ (16 + i - 8 < 8) := by omega
    have h3 : 16 + i - 8 - 8 = i := by omega
    simp [h1, h2, h3, hi]
  · have h1 : ¬ (8 + i < 8) := by omega
    have h2 : 8 + i - 8 = i := by omega
    simp [h1, h2, hi]
  · simp [hi]

/-- Packing cancels unpacking on `BitVec 32`. -/
@[simp]
theorem SymmetricKey.toBitVec32_ofBitVec32 (w : BitVec 32) :
    (SymmetricKey.ofBitVec32 w).toBitVec32 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SymmetricKey.toBitVec32, SymmetricKey.ofBitVec32, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · have hlt : i - 8 < 8 := by omega
    have heq : 8 + (i - 8) = i := by omega
    simp [hlt, heq]
  · have hlt : i - 8 - 8 < 1 := by omega
    have heq : 16 + (i - 8 - 8) = i := by omega
    simp [hlt, heq]
  · have hlt : i - 8 - 8 - 1 < 7 := by omega
    have heq : 17 + (i - 8 - 8 - 1) = i := by omega
    simp [hlt, heq]
  · have hlt : i - 8 - 8 - 1 - 7 < 8 := by omega
    have heq : 24 + (i - 8 - 8 - 1 - 7) = i := by omega
    simp [hlt, heq]

/-- Canonical bijection between the five-block `SymmetricKey` structure and `BitVec 32`. -/
@[expose, simps]
def SymmetricKey.equivBitVec32 : SymmetricKey ≃ BitVec 32 where
  toFun := SymmetricKey.toBitVec32
  invFun := SymmetricKey.ofBitVec32
  left_inv := SymmetricKey.ofBitVec32_toBitVec32
  right_inv := SymmetricKey.toBitVec32_ofBitVec32

/-- Big-endian 4-byte (`32`-bit) serialization of `SymmetricKey` into
`Cslib.Crypto.FixedBytes 4` from `CslibFrontier.Crypto.Primitives.ByteString`. -/
@[expose] def SymmetricKey.toFixedBytes (k : SymmetricKey) : Cslib.Crypto.FixedBytes 4 :=
  Cslib.Crypto.natToFixedBytesBE 4 k.toBitVec32.toNat

/-- The 4-byte serialization `SymmetricKey.toFixedBytes` is injective. -/
theorem SymmetricKey.toFixedBytes_injective : Function.Injective SymmetricKey.toFixedBytes := by
  intro k₁ k₂ h
  have hbits := congrArg (fun x ↦ Cslib.Crypto.bytesToBitsBE x.toList) h
  simp only [SymmetricKey.toFixedBytes, Cslib.Crypto.bytesToBitsBE_natToFixedBytesBE] at hbits
  have hval := congrArg Cslib.BitString.binaryValue hbits
  have h1 : k₁.toBitVec32.toNat < 2 ^ (8 * 4) := k₁.toBitVec32.isLt
  have h2 : k₂.toBitVec32.toNat < 2 ^ (8 * 4) := k₂.toBitVec32.isLt
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Cslib.BitString.binaryValue_binaryWord (8 * 4) k₁.toBitVec32.toNat,
    Cslib.BitString.binaryValue_binaryWord (8 * 4) k₂.toBitVec32.toNat] at hval
  exact SymmetricKey.equivBitVec32.injective (BitVec.eq_of_toNat_eq hval)

/-- Dynamic 32-bit symmetric key generation from a plaintext byte `pt` (§2.1.2). -/
@[expose] def keyGen (pt : BitVec 8) : SymmetricKey where
  block1 := BitVec.ofNat 8 (sOP pt)
  block2 := BitVec.ofNat 7 (sEP pt)
  block3 := if sOP pt > sEP pt then 1#1 else 0#1
  block4 := BitVec.ofNat 8 (if sOP pt > sEP pt then sOP pt else sEP pt)
  block5 := BitVec.ofNat 8 (if sOP pt > sEP pt then sEP pt else sOP pt)

@[simp] theorem keyGen_block1 (pt : BitVec 8) : (keyGen pt).block1 = BitVec.ofNat 8 (sOP pt) := rfl
@[simp] theorem keyGen_block2 (pt : BitVec 8) : (keyGen pt).block2 = BitVec.ofNat 7 (sEP pt) := rfl
@[simp] theorem keyGen_block3 (pt : BitVec 8) :
    (keyGen pt).block3 = if sOP pt > sEP pt then 1#1 else 0#1 := rfl
@[simp] theorem keyGen_block4 (pt : BitVec 8) :
    (keyGen pt).block4 = BitVec.ofNat 8 (if sOP pt > sEP pt then sOP pt else sEP pt) := rfl
@[simp] theorem keyGen_block5 (pt : BitVec 8) :
    (keyGen pt).block5 = BitVec.ofNat 8 (if sOP pt > sEP pt then sEP pt else sOP pt) := rfl

/-- The unsigned value of `block1` in `keyGen pt` is `sOP pt`. -/
theorem keyGen_block1_toNat (pt : BitVec 8) : (keyGen pt).block1.toNat = sOP pt := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sOP_lt_256 pt)]

/-- The unsigned value of `block2` in `keyGen pt` is `sEP pt`. -/
theorem keyGen_block2_toNat (pt : BitVec 8) : (keyGen pt).block2.toNat = sEP pt := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sEP_lt_128 pt)]

/-- The unsigned value of `block4` in `keyGen pt` is `max (sOP pt) (sEP pt)`. -/
theorem keyGen_block4_toNat (pt : BitVec 8) :
    (keyGen pt).block4.toNat = max (sOP pt) (sEP pt) := by
  simp only [keyGen_block4, BitVec.toNat_ofNat]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (sOP_lt_256 pt), max_eq_left (Nat.le_of_lt h)]
  · rw [Nat.mod_eq_of_lt (sEP_lt_256 pt), max_eq_right (Nat.le_of_not_gt h)]

/-- The unsigned value of `block5` in `keyGen pt` is `min (sOP pt) (sEP pt)`. -/
theorem keyGen_block5_toNat (pt : BitVec 8) :
    (keyGen pt).block5.toNat = min (sOP pt) (sEP pt) := by
  simp only [keyGen_block5, BitVec.toNat_ofNat]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (sEP_lt_256 pt), min_eq_right (Nat.le_of_lt h)]
  · rw [Nat.mod_eq_of_lt (sOP_lt_256 pt), min_eq_left (Nat.le_of_not_gt h)]

/-- The first two blocks of `keyGen pt` sum directly to `pt.toNat`. -/
theorem keyGen_block1_add_block2 (pt : BitVec 8) :
    (keyGen pt).block1.toNat + (keyGen pt).block2.toNat = pt.toNat := by
  rw [keyGen_block1_toNat, keyGen_block2_toNat, sOP_add_sEP]

/-- The fourth and fifth blocks of `keyGen pt` sum directly to `pt.toNat` (used in Table 2, §3). -/
theorem keyGen_block4_add_block5 (pt : BitVec 8) :
    (keyGen pt).block4.toNat + (keyGen pt).block5.toNat = pt.toNat := by
  rw [keyGen_block4_toNat, keyGen_block5_toNat, max_add_min, sOP_add_sEP]

/-- Direct recovery of the plaintext byte from the first two blocks of the symmetric key alone,
without consulting the ciphertext or computing any GCD. -/
@[expose] def recoverPlaintextFromKey (k : SymmetricKey) : BitVec 8 :=
  k.block1 + k.block2.setWidth 8

/-- `recoverPlaintextFromKey` inverts `keyGen` on every byte `pt : BitVec 8`. -/
theorem recoverPlaintextFromKey_keyGen (pt : BitVec 8) :
    recoverPlaintextFromKey (keyGen pt) = pt := by
  apply BitVec.eq_of_toNat_eq
  simp only [recoverPlaintextFromKey, BitVec.toNat_add, BitVec.toNat_setWidth,
    keyGen_block1_toNat, keyGen_block2_toNat]
  rw [Nat.mod_eq_of_lt (sEP_lt_256 pt), sOP_add_sEP, Nat.mod_eq_of_lt pt.isLt]

/-- Dynamic key generation `keyGen` is injective: distinct plaintext bytes always yield distinct
32-bit symmetric keys. -/
theorem keyGen_injective : Function.Injective keyGen :=
  Function.LeftInverse.injective recoverPlaintextFromKey_keyGen

/-! ### Section 2.1.3 & 2.2.2: `k`-th Even/Odd Terms and Symmetric Key Value -/

/-- The `k`-th even natural number strictly greater than `n` for `k ≥ 1`, with the `0`-step
boundary convention returning `n` when `k = 0` (§2.1.3). -/
@[expose] def kthEven (n k : ℕ) : ℕ :=
  if k = 0 then n else 2 * (n / 2 + k)

/-- The `k`-th odd natural number strictly greater than `n` for `k ≥ 1`, with the `0`-step
boundary convention returning `n` when `k = 0` (§2.1.3). -/
@[expose] def kthOdd (n k : ℕ) : ℕ :=
  if k = 0 then n else 2 * ((n + 1) / 2 + k) - 1

/-- Closed-form arithmetic formula for the `k`-th even term from `n` (without `k = 0` guard). -/
@[expose] def kthEvenFormula (n k : ℕ) : ℕ :=
  2 * (n / 2 + k)

/-- Closed-form arithmetic formula for the `k`-th odd term from `n` (without `k = 0` guard). -/
@[expose] def kthOddFormula (n k : ℕ) : ℕ :=
  2 * ((n + 1) / 2 + k) - 1

@[simp] theorem kthEven_zero (n : ℕ) : kthEven n 0 = n := rfl
@[simp] theorem kthOdd_zero (n : ℕ) : kthOdd n 0 = n := rfl

/-- For `k > 0`, `kthEven n k` equals `2 * (n / 2 + k)`. -/
theorem kthEven_of_pos {n k : ℕ} (hk : 0 < k) : kthEven n k = 2 * (n / 2 + k) := by
  simp [kthEven, Nat.ne_of_gt hk]

/-- For `k > 0`, `kthOdd n k` equals `2 * ((n + 1) / 2 + k) - 1`. -/
theorem kthOdd_of_pos {n k : ℕ} (hk : 0 < k) : kthOdd n k = 2 * ((n + 1) / 2 + k) - 1 := by
  simp [kthOdd, Nat.ne_of_gt hk]

/-- For `k > 0`, `kthEven n k` is even. -/
theorem kthEven_even {n k : ℕ} (hk : 0 < k) : Even (kthEven n k) := by
  rw [kthEven_of_pos hk]
  exact ⟨n / 2 + k, by omega⟩

/-- For `k > 0`, `kthEven n k` is strictly greater than `n`. -/
theorem lt_kthEven {n k : ℕ} (hk : 0 < k) : n < kthEven n k := by
  rw [kthEven_of_pos hk]
  omega

/-- The 1st even number strictly greater than `n` is `n + 2` if `n` is even and `n + 1` if `n` is
odd. -/
theorem kthEven_one (n : ℕ) : kthEven n 1 = if Even n then n + 2 else n + 1 := by
  rw [kthEven_of_pos (by decide)]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    omega
  · rw [Nat.not_even_iff_odd] at h
    obtain ⟨m, hm⟩ := h
    omega

/-- Consecutive positive even terms advance by `2`. -/
theorem kthEven_succ_of_pos {n k : ℕ} (hk : 0 < k) : kthEven n (k + 1) = kthEven n k + 2 := by
  rw [kthEven_of_pos (Nat.succ_pos k), kthEven_of_pos hk]
  omega

/-- For `k > 0`, `kthOdd n k` is odd. -/
theorem kthOdd_odd {n k : ℕ} (hk : 0 < k) : Odd (kthOdd n k) := by
  rw [kthOdd_of_pos hk]
  exact ⟨(n + 1) / 2 + k - 1, by omega⟩

/-- For `k > 0`, `kthOdd n k` is strictly greater than `n`. -/
theorem lt_kthOdd {n k : ℕ} (hk : 0 < k) : n < kthOdd n k := by
  rw [kthOdd_of_pos hk]
  omega

/-- The 1st odd number strictly greater than `n` is `n + 2` if `n` is odd and `n + 1` if `n` is
even. -/
theorem kthOdd_one (n : ℕ) : kthOdd n 1 = if Odd n then n + 2 else n + 1 := by
  rw [kthOdd_of_pos (by decide)]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    omega
  · rw [Nat.not_odd_iff_even] at h
    obtain ⟨m, hm⟩ := h
    omega

/-- Consecutive positive odd terms advance by `2`. -/
theorem kthOdd_succ_of_pos {n k : ℕ} (hk : 0 < k) : kthOdd n (k + 1) = kthOdd n k + 2 := by
  rw [kthOdd_of_pos (Nat.succ_pos k), kthOdd_of_pos hk]
  omega

/-- Sender-side symmetric key value computed from plaintext byte `pt` using `Nat.gcd` (§2.1.3). -/
@[expose] def senderKeyValue (pt : BitVec 8) : ℕ :=
  if sOP pt > sEP pt then
    Nat.gcd (kthEven pt.toNat (sOP pt)) (kthEven pt.toNat (sEP pt))
  else
    Nat.gcd (kthOdd pt.toNat (sEP pt)) (kthOdd pt.toNat (sOP pt))

/-- Branch equation for `senderKeyValue` when `sOP pt > sEP pt`. -/
theorem senderKeyValue_of_gt {pt : BitVec 8} (h : sOP pt > sEP pt) :
    senderKeyValue pt = Nat.gcd (kthEven pt.toNat (sOP pt)) (kthEven pt.toNat (sEP pt)) := by
  simp [senderKeyValue, h]

/-- Branch equation for `senderKeyValue` when `sOP pt ≤ sEP pt`. -/
theorem senderKeyValue_of_le {pt : BitVec 8} (h : sOP pt ≤ sEP pt) :
    senderKeyValue pt = Nat.gcd (kthOdd pt.toNat (sEP pt)) (kthOdd pt.toNat (sOP pt)) := by
  simp [senderKeyValue, Nat.not_lt.mpr h]

/-- Alternative sender-side symmetric key value using the unguarded closed-form arithmetic formulas
`kthEvenFormula` and `kthOddFormula`. -/
@[expose] def senderKeyValueFormula (pt : BitVec 8) : ℕ :=
  if sOP pt > sEP pt then
    Nat.gcd (kthEvenFormula pt.toNat (sOP pt)) (kthEvenFormula pt.toNat (sEP pt))
  else
    Nat.gcd (kthOddFormula pt.toNat (sEP pt)) (kthOddFormula pt.toNat (sOP pt))

/-- Branch equation for `senderKeyValueFormula` when `sOP pt > sEP pt`. -/
theorem senderKeyValueFormula_of_gt {pt : BitVec 8} (h : sOP pt > sEP pt) :
    senderKeyValueFormula pt =
      Nat.gcd (kthEvenFormula pt.toNat (sOP pt)) (kthEvenFormula pt.toNat (sEP pt)) := by
  simp [senderKeyValueFormula, h]

/-- Branch equation for `senderKeyValueFormula` when `sOP pt ≤ sEP pt`. -/
theorem senderKeyValueFormula_of_le {pt : BitVec 8} (h : sOP pt ≤ sEP pt) :
    senderKeyValueFormula pt =
      Nat.gcd (kthOddFormula pt.toNat (sEP pt)) (kthOddFormula pt.toNat (sOP pt)) := by
  simp [senderKeyValueFormula, Nat.not_lt.mpr h]

/-- Receiver-side symmetric key value computed solely from the 32-bit `SymmetricKey` by
reconstructing `pt = block4 + block5` (Table 2, §2.2.2 & §3). -/
@[expose] def receiverKeyValue (k : SymmetricKey) : ℕ :=
  let ptNat := k.block4.toNat + k.block5.toNat
  if k.block3 = 1#1 then
    Nat.gcd (kthEven ptNat k.block4.toNat) (kthEven ptNat k.block5.toNat)
  else
    Nat.gcd (kthOdd ptNat k.block4.toNat) (kthOdd ptNat k.block5.toNat)

/-- Branch equation for `receiverKeyValue` when `k.block3 = 1#1`. -/
theorem receiverKeyValue_of_one {k : SymmetricKey} (h : k.block3 = 1#1) :
    receiverKeyValue k =
      Nat.gcd (kthEven (k.block4.toNat + k.block5.toNat) k.block4.toNat)
        (kthEven (k.block4.toNat + k.block5.toNat) k.block5.toNat) := by
  simp [receiverKeyValue, h]

/-- Branch equation for `receiverKeyValue` when `k.block3 ≠ 1#1`. -/
theorem receiverKeyValue_of_ne_one {k : SymmetricKey} (h : k.block3 ≠ 1#1) :
    receiverKeyValue k =
      Nat.gcd (kthOdd (k.block4.toNat + k.block5.toNat) k.block4.toNat)
        (kthOdd (k.block4.toNat + k.block5.toNat) k.block5.toNat) := by
  simp [receiverKeyValue, h]

/-! ### Sections 2.1.4–2.1.5 & 2.2.2–2.2.3: Binary 8-Bit Blocks and Iterative XOR Folding -/

/-- Big-endian decomposition of a natural number `n` into 8-bit blocks obtained by left-padding its
binary representation with `0` bits to a positive multiple of `8` bits (§2.1.4–§2.1.5). -/
def toByteBlocksBE (n : ℕ) : List (BitVec 8) :=
  if n < 256 then
    [BitVec.ofNat 8 n]
  else
    toByteBlocksBE (n / 256) ++ [BitVec.ofNat 8 (n % 256)]
termination_by n
decreasing_by omega

/-- Single-block specialization of `toByteBlocksBE` when `n < 256`. -/
theorem toByteBlocksBE_of_lt {n : ℕ} (h : n < 256) :
    toByteBlocksBE n = [BitVec.ofNat 8 n] := by
  rw [toByteBlocksBE]
  simp [h]

/-- Recursive equation for `toByteBlocksBE` when `256 ≤ n`. -/
theorem toByteBlocksBE_of_ge {n : ℕ} (h : 256 ≤ n) :
    toByteBlocksBE n = toByteBlocksBE (n / 256) ++ [BitVec.ofNat 8 (n % 256)] := by
  rw [toByteBlocksBE]
  simp [Nat.not_lt.mpr h]

/-- `toByteBlocksBE n` always produces at least one 8-bit block. -/
theorem toByteBlocksBE_ne_nil (n : ℕ) : toByteBlocksBE n ≠ [] := by
  by_cases h : n < 256
  · simp [toByteBlocksBE_of_lt h]
  · rw [toByteBlocksBE_of_ge (Nat.le_of_not_lt h)]
    simp

/-- Reconstruct the unsigned integer represented by a big-endian list of 8-bit blocks. -/
@[expose] def ofByteBlocksBE (blocks : List (BitVec 8)) : ℕ :=
  blocks.foldl (fun acc b ↦ 256 * acc + b.toNat) 0

/-- `ofByteBlocksBE` is a left inverse of `toByteBlocksBE` on every `n : ℕ`. -/
theorem ofByteBlocksBE_toByteBlocksBE (n : ℕ) : ofByteBlocksBE (toByteBlocksBE n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 256
    · rw [toByteBlocksBE_of_lt h]
      simp [ofByteBlocksBE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    · have hge : 256 ≤ n := Nat.le_of_not_lt h
      rw [toByteBlocksBE_of_ge hge]
      simp only [ofByteBlocksBE, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hrec : ofByteBlocksBE (toByteBlocksBE (n / 256)) = n / 256 :=
        ih (n / 256) (by omega)
      simp only [ofByteBlocksBE] at hrec
      rw [hrec, BitVec.toNat_ofNat, Nat.mod_mod]
      omega

/-- Successively XOR a list of 8-bit blocks (from MSB block to LSB block) with an 8-bit byte
(§2.1.5 and §2.2.3). -/
@[expose] def foldXorBlocks (blocks : List (BitVec 8)) (x : BitVec 8) : BitVec 8 :=
  blocks.foldl (· ^^^ ·) x

@[simp] theorem foldXorBlocks_nil (x : BitVec 8) : foldXorBlocks [] x = x := rfl

@[simp] theorem foldXorBlocks_cons (b : BitVec 8) (bs : List (BitVec 8)) (x : BitVec 8) :
    foldXorBlocks (b :: bs) x = foldXorBlocks bs (x ^^^ b) := rfl

/-- Single-byte encryption of a plaintext byte `pt` (§2.1.1–§2.1.5). -/
@[expose] def encryptByte (pt : BitVec 8) : BitVec 8 :=
  foldXorBlocks (toByteBlocksBE (senderKeyValue pt)) pt

/-- Equation expressing `encryptByte` in terms of `foldXorBlocks` and `toByteBlocksBE`. -/
theorem encryptByte_eq_foldXorBlocks (pt : BitVec 8) :
    encryptByte pt = foldXorBlocks (toByteBlocksBE (senderKeyValue pt)) pt := rfl

/-- Single-byte decryption of a ciphertext byte `ct` using the 32-bit symmetric key `k`
(§2.2.1–§2.2.3). -/
@[expose] def decryptByte (k : SymmetricKey) (ct : BitVec 8) : BitVec 8 :=
  foldXorBlocks (toByteBlocksBE (receiverKeyValue k)) ct

/-- Equation expressing `decryptByte` in terms of `foldXorBlocks` and `toByteBlocksBE`. -/
theorem decryptByte_eq_foldXorBlocks (k : SymmetricKey) (ct : BitVec 8) :
    decryptByte k ct = foldXorBlocks (toByteBlocksBE (receiverKeyValue k)) ct := rfl

/-- File-level (stream) symmetric key generation: one 32-bit `SymmetricKey` per plaintext byte
(§1, §2.1, §3). -/
@[expose] def keyGenStream (msg : List (BitVec 8)) : List SymmetricKey :=
  msg.map keyGen

@[simp] theorem keyGenStream_nil : keyGenStream [] = [] := rfl
@[simp] theorem keyGenStream_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    keyGenStream (b :: bs) = keyGen b :: keyGenStream bs := rfl

/-- File-level (stream) encryption applying `encryptByte` to each byte of the plaintext file
(§1, §2.1, §3). -/
@[expose] def encryptStream (msg : List (BitVec 8)) : List (BitVec 8) :=
  msg.map encryptByte

@[simp] theorem encryptStream_nil : encryptStream [] = [] := rfl
@[simp] theorem encryptStream_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    encryptStream (b :: bs) = encryptByte b :: encryptStream bs := rfl

/-- File-level (stream) decryption applying `decryptByte` pairwise with the transmitted symmetric
keys (§1, §2.2, §3). -/
@[expose] def decryptStream (keys : List SymmetricKey) (ct : List (BitVec 8)) : List (BitVec 8) :=
  List.zipWith decryptByte keys ct

@[simp] theorem decryptStream_nil_left (ct : List (BitVec 8)) : decryptStream [] ct = [] := rfl
@[simp] theorem decryptStream_cons_cons (k : SymmetricKey) (ks : List SymmetricKey)
    (c : BitVec 8) (cs : List (BitVec 8)) :
    decryptStream (k :: ks) (c :: cs) = decryptByte k c :: decryptStream ks cs := rfl

/-! ### Section 5: Generalization to Arbitrary Key-Value Combiners and Reversible Operations -/

/-- Generalized sender key value parameterized by an arbitrary arithmetic combiner `kvFn`
(instantiated by `Nat.gcd` in §2.1.3 and `Nat.lcm` in §5). -/
@[expose] def generalizedSenderKeyValue (kvFn : ℕ → ℕ → ℕ) (pt : BitVec 8) : ℕ :=
  if sOP pt > sEP pt then
    kvFn (kthEven pt.toNat (sOP pt)) (kthEven pt.toNat (sEP pt))
  else
    kvFn (kthOdd pt.toNat (sEP pt)) (kthOdd pt.toNat (sOP pt))

/-- Branch equation for `generalizedSenderKeyValue` when `sOP pt > sEP pt`. -/
theorem generalizedSenderKeyValue_of_gt (kvFn : ℕ → ℕ → ℕ) {pt : BitVec 8}
    (h : sOP pt > sEP pt) :
    generalizedSenderKeyValue kvFn pt =
      kvFn (kthEven pt.toNat (sOP pt)) (kthEven pt.toNat (sEP pt)) := by
  simp [generalizedSenderKeyValue, h]

/-- Branch equation for `generalizedSenderKeyValue` when `sOP pt ≤ sEP pt`. -/
theorem generalizedSenderKeyValue_of_le (kvFn : ℕ → ℕ → ℕ) {pt : BitVec 8}
    (h : sOP pt ≤ sEP pt) :
    generalizedSenderKeyValue kvFn pt =
      kvFn (kthOdd pt.toNat (sEP pt)) (kthOdd pt.toNat (sOP pt)) := by
  simp [generalizedSenderKeyValue, Nat.not_lt.mpr h]

/-- Generalized receiver key value parameterized by `kvFn` (§5). -/
@[expose] def generalizedReceiverKeyValue (kvFn : ℕ → ℕ → ℕ) (k : SymmetricKey) : ℕ :=
  let ptNat := k.block4.toNat + k.block5.toNat
  if k.block3 = 1#1 then
    kvFn (kthEven ptNat k.block4.toNat) (kthEven ptNat k.block5.toNat)
  else
    kvFn (kthOdd ptNat k.block4.toNat) (kthOdd ptNat k.block5.toNat)

/-- Branch equation for `generalizedReceiverKeyValue` when `k.block3 = 1#1`. -/
theorem generalizedReceiverKeyValue_of_one (kvFn : ℕ → ℕ → ℕ) {k : SymmetricKey}
    (h : k.block3 = 1#1) :
    generalizedReceiverKeyValue kvFn k =
      kvFn (kthEven (k.block4.toNat + k.block5.toNat) k.block4.toNat)
        (kthEven (k.block4.toNat + k.block5.toNat) k.block5.toNat) := by
  simp [generalizedReceiverKeyValue, h]

/-- Branch equation for `generalizedReceiverKeyValue` when `k.block3 ≠ 1#1`. -/
theorem generalizedReceiverKeyValue_of_ne_one (kvFn : ℕ → ℕ → ℕ) {k : SymmetricKey}
    (h : k.block3 ≠ 1#1) :
    generalizedReceiverKeyValue kvFn k =
      kvFn (kthOdd (k.block4.toNat + k.block5.toNat) k.block4.toNat)
        (kthOdd (k.block4.toNat + k.block5.toNat) k.block5.toNat) := by
  simp [generalizedReceiverKeyValue, h]

/-- Forward application of a list of reversible byte permutations `op b : Equiv.Perm (BitVec 8)`
from left to right (§5). -/
@[expose] def foldPermBlocks (op : BitVec 8 → Equiv.Perm (BitVec 8)) (blocks : List (BitVec 8))
    (x : BitVec 8) : BitVec 8 :=
  blocks.foldl (fun acc b ↦ op b acc) x

@[simp] theorem foldPermBlocks_nil (op : BitVec 8 → Equiv.Perm (BitVec 8)) (x : BitVec 8) :
    foldPermBlocks op [] x = x := rfl

@[simp] theorem foldPermBlocks_cons (op : BitVec 8 → Equiv.Perm (BitVec 8)) (b : BitVec 8)
    (bs : List (BitVec 8)) (x : BitVec 8) :
    foldPermBlocks op (b :: bs) x = foldPermBlocks op bs (op b x) := rfl

/-- Inverse application of a list of reversible byte permutations from right to left (§5). -/
@[expose] def unfoldPermBlocks (op : BitVec 8 → Equiv.Perm (BitVec 8)) (blocks : List (BitVec 8))
    (x : BitVec 8) : BitVec 8 :=
  blocks.foldr (fun b acc ↦ (op b).symm acc) x

@[simp] theorem unfoldPermBlocks_nil (op : BitVec 8 → Equiv.Perm (BitVec 8)) (x : BitVec 8) :
    unfoldPermBlocks op [] x = x := rfl

@[simp] theorem unfoldPermBlocks_cons (op : BitVec 8 → Equiv.Perm (BitVec 8)) (b : BitVec 8)
    (bs : List (BitVec 8)) (x : BitVec 8) :
    unfoldPermBlocks op (b :: bs) x = (op b).symm (unfoldPermBlocks op bs x) := rfl

/-- Generalized single-byte encryption parameterized by a key-value combiner `kvFn` and reversible
byte operation `op` (§5). -/
@[expose] def generalizedEncryptByte (kvFn : ℕ → ℕ → ℕ) (op : BitVec 8 → Equiv.Perm (BitVec 8))
    (pt : BitVec 8) : BitVec 8 :=
  foldPermBlocks op (toByteBlocksBE (generalizedSenderKeyValue kvFn pt)) pt

/-- Equation expressing `generalizedEncryptByte` via `foldPermBlocks`. -/
theorem generalizedEncryptByte_eq (kvFn : ℕ → ℕ → ℕ) (op : BitVec 8 → Equiv.Perm (BitVec 8))
    (pt : BitVec 8) :
    generalizedEncryptByte kvFn op pt =
      foldPermBlocks op (toByteBlocksBE (generalizedSenderKeyValue kvFn pt)) pt := rfl

/-- Generalized single-byte decryption parameterized by `kvFn` and `op` (§5). -/
@[expose] def generalizedDecryptByte (kvFn : ℕ → ℕ → ℕ) (op : BitVec 8 → Equiv.Perm (BitVec 8))
    (k : SymmetricKey) (ct : BitVec 8) : BitVec 8 :=
  unfoldPermBlocks op (toByteBlocksBE (generalizedReceiverKeyValue kvFn k)) ct

/-- Equation expressing `generalizedDecryptByte` via `unfoldPermBlocks`. -/
theorem generalizedDecryptByte_eq (kvFn : ℕ → ℕ → ℕ) (op : BitVec 8 → Equiv.Perm (BitVec 8))
    (k : SymmetricKey) (ct : BitVec 8) :
    generalizedDecryptByte kvFn op k ct =
      unfoldPermBlocks op (toByteBlocksBE (generalizedReceiverKeyValue kvFn k)) ct := rfl

/-- LCM-and-XOR variant of byte encryption mentioned in Section 5. -/
@[expose] def lcmEncryptByte (pt : BitVec 8) : BitVec 8 :=
  generalizedEncryptByte Nat.lcm Equiv.xor pt

/-- LCM-and-XOR variant of byte decryption mentioned in Section 5. -/
@[expose] def lcmDecryptByte (k : SymmetricKey) (ct : BitVec 8) : BitVec 8 :=
  generalizedDecryptByte Nat.lcm Equiv.xor k ct

end Papers.arxiv_1605_02954
