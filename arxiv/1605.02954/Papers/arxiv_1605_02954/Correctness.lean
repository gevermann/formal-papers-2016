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

public import Papers.arxiv_1605_02954.Defs
import Mathlib.Data.Nat.GCD.Basic

/-!
# Correctness, Arithmetic Structure, and Worked Examples (`arXiv:1605.02954v1`)

This module proves the core correctness and structural properties of the Manna–Dutta ciphering
protocol (`arXiv:1605.02954v1`, Sections 2–3 and Section 5), together with formal verifications of
all worked examples in Sections 2 and 3 (Tables 1 and 2).

## Main results

- `Papers.arxiv_1605_02954.receiverKeyValue_keyGen`: sender and receiver derive the exact same
  symmetric key value for every plaintext byte (§2.1.3, §2.2.2).
- `Papers.arxiv_1605_02954.senderKeyValue_eq_formula`: invariance of the key value under the
  `k = 0` boundary convention across all 256 bytes.
- `Papers.arxiv_1605_02954.senderKeyValue_le`: algebraic upper bound `senderKeyValue pt ≤ 170`
  (and `≤ 85` in the odd branch), implying every GCD key value fits inside a single 8-bit block.
- `Papers.arxiv_1605_02954.foldXorBlocks_involutive`: multi-block iterative XOR folding is an
  involution on `BitVec 8` for arbitrary block lists (§2.1.5, §2.2.3).
- `Papers.arxiv_1605_02954.decryptByte_encryptByte`,
  `Papers.arxiv_1605_02954.decryptStream_encryptStream`: exact byte-level and file-level
  decryption correctness, plus length preservation (`length_encryptStream`, `length_decryptStream`).
- `Papers.arxiv_1605_02954.generalizedDecryptByte_encryptByte`,
  `Papers.arxiv_1605_02954.lcmDecryptByte_encryptByte`: round-trip correctness for arbitrary
  key-value combiners (including `Nat.lcm`) and reversible byte operations (§5).
- `Papers.arxiv_1605_02954.example_char_d`, `Papers.arxiv_1605_02954.example_char_o`,
  `Papers.arxiv_1605_02954.example_stream_do`,
  `Papers.arxiv_1605_02954.table2_second_char_discrepancy`: exact verification of Sections 2–3
  worked examples and Table 2's typographical decimal/character mismatch.
-/

public section

namespace Papers.arxiv_1605_02954

/-! ### Sender–Receiver Key-Value Agreement -/

/-- For any arithmetic combiner `kvFn`, the receiver's key value computed from `keyGen pt` equals
the sender's key value computed directly from `pt`. -/
theorem generalizedReceiverKeyValue_keyGen (kvFn : ℕ → ℕ → ℕ) (pt : BitVec 8) :
    generalizedReceiverKeyValue kvFn (keyGen pt) = generalizedSenderKeyValue kvFn pt := by
  by_cases hgt : sOP pt > sEP pt
  · have h3 : (keyGen pt).block3 = 1#1 := by simp [hgt]
    rw [generalizedReceiverKeyValue_of_one kvFn h3, generalizedSenderKeyValue_of_gt kvFn hgt,
      keyGen_block4_add_block5 pt, keyGen_block4_toNat pt, keyGen_block5_toNat pt,
      max_eq_left (Nat.le_of_lt hgt), min_eq_right (Nat.le_of_lt hgt)]
  · have hle : sOP pt ≤ sEP pt := Nat.le_of_not_lt hgt
    have h3 : (keyGen pt).block3 ≠ 1#1 := by
      simp only [keyGen_block3, hgt, ↓reduceIte]
      decide
    rw [generalizedReceiverKeyValue_of_ne_one kvFn h3, generalizedSenderKeyValue_of_le kvFn hle,
      keyGen_block4_add_block5 pt, keyGen_block4_toNat pt, keyGen_block5_toNat pt,
      max_eq_right hle, min_eq_left hle]

/-- Sender and receiver derive identical GCD-based symmetric key values for every plaintext byte
(§2.1.3 and §2.2.2). -/
theorem receiverKeyValue_keyGen (pt : BitVec 8) :
    receiverKeyValue (keyGen pt) = senderKeyValue pt := by
  by_cases hgt : sOP pt > sEP pt
  · have h3 : (keyGen pt).block3 = 1#1 := by simp [hgt]
    rw [receiverKeyValue_of_one h3, senderKeyValue_of_gt hgt,
      keyGen_block4_add_block5 pt, keyGen_block4_toNat pt, keyGen_block5_toNat pt,
      max_eq_left (Nat.le_of_lt hgt), min_eq_right (Nat.le_of_lt hgt)]
  · have hle : sOP pt ≤ sEP pt := Nat.le_of_not_lt hgt
    have h3 : (keyGen pt).block3 ≠ 1#1 := by
      simp only [keyGen_block3, hgt, ↓reduceIte]
      decide
    rw [receiverKeyValue_of_ne_one h3, senderKeyValue_of_le hle,
      keyGen_block4_add_block5 pt, keyGen_block4_toNat pt, keyGen_block5_toNat pt,
      max_eq_right hle, min_eq_left hle]

/-! ### Boundary-Convention Invariance, Parity Dichotomy, and Upper Bounds -/

private theorem gcd_six_mul_sub_one_two_mul {m : ℕ} (hm : 0 < m) :
    Nat.gcd (6 * m - 1) (2 * m) = 1 := by
  refine Nat.eq_one_of_dvd_one ?_
  have hd1 : Nat.gcd (6 * m - 1) (2 * m) ∣ 6 * m - 1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (6 * m - 1) (2 * m) ∣ 3 * (2 * m) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3
  have hsub := Nat.dvd_sub hd2 hd1
  have heq : 3 * (2 * m) - (6 * m - 1) = 1 := by omega
  rwa [heq] at hsub

private theorem gcd_six_mul_sub_one_two_mul_sub_one {m : ℕ} (hm : 0 < m) :
    Nat.gcd (6 * m - 1) (2 * m - 1) = 1 := by
  have hd1 : Nat.gcd (6 * m - 1) (2 * m - 1) ∣ 6 * m - 1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (6 * m - 1) (2 * m - 1) ∣ 2 * m - 1 := Nat.gcd_dvd_right _ _
  have hd3 : Nat.gcd (6 * m - 1) (2 * m - 1) ∣ 3 * (2 * m - 1) := dvd_mul_of_dvd_right hd2 3
  have hd_two : Nat.gcd (6 * m - 1) (2 * m - 1) ∣ 2 := by
    have hsub := Nat.dvd_sub hd1 hd3
    have heq : (6 * m - 1) - 3 * (2 * m - 1) = 2 := by omega
    rwa [heq] at hsub
  have hnot2 : ¬ 2 ∣ Nat.gcd (6 * m - 1) (2 * m - 1) := by
    intro h2
    have h2' : 2 ∣ 2 * m - 1 := dvd_trans h2 hd2
    obtain ⟨k, hk⟩ := h2'
    omega
  have hle : Nat.gcd (6 * m - 1) (2 * m - 1) ≤ 2 := Nat.le_of_dvd (by decide) hd_two
  have hpos : 0 < Nat.gcd (6 * m - 1) (2 * m - 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  have hne2 : Nat.gcd (6 * m - 1) (2 * m - 1) ≠ 2 := fun h ↦ hnot2 (by rw [h])
  omega

/-- The `0`-step boundary convention (`kthEven`/`kthOdd`) and the unguarded closed-form formula
(`kthEvenFormula`/`kthOddFormula`) produce the exact same symmetric key value on every byte
`pt : BitVec 8`. -/
theorem senderKeyValue_eq_formula (pt : BitVec 8) :
    senderKeyValue pt = senderKeyValueFormula pt := by
  by_cases hgt : sOP pt > sEP pt
  · rw [senderKeyValue_of_gt hgt, senderKeyValueFormula_of_gt hgt]
    have hop_pos : 0 < sOP pt := by omega
    rw [kthEven_of_pos hop_pos]
    by_cases hep : sEP pt = 0
    · rw [hep, kthEven_zero]
      have hpt : pt.toNat = sOP pt := by
        have := sOP_add_sEP pt
        omega
      obtain ⟨m, hm⟩ := sOP_even pt
      congr 1
      change pt.toNat = 2 * (pt.toNat / 2 + 0)
      omega
    · rw [kthEven_of_pos (Nat.pos_of_ne_zero hep)]
      rfl
  · have hle : sOP pt ≤ sEP pt := Nat.le_of_not_lt hgt
    rw [senderKeyValue_of_le hle, senderKeyValueFormula_of_le hle]
    by_cases hep : sEP pt = 0
    · have hop : sOP pt = 0 := by omega
      have hpt : pt.toNat = 0 := by
        rw [← sOP_add_sEP pt, hop, hep]
      rw [hep, hop, hpt, kthOdd_zero]
      rfl
    · have hep_pos : 0 < sEP pt := Nat.pos_of_ne_zero hep
      rw [kthOdd_of_pos hep_pos]
      by_cases hop : sOP pt = 0
      · rw [hop, kthOdd_zero]
        have hpt : pt.toNat = sEP pt := by
          have := sOP_add_sEP pt
          omega
        rcases Nat.even_or_odd pt.toNat with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_pos : 0 < m := by omega
          have h1 : 2 * ((pt.toNat + 1) / 2 + sEP pt) - 1 = 6 * m - 1 := by omega
          have h2 : kthOddFormula pt.toNat (sEP pt) = 6 * m - 1 := by
            change 2 * ((pt.toNat + 1) / 2 + sEP pt) - 1 = 6 * m - 1
            omega
          have h3 : kthOddFormula pt.toNat 0 = 2 * m - 1 := by
            change 2 * ((pt.toNat + 1) / 2 + 0) - 1 = 2 * m - 1
            omega
          have h4 : pt.toNat = 2 * m := by omega
          rw [h1, h2, h3, h4, gcd_six_mul_sub_one_two_mul hm_pos,
            gcd_six_mul_sub_one_two_mul_sub_one hm_pos]
        · congr 1
          change pt.toNat = 2 * ((pt.toNat + 1) / 2 + 0) - 1
          omega
      · rw [kthOdd_of_pos (Nat.pos_of_ne_zero hop)]
        rfl

/-- `senderKeyValue pt = 0` holds if and only if `pt = 0#8`. -/
theorem senderKeyValue_eq_zero_iff (pt : BitVec 8) :
    senderKeyValue pt = 0 ↔ pt = 0#8 := by
  constructor
  · intro h
    by_cases hgt : sOP pt > sEP pt
    · rw [senderKeyValue_of_gt hgt] at h
      have ha : 0 < kthEven pt.toNat (sOP pt) :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_kthEven (by omega))
      have hpos := Nat.gcd_pos_of_pos_left (kthEven pt.toNat (sEP pt)) ha
      omega
    · have hle : sOP pt ≤ sEP pt := Nat.le_of_not_lt hgt
      rw [senderKeyValue_of_le hle] at h
      by_cases hep : sEP pt = 0
      · have hop : sOP pt = 0 := by omega
        exact BitVec.eq_of_toNat_eq (by rw [← sOP_add_sEP pt, hop, hep]; rfl)
      · have ha : 0 < kthOdd pt.toNat (sEP pt) :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_kthOdd (Nat.pos_of_ne_zero hep))
        have hpos := Nat.gcd_pos_of_pos_left (kthOdd pt.toNat (sOP pt)) ha
        omega
  · rintro rfl
    decide

/-- Whenever `sOP pt > sEP pt` (the even-term branch of §2.1.3), `senderKeyValue pt` is even. -/
theorem senderKeyValue_even_of_gt {pt : BitVec 8} (h : sOP pt > sEP pt) :
    Even (senderKeyValue pt) := by
  rw [senderKeyValue_of_gt h]
  have ha : 2 ∣ kthEven pt.toNat (sOP pt) := by
    obtain ⟨m, hm⟩ := kthEven_even (n := pt.toNat) (k := sOP pt) (by omega)
    exact ⟨m, by omega⟩
  have hb : 2 ∣ kthEven pt.toNat (sEP pt) := by
    by_cases hep : sEP pt = 0
    · rw [hep, kthEven_zero]
      have hpt : pt.toNat = sOP pt := by
        have := sOP_add_sEP pt
        omega
      rw [hpt]
      obtain ⟨m, hm⟩ := sOP_even pt
      exact ⟨m, by omega⟩
    · obtain ⟨m, hm⟩ := kthEven_even (n := pt.toNat) (k := sEP pt) (Nat.pos_of_ne_zero hep)
      exact ⟨m, by omega⟩
  obtain ⟨k, hk⟩ := Nat.dvd_gcd ha hb
  exact ⟨k, by omega⟩

/-- Whenever `sOP pt ≤ sEP pt` and `pt ≠ 0#8` (the odd-term branch of §2.1.3), `senderKeyValue pt`
is odd. -/
theorem senderKeyValue_odd_of_le {pt : BitVec 8} (hle : sOP pt ≤ sEP pt) (hne : pt ≠ 0#8) :
    Odd (senderKeyValue pt) := by
  have hep_pos : 0 < sEP pt := by
    by_contra h0
    have hep : sEP pt = 0 := by omega
    have hop : sOP pt = 0 := by omega
    exact hne (BitVec.eq_of_toNat_eq (by rw [← sOP_add_sEP pt, hop, hep]; rfl))
  rw [senderKeyValue_of_le hle]
  have hodd_a : Odd (kthOdd pt.toNat (sEP pt)) := kthOdd_odd hep_pos
  have hdvd : Nat.gcd (kthOdd pt.toNat (sEP pt)) (kthOdd pt.toNat (sOP pt)) ∣
      kthOdd pt.toNat (sEP pt) := Nat.gcd_dvd_left _ _
  rcases Nat.even_or_odd (Nat.gcd (kthOdd pt.toNat (sEP pt)) (kthOdd pt.toNat (sOP pt))) with
    ⟨k, hk⟩ | hodd
  · obtain ⟨m, hm⟩ := hdvd
    obtain ⟨r, hr⟩ := hodd_a
    rw [hk, hr] at hm
    have heven : 2 * r + 1 = 2 * (k * m) := by
      calc
        2 * r + 1 = (k + k) * m := hm
        _ = 2 * (k * m) := by rw [← two_mul, mul_assoc]
    omega
  · exact hodd

private theorem coprime_two_of_odd {n : ℕ} (hodd : Odd n) : Nat.Coprime n 2 := by
  have hd2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
  have hdn : Nat.gcd n 2 ∣ n := Nat.gcd_dvd_left n 2
  have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by decide)
  have hne2 : Nat.gcd n 2 ≠ 2 := by
    intro h2
    rw [h2] at hdn
    obtain ⟨m, hm⟩ := hdn
    obtain ⟨r, hr⟩ := hodd
    omega
  change Nat.gcd n 2 = 1
  omega

/-- In the odd-term branch (`sOP pt ≤ sEP pt`), `senderKeyValue pt` is bounded above by `85`. -/
theorem senderKeyValue_le_of_le {pt : BitVec 8} (hle : sOP pt ≤ sEP pt) :
    senderKeyValue pt ≤ 85 := by
  by_cases hpt0 : pt = 0#8
  · rw [(senderKeyValue_eq_zero_iff pt).mpr hpt0]
    omega
  · by_cases hop : sOP pt = 0
    · have hep_pos : 0 < sEP pt := by
        have := sOP_add_sEP pt
        have hpt_pos : 0 < pt.toNat := Nat.pos_of_ne_zero (fun h ↦ hpt0 (BitVec.eq_of_toNat_eq h))
        omega
      have hpt : pt.toNat = sEP pt := by
        have := sOP_add_sEP pt
        omega
      rw [senderKeyValue_of_le hle, hop, kthOdd_zero]
      exact le_trans (Nat.gcd_le_right _ (by omega)) (by rw [hpt]; exact sEP_le pt)
    · have hop_pos : 0 < sOP pt := Nat.pos_of_ne_zero hop
      have hne_eq : sOP pt ≠ sEP pt := fun h ↦ hpt0 ((sOP_eq_sEP_iff pt).mp h)
      have hlt : sOP pt < sEP pt := Nat.lt_of_le_of_ne hle hne_eq
      have hodd : Odd (senderKeyValue pt) := senderKeyValue_odd_of_le hle hpt0
      rw [senderKeyValue_of_le hle, kthOdd_of_pos (by omega), kthOdd_of_pos hop_pos] at hodd ⊢
      set a := 2 * ((pt.toNat + 1) / 2 + sEP pt) - 1
      set b := 2 * ((pt.toNat + 1) / 2 + sOP pt) - 1
      have hdiff : a - b = 2 * (sEP pt - sOP pt) := by omega
      have hd_diff : Nat.gcd a b ∣ 2 * (sEP pt - sOP pt) := by
        rw [← hdiff]
        exact Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      have hcop : Nat.Coprime (Nat.gcd a b) 2 := coprime_two_of_odd hodd
      have hd_sub : Nat.gcd a b ∣ sEP pt - sOP pt := hcop.dvd_of_dvd_mul_left hd_diff
      have hle_sub : Nat.gcd a b ≤ sEP pt - sOP pt := Nat.le_of_dvd (by omega) hd_sub
      have hep_le : sEP pt ≤ 85 := sEP_le pt
      omega

/-- Every GCD-based symmetric key value satisfies `senderKeyValue pt ≤ 170` (hence `< 256`).
Consequently, the multi-block binary folding of §§2.1.4–2.1.5 always collapses to a single
8-bit block for the GCD protocol. -/
theorem senderKeyValue_le (pt : BitVec 8) : senderKeyValue pt ≤ 170 := by
  by_cases hgt : sOP pt > sEP pt
  · by_cases hep : sEP pt = 0
    · rw [senderKeyValue_of_gt hgt, hep, kthEven_zero]
      have hpt : pt.toNat = sOP pt := by
        have := sOP_add_sEP pt
        omega
      exact le_trans (Nat.gcd_le_right _ (by omega)) (by rw [hpt]; exact sOP_le pt)
    · have hep_pos : 0 < sEP pt := Nat.pos_of_ne_zero hep
      rw [senderKeyValue_of_gt hgt, kthEven_of_pos (by omega), kthEven_of_pos hep_pos]
      set a := 2 * (pt.toNat / 2 + sOP pt)
      set b := 2 * (pt.toNat / 2 + sEP pt)
      set d := Nat.gcd a b
      by_contra hbig
      have hd_gt : 170 < d := by omega
      have hdiff : a - b = 2 * (sOP pt - sEP pt) := by omega
      have hd_diff : d ∣ 2 * (sOP pt - sEP pt) := by
        rw [← hdiff]
        exact Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      obtain ⟨q, hq⟩ := hd_diff
      have hop_le : sOP pt ≤ 170 := sOP_le pt
      have hq_pos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this] at hq
        omega
      have hq_lt2 : q < 2 := by
        by_contra hq2
        have hmul : 171 * 2 ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hq_eq : q = 1 := by omega
      have hd_eq : d = 2 * (sOP pt - sEP pt) := by
        rw [hq_eq, mul_one] at hq
        exact hq.symm
      have hd_b : 2 * (sOP pt - sEP pt) ∣ 2 * (pt.toNat / 2 + sEP pt) := by
        rw [← hd_eq]
        exact Nat.gcd_dvd_right a b
      have hdiv : sOP pt - sEP pt ∣ pt.toNat / 2 + sEP pt :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd_b
      obtain ⟨k, hk⟩ := hdiv
      have hsum : sOP pt + sEP pt = pt.toNat := sOP_add_sEP pt
      have hgap : ¬ (22 ≤ sEP pt ∧ sEP pt ≤ 63) := sEP_not_mem_gap pt
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this] at hk
        omega
      have hk_le : k ≤ 2 := by
        by_contra hk3
        have hmul : 86 * 3 ≤ (sOP pt - sEP pt) * k := Nat.mul_le_mul (by omega) (by omega)
        have hpt_lt : pt.toNat < 256 := pt.isLt
        omega
      rcases Nat.le_iff_lt_or_eq.mp hk_le with hk_lt | rfl
      · have hk1 : k = 1 := by omega
        rw [hk1, mul_one] at hk
        omega
      · obtain ⟨m, hm⟩ := sOP_even pt
        have hep_bits := sEP_eq_sum_four pt
        split_ifs at hep_bits <;> omega
  · exact le_trans (senderKeyValue_le_of_le (Nat.le_of_not_lt hgt)) (by decide)

/-- Every GCD-based symmetric key value fits strictly inside an 8-bit unsigned integer (`< 256`). -/
theorem senderKeyValue_lt_256 (pt : BitVec 8) : senderKeyValue pt < 256 :=
  Nat.lt_of_le_of_lt (senderKeyValue_le pt) (by decide)

/-! ### Multi-Block XOR Folding and Byte/Stream Correctness -/

/-- The bit representation obtained from `toByteBlocksBE n` via `Cslib.Crypto.bytesToBitsBE`
always has bit-length equal to `8` times the number of blocks (§2.1.4). -/
theorem length_bytesToBitsBE_toByteBlocksBE (n : ℕ) :
    (Cslib.Crypto.bytesToBitsBE ((toByteBlocksBE n).map BitVec.toFin)).length =
      8 * (toByteBlocksBE n).length := by
  rw [Cslib.Crypto.length_bytesToBitsBE, List.length_map]

/-- Successively XORing a list of 8-bit blocks starting from `x` equals XORing `x` with the XOR
fold of the blocks starting from `0`. -/
theorem foldXorBlocks_eq_xor (blocks : List (BitVec 8)) (x : BitVec 8) :
    foldXorBlocks blocks x = x ^^^ foldXorBlocks blocks 0#8 := by
  induction blocks generalizing x with
  | nil => simp
  | cons b bs ih =>
    simp only [foldXorBlocks_cons]
    rw [ih (x ^^^ b), ih (0#8 ^^^ b), BitVec.zero_xor, LawfulXor.xor_assoc]

/-- Multi-block iterative XOR folding is an involution on `BitVec 8` for every list of 8-bit
blocks, establishing encryption–decryption symmetry for arbitrarily large key values
(§§2.1.5, 2.2.3). -/
theorem foldXorBlocks_involutive (blocks : List (BitVec 8)) :
    Function.Involutive (foldXorBlocks blocks) := by
  intro x
  rw [foldXorBlocks_eq_xor, foldXorBlocks_eq_xor]
  exact xor_cancel_right x (foldXorBlocks blocks 0#8)

/-- For `n < 256`, `foldXorBlocks (toByteBlocksBE n) x` simplifies to a single 8-bit XOR. -/
theorem foldXorBlocks_toByteBlocksBE_of_lt {n : ℕ} (h : n < 256) (x : BitVec 8) :
    foldXorBlocks (toByteBlocksBE n) x = x ^^^ BitVec.ofNat 8 n := by
  rw [toByteBlocksBE_of_lt h, foldXorBlocks_cons, foldXorBlocks_nil]

/-- Because `senderKeyValue pt < 256`, single-byte encryption reduces to a single 8-bit XOR
`pt ^^^ BitVec.ofNat 8 (senderKeyValue pt)`. -/
theorem encryptByte_eq_xor (pt : BitVec 8) :
    encryptByte pt = pt ^^^ BitVec.ofNat 8 (senderKeyValue pt) := by
  rw [encryptByte_eq_foldXorBlocks]
  exact foldXorBlocks_toByteBlocksBE_of_lt (senderKeyValue_lt_256 pt) pt

/-- Byte-level decryption recovers the exact plaintext byte for every `pt : BitVec 8`
(§2.1–§2.2). -/
theorem decryptByte_encryptByte (pt : BitVec 8) :
    decryptByte (keyGen pt) (encryptByte pt) = pt := by
  rw [decryptByte_eq_foldXorBlocks, encryptByte_eq_foldXorBlocks, receiverKeyValue_keyGen]
  exact foldXorBlocks_involutive _ pt

/-- Stream-level (file-level) decryption recovers the exact plaintext byte stream for every file
`msg : List (BitVec 8)` (Abstract, §1, §2, §3). -/
theorem decryptStream_encryptStream (msg : List (BitVec 8)) :
    decryptStream (keyGenStream msg) (encryptStream msg) = msg := by
  induction msg with
  | nil => rfl
  | cons b bs ih =>
    rw [keyGenStream_cons, encryptStream_cons, decryptStream_cons_cons,
      decryptByte_encryptByte b, ih]

/-- File-level encryption preserves file length in bytes (§4.1–§4.5, §5). -/
theorem length_encryptStream (msg : List (BitVec 8)) :
    (encryptStream msg).length = msg.length := by
  induction msg with
  | nil => rfl
  | cons b bs ih =>
    rw [encryptStream_cons, List.length_cons, List.length_cons, ih]

/-- File-level key generation produces exactly one 32-bit key per plaintext byte (§5). -/
theorem length_keyGenStream (msg : List (BitVec 8)) :
    (keyGenStream msg).length = msg.length := by
  induction msg with
  | nil => rfl
  | cons b bs ih =>
    rw [keyGenStream_cons, List.length_cons, List.length_cons, ih]

/-- File-level decryption preserves file length whenever the key stream matches the ciphertext
length (§4.1–§4.5). -/
theorem length_decryptStream {keys : List SymmetricKey} {ct : List (BitVec 8)}
    (h : keys.length = ct.length) :
    (decryptStream keys ct).length = ct.length := by
  induction keys generalizing ct with
  | nil =>
    cases ct with
    | nil => rfl
    | cons _ _ => simp at h
  | cons k ks ih =>
    cases ct with
    | nil => simp at h
    | cons c cs =>
      rw [decryptStream_cons_cons, List.length_cons, List.length_cons]
      exact congrArg (· + 1) (ih (Nat.succ.inj h))

/-! ### Section 5: Correctness of the Reversible-Operation & LCM Generalization -/

/-- Right-to-left inverse folding cancels left-to-right forward folding for any family of
permutations `op : BitVec 8 → Equiv.Perm (BitVec 8)`. -/
theorem unfoldPermBlocks_foldPermBlocks (op : BitVec 8 → Equiv.Perm (BitVec 8))
    (blocks : List (BitVec 8)) (x : BitVec 8) :
    unfoldPermBlocks op blocks (foldPermBlocks op blocks x) = x := by
  induction blocks generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [foldPermBlocks_cons, unfoldPermBlocks_cons, ih (op b x), Equiv.symm_apply_apply]

/-- Generalized single-byte decryption recovers `pt` for any arithmetic combiner `kvFn` and any
reversible byte operation `op : BitVec 8 → Equiv.Perm (BitVec 8)` (§5). -/
theorem generalizedDecryptByte_encryptByte (kvFn : ℕ → ℕ → ℕ)
    (op : BitVec 8 → Equiv.Perm (BitVec 8)) (pt : BitVec 8) :
    generalizedDecryptByte kvFn op (keyGen pt) (generalizedEncryptByte kvFn op pt) = pt := by
  rw [generalizedDecryptByte_eq, generalizedEncryptByte_eq,
    generalizedReceiverKeyValue_keyGen]
  exact unfoldPermBlocks_foldPermBlocks op _ pt

/-- Round-trip decryption correctness for the LCM-and-XOR variant proposed in Section 5. -/
theorem lcmDecryptByte_encryptByte (pt : BitVec 8) :
    lcmDecryptByte (keyGen pt) (lcmEncryptByte pt) = pt :=
  generalizedDecryptByte_encryptByte Nat.lcm Equiv.xor pt

/-! ### Sections 2–3: Formal Verification of All Worked Examples (Tables 1 & 2) -/

/-- Preliminaries examples from Section 2 (`31` is odd, `16` is even, `gcd(54, 24) = 6`). -/
theorem example_section2_preliminaries :
    Odd (31 : ℕ) ∧ Even (16 : ℕ) ∧ Nat.gcd 54 24 = 6 := by
  refine ⟨⟨15, rfl⟩, ⟨8, rfl⟩, by decide⟩

/-- Complete step-by-step verification of the worked example `'d'` (ASCII `100`) from §§2.1–2.2
and Tables 1–2. -/
theorem example_char_d :
    sOP 100#8 = 32 ∧
    sEP 100#8 = 68 ∧
    (keyGen 100#8).block3 = 0#1 ∧
    (keyGen 100#8).block4 = 68#8 ∧
    (keyGen 100#8).block5 = 32#8 ∧
    kthOdd 100 68 = 235 ∧
    kthOdd 100 32 = 163 ∧
    senderKeyValue 100#8 = 1 ∧
    toByteBlocksBE (senderKeyValue 100#8) = [1#8] ∧
    encryptByte 100#8 = 101#8 ∧
    decryptByte (keyGen 100#8) 101#8 = 100#8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_, ?_, ?_⟩
  · rw [show senderKeyValue 100#8 = 1 by decide, toByteBlocksBE_of_lt (by decide)]
  · rw [encryptByte_eq_xor, show senderKeyValue 100#8 = 1 by decide]
    decide
  · rw [show (101#8 : BitVec 8) = encryptByte 100#8 by
      rw [encryptByte_eq_xor, show senderKeyValue 100#8 = 1 by decide]; decide]
    exact decryptByte_encryptByte 100#8

/-- Complete step-by-step verification of the worked example `'o'` (ASCII `111`) from §3
(Tables 1–2). -/
theorem example_char_o :
    sOP 111#8 = 42 ∧
    sEP 111#8 = 69 ∧
    (keyGen 111#8).block3 = 0#1 ∧
    (keyGen 111#8).block4 = 69#8 ∧
    (keyGen 111#8).block5 = 42#8 ∧
    kthOdd 111 69 = 249 ∧
    kthOdd 111 42 = 195 ∧
    senderKeyValue 111#8 = 3 ∧
    toByteBlocksBE (senderKeyValue 111#8) = [3#8] ∧
    encryptByte 111#8 = 108#8 ∧
    decryptByte (keyGen 111#8) 108#8 = 111#8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_, ?_, ?_⟩
  · rw [show senderKeyValue 111#8 = 3 by decide, toByteBlocksBE_of_lt (by decide)]
  · rw [encryptByte_eq_xor, show senderKeyValue 111#8 = 3 by decide]
    decide
  · rw [show (108#8 : BitVec 8) = encryptByte 111#8 by
      rw [encryptByte_eq_xor, show senderKeyValue 111#8 = 3 by decide]; decide]
    exact decryptByte_encryptByte 111#8

/-- End-to-end verification of the Section 3 file `"do"` (`[100#8, 111#8]`) encrypting to `"el"`
(`[101#8, 108#8]`) and decrypting back to `"do"`. -/
theorem example_stream_do :
    encryptStream [100#8, 111#8] = [101#8, 108#8] ∧
    decryptStream (keyGenStream [100#8, 111#8]) [101#8, 108#8] = [100#8, 111#8] := by
  have hd := example_char_d
  have ho := example_char_o
  have henc : encryptStream [100#8, 111#8] = [101#8, 108#8] := by
    rw [encryptStream_cons, encryptStream_cons, encryptStream_nil,
      hd.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.1]
  refine ⟨henc, ?_⟩
  rw [← henc]
  exact decryptStream_encryptStream [100#8, 111#8]

/-- Formalization note witness for §3, Table 2 (Decryption Process, column 3): the binary XOR
`00000011 ⊕ 01101100` shown in Table 2 equals `01101111₂ = 111₁₀` (`'o'`), whereas Table 2
prints `108₁₀` / `e (ASCII : 108)` in the final decimal and character rows. -/
theorem table2_second_char_discrepancy :
    (3#8 ^^^ 108#8) = 111#8 ∧ (3#8 ^^^ 108#8).toNat = 111 ∧ (3#8 ^^^ 108#8).toNat ≠ 108 := by
  decide

/-- Concrete multi-block verification of the Section 5 LCM-and-XOR variant on `'d'` (`100#8`),
where `lcm(235, 163) = 38305` splits into two 8-bit blocks `[149#8, 161#8]` and still decrypts
losslessly back to `100#8`. -/
theorem example_lcm_char_d :
    generalizedSenderKeyValue Nat.lcm 100#8 = 38305 ∧
    toByteBlocksBE (generalizedSenderKeyValue Nat.lcm 100#8) = [149#8, 161#8] ∧
    lcmDecryptByte (keyGen 100#8) (lcmEncryptByte 100#8) = 100#8 := by
  have hkv : generalizedSenderKeyValue Nat.lcm 100#8 = 38305 := by decide
  refine ⟨hkv, ?_, lcmDecryptByte_encryptByte 100#8⟩
  rw [hkv, toByteBlocksBE_of_ge (by decide), toByteBlocksBE_of_lt (by decide)]
  decide

end Papers.arxiv_1605_02954
