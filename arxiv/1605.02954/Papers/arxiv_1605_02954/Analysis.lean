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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_1605_02954.Correctness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Security, Chi-Squared, and Avalanche Analysis (`arXiv:1605.02954v1`)

This module formalizes the cryptographic security properties and statistical evaluation metrics
from Sections 1, 4, and 5 of Sarbajit Manna and Saurabh Dutta, *Proposing A Ciphering Protocol*
(`arXiv:1605.02954v1`), built on canonical `Mathlib` and `CslibFrontier` carriers.

## Main definitions

- `Papers.arxiv_1605_02954.keyedCiphertextProb`: ciphertext probability mass induced by sampling
  a reachable symmetric key according to a weight distribution `w : BitVec 8 → ℝ` and XOR-folding
  its derived key value onto a plaintext byte `m`.
- `Papers.arxiv_1605_02954.byteFreq`, `Papers.arxiv_1605_02954.srcSupport`,
  `Papers.arxiv_1605_02954.degreesOfFreedom`, `Papers.arxiv_1605_02954.pearsonChiSquared`:
  Pearson's goodness-of-fit chi-squared statistic `X² = ∑ (f_o - f_e)² / f_e` (§4, Eq. (1)).
- `Papers.arxiv_1605_02954.empiricalFreq`, `Papers.arxiv_1605_02954.empiricalTVDist`:
  empirical byte probability distribution and total variation distance between source and
  ciphertext files.
- `Papers.arxiv_1605_02954.byteHammingDist`, `Papers.arxiv_1605_02954.flipBit`,
  `Papers.arxiv_1605_02954.byteAvalancheBits`, `Papers.arxiv_1605_02954.streamAvalancheRate`,
  `Papers.arxiv_1605_02954.uniformAvalancheSum`,
  `Papers.arxiv_1605_02954.uniformAvalancheRate`: bit-level avalanche metrics built on
  `Mathlib.InformationTheory.Hamming.hammingDist` (§4, §5).

## Main results

- `Papers.arxiv_1605_02954.encryptByte_eq_zero_of_sEP_eq_zero`,
  `Papers.arxiv_1605_02954.encryptByte_eq_zero_of_sOP_eq_zero_of_odd`,
  `Papers.arxiv_1605_02954.card_zero_ciphertext_preimage_ge`: all 24 bytes with `sEP = 0` or
  (`sOP = 0` and odd) collapse to ciphertext `0#8`, establishing non-injectivity
  (`not_injective_encryptByte`), an image bound (`card_image_encryptByte_le`), and impossibility
  of keyless decryption (`not_exists_keyless_leftInverse`).
- `Papers.arxiv_1605_02954.not_ciphertextIndist_reachableKeys`: for every probability
  distribution over reachable symmetric keys `keyGen pt`, the induced key-value XOR cipher fails
  ciphertext indistinguishability (and hence Shannon perfect secrecy).
- `Papers.arxiv_1605_02954.pearsonChiSquared_nonneg`,
  `Papers.arxiv_1605_02954.not_pearsonChiSquared_eq_neg`,
  `Papers.arxiv_1605_02954.pearsonChiSquared_eq_zero_iff`: Pearson's chi-squared statistic
  (Eq. (1)) is always nonnegative (refuting the negative table entries in Tables 5–7) and vanishes
  if and only if every observed source byte preserves its frequency.
- `Papers.arxiv_1605_02954.four_mul_length_mul_tvDist_sq_le_pearsonChiSquared`: Cauchy–Schwarz /
  Le Cam lower bound linking Eq. (1) to total variation distance (`4 · N · TV² ≤ X²`).
- `Papers.arxiv_1605_02954.uniformAvalancheSum_bit2`,
  `Papers.arxiv_1605_02954.uniformAvalancheSum_bit3`,
  `Papers.arxiv_1605_02954.uniformAvalancheRate_lt_half`: exact uniform single-bit avalanche
  totals (`292/2048` at bit 2, `348/2048` at bit 3) and proof that every single-bit flip position
  has uniform average avalanche `≤ 21/64 < 1/2`.
- `Papers.arxiv_1605_02954.multiBitFlip_avalanche_counterexample_o`,
  `Papers.arxiv_1605_02954.multiBitFlip_uniform_avalanche_counterexample`: concrete pointwise
  and uniform-average counterexamples to the unqualified Section 5 claim that flipping more than
  one bit always yields higher avalanche.
-/

public section

namespace Papers.arxiv_1605_02954

/-! ### Part 1: Ciphertext Collisions, Keyless-Decryption Impossibility, and Perfect Secrecy -/

/-- If all even-position bits of `pt` are zero (`sEP pt = 0`), then `senderKeyValue pt = pt.toNat`.
-/
theorem senderKeyValue_eq_self_of_sEP_eq_zero {pt : BitVec 8} (h : sEP pt = 0) :
    senderKeyValue pt = pt.toNat := by
  by_cases hpt0 : pt = 0#8
  · rw [hpt0]
    decide
  · have hpt_pos : 0 < pt.toNat := Nat.pos_of_ne_zero (fun h0 ↦ hpt0 (BitVec.eq_of_toNat_eq h0))
    have hop_eq : sOP pt = pt.toNat := by
      have := sOP_add_sEP pt
      omega
    have hgt : sOP pt > sEP pt := by omega
    rw [senderKeyValue_of_gt hgt, h, kthEven_zero, kthEven_of_pos (by omega)]
    obtain ⟨m, hm⟩ := sOP_even pt
    have h3 : 2 * (pt.toNat / 2 + sOP pt) = 3 * pt.toNat := by omega
    rw [h3]
    exact Nat.gcd_mul_left_left 3 pt.toNat

/-- Every plaintext byte with `sEP pt = 0` encrypts to ciphertext `0#8`. -/
theorem encryptByte_eq_zero_of_sEP_eq_zero {pt : BitVec 8} (h : sEP pt = 0) :
    encryptByte pt = 0#8 := by
  rw [encryptByte_eq_xor, senderKeyValue_eq_self_of_sEP_eq_zero h, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.xor_self]

/-- If `sOP pt = 0` and `pt.toNat` is odd, then `senderKeyValue pt = pt.toNat`. -/
theorem senderKeyValue_eq_self_of_sOP_eq_zero_of_odd {pt : BitVec 8} (h0 : sOP pt = 0)
    (hodd : Odd pt.toNat) : senderKeyValue pt = pt.toNat := by
  obtain ⟨m, hm⟩ := hodd
  have hep_eq : sEP pt = pt.toNat := by
    have := sOP_add_sEP pt
    omega
  have hle : sOP pt ≤ sEP pt := by omega
  rw [senderKeyValue_of_le hle, h0, kthOdd_zero, kthOdd_of_pos (by omega)]
  have h3 : 2 * ((pt.toNat + 1) / 2 + sEP pt) - 1 = 3 * pt.toNat := by omega
  rw [h3]
  exact Nat.gcd_mul_left_left 3 pt.toNat

/-- Every odd plaintext byte with `sOP pt = 0` encrypts to ciphertext `0#8`. -/
theorem encryptByte_eq_zero_of_sOP_eq_zero_of_odd {pt : BitVec 8} (h0 : sOP pt = 0)
    (hodd : Odd pt.toNat) : encryptByte pt = 0#8 := by
  rw [encryptByte_eq_xor, senderKeyValue_eq_self_of_sOP_eq_zero_of_odd h0 hodd, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.xor_self]

/-- Concrete ciphertext collision: plaintext bytes `1#8` and `2#8` both encrypt to `0#8`. -/
theorem encryptByte_collision_one_two :
    encryptByte 1#8 = 0#8 ∧ encryptByte 2#8 = 0#8 := by
  refine ⟨encryptByte_eq_zero_of_sOP_eq_zero_of_odd (by decide) ⟨0, rfl⟩,
    encryptByte_eq_zero_of_sEP_eq_zero (by decide)⟩

/-- `encryptByte` is not injective on `BitVec 8`. -/
theorem not_injective_encryptByte : ¬ Function.Injective encryptByte := by
  intro hinj
  have hcol := encryptByte_collision_one_two
  have h12 : (1#8 : BitVec 8) = 2#8 := hinj (hcol.1.trans hcol.2.symm)
  exact absurd h12 (by decide)

/-- There exists no keyless decryption function inverting `encryptByte` on all bytes; transmitting
the per-byte symmetric key is strictly necessary for decryption. -/
theorem not_exists_keyless_leftInverse :
    ¬ ∃ dec : BitVec 8 → BitVec 8, Function.LeftInverse dec encryptByte := by
  rintro ⟨dec, hdec⟩
  exact not_injective_encryptByte hdec.injective

private def oddBitsPack (n : Fin 16) : BitVec 8 :=
  BitVec.ofNat 8
    ((if n.val.testBit 0 then 2 else 0) + (if n.val.testBit 1 then 8 else 0) +
     (if n.val.testBit 2 then 32 else 0) + (if n.val.testBit 3 then 128 else 0))

private def oddEvenBitsPack (n : Fin 8) : BitVec 8 :=
  BitVec.ofNat 8
    (1 + (if n.val.testBit 0 then 4 else 0) + (if n.val.testBit 1 then 16 else 0) +
     (if n.val.testBit 2 then 64 else 0))

/-- At least `24` distinct plaintext bytes collapse to ciphertext `0#8` (`16` with `sEP = 0` plus
`8` odd bytes with `sOP = 0`). -/
theorem card_zero_ciphertext_preimage_ge :
    24 ≤ (Finset.univ.filter (fun pt : BitVec 8 ↦ encryptByte pt = 0#8)).card := by
  let fA : Fin 16 ↪ BitVec 8 :=
    ⟨oddBitsPack, by
      intro a b hab
      have hlt : ∀ i j : Fin 16, oddBitsPack i = oddBitsPack j → i = j := by decide
      exact hlt a b hab⟩
  let fB : Fin 8 ↪ BitVec 8 :=
    ⟨oddEvenBitsPack, by
      intro a b hab
      have hlt : ∀ i j : Fin 8, oddEvenBitsPack i = oddEvenBitsPack j → i = j := by decide
      exact hlt a b hab⟩
  let A : Finset (BitVec 8) := Finset.univ.map fA
  let B : Finset (BitVec 8) := Finset.univ.map fB
  have hA_sub : A ⊆ Finset.univ.filter (fun pt : BitVec 8 ↦ encryptByte pt = 0#8) := by
    intro pt hpt
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ pt, ?_⟩
    rcases Finset.mem_map.mp hpt with ⟨i, _, rfl⟩
    have hep : ∀ j : Fin 16, sEP (oddBitsPack j) = 0 := by decide
    exact encryptByte_eq_zero_of_sEP_eq_zero (hep i)
  have hB_sub : B ⊆ Finset.univ.filter (fun pt : BitVec 8 ↦ encryptByte pt = 0#8) := by
    intro pt hpt
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ pt, ?_⟩
    rcases Finset.mem_map.mp hpt with ⟨i, _, rfl⟩
    have hop : ∀ j : Fin 8, sOP (oddEvenBitsPack j) = 0 := by decide
    have hodd : ∀ j : Fin 8, (oddEvenBitsPack j).toNat % 2 = 1 := by decide
    have hodd' : Odd (oddEvenBitsPack i).toNat := Nat.odd_iff.mpr (hodd i)
    exact encryptByte_eq_zero_of_sOP_eq_zero_of_odd (hop i) hodd'
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro pt hA hB
    rcases Finset.mem_map.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hB with ⟨j, _, hj⟩
    have hne : ∀ a : Fin 16, ∀ b : Fin 8, oddBitsPack a ≠ oddEvenBitsPack b := by decide
    exact hne i j hj.symm
  have hcard : (A ∪ B).card = 24 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hunion : A ∪ B ⊆ Finset.univ.filter (fun pt : BitVec 8 ↦ encryptByte pt = 0#8) :=
    Finset.union_subset hA_sub hB_sub
  calc
    24 = (A ∪ B).card := hcard.symm
    _ ≤ (Finset.univ.filter (fun pt : BitVec 8 ↦ encryptByte pt = 0#8)).card :=
      Finset.card_le_card hunion

/-- Because at least `24` distinct plaintext bytes map to `0#8`, the ciphertext image of
`encryptByte` has cardinality at most `233 < 256` (so at least `23` bytes are unreachable). -/
theorem card_image_encryptByte_le :
    (Finset.univ.image encryptByte).card ≤ 233 := by
  let Z : Finset (BitVec 8) := Finset.univ.filter (fun pt : BitVec 8 ↦ encryptByte pt = 0#8)
  let R : Finset (BitVec 8) := Finset.univ \ Z
  have hZ_card : 24 ≤ Z.card := card_zero_ciphertext_preimage_ge
  have h256 : (Finset.univ : Finset (BitVec 8)).card = 256 := by
    rw [Finset.card_univ, Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
    decide
  have hR_card : R.card = 256 - Z.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, h256]
  have himg_sub : Finset.univ.image encryptByte ⊆ insert 0#8 (R.image encryptByte) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨pt, _, rfl⟩
    by_cases hpt : pt ∈ Z
    · have h0 : encryptByte pt = 0#8 := (Finset.mem_filter.mp hpt).2
      rw [h0]
      exact Finset.mem_insert_self 0#8 _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pt, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ pt, hpt⟩, rfl⟩)
  have h1 : (Finset.univ.image encryptByte).card ≤ (insert 0#8 (R.image encryptByte)).card :=
    Finset.card_le_card himg_sub
  have h2 : (insert 0#8 (R.image encryptByte)).card ≤ (R.image encryptByte).card + 1 :=
    Finset.card_insert_le _ _
  have h3 : (R.image encryptByte).card ≤ R.card := Finset.card_image_le
  omega

/-- Ciphertext probability mass `Pr[Enc_K(m) = c]` when a reachable symmetric key `keyGen pt` is
sampled with probability weight `w pt` and its derived key value is XOR-folded onto `m`. -/
@[expose] noncomputable def keyedCiphertextProb (w : BitVec 8 → ℝ) (m c : BitVec 8) : ℝ :=
  ∑ pt : BitVec 8,
    if foldXorBlocks (toByteBlocksBE (receiverKeyValue (keyGen pt))) m = c then w pt else 0

/-- Even if the 32-bit symmetric key is sampled independently from any probability distribution
`w : BitVec 8 → ℝ` over the `256` reachable keys `keyGen pt`, the resulting key-value XOR cipher
never satisfies ciphertext indistinguishability (and hence never achieves Shannon perfect secrecy).
-/
theorem not_ciphertextIndist_reachableKeys {w : BitVec 8 → ℝ}
    (hw_nonneg : ∀ pt, 0 ≤ w pt) (hw_sum : ∑ pt : BitVec 8, w pt = 1) :
    ¬ ∀ m₀ m₁ c : BitVec 8, keyedCiphertextProb w m₀ c = keyedCiphertextProb w m₁ c := by
  intro hind
  -- Step 1: Pick a reachable key index `pt₀` with strictly positive probability `w pt₀ > 0`.
  have hex : ∃ pt₀ : BitVec 8, 0 < w pt₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ pt : BitVec 8, w pt ≤ 0 :=
      Finset.sum_nonpos (fun pt _ ↦ hall pt)
    linarith
  obtain ⟨pt₀, hpt₀⟩ := hex
  let mask₀ : BitVec 8 := BitVec.ofNat 8 (senderKeyValue pt₀)
  let m₁ : BitVec 8 := 255#8 ^^^ mask₀
  have heq : keyedCiphertextProb w 0#8 255#8 = keyedCiphertextProb w m₁ 255#8 :=
    hind 0#8 m₁ 255#8
  -- Step 2: Under `m₀ = 0#8`, ciphertext `255#8` has probability `0` since every reachable key
  -- has `senderKeyValue pt ≤ 170 < 255`.
  have hzero : keyedCiphertextProb w 0#8 255#8 = 0 := by
    unfold keyedCiphertextProb
    refine Finset.sum_eq_zero (fun pt _ ↦ ?_)
    rw [receiverKeyValue_keyGen pt,
      foldXorBlocks_toByteBlocksBE_of_lt (senderKeyValue_lt_256 pt) 0#8, BitVec.zero_xor]
    have hne : BitVec.ofNat 8 (senderKeyValue pt) ≠ 255#8 := by
      intro h255
      have hnat := congrArg BitVec.toNat h255
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (senderKeyValue_lt_256 pt)] at hnat
      have hle := senderKeyValue_le pt
      have h255_nat : (255#8 : BitVec 8).toNat = 255 := rfl
      omega
    simp [hne]
  -- Step 3: Under `m₁ = 255#8 ^^^ mask₀`, key `keyGen pt₀` maps `m₁` to `255#8`, giving mass > 0.
  have hpos : 0 < keyedCiphertextProb w m₁ 255#8 := by
    unfold keyedCiphertextProb
    have hterm_ge : w pt₀ ≤
        ∑ pt : BitVec 8,
          if foldXorBlocks (toByteBlocksBE (receiverKeyValue (keyGen pt))) m₁ = 255#8
          then w pt else 0 := by
      have hhit : foldXorBlocks (toByteBlocksBE (receiverKeyValue (keyGen pt₀))) m₁ = 255#8 := by
        rw [receiverKeyValue_keyGen pt₀,
          foldXorBlocks_toByteBlocksBE_of_lt (senderKeyValue_lt_256 pt₀) m₁]
        exact xor_cancel_right 255#8 mask₀
      have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := fun pt : BitVec 8 ↦
          if foldXorBlocks (toByteBlocksBE (receiverKeyValue (keyGen pt))) m₁ = 255#8
          then w pt else 0)
        (fun pt _ ↦ by split_ifs <;> [exact hw_nonneg pt; exact le_rfl])
        (Finset.mem_univ pt₀)
      simpa [hhit] using hsingle
    linarith
  linarith

/-- Non-vacuity witness for `not_ciphertextIndist_reachableKeys`: the uniform distribution
`w pt = 1 / 256` over all `256` reachable symmetric keys satisfies the probability hypotheses. -/
theorem uniform_reachableKeys_nonvacuity :
    let w : BitVec 8 → ℝ := fun _ ↦ (1 : ℝ) / 256
    (∀ pt : BitVec 8, 0 ≤ w pt) ∧ (∑ pt : BitVec 8, w pt) = 1 := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr BitVec.equivFin.toEquiv,
    Fintype.card_fin]
  norm_num

/-! ### Part 2: Pearson's Chi-Squared Statistic (§4, Eq. (1)) and Total Variation Bound -/

/-- Frequency count of byte `c` inside a byte stream `msg` (§4, Eq. (1)). -/
@[expose] def byteFreq (msg : List (BitVec 8)) (c : BitVec 8) : ℕ :=
  msg.count c

/-- Finset of byte classes occurring with strictly positive frequency in `src`. -/
@[expose] def srcSupport (src : List (BitVec 8)) : Finset (BitVec 8) :=
  Finset.univ.filter (fun c : BitVec 8 ↦ 0 < byteFreq src c)

/-- Degrees of freedom for Pearson's chi-squared goodness-of-fit test on `src`: one fewer than
the number of observed byte classes (§4, Tables 3–7). -/
@[expose] def degreesOfFreedom (src : List (BitVec 8)) : ℕ :=
  (srcSupport src).card - 1

/-- Pearson's chi-squared statistic `X² = ∑ (f_o - f_e)² / f_e` summed over all byte classes
present in the source file (`f_e > 0`, avoiding division by zero; §4, Eq. (1)). -/
@[expose] noncomputable def pearsonChiSquared (src ct : List (BitVec 8)) : ℝ :=
  ∑ c ∈ srcSupport src,
    ((byteFreq ct c : ℝ) - (byteFreq src c : ℝ)) ^ 2 / (byteFreq src c : ℝ)

/-- Empirical byte probability `byteFreq msg c / msg.length` for a byte stream `msg`. -/
@[expose] noncomputable def empiricalFreq (msg : List (BitVec 8)) (c : BitVec 8) : ℝ :=
  (byteFreq msg c : ℝ) / (msg.length : ℝ)

/-- Total variation distance `½ ∑_c |p_ct(c) - p_src(c)|` between the empirical byte distributions
of `src` and `ct`. -/
@[expose] noncomputable def empiricalTVDist (src ct : List (BitVec 8)) : ℝ :=
  (∑ c : BitVec 8, |empiricalFreq ct c - empiricalFreq src c|) / 2

/-- The degrees of freedom never exceed `255` (`256 - 1`; §4, Tables 3–7). -/
theorem degreesOfFreedom_le (src : List (BitVec 8)) : degreesOfFreedom src ≤ 255 := by
  have hcard : (srcSupport src).card ≤ Fintype.card (BitVec 8) := Finset.card_le_univ _
  have h256 : Fintype.card (BitVec 8) = 256 := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
    decide
  have : (srcSupport src).card ≤ 256 := by omega
  change (srcSupport src).card - 1 ≤ 255
  omega

/-- Pearson's chi-squared statistic (Eq. (1)) is always nonnegative. -/
theorem pearsonChiSquared_nonneg (src ct : List (BitVec 8)) :
    0 ≤ pearsonChiSquared src ct := by
  refine Finset.sum_nonneg (fun c _ ↦ ?_)
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Pearson's chi-squared statistic vanishes identically when `ct = src`. -/
theorem pearsonChiSquared_self (src : List (BitVec 8)) :
    pearsonChiSquared src src = 0 := by
  simp [pearsonChiSquared]

/-- Formalization note theorem for §4 (Eq. (1), Tables 5–7): no pair of source and ciphertext
files can yield a negative Pearson chi-squared value under Eq. (1), refuting the negative table
entries (`-4486`, `-542`, `-10749`, `-9917`, `-24290`). -/
theorem not_pearsonChiSquared_eq_neg {src ct : List (BitVec 8)} {x : ℝ} (hx : x < 0) :
    pearsonChiSquared src ct ≠ x :=
  ne_of_gt (lt_of_lt_of_le hx (pearsonChiSquared_nonneg src ct))

/-- Pearson's chi-squared statistic vanishes if and only if every byte present in `src` has the
same frequency in `ct`. -/
theorem pearsonChiSquared_eq_zero_iff (src ct : List (BitVec 8)) :
    pearsonChiSquared src ct = 0 ↔ ∀ c ∈ srcSupport src, byteFreq ct c = byteFreq src c := by
  unfold pearsonChiSquared
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
  constructor
  · intro h c hc
    have hterm := h c hc
    have hfe_pos : (0 : ℝ) < (byteFreq src c : ℝ) := by
      simp only [srcSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact Nat.cast_pos.mpr hc
    have hsq : ((byteFreq ct c : ℝ) - (byteFreq src c : ℝ)) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp hterm with hnum | hden
      · exact hnum
      · exact absurd hden (ne_of_gt hfe_pos)
    have hsub : (byteFreq ct c : ℝ) - (byteFreq src c : ℝ) = 0 := sq_eq_zero_iff.mp hsq
    have hcast : (byteFreq ct c : ℝ) = (byteFreq src c : ℝ) := sub_eq_zero.mp hsub
    exact Nat.cast_injective hcast
  · intro h c hc
    rw [h c hc]
    simp

/-- The sum of byte frequency counts across all 256 bytes equals the file length. -/
theorem sum_byteFreq_eq_length (msg : List (BitVec 8)) :
    ∑ c : BitVec 8, byteFreq msg c = msg.length := by
  induction msg with
  | nil => simp [byteFreq]
  | cons b bs ih =>
    simp only [byteFreq, List.count_cons, List.length_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    have h1 : (∑ c : BitVec 8, if b == c then 1 else 0) = 1 := by
      simp only [beq_iff_eq]
      rw [Finset.sum_ite_eq Finset.univ b (fun _ ↦ (1 : ℕ))]
      simp
    rw [h1]

private theorem sq_sum_le_sum_sq_div_mul_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, x i ^ 2 / y i) * (∑ i ∈ s, y i) := by
  have hnonneg :
      0 ≤ ∑ a ∈ s, ∑ b ∈ s, (x a * y b - x b * y a) ^ 2 / (y a * y b) :=
    Finset.sum_nonneg (fun a ha ↦ Finset.sum_nonneg (fun b hb ↦
      div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hy a ha)) (le_of_lt (hy b hb)))))
  have hexpand :
      (∑ a ∈ s, ∑ b ∈ s, (x a * y b - x b * y a) ^ 2 / (y a * y b)) =
        2 * ((∑ a ∈ s, x a ^ 2 / y a) * (∑ b ∈ s, y b) - (∑ a ∈ s, x a) ^ 2) := by
    have hterm : ∀ a ∈ s, ∀ b ∈ s,
        (x a * y b - x b * y a) ^ 2 / (y a * y b) =
          (x a ^ 2 / y a) * y b + y a * (x b ^ 2 / y b) - 2 * (x a * x b) := by
      intro a ha b hb
      have hya : y a ≠ 0 := ne_of_gt (hy a ha)
      have hyb : y b ≠ 0 := ne_of_gt (hy b hb)
      field_simp [hya, hyb]
      ring
    calc
      (∑ a ∈ s, ∑ b ∈ s, (x a * y b - x b * y a) ^ 2 / (y a * y b))
          = ∑ a ∈ s, ∑ b ∈ s,
              ((x a ^ 2 / y a) * y b + y a * (x b ^ 2 / y b) - 2 * (x a * x b)) :=
            Finset.sum_congr rfl (fun a ha ↦ Finset.sum_congr rfl (fun b hb ↦ hterm a ha b hb))
      _ = (∑ a ∈ s, ∑ b ∈ s, (x a ^ 2 / y a) * y b) +
          (∑ a ∈ s, ∑ b ∈ s, y a * (x b ^ 2 / y b)) -
          ∑ a ∈ s, ∑ b ∈ s, 2 * (x a * x b) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ a ∈ s, x a ^ 2 / y a) * (∑ b ∈ s, y b) +
          (∑ a ∈ s, y a) * (∑ b ∈ s, x b ^ 2 / y b) -
          2 * ((∑ a ∈ s, x a) * (∑ b ∈ s, x b)) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * ((∑ a ∈ s, x a ^ 2 / y a) * (∑ b ∈ s, y b) - (∑ a ∈ s, x a) ^ 2) := by ring
  linarith

/-- Cauchy–Schwarz / Le Cam lower bound connecting Pearson's chi-squared statistic (Eq. (1)) to
the empirical total variation distance between `src` and `ct`:
`4 * src.length * (empiricalTVDist src ct) ^ 2 ≤ pearsonChiSquared src ct`. -/
theorem four_mul_length_mul_tvDist_sq_le_pearsonChiSquared {src ct : List (BitVec 8)}
    (hsrc : src ≠ []) (hlen : src.length = ct.length)
    (hsupp : srcSupport ct ⊆ srcSupport src) :
    4 * (src.length : ℝ) * (empiricalTVDist src ct) ^ 2 ≤ pearsonChiSquared src ct := by
  have hN_pos : (0 : ℝ) < (src.length : ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hsrc)
  have hN_ne : (src.length : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hsum_y : (∑ c ∈ srcSupport src, (byteFreq src c : ℝ)) = (src.length : ℝ) := by
    have hnat : (∑ c ∈ srcSupport src, byteFreq src c) = src.length := by
      rw [← sum_byteFreq_eq_length src]
      refine Finset.sum_subset (Finset.subset_univ _) (fun c _ hc ↦ ?_)
      simp only [srcSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hc
      exact hc
    exact_mod_cast hnat
  have hsum_abs :
      (∑ c ∈ srcSupport src, |(byteFreq ct c : ℝ) - (byteFreq src c : ℝ)|) =
        2 * (src.length : ℝ) * empiricalTVDist src ct := by
    unfold empiricalTVDist
    have hrestrict :
        (∑ c : BitVec 8, |empiricalFreq ct c - empiricalFreq src c|) =
          ∑ c ∈ srcSupport src, |empiricalFreq ct c - empiricalFreq src c| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun c _ hc ↦ ?_)
      have hsrc0 : byteFreq src c = 0 := by
        simp only [srcSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Nat.le_zero] at hc
        exact hc
      have hct0 : byteFreq ct c = 0 := by
        have hc' : c ∉ srcSupport ct := fun hmem ↦ hc (hsupp hmem)
        simp only [srcSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Nat.le_zero] at hc'
        exact hc'
      simp [empiricalFreq, hsrc0, hct0]
    rw [hrestrict]
    have hterm :
        (∑ c ∈ srcSupport src, |empiricalFreq ct c - empiricalFreq src c|) =
        (∑ c ∈ srcSupport src, |(byteFreq ct c : ℝ) - (byteFreq src c : ℝ)|) /
          (src.length : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun c _ ↦ ?_)
      unfold empiricalFreq
      rw [← hlen, ← sub_div, abs_div, abs_of_pos hN_pos]
    rw [hterm]
    field_simp [hN_ne]
  have hcs := sq_sum_le_sum_sq_div_mul_sum (srcSupport src)
    (fun c ↦ |(byteFreq ct c : ℝ) - (byteFreq src c : ℝ)|)
    (fun c ↦ (byteFreq src c : ℝ))
    (fun c hc ↦ by
      simp only [srcSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact Nat.cast_pos.mpr hc)
  have hsq_abs :
      (∑ c ∈ srcSupport src,
        |(byteFreq ct c : ℝ) - (byteFreq src c : ℝ)| ^ 2 / (byteFreq src c : ℝ)) =
      pearsonChiSquared src ct := by
    unfold pearsonChiSquared
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    rw [sq_abs]
  rw [hsum_abs, hsum_y, hsq_abs] at hcs
  have hmul : (src.length : ℝ) *
      (4 * (src.length : ℝ) * (empiricalTVDist src ct) ^ 2) ≤
      (src.length : ℝ) * pearsonChiSquared src ct := by
    linarith
  exact le_of_mul_le_mul_left hmul hN_pos

/-- Concrete Pearson chi-squared computation on the Section 3 worked file `"do"` (`[100#8, 111#8]`)
versus its ciphertext `"el"` (`[101#8, 108#8]`): `X² = 2` with `1` degree of freedom. -/
theorem pearsonChiSquared_do :
    pearsonChiSquared [100#8, 111#8] [101#8, 108#8] = 2 ∧
    degreesOfFreedom [100#8, 111#8] = 1 := by
  have hsupp : srcSupport [100#8, 111#8] = {100#8, 111#8} := by
    ext c
    simp only [srcSupport, byteFreq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, List.count_pos_iff, List.mem_cons,
      List.not_mem_nil, or_false]
  have hne : (100#8 : BitVec 8) ≠ 111#8 := by decide
  constructor
  · rw [pearsonChiSquared, hsupp, Finset.sum_pair hne]
    have h1 : byteFreq [100#8, 111#8] 100#8 = 1 := by decide
    have h2 : byteFreq [100#8, 111#8] 111#8 = 1 := by decide
    have h3 : byteFreq [101#8, 108#8] 100#8 = 0 := by decide
    have h4 : byteFreq [101#8, 108#8] 111#8 = 0 := by decide
    rw [h1, h2, h3, h4]
    norm_num
  · rw [degreesOfFreedom, hsupp, Finset.card_pair hne]

/-! ### Part 3: Bit-Level Avalanche Analysis (§4 & §5) via `Mathlib.InformationTheory.Hamming` -/

/-- Bit-level Hamming distance between two 8-bit bytes, defined via Mathlib's canonical
`hammingDist` on `Fin 8 → Bool`. -/
@[expose] def byteHammingDist (x y : BitVec 8) : ℕ :=
  hammingDist (fun i : Fin 8 ↦ x.getLsbD i.val) (fun i : Fin 8 ↦ y.getLsbD i.val)

/-- Flip the bit at position `b : Fin 8` (`0` = LSB, `7` = MSB) of byte `pt`. -/
@[expose] def flipBit (b : Fin 8) (pt : BitVec 8) : BitVec 8 :=
  pt ^^^ (1#8 <<< b.val)

/-- Number of ciphertext bits changed when bit `b` of plaintext byte `pt` is flipped (§4). -/
@[expose] def byteAvalancheBits (b : Fin 8) (pt : BitVec 8) : ℕ :=
  byteHammingDist (encryptByte pt) (encryptByte (flipBit b pt))

/-- Total ciphertext bit changes across a byte stream when bit `b` of every byte is flipped. -/
@[expose] def streamAvalancheBits (b : Fin 8) (msg : List (BitVec 8)) : ℕ :=
  (msg.map (byteAvalancheBits b)).sum

/-- File-level avalanche fraction (ratio of flipped ciphertext bits to total bits `8 * msg.length`;
multiplying by `100` yields the avalanche percentage of §4). -/
@[expose] noncomputable def streamAvalancheRate (b : Fin 8) (msg : List (BitVec 8)) : ℝ :=
  (streamAvalancheBits b msg : ℝ) / (8 * msg.length : ℝ)

/-- Total changed ciphertext bits summed over all 256 plaintext bytes when flipping bit `b`. -/
@[expose] def uniformAvalancheSum (b : Fin 8) : ℕ :=
  ∑ pt : BitVec 8, byteAvalancheBits b pt

/-- Uniform average avalanche fraction across all 256 plaintext bytes (`256 * 8 = 2048` total
bits). -/
@[expose] noncomputable def uniformAvalancheRate (b : Fin 8) : ℝ :=
  (uniformAvalancheSum b : ℝ) / 2048

/-- Every pair of 8-bit bytes differs in at most `8` bit positions. -/
theorem byteHammingDist_le_eight (x y : BitVec 8) : byteHammingDist x y ≤ 8 := by
  simpa [byteHammingDist] using
    hammingDist_le_card_fintype (x := fun i : Fin 8 ↦ x.getLsbD i.val)
      (y := fun i : Fin 8 ↦ y.getLsbD i.val)

/-- Single-byte avalanche count is at most `8`. -/
theorem byteAvalancheBits_le_eight (b : Fin 8) (pt : BitVec 8) : byteAvalancheBits b pt ≤ 8 :=
  byteHammingDist_le_eight _ _

/-- File-level avalanche rate is always nonnegative. -/
theorem streamAvalancheRate_nonneg (b : Fin 8) (msg : List (BitVec 8)) :
    0 ≤ streamAvalancheRate b msg :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- File-level avalanche rate never exceeds `1` (`100%`). -/
theorem streamAvalancheRate_le_one (b : Fin 8) (msg : List (BitVec 8)) :
    streamAvalancheRate b msg ≤ 1 := by
  have hbound : streamAvalancheBits b msg ≤ 8 * msg.length := by
    induction msg with
    | nil => simp [streamAvalancheBits]
    | cons x xs ih =>
      have hsum : streamAvalancheBits b (x :: xs) =
          byteAvalancheBits b x + streamAvalancheBits b xs := rfl
      have hlen' : (x :: xs).length = xs.length + 1 := rfl
      have hx := byteAvalancheBits_le_eight b x
      rw [hsum, hlen']
      omega
  unfold streamAvalancheRate
  by_cases hlen : msg.length = 0
  · simp [hlen]
  · have hpos : (0 : ℝ) < (8 * msg.length : ℝ) := by
      have : 0 < msg.length := Nat.pos_of_ne_zero hlen
      positivity
    rw [div_le_one hpos]
    exact_mod_cast hbound

private def fastEnc (pt : BitVec 8) : BitVec 8 :=
  pt ^^^ BitVec.ofNat 8 (senderKeyValue pt)

private theorem encryptByte_eq_fastEnc (pt : BitVec 8) : encryptByte pt = fastEnc pt :=
  encryptByte_eq_xor pt

private def quartersEquivBitVec8 : Fin 4 × Fin 64 ≃ BitVec 8 where
  toFun qr := BitVec.ofNat 8 (64 * qr.1.val + qr.2.val)
  invFun x :=
    (⟨x.toNat / 64, by have := x.isLt; omega⟩,
     ⟨x.toNat % 64, Nat.mod_lt _ (by decide)⟩)
  left_inv := by
    rintro ⟨q, r⟩
    ext
    · simp only [BitVec.toNat_ofNat]
      have hlt : 64 * q.val + r.val < 256 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · simp only [BitVec.toNat_ofNat]
      have hlt : 64 * q.val + r.val < 256 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  right_inv x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have hlt : x.toNat < 256 := x.isLt
    have hdiv : 64 * (x.toNat / 64) + x.toNat % 64 = x.toNat := Nat.div_add_mod x.toNat 64
    rw [hdiv, Nat.mod_eq_of_lt hlt]

private theorem sum_bitVec8_eq_quarters (f : BitVec 8 → ℕ) :
    (∑ pt : BitVec 8, f pt) =
      (∑ r : Fin 64, f (BitVec.ofNat 8 r.val)) +
      (∑ r : Fin 64, f (BitVec.ofNat 8 (64 + r.val))) +
      (∑ r : Fin 64, f (BitVec.ofNat 8 (128 + r.val))) +
      (∑ r : Fin 64, f (BitVec.ofNat 8 (192 + r.val))) := by
  rw [← Fintype.sum_equiv quartersEquivBitVec8 (fun qr ↦ f (quartersEquivBitVec8 qr)) f
    (fun _ ↦ rfl), Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [quartersEquivBitVec8]

private def quarterAvalancheSum (b : Fin 8) (q : Fin 4) : ℕ :=
  ∑ r : Fin 64, byteHammingDist (fastEnc (BitVec.ofNat 8 (64 * q.val + r.val)))
    (fastEnc (flipBit b (BitVec.ofNat 8 (64 * q.val + r.val))))

private theorem uniformAvalancheSum_eq_quarters (b : Fin 8) :
    uniformAvalancheSum b =
      quarterAvalancheSum b 0 + quarterAvalancheSum b 1 +
      quarterAvalancheSum b 2 + quarterAvalancheSum b 3 := by
  have hfun : (fun pt : BitVec 8 ↦ byteAvalancheBits b pt) =
      fun pt : BitVec 8 ↦ byteHammingDist (fastEnc pt) (fastEnc (flipBit b pt)) := by
    funext pt
    simp only [byteAvalancheBits, encryptByte_eq_fastEnc]
  rw [uniformAvalancheSum, hfun, sum_bitVec8_eq_quarters]
  simp only [quarterAvalancheSum, Fin.val_zero, Fin.val_one, Fin.val_two,
    mul_zero, zero_add, mul_one]
  rfl

private theorem uniformAvalancheSum_of_quarters {b : Fin 8} {n0 n1 n2 n3 : ℕ}
    (h0 : quarterAvalancheSum b 0 = n0) (h1 : quarterAvalancheSum b 1 = n1)
    (h2 : quarterAvalancheSum b 2 = n2) (h3 : quarterAvalancheSum b 3 = n3) :
    uniformAvalancheSum b = n0 + n1 + n2 + n3 := by
  rw [uniformAvalancheSum_eq_quarters, h0, h1, h2, h3]

/-- Exact uniform avalanche total for flipping bit `2` (`1 <<< 2 = 4`, the 3rd bit from LSB in
1-based indexing): `292` changed bits out of `2048` (`73 / 512 ≈ 14.26%`). -/
theorem uniformAvalancheSum_bit2 : uniformAvalancheSum 2 = 292 :=
  uniformAvalancheSum_of_quarters (n0 := 78) (n1 := 62) (n2 := 84) (n3 := 68)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact uniform avalanche total for flipping bit `3` (`1 <<< 3 = 8`, bit position `3` in 0-based
indexing): `348` changed bits out of `2048` (`87 / 512 ≈ 16.99%`). -/
theorem uniformAvalancheSum_bit3 : uniformAvalancheSum 3 = 348 :=
  uniformAvalancheSum_of_quarters (n0 := 94) (n1 := 102) (n2 := 64) (n3 := 88)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact uniform avalanche total for flipping bit `7` (MSB): `672` changed bits out of `2048`
(`21 / 64 = 32.8125%`), the maximum over all eight single-bit flip positions. -/
theorem uniformAvalancheSum_bit7 : uniformAvalancheSum 7 = 672 :=
  uniformAvalancheSum_of_quarters (n0 := 113) (n1 := 223) (n2 := 113) (n3 := 223)
    (by decide) (by decide) (by decide) (by decide)

/-- Across all 8 single-bit flip positions `b : Fin 8`, the uniform avalanche total over all 256
bytes is at most `672` out of `2048` bits (`32.8125%`). -/
theorem uniformAvalancheSum_le_672 (b : Fin 8) : uniformAvalancheSum b ≤ 672 := by
  fin_cases b
  · rw [uniformAvalancheSum_of_quarters (n0 := 134) (n1 := 106) (n2 := 168) (n3 := 156)
      (by decide) (by decide) (by decide) (by decide)]
    omega
  · rw [uniformAvalancheSum_of_quarters (n0 := 70) (n1 := 86) (n2 := 72) (n3 := 92)
      (by decide) (by decide) (by decide) (by decide)]
    omega
  · change uniformAvalancheSum 2 ≤ 672; rw [uniformAvalancheSum_bit2]; omega
  · change uniformAvalancheSum 3 ≤ 672; rw [uniformAvalancheSum_bit3]; omega
  · rw [uniformAvalancheSum_of_quarters (n0 := 114) (n1 := 82) (n2 := 100) (n3 := 96)
      (by decide) (by decide) (by decide) (by decide)]
    omega
  · rw [uniformAvalancheSum_of_quarters (n0 := 154) (n1 := 106) (n2 := 68) (n3 := 96)
      (by decide) (by decide) (by decide) (by decide)]
    omega
  · rw [uniformAvalancheSum_of_quarters (n0 := 158) (n1 := 158) (n2 := 98) (n3 := 98)
      (by decide) (by decide) (by decide) (by decide)]
    omega
  · change uniformAvalancheSum 7 ≤ 672; rw [uniformAvalancheSum_bit7]

/-- For every single-bit flip position `b : Fin 8`, the uniform average avalanche rate is at most
`21 / 64 = 32.8125%`, strictly below the ideal `50%` strict avalanche benchmark (§4). -/
theorem uniformAvalancheRate_lt_half (b : Fin 8) : uniformAvalancheRate b < 1 / 2 := by
  unfold uniformAvalancheRate
  have hle : (uniformAvalancheSum b : ℝ) ≤ 672 := by exact_mod_cast uniformAvalancheSum_le_672 b
  linarith

/-- Pointwise counterexample to Section 5 ("The avalanche percentage will be higher if
more than one bit is flipped"): on the paper's worked character `'o'` (`111#8`), flipping 2 bits
(bits `3` and `1`) changes `1` ciphertext bit, whereas flipping `1` bit (bit `3`) changes `2`
ciphertext bits. -/
theorem multiBitFlip_avalanche_counterexample_o :
    byteHammingDist (encryptByte 111#8) (encryptByte (flipBit 1 (flipBit 3 111#8))) = 1 ∧
    byteAvalancheBits 3 111#8 = 2 ∧
    byteHammingDist (encryptByte 111#8) (encryptByte (flipBit 1 (flipBit 3 111#8))) <
      byteAvalancheBits 3 111#8 := by
  have h1 : byteHammingDist (encryptByte 111#8)
      (encryptByte (flipBit 1 (flipBit 3 111#8))) = 1 := by
    rw [encryptByte_eq_fastEnc, encryptByte_eq_fastEnc]
    decide
  have h2 : byteAvalancheBits 3 111#8 = 2 := by
    rw [byteAvalancheBits, encryptByte_eq_fastEnc, encryptByte_eq_fastEnc]
    decide
  exact ⟨h1, h2, by omega⟩

private def quarterTwoBitAvalancheSum (b₁ b₂ : Fin 8) (q : Fin 4) : ℕ :=
  ∑ r : Fin 64, byteHammingDist (fastEnc (BitVec.ofNat 8 (64 * q.val + r.val)))
    (fastEnc (flipBit b₁ (flipBit b₂ (BitVec.ofNat 8 (64 * q.val + r.val)))))

/-- Uniform-average counterexample to Section 5: flipping the 2-bit pair `(1, 7)`
changes `644` bits across all 256 bytes (`31.45%`), strictly fewer than the `672` bits (`32.81%`)
changed by flipping bit `7` alone. -/
theorem multiBitFlip_uniform_avalanche_counterexample :
    (∑ pt : BitVec 8,
      byteHammingDist (encryptByte pt) (encryptByte (flipBit 1 (flipBit 7 pt)))) = 644 ∧
    (∑ pt : BitVec 8,
      byteHammingDist (encryptByte pt) (encryptByte (flipBit 1 (flipBit 7 pt)))) <
        uniformAvalancheSum 7 := by
  have hsum : (∑ pt : BitVec 8,
      byteHammingDist (encryptByte pt) (encryptByte (flipBit 1 (flipBit 7 pt)))) = 644 := by
    have hfun : (fun pt : BitVec 8 ↦
        byteHammingDist (encryptByte pt) (encryptByte (flipBit 1 (flipBit 7 pt)))) =
        fun pt : BitVec 8 ↦
          byteHammingDist (fastEnc pt) (fastEnc (flipBit 1 (flipBit 7 pt))) := by
      funext pt
      rw [encryptByte_eq_fastEnc, encryptByte_eq_fastEnc]
    rw [hfun, sum_bitVec8_eq_quarters]
    have h0 : quarterTwoBitAvalancheSum 1 7 0 = 133 := by decide
    have h1 : quarterTwoBitAvalancheSum 1 7 1 = 189 := by decide
    have h2 : quarterTwoBitAvalancheSum 1 7 2 = 133 := by decide
    have h3 : quarterTwoBitAvalancheSum 1 7 3 = 189 := by decide
    change quarterTwoBitAvalancheSum 1 7 0 + quarterTwoBitAvalancheSum 1 7 1 +
      quarterTwoBitAvalancheSum 1 7 2 + quarterTwoBitAvalancheSum 1 7 3 = 644
    rw [h0, h1, h2, h3]
  refine ⟨hsum, ?_⟩
  rw [hsum, uniformAvalancheSum_bit7]
  omega

end Papers.arxiv_1605_02954
