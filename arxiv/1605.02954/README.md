# Lean 4 Formalization of *Proposing A Ciphering Protocol* (`arXiv:1605.02954v1`)

This directory contains a complete Lean 4 (`v4.36.0`) formalization of the bit-level symmetric-key
ciphering protocol, worked examples, statistical analysis metrics, and cryptographic properties in
Sarbajit Manna and Saurabh Dutta, *Proposing A Ciphering Protocol* (`arXiv:1605.02954v1`). Every
definition and theorem is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Proposing A Ciphering Protocol*
- **Author(s)**: Sarbajit Manna, Saurabh Dutta
- **Copyright**: Copyright © 2016 Sarbajit Manna, Saurabh Dutta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1605.02954v1 (`arXiv:1605.02954v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Library Reuse

All declarations live inside `namespace Papers.arxiv_1605_02954` and are built on canonical
upstream carriers from `Mathlib` and `CslibFrontier`:

- **`Mathlib.Data.BitVec` & `Mathlib.Data.LawfulXor.Equiv`**: 8-bit and 32-bit vectors (`BitVec 8`,
  `BitVec 32`), `BitVec.equivFin`, and `LawfulXor` / `Equiv.xor` for XOR involution and reversible
  byte permutations.
- **`CslibFrontier.Crypto.Primitives.ByteString`**: 4-byte (`32`-bit) big-endian key serialization
  (`Cslib.Crypto.FixedBytes 4`, `Cslib.Crypto.natToFixedBytesBE`) and 8-bit block bit-length
  properties (`Cslib.Crypto.bytesToBitsBE`, `Cslib.Crypto.length_bytesToBitsBE`).
- **`Mathlib.InformationTheory.Hamming`**: canonical bit-level Hamming distance (`hammingDist`) for
  the avalanche analysis in Sections 4 and 5.
- **`Mathlib.Basic.Real.Basic` & `Mathlib.Data.FinEnum`**: real-valued statistical analysis for
  Pearson's chi-squared statistic (Eq. (1)), empirical total variation distance, and ciphertext
  indistinguishability over finite distributions on `BitVec 8`.

Empirical timing benchmarks and C-implementation runtime plots on local sample files (Tables 3–7
and Figures 1–5) are empirical measurements rather than mathematical theorems; the formalization
captures all mathematical definitions, algorithmic correctness properties, Eq. (1), the avalanche
metrics, and the worked examples of Tables 1 and 2.

## Modules

- [`Papers/arxiv_1605_02954.lean`](Papers/arxiv_1605_02954/): root module re-exporting all three
  submodules.
- [`Papers/arxiv_1605_02954/Defs.lean`](Papers/arxiv_1605_02954/Defs.lean): bit-position weight sums (`sOP`, `sEP`), the
  32-bit five-block `SymmetricKey` structure (`equivBitVec32`, `toFixedBytes`), `keyGen`,
  `recoverPlaintextFromKey`, `kthEven`/`kthOdd`, `senderKeyValue`/`receiverKeyValue`, big-endian
  8-bit zero-padded block decomposition (`toByteBlocksBE`), iterative XOR folding
  (`foldXorBlocks`), byte/stream encryption and decryption, and Section 5 generalizations
  (`generalizedEncryptByte`, `generalizedDecryptByte`, `lcmEncryptByte`, `lcmDecryptByte`).
- [`Papers/arxiv_1605_02954/Correctness.lean`](Papers/arxiv_1605_02954/Correctness.lean): sender–receiver key-value
  agreement, `k = 0` boundary invariance, parity dichotomy, the `≤ 170` upper bound (single-block
  collapse), multi-block XOR involution, byte/stream decryption correctness and length
  preservation, generalized reversible-operation and LCM correctness, and step-by-step verification
  of all worked examples in Sections 2 and 3 (Tables 1 and 2).
- [`Papers/arxiv_1605_02954/Analysis.lean`](Papers/arxiv_1605_02954/Analysis.lean): 24-byte zero-ciphertext collision
  analysis, non-injectivity, image bound (`≤ 233`), keyless-decryption impossibility, impossibility
  of ciphertext indistinguishability under any probability distribution over reachable keys,
  Pearson's chi-squared nonnegativity, zero characterization, and total-variation lower bound, and
  exact bit-level avalanche analysis with counterexamples to the unqualified multi-bit avalanche
  statement in Section 5.

## Formalized Results

| Source section | Main Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §2.1.2 | `sOP_eq_and_mask`, `sEP_eq_and_mask`, `sOP_le`, `sEP_le`, `sOP_add_sEP`, `SymmetricKey.equivBitVec32`, `SymmetricKey.toFixedBytes_injective` | Odd/even bit-weight sums (`≤ 170` and `≤ 85`), additive decomposition `S_OP + S_EP = PT`, and 32-bit five-block key representation |
| §2.1.2, §2.2.2, Table 2 | `keyGen_block4_add_block5`, `recoverPlaintextFromKey_keyGen`, `keyGen_injective` | Exact plaintext recovery directly from the 32-bit key blocks alone |
| §2.1.3, §2.2.2 | `receiverKeyValue_keyGen`, `senderKeyValue_eq_formula`, `senderKeyValue_even_of_gt`, `senderKeyValue_odd_of_le`, `senderKeyValue_le` | Sender–receiver GCD key-value agreement, `k = 0` invariance, parity dichotomy, and algebraic bound `KV ≤ 170 < 256` |
| §2.1.4–§2.2.3 | `ofByteBlocksBE_toByteBlocksBE`, `length_bytesToBitsBE_toByteBlocksBE`, `foldXorBlocks_involutive`, `decryptByte_encryptByte`, `decryptStream_encryptStream`, `length_encryptStream`, `length_decryptStream` | Multi-block 8-bit zero-padding, XOR-fold involution, lossless byte/stream round-trip decryption, and exact file-size preservation |
| §2, §3, Tables 1–2 | `example_section2_preliminaries`, `example_char_d`, `example_char_o`, `example_stream_do`, `table2_second_char_discrepancy` | Step-by-step verification of `'d'`, `'o'`, and `"do" → "el" → "do"` |
| §4, Eq. (1) | `degreesOfFreedom_le`, `pearsonChiSquared_nonneg`, `not_pearsonChiSquared_eq_neg`, `pearsonChiSquared_eq_zero_iff`, `four_mul_length_mul_tvDist_sq_le_pearsonChiSquared`, `pearsonChiSquared_do` | Nonnegativity & zero characterization of Eq. (1) (`df ≤ 255`) and TV lower bound `4·N·TV² ≤ X²` |
| §4–§5 (Avalanche) | `streamAvalancheRate_nonneg`, `streamAvalancheRate_le_one`, `uniformAvalancheSum_bit2`, `uniformAvalancheSum_bit3`, `uniformAvalancheRate_lt_half`, `multiBitFlip_avalanche_counterexample_o`, `multiBitFlip_uniform_avalanche_counterexample` | Exact uniform avalanche totals (`292/2048` at bit 2, `348/2048` at bit 3, max `672/2048 = 21/64 < 1/2`) and multi-bit flip counterexamples |
| Abstract, §1, §5 (Security & Generalizations) | `card_zero_ciphertext_preimage_ge`, `card_image_encryptByte_le`, `not_injective_encryptByte`, `not_exists_keyless_leftInverse`, `not_ciphertextIndist_reachableKeys`, `uniform_reachableKeys_nonvacuity`, `generalizedDecryptByte_encryptByte`, `lcmDecryptByte_encryptByte`, `example_lcm_char_d` | 24-byte collapse to ciphertext `0` (`image ≤ 233`), impossibility of keyless decryption and ciphertext indistinguishability on reachable keys, and round-trip correctness for arbitrary reversible byte operations and `Nat.lcm` |

## Formalization Notes

1. **Zero-index boundary convention in §2.1.3 (`arXiv:1605.02954v1`)**: When a plaintext byte has
   `S_OP = 0` or `S_EP = 0` (`31` of the `256` byte values), §2.1.3 asks for the `0`-th even or odd
   term starting from `PT`. Both natural conventions—the `0`-step convention returning `PT`
   (`kthEven`/`kthOdd`) and the unguarded arithmetic formula (`kthEvenFormula`/`kthOddFormula`)—
   yield the exact same GCD key value on all `256` bytes, as proved in
   `Papers.arxiv_1605_02954.senderKeyValue_eq_formula`.
2. **Table 2 printed decimal/character mismatch (§3, Table 2, `arXiv:1605.02954v1`)**: In Table 2
   (Decryption Process, column 3), the binary XOR `00000011 ⊕ 01101100 = 01101111` correctly recovers
   `'o'` (`111₁₀`), consistent with Table 1 and the prose in §3, whereas the printed decimal and
   character entries immediately following it read `108₁₀` and `e (ASCII : 108)`. This discrepancy
   is witnessed by `Papers.arxiv_1605_02954.table2_second_char_discrepancy`. (Table 1 also omits
   the leading `01` bits of `01100101₂ = 101₁₀` and `01101100₂ = 108₁₀` in the binary displays for
   `'e'` and `'l'` while printing the correct decimal values and characters.)
3. **Negative Pearson chi-squared values in Tables 5–7 (§4, Eq. (1), `arXiv:1605.02954v1`)**:
   Tables 5, 6, and 7 report negative chi-squared values (`-4486`, `-542`, `-10749`, `-9917`, and
   `-24290`). Under Eq. (1) (`X² = ∑ (f_o - f_e)² / f_e`), every summand has a squared numerator
   and strictly positive denominator on observed byte classes, so `0 ≤ pearsonChiSquared src ct`
   always holds (`Papers.arxiv_1605_02954.pearsonChiSquared_nonneg`,
   `Papers.arxiv_1605_02954.not_pearsonChiSquared_eq_neg`), indicating arithmetic overflow in the C
   implementation used to tabulate those entries.
4. **Multi-bit avalanche statement in §5 (`arXiv:1605.02954v1`)**: Section 5 states without
   qualification that *"The avalanche percentage will be higher if more than one bit is flipped."*
   This does not hold universally either pointwise or in uniform average: on the worked byte `'o'`
   (`111`), flipping bits `3` and `1` changes `1` ciphertext bit whereas flipping bit `3` alone
   changes `2` bits (`Papers.arxiv_1605_02954.multiBitFlip_avalanche_counterexample_o`); averaged
   uniformly over all `256` bytes, flipping bits `1` and `7` changes `644 / 2048` bits (`31.45%`),
   strictly below the `672 / 2048` bits (`32.81%`) changed by flipping bit `7` alone
   (`Papers.arxiv_1605_02954.multiBitFlip_uniform_avalanche_counterexample`).
5. **Security properties of the protocol (Abstract, §1, §5, `arXiv:1605.02954v1`)**:
   Although the protocol achieves lossless encryption and decryption (`decryptStream_encryptStream`)
   with exact file-size preservation (`length_encryptStream`), three formal structural properties
   limit its cryptographic security: (i) the 32-bit symmetric key uniquely determines the plaintext
   byte via `block1 + block2` (`Papers.arxiv_1605_02954.recoverPlaintextFromKey_keyGen`), so
   transmitting the key alongside the ciphertext reveals the plaintext directly; (ii) the
   byte-level encryption map `encryptByte` is deterministic and non-injective, mapping at least
   `24` distinct plaintext bytes to `0#8`
   (`Papers.arxiv_1605_02954.card_zero_ciphertext_preimage_ge`,
   `Papers.arxiv_1605_02954.card_image_encryptByte_le`,
   `Papers.arxiv_1605_02954.not_exists_keyless_leftInverse`); and (iii) even when keys are
   sampled randomly from any probability distribution supported on the `256` reachable keys
   `keyGen pt`, the resulting key-value XOR cipher never satisfies ciphertext indistinguishability
   (and hence fails Shannon perfect secrecy;
   `Papers.arxiv_1605_02954.not_ciphertextIndist_reachableKeys`, with uniform non-vacuity witness
   `Papers.arxiv_1605_02954.uniform_reachableKeys_nonvacuity`), because every reachable key value
   satisfies `senderKeyValue pt ≤ 170 < 255` (`Papers.arxiv_1605_02954.senderKeyValue_le`).
