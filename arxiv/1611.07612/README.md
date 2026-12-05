# Faster Population Counts Using AVX2 Instructions (`arXiv:1611.07612`)

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, bit-level algorithm specifications, circuit lower bounds, overflow bounds, and correctness proofs from:

> Wojciech Muła, Nathan Kurz, and Daniel Lemire, *"Faster Population Counts Using AVX2 Instructions"*, `arXiv:1611.07612` (published in *The Computer Journal*, 2018, DOI: `10.1093/comjnl/bxx046`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `admit`s, zero `native_decide`/`bv_decide`, and zero custom axioms.

## Source & Attribution

- **Title**: *Faster Population Counts Using AVX2 Instructions*
- **Author(s)**: Wojciech Muła, Nathan Kurz, Daniel Lemire
- **Copyright**: Copyright © 2016 Wojciech Muła, Nathan Kurz, Daniel Lemire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1611.07612 (`arXiv:1611.07612v8`, source revision dated 2017-10-12); DOI: https://doi.org/10.1093/comjnl/bxx046
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

Every formal statement is built directly on canonical upstream carriers rather than bespoke proxies:

- Fixed-width machine words and bit-level arithmetic: `BitVec w` (`Init` and `Mathlib.Data.BitVec`).
- Bitstrings, Hamming weight, and finite set support: `Cslib.BitString.equivBitVec`, `Cslib.BitString.weight`, and `Cslib.BitString.natSupport` (`CslibFrontier.Foundations.Data.BitString.{BitVec,Weight,Support.Weight}`).
- Straight-line Boolean circuits and majority/CSA bit arithmetic: `Cslib.Circuits.Circuit`, `Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`, `Cslib.Circuits.Circuit.Computes`, `Cslib.Circuits.Circuit.depth` (`Cslib.Computability.Circuit.{Signature,Basic,Depth}`), and `Cslib.Circuits.Boolean.maj3` / `toNat_xor_add_two_mul_toNat_maj3` (`CslibFrontier.Computability.Circuit.Boolean.CarrySave`).
- Jaccard similarity on finite sets: `Cslib.Probability.jaccard` (`CslibFrontier.Probability.LocalitySensitiveHash.MinHash`).

## Modules

All declarations live in `namespace Papers.arxiv_1611_07612` and are re-exported by `Papers/arxiv_1611_07612.lean`:

| Module | Scope |
| --- | --- |
| `Papers/arxiv_1611_07612/Defs.lean` | Population count (`popcount`), word/multi-word bitsets (`wordSupport`, `bitsetSupport`, `bitsetPopcount`, `wordCountForUniverse`), bitwise AND/OR correspondence with intersection/union, lane-decomposition lemmas, and Section 1 examples. |
| `Papers/arxiv_1611_07612/ScalarAlgorithms.lean` | General SWAR lane-arithmetic library and all Section 2 scalar algorithms: bit-by-bit loop, 4-bit and 64-bit trees of adders (`Fig. 1–2`), Wilkes–Wheeler–Gill (`Fig. 3`), Wegner (`Fig. 4`), tabulation (`main.tex:325-330`), and Lauradoux's 12-word algorithm (`Fig. 5`, with counterexample and masked repair). |
| `Papers/arxiv_1611_07612/CircuitOptimality.lean` | Single-bit CSA (`Table 1`), explicit 5-gate depth-3 circuit `csaCircuit` over `Cslib.Circuits.fullSignature 2 Bool`, and unconditional Knuth Vol. 4A §7.1.2 lower bounds (`≥ 5` gates and depth `≥ 3`, `main.tex:389`). |
| `Papers/arxiv_1611_07612/CarrySaveAdder.lean` | General `w`-bit bitwise parallel CSA (`Fig. 6`, `Fig. 11`), 4-word (`Fig. 7`), 8-word, general $2^n$-word Harley–Seal CSA trees with exact $2^n - 1$ call count (`main.tex:536-537`), 16-word 64-bit scalar Harley–Seal (`Fig. 8`), and Appendix A AVX-512 `vpternlog` universality and 2-instruction CSA (`Fig. 14`). |
| `Papers/arxiv_1611_07612/SimdAlgorithms.lean` | Exact bit-level 128-bit SSE2/SSSE3 (`Table 2`) and 256-bit AVX2 intrinsics (including true two-lane `vpshufb`), SSE Muła (`Fig. 9`) and AVX2 Muła (`Fig. 10`) with sharp 31-call overflow bounds, AVX2 CSA (`Fig. 11`), 16-vector AVX2 Harley–Seal (`Fig. 12`), and Section 4 Jaccard similarity (`Fig. 13`) connected to `Cslib.Probability.jaccard`. |

## Claim-by-Claim Index

| Source location (`main.tex`) | Informal claim / algorithm | Lean declaration (`Papers.arxiv_1611_07612.*`) |
| --- | --- | --- |
| §1 (`138–161`) | Bitset representation (`⌈n/64⌉` words), AND/OR as $\cap$/$\cup$, intro examples | `wordCountForUniverse`, `card_wordSupport`, `wordSupport_and`, `wordSupport_or`, `card_bitsetSupport`, `bitsetSupport_zipWith_and`, `bitsetSupport_zipWith_or`, `exists_bitset_of_subset_range`, `wordSupport_0xAA`, `popcount_intro_examples`, `intro_intersection_example` |
| §2 (`198`) | Bit-by-bit loop | `naiveBitLoop64_eq_popcount` |
| §2, Fig. 1 (`201–232`) | 4-bit tree of adders | `treeOfAdders4_eq_popcount` |
| §2, Fig. 2 (`236–258`) | 64-bit naive tree of adders | `naiveTreeOfAdders64_eq_popcount` |
| §2, Fig. 3 (`261–294`) | Wilkes–Wheeler–Gill 64-bit algorithm and 3-step proof | `wwg_two_bit_cases`, `wwg64_step1_eq`, `mul_0x0101010101010101_shr56`, `wwg64_eq_popcount` |
| §2, Fig. 4 (`297–322`) | Wegner `x &= x - 1` algorithm and complement optimization | `popcount_and_sub_one_add_one`, `wegner_eq_popcount`, `wegner_complement_eq_popcount` |
| §2 (`325–330`) | `k`-bit tabulation and lookup/memory tradeoff | `tabulatedPopcount_eq_popcount`, `tabulation_doubling_tradeoff` |
| §2, Fig. 5 (`333–379`) | Lauradoux 12-word algorithm (unmasked counterexample + masked repair) | `lauradouxTripleStep_byte`, `lauradoux12Raw_exact`, `lauradoux12Raw_counterexample`, `lauradoux12_eq_popcount` |
| §2, Table 1 (`382–437`) | 1-bit CSA specification ($2h + l = a + b + c$) and majority equivalence | `csaBitHigh_eq_maj3`, `csaBit_spec`, `table1_verification` |
| §2 (`384–389`) | 5-gate, depth-3 CSA circuit and Knuth Vol. 4A §7.1.2 optimality bounds | `csaCircuit_size`, `csaCircuit_depth`, `csaCircuit_computes`, `csa_circuit_size_ge_five`, `csa_circuit_depth_ge_three` |
| §2, Fig. 6 (`385–405`) | Bitwise parallel `w`-bit CSA (whole-word & slice-wise invariants) | `csa_getLsbD`, `csa_extractLsb'_popcount`, `csa_popcount` |
| §2, Fig. 7 (`440–519`) | 4-word Harley–Seal aggregation | `harleySeal4Step_popcount` |
| §2 (`521–537`) | 8-word Harley–Seal and general $2^n$-word CSA tree ($2^n - 1$ CSA calls) | `harleySealTree_csaCalls`, `harleySealTree_extractLsb'_popcount`, `harleySealTree_popcount`, `harleySeal8_eq_popcount` |
| §2, Fig. 8 (`539–578`) | 16-word 64-bit scalar Harley–Seal (modular & overflow-free) | `harleySeal16Block_eq_tree`, `harleySeal16Block_extractLsb'_popcount`, `harleySeal16_mod`, `harleySeal16_eq_popcount` |
| §2.1, Table 2 (`584–665`) | SSE2/SSSE3 intrinsics and `pshufb` examples | `pshufb_prose_examples`, `byte128_srli16_and_0x0f` |
| §2.1, Fig. 9 (`601–632`) | SSE Muła byte-wise count, 31-call bound, and sharpness at 32 calls | `nibblePopcountTable_spec`, `sseMulaCountBytes_byte`, `sseMulaBatch_eq_popcount`, `sseMulaBatch_overflow_at_32` |
| §3, Fig. 10 (`667–705`) | AVX2 Muła (two-lane `vpshufb`, 64-bit lanes, 16/31-call bound, sharpness) | `byte256_srli32_and_0x0f`, `avx2MulaCountBytes_byte`, `avx2MulaCount_lane64`, `avx2MulaCount_sum_lanes`, `avx2MulaBatch_eq_popcount`, `avx2MulaBatch_overflow_at_32` |
| §3, Fig. 11–12 (`707–787`) | AVX2 CSA and 16-vector AVX2 Harley–Seal (modular & overflow-free) | `avx2CSA_eq_csa`, `avx2HarleySeal_mod`, `avx2HarleySeal_eq_popcount` |
| §4, Fig. 13 (`790–823`) | Jaccard similarity via `popcnt` and AVX2 Harley–Seal + non-vacuity witness | `popcntJaccardIndex_eq_jaccard`, `avx2HarleySealJaccardIndex_eq_jaccard`, `avx2HarleySealJaccardIndex_nonvacuity` |
| App. A, Fig. 14 (`949–984`) | AVX-512 `vpternlog` universality, immediates `0x96`/`0xe8`, 2-instruction CSA, and 512-bit Harley–Seal | `vpternlog_universal`, `vpternlog_0x96_eq_csaLow`, `vpternlog_0xe8_eq_csaHigh`, `avx512CSA_eq_csa`, `avx512CSA_popcount`, `avx512HarleySeal_eq_popcount` |

## Formalization Notes

1. **Missing final 32-bit mask in Lauradoux's C listing (`Fig. 5`, `main.tex:373-374`, `arXiv:1611.07612`)**:
   In `Fig. 5` (`lauradoux12`), the 12-word reduction folds 8-bit lanes into 16-bit lanes masked by `m8` (`0x00FF...`) and 16-bit lanes into 32-bit lanes masked by `m16` (`0x0000FFFF...`), and then executes:
   ```c
   acc = acc + (acc >> 32);
   return acc;
   ```
   Because `acc` is a `uint64_t` rather than `uint32_t`, omitting the final `& 0x00000000FFFFFFFF` mask leaves the upper-half population count intact in bits `32..63` of the return value. In `Papers/arxiv_1611_07612/ScalarAlgorithms.lean`:
   - `Papers.arxiv_1611_07612.lauradoux12Raw` models the literal C listing.
   - `Papers.arxiv_1611_07612.lauradoux12Raw_counterexample` proves that on the 12-word input `[0x8000000000000000, 0, ..., 0]` (true population count `1`), `lauradoux12Raw` returns `2^32 + 1 ≠ 1`.
   - `Papers.arxiv_1611_07612.lauradoux12Raw_exact` gives the exact formula `popcount + 2^32 * upperHalfPopcount`.
   - `Papers.arxiv_1611_07612.lauradoux12` applies the sharp mask `&&& 0x00000000FFFFFFFF#64`, and `Papers.arxiv_1611_07612.lauradoux12_eq_popcount` proves unconditionally that `(lauradoux12 buf).toNat = ∑ j : Fin 12, popcount (buf j)`.

2. **Minor C pseudocode syntax details**:
   Three purely syntactic typos appear in the source C listings and do not affect the mathematical semantics: an unmatched parenthesis in `Fig. 2` (`((x >> 16)) & c16)` at `main.tex:251`), a doubled `= =` in `Fig. 10` (`main.tex:685`), and a `void` return type on `popcnt_jaccard_index` with `return i / s;` in `Fig. 13` (`main.tex:805`). The Lean definitions formalize the intended mathematical computations directly.

3. **Scope of empirical sections**:
   Section 5 (`Tables 3–4`, `main.tex:825-935`) reports empirical CPU cycle-per-byte throughput benchmarks on Haswell hardware; those hardware measurements are outside formal mathematical proof scope. All formal algorithms, algebraic identities, circuit lower bounds, overflow thresholds, and set-theoretic applications across Sections 1–4 and Appendix A are formalized and proved.
