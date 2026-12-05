# Communication Complexity of Set-Disjointness for All Probabilities (`toc-v012a009`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of *Communication Complexity of
Set-Disjointness for All Probabilities* by Mika Göös and Thomas Watson (*Theory of Computing*,
12(9):1–23, 2016, DOI: `10.4086/toc.2016.v012a009`), proved unconditionally under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem` or conjecture
axioms.

## Overview

This formalization establishes the paper's full results on randomized two-party communication
complexity of `DISJ_n` in the generalized `(α, β)` acceptance-threshold model (`0 ≤ β < α ≤ 1`):

- **Small bounded-error classes `SBP` and `USBP`** (`Defs.lean`): public-coin and private-coin
  generalized communication complexities `R^{pub}_{α, β}` and `R^{priv}_{α, β}`, AND-amplification,
  `SBP(f)`, `USBP(f)`, the corruption bound `Corr(f)`, public-coin `UPP^{pub}(f)`, `ε`-UDISJ
  matrices, entrywise matrix powers, and Hoeffding sparsification `USBP(f) ≤ O(SBP(f) + log₂ n)`.
- **Corruption characterization of `SBP`** (`CorruptionSBP.lean`): Claim 3.1, Claim 3.2,
  **Theorem 1.1** (`SBP(f) = Θ(Corr(f))`, via von Neumann minimax on finite matrices), Klauck's
  bias-constant robustness, and **Corollary 1.2** (`SBP(DISJ_n) = Θ(n)`, `Corr(DISJ_n) = Θ(n)`).
- **Linear lower bound for `USBP(DISJ_n)`** (`DirectSumInfo.lean`, `USBPLowerBound.lean`): direct
  sum for mutual information and Pinsker's binary statistical distance bound, Figure 1 protocol
  `Π*` for `NAND`, Figure 2 non-equality gadget `G` and `F = AND_n ∘ G^n`, **Lemma 4.1**,
  **Claim 4.2**, unique-intersection lower bound `USBP(UDISJ_n) = Ω(n)`, and **Theorem 1.3**
  (`USBP(DISJ_n) = Θ(n)`).
- **Characterizations for all `α > β`** (`DisjointnessProtocols.lean`, `DisjointnessAllProb.lean`,
  `PublicUPP.lean`): Section 2.1 basic, guessing, and interpolating public-coin protocols and
  Hoeffding-sparsified private-coin upper bound; Section 2.2 threshold shift to `UPP`,
  `IP_k → ¬ DISJ_{2^k}` reduction with Forster's theorem (`Ω(log₂ n)`), `2 × 2` identity lower
  bound (`≥ 2`), **Theorem 1.4**, **Theorem 1.5**, the **Braverman–Moitra corollary**, and
  **Footnote 1** (`UPP^{pub}(f) ≤ 2` and 4-way TFAE characterization of `UPP^{pub}(f) ≤ 1`).
- **Extended formulations for Maximum-Clique** (`ExtendedFormulations.lean`): Section 5
  submultiplicativity `rank_+(M^{(k)}) ≤ rank_+(M)^k`, bootstrapping from `c`-UDISJ (`c ≥ 1/2`)
  to `ε`-UDISJ matrices, an unconditional `rank_+(M) ≥ 2^{Ω(ε n)}` lower bound via `USBP(UDISJ_n)`,
  and non-degenerate joint non-vacuity witnesses.

## Main Results

| Source label (`paper.md:line`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 1.2 (`paper.md:72`) | `Papers.toc_v012a009.usbpComplexity_le_sbpComplexity` | Finite `BitString n` inputs, `1 ≤ n`; matches source asymptotic regime | `USBP(f) ≤ 4 * SBP(f) + 4 * log₂ n + 36` matching `O(SBP(f) + log n)` | `usbpComplexity`, `sbpComplexity`, `Cslib.Communication.PublicCoin`, `PrivateCoin` | Standard Lean axioms; Newman-style Hoeffding sparsification; no smuggled binders | `FAITHFUL` |
| Theorem 1.1 (`paper.md:92`) | `Papers.toc_v012a009.theorem_1_1` | Arbitrary `f : X → Y → Bool` on finite `X, Y` (constant case holds trivially with `0 ≤ 0`) | `Corr(f) / 8 ≤ SBP(f) ≤ 4 * Corr(f)` (and `SBP(f) ≤ 2 + Corr(f)` in `sbpComplexity_le_two_add_corrBound`) | `sbpComplexity`, `corrBound`, `IsBalanced`, `IsBiasedRect` | Canonical `PMF` & `PublicCoin` carriers; Claim 3.1 & Claim 3.2 + minimax; non-vacuity witnessed by `joint_nonvacuity_disj2` | `FAITHFUL` |
| Claim 3.1 (`paper.md:235`) | `Papers.toc_v012a009.claim_3_1` | Finite index `ι`, `PMF` weights `p`, `q, r : ι → [0, 1]`, `∑ pᵢ qᵢ ≥ α`, `∑ pᵢ rᵢ ≤ α / 32` | Exists `i* ∈ p.support` with `q i* ≥ α / 2` and `r i* ≤ q i* / 16` | `PMF`, `Finset.sum` | Exact 1:1 binder match; strict-inequality contradiction proof | `FAITHFUL` |
| Claim 3.2 (`paper.md:279`) | `Papers.toc_v012a009.claim_3_2` | Non-constant `f`, balanced `μ`, `α = 2^{-Corr(f)}` | Exists rectangle `A × B` with `μ(A × B \mid 1) ≥ α` and `μ(A × B \mid 0) ≤ α / 2` | `IsBalanced`, `rectMassOf`, `corrBound` | Row-sorting prefix decomposition matching Section 3.2; exact constants | `FAITHFUL` |
| Corollary 1.2 (`paper.md:98`) | `Papers.toc_v012a009.corollary_1_2`, `Papers.toc_v012a009.corrBound_disjointness_bounds` | `n : ℕ` | `n / 10000 ≤ SBP(DISJ_n) ≤ n + 1` and `n / 40000 ≤ Corr(DISJ_n) ≤ n + 1` | `sbpComplexity`, `corrBound`, `Cslib.Communication.disjointness` | Derived directly from Theorem 1.1 + Razborov corruption bound (`CslibFrontier`) | `FAITHFUL` |
| Figure 1 `Π*` (`paper.md:333`) | `Papers.toc_v012a009.protocolPiStar`, `protocolPiStar_unique_accepting_leaf`, `protocolPiStar_solves_nand` | `k : ℕ` (`1 ≤ k` for USBP guarantee) | Depth-2 private-coin protocol for `NAND` with unique accepting leaf `"11"` and `(2^{-k}, 2^{-k}/2)` acceptance | `PrivateCoin`, `Protocol.leafOutput`, `privAcceptProb` | Exact transcript uniqueness & probabilities `1, 2^{-k}, 2^{-2k}` | `FAITHFUL` |
| Lemma 4.1 (`paper.md:356`) | `Papers.toc_v012a009.lemma_4_1` | `0 < γ`, private-coin protocol `P` with positive acceptance on `F⁻¹(1)`, uniform statistical-distance lower bound `≥ γ` | `n * γ^2 / 6 ≤ P.depth` | `condTranscript`, `gadgetDist`, `Cslib.Probability.PMF.dist` | Direct sum via `mutualInfo_pi_ge_sum` + `dist_sq_div_two_le_mutualInfo_bool` | `FAITHFUL` |
| Claim 4.2 (`paper.md:409`) | `Papers.toc_v012a009.claim_4_2` | Nonneg reals `t₀₁, t₂₁, t₀₂` | `t₂₁ * t₀₂ / t₀₁ ≥ t₀₁ - \lvert t₂₁ - t₀₁ \rvert - \lvert t₀₂ - t₀₁ \rvert` (with `0 / 0 = 0`) | `ℝ` arithmetic | Exact sign-case proof matching equations (4.2)–(4.4) | `FAITHFUL` |
| Theorem 1.3 (`paper.md:101`) | `Papers.toc_v012a009.theorem_1_3`, `Papers.toc_v012a009.usbp_udisj_lower` | `n : ℕ` (and unique-intersection promise `PrivSolvesUDISJ`) | `n / 15000 ≤ USBP(DISJ_n) ≤ n + 1`; unique-intersection lower bound `m / 15000 ≤ P.depth` | `usbpComplexity`, `PrivSolvesUDISJ`, `Cslib.Communication.disjointness` | Full gadget `G` + Lemma 4.1 + Claim 4.2 + rectangular factorization | `FAITHFUL` |
| Theorem 1.4 (`paper.md:108`) | `Papers.toc_v012a009.theorem_1_4` | `2 ≤ n`, `0 ≤ β < α ≤ 1` | `(n(1 - β/α) + log₂ n) / 60000 ≤ R^{priv}_{α, β}(DISJ_n) ≤ 4n(1 - β/α) + 4 log₂ n + 12` | `privGapComplexity`, `Cslib.Communication.disjointness` | Combines AND-amplification + Theorem 1.3, Forster (`CslibFrontier`), and Hoeffding sparsification | `FAITHFUL` |
| Theorem 1.5 (`paper.md:114`) | `Papers.toc_v012a009.theorem_1_5`, `theorem_1_5_low_regime`, `theorem_1_5_high_regime` | `2 ≤ n`, `0 ≤ β < α ≤ 1`, universal `C = 1 / 40000` | Low regime: `max 2 (n(1 - β/α)/40000) ≤ R^{pub}_{α, β}(DISJ_n) ≤ ⌈n(1 - β/α)⌉ + 1`; high regime: `R^{pub}_{α, β}(DISJ_n) = 2` | `pubGapComplexity`, `basicPubProtocol`, `pubInterpolateProtocol` | Low regime uses only Corollary 1.2 (corruption); high regime uses 2-bit guessing + `2 × 2` identity lower bound | `FAITHFUL` |
| Braverman–Moitra Corollary (`paper.md:38,120`) | `Papers.toc_v012a009.braverman_moitra_disjointness` | `2 ≤ n`, `0 < ε ≤ 1 / 2` | `max 2 (ε n / 20000) ≤ R^{pub}_{1/2+ε, 1/2-ε}(DISJ_n) ≤ ⌈4 ε n⌉ + 1` | `pubGapComplexity`, `Cslib.Communication.disjointness` | Direct corollary of Theorem 1.5 (corruption-only proof) | `FAITHFUL` |
| Footnote 1 (`paper.md:623`) | `Papers.toc_v012a009.pubUppComplexity_le_two`, `pubUppComplexity_le_one_tfae` | Finite `X` (Part 1), finite `X, Y` (Part 2), arbitrary `f : X → Y → Bool` | `UPP^{pub}(f) ≤ 2`, and 4-way TFAE characterization of `UPP^{pub}(f) ≤ 1` | `pubUppComplexity`, `PubSolvesUnbounded`, `List.TFAE` | Exact 4-way cycle `(1) ⇒ (2) ⇒ (4) ⇒ (3) ⇒ (2) ⇒ (1)` using staircase public-coin protocols | `FAITHFUL` |
| Section 5 (`paper.md:520–535`) | `Papers.toc_v012a009.nonnegRank_hadamardPow_le`, `nonnegRank_epsUDISJ_bootstrap`, `nonnegRank_epsUDISJ_lower` | `M` nonnegative matrix (resp. `IsEpsUDISJMatrix n ε M`, `0 < ε ≤ 1`) | `rank_+(M^{(k)}) ≤ rank_+(M)^k`; bootstrapping from `c ≥ 1/2` to `ε`-UDISJ; unconditional `2^{ε n / 60000 - 1} ≤ rank_+(M)` | `Matrix.nonnegRank`, `hadamardPow`, `IsEpsUDISJMatrix` | Canonical `Matrix.nonnegRank` (`CslibFrontier`); unconditional lower bound via `usbp_udisj_lower`; non-vacuity via `exists_isEpsUDISJMatrix` | `GENERALIZES` |

## Scope & Conventions

- All complexity characterizations are proved with explicit universal constants under standard Lean
  axioms.
- In Theorems 1.4, 1.5, and the Braverman–Moitra corollary, `2 ≤ n` makes the asymptotic standing
  convention explicit (ensuring `log₂ n ≥ 1` and that `DISJ_n` contains a `2 × 2` identity
  submatrix).
- In Theorem 1.1 (`SBP(f) = Θ(Corr(f))`), the formalization handles both non-constant functions
  (via balanced distributions and Claim 3.1 / Claim 3.2) and constant functions (where both sides
  equal `0`).
- In Section 5, in addition to the black-box bootstrapping theorem (`nonnegRank_epsUDISJ_bootstrap`),
  `nonnegRank_epsUDISJ_lower` proves the `2^{Ω(ε n)}` lower bound on the nonnegative rank of every
  `ε`-UDISJ matrix unconditionally from the unique-intersection USBP lower bound `usbp_udisj_lower`
  without introducing any external axioms.

## Modules

- `Papers.toc_v012a009` (`Papers/toc_v012a009.lean`): umbrella re-exporting all modules below.
- `Papers.toc_v012a009.Defs`: core definitions (`pubAcceptProb`, `privAcceptProb`,
  `pubGapComplexity`, `privGapComplexity`, `sbpComplexity`, `usbpComplexity`, `corrBound`,
  `pubUppComplexity`, `IsEpsUDISJMatrix`, `hadamardPow`), AND-amplification, and SBP-to-USBP
  sparsification.
- `Papers.toc_v012a009.DirectSumInfo`: direct sum for mutual information and binary statistical
  distance vs. mutual information.
- `Papers.toc_v012a009.CorruptionSBP`: Section 3 (Claim 3.1, Claim 3.2, Theorem 1.1, bias
  robustness, Corollary 1.2).
- `Papers.toc_v012a009.USBPLowerBound`: Section 4 (Figure 1 `Π*`, gadget `G`, Lemma 4.1,
  Claim 4.2, unique-intersection lower bound, Theorem 1.3).
- `Papers.toc_v012a009.DisjointnessProtocols`: Section 2.1 (scaling, basic/guessing/interpolating
  public-coin protocols, private-coin Hoeffding sparsification).
- `Papers.toc_v012a009.DisjointnessAllProb`: Section 2.2 & main characterizations (threshold shift
  to `UPP`, Forster `Ω(log n)` bound, `2 × 2` identity lower bound, Theorem 1.4, Theorem 1.5,
  Braverman–Moitra corollary).
- `Papers.toc_v012a009.PublicUPP`: Section 2.2 Footnote 1 (`UPP^{pub}(f) ≤ 2` and 4-way TFAE).
- `Papers.toc_v012a009.ExtendedFormulations`: Section 5 (`rank_+(M^{(k)}) ≤ rank_+(M)^k`,
  bootstrapping, unconditional `2^{Ω(ε n)}` lower bound, and non-degenerate joint non-vacuity
  witnesses).

## Source & Attribution

- **Title**: *Communication Complexity of Set-Disjointness for All Probabilities*
- **Author(s)**: Mika Göös and Thomas Watson
- **Copyright**: Copyright © Mika Göös and Thomas Watson (retained under CC BY 3.0).
- **Source**: `toc-v012a009`; DOI: https://doi.org/10.4086/toc.2016.v012a009; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
