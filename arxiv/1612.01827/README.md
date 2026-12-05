# Construction of Neron Desingularization for Two Dimensional Rings

Formalization in Lean 4 (`Papers.arxiv_1612_01827`) of Gerhard Pfister and Dorin Popescu, *Construction of Neron Desingularization for Two Dimensional Rings* (`arXiv:1612.01827v1`, `main.tex`).

## Formalization Notes

The notes below record two statement discrepancies between statements written in Gerhard Pfister and Dorin Popescu, *Construction of Neron Desingularization for Two Dimensional Rings* (`arXiv:1612.01827v1`, `main.tex`), and what holds under the paper's standing assumptions, together with the amended statements and compiling Lean 4 counterexamples in [`Papers/arxiv_1612_01827/ErrataCounterexample.lean`](Papers/arxiv_1612_01827/ErrataCounterexample.lean).

### 1. Defining ideal of `D` in Lemma 4 and Section 3 Step 15

- **Location in `arXiv:1612.01827v1`**: `main.tex`, end of the proof of Lemma 4 (lines 347–348) and Section 3 Algorithm Step 15 (lines 464–465).
- **Source statement**: Lines 347–348 define the `A`-algebra `D` to be isomorphic to `(A[Y, T] / (I, h, g))_{s s' s''}` (with `Y' \mapsto Y`, `T \mapsto T`), and Step 15 (lines 464–465) similarly writes `D := (A[Y', T] / (I, g, h))_{s s' s''}` with `I := I(Y')`.
- **Note**: Earlier in the proof of Lemma 4 (lines 342–344), the inclusion established is `I ⊆ (d^3, h, g) A[Y, T]_{s s' s''}`, not `I ⊆ (h, g) A[Y, T]_{s s' s''}`, and the proof after Lemma 4 (line 356) uses only that `I(Y') ≡ 0 (mod d^3 D)` rather than `I(Y') = 0` in `D`. When `I(Y')` is included in the defining ideal of `D`, the conclusion of Lemma 4 that `\bar\omega : \bar D \to \bar A'` lifts to an `A`-algebra homomorphism `\omega : D \to_A A'` fails even under all standing assumptions of Theorem 2.
- **Counterexample (`ErrataCounterexample.lean`, Part 1)**: Over `A = A' = \mathbb{Q}\llbracket X_0, X_1 \rrbracket` (`CounterexampleBaseRing`, with `u = \mathrm{id}_A`, regular sequence `X_0, X_1`, `d = X_0^6`, `d' = X_1^2`, and `y' = X_1 + X_0^{18} \equiv X_1 \pmod{(d^3, d'^3)}`), take `B = A[Y_0] / I` with
  $$I = (Y_0(Y_0 - X_1),\, X_0^3(Y_0 - X_1),\, X_1(Y_0 - X_1)) \subseteq A[Y_0]$$
  and `v : B \to_A A'` sending `Y_0 \mapsto X_1`. The standing hypotheses of Theorem 2 hold (`counterexampleBaseRing_standing_hypotheses`, `sourceIdeal_colon_membership_and_congruence`, and `sourceAlgebra_nonSmooth_primary_witness`), and `\bar v` factors through `\bar A \otimes_A D_{\mathrm{lit}}` for `D_{\mathrm{lit}} = (A[Y'_0, T_0] / (I(Y'_0), h_0, g_1))_{s s' s''}` (`exists_mod_dCube_factorization_literalD`). However, no `A`-algebra homomorphism `D_{\mathrm{lit}} \to_A A'` exists (`not_exists_algHom_literalD`), since `X_0^3(Y'_0 - X_1) = 0` forces `Y'_0 \mapsto X_1` while `h_0 = 0` then yields `-X_0^{18} = X_1^2 y' \tau`, which is impossible in `\mathbb{Q}\llbracket X_0, X_1 \rrbracket`.
- **Formalization**: Omitting `I(Y')` from the defining ideal of `D` — setting `D_{\mathrm{rep}} = (A[Y', T] / (h(Y', T), g(T)))_{s s' s''}` — yields a standard smooth `A`-algebra whose reduction modulo `d^3` coincides with `E_{s s' s''}` (retaining `I(Y') ≡ 0 \pmod{d^3 D_{\mathrm{rep}}}`) and admits an `A`-algebra lift `\omega : D_{\mathrm{rep}} \to_A A'` (`exists_algHom_repairedD_lift` in `ErrataCounterexample.lean`, and in full generality `exists_standardSmooth_henselian_lift_mod_dCube` in `TaylorSmoothing.lean`).

### 2. Omitted `γ ∈ H_{B/A}` hypothesis in standalone Lemma 3 (2) and (3)

- **Location in `arXiv:1612.01827v1`**: `main.tex`, Lemma 3 parts (2) and (3) (lines 264 and 267).
- **Source statement**: Part (1) of Lemma 3 (line 261, citing Popescu 1985, Lemma 3.4) explicitly includes `"for any \gamma \in H_{B/A}"`, whereas standalone parts (2) (Swan 1998, Proposition 4.6; line 264) and (3) (Popescu 2000, Corollary 5.10; line 267) state only that `(\Omega_{B/A})_\gamma` is free over `B_\gamma` (in (2)) and `(I/I^2)_\gamma` is free over `B_\gamma` (in (3)), without restating `\gamma \in H_{B/A}`. In the proof of Theorem 2, line 254 already ensured `\gamma, \gamma' \in H_{B/A}` before invoking Lemma 3.
- **Note**: As standalone statements over a `2`-dimensional regular Henselian local ring `A`, parts (2) and (3) do not hold without `\gamma \in H_{B/A}` in characteristic `2`.
- **Counterexamples (`ErrataCounterexample.lean`, Part 2)**: Over `A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket` (`CharTwoBaseRing`, `charTwoBaseRing_properties`) with regular non-unit parameter `\gamma = X_1 \in \mathfrak{m}_A`:
  - *Part (2)*: For `B_2 = A[Y_0, Y_1] / (Y_0^4, Y_0^2 Y_1^2)`, the differential modules `\Omega_{(B_2)_\gamma / A}` and `(\Omega_{B_2/A})_\gamma` are free of rank `2` over `(B_2)_\gamma` (`free_kaehlerDifferential_conormalCounterexampleLoc`), because `Y_0^4` and `Y_0^2 Y_1^2` are squares in characteristic `2`, whereas for `I'_2 = (Y_0^4, Y_0^2 Y_1^2, Y_2, Y_3) \subseteq A[Y_0, Y_1, Y_2, Y_3]` the localized conormal module `(I'_2 / I'^2_2)_\gamma` is not free over `(A[Y, Y']/I'_2)_\gamma \simeq_A (B_2)_\gamma` (`not_free_extendedConormalCotangent_loc`).
  - *Part (3)*: For `B_3 = A[Y_0] / (Y_0^2)`, the localized conormal module `(I_3 / I_3^2)_\gamma` is free of rank `1` over `(B_3)_\gamma` (`free_jacobianCounterexampleCotangent`), yet `\gamma^k \notin (((g) : I_3) \Delta_g) B_3` for every `r \le 1`, every `g : \mathrm{Fin}\, r \to I_3`, and every `k \in \mathbb{N}` (`not_mem_colon_mul_jacobian_charTwo`), because any `g \in (Y_0^2)` has zero partial derivative in characteristic `2`.
- **Formalization**: Retaining `\gamma \in H_{B/A}` in both parts (as established at line 254 of `main.tex` before Lemma 3 is applied) yields the true statements formalized in `free_cotangent_doubleVarsIdeal_localizationAway` and `exists_pow_mem_multiplierMinorIdeal_of_free_cotangent` (`CotangentReductions.lean`).

## Source & Attribution

- **Title**: *Construction of Neron Desingularization for Two Dimensional Rings*
- **Author(s)**: Gerhard Pfister, Dorin Popescu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1612.01827 (`arXiv:1612.01827v1`); arXiv math.AC (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_1612_01827` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or `sorry`.

Scope notes:

- **Section 1 (`generalNeronDesingularization`, Theorem 1)**: Formalizes the statement of General Néron Desingularization for regular morphisms of Noetherian rings by invoking `Algebra.exists_smooth_factorization_of_finitePresentation` from `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPopescu` (the cited theorems of André, Popescu, and Swan).
- **Section 2 (`neronDesingularization_twoDim`, Theorem 2)**: Formalizes the full constructive proof that any `A`-algebra morphism `v : A[Y_1, ..., Y_n] / I →ₐ[A] A'` with `v(H_{B/A}) A'` either `⊤` or `𝔪_{A'}`-primary factors through a standard smooth `A`-algebra `B'`. The formalized theorems (`neronDesingularization_twoDim_of_surjective_adicCompletion_map`, `neronDesingularization_twoDim`, and `neronDesingularization_twoDim_of_isPrimary`) require `IsNoetherianRing` and `TauCeti.Ring.IsCohenMacaulay` (`ringKrullDim A = 2`) only on `A`, together with `Module.Flat A A'`, `HenselianLocalRing A'`, `(maximalIdeal A).map (algebraMap A A') = maximalIdeal A'`, and surjectivity/bijectivity of `AdicCompletion.mapₐ` (without assuming `IsNoetherianRing A'`, `IsCohenMacaulay A'`, or `RegularAlgebraMap A A'`).
- **Section 3 ("Algorithm Neron Desingularization")**: Formalizes the mathematical correctness of the algorithm's reduction steps and jet-approximation bounds (`exists_step7_powers_and_jacobian_data`, `exists_sufficient_jet_bound`, `algorithm_neronDesingularization_step2`, `algorithm_neronDesingularization_steps3to5`). In Footnote 1 (`main.tex`, line 251) and Step 4 (`main.tex`, line 425), the modular congruence exponent `t` in `modulo (γ^t, γ'^t)` is left unspecified (`for some t`); the formalized modular-lift theorems (`exists_adjoinLinearPair_of_mod_pow`, `exists_adjoinLinearPair_of_approx_mod_pow`, and `algorithm_neronDesingularization_steps3to5`) make the sharp Nakayama condition `2 ≤ t` explicit. The external SINGULAR computer algebra library announcement (Decker, Greuel, Pfister, and Schönemann, 2016) is outside formal verification scope.
- **Formalization notes**: Two statement discrepancies in `arXiv:1612.01827v1` are documented with counterexamples and repairs in `## Formalization Notes` and `ErrataCounterexample.lean`.

## Module Overview

- [`Papers/arxiv_1612_01827/ElkikIdeal.lean`](Papers/arxiv_1612_01827/ElkikIdeal.lean): Jacobian matrices, `Δ_f`, colon-minor ideals `((f) : I) Δ_f`, the Elkik ideal `H_{B/A}`, Elkik standard smoothness, and both directions of the Jacobian smoothness criterion (`isSmoothAt_iff_not_elkikIdeal_le`).
- [`Papers/arxiv_1612_01827/RegularSequenceReduction.lean`](Papers/arxiv_1612_01827/RegularSequenceReduction.lean): Selection of a length-`2` regular sequence `γ, γ' ∈ v(H_{B/A})A' ∩ A`, power regularity, `(d^3, d'^3)` `𝔪_A`-primarity, `AdicCompletion` jet approximations, and the linear-pair extension `B_0` (exact and modular Footnote 1 / Steps 3–5 variants).
- [`Papers/arxiv_1612_01827/SymmetricCotangent.lean`](Papers/arxiv_1612_01827/SymmetricCotangent.lean): Symmetric algebra `B_1 = S_B(I / I^2)`, finite-presentation polynomial isomorphism, retraction `w : B_1 →ₐ[A] B`, inclusion `H_{B/A} B_1 ⊆ H_{B_1/A}`, and freeness of `(Ω_{B_1/A})_γ` for `γ ∈ H_{B/A}`.
- [`Papers/arxiv_1612_01827/CotangentReductions.lean`](Papers/arxiv_1612_01827/CotangentReductions.lean): Variable doubling `I' = (I, Y')`, freeness of `(I' / I'^2)_γ` from freeness of `Ω_{B_γ/A}` when `γ ∈ H_{B/A}`, extraction of multiplier minor powers `γ^k ∈ ((g) : I) Δ_g B`, and `{0, 1}` completions of rectangular Jacobian matrices to square matrices `H_i`.
- [`Papers/arxiv_1612_01827/TaylorSmoothing.lean`](Papers/arxiv_1612_01827/TaylorSmoothing.lean): Adjugate-Jacobian identities, multivariate Taylor expansion, construction of `(h, g)` and localizing elements `s, s', s''`, proof of Lemma 4 together with the Henselian lift `ω : D →ₐ[A] A'`, and the second smoothing step constructing `B'`.
- [`Papers/arxiv_1612_01827/ErrataCounterexample.lean`](Papers/arxiv_1612_01827/ErrataCounterexample.lean): Counterexamples over `ℚ⟦X_0, X_1⟧` and `𝔽_2⟦X_0, X_1⟧` establishing the necessity of omitting `I(Y')` from `D` and retaining `γ ∈ H_{B/A}` in standalone Lemma 3 (2)–(3).
- [`Papers/arxiv_1612_01827/MainTheorem.lean`](Papers/arxiv_1612_01827/MainTheorem.lean): Assembly of `generalNeronDesingularization`, `neronDesingularization_twoDim`, `neronDesingularization_twoDim_of_isPrimary`, Section 3 algorithm correctness theorems, and intended-domain non-vacuity witnesses (`sourceAlgebra_nonSmooth_primary_witness`, `sourceAlgebra_twoDim_desingularization_witness`).

These modules reuse shared canonical carriers and results from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPopescu`, `PaperLib.RingTheory.Regular.Transformation`, `PaperLib.RingTheory.RegularLocalRing.PowerSeries`, `PaperLib.RingTheory.Smooth.Henselian`, `PaperLib.RingTheory.Smooth.RelativeDimension`).

## Source Correspondence

| Source (`main.tex`) | Lean declarations |
|:--- |:--- |
| Section 1, Theorem 1 | `generalNeronDesingularization` |
| Section 2, `H_{B/A}` & smoothness criterion | `elkikIdeal`, `IsElkikStandardSmooth`, `isSmoothAt_iff_not_elkikIdeal_le` |
| Section 2, Theorem 2 | `neronDesingularization_twoDim`, `neronDesingularization_twoDim_of_isPrimary` |
| Section 2, regular pair & `B_0` | `exists_isRegular_pair_of_isPrimary_map_elkikIdeal`, `elkikIdeal_adjoinLinearPair`, `exists_adjoinLinearPair_reduction` |
| Section 2, Lemma 3 (1) | `cotangentSymAlgRetract_comp_incl`, `free_kaehlerDifferential_localizationAway_cotangentSymAlg`, `exists_symmetricCotangent_presentation` |
| Section 2, Lemma 3 (2) | `doubleVarsIdeal`, `doubleVarsAlgEquiv`, `free_cotangent_doubleVarsIdeal_localizationAway` |
| Section 2, Lemma 3 (3) & `H_i` | `exists_pow_mem_multiplierMinorIdeal_of_free_cotangent`, `exists_completed_jacobian_matrices` |
| Section 2, Lemma 4 & Step 2 smoothing | `exists_standardSmooth_mod_dCube_factorization`, `exists_standardSmooth_henselian_lift_mod_dCube`, `exists_standardSmooth_factorization_of_completedJacobian` |
| Section 3, Algorithm Steps 2–21 | `exists_step7_powers_and_jacobian_data`, `exists_sufficient_jet_bound`, `algorithm_neronDesingularization_step2`, `algorithm_neronDesingularization_steps3to5` |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1612_01827
```
