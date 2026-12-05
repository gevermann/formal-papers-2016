# Families of DFAs as Acceptors of $\omega$-Regular Languages (`arXiv:1612.08154`)

A complete, unconditional Lean 4 formalization of:

> **Dana Angluin, Udi Boker, and Dana Fisman**,
> *Families of DFAs as Acceptors of $\omega$-Regular Languages*,
> `arXiv:1612.08154`, DOI: `10.23638/LMCS-14(1:15)2018`.

All definitions, lemmas, propositions, theorems, remarks, and Figure 1 examples from
`main.tex` are formalized under `namespace Papers.arxiv_1612_08154`
and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`, zero custom axioms, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Families of DFAs as Acceptors of $\omega$-Regular Languages*
- **Author(s)**: Dana Angluin, Udi Boker, Dana Fisman
- **Copyright**: Copyright © 2016 Dana Angluin, Udi Boker, Dana Fisman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.08154 (`arXiv:1612.08154`); DOI: https://doi.org/10.23638/LMCS-14(1:15)2018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All declarations live in `namespace Papers.arxiv_1612_08154` and are exported via
`Papers/arxiv_1612_08154.lean`.

| Source Item (`main.tex`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:266-275`): FDFA, normalization, acceptance, size, saturation | `Defs.lean` | `FDFA`, `daNormalize`, `FDFA.Accepts`, `FDFA.language`, `FDFA.size`, `FDFA.IsSaturated` |
| Figure 1 (`main.tex:278-358`): unsaturated & saturated FDFA examples | `Defs.lean` | `figUnsaturatedFDFA`, `not_isSaturated_figUnsaturatedFDFA`, `figSaturatedFDFA`, `characterizes_figSaturatedFDFA`, `isSaturated_figSaturatedFDFA` |
| Theorem 1 (`thm:fdfa-complementation`, `main.tex:368-376`): constant-space complementation | `BooleanOps.lean`, `ComplexityEnc.lean` | `FDFA.compl`, `FDFA.language_compl`, `FDFA.size_compl`, `FDFA.isSaturated_compl_iff`, `FinFDFA.compl`, `finFDFA_compl_correct`, `finFDFA_compl_zeroSpace`, `finFDFA_compl_logSpace` |
| Lemma 1 (`lem:normalization`, `main.tex:381-391`): normalization closure under shift & repetition | `BooleanOps.lean` | `daNormalize_shift_self` |
| Theorem 2 (`thm:fdfa-union-and-intersection`, `main.tex:395-442`): log-space union & intersection | `BooleanOps.lean`, `ComplexityProd.lean` | `FDFA.inter`, `FDFA.union`, `FDFA.size_inter`, `FDFA.size_union`, `FDFA.language_inter`, `FDFA.language_union`, `FDFA.isSaturated_inter`, `FDFA.isSaturated_union`, `FinFDFAPair.inter`, `FinFDFAPair.union`, `FinFDFAPair.finFDFA_inter_correct`, `FinFDFAPair.finFDFA_union_correct`, `FinFDFAPair.finFDFA_inter_logSpace`, `FinFDFAPair.finFDFA_union_logSpace` |
| Proposition 1 (`prop:Membership`, `main.tex:451-453`): deterministic log-space membership | `ComplexityMem.lean` | `fdfaMembership`, `fdfaMembership_mem_L` |
| Theorem 3 (`thm:non-emptiness`, `main.tex:460-471`): `NL`-completeness of non-emptiness, emptiness, universality | `BooleanOps.lean`, `ComplexityNLGraph.lean`, `ComplexityNLMem.lean`, `ComplexityNL.lean` | `FDFA.nonempty_iff`, `fdfaNonEmptiness`, `fdfaEmptiness`, `fdfaUniversality`, `fdfaNonEmptiness_NL_complete`, `fdfaEmptiness_NL_complete`, `fdfaUniversality_NL_complete` |
| Proposition 2 (`prop:containment`, `main.tex:473-478`): `NL`-completeness of containment & equality | `ComplexityNL.lean` | `SatFinFDFAPair`, `saturatedFdfaContainment`, `saturatedFdfaEquality`, `saturatedFdfaContainment_NL_complete`, `saturatedFdfaEquality_NL_complete` |
| Theorem 4 (`thm:SaturationIsInPspace`, `main.tex:483-500`): `PSPACE` membership of saturation | `BooleanOps.lean`, `ComplexityPSPACEGraph.lean`, `ComplexityPSPACE.lean` | `FDFA.not_isSaturated_iff_cycle`, `fdfaSaturated`, `satEdge_eq_true_iff`, `fdfaSaturated_mem_PSPACE` |
| Definition 2 (`main.tex:506-508`): characterization of an $\omega$-language | `Defs.lean` | `Characterizes` |
| Theorem 5 (`thm:Characterize`, `main.tex:511-516`): saturated FDFAs characterize $\omega$-regular languages | `Translations.lean`, `Determinization.lean` | `exists_omegaRegular_characterized_by_saturated_fdfa`, `exists_saturated_fdfa_characterizing_omegaRegular`, `characterize_omegaRegular_iff` |
| Theorem 6 (`thm:dba-to-fdfa`, `main.tex:528-545`): DBA / DCA to saturated FDFA of size `(n, 2n)` | `Translations.lean` | `dbaToFDFA`, `size_dbaToFDFA`, `characterizes_dbaToFDFA`, `isSaturated_dbaToFDFA`, `dcaToFDFA`, `size_dcaToFDFA`, `characterizes_dcaToFDFA`, `isSaturated_dcaToFDFA` |
| Theorem 7 (`thm:dpa-to-fdfa`, `main.tex:549-563`): DPA to saturated FDFA of size `(n, kn)` | `Translations.lean` | `dpaToFDFA`, `size_dpaToFDFA`, `characterizes_dpaToFDFA`, `isSaturated_dpaToFDFA` |
| Proposition 3 (`prop:buchi-to-recurrent`, `main.tex:569-571`): NBA to saturated FDFA in $2^{O(n \log n)}$ | `PitermanTree.lean`, `Determinization.lean` | `nbaToDPA`, `language_nbaToDPA`, `exists_saturated_fdfa_of_nba` |
| Theorem 8 (`main.tex:575-583`): $2^{\Omega(n \log n)}$ lower bound from NBA to saturated FDFA | `MichelLowerBound.lean` | `michelNBA`, `card_michelNBA`, `card_nba_compl_michel_ge`, `fdfa_michel_factorial_lower_bound`, `fdfa_michel_lower_bound` |
| Lemma 2 (`lem:MN`, `main.tex:596-598`): Calbrix–Nivat–Podelski characterization of $M \cdot N^\omega$ | `Translations.lean` | `mem_hmul_omegaPow_iff_of_ultimatelyPeriodic` |
| Theorem 9 (`thm:fdfa-to-nba`, `main.tex:602-631`): saturated FDFA to NBA with $O(n^2 k^3)$ states | `Translations.lean` | `fdfaToNBA`, `card_fdfaToNBA_le_three_mul`, `characterizes_fdfaToNBA` |
| Proposition 4 (`prop:FdfaToDpa`, `main.tex:637-639`): saturated FDFA to DPA in $2^{O(n^2 k^3 \log(n^2 k^3))}$ | `Determinization.lean` | `exists_dpa_of_saturated_fdfa` |
| Lemma 3 (`lem:FdfaForLn`, `main.tex:653-670`): saturated FDFA of size `(n+1, n^2)` for $L_n$ | `LangL.lean` | `langL`, `fdfaForL`, `size_fdfaForL`, `characterizes_fdfaForL`, `isSaturated_fdfaForL` |
| Lemma 4 (`lem:DpaForLn`, `main.tex:675-820`): every DPA for $L_n$ has at least $2^{n-1}$ states | `LowerBounds.lean` | `card_dpa_langL_ge` |
| Theorem 10 (`main.tex:822-827`): exponential succinctness gap between saturated FDFAs and DPAs | `LowerBounds.lean` | `fdfa_vs_dpa_exponential_gap` |
| Remark 1 (`rem:FdfaToRabinAndStreett`, `main.tex:829-833`): exponential lower bounds for DRA, DSA, and DMA | `LowerBounds.lean` | `card_dra_langL_ge`, `card_dsa_langL_ge`, `exists_one_state_dra_langL_one`, `exists_one_state_dsa_langL_one`, `mullerWitnessDBA`, `card_dma_accept_ge` |

## Upstream Libraries Reused

- **`Mathlib`**: finite-type combinatorics (`Fintype`, `Finset`, `Equiv.Perm`), `Language`, `Filter.Frequently`, `Nat.log`, and `Set.ncard`.
- **`Cslib`**: `Cslib.Automata.DA`, `Cslib.Automata.DA.FinAcc`, `Cslib.Automata.DA.Buchi`, `Cslib.Automata.DA.Muller`, `Cslib.Automata.NA.Buchi`, `Cslib.Automata.Acceptor`, `Cslib.Automata.ωAcceptor`, `Cslib.FLTS`, `Cslib.ωSequence`, and `Cslib.ωLanguage`.
- **`CslibFrontier`**: multi-tape Turing machine complexity classes (`Cslib.Complexity.L`, `Cslib.Complexity.NL`, `Cslib.Complexity.PSPACE`, `LogSpaceComplete`, `ComputableInLogSpace`, `ComputableInPolyTime`, `ComputableInTimeAndSpace`), `CounterProgram` log-space compilation, finite-state `Transducer`, `STCON` `NL`-completeness, Immerman–Szelepcsényi (`compl_mem_NL`), and Savitch's theorem (`exists_polyBounded_space_savitch`).

## Formalization Notes

- **Remark 1 (`rem:FdfaToRabinAndStreett`, `main.tex:829-830`, `arXiv:1612.08154`) — `n = 1` boundary for the $2^{n/2}$ DRA/DSA bound**: Remark 1 notes that adapting the induction of Lemma 4 in steps of $+2$ yields a deterministic Rabin or Streett automaton of size at least $2^{n/2}$ for $L_n$. In Lean, `card_dra_langL_ge` proves `2 ^ ((n + 1) / 2) ≤ |Q|` (hence `2 ^ n ≤ |Q| ^ 2`) and `card_dsa_langL_ge` proves `3 * 2 ^ ((n - 2) / 2) ≤ |Q|` (hence `2 ^ n ≤ |Q| ^ 2`) for all `n ≥ 2`. The hypothesis `2 ≤ n` is sharp for the inequality $|Q| \ge 2^{n/2}$: at $n = 1$, $L_1 = \{1^\omega\}$ is recognized by a single-state DRA (`exists_one_state_dra_langL_one`) and a single-state DSA (`exists_one_state_dsa_langL_one`), where $|Q|^2 = 1 < 2 = 2^1$.

## Module Structure

- `Papers/arxiv_1612_08154.lean`: root umbrella module re-exporting all 16 submodules.
- `Papers/arxiv_1612_08154/Defs.lean`: core definitions (Definitions 1–2, deterministic $\omega$-automata, normalization, Figure 1).
- `Papers/arxiv_1612_08154/BooleanOps.lean`: semantic complementation, Lemma 1, product intersection/union, bounded non-emptiness and unsaturation cycle characterizations.
- `Papers/arxiv_1612_08154/Translations.lean`: Theorems 6, 7, 9, Lemma 2, and the saturated-FDFA-to-$\omega$-regular direction of Theorem 5.
- `Papers/arxiv_1612_08154/PitermanTree.lean` & `Determinization.lean`: Piterman's NBA-to-DPA determinization, Theorem 5, Proposition 3, and Proposition 4.
- `Papers/arxiv_1612_08154/MichelLowerBound.lean`: Michel's NBA family and Theorem 8.
- `Papers/arxiv_1612_08154/LangL.lean` & `LowerBounds.lean`: witness family $L_n$, Lemma 3, Lemma 4, Theorem 10, and Remark 1 (DRA, DSA, DMA).
- `Papers/arxiv_1612_08154/ComplexityEnc.lean` & `ComplexityProd.lean`: concrete `FinFDFA` encoding, Theorem 1 (zero-space complementation), and Theorem 2 (log-space union/intersection).
- `Papers/arxiv_1612_08154/ComplexityMem.lean`: Proposition 1 (deterministic log-space membership).
- `Papers/arxiv_1612_08154/ComplexityNLGraph.lean`, `ComplexityNLMem.lean`, & `ComplexityNL.lean`: Theorem 3 and Proposition 2 (`NL`-completeness of non-emptiness, emptiness, universality, containment, and equality).
- `Papers/arxiv_1612_08154/ComplexityPSPACEGraph.lean` & `ComplexityPSPACE.lean`: Savitch configuration graph and Theorem 4 (`PSPACE` membership of FDFA saturation).
