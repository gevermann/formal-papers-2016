# Proof of a Conjecture of Bergeron, Ceballos and Labbé

Lean 4 formalization of the paper *Proof of a conjecture of Bergeron, Ceballos and Labbé* by Alexander Postnikov and Darij Grinberg (`arXiv:1603.03138v6`, `bcl.tex`).

## Source & Attribution

- **Title**: *Proof of a conjecture of Bergeron, Ceballos and Labbé*
- **Authors**: Alexander Postnikov and Darij Grinberg
- **Source**: `arXiv:1603.03138v6` ([https://arxiv.org/abs/1603.03138](https://arxiv.org/abs/1603.03138)); dated October 25, 2017 (with corrections June 13, 2026); published in *New York Journal of Mathematics*, Vol. 23 (2017), pp. 1581–1610; compiled LaTeX source `bcl.tex`
- **Source Paper License**: Dedicated to the public domain under CC0 1.0 Universal ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The underlying source preprint is provided "as is" without warranties of any kind (see Section 4(b) of CC0 1.0 at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1603_03138/*.lean`) together with `README.md` is an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, motivating examples, and open conjectures in the compiled manuscript (`arXiv:1603.03138v6`, `bcl.tex`) are formalized inside `namespace Papers.arxiv_1603_03138` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no axiomatized external pillars:

- **Unconditional main results (Sections 1–5)**: Theorem 2.3 (color symmetry and color-pair parity for directed cycles in the reduced-expression graph $\mathcal{R}(w)$) and Theorem 4.2 (Equation (10), the subword-vector transformation under an elementary braid move) are proved unconditionally for an arbitrary Coxeter system `cs : CoxeterSystem M W`, strictly generalizing the paper's setting by removing finiteness assumptions on the index type `B` and the group `W`.
- **Open questions and conditional implication (Section 6)**: Conjecture 6.1 (`ExpressionCycleConjecture`) and Conjecture 6.2 (`SpinExtensionExactConjecture`, Equation (20)) are formalized as `Prop` predicates, together with unconditional exactness results for the presented spin extension `SpinExtension` and the conditional theorem `expressionColorParity_of_spinExtensionExactConjecture` showing that Conjecture 6.2 implies part (b) of Conjecture 6.1.

## Section-to-Module Mapping

| Paper section / items | Lean module | Key declarations (`Papers.arxiv_1603_03138.*`) |
|:--- |:--- |:--- |
| Section 1 (motivating examples in $S_4$, $S_5$, $S_n$) | `Papers/arxiv_1603_03138/Example.lean` | `permS4Example`, `permS5Example`, `s5ExampleCycleWord`, `s5ExampleClockwiseMove_counts`, `s5ExampleCycleMove_counts`, `permCoxeterSystem_simConj_iff`, `permCoxeterSystem_two_classes`, `card_quotient_permSimConjSetoid` |
| Sections 2–6 definitions (Definitions 2.1, 2.2, 3.1, 3.2, 3.4, 4.1) | `Papers/arxiv_1603_03138/Defs.lean` | `leftBraidWord`, `ReducedWord`, `IsBraidMoveAt`, `braidPairs`, `BraidColor`, `braidColorOp`, `conjBraidPairs`, `colorToConjClass`, `IsSimpleBraidMove`, `ReducedWordArc`, `ReducedWordCycle`, `ExpressionCycle`, `dihedralSubgroup`, `rhoWord`, `hasSubword`, `hasVec`, `coordSum` |
| Section 3 (Propositions 3.3, 3.6, 3.7; Definition 3.4) | `Papers/arxiv_1603_03138/Inversions.lean` | `rhoWord_nodup`, `rhoWord_swap_eq_reverse`, `leftInvSeq_eq_paper_formula`, `prop_Invsles_a`, `leftInvSeq_leftBraidWord`, `prop_Invsles_b`, `prop_has_a`, `prop_has_b` |
| Section 4 lemmas (Lemmas 4.3, 4.4) | `Papers/arxiv_1603_03138/DihedralLemmas.lean` | `mem_of_zpow_mul_mem`, `mem_of_pow_mul_mem`, `orderOf_mul_eq_of_mem_conj_dihedralSubgroup`, `orderOf_mul_eq_of_mem_dihedralSubgroup_conj` |
| Section 4 main identity (Theorem 4.2, Equation (10)) | `Papers/arxiv_1603_03138/HasVector.lean` | `hasVec_eq_sub_add_of_factor_reverse`, `hasVec_of_isSimpleBraidMove`, `exists_hasVec_eq_sub_add`, `exists_hasVec_eq_sub_add_of_reducedWordArc` |
| Sections 2 & 5 (Theorem 2.3) and non-vacuity | `Papers/arxiv_1603_03138/MainTheorem.lean` | `ReducedWordCycle.countColor_eq_countColor_op`, `ReducedWordCycle.even_countColorPair`, `ReducedWordCycle.thm_BCL`, `s5ExampleCycle`, `b2ExampleCycle` |
| Section 6 (Conjectures 6.1, 6.2; Equation (20)) | `Papers/arxiv_1603_03138/SpinExtension.lean` | `ExpressionColorSymmetry`, `ExpressionColorParity`, `ExpressionCycleConjecture`, `SpinExtension`, `spinProj`, `spinIncl`, `SpinExtensionExactConjecture`, `expressionColorParity_of_spinExtensionExactConjecture` |

## Non-Vacuity Witnesses

`Papers/arxiv_1603_03138/MainTheorem.lean` verifies joint satisfiability of the hypotheses of Theorem 2.3 on concrete non-degenerate Coxeter systems in both regimes:

1. **Self-opposite colors (`c = c^{\mathrm{op}}`)**: In $S_5$ (`TauCeti.permCoxeterSystem 5`), `s5ExampleCycle` realizes the 8-cycle on $w = (3, 2, 1, 5, 4)$ with two distinct self-opposite colors `s5AdjColor` (occurring `2` times) and `s5DistColor` (occurring `6` times); in `Example.lean`, `s5ExampleClockwiseMove_counts` matches the exact clockwise arc multiplicities stated in Section 1 of `bcl.tex`, and `s5ExampleCycleMove_counts` verifies the reverse orientation as well.
2. **Non-self-opposite colors (`c ≠ c^{\mathrm{op}}`)**: In $B_2 = I_2(4)$ (`(CoxeterMatrix.B 2).toCoxeterSystem`), `b2Color01` is proved distinct from `braidColorOp _ b2Color01` via a homomorphism to `Multiplicative (ZMod 2)` (`b2Color01_ne_op`), and `b2ExampleCycle` exhibits the 2-cycle `[0, 1, 0, 1] → [1, 0, 1, 0] → [0, 1, 0, 1]` with `countColor b2Color01 = 1`, `countColor (braidColorOp _ b2Color01) = 1`, and `countColorPair b2Color01 = 2`.
