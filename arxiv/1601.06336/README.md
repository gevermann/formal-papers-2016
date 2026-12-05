# Strong $3$-Commutativity Preserving Maps on Standard Operator Algebras

Lean 4 formalization of Meiyun Liu and Jinchuan Hou, *"Strong $3$-Commutativity Preserving Maps on Standard Operator Algebras"* (`arXiv:1601.06336v1`, source in `main.tex`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:1601.06336v1`).

### 1. Single Intermediate Orthogonal Rank-One Idempotent in Step 5 (`main.tex:650-652`)

- **Source location**: Section 2, Step 5 (`main.tex:649-654` of `arXiv:1601.06336v1`).
- **Compiled claim**:
  > *"In fact, for any rank one idempotent operators $P, Q$, as $\dim X \ge 3$, there exists rank-1 idempotent $R$ such that $PR = RP = QR = RQ = 0$."*
- **Issue**: This intermediate assertion is false when $\dim X = 3$ (and whenever $\ker P \cap \ker Q \subseteq \operatorname{ran} P + \operatorname{ran} Q$). Any rank-one idempotent $R = w \otimes g$ ($w \ne 0$, $g(w) = 1$) satisfying $PR = QR = 0$ must have $w \in \ker P \cap \ker Q$, while $RP = RQ = 0$ forces $\operatorname{ran} P + \operatorname{ran} Q \subseteq \ker g$. When $\ker P \cap \ker Q \subseteq \operatorname{ran} P + \operatorname{ran} Q$, this implies $g(w) = 0$, contradicting $g(w) = 1$.
- **Compiling counterexample**: [`not_single_orthogonal_rankOneIdempotent_fin3`](Papers/arxiv_1601_06336/DimGeThree.lean) (`Papers/arxiv_1601_06336/DimGeThree.lean`) exhibits concrete rank-one idempotents $P = e_0 \otimes f_P$ and $Q = e_1 \otimes f_Q$ on the $3$-dimensional real Banach space `Fin 3 → ℝ` (with $e_0 = (1,0,0)$, $e_1 = (0,1,0)$, $f_P(w) = w_0 + w_1 + w_2$, $f_Q(w) = w_0 + w_1 + 2w_2$) in the standard operator algebra $\mathcal{B}(\mathbb{R}^3)$ (`⊤`), and proves under all standing hypotheses of Step 5 that no rank-one idempotent $R$ satisfies $PR = RP = QR = RQ = 0$.
- **Formalization**: Theorem 1.1 and the Step 5 conclusion `idempScalar P = idempScalar Q` (`main.tex:652-654`) remain completely valid. [`exists_rankOneIdempotent_chain_of_three_le_rank`](Papers/arxiv_1601_06336/DimGeThree.lean) proves that whenever `3 ≤ Module.rank 𝕜 X`, any two rank-one idempotents $P, Q \in \mathcal{A}$ are linked by a two-step orthogonal chain of rank-one idempotents $R_1, R_2 \in \mathcal{A}$ satisfying
  $$P R_1 = R_1 P = R_1 R_2 = R_2 R_1 = R_2 Q = Q R_2 = 0.$$
  Applying Step 4 (`step_4_ortho`) three times yields $\lambda_P = \lambda_{R_1} = \lambda_{R_2} = \lambda_Q$ (`idempScalar_eq_of_three_le_rank`), closing Step 5 without weakening Theorem 1.1.

## Source & Attribution

- **Title**: *Strong $3$-Commutativity Preserving Maps on Standard Operator Algebras*
- **Author(s)**: Meiyun Liu, Jinchuan Hou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1601.06336 (`arXiv:1601.06336v1`, formalized from `arXiv:1601.06336v1`); arXiv math.FA, math.OA (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Profile

- **Axioms**: Every definition and theorem in this formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). In particular, the Fong–Sourour operator equation (`lemma_2_1_*`, cited from `[FS]` in Section 2) is proved directly in Lean rather than axiomatized.
- **Main theorem (`theorem_1_1`, `theorem_1_1_general`)**: Formalizes Theorem 1.1 (`main.tex:126-133`) for any surjective map $\Phi : \mathcal{A} \to \mathcal{A}$ on a standard operator algebra $\mathcal{A} \subseteq \mathcal{B}(X)$ over a real or complex Banach space $X$ with $\dim X \ge 2$ (`[RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]`, `2 ≤ Module.rank 𝕜 X`), as well as the generalized form `theorem_1_1_general` over any topological field `𝕜` of characteristic zero and topological vector space `X` with `SeparatingDual 𝕜 X` (without requiring `[CompleteSpace X]`).
- **Complete proof chain**: Formalizes all definitions, Lemma 2.1, Lemma 2.2, Lemma 2.3, Step 1, Step 2, Step 3 (Claims 3.1–3.3 and corner reduction), Step 4 (rank-one, orthogonal rank-one pair, and rank-`≤ 2` nilpotent vanishing), Step 5 (`dim X ≥ 3`), and Step 6 (`dim X = 2`, Claims 6.1–6.3), together with non-vacuity witnesses on a proper infinite-dimensional standard operator subalgebra $\mathbb{C}\cdot I + \mathcal{F}(\ell^2)$ (`witness_l2NatComplex_properSubalgebra`) and on `Fin 2 → ℝ` (`witness_fin2_real`).
- **Source proof note**: Step 5 (`main.tex:650-652`) asserts the existence of a single rank-one idempotent simultaneously orthogonal to two given rank-one idempotents when $\dim X \ge 3$; this intermediate claim has a counterexample formalized in `not_single_orthogonal_rankOneIdempotent_fin3` and repaired without changing Theorem 1.1 via a two-step orthogonal chain `P ⊥ R₁ ⊥ R₂ ⊥ Q` (`exists_rankOneIdempotent_chain_of_three_le_rank`). See `## Formalization Notes`.
- **Exclusions**: The open prime-ring / general-$k$ conjecture mentioned as motivation in Section 1 (`main.tex:104-112`) is not a result of the paper and is not formalized.

## Module Map

All declarations lie strictly inside `namespace Papers.arxiv_1601_06336` and reuse `ContinuousLinearMap.finiteRankTwoSidedIdeal` and `SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero` from `PaperLib.Analysis.OperatorIdeal.FiniteRank` and corner idempotents from `TauCeti.RingTheory.Idempotents.Corner.Basic`.

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1601_06336/Defs.lean) | `kCommutator`, `IsStrongKCommutativityPreserving`, `IsStrongThreeCommutativityPreserving`, sufficiency direction (`isStrongThreeCommutativityPreserving_of_smul_add_algebraMap`), `squareZeroSet`, `IsStandardOperatorAlgebra`, `IsRankOneIdempotent`. |
| [`Lemmas.lean`](Papers/arxiv_1601_06336/Lemmas.lean) | `lemma_2_1_clm_right`, `lemma_2_1_clm_left`, `lemma_2_1_clm_two_term`, `lemma_2_1_right`, `lemma_2_1_left`, `lemma_2_1_two_term`, `lemma_2_2`, `lemma_2_3`, `step_1`, `step_2_center`, `step_2_squareZero`. |
| [`PeirceCorner.lean`](Papers/arxiv_1601_06336/PeirceCorner.lean) | `isIdempotentElem_not_add_squareZero`, `peirce_decomp_unique`, `lemma_2_3_corner`, `claim_3_1`, `peirce_sum_four`, `peirce_sq_blocks`, `peirce_cube_blocks`, `peirce_triangular_eq`. |
| [`PeirceDiagonalization.lean`](Papers/arxiv_1601_06336/PeirceDiagonalization.lean) | `claim_3_2`, `step_3_single`, `claim_3_3`, `step_3`, `idempScalar`, `idempShift`, `idempNil`, `idemp_eq`, `idemp_eq_unique`, `idempScalar_one_sub`, `idempNil_one_sub`. |
| [`Idempotents.lean`](Papers/arxiv_1601_06336/Idempotents.lean) | `step_4_rankOne`, `step_4_ortho`, `step_4_rankTwo`, `step_4_rankLeTwo`. |
| [`DimGeThree.lean`](Papers/arxiv_1601_06336/DimGeThree.lean) | `not_single_orthogonal_rankOneIdempotent_fin3`, `exists_rankOneIdempotent_chain_of_three_le_rank`, `idempScalar_eq_of_three_le_rank`, `step_5`. |
| [`DimTwo.lean`](Papers/arxiv_1601_06336/DimTwo.lean) | `matUnit`, `claim_6_1`, `claim_6_2`, `claim_6_3`, `step_6`. |
| [`Main.lean`](Papers/arxiv_1601_06336/Main.lean) | `theorem_1_1_general`, `theorem_1_1`, `witness_l2NatComplex_properSubalgebra`, `witness_fin2_real`. |
