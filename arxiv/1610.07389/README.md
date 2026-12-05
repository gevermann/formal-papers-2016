# Transforming a matrix into a standard form (`arXiv:1610.07389v1`)

Lean 4 formalization of Akihiro Munemasa and Pritta Etriana Putri, *"Transforming a matrix into a
standard form"* (`arXiv:1610.07389v1`), proving every definition, algorithm, counterexample, lemma,
theorem, and corollary in `main.tex` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

This section records minor boundary discrepancies observed in `main.tex`
(Akihiro Munemasa and Pritta Etriana Putri, *"Transforming a matrix into a standard form"*,
`arXiv:1610.07389v1`) together with formally verified counterexamples under standard Lean axioms
and the sharp amended statements proved in `Papers.arxiv_1610_07389`.

### 1. Strict `<` vs. weak `≤` in lexicographical row order (`main.tex`, Section 1, line 102)

- **Source statement** (`main.tex`, lines 100–102): After defining
  both strict (`<`) and non-strict (`≤`) lexicographical comparison of row vectors, line 102 writes:
  "If $\boldsymbol{a}_1, \ldots, \boldsymbol{a}_m$ are row vectors of a matrix $A \in T_0^{m \times n}$
  and $\boldsymbol{a}_1 < \cdots < \boldsymbol{a}_m$, then we say that the rows of $A$ are in
  *lexicographical order*."
- **Note**: With strict `<`, Theorem 2.3 (lines 331–336) fails for matrices
  having duplicate rows that cannot be separated by monomial transformations. In particular:
  - `Papers.arxiv_1610_07389.not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_zero`: for any
    $m \ge 2$, the zero matrix $0 \in T_0^{m \times n}$ is monomially equivalent only to $0$, whose
    rows are equal and hence cannot be strictly increasing.
  - `Papers.arxiv_1610_07389.not_exists_isMonomialEquiv_hasRowsStrictLexOrdered_ones_bot`: for any
    nontrivial commutative ring $R$ and the trivial unit subgroup $T = \{1\} \le R^\times$, the
    nonzero $2 \times 1$ all-ones matrix $J = \begin{bmatrix} 1 \\ 1 \end{bmatrix} \in T_0^{2 \times 1}$
    is fixed by every monomial $T_0$-matrix and therefore is not monomially equivalent to any matrix
    with strictly increasing rows.
- **Formalization**: Replace strict `<` by non-strict `≤` ($\boldsymbol{a}_1 \le \cdots \le \boldsymbol{a}_m$,
  `HasRowsLexOrdered`), matching the paper's own proofs of Lemma 2.1 (`main.tex`, lines 206–213,
  which allow repeated equal rows in $A_1$) and Lemma 2.2. Moreover, for every unit weighing matrix
  of positive weight $w > 0$, pairwise orthogonality of rows (`IsUnitWeighingMatrix.row_injective_of_pos_weight`)
  guarantees distinct rows, so weak `(S4)` automatically strengthens to strict `(S4)`
  (`HasRowsStrictLexOrdered`) in Corollary 2.4
  (`Papers.arxiv_1610_07389.exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm`).

### 2. Zero matrix $W = 0$ under `(S3)` vs. `(S3)'` (`main.tex`, Section 1, lines 104–113; Section 2, line 193 & lines 331–343)

- **Source statement** (`main.tex`, lines 110, 190–194, 331–343):
  Condition `(S3)` requires the first row to be "ones followed by zeros", and Section 2 (line 193)
  explicitly notes that `(S3)'` ("the first nonzero row is ones followed by zeros") is strictly
  weaker than `(S3)` — hence `(S3)` requires at least one leading $1$ in the first row when $m > 0$
  (`IsOnesFollowedByZeros` with $1 \le k \le n$). Theorem 2.3 (line 332) states that *every* matrix
  in $T_0^{m \times n}$ is equivalent to a matrix in standard form, and Corollary 2.4 (line 339)
  states the same for *every* unit weighing matrix (without excluding $W = 0$ / weight $w = 0$).
- **Note**: For any nontrivial commutative ring $R$ and $m > 0$, the zero matrix
  $W = 0 \in T_0^{m \times n}$ (and similarly the weight-$0$ unit weighing matrix $0 \in \mathbb{C}^{n \times n}$
  for $n > 0$) is monomially equivalent only to $0$, whose first row has no $1$ entry and therefore
  does not satisfy `(S3)` with $k \ge 1$. This is formally proved in
  `Papers.arxiv_1610_07389.not_exists_isMonomialEquiv_isStandardForm_zero`.
- **Formalization**:
  - For **all** $W \in T_0^{m \times n}$ (including $W = 0$), Lemma 2.2 produces a monomially
    equivalent matrix in weak standard form `(S1), (S2), (S3)', (S4)`
    (`Papers.arxiv_1610_07389.exists_isMonomialEquiv_isWeakStandardForm` and
    `Papers.arxiv_1610_07389.exists_isMonomialEquiv_unitWeighingMatrix_isWeakStandardForm`).
  - For every **nonzero** $W \in T_0^{m \times n}$ (and every unit weighing matrix of **positive
    weight** $w > 0$), $\max(T_0) = 0$ and `(S4)` force the first row to be nonzero, so `(S3)'`
    upgrades automatically to `(S3)` (`IsWeakStandardForm.isStandardForm_of_ne_zero`), giving full
    standard form `(S1)–(S4)` (`Papers.arxiv_1610_07389.exists_isMonomialEquiv_isStandardForm` and
    `Papers.arxiv_1610_07389.exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm`).

## Source & Attribution

- **Title**: *Transforming a matrix into a standard form*
- **Author(s)**: Akihiro Munemasa, Pritta Etriana Putri
- **Copyright**: Copyright © 2016 Akihiro Munemasa, Pritta Etriana Putri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1610.07389 (`arXiv:1610.07389v1`); arXiv math.CO (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Boundary refinements**: Two minor edge-case discrepancies in `main.tex` (the literal strict
  `<` typo in the row-ordering prose on line 102, and the zero matrix $W = 0$ under `(S3)` vs.
  `(S3)'` in Theorem 2.3 / Corollary 2.4) are documented with formal counterexamples and sharp
  repairs in [Formalization Notes](#formalization-notes). All downstream results are proved in full generality:
  weak standard form `(S1), (S2), (S3)', (S4)` holds unconditionally for all $W \in T_0^{m \times n}$,
  full standard form `(S1)–(S4)` holds for every nonzero $W \in T_0^{m \times n}$, and for every
  unit weighing matrix of positive weight $w > 0$ full standard form holds together with *strict*
  lexicographical row ordering.

## Module Map

All declarations live inside `namespace Papers.arxiv_1610_07389` across the following modules:

| Module | Contents |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_1610_07389/Defs.lean) | $T_0 = T \cup \{0\}$, `IsTZeroLinearOrder` ($\min(T_0) = 1$, $\max(T_0) = 0$), `defaultTZeroLinearOrder`, `RowLexLT`/`RowLexLE`, `(S1)–(S4)` & `(S3)'`, `IsStandardForm` (Def. 1.1), `IsWeakStandardForm`, $\mathbb{P}_m, \mathbb{D}_m, \mathbb{M}_m$, `monomialTMatrices_eq_perm_mul_diag`, `IsMonomialEquiv` (Def. 1.2) |
| [`WeighingMatrix.lean`](Papers/arxiv_1610_07389/WeighingMatrix.lean) | `unitCircleSubgroup` ($S^1 \le \mathbb{C}^\times$), bridge to `PaperLib.Matrix.IsGeneralizedPermutation`, `unitCircleLinearOrder`, `IsUnitWeighingMatrix`, `IsUnitHadamardMatrix` (bridged to `Matrix.IsHadamard`), `IsClassicalWeighingMatrix`, unitary monomial invariance, row injectivity for $w > 0$ |
| [`Counterexample.lean`](Papers/arxiv_1610_07389/Counterexample.lean) | `fourthRootsSubgroup` and `fourthRootsLinearOrder` ($1 \prec -1 \prec i \prec -i \prec 0$), `IsAlgorithmC1Output` (Algorithm 1.3), `counterexampleW`, `counterexampleW2`, `counterexampleW4`, `counterexampleWStd`, and disproof of Algorithm 1.3 (Counterexample 1.4) |
| [`BlockHelpers.lean`](Papers/arxiv_1610_07389/BlockHelpers.lean) | Block-diagonal and row/column concatenation lemmas, lexicographical row sorting, and support-partition permutations |
| [`LemmaP1.lean`](Papers/arxiv_1610_07389/LemmaP1.lean) | `lemma_P1` (Lemma 2.1) |
| [`LemmaP2.lean`](Papers/arxiv_1610_07389/LemmaP2.lean) | `lemma_P2` (Lemma 2.2) |
| [`MainTheorem.lean`](Papers/arxiv_1610_07389/MainTheorem.lean) | Theorem 2.3, Corollary 2.4, boundary counterexamples (`## Formalization Notes`), and `standing_hypotheses_nonvacuous` |

## Claim-to-Formalization Correspondence

| Source (`main.tex`, `arXiv:1610.07389v1`) | Lean Declaration (`Papers.arxiv_1610_07389.*`) |
| --- | --- |
| Sec. 1, lines 84–89: $T_0$, unit weighing / unit Hadamard / classical weighing matrices | `unitSubgroupWithZero`, `TZero`, `tZeroMatrices`, `unitCircleSubgroup`, `IsUnitWeighingMatrix`, `IsUnitHadamardMatrix`, `isUnitHadamardMatrix_iff_isHadamard`, `IsClassicalWeighingMatrix` |
| Sec. 1, lines 93–102: total order $\prec$ on $T_0$ and row lexicographical order | `IsTZeroLinearOrder`, `defaultTZeroLinearOrder`, `RowLexLT`, `RowLexLE`, `HasRowsLexOrdered`, `HasRowsStrictLexOrdered` |
| Sec. 1, Definition 1.1 (lines 104–113): `(S1)–(S4)` standard form | `HasRowFirstNonzeroOne`, `HasColFirstNonzeroOne`, `HasFirstRowOnesZeros`, `HasRowsLexOrdered`, `IsStandardForm` |
| Sec. 1, lines 115–123: $\mathbb{P}_m, \mathbb{D}_m, \mathbb{M}_m = \mathbb{P}_m \mathbb{D}_m$ and Definition 1.2 (equivalence) | `permMatrices`, `diagTMatrices`, `monomialTMatrices`, `monomialTMatrices_eq_perm_mul_diag`, `IsMonomialEquiv` |
| Sec. 1, Algorithm 1.3 (lines 127–135) | `algStep1`, `algStep2`, `IsAlgStep3`, `IsAlgStep4`, `IsAlgorithmC1Output` |
| Sec. 1, Counterexample 1.4 (lines 139–181): $6 \times 6$ weight-$4$ counterexample | `fourthRootsSubgroup`, `fourthRootsLinearOrder`, `counterexampleW`, `isUnitWeighingMatrix_counterexampleW`, `algStep1_counterexampleW`, `algStep2_counterexampleW`, `isAlgorithmC1Output_counterexampleW4`, `not_isStandardForm_counterexampleW4`, `not_hasRowFirstNonzeroOne_of_isAlgorithmC1Output_counterexampleW`, `not_forall_isAlgorithmC1Output_isStandardForm`, `isMonomialEquiv_counterexampleW_std`, `isStandardForm_counterexampleWStd` |
| Sec. 2, lines 188–194: `(S3)'` weaker than `(S3)` | `HasFirstNonzeroRowOnesZeros`, `HasFirstRowOnesZeros.hasFirstNonzeroRowOnesZeros`, `IsWeakStandardForm` |
| Sec. 2, Lemma 2.1 (lines 196–277) | `lemma_P1` |
| Sec. 2, Lemma 2.2 (lines 279–328) | `lemma_P2` |
| Sec. 2, Theorem 2.3 (lines 331–336) | `exists_isMonomialEquiv_isWeakStandardForm`, `exists_isMonomialEquiv_isStandardForm`, `exists_isMonomialEquiv_isStandardForm_of_defaultOrder` |
| Sec. 2, Corollary 2.4 (lines 338–343) | `exists_isMonomialEquiv_unitWeighingMatrix_isWeakStandardForm`, `exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm`, `exists_isMonomialEquiv_unitWeighingMatrix_isStandardForm_canonical` |
