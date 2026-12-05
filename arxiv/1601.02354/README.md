# Cospectral Lifts of Graphs (`arXiv:1601.02354v1`)

Lean 4 formalization of **F. Ramezani**, *"Cospectral lifts of graphs"*, `arXiv:1601.02354v1`
(2016). Every definition, lemma, theorem, corollary, and concrete example in the preprint is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems or unproved hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies in F. Ramezani,
*"Cospectral lifts of graphs"*, `arXiv:1601.02354v1` (`liftcospec.tex`), along with the
corresponding Lean counterexamples and amended statements in
`namespace Papers.arxiv_1601_02354`.

---

### 1. Corollary 1 (`liftcospec.tex`, Section 3.1, lines 324–327, `arXiv:1601.02354v1`)

- **Compiled source statement**:
  > *"The following constraints on the variables $r, u, v, \ldots, z, r_1, u_1, v_1, \ldots, z_1$
  > will give cospectral lifts of the graphs $G$ and $H$:
  > $z = \frac{v y}{w},\; u_1 = y_1 = x,\; w_1 = r_1 = v,\; z_1 = w$."*
- **Note**:
  The printed list of constraints leaves $v_1$ (the eigenvalue parameter on edge $\{1, 3\}$ of $H$,
  `baseHEdge02` in $0$-indexed coordinates) unconstrained. Substituting
  $u_1 = y_1 = x$, $w_1 = r_1 = v$, and $z_1 = w$ into the right-hand side of the second condition
  of Theorem 3 gives
  $$\frac{y_1 r_1}{z_1} + \frac{z_1}{y_1 r_1} + \frac{u_1 w_1}{v_1} + \frac{v_1}{u_1 w_1}
    = \left(\frac{x v}{w} + \frac{w}{x v}\right) + \left(\frac{x v}{v_1} + \frac{v_1}{x v}\right),$$
  which equals $2\left(\frac{x v}{w} + \frac{w}{x v}\right)$ only when
  $\frac{x v}{v_1} + \frac{v_1}{x v} = \frac{x v}{w} + \frac{w}{x v}$ (in particular when
  $v_1 = w$, which is the group-element specialization used in Example 1 where
  $s'(1, 3) = \mathrm{id} = s(2, 4)$). Without constraining $v_1$, Abelian signatures satisfying all
  printed equalities of Corollary 1 need not produce cospectral lifts.
- **Lean counterexamples**:
  - `Papers.arxiv_1601_02354.not_areCospectral_cor1CounterSig`
    (`Papers/arxiv_1601_02354/MainResult.lean`): over $\mathrm{Gr} = \mathbb{Z}_2$
    (`Multiplicative (ZMod 2)`), setting $s \equiv 1$ on $G$ and $s'(1, 3) = 1 \in \mathbb{Z}_2$
    with $s' = 0$ on all other edges of $H$ satisfies every printed equation of Corollary 1 for all
    characters $\psi$ of $\mathbb{Z}_2$, yet
    $\chi(A(G(s)), 2) = 2025 \neq 945 = \chi(A(H(s')), 2)$, so $G(s)$ and $H(s')$ are not
    cospectral.
  - `Papers.arxiv_1601_02354.not_areCospectral_cor1CounterSigZMod3`
    (`Papers/arxiv_1601_02354/MainResult.lean`): the analogous $3$-Abelian lift over $\mathbb{Z}_3$
    (`Multiplicative (ZMod 3)`, matching the lift order $k = 3$ of Example 1) satisfies all printed
    constraints of Corollary 1 for every character $\psi$ of $\mathbb{Z}_3$, yet
    $\chi(A(G(s)), 2) = -91125 \neq -32805 = \chi(A(H(s')), 2)$.
- **Formalized statement**:
  - `Papers.arxiv_1601_02354.baseG_baseH_groupLift_areCospectral_of_constraints`
    (`Papers/arxiv_1601_02354/MainResult.lean`): adding the missing constraint $v_1 = w$ yields
    cospectral Abelian lifts $G(s)$ and $H(s')$, instantiated on the non-degenerate $18$-vertex
    $\mathbb{Z}_3$-lifts of Example 1 in `Papers.arxiv_1601_02354.ex1AbelianLift_areCospectral`.

---

### 2. Example 1 (`liftcospec.tex`, Section 3.1, lines 328–363, `arXiv:1601.02354v1`)

- **Compiled source statement**:
  > *"In the graphs $G$ and $H$ the following signatures have the condition stated in Theorem 3.
  > Hence the graphs $G(s)$ and $H(s')$ are cospectral... $s(4, 5) = (1, 2, 3),\, s(5, 6) = (1, 2)$."*
- **Note**:
  Theorem 3 applies to $k$-Abelian signatures (into an Abelian group $\mathrm{Gr}$ whose
  right-regular permutation matrices commute and admit a common eigenbasis). In Example 1, all edge
  labels lie in the cyclic subgroup $\langle (1, 2, 3) \rangle \cong \mathbb{Z}_3 \le S_3$ except
  $s(5, 6) = (1, 2)$, which is a transposition in $S_3$ that does not commute with
  $s(4, 5) = (1, 2, 3)$. Consequently, $s$ takes values in the non-abelian group $S_3$ rather than
  an Abelian group of order $3$, so Theorem 3 cannot be applied directly to $s$ without first
  untwisting the pendant edge $\{5, 6\}$. In addition, the printed $18 \times 18$ matrix
  $A(H(s'))$ uses a non-standard vertex ordering that permutes fiber coordinates (including swapping
  rows across fibers $5$ and $6$).
- **Lean verification and resolution** (`Papers/arxiv_1601_02354/Examples.lean`):
  - `Papers.arxiv_1601_02354.not_commute_perm12_perm123`: proves $(1, 2)$ and $(1, 2, 3)$ do not
    commute in `Equiv.Perm (Fin 3)`.
  - `Papers.arxiv_1601_02354.ex1LiftGIsoAbelian` and
    `Papers.arxiv_1601_02354.ex1LiftHIsoAbelian`: because $\{5, 6\}$ is a pendant edge of $G$,
    relabeling the fiber over vertex $6$ by $(1, 2)$ gives an explicit graph isomorphism from $G(s)$
    to the genuine $\mathbb{Z}_3$-Abelian lift `baseG.groupLift ex1AbelianSigG` with
    $s_{\mathrm{ab}}(5, 6) = \mathrm{id}$.
  - `Papers.arxiv_1601_02354.ex1AbelianLift_areCospectral`,
    `Papers.arxiv_1601_02354.ex1LiftG_areCospectral_ex1LiftH`, and
    `Papers.arxiv_1601_02354.charpoly_printedMatrixG_eq_printedMatrixH`: deduce via repaired
    Corollary 1 that $G(s)$ and $H(s')$ — as well as both printed $18 \times 18$ matrices
    (`adjMatrix_ex1LiftG_reindex_eq_printedMatrixG`,
    `adjMatrix_ex1LiftH_reindex_eq_printedMatrixH`) — are indeed cospectral and non-isomorphic
    (`isEmpty_iso_ex1LiftG_ex1LiftH`).

## Source & Attribution

- **Title**: *Cospectral lifts of graphs*
- **Author(s)**: F. Ramezani
- **Copyright**: Copyright © 2016 F. Ramezani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1601.02354 (`arXiv:1601.02354v1`); arXiv math.CO (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

All paper-specific declarations reside in `namespace Papers.arxiv_1601_02354` and build on general
spectral-lift infrastructure in `PaperLib.Combinatorics.SpectralGraph.AbelianLift`
(`Matrix.rightRegPermMatrix`, `Matrix.rightRegCharBasis`, `TauCeti.SerreGraph.derivedGraph`,
`SimpleGraph.permLift`, `SimpleGraph.groupLift`, and `SimpleGraph.constGroupLift`).

Note on figures in `liftcospec.tex`:
- **Section 2, Figure 1 (lines 135–152)** is drawn inline with LaTeX `\put`/`\line` commands and is
  formalized directly (`fig1Base`, `fig1Sig`, `fig1LiftIsoCycleEight`).
- **Section 3.1, Figure 1 (`ax2.pdf`, line 256)** depicts the labeled `6`-vertex base graphs $G$
  and $H$, matching entry-for-entry their parameterized $6 \times 6$ fiber matrices
  $A(G)_{\mathbf{x}}$ and $A(H)_{\mathbf{x}}$ on lines 267–281 (`baseG`, `baseH`).

### Section-to-Module Mapping

| Paper section (`liftcospec.tex`) | Module | Highlighted Lean declarations |
|:--- |:--- |:--- |
| Section 2: Ordered edges, $k$-Abelian lifts, constant lifts $G_g$, and Figure 1 (lines 114–152) | `Papers/arxiv_1601_02354/Preliminaries.lean` | `SimpleGraph.OrderedEdge`, `SimpleGraph.groupLift`, `SimpleGraph.constGroupLift`, `fig1Base`, `fig1BaseIsoCycleFour`, `fig1Sig`, `fig1Lift`, `fig1LiftIsoCycleEight` |
| Section 2: Lemma 1 — right-regular permutation representation $g \mapsto P_g$ (lines 155–168) | `Papers/arxiv_1601_02354/Preliminaries.lean` | `Matrix.rightRegPermMatrix`, `permMatrixGLHom`, `permMatrixGLHom_apply` |
| Section 2: Theorem 1 — Mohar–Tayfeh-Rezaie multigraph lift spectrum (lines 176–186) | `Papers/arxiv_1601_02354/Preliminaries.lean` | `multigraph_lift_charpoly_roots_eq_sum`, `multigraph_lift_charpoly_roots_eq_charBasis_sum` |
| Section 3: Theorem 2, Lemma 2, and Lemma 3 (lines 192–244) | `Papers/arxiv_1601_02354/MainResult.lean` | `spectrumMultiset_groupLift_eq_fiber_sum`, `spectrumMultiset_cyclicLift_eq_sum`, `eigenvalue_permMatrix_pow_card_eq_one`, `areCospectral_constGroupLift_of_isSymm` |
| Section 3.1: $6$-vertex cospectral pair $G, H$, fiber characteristic polynomials, and Theorem 3 (lines 252–323) | `Papers/arxiv_1601_02354/MainResult.lean` | `baseG`, `baseH`, `baseG_areCospectral_baseH`, `isEmpty_iso_baseG_baseH`, `fiberMatrixG_charpoly`, `fiberMatrixH_charpoly`, `inv_sum_eq_two_iff_div_eq`, `baseG_baseH_groupLift_areCospectral` |
| Section 3.1: Corollary 1 — repaired constraint system and counterexamples (lines 324–327) | `Papers/arxiv_1601_02354/MainResult.lean` | `baseG_baseH_groupLift_areCospectral_of_constraints`, `not_areCospectral_cor1CounterSig`, `not_areCospectral_cor1CounterSigZMod3` |
| Section 3.1: Example 1 — $18$-vertex cospectral non-isomorphic $3$-lifts and printed matrices (lines 328–363) | `Papers/arxiv_1601_02354/Examples.lean` | `not_commute_perm12_perm123`, `ex1LiftGIsoAbelian`, `ex1LiftHIsoAbelian`, `ex1AbelianLift_areCospectral`, `ex1LiftG_areCospectral_ex1LiftH`, `isEmpty_iso_ex1LiftG_ex1LiftH`, `adjMatrix_ex1LiftG_reindex_eq_printedMatrixG`, `adjMatrix_ex1LiftH_reindex_eq_printedMatrixH`, `charpoly_printedMatrixG_eq_printedMatrixH` |
