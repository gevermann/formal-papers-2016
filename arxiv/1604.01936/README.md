# Degeneration of Fermat Hypersurfaces in Positive Characteristic (`arXiv:1604.01936v1`)

Lean 4 formalization of Thanh Hoai Hoang, *"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936v1`, `Thesis.tex`).

## Formalization Scope and Verification Status

- **Target namespace**: `Papers.arxiv_1604_01936`, comprising 19 modules under `Papers/arxiv_1604_01936/`.
- **Axioms and completeness**: Every compiled proposition, lemma, theorem, and corollary of `Thesis.tex` (`arXiv:1604.01936v1`) is formalized with zero `sorry` and zero custom or `megatheorem` axioms; all proofs depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement discrepancies repaired**:
  1. Theorem 1.5 `(i)-(ii)` (`Thesis.tex:95-98, 641, 643`) states $\delta = \delta^q$ and $d = \delta$ for $s \le n - 2$, whereas the matrix congruence yields $\delta = d^q$ for $d \in k^\times$. The literal statement is refuted for all $2 \le n$ and $s \le n - 2$ (`Papers.arxiv_1604_01936.exists_aut_not_literalAutTheoremCondition`, `Papers.arxiv_1604_01936.autTheorem_counterexample_witness_zmod2`), and the sharp repaired characterization (`Papers.arxiv_1604_01936.RepairedAutTheoremCondition`, `Papers.arxiv_1604_01936.mem_projHypersurfaceAut_normalFormMatrix_iff_repaired`, `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_iff_repaired`) is proved in full; see [Formalization Notes](#formalization-notes) below.
  2. Theorem 1.5 for $\mathrm{Aut}(X_{n-1})$ (`Thesis.tex:34, 83, 105`) lists only diagonal classes at $n = 1$, which characterizes the ideal/equation stabilizer `projHypersurfaceAut` for all $1 \le n$ (`Papers.arxiv_1604_01936.mem_projHypersurfaceAut_normalFormMatrix_sub_one_iff`) and the point-set stabilizer `projLocusStab` for all $2 \le n$ (`Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_sub_one_iff`), whereas at $n = 1$ ($X_0^1 = \{[1 : 0], [0 : 1]\}$, non-squarefree) `projLocusStab` also includes the anti-diagonal coset `[swapGL 0 1]` (`Papers.arxiv_1604_01936.exists_projLocusStab_not_hypersurfaceAut_one_zero`, `Papers.arxiv_1604_01936.autSubOne_n_eq_one_counterexample_witness_zmod2`, exact characterization `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_one_zero_iff`); see [Formalization Notes](#formalization-notes) below.

## Formalization Notes

1. **Statement discrepancy in Theorem 1.5 `(i)-(ii)` (`Thesis.tex:95-98, 641, 643`)**: The paper states $\delta = \delta^q \neq 0$ and $d = \delta$ for $s \le n - 2$, whereas the matrix congruence yields $\delta = d^q$ for $d \in k^\times$. Full details, counterexample theorems, and the repaired characterization appear in Note 1 below.
2. **Non-squarefree point-set stabilizer for $\mathrm{Aut}(X_{n-1})$ at $n = 1$ in Theorem 1.5 (`Thesis.tex:34, 83, 105`)**: At $n = 1$, $X_0^1 = \{[1 : 0], [0 : 1]\}$ ($x_1 x_0^q = 0$) is non-squarefree, so the point-set stabilizer `projLocusStab` also contains the anti-diagonal coset $[\mathrm{swapGL}\, 0\, 1]$, whereas the equation stabilizer `projHypersurfaceAut` matches the paper's diagonal formula for all $1 \le n$ and `projLocusStab` matches for $2 \le n$. Full details appear in Note 2 below.
3. **Typographical exponent in equation `(4)` (`Thesis.tex:639`)**: Equation `(4)` prints `{^t}\mathbf a^{(a)}` as a typographical slip for `{^t}\mathbf a^{(q)}` (matching condition `(v)` at `Thesis.tex:101`).
4. **Projective dimension notation in §5 (`Thesis.tex:686`)**: The source writes $\mathcal{P} \cong \mathbb{P}^{\binom{q+3}{2}}$ for the space of projective plane curves of degree $q + 1$. There are $\binom{q+3}{2}$ monomial coordinates (`card_planeCurveMonomial`), so the projective space $\mathcal{P}$ has projective dimension $\binom{q+3}{2} - 1$.

### 1. General-$s$ Automorphism Condition in Theorem 1.5 (`(i)-(ii)`)

- **Source location**: Theorem 1.5 `(i)-(ii)` (`Thesis.tex:95-98`) and the proof in §3 (`Thesis.tex:641, 643`), `arXiv:1604.01936v1`.
- **Compiled source claim**: For $2 \le n$, $0 \le s \le n - 2$, and a representative matrix
  $$M = \begin{pmatrix} T & {^t}\mathbf{a} & 0 \\ 0 & d & 0 \\ \mathbf{c} & e & 1 \end{pmatrix}$$
  with $[M] \in \mathrm{Aut}(X_s)$, condition `(i)` requires ${^t}T W'_s T^{(q)} = \delta W'_s$ with $\delta = \delta^q \neq 0$ (`Thesis.tex:96`), and condition `(ii)` requires $d = \delta$ (`Thesis.tex:98`), deduced in the proof (`Thesis.tex:643`) from equation `(2)` (`Thesis.tex:637`), even though equation `(6)` (`Thesis.tex:641`) yields $d^q = \delta$.
- **Note**: Because the bottom-right entry of $M$ is normalized to $1$ and the remaining entries satisfy ${^t}M W_s M^{(q)} = \delta W_s$, matching the $(n, n-1)$ entry forces $\delta = d^q$, not $\delta = d$ or $\delta = \delta^q$. In particular, for any $d \in k^\times$ with $d^q \neq d$ (which exists whenever $q = p^e > 1$ over an algebraically closed field $k$), choosing $\delta = d^q$ and diagonal $T = \mathrm{diag}(t_0, \dots, t_{n-2}) \in GL_{n-1}(k)$ satisfying $t_i^{q+1} = d^q$ for $i < s$ and $t_{n-2}^q d = d^q$ with $t_{j-1} t_j^q = d^q$ for $s \le j \le n - 2$ (and $\mathbf{a} = \mathbf{c} = 0$, $e = 0$) produces an element $[M] \in \mathrm{Aut}(X_s)$ whose normalized matrix has $d^q = \delta \neq d$. Thus the literal conditions $\delta = \delta^q$ and $d = \delta$ cut out only the proper subgroup $d \in \mathbb{F}_q^\times$ (`d^q = d`) rather than all of $\mathrm{Aut}(X_s)$.
- **Formalization & Repair** (`Papers/arxiv_1604_01936/Automorphisms.lean`):
  - **Literal predicate**: `Papers.arxiv_1604_01936.LiteralAutTheoremCondition` faithfully encodes conditions `(i)-(v)` as printed (`Thesis.tex:95-101`).
  - **Refutation under all standing hypotheses**: `Papers.arxiv_1604_01936.exists_aut_not_literalAutTheoremCondition` proves, under standard Lean axioms for every algebraically closed field $k$ of characteristic $p > 0$, every $q = p^e$ ($e > 0$), and all $2 \le n$ and $s \le n - 2$, that there exists $g \in \mathrm{PGL}_{n+1}(k)$ lying in both `projHypersurfaceAut` and `projLocusStab` of $X_s$ while failing `LiteralAutTheoremCondition`.
  - **Non-vacuity and concrete witness**: `Papers.arxiv_1604_01936.autTheorem_counterexample_witness_zmod2` exhibits explicit witnesses over $\overline{\mathbb{F}_2}$ (`AlgebraicClosure (ZMod 2)`, $p = 2, e = 1$) in both $(n, s) = (2, 0)$ and $(n, s) = (3, 1)$.
  - **Exact subgroup characterization**: `Papers.arxiv_1604_01936.literalAutTheoremCondition_iff_repaired_and_pow_eq` shows that `LiteralAutTheoremCondition` is equivalent to `RepairedAutTheoremCondition` together with $d^q = d$.
  - **Amended characterization**: `Papers.arxiv_1604_01936.RepairedAutTheoremCondition` replaces $\delta = \delta^q$ and $d = \delta$ by $\delta = d^q$ ($d \in k^\times$), and `Papers.arxiv_1604_01936.mem_projHypersurfaceAut_normalFormMatrix_iff_repaired` and `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_iff_repaired` establish both directions of the characterization of $\mathrm{Aut}(X_s)$ for all $2 \le n$ and $s \le n - 2$.

### 2. Non-Squarefree Point-Set Stabilizer for $\mathrm{Aut}(X_{n-1})$ at $n = 1$ (Theorem 1.5)

- **Source location**: Standing assumption $1 \le n$ (`Thesis.tex:34`), definition $\mathrm{Aut}(X_s) = \{g \in \mathrm{PGL}_{n+1}(k) \mid g(X_s) = X_s\}$ (`Thesis.tex:83`), and $\mathrm{Aut}(X_{n-1})$ (Theorem 1.5, `Thesis.tex:105`), `arXiv:1604.01936v1`.
- **Compiled source claim**: Without excluding $n = 1$, Theorem 1.5 states that $\mathrm{Aut}(X_{n-1})$ consists solely of the block-diagonal classes
  $$\left[\begin{array}{c|c|c} T_{n-1} & & \\ \hline & \beta & \\ \hline & & 1 \end{array}\right], \qquad {^t}T_{n-1}T_{n-1}^{(q)} = \beta^q I_{n-1}, \quad T_{n-1} \in \mathrm{GL}_{n-1}(k), \quad 0 \neq \beta \in k.$$
- **Note**: For $n \ge 2$, the hypersurface $X_{n-1}$ is irreducible and squarefree, so the ideal/equation stabilizer (`projHypersurfaceAut`) coincides with the point-set stabilizer (`projLocusStab`) and the diagonal block characterization holds verbatim. For $n = 1$ ($s = n - 1 = 0$), however, $W_0 = E_2$ defines the non-squarefree form $x_1 x_0^q = 0$ whose underlying projective locus in $\mathbb{P}^1(k)$ is the two-point set $X_0^1 = \{[1 : 0], [0 : 1]\}$. Under the ideal/equation stabilizer `projHypersurfaceAut`, Theorem 1.5 holds as stated (`[\mathrm{diag}(\beta, 1)]` for $\beta \in k^\times$). Under the literal point-set stabilizer `projLocusStab` (`Thesis.tex:83`), any projective transformation permuting $\{[1 : 0], [0 : 1]\}$ preserves $X_0^1$, so the anti-diagonal coset $[\mathrm{swapGL}\, 0\, 1] \cdot [\mathrm{diag}(\beta, 1)]$ (which sends $x_1 x_0^q$ to $\beta x_0 x_1^q$) lies in `projLocusStab` while lying outside `projHypersurfaceAut` and failing the diagonal form of `Thesis.tex:105`.
- **Formalization & Repair** (`Papers/arxiv_1604_01936/AutomorphismTopSubOne.lean`):
  - **Ideal/equation stabilizer (`1 ≤ n`)**: `Papers.arxiv_1604_01936.mem_projHypersurfaceAut_normalFormMatrix_sub_one_iff` establishes the paper's block-diagonal characterization of `projHypersurfaceAut` for all $1 \le n$.
  - **Point-set stabilizer (`2 ≤ n`)**: `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_sub_one_iff` establishes the exact block-diagonal characterization of `projLocusStab` for all squarefree cases $2 \le n$.
  - **Refutation at `n = 1`**: `Papers.arxiv_1604_01936.exists_projLocusStab_not_hypersurfaceAut_one_zero` (with standing-hypothesis witness `Papers.arxiv_1604_01936.autSubOne_n_eq_one_counterexample_witness_zmod2` over `AlgebraicClosure (ZMod 2)`, $p = 2, e = 1, n = 1$) proves under standard Lean axioms that $[\mathrm{swapGL}\, 0\, 1]$ lies in `projLocusStab`, lies outside `projHypersurfaceAut`, and is not of `autSubOneBlockGL` form.
  - **Exact `n = 1` repair**: `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_one_zero_iff` proves that at $n = 1$, `projLocusStab` is the union of the diagonal coset $[\mathrm{autSubOneBlockGL}\;\_\;T\;\beta]$ and the anti-diagonal coset $[\mathrm{swapGL}\, 0\, 1 \cdot \mathrm{autSubOneBlockGL}\;\_\;T\;\beta]$.

## Source & Attribution

- **Title**: *Degeneration of Fermat hypersurfaces in positive characteristic*
- **Author(s)**: Thanh Hoai Hoang
- **Copyright**: Copyright © 2016 Thanh Hoai Hoang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1604.01936 (`arXiv:1604.01936v1`); arXiv math.AG (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1604_01936/Defs.lean` | `frobMatrix`, `hermitianPoly`, `hermitianLocus`, `hermitianScheme`, `HermitianEquiv`, `projHypersurfaceAut`, `projLocusStab`, `shiftBlock` ($E_r$), `normalFormMatrix` ($W_s$) |
| `Papers/arxiv_1604_01936/FermatEquiv.lean` | Proposition 1.1 (§1, §4): four-way equivalence of full rank, smoothness, scheme isomorphism to the Fermat hypersurface, and $A \sim I_{n+1}$ |
| `Papers/arxiv_1604_01936/ProjectionGeometry.lean` | Decomposition $f_{W_s} = F_q x_n + F_{q+1}$ and unique singular point $P_0 = [0 : \dots : 0 : 1]$ |
| `Papers/arxiv_1604_01936/ProjectionFibers.lean` | Projection $\varphi : \mathbb{P}^n \setminus \{P_0\} \to \mathbb{P}^{n-1}$, invariant loci $H_s, V_s$, and fiber trichotomy (empty / singleton / punctured line) |
| `Papers/arxiv_1604_01936/ProjectionLoci.lean` | Identification of $V_n$, $V_{n-1}$, and $V_s$ ($s \le n - 2$) inside $\mathbb{P}^{n-1}$ |
| `Papers/arxiv_1604_01936/IrreducibilityAndComponents.lean` | Irreducibility and squarefreeness of $f_{W_s}$, `n = 1` point counts (`|X_0^1| = 2`, `|X_1^1| = 1`), and `n = 2` component structure |
| `Papers/arxiv_1604_01936/DistinctnessAndRationality.lean` | Distinctness half of Theorem 1.2 (`W_s ~ W_{s'} ↔ s = s'` and `PGL` distinctness) and Corollary 1.4 (`Scheme.IsRationalOver`) |
| `Papers/arxiv_1604_01936/MatrixBlockFamilies.lean` | Elementary block/Frobenius helpers, `blockMatrixG` ($G_{s,r}$), and Lemma 2.2 + Remark 2.3 |
| `Papers/arxiv_1604_01936/MatrixOddSteps.lean` | Block families `blockMatrixH` ($H_{s,r}$), `blockMatrixH'` ($H'_{s,r}$), Lemma 2.4, and Lemma 2.5 |
| `Papers/arxiv_1604_01936/MatrixReductionSteps.lean` | Block matrices `blockMatrixP` ($P_s$) and `blockMatrixB` ($B_s$), Lemma 2.7, and Remark 2.9 |
| `Papers/arxiv_1604_01936/MatrixReductionHelpers.lean` | Block diagonalization, column elimination, Frobenius-inverse, and rank helpers for Lemma 2.8 |
| `Papers/arxiv_1604_01936/MatrixReduction.lean` | Lemma 2.8, existence and uniqueness of normal forms Theorem 1.2, and projective equivalence iff Hermitian congruence |
| `Papers/arxiv_1604_01936/GenericRankN.lean` | Irreducibility of $\{A \mid \mathrm{rank}(A) = n\}$ and Corollary 1.3 (openness and density of the $W_{n-1}$ locus) |
| `Papers/arxiv_1604_01936/AutomorphismBlocks.lean` | Block matrix / `GL` constructors (`autTopBlockGL`, `autSubOneBlockGL`, `autGeneralBlockGL`) and normalization lemmas |
| `Papers/arxiv_1604_01936/AutomorphismTopSubOne.lean` | Exact characterizations of $\mathrm{Aut}(X_n)$ and $\mathrm{Aut}(X_{n-1})$ (Theorem 1.5), plus `n = 1` point-set stabilizer repair and counterexample |
| `Papers/arxiv_1604_01936/Automorphisms.lean` | General-$s$ ($s \le n - 2$) automorphism group (Theorem 1.5), literal counterexample, and adjusted formulation |
| `Papers/arxiv_1604_01936/PlaneCurveGeometry.lean` | Rank-1 plane curves (`Z_0`, `Z_1`), tangent lines, strangeness and nonreflexivity of `X_1`, non-strangeness of `X_I`, parameter space $\mathcal{P}$, and `closure ℒ_* = ℋ` |
| `Papers/arxiv_1604_01936/PlaneCurveOpen.lean` | Bihomogeneous elimination and Zariski openness of the reduced irreducible locus $\mathcal{L} \subseteq \mathcal{P}$ |
| `Papers/arxiv_1604_01936/PlaneCurves.lean` | Explicit equations of `X_0, X_1, X_2`, Theorem 5.1, pairwise distinctness of all six plane curve classes, $\mathcal{L}_{X_1}$, and closure intersections in $\mathcal{L}$ |

## Correspondence with the Source Paper

All identifiers below live in `namespace Papers.arxiv_1604_01936`.

- **§1 Setup (`Thesis.tex:33-60`)**:
  - Frobenius matrix twist $T^{(q)}$, Hermitian form $\sum a_{ij} x_i x_j^q$, projective hypersurface $X_A$, congruence $A \sim A'$, and normal-form matrices $I_s$, $E_r$, $W_s$: `frobMatrix`, `hermitianPoly`, `hermitianLocus`, `hermitianScheme`, `HermitianEquiv`, `shiftBlock`, `normalFormMatrix`.
  - Projective automorphism groups $\mathrm{Aut}(X_A)$ (`Thesis.tex:83`): `projHypersurfaceAut`, `projLocusStab`, and their equality for squarefree forms over algebraically closed fields (`projHypersurfaceAut_eq_projLocusStab_of_squarefree`).
- **§1, §4 Proposition 1.1 (`Thesis.tex:35-43, 645-654`)**:
  - Four-way equivalence (`(i) ↔ (ii) ↔ (iii) ↔ (iv)`): `shimadaProp_tfae` and pairwise equivalences `shimadaProp_i_iff_ii`, `shimadaProp_ii_iff_iii`, `shimadaProp_iii_iff_iv`, `shimadaProp_i_iff_iii`, `shimadaProp_i_iff_iv`.
  - Generic surjectivity / algebraic-group proof of `(i) ⇒ (iv)` via `PaperLib.RepresentationTheory.LinearGroup.FrobeniusLang`: `exists_hermitianEquiv_one_of_det_ne_zero`, `hermitianEquiv_one_iff_rank_eq`, `smooth_hermitianScheme_iff_rank_eq`.
- **§2 Remark 2.1 (`Thesis.tex:113-123`)**:
  - Equivalence between matrix transformation $A \mapsto {^t}T A T^{(q)}$ and coordinate substitution: `linearSubst_hermitianPoly`, `schemeIsoOfLinearSubst`, `HermitianEquiv.exists_pgl_smul_image_hermitianLocus`.
- **§2 Lemma 2.2 & Remark 2.3 (`Thesis.tex:125-168`)**:
  - `blockMatrixG`, `blockTransTGGL`, `hermitianEquiv_blockMatrixG_add_two` (covering boundary cases `r = 0` and `n - s - r - 1 = 0`).
- **§2 Lemma 2.4, Lemma 2.5 & Remark 2.6 (`Thesis.tex:169-244`)**:
  - `blockMatrixH`, `blockTransTHGL`, `hermitianEquiv_blockMatrixH_add_two`; `blockMatrixH'`, `blockTransTH'GL`, `hermitianEquiv_blockMatrixH'_add_two`.
- **§2 Lemma 2.7 & Remark 2.9 (`Thesis.tex:246-452, 565-567`)**:
  - `blockMatrixP`, `blockMatrixB`, `blockMatrixB_zero` ($B_0 = E_{n+1} = W_0$); `hermitianEquiv_normalFormMatrix_of_even`, `exists_hermitianEquiv_blockMatrixB_of_odd`, `hermitianEquiv_normalFormMatrix_zero_of_odd` ($P_1 \sim W_0$ for odd $n$).
- **§2 Lemma 2.8 (`Thesis.tex:454-563`)**:
  - `hermitianEquiv_normalFormMatrix_or_pred_blockMatrixB`.
- **§1–§2 Theorem 1.2 (`Thesis.tex:62-72, 570-611`)**:
  - Existence and uniqueness of normal form $W_s$ (`0 ≤ s ≤ n`) for rank-`n` matrices (`1 ≤ n`): `exists_hermitianEquiv_normalFormMatrix_of_rank_eq`, `existsUnique_hermitianEquiv_normalFormMatrix_of_rank_eq`, `existsUnique_pgl_image_hermitianLocus_of_rank_eq`, `exists_schemeIso_normalFormMatrix_of_rank_eq`, `exists_pgl_image_hermitianLocus_iff_hermitianEquiv_of_rank_eq`.
  - Projection geometry (`Thesis.tex:580-611`): `hermitianPoly_normalFormMatrix_eq`, `basePoint`, `projFromBasePoint`, `normalFormProjHyperplaneSet` ($H_s$), `normalFormProjHypersurfaceSet` ($V_s$), `projFromBasePointFiber_eq_empty_of_mem_diff`, `projFromBasePointFiber_eq_singleton_of_notMem`, `projFromBasePointFiber_eq_line_of_mem`, `normalFormProjHypersurfaceSet_{self,sub_one,le_sub_two}`, `irreducible_hermitianPoly_normalFormMatrix`, `squarefree_hermitianPoly_normalFormMatrix`, `natCard_hermitianLocus_normalFormMatrix_one_{zero,one}`, `hermitianLocus_normalFormMatrix_two_zero`, `isIrreducibleHypersurface_hermitianLocus_two_one`, `exists_finset_hermitianPoly_normalFormMatrix_two_two`.
  - Pairwise distinctness: `hermitianEquiv_normalFormMatrix_iff`, `normalFormMatrix_not_hermitianEquiv`, `exists_pgl_image_hermitianLocus_normalFormMatrix_iff`.
- **§1–§2 Corollary 1.3 (`Thesis.tex:74-76, 578`)**:
  - `rankNMatrices`, `isIrreducible_affineZariski_rankNMatrices`, `rankNGenericLocus`, `corollary1_general_rank_n` (showing the matrices congruent to $W_{n-1}$ form a nonempty, Zariski-open, Zariski-dense subset of rank-`n` matrices).
- **§1–§2 Corollary 1.4 (`Thesis.tex:78-80, 613-620`)**:
  - `normalFormScheme_isRationalOver_of_pos`, `normalFormScheme_isRationalOver` (`Scheme.IsRationalOver` of $X_s$ for `2 ≤ n`, `s < n`, `(n, s) ≠ (2, 0)`).
- **§1, §3 Theorem 1.5 (`Thesis.tex:82-106, 622-644`)**:
  - $\mathrm{Aut}(X_n)$: `mem_projHypersurfaceAut_normalFormMatrix_self_iff`, `mem_projLocusStab_normalFormMatrix_self_iff`.
  - $\mathrm{Aut}(X_{n-1})$: `mem_projHypersurfaceAut_normalFormMatrix_sub_one_iff` (`1 ≤ n`), `mem_projLocusStab_normalFormMatrix_sub_one_iff` (`2 ≤ n`), `mem_projLocusStab_normalFormMatrix_one_zero_iff` (exact `n = 1` diagonal/anti-diagonal characterization), `exists_projLocusStab_not_hypersurfaceAut_one_zero`, and `autSubOne_n_eq_one_counterexample_witness_zmod2`.
  - General `s ≤ n - 2` (`2 ≤ n`): literal counterexample (`exists_aut_not_literalAutTheoremCondition`, `autTheorem_counterexample_witness_zmod2`), subgroup comparison (`literalAutTheoremCondition_iff_repaired_and_pow_eq`), and sharp repaired characterization (`RepairedAutTheoremCondition`, `mem_projHypersurfaceAut_normalFormMatrix_iff_repaired`, `mem_projLocusStab_normalFormMatrix_iff_repaired`).
- **§5 Theorem 5.1 & Remark 5.2 (`Thesis.tex:657-679`)**:
  - Rank-1 forms `Z_0` and `Z_1` (`planeDegenerateZ0`, `planeDegenerateZ1`, `theoinplane_rank_one*`), rank-2 forms `X_0, X_1, X_2` (`hermitianPoly_normalFormMatrix_two_{zero,one,two}`, `theoinplane_rank_two*`), combined classification (`theoinplane`, `theoinplane_schemeIso`, `theoinplane_pgl`), and pairwise distinctness of all six plane curve classes `{Z_0, Z_1, X_0, X_1, X_2, X_I}` (`planeCurveDegenerateFamily_pairwise_not_hermitianEquiv`, `planeCurveDegenerateFamily_pairwise_not_pgl`).
  - Remark 5.2 (`Thesis.tex:677-679`) is a historical attribution note for the $q = p$ case (Homma) and carries no separate formal claim.
- **§5 Strangeness, Nonreflexivity, and Closure in $\mathcal{L}$ (`Thesis.tex:680-687`)**:
  - Tangent lines, strangeness, and nonreflexivity (`Thesis.tex:680`): `planeCurveTangentLine`, `planeCurveTangentLine_eq_projTangentSpace`, `IsStrangePlaneCurve`, `basePoint_one_mem_planeCurveTangentLine_two_one`, `isStrangePlaneCurve_normalFormMatrix_two_one`, `not_isStrangePlaneCurve_fermat`, `IsNonreflexivePlaneCurveForm`, `isNonreflexivePlaneCurveForm_normalFormMatrix_two_one`, `gaussPoint_normalFormMatrix_two_one_mem_dualLine`.
  - Parameter space $\mathcal{P}$, closed Hermitian subspace $\mathcal{H}$, open locus $\mathcal{L}$, strange locus $\mathcal{L}_1$, and orbits $\mathcal{L}_*, \mathcal{L}_{X_1}$ (`Thesis.tex:686`): `PlaneCurveMonomial`, `card_planeCurveMonomial`, `planeCurveForm`, `hermitianPlaneMap`, `planeCurveHermitianSubspace`, `planeCurveIrredReducedSet`, `isOpen_projZariski_planeCurveIrredReducedSet`, `planeCurveFermatOrbit`, `planeCurveStrangeSet`, `planeCurveX1Orbit`, `closure_projZariski_planeCurveFermatOrbit`, `closure_projZariski_planeCurveFermatOrbit_inter_irredReduced`, `closure_subspace_planeCurveFermatOrbit`, `closure_projZariski_planeCurveFermatOrbit_inter_irredReduced_inter_strange`, `closure_subspace_planeCurveFermatOrbit_inter_strange`.
