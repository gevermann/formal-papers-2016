# Basis for the Linear Space of Matrices Under Equivalence (`arXiv:1608.01578v1`)

Complete Lean 4 formalization of Kuize Zhang, *"Basis for the linear space of matrices under equivalence"* (`arXiv:1608.01578v1`, 2016), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Kuize Zhang, *"Basis for the linear space of matrices under equivalence"* (`arXiv:1608.01578v1`, `basis.tex`), together with the Lean 4 counterexamples and amended formulations included in this development.

### 1. Missing $1/t$ Normalization in the Inner Product on $\Sigma_\mu$ (Equations (32)–(34))

- **Source location**: `basis.tex` (`arXiv:1608.01578v1`), Section 3, Equations (32) (lines 737–741), (33) (lines 745–748), (34) (lines 753–756), and the proof of Proposition 16 (lines 821–832).
- **Note**: Equation (32) defines the inner product of $\mathcal{A}, \mathcal{B} \in \Sigma_\mu$ with unique irreducible representatives $A \in \mathcal{M}_{\mu p \times p}$ and $B \in \mathcal{M}_{\mu q \times q}$ as the unnormalized Frobenius inner product
  $$\langle \mathcal{A}, \mathcal{B} \rangle := \langle A \otimes I_{t/(\mu p)}, B \otimes I_{t/(\mu q)} \rangle, \qquad t = \mathrm{lcm}(\mu p, \mu q),$$
  omitting the row-dimension normalization factor $1/t$. Because identity equivalence identifies $M$ with $M \otimes I_s$ (which replicates diagonal blocks $s$ times and multiplies the unnormalized Frobenius inner product by $s$), evaluating the unnormalized inner product on reduced representatives fails to be linear when a sum $\mathcal{A} \dotplus \mathcal{B}$ reduces to a strictly smaller matrix, and the induced distance $d(\mathcal{A}, \mathcal{B}) = \|\mathcal{A} \vdash \mathcal{B}\|$ violates the triangle inequality. In addition, the telescoping triangle-inequality estimate in lines 823–831 of the proof of Proposition 16 does not hold for the unnormalized distance (34), under which the sequence (36) actually diverges to $+\infty$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_1608_01578.errata_paperInner_not_additive` (`InnerProduct.lean`): for $\mu = 1$ and $x = \langle \mathrm{diag}(2, 1) \rangle$, $y = \langle \mathrm{diag}(0, 1) \rangle$, $z = \langle [1] \rangle \in \Sigma_1$, we have $x \dotplus y = \langle [2] \rangle$ (irreducible of size $1 \times 1$), so `paperInner (x ∔ y) z = 2 ≠ 4 = paperInner x z + paperInner y z`.
  - `Papers.arxiv_1608_01578.errata_paperDist_not_triangle` (`InnerProduct.lean`): for $x = \langle [1] \rangle$, $y = 0 = \langle [0] \rangle$, and $z = \langle \mathrm{diag}(0, -1) \rangle \in \Sigma_1$, we have `paperDist x y = 1`, `paperDist y z = 1`, and `paperDist x z = √5 > 2 = paperDist x y + paperDist y z`.
  - `Papers.arxiv_1608_01578.errata_cauchySeqElem_not_paperDist_cauchy` (`NonCompleteness.lean`): for every $A_1 \in \mathcal{M}_\mu$ with all entries nonzero and every $d \in \mathbb{N}$, `paperDist ⟨A_1⟩ ⟨A_{d+2}⟩ ≥ √(p q) · 2^{d/2} · δ_2`, so the sequence in Equation (36) is unbounded and not Cauchy under Equation (34).
- **Formalized statement**: Dividing by the common row multiple $t$,
  $$\langle \mathcal{A}, \mathcal{B} \rangle_{\mathrm{norm}} := \frac{1}{t} \langle A \otimes I_{t/A.\mathrm{rows}}, B \otimes I_{t/B.\mathrm{rows}} \rangle,$$
  is invariant under the choice of representatives $A \in \mathcal{A}$, $B \in \mathcal{B}$ (not only irreducible ones) and endows $(\Sigma_\mu, \dotplus)$ with a genuine `InnerProductSpace ℝ` instance (`Papers.arxiv_1608_01578.QuotientSigma.innerProductSpaceOfPos` in `InnerProduct.lean`), in which the sequence (36) is genuinely Cauchy (`cauchySeqElem_cauchySeq_norm` in `CauchySequence.lean`) and fails to converge to any element of $\Sigma_\mu$ (`cauchySeqElem_not_tendsto_norm` in `NonCompleteness.lean`).

### 2. Lower Index Bound $s \ge 1$ in Equivalence Class Parameterizations (Corollary 9, Equation (8), Proposition 12)

- **Source location**: `basis.tex` (`arXiv:1608.01578v1`), Section 1.3, Corollary 9 (Equation (8), line 291) and the proof of Proposition 12 (lines 375–376).
- **Note**: In Equation (8) and lines 375–376, the source writes $\langle A_0 \rangle = \{A_0 \otimes I_s \mid s = 0, 1, 2, \dots\}$, starting the index $s$ at $0$ instead of $1$, whereas Definition 5 (line 245) and Section 1.1 (line 159) restrict matrix dimensions in $\mathcal{M}$ and identity sizes $I_s$ to positive integers $s \in \mathbb{Z}_+$ ($s \ge 1$).
- **Formalization**: `Papers.arxiv_1608_01578.eq_kronOne_of_leftIdEquiv_irreducible` (`Equivalence.lean`) states the characterization with `0 < s` ($s \ge 1$), matching Definition 5.

## Source & Attribution

- **Title**: *Basis for the linear space of matrices under equivalence*
- **Author(s)**: Kuize Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1608.01578 (`arXiv:1608.01578v1`); arXiv math.OC (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Formalization Scope

The preprint studies the quotient spaces $\Sigma_\mu = \mathcal{M}_\mu / {\sim}$ of positive-dimension real matrices of fixed row-to-column ratio $\mu \in \mathbb{Q}_+$ modulo left identity equivalence $A \sim_\ell B \iff \exists s, t \in \mathbb{Z}_+,\; A \otimes I_s = B \otimes I_t$. Every definition, proposition, theorem, corollary, and proof in `basis.tex` (`arXiv:1608.01578v1`) is formalized under standard Lean axioms:

1. **Semi-tensor product, semi-tensor addition, and identity equivalence (Section 1)**:
   - Left and right semi-tensor products (Definition 1, Equations (1)–(2), Remark 2) and left and right semi-tensor addition/subtraction (Definition 3, Equations (4)–(7)), together with partition disjointness $\mathcal{M}_{\mu_1} \cap \mathcal{M}_{\mu_2} = \emptyset$ for $\mu_1 \neq \mu_2$ (Equation (3)) and closure properties (Remark 4).
   - Left and right identity equivalence (Definition 5, Remark 6), reducibility/irreducibility (Definition 7), existence and uniqueness of the irreducible representative in every equivalence class (Theorem 8), characterization $\langle A_0 \rangle = \{A_0 \otimes I_s \mid s \ge 1\}$ (Corollary 9, Equation (8)), and congruence of $\sim_\ell$ with respect to $\dotplus$ (Theorem 10) and $\ltimes$ (Proposition 12).
   - Real vector space structure on $(\Sigma_\mu, \dotplus)$ for every $\mu > 0$ (Theorem 11, Equations (12)–(13)), and associative $\mathbb{R}$-algebra and Lie algebra structures on $(\Sigma_1, \dotplus, \ltimes)$ with commutator bracket $[\langle A \rangle, \langle B \rangle] = \langle A \rangle \ltimes \langle B \rangle \vdash \langle B \rangle \ltimes \langle A \rangle$ (Theorem 13, Equation (15)).
2. **Countable basis for $(\Sigma_\mu, \dotplus)$ (Section 2)**:
   - Countable generating family $\{\langle E^{kp \times kq}_{ij} \rangle \mid k \ge 1\}$ (Equation (16)), tail spanning for every $k \ge l$, and infinite dimensionality of $(\Sigma_\mu, \dotplus)$ (Proposition 14).
   - Irreducibility of the diagonal and off-diagonal coprime-index generators $\mathcal{D}_\mu \cup \mathcal{N}_\mu$ (Equations (18)–(19)), greedy $\mathrm{gcd}$-telescoping span (Equations (22) and (25)), linear independence (Equations (26)–(31)), and construction of a countably infinite `Module.Basis` for $(\Sigma_\mu, \dotplus)$ (Theorem 15).
3. **Inner product and non-completeness of $\Sigma_\mu$ (Section 3)**:
   - Formalization of both the paper's unnormalized inner product (Equations (32)–(34), `paperInner`, `paperDist`) together with explicit counterexamples to additivity and the triangle inequality (see `## Formalization Notes`), and the row-normalized inner product `normInner` making $(\Sigma_\mu, \dotplus)$ a genuine `InnerProductSpace ℝ`.
   - Construction of the entry-replacement operators $\delta_n$ (Equation (35)) and recursive sequence $\langle A_1 \rangle, \langle A_2 \rangle, \dots \in \Sigma_\mu$ (Equation (36)), proving it is a Cauchy sequence in $(\Sigma_\mu, \mathrm{normInner})$ that does not converge to any element of $\Sigma_\mu$ (Proposition 16).

## Module Map

- `Papers.arxiv_1608_01578.KroneckerAux` (`KroneckerAux.lean`): Right-identity Kronecker helpers and coprime right-identity cancellation built on `Matrix.kroneckerReindex` and `Matrix.semiTensor`.
- `Papers.arxiv_1608_01578.Operations` (`Operations.lean`): Positive-dimension matrices `PosMatrix` ($\mathcal{M}$), fixed-ratio matrices `RatioMatrix μ` ($\mathcal{M}_\mu$), `leftStp`, `rightStp`, `leftSta`, `leftSts`, `rightSta`, and `rightSts`.
- `Papers.arxiv_1608_01578.Equivalence` (`Equivalence.lean`): `LeftIdEquiv`, `RightIdEquiv`, `IsReducible`, `IsIrreducible`, unique irreducible representatives (`existsUnique_irreducible`), and congruence theorems (`leftSta_congruence`, `leftStp_congruence`).
- `Papers.arxiv_1608_01578.AlgebraicStructure` (`AlgebraicStructure.lean`): Quotient space `QuotientSigma μ` ($\Sigma_\mu$), `AddCommGroup` and `Module ℝ` structures (`QuotientSigma.moduleOfPos`), and `Ring`, `Algebra ℝ`, and `LieAlgebra ℝ` structures on `QuotientSigma 1`.
- `Papers.arxiv_1608_01578.BasisSpan` (`BasisSpan.lean`): Standard matrix units, countable generating set (`span_stdUnitElem_eq_top`), infinite dimensionality (`not_finiteDimensional_quotientSigma`), and greedy $\mathrm{gcd}$-telescoping span of $\mathcal{D}_\mu \cup \mathcal{N}_\mu$ (`span_basisElem_eq_top`).
- `Papers.arxiv_1608_01578.Basis` (`Basis.lean`): Linear independence (`linearIndependent_basisElem`), `Module.Basis` (`quotientSigmaBasis`), and countability of the basis index set (`countable_basisIndex`).
- `Papers.arxiv_1608_01578.InnerProduct` (`InnerProduct.lean`): Unnormalized `paperInner` / `paperDist` with counterexamples (`errata_paperInner_not_additive`, `errata_paperDist_not_triangle`), and the row-normalized `InnerProductSpace ℝ` structure (`QuotientSigma.innerProductSpaceOfPos`).
- `Papers.arxiv_1608_01578.CauchySequence` (`CauchySequence.lean`): Entry-replacement operators `deltaMap`, recursive sequence `cauchySeqElem` (Equation (36)), irreducibility of iterates, and the Cauchy property (`cauchySeqElem_cauchySeq_norm`).
- `Papers.arxiv_1608_01578.NonCompleteness` (`NonCompleteness.lean`): Divergence of `cauchySeqElem` under `paperDist` (`errata_cauchySeqElem_not_paperDist_cauchy`) and non-convergence in both `normInner` and `paperDist` (`cauchySeqElem_not_tendsto_norm`, `cauchySeqElem_not_tendsto_paperDist`).
- `## Formalization Notes`: Notes on statement discrepancies in `arXiv:1608.01578v1` and their formal resolution.
