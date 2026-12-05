# `arxiv-1608.02875`: Revisiting Sub-sampled Newton Methods

Formalization in Lean 4 (`v4.36.0`, `module` system) of *Revisiting Sub-sampled Newton Methods*
by Haishan Ye, Luo Luo, and Zhihua Zhang (`arXiv:1608.02875v2`, submitted 2016-09-05).

---

## Source & Attribution

- **Title**: *Revisiting Sub-sampled Newton Methods*
- **Authors**: Haishan Ye, Luo Luo, Zhihua Zhang
- **Copyright**: Copyright © 2016 Haishan Ye, Luo Luo, Zhihua Zhang (retained under CC BY 4.0)
- **Source**: [arXiv:1608.02875v2](https://arxiv.org/abs/1608.02875)
  (`https://arxiv.org/abs/1608.02875`, version `v2`, submitted 2016-09-05; LaTeX source
  `inexct_newton.tex`)
- **Source Paper License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
  (`https://creativecommons.org/licenses/by/4.0/`), legal code at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided
  as-is and without warranties of any kind (see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1608_02875/*.lean`)
  and the accompanying documentation (`README.md`, `## Formalization Notes`) are an AI-generated
  adaptation derived from the original preprint, translating its definitions, algorithms, theorems,
  and proofs into Lean 4 (with sharp hypothesis repairs and counterexamples recorded in
  `## Formalization Notes`). No endorsement by or affiliation with the original authors or
  copyright holders is implied.

---

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical notes observed
during the Lean 4 formalization of Haishan Ye, Luo Luo, and Zhihua Zhang, *Revisiting Sub-sampled
Newton Methods* (`arXiv:1608.02875v2`, `inexct_newton.tex`, submitted 2016-09-05). Because the
manuscript's `journal2e_v1.sty` style shares a single counter across definitions, theorems, lemmas,
and corollaries, all references below use the compiled numbering (Definitions 1–2, Theorems 3–5,
Corollary 6, Theorems 7–11, Lemmas 12–13, Theorems 14–15, Algorithms 1–8, and Equations (1)–(32)).
Each mathematical statement discrepancy below is accompanied by a compiling Lean 4 counterexample
in [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean) on genuine `EuclideanSpace ℝ (Fin p)` and
`Matrix (Fin p) (Fin p) ℝ` carriers satisfying every standing assumption of the paper, together
with the sharp amended statement proved in Lean under standard Lean axioms.

---

### 1. Iterative Refinement Sign (Lemma 13, Algorithms 3–4)

1. **Source location**: `inexct_newton.tex`, Section 1 (Algorithm 3 line 347, Algorithm 4
   line 365), Section 4.1 (line 518), and Appendix A (Lemma 13, line 836).
2. **Note**: For $x^* = A^{-1} b$ and $r^{(t)} = A x^{(t)} - b = A(x^{(t)} - x^*)$, the
   source writes the update with a `+` sign:
   $$x^{(t+1)} = x^{(t)} + B^{-1} r^{(t)} = x^{(t)} + B^{-1}(A x^{(t)} - b).$$
   Rewriting $x^{(t+1)} - x^* = (I + B^{-1} A)(x^{(t)} - x^*)$ shows that when $A$ and $B$ are
   positive definite and satisfy $(1 - \epsilon) B \preceq A \preceq (1 + \epsilon) B$, adding
   instead of subtracting amplifies the error rather than contracting it. For $A = I_2$,
   $B = \frac{5}{4} I_2$, $\epsilon = \frac{1}{3}$, $b = (1, 0)^T$, and $x^{(0)} = 0$, all
   hypotheses of Lemma 13 hold yet $x^{(t)} - x^* = -(9/5)^t b$ diverges exponentially.
3. **Lean counterexample**: `Papers.arxiv_1608_02875.errata_lem_refine_plus_sign` in
   [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean) constructs `badRefineSeq` with the `+` sign on `A = 1`,
   `B = (5/4) • 1` (`ε = 1/3`) and proves both violation at `t = 2` and unbounded divergence in
   the $A$-norm.
4. **Formalized statement**: Using the `-` update $x^{(t+1)} = x^{(t)} - B^{-1}(A x^{(t)} - b)$
   (`Papers.arxiv_1608_02875.refineSeq` in [`MatrixConcentration.lean`](Papers/arxiv_1608_02875/MatrixConcentration.lean))
   gives $x^{(t+1)} - x^* = (I - B^{-1} A)(x^{(t)} - x^*)$ and sharp $A$-norm contraction
   $\Vert x^{(t)} - x^* \Vert_A \le \epsilon^t \Vert x^* \Vert_A$
   (`Papers.arxiv_1608_02875.refineSeq_contract_zero`).

---

### 2. Reversed Loewner Order, Contraction Ratio $\epsilon / (1 - \epsilon)$, and Omitted Failure Probability (Theorems 4–5, Corollary 6)

1. **Source location**: `inexct_newton.tex`, Section 4.1 (Theorem 4, lines 530–537; Theorem 5,
   lines 539–546; Corollary 6, lines 549–551) and Appendix D (lines 1072–1117).
2. **Note**:
   - The matrix concentration / subspace-embedding hypothesis produces
     $(1 - \epsilon) A \preceq H \preceq (1 + \epsilon) A$ (where $A = \nabla^2 F(x^{(t)})$ and
     $H = H^{(t)}$), which is reversed compared to the hypothesis
     $(1 - \epsilon) H \preceq A \preceq (1 + \epsilon) H$ of Lemma 13.
   - Dividing $(1 - \epsilon) A \preceq H \preceq (1 + \epsilon) A$ by $1 \pm \epsilon$ yields
     $$\frac{1}{1 + \epsilon} H \preceq A \preceq \frac{1}{1 - \epsilon} H,$$
     so Lemma 13 applies rigorously with sharp parameter $\tilde{\epsilon} = \epsilon / (1 - \epsilon) < 1$
     (requiring $0 < \epsilon < 1/2$, not merely dropping $\epsilon^2$ terms), rather than
     $\epsilon$. With $A = I_2$, $H = \frac{3}{5} I_2$ ($\epsilon = \frac{2}{5} < \frac{1}{2}$),
     $F(x) = \frac{1}{2}\Vert x \Vert^2$, $x = (1, 0)^T$, and $tol = \frac{1}{5}$, the reversed
     Loewner sandwich fails, the repaired `-` refinement contracts at rate $\frac{2}{3} = \epsilon / (1 - \epsilon)$
     strictly larger than $\epsilon = \frac{2}{5}$, and $k = 2$ exceeds the source's inner-loop bound
     $\log(K\Vert\nabla F(x)\Vert / (\sigma \cdot tol)) / \log(1/\epsilon)$ while leaving residual
     $\frac{4}{9} > \frac{1}{5}$.
   - In addition, Theorem 4 and Corollary 6 omit the explicit probabilistic qualification (at least
     $1 - \delta$ per iteration, or $(1 - \delta)^T$ across $T$ adaptive steps; Theorem 5 assumes
     deterministic $\epsilon$-subspace embeddings per step and holds deterministically when
     supplied, or with probability $(1 - \delta)^T$ under high-probability random sketching).
3. **Lean counterexample**: `Papers.arxiv_1608_02875.errata_loewner_inversion_contraction` in
   [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean).
4. **Formalized statement**:
   - `Papers.arxiv_1608_02875.refineSeq_contract_rev` ([`MatrixConcentration.lean`](Papers/arxiv_1608_02875/MatrixConcentration.lean))
     proves the exact Loewner inversion contraction with rate $\epsilon / (1 - \epsilon)$ for
     $0 \le \epsilon < 1/2$.
   - `Papers.arxiv_1608_02875.refineStopBound` ([`AdaptiveRefinement.lean`](Papers/arxiv_1608_02875/AdaptiveRefinement.lean))
     uses denominator $\log((1 - \epsilon)/\epsilon)$, and `Papers.arxiv_1608_02875.reSubNewton_*`,
     `Papers.arxiv_1608_02875.reSkeNewton_*`, and `Papers.arxiv_1608_02875.corRandSamp_*`
     ([`ReSubSketchNewton.lean`](Papers/arxiv_1608_02875/ReSubSketchNewton.lean)) formalize both the $(1 - \delta)^T$
     finite-horizon probability bounds and deterministic asymptotic rates.

---

### 3. Matrix Chernoff Sample-Size Denominator Factor of $2$ (Lemma 12)

1. **Source location**: `inexct_newton.tex`, Appendix A, Lemma 12 (lines 814–828).
2. **Note**:
   - The Matrix Chernoff lower-tail bound for sums of i.i.d. PSD matrices $H_j$ with $0 \preceq H_j \preceq K I$
     and $\lambda_{\min}(\mathbb{E} H_j) \ge \sigma$ yields
     $$\mathbb{P}\bigl(\lambda_{\min}(H_S) < (1 - \epsilon)\sigma\bigr) \le
     p \cdot \exp\Bigl(-\frac{|\mathcal{S}|\sigma \epsilon^2}{2 K}\Bigr),$$
     requiring $|\mathcal{S}| \ge \frac{2 K \log(p / \delta)}{\sigma \epsilon^2}$. Both the Lemma 12
     statement (line 815, $\frac{K \log(2p/\delta)}{\sigma \epsilon^2}$) and proof (line 822,
     $\frac{K \log(p/\delta)}{\sigma \epsilon^2}$) omit the factor $2$ in the numerator (and
     Lemma 12 also omits explicit probability thresholds).
   - On $p = 2, n = 5$ with $f_0(x) = \frac{5}{2}\Vert x \Vert^2$ and $f_1 = f_2 = f_3 = f_4 = 0$
     ($\nabla^2 F = I_2$, $K = 5$, $\sigma = 1$), setting $\epsilon = \frac{7}{10}$,
     $\delta = 4 e^{-23}$, and $|\mathcal{S}| = 235$ satisfies both the statement threshold and
     proof threshold, yet the binomial failure event (at most $14$ draws of index $0$) alone has
     probability exceeding $\delta$, so $\mathbb{P}(\lambda_{\min}(H_S) \ge (1 - \epsilon)\sigma) < 1 - \delta$.
3. **Lean counterexample**: `Papers.arxiv_1608_02875.errata_matrix_chernoff_factor_two` in
   [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean).
4. **Formalized statement**: `Papers.arxiv_1608_02875.probReal_lambdaMin_subsampledHessian_ge`,
   `Papers.arxiv_1608_02875.probReal_subsampledHessian_bounds_union` (probability $\ge 1 - 2\delta$
   for general $c > 0$), and `Papers.arxiv_1608_02875.probReal_subsampledHessian_bounds_of_le_sigma`
   (joint probability $\ge 1 - \delta$ when $c \le \sigma$ via Weyl perturbation) in
   [`MatrixConcentration.lean`](Papers/arxiv_1608_02875/MatrixConcentration.lean).

---

### 4. Uniform Forcing Bound $\gamma^{(t)} \le \bar{\gamma} < 1$ (Eq. (7), Theorems 3, 7, 10, and 11)

1. **Source location**: `inexct_newton.tex`, Section 3 (Eq. (7), line 491; Theorem 3,
   lines 494–506), Section 5.1 (Theorem 7, lines 602–619), Section 5.3 (Theorem 10, lines 666–673),
   and Section 5.4 (Theorem 11, lines 694–701).
2. **Note**: Pointwise $0 < \gamma^{(t)} < 1$ without a uniform bound
   $\gamma^{(t)} \le \bar{\gamma} < 1$ allows $\gamma^{(t)} \to 1$ slowly enough that
   $\prod_{t=0}^{\infty} \gamma^{(t)} > 0$, preventing convergence from every starting radius
   $\delta > 0$. On $F(x) = \frac{1}{2}\Vert x \Vert^2$ ($\nabla^2 F = I_2$, minimizer $x^* = 0$)
   with $\gamma^{(t)} = \frac{(t+1)(t+3)}{(t+2)^2} \in (0, 1)$ and $H^{(t)} = (1 - \gamma^{(t)})^{-1} I_2 \succ 0$,
   we have $\Vert (\nabla^2 F(x^{(t)}) - H^{(t)}) (H^{(t)})^{-1} \Vert = \gamma^{(t)} < 1$, yet from
   $x^{(0)} = (\delta / 2, 0)^T \in B(0, \delta)$ the iterates satisfy
   $x^{(t)} = \frac{t+2}{2(t+1)} x^{(0)}$, hence $\Vert x^{(t)} \Vert \ge \frac{1}{2}\Vert x^{(0)} \Vert$
   and $x^{(t)} \not\to 0$. Theorems 10 and 11 reduce directly to Theorem 7 and therefore inherit
   this uniform forcing bound as well.
3. **Lean counterexample**: `Papers.arxiv_1608_02875.errata_inexact_newton_nonuniform_gamma` in
   [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean).
4. **Formalized statement**: Uniform upper bound `γ t ≤ γbar` with `γbar < 1` in
   `Papers.arxiv_1608_02875.inexactNewton_linear_of_continuous`,
   `Papers.arxiv_1608_02875.inexactNewton_linearQuadratic_of_lipschitz`
   ([`InexactNewton.lean`](Papers/arxiv_1608_02875/InexactNewton.lean)), and `Papers.arxiv_1608_02875.univFrame_*`,
   `Papers.arxiv_1608_02875.inexactSubsampled_*`, `Papers.arxiv_1608_02875.subGradient_*`
   ([`UnifyingFramework.lean`](Papers/arxiv_1608_02875/UnifyingFramework.lean)).

---

### 5. Missing $\eta^{(t)} \le 1$ Restriction in `NewSamp` (Theorem 8, Appendix C line 999)

1. **Source location**: `inexct_newton.tex`, Section 5.2 (Theorem 8, lines 632–642) and
   Appendix C (line 999).
2. **Note**: Theorem 8 defines
   $\xi^{(t)} := 1 - \eta^{(t)} \frac{\lambda_p^{(t)}}{\lambda_{r+1}^{(t)}} + \eta^{(t)} \frac{4K}{\lambda_{r+1}^{(t)}} \sqrt{\frac{\log(2p/\delta)}{|\mathcal{S}^{(t)}|}}$
   and writes $\Vert I - H_{|\mathcal{S}^{(t)}|} [H^{(t)}]^{-1} \Vert = 1 - \eta^{(t)} \frac{\lambda_p^{(t)}}{\lambda_{r+1}^{(t)}}$
   (line 999), omitting the sign condition $0 < \eta^{(t)} \le 1$. Because the spectral eigenvalues of
   $I - H_{|\mathcal{S}^{(t)}|} [H^{(t)}]^{-1}$ lie between $1 - \eta^{(t)}$ (on top eigenvectors)
   and $1 - \eta^{(t)} \frac{\lambda_p^{(t)}}{\lambda_{r+1}^{(t)}}$, whenever $\eta^{(t)} > 1$ the
   operator norm equals $\max\bigl(\eta^{(t)} - 1,\, \bigl|1 - \eta^{(t)} \frac{\lambda_p^{(t)}}{\lambda_{r+1}^{(t)}}\bigr|\bigr)$.
   On $p = 2, n = 1, f_0(x) = \frac{1}{2}\Vert x \Vert^2$ ($K = \sigma = 1$), $r = 0$, $\delta = \frac{1}{2}$,
   $|\mathcal{S}| = 200$, and $\eta = 3$, one gets $\xi^{(t)} < 1$ strictly, whereas
   $\Vert I - H_S H^{-1} \Vert = 2 \ne -2$, $\Vert (\nabla^2 F - H) H^{-1} \Vert = 2 > \xi^{(t)}$,
   and the `NewSamp` trajectory $x^{(t)} = (-2)^t x^{(0)}$ diverges exponentially.
3. **Lean counterexample**: `Papers.arxiv_1608_02875.errata_newSamp_eta_gt_one` in
   [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean).
4. **Formalized statement**: Explicit assumption `0 < η` and `η ≤ 1` in
   `Papers.arxiv_1608_02875.l2_opNorm_one_sub_mul_newSampHessian_inv`,
   `Papers.arxiv_1608_02875.newSamp_gamma_le`, and `Papers.arxiv_1608_02875.newSamp_finiteHorizon_*`
   in [`RegularizedSubNewton.lean`](Papers/arxiv_1608_02875/RegularizedSubNewton.lean).

---

### 6. Preconditioned Newton-CG Algorithm Specification (Algorithm 5)

1. **Source location**: `inexct_newton.tex`, Section 1 (Algorithm 5, lines 374–400: specifically
   line 382, line 385, line 389).
2. **Note**: Algorithm 5 contains three typographical slips relative to standard
   preconditioned conjugate gradient for $\nabla^2 F(x^{(t)}) p^{(t)} = \nabla F(x^{(t)})$:
   - **Line 382**: initializes `p_0 = 0` while iterating `z_{i+1} = z_i + α_i d_i` (`z_0 = 0` is intended).
   - **Line 385**: sets step size $\alpha_i = r_i^T r_i / (d_i^T \nabla^2 F(x^{(t)}) d_i)$ instead of
     the preconditioned numerator $r_i^T y_i / (d_i^T \nabla^2 F(x^{(t)}) d_i)$. On $F(x) = \frac{1}{2}\Vert x \Vert^2$:
     with $H = \frac{1}{2} I_2$ at $x = (1, 0)^T$, exact preconditioned CG terminates in 1 step while
     line 385 leaves nonzero residual $(1/2, 0)^T$; with $H = \mathrm{diag}(1, 2)$ at $x = (1, 1)^T$,
     line 385 violates $H^{-1}$-conjugate residual orthogonality ($\langle r_1, H^{-1} r_0 \rangle = -1/2 \ne 0$).
   - **Line 389**: outputs $p^{(t)} = -r_{i+1}$ instead of $p^{(t)} = -z_{i+1}$ (since
     $r_{i+1} = \nabla^2 F(x^{(t)}) z_{i+1} + \nabla F(x^{(t)})$, at termination
     $\Vert r_{i+1} \Vert \le tol$ means $-z_{i+1}$ is the approximate Newton direction, whereas
     $-r_{i+1}$ approaches $0$ as $tol \to 0$). With $H = I_2$, $x = (1, 0)^T$, $tol = 1/2$,
     $\Vert r_1 \Vert = 0 \le 1/2$, yet $\Vert \nabla^2 F(x)(-r_1) - \nabla F(x) \Vert = 1 > 1/2$.
3. **Lean counterexample**: `Papers.arxiv_1608_02875.errata_alg5_cg_bugs` (and `badAlg5Step`) in
   [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean).
4. **Formalized statement**: `Papers.arxiv_1608_02875.precondCGNext`,
   `Papers.arxiv_1608_02875.precondCG_residual_invariant`,
   `Papers.arxiv_1608_02875.norm_inexactResidual_precondCG_le`,
   `Papers.arxiv_1608_02875.precondNewtonCG_superlinear`, and
   `Papers.arxiv_1608_02875.precondNewtonCG_quadratic` in
   [`SubsampledVariants.lean`](Papers/arxiv_1608_02875/SubsampledVariants.lean).

---

### Minor Typographical & Proof-Internal Notes (Statement-Preserving)

- **Sec. 2.1 (line 429, linear-quadratic inequality)**: prints
  $\Vert \nabla^2 F(x^*)(x^{(t+1)} - x^*) \Vert \le \rho_1 \Vert \nabla^2 F(x^*)(x^{(t+1)} - x^*) \Vert + \rho_2 \Vert \nabla^2 F(x^*)(x^{(t)} - x^*) \Vert^2$
  with $x^{(t+1)} - x^*$ in the first right-hand term instead of $x^{(t)} - x^*$ (consistent with
  Eq. (9) in Theorem 3 and Theorem 7, Part 3; formalized as `HasLinearQuadraticStep` in
  `Defs.lean`).
- **Sec. 2.2 (line 463, Definition 2, $\mu$-coherence)**: writes
  $\mu(A) = \frac{n}{d}\max_i \Vert v_{i,*} \Vert_2^2$ using $n$ for row dimension $m$ of
  $A \in \mathbb{R}^{m \times d}$; line 455 also defines normalized leverage scores
  $\ell_i = \Vert v_{i,*} \Vert_F^2 / d$, whereas `matrixLeverageScore` in `Defs.lean` uses
  unnormalized row norms $\Vert v_{i,*} \Vert_2^2$ summing to $d$ (satisfying
  $p_i = 1/m \ge \beta \ell_i$ with $\beta = 1/\mu(A)$ in Corollary 6).
- **Sec. 6 (line 745, Ridge Logistic Hessian)**: writes
  $\frac{1}{n}\sum_{i=1}^n B(i,:)^T B(i,:) + \lambda I = B^T B + \lambda I$, omitting the $1/n$
  factor on the final $B^T B$ term (formalized explicitly via `ridgeLogisticUnregGram` and
  `ridgeLogisticFullGram` in `RidgeLogistic.lean`).
- **Appendix B (proof of Theorem 3, lines 895–967)**: writes
  $\Vert [\nabla^2 F(x^{(t)})]^{-1} \Vert \le M$ near $x^*$ (for
  $M = \max(\Vert \nabla^2 F(x^*) \Vert, \Vert \nabla^2 F(x^*)^{-1} \Vert)$) and prints $2M\eta$
  for $4M\eta$ on line 909 while dropping $O(\eta^2)$ and $o(\Vert x^{(t)} - x^* \Vert_*^2)$
  terms; using Neumann inverse perturbation $\Vert [\nabla^2 F(x)]^{-1} \Vert \le M / (1 - M\eta)$
  together with the exact Taylor remainder $(L/2)\Vert v^{(t)} \Vert^2$ yields the stated constants
  $6M\eta$ and $14LM^2$ rigorously on a small neighborhood of $x^*$ in `InexactNewton.lean`.

---

## Verification Scope

All formalized theorems and counterexamples are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s:

- **Formalized scope**: All definitions (Definitions 1–2), algorithms (Algorithms 1–8), lemmas
  (Lemmas 12–13), theorems (Theorems 3–5, 7–11, 14–15), and corollaries (Corollary 6) in
  Sections 1–5 and Appendices A–E of `inexct_newton.tex` (`arXiv:1608.02875v2`), together with the
  Section 6 Ridge Logistic Regression objective
  $$F(x) = \frac{1}{n}\sum_{i=1}^{n} \log\bigl(1 + \exp(-b_i \langle a_i, x \rangle)\bigr) +
  \frac{\lambda}{2}\Vert x \Vert^2,$$
  its unregularized and full Gram matrix factorizations, and a concrete non-degenerate anisotropic
  witness (`p = 2, n = 4`) jointly inhabiting the standing assumptions and main convergence
  theorems.
- **Outside formal scope**: The Section 6 empirical benchmark timings, iteration curves, and
  experimental dataset runs on *Nomao*, *Covertype*, *a9a*, and *w8a* (Table 2 and Figures 1–5).

---

## Mathematical Overview

Consider the finite-sum optimization problem over Euclidean space $\mathbb{R}^p$ (Eq. (1)):
$$F(x) = \frac{1}{n}\sum_{i=1}^n f_i(x), \qquad \Vert\nabla^2 f_i(x)\Vert \le K, \qquad
\lambda_{\min}(\nabla^2 F(x)) \ge \sigma > 0.$$

1. **Preliminaries, Norms, Convergence Rates, and Sketching (`Defs.lean`)**:
   Formalizes `finiteSumObj`, Euclidean Hessian matrices `hessianMatrix`, Frobenius and spectral
   norms, the $A$-norm (`matrixANorm`), condition number (`condNumber`), starred norm
   `starNorm Hstar y = ‖Hstar y‖`, the paper's local linear/superlinear/linear-quadratic/quadratic
   convergence predicates, `IsSubspaceEmbedding` (Definition 1), `matrixLeverageScore`, and
   `matrixCoherence` (Definition 2).
2. **Matrix Concentration & Iterative Refinement (`MatrixConcentration.lean`)**:
   Establishes the uniform index product space `uniformIndexProductMeasure`, the subsampled Hessian
   `subsampledHessian`, non-asymptotic Matrix Bernstein and Matrix Chernoff concentration tails
   (Lemma 12), uniform leverage/coherence subspace-embedding bounds (Section 2.2 / Corollary 6),
   and exponential $A$-norm contraction of iterative refinement `refineSeq` (Lemma 13).
3. **Inexact Newton Local Convergence (`InexactNewton.lean`)**:
   Proves the Section 3 / Appendix B local convergence theory (Theorem 3, Eqs. (6)–(9)) for
   `inexactResidual`: linear convergence with explicit $6M\eta$ error term under continuous Hessians
   and uniform forcing bound $\gamma^{(t)} \le \bar{\gamma} < 1$, superlinear convergence when
   $\gamma^{(t)} \to 0$, linear-quadratic decay with $14LM^2$ under local Lipschitz Hessians, and
   quadratic convergence when $\gamma^{(t)} = O(\Vert\nabla F(x^{(t)})\Vert)$.
4. **Adaptive Refinement & Finite-Horizon Product Chain Rule (`AdaptiveRefinement.lean`)**:
   Develops the adaptive finite-horizon product-measure lower bound $(1 - \delta)^T$ (`goodSeq`,
   `probReal_pi_goodSeq_finite`), inner-loop stopping bound `refineStopBound`, measurable
   inner-loop truncation `refinedInnerIterCount` / `refinedNewtonDir`, and ball-invariance lemmas.
5. **Refined Sub-sampled & Sketch Newton (`ReSubSketchNewton.lean`)**:
   Formalizes Algorithm 3 / Theorem 4 (`reSubNewtonStep`, `reSubNewtonTraj`), Algorithm 4 /
   Theorem 5 (`reSkeNewtonHessian`, `reSkeNewtonTraj`), and Corollary 6 for uniform row sampling
   under bounded coherence, establishing both finite-horizon $(1 - \delta)^T$ guarantees and
   deterministic asymptotic superlinear/quadratic convergence.
6. **Unifying Framework, Inexact Solve, and Sub-sampled Gradients (`UnifyingFramework.lean`)**:
   Formalizes Section 5.1 / Theorem 7 (`univFrame_*`), Section 5.3 / Theorem 10
   (`inexactSubsampled_*`), and Section 5.4 / Algorithm 6 & Theorem 11 (`subsampledGradient`,
   `subHessianGradStep`, `subGradient_*`).
7. **Regularized Sub-sampled Newton (`RegularizedSubNewton.lean`)**:
   Formalizes Section 5.2 `NewSamp` (Algorithm 7, Theorem 8) via Hermitian functional calculus
   (`newSampHessian`) and `RegSubNewton` (Algorithm 8, Theorem 9), proving single-step $1 - \delta$
   and $T$-step $(1 - \delta)^T$ linear and linear-quadratic bounds.
8. **SubNewton, Sketch Newton, and Preconditioned Newton-CG (`SubsampledVariants.lean`)**:
   Formalizes Appendix E convergence of Algorithm 1 (`subNewtonTraj`, Theorem 14) and Algorithm 2
   (`sketchNewtonTraj`, Theorem 15), as well as the repaired Preconditioned Newton-CG iteration
   (`precondCGNext`, Algorithm 5) with exact conjugacy and residual identities.
9. **Ridge Logistic Regression & Joint Witness (`RidgeLogistic.lean`)**:
   Constructs `ridgeLogisticObj`, verifies `ContDiff ℝ ⊤`, exact gradient/Hessian formulas,
   convexity, `HasMinHessianEig` (`σ ≥ λ`), `HasComponentHessianBound`, global
   `HasLipschitzHessianOn`, and Gram factorizations (`ridgeLogisticUnregGram`,
   `ridgeLogisticFullGram`), and exhibits the concrete anisotropic `p = 2, n = 4` witness
   `ridgeWitness_main_theorems_instantiated` and `ridgeWitness_gram_and_variants_instantiated`.
10. **Source Discrepancy Counterexamples (`Errata.lean`)**:
    Provides compiling counterexamples over `EuclideanSpace ℝ (Fin 2)` and
    `Matrix (Fin 2) (Fin 2) ℝ` for all six statement discrepancies documented in
    `## Formalization Notes`.

---

## Section-to-Module Map (`Papers.arxiv_1608_02875`)

| Paper Section / Appendix | Module | Lines | Main Scope |
|:--- |:--- | ---: |:--- |
| Sec. 1–2 (Eqs. (1), (3)–(4), Defs. 1–2) | [`Defs.lean`](Papers/arxiv_1608_02875/Defs.lean) | 1,046 | Finite-sum objective, Hessian, norms, rates, subspace embeddings, coherence |
| Sec. 2.2, App. A (Lemmas 12–13) | [`MatrixConcentration.lean`](Papers/arxiv_1608_02875/MatrixConcentration.lean) | 1,151 | Uniform sampling, Matrix Bernstein/Chernoff, coherence sampling, refinement |
| Sec. 3, App. B (Theorem 3, Eqs. (6)–(9)) | [`InexactNewton.lean`](Papers/arxiv_1608_02875/InexactNewton.lean) | 1,287 | Local Taylor calculus; linear, superlinear, linear-quadratic, quadratic convergence |
| Sec. 4–5, App. C–E | [`AdaptiveRefinement.lean`](Papers/arxiv_1608_02875/AdaptiveRefinement.lean) | 1,420 | Adaptive $(1 - \delta)^T$ product chain rule, stopping bound, measurability, orbit invariance |
| Sec. 4, App. D (Algs. 3–4, Thms. 4–5, Cor. 6) | [`ReSubSketchNewton.lean`](Papers/arxiv_1608_02875/ReSubSketchNewton.lean) | 1,379 | Refined Sub-sampled & Sketch Newton, uniform-coherence sampling |
| Sec. 5.1, 5.3–5.4, App. C (Alg. 6, Thms. 7, 10–11) | [`UnifyingFramework.lean`](Papers/arxiv_1608_02875/UnifyingFramework.lean) | 643 | Unifying framework (Thm. 7), inexact subsampled Newton (Thm. 10), Alg. 6 & Thm. 11 |
| Sec. 5.2, App. A/C (Algs. 7–8, Thms. 8–9) | [`RegularizedSubNewton.lean`](Papers/arxiv_1608_02875/RegularizedSubNewton.lean) | 889 | `NewSamp` (Alg. 7, Thm. 8) and `RegSubNewton` (Alg. 8, Thm. 9) |
| Sec. 1, Sec. 4, App. E (Algs. 1–2, 5, Thms. 14–15) | [`SubsampledVariants.lean`](Papers/arxiv_1608_02875/SubsampledVariants.lean) | 718 | `SubNewton` (Thm. 14), `SkeNewton` (Thm. 15), and Preconditioned Newton-CG (Alg. 5) |
| Sec. 6 (lines 710–745) | [`RidgeLogistic.lean`](Papers/arxiv_1608_02875/RidgeLogistic.lean) | 1,320 | Ridge Logistic objective, Gram decompositions, concrete `p = 2, n = 4` witness |
| Sec. 1, 3–5, App. A, C, D | [`Errata.lean`](Papers/arxiv_1608_02875/Errata.lean) | 882 | Compiling counterexamples for the 6 documented statement discrepancies |
