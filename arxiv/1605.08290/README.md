# A Note on Alternating Minimization Algorithms: Bregman Frame

Lean 4 formalization of Tao Sun and Lizhi Cheng, *"A note on alternating minimization algorithms: Bregman frame"*, `arXiv:1605.08290v1` (`Bregman_frames_for_alternating_minimization_algorithm.tex`, 2016-05-25).

## Formalization Notes

The notes below record clarified hypotheses, notation adjustments, and statement discrepancies observed in the compiled LaTeX source of Tao Sun and Lizhi Cheng, *"A note on alternating minimization algorithms: Bregman frame"*, `arXiv:1605.08290v1` (`Bregman_frames_for_alternating_minimization_algorithm.tex`, 2016-05-25), together with explicit counterexamples formalized in `Papers/arxiv_1605_08290/ErrataCounterexamples.lean` (items 1–5) and the corresponding formalizations proved in the main modules.

---

### 1. Proposition 2 (lines 154–159): missing value-convergence hypothesis

- **Paper statement (`arXiv:1605.08290v1`, lines 154–159)**: For a proper lower semicontinuous function $J : \mathbb{R}^N \to (-\infty, +\infty]$, if $v^k \in \partial J(x^k)$, $v^k \to v$, and $x^k \to x$, then $v \in \partial J(x)$.
- **Issue**: For non-continuous proper lower semicontinuous functions, graph closedness of the limiting (Mordukhovich) subdifferential requires the additional value-convergence condition $J(x^k) \to J(x)$.
- **Counterexample (`prop2_counterexample_without_value_conv`)**: Let $J(t) = t$ for $t \le 0$ and $J(t) = 1$ for $t > 0$ (`prop2CounterexFn`). Then $J$ is proper and lower semicontinuous, $x^k = (k + 1)^{-1} \to 0$, and $0 \in \partial J(x^k)$ for every $k \in \mathbb{N}$ (since $J$ is locally constant at $x^k > 0$), yet $0 \notin \partial J(0)$ (since every nearby point $u$ with $J(u)$ close to $J(0) = 0$ satisfies $u \le 0$, where every Fréchet subgradient has slope $\ge 1$).
- **Formalized statement (`limitingSubdiff_closed_of_tendsto_val` in `PreliminaryTools.lean`)**: Adding $J(x^k) \to J(x)$ (equivalently $(J(x^k)).\mathrm{toReal} \to (J(x)).\mathrm{toReal}$ with $J(x^k), J(x)$ finite) restores $v \in \partial J(x)$.

---

### 2. Lemma 1 (lines 221–246) and Eq. (18): pointwise vs. uniform strong convexity

- **Paper statement (`arXiv:1605.08290v1`, lines 221–230)**: Under Eq. (18), stated as $\min\{\nu_{\phi^k}, \nu_{\psi^k}\} > 0$, there exists a constant $\rho > 0$ such that $\Phi(x^k) - \Phi(x^{k+1}) \ge \rho \|x^k - x^{k+1}\|_2^2$. In the proof (line 232), $\rho$ is set to $\min\{\nu_{\phi^k}, \nu_{\psi^k}\}$, which depends on $k$ (and omits the factor $\tfrac{1}{2}$ from Proposition 1 when $\nu_{\phi^k}$ is the strong convexity modulus).
- **Issue**: Pointwise positivity $\min\{\nu_{\phi^k}, \nu_{\psi^k}\} > 0$ for each $k$ does not guarantee a single $k$-independent constant $\rho > 0$ when $\nu_{\phi^k}, \nu_{\psi^k} \to 0$.
- **Counterexample (`lemma1_counterexample_nonuniform_strong_convexity`)**: Take $H(y, z) = -y$, $f = g = 0$, and quadratic kernels $\phi^k(y) = \tfrac{1}{2(k+1)} y^2$, $\psi^k(z) = \tfrac{1}{2} z^2$, which satisfy pointwise strong convexity with $\nu_{\phi^k} = (k + 1)^{-1} > 0$, $\nu_{\psi^k} = 1 > 0$, and uniformly $1$-Lipschitz kernel gradients. The Algorithm 1 iterate sequence $y^k = \tfrac{k(k+1)}{2}$, $z^k = 0$ satisfies $y^{k+1} - y^k = k + 1$ and $\Phi(x^k) - \Phi(x^{k+1}) = k + 1 = (k + 1)^{-1} \|x^k - x^{k+1}\|_2^2$, ruling out any $k$-independent $\rho > 0$.
- **Formalized statement (`bregmanAM_sufficient_decrease_pointwise` and `bregmanAM_sufficient_decrease` in `Convergence.lean`)**: Pointwise strong convexity moduli $\nu_k > 0$ give the $k$-dependent bound $\Phi(x^{k+1}) + \tfrac{\nu_k}{2}\|x^{k+1} - x^k\|_2^2 \le \Phi(x^k)$ (`bregmanAM_sufficient_decrease_pointwise`); assuming a uniform lower bound $\inf_k \min\{\nu_{\phi^k}, \nu_{\psi^k}\} \ge \nu_{\min} > 0$ yields the $k$-independent constant $\rho = \tfrac{1}{2}\nu_{\min} > 0$ (`bregmanAM_sufficient_decrease`).

---

### 3. Lemma 2 (lines 249–277) and Eq. (23): pointwise vs. uniform gradient Lipschitzness of kernels

- **Paper statement (`arXiv:1605.08290v1`, lines 249–259)**: Under Eq. (18), boundedness of $\{x^k\}$, and Eq. (23), stated as $\max\{L_{\phi^k}, L_{\psi^k}\} < +\infty$, every cluster point of $\{x^k\}$ is a critical point of $\Phi$ (and $\|x^{k+1} - x^k\|_2 \to 0$).
- **Issue**: If $L_{\phi^k}$ grows unboundedly with $k$, then $\|\nabla \phi^k(y^{k+1}) - \nabla \phi^k(y^k)\| \le L_{\phi^k}\|y^{k+1} - y^k\|$ need not vanish even when $\|y^{k+1} - y^k\| \to 0$, so optimality of the proximal subproblem does not pass to a critical point of $\Phi$ in the limit.
- **Counterexample (`lemma2_counterexample_nonuniform_lipschitz`)**: Take $H(y, z) = \tfrac{1}{2}(y - 1)^2 + \tfrac{1}{2} z^2$, $f = g = 0$, and kernels $\phi^k(y) = \tfrac{(k+2)^2 - 1}{2} y^2$, $\psi^k(z) = \tfrac{1}{2} z^2$. Then $\phi^k$ and $\psi^k$ are uniformly $1$-strongly convex and have pointwise Lipschitz gradients with $L_{\phi^k} = (k + 2)^2 - 1 < \infty$ and $L_{\psi^k} = 1$. The Algorithm 1 iterate sequence $(y^k, z^k) = \bigl(\tfrac{k}{2(k+1)}, 0\bigr)$ is bounded and converges to $(1/2, 0)$, yet $(1/2, 0)$ is not a critical point of $\Phi$ since $\nabla \Phi(1/2, 0) = (-1/2, 0) \ne (0, 0)$.
- **Formalized statement (`bregmanAM_cluster_is_critical` in `Convergence.lean`, `multiBlock_cluster_is_critical` in `MultiBlockConvergence.lean`)**: Replacing pointwise finiteness by a uniform upper bound $\sup_k \max\{L_{\phi^k}, L_{\psi^k}\} \le L_{\max} < \infty$ ensures $\nabla \phi^k(y^{k+1}) - \nabla \phi^k(y^k) \to 0$ and $\nabla \psi^k(z^{k+1}) - \nabla \psi^k(z^k) \to 0$, so every cluster point is critical.

---

### 4. Theorem 2 (lines 309–314): missing boundedness of iterates

- **Paper statement (`arXiv:1605.08290v1`, lines 309–317)**: Under Eq. (18) and Eq. (23) (without stating boundedness of $\{x^k\}$), $\lim_{k \to \infty} \mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) = 0$. The proof cites Lemmas 2 and 3, where Lemma 2 assumes boundedness of $\{x^k\}$.
- **Issue**: Without boundedness of $\{x^k\}$ (or a lower bound on $\Phi$), the iterates can diverge with constant nonzero step size and bounded-away-from-zero subgradient norm.
- **Counterexample (`thm2_counterexample_unbounded_iterates`)**: Take $H(y, z) = -y$, $f = g = 0$, and constant quadratic kernels $\phi^k(y) = \tfrac{1}{2} y^2$, $\psi^k(z) = \tfrac{1}{2} z^2$ (satisfying uniform strong convexity $\nu_{\min} = 1$, uniform kernel Lipschitzness $L_{\max} = 1$, and globally $0$-Lipschitz $\nabla H$). The Algorithm 1 sequence $(y^k, z^k) = (k, 0)$ satisfies $\partial \Phi(x^k) = \{(-1, 0)\}$ and $\mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) = 1 \not\to 0$.
- **Formalized statement (`bregmanAM_subdiff_dist_tendsto_zero` in `Convergence.lean`, `multiBlock_subdiff_dist_tendsto_zero` in `MultiBlockConvergence.lean`)**: Adding boundedness of the iterate sequence $\{x^k\}$ (together with uniform kernel bounds $\nu_{\min} > 0$, $L_{\max} \ge 0$, and $C^1$ smoothness of $H$; on the resulting compact closure of the iterates, $\nabla_1 H$ is automatically uniformly continuous) yields $\mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) \to 0$.

---

### 5. Proposition 5 (lines 319–324): missing boundedness of iterates even for nonnegative KL objectives

- **Paper statement (`arXiv:1605.08290v1`, lines 319–324)**: If $\Phi$ is a KL function and Eq. (18) and Eq. (23) hold (without stating boundedness of $\{x^k\}$), then $\{x^k\}$ converges to a critical point of $\Phi$.
- **Issue**: Even when $\Phi \ge 0$ is $C^\infty$, globally Lipschitz-gradient, and satisfies the KL property everywhere (so $\Phi(x^k)$ is bounded below and $\|x^{k+1} - x^k\| \to 0$), an unbounded iterate sequence can drift to infinity without converging to any critical point.
- **Counterexample (`prop5_counterexample_unbounded_kl_nonneg`)**: Take $H(y, z) = (1 + y^2)^{-1} + \tfrac{1}{2} z^2$, $f = g = 0$, and constant quadratic kernels $\phi^k(y) = \tfrac{1}{2} y^2$, $\psi^k(z) = \tfrac{1}{2} z^2$. Then $\Phi \ge 0$ is $C^\infty$, has globally $6$-Lipschitz gradient, and satisfies `IsSubdiffKLFun` (its unique critical point $(0, 0)$ satisfies the Łojasiewicz inequality with exponent $\tfrac{1}{2}$). Starting from $(y^0, z^0) = (1, 0)$, the Algorithm 1 sequence satisfies $z^k = 0$ and $y^{k+1} - y^k = 2 y^{k+1} / (1 + (y^{k+1})^2)^2 > 0$ with $y^k \ge 1$, so $y^k \to +\infty$ and $\{x^k\}$ fails to converge.
- **Formalized statement (`bregmanAM_kl_tendsto` in `Convergence.lean`, `multiBlock_kl_tendsto` in `MultiBlockConvergence.lean`)**: Adding boundedness of $\{x^k\}$ (together with uniform kernel bounds $\nu_{\min} > 0$, $L_{\max} \ge 0$, and Lipschitzness of $\nabla_1 H$ on bounded sets) yields finite-length convergence $\sum_k \|x^{k+1} - x^k\| < \infty$ and $x^k \to x^*$ with $0 \in \partial \Phi(x^*)$.

---

### 6. Definition 2 (lines 183–197): concavity of the Kurdyka–Łojasiewicz desingularizing function

- **Paper statement (`arXiv:1605.08290v1`, lines 183–197)**: Definition 2 cites Attouch–Bolte–Svaiter (2013) and Bolte–Sabach–Teboulle (2014) and requires $\varphi : [0, \eta) \to \mathbb{R}^+$ to be continuous with $\varphi(0) = 0$, $C^1$ on $(0, \eta)$, and $\varphi'(s) > 0$ for $s \in (0, \eta)$, omitting explicit mention of concavity of $\varphi$ on $[0, \eta)$.
- **Formalized statement (`VariationalAnalysis.IsSubdiffKLFun`, `VariationalAnalysis.SatisfiesSubdiffKLOn`, and `satisfiesSubdiffKLOn_iff_dist` in `PreliminaryTools.lean`)**: The standard KL descent argument cited in Proposition 5 (Attouch–Bolte–Svaiter 2013, Lemma 2.6) relies on concavity of $\varphi$ on $[0, \eta)$ to apply $\varphi(a) - \varphi(b) \ge \varphi'(a)(a - b)$. Accordingly, the formalized KL predicate (`TauCeti.IsDesingularizingOn`) restores concavity of the desingularizing function on $[0, \eta)$ in agreement with the cited references, and treats empty $\partial J(x)$ vacuously (avoiding Mathlib's `Metric.infDist 0 ∅ = 0` default).

---

### 7. Lemma 3 (lines 279–308): local Lipschitzness of partial gradients on bounded sets

- **Paper statement (`arXiv:1605.08290v1`, lines 279–308)**: Under Eq. (23), Lemma 3 proves $\mathrm{dist}(\mathbf{0}, \partial \Phi(x^{k+1})) \le L \|x^{k+1} - x^k\|_2$ by applying $\|\nabla_y H(y^{k+1}, z^{k+1}) - \nabla_y H(y^{k+1}, z^k)\|_2 \le L_y \|z^{k+1} - z^k\|_2$ on line 304, using a constant $L_y$ not stated alongside Eqs. (4)–(5) (which assume blockwise Lipschitzness in each argument with the other fixed).
- **Formalized statement (`bregmanAM_relative_error_pointwise` and `bregmanAM_relative_error_uniform` in `Convergence.lean`, `multiBlock_relative_error_pointwise` and `multiBlock_relative_error_uniform` in `MultiBlockConvergence.lean`)**: The pointwise bound holds for general $C^1$ couplings without extra Lipschitzness (and Theorem 2 likewise holds without it via uniform continuity on the compact closure of bounded iterates). For a $k$-independent constant $L > 0$ (as used in Proposition 5 and its multi-block analogue), the formalization makes the tacit bounded-set local Lipschitz hypothesis explicit via `hg₁_lip_bdd` (and `hg_lip_bdd` in the multi-block setting), which holds automatically for quadratic couplings such as $H(y, z) = \|A y - z\|_2^2$ in Eq. (2).

---

### 8. Section 4, Eq. (33) (lines 333–335): index notation typo in the multi-block Bregman term

- **Paper statement (`arXiv:1605.08290v1`, lines 333–335)**: The multi-block update display Eq. (33) prints $B_{\phi_i^k}(y, y^k)$ inside the $i$-th block minimization over $x \in \mathbb{R}^{n_i}$.
- **Formalized statement (`IsMultiBlockBregmanAMSeq` in `MultiBlockFrame.lean`)**: This copy-paste notation typo from the two-block update is read as the intended $i$-th block Bregman term $B_{\phi_i^k}(x, x_i^k)$, which reduces identically to the two-block Algorithm 1 when $n = 2$ (`isBregmanAMSeq_iff_isMultiBlockBregmanAMSeq_fin2`).

## Source & Attribution

- **Title**: *A note on alternating minimization algorithms: Bregman frame*
- **Author(s)**: Tao Sun, Lizhi Cheng
- **Copyright**: Copyright © 2016 Tao Sun, Lizhi Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1605.08290 (`arXiv:1605.08290v1`, `Bregman_frames_for_alternating_minimization_algorithm.tex`, 2016-05-25); arXiv `math.NA` (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- Every compiled definition, algorithm, proposition, lemma, theorem, and Section 4 multi-block/hybrid extension of `arXiv:1605.08290v1` (`Bregman_frames_for_alternating_minimization_algorithm.tex`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- All declarations live inside `namespace Papers.arxiv_1605_08290`, stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`bregmanDivergence`, `VariationalAnalysis.frechetSubdiff`, `VariationalAnalysis.limitingSubdiff`, `VariationalAnalysis.IsSubdiffKLFun`, `TauCeti.omegaLimitSet`, `Optimization.weightedL1`, `Optimization.weightedGroupL21`, `EuclideanSpace.softThreshold`, `Optimization.blockSoftThreshold`, `WithLp 2`).
- In Lemma 3 (`Bregman_frames_for_alternating_minimization_algorithm.tex`, line 304; see `## Formalization Notes`, item 7), the uniform subgradient relative-error bound uses a local Lipschitz modulus $L_y$ for $\nabla_y H$ on a bounded set containing the iterates; this tacit hypothesis is made explicit via `hg₁_lip_bdd` in `bregmanAM_relative_error_uniform` and `bregmanAM_kl_tendsto` (and holds automatically for quadratic couplings such as $H(y, z) = \|A y - z\|_2^2$ in Eq. (2)), whereas `bregmanAM_relative_error_pointwise` and `bregmanAM_subdiff_dist_tendsto_zero` (Theorem 2) hold for general $C^1$ couplings without `hg₁_lip_bdd`.
- Statement discrepancies, clarified hypotheses, and notation notes for `arXiv:1605.08290v1` (Proposition 2 value convergence, uniform vs. pointwise kernel constants in Lemmas 1–2, iterate boundedness in Theorem 2 and Proposition 5, Definition 2's KL desingularizer concavity, Lemma 3's bounded-set partial-gradient Lipschitzness, and Section 4 Eq. (33)'s index typo) are documented in `## Formalization Notes`, with compiling counterexamples for items 1–5 in `Papers/arxiv_1605_08290/ErrataCounterexamples.lean` and sharp amended theorems in `PreliminaryTools.lean`, `Convergence.lean`, `MultiBlockFrame.lean`, and `MultiBlockConvergence.lean`.

## Module Map

| Module | Paper correspondence | Key declarations (`Papers.arxiv_1605_08290.*`) |
| --- | --- | --- |
| `Papers/arxiv_1605_08290/BregmanFrame.lean` | Sections 1–2: Model Eq. (1), Proposition 1, Algorithm 1, `AM`/`PLAM`/`AAM`/`AM-PLAM` reductions | `twoBlockCompositeObj`, `bregmanDivergence_nonneg_of_convexOn`, `convexOn_bregmanDivergence`, `bregmanDivergence_ge_half_mul_norm_sq_of_strongConvexOn`, `bregmanDivergence_quadForm_euclidean`, `IsBregmanAMSeq`, `isBregmanAMSeq_zero_iff_isAMSeq`, `isBregmanAMSeq_aam_iff_isAAMSeq`, `isBregmanAMSeq_plam_iff_isPLAMSeq`, `isBregmanAMSeq_amplam_iff_isAMPLAMSeq` |
| `Papers/arxiv_1605_08290/PreliminaryTools.lean` | Section 3.1: Definitions 1–2, Propositions 2–4 | `mem_frechetSubdiff_iff_inner`, `limitingSubdiff_closed_of_tendsto_val`, `subdiff_stronglyConvex_min_bound`, `mem_limitingSubdiff_twoBlock_iff`, `zero_mem_limitingSubdiff_twoBlock_iff`, `satisfiesSubdiffKLOn_iff_dist` |
| `Papers/arxiv_1605_08290/Convergence.lean` | Section 3.2: Theorem 1, Lemmas 1–3, Theorem 2, Proposition 5 | `bregmanAM_monotone_descent`, `bregmanAM_sufficient_decrease_pointwise`, `bregmanAM_sufficient_decrease`, `bregmanAM_step_tendsto_zero`, `bregmanAM_cluster_is_critical`, `bregmanAM_relative_error_pointwise`, `bregmanAM_relative_error_uniform`, `bregmanAM_subdiff_dist_tendsto_zero`, `bregmanAM_kl_tendsto` |
| `Papers/arxiv_1605_08290/MultiBlockFrame.lean` | Section 4: Multi-block Bregman AM frame (Eqs. (32)–(33)), `n = 2` reduction, descent, and multi-block criticality | `multiBlockCompositeObj`, `IsMultiBlockBregmanAMSeq`, `isBregmanAMSeq_iff_isMultiBlockBregmanAMSeq_fin2`, `multiBlock_monotone_descent`, `multiBlock_sufficient_decrease`, `zero_mem_limitingSubdiff_multiBlock_iff` |
| `Papers/arxiv_1605_08290/MultiBlockConvergence.lean` | Section 4: Multi-block generalizations of Lemmas 2–3, Theorem 2, Proposition 5 | `multiBlock_step_tendsto_zero`, `multiBlock_cluster_is_critical`, `multiBlock_relative_error_pointwise`, `multiBlock_relative_error_uniform`, `multiBlock_subdiff_dist_tendsto_zero`, `multiBlock_kl_tendsto` |
| `Papers/arxiv_1605_08290/HybridExample.lean` | Section 1 (Eq. (2)) & Section 4 (`PLAM-AM` hybrid scheme) | `IsPLAMAMSeq`, `isBregmanAMSeq_plamam_iff_isPLAMAMSeq`, `problem2Obj`, `coercive_problem2Obj`, `isPLAMAMSeq_problem2_iff_eq_softThreshold`, `isSubdiffKLFun_problem2Obj`, `plamam_problem2_kl_tendsto` |
| `Papers/arxiv_1605_08290/IntendedWitnesses.lean` | Non-vacuity witnesses for main convergence theorems | `exists_problem2_plamam_kl_witness`, `exists_bregmanAM_kl_witness`, `exists_multiBlock_kl_witness` |
| `Papers/arxiv_1605_08290/ErrataCounterexamples.lean` | Counterexamples for `## Formalization Notes` items 1–5 | `prop2_counterexample_without_value_conv`, `lemma1_counterexample_nonuniform_strong_convexity`, `lemma2_counterexample_nonuniform_lipschitz`, `thm2_counterexample_unbounded_iterates`, `prop5_counterexample_unbounded_kl_nonneg` |
