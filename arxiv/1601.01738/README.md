# Generalized Tensor Eigenvalue Complementarity Problems (`arXiv:1601.01738v1`)

Lean 4 formalization of Yu, Song, Xu, and Yu's theory of generalized tensor eigenvalue complementarity problems (TEiCP), monotone spectral projected gradient optimization (`SPG1` and curvilinear `SPG2`), comparison algorithms (`SPP`, `SPA`, `SSPA`), and benchmark examples.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled LaTeX source `ProjectedGradientmethods.tex` (`arXiv:1601.01738v1`, `2016-01-07`, lines `1–901` up to `\end{document}`). Every entry is backed by a compiling Lean counterexample on genuine tensor/Euclidean-space carriers satisfying the paper's standing assumptions, together with the corresponding repaired Lean theorem(s). Uncompiled post-`\end{document}` draft material (`lines 904–1104`) is excluded from both formalization and this list.

---

### 1. Copositivity vs. Sign of Pareto Eigenvalues (`Section 2, line 216`)

- **Compiled source (`arXiv:1601.01738v1`, line 216)**: The text states that a symmetric tensor $\mathcal{A}$ is copositive (strictly copositive) if and only if all of its Pareto H-eigenvalues or Z-eigenvalues are nonnegative (positive, respectively), citing Song–Qi (`[SQ15-JGO]`).
- **Note**: In TEiCP (`line 146`), Pareto eigenpairs are defined by $(\lambda \mathcal{B} - \mathcal{A}) x^{m-1} \ge 0$, which corresponds to maximizing $\lambda(x) = \mathcal{A} x^m / \mathcal{B} x^m$. In `[SQ15-JGO]`, the inequality is written in the opposite sign ($\mathcal{A} x^{m-1} - \lambda \mathcal{B} x^{m-1} \ge 0$ for minimization), which negates the Pareto eigenvalues. Under the paper's convention `(2)` (`line 146`), a symmetric non-copositive tensor can still have every Pareto Z-eigenvalue and every Pareto H-eigenvalue strictly positive.
- **Lean counterexample**: [`Papers.arxiv_1601_01738.exists_line216_copositive_pareto_counterexample`](Papers/arxiv_1601_01738/CopositivitySpectrum.lean#L175-L240) constructs the symmetric order-2 dimension-2 tensor $A = \mathrm{ofMatrix}\ !![-1, 3; 3, 0]$. Although $A$ fails copositivity ($A x^2 = -1 < 0$ at $x = (1, 0)^T$), every Pareto Z-eigenvalue and every Pareto H-eigenvalue of $A$ is strictly positive (the unique value is $(-1 + \sqrt{37})/2 > 2$).
- **Amended theorems**: [`Papers.arxiv_1601_01738.isCopositive_iff_forall_neg_paretoZ_nonpos`](Papers/arxiv_1601_01738/CopositivitySpectrum.lean#L139-L143), [`Papers.arxiv_1601_01738.isStrictlyCopositive_iff_forall_neg_paretoZ_neg`](Papers/arxiv_1601_01738/CopositivitySpectrum.lean#L148-L153), [`Papers.arxiv_1601_01738.isCopositive_iff_forall_neg_paretoH_nonpos`](Papers/arxiv_1601_01738/CopositivitySpectrum.lean#L157-L161), and [`Papers.arxiv_1601_01738.isStrictlyCopositive_iff_forall_neg_paretoH_neg`](Papers/arxiv_1601_01738/CopositivitySpectrum.lean#L165-L170) establish the sharp equivalence: $\mathcal{A}$ is copositive (strictly copositive) if and only if all Pareto Z-/H-eigenvalues of $-\mathcal{A}$ are $\le 0$ ($< 0$).

---

### 2. Proposition 3: Copositive $\mathcal{B}$ Hypothesis and $\lambda_{TCP}^{\min}$ Identity (`Section 2, lines 219–225`)

- **Compiled source (`arXiv:1601.01738v1`, Proposition 3, lines 219–225)**: Assuming $\mathcal{A}, \mathcal{B} \in \mathbb{S}^{[m,n]}$ with $\mathcal{B}$ copositive, Proposition 3 states $\lambda_{TCP}^{\max} = \max\{\lambda(x) : x \in \mathbb{S}^{n-1}_+\}$ and $\lambda_{TCP}^{\min} = \min\{\lambda(x) : x \in \mathbb{S}^{n-1}_+\}$.
- **Discrepancies**:
  1. **Merely copositive $\mathcal{B}$ (`lines 219–220`)**: When $\mathcal{B}$ is only copositive rather than strictly copositive, $\mathcal{B} x^m$ can vanish on $\mathbb{S}^{n-1}_+$, so $\lambda(x)$ can be unbounded above on $\mathbb{S}^{n-1}_+ \cap \{\mathcal{B} x^m > 0\}$ even while $\lambda_{TCP}^{\max}$ is finite.
  2. **Minimum Pareto eigenvalue (`lines 223–224`)**: Even when $\mathcal{B}$ is positive definite, a global minimizer of $\lambda(x)$ on $\mathbb{S}^{n-1}_+$ satisfies the KKT condition for minimization ($(\mathcal{A} - \lambda \mathcal{B}) x^{m-1} \ge 0$) rather than the TEiCP maximization sign $(\lambda \mathcal{B} - \mathcal{A}) x^{m-1} \ge 0$, so $\min_{x \in \mathbb{S}^{n-1}_+} \lambda(x)$ can be strictly smaller than every Pareto eigenvalue.
- **Lean counterexamples**:
  1. [`Papers.arxiv_1601_01738.exists_prop3_copositive_counterexample`](Papers/arxiv_1601_01738/RayleighOptimization.lean#L791-L878) exhibits symmetric order-4 tensors $A = \mathrm{diag}(1, 1)$ and copositive $B = \mathrm{diag}(1, 0)$ in $\mathbb{S}^{[4,2]}$ where `1` is the greatest Pareto eigenvalue, yet `rayleigh A B x` exceeds every $M \in \mathbb{R}$ on $\mathbb{S}^1_+ \cap \{B x^4 > 0\}$.
  2. [`Papers.arxiv_1601_01738.exists_prop3_min_counterexample`](Papers/arxiv_1601_01738/RayleighOptimization.lean#L884-L1007) exhibits symmetric $A = \mathrm{ofMatrix}\ !![1, 3; 3, 2]$ and positive-definite $B = I_2$ in $\mathbb{S}^{[2,2]}$ where $\min_{x \in \mathbb{S}^1_+} \lambda(x) = 1$, yet every Pareto eigenvalue satisfies $\lambda > 4$ (the unique Pareto eigenvalue is $(3 + \sqrt{37})/2$).
- **Amended theorems**: [`Papers.arxiv_1601_01738.isGreatest_teicpEigenvalueSet_sSup_rayleigh`](Papers/arxiv_1601_01738/RayleighOptimization.lean#L672-L708) proves $\lambda_{TCP}^{\max} = \max_{x \in \mathbb{S}^{n-1}_+} \lambda(x)$ under `B.IsStrictlyCopositive`, while [`Papers.arxiv_1601_01738.sInf_rayleigh_le_of_mem_teicpEigenvalueSet`](Papers/arxiv_1601_01738/RayleighOptimization.lean#L713-L740) and [`Papers.arxiv_1601_01738.isGreatest_teicpEigenvalueSet_neg_sInf_rayleigh`](Papers/arxiv_1601_01738/RayleighOptimization.lean#L746-L785) show $\min_{x \in \mathbb{S}^{n-1}_+} \lambda(x) \le \lambda$ for all Pareto eigenvalues and identify $-\min_{x \in \mathbb{S}^{n-1}_+} \lambda(x)$ as $\lambda_{TCP}^{\max}(-\mathcal{A}, \mathcal{B})$.

---

### 3. Non-Convexity of $\Omega = \mathbb{S}^{n-1}_+$ and Projection Variational Inequality (`Section 3, lines 278–289`)

- **Compiled source (`arXiv:1601.01738v1`, lines 278–282)**: The derivation of Lemma 1 states that $\Omega = \mathbb{S}^{n-1}_+$ is a closed convex set and infers the convex projection variational inequality $(v - P_\Omega(v))^T (u - P_\Omega(v)) \le 0$ for all $u \in \Omega$ and $v \in \mathbb{R}^n$.
- **Note**: For every dimension $n \ge 2$, $\Omega = \mathbb{S}^{n-1}_+$ is not convex, the best approximation $P_\Omega(v)$ can violate the variational inequality, and the quadratic Lemma 1 bound fails when $\|x\|_2 < 1$.
- **Lean counterexamples**:
  - [`Papers.arxiv_1601_01738.not_convex_nonnegUnitSphere`](Papers/arxiv_1601_01738/SphereProjectionGeometry.lean#L215-L246): $\Omega$ is non-convex for all $n \ge 2$.
  - [`Papers.arxiv_1601_01738.exists_projection_variational_ineq_failure`](Papers/arxiv_1601_01738/SphereProjectionGeometry.lean#L252-L300): for $v = (-1/4, -1/2)^T$, $p = (1, 0)^T \in P_\Omega(v)$, and $u = (0, 1)^T \in \Omega$, one has $(v - p)^T(u - p) = 3/4 > 0$.
  - [`Papers.arxiv_1601_01738.exists_norm_lt_one_lemma1_failure`](Papers/arxiv_1601_01738/SphereProjectionGeometry.lean#L773-L812): when $\|x\|_2 < 1$ (`x = (1/2, 0)^T`, `g = 0`, `β = 1`), $(1/\beta)\|d_\beta(x)\|^2 > g^T d_\beta(x)$.
- **Amended proof & theorems**: Despite the invalid convexity step, Lemma 1 / Eq. `(9)` itself holds for all $x \in \Omega$ satisfying $x^T g = 0$ via the Bauschke–Bui–Wang cone-sphere projection formula outside the polar cone, formalized in [`Papers.arxiv_1601_01738.inv_mul_norm_sq_nonnegProjGradStep_le_inner`](Papers/arxiv_1601_01738/SphereProjectionGeometry.lean#L543-L607) and [`Papers.arxiv_1601_01738.inner_nonnegProjGradStep_ge`](Papers/arxiv_1601_01738/SphereProjectionGeometry.lean#L613-L619).

---

### 4. Unnormalized `SPG1` Update Exits $\Omega$ (`Algorithm 1, line 271; Section 4, line 343`)

- **Compiled source (`arXiv:1601.01738v1`, lines 271, 343)**: Step 3 of Algorithm 1 (`SPG1`, `line 271`) sets $x_{k+1} = x_k + \alpha_k d_k$ with $z_k = P_\Omega(x_k + \beta_k g_k) \in \Omega$, $d_k = z_k - x_k$, and $\alpha_k \in (0, 1]$ from Armijo backtracking `(8)`. Line 343 states that $\{x_k\}$ always remain in $\Omega$.
- **Note**: Whenever $d_k \ne 0$ and Armijo backtracking halves $\alpha_k < 1$, the chord point $x_{k+1} = (1 - \alpha_k) x_k + \alpha_k z_k$ is a strict convex combination of two distinct unit vectors, so $\|x_{k+1}\|_2 < 1$ and $x_{k+1} \notin \Omega$ (`Papers.arxiv_1601_01738.norm_convex_comb_lt_one`). Because Lemma 1 fails when $\|x\|_2 < 1$, subsequent iterates no longer satisfy `(9)` without re-projecting onto $\Omega$.
- **Lean counterexample**: [`Papers.arxiv_1601_01738.exists_spg1_unnormalized_leaves_sphere`](Papers/arxiv_1601_01738/SpectralProjectedGradient.lean#L509-L665) exhibits symmetric $A = \mathrm{ofMatrix}\ !![1, 2; 2, -10]$, $B = I_2$, and $x_0 = (1, 0)^T \in \Omega$ with $\beta_0 = 1/\|g(x_0)\| = 1/4$: for every $\rho \in (0, 1)$, the unnormalized step $x_1 = x_0 + \alpha_0 d_0$ has $\|x_1\|_2 < 1$ and $x_1 \notin \Omega$.
- **Amended algorithm & convergence**: Radially normalizing [`Papers.arxiv_1601_01738.spg1Step`](Papers/arxiv_1601_01738/SpectralProjectedGradient.lean#L669-L677) as $(x_k + \alpha_k d_k) / \|x_k + \alpha_k d_k\|_2$ preserves $0$-homogeneous objectives (`rayleigh`, `logMerit`), keeps all iterates in $\Omega$ ([`Papers.arxiv_1601_01738.spg1Seq_mem_nonnegUnitSphere`](Papers/arxiv_1601_01738/SpectralProjectedGradient.lean#L750-L761)), and yields full Theorem 1 convergence in [`Papers.arxiv_1601_01738.spg1_global_convergence`](Papers/arxiv_1601_01738/SpectralProjectedGradient.lean#L1121-L1215).

---

### 5. Section 4 BB Safeguard Bounds (`Section 4, line 347`)

- **Compiled source (`arXiv:1601.01738v1`, line 347)**: Section 4 specifies $\beta_{\max} = 1 / \|g_k\|$ and $\beta_{\min} = \|g_k\|$ for the Barzilai–Borwein safeguarding formula $\beta_{k+1} = \max\{\beta_{\min}, \min\{\beta_{\max}, a_k/b_k\}\}$ of Steps 4 (`lines 272–274, 327–329`).
- **Note**: Whenever $\|g_k\| > 1$, one has $\beta_{\max} = 1/\|g_k\| < \|g_k\| = \beta_{\min}$, so the safeguard interval $[\beta_{\min}, \beta_{\max}]$ is empty and `spgBBStep` violates the bounded-step invariant required in Theorem 1.
- **Lean counterexample**: [`Papers.arxiv_1601_01738.exists_sec4_bb_safeguard_empty`](Papers/arxiv_1601_01738/AlternativeAlgorithms.lean#L257-L307) exhibits symmetric $A = \mathrm{ofMatrix}\ !![1, 2; 2, -10]$, $B = I_2$, and $x_0 = (1, 0)^T \in \Omega$ where $\|g(x_0)\| = 4 > 1$, giving $\beta_{\max} = 1/4 < 4 = \beta_{\min}$, `Set.Icc β_min β_max = ∅`, and `spgBBStep β_min β_max s y ∉ Set.Icc β_min β_max`.
- **Amended hypotheses**: Fixed positive safeguards $0 < \beta_{\min} \le \beta_{\max}$ (with initial $\beta_0 \in [\beta_{\min}, \beta_{\max}]$) are assumed explicitly in [`Papers.arxiv_1601_01738.spgBBStep_mem_Icc`](Papers/arxiv_1601_01738/SpectralProjectedGradient.lean#L187-L193) and all `SPG1`/`SPG2` convergence theorems.

---

### 6. Gradient Scaling Factor $m$ and Boundary Stopping Criterion in `SPA` / `SSPA` (`Section 4, lines 377, 383, 399`)

- **Compiled source (`arXiv:1601.01738v1`, Algorithms 4 and 5, lines 377, 383, 399)**:
  1. Line 377 (`SPA`) defines the gradient as $g(x_k) = \nabla f(x_k) = \mathcal{A}(x_k)^{m-1} - \lambda_k \mathcal{B}(x_k)^{m-1}$, and line 399 (`SSPA`) sets $\nabla \hat{f}(x_k) = y(x_k) + r_k m x_k$ with $y(x_k) = \mathcal{A}(x_k)^{m-1} - \lambda_k \mathcal{B}(x_k)^{m-1}$.
  2. Line 383 (`SPA`) terminates only when $\|g(x_k)\| \le \epsilon$.
- **Discrepancies**:
  1. By `(4)` (`line 184`), when $\mathcal{B} x_k^m = 1$, the actual gradient of the Rayleigh quotient is $\nabla \lambda(x_k) = m (\mathcal{A} x_k^{m-1} - \lambda_k \mathcal{B} x_k^{m-1})$, which differs from `spaDirection` by a factor of $m$.
  2. At a boundary TEiCP solution $x^*$ with inactive components $x^*_i = 0$ where $(\lambda^* \mathcal{B} - \mathcal{A}) (x^*)^{m-1}_i > 0$, the vector $g(x^*) = \mathcal{A}(x^*)^{m-1} - \lambda^* \mathcal{B}(x^*)^{m-1}$ can have strictly positive norm even though $x^*$ is already an exact solution (unlike the projected gradient step `d_β(x*) = 0`).
- **Lean counterexamples & identity**:
  - [`Papers.arxiv_1601_01738.rayleighGrad_eq_m_smul_spaDirection`](Papers/arxiv_1601_01738/AlternativeAlgorithms.lean#L680-L684) proves $\nabla \lambda(x) = m \cdot (\mathcal{A} x^{m-1} - \lambda \mathcal{B} x^{m-1})$ when $\mathcal{B} x^m = 1$, and [`Papers.arxiv_1601_01738.exists_spa_grad_factor_mismatch_fin2`](Papers/arxiv_1601_01738/AlternativeAlgorithms.lean#L689-L721) constructs an explicit witness on `CubicTensor 2 2 ℝ` where `rayleighGrad` and `spaDirection` are unequal.
  - [`Papers.arxiv_1601_01738.exists_spa_boundary_gradient_nonzero_fin2`](Papers/arxiv_1601_01738/AlternativeAlgorithms.lean#L788-L859) constructs a symmetric tensor $A \in \mathbb{S}^{[4,2]}$ with $B = \mathcal{E}$ (`cpzIdentityTensor 4 2`) and boundary TEiCP solution $x^* = (1, 0)^T \in \Omega$ satisfying `IsTEiCPSolution A B (rayleigh A B x*) x*` while `‖spaDirection A B x*‖ = 1` (preventing termination for every tolerance $\epsilon < 1$). In contrast, [`Papers.arxiv_1601_01738.nonnegProjGradStep_rayleighGrad_eq_zero_iff_isTEiCPSolution`](Papers/arxiv_1601_01738/RayleighOptimization.lean#L592-L625) characterizes normalized TEiCP solutions exactly via vanishing of the projected step `d_β(x)`.

## Source & Attribution

- **Title**: *Spectral projected gradient methods for generalized tensor eigenvalue complementarity problem* (compiled TeX title in `ProjectedGradientmethods.tex`: *Spectral projected gradient method for generalized tensor eigenvalue complementarity problem*)
- **Authors**: Gaohang Yu, Yisheng Song, Yi Xu, and Zefeng Yu
- **Copyright**: Copyright © 2016 Gaohang Yu, Yisheng Song, Yi Xu, and Zefeng Yu (retained by the original authors under the license below)
- **Source**: [arXiv:1601.01738v1](https://arxiv.org/abs/1601.01738v1) — formalized strictly from compiled `arXiv:1601.01738v1` (`2016-01-07`, `math.OC`, `ProjectedGradientmethods.tex` lines `1–901` up to `\end{document}`; no DOI supplied)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) — full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1601_01738/*.lean` and `README.md`) is an AI-generated adapted work translating the mathematical definitions, theorems, algorithms, benchmark tensor examples, and proofs of the source preprint into Lean 4, including explicit repairs and counterexamples for compiled-source statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Axioms**: Every formalized definition, theorem, benchmark bound, and formalization note counterexample compiles cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Scope boundary**:
  - All mathematical definitions, structural characterizations, optimization reformulations, Armijo line-search termination, global convergence theorems (`SPG1`, `SPG2`, Rayleigh quotient, and logarithmic merit), Section 4 algorithmic specifications (`SPP`, `SPA`, `SSPA`, quadratic interpolation, stopping criteria), and all six benchmark tensor examples (`Examples 1–6`, including Pareto eigenvalue bounds matching Tables 1–3 and global SPG convergence) in compiled lines `1–901` are formalized.
  - Empirical MATLAB R2014b timing measurements, iteration counts, 100 random-start statistics (Tables 1–5), Figures 1–12 (whose `.eps` files are absent from the staged arXiv source), and post-`\end{document}` draft fragments (`lines 904–1104` of `ProjectedGradientmethods.tex`) are outside the formalization scope.

## Section-to-Module Mapping

| Source Section (`ProjectedGradientmethods.tex`) | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 1 (`lines 84–159`), Section 2 (`lines 160–173`) | [`TEiCP.lean`](Papers/arxiv_1601_01738/TEiCP.lean) | Generalized eigenpairs, CPZ Z-identity tensor, TEiCP & Pareto Z-/H-eigenpairs, semi-symmetrization uniqueness, principal sub-tensor decomposition (Proposition 1) |
| Section 2 (`line 177`), Section 3 (`lines 278–293`) | [`SphereProjectionGeometry.lean`](Papers/arxiv_1601_01738/SphereProjectionGeometry.lean) | Nonnegative unit sphere $\Omega$, non-convexity & projection VI counterexamples, Bauschke–Bui–Wang cone-sphere projection, Lemma 1 ascent inequality & interior-ray failure |
| Section 2 (`lines 174–248`) | [`RayleighOptimization.lean`](Papers/arxiv_1601_01738/RayleighOptimization.lean) | Rayleigh quotient `(3)`–`(5)` & logarithmic merit `(6)`–`(7)` gradients/Hessians, LICQ & KKT equivalence (Proposition 2), amended Proposition 3 & counterexamples |
| Section 2 (`line 216`) | [`CopositivitySpectrum.lean`](Papers/arxiv_1601_01738/CopositivitySpectrum.lean) | Repaired copositivity / strict copositivity characterizations via Pareto Z-/H-eigenvalues of `-A`, plus unnegated counterexample |
| Section 3 (`lines 255–314`) | [`SpectralProjectedGradient.lean`](Papers/arxiv_1601_01738/SpectralProjectedGradient.lean) | Safeguarded Barzilai–Borwein stepsize, `SPG1` (Algorithm 1), Armijo `(8)` termination, chord normalization counterexample, Theorem 1 (`SPG1` global convergence) |
| Section 3 (`lines 315–331`) | [`CurvilinearSPG.lean`](Papers/arxiv_1601_01738/CurvilinearSPG.lean) | Curvilinear `SPG2` (Algorithm 2), step bounds, Armijo `(10)` termination, global convergence for Rayleigh & log-merit, joint `Fin 2` non-vacuity witness |
| Section 4 (`lines 343–405`) | [`AlternativeAlgorithms.lean`](Papers/arxiv_1601_01738/AlternativeAlgorithms.lean) | 1D quadratic interpolation, stopping rule, BB safeguard counterexample, `symmMinEigenvalue`, `SPP` (Algorithm 3), `SPA` (Algorithm 4), `SSPA` (Algorithm 5) |
| Section 4 (`lines 408–698`) | [`BenchmarkExamples.lean`](Papers/arxiv_1601_01738/BenchmarkExamples.lean) | Symmetric Examples 1–6 (Kofidis–Regalia, diagonal, symmetrized sparse, Nie–Wang), Table 1–3 eigenvalue bounds, and global `SPG1`/`SPG2` convergence |

## Key Formalized Results

1. **TEiCP Structure & Semi-Symmetrization** (`TEiCP.lean`):
   - `Papers.arxiv_1601_01738.isTEiCPSolution_iff_exists_principalSubtensor`: exact active-support equivalence (Proposition 1) reducing any TEiCP solution to a strictly positive generalized eigenvector of a principal sub-tensor plus dual nonnegativity on the complement.
   - `Papers.arxiv_1601_01738.eq_semiSymmetrize_of_vecContract_eq` & `Papers.arxiv_1601_01738.teicpSolutionSet_semiSymmetrize`: uniqueness of the semi-symmetric representative inducing the same vector contraction and invariance of $\sigma(\mathcal{A}, \mathcal{B})$.
2. **Cone-Sphere Projection & KKT Reformulations** (`SphereProjectionGeometry.lean`, `RayleighOptimization.lean`):
   - `Papers.arxiv_1601_01738.inner_nonnegProjGradStep_ge` & `Papers.arxiv_1601_01738.nonnegProjGradStep_eq_zero_iff_isNCPSolution`: establishes Lemma 1 and stationary-point equivalence directly on the non-convex set $\Omega = \mathbb{S}^{n-1}_+$ via the Bauschke–Bui–Wang cone-sphere projection outside the polar cone, bypassing the invalid convex variational inequality.
   - `Papers.arxiv_1601_01738.rayleighNLP_hasLICQ`, `Papers.arxiv_1601_01738.isKKTPoint_rayleighNLP_iff_isTEiCPSolution`, and `Papers.arxiv_1601_01738.isKKTPoint_logMeritNLP_iff_isTEiCPSolution`: exact Lagrange multiplier computation ($\mu = 0, v = -g(x)$) and KKT–TEiCP equivalence for both `(3)` and `(6)`.
3. **Global Convergence of `SPG1` and `SPG2`** (`SpectralProjectedGradient.lean`, `CurvilinearSPG.lean`):
   - `Papers.arxiv_1601_01738.spg1_global_convergence` and `Papers.arxiv_1601_01738.spg2_global_convergence`: general $C^1$ convergence theory on $\Omega$, specialized in `rayleigh_spg1_global_convergence`, `logMerit_spg1_global_convergence`, `rayleigh_spg2_global_convergence`, and `logMerit_spg2_global_convergence` to produce accumulation points solving TEiCP and full-sequence convergence of Rayleigh values.
   - `Papers.arxiv_1601_01738.exists_spg_rayleigh_witness_fin2`: constructs a concrete non-diagonal symmetric strictly copositive order-4 tensor on $\mathbb{R}^2$ simultaneously satisfying all hypotheses of both `SPG1` and `SPG2` convergence on both objective functions.
4. **Comparison Methods & Benchmark Tensors** (`AlternativeAlgorithms.lean`, `BenchmarkExamples.lean`, `CopositivitySpectrum.lean`):
   - `Papers.arxiv_1601_01738.posDef_shiftedHessian`, `Papers.arxiv_1601_01738.sppSeq_mem_nonnegUnitSphere`, `Papers.arxiv_1601_01738.sppStep_eq_self_of_isTEiCPSolution`: spectral-shift positive definiteness, sphere feasibility, and fixed-point invariance for `SPP`.
   - `Papers.arxiv_1601_01738.bUnitScale_nonnegSphereProj_eq_proj`, `Papers.arxiv_1601_01738.spaSeq_mem_and_homogForm_eq_one`, `Papers.arxiv_1601_01738.sspaSeq_mem_and_homogForm_eq_one`: $\mathcal{B}$-unit sphere invariance and shifted-Hessian positive definiteness for `SPA` and `SSPA`.
   - Exact benchmark characterizations for Examples 1–6: including `ex2Tensor_isGreatest_teicpEigenvalueSet` ($\lambda_{\max}^{\mathrm{TCP}} = (n - 1)/n$, matching $0.8$ at $n = 5$), Table 1 and Table 3 Pareto Z-eigenvalue bounds (`0.3632 < \lambda < 0.3634` and `1.204 < \lambda < 1.205`), Pareto H-eigenvalue bounds (`0.9`, `32`, `25.65`), and global `SPG1`/`SPG2` convergence for all six examples.

## Build & Verification

Run from the package root:

```bash
lake build --no-ansi -q Papers_arxiv_1601_01738
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1601_01738
lake exe axioms --module Papers.arxiv_1601_01738
```
