# Toeplitz Operators on the Weighted Harmonic Bergman Spaces (`arXiv:1603.06085v1`)

Complete Lean 4 formalization of Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on the weighted
harmonic Bergman spaces*, Banach J. Math. Anal. 12, no. 4 (2018), 808–842 (`arXiv:1603.06085v1`),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero new `megatheorem`s.

## Source & Attribution

- **Title**: *Toeplitz operators on the weighted harmonic Bergman spaces*
- **Author(s)**: Zipeng Wang, Xianfeng Zhao
- **Copyright**: Copyright © 2016 Zipeng Wang, Xianfeng Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1603.06085v1 (`arXiv:1603.06085v1`); DOI: https://doi.org/10.1215/17358787-2017-0049; Banach J. Math. Anal. 12, no. 4 (2018), 808–842
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Summary

All main theorems, propositions, and corollaries of `arXiv:1603.06085v1` hold unconditionally as
stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
During formalization, three minor numerical-constant discrepancies were identified in auxiliary
kernel and doubling bounds where downstream arguments depend only on the existence of a positive
constant. In each case, we formalize both a counterexample to the literal numerical constant and the
amended bound used in all subsequent theorems.

---

### 1. Lemma 2.3 (`main.tex:239–266`)

- **Paper statement**: For $0 < r \le \frac{1}{4}$, $z \in \mathbb{D}$, and $\xi \in D(z, r)$,
  $|D(z, r)|_\omega < 8 [\omega]_{\mathcal{A}_2} |D(\xi, r)|_\omega$.
- **Cause**: In `main.tex:261–263`, the normalized Euclidean area of $D(\xi, s)$ is
  $|D(\xi, s)| = \mathfrak{R}(\xi, s)^2 = \bigl(\frac{(1 - |\xi|^2) s}{1 - s^2 |\xi|^2}\bigr)^2$,
  so the area ratio is
  $$\frac{|D(\xi, 2r)|}{|D(\xi, r)|} = 4 \left(\frac{1 - r^2 |\xi|^2}{1 - 4 r^2 |\xi|^2}\right)^2,$$
  which approaches $4 \cdot (\frac{5}{4})^2 = \frac{25}{4}$ as $|\xi| \to 1^-$ at $r = \frac{1}{4}$.
  Consequently, the squared area ratio appearing in the Cauchy–Schwarz step at `main.tex:261` is
  $$\frac{|D(\xi, 2r)|^2}{|D(\xi, r)|^2} = 16 \left(\frac{1 - r^2 |\xi|^2}{1 - 4 r^2 |\xi|^2}\right)^4 < 16 \cdot \left(\frac{5}{4}\right)^4 = \frac{625}{16} = 39.0625$$
  rather than $4 \bigl(\frac{1 - r^2 |\xi|^2}{1 - 4 r^2 |\xi|^2}\bigr)^2$.
- **Counterexample witness**: At $r = \frac{1}{4}$, $z = \frac{9999}{10000} \in \mathbb{D}$,
  $s = \frac{2499}{10000} < \frac{1}{4}$, and $\xi = \frac{z + s}{1 + s z} \approx 0.999940 \in D(z, \frac{1}{4})$
  (so $\rho(\xi, z) = s < \frac{1}{4}$), define the two-valued $\mathcal{A}_2$ weight
  $\omega = 500 \cdot \mathbf{1}_E + \mathbf{1}_{\mathbb{D} \setminus E}$ on
  $E = D(z, \frac{1}{4}) \setminus D(\xi, \frac{1}{4})$. Then
  $[\omega]_{\mathcal{A}_2} \le \frac{501^2}{2000} = 125.5005$ and
  $|D(\xi, \frac{1}{4})|_\omega = |D(\xi, \frac{1}{4})| = R_\xi^2$, yielding
  $8 [\omega]_{\mathcal{A}_2} |D(\xi, \frac{1}{4})|_\omega \le 1.0286 \times 10^{-6} < 1.0339 \times 10^{-6} \le 500 |E| \le |D(z, \frac{1}{4})|_\omega$.
- **Lean counterexample & adjusted formulation** (`DualityGeometry.lean`):
  - Counterexample to literal constant `8`: `Papers.arxiv_1603_06085.twoDisks_lemma_false_eight`
  - Sharp amended bound with constant `625 / 16`:
    `Papers.arxiv_1603_06085.diskWeightMeasure_pseudoDisk_two_mul_lt` and
    `Papers.arxiv_1603_06085.diskWeightMeasure_pseudoDisk_le_of_mem`
  - Arbitrary-radius generalization ($r \in (0, 1)$):
    `Papers.arxiv_1603_06085.exists_const_diskWeightMeasure_pseudoDisk_le_of_mem`

---

### 2. Remarks below Theorem 2.4 (`main.tex:287–290`)

- **Paper statement**: There exists $r_0 \in (0, \frac{1}{4}]$ such that for $0 < r \le r_0$ and all
  $z \in D(\lambda, r)$,
  $\frac{1/2}{(1 - |\lambda|)^2} \le |R_\lambda(z)| \le \frac{3}{(1 - |\lambda|)^2}$.
- **Cause**: On the diagonal $z = \lambda$,
  $R_\lambda(\lambda) = \frac{2}{(1 - |\lambda|^2)^2} - 1 > \frac{1/2}{(1 - |\lambda|)^2}$ holds
  strictly for every $\lambda \in \mathbb{D}$. However, the lower constant $\frac{1}{2}$ fails
  off-diagonal when $z \in D(\lambda, r_0)$ is displaced radially inward from $\lambda$: for any
  $r_0 \in (0, \frac{1}{4}]$, set $r = r_0$, $\lambda = 1 - \frac{r_0}{16} \in (0, 1)$, and
  $z = \frac{\lambda - r_0/2}{1 - (r_0/2)\lambda} \in (0, 1)$. Then $\rho(z, \lambda) = \frac{r_0}{2} < r_0$,
  so $z \in D(\lambda, r_0)$, and $x := (1 - \lambda z)^{-1} = \frac{1 - (r_0/2)\lambda}{1 - \lambda^2} > 1$
  satisfies
  $$(1 - \tfrac{r_0}{2}\lambda)(1 - \lambda) - \tfrac{1}{2}(1 - \lambda^2) = -\frac{r_0^2}{512}(15 - r_0) < 0,$$
  hence $x < \frac{1/2}{1 - \lambda}$ and
  $|R_\lambda(z)| = 2x^2 - 1 < 2x^2 < \frac{1/2}{(1 - |\lambda|)^2}$ (for example, at
  $r_0 = \frac{1}{4}$, $\lambda = \frac{63}{64}$, $z \approx 0.979955$, giving
  $R_\lambda(z) \approx 1598.91 < 2048 = \frac{1/2}{(1 - 63/64)^2}$).
- **Lean counterexample & repair** (`DualityGeometry.lean`):
  - Counterexample to literal lower constant `1 / 2`:
    `Papers.arxiv_1603_06085.unweightedKernel_lower_half_false`
  - Repaired two-sided bound for all $r \in (0, \frac{1}{4}]$ (with $r_0 = \frac{1}{4}$), lower
    constant `1 / 4`, and upper constant `3`:
    `Papers.arxiv_1603_06085.unweightedKernel_norm_bounds`

---

### 3. Lemma 3.2 (`main.tex:811–815`)

- **Paper statement**: For $\omega \in \mathcal{A}_2$ and $0 < r \le r_0$, there exists $C > 0$ such
  that
  $\frac{|D(\lambda, r)|_\omega}{2(1 - |\lambda|)^4} \le \|R_\lambda\|_{L^2(\omega)}^2 \le C \frac{|D(\lambda, r)|_\omega}{(1 - |\lambda|)^4}$.
- **Cause**: In `main.tex:823–824`, the proof squares the lower modulus estimate from the Remark
  below Theorem 2.4 to obtain $\frac{1}{4}$ (while the statement at `main.tex:813` retained
  $\frac{1}{2}$), and squaring the amended lower constant $\frac{1}{4}$ gives $\frac{1}{16}$. At
  $\lambda = \frac{7}{8}$ and $r = \min(r_0, \frac{1}{16})$, $|R_\lambda(z)|^2 \le 1600$ on
  $D(\lambda, r)$ whereas $\frac{1}{2(1 - 7/8)^4} = 2048$; choosing the piecewise-constant
  $\mathcal{A}_2$ weight $\omega = M \cdot \mathbf{1}_{D(\lambda, r)} + \mathbf{1}_{\mathbb{D} \setminus D(\lambda, r)}$
  with $M = \frac{65}{|D(\lambda, r)|} + 1$ yields
  $\|R_\lambda\|_{L^2(\omega)}^2 < \frac{|D(\lambda, r)|_\omega}{2(1 - |\lambda|)^4}$.
- **Lean counterexample & repair** (`KernelEstimates.lean`):
  - Counterexample to literal lower constant `1 / 2`:
    `Papers.arxiv_1603_06085.unweightedKernelElem_norm_sq_lower_half_false`
  - Repaired two-sided bound for all $r \in (0, \frac{1}{4}]$ with sharp lower constant `1 / 16`:
    `Papers.arxiv_1603_06085.unweightedKernelElem_norm_sq_bounds`

## Overview & Reusable `PaperLib` Foundations

All definitions, propositions, lemmas, theorems, corollaries, and explicit examples in `main.tex`
(Sections 1–5, 30 numbered environments plus unnumbered remarks) are formalized inside
`namespace Papers.arxiv_1603_06085` across 16 modules under `Papers/arxiv_1603_06085/`.

Six reusable complex-analysis modules in `PaperLib` (each paired 1-to-1 with a LaTeX specification
under `PaperLib/`) underpin the paper formalization under standard Lean axioms:

1. `PaperLib.Analysis.Complex.DiskSpace.MeasureHarmonicBergman` — admissible planar disc weights
   `Complex.IsAdmissibleDiskWeight`, measure-weighted harmonic Bergman spaces
   `Complex.DiskMeasureHarmonicBergmanSpace`, Hilbert completeness, and Riesz reproducing kernels.
2. `PaperLib.Analysis.Complex.DiskSpace.MeasureBergman` — measure-weighted holomorphic Bergman
   spaces `Complex.DiskMeasureBergmanSpace`, isometric embedding into
   `Complex.DiskMeasureHarmonicBergmanSpace`, and probability-normalized standard radial weights
   `Complex.standardRadialWeight α`.
3. `PaperLib.Analysis.Complex.DiskSpace.HarmonicStandardKernel` — closed-form analytic and
   harmonic standard radial reproducing kernels `Complex.analyticStandardKernel` and
   `Complex.harmonicStandardKernel`, diagonal norm identities, and $L^1(\mathrm{d}A)$ reproduction
   for `Complex.harmonicBergmanKernel`.
4. `PaperLib.Analysis.Complex.DiskSpace.HarmonicSubmean` — Kuran's harmonic $L^p$ submean
   inequalities ($0 < p < \infty$, with sharp constant $1$ for $p \ge 1$) and Wirtinger derivative
   Cauchy-type estimates on pseudohyperbolic discs.
5. `PaperLib.Analysis.Complex.BekolleBonami.PositiveBergman` — positive analytic and harmonic
   Bergman kernel operators and dyadic/tent-box domination under Békollé–Bonami $B_p$ weights.
6. `PaperLib.Analysis.Complex.BekolleBonami.BergmanProjection` — $L^p(\mu_w)$ boundedness and
   $L^2(\mathrm{d}A)$ duality of the unweighted analytic and harmonic Bergman projections for
   $w \in B_p(\eta)$.

## Module Architecture (`Papers/arxiv_1603_06085/`)

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Disc caps `diskBall`, pseudohyperbolic discs `pseudoDisk`, Whitney discs `whitneyDisk`, $\epsilon$-lattices `IsPseudoLattice`, and Lemma 2.1 submean wrappers. |
| `Weights.lean` | Muckenhoupt $\mathcal{A}_2$ characteristic `diskA2Char`/`diskA2Const`, class `IsDiskA2Weight`, Remark 1 admissibility, inversion symmetry, and embedding into Békollé–Bonami $B_2$. |
| `Operators.lean` | `IsCarlesonMeasureFor`, `IsVanishingCarlesonMeasure`, `IsReverseCarlesonMeasure`, `IsReverseCarlesonSet`, `IsAnalyticReverseCarlesonSet`, `toeplitzMeasure`, `harmonicToeplitz`, `analyticToeplitz`, `harmonicBerezin`, `analyticBerezin`. |
| `DualityGeometry.lean` | Remark 1 (`evalCLM_bounded_of_isDiskA2Weight`), Lemma 2.2 (`diskDualEquiv`), Lemma 2.3 (`diskWeightMeasure_pseudoDisk_le_of_mem` + `twoDisks_lemma_false_eight`), Remarks below Theorem 2.4 (`unweightedKernel_norm_bounds` + `unweightedKernel_lower_half_false`), Lemma 2.8 (`norm_sub_eval_zero_le_pseudoDisk`, `norm_sub_sq_le_pseudoDisk_weight`). |
| `CarlesonLattice.lean` | Discrete lattice measure `latticeMeasure`, Proposition 2.6 (`exists_carleson_const_of_pseudoDisk_le`, `isCarlesonMeasureFor_of_pseudoDisk_le`), Lemma 2.9 (`exists_double_integral_latticeMeasure_le`), Proposition 2.7 (`exists_eps_reverseCarleson_lattice`), Theorem 2.5 (`exists_pseudoLattice_norm_equiv`). |
| `AtomicDecomposition.lean` | Theorem 2.10 (`exists_atomic_decomposition_reproducingKernel`), Theorem 2.4 (`exists_atomic_decomposition_unweightedKernel`), and density of bounded harmonic functions (`dense_isBoundedOnDisc`). |
| `KernelEstimates.lean` | Positive Toeplitz quadratic form (`re_inner_toeplitzMeasure_self`, `isPositive_toeplitzMeasure`), Lemma 3.2 (`unweightedKernelElem_norm_sq_bounds` + `unweightedKernelElem_norm_sq_lower_half_false`), and Lemma 3.5 (`reproducingKernel_diag_mul_pseudoDisk_bounds`). |
| `BoundedCompactToeplitz.lean` | Uniqueness (`eq_toeplitzMeasure_of_isToeplitzOperatorFor`), Theorem 3.1 (`bounded_toeplitzMeasure_tfae`), and Theorem 3.3 (`compact_toeplitzMeasure_tfae`). |
| `SchattenToeplitz.lean` | Theorem 3.4 (`memSchatten_toeplitzMeasure_iff`, `exists_atomic_lattice_memSchatten_toeplitzMeasure_iff`) for all $1 \le p < \infty$. |
| `ReverseCarleson.lean` | Weight-agnostic reverse Carleson toolkit: Lemma 5.6 (`harmonic_superlevel_whitneyDisk_gt`), Lemma 5.7 (`setIntegral_whitneySublevelSet_le`), Claim in Lemma 5.8 (`whitneySuperlevelSet_area_lower`), Lemma 5.8 (`setIntegral_whitneyAvgSublevelSet_le`), and Lemma 5.5 core (`reverseCarleson_of_whitney_equiv`). |
| `ReverseCarlesonWeight.lean` | Smoothed weight `whitneyAvgWeight`, Lemma 5.2 (`whitneyAvgWeight_equiv_of_mem_whitneyDisk`, `whitneyAvgWeight_schur`), Lemma 5.3 (`norm_sq_le_norm_sq_toWhitneyAvg`), Proposition 5.4 (`exists_whitneySuperlevelWeight_dense`), and Theorem 5.1 (`isReverseCarlesonSet_of_whitney_density`). |
| `BoundaryCarleson.lean` | Boundary-ball density `HasBoundaryBallDensity`, unit-circle rotation invariance, boundary-ball area bounds, and polar/angular kernel tail bounds (`boundaryBall_analytic_compl_bound`, `integral_one_sub_norm_rpow_inter_ball_one_le`). |
| `BoundaryCarlesonMain.lean` | Lemma 4.3 (`exists_boundaryBall_test_analytic`, `exists_boundaryBall_test_harmonic`), Lemma 4.1 (`isReverseCarlesonSet_standardRadialWeight_iff`, `isAnalyticReverseCarlesonSet_standardRadialWeight_iff`), and Lemma 5.5 explicit specialization (`isReverseCarlesonSet_whitneyAvgWeight_of_whitney_density`). |
| `InvertibilityNonneg.lean` | Theorem 4.2 (`invertible_harmonicToeplitz_nonneg_tfae`), Theorem 4.4 (`invertible_analyticToeplitz_nonneg_tfae`), and Corollary 4.5 (`invertible_nonneg_toeplitz_analytic_harmonic_tfae`). |
| `InvertibilityAnalytic.lean` | Unitary splitting `bergmanSplitEquiv`, Hankel operator `analyticHankel`, Lemma 4.7 (`matrixRepresentation_harmonicToeplitz`), and Theorem 4.6 part 1 (`harmonicToeplitz_isInvertible_of_analytic_invertible`). |
| `AnalyticShiftExample.lean` | Theorem 4.6 part 2 (`not_isInvertibleLInf_id`, `harmonicToeplitz_id_isInvertible`, `exists_not_invertible_LInf_harmonicToeplitz_isInvertible`). |

## Source-to-Lean Correspondence Table

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_1603_06085` |
|:--- |:--- |
| Lemma 2.1 (L158–169) | `exists_harmonic_submean_ball`, `harmonic_submean_ball_of_one_le`, `exists_harmonic_submean_pseudoDisk`, `exists_planarWirtingerDeriv_submean_pseudoDisk` |
| Remark 1 (L199, RKHS property of $L_h^2(\omega)$) | `evalCLM_bounded_of_isDiskA2Weight`, `norm_evalCLM_le_of_isDiskA2Weight`, `instIsAdmissibleDiskWeightOfA2` |
| Lemma 2.2 (L205–211) | `diskDualEquiv`, `diskDualEquiv_apply` |
| Lemma 2.3 (L239–244) | `diskWeightMeasure_pseudoDisk_le_of_mem`, `diskWeightMeasure_pseudoDisk_two_mul_lt` (counterexample to constant `8`: `twoDisks_lemma_false_eight`) |
| Theorem 2.4 (L281–286) | `exists_atomic_decomposition_unweightedKernel`, `exists_eps_forall_pseudoLattice_atomic_unweightedKernel` |
| Remarks below Theorem 2.4 (L287–290, modulus of $R_\lambda$) | `unweightedKernel_norm_bounds` (counterexample to lower constant `1/2`: `unweightedKernel_lower_half_false`) |
| Theorem 2.5 (L294–305) | `exists_pseudoLattice_norm_equiv`, `exists_eps_forall_pseudoLattice_norm_equiv` |
| Proposition 2.6 (L333–341) | `exists_carleson_const_of_pseudoDisk_le`, `isCarlesonMeasureFor_of_pseudoDisk_le` |
| Proposition 2.7 (L403–407) | `exists_eps_reverseCarleson_lattice`, `exists_eps_reverseCarleson_lattice_full` |
| Lemma 2.8 (L412–418) | `norm_sub_eval_zero_le_pseudoDisk`, `norm_sub_sq_le_pseudoDisk_weight` |
| Lemma 2.9 (L463–473) | `exists_double_integral_latticeMeasure_le`, `exists_double_integral_lattice_le` |
| Theorem 2.10 (L550–554) | `exists_atomic_decomposition_reproducingKernel`, `exists_eps_forall_pseudoLattice_atomic_weightedKernel`, `dense_isBoundedOnDisc` |
| Theorem 3.1 (L802–808 + uniqueness) | `bounded_toeplitzMeasure_tfae`, `hasBoundedToeplitzMeasure_iff_isCarlesonMeasureFor`, `eq_toeplitzMeasure_of_isToeplitzOperatorFor` |
| Lemma 3.2 (L811–815) | `unweightedKernelElem_norm_sq_bounds` (counterexample to lower constant `1/2`: `unweightedKernelElem_norm_sq_lower_half_false`) |
| Theorem 3.3 (L885–892) | `compact_toeplitzMeasure_tfae` |
| Theorem 3.4 (L931–936) | `exists_atomic_lattice_memSchatten_toeplitzMeasure_iff`, `memSchatten_toeplitzMeasure_iff` |
| Lemma 3.5 (L939–943) | `reproducingKernel_diag_mul_pseudoDisk_bounds` |
| Lemma 4.1 (L1037–1045) | `isReverseCarlesonSet_standardRadialWeight_iff`, `isAnalyticReverseCarlesonSet_standardRadialWeight_iff` |
| Theorem 4.2 (L1049–1059) | `invertible_harmonicToeplitz_nonneg_tfae` |
| Lemma 4.3 (L1061–1076) | `exists_boundaryBall_test_harmonic`, `exists_boundaryBall_test_analytic` |
| Theorem 4.4 (L1143–1155) | `invertible_analyticToeplitz_nonneg_tfae` |
| Corollary 4.5 (L1165–1171) | `invertible_nonneg_toeplitz_analytic_harmonic_tfae` |
| Theorem 4.6 (L1264–1267 + shift example) | `harmonicToeplitz_isInvertible_of_analytic_invertible`, `not_isInvertibleLInf_id`, `harmonicToeplitz_id_isInvertible`, `exists_not_invertible_LInf_harmonicToeplitz_isInvertible` |
| Lemma 4.7 (L1293–1299) | `matrixRepresentation_harmonicToeplitz`, `matrixRepresentation_harmonicToeplitz_apply` |
| Theorem 5.1 (L1334–1342) | `isReverseCarlesonSet_of_whitney_density` |
| Lemma 5.2 (L1350–1356) | `whitneyAvgWeight_equiv_of_mem_whitneyDisk`, `whitneyAvgWeight_schur` |
| Lemma 5.3 (L1373–1376) | `norm_sq_le_norm_sq_toWhitneyAvg`, `norm_sq_toWhitneyAvg_le` |
| Proposition 5.4 (L1402–1411) | `exists_whitneySuperlevelWeight_dense`, `exists_joint_reverseCarleson_witness` |
| Lemma 5.5 (L1457–1464) | `isReverseCarlesonSet_whitneyAvgWeight_of_whitney_density`, `reverseCarleson_of_whitney_equiv` |
| Lemma 5.6 (L1498–1503) | `harmonic_superlevel_whitneyDisk_gt` |
| Lemma 5.7 (L1508–1513) | `setIntegral_whitneySublevelSet_le` |
| Lemma 5.8 (L1529–1534) | `setIntegral_whitneyAvgSublevelSet_le` |
| Claim in Proof of Lemma 5.8 (L1555–1557) | `whitneySuperlevelSet_area_lower` |

## Formalization Context

Three minor numerical-constant slips in auxiliary inequalities of Sections 2 and 3 (none of which
affect any qualitative main theorem in the paper, since all downstream proofs use only positivity of
the constants) are documented in `## Formalization Notes` together with both machine-checked
counterexamples to the literal numerical constants and sharp amended theorems:

1. **Lemma 2.3 (`main.tex:239–244`)**: the squared area-ratio factor
   $16\bigl(\frac{1-r^2|\xi|^2}{1-4r^2|\xi|^2}\bigr)^4 < \frac{625}{16}$ (written as
   $4\bigl(\frac{1-r^2|\xi|^2}{1-4r^2|\xi|^2}\bigr)^2$ at `main.tex:262`) permits a two-valued
   $\mathcal{A}_2$ weight to violate the literal factor $8$ at $r = \frac{1}{4}$; refuted by
   `twoDisks_lemma_false_eight` and repaired sharply by `diskWeightMeasure_pseudoDisk_le_of_mem`
   (`625 / 16`).
2. **Remarks below Theorem 2.4 (`main.tex:287–290`)**: while $|R_\lambda(\lambda)| > \frac{1/2}{(1 - |\lambda|)^2}$
   strictly on the diagonal, for every $r_0 \in (0, \frac{1}{4}]$ an off-diagonal radially inward
   point $z \in D(\lambda, r_0)$ near $\lambda = 1 - \frac{r_0}{16}$ satisfies
   $|R_\lambda(z)| < \frac{1/2}{(1 - |\lambda|)^2}$; refuted by `unweightedKernel_lower_half_false`
   and repaired for all $r \in (0, \frac{1}{4}]$ by `unweightedKernel_norm_bounds` (lower constant
   `1 / 4`, upper constant `3`).
3. **Lemma 3.2 (`main.tex:811–815`)**: similarly, concentrating a two-valued $\mathcal{A}_2$ weight
   on $D(\lambda, r)$ at $\lambda = \frac{7}{8}$ and $r = \min(r_0, \frac{1}{16})$ makes
   $\|R_\lambda\|_{L^2(\omega)}^2 < \frac{|D(\lambda, r)|_\omega}{2(1 - |\lambda|)^4}$; refuted by
   `unweightedKernelElem_norm_sq_lower_half_false` and repaired for all $r \in (0, \frac{1}{4}]$ by
   `unweightedKernelElem_norm_sq_bounds` (lower constant `1 / 16`).
