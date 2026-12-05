# Bohr neighborhoods in three-fold difference sets (`arXiv:1608.02111v1`)

Lean 4 formalization of John T. Griesmer, *"Bohr neighborhoods in three-fold difference sets"*
(`arXiv:1608.02111v1`, submitted 2016-08-06), all inside `namespace Papers.arxiv_1608_02111`.

## Source & Attribution

- **Title**: *Bohr neighborhoods in three-fold difference sets*
- **Author(s)**: John T. Griesmer
- **Copyright**: Copyright © 2016 John T. Griesmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.02111 (`arXiv:1608.02111v1`); arXiv math.DS (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Axioms**: Every theorem in `Papers.arxiv_1608_02111` is proved unconditionally under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms
  and no external axiomatized theorems.
- **Compiled source coverage**: All definitions, equations, observations, lemmas, propositions, and
  theorems in `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`) are formalized. The remark
  immediately following Theorem 1.1 (noting without proof that $d^*(A \setminus A') < \varepsilon$
  cannot be sharpened to $d^*(A \setminus A') = 0$, omitted by the author as tedious) is not
  asserted as a theorem.
- **Explicit quantitative parameters**: The reduction yields explicit bounds depending solely on
  $\delta$ (independent of the countable abelian group $\Gamma$ and the subset $A$):
  $$k(\delta) = \lfloor 16 \delta^{-5} \rfloor, \qquad
    \eta(\delta) = \frac{\delta^4}{8 \pi \max(\lfloor 16 \delta^{-5} \rfloor, 1)}.$$
- **Statement notes**: Five minor statement discrepancies in `arXiv:1608.02111v1` (four statement
  repairs with compiling Lean counterexamples and one omitted positivity hypothesis) are documented
  in [Formalization Notes](#formalization-notes).

## Module Map

- [Defs.lean](Papers/arxiv_1608_02111/Defs.lean): Distance to nearest integer, torus chord-arc inequalities, Følner
  sequences and upper Banach density on countable abelian groups, exact bridge to interval Banach
  density on $\mathbb{Z}$, Bohr-$(k, \eta)$ sets/neighborhoods, Observations 2.1 and 3.2, and
  Lemmas 3.3, 3.4, and 3.5.
- [CompactConvolution.lean](Papers/arxiv_1608_02111/CompactConvolution.lean): Normalized additive Haar probability measure,
  `MeasureTheory.convolution`-based real/complex convolution API, Plancherel/Parseval/convolution/
  reflection identities, uniform Fourier convergence of $f * g * g_-$, counterexample to the
  complex-valued reflection identity, explicit `convBohrDim` / `convBohrRadius`, and Lemma 3.6
  (`exists_isTopBohrNhds_threefold_conv_pos`).
- [Furstenberg.lean](Papers/arxiv_1608_02111/Furstenberg.lean): Measure-preserving $\Gamma$-actions, factor maps,
  conditional expectation factorizations, compact group rotations (ergodic iff dense range), and
  ergodic Furstenberg correspondence (Lemma 5.1).
- [WeakLimits.lean](Papers/arxiv_1608_02111/WeakLimits.lean): Følner equidistribution on compact abelian groups with dense
  homomorphism image, empirical weak* density functionals, Følner Hilbert-space Mean Ergodic
  Theorem, and van der Corput spectral vanishing orthogonal to the Kronecker subspace.
- [EigenCharacters.lean](Papers/arxiv_1608_02111/EigenCharacters.lean): Three-fold sumset containment (Lemma 5.2),
  countability of $L^2$-eigencharacters on second-countable probability spaces, and coherent
  multiplicative eigenfunction selection via cocycle splitting.
- [KroneckerFactor.lean](Papers/arxiv_1608_02111/KroneckerFactor.lean): Pontryagin-dual construction of the Kronecker
  factor, Equations (5.6) and (5.7), and orthogonality of $L^2(\pi^{-1}(\mathcal{Z}))^\perp$ to
  joint eigenfunctions.
- [KroneckerReduction.lean](Papers/arxiv_1608_02111/KroneckerReduction.lean): Borel measure weak* limit lemma (Lemma 5.5),
  weak $L^2$ limit identification (Lemma 5.4), recurrence-to-sumset reduction (Lemma 5.3), and
  Proposition 4.1 (`propComplete`).
- [MainTheorems.lean](Papers/arxiv_1608_02111/MainTheorems.lean): Asymmetric three-fold Bohr theorem, Theorem 2.2
  (`thmMain`), Theorem 1.1 (`thmMainSpecial`, `thmMainSpecial_effective`), concrete
  non-vacuity witnesses on `ℤ`, and the constant-shift counterexample for Lemma 5.4.

## Paper-to-Lean Correspondence

| Source Reference (`ThreefoldDifferences.tex`) | Lean Declaration(s) |
| :--- | :--- |
| §1, integer Bohr-$(k, \eta)$ set | `intDist`, `IsIntBohrSet` |
| §1, Theorem 1.1 | `thmMainSpecial_part1`, `thmMainSpecial_part2`, `thmMainSpecial`, `thmMainSpecial_effective` |
| §2.1, Følner sequences & $d^*(A)$ | `IsFolnerSeq`, `exists_isFolnerSeq`, `folnerUpperDensity`, `HasFolnerDensity`, `upperBanachDensity`, `exists_hasFolnerDensity_upperBanachDensity`, `upperBanachDensity_int_eq` |
| §2.2, Bohr-$(k, \eta)$ sets & neighborhoods | `bohrSetOf`, `IsBohrSet`, `IsBohrNhds`, `exists_isBohrNhds_subset_iff`, `isBohrSet_int_iff_isIntBohrSet` |
| §2.2, Observation 2.1 | `bohrSet_subset_circle_hom_sub_one_lt` |
| §2.2 & §4, Theorem 2.2 | `thmMain_asymmetric`, `thmMain_part1`, `thmMain_part2`, `thmMain`, `thmMain_nhds` |
| §3.1, Definition 3.1 (topological Bohr sets & neighborhoods) | `topBohrSetOf`, `IsTopBohrSet`, `IsTopBohrNhds`, `exists_isTopBohrNhds_subset_iff` |
| §3.1, Observation 3.2 | `topBohrSet_subset_character_sub_one_lt` |
| §3.1, Lemma 3.3 | `exists_isBohrSet_subset_preimage` |
| §3.1, Lemma 3.4 | `exists_isTopBohrNhds_re_trigPoly_pos` |
| §3.1, Lemma 3.5 | `exists_nhds_forall_isTopBohrNhds_half`, `exists_isOpen_forall_contains_isTopBohrNhds_half`, `lemBohrIsOpen_literal_counterexample` |
| §3.2, Fourier identities (Equations (3.1)–(3.4)) | `haarAddProb`, `compactFourier`, `compactConv`, `compactRealConv`, `negReflect`, `compactThreefoldConv`, `eqnPlancherel`, `eqnIsometry`, `eqnConvolution`, `eqnMinus`, `compactConv_assoc`, `hasSum_compactThreefoldConv_uniform` |
| §3.2, Lemma 3.6 | `convBohrDim`, `convBohrRadius`, `exists_isTopBohrNhds_threefold_conv_pos`, `exists_uniform_charNhds_compactThreefoldConv_pos` |
| §4, Proposition 4.1 | `propComplete` |
| §5.1, measure-preserving systems & factors (Equations (5.1), (5.3)–(5.5)) | `measure_preimage_neg_vadd`, `integral_mul_comp_vadd`, `IsFactorMap`, `exists_condExp_factor`, `integral_mul_comp_vadd_eq_factor` |
| §5.2, group rotations & Kronecker factor | `GroupRotation`, `ergodicVAdd_groupRotation_iff_denseRange`, `eigenCharacters`, `countable_eigenCharacters`, `exists_coherent_eigenfunctions`, `kroneckerGroup`, `kroneckerFactorMap`, `exists_kroneckerFactor` |
| §5.3, Lemma 5.1 | `furstenberg_correspondence_ergodic`, `exists_ergodic_witness_diff_threefold` |
| §5.3, Lemma 5.2 | `lemCorrespondence2`, `exists_ergodic_witness_sumset_threefold` |
| §5.4, Equations (5.6)–(5.7) | `eqnKroneckerFactor`, `eqnKroneckerIntegrate` |
| §5.4, Lemma 5.3 | `lemRecurrenceToSumset` |
| §5.4, Lemma 5.4 | `folnerIndicatorAvgLp`, `folnerKroneckerAvgLp`, `tendsto_norm_folnerIndicatorAvgLp_sub_kroneckerAvgLp_zero`, `lemWeakLimits` |
| §5.4, Lemma 5.5 | `folnerEmpiricalMeasure`, `lemWeakStar_of_regular`, `lemWeakStar`, `lemWeakStar_of_subseq` |

## Formalization Notes

Notes on statement discrepancies and clarified hypotheses identified in `ThreefoldDifferences.tex`
(`arXiv:1608.02111v1`, 2016-08-06) during formalization inside `namespace Papers.arxiv_1608_02111`.

### 1. Cardinality convention for Bohr-$(k, \eta)$ sets (`|S| ≤ k` vs. `|S| = k`)

- **Compiled location**: `ThreefoldDifferences.tex`, Section 1 (line 43), Section 2.2 (lines 69, 73,
  Observation 2.1; lines 80–90, Theorem 2.2), and Section 3.1 (lines 105, 110, 115, 119,
  Definition 3.1, Observation 3.2, Lemma 3.3).
- **Discrepancy**: Section 1 defines an integer Bohr-$(k, \eta)$ set using a $k$-tuple of real numbers
  $s_1, \dots, s_k \in \mathbb{R}$ (allowing repeated frequencies, hence at most $k$ distinct characters),
  whereas Sections 2.2 and 3.1 (including Definition 3.1, Observation 2.1, and Observation 3.2)
  require a finite set $S$ of homomorphisms into $\mathbb{T}$ or $\mathcal{S}^1$ satisfying the exact
  cardinality equality $|S| = k$. Under the exact equality $|S| = k$:
  1. Theorem 2.2 applies to arbitrary countable abelian groups $\Gamma$ with $k$ depending only on
     $\delta$, including finite groups $\Gamma$ with $|\mathrm{Hom}(\Gamma, \mathbb{T})| < k$ (for
     example, $\Gamma = \mathbb{Z}/2\mathbb{Z}$ with $k = 3$ or $k(\tfrac{1}{2}) = 512$ has
     $|\mathrm{Hom}(\mathbb{Z}/2\mathbb{Z}, \mathbb{T})| = 2 < k$).
  2. In Lemma 3.3, pulling back a set $S$ of $k$ continuous homomorphisms $\psi : Z \to \mathbb{T}$
     along a non-surjective homomorphism $\rho : \Gamma \to Z$ can identify distinct maps
     $\psi \circ \rho$, reducing $|\{\psi \circ \rho : \psi \in S\}|$ strictly below $k$.
- **Compiling counterexample**: `Papers.arxiv_1608_02111.not_exists_isExactCardBohrSet_zmod_two`
  in [Defs.lean](Papers/arxiv_1608_02111/Defs.lean) proves that on $\Gamma = \mathbb{Z}/2\mathbb{Z}$, no subset $U$ satisfies
  the exact-cardinality predicate `IsExactCardBohrSet (ZMod 2) 3 (1 / 4) U`.
- **Repair**: Define `IsBohrSet Γ k η U` and `IsTopBohrSet Z k η U` with `S.card ≤ k` (proven
  equivalent to `Fin k`-indexed tuples in `isBohrSet_iff_fin_tuple` and `isTopBohrSet_iff_fin_tuple`,
  and identically equivalent to Section 1's `IsIntBohrSet` on $\mathbb{Z}$ in
  `isBohrSet_int_iff_isIntBohrSet`).

### 2. Complex conjugation in the reflection Fourier identity (Equation (3.4))

- **Compiled location**: `ThreefoldDifferences.tex`, Section 3.2, lines 154–164, Equation (3.4).
- **Discrepancy**: Line 154 introduces general $f, g \in L^2(m)$ (with complex conjugation $\bar{g}$
  in Equation (3.1)), defines $g_-(z) = g(-z)$ in line 161, and states $\widehat{g_-} = \overline{\hat{g}}$
  in Equation (3.4) (line 163). For general complex-valued $g \in L^2(m; \mathbb{C})$,
  $$\widehat{g_-}(\chi) = \int_Z g(-z)\overline{\chi(z)}\,dm(z) = \hat{g}(\chi^{-1}),$$
  whereas
  $$\overline{\hat{g}(\chi)} = \int_Z \overline{g(z)}\chi(z)\,dm(z) = \widehat{\overline{g_-}}(\chi).$$
  The identity $\widehat{g_-} = \overline{\hat{g}}$ holds for real-valued $g$ (and in particular for
  $g : Z \to [0, 1]$ in Lemma 3.6 and Sections 4–5), but fails for general complex-valued $g \in L^2(m)$.
- **Compiling counterexample**: `Papers.arxiv_1608_02111.compactFourier_negReflect_ne_star_counterexample`
  in [CompactConvolution.lean](Papers/arxiv_1608_02111/CompactConvolution.lean) exhibits the constant function $g(z) = i$ on
  $\mathbb{R}/\mathbb{Z}$ (`AddCircle (1 : ℝ)`) and $\chi = 1$, for which
  `compactFourier (negReflect g) 1 = i ≠ -i = star (compactFourier g 1)`.
- **Repair**: Formalize `compactFourier_negReflect` ($\widehat{g_-}(\chi) = \hat{g}(\chi^{-1})$) and
  `compactFourier_star_negReflect` ($\widehat{\overline{g_-}} = \overline{\hat{g}}$) for general
  $g : Z \to \mathbb{C}$, and `eqnMinus` for real-valued $g : Z \to \mathbb{R}$.

### 3. Constant-shift typo $R_\rho^{-1}$ in Lemma 5.4

- **Compiled location**: `ThreefoldDifferences.tex`, Section 5.4, Lemma 5.4, line 412.
- **Discrepancy**: The displayed weak limit in Lemma 5.4(i) reads
  $$F = \lim_{n \to \infty} \frac{1}{|\Phi_n|} \sum_{a \in A_n} g \circ R_\rho^{-1} \circ \pi,$$
  writing the fixed exponent $R_\rho^{-1}$ rather than $R_\rho^{-a}$ inside the sum over $a \in A_n$.
  In an arbitrary additive abelian group $\Gamma$ there is no distinguished element $1 \in \Gamma$,
  and even on $\Gamma = \mathbb{Z}$, line 426 in the proof immediately uses
  $(g \circ R_\rho^{-a} \circ \pi)(x) = g(\pi(x) - \rho(a))$ to match the conditional expectation of
  $1_D \circ T^{-a}$ and identify $F = (f * g) \circ \pi$. With $R_\rho^{-1}$, the average would equal
  $\frac{|A_n|}{|\Phi_n|} (g \circ R_\rho^{-1} \circ \pi) \to d \cdot (g \circ R_\rho^{-1} \circ \pi)$,
  which disagrees with $(f * g) \circ \pi$.
- **Compiling counterexample**: `Papers.arxiv_1608_02111.lemWeakLimits_constShift_counterexample`
  in [MainTheorems.lean](Papers/arxiv_1608_02111/MainTheorems.lean) takes $\Gamma = \mathbb{Z}$, $Z = \mathbb{Z}/2\mathbb{Z}$,
  $\rho(n) = n \bmod 2$, $A = 2\mathbb{Z}$ ($d^*(A) = 1/2$), and $f = g = 1_{\{0\}}$, showing
  $\frac{1}{2}\,g(0 - \rho(1)) = 0 \ne \frac{1}{2} = (f * g)(0)$.
- **Repair**: Formalize Lemma 5.4(i) using the intended $a$-indexed average
  `folnerKroneckerAvgLp`, i.e., $|\Phi_n|^{-1} \sum_{a \in A_n} g \circ R_\rho^{-a} \circ \pi$, under
  which both Lemma 5.4(i) (`tendsto_norm_folnerIndicatorAvgLp_sub_kroneckerAvgLp_zero`) and
  Lemma 5.4(ii) (`lemWeakLimits`) hold verbatim.

### 4. Neighborhood containment vs. exact Bohr identity in Lemma 3.5

- **Compiled location**: `ThreefoldDifferences.tex`, Section 3.1, lines 142–144, Lemma 3.5.
- **Discrepancy**: The literal statement reads: *"Suppose $U$ is a Bohr-$(k,\eta)$ neighborhood
  of $a\in Z$. Then there is a neighborhood $V$ of $a$ (in the topology of $Z$) such that $U$ is
  a Bohr-$(k,\eta/2)$ neighborhood of $z$ for all $z\in V$."* Because every Bohr-$(k',\eta')$ set
  is symmetric about $0$, any Bohr-$(k',\eta')$ neighborhood $z + B$ of $z$ must be symmetric
  about $z$. When $Z = \mathbb{T}$ (`UnitAddCircle`), $a = 0$, and
  $U = \{x \in \mathbb{T} : \|x\| < 1/4\}$ is a Bohr-$(1, 1/4)$ neighborhood of $0$, every
  neighborhood $V$ of $0$ contains points $z = t + \mathbb{Z}$ with $0 < t \le 1/16$ such that
  $(-1/4 + t/2) + \mathbb{Z} \in U$ whereas its reflection $2z - (-1/4 + t/2 + \mathbb{Z}) =
  (1/4 + 3t/2) + \mathbb{Z} \notin U$. Thus $U$ is not a Bohr-$(k',\eta')$ neighborhood of $z$ for
  any $(k',\eta')$. Section 4 (line 273) in fact uses only that $U$ *contains* a Bohr-$(k,\eta/2)$
  neighborhood of each $z \in V$.
- **Compiling counterexample**: `Papers.arxiv_1608_02111.lemBohrIsOpen_literal_counterexample` in
  [Defs.lean](Papers/arxiv_1608_02111/Defs.lean) proves on `UnitAddCircle` that for $U = \{x : \|x\| < 1/4\}$ (a
  Bohr-$(1, 1/4)$ neighborhood of $0$), every neighborhood $V$ of $0$ contains $z \in V$ such
  that `¬ IsTopBohrNhds UnitAddCircle k' η' z U` for all $k', \eta'$.
- **Repair**: Formalize `exists_nhds_forall_isTopBohrNhds_half` and
  `exists_isOpen_forall_contains_isTopBohrNhds_half` in [Defs.lean](Papers/arxiv_1608_02111/Defs.lean) concluding
  `∃ W : Set Z, IsTopBohrNhds Z k (η / 2) z W ∧ W ⊆ U`.

### 5. Omitted positivity hypothesis $c > 0$ in Lemma 3.4

- **Compiled location**: `ThreefoldDifferences.tex`, Section 3.1, lines 125–138, Lemma 3.4.
- **Discrepancy**: Lemma 3.4 states that if $p(z) = \sum_{\chi \in S} c_\chi \chi(z)$ with
  $|c_\chi| \le 1$ and $\mathrm{Re}\, p(a) \ge c$, then $\{x \in Z : \mathrm{Re}\, p(x) > 0\}$
  contains a Bohr-$(k, \eta)$ neighborhood of $a$ with $k = |S|$ and $\eta = \frac{c}{2\pi |S|}$,
  omitting the positivity hypothesis $c > 0$ (which holds in the paper's application on line 218,
  where $c \ge \tfrac{1}{2}\delta^4 > 0$). Without $c > 0$, the stated radius $\eta = \frac{c}{2\pi |S|}$
  is nonpositive, and at $c = 0$ taking $Z = \mathbb{T}$, $S = \{1\}$, and $c_1 = 0$ gives $p \equiv 0$
  with $\mathrm{Re}\, p(0) = 0 \ge c$ while $\{x \in \mathbb{T} : \mathrm{Re}\, p(x) > 0\} = \varnothing$
  contains no Bohr neighborhood of $0$. Requiring $c > 0$ also guarantees that $S$ is nonempty
  (since $S = \varnothing$ yields $p \equiv 0$).
- **Repair**: Formalize `Papers.arxiv_1608_02111.exists_isTopBohrNhds_re_trigPoly_pos` in
  [Defs.lean](Papers/arxiv_1608_02111/Defs.lean) with the explicit positivity hypothesis `hc : 0 < c`.
