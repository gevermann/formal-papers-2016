# Bohr Topology and Difference Sets for Some Abelian Groups (`arXiv:1608.01014v5`)

Formalization in Lean 4 (`v4.36.0`, `module` system) of John T. Griesmer's preprint
*"Bohr topology and difference sets for some abelian groups"* (`arXiv:1608.01014v5`, source file
`Bohr_and_recurrence_revision2_Nov17.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Every headline result and supporting lemma of `arXiv:1608.01014v5`
(`Bohr_and_recurrence_revision2_Nov17.tex`) is formalized faithfully under standard Lean axioms.
The notes below record minor typographical slips and explicit parameter conventions handled during
formalization; none affects any main result of the paper.

1. **Lemma 1.9** (`Bohr_and_recurrence_revision2_Nov17.tex:145`): the source text contains a minor
   clerical typo writing $A \cap (g+) = \varnothing$ for $A \cap (g + A) = \varnothing$. In
   [`DynamicalRecurrence.lean`](Papers/arxiv_1608_01014/DynamicalRecurrence.lean), `lem_additivity` formalizes the intended
   disjoint-translate hypothesis `Disjoint A (g +ᵥ A)`.
2. **Lemma 3.2(ii)** (`Bohr_and_recurrence_revision2_Nov17.tex:303`): for $v \in V(n, k)$ with
   $k \le n$, the statement writes at least $n - k$ subintervals $\tau \in \Omega_n$ with
   $v_\tau = \mathbf{1}$, whereas the proof counts $|\Omega_n| - k = 2^n - k$. In
   [`GroupModel.lean`](Papers/arxiv_1608_01014/GroupModel.lean), `card_restrictCyl_eq_constOne_of_mem_shiftedHammingBall`
   proves the sharp $2^n - k$ bound and `card_restrictCyl_eq_constOne_ge_sub` records the stated
   $n - k$ consequence.
3. **Lemma 4.3 proof sketch** (`Bohr_and_recurrence_revision2_Nov17.tex:350–352`): the statement
   of Lemma 4.3 holds as stated for all $1 \le k \le n$ and is proved verbatim in
   [`ChromaticIntersectivity.lean`](Papers/arxiv_1608_01014/ChromaticIntersectivity.lean) (`lem_chromaticBase`). In the
   paper's proof text, $n = k - 1$ stands for $k = n - 1$, and the odd-case choice
   $n = 2r + k + 1$ gives $2r = n - k - 1 < n - k$; taking $r = \lfloor (n - k + 1) / 2 \rfloor$
   uniformly handles both parities via Lovász's Kneser theorem (`thm_lovasz`).
4. **Equation (4.5) and Definition 5.8 remark** (`Bohr_and_recurrence_revision2_Nov17.tex:568, 676`):
   membership $\mathbf{0} \in C(0, n; k)$ (resp. $\mathbf{0} \in C_p(0, n; k)$) holds if and only
   if $2k \le 2^n$ (resp. $pk \le 2^n$), as established in `zero_mem_baseC2_iff` and
   `zero_mem_baseCp_iff` ([`BiasPartition.lean`](Papers/arxiv_1608_01014/BiasPartition.lean)). The inductive scale-sequence
   constructors in Sections 4.3 and 5.4 (`exists_scaleSeq_C2`, `exists_scaleSeq_Cp` in
   [`BiasDensity.lean`](Papers/arxiv_1608_01014/BiasDensity.lean)) enforce $p \cdot 3(l + 1) \le 2^{n_{l+1} - n_l}$, so all
   inclusions $A_l \subseteq A_{l+1}$ and all headline theorems hold unconditionally.
5. **Corollary 5.13** (`Bohr_and_recurrence_revision2_Nov17.tex:724`): the source text has a minor
   argument-order typo writing $C(n, m; k)$ for $C(m, n; k)$ (matching Definition 5.11 and Lemma
   5.12). In [`BiasPartition.lean`](Papers/arxiv_1608_01014/BiasPartition.lean), `cor_pSumset` uses `iterCp p m n k`.
6. **Question 5.16** (`Bohr_and_recurrence_revision2_Nov17.tex:763–765`): in
   [`MainTheorems.lean`](Papers/arxiv_1608_01014/MainTheorems.lean), `QuestionChromaticNumber` explicitly includes the
   ambient-dimension bound `k ≤ n` so that $n$ grows with $k$ (for fixed small $n < k$,
   $g + H_{n, k} = \mathbb{F}_p^n$ has finite chromatic number $p^n$).

## Source & Attribution

- **Title**: *Bohr topology and difference sets for some abelian groups*
- **Author**: John T. Griesmer (Department of Applied Mathematics and Statistics, Colorado School of Mines)
- **Copyright**: Copyright © 2016–2017 the author (retained under the Creative Commons license; initial arXiv submission dated 2016-08-02; revision v5 dated 2017-11-06, source `Bohr_and_recurrence_revision2_Nov17.tex`)
- **Source**: [arXiv:1608.01014](https://arxiv.org/abs/1608.01014) (`https://arxiv.org/abs/1608.01014`, version v5, LaTeX source `Bohr_and_recurrence_revision2_Nov17.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL `https://creativecommons.org/licenses/by/4.0/`, legal code `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: The source work is made available under CC BY 4.0 on an as-is basis without warranties of any kind (see Section 5 of `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules, together with `README.md`, are an AI-generated formalization adapted from the source preprint (mathematical definitions, statements, and proofs translated and formalized in Lean 4). No endorsement by, or affiliation with, the original author is implied.

## Scope

Every formalizable compiled theorem, lemma, corollary, observation, and open question in
Sections 1–5 of `Bohr_and_recurrence_revision2_Nov17.tex` (`arXiv:1608.01014v5`) is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
and zero `sorry`s:

- **Headline $p = 2$ results (Theorems 1.2 and 1.7)**: proved unconditionally both on the
  locally constant Cantor-space presentation `Gp 2` (`thm_main`, `thm_pwSynd`) and on the
  countable direct sum `GpDirectSum 2` (`thm_main_directSum`, `thm_pwSynd_directSum`), using
  Lovász's Kneser graph theorem (Theorem 4.1), Lemmas 4.2–4.5, the $(C, F)$ sumset machinery of
  Section 4.2 (Definitions 4.6 and 4.10, Lemmas 4.7–4.9, 4.11–4.12, 4.14, 4.16–4.17, Corollary
  4.13, Observation 4.15), and Lemma 1.9 (`lem_additivity`).
- **Headline general-prime results (Theorem 1.4, Lemma 1.5, and Theorem 1.8)**: proved
  unconditionally for every prime `p` on both `Gp p` and `GpDirectSum p` (`thm_oddp`,
  `thm_oddp_directSum`, `lem_overCritical`, `lem_overCritical_directSum`, `thm_anyPrime`,
  `thm_anyPrime_directSum`, `thm_pwBohr`, `thm_pwBohr_odd`, `thm_pwBohr_directSum`,
  `thm_pwBohr_odd_directSum`), together with all supporting Section 5.1–5.4 results (Lemma 5.2,
  Observations 5.3–5.4, Lemmas 5.5–5.7, 5.9–5.10, 5.12, 5.14–5.15, Definitions 5.8 and 5.11,
  Corollary 5.13).
- **Dynamical recurrence separation (Corollary 1.10)**: topological and measurable recurrence
  (`IsTopologicalRecurrenceSet`, `IsMeasurableRecurrenceSet`) are formalized with full
  Bergelson–McCutcheon bridges (`isTopologicalRecurrenceSet_iff_isChromaticallyIntersective` and
  `not_isMeasurableRecurrenceSet_of_disjoint_sub` via ergodic Furstenberg correspondence in
  `PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence`), yielding both parts of Corollary 1.10 on
  `Gp` (`cor_dynamical`) and `GpDirectSum` (`cor_dynamical_directSum`).
- **Open questions and negative answers (Questions 1.1, 1.6, 5.16, and 5.17)**: `QuestionRuzsa`,
  `QuestionIsrPart1`–`Part3`, `QuestionChromaticNumber`, and `QuestionHereditaryPart1`–`Part3` are
  stated as `Prop` predicates. As proved in `arXiv:1608.01014v5`, all three parts of Question 1.6
  are formally refuted (`not_questionIsrPart1`, `not_questionIsrPart2`, `not_questionIsrPart3`,
  together with per-group refutations `not_questionIsrPart1_of_equiv_gp2`,
  `not_questionIsrPart2_at_gp`, and `not_questionIsrPart3_at_gp`).

## Module Map

| Source section / results | Lean module | Main declarations |
|:--- |:--- |:--- |
| Amenable Følner / Banach density, Bohr topology, piecewise Bohr, compactification, Kneser chromatic number, Furstenberg correspondence | `PaperLib.Dynamics.Amenable.FolnerDensity`, `PaperLib.Dynamics.Amenable.BogoliubovFolner`, `PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic`, `PaperLib.Algebra.Group.Pointwise.Set.PiecewiseSyndeticSet`, `PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence` | `AddGroup.folnerUpperBanachDensity`, `AddCommGroup.IsBohrNbhd`, `AddCommGroup.IsPiecewiseBohr`, `AddCommGroup.IsPiecewiseSyndetic`, `SimpleGraph.exists_monochromatic_edge_kneserGraph`, `MeasureTheory.exists_ergodic_clopen_generic_correspondence_of_upperBanachDensity_pos` |
| §3 & §5.1: $\mathbb{F}_p^\omega$, $G_p$, levels, cylinders, content, restrictions, Hamming balls, Lemma 3.2 | [`GroupModel.lean`](Papers/arxiv_1608_01014/GroupModel.lean) | `GpDirectSum`, `Gp`, `gpLevel`, `gpDirectSumEquivGp`, `cylContent`, `restrictCyl`, `hammingBall`, `shiftedHammingBall`, `restrictCyl_mem_hammingBall`, `restrictCyl_mem_shiftedHammingBall`, `card_restrictCyl_eq_constOne_of_mem_shiftedHammingBall` |
| §3.1 (Obs. 3.1) & §5.1–5.2 (Lemmas 5.2, 5.5, 5.6; Obs. 5.3, 5.4): Bohr topology, Følner exhaustion, $k$-Bohr density | [`BohrCriteria.lean`](Papers/arxiv_1608_01014/BohrCriteria.lean) | `isFolnerSeq_gpLevel`, `limsup_inter_gpLevel_le_folnerUpperBanachDensity`, `bohrIntersective_vadd_sub_self`, `dense_toBohr_iff_forall_finite_group_hom`, `exists_list_sum_le_prime_mul_dim_of_closure_eq_top`, `IsKBohrDense`, `isKBohrDense_finHammingBall`, `dense_toBohr_iUnion_hammingBall_add`, `dense_toBohr_iUnion_shiftedHammingBall` |
| §1.3, §2.2, §4.1, §5.5 (Theorem 4.1; Lemmas 4.2–4.5): chromatic intersectivity, Lovász Kneser bound, translates of Hamming balls | [`ChromaticIntersectivity.lean`](Papers/arxiv_1608_01014/ChromaticIntersectivity.lean) | `IsRChromaticallyIntersective`, `IsChromaticallyIntersective`, `chromaticNumberSet`, `isPiecewiseSyndetic_of_union`, `isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic`, `dense_toBohr_of_forall_vadd_isChromaticallyIntersective`, `thm_lovasz`, `lem_poincare`, `lem_chromaticBase`, `lem_chromaticTranslate`, `lem_chromatic_iUnion_hammingBall`, `lem_chromatic_vadd_iUnion_shiftedHammingBall` |
| §4.2 & §5.3 (Defs. 4.6, 4.10, 5.8, 5.11; Lemmas 4.7–4.8, 4.12, 4.16–4.17, 5.7, 5.9, 5.12, 5.15; Cors. 4.13, 5.13; Obs. 4.15; Remark 5.1): $(C, F)$ sumset construction | [`BiasPartition.lean`](Papers/arxiv_1608_01014/BiasPartition.lean) | `baseC2`, `lem_uShift`, `lem_baseDisjoint`, `iterC2`, `lem_uniqueness`, `cor_uniqueness`, `obs_cRestriction`, `lem_cPlusU`, `sumIterC2`, `lem_cShift`, `biasSetP`, `lem_biasBase_shift`, `lem_biasBase_disjoint`, `baseCp`, `lem_cpDisjoint`, `baseCp_two_eq_baseC2`, `iterCp`, `lem_pShift`, `cor_pSumset`, `sumIterCp`, `lem_pCshift` |
| §4.2–4.3 & §5.3–5.4 (Lemmas 4.9, 4.11, 4.14, 5.10, 5.14; Eqs. (4.2), (5.4)): cardinality limits and inductive scale constructors | [`BiasDensity.lean`](Papers/arxiv_1608_01014/BiasDensity.lean) | `lem_basepCard`, `lem_baseCardinality`, `ncard_iterCp_eq_pow`, `ncard_iterC2_eq_pow`, `tendsto_ncard_iterCp_div`, `lem_cCount`, `lem_pCard`, `lem_cardinality`, `exists_scaleSeq_Cp`, `exists_scaleSeq_C2` |
| §1.4–1.5 (Lemma 1.9 & Corollary 1.10 bridges): disjoint-translate additivity, topological and measurable recurrence | [`DynamicalRecurrence.lean`](Papers/arxiv_1608_01014/DynamicalRecurrence.lean) | `lem_additivity`, `IsTopologicalRecurrenceSet`, `isTopologicalRecurrenceSet_iff_isChromaticallyIntersective`, `metric_recurrence_of_isChromaticallyIntersective`, `IsMeasurableRecurrenceSet`, `not_isMeasurableRecurrenceSet_of_disjoint_sub` |
| §1, §4.3, §5.4, §5.5 (Theorems 1.2, 1.4, 1.7, 1.8; Lemma 1.5; Corollary 1.10; Questions 1.1, 1.6, 5.16, 5.17) | [`MainTheorems.lean`](Papers/arxiv_1608_01014/MainTheorems.lean) | `thm_main`, `thm_main_directSum`, `thm_oddp`, `thm_oddp_directSum`, `lem_overCritical`, `lem_overCritical_directSum`, `thm_pwSynd`, `thm_pwSynd_directSum`, `thm_pwBohr`, `thm_pwBohr_odd_directSum`, `cor_dynamical`, `cor_dynamical_directSum`, `not_questionIsrPart1`–`Part3`, `QuestionRuzsa`, `QuestionChromaticNumber`, `QuestionHereditaryPart1`–`Part3` |

## Verification

```bash
lake build Papers.arxiv_1608_01014.MainTheorems
```
