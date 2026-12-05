# Classifying Locally Compact Semitopological Polycyclic Monoids (`arXiv:1609.02865v2`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Serhii Bardyla, *Classifying locally compact semitopological polycyclic monoids* (`arXiv:1609.02865v2`).

## Source & Attribution

- **Title**: Classifying locally compact semitopological polycyclic monoids
- **Author**: Serhii Bardyla
- **Copyright**: Copyright © 2016 Serhii Bardyla (retained under the license below)
- **Source**: https://arxiv.org/abs/1609.02865 (`arXiv:1609.02865v2`, submitted 2016-09-09, revised 2016-11-19; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties or conditions of any kind (see Section 5, Disclaimer of Warranties and Limitation of Liability, of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1609_02865/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Axiom Summary

Every definition, lemma, theorem, and corollary in the compiled source (`arXiv:1609.02865v2`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero open-conjecture hypotheses, zero custom axioms, and zero `sorry`s:

- **Polycyclic monoid foundations** (`PaperLib.GroupTheory.PolycyclicMonoid.{Basic,Presentation,Structure,Submonoid,Topological}`): inverse monoids with zero (`Semigroup.InverseMonoidWithZero`), inverse-monoid generating sets (`InverseMonoid.IsGeneratingSet`), polycyclic generating sets and the rank bound $\lvert\Lambda\rvert \ge 2$ (`Semigroup.IsPolycyclicGeneratingSet`, `Semigroup.IsPolycyclicGeneratingSet.two_le_card`), abstract polycyclic monoids (`Semigroup.IsPolycyclicMonoid`), both the Nivat–Perrot word-congruence quotient $\mathcal{M}_{\lambda^\pm}^0 / {\sim}$ (`Semigroup.PresentedPolycyclicMonoid`) and the reduced normal-form model $\mathcal{P}_\lambda$ (`Semigroup.PolycyclicMonoid`, `Semigroup.CardinalPolycyclicMonoid`) connected by `Semigroup.presentedPolycyclicMulEquiv`, congruence-freeness (`Semigroup.PolycyclicMonoid.con_eq_bot_or_top`), the universal isomorphism $\mathcal{P}_\Lambda \simeq^* S$ (`Semigroup.polycyclicEvalMulEquiv`), Green's $\mathcal{R}$-classes and cardinal rank invariance (`Semigroup.existsUnique_cardinal_mulEquiv`), signed-word prefixes and restricted polycyclic submonoids $S_F$ (`Semigroup.wordPrefixes`, `Semigroup.polycyclicSubmonoid`), and the discrete ($\mathcal{P}_\lambda^d$, `Semigroup.DiscreteCardinalPolycyclicMonoid`) and Alexandroff one-point compactification ($\mathcal{P}_\lambda^c$, `Semigroup.CompactCardinalPolycyclicMonoid`) models.
- **Main Theorem & Corollary** (`namespace Papers.arxiv_1609_02865`):
  - **Main Theorem**: any Hausdorff locally compact semitopological polycyclic monoid $S$ is either discrete or compact (`discreteTopology_or_compactSpace`), and is topologically isomorphic (`≃ₜ*`) either to $\mathcal{P}_\lambda^d$ or to $\mathcal{P}_\lambda^c$ for a unique cardinal $\lambda \ge 2$ (`existsUnique_cardinal_continuousMulEquiv_discrete_or_compact`).
  - **Corollary**: any Hausdorff locally compact topological polycyclic monoid $S$ is discrete (`discreteTopology_of_continuousMul`), and is topologically isomorphic to $\mathcal{P}_\lambda^d$ for a unique cardinal $\lambda \ge 2$ (`existsUnique_cardinal_continuousMulEquiv_discrete`).
- **Formalization notes**: None (all statements in `arXiv:1609.02865v2` hold verbatim).

## Section-to-Module Mapping

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| `PaperLib.GroupTheory.PolycyclicMonoid.Basic` | Introduction (lines 89–95) | `Semigroup.InverseMonoidWithZero`, `InverseMonoid.IsGeneratingSet`, `Semigroup.IsPolycyclicGeneratingSet`, `Semigroup.IsPolycyclicGeneratingSet.two_le_card`, `Semigroup.IsPolycyclicMonoid`, `Semigroup.PolycyclicMonoid`, `Semigroup.CardinalPolycyclicMonoid` |
| `PaperLib.GroupTheory.PolycyclicMonoid.Presentation` | Introduction (lines 95–97) | `Semigroup.PolycyclicWordRel`, `Semigroup.polycyclicWordCon`, `Semigroup.PresentedPolycyclicMonoid`, `Semigroup.presentedPolycyclicMulEquiv` |
| `PaperLib.GroupTheory.PolycyclicMonoid.Structure` | Introduction & Proof setup (lines 98–99, 122–130, 152–158) | `Semigroup.PolycyclicMonoid.con_eq_bot_or_top`, `Semigroup.polycyclicEvalMulEquiv`, `Semigroup.posSubmonoid`, `Semigroup.greenRClass_one_eq_posSubmonoid`, `Semigroup.existsUnique_cardinal_mulEquiv`, `Semigroup.finite_mul_eq_fiber` |
| `PaperLib.GroupTheory.PolycyclicMonoid.Submonoid` | Proof setup (lines 124, 187, 216) | `Semigroup.posWordLength`, `Semigroup.wordPrefixes`, `Semigroup.setPrefixes`, `Semigroup.polycyclicSubmonoid`, `Semigroup.exists_finite_superset_mem_polycyclicSubmonoid` |
| `PaperLib.GroupTheory.PolycyclicMonoid.Topological` | Introduction (lines 100–106, 111) | `Semigroup.DiscretePolycyclicMonoid`, `Semigroup.DiscreteCardinalPolycyclicMonoid`, `Semigroup.CompactPolycyclicMonoid`, `Semigroup.CompactCardinalPolycyclicMonoid`, `Semigroup.CompactPolycyclicMonoid.homeomorphOnePoint`, `Semigroup.CompactPolycyclicMonoid.not_continuousMul` |
| [`Papers/arxiv_1609_02865/FiniteRank.lean`](Papers/arxiv_1609_02865/FiniteRank.lean) | Lemmas 1–9 (`proposition-2.8`, `l:1`, `l1`, `l:new`, `l2`, `l3`, `l4`, `l:8`, `main`; lines 128–208) | `Semigroup.finite_mul_eq_fiber`, `isOpen_singleton_of_ne_zero`, `finite_diff_of_isCompact_of_mem_nhds_zero`, `Semigroup.exists_mem_posSubmonoid_greenRClass_eq`, `exists_infinite_greenRClass_inter`, `infinite_inter_greenRClass_of_ne_zero`, `finite_greenRClass_one_diff_of_finite`, `finite_greenRClass_diff_of_finite`, `finite_compl_of_finite` |
| [`Papers/arxiv_1609_02865/Classification.lean`](Papers/arxiv_1609_02865/Classification.lean) | Lemmas 10–12 (`l5`, `c2`, `main2`), Main Theorem, and Corollary (lines 108–114, 210–251) | `finite_greenRClass_one_diff`, `finite_greenRClass_diff`, `finite_compl_of_isCompact_mem_nhds_zero`, `compactSpace_of_not_discreteTopology`, `finite_compl_and_compactSpace`, `homeomorphOnePoint`, `discreteTopology_or_compactSpace`, `existsUnique_cardinal_continuousMulEquiv_discrete_or_compact`, `discreteTopology_of_continuousMul`, `existsUnique_cardinal_continuousMulEquiv_discrete` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_1609_02865
lake exe runLinter --no-build Papers.arxiv_1609_02865.FiniteRank Papers.arxiv_1609_02865.Classification
lake exe module-system Papers.arxiv_1609_02865.FiniteRank Papers.arxiv_1609_02865.Classification
lake exe axioms --module Papers.arxiv_1609_02865.FiniteRank
lake exe axioms --module Papers.arxiv_1609_02865.Classification
```
