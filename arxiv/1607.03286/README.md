# The Ho–Zhao Problem (`arXiv:1607.03286v2`)

Lean 4 formalization of **The Ho-Zhao problem** by Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung,
and Xiaoyong Xi (`arXiv:1607.03286v2`, *Logical Methods in Computer Science*, Vol. 14, Issue 1,
Paper 7, 2018).

## Source & Attribution

- **Title**: *The Ho-Zhao problem*
- **Authors**: Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi
- **Copyright**: Copyright © 2018 Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi,
  retained under the license below.
- **Source**: https://arxiv.org/abs/1607.03286v2 (`arXiv:1607.03286v2`); published in *Logical
  Methods in Computer Science*, Volume 14, Issue 1, Paper 7 (January 17, 2018), DOI:
  https://doi.org/10.23638/LMCS-14(1:7)2018 (`10.23638/LMCS-14(1:7)2018`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed "as-is" and provided without
  warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and
  Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files under `Papers/arxiv_1607_03286/`
  together with `README.md` are an AI-generated formalization adapted from the
  source article by translating and mechanizing its mathematical definitions, theorem statements,
  and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope & Verification

Every section, definition, proposition, lemma, theorem, corollary, and mathematical remark of
`arXiv:1607.03286v2` (Sections 1–5 and Final Remarks) is formalized under standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`), with no custom axioms, external pillar
assumptions, or open-conjecture hypotheses.

## Mathematical Overview

For a partially ordered set $P$, the collection $\Gamma(P)$ of Scott-closed subsets ordered by
inclusion forms a complete distributive lattice (coframe). A class $\mathbf{C}$ of posets is
*$\Gamma$-faithful* (`Papers.arxiv_1607_03286.IsGammaFaithful`) if for all $P, Q \in \mathbf{C}$,
an order isomorphism $\Gamma(P) \cong \Gamma(Q)$ implies an order isomorphism $P \cong Q$. Ho and
Zhao (2009) asked whether the category $\mathbf{DCPO}$ of directed-complete partial orders is
$\Gamma$-faithful.

1. **Order sobrification and dominated dcpos (Sections 1–2)**:
   - After refuting the candidate counterexample $(\Upsilon, \Psi) = ([0, 1], \{[0, a] \mid 0 < a
     \le 1\})$ of Alghoussein and Ibrahim (`Papers.arxiv_1607_03286.ClosedIntervalIccPsi`), the
     paper establishes the dual adjunction $\Gamma \dashv \mathrm{irr}$ between $\mathbf{DCPO}$ and
     $\mathbf{coFrm}^{\mathrm{op}}$ (`Papers.arxiv_1607_03286.scottClosedsIrrAdjunction`) and the
     induced *order sobrification* monad $\widehat{D}$ of Scott-closed irreducible subsets ordered
     by inclusion (`Papers.arxiv_1607_03286.OrderSobrification`), proving $\widehat{D} \cong
     \widehat{E} \iff \Gamma(D) \cong \Gamma(E)$
     (`Papers.arxiv_1607_03286.OrderSobrification.nonempty_orderIso_iff_closeds`).
   - Using the relation $A' \triangleleft A$ ($\exists x \in A,\; A' \subseteq \mathord{\downarrow}
     x$), lower sections $\nabla A$, and the intrinsic relation $x' \prec x$ on strongly complete
     dcpos, the authors define *dominated dcpos* (`Papers.arxiv_1607_03286.IsDominatedDCPO`) as
     dcpos in which $\nabla A$ is Scott-closed in $\widehat{D}$ for every $A \in \widehat{D}$. For
     dominated dcpos, $\eta_D : D \to K(\widehat{D})$ is an order isomorphism onto the
     $\prec$-compact elements of $\widehat{D}$, making $\mathbf{domDCPO}$ $\Gamma$-faithful
     (`Papers.arxiv_1607_03286.isGammaFaithful_isDominatedDCPO`) and subsuming strongly complete
     dcpos, bounded-complete dcpos, complete lattices, Scott-sober dcpos, continuous dcpos, order
     sobrifications, and dcpos whose Scott topologies are well-filtered and compact-saturated
     coherent.
2. **Johnstone's dcpo $\mathcal{S}$ and the Ho–Xi counterexample $\mathcal{H}$ (Sections 3–5)**:
   - Johnstone's non-sober dcpo $\mathcal{S} = \mathbb{N} \times \overline{\mathbb{N}}$
     (`Papers.arxiv_1607_03286.JohnstoneDCPO`) has $\widehat{\mathcal{S}} \cong \mathcal{S}^\top$,
     is dominated (`Papers.arxiv_1607_03286.JohnstoneDCPO.instIsDominatedDCPO`, hence
     $\Gamma(\mathcal{S}) \not\cong \Gamma(\widehat{\mathcal{S}})$), and witnesses non-idempotence
     of the order sobrification monad ($\widehat{\widehat{\mathcal{S}}} \not\cong
     \widehat{\mathcal{S}}$).
   - Iteratively gluing copies of $\mathcal{S}$ along finite levels yields the Ho–Xi dcpo
     $\mathcal{H} = \mathbb{N} \times \mathbb{N}^*$ (`Papers.arxiv_1607_03286.HoXiPoset`), realized
     both as the quotient of $\bigsqcup_{s \in \mathbb{N}^*} \mathcal{S}_s$
     (`Papers.arxiv_1607_03286.HoXiRawPoset`) with the quotient order and quotient Scott topology
     and explicitly via string relations $<_1, <_2, <_3$.
   - Using the sober level tree $\mathcal{T} = (\mathbb{N}^*, \sqsubseteq)$
     (`Papers.arxiv_1607_03286.HoXiTree`) and closedness of the Scott-continuous level projection
     $l : \mathcal{H} \to \mathcal{T}$ (`Papers.arxiv_1607_03286.HoXiPoset.isClosedMap_levelProj`),
     every Scott-closed irreducible subset of $\mathcal{H}$ is either a singleton closure
     $\mathord{\downarrow}(m, s)$ or a level downset $\mathord{\downarrow} L_s$
     (`Papers.arxiv_1607_03286.HoXiPoset.isClosed_and_isIrreducible_iff`). Each
     $\mathord{\downarrow} L_s$ is the directed supremum in $\widehat{\mathcal{H}}$ of
     $(\mathord{\downarrow} L_{n :: s})_{n \in \mathbb{N}}$, showing both that $\mathcal{H}$ is not
     dominated (`Papers.arxiv_1607_03286.HoXiPoset.not_isDominatedDCPO`) and that
     $\Gamma(\mathcal{H}) \cong \Gamma(\widehat{\mathcal{H}})$
     (`Papers.arxiv_1607_03286.HoXiPoset.scottClosedsOrderIsoSobrification`) while $\mathcal{H}
     \not\cong \widehat{\mathcal{H}}$
     (`Papers.arxiv_1607_03286.HoXiPoset.isEmpty_orderIso_sobrification`). Consequently,
     $\mathbf{DCPO}$ is not $\Gamma$-faithful
     (`Papers.arxiv_1607_03286.not_isGammaFaithful_isDirectedComplete`).

## Module Structure

| Module | Sections Covered | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1607_03286/OrderSobrification.lean` | §1, §2.1, §2.2, §2.3 | `Papers.arxiv_1607_03286.IsLatticeEquivalent`, `Papers.arxiv_1607_03286.IsGammaFaithful`, `Papers.arxiv_1607_03286.ClosedIntervalIccPsi`, `Papers.arxiv_1607_03286.isEmpty_closeds_withScott_unitInterval_orderIso_closedIntervalIccPsi`, `Papers.arxiv_1607_03286.IsStronglyCompleteDCPO`, `Papers.arxiv_1607_03286.IsStronglyClosed`, `Papers.arxiv_1607_03286.scottClosedsIrrAdjunction`, `Papers.arxiv_1607_03286.OrderSobrification`, `Papers.arxiv_1607_03286.OrderSobrification.join`, `Papers.arxiv_1607_03286.OrderSobrification.nonempty_orderIso_iff_closeds` |
| `Papers/arxiv_1607_03286/DominatedDCPO.lean` | §2.4, §2.5, §3 (Prop. 3.2 & Rem. 3.3), §5.4 (Prop. 5.7), Final Remarks | `Papers.arxiv_1607_03286.OrderSobrification.DominatedBelow`, `Papers.arxiv_1607_03286.IrredWayBelow`, `Papers.arxiv_1607_03286.IsDominatedDCPO`, `Papers.arxiv_1607_03286.OrderSobrification.unitIrredCompactOrderIso`, `Papers.arxiv_1607_03286.IsDominatedDCPO.tfae_orderIso`, `Papers.arxiv_1607_03286.isGammaFaithful_isDominatedDCPO`, `Papers.arxiv_1607_03286.IsBoundedCompleteDCPO`, `Papers.arxiv_1607_03286.IsCompactSaturatedCoherent`, `Papers.arxiv_1607_03286.isDominatedDCPO_of_isWellFilteredSpace_of_isCompactSaturatedCoherent`, `Papers.arxiv_1607_03286.JohnstoneDCPO.instIsDominatedDCPO`, `Papers.arxiv_1607_03286.HoXiPoset.not_isDominatedDCPO`, `Papers.arxiv_1607_03286.HoXiPoset.isGammaFaithful_singleton` |
| `Papers/arxiv_1607_03286/JohnstoneDCPO.lean` | §3 (up to Prop. 3.1), §4 (quotient order & Scott topology), §5.1 (Remark 5.2) | `Papers.arxiv_1607_03286.JohnstoneDCPO`, `Papers.arxiv_1607_03286.JohnstoneDCPO.instIsDirectedComplete`, `Papers.arxiv_1607_03286.JohnstoneDCPO.not_quasiSober_withScott`, `Papers.arxiv_1607_03286.JohnstoneDCPO.isClosed_and_isIrreducible_iff`, `Papers.arxiv_1607_03286.HoXiPoset.johnstoneCopyOrderIso`, `Papers.arxiv_1607_03286.HoXiRawPoset`, `Papers.arxiv_1607_03286.hoXiPoset_le_iff_forall_preorder`, `Papers.arxiv_1607_03286.isQuotientMap_hoXiRawPosetProj` |
| `Papers/arxiv_1607_03286/HoXiOrder.lean` | §4 (setoid), §5.1–§5.5 | `Papers.arxiv_1607_03286.HoXiPoset`, `Papers.arxiv_1607_03286.HoXiPoset.instIsDirectedComplete`, `Papers.arxiv_1607_03286.HoXiPoset.level_subset_of_isClosed_of_infinite`, `Papers.arxiv_1607_03286.HoXiPoset.levelHomeomorphCofinite`, `Papers.arxiv_1607_03286.HoXiPoset.levelDownset`, `Papers.arxiv_1607_03286.HoXiTree`, `Papers.arxiv_1607_03286.HoXiTree.instQuasiSoberWithScott`, `Papers.arxiv_1607_03286.HoXiPoset.levelProj` |
| `Papers/arxiv_1607_03286/HoXiIrreducibles.lean` | §5.6 (Lemma 5.10, Cor. 5.11, Thm. 5.12) | `Papers.arxiv_1607_03286.HoXiPoset.slice`, `Papers.arxiv_1607_03286.HoXiPoset.atLeastSliceSet`, `Papers.arxiv_1607_03286.HoXiPoset.isClosed_atLeastSliceSet`, `Papers.arxiv_1607_03286.HoXiPoset.isClosedMap_levelProj`, `Papers.arxiv_1607_03286.HoXiPoset.isClosed_and_isIrreducible_iff` |
| `Papers/arxiv_1607_03286/HoZhaoProblem.lean` | §3 ($\widehat{\mathcal{S}}$ & non-idempotence), §4 & §5.7 (Thm. 4.1 & Cor. 4.2) | `Papers.arxiv_1607_03286.JohnstoneDCPO.orderSobrificationOrderIso`, `Papers.arxiv_1607_03286.JohnstoneDCPO.not_injective_join`, `Papers.arxiv_1607_03286.JohnstoneDCPO.isEmpty_double_orderSobrification_orderIso`, `Papers.arxiv_1607_03286.HoXiPoset.levelDownsetOrderEmbedding`, `Papers.arxiv_1607_03286.HoXiPoset.scottClosedsOrderIsoSobrification`, `Papers.arxiv_1607_03286.HoXiPoset.scottOpensOrderIsoSobrification`, `Papers.arxiv_1607_03286.HoXiPoset.isEmpty_orderIso_sobrification`, `Papers.arxiv_1607_03286.not_isGammaFaithful_isDirectedComplete` |
