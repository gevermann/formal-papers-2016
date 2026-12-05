# Local Freeness in Frame Bundle Prolongations of $C^\infty$ Actions (`arXiv:1608.06595`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Scot Adams, *Local freeness in frame bundle prolongations of $C^\infty$ actions* (`arXiv:1608.06595`, May 24, 2017 revision, `main.tex`).

## Formalization Notes

1. **`main.tex` (`arXiv:1608.06595`, May 24, 2017 revision), Section 2, lines 482–489 and 524–531 ($\mathcal{Q}^+$ and $\mathcal{Q}$ at $j = 0$, $d \ge 1$):**
   The source takes $j \in \mathbb{N}_0 := \mathbb{N} \cup \{0\}$ (line 243) and defines
   $$\mathcal{Q}^+ := \{P \in \mathcal{P}_{E, E}^{1, j} \mid \det(\mathrm{lin}_z^P) \ne 0\}, \qquad \mathcal{Q} := \{P \in \mathcal{P}_{E, E}^{0, j} \mid \det(\mathrm{lin}_z^P) \ne 0\}$$
   for $E = \mathbb{R}^d$ ($d \in \mathbb{N}$, $z = 0_d$), asserting that $\mathcal{Q}^+$ is a dense open subset of $\mathcal{P}_{E, E}^{1, j}$ in bijection with $H_d^j$ (lines 485, 489) and that $\mathcal{Q}$ is a dense open subset of $\mathcal{P}_{E, E}^{0, j}$ in bijection with $F^j E$ (lines 530–531). When $j = 0$ and $d \ge 1$, every polynomial map $P \in \mathcal{P}_{E, E}^{0, 0}$ is constant, so $\mathrm{lin}_z^P = 0$ and $\det(\mathrm{lin}_z^P) = 0$; consequently $\mathcal{Q}^+ = \mathcal{Q} = \emptyset$, so neither set is dense in its ambient space nor in bijection with $H_d^0 \cong \{1\}$ or $F^0 E \cong \mathbb{R}^d$.
   - **Lean witness**: `Papers.arxiv_1608_06595.erratum_zero_order_poly_det_empty` (`Papers/arxiv_1608_06595/JetGroup.lean`) proves that for every `1 ≤ d`, `{P : PolyMap d 0 (EuclideanSpace ℝ (Fin d)) | IsUnit P.linearPart.toLinearMap.det} = ∅` and is not dense, while `HigherFrameBundle d 0 (𝓡 d) (EuclideanSpace ℝ (Fin d))` and `JetGroup d 0` are both nonempty.
   - **Formalization**: `Papers.arxiv_1608_06595.FrameOpenSet` and `Papers.arxiv_1608_06595.JetGroupOpenSet` (`Papers/arxiv_1608_06595/JetGroup.lean`) define the open polynomial models as `Set.univ` when `j = 0` and as `{P | IsUnit P.linearPart.toLinearMap.det}` (respectively its preimage in `JetGroupModel d j`) when `j ≥ 1`, recovering density (`dense_frameOpenSet`, `dense_jetGroupOpenSet`) and the smooth diffeomorphisms `euclidFrameDiffeomorph` and `jetGroupDiffeomorph` for all `j : ℕ`.

2. **`main.tex` (`arXiv:1608.06595`, May 24, 2017 revision), Section 2, line 552 ($\pi_N^j((F^j f)(q)) = \pi_M^j(q)$):**
   In the second bullet describing $F^j f \in D_O^\infty(F^j M, F^j N)$ for a partial diffeomorphism $f \in D_O^\infty(M, N)$, line 552 prints $\forall q \in \mathrm{dom}[F^j f],\; \pi_N^j((F^j f)(q)) = \pi_M^j(q)$, omitting $f$ on the right-hand side; the intended identity is $\pi_N^j((F^j f)(q)) = f(\pi_M^j(q))$.
   - **Lean witness**: `Papers.arxiv_1608_06595.erratum_higherFrameProj_higherFrameMap_counterexample` (`Papers/arxiv_1608_06595/FrameProlongation.lean`) proves for $M = N = \mathbb{R}^1$, $j = 0$, the global translation $f(x) = x + (1 : \mathbb{R}^1)$, and $q = J_{\mathbb{R}}^0(\mathrm{id})$ that `higherFrameProj (higherFrameMap (d := 1) (j := 0) f q _) ≠ higherFrameProj q`.
   - **Formalization**: `Papers.arxiv_1608_06595.higherFrameProj_higherFrameMap` (`Papers/arxiv_1608_06595/FrameProlongation.lean`) proves `higherFrameProj (higherFrameMap (j := j) f q hq) = f (higherFrameProj q)` for all `d, j : ℕ`, partial diffeomorphisms `f`, and frames `q` with `higherFrameProj q ∈ f.source`.

## Source & Attribution

- **Title**: *Local freeness in frame bundle prolongations of $C^\infty$ actions*
- **Author(s)**: Scot Adams
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1608.06595 (`arXiv:1608.06595`, submitted 2016-08-23, revised 2017-05-24); arXiv math.DS (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Module root: `Papers.arxiv_1608_06595` (all declarations live inside `namespace Papers.arxiv_1608_06595` across the 12 modules under `Papers/arxiv_1608_06595/`).
- The formalization covers all definitions, lemmas, corollaries, counterexamples, and the main theorem across Sections 1–12 of `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Actions.lean`](Papers/arxiv_1608_06595/Actions.lean) | Sections 2–5 (Lemmas 3.1, 4.1, 5.1; Corollaries 4.2, 5.2; lines 241–649) | `EventuallyDenseOpen`, `IsEffective`, `IsFreeAction`, `IsFixpointRare`, `IsLocallyFree`, `HasConstantRank`, `const_rank_fiber_properties`, `leftCoset_stabilizer_properties`, `stabilizer_submanifold_properties`, `submanifoldTangentSubspace_stabilizer_one_eq_isotropy`, `injective_fundamentalVectorField_of_discrete_stabilizer` |
| [`FirstOrderStabilizer.lean`](Papers/arxiv_1608_06595/FirstOrderStabilizer.lean) | Section 2 (lines 350–364) | `firstOrderStabilizer`, `isClosed_firstOrderStabilizer`, `firstOrderIsotropy`, `isOpen_setOf_finrank_isotropy_lt`, `isOpen_setOf_finrank_firstOrderIsotropy_lt` |
| [`RealAnalyticLie.lean`](Papers/arxiv_1608_06595/RealAnalyticLie.lean) | Section 6 (Lemma 6.1 and disconnected example; lines 650–771) | `conj_mem_of_forall_conj_mem_open_of_connected`, `mem_of_forall_conj_mem_open_of_connected`, `isFixpointRare_of_effective_on_open_connected_locallyCompact`, `exists_disconnected_smooth_action_effective_on_open_not_fixpointRare` |
| [`PolynomialMaps.lean`](Papers/arxiv_1608_06595/PolynomialMaps.lean) | Section 2 (lines 378–478) | `MultiIndexLe`, `multiIndexPartial`, `PolyMap`, `AgreeToOrderEuclid`, `taylorPolyMap`, `PolyMap.polyComp` |
| [`PolyPushforward.lean`](Papers/arxiv_1608_06595/PolyPushforward.lean) | Section 7 (Lemmas 7.1–7.2; lines 772–969) | `polyPushforward`, `contDiffOn_polyPushforward`, `agreeToOrder_polyPushforward_zero`, `agreeToOrder_polyPushforward_zero_iff` |
| [`JetGroup.lean`](Papers/arxiv_1608_06595/JetGroup.lean) | Section 2 (lines 365–535) | `AgreeToOrder`, `AgreeToOrderPartial`, `ReverseChartAtZero`, `HigherFrameBundle`, `JetGroup`, `instLieGroupJetGroup`, `FrameOpenSet`, `dense_frameOpenSet`, `JetGroupOpenSet`, `dense_jetGroupOpenSet`, `erratum_zero_order_poly_det_empty` |
| [`FrameBundle.lean`](Papers/arxiv_1608_06595/FrameBundle.lean) | Section 2 (lines 524–540) | `instIsManifoldHigherFrameBundle`, `contMDiff_higherFrameProj`, `surjective_mfderiv_higherFrameProj`, `isOpenMap_higherFrameProj`, `FrameOpens`, `euclidFrameDiffeomorph` |
| [`FrameProlongation.lean`](Papers/arxiv_1608_06595/FrameProlongation.lean) | Sections 2 & 8 (lines 510–556, 970–1114) | `higherFrameSource`, `higherFrameTarget`, `higherFrameMap`, `higherFrameOpenDiffeomorph`, `higherFramePartialDiffeomorph`, `higherFrameDiffeomorph`, `higherFrameDivision`, `higherFrameLocalTriv`, `erratum_higherFrameProj_higherFrameMap_counterexample` |
| [`FrameJetOrder.lean`](Papers/arxiv_1608_06595/FrameJetOrder.lean) | Section 8 (Lemmas 8.1–8.2; lines 970–1114) | `higherFrameZeroDiffeomorph`, `agreeToOrderPartial_of_higherFrameMap_eq`, `agreeToOrder_of_higherFrameDiffeomorph_eq`, `agreeToOrderPartial_iff_higherFrameMap`, `agreeToOrder_diffeomorph_iff_higherFrameDiffeomorph` |
| [`IteratedFrameBundle.lean`](Papers/arxiv_1608_06595/IteratedFrameBundle.lean) | Sections 9–10 (Lemmas 9.1–9.3, 10.1; lines 1115–1260) | `iteratedFrameBaseChart`, `iteratedFrameLiftChart`, `agreeToOrder_iff_iteratedFrameLiftChart`, `iteratedFrameInclusion`, `existsUnique_iteratedFrameInclusion`, `injective_iteratedFrameInclusion`, `naturality_iteratedFrameInclusion_partial`, `naturality_iteratedFrameInclusion_diffeomorph` |
| [`StabilizerDecay.lean`](Papers/arxiv_1608_06595/StabilizerDecay.lean) | Section 11 (Lemmas 11.1–11.2; lines 1261–1562) | `eventuallyDenseOpen_finrank_firstOrderIsotropy_lt_of_eq`, `eventuallyDenseOpen_finrank_firstOrderIsotropy_le_pred` |
| [`LocalFreeness.lean`](Papers/arxiv_1608_06595/LocalFreeness.lean) | Section 12 (Theorem 12.1 and sharpness example; lines 1563–1776) | `highOrderStabilizer`, `highOrderIsotropy`, `exists_invariant_dense_open_isLocallyFree_higherFrameBundle`, `isLocallyFree_setOf_mem_invariant_dense_open`, `example_not_locallyFree_higherFrameBundle_sub_two` |

## Axiom & Soundness Disclosure

- **Standard Lean axioms**: Every declaration in `Papers.arxiv_1608_06595` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem`s, and zero `sorry`s. In particular, the Gleason–Yamabe approximation step used in Section 6 (`isFixpointRare_of_effective_on_open_connected_locallyCompact`) relies on `TopologicalGroup.exists_isLieQuotientKernel_subset_nhds_of_connectedSpace` from `PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.Corollaries`, which is proved unconditionally under standard Lean axioms.
- **Formalization notes**: Two local statements in Section 2 of `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision) have boundary or typographical discrepancies that are witnessed and resolved in Lean—namely lines 482–489 and 524–531 ($\mathcal{Q}^+ = \mathcal{Q} = \emptyset$ at $j = 0, d \ge 1$) and line 552 ($\pi_N^j((F^j f)(q)) = \pi_M^j(q)$ omitting $f$ on the right-hand side). See `## Formalization Notes` for details, Lean witnesses, and the formalization.

## Building

```bash
lake build Papers_arxiv_1608_06595
```
