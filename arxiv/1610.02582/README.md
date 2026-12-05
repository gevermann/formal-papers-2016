# Contraction Principles in $M_s$-metric Spaces (`arXiv:1610.02582v1`)

## Source & Attribution

- **Title**: *Contraction Principles in $M_s$-metric Spaces*
- **Author(s)**: N. Mlaiki, N. Souayah, K. Abodayeh, T. Abdeljawad
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1610.02582 (`arXiv:1610.02582v1`); arXiv `math.GM` (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, lemmas, and fixed-point theorems of N. Mlaiki, N. Souayah, K. Abodayeh, and T. Abdeljawad, *Contraction Principles in $M_s$-metric Spaces* (`arXiv:1610.02582v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The cited background carrier of partial $S$-metric spaces (Definition 1, Mlaiki 2014) is formalized in `PaperLib/Topology/SMetricSpace/PartialSMetric.lean` (`SMetric.IsPartialSMetric`), extending `SMetric.IsSMetric` from `PaperLib/Topology/SMetricSpace/Basic.lean` and `Metric.IsPartialMetric` from `PaperLib/Topology/MetricLike/PartialMetric.lean`. All definitions, examples, lemmas, and theorems of `arXiv:1610.02582v1` live inside `namespace Papers.arxiv_1610_02582`.

## Section-to-Module Mapping

| Source Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_1610_02582.*`) |
|:--- |:--- |:--- |
| Section 1, Definition 1 (Partial $S$-metric space) | `PaperLib/Topology/SMetricSpace/PartialSMetric.lean` | `SMetric.IsPartialSMetric`, `SMetric.IsSMetric.isPartialSMetric`, `SMetric.fromPartialMetricMax`, `Metric.IsPartialMetric.isPartialSMetric_fromPartialMetricMax` |
| Section 1, Notation (`main.tex:91–95`) | `Papers/arxiv_1610_02582/MsMetric.lean` | `msMin`, `msMax`, `msOffset` |
| Section 1, Definition 2 (`main.tex:99–113`) | `Papers/arxiv_1610_02582/MsMetric.lean` | `IsMsMetric`, `IsMsMetric.offset_triangle_two`, `IsMsMetric.offset_triangle_four`, `IsMsMetric.restrict`, `IsMsMetric.const_mul`, `isMsMetric_of_isSMetric`, `isMsMetric_fromMetricSum`, `isMsMetric_fromMetricMax` |
| Section 1, Example 1.1 (`main.tex:116–125`) | `Papers/arxiv_1610_02582/MsMetric.lean` | `finThreeMsMetric`, `isMsMetric_finThreeMsMetric`, `not_isPartialSMetric_finThreeMsMetric` |
| Section 1, Definition 3 (`main.tex:127–142`) | `Papers/arxiv_1610_02582/MsMetric.lean` | `MsConvergesTo`, `IsMsCauchySeq`, `IsMsComplete`, `msClosedBall`, `msOpenBall`, `msTopology`, `IsMsMetric.msConvergesTo_unique` |
| Section 1, Lemma 1.2 (`main.tex:143–157`) | `Papers/arxiv_1610_02582/MsMetric.lean` | `IsMsMetric.abs_msOffset_sub_le`, `IsMsMetric.tendsto_msOffset_of_convergesTo` |
| Section 2, Theorem 1 (`main.tex:163–286`) | `Papers/arxiv_1610_02582/LinearContractions.lean` | `IsMsContraction`, `IsMsMetric.fixedPt_self_eq_zero_of_contraction`, `IsMsMetric.existsUnique_fixedPt_of_contraction`, `IsMsMetric.existsUnique_isFixedPt_of_contraction`, `exists_nontrivial_msContraction_fixedPt` |
| Section 2, Theorem 2 (`main.tex:290–392`) | `Papers/arxiv_1610_02582/LinearContractions.lean` | `IsMsKannanContraction`, `IsMsMetric.fixedPt_self_eq_zero_of_kannanContraction`, `IsMsMetric.existsUnique_fixedPt_of_kannanContraction`, `IsMsMetric.existsUnique_isFixedPt_of_kannanContraction`, `exists_nontrivial_msKannanContraction_not_msContraction` |
| Section 2, Theorem 3 (`main.tex:397–465`) | `Papers/arxiv_1610_02582/ControlContractions.lean` | `IsMsControlFun`, `IsMsPhiContraction`, `IsMsControlFun.antitone_and_tendsto_zero_of_le_sub`, `IsMsMetric.existsUnique_fixedPt_of_phiContraction`, `IsMsMetric.existsUnique_fixedPt_and_self_eq_zero_of_phiContraction`, `exists_nontrivial_msPhiContraction_not_msContraction` |
