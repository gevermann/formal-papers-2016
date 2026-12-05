module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_04711.Defs
public import Papers.arxiv_1610_04711.MaxMinAllocation
public import Papers.arxiv_1610_04711.WeightedExpansion
public import Papers.arxiv_1610_04711.ReduciblePair
public import Papers.arxiv_1610_04711.LPKernel
public import Papers.arxiv_1610_04711.KhachiyanFoundations
public import Papers.arxiv_1610_04711.KhachiyanEllipsoid
public import Papers.arxiv_1610_04711.KhachiyanOptimize
public import Papers.arxiv_1610_04711.KhachiyanPolyTime
public import Papers.arxiv_1610_04711.GraphPolyTime
public import Papers.arxiv_1610_04711.QExpansionPolyTime
public import Papers.arxiv_1610_04711.ExpansionPolyTime
public import Papers.arxiv_1610_04711.COCLPPolyTime
public import Papers.arxiv_1610_04711.KernelAlgorithm
public import Papers.arxiv_1610_04711.MatchingAlgPolyTime
public import Papers.arxiv_1610_04711.MaxMinAcyclicAlg
public import Papers.arxiv_1610_04711.MaxMinRoundingAlg
public import Papers.arxiv_1610_04711.MaxMinPolyTime

/-!
# A $2\ell k$ Kernel for $\ell$-Component Order Connectivity (`arXiv:1610.04711`)

Formalization of Mithilesh Kumar and Daniel Lokshtanov,
*A $2\ell k$ Kernel for $\ell$-Component Order Connectivity* (`arXiv:1610.04711`).

This root barrel module re-exports the mathematical definitions and theorems (Lemmas 1–16 and
Theorem 1), the self-contained polynomial-time Khachiyan ellipsoid LP solver, and the native
multi-tape Turing machine polynomial-time kernelization algorithm (`cocKernel`,
`isKernelization_cocKernel`, `COCProblem_hasPolyKernel`) together with polynomial-time executable
algorithms for every algorithmic lemma in the paper, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1610_04711

end Papers.arxiv_1610_04711
