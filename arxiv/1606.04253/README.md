# Formalization of *On degeneration of tensors and algebras* (`arXiv:1606.04253v1`)

Lean 4 formalization of Markus Bläser and Vladimir Lysikov, *"On degeneration of tensors and algebras"* (`arXiv:1606.04253v1`, `20-blaeser-lysikov.tex`).

## Source & Attribution

- **Title**: *On degeneration of tensors and algebras*
- **Author(s)**: Markus Bläser, Vladimir Lysikov
- **Copyright**: `\Copyright{Markus Bl\"aser and Vladimir Lysikov}` (`© 2016 Markus Bläser and Vladimir Lysikov`)
- **Source**: https://arxiv.org/abs/1606.04253 (`arXiv:1606.04253v1`); DOI: https://doi.org/10.4230/LIPIcs.MFCS.2016.19; 41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016), LIPIcs vol. 58, pp. 19:1–19:11, 2016
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this README (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and example in `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`) is formalized inside `namespace Papers.arxiv_1606_04253` and proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Four minor statement discrepancies in `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`)—two typographic tensor/bilinear-map misprints in Section 3.4 and the omitted mode-1 conciseness hypothesis in Section 4 (Theorem 4.1 and Corollary 4.2)—are accompanied by explicit counterexample theorems, sharp repairs, and unconditional rank-adjusted statements documented in [Formalization Notes](#formalization-notes). All downstream results in the paper hold unconditionally once stated on the repaired Coppersmith–Winograd tensor and with mode-1 conciseness (which holds automatically in Section 4.1 because `minBilinSliceRank (easyCwBilin k q) ≥ 2`). Joint non-vacuity of the lower-bound hypotheses and evaluation on `AlgebraicClosure ℚ` are verified in `Papers.arxiv_1606_04253.easyCw_nonvacuity_witness`.

## Module Structure

- `Papers/arxiv_1606_04253/CurveSelection.lean` — Regularity and evaluation at `ε = 0` on `RatFunc k`, base extension `EpsSpace k V = RatFunc k ⊗[k] V`, operator limits `IsOpLimitAtZero`, invertibility of `id + O(ε)` maps, and rational curve selection over algebraically closed fields.
- `Papers/arxiv_1606_04253/TensorBasics.lean` — Basis-free Zariski closure (`vecZariskiClosure`), three-way tensors `Tensor3`, bilinear-map correspondence `bilinEquivTensor`, algebraic structure tensors `algTensor` and `piAlgTensor`, restriction/equivalence, flattenings, conciseness, polyadic rank, border rank, minimal border rank, and equality of rank and border rank when a mode has dimension `≤ 1`.
- `Papers/arxiv_1606_04253/Degeneration.lean` — Strassen's tensor degeneration (`IsDegeneration`), orbit-closure (Lemma 2.1) and `k(ε)` degeneration-operator characterizations (Lemma 2.2), algebraic degeneration (`IsAlgDegeneration`), smoothable algebras (`IsSmoothableAlgebra`, Definition 2.3), and algebraic specialization (Lemma 2.4).
- `Papers/arxiv_1606_04253/AssociativeAlgebras.lean` — Isotropy groups (`isotropyGroup`, `epsIsotropyGroup`), perturbation group (`epsPerturbGroup`), group actions (Lemma 3.1), sandwiching, equivalence of tensor and algebraic degeneration onto associative unital algebras (Theorem 3.2), minimal border rank characterization for unital maps (Corollary 3.3), and binding tensors (Definition 3.4, Lemma 3.5, Corollary 3.6).
- `Papers/arxiv_1606_04253/CoppersmithWinograd.lean` — Coppersmith–Winograd tensor `cwTensor`, approximate decomposition `cwApproxTensor` (Eq. (2)), unital bilinear map `cwUnitalBilin`, binding property, minimal border rank `q + 2`, and literal-print definitions `cwTensorLit` / `cwBilinLit`.
- `Papers/arxiv_1606_04253/CoppersmithWinogradAlgebra.lean` — Coppersmith–Winograd algebra `CWAlg k q`, basis `{1, x_1, ..., x_q, x_1^2}`, Example 3.7 (`cwTensor ∼ algTensor k (CWAlg k q)` and `q = 0` case `k[X]/(X^2)`), and `0-sorry` refutations of the literal printed variants `cwTensorLit` and `cwBilinLit`.
- `Papers/arxiv_1606_04253/CoppersmithWinogradDegeneration.lean` — Explicit degeneration matrices `cwMat₁`, `cwMat₂` (Eq. (3)), simplifying map `cwSimplifyingMat`, inverse `cwInvMat₂`, smoothability of `CWAlg k q`, and evaluation-interpolation equivalence `cwEvalEquivAlg`.
- `Papers/arxiv_1606_04253/Substitution.lean` — Mode-1 linear map `tensorToLin₁`, subspace restriction `restrictLeft`, Grassmannian specialization over `RatFunc k`, substitution theorem (Theorem 4.1), slice-rank corollary (Corollary 4.2), and counterexamples without mode-1 conciseness.
- `Papers/arxiv_1606_04253/TensorPowers.lean` — Tensor products (`tensorProdBilin`, `tensorProdTensor3`) and iterated tensor powers (`tensorPowBilin`, `tensorPowTensor3`) with compatibility with `bilinEquivTensor`, equivalence, and `minBilinSliceRank`.
- `Papers/arxiv_1606_04253/EasyCoppersmithWinograd.lean` — Easy Coppersmith–Winograd tensor `easyCwTensor`, restriction bound `≤ q + 2`, radical `cwRadIdeal` and equivalent bilinear map `easyCwBilin`, Lemma 4.3 (`2 m(ψ) ≤ m(φ_cw ⊗ ψ)` for `2 ≤ q`), Corollary 4.4 (`(q + 1)^n + 2^n - 1 ≤ R̲(T_cw^{⊗ n})`), exact border rank `R̲(T_cw) = q + 2`, and `easyCw_nonvacuity_witness`.

## Correspondence with Source Statements

| Source (`20-blaeser-lysikov.tex`, `arXiv:1606.04253v1`) | Lean declarations (`Papers.arxiv_1606_04253`) | Notes |
| :--- | :--- | :--- |
| §1 (Eq. (1)) & §2.1 (L98–124): rank, border rank, restriction, equivalence, conciseness, matrix case | `Tensor3`, `bilinEquivTensor`, `IsRestriction`, `IsEquivalent`, `IsConcise`, `tensorRank`, `borderRank`, `HasMinimalBorderRank`, `borderRank_eq_tensorRank_of_finrank_left_le_one` | `TensorBasics.lean` |
| §2.2, Lemma 2.1 (Strassen, orbit closure, L138–140) | `isDegeneration_iff_exists_isEquivalent_mem_orbitClosure` | `Degeneration.lean` |
| §2.2, Lemma 2.2 (Strassen, L151–155) & approx. decomp. (L160–163) | `isDegeneration_iff_exists_isDegenerationOp`, `isDegeneration_iff_exists_epsRestriction`, `borderRank_le_iff_exists_approxPolyadicDecomp` | `Degeneration.lean` |
| §2.3, Definition 2.3 (smoothable algebra, L182–184) & assoc./comm. closure (L179–186) | `IsSmoothableBilin`, `IsSmoothableAlgebra`, `IsAlgDegeneration.isAssocBilin`, `IsAlgDegeneration.isCommBilin`, `IsSmoothableAlgebra.mul_comm` | `Degeneration.lean` |
| §2.3, Lemma 2.4 (L197–208) | `isAlgDegeneration_of_exists_epsEquiv`, `isAlgDegeneration_of_exists_epsLinearEquiv`, `isAlgDegeneration_of_isDegenerationOp_epsTranspose_symm` | `Degeneration.lean` |
| §3.1, Lemma 3.1 (group actions on `D(T' ⊴ T)`, L234–239) & sandwiching (L241–246) | `IsDegenerationOp.act_isotropyGroup`, `IsDegenerationOp.act_epsPerturbGroup`, `IsDegenerationOp.act_epsIsotropyGroup`, `sandwichIsotropy`, `epsSandwichIsotropy` | `AssociativeAlgebras.lean` |
| §3.2, Theorem 3.2 (L249–280) & isomorphism remark (L282) | `isDegeneration_algTensor_iff_isAlgDegeneration`, `isDegeneration_algTensor_iff_isAlgDegeneration_of_finrank_eq`, `isNonAssocIso_of_isEquivalent_algTensor` | `AssociativeAlgebras.lean` |
| §3.3, Corollary 3.3 (unital map of minimal border rank, L288–293) | `hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin`, `hasMinimalBorderRank_bilinEquivTensor_iff_exists_smoothableAlgebra` | `AssociativeAlgebras.lean` |
| §3.3, Definition 3.4 (binding tensor, L309–312) | `IsBindingOfFormat`, `IsBinding` | `AssociativeAlgebras.lean` |
| §3.3, Lemma 3.5 (L319–332) | `IsBinding.exists_isEquivalent_unitalBilin` | `AssociativeAlgebras.lean` |
| §3.3, Corollary 3.6 (L334–337) | `IsBinding.hasMinimalBorderRank_iff_exists_smoothableBilin`, `IsBinding.hasMinimalBorderRank_iff_exists_smoothableAlgebra` | `AssociativeAlgebras.lean` |
| §3.4, `T_CW`, Eq. (2), `\varphi_{CW}`, Example 3.7 (L344–400) | `cwTensor`, `hasTensorLimitAtZero_cwApproxTensor`, `cwUnitalBilin`, `isBinding_cwTensor`, `borderRank_cwTensor_eq`, `CWAlg`, `isEquivalent_cwTensor_algTensor_cwAlg`, `isEquivalent_cwTensor_zero_algTensor` | Literal misprints repaired; see [Formalization Notes](#formalization-notes) |
| §3.4, `M_1(ε)`, `M_2(ε)` (Eq. (3)), evaluation-interpolation (L402–446) | `cwMat₁`, `cwMat₂`, `cwSimplifyingMat`, `cwInvMat₂`, `isSmoothableAlgebra_cwAlg`, `cwEvalPt`, `cwEvalMatAlg`, `cwEvalEquivAlg`, `isAlgDegeneration_of_cwEvalEquivAlg` | `CoppersmithWinogradDegeneration.lean` |
| §4, Theorem 4.1 (substitution method, L453–476) | `borderRank_ge_sub_add_sInf_restrictLeft`, `IsConcise.borderRank_ge_sub_add_sInf_restrictLeft`, `borderRank_ge_finrank_range_sub_add_sInf_restrictLeft` | Repaired with `IsConciseLeft` or `rk(T)`; see [Formalization Notes](#formalization-notes) |
| §4, Corollary 4.2 (L481–484) | `borderRank_ge_sub_one_add_minSliceRank`, `borderRank_ge_sub_one_add_minSliceRank_of_pos`, `borderRank_ge_finrank_range_sub_one_add_minSliceRank` | Repaired with `IsConciseLeft` or `rk(T)`; see [Formalization Notes](#formalization-notes) |
| §4.1, Lemma 4.3 (slice-rank amplification, L502–520) | `two_mul_minBilinSliceRank_le_tensorProdBilin_easyCwBilin` | `EasyCoppersmithWinograd.lean` |
| §4.1, Corollary 4.4 (lower bound on `T_cw^{⊗ n}`, L522–527) & `R̲(T_cw) = q + 2` (L497–498) | `borderRank_easyCwTensorPow_ge`, `minBilinSliceRank_tensorPowBilin_easyCwBilin`, `minSliceRank_tensorPowTensor3_easyCwTensor`, `borderRank_easyCwTensor_eq` | `EasyCoppersmithWinograd.lean` |

## Formalization Notes

All citations refer to the compiled source `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`). All counterexample theorems and repaired statements below are formalized inside `namespace Papers.arxiv_1606_04253` with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Printed `T_CW` formula (`20-blaeser-lysikov.tex:354`)

- **Compiled statement**: In Section 3.4 (`20-blaeser-lysikov.tex:348–356`, `arXiv:1606.04253v1`), the display for the Coppersmith–Winograd tensor prints the final summand on line 354 as $e^{[2]} \otimes e^{[2]} \otimes e^{[0]}$ instead of $e^{[2]} \otimes e^{[0]} \otimes e^{[0]}$.
- **Counterexamples formalized**: Let `cwTensorLit k q` denote the literal printed formula (`Papers/arxiv_1606_04253/CoppersmithWinograd.lean`). In `Papers/arxiv_1606_04253/CoppersmithWinogradAlgebra.lean`, we prove:
  - `not_hasTensorLimitAtZero_cwApproxTensor_cwTensorLit`: the approximate decomposition `cwApproxTensor k q` (Eq. (2), lines 366–379) does not converge to `cwTensorLit k q`.
  - `tensor2Rank_flatten₂_cwTensorLit_lt`: the mode-2 slice at $\alpha^{[0]}$ (`cwDual₀ k q`) has rank strictly less than $q + 2$ (contrary to line 382).
  - `not_isEquivalent_cwTensorLit_algTensor` (for $q \ge 1$) and `not_isEquivalent_cwTensorLit_zero_cwTensor` (for $q = 0$, where `cwTensorLit k 0` is equivalent to $k^2$, whereas `cwTensor k 0` is equivalent to $k[X]/(X^2)$): `cwTensorLit k q` is not equivalent to the structure tensor of `CWAlg k q` or of any associative unital algebra when $q \ge 1$.
- **Repair formalized**: Using $e^{[2]} \otimes e^{[0]} \otimes e^{[0]}$ in `cwTensor k q` restores exact agreement with `cwApproxTensor k q` (`hasTensorLimitAtZero_cwApproxTensor`), the full-rank slices at $\alpha^{[0]}$ (`isBinding_cwTensor`), equivalence to `CWAlg k q` (`isEquivalent_cwTensor_algTensor_cwAlg`, `isEquivalent_cwTensor_zero_algTensor`), and minimal border rank $q + 2$ (`borderRank_cwTensor_eq`).

### 2. Printed bilinear map `\varphi_{CW}` (`20-blaeser-lysikov.tex:389–390`)

- **Compiled statement**: In Section 3.4 (`20-blaeser-lysikov.tex:385–393`, `arXiv:1606.04253v1`), the bilinear map obtained from `T_CW` via Lemma 3.5 prints the last term on lines 389–390 as $\alpha^{[0]} \otimes \alpha^{[0]} \otimes e^{[0]}$ instead of $\alpha^{[0]} \otimes \alpha^{[2]} \otimes e^{[0]}$.
- **Counterexamples formalized**: Defining `cwBilinLit k q` from the literal printed formula (`Papers/arxiv_1606_04253/CoppersmithWinograd.lean`), we prove in `Papers/arxiv_1606_04253/CoppersmithWinogradAlgebra.lean`:
  - `cwBilinLit_apply_e0_e2`: `cwBilinLit k q (cwVec₀ k q) (cwVec₂ k q) = 0`, contradicting unitality of $e^{[2]}$ claimed on line 393.
  - `not_isUnitalBilin_cwBilinLit`: `cwBilinLit k q` has no two-sided identity element at all.
- **Repair formalized**: Replacing the final term by $\alpha^{[0]} \otimes \alpha^{[2]} \otimes e^{[0]}$ (`cwUnitalBilin k q`) matches `unitalBilinOfFullRankSlices` applied to `cwTensor k q` (`unitalBilinOfFullRankSlices_cwTensor_eq`), is unital with identity $e^{[2]}$ (`isUnitalBilinWith_cwUnitalBilin`), and is isomorphic to multiplication in `CWAlg k q` (`isNonAssocIso_cwUnitalBilin_cwAlg`).

### 3. Mode-1 conciseness in Theorem 4.1 (`20-blaeser-lysikov.tex:453–456`)

- **Compiled statement**: In Section 4 (`20-blaeser-lysikov.tex:453–456`, `arXiv:1606.04253v1`), the substitution inequality states $\underline{R}(T) \ge n - d + \min\{\underline{R}(T|_{U'}) \mid U' \subset U,\, \dim U' = d\}$ for any tensor $T \in U^* \otimes V \otimes W$ with $\dim U = n$, without requiring mode-1 conciseness ($T \colon U \to V \otimes W$ injective) or $d \le \operatorname{rk}(T \colon U \to V \otimes W)$.
- **Reason for discrepancy**: On line 459 of `20-blaeser-lysikov.tex`, the proof reduces to the case where $T$ is concise by passing to a smaller subspace; when $\ker(T \colon U \to V \otimes W) \neq 0$, this reduction replaces $n = \dim U$ by $\operatorname{rk}(T \colon U \to V \otimes W) < n$.
- **Counterexample formalized**: `Papers.arxiv_1606_04253.counterexample_thm4_1_not_conciseLeft` (`Papers/arxiv_1606_04253/Substitution.lean`) exhibits over any field $k$ (including algebraically closed fields) the nonzero rank-1 tensor $T = e_0^* \otimes e_0 \otimes e_0 \in (k^3)^* \otimes k^2 \otimes k^2$ ($\dim U = 3$, $d = 1$), for which $\underline{R}(T) = 1 < 2 = \dim U - 1 + \min_{\dim U' = 1} \underline{R}(T|_{U'})$.
- **Repairs formalized** (`Papers/arxiv_1606_04253/Substitution.lean`):
  - `borderRank_ge_sub_add_sInf_restrictLeft`: proves the stated inequality under mode-1 conciseness (`IsConciseLeft T`, with `IsConcise.borderRank_ge_sub_add_sInf_restrictLeft` as an immediate corollary).
  - `borderRank_ge_finrank_range_sub_add_sInf_restrictLeft`: proves the unconditional sharp inequality $\operatorname{rk}(T \colon U \to V \otimes W) - d + \min_{\dim U' = d} \underline{R}(T|_{U'}) \le \underline{R}(T)$ for every tensor $T$ (valid for all $d \le \operatorname{rk}(T \colon U \to V \otimes W)$).

### 4. Mode-1 conciseness in Corollary 4.2 (`20-blaeser-lysikov.tex:481–484`)

- **Compiled statement**: Corollary 4.2 (`20-blaeser-lysikov.tex:481–484`, `arXiv:1606.04253v1`) states $\underline{R}(T) \ge n - 1 + m(T)$ where $m(T) = \min_{u \in U \setminus \{0\}} \operatorname{rk}(Tu)$ and $n = \dim U$.
- **Counterexample formalized**: `Papers.arxiv_1606_04253.counterexample_cor4_2_not_conciseLeft` (`Papers/arxiv_1606_04253/Substitution.lean`) shows on the same nonzero rank-1 tensor in $(k^3)^* \otimes k^2 \otimes k^2$ that $\underline{R}(T) = 1 < 2 = \dim U - 1 + m(T)$.
- **Repairs formalized** (`Papers/arxiv_1606_04253/Substitution.lean`):
  - `borderRank_ge_sub_one_add_minSliceRank`: proves $\dim U - 1 + m(T) \le \underline{R}(T)$ under `IsConciseLeft T` and `1 ≤ dim U`.
  - `borderRank_ge_sub_one_add_minSliceRank_of_pos`: observes that if `Nontrivial U` and $1 \le m(T)$ (as holds for all Coppersmith–Winograd powers in Section 4.1), then `IsConciseLeft T` holds automatically and $\dim U - 1 + m(T) \le \underline{R}(T)$ applies without extra assumptions.
  - `borderRank_ge_finrank_range_sub_one_add_minSliceRank`: proves the unconditional rank-adjusted inequality $\operatorname{rk}(T \colon U \to V \otimes W) - 1 + m(T) \le \underline{R}(T)$.
