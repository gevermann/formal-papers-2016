# Formalization of `arXiv:1601.01292`

Lean 4 formalization of Ali Ebadian and Saeed Hashemi Sababe, *Relative Reproducing Kernels in
Vector-Valued Hilbert and Banach Spaces* (`arXiv:1601.01292v1`, 2016).

## Scope & Verification Summary

All definitions, theorems, non-vacuity witnesses, and formal refutations in this directory are
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Sound definitions and theorems formalized in full**: Section 1 background (vector-valued RKHS
  on Mathlib's `RKHS`, scalar RRKHS, Lumer–Giles semi-inner products and duality mapping, Banach
  spaces of vector-valued functions, vector-valued RKBS), Definition 2.1 (vector-valued RRKHS),
  Definition 2.2 (vector-valued RRKBS), Theorem 2.3 (uniqueness and cocycle additivity of
  `M_{x,y}`), Theorem 2.5 (uniqueness in RRKBS, proved in full generality without requiring
  local compactness of `Λ`), and Theorem 2.6 (`H_M ⊆ H_K ⊆ H`, together with the
  orthogonal-complement characterization `H_Mᗮ = {f ∈ H | ∀ x y, f x = f y}`).
- **Refuted statements**: Theorem 2.4 (`main.tex:190-195`) is refuted under both the literal
  eq. (2.3) difference-evaluation reading and the semi-inner-product relative reproducing kernel
  reading; see `## Refuted Key Results` below and `## Formalization Notes` (which also records
  minor typographic and convention notes for Section 1 and Definition 2.1).

## Refuted Key Results

- **Theorem 2.4** (`main.tex:190-195`, `arXiv:1601.01292v1`): refuted by
  `Papers.arxiv_1601_01292.refutation_theorem_2_4_uniqueness` and
  `Papers.arxiv_1601_01292.refutation_theorem_2_4_nonadditivity` (with standing-hypothesis
  non-vacuity `Papers.arxiv_1601_01292.nonvacuity_rrkbs_nonHilbert`; see `## Formalization Notes`).
  Theorem 2.4 claims that the cocycle additivity of Theorem 2.3 also holds in RRKBS while the
  associated function is not necessarily unique. Under both the literal eq. (2.3)
  difference-evaluation reading (`ζ_{x,y}`) and the semi-inner-product relative reproducing
  kernel reading (`M_{x,y}`), uniqueness holds in *every* RRKBS
  (`Papers.arxiv_1601_01292.refutation_theorem_2_4_uniqueness`). For the semi-inner-product
  relative reproducing kernel `M_{x,y}`, cocycle additivity
  `M_{x₁,x₂} + M_{x₂,x₃} = M_{x₁,x₃}` fails on the concrete non-Hilbert complex RRKBS
  `PiLp 4 (fun _ : Fin 2 ↦ ℂ)` embedded into `Fin 3 → ℂ` via `u ↦ ![0, u 0, u 0 + u 1]` over
  the locally compact Hausdorff uniform Banach space `Λ = ℂ`
  (`Papers.arxiv_1601_01292.refutation_theorem_2_4_nonadditivity`), whereas the sharp
  Banach-space cocycle identity holds in the dual space after applying the canonical duality
  mapping (`Papers.arxiv_1601_01292.rrkbs_dualityMap_semiInnerRelativeKernel_add`).
  Downstream results not formalized (depend on refuted Theorem 2.4): None (Theorems 2.5 and
  2.6 do not rely on Theorem 2.4 and are formalized in full).

## Module Map

- `Papers/arxiv_1601_01292.lean`: umbrella export of all paper modules.
- `Papers/arxiv_1601_01292/RRKHS.lean`: Definition 2.1 (`IsRelativeReproducingKernel`,
  `relKerFun`, and general `RelativeRKHS`), scalar specialization (`main.tex:123-126`),
  Theorem 2.3 (`isRelativeReproducingKernel_unique`, `isRelativeReproducingKernel_add`,
  `isRelativeReproducingKernel_add_apply`), Theorem 2.6 (`reproducingSubspace`,
  `relativeReproducingSubspace`, `theorem_2_6`, `theorem_2_6_set`,
  `mem_orthogonal_relativeReproducingSubspace_iff`), and strict-inclusion non-vacuity
  (`nonvacuity_rrkhs_strict_inclusion`).
- `Papers/arxiv_1601_01292/RRKBS.lean`: Section 1 semi-inner-product formalization note
  (`not_exists_nonconj_semiInnerProduct`), Giles' duality-map bijectivity
  (`bijective_dualityMap`, `existsUnique_smoothSemiInnerProduct_rep`), `FunctionBanachSpace`,
  `RKBS`, Definition 2.2 (`RRKBS`, `RRKBS.diffEval`, `RRKBS.IsSemiInnerRelativeKernel`), general
  uniqueness and dual-space additivity (`rrkbs_diffEval_unique`, `rrkbs_diffEval_add`,
  `rrkbs_existsUnique_semiInnerRelativeKernel`, `rrkbs_semiInnerRelativeKernel_unique`,
  `rrkbs_dualityMap_semiInnerRelativeKernel_add`), which generalize Theorem 2.5 without requiring
  local compactness of `Λ`.
- `Papers/arxiv_1601_01292/Counterexample.lean`: concrete non-Hilbert complex `ℓ⁴` RRKBS
  (`nonvacuity_rrkbs_nonHilbert`) and formal refutations of Theorem 2.4
  (`refutation_theorem_2_4_uniqueness`, `refutation_theorem_2_4_nonadditivity`).

## Formalization Notes

Discrepancies and modeling notes identified during Lean 4 formalization of Ali Ebadian and Saeed
Hashemi Sababe, *Relative Reproducing Kernels in Vector-Valued Hilbert and Banach Spaces*
(`arXiv:1601.01292v1`, source file `main.tex`). All counterexamples and disproofs below
are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2.4 (`main.tex:190-195`, `arXiv:1601.01292v1`)

**Source statement.** Theorem 2.4 asserts that Theorem 2.3 (cocycle additivity
`M_{x₁,x₂} + M_{x₂,x₃} = M_{x₁,x₃}`) also holds in any relative reproducing kernel Banach space
(RRKBS), while "the function is not necessarily unique in these spaces."

**Discrepancy.** In Definition 2.2 (`main.tex:171-177`), both the function space `B` and the
codomain `Λ` are required to be *uniform* Banach spaces (uniformly convex and uniformly smooth,
following Zhang–Zhang [5]). Under both mathematically coherent readings of "the function" in
Theorem 2.4, the statement does not hold as stated:

1. **Difference-evaluation reading (`ζ_{x,y}` of eq. (2.3), `main.tex:174`)**:
   Cocycle additivity `ζ_{x₁,x₂} + ζ_{x₂,x₃} = ζ_{x₁,x₃}` holds trivially
   (`Papers.arxiv_1601_01292.rrkbs_diffEval_add`), but `ζ_{x,y}(f) := f(y) - f(x)` is uniquely
   determined on every RRKBS (without any local compactness hypothesis on `Λ`), giving a counterexample to the
   non-uniqueness claim (`Papers.arxiv_1601_01292.rrkbs_diffEval_unique`).
2. **Semi-inner-product relative reproducing kernel reading (`M_{x,y} : Λ → B`)**:
   Because `B` and `Λ` are uniformly convex and uniformly smooth, each admits a unique compatible
   semi-inner product (`NormedSpace.smoothSemiInnerProduct`) and the canonical duality mapping
   `dualityMap : B → StrongDual 𝕜 B` is bijective (`Papers.arxiv_1601_01292.bijective_dualityMap`).
   Consequently:
   - The semi-inner-product relative reproducing kernel `M_{x,y}` satisfying
     `[f(y) - f(x), v]_Λ = [f, M_{x,y}(v)]_B` exists and is **always unique** in every RRKBS
     (`Papers.arxiv_1601_01292.rrkbs_existsUnique_semiInnerRelativeKernel`,
     `Papers.arxiv_1601_01292.refutation_theorem_2_4_uniqueness`), giving a counterexample to the non-uniqueness
     claim.
   - Cocycle additivity `M_{x₁,x₂}(v) + M_{x₂,x₃}(v) = M_{x₁,x₃}(v)` **fails** in general
     non-Hilbert RRKBS because `dualityMap⁻¹` is nonlinear. Specifically, on
     `B = PiLp 4 (fun _ : Fin 2 ↦ ℂ)` embedded into `Fin 3 → ℂ` via `u ↦ ![0, u 0, u 0 + u 1]`
     with `Λ = ℂ` (satisfying all hypotheses of Definition 2.2, and with `Λ` locally compact
     Hausdorff; non-vacuity verified in `Papers.arxiv_1601_01292.nonvacuity_rrkbs_nonHilbert`),
     the unique semi-inner-product relative reproducing kernel satisfies `M 0 1 1 = (1, 0)`,
     `M 1 2 1 = (0, 1)`, and `M 0 2 1 = (√2, √2)`, so `M 0 1 1 + M 1 2 1 ≠ M 0 2 1`
     (`Papers.arxiv_1601_01292.refutation_theorem_2_4_nonadditivity`).
   - **Sharp Banach-space cocycle identity**: additivity holds in the dual space `StrongDual 𝕜 B`
     after applying the duality mapping:
     `dualityMap 𝕜 (M x₁ x₂ v) + dualityMap 𝕜 (M x₂ x₃ v) = dualityMap 𝕜 (M x₁ x₃ v)`
     (`Papers.arxiv_1601_01292.rrkbs_dualityMap_semiInnerRelativeKernel_add`).

**Downstream impact.** Theorems 2.5 and 2.6 do not depend on Theorem 2.4 and are proved in full
(Theorem 2.5's uniqueness conclusion holds for all RRKBS without needing local compactness of `Λ`).

### 2. Section 1, Semi-Inner-Product Homogeneity Axiom (`main.tex:132`, `arXiv:1601.01292v1`)

**Source statement.** Item (3) in the definition of a complex semi-inner product (`main.tex:132`)
prints `(conjugate homogeneity) [f, α g]_V = α [f, g]_V`, omitting the complex conjugation bar on
`α`.

**Discrepancy and repair.** Combined with linearity in the first variable (`main.tex:130`) and norm
compatibility `[f, f]_V = ‖f‖^2` (`main.tex:137`), evaluating at `α = i` for any `f ≠ 0` gives
`[i f, i f]_V = i² [f, f]_V = -‖f‖^2`, contradicting `‖i f‖^2 = ‖f‖^2 > 0`. This inconsistency is
verified in `Papers.arxiv_1601_01292.not_exists_nonconj_semiInnerProduct`. The formalization
uses the standard conjugate-homogeneous definition `[f, α g]_V = conj α * [f, g]_V`
(`NormedSpace.IsSemiInnerProduct` from `PaperLib.Analysis.NormedSpace.LumerGiles`), matching
the label "(conjugate homogeneity)" in `main.tex:132`.

### 3. Definition 2.1 Codomain Space (`main.tex:163-170`, `arXiv:1601.01292v1`)

**Modeling note.** Definition 2.1 introduces the codomain `\mathcal{Y}` as a normed vector space,
while simultaneously requiring the Hilbert-space adjoint `M_{x,y}^* : \mathcal{H} → \mathcal{Y}`
(as in Section 1, eqs. (1.1) and (1.4), which use the inner product on `\mathcal{Y}` and the
adjoint `K_x^* : \mathcal{H}_K → \mathcal{Y}`). Accordingly, the formalization models the
codomain `V` as a Hilbert space (`[InnerProductSpace 𝕜 V] [CompleteSpace V]`), matching
Mathlib's `RKHS 𝕜 H X V`.

## Source & Attribution

- **Title**: *Relative Reproducing Kernels in Vector-Valued Hilbert and Banach Spaces*
- **Author(s)**: Ali Ebadian, Saeed Hashemi Sababe
- **Copyright**: Copyright © 2016 Ali Ebadian, Saeed Hashemi Sababe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1601.01292 (`arXiv:1601.01292v1`); arXiv math.FA (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.
