# Formalization of *Green's formula and variational inequations* (`arXiv:1605.06624v1`)

Lean 4 formalization of Marc Atteia, *Green's formula and variational inequations* (`arXiv:1605.06624v1`, submitted 2016-05-21), covering all formalizable results of Sections 1–3 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The following clarified hypotheses, statement discrepancies, and typographical notes were identified while formalizing Marc Atteia, *Green's formula and variational inequations* (`arXiv:1605.06624v1`, submitted 2016-05-21; compiled source `Green_s_formulas_and_variational_equations.tex`). Section 3 theorem numbers follow the compiled PDF's shared theorem counter: Proposition 1 (p. 4), Lemma 2 (p. 5), Lemma 3 (p. 5), Lemma 4 (p. 5), and Proposition 5 (p. 5). Each item below is addressed in the Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Surjectivity of `γ₀` for injectivity of `^t γ₀` (Section 1, lines 90–92; Section 2, lines 251–253, 341–343)

- **Source statement**: Hypothesis `(***)` (lines 66–70) assumes only that `Γ = range γ₀` is a closed subspace of `T` with `Im j = ker γ₀`, and lines 90–92 state that `^t γ₀ : T' → B₁'` is injective so that `(^t γ₀)⁻¹` is well-defined on `Im(^t γ₀) = ker(^t j)` in Section 2 (lines 251–253, 341–343).
- **Note**: In general, `^t γ₀` is injective if and only if `range γ₀` is dense in `T`; when `range γ₀` is a proper closed subspace of `T`, `^t γ₀` annihilates every nonzero functional vanishing on `range γ₀`.
- **Formalization amendment & counterexample**: `IsTraceTriple.injective_precomp_gamma₀` and `IsTraceTriple.precompGamma₀Equiv` (in `Papers/arxiv_1605_06624/DualScheme.lean`), as well as `IsTraceTriple.greenRemainderL`, `IsTraceTriple.gammaG`, and `IsTraceTriple.gammaGE` (in `Papers/arxiv_1605_06624/GreensFormula.lean`), include `hγ₀ : Function.Surjective γ₀` (equivalently replacing `T` by the closed image `Γ = range γ₀`, since closed + dense range is equivalent to surjectivity). The failure of injectivity when `¬ DenseRange T` is proved in `Papers.arxiv_1605_06624.not_injective_precomp_of_not_denseRange` (`Papers/arxiv_1605_06624/Examples.lean`).

### 2. Positivity constraint `w' ∈ D₁⁺` in Lemma 3 and Proposition 5 (Section 3, lines 491–509, 558–568)

- **Source statement**: Lemma 3 (p. 5, lines 491–500) states that for `u ∈ C₁⁺`, `v' ∈ ρ D₁⁺`, and every `w' ∈ ρ⁻¹(v')`,
  `Sup {⟨v', v⟩₀ : 0 ≤ v ≤ u, v ∈ B₀} ≤ ⟨w', u⟩₁`,
  and Proposition 5 (p. 5, lines 558–565) states
  `⟨ω̄ v', u⟩₁ = Inf {⟨w', u⟩₁ : w' ∈ ρ⁻¹(v')}`.
- **Note**: Without restricting `w'` to the dual positive cone `D₁⁺`, adding `^t γ₀ z'` (`z' ∈ T'`) preserves `ρ(w' + ^t γ₀ z') = ρ w' = v'` while shifting `⟨w', u⟩₁` by `⟨z', γ₀ u⟩`. Whenever `γ₀ u ≠ 0`, `{⟨w', u⟩₁ : ρ w' = v'}` is unbounded below (`inf = -∞`), violating both Lemma 3 and Proposition 5.
- **Formalization amendment & counterexample**: `IsTraceTriple.sSup_dual_le_of_mem_strongDual` (Lemma 3) and `IsTraceTriple.overlineOmega_apply_eq_sSup_eq_sInf` (Proposition 5) in `Papers/arxiv_1605_06624/ConeOrder.lean` restrict `w'` to `w' ∈ ProperCone.strongDual (inducedCone j₁ C)` (`w' ∈ D₁⁺`). The unboundedness below without `w' ∈ D₁⁺` for every trace triple and every `u` with `γ₀ u ≠ 0` is proved in `Papers.arxiv_1605_06624.IsTraceTriple.exists_preimage_apply_lt` (`Papers/arxiv_1605_06624/Examples.lean`).

### 3. Downward approximation from below in Hypothesis `(**)`, Lemma 4, and Proposition 5 (Section 3, lines 394–395, 510–568)

- **Source statement**: Hypothesis `(**)` (lines 394–395) assumes that `B_m` is nested for the induced order alongside density of `j_m C_m⁺` in `C⁺`, and the proof of Lemma 4 (p. 5, lines 532–539) invokes a sequence `v_p ∈ C₀⁺` satisfying `u - j v_p ∈ C₁⁺` (`j v_p ≤ u`) and `‖j₀ v_p - j₁ u‖_L → 0`.
- **Note**: For general closed convex cones `C⁺` in reflexive Banach spaces, density of `j₀ C₀⁺` in `C⁺` and a nested induced order do not automatically imply that every `u ∈ C₁⁺` can be approximated in `L` from below by elements `v_p ∈ C₀⁺` with `j v_p ≤ u`.
- **Formalization amendment**: `Papers/arxiv_1605_06624/ConeOrder.lean` isolates this exact approximation property as `IsTraceTriple.HasDownwardApproximation` for Lemma 4 (`overlineOmega_apply_eq_sSup`) and Proposition 5 (`overlineOmega_apply_eq_sSup_eq_sInf`), and proves in `IsTraceTriple.hasDownwardApproximation_of_isOrderIdeal` that it follows automatically when `L` is a real Banach lattice with `C⁺ = ProperCone.positive ℝ L`, `j₀ '' C₀⁺` is dense in `C⁺`, and lattice truncations `(j₁ u) ⊓ (j₀ v)` lift to `B₀` (as when `j(B₀)` is an order ideal of a vector sublattice `j₁(B₁) ⊆ L`).

### 4. Strong vs. weak-* density of `^t k` and typographical notes (Section 1, lines 163–165, 204–206; Section 2, lines 266–267, 318–321; Section 3, lines 512, 559, 563, 566)

- **Strong vs. weak-* density of `^t k` (Section 2, lines 318–321)**: For an injective continuous linear map `k : L →L[ℝ] E` between general (possibly non-reflexive) Banach spaces, `precomp ℝ k` has weak-* dense range in `StrongDual ℝ L`, whereas norm-dense range holds when `L` is reflexive (`IsTraceTriple.denseRange_precomp_k_of_injective_of_reflexive` in `Papers/arxiv_1605_06624/GreensFormula.lean`).
- **Undefined notation in Remark `(**)` (Section 2, lines 266–267)**: The source writes `(u ∈ B_G) ⇔ χ₁⁻¹ J₁* G u ∈ B_{J₁}` with undefined symbols `χ₁` and `J₁`; Remark `(*)` and the Green's formula (lines 260–274) are formalized directly without those undefined symbols.
- **Minor typographical misprints**: Section 1 Example 1 (lines 163–165) prints `=` in place of `+` before `⟨γ₀ u, γ₀ v⟩_{T', T}` (formalized with `+` in `example1_linear_greens_formula`), Section 1 Example 2 (line 205) prints `γ₁ v = v'(1)` where the boundary evaluation `v(1)` is intended (formalized with `v 1` in `example2_nonlinear_pLaplace_greens_formula`), Section 3 (lines 512, 559, 563) prints `^t j₁ D₁⁺` in place of `^t j₁ D⁺` and `u'` in place of `w'` in the infimum set (formalized with `ProperCone.strongDual C` and `w'`), and the proof of Proposition 5 (line 566) cites "lemmas 2 and 3" where compiled Lemmas 3 and 4 are used.

## Source & Attribution

- **Title**: *Green's formula and variational inequations*
- **Author(s)**: Marc Atteia
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1605.06624 (`arXiv:1605.06624v1`, submitted 2016-05-21); arXiv math.NA / cs.NA (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

All declarations live in `namespace Papers.arxiv_1605_06624` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`StrongDual`, `ContinuousLinearMap.precomp`, `ProperCone`, `ProperCone.comap`, `ProperCone.strongDual`, `ProperCone.positive`, `HasSolidNorm`, `lp`):

- [`Papers/arxiv_1605_06624/DualScheme.lean`](Papers/arxiv_1605_06624/DualScheme.lean): Section 1 reflexive Banach trace triples (`IsTraceTriple`), transpose injections and dense ranges (`injective_precomp_j₀`, `injective_precomp_j₁`, `denseRange_precomp_j₀`, `denseRange_precomp_j₁`), closed-range duality (`range_precomp_gamma₀_eq_ker_precomp_j`), continuous linear equivalence `precompGamma₀Equiv` (amended with surjectivity of `γ₀`), and the linear bijection `overlineOmega` (`overlineOmegaEquiv`, `overlineOmega`).
- [`Papers/arxiv_1605_06624/GreensFormula.lean`](Papers/arxiv_1605_06624/GreensFormula.lean): Section 2 operator domain `domainBG`, linear boundary remainder map `greenRemainderL` (Remark `(*)`), generalized Neumann boundary operator `gammaG`, abstract Green's formula `greens_formula`, uniqueness `eq_gammaG_of_greens_formula`, additivity/homogeneity for linear operators (`gammaG_add`, `gammaG_smul`), and extension through `k : L →L[ℝ] E` (`domainBGE`, `overlineOmegaE`, `gammaGE`, `greens_formula_ext`).
- [`Papers/arxiv_1605_06624/ConeOrder.lean`](Papers/arxiv_1605_06624/ConeOrder.lean): Section 3 induced cones `inducedCone`, polar cone closure (`closure_image_precomp_strongDual`, Proposition 1), bipositivity and order isomorphism of `overlineOmega` (`precomp_mem_strongDual_iff`, `overlineOmega_mem_strongDual_iff`, Lemma 2), primal order-interval bound (`sSup_dual_le_of_mem_strongDual`, amended Lemma 3), supremum and minimax representations (`overlineOmega_apply_eq_sSup`, amended Lemma 4; `overlineOmega_apply_eq_sSup_eq_sInf`, amended Proposition 5), and Banach-lattice order-ideal derivation of downward approximation (`hasDownwardApproximation_of_isOrderIdeal`).
- [`Papers/arxiv_1605_06624/Examples.lean`](Papers/arxiv_1605_06624/Examples.lean): Section 1 1D linear and nonlinear `p`-Laplacian integration-by-parts identities (`example1_linear_greens_formula`, `example2_nonlinear_pLaplace_greens_formula`), an explicit non-degenerate infinite-dimensional Hilbert/Banach trace triple witness (`weightedL2TraceTriple`, `weightedL2_greens_formula_and_cone_witness`), and compiling counterexamples illustrating the necessity of the hypotheses documented in `## Formalization Notes`.
