# The Giry Monad is not Strong for the Canonical Symmetric Monoidal Closed Structure on $\mathbf{Meas}$

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Tetsuya Sato's paper proving that neither the probability Giry monad $\mathcal{G}$ nor its subprobabilistic variant $\mathcal{G}_{\mathrm{sub}}$ admits a tensorial strength with respect to the canonical symmetric monoidal closed structure $(\otimes, 1, \multimap)$ on the category $\mathbf{Meas}$ of measurable spaces and measurable functions.

## Source & Attribution

- **Title**: *The Giry Monad is not Strong for the Canonical Symmetric Monoidal Closed Structure on Meas*
- **Author(s)**: Tetsuya Sato
- **Copyright**: Copyright © 2016 Tetsuya Sato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.05939v1 (`arXiv:1612.05939v1`); DOI: https://doi.org/10.1016/j.jpaa.2017.11.004; Journal of Pure and Applied Algebra Volume 222, Issue 10, October 2018, Pages 2888-2896
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas (Lemmas 1–3), theorems (Theorems 1–2), counterexamples, and concluding remarks in Sections 1–5 of `arXiv:1612.05939v1` (`all.tex`), including the subprobabilistic Giry monad variant $\mathcal{G}_{\mathrm{sub}}$ for the main non-strength theorem (Theorem 1).
- **Namespace**: Every type, definition, theorem, lemma, and scoped instance in `Papers/arxiv_1612_05939/` is isolated inside `namespace Papers.arxiv_1612_05939`.

## Axioms

All theorems are proved under standard Lean axioms only (no `sorry`, no custom axioms):
- `propext`
- `Classical.choice`
- `Quot.sound`

## Module Overview

| Module | Paper Section | Summary |
|:--- |:--- |:--- |
| [`GiryMonad.lean`](Papers/arxiv_1612_05939/GiryMonad.lean) | Sections 1.1–1.2 | Cartesian monoidal structure on `MeasCat`, indicator and Borel/Lebesgue measure lemmas on $\mathbb{R}$, the probability Giry monad $\mathcal{G}$ (`giryProbMonad`) and subprobability Giry monad $\mathcal{G}_{\mathrm{sub}}$ (`girySubprobMonad`), the Kleisli lifting integral formula, and the commutative cartesian tensorial strength on $\mathcal{G}$. |
| [`SymmetricMonoidalClosed.lean`](Papers/arxiv_1612_05939/SymmetricMonoidalClosed.lean) | Section 2 (Lemma 1) | Constant graph maps $\Gamma_x, \Gamma_y$, separately measurable tensor product $\Sigma_{X \otimes Y}$, internal Hom $\Sigma_{X \multimap Y}$, currying natural isomorphism $\mathbf{Meas}(X \otimes Y, Z) \simeq \mathbf{Meas}(X, Y \multimap Z)$ (Lemma 1), scoped canonical `MonoidalCategory`, `SymmetricCategory`, and `MonoidalClosed` instances on `MeasCat`, strict monoidality of `forget MeasCat`, and the normal-form $\sigma$-algebra sandwich $\Sigma_{X \times Y} \le \Sigma_{X \dot{\otimes} Y} \le \Sigma_{X \otimes Y}$. |
| [`StrengthUniqueness.lean`](Papers/arxiv_1612_05939/StrengthUniqueness.lean) | Section 3 (Lemma 2) | Uniqueness of tensorial strength for monads on monoidal categories whose unit is a separator with point decomposition (`leftStrength_unique`, Lemma 2), verification on well-pointed cartesian categories and `(MeasCat, ⊗, 1)`, and uniqueness of the candidate strength $\mathrm{st}^{\mathcal{G}}_{X,Y}(x, \mu) = \mu(\Gamma_x^{-1}(-))$ for $\mathcal{G}$ and $\mathcal{G}_{\mathrm{sub}}$. |
| [`NonStrength.lean`](Papers/arxiv_1612_05939/NonStrength.lean) | Sections 4–5 (Theorem 1, Lemma 3, Theorem 2) | Countably-supported function-space $\sigma$-algebra $\Omega_{X,Y} \ge \Sigma_{X \multimap Y}$ (Lemma 3), non-measurability of $f \mapsto \mathcal{G}f$ on $\mathbb{R} \multimap \mathbb{R}$ for every Borel probability measure $\mu \ll m$ (Theorem 2, instantiated on the uniform measure on $[0, 1)$), main non-strength theorems for $\mathcal{G}$ and $\mathcal{G}_{\mathrm{sub}}$ in arbitrary universe `u` (Theorem 1), and Section 5 remarks on naturality into $\mathcal{G}(X \times Y)$ and the strict intermediate $\sigma$-algebra sandwich (`strict_intermediate_tensor_sandwich_of_giry_strong`, taking `Prod.instMeasurableSpace ≠ m` explicitly). |

## Formalization Notes

- **Lemma 3 (Section 4.1.1):** `homMeasurableSpace_le_countableEvalMeasurableSpace` requires only `[Infinite X]`, strictly generalizing the paper's hypothesis that both underlying sets $|X|$ and $|Y|$ are infinite (the codomain assumption on $Y$ is unused in the proof).
- **Section 1.2 & Section 5 remarks:** The commutative cartesian tensorial strength (`giryProbCartesianRightStrength`, `giryProbCartesianLeftStrength`, `isCommutative_giryProbCartesianRightStrength`) is formalized for $\mathcal{G}$ rather than separately for $\mathcal{G}_{\mathrm{sub}}$, whereas the main non-strength theorem (Theorem 1) is formalized for both $\mathcal{G}$ and $\mathcal{G}_{\mathrm{sub}}$. In Section 5, `strict_intermediate_tensor_of_giry_strong` establishes the strict upper bound `m < separatelyMeasurableSpace` unconditionally for normal-form monoidal structures making $\mathcal{G}$ strong, and `strict_intermediate_tensor_sandwich_of_giry_strong` takes `Prod.instMeasurableSpace ≠ m` explicitly (Aumann's 1961 theorem that $\mathbf{Meas}$ is not cartesian closed is cited rather than formalized).
