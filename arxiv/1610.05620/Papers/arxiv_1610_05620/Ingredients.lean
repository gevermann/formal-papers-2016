module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgis Petridis, "Collinear triples and
   quadruples in Cartesian products in $\mathbb{F}_p^2$", arXiv:1610.05620 (v2),
   https://arxiv.org/abs/1610.05620. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_05620.Defs

import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw
import Mathlib.Tactic.Positivity

/-!
# Collinear Triples and Quadruples in Planar Cartesian Products: Incidence Ingredients

This module formalizes the incidence-geometric ingredients and third-moment discrepancy bounds
from Giorgis Petridis, *"Collinear triples and quadruples in Cartesian products in
$\mathbb{F}_p^2$"* (`arXiv:1610.05620v2`), under standard Lean axioms.

It proves the Bourgain–Katz–Tao Cartesian-product incidence second-moment and variance identities
over arbitrary finite fields `F` and prime fields `ZMod p`, derives the straightforward Section 3
third-moment discrepancy estimate, defines the dyadic rich-line shells $L_M$ and establishes their
variance bound, proves the repaired Stevens–de Zeeuw Cartesian-product incidence bounds over
`ZMod p`, and establishes the repaired dyadic shell cardinality, third-moment, and fourth-moment
bounds.

## Main declarations

- **Bourgain–Katz–Tao second-moment and variance identities**:
  `Papers.arxiv_1610_05620.sum_allLines_lineIncidenceCount_sq`,
  `Papers.arxiv_1610_05620.sum_allLines_lineDiscrepancy_sq_eq`,
  `Papers.arxiv_1610_05620.sum_allLines_lineDiscrepancy_sq_le`,
  `Papers.arxiv_1610_05620.sum_allLines_lineIncidenceCount_zmod`,
  `Papers.arxiv_1610_05620.sum_allLines_lineIncidenceCount_sq_zmod`,
  `Papers.arxiv_1610_05620.sum_allLines_lineDiscrepancy_sq_le_zmod`.
- **Section 3 straightforward third-moment discrepancy bound**:
  `Papers.arxiv_1610_05620.lineCubeSum_eq_discrepancy_add`,
  `Papers.arxiv_1610_05620.abs_lineCubeSum_sub_le_card`,
  `Papers.arxiv_1610_05620.abs_lineCubeSum_sub_le`,
  `Papers.arxiv_1610_05620.abs_collinearTripleCount_sub_le`.
- **Dyadic rich-line shells and variance bound**:
  `Papers.arxiv_1610_05620.richLineShell`,
  `Papers.arxiv_1610_05620.richLineShell_def`,
  `Papers.arxiv_1610_05620.mem_richLineShell_iff`,
  `Papers.arxiv_1610_05620.richLineShell_empty`,
  `Papers.arxiv_1610_05620.richLineShell_eq_empty_of_nonpos`,
  `Papers.arxiv_1610_05620.richLineShell_eq_empty_of_card_le`,
  `Papers.arxiv_1610_05620.isAffineLine_of_mem_richLineShell`,
  `Papers.arxiv_1610_05620.two_le_lineIncidenceCount_of_mem_richLineShell`,
  `Papers.arxiv_1610_05620.disjoint_richLineShell_of_two_mul_le`,
  `Papers.arxiv_1610_05620.mul_card_richLineShell_le`,
  `Papers.arxiv_1610_05620.card_richLineShell_le`,
  `Papers.arxiv_1610_05620.card_richLineShell_le_of_nonempty`.
- **Stevens–de Zeeuw Cartesian-product incidence bounds**:
  `Papers.arxiv_1610_05620.pointLineIncidences_sq_le_of_card_le`,
  `Papers.arxiv_1610_05620.pointLineIncidences_sq_le_sqrt_two_of_two_le`,
  `Papers.arxiv_1610_05620.pointLineIncidences_sq_le_sqrt_two_rpow_of_two_le`,
  `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_add_card`,
  `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_of_card_le_pow_five`,
  `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_of_card_le_pow_three`,
  `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_of_two_le`.
- **Repaired dyadic rich-line shell bounds**:
  `Papers.arxiv_1610_05620.exists_const_richLineShell_bounds`.

## Source correspondence

Corresponds to `Col_Tri_v2.tex`, Section 2 (lines 180–256) and
Section 3 (Proposition 6, lines 259–284):
- Theorem 2 (lines 185–193): sanity check (1)
  (`pointLineIncidences_sq_le_of_card_le`), $2$-rich Cauchy–Schwarz sanity check (2)
  (`pointLineIncidences_sq_le_sqrt_two_of_two_le`,
  `pointLineIncidences_sq_le_sqrt_two_rpow_of_two_le`), and repaired Cartesian-product bounds
  (`exists_const_pointLineIncidences_sq_le_add_card`,
  `exists_const_pointLineIncidences_sq_le_of_card_le_pow_five`,
  `exists_const_pointLineIncidences_sq_le_of_card_le_pow_three`,
  `exists_const_pointLineIncidences_sq_le_of_two_le`).
- Lemma 3 (lines 196–205): `sum_allLines_lineIncidenceCount_sq`,
  `sum_allLines_lineDiscrepancy_sq_eq`, `sum_allLines_lineDiscrepancy_sq_le`, and prime-field
  versions.
- Dyadic shell $L_M$ (Eq. (2), lines 210–212) and Lemma 4 (lines 214–225):
  `richLineShell`, `mul_card_richLineShell_le`, `card_richLineShell_le`,
  `card_richLineShell_le_of_nonempty`.
- Lemma 5 (lines 229–255): `exists_const_richLineShell_bounds`.
- Proposition 6 (Section 3, lines 264–283): `lineCubeSum_eq_discrepancy_add`,
  `abs_lineCubeSum_sub_le_card`, `abs_lineCubeSum_sub_le`, and
  `abs_collinearTripleCount_sub_le`.

## Formalization Notes

- **Section 2, Theorem 2 & Sanity Check (2) (`Col_Tri_v2.tex`, lines 185–193)**: omitting both
  the upper range condition $|L| < |A|^3$ and the additive $+ |L|$ term (as well as omitting the
  $2$-rich hypothesis $i(\ell) \ge 2$ in Sanity Check (2) on line 192) allows $1$-rich line
  families with $|L| \gg |A|^5$ to violate $\mathcal{I}(A \times A, L) \le C |L|^{3/4} |A|^{5/4}$
  and $\mathcal{I}(A \times A, L) \le |L|^{1/2} |A|^2$. This module provides the repaired general
  $+ |L|$ bound, the bounded-family bounds (`|L| ≤ C₁ |A|^5` and `|L| ≤ |A|^3`), and the $2$-rich
  bounds across all line-family sizes.
- **Section 2, Lemma 5 (`Col_Tri_v2.tex`, lines 229–255)**: when
  $2 |A|^{3/2} / p^{1/2} \le M < 1$, the dyadic shell $L_M$ can capture $1$-rich tangent lines of
  cardinality $\Omega(p |A|^2) \gg |A|^5$, invalidating the stated bounds without a lower
  threshold on $M$. Including $1 \le M$ guarantees $2 \le i(\ell)$ on $L_M$ and yields the exact
  repaired bounds in `exists_const_richLineShell_bounds`.
- **Section 3, Proposition 6 (`Col_Tri_v2.tex`, lines 264–283)**: because $\sum_\ell i(\ell)^3 =
  T(A) + p |A|^2$, the Section 3 calculation bounds $\sum_\ell i(\ell)^3$ within $p |A|^3$
  (`abs_lineCubeSum_sub_le`), whereas $T(A)$ itself satisfies the bound with an additional
  $+ p |A|^2$ diagonal correction (`abs_collinearTripleCount_sub_le`).
-/

public section

namespace Papers.arxiv_1610_05620

open FiniteFieldIncidence (AffineLine lineFinset)

/-! ### 1. Bourgain–Katz–Tao Second-Moment and Variance Identities -/

section BourgainKatzTao

/-- Bourgain–Katz–Tao second-moment identity over any finite field `F`: summing
`lineIncidenceCount A ℓ ^ 2` over all affine lines in `F × F` equals `|A| ^ 4 + |F| * |A| ^ 2`. -/
theorem sum_allLines_lineIncidenceCount_sq {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 2 = A.card ^ 4 + Fintype.card F * A.card ^ 2 := by
  classical
  rw [allLines_def, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, lineIncidenceCount_toAffineSubspace]
  rw [FiniteFieldIncidence.sum_card_inter_lineFinset_sq (A ×ˢ A), Finset.card_product]
  ring

/-- Exact incidence-variance identity over any finite field `F`: the sum of
`(i_A(ℓ) - |A| ^ 2 / |F|) ^ 2` over all affine lines in `F × F` equals
`|F| * |A| ^ 2 - |A| ^ 4 / |F|`. -/
theorem sum_allLines_lineDiscrepancy_sq_eq {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    ∑ ℓ ∈ allLines F,
        ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 =
      (Fintype.card F : ℝ) * (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ 4 / (Fintype.card F : ℝ) := by
  classical
  have hcard : ((A ×ˢ A).card : ℝ) = (A.card : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, sq]
  rw [allLines_def, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, lineIncidenceCount_toAffineSubspace]
  have heq := FiniteFieldIncidence.sum_lineDiscrepancy_sq_eq (A ×ˢ A)
  rw [hcard, show ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 by ring] at heq
  exact heq

/-- Upper bound on the total line-incidence discrepancy variance over any finite field `F`:
`∑ ℓ ∈ allLines F, (i_A(ℓ) - |A| ^ 2 / |F|) ^ 2 ≤ |F| * |A| ^ 2`. -/
theorem sum_allLines_lineDiscrepancy_sq_le {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    ∑ ℓ ∈ allLines F,
        ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 ≤
      (Fintype.card F : ℝ) * (A.card : ℝ) ^ 2 := by
  rw [sum_allLines_lineDiscrepancy_sq_eq]
  have hnonneg : (0 : ℝ) ≤ (A.card : ℝ) ^ 4 / (Fintype.card F : ℝ) := by positivity
  linarith

/-- Prime-field first-moment identity on `ZMod p`: summing `lineIncidenceCount A ℓ` over all
affine lines in `ZMod p × ZMod p` equals `(p + 1) * |A| ^ 2`. -/
theorem sum_allLines_lineIncidenceCount_zmod {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    ∑ ℓ ∈ allLines (ZMod p), lineIncidenceCount A ℓ = (p + 1) * A.card ^ 2 := by
  simpa [ZMod.card] using sum_allLines_lineIncidenceCount A

/-- Prime-field second-moment identity on `ZMod p`: summing `lineIncidenceCount A ℓ ^ 2` over all
affine lines in `ZMod p × ZMod p` equals `|A| ^ 4 + p * |A| ^ 2`. -/
theorem sum_allLines_lineIncidenceCount_sq_zmod {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    ∑ ℓ ∈ allLines (ZMod p), lineIncidenceCount A ℓ ^ 2 = A.card ^ 4 + p * A.card ^ 2 := by
  simpa [ZMod.card] using sum_allLines_lineIncidenceCount_sq A

/-- Prime-field variance bound on `ZMod p`: the total line-incidence discrepancy variance over
`allLines (ZMod p)` is at most `p * |A| ^ 2`. -/
theorem sum_allLines_lineDiscrepancy_sq_le_zmod {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    ∑ ℓ ∈ allLines (ZMod p),
        ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 ≤
      (p : ℝ) * (A.card : ℝ) ^ 2 := by
  simpa [ZMod.card] using sum_allLines_lineDiscrepancy_sq_le A

end BourgainKatzTao

/-! ### 2. Section 3 Straightforward Third-Moment Discrepancy Bound -/

section ThirdMomentDiscrepancy

/-- Exact algebraic decomposition of the third line-incidence moment `lineCubeSum A` into the
incidence-weighted discrepancy variance and the main expectation terms
`|A| ^ 6 / |F| + 2 * |A| ^ 4 - |A| ^ 6 / |F| ^ 2`. -/
theorem lineCubeSum_eq_discrepancy_add {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    (lineCubeSum A : ℝ) =
      (∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) *
          ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2) +
        (A.card : ℝ) ^ 6 / (Fintype.card F : ℝ) + 2 * (A.card : ℝ) ^ 4 -
        (A.card : ℝ) ^ 6 / (Fintype.card F : ℝ) ^ 2 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum1 :
      ∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) =
        ((Fintype.card F : ℝ) + 1) * (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_allLines_lineIncidenceCount A
  have hsum2 :
      ∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) ^ 2 =
        (A.card : ℝ) ^ 4 + (Fintype.card F : ℝ) * (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_allLines_lineIncidenceCount_sq A
  have hsum3 : (lineCubeSum A : ℝ) = ∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) ^ 3 := by
    rw [lineCubeSum_def]; push_cast; rfl
  have hexp :
      ∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) *
          ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 =
        (∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) ^ 3) -
          2 * ((A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) *
            (∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) ^ 2) +
          ((A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 *
            (∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ)) := by
    calc _ = ∑ ℓ ∈ allLines F, ((lineIncidenceCount A ℓ : ℝ) ^ 3 -
            2 * ((A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) * (lineIncidenceCount A ℓ : ℝ) ^ 2 +
            ((A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 * (lineIncidenceCount A ℓ : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hsum1, hsum2, ← hsum3]
  field_simp [hq]
  ring

/-- Two-sided third-moment deviation bound over any finite field `F`:
`|lineCubeSum A - (|A| ^ 6 / |F| + 2 * |A| ^ 4)| ≤ |F| * |A| ^ 3` for every `A : Finset F`. -/
theorem abs_lineCubeSum_sub_le_card {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    |(lineCubeSum A : ℝ) - ((A.card : ℝ) ^ 6 / (Fintype.card F : ℝ) + 2 * (A.card : ℝ) ^ 4)| ≤
      (Fintype.card F : ℝ) * (A.card : ℝ) ^ 3 := by
  let S : ℝ := ∑ ℓ ∈ allLines F, (lineIncidenceCount A ℓ : ℝ) *
    ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hS_le : S ≤ (Fintype.card F : ℝ) * (A.card : ℝ) ^ 3 := by
    calc S ≤ ∑ ℓ ∈ allLines F, (A.card : ℝ) *
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (lineIncidenceCount_le_card A (mem_allLines_iff.mp hℓ)))
            (sq_nonneg _)
      _ = (A.card : ℝ) * ∑ ℓ ∈ allLines F,
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ (A.card : ℝ) * ((Fintype.card F : ℝ) * (A.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_allLines_lineDiscrepancy_sq_le A) (Nat.cast_nonneg _)
      _ = (Fintype.card F : ℝ) * (A.card : ℝ) ^ 3 := by ring
  have hrem_nonneg : 0 ≤ (A.card : ℝ) ^ 6 / (Fintype.card F : ℝ) ^ 2 := by positivity
  have hrem_le : (A.card : ℝ) ^ 6 / (Fintype.card F : ℝ) ^ 2 ≤
      (Fintype.card F : ℝ) * (A.card : ℝ) ^ 3 := by
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have haq : (A.card : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast Finset.card_le_univ A
    have hpow : (A.card : ℝ) ^ 3 ≤ (Fintype.card F : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) haq 3
    rw [div_le_iff₀ (sq_pos_of_pos hq_pos)]
    calc (A.card : ℝ) ^ 6 = (A.card : ℝ) ^ 3 * (A.card : ℝ) ^ 3 := by ring
      _ ≤ (Fintype.card F : ℝ) ^ 3 * (A.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (Fintype.card F : ℝ) * (A.card : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ 2 := by ring
  have hdiff :
      (lineCubeSum A : ℝ) - ((A.card : ℝ) ^ 6 / (Fintype.card F : ℝ) + 2 * (A.card : ℝ) ^ 4) =
        S - (A.card : ℝ) ^ 6 / (Fintype.card F : ℝ) ^ 2 := by
    rw [lineCubeSum_eq_discrepancy_add]; ring
  rw [hdiff, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Prime-field two-sided third-moment deviation bound on `ZMod p`:
`|lineCubeSum A - (|A| ^ 6 / p + 2 * |A| ^ 4)| ≤ p * |A| ^ 3` for every `A : Finset (ZMod p)`. -/
theorem abs_lineCubeSum_sub_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    |(lineCubeSum A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4)| ≤
      (p : ℝ) * (A.card : ℝ) ^ 3 := by
  simpa [ZMod.card] using abs_lineCubeSum_sub_le_card A

/-- Prime-field two-sided deviation bound for `collinearTripleCount A` accounting for the
`p * |A| ^ 2` diagonal difference between `lineCubeSum A` and `collinearTripleCount A`:
`|T(A) - (|A| ^ 6 / p + 2 * |A| ^ 4)| ≤ p * |A| ^ 3 + p * |A| ^ 2`. -/
theorem abs_collinearTripleCount_sub_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    |(collinearTripleCount A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4)| ≤
      (p : ℝ) * (A.card : ℝ) ^ 3 + (p : ℝ) * (A.card : ℝ) ^ 2 := by
  have hbridge :
      (lineCubeSum A : ℝ) = (collinearTripleCount A : ℝ) + (p : ℝ) * (A.card : ℝ) ^ 2 := by
    exact_mod_cast (by
      simpa [ZMod.card] using lineCubeSum_eq_collinearTripleCount_add A)
  have hsplit :
      (collinearTripleCount A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4) =
        ((lineCubeSum A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4)) -
          (p : ℝ) * (A.card : ℝ) ^ 2 := by
    linarith
  have hnonneg : (0 : ℝ) ≤ (p : ℝ) * (A.card : ℝ) ^ 2 := by positivity
  calc |(collinearTripleCount A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4)|
      = |((lineCubeSum A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4)) -
          (p : ℝ) * (A.card : ℝ) ^ 2| := by rw [hsplit]
    _ ≤ |(lineCubeSum A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4)| +
          |(p : ℝ) * (A.card : ℝ) ^ 2| := abs_sub _ _
    _ = |(lineCubeSum A : ℝ) - ((A.card : ℝ) ^ 6 / (p : ℝ) + 2 * (A.card : ℝ) ^ 4)| +
          (p : ℝ) * (A.card : ℝ) ^ 2 := by rw [abs_of_nonneg hnonneg]
    _ ≤ (p : ℝ) * (A.card : ℝ) ^ 3 + (p : ℝ) * (A.card : ℝ) ^ 2 :=
        add_le_add (abs_lineCubeSum_sub_le A) le_rfl

end ThirdMomentDiscrepancy

/-! ### 3. Dyadic Rich-Line Shells and Variance Rich-Line Bound -/

section RichLineShells

/-- Dyadic rich-line shell `L_M`: the finite set of affine lines `ℓ` in `F × F` satisfying
`M < i_A(ℓ) ≤ 2 * M`. -/
noncomputable def richLineShell {F : Type*} [Field F] [Fintype F] (A : Finset F) (M : ℝ) :
    Finset (AffineSubspace F (F × F)) := by
  classical
  exact (allLines F).filter fun ℓ ↦
    M < (lineIncidenceCount A ℓ : ℝ) ∧ (lineIncidenceCount A ℓ : ℝ) ≤ 2 * M

/-- Definitional expansion of `richLineShell`. -/
theorem richLineShell_def {F : Type*} [Field F] [Fintype F] (A : Finset F) (M : ℝ)
    [DecidablePred fun ℓ : AffineSubspace F (F × F) ↦
      M < (lineIncidenceCount A ℓ : ℝ) ∧ (lineIncidenceCount A ℓ : ℝ) ≤ 2 * M] :
    richLineShell A M = (allLines F).filter fun ℓ ↦
      M < (lineIncidenceCount A ℓ : ℝ) ∧ (lineIncidenceCount A ℓ : ℝ) ≤ 2 * M := by
  unfold richLineShell; ext ℓ; simp

/-- Membership characterization for `richLineShell A M`. -/
@[simp, grind =]
theorem mem_richLineShell_iff {F : Type*} [Field F] [Fintype F] {A : Finset F} {M : ℝ}
    {ℓ : AffineSubspace F (F × F)} :
    ℓ ∈ richLineShell A M ↔
      ℓ.IsAffineLine ∧ M < (lineIncidenceCount A ℓ : ℝ) ∧
        (lineIncidenceCount A ℓ : ℝ) ≤ 2 * M := by
  classical
  rw [richLineShell_def, Finset.mem_filter, mem_allLines_iff]

/-- Every shell `richLineShell A M` is a subset of `allLines F`. -/
theorem richLineShell_subset_allLines {F : Type*} [Field F] [Fintype F] (A : Finset F) (M : ℝ) :
    richLineShell A M ⊆ allLines F := by
  classical
  rw [richLineShell_def]
  exact Finset.filter_subset _ _

/-- The dyadic rich-line shell of the empty set is empty for every parameter `M : ℝ`. -/
@[simp, grind =]
theorem richLineShell_empty {F : Type*} [Field F] [Fintype F] (M : ℝ) :
    richLineShell (∅ : Finset F) M = ∅ := by
  ext ℓ
  simp only [mem_richLineShell_iff, lineIncidenceCount_empty, Nat.cast_zero, Finset.notMem_empty,
    iff_false, not_and]
  intro _ hM0 h02M
  linarith

/-- Whenever `M ≤ 0`, `richLineShell A M` is empty because `0 ≤ lineIncidenceCount A ℓ`. -/
theorem richLineShell_eq_empty_of_nonpos {F : Type*} [Field F] [Fintype F] (A : Finset F)
    {M : ℝ} (hM : M ≤ 0) : richLineShell A M = ∅ := by
  ext ℓ
  simp only [mem_richLineShell_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ _ h2M
  have h0 : (0 : ℝ) ≤ (lineIncidenceCount A ℓ : ℝ) := Nat.cast_nonneg _
  linarith

/-- Whenever `|A| ≤ M`, `richLineShell A M` is empty because `lineIncidenceCount A ℓ ≤ |A|`. -/
theorem richLineShell_eq_empty_of_card_le {F : Type*} [Field F] [Fintype F] (A : Finset F)
    {M : ℝ} (hM : (A.card : ℝ) ≤ M) : richLineShell A M = ∅ := by
  ext ℓ
  simp only [mem_richLineShell_iff, Finset.notMem_empty, iff_false, not_and]
  intro hℓ hlt _
  have hle : (lineIncidenceCount A ℓ : ℝ) ≤ (A.card : ℝ) :=
    Nat.cast_le.mpr (lineIncidenceCount_le_card A hℓ)
  linarith

/-- Every element of `richLineShell A M` is an affine line in `F × F`. -/
theorem isAffineLine_of_mem_richLineShell {F : Type*} [Field F] [Fintype F] {A : Finset F}
    {M : ℝ} {ℓ : AffineSubspace F (F × F)} (hℓ : ℓ ∈ richLineShell A M) : ℓ.IsAffineLine :=
  (mem_richLineShell_iff.mp hℓ).1

/-- When `1 ≤ M`, every line in `richLineShell A M` meets `A ×ˢ A` in at least `2` points. -/
theorem two_le_lineIncidenceCount_of_mem_richLineShell {F : Type*} [Field F] [Fintype F]
    {A : Finset F} {M : ℝ} (hM : 1 ≤ M) {ℓ : AffineSubspace F (F × F)}
    (hℓ : ℓ ∈ richLineShell A M) : 2 ≤ lineIncidenceCount A ℓ := by
  have hlt : (1 : ℝ) < (lineIncidenceCount A ℓ : ℝ) :=
    lt_of_le_of_lt hM (mem_richLineShell_iff.mp hℓ).2.1
  have hnat : 1 < lineIncidenceCount A ℓ := by exact_mod_cast hlt
  omega

/-- Dyadic shells with parameters satisfying `2 * M₁ ≤ M₂` are disjoint. -/
theorem disjoint_richLineShell_of_two_mul_le {F : Type*} [Field F] [Fintype F] (A : Finset F)
    {M₁ M₂ : ℝ} (h : 2 * M₁ ≤ M₂) : Disjoint (richLineShell A M₁) (richLineShell A M₂) := by
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  have hle : (lineIncidenceCount A ℓ : ℝ) ≤ 2 * M₁ := (mem_richLineShell_iff.mp h1).2.2
  have hlt : M₂ < (lineIncidenceCount A ℓ : ℝ) := (mem_richLineShell_iff.mp h2).2.1
  linarith

/-- Division-free Bourgain–Katz–Tao rich-shell variance bound over any finite field `F`: whenever
`2 * |A| ^ 2 / |F| ≤ M`, `M ^ 2 * |richLineShell A M| ≤ 4 * |F| * |A| ^ 2`. -/
theorem mul_card_richLineShell_le {F : Type*} [Field F] [Fintype F] (A : Finset F) {M : ℝ}
    (hM : 2 * (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ≤ M) :
    M ^ 2 * ((richLineShell A M).card : ℝ) ≤ 4 * (Fintype.card F : ℝ) * (A.card : ℝ) ^ 2 := by
  have hM0 : 0 ≤ M := by
    have hnonneg : 0 ≤ 2 * (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by positivity
    exact hnonneg.trans hM
  have hterm : ∀ ℓ ∈ richLineShell A M,
      (M / 2) ^ 2 ≤
        ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 := by
    intro ℓ hℓ
    have hgt : M < (lineIncidenceCount A ℓ : ℝ) := (mem_richLineShell_iff.mp hℓ).2.1
    have havg : (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ≤ M / 2 := by
      rw [mul_div_assoc] at hM
      linarith
    have hhalf :
        M / 2 ≤ (lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
      linarith
    exact pow_le_pow_left₀ (by linarith) hhalf 2
  have hsum :
      (M / 2) ^ 2 * ((richLineShell A M).card : ℝ) ≤ (Fintype.card F : ℝ) * (A.card : ℝ) ^ 2 := by
    calc (M / 2) ^ 2 * ((richLineShell A M).card : ℝ)
        = ∑ _ℓ ∈ richLineShell A M, (M / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ℓ ∈ richLineShell A M,
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ ℓ ∈ allLines F,
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (richLineShell_subset_allLines A M)
            fun _ _ _ ↦ sq_nonneg _
      _ ≤ (Fintype.card F : ℝ) * (A.card : ℝ) ^ 2 := sum_allLines_lineDiscrepancy_sq_le A
  linarith

/-- Prime-field Bourgain–Katz–Tao rich-shell bound on `ZMod p`: for `M > 0` satisfying
`2 * |A| ^ 2 / p ≤ M`, `|richLineShell A M| ≤ 4 * p * |A| ^ 2 / M ^ 2`. -/
theorem card_richLineShell_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {M : ℝ}
    (hM0 : 0 < M) (hM : 2 * (A.card : ℝ) ^ 2 / (p : ℝ) ≤ M) :
    ((richLineShell A M).card : ℝ) ≤ 4 * (p : ℝ) * (A.card : ℝ) ^ 2 / M ^ 2 := by
  have hmul :
      M ^ 2 * ((richLineShell A M).card : ℝ) ≤ 4 * (p : ℝ) * (A.card : ℝ) ^ 2 := by
    simpa [ZMod.card] using mul_card_richLineShell_le A (by simpa [ZMod.card] using hM)
  rw [le_div_iff₀ (sq_pos_of_pos hM0), mul_comm]
  exact hmul

/-- Nonempty prime-field Bourgain–Katz–Tao rich-shell bound on `ZMod p`: when `A.Nonempty` and
`2 * |A| ^ 2 / p ≤ M`, positivity of `M` is automatic and
`|richLineShell A M| ≤ 4 * p * |A| ^ 2 / M ^ 2`. -/
theorem card_richLineShell_le_of_nonempty {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : A.Nonempty) {M : ℝ} (hM : 2 * (A.card : ℝ) ^ 2 / (p : ℝ) ≤ M) :
    ((richLineShell A M).card : ℝ) ≤ 4 * (p : ℝ) * (A.card : ℝ) ^ 2 / M ^ 2 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  exact card_richLineShell_le A hM0 hM

end RichLineShells

/-! ### 4. Stevens–de Zeeuw Cartesian-Product Incidence Bounds -/

section StevensDeZeeuwBounds

/-- Small-family sanity check for Cartesian-product point–line incidences over any field `F`: when
`L.card ≤ A.card`, `I(A × A, L) ≤ |L| * |A| ≤ |L| ^ (3 / 4) * |A| ^ (5 / 4)`. -/
theorem pointLineIncidences_sq_le_of_card_le {F : Type*} [Field F] (A : Finset F)
    (L : Finset (AffineSubspace F (F × F))) (hL : ∀ ℓ ∈ L, ℓ.IsAffineLine)
    (hLA : L.card ≤ A.card) :
    (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤ (L.card : ℝ) * (A.card : ℝ) ∧
      (L.card : ℝ) * (A.card : ℝ) ≤ (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
  have hinc :
      (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤ (L.card : ℝ) * (A.card : ℝ) := by
    have hnat : AffineSubspace.pointLineIncidences (A ×ˢ A) L ≤ L.card * A.card := by
      rw [pointLineIncidences_eq_sum_lineIncidenceCount]
      calc ∑ ℓ ∈ L, lineIncidenceCount A ℓ
          ≤ ∑ _ℓ ∈ L, A.card := Finset.sum_le_sum fun ℓ hℓ ↦ lineIncidenceCount_le_card A (hL ℓ hℓ)
        _ = L.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  refine ⟨hinc, ?_⟩
  rcases Nat.eq_zero_or_pos L.card with hL0 | hLpos
  · simp only [hL0, Nat.cast_zero, zero_mul]; positivity
  · have hLposR : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hLpos
    have hAposR : (0 : ℝ) < (A.card : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hLpos hLA)
    have hLA_R : (L.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hLA
    have hrpow : (L.card : ℝ) ^ (1 / 4 : ℝ) ≤ (A.card : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hLposR.le hLA_R (by norm_num)
    calc (L.card : ℝ) * (A.card : ℝ)
        = ((L.card : ℝ) ^ (3 / 4 : ℝ) * (L.card : ℝ) ^ (1 / 4 : ℝ)) * (A.card : ℝ) := by
          rw [← Real.rpow_add hLposR, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
      _ ≤ ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (1 / 4 : ℝ)) * (A.card : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hAposR.le
          exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hLposR.le _)
      _ = (L.card : ℝ) ^ (3 / 4 : ℝ) *
            ((A.card : ℝ) ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add hAposR, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num]

/-- Two-rich Cauchy–Schwarz point–line incidence bound over any field `F`: when every line in `L`
contains at least `2` points of `A ×ˢ A`, `I(A × A, L) ≤ √2 * |L| ^ (1 / 2) * |A| ^ 2`. -/
theorem pointLineIncidences_sq_le_sqrt_two_of_two_le {F : Type*} [Field F] (A : Finset F)
    (L : Finset (AffineSubspace F (F × F))) (hL : ∀ ℓ ∈ L, ℓ.IsAffineLine)
    (h2 : ∀ ℓ ∈ L, 2 ≤ lineIncidenceCount A ℓ) :
    (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤
      Real.sqrt 2 * (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by
  classical
  let P : Finset (F × F) := A ×ˢ A
  have hpairs : ∑ ℓ ∈ L, lineIncidenceCount A ℓ * (lineIncidenceCount A ℓ - 1) ≤ A.card ^ 4 := by
    have hsigma :
        ∑ ℓ ∈ L, lineIncidenceCount A ℓ * (lineIncidenceCount A ℓ - 1) =
          (L.sigma fun ℓ ↦ (P.filter (· ∈ ℓ)).offDiag).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.offDiag_card, lineIncidenceCount_def, Nat.mul_sub_one]
    rw [hsigma]
    have hcardP : P.offDiag.card ≤ A.card ^ 4 := by
      rw [Finset.offDiag_card, show P.card = A.card ^ 2 by simp [P, Finset.card_product, sq]]
      calc (A.card ^ 2) * (A.card ^ 2) - A.card ^ 2
          ≤ (A.card ^ 2) * (A.card ^ 2) := Nat.sub_le _ _
        _ = A.card ^ 4 := by ring
    refine (Finset.card_le_card_of_injOn (fun z ↦ z.2) ?_ ?_).trans hcardP
    · rintro ⟨ℓ, u, v⟩ hz
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter] at hz ⊢
      exact ⟨hz.2.1.1, hz.2.2.1.1, hz.2.2.2⟩
    · rintro ⟨ℓ₁, u₁, v₁⟩ h₁ ⟨ℓ₂, u₂, v₂⟩ h₂ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter] at h₁ h₂
      have hline : ℓ₁ = ℓ₂ :=
        (hL ℓ₁ h₁.1).eq_of_mem (hL ℓ₂ h₂.1) h₁.2.2.2 h₁.2.1.2 h₁.2.2.1.2 h₂.2.1.2 h₂.2.2.1.2
      subst hline
      rfl
  have hsq_sum : ∑ ℓ ∈ L, lineIncidenceCount A ℓ ^ 2 ≤ 2 * A.card ^ 4 := by
    have hterm :
        ∑ ℓ ∈ L, lineIncidenceCount A ℓ ^ 2 ≤
          2 * ∑ ℓ ∈ L, lineIncidenceCount A ℓ * (lineIncidenceCount A ℓ - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hge := h2 ℓ hℓ
      have hnat : lineIncidenceCount A ℓ ^ 2 ≤
          2 * (lineIncidenceCount A ℓ * (lineIncidenceCount A ℓ - 1)) := by
        zify [show 1 ≤ lineIncidenceCount A ℓ by omega]
        nlinarith
      exact hnat
    exact hterm.trans (Nat.mul_le_mul_left 2 hpairs)
  have hcs :
      (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ^ 2 ≤
        2 * (L.card : ℝ) * (A.card : ℝ) ^ 4 := by
    rw [pointLineIncidences_eq_sum_lineIncidenceCount, Nat.cast_sum]
    have h1 :
        (∑ ℓ ∈ L, (lineIncidenceCount A ℓ : ℝ)) ^ 2 ≤
          (L.card : ℝ) * ∑ ℓ ∈ L, (lineIncidenceCount A ℓ : ℝ) ^ 2 := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq L (fun _ ↦ (1 : ℝ))
          fun ℓ ↦ (lineIncidenceCount A ℓ : ℝ)
    have h2R : ∑ ℓ ∈ L, (lineIncidenceCount A ℓ : ℝ) ^ 2 ≤ 2 * (A.card : ℝ) ^ 4 := by
      exact_mod_cast hsq_sum
    calc (∑ ℓ ∈ L, (lineIncidenceCount A ℓ : ℝ)) ^ 2
        ≤ (L.card : ℝ) * (2 * (A.card : ℝ) ^ 4) :=
          h1.trans (mul_le_mul_of_nonneg_left h2R (Nat.cast_nonneg _))
      _ = 2 * (L.card : ℝ) * (A.card : ℝ) ^ 4 := by ring
  calc (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ)
      = Real.sqrt ((AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt (2 * (L.card : ℝ) * ((A.card : ℝ) ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt
          (by simpa [show ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 by ring] using hcs)
    _ = Real.sqrt 2 * Real.sqrt (L.card : ℝ) * Real.sqrt (((A.card : ℝ) ^ 2) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity)]
    _ = Real.sqrt 2 * (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow (L.card : ℝ), Real.sqrt_sq (by positivity)]

/-- Large-family sanity check for $2$-rich lines over any field `F`: when every line in `L`
contains at least `2` points of `A ×ˢ A` and `A.card ^ 3 ≤ L.card`,
`I(A × A, L) ≤ √2 * (|L| ^ (3 / 4) * |A| ^ (5 / 4))`. -/
theorem pointLineIncidences_sq_le_sqrt_two_rpow_of_two_le {F : Type*} [Field F] (A : Finset F)
    (L : Finset (AffineSubspace F (F × F))) (hL : ∀ ℓ ∈ L, ℓ.IsAffineLine)
    (h2 : ∀ ℓ ∈ L, 2 ≤ lineIncidenceCount A ℓ) (hAL : A.card ^ 3 ≤ L.card) :
    (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤
      Real.sqrt 2 * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
  have hcs := pointLineIncidences_sq_le_sqrt_two_of_two_le A L hL h2
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · simp only [hA0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hcs ⊢
    exact hcs.trans (by positivity)
  · have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    have hLposR : (0 : ℝ) < (L.card : ℝ) := by
      have hpos : 0 < L.card := lt_of_lt_of_le (pow_pos hApos 3) hAL
      exact Nat.cast_pos.mpr hpos
    have hAL_R : (A.card : ℝ) ^ 3 ≤ (L.card : ℝ) := by exact_mod_cast hAL
    have hrpow : (A.card : ℝ) ^ (3 / 4 : ℝ) ≤ (L.card : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hAL_R (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast (A.card : ℝ) 3, ← Real.rpow_mul hAposR.le,
        show ((3 : ℕ) : ℝ) * (1 / 4 : ℝ) = 3 / 4 by norm_num] at h
    have hmono :
        (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 ≤
          (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
      calc (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2
          = (L.card : ℝ) ^ (1 / 2 : ℝ) *
              ((A.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
            rw [← Real.rpow_add hAposR, show (3 / 4 : ℝ) + 5 / 4 = (2 : ℕ) by norm_num,
              Real.rpow_natCast]
        _ ≤ (L.card : ℝ) ^ (1 / 2 : ℝ) *
              ((L.card : ℝ) ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hLposR.le _)
            exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hAposR.le _)
        _ = ((L.card : ℝ) ^ (1 / 2 : ℝ) * (L.card : ℝ) ^ (1 / 4 : ℝ)) *
              (A.card : ℝ) ^ (5 / 4 : ℝ) := by ring
        _ = (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_add hLposR, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    calc (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ)
        ≤ Real.sqrt 2 * ((L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2) := by
          linarith [hcs]
      _ ≤ Real.sqrt 2 * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)

/-- General prime-field Stevens–de Zeeuw incidence bound for Cartesian squares `A ×ˢ A` with
additive `+ |L|` term: for every `C₀ ≥ 0`, there exists `C > 0` such that whenever `|A| * |L| ≤
C₀ * p ^ 2`, `I(A × A, L) ≤ C * (|L| ^ (3 / 4) * |A| ^ (5 / 4) + |L|)`. -/
theorem exists_const_pointLineIncidences_sq_le_add_card {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, ℓ.IsAffineLine) → (A.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤
            C * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hSdZ⟩ :=
    FiniteFieldIncidence.exists_const_pointLineIncidences_product_le_zmod hC₀
  refine ⟨max 1 (2 * C₁), lt_of_lt_of_le one_pos (le_max_left _ _), fun p _ A L hL hAL ↦ ?_⟩
  rcases le_total L.card A.card with hLA | hAL_card
  · have hsan := pointLineIncidences_sq_le_of_card_le A L hL hLA
    have hnonneg : 0 ≤ (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ) := by
      positivity
    calc (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ)
        ≤ (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := hsan.1.trans hsan.2
      _ ≤ 1 * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ)) := by
          linarith [show (0 : ℝ) ≤ (L.card : ℝ) by positivity]
      _ ≤ max 1 (2 * C₁) *
            ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
  · obtain ⟨L₀, hL₀card, hL₀inc, _⟩ := pointLineIncidences_eq_ffi A L hL
    have hbound := hSdZ p A A L₀ le_rfl (by simpa [hL₀card] using hAL)
    rw [← hL₀inc, hL₀card] at hbound
    have hpowA :
        (A.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) =
          (A.card : ℝ) ^ (5 / 4 : ℝ) := by
      rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
      · simp [hA0]
      · have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
        rw [← Real.rpow_add hAposR, show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num]
    have hsqA : (A.card : ℝ) * (A.card : ℝ) ≤
        (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
      rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
      · simp [hA0]
      · have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
        have hAL_R : (A.card : ℝ) ≤ (L.card : ℝ) := Nat.cast_le.mpr hAL_card
        calc (A.card : ℝ) * (A.card : ℝ)
            = (A.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
              rw [← Real.rpow_add hAposR, show (3 / 4 : ℝ) + 5 / 4 = (2 : ℕ) by norm_num,
                Real.rpow_natCast, sq]
          _ ≤ (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hAposR.le hAL_R (by norm_num))
                (Real.rpow_nonneg hAposR.le _)
    have hcore :
        (A.card : ℝ) ^ (5 / 4 : ℝ) * (L.card : ℝ) ^ (3 / 4 : ℝ) + (A.card : ℝ) * (A.card : ℝ) +
            (L.card : ℝ) ≤
          2 * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ)) := by
      have hmul_comm : (A.card : ℝ) ^ (5 / 4 : ℝ) * (L.card : ℝ) ^ (3 / 4 : ℝ) =
          (L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := mul_comm _ _
      linarith [show (0 : ℝ) ≤ (L.card : ℝ) by positivity]
    rw [hpowA] at hbound
    calc (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ)
        ≤ C₁ * ((A.card : ℝ) ^ (5 / 4 : ℝ) * (L.card : ℝ) ^ (3 / 4 : ℝ) +
            (A.card : ℝ) * (A.card : ℝ) + (L.card : ℝ)) := hbound
      _ ≤ C₁ * (2 * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hcore hC₁pos.le
      _ = (2 * C₁) * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ)) := by
          ring
      _ ≤ max 1 (2 * C₁) *
            ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Stevens–de Zeeuw Cartesian-square bound in the bounded line-count regime `|L| ≤ C₁ * |A| ^ 5`:
for all `C₀, C₁ ≥ 0`, there exists `C > 0` such that whenever `|L| ≤ C₁ * |A| ^ 5` and
`|A| * |L| ≤ C₀ * p ^ 2`, `I(A × A, L) ≤ C * (|L| ^ (3 / 4) * |A| ^ (5 / 4))`. -/
theorem exists_const_pointLineIncidences_sq_le_of_card_le_pow_five {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, ℓ.IsAffineLine) → (L.card : ℝ) ≤ C₁ * (A.card : ℝ) ^ 5 →
          (A.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤
              C * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
  obtain ⟨C₂, hC₂pos, hSdZ⟩ := exists_const_pointLineIncidences_sq_le_add_card hC₀
  refine ⟨C₂ * (1 + C₁ ^ (1 / 4 : ℝ)), by positivity, fun p _ A L hL hL5 hAL ↦ ?_⟩
  have hadd := hSdZ p A L hL hAL
  have hL_le : (L.card : ℝ) ≤
      C₁ ^ (1 / 4 : ℝ) * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
    rcases Nat.eq_zero_or_pos L.card with hL0 | hLpos
    · simp only [hL0, Nat.cast_zero]; positivity
    · have hLposR : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hLpos
      have hrpow : (L.card : ℝ) ^ (1 / 4 : ℝ) ≤ C₁ ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
        calc (L.card : ℝ) ^ (1 / 4 : ℝ)
            ≤ (C₁ * (A.card : ℝ) ^ 5) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hLposR.le hL5 (by norm_num)
          _ = C₁ ^ (1 / 4 : ℝ) * ((A.card : ℝ) ^ (5 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.mul_rpow hC₁ (by positivity)
          _ = C₁ ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (A.card : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg _),
                show ((5 : ℕ) : ℝ) * (1 / 4 : ℝ) = 5 / 4 by norm_num]
      calc (L.card : ℝ)
          = (L.card : ℝ) ^ (3 / 4 : ℝ) * (L.card : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hLposR, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
        _ ≤ (L.card : ℝ) ^ (3 / 4 : ℝ) * (C₁ ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hLposR.le _)
        _ = C₁ ^ (1 / 4 : ℝ) * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
            ring
  calc (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ)
      ≤ C₂ * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) + (L.card : ℝ)) := hadd
    _ ≤ C₂ * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) +
          C₁ ^ (1 / 4 : ℝ) * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hL_le _) hC₂pos.le
    _ = C₂ * (1 + C₁ ^ (1 / 4 : ℝ)) *
          ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by ring

/-- Stevens–de Zeeuw Cartesian-square bound under `|L| ≤ |A| ^ 3`: for every `C₀ ≥ 0`, there
exists `C > 0` such that whenever `L.card ≤ A.card ^ 3` and `|A| * |L| ≤ C₀ * p ^ 2`,
`I(A × A, L) ≤ C * (|L| ^ (3 / 4) * |A| ^ (5 / 4))`. -/
theorem exists_const_pointLineIncidences_sq_le_of_card_le_pow_three {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, ℓ.IsAffineLine) → L.card ≤ A.card ^ 3 →
          (A.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤
              C * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
  obtain ⟨C, hCpos, hSdZ⟩ :=
    exists_const_pointLineIncidences_sq_le_of_card_le_pow_five hC₀ zero_le_one
  refine ⟨C, hCpos, fun p _ A L hL hL3 hAL ↦ ?_⟩
  have hL5 : (L.card : ℝ) ≤ 1 * (A.card : ℝ) ^ 5 := by
    rw [one_mul]
    have h35 : A.card ^ 3 ≤ A.card ^ 5 := by
      rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
      · simp [hA0]
      · exact Nat.pow_le_pow_right hApos (by decide)
    exact_mod_cast hL3.trans h35
  exact hSdZ p A L hL hL5 hAL

/-- Stevens–de Zeeuw Cartesian-square bound for $2$-rich line families across all line-family
sizes: for every `C₀ ≥ 0`, there exists `C > 0` such that whenever every line in `L` meets
`A ×ˢ A` in at least `2` points and `|A| * |L| ≤ C₀ * p ^ 2`,
`I(A × A, L) ≤ C * (|L| ^ (3 / 4) * |A| ^ (5 / 4))`. -/
theorem exists_const_pointLineIncidences_sq_le_of_two_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, ℓ.IsAffineLine) → (∀ ℓ ∈ L, 2 ≤ lineIncidenceCount A ℓ) →
          (A.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤
              C * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hSdZ⟩ := exists_const_pointLineIncidences_sq_le_of_card_le_pow_three hC₀
  refine ⟨max C₁ (Real.sqrt 2), lt_of_lt_of_le hC₁pos (le_max_left _ _),
    fun p _ A L hL h2 hAL ↦ ?_⟩
  rcases le_total L.card (A.card ^ 3) with hle | hge
  · exact (hSdZ p A L hL hle hAL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (pointLineIncidences_sq_le_sqrt_two_rpow_of_two_le A L hL h2 hge).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end StevensDeZeeuwBounds

/-! ### 5. Repaired Dyadic Rich-Line Shell Bounds -/

section RichLineShellBounds

/-- Repaired dyadic rich-line shell bounds over prime fields `ZMod p`: there exists an absolute
constant `C > 0` such that for every prime `p`, `A : Finset (ZMod p)`, and `M ≥ 1` satisfying
`2 * |A| ^ (3 / 2) / p ^ (1 / 2) ≤ M`, the shell `L_M = richLineShell A M` satisfies
`|L_M| ≤ C * |A| ^ 5 / M ^ 4`, `∑ ℓ ∈ L_M, i_A(ℓ) ^ 3 ≤ C * |A| ^ 5 / M`, and
`∑ ℓ ∈ L_M, i_A(ℓ) ^ 4 ≤ C * |A| ^ 5`. -/
theorem exists_const_richLineShell_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) {M : ℝ},
        1 ≤ M → 2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ M →
          ((richLineShell A M).card : ℝ) ≤ C * ((A.card : ℝ) ^ 5 / M ^ 4) ∧
            (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤
              C * ((A.card : ℝ) ^ 5 / M) ∧
            (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤ C * (A.card : ℝ) ^ 5 := by
  obtain ⟨C_sdz, hCsdz_pos, hSdZ⟩ :=
    exists_const_pointLineIncidences_sq_le_of_two_le (C₀ := 1) zero_le_one
  refine ⟨16 * C_sdz ^ 4, by positivity, fun p _ A M hM1 hM_low ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [richLineShell_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_empty]
    exact ⟨by positivity, by positivity, by positivity⟩
  set a : ℝ := (A.card : ℝ)
  set pr : ℝ := (p : ℝ)
  set m : ℝ := ((richLineShell A M).card : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have hp : 0 < pr := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hap : a ≤ pr := by
    dsimp only [a, pr]
    exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)
  have hM_bkt : 2 * a ^ 2 / pr ≤ M := by
    have hhalf : a ^ (1 / 2 : ℝ) ≤ pr ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ha.le hap (by norm_num)
    have hdiv : 2 * a ^ 2 / pr ≤ 2 * a ^ (3 / 2 : ℝ) / pr ^ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ hp (Real.rpow_pos_of_pos hp _)]
      calc 2 * a ^ 2 * pr ^ (1 / 2 : ℝ)
          = 2 * (a ^ (3 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) * pr ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add ha, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num,
              Real.rpow_natCast]
        _ ≤ 2 * (a ^ (3 / 2 : ℝ) * pr ^ (1 / 2 : ℝ)) * pr ^ (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg ha.le _)) (by norm_num)
        _ = 2 * a ^ (3 / 2 : ℝ) * (pr ^ (1 / 2 : ℝ) * pr ^ (1 / 2 : ℝ)) := by ring
        _ = 2 * a ^ (3 / 2 : ℝ) * pr := by
            rw [← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    exact hdiv.trans hM_low
  have hbkt : m ≤ 4 * pr * a ^ 2 / M ^ 2 :=
    card_richLineShell_le_of_nonempty hA hM_bkt
  have ha3_le : 4 * a ^ 3 ≤ M ^ 2 * pr := by
    have hmul : 2 * a ^ (3 / 2 : ℝ) ≤ M * pr ^ (1 / 2 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp (by dsimp only [a, pr]; exact hM_low)
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    have ha3 : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
      rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha.le,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hp1 : (pr ^ (1 / 2 : ℝ)) ^ 2 = pr := by
      rw [← Real.rpow_natCast (pr ^ _), ← Real.rpow_mul hp.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    calc 4 * a ^ 3 = (2 * a ^ (3 / 2 : ℝ)) ^ 2 := by rw [mul_pow, ha3]; norm_num
      _ ≤ (M * pr ^ (1 / 2 : ℝ)) ^ 2 := hsq
      _ = M ^ 2 * pr := by rw [mul_pow, hp1]
  have ham_le : a * m ≤ 1 * pr ^ 2 := by
    rw [one_mul]
    calc a * m ≤ a * (4 * pr * a ^ 2 / M ^ 2) := mul_le_mul_of_nonneg_left hbkt ha.le
      _ = pr * (4 * a ^ 3) / M ^ 2 := by ring
      _ ≤ pr * (M ^ 2 * pr) / M ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha3_le hp.le) (sq_nonneg _)
      _ = pr ^ 2 := by field_simp [hMpos.ne']
  have hsdz := hSdZ p A (richLineShell A M)
    (fun _ hℓ ↦ isAffineLine_of_mem_richLineShell hℓ)
    (fun _ hℓ ↦ two_le_lineIncidenceCount_of_mem_richLineShell hM1 hℓ)
    ham_le
  have hinc_low :
      M * m ≤ (AffineSubspace.pointLineIncidences (A ×ˢ A) (richLineShell A M) : ℝ) := by
    rw [pointLineIncidences_eq_sum_lineIncidenceCount, Nat.cast_sum]
    calc M * m = ∑ _ℓ ∈ richLineShell A M, M := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ (mem_richLineShell_iff.mp hℓ).2.1.le
  have hm_le : m ≤ C_sdz ^ 4 * (a ^ 5 / M ^ 4) := by
    rcases Nat.eq_zero_or_pos (richLineShell A M).card with h0 | hm_pos_nat
    · rw [show m = 0 by simp [m, h0]]; positivity
    · have hm_pos : 0 < m := Nat.cast_pos.mpr hm_pos_nat
      have hpow4 := pow_le_pow_left₀ (by positivity) (hinc_low.trans hsdz) 4
      have hm34 : (m ^ (3 / 4 : ℝ)) ^ 4 = m ^ 3 := by
        rw [← Real.rpow_natCast (m ^ _), ← Real.rpow_mul hm_pos.le,
          show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have ha54 : (a ^ (5 / 4 : ℝ)) ^ 4 = a ^ 5 := by
        rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha.le,
          show (5 / 4 : ℝ) * (4 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      have h4 : (M ^ 4 * m) * m ^ 3 ≤ (C_sdz ^ 4 * a ^ 5) * m ^ 3 := by
        calc (M ^ 4 * m) * m ^ 3 = (M * m) ^ 4 := by ring
          _ ≤ (C_sdz * (m ^ (3 / 4 : ℝ) * a ^ (5 / 4 : ℝ))) ^ 4 := hpow4
          _ = C_sdz ^ 4 * ((m ^ (3 / 4 : ℝ)) ^ 4 * (a ^ (5 / 4 : ℝ)) ^ 4) := by ring
          _ = (C_sdz ^ 4 * a ^ 5) * m ^ 3 := by rw [hm34, ha54]; ring
      have hcancel := le_of_mul_le_mul_right h4 (pow_pos hm_pos 3)
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hMpos 4), mul_comm]
      exact hcancel
  have hcard_bound : m ≤ 16 * C_sdz ^ 4 * (a ^ 5 / M ^ 4) := by
    have hcoeff : C_sdz ^ 4 ≤ 16 * C_sdz ^ 4 := by linarith [pow_pos hCsdz_pos 4]
    exact hm_le.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  have hcube_bound :
      (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤
        16 * C_sdz ^ 4 * (a ^ 5 / M) := by
    calc (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 3)
        ≤ ∑ _ℓ ∈ richLineShell A M, (2 * M) ^ 3 :=
          Finset.sum_le_sum fun ℓ hℓ ↦
            pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_richLineShell_iff.mp hℓ).2.2 3
      _ = 8 * M ^ 3 * m := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 8 * M ^ 3 * (C_sdz ^ 4 * (a ^ 5 / M ^ 4)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = 8 * C_sdz ^ 4 * (a ^ 5 / M) := by field_simp [hMpos.ne']
      _ ≤ 16 * C_sdz ^ 4 * (a ^ 5 / M) := by
          refine mul_le_mul_of_nonneg_right (by linarith [pow_pos hCsdz_pos 4]) (by positivity)
  have hfourth_bound :
      (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤ 16 * C_sdz ^ 4 * a ^ 5 := by
    calc (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 4)
        ≤ ∑ _ℓ ∈ richLineShell A M, (2 * M) ^ 4 :=
          Finset.sum_le_sum fun ℓ hℓ ↦
            pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_richLineShell_iff.mp hℓ).2.2 4
      _ = 16 * M ^ 4 * m := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 16 * M ^ 4 * (C_sdz ^ 4 * (a ^ 5 / M ^ 4)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = 16 * C_sdz ^ 4 * a ^ 5 := by field_simp [hMpos.ne']
  exact ⟨hcard_bound, hcube_bound, hfourth_bound⟩

end RichLineShellBounds

end Papers.arxiv_1610_05620
