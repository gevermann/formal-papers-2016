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

public import Papers.arxiv_1610_05620.Ingredients

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Collinear Triples and Quadruples in Planar Cartesian Products: Main Bounds

This module formalizes the three-regime incidence decomposition and headline collinearity bounds of
Giorgis Petridis, *"Collinear triples and quadruples in Cartesian products in $\mathbb{F}_p^2$"*
(`arXiv:1610.05620v2`), under standard Lean axioms.

Starting from the `2`-rich line reductions established in `Defs.lean` and the Bourgain–Katz–Tao and
Stevens–de Zeeuw incidence bounds established in `Ingredients.lean`, this module partitions the
family of `2`-rich affine lines in `ZMod p × ZMod p` into low-, medium-, and high-incidence
regimes, bounds the third and fourth incidence moments on each regime (using a dyadic shell
decomposition on the high-incidence regime), deduces the main upper bounds on ordered collinear
triples $T(A)$ and ordered collinear quadruples $Q(A)$ together with their expected-order and
raw line-moment corollaries, and exhibits concrete non-degenerate prime-field witnesses.

## Main declarations

- **Three-regime decomposition of `2`-rich lines**:
  `Papers.arxiv_1610_05620.twoRichLines`,
  `Papers.arxiv_1610_05620.lowRichLines`,
  `Papers.arxiv_1610_05620.mediumRichLines`,
  `Papers.arxiv_1610_05620.highThreshold`,
  `Papers.arxiv_1610_05620.highRichLines`,
  `Papers.arxiv_1610_05620.twoRichLines_eq_disjUnion_regimes`,
  `Papers.arxiv_1610_05620.sum_twoRichLines_eq_add_regimes`.
- **Regime third- and fourth-moment estimates**:
  `Papers.arxiv_1610_05620.sum_lowRichLines_cube_le`,
  `Papers.arxiv_1610_05620.sum_lowRichLines_fourth_le`,
  `Papers.arxiv_1610_05620.sum_mediumRichLines_cube_le`,
  `Papers.arxiv_1610_05620.sum_mediumRichLines_fourth_le`,
  `Papers.arxiv_1610_05620.pairwiseDisjoint_richLineShell_dyadic`,
  `Papers.arxiv_1610_05620.highRichLines_eq_disjiUnion_richLineShell`,
  `Papers.arxiv_1610_05620.sum_highRichLines_eq_sum_richLineShell`,
  `Papers.arxiv_1610_05620.exists_const_sum_highRichLines_cube_le`,
  `Papers.arxiv_1610_05620.exists_const_sum_highRichLines_fourth_le`.
- **Main bounds on collinear triples, collinear quadruples, and line-moment sums**:
  `Papers.arxiv_1610_05620.exists_const_collinearTripleCount_le`,
  `Papers.arxiv_1610_05620.exists_const_collinearTripleCount_le_expected_of_rpow_three_fifths`,
  `Papers.arxiv_1610_05620.exists_const_lineCubeSum_le_of_rpow_one_third`,
  `Papers.arxiv_1610_05620.exists_const_collinearQuadrupleCount_le`,
  `Papers.arxiv_1610_05620.exists_const_collinearQuadrupleCount_le_max_one_log`,
  `Papers.arxiv_1610_05620.exists_const_lineFourthSum_le_of_log_mul_cube_ge`.
- **Intended-domain joint inhabitation and regime witnesses**:
  `Papers.arxiv_1610_05620.intendedWitnessSet`,
  `Papers.arxiv_1610_05620.intendedWitnessSet_nontrivial_collinearity`,
  `Papers.arxiv_1610_05620.intendedDomain_joint_witness`,
  `Papers.arxiv_1610_05620.threeRegimes_nonempty_witnesses`.

## Source correspondence

Corresponds to `Col_Tri_v2.tex`, Theorem 1 (lines 158–171) and
Section 4 (`Proof of Theorem 1`, lines 291–344):
- Three-part decomposition Eq. (3) (lines 300–320) and Eq. (4) (lines 323–343) into low-,
  medium-, and high-incidence `2`-rich lines, with dyadic shell summation over $L_{2^j M_0}$.
- Theorem 1(1) unconditional $T(A)$ bound and $|A| = \Omega(p^{3/5})$ expected-order corollary
  (lines 161–165): `exists_const_collinearTripleCount_le` and
  `exists_const_collinearTripleCount_le_expected_of_rpow_three_fifths`.
- Theorem 1(2) $Q(A)$ bound (lines 166–170): `exists_const_collinearQuadrupleCount_le` and
  `exists_const_collinearQuadrupleCount_le_max_one_log`.

## Formalization Notes

- **Theorem 1(2) for $|A| \le 1$ (`Col_Tri_v2.tex`, lines 166–170)**: when $|A| = 1$, $\log |A| =
  0$ so $|A|^8 / p^2 + \log(|A|) |A|^5 = 1 / p^2 \to 0$ as $p \to \infty$, while $Q(A) = 1$ (from
  the unique constant quadruple $(u, u, u, u)$). Imposing the standard non-triviality condition
  $2 \le |A|$ yields the stated bound (`exists_const_collinearQuadrupleCount_le`), while replacing
  $\log |A|$ by $\max(1, \log |A|)$ extends the bound to all subsets $A \subseteq \mathbb{F}_p$
  (`exists_const_collinearQuadrupleCount_le_max_one_log`).
- **Section 4, Eq. (3) and Eq. (4) (`Col_Tri_v2.tex`, lines 300–343)**:
  restricting the three-regime decomposition to `2`-rich lines via
  $T(A) \le |A|^2 + \sum_{i(\ell) \ge 2} i(\ell)^3$ and
  $Q(A) \le |A|^2 + \sum_{i(\ell) \ge 2} i(\ell)^4$ simultaneously accounts for the $+ p |A|^2$
  diagonal difference between raw line-moment sums and $T(A), Q(A)$ and ensures $1 < i(\ell)$ on
  every high-incidence dyadic shell $L_M$ ($M \ge 1$). For the raw sums $\sum_\ell i(\ell)^3$ and
  $\sum_\ell i(\ell)^4$, the $+ p |A|^2$ diagonal term is absorbed whenever $|A| = \Omega(p^{1/3})$
  (`exists_const_lineCubeSum_le_of_rpow_one_third`) respectively $p = O(|A|^3 \log |A|)$ with
  $2 \le |A|$ (`exists_const_lineFourthSum_le_of_log_mul_cube_ge`); notice also the harmless typo
  $i(\ell)^3$ for $i(\ell)^4$ in the displayed equation on lines 338–339 of `Col_Tri_v2.tex`.
-/

public section

namespace Papers.arxiv_1610_05620

/-! ### 1. `2`-Rich Line Family and Three-Regime Partition -/

section RegimePartition

/-- The finite family of affine lines in `F × F` meeting `A ×ˢ A` in at least `2` points. -/
noncomputable def twoRichLines {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    Finset (AffineSubspace F (F × F)) := by
  classical
  exact (allLines F).filter fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ

/-- Definitional expansion of `twoRichLines` under a decidable incidence predicate. -/
theorem twoRichLines_def {F : Type*} [Field F] [Fintype F] (A : Finset F)
    [DecidablePred fun ℓ : AffineSubspace F (F × F) ↦ 2 ≤ lineIncidenceCount A ℓ] :
    twoRichLines A = (allLines F).filter fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ := by
  unfold twoRichLines; ext ℓ; simp

/-- Membership characterization for `twoRichLines A`. -/
@[simp, grind =]
theorem mem_twoRichLines_iff {F : Type*} [Field F] [Fintype F] {A : Finset F}
    {ℓ : AffineSubspace F (F × F)} :
    ℓ ∈ twoRichLines A ↔ ℓ.IsAffineLine ∧ 2 ≤ lineIncidenceCount A ℓ := by
  classical rw [twoRichLines_def, Finset.mem_filter, mem_allLines_iff]

/-- Every `2`-rich line belongs to `allLines F`. -/
theorem twoRichLines_subset_allLines {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    twoRichLines A ⊆ allLines F := by
  classical rw [twoRichLines_def]; exact Finset.filter_subset _ _

/-- The empty coordinate set has no `2`-rich lines. -/
@[simp, grind =]
theorem twoRichLines_empty {F : Type*} [Field F] [Fintype F] :
    twoRichLines (∅ : Finset F) = ∅ := by ext ℓ; simp

/-- When `|A| < 2`, `twoRichLines A` is empty because every affine line meets `A ×ˢ A` in at most
`|A|` points. -/
theorem twoRichLines_eq_empty_of_card_lt_two {F : Type*} [Field F] [Fintype F] {A : Finset F}
    (hA : A.card < 2) : twoRichLines A = ∅ := by
  ext ℓ
  simp only [mem_twoRichLines_iff, Finset.notMem_empty, iff_false, not_and]
  intro hℓ h2
  have hle := lineIncidenceCount_le_card A hℓ
  omega

/-- Upper bound for `collinearTripleCount A` in terms of `twoRichLines A`:
`T(A) ≤ |A| ^ 2 + ∑ ℓ ∈ twoRichLines A, i_A(ℓ) ^ 3`. -/
theorem collinearTripleCount_le_sq_add_sum_twoRichLines {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    collinearTripleCount A ≤ A.card ^ 2 + ∑ ℓ ∈ twoRichLines A, lineIncidenceCount A ℓ ^ 3 := by
  classical rw [twoRichLines_def]; exact collinearTripleCount_le_sq_add_sum_two_le A

/-- Upper bound for `collinearQuadrupleCount A` in terms of `twoRichLines A`:
`Q(A) ≤ |A| ^ 2 + ∑ ℓ ∈ twoRichLines A, i_A(ℓ) ^ 4`. -/
theorem collinearQuadrupleCount_le_sq_add_sum_twoRichLines {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    collinearQuadrupleCount A ≤
      A.card ^ 2 + ∑ ℓ ∈ twoRichLines A, lineIncidenceCount A ℓ ^ 4 := by
  classical rw [twoRichLines_def]; exact collinearQuadrupleCount_le_sq_add_sum_two_le A

/-- Low-incidence `2`-rich lines over `ZMod p`: affine lines `ℓ ∈ twoRichLines A` satisfying
`i_A(ℓ) ≤ 2 * |A| ^ 2 / p`. -/
noncomputable def lowRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) := by
  classical
  exact (twoRichLines A).filter fun ℓ ↦
    (lineIncidenceCount A ℓ : ℝ) ≤ 2 * (A.card : ℝ) ^ 2 / (p : ℝ)

/-- Definitional expansion of `lowRichLines`. -/
theorem lowRichLines_def {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    [DecidablePred fun ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p) ↦
      (lineIncidenceCount A ℓ : ℝ) ≤ 2 * (A.card : ℝ) ^ 2 / (p : ℝ)] :
    lowRichLines A = (twoRichLines A).filter fun ℓ ↦
      (lineIncidenceCount A ℓ : ℝ) ≤ 2 * (A.card : ℝ) ^ 2 / (p : ℝ) := by
  unfold lowRichLines; ext ℓ; simp

/-- Membership characterization for `lowRichLines A`. -/
@[simp, grind =]
theorem mem_lowRichLines_iff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p)} :
    ℓ ∈ lowRichLines A ↔
      ℓ.IsAffineLine ∧ 2 ≤ lineIncidenceCount A ℓ ∧
        (lineIncidenceCount A ℓ : ℝ) ≤ 2 * (A.card : ℝ) ^ 2 / (p : ℝ) := by
  classical rw [lowRichLines_def, Finset.mem_filter, mem_twoRichLines_iff, and_assoc]

/-- `lowRichLines A` is a subset of `twoRichLines A`. -/
theorem lowRichLines_subset_twoRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    lowRichLines A ⊆ twoRichLines A := by
  classical rw [lowRichLines_def]; exact Finset.filter_subset _ _

/-- `lowRichLines A` is a subset of `allLines (ZMod p)`. -/
theorem lowRichLines_subset_allLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    lowRichLines A ⊆ allLines (ZMod p) :=
  (lowRichLines_subset_twoRichLines A).trans (twoRichLines_subset_allLines A)

/-- The empty coordinate set has no low-incidence `2`-rich lines. -/
@[simp, grind =]
theorem lowRichLines_empty {p : ℕ} [Fact p.Prime] :
    lowRichLines (∅ : Finset (ZMod p)) = ∅ := by ext ℓ; simp

/-- Medium-incidence `2`-rich lines over `ZMod p`: affine lines `ℓ ∈ twoRichLines A` satisfying
`2 * |A| ^ 2 / p < i_A(ℓ) ≤ 2 * |A| ^ (3 / 2) / p ^ (1 / 2)`. -/
noncomputable def mediumRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) := by
  classical
  exact (twoRichLines A).filter fun ℓ ↦
    2 * (A.card : ℝ) ^ 2 / (p : ℝ) < (lineIncidenceCount A ℓ : ℝ) ∧
      (lineIncidenceCount A ℓ : ℝ) ≤ 2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)

/-- Definitional expansion of `mediumRichLines`. -/
theorem mediumRichLines_def {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    [DecidablePred fun ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p) ↦
      2 * (A.card : ℝ) ^ 2 / (p : ℝ) < (lineIncidenceCount A ℓ : ℝ) ∧
        (lineIncidenceCount A ℓ : ℝ) ≤
          2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)] :
    mediumRichLines A = (twoRichLines A).filter fun ℓ ↦
      2 * (A.card : ℝ) ^ 2 / (p : ℝ) < (lineIncidenceCount A ℓ : ℝ) ∧
        (lineIncidenceCount A ℓ : ℝ) ≤
          2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) := by
  unfold mediumRichLines; ext ℓ; simp

/-- Membership characterization for `mediumRichLines A`. -/
@[simp, grind =]
theorem mem_mediumRichLines_iff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p)} :
    ℓ ∈ mediumRichLines A ↔
      ℓ.IsAffineLine ∧ 2 ≤ lineIncidenceCount A ℓ ∧
        2 * (A.card : ℝ) ^ 2 / (p : ℝ) < (lineIncidenceCount A ℓ : ℝ) ∧
        (lineIncidenceCount A ℓ : ℝ) ≤
          2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) := by
  classical rw [mediumRichLines_def, Finset.mem_filter, mem_twoRichLines_iff, and_assoc]

/-- `mediumRichLines A` is a subset of `twoRichLines A`. -/
theorem mediumRichLines_subset_twoRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    mediumRichLines A ⊆ twoRichLines A := by
  classical rw [mediumRichLines_def]; exact Finset.filter_subset _ _

/-- `mediumRichLines A` is a subset of `allLines (ZMod p)`. -/
theorem mediumRichLines_subset_allLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    mediumRichLines A ⊆ allLines (ZMod p) :=
  (mediumRichLines_subset_twoRichLines A).trans (twoRichLines_subset_allLines A)

/-- The empty coordinate set has no medium-incidence `2`-rich lines. -/
@[simp, grind =]
theorem mediumRichLines_empty {p : ℕ} [Fact p.Prime] :
    mediumRichLines (∅ : Finset (ZMod p)) = ∅ := by ext ℓ; simp

/-- Base dyadic threshold `M₀ = max 1 (2 * |A| ^ (3 / 2) / p ^ (1 / 2))` for high-incidence lines
over `ZMod p`. -/
noncomputable def highThreshold (p : ℕ) (A : Finset (ZMod p)) : ℝ :=
  max 1 (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ))

/-- Definitional expansion of `highThreshold`. -/
theorem highThreshold_def (p : ℕ) (A : Finset (ZMod p)) :
    highThreshold p A = max 1 (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) := by rfl

/-- The base dyadic threshold `highThreshold p A` is always at least `1`. -/
theorem one_le_highThreshold (p : ℕ) (A : Finset (ZMod p)) : 1 ≤ highThreshold p A :=
  le_max_left _ _

/-- The base dyadic threshold `highThreshold p A` is always at least
`2 * |A| ^ (3 / 2) / p ^ (1 / 2)`. -/
theorem two_mul_rpow_div_le_highThreshold (p : ℕ) (A : Finset (ZMod p)) :
    2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ highThreshold p A :=
  le_max_right _ _

/-- The base dyadic threshold `highThreshold p A` is strictly positive. -/
theorem highThreshold_pos (p : ℕ) (A : Finset (ZMod p)) : 0 < highThreshold p A :=
  lt_of_lt_of_le one_pos (one_le_highThreshold p A)

/-- High-incidence `2`-rich lines over `ZMod p`: affine lines `ℓ ∈ twoRichLines A` satisfying
`max 1 (2 * |A| ^ (3 / 2) / p ^ (1 / 2)) < i_A(ℓ)`. -/
noncomputable def highRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) := by
  classical
  exact (twoRichLines A).filter fun ℓ ↦
    max 1 (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) <
      (lineIncidenceCount A ℓ : ℝ)

/-- Definitional expansion of `highRichLines`. -/
theorem highRichLines_def {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    [DecidablePred fun ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p) ↦
      max 1 (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) <
        (lineIncidenceCount A ℓ : ℝ)] :
    highRichLines A = (twoRichLines A).filter fun ℓ ↦
      max 1 (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) <
        (lineIncidenceCount A ℓ : ℝ) := by
  unfold highRichLines; ext ℓ; simp

/-- Membership characterization for `highRichLines A`. -/
@[simp, grind =]
theorem mem_highRichLines_iff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p)} :
    ℓ ∈ highRichLines A ↔
      ℓ.IsAffineLine ∧ 2 ≤ lineIncidenceCount A ℓ ∧
        max 1 (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) <
          (lineIncidenceCount A ℓ : ℝ) := by
  classical rw [highRichLines_def, Finset.mem_filter, mem_twoRichLines_iff, and_assoc]

/-- Because every `2`-rich line automatically satisfies `1 < i_A(ℓ)`, membership in
`highRichLines A` is equivalent to `ℓ.IsAffineLine`, `2 ≤ i_A(ℓ)`, and
`2 * |A| ^ (3 / 2) / p ^ (1 / 2) < i_A(ℓ)`. -/
theorem mem_highRichLines_iff_rpow_lt {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p)} :
    ℓ ∈ highRichLines A ↔
      ℓ.IsAffineLine ∧ 2 ≤ lineIncidenceCount A ℓ ∧
        2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) <
          (lineIncidenceCount A ℓ : ℝ) := by
  rw [mem_highRichLines_iff, max_lt_iff]
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩
  have hcast : (2 : ℝ) ≤ (lineIncidenceCount A ℓ : ℝ) := by exact_mod_cast h2
  linarith

/-- `highRichLines A` is a subset of `twoRichLines A`. -/
theorem highRichLines_subset_twoRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    highRichLines A ⊆ twoRichLines A := by
  classical rw [highRichLines_def]; exact Finset.filter_subset _ _

/-- The empty coordinate set has no high-incidence `2`-rich lines. -/
@[simp, grind =]
theorem highRichLines_empty {p : ℕ} [Fact p.Prime] :
    highRichLines (∅ : Finset (ZMod p)) = ∅ := by ext ℓ; simp

private lemma main_two_mul_sq_div_le_rpow {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    2 * (A.card : ℝ) ^ 2 / (p : ℝ) ≤
      2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hApos
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num)]; norm_num
  · have ha : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hap : (A.card : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)
    have hhalf : (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ha.le hap (by norm_num)
    rw [div_le_div_iff₀ hp (Real.rpow_pos_of_pos hp _)]
    calc 2 * (A.card : ℝ) ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ)
        = 2 * ((A.card : ℝ) ^ (3 / 2 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ)) *
            (p : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add ha, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
      _ ≤ 2 * ((A.card : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) *
            (p : ℝ) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg ha.le _)) (by norm_num)
      _ = 2 * (A.card : ℝ) ^ (3 / 2 : ℝ) *
            ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * (A.card : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) := by
          rw [← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- `lowRichLines A` and `mediumRichLines A` are disjoint. -/
theorem disjoint_lowRichLines_mediumRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    Disjoint (lowRichLines A) (mediumRichLines A) := by
  rw [Finset.disjoint_left]; intro ℓ hlow hmed
  linarith [(mem_lowRichLines_iff.mp hlow).2.2, (mem_mediumRichLines_iff.mp hmed).2.2.1]

/-- `lowRichLines A` and `highRichLines A` are disjoint. -/
theorem disjoint_lowRichLines_highRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    Disjoint (lowRichLines A) (highRichLines A) := by
  rw [Finset.disjoint_left]; intro ℓ hlow hhigh
  linarith [(mem_lowRichLines_iff.mp hlow).2.2, (mem_highRichLines_iff_rpow_lt.mp hhigh).2.2,
    main_two_mul_sq_div_le_rpow A]

/-- `mediumRichLines A` and `highRichLines A` are disjoint. -/
theorem disjoint_mediumRichLines_highRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    Disjoint (mediumRichLines A) (highRichLines A) := by
  rw [Finset.disjoint_left]; intro ℓ hmed hhigh
  linarith [(mem_mediumRichLines_iff.mp hmed).2.2.2,
    (mem_highRichLines_iff_rpow_lt.mp hhigh).2.2]

/-- The disjoint union of `lowRichLines A` and `mediumRichLines A` is disjoint from
`highRichLines A`. -/
theorem disjoint_lowMedium_highRichLines {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    Disjoint
      ((lowRichLines A).disjUnion (mediumRichLines A)
        (disjoint_lowRichLines_mediumRichLines A))
      (highRichLines A) := by
  rw [Finset.disjoint_left]; intro ℓ h12 h3
  rw [Finset.mem_disjUnion] at h12
  rcases h12 with h1 | h2
  · exact Finset.disjoint_left.mp (disjoint_lowRichLines_highRichLines A) h1 h3
  · exact Finset.disjoint_left.mp (disjoint_mediumRichLines_highRichLines A) h2 h3

/-- Exact three-regime partition: `twoRichLines A` is the disjoint union of `lowRichLines A`,
`mediumRichLines A`, and `highRichLines A`. -/
theorem twoRichLines_eq_disjUnion_regimes {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    twoRichLines A =
      ((lowRichLines A).disjUnion (mediumRichLines A)
          (disjoint_lowRichLines_mediumRichLines A)).disjUnion
        (highRichLines A) (disjoint_lowMedium_highRichLines A) := by
  ext ℓ
  simp only [Finset.mem_disjUnion, mem_twoRichLines_iff, mem_lowRichLines_iff,
    mem_mediumRichLines_iff, mem_highRichLines_iff_rpow_lt]
  refine ⟨fun ⟨hℓ, h2⟩ ↦ ?_, ?_⟩
  · rcases le_or_gt (lineIncidenceCount A ℓ : ℝ) (2 * (A.card : ℝ) ^ 2 / (p : ℝ)) with hlow | hgt
    · exact Or.inl (Or.inl ⟨hℓ, h2, hlow⟩)
    · rcases le_or_gt (lineIncidenceCount A ℓ : ℝ)
          (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) with hmed | hhigh
      · exact Or.inl (Or.inr ⟨hℓ, h2, hgt, hmed⟩)
      · exact Or.inr ⟨hℓ, h2, hhigh⟩
  · rintro ((⟨hℓ, h2, _⟩ | ⟨hℓ, h2, _, _⟩) | ⟨hℓ, h2, _⟩) <;> exact ⟨hℓ, h2⟩

/-- Exact three-regime summation decomposition over `twoRichLines A`: any additive sum over
`twoRichLines A` splits into the sums over `lowRichLines A`, `mediumRichLines A`, and
`highRichLines A`. -/
theorem sum_twoRichLines_eq_add_regimes {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (A : Finset (ZMod p)) (f : AffineSubspace (ZMod p) (ZMod p × ZMod p) → M) :
    ∑ ℓ ∈ twoRichLines A, f ℓ =
      (∑ ℓ ∈ lowRichLines A, f ℓ) + (∑ ℓ ∈ mediumRichLines A, f ℓ) +
        (∑ ℓ ∈ highRichLines A, f ℓ) := by
  rw [twoRichLines_eq_disjUnion_regimes A, Finset.sum_disjUnion, Finset.sum_disjUnion]

end RegimePartition

/-! ### 2. Low-, Medium-, and High-Incidence Regime Moment Bounds -/

section RegimeBounds

private lemma main_rpow_three_halves_mul_sq {a : ℝ} (ha : 0 ≤ a) :
    a ^ (3 / 2 : ℝ) * a ^ 2 = a ^ (7 / 2 : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
  · rw [← Real.rpow_natCast a 2, ← Real.rpow_add hpos,
      show (3 / 2 : ℝ) + (2 : ℕ) = 7 / 2 by norm_num]

private lemma main_sq_rpow_three_halves {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [Real.zero_rpow (by norm_num)]; norm_num
  · rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul hpos.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

private lemma main_rpow_three_halves_mul_seven_halves {a : ℝ} (ha : 0 ≤ a) :
    a ^ (3 / 2 : ℝ) * a ^ (7 / 2 : ℝ) = a ^ 5 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), zero_mul]; norm_num
  · rw [← Real.rpow_add hpos, show (3 / 2 : ℝ) + 7 / 2 = (5 : ℕ) by norm_num, Real.rpow_natCast]

private lemma main_div_rpow_half {x : ℝ} (hx : 0 < x) :
    x / x ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by
  have hpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [div_eq_iff hpos.ne', ← Real.rpow_add hx, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.rpow_one]

private lemma main_sum_allLines_lineIncidenceCount_le_two_mul {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) :
    (∑ ℓ ∈ allLines (ZMod p), (lineIncidenceCount A ℓ : ℝ)) ≤
      2 * (p : ℝ) * (A.card : ℝ) ^ 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hsum : ∑ ℓ ∈ allLines (ZMod p), (lineIncidenceCount A ℓ : ℝ) =
      ((p : ℝ) + 1) * (A.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, sum_allLines_lineIncidenceCount_zmod]; push_cast; ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Low-incidence third-moment bound over `ZMod p`: summing `i_A(ℓ) ^ 3` over `lowRichLines A` is
at most `8 * |A| ^ 6 / p`. -/
theorem sum_lowRichLines_cube_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤
      8 * (A.card : ℝ) ^ 6 / (p : ℝ) := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  calc (∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3)
      ≤ ∑ ℓ ∈ lowRichLines A,
          (4 * (A.card : ℝ) ^ 4 / (p : ℝ) ^ 2) * (lineIncidenceCount A ℓ : ℝ) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hsq : (lineIncidenceCount A ℓ : ℝ) ^ 2 ≤ 4 * (A.card : ℝ) ^ 4 / (p : ℝ) ^ 2 := by
          calc (lineIncidenceCount A ℓ : ℝ) ^ 2
              ≤ (2 * (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_lowRichLines_iff.mp hℓ).2.2 2
            _ = 4 * (A.card : ℝ) ^ 4 / (p : ℝ) ^ 2 := by ring
        calc (lineIncidenceCount A ℓ : ℝ) ^ 3
            = (lineIncidenceCount A ℓ : ℝ) ^ 2 * (lineIncidenceCount A ℓ : ℝ) := by ring
          _ ≤ (4 * (A.card : ℝ) ^ 4 / (p : ℝ) ^ 2) * (lineIncidenceCount A ℓ : ℝ) :=
              mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    _ = (4 * (A.card : ℝ) ^ 4 / (p : ℝ) ^ 2) *
          ∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (4 * (A.card : ℝ) ^ 4 / (p : ℝ) ^ 2) *
          ∑ ℓ ∈ allLines (ZMod p), (lineIncidenceCount A ℓ : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (lowRichLines_subset_allLines A)
            fun _ _ _ ↦ Nat.cast_nonneg _)
          (by positivity)
    _ ≤ (4 * (A.card : ℝ) ^ 4 / (p : ℝ) ^ 2) * (2 * (p : ℝ) * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (main_sum_allLines_lineIncidenceCount_le_two_mul A)
          (by positivity)
    _ = 8 * (A.card : ℝ) ^ 6 / (p : ℝ) := by field_simp [hp.ne']; ring

/-- Low-incidence fourth-moment bound over `ZMod p`: summing `i_A(ℓ) ^ 4` over `lowRichLines A` is
at most `16 * |A| ^ 8 / p ^ 2`. -/
theorem sum_lowRichLines_fourth_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤
      16 * (A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  calc (∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4)
      ≤ ∑ ℓ ∈ lowRichLines A,
          (8 * (A.card : ℝ) ^ 6 / (p : ℝ) ^ 3) * (lineIncidenceCount A ℓ : ℝ) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hcube : (lineIncidenceCount A ℓ : ℝ) ^ 3 ≤ 8 * (A.card : ℝ) ^ 6 / (p : ℝ) ^ 3 := by
          calc (lineIncidenceCount A ℓ : ℝ) ^ 3
              ≤ (2 * (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 3 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_lowRichLines_iff.mp hℓ).2.2 3
            _ = 8 * (A.card : ℝ) ^ 6 / (p : ℝ) ^ 3 := by ring
        calc (lineIncidenceCount A ℓ : ℝ) ^ 4
            = (lineIncidenceCount A ℓ : ℝ) ^ 3 * (lineIncidenceCount A ℓ : ℝ) := by ring
          _ ≤ (8 * (A.card : ℝ) ^ 6 / (p : ℝ) ^ 3) * (lineIncidenceCount A ℓ : ℝ) :=
              mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg _)
    _ = (8 * (A.card : ℝ) ^ 6 / (p : ℝ) ^ 3) *
          ∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (8 * (A.card : ℝ) ^ 6 / (p : ℝ) ^ 3) *
          ∑ ℓ ∈ allLines (ZMod p), (lineIncidenceCount A ℓ : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (lowRichLines_subset_allLines A)
            fun _ _ _ ↦ Nat.cast_nonneg _)
          (by positivity)
    _ ≤ (8 * (A.card : ℝ) ^ 6 / (p : ℝ) ^ 3) * (2 * (p : ℝ) * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (main_sum_allLines_lineIncidenceCount_le_two_mul A)
          (by positivity)
    _ = 16 * (A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 := by field_simp [hp.ne']; ring

/-- Medium-incidence third-moment bound over `ZMod p`: summing `i_A(ℓ) ^ 3` over
`mediumRichLines A` is at most `8 * p ^ (1 / 2) * |A| ^ (7 / 2)`. -/
theorem sum_mediumRichLines_cube_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (∑ ℓ ∈ mediumRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤
      8 * (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) := by
  have ha : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  calc (∑ ℓ ∈ mediumRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3)
      ≤ ∑ ℓ ∈ mediumRichLines A,
          (8 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) *
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        obtain ⟨_, _, hgt, hle⟩ := mem_mediumRichLines_iff.mp hℓ
        have hhalf : (lineIncidenceCount A ℓ : ℝ) ≤
            2 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) := by
          rw [mul_div_assoc] at hgt; linarith
        have hsq : (lineIncidenceCount A ℓ : ℝ) ^ 2 ≤
            4 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by
          calc (lineIncidenceCount A ℓ : ℝ) ^ 2
              ≤ (2 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hhalf 2
            _ = 4 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by ring
        calc (lineIncidenceCount A ℓ : ℝ) ^ 3
            = (lineIncidenceCount A ℓ : ℝ) * (lineIncidenceCount A ℓ : ℝ) ^ 2 := by ring
          _ ≤ (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) *
                (4 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2) :=
              mul_le_mul hle hsq (sq_nonneg _) (by positivity)
          _ = (8 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) *
                ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by ring
    _ = (8 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) *
          ∑ ℓ ∈ mediumRichLines A,
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 :=
        (Finset.mul_sum ..).symm
    _ ≤ (8 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) *
          ∑ ℓ ∈ allLines (ZMod p),
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (mediumRichLines_subset_allLines A)
            fun _ _ _ ↦ sq_nonneg _)
          (by positivity)
    _ ≤ (8 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) *
          ((p : ℝ) * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_allLines_lineDiscrepancy_sq_le_zmod A) (by positivity)
    _ = 8 * ((p : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) *
          ((A.card : ℝ) ^ (3 / 2 : ℝ) * (A.card : ℝ) ^ 2) := by ring
    _ = 8 * (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) := by
        rw [main_div_rpow_half hp, main_rpow_three_halves_mul_sq ha]

/-- Medium-incidence fourth-moment bound over `ZMod p`: summing `i_A(ℓ) ^ 4` over
`mediumRichLines A` is at most `16 * |A| ^ 5`. -/
theorem sum_mediumRichLines_fourth_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (∑ ℓ ∈ mediumRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤ 16 * (A.card : ℝ) ^ 5 := by
  have ha : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_sq : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (p : ℝ) := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hp.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  calc (∑ ℓ ∈ mediumRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4)
      ≤ ∑ ℓ ∈ mediumRichLines A,
          (16 * (A.card : ℝ) ^ 3 / (p : ℝ)) *
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        obtain ⟨_, _, hgt, hle⟩ := mem_mediumRichLines_iff.mp hℓ
        have hhalf : (lineIncidenceCount A ℓ : ℝ) ≤
            2 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) := by
          rw [mul_div_assoc] at hgt; linarith
        have hsq1 : (lineIncidenceCount A ℓ : ℝ) ^ 2 ≤ 4 * (A.card : ℝ) ^ 3 / (p : ℝ) := by
          calc (lineIncidenceCount A ℓ : ℝ) ^ 2
              ≤ (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
            _ = 4 * ((A.card : ℝ) ^ (3 / 2 : ℝ)) ^ 2 / ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
            _ = 4 * (A.card : ℝ) ^ 3 / (p : ℝ) := by rw [main_sq_rpow_three_halves ha, hp_sq]
        have hsq2 : (lineIncidenceCount A ℓ : ℝ) ^ 2 ≤
            4 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by
          calc (lineIncidenceCount A ℓ : ℝ) ^ 2
              ≤ (2 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hhalf 2
            _ = 4 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by ring
        calc (lineIncidenceCount A ℓ : ℝ) ^ 4
            = (lineIncidenceCount A ℓ : ℝ) ^ 2 * (lineIncidenceCount A ℓ : ℝ) ^ 2 := by ring
          _ ≤ (4 * (A.card : ℝ) ^ 3 / (p : ℝ)) *
                (4 * ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2) :=
              mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
          _ = (16 * (A.card : ℝ) ^ 3 / (p : ℝ)) *
                ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by ring
    _ = (16 * (A.card : ℝ) ^ 3 / (p : ℝ)) *
          ∑ ℓ ∈ mediumRichLines A,
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 :=
        (Finset.mul_sum ..).symm
    _ ≤ (16 * (A.card : ℝ) ^ 3 / (p : ℝ)) *
          ∑ ℓ ∈ allLines (ZMod p),
            ((lineIncidenceCount A ℓ : ℝ) - (A.card : ℝ) ^ 2 / (p : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (mediumRichLines_subset_allLines A)
            fun _ _ _ ↦ sq_nonneg _)
          (by positivity)
    _ ≤ (16 * (A.card : ℝ) ^ 3 / (p : ℝ)) * ((p : ℝ) * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_allLines_lineDiscrepancy_sq_le_zmod A) (by positivity)
    _ = 16 * (A.card : ℝ) ^ 5 := by field_simp [hp.ne']

private lemma main_exists_dyadic_step {M₀ x : ℝ} (hgt : M₀ < x) :
    ∀ K : ℕ, x ≤ (2 : ℝ) ^ K * M₀ →
      ∃ j < K, (2 : ℝ) ^ j * M₀ < x ∧ x ≤ 2 * ((2 : ℝ) ^ j * M₀)
  | 0, hle => by rw [pow_zero, one_mul] at hle; exact absurd hgt (not_lt.mpr hle)
  | K + 1, hle => by
      rcases le_or_gt x ((2 : ℝ) ^ K * M₀) with hK | hK
      · obtain ⟨j, hjK, hj1, hj2⟩ := main_exists_dyadic_step hgt K hK
        exact ⟨j, Nat.lt_succ_of_lt hjK, hj1, hj2⟩
      · refine ⟨K, Nat.lt_succ_self K, hK, ?_⟩
        rwa [pow_succ', mul_assoc] at hle

/-- The dyadic shells `richLineShell A (2 ^ j * highThreshold p A)` are pairwise disjoint across
any index set `s : Finset ℕ`. -/
theorem pairwiseDisjoint_richLineShell_dyadic {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint fun j ↦ richLineShell A ((2 : ℝ) ^ j * highThreshold p A) := by
  intro i _ j _ hij
  have hM₀ : 0 ≤ highThreshold p A := (highThreshold_pos p A).le
  have haux : ∀ {a b : ℕ}, a < b →
      Disjoint (richLineShell A ((2 : ℝ) ^ a * highThreshold p A))
        (richLineShell A ((2 : ℝ) ^ b * highThreshold p A)) := by
    intro a b hab
    refine disjoint_richLineShell_of_two_mul_le A ?_
    calc 2 * ((2 : ℝ) ^ a * highThreshold p A)
        = (2 : ℝ) ^ (a + 1) * highThreshold p A := by rw [pow_succ', mul_assoc]
      _ ≤ (2 : ℝ) ^ b * highThreshold p A :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hM₀
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact haux hlt
  · exact (haux hgt).symm

/-- Exact dyadic shell decomposition of `highRichLines A`: `highRichLines A` equals the disjoint
indexed union of `richLineShell A (2 ^ j * highThreshold p A)` over
`j ∈ Finset.range (Nat.log 2 A.card + 1)`. -/
theorem highRichLines_eq_disjiUnion_richLineShell {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    highRichLines A =
      (Finset.range (Nat.log 2 A.card + 1)).disjiUnion
        (fun j ↦ richLineShell A ((2 : ℝ) ^ j * highThreshold p A))
        (pairwiseDisjoint_richLineShell_dyadic A _) := by
  ext ℓ
  simp only [Finset.mem_disjiUnion, Finset.mem_range, mem_highRichLines_iff,
    mem_richLineShell_iff, ← highThreshold_def]
  refine ⟨fun ⟨hℓ, _, hgt⟩ ↦ ?_, fun ⟨j, _, hℓ, hgt, _⟩ ↦ ?_⟩
  · have hcard : (lineIncidenceCount A ℓ : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr (lineIncidenceCount_le_card A hℓ)
    have hpow_nat : A.card < 2 ^ (Nat.log 2 A.card + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.card
    have hpow : (A.card : ℝ) < (2 : ℝ) ^ (Nat.log 2 A.card + 1) := by exact_mod_cast hpow_nat
    have htop : (lineIncidenceCount A ℓ : ℝ) ≤
        (2 : ℝ) ^ (Nat.log 2 A.card + 1) * highThreshold p A := by
      calc (lineIncidenceCount A ℓ : ℝ)
          ≤ (2 : ℝ) ^ (Nat.log 2 A.card + 1) * 1 := by linarith
        _ ≤ (2 : ℝ) ^ (Nat.log 2 A.card + 1) * highThreshold p A :=
            mul_le_mul_of_nonneg_left (one_le_highThreshold p A) (by positivity)
    obtain ⟨j, hj, hj1, hj2⟩ := main_exists_dyadic_step hgt (Nat.log 2 A.card + 1) htop
    exact ⟨j, hj, hℓ, hj1, hj2⟩
  · have h1j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hM_ge : highThreshold p A ≤ (2 : ℝ) ^ j * highThreshold p A := by
      simpa using mul_le_mul_of_nonneg_right h1j (highThreshold_pos p A).le
    have hgt0 : highThreshold p A < (lineIncidenceCount A ℓ : ℝ) := lt_of_le_of_lt hM_ge hgt
    have h1_lt : (1 : ℝ) < (lineIncidenceCount A ℓ : ℝ) :=
      lt_of_le_of_lt (one_le_highThreshold p A) hgt0
    have hnat : 1 < lineIncidenceCount A ℓ := by exact_mod_cast h1_lt
    exact ⟨hℓ, by omega, hgt0⟩

/-- Summing any function over `highRichLines A` equals summing over the disjoint dyadic shells
`richLineShell A (2 ^ j * highThreshold p A)` for `j ∈ Finset.range (Nat.log 2 A.card + 1)`. -/
theorem sum_highRichLines_eq_sum_richLineShell {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommMonoid M] (A : Finset (ZMod p))
    (f : AffineSubspace (ZMod p) (ZMod p × ZMod p) → M) :
    ∑ ℓ ∈ highRichLines A, f ℓ =
      ∑ j ∈ Finset.range (Nat.log 2 A.card + 1),
        ∑ ℓ ∈ richLineShell A ((2 : ℝ) ^ j * highThreshold p A), f ℓ := by
  rw [highRichLines_eq_disjiUnion_richLineShell A, Finset.sum_disjiUnion]

private lemma main_sum_range_inv_two_pow_eq (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma main_sum_range_inv_two_pow_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [main_sum_range_inv_two_pow_eq K]
  have hpos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K := by positivity
  linarith

private lemma main_pow_five_div_highThreshold_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (A.card : ℝ) ^ 5 / highThreshold p A ≤
      (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hApos
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num)]; norm_num
  · have ha : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hp_half : (0 : ℝ) < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
    have ha_32 : (0 : ℝ) < (A.card : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
    let β : ℝ := 2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)
    have hβ_pos : 0 < β := by positivity
    calc (A.card : ℝ) ^ 5 / highThreshold p A
        ≤ (A.card : ℝ) ^ 5 / β :=
          div_le_div_of_nonneg_left (by positivity) hβ_pos
            (two_mul_rpow_div_le_highThreshold p A)
      _ = ((A.card : ℝ) ^ (3 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) /
            (2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [← main_rpow_three_halves_mul_seven_halves ha.le]
      _ = (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) := by
          field_simp [ha_32.ne', hp_half.ne']

/-- High-incidence third-moment bound over `ZMod p`: there exists an absolute constant `C > 0`
such that summing `i_A(ℓ) ^ 3` over `highRichLines A` is at most
`C * (p ^ (1 / 2) * |A| ^ (7 / 2))` for every prime `p` and `A : Finset (ZMod p)`. -/
theorem exists_const_sum_highRichLines_cube_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        (∑ ℓ ∈ highRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤
          C * ((p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := by
  obtain ⟨C_sh, hCsh_pos, hShell⟩ := exists_const_richLineShell_bounds
  refine ⟨C_sh, hCsh_pos, fun p _ A ↦ ?_⟩
  rw [sum_highRichLines_eq_sum_richLineShell A]
  let M₀ : ℝ := highThreshold p A
  have hM₀_pos : 0 < M₀ := highThreshold_pos p A
  have hshell_le : ∀ j : ℕ,
      (∑ ℓ ∈ richLineShell A ((2 : ℝ) ^ j * M₀), (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤
        (C_sh * ((A.card : ℝ) ^ 5 / M₀)) * (1 / 2 : ℝ) ^ j := by
    intro j
    have h1j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hMj_ge : M₀ ≤ (2 : ℝ) ^ j * M₀ := by
      simpa using mul_le_mul_of_nonneg_right h1j hM₀_pos.le
    have hbd := (hShell p A ((one_le_highThreshold p A).trans hMj_ge)
      ((two_mul_rpow_div_le_highThreshold p A).trans hMj_ge)).2.1
    have hpow_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    calc (∑ ℓ ∈ richLineShell A ((2 : ℝ) ^ j * M₀), (lineIncidenceCount A ℓ : ℝ) ^ 3)
        ≤ C_sh * ((A.card : ℝ) ^ 5 / ((2 : ℝ) ^ j * M₀)) := hbd
      _ = (C_sh * ((A.card : ℝ) ^ 5 / M₀)) * (1 / 2 : ℝ) ^ j := by
          rw [one_div_pow]; field_simp [hM₀_pos.ne', hpow_ne]
  calc (∑ j ∈ Finset.range (Nat.log 2 A.card + 1),
          ∑ ℓ ∈ richLineShell A ((2 : ℝ) ^ j * M₀), (lineIncidenceCount A ℓ : ℝ) ^ 3)
      ≤ ∑ j ∈ Finset.range (Nat.log 2 A.card + 1),
          (C_sh * ((A.card : ℝ) ^ 5 / M₀)) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ ↦ hshell_le j
    _ = (C_sh * ((A.card : ℝ) ^ 5 / M₀)) *
          ∑ j ∈ Finset.range (Nat.log 2 A.card + 1), (1 / 2 : ℝ) ^ j :=
        (Finset.mul_sum ..).symm
    _ ≤ (C_sh * ((A.card : ℝ) ^ 5 / M₀)) * 2 :=
        mul_le_mul_of_nonneg_left (main_sum_range_inv_two_pow_le_two _) (by positivity)
    _ = 2 * C_sh * ((A.card : ℝ) ^ 5 / M₀) := by ring
    _ ≤ 2 * C_sh * ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (main_pow_five_div_highThreshold_le A) (by positivity)
    _ = C_sh * ((p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := by ring

private lemma main_nat_log_two_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n : ℝ) + 1) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_nat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow_nat
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  linarith

/-- High-incidence fourth-moment bound over `ZMod p`: there exists an absolute constant `C > 0`
such that whenever `2 ≤ |A|`, summing `i_A(ℓ) ^ 4` over `highRichLines A` is at most
`C * (Real.log |A| * |A| ^ 5)`. -/
theorem exists_const_sum_highRichLines_fourth_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        2 ≤ A.card →
          (∑ ℓ ∈ highRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤
            C * (Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := by
  obtain ⟨C_sh, hCsh_pos, hShell⟩ := exists_const_richLineShell_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * C_sh / Real.log 2, by positivity, fun p _ A hA2 ↦ ?_⟩
  rw [sum_highRichLines_eq_sum_richLineShell A]
  let M₀ : ℝ := highThreshold p A
  have hM₀_pos : 0 < M₀ := highThreshold_pos p A
  have hshell_le : ∀ j : ℕ,
      (∑ ℓ ∈ richLineShell A ((2 : ℝ) ^ j * M₀), (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤
        C_sh * (A.card : ℝ) ^ 5 := by
    intro j
    have h1j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hMj_ge : M₀ ≤ (2 : ℝ) ^ j * M₀ := by
      simpa using mul_le_mul_of_nonneg_right h1j hM₀_pos.le
    exact (hShell p A ((one_le_highThreshold p A).trans hMj_ge)
      ((two_mul_rpow_div_le_highThreshold p A).trans hMj_ge)).2.2
  calc (∑ j ∈ Finset.range (Nat.log 2 A.card + 1),
          ∑ ℓ ∈ richLineShell A ((2 : ℝ) ^ j * M₀), (lineIncidenceCount A ℓ : ℝ) ^ 4)
      ≤ ∑ _j ∈ Finset.range (Nat.log 2 A.card + 1), C_sh * (A.card : ℝ) ^ 5 :=
        Finset.sum_le_sum fun j _ ↦ hshell_le j
    _ = ((Nat.log 2 A.card : ℝ) + 1) * (C_sh * (A.card : ℝ) ^ 5) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ((2 / Real.log 2) * Real.log (A.card : ℝ)) * (C_sh * (A.card : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_right (main_nat_log_two_add_one_le hA2) (by positivity)
    _ = (2 * C_sh / Real.log 2) * (Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := by ring

end RegimeBounds

/-! ### 3. Main Collinear Triples and Quadruples Bounds -/

section MainBounds

private lemma main_sq_le_rpow_half_mul_seven_halves {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) :
    (A.card : ℝ) ^ 2 ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hApos
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num)]; norm_num
  · have ha1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hApos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact_mod_cast (by omega : 1 ≤ p)
    have hpr : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
    have har : (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (A.card : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    calc (A.card : ℝ) ^ 2
        ≤ 1 * (A.card : ℝ) ^ (7 / 2 : ℝ) := by linarith
      _ ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hpr (by positivity)

/-- Unconditional prime-field upper bound on ordered collinear triples in `A ×ˢ A`: there exists an
absolute constant `C > 0` such that for every prime `p` and every `A : Finset (ZMod p)`,
`T(A) ≤ C * (|A| ^ 6 / p + p ^ (1 / 2) * |A| ^ (7 / 2))`. -/
theorem exists_const_collinearTripleCount_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        (collinearTripleCount A : ℝ) ≤
          C * ((A.card : ℝ) ^ 6 / (p : ℝ) +
            (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := by
  obtain ⟨C_h, hCh_pos, hHigh⟩ := exists_const_sum_highRichLines_cube_le
  refine ⟨max 8 (9 + C_h), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun p _ A ↦ ?_⟩
  have hred : (collinearTripleCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 + ∑ ℓ ∈ twoRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3 := by
    exact_mod_cast collinearTripleCount_le_sq_add_sum_twoRichLines A
  rw [sum_twoRichLines_eq_add_regimes A] at hred
  let X : ℝ := (A.card : ℝ) ^ 6 / (p : ℝ)
  let Y : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hdiag : (A.card : ℝ) ^ 2 ≤ Y := main_sq_le_rpow_half_mul_seven_halves A
  have hlow : (∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤ 8 * X := by
    simpa only [X, mul_div_assoc] using sum_lowRichLines_cube_le A
  have hmed : (∑ ℓ ∈ mediumRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤ 8 * Y := by
    simpa only [Y, mul_assoc] using sum_mediumRichLines_cube_le A
  have hhi : (∑ ℓ ∈ highRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤ C_h * Y := hHigh p A
  have h1 : 8 * X ≤ max 8 (9 + C_h) * X := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  have h2 : (9 + C_h) * Y ≤ max 8 (9 + C_h) * Y :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hY
  linarith

/-- Expected-order collinear-triples bound in the large-set regime `c * p ^ (3 / 5) ≤ |A|`: for
every `c > 0`, there exists `C > 0` such that `T(A) ≤ C * (|A| ^ 6 / p)` whenever
`c * p ^ (3 / 5) ≤ |A|`. -/
theorem exists_const_collinearTripleCount_le_expected_of_rpow_three_fifths
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        c * (p : ℝ) ^ (3 / 5 : ℝ) ≤ (A.card : ℝ) →
          (collinearTripleCount A : ℝ) ≤ C * ((A.card : ℝ) ^ 6 / (p : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hMain⟩ := exists_const_collinearTripleCount_le
  refine ⟨C₁ * (1 + c⁻¹ ^ (5 / 2 : ℝ)), by positivity, fun p _ A hAc ↦ ?_⟩
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have ha : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hAc
  have hpr_le : (p : ℝ) ^ (3 / 5 : ℝ) ≤ c⁻¹ * (A.card : ℝ) := by
    rwa [inv_mul_eq_div, le_div_iff₀' hc]
  have hpr_32 : (p : ℝ) ^ (3 / 2 : ℝ) ≤ c⁻¹ ^ (5 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) := by
    calc (p : ℝ) ^ (3 / 2 : ℝ)
        = ((p : ℝ) ^ (3 / 5 : ℝ)) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_mul hp.le, show (3 / 5 : ℝ) * (5 / 2 : ℝ) = 3 / 2 by norm_num]
      _ ≤ (c⁻¹ * (A.card : ℝ)) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) hpr_le (by norm_num)
      _ = c⁻¹ ^ (5 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) :=
          Real.mul_rpow (inv_nonneg.mpr hc.le) ha.le
  have hpr_split : (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) := by
    have hmul : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]
    rw [hmul, mul_div_cancel_right₀ _ hp.ne']
  have ha_split : (A.card : ℝ) ^ (5 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) = (A.card : ℝ) ^ 6 := by
    rw [← Real.rpow_add ha, show (5 / 2 : ℝ) + 7 / 2 = (6 : ℕ) by norm_num, Real.rpow_natCast]
  have herr : (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ) ≤
      c⁻¹ ^ (5 / 2 : ℝ) * ((A.card : ℝ) ^ 6 / (p : ℝ)) := by
    rw [hpr_split]
    calc ((p : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ)) * (A.card : ℝ) ^ (7 / 2 : ℝ)
        ≤ ((c⁻¹ ^ (5 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ)) / (p : ℝ)) *
            (A.card : ℝ) ^ (7 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpr_32 hp.le)
            (Real.rpow_nonneg ha.le _)
      _ = c⁻¹ ^ (5 / 2 : ℝ) *
            (((A.card : ℝ) ^ (5 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) / (p : ℝ)) := by ring
      _ = c⁻¹ ^ (5 / 2 : ℝ) * ((A.card : ℝ) ^ 6 / (p : ℝ)) := by rw [ha_split]
  calc (collinearTripleCount A : ℝ)
      ≤ C₁ * ((A.card : ℝ) ^ 6 / (p : ℝ) +
          (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := hMain p A
    _ ≤ C₁ * ((A.card : ℝ) ^ 6 / (p : ℝ) +
          c⁻¹ ^ (5 / 2 : ℝ) * ((A.card : ℝ) ^ 6 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) hC₁_pos.le
    _ = C₁ * (1 + c⁻¹ ^ (5 / 2 : ℝ)) * ((A.card : ℝ) ^ 6 / (p : ℝ)) := by ring

/-- Companion bound for the raw third line-incidence moment `lineCubeSum A` whenever
`c * p ^ (1 / 3) ≤ |A|`: the `+ p * |A| ^ 2` diagonal term is absorbed into
`p ^ (1 / 2) * |A| ^ (7 / 2)`. -/
theorem exists_const_lineCubeSum_le_of_rpow_one_third {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        c * (p : ℝ) ^ (1 / 3 : ℝ) ≤ (A.card : ℝ) →
          (lineCubeSum A : ℝ) ≤
            C * ((A.card : ℝ) ^ 6 / (p : ℝ) +
              (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hMain⟩ := exists_const_collinearTripleCount_le
  refine ⟨C₁ + c⁻¹ ^ (3 / 2 : ℝ), by positivity, fun p _ A hAc ↦ ?_⟩
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have ha : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hAc
  have hbridge :
      (lineCubeSum A : ℝ) = (collinearTripleCount A : ℝ) + (p : ℝ) * (A.card : ℝ) ^ 2 := by
    have hnat := lineCubeSum_eq_collinearTripleCount_add A
    rw [ZMod.card] at hnat
    exact_mod_cast hnat
  have hpr_le : (p : ℝ) ^ (1 / 3 : ℝ) ≤ c⁻¹ * (A.card : ℝ) := by
    rwa [inv_mul_eq_div, le_div_iff₀' hc]
  have hpr_half : (p : ℝ) ^ (1 / 2 : ℝ) ≤ c⁻¹ ^ (3 / 2 : ℝ) * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
    calc (p : ℝ) ^ (1 / 2 : ℝ)
        = ((p : ℝ) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_mul hp.le, show (1 / 3 : ℝ) * (3 / 2 : ℝ) = 1 / 2 by norm_num]
      _ ≤ (c⁻¹ * (A.card : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) hpr_le (by norm_num)
      _ = c⁻¹ ^ (3 / 2 : ℝ) * (A.card : ℝ) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (inv_nonneg.mpr hc.le) ha.le
  have hp_mul : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) := by
    rw [← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hdiag : (p : ℝ) * (A.card : ℝ) ^ 2 ≤
      c⁻¹ ^ (3 / 2 : ℝ) * ((p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := by
    calc (p : ℝ) * (A.card : ℝ) ^ 2
        = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by rw [hp_mul]
      _ ≤ (p : ℝ) ^ (1 / 2 : ℝ) *
            (c⁻¹ ^ (3 / 2 : ℝ) * (A.card : ℝ) ^ (3 / 2 : ℝ)) * (A.card : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hpr_half (Real.rpow_nonneg hp.le _)
      _ = c⁻¹ ^ (3 / 2 : ℝ) *
            ((p : ℝ) ^ (1 / 2 : ℝ) * ((A.card : ℝ) ^ (3 / 2 : ℝ) * (A.card : ℝ) ^ 2)) := by ring
      _ = c⁻¹ ^ (3 / 2 : ℝ) * ((p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := by
          rw [main_rpow_three_halves_mul_sq ha.le]
  have htrip := hMain p A
  have hpos_c : 0 ≤ c⁻¹ ^ (3 / 2 : ℝ) * ((A.card : ℝ) ^ 6 / (p : ℝ)) := by positivity
  rw [hbridge]
  linarith

/-- Prime-field upper bound on ordered collinear quadruples in `A ×ˢ A` for sets of size `2 ≤ |A|`:
there exists an absolute constant `C > 0` such that
`Q(A) ≤ C * (|A| ^ 8 / p ^ 2 + Real.log |A| * |A| ^ 5)`. -/
theorem exists_const_collinearQuadrupleCount_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        2 ≤ A.card →
          (collinearQuadrupleCount A : ℝ) ≤
            C * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 +
              Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := by
  obtain ⟨C_h, hCh_pos, hHigh⟩ := exists_const_sum_highRichLines_fourth_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₂ : ℝ := 17 / Real.log 2 + C_h
  refine ⟨max 16 C₂, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun p _ A hA2 ↦ ?_⟩
  have ha2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA2
  have hloga : Real.log 2 ≤ Real.log (A.card : ℝ) := Real.log_le_log (by norm_num) ha2
  have hred : (collinearQuadrupleCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 + ∑ ℓ ∈ twoRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4 := by
    exact_mod_cast collinearQuadrupleCount_le_sq_add_sum_twoRichLines A
  rw [sum_twoRichLines_eq_add_regimes A] at hred
  let X : ℝ := (A.card : ℝ) ^ 8 / (p : ℝ) ^ 2
  let Y : ℝ := Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := mul_nonneg (hlog2_pos.le.trans hloga) (by positivity)
  have ha2_le_a5 : (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 5 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have ha5_le_Y : (A.card : ℝ) ^ 5 ≤ (1 / Real.log 2) * Y := by
    have h1 : 1 ≤ Real.log (A.card : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by linarith)
    calc (A.card : ℝ) ^ 5 = 1 * (A.card : ℝ) ^ 5 := (one_mul _).symm
      _ ≤ (Real.log (A.card : ℝ) / Real.log 2) * (A.card : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / Real.log 2) * Y := by ring
  have hlow : (∑ ℓ ∈ lowRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤ 16 * X := by
    simpa only [X, mul_div_assoc] using sum_lowRichLines_fourth_le A
  have hmed :
      (∑ ℓ ∈ mediumRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤ 16 * (A.card : ℝ) ^ 5 :=
    sum_mediumRichLines_fourth_le A
  have hhi : (∑ ℓ ∈ highRichLines A, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤ C_h * Y := hHigh p A hA2
  have h17 : (A.card : ℝ) ^ 2 + 16 * (A.card : ℝ) ^ 5 ≤ (17 / Real.log 2) * Y := by
    calc (A.card : ℝ) ^ 2 + 16 * (A.card : ℝ) ^ 5 ≤ 17 * (A.card : ℝ) ^ 5 := by linarith
      _ ≤ 17 * ((1 / Real.log 2) * Y) := mul_le_mul_of_nonneg_left ha5_le_Y (by norm_num)
      _ = (17 / Real.log 2) * Y := by ring
  have h1 : 16 * X ≤ max 16 C₂ * X := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  have h2 : C₂ * Y ≤ max 16 C₂ * Y := mul_le_mul_of_nonneg_right (le_max_right _ _) hY
  dsimp only [C₂] at h2
  linarith

/-- Unrestricted-cardinality upper bound on ordered collinear quadruples in `A ×ˢ A`: there exists
an absolute constant `C > 0` such that for every prime `p` and every `A : Finset (ZMod p)`
(including `|A| ≤ 1`),
`Q(A) ≤ C * (|A| ^ 8 / p ^ 2 + max 1 (Real.log |A|) * |A| ^ 5)`. -/
theorem exists_const_collinearQuadrupleCount_le_max_one_log :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        (collinearQuadrupleCount A : ℝ) ≤
          C * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 +
            max 1 (Real.log (A.card : ℝ)) * (A.card : ℝ) ^ 5) := by
  obtain ⟨C₂, hC₂_pos, hQuad⟩ := exists_const_collinearQuadrupleCount_le
  refine ⟨max 1 C₂, lt_of_lt_of_le one_pos (le_max_left _ _), fun p _ A ↦ ?_⟩
  rcases lt_or_ge A.card 2 with hlt | hA2
  · have hempty := twoRichLines_eq_empty_of_card_lt_two hlt
    interval_cases hcard : A.card
    · rw [Finset.card_eq_zero.mp hcard, collinearQuadrupleCount_empty, Nat.cast_zero]
      norm_num
    · have hred := collinearQuadrupleCount_le_sq_add_sum_twoRichLines A
      rw [hempty, Finset.sum_empty, hcard] at hred
      have hle1 : (collinearQuadrupleCount A : ℝ) ≤ 1 := by exact_mod_cast hred
      have hrhs_ge : 1 ≤ ((1 : ℕ) : ℝ) ^ 8 / (p : ℝ) ^ 2 +
          max 1 (Real.log ((1 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) ^ 5 := by
        rw [Nat.cast_one, Real.log_one, max_eq_left zero_le_one]
        have hpos : (0 : ℝ) ≤ (1 : ℝ) ^ 8 / (p : ℝ) ^ 2 := by positivity
        linarith
      calc (collinearQuadrupleCount A : ℝ)
          ≤ 1 * 1 := by linarith
        _ ≤ max 1 C₂ * (((1 : ℕ) : ℝ) ^ 8 / (p : ℝ) ^ 2 +
              max 1 (Real.log ((1 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) ^ 5) :=
            mul_le_mul (le_max_left _ _) hrhs_ge zero_le_one
              (zero_le_one.trans (le_max_left _ _))
  · have hbd := hQuad p A hA2
    have hmax : Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5 ≤
        max 1 (Real.log (A.card : ℝ)) * (A.card : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h1_max : (0 : ℝ) ≤ max 1 (Real.log (A.card : ℝ)) :=
      zero_le_one.trans (le_max_left _ _)
    calc (collinearQuadrupleCount A : ℝ)
        ≤ C₂ * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 +
            Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := hbd
      _ ≤ C₂ * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 +
            max 1 (Real.log (A.card : ℝ)) * (A.card : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hmax) hC₂_pos.le
      _ ≤ max 1 C₂ * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 +
            max 1 (Real.log (A.card : ℝ)) * (A.card : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Companion bound for the raw fourth line-incidence moment `lineFourthSum A` whenever `2 ≤ |A|`
and `c * p ≤ |A| ^ 3 * Real.log |A|`: the `+ p * |A| ^ 2` diagonal term is absorbed into
`Real.log |A| * |A| ^ 5`. -/
theorem exists_const_lineFourthSum_le_of_log_mul_cube_ge {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        2 ≤ A.card →
        c * (p : ℝ) ≤ (A.card : ℝ) ^ 3 * Real.log (A.card : ℝ) →
          (lineFourthSum A : ℝ) ≤
            C * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 +
              Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := by
  obtain ⟨C₂, hC₂_pos, hQuad⟩ := exists_const_collinearQuadrupleCount_le
  refine ⟨C₂ + c⁻¹, by positivity, fun p _ A hA2 hcp ↦ ?_⟩
  have hbridge :
      (lineFourthSum A : ℝ) = (collinearQuadrupleCount A : ℝ) + (p : ℝ) * (A.card : ℝ) ^ 2 := by
    have hnat := lineFourthSum_eq_collinearQuadrupleCount_add A
    rw [ZMod.card] at hnat
    exact_mod_cast hnat
  have hpr_le : (p : ℝ) ≤ c⁻¹ * ((A.card : ℝ) ^ 3 * Real.log (A.card : ℝ)) := by
    rwa [inv_mul_eq_div, le_div_iff₀' hc]
  have hdiag : (p : ℝ) * (A.card : ℝ) ^ 2 ≤
      c⁻¹ * (Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := by
    calc (p : ℝ) * (A.card : ℝ) ^ 2
        ≤ (c⁻¹ * ((A.card : ℝ) ^ 3 * Real.log (A.card : ℝ))) * (A.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpr_le (sq_nonneg _)
      _ = c⁻¹ * (Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := by ring
  have hq := hQuad p A hA2
  have hpos_x : 0 ≤ c⁻¹ * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2) := by positivity
  rw [hbridge]
  linarith

end MainBounds

/-! ### 4. Non-Degenerate Intended-Domain Joint Inhabitation and Regime Witnesses -/

section IntendedDomainWitness

/-- Scoped primality witness for `p = 11`. -/
scoped instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Scoped primality witness for `p = 37`. -/
scoped instance fact_prime_thirtySeven : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- Non-degenerate large proper subset `{0, 1, 2, 3, 4, 5}` of cardinality `6` in the odd prime
field `ZMod 11`, inhabiting the headline regime `p ^ (3 / 5) ≤ |A|`. -/
def intendedWitnessSet : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5}

/-- Definitional expansion of `intendedWitnessSet`. -/
theorem intendedWitnessSet_def :
    intendedWitnessSet = ({0, 1, 2, 3, 4, 5} : Finset (ZMod 11)) := by rfl

/-- `intendedWitnessSet` has cardinality `6`. -/
@[simp]
theorem card_intendedWitnessSet : intendedWitnessSet.card = 6 := by decide

/-- `intendedWitnessSet` is a proper subset of `ZMod 11`. -/
theorem intendedWitnessSet_ne_univ : intendedWitnessSet ≠ Finset.univ := by
  intro h
  have hcard := congrArg Finset.card h
  rw [card_intendedWitnessSet, Finset.card_univ, ZMod.card] at hcard
  omega

private lemma main_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ 1 / Real.exp (1 / 2 : ℝ) := by
    have hexp := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg, ← one_div] at hexp
    linarith
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 :=
    (le_div_iff₀ (Real.exp_pos _)).mp h1
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp] at hlog

private lemma main_rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt (x ^ 3) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx,
    show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num]

/-- Non-trivial collinearity and non-collinearity in `intendedWitnessSet ×ˢ intendedWitnessSet`:
`((0, 0), (1, 1), (2, 2))` is a distinct-point oblique collinear triple,
`((0, 0), (1, 1), (2, 2), (3, 3))` is a distinct-point oblique collinear quadruple, and
`((0, 0), (1, 0), (0, 1))` is a non-collinear triple in `intendedWitnessSet ×ˢ intendedWitnessSet`.
-/
theorem intendedWitnessSet_nontrivial_collinearity :
    (((0, 0), (1, 1), (2, 2)) :
        (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11)) ∈
      collinearTriples intendedWitnessSet ∧
    (((0, 0), (1, 1), (2, 2), (3, 3)) :
        (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11) ×
          (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11)) ∈
      collinearQuadruples intendedWitnessSet ∧
    (((0, 0), (1, 0), (0, 1)) :
        (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11)) ∉
      collinearTriples intendedWitnessSet := by
  have h0 : (0 : ZMod 11) ∈ intendedWitnessSet := by decide
  have h1 : (1 : ZMod 11) ∈ intendedWitnessSet := by decide
  have h2 : (2 : ZMod 11) ∈ intendedWitnessSet := by decide
  have h3 : (3 : ZMod 11) ∈ intendedWitnessSet := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_collinearTriples_iff, ← exists_isAffineLine_triple_iff_collinear]
    refine ⟨Finset.mk_mem_product h0 h0, Finset.mk_mem_product h1 h1,
      Finset.mk_mem_product h2 h2, toAffineSubspace (.nonVertical 1 0),
      isAffineLine_toAffineSubspace _, ?_, ?_, ?_⟩ <;> simp
  · rw [mem_collinearQuadruples_iff, ← exists_isAffineLine_quadruple_iff_collinear]
    refine ⟨Finset.mk_mem_product h0 h0, Finset.mk_mem_product h1 h1,
      Finset.mk_mem_product h2 h2, Finset.mk_mem_product h3 h3,
      toAffineSubspace (.nonVertical 1 0), isAffineLine_toAffineSubspace _,
      ?_, ?_, ?_, ?_⟩ <;> simp
  · rw [mem_collinearTriples_iff, collinear_triple_iff_det]
    rintro ⟨_, _, _, hdet⟩
    revert hdet
    decide

/-- Joint intended-domain inhabitation witness over the odd prime `p = 11` with
`intendedWitnessSet = {0, 1, 2, 3, 4, 5}`: certifies odd primality, proper large cardinality,
membership in the `p ^ (3 / 5) ≤ |A|` and `p ≤ |A| ^ 3 * Real.log |A|` regimes, simultaneous
satisfaction of the dyadic shell hypotheses at `M = 12`, and strict positivity of both
`collinearTripleCount` and `collinearQuadrupleCount`. -/
theorem intendedDomain_joint_witness :
    (Nat.Prime 11 ∧ Odd 11) ∧
      (intendedWitnessSet.card = 6 ∧ intendedWitnessSet ≠ Finset.univ) ∧
      2 ≤ intendedWitnessSet.card ∧
      (11 : ℝ) ^ (3 / 5 : ℝ) ≤ (intendedWitnessSet.card : ℝ) ∧
      (11 : ℝ) ≤ (intendedWitnessSet.card : ℝ) ^ 3 * Real.log (intendedWitnessSet.card : ℝ) ∧
      (1 ≤ (12 : ℝ) ∧
        2 * (intendedWitnessSet.card : ℝ) ^ (3 / 2 : ℝ) / (11 : ℝ) ^ (1 / 2 : ℝ) ≤ 12) ∧
      (0 < collinearTripleCount intendedWitnessSet ∧
        0 < collinearQuadrupleCount intendedWitnessSet) := by
  have hodd : Odd 11 := ⟨5, by norm_num⟩
  have hrpow35 : (11 : ℝ) ^ (3 / 5 : ℝ) ≤ 6 := by
    have hpow : (11 : ℝ) ^ (3 : ℕ) ≤ (6 : ℝ) ^ (5 : ℕ) := by norm_num
    have h := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (11 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (1 / 5 : ℝ) = 3 / 5 by norm_num] at h
    rw [← Real.rpow_natCast (6 : ℝ) 5, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hlog6 : (11 : ℝ) ≤ (6 : ℝ) ^ 3 * Real.log 6 := by
    have h26 : Real.log 2 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [main_half_le_log_two]
  have hshell12 : 2 * (6 : ℝ) ^ (3 / 2 : ℝ) / (11 : ℝ) ^ (1 / 2 : ℝ) ≤ 12 := by
    have hp_half : (0 : ℝ) < (11 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ hp_half]
    have h6_split : (6 : ℝ) ^ (3 / 2 : ℝ) = 6 * (6 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have h6_le_11 : (6 : ℝ) ^ (1 / 2 : ℝ) ≤ (11 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [h6_split]
    linarith
  obtain ⟨htrip, hquad, _⟩ := intendedWitnessSet_nontrivial_collinearity
  have hT_pos : 0 < collinearTripleCount intendedWitnessSet := by
    rw [collinearTripleCount_def]; exact Finset.card_pos.mpr ⟨_, htrip⟩
  have hQ_pos : 0 < collinearQuadrupleCount intendedWitnessSet := by
    rw [collinearQuadrupleCount_def]; exact Finset.card_pos.mpr ⟨_, hquad⟩
  refine ⟨⟨by decide, hodd⟩, ⟨card_intendedWitnessSet, intendedWitnessSet_ne_univ⟩, ?_, ?_, ?_,
    ⟨by norm_num, ?_⟩, ⟨hT_pos, hQ_pos⟩⟩
  · rw [card_intendedWitnessSet]; decide
  · simpa [card_intendedWitnessSet] using hrpow35
  · simpa [card_intendedWitnessSet] using hlog6
  · simpa [card_intendedWitnessSet] using hshell12

/-- Concrete prime-field witnesses certifying that all three `2`-rich line regimes
(`lowRichLines`, `mediumRichLines`, and `highRichLines`) are genuinely inhabited:
- on `ZMod 11` with `intendedWitnessSet` (`|A| = 6`), `lowRichLines` is nonempty;
- on `ZMod 11` with `{0, 1, 2, 3}` (`|A| = 4`), `mediumRichLines` is nonempty;
- on `ZMod 37` with `{0, 1, 2}` (`|A| = 3`), `highRichLines` is nonempty. -/
theorem threeRegimes_nonempty_witnesses :
    (lowRichLines intendedWitnessSet).Nonempty ∧
      (mediumRichLines ({0, 1, 2, 3} : Finset (ZMod 11))).Nonempty ∧
      (highRichLines ({0, 1, 2} : Finset (ZMod 37))).Nonempty := by
  refine ⟨⟨toAffineSubspace (.nonVertical 0 0), ?_⟩,
    ⟨toAffineSubspace (.nonVertical 0 0), ?_⟩,
    ⟨toAffineSubspace (.nonVertical 0 0), ?_⟩⟩
  · rw [mem_lowRichLines_iff]
    have h0 : (0 : ZMod 11) ∈ intendedWitnessSet := by decide
    rw [lineIncidenceCount_horizontal_of_mem h0, card_intendedWitnessSet]
    exact ⟨isAffineLine_toAffineSubspace _, by decide, by norm_num⟩
  · rw [mem_mediumRichLines_iff]
    let B : Finset (ZMod 11) := {0, 1, 2, 3}
    have hcardB : B.card = 4 := by decide
    have h0 : (0 : ZMod 11) ∈ B := by decide
    rw [lineIncidenceCount_horizontal_of_mem h0, hcardB]
    refine ⟨isAffineLine_toAffineSubspace _, by decide, by norm_num, ?_⟩
    push_cast
    have hp_half : (0 : ℝ) < (11 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [le_div_iff₀ hp_half, main_rpow_three_halves_eq_sqrt_cube (by norm_num),
      ← Real.sqrt_eq_rpow]
    have hsqrt64 : Real.sqrt ((4 : ℝ) ^ 3) = 8 := by
      rw [show (4 : ℝ) ^ 3 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt11 : Real.sqrt 11 ≤ 4 := by
      rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · rw [mem_highRichLines_iff_rpow_lt]
    let C : Finset (ZMod 37) := {0, 1, 2}
    have hcardC : C.card = 3 := by decide
    have h0 : (0 : ZMod 37) ∈ C := by decide
    rw [lineIncidenceCount_horizontal_of_mem h0, hcardC]
    refine ⟨isAffineLine_toAffineSubspace _, by decide, ?_⟩
    push_cast
    have hp_half : (0 : ℝ) < (37 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_lt_iff₀ hp_half, main_rpow_three_halves_eq_sqrt_cube (by norm_num),
      ← Real.sqrt_eq_rpow]
    have hsqrt27 : Real.sqrt ((3 : ℝ) ^ 3) < 6 := by
      rw [show (6 : ℝ) = Real.sqrt 36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt37 : 6 < Real.sqrt 37 := by
      rw [show (6 : ℝ) = Real.sqrt 36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end IntendedDomainWitness

end Papers.arxiv_1610_05620
