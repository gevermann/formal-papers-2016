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

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import PaperLib.Combinatorics.PlanarIncidence.SpannedLines

/-!
# Collinear Triples and Quadruples in Planar Cartesian Products: Core Definitions and Identities

This module develops the foundational affine-geometric and combinatorial objects for Giorgis
Petridis, *"Collinear triples and quadruples in Cartesian products in $\mathbb{F}_p^2$"*
(`arXiv:1610.05620v2`), under standard Lean axioms over arbitrary fields `F` and finite fields
`F`.

It establishes the equivalence between explicitly parameterized planar lines
(`FiniteFieldIncidence.AffineLine F`) and one-dimensional affine subspaces
(`AffineSubspace F (F × F)` satisfying `AffineSubspace.IsAffineLine`), defines the Cartesian-product
line-incidence function $i_A(\ell) = |(A \times A) \cap \ell|$, formalizes ordered collinear triples
$T(A)$ and quadruples $Q(A)$ in $A \times A$, proves their exact relationship with the third and
fourth line-incidence moments, and formalizes the Section 1 slope and product-of-differences
identities.

## Main declarations

- **Planar affine-line bridge**: `Papers.arxiv_1610_05620.toAffineSubspace`,
  `Papers.arxiv_1610_05620.isAffineLine_toAffineSubspace`,
  `Papers.arxiv_1610_05620.mem_toAffineSubspace_iff`,
  `Papers.arxiv_1610_05620.toAffineSubspace_injective`,
  `Papers.arxiv_1610_05620.exists_toAffineSubspace_eq`,
  `Papers.arxiv_1610_05620.affineLineEquiv`, `Papers.arxiv_1610_05620.allLines`,
  `Papers.arxiv_1610_05620.mem_allLines_iff`, `Papers.arxiv_1610_05620.card_allLines`,
  `Papers.arxiv_1610_05620.card_lines_through_point`,
  `Papers.arxiv_1610_05620.card_lines_through_pair_of_ne`.
- **Cartesian-product line incidences**: `Papers.arxiv_1610_05620.lineIncidenceCount`,
  `Papers.arxiv_1610_05620.pointLineIncidences_eq_sum_lineIncidenceCount`,
  `Papers.arxiv_1610_05620.sum_allLines_lineIncidenceCount`,
  `Papers.arxiv_1610_05620.lineIncidenceCount_toAffineSubspace`,
  `Papers.arxiv_1610_05620.pointLineIncidences_eq_ffi`,
  `Papers.arxiv_1610_05620.lineIncidenceCount_le_card`.
- **Collinear triples, quadruples, and line-moment sums**:
  `Papers.arxiv_1610_05620.collinearTriples`, `Papers.arxiv_1610_05620.collinearTripleCount`,
  `Papers.arxiv_1610_05620.collinearQuadruples`,
  `Papers.arxiv_1610_05620.collinearQuadrupleCount`,
  `Papers.arxiv_1610_05620.exists_isAffineLine_triple_iff_collinear`,
  `Papers.arxiv_1610_05620.exists_isAffineLine_quadruple_iff_collinear`,
  `Papers.arxiv_1610_05620.collinear_triple_iff_det`,
  `Papers.arxiv_1610_05620.lineCubeSum`, `Papers.arxiv_1610_05620.lineFourthSum`,
  `Papers.arxiv_1610_05620.lineCubeSum_eq_collinearTripleCount_add`,
  `Papers.arxiv_1610_05620.lineFourthSum_eq_collinearQuadrupleCount_add`,
  `Papers.arxiv_1610_05620.collinearTripleCount_le_sq_add_sum_two_le`,
  `Papers.arxiv_1610_05620.collinearQuadrupleCount_le_sq_add_sum_two_le`.
- **Algebraic slope and product-of-differences representations**:
  `Papers.arxiv_1610_05620.horizontalLines`, `Papers.arxiv_1610_05620.verticalLines`,
  `Papers.arxiv_1610_05620.sum_horizontal_vertical_lineIncidenceCount_cube`,
  `Papers.arxiv_1610_05620.obliqueSlopeSolutions`,
  `Papers.arxiv_1610_05620.card_obliqueSlopeSolutions_eq`,
  `Papers.arxiv_1610_05620.prodDiffCount`, `Papers.arxiv_1610_05620.prodDiffSupport`,
  `Papers.arxiv_1610_05620.sum_prodDiffCount_eq_sq`,
  `Papers.arxiv_1610_05620.collinearTripleCount_eq_sum_prodDiffCount_sq`,
  `Papers.arxiv_1610_05620.sum_div_card_prodDiffSupport_le_collinearTripleCount`.

## Source correspondence

Corresponds to `Col_Tri_v2.tex`, Section 1 (lines 88–126) and
Notation (lines 175–177):
- Ordered collinear triples $T(A)$, collinear quadruples $Q(A)$, and the Cartesian-product line
  incidence function $i(\ell)$ (`Col_Tri_v2.tex`, lines 96–101, 176).
- Horizontal and vertical line contributions $2 |A|^4$ and the oblique slope equation Eq. (1)
  (`Col_Tri_v2.tex`, lines 103–106).
- Product-of-differences representation $f_{a_1, a_3}(x)$, support cardinality, exact second-moment
  identity $T(A) = \sum_{a_1, a_3 \in A} \sum_x f_{a_1, a_3}(x)^2$, and Cauchy–Schwarz lower bound
  (`Col_Tri_v2.tex`, lines 110–124).

## Formalization Notes

In `arXiv:1610.05620v2` (`Col_Tri_v2.tex`, Section 1, lines 99–101), the displayed equations
$T(A) = \sum_\ell i(\ell)^3$ and $Q(A) = \sum_\ell i(\ell)^4$ overcount the $|A|^2$ constant
diagonal tuples $(u, u, u)$ and $(u, u, u, u)$ ($u \in A \times A$): each single point $u \in F^2$
is incident to $|F| + 1$ lines rather than a unique line, so summing $i(\ell)^3$ or $i(\ell)^4$
over all lines counts each constant tuple $|F| + 1$ times instead of once. The exact identities are
$\sum_\ell i(\ell)^3 = T(A) + |F| \cdot |A|^2$ (`lineCubeSum_eq_collinearTripleCount_add`) and
$\sum_\ell i(\ell)^4 = Q(A) + |F| \cdot |A|^2$ (`lineFourthSum_eq_collinearQuadrupleCount_add`),
with concrete prime-field discrepancy illustrated on $A = \{0, 1\} \subseteq \mathbb{F}_3$
(`lineCubeSum_ne_collinearTripleCount_zmod3`). Eliminating lines with $i(\ell) \le 1$ via
$\sum_\ell i(\ell) = (|F| + 1)|A|^2$ yields $T(A) \le |A|^2 + \sum_{i(\ell) \ge 2} i(\ell)^3$
(`collinearTripleCount_le_sq_add_sum_two_le`) and $Q(A) \le |A|^2 + \sum_{i(\ell) \ge 2} i(\ell)^4$
(`collinearQuadrupleCount_le_sq_add_sum_two_le`).
-/

public section

namespace Papers.arxiv_1610_05620

open FiniteFieldIncidence (AffineLine lineFinset lineThrough)

/-! ### 1. Bridge Between Parameterized Planar Lines and Affine Subspaces -/

/-- Embeds an explicitly parameterized planar line `ℓ : FiniteFieldIncidence.AffineLine F` into
`AffineSubspace F (F × F)`, mapping `.vertical x₀` to `line[F, (x₀, 0), (x₀, 1)]` and
`.nonVertical m b` to `line[F, (0, b), (1, m + b)]`. -/
def toAffineSubspace {F : Type*} [Field F] : AffineLine F → AffineSubspace F (F × F)
  | .vertical x₀ => line[F, (x₀, 0), (x₀, 1)]
  | .nonVertical m b => line[F, (0, b), (1, m + b)]

/-- Definitional expansion of `toAffineSubspace`. -/
theorem toAffineSubspace_def {F : Type*} [Field F] (ℓ : AffineLine F) :
    toAffineSubspace ℓ = match ℓ with
      | .vertical x₀ => line[F, (x₀, 0), (x₀, 1)]
      | .nonVertical m b => line[F, (0, b), (1, m + b)] := by rfl

/-- Evaluation of `toAffineSubspace` on `.vertical x₀`. -/
theorem toAffineSubspace_vertical {F : Type*} [Field F] (x₀ : F) :
    toAffineSubspace (.vertical x₀ : AffineLine F) = line[F, (x₀, 0), (x₀, 1)] := by rfl

/-- Evaluation of `toAffineSubspace` on `.nonVertical m b`. -/
theorem toAffineSubspace_nonVertical {F : Type*} [Field F] (m b : F) :
    toAffineSubspace (.nonVertical m b : AffineLine F) = line[F, (0, b), (1, m + b)] := by rfl

/-- Every parameterized line `ℓ : FiniteFieldIncidence.AffineLine F` embeds as an affine line. -/
theorem isAffineLine_toAffineSubspace {F : Type*} [Field F] (ℓ : AffineLine F) :
    (toAffineSubspace ℓ).IsAffineLine := by
  cases ℓ with
  | vertical x₀ =>
    exact AffineSubspace.isAffineLine_affineSpan_pair fun h ↦ zero_ne_one (Prod.mk.inj h).2
  | nonVertical m b =>
    exact AffineSubspace.isAffineLine_affineSpan_pair fun h ↦ zero_ne_one (Prod.mk.inj h).1

/-- Point membership in `toAffineSubspace ℓ` agrees with `FiniteFieldIncidence.AffineLine.mem`. -/
@[simp, grind =]
theorem mem_toAffineSubspace_iff {F : Type*} [Field F] {p : F × F} {ℓ : AffineLine F} :
    p ∈ toAffineSubspace ℓ ↔ AffineLine.mem p ℓ := by
  cases ℓ with
  | vertical x₀ =>
    rw [toAffineSubspace_vertical, mem_affineSpan_pair_iff_exists_lineMap_eq,
      AffineLine.mem_vertical]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hp ↦ ⟨p.2, by ext <;> simp [AffineMap.lineMap_apply, hp]⟩⟩
    have h1 := congrArg Prod.fst hr.symm
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.fst_sub,
      Prod.smul_fst, smul_eq_mul, sub_self, mul_zero, zero_add] at h1
    exact h1
  | nonVertical m b =>
    rw [toAffineSubspace_nonVertical, mem_affineSpan_pair_iff_exists_lineMap_eq,
      AffineLine.mem_nonVertical]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hp ↦ ⟨p.1, by ext <;> simp [AffineMap.lineMap_apply, hp]; ring⟩⟩
    have h1 := congrArg Prod.fst hr.symm
    have h2 := congrArg Prod.snd hr.symm
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero, mul_one,
      add_zero, add_sub_cancel_right] at h1 h2
    rw [h2, h1]; ring

/-- The affine-subspace embedding `toAffineSubspace` is injective. -/
theorem toAffineSubspace_injective {F : Type*} [Field F] :
    Function.Injective (toAffineSubspace (F := F)) := by
  intro ℓ₁ ℓ₂ h
  have hmem : ∀ p : F × F, AffineLine.mem p ℓ₁ ↔ AffineLine.mem p ℓ₂ :=
    fun p ↦ by rw [← mem_toAffineSubspace_iff, ← mem_toAffineSubspace_iff, h]
  cases ℓ₁ with
  | vertical x₀ =>
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).2)
      rfl rfl ((hmem (x₀, 0)).mp rfl) ((hmem (x₀, 1)).mp rfl)
  | nonVertical m b =>
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).1)
      (by simp) (by simp) ((hmem (0, b)).mp (by simp)) ((hmem (1, m + b)).mp (by simp))

/-- Every affine line `ℓ` in `F × F` equals `toAffineSubspace ℓ₀` for some parameterized `ℓ₀`. -/
theorem exists_toAffineSubspace_eq {F : Type*} [Field F] {ℓ : AffineSubspace F (F × F)}
    (hℓ : ℓ.IsAffineLine) : ∃ ℓ₀ : AffineLine F, toAffineSubspace ℓ₀ = ℓ := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := hℓ
  exact ⟨lineThrough x y, (isAffineLine_toAffineSubspace _).eq_affineSpan_pair hxy
    (mem_toAffineSubspace_iff.mpr (FiniteFieldIncidence.left_mem_lineThrough x y))
    (mem_toAffineSubspace_iff.mpr (FiniteFieldIncidence.right_mem_lineThrough x y))⟩

/-- Canonical equivalence between `FiniteFieldIncidence.AffineLine F` and
`{ℓ : AffineSubspace F (F × F) // ℓ.IsAffineLine}`. -/
noncomputable def affineLineEquiv (F : Type*) [Field F] :
    AffineLine F ≃ {ℓ : AffineSubspace F (F × F) // ℓ.IsAffineLine} :=
  Equiv.ofBijective (fun ℓ ↦ ⟨toAffineSubspace ℓ, isAffineLine_toAffineSubspace ℓ⟩)
    ⟨fun _ _ h ↦ toAffineSubspace_injective (Subtype.mk.inj h),
      fun ⟨_, hℓ⟩ ↦ let ⟨ℓ₀, h₀⟩ := exists_toAffineSubspace_eq hℓ; ⟨ℓ₀, Subtype.ext h₀⟩⟩

/-- Definitional characterization of `affineLineEquiv` via `Equiv.ofBijective`. -/
theorem affineLineEquiv_def (F : Type*) [Field F] :
    affineLineEquiv F =
      Equiv.ofBijective (fun ℓ ↦ ⟨toAffineSubspace ℓ, isAffineLine_toAffineSubspace ℓ⟩)
        ⟨fun _ _ h ↦ toAffineSubspace_injective (Subtype.mk.inj h),
          fun ⟨_, hℓ⟩ ↦
            let ⟨ℓ₀, h₀⟩ := exists_toAffineSubspace_eq hℓ; ⟨ℓ₀, Subtype.ext h₀⟩⟩ := by rfl

/-- Coercing `affineLineEquiv F ℓ` to `AffineSubspace F (F × F)` yields `toAffineSubspace ℓ`. -/
@[simp]
theorem coe_affineLineEquiv {F : Type*} [Field F] (ℓ : AffineLine F) :
    ((affineLineEquiv F ℓ : {ℓ : AffineSubspace F (F × F) // ℓ.IsAffineLine}) :
      AffineSubspace F (F × F)) = toAffineSubspace ℓ := by rfl

/-- Applying `toAffineSubspace` to `(affineLineEquiv F).symm ℓ` recovers `ℓ.1`. -/
@[simp]
theorem toAffineSubspace_affineLineEquiv_symm {F : Type*} [Field F]
    (ℓ : {ℓ : AffineSubspace F (F × F) // ℓ.IsAffineLine}) :
    toAffineSubspace ((affineLineEquiv F).symm ℓ) = ℓ.1 :=
  congrArg Subtype.val ((affineLineEquiv F).apply_symm_apply ℓ)

/-- Point membership in `(affineLineEquiv F).symm ℓ` agrees with membership in `ℓ`. -/
@[simp]
theorem mem_affineLineEquiv_symm_iff {F : Type*} [Field F] {p : F × F}
    (ℓ : {ℓ : AffineSubspace F (F × F) // ℓ.IsAffineLine}) :
    AffineLine.mem p ((affineLineEquiv F).symm ℓ) ↔ p ∈ (ℓ : AffineSubspace F (F × F)) := by
  rw [← mem_toAffineSubspace_iff, toAffineSubspace_affineLineEquiv_symm]

/-- The finite set of all affine lines in the finite affine plane `F × F`. -/
noncomputable def allLines (F : Type*) [Field F] [Fintype F] : Finset (AffineSubspace F (F × F)) :=
  Finset.univ.map ⟨toAffineSubspace, toAffineSubspace_injective⟩

/-- Definitional expansion of `allLines`. -/
theorem allLines_def (F : Type*) [Field F] [Fintype F] :
    allLines F = Finset.univ.map ⟨toAffineSubspace, toAffineSubspace_injective⟩ := by rfl

/-- An affine subspace of `F × F` belongs to `allLines F` if and only if it is an affine line. -/
@[simp, grind =]
theorem mem_allLines_iff {F : Type*} [Field F] [Fintype F] {ℓ : AffineSubspace F (F × F)} :
    ℓ ∈ allLines F ↔ ℓ.IsAffineLine := by
  simp only [allLines, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨ℓ₀, h⟩ ↦ h ▸ isAffineLine_toAffineSubspace ℓ₀, exists_toAffineSubspace_eq⟩

/-- The finite affine plane `F × F` contains exactly `|F| ^ 2 + |F|` affine lines. -/
@[simp]
theorem card_allLines (F : Type*) [Field F] [Fintype F] :
    (allLines F).card = Fintype.card F ^ 2 + Fintype.card F := by
  rw [allLines, Finset.card_map, Finset.card_univ, FiniteFieldIncidence.card_affineLine]

/-- Every point `p : F × F` lies on exactly `|F| + 1` affine lines in `allLines F`. -/
theorem card_lines_through_point {F : Type*} [Field F] [Fintype F] (p : F × F)
    [DecidablePred fun ℓ : AffineSubspace F (F × F) ↦ p ∈ ℓ] :
    ((allLines F).filter fun ℓ ↦ p ∈ ℓ).card = Fintype.card F + 1 := by
  classical
  have hmap : ((allLines F).filter fun ℓ ↦ p ∈ ℓ) =
      (Finset.univ.filter fun ℓ₀ : AffineLine F ↦ AffineLine.mem p ℓ₀).map
        ⟨toAffineSubspace, toAffineSubspace_injective⟩ := by
    ext ℓ
    simp only [Finset.mem_filter, allLines, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨⟨ℓ₀, h⟩, hp⟩ ↦ ⟨ℓ₀, mem_toAffineSubspace_iff.mp (h ▸ hp), h⟩,
      fun ⟨ℓ₀, hp, h⟩ ↦ ⟨⟨ℓ₀, h⟩, h ▸ mem_toAffineSubspace_iff.mpr hp⟩⟩
  rw [hmap, Finset.card_map, FiniteFieldIncidence.card_lines_through]

/-- Two distinct points `p ≠ q` in `F × F` lie on a unique line in `allLines F`. -/
theorem existsUnique_mem_allLines_of_ne {F : Type*} [Field F] [Fintype F] {p q : F × F}
    (hpq : p ≠ q) : ∃! ℓ : AffineSubspace F (F × F), ℓ ∈ allLines F ∧ p ∈ ℓ ∧ q ∈ ℓ :=
  ⟨line[F, p, q],
    ⟨mem_allLines_iff.mpr (AffineSubspace.isAffineLine_affineSpan_pair hpq),
      left_mem_affineSpan_pair F p q, right_mem_affineSpan_pair F p q⟩,
    fun _ ⟨hℓ, hp, hq⟩ ↦ (mem_allLines_iff.mp hℓ).eq_affineSpan_pair hpq hp hq⟩

/-- Two distinct points `p ≠ q` in `F × F` lie on exactly one line in `allLines F`. -/
theorem card_lines_through_pair_of_ne {F : Type*} [Field F] [Fintype F] {p q : F × F}
    (hpq : p ≠ q) [DecidablePred fun ℓ : AffineSubspace F (F × F) ↦ p ∈ ℓ ∧ q ∈ ℓ] :
    ((allLines F).filter fun ℓ ↦ p ∈ ℓ ∧ q ∈ ℓ).card = 1 := by
  have hsing : ((allLines F).filter fun ℓ ↦ p ∈ ℓ ∧ q ∈ ℓ) = {line[F, p, q]} := by
    ext ℓ; simp only [Finset.mem_filter, mem_allLines_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hℓ, hp, hq⟩ ↦ hℓ.eq_affineSpan_pair hpq hp hq, fun h ↦
      h ▸ ⟨AffineSubspace.isAffineLine_affineSpan_pair hpq,
        left_mem_affineSpan_pair F p q, right_mem_affineSpan_pair F p q⟩⟩
  rw [hsing, Finset.card_singleton]

/-! ### 2. Cartesian-Product Line Incidence Function -/

/-- Number of points of `A ×ˢ A` incident to `ℓ`, formalizing
$i_A(\ell) = |(A \times A) \cap \ell|$. -/
noncomputable def lineIncidenceCount {F : Type*} [Ring F] (A : Finset F)
    (ℓ : AffineSubspace F (F × F)) : ℕ := by
  classical exact ((A ×ˢ A).filter (· ∈ ℓ)).card

/-- Definitional expansion of `lineIncidenceCount` under a decidable membership predicate. -/
theorem lineIncidenceCount_def {F : Type*} [Ring F] (A : Finset F)
    (ℓ : AffineSubspace F (F × F)) [DecidablePred (· ∈ ℓ)] :
    lineIncidenceCount A ℓ = ((A ×ˢ A).filter (· ∈ ℓ)).card := by
  unfold lineIncidenceCount; congr 1; ext p; simp

/-- The Cartesian-product incidence count of the empty set on any affine subspace is zero. -/
@[simp, grind =]
theorem lineIncidenceCount_empty {F : Type*} [Ring F] (ℓ : AffineSubspace F (F × F)) :
    lineIncidenceCount (∅ : Finset F) ℓ = 0 := by classical simp [lineIncidenceCount_def]

/-- Monotonicity of `lineIncidenceCount` in the coordinate set `A`. -/
theorem lineIncidenceCount_mono {F : Type*} [Ring F] {A B : Finset F} (hAB : A ⊆ B)
    (ℓ : AffineSubspace F (F × F)) : lineIncidenceCount A ℓ ≤ lineIncidenceCount B ℓ := by
  classical
  rw [lineIncidenceCount_def, lineIncidenceCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hAB hAB))

/-- Point–line incidences between `A ×ˢ A` and `L` equal `∑ ℓ ∈ L, lineIncidenceCount A ℓ`. -/
theorem pointLineIncidences_eq_sum_lineIncidenceCount {F : Type*} [Ring F] (A : Finset F)
    (L : Finset (AffineSubspace F (F × F))) :
    AffineSubspace.pointLineIncidences (A ×ˢ A) L = ∑ ℓ ∈ L, lineIncidenceCount A ℓ := by
  classical
  rw [AffineSubspace.pointLineIncidences_eq_sum_lines]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (lineIncidenceCount_def A ℓ).symm

/-- First-moment identity: summing `lineIncidenceCount A ℓ` over `allLines F` equals
`(|F| + 1) * |A| ^ 2`. -/
theorem sum_allLines_lineIncidenceCount {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ = (Fintype.card F + 1) * A.card ^ 2 := by
  classical
  rw [← pointLineIncidences_eq_sum_lineIncidenceCount,
    AffineSubspace.pointLineIncidences_eq_sum_points]
  calc ∑ p ∈ A ×ˢ A, ((allLines F).filter fun ℓ ↦ p ∈ ℓ).card
      = ∑ _p ∈ A ×ˢ A, (Fintype.card F + 1) :=
        Finset.sum_congr rfl fun p _ ↦ card_lines_through_point p
    _ = (Fintype.card F + 1) * A.card ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq, mul_comm]

/-- On `toAffineSubspace ℓ`, `lineIncidenceCount A` equals `|((A ×ˢ A) ∩ lineFinset ℓ)|`. -/
theorem lineIncidenceCount_toAffineSubspace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (ℓ : AffineLine F) :
    lineIncidenceCount A (toAffineSubspace ℓ) = ((A ×ˢ A) ∩ lineFinset ℓ).card := by
  classical rw [lineIncidenceCount_def]; congr 1; ext p; simp

/-- Pulls back a finite family `L` of affine lines in `AffineSubspace F (F × F)` to an equinumerous
family `L₀` in `FiniteFieldIncidence.AffineLine F` preserving incidences with `A ×ˢ A`. -/
theorem pointLineIncidences_eq_ffi {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (L : Finset (AffineSubspace F (F × F))) (hL : ∀ ℓ ∈ L, ℓ.IsAffineLine) :
    ∃ L₀ : Finset (AffineLine F),
      L₀.card = L.card ∧
      AffineSubspace.pointLineIncidences (A ×ˢ A) L =
        FiniteFieldIncidence.pointLineIncidences (A ×ˢ A) L₀ ∧
      ∀ ℓ₀ ∈ L₀,
        ((A ×ˢ A) ∩ lineFinset ℓ₀).card = lineIncidenceCount A (toAffineSubspace ℓ₀) ∧
        toAffineSubspace ℓ₀ ∈ L := by
  classical
  let L₀ : Finset (AffineLine F) := Finset.univ.filter fun ℓ₀ ↦ toAffineSubspace ℓ₀ ∈ L
  have hmap : L = L₀.map ⟨toAffineSubspace, toAffineSubspace_injective⟩ := by
    ext ℓ
    simp only [L₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hmem ↦ let ⟨ℓ₀, h₀⟩ := exists_toAffineSubspace_eq (hL ℓ hmem); ⟨ℓ₀, h₀ ▸ hmem, h₀⟩,
      fun ⟨_, hmem, heq⟩ ↦ heq ▸ hmem⟩
  refine ⟨L₀, by rw [hmap, Finset.card_map], ?_, fun ℓ₀ hℓ₀ ↦
    ⟨(lineIncidenceCount_toAffineSubspace A ℓ₀).symm, (Finset.mem_filter.mp hℓ₀).2⟩⟩
  rw [pointLineIncidences_eq_sum_lineIncidenceCount, hmap, Finset.sum_map,
    FiniteFieldIncidence.pointLineIncidences_def]
  exact Finset.sum_congr rfl fun ℓ₀ _ ↦ lineIncidenceCount_toAffineSubspace A ℓ₀

/-- Every affine line in `F × F` contains at most `|A|` points of the Cartesian product `A ×ˢ A`. -/
theorem lineIncidenceCount_le_card {F : Type*} [Field F] (A : Finset F)
    {ℓ : AffineSubspace F (F × F)} (hℓ : ℓ.IsAffineLine) :
    lineIncidenceCount A ℓ ≤ A.card := by
  classical
  obtain ⟨ℓ₀, rfl⟩ := exists_toAffineSubspace_eq hℓ
  rw [lineIncidenceCount_def]
  cases ℓ₀ with
  | vertical x₀ =>
    refine Finset.card_le_card_of_injOn Prod.snd
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2) fun p hp q hq hsnd ↦ ?_
    have hp1 : p.1 = x₀ := mem_toAffineSubspace_iff.mp (Finset.mem_filter.mp hp).2
    have hq1 : q.1 = x₀ := mem_toAffineSubspace_iff.mp (Finset.mem_filter.mp hq).2
    exact Prod.ext (hp1.trans hq1.symm) hsnd
  | nonVertical m b =>
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) fun p hp q hq hfst ↦ ?_
    have hp2 : p.2 = m * p.1 + b := mem_toAffineSubspace_iff.mp (Finset.mem_filter.mp hp).2
    have hq2 : q.2 = m * q.1 + b := mem_toAffineSubspace_iff.mp (Finset.mem_filter.mp hq).2
    exact Prod.ext hfst (by rw [hp2, hq2, hfst])

/-! ### 3. Collinear Triples, Collinear Quadruples, and Line-Moment Identities -/

/-- Ordered collinear triples `(u, v, w)` in `(A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)` lying on a common
affine line in `F × F`. -/
noncomputable def collinearTriples {F : Type*} [Field F] (A : Finset F) :
    Finset ((F × F) × (F × F) × (F × F)) := by
  classical
  exact ((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t ↦
    ∃ ℓ : AffineSubspace F (F × F), ℓ.IsAffineLine ∧ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ

/-- Definitional expansion of `collinearTriples`. -/
theorem collinearTriples_def {F : Type*} [Field F] (A : Finset F)
    [DecidablePred fun t : (F × F) × (F × F) × (F × F) ↦
      ∃ ℓ : AffineSubspace F (F × F), ℓ.IsAffineLine ∧ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ] :
    collinearTriples A = ((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t ↦
      ∃ ℓ : AffineSubspace F (F × F), ℓ.IsAffineLine ∧ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ := by
  unfold collinearTriples; ext t; simp

/-- Number $T(A)$ of ordered collinear triples in `A ×ˢ A`. -/
noncomputable def collinearTripleCount {F : Type*} [Field F] (A : Finset F) : ℕ :=
  (collinearTriples A).card

/-- Definitional expansion of `collinearTripleCount`. -/
theorem collinearTripleCount_def {F : Type*} [Field F] (A : Finset F) :
    collinearTripleCount A = (collinearTriples A).card := by rfl

/-- The empty coordinate set has no collinear triples. -/
@[simp, grind =]
theorem collinearTriples_empty {F : Type*} [Field F] :
    collinearTriples (∅ : Finset F) = ∅ := by classical simp [collinearTriples_def]

/-- The collinear triple count of the empty set is zero. -/
@[simp, grind =]
theorem collinearTripleCount_empty {F : Type*} [Field F] :
    collinearTripleCount (∅ : Finset F) = 0 := by simp [collinearTripleCount]

/-- Ordered collinear quadruples `(p₁, p₂, p₃, p₄)` in `A ×ˢ A` lying on a common affine line. -/
noncomputable def collinearQuadruples {F : Type*} [Field F] (A : Finset F) :
    Finset ((F × F) × (F × F) × (F × F) × (F × F)) := by
  classical
  exact ((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
    ∃ ℓ : AffineSubspace F (F × F),
      ℓ.IsAffineLine ∧ q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ

/-- Definitional expansion of `collinearQuadruples`. -/
theorem collinearQuadruples_def {F : Type*} [Field F] (A : Finset F)
    [DecidablePred fun q : (F × F) × (F × F) × (F × F) × (F × F) ↦
      ∃ ℓ : AffineSubspace F (F × F),
        ℓ.IsAffineLine ∧ q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ] :
    collinearQuadruples A =
      ((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
        ∃ ℓ : AffineSubspace F (F × F),
          ℓ.IsAffineLine ∧ q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ := by
  unfold collinearQuadruples; ext q; simp

/-- Number $Q(A)$ of ordered collinear quadruples in `A ×ˢ A`. -/
noncomputable def collinearQuadrupleCount {F : Type*} [Field F] (A : Finset F) : ℕ :=
  (collinearQuadruples A).card

/-- Definitional expansion of `collinearQuadrupleCount`. -/
theorem collinearQuadrupleCount_def {F : Type*} [Field F] (A : Finset F) :
    collinearQuadrupleCount A = (collinearQuadruples A).card := by rfl

/-- The empty coordinate set has no collinear quadruples. -/
@[simp, grind =]
theorem collinearQuadruples_empty {F : Type*} [Field F] :
    collinearQuadruples (∅ : Finset F) = ∅ := by classical simp [collinearQuadruples_def]

/-- The collinear quadruple count of the empty set is zero. -/
@[simp, grind =]
theorem collinearQuadrupleCount_empty {F : Type*} [Field F] :
    collinearQuadrupleCount (∅ : Finset F) = 0 := by simp [collinearQuadrupleCount]

private lemma exists_isAffineLine_superset_iff_collinear {F : Type*} [Field F] {s : Set (F × F)} :
    (∃ ℓ : AffineSubspace F (F × F), ℓ.IsAffineLine ∧ s ⊆ ℓ) ↔ Collinear F s := by
  refine ⟨fun ⟨ℓ, hℓ, hs⟩ ↦ hℓ.collinear.subset hs, fun hcol ↦ ?_⟩
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd s).mp hcol
  by_cases hv1 : v.1 = 0
  · refine ⟨toAffineSubspace (.vertical p₀.1), isAffineLine_toAffineSubspace _, fun p hp ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hv p hp; simp [hv1]
  · let m : F := v.2 / v.1
    refine ⟨toAffineSubspace (.nonVertical m (p₀.2 - m * p₀.1)),
      isAffineLine_toAffineSubspace _, fun p hp ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hv p hp
    simp only [SetLike.mem_coe, mem_toAffineSubspace_iff, AffineLine.mem_nonVertical, vadd_eq_add,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, m]
    field_simp [hv1]; ring

/-- Three planar points `u, v, w : F × F` lie on a common affine line if and only if `{u, v, w}` is
collinear over `F`. -/
theorem exists_isAffineLine_triple_iff_collinear {F : Type*} [Field F] {u v w : F × F} :
    (∃ ℓ : AffineSubspace F (F × F), ℓ.IsAffineLine ∧ u ∈ ℓ ∧ v ∈ ℓ ∧ w ∈ ℓ) ↔
      Collinear F ({u, v, w} : Set (F × F)) := by
  rw [← exists_isAffineLine_superset_iff_collinear]; simp [Set.insert_subset_iff]

/-- Four planar points `p₁, p₂, p₃, p₄ : F × F` lie on a common affine line if and only if
`{p₁, p₂, p₃, p₄}` is collinear over `F`. -/
theorem exists_isAffineLine_quadruple_iff_collinear {F : Type*} [Field F]
    {p₁ p₂ p₃ p₄ : F × F} :
    (∃ ℓ : AffineSubspace F (F × F),
        ℓ.IsAffineLine ∧ p₁ ∈ ℓ ∧ p₂ ∈ ℓ ∧ p₃ ∈ ℓ ∧ p₄ ∈ ℓ) ↔
      Collinear F ({p₁, p₂, p₃, p₄} : Set (F × F)) := by
  rw [← exists_isAffineLine_superset_iff_collinear]; simp [Set.insert_subset_iff]

private lemma mem_triple_product {α : Type*} {s : Finset α} {t : α × α × α} :
    t ∈ s ×ˢ s ×ˢ s ↔ t.1 ∈ s ∧ t.2.1 ∈ s ∧ t.2.2 ∈ s := by simp

private lemma mem_quad_product {α : Type*} {s : Finset α} {q : α × α × α × α} :
    q ∈ s ×ˢ s ×ˢ s ×ˢ s ↔ q.1 ∈ s ∧ q.2.1 ∈ s ∧ q.2.2.1 ∈ s ∧ q.2.2.2 ∈ s := by simp

/-- Membership in `collinearTriples A` characterized via `Collinear F`. -/
@[simp, grind =]
theorem mem_collinearTriples_iff {F : Type*} [Field F] {A : Finset F}
    {t : (F × F) × (F × F) × (F × F)} :
    t ∈ collinearTriples A ↔
      t.1 ∈ A ×ˢ A ∧ t.2.1 ∈ A ×ˢ A ∧ t.2.2 ∈ A ×ˢ A ∧
        Collinear F ({t.1, t.2.1, t.2.2} : Set (F × F)) := by
  classical
  rw [collinearTriples_def, Finset.mem_filter, mem_triple_product,
    exists_isAffineLine_triple_iff_collinear, and_assoc, and_assoc]

/-- Membership in `collinearQuadruples A` characterized via `Collinear F`. -/
@[simp, grind =]
theorem mem_collinearQuadruples_iff {F : Type*} [Field F] {A : Finset F}
    {q : (F × F) × (F × F) × (F × F) × (F × F)} :
    q ∈ collinearQuadruples A ↔
      q.1 ∈ A ×ˢ A ∧ q.2.1 ∈ A ×ˢ A ∧ q.2.2.1 ∈ A ×ˢ A ∧ q.2.2.2 ∈ A ×ˢ A ∧
        Collinear F ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set (F × F)) := by
  classical
  rw [collinearQuadruples_def, Finset.mem_filter, mem_quad_product,
    exists_isAffineLine_quadruple_iff_collinear, and_assoc, and_assoc, and_assoc]

private lemma exists_line_of_det_of_fst_ne {F : Type*} [Field F] {u v w : F × F}
    (hv1 : v.1 ≠ u.1) (hdet : (v.1 - u.1) * (w.2 - u.2) = (w.1 - u.1) * (v.2 - u.2)) :
    ∃ ℓ : AffineSubspace F (F × F), ℓ.IsAffineLine ∧ u ∈ ℓ ∧ v ∈ ℓ ∧ w ∈ ℓ := by
  have hne : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr hv1
  let m : F := (v.2 - u.2) / (v.1 - u.1)
  refine ⟨toAffineSubspace (.nonVertical m (u.2 - m * u.1)), isAffineLine_toAffineSubspace _,
    by simp, ?_, ?_⟩
  · simp only [mem_toAffineSubspace_iff, AffineLine.mem_nonVertical, m]; field_simp [hne]; ring
  · simp only [mem_toAffineSubspace_iff, AffineLine.mem_nonVertical, m]
    field_simp [hne]; linear_combination hdet

/-- Determinant criterion for planar collinearity: `{u, v, w} ⊆ F × F` is collinear over `F` if and
only if `(v.1 - u.1) * (w.2 - u.2) = (w.1 - u.1) * (v.2 - u.2)`. -/
theorem collinear_triple_iff_det {F : Type*} [Field F] {u v w : F × F} :
    Collinear F ({u, v, w} : Set (F × F)) ↔
      (v.1 - u.1) * (w.2 - u.2) = (w.1 - u.1) * (v.2 - u.2) := by
  rw [← exists_isAffineLine_triple_iff_collinear]
  refine ⟨?_, fun hdet ↦ ?_⟩
  · rintro ⟨ℓ, hℓ, hu, hv, hw⟩
    obtain ⟨ℓ₀, rfl⟩ := exists_toAffineSubspace_eq hℓ
    rw [mem_toAffineSubspace_iff] at hu hv hw
    cases ℓ₀ with
    | vertical x₀ => simp only [AffineLine.mem_vertical] at hu hv hw; simp [hu, hv, hw]
    | nonVertical m b => simp only [AffineLine.mem_nonVertical] at hu hv hw; rw [hu, hv, hw]; ring
  · by_cases hv1 : v.1 = u.1
    · by_cases hw1 : w.1 = u.1
      · exact ⟨toAffineSubspace (.vertical u.1), isAffineLine_toAffineSubspace _,
          by simp [hv1, hw1]⟩
      · obtain ⟨ℓ, hℓ, hu, hw, hv⟩ := exists_line_of_det_of_fst_ne hw1 hdet.symm
        exact ⟨ℓ, hℓ, hu, hv, hw⟩
    · exact exists_line_of_det_of_fst_ne hv1 hdet

/-- Third moment $\sum_\ell i_A(\ell)^3$ of Cartesian-product line incidences over `allLines F`. -/
noncomputable def lineCubeSum {F : Type*} [Field F] [Fintype F] (A : Finset F) : ℕ :=
  ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 3

/-- Definitional expansion of `lineCubeSum`. -/
theorem lineCubeSum_def {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    lineCubeSum A = ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 3 := by rfl

/-- The third line-incidence moment of the empty set is zero. -/
@[simp, grind =]
theorem lineCubeSum_empty {F : Type*} [Field F] [Fintype F] :
    lineCubeSum (∅ : Finset F) = 0 := by simp [lineCubeSum]

/-- Fourth moment $\sum_\ell i_A(\ell)^4$ of Cartesian-product line incidences over `allLines F`. -/
noncomputable def lineFourthSum {F : Type*} [Field F] [Fintype F] (A : Finset F) : ℕ :=
  ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 4

/-- Definitional expansion of `lineFourthSum`. -/
theorem lineFourthSum_def {F : Type*} [Field F] [Fintype F] (A : Finset F) :
    lineFourthSum A = ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 4 := by rfl

/-- The fourth line-incidence moment of the empty set is zero. -/
@[simp, grind =]
theorem lineFourthSum_empty {F : Type*} [Field F] [Fintype F] :
    lineFourthSum (∅ : Finset F) = 0 := by simp [lineFourthSum]

private lemma card_allLines_filter_subset_eq {F : Type*} [Field F] [Fintype F]
    (x₀ : F × F) (S : Set (F × F)) (hx₀ : x₀ ∈ S) {P : AffineSubspace F (F × F) → Prop}
    {diag : Prop} [DecidablePred P] [Decidable ((allLines F).filter P).Nonempty] [Decidable diag]
    (hP : ∀ ℓ : AffineSubspace F (F × F), P ℓ ↔ S ⊆ (ℓ : Set (F × F)))
    (hdiag : diag ↔ ∀ y ∈ S, y = x₀) :
    ((allLines F).filter P).card =
      (if ((allLines F).filter P).Nonempty then 1 else 0) +
        (if diag then Fintype.card F else 0) := by
  classical
  by_cases hd : diag
  · have hall : ∀ y ∈ S, y = x₀ := hdiag.mp hd
    have hfilt : (allLines F).filter P = (allLines F).filter (x₀ ∈ ·) := by
      ext ℓ; simp only [Finset.mem_filter, hP]
      exact ⟨fun ⟨hℓ, hS⟩ ↦ ⟨hℓ, hS hx₀⟩, fun ⟨hℓ, hx⟩ ↦ ⟨hℓ, fun y hy ↦ (hall y hy) ▸ hx⟩⟩
    have hcard : ((allLines F).filter P).card = Fintype.card F + 1 := by
      rw [hfilt]; exact card_lines_through_point (F := F) x₀
    have hne : ((allLines F).filter P).Nonempty := Finset.card_pos.mp (by omega)
    split_ifs; omega
  · simp only [hd, ↓reduceIte, add_zero]
    have hny : ∃ y ∈ S, y ≠ x₀ := by have h := mt hdiag.mpr hd; push Not at h; exact h
    obtain ⟨y, hy, hyx⟩ := hny
    have hle : ((allLines F).filter P).card ≤ 1 := Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ ↦ by
      simp only [Finset.mem_filter, mem_allLines_iff, hP] at h₁ h₂
      exact h₁.1.eq_of_mem h₂.1 hyx (h₁.2 hy) (h₁.2 hx₀) (h₂.2 hy) (h₂.2 hx₀)
    split_ifs with hne
    · have hpos := Finset.card_pos.mpr hne; omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Exact third-moment identity accounting for diagonal overcounting: summing `i_A(ℓ) ^ 3` over all
lines in `F × F` equals `collinearTripleCount A + |F| * |A| ^ 2`, because each constant diagonal
triple `(u, u, u)` lies on `|F| + 1` lines rather than one. -/
theorem lineCubeSum_eq_collinearTripleCount_add {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    lineCubeSum A = collinearTripleCount A + Fintype.card F * A.card ^ 2 := by
  classical
  let P : Finset (F × F) := A ×ˢ A
  let T : Finset ((F × F) × (F × F) × (F × F)) := P ×ˢ P ×ˢ P
  have hcube : lineCubeSum A =
      ∑ t ∈ T, ((allLines F).filter fun ℓ ↦ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ).card := by
    calc lineCubeSum A
        = ∑ ℓ ∈ allLines F, ∑ t ∈ T, if t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ then 1 else 0 :=
          Finset.sum_congr rfl fun ℓ _ ↦ by
            have hprod : ((P.filter (· ∈ ℓ)) ×ˢ (P.filter (· ∈ ℓ)) ×ˢ (P.filter (· ∈ ℓ))) =
                T.filter fun t ↦ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ := by
              ext ⟨u, v, w⟩; simp [P, T, and_assoc, and_left_comm]
            rw [lineIncidenceCount_def, pow_three, ← Finset.card_product, ← Finset.card_product,
              hprod, Finset.card_filter]
      _ = ∑ t ∈ T, ∑ ℓ ∈ allLines F, if t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ then 1 else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter ..).symm
  have htrip : collinearTripleCount A = ∑ t ∈ T,
      if ((allLines F).filter fun ℓ ↦ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ).Nonempty then 1 else 0 := by
    rw [collinearTripleCount, collinearTriples_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun t _ ↦ by
      congr 1; simp only [Finset.Nonempty, Finset.mem_filter, mem_allLines_iff]
  have hpt : ∀ t ∈ T,
      ((allLines F).filter fun ℓ ↦ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ).card =
        (if ((allLines F).filter fun ℓ ↦ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ).Nonempty then 1 else 0) +
          (if t.1 = t.2.1 ∧ t.1 = t.2.2 then Fintype.card F else 0) := fun t _ ↦
    card_allLines_filter_subset_eq t.1 {t.1, t.2.1, t.2.2} (by simp)
      (fun ℓ ↦ by simp [Set.insert_subset_iff]) (by simp [eq_comm])
  have hdiag_card : (T.filter fun t ↦ t.1 = t.2.1 ∧ t.1 = t.2.2).card = A.card ^ 2 := by
    have himg : (T.filter fun t ↦ t.1 = t.2.1 ∧ t.1 = t.2.2) = P.image fun u ↦ (u, u, u) := by
      ext ⟨u, v, w⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hu, _, _⟩, h12, h13⟩ ↦ ⟨u, hu, rfl, h12, h13⟩,
        fun ⟨x, hx, h1, h2, h3⟩ ↦ ⟨⟨h1 ▸ hx, h2 ▸ hx, h3 ▸ hx⟩, h1.symm.trans h2, h1.symm.trans h3⟩⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
      Finset.card_product, sq]
  rw [hcube, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← htrip, ← Finset.sum_filter,
    Finset.sum_const, hdiag_card, smul_eq_mul, mul_comm]

/-- Exact fourth-moment identity accounting for diagonal overcounting: summing `i_A(ℓ) ^ 4` over all
lines in `F × F` equals `collinearQuadrupleCount A + |F| * |A| ^ 2`, because each constant diagonal
quadruple `(u, u, u, u)` lies on `|F| + 1` lines rather than one. -/
theorem lineFourthSum_eq_collinearQuadrupleCount_add {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    lineFourthSum A = collinearQuadrupleCount A + Fintype.card F * A.card ^ 2 := by
  classical
  let P : Finset (F × F) := A ×ˢ A
  let Q : Finset ((F × F) × (F × F) × (F × F) × (F × F)) := P ×ˢ P ×ˢ P ×ˢ P
  have hfourth : lineFourthSum A = ∑ q ∈ Q,
      ((allLines F).filter fun ℓ ↦ q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ).card := by
    calc lineFourthSum A
        = ∑ ℓ ∈ allLines F,
            ∑ q ∈ Q, if q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ then 1 else 0 :=
          Finset.sum_congr rfl fun ℓ _ ↦ by
            have hp4 : ∀ n : ℕ, n ^ 4 = n * (n * (n * n)) := fun n ↦ by ring
            have hprod : ((P.filter (· ∈ ℓ)) ×ˢ (P.filter (· ∈ ℓ)) ×ˢ
                (P.filter (· ∈ ℓ)) ×ˢ (P.filter (· ∈ ℓ))) =
                Q.filter fun q ↦ q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ := by
              ext ⟨p₁, p₂, p₃, p₄⟩; simp [P, Q, and_assoc, and_left_comm]
            rw [lineIncidenceCount_def, hp4, ← Finset.card_product, ← Finset.card_product,
              ← Finset.card_product, hprod, Finset.card_filter]
      _ = ∑ q ∈ Q, ∑ ℓ ∈ allLines F,
            if q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter ..).symm
  have hquad : collinearQuadrupleCount A = ∑ q ∈ Q,
      if ((allLines F).filter fun ℓ ↦
          q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ).Nonempty then 1 else 0 := by
    rw [collinearQuadrupleCount, collinearQuadruples_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun q _ ↦ by
      congr 1; simp only [Finset.Nonempty, Finset.mem_filter, mem_allLines_iff]
  have hpt : ∀ q ∈ Q,
      ((allLines F).filter fun ℓ ↦ q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ).card =
        (if ((allLines F).filter fun ℓ ↦
            q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2.1 ∈ ℓ ∧ q.2.2.2 ∈ ℓ).Nonempty then 1 else 0) +
          (if q.1 = q.2.1 ∧ q.1 = q.2.2.1 ∧ q.1 = q.2.2.2 then Fintype.card F else 0) := fun q _ ↦
    card_allLines_filter_subset_eq q.1 {q.1, q.2.1, q.2.2.1, q.2.2.2} (by simp)
      (fun ℓ ↦ by simp [Set.insert_subset_iff]) (by simp [eq_comm])
  have hdiag_card :
      (Q.filter fun q ↦ q.1 = q.2.1 ∧ q.1 = q.2.2.1 ∧ q.1 = q.2.2.2).card = A.card ^ 2 := by
    have himg : (Q.filter fun q ↦ q.1 = q.2.1 ∧ q.1 = q.2.2.1 ∧ q.1 = q.2.2.2) =
        P.image fun u ↦ (u, u, u, u) := by
      ext ⟨p₁, p₂, p₃, p₄⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hp, _, _, _⟩, h12, h13, h14⟩ ↦ ⟨p₁, hp, rfl, h12, h13, h14⟩,
        fun ⟨x, hx, h1, h2, h3, h4⟩ ↦
          ⟨⟨h1 ▸ hx, h2 ▸ hx, h3 ▸ hx, h4 ▸ hx⟩, h1.symm.trans h2, h1.symm.trans h3,
            h1.symm.trans h4⟩⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
      Finset.card_product, sq]
  rw [hfourth, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← hquad, ← Finset.sum_filter,
    Finset.sum_const, hdiag_card, smul_eq_mul, mul_comm]

private lemma sum_allLines_not_two_le_pow {F : Type*} [Field F] [Fintype F]
    (A : Finset F) {k : ℕ} (hk : k ≠ 0) :
    ∑ ℓ ∈ (allLines F).filter (fun ℓ ↦ ¬ 2 ≤ lineIncidenceCount A ℓ), lineIncidenceCount A ℓ ^ k ≤
      Fintype.card F * A.card ^ 2 + A.card ^ 2 := by
  calc ∑ ℓ ∈ (allLines F).filter (fun ℓ ↦ ¬ 2 ≤ lineIncidenceCount A ℓ), lineIncidenceCount A ℓ ^ k
      = ∑ ℓ ∈ (allLines F).filter (fun ℓ ↦ ¬ 2 ≤ lineIncidenceCount A ℓ), lineIncidenceCount A ℓ :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by
          have hlt : lineIncidenceCount A ℓ < 2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hℓ).2
          interval_cases lineIncidenceCount A ℓ <;> simp [hk]
    _ ≤ ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Fintype.card F * A.card ^ 2 + A.card ^ 2 := by
        rw [sum_allLines_lineIncidenceCount]; ring

/-- Sharp `2`-rich upper bound for collinear triples: `T(A)` is at most `|A| ^ 2` plus the sum of
`i_A(ℓ) ^ 3` over lines meeting `A ×ˢ A` in at least `2` points. -/
theorem collinearTripleCount_le_sq_add_sum_two_le {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    collinearTripleCount A ≤
      A.card ^ 2 +
        ∑ ℓ ∈ (allLines F).filter (fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ),
          lineIncidenceCount A ℓ ^ 3 := by
  have hcube := lineCubeSum_eq_collinearTripleCount_add A
  have hsplit := Finset.sum_filter_add_sum_filter_not (allLines F)
    (fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ) (fun ℓ ↦ lineIncidenceCount A ℓ ^ 3)
  have hlow := sum_allLines_not_two_le_pow A (by decide : 3 ≠ 0)
  rw [lineCubeSum_def, ← hsplit] at hcube; omega

/-- Sharp `2`-rich upper bound for collinear quadruples: `Q(A)` is at most `|A| ^ 2` plus the sum
of `i_A(ℓ) ^ 4` over lines meeting `A ×ˢ A` in at least `2` points. -/
theorem collinearQuadrupleCount_le_sq_add_sum_two_le {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    collinearQuadrupleCount A ≤
      A.card ^ 2 +
        ∑ ℓ ∈ (allLines F).filter (fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ),
          lineIncidenceCount A ℓ ^ 4 := by
  have hfourth := lineFourthSum_eq_collinearQuadrupleCount_add A
  have hsplit := Finset.sum_filter_add_sum_filter_not (allLines F)
    (fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ) (fun ℓ ↦ lineIncidenceCount A ℓ ^ 4)
  have hlow := sum_allLines_not_two_le_pow A (by decide : 4 ≠ 0)
  rw [lineFourthSum_def, ← hsplit] at hfourth; omega

/-! ### 4. Algebraic Slope and Product-of-Differences Representations -/

private theorem horizontal_injective {F : Type*} [Field F] :
    Function.Injective (fun a : F ↦ toAffineSubspace (.nonVertical 0 a)) :=
  fun _ _ h ↦ (AffineLine.nonVertical.inj (toAffineSubspace_injective h)).2

private theorem vertical_injective {F : Type*} [Field F] :
    Function.Injective (fun a : F ↦ toAffineSubspace (.vertical a)) :=
  fun _ _ h ↦ AffineLine.vertical.inj (toAffineSubspace_injective h)

private theorem nonVerticalPair_injective {F : Type*} [Field F] :
    Function.Injective (fun mb : F × F ↦ toAffineSubspace (.nonVertical mb.1 mb.2)) :=
  fun _ _ h ↦ Prod.ext (AffineLine.nonVertical.inj (toAffineSubspace_injective h)).1
    (AffineLine.nonVertical.inj (toAffineSubspace_injective h)).2

/-- The family of `|A|` horizontal lines `y = a` (`a ∈ A`) in `AffineSubspace F (F × F)`. -/
def horizontalLines {F : Type*} [Field F] (A : Finset F) : Finset (AffineSubspace F (F × F)) :=
  A.map ⟨fun a ↦ toAffineSubspace (.nonVertical 0 a), horizontal_injective⟩

/-- The family of `|A|` vertical lines `x = a` (`a ∈ A`) in `AffineSubspace F (F × F)`. -/
def verticalLines {F : Type*} [Field F] (A : Finset F) : Finset (AffineSubspace F (F × F)) :=
  A.map ⟨fun a ↦ toAffineSubspace (.vertical a), vertical_injective⟩

/-- Membership characterization for `horizontalLines A`. -/
@[simp, grind =]
theorem mem_horizontalLines_iff {F : Type*} [Field F] {A : Finset F}
    {ℓ : AffineSubspace F (F × F)} :
    ℓ ∈ horizontalLines A ↔ ∃ a ∈ A, toAffineSubspace (.nonVertical 0 a) = ℓ := by
  simp [horizontalLines]

/-- Membership characterization for `verticalLines A`. -/
@[simp, grind =]
theorem mem_verticalLines_iff {F : Type*} [Field F] {A : Finset F}
    {ℓ : AffineSubspace F (F × F)} :
    ℓ ∈ verticalLines A ↔ ∃ a ∈ A, toAffineSubspace (.vertical a) = ℓ := by
  simp [verticalLines]

/-- `horizontalLines A` has cardinality `|A|`. -/
@[simp]
theorem card_horizontalLines {F : Type*} [Field F] (A : Finset F) :
    (horizontalLines A).card = A.card := Finset.card_map _

/-- `verticalLines A` has cardinality `|A|`. -/
@[simp]
theorem card_verticalLines {F : Type*} [Field F] (A : Finset F) :
    (verticalLines A).card = A.card := Finset.card_map _

/-- Horizontal lines and vertical lines in `F × F` form disjoint families. -/
theorem disjoint_horizontalLines_verticalLines {F : Type*} [Field F] (A B : Finset F) :
    Disjoint (horizontalLines A) (verticalLines B) := by
  rw [Finset.disjoint_left]; intro ℓ h1 h2
  obtain ⟨a, _, rfl⟩ := mem_horizontalLines_iff.mp h1
  obtain ⟨b, _, hb⟩ := mem_verticalLines_iff.mp h2
  exact nomatch toAffineSubspace_injective hb

/-- Every horizontal line `y = a` with `a ∈ A` meets `A ×ˢ A` in `|A|` points. -/
theorem lineIncidenceCount_horizontal_of_mem {F : Type*} [Field F] {A : Finset F} {a : F}
    (ha : a ∈ A) : lineIncidenceCount A (toAffineSubspace (.nonVertical 0 a)) = A.card := by
  classical
  rw [lineIncidenceCount_def]
  have hset : ((A ×ˢ A).filter (· ∈ toAffineSubspace (.nonVertical 0 a))) = A.image (·, a) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, mem_toAffineSubspace_iff,
      AffineLine.mem_nonVertical, zero_mul, zero_add, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hx, _⟩, hy⟩ ↦ ⟨x, hx, rfl, hy.symm⟩,
      fun ⟨z, hz, h1, h2⟩ ↦ ⟨⟨h1 ▸ hz, h2 ▸ ha⟩, h2.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]

private lemma lineIncidenceCount_horizontal_of_notMem {F : Type*} [Field F] {A : Finset F} {b : F}
    (hb : b ∉ A) : lineIncidenceCount A (toAffineSubspace (.nonVertical 0 b)) = 0 := by
  classical
  rw [lineIncidenceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy hmem
  rw [mem_toAffineSubspace_iff, AffineLine.mem_nonVertical, zero_mul, zero_add] at hmem
  exact hb (hmem ▸ (Finset.mem_product.mp hxy).2)

/-- Every vertical line `x = a` with `a ∈ A` meets `A ×ˢ A` in `|A|` points. -/
theorem lineIncidenceCount_vertical_of_mem {F : Type*} [Field F] {A : Finset F} {a : F}
    (ha : a ∈ A) : lineIncidenceCount A (toAffineSubspace (.vertical a)) = A.card := by
  classical
  rw [lineIncidenceCount_def]
  have hset : ((A ×ˢ A).filter (· ∈ toAffineSubspace (.vertical a))) = A.image (a, ·) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, mem_toAffineSubspace_iff,
      AffineLine.mem_vertical, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, hy⟩, hx⟩ ↦ ⟨y, hy, hx.symm, rfl⟩,
      fun ⟨z, hz, h1, h2⟩ ↦ ⟨⟨h1 ▸ ha, h2 ▸ hz⟩, h1.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]

private lemma lineIncidenceCount_vertical_of_notMem {F : Type*} [Field F] {A : Finset F} {x₀ : F}
    (hx₀ : x₀ ∉ A) : lineIncidenceCount A (toAffineSubspace (.vertical x₀)) = 0 := by
  classical
  rw [lineIncidenceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy hmem
  rw [mem_toAffineSubspace_iff, AffineLine.mem_vertical] at hmem
  exact hx₀ (hmem ▸ (Finset.mem_product.mp hxy).1)

private lemma sum_disjUnion_horizontalLines_verticalLines_cube {F : Type*} [Field F]
    (A : Finset F) :
    ∑ ℓ ∈ (horizontalLines A).disjUnion (verticalLines A)
        (disjoint_horizontalLines_verticalLines A A),
      lineIncidenceCount A ℓ ^ 3 = 2 * A.card ^ 4 := by
  rw [Finset.sum_disjUnion, horizontalLines, verticalLines, Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hh :
      ∑ a ∈ A, lineIncidenceCount A (toAffineSubspace (.nonVertical 0 a)) ^ 3 = A.card ^ 4 := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [lineIncidenceCount_horizontal_of_mem ha],
      Finset.sum_const, smul_eq_mul]; ring
  have hv : ∑ a ∈ A, lineIncidenceCount A (toAffineSubspace (.vertical a)) ^ 3 = A.card ^ 4 := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [lineIncidenceCount_vertical_of_mem ha],
      Finset.sum_const, smul_eq_mul]; ring
  rw [hh, hv]; ring

/-- Over a finite field `F`, summing `lineIncidenceCount A ℓ ^ 3` over all horizontal and vertical
lines of `F × F` equals `2 * |A| ^ 4`, matching their contribution to `lineCubeSum A`. -/
theorem sum_horizontal_vertical_lineIncidenceCount_cube {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    ∑ ℓ ∈ (horizontalLines (Finset.univ : Finset F)).disjUnion
        (verticalLines (Finset.univ : Finset F))
        (disjoint_horizontalLines_verticalLines Finset.univ Finset.univ),
      lineIncidenceCount A ℓ ^ 3 = 2 * A.card ^ 4 := by
  classical
  rw [← sum_disjUnion_horizontalLines_verticalLines_cube A]; symm
  refine Finset.sum_subset ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.disjUnion_eq_union, Finset.mem_union, mem_horizontalLines_iff,
      mem_verticalLines_iff] at hℓ ⊢
    rcases hℓ with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
    · exact Or.inl ⟨a, Finset.mem_univ a, rfl⟩
    · exact Or.inr ⟨a, Finset.mem_univ a, rfl⟩
  · intro ℓ hℓ hnot
    simp only [Finset.disjUnion_eq_union, Finset.mem_union, mem_horizontalLines_iff,
      mem_verticalLines_iff, not_or, not_exists, not_and] at hℓ hnot
    rcases hℓ with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
    · rw [lineIncidenceCount_horizontal_of_notMem (fun ha ↦ hnot.1 a ha rfl)]; rfl
    · rw [lineIncidenceCount_vertical_of_notMem (fun ha ↦ hnot.2 a ha rfl)]; rfl

/-- Exact decomposition of `lineCubeSum A` into the `2 * |A| ^ 4` horizontal/vertical contribution
plus the contribution of oblique lines `y = m * x + b` with `m ≠ 0`. -/
theorem lineCubeSum_eq_two_mul_pow_four_add_oblique {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (A : Finset F) :
    lineCubeSum A =
      2 * A.card ^ 4 +
        ∑ mb ∈ (Finset.univ : Finset (F × F)).filter (fun mb ↦ mb.1 ≠ 0),
          lineIncidenceCount A (toAffineSubspace (.nonVertical mb.1 mb.2)) ^ 3 := by
  classical
  let HV := (horizontalLines (Finset.univ : Finset F)).disjUnion
    (verticalLines (Finset.univ : Finset F))
    (disjoint_horizontalLines_verticalLines Finset.univ Finset.univ)
  let OB : Finset (AffineSubspace F (F × F)) :=
    ((Finset.univ : Finset (F × F)).filter (fun mb ↦ mb.1 ≠ 0)).map
      ⟨fun mb ↦ toAffineSubspace (.nonVertical mb.1 mb.2), nonVerticalPair_injective⟩
  have hdisj : Disjoint HV OB := by
    rw [Finset.disjoint_left]; intro ℓ hHV hOB
    simp only [HV, OB, Finset.disjUnion_eq_union, Finset.mem_union, mem_horizontalLines_iff,
      mem_verticalLines_iff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and] at hHV hOB
    obtain ⟨⟨m, b⟩, hm, heq⟩ := hOB
    rcases hHV with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact hm (AffineLine.nonVertical.inj (toAffineSubspace_injective heq)).1
    · exact nomatch toAffineSubspace_injective heq
  have hunion : allLines F = HV.disjUnion OB hdisj := by
    ext ℓ
    simp only [mem_allLines_iff, HV, OB, Finset.disjUnion_eq_union, Finset.mem_union,
      mem_horizontalLines_iff, mem_verticalLines_iff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    refine ⟨fun hℓ ↦ ?_, ?_⟩
    · obtain ⟨ℓ₀, rfl⟩ := exists_toAffineSubspace_eq hℓ
      cases ℓ₀ with
      | vertical x₀ => exact Or.inl (Or.inr ⟨x₀, rfl⟩)
      | nonVertical m b =>
        by_cases hm : m = 0
        · subst hm; exact Or.inl (Or.inl ⟨b, rfl⟩)
        · exact Or.inr ⟨(m, b), hm, rfl⟩
    · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨mb, _, rfl⟩) <;> exact isAffineLine_toAffineSubspace _
  rw [lineCubeSum_def, hunion, Finset.sum_disjUnion,
    sum_horizontal_vertical_lineIncidenceCount_cube, Finset.sum_map]; rfl

/-- An affine subspace `ℓ` of `F × F` is an *oblique line* if it has the form
`toAffineSubspace (.nonVertical m b)` with nonzero slope `m ≠ 0`. -/
def IsObliqueLine {F : Type*} [Field F] (ℓ : AffineSubspace F (F × F)) : Prop :=
  ∃ m b : F, m ≠ 0 ∧ ℓ = toAffineSubspace (.nonVertical m b)

/-- Characterization of oblique lines as affine lines that are neither vertical nor horizontal. -/
theorem isObliqueLine_iff {F : Type*} [Field F] {ℓ : AffineSubspace F (F × F)} :
    IsObliqueLine ℓ ↔
      ℓ.IsAffineLine ∧
        (∀ x₀ : F, ℓ ≠ toAffineSubspace (.vertical x₀)) ∧
        (∀ b : F, ℓ ≠ toAffineSubspace (.nonVertical 0 b)) := by
  refine ⟨?_, fun ⟨hℓ, hnv, hnh⟩ ↦ ?_⟩
  · rintro ⟨m, b, hm, rfl⟩
    refine ⟨isAffineLine_toAffineSubspace _, fun _ h ↦ ?_,
      fun _ h ↦ hm (AffineLine.nonVertical.inj (toAffineSubspace_injective h)).1⟩
    exact nomatch toAffineSubspace_injective h
  · obtain ⟨ℓ₀, rfl⟩ := exists_toAffineSubspace_eq hℓ
    cases ℓ₀ with
    | vertical x₀ => exact (hnv x₀ rfl).elim
    | nonVertical m b => exact ⟨m, b, fun hm ↦ by subst hm; exact hnh b rfl, rfl⟩

/-- The finite set of `6`-tuples `a : Fin 6 → F` with entries `(a₁, a₂, a₃, a₄, a₅, a₆)` in `A`
satisfying `(a₁ - a₂) / (a₃ - a₄) = (a₁ - a₅) / (a₃ - a₆) ≠ 0` with `a₃ - a₄ ≠ 0` and
`a₃ - a₆ ≠ 0`. -/
noncomputable def obliqueSlopeSolutions {F : Type*} [Field F] (A : Finset F) :
    Finset (Fin 6 → F) := by
  classical
  exact (Fintype.piFinset fun _ : Fin 6 ↦ A).filter fun a ↦
    a 2 - a 3 ≠ 0 ∧ a 2 - a 5 ≠ 0 ∧
      (a 0 - a 1) / (a 2 - a 3) = (a 0 - a 4) / (a 2 - a 5) ∧ (a 0 - a 1) / (a 2 - a 3) ≠ 0

/-- Definitional expansion of `obliqueSlopeSolutions` under `[DecidableEq F]`. -/
theorem obliqueSlopeSolutions_def {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    obliqueSlopeSolutions A =
      (Fintype.piFinset fun _ : Fin 6 ↦ A).filter fun a ↦
        a 2 - a 3 ≠ 0 ∧ a 2 - a 5 ≠ 0 ∧
          (a 0 - a 1) / (a 2 - a 3) = (a 0 - a 4) / (a 2 - a 5) ∧
          (a 0 - a 1) / (a 2 - a 3) ≠ 0 := by
  unfold obliqueSlopeSolutions; ext a; simp

/-- Characterization of membership in `obliqueSlopeSolutions A`. -/
@[simp, grind =]
theorem mem_obliqueSlopeSolutions_iff {F : Type*} [Field F] {A : Finset F} {a : Fin 6 → F} :
    a ∈ obliqueSlopeSolutions A ↔
      (∀ i : Fin 6, a i ∈ A) ∧
        a 2 - a 3 ≠ 0 ∧ a 2 - a 5 ≠ 0 ∧
        (a 0 - a 1) / (a 2 - a 3) = (a 0 - a 4) / (a 2 - a 5) ∧
        (a 0 - a 1) / (a 2 - a 3) ≠ 0 := by
  classical rw [obliqueSlopeSolutions_def, Finset.mem_filter, Fintype.mem_piFinset]

/-- Coordinate permutation mapping `a = (a₁, a₂, a₃, a₄, a₅, a₆)` to
`((a₃, a₁), (a₄, a₂), (a₆, a₅))`. -/
def obliqueTupleToTriple {F : Type*} (a : Fin 6 → F) : (F × F) × (F × F) × (F × F) :=
  ((a 2, a 0), (a 3, a 1), (a 5, a 4))

private def tripleToObliqueTuple {F : Type*} (t : (F × F) × (F × F) × (F × F)) : Fin 6 → F
  | 0 => t.1.2 | 1 => t.2.1.2 | 2 => t.1.1 | 3 => t.2.1.1 | 4 => t.2.2.2 | 5 => t.2.2.1

private lemma tripleToObliqueTuple_left_inv {F : Type*} (a : Fin 6 → F) :
    tripleToObliqueTuple (obliqueTupleToTriple a) = a := by funext i; fin_cases i <;> rfl

/-- Exact bijection identity for `obliqueSlopeSolutions A`: `obliqueTupleToTriple` bijects
`obliqueSlopeSolutions A` onto the ordered collinear triples `(u, v, w)` in `A ×ˢ A` lying on an
oblique line with `u.1 ≠ v.1` and `u.1 ≠ w.1`. -/
theorem card_obliqueSlopeSolutions_eq {F : Type*} [Field F] (A : Finset F)
    [DecidablePred fun t : (F × F) × (F × F) × (F × F) ↦
      (∃ ℓ : AffineSubspace F (F × F), IsObliqueLine ℓ ∧ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ) ∧
        t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1] :
    (obliqueSlopeSolutions A).card =
      (((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t ↦
        (∃ ℓ : AffineSubspace F (F × F), IsObliqueLine ℓ ∧ t.1 ∈ ℓ ∧ t.2.1 ∈ ℓ ∧ t.2.2 ∈ ℓ) ∧
          t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1).card := by
  refine Finset.card_bij (fun a _ ↦ obliqueTupleToTriple a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨haA, h23, h25, heq, hne0⟩ := mem_obliqueSlopeSolutions_iff.mp ha
    rw [Finset.mem_filter]
    refine ⟨by simp [obliqueTupleToTriple, haA 0, haA 1, haA 2, haA 3, haA 4, haA 5], ?_,
      sub_ne_zero.mp h23, sub_ne_zero.mp h25⟩
    let m : F := (a 0 - a 1) / (a 2 - a 3)
    refine ⟨toAffineSubspace (.nonVertical m (a 0 - m * a 2)), ⟨m, a 0 - m * a 2, hne0, rfl⟩,
      by simp [obliqueTupleToTriple], ?_, ?_⟩
    · simp only [obliqueTupleToTriple, mem_toAffineSubspace_iff, AffineLine.mem_nonVertical, m]
      field_simp [h23]; ring
    · simp only [obliqueTupleToTriple, mem_toAffineSubspace_iff, AffineLine.mem_nonVertical, m, heq]
      field_simp [h25]; ring
  · exact fun a₁ _ a₂ _ h ↦ by
      simpa [tripleToObliqueTuple_left_inv] using congrArg tripleToObliqueTuple h
  · intro t ht
    obtain ⟨htA, ⟨⟨ℓ, ⟨m, b, hm, rfl⟩, hu, hv, hw⟩, huv, huw⟩⟩ := Finset.mem_filter.mp ht
    refine ⟨tripleToObliqueTuple t, mem_obliqueSlopeSolutions_iff.mpr ?_, rfl⟩
    rw [mem_toAffineSubspace_iff, AffineLine.mem_nonVertical] at hu hv hw
    simp only [Finset.mem_product] at htA
    have h23 : t.1.1 - t.2.1.1 ≠ 0 := sub_ne_zero.mpr huv
    have h25 : t.1.1 - t.2.2.1 ≠ 0 := sub_ne_zero.mpr huw
    have hm1 : (t.1.2 - t.2.1.2) / (t.1.1 - t.2.1.1) = m := by rw [hu, hv]; field_simp [h23]; ring
    have hm2 : (t.1.2 - t.2.2.2) / (t.1.1 - t.2.2.1) = m := by rw [hu, hw]; field_simp [h25]; ring
    refine ⟨fun i ↦ ?_, h23, h25, hm1.trans hm2.symm, hm1.symm ▸ hm⟩
    fin_cases i <;> simp [tripleToObliqueTuple, htA]

/-- Product-of-differences representation count $f_{a_1, a_3}(x)$: the number of pairs
`(a₂, a₄) ∈ A ×ˢ A` such that `(a₁ - a₂) * (a₃ - a₄) = x`. -/
noncomputable def prodDiffCount {F : Type*} [Ring F] (A : Finset F) (a₁ a₃ x : F) : ℕ := by
  classical exact ((A ×ˢ A).filter fun p ↦ (a₁ - p.1) * (a₃ - p.2) = x).card

/-- Definitional expansion of `prodDiffCount` under `[DecidableEq F]`. -/
theorem prodDiffCount_def {F : Type*} [Ring F] [DecidableEq F] (A : Finset F) (a₁ a₃ x : F) :
    prodDiffCount A a₁ a₃ x = ((A ×ˢ A).filter fun p ↦ (a₁ - p.1) * (a₃ - p.2) = x).card := by
  unfold prodDiffCount; congr 1; ext p; simp

/-- `prodDiffCount` on the empty set vanishes. -/
@[simp, grind =]
theorem prodDiffCount_empty {F : Type*} [Ring F] (a₁ a₃ x : F) :
    prodDiffCount (∅ : Finset F) a₁ a₃ x = 0 := by classical simp [prodDiffCount_def]

/-- Support $\mathrm{supp}(f_{a_1, a_3})$ of `prodDiffCount A a₁ a₃`. -/
noncomputable def prodDiffSupport {F : Type*} [Ring F] (A : Finset F) (a₁ a₃ : F) : Finset F := by
  classical exact (A ×ˢ A).image fun p ↦ (a₁ - p.1) * (a₃ - p.2)

/-- Definitional expansion of `prodDiffSupport` under `[DecidableEq F]`. -/
theorem prodDiffSupport_def {F : Type*} [Ring F] [DecidableEq F] (A : Finset F) (a₁ a₃ : F) :
    prodDiffSupport A a₁ a₃ = (A ×ˢ A).image fun p ↦ (a₁ - p.1) * (a₃ - p.2) := by
  unfold prodDiffSupport; ext x; simp

/-- Membership characterization for `prodDiffSupport A a₁ a₃`. -/
@[simp, grind =]
theorem mem_prodDiffSupport_iff {F : Type*} [Ring F] {A : Finset F} {a₁ a₃ x : F} :
    x ∈ prodDiffSupport A a₁ a₃ ↔ ∃ a₂ ∈ A, ∃ a₄ ∈ A, (a₁ - a₂) * (a₃ - a₄) = x := by
  classical rw [prodDiffSupport_def]; simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  tauto

/-- Outside `prodDiffSupport A a₁ a₃`, `prodDiffCount A a₁ a₃ x` is zero. -/
theorem prodDiffCount_eq_zero_of_notMem {F : Type*} [Ring F] {A : Finset F} {a₁ a₃ x : F}
    (hx : x ∉ prodDiffSupport A a₁ a₃) : prodDiffCount A a₁ a₃ x = 0 := by
  classical
  rw [prodDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun ⟨a₂, a₄⟩ ha hmul ↦ hx (mem_prodDiffSupport_iff.mpr
    ⟨a₂, (Finset.mem_product.mp ha).1, a₄, (Finset.mem_product.mp ha).2, hmul⟩)

/-- When `A` is nonempty, `prodDiffSupport A a₁ a₃` is nonempty for all `a₁, a₃ : F`. -/
theorem prodDiffSupport_nonempty {F : Type*} [Ring F] {A : Finset F} (hA : A.Nonempty)
    (a₁ a₃ : F) : (prodDiffSupport A a₁ a₃).Nonempty :=
  let ⟨a, ha⟩ := hA; ⟨(a₁ - a) * (a₃ - a), mem_prodDiffSupport_iff.mpr ⟨a, ha, a, ha, rfl⟩⟩

/-- When `A` is nonempty, `(prodDiffSupport A a₁ a₃).card` is strictly positive. -/
theorem card_prodDiffSupport_pos {F : Type*} [Ring F] {A : Finset F} (hA : A.Nonempty)
    (a₁ a₃ : F) : 0 < (prodDiffSupport A a₁ a₃).card :=
  Finset.card_pos.mpr (prodDiffSupport_nonempty hA a₁ a₃)

/-- Summing `prodDiffCount A a₁ a₃ x` over `prodDiffSupport A a₁ a₃` equals `|A| ^ 2`. -/
theorem sum_prodDiffSupport_prodDiffCount_eq_sq {F : Type*} [Ring F] (A : Finset F) (a₁ a₃ : F) :
    ∑ x ∈ prodDiffSupport A a₁ a₃, prodDiffCount A a₁ a₃ x = A.card ^ 2 := by
  classical
  simp_rw [prodDiffSupport_def, prodDiffCount_def]
  rw [← Finset.card_eq_sum_card_image, Finset.card_product, sq]

/-- Over a finite ring `F`, summing `prodDiffCount A a₁ a₃ x` over all `x : F` equals `|A| ^ 2`. -/
theorem sum_prodDiffCount_eq_sq {F : Type*} [Ring F] [Fintype F] (A : Finset F) (a₁ a₃ : F) :
    ∑ x : F, prodDiffCount A a₁ a₃ x = A.card ^ 2 := by
  rw [← sum_prodDiffSupport_prodDiffCount_eq_sq A a₁ a₃]; symm
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hx ↦ prodDiffCount_eq_zero_of_notMem hx

private lemma collinearTripleCount_eq_sum_prodDiffSupport_sq {F : Type*} [Field F]
    (A : Finset F) :
    collinearTripleCount A =
      ∑ p ∈ A ×ˢ A, ∑ x ∈ prodDiffSupport A p.1 p.2, prodDiffCount A p.1 p.2 x ^ 2 := by
  classical
  have hinner : ∀ a₁ a₃ : F,
      ∑ x ∈ prodDiffSupport A a₁ a₃, prodDiffCount A a₁ a₃ x ^ 2 =
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun qr ↦
          (a₁ - qr.1.1) * (a₃ - qr.1.2) = (a₁ - qr.2.1) * (a₃ - qr.2.2)).card := fun a₁ a₃ ↦ by
    calc ∑ x ∈ prodDiffSupport A a₁ a₃, prodDiffCount A a₁ a₃ x ^ 2
        = ∑ x ∈ prodDiffSupport A a₁ a₃, (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun qr ↦
            (a₁ - qr.1.1) * (a₃ - qr.1.2) = x ∧ (a₁ - qr.2.1) * (a₃ - qr.2.2) = x).card :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [prodDiffCount_def, sq, ← Finset.card_product]
            congr 1; ext ⟨q, r⟩; simp [and_assoc, and_left_comm]
      _ = ∑ qr ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), ∑ x ∈ prodDiffSupport A a₁ a₃,
            if (a₁ - qr.1.1) * (a₃ - qr.1.2) = x ∧
               (a₁ - qr.2.1) * (a₃ - qr.2.2) = x then 1 else 0 := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ qr ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
            if (a₁ - qr.1.1) * (a₃ - qr.1.2) = (a₁ - qr.2.1) * (a₃ - qr.2.2) then 1 else 0 :=
          Finset.sum_congr rfl fun qr hqr ↦ by
            by_cases heq : (a₁ - qr.1.1) * (a₃ - qr.1.2) = (a₁ - qr.2.1) * (a₃ - qr.2.2)
            · simp only [heq, ↓reduceIte]
              simp only [Finset.mem_product] at hqr
              simp [mem_prodDiffSupport_iff.mpr ⟨qr.2.1, hqr.2.1, qr.2.2, hqr.2.2, rfl⟩]
            · simp only [heq, ↓reduceIte]
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              split_ifs with h
              · exact (heq (h.1.trans h.2.symm)).elim
              · rfl
      _ = _ := (Finset.card_filter ..).symm
  simp_rw [hinner]
  rw [← Finset.card_sigma, collinearTripleCount]; symm
  refine Finset.card_bij (fun s _ ↦ ((s.1.2, s.1.1), (s.2.2.2, s.2.1.1), (s.2.1.2, s.2.2.1)))
    ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₃⟩, ⟨a₂, a₄⟩, ⟨a₅, a₆⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hs
    obtain ⟨⟨ha₁, ha₃⟩, ⟨⟨ha₂, ha₄⟩, ha₅, ha₆⟩, heq⟩ := hs
    rw [mem_collinearTriples_iff, collinear_triple_iff_det]; simp only [Finset.mem_product]
    exact ⟨⟨ha₃, ha₁⟩, ⟨ha₆, ha₂⟩, ⟨ha₄, ha₅⟩, by linear_combination -heq⟩
  · rintro ⟨⟨a₁, a₃⟩, ⟨a₂, a₄⟩, ⟨a₅, a₆⟩⟩ _ ⟨⟨b₁, b₃⟩, ⟨b₂, b₄⟩, ⟨b₅, b₆⟩⟩ _ h
    simp only [Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨x₃, y₃⟩⟩ ht
    rw [mem_collinearTriples_iff, collinear_triple_iff_det] at ht
    simp only [Finset.mem_product] at ht
    obtain ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩, ⟨hx₃, hy₃⟩, hdet⟩ := ht
    refine ⟨⟨(y₁, x₁), (y₂, x₃), (y₃, x₂)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hy₁, hx₁⟩, ⟨⟨hy₂, hx₃⟩, hy₃, hx₂⟩, by linear_combination -hdet⟩

/-- Exact product-of-differences representation of collinear triples over a finite field `F`:
`collinearTripleCount A` equals
$\sum_{(a_1, a_3) \in A \times A} \sum_{x \in F} f_{a_1, a_3}(x)^2$. -/
theorem collinearTripleCount_eq_sum_prodDiffCount_sq {F : Type*} [Field F] [Fintype F]
    (A : Finset F) :
    collinearTripleCount A = ∑ p ∈ A ×ˢ A, ∑ x : F, prodDiffCount A p.1 p.2 x ^ 2 := by
  rw [collinearTripleCount_eq_sum_prodDiffSupport_sq]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
    rw [prodDiffCount_eq_zero_of_notMem hx, sq, zero_mul]

/-- Cauchy–Schwarz lower bound for `collinearTripleCount A` in terms of support cardinalities:
$\sum_{(a_1, a_3) \in A \times A} |A|^4 / |\mathrm{supp}(f_{a_1, a_3})| \le T(A)$, where each
denominator is strictly positive because `(a₁, a₃) ∈ A ×ˢ A` ensures `A.Nonempty`. -/
theorem sum_div_card_prodDiffSupport_le_collinearTripleCount {F : Type*} [Field F]
    (A : Finset F) :
    ∑ p ∈ A ×ˢ A, ((A.card : ℝ) ^ 4 / ((prodDiffSupport A p.1 p.2).card : ℝ)) ≤
      (collinearTripleCount A : ℝ) := by
  rw [collinearTripleCount_eq_sum_prodDiffSupport_sq]; push_cast
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpos : (0 : ℝ) < ((prodDiffSupport A p.1 p.2).card : ℝ) :=
    Nat.cast_pos.mpr (card_prodDiffSupport_pos ⟨p.1, (Finset.mem_product.mp hp).1⟩ p.1 p.2)
  rw [div_le_iff₀ hpos]
  have hsum : ∑ x ∈ prodDiffSupport A p.1 p.2, (prodDiffCount A p.1 p.2 x : ℝ) = (A.card : ℝ) ^ 2 :=
    by exact_mod_cast sum_prodDiffSupport_prodDiffCount_eq_sq A p.1 p.2
  have hcs : (∑ x ∈ prodDiffSupport A p.1 p.2, (prodDiffCount A p.1 p.2 x : ℝ)) ^ 2 ≤
      ((prodDiffSupport A p.1 p.2).card : ℝ) *
        ∑ x ∈ prodDiffSupport A p.1 p.2, (prodDiffCount A p.1 p.2 x : ℝ) ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (prodDiffSupport A p.1 p.2) (fun _ ↦ (1 : ℝ))
        (fun x ↦ (prodDiffCount A p.1 p.2 x : ℝ))
  calc (A.card : ℝ) ^ 4
      = (∑ x ∈ prodDiffSupport A p.1 p.2, (prodDiffCount A p.1 p.2 x : ℝ)) ^ 2 := by
        rw [hsum]; ring
    _ ≤ (∑ x ∈ prodDiffSupport A p.1 p.2, (prodDiffCount A p.1 p.2 x : ℝ) ^ 2) *
          ((prodDiffSupport A p.1 p.2).card : ℝ) := by rw [mul_comm]; exact hcs

/-! ### 5. Prime-Field Benchmark on $\mathbb{F}_3$ -/

/-- Explicit prime-field benchmark on `ZMod 3` (`p = 3`) with `A = {0, 1}` (`|A| = 2`):
`lineCubeSum A` and `lineFourthSum A` exceed `collinearTripleCount A` and
`collinearQuadrupleCount A` by `3 * 2 ^ 2 = 12`, witnessing the diagonal-overcounting shift. -/
theorem lineCubeSum_ne_collinearTripleCount_zmod3 :
    let A : Finset (ZMod 3) := {0, 1}
    lineCubeSum A = collinearTripleCount A + 12 ∧
      lineFourthSum A = collinearQuadrupleCount A + 12 ∧
      lineCubeSum A ≠ collinearTripleCount A ∧
      lineFourthSum A ≠ collinearQuadrupleCount A := by
  dsimp only
  have hcardA : ({0, 1} : Finset (ZMod 3)).card = 2 :=
    Finset.card_pair (by decide : (0 : ZMod 3) ≠ 1)
  have hcardF : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have h3 := lineCubeSum_eq_collinearTripleCount_add ({0, 1} : Finset (ZMod 3))
  have h4 := lineFourthSum_eq_collinearQuadrupleCount_add ({0, 1} : Finset (ZMod 3))
  rw [hcardA, hcardF] at h3 h4; omega

end Papers.arxiv_1610_05620
