module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgis Petridis, "Pinned algebraic
   distances determined by Cartesian products in $\mathbb{F}_p^2$", arXiv:1610.03172v2,
   https://arxiv.org/abs/1610.03172v2. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PlanarDistance.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Pinned Algebraic Distances and the Cauchy–Schwarz Averaging Lemma

This module formalizes the planar algebraic distance definitions and the Cauchy–Schwarz averaging
argument from Sections 1 and 3 of Giorgis Petridis, *Pinned algebraic distances determined by
Cartesian products in $\mathbb{F}_p^2$* (`arXiv:1610.03172v2`, `Cart_Dist.tex`):

1. **Planar algebraic and pinned distance sets** (Section 1):
   - `Papers.arxiv_1610_03172.algebraicDistSet` ($\Delta(E) = \{ \|u - v\| : u, v \in E \}$) and
     `Papers.arxiv_1610_03172.pinnedDistSet` ($\Delta_u(E) = \{ \|u - v\| : v \in E \}$) over any
     commutative ring $F$, built on `PlanarDistance.planarNormSq`, together with the Cartesian
     sumset identity $\Delta_{(a, b)}(A \times A) = (A - a)^2 + (A - b)^2$.
2. **Cauchy–Schwarz averaging argument** (Lemma 3.1, Section 3):
   - `Papers.arxiv_1610_03172.equidistantTripleCount`: the number $N$ of equidistant triples
     $(u, v, w) \in E^3$ with $\|u - v\| = \|u - w\|$, its fiberwise second-moment identity
     $N = \sum_{u \in E} \sum_{x \in \Delta_u(E)} |\{v \in E : \|u - v\| = x\}|^2$, and the
     averaging lower bound `exists_mem_card_pinnedDistSet_ge` showing that every nonempty finite
     set $E \subseteq F^2$ contains $u \in E$ with $|\Delta_u(E)| \ge |E|^3 / N$.
3. **Isotropic-line and finite-subfield evaluations** (Section 1, line 109; Section 3, line 208):
   - `algebraicDistSet_and_equidistantTripleCount_isotropicLine`: an isotropic line
     $\{(t, i t) : t \in F\}$ with $i^2 = -1$ satisfies $\Delta(E) = \{0\}$ and $N = |E|^3$.
   - `algebraicDistSet_subfield_product`, `equidistantTripleCount_subfield_product`,
     `equidistantTripleCount_subfield_product_of_charTwo`, and
     `equidistantTripleCount_subfield_zmod3_ne_rpow`: the Cartesian product $E = K \times K$ of any
     finite subfield satisfies $\Delta(E) = K$, with $N = |K|^5 + |K|^4 - |K|^3 = \Theta(|E|^{5/2})$
     in odd characteristic and $N = |K|^5 = |E|^{5/2}$ in characteristic $2$.

## Main declarations

- `Papers.arxiv_1610_03172.algebraicDistSet`,
  `Papers.arxiv_1610_03172.pinnedDistSet`,
  `Papers.arxiv_1610_03172.pinnedDistSet_product_eq`: full and pinned planar algebraic distance
  sets and the Cartesian sumset identity.
- `Papers.arxiv_1610_03172.equidistantTripleCount`,
  `Papers.arxiv_1610_03172.equidistantTripleCount_eq_sum_sq`,
  `Papers.arxiv_1610_03172.exists_mem_card_pinnedDistSet_mul_ge`,
  `Papers.arxiv_1610_03172.exists_mem_card_pinnedDistSet_ge`: equidistant triple count $N$ and
  the Cauchy–Schwarz averaging lemma.
- `Papers.arxiv_1610_03172.equidistantTripleCount_eq_cube_of_zero_dist`,
  `Papers.arxiv_1610_03172.algebraicDistSet_and_equidistantTripleCount_isotropicLine`,
  `Papers.arxiv_1610_03172.algebraicDistSet_subfield_product`,
  `Papers.arxiv_1610_03172.equidistantTripleCount_subfield_product`,
  `Papers.arxiv_1610_03172.equidistantTripleCount_subfield_product_of_charTwo`,
  `Papers.arxiv_1610_03172.equidistantTripleCount_subfield_zmod3_ne_rpow`: isotropic-line and
  finite-subfield product evaluations.

## Source correspondence

- `Cart_Dist.tex` (`arXiv:1610.03172v2`):
  - Section 1, lines 97–109 & line 138 ($\|u - v\|$, $\Delta(E)$, $\Delta_u(E)$, isotropic line,
    subfield product, and $\Delta_{(a, b)}(A \times A) = (A - a)^2 + (A - b)^2$):
    `PlanarDistance.planarNormSq`, `algebraicDistSet`, `pinnedDistSet`, `pinnedDistSet_product_eq`,
    `algebraicDistSet_and_equidistantTripleCount_isotropicLine`,
    `algebraicDistSet_subfield_product`.
  - Section 3, Lemma 3.1 (lines 174–208): `equidistantTripleCount`,
    `equidistantTripleCount_eq_sum_sq`, `exists_mem_card_pinnedDistSet_mul_ge`,
    `exists_mem_card_pinnedDistSet_ge`, `equidistantTripleCount_eq_cube_of_zero_dist`,
    `equidistantTripleCount_subfield_product`,
    `equidistantTripleCount_subfield_product_of_charTwo`,
    `equidistantTripleCount_subfield_zmod3_ne_rpow`.

## Implementation notes

- Section 3, line 208 (`Cart_Dist.tex`): for the Cartesian product $E = K \times K$ of a finite
  subfield $K \subseteq \mathbb{F}_q$, the exact number of solutions to
  $\|u - v\| = \|u - w\|$ with $u, v, w \in K \times K$ equals
  $|K|^5 + |K|^4 - |K|^3 = \Theta(|K|^5) = \Theta(|E|^{5/2})$ in odd characteristic and
  $|K|^5 = |E|^{5/2}$ in characteristic $2$ (written as `$N = |F|^{5/2}$` in line 208); see
  `equidistantTripleCount_subfield_product`, `equidistantTripleCount_subfield_product_of_charTwo`,
  `equidistantTripleCount_subfield_zmod3_ne_rpow`, and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1610_03172

open Finset PlanarDistance
open scoped BigOperators Pointwise

/-! ### 1. Planar algebraic distance sets and pinned distance sets -/

section DistanceSets

variable {F : Type*} [CommRing F]

/-- The set $\Delta(E) = \{ \|u - v\| : u, v \in E \}$ of planar algebraic distances determined by a
finite point set $E \subseteq F \times F$, where $\|x\| = x_1^2 + x_2^2$ is
`PlanarDistance.planarNormSq`. -/
def algebraicDistSet [DecidableEq F] (E : Finset (F × F)) : Finset F :=
  (E ×ˢ E).image fun p ↦ planarNormSq (p.1 - p.2)

/-- The set $\Delta_u(E) = \{ \|u - v\| : v \in E \}$ of planar algebraic distances determined by
$E \subseteq F \times F$ and pinned at a point $u \in F \times F$. -/
def pinnedDistSet [DecidableEq F] (u : F × F) (E : Finset (F × F)) : Finset F :=
  E.image fun v ↦ planarNormSq (u - v)

theorem algebraicDistSet_def [DecidableEq F] (E : Finset (F × F)) :
    algebraicDistSet E = (E ×ˢ E).image fun p ↦ planarNormSq (p.1 - p.2) := rfl

theorem pinnedDistSet_def [DecidableEq F] (u : F × F) (E : Finset (F × F)) :
    pinnedDistSet u E = E.image fun v ↦ planarNormSq (u - v) := rfl

@[simp, grind =]
theorem mem_algebraicDistSet_iff [DecidableEq F] {E : Finset (F × F)} {d : F} :
    d ∈ algebraicDistSet E ↔ ∃ u ∈ E, ∃ v ∈ E, planarNormSq (u - v) = d := by
  simp only [algebraicDistSet_def, mem_image, mem_product]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

@[simp, grind =]
theorem mem_pinnedDistSet_iff [DecidableEq F] {u : F × F} {E : Finset (F × F)} {d : F} :
    d ∈ pinnedDistSet u E ↔ ∃ v ∈ E, planarNormSq (u - v) = d := by
  simp [pinnedDistSet_def]

@[simp]
theorem algebraicDistSet_empty [DecidableEq F] :
    algebraicDistSet (∅ : Finset (F × F)) = ∅ := by
  simp [algebraicDistSet_def]

@[simp]
theorem pinnedDistSet_empty [DecidableEq F] (u : F × F) :
    pinnedDistSet u (∅ : Finset (F × F)) = ∅ := by
  simp [pinnedDistSet_def]

@[simp]
theorem pinnedDistSet_singleton [DecidableEq F] (u v : F × F) :
    pinnedDistSet u ({v} : Finset (F × F)) = {planarNormSq (u - v)} := by
  simp [pinnedDistSet_def]

/-- Monotonicity of `pinnedDistSet` in the point set $E$. -/
@[gcongr]
theorem pinnedDistSet_mono [DecidableEq F] (u : F × F) {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    pinnedDistSet u E₁ ⊆ pinnedDistSet u E₂ :=
  Finset.image_subset_image h

/-- Monotonicity of `algebraicDistSet` in the point set $E$. -/
@[gcongr]
theorem algebraicDistSet_mono [DecidableEq F] {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    algebraicDistSet E₁ ⊆ algebraicDistSet E₂ :=
  Finset.image_subset_image (Finset.product_subset_product h h)

/-- Every pinned distance set $\Delta_u(E)$ at a point $u \in E$ is contained in $\Delta(E)$. -/
theorem pinnedDistSet_subset_algebraicDistSet [DecidableEq F] {u : F × F} {E : Finset (F × F)}
    (hu : u ∈ E) : pinnedDistSet u E ⊆ algebraicDistSet E := by
  intro d hd
  obtain ⟨v, hv, rfl⟩ := mem_pinnedDistSet_iff.mp hd
  exact mem_algebraicDistSet_iff.mpr ⟨u, hu, v, hv, rfl⟩

/-- If $u \in E$, then $0 \in \Delta_u(E)$. -/
theorem zero_mem_pinnedDistSet [DecidableEq F] {u : F × F} {E : Finset (F × F)} (hu : u ∈ E) :
    (0 : F) ∈ pinnedDistSet u E :=
  mem_pinnedDistSet_iff.mpr ⟨u, hu, by simp⟩

/-- Nonemptiness of $\Delta_u(E)$ whenever $E$ is nonempty. -/
theorem pinnedDistSet_nonempty [DecidableEq F] (u : F × F) {E : Finset (F × F)}
    (hE : E.Nonempty) : (pinnedDistSet u E).Nonempty :=
  hE.image _

/-- Upper bound $|\Delta_u(E)| \le |E|$. -/
theorem card_pinnedDistSet_le_card [DecidableEq F] (u : F × F) (E : Finset (F × F)) :
    #(pinnedDistSet u E) ≤ #E :=
  Finset.card_image_le

/-- Explicit Cartesian-product sumset representation:
$\Delta_{(a, b)}(A \times A) = \{ (a - c)^2 + (b - d)^2 : c, d \in A \} =
(A - \{a\})^2 + (A - \{b\})^2$. -/
theorem pinnedDistSet_product_eq [DecidableEq F] (a b : F) (A : Finset F) :
    pinnedDistSet (a, b) (A ×ˢ A) =
      (A.image fun c ↦ (a - c) ^ 2) + (A.image fun d ↦ (b - d) ^ 2) := by
  ext x
  simp only [mem_pinnedDistSet_iff, mem_product, Prod.exists, mem_add, mem_image]
  constructor
  · rintro ⟨c, d, ⟨hc, hd⟩, rfl⟩
    exact ⟨(a - c) ^ 2, ⟨c, hc, rfl⟩, (b - d) ^ 2, ⟨d, hd, rfl⟩, by simp [planarNormSq_def]⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨c, d, ⟨hc, hd⟩, by simp [planarNormSq_def]⟩

end DistanceSets

/-! ### 2. Equidistant triple count $N$ and the Cauchy–Schwarz averaging lemma -/

section AveragingLemma

variable {F : Type*} [CommRing F]

/-- The number $N$ of ordered triples $(u, v, w) \in E^3$ satisfying $\|u - v\| = \|u - w\|$.
Defined without `[DecidableEq F]` via `Set.ncard`. -/
noncomputable def equidistantTripleCount (E : Finset (F × F)) : ℕ :=
  {t : (F × F) × (F × F) × (F × F) |
    t.1 ∈ E ∧ t.2.1 ∈ E ∧ t.2.2 ∈ E ∧
      planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2)}.ncard

theorem equidistantTripleCount_def (E : Finset (F × F)) :
    equidistantTripleCount E =
      {t : (F × F) × (F × F) × (F × F) |
        t.1 ∈ E ∧ t.2.1 ∈ E ∧ t.2.2 ∈ E ∧
          planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2)}.ncard := rfl

/-- Under decidable equality, `equidistantTripleCount E` equals the cardinality of the filtered
triple product $(E \times E \times E)$. -/
theorem equidistantTripleCount_eq_card_filter [DecidableEq F] (E : Finset (F × F)) :
    equidistantTripleCount E =
      #((E ×ˢ E ×ˢ E).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2)) := by
  rw [equidistantTripleCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨u, v, w⟩
  simp [and_assoc]

@[simp, grind =]
theorem equidistantTripleCount_empty :
    equidistantTripleCount (∅ : Finset (F × F)) = 0 := by
  classical
  rw [equidistantTripleCount_eq_card_filter]
  simp

/-- Diagonal lower bound $|E|^2 \le N$: every pair $(u, v) \in E^2$ contributes the diagonal
triple $(u, v, v)$ to `equidistantTripleCount E`. -/
theorem sq_card_le_equidistantTripleCount (E : Finset (F × F)) :
    #E ^ 2 ≤ equidistantTripleCount E := by
  classical
  rw [equidistantTripleCount_eq_card_filter, sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : (F × F) × (F × F) ↦ (p.1, p.2, p.2))
    (fun ⟨u, v⟩ hp ↦ ?_) (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h ↦ ?_)
  · rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hv⟩⟩, rfl⟩)
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

/-- Strict positivity $0 < N$ whenever $E$ is nonempty. -/
theorem equidistantTripleCount_pos {E : Finset (F × F)} (hE : E.Nonempty) :
    0 < equidistantTripleCount E :=
  (pow_pos hE.card_pos 2).trans_le (sq_card_le_equidistantTripleCount E)

/-- Trivial cubic upper bound $N \le |E|^3$. -/
theorem equidistantTripleCount_le_cube (E : Finset (F × F)) :
    equidistantTripleCount E ≤ #E ^ 3 := by
  classical
  rw [equidistantTripleCount_eq_card_filter]
  calc
    #((E ×ˢ E ×ˢ E).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2))
      ≤ #(E ×ˢ E ×ˢ E) := Finset.card_filter_le _ _
    _ = #E ^ 3 := by
      rw [Finset.card_product, Finset.card_product]
      ring

/-- Second-moment fiber expansion:
$N = \sum_{u \in E} \sum_{x \in \Delta_u(E)} |\{ v \in E : \|u - v\| = x \}|^2$. -/
theorem equidistantTripleCount_eq_sum_sq [DecidableEq F] (E : Finset (F × F)) :
    equidistantTripleCount E =
      ∑ u ∈ E, ∑ x ∈ pinnedDistSet u E,
        #(E.filter fun v ↦ planarNormSq (u - v) = x) ^ 2 := by
  rw [equidistantTripleCount_eq_card_filter]
  have hsplit :
      #((E ×ˢ E ×ˢ E).filter fun t ↦
          planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2)) =
        ∑ u ∈ E, #((E ×ˢ E).filter fun vw ↦
          planarNormSq (u - vw.1) = planarNormSq (u - vw.2)) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsplit]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  set T : Finset ((F × F) × (F × F)) :=
    (E ×ˢ E).filter fun vw ↦ planarNormSq (u - vw.1) = planarNormSq (u - vw.2)
  have hmaps : ∀ vw ∈ T, planarNormSq (u - vw.1) ∈ pinnedDistSet u E := by
    intro vw hvw
    rcases Finset.mem_filter.mp hvw with ⟨hmem, -⟩
    exact mem_pinnedDistSet_iff.mpr ⟨vw.1, (Finset.mem_product.mp hmem).1, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨v, w⟩
  simp only [T, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨⟨⟨hv, hw⟩, hvw⟩, hvx⟩ ↦ ⟨⟨hv, hvx⟩, ⟨hw, hvw.symm.trans hvx⟩⟩,
    fun ⟨⟨hv, hvx⟩, ⟨hw, hwx⟩⟩ ↦ ⟨⟨⟨hv, hw⟩, hvx.trans hwx.symm⟩, hvx⟩⟩

/-- Over a finite commutative ring $F$, summing the squared distance multiplicities over all
$x \in F$ agrees with summing over $\Delta_u(E)$. -/
theorem equidistantTripleCount_eq_sum_univ_sq [Fintype F] [DecidableEq F] (E : Finset (F × F)) :
    equidistantTripleCount E =
      ∑ u ∈ E, ∑ x : F, #(E.filter fun v ↦ planarNormSq (u - v) = x) ^ 2 := by
  rw [equidistantTripleCount_eq_sum_sq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  have hemp : (E.filter fun v ↦ planarNormSq (u - v) = x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvE, hvx⟩
    exact hx (mem_pinnedDistSet_iff.mpr ⟨v, hvE, hvx⟩)
  simp [hemp]

/-- Division-free form of the Cauchy–Schwarz averaging lemma: for every nonempty finite set
$E \subseteq F^2$ over any commutative ring $F$, there exists $u \in E$ such that
$|E|^3 \le |\Delta_u(E)| \cdot N$. -/
theorem exists_mem_card_pinnedDistSet_mul_ge [DecidableEq F] {E : Finset (F × F)}
    (hE : E.Nonempty) :
    ∃ u ∈ E, #E ^ 3 ≤ #(pinnedDistSet u E) * equidistantTripleCount E := by
  let f : F × F → ℕ := fun u ↦
    ∑ x ∈ pinnedDistSet u E, #(E.filter fun v ↦ planarNormSq (u - v) = x) ^ 2
  have hsum : ∑ u ∈ E, f u = equidistantTripleCount E :=
    (equidistantTripleCount_eq_sum_sq E).symm
  have hex : ∃ u ∈ E, #E * f u ≤ equidistantTripleCount E := by
    by_contra h
    push Not at h
    have hlt : ∑ u ∈ E, equidistantTripleCount E < ∑ u ∈ E, (#E * f u) :=
      Finset.sum_lt_sum_of_nonempty hE h
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum] at hlt
    exact (lt_irrefl _ hlt).elim
  obtain ⟨u, huE, hfu⟩ := hex
  refine ⟨u, huE, ?_⟩
  have hfib : ∑ x ∈ pinnedDistSet u E, #(E.filter fun v ↦ planarNormSq (u - v) = x) = #E := by
    have hmaps : ∀ v ∈ E, planarNormSq (u - v) ∈ pinnedDistSet u E :=
      fun v hv ↦ mem_pinnedDistSet_iff.mpr ⟨v, hv, rfl⟩
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hcs : #E ^ 2 ≤ #(pinnedDistSet u E) * f u := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (pinnedDistSet u E) (fun _ ↦ (1 : ℕ))
      (fun x ↦ #(E.filter fun v ↦ planarNormSq (u - v) = x))
    simpa [f, hfib] using h
  have hmul : #E * #E ^ 2 ≤ #E * (#(pinnedDistSet u E) * f u) :=
    Nat.mul_le_mul_left #E hcs
  have hmul2 : #(pinnedDistSet u E) * (#E * f u) ≤
      #(pinnedDistSet u E) * equidistantTripleCount E :=
    Nat.mul_le_mul_left _ hfu
  calc
    #E ^ 3 = #E * #E ^ 2 := by ring
    _ ≤ #E * (#(pinnedDistSet u E) * f u) := hmul
    _ = #(pinnedDistSet u E) * (#E * f u) := by ring
    _ ≤ #(pinnedDistSet u E) * equidistantTripleCount E := hmul2

/-- **Cauchy–Schwarz averaging lemma**: for every nonempty finite set $E \subseteq F^2$ over any
commutative ring $F$ (in particular over $\mathbb{F}_q^2$), there exists $u \in E$ such that
$|\Delta_u(E)| \ge |E|^3 / N$, where $N = \mathrm{equidistantTripleCount}\, E > 0$ is the number
of solutions to $\|u - v\| = \|u - w\|$ with $u, v, w \in E$. -/
theorem exists_mem_card_pinnedDistSet_ge [DecidableEq F] {E : Finset (F × F)}
    (hE : E.Nonempty) :
    ∃ u ∈ E, (#E : ℝ) ^ 3 / (equidistantTripleCount E : ℝ) ≤ #(pinnedDistSet u E) := by
  obtain ⟨u, huE, hmul⟩ := exists_mem_card_pinnedDistSet_mul_ge hE
  have hNpos : (0 : ℝ) < (equidistantTripleCount E : ℝ) := by
    exact_mod_cast equidistantTripleCount_pos hE
  refine ⟨u, huE, ?_⟩
  rw [div_le_iff₀ hNpos]
  exact_mod_cast hmul

/-- If every pair of points in $E$ lies at algebraic distance $0$ (for example when $E$ is
contained in an isotropic line), then $N = |E|^3$. -/
theorem equidistantTripleCount_eq_cube_of_zero_dist
    {E : Finset (F × F)} (hiso : ∀ u ∈ E, ∀ v ∈ E, planarNormSq (u - v) = 0) :
    equidistantTripleCount E = #E ^ 3 := by
  classical
  rw [equidistantTripleCount_eq_card_filter, Finset.filter_true_of_mem]
  · rw [Finset.card_product, Finset.card_product]
    ring
  · rintro ⟨u, v, w⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨hu, hvw⟩
    rcases Finset.mem_product.mp hvw with ⟨hv, hw⟩
    rw [hiso u hu v hv, hiso u hu w hw]

end AveragingLemma

/-! ### 3. Isotropic lines and finite-subfield Cartesian products -/

section SubfieldAndIsotropic

/-- Over a finite field $F$ containing a square root $i$ of $-1$, the isotropic line
$E = \{ (t, i t) : t \in F \} \subseteq F^2$ has cardinality $|F|$, determines only the distance
$0$ ($\Delta(E) = \{0\}$), and satisfies $N = |E|^3 = |F|^3$. -/
theorem algebraicDistSet_and_equidistantTripleCount_isotropicLine
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {i : F} (hi : i ^ 2 = -1) :
    let E : Finset (F × F) := Finset.univ.image fun t : F ↦ (t, i * t)
    #E = Fintype.card F ∧
      algebraicDistSet E = {0} ∧
      equidistantTripleCount E = Fintype.card F ^ 3 := by
  intro E
  have hcard : #E = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hiso : ∀ u ∈ E, ∀ v ∈ E, planarNormSq (u - v) = 0 := by
    intro u hu v hv
    obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp hv
    simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub]
    linear_combination (t₁ - t₂) ^ 2 * hi
  have hdist : algebraicDistSet E = {0} := by
    ext d
    simp only [mem_algebraicDistSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact hiso u hu v hv
    · rintro rfl
      have h0 : ((0 : F), i * (0 : F)) ∈ E := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      exact ⟨(0, i * 0), h0, (0, i * 0), h0, by simp⟩
  refine ⟨hcard, hdist, ?_⟩
  rw [equidistantTripleCount_eq_cube_of_zero_dist hiso, hcard]

private theorem sq_bijective_of_ringChar_eq_two {K : Type*} [Field K] [Finite K]
    (hchar2 : ringChar K = 2) :
    (2 : K) = 0 ∧ Function.Bijective (fun x : K ↦ x ^ 2) := by
  have htwo : (2 : K) = 0 := by
    have hspec := ringChar.spec K 2
    rw [hchar2] at hspec
    simpa using hspec.mpr dvd_rfl
  have hsq_inj : Function.Injective (fun x : K ↦ x ^ 2) := by
    intro a b hab
    dsimp only at hab
    have hsub_sq : (a - b) ^ 2 = 0 := by
      calc
        (a - b) ^ 2 = a ^ 2 - b ^ 2 - (2 : K) * a * b + (2 : K) * b ^ 2 := by ring
        _ = 0 := by rw [hab, sub_self, htwo]; ring
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
  exact ⟨htwo, hsq_inj, Finite.surjective_of_injective hsq_inj⟩

/-- Over a field $L$, the algebraic distance set of the Cartesian product
$E = \iota(K) \times \iota(K) \subseteq L^2$ of any finite subfield $\iota : K \hookrightarrow+* L$
equals $\iota(K)$, so $|\Delta(E)| = |K| = |E|^{1/2}$. -/
theorem algebraicDistSet_subfield_product
    {K L : Type*} [Field K] [Fintype K] [Field L] [DecidableEq L]
    (ι : K →+* L) :
    let Kimg : Finset L := Finset.univ.map ⟨ι, ι.injective⟩
    algebraicDistSet (Kimg ×ˢ Kimg) = Kimg ∧
      #(algebraicDistSet (Kimg ×ˢ Kimg)) = Fintype.card K := by
  classical
  intro Kimg
  have heq : algebraicDistSet (Kimg ×ˢ Kimg) = Kimg := by
    ext d
    simp only [mem_algebraicDistSet_iff, Finset.mem_product, Kimg, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Prod.exists]
    constructor
    · rintro ⟨a₁, a₂, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, b₁, b₂, ⟨⟨y₁, rfl⟩, ⟨y₂, rfl⟩⟩, rfl⟩
      refine ⟨(x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2, ?_⟩
      simp [planarNormSq_def]
    · rintro ⟨t, rfl⟩
      by_cases hchar2 : ringChar K = 2
      · obtain ⟨-, -, hsq_surj⟩ := sq_bijective_of_ringChar_eq_two hchar2
        obtain ⟨x, hx⟩ := hsq_surj t
        refine ⟨ι x, ι 0, ⟨⟨x, rfl⟩, ⟨0, rfl⟩⟩, ι 0, ι 0, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ?_⟩
        rw [← hx]
        simp [planarNormSq_def]
      · by_cases ht : t = 0
        · subst ht
          exact ⟨ι 0, ι 0, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ι 0, ι 0, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, by simp⟩
        · have hne : (planarCircle t).Nonempty :=
            Finset.card_pos.mp (card_planarCircle_pos_of_ne_zero hchar2 ht)
          obtain ⟨⟨x₁, x₂⟩, hx⟩ := hne
          have hnorm : planarNormSq (x₁, x₂) = t := mem_planarCircle_iff.mp hx
          refine ⟨ι x₁, ι x₂, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, ι 0, ι 0, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ?_⟩
          rw [← hnorm]
          simp [planarNormSq_def]
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_map, Finset.card_univ]

private theorem equidistantTripleCount_subfield_product_eq_univ
    {K L : Type*} [Field K] [Fintype K] [Field L] (ι : K →+* L) :
    equidistantTripleCount
        ((Finset.univ.map ⟨ι, ι.injective⟩) ×ˢ (Finset.univ.map ⟨ι, ι.injective⟩)) =
      equidistantTripleCount (Finset.univ : Finset (K × K)) := by
  classical
  set E : Finset (L × L) :=
    (Finset.univ.map ⟨ι, ι.injective⟩) ×ˢ (Finset.univ.map ⟨ι, ι.injective⟩)
  let e : (K × K) ↪ (L × L) :=
    ⟨fun p ↦ (ι p.1, ι p.2), fun p₁ p₂ h ↦
      Prod.ext (ι.injective (Prod.mk.inj h).1) (ι.injective (Prod.mk.inj h).2)⟩
  have he_apply : ∀ p : K × K, e p = (ι p.1, ι p.2) := fun _ ↦ rfl
  have hE_eq : E = (Finset.univ : Finset (K × K)).map e := by
    ext ⟨a, b⟩
    simp only [E, e, Finset.mem_product, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Prod.exists]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      exact ⟨x, y, rfl⟩
    · rintro ⟨x, y, hxy⟩
      exact ⟨⟨x, (Prod.mk.inj hxy).1⟩, ⟨y, (Prod.mk.inj hxy).2⟩⟩
  have hmap_norm : ∀ p q : K × K, planarNormSq (e p - e q) = ι (planarNormSq (p - q)) := by
    intro p q
    simp [he_apply, planarNormSq_def]
  symm
  rw [hE_eq, equidistantTripleCount_eq_card_filter, equidistantTripleCount_eq_card_filter]
  refine Finset.card_bij
    (fun t _ ↦ (e t.1, e t.2.1, e t.2.2))
    (fun ⟨u, v, w⟩ ht ↦ ?_)
    (fun ⟨u₁, v₁, w₁⟩ _ ⟨u₂, v₂, w₂⟩ _ hEq ↦ ?_)
    (fun ⟨u', v', w'⟩ ht' ↦ ?_)
  · have heq := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    rw [hmap_norm, hmap_norm, heq]
  · exact Prod.ext (e.injective (Prod.mk.inj hEq).1)
      (Prod.ext (e.injective (Prod.mk.inj (Prod.mk.inj hEq).2).1)
        (e.injective (Prod.mk.inj (Prod.mk.inj hEq).2).2))
  · rcases Finset.mem_filter.mp ht' with ⟨hmem, heq⟩
    rcases Finset.mem_product.mp hmem with ⟨hu', hvw'⟩
    rcases Finset.mem_product.mp hvw' with ⟨hv', hw'⟩
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hu'
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hv'
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hw'
    refine ⟨(u, v, w), Finset.mem_filter.mpr ⟨by simp, ?_⟩, rfl⟩
    apply ι.injective
    rw [← hmap_norm, ← hmap_norm, heq]

/-- Exact equidistant-triple count on the Cartesian product $E = K \times K \subseteq L^2$ of a
finite subfield (or field embedding $\iota : K \hookrightarrow+* L$) of odd characteristic: every
circle in $K^2$ contributes via `PlanarDistance.card_planarCircle_eq`, yielding
$\sum_{x \in K} |C_K(x)|^2 = |K|^3 + |K|^2 - |K|$ per center $u \in K^2$ (for both
$\chi(-1) = 1$ and $\chi(-1) = -1$) and therefore
$N = |K|^5 + |K|^4 - |K|^3$ (asymptotically $\Theta(|K|^5) = \Theta(|E|^{5/2})$). -/
theorem equidistantTripleCount_subfield_product
    {K L : Type*} [Field K] [Fintype K] [Field L]
    (ι : K →+* L) (hchar : ringChar K ≠ 2) :
    let E : Finset (L × L) :=
      (Finset.univ.map ⟨ι, ι.injective⟩) ×ˢ (Finset.univ.map ⟨ι, ι.injective⟩)
    equidistantTripleCount E =
      Fintype.card K ^ 5 + Fintype.card K ^ 4 - Fintype.card K ^ 3 := by
  classical
  intro E
  rw [equidistantTripleCount_subfield_product_eq_univ ι, equidistantTripleCount_eq_sum_univ_sq]
  have hfiber : ∀ (u : K × K) (x : K),
      #((Finset.univ : Finset (K × K)).filter fun v ↦ planarNormSq (u - v) = x) =
        #(planarCircle x) := by
    intro u x
    rw [← card_planarCircleAt_eq_card_planarCircle u x]
    congr 1
    ext v
    simp [planarNormSq_sub_comm]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hsum_sq :
      (∑ x : K, (#(planarCircle x)) ^ 2) =
        Fintype.card K ^ 3 + Fintype.card K ^ 2 - Fintype.card K := by
    have hle : Fintype.card K ≤ Fintype.card K ^ 3 + Fintype.card K ^ 2 :=
      le_trans (Nat.le_self_pow (by decide) _) (Nat.le_add_left _ _)
    set q : ℤ := (Fintype.card K : ℤ)
    set χ : ℤ := quadraticChar K (-1)
    have h0 : ((#(planarCircle (0 : K)) : ℤ)) ^ 2 = (q + χ * (q - 1)) ^ 2 := by
      rw [card_planarCircle_eq hchar 0]
      simp [q, χ]
    have hne : ∀ x : K, x ≠ 0 → ((#(planarCircle x) : ℤ)) ^ 2 = (q - χ) ^ 2 := by
      intro x hx
      rw [card_planarCircle_eq_sub_quadraticChar hchar hx]
    have hint : (↑(∑ x : K, #(planarCircle x) ^ 2) : ℤ) =
        (↑(Fintype.card K ^ 3 + Fintype.card K ^ 2 - Fintype.card K) : ℤ) := by
      rw [Nat.cast_sub hle]
      push_cast
      change (∑ x : K, ((#(planarCircle x) : ℤ)) ^ 2) = q ^ 3 + q ^ 2 - q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), h0]
      have hrest : ∑ x ∈ Finset.univ.erase (0 : K), ((#(planarCircle x) : ℤ)) ^ 2 =
          (q - 1) * (q - χ) ^ 2 := by
        rw [Finset.sum_congr rfl fun x hx ↦ hne x (Finset.ne_of_mem_erase hx),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        simp [q, Nat.cast_sub hq1]
      rw [hrest]
      rcases quadraticChar_dichotomy (F := K) (neg_ne_zero.mpr one_ne_zero) with hχ | hχ <;>
        · simp only [χ, hχ]
          ring
    exact_mod_cast hint
  rw [hsum_sq, Nat.mul_sub, Nat.mul_add]
  congr 1
  · ring
  · ring

/-- Exact equidistant-triple count on the Cartesian product $E = K \times K \subseteq L^2$ of a
finite subfield of characteristic $2$: since $(a^2 + b^2) = (a + b)^2$ and squaring is a bijection
on $K$, every circle $C_K(x)$ has cardinality $|K|$, yielding $N = |K|^5 = |E|^{5/2}$. -/
theorem equidistantTripleCount_subfield_product_of_charTwo
    {K L : Type*} [Field K] [Fintype K] [Field L]
    (ι : K →+* L) (hchar2 : ringChar K = 2) :
    let E : Finset (L × L) :=
      (Finset.univ.map ⟨ι, ι.injective⟩) ×ˢ (Finset.univ.map ⟨ι, ι.injective⟩)
    equidistantTripleCount E = Fintype.card K ^ 5 := by
  classical
  intro E
  obtain ⟨htwo, hsq_inj, hsq_surj⟩ := sq_bijective_of_ringChar_eq_two hchar2
  have hcircle_card : ∀ x : K, #(planarCircle x) = Fintype.card K := by
    intro x
    obtain ⟨s, hs⟩ := hsq_surj x
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun a _ ↦ (a, s - a)) (fun a _ ↦ ?_)
      (fun a₁ _ a₂ _ hEq ↦ (Prod.mk.inj hEq).1) (fun ⟨a, b⟩ hab ↦ ?_)
    · rw [mem_planarCircle_iff, planarNormSq_apply, ← hs]
      calc
        a ^ 2 + (s - a) ^ 2 = s ^ 2 - (2 : K) * s * a + (2 : K) * a ^ 2 := by ring
        _ = s ^ 2 := by rw [htwo]; ring
    · have hnorm : a ^ 2 + b ^ 2 = s ^ 2 := (mem_planarCircle_iff.mp hab).trans hs.symm
      have hadd_sq : (a + b) ^ 2 = s ^ 2 := by
        calc
          (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : K) * a * b := by ring
          _ = s ^ 2 := by rw [hnorm, htwo]; ring
      have hab_eq : a + b = s := hsq_inj hadd_sq
      refine ⟨a, Finset.mem_univ a, Prod.ext rfl ?_⟩
      linear_combination -hab_eq
  rw [equidistantTripleCount_subfield_product_eq_univ ι, equidistantTripleCount_eq_sum_univ_sq]
  have hfiber : ∀ (u : K × K) (x : K),
      #((Finset.univ : Finset (K × K)).filter fun v ↦ planarNormSq (u - v) = x) =
        Fintype.card K := by
    intro u x
    rw [← hcircle_card x, ← card_planarCircleAt_eq_card_planarCircle u x]
    congr 1
    ext v
    simp [planarNormSq_sub_comm]
  simp_rw [hfiber]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
  ring

/-- Concrete counterexample on $K = L = \mathbb{F}_3$ (`ringChar (ZMod 3) ≠ 2`) to the equality
`$N = |F|^{5/2}$` on subfield Cartesian products: for $E = \mathbb{F}_3 \times \mathbb{F}_3$,
`equidistantTripleCount E = 297 = 3 ^ 5 + 3 ^ 4 - 3 ^ 3`, whereas both
`(|F| : ℝ) ^ (5 / 2 : ℝ) < 27` and `(#E : ℝ) ^ (5 / 2 : ℝ) = 243 ≠ 297`. -/
theorem equidistantTripleCount_subfield_zmod3_ne_rpow :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let ι : ZMod 3 →+* ZMod 3 := RingHom.id (ZMod 3)
    let E : Finset (ZMod 3 × ZMod 3) :=
      (Finset.univ.map ⟨ι, ι.injective⟩) ×ˢ (Finset.univ.map ⟨ι, ι.injective⟩)
    ringChar (ZMod 3) ≠ 2 ∧
      equidistantTripleCount E = 297 ∧
      (equidistantTripleCount E : ℝ) ≠ (#E : ℝ) ^ (5 / 2 : ℝ) ∧
      (equidistantTripleCount E : ℝ) ≠ (Fintype.card (ZMod 3) : ℝ) ^ (5 / 2 : ℝ) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let ι : ZMod 3 →+* ZMod 3 := RingHom.id (ZMod 3)
  let E : Finset (ZMod 3 × ZMod 3) :=
    (Finset.univ.map ⟨ι, ι.injective⟩) ×ˢ (Finset.univ.map ⟨ι, ι.injective⟩)
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 3]
    decide
  have hN : equidistantTripleCount E = 297 := by
    have h := equidistantTripleCount_subfield_product ι hchar
    simpa [E, ZMod.card 3] using h
  have hEcard : #E = 9 := by
    simp [E, ZMod.card 3]
  have hErpow : (#E : ℝ) ^ (5 / 2 : ℝ) = 243 := by
    rw [hEcard]
    push_cast
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (3 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hFrpow_lt : (Fintype.card (ZMod 3) : ℝ) ^ (5 / 2 : ℝ) < 27 := by
    rw [ZMod.card 3]
    calc
      (3 : ℝ) ^ (5 / 2 : ℝ) < (3 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 27 := by norm_num
  refine ⟨hchar, hN, ?_, ?_⟩
  · rw [hN, hErpow]
    norm_num
  · rw [hN]
    linarith

end SubfieldAndIsotropic

end Papers.arxiv_1610_03172
