module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgis Petridis, "Pinned algebraic
   distances determined by Cartesian products in $\mathbb{F}_p^2$", arXiv:1610.03172v2,
   https://arxiv.org/abs/1610.03172v2. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1610_03172.Basic
public import Papers.arxiv_1610_03172.RudnevIncidence

/-!
# Coordinate Reduction and Three-Dimensional Point–Plane Construction

This module formalizes the coordinate reduction, degenerate-triple bound, and First–Second steps
of Section 4 of Giorgis Petridis, *Pinned algebraic distances determined by Cartesian products in
$\mathbb{F}_p^2$* (`arXiv:1610.03172v2`, `Cart_Dist.tex`):

1. **Coordinate expansion and degenerate-triple bound** (`Cart_Dist.tex`, lines 235–244):
   - `Papers.arxiv_1610_03172.planarNormSq_sub_eq_iff_coord`: for $u, v, w \in F^2$,
     $\|u - v\| = \|u - w\|$ holds if and only if
     $2 u_1 (v_1 - w_1) + 2 u_2 (v_2 - w_2) - (v_2^2 - w_2^2) = v_1^2 - w_1^2$.
   - `Papers.arxiv_1610_03172.planarNormSq_sub_eq_iff_tripleDot`: equivalent three-space dot
     product identity $(2 u_1, v_2 - w_2, v_2^2 - w_2^2) \cdot (v_1 - w_1, 2 u_2, -1) =
     v_1^2 - w_1^2$.
   - `Papers.arxiv_1610_03172.card_degenerate_equidistant_triples_le`: over any field $F$ with
     $\mathrm{char}(F) \neq 2$, the number of equidistant triples $(u, v, w) \in (A \times A)^3$
     satisfying $v_1 = w_1$ or $v_2 = w_2$ is at most $4 |A|^4$.
2. **Three-dimensional point–plane construction and exact cardinalities** (`Cart_Dist.tex`,
   lines 247–260, First and Second steps):
   - `Papers.arxiv_1610_03172.cartesianPointSet` ($P = \{ (2 u_1, v_2 - w_2, v_2^2 - w_2^2) :
     u_1, v_2, w_2 \in A,\, v_2 \neq w_2 \}$) and `Papers.arxiv_1610_03172.cartesianPlaneSet`
     ($\Pi = \{ \{x \in F^3 : x \cdot (v_1 - w_1, 2 u_2, -1) = v_1^2 - w_1^2\} : u_2, v_1, w_1 \in
     A,\, v_1 \neq w_1 \}$), with injectivity of the parameterizations over any field of odd
     characteristic, exact cardinalities $|P| = |\Pi| = |A|^3 - |A|^2 \le |A|^3$, exact bijection
     between non-degenerate equidistant triples and `affineSubspaceIncidences P Π`, and the
     decomposition bound $N \le I(P, \Pi) + 4 |A|^4$.

## Main declarations

- `Papers.arxiv_1610_03172.planarNormSq_sub_eq_iff_coord`,
  `Papers.arxiv_1610_03172.planarNormSq_sub_eq_iff_tripleDot`,
  `Papers.arxiv_1610_03172.card_degenerate_equidistant_triples_le`: coordinate reduction and
  $4 |A|^4$ upper bound on degenerate equidistant triples ($v_1 = w_1$ or $v_2 = w_2$).
- `Papers.arxiv_1610_03172.cartesianPointMap`,
  `Papers.arxiv_1610_03172.cartesianPlaneMap`,
  `Papers.arxiv_1610_03172.isHyperplane_cartesianPlaneMap`,
  `Papers.arxiv_1610_03172.pair_eq_of_sub_and_sq_sub_eq`,
  `Papers.arxiv_1610_03172.injOn_cartesianPointMap`,
  `Papers.arxiv_1610_03172.injOn_cartesianPlaneMap`: three-space point and affine-plane maps
  and odd-characteristic injectivity.
- `Papers.arxiv_1610_03172.cartesianPointSet`,
  `Papers.arxiv_1610_03172.cartesianPlaneSet`,
  `Papers.arxiv_1610_03172.isHyperplane_mem_cartesianPlaneSet`,
  `Papers.arxiv_1610_03172.card_cartesianPointSet`,
  `Papers.arxiv_1610_03172.card_cartesianPlaneSet`,
  `Papers.arxiv_1610_03172.card_cartesianPointSet_eq_card_cartesianPlaneSet`,
  `Papers.arxiv_1610_03172.card_cartesianPointSet_le_cube`,
  `Papers.arxiv_1610_03172.card_nondegenerate_equidistant_triples_eq_incidences`,
  `Papers.arxiv_1610_03172.equidistantTripleCount_cartesian_le_add_incidences`: point/plane
  families $P$ and $\Pi$, exact cardinalities $|P| = |\Pi| = |A|^3 - |A|^2 \le |A|^3$, and
  reduction of $N$ to `affineSubspaceIncidences P Π + 4 * #A ^ 4`.

## Source correspondence

- `Cart_Dist.tex` (`arXiv:1610.03172v2`):
  - Section 4, coordinate identity and degenerate $v_i = w_i$ bound (lines 235–244):
    `planarNormSq_sub_eq_iff_coord`, `planarNormSq_sub_eq_iff_tripleDot`,
    `card_degenerate_equidistant_triples_le`.
  - Section 4, First and Second steps (lines 247–260): `cartesianPointSet`, `cartesianPlaneSet`,
    `isHyperplane_mem_cartesianPlaneSet`, `card_cartesianPointSet`, `card_cartesianPlaneSet`,
    `card_cartesianPointSet_le_cube`, `card_nondegenerate_equidistant_triples_eq_incidences`,
    `equidistantTripleCount_cartesian_le_add_incidences`.

## Implementation notes

- Section 4, coordinate expansion and Second step (`Cart_Dist.tex`, lines 237–259): expanding
  $\|u - v\| = \|u - w\|$ gives $-(v_2^2 - w_2^2)$ rather than $+(v_2^2 - w_2^2)$ on line 237
  (hence $2 u_2 = v_2 + w_2$ on line 239 and third normal coordinate $-1$ on lines 243 and 253);
  line 253 also writes `x \in \Fq^2` for `x \in \F^3`; and for distinct $v_2 \neq w_2$ in $A$ and
  arbitrary $u_1 \in A$, the exact cardinality of $P$ (and $\Pi$) on line 259 is
  $|A|(|A| - 1)|A| = |A|^3 - |A|^2$ rather than $|A|^3 - 2|A|^2 + |A|$. Both the degenerate-triple
  bound $\le 4 |A|^4$ and the upper bound $|P| = |\Pi| \le |A|^3$ hold unchanged. Compiling
  $\mathbb{F}_3$ counterexamples live in `Papers.arxiv_1610_03172.CartesianDistances`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1610_03172

open Finset PlanarDistance

/-! ### 1. Coordinate identity and degenerate equidistant triples ($v_1 = w_1$ or $v_2 = w_2$) -/

section CoordinateReduction

/-- Coordinate form of planar equidistance $\|u - v\| = \|u - w\|$:
$(u_1 - v_1)^2 + (u_2 - v_2)^2 = (u_1 - w_1)^2 + (u_2 - w_2)^2$ holds over any commutative ring $F$
if and only if $2 u_1 (v_1 - w_1) + 2 u_2 (v_2 - w_2) - (v_2^2 - w_2^2) = v_1^2 - w_1^2$
(equivalently, $2 u_1 (v_1 - w_1) + 2 u_2 (v_2 - w_2) + (w_2^2 - v_2^2) = v_1^2 - w_1^2$). -/
theorem planarNormSq_sub_eq_iff_coord {F : Type*} [CommRing F] (u v w : F × F) :
    planarNormSq (u - v) = planarNormSq (u - w) ↔
      2 * u.1 * (v.1 - w.1) + 2 * u.2 * (v.2 - w.2) - (v.2 ^ 2 - w.2 ^ 2) =
        v.1 ^ 2 - w.1 ^ 2 := by
  simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linear_combination -h

/-- Three-space dot-product form of planar equidistance:
$\|u - v\| = \|u - w\|$ holds if and only if
$(2 u_1, v_2 - w_2, v_2^2 - w_2^2) \cdot (v_1 - w_1, 2 u_2, -1) = v_1^2 - w_1^2$
(equivalently, $(2 u_1, v_2 - w_2, w_2^2 - v_2^2) \cdot (v_1 - w_1, 2 u_2, 1) = v_1^2 - w_1^2$). -/
theorem planarNormSq_sub_eq_iff_tripleDot {F : Type*} [CommRing F] (u v w : F × F) :
    planarNormSq (u - v) = planarNormSq (u - w) ↔
      tripleDot (2 * u.1, v.2 - w.2, v.2 ^ 2 - w.2 ^ 2) (v.1 - w.1, 2 * u.2, -1) =
        v.1 ^ 2 - w.1 ^ 2 := by
  rw [planarNormSq_sub_eq_iff_coord, tripleDot_apply]
  constructor <;> intro h <;> linear_combination h

/-- Over a field $F$ of characteristic $\neq 2$, the number of equidistant triples
$(u, v, w) \in (A \times A)^3$ with $v_1 = w_1$ is at most $2 |A|^4$: either $v_2 = w_2$
(at most $|A|^4$ triples) or $2 u_2 = v_2 + w_2$ (at most $|A|^4$ triples since $2$ is
invertible). -/
private theorem card_equidistant_fst_eq_le {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    #(((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧ t.2.1.1 = t.2.2.1) ≤
      2 * #A ^ 4 := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  set E : Finset (F × F) := A ×ˢ A
  set S₁ : Finset ((F × F) × (F × F) × (F × F)) :=
    (E ×ˢ E ×ˢ E).filter fun t ↦ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 = t.2.2.2
  set S₂ : Finset ((F × F) × (F × F) × (F × F)) :=
    (E ×ˢ E ×ˢ E).filter fun t ↦ t.2.1.1 = t.2.2.1 ∧ 2 * t.1.2 = t.2.1.2 + t.2.2.2
  have hsub :
      ((E ×ˢ E ×ˢ E).filter fun t ↦
          planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧ t.2.1.1 = t.2.2.1) ⊆
        S₁ ∪ S₂ := by
    intro ⟨u, v, w⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨hmem, heq, hv1⟩
    rw [planarNormSq_sub_eq_iff_coord, hv1, sub_self, mul_zero, zero_add] at heq
    have hfac : (v.2 - w.2) * (2 * u.2 - (v.2 + w.2)) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hsub0 | hsum0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hv1, sub_eq_zero.mp hsub0⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hv1, ?_⟩)
      linear_combination hsum0
  have h4 : #((A ×ˢ A) ×ˢ (A ×ˢ A)) = #A ^ 4 := by
    simp only [Finset.card_product]
    ring
  have hcard₁ : #S₁ ≤ #A ^ 4 := by
    rw [← h4]
    refine Finset.card_le_card_of_injOn
      (fun t : (F × F) × (F × F) × (F × F) ↦ (t.1, t.2.1))
      (fun ⟨u, v, w⟩ ht ↦ ?_)
      (fun ⟨u₁, v₁, w₁⟩ ht₁ ⟨u₂, v₂, w₂⟩ ht₂ hEq ↦ ?_)
    · rcases Finset.mem_filter.mp ht with ⟨hmem, -⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hvw⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hu, (Finset.mem_product.mp hvw).1⟩)
    · rcases Finset.mem_filter.mp ht₁ with ⟨-, hv1₁, hv2₁⟩
      rcases Finset.mem_filter.mp ht₂ with ⟨-, hv1₂, hv2₂⟩
      have hu : u₁ = u₂ := (Prod.mk.inj hEq).1
      have hv : v₁ = v₂ := (Prod.mk.inj hEq).2
      have hw : w₁ = w₂ := Prod.ext (hv1₁.symm.trans (by rw [hv, hv1₂]))
        (hv2₁.symm.trans (by rw [hv, hv2₂]))
      exact Prod.ext hu (Prod.ext hv hw)
  have hcard₂ : #S₂ ≤ #A ^ 4 := by
    rw [← h4]
    refine Finset.card_le_card_of_injOn
      (fun t : (F × F) × (F × F) × (F × F) ↦ ((t.1.1, t.2.1.1), (t.2.1.2, t.2.2.2)))
      (fun ⟨u, v, w⟩ ht ↦ ?_)
      (fun ⟨u₁, v₁, w₁⟩ ht₁ ⟨u₂, v₂, w₂⟩ ht₂ hEq ↦ ?_)
    · rcases Finset.mem_filter.mp ht with ⟨hmem, -⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hvw⟩
      rcases Finset.mem_product.mp hvw with ⟨hv, hw⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hu).1, (Finset.mem_product.mp hv).1⟩,
         Finset.mem_product.mpr ⟨(Finset.mem_product.mp hv).2, (Finset.mem_product.mp hw).2⟩⟩)
    · rcases Finset.mem_filter.mp ht₁ with ⟨-, hw1₁, hu2₁⟩
      rcases Finset.mem_filter.mp ht₂ with ⟨-, hw1₂, hu2₂⟩
      have hfst := (Prod.mk.inj hEq).1
      have hsnd := (Prod.mk.inj hEq).2
      have hu1 : u₁.1 = u₂.1 := (Prod.mk.inj hfst).1
      have hv1 : v₁.1 = v₂.1 := (Prod.mk.inj hfst).2
      have hv2 : v₁.2 = v₂.2 := (Prod.mk.inj hsnd).1
      have hw2 : w₁.2 = w₂.2 := (Prod.mk.inj hsnd).2
      have hw1 : w₁.1 = w₂.1 := hw1₁.symm.trans (hv1.trans hw1₂)
      have hu2 : u₁.2 = u₂.2 := by
        apply mul_left_cancel₀ htwo
        rw [hu2₁, hu2₂, hv2, hw2]
      exact Prod.ext (Prod.ext hu1 hu2) (Prod.ext (Prod.ext hv1 hv2) (Prod.ext hw1 hw2))
  calc
    #((E ×ˢ E ×ˢ E).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧ t.2.1.1 = t.2.2.1)
      ≤ #(S₁ ∪ S₂) := Finset.card_le_card hsub
    _ ≤ #S₁ + #S₂ := Finset.card_union_le S₁ S₂
    _ ≤ #A ^ 4 + #A ^ 4 := add_le_add hcard₁ hcard₂
    _ = 2 * #A ^ 4 := by ring

/-- Degenerate equidistant-triple bound: over any field $F$ of characteristic $\neq 2$, the number
of solutions $(u, v, w) \in (A \times A)^3$ to $\|u - v\| = \|u - w\|$ satisfying $v_1 = w_1$ or
$v_2 = w_2$ is at most $4 |A|^4$. -/
theorem card_degenerate_equidistant_triples_le {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    #(((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
          (t.2.1.1 = t.2.2.1 ∨ t.2.1.2 = t.2.2.2)) ≤
      4 * #A ^ 4 := by
  set E : Finset (F × F) := A ×ˢ A
  set D₁ := (E ×ˢ E ×ˢ E).filter fun t ↦
    planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧ t.2.1.1 = t.2.2.1
  set D₂ := (E ×ˢ E ×ˢ E).filter fun t ↦
    planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧ t.2.1.2 = t.2.2.2
  have hunion :
      ((E ×ˢ E ×ˢ E).filter fun t ↦
          planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
            (t.2.1.1 = t.2.2.1 ∨ t.2.1.2 = t.2.2.2)) = D₁ ∪ D₂ := by
    ext t
    simp only [D₁, D₂, Finset.mem_filter, Finset.mem_union]
    tauto
  have hswap : #D₂ = #D₁ := by
    let sw : ((F × F) × (F × F) × (F × F)) ≃ ((F × F) × (F × F) × (F × F)) :=
      { toFun := fun ⟨u, v, w⟩ ↦ (u.swap, v.swap, w.swap)
        invFun := fun ⟨u, v, w⟩ ↦ (u.swap, v.swap, w.swap)
        left_inv := fun ⟨_, _, _⟩ ↦ by simp
        right_inv := fun ⟨_, _, _⟩ ↦ by simp }
    refine Finset.card_equiv sw fun ⟨u, v, w⟩ ↦ ?_
    have hnorm : ∀ p q : F × F, planarNormSq (p.swap - q.swap) = planarNormSq (p - q) := by
      intro p q
      simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap]
      ring
    simp only [D₁, D₂, E, sw, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_product,
      Prod.fst_swap, Prod.snd_swap, hnorm]
    tauto
  calc
    #(((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
          (t.2.1.1 = t.2.2.1 ∨ t.2.1.2 = t.2.2.2))
      = #(D₁ ∪ D₂) := congrArg Finset.card hunion
    _ ≤ #D₁ + #D₂ := Finset.card_union_le D₁ D₂
    _ = 2 * #D₁ := by rw [hswap]; ring
    _ ≤ 2 * (2 * #A ^ 4) := Nat.mul_le_mul_left 2 (card_equidistant_fst_eq_le hchar A)
    _ = 4 * #A ^ 4 := by ring

end CoordinateReduction

/-! ### 2. Three-dimensional point and plane families $P$ and $\Pi$ (First & Second steps) -/

section PointPlaneConstruction

/-- Three-dimensional point parameterization
$(u_1, v_2, w_2) \mapsto (2 u_1, v_2 - w_2, v_2^2 - w_2^2)$ on $F^3$. -/
def cartesianPointMap {F : Type*} [CommRing F] (p : F × F × F) : F × F × F :=
  (2 * p.1, p.2.1 - p.2.2, p.2.1 ^ 2 - p.2.2 ^ 2)

theorem cartesianPointMap_def {F : Type*} [CommRing F] (p : F × F × F) :
    cartesianPointMap p = (2 * p.1, p.2.1 - p.2.2, p.2.1 ^ 2 - p.2.2 ^ 2) := rfl

@[simp, grind =]
theorem cartesianPointMap_apply {F : Type*} [CommRing F] (u₁ v₂ w₂ : F) :
    cartesianPointMap (u₁, v₂, w₂) = (2 * u₁, v₂ - w₂, v₂ ^ 2 - w₂ ^ 2) := rfl

/-- Three-dimensional affine plane parameterization
$(u_2, v_1, w_1) \mapsto \{ x \in F^3 : x \cdot (v_1 - w_1, 2 u_2, -1) = v_1^2 - w_1^2 \}$. -/
def cartesianPlaneMap {F : Type*} [CommRing F] (q : F × F × F) :
    AffineSubspace F (F × F × F) :=
  dotPlane (q.2.1 - q.2.2, 2 * q.1, -1) (q.2.1 ^ 2 - q.2.2 ^ 2)

theorem cartesianPlaneMap_def {F : Type*} [CommRing F] (q : F × F × F) :
    cartesianPlaneMap q = dotPlane (q.2.1 - q.2.2, 2 * q.1, -1) (q.2.1 ^ 2 - q.2.2 ^ 2) := rfl

@[simp, grind =]
theorem cartesianPlaneMap_apply {F : Type*} [CommRing F] (u₂ v₁ w₁ : F) :
    cartesianPlaneMap (u₂, v₁, w₁) = dotPlane (v₁ - w₁, 2 * u₂, -1) (v₁ ^ 2 - w₁ ^ 2) := rfl

/-- Every plane produced by `cartesianPlaneMap` is a genuine affine hyperplane in $F^3$, since the
third coordinate of its normal vector $(v_1 - w_1, 2 u_2, -1)$ is $-1 \neq 0$. -/
theorem isHyperplane_cartesianPlaneMap {F : Type*} [Field F] (q : F × F × F) :
    IsAffineHyperplane (cartesianPlaneMap q) := by
  refine isHyperplane_dotPlane (fun h0 ↦ ?_) _
  exact neg_ne_zero.mpr one_ne_zero (Prod.mk.inj (Prod.mk.inj h0).2).2

/-- Over a field $F$ of characteristic $\neq 2$, $(\alpha - \beta, \alpha^2 - \beta^2)$ uniquely
determines the ordered pair $(\alpha, \beta)$ whenever $\alpha \neq \beta$: dividing
$\alpha^2 - \beta^2 = (\alpha - \beta)(\alpha + \beta)$ by $\alpha - \beta \neq 0$ recovers
$\alpha + \beta$, and odd characteristic recovers $(\alpha, \beta)$ from
$(\alpha - \beta, \alpha + \beta)$. -/
theorem pair_eq_of_sub_and_sq_sub_eq {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {a₁ b₁ a₂ b₂ : F} (hne : a₁ ≠ b₁)
    (hsub : a₁ - b₁ = a₂ - b₂) (hsq : a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hdiff_ne : a₁ - b₁ ≠ 0 := sub_ne_zero.mpr hne
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    apply mul_left_cancel₀ hdiff_ne
    calc
      (a₁ - b₁) * (a₁ + b₁) = a₁ ^ 2 - b₁ ^ 2 := by ring
      _ = a₂ ^ 2 - b₂ ^ 2 := hsq
      _ = (a₂ - b₂) * (a₂ + b₂) := by ring
      _ = (a₁ - b₁) * (a₂ + b₂) := by rw [hsub]
  constructor
  · apply mul_left_cancel₀ htwo
    linear_combination hsub + hsum
  · apply mul_left_cancel₀ htwo
    linear_combination hsum - hsub

/-- Injectivity of `cartesianPointMap` on triples $(u_1, v_2, w_2)$ with $v_2 \neq w_2$ over any
field of characteristic $\neq 2$. -/
theorem injOn_cartesianPointMap {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    Set.InjOn (cartesianPointMap (F := F)) {p : F × F × F | p.2.1 ≠ p.2.2} := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  intro ⟨u₁, v₁, w₁⟩ hp₁ ⟨u₂, v₂, w₂⟩ _ hEq
  have hx : 2 * u₁ = 2 * u₂ := (Prod.mk.inj hEq).1
  have hy : v₁ - w₁ = v₂ - w₂ := (Prod.mk.inj (Prod.mk.inj hEq).2).1
  have hz : v₁ ^ 2 - w₁ ^ 2 = v₂ ^ 2 - w₂ ^ 2 := (Prod.mk.inj (Prod.mk.inj hEq).2).2
  obtain ⟨hv, hw⟩ := pair_eq_of_sub_and_sq_sub_eq hchar hp₁ hy hz
  exact Prod.ext (mul_left_cancel₀ htwo hx) (Prod.ext hv hw)

/-- Injectivity of `cartesianPlaneMap` on triples $(u_2, v_1, w_1)$ with $v_1 \neq w_1$ over any
field of characteristic $\neq 2$. -/
theorem injOn_cartesianPlaneMap {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    Set.InjOn (cartesianPlaneMap (F := F)) {q : F × F × F | q.2.1 ≠ q.2.2} := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  intro ⟨u₁, v₁, w₁⟩ hq₁ ⟨u₂, v₂, w₂⟩ _ hEq
  have hEq' : dotPlane (-(v₁ - w₁), -(2 * u₁), 1) (-(v₁ ^ 2 - w₁ ^ 2)) =
      dotPlane (-(v₂ - w₂), -(2 * u₂), 1) (-(v₂ ^ 2 - w₂ ^ 2)) := by
    ext x
    have hx := SetLike.ext_iff.mp hEq x
    simp only [cartesianPlaneMap_apply, mem_dotPlane_iff, tripleDot_def] at hx ⊢
    exact ⟨fun h ↦ by linear_combination -hx.mp (by linear_combination -h),
      fun h ↦ by linear_combination -hx.mpr (by linear_combination -h)⟩
  rw [dotPlane_unit_last_eq_iff] at hEq'
  rcases hEq' with ⟨hsub, hu, hsq⟩
  obtain ⟨hv, hw⟩ := pair_eq_of_sub_and_sq_sub_eq hchar hq₁ (neg_inj.mp hsub) (neg_inj.mp hsq)
  exact Prod.ext (mul_left_cancel₀ htwo (neg_inj.mp hu)) (Prod.ext hv hw)

/-- The finite point set $P = \{ (2 u_1, v_2 - w_2, v_2^2 - w_2^2) : u_1 \in A,\,
(v_2, w_2) \in A.\mathrm{offDiag} \} \subseteq F^3$ associated to $A \subseteq F$. -/
def cartesianPointSet {F : Type*} [CommRing F] [DecidableEq F] (A : Finset F) :
    Finset (F × F × F) :=
  (A ×ˢ A.offDiag).image cartesianPointMap

/-- The finite plane family $\Pi = \{ \mathrm{cartesianPlaneMap}(u_2, v_1, w_1) : u_2 \in A,\,
(v_1, w_1) \in A.\mathrm{offDiag} \}$ of affine planes in $F^3$ associated to $A \subseteq F$. -/
noncomputable def cartesianPlaneSet {F : Type*} [CommRing F] (A : Finset F) :
    Finset (AffineSubspace F (F × F × F)) := by
  classical
  exact (A ×ˢ A.offDiag).image cartesianPlaneMap

theorem cartesianPointSet_def {F : Type*} [CommRing F] [DecidableEq F] (A : Finset F) :
    cartesianPointSet A = (A ×ˢ A.offDiag).image cartesianPointMap := rfl

@[simp, grind =]
theorem mem_cartesianPointSet_iff {F : Type*} [CommRing F] [DecidableEq F] {A : Finset F}
    {x : F × F × F} :
    x ∈ cartesianPointSet A ↔
      ∃ u₁ ∈ A, ∃ v₂ ∈ A, ∃ w₂ ∈ A, v₂ ≠ w₂ ∧ cartesianPointMap (u₁, v₂, w₂) = x := by
  simp only [cartesianPointSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_offDiag,
    Prod.exists]
  constructor
  · rintro ⟨u₁, v₂, w₂, ⟨hu₁, hv₂, hw₂, hne⟩, rfl⟩
    exact ⟨u₁, hu₁, v₂, hv₂, w₂, hw₂, hne, rfl⟩
  · rintro ⟨u₁, hu₁, v₂, hv₂, w₂, hw₂, hne, rfl⟩
    exact ⟨u₁, v₂, w₂, ⟨hu₁, hv₂, hw₂, hne⟩, rfl⟩

@[simp, grind =]
theorem mem_cartesianPlaneSet_iff {F : Type*} [CommRing F] {A : Finset F}
    {π : AffineSubspace F (F × F × F)} :
    π ∈ cartesianPlaneSet A ↔
      ∃ u₂ ∈ A, ∃ v₁ ∈ A, ∃ w₁ ∈ A, v₁ ≠ w₁ ∧ cartesianPlaneMap (u₂, v₁, w₁) = π := by
  classical
  change π ∈ (A ×ˢ A.offDiag).image cartesianPlaneMap ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨u₂, v₁, w₁, ⟨hu₂, hv₁, hw₁, hne⟩, rfl⟩
    exact ⟨u₂, hu₂, v₁, hv₁, w₁, hw₁, hne, rfl⟩
  · rintro ⟨u₂, hu₂, v₁, hv₁, w₁, hw₁, hne, rfl⟩
    exact ⟨u₂, v₁, w₁, ⟨hu₂, hv₁, hw₁, hne⟩, rfl⟩

/-- Every element of `cartesianPlaneSet A` over a field $F$ is an affine hyperplane in $F^3$. -/
theorem isHyperplane_mem_cartesianPlaneSet {F : Type*} [Field F] {A : Finset F}
    {π : AffineSubspace F (F × F × F)} (hπ : π ∈ cartesianPlaneSet A) :
    IsAffineHyperplane π := by
  obtain ⟨u₂, -, v₁, -, w₁, -, -, rfl⟩ := mem_cartesianPlaneSet_iff.mp hπ
  exact isHyperplane_cartesianPlaneMap (u₂, v₁, w₁)

/-- Exact cardinality of `cartesianPointSet A` over a field of characteristic $\neq 2$:
$|P| = |A|^3 - |A|^2$ (from $|A|$ choices for $u_1$ and $|A|(|A| - 1) = |A|^2 - |A|$ off-diagonal
pairs $(v_2, w_2) \in A^2$). -/
theorem card_cartesianPointSet {F : Type*} [Field F] [DecidableEq F] (hchar : ringChar F ≠ 2)
    (A : Finset F) :
    #(cartesianPointSet A) = #A ^ 3 - #A ^ 2 := by
  rw [cartesianPointSet_def, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.offDiag_card, Nat.mul_sub,
      show #A * (#A * #A) = #A ^ 3 by ring, show #A * #A = #A ^ 2 by ring]
  · refine (injOn_cartesianPointMap hchar).mono fun ⟨u₁, v₂, w₂⟩ hp ↦ ?_
    exact (Finset.mem_offDiag.mp (Finset.mem_product.mp hp).2).2.2

/-- Exact cardinality of `cartesianPlaneSet A` over a field of characteristic $\neq 2$:
$|\Pi| = |A|^3 - |A|^2$. -/
theorem card_cartesianPlaneSet {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (A : Finset F) :
    #(cartesianPlaneSet A) = #A ^ 3 - #A ^ 2 := by
  classical
  change #((A ×ˢ A.offDiag).image cartesianPlaneMap) = #A ^ 3 - #A ^ 2
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.offDiag_card, Nat.mul_sub,
      show #A * (#A * #A) = #A ^ 3 by ring, show #A * #A = #A ^ 2 by ring]
  · refine (injOn_cartesianPlaneMap hchar).mono fun ⟨u₂, v₁, w₁⟩ hq ↦ ?_
    exact (Finset.mem_offDiag.mp (Finset.mem_product.mp hq).2).2.2

/-- Equality of point and plane family cardinalities $|P| = |\Pi|$ over any field of odd
characteristic. -/
theorem card_cartesianPointSet_eq_card_cartesianPlaneSet {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    #(cartesianPointSet A) = #(cartesianPlaneSet A) := by
  rw [card_cartesianPointSet hchar, card_cartesianPlaneSet hchar]

/-- Cubic upper bound $|P| \le |A|^3$ on `cartesianPointSet A`. -/
theorem card_cartesianPointSet_le_cube {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    #(cartesianPointSet A) ≤ #A ^ 3 := by
  rw [card_cartesianPointSet hchar]
  exact Nat.sub_le _ _

/-- Exact bijection between non-degenerate equidistant triples $(u, v, w) \in (A \times A)^3$
(those with $v_1 \neq w_1$ and $v_2 \neq w_2$) and point-plane incidences between
`cartesianPointSet A` and `cartesianPlaneSet A`. -/
theorem card_nondegenerate_equidistant_triples_eq_incidences {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    #(((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
          t.2.1.1 ≠ t.2.2.1 ∧ t.2.1.2 ≠ t.2.2.2) =
      affineSubspaceIncidences (cartesianPointSet A) (cartesianPlaneSet A) := by
  classical
  rw [affineSubspaceIncidences_eq_card_filter]
  refine Finset.card_bij
    (fun t _ ↦ (cartesianPointMap (t.1.1, t.2.1.2, t.2.2.2),
      cartesianPlaneMap (t.1.2, t.2.1.1, t.2.2.1)))
    (fun ⟨u, v, w⟩ ht ↦ ?_)
    (fun ⟨u₁, v₁, w₁⟩ ht₁ ⟨u₂, v₂, w₂⟩ ht₂ hEq ↦ ?_)
    (fun ⟨p, π⟩ hinc ↦ ?_)
  · rcases Finset.mem_filter.mp ht with ⟨hmem, heq, hv1, hv2⟩
    rcases Finset.mem_product.mp hmem with ⟨hu, hvw⟩
    rcases Finset.mem_product.mp hvw with ⟨hv, hw⟩
    rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
    rcases Finset.mem_product.mp hv with ⟨hv1A, hv2A⟩
    rcases Finset.mem_product.mp hw with ⟨hw1A, hw2A⟩
    have hp : cartesianPointMap (u.1, v.2, w.2) ∈ cartesianPointSet A :=
      mem_cartesianPointSet_iff.mpr ⟨u.1, hu1, v.2, hv2A, w.2, hw2A, hv2, rfl⟩
    have hπ : cartesianPlaneMap (u.2, v.1, w.1) ∈ cartesianPlaneSet A :=
      mem_cartesianPlaneSet_iff.mpr ⟨u.2, hu2, v.1, hv1A, w.1, hw1A, hv1, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hπ⟩, ?_⟩
    rw [cartesianPointMap_apply, cartesianPlaneMap_apply, mem_dotPlane_iff]
    exact (planarNormSq_sub_eq_iff_tripleDot u v w).mp heq
  · rcases Finset.mem_filter.mp ht₁ with ⟨-, -, hv1₁, hv2₁⟩
    rcases Finset.mem_filter.mp ht₂ with ⟨-, -, hv1₂, hv2₂⟩
    have hpEq := injOn_cartesianPointMap hchar (show v₁.2 ≠ w₁.2 from hv2₁)
      (show v₂.2 ≠ w₂.2 from hv2₂) (Prod.mk.inj hEq).1
    have hπEq := injOn_cartesianPlaneMap hchar (show v₁.1 ≠ w₁.1 from hv1₁)
      (show v₂.1 ≠ w₂.1 from hv1₂) (Prod.mk.inj hEq).2
    have hu1 : u₁.1 = u₂.1 := (Prod.mk.inj hpEq).1
    have hv2 : v₁.2 = v₂.2 := (Prod.mk.inj (Prod.mk.inj hpEq).2).1
    have hw2 : w₁.2 = w₂.2 := (Prod.mk.inj (Prod.mk.inj hpEq).2).2
    have hu2 : u₁.2 = u₂.2 := (Prod.mk.inj hπEq).1
    have hv1 : v₁.1 = v₂.1 := (Prod.mk.inj (Prod.mk.inj hπEq).2).1
    have hw1 : w₁.1 = w₂.1 := (Prod.mk.inj (Prod.mk.inj hπEq).2).2
    exact Prod.ext (Prod.ext hu1 hu2) (Prod.ext (Prod.ext hv1 hv2) (Prod.ext hw1 hw2))
  · rcases Finset.mem_filter.mp hinc with ⟨hpπ, hp_in_π⟩
    rcases Finset.mem_product.mp hpπ with ⟨hp, hπ⟩
    obtain ⟨u₁, hu₁, v₂, hv₂, w₂, hw₂, hne₂, rfl⟩ := mem_cartesianPointSet_iff.mp hp
    obtain ⟨u₂, hu₂, v₁, hv₁, w₁, hw₁, hne₁, rfl⟩ := mem_cartesianPlaneSet_iff.mp hπ
    rw [cartesianPointMap_apply, cartesianPlaneMap_apply, mem_dotPlane_iff] at hp_in_π
    refine ⟨((u₁, u₂), (v₁, v₂), (w₁, w₂)), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_, hne₁, hne₂⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩,
          Finset.mem_product.mpr ⟨hw₁, hw₂⟩⟩⟩
    · exact (planarNormSq_sub_eq_iff_tripleDot (u₁, u₂) (v₁, v₂) (w₁, w₂)).mpr hp_in_π

/-- Decomposition bound for $N = \mathrm{equidistantTripleCount}\,(A \times A)$: over any field $F$
of characteristic $\neq 2$,
$N \le \mathrm{affineSubspaceIncidences}\, P\, \Pi + 4 |A|^4$. -/
theorem equidistantTripleCount_cartesian_le_add_incidences {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    equidistantTripleCount (A ×ˢ A) ≤
      affineSubspaceIncidences (cartesianPointSet A) (cartesianPlaneSet A) + 4 * #A ^ 4 := by
  rw [equidistantTripleCount_eq_card_filter,
    ← card_nondegenerate_equidistant_triples_eq_incidences hchar A]
  set E : Finset (F × F) := A ×ˢ A
  set T := (E ×ˢ E ×ˢ E).filter fun t ↦ planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2)
  set Tnondeg := (E ×ˢ E ×ˢ E).filter fun t ↦
    planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
      t.2.1.1 ≠ t.2.2.1 ∧ t.2.1.2 ≠ t.2.2.2
  set Tdeg := (E ×ˢ E ×ˢ E).filter fun t ↦
    planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
      (t.2.1.1 = t.2.2.1 ∨ t.2.1.2 = t.2.2.2)
  have hcover : T ⊆ Tnondeg ∪ Tdeg := by
    intro ⟨u, v, w⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨hmem, heq⟩
    by_cases h1 : v.1 = w.1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, heq, Or.inl h1⟩)
    · by_cases h2 : v.2 = w.2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, heq, Or.inr h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, heq, h1, h2⟩)
  calc
    #T ≤ #(Tnondeg ∪ Tdeg) := Finset.card_le_card hcover
    _ ≤ #Tnondeg + #Tdeg := Finset.card_union_le _ _
    _ ≤ #Tnondeg + 4 * #A ^ 4 :=
      Nat.add_le_add_left (card_degenerate_equidistant_triples_le hchar A) _

end PointPlaneConstruction

end Papers.arxiv_1610_03172
