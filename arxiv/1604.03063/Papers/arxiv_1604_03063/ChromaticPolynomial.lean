module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Papers.arxiv_1604_03063.GraphBrokenCircuits

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max

/-!
# The Chromatic Polynomial and Broken-Circuit Formulas

This module formalizes Section 3 (*The chromatic polynomial*) of Darij Grinberg,
*Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), under standard Lean axioms.

All results are stated directly on the canonical `SimpleGraph.chromaticPolynomial` carrier while
preserving the paper's full proof chain: monochromatic coloring enumeration on connected
components, the integer-evaluation broken-circuit identity, polynomial root-vanishing over fields
and torsion-free integral domains, two-polynomial uniqueness on `ℕ`, existence and uniqueness of
the chromatic polynomial, the universal multivariate-polynomial specialization argument over
arbitrary commutative coefficient rings, the `𝔉`-free, non-broken-circuit, and empty-set
specializations, and Whitney's classical broken-circuit forest formula.

## Main declarations

- `Papers.arxiv_1604_03063.natCard_edgeSet_subset_eqs_fin`,
  `Papers.arxiv_1604_03063.natCard_edgeSet_subset_eqs_Icc`,
  `Papers.arxiv_1604_03063.lem_eqs_sum1_natCard`,
  `Papers.arxiv_1604_03063.lem_eqs_sum1`: monochromatic `{1, ..., q}`-map counts `q ^ conn(V, B)`
  for graphs and edge subsets `B ⊆ offDiagSym2 V`.
- `Papers.arxiv_1604_03063.lem_chrompol_weak_varis`,
  `Papers.arxiv_1604_03063.lem_chrompol_weak_varis_coloring`,
  `Papers.arxiv_1604_03063.lem_chrompol_weak_empty`,
  `Papers.arxiv_1604_03063.lem_chrompol_weak_empty_coloring`: pointwise evaluation formulas for
  the number of proper `{1, ..., q}`-colorings at `q : ℕ`.
- `Papers.arxiv_1604_03063.prop_poly0_field`,
  `Papers.arxiv_1604_03063.cor_poly0_intdom`,
  `Papers.arxiv_1604_03063.cor_poly0_eq`: vanishing of polynomials with infinitely many roots
  over fields, vanishing on `ℕ`-casts over torsion-free integral domains via `FractionRing`, and
  equality of two polynomials agreeing on `ℕ`.
- `Papers.arxiv_1604_03063.thm_chrompol_exist`,
  `Papers.arxiv_1604_03063.eval_chromaticPolynomial_eq_natCard_properColoring_Icc`,
  `Papers.arxiv_1604_03063.eq_chromaticPolynomial_iff_forall_eval_nat`: existence and uniqueness
  of the chromatic polynomial and canonical identification with `SimpleGraph.chromaticPolynomial`.
- `Papers.arxiv_1604_03063.thm_chrompol_varis`,
  `Papers.arxiv_1604_03063.thm_chrompol_varis_int`,
  `Papers.arxiv_1604_03063.cor_chrompol_K_free`,
  `Papers.arxiv_1604_03063.cor_chrompol_NBC`,
  `Papers.arxiv_1604_03063.thm_chrompol_empty`: weighted broken-circuit expansion of
  `G.chromaticPolynomial` over arbitrary commutative rings and its `𝔉`-free, non-broken-circuit,
  and all-subsets specializations.
- `Papers.arxiv_1604_03063.connCount_add_ncard_edgeSet_of_isAcyclic`,
  `Papers.arxiv_1604_03063.lem_conn_forest`,
  `Papers.arxiv_1604_03063.lem_conn_forest_fromEdgeSet`,
  `Papers.arxiv_1604_03063.isAcyclic_fromEdgeSet_of_isKFree_isGraphBrokenCircuit`,
  `Papers.arxiv_1604_03063.cor_chrompol_NBCfor`: forest component-count formula
  `conn(V, F) = |V| - |F|` and Whitney's broken-circuit theorem for injective edge labelings.
- `Papers.arxiv_1604_03063.chromaticPolynomial_complete_fin3_witness`: concrete non-vacuity
  verification on the complete graph `⊤ : SimpleGraph (Fin 3)`.

## Source correspondence

In `chromatic.tex` (Section 3):

- Theorem 3.1 (`thm.chrompol.exist`, `chromatic.tex:3419–3428`): `thm_chrompol_exist`.
- Definition 3.2 (`def.chrompol`, `chromatic.tex:3430–3438`): `SimpleGraph.chromaticPolynomial`,
  linked via `eval_chromaticPolynomial_eq_natCard_properColoring_Icc` and
  `eq_chromaticPolynomial_iff_forall_eval_nat`.
- Definition 3.3 (`def.conn`, `chromatic.tex:3449–3456`): `connCount` (imported from
  `GraphBrokenCircuits`).
- Theorem 3.4 (`thm.chrompol.empty`, `chromatic.tex:3458–3468`): `thm_chrompol_empty`.
- Theorem 3.5 (`thm.chrompol.varis`, `chromatic.tex:3470–3487`): `thm_chrompol_varis`,
  `thm_chrompol_varis_int`.
- Corollary 3.6 (`cor.chrompol.K-free`, `chromatic.tex:3489–3500`): `cor_chrompol_K_free`.
- Corollary 3.7 (`cor.chrompol.NBC`, `chromatic.tex:3502–3512`): `cor_chrompol_NBC`.
- Lemma 3.8 (`lem.Eqs.sum1`, `chromatic.tex:3534–3543`): `natCard_edgeSet_subset_eqs_fin`,
  `natCard_edgeSet_subset_eqs_Icc`, `lem_eqs_sum1_natCard`, `lem_eqs_sum1`.
- Lemma 3.9 (`lem.chrompol.weak.varis`, `chromatic.tex:3690–3705`): `lem_chrompol_weak_varis`,
  `lem_chrompol_weak_varis_coloring`.
- Lemma 3.10 (`lem.chrompol.weak.empty`, `chromatic.tex:3935–3946`): `lem_chrompol_weak_empty`,
  `lem_chrompol_weak_empty_coloring`.
- Proposition 3.11 (`prop.poly0.field`, `chromatic.tex:3987–3991`): `prop_poly0_field`.
- Corollary 3.12 (`cor.poly0.intdom`, `chromatic.tex:3995–4001`): `cor_poly0_intdom`.
- Corollary 3.13 (`cor.poly0.P1=P2`, `chromatic.tex:4055–4065`): `cor_poly0_eq`.
- Corollary 3.14 (`cor.chrompol.NBCfor`, `chromatic.tex:4613–4624`):
  `isAcyclic_fromEdgeSet_of_isKFree_isGraphBrokenCircuit`,
  `ncard_le_natCard_of_isKFree_isGraphBrokenCircuit`, `cor_chrompol_NBCfor`.
- Lemma 3.15 (`lem.conn.forest`, `chromatic.tex:4639–4644`):
  `connCount_add_ncard_edgeSet_of_isAcyclic`, `lem_conn_forest`, `lem_conn_forest_fromEdgeSet`.
-/

public section

namespace Papers.arxiv_1604_03063

/-! ### 1. Color-Set Bridges and Monochromatic Component Enumeration -/

/-- Bijection between the integer interval `Set.Icc 1 q` and `Fin q`. -/
private def iccOneEquivFin (q : ℕ) : Set.Icc 1 q ≃ Fin q where
  toFun x := ⟨x.1 - 1, by have hx1 := x.2.1; have hx2 := x.2.2; omega⟩
  invFun i := ⟨i.1 + 1, by have hi := i.2; exact ⟨by omega, by omega⟩⟩
  left_inv x := Subtype.ext (by dsimp only; have hx := x.2.1; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

private lemma eqs_comp_equiv {V Y₁ Y₂ : Type*} (e : Y₁ ≃ Y₂) (f : V → Y₁) :
    eqs (e ∘ f) = eqs f := by
  ext p
  simp only [mem_eqs_iff, Function.comp_apply, e.injective.eq_iff]

private lemma isProperColoring_comp_equiv {V Y₁ Y₂ : Type*} (G : SimpleGraph V) (e : Y₁ ≃ Y₂)
    (f : V → Y₁) : IsProperColoring G (e ∘ f) ↔ IsProperColoring G f := by
  simp only [isProperColoring_iff, Function.comp_apply, Ne, e.injective.eq_iff]

private lemma eq_of_walk_of_edgeSet_subset_eqs {V Y : Type*} {H : SimpleGraph V} {f : V → Y}
    (hf : H.edgeSet ⊆ eqs f) : ∀ {u v : V}, H.Walk u v → f u = f v
  | _, _, .nil => rfl
  | _, _, .cons hadj p =>
    ((s_mem_eqs_iff.mp (hf (H.mem_edgeSet.mpr hadj))).2).trans
      (eq_of_walk_of_edgeSet_subset_eqs hf p)

private def connectedComponentFunEquiv {V : Type*} (H : SimpleGraph V) (Y : Type*) :
    (H.ConnectedComponent → Y) ≃ { f : V → Y // H.edgeSet ⊆ eqs f } where
  toFun g := ⟨fun v ↦ g (H.connectedComponentMk v), fun e he ↦ by
    induction e using Sym2.ind with
    | _ s t =>
      have hadj : H.Adj s t := H.mem_edgeSet.mp he
      exact s_mem_eqs_iff.mpr ⟨H.ne_of_adj hadj,
        congrArg g (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)⟩⟩
  invFun f := SimpleGraph.ConnectedComponent.lift f.1 fun _ _ p _ ↦
    eq_of_walk_of_edgeSet_subset_eqs f.2 p
  left_inv g := funext (SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl)
  right_inv _ := Subtype.ext rfl

private lemma finsum_one_eq_natCard {α k : Type*} [Finite α] [AddCommMonoidWithOne k] :
    (∑ᶠ _ : α, (1 : k)) = (Nat.card α : k) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    Nat.card_eq_fintype_card]

/-- Forming a simple graph from a subset `B ⊆ offDiagSym2 V` recovers `B` as its edge set. -/
theorem edgeSet_fromEdgeSet_of_subset_offDiagSym2 {V : Type*} {B : Set (Sym2 V)}
    (hB : B ⊆ offDiagSym2 V) : (SimpleGraph.fromEdgeSet B).edgeSet = B := by
  simpa using congrArg Subtype.val ((simpleGraphOrderIsoEdgeSubsets V).apply_symm_apply ⟨B, hB⟩)

/-- Proper colorings of `G` with colors in `Set.Icc 1 q` have the same cardinality as
`G.Coloring (Fin q)`. -/
theorem natCard_properColoring_Icc_eq_natCard_coloring {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } = Nat.card (G.Coloring (Fin q)) := by
  let eCol : { f : V → Set.Icc 1 q // IsProperColoring G f } ≃
      { f : V → Fin q // IsProperColoring G f } :=
    { toFun := fun f ↦ ⟨iccOneEquivFin q ∘ f.1,
        (isProperColoring_comp_equiv G (iccOneEquivFin q) f.1).mpr f.2⟩
      invFun := fun f ↦ ⟨(iccOneEquivFin q).symm ∘ f.1,
        (isProperColoring_comp_equiv G (iccOneEquivFin q).symm f.1).mpr f.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun v ↦ (iccOneEquivFin q).symm_apply_apply (f.1 v))
      right_inv := fun f ↦
        Subtype.ext (funext fun v ↦ (iccOneEquivFin q).apply_symm_apply (f.1 v)) }
  exact Nat.card_congr (eCol.trans (properColoringEquiv G (Fin q)))

/-- The number of maps `f : V → Fin q` constant along every edge of `H` equals
`q ^ connCount H`. -/
theorem natCard_edgeSet_subset_eqs_fin {V : Type*} [Finite V] (H : SimpleGraph V) (q : ℕ) :
    Nat.card { f : V → Fin q // H.edgeSet ⊆ eqs f } = q ^ connCount H := by
  rw [← Nat.card_congr (connectedComponentFunEquiv H (Fin q)), Nat.card_fun, Nat.card_fin,
    connCount_def]

/-- The number of maps `f : V → Set.Icc 1 q` constant along every edge of `H` equals
`q ^ connCount H`. -/
theorem natCard_edgeSet_subset_eqs_Icc {V : Type*} [Finite V] (H : SimpleGraph V) (q : ℕ) :
    Nat.card { f : V → Set.Icc 1 q // H.edgeSet ⊆ eqs f } = q ^ connCount H := by
  let eEqs : { f : V → Set.Icc 1 q // H.edgeSet ⊆ eqs f } ≃
      { f : V → Fin q // H.edgeSet ⊆ eqs f } :=
    { toFun := fun f ↦ ⟨iccOneEquivFin q ∘ f.1, by
        rw [eqs_comp_equiv]
        exact f.2⟩
      invFun := fun f ↦ ⟨(iccOneEquivFin q).symm ∘ f.1, by
        rw [eqs_comp_equiv]
        exact f.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun v ↦ (iccOneEquivFin q).symm_apply_apply (f.1 v))
      right_inv := fun f ↦
        Subtype.ext (funext fun v ↦ (iccOneEquivFin q).apply_symm_apply (f.1 v)) }
  rw [Nat.card_congr eEqs, natCard_edgeSet_subset_eqs_fin]

/-- For any edge subset `B ⊆ offDiagSym2 V` on a finite vertex type, the number of maps
`f : V → Set.Icc 1 q` satisfying `B ⊆ eqs f` equals `q ^ connCount (SimpleGraph.fromEdgeSet B)`. -/
theorem lem_eqs_sum1_natCard {V : Type*} [Finite V] {B : Set (Sym2 V)} (hB : B ⊆ offDiagSym2 V)
    (q : ℕ) :
    Nat.card { f : V → Set.Icc 1 q // B ⊆ eqs f } = q ^ connCount (SimpleGraph.fromEdgeSet B) := by
  have h := natCard_edgeSet_subset_eqs_Icc (SimpleGraph.fromEdgeSet B) q
  rwa [edgeSet_fromEdgeSet_of_subset_offDiagSym2 hB] at h

/-- Summing `1` in a semiring `k` over all maps `f : V → Set.Icc 1 q` satisfying `B ⊆ eqs f`
yields `(q : k) ^ connCount (SimpleGraph.fromEdgeSet B)`. -/
theorem lem_eqs_sum1 {V k : Type*} [Finite V] [Semiring k] {B : Set (Sym2 V)}
    (hB : B ⊆ offDiagSym2 V) (q : ℕ) :
    (∑ᶠ _ : { f : V → Set.Icc 1 q // B ⊆ eqs f }, (1 : k)) =
      (q : k) ^ connCount (SimpleGraph.fromEdgeSet B) := by
  have : Finite (Set.Icc 1 q) := Finite.of_equiv (Fin q) (iccOneEquivFin q).symm
  rw [finsum_one_eq_natCard, lem_eqs_sum1_natCard hB, Nat.cast_pow]

/-! ### 2. Pointwise Proper-Coloring Formulas via Broken-Circuit Cancellation -/

/-- Weighted broken-circuit expansion for the number of proper `Set.Icc 1 q`-colorings of a finite
simple graph `G`, valid in any commutative ring `k` for any subset `𝔉` of broken circuits of `G`
with respect to `ℓ : G.edgeSet → L`. -/
theorem lem_chrompol_weak_varis {V L k : Type*} [Finite V] [LinearOrder L] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → L) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) (q : ℕ) :
    (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : k) =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard *
          (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) *
          (q : k) ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  classical
  have : Finite (Set.Icc 1 q) := Finite.of_equiv (Fin q) (iccOneEquivFin q).symm
  let Q := Set.Icc 1 q
  let _ : Fintype (V → Q) := Fintype.ofFinite (V → Q)
  let _ : Fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet } := Fintype.ofFinite _
  let w : { F : Set (Sym2 V) // F ⊆ G.edgeSet } → k := fun F ↦
    (-1 : k) ^ (F : Set (Sym2 V)).ncard *
      ∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1
  have hcard : (Nat.card { f : V → Q // IsProperColoring G f } : k) =
      ∑ f : V → Q, ((iverson (G.edgeSet ∩ eqs f = ∅) : ℤ) : k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [intCast_iverson, isProperColoring_iff_edgeSet_inter_eqs_eq_empty]
    split_ifs <;> rfl
  have hinner : ∀ f : V → Q,
      ((iverson (G.edgeSet ∩ eqs f = ∅) : ℤ) : k) =
        ∑ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
          if (F : Set (Sym2 V)) ⊆ eqs f then w F else 0 := by
    intro f
    rw [← lem_NBCm_moeb G ℓ h𝔉 a f]
    let eB : { B : Set (Sym2 V) // B ⊆ G.edgeSet ∩ eqs f } ≃
        { F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } // (F : Set (Sym2 V)) ⊆ eqs f } :=
      { toFun := fun B ↦ ⟨⟨B.1, B.2.trans Set.inter_subset_left⟩, B.2.trans Set.inter_subset_right⟩
        invFun := fun F ↦ ⟨F.1.1, Set.subset_inter F.1.2 F.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    rw [← finsum_comp_equiv eB.symm]
    change (∑ᶠ F : { F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } // (F : Set (Sym2 V)) ⊆ eqs f },
        w F.1) = _
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } ↦
      (F : Set (Sym2 V)) ⊆ eqs f) (fun _ ↦ by simp) w).symm
  have houter : ∀ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      (∑ f : V → Q, if (F : Set (Sym2 V)) ⊆ eqs f then w F else 0) =
        w F * (q : k) ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
    intro F
    have hF_off : (F : Set (Sym2 V)) ⊆ offDiagSym2 V :=
      fun _ he ↦ mem_offDiagSym2_iff.mpr (G.not_isDiag_of_mem_edgeSet (F.2 he))
    have hsum1 : (∑ f : V → Q, if (F : Set (Sym2 V)) ⊆ eqs f then (1 : k) else 0) =
        ∑ᶠ _ : { f : V → Q // (F : Set (Sym2 V)) ⊆ eqs f }, (1 : k) := by
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun f : V → Q ↦ (F : Set (Sym2 V)) ⊆ eqs f)
        (fun _ ↦ by simp) (fun _ ↦ (1 : k))
    have hmul : (∑ f : V → Q, if (F : Set (Sym2 V)) ⊆ eqs f then w F else 0) =
        w F * ∑ f : V → Q, if (F : Set (Sym2 V)) ⊆ eqs f then (1 : k) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp
    rw [hmul, hsum1, lem_eqs_sum1 hF_off q]
  rw [hcard, Finset.sum_congr rfl fun f _ ↦ hinner f, Finset.sum_comm,
    Finset.sum_congr rfl fun F _ ↦ houter F, ← finsum_eq_sum_of_fintype]

/-- Version of `lem_chrompol_weak_varis` stated for `Nat.card (G.Coloring (Fin q))`. -/
theorem lem_chrompol_weak_varis_coloring {V L k : Type*} [Finite V] [LinearOrder L] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → L) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) (q : ℕ) :
    (Nat.card (G.Coloring (Fin q)) : k) =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard *
          (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) *
          (q : k) ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  rw [← natCard_properColoring_Icc_eq_natCard_coloring, lem_chrompol_weak_varis G ℓ h𝔉 a q]

/-- All-subsets alternating-sum formula for the number of proper `Set.Icc 1 q`-colorings of a
finite simple graph `G` at `q : ℕ`. -/
theorem lem_chrompol_weak_empty {V : Type*} [Finite V] (G : SimpleGraph V) (q : ℕ) :
    (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : ℤ) =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : ℤ) ^ (F : Set (Sym2 V)).ncard *
          (q : ℤ) ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  rw [lem_chrompol_weak_varis G (fun _ ↦ (0 : ℕ)) (𝔉 := ∅) (fun _ h ↦ False.elim h)
    (fun _ ↦ (0 : ℤ)) q]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set (Sym2 V))) // (K : Set (Sym2 V)) ⊆ F.1 } :=
    ⟨fun K ↦ K.1.2⟩
  rw [finprod_of_isEmpty, mul_one]

/-- Version of `lem_chrompol_weak_empty` stated for `Nat.card (G.Coloring (Fin q))`. -/
theorem lem_chrompol_weak_empty_coloring {V : Type*} [Finite V] (G : SimpleGraph V) (q : ℕ) :
    (Nat.card (G.Coloring (Fin q)) : ℤ) =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : ℤ) ^ (F : Set (Sym2 V)).ncard *
          (q : ℤ) ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  rw [← natCard_properColoring_Icc_eq_natCard_coloring, lem_chrompol_weak_empty]

/-! ### 3. Polynomial Vanishing Principles and Chromatic Polynomial Uniqueness -/

/-- A univariate polynomial over a field `K` that vanishes at infinitely many elements of `K` is
the zero polynomial. -/
theorem prop_poly0_field {K : Type*} [Field K] {P : Polynomial K}
    (h : { x : K | P.eval x = 0 }.Infinite) : P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P (by simpa [Polynomial.IsRoot] using h)

/-- Over an integral domain `R` whose canonical integer map `ℤ →+* R` is injective, any polynomial
`P : Polynomial R` vanishing at `(q : R)` for all `q : ℕ` is the zero polynomial. -/
theorem cor_poly0_intdom {R : Type*} [CommRing R] [IsDomain R]
    (hinj : Function.Injective (Int.castRingHom R)) {P : Polynomial R}
    (h : ∀ q : ℕ, P.eval (q : R) = 0) : P = 0 := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  apply Polynomial.map_injective ι hι
  rw [Polynomial.map_zero]
  refine prop_poly0_field ?_
  have hg_inj : Function.Injective (fun q : ℕ ↦ ι (q : R)) := by
    intro q₁ q₂ heq
    have hR : Int.castRingHom R (q₁ : ℤ) = Int.castRingHom R (q₂ : ℤ) := by
      simpa using hι heq
    exact Int.ofNat.inj (hinj hR)
  refine Set.infinite_of_injective_forall_mem hg_inj fun q ↦ ?_
  change (P.map ι).eval (ι (q : R)) = 0
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, h q, map_zero]

/-- Over an integral domain `R` whose canonical integer map `ℤ →+* R` is injective, two polynomials
`P₁ P₂ : Polynomial R` that agree at `(q : R)` for every `q : ℕ` are equal (Corollary 3.13 of
`arXiv:1604.03063v3`). -/
theorem cor_poly0_eq {R : Type*} [CommRing R] [IsDomain R]
    (hinj : Function.Injective (Int.castRingHom R)) {P₁ P₂ : Polynomial R}
    (h : ∀ q : ℕ, P₁.eval (q : R) = P₂.eval (q : R)) : P₁ = P₂ := by
  rw [← sub_eq_zero]
  refine cor_poly0_intdom hinj fun q ↦ ?_
  rw [Polynomial.eval_sub, h q, sub_self]

/-- Existence and uniqueness of the chromatic polynomial: for every finite simple graph `G`, there
exists a unique integer polynomial `P : Polynomial ℤ` whose evaluation at every `q : ℕ` equals the
number of proper `Set.Icc 1 q`-colorings of `G`. -/
theorem thm_chrompol_exist {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃! P : Polynomial ℤ,
      ∀ q : ℕ, P.eval (q : ℤ) =
        (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : ℤ) := by
  let Q : Polynomial ℤ :=
    ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
        Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))
  have hQ : ∀ q : ℕ, Q.eval (q : ℤ) =
      (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : ℤ) := by
    intro q
    rw [lem_chrompol_weak_empty G q]
    change (Polynomial.evalRingHom (q : ℤ)).toAddMonoidHom Q = _
    rw [AddMonoidHom.map_finsum _ (Set.toFinite _)]
    refine finsum_congr fun F ↦ ?_
    change Polynomial.eval (q : ℤ) _ = _
    simp
  refine ⟨Q, hQ, fun P hP ↦ cor_poly0_eq (fun a b hab ↦ by simpa using hab) fun q ↦ ?_⟩
  rw [hP q, hQ q]

/-- Evaluating the canonical `G.chromaticPolynomial` at `(q : ℤ)` recovers the cardinality of
proper `Set.Icc 1 q`-colorings of `G`. -/
theorem eval_chromaticPolynomial_eq_natCard_properColoring_Icc {V : Type*} [Finite V]
    (G : SimpleGraph V) (q : ℕ) :
    G.chromaticPolynomial.eval (q : ℤ) =
      (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : ℤ) := by
  rw [SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard,
    natCard_properColoring_Icc_eq_natCard_coloring]

/-- An integer polynomial `P : Polynomial ℤ` evaluates at every `q : ℕ` to the number of proper
`Set.Icc 1 q`-colorings of `G` if and only if `P = G.chromaticPolynomial`. -/
theorem eq_chromaticPolynomial_iff_forall_eval_nat {V : Type*} [Finite V] (G : SimpleGraph V)
    (P : Polynomial ℤ) :
    (∀ q : ℕ, P.eval (q : ℤ) =
      (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : ℤ)) ↔
      P = G.chromaticPolynomial :=
  ⟨fun hP ↦
    (thm_chrompol_exist G).unique hP (eval_chromaticPolynomial_eq_natCard_properColoring_Icc G),
   by
    rintro rfl
    exact eval_chromaticPolynomial_eq_natCard_properColoring_Icc G⟩

/-! ### 4. Weighted Broken-Circuit Formulas for `G.chromaticPolynomial` -/

/-- Generalized weighted broken-circuit expansion of `G.chromaticPolynomial` over an arbitrary
commutative ring `k`: for any edge labeling `ℓ : G.edgeSet → L` into a linear order, any set `𝔉`
of broken circuits of `G`, and any weights `a : 𝔉 → k`, mapping `G.chromaticPolynomial` to
`Polynomial k` equals the `a`-weighted alternating sum over subsets `F ⊆ G.edgeSet`. -/
theorem thm_chrompol_varis {V L k : Type*} [Finite V] [LinearOrder L] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → L) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    (G.chromaticPolynomial).map (Int.castRingHom k) =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : Polynomial k) ^ (F : Set (Sym2 V)).ncard *
          Polynomial.C (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) *
          Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  let R := MvPolynomial 𝔉 ℤ
  let P_univ : Polynomial R :=
    ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      (-1 : Polynomial R) ^ (F : Set (Sym2 V)).ncard *
        Polynomial.C
          (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) },
            (MvPolynomial.X K.1 : R)) *
        Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))
  have hinjR : Function.Injective (Int.castRingHom R) := by
    intro m n hmn
    have hev := congrArg (MvPolynomial.eval (fun _ : 𝔉 ↦ (0 : ℤ))) hmn
    simpa using hev
  have huniv : (G.chromaticPolynomial).map (Int.castRingHom R) = P_univ := by
    rw [← sub_eq_zero]
    refine cor_poly0_intdom hinjR fun q ↦ ?_
    rw [Polynomial.eval_sub]
    have hL : ((G.chromaticPolynomial).map (Int.castRingHom R)).eval (q : R) =
        (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : R) := by
      have hq : (q : R) = Int.castRingHom R (q : ℤ) := by simp
      rw [hq, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        eval_chromaticPolynomial_eq_natCard_properColoring_Icc G q]
      simp
    have hR : P_univ.eval (q : R) =
        (Nat.card { f : V → Set.Icc 1 q // IsProperColoring G f } : R) := by
      rw [lem_chrompol_weak_varis G ℓ h𝔉 (fun K : 𝔉 ↦ (MvPolynomial.X K : R)) q]
      change (Polynomial.evalRingHom (q : R)).toAddMonoidHom P_univ = _
      rw [AddMonoidHom.map_finsum _ (Set.toFinite _)]
      refine finsum_congr fun F ↦ ?_
      change Polynomial.eval (q : R) _ = _
      simp
    rw [hL, hR, sub_self]
  let ev : R →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) a
  let evPoly : Polynomial R →+* Polynomial k := Polynomial.mapRingHom ev
  have hmap := congrArg evPoly huniv
  have hLHS : evPoly ((G.chromaticPolynomial).map (Int.castRingHom R)) =
      (G.chromaticPolynomial).map (Int.castRingHom k) := by
    change ((G.chromaticPolynomial).map (Int.castRingHom R)).map ev = _
    rw [Polynomial.map_map, Subsingleton.elim (ev.comp (Int.castRingHom R)) (Int.castRingHom k)]
  rw [hLHS] at hmap
  rw [hmap]
  change evPoly.toAddMonoidHom P_univ = _
  rw [AddMonoidHom.map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun F ↦ ?_
  change Polynomial.map ev _ = _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X]
  congr 2
  have hfinK : Finite { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) } := by
    have : Finite { S : Set (Sym2 V) // S ⊆ (F : Set (Sym2 V)) } :=
      (Set.toFinite (F : Set (Sym2 V))).powerset
    refine Finite.of_injective
      (fun (K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }) ↦
        (⟨K.1.1, K.2⟩ : { S : Set (Sym2 V) // S ⊆ (F : Set (Sym2 V)) })) ?_
    intro K₁ K₂ h
    dsimp only at h
    have hval : (K₁.1 : Set (Sym2 V)) = (K₂.1 : Set (Sym2 V)) :=
      congrArg (Subtype.val : { S : Set (Sym2 V) // S ⊆ (F : Set (Sym2 V)) } → Set (Sym2 V)) h
    exact Subtype.ext (Subtype.ext hval)
  let _ : Fintype { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) } := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun K _ ↦ ?_
  exact MvPolynomial.eval₂Hom_X' (Int.castRingHom k) a K.1

/-- Integer-coefficient specialization of `thm_chrompol_varis` directly for
`G.chromaticPolynomial : Polynomial ℤ`. -/
theorem thm_chrompol_varis_int {V L : Type*} [Finite V] [LinearOrder L]
    (G : SimpleGraph V) (ℓ : G.edgeSet → L) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → ℤ) :
    G.chromaticPolynomial =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
          Polynomial.C (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) *
          Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  have h := thm_chrompol_varis G ℓ h𝔉 a
  rwa [Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ), Polynomial.map_id] at h

/-- `𝔉`-free broken-circuit formula for `G.chromaticPolynomial`: for any collection `𝔉` of broken
circuits of `G` with respect to `ℓ`, summing `(-1) ^ |F| * X ^ connCount(V, F)` over `𝔉`-free
edge subsets `F ⊆ G.edgeSet` recovers `G.chromaticPolynomial`. -/
theorem cor_chrompol_K_free {V L : Type*} [Finite V] [LinearOrder L]
    (G : SimpleGraph V) (ℓ : G.edgeSet → L) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) :
    G.chromaticPolynomial =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F },
        (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
          Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  classical
  let _ : Fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet } := Fintype.ofFinite _
  let _ : Fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F } := Fintype.ofFinite _
  let term : Set (Sym2 V) → Polynomial ℤ := fun F ↦
    (-1 : Polynomial ℤ) ^ F.ncard * Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet F)
  rw [thm_chrompol_varis_int G ℓ h𝔉 (fun _ ↦ (0 : ℤ)), finsum_eq_sum_of_fintype]
  have hite : (∑ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
        Polynomial.C (∏ᶠ _ : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, (0 : ℤ)) *
        Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) =
      ∑ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        if IsKFree 𝔉 (F : Set (Sym2 V)) then term F.1 else 0 := by
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (Set.toFinite (F : Set (Sym2 V)))]
    split_ifs <;> simp [term]
  rw [hite, ← Finset.sum_filter]
  let sFilt : Finset { F : Set (Sym2 V) // F ⊆ G.edgeSet } :=
    Finset.univ.filter fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } ↦
      IsKFree 𝔉 (F : Set (Sym2 V))
  have hsub_sum :
      (∑ F ∈ sFilt, term F.1) = ∑ F : sFilt, term F.1.1 :=
    Finset.sum_subtype sFilt (fun _ ↦ Iff.rfl)
      (fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } ↦ term F.1)
  let eSub : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F } ≃ sFilt :=
    { toFun := fun F ↦ ⟨⟨F.1, F.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.2.2⟩⟩
      invFun := fun F ↦ ⟨F.1.1, F.1.2, (Finset.mem_filter.mp F.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  change (∑ F ∈ sFilt, term F.1) = _
  rw [hsub_sum, ← Fintype.sum_equiv eSub (fun F ↦ term F.1) (fun F : sFilt ↦ term F.1.1)
    (fun _ ↦ rfl), ← finsum_eq_sum_of_fintype]

/-- Non-broken-circuit formula for `G.chromaticPolynomial` under an arbitrary (not necessarily
injective) edge labeling `ℓ : G.edgeSet → L`. -/
theorem cor_chrompol_NBC {V L : Type*} [Finite V] [LinearOrder L]
    (G : SimpleGraph V) (ℓ : G.edgeSet → L) :
    G.chromaticPolynomial =
      ∑ᶠ F : { F : Set (Sym2 V) //
          F ⊆ G.edgeSet ∧ IsKFree { K | IsGraphBrokenCircuit G ℓ K } F },
        (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
          Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) :=
  cor_chrompol_K_free G ℓ fun _ hK ↦ hK

/-- All-subsets subgraph expansion of `G.chromaticPolynomial`: summing
`(-1) ^ |F| * X ^ connCount(V, F)` over all `F ⊆ G.edgeSet` recovers `G.chromaticPolynomial`. -/
theorem thm_chrompol_empty {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
          Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) := by
  rw [thm_chrompol_varis_int G (fun _ ↦ (0 : ℕ)) (𝔉 := ∅) (fun _ h ↦ False.elim h)
    (fun _ ↦ (0 : ℤ))]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set (Sym2 V))) // (K : Set (Sym2 V)) ⊆ F.1 } :=
    ⟨fun K ↦ K.1.2⟩
  rw [finprod_of_isEmpty, Polynomial.C_1, mul_one]

/-! ### 5. Forest Component Count and Whitney's Broken-Circuit Theorem -/

/-- For any acyclic graph `H` on a finite vertex type `V`, the sum of its connected-component
count and its edge count equals `Nat.card V`. -/
theorem connCount_add_ncard_edgeSet_of_isAcyclic {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) : connCount H + H.edgeSet.ncard = Nat.card V := by
  rw [connCount_def, add_comm]
  exact hH.ncard_edgeSet_add_card_connectedComponent

/-- Every acyclic graph `H` on a finite vertex type `V` has at most `Nat.card V` edges. -/
theorem ncard_edgeSet_le_natCard_of_isAcyclic {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) : H.edgeSet.ncard ≤ Nat.card V := by
  have h := connCount_add_ncard_edgeSet_of_isAcyclic hH
  omega

/-- For any acyclic graph `H` on a finite vertex type `V`,
`connCount H = Nat.card V - H.edgeSet.ncard`. -/
theorem connCount_eq_natCard_sub_ncard_edgeSet_of_isAcyclic {V : Type*} [Finite V]
    {H : SimpleGraph V} (hH : H.IsAcyclic) : connCount H = Nat.card V - H.edgeSet.ncard := by
  have h := connCount_add_ncard_edgeSet_of_isAcyclic hH
  omega

/-- Forest component-count formula: if a simple graph `H` on a finite vertex type `V` has no
circuits, then `connCount H = Nat.card V - H.edgeSet.ncard`. -/
theorem lem_conn_forest {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : ¬ ∃ C, IsGraphCircuit H C) : connCount H = Nat.card V - H.edgeSet.ncard :=
  connCount_eq_natCard_sub_ncard_edgeSet_of_isAcyclic
    (isAcyclic_iff_not_exists_isGraphCircuit.mpr hH)

/-- Edge-subset form of `lem_conn_forest`: if `F ⊆ offDiagSym2 V` induces no circuits in
`SimpleGraph.fromEdgeSet F`, then `connCount (SimpleGraph.fromEdgeSet F) = Nat.card V - F.ncard`.
-/
theorem lem_conn_forest_fromEdgeSet {V : Type*} [Finite V] {F : Set (Sym2 V)}
    (hF : F ⊆ offDiagSym2 V) (hcirc : ¬ ∃ C, IsGraphCircuit (SimpleGraph.fromEdgeSet F) C) :
    connCount (SimpleGraph.fromEdgeSet F) = Nat.card V - F.ncard := by
  rw [lem_conn_forest hcirc, edgeSet_fromEdgeSet_of_subset_offDiagSym2 hF]

/-- Under an injective edge labeling `ℓ : G.edgeSet → L`, every subset `F ⊆ G.edgeSet` containing
no broken circuit of `G` induces an acyclic subgraph `SimpleGraph.fromEdgeSet F`. -/
theorem isAcyclic_fromEdgeSet_of_isKFree_isGraphBrokenCircuit {V L : Type*} [LinearOrder L]
    {G : SimpleGraph V} {ℓ : G.edgeSet → L} (hℓ : Function.Injective ℓ) {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) (hfree : IsKFree { K | IsGraphBrokenCircuit G ℓ K } F) :
    (SimpleGraph.fromEdgeSet F).IsAcyclic := by
  classical
  rw [isAcyclic_iff_not_exists_isGraphCircuit]
  rintro ⟨D, hD⟩
  have hDF : D ⊆ F := by
    have hsub := hD.subset_edgeSet
    rwa [edgeSet_fromEdgeSet_of_subset hF] at hsub
  have hDG : IsGraphCircuit G D := by
    obtain ⟨vs, hvs, rfl⟩ := isGraphCircuit_iff.mp hD
    obtain ⟨hlen, hhead, hnodup, hadj⟩ := isGraphCycle_iff.mp hvs
    refine isGraphCircuit_iff.mpr ⟨vs, isGraphCycle_iff.mpr ⟨hlen, hhead, hnodup, fun i hi ↦ ?_⟩,
      rfl⟩
    have he := hadj i hi
    rw [edgeSet_fromEdgeSet_of_subset hF] at he
    exact hF he
  let D' : Set G.edgeSet := { e : G.edgeSet | (e : Sym2 V) ∈ D }
  have hD'_fin : D'.Finite := hDG.finite.preimage Subtype.coe_injective.injOn
  have hD_ne : D.Nonempty := by
    have h3 := hDG.three_le_ncard
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x, hxD⟩ := hD_ne
  have hD'_ne : hD'_fin.toFinset.Nonempty :=
    ⟨⟨x, hF (hDF hxD)⟩, hD'_fin.mem_toFinset.mpr hxD⟩
  obtain ⟨e₀, he₀_mem, he₀_max⟩ := Finset.exists_max_image hD'_fin.toFinset ℓ hD'_ne
  have he₀D : (e₀ : Sym2 V) ∈ D := hD'_fin.mem_toFinset.mp he₀_mem
  have hbc : IsGraphBrokenCircuit G ℓ (D \ {(e₀ : Sym2 V)}) :=
    isGraphBrokenCircuit_iff.mpr ⟨D, hDG, e₀, he₀D, fun e' he'D hle ↦
      hℓ (le_antisymm (he₀_max e' (hD'_fin.mem_toFinset.mpr he'D)) hle), rfl⟩
  exact isKFree_iff.mp hfree (D \ {(e₀ : Sym2 V)}) hbc (Set.sdiff_subset.trans hDF)

/-- Non-truncated cardinality bound accompanying `cor_chrompol_NBCfor`: for an injective edge
labeling `ℓ : G.edgeSet → L`, every non-broken-circuit subset `F ⊆ G.edgeSet` satisfies
`F.ncard ≤ Nat.card V`. -/
theorem ncard_le_natCard_of_isKFree_isGraphBrokenCircuit {V L : Type*} [Finite V] [LinearOrder L]
    {G : SimpleGraph V} {ℓ : G.edgeSet → L} (hℓ : Function.Injective ℓ) {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) (hfree : IsKFree { K | IsGraphBrokenCircuit G ℓ K } F) :
    F.ncard ≤ Nat.card V := by
  have hacyc := isAcyclic_fromEdgeSet_of_isKFree_isGraphBrokenCircuit hℓ hF hfree
  simpa [edgeSet_fromEdgeSet_of_subset hF] using ncard_edgeSet_le_natCard_of_isAcyclic hacyc

/-- Whitney's broken-circuit theorem: for any finite simple graph `G` and any injective edge
labeling `ℓ : G.edgeSet → L` into a linear order, `G.chromaticPolynomial` equals the alternating
sum of `(-1) ^ |F| * X ^ (|V| - |F|)` over all subsets `F ⊆ G.edgeSet` containing no broken
circuit of `G`. -/
theorem cor_chrompol_NBCfor {V L : Type*} [Finite V] [LinearOrder L]
    (G : SimpleGraph V) {ℓ : G.edgeSet → L} (hℓ : Function.Injective ℓ) :
    G.chromaticPolynomial =
      ∑ᶠ F : { F : Set (Sym2 V) //
          F ⊆ G.edgeSet ∧ IsKFree { K | IsGraphBrokenCircuit G ℓ K } F },
        (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
          Polynomial.X ^ (Nat.card V - (F : Set (Sym2 V)).ncard) := by
  rw [cor_chrompol_NBC G ℓ]
  refine finsum_congr fun F ↦ ?_
  have hacyc := isAcyclic_fromEdgeSet_of_isKFree_isGraphBrokenCircuit hℓ F.2.1 F.2.2
  rw [connCount_eq_natCard_sub_ncard_edgeSet_of_isAcyclic hacyc,
    edgeSet_fromEdgeSet_of_subset F.2.1]

/-! ### 6. Concrete Non-Vacuity Witness on the Complete Graph on Three Vertices -/

/-- Concrete non-vacuity verification on `K₃ = (⊤ : SimpleGraph (Fin 3))`: exhibits an injective
edge labeling `ℓ₃ : K₃.edgeSet → ℕ`, a nonempty broken circuit `K₀ = {s(0, 1), s(0, 2)}`, and
simultaneous instantiation of `thm_chrompol_varis` and `cor_chrompol_NBCfor` with
`K₃.chromaticPolynomial = X * (X - 1) * (X - 2) ≠ 0`. -/
theorem chromaticPolynomial_complete_fin3_witness :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    let ℓ₃ : K₃.edgeSet → ℕ :=
      fun e ↦ Sym2.lift ⟨fun a b : Fin 3 ↦ a.1 + b.1, fun a b ↦ Nat.add_comm a.1 b.1⟩ e.1
    let K₀ : Set (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}
    K₃.chromaticPolynomial = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) ∧
      K₃.chromaticPolynomial ≠ 0 ∧
      Function.Injective ℓ₃ ∧
      K₀.Nonempty ∧
      IsGraphBrokenCircuit K₃ ℓ₃ K₀ ∧
      K₃.chromaticPolynomial =
        ∑ᶠ F : { F : Set (Sym2 (Fin 3)) //
            F ⊆ K₃.edgeSet ∧ IsKFree { K | IsGraphBrokenCircuit K₃ ℓ₃ K } F },
          (-1 : Polynomial ℤ) ^ (F : Set (Sym2 (Fin 3))).ncard *
            Polynomial.X ^ (3 - (F : Set (Sym2 (Fin 3))).ncard) := by
  dsimp only
  let K₃ : SimpleGraph (Fin 3) := ⊤
  let ℓ₃ : K₃.edgeSet → ℕ :=
    fun e ↦ Sym2.lift ⟨fun a b : Fin 3 ↦ a.1 + b.1, fun a b ↦ Nat.add_comm a.1 b.1⟩ e.1
  have hℓ₃ : Function.Injective ℓ₃ := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    ext : 1
    induction p₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction p₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hne₁ : a₁ ≠ b₁ := by simpa [K₃] using hp₁
        have hne₂ : a₂ ≠ b₂ := by simpa [K₃] using hp₂
        have hsum : a₁.1 + b₁.1 = a₂.1 + b₂.1 := heq
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          simp_all
  have hcyc : IsGraphCycle K₃ [0, 1, 2, 0] := by
    refine isGraphCycle_iff.mpr ⟨by decide, rfl, by decide, fun i hi ↦ ?_⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi3 with rfl | rfl | rfl <;> simp [K₃]
  have hcedges : cycleEdgeSet ([0, 1, 2, 0] : List (Fin 3)) = {s(0, 1), s(0, 2), s(1, 2)} := by
    ext e
    simp only [mem_cycleEdgeSet_iff, List.length_cons, List.length_nil, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, Sym2.eq_swap⟩
      · exact ⟨1, by decide, rfl⟩
  have hcirc : IsGraphCircuit K₃ {s(0, 1), s(0, 2), s(1, 2)} :=
    isGraphCircuit_iff.mpr ⟨[0, 1, 2, 0], hcyc, hcedges⟩
  have hbc : IsGraphBrokenCircuit K₃ ℓ₃ {s(0, 1), s(0, 2)} := by
    refine isGraphBrokenCircuit_iff.mpr
      ⟨{s(0, 1), s(0, 2), s(1, 2)}, hcirc, ⟨s(1, 2), by simp [K₃]⟩, by simp, ?_, ?_⟩
    · rintro ⟨p, hp⟩ hpC hle
      ext : 1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpC
      rcases hpC with rfl | rfl | rfl
      · change (1 : ℕ) + 2 ≤ 0 + 1 at hle
        omega
      · change (1 : ℕ) + 2 ≤ 0 + 2 at hle
        omega
      · rfl
    · ext e
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
  refine ⟨SimpleGraph.chromaticPolynomial_top_fin_three, K₃.monic_chromaticPolynomial.ne_zero,
    hℓ₃, ⟨s(0, 1), by simp⟩, hbc, ?_⟩
  have h6 := cor_chrompol_NBCfor K₃ hℓ₃
  rwa [Nat.card_fin] at h6

end Papers.arxiv_1604_03063
