module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, Kent Quanrud, "Notes on
   Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs", arXiv:1603.03098,
   https://arxiv.org/abs/1603.03098. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Definitions for `arXiv:1603.03098`

Core graph-theoretic and geometric definitions for Sariel Har-Peled and Kent Quanrud,
*Notes on Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs*
(`arXiv:1603.03098`).

## Main definitions

* Section 1 (`main.tex`, `def:separator`, `theo:excluded-shallow-minor-separator`,
  `theo:p:e:separator`):
  * `Papers.arxiv_1603_03098.AreSeparate`, `Papers.arxiv_1603_03098.IsBalancedSeparatorFor`,
    `Papers.arxiv_1603_03098.IsBalancedSeparator`: separated vertex subsets and balanced
    `(2/3)`-separators.
  * `Papers.arxiv_1603_03098.IsShallowMinorModel`, `Papers.arxiv_1603_03098.IsShallowMinor`,
    `Papers.arxiv_1603_03098.HasShallowCliqueMinor`: depth-bounded shallow minors built on
    `SimpleGraph.IsMinorModel`.
  * `Papers.arxiv_1603_03098.grad`, `Papers.arxiv_1603_03098.HasPolyExpansionBound`:
    greatest reduced average density `∇_r(G)` and polynomial expansion of order `k`.
* Section 2 (`main.tex:1391-1446`):
  * `Papers.arxiv_1603_03098.IsVertexCover`, `Papers.arxiv_1603_03098.clustersContaining`,
    `Papers.arxiv_1603_03098.vertexExcess`, `Papers.arxiv_1603_03098.totalExcess`,
    `Papers.arxiv_1603_03098.IsInteriorVertex`, `Papers.arxiv_1603_03098.IsBoundaryVertex`.
  * `Papers.arxiv_1603_03098.IsStrictLambdaDivision` (literal Definition 2.1) and
    `Papers.arxiv_1603_03098.IsLambdaDivision` (edge-covering repair).
  * `Papers.arxiv_1603_03098.HasHereditarySeparator`: hereditary sublinear separator hypothesis.
* Section 3 (`main.tex:1560-1905`):
  * `Papers.arxiv_1603_03098.Shadows`, `Papers.arxiv_1603_03098.IsExposed`,
    `Papers.arxiv_1603_03098.IsKExposed`: `σ`-shadowing, `σ`-exposed, and `(σ, k)`-exposed
    families of geometric objects.
  * `Papers.arxiv_1603_03098.density`: low-density parameter of a set of objects.
  * `Papers.arxiv_1603_03098.IsSegment`, `Papers.arxiv_1603_03098.SegmentAngleLe`:
    line segments and unoriented line angles between segments.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_1603_03098

/-! ### Section 1: Separators, Shallow Minors, and Polynomial Expansion -/

section Section1Defs

variable {V W : Type*}

/-- Two vertex sets `X, Y ⊆ V` are **separate** in a simple graph `G` (`def:separator`,
`main.tex:1288-1295`) if they are disjoint and there is no edge of `G` between `X` and `Y`. -/
def AreSeparate (G : SimpleGraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y → ¬ G.Adj x y

/-- Characterization of vertex-set separation. -/
theorem areSeparate_iff {G : SimpleGraph V} {X Y : Set V} :
    AreSeparate G X Y ↔ Disjoint X Y ∧ ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y → ¬ G.Adj x y :=
  Iff.rfl

/-- Symmetry of vertex-set separation. -/
theorem AreSeparate.symm {G : SimpleGraph V} {X Y : Set V} (h : AreSeparate G X Y) :
    AreSeparate G Y X :=
  ⟨h.1.symm, fun _ hy _ hx hadj ↦ h.2 hx hy hadj.symm⟩

/-- Separation is preserved under passing to subsets. -/
theorem AreSeparate.mono {G : SimpleGraph V} {X X' Y Y' : Set V}
    (h : AreSeparate G X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : AreSeparate G X' Y' :=
  ⟨h.1.mono hX hY, fun _ hx _ hy ↦ h.2 (hX hx) (hY hy)⟩

/-- A set `Z ⊆ V` is a **balanced `(2/3)`-separator** for a subset `U ⊆ V` in `G`
(`def:separator`, `main.tex:1296-1305`) if `U \ Z` can be partitioned into two separate sets
`X` and `Y` satisfying `3 * |X| ≤ 2 * |U|` and `3 * |Y| ≤ 2 * |U|`. -/
def IsBalancedSeparatorFor (G : SimpleGraph V) (U Z : Set V) : Prop :=
  ∃ X Y : Set V, X ∪ Y = U \ Z ∧ AreSeparate G X Y ∧
    3 * X.ncard ≤ 2 * U.ncard ∧ 3 * Y.ncard ≤ 2 * U.ncard

/-- A set `Z ⊆ V` is a **balanced `(2/3)`-separator** of `G` if it is a balanced separator for
the full vertex set `Set.univ`. -/
def IsBalancedSeparator (G : SimpleGraph V) (Z : Set V) : Prop :=
  IsBalancedSeparatorFor G Set.univ Z

/-- Explicit characterization of `IsBalancedSeparator` on `G`. -/
theorem isBalancedSeparator_iff {G : SimpleGraph V} {Z : Set V} :
    IsBalancedSeparator G Z ↔
      ∃ X Y : Set V, X ∪ Y = Zᶜ ∧ AreSeparate G X Y ∧
        3 * X.ncard ≤ 2 * Nat.card V ∧ 3 * Y.ncard ≤ 2 * Nat.card V := by
  simp only [IsBalancedSeparator, IsBalancedSeparatorFor, Set.compl_eq_univ_sdiff, Set.ncard_univ]

/-- The entire vertex set is always a balanced separator. -/
theorem isBalancedSeparator_univ (G : SimpleGraph V) : IsBalancedSeparator G Set.univ := by
  rw [isBalancedSeparator_iff]
  refine ⟨∅, ∅, by simp, ⟨Set.disjoint_empty _, by simp⟩, by simp, by simp⟩

/-- A family of branch sets `B : W → Set V` is an **`r`-shallow minor model** of `H` in `G`
(`main.tex:1316, 1341`) if it is a connected branch-set minor model (`SimpleGraph.IsMinorModel`)
whose every branch set `B u` has radius at most `r` in the induced subgraph `G.induce (B u)`. -/
def IsShallowMinorModel (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  SimpleGraph.IsMinorModel H G B ∧
    ∀ u : W, ∃ root : B u, ∀ x : B u, (G.induce (B u)).edist root x ≤ r

/-- A graph `H` is an **`r`-shallow minor** of `G` if there exists an `r`-shallow minor model
of `H` in `G`. -/
def IsShallowMinor (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsShallowMinorModel r H G B

/-- A graph `G` has the clique `K_h` as an **`r`-shallow minor**. -/
def HasShallowCliqueMinor (r : ℕ) (G : SimpleGraph V) (h : ℕ) : Prop :=
  IsShallowMinor r (SimpleGraph.completeGraph (Fin h)) G

/-- Unwrap `HasShallowCliqueMinor` into `IsShallowMinor`. -/
theorem HasShallowCliqueMinor.isShallowMinor {r : ℕ} {G : SimpleGraph V} {h : ℕ}
    (hm : HasShallowCliqueMinor r G h) :
    IsShallowMinor r (SimpleGraph.completeGraph (Fin h)) G :=
  hm

/-- Construct `HasShallowCliqueMinor` from an `IsShallowMinorModel` of `K_h`. -/
theorem hasShallowCliqueMinor_of_model {r : ℕ} {G : SimpleGraph V} {h : ℕ}
    {B : Fin h → Set V} (hm : IsShallowMinorModel r (SimpleGraph.completeGraph (Fin h)) G B) :
    HasShallowCliqueMinor r G h :=
  ⟨B, hm⟩

/-- Construct an `IsShallowMinorModel` from a minor model and a branch-set radius bound. -/
theorem isShallowMinorModel_of_radius {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hM : SimpleGraph.IsMinorModel H G B)
    (hrad : ∀ u : W, ∃ root : B u, ∀ x : B u, (G.induce (B u)).edist root x ≤ r) :
    IsShallowMinorModel r H G B :=
  ⟨hM, hrad⟩

/-- Every `r`-shallow minor model is a minor model. -/
theorem IsShallowMinorModel.isMinorModel {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (h : IsShallowMinorModel r H G B) : SimpleGraph.IsMinorModel H G B :=
  h.1

/-- Shallow minor models are monotone in the depth bound `r`. -/
theorem IsShallowMinorModel.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (h : IsShallowMinorModel r₁ H G B) :
    IsShallowMinorModel r₂ H G B :=
  ⟨h.1, fun u ↦ let ⟨root, hroot⟩ := h.2 u; ⟨root, fun x ↦ (hroot x).trans (by exact_mod_cast hr)⟩⟩

/-- Shallow minors are monotone in the depth bound `r`. -/
theorem IsShallowMinor.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsShallowMinor r₁ H G) : IsShallowMinor r₂ H G :=
  let ⟨B, hB⟩ := h; ⟨B, hB.mono hr⟩

/-- Shallow clique minors are monotone in the depth bound `r`. -/
theorem HasShallowCliqueMinor.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {G : SimpleGraph V} {h : ℕ}
    (hm : HasShallowCliqueMinor r₁ G h) : HasShallowCliqueMinor r₂ G h :=
  IsShallowMinor.mono hr hm

/-- Every `r`-shallow minor is a graph minor. -/
theorem IsShallowMinor.isMinor {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsShallowMinor r H G) : SimpleGraph.IsMinor H G :=
  let ⟨B, hB⟩ := h; ⟨B, hB.1⟩

/-- Transfer of `IsShallowMinor` across a graph isomorphism on the minor side. -/
theorem IsShallowMinor.congr_left {U : Type*} {r : ℕ} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) (h : IsShallowMinor r H₁ G) : IsShallowMinor r H₂ G := by
  obtain ⟨B, hM, hrad⟩ := h
  refine ⟨fun w ↦ B (e.symm w), ?_, fun w ↦ hrad (e.symm w)⟩
  refine ⟨fun w ↦ hM.nonempty (e.symm w), fun w ↦ hM.connected (e.symm w), ?_, ?_⟩
  · intro w₁ w₂ hne
    exact hM.disjoint (e.symm.injective.ne hne)
  · intro w₁ w₂ hadj
    exact hM.exists_adj ((e.symm.map_rel_iff).mpr hadj)

/-- The **greatest reduced average density (grad) of rank `r`**, `∇_r(G)` (`main.tex:1340-1348`):
the supremum of `|E(H)| / |V(H)|` over all nonempty finite `r`-shallow minors `H` of `G`. -/
noncomputable def grad (G : SimpleGraph V) (r : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
    0 < m ∧ IsShallowMinor r H G ∧ d = (H.edgeSet.ncard : ℝ) / (m : ℝ) }

/-- Upper-bound witness showing that the grad density set of a finite graph is bounded above. -/
theorem grad_set_bddAbove [Finite V] (G : SimpleGraph V) (r : ℕ) :
    BddAbove { d : ℝ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      0 < m ∧ IsShallowMinor r H G ∧ d = (H.edgeSet.ncard : ℝ) / (m : ℝ) } := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro d ⟨m, H, hm, hmin, rfl⟩
  have hmle : m ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using hmin.isMinor.card_le
  have hedge : H.edgeSet.ncard ≤ m * m := by
    have hcard : H.edgeSet.ncard ≤ Fintype.card (Sym2 (Fin m)) := by
      calc H.edgeSet.ncard ≤ (Set.univ : Set (Sym2 (Fin m))).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = Fintype.card (Sym2 (Fin m)) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have hsym : Fintype.card (Sym2 (Fin m)) = m * (m + 1) / 2 := by
      rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
    have hle : m * (m + 1) / 2 ≤ m * m := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      nlinarith
    exact hcard.trans (hsym ▸ hle)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hmpos]
  calc (H.edgeSet.ncard : ℝ) ≤ (m * m : ℕ) := by exact_mod_cast hedge
    _ = (m : ℝ) * (m : ℝ) := by push_cast; rfl
    _ ≤ (Fintype.card V : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmle) (Nat.cast_nonneg _)

/-- For any finite `r`-shallow minor `H` of a finite graph `G`, `|E(H)| ≤ ∇_r(G) * |V(H)|`
(`main.tex:1346-1348`). -/
theorem card_edgeSet_le_grad_mul_card [Finite V] [Finite W] {r : ℕ}
    {H : SimpleGraph W} {G : SimpleGraph V} (hmin : IsShallowMinor r H G) :
    (H.edgeSet.ncard : ℝ) ≤ grad G r * (Nat.card W : ℝ) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  by_cases hW : Fintype.card W = 0
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
    have hedge : H.edgeSet = ∅ := Set.eq_empty_of_isEmpty _
    simp [hedge, Nat.card_eq_fintype_card]
  · have hm : 0 < Fintype.card W := Nat.pos_of_ne_zero hW
    let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
    let iso : H ≃g H' :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp [H'] }
    have hmin' : IsShallowMinor r H' G := hmin.congr_left iso
    have hedge_eq : H'.edgeSet.ncard = H.edgeSet.ncard := by
      have hbij : H.edgeSet ≃ H'.edgeSet :=
        { toFun := fun x ↦ ⟨Sym2.map iso x.1, by
            rcases x with ⟨e₀, he₀⟩
            induction e₀ using Sym2.ind with
            | _ a b =>
              simpa [SimpleGraph.mem_edgeSet] using (iso.map_rel_iff).mpr he₀⟩
          invFun := fun x ↦ ⟨Sym2.map iso.symm x.1, by
            rcases x with ⟨e₀, he₀⟩
            induction e₀ using Sym2.ind with
            | _ a b =>
              simpa [SimpleGraph.mem_edgeSet] using (iso.symm.map_rel_iff).mpr he₀⟩
          left_inv := fun ⟨e₀, _⟩ ↦ by
            ext
            induction e₀ using Sym2.ind with
            | _ a b => simp
          right_inv := fun ⟨e₀, _⟩ ↦ by
            ext
            induction e₀ using Sym2.ind with
            | _ a b => simp }
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr hbij.symm
    have hmem : (H'.edgeSet.ncard : ℝ) / (Fintype.card W : ℝ) ∈
        { d : ℝ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          0 < m ∧ IsShallowMinor r H G ∧ d = (H.edgeSet.ncard : ℝ) / (m : ℝ) } :=
      ⟨Fintype.card W, H', hm, hmin', rfl⟩
    have hle : (H'.edgeSet.ncard : ℝ) / (Fintype.card W : ℝ) ≤ grad G r :=
      le_csSup (grad_set_bddAbove G r) hmem
    have hmpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hmpos] at hle
    rw [hedge_eq, ← Nat.card_eq_fintype_card] at hle
    exact hle

/-- Upper-bound criterion for `grad G r`: if `0 ≤ c` and every nonempty finite `r`-shallow
minor `H` of `G` has `|E(H)| ≤ c * |V(H)|`, then `grad G r ≤ c`. -/
theorem grad_le_of_forall {G : SimpleGraph V} {r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 0 < m → IsShallowMinor r H G →
      (H.edgeSet.ncard : ℝ) ≤ c * (m : ℝ)) :
    grad G r ≤ c := by
  unfold grad
  by_cases hne : { d : ℝ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      0 < m ∧ IsShallowMinor r H G ∧ d = (H.edgeSet.ncard : ℝ) / (m : ℝ) }.Nonempty
  · refine csSup_le hne ?_
    rintro d ⟨m, H, hm, hmin, rfl⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
    exact h m H hm hmin
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hc

/-- A graph `G` satisfies a **polynomial expansion bound** of order `k` with constant `C`
(`theo:p:e:separator`, `main.tex:1326, 1340`) if `∇_r(G) ≤ C * r ^ k` for every positive
integer rank `r ≥ 1`. -/
def HasPolyExpansionBound (G : SimpleGraph V) (C k : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → grad G r ≤ C * (r : ℝ) ^ k

/-- Characterization of `HasPolyExpansionBound`. -/
theorem hasPolyExpansionBound_iff {G : SimpleGraph V} {C k : ℝ} :
    HasPolyExpansionBound G C k ↔ ∀ r : ℕ, 1 ≤ r → grad G r ≤ C * (r : ℝ) ^ k :=
  Iff.rfl

end Section1Defs

/-! ### Section 2: Vertex Covers, Excess, and `λ`-Divisions -/

section Section2Defs

variable {V : Type*}

/-- A finite family of clusters `𝒲` is a **cover** of `V` (`main.tex:1391-1394`) if every
vertex lies in at least one cluster of `𝒲`. -/
def IsVertexCover (𝒲 : Finset (Finset V)) : Prop :=
  ∀ v : V, ∃ C ∈ 𝒲, v ∈ C

/-- Characterization of `IsVertexCover`. -/
theorem isVertexCover_iff {𝒲 : Finset (Finset V)} :
    IsVertexCover 𝒲 ↔ ∀ v : V, ∃ C ∈ 𝒲, v ∈ C :=
  Iff.rfl

/-- The subcollection of clusters in `𝒲` containing vertex `v`. -/
noncomputable def clustersContaining (𝒲 : Finset (Finset V)) (v : V) : Finset (Finset V) := by
  classical
  exact 𝒲.filter (fun C ↦ v ∈ C)

/-- Membership characterization for `clustersContaining`. -/
theorem mem_clustersContaining {𝒲 : Finset (Finset V)} {v : V} {C : Finset V} :
    C ∈ clustersContaining 𝒲 v ↔ C ∈ 𝒲 ∧ v ∈ C := by
  classical
  simp [clustersContaining]

/-- The **excess** of a vertex `v` in a cover `𝒲` (`main.tex:1395-1396`): if `v` appears in `j`
clusters, its excess is `j - 1`. -/
noncomputable def vertexExcess (𝒲 : Finset (Finset V)) (v : V) : ℕ :=
  (clustersContaining 𝒲 v).card - 1

/-- Explicit formula for `vertexExcess`. -/
theorem vertexExcess_eq (𝒲 : Finset (Finset V)) (v : V) :
    vertexExcess 𝒲 v = (clustersContaining 𝒲 v).card - 1 := by
  rfl

/-- The **total excess** of a cover `𝒲` (`main.tex:1397-1398`): the sum of vertex excesses
over all vertices in `V`. -/
noncomputable def totalExcess [Fintype V] (𝒲 : Finset (Finset V)) : ℕ :=
  ∑ v : V, vertexExcess 𝒲 v

/-- Explicit formula for `totalExcess`. -/
theorem totalExcess_eq [Fintype V] (𝒲 : Finset (Finset V)) :
    totalExcess 𝒲 = ∑ v : V, vertexExcess 𝒲 v := by
  rfl

/-- A vertex `v` is an **interior vertex** of a cover `𝒲` (`main.tex:1411-1413`) if it appears
in exactly one cluster of `𝒲`. -/
def IsInteriorVertex (𝒲 : Finset (Finset V)) (v : V) : Prop :=
  (clustersContaining 𝒲 v).card = 1

/-- Characterization of `IsInteriorVertex`. -/
theorem isInteriorVertex_iff {𝒲 : Finset (Finset V)} {v : V} :
    IsInteriorVertex 𝒲 v ↔ (clustersContaining 𝒲 v).card = 1 :=
  Iff.rfl

/-- A vertex `v` is a **boundary vertex** of a cover `𝒲` (`main.tex:1413-1414`) if it appears
in at least two clusters of `𝒲`. -/
def IsBoundaryVertex (𝒲 : Finset (Finset V)) (v : V) : Prop :=
  2 ≤ (clustersContaining 𝒲 v).card

/-- Characterization of `IsBoundaryVertex`. -/
theorem isBoundaryVertex_iff {𝒲 : Finset (Finset V)} {v : V} :
    IsBoundaryVertex 𝒲 v ↔ 2 ≤ (clustersContaining 𝒲 v).card :=
  Iff.rfl

/-- Literal Definition 2.1 (`main.tex:1400-1409`): a cover `𝒲` of `G` is a **strict
`λ`-division** if (i) for any two clusters `C, C' ∈ 𝒲`, `C \ C'` and `C' \ C` are separate
in `G`, and (ii) every cluster has size at most `λ`. -/
def IsStrictLambdaDivision (G : SimpleGraph V) (lam : ℕ) (𝒲 : Finset (Finset V)) : Prop :=
  IsVertexCover 𝒲 ∧
    (∀ C ∈ 𝒲, ∀ C' ∈ 𝒲,
      AreSeparate G ((C : Set V) \ (C' : Set V)) ((C' : Set V) \ (C : Set V))) ∧
    ∀ C ∈ 𝒲, C.card ≤ lam

/-- Characterization of `IsStrictLambdaDivision`. -/
theorem isStrictLambdaDivision_iff {G : SimpleGraph V} {lam : ℕ} {𝒲 : Finset (Finset V)} :
    IsStrictLambdaDivision G lam 𝒲 ↔
      IsVertexCover 𝒲 ∧
        (∀ C ∈ 𝒲, ∀ C' ∈ 𝒲,
          AreSeparate G ((C : Set V) \ (C' : Set V)) ((C' : Set V) \ (C : Set V))) ∧
        ∀ C ∈ 𝒲, C.card ≤ lam :=
  Iff.rfl

/-- Repaired standard `λ`-division (Frederickson / HKRS `r`-division, matching the proof of
Lemma 2.2 in `main.tex:1448-1552`): a cover `𝒲` of `G` whose every edge is contained in at
least one cluster and whose every cluster has size at most `λ`. -/
def IsLambdaDivision (G : SimpleGraph V) (lam : ℕ) (𝒲 : Finset (Finset V)) : Prop :=
  IsVertexCover 𝒲 ∧
    (∀ ⦃u v : V⦄, G.Adj u v → ∃ C ∈ 𝒲, u ∈ C ∧ v ∈ C) ∧
    ∀ C ∈ 𝒲, C.card ≤ lam

/-- Characterization of `IsLambdaDivision`. -/
theorem isLambdaDivision_iff {G : SimpleGraph V} {lam : ℕ} {𝒲 : Finset (Finset V)} :
    IsLambdaDivision G lam 𝒲 ↔
      IsVertexCover 𝒲 ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∃ C ∈ 𝒲, u ∈ C ∧ v ∈ C) ∧
        ∀ C ∈ 𝒲, C.card ≤ lam :=
  Iff.rfl

/-- Every strict `λ`-division (literal Definition 2.1) is a repaired edge-covering
`λ`-division. -/
theorem IsStrictLambdaDivision.isLambdaDivision {G : SimpleGraph V} {lam : ℕ}
    {𝒲 : Finset (Finset V)} (h : IsStrictLambdaDivision G lam 𝒲) :
    IsLambdaDivision G lam 𝒲 := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro u v huv
  obtain ⟨Cu, hCu, hu⟩ := h.1 u
  obtain ⟨Cv, hCv, hv⟩ := h.1 v
  by_cases hvu : v ∈ Cu
  · exact ⟨Cu, hCu, hu, hvu⟩
  · by_cases huv' : u ∈ Cv
    · exact ⟨Cv, hCv, huv', hv⟩
    · exfalso
      exact (h.2.1 Cu hCu Cv hCv).2 ⟨hu, huv'⟩ ⟨hv, hvu⟩ huv

/-- In any repaired `λ`-division, the entire neighborhood of an interior vertex lies in its
unique cluster (`main.tex:1414-1415`). -/
theorem IsLambdaDivision.adj_mem_of_isInteriorVertex {G : SimpleGraph V} {lam : ℕ}
    {𝒲 : Finset (Finset V)} (hdiv : IsLambdaDivision G lam 𝒲) {v u : V} {C : Finset V}
    (hint : IsInteriorVertex 𝒲 v) (hC : C ∈ 𝒲) (hvC : v ∈ C) (hadj : G.Adj v u) : u ∈ C := by
  obtain ⟨C', hC', hvC', huC'⟩ := hdiv.2.1 hadj
  have h1 : C ∈ clustersContaining 𝒲 v := mem_clustersContaining.mpr ⟨hC, hvC⟩
  have h2 : C' ∈ clustersContaining 𝒲 v := mem_clustersContaining.mpr ⟨hC', hvC'⟩
  have heq : C = C' := Finset.card_le_one.mp hint.le C h1 C' h2
  exact heq ▸ huC'

/-- Hereditary sublinear separator hypothesis (`main.tex:1437-1440`): every induced subgraph
of `G` on `m ≥ 2` vertices has a balanced `(2/3)`-separator of size at most
`c * m ^ α * (log m) ^ β`. -/
def HasHereditarySeparator (G : SimpleGraph V) (c α β : ℝ) : Prop :=
  ∀ U : Finset V, 2 ≤ U.card →
    ∃ Z : Set U, IsBalancedSeparator (G.induce (U : Set V)) Z ∧
      (Z.ncard : ℝ) ≤ c * (U.card : ℝ) ^ α * (Real.log (U.card : ℝ)) ^ β

/-- Characterization of `HasHereditarySeparator`. -/
theorem hasHereditarySeparator_iff {G : SimpleGraph V} {c α β : ℝ} :
    HasHereditarySeparator G c α β ↔
      ∀ U : Finset V, 2 ≤ U.card →
        ∃ Z : Set U, IsBalancedSeparator (G.induce (U : Set V)) Z ∧
          (Z.ncard : ℝ) ≤ c * (U.card : ℝ) ^ α * (Real.log (U.card : ℝ)) ^ β :=
  Iff.rfl

end Section2Defs

/-! ### Section 3: Shadowing, Exposure, Density, and Line Segments -/

section Section3Defs

variable {E : Type*} [NormedAddCommGroup E]

/-- An object `f ⊆ E` **`σ`-shadows** another object `g ⊆ E` (`main.tex:1560-1579`) if
`g ⊆ f ⊕ closedBall 0 (σ * diam g)`. -/
def Shadows (σ : ℝ) (f g : Set E) : Prop :=
  g ⊆ f + Metric.closedBall (0 : E) (σ * Metric.diam g)

/-- Pointwise distance characterization of `Shadows`. -/
theorem shadows_iff {σ : ℝ} {f g : Set E} :
    Shadows σ f g ↔ ∀ q ∈ g, ∃ u ∈ f, dist q u ≤ σ * Metric.diam g := by
  constructor
  · intro h q hq
    rcases Set.mem_add.mp (h hq) with ⟨u, hu, w, hw, rfl⟩
    refine ⟨u, hu, ?_⟩
    simpa [dist_eq_norm] using hw
  · intro h q hq
    obtain ⟨u, hu, hdist⟩ := h q hq
    refine Set.mem_add.mpr ⟨u, hu, q - u, ?_, by abel⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hdist

/-- For a compact nonempty object `f`, `Shadows σ f g` is equivalent to the `infDist` condition
`∀ q ∈ g, Metric.infDist q f ≤ σ * Metric.diam g` (`main.tex:1564-1579`). -/
theorem shadows_iff_forall_infDist_le {σ : ℝ} {f g : Set E}
    (hcomp : IsCompact f) (hne : f.Nonempty) :
    Shadows σ f g ↔ ∀ q ∈ g, Metric.infDist q f ≤ σ * Metric.diam g := by
  rw [shadows_iff]
  constructor
  · intro h q hq
    obtain ⟨u, hu, hdist⟩ := h q hq
    exact (Metric.infDist_le_dist_of_mem hu).trans hdist
  · intro h q hq
    obtain ⟨u, hu, hmin⟩ := hcomp.exists_infDist_eq_dist hne q
    exact ⟨u, hu, hmin ▸ h q hq⟩

/-- A family of objects `𝒰` is **`σ`-exposed** (`main.tex:1585-1587`) if no object in `𝒰`
`σ`-shadows another distinct object in `𝒰`. -/
def IsExposed (σ : ℝ) (𝒰 : Set (Set E)) : Prop :=
  ∀ f ∈ 𝒰, ∀ g ∈ 𝒰, f ≠ g → ¬ Shadows σ f g

/-- Characterization of `IsExposed`. -/
theorem isExposed_iff {σ : ℝ} {𝒰 : Set (Set E)} :
    IsExposed σ 𝒰 ↔ ∀ f ∈ 𝒰, ∀ g ∈ 𝒰, f ≠ g → ¬ Shadows σ f g :=
  Iff.rfl

/-- A family of objects `𝒰` is **`(σ, k)`-exposed** (`main.tex:1876-1878`) if every object
`f ∈ 𝒰` is `σ`-shadowed by at most `k` other objects in `𝒰`. -/
def IsKExposed (σ : ℝ) (k : ℕ) (𝒰 : Set (Set E)) : Prop :=
  ∀ f ∈ 𝒰, ({g ∈ 𝒰 | g ≠ f ∧ Shadows σ g f} : Set (Set E)).encard ≤ k

/-- Characterization of `IsKExposed`. -/
theorem isKExposed_iff {σ : ℝ} {k : ℕ} {𝒰 : Set (Set E)} :
    IsKExposed σ k 𝒰 ↔
      ∀ f ∈ 𝒰, ({g ∈ 𝒰 | g ≠ f ∧ Shadows σ g f} : Set (Set E)).encard ≤ k :=
  Iff.rfl

/-- `(σ, 0)`-exposed is equivalent to `σ`-exposed. -/
theorem isKExposed_zero_iff {σ : ℝ} {𝒰 : Set (Set E)} :
    IsKExposed σ 0 𝒰 ↔ IsExposed σ 𝒰 := by
  constructor
  · intro h f hf g hg hne hsh
    have h0 := h g hg
    have hmem : f ∈ {x ∈ 𝒰 | x ≠ g ∧ Shadows σ x g} := ⟨hf, hne, hsh⟩
    have hpos : (1 : ℕ∞) ≤ ({x ∈ 𝒰 | x ≠ g ∧ Shadows σ x g} : Set (Set E)).encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨f, hmem⟩
    have hle : (1 : ℕ∞) ≤ 0 := hpos.trans (by simpa using h0)
    exact absurd hle (by decide)
  · intro h f hf
    have hemp : {g ∈ 𝒰 | g ≠ f ∧ Shadows σ g f} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hg hne
      exact h g hg f hf hne
    simp [hemp]

/-- The **density** of a set of objects `𝒰` (`main.tex:1864-1871, 1884-1898`): the supremum,
over all closed balls `closedBall c r` (`r ≥ 0`), of the number of objects in `𝒰` intersecting
the ball with diameter at least `2 * r`. -/
noncomputable def density (𝒰 : Set (Set E)) : ℕ∞ :=
  ⨆ (c : E) (r : ℝ) (_ : 0 ≤ r),
    ({s ∈ 𝒰 | (s ∩ Metric.closedBall c r).Nonempty ∧ 2 * r ≤ Metric.diam s} :
      Set (Set E)).encard

/-- Upper-bound criterion for `density`. -/
theorem density_le_iff {𝒰 : Set (Set E)} {ρ : ℕ∞} :
    density 𝒰 ≤ ρ ↔
      ∀ (c : E) (r : ℝ), 0 ≤ r →
        ({s ∈ 𝒰 | (s ∩ Metric.closedBall c r).Nonempty ∧ 2 * r ≤ Metric.diam s} :
          Set (Set E)).encard ≤ ρ := by
  simp only [density, iSup_le_iff]

/-- Density is monotone under inclusion of families. -/
theorem density_mono {𝒰 𝒱 : Set (Set E)} (h : 𝒰 ⊆ 𝒱) : density 𝒰 ≤ density 𝒱 := by
  rw [density_le_iff]
  intro c r hr
  refine (Set.encard_le_encard ?_).trans
    (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  exact fun s ⟨hs, hrest⟩ ↦ ⟨h hs, hrest⟩

/-- A subset `s ⊆ E` is a **closed line segment** if `s = segment ℝ a b` for some endpoints
`a, b : E`. -/
def IsSegment [NormedSpace ℝ E] (s : Set E) : Prop :=
  ∃ a b : E, s = segment ℝ a b

/-- Characterization of `IsSegment`. -/
theorem isSegment_iff [NormedSpace ℝ E] {s : Set E} :
    IsSegment s ↔ ∃ a b : E, s = segment ℝ a b :=
  Iff.rfl

/-- The unoriented line angle between two segments `s₁, s₂` in a real inner product space is at
most `θ` (`lemlab{small:angles}`, `main.tex:1721-1722`) if every pair of nonzero chord vectors
along `s₁` and `s₂` forms an unoriented angle `≤ θ` up to sign reversal. -/
def SegmentAngleLe {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (θ : ℝ) (s₁ s₂ : Set F) : Prop :=
  ∀ ⦃x₁ y₁⦄, x₁ ∈ s₁ → y₁ ∈ s₁ → x₁ ≠ y₁ →
    ∀ ⦃x₂ y₂⦄, x₂ ∈ s₂ → y₂ ∈ s₂ → x₂ ≠ y₂ →
      min (InnerProductGeometry.angle (y₁ - x₁) (y₂ - x₂))
          (InnerProductGeometry.angle (y₁ - x₁) (x₂ - y₂)) ≤ θ

/-- Characterization of `SegmentAngleLe`. -/
theorem segmentAngleLe_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {θ : ℝ} {s₁ s₂ : Set F} :
    SegmentAngleLe θ s₁ s₂ ↔
      ∀ ⦃x₁ y₁⦄, x₁ ∈ s₁ → y₁ ∈ s₁ → x₁ ≠ y₁ →
        ∀ ⦃x₂ y₂⦄, x₂ ∈ s₂ → y₂ ∈ s₂ → x₂ ≠ y₂ →
          min (InnerProductGeometry.angle (y₁ - x₁) (y₂ - x₂))
              (InnerProductGeometry.angle (y₁ - x₁) (x₂ - y₂)) ≤ θ :=
  Iff.rfl

end Section3Defs

end Papers.arxiv_1603_03098
