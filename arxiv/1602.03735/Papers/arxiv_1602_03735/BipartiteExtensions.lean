module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Saptarshi Bej, "Coloring Sums of
   Extensions of Certain Graphs", arXiv:1602.03735 (v1), https://arxiv.org/abs/1602.03735.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1602_03735.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Hall

/-!
# Bipartite Graph Extensions and Chromatic Sums

This module formalizes Section 3.2 of Kok and Bej (`arXiv:1602.03735v1`), covering
non-adjacent neighbor sets, the existence characterization of complete degree-extensions of
bipartite graphs (disproving Theorem 3.5 on $K_{3,3}$ and providing the sharp iff repair),
refutations of all four cases of Theorem 3.6 under all standing and local hypotheses together
with a standing non-vacuity witness, Corollary 3.7(i) via Hall's marriage theorem, and both a
refutation and the sharp lower bound for Corollary 3.7(ii).

## Main declarations

- `Papers.arxiv_1602_03735.nonAdjNeighbors`,
  `Papers.arxiv_1602_03735.nonAdjNeighborSet`: non-adjacent neighbor sets $N^c(v)$ and
  $N^c(S)$ (Definition 3.5).
- `Papers.arxiv_1602_03735.thm3_9_counterexample_k33`,
  `Papers.arxiv_1602_03735.hasCompleteDegreeExtension_of_isBipartiteWith_iff`: counterexample
  to and sharp characterization of Theorem 3.5 (Lean prefix `thm3_9_*`).
- `Papers.arxiv_1602_03735.maxBiDistinctNonAdj`,
  `Papers.arxiv_1602_03735.thm3_10_formula_1_i`,
  `Papers.arxiv_1602_03735.thm3_10_formula_1_ii`,
  `Papers.arxiv_1602_03735.thm3_10_formula_2_i`,
  `Papers.arxiv_1602_03735.thm3_10_formula_2_ii`,
  `Papers.arxiv_1602_03735.thm3_10_case1_i_refuted`,
  `Papers.arxiv_1602_03735.thm3_10_case1_ii_refuted`,
  `Papers.arxiv_1602_03735.thm3_10_case2_i_refuted`,
  `Papers.arxiv_1602_03735.thm3_10_case2_ii_refuted`,
  `Papers.arxiv_1602_03735.thm3_10_standing_nonvacuity`: refutations of all four cases of
  Theorem 3.6 (Lean prefix `thm3_10_*`) and standing non-vacuity witness on $P_6$.
- `Papers.arxiv_1602_03735.extMinChromaticSum_of_hall_compl`: Corollary 3.7(i).
- `Papers.arxiv_1602_03735.cor3_12_ii_refuted`,
  `Papers.arxiv_1602_03735.cor3_12_ii_lower_bound`: refutation and true lower bound for
  Corollary 3.7(ii) (Lean prefix `cor3_12_*`).

## Source correspondence

- `main.tex` (`arXiv:1602.03735v1`, Section 3.2):
  - Theorem 3.5 (`main.tex:178-188`, Lean prefix `thm3_9_*`),
  - Theorem 3.6 (`main.tex:190-198`, Lean prefix `thm3_10_*`),
  - Definition 3.5 (`main.tex:211-213`),
  - Corollary 3.7 (`main.tex:215-218`, Lean prefix `cor3_12_*`).
-/

namespace Papers.arxiv_1602_03735

open SimpleGraph

public section

/-! ### Definition 3.5: Non-adjacent neighbors in a bipartite graph -/

/-- The set of vertices in `Y` not adjacent to `v` in `G`. -/
def nonAdjNeighbors {V : Type*} (G : SimpleGraph V) (Y : Set V) (v : V) : Set V :=
  {y ∈ Y | ¬ G.Adj v y}

/-- The union of `nonAdjNeighbors G Y v` over all `v ∈ S`. -/
def nonAdjNeighborSet {V : Type*} (G : SimpleGraph V) (Y S : Set V) : Set V :=
  ⋃ v ∈ S, nonAdjNeighbors G Y v

theorem nonAdjNeighbors_def {V : Type*} (G : SimpleGraph V) (Y : Set V) (v : V) :
    nonAdjNeighbors G Y v = {y ∈ Y | ¬ G.Adj v y} := by delta nonAdjNeighbors; rfl

@[simp]
theorem mem_nonAdjNeighbors {V : Type*} {G : SimpleGraph V} {Y : Set V} {v y : V} :
    y ∈ nonAdjNeighbors G Y v ↔ y ∈ Y ∧ ¬ G.Adj v y := by delta nonAdjNeighbors; rfl

theorem nonAdjNeighborSet_def {V : Type*} (G : SimpleGraph V) (Y S : Set V) :
    nonAdjNeighborSet G Y S = ⋃ v ∈ S, nonAdjNeighbors G Y v := by delta nonAdjNeighborSet; rfl

@[simp]
theorem mem_nonAdjNeighborSet {V : Type*} {G : SimpleGraph V} {Y S : Set V} {y : V} :
    y ∈ nonAdjNeighborSet G Y S ↔ ∃ v ∈ S, y ∈ Y ∧ ¬ G.Adj v y := by
  simp only [nonAdjNeighborSet_def, Set.mem_iUnion, mem_nonAdjNeighbors, exists_prop]

/-! ### Private helper lemmas for bipartitions, Hall matchings, and colorings -/

private def castColoring {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    (hmn : m = n) (c : G.Coloring (Fin m)) : G.Coloring (Fin n) :=
  SimpleGraph.Coloring.mk (fun v ↦ Fin.cast hmn (c v)) fun hadj hEq ↦
    c.valid hadj (Fin.cast_injective hmn hEq)

private theorem coloringSum_castColoring {V : Type*} [Fintype V] {G : SimpleGraph V} {m n : ℕ}
    (hmn : m = n) (c : G.Coloring (Fin m)) :
    coloringSum (castColoring hmn c) = coloringSum c := by
  rw [coloringSum_def, coloringSum_def]; rfl

private theorem ncard_add_ncard_of_bipartite {V : Type*} [Fintype V] {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ) : X.ncard + Y.ncard = Fintype.card V := by
  rw [← Set.ncard_union_eq hdisj (Set.toFinite X) (Set.toFinite Y), huniv,
    Set.ncard_univ, Nat.card_eq_fintype_card]

private theorem card_filter_mem_eq_ncard {V : Type*} [Fintype V] (S : Set V)
    [DecidablePred (· ∈ S)] : (Finset.univ.filter (· ∈ S)).card = S.ncard := by
  rw [Set.ncard_eq_toFinset_card S (Set.toFinite S)]; congr 1; ext v; simp

private theorem card_filter_notMem_eq_ncard {V : Type*} [Fintype V] {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ) [DecidablePred (· ∈ X)] :
    (Finset.univ.filter (· ∉ X)).card = Y.ncard := by
  classical
  have hfilt : Finset.univ.filter (· ∉ X) = Finset.univ.filter (· ∈ Y) := by
    ext v; have hv : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, huniv]; exact Set.mem_univ v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hnx ↦ hv.resolve_left hnx, fun hvY ↦ hdisj.notMem_of_mem_right hvY⟩
  rw [hfilt, card_filter_mem_eq_ncard Y]

private theorem isClique_compl_of_isBipartiteWith {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) : (Gᶜ).IsClique X ∧ (Gᶜ).IsClique Y :=
  ⟨fun _ hu _ hv hne ↦ ⟨hne, fun h ↦ (hXY.mem_of_adj h).elim
      (fun ⟨_, hvY⟩ ↦ hXY.disjoint.le_bot ⟨hv, hvY⟩)
      (fun ⟨huY, _⟩ ↦ hXY.disjoint.le_bot ⟨hu, huY⟩)⟩,
    fun _ hu _ hv hne ↦ ⟨hne, fun h ↦ (hXY.mem_of_adj h).elim
      (fun ⟨huX, _⟩ ↦ hXY.disjoint.le_bot ⟨huX, hu⟩)
      (fun ⟨_, hvX⟩ ↦ hXY.disjoint.le_bot ⟨hvX, hv⟩)⟩⟩

private theorem neighborSet_between_compl_eq {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y) {v : V} (hv : v ∈ X) :
    ((Gᶜ).between X Y).neighborSet v = nonAdjNeighbors G Y v := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.between_adj, SimpleGraph.compl_adj,
    mem_nonAdjNeighbors]
  refine ⟨?_, fun ⟨hy, hna⟩ ↦ ⟨⟨hdisj.ne_of_mem hv hy, hna⟩, Or.inl ⟨hv, hy⟩⟩⟩
  rintro ⟨⟨_, hna⟩, ⟨_, hy⟩ | ⟨hvY, _⟩⟩
  · exact ⟨hy, hna⟩
  · exact (hdisj.le_bot ⟨hv, hvY⟩).elim

private theorem biUnion_neighborSet_between_compl_eq {V : Type*} {G : SimpleGraph V}
    {X Y S : Set V} (hdisj : Disjoint X Y) (hS : S ⊆ X) :
    (⋃ v ∈ S, ((Gᶜ).between X Y).neighborSet v) = nonAdjNeighborSet G Y S := by
  ext y; simp only [Set.mem_iUnion, SimpleGraph.mem_neighborSet, mem_nonAdjNeighborSet]
  refine ⟨fun ⟨v, hv, hadj⟩ ↦ ⟨v, hv, mem_nonAdjNeighbors.mp
      ((neighborSet_between_compl_eq hdisj (hS hv)).subset hadj)⟩, fun ⟨v, hv, hy, hna⟩ ↦ ?_⟩
  refine ⟨v, hv, ?_⟩
  rw [← SimpleGraph.mem_neighborSet, neighborSet_between_compl_eq hdisj (hS hv),
    mem_nonAdjNeighbors]
  exact ⟨hy, hna⟩

private theorem exists_perfectMatching_between_of_hall {V : Type*} [Finite V]
    {G : SimpleGraph V} {X Y : Set V} (hXY : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Set.univ) (hbal : X.ncard = Y.ncard)
    (hhall : ∀ S ⊆ X, S.ncard ≤ (nonAdjNeighborSet G Y S).ncard) :
    ∃ M : ((Gᶜ).between X Y).Subgraph, M.IsPerfectMatching := by
  classical
  have := Fintype.ofFinite V
  let B : SimpleGraph V := (Gᶜ).between X Y
  have hB : B.IsBipartiteWith X Y := between_isBipartiteWith hXY.disjoint
  refine SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le hB fun s ↦ ?_
  let s₁ : Set V := s ∩ X; let s₂ : Set V := s ∩ Y
  have hs_eq : s = s₁ ∪ s₂ := by
    ext v; have hv : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, huniv]; exact Set.mem_univ v
    simp only [s₁, s₂, Set.mem_union, Set.mem_inter_iff]; tauto
  have hN_eq : (⋃ x ∈ s, B.neighborSet x) =
      (⋃ x ∈ s₁, B.neighborSet x) ∪ (⋃ y ∈ s₂, B.neighborSet y) := by
    ext z; simp only [Set.mem_iUnion, Set.mem_union]; rw [hs_eq]; simp only [Set.mem_union]
    exact ⟨by rintro ⟨x, hx | hx, hz⟩; exacts [Or.inl ⟨x, hx, hz⟩, Or.inr ⟨x, hx, hz⟩],
      by rintro (⟨x, hx, hz⟩ | ⟨y, hy, hz⟩); exacts [⟨x, Or.inl hx, hz⟩, ⟨y, Or.inr hy, hz⟩]⟩
  have hN₁_sub : (⋃ x ∈ s₁, B.neighborSet x) ⊆ Y := fun z hz ↦
    let ⟨_, hx, hzx⟩ := Set.mem_iUnion₂.mp hz; isBipartiteWith_neighborSet_subset hB hx.2 hzx
  have hN₂_sub : (⋃ y ∈ s₂, B.neighborSet y) ⊆ X := fun z hz ↦
    let ⟨_, hy, hzy⟩ := Set.mem_iUnion₂.mp hz; isBipartiteWith_neighborSet_subset' hB hy.2 hzy
  have hs₁_le : s₁.ncard ≤ (⋃ x ∈ s₁, B.neighborSet x).ncard := by
    rw [biUnion_neighborSet_between_compl_eq hXY.disjoint Set.inter_subset_right]
    exact hhall s₁ Set.inter_subset_right
  have hs₂_le : s₂.ncard ≤ (⋃ y ∈ s₂, B.neighborSet y).ncard := by
    let S' : Set V := X \ (⋃ y ∈ s₂, B.neighborSet y)
    have hNS'_sub : (⋃ x ∈ S', B.neighborSet x) ⊆ Y \ s₂ := fun y hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hxy⟩
      exact ⟨isBipartiteWith_neighborSet_subset hB hx.1 hxy, fun hys₂ ↦ hx.2
        (Set.mem_iUnion₂.mpr ⟨y, hys₂, (SimpleGraph.mem_neighborSet _ _ _).mpr
          ((SimpleGraph.mem_neighborSet _ _ _).mp hxy).symm⟩)⟩
    have hS'_le : S'.ncard ≤ (Y \ s₂).ncard :=
      (hhall S' Set.sdiff_subset).trans ((by rw [biUnion_neighborSet_between_compl_eq hXY.disjoint
        Set.sdiff_subset] : (nonAdjNeighborSet G Y S').ncard = _).trans_le
        (Set.ncard_le_ncard hNS'_sub (Set.toFinite _)))
    have hdiffX : S'.ncard + (⋃ y ∈ s₂, B.neighborSet y).ncard = X.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hN₂_sub (Set.toFinite X)
    have hdiffY : (Y \ s₂).ncard + s₂.ncard = Y.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (s := s₂) Set.inter_subset_right (Set.toFinite Y)
    omega
  calc s.ncard = s₁.ncard + s₂.ncard := (hs_eq ▸ Set.ncard_union_eq
        (hXY.disjoint.mono Set.inter_subset_right Set.inter_subset_right)
        (Set.toFinite s₁) (Set.toFinite s₂))
    _ ≤ (⋃ x ∈ s₁, B.neighborSet x).ncard + (⋃ y ∈ s₂, B.neighborSet y).ncard :=
      Nat.add_le_add hs₁_le hs₂_le
    _ = (⋃ x ∈ s, B.neighborSet x).ncard := by
      rw [hN_eq]; exact (Set.ncard_union_eq (hXY.disjoint.symm.mono hN₁_sub hN₂_sub)
        (Set.toFinite _) (Set.toFinite _)).symm

/-! ### Theorem 3.5 (prefix `thm3_9_*`): Sharp characterization and $K_{3,3}$ counterexample -/

/-- Sharp characterization of when a bipartite graph of even order at least `2` admits a
complete degree-extension. -/
theorem hasCompleteDegreeExtension_of_isBipartiteWith_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Set V}
    (hcard : 2 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hXY : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Set.univ) :
    HasCompleteDegreeExtension G ↔ Even X.ncard ∨ ∃ x ∈ X, ∃ y ∈ Y, ¬ G.Adj x y := by
  classical
  have hXY_sum := ncard_add_ncard_of_bipartite hXY.disjoint huniv
  have heven_iff : Even X.ncard ↔ Even Y.ncard := by
    rcases heven with ⟨k, hk⟩
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨k - m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨k - m, by omega⟩⟩
  obtain ⟨hcX, hcY⟩ := isClique_compl_of_isBipartiteWith hXY
  constructor
  · intro hHas; by_contra hneg; push Not at hneg; rcases hneg with ⟨hoddX, hcomp⟩
    obtain ⟨_, _, M, hM⟩ := hasCompleteDegreeExtension_iff.mp hHas
    have hMX_verts : (M.induce X).verts = X := by ext v; simp
    have hMX_match : (M.induce X).IsMatching := fun x hx ↦ by
      rw [hMX_verts] at hx; obtain ⟨w, hxw, huniq⟩ := hM.1 (hM.2 x)
      have hwX : w ∈ X := by
        have hwU : w ∈ X ∪ Y := by rw [huniv]; exact Set.mem_univ w
        exact hwU.elim id fun hwY ↦ ((M.adj_sub hxw).2 (hcomp x hx w hwY)).elim
      exact ⟨w, ⟨hx, hwX, hxw⟩, fun y hy ↦ huniq y hy.2.2⟩
    exact (Nat.not_even_iff_odd.mpr hoddX)
      ((hcX.even_iff_exists_isMatching (Set.toFinite X)).mpr ⟨_, hMX_verts, hMX_match⟩)
  · intro h; rw [hasCompleteDegreeExtension_iff]; refine ⟨hcard, heven, ?_⟩
    by_cases hEvenX : Even X.ncard
    · obtain ⟨MX, hMX_v, hMX_m⟩ := (hcX.even_iff_exists_isMatching (Set.toFinite X)).mp hEvenX
      obtain ⟨MY, hMY_v, hMY_m⟩ :=
        (hcY.even_iff_exists_isMatching (Set.toFinite Y)).mp (heven_iff.mp hEvenX)
      have hdisj := hXY.disjoint.mono (hMX_v ▸ MX.support_subset_verts)
        (hMY_v ▸ MY.support_subset_verts)
      exact ⟨MX ⊔ MY, hMX_m.sup hMY_m hdisj,
        Subgraph.isSpanning_iff.mpr (by simp [hMX_v, hMY_v, huniv])⟩
    · obtain ⟨x, hx, y, hy, hna⟩ := h.resolve_left hEvenX
      have hadj : (Gᶜ).Adj x y := ⟨hXY.disjoint.ne_of_mem hx hy, hna⟩
      have heven_sdiff : ∀ {S : Set V} {z : V}, z ∈ S → ¬ Even S.ncard →
          Even (S \ {z}).ncard := fun hz hodd ↦ by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hz), Set.ncard_singleton]
        rcases Nat.even_or_odd _ with hE | ⟨k, _⟩
        exacts [(hodd hE).elim, ⟨k, by omega⟩]
      obtain ⟨MX, hMX_v, hMX_m⟩ := ((hcX.subset Set.sdiff_subset).even_iff_exists_isMatching
        (Set.toFinite _)).mp (heven_sdiff hx hEvenX)
      obtain ⟨MY, hMY_v, hMY_m⟩ := ((hcY.subset Set.sdiff_subset).even_iff_exists_isMatching
        (Set.toFinite _)).mp (heven_sdiff hy fun hY ↦ hEvenX (heven_iff.mpr hY))
      let Mxy : (Gᶜ).Subgraph := (Gᶜ).subgraphOfAdj hadj
      have hdisj_XY : Disjoint MX.support MY.support :=
        (hXY.disjoint.mono Set.sdiff_subset Set.sdiff_subset).mono
          (hMX_v ▸ MX.support_subset_verts) (hMY_v ▸ MY.support_subset_verts)
      have hdisj_xy : Disjoint (MX ⊔ MY).support Mxy.support :=
        Set.disjoint_left.mpr fun v hv1 hv2 ↦ by
          have h2 : Mxy.support ⊆ ({x, y} : Set V) := by simp [Mxy]
          rcases (MX ⊔ MY).support_subset_verts hv1 with hvX | hvY
          · rw [hMX_v] at hvX; exact (h2 hv2).elim (fun h ↦ hvX.2 h)
              (fun h ↦ hXY.disjoint.le_bot ⟨hvX.1, h ▸ hy⟩)
          · rw [hMY_v] at hvY; exact (h2 hv2).elim
              (fun h ↦ hXY.disjoint.le_bot ⟨h ▸ hx, hvY.1⟩) (fun h ↦ hvY.2 h)
      refine ⟨(MX ⊔ MY) ⊔ Mxy,
        (hMX_m.sup hMY_m hdisj_XY).sup (Subgraph.IsMatching.subgraphOfAdj hadj) hdisj_xy,
        Subgraph.isSpanning_iff.mpr ?_⟩
      ext v; have hv : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, huniv]; exact Set.mem_univ v
      simp only [Subgraph.verts_sup, Set.mem_union, hMX_v, hMY_v, Mxy,
        SimpleGraph.subgraphOfAdj_verts, Set.mem_singleton_iff, Set.mem_sdiff,
        Set.mem_univ, iff_true]
      by_cases hvx : v = x; · exact Or.inr (Or.inl hvx)
      by_cases hvy : v = y; · exact Or.inr (Or.inr hvy)
      exact hv.elim (fun hx' ↦ Or.inl (Or.inl ⟨hx', hvx⟩))
        (fun hy' ↦ Or.inl (Or.inr ⟨hy', hvy⟩))

/-- `K_{3,3}` satisfies all standing and balanced-bipartite hypotheses of Theorem 3.5, yet has no
complete degree-extension. -/
theorem thm3_9_counterexample_k33 :
    2 ≤ Fintype.card (Fin 3 ⊕ Fin 3) ∧
      Even (Fintype.card (Fin 3 ⊕ Fin 3)) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsBipartiteWith
        (Set.range Sum.inl) (Set.range Sum.inr) ∧
      Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) ∪ Set.range Sum.inr = Set.univ ∧
      (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 ∧
      (Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 ∧
      Odd 3 ∧
      ¬ HasCompleteDegreeExtension (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have hcard : 2 ≤ Fintype.card (Fin 3 ⊕ Fin 3) := by decide
  have heven : Even (Fintype.card (Fin 3 ⊕ Fin 3)) := ⟨3, by decide⟩
  have hconn : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := ⟨fun u v ↦ by
    rcases u with a | a <;> rcases v with b | b
    exacts [(SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (.inl a) (.inr 0))).trans (SimpleGraph.Adj.reachable (by simp)),
      SimpleGraph.Adj.reachable (by simp), SimpleGraph.Adj.reachable (by simp),
      (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (.inr a) (.inl 0))).trans (SimpleGraph.Adj.reachable (by simp))]⟩
  have hXY := IsBipartiteWith.completeBipartiteGraph (Fin 3) (Fin 3)
  have huniv : Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) ∪ Set.range Sum.inr = Set.univ := by
    ext x; cases x <;> simp
  have hncX : (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]; decide
  have hncY : (Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]; decide
  have hno : ¬ HasCompleteDegreeExtension (completeBipartiteGraph (Fin 3) (Fin 3)) := by
    rw [hasCompleteDegreeExtension_of_isBipartiteWith_iff hcard heven hXY huniv, hncX]
    rintro (⟨k, hk⟩ | ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, hna⟩) <;> [omega; exact hna (by simp)]
  exact ⟨hcard, heven, hconn, hXY, huniv, hncX, hncY, ⟨1, rfl⟩, hno⟩

/-! ### Corollary 3.7(i): Minimum chromatic sum under Hall's condition in the complement -/

/-- Corollary 3.7(i): under Hall's condition for non-adjacent neighbors on a balanced bipartite
graph, `extMinChromaticSum G = 3 * Fintype.card V / 2`. -/
theorem extMinChromaticSum_of_hall_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Set V}
    (hcard : 2 ≤ Fintype.card V) (hXY : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Set.univ) (hbal : X.ncard = Y.ncard)
    (hhall : ∀ S ⊆ X, S.ncard ≤ (nonAdjNeighborSet G Y S).ncard) :
    extMinChromaticSum G = 3 * Fintype.card V / 2 := by
  classical
  have hsum := ncard_add_ncard_of_bipartite hXY.disjoint huniv
  have heven : Even (Fintype.card V) := ⟨X.ncard, by omega⟩
  obtain ⟨M₀, hM₀⟩ := exists_perfectMatching_between_of_hall hXY huniv hbal hhall
  let M : (Gᶜ).Subgraph := M₀.map (SimpleGraph.Hom.ofLE between_le)
  have hM : M.IsPerfectMatching :=
    ⟨hM₀.1.map_ofLE between_le, fun v ↦ by simpa [M, Subgraph.map_verts] using hM₀.2 v⟩
  let H : SimpleGraph V := G ⊔ M.spanningCoe
  have hH : IsCompleteDegreeExtension G H :=
    isCompleteDegreeExtension_iff.mpr ⟨hcard, heven, M, hM, rfl⟩
  have hHas : HasCompleteDegreeExtension G :=
    hasCompleteDegreeExtension_iff.mpr ⟨hcard, heven, M, hM⟩
  have hH_bip : H.IsBipartiteWith X Y := ⟨hXY.disjoint, fun _ _ hadj ↦ hadj.elim
    (fun hG ↦ hXY.mem_of_adj hG) fun ⟨_, _, hux, rfl, rfl⟩ ↦ (between_adj.mp (M₀.adj_sub hux)).2⟩
  have hH_chi : H.chromaticNumber.toNat = 2 := by
    simp [le_antisymm (chromaticNumber_le_two_iff_isBipartite.mpr hH_bip.isBipartite)
      hH.two_le_chromaticNumber]
  let c₂ : H.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun v ↦ if v ∈ X then 0 else 1) fun {u v} hadj hEq ↦ by
      rcases hH_bip.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · have hvX := hXY.disjoint.notMem_of_mem_right hvY; simp [huX, hvX] at hEq
      · have huX := hXY.disjoint.notMem_of_mem_right huY; simp [huX, hvX] at hEq
  let c : H.Coloring (Fin H.chromaticNumber.toNat) := castColoring hH_chi.symm c₂
  have hc_sum : coloringSum c = 3 * Fintype.card V / 2 := by
    rw [coloringSum_castColoring, coloringSum_def]
    have hval : ∀ v : V, ((c₂ v).val + 1) = if v ∈ X then 1 else 2 := fun v ↦ by
      change ((if v ∈ X then (0 : Fin 2) else 1).val + 1) = if v ∈ X then 1 else 2
      split_ifs <;> simp
    simp_rw [hval]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
      card_filter_mem_eq_ncard X, card_filter_notMem_eq_ncard hXY.disjoint huniv, mul_comm]; omega
  refine le_antisymm ?_ (three_mul_card_div_two_le_extMinChromaticSum hHas)
  exact (extMinChromaticSum_le hH).trans ((minChromaticSum_le_of_coloring c).trans_eq hc_sum)

/-! ### Private involution-matching and finite-graph witness helpers -/

private def perfectMatchingOfInvolution {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hinv : ∀ v, f (f v) = v) (hadj : ∀ v, G.Adj v (f v)) : G.Subgraph where
  verts := Set.univ
  Adj v w := f v = w
  adj_sub h := h ▸ hadj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ Eq.symm (by rw [← h, hinv])⟩

private theorem isPerfectMatching_of_involution {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hinv : ∀ v, f (f v) = v) (hadj : ∀ v, G.Adj v (f v)) :
    (perfectMatchingOfInvolution G f hinv hadj).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]; exact fun v ↦ ⟨f v, rfl, fun _ hw ↦ Eq.symm hw⟩

private theorem hasExt_of_inv {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (heven : Even n)
    (f : Fin n → Fin n) (hinv : ∀ v, f (f v) = v) (hadj : ∀ v, (Gᶜ).Adj v (f v)) :
    HasCompleteDegreeExtension G :=
  hasCompleteDegreeExtension_iff.mpr ⟨by simpa using hn, by simpa using heven,
    perfectMatchingOfInvolution _ f hinv hadj, isPerfectMatching_of_involution _ f hinv hadj⟩

private def matchingOnSetOfInvolution {V : Type*} (G : SimpleGraph V) (S : Set V) (f : V → V)
    (hmem : ∀ v ∈ S, f v ∈ S) (hinv : ∀ v ∈ S, f (f v) = v) (hadj : ∀ v ∈ S, G.Adj v (f v)) :
    G.Subgraph where
  verts := S
  Adj v w := v ∈ S ∧ f v = w
  adj_sub h := h.2 ▸ hadj _ h.1
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2 ▸ hmem _ h.1, Eq.symm (by rw [← h.2, hinv _ h.1])⟩⟩

private theorem isMatching_matchingOnSetOfInvolution {V : Type*} (G : SimpleGraph V) (S : Set V)
    (f : V → V) (hmem : ∀ v ∈ S, f v ∈ S) (hinv : ∀ v ∈ S, f (f v) = v)
    (hadj : ∀ v ∈ S, G.Adj v (f v)) :
    (matchingOnSetOfInvolution G S f hmem hinv hadj).IsMatching :=
  fun _ hv ↦ ⟨f _, ⟨hv, rfl⟩, fun _ hw ↦ Eq.symm hw.2⟩

/-! ### Corollary 3.7(ii) (prefix `cor3_12_ii_*`): Sharp lower bound -/

/-- True lower bound replacing Corollary 3.7(ii): under Hall's condition for non-adjacent
neighbors on a connected balanced bipartite graph of even order `≥ 6`,
`5 * Fintype.card V / 2 - 3 ≤ extMaxChromaticSum G`. -/
theorem cor3_12_ii_lower_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Set V}
    (hcard : 6 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hconn : G.Connected) (hXY : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Set.univ) (hbal : X.ncard = Y.ncard)
    (hhall : ∀ S ⊆ X, S.ncard ≤ (nonAdjNeighborSet G Y S).ncard) :
    5 * Fintype.card V / 2 - 3 ≤ extMaxChromaticSum G := by
  classical
  have hsum := ncard_add_ncard_of_bipartite hXY.disjoint huniv
  have hX_ge : 3 ≤ X.ncard := by omega
  obtain ⟨M₀, hM₀⟩ := exists_perfectMatching_between_of_hall hXY huniv hbal hhall
  have hB : ((Gᶜ).between X Y).IsBipartiteWith X Y := between_isBipartiteWith hXY.disjoint
  let g : V → V := fun v ↦ (hM₀.1 (hM₀.2 v)).choose
  have hg_adj : ∀ v, M₀.Adj v (g v) := fun v ↦ (hM₀.1 (hM₀.2 v)).choose_spec.1
  have hg_inv : ∀ v, g (g v) = v := fun v ↦
    (hM₀.1 (hM₀.2 (g v))).unique (hg_adj (g v)) (hg_adj v).symm
  have hg_inj : Function.Injective g := fun a b hab ↦ by simpa [hg_inv] using congrArg g hab
  obtain ⟨x₁, hx₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : X.ncard ≠ 0)
  obtain ⟨x₂, hx₂, hx₂₁⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < X.ncard) x₁
  have hx₁₂ : x₁ ≠ x₂ := hx₂₁.symm
  let y₁ : V := g x₁; let y₂ : V := g x₂
  have hy₁Y : y₁ ∈ Y := hB.mem_of_mem_adj hx₁ (M₀.adj_sub (hg_adj x₁))
  have hy₂Y : y₂ ∈ Y := hB.mem_of_mem_adj hx₂ (M₀.adj_sub (hg_adj x₂))
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hx₁₂ (hg_inj h)
  have hna_x₁y₁ : ¬ G.Adj x₁ y₁ := (between_adj.mp (M₀.adj_sub (hg_adj x₁))).1.2
  obtain ⟨hcX, hcY⟩ := isClique_compl_of_isBipartiteWith hXY
  have hx₁x₂_compl : (Gᶜ).Adj x₁ x₂ := hcX hx₁ hx₂ hx₁₂
  have hy₁y₂_compl : (Gᶜ).Adj y₁ y₂ := hcY hy₁Y hy₂Y hy₁₂
  have hx₁y₁ := hXY.disjoint.ne_of_mem hx₁ hy₁Y
  have hx₁y₂ := hXY.disjoint.ne_of_mem hx₁ hy₂Y
  have hx₂y₁ := hXY.disjoint.ne_of_mem hx₂ hy₁Y
  have hx₂y₂ := hXY.disjoint.ne_of_mem hx₂ hy₂Y
  let f : V → V := fun v ↦ if v = x₁ then x₂ else if v = x₂ then x₁
    else if v = y₁ then y₂ else if v = y₂ then y₁ else g v
  have hfx1 : f x₁ = x₂ := by simp [f]
  have hfx2 : f x₂ = x₁ := by simp [f, hx₁₂.symm]
  have hfy1 : f y₁ = y₂ := by simp [f, hx₁y₁.symm, hx₂y₁.symm]
  have hfy2 : f y₂ = y₁ := by simp [f, hx₁y₂.symm, hx₂y₂.symm, hy₁₂.symm]
  have hf_other : ∀ v, v ≠ x₁ → v ≠ x₂ → v ≠ y₁ → v ≠ y₂ → f v = g v :=
    fun v h1 h2 h3 h4 ↦ by simp [f, h1, h2, h3, h4]
  have hf_inv : ∀ v, f (f v) = v := fun v ↦ by
    by_cases h1 : v = x₁; · rw [h1, hfx1, hfx2]
    by_cases h2 : v = x₂; · rw [h2, hfx2, hfx1]
    by_cases h3 : v = y₁; · rw [h3, hfy1, hfy2]
    by_cases h4 : v = y₂; · rw [h4, hfy2, hfy1]
    rw [hf_other v h1 h2 h3 h4, hf_other (g v)
      (fun h ↦ h3 (by change v = g x₁; rw [← h, hg_inv]))
      (fun h ↦ h4 (by change v = g x₂; rw [← h, hg_inv]))
      (fun h ↦ h1 (hg_inj h)) (fun h ↦ h2 (hg_inj h)), hg_inv]
  have hf_adj : ∀ v, (Gᶜ).Adj v (f v) := fun v ↦ by
    by_cases h1 : v = x₁; · rw [h1, hfx1]; exact hx₁x₂_compl
    by_cases h2 : v = x₂; · rw [h2, hfx2]; exact hx₁x₂_compl.symm
    by_cases h3 : v = y₁; · rw [h3, hfy1]; exact hy₁y₂_compl
    by_cases h4 : v = y₂; · rw [h4, hfy2]; exact hy₁y₂_compl.symm
    rw [hf_other v h1 h2 h3 h4]; exact (between_adj.mp (M₀.adj_sub (hg_adj v))).1
  let M := perfectMatchingOfInvolution (Gᶜ) f hf_inv hf_adj
  have hM := isPerfectMatching_of_involution (Gᶜ) f hf_inv hf_adj
  let H : SimpleGraph V := G ⊔ M.spanningCoe
  have hH : IsCompleteDegreeExtension G H :=
    isCompleteDegreeExtension_iff.mpr ⟨by omega, heven, M, hM, rfl⟩
  let c3f : V → Fin 3 := fun v ↦ if v = x₁ ∨ v = y₁ then 0 else if v ∈ X then 1 else 2
  have hc3_x1 : c3f x₁ = 0 := by simp [c3f]
  have hc3_y1 : c3f y₁ = 0 := by simp [c3f]
  have hc3_x2 : c3f x₂ = 1 := by simp [c3f, hx₁₂.symm, hx₂y₁, hx₂]
  have hc3_y2 : c3f y₂ = 2 := by
    simp [c3f, hx₁y₂.symm, hy₁₂.symm, hXY.disjoint.notMem_of_mem_right hy₂Y]
  let c₃ : H.Coloring (Fin 3) := SimpleGraph.Coloring.mk c3f fun {u v} hadj hEq ↦ by
    have hcol_ne : ∀ {a b : V}, a ∈ X → b ∈ Y → ¬ (a = x₁ ∧ b = y₁) → c3f a ≠ c3f b := by
      intro a b haX hbY hnot
      have ha_ny1 := hXY.disjoint.ne_of_mem haX hy₁Y
      have hb_nx1 := (hXY.disjoint.ne_of_mem hx₁ hbY).symm
      have hb_nX := hXY.disjoint.notMem_of_mem_right hbY
      by_cases ha1 : a = x₁ <;> by_cases hb1 : b = y₁
      · exact (hnot ⟨ha1, hb1⟩).elim
      · simp [c3f, ha1, hb1, hb_nx1, hb_nX]
      · simp [c3f, ha1, ha_ny1, haX, hb1]
      · simp [c3f, ha1, ha_ny1, haX, hb1, hb_nx1, hb_nX]
    rcases hadj with hG | hM_adj
    · rcases hXY.mem_of_adj hG with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · exact hcol_ne huX hvY (fun ⟨h1, h2⟩ ↦ hna_x₁y₁ (h1 ▸ h2 ▸ hG)) hEq
      · exact (hcol_ne hvX huY (fun ⟨h1, h2⟩ ↦ hna_x₁y₁ (h1 ▸ h2 ▸ hG.symm))) hEq.symm
    · change f u = v at hM_adj; subst hM_adj
      by_cases h1 : u = x₁; · rw [h1, hfx1, hc3_x1, hc3_x2] at hEq; exact absurd hEq (by decide)
      by_cases h2 : u = x₂; · rw [h2, hfx2, hc3_x2, hc3_x1] at hEq; exact absurd hEq (by decide)
      by_cases h3 : u = y₁; · rw [h3, hfy1, hc3_y1, hc3_y2] at hEq; exact absurd hEq (by decide)
      by_cases h4 : u = y₂; · rw [h4, hfy2, hc3_y2, hc3_y1] at hEq; exact absurd hEq (by decide)
      rw [hf_other u h1 h2 h3 h4] at hEq
      rcases (between_adj.mp (M₀.adj_sub (hg_adj u))).2 with ⟨huX, hguY⟩ | ⟨huY, hguX⟩
      · exact hcol_ne huX hguY (fun ⟨ha1, _⟩ ↦ h1 ha1) hEq
      · exact (hcol_ne hguX huY
          (fun ⟨ha1, _⟩ ↦ h3 (by change u = g x₁; rw [← ha1, hg_inv]))) hEq.symm
  have hH_chi : H.chromaticNumber.toNat = 3 := by
    have hle : H.chromaticNumber ≤ 3 := c₃.colorable.chromaticNumber_le
    have hnot2 : ¬ H.chromaticNumber ≤ 2 := fun hle2 ↦ by
      obtain ⟨c₂⟩ := chromaticNumber_le_iff_colorable.mp hle2
      exact c₂.valid (Or.inr hfx1) ((coloring_two_eq_iff_mem_of_isBipartiteWith hconn hXY
        (c₂.comap (SimpleGraph.Hom.ofLE hH.le)) x₁ x₂).mpr ⟨fun _ ↦ hx₂, fun _ ↦ hx₁⟩)
    have hge : 3 ≤ H.chromaticNumber :=
      le_of_not_gt fun hlt ↦ hnot2 (Order.le_of_lt_add_one hlt)
    simp [le_antisymm hle hge]
  let c : H.Coloring (Fin H.chromaticNumber.toNat) := castColoring hH_chi.symm c₃
  have hc_sum : coloringSum c = 5 * Fintype.card V / 2 - 3 := by
    rw [coloringSum_castColoring, coloringSum_def]
    have hpt : ∀ v : V,
        (((c₃ v).val + 1) + (if v = x₁ then 1 else 0) + (if v = y₁ then 2 else 0)) =
          if v ∈ X then 2 else 3 := fun v ↦ by
      change (c3f v).val + 1 + (if v = x₁ then 1 else 0) + (if v = y₁ then 2 else 0) =
        if v ∈ X then 2 else 3
      by_cases hv1 : v = x₁; · simp [hv1, hc3_x1, hx₁, hx₁y₁]
      by_cases hv2 : v = y₁
      · have hy₁nX := hXY.disjoint.notMem_of_mem_right hy₁Y
        simp [hv2, hc3_y1, hy₁nX, hx₁y₁.symm]
      by_cases hvX : v ∈ X <;> simp [c3f, hv1, hv2, hvX]
    have hsum_eq := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ ↦ hpt v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
    have hRHS : (∑ v : V, if v ∈ X then 2 else 3) = 2 * X.ncard + 3 * Y.ncard := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        card_filter_mem_eq_ncard X, card_filter_notMem_eq_ncard hXY.disjoint huniv,
        mul_comm X.ncard 2, mul_comm Y.ncard 3]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_eq
    rw [hRHS] at hsum_eq; omega
  calc 5 * Fintype.card V / 2 - 3 = coloringSum c := hc_sum.symm
    _ ≤ maxChromaticSum H := le_maxChromaticSum_of_coloring c
    _ ≤ extMaxChromaticSum G := le_extMaxChromaticSum hH

/-! ### Theorem 3.6 (prefix `thm3_10_*`): Maximum bi-distinct non-adjacent pairs and refutation
of all 4 cases -/

/-- Maximum number of bi-distinct non-adjacent vertex pairs between `X` and `Y` in `G`, defined
as the maximum edge cardinality of a matching in `(Gᶜ).between X Y`. -/
noncomputable def maxBiDistinctNonAdj {V : Type*} (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  sSup {k : ℕ | ∃ M : ((Gᶜ).between X Y).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

theorem maxBiDistinctNonAdj_def {V : Type*} (G : SimpleGraph V) (X Y : Set V) :
    maxBiDistinctNonAdj G X Y =
      sSup {k : ℕ | ∃ M : ((Gᶜ).between X Y).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
  delta maxBiDistinctNonAdj; rfl

theorem maxBiDistinctNonAdj_le {V : Type*} {G : SimpleGraph V} {X Y : Set V} {k : ℕ}
    (h : ∀ M : ((Gᶜ).between X Y).Subgraph, M.IsMatching → M.edgeSet.ncard ≤ k) :
    maxBiDistinctNonAdj G X Y ≤ k := by
  rw [maxBiDistinctNonAdj_def]
  refine csSup_le ⟨0, ⊥, fun _ hv ↦ by simp at hv, by simp⟩ ?_
  rintro m ⟨M, hM, rfl⟩; exact h M hM

theorem le_maxBiDistinctNonAdj {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {M : ((Gᶜ).between X Y).Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ maxBiDistinctNonAdj G X Y := by
  have := Fintype.ofFinite V
  rw [maxBiDistinctNonAdj_def]
  refine le_csSup ⟨Fintype.card (Sym2 V), ?_⟩ ⟨M, hM, rfl⟩
  rintro k ⟨M', _, rfl⟩
  calc M'.edgeSet.ncard ≤ (Set.univ : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card (Sym2 V) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Literal Theorem 3.6 formula for Case 1(i) (`Even n`, `Even m`, `Even ell`). -/
def thm3_10_formula_1_i (n m ell : ℕ) : ℕ :=
  3 * (n - ell) / 2 + 7 * (m - ell) / 2 + 3 * ell

/-- Literal Theorem 3.6 formula for Case 1(ii) (`Even n`, `Even m`, `Odd ell`). -/
def thm3_10_formula_1_ii (n m ell : ℕ) : ℕ :=
  (n - ell) / 2 + 2 * ((n - ell + 1) / 2) + 7 * (m - ell + 1) / 2 + 3 * ell

/-- Literal Theorem 3.6 formula for Case 2(i) (`Odd n`, `Odd m`, `Even ell`). -/
def thm3_10_formula_2_i (n m ell : ℕ) : ℕ :=
  (n - ell) / 2 + 2 * ((n - ell + 1) / 2) + 7 * (m - ell + 1) / 2 + 3 * ell

/-- Literal Theorem 3.6 formula for Case 2(ii) (`Odd n`, `Odd m`, `Odd ell`). -/
def thm3_10_formula_2_ii (n m ell : ℕ) : ℕ :=
  3 * (n - ell) / 2 + 7 * (m - ell) / 2 + 3 * ell

theorem thm3_10_formula_1_i_def (n m ell : ℕ) :
    thm3_10_formula_1_i n m ell = 3 * (n - ell) / 2 + 7 * (m - ell) / 2 + 3 * ell := by
  delta thm3_10_formula_1_i; rfl

theorem thm3_10_formula_1_ii_def (n m ell : ℕ) :
    thm3_10_formula_1_ii n m ell =
      (n - ell) / 2 + 2 * ((n - ell + 1) / 2) + 7 * (m - ell + 1) / 2 + 3 * ell := by
  delta thm3_10_formula_1_ii; rfl

theorem thm3_10_formula_2_i_def (n m ell : ℕ) :
    thm3_10_formula_2_i n m ell =
      (n - ell) / 2 + 2 * ((n - ell + 1) / 2) + 7 * (m - ell + 1) / 2 + 3 * ell := by
  delta thm3_10_formula_2_i; rfl

theorem thm3_10_formula_2_ii_def (n m ell : ℕ) :
    thm3_10_formula_2_ii n m ell = 3 * (n - ell) / 2 + 7 * (m - ell) / 2 + 3 * ell := by
  delta thm3_10_formula_2_ii; rfl

/-! ### Private ULift transport and finite-graph witness helpers -/

private def uliftGraphIso {V : Type} (G : SimpleGraph V) :
    (G.comap ULift.down : SimpleGraph (ULift V)) ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private theorem connected_comap_ulift {V : Type} {G : SimpleGraph V} (h : G.Connected) :
    (G.comap ULift.down : SimpleGraph (ULift V)).Connected :=
  { preconnected := fun ⟨u⟩ ⟨v⟩ ↦
      ⟨(h.preconnected u v).some.map { toFun := ULift.up, map_rel' := id }⟩
    nonempty := ⟨ULift.up h.nonempty.some⟩ }

private theorem isBipartiteWith_comap_ulift {V : Type} {G : SimpleGraph V} {X Y : Set V}
    (h : G.IsBipartiteWith X Y) :
    (G.comap ULift.down : SimpleGraph (ULift V)).IsBipartiteWith
      (ULift.down ⁻¹' X) (ULift.down ⁻¹' Y) where
  disjoint := h.disjoint.preimage ULift.down
  mem_of_adj _ _ hadj := h.mem_of_adj hadj

private theorem ncard_preimage_ulift {V : Type} (S : Set V) :
    (ULift.down ⁻¹' S : Set (ULift V)).ncard = S.ncard := by
  have heq : (ULift.down ⁻¹' S : Set (ULift V)) = ULift.up '' S := by ext ⟨x⟩; simp
  rw [heq]; exact Set.ncard_image_of_injective S ULift.up_injective

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := fun e₁ e₂ heq ↦ by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
  exact heq.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hf h1, hf h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hf h1, hf h2⟩)

private theorem edgeSet_ncard_map_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (M : G₁.Subgraph) : (M.map e.toHom).edgeSet.ncard = M.edgeSet.ncard := by
  have himg : (M.map e.toHom).edgeSet = Sym2.map e '' M.edgeSet := by
    ext z; induction z using Sym2.ind with | _ a b =>
    simp only [Subgraph.mem_edgeSet, Subgraph.map_adj, Set.mem_image, Sym2.exists]
    refine ⟨by rintro ⟨x, y, hxy, rfl, rfl⟩; exact ⟨x, y, hxy, rfl⟩, fun ⟨x, y, hxy, heq⟩ ↦ ?_⟩
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, y, hxy, rfl, rfl⟩
    · exact ⟨y, x, hxy.symm, rfl, rfl⟩
  rw [himg]; exact Set.ncard_image_of_injective _ (sym2_map_injective e.injective)

private theorem maxBiDistinctNonAdj_comap_ulift {V : Type} (G : SimpleGraph V) (X Y : Set V) :
    maxBiDistinctNonAdj (G.comap ULift.down : SimpleGraph (ULift V))
      (ULift.down ⁻¹' X) (ULift.down ⁻¹' Y) = maxBiDistinctNonAdj G X Y := by
  let G' : SimpleGraph (ULift V) := G.comap ULift.down
  let ec : ((G'ᶜ).between (ULift.down ⁻¹' X) (ULift.down ⁻¹' Y)) ≃g ((Gᶜ).between X Y) :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := by
        intro ⟨a⟩ ⟨b⟩
        simp only [between_adj, compl_adj, Equiv.ulift_apply, Set.mem_preimage,
          SimpleGraph.comap_adj, ne_eq, G']
        exact ⟨fun ⟨⟨hne, hna⟩, hxy⟩ ↦ ⟨⟨fun h ↦ hne (congrArg ULift.down h), hna⟩, hxy⟩,
          fun ⟨⟨hne, hna⟩, hxy⟩ ↦ ⟨⟨fun h ↦ hne (congrArg ULift.up h), hna⟩, hxy⟩⟩ }
  rw [maxBiDistinctNonAdj_def, maxBiDistinctNonAdj_def]
  congr 1; ext k; simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M.map ec.toHom, (Subgraph.Iso.isMatching_map ec).mpr hM, edgeSet_ncard_map_iso ec M⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M.map ec.symm.toHom, (Subgraph.Iso.isMatching_map ec.symm).mpr hM,
      edgeSet_ncard_map_iso ec.symm M⟩

private theorem hall_comap_ulift {V : Type} {G : SimpleGraph V} {X Y : Set V}
    (hhall : ∀ S ⊆ X, S.ncard ≤ (nonAdjNeighborSet G Y S).ncard) :
    ∀ S' ⊆ (ULift.down ⁻¹' X : Set (ULift V)),
      S'.ncard ≤ (nonAdjNeighborSet (G.comap ULift.down) (ULift.down ⁻¹' Y) S').ncard := by
  intro S' hS'; let S : Set V := ULift.down '' S'
  have hSX : S ⊆ X := by rintro x ⟨⟨y⟩, hy, rfl⟩; exact hS' hy
  have himg : ULift.down '' nonAdjNeighborSet (G.comap ULift.down) (ULift.down ⁻¹' Y) S' =
      nonAdjNeighborSet G Y S := by
    ext y; simp only [Set.mem_image, mem_nonAdjNeighborSet, Set.mem_preimage,
      SimpleGraph.comap_adj, S]
    exact ⟨by rintro ⟨⟨z⟩, ⟨⟨v⟩, hvS, hzY, hna⟩, rfl⟩; exact ⟨v, ⟨⟨v⟩, hvS, rfl⟩, hzY, hna⟩,
      by rintro ⟨v, ⟨⟨u⟩, huS, rfl⟩, hyY, hna⟩; exact ⟨⟨y⟩, ⟨⟨u⟩, huS, hyY, hna⟩, rfl⟩⟩
  calc S'.ncard = S.ncard := (Set.ncard_image_of_injective S' ULift.down_injective).symm
    _ ≤ (nonAdjNeighborSet G Y S).ncard := hhall S hSX
    _ = (nonAdjNeighborSet (G.comap ULift.down) (ULift.down ⁻¹' Y) S').ncard := by
      rw [← himg]; exact Set.ncard_image_of_injective _ ULift.down_injective

private def bipMinus (k n : ℕ) (bad : Sym2 (Fin k) → Bool) : SimpleGraph (Fin k) where
  Adj u v := ((u.val < n ∧ n ≤ v.val) ∨ (n ≤ u.val ∧ v.val < n)) ∧ !bad s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩),
    by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance (k n : ℕ) (bad : Sym2 (Fin k) → Bool) : DecidableRel (bipMinus k n bad).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((u.val < n ∧ n ≤ v.val) ∨ (n ≤ u.val ∧ v.val < n)) ∧ !bad s(u, v)))

private theorem bipMinus_isBipartiteWith (k n : ℕ) (bad : Sym2 (Fin k) → Bool) :
    (bipMinus k n bad).IsBipartiteWith {v : Fin k | v.val < n} {v : Fin k | n ≤ v.val} ∧
      ({v : Fin k | v.val < n} : Set (Fin k)) ∪ {v : Fin k | n ≤ v.val} = Set.univ :=
  ⟨⟨Set.disjoint_left.mpr fun _ hx hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy; omega,
      fun _ _ hadj ↦ hadj.1⟩,
    by ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega⟩

private theorem pathGraph_bipartite (k : ℕ) :
    (pathGraph k).IsBipartiteWith {v : Fin k | v.val % 2 = 0} {v : Fin k | v.val % 2 = 1} ∧
      ({v : Fin k | v.val % 2 = 0} : Set (Fin k)) ∪ {v : Fin k | v.val % 2 = 1} = Set.univ :=
  ⟨⟨Set.disjoint_left.mpr fun _ hx hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy; omega,
      fun u v hadj ↦ by rw [pathGraph_adj] at hadj; simp only [Set.mem_ofPred_eq]; omega⟩,
    by ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega⟩

private theorem connected_of_ball2 {k : ℕ} (G : SimpleGraph (Fin k)) (v₀ : Fin k)
    (h : ∀ v : Fin k, v = v₀ ∨ G.Adj v₀ v ∨ ∃ w, G.Adj v₀ w ∧ G.Adj w v) : G.Connected :=
  { preconnected := fun u v ↦ by
      have hr : ∀ x : Fin k, G.Reachable v₀ x := fun x ↦ by
        rcases h x with rfl | h1 | ⟨w, h1, h2⟩
        exacts [SimpleGraph.Reachable.refl _, h1.reachable, h1.reachable.trans h2.reachable]
      exact (hr u).symm.trans (hr v)
    nonempty := ⟨v₀⟩ }

private theorem maxBiDistinctNonAdj_eq_of_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    {X Y : Set (Fin n)} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hsub : ∀ u v : Fin n, ((Gᶜ).between X Y).Adj u v → s(u, v) ∈ E)
    (hmem : ∀ v ∈ S, f v ∈ S) (hinv : ∀ v ∈ S, f (f v) = v)
    (hadj : ∀ v ∈ S, ((Gᶜ).between X Y).Adj v (f v))
    (hE : ∀ u v : Fin n, (u ∈ S ∧ f u = v) ↔ s(u, v) ∈ E) :
    maxBiDistinctNonAdj G X Y = E.card := by
  refine le_antisymm ?_ ?_
  · refine maxBiDistinctNonAdj_le fun M _ ↦ ?_
    have hsubM : M.edgeSet ⊆ (E : Set (Sym2 (Fin n))) := fun e he ↦ by
      induction e using Sym2.ind with | _ u v => exact hsub u v (M.adj_sub he)
    exact (Set.ncard_le_ncard hsubM (Set.toFinite _)).trans_eq (Set.ncard_coe_finset E)
  · let Mbi := matchingOnSetOfInvolution ((Gᶜ).between X Y) (S : Set (Fin n)) f hmem hinv hadj
    have hMbi := isMatching_matchingOnSetOfInvolution ((Gᶜ).between X Y) (S : Set (Fin n)) f
      hmem hinv hadj
    have hMbi_edge : Mbi.edgeSet = (E : Set (Sym2 (Fin n))) := by
      ext e; induction e using Sym2.ind with | _ u v => exact hE u v
    have hle := le_maxBiDistinctNonAdj hMbi
    rw [hMbi_edge, Set.ncard_coe_finset] at hle; exact hle

private theorem extChromaticSum_bounds_of_involution_col3 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (heven : Even n) (f : Fin n → Fin n)
    (hinv : ∀ v, f (f v) = v) (hadj : ∀ v, (Gᶜ).Adj v (f v))
    (col : Fin n → Fin 3) (hcolG : ∀ u v, G.Adj u v → col u ≠ col v)
    (hcolf : ∀ u, col u ≠ col (f u)) (a b d : Fin n)
    (hab : G.Adj a b ∨ f a = b) (hbc : G.Adj b d ∨ f b = d) (hac : G.Adj a d ∨ f a = d) :
    extMinChromaticSum G ≤ ∑ v : Fin n, ((col v).val + 1) ∧
      ∑ v : Fin n, ((col v).val + 1) ≤ extMaxChromaticSum G := by
  let M : (Gᶜ).Subgraph := perfectMatchingOfInvolution _ f hinv hadj
  have hM : M.IsPerfectMatching := isPerfectMatching_of_involution _ f hinv hadj
  let H : SimpleGraph (Fin n) := G ⊔ M.spanningCoe
  have hH : IsCompleteDegreeExtension G H :=
    isCompleteDegreeExtension_iff.mpr ⟨by simpa using hn, by simpa using heven, M, hM, rfl⟩
  let c₃ : H.Coloring (Fin 3) := SimpleGraph.Coloring.mk col fun {u v} h hEq ↦
    h.elim (fun hG ↦ hcolG u v hG hEq) (fun hM' ↦ hcolf u (by rwa [show f u = v from hM']))
  have hH_chi : H.chromaticNumber.toNat = 3 := by
    have hle : H.chromaticNumber ≤ 3 := c₃.colorable.chromaticNumber_le
    have hnot2 : ¬ H.chromaticNumber ≤ 2 := fun hle2 ↦ by
      obtain ⟨c₂⟩ := chromaticNumber_le_iff_colorable.mp hle2
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases hfin2 (c₂ a) with ha | ha <;> rcases hfin2 (c₂ b) with hb | hb <;>
        rcases hfin2 (c₂ d) with hd | hd <;>
        solve | exact c₂.valid hab (ha.trans hb.symm) | exact c₂.valid hbc (hb.trans hd.symm) |
          exact c₂.valid hac (ha.trans hd.symm)
    have hge : 3 ≤ H.chromaticNumber :=
      le_of_not_gt fun hlt ↦ hnot2 (Order.le_of_lt_add_one hlt)
    simp [le_antisymm hle hge]
  let c : H.Coloring (Fin H.chromaticNumber.toNat) := castColoring hH_chi.symm c₃
  have hsum : coloringSum c = ∑ v : Fin n, ((col v).val + 1) := by
    rw [coloringSum_castColoring, coloringSum_def]; rfl
  exact ⟨(extMinChromaticSum_le hH).trans ((minChromaticSum_le_of_coloring c).trans_eq hsum),
    (hsum.symm.le.trans (le_maxChromaticSum_of_coloring c)).trans (le_extMaxChromaticSum hH)⟩

private theorem thm3_10_lift_ne.{u} {k : ℕ} {G : SimpleGraph (Fin k)} {X Y : Set (Fin k)}
    {n m ell : ℕ} (Pn Pm Pell : ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ)
    (hk : 2 ≤ k) (heven : Even k) (hconn : G.Connected) (hXY : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Set.univ) (hn : X.ncard = n) (hm : Y.ncard = m) (hmn : m ≤ n)
    (hHas : HasCompleteDegreeExtension G) (hell : maxBiDistinctNonAdj G X Y = ell)
    (hPn : Pn n) (hPm : Pm m) (hPell : Pell ell) (hne : extMinChromaticSum G ≠ F n m ell) :
    ¬ (∀ {V : Type u} [Fintype V] (G' : SimpleGraph V) (X' Y' : Set V) (n' m' ell' : ℕ),
      2 ≤ Fintype.card V → Even (Fintype.card V) → G'.Connected →
      G'.IsBipartiteWith X' Y' → X' ∪ Y' = Set.univ → X'.ncard = n' → Y'.ncard = m' →
      m' ≤ n' → HasCompleteDegreeExtension G' → maxBiDistinctNonAdj G' X' Y' = ell' →
      Pn n' → Pm m' → Pell ell' → extMinChromaticSum G' = F n' m' ell') := by
  intro h
  have hfor := h (G.comap ULift.down) (ULift.down ⁻¹' X) (ULift.down ⁻¹' Y) n m ell
    (by simpa [Fintype.card_ulift] using hk) (by simpa [Fintype.card_ulift] using heven)
    (connected_comap_ulift hconn) (isBipartiteWith_comap_ulift hXY)
    (by rw [← Set.preimage_union, huniv]; rfl) (by rw [ncard_preimage_ulift, hn])
    (by rw [ncard_preimage_ulift, hm]) hmn
    ((hasCompleteDegreeExtension_congr (uliftGraphIso G)).mpr hHas)
    (by rw [maxBiDistinctNonAdj_comap_ulift, hell]) hPn hPm hPell
  rw [extMinChromaticSum_congr (uliftGraphIso G)] at hfor; exact hne hfor

/-! ### Witness 1: `K_{4,2} - {(0,5), (1,4)}` refuting Theorem 3.6 Case 1(i) -/

private abbrev k42Minus2 : SimpleGraph (Fin 6) :=
  bipMinus 6 4 fun e ↦ decide (e = s(0, 5) ∨ e = s(1, 4))

private theorem sum_ite_one_two_fin6 (A₀ : Finset (Fin 6)) :
    (∑ v : Fin 6, (if v ∈ A₀ then 1 else 2)) = 12 - A₀.card := by
  have h1 : (Finset.univ.filter (· ∈ A₀)).card = A₀.card := by congr 1; ext v; simp
  have h2 : (Finset.univ.filter (· ∉ A₀)).card + A₀.card = 6 := by
    rw [show Finset.univ.filter (· ∉ A₀) = Finset.univ \ A₀ by ext v; simp]
    simpa using Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) A₀
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, h1]
  omega

private theorem k42Minus2_extMin_ge_ten : 10 ≤ extMinChromaticSum k42Minus2 := by
  have hHas := hasExt_of_inv (G := k42Minus2) (by decide) ⟨3, by decide⟩
    ![5, 4, 3, 2, 1, 0] (by decide) (by decide)
  obtain ⟨H, hH, hmin⟩ := exists_ext_eq_extMinChromaticSum hHas; rw [← hmin]
  obtain ⟨_, _, M, hM, rfl⟩ := isCompleteDegreeExtension_iff.mp hH
  obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (k42Minus2 ⊔ M.spanningCoe); rw [← hc]
  let A₀ : Finset (Fin 6) := Finset.univ.filter fun v ↦ (c v).val = 0
  have hA₀_indep : ∀ {u v : Fin 6}, u ∈ A₀ → v ∈ A₀ → ¬ (k42Minus2 ⊔ M.spanningCoe).Adj u v :=
    fun hu hv hadj ↦ by
      simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact c.valid hadj (Fin.ext (hu.trans hv.symm))
  have hA₀_le : A₀.card ≤ 3 := by
    have h2 := two_mul_card_le_of_isPerfectMatching
      ((Subgraph.IsPerfectMatching.toSubgraph_iff (G' := k42Minus2 ⊔ M.spanningCoe)
        le_sup_right).mpr hM) (S := A₀) fun _ hu _ hv _ hadj ↦ hA₀_indep hu hv hadj
    rw [Fintype.card_fin] at h2; omega
  by_cases hle2 : A₀.card ≤ 2
  · have hterm : ∀ v : Fin 6, (if v ∈ A₀ then 1 else 2) ≤ (c v).val + 1 := fun v ↦ by
      by_cases hv : v ∈ A₀; · simp [hv]
      have hv' : (c v).val ≠ 0 := by simpa [A₀] using hv
      simp only [hv, ↓reduceIte]; omega
    rw [coloringSum_def]
    calc 10 ≤ 12 - A₀.card := by omega
      _ = ∑ v : Fin 6, (if v ∈ A₀ then 1 else 2) := (sum_ite_one_two_fin6 A₀).symm
      _ ≤ ∑ v : Fin 6, ((c v).val + 1) := Finset.sum_le_sum fun v _ ↦ hterm v
  · have hA₀_eq : A₀.card = 3 := by omega
    have hA₀_sub : A₀ ⊆ {0, 1, 2, 3} := by
      rcases Finset.card_eq_three.mp hA₀_eq with ⟨a, b, d, hab, had, hbd, hEq⟩
      have hlt4 : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → ¬ k42Minus2.Adj x y →
          ¬ k42Minus2.Adj x z → ¬ k42Minus2.Adj y z →
          ({x, y, z} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by decide
      have hsub := hlt4 a b d hab had hbd
        (fun h ↦ hA₀_indep (by simp [hEq]) (by simp [hEq]) (Or.inl h))
        (fun h ↦ hA₀_indep (by simp [hEq]) (by simp [hEq]) (Or.inl h))
        (fun h ↦ hA₀_indep (by simp [hEq]) (by simp [hEq]) (Or.inl h))
      rwa [← hEq] at hsub
    have h4nA₀ : (4 : Fin 6) ∉ A₀ := fun h ↦ by have := hA₀_sub h; simp at this
    have h5nA₀ : (5 : Fin 6) ∉ A₀ := fun h ↦ by have := hA₀_sub h; simp at this
    have hn45 : ¬ M.Adj 4 5 := fun h45 ↦ by
      have hd := Finset.card_sdiff_add_card_inter ({0, 1, 2, 3} : Finset (Fin 6)) A₀
      rw [Finset.inter_eq_right.mpr hA₀_sub, hA₀_eq] at hd
      have h4c : ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 := by decide
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A₀.card)
      obtain ⟨wx, hwx, _⟩ := hM.1 (hM.2 x); obtain ⟨wy, hwy, _⟩ := hM.1 (hM.2 y)
      have p_mem : ∀ {u w : Fin 6}, u ∈ A₀ → M.Adj u w →
          w ∈ ({0, 1, 2, 3} : Finset (Fin 6)) \ A₀ := fun {u w} hu huw ↦ by
        refine Finset.mem_sdiff.mpr ⟨?_, fun hwA ↦ hA₀_indep hu hwA (Or.inr huw)⟩
        have hw4 : w.val ≠ 4 := fun h ↦ h5nA₀ ((hM.1.eq_of_adj_right
          ((Fin.ext h : w = 4) ▸ huw) h45.symm) ▸ hu)
        have hw5 : w.val ≠ 5 := fun h ↦ h4nA₀ ((hM.1.eq_of_adj_right
          ((Fin.ext h : w = 5) ▸ huw) h45) ▸ hu)
        have := w.isLt; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      exact hxy (hM.1.eq_of_adj_right hwx
        ((Finset.card_le_one.mp (by omega) _ (p_mem hx hwx) _ (p_mem hy hwy)) ▸ hwy))
    obtain ⟨w₄, hw₄, _⟩ := hM.1 (hM.2 4); obtain ⟨w₅, hw₅, _⟩ := hM.1 (hM.2 5)
    obtain ⟨w₂, hw₂, _⟩ := hM.1 (hM.2 2)
    have hM41 : M.Adj 4 1 :=
      ((by decide : ∀ w : Fin 6, (k42Minus2ᶜ).Adj 4 w → w = 1 ∨ w = 5) w₄
        (M.adj_sub hw₄)).elim (fun h ↦ h ▸ hw₄) (fun h ↦ (hn45 (h ▸ hw₄)).elim)
    have hM50 : M.Adj 5 0 :=
      ((by decide : ∀ w : Fin 6, (k42Minus2ᶜ).Adj 5 w → w = 0 ∨ w = 4) w₅
        (M.adj_sub hw₅)).elim (fun h ↦ h ▸ hw₅) (fun h ↦ (hn45 (h ▸ hw₅).symm).elim)
    have hM23 : M.Adj 2 3 := by
      rcases (by decide : ∀ w : Fin 6, (k42Minus2ᶜ).Adj 2 w → w = 0 ∨ w = 1 ∨ w = 3)
          w₂ (M.adj_sub hw₂) with rfl | rfl | rfl
      exacts [False.elim ((by decide : (2 : Fin 6) ≠ 5) (hM.1.eq_of_adj_right hw₂ hM50)),
        False.elim ((by decide : (2 : Fin 6) ≠ 4) (hM.1.eq_of_adj_right hw₂ hM41)), hw₂]
    have h23 : (2 : Fin 6) ∈ A₀ ∨ (3 : Fin 6) ∈ A₀ := by
      by_contra hnone; push Not at hnone
      have h01 : A₀ ⊆ {0, 1} := fun v hv ↦ by
        have hv4 := hA₀_sub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
        rcases hv4 with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl, (hnone.1 hv).elim, (hnone.2 hv).elim]
      have := (Finset.card_le_card h01).trans (by decide : ({0, 1} : Finset (Fin 6)).card ≤ 2)
      omega
    have ⟨w, hw_mem, hw4_adj⟩ : ∃ w : Fin 6, w ∉ A₀ ∧ (k42Minus2 ⊔ M.spanningCoe).Adj w 4 :=
      h23.elim
        (fun h2 ↦ ⟨3, fun h3 ↦ hA₀_indep h2 h3 (Or.inr hM23), Or.inl (by decide)⟩)
        (fun h3 ↦ ⟨2, fun h2 ↦ hA₀_indep h2 h3 (Or.inr hM23), Or.inl (by decide)⟩)
    have hz : ∃ z : Fin 6, z ∉ A₀ ∧ 2 ≤ (c z).val := by
      by_cases hw1 : (c w).val = 1
      · have h40 : (c 4).val ≠ 0 := by simpa [A₀] using h4nA₀
        have h41 : (c 4).val ≠ 1 := fun h ↦ c.valid hw4_adj (Fin.ext (hw1.trans h.symm))
        exact ⟨4, h4nA₀, by omega⟩
      · have hw0 : (c w).val ≠ 0 := (by simpa [A₀] using hw_mem); exact ⟨w, hw_mem, by omega⟩
    rcases hz with ⟨z, hz_nA₀, hz2⟩
    have hterm : ∀ v : Fin 6,
        (if v ∈ A₀ then 1 else 2) + (if v = z then 1 else 0) ≤ (c v).val + 1 := fun v ↦ by
      by_cases hv0 : v ∈ A₀ <;> by_cases hvz : v = z
      exacts [(hz_nA₀ (hvz ▸ hv0)).elim, by simp [hv0, hvz],
        by subst hvz; simp only [hv0, ↓reduceIte]; omega,
        by have hv' : (c v).val ≠ 0 := by simpa [A₀] using hv0
           simp only [hv0, hvz, ↓reduceIte]; omega]
    rw [coloringSum_def]; refine le_trans ?_ (Finset.sum_le_sum fun v _ ↦ hterm v)
    rw [Finset.sum_add_distrib, sum_ite_one_two_fin6 A₀]; simp; omega

/-- Refutation of Theorem 3.6 Case 1(i) under all standing and local hypotheses. -/
theorem thm3_10_case1_i_refuted :
    ¬ (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (X Y : Set V) (n m ell : ℕ),
      2 ≤ Fintype.card V → Even (Fintype.card V) → G.Connected →
      G.IsBipartiteWith X Y → X ∪ Y = Set.univ → X.ncard = n → Y.ncard = m →
      m ≤ n → HasCompleteDegreeExtension G → maxBiDistinctNonAdj G X Y = ell →
      Even n → Even m → Even ell →
      extMinChromaticSum G = thm3_10_formula_1_i n m ell) := by
  obtain ⟨hXY, huniv⟩ := bipMinus_isBipartiteWith 6 4 fun e ↦ decide (e = s(0, 5) ∨ e = s(1, 4))
  have hHas := hasExt_of_inv (G := k42Minus2) (by decide) ⟨3, by decide⟩
    ![5, 4, 3, 2, 1, 0] (by decide) (by decide)
  have hell : maxBiDistinctNonAdj k42Minus2 {v | v.val < 4} {v | 4 ≤ v.val} = 2 := by
    rw [maxBiDistinctNonAdj_eq_of_fin {s(0, 5), s(1, 4)} {0, 1, 4, 5} ![5, 4, 2, 3, 1, 0]
      (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
  exact thm3_10_lift_ne Even Even Even thm3_10_formula_1_i
    (by decide) ⟨3, by decide⟩ (connected_of_ball2 k42Minus2 2 (by decide)) hXY huniv
    (by rw [← card_filter_mem_eq_ncard]; decide) (by rw [← card_filter_mem_eq_ncard]; decide)
    (by omega) hHas hell ⟨2, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩
    (by rw [thm3_10_formula_1_i_def]; have hge := k42Minus2_extMin_ge_ten; omega)

/-! ### Witness 2: `pathGraph 4` refuting Theorem 3.6 Case 1(ii) -/

/-- Refutation of Theorem 3.6 Case 1(ii) under all standing and local hypotheses. -/
theorem thm3_10_case1_ii_refuted :
    ¬ (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (X Y : Set V) (n m ell : ℕ),
      2 ≤ Fintype.card V → Even (Fintype.card V) → G.Connected →
      G.IsBipartiteWith X Y → X ∪ Y = Set.univ → X.ncard = n → Y.ncard = m →
      m ≤ n → HasCompleteDegreeExtension G → maxBiDistinctNonAdj G X Y = ell →
      Even n → Even m → Odd ell →
      extMinChromaticSum G = thm3_10_formula_1_ii n m ell) := by
  obtain ⟨hXY, huniv⟩ := pathGraph_bipartite 4
  let f : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hHas := hasExt_of_inv (G := pathGraph 4) (by decide) ⟨2, by decide⟩
    f (by decide) (by decide)
  have hell : maxBiDistinctNonAdj (pathGraph 4) {v | v.val % 2 = 0} {v | v.val % 2 = 1} = 1 := by
    rw [maxBiDistinctNonAdj_eq_of_fin {s(0, 3)} {0, 3} ![3, 1, 2, 0]
      (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
  have hle7 : extMinChromaticSum (pathGraph 4) ≤ 7 :=
    (extChromaticSum_bounds_of_involution_col3 (G := pathGraph 4)
      (by decide) ⟨2, by decide⟩ f (by decide) (by decide) ![0, 1, 2, 0]
      (by decide) (by decide) 0 1 2
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr rfl)).1.trans (by decide)
  exact thm3_10_lift_ne Even Even Odd thm3_10_formula_1_ii
    (by decide) ⟨2, by decide⟩ (connected_pathGraph.mpr (by decide)) hXY huniv
    (by rw [← card_filter_mem_eq_ncard]; decide) (by rw [← card_filter_mem_eq_ncard]; decide)
    (by omega) hHas hell ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨0, rfl⟩
    (by rw [thm3_10_formula_1_ii_def]; omega)

/-! ### Witness 3: `K_{3,3} - {(0,3), (1,4)}` refuting Theorem 3.6 Case 2(i) -/

private abbrev k33Minus2 : SimpleGraph (Fin 6) :=
  bipMinus 6 3 fun e ↦ decide (e = s(0, 3) ∨ e = s(1, 4))

/-- Refutation of Theorem 3.6 Case 2(i) under all standing and local hypotheses. -/
theorem thm3_10_case2_i_refuted :
    ¬ (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (X Y : Set V) (n m ell : ℕ),
      2 ≤ Fintype.card V → Even (Fintype.card V) → G.Connected →
      G.IsBipartiteWith X Y → X ∪ Y = Set.univ → X.ncard = n → Y.ncard = m →
      m ≤ n → HasCompleteDegreeExtension G → maxBiDistinctNonAdj G X Y = ell →
      Odd n → Odd m → Even ell →
      extMinChromaticSum G = thm3_10_formula_2_i n m ell) := by
  obtain ⟨hXY, huniv⟩ := bipMinus_isBipartiteWith 6 3 fun e ↦ decide (e = s(0, 3) ∨ e = s(1, 4))
  let f : Fin 6 → Fin 6 := ![3, 2, 1, 0, 5, 4]
  have hHas := hasExt_of_inv (G := k33Minus2) (by decide) ⟨3, by decide⟩ f (by decide) (by decide)
  have hell : maxBiDistinctNonAdj k33Minus2 {v | v.val < 3} {v | 3 ≤ v.val} = 2 := by
    rw [maxBiDistinctNonAdj_eq_of_fin {s(0, 3), s(1, 4)} {0, 1, 3, 4} ![3, 4, 2, 0, 1, 5]
      (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
  have hle12 : extMinChromaticSum k33Minus2 ≤ 12 :=
    (extChromaticSum_bounds_of_involution_col3 (G := k33Minus2)
      (by decide) ⟨3, by decide⟩ f (by decide) (by decide) ![0, 2, 0, 1, 2, 1]
      (by decide) (by decide) 2 4 5
      (Or.inl (by decide)) (Or.inr rfl) (Or.inl (by decide))).1.trans (by decide)
  exact thm3_10_lift_ne Odd Odd Even thm3_10_formula_2_i
    (by decide) ⟨3, by decide⟩ (connected_of_ball2 k33Minus2 2 (by decide)) hXY huniv
    (by rw [← card_filter_mem_eq_ncard]; decide) (by rw [← card_filter_mem_eq_ncard]; decide)
    (by omega) hHas hell ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩
    (by rw [thm3_10_formula_2_i_def]; omega)

/-! ### Witness 4: `K_{5,3} - {(0,5)}` refuting Theorem 3.6 Case 2(ii) -/

private abbrev k53Minus1 : SimpleGraph (Fin 8) := bipMinus 8 5 fun e ↦ decide (e = s(0, 5))

private theorem sum_univ_fin8 (f : Fin 8 → ℕ) :
    (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  omega

private theorem sum_perm_234 (f : Fin 8 → ℕ) {a b d : Fin 8}
    (ha : a ∈ ({2, 3, 4} : Finset (Fin 8))) (hb : b ∈ ({2, 3, 4} : Finset (Fin 8)))
    (hd : d ∈ ({2, 3, 4} : Finset (Fin 8))) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    f a + f b + f d = f 2 + f 3 + f 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl had | exact absurd rfl hbd | omega

private theorem nat_sum_eight_ge_seventeen
    {x y u₁ u₂ v₁ v₂ z w : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂)
    (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (hxy : x ≠ y) (hu₁₂ : u₁ ≠ u₂) (hux₁ : u₁ ≠ x) (huy₁ : u₁ ≠ y)
    (hux₂ : u₂ ≠ x) (huy₂ : u₂ ≠ y) (hv₁₂ : v₁ ≠ v₂) (hvx₁ : v₁ ≠ x)
    (hvy₁ : v₁ ≠ y) (hvx₂ : v₂ ≠ x) (hvy₂ : v₂ ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hwz : w ≠ z) (hwu₁ : w ≠ u₁) (hwu₂ : w ≠ u₂) :
    17 ≤ x + y + u₁ + u₂ + v₁ + v₂ + z + w := by
  have hlt : ∀ {a b : ℕ}, a < b → 1 ≤ a → a ≠ u₁ → a ≠ u₂ → b ≠ u₁ → b ≠ u₂ →
      a ≠ v₁ → a ≠ v₂ → b ≠ v₁ → b ≠ v₂ → z ≠ a → z ≠ b →
      17 ≤ a + b + u₁ + u₂ + v₁ + v₂ + z + w := by
    intro a b hab ha ha1 ha2 hb1 hb2 ha3 ha4 hb3 hb4 hza hzb
    by_cases ha_1 : a = 1
    · by_cases hb_2 : b = 2 <;> omega
    · by_cases ha_2 : a = 2
      · by_cases hb_3 : b = 3
        · omega
        · by_cases hw_1 : w = 1 <;> omega
      · by_cases hw_1 : w = 1
        · omega
        · by_cases hw_2 : w = 2 <;> omega
  rcases lt_trichotomy x y with h | rfl | h
  · exact hlt h hx hux₁.symm hux₂.symm huy₁.symm huy₂.symm hvx₁.symm hvx₂.symm
      hvy₁.symm hvy₂.symm hzx hzy
  · exact (hxy rfl).elim
  · have := hlt h hy huy₁.symm huy₂.symm hux₁.symm hux₂.symm hvy₁.symm hvy₂.symm
      hvx₁.symm hvx₂.symm hzy hzx
    omega

private theorem k53Minus1_extMin_ge_seventeen : 17 ≤ extMinChromaticSum k53Minus1 := by
  have hHas := hasExt_of_inv (G := k53Minus1) (by decide) ⟨4, by decide⟩
    ![5, 2, 1, 4, 3, 0, 7, 6] (by decide) (by decide)
  obtain ⟨H, hH, hmin⟩ := exists_ext_eq_extMinChromaticSum hHas; rw [← hmin]
  obtain ⟨_, _, M, hM, rfl⟩ := isCompleteDegreeExtension_iff.mp hH
  obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (k53Minus1 ⊔ M.spanningCoe); rw [← hc]
  obtain ⟨w₆, hw₆, _⟩ := hM.1 (hM.2 6); obtain ⟨w₇, hw₇, _⟩ := hM.1 (hM.2 7)
  have hM67 : M.Adj 6 7 := by
    rcases (by decide : ∀ w : Fin 8, (k53Minus1ᶜ).Adj 6 w → w = 5 ∨ w = 7)
        w₆ (M.adj_sub hw₆) with rfl | rfl
    · rcases (by decide : ∀ w : Fin 8, (k53Minus1ᶜ).Adj 7 w → w = 5 ∨ w = 6)
          w₇ (M.adj_sub hw₇) with rfl | rfl
      exacts [False.elim ((by decide : (6 : Fin 8) ≠ 7) (hM.1.eq_of_adj_right hw₆ hw₇)),
        False.elim ((by decide : (5 : Fin 8) ≠ 7) (hM.1.eq_of_adj_left hw₆ hw₇.symm))]
    · exact hw₆
  obtain ⟨w₅, hw₅, _⟩ := hM.1 (hM.2 5)
  have hM50 : M.Adj 5 0 := by
    rcases (by decide : ∀ w : Fin 8, (k53Minus1ᶜ).Adj 5 w → w = 0 ∨ w = 6 ∨ w = 7)
        w₅ (M.adj_sub hw₅) with rfl | rfl | rfl
    exacts [hw₅, False.elim ((by decide : (5 : Fin 8) ≠ 7) (hM.1.eq_of_adj_right hw₅ hM67.symm)),
      False.elim ((by decide : (5 : Fin 8) ≠ 6) (hM.1.eq_of_adj_right hw₅ hM67))]
  obtain ⟨a, ha, _⟩ := hM.1 (hM.2 1)
  have ha_mem : a ∈ ({2, 3, 4} : Finset (Fin 8)) := by
    rcases (by decide : ∀ w : Fin 8, (k53Minus1ᶜ).Adj 1 w → w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4)
        a (M.adj_sub ha) with rfl | rfl | rfl | rfl
    · exact False.elim ((by decide : (1 : Fin 8) ≠ 5) (hM.1.eq_of_adj_right ha hM50))
    all_goals decide
  let b : Fin 8 := if a = 2 then 3 else 2
  have hb_mem : b ∈ ({2, 3, 4} : Finset (Fin 8)) := by dsimp [b]; split_ifs <;> decide
  have hba : b ≠ a := by
    dsimp [b]; split_ifs with h <;> [exact h ▸ (by decide : (3 : Fin 8) ≠ 2); exact Ne.symm h]
  obtain ⟨d, hd, _⟩ := hM.1 (hM.2 b)
  have hd_mem : d ∈ ({2, 3, 4} : Finset (Fin 8)) := by
    have hd04 := (by decide : ∀ u ∈ ({2, 3, 4} : Finset (Fin 8)), ∀ w : Fin 8,
      (k53Minus1ᶜ).Adj u w → w ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))) b hb_mem d (M.adj_sub hd)
    have hd0 : d ≠ 0 := fun h ↦ (fun h5 : b = 5 ↦ by rw [h5] at hb_mem; simp at hb_mem)
      (hM.1.eq_of_adj_right (h ▸ hd) hM50)
    have hd1 : d ≠ 1 := fun h ↦ hba (hM.1.eq_of_adj_right (h ▸ hd) ha.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd04 ⊢
    rcases hd04 with rfl | rfl | h
    exacts [(hd0 rfl).elim, (hd1 rfl).elim, h]
  have h167 : ∀ u ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
      k53Minus1.Adj u 6 ∧ k53Minus1.Adj u 7 := by decide
  have h514 : ∀ u ∈ ({1, 2, 3, 4} : Finset (Fin 8)), k53Minus1.Adj 5 u := by decide
  let H' := k53Minus1 ⊔ M.spanningCoe
  have vc : ∀ {x y : Fin 8}, H'.Adj x y → (c x).val + 1 ≠ (c y).val + 1 := fun hadj h ↦
    c.valid hadj (Fin.ext (by omega))
  have ha14 := Finset.mem_insert_of_mem (b := 1) ha_mem
  have ha04 := Finset.mem_insert_of_mem (b := 0) ha14
  have hb04 := Finset.mem_insert_of_mem (b := 0) (Finset.mem_insert_of_mem (b := 1) hb_mem)
  have hd04 := Finset.mem_insert_of_mem (b := 0) (Finset.mem_insert_of_mem (b := 1) hd_mem)
  have hbd_sum := nat_sum_eight_ge_seventeen
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    (vc (Or.inr hM67)) (vc (Or.inr ha))
    (vc (Or.inl (h167 1 (by decide)).1)) (vc (Or.inl (h167 1 (by decide)).2))
    (vc (Or.inl (h167 a ha04).1)) (vc (Or.inl (h167 a ha04).2)) (vc (Or.inr hd))
    (vc (Or.inl (h167 b hb04).1)) (vc (Or.inl (h167 b hb04).2))
    (vc (Or.inl (h167 d hd04).1)) (vc (Or.inl (h167 d hd04).2))
    (vc (Or.inl (h167 0 (by decide)).1)) (vc (Or.inl (h167 0 (by decide)).2))
    (vc (Or.inr hM50)) (vc (Or.inl (h514 1 (by decide)))) (vc (Or.inl (h514 a ha14)))
  have had : a ≠ d := fun h ↦
    (fun h1 : b = 1 ↦ by rw [h1] at hb_mem; simp at hb_mem) (hM.1.eq_of_adj_right hd (h ▸ ha))
  have h234 := sum_perm_234 (fun v ↦ (c v).val + 1) ha_mem hb_mem hd_mem hba.symm had
    (M.adj_sub hd).ne
  rw [coloringSum_def, sum_univ_fin8]; omega

/-- Refutation of Theorem 3.6 Case 2(ii) under all standing and local hypotheses. -/
theorem thm3_10_case2_ii_refuted :
    ¬ (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (X Y : Set V) (n m ell : ℕ),
      2 ≤ Fintype.card V → Even (Fintype.card V) → G.Connected →
      G.IsBipartiteWith X Y → X ∪ Y = Set.univ → X.ncard = n → Y.ncard = m →
      m ≤ n → HasCompleteDegreeExtension G → maxBiDistinctNonAdj G X Y = ell →
      Odd n → Odd m → Odd ell →
      extMinChromaticSum G = thm3_10_formula_2_ii n m ell) := by
  obtain ⟨hXY, huniv⟩ := bipMinus_isBipartiteWith 8 5 fun e ↦ decide (e = s(0, 5))
  have hHas := hasExt_of_inv (G := k53Minus1) (by decide) ⟨4, by decide⟩
    ![5, 2, 1, 4, 3, 0, 7, 6] (by decide) (by decide)
  have hell : maxBiDistinctNonAdj k53Minus1 {v | v.val < 5} {v | 5 ≤ v.val} = 1 := by
    rw [maxBiDistinctNonAdj_eq_of_fin {s(0, 5)} {0, 5} ![5, 1, 2, 3, 4, 0, 6, 7]
      (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
  exact thm3_10_lift_ne Odd Odd Odd thm3_10_formula_2_ii
    (by decide) ⟨4, by decide⟩ (connected_of_ball2 k53Minus1 1 (by decide)) hXY huniv
    (by rw [← card_filter_mem_eq_ncard]; decide) (by rw [← card_filter_mem_eq_ncard]; decide)
    (by omega) hHas hell ⟨2, rfl⟩ ⟨1, rfl⟩ ⟨0, rfl⟩
    (by rw [thm3_10_formula_2_ii_def]; have hge := k53Minus1_extMin_ge_seventeen; omega)

/-! ### Standing non-vacuity for Theorem 3.6 and refutation of Corollary 3.7(ii) on `P_6` -/

/-- `pathGraph 6` satisfies all standing, balanced-bipartite, Hall complement, and
complete-degree-extension hypotheses of Theorem 3.6 and Corollary 3.7. -/
theorem thm3_10_standing_nonvacuity :
    ∃ (X Y : Set (Fin 6)),
      2 ≤ Fintype.card (Fin 6) ∧ Even (Fintype.card (Fin 6)) ∧ (pathGraph 6).Connected ∧
      (pathGraph 6).IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ Y.ncard ≤ X.ncard ∧
      X.ncard = 3 ∧ Y.ncard = 3 ∧ Odd X.ncard ∧ Odd Y.ncard ∧
      HasCompleteDegreeExtension (pathGraph 6) ∧ maxBiDistinctNonAdj (pathGraph 6) X Y = 3 := by
  let X : Set (Fin 6) := {v : Fin 6 | v.val % 2 = 0}
  let Y : Set (Fin 6) := {v : Fin 6 | v.val % 2 = 1}
  obtain ⟨hXY, huniv⟩ := pathGraph_bipartite 6
  have hncX : X.ncard = 3 := by rw [← card_filter_mem_eq_ncard X]; decide
  have hncY : Y.ncard = 3 := by rw [← card_filter_mem_eq_ncard Y]; decide
  let f : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
  have hHas := hasExt_of_inv (G := pathGraph 6) (by decide) ⟨3, by decide⟩
    f (by decide) (by decide)
  have hell : maxBiDistinctNonAdj (pathGraph 6) X Y = 3 := by
    refine le_antisymm ?_ ?_
    · refine maxBiDistinctNonAdj_le fun M hM ↦ ?_
      have hsub_all : ∀ u v : Fin 6, (((pathGraph 6)ᶜ).between X Y).Adj u v →
          s(u, v) ∈ ({s(0, 3), s(0, 5), s(2, 5), s(4, 1)} : Finset (Sym2 (Fin 6))) := by decide
      have hall : M.edgeSet ⊆ ({s(0, 3), s(0, 5), s(2, 5), s(4, 1)} : Set (Sym2 (Fin 6))) :=
        fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
          simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] using hsub_all u v (M.adj_sub he)
      classical
      by_cases h03 : s((0 : Fin 6), 3) ∈ M.edgeSet
      · have hsub : M.edgeSet ⊆ (({s(0, 3), s(2, 5), s(4, 1)} : Finset (Sym2 (Fin 6))) : Set _) :=
          fun e he ↦ by
            rcases hall he with rfl | rfl | rfl | rfl
            exacts [by simp, False.elim ((by decide : (5 : Fin 6) ≠ 3)
              (hM.eq_of_adj_left (Subgraph.mem_edgeSet.mp he) (Subgraph.mem_edgeSet.mp h03))),
              by simp, by simp]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
          (by rw [Set.ncard_coe_finset]; decide)
      · have hsub : M.edgeSet ⊆ (({s(0, 5), s(2, 5), s(4, 1)} : Finset (Sym2 (Fin 6))) : Set _) :=
          fun e he ↦ by
            rcases hall he with rfl | rfl | rfl | rfl
            exacts [(h03 he).elim, by simp, by simp, by simp]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
          (by rw [Set.ncard_coe_finset]; decide)
    · let Mbi := perfectMatchingOfInvolution (((pathGraph 6)ᶜ).between X Y) f
        (by decide) (by decide)
      have hMbi := isPerfectMatching_of_involution (((pathGraph 6)ᶜ).between X Y) f
        (by decide) (by decide)
      have hMbi_edge : Mbi.edgeSet = ({s(0, 3), s(2, 5), s(4, 1)} : Finset (Sym2 (Fin 6))) := by
        ext e; induction e using Sym2.ind with | _ u v =>
        exact (by decide : ∀ u v : Fin 6,
          f u = v ↔ s(u, v) ∈ ({s(0, 3), s(2, 5), s(4, 1)} : Finset (Sym2 (Fin 6)))) u v
      have hle := le_maxBiDistinctNonAdj hMbi.1
      rw [hMbi_edge, Set.ncard_coe_finset] at hle; exact hle.trans_eq' (by decide)
  exact ⟨X, Y, by decide, ⟨3, by decide⟩, connected_pathGraph.mpr (by decide), hXY, huniv,
    by omega, hncX, hncY, hncX ▸ ⟨1, rfl⟩, hncY ▸ ⟨1, rfl⟩, hHas, hell⟩

/-- Refutation of Corollary 3.7(ii) under all standing and local hypotheses using
`pathGraph 6`. -/
theorem cor3_12_ii_refuted :
    ¬ (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (X Y : Set V),
      2 ≤ Fintype.card V → Even (Fintype.card V) → G.Connected →
      G.IsBipartiteWith X Y → X ∪ Y = Set.univ → X.ncard = Y.ncard →
      (∀ S ⊆ X, S.ncard ≤ (nonAdjNeighborSet G Y S).ncard) →
      extMaxChromaticSum G = 5 * Fintype.card V / 2 - 3) := by
  intro h
  let X : Set (Fin 6) := {v : Fin 6 | v.val % 2 = 0}
  let Y : Set (Fin 6) := {v : Fin 6 | v.val % 2 = 1}
  obtain ⟨hXY, huniv⟩ := pathGraph_bipartite 6
  have hncX : X.ncard = 3 := by rw [← card_filter_mem_eq_ncard X]; decide
  have hncY : Y.ncard = 3 := by rw [← card_filter_mem_eq_ncard Y]; decide
  have hhall : ∀ S ⊆ X, S.ncard ≤ (nonAdjNeighborSet (pathGraph 6) Y S).ncard := fun S hSX ↦ by
    let g : Fin 6 → Fin 6 := ![3, 0, 5, 0, 1, 0]
    have hginj : Set.InjOn g S := fun a ha b hb hab ↦ by
      have haX := hSX ha; have hbX := hSX hb; fin_cases a <;> fin_cases b <;> simp_all [X, g]
    have hgsub : g '' S ⊆ nonAdjNeighborSet (pathGraph 6) Y S := by
      rintro y ⟨x, hx, rfl⟩; have hxX := hSX hx; refine mem_nonAdjNeighborSet.mpr ⟨x, hx, ?_⟩
      simp only [X, Y, Set.mem_ofPred_eq, pathGraph_adj] at hxX ⊢
      fin_cases x <;> simp_all [g]
    calc S.ncard = (g '' S).ncard := hginj.ncard_image.symm
      _ ≤ (nonAdjNeighborSet (pathGraph 6) Y S).ncard :=
        Set.ncard_le_ncard hgsub (Set.toFinite _)
  have h14_le : 14 ≤ extMaxChromaticSum (pathGraph 6) := by
    have hb := (extChromaticSum_bounds_of_involution_col3 (G := pathGraph 6)
      (by decide) ⟨3, by decide⟩ ![4, 3, 5, 1, 0, 2] (by decide) (by decide) ![2, 1, 0, 2, 1, 2]
      (by decide) (by decide) 1 2 3 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr rfl)).2
    exact (by decide : 14 ≤ ∑ v : Fin 6, ((![2, 1, 0, 2, 1, 2] v : Fin 3).val + 1)).trans hb
  have hfor := h ((pathGraph 6).comap ULift.down) (ULift.down ⁻¹' X) (ULift.down ⁻¹' Y)
    (by simp [Fintype.card_ulift]) (by rw [Fintype.card_ulift]; exact ⟨3, by decide⟩)
    (connected_comap_ulift (connected_pathGraph.mpr (by decide)))
    (isBipartiteWith_comap_ulift hXY) (by rw [← Set.preimage_union, huniv]; rfl)
    (by rw [ncard_preimage_ulift, hncX, ncard_preimage_ulift, hncY]) (hall_comap_ulift hhall)
  rw [extMaxChromaticSum_congr (uliftGraphIso (pathGraph 6)), Fintype.card_ulift,
    Fintype.card_fin] at hfor
  omega

end

end Papers.arxiv_1602_03735
