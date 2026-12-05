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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Combinatorics.SimpleGraph.Tutte
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Degree Formulas and Existence Criteria for Degree-Extensions

This module proves the Section 2 results on degree-extensions of finite simple graphs under
standard Lean axioms: vertex-degree and maximum-degree formulas for complete and incomplete
degree-extensions, literal counterexamples to the unstratified degree bound on odd cycles
together with sharp even-order (Dirac) and odd-order (Tutte) existence theorems, spanning-path
and even-partition sufficient conditions, and uniqueness of the complete degree-extension of `P₄`.

## Main declarations

- `Papers.arxiv_1602_03735.degree_of_isCompleteDegreeExtension`,
  `Papers.arxiv_1602_03735.degree_of_isIncompleteDegreeExtension`,
  `Papers.arxiv_1602_03735.maxDegree_of_isIncompleteDegreeExtension`: degree relations for
  complete and incomplete degree-extensions.
- `Papers.arxiv_1602_03735.thm2_3_literal_counterexample_cycle5`,
  `Papers.arxiv_1602_03735.thm2_3_proof_subcase_counterexample_cycle5`: counterexamples on `C₅`
  to the unstratified statement and odd-order proof step of Theorem 2.2.
- `Papers.arxiv_1602_03735.exists_two_completeDegreeExtensions_of_two_mul_maxDegree_lt`,
  `Papers.arxiv_1602_03735.hasIncompleteDegreeExtension_of_odd_two_mul_maxDegree_lt`: sharp
  even-order and odd-order degree-extension existence theorems.
- `Papers.arxiv_1602_03735.hasCompleteDegreeExtension_of_spanningPath_compl`,
  `Papers.arxiv_1602_03735.hasCompleteDegreeExtension_of_even_partition_spanningPath`:
  spanning-path and even-partition existence criteria.
- `Papers.arxiv_1602_03735.pathGraph_four_unique_completeExtension`: uniqueness of `P^x_{4,c}`.

## Source correspondence

- `main.tex` (`arXiv:1602.03735v1`):
  - Corollary 2.1 (`main.tex:61-65`)
  - Theorem 2.2 (`main.tex:67-74`, Lean prefix `thm2_3_*`), which omits the even-order
    hypothesis for complete degree-extensions and claims `Δ(G - u) < (n - 1)/2` in Case (ii);
    both fail on `C₅` as formalized below
  - Theorem 2.3 (`main.tex:77-82`)
  - Corollary 2.4 (`main.tex:83-88`)
  - `P_4` complete degree-extension uniqueness (`main.tex:89`)
-/

namespace Papers.arxiv_1602_03735

open SimpleGraph Function

public section

/-! ### Degree formulas for degree-extensions -/

/-- Every vertex in a complete degree-extension has degree one greater than in the base graph. -/
theorem degree_of_isCompleteDegreeExtension {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : IsCompleteDegreeExtension G H) (v : V) :
    H.degree v = G.degree v + 1 := by
  classical
  rcases isCompleteDegreeExtension_iff.mp h with ⟨_, _, M, hM, rfl⟩
  have hdisj : Disjoint G M.spanningCoe := IsCompleteDegreeExtension.disjoint_matching M
  have hnf : (G ⊔ M.spanningCoe).neighborFinset v =
      (G.neighborFinset v).disjUnion (M.spanningCoe.neighborFinset v)
        (disjoint_neighborFinset_of_disjoint G M.spanningCoe v hdisj) :=
    neighborFinset_sup_of_disjoint v hdisj
  have hdegM : M.spanningCoe.degree v = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp hM v)
  have hcard := congrArg Finset.card hnf
  rw [Finset.card_disjUnion, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, hdegM] at hcard
  convert hcard using 1

private lemma disjoint_map_compl_induce {V : Type*} {G : SimpleGraph V} {u : V}
    (M : ((G.induce ({u}ᶜ : Set V))ᶜ).Subgraph) :
    Disjoint G (M.spanningCoe.map (Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V)))) := by
  rw [disjoint_iff]
  ext x y
  simp only [inf_adj, bot_adj, iff_false, not_and]
  intro hG hM
  rw [SimpleGraph.map_adj] at hM
  rcases hM with ⟨a, b, hab, rfl, rfl⟩
  exact (M.adj_sub hab).2 hG

/-- Explicit-witness degree formula for an incomplete degree-extension. -/
theorem degree_of_isIncompleteDegreeExtension_of_witness {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u : V} {M : ((G.induce ({u}ᶜ : Set V))ᶜ).Subgraph} (hM : M.IsPerfectMatching)
    (hH : H = G ⊔ M.spanningCoe.map (Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V)))) :
    H.degree u = G.degree u ∧ ∀ v : V, v ≠ u → H.degree v = G.degree v + 1 := by
  classical
  subst hH
  let f : ({u}ᶜ : Set V) ↪ V := Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V))
  let M' : SimpleGraph V := M.spanningCoe.map f
  have hdisj : Disjoint G M' := disjoint_map_compl_induce M
  have hdeg_split : ∀ w : V, (G ⊔ M').degree w = G.degree w + M'.degree w := by
    intro w
    have hnf := neighborFinset_sup_of_disjoint w hdisj
    have hc := congrArg Finset.card hnf
    rw [Finset.card_disjUnion, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at hc
    convert hc using 1
  refine ⟨?_, ?_⟩
  · have hM'u : M'.degree u = 0 := by
      rw [degree_eq_zero]
      intro y hy
      rw [SimpleGraph.map_adj] at hy
      rcases hy with ⟨a, _, _, ha, _⟩
      exact a.2 (Set.mem_singleton_iff.mpr (by simpa [f] using ha))
    have hu := hdeg_split u
    rw [hM'u, add_zero] at hu
    convert hu using 1
  · intro v hv
    have hv' : v ∈ ({u}ᶜ : Set V) := hv
    let vsub : ({u}ᶜ : Set V) := ⟨v, hv'⟩
    have hdegM : M.spanningCoe.degree vsub = 1 :=
      degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp hM vsub)
    have hM'v : M'.degree v = 1 := by
      change (M.spanningCoe.map f).degree (f vsub) = 1
      rw [degree_map_apply, hdegM]
    have hv_eq := hdeg_split v
    rw [hM'v] at hv_eq
    convert hv_eq using 1

/-- In an incomplete degree-extension, a witnessing maximum-degree vertex preserves its degree
while every other vertex gains degree `1`. -/
theorem degree_of_isIncompleteDegreeExtension {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : IsIncompleteDegreeExtension G H) :
    ∃ u : V, G.degree u = G.maxDegree ∧ H.degree u = G.degree u ∧
      ∀ v : V, v ≠ u → H.degree v = G.degree v + 1 := by
  rcases isIncompleteDegreeExtension_iff.mp h with ⟨_, _, u, hu, M, hM, hH⟩
  obtain ⟨hdu, hdv⟩ := degree_of_isIncompleteDegreeExtension_of_witness hM hH
  exact ⟨u, hu, hdu, hdv⟩

/-- The maximum degree of an incomplete degree-extension is either `G.maxDegree` or
`G.maxDegree + 1`. -/
theorem maxDegree_of_isIncompleteDegreeExtension {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : IsIncompleteDegreeExtension G H) :
    H.maxDegree = G.maxDegree ∨ H.maxDegree = G.maxDegree + 1 := by
  obtain ⟨u, hu, hdu, hdv⟩ := degree_of_isIncompleteDegreeExtension h
  have hle : H.maxDegree ≤ G.maxDegree + 1 := by
    refine maxDegree_le_of_forall_degree_le H (G.maxDegree + 1) fun v ↦ ?_
    by_cases hv : v = u
    · subst hv; rw [hdu, hu]; omega
    · rw [hdv v hv]
      exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
  have hge : G.maxDegree ≤ H.maxDegree := by
    rw [← hu, ← hdu]
    exact H.degree_le_maxDegree u
  omega

/-! ### Canonical matchings on even paths and cycles -/

private def evenFlip (k : ℕ) (a : Fin (2 * k)) : Fin (2 * k) :=
  ⟨2 * (a.val / 2) + (1 - a.val % 2), by omega⟩

private lemma evenFlip_invol (k : ℕ) (a : Fin (2 * k)) : evenFlip k (evenFlip k a) = a := by
  ext
  dsimp [evenFlip]
  omega

private lemma evenFlip_adj_pathGraph (k : ℕ) (a : Fin (2 * k)) :
    (pathGraph (2 * k)).Adj a (evenFlip k a) := by
  rw [pathGraph_adj]
  dsimp [evenFlip]
  omega

private def pathGraphMatching (k : ℕ) : (pathGraph (2 * k)).Subgraph where
  verts := Set.univ
  Adj a b := b = evenFlip k a
  adj_sub h := by subst h; exact evenFlip_adj_pathGraph k _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ by subst h; exact (evenFlip_invol k _).symm⟩

private lemma pathGraphMatching_isPerfectMatching (k : ℕ) :
    (pathGraphMatching k).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨evenFlip k v, rfl, fun _ h ↦ h⟩

private def pathGraphCongr {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n := by
  subst h; exact Iso.refl

private def cycleGraphCongr {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n := by
  subst h; exact Iso.refl

private lemma exists_isPerfectMatching_of_spanningPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} (heven : Even (Fintype.card V))
    (hpath : ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length + 1 = Fintype.card V) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rcases heven with ⟨k, hk⟩
  have hk' : Fintype.card V = 2 * k := by omega
  rcases hpath with ⟨u, v, p, hp, hlen⟩
  have hlen' : p.length + 1 = 2 * k := hlen.trans hk'
  let iso : pathGraph (2 * k) ≃g pathGraph (p.length + 1) := pathGraphCongr hlen'.symm
  let f : Copy (pathGraph (2 * k)) G := hp.pathGraphCopy.comp iso.toCopy
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hk']⟩
  let M : G.Subgraph := (pathGraphMatching k).map f.toHom
  refine ⟨M, (Subgraph.IsMatching.map f.toHom f.injective
    (pathGraphMatching_isPerfectMatching k).1), ?_⟩
  intro x
  obtain ⟨a, ha⟩ := hf_bij.surjective x
  exact ⟨a, Set.mem_univ a, ha⟩

private def oddFlip (k : ℕ) (hk : 2 ≤ k) (a : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if h0 : a.val = 0 then 2 * k - 1
    else if hlast : a.val = 2 * k - 1 then 0
    else 2 * ((a.val - 1) / 2) + 1 + (1 - (a.val - 1) % 2), by
    have ha := a.isLt
    split_ifs <;> omega⟩

private lemma oddFlip_invol (k : ℕ) (hk : 2 ≤ k) (a : Fin (2 * k)) :
    oddFlip k hk (oddFlip k hk a) = a := by
  have ha := a.isLt
  ext
  dsimp [oddFlip]
  split_ifs <;> omega

private lemma oddFlip_adj_cycleGraph (k : ℕ) (hk : 2 ≤ k) (a : Fin (2 * k)) :
    (cycleGraph (2 * k)).Adj a (oddFlip k hk a) := by
  have ha := a.isLt
  rw [cycleGraph_adj']
  dsimp [oddFlip]
  split_ifs with h0 hlast
  · left
    have hlt : a < ⟨2 * k - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    dsimp
    omega
  · right
    have hlt : ⟨0, by omega⟩ < a := Fin.lt_def.mpr (by dsimp; omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    dsimp
    omega
  · by_cases hmod : (a.val - 1) % 2 = 0
    · right
      have hle : a ≤ ⟨2 * ((a.val - 1) / 2) + 1 + (1 - (a.val - 1) % 2), by omega⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      rw [Fin.coe_sub_iff_le.mpr hle]
      dsimp
      omega
    · left
      have hle : ⟨2 * ((a.val - 1) / 2) + 1 + (1 - (a.val - 1) % 2), by omega⟩ ≤ a :=
        Fin.le_def.mpr (by dsimp; omega)
      rw [Fin.coe_sub_iff_le.mpr hle]
      dsimp
      omega

private lemma exists_two_perfectMatchings_cycleGraph (k : ℕ) (hk : 2 ≤ k) :
    ∃ M₁ M₂ : (cycleGraph (2 * k)).Subgraph,
      M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
        M₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ ¬ M₂.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let M₁ : (cycleGraph (2 * k)).Subgraph :=
    (pathGraphMatching k).map (Hom.ofLE pathGraph_le_cycleGraph)
  have hM₁_match : M₁.IsMatching :=
    (pathGraphMatching_isPerfectMatching k).1.map (Hom.ofLE _) injective_id
  have hM₁_span : M₁.IsSpanning := fun v ↦ ⟨v, Set.mem_univ v, rfl⟩
  have hM₁ : M₁.IsPerfectMatching := ⟨hM₁_match, hM₁_span⟩
  let M₂ : (cycleGraph (2 * k)).Subgraph :=
    { verts := Set.univ
      Adj := fun a b ↦ b = oddFlip k hk a
      adj_sub := fun h ↦ by subst h; exact oddFlip_adj_cycleGraph k hk _
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ by subst h; exact (oddFlip_invol k hk _).symm⟩ }
  have hM₂ : M₂.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    exact ⟨oddFlip k hk v, rfl, fun _ h ↦ h⟩
  have h01_1 : M₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl, rfl⟩
    ext
    simp [evenFlip]
  have h01_2 : ¬ M₂.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [oddFlip] at hv
    omega
  exact ⟨M₁, M₂, hM₁, hM₂, h01_1, h01_2⟩

/-! ### Theorem 2.2 (prefix `thm2_3_*`) literal disproof and sharp even/odd repairs -/

/-- `C₅` is connected of order `5 ≥ 2` with `2 * Δ(C₅) < 5`, yet admits no complete
degree-extension because `5` is odd. -/
theorem thm2_3_literal_counterexample_cycle5 :
    2 ≤ Fintype.card (Fin 5) ∧ (cycleGraph 5).Connected ∧
      2 * (cycleGraph 5).maxDegree < Fintype.card (Fin 5) ∧
        ¬ HasCompleteDegreeExtension (cycleGraph 5) := by
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le
  have hmax : (cycleGraph 5).maxDegree = 2 := hreg.maxDegree_eq
  refine ⟨by simp, hconn, by simp [hmax], fun h ↦ ?_⟩
  rcases hasCompleteDegreeExtension_iff.mp h with ⟨_, ⟨m, hm⟩, _⟩
  rw [Fintype.card_fin] at hm
  omega

/-- Deleting a vertex from `C₅` yields an induced subgraph violating `2 * Δ(C₅ - 0) < 4`. -/
theorem thm2_3_proof_subcase_counterexample_cycle5 :
    ¬ (2 * ((cycleGraph 5).induce ({0}ᶜ : Set (Fin 5))).maxDegree <
      Fintype.card ({0}ᶜ : Set (Fin 5))) := by
  classical
  let G5 := (cycleGraph 5).induce ({0}ᶜ : Set (Fin 5))
  have hcard : Fintype.card ({0}ᶜ : Set (Fin 5)) = 4 := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Set.toFinset_singleton,
      Finset.card_singleton, Fintype.card_fin]
  let v2 : ({0}ᶜ : Set (Fin 5)) := ⟨2, by decide⟩
  let v1 : ({0}ᶜ : Set (Fin 5)) := ⟨1, by decide⟩
  let v3 : ({0}ᶜ : Set (Fin 5)) := ⟨3, by decide⟩
  have h1 : v1 ∈ G5.neighborFinset v2 := by
    rw [mem_neighborFinset]
    change (cycleGraph 5).Adj 2 1
    decide
  have h3 : v3 ∈ G5.neighborFinset v2 := by
    rw [mem_neighborFinset]
    change (cycleGraph 5).Adj 2 3
    decide
  have h13 : v1 ≠ v3 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hdeg2 : 2 ≤ G5.degree v2 := by
    have hsub : ({v1, v3} : Finset ({0}ᶜ : Set (Fin 5))) ⊆ G5.neighborFinset v2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({v1, v3} : Finset ({0}ᶜ : Set (Fin 5))).card := (Finset.card_pair h13).symm
      _ ≤ (G5.neighborFinset v2).card := Finset.card_le_card hsub
      _ = G5.degree v2 := card_neighborFinset_eq_degree G5 v2
  have hle_max : 2 ≤ G5.maxDegree := hdeg2.trans (G5.degree_le_maxDegree v2)
  have hmax_eq : 2 ≤ ((cycleGraph 5).induce ({0}ᶜ : Set (Fin 5))).maxDegree := by
    convert hle_max
  omega

/-- Sharp even-order repair: any connected graph of even order `n ≥ 2` with `2 * Δ(G) < n` admits
at least two distinct complete degree-extensions. -/
theorem exists_two_completeDegreeExtensions_of_two_mul_maxDegree_lt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : 2 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hconn : G.Connected) (hmax : 2 * G.maxDegree < Fintype.card V) :
    ∃ H₁ H₂ : SimpleGraph V, H₁ ≠ H₂ ∧
      IsCompleteDegreeExtension G H₁ ∧ IsCompleteDegreeExtension G H₂ := by
  classical
  rcases heven with ⟨k, hk⟩
  have hcard : Fintype.card V = 2 * k := by omega
  have hk2 : 2 ≤ k := by
    by_contra hk_lt
    have hcard2 : Fintype.card V = 2 := by omega
    have hmax0 : G.maxDegree = 0 := by omega
    have hGbot : G = ⊥ := maxDegree_eq_zero_iff.mp hmax0
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    obtain ⟨w⟩ := hconn.preconnected a b
    have hnil : ¬ w.Nil := Walk.not_nil_of_ne hab
    have hadj : (⊥ : SimpleGraph V).Adj a w.snd := hGbot ▸ w.adj_snd hnil
    exact hadj
  have h3 : 3 ≤ Fintype.card V := by omega
  have hdirac : ∀ v : V, Fintype.card V ≤ 2 * Gᶜ.degree v := by
    intro v
    have hdeg_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hcompl : Gᶜ.degree v = Fintype.card V - 1 - G.degree v := degree_compl G v
    omega
  have hham : Gᶜ.IsHamiltonian := isHamiltonian_of_dirac h3 hdirac
  obtain ⟨f⟩ := (isHamiltonian_iff_cycleGraph_isContained h3).mp hham
  let iso : cycleGraph (2 * k) ≃g cycleGraph (Fintype.card V) := cycleGraphCongr hcard.symm
  let g : Copy (cycleGraph (2 * k)) Gᶜ := f.comp iso.toCopy
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp [hcard]⟩
  obtain ⟨M₁, M₂, hM₁, hM₂, h01_1, h01_2⟩ := exists_two_perfectMatchings_cycleGraph k hk2
  let N₁ : (Gᶜ).Subgraph := M₁.map g.toHom
  let N₂ : (Gᶜ).Subgraph := M₂.map g.toHom
  have hN₁ : N₁.IsPerfectMatching := by
    refine ⟨hM₁.1.map g.toHom g.injective, fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := hg_bij.surjective x
    exact ⟨a, hM₁.2 a, ha⟩
  have hN₂ : N₂.IsPerfectMatching := by
    refine ⟨hM₂.1.map g.toHom g.injective, fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := hg_bij.surjective x
    exact ⟨a, hM₂.2 a, ha⟩
  let H₁ := G ⊔ N₁.spanningCoe
  let H₂ := G ⊔ N₂.spanningCoe
  have hne : H₁ ≠ H₂ := by
    intro heq
    let u0 := g ⟨0, by omega⟩
    let u1 := g ⟨1, by omega⟩
    have hadj1 : H₁.Adj u0 u1 :=
      Or.inr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01_1, rfl, rfl⟩
    have hadj2 : H₂.Adj u0 u1 := heq ▸ hadj1
    rcases hadj2 with hG | ⟨a, b, hab, ha, hb⟩
    · exact (N₁.adj_sub ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01_1, rfl, rfl⟩).2 hG
    · have ha0 : a = ⟨0, by omega⟩ := g.injective ha
      have hb1 : b = ⟨1, by omega⟩ := g.injective hb
      subst ha0 hb1
      exact h01_2 hab
  exact ⟨H₁, H₂, hne,
    isCompleteDegreeExtension_iff.mpr ⟨h2, ⟨k, hk⟩, N₁, hN₁, rfl⟩,
    isCompleteDegreeExtension_iff.mpr ⟨h2, ⟨k, hk⟩, N₂, hN₂, rfl⟩⟩

private lemma walk_mem_of_closed {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∈ A) {a b : V} (p : G.Walk a b) (ha : a ∈ A) :
    b ∈ A := by
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)

/-- Sharp odd-order repair: any connected graph of odd order `n ≥ 3` with `2 * Δ(G) < n` admits
an incomplete degree-extension. -/
theorem hasIncompleteDegreeExtension_of_odd_two_mul_maxDegree_lt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hconn : G.Connected) (hmax : 2 * G.maxDegree < Fintype.card V) :
    HasIncompleteDegreeExtension G := by
  classical
  rcases hodd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by omega
  have hmax_le : G.maxDegree ≤ k := by omega
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  let W := ({u}ᶜ : Set V)
  let H₀ : SimpleGraph W := (G.induce W)ᶜ
  have hcardW : Fintype.card W = 2 * k := by
    dsimp [W]
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Set.toFinset_singleton,
      Finset.card_singleton]
    omega
  refine hasIncompleteDegreeExtension_iff.mpr ⟨h3, ⟨k, hk⟩, u, hu.symm, ?_⟩
  rw [SimpleGraph.tutte]
  intro S hviol
  let D := ((⊤ : H₀.Subgraph).deleteVerts S).coe
  let VD := ((⊤ : H₀.Subgraph).deleteVerts S).verts
  have hcard_VD : Fintype.card VD = 2 * k - S.ncard := by
    have hfin : VD.toFinset = Finset.univ \ S.toFinset := by
      ext x
      simp [VD]
    rw [← Set.toFinset_card VD, hfin, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hcardW, Set.ncard_eq_toFinset_card']
  set s := S.ncard
  let oddComps : Finset D.ConnectedComponent := D.oddComponents.toFinset
  let q := oddComps.card
  have hq_eq : q = D.oddComponents.ncard := by
    dsimp [q, oddComps]
    rw [Set.ncard_eq_toFinset_card']
  have hs_lt_q : s < q := by
    rw [hq_eq]
    exact hviol
  have hs_le_2k : s ≤ 2 * k := by
    dsimp [s]
    rw [← hcardW, Set.ncard_eq_toFinset_card']
    exact Finset.card_le_univ _
  have hodd_q : Odd q ↔ Odd s := by
    rw [hq_eq, odd_ncard_oddComponents, Nat.card_eq_fintype_card, hcard_VD]
    have hpar : (2 * k - s) + s = 2 * k := Nat.sub_add_cancel hs_le_2k
    rcases Nat.even_or_odd s with hs_ev | hs_odd
    · have hev : Even (2 * k - s) :=
        (Nat.even_add.mp (hpar.symm ▸ even_two_mul k)).mpr hs_ev
      rw [iff_false_intro (Nat.not_odd_iff_even.mpr hev),
        iff_false_intro (Nat.not_odd_iff_even.mpr hs_ev)]
    · have hodd_sub : Odd (2 * k - s) := by
        by_contra hnot
        have hev := Nat.not_odd_iff_even.mp hnot
        have hsev := (Nat.even_add.mp (hpar.symm ▸ even_two_mul k)).mp hev
        exact (Nat.not_odd_iff_even.mpr hsev) hs_odd
      rw [iff_true_intro hodd_sub, iff_true_intro hs_odd]
  have hs2_le_q : s + 2 ≤ q := by
    rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hqev : Even q := Nat.not_odd_iff_even.mp (hodd_q.not.mpr (by simp [hm]))
      rcases hqev with ⟨r, hr⟩
      omega
    · have hqodd : Odd q := hodd_q.mpr ⟨m, hm⟩
      rcases hqodd with ⟨r, hr⟩
      omega
  let ι : VD → V := fun z ↦ z.val.val
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp Subtype.val_injective
  have hsub_compl : ∀ (C : D.ConnectedComponent) (x : VD), x ∈ C.supp →
      (Finset.univ \ C.supp.toFinset).map ⟨ι, hι_inj⟩ ⊆ G.neighborFinset (ι x) := by
    intro C x hxC y hy
    rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
    rw [Finset.mem_sdiff, Set.mem_toFinset] at hz
    have hzx : z ≠ x := fun h ↦ hz.2 (h ▸ hxC)
    have hz_nadj : ¬ D.Adj x z := fun hadj ↦ hz.2 ((C.mem_supp_congr_adj hadj).mp hxC)
    have hzxW : x.val ≠ z.val := fun h ↦ hzx (Subtype.ext h.symm)
    have hnH₀ : ¬ H₀.Adj x.val z.val := by
      intro hH₀
      apply hz_nadj
      change ((⊤ : H₀.Subgraph).deleteVerts S).Adj x.val z.val
      have hxmem := x.2
      have hzmem := z.2
      simp only [VD, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
        Set.mem_univ, true_and] at hxmem hzmem
      exact Subgraph.deleteVerts_adj.mpr ⟨trivial, hxmem, trivial, hzmem, hH₀⟩
    have hGadj : G.Adj (ι x) (ι z) := by
      by_contra hnG
      exact hnH₀ ⟨hzxW, hnG⟩
    exact (G.mem_neighborFinset (ι x) (ι z)).mpr hGadj
  have hcomp_ge : ∀ C ∈ oddComps, k - s ≤ C.supp.toFinset.card ∧ 1 ≤ C.supp.toFinset.card := by
    intro C hC
    have hCodd : Odd C.supp.ncard := Set.mem_toFinset.mp hC
    have hC1 : 1 ≤ C.supp.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      exact hCodd.pos
    obtain ⟨x, hxC⟩ := C.nonempty_supp
    have hcard_diff : (Finset.univ \ C.supp.toFinset).card ≤ G.degree (ι x) := by
      calc (Finset.univ \ C.supp.toFinset).card
          = ((Finset.univ \ C.supp.toFinset).map ⟨ι, hι_inj⟩).card :=
            (Finset.card_map _).symm
        _ ≤ (G.neighborFinset (ι x)).card := Finset.card_le_card (hsub_compl C x hxC)
        _ = G.degree (ι x) := card_neighborFinset_eq_degree G (ι x)
    have hle_univ : C.supp.toFinset.card ≤ 2 * k - s :=
      hcard_VD ▸ Finset.card_le_univ C.supp.toFinset
    have hsum_eq : (Finset.univ \ C.supp.toFinset).card + C.supp.toFinset.card = 2 * k - s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_VD]
      omega
    have hdeg_le : G.degree (ι x) ≤ k := (G.degree_le_maxDegree (ι x)).trans hmax_le
    omega
  have hbi_sub : oddComps.biUnion (fun C ↦ C.supp.toFinset) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hbi_disj : (oddComps : Set D.ConnectedComponent).PairwiseDisjoint
      (fun C ↦ C.supp.toFinset) := by
    intro C₁ _ C₂ _ hne
    dsimp [Function.onFun]
    rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    exact D.pairwise_disjoint_supp_connectedComponent hne
  have hsum_card : ∑ C ∈ oddComps, C.supp.toFinset.card ≤ 2 * k - s := by
    calc ∑ C ∈ oddComps, C.supp.toFinset.card
        = (oddComps.biUnion (fun C ↦ C.supp.toFinset)).card :=
          (Finset.card_biUnion hbi_disj).symm
      _ ≤ (Finset.univ : Finset VD).card := Finset.card_le_card hbi_sub
      _ = 2 * k - s := by rw [Finset.card_univ, hcard_VD]
  have hs_lt_k : s + 1 ≤ k := by
    have hq_le : q ≤ ∑ C ∈ oddComps, C.supp.toFinset.card := by
      calc q = ∑ _ ∈ oddComps, 1 := by simp [q]
        _ ≤ ∑ C ∈ oddComps, C.supp.toFinset.card :=
          Finset.sum_le_sum fun C hC ↦ (hcomp_ge C hC).2
    omega
  have hq_mul : q * (k - s) ≤ 2 * k - s := by
    calc q * (k - s)
        = ∑ _ ∈ oddComps, (k - s) := by simp [q]
      _ ≤ ∑ C ∈ oddComps, C.supp.toFinset.card :=
          Finset.sum_le_sum fun C hC ↦ (hcomp_ge C hC).1
      _ ≤ 2 * k - s := hsum_card
  have hmul_le : (s + 2) * (k - s) ≤ 2 * k - s :=
    (Nat.mul_le_mul_right (k - s) hs2_le_q).trans hq_mul
  have hkd : k - s = 1 ∨ s = 0 := by
    have hsplit : (s + 2) * (k - s) = s * (k - s) + 2 * (k - s) := Nat.add_mul s 2 (k - s)
    have hs_mul : s * (k - s) ≤ s := by omega
    by_cases hs0 : s = 0
    · exact Or.inr hs0
    · left
      by_contra hne1
      have hge2 : 2 ≤ k - s := by omega
      have h2s : 2 * s ≤ s * (k - s) := by
        rw [Nat.mul_comm 2 s]
        exact Nat.mul_le_mul_left s hge2
      omega
  have hq_eq_s2 : q = s + 2 := by
    rcases hkd with h1 | hs0
    · rw [h1, mul_one] at hq_mul
      omega
    · have hqk : q * k ≤ 2 * k := by simpa [hs0] using hq_mul
      have hq2 : q ≤ 2 := Nat.le_of_mul_le_mul_right hqk hk_pos
      omega
  have hmul_eq : q * (k - s) = 2 * k - s := by
    rw [hq_eq_s2]
    rcases hkd with h1 | hs0
    · rw [h1]; omega
    · rw [hs0]; simp
  have hsum_eq : ∑ C ∈ oddComps, C.supp.toFinset.card = 2 * k - s := by
    have hlow : q * (k - s) ≤ ∑ C ∈ oddComps, C.supp.toFinset.card := by
      calc q * (k - s) = ∑ _ ∈ oddComps, (k - s) := by simp [q]
        _ ≤ ∑ C ∈ oddComps, C.supp.toFinset.card :=
            Finset.sum_le_sum fun C hC ↦ (hcomp_ge C hC).1
    omega
  have hbi_eq_univ : oddComps.biUnion (fun C ↦ C.supp.toFinset) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion hbi_disj, hsum_eq, hcard_VD]
  have hcomp_eq : ∀ C ∈ oddComps, C.supp.toFinset.card = k - s := by
    intro C hC
    by_contra hne
    have hgt : k - s + 1 ≤ C.supp.toFinset.card := by
      have := (hcomp_ge C hC).1
      omega
    have hlt_sum : q * (k - s) < ∑ C' ∈ oddComps, C'.supp.toFinset.card := by
      calc q * (k - s) = ∑ _ ∈ oddComps, (k - s) := by simp [q]
        _ < ∑ C' ∈ oddComps, C'.supp.toFinset.card :=
            Finset.sum_lt_sum (fun C' hC' ↦ (hcomp_ge C' hC').1) ⟨C, hC, hgt⟩
    omega
  have hclosed : ∀ y ∈ Set.range ι, ∀ w : V, G.Adj y w → w ∈ Set.range ι := by
    rintro y ⟨x, rfl⟩ w hadj
    have hx_mem : x ∈ oddComps.biUnion (fun C ↦ C.supp.toFinset) :=
      hbi_eq_univ ▸ Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx_mem with ⟨C, hC, hxC⟩
    rw [Set.mem_toFinset] at hxC
    have hcard_eq : (G.neighborFinset (ι x)).card ≤
        ((Finset.univ \ C.supp.toFinset).map ⟨ι, hι_inj⟩).card := by
      have hle_univ : C.supp.toFinset.card ≤ 2 * k - s :=
        hcard_VD ▸ Finset.card_le_univ C.supp.toFinset
      rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        hcard_VD, hcomp_eq C hC, card_neighborFinset_eq_degree]
      have hdeg_le : G.degree (ι x) ≤ k := (G.degree_le_maxDegree (ι x)).trans hmax_le
      omega
    have hmap_eq : (Finset.univ \ C.supp.toFinset).map ⟨ι, hι_inj⟩ = G.neighborFinset (ι x) :=
      Finset.eq_of_subset_of_card_le (hsub_compl C x hxC) hcard_eq
    have hw_mem : w ∈ (Finset.univ \ C.supp.toFinset).map ⟨ι, hι_inj⟩ := by
      rw [hmap_eq, G.mem_neighborFinset]
      exact hadj
    rcases Finset.mem_map.mp hw_mem with ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  have hVD_ne : Nonempty VD := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z₀⟩ := hVD_ne
  obtain ⟨p⟩ := hconn.preconnected (ι z₀) u
  have hu_mem : u ∈ Set.range ι := walk_mem_of_closed hclosed p ⟨z₀, rfl⟩
  rcases hu_mem with ⟨z, hz⟩
  exact z.val.2 (hz ▸ Set.mem_singleton u)

/-! ### Spanning-path, partition, and `P₄` results -/

/-- A graph of even order `n ≥ 2` whose complement has a spanning path admits a complete
degree-extension. -/
theorem hasCompleteDegreeExtension_of_spanningPath_compl
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2 : 2 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hpath : ∃ (u v : V) (p : (Gᶜ).Walk u v), p.IsPath ∧ p.length + 1 = Fintype.card V) :
    HasCompleteDegreeExtension G := by
  rw [hasCompleteDegreeExtension_iff]
  exact ⟨h2, heven, exists_isPerfectMatching_of_spanningPath heven hpath⟩

/-- If `V` admits a finite partition into even-cardinality subsets whose induced complements
each contain a spanning path when nonempty, then `G` has a complete degree-extension. -/
theorem hasCompleteDegreeExtension_of_even_partition_spanningPath
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] {G : SimpleGraph V}
    (P : ι → Finset V) (hdisj : Pairwise (Disjoint on P))
    (hcover : Finset.univ.biUnion P = Finset.univ)
    (h2 : 2 ≤ Fintype.card V) (heven : ∀ i : ι, Even (P i).card)
    (hpath : ∀ i : ι, (P i).Nonempty →
      ∃ (u v : (P i : Set V)) (p : ((G.induce (P i : Set V))ᶜ).Walk u v),
        p.IsPath ∧ p.length + 1 = (P i).card) :
    HasCompleteDegreeExtension G := by
  classical
  have hpart : ∀ i : ι, ∃ M : ((G.induce (P i : Set V))ᶜ).Subgraph, M.IsPerfectMatching := by
    intro i
    by_cases hne : (P i).Nonempty
    · have hev : Even (Fintype.card (P i : Set V)) := by simpa [Fintype.card_coe] using heven i
      have hp : ∃ (u v : (P i : Set V)) (p : ((G.induce (P i : Set V))ᶜ).Walk u v),
          p.IsPath ∧ p.length + 1 = Fintype.card (P i : Set V) := by
        simpa [Fintype.card_coe] using hpath i hne
      exact exists_isPerfectMatching_of_spanningPath hev hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨⊥, ?_⟩
      rw [Subgraph.isPerfectMatching_iff]
      intro v
      exact absurd v.2 (by simp [hne])
  choose M hM using hpart
  let φ : (i : ι) → (G.induce (P i : Set V))ᶜ →g Gᶜ := fun i ↦
    { toFun := Subtype.val
      map_rel' := by
        intro a b hab
        exact ⟨fun h ↦ hab.1 (Subtype.ext h), hab.2⟩ }
  let N : ι → (Gᶜ).Subgraph := fun i ↦ (M i).map (φ i)
  have hN_match : ∀ i : ι, (N i).IsMatching := fun i ↦
    (hM i).1.map (φ i) Subtype.val_injective
  have hN_verts : ∀ i : ι, (N i).verts = (P i : Set V) := fun i ↦ by
    ext x
    simp only [N, Subgraph.map_verts, Set.mem_image, (hM i).2.verts_eq_univ, Set.mem_univ,
      true_and, Finset.mem_coe]
    exact ⟨by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hN_disj : Pairwise fun i j ↦ Disjoint (N i).support (N j).support := by
    intro i j hij
    rw [(hN_match i).support_eq_verts, (hN_match j).support_eq_verts, hN_verts i, hN_verts j]
    exact Finset.disjoint_coe.mpr (hdisj hij)
  let Mtot : (Gᶜ).Subgraph := ⨆ i, N i
  have hMtot_match : Mtot.IsMatching := Subgraph.IsMatching.iSup hN_match hN_disj
  have hMtot_span : Mtot.IsSpanning := by
    intro v
    rw [Subgraph.verts_iSup, Set.mem_iUnion]
    have hv : v ∈ Finset.univ.biUnion P := by rw [hcover]; exact Finset.mem_univ v
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hi⟩
    exact ⟨i, (hN_verts i).symm ▸ hi⟩
  have hMtot : Mtot.IsPerfectMatching := ⟨hMtot_match, hMtot_span⟩
  have hVeven : Even (Fintype.card V) := hMtot.even_card
  exact hasCompleteDegreeExtension_iff.mpr ⟨h2, hVeven, Mtot, hMtot⟩

/-- The graph `P₄ + (v₁v₃, v₂v₄)` is a complete degree-extension of `P₄`. -/
theorem isCompleteDegreeExtension_pathGraph_four :
    IsCompleteDegreeExtension (pathGraph 4)
      (pathGraph 4 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) := by
  let f4 : Fin 4 → Fin 4 := fun
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 1
  let M : ((pathGraph 4)ᶜ).Subgraph :=
    { verts := Set.univ
      Adj := fun a b ↦ b = f4 a
      adj_sub := by
        intro a b hab
        subst hab
        fin_cases a <;> decide
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun a _ h ↦ by subst h; fin_cases a <;> rfl⟩ }
  have hM : M.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    exact ⟨f4 v, rfl, fun _ h ↦ h⟩
  refine isCompleteDegreeExtension_iff.mpr ⟨by simp, ⟨2, rfl⟩, M, hM, ?_⟩
  ext a b
  simp only [sup_adj, Subgraph.spanningCoe_adj, edge_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- `P₄` has a unique complete degree-extension, namely `P₄ + (v₁v₃, v₂v₄)`. -/
theorem pathGraph_four_unique_completeExtension {H : SimpleGraph (Fin 4)}
    (h : IsCompleteDegreeExtension (pathGraph 4) H) :
    H = pathGraph 4 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3 := by
  rcases isCompleteDegreeExtension_iff.mp h with ⟨_, _, M, hM, rfl⟩
  have hpm := Subgraph.isPerfectMatching_iff.mp hM
  have h13 : M.Adj 1 3 := by
    obtain ⟨w, hw, _⟩ := hpm 1
    have hsub := M.adj_sub hw
    fin_cases w
    · exact False.elim (hsub.2 (by decide))
    · exact False.elim (hsub.1 rfl)
    · exact False.elim (hsub.2 (by decide))
    · exact hw
  have h02 : M.Adj 0 2 := by
    obtain ⟨w, hw, _⟩ := hpm 0
    have hsub := M.adj_sub hw
    fin_cases w
    · exact False.elim (hsub.1 rfl)
    · exact False.elim (hsub.2 (by decide))
    · exact hw
    · exact absurd (hM.1.eq_of_adj_right hw h13) (by decide)
  have hM_eq : M.spanningCoe = SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3 := by
    ext a b
    simp only [Subgraph.spanningCoe_adj, sup_adj, edge_adj]
    constructor
    · intro hab
      have huniq0 := fun (y : Fin 4) (hy : M.Adj 0 y) ↦ (hpm 0).unique hy h02
      have huniq2 := fun (y : Fin 4) (hy : M.Adj 2 y) ↦ (hpm 2).unique hy h02.symm
      have huniq1 := fun (y : Fin 4) (hy : M.Adj 1 y) ↦ (hpm 1).unique hy h13
      have huniq3 := fun (y : Fin 4) (hy : M.Adj 3 y) ↦ (hpm 3).unique hy h13.symm
      fin_cases a <;> fin_cases b <;>
        first
        | exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
        | exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩
        | exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
        | exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩
        | exact absurd (huniq0 _ hab) (by decide)
        | exact absurd (huniq1 _ hab) (by decide)
        | exact absurd (huniq2 _ hab) (by decide)
        | exact absurd (huniq3 _ hab) (by decide)
    · rintro (⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
      · exact h02
      · exact h02.symm
      · exact h13
      · exact h13.symm
  rw [hM_eq, ← sup_assoc]

end

end Papers.arxiv_1602_03735
