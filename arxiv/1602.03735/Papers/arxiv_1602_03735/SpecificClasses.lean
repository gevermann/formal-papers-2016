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
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Specific Classes of Graphs: Diameter, Bipartiteness, Joins, and Pattern-Structured Graphs

This module formalizes Section 4 of Kok and Bej (`arXiv:1602.03735v1`), covering:

- Lemma 4.1 (`main.tex:227-232`): graphs with $\delta(G) > n/2$ are connected and have
  diameter at most $2$.
- Theorem 4.2 (`main.tex:233-240`, strict-inequality vacuity and sharp repair): under $\delta(G)
  > n/2$
  neither bipartiteness nor triangle-freeness can hold (making the equivalence vacuous and the
  $K_{r,r}$ uniqueness clause fail since $\delta(K_{r,r}) = n/2$), whereas under the sharp
  condition $\delta(G) \ge n/2$ with $n \ge 2$, a graph is bipartite iff it is triangle-free iff
  it is isomorphic to $K_{r,r}$ with $n = 2r \ge 2$.
- Lemma 4.3 (`main.tex:242-246`): color-swapping preserves optimal proper colorings under
  single-vertex joins and single-edge joins.
- Theorem 4.4 (`main.tex:247-258`, multi-edge counterexample and inductive repair): merging two
  copies
  of $P_4$ along two common edges increases the chromatic number from $2$ to $3$ (disproving
  the literal multi-edge gridlike cluster statement), while the chromatic number is preserved on
  the inductive family `IsHTreelike H` built by single-vertex joins, single-edge joins, finite
  path bridges, and isomorphisms whenever $\chi(H) \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:1602.03735v1`, Section 4):
  - Lemma 4.1 (`main.tex:227-232`), Theorem 4.2 (`main.tex:233-240`),
  - Lemma 4.3 (`main.tex:242-246`), Theorem 4.4 (`main.tex:247-258`).
-/

namespace Papers.arxiv_1602_03735

open SimpleGraph

public section

/-! ### Lemma 4.1: Diameter bound for `δ(G) > n / 2` -/

private lemma exists_commonNeighbor_of_card_lt_two_mul_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < 2 * G.minDegree)
    (u v : V) : ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  classical
  have hu : G.minDegree ≤ (G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; exact G.minDegree_le_degree u
  have hv : G.minDegree ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]; exact G.minDegree_le_degree v
  have hunion : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hcard := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have hinter : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
  exact ⟨w, hw⟩

/-- Any finite nonempty graph satisfying `Fintype.card V < 2 * G.minDegree` has extended diameter
at most `2`. -/
theorem ediam_le_two_of_card_lt_two_mul_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < 2 * G.minDegree) :
    G.ediam ≤ 2 := by
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  rw [← huv]
  by_cases hEq : u = v
  · subst hEq; simp
  · obtain ⟨w, huw, hvw⟩ := exists_commonNeighbor_of_card_lt_two_mul_minDegree h u v
    have hp : (Walk.cons huw (Walk.cons hvw.symm Walk.nil)).length = 2 := rfl
    exact le_trans (Walk.cons huw (Walk.cons hvw.symm Walk.nil)).edist_le (by simp [hp])

/-- Any finite nonempty graph satisfying `Fintype.card V < 2 * G.minDegree` is connected. -/
theorem connected_of_card_lt_two_mul_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < 2 * G.minDegree) :
    G.Connected := by
  refine G.connected_of_ediam_ne_top ?_
  have hle := ediam_le_two_of_card_lt_two_mul_minDegree h
  intro htop
  rw [htop] at hle
  exact absurd hle (by decide)

/-- Any finite nonempty graph satisfying `Fintype.card V < 2 * G.minDegree` has diameter at most
`2`. -/
theorem diam_le_two_of_card_lt_two_mul_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < 2 * G.minDegree) :
    G.diam ≤ 2 := by
  have hle := ediam_le_two_of_card_lt_two_mul_minDegree h
  simpa [SimpleGraph.diam] using ENat.toNat_le_of_le_natCast hle

/-! ### Theorem 4.2: Vacuity under `δ(G) > n / 2`, `K_{r,r}` failure, and sharp `δ ≥ n / 2` -/

private lemma isBipartite_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨c⟩ := hG
  have hle : s.card ≤ Fintype.card (Fin 2) := by
    refine Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ _) ?_
    intro x hx y hy hxy
    by_contra hne
    exact c.valid (hs.isClique hx hy hne) hxy
  rw [hs.card_eq, Fintype.card_fin] at hle
  omega

/-- Every finite nonempty graph with `Fintype.card V < 2 * G.minDegree` contains a triangle. -/
theorem not_cliqueFree_three_of_card_lt_two_mul_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < 2 * G.minDegree) :
    ¬ G.CliqueFree 3 := by
  classical
  have hpos : 0 < G.minDegree := by have : 0 < Fintype.card V := Fintype.card_pos; omega
  obtain ⟨u⟩ := ‹Nonempty V›
  have hdeg_u : 0 < (G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; exact lt_of_lt_of_le hpos (G.minDegree_le_degree u)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg_u
  rw [mem_neighborFinset] at hv
  obtain ⟨w, huw, hvw⟩ := exists_commonNeighbor_of_card_lt_two_mul_minDegree h u v
  exact (is3Clique_triple_iff.mpr ⟨hv, huw, hvw⟩).not_cliqueFree

/-- No finite nonempty graph with `Fintype.card V < 2 * G.minDegree` is bipartite. -/
theorem not_isBipartite_of_card_lt_two_mul_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < 2 * G.minDegree) :
    ¬ G.IsBipartite :=
  fun hb ↦ not_cliqueFree_three_of_card_lt_two_mul_minDegree h (isBipartite_cliqueFree_three hb)

/-- Under the literal hypothesis `Fintype.card V < 2 * G.minDegree`, the equivalence
`G.IsBipartite ↔ G.CliqueFree 3` holds vacuously because both sides are false. -/
theorem thm4_2_vacuous_equiv_of_card_lt_two_mul_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < 2 * G.minDegree) :
    G.IsBipartite ↔ G.CliqueFree 3 :=
  iff_of_false
    (not_isBipartite_of_card_lt_two_mul_minDegree h)
    (not_cliqueFree_three_of_card_lt_two_mul_minDegree h)

/-- Scoped decidability for `completeBipartiteGraph` adjacency, enabling concrete `minDegree`
evaluations. -/
scoped instance instDecidableRelCompleteBipartiteAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ by rw [completeBipartiteGraph_adj]; exact inferInstance

/-- Every complete balanced bipartite graph `K_{r,r}` violates `n < 2 * δ(K_{r,r})`. -/
theorem thm4_2_counterexample_completeBipartite (r : ℕ) :
    ¬ (Fintype.card (Fin r ⊕ Fin r) <
      2 * (completeBipartiteGraph (Fin r) (Fin r)).minDegree) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hdeg : (completeBipartiteGraph (Fin r) (Fin r)).minDegree ≤ r := by
      let v₀ : Fin r ⊕ Fin r := .inl ⟨0, hr⟩
      have hle := (completeBipartiteGraph (Fin r) (Fin r)).minDegree_le_degree v₀
      rw [← card_neighborFinset_eq_degree] at hle
      have hsub : (completeBipartiteGraph (Fin r) (Fin r)).neighborFinset v₀ ⊆
          Finset.univ.image Sum.inr := by
        intro w hw
        rw [mem_neighborFinset, completeBipartiteGraph_adj] at hw
        rcases w with i | j
        · simp [v₀] at hw
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hcard : (Finset.univ.image (Sum.inr : Fin r → Fin r ⊕ Fin r)).card ≤ r :=
        Finset.card_image_le.trans_eq (Finset.card_fin r)
      exact hle.trans ((Finset.card_le_card hsub).trans hcard)
    have hcard_sum : Fintype.card (Fin r ⊕ Fin r) = 2 * r := by
      simp [Fintype.card_sum, two_mul]
    omega

/-- Concrete `r = 2` corollary: `K_{2,2}` is bipartite and triangle-free, yet fails
`Fintype.card V < 2 * G.minDegree`. -/
theorem thm4_2_counterexample_k22 :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsBipartite ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).CliqueFree 3 ∧
      ¬ (Fintype.card (Fin 2 ⊕ Fin 2) <
        2 * (completeBipartiteGraph (Fin 2) (Fin 2)).minDegree) :=
  ⟨IsBipartite.completeBipartiteGraph _ _,
    isBipartite_cliqueFree_three (IsBipartite.completeBipartiteGraph _ _),
    thm4_2_counterexample_completeBipartite 2⟩

private lemma exists_iso_completeBipartite_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hmin : Fintype.card V ≤ 2 * G.minDegree)
    (hcf : G.CliqueFree 3) :
    ∃ r : ℕ, 1 ≤ r ∧ Fintype.card V = 2 * r ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin r)) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hne
  have hr_pos : 1 ≤ G.minDegree := by omega
  have hdeg_u : 1 ≤ (G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; exact hr_pos.trans (G.minDegree_le_degree u)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg_u
  rw [mem_neighborFinset] at hv
  let A : Finset V := G.neighborFinset v
  let B : Finset V := G.neighborFinset u
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun w hwA hwB ↦ ?_
    rw [mem_neighborFinset] at hwA hwB
    exact (is3Clique_triple_iff.mpr ⟨hv, hwB, hwA⟩).not_cliqueFree hcf
  have hA_ge : G.minDegree ≤ A.card := by
    rw [card_neighborFinset_eq_degree]; exact G.minDegree_le_degree v
  have hB_ge : G.minDegree ≤ B.card := by
    rw [card_neighborFinset_eq_degree]; exact G.minDegree_le_degree u
  have hAB_le : A.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hA_card : A.card = G.minDegree := by omega
  have hB_card : B.card = G.minDegree := by omega
  have hcard_eq : Fintype.card V = 2 * G.minDegree := by omega
  have huniv : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [Finset.card_union_of_disjoint hdisj]; omega
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy; rw [mem_neighborFinset] at hx hy
    exact (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩).not_cliqueFree hcf
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hxy; rw [mem_neighborFinset] at hx hy
    exact (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩).not_cliqueFree hcf
  have hAB_adj : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
    intro x hx y hy
    have hsub : G.neighborFinset x ⊆ B := by
      intro z hz; rw [mem_neighborFinset] at hz
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ z) with hzA | hzB
      · exact False.elim (hA_indep x hx z hzA hz)
      · exact hzB
    have hcard_x : B.card ≤ (G.neighborFinset x).card := by
      rw [hB_card, card_neighborFinset_eq_degree]; exact G.minDegree_le_degree x
    exact (mem_neighborFinset G x y).mp ((Finset.eq_of_subset_of_card_le hsub hcard_x) ▸ hy)
  let r := G.minDegree
  let eA : A ≃ Fin r := Fintype.equivFinOfCardEq (by simpa [r] using hA_card)
  let eB : B ≃ Fin r := Fintype.equivFinOfCardEq (by simpa [r] using hB_card)
  let f : Fin r ⊕ Fin r → V := Sum.elim (fun i ↦ (eA.symm i).1) (fun j ↦ (eB.symm j).1)
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · exact congrArg Sum.inl (eA.symm.injective (Subtype.ext hEq))
    · exfalso
      have h1 : (eA.symm i₁).1 ∈ A := (eA.symm i₁).2
      have h2 : (eB.symm j₂).1 ∈ B := (eB.symm j₂).2
      rw [show (eA.symm i₁).1 = (eB.symm j₂).1 from hEq] at h1
      exact Finset.disjoint_left.mp hdisj h1 h2
    · exfalso
      have h1 : (eB.symm j₁).1 ∈ B := (eB.symm j₁).2
      have h2 : (eA.symm i₂).1 ∈ A := (eA.symm i₂).2
      rw [show (eB.symm j₁).1 = (eA.symm i₂).1 from hEq] at h1
      exact Finset.disjoint_left.mp hdisj h2 h1
    · exact congrArg Sum.inr (eB.symm.injective (Subtype.ext hEq))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard_eq, r, two_mul]⟩
  let eEquiv : Fin r ⊕ Fin r ≃ V := Equiv.ofBijective f hf_bij
  have he_inl : ∀ i : Fin r, eEquiv (.inl i) = (eA.symm i).1 := fun _ ↦ rfl
  have he_inr : ∀ j : Fin r, eEquiv (.inr j) = (eB.symm j).1 := fun _ ↦ rfl
  let iso : completeBipartiteGraph (Fin r) (Fin r) ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        rintro (i₁ | j₁) (i₂ | j₂)
        · simp [he_inl, hA_indep _ (eA.symm i₁).2 _ (eA.symm i₂).2]
        · simp [he_inl, he_inr, hAB_adj _ (eA.symm i₁).2 _ (eB.symm j₂).2]
        · simp [he_inl, he_inr, G.adj_symm (hAB_adj _ (eA.symm i₂).2 _ (eB.symm j₁).2)]
        · simp [he_inr, hB_indep _ (eB.symm j₁).2 _ (eB.symm j₂).2] }
  exact ⟨r, hr_pos, hcard_eq, ⟨iso.symm⟩⟩

/-- Sharp repair of Theorem 4.2 (first equivalence): when `2 ≤ n` and `n ≤ 2 * δ(G)`, `G` is
bipartite if and only if `G` is triangle-free. -/
theorem isBipartite_iff_cliqueFree_three_of_card_le_two_mul_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hmin : Fintype.card V ≤ 2 * G.minDegree) :
    G.IsBipartite ↔ G.CliqueFree 3 := by
  refine ⟨isBipartite_cliqueFree_three, fun hcf ↦ ?_⟩
  obtain ⟨r, _, _, ⟨e⟩⟩ := exists_iso_completeBipartite_of_cliqueFree_three hcard hmin hcf
  exact (IsBipartite.completeBipartiteGraph (Fin r) (Fin r)).of_hom e.toHom

/-- Sharp repair of Theorem 4.2 (uniqueness characterization): when `2 ≤ n` and `n ≤ 2 * δ(G)`,
`G` is bipartite if and only if `n = 2r` with `r ≥ 1` and `G ≃g K_{r,r}`. -/
theorem isBipartite_iff_iso_completeBipartite_of_card_le_two_mul_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hmin : Fintype.card V ≤ 2 * G.minDegree) :
    G.IsBipartite ↔ ∃ r : ℕ, 1 ≤ r ∧ Fintype.card V = 2 * r ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin r)) := by
  constructor
  · intro hb
    exact exists_iso_completeBipartite_of_cliqueFree_three hcard hmin
      (isBipartite_cliqueFree_three hb)
  · rintro ⟨r, _, _, ⟨e⟩⟩
    exact (IsBipartite.completeBipartiteGraph (Fin r) (Fin r)).of_hom e.toHom

/-! ### Lemma 4.3: Vertex joins, edge joins, and color-swapping -/

/-- Graph obtained by identifying vertex `v₀` of `G` with vertex `u₀` of `H`. -/
def vertexJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v₀ : V) (u₀ : W) : SimpleGraph (V ⊕ {u : W // u ≠ u₀}) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr b => a = v₀ ∧ H.Adj u₀ b.1
    | .inr a, .inl b => b = v₀ ∧ H.Adj a.1 u₀
    | .inr a, .inr b => H.Adj a.1 b.1
  symm.symm x y h := by
    rcases x with a | a <;> rcases y with b | b
    · exact h.symm
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact h.symm
  loopless.irrefl x h := by
    rcases x with a | a
    · exact G.irrefl h
    · exact H.irrefl h

@[simp]
theorem vertexJoin_adj_inl_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₀ : V} {u₀ : W} {a b : V} :
    (vertexJoin G H v₀ u₀).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  delta vertexJoin; rfl

@[simp]
theorem vertexJoin_adj_inl_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₀ : V} {u₀ : W} {a : V} {b : {u : W // u ≠ u₀}} :
    (vertexJoin G H v₀ u₀).Adj (.inl a) (.inr b) ↔ a = v₀ ∧ H.Adj u₀ b.1 := by
  delta vertexJoin; rfl

@[simp]
theorem vertexJoin_adj_inr_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₀ : V} {u₀ : W} {a : {u : W // u ≠ u₀}} {b : V} :
    (vertexJoin G H v₀ u₀).Adj (.inr a) (.inl b) ↔ b = v₀ ∧ H.Adj a.1 u₀ := by
  delta vertexJoin; rfl

@[simp]
theorem vertexJoin_adj_inr_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₀ : V} {u₀ : W} {a b : {u : W // u ≠ u₀}} :
    (vertexJoin G H v₀ u₀).Adj (.inr a) (.inr b) ↔ H.Adj a.1 b.1 := by
  delta vertexJoin; rfl

/-- Canonical embedding of `G` into `vertexJoin G H v₀ u₀`. -/
def vertexJoin_leftEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v₀ : V) (u₀ : W) : G ↪g vertexJoin G H v₀ u₀ where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := vertexJoin_adj_inl_inl

@[simp]
theorem vertexJoin_leftEmbedding_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v₀ : V) (u₀ : W) (v : V) :
    vertexJoin_leftEmbedding G H v₀ u₀ v = .inl v := by
  delta vertexJoin_leftEmbedding; rfl

/-- Canonical embedding of `H` into `vertexJoin G H v₀ u₀`. -/
def vertexJoin_rightEmbedding {V W : Type*} [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (u₀ : W) :
    H ↪g vertexJoin G H v₀ u₀ where
  toFun u := if h : u = u₀ then .inl v₀ else .inr ⟨u, h⟩
  inj' a b h := by
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · exact ha.trans hb.symm
    · simp [ha, hb] at h
    · simp [ha, hb] at h
    · simp only [ha, ↓reduceDIte, hb, Sum.inr.injEq, Subtype.mk.injEq] at h; exact h
  map_rel_iff' := by
    intro a b
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · subst ha hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · simp [ha, hb]

@[simp]
theorem vertexJoin_rightEmbedding_apply {V W : Type*} [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (u₀ : W) (u : W) :
    vertexJoin_rightEmbedding G H v₀ u₀ u =
      if h : u = u₀ then .inl v₀ else .inr ⟨u, h⟩ := by
  delta vertexJoin_rightEmbedding; rfl

theorem vertexJoin_eq_sup_map {V W : Type*} [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (u₀ : W) :
    vertexJoin G H v₀ u₀ =
      G.map (vertexJoin_leftEmbedding G H v₀ u₀).toEmbedding ⊔
        H.map (vertexJoin_rightEmbedding G H v₀ u₀).toEmbedding := by
  ext x y
  rw [sup_adj, map_adj, map_adj]
  simp only [RelEmbedding.coe_toEmbedding, vertexJoin_leftEmbedding_apply,
    vertexJoin_rightEmbedding_apply]
  rcases x with a | a <;> rcases y with b | b
  · refine ⟨fun h ↦ Or.inl ⟨a, b, h, rfl, rfl⟩, ?_⟩
    rintro (⟨p, q, hpq, hp, hq⟩ | ⟨p, q, hpq, hp, hq⟩)
    · cases hp; cases hq; exact hpq
    · by_cases hp0 : p = u₀ <;> by_cases hq0 : q = u₀
      · subst hp0 hq0; exact False.elim (H.irrefl hpq)
      · simp [hq0] at hq
      · simp [hp0] at hp
      · simp [hp0] at hp
  · refine ⟨fun ⟨ha, hab⟩ ↦ Or.inr ⟨u₀, b.1, hab, by simp [ha], by simp [b.2]⟩, ?_⟩
    rintro (⟨p, q, _, _, hq⟩ | ⟨p, q, hpq, hp, hq⟩)
    · cases hq
    · by_cases hp0 : p = u₀ <;> by_cases hq0 : q = u₀
      · simp [hq0] at hq
      · simp only [hp0, ↓reduceDIte, hq0, Sum.inl.injEq, Sum.inr.injEq] at hp hq
        exact ⟨hp.symm, hp0 ▸ congrArg Subtype.val hq ▸ hpq⟩
      · simp [hp0] at hp
      · simp [hp0] at hp
  · refine ⟨fun ⟨hb, hab⟩ ↦ Or.inr ⟨a.1, u₀, hab, by simp [a.2], by simp [hb]⟩, ?_⟩
    rintro (⟨p, q, _, hp, _⟩ | ⟨p, q, hpq, hp, hq⟩)
    · cases hp
    · by_cases hp0 : p = u₀ <;> by_cases hq0 : q = u₀
      · simp [hp0] at hp
      · simp [hp0] at hp
      · simp only [hp0, hq0, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq] at hp hq
        exact ⟨hq.symm, congrArg Subtype.val hp ▸ hq0 ▸ hpq⟩
      · simp [hq0] at hq
  · refine ⟨fun hab ↦ Or.inr ⟨a.1, b.1, hab, by simp [a.2], by simp [b.2]⟩, ?_⟩
    rintro (⟨p, q, _, hp, _⟩ | ⟨p, q, hpq, hp, hq⟩)
    · cases hp
    · by_cases hp0 : p = u₀ <;> by_cases hq0 : q = u₀
      · simp [hp0] at hp
      · simp [hp0] at hp
      · simp [hq0] at hq
      · simp only [hp0, hq0, ↓reduceDIte, Sum.inr.injEq] at hp hq
        rw [vertexJoin_adj_inr_inr, ← congrArg Subtype.val hp, ← congrArg Subtype.val hq]
        exact hpq

/-- Color-swapping lemma for vertex joins (Lemma 4.3(i)): swapping `cH u₀` and `cG v₀` in `H`
yields an equivalent proper coloring of `H` that glues with `cG` into a proper coloring of
`vertexJoin G H v₀ u₀`. -/
theorem vertexJoin_colorSwap {V W α : Type*} [DecidableEq α]
    {G : SimpleGraph V} {H : SimpleGraph W} (v₀ : V) (u₀ : W)
    (cG : G.Coloring α) (cH : H.Coloring α) :
    ∃ (cH' : H.Coloring α) (c : (vertexJoin G H v₀ u₀).Coloring α),
      cH' = H.recolorOfEquiv (Equiv.swap (cH u₀) (cG v₀)) cH ∧
        cH' u₀ = cG v₀ ∧
        (∀ v : V, c (.inl v) = cG v) ∧
        (∀ u : {u : W // u ≠ u₀}, c (.inr u) = cH' u.1) := by
  let σ : α ≃ α := Equiv.swap (cH u₀) (cG v₀)
  let cH' : H.Coloring α := H.recolorOfEquiv σ cH
  have hcH'_u0 : cH' u₀ = cG v₀ := Equiv.swap_apply_left (cH u₀) (cG v₀)
  let c : (vertexJoin G H v₀ u₀).Coloring α :=
    SimpleGraph.Coloring.mk (fun x ↦ match x with | .inl v => cG v | .inr u => cH' u.1)
      (by
        rintro (a | a) (b | b) hadj
        · exact cG.valid (vertexJoin_adj_inl_inl.mp hadj)
        · rcases vertexJoin_adj_inl_inr.mp hadj with ⟨rfl, hH⟩
          dsimp only; rw [← hcH'_u0]; exact cH'.valid hH
        · rcases vertexJoin_adj_inr_inl.mp hadj with ⟨rfl, hH⟩
          dsimp only; rw [← hcH'_u0]; exact cH'.valid hH
        · exact cH'.valid (vertexJoin_adj_inr_inr.mp hadj))
  exact ⟨cH', c, rfl, hcH'_u0, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma finite_chromaticNumber_ne_top {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  obtain ⟨_⟩ := nonempty_fintype V
  have hcard : G.chromaticNumber ≤ Fintype.card V := G.chromaticNumber_le_card
  intro htop; rw [htop] at hcard
  exact not_lt_of_ge hcard (ENat.natCast_lt_top (Fintype.card V))

/-- If `G.chromaticNumber ≤ H.chromaticNumber` for finite graphs, then
`(vertexJoin G H v₀ u₀).chromaticNumber = H.chromaticNumber`. -/
theorem chromaticNumber_vertexJoin_of_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v₀ : V) (u₀ : W) (hle : G.chromaticNumber ≤ H.chromaticNumber) [Finite V] [Finite W] :
    (vertexJoin G H v₀ u₀).chromaticNumber = H.chromaticNumber := by
  classical
  refine le_antisymm ?_ (chromaticNumber_mono_of_hom (vertexJoin_rightEmbedding G H v₀ u₀).toHom)
  have hH_fin := finite_chromaticNumber_ne_top H
  have hle_nat : G.chromaticNumber.toNat ≤ H.chromaticNumber.toNat :=
    ENat.toNat_le_toNat hle hH_fin
  obtain ⟨cG₀⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨cH⟩ := H.colorable_chromaticNumber_of_fintype
  let cG : G.Coloring (Fin H.chromaticNumber.toNat) :=
    G.recolorOfEmbedding ⟨Fin.castLE hle_nat, Fin.castLE_injective hle_nat⟩ cG₀
  obtain ⟨_, c, _, _, _, _⟩ := vertexJoin_colorSwap v₀ u₀ cG cH
  exact (Colorable.chromaticNumber_le ⟨c⟩).trans_eq (ENat.natCast_toNat hH_fin)

/-- Symmetric form of Lemma 4.3(i): if `H.chromaticNumber ≤ G.chromaticNumber`, then
`(vertexJoin G H v₀ u₀).chromaticNumber = G.chromaticNumber`. -/
theorem chromaticNumber_vertexJoin_of_ge {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v₀ : V) (u₀ : W) (hle : H.chromaticNumber ≤ G.chromaticNumber) [Finite V] :
    (vertexJoin G H v₀ u₀).chromaticNumber = G.chromaticNumber := by
  classical
  refine le_antisymm ?_ (chromaticNumber_mono_of_hom (vertexJoin_leftEmbedding G H v₀ u₀).toHom)
  have hG_fin := finite_chromaticNumber_ne_top G
  obtain ⟨cG⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨cH⟩ := chromaticNumber_le_iff_colorable.mp ((ENat.natCast_toNat hG_fin).symm ▸ hle)
  obtain ⟨_, c, _, _, _, _⟩ := vertexJoin_colorSwap v₀ u₀ cG cH
  exact (Colorable.chromaticNumber_le ⟨c⟩).trans_eq (ENat.natCast_toNat hG_fin)

/-- Graph obtained by identifying vertices `(v₁, v₂)` of `G` with `(u₁, u₂)` of `H`, merging
the edge `u₁u₂` into `v₁v₂` when `v₁ ≠ v₂` and `u₁ ≠ u₂`. -/
def edgeJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v₁ v₂ : V) (u₁ u₂ : W) : SimpleGraph (V ⊕ {u : W // u ≠ u₁ ∧ u ≠ u₂}) where
  Adj x y := match x, y with
    | .inl a, .inl b =>
        G.Adj a b ∨ (a ≠ b ∧ H.Adj u₁ u₂ ∧ ((a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁)))
    | .inl a, .inr b => (a = v₁ ∧ H.Adj u₁ b.1) ∨ (a = v₂ ∧ H.Adj u₂ b.1)
    | .inr a, .inl b => (b = v₁ ∧ H.Adj a.1 u₁) ∨ (b = v₂ ∧ H.Adj a.1 u₂)
    | .inr a, .inr b => H.Adj a.1 b.1
  symm.symm x y h := by
    rcases x with a | a <;> rcases y with b | b
    · rcases h with hG | ⟨hne, hH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl hG.symm
      · exact Or.inr ⟨hne.symm, hH, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hne.symm, hH, Or.inl ⟨rfl, rfl⟩⟩
    · rcases h with ⟨rfl, hH⟩ | ⟨rfl, hH⟩
      · exact Or.inl ⟨rfl, hH.symm⟩
      · exact Or.inr ⟨rfl, hH.symm⟩
    · rcases h with ⟨rfl, hH⟩ | ⟨rfl, hH⟩
      · exact Or.inl ⟨rfl, hH.symm⟩
      · exact Or.inr ⟨rfl, hH.symm⟩
    · exact h.symm
  loopless.irrefl x h := by
    rcases x with a | a
    · rcases h with hG | ⟨hne, _, _⟩
      · exact G.irrefl hG
      · exact hne rfl
    · exact H.irrefl h

@[simp]
theorem edgeJoin_adj_inl_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} {u₁ u₂ : W} {a b : V} :
    (edgeJoin G H v₁ v₂ u₁ u₂).Adj (.inl a) (.inl b) ↔
      G.Adj a b ∨ (a ≠ b ∧ H.Adj u₁ u₂ ∧ ((a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁))) := by
  delta edgeJoin; rfl

@[simp]
theorem edgeJoin_adj_inl_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} {u₁ u₂ : W} {a : V} {b : {u : W // u ≠ u₁ ∧ u ≠ u₂}} :
    (edgeJoin G H v₁ v₂ u₁ u₂).Adj (.inl a) (.inr b) ↔
      (a = v₁ ∧ H.Adj u₁ b.1) ∨ (a = v₂ ∧ H.Adj u₂ b.1) := by
  delta edgeJoin; rfl

@[simp]
theorem edgeJoin_adj_inr_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} {u₁ u₂ : W} {a : {u : W // u ≠ u₁ ∧ u ≠ u₂}} {b : V} :
    (edgeJoin G H v₁ v₂ u₁ u₂).Adj (.inr a) (.inl b) ↔
      (b = v₁ ∧ H.Adj a.1 u₁) ∨ (b = v₂ ∧ H.Adj a.1 u₂) := by
  delta edgeJoin; rfl

@[simp]
theorem edgeJoin_adj_inr_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} {u₁ u₂ : W} {a b : {u : W // u ≠ u₁ ∧ u ≠ u₂}} :
    (edgeJoin G H v₁ v₂ u₁ u₂).Adj (.inr a) (.inr b) ↔ H.Adj a.1 b.1 := by
  delta edgeJoin; rfl

/-- When `H.Adj u₁ u₂ → G.Adj v₁ v₂`, `Sum.inl` embeds `G` into `edgeJoin G H v₁ v₂ u₁ u₂`. -/
def edgeJoin_leftEmbedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} {u₁ u₂ : W} (h : H.Adj u₁ u₂ → G.Adj v₁ v₂) :
    G ↪g edgeJoin G H v₁ v₂ u₁ u₂ where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by
    intro a b
    dsimp only [Function.Embedding.coeFn_mk]
    rw [edgeJoin_adj_inl_inl]
    refine ⟨?_, Or.inl⟩
    rintro (hab | ⟨_, hH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact hab
    · exact h hH
    · exact (h hH).symm

@[simp]
theorem edgeJoin_leftEmbedding_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} {u₁ u₂ : W} (h : H.Adj u₁ u₂ → G.Adj v₁ v₂) (v : V) :
    edgeJoin_leftEmbedding h v = .inl v := by
  delta edgeJoin_leftEmbedding; rfl

/-- Canonical embedding of `H` into `edgeJoin G H v₁ v₂ u₁ u₂` when `v₁ ≠ v₂`, `u₁ ≠ u₂`, and
`G.Adj v₁ v₂ → H.Adj u₁ u₂`. -/
def edgeJoin_rightEmbedding {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {v₁ v₂ : V} {u₁ u₂ : W}
    (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂) (h : G.Adj v₁ v₂ → H.Adj u₁ u₂) :
    H ↪g edgeJoin G H v₁ v₂ u₁ u₂ :=
  let f : W → V ⊕ {u : W // u ≠ u₁ ∧ u ≠ u₂} := fun u ↦
    if h₁ : u = u₁ then .inl v₁
    else if h₂ : u = u₂ then .inl v₂
    else .inr ⟨u, h₁, h₂⟩
  { toFun := f
    inj' := by
      intro a b hEq
      change f a = f b at hEq
      by_cases ha1 : a = u₁ <;> by_cases ha2 : a = u₂ <;>
        by_cases hb1 : b = u₁ <;> by_cases hb2 : b = u₂
      all_goals try exact absurd (ha1.symm.trans ha2) hu
      all_goals try exact absurd (hb1.symm.trans hb2) hu
      · exact ha1.trans hb1.symm
      · simp only [f, ha1, ↓reduceDIte, hb2, hu.symm, Sum.inl.injEq] at hEq
        exact absurd hEq hv
      · simp [f, ha1, hb1, hb2] at hEq
      · simp only [f, ha2, ↓reduceDIte, hb1, hu.symm, Sum.inl.injEq] at hEq
        exact absurd hEq.symm hv
      · exact ha2.trans hb2.symm
      · simp [f, ha2, hb1, hb2, hu.symm] at hEq
      · simp [f, ha1, ha2, hb1] at hEq
      · simp [f, ha1, ha2, hb2, hu.symm] at hEq
      · simp only [f, ha1, ha2, hb1, hb2, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at hEq
        exact hEq
    map_rel_iff' := by
      intro a b
      change (edgeJoin G H v₁ v₂ u₁ u₂).Adj (f a) (f b) ↔ H.Adj a b
      by_cases ha1 : a = u₁ <;> by_cases ha2 : a = u₂ <;>
        by_cases hb1 : b = u₁ <;> by_cases hb2 : b = u₂
      all_goals try exact absurd (ha1.symm.trans ha2) hu
      all_goals try exact absurd (hb1.symm.trans hb2) hu
      · simp [f, ha1, hb1]
      · rw [ha1, hb2]
        simp only [f, ↓reduceDIte, hu.symm, edgeJoin_adj_inl_inl]
        exact ⟨fun h' ↦ h'.elim h fun ⟨_, hH, _⟩ ↦ hH,
          fun hH ↦ Or.inr ⟨hv, hH, Or.inl ⟨trivial, trivial⟩⟩⟩
      · rw [ha1]
        simp only [f, ↓reduceDIte, hb1, hb2, edgeJoin_adj_inl_inr]
        exact ⟨fun h' ↦ h'.elim (fun ⟨_, hH⟩ ↦ hH) fun ⟨hEq, _⟩ ↦ absurd hEq hv,
          fun hH ↦ Or.inl ⟨trivial, hH⟩⟩
      · rw [ha2, hb1]
        simp only [f, ↓reduceDIte, hu.symm, edgeJoin_adj_inl_inl]
        exact ⟨fun h' ↦ h'.elim (fun hG ↦ (h hG.symm).symm) fun ⟨_, hH, _⟩ ↦ hH.symm,
          fun hH ↦ Or.inr ⟨hv.symm, hH.symm, Or.inr ⟨trivial, trivial⟩⟩⟩
      · simp [f, ha2, hb2, hu.symm]
      · rw [ha2]
        simp only [f, ↓reduceDIte, hu.symm, hb1, hb2, edgeJoin_adj_inl_inr]
        exact ⟨fun h' ↦ h'.elim (fun ⟨hEq, _⟩ ↦ absurd hEq.symm hv) fun ⟨_, hH⟩ ↦ hH,
          fun hH ↦ Or.inr ⟨trivial, hH⟩⟩
      · rw [hb1]
        simp only [f, ↓reduceDIte, ha1, ha2, edgeJoin_adj_inr_inl]
        exact ⟨fun h' ↦ h'.elim (fun ⟨_, hH⟩ ↦ hH) fun ⟨hEq, _⟩ ↦ absurd hEq hv,
          fun hH ↦ Or.inl ⟨trivial, hH⟩⟩
      · rw [hb2]
        simp only [f, ↓reduceDIte, ha1, ha2, hu.symm, edgeJoin_adj_inr_inl]
        exact ⟨fun h' ↦ h'.elim (fun ⟨hEq, _⟩ ↦ absurd hEq.symm hv) fun ⟨_, hH⟩ ↦ hH,
          fun hH ↦ Or.inr ⟨trivial, hH⟩⟩
      · simp [f, ha1, ha2, hb1, hb2] }

/-- Color-swapping lemma for edge joins (Lemma 4.3(ii)): applying two consecutive color swaps
to `cH` aligns `u₁ ↦ cG v₁` and `u₂ ↦ cG v₂` and produces a proper coloring of
`edgeJoin G H v₁ v₂ u₁ u₂`. -/
theorem edgeJoin_colorSwap {V W α : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {v₁ v₂ : V} {u₁ u₂ : W}
    (hG : G.Adj v₁ v₂) (hH : H.Adj u₁ u₂) (cG : G.Coloring α) (cH : H.Coloring α) :
    ∃ (cH' : H.Coloring α) (c : (edgeJoin G H v₁ v₂ u₁ u₂).Coloring α),
      cH' u₁ = cG v₁ ∧ cH' u₂ = cG v₂ ∧
        (∀ v : V, c (.inl v) = cG v) ∧
        (∀ u : {u : W // u ≠ u₁ ∧ u ≠ u₂}, c (.inr u) = cH' u.1) := by
  classical
  let σ₁ : α ≃ α := Equiv.swap (cH u₁) (cG v₁)
  let σ₂ : α ≃ α := Equiv.swap (σ₁ (cH u₂)) (cG v₂)
  let cH' : H.Coloring α := H.recolorOfEquiv (σ₁.trans σ₂) cH
  have hcH'_1 : cH' u₁ = cG v₁ := by
    have h1 : σ₁ (cH u₁) = cG v₁ := Equiv.swap_apply_left (cH u₁) (cG v₁)
    have hne1 : cG v₁ ≠ σ₁ (cH u₂) := h1 ▸ σ₁.injective.ne (cH.valid hH)
    have hne2 : cG v₁ ≠ cG v₂ := cG.valid hG
    rw [show cH' u₁ = σ₂ (σ₁ (cH u₁)) from rfl, h1]
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hcH'_2 : cH' u₂ = cG v₂ := by
    rw [show cH' u₂ = σ₂ (σ₁ (cH u₂)) from rfl]
    exact Equiv.swap_apply_left (σ₁ (cH u₂)) (cG v₂)
  let c : (edgeJoin G H v₁ v₂ u₁ u₂).Coloring α :=
    SimpleGraph.Coloring.mk (fun x ↦ match x with | .inl v => cG v | .inr u => cH' u.1)
      (by
        rintro (a | a) (b | b) hadj
        · rcases edgeJoin_adj_inl_inl.mp hadj with hGab | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact cG.valid hGab
          · exact cG.valid hG
          · exact cG.valid hG.symm
        · rcases edgeJoin_adj_inl_inr.mp hadj with ⟨rfl, hHu⟩ | ⟨rfl, hHu⟩
          · dsimp only; rw [← hcH'_1]; exact cH'.valid hHu
          · dsimp only; rw [← hcH'_2]; exact cH'.valid hHu
        · rcases edgeJoin_adj_inr_inl.mp hadj with ⟨rfl, hHu⟩ | ⟨rfl, hHu⟩
          · dsimp only; rw [← hcH'_1]; exact cH'.valid hHu
          · dsimp only; rw [← hcH'_2]; exact cH'.valid hHu
        · exact cH'.valid (edgeJoin_adj_inr_inr.mp hadj))
  exact ⟨cH', c, hcH'_1, hcH'_2, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- If `G.chromaticNumber ≤ H.chromaticNumber` for finite graphs and `G.Adj v₁ v₂`, `H.Adj u₁ u₂`,
then `(edgeJoin G H v₁ v₂ u₁ u₂).chromaticNumber = H.chromaticNumber`. -/
theorem chromaticNumber_edgeJoin_of_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} {u₁ u₂ : W} (hle : G.chromaticNumber ≤ H.chromaticNumber)
    [Finite V] [Finite W] (hG : G.Adj v₁ v₂) (hH : H.Adj u₁ u₂) :
    (edgeJoin G H v₁ v₂ u₁ u₂).chromaticNumber = H.chromaticNumber := by
  classical
  refine le_antisymm ?_
    (chromaticNumber_mono_of_hom (edgeJoin_rightEmbedding hG.ne hH.ne (fun _ ↦ hH)).toHom)
  have hH_fin := finite_chromaticNumber_ne_top H
  have hle_nat : G.chromaticNumber.toNat ≤ H.chromaticNumber.toNat :=
    ENat.toNat_le_toNat hle hH_fin
  obtain ⟨cG₀⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨cH⟩ := H.colorable_chromaticNumber_of_fintype
  let cG : G.Coloring (Fin H.chromaticNumber.toNat) :=
    G.recolorOfEmbedding ⟨Fin.castLE hle_nat, Fin.castLE_injective hle_nat⟩ cG₀
  obtain ⟨_, c, _, _, _, _⟩ := edgeJoin_colorSwap hG hH cG cH
  exact (Colorable.chromaticNumber_le ⟨c⟩).trans_eq (ENat.natCast_toNat hH_fin)

/-! ### Theorem 4.4: Multi-edge counterexample and `H`-treelike graphs -/

/-- Counterexample to the multi-edge `H`-gridlike claim of Theorem 4.4: merging two copies of `P₄`
along two distinct common edges `(0, 1)` and `(2, 3)` produces a `K₃`-containing graph with
chromatic number `3 ≠ 2 = χ(P₄)`. -/
theorem thm4_4_multiEdge_counterexample :
    let P₁ : SimpleGraph (Fin 4) := pathGraph 4
    let P₂ : SimpleGraph (Fin 4) := (pathGraph 4).comap (Equiv.swap 2 3)
    let G : SimpleGraph (Fin 4) := P₁ ⊔ P₂
    Nonempty (P₁ ≃g pathGraph 4) ∧ Nonempty (P₂ ≃g pathGraph 4) ∧
      P₁ ≤ G ∧ P₂ ≤ G ∧ P₁.Adj 0 1 ∧ P₂.Adj 0 1 ∧ P₁.Adj 2 3 ∧ P₂.Adj 2 3 ∧
      s((0 : Fin 4), 1) ≠ s((2 : Fin 4), 3) ∧
      G.chromaticNumber = 3 ∧ (pathGraph 4).chromaticNumber = 2 ∧
      G.chromaticNumber ≠ (pathGraph 4).chromaticNumber := by
  let P₁ : SimpleGraph (Fin 4) := pathGraph 4
  let P₂ : SimpleGraph (Fin 4) := (pathGraph 4).comap (Equiv.swap 2 3)
  let G : SimpleGraph (Fin 4) := P₁ ⊔ P₂
  have hG_chi : G.chromaticNumber = 3 := by
    refine le_antisymm ?_ ?_
    · let c : G.Coloring (Fin 3) :=
        SimpleGraph.Coloring.mk
          (fun v ↦ match v with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2)
          (by intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide)
      exact c.colorable.chromaticNumber_le
    · let f : Fin 3 → Fin 4 := fun i ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
      have hpw : Pairwise fun i j ↦ G.Adj (f i) (f j) := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      exact G.le_chromaticNumber_of_pairwise_adj (by simp) f hpw
  have hP4_chi : (pathGraph 4).chromaticNumber = 2 := chromaticNumber_pathGraph 4 (by omega)
  refine ⟨⟨Iso.refl⟩, ⟨Iso.comap (Equiv.swap 2 3) (pathGraph 4)⟩, le_sup_left, le_sup_right,
    by decide, by decide, by decide, by decide, by decide, hG_chi, hP4_chi, ?_⟩
  rw [hG_chi, hP4_chi]; decide

section HTreelike

universe u

/-- Join `G` (at `v₀`) and `H` (at `u₀`) via a path bridge `pathGraph (m + 2)` having `m`
internal vertices. -/
def pathJoin {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W)
    (v₀ : V) (u₀ : W) (m : ℕ) :
    SimpleGraph ((V ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) ⊕
      {u : W // u ≠ u₀}) :=
  vertexJoin
    (vertexJoin G ((pathGraph (m + 2)).comap ULift.down) v₀ (ULift.up 0))
    H
    (.inr ⟨ULift.up (Fin.last (m + 1)), by simp [Fin.ext_iff]⟩)
    u₀

theorem pathJoin_def {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W)
    (v₀ : V) (u₀ : W) (m : ℕ) :
    pathJoin G H v₀ u₀ m =
      vertexJoin
        (vertexJoin G ((pathGraph (m + 2)).comap ULift.down) v₀ (ULift.up 0))
        H
        (.inr ⟨ULift.up (Fin.last (m + 1)), by simp [Fin.ext_iff]⟩)
        u₀ := by
  delta pathJoin; rfl

/-- Inductive family of acyclic `H`-treelike graphs obtained from copies of `H` by single-vertex
joins (cloverlike), single-edge joins (single-edge gridlike / booklike), finite path bridges, and
graph isomorphisms. -/
inductive IsHTreelike {W : Type u} [Finite W] (H : SimpleGraph W) :
    ∀ {V : Type u}, SimpleGraph V → Prop where
  | base {V : Type u} (e : V ≃ W) : IsHTreelike H (H.comap e)
  | attachVertex {V : Type u} {G : SimpleGraph V} (hG : IsHTreelike H G)
      (v₀ : V) (u₀ : W) : IsHTreelike H (vertexJoin G H v₀ u₀)
  | attachEdge {V : Type u} {G : SimpleGraph V} (hG : IsHTreelike H G)
      {v₁ v₂ : V} {u₁ u₂ : W} (hv : G.Adj v₁ v₂) (hu : H.Adj u₁ u₂) :
      IsHTreelike H (edgeJoin G H v₁ v₂ u₁ u₂)
  | attachPath {V : Type u} {G : SimpleGraph V} (hG : IsHTreelike H G)
      (v₀ : V) (u₀ : W) (m : ℕ) : IsHTreelike H (pathJoin G H v₀ u₀ m)
  | iso {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      (hG₁ : IsHTreelike H G₁) (e : G₁ ≃g G₂) : IsHTreelike H G₂

private lemma chromaticNumber_pathJoin_aux {W V₁ : Type u} [Finite W] {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} (v₀ : V₁) (u₀ : W) (m : ℕ)
    (h1 : G₁.chromaticNumber = H.chromaticNumber) (hchi : 2 ≤ H.chromaticNumber)
    (hfin : Finite ((V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) ⊕
      {u : W // u ≠ u₀})) :
    (pathJoin G₁ H v₀ u₀ m).chromaticNumber = H.chromaticNumber := by
  have hfin' : Finite (V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) :=
    Finite.of_injective
      (Sum.inl : (V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) →
        (V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) ⊕ {u : W // u ≠ u₀})
      Sum.inl_injective
  have hfin1 : Finite V₁ :=
    Finite.of_injective
      (Sum.inl : V₁ → V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) Sum.inl_injective
  have hP_iso : (pathGraph (m + 2)).comap ULift.down ≃g pathGraph (m + 2) :=
    Iso.comap Equiv.ulift (pathGraph (m + 2))
  have hP_chi : ((pathGraph (m + 2)).comap ULift.down :
      SimpleGraph (ULift.{u} (Fin (m + 2)))).chromaticNumber = 2 := by
    have heq : ((pathGraph (m + 2)).comap ULift.down :
        SimpleGraph (ULift.{u} (Fin (m + 2)))).chromaticNumber =
        (pathGraph (m + 2)).chromaticNumber :=
      le_antisymm
        (chromaticNumber_mono_of_hom hP_iso.toHom)
        (chromaticNumber_mono_of_hom hP_iso.symm.toHom)
    rw [heq]
    exact chromaticNumber_pathGraph (m + 2) (by omega)
  have hleP : ((pathGraph (m + 2)).comap ULift.down :
      SimpleGraph (ULift.{u} (Fin (m + 2)))).chromaticNumber ≤ G₁.chromaticNumber := by
    rw [hP_chi, h1]; exact hchi
  have hmid : (vertexJoin G₁ ((pathGraph (m + 2)).comap ULift.down)
      v₀ (ULift.up 0)).chromaticNumber = G₁.chromaticNumber :=
    chromaticNumber_vertexJoin_of_ge v₀ (ULift.up 0) hleP
  have hle_mid : (vertexJoin G₁ ((pathGraph (m + 2)).comap ULift.down)
      v₀ (ULift.up 0)).chromaticNumber ≤ H.chromaticNumber := by rw [hmid, h1]
  rw [pathJoin_def]
  exact chromaticNumber_vertexJoin_of_le _ u₀ hle_mid

/-- Every `H`-treelike finite graph with `2 ≤ H.chromaticNumber` has chromatic number equal to
`H.chromaticNumber` (Theorem 4.4 sharp inductive form). -/
theorem chromaticNumber_eq_of_isHTreelike {W : Type u} [Finite W] {H : SimpleGraph W}
    {V : Type u} {G : SimpleGraph V} [Finite V] (hG : IsHTreelike H G)
    (hchi : 2 ≤ H.chromaticNumber) : G.chromaticNumber = H.chromaticNumber := by
  suffices h : ∀ {V : Type u} {G : SimpleGraph V},
      IsHTreelike H G → Finite V → G.chromaticNumber = H.chromaticNumber from
    h hG ‹Finite V›
  intro V' G' hG' hfin
  induction hG' with
  | base e =>
    have iso : H.comap e ≃g H := Iso.comap e H
    exact le_antisymm
      (chromaticNumber_mono_of_hom iso.toHom)
      (chromaticNumber_mono_of_hom iso.symm.toHom)
  | @attachVertex V₁ G₁ _ v₀ u₀ ih =>
    have hfin1 : Finite V₁ :=
      Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ {u : W // u ≠ u₀}) Sum.inl_injective
    exact chromaticNumber_vertexJoin_of_le v₀ u₀ (le_of_eq (ih hfin1))
  | @attachEdge V₁ G₁ _ v₁ v₂ u₁ u₂ hv hu ih =>
    have hfin1 : Finite V₁ :=
      Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ {u : W // u ≠ u₁ ∧ u ≠ u₂}) Sum.inl_injective
    exact chromaticNumber_edgeJoin_of_le (le_of_eq (ih hfin1)) hv hu
  | @attachPath V₁ G₁ _ v₀ u₀ m ih =>
    have hfin' : Finite (V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) :=
      Finite.of_injective
        (Sum.inl : _ → (V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) ⊕
          {u : W // u ≠ u₀})
        Sum.inl_injective
    have hfin1 : Finite V₁ :=
      Finite.of_injective
        (Sum.inl : V₁ → V₁ ⊕ {x : ULift.{u} (Fin (m + 2)) // x ≠ ULift.up 0}) Sum.inl_injective
    exact chromaticNumber_pathJoin_aux v₀ u₀ m (ih hfin1) hchi hfin
  | @iso V₁ V₂ G₁ G₂ _ e ih =>
    have hfin1 : Finite V₁ := Finite.of_equiv _ e.toEquiv.symm
    rw [← ih hfin1]
    exact le_antisymm
      (chromaticNumber_mono_of_hom e.symm.toHom)
      (chromaticNumber_mono_of_hom e.toHom)

/-- Non-vacuity witness for `IsHTreelike`: concrete cloverlike (`cycleGraph 3`), booklike
(`pathGraph 4`), and path-bridged (`cycleGraph 3` and `pathGraph 4`) graphs satisfying
`IsHTreelike` with preserved chromatic numbers. -/
theorem isHTreelike_nonvacuity :
    (∃ (V₁ : Type) (G₁ : SimpleGraph V₁) (_ : Finite V₁),
      IsHTreelike (cycleGraph 3) G₁ ∧ G₁.chromaticNumber = 3) ∧
      (∃ (V₂ : Type) (G₂ : SimpleGraph V₂) (_ : Finite V₂),
        IsHTreelike (pathGraph 4) G₂ ∧ G₂.chromaticNumber = 2) ∧
      (∃ (V₃ : Type) (G₃ : SimpleGraph V₃) (_ : Finite V₃),
        IsHTreelike (cycleGraph 3) G₃ ∧ G₃.chromaticNumber = 3) ∧
      (∃ (V₄ : Type) (G₄ : SimpleGraph V₄) (_ : Finite V₄),
        IsHTreelike (pathGraph 4) G₄ ∧ G₄.chromaticNumber = 2) := by
  have hC3_chi : (cycleGraph 3).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 3 (by omega) (by decide)
  have hP4_chi : (pathGraph 4).chromaticNumber = 2 := chromaticNumber_pathGraph 4 (by omega)
  have hC3_base : IsHTreelike (cycleGraph 3) (cycleGraph 3) :=
    IsHTreelike.base (Equiv.refl (Fin 3))
  have hP4_base : IsHTreelike (pathGraph 4) (pathGraph 4) := IsHTreelike.base (Equiv.refl (Fin 4))
  let clover1 := vertexJoin (cycleGraph 3) (cycleGraph 3) 0 0
  let clover2 := vertexJoin clover1 (cycleGraph 3) (.inl 0) 0
  have h_clover : IsHTreelike (cycleGraph 3) clover2 :=
    (hC3_base.attachVertex 0 0).attachVertex (.inl 0) 0
  have h_clover_chi : clover2.chromaticNumber = 3 := by
    rw [chromaticNumber_eq_of_isHTreelike h_clover (by rw [hC3_chi]; decide), hC3_chi]
  have hP4_01 : (pathGraph 4).Adj 0 1 := by decide
  let book1 := edgeJoin (pathGraph 4) (pathGraph 4) 0 1 0 1
  let book2 := edgeJoin book1 (pathGraph 4) (.inl 0) (.inl 1) 0 1
  have h_book : IsHTreelike (pathGraph 4) book2 :=
    (hP4_base.attachEdge hP4_01 hP4_01).attachEdge
      (edgeJoin_adj_inl_inl.mpr (Or.inl hP4_01)) hP4_01
  have h_book_chi : book2.chromaticNumber = 2 := by
    rw [chromaticNumber_eq_of_isHTreelike h_book (by rw [hP4_chi]), hP4_chi]
  let bridgedC3 := pathJoin (cycleGraph 3) (cycleGraph 3) 0 0 1
  have h_bridgedC3 : IsHTreelike (cycleGraph 3) bridgedC3 := hC3_base.attachPath 0 0 1
  have h_bridgedC3_chi : bridgedC3.chromaticNumber = 3 := by
    rw [chromaticNumber_eq_of_isHTreelike h_bridgedC3 (by rw [hC3_chi]; decide), hC3_chi]
  let bridgedP4 := pathJoin (pathGraph 4) (pathGraph 4) 3 0 2
  have h_bridgedP4 : IsHTreelike (pathGraph 4) bridgedP4 := hP4_base.attachPath 3 0 2
  have h_bridgedP4_chi : bridgedP4.chromaticNumber = 2 := by
    rw [chromaticNumber_eq_of_isHTreelike h_bridgedP4 (by rw [hP4_chi]), hP4_chi]
  refine ⟨⟨_, clover2, ?_, h_clover, h_clover_chi⟩, ⟨_, book2, ?_, h_book, h_book_chi⟩,
    ⟨_, bridgedC3, ?_, h_bridgedC3, h_bridgedC3_chi⟩,
    ⟨_, bridgedP4, ?_, h_bridgedP4, h_bridgedP4_chi⟩⟩
  all_goals exact inferInstance

end HTreelike

end

end Papers.arxiv_1602_03735
