module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Boutiche, "Some Aspects of
   the Wiener Index for Sun Graphs", arXiv:1603.06099v1, https://arxiv.org/abs/1603.06099v1.
   Original paper copyright (c) 2016 Mohamed Amine Boutiche, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex

/-!
# Sun Graphs, Generalized Distance-Pair Counts, and Exact Wiener and Polarity Indices

This module formalizes Sections 1 and 2 (together with the generalized distance-pair count
definition of Section 3) of Mohamed Amine Boutiche, *"Some Aspects of the Wiener Index for Sun
Graphs"* (`arXiv:1603.06099`, `arXiv:1603.06099v1`), under standard Lean axioms.

We define the generalized distance-pair count `distPairCount G d` ($W_d(G)$) counting unordered
pairs of distinct vertices at extended shortest-path distance `d`, the Wiener polarity index
`wienerPolarityIndex G` ($W_P(G) = W_3(G)$), the canonical $k$-sun graph `sunGraph k` on
`Fin k ⊕ Fin k`, and the isomorphism-invariant predicates `IsKSunGraph k G` and `IsSunGraph G`.
We prove the structural clique-independent-set characterization of $k$-sun graphs, compute all
pairwise distances, vertex degrees, diameters, vertex transmissions, and distance-pair counts
$W_1, W_2, W_3$, and establish the closed-form formulas $W(G) = k(4k - 5)$ and
$W_P(G) = k(k - 3) / 2$ for every $k$-sun graph ($k \ge 3$).

## Main declarations

* `Papers.arxiv_1603_06099.distPairCount`, `Papers.arxiv_1603_06099.distPairCount_zero`,
  `Papers.arxiv_1603_06099.distPairCount_eq_card_sym2_edist`,
  `Papers.arxiv_1603_06099.distPairCount_eq_card_sym2_dist`,
  `Papers.arxiv_1603_06099.two_mul_distPairCount`, `Papers.arxiv_1603_06099.distPairCount_one`,
  `Papers.arxiv_1603_06099.distPairCount_eq_zero_of_card_le`,
  `Papers.arxiv_1603_06099.distPairCount_congr_iso`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_sum_sym2_univ`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_sum_sym2`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_sum_Icc_card_mul_distPairCount`,
  `Papers.arxiv_1603_06099.two_mul_sum_distPairCount_Icc_of_ediam_le`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_sum_mul_distPairCount_of_ediam_le`,
  `Papers.arxiv_1603_06099.sum_distPairCount_Icc_diam`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_sum_mul_distPairCount`:
  generalized distance-pair counts $W_d(G)$ and distance-layer decompositions of $\binom{|V|}{2}$
  and $W(G)$.
* `Papers.arxiv_1603_06099.wienerPolarityIndex`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_card_sym2_dist`,
  `Papers.arxiv_1603_06099.two_mul_wienerPolarityIndex`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_zero_of_ediam_le_two`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_congr_iso`:
  Wiener polarity index $W_P(G) = W_3(G)$.
* `Papers.arxiv_1603_06099.sunGraph`, `Papers.arxiv_1603_06099.instDecidableRelSunGraphAdj`,
  `Papers.arxiv_1603_06099.IsKSunGraph`,
  `Papers.arxiv_1603_06099.isKSunGraph_iff_exists_clique_indep`,
  `Papers.arxiv_1603_06099.IsSunGraph`:
  canonical $k$-sun graph and isomorphism-invariant sun-graph predicates.
* `Papers.arxiv_1603_06099.dist_sunGraph_inl_inl`,
  `Papers.arxiv_1603_06099.dist_sunGraph_inr_inl`,
  `Papers.arxiv_1603_06099.dist_sunGraph_inr_inr`,
  `Papers.arxiv_1603_06099.connected_sunGraph`, `Papers.arxiv_1603_06099.ediam_sunGraph_three`,
  `Papers.arxiv_1603_06099.ediam_sunGraph_of_four_le`,
  `Papers.arxiv_1603_06099.transmission_sunGraph_inr`,
  `Papers.arxiv_1603_06099.transmission_sunGraph_inl`:
  exact metric structure and vertex transmissions of $k$-sun graphs.
* `Papers.arxiv_1603_06099.wienerIndex_sunGraph`,
  `Papers.arxiv_1603_06099.IsKSunGraph.wienerIndex_eq`,
  `Papers.arxiv_1603_06099.IsKSunGraph.wienerIndex_real_eq`,
  `Papers.arxiv_1603_06099.distPairCount_sunGraph_one`,
  `Papers.arxiv_1603_06099.distPairCount_sunGraph_two`,
  `Papers.arxiv_1603_06099.distPairCount_sunGraph_three`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_sunGraph`,
  `Papers.arxiv_1603_06099.IsKSunGraph.wienerPolarityIndex_eq`,
  `Papers.arxiv_1603_06099.IsKSunGraph.wienerPolarityIndex_real_eq`:
  exact Wiener index $k(4k - 5)$, distance-pair counts, and Wiener polarity index $k(k - 3)/2$.

## Source correspondence

`main.tex` (`arXiv:1603.06099`, `arXiv:1603.06099v1`):
* Section 1, lines 86–98 (unordered-pair Wiener index and Wiener polarity index $W_P(G)$):
  `wienerIndex_eq_sum_sym2_univ`, `wienerIndex_eq_sum_sym2`, `wienerPolarityIndex`,
  `wienerPolarityIndex_eq_card_sym2_dist`.
* Section 1, lines 108–174 and Figure 1 ($k$-sun graph definition and $5$-sun illustration):
  `sunGraph`, `sunGraph_adj_inr_inl_of_succ_lt`, `sunGraph_adj_inr_last_inl`, `IsKSunGraph`,
  `isKSunGraph_iff_exists_clique_indep`, `IsSunGraph`, `sunGraph_five_benchmark`.
* Section 2, Theorem 1, lines 194–221 ($W(G) = k(4k - 5)$ and vertex transmissions $5k - 7$,
  $3k - 3$): `transmission_sunGraph_inr`, `transmission_sunGraph_inl`, `wienerIndex_sunGraph`,
  `IsKSunGraph.wienerIndex_eq`, `IsKSunGraph.wienerIndex_real_eq`.
* Section 2, Theorem 2, lines 223–253 ($W_P(G) = k(k - 3)/2$): `wienerPolarityIndex_sunGraph`,
  `IsKSunGraph.wienerPolarityIndex_eq`, `IsKSunGraph.wienerPolarityIndex_real_eq`.
* Section 3, lines 269–276 ($W_d(G)$ and distance-layer expansion of $W(G)$):
  `distPairCount`, `distPairCount_eq_zero_of_card_le`, `sum_distPairCount_Icc_diam`,
  `wienerIndex_eq_sum_mul_distPairCount`, `wienerIndex_eq_sum_Icc_card_mul_distPairCount`.

## Formalization notes

* In Section 3 of `arXiv:1603.06099v1` (`main.tex`, line 276), the displayed formula writes
  $W(G) = \sum_{d=1}^{\mathrm{diam}(G)} W_d(G)$, omitting the distance weight $d$ inside the
  summand. The unweighted sum counts all unordered pairs of distinct vertices and equals
  $|V|(|V| - 1)/2$ (`sum_distPairCount_Icc_diam`), whereas the weighted sum
  $W(G) = \sum_{d=1}^{\mathrm{diam}(G)} d \, W_d(G)$ holds for every finite connected graph
  (`wienerIndex_eq_sum_mul_distPairCount`); `wienerIndex_sunGraph_three_ne_sum_distPairCount`
  witnesses the discrepancy on `sunGraph 3` ($21 \ne 15$).
-/

public section

open scoped Finset

namespace Papers.arxiv_1603_06099

/-! ### 1. Generalized Distance-Pair Counts and Wiener Polarity Index -/

section DistPairCount

variable {V W : Type*}

/-- The generalized distance-pair count `W_d(G)` of a finite simple graph `G`, counting unordered
pairs of distinct vertices `{u, v}` whose extended shortest-path distance `G.edist u v` equals
`(d : ℕ∞)`. Guarding `d ≠ 0` excludes diagonal pairs (`G.edist u u = 0`) without requiring
`[DecidableEq V]`, while `G.edist` excludes unreachable pairs (`⊤`). -/
noncomputable def distPairCount [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℕ :=
  #(Finset.univ.filter fun e : Sym2 V ↦
    d ≠ 0 ∧ Sym2.lift ⟨G.edist, fun _ _ ↦ G.edist_comm⟩ e = (d : ℕ∞))

/-- Definitional unfolding of `distPairCount`. -/
theorem distPairCount_def [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    distPairCount G d =
      #(Finset.univ.filter fun e : Sym2 V ↦
        d ≠ 0 ∧ Sym2.lift ⟨G.edist, fun _ _ ↦ G.edist_comm⟩ e = (d : ℕ∞)) := by rfl

/-- Equivalent unordered-pair characterization of `distPairCount G d` explicitly excluding diagonal
elements of `Sym2 V`. -/
theorem distPairCount_eq_card_sym2_edist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) :
    distPairCount G d =
      #(Finset.univ.filter fun e : Sym2 V ↦
        ¬ e.IsDiag ∧ Sym2.lift ⟨G.edist, fun _ _ ↦ G.edist_comm⟩ e = (d : ℕ∞)) := by
  rw [distPairCount_def]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.lift_mk]
    refine ⟨fun ⟨hd, hed⟩ ↦ ⟨fun h ↦ ?_, hed⟩, fun ⟨hne, hed⟩ ↦ ⟨fun h0 ↦ ?_, hed⟩⟩
    · subst h; simp at hed; exact hd (Nat.cast_eq_zero.mp hed.symm)
    · subst h0; exact hne (G.edist_eq_zero_iff.mp hed)

/-- No unordered pair of distinct vertices has extended shortest-path distance `0`. -/
@[simp, grind =]
theorem distPairCount_zero [Fintype V] (G : SimpleGraph V) : distPairCount G 0 = 0 := by
  simp [distPairCount_def]

private lemma edist_eq_natCast_iff_dist_eq {G : SimpleGraph V} {u v : V} {d : ℕ} (hd : 1 ≤ d) :
    G.edist u v = (d : ℕ∞) ↔ G.dist u v = d := by
  constructor
  · intro hed
    have hr : G.Reachable u v :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (hed ▸ ENat.natCast_ne_top d)
    exact Nat.cast_injective (hr.coe_dist_eq_edist.trans hed)
  · intro hdist
    have hr : G.Reachable u v := by
      by_contra hnr
      have hz : G.dist u v = 0 := SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (.inr hnr)
      omega
    exact hr.coe_dist_eq_edist.symm.trans (congrArg Nat.cast hdist)

/-- For `1 ≤ d`, `distPairCount G d` equals the number of unordered vertex pairs `e : Sym2 V`
whose `ℕ`-valued shortest-path distance `G.dist` equals `d`. -/
theorem distPairCount_eq_card_sym2_dist [Fintype V] (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) :
    distPairCount G d =
      #(Finset.univ.filter fun e : Sym2 V ↦
        Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ e = d) := by
  have hd0 : d ≠ 0 := by omega
  rw [distPairCount_def]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk, hd0, ne_eq,
      not_false_eq_true]
    exact edist_eq_natCast_iff_dist_eq hd

private lemma offDiag_fiber_sym2 [Fintype V] [DecidableEq V] {a b : V} (hne : a ≠ b) :
    ((Finset.univ : Finset V).offDiag.filter fun p ↦ s(p.1, p.2) = s(a, b)) =
      {(a, b), (b, a)} := by
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
  exact ⟨And.right, fun h ↦
    ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm], h⟩⟩

/-- For `1 ≤ d`, twice `distPairCount G d` equals the number of ordered vertex pairs `(u, v)` at
shortest-path distance `d`. -/
theorem two_mul_distPairCount [Fintype V] (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) :
    2 * distPairCount G d = #(Finset.univ.filter fun p : V × V ↦ G.dist p.1 p.2 = d) := by
  classical
  rw [distPairCount_eq_card_sym2_dist G hd]
  let S : Finset (Sym2 V) :=
    Finset.univ.filter fun e : Sym2 V ↦ Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ e = d
  let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.dist p.1 p.2 = d
  change 2 * #S = #P
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ S := fun ⟨u, v⟩ hp ↦ by
    simpa only [P, S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk] using hp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ S, #(P.filter fun p ↦ s(p.1, p.2) = e) = 2 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.dist a b = d := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk] using he
      have hne : a ≠ b := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at hab; omega
      have heq : (P.filter fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        rw [← offDiag_fiber_sym2 hne]
        ext ⟨u, v⟩
        simp only [P, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Sym2.eq_iff]
        refine ⟨fun ⟨huv, hs⟩ ↦ ⟨fun h ↦ by subst h; rw [SimpleGraph.dist_self] at huv; omega, hs⟩,
          fun ⟨_, hs⟩ ↦ ⟨?_, hs⟩⟩
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact G.dist_comm.trans hab
      rw [heq, Finset.card_pair (by simp [hne])]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The number of unordered vertex pairs at distance `1` equals `#G.edgeFinset`. -/
theorem distPairCount_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    distPairCount G 1 = #G.edgeFinset := by
  rw [distPairCount_eq_card_sym2_dist G le_rfl]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [SimpleGraph.dist_eq_one_iff_adj]

/-- If `(d : ℕ∞)` strictly exceeds the extended diameter `G.ediam`, then `distPairCount G d = 0`. -/
theorem distPairCount_eq_zero_of_ediam_lt [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : G.ediam < d) : distPairCount G d = 0 := by
  rw [distPairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  induction e using Sym2.ind with
  | _ u v => rintro ⟨_, hed⟩; exact not_lt_of_ge (hed ▸ SimpleGraph.edist_le_ediam) hd

private lemma ediam_eq_coe_diam_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.ediam = (G.diam : ℕ∞) := by
  cases nonempty_fintype V
  have hbound : G.ediam ≤ ∑ u : V, ∑ v : V, (G.dist u v : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [← (hG u v).coe_dist_eq_edist]
    refine (Finset.single_le_sum (f := fun w ↦ (G.dist u w : ℕ∞)) (fun _ _ ↦ bot_le)
      (Finset.mem_univ v)).trans ?_
    exact Finset.single_le_sum (f := fun x ↦ ∑ w : V, (G.dist x w : ℕ∞)) (fun _ _ ↦ bot_le)
      (Finset.mem_univ u)
  have hcast : (∑ u : V, ∑ v : V, (G.dist u v : ℕ∞)) =
      ((∑ u : V, ∑ v : V, G.dist u v : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast] at hbound
  exact (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbound)).symm

/-- In a connected finite simple graph `G`, `distPairCount G d = 0` whenever `G.diam < d`. -/
theorem distPairCount_eq_zero_of_diam_lt [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {d : ℕ} (hd : G.diam < d) : distPairCount G d = 0 := by
  refine distPairCount_eq_zero_of_ediam_lt ?_
  rw [ediam_eq_coe_diam_of_connected hG]
  exact_mod_cast hd

private lemma dist_lt_card_of_ne_zero [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.dist u v ≠ 0) : G.dist u v < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := (SimpleGraph.Reachable.of_dist_ne_zero h).exists_path_of_dist
  exact hlen ▸ hp.length_lt

/-- No unordered pair of vertices in a finite simple graph `G` has shortest-path distance `d`
when `|V| ≤ d`. -/
theorem distPairCount_eq_zero_of_card_le [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hd : Fintype.card V ≤ d) : distPairCount G d = 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact distPairCount_zero G
  · have hd1 : 1 ≤ d := by omega
    rw [distPairCount_eq_card_sym2_dist G hd1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      intro hdist
      have hlt : G.dist u v < Fintype.card V := dist_lt_card_of_ne_zero (by omega)
      omega

/-- Graph isomorphisms preserve `distPairCount`. -/
theorem distPairCount_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) : distPairCount G d = distPairCount H d := by
  rw [distPairCount_def, distPairCount_def]
  refine Finset.card_bij (fun z _ ↦ Sym2.map e z) ?_ ?_ ?_
  · intro z hz
    induction z using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk, Sym2.lift_mk] at hz ⊢
      rwa [e.edist_eq u v]
  · intro _ _ _ _ h
    exact Sym2.map.injective e.injective h
  · intro w hw
    refine ⟨Sym2.map e.symm w, ?_, ?_⟩
    · induction w using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk, Sym2.lift_mk] at hw ⊢
        rwa [e.symm.edist_eq u v]
    · induction w using Sym2.ind with
      | _ u v => simp [e.apply_symm_apply]

/-- Unordered-pair formulation of `SimpleGraph.wienerIndex` as the sum of `G.dist u v` over all
non-diagonal unordered pairs `e : Sym2 V`. -/
theorem wienerIndex_eq_sum_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.wienerIndex =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ e := by
  let f : Sym2 V → ℕ := Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩
  let S : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag
  change G.wienerIndex = ∑ e ∈ S, f e
  have h2 : 2 * ∑ e ∈ S, f e = ∑ u : V, G.transmission u := by
    simp_rw [SimpleGraph.transmission_def]
    rw [Finset.mul_sum, ← Fintype.sum_prod_type', ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    have hdiag0 : ∑ p ∈ (Finset.univ : Finset V).diag, G.dist p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_diag.mp hp).2]
    rw [hdiag0, zero_add]
    have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag, s(p.1, p.2) ∈ S := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_isDiag_mk_of_mem_offDiag hp⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
      rw [offDiag_fiber_sym2 hne, Finset.sum_pair (by simp [hne])]
      simp [f, two_mul, G.dist_comm]
  have hw := G.two_mul_wienerIndex
  omega

/-- Unordered-pair formulation of `SimpleGraph.wienerIndex` summing over all `e : Sym2 V` (where
diagonal pairs contribute `G.dist u u = 0`), requiring no `[DecidableEq V]` assumption. -/
theorem wienerIndex_eq_sum_sym2_univ [Fintype V] (G : SimpleGraph V) :
    G.wienerIndex = ∑ e : Sym2 V, Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ e := by
  classical
  rw [wienerIndex_eq_sum_sym2 G]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hnot ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not,
      Sym2.mk_isDiag_iff] at hnot
    subst hnot
    simp

/-- For every finite simple graph `G`, the Wiener index equals the distance-weighted sum
`∑ d ∈ Finset.Icc 1 (Fintype.card V), d * distPairCount G d`. -/
theorem wienerIndex_eq_sum_Icc_card_mul_distPairCount [Fintype V] (G : SimpleGraph V) :
    G.wienerIndex = ∑ d ∈ Finset.Icc 1 (Fintype.card V), d * distPairCount G d := by
  let f : Sym2 V → ℕ := Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩
  rw [wienerIndex_eq_sum_sym2_univ G]
  change ∑ e ∈ Finset.univ, f e = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ f e = 0) f]
  have hz : ∑ e ∈ Finset.univ.filter (fun e ↦ f e = 0), f e = 0 :=
    Finset.sum_eq_zero fun _ he ↦ (Finset.mem_filter.mp he).2
  rw [hz, zero_add]
  have hmaps : ∀ e ∈ Finset.univ.filter (fun e ↦ ¬ f e = 0),
      f e ∈ Finset.Icc 1 (Fintype.card V) := fun e he ↦ by
    have hne : f e ≠ 0 := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      change G.dist u v ≠ 0 at hne
      have hlt := dist_lt_card_of_ne_zero hne
      change G.dist u v ∈ Finset.Icc 1 (Fintype.card V)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_congr rfl fun _ he ↦ (Finset.mem_filter.mp he).2, Finset.sum_const, smul_eq_mul,
    mul_comm, distPairCount_eq_card_sym2_dist G hd1]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
  exact ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩

private lemma dist_mem_Icc_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) {p : V × V} (hp : p ∈ (Finset.univ : Finset V).offDiag) :
    G.dist p.1 p.2 ∈ Finset.Icc 1 D := by
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hed : G.edist p.1 p.2 ≤ (D : ℕ∞) := SimpleGraph.edist_le_ediam.trans hD
  have hr : G.Reachable p.1 p.2 :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top D) hed)
  have hle : G.dist p.1 p.2 ≤ D := by rw [← hr.coe_dist_eq_edist] at hed; exact_mod_cast hed
  exact Finset.mem_Icc.mpr ⟨hr.pos_dist_of_ne hne, hle⟩

private lemma offDiag_filter_dist_eq [Fintype V] (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.univ : Finset V).offDiag.filter fun p ↦ G.dist p.1 p.2 = d) =
      Finset.univ.filter fun p : V × V ↦ G.dist p.1 p.2 = d := by
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
  refine ⟨And.right, fun h ↦ ⟨fun heq ↦ by subst heq; rw [SimpleGraph.dist_self] at h; omega, h⟩⟩

/-- For any `D : ℕ` bounding the extended diameter `G.ediam ≤ D`, twice the sum of
`distPairCount G d` over `1 ≤ d ≤ D` equals `|V| * (|V| - 1)`. -/
theorem two_mul_sum_distPairCount_Icc_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) :
    2 * ∑ d ∈ Finset.Icc 1 D, distPairCount G d = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hcard : #(Finset.univ : Finset V).offDiag = Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  rw [Finset.mul_sum, ← hcard,
    Finset.card_eq_sum_card_fiberwise fun _ hp ↦ dist_mem_Icc_of_ediam_le hD hp]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [two_mul_distPairCount G hd1, offDiag_filter_dist_eq G hd1]

/-- For any `D : ℕ` with `G.ediam ≤ D`, the Wiener index equals the distance-weighted sum
`∑ d ∈ Finset.Icc 1 D, d * distPairCount G d`. -/
theorem wienerIndex_eq_sum_mul_distPairCount_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) :
    G.wienerIndex = ∑ d ∈ Finset.Icc 1 D, d * distPairCount G d := by
  classical
  have h2w : 2 * G.wienerIndex = 2 * ∑ d ∈ Finset.Icc 1 D, d * distPairCount G d := by
    rw [G.two_mul_wienerIndex]
    simp_rw [SimpleGraph.transmission_def]
    rw [← Fintype.sum_prod_type', ← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    have hdiag0 : ∑ p ∈ (Finset.univ : Finset V).diag, G.dist p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_diag.mp hp).2]
    rw [hdiag0, zero_add,
      ← Finset.sum_fiberwise_of_maps_to fun _ hp ↦ dist_mem_Icc_of_ediam_le hD hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2, Finset.sum_const, smul_eq_mul,
      offDiag_filter_dist_eq G hd1, ← two_mul_distPairCount G hd1]
    ring
  omega

/-- In a connected finite simple graph `G`, twice the sum of `distPairCount G d` over
`1 ≤ d ≤ G.diam` equals `|V| * (|V| - 1)`. -/
theorem two_mul_sum_distPairCount_Icc_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    2 * ∑ d ∈ Finset.Icc 1 G.diam, distPairCount G d = Fintype.card V * (Fintype.card V - 1) :=
  two_mul_sum_distPairCount_Icc_of_ediam_le (ediam_eq_coe_diam_of_connected hG).le

/-- In a connected finite simple graph `G`, the sum of `distPairCount G d` over `1 ≤ d ≤ G.diam`
equals `|V| * (|V| - 1) / 2`. -/
theorem sum_distPairCount_Icc_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∑ d ∈ Finset.Icc 1 G.diam, distPairCount G d = Fintype.card V * (Fintype.card V - 1) / 2 := by
  have h := two_mul_sum_distPairCount_Icc_diam hG; omega

/-- In a connected finite simple graph `G`, the Wiener index equals the distance-weighted sum
`∑ d ∈ Finset.Icc 1 G.diam, d * distPairCount G d`. -/
theorem wienerIndex_eq_sum_mul_distPairCount [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.wienerIndex = ∑ d ∈ Finset.Icc 1 G.diam, d * distPairCount G d :=
  wienerIndex_eq_sum_mul_distPairCount_of_ediam_le (ediam_eq_coe_diam_of_connected hG).le

/-- The *Wiener polarity index* `W_P(G)` of a finite simple graph `G`, defined as the number of
unordered pairs of vertices `{u, v}` at shortest-path distance `3`. -/
noncomputable def wienerPolarityIndex [Fintype V] (G : SimpleGraph V) : ℕ :=
  distPairCount G 3

/-- Definitional unfolding of `wienerPolarityIndex`. -/
theorem wienerPolarityIndex_def [Fintype V] (G : SimpleGraph V) :
    wienerPolarityIndex G = distPairCount G 3 := by rfl

/-- Characterization of `wienerPolarityIndex G` as the number of unordered pairs `e : Sym2 V` at
`ℕ`-valued distance `3`. -/
theorem wienerPolarityIndex_eq_card_sym2_dist [Fintype V] (G : SimpleGraph V) :
    wienerPolarityIndex G =
      #(Finset.univ.filter fun e : Sym2 V ↦
        Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ e = 3) := by
  rw [wienerPolarityIndex_def, distPairCount_eq_card_sym2_dist G (by decide)]

/-- Twice `wienerPolarityIndex G` equals the number of ordered vertex pairs `(u, v)` at
shortest-path distance `3`. -/
theorem two_mul_wienerPolarityIndex [Fintype V] (G : SimpleGraph V) :
    2 * wienerPolarityIndex G = #(Finset.univ.filter fun p : V × V ↦ G.dist p.1 p.2 = 3) := by
  rw [wienerPolarityIndex_def, two_mul_distPairCount G (by decide)]

/-- Every finite simple graph of extended diameter at most `2` has Wiener polarity index `0`. -/
theorem wienerPolarityIndex_eq_zero_of_ediam_le_two [Fintype V] {G : SimpleGraph V}
    (h : G.ediam ≤ 2) : wienerPolarityIndex G = 0 := by
  rw [wienerPolarityIndex_def]
  exact distPairCount_eq_zero_of_ediam_lt (lt_of_le_of_lt h (by decide))

/-- Graph isomorphisms preserve `wienerPolarityIndex`. -/
theorem wienerPolarityIndex_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : wienerPolarityIndex G = wienerPolarityIndex H := by
  rw [wienerPolarityIndex_def, wienerPolarityIndex_def]
  exact distPairCount_congr_iso e 3

end DistPairCount

/-! ### 2. Canonical `k`-Sun Graph and Isomorphism-Invariant Sun-Graph Predicates -/

section SunGraph

variable {V W : Type*}

/-- The canonical `k`-sun graph on `Fin k ⊕ Fin k`, where `Sum.inl` indexes a `k`-clique and
`Sum.inr` indexes a `k`-independent set, with each independent vertex `.inr i` adjacent to the
clique vertices `.inl j` satisfying `j = i ∨ j.val = (i.val + 1) % k`. -/
@[expose]
def sunGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inr _, .inr _ => False
    | .inr i, .inl j => j = i ∨ j.val = (i.val + 1) % k
    | .inl j, .inr i => j = i ∨ j.val = (i.val + 1) % k
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (i | i) <;> simp⟩

/-- Computable decidability of adjacency in `sunGraph k`. -/
instance instDecidableRelSunGraphAdj (k : ℕ) : DecidableRel (sunGraph k).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inr _, .inr _ => isFalse not_false
  | .inr i, .inl j => inferInstanceAs (Decidable (j = i ∨ j.val = (i.val + 1) % k))
  | .inl j, .inr i => inferInstanceAs (Decidable (j = i ∨ j.val = (i.val + 1) % k))

/-- Explicit adjacency rule of `sunGraph k` by vertex summand cases. -/
theorem sunGraph_def (k : ℕ) (u v : Fin k ⊕ Fin k) :
    (sunGraph k).Adj u v ↔
      match u, v with
      | .inl i, .inl j => i ≠ j
      | .inr _, .inr _ => False
      | .inr i, .inl j => j = i ∨ j.val = (i.val + 1) % k
      | .inl j, .inr i => j = i ∨ j.val = (i.val + 1) % k := by
  cases u <;> cases v <;> rfl

/-- Distinct clique vertices `.inl i` and `.inl j` are adjacent in `sunGraph k`. -/
@[simp, grind =]
theorem sunGraph_adj_inl_inl {k : ℕ} (i j : Fin k) :
    (sunGraph k).Adj (.inl i) (.inl j) ↔ i ≠ j := by rfl

/-- Independent-set vertices `.inr i` and `.inr j` are never adjacent in `sunGraph k`. -/
@[simp, grind =]
theorem sunGraph_adj_inr_inr {k : ℕ} (i j : Fin k) :
    (sunGraph k).Adj (.inr i) (.inr j) ↔ False := by rfl

/-- Adjacency between `.inr i` and `.inl j` in `sunGraph k`. -/
@[simp, grind =]
theorem sunGraph_adj_inr_inl {k : ℕ} (i j : Fin k) :
    (sunGraph k).Adj (.inr i) (.inl j) ↔ j = i ∨ j.val = (i.val + 1) % k := by rfl

/-- Adjacency between `.inl j` and `.inr i` in `sunGraph k`. -/
@[simp, grind =]
theorem sunGraph_adj_inl_inr {k : ℕ} (j i : Fin k) :
    (sunGraph k).Adj (.inl j) (.inr i) ↔ j = i ∨ j.val = (i.val + 1) % k := by rfl

/-- Non-wrapping adjacency rule of `sunGraph k`: for `i : Fin k` with `i.val + 1 < k`, `.inr i` is
adjacent to `.inl j` if and only if `j = i` or `j = ⟨i.val + 1, h⟩`. -/
theorem sunGraph_adj_inr_inl_of_succ_lt {k : ℕ} (i j : Fin k) (h : i.val + 1 < k) :
    (sunGraph k).Adj (.inr i) (.inl j) ↔ j = i ∨ j = ⟨i.val + 1, h⟩ := by
  rw [sunGraph_adj_inr_inl, Nat.mod_eq_of_lt h]; simp [Fin.ext_iff]

/-- Wrap-around adjacency rule of `sunGraph k` at the last independent vertex `⟨k - 1, _⟩`:
for `1 ≤ k`, `.inr ⟨k - 1, _⟩` is adjacent to `.inl j` if and only if `j = ⟨k - 1, _⟩` or
`j = ⟨0, hk⟩`. -/
theorem sunGraph_adj_inr_last_inl {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (sunGraph k).Adj (.inr ⟨k - 1, by omega⟩) (.inl j) ↔
      j = ⟨k - 1, by omega⟩ ∨ j = ⟨0, hk⟩ := by
  rw [sunGraph_adj_inr_inl]
  have hmod : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel hk, Nat.mod_self]
  simp [hmod, Fin.ext_iff]

/-- The left summand `Set.range Sum.inl` forms a clique in `sunGraph k`. -/
theorem isClique_sunGraph_range_inl (k : ℕ) : (sunGraph k).IsClique (Set.range Sum.inl) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact (sunGraph_adj_inl_inl i j).mpr fun h ↦ hne (congrArg Sum.inl h)

/-- The right summand `Set.range Sum.inr` forms an independent set in `sunGraph k`. -/
theorem isIndepSet_sunGraph_range_inr (k : ℕ) : (sunGraph k).IsIndepSet (Set.range Sum.inr) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; simp

private lemma add_mod_eq_ite {a b k : ℕ} (ha : a < k) (hb : b ≤ k) :
    (a + b) % k = if a + b < k then a + b else a + b - k := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a + b = (a + b - k) + k := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def nextFin {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

private def prevFin {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ hk⟩

private lemma val_eq_succ_mod_iff_eq_nextFin {k : ℕ} (hk : 1 ≤ k) (i j : Fin k) :
    j.val = (i.val + 1) % k ↔ j = nextFin hk i := by simp [nextFin, Fin.ext_iff]

private lemma eq_succ_mod_iff_eq_prevFin {k : ℕ} (hk : 1 ≤ k) (i j : Fin k) :
    i.val = (j.val + 1) % k ↔ j = prevFin hk i := by
  rw [Fin.ext_iff]
  change i.val = (j.val + 1) % k ↔ j.val = (i.val + (k - 1)) % k
  rw [add_mod_eq_ite j.isLt hk, add_mod_eq_ite i.isLt (by omega)]
  split_ifs <;> omega

private lemma nextFin_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    nextFin (by omega : 1 ≤ k) i ≠ i := by
  rw [ne_eq, Fin.ext_iff]; change (i.val + 1) % k ≠ i.val
  rw [add_mod_eq_ite i.isLt (by omega)]; split_ifs <;> omega

private lemma prevFin_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    prevFin (by omega : 1 ≤ k) i ≠ i := by
  rw [ne_eq, Fin.ext_iff]; change (i.val + (k - 1)) % k ≠ i.val
  rw [add_mod_eq_ite i.isLt (by omega)]; split_ifs <;> omega

private lemma nextFin_ne_prevFin {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    nextFin (by omega : 1 ≤ k) i ≠ prevFin (by omega : 1 ≤ k) i := by
  rw [ne_eq, Fin.ext_iff]; change (i.val + 1) % k ≠ (i.val + (k - 1)) % k
  rw [add_mod_eq_ite i.isLt (by omega), add_mod_eq_ite i.isLt (by omega)]; split_ifs <;> omega

/-- Every independent-set vertex `.inr i` of `sunGraph k` (`3 ≤ k`) has degree `2`. -/
theorem degree_sunGraph_inr {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (sunGraph k).degree (.inr i) = 2 := by
  have hk1 : 1 ≤ k := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnbhd : (sunGraph k).neighborFinset (.inr i) = {Sum.inl i, Sum.inl (nextFin hk1 i)} := by
    ext (j | j)
    · simp [SimpleGraph.mem_neighborFinset, val_eq_succ_mod_iff_eq_nextFin hk1]
    · simp [SimpleGraph.mem_neighborFinset]
  rw [hnbhd, Finset.card_pair]
  exact fun h ↦ nextFin_ne_self (by omega) i (Sum.inl.inj h).symm

/-- Every clique vertex `.inl i` of `sunGraph k` (`3 ≤ k`) has degree `k + 1`. -/
theorem degree_sunGraph_inl {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (sunGraph k).degree (.inl i) = k + 1 := by
  have hk1 : 1 ≤ k := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let L : Finset (Fin k ⊕ Fin k) := (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (Fin k ⊕ Fin k) := {Sum.inr i, Sum.inr (prevFin hk1 i)}
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    rintro _ hL hR; rcases Finset.mem_map.mp hL with ⟨_, _, rfl⟩; simp [R] at hR
  have hnbhd : (sunGraph k).neighborFinset (.inl i) = L ∪ R := by
    ext (j | j)
    · simp [L, R, SimpleGraph.mem_neighborFinset, ne_comm]
    · simp [L, R, SimpleGraph.mem_neighborFinset, eq_succ_mod_iff_eq_prevFin hk1, eq_comm]
  have hcardL : #L = k - 1 := by simp [L]
  have hcardR : #R = 2 :=
    Finset.card_pair fun h ↦ prevFin_ne_self (by omega) i (Sum.inr.inj h).symm
  rw [hnbhd, Finset.card_union_of_disjoint hdisj, hcardL, hcardR]; omega

/-- Twice the number of edges of `sunGraph k` (`3 ≤ k`) equals `k * (k + 3)`. -/
theorem two_mul_card_edgeFinset_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    2 * #(sunGraph k).edgeFinset = k * (k + 3) := by
  have hsum := (sunGraph k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_sunGraph_inl hk, degree_sunGraph_inr hk, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  linarith

/-- The `k`-sun graph `sunGraph k` (`3 ≤ k`) has `k * (k + 3) / 2` edges. -/
theorem card_edgeFinset_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    #(sunGraph k).edgeFinset = k * (k + 3) / 2 := by
  have h := two_mul_card_edgeFinset_sunGraph hk; omega

/-- Isomorphism-invariant predicate characterizing `k`-sun graphs: `3 ≤ k` and `G` is graph
isomorphic to `sunGraph k`. -/
def IsKSunGraph (k : ℕ) (G : SimpleGraph V) : Prop :=
  3 ≤ k ∧ Nonempty (G ≃g sunGraph k)

/-- Definitional unfolding of `IsKSunGraph`. -/
theorem isKSunGraph_def (k : ℕ) (G : SimpleGraph V) :
    IsKSunGraph k G = (3 ≤ k ∧ Nonempty (G ≃g sunGraph k)) := by rfl

/-- Logical equivalence unfolding `IsKSunGraph k G`. -/
@[simp, grind =]
theorem isKSunGraph_iff (k : ℕ) (G : SimpleGraph V) :
    IsKSunGraph k G ↔ 3 ≤ k ∧ Nonempty (G ≃g sunGraph k) := by rfl

/-- Every `k`-sun graph satisfies `3 ≤ k`. -/
theorem IsKSunGraph.three_le {k : ℕ} {G : SimpleGraph V} (hG : IsKSunGraph k G) : 3 ≤ k := hG.1

/-- Choice of graph isomorphism `G ≃g sunGraph k` from a proof of `IsKSunGraph k G`. -/
noncomputable def IsKSunGraph.iso {k : ℕ} {G : SimpleGraph V} (hG : IsKSunGraph k G) :
    G ≃g sunGraph k := hG.2.some

/-- For `3 ≤ k`, the canonical `sunGraph k` satisfies `IsKSunGraph k (sunGraph k)`. -/
theorem isKSunGraph_sunGraph {k : ℕ} (hk : 3 ≤ k) : IsKSunGraph k (sunGraph k) :=
  ⟨hk, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Graph isomorphisms preserve `IsKSunGraph k`. -/
theorem isKSunGraph_congr_iso {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsKSunGraph k G ↔ IsKSunGraph k H :=
  ⟨fun ⟨hk, ⟨f⟩⟩ ↦ ⟨hk, ⟨e.symm.trans f⟩⟩, fun ⟨hk, ⟨f⟩⟩ ↦ ⟨hk, ⟨e.trans f⟩⟩⟩

/-- Structural clique-independent-set characterization of `IsKSunGraph k G`: `G` is a `k`-sun graph
if and only if `3 ≤ k` and `V` partitions into the disjoint ranges of two embeddings
`c s : Fin k ↪ V` where `Set.range c` is a `k`-clique, `Set.range s` is a `k`-independent set, and
`s i` is adjacent to `c j` precisely when `j = i` or `j.val = (i.val + 1) % k`. -/
theorem isKSunGraph_iff_exists_clique_indep (k : ℕ) (G : SimpleGraph V) :
    IsKSunGraph k G ↔
      3 ≤ k ∧ ∃ c s : Fin k ↪ V, Disjoint (Set.range c) (Set.range s) ∧
        Set.range c ∪ Set.range s = Set.univ ∧ G.IsClique (Set.range c) ∧
        G.IsIndepSet (Set.range s) ∧
        ∀ i j : Fin k, G.Adj (s i) (c j) ↔ j = i ∨ j.val = (i.val + 1) % k := by
  constructor
  · rintro ⟨hk, ⟨e⟩⟩
    let c : Fin k ↪ V := ⟨fun i ↦ e.symm (.inl i), fun _ _ h ↦ Sum.inl.inj (e.symm.injective h)⟩
    let s : Fin k ↪ V := ⟨fun i ↦ e.symm (.inr i), fun _ _ h ↦ Sum.inr.inj (e.symm.injective h)⟩
    refine ⟨hk, c, s, Set.disjoint_iff_forall_ne.mpr ?_, ?_, ?_, ?_, fun i j ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h; exact Sum.inl_ne_inr (e.symm.injective h)
    · ext v; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      rcases hx : e v with i | i
      · exact .inl ⟨i, by change e.symm (.inl i) = v; rw [← hx]; exact e.symm_apply_apply v⟩
      · exact .inr ⟨i, by change e.symm (.inr i) = v; rw [← hx]; exact e.symm_apply_apply v⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact e.symm.map_adj_iff.mpr ((sunGraph_adj_inl_inl i j).mpr fun h ↦ hne (congrArg c h))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ hadj
      exact (sunGraph_adj_inr_inr i j).mp (e.symm.map_adj_iff.mp hadj)
    · exact e.symm.map_adj_iff.trans (sunGraph_adj_inr_inl i j)
  · rintro ⟨hk, c, s, hdisj, hcov, hcliq, hindep, hadj⟩
    have hinj : Function.Injective (Sum.elim c s) := by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (c.injective h)
      · exact False.elim (Set.disjoint_iff_forall_ne.mp hdisj ⟨i, rfl⟩ ⟨j, rfl⟩ h)
      · exact False.elim (Set.disjoint_iff_forall_ne.mp hdisj ⟨j, rfl⟩ ⟨i, rfl⟩ h.symm)
      · exact congrArg Sum.inr (s.injective h)
    have hsurj : Function.Surjective (Sum.elim c s) := fun v ↦ by
      rcases (hcov.symm ▸ Set.mem_univ v : v ∈ Set.range c ∪ Set.range s) with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr i, rfl⟩
    let ψ : sunGraph k ≃g G :=
      { toEquiv := Equiv.ofBijective (Sum.elim c s) ⟨hinj, hsurj⟩
        map_rel_iff' := @fun u v ↦ by
          rcases u with i | i <;> rcases v with j | j
          · change G.Adj (c i) (c j) ↔ (sunGraph k).Adj (.inl i) (.inl j)
            rw [sunGraph_adj_inl_inl]
            exact ⟨fun h hij ↦ G.loopless.irrefl (c i) (hij ▸ h),
              fun hij ↦ hcliq ⟨i, rfl⟩ ⟨j, rfl⟩ fun h ↦ hij (c.injective h)⟩
          · change G.Adj (c i) (s j) ↔ (sunGraph k).Adj (.inl i) (.inr j)
            rw [G.adj_comm, hadj j i, sunGraph_adj_inl_inr]
          · change G.Adj (s i) (c j) ↔ (sunGraph k).Adj (.inr i) (.inl j)
            rw [hadj i j, sunGraph_adj_inr_inl]
          · change G.Adj (s i) (s j) ↔ (sunGraph k).Adj (.inr i) (.inr j)
            rw [sunGraph_adj_inr_inr, iff_false]; intro h
            by_cases hij : i = j
            · exact G.loopless.irrefl (s i) (hij ▸ h)
            · exact hindep ⟨i, rfl⟩ ⟨j, rfl⟩ (fun hs ↦ hij (s.injective hs)) h }
    exact ⟨hk, ⟨ψ.symm⟩⟩

/-- Isomorphism-invariant predicate characterizing sun graphs of arbitrary order `k ≥ 3`. -/
def IsSunGraph (G : SimpleGraph V) : Prop := ∃ k : ℕ, IsKSunGraph k G

/-- Definitional unfolding of `IsSunGraph`. -/
theorem isSunGraph_def (G : SimpleGraph V) : IsSunGraph G = (∃ k : ℕ, IsKSunGraph k G) := by rfl

/-- Logical equivalence unfolding `IsSunGraph G`. -/
@[simp, grind =]
theorem isSunGraph_iff (G : SimpleGraph V) : IsSunGraph G ↔ ∃ k : ℕ, IsKSunGraph k G := by rfl

/-- Every `k`-sun graph is a sun graph. -/
theorem IsKSunGraph.isSunGraph {k : ℕ} {G : SimpleGraph V} (hG : IsKSunGraph k G) :
    IsSunGraph G := ⟨k, hG⟩

/-- For `3 ≤ k`, `sunGraph k` is a sun graph. -/
theorem isSunGraph_sunGraph {k : ℕ} (hk : 3 ≤ k) : IsSunGraph (sunGraph k) :=
  ⟨k, isKSunGraph_sunGraph hk⟩

/-- Graph isomorphisms preserve `IsSunGraph`. -/
theorem isSunGraph_congr_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSunGraph G ↔ IsSunGraph H :=
  exists_congr fun _ ↦ isKSunGraph_congr_iso e

end SunGraph

/-! ### 3. Pairwise Distances, Diameter, Vertex Transmissions, and Exact Indices -/

section DistancesAndIndices

variable {V : Type*}

private lemma two_le_edist_of_ne_of_not_adj {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  have h0 : G.edist u v ≠ 0 := G.edist_eq_zero_iff.not.mpr hne
  have h1 : G.edist u v ≠ 1 := G.edist_eq_one_iff_adj.not.mpr hnadj
  cases h : G.edist u v with
  | top => exact le_top
  | coe n => rw [h] at h0 h1; norm_cast at h0 h1 ⊢; omega

private lemma edist_le_two_of_common_adj {G : SimpleGraph V} {u w v : V} (h1 : G.Adj u w)
    (h2 : G.Adj w v) : G.edist u v ≤ 2 := by
  calc G.edist u v ≤ G.edist u w + G.edist w v := SimpleGraph.edist_triangle
    _ = 2 := by rw [G.edist_eq_one_iff_adj.mpr h1, G.edist_eq_one_iff_adj.mpr h2]; rfl

private lemma three_le_edist_of_no_common_adj {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (hno : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v)) :
    (3 : ℕ∞) ≤ G.edist u v := by
  have hge2 : (2 : ℕ∞) ≤ G.edist u v := two_le_edist_of_ne_of_not_adj hne hnadj
  have hne2 : G.edist u v ≠ 2 := by
    intro h2
    obtain ⟨p, _⟩ := G.exists_walk_of_edist_eq_coe h2
    match p with
    | .cons h1 (.cons h2 .nil) => exact hno _ ⟨h1, h2⟩
  cases h : G.edist u v with
  | top => exact le_top
  | coe n => rw [h] at hge2 hne2; norm_cast at hge2 hne2 ⊢; omega

private lemma dist_eq_of_edist_eq_natCast {G : SimpleGraph V} {u v : V} {d : ℕ}
    (h : G.edist u v = (d : ℕ∞)) : G.dist u v = d := by
  have hr : G.Reachable u v :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (h ▸ ENat.natCast_ne_top d)
  exact Nat.cast_injective (hr.coe_dist_eq_edist.trans h)

private lemma edist_sunGraph_inl_inl {k : ℕ} (i j : Fin k) :
    (sunGraph k).edist (.inl i) (.inl j) = if i = j then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · exact (sunGraph k).edist_eq_one_iff_adj.mpr ((sunGraph_adj_inl_inl i j).mpr h)

private lemma edist_sunGraph_inr_inl {k : ℕ} (i j : Fin k) :
    (sunGraph k).edist (.inr i) (.inl j) =
      if j = i ∨ j.val = (i.val + 1) % k then 1 else 2 := by
  split_ifs with h
  · exact (sunGraph k).edist_eq_one_iff_adj.mpr ((sunGraph_adj_inr_inl i j).mpr h)
  · refine le_antisymm (edist_le_two_of_common_adj (w := .inl i) (by simp)
      ((sunGraph_adj_inl_inl i j).mpr fun heq ↦ h (.inl heq.symm))) ?_
    exact two_le_edist_of_ne_of_not_adj Sum.inr_ne_inl ((sunGraph_adj_inr_inl i j).not.mpr h)

private lemma edist_sunGraph_inr_inr {k : ℕ} (i j : Fin k) :
    (sunGraph k).edist (.inr i) (.inr j) =
      if i = j then 0
      else if j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k then 2
      else 3 := by
  split_ifs with hij hcyc
  · subst hij; simp
  · refine le_antisymm ?_ (two_le_edist_of_ne_of_not_adj (fun h ↦ hij (Sum.inr.inj h)) (by simp))
    rcases hcyc with hji | hij'
    · exact edist_le_two_of_common_adj (w := .inl j) (by simp [hji]) (by simp)
    · exact edist_le_two_of_common_adj (w := .inl i) (by simp) (by simp [hij'])
  · push Not at hcyc
    have hk1 : 1 ≤ k := Nat.one_le_of_lt i.isLt
    have hge : (3 : ℕ∞) ≤ (sunGraph k).edist (.inr i) (.inr j) := by
      refine three_le_edist_of_no_common_adj (fun h ↦ hij (Sum.inr.inj h)) (by simp) ?_
      rintro (m | m) ⟨hm1, hm2⟩
      · rw [sunGraph_adj_inr_inl] at hm1; rw [sunGraph_adj_inl_inr] at hm2
        rcases hm1 with rfl | hmi <;> rcases hm2 with rfl | hmj
        · exact hij rfl
        · exact hcyc.2 hmj
        · exact hcyc.1 hmi
        · have heq : (i.val + 1) % k = (j.val + 1) % k := hmi.symm.trans hmj
          rw [add_mod_eq_ite i.isLt hk1, add_mod_eq_ite j.isLt hk1] at heq
          apply hij; ext; split_ifs at heq <;> omega
      · exact (sunGraph_adj_inr_inr i m).mp hm1
    refine le_antisymm ?_ hge
    calc (sunGraph k).edist (.inr i) (.inr j)
        ≤ (sunGraph k).edist (.inr i) (.inl j) + (sunGraph k).edist (.inl j) (.inr j) :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 1 := add_le_add
          (edist_le_two_of_common_adj (w := .inl i) (by simp) (by simp [hij]))
          ((sunGraph k).edist_eq_one_iff_adj.mpr (by simp)).le
      _ = 3 := rfl

/-- Shortest-path distance between any two clique vertices `.inl i` and `.inl j` in `sunGraph k`. -/
theorem dist_sunGraph_inl_inl {k : ℕ} (i j : Fin k) :
    (sunGraph k).dist (.inl i) (.inl j) = if i = j then 0 else 1 := by
  have h := edist_sunGraph_inl_inl i j
  split_ifs at h ⊢ <;> exact dist_eq_of_edist_eq_natCast h

/-- Shortest-path distance from an independent vertex `.inr i` to a clique vertex `.inl j` in
`sunGraph k`. -/
theorem dist_sunGraph_inr_inl {k : ℕ} (i j : Fin k) :
    (sunGraph k).dist (.inr i) (.inl j) =
      if j = i ∨ j.val = (i.val + 1) % k then 1 else 2 := by
  have h := edist_sunGraph_inr_inl i j
  split_ifs at h ⊢ <;> exact dist_eq_of_edist_eq_natCast h

/-- Shortest-path distance from a clique vertex `.inl j` to an independent vertex `.inr i` in
`sunGraph k`. -/
theorem dist_sunGraph_inl_inr {k : ℕ} (j i : Fin k) :
    (sunGraph k).dist (.inl j) (.inr i) =
      if j = i ∨ j.val = (i.val + 1) % k then 1 else 2 := by
  rw [SimpleGraph.dist_comm, dist_sunGraph_inr_inl i j]

/-- Shortest-path distance between any two independent vertices `.inr i` and `.inr j` in
`sunGraph k`. -/
theorem dist_sunGraph_inr_inr {k : ℕ} (i j : Fin k) :
    (sunGraph k).dist (.inr i) (.inr j) =
      if i = j then 0
      else if j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k then 2
      else 3 := by
  have h := edist_sunGraph_inr_inr i j
  split_ifs at h ⊢ <;> exact dist_eq_of_edist_eq_natCast h

/-- The extended diameter of `sunGraph k` is at most `3`. -/
theorem ediam_sunGraph_le_three (k : ℕ) : (sunGraph k).ediam ≤ 3 := by
  rw [SimpleGraph.ediam_le_iff]
  rintro (i | i) (j | j)
  · rw [edist_sunGraph_inl_inl]; split_ifs <;> decide
  · rw [SimpleGraph.edist_comm, edist_sunGraph_inr_inl]; split_ifs <;> decide
  · rw [edist_sunGraph_inr_inl]; split_ifs <;> decide
  · rw [edist_sunGraph_inr_inr]; split_ifs <;> decide

/-- For `3 ≤ k`, `sunGraph k` is connected. -/
theorem connected_sunGraph {k : ℕ} (hk : 3 ≤ k) : (sunGraph k).Connected := by
  have : Nonempty (Fin k ⊕ Fin k) := ⟨.inl ⟨0, by omega⟩⟩
  exact (sunGraph k).connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_sunGraph_le_three k))

/-- The `ℕ`-valued diameter of `sunGraph k` is at most `3`. -/
theorem diam_sunGraph_le_three (k : ℕ) : (sunGraph k).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (ediam_sunGraph_le_three k)

/-- The `3`-sun graph `sunGraph 3` has extended diameter `2`. -/
theorem ediam_sunGraph_three : (sunGraph 3).ediam = 2 := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.ediam_le_iff]
    rintro (i | i) (j | j)
    · rw [edist_sunGraph_inl_inl]; split_ifs <;> decide
    · rw [SimpleGraph.edist_comm, edist_sunGraph_inr_inl]; split_ifs <;> decide
    · rw [edist_sunGraph_inr_inl]; split_ifs <;> decide
    · rw [edist_sunGraph_inr_inr]; fin_cases i <;> fin_cases j <;> decide
  · calc (2 : ℕ∞) = (sunGraph 3).edist (.inr 0) (.inr 1) := by
          rw [edist_sunGraph_inr_inr]; decide
      _ ≤ (sunGraph 3).ediam := SimpleGraph.edist_le_ediam

/-- The `3`-sun graph `sunGraph 3` has `ℕ`-valued diameter `2`. -/
theorem diam_sunGraph_three : (sunGraph 3).diam = 2 := by
  have h := ediam_sunGraph_three
  rw [ediam_eq_coe_diam_of_connected (connected_sunGraph (by decide))] at h
  exact_mod_cast h

/-- For `4 ≤ k`, `sunGraph k` has extended diameter `3`. -/
theorem ediam_sunGraph_of_four_le {k : ℕ} (hk : 4 ≤ k) : (sunGraph k).ediam = 3 := by
  refine le_antisymm (ediam_sunGraph_le_three k) ?_
  let i0 : Fin k := ⟨0, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have hed : (sunGraph k).edist (.inr i0) (.inr i2) = 3 := by
    rw [edist_sunGraph_inr_inr]
    have hne : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h1 : i2.val ≠ (i0.val + 1) % k := by
      change 2 ≠ 1 % k; rw [Nat.mod_eq_of_lt (by omega)]; decide
    have h2 : i0.val ≠ (i2.val + 1) % k := by
      change 0 ≠ 3 % k; rw [Nat.mod_eq_of_lt (by omega)]; decide
    simp [hne, h1, h2]
  exact hed ▸ SimpleGraph.edist_le_ediam

/-- For `4 ≤ k`, `sunGraph k` has `ℕ`-valued diameter `3`. -/
theorem diam_sunGraph_of_four_le {k : ℕ} (hk : 4 ≤ k) : (sunGraph k).diam = 3 := by
  have h := ediam_sunGraph_of_four_le hk
  rw [ediam_eq_coe_diam_of_connected (connected_sunGraph (by omega))] at h
  exact_mod_cast h

/-- Every `k`-sun graph is connected. -/
theorem IsKSunGraph.connected {k : ℕ} {G : SimpleGraph V} (hG : IsKSunGraph k G) : G.Connected :=
  (connected_sunGraph hG.three_le).map hG.iso.symm.toHom hG.iso.symm.surjective

/-- Every `k`-sun graph on a finite vertex type `V` has `2 * k` vertices. -/
theorem IsKSunGraph.card_verts [Fintype V] {k : ℕ} {G : SimpleGraph V} (hG : IsKSunGraph k G) :
    Fintype.card V = 2 * k := by
  rw [Fintype.card_congr hG.iso.toEquiv, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- Twice the number of edges of any `k`-sun graph equals `k * (k + 3)`. -/
theorem IsKSunGraph.two_mul_card_edgeFinset [Fintype V] {k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsKSunGraph k G) :
    2 * #G.edgeFinset = k * (k + 3) := by
  rw [← distPairCount_one, distPairCount_congr_iso hG.iso, distPairCount_one,
    two_mul_card_edgeFinset_sunGraph hG.three_le]

/-- Every `k`-sun graph has `k * (k + 3) / 2` edges. -/
theorem IsKSunGraph.card_edgeFinset [Fintype V] {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKSunGraph k G) : #G.edgeFinset = k * (k + 3) / 2 := by
  have h := hG.two_mul_card_edgeFinset; omega

/-- Every `k`-sun graph has extended diameter at most `3`. -/
theorem IsKSunGraph.ediam_le_three {k : ℕ} {G : SimpleGraph V} (hG : IsKSunGraph k G) :
    G.ediam ≤ 3 := by rw [← hG.iso.ediam_eq]; exact ediam_sunGraph_le_three k

/-- Every `k`-sun graph has `ℕ`-valued diameter at most `3`. -/
theorem IsKSunGraph.diam_le_three {k : ℕ} {G : SimpleGraph V} (hG : IsKSunGraph k G) :
    G.diam ≤ 3 := by rw [← hG.iso.diam_eq]; exact diam_sunGraph_le_three k

/-- Every sun graph is connected. -/
theorem IsSunGraph.connected {G : SimpleGraph V} (hG : IsSunGraph G) : G.Connected := by
  obtain ⟨_, hk⟩ := hG; exact hk.connected

/-- Every sun graph has extended diameter at most `3`. -/
theorem IsSunGraph.ediam_le_three {G : SimpleGraph V} (hG : IsSunGraph G) : G.ediam ≤ 3 := by
  obtain ⟨_, hk⟩ := hG; exact hk.ediam_le_three

/-- Every sun graph has `ℕ`-valued diameter at most `3`. -/
theorem IsSunGraph.diam_le_three {G : SimpleGraph V} (hG : IsSunGraph G) : G.diam ≤ 3 := by
  obtain ⟨_, hk⟩ := hG; exact hk.diam_le_three

private lemma sum_ite_const_finset {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (a b : ℕ) :
    (∑ x ∈ s, if p x then a else b) = #(s.filter p) * a + (#s - #(s.filter p)) * b := by
  classical
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset p s)]

/-- Every independent-set vertex `.inr i` of `sunGraph k` (`3 ≤ k`) has vertex transmission
`5 * k - 7`. -/
theorem transmission_sunGraph_inr {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (sunGraph k).transmission (.inr i) = 5 * k - 7 := by
  have hk1 : 1 ≤ k := by omega
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have hl : (∑ j : Fin k, (sunGraph k).dist (.inr i) (.inl j)) = 2 * k - 2 := by
    simp_rw [dist_sunGraph_inr_inl i]; rw [sum_ite_const_finset]
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ j = i ∨ j.val = (i.val + 1) % k) =
        {i, nextFin hk1 i} := by ext j; simp [val_eq_succ_mod_iff_eq_nextFin hk1]
    rw [hfilt, Finset.card_pair (nextFin_ne_self (by omega) i).symm, Finset.card_univ,
      Fintype.card_fin]; omega
  have hr : (∑ j : Fin k, (sunGraph k).dist (.inr i) (.inr j)) = 3 * k - 5 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), SimpleGraph.dist_self, zero_add]
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        (sunGraph k).dist (.inr i) (.inr j) =
          if j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k then 2 else 3 := fun j hj ↦ by
      simp [dist_sunGraph_inr_inr i j, (Finset.mem_erase.mp hj).1.symm]
    rw [Finset.sum_congr rfl hcongr, sum_ite_const_finset]
    have hfilt : ((Finset.univ.erase i).filter fun j : Fin k ↦
          j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k) =
        {nextFin hk1 i, prevFin hk1 i} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_erase, val_eq_succ_mod_iff_eq_nextFin hk1 i j,
        eq_succ_mod_iff_eq_prevFin hk1 i j]
      simp only [Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
      rcases h with rfl | rfl
      · exact nextFin_ne_self (by omega) i
      · exact prevFin_ne_self (by omega) i
    rw [hfilt, Finset.card_pair (nextFin_ne_prevFin hk i),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  rw [hl, hr]; omega

/-- Every clique vertex `.inl i` of `sunGraph k` (`3 ≤ k`) has vertex transmission `3 * k - 3`. -/
theorem transmission_sunGraph_inl {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (sunGraph k).transmission (.inl i) = 3 * k - 3 := by
  have hk1 : 1 ≤ k := by omega
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have hl : (∑ j : Fin k, (sunGraph k).dist (.inl i) (.inl j)) = k - 1 := by
    simp_rw [dist_sunGraph_inl_inl i]; rw [sum_ite_const_finset]
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ i = j) = {i} := by ext j; simp [eq_comm]
    rw [hfilt, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega
  have hr : (∑ j : Fin k, (sunGraph k).dist (.inl i) (.inr j)) = 2 * k - 2 := by
    simp_rw [dist_sunGraph_inl_inr i]; rw [sum_ite_const_finset]
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ i = j ∨ i.val = (j.val + 1) % k) =
        {i, prevFin hk1 i} := by ext j; simp [eq_succ_mod_iff_eq_prevFin hk1, eq_comm]
    rw [hfilt, Finset.card_pair (prevFin_ne_self (by omega) i).symm, Finset.card_univ,
      Fintype.card_fin]; omega
  rw [hl, hr]; omega

/-- Exact Wiener index of the canonical `k`-sun graph (`3 ≤ k`):
`W(sunGraph k) = k * (4 * k - 5)`. -/
theorem wienerIndex_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    (sunGraph k).wienerIndex = k * (4 * k - 5) := by
  have h2 := (sunGraph k).two_mul_wienerIndex
  rw [Fintype.sum_sum_type] at h2
  simp only [transmission_sunGraph_inl hk, transmission_sunGraph_inr hk, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have hsum : (3 * k - 3) + (5 * k - 7) = 2 * (4 * k - 5) := by omega
  have hmul : k * (3 * k - 3) + k * (5 * k - 7) = 2 * (k * (4 * k - 5)) := by
    rw [← Nat.mul_add, hsum]; ring
  omega

/-- Every `k`-sun graph `G` has Wiener index `G.wienerIndex = k * (4 * k - 5)`. -/
theorem IsKSunGraph.wienerIndex_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : G.wienerIndex = k * (4 * k - 5) := by
  rw [hG.iso.wienerIndex_eq, wienerIndex_sunGraph hG.three_le]

/-- Real-valued Wiener index formula for any `k`-sun graph `G`:
`(G.wienerIndex : ℝ) = k * (4 * k - 5)`. -/
theorem IsKSunGraph.wienerIndex_real_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : (G.wienerIndex : ℝ) = (k : ℝ) * (4 * (k : ℝ) - 5) := by
  have hk := hG.three_le
  rw [hG.wienerIndex_eq, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast; rfl

/-- Twice `distPairCount (sunGraph k) 1` equals `k * (k + 3)` for `3 ≤ k`. -/
theorem two_mul_distPairCount_sunGraph_one {k : ℕ} (hk : 3 ≤ k) :
    2 * distPairCount (sunGraph k) 1 = k * (k + 3) := by
  rw [distPairCount_one, two_mul_card_edgeFinset_sunGraph hk]

/-- Exact number of distance-`1` unordered pairs in `sunGraph k` (`3 ≤ k`):
`W_1(sunGraph k) = k * (k + 3) / 2`. -/
theorem distPairCount_sunGraph_one {k : ℕ} (hk : 3 ≤ k) :
    distPairCount (sunGraph k) 1 = k * (k + 3) / 2 := by
  rw [distPairCount_one, card_edgeFinset_sunGraph hk]

private lemma distPairCount_sunGraph_two_and_three_aux {k : ℕ} (hk : 3 ≤ k) :
    distPairCount (sunGraph k) 2 = k * (k - 1) ∧
      2 * distPairCount (sunGraph k) 3 = k * (k - 3) := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hsum := two_mul_sum_distPairCount_Icc_of_ediam_le (D := 3) (ediam_sunGraph_le_three k)
  have hw := wienerIndex_eq_sum_mul_distPairCount_of_ediam_le (D := 3) (ediam_sunGraph_le_three k)
  rw [hIcc] at hsum hw
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, one_mul,
    Fintype.card_sum, Fintype.card_fin] at hsum hw
  rw [wienerIndex_sunGraph hk] at hw
  have h1 := two_mul_distPairCount_sunGraph_one hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hs1 : m + 3 + (m + 3) - 1 = 2 * m + 5 := by omega
  have hs2 : 4 * (m + 3) - 5 = 4 * m + 7 := by omega
  have hs3 : m + 3 - 1 = m + 2 := by omega
  have hs4 : m + 3 - 3 = m := by omega
  rw [hs1] at hsum; rw [hs2] at hw; rw [hs3, hs4]
  constructor <;> nlinarith

/-- Exact number of distance-`2` unordered pairs in `sunGraph k` (`3 ≤ k`):
`W_2(sunGraph k) = k * (k - 1)`. -/
theorem distPairCount_sunGraph_two {k : ℕ} (hk : 3 ≤ k) :
    distPairCount (sunGraph k) 2 = k * (k - 1) :=
  (distPairCount_sunGraph_two_and_three_aux hk).1

/-- Twice `distPairCount (sunGraph k) 3` equals `k * (k - 3)` for `3 ≤ k`. -/
theorem two_mul_distPairCount_sunGraph_three {k : ℕ} (hk : 3 ≤ k) :
    2 * distPairCount (sunGraph k) 3 = k * (k - 3) :=
  (distPairCount_sunGraph_two_and_three_aux hk).2

/-- Exact number of distance-`3` unordered pairs in `sunGraph k` (`3 ≤ k`):
`W_3(sunGraph k) = k * (k - 3) / 2`. -/
theorem distPairCount_sunGraph_three {k : ℕ} (hk : 3 ≤ k) :
    distPairCount (sunGraph k) 3 = k * (k - 3) / 2 := by
  have h := two_mul_distPairCount_sunGraph_three hk; omega

/-- No unordered pair of vertices in `sunGraph k` has shortest-path distance strictly greater than
`3`. -/
theorem distPairCount_sunGraph_of_gt_three {k d : ℕ} (hd : 3 < d) :
    distPairCount (sunGraph k) d = 0 := by
  refine distPairCount_eq_zero_of_ediam_lt (lt_of_le_of_lt (ediam_sunGraph_le_three k) ?_)
  exact_mod_cast hd

/-- Twice `distPairCount G 1` equals `k * (k + 3)` for any `k`-sun graph `G`. -/
theorem IsKSunGraph.two_mul_distPairCount_one [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : 2 * distPairCount G 1 = k * (k + 3) := by
  rw [distPairCount_congr_iso hG.iso, two_mul_distPairCount_sunGraph_one hG.three_le]

/-- Every `k`-sun graph `G` satisfies `distPairCount G 1 = k * (k + 3) / 2`. -/
theorem IsKSunGraph.distPairCount_one [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : distPairCount G 1 = k * (k + 3) / 2 := by
  rw [distPairCount_congr_iso hG.iso, distPairCount_sunGraph_one hG.three_le]

/-- Every `k`-sun graph `G` satisfies `distPairCount G 2 = k * (k - 1)`. -/
theorem IsKSunGraph.distPairCount_two [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : distPairCount G 2 = k * (k - 1) := by
  rw [distPairCount_congr_iso hG.iso, distPairCount_sunGraph_two hG.three_le]

/-- Twice `distPairCount G 3` equals `k * (k - 3)` for any `k`-sun graph `G`. -/
theorem IsKSunGraph.two_mul_distPairCount_three [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : 2 * distPairCount G 3 = k * (k - 3) := by
  rw [distPairCount_congr_iso hG.iso, two_mul_distPairCount_sunGraph_three hG.three_le]

/-- Every `k`-sun graph `G` satisfies `distPairCount G 3 = k * (k - 3) / 2`. -/
theorem IsKSunGraph.distPairCount_three [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : distPairCount G 3 = k * (k - 3) / 2 := by
  rw [distPairCount_congr_iso hG.iso, distPairCount_sunGraph_three hG.three_le]

/-- Every `k`-sun graph `G` satisfies `distPairCount G d = 0` for all `d > 3`. -/
theorem IsKSunGraph.distPairCount_of_gt_three [Fintype V] {G : SimpleGraph V} {k d : ℕ}
    (hG : IsKSunGraph k G) (hd : 3 < d) : distPairCount G d = 0 := by
  rw [distPairCount_congr_iso hG.iso, distPairCount_sunGraph_of_gt_three hd]

/-- Exact Wiener polarity index of `sunGraph k` (`3 ≤ k`):
`W_P(sunGraph k) = k * (k - 3) / 2`. -/
theorem wienerPolarityIndex_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    wienerPolarityIndex (sunGraph k) = k * (k - 3) / 2 := by
  rw [wienerPolarityIndex_def, distPairCount_sunGraph_three hk]

/-- Every `k`-sun graph `G` has Wiener polarity index `W_P(G) = k * (k - 3) / 2`. -/
theorem IsKSunGraph.wienerPolarityIndex_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : wienerPolarityIndex G = k * (k - 3) / 2 := by
  rw [wienerPolarityIndex_congr_iso hG.iso, wienerPolarityIndex_sunGraph hG.three_le]

/-- Real-valued Wiener polarity index formula for any `k`-sun graph `G`:
`(wienerPolarityIndex G : ℝ) = k * (k - 3) / 2`. -/
theorem IsKSunGraph.wienerPolarityIndex_real_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) :
    (wienerPolarityIndex G : ℝ) = (k : ℝ) * ((k : ℝ) - 3) / 2 := by
  have h2 : 2 * wienerPolarityIndex G = k * (k - 3) := by
    rw [wienerPolarityIndex_def, hG.two_mul_distPairCount_three]
  have hcast : ((2 * wienerPolarityIndex G : ℕ) : ℝ) = ((k * (k - 3) : ℕ) : ℝ) :=
    congrArg Nat.cast h2
  push_cast [Nat.cast_sub hG.three_le] at hcast
  linarith

/-! ### 4. Concrete Benchmarks and Discrepancy Witness -/

/-- Concrete benchmark on `sunGraph 5` (the `5`-sun graph of `10` vertices and `20` edges):
`W(sunGraph 5) = 75`, `W_1 = 20`, `W_2 = 20`, and `W_P(sunGraph 5) = W_3 = 5`. -/
theorem sunGraph_five_benchmark :
    IsKSunGraph 5 (sunGraph 5) ∧ #(sunGraph 5).edgeFinset = 20 ∧ (sunGraph 5).diam = 3 ∧
      (sunGraph 5).wienerIndex = 75 ∧ distPairCount (sunGraph 5) 1 = 20 ∧
      distPairCount (sunGraph 5) 2 = 20 ∧ wienerPolarityIndex (sunGraph 5) = 5 := by
  refine ⟨isKSunGraph_sunGraph (by decide), ?_, diam_sunGraph_of_four_le (by decide), ?_, ?_, ?_,
    ?_⟩
  · rw [card_edgeFinset_sunGraph (by decide)]
  · rw [wienerIndex_sunGraph (by decide)]
  · rw [distPairCount_sunGraph_one (by decide)]
  · rw [distPairCount_sunGraph_two (by decide)]
  · rw [wienerPolarityIndex_sunGraph (by decide)]

/-- Concrete witness on the connected `3`-sun graph `sunGraph 3` showing that the unweighted sum
`∑ d ∈ Finset.Icc 1 (sunGraph 3).diam, distPairCount (sunGraph 3) d = 15` differs from the Wiener
index `(sunGraph 3).wienerIndex = 21` when the distance factor `d` is omitted. -/
theorem wienerIndex_sunGraph_three_ne_sum_distPairCount :
    IsKSunGraph 3 (sunGraph 3) ∧ (sunGraph 3).Connected ∧ (sunGraph 3).wienerIndex = 21 ∧
      (∑ d ∈ Finset.Icc 1 (sunGraph 3).diam, distPairCount (sunGraph 3) d) = 15 ∧
      (sunGraph 3).wienerIndex ≠
        ∑ d ∈ Finset.Icc 1 (sunGraph 3).diam, distPairCount (sunGraph 3) d := by
  have hsun : IsKSunGraph 3 (sunGraph 3) := isKSunGraph_sunGraph (by decide)
  have hconn : (sunGraph 3).Connected := connected_sunGraph (by decide)
  have hw : (sunGraph 3).wienerIndex = 21 := by rw [wienerIndex_sunGraph (by decide)]
  have hsum : (∑ d ∈ Finset.Icc 1 (sunGraph 3).diam, distPairCount (sunGraph 3) d) = 15 := by
    rw [sum_distPairCount_Icc_diam hconn, hsun.card_verts]
  refine ⟨hsun, hconn, hw, hsum, ?_⟩
  rw [hw, hsum]; decide

end DistancesAndIndices

end Papers.arxiv_1603_06099
