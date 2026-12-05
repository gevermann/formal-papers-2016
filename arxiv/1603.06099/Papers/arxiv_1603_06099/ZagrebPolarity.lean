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

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Papers.arxiv_1603_06099.SunGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Zagreb Indices, Wiener–Polarity Relations, and Repaired Bounds for Sun Graphs

This module formalizes Section 3 ("Relation between Wiener and Wiener Polarity index") of
Mohamed Amine Boutiche, *"Some Aspects of the Wiener Index for Sun Graphs"* (`arXiv:1603.06099`,
`arXiv:1603.06099v1`), under standard Lean axioms.

We compute the exact first and second Zagreb indices $M_1(G) = k(k^2 + 2k + 5)$ and
$M_2(G) = k(k + 1)(k^2 + 7) / 2$ of every $k$-sun graph ($k \ge 3$), prove the unconditional
Wiener–polarity identity $W(G) + |E(G)| = n(n - 1) + W_P(G)$ for all finite simple graphs of
extended diameter at most $3$ (and hence every sun graph), establish the repaired
$\{C_3, C_4\}$-free distance-$2$ count, polarity inequality/equality, and Zagreb–Wiener formula,
prove that the un-corrected Zagreb–Wiener formula fails on every sun graph together with the exact
corrected sun-graph identities, and provide both standing-assumption-compliant counterexamples and
intended-domain joint non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_1603_06099.firstZagrebIndex_sunGraph`,
  `Papers.arxiv_1603_06099.IsKSunGraph.firstZagrebIndex_eq`,
  `Papers.arxiv_1603_06099.secondZagrebIndex_sunGraph`,
  `Papers.arxiv_1603_06099.IsKSunGraph.secondZagrebIndex_eq`:
  exact first and second Zagreb indices $M_1(G)$ and $M_2(G)$ for $k$-sun graphs ($k \ge 3$).
* `Papers.arxiv_1603_06099.wienerIndex_add_card_edgeFinset_of_ediam_le_three`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_of_connected_of_diam_le_three`,
  `Papers.arxiv_1603_06099.IsSunGraph.wienerIndex_eq`,
  `Papers.arxiv_1603_06099.IsSunGraph.wienerIndex_real_eq`:
  unconditional identity $W(G) = n(n - 1) + W_P(G) - m$ for graphs of extended diameter $\le 3$
  and for all sun graphs.
* `Papers.arxiv_1603_06099.distPairCount_two_of_cliqueFree_three_of_cycleGraph_four_free`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_le_of_cliqueFree_three_of_cycleGraph_four_free`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_of_ediam_le_three`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_of_connected_of_diam_le_three`,
  `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_of_diam_eq_three`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_zagreb_of_ediam_le_three`,
  `Papers.arxiv_1603_06099.wienerIndex_eq_zagreb_of_connected_of_diam_le_three`:
  repaired $\{C_3, C_4\}$-free distance-$2$ count, Wiener polarity bound and equality, and
  Zagreb–Wiener relation.
* `Papers.arxiv_1603_06099.IsSunGraph.wienerIndex_ne_unrepaired_zagreb`,
  `Papers.arxiv_1603_06099.IsKSunGraph.wienerIndex_eq_zagreb_corrected`,
  `Papers.arxiv_1603_06099.IsSunGraph.wienerIndex_eq_zagreb_corrected`:
  universal refutation of the un-corrected formula on sun graphs and the exact repaired sun-graph
  Zagreb–Wiener identities.
* `Papers.arxiv_1603_06099.sunGraph_three_zagreb_counterexample`,
  `Papers.arxiv_1603_06099.sunGraph_four_zagreb_counterexample`,
  `Papers.arxiv_1603_06099.cycleGraph_three_counterexample`,
  `Papers.arxiv_1603_06099.cycleGraph_four_counterexample`,
  `Papers.arxiv_1603_06099.pathGraph_four_zagreb_witness`,
  `Papers.arxiv_1603_06099.cycleGraph_six_zagreb_witness`:
  standing-assumption-compliant counterexamples, hypothesis-sharpness witnesses, and
  intended-domain joint non-vacuity witnesses.

## Source correspondence

`main.tex` (`arXiv:1603.06099`, `arXiv:1603.06099v1`):
* Section 3, lines 262–266 (first and second Zagreb indices $M_1(G)$ and $M_2(G)$): imported from
  `PaperLib.Combinatorics.TopologicalIndex.Degree` and evaluated on $k$-sun graphs by
  `firstZagrebIndex_sunGraph`, `IsKSunGraph.firstZagrebIndex_eq`, `secondZagrebIndex_sunGraph`,
  and `IsKSunGraph.secondZagrebIndex_eq`.
* Section 3, Lemma 3, lines 279–283 (polarity bound and diameter-$3$ equality): repaired under
  `G.CliqueFree 3` and `(SimpleGraph.cycleGraph 4).Free G` in
  `wienerPolarityIndex_le_of_cliqueFree_three_of_cycleGraph_four_free`,
  `wienerPolarityIndex_eq_of_ediam_le_three`,
  `wienerPolarityIndex_eq_of_connected_of_diam_le_three`, and
  `wienerPolarityIndex_eq_of_diam_eq_three`.
* Section 3, Corollary 4, lines 285–288 (Zagreb–Wiener relation for $\mathrm{diam}(G) \le 3$):
  repaired under $\{C_3, C_4\}$-freeness in `wienerIndex_eq_zagreb_of_ediam_le_three` and
  `wienerIndex_eq_zagreb_of_connected_of_diam_le_three`.
* Section 3, lines 290–296 and Corollary 5 (Zagreb–Wiener relation on sun graphs): refuted in
  `IsSunGraph.wienerIndex_ne_unrepaired_zagreb` and replaced by the exact identities
  `IsKSunGraph.wienerIndex_eq_zagreb_corrected` and `IsSunGraph.wienerIndex_eq_zagreb_corrected`.
* Section 3, Proposition 6, lines 298–313 ($W(G) = n(n - 1) + W_P(G) - m$):
  `wienerIndex_add_card_edgeFinset_of_ediam_le_three`,
  `wienerIndex_eq_of_connected_of_diam_le_three`, `IsSunGraph.wienerIndex_eq`, and
  `IsSunGraph.wienerIndex_real_eq`.

## Formalization notes

* In Section 3 of `arXiv:1603.06099v1` (`main.tex`, lines 279–288), Lemma 3 and Corollary 4
  (citing Behmaram and Yousefi-Azari, 2011) omit the $\{C_3, C_4\}$-freeness hypothesis
  (`G.CliqueFree 3` and `(SimpleGraph.cycleGraph 4).Free G`). Without these hypotheses, both
  Lemma 3 (inequality and equality at diameter $3$) and Corollary 4 fail on connected graphs
  (`sunGraph_three_zagreb_counterexample`, `sunGraph_four_zagreb_counterexample`), and both
  freeness conditions are individually necessary (`cycleGraph_three_counterexample`,
  `cycleGraph_four_counterexample`). Under $\{C_3, C_4\}$-freeness, both the inequality and the
  diameter-bounded equalities hold
  (`wienerPolarityIndex_le_of_cliqueFree_three_of_cycleGraph_four_free`,
  `wienerPolarityIndex_eq_of_ediam_le_three`, `wienerIndex_eq_zagreb_of_ediam_le_three`).
* In Section 3 of `arXiv:1603.06099v1` (`main.tex`, lines 290–296), Corollary 5 applies the
  un-corrected Corollary 4 to sun graphs. Since every $k$-sun graph ($k \ge 3$) contains triangles
  (and for $k \ge 4$ also $4$-cycles), the un-corrected formula fails on every sun graph
  (`IsSunGraph.wienerIndex_ne_unrepaired_zagreb`), with positive discrepancy
  $k(k^2 - k + 4)/2 = n(n^2 - 2n + 16)/16$; the exact identities are
  `IsKSunGraph.wienerIndex_eq_zagreb_corrected` and `IsSunGraph.wienerIndex_eq_zagreb_corrected`.
* In Section 3 of `arXiv:1603.06099v1` (`main.tex`, lines 303–312), the proof of Proposition 6
  invokes the un-corrected Lemma 3 and Corollary 5 and writes
  $M_1(G) = n(n - 1) + W_P(G) - m$ (line 306) and
  $W(G) = \frac{3n(n - 1)}{2} - \frac{1}{2}n(n - 1) + W_P(G) - m - m$ (lines 308–309). The
  statement of Proposition 6 ($W(G) = n(n - 1) + W_P(G) - m$) nevertheless holds unconditionally
  for every finite simple graph with extended diameter at most $3$ and for every sun graph
  (`wienerIndex_add_card_edgeFinset_of_ediam_le_three`, `IsSunGraph.wienerIndex_eq`).
-/

public section

open scoped Finset

namespace Papers.arxiv_1603_06099

/-! ### 1. First and Second Zagreb Indices of `k`-Sun Graphs -/

section ZagrebIndices

variable {V : Type*}

private lemma natCast_pred_mul (n : ℕ) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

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

private lemma two_mul_edgeWeightSum_eq_sum_neighborFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    2 * G.edgeWeightSum w hw = ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
  classical
  have h1 : ∑ d : G.Dart, w d.fst d.snd = 2 * G.edgeWeightSum w hw := by
    rw [G.edgeWeightSum_def w hw, ← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
      (t := G.edgeFinset) fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      let d₀ : G.Dart := ⟨(u, v), huv⟩
      have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} :=
        SimpleGraph.Dart.edge_fiber d₀
      rw [hfib, Finset.sum_pair d₀.symm_ne.symm]
      change w u v + w v u = 2 * w u v
      rw [hw v u, two_mul]
  have h2 : ∑ d : G.Dart, w d.fst d.snd = ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (G.mem_neighborFinset u d.snd).mpr <| by
        have hf : d.fst = u := (Finset.mem_filter.mp hd).2
        simpa [hf] using d.adj)
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
        have hf₁ : d₁.fst = u := (Finset.mem_filter.mp hd₁).2
        have hf₂ : d₂.fst = u := (Finset.mem_filter.mp hd₂).2
        rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
        change a₁ = u at hf₁; change a₂ = u at hf₂; change b₁ = b₂ at hsnd
        subst hf₁ hf₂ hsnd; rfl)
      (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2])
  exact h1.symm.trans h2

/-- Exact first Zagreb index of the canonical `k`-sun graph (`3 ≤ k`):
`M_1(sunGraph k) = k * (k^2 + 2 * k + 5)`. -/
theorem firstZagrebIndex_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    (sunGraph k).firstZagrebIndex = (k : ℝ) * ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 5) := by
  rw [(sunGraph k).firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type]
  simp only [degree_sunGraph_inl hk, degree_sunGraph_inr hk, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Exact first Zagreb index of any `k`-sun graph `G`:
`M_1(G) = k * (k^2 + 2 * k + 5)`. -/
theorem IsKSunGraph.firstZagrebIndex_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : IsKSunGraph k G) :
    G.firstZagrebIndex = (k : ℝ) * ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 5) := by
  rw [hG.iso.firstZagrebIndex_eq, firstZagrebIndex_sunGraph hG.three_le]

/-- Exact second Zagreb index of the canonical `k`-sun graph (`3 ≤ k`):
`M_2(sunGraph k) = k * (k + 1) * (k^2 + 7) / 2`. -/
theorem secondZagrebIndex_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    (sunGraph k).secondZagrebIndex =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) ^ 2 + 7) / 2 := by
  have hk1 : 1 ≤ k := by omega
  have h2m : 2 * (sunGraph k).secondZagrebIndex =
      ∑ u : Fin k ⊕ Fin k,
        ((sunGraph k).degree u : ℝ) *
          ∑ v ∈ (sunGraph k).neighborFinset u, ((sunGraph k).degree v : ℝ) := by
    rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
      two_mul_edgeWeightSum_eq_sum_neighborFinset]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
  rw [Fintype.sum_sum_type] at h2m
  have hinr : ∀ i : Fin k,
      ∑ v ∈ (sunGraph k).neighborFinset (.inr i), ((sunGraph k).degree v : ℝ) =
        2 * ((k : ℝ) + 1) := fun i ↦ by
    have hnbhd : (sunGraph k).neighborFinset (.inr i) =
        {Sum.inl i, Sum.inl (nextFin hk1 i)} := by
      ext (j | j)
      · simp [SimpleGraph.mem_neighborFinset, val_eq_succ_mod_iff_eq_nextFin hk1]
      · simp [SimpleGraph.mem_neighborFinset]
    rw [hnbhd, Finset.sum_pair fun h ↦ nextFin_ne_self (by omega) i (Sum.inl.inj h).symm,
      degree_sunGraph_inl hk, degree_sunGraph_inl hk]
    push_cast; ring
  have hinl : ∀ i : Fin k,
      ∑ v ∈ (sunGraph k).neighborFinset (.inl i), ((sunGraph k).degree v : ℝ) =
        (k : ℝ) ^ 2 + 3 := fun i ↦ by
    let L : Finset (Fin k ⊕ Fin k) := (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
    let R : Finset (Fin k ⊕ Fin k) := {Sum.inr i, Sum.inr (prevFin hk1 i)}
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      rintro _ hL hR; rcases Finset.mem_map.mp hL with ⟨_, _, rfl⟩; simp [R] at hR
    have hnbhd : (sunGraph k).neighborFinset (.inl i) = L ∪ R := by
      ext (j | j)
      · simp [L, R, SimpleGraph.mem_neighborFinset, ne_comm]
      · simp [L, R, SimpleGraph.mem_neighborFinset, eq_succ_mod_iff_eq_prevFin hk1, eq_comm]
    rw [hnbhd, Finset.sum_union hdisj]
    have hL : ∑ v ∈ L, ((sunGraph k).degree v : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) + 1) := by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, degree_sunGraph_inl hk, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    have hR : ∑ v ∈ R, ((sunGraph k).degree v : ℝ) = 4 := by
      rw [Finset.sum_pair fun h ↦ prevFin_ne_self (by omega) i (Sum.inr.inj h).symm,
        degree_sunGraph_inr hk, degree_sunGraph_inr hk]
      norm_num
    rw [hL, hR]; ring
  simp only [degree_sunGraph_inl hk, degree_sunGraph_inr hk, hinl, hinr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2m
  push_cast at h2m
  linarith

/-- Exact second Zagreb index of any `k`-sun graph `G`:
`M_2(G) = k * (k + 1) * (k^2 + 7) / 2`. -/
theorem IsKSunGraph.secondZagrebIndex_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : IsKSunGraph k G) :
    G.secondZagrebIndex = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) ^ 2 + 7) / 2 := by
  rw [hG.iso.secondZagrebIndex_eq, secondZagrebIndex_sunGraph hG.three_le]

end ZagrebIndices

/-! ### 2. Unconditional Wiener–Polarity Identity for Diameter at Most `3` and Sun Graphs -/

section WienerPolarityRelation

variable {V : Type*}

private lemma ediam_le_three_of_connected_of_diam_le_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdiam : G.diam ≤ 3) : G.ediam ≤ 3 := by
  have hcast : (G.diam : ℕ∞) = G.ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hconn.ediam_ne_top
  rw [← hcast]
  exact_mod_cast hdiam

private lemma ediam_le_three_of_diam_eq_three {G : SimpleGraph V} (hdiam : G.diam = 3) :
    G.ediam ≤ 3 := by
  have hne : G.ediam ≠ ⊤ := SimpleGraph.ediam_ne_top_of_diam_ne_zero (by omega)
  have hcast : (G.diam : ℕ∞) = G.ediam := SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne
  rw [← hcast, hdiam]
  exact le_rfl

/-- Unconditional Wiener–polarity relation for any finite simple graph `G` with extended diameter
at most `3`: `G.wienerIndex + #G.edgeFinset = |V| * (|V| - 1) + wienerPolarityIndex G`. -/
theorem wienerIndex_add_card_edgeFinset_of_ediam_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdiam : G.ediam ≤ 3) :
    G.wienerIndex + #G.edgeFinset =
      Fintype.card V * (Fintype.card V - 1) + wienerPolarityIndex G := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hsum := two_mul_sum_distPairCount_Icc_of_ediam_le (D := 3) hdiam
  have hw := wienerIndex_eq_sum_mul_distPairCount_of_ediam_le (D := 3) hdiam
  rw [hIcc] at hsum hw
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, one_mul] at hsum hw
  rw [← distPairCount_one G, wienerPolarityIndex_def]
  omega

/-- For any connected finite simple graph `G` with diameter at most `3`,
`G.wienerIndex = |V| * (|V| - 1) + wienerPolarityIndex G - #G.edgeFinset`. -/
theorem wienerIndex_eq_of_connected_of_diam_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 3) :
    G.wienerIndex =
      Fintype.card V * (Fintype.card V - 1) + wienerPolarityIndex G - #G.edgeFinset := by
  have h := wienerIndex_add_card_edgeFinset_of_ediam_le_three
    (ediam_le_three_of_connected_of_diam_le_three hconn hdiam)
  omega

/-- Every sun graph `G` satisfies
`G.wienerIndex = |V| * (|V| - 1) + wienerPolarityIndex G - #G.edgeFinset`. -/
theorem IsSunGraph.wienerIndex_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSunGraph G) :
    G.wienerIndex =
      Fintype.card V * (Fintype.card V - 1) + wienerPolarityIndex G - #G.edgeFinset :=
  wienerIndex_eq_of_connected_of_diam_le_three hG.connected hG.diam_le_three

/-- Real-valued form of the Wiener–polarity relation for every sun graph `G`:
`(G.wienerIndex : ℝ) = |V| * (|V| - 1) + wienerPolarityIndex G - #G.edgeFinset`. -/
theorem IsSunGraph.wienerIndex_real_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSunGraph G) :
    (G.wienerIndex : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        (wienerPolarityIndex G : ℝ) - (#G.edgeFinset : ℝ) := by
  have h := wienerIndex_add_card_edgeFinset_of_ediam_le_three hG.ediam_le_three
  have hcast : ((G.wienerIndex + #G.edgeFinset : ℕ) : ℝ) =
      ((Fintype.card V * (Fintype.card V - 1) + wienerPolarityIndex G : ℕ) : ℝ) :=
    congrArg Nat.cast h
  push_cast at hcast
  rw [natCast_pred_mul] at hcast
  linarith

end WienerPolarityRelation

/-! ### 3. Repaired `{C_3, C_4}`-Free Distance-2 Count, Polarity Bound, and Zagreb–Wiener Law -/

section TriangleC4Free

variable {V : Type*}

private lemma two_mul_distPairCount_two_eq_sum_deg_mul_pred [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hc4 : (SimpleGraph.cycleGraph 4).Free G) :
    2 * distPairCount G 2 = ∑ w : V, G.degree w * (G.degree w - 1) := by
  classical
  let T : Finset (V × V × V) :=
    Finset.univ.filter fun t ↦ t.2.1 ≠ t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2
  let P₂ : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.dist p.1 p.2 = 2
  have hT_deg : #T = ∑ w : V, G.degree w * (G.degree w - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree, Nat.mul_sub_one,
      ← Finset.offDiag_card (G.neighborFinset w)]
    refine Finset.card_bij (fun t _ ↦ (t.2.1, t.2.2))
      (fun t ht ↦ by
        rcases Finset.mem_filter.mp ht with ⟨htT, rfl⟩
        rcases Finset.mem_filter.mp htT with ⟨_, hne, h1, h2⟩
        exact Finset.mem_offDiag.mpr
          ⟨(G.mem_neighborFinset _ _).mpr h1, (G.mem_neighborFinset _ _).mpr h2, hne⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have hf₁ : t₁.1 = w := (Finset.mem_filter.mp ht₁).2
        have hf₂ : t₂.1 = w := (Finset.mem_filter.mp ht₂).2
        rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        change a₁ = w at hf₁; change a₂ = w at hf₂; subst hf₁ hf₂; rfl)
      (fun p hp ↦ by
        rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
        refine ⟨(w, p.1, p.2), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne,
            (G.mem_neighborFinset w p.1).mp hp1, (G.mem_neighborFinset w p.2).mp hp2⟩, rfl⟩,
          rfl⟩)
  have hT_P2 : #T = #P₂ := by
    refine Finset.card_bij (fun t _ ↦ (t.2.1, t.2.2))
      (fun t ht ↦ by
        rcases Finset.mem_filter.mp ht with ⟨_, hne, h1, h2⟩
        have hnadj : ¬ G.Adj t.2.1 t.2.2 := fun hadj ↦ htri {t.1, t.2.1, t.2.2}
          (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, hadj⟩)
        have hed : G.edist t.2.1 t.2.2 = 2 := SimpleGraph.edist_eq_two_iff.mpr
          ⟨hne, hnadj, ⟨t.1, (G.mem_commonNeighbors).mpr ⟨h1.symm, h2.symm⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [SimpleGraph.dist, hed]; rfl⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        rcases Prod.mk.inj heq with ⟨hu, hv⟩
        rcases t₁ with ⟨w₁, u₁, v₁⟩; rcases t₂ with ⟨w₂, u₂, v₂⟩
        change u₁ = u₂ at hu; change v₁ = v₂ at hv; subst hu hv
        rcases Finset.mem_filter.mp ht₁ with ⟨_, huv, h1u, h1v⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨_, _, h2u, h2v⟩
        by_contra hne
        have hw : w₁ ≠ w₂ := fun heqw ↦ hne (by subst heqw; rfl)
        let f : Fin 4 → V := ![u₁, w₁, v₁, w₂]
        have hinj : Function.Injective f := by
          intro i j hij
          by_contra hijne
          fin_cases i <;> fin_cases j <;> dsimp [f] at hij
          all_goals first
            | exact hijne rfl
            | exact huv hij
            | exact huv hij.symm
            | exact hw hij
            | exact hw hij.symm
            | exact h1u.symm.ne hij
            | exact h1u.ne hij
            | exact h1v.symm.ne hij
            | exact h1v.ne hij
            | exact h2u.symm.ne hij
            | exact h2u.ne hij
            | exact h2v.symm.ne hij
            | exact h2v.ne hij
        let hhom : SimpleGraph.cycleGraph 4 →g G :=
          { toFun := f
            map_rel' := fun {i j} hadj ↦ by
              fin_cases i <;> fin_cases j
              all_goals first
                | exact absurd hadj (by decide)
                | exact h1u.symm
                | exact h1u
                | exact h1v.symm
                | exact h1v
                | exact h2u.symm
                | exact h2u
                | exact h2v.symm
                | exact h2v }
        exact hc4 ⟨⟨hhom, hinj⟩⟩)
      (fun p hp ↦ by
        have hdist : G.dist p.1 p.2 = 2 := (Finset.mem_filter.mp hp).2
        have hr : G.Reachable p.1 p.2 := SimpleGraph.Reachable.of_dist_ne_zero (by omega)
        have hed : G.edist p.1 p.2 = 2 := by rw [← hr.coe_dist_eq_edist, hdist]; rfl
        obtain ⟨hne, _, ⟨w, hw⟩⟩ := SimpleGraph.edist_eq_two_iff.mp hed
        rw [SimpleGraph.mem_commonNeighbors] at hw
        exact ⟨(w, p.1, p.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hw.1.symm, hw.2.symm⟩, rfl⟩)
  rw [two_mul_distPairCount G (by decide), ← hT_P2, hT_deg]

private lemma two_mul_distPairCount_two_add_twice_edges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hc4 : (SimpleGraph.cycleGraph 4).Free G) :
    2 * distPairCount G 2 + 2 * #G.edgeFinset = ∑ w : V, G.degree w ^ 2 := by
  rw [two_mul_distPairCount_two_eq_sum_deg_mul_pred htri hc4,
    ← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases G.degree w with
  | zero => simp
  | succ d => simp; ring

/-- Exact distance-`2` unordered-pair count in any finite `{C_3, C_4}`-free simple graph `G`:
`(distPairCount G 2 : ℝ) = G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ)`. -/
theorem distPairCount_two_of_cliqueFree_three_of_cycleGraph_four_free [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) :
    (distPairCount G 2 : ℝ) = G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) := by
  have h := two_mul_distPairCount_two_add_twice_edges htri hc4
  have hcast : ((2 * distPairCount G 2 + 2 * #G.edgeFinset : ℕ) : ℝ) =
      ((∑ w : V, G.degree w ^ 2 : ℕ) : ℝ) := congrArg Nat.cast h
  push_cast at hcast
  rw [← G.firstZagrebIndex_eq_sum_degree_sq] at hcast
  linarith

private lemma two_mul_sum_distPairCount_le [Fintype V] (G : SimpleGraph V) :
    2 * (distPairCount G 1 + distPairCount G 2 + distPairCount G 3) ≤
      Fintype.card V * (Fintype.card V - 1) := by
  classical
  let P (d : ℕ) : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.dist p.1 p.2 = d
  have hP1 : 2 * distPairCount G 1 = #(P 1) := two_mul_distPairCount G (by decide)
  have hP2 : 2 * distPairCount G 2 = #(P 2) := two_mul_distPairCount G (by decide)
  have hP3 : 2 * distPairCount G 3 = #(P 3) := two_mul_distPairCount G (by decide)
  have hsub : ∀ d : ℕ, 1 ≤ d → P d ⊆ (Finset.univ : Finset V).offDiag := fun d hd p hp ↦ by
    have hdist : G.dist p.1 p.2 = d := (Finset.mem_filter.mp hp).2
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq ↦ ?_⟩
    rw [heq, SimpleGraph.dist_self] at hdist
    omega
  have hdisj : ∀ {a b : ℕ}, a ≠ b → Disjoint (P a) (P b) := fun hab ↦ by
    rw [Finset.disjoint_left]
    intro p ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hunion : P 1 ∪ P 2 ∪ P 3 ⊆ (Finset.univ : Finset V).offDiag :=
    Finset.union_subset (Finset.union_subset (hsub 1 (by decide)) (hsub 2 (by decide)))
      (hsub 3 (by decide))
  have hcard : #(P 1) + #(P 2) + #(P 3) ≤ Fintype.card V * (Fintype.card V - 1) := by
    calc #(P 1) + #(P 2) + #(P 3)
        = #(P 1 ∪ P 2) + #(P 3) := by rw [Finset.card_union_of_disjoint (hdisj (by decide))]
      _ = #(P 1 ∪ P 2 ∪ P 3) := by
          rw [Finset.card_union_of_disjoint
            (Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩)]
      _ ≤ #(Finset.univ : Finset V).offDiag := Finset.card_le_card hunion
      _ = Fintype.card V * (Fintype.card V - 1) := by
          rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  omega

/-- Repaired Wiener polarity inequality for all finite `{C_3, C_4}`-free simple graphs `G`:
`(wienerPolarityIndex G : ℝ) ≤ |V| * (|V| - 1) / 2 - G.firstZagrebIndex / 2`. -/
theorem wienerPolarityIndex_le_of_cliqueFree_three_of_cycleGraph_four_free [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) :
    (wienerPolarityIndex G : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 - G.firstZagrebIndex / 2 := by
  have hle := two_mul_sum_distPairCount_le G
  rw [distPairCount_one G, ← wienerPolarityIndex_def G] at hle
  have h2 := two_mul_distPairCount_two_add_twice_edges htri hc4
  have hnat : ∑ w : V, G.degree w ^ 2 + 2 * wienerPolarityIndex G ≤
      Fintype.card V * (Fintype.card V - 1) := by omega
  have hcast : ((∑ w : V, G.degree w ^ 2 + 2 * wienerPolarityIndex G : ℕ) : ℝ) ≤
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hcast
  rw [natCast_pred_mul, ← G.firstZagrebIndex_eq_sum_degree_sq] at hcast
  linarith

/-- Repaired Wiener polarity equality for finite `{C_3, C_4}`-free simple graphs `G` with
`G.ediam ≤ 3`. -/
theorem wienerPolarityIndex_eq_of_ediam_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hdiam : G.ediam ≤ 3) :
    (wienerPolarityIndex G : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 - G.firstZagrebIndex / 2 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hsum := two_mul_sum_distPairCount_Icc_of_ediam_le (D := 3) hdiam
  rw [hIcc] at hsum
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at hsum
  rw [distPairCount_one G, ← wienerPolarityIndex_def G] at hsum
  have h2 := two_mul_distPairCount_two_add_twice_edges htri hc4
  have hnat : ∑ w : V, G.degree w ^ 2 + 2 * wienerPolarityIndex G =
      Fintype.card V * (Fintype.card V - 1) := by omega
  have hcast : ((∑ w : V, G.degree w ^ 2 + 2 * wienerPolarityIndex G : ℕ) : ℝ) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast at hcast
  rw [natCast_pred_mul, ← G.firstZagrebIndex_eq_sum_degree_sq] at hcast
  linarith

/-- Repaired Wiener polarity equality for connected finite `{C_3, C_4}`-free simple graphs `G`
with `G.diam ≤ 3`. -/
theorem wienerPolarityIndex_eq_of_connected_of_diam_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hdiam : G.diam ≤ 3) :
    (wienerPolarityIndex G : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 - G.firstZagrebIndex / 2 :=
  wienerPolarityIndex_eq_of_ediam_le_three htri hc4
    (ediam_le_three_of_connected_of_diam_le_three hconn hdiam)

/-- Repaired Wiener polarity equality for finite `{C_3, C_4}`-free simple graphs `G` with
`G.diam = 3` (which forces `G.ediam = 3` without requiring a separate connectedness binder). -/
theorem wienerPolarityIndex_eq_of_diam_eq_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hdiam : G.diam = 3) :
    (wienerPolarityIndex G : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 - G.firstZagrebIndex / 2 :=
  wienerPolarityIndex_eq_of_ediam_le_three htri hc4 (ediam_le_three_of_diam_eq_three hdiam)

/-- Repaired Zagreb–Wiener relation for finite `{C_3, C_4}`-free simple graphs `G` with
`G.ediam ≤ 3`:
`(G.wienerIndex : ℝ) = 3 * |V| * (|V| - 1) / 2 - G.firstZagrebIndex / 2 - #G.edgeFinset`. -/
theorem wienerIndex_eq_zagreb_of_ediam_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hdiam : G.ediam ≤ 3) :
    (G.wienerIndex : ℝ) =
      3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 -
        G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) := by
  have hw := wienerIndex_add_card_edgeFinset_of_ediam_le_three hdiam
  have hcast : ((G.wienerIndex + #G.edgeFinset : ℕ) : ℝ) =
      ((Fintype.card V * (Fintype.card V - 1) + wienerPolarityIndex G : ℕ) : ℝ) :=
    congrArg Nat.cast hw
  push_cast at hcast
  rw [natCast_pred_mul] at hcast
  have hwp := wienerPolarityIndex_eq_of_ediam_le_three htri hc4 hdiam
  linarith

/-- Repaired Zagreb–Wiener relation for connected finite `{C_3, C_4}`-free simple graphs `G`
with `G.diam ≤ 3`. -/
theorem wienerIndex_eq_zagreb_of_connected_of_diam_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hdiam : G.diam ≤ 3) :
    (G.wienerIndex : ℝ) =
      3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 -
        G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) :=
  wienerIndex_eq_zagreb_of_ediam_le_three htri hc4
    (ediam_le_three_of_connected_of_diam_le_three hconn hdiam)

end TriangleC4Free

/-! ### 4. Refutation of Un-Corrected Formula and Exact Sun-Graph Identities -/

section RepairedSunGraphZagreb

variable {V : Type*}

/-- Exact repaired Zagreb–Wiener identity for any `k`-sun graph `G`:
`(G.wienerIndex : ℝ) = 3 * n * (n - 1) / 2 - M_1(G) / 2 - m + k * (k^2 - k + 4) / 2`. -/
theorem IsKSunGraph.wienerIndex_eq_zagreb_corrected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsKSunGraph k G) :
    (G.wienerIndex : ℝ) =
      3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 -
        G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) +
        (k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 4) / 2 := by
  have hm : (2 : ℝ) * (#G.edgeFinset : ℝ) = (k : ℝ) * ((k : ℝ) + 3) := by
    have h2m := hG.two_mul_card_edgeFinset
    have hcast : ((2 * #G.edgeFinset : ℕ) : ℝ) = ((k * (k + 3) : ℕ) : ℝ) := congrArg Nat.cast h2m
    push_cast at hcast
    exact hcast
  have hn : (Fintype.card V : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hG.card_verts
  have hM1 := hG.firstZagrebIndex_eq
  have hW := hG.wienerIndex_real_eq
  rw [hn, hM1, hW]
  linarith

/-- Exact repaired Zagreb–Wiener identity for any sun graph `G`, expressed purely in terms of
`n = Fintype.card V`, `M_1(G)`, and `m = #G.edgeFinset`. -/
theorem IsSunGraph.wienerIndex_eq_zagreb_corrected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSunGraph G) :
    (G.wienerIndex : ℝ) =
      3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 -
        G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 16) / 16 := by
  obtain ⟨k, hk⟩ := (isSunGraph_iff G).mp hG
  have hn : (Fintype.card V : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk.card_verts
  rw [hk.wienerIndex_eq_zagreb_corrected, hn]
  ring

/-- The un-corrected Zagreb–Wiener formula fails on every sun graph `G`, since the correction term
`k * (k^2 - k + 4) / 2` is strictly positive for all `k ≥ 3`. -/
theorem IsSunGraph.wienerIndex_ne_unrepaired_zagreb [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSunGraph G) :
    (G.wienerIndex : ℝ) ≠
      3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 -
        G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) := by
  obtain ⟨k, hk⟩ := (isSunGraph_iff G).mp hG
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.three_le
  have hpos : 0 < (k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 4) / 2 := by nlinarith
  rw [hk.wienerIndex_eq_zagreb_corrected]
  linarith

end RepairedSunGraphZagreb

/-! ### 5. Standing-Assumption-Compliant Counterexamples and Joint Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

private lemma cycleGraph_not_adj_of_diff_two {n : ℕ} [NeZero n] (hn : 4 ≤ n) {x y : Fin n}
    (hxy : x - y = (1 : Fin n) + 1) : ¬ (SimpleGraph.cycleGraph n).Adj x y := by
  have hv1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have hv2 : ((1 : Fin n) + 1).val = 2 := by rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega)]
  have h2ne : (1 : Fin n) + 1 ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; rw [hv2, Fin.val_zero] at hv; omega
  have hvm2 : (-((1 : Fin n) + 1)).val = n - 2 := by
    rw [Fin.val_neg, hv2, ite_eq_right_iff.mpr fun h ↦ absurd h h2ne]
  have hyx : y - x = -((1 : Fin n) + 1) := by rw [← hxy]; abel
  intro hadj
  have h' := SimpleGraph.cycleGraph_adj'.mp hadj
  rw [hxy, hyx, hv2, hvm2] at h'
  omega

private lemma cycleGraph_cliqueFree_three {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).CliqueFree 3 := by
  have : NeZero n := ⟨by omega⟩
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | hab' <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hac with rfl | hac'
  · exact hbc.ne rfl
  · refine cycleGraph_not_adj_of_diff_two hn ?_ hbc
    calc (a + 1) - c = (c + 1 + 1) - c := by rw [← hac']
      _ = 1 + 1 := by abel
  · refine cycleGraph_not_adj_of_diff_two hn ?_ hbc.symm
    calc (a + 1) - b = (b + 1 + 1) - b := by rw [← hab']
      _ = 1 + 1 := by abel
  · exact hbc.ne (add_right_cancel (hab'.symm.trans hac'))

private lemma cycleGraph_four_free_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  intro ⟨f⟩
  have hadj01 : (SimpleGraph.cycleGraph n).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have hadj12 : (SimpleGraph.cycleGraph n).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have hadj23 : (SimpleGraph.cycleGraph n).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have hadj30 : (SimpleGraph.cycleGraph n).Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h20 : f 2 ≠ f 0 := f.injective.ne (by decide)
  have h4ne : ((1 : Fin n) + 1) + ((1 : Fin n) + 1) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Nat.mod_eq_of_lt (by omega : 2 + 2 < n),
      Fin.val_zero] at hv
    omega
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj01 with h1 | h1 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj30.symm with h3 | h3
  · exact h13 (h1.trans h3.symm)
  · have h2a : f 2 = f 0 + ((1 : Fin n) + 1) := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj12 with h2 | h2
      · rw [h2, h1, add_assoc]
      · exact False.elim (h20 (add_right_cancel (b := 1) (h2.symm.trans h1)))
    have h2b : f 2 + ((1 : Fin n) + 1) = f 0 := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj23.symm with h2 | h2
      · exact False.elim (h20 (h2.trans h3.symm))
      · rw [← add_assoc, ← h2, ← h3]
    have h4 : ((1 : Fin n) + 1) + ((1 : Fin n) + 1) = 0 := by
      calc ((1 : Fin n) + 1) + ((1 : Fin n) + 1)
          = (f 0 + ((1 : Fin n) + 1) + ((1 : Fin n) + 1)) - f 0 := by abel
        _ = (f 2 + ((1 : Fin n) + 1)) - f 0 := by rw [← h2a]
        _ = f 0 - f 0 := by rw [h2b]
        _ = 0 := sub_self _
    exact h4ne h4
  · have h2a : f 2 + ((1 : Fin n) + 1) = f 0 := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj12 with h2 | h2
      · exact False.elim (h20 (h2.trans h1.symm))
      · rw [← add_assoc, ← h2, ← h1]
    have h2b : f 2 = f 0 + ((1 : Fin n) + 1) := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj23.symm with h2 | h2
      · rw [h2, h3, add_assoc]
      · exact False.elim (h20 (add_right_cancel (b := 1) (h2.symm.trans h3)))
    have h4 : ((1 : Fin n) + 1) + ((1 : Fin n) + 1) = 0 := by
      calc ((1 : Fin n) + 1) + ((1 : Fin n) + 1)
          = (f 0 + ((1 : Fin n) + 1) + ((1 : Fin n) + 1)) - f 0 := by abel
        _ = (f 2 + ((1 : Fin n) + 1)) - f 0 := by rw [← h2b]
        _ = f 0 - f 0 := by rw [h2a]
        _ = 0 := sub_self _
    exact h4ne h4
  · exact h13 (add_right_cancel (h1.symm.trans h3))

/-- Counterexample on the connected `3`-sun graph `sunGraph 3`:
`diam = 2 ≤ 3`, `M_1 = 60`, `M_2 = 96`, `W_P = 0 > -15 = n(n - 1)/2 - M_1/2`, and
`W = 21 ≠ 6 = 3n(n - 1)/2 - M_1/2 - m`. -/
theorem sunGraph_three_zagreb_counterexample :
    (sunGraph 3).Connected ∧ IsKSunGraph 3 (sunGraph 3) ∧ (sunGraph 3).diam = 2 ∧
      (sunGraph 3).firstZagrebIndex = 60 ∧ (sunGraph 3).secondZagrebIndex = 96 ∧
      wienerPolarityIndex (sunGraph 3) = 0 ∧
      (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) * ((Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) - 1) / 2 -
          (sunGraph 3).firstZagrebIndex / 2 <
        (wienerPolarityIndex (sunGraph 3) : ℝ) ∧
      (sunGraph 3).wienerIndex = 21 ∧
      ((sunGraph 3).wienerIndex : ℝ) ≠
        3 * (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) *
            ((Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) - 1) / 2 -
          (sunGraph 3).firstZagrebIndex / 2 - (#(sunGraph 3).edgeFinset : ℝ) := by
  have hconn : (sunGraph 3).Connected := connected_sunGraph (by decide)
  have hsun : IsKSunGraph 3 (sunGraph 3) := isKSunGraph_sunGraph (by decide)
  have hdiam : (sunGraph 3).diam = 2 := diam_sunGraph_three
  have hM1 : (sunGraph 3).firstZagrebIndex = 60 := by
    rw [firstZagrebIndex_sunGraph (by decide)]; norm_num
  have hM2 : (sunGraph 3).secondZagrebIndex = 96 := by
    rw [secondZagrebIndex_sunGraph (by decide)]; norm_num
  have hwp : wienerPolarityIndex (sunGraph 3) = 0 := by
    rw [wienerPolarityIndex_sunGraph (by decide)]
  have hW : (sunGraph 3).wienerIndex = 21 := by
    rw [wienerIndex_sunGraph (by decide)]
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  refine ⟨hconn, hsun, hdiam, hM1, hM2, hwp, ?_, hW,
    hsun.isSunGraph.wienerIndex_ne_unrepaired_zagreb⟩
  rw [hcard, hM1, hwp]
  norm_num

/-- Counterexample on the connected `4`-sun graph `sunGraph 4` of exact diameter `3`:
`diam = 3`, `M_1 = 116`, `M_2 = 230`, `W_P = 2 > -30 = n(n - 1)/2 - M_1/2`, and
`W = 44 ≠ 12 = 3n(n - 1)/2 - M_1/2 - m`. -/
theorem sunGraph_four_zagreb_counterexample :
    (sunGraph 4).Connected ∧ IsKSunGraph 4 (sunGraph 4) ∧ (sunGraph 4).diam = 3 ∧
      (sunGraph 4).firstZagrebIndex = 116 ∧ (sunGraph 4).secondZagrebIndex = 230 ∧
      wienerPolarityIndex (sunGraph 4) = 2 ∧
      (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) * ((Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) - 1) / 2 -
          (sunGraph 4).firstZagrebIndex / 2 <
        (wienerPolarityIndex (sunGraph 4) : ℝ) ∧
      (sunGraph 4).wienerIndex = 44 ∧
      ((sunGraph 4).wienerIndex : ℝ) ≠
        3 * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) *
            ((Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) - 1) / 2 -
          (sunGraph 4).firstZagrebIndex / 2 - (#(sunGraph 4).edgeFinset : ℝ) := by
  have hconn : (sunGraph 4).Connected := connected_sunGraph (by decide)
  have hsun : IsKSunGraph 4 (sunGraph 4) := isKSunGraph_sunGraph (by decide)
  have hdiam : (sunGraph 4).diam = 3 := diam_sunGraph_of_four_le (by decide)
  have hM1 : (sunGraph 4).firstZagrebIndex = 116 := by
    rw [firstZagrebIndex_sunGraph (by decide)]; norm_num
  have hM2 : (sunGraph 4).secondZagrebIndex = 230 := by
    rw [secondZagrebIndex_sunGraph (by decide)]; norm_num
  have hwp : wienerPolarityIndex (sunGraph 4) = 2 := by
    rw [wienerPolarityIndex_sunGraph (by decide)]
  have hW : (sunGraph 4).wienerIndex = 44 := by
    rw [wienerIndex_sunGraph (by decide)]
  have hcard : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by decide
  refine ⟨hconn, hsun, hdiam, hM1, hM2, hwp, ?_, hW,
    hsun.isSunGraph.wienerIndex_ne_unrepaired_zagreb⟩
  rw [hcard, hM1, hwp]
  norm_num

/-- Sharpness counterexample for triangle-freeness: `cycleGraph 3` is connected and `C_4`-free,
contains a `3`-clique, has `diam = 1 ≤ 3`, and violates both the polarity bound (`0 > -3`) and the
Zagreb–Wiener formula (`3 ≠ 0`). -/
theorem cycleGraph_three_counterexample :
    (SimpleGraph.cycleGraph 3).Connected ∧
      (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 3) ∧
      ¬ (SimpleGraph.cycleGraph 3).CliqueFree 3 ∧
      (SimpleGraph.cycleGraph 3).diam ≤ 3 ∧
      (Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1) / 2 -
          (SimpleGraph.cycleGraph 3).firstZagrebIndex / 2 <
        (wienerPolarityIndex (SimpleGraph.cycleGraph 3) : ℝ) ∧
      ((SimpleGraph.cycleGraph 3).wienerIndex : ℝ) ≠
        3 * (Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1) / 2 -
          (SimpleGraph.cycleGraph 3).firstZagrebIndex / 2 -
          (#(SimpleGraph.cycleGraph 3).edgeFinset : ℝ) := by
  have hconn : (SimpleGraph.cycleGraph 3).Connected := SimpleGraph.connected_cycleGraph (by decide)
  have hc4 : (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 3) := by
    intro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle
  have hntri : ¬ (SimpleGraph.cycleGraph 3).CliqueFree 3 := fun h ↦
    h Finset.univ ⟨by rw [SimpleGraph.cycleGraph_three_eq_top]; simp, by decide⟩
  have hed : (SimpleGraph.cycleGraph 3).ediam = 1 :=
    (SimpleGraph.isSelfCentered_cycleGraph 3).ediam_eq
  have hdiam : (SimpleGraph.cycleGraph 3).diam ≤ 3 := by
    rw [(SimpleGraph.isSelfCentered_cycleGraph 3).diam_eq]; decide
  have hM1 : (SimpleGraph.cycleGraph 3).firstZagrebIndex = 12 := by
    rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
    simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h2m : 2 * #(SimpleGraph.cycleGraph 3).edgeFinset = 6 := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp [SimpleGraph.cycleGraph_degree_three_le]
  have hm : #(SimpleGraph.cycleGraph 3).edgeFinset = 3 := by omega
  have hwp : wienerPolarityIndex (SimpleGraph.cycleGraph 3) = 0 :=
    wienerPolarityIndex_eq_zero_of_ediam_le_two (hed ▸ by decide)
  have hW : (SimpleGraph.cycleGraph 3).wienerIndex = 3 := by
    rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.wienerIndex_top]
    decide
  refine ⟨hconn, hc4, hntri, hdiam, ?_, ?_⟩
  · rw [Fintype.card_fin, hM1, hwp]; norm_num
  · rw [Fintype.card_fin, hW, hM1, hm]; norm_num

/-- Sharpness counterexample for `C_4`-freeness: `cycleGraph 4` is connected and triangle-free,
contains a copy of `cycleGraph 4`, has `diam = 2 ≤ 3`, and violates both the polarity bound
(`0 > -2`) and the Zagreb–Wiener formula (`8 ≠ 6`). -/
theorem cycleGraph_four_counterexample :
    (SimpleGraph.cycleGraph 4).Connected ∧
      (SimpleGraph.cycleGraph 4).CliqueFree 3 ∧
      ¬ (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 4) ∧
      (SimpleGraph.cycleGraph 4).diam ≤ 3 ∧
      (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) / 2 -
          (SimpleGraph.cycleGraph 4).firstZagrebIndex / 2 <
        (wienerPolarityIndex (SimpleGraph.cycleGraph 4) : ℝ) ∧
      ((SimpleGraph.cycleGraph 4).wienerIndex : ℝ) ≠
        3 * (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) / 2 -
          (SimpleGraph.cycleGraph 4).firstZagrebIndex / 2 -
          (#(SimpleGraph.cycleGraph 4).edgeFinset : ℝ) := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph (by decide)
  have htri : (SimpleGraph.cycleGraph 4).CliqueFree 3 := cycleGraph_cliqueFree_three (by decide)
  have hnc4 : ¬ (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 4) :=
    SimpleGraph.not_free.mpr SimpleGraph.IsContained.rfl
  have hed : (SimpleGraph.cycleGraph 4).ediam = 2 :=
    (SimpleGraph.isSelfCentered_cycleGraph 4).ediam_eq
  have hdiam : (SimpleGraph.cycleGraph 4).diam ≤ 3 := by
    rw [(SimpleGraph.isSelfCentered_cycleGraph 4).diam_eq]; decide
  have hM1 : (SimpleGraph.cycleGraph 4).firstZagrebIndex = 16 := by
    rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
    simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h2m : 2 * #(SimpleGraph.cycleGraph 4).edgeFinset = 8 := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp [SimpleGraph.cycleGraph_degree_three_le]
  have hm : #(SimpleGraph.cycleGraph 4).edgeFinset = 4 := by omega
  have hwp : wienerPolarityIndex (SimpleGraph.cycleGraph 4) = 0 :=
    wienerPolarityIndex_eq_zero_of_ediam_le_two hed.le
  have h2W : 2 * (SimpleGraph.cycleGraph 4).wienerIndex = 16 := by
    rw [(SimpleGraph.cycleGraph 4).two_mul_wienerIndex]
    simp only [SimpleGraph.transmission_def, SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]
    decide
  have hW : (SimpleGraph.cycleGraph 4).wienerIndex = 8 := by omega
  refine ⟨hconn, htri, hnc4, hdiam, ?_, ?_⟩
  · rw [Fintype.card_fin, hM1, hwp]; norm_num
  · rw [Fintype.card_fin, hW, hM1, hm]; norm_num

/-- Intended-domain joint non-vacuity witness on the acyclic tree `pathGraph 4`:
connected, `{C_3, C_4}`-free, `diam = 3`, `W_P = 1`, `M_1 = 10`, `W = 10`, attaining equality in
both the polarity and Zagreb–Wiener identities. -/
theorem pathGraph_four_zagreb_witness :
    (SimpleGraph.pathGraph 4).Connected ∧
      (SimpleGraph.pathGraph 4).CliqueFree 3 ∧
      (SimpleGraph.cycleGraph 4).Free (SimpleGraph.pathGraph 4) ∧
      (SimpleGraph.pathGraph 4).diam = 3 ∧
      wienerPolarityIndex (SimpleGraph.pathGraph 4) = 1 ∧
      (SimpleGraph.pathGraph 4).firstZagrebIndex = 10 ∧
      (SimpleGraph.pathGraph 4).wienerIndex = 10 ∧
      (wienerPolarityIndex (SimpleGraph.pathGraph 4) : ℝ) =
        (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) / 2 -
          (SimpleGraph.pathGraph 4).firstZagrebIndex / 2 ∧
      ((SimpleGraph.pathGraph 4).wienerIndex : ℝ) =
        3 * (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) / 2 -
          (SimpleGraph.pathGraph 4).firstZagrebIndex / 2 -
          (#(SimpleGraph.pathGraph 4).edgeFinset : ℝ) := by
  have hwit := SimpleGraph.wienerIndex_pathGraph_four_witness
  have hconn : (SimpleGraph.pathGraph 4).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by decide)
  have htri : (SimpleGraph.pathGraph 4).CliqueFree 3 := SimpleGraph.cliqueFree_hasse_three
  have hc4 : (SimpleGraph.cycleGraph 4).Free (SimpleGraph.pathGraph 4) := by
    intro ⟨f⟩
    obtain ⟨i, hi⟩ :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩).2 0
    have hdeg_le := f.degree_le i
    rw [SimpleGraph.cycleGraph_degree_three_le, hi] at hdeg_le
    have hdeg0 : (SimpleGraph.pathGraph 4).degree 0 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      decide
    omega
  have hed : (SimpleGraph.pathGraph 4).ediam = 3 := hwit.2.2.2.2.1
  have hdiam : (SimpleGraph.pathGraph 4).diam = 3 := by
    rw [SimpleGraph.diam, hed, ENat.toNat_ofNat]
  have hM1 : (SimpleGraph.pathGraph 4).firstZagrebIndex = 10 := by
    have hsum : ∑ v : Fin 4, (SimpleGraph.pathGraph 4).degree v ^ 2 = 10 := by
      have hdeg : ∀ v : Fin 4, (SimpleGraph.pathGraph 4).degree v =
          #(Finset.univ.filter fun w : Fin 4 ↦ (SimpleGraph.pathGraph 4).Adj v w) := fun v ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      simp_rw [hdeg]
      decide
    rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
    have hcast : ((∑ v : Fin 4, (SimpleGraph.pathGraph 4).degree v ^ 2 : ℕ) : ℝ) = 10 := by
      rw [hsum]; norm_num
    push_cast at hcast
    exact hcast
  have hwp_eq := wienerPolarityIndex_eq_of_diam_eq_three htri hc4 hdiam
  have hwp_real : (wienerPolarityIndex (SimpleGraph.pathGraph 4) : ℝ) = 1 := by
    rw [hwp_eq, Fintype.card_fin, hM1]; norm_num
  have hwp : wienerPolarityIndex (SimpleGraph.pathGraph 4) = 1 := by exact_mod_cast hwp_real
  have hw_eq := wienerIndex_eq_zagreb_of_ediam_le_three htri hc4 hed.le
  refine ⟨hconn, htri, hc4, hdiam, hwp, hM1, hwit.2.1, hwp_eq, hw_eq⟩

/-- Intended-domain joint non-vacuity witness on the non-tree cyclic graph `cycleGraph 6`:
connected, `{C_3, C_4}`-free, `diam = 3`, `W_P = 3`, `M_1 = 24`, `W = 27`, attaining equality in
both the polarity and Zagreb–Wiener identities. -/
theorem cycleGraph_six_zagreb_witness :
    (SimpleGraph.cycleGraph 6).Connected ∧
      (SimpleGraph.cycleGraph 6).CliqueFree 3 ∧
      (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 6) ∧
      (SimpleGraph.cycleGraph 6).diam = 3 ∧
      wienerPolarityIndex (SimpleGraph.cycleGraph 6) = 3 ∧
      (SimpleGraph.cycleGraph 6).firstZagrebIndex = 24 ∧
      (SimpleGraph.cycleGraph 6).wienerIndex = 27 ∧
      (wienerPolarityIndex (SimpleGraph.cycleGraph 6) : ℝ) =
        (Fintype.card (Fin 6) : ℝ) * ((Fintype.card (Fin 6) : ℝ) - 1) / 2 -
          (SimpleGraph.cycleGraph 6).firstZagrebIndex / 2 ∧
      ((SimpleGraph.cycleGraph 6).wienerIndex : ℝ) =
        3 * (Fintype.card (Fin 6) : ℝ) * ((Fintype.card (Fin 6) : ℝ) - 1) / 2 -
          (SimpleGraph.cycleGraph 6).firstZagrebIndex / 2 -
          (#(SimpleGraph.cycleGraph 6).edgeFinset : ℝ) := by
  have hconn : (SimpleGraph.cycleGraph 6).Connected := SimpleGraph.connected_cycleGraph (by decide)
  have htri : (SimpleGraph.cycleGraph 6).CliqueFree 3 := cycleGraph_cliqueFree_three (by decide)
  have hc4 : (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 6) :=
    cycleGraph_four_free_cycleGraph (by decide)
  have hed : (SimpleGraph.cycleGraph 6).ediam = 3 :=
    (SimpleGraph.isSelfCentered_cycleGraph 6).ediam_eq
  have hdiam : (SimpleGraph.cycleGraph 6).diam = 3 := by
    rw [(SimpleGraph.isSelfCentered_cycleGraph 6).diam_eq]
  have hM1 : (SimpleGraph.cycleGraph 6).firstZagrebIndex = 24 := by
    rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
    simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h2m : 2 * #(SimpleGraph.cycleGraph 6).edgeFinset = 12 := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp [SimpleGraph.cycleGraph_degree_three_le]
  have hm : #(SimpleGraph.cycleGraph 6).edgeFinset = 6 := by omega
  have hwp_eq := wienerPolarityIndex_eq_of_diam_eq_three htri hc4 hdiam
  have hwp_real : (wienerPolarityIndex (SimpleGraph.cycleGraph 6) : ℝ) = 3 := by
    rw [hwp_eq, Fintype.card_fin, hM1]; norm_num
  have hwp : wienerPolarityIndex (SimpleGraph.cycleGraph 6) = 3 := by exact_mod_cast hwp_real
  have hw_eq := wienerIndex_eq_zagreb_of_ediam_le_three htri hc4 hed.le
  have hW_real : ((SimpleGraph.cycleGraph 6).wienerIndex : ℝ) = 27 := by
    rw [hw_eq, Fintype.card_fin, hM1, hm]; norm_num
  have hW : (SimpleGraph.cycleGraph 6).wienerIndex = 27 := by exact_mod_cast hW_real
  refine ⟨hconn, htri, hc4, hdiam, hwp, hM1, hW, hwp_eq, hw_eq⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_1603_06099
