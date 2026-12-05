module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Makarychev, Yury Makarychev, "A
   Union of Euclidean Metric Spaces is Euclidean", arXiv:1602.08426,
   https://arxiv.org/abs/1602.08426, DOI: https://doi.org/10.19086/da.876. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Choose.Central

/-!
# Formal Disproofs for Section 3 Edge Decomposition (Lemma 3.1)

This module proves formal disproofs under standard Lean axioms for two mathematical discrepancies
in Section 3 (Lemma 3.1) of Konstantin Makarychev and Yury Makarychev,
*"A Union of Euclidean Metric Spaces is Euclidean"* (`arXiv:1602.08426`, Discrete Analysis
2016:14).

## Main declarations

* `Papers.arxiv_1602_08426.erratum_edge_decomp_upper_small_n`: for every `1 ≤ n ≤ 3` and
  `δ ≥ 0`, no edge-partition `(G₁, G₂)` of `K_{n,n}` satisfies `(1 / 2) L ⪯ (1 + δ) Lᵢ` for
  both `i = 1, 2`.
* `Papers.arxiv_1602_08426.erratum_edge_decomp_small_n`: disproof of the full two-sided edge
  decomposition claim for every `1 ≤ n ≤ 3` and `δ ≥ 0`.
* `Papers.arxiv_1602_08426.erratum_random_edge_decomp_uniform`: for every `c ≥ 0` and all
  sufficiently large `n` (both even and odd), strictly fewer than `2 / 3` of the subgraphs
  `G₁ ≤ K_{n,n}` satisfy `(1 + c / √n)⁻¹ L₁ ⪯ (1 / 2) L ⪯ (1 + c / √n) L₁`.

## Source correspondence

* Section 3, Lemma 3.1 (`makarychev2016.tex:577-582`) — disproved for `1 ≤ n ≤ 3`
  by `erratum_edge_decomp_upper_small_n` and `erratum_edge_decomp_small_n`.
* Section 3, proof of Lemma 3.1 (`makarychev2016.tex:583-589`) — uniform random `G(n, n, 1/2)`
  probability bound `≥ 2 / 3` disproved for all `c ≥ 0` and large `n` by
  `erratum_random_edge_decomp_uniform`.
-/

namespace Papers.arxiv_1602_08426

public section

/-! ### Part 1: Small-`n` counterexamples to Lemma 3.1 (`1 ≤ n ≤ 3`) -/

private lemma card_edgeFinset_completeBipartite (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset.card = n * n := by
  classical
  have hcard :
      (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset.card =
        (Finset.univ : Finset (Fin n × Fin n)).card := by
    refine (Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_).symm
    · intro p _
      simp [completeBipartiteGraph_adj]
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases u with a | b <;> rcases v with a' | b'
        · simp [completeBipartiteGraph_adj] at he
        · exact ⟨(a, b'), Finset.mem_univ _, rfl⟩
        · exact ⟨(a', b), Finset.mem_univ _, Sym2.eq_swap⟩
        · simp [completeBipartiteGraph_adj] at he
  simpa [Finset.card_univ] using hcard

private lemma edgeFinset_card_sum_of_partition {n : ℕ}
    {G₁ G₂ : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG₁ : ∀ u v, G₁.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hG₂ : ∀ u v, G₂.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hpart : ∀ u v, (completeBipartiteGraph (Fin n) (Fin n)).Adj u v →
      (G₁.Adj u v ↔ ¬ G₂.Adj u v)) :
    G₁.edgeFinset.card + G₂.edgeFinset.card =
      (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset.card := by
  classical
  have hdisj : Disjoint G₁ G₂ := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro h₁ h₂
    exact (hpart u v (hG₁ u v h₁)).mp h₁ h₂
  have h_union : G₁.edgeFinset ∪ G₂.edgeFinset =
      (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h ↦ h.elim (hG₁ u v) (hG₂ u v),
        fun hK ↦ (em (G₂.Adj u v)).elim Or.inr (fun h₂ ↦ Or.inl ((hpart u v hK).mpr h₂))⟩
  rw [← Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.mpr hdisj), h_union]

private lemma not_connected_of_card_edgeFinset_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.edgeFinset.card < Fintype.card V - 1) : ¬ G.Connected := by
  intro hc
  have hle := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.card_edgeSet] at hle
  omega

private lemma reachable_completeBipartite {n : ℕ} (hn : 1 ≤ n) (u v : Fin n ⊕ Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).Reachable u v := by
  let i₀ : Fin n := ⟨0, hn⟩
  let K := completeBipartiteGraph (Fin n) (Fin n)
  rcases u with a | b <;> rcases v with a' | b'
  · exact (show K.Adj (Sum.inl a) (Sum.inr i₀) by simp [K]).reachable.trans
      (show K.Adj (Sum.inr i₀) (Sum.inl a') by simp [K]).reachable
  · exact (show K.Adj (Sum.inl a) (Sum.inr b') by simp [K]).reachable
  · exact (show K.Adj (Sum.inr b) (Sum.inl a') by simp [K]).reachable
  · exact (show K.Adj (Sum.inr b) (Sum.inl i₀) by simp [K]).reachable.trans
      (show K.Adj (Sum.inl i₀) (Sum.inr b') by simp [K]).reachable

private lemma not_posSemidef_of_not_connected {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hnc : ¬ G.Connected) (δ : ℝ) :
    ¬ Matrix.PosSemidef ((1 + δ) • G.lapMatrix ℝ -
      (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) := by
  let K := completeBipartiteGraph (Fin n) (Fin n)
  have hne : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hnp : ¬ G.Preconnected := fun hp ↦ hnc ⟨hp⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hnp
  obtain ⟨u₀, v₀, hu₀v₀⟩ := hnp
  let x : Fin n ⊕ Fin n → ℝ := fun v ↦ if G.Reachable u₀ v then 1 else 0
  have hxG : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x = 0 := by
    rw [G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj ℝ x]
    intro i j hij
    have hiff : G.Reachable u₀ i ↔ G.Reachable u₀ j :=
      ⟨fun h ↦ h.trans hij.reachable, fun h ↦ h.trans hij.symm.reachable⟩
    simp [x, hiff]
  have hxK_nonneg : 0 ≤ Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x := by
    rw [Matrix.toLinearMap₂'_apply', ← star_trivial x]
    exact (SimpleGraph.posSemidef_lapMatrix ℝ K).dotProduct_mulVec_nonneg x
  have hxK_ne : Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x ≠ 0 := by
    intro h0
    rw [K.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x] at h0
    have hEq := h0 u₀ v₀ (reachable_completeBipartite hn u₀ v₀)
    simp [x, hu₀v₀] at hEq
  have hxK_pos : 0 < Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x :=
    lt_of_le_of_ne hxK_nonneg hxK_ne.symm
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← Matrix.toLinearMap₂'_apply', ← Matrix.toLinearMap₂'_apply', hxG,
    mul_zero, zero_sub] at hnn
  linarith

/-- For every `1 ≤ n ≤ 3` and every `δ : ℝ` (in particular `δ ≥ 0`), no edge-partition `(G₁, G₂)`
of `K_{n,n}` satisfies the upper spectral inequality `(1 / 2) L ⪯ (1 + δ) Lᵢ` for both
`i = 1, 2`. -/
theorem erratum_edge_decomp_upper_small_n (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 3)
    (δ : ℝ) (G₁ G₂ : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG₁ : ∀ u v, G₁.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hG₂ : ∀ u v, G₂.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hpart : ∀ u v, (completeBipartiteGraph (Fin n) (Fin n)).Adj u v →
      (G₁.Adj u v ↔ ¬ G₂.Adj u v)) :
    ¬ (Matrix.PosSemidef ((1 + δ) • G₁.lapMatrix ℝ -
        (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 + δ) • G₂.lapMatrix ℝ -
        (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ)) := by
  rintro ⟨hpsd₁, hpsd₂⟩
  classical
  have hsum := edgeFinset_card_sum_of_partition hG₁ hG₂ hpart
  rw [card_edgeFinset_completeBipartite] at hsum
  have hcardV : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    simp [two_mul]
  have hlt : G₁.edgeFinset.card < 2 * n - 1 ∨ G₂.edgeFinset.card < 2 * n - 1 := by
    rcases hn with ⟨hn1, hn3⟩
    interval_cases n <;> omega
  rcases hlt with h1 | h2
  · exact not_posSemidef_of_not_connected hn.1 G₁
      (not_connected_of_card_edgeFinset_lt G₁ (by omega)) δ hpsd₁
  · exact not_posSemidef_of_not_connected hn.1 G₂
      (not_connected_of_card_edgeFinset_lt G₂ (by omega)) δ hpsd₂

/-- For every `1 ≤ n ≤ 3` and every `δ : ℝ` (in particular `δ ≥ 0`), no edge-partition `(G₁, G₂)`
of `K_{n,n}` satisfies `(1 + δ)⁻¹ Lᵢ ⪯ (1 / 2) L ⪯ (1 + δ) Lᵢ` for both `i = 1, 2`. -/
theorem erratum_edge_decomp_small_n (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 3)
    (δ : ℝ) (G₁ G₂ : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG₁ : ∀ u v, G₁.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hG₂ : ∀ u v, G₂.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hpart : ∀ u v, (completeBipartiteGraph (Fin n) (Fin n)).Adj u v →
      (G₁.Adj u v ↔ ¬ G₂.Adj u v)) :
    ¬ (Matrix.PosSemidef ((1 + δ) • G₁.lapMatrix ℝ -
        (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
        (1 + δ)⁻¹ • G₁.lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 + δ) • G₂.lapMatrix ℝ -
        (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
        (1 + δ)⁻¹ • G₂.lapMatrix ℝ)) := by
  rintro ⟨hpsd₁, _, hpsd₂, _⟩
  exact erratum_edge_decomp_upper_small_n n hn δ G₁ G₂ hG₁ hG₂ hpart ⟨hpsd₁, hpsd₂⟩

/-! ### Part 2: Disproof of the uniform random `G(n, n, 1/2)` bound -/

private noncomputable def bipartiteSubgraphEquiv (n : ℕ) :
    {G : SimpleGraph (Fin n ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin n) (Fin n)} ≃
      (Fin n → Finset (Fin n)) where
  toFun G i := @Finset.filter (Fin n) (fun j ↦ G.1.Adj (Sum.inl i) (Sum.inr j))
    (Classical.decPred _) Finset.univ
  invFun f :=
    ⟨{ Adj u v := match u, v with
         | Sum.inl i, Sum.inr j => j ∈ f i
         | Sum.inr j, Sum.inl i => j ∈ f i
         | _, _ => False
       symm := ⟨by
         rintro (a | b) (a' | b') h <;> simp_all⟩
       loopless := ⟨by
         rintro (a | b) h <;> simp_all⟩ },
     by
       rintro (a | b) (a' | b') h <;> simp_all [completeBipartiteGraph_adj]⟩
  left_inv G := by
    apply Subtype.ext
    ext u v
    rcases u with a | b <;> rcases v with a' | b'
    · refine ⟨fun h ↦ False.elim h, fun h ↦ ?_⟩
      have hK := G.2 h
      simp [completeBipartiteGraph_adj] at hK
    · simp
    · simp [SimpleGraph.adj_comm]
    · refine ⟨fun h ↦ False.elim h, fun h ↦ ?_⟩
      have hK := G.2 h
      simp [completeBipartiteGraph_adj] at hK
  right_inv f := by
    ext i j
    simp

private lemma degree_inl_eq_card_equiv (n : ℕ)
    (G : {G : SimpleGraph (Fin n ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin n) (Fin n)})
    [DecidableRel G.1.Adj] (i : Fin n) :
    G.1.degree (Sum.inl i) = (bipartiteSubgraphEquiv n G i).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun j _ ↦ Sum.inr j) ?_ ?_ ?_).symm
  · intro j hj
    simp only [bipartiteSubgraphEquiv] at hj
    simpa [SimpleGraph.mem_neighborFinset] using hj
  · intro j₁ _ j₂ _ h
    exact Sum.inr.inj h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hK := G.2 hv
    rcases v with a | b
    · simp [completeBipartiteGraph_adj] at hK
    · exact ⟨b, by simpa [bipartiteSubgraphEquiv] using hv, rfl⟩

private lemma degree_inl_completeBipartite (n : ℕ) (i : Fin n)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).degree (Sum.inl i) = n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (completeBipartiteGraph (Fin n) (Fin n)).neighborFinset (Sum.inl i) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    rcases v with a | b <;> simp [completeBipartiteGraph_adj]
  rw [h, Finset.card_map, Finset.card_fin]

private lemma lapMatrix_diag_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.lapMatrix ℝ v v = (G.degree v : ℝ) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

private lemma degree_le_of_posSemidef_lower {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (G₁ : {G : SimpleGraph (Fin n ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin n) (Fin n)})
    [DecidableRel G₁.1.Adj] [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hpsd : Matrix.PosSemidef ((1 / 2 : ℝ) •
      (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
      (1 + c / Real.sqrt n)⁻¹ • G₁.1.lapMatrix ℝ))
    (i : Fin n) :
    ((bipartiteSubgraphEquiv n G₁ i).card : ℝ) ≤ (1 + c / Real.sqrt n) * ((n : ℝ) / 2) := by
  have hdiag := hpsd.diag_nonneg (i := Sum.inl i)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, lapMatrix_diag_eq_degree,
    degree_inl_completeBipartite, degree_inl_eq_card_equiv] at hdiag
  have hpos : 0 < 1 + c / Real.sqrt n := by
    have : 0 ≤ c / Real.sqrt n := div_nonneg hc (Real.sqrt_nonneg _)
    linarith
  have hmul : (1 + c / Real.sqrt n)⁻¹ * ((bipartiteSubgraphEquiv n G₁ i).card : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) := by
    linarith
  have hres := mul_le_mul_of_nonneg_left hmul hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hres
  linarith

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hquad : 1 ≤ (1 - x) * (2 * x + 1) := by
    nlinarith
  have hexp : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
  have hmul : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp h1x.le)
  have hres := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-2 * x)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring,
    Real.exp_zero, mul_one] at hres
  exact hres

private lemma sum_two_mul_add_one (t : ℕ) :
    ∑ i ∈ Finset.range t, (2 * i + 1) = t ^ 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma choose_two_mul_ge_central_mul_exp (m t : ℕ) (ht : 4 * t ≤ m) :
    ((2 * m).choose m : ℝ) * Real.exp (-2 * (t : ℝ) ^ 2 / (m : ℝ)) ≤
      ((2 * m).choose (m + t) : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hm0 : 0 < m := by omega
  have htm : t ≤ m := by omega
  have hchoose :
      ((2 * m).choose (m + t) : ℝ) * ∏ i ∈ Finset.range t, (m + 1 + i : ℝ) =
        ((2 * m).choose m : ℝ) * ∏ i ∈ Finset.range t, (m - i : ℝ) := by
    clear ht ht0
    induction t with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ m := by omega
      have hratio :
          ((2 * m).choose (m + (k + 1)) : ℝ) * (m + 1 + k : ℝ) =
            ((2 * m).choose (m + k) : ℝ) * (m - k : ℝ) := by
        have hnat := Nat.choose_succ_right_eq (2 * m) (m + k)
        have hsub : 2 * m - (m + k) = m - k := by omega
        rw [hsub] at hnat
        have hcast : (((2 * m).choose (m + k + 1) * (m + k + 1) : ℕ) : ℝ) =
            (((2 * m).choose (m + k) * (m - k) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at hcast
        simpa [add_assoc, add_comm, add_left_comm] using hcast
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc
        ((2 * m).choose (m + (k + 1)) : ℝ) *
            ((∏ i ∈ Finset.range k, (m + 1 + i : ℝ)) * (m + 1 + k : ℝ))
            = (((2 * m).choose (m + (k + 1)) : ℝ) * (m + 1 + k : ℝ)) *
                ∏ i ∈ Finset.range k, (m + 1 + i : ℝ) := by ring
        _ = (((2 * m).choose (m + k) : ℝ) * (m - k : ℝ)) *
                ∏ i ∈ Finset.range k, (m + 1 + i : ℝ) := by rw [hratio]
        _ = (((2 * m).choose (m + k) : ℝ) * ∏ i ∈ Finset.range k, (m + 1 + i : ℝ)) *
                (m - k : ℝ) := by ring
        _ = (((2 * m).choose m : ℝ) * ∏ i ∈ Finset.range k, (m - i : ℝ)) * (m - k : ℝ) := by
            rw [ih hk]
        _ = ((2 * m).choose m : ℝ) *
              ((∏ i ∈ Finset.range k, (m - i : ℝ)) * (m - k : ℝ)) := by ring
  have hprod_pos : 0 < ∏ i ∈ Finset.range t, (m + 1 + i : ℝ) :=
    Finset.prod_pos fun i _ ↦ by positivity
  have hfrac :
      ((2 * m).choose (m + t) : ℝ) =
        ((2 * m).choose m : ℝ) * ∏ i ∈ Finset.range t, ((m - i : ℝ) / (m + 1 + i : ℝ)) := by
    rw [Finset.prod_div_distrib, ← mul_div_assoc]
    exact eq_div_of_mul_eq hprod_pos.ne' hchoose
  have hterm : ∀ i ∈ Finset.range t,
      Real.exp (-2 * ((2 * i + 1 : ℝ) / (m : ℝ))) ≤ (m - i : ℝ) / (m + 1 + i : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmi_pos : (0 : ℝ) < (m : ℝ) + 1 + i := by positivity
    have hx0 : 0 ≤ (2 * (i : ℝ) + 1) / (m : ℝ) := by positivity
    have hx1 : (2 * (i : ℝ) + 1) / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      exact_mod_cast (show (2 * i + 1) * 2 ≤ 1 * m by omega)
    have hexp := exp_neg_two_mul_le_one_sub hx0 hx1
    refine hexp.trans ?_
    rw [one_sub_div hm_pos.ne', div_le_div_iff₀ hm_pos hmi_pos]
    have hi_le : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith
  have hprod_le :
      ∏ i ∈ Finset.range t, Real.exp (-2 * ((2 * i + 1 : ℝ) / (m : ℝ))) ≤
        ∏ i ∈ Finset.range t, ((m - i : ℝ) / (m + 1 + i : ℝ)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) hterm
  have hexp_sum :
      ∏ i ∈ Finset.range t, Real.exp (-2 * ((2 * i + 1 : ℝ) / (m : ℝ))) =
        Real.exp (-2 * (t : ℝ) ^ 2 / (m : ℝ)) := by
    rw [← Real.exp_sum]
    congr 1
    have hsum : (∑ i ∈ Finset.range t, (2 * (i : ℝ) + 1)) = (t : ℝ) ^ 2 := by
      exact_mod_cast sum_two_mul_add_one t
    calc
      ∑ i ∈ Finset.range t, -2 * ((2 * (i : ℝ) + 1) / (m : ℝ))
          = (-2 / (m : ℝ)) * ∑ i ∈ Finset.range t, (2 * (i : ℝ) + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (-2 / (m : ℝ)) * (t : ℝ) ^ 2 := by rw [hsum]
      _ = -2 * (t : ℝ) ^ 2 / (m : ℝ) := by ring
  rw [hfrac, ← hexp_sum]
  exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)

private lemma sixteen_pow_le_centralBinom_sq (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * ((2 * m).choose m) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsucc := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hsucc
    have hmul :
        (k + 1) ^ 2 * ((4 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) =
          4 * (2 * k + 1) ^ 2 * (4 * k + 5) * ((2 * k).choose k) ^ 2 := by
      calc
        (k + 1) ^ 2 * ((4 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2)
            = (4 * k + 5) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) ^ 2 := by ring
        _ = (4 * k + 5) * (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 := by rw [hsucc]
        _ = 4 * (2 * k + 1) ^ 2 * (4 * k + 5) * ((2 * k).choose k) ^ 2 := by ring
    have hpoly :
        16 * (k + 1) ^ 2 * (4 * k + 1) ≤ 4 * (2 * k + 1) ^ 2 * (4 * k + 5) := by
      nlinarith
    have hstep :
        (k + 1) ^ 2 * 16 ^ (k + 1) ≤
          (k + 1) ^ 2 * ((4 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by
      calc
        (k + 1) ^ 2 * 16 ^ (k + 1) = 16 * (k + 1) ^ 2 * 16 ^ k := by rw [pow_succ]; ring
        _ ≤ 16 * (k + 1) ^ 2 * ((4 * k + 1) * ((2 * k).choose k) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = (16 * (k + 1) ^ 2 * (4 * k + 1)) * ((2 * k).choose k) ^ 2 := by ring
        _ ≤ (4 * (2 * k + 1) ^ 2 * (4 * k + 5)) * ((2 * k).choose k) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = (k + 1) ^ 2 * ((4 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) :=
            hmul.symm
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

private lemma centralBinom_lower (m : ℕ) (hm : 1 ≤ m) :
    (4 : ℝ) ^ m / (3 * Real.sqrt m) ≤ ((2 * m).choose m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsq : (16 : ℝ) ^ m ≤ (9 * (m : ℝ)) * (((2 * m).choose m : ℝ) ^ 2) := by
    have hnat : 16 ^ m ≤ (9 * m) * ((2 * m).choose m) ^ 2 := by
      have h1 := sixteen_pow_le_centralBinom_sq m
      have h2 : 4 * m + 1 ≤ 9 * m := by omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    exact_mod_cast hnat
  have hpow : (4 : ℝ) ^ m * (4 : ℝ) ^ m ≤
      (3 * Real.sqrt m * ((2 * m).choose m : ℝ)) *
        (3 * Real.sqrt m * ((2 * m).choose m : ℝ)) := by
    have h16 : (16 : ℝ) ^ m = (4 : ℝ) ^ m * (4 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have h9 : 9 * (m : ℝ) = (3 * Real.sqrt m) * (3 * Real.sqrt m) := by
      calc
        9 * (m : ℝ) = 9 * (Real.sqrt m * Real.sqrt m) := by rw [Real.mul_self_sqrt hm_pos.le]
        _ = (3 * Real.sqrt m) * (3 * Real.sqrt m) := by ring
    nlinarith
  have hprod : (4 : ℝ) ^ m ≤ 3 * Real.sqrt m * ((2 * m).choose m : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h4 : 0 ≤ (4 : ℝ) ^ m := by positivity
    have h3 : 0 ≤ 3 * Real.sqrt m * ((2 * m).choose m : ℝ) := by positivity
    nlinarith
  have hden : 0 < 3 * Real.sqrt m := by positivity
  exact (div_le_iff₀' hden).mpr hprod

private lemma badSets_card_lower_bound (c : ℝ) (hc : 0 ≤ c) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      (1 / 12 : ℝ) * Real.exp (-2 * (c + 2) ^ 2) * (2 : ℝ) ^ n ≤
        ((@Finset.filter (Finset (Fin n)) (fun s : Finset (Fin n) ↦
          (1 + c / Real.sqrt n) * ((n : ℝ) / 2) < (s.card : ℝ))
          (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let M : ℕ := Nat.ceil (c + 2)
  have hM2 : 2 ≤ M := by
    have : 1 < M := Nat.lt_ceil.mpr (by norm_num; linarith)
    omega
  have hcM : c + 2 ≤ (M : ℝ) := Nat.le_ceil (c + 2)
  refine ⟨2 * (16 * M ^ 2), fun n hn ↦ ?_⟩
  let m : ℕ := n / 2
  have hm_ge : 16 * M ^ 2 ≤ m := by omega
  have hm4 : 4 ≤ m := by
    have hMsq : 4 ≤ M ^ 2 := by nlinarith
    omega
  have hm1 : 1 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have hn_le : n ≤ 2 * m + 1 := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_nat_pos : 0 < n := by omega
  have hsqrt_m_ge2 : 2 ≤ Real.sqrt m := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm4)
  have h4M_le_sqrt : 4 * (M : ℝ) ≤ Real.sqrt m := by
    have hsq : (4 * (M : ℝ)) ^ 2 ≤ (m : ℝ) := by
      have : (4 * M) ^ 2 ≤ m := by nlinarith
      exact_mod_cast this
    exact Real.le_sqrt_of_sq_le hsq
  let a : ℕ := Nat.floor ((c + 1) * Real.sqrt m) + 1
  let s : ℕ := Nat.floor (Real.sqrt m)
  let badSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦
      (1 + c / Real.sqrt n) * ((n : ℝ) / 2) < (S.card : ℝ)
  have ht_bound : ∀ t ∈ Finset.Ico a (a + s),
      4 * t ≤ m ∧ (1 + c / Real.sqrt n) * ((n : ℝ) / 2) < ((m + t : ℕ) : ℝ) ∧
        (t : ℝ) ≤ (c + 2) * Real.sqrt m := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rcases ht with ⟨hat, htas⟩
    have hfl1 : (Nat.floor ((c + 1) * Real.sqrt m) : ℝ) ≤ (c + 1) * Real.sqrt m :=
      Nat.floor_le (by positivity)
    have hfl2 : (s : ℝ) ≤ Real.sqrt m := Nat.floor_le (Real.sqrt_nonneg _)
    have ht_le_nat : t ≤ Nat.floor ((c + 1) * Real.sqrt m) + s := by omega
    have ht_le : (t : ℝ) ≤ (c + 2) * Real.sqrt m := by
      have hcast : (t : ℝ) ≤ (Nat.floor ((c + 1) * Real.sqrt m) : ℝ) + (s : ℝ) := by
        exact_mod_cast ht_le_nat
      linarith
    have h4t : 4 * t ≤ m := by
      have hreal : (4 * t : ℝ) ≤ (m : ℝ) := by
        calc
          (4 * t : ℝ) ≤ 4 * ((c + 2) * Real.sqrt m) := by linarith
          _ ≤ 4 * ((M : ℝ) * Real.sqrt m) := by gcongr
          _ = (4 * (M : ℝ)) * Real.sqrt m := by ring
          _ ≤ Real.sqrt m * Real.sqrt m :=
            mul_le_mul_of_nonneg_right h4M_le_sqrt (Real.sqrt_nonneg _)
          _ = m := Real.mul_self_sqrt hm_pos.le
      exact_mod_cast hreal
    have hsqrt_n_le : Real.sqrt n ≤ 2 * Real.sqrt m := by
      have hn4m : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show n ≤ 4 * m by omega)
      calc
        Real.sqrt n ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hn4m
        _ = 2 * Real.sqrt m := by
          rw [show (4 : ℝ) * m = 2 ^ 2 * m by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_nat_pos
    have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hthresh : (1 + c / Real.sqrt n) * ((n : ℝ) / 2) < ((m + t : ℕ) : ℝ) := by
      have hdiv : (c / Real.sqrt n) * ((n : ℝ) / 2) = (c / 2) * Real.sqrt n := by
        calc
          (c / Real.sqrt n) * ((n : ℝ) / 2) =
              (c / 2) * ((Real.sqrt n * Real.sqrt n) / Real.sqrt n) := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
          _ = (c / 2) * Real.sqrt n := by
            rw [mul_div_cancel_right₀ _ hsqrt_n_pos.ne']
      have ha_gt : (c + 1) * Real.sqrt m < (a : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one ((c + 1) * Real.sqrt m)
      have ha_le_t : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast hat
      have hn_half : (n : ℝ) / 2 ≤ (m : ℝ) + 1 / 2 := by
        have : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hn_le
        linarith
      calc
        (1 + c / Real.sqrt n) * ((n : ℝ) / 2)
            = (n : ℝ) / 2 + (c / Real.sqrt n) * ((n : ℝ) / 2) := by ring
        _ = (n : ℝ) / 2 + (c / 2) * Real.sqrt n := by rw [hdiv]
        _ ≤ ((m : ℝ) + 1 / 2) + (c / 2) * (2 * Real.sqrt m) := by gcongr
        _ = (m : ℝ) + 1 / 2 + c * Real.sqrt m := by ring
        _ ≤ (m : ℝ) + (c + 1) * Real.sqrt m := by linarith
        _ < (m : ℝ) + (t : ℝ) := by linarith
        _ = ((m + t : ℕ) : ℝ) := by push_cast; ring
    exact ⟨h4t, hthresh, ht_le⟩
  have hsub_bad :
      (Finset.Ico a (a + s)).biUnion (fun t ↦ (Finset.univ : Finset (Fin n)).powersetCard (m + t)) ⊆
        badSets := by
    intro S hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨t, ht, hSt⟩ := hS
    rw [Finset.mem_powersetCard] at hSt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hSt.2]
    exact (ht_bound t ht).2.1
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.Ico a (a + s)) : Set ℕ)
        (fun t ↦ (Finset.univ : Finset (Fin n)).powersetCard (m + t)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint ((Finset.univ : Finset (Fin n)).powersetCard (m + t₁))
      ((Finset.univ : Finset (Fin n)).powersetCard (m + t₂))
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hne (by omega)
  have hcard_sum :
      ∑ t ∈ Finset.Ico a (a + s), n.choose (m + t) ≤ badSets.card := by
    have hcard_eq :
        ∑ t ∈ Finset.Ico a (a + s), n.choose (m + t) =
          ((Finset.Ico a (a + s)).biUnion
            (fun t ↦ (Finset.univ : Finset (Fin n)).powersetCard (m + t))).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [Finset.card_powersetCard, Finset.card_univ]
    exact hcard_eq ▸ Finset.card_le_card hsub_bad
  have hsum_ge :
      ((s : ℝ) * (((2 * m).choose m : ℝ) * Real.exp (-2 * (c + 2) ^ 2))) ≤
        (badSets.card : ℝ) := by
    have hbad_ge :
        ∑ t ∈ Finset.Ico a (a + s), ((2 * m).choose (m + t) : ℝ) ≤ (badSets.card : ℝ) := by
      have h1 :
          ∑ t ∈ Finset.Ico a (a + s), (2 * m).choose (m + t) ≤
            ∑ t ∈ Finset.Ico a (a + s), n.choose (m + t) :=
        Finset.sum_le_sum fun t _ ↦ Nat.choose_le_choose (m + t) h2m_le
      exact_mod_cast h1.trans hcard_sum
    refine le_trans ?_ hbad_ge
    have hterm_ge : ∀ t ∈ Finset.Ico a (a + s),
        ((2 * m).choose m : ℝ) * Real.exp (-2 * (c + 2) ^ 2) ≤
          ((2 * m).choose (m + t) : ℝ) := by
      intro t ht
      have ⟨h4t, _, ht_le⟩ := ht_bound t ht
      have hcb := choose_two_mul_ge_central_mul_exp m t h4t
      refine le_trans ?_ hcb
      gcongr
      have htsq : (t : ℝ) ^ 2 ≤ (c + 2) ^ 2 * (m : ℝ) := by
        calc
          (t : ℝ) ^ 2 ≤ ((c + 2) * Real.sqrt m) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 2
          _ = (c + 2) ^ 2 * (Real.sqrt m * Real.sqrt m) := by ring
          _ = (c + 2) ^ 2 * (m : ℝ) := by rw [Real.mul_self_sqrt hm_pos.le]
      rw [show -2 * (c + 2) ^ 2 = -(2 * (c + 2) ^ 2) by ring,
        show -2 * (t : ℝ) ^ 2 / (m : ℝ) = -(2 * (t : ℝ) ^ 2 / (m : ℝ)) by ring,
        neg_le_neg_iff, div_le_iff₀ hm_pos]
      linarith
    have hconst :
        ((s : ℝ) * (((2 * m).choose m : ℝ) * Real.exp (-2 * (c + 2) ^ 2))) =
          ∑ _t ∈ Finset.Ico a (a + s),
            ((2 * m).choose m : ℝ) * Real.exp (-2 * (c + 2) ^ 2) := by
      simp [Nat.card_Ico]
    rw [hconst]
    exact Finset.sum_le_sum hterm_ge
  have hs_ge : (1 / 2 : ℝ) * Real.sqrt m ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt m)
    change Real.sqrt m < (s : ℝ) + 1 at hlt
    linarith
  have h4m : (2 : ℝ) ^ n ≤ 2 * (4 : ℝ) ^ m := by
    calc
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * m + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn_le
      _ = 2 * ((2 : ℝ) ^ 2) ^ m := by rw [pow_succ, pow_mul]; ring
      _ = 2 * (4 : ℝ) ^ m := by norm_num
  have hcb := centralBinom_lower m hm1
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  calc
    (1 / 12 : ℝ) * Real.exp (-2 * (c + 2) ^ 2) * (2 : ℝ) ^ n
        ≤ (1 / 12 : ℝ) * Real.exp (-2 * (c + 2) ^ 2) * (2 * (4 : ℝ) ^ m) := by
          gcongr
    _ = ((1 / 2 : ℝ) * Real.sqrt m) *
          (((4 : ℝ) ^ m / (3 * Real.sqrt m)) * Real.exp (-2 * (c + 2) ^ 2)) := by
          field_simp [hsqrt_pos.ne']
          ring
    _ ≤ (s : ℝ) * (((2 * m).choose m : ℝ) * Real.exp (-2 * (c + 2) ^ 2)) := by
          gcongr
    _ ≤ (badSets.card : ℝ) := by convert hsum_ge using 2

private lemma one_sub_pow_lt_two_thirds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n → (1 - α) ^ n < (2 / 3 : ℝ) := by
  let β : ℝ := α / (1 - α)
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos hα0 h1α
  refine ⟨Nat.ceil (1 / β), fun n hn ↦ ?_⟩
  have hn_ge : 1 / β ≤ (n : ℝ) := (Nat.ceil_le).mp hn
  have hnb : 1 ≤ (n : ℝ) * β := by
    have := mul_le_mul_of_nonneg_right hn_ge hβ.le
    rwa [div_mul_cancel₀ _ hβ.ne'] at this
  have hbern : 2 ≤ (1 + β) ^ n := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ β) n
    linarith
  have hinv : 1 + β = (1 - α)⁻¹ := by
    dsimp [β]
    field_simp [h1α.ne']
    ring
  have hpow_pos : 0 < (1 - α) ^ n := pow_pos h1α n
  rw [hinv, inv_pow] at hbern
  have hhalf : (1 - α) ^ n ≤ 1 / 2 := by
    have := inv_anti₀ (by positivity : (0 : ℝ) < 2) hbern
    simpa [one_div] using this
  linarith

/-- For every `c ≥ 0`, for all sufficiently large `n` (both even and odd), strictly fewer than
`2 / 3` of the subgraphs `G₁ ≤ K_{n,n}` satisfy
`(1 + c / √n)⁻¹ L₁ ⪯ (1 / 2) L ⪯ (1 + c / √n) L₁`. -/
theorem erratum_random_edge_decomp_uniform (c : ℝ) (hc : 0 ≤ c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (Nat.card
        {G₁ : {G : SimpleGraph (Fin n ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin n) (Fin n)} //
          ∀ [DecidableRel G₁.1.Adj] [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
            Matrix.PosSemidef ((1 + c / Real.sqrt n) • G₁.1.lapMatrix ℝ -
              (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
            Matrix.PosSemidef
              ((1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
                (1 + c / Real.sqrt n)⁻¹ • G₁.1.lapMatrix ℝ)} : ℝ) <
        (2 / 3 : ℝ) *
          (Nat.card
            {G : SimpleGraph (Fin n ⊕ Fin n) //
              G ≤ completeBipartiteGraph (Fin n) (Fin n)} : ℝ) := by
  classical
  obtain ⟨N₁, hN₁⟩ := badSets_card_lower_bound c hc
  let α : ℝ := (1 / 12 : ℝ) * Real.exp (-2 * (c + 2) ^ 2)
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    have hexp_le : Real.exp (-2 * (c + 2) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (c + 2)])
    dsimp [α]
    linarith
  obtain ⟨N₂, hN₂⟩ := one_sub_pow_lt_two_thirds hα0 hα1
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  let goodSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun s : Finset (Fin n) ↦
      (s.card : ℝ) ≤ (1 + c / Real.sqrt n) * ((n : ℝ) / 2)
  let badSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun s : Finset (Fin n) ↦
      (1 + c / Real.sqrt n) * ((n : ℝ) / 2) < (s.card : ℝ)
  have hpart : goodSets.card + badSets.card = 2 ^ n := by
    have hunion : goodSets ∪ badSets = Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, goodSets,
        badSets, iff_true]
      exact le_or_gt _ _
    have hdisj : Disjoint goodSets badSets := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodSets, badSets] at hs1 hs2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hgood_le : (goodSets.card : ℝ) ≤ (1 - α) * (2 : ℝ) ^ n := by
    have hbad := hN₁ n hn1
    have hbad_eq : badSets.card = (@Finset.filter (Finset (Fin n)) (fun s : Finset (Fin n) ↦
        (1 + c / Real.sqrt n) * ((n : ℝ) / 2) < (s.card : ℝ))
        (Classical.decPred _) Finset.univ).card := by
      congr 1
    have hsum : (goodSets.card : ℝ) + (badSets.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hpart
    dsimp [α]
    linarith
  let goodGraphs := Finset.univ.filter fun
    G₁ : {G : SimpleGraph (Fin n ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin n) (Fin n)} ↦
      ∀ [DecidableRel G₁.1.Adj] [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
        Matrix.PosSemidef ((1 + c / Real.sqrt n) • G₁.1.lapMatrix ℝ -
          (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
        Matrix.PosSemidef
          ((1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
            (1 + c / Real.sqrt n)⁻¹ • G₁.1.lapMatrix ℝ)
  have hcard_graphs :
      goodGraphs.card ≤ (Fintype.piFinset fun _ : Fin n ↦ goodSets).card := by
    refine Finset.card_le_card_of_injOn (bipartiteSubgraphEquiv n) ?_ ?_
    · intro G₁ hG₁
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        goodGraphs] at hG₁
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, degree_le_of_posSemidef_lower hc G₁ hG₁.2 i⟩
    · intro G₁ _ G₂ _ h
      exact (bipartiteSubgraphEquiv n).injective h
  have hpi_card : (Fintype.piFinset fun _ : Fin n ↦ goodSets).card = goodSets.card ^ n := by
    simp [Fintype.card_piFinset]
  have htotal_card :
      Nat.card
        {G : SimpleGraph (Fin n ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin n) (Fin n)} =
        (2 ^ n) ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (bipartiteSubgraphEquiv n), Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
  have hgood_nat_card :
      Nat.card
        {G₁ : {G : SimpleGraph (Fin n ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin n) (Fin n)} //
          ∀ [DecidableRel G₁.1.Adj] [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
            Matrix.PosSemidef ((1 + c / Real.sqrt n) • G₁.1.lapMatrix ℝ -
              (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
            Matrix.PosSemidef
              ((1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
                (1 + c / Real.sqrt n)⁻¹ • G₁.1.lapMatrix ℝ)} =
        goodGraphs.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ n := by positivity
  rw [hgood_nat_card, htotal_card]
  calc
    (goodGraphs.card : ℝ) ≤ ((goodSets.card : ℝ) ^ n) := by
      exact_mod_cast (hcard_graphs.trans_eq hpi_card)
    _ ≤ ((1 - α) * (2 : ℝ) ^ n) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hgood_le n
    _ = (1 - α) ^ n * ((2 : ℝ) ^ n) ^ n := mul_pow (1 - α) ((2 : ℝ) ^ n) n
    _ < (2 / 3 : ℝ) * ((2 : ℝ) ^ n) ^ n := mul_lt_mul_of_pos_right (hN₂ n hn2) hpow_pos
    _ = (2 / 3 : ℝ) * (((2 ^ n) ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

end

end Papers.arxiv_1602_08426
