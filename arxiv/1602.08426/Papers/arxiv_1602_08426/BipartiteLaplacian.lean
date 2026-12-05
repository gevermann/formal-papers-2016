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

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Bipartite Graph Laplacians and Edge-Averaged Squared Distances

This module provides bipartite graph Laplacian identities, quadratic-form comparisons, edge-averaged
squared distances, and balanced cycle-partition connectedness for `K_{n,n}`, used in the
formalization of Konstantin Makarychev and Yury Makarychev, *"A Union of Euclidean Metric Spaces
is Euclidean"* (`arXiv:1602.08426`, Discrete Analysis 2016:14), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1602_08426.edgeAvgSqDist`: average squared distance over the edge finset of a
  finite simple graph.
* `Papers.arxiv_1602_08426.bipartite_lapMatrix_toLinearMap₂'`: bipartite Laplacian quadratic form.
* `Papers.arxiv_1602_08426.exists_kappa_of_connected_bipartite`: spectral domination of `K_{n,n}`
  by any connected bipartite spanning subgraph via sphere compactness.
* `Papers.arxiv_1602_08426.cycleBipartiteGraph`,
  `Papers.arxiv_1602_08426.cycleComplBipartiteGraph`: balanced bipartite cycle partition of
  `K_{n,n}` for `n ≥ 4`.
-/

namespace Papers.arxiv_1602_08426

public section

private lemma bipartite_sum_adj {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (g : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ) (hsymm : ∀ u v, g u v = g v u) :
    (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, if G.Adj u v then g u v else 0) =
      2 * ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj (Sum.inl i) (Sum.inr j) then g (Sum.inl i) (Sum.inr j) else 0 := by
  have h1 : ∀ i i' : Fin n, ¬ G.Adj (Sum.inl i) (Sum.inl i') := fun i i' h ↦ by
    have hk := hG _ _ h; simp [completeBipartiteGraph_adj] at hk
  have h2 : ∀ j j' : Fin n, ¬ G.Adj (Sum.inr j) (Sum.inr j') := fun j j' h ↦ by
    have hk := hG _ _ h; simp [completeBipartiteGraph_adj] at hk
  rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin n, ((∑ i' : Fin n, if G.Adj (Sum.inl i) (Sum.inl i') then
          g (Sum.inl i) (Sum.inl i') else 0) +
        ∑ j : Fin n, if G.Adj (Sum.inl i) (Sum.inr j) then
          g (Sum.inl i) (Sum.inr j) else 0)) =
      ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj (Sum.inl i) (Sum.inr j) then g (Sum.inl i) (Sum.inr j) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_zero fun i' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (h1 i i'),
        zero_add]
  have hright :
      (∑ j : Fin n, ((∑ i : Fin n, if G.Adj (Sum.inr j) (Sum.inl i) then
          g (Sum.inr j) (Sum.inl i) else 0) +
        ∑ j' : Fin n, if G.Adj (Sum.inr j) (Sum.inr j') then
          g (Sum.inr j) (Sum.inr j') else 0)) =
      ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj (Sum.inl i) (Sum.inr j) then g (Sum.inl i) (Sum.inr j) else 0 := by
    have hz : (∑ j : Fin n, ∑ j' : Fin n, if G.Adj (Sum.inr j) (Sum.inr j') then
        g (Sum.inr j) (Sum.inr j') else 0) = 0 := Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (h2 j j')
    simp_rw [Finset.sum_add_distrib, hz, add_zero]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [G.adj_comm, hsymm]
  rw [hleft, hright, two_mul]

/-- Bipartite Laplacian quadratic form expressed as a sum over cross-edges. -/
theorem bipartite_lapMatrix_toLinearMap₂' {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (x : Fin n ⊕ Fin n → ℝ) :
    Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x =
      ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj (Sum.inl i) (Sum.inr j) then
          (x (Sum.inl i) - x (Sum.inr j)) ^ 2
        else 0 := by
  rw [G.lapMatrix_toLinearMap₂' ℝ x,
    bipartite_sum_adj G hG (fun u v ↦ (x u - x v) ^ 2) (fun u v ↦ by ring)]
  ring

private lemma bipartite_sum_edgeFinset_sym2 {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (g : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ) (hsymm : ∀ u v, g u v = g v u) :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hsymm⟩ e) =
      ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj (Sum.inl i) (Sum.inr j) then g (Sum.inl i) (Sum.inr j) else 0 := by
  classical
  let s : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hbij : (∑ p ∈ s, g (Sum.inl p.1) (Sum.inr p.2)) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hsymm⟩ e := by
    refine Finset.sum_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa [SimpleGraph.mem_edgeFinset] using hp
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all
    · intro e he; induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases u with a | b <;> rcases v with a' | b'
        · have hk := hG _ _ he; simp [completeBipartiteGraph_adj] at hk
        · exact ⟨(a, b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
        · exact ⟨(a', b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩, Sym2.eq_swap⟩
        · have hk := hG _ _ he; simp [completeBipartiteGraph_adj] at hk
    · intro p _; simp
  rw [← hbij, Finset.sum_filter, Fintype.sum_prod_type]

/-- Cardinality of the edge finset of a bipartite subgraph of `K_{n,n}`. -/
theorem bipartite_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) :
    (G.edgeFinset.card : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0 := by
  have h := bipartite_sum_edgeFinset_sym2 G hG (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  have hc : (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e) =
      (G.edgeFinset.card : ℝ) := by
    have h1 : ∀ e : Sym2 (Fin n ⊕ Fin n),
        Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e = 1 := fun e ↦ by
      induction e using Sym2.ind; rfl
    simp [h1]
  exact hc.symm.trans h

/-- Average squared distance $\mathbb{E}_{(u,v) \in E}[\|f(u) - f(v)\|^2]$ over the edge finset
of a finite simple graph `G`. -/
noncomputable def edgeAvgSqDist {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → E) : ℝ :=
  (∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ ‖f u - f v‖ ^ 2,
      fun u v ↦ congrArg (· ^ 2) (norm_sub_rev (f u) (f v))⟩ e) /
    (G.edgeFinset.card : ℝ)

theorem edgeAvgSqDist_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → E) :
    edgeAvgSqDist G f =
      (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ‖f u - f v‖ ^ 2,
          fun u v ↦ congrArg (· ^ 2) (norm_sub_rev (f u) (f v))⟩ e) /
        (G.edgeFinset.card : ℝ) := by
  rfl

/-- Bipartite edge-averaged squared distance over cross-edges. -/
theorem edgeAvgSqDist_bipartite_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (f : Fin n ⊕ Fin n → E) :
    edgeAvgSqDist G f =
      (∑ i : Fin n, ∑ j : Fin n,
        if G.Adj (Sum.inl i) (Sum.inr j) then
          ‖f (Sum.inl i) - f (Sum.inr j)‖ ^ 2
        else 0) /
        (G.edgeFinset.card : ℝ) := by
  rw [edgeAvgSqDist_def, bipartite_sum_edgeFinset_sym2 G hG
    (fun u v ↦ ‖f u - f v‖ ^ 2) (fun u v ↦ congrArg (· ^ 2) (norm_sub_rev (f u) (f v)))]

/-- Difference of real symmetric matrices is positive semidefinite iff their quadratic forms
satisfy `B ≤ A`. -/
theorem posSemidef_sub_iff_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    Matrix.PosSemidef (A - B) ↔
      ∀ x : V → ℝ, Matrix.toLinearMap₂' ℝ B x x ≤ Matrix.toLinearMap₂' ℝ A x x := by
  have hH : (A - B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.sub hB
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hH, fun x ↦ ?_⟩⟩
  · have hnn := h x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      ← Matrix.toLinearMap₂'_apply', ← Matrix.toLinearMap₂'_apply'] at hnn; linarith
  · have hx := h x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      ← Matrix.toLinearMap₂'_apply', ← Matrix.toLinearMap₂'_apply']; linarith

/-- Scalar multiple of a symmetric real matrix is symmetric. -/
theorem isSymm_smul {V : Type*} (r : ℝ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (r • A).IsSymm := by ext i j; simp [hA.apply i j]

/-- For any bipartite subgraph `G` of `K_{n,n}`, `L_K - L_G` is positive semidefinite. -/
theorem posSemidef_lapMatrix_sub_of_le {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) :
    Matrix.PosSemidef
      ((completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ - G.lapMatrix ℝ) := by
  rw [posSemidef_sub_iff_quadratic
    (SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := completeBipartiteGraph (Fin n) (Fin n)))
    (SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := G))]
  intro x
  rw [bipartite_lapMatrix_toLinearMap₂' (completeBipartiteGraph (Fin n) (Fin n)) (fun _ _ h ↦ h),
    bipartite_lapMatrix_toLinearMap₂' G hG]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hK : (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl i) (Sum.inr j) := by
    simp [completeBipartiteGraph_adj]
  by_cases hGij : G.Adj (Sum.inl i) (Sum.inr j) <;> simp [hGij, sq_nonneg]

/-- Balanced bipartite spanning `2n`-cycle in `K_{n,n}` connecting `inl i` to `inr i` and
`inr ((i + 1) % n)`. -/
def cycleBipartiteGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => j.1 = i.1 ∨ j.1 = (i.1 + 1) % n
    | Sum.inr j, Sum.inl i => j.1 = i.1 ∨ j.1 = (i.1 + 1) % n
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

/-- Bipartite complement of `cycleBipartiteGraph n` inside `K_{n,n}`. -/
def cycleComplBipartiteGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => ¬ (j.1 = i.1 ∨ j.1 = (i.1 + 1) % n)
    | Sum.inr j, Sum.inl i => ¬ (j.1 = i.1 ∨ j.1 = (i.1 + 1) % n)
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

/-- Every edge of `cycleBipartiteGraph n` belongs to `K_{n,n}`. -/
theorem cycleBipartiteGraph_le {n : ℕ} (u v : Fin n ⊕ Fin n) :
    (cycleBipartiteGraph n).Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := by
  rcases u with a | b <;> rcases v with a' | b' <;>
    simp [cycleBipartiteGraph, completeBipartiteGraph_adj]

/-- Every edge of `cycleComplBipartiteGraph n` belongs to `K_{n,n}`. -/
theorem cycleComplBipartiteGraph_le {n : ℕ} (u v : Fin n ⊕ Fin n) :
    (cycleComplBipartiteGraph n).Adj u v →
      (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := by
  rcases u with a | b <;> rcases v with a' | b' <;>
    simp [cycleComplBipartiteGraph, completeBipartiteGraph_adj]

/-- `(cycleBipartiteGraph n, cycleComplBipartiteGraph n)` partitions the edges of `K_{n,n}`. -/
theorem cycleBipartiteGraph_part {n : ℕ} (u v : Fin n ⊕ Fin n)
    (hK : (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) :
    (cycleBipartiteGraph n).Adj u v ↔ ¬ (cycleComplBipartiteGraph n).Adj u v := by
  rcases u with a | b <;> rcases v with a' | b'
  · simp [completeBipartiteGraph_adj] at hK
  · dsimp [cycleBipartiteGraph, cycleComplBipartiteGraph]; tauto
  · dsimp [cycleBipartiteGraph, cycleComplBipartiteGraph]; tauto
  · simp [completeBipartiteGraph_adj] at hK

/-- For `n ≥ 4`, `cycleBipartiteGraph n` is connected. -/
theorem cycleBipartiteGraph_connected {n : ℕ} (hn : 4 ≤ n) :
    (cycleBipartiteGraph n).Connected := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hstep : ∀ (k : ℕ) (hk : k < n),
      (cycleBipartiteGraph n).Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨k, hk⟩) := by
    intro k hk; induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      have hm : m < n := by omega
      have h1 : (cycleBipartiteGraph n).Adj (Sum.inl ⟨m, hm⟩) (Sum.inr ⟨m + 1, hk⟩) := by
        simp [cycleBipartiteGraph, Nat.mod_eq_of_lt hk]
      have h2 : (cycleBipartiteGraph n).Adj (Sum.inr ⟨m + 1, hk⟩) (Sum.inl ⟨m + 1, hk⟩) := by
        simp [cycleBipartiteGraph]
      exact (ih hm).trans (h1.reachable.trans h2.reachable)
  have hzero : ∀ w : Fin n ⊕ Fin n,
      (cycleBipartiteGraph n).Reachable (Sum.inl ⟨0, by omega⟩) w := by
    rintro (i | j)
    · exact hstep i.1 i.2
    · have hadj : (cycleBipartiteGraph n).Adj (Sum.inl j) (Sum.inr j) := by
        simp [cycleBipartiteGraph]
      exact (hstep j.1 j.2).trans hadj.reachable
  exact (hzero u).symm.trans (hzero v)

private lemma mod_add_ne_of_two_three {n k : ℕ} (hn : 4 ≤ n) (hk : k = 2 ∨ k = 3) (i : Fin n) :
    ¬ ((i.1 + k) % n = i.1 ∨ (i.1 + k) % n = (i.1 + 1) % n) := by
  have hi := i.2
  have hk_eq : (i.1 + k) % n = if i.1 + k < n then i.1 + k else i.1 + k - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : (i.1 + 1) % n = if i.1 + 1 < n then i.1 + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : i.1 + 1 = n := by omega
      simp [this]
  rw [hk_eq, h1]; rcases hk with rfl | rfl <;> split_ifs <;> omega

/-- For `n ≥ 4`, `cycleComplBipartiteGraph n` is connected. -/
theorem cycleComplBipartiteGraph_connected {n : ℕ} (hn : 4 ≤ n) :
    (cycleComplBipartiteGraph n).Connected := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hadj2 : ∀ i : Fin n, (cycleComplBipartiteGraph n).Adj (Sum.inl i)
      (Sum.inr ⟨(i.1 + 2) % n, Nat.mod_lt _ (by omega)⟩) :=
    fun i ↦ mod_add_ne_of_two_three hn (Or.inl rfl) i
  have hadj3 : ∀ i : Fin n, (cycleComplBipartiteGraph n).Adj (Sum.inl i)
      (Sum.inr ⟨(i.1 + 3) % n, Nat.mod_lt _ (by omega)⟩) :=
    fun i ↦ mod_add_ne_of_two_three hn (Or.inr rfl) i
  have hnext : ∀ i : Fin n, (cycleComplBipartiteGraph n).Reachable (Sum.inl i)
      (Sum.inl ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun i ↦ by
    let i1 : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    let j3 : Fin n := ⟨(i.1 + 3) % n, Nat.mod_lt _ (by omega)⟩
    have hj : j3.1 = (i1.1 + 2) % n := by dsimp [j3, i1]; rw [Nat.mod_add_mod, add_assoc]
    have hB : (cycleComplBipartiteGraph n).Adj (Sum.inl i1) (Sum.inr j3) := by
      simpa [cycleComplBipartiteGraph, hj] using hadj2 i1
    exact (hadj3 i).reachable.trans hB.symm.reachable
  have hstep : ∀ (k : ℕ) (hk : k < n),
      (cycleComplBipartiteGraph n).Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨k, hk⟩) := by
    intro k hk; induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      have hm : m < n := by omega
      simpa [Nat.mod_eq_of_lt hk] using (ih hm).trans (hnext ⟨m, hm⟩)
  have hzero : ∀ w : Fin n ⊕ Fin n,
      (cycleComplBipartiteGraph n).Reachable (Sum.inl ⟨0, by omega⟩) w := by
    rintro (i | j)
    · exact hstep i.1 i.2
    · let i0 : Fin n := ⟨(j.1 + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩
      have hj : j.1 = (i0.1 + 2) % n := by
        dsimp [i0]
        rw [Nat.mod_add_mod, show j.1 + (n - 2) + 2 = j.1 + n by have := j.2; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      exact (hstep i0.1 i0.2).trans
        (SimpleGraph.Adj.reachable (by simpa [cycleComplBipartiteGraph, hj] using hadj2 i0))
  exact (hzero u).symm.trans (hzero v)

/-- Shifting a vector by a constant preserves every graph Laplacian quadratic form. -/
theorem lapMatrix_toLinearMap₂'_sub_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (c : ℝ) :
    Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (fun v ↦ x v - c) (fun v ↦ x v - c) =
      Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x := by
  simp_rw [G.lapMatrix_toLinearMap₂' ℝ, sub_sub_sub_cancel_right]

/-- Any connected bipartite subgraph `G ≤ K_{n,n}` (`n ≥ 1`) satisfies `L_K ⪯ κ L_G` for some
`κ > 0`. -/
theorem exists_kappa_of_connected_bipartite {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n ⊕ Fin n))
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hconn : G.Connected) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ [DecidableRel G.Adj] [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
        Matrix.PosSemidef (κ • G.lapMatrix ℝ -
          (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) := by
  classical
  let V := Fin n ⊕ Fin n
  let K := completeBipartiteGraph (Fin n) (Fin n)
  let S : Set (V → ℝ) := Metric.sphere (0 : V → ℝ) 1 ∩ {x : V → ℝ | ∑ v : V, x v = 0}
  have hS_compact : IsCompact S := (isCompact_sphere (0 : V → ℝ) 1).inter_right
    (isClosed_eq (continuous_finsetSum Finset.univ fun v _ ↦ continuous_apply v) continuous_const)
  let x₀ : V → ℝ := fun v ↦
    if v = Sum.inl ⟨0, hn⟩ then 1 else if v = Sum.inr ⟨0, hn⟩ then -1 else 0
  have hx₀_mem : x₀ ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v ↦ by
          dsimp [x₀]; split_ifs <;> norm_num)
        (by simpa [x₀] using norm_le_pi_norm x₀ (Sum.inl ⟨0, hn⟩))
    · simp only [Set.mem_ofPred_eq, V, Fintype.sum_sum_type, x₀]; simp [Finset.sum_ite_eq']
  let qG : (V → ℝ) → ℝ := fun x ↦ Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x
  have hqG_cont : Continuous qG := by
    have heq : qG = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj (Sum.inl i) (Sum.inr j) then
          (x (Sum.inl i) - x (Sum.inr j)) ^ 2
        else 0 :=
      funext fun x ↦ bipartite_lapMatrix_toLinearMap₂' G hG x
    rw [heq]; refine continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hij : G.Adj (Sum.inl i) (Sum.inr j) <;> simp only [hij, ↓reduceIte]
    · exact ((continuous_apply (Sum.inl i)).sub (continuous_apply (Sum.inr j))).pow 2
    · exact continuous_const
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := hS_compact.exists_isMinOn ⟨x₀, hx₀_mem⟩ hqG_cont.continuousOn
  have hm_pos : 0 < qG xmin := by
    have hnn : 0 ≤ qG xmin := by
      change 0 ≤ Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) xmin xmin
      rw [Matrix.toLinearMap₂'_apply', ← star_trivial xmin]
      exact (SimpleGraph.posSemidef_lapMatrix ℝ G).dotProduct_mulVec_nonneg xmin
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hreach : ∀ u v : V, xmin u = xmin v := fun u v ↦
      (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ xmin).mp h0.symm u v
        (hconn u v)
    let v₀ : V := Sum.inl ⟨0, hn⟩
    have hconst : ∑ v : V, xmin v = (Fintype.card V : ℝ) * xmin v₀ := by
      simp_rw [fun v ↦ hreach v v₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
    have hsum0 : ∑ v : V, xmin v = 0 := hxmin_mem.2
    have hx_zero : xmin v₀ = 0 :=
      (mul_eq_zero.mp (hconst.symm.trans hsum0)).resolve_left hcard_pos.ne'
    have hnorm := hxmin_mem.1
    rw [Metric.mem_sphere, dist_zero_right, show xmin = 0 from funext fun v ↦
      (hreach v v₀).trans hx_zero, norm_zero] at hnorm
    norm_num at hnorm
  let M : ℝ := 4 * (n : ℝ) ^ 2
  let κ : ℝ := M / qG xmin
  have hκ_pos : 0 < κ := div_pos (by positivity) hm_pos
  have hquad_bound : ∀ x : V → ℝ,
      Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x ≤
        κ * Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x := by
    intro x
    let c : ℝ := (∑ v : V, x v) / (2 * (n : ℝ))
    let x' : V → ℝ := fun v ↦ x v - c
    have hx'_sum : ∑ v : V, x' v = 0 := by
      have hcard : (Fintype.card V : ℝ) = 2 * (n : ℝ) := by simp [V]; ring
      simp only [x', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard]
      have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
      dsimp [c]; field_simp [h2n]; ring
    rw [← lapMatrix_toLinearMap₂'_sub_const G x c, ← lapMatrix_toLinearMap₂'_sub_const K x c]
    by_cases hx'0 : x' = 0
    · have hx0 : (fun v ↦ x v - c) = 0 := hx'0
      rw [hx0]
      simp
    · have hnorm_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'0
      let y : V → ℝ := (‖x'‖)⁻¹ • x'
      have hy_mem : y ∈ S :=
        ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne'],
          by simp only [Set.mem_ofPred_eq, y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
            hx'_sum, mul_zero]⟩
      have hyK : Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) y y ≤ M := by
        rw [bipartite_lapMatrix_toLinearMap₂' K (fun _ _ h ↦ h)]
        have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_mem.1
        have hterm : ∀ i j : Fin n,
            (if K.Adj (Sum.inl i) (Sum.inr j) then
              (y (Sum.inl i) - y (Sum.inr j)) ^ 2
            else 0) ≤ 4 := fun i j ↦ by
          have hi : |y (Sum.inl i)| ≤ 1 := by
            simpa [hy_norm, Real.norm_eq_abs] using norm_le_pi_norm y (Sum.inl i)
          have hj : |y (Sum.inr j)| ≤ 1 := by
            simpa [hy_norm, Real.norm_eq_abs] using norm_le_pi_norm y (Sum.inr j)
          have hdiff : |y (Sum.inl i) - y (Sum.inr j)| ≤ 2 := (abs_sub _ _).trans (by linarith)
          have hsq : (y (Sum.inl i) - y (Sum.inr j)) ^ 2 ≤ 4 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (y (Sum.inl i) - y (Sum.inr j))]
          split_ifs <;> linarith
        calc
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = M := by simp [M]; ring
      have hy_le : Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) y y ≤
          κ * Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) y y := by
        have hmul := mul_le_mul_of_nonneg_left (hxmin hy_mem) hκ_pos.le
        have hκm : κ * qG xmin = M := div_mul_cancel₀ M hm_pos.ne'
        linarith
      have hx'_eq : x' = ‖x'‖ • y := by
        ext v; simp [y, smul_eq_mul, mul_inv_cancel_left₀ hnorm_pos.ne']
      have hscale : ∀ (A : Matrix V V ℝ),
          Matrix.toLinearMap₂' ℝ A x' x' = ‖x'‖ ^ 2 * Matrix.toLinearMap₂' ℝ A y y := fun A ↦ by
        conv_lhs => rw [hx'_eq]
        simp only [Matrix.toLinearMap₂'_apply', Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]
        ring
      rw [hscale (K.lapMatrix ℝ), hscale (G.lapMatrix ℝ)]
      nlinarith [sq_nonneg ‖x'‖]
  refine ⟨κ, hκ_pos, fun {dG} {dK} ↦ ?_⟩
  obtain rfl := Subsingleton.elim dG (Classical.decRel G.Adj)
  obtain rfl := Subsingleton.elim dK (Classical.decRel K.Adj)
  rw [posSemidef_sub_iff_quadratic
    (isSymm_smul κ (SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := G)))
    (SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := K))]
  intro x
  simpa [Matrix.toLinearMap₂'_apply'] using hquad_bound x

/-- Any bipartite subgraph `G ≤ K_{n,n}` (`n ≥ 1`) satisfying `(1/2) L_K ⪯ (1 + δ) L_G` has
strictly positive edge count. -/
theorem bipartite_edgeFinset_pos_of_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hupper : Matrix.PosSemidef ((1 + δ) • G.lapMatrix ℝ -
      (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ)) :
    0 < ∑ i : Fin n, ∑ j : Fin n, if G.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0 := by
  let K := completeBipartiteGraph (Fin n) (Fin n)
  rw [← bipartite_card_edgeFinset G hG]
  by_contra h0
  have hcard0 : G.edgeFinset.card = 0 := by
    exact_mod_cast le_antisymm (by linarith : (G.edgeFinset.card : ℝ) ≤ 0) (Nat.cast_nonneg _)
  have hG_bot : G = ⊥ := SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hcard0)
  let hvec : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hcontra := (posSemidef_sub_iff_quadratic
    (isSymm_smul _ (SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := G)))
    (isSymm_smul _ (SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := K)))).mp hupper hvec
  have h0L : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) hvec hvec = 0 := by
    rw [bipartite_lapMatrix_toLinearMap₂' G hG]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ G.Adj (Sum.inl i) (Sum.inr j) := by rw [hG_bot]; simp
    simp [hnot]
  have hKL : Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) hvec hvec = (n : ℝ) * (n : ℝ) := by
    rw [bipartite_lapMatrix_toLinearMap₂' K (fun _ _ h ↦ h)]
    have hadj : ∀ i j : Fin n, K.Adj (Sum.inl i) (Sum.inr j) := fun i j ↦ by
      simp [K, completeBipartiteGraph_adj]
    simp [hadj, hvec]
  simp only [Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hcontra
  rw [← Matrix.toLinearMap₂'_apply', ← Matrix.toLinearMap₂'_apply', h0L, hKL] at hcontra
  have hn_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
  linarith

end

end Papers.arxiv_1602_08426
