module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_1610_04711.Defs
public import Papers.arxiv_1610_04711.WeightedExpansion
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Papers.arxiv_1610_04711.GraphPolyTime

/-!
# Executable Polynomial-Time $q$-Expansion Extraction (Lemmas 4 and 5)

This module implements the iterative left-twin maximum-matching algorithm of Lemma 5
(`\label{qset}`, `main.tex:234-243`) and its Lemma 4 (`\label{expansion}`, `main.tex:229-232`)
corollary using `Cslib.Complexity.Graph.maximumMatching`, proving soundness, completeness, and
`Turing.MultiTapeTM.ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section QExpansionCore

open Cslib.Algorithms.Lean.MaxFlow

/-- Build the left-twin `Cslib.Complexity.Graph` on `(As, Bs)` with multiplicity `q` on `As`.
Left vertices are `aIdx * q + r` (`< q * As.length`); right vertices are `q * As.length + bIdx`. -/
@[expose] def buildLeftTwinGraph (q : ℕ) (adj : List (List Bool)) (As Bs : List ℕ) : Graph :=
  let nL := As.length
  let nR := Bs.length
  let offset := q * nL
  let verts := List.range (offset + nR)
  let edges :=
    (List.range nL).flatMap fun aIdx =>
      (List.range q).flatMap fun r =>
        ((List.range nR).filter fun bIdx =>
          (adj.getD (As.getD aIdx 0) []).getD (Bs.getD bIdx 0) false).map fun bIdx =>
            (aIdx * q + r, offset + bIdx)
  ⟨verts, edges⟩

/-- One refinement step of Lemma 5: keep left vertices whose `q` copies are all
saturated by a maximum matching in the left-twin graph, and drop right vertices adjacent to
unsaturated left vertices. -/
@[expose] def qsetStep (q : ℕ) (adj : List (List Bool)) (st : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  let As := st.1
  let Bs := st.2
  if decide (As.length = 0) || decide (Bs.length = 0) then ([], [])
  else
    let T := buildLeftTwinGraph q adj As Bs
    let M := T.maximumMatching
    let satIdx := (List.range As.length).filter fun aIdx =>
      (List.range q).all fun r =>
        M.any fun e => decide (e.1 = aIdx * q + r) || decide (e.2 = aIdx * q + r)
    let As' := satIdx.map fun aIdx => As.getD aIdx 0
    let unsatIdx := (List.range As.length).filter fun aIdx =>
      !(satIdx.any fun k => decide (k = aIdx))
    let unsatA := unsatIdx.map fun aIdx => As.getD aIdx 0
    let Bs' := Bs.filter fun b => !(unsatA.any fun a => (adj.getD a []).getD b false)
    (As', Bs')

/-- **Executable Lemma 5 (`\label{qset}`, `main.tex:234-243`)**: Given `q`, dimensions `nA, nB`,
and bipartite adjacency table `adj`, decide and output a nonempty closed $q$-expansion pair
`(X, Y)` with `X ⊆ [0, nA)` and `Y ⊆ [0, nB)`. -/
@[expose] def findQExpansionCore (q nA nB : ℕ) (adj : List (List Bool)) :
    Option (List ℕ × List ℕ) :=
  let st := (qsetStep q adj)^[nA + 1] (List.range nA, List.range nB)
  if decide (st.1.length = 0) then none else some st

/-- Bipartite `SimpleGraph` on `Fin nA ⊕ Fin nB` determined by adjacency table `adj`. -/
@[expose] def bipGraphOfAdj (nA nB : ℕ) (adj : List (List Bool)) :
    SimpleGraph (Fin nA ⊕ Fin nB) :=
  bipartiteOfRel fun (a : Fin nA) (b : Fin nB) => (adj.getD a.1 []).getD b.1 false = true

theorem bipGraphOfAdj_adj_inl_inr (nA nB : ℕ) (adj : List (List Bool))
    (a : Fin nA) (b : Fin nB) :
    (bipGraphOfAdj nA nB adj).Adj (.inl a) (.inr b) ↔
      (adj.getD a.1 []).getD b.1 false = true := Iff.rfl

instance instDecidableRelBipGraphOfAdjAdj (nA nB : ℕ) (adj : List (List Bool)) :
    DecidableRel (bipGraphOfAdj nA nB adj).Adj :=
  instDecidableRelBipartiteOfRelAdj

private theorem mem_buildLeftTwinGraph_edges_iff {q : ℕ} {adj : List (List Bool)}
    {As Bs : List ℕ} {e : ℕ × ℕ} :
    e ∈ (buildLeftTwinGraph q adj As Bs).edges ↔
      ∃ aIdx < As.length, ∃ r < q, ∃ bIdx < Bs.length,
        (adj.getD (As.getD aIdx 0) []).getD (Bs.getD bIdx 0) false = true ∧
        e = (aIdx * q + r, q * As.length + bIdx) := by
  simp only [buildLeftTwinGraph, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨aIdx, ha, r, hr, bIdx, ⟨hb, hadj⟩, rfl⟩
    exact ⟨aIdx, ha, r, hr, bIdx, hb, hadj, rfl⟩
  · rintro ⟨aIdx, ha, r, hr, bIdx, hb, hadj, rfl⟩
    exact ⟨aIdx, ha, r, hr, bIdx, ⟨hb, hadj⟩, rfl⟩

/-- Bridge `T.maximumMatching` on `buildLeftTwinGraph q adj As Bs` to a maximum bipartite matching
in `Cslib.Algorithms.Lean.MaxFlow.IsMaxMatching`. -/
theorem buildLeftTwinGraph_maxMatching_bridge {q : ℕ} (hq : 1 ≤ q)
    {adj : List (List Bool)} {As Bs : List ℕ} :
    let H : SimpleGraph (Fin As.length ⊕ Fin Bs.length) :=
      bipartiteOfRel fun (i : Fin As.length) (j : Fin Bs.length) =>
        (adj.getD (As.getD i.1 0) []).getD (Bs.getD j.1 0) false = true
    let T := buildLeftTwinGraph q adj As Bs
    let M : Finset ((Fin As.length × Fin q) × Fin Bs.length) :=
      Finset.univ.filter fun p =>
        (p.1.1.1 * q + p.1.2.1, q * As.length + p.2.1) ∈ T.maximumMatching ∨
        (q * As.length + p.2.1, p.1.1.1 * q + p.1.2.1) ∈ T.maximumMatching
    IsMaxMatching (leftTwinBool H q) M ∧
    ∀ (i : Fin As.length) (r : Fin q),
      (∃ j : Fin Bs.length, ((i, r), j) ∈ M) ↔
        T.maximumMatching.any (fun e =>
          decide (e.1 = i.1 * q + r.1) || decide (e.2 = i.1 * q + r.1)) = true := by
  intro H T M
  classical
  have hlt_off : ∀ (i : Fin As.length) (r : Fin q), i.1 * q + r.1 < q * As.length := by
    intro i r
    have h1 : (i.1 + 1) * q ≤ As.length * q := Nat.mul_le_mul_right q i.isLt
    have h2 : i.1 * q + q = (i.1 + 1) * q := by ring
    have h3 : q * As.length = As.length * q := mul_comm _ _
    omega
  have hmemV_L : ∀ (i : Fin As.length) (r : Fin q), i.1 * q + r.1 ∈ T.vertices := fun i r => by
    simp only [T, buildLeftTwinGraph, List.mem_range]
    have := hlt_off i r; omega
  have hmemV_R : ∀ (j : Fin Bs.length), q * As.length + j.1 ∈ T.vertices := fun j => by
    simp only [T, buildLeftTwinGraph, List.mem_range]; omega
  have hL_inj : ∀ {i₁ i₂ : Fin As.length} {r₁ r₂ : Fin q},
      i₁.1 * q + r₁.1 = i₂.1 * q + r₂.1 → i₁ = i₂ ∧ r₁ = r₂ := by
    intro i₁ i₂ r₁ r₂ heq
    have hdiv : i₁.1 = i₂.1 := by
      have h1 := congrArg (· / q) heq
      rw [mul_comm i₁.1 q, mul_comm i₂.1 q,
        Nat.mul_add_div (by omega : 0 < q), Nat.mul_add_div (by omega : 0 < q),
        Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, add_zero, add_zero] at h1
      exact h1
    have hmul : i₁.1 * q = i₂.1 * q := congrArg (· * q) hdiv
    exact ⟨Fin.ext hdiv, Fin.ext (by omega)⟩
  have hmaxT := T.maximumMatchingSubgraph_isMaximumMatching
  have hM_match : IsMatching (leftTwinBool H q) M := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hedge : (p.1.1.1 * q + p.1.2.1, q * As.length + p.2.1) ∈ T.edges := by
        rcases hp with h | h
        · exact (Graph.of_mem_maximumMatching h).1
        · obtain ⟨h1, _, _, _⟩ := Graph.of_mem_maximumMatching h
          obtain ⟨aIdx, ha, r, hr, bIdx, hb, _, heq⟩ := mem_buildLeftTwinGraph_edges_iff.mp h1
          have hlt : aIdx * q + r < q * As.length := hlt_off ⟨aIdx, ha⟩ ⟨r, hr⟩
          have hfst : q * As.length + p.2.1 = aIdx * q + r := congrArg Prod.fst heq
          omega
      obtain ⟨aIdx, ha, r, hr, bIdx, hb, hadj, heq⟩ := mem_buildLeftTwinGraph_edges_iff.mp hedge
      obtain ⟨hi, _⟩ := hL_inj (i₁ := p.1.1) (i₂ := ⟨aIdx, ha⟩) (r₁ := p.1.2) (r₂ := ⟨r, hr⟩)
        (congrArg Prod.fst heq)
      have hj : p.2.1 = bIdx := by
        have hsnd : q * As.length + p.2.1 = q * As.length + bIdx := congrArg Prod.snd heq
        omega
      have hpa : p.1.1.1 = aIdx := congrArg Fin.val hi
      rw [leftTwinBool_eq_true_iff, bipartiteOfRel_adj_inl_inr]
      rwa [hpa, hj]
    · intro u b₁ b₂ h1 h2
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have ha1 := (Graph.maximumMatchingSubgraph_adj_iff T
        ⟨u.1.1 * q + u.2.1, hmemV_L u.1 u.2⟩ ⟨q * As.length + b₁.1, hmemV_R b₁⟩).mpr h1
      have ha2 := (Graph.maximumMatchingSubgraph_adj_iff T
        ⟨u.1.1 * q + u.2.1, hmemV_L u.1 u.2⟩ ⟨q * As.length + b₂.1, hmemV_R b₂⟩).mpr h2
      obtain ⟨w, _, hw_uniq⟩ := hmaxT.isMatching ha1.fst_mem
      have hval : q * As.length + b₁.1 = q * As.length + b₂.1 :=
        congrArg Subtype.val ((hw_uniq _ ha1).trans (hw_uniq _ ha2).symm)
      exact Fin.ext (by omega)
    · intro u₁ u₂ b h1 h2
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have ha1 := (Graph.maximumMatchingSubgraph_adj_iff T
        ⟨q * As.length + b.1, hmemV_R b⟩ ⟨u₁.1.1 * q + u₁.2.1, hmemV_L u₁.1 u₁.2⟩).mpr h1.symm
      have ha2 := (Graph.maximumMatchingSubgraph_adj_iff T
        ⟨q * As.length + b.1, hmemV_R b⟩ ⟨u₂.1.1 * q + u₂.2.1, hmemV_L u₂.1 u₂.2⟩).mpr h2.symm
      obtain ⟨w, _, hw_uniq⟩ := hmaxT.isMatching ha1.fst_mem
      have hval : u₁.1.1 * q + u₁.2.1 = u₂.1.1 * q + u₂.2.1 :=
        congrArg Subtype.val ((hw_uniq _ ha1).trans (hw_uniq _ ha2).symm)
      obtain ⟨hi, hr⟩ := hL_inj hval
      exact Prod.ext hi hr
  have hcard_ge : T.maximumMatching.length ≤ M.card := by
    rw [T.length_maximumMatching]
    have hfinE : T.maximumMatchingSubgraph.edgeSet.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfinE]
    have hbij : ∀ e ∈ hfinE.toFinset,
        ∃ p ∈ M, s((⟨p.1.1.1 * q + p.1.2.1, hmemV_L p.1.1 p.1.2⟩ : {v // v ∈ T.vertices}),
          (⟨q * As.length + p.2.1, hmemV_R p.2⟩ : {v // v ∈ T.vertices})) = e := by
      intro e he
      rw [Set.Finite.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hmem := (Graph.maximumMatchingSubgraph_adj_iff T u v).mp he
        rcases hmem with hm | hm
        · obtain ⟨aIdx, ha, r, hr, bIdx, hb, _, heq⟩ :=
            mem_buildLeftTwinGraph_edges_iff.mp (Graph.of_mem_maximumMatching hm).1
          have hu_eq : u = ⟨aIdx * q + r, hmemV_L ⟨aIdx, ha⟩ ⟨r, hr⟩⟩ :=
            Subtype.ext (congrArg Prod.fst heq)
          have hv_eq : v = ⟨q * As.length + bIdx, hmemV_R ⟨bIdx, hb⟩⟩ :=
            Subtype.ext (congrArg Prod.snd heq)
          refine ⟨((⟨aIdx, ha⟩, ⟨r, hr⟩), ⟨bIdx, hb⟩), ?_, ?_⟩
          · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl (by rw [← heq]; exact hm)
          · rw [hu_eq, hv_eq]
        · obtain ⟨aIdx, ha, r, hr, bIdx, hb, _, heq⟩ :=
            mem_buildLeftTwinGraph_edges_iff.mp (Graph.of_mem_maximumMatching hm).1
          have hv_eq : v = ⟨aIdx * q + r, hmemV_L ⟨aIdx, ha⟩ ⟨r, hr⟩⟩ :=
            Subtype.ext (congrArg Prod.fst heq)
          have hu_eq : u = ⟨q * As.length + bIdx, hmemV_R ⟨bIdx, hb⟩⟩ :=
            Subtype.ext (congrArg Prod.snd heq)
          refine ⟨((⟨aIdx, ha⟩, ⟨r, hr⟩), ⟨bIdx, hb⟩), ?_, ?_⟩
          · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl (by rw [← heq]; exact hm)
          · rw [hu_eq, hv_eq, Sym2.eq_swap]
    have hsub : hfinE.toFinset ⊆ M.image (fun p =>
        s((⟨p.1.1.1 * q + p.1.2.1, hmemV_L p.1.1 p.1.2⟩ : {v // v ∈ T.vertices}),
          (⟨q * As.length + p.2.1, hmemV_R p.2⟩ : {v // v ∈ T.vertices}))) := fun e he => by
      obtain ⟨p, hp, hpe⟩ := hbij e he
      exact Finset.mem_image.mpr ⟨p, hp, hpe⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmaxM : IsMaxMatching (leftTwinBool H q) M := by
    refine ⟨hM_match, fun M' hM' => ?_⟩
    let toEdge : ((Fin As.length × Fin q) × Fin Bs.length) →
        Sym2 {v // v ∈ T.vertices} := fun p =>
      s(⟨p.1.1.1 * q + p.1.2.1, hmemV_L p.1.1 p.1.2⟩,
        ⟨q * As.length + p.2.1, hmemV_R p.2⟩)
    let subM' : T.induced.Subgraph :=
      { verts := {u | ∃ v, ∃ p ∈ M', toEdge p = s(u, v)}
        Adj := fun u v => ∃ p ∈ M', toEdge p = s(u, v)
        adj_sub := by
          rintro u v ⟨p, hp, hpe⟩
          have hadjH := hM'.1 p hp
          rw [leftTwinBool_eq_true_iff, bipartiteOfRel_adj_inl_inr] at hadjH
          have hedge : (p.1.1.1 * q + p.1.2.1, q * As.length + p.2.1) ∈ T.edges :=
            mem_buildLeftTwinGraph_edges_iff.mpr
              ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2.1, p.2.2, hadjH, rfl⟩
          have hlt := hlt_off p.1.1 p.1.2
          have hne : p.1.1.1 * q + p.1.2.1 ≠ q * As.length + p.2.1 := by omega
          simp only [Graph.induced_adj, Graph.toSimpleGraph_adj]
          rcases Sym2.eq_iff.mp hpe with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← congrArg Subtype.val hu, ← congrArg Subtype.val hv]
            exact ⟨hne, Or.inl hedge⟩
          · rw [← congrArg Subtype.val hu, ← congrArg Subtype.val hv]
            exact ⟨hne.symm, Or.inr hedge⟩
        edge_vert := fun h => ⟨_, h⟩
        symm := ⟨by rintro u v ⟨p, hp, hpe⟩; exact ⟨p, hp, hpe.trans Sym2.eq_swap⟩⟩ }
    have hsubM'_match : subM'.IsMatching := by
      intro u hu
      obtain ⟨v, huv⟩ := hu
      refine ⟨v, huv, fun w huw => ?_⟩
      obtain ⟨p₁, hp₁, he₁⟩ := huv
      obtain ⟨p₂, hp₂, he₂⟩ := huw
      have hlt1 := hlt_off p₁.1.1 p₁.1.2
      have hlt2 := hlt_off p₂.1.1 p₂.1.2
      rcases Sym2.eq_iff.mp he₁ with ⟨h1u, h1v⟩ | ⟨h1v, h1u⟩ <;>
        rcases Sym2.eq_iff.mp he₂ with ⟨h2u, h2w⟩ | ⟨h2w, h2u⟩
      · have hu_eq : p₁.1.1.1 * q + p₁.1.2.1 = p₂.1.1.1 * q + p₂.1.2.1 :=
          (congrArg Subtype.val h1u).trans (congrArg Subtype.val h2u).symm
        obtain ⟨hi, hr⟩ := hL_inj hu_eq
        have hp12 : p₁.1 = p₂.1 := Prod.ext hi hr
        have hb : p₁.2 = p₂.2 := hM'.2.1 p₁.1 p₁.2 p₂.2 hp₁ (hp12 ▸ hp₂)
        exact Subtype.ext ((congrArg Subtype.val h2w).symm.trans
          (by rw [← hb]; exact congrArg Subtype.val h1v))
      · have hbad : p₁.1.1.1 * q + p₁.1.2.1 = q * As.length + p₂.2.1 :=
          (congrArg Subtype.val h1u).trans (congrArg Subtype.val h2u).symm
        omega
      · have hbad : q * As.length + p₁.2.1 = p₂.1.1.1 * q + p₂.1.2.1 :=
          (congrArg Subtype.val h1u).trans (congrArg Subtype.val h2u).symm
        omega
      · have hbeq : q * As.length + p₁.2.1 = q * As.length + p₂.2.1 :=
          (congrArg Subtype.val h1u).trans (congrArg Subtype.val h2u).symm
        have hb : p₁.2 = p₂.2 := Fin.ext (by omega)
        have hu12 : p₁.1 = p₂.1 := hM'.2.2 p₁.1 p₂.1 p₁.2 hp₁ (hb ▸ hp₂)
        exact Subtype.ext ((congrArg Subtype.val h2w).symm.trans
          (by rw [← hu12]; exact congrArg Subtype.val h1v))
    have htoEdge_inj : Function.Injective toEdge := by
      intro p₁ p₂ heq
      have hlt1 := hlt_off p₁.1.1 p₁.1.2
      have hlt2 := hlt_off p₂.1.1 p₂.1.2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain ⟨hi, hr⟩ := hL_inj (congrArg Subtype.val h1)
        have h2v : q * As.length + p₁.2.1 = q * As.length + p₂.2.1 := congrArg Subtype.val h2
        exact Prod.ext (Prod.ext hi hr) (Fin.ext (by omega))
      · have h1v : p₁.1.1.1 * q + p₁.1.2.1 = q * As.length + p₂.2.1 := congrArg Subtype.val h1
        omega
    have hsubM'_card : M'.card = subM'.edgeSet.ncard := by
      have hedgeSet : subM'.edgeSet = (M'.image toEdge : Set _) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          change (∃ p ∈ M', toEdge p = s(u, v)) ↔ s(u, v) ∈ (M'.image toEdge : Set _)
          simp
      rw [hedgeSet, Set.ncard_coe_finset, Finset.card_image_of_injective _ htoEdge_inj]
    exact (hsubM'_card.le.trans (T.maximumMatching_cardinality subM' hsubM'_match)).trans hcard_ge
  refine ⟨hmaxM, fun i r => ?_⟩
  simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, h | h⟩
    · exact ⟨(i.1 * q + r.1, q * As.length + j.1), h, Or.inl rfl⟩
    · exact ⟨(q * As.length + j.1, i.1 * q + r.1), h, Or.inr rfl⟩
  · rintro ⟨e, he, h | h⟩
    · obtain ⟨aIdx, ha, r', hr', bIdx, hb, _, heq⟩ :=
        mem_buildLeftTwinGraph_edges_iff.mp (Graph.of_mem_maximumMatching he).1
      rw [heq] at h
      obtain ⟨hi, hr''⟩ := hL_inj (i₁ := i) (i₂ := ⟨aIdx, ha⟩) (r₁ := r) (r₂ := ⟨r', hr'⟩) h.symm
      exact ⟨⟨bIdx, hb⟩, Or.inl (by
        have h1 : i.1 * q + r.1 = aIdx * q + r' := by
          rw [congrArg Fin.val hi, congrArg Fin.val hr'']
        rw [h1, ← heq]; exact he)⟩
    · obtain ⟨aIdx, ha, r', hr', bIdx, hb, _, heq⟩ :=
        mem_buildLeftTwinGraph_edges_iff.mp (Graph.of_mem_maximumMatching he).1
      have hlt := hlt_off i r
      rw [heq] at h; dsimp only at h; omega

/-- Helper: `qsetStep` invariants (subset, nodup, closedness, completeness, and fixed-point
soundness). -/
private theorem qsetStep_invariants {q nA nB : ℕ} (hq : 1 ≤ q) (adj : List (List Bool))
    {As Bs : List ℕ}
    (hAs_nodup : As.Nodup) (hAs_lt : ∀ a ∈ As, a < nA)
    (hBs_nodup : Bs.Nodup) (hBs_lt : ∀ b ∈ Bs, b < nB)
    (hclosed : ∀ a < nA, ∀ b ∈ Bs, (adj.getD a []).getD b false = true → a ∈ As) :
    let st' := qsetStep q adj (As, Bs)
    st'.1.Nodup ∧ (∀ a ∈ st'.1, a ∈ As) ∧
    st'.2.Nodup ∧ (∀ b ∈ st'.2, b ∈ Bs) ∧
    st'.1.length ≤ As.length ∧
    (∀ a < nA, ∀ b ∈ st'.2, (adj.getD a []).getD b false = true → a ∈ st'.1) ∧
    (∀ (X₀ : Finset (Fin nA)) (Y₀ : Finset (Fin nB)),
      X₀.Nonempty → (∀ x ∈ X₀, x.1 ∈ As) → (∀ y ∈ Y₀, y.1 ∈ Bs) →
      leftNeighbors (bipGraphOfAdj nA nB adj) Y₀ ⊆ X₀ →
      HasQExpansion (bipartiteRestrict (bipGraphOfAdj nA nB adj) X₀ Y₀) q →
      (∀ x ∈ X₀, x.1 ∈ st'.1) ∧ (∀ y ∈ Y₀, y.1 ∈ st'.2)) ∧
    (st'.1.length = As.length → 0 < As.length →
      st' = (As, Bs) ∧
      HasQExpansion (bipartiteRestrict (bipGraphOfAdj nA nB adj)
        (Finset.univ.filter fun a : Fin nA => a.1 ∈ As)
        (Finset.univ.filter fun b : Fin nB => b.1 ∈ Bs)) q) := by
  classical
  dsimp only
  unfold qsetStep
  dsimp only
  by_cases hempty : (decide (As.length = 0) || decide (Bs.length = 0)) = true
  · simp only [hempty, ↓reduceIte, List.nodup_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, List.length_nil, Nat.zero_le, true_and]
    refine ⟨?_, fun hlen0 hpos => by omega⟩
    intro X₀ Y₀ hX₀ne hX₀ hY₀ _ hexp
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.length_eq_zero_iff] at hempty
    obtain ⟨x₀, hx₀⟩ := hX₀ne
    rcases hempty with rfl | rfl
    · exact absurd (hX₀ x₀ hx₀) (by simp)
    · obtain ⟨V, _, hVcard, _⟩ := hasQExpansion_iff.mp hexp
      obtain ⟨y₀, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < q) (hVcard ⟨x₀, hx₀⟩))
      exact absurd (hY₀ y₀.1 y₀.2) (by simp)
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    let H : SimpleGraph (Fin As.length ⊕ Fin Bs.length) :=
      bipartiteOfRel fun (i : Fin As.length) (j : Fin Bs.length) =>
        (adj.getD (As.getD i.1 0) []).getD (Bs.getD j.1 0) false = true
    obtain ⟨hmaxM, hmatch_iff⟩ := buildLeftTwinGraph_maxMatching_bridge hq (adj := adj)
      (As := As) (Bs := Bs)
    set T := buildLeftTwinGraph q adj As Bs
    set M : Finset ((Fin As.length × Fin q) × Fin Bs.length) :=
      Finset.univ.filter fun p =>
        (p.1.1.1 * q + p.1.2.1, q * As.length + p.2.1) ∈ T.maximumMatching ∨
        (q * As.length + p.2.1, p.1.1.1 * q + p.1.2.1) ∈ T.maximumMatching
    set satIdx := (List.range As.length).filter fun aIdx =>
      (List.range q).all fun r =>
        T.maximumMatching.any fun e =>
          decide (e.1 = aIdx * q + r) || decide (e.2 = aIdx * q + r)
    set As' := satIdx.map fun aIdx => As.getD aIdx 0
    set unsatIdx := (List.range As.length).filter fun aIdx =>
      !(satIdx.any fun k => decide (k = aIdx))
    set unsatA := unsatIdx.map fun aIdx => As.getD aIdx 0
    set Bs' := Bs.filter fun b => !(unsatA.any fun a => (adj.getD a []).getD b false)
    have hsat_mem : ∀ i : Fin As.length,
        i.1 ∈ satIdx ↔ ∀ r : Fin q, ∃ j : Fin Bs.length, ((i, r), j) ∈ M := by
      intro i
      simp only [satIdx, List.mem_filter, List.mem_range, i.isLt, true_and, List.all_eq_true]
      constructor
      · intro h r
        exact (hmatch_iff i r).mpr (h r.1 r.isLt)
      · intro h r hr
        exact (hmatch_iff i ⟨r, hr⟩).mp (h ⟨r, hr⟩)
    have hget_inj : Set.InjOn (fun k => As.getD k 0) {k | k < As.length} := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁' : k₁ < As.length := hk₁
      have hk₂' : k₂ < As.length := hk₂
      dsimp only at heq
      rw [List.getD_eq_getElem _ _ hk₁', List.getD_eq_getElem _ _ hk₂'] at heq
      exact hAs_nodup.getElem_inj_iff.mp heq
    have hAs'_nodup : As'.Nodup :=
      List.Nodup.map_on (fun k₁ hk₁ k₂ hk₂ heq => hget_inj
        (List.mem_range.mp (List.mem_filter.mp hk₁).1)
        (List.mem_range.mp (List.mem_filter.mp hk₂).1) heq) (List.nodup_range.filter _)
    have hAs'_sub : ∀ a ∈ As', a ∈ As := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have hklt : k < As.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [List.getD_eq_getElem _ _ hklt]
      exact List.getElem_mem hklt
    have hAs'_len : As'.length ≤ As.length := by
      dsimp only [As']
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hBs'_nodup : Bs'.Nodup := hBs_nodup.filter _
    have hBs'_sub : ∀ b ∈ Bs', b ∈ Bs := fun b hb => (List.mem_filter.mp hb).1
    have hclosed' : ∀ a < nA, ∀ b ∈ Bs', (adj.getD a []).getD b false = true → a ∈ As' := by
      intro a ha b hb hadj
      have hbBs : b ∈ Bs := hBs'_sub b hb
      have haAs : a ∈ As := hclosed a ha b hbBs hadj
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haAs
      have hnot_unsat : ∀ u ∈ unsatA, (adj.getD u []).getD b false = false := by
        have h := (List.mem_filter.mp hb).2
        simp only [Bool.not_eq_true', List.any_eq_false] at h
        exact fun u hu => Bool.eq_false_iff.mpr (h u hu)
      have hi_sat : i ∈ satIdx := by
        by_contra hnsat
        have hi_unsat : i ∈ unsatIdx := by
          simp only [unsatIdx, List.mem_filter, List.mem_range, hi, true_and, Bool.not_eq_true',
            List.any_eq_false, decide_eq_true_eq]
          intro k hk heq; exact hnsat (heq ▸ hk)
        have ha_unsat : As[i] ∈ unsatA :=
          List.mem_map.mpr ⟨i, hi_unsat, List.getD_eq_getElem _ _ hi⟩
        have hfalse := hnot_unsat As[i] ha_unsat
        rw [hadj] at hfalse; exact Bool.noConfusion hfalse
      exact List.mem_map.mpr ⟨i, hi_sat, List.getD_eq_getElem _ _ hi⟩
    have hcomplete : ∀ (X₀ : Finset (Fin nA)) (Y₀ : Finset (Fin nB)),
        X₀.Nonempty → (∀ x ∈ X₀, x.1 ∈ As) → (∀ y ∈ Y₀, y.1 ∈ Bs) →
        leftNeighbors (bipGraphOfAdj nA nB adj) Y₀ ⊆ X₀ →
        HasQExpansion (bipartiteRestrict (bipGraphOfAdj nA nB adj) X₀ Y₀) q →
        (∀ x ∈ X₀, x.1 ∈ As') ∧ (∀ y ∈ Y₀, y.1 ∈ Bs') := by
      intro X₀ Y₀ _ hX₀ hY₀ hX₀closed hexp
      let As_star : Finset (Fin As.length) :=
        Finset.univ.filter fun i => ∃ x ∈ X₀, x.1 = As.getD i.1 0
      let Bs_star : Finset (Fin Bs.length) :=
        Finset.univ.filter fun j => ∃ y ∈ Y₀, y.1 = Bs.getD j.1 0
      have hAs_star_closed : leftNeighbors H Bs_star ⊆ As_star := by
        intro i hi
        obtain ⟨j, hj, hadjH⟩ := mem_leftNeighbors.mp hi
        obtain ⟨y, hyY₀, hy_eq⟩ := (Finset.mem_filter.mp hj).2
        have ha_lt : As.getD i.1 0 < nA := hAs_lt _ (by
          rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt)
        have hadjG : (bipGraphOfAdj nA nB adj).Adj (.inl ⟨As.getD i.1 0, ha_lt⟩) (.inr y) := by
          rw [bipGraphOfAdj, bipartiteOfRel_adj_inl_inr, hy_eq]
          exact hadjH
        have hx_in : ⟨As.getD i.1 0, ha_lt⟩ ∈ X₀ :=
          hX₀closed (mem_leftNeighbors.mpr ⟨y, hyY₀, hadjG⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨As.getD i.1 0, ha_lt⟩, hx_in, rfl⟩
      have hAs_star_exp : HasQExpansion (bipartiteRestrict H As_star Bs_star) q := by
        obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp
        have hliftA : ∀ i : As_star, ∃ x : X₀, x.1.1 = As.getD i.1.1 0 := fun i => by
          obtain ⟨x, hx, hxeq⟩ := (Finset.mem_filter.mp i.2).2; exact ⟨⟨x, hx⟩, hxeq⟩
        have hliftB : ∀ y : Y₀, ∃ j : Bs_star, Bs.getD j.1.1 0 = y.1.1 := fun y => by
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hY₀ y.1 y.2)
          have hmem : (⟨j, hj⟩ : Fin Bs.length) ∈ Bs_star :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1, y.2,
              (List.getD_eq_getElem _ _ hj).symm ▸ hjeq.symm⟩
          exact ⟨⟨⟨j, hj⟩, hmem⟩, (List.getD_eq_getElem _ _ hj).trans hjeq⟩
        let fA : As_star → X₀ := fun i => Classical.choose (hliftA i)
        have hfA : ∀ i, (fA i).1.1 = As.getD i.1.1 0 := fun i => Classical.choose_spec (hliftA i)
        let fB : Y₀ → Bs_star := fun y => Classical.choose (hliftB y)
        have hfB : ∀ y, Bs.getD (fB y).1.1 0 = y.1.1 := fun y => Classical.choose_spec (hliftB y)
        have hfB_inj : Function.Injective fB := fun y₁ y₂ h =>
          Subtype.ext (Fin.ext ((hfB y₁).symm.trans ((congrArg (fun j : Bs_star =>
            Bs.getD j.1.1 0) h).trans (hfB y₂))))
        have hfA_inj : Function.Injective fA := fun i₁ i₂ h => by
          have heq : As.getD i₁.1.1 0 = As.getD i₂.1.1 0 :=
            (hfA i₁).symm.trans ((congrArg (fun x : X₀ => x.1.1) h).trans (hfA i₂))
          exact Subtype.ext (Fin.ext (hget_inj i₁.1.isLt i₂.1.isLt heq))
        rw [hasQExpansion_iff]
        refine ⟨fun i => (V (fA i)).image fB, ?_, ?_, ?_⟩
        · intro i j hj
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
          have hadj := hVadj (fA i) y hy
          rw [bipartiteRestrict_adj_inl_inr, bipGraphOfAdj_adj_inl_inr, hfA i, ← hfB y] at hadj
          exact hadj
        · intro i
          rw [Finset.card_image_of_injective _ hfB_inj]
          exact hVcard (fA i)
        · intro i₁ i₂ hne
          rw [Finset.disjoint_left]
          intro j h1 h2
          obtain ⟨y₁, hy₁, h1eq⟩ := Finset.mem_image.mp h1
          obtain ⟨y₂, hy₂, h2eq⟩ := Finset.mem_image.mp h2
          have hy12 : y₁ = y₂ := hfB_inj (h1eq.trans h2eq.symm)
          exact Finset.disjoint_left.mp (hVdisj fun h => hne (hfA_inj h)) hy₁ (hy12 ▸ hy₂)
      obtain ⟨hsat_star, hBs_star_sub⟩ :=
        maxMatching_saturates_qExpansion_pair H hmaxM hAs_star_closed hAs_star_exp
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (hX₀ x hx)
        have hi_star : (⟨i, hi⟩ : Fin As.length) ∈ As_star :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx,
            (List.getD_eq_getElem _ _ hi).symm ▸ hxi.symm⟩
        have hi_sat : i ∈ satIdx := (hsat_mem ⟨i, hi⟩).mpr (hsat_star ⟨i, hi⟩ hi_star)
        exact List.mem_map.mpr ⟨i, hi_sat, (List.getD_eq_getElem _ _ hi).trans hxi⟩
      · obtain ⟨j, hj, hyj⟩ := List.getElem_of_mem (hY₀ y hy)
        have hj_star : (⟨j, hj⟩ : Fin Bs.length) ∈ Bs_star :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy,
            (List.getD_eq_getElem _ _ hj).symm ▸ hyj.symm⟩
        have hj_not := (Finset.mem_sdiff.mp (hBs_star_sub hj_star)).2
        refine List.mem_filter.mpr ⟨hY₀ y hy, ?_⟩
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro a ha_unsat hadj_true
        obtain ⟨k, hk_unsat, rfl⟩ := List.mem_map.mp ha_unsat
        have hklt : k < As.length := List.mem_range.mp (List.mem_filter.mp hk_unsat).1
        have hknot : k ∉ satIdx := by
          have h := (List.mem_filter.mp hk_unsat).2
          simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at h
          intro hk; exact absurd rfl (h k hk)
        have hadjH : H.Adj (.inl ⟨k, hklt⟩) (.inr ⟨j, hj⟩) := by
          dsimp only [H]
          rw [bipartiteOfRel_adj_inl_inr, List.getD_eq_getElem Bs 0 hj, hyj]
          exact hadj_true
        exact hj_not (mem_rightNeighbors.mpr ⟨⟨k, hklt⟩, by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hknot ((hsat_mem ⟨k, hklt⟩).mpr hm), hadjH⟩)
    refine ⟨hAs'_nodup, hAs'_sub, hBs'_nodup, hBs'_sub, hAs'_len, hclosed', hcomplete, ?_⟩
    intro hlen_eq _
    have hsat_len : satIdx.length = As.length := by
      have hmap : As'.length = satIdx.length := List.length_map _
      omega
    have hsat_all : ∀ k < As.length, k ∈ satIdx := by
      have hsub : satIdx.toFinset ⊆ (List.range As.length).toFinset := fun k hk =>
        List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
      have hcard : satIdx.toFinset.card = (List.range As.length).toFinset.card := by
        rw [List.toFinset_card_of_nodup (List.nodup_range.filter _),
          List.toFinset_card_of_nodup List.nodup_range, List.length_range, hsat_len]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      intro k hk
      exact List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr (List.mem_range.mpr hk))
    have hsat_eq : satIdx = List.range As.length :=
      List.filter_eq_self.mpr fun k hk => (List.mem_filter.mp (hsat_all k (List.mem_range.mp hk))).2
    have hAs'_eq : As' = As := by
      dsimp only [As']; rw [hsat_eq]
      exact List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.getElem_map, List.getElem_range]
        exact List.getD_eq_getElem As 0 (by simpa using hi)
    have hunsat_eq : unsatIdx = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
      have hk1 := List.mem_filter.mp hk
      have hk2 := hsat_all k (List.mem_range.mp hk1.1)
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hk1
      exact hk1.2 k hk2 rfl
    have hBs'_eq : Bs' = Bs := by
      dsimp only [Bs', unsatA]; rw [hunsat_eq]; simp
    refine ⟨Prod.ext hAs'_eq hBs'_eq, ?_⟩
    have hqsound := qset_sound_of_closed H hmaxM.1
    dsimp only at hqsound
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hqsound
    let Xfin : Finset (Fin nA) := Finset.univ.filter fun a => a.1 ∈ As
    let Yfin : Finset (Fin nB) := Finset.univ.filter fun b => b.1 ∈ Bs
    have hidxA : ∀ x : Xfin, ∃ i : Fin As.length, As.getD i.1 0 = x.1.1 := fun x => by
      obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (Finset.mem_filter.mp x.2).2
      exact ⟨⟨i, hi⟩, (List.getD_eq_getElem _ _ hi).trans hxi⟩
    let idxA : Xfin → Fin As.length := fun x => Classical.choose (hidxA x)
    have hidxA_eq : ∀ x, As.getD (idxA x).1 0 = x.1.1 := fun x => Classical.choose_spec (hidxA x)
    have hidxA_inj : Function.Injective idxA := fun x₁ x₂ h =>
      Subtype.ext (Fin.ext ((hidxA_eq x₁).symm.trans
        ((congrArg (fun i : Fin As.length => As.getD i.1 0) h).trans (hidxA_eq x₂))))
    have hmem_Bs_getD : ∀ j : Fin Bs.length, Bs.getD j.1 0 ∈ Bs := fun j => by
      have hm : Bs[j.1] ∈ Bs := List.getElem_mem j.isLt
      rwa [← List.getD_eq_getElem Bs 0 j.isLt] at hm
    let toY : ∀ {S : Finset (Fin Bs.length)}, S → Yfin := fun j =>
      ⟨⟨Bs.getD j.1.1 0, hBs_lt _ (hmem_Bs_getD j.1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_Bs_getD j.1⟩⟩
    have htoY_inj : ∀ {S : Finset (Fin Bs.length)}, Function.Injective (toY (S := S)) := by
      intro S j₁ j₂ h
      have heq : Bs.getD j₁.1.1 0 = Bs.getD j₂.1.1 0 := congrArg (fun y : Yfin => y.1.1) h
      rw [List.getD_eq_getElem Bs 0 j₁.1.isLt, List.getD_eq_getElem Bs 0 j₂.1.isLt] at heq
      exact Subtype.ext (Fin.ext (hBs_nodup.getElem_inj_iff.mp heq))
    have hidxA_mem : ∀ x : Xfin, ∀ r : Fin q, ∃ b : Fin Bs.length, ((idxA x, r), b) ∈ M :=
      fun x => (hsat_mem (idxA x)).mp (hsat_all (idxA x).1 (idxA x).isLt)
    rw [hasQExpansion_iff]
    refine ⟨fun x => (V ⟨idxA x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hidxA_mem x⟩).image toY, ?_, ?_, ?_⟩
    · intro x y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hadj := hVadj ⟨idxA x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hidxA_mem x⟩ j hj
      rw [bipartiteRestrict_adj_inl_inr, bipGraphOfAdj_adj_inl_inr]
      change (adj.getD (As.getD (idxA x).1 0) []).getD (Bs.getD j.1.1 0) false = true at hadj
      rwa [hidxA_eq x] at hadj
    · intro x
      rw [Finset.card_image_of_injective _ htoY_inj]
      exact hVcard ⟨idxA x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hidxA_mem x⟩
    · intro x₁ x₂ hne
      rw [Finset.disjoint_left]
      intro y h1 h2
      obtain ⟨j₁, hj₁, h1eq⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, hj₂, h2eq⟩ := Finset.mem_image.mp h2
      have hj12 : j₁ = j₂ := htoY_inj (h1eq.trans h2eq.symm)
      have hdisj := hVdisj (i := ⟨idxA x₁, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hidxA_mem x₁⟩)
        (j := ⟨idxA x₂, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hidxA_mem x₂⟩)
        (fun h => hne (hidxA_inj (congrArg Subtype.val h)))
      exact Finset.disjoint_left.mp hdisj hj₁ (hj12 ▸ hj₂)

/-- Soundness of `findQExpansionCore`: any returned `(X, Y)` is a nonempty closed
$q$-expansion pair in `bipGraphOfAdj nA nB adj`. -/
theorem findQExpansionCore_sound {q nA nB : ℕ} (hq : 1 ≤ q) {adj : List (List Bool)}
    {X Y : List ℕ} (h : findQExpansionCore q nA nB adj = some (X, Y)) :
    X.Nodup ∧ (∀ a ∈ X, a < nA) ∧ X.length > 0 ∧
    Y.Nodup ∧ (∀ b ∈ Y, b < nB) ∧ Y.length > 0 ∧
    leftNeighbors (bipGraphOfAdj nA nB adj) (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y) ⊆
      (Finset.univ.filter fun a : Fin nA => a.1 ∈ X) ∧
    HasQExpansion (bipartiteRestrict (bipGraphOfAdj nA nB adj)
      (Finset.univ.filter fun a : Fin nA => a.1 ∈ X)
      (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y)) q := by
  classical
  have hinv : ∀ k,
      let st := (qsetStep q adj)^[k] (List.range nA, List.range nB)
      st.1.Nodup ∧ (∀ a ∈ st.1, a < nA) ∧
      st.2.Nodup ∧ (∀ b ∈ st.2, b < nB) ∧
      (∀ a < nA, ∀ b ∈ st.2, (adj.getD a []).getD b false = true → a ∈ st.1) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact ⟨List.nodup_range, fun _ ha => List.mem_range.mp ha,
        List.nodup_range, fun _ hb => List.mem_range.mp hb,
        fun a ha _ _ _ => List.mem_range.mpr ha⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨h1', hs1, h3', hs2, _, h5', _, _⟩ := qsetStep_invariants hq adj h1 h2 h3 h4 h5
      exact ⟨h1', fun a ha => h2 a (hs1 a ha), h3', fun b hb => h4 b (hs2 b hb), h5'⟩
  have hdec : ∀ k, ((qsetStep q adj)^[k + 1] (List.range nA, List.range nB)).1.length ≤
      ((qsetStep q adj)^[k] (List.range nA, List.range nB)).1.length := by
    intro k
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv k
    exact (qsetStep_invariants hq adj h1 h2 h3 h4 h5).2.2.2.2.1
  have hex_eq : ∃ k ≤ nA,
      ((qsetStep q adj)^[k + 1] (List.range nA, List.range nB)).1.length =
      ((qsetStep q adj)^[k] (List.range nA, List.range nB)).1.length := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ k ≤ nA + 1,
        ((qsetStep q adj)^[k] (List.range nA, List.range nB)).1.length + k ≤ nA := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hdec k
        have h3 := hnone k (by omega)
        omega
    have := hlt (nA + 1) le_rfl
    omega
  obtain ⟨k₀, hk₀_le, hk₀_eq⟩ := hex_eq
  unfold findQExpansionCore at h
  dsimp only at h
  by_cases hzero :
      ((qsetStep q adj)^[nA + 1] (List.range nA, List.range nB)).1.length = 0
  · simp only [hzero, decide_true, ↓reduceIte, reduceCtorEq] at h
  · simp only [hzero, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have hlen_pos : 0 < ((qsetStep q adj)^[nA + 1] (List.range nA, List.range nB)).1.length :=
      Nat.pos_of_ne_zero hzero
    have hdec_le : ∀ a b, a ≤ b →
        ((qsetStep q adj)^[b] (List.range nA, List.range nB)).1.length ≤
        ((qsetStep q adj)^[a] (List.range nA, List.range nB)).1.length := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        calc ((qsetStep q adj)^[a + d + 1] _).1.length
            ≤ ((qsetStep q adj)^[a + d] _).1.length := hdec (a + d)
          _ ≤ ((qsetStep q adj)^[a] _).1.length := ih (by omega)
    have hk₀_pos : 0 < ((qsetStep q adj)^[k₀] (List.range nA, List.range nB)).1.length :=
      lt_of_lt_of_le hlen_pos (hdec_le k₀ (nA + 1) (by omega))
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv k₀
    have hstep := qsetStep_invariants hq adj h1 h2 h3 h4 h5
    rw [Function.iterate_succ_apply'] at hk₀_eq
    obtain ⟨hfix, hexp⟩ := hstep.2.2.2.2.2.2.2 hk₀_eq hk₀_pos
    have hconst : ∀ d, (qsetStep q adj)^[k₀ + d] (List.range nA, List.range nB) =
        (qsetStep q adj)^[k₀] (List.range nA, List.range nB) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, Function.iterate_succ_apply', ih]
        exact hfix
    have hfinal : (qsetStep q adj)^[nA + 1] (List.range nA, List.range nB) =
        (qsetStep q adj)^[k₀] (List.range nA, List.range nB) := by
      have := hconst (nA + 1 - k₀)
      rwa [show k₀ + (nA + 1 - k₀) = nA + 1 by omega] at this
    rw [hfinal] at h
    have hXeq : X = ((qsetStep q adj)^[k₀] (List.range nA, List.range nB)).1 :=
      (congrArg Prod.fst h).symm
    have hYeq : Y = ((qsetStep q adj)^[k₀] (List.range nA, List.range nB)).2 :=
      (congrArg Prod.snd h).symm
    rw [hXeq, hYeq]
    have hYpos : 0 < ((qsetStep q adj)^[k₀] (List.range nA, List.range nB)).2.length := by
      obtain ⟨V, _, hVcard, _⟩ := hasQExpansion_iff.mp hexp
      have hXne : (Finset.univ.filter fun a : Fin nA =>
          a.1 ∈ ((qsetStep q adj)^[k₀] (List.range nA, List.range nB)).1).Nonempty := by
        obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_length_pos hk₀_pos
        exact ⟨⟨a₀, h2 a₀ ha₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
      obtain ⟨x₀, hx₀⟩ := hXne
      obtain ⟨y₀, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < q) (hVcard ⟨x₀, hx₀⟩))
      exact List.length_pos_of_mem (Finset.mem_filter.mp y₀.2).2
    refine ⟨h1, h2, hk₀_pos, h3, h4, hYpos, ?_, hexp⟩
    intro a ha
    obtain ⟨b, hb, hadj⟩ := mem_leftNeighbors.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h5 a.1 a.isLt b.1 (Finset.mem_filter.mp hb).2 hadj⟩

/-- Completeness of `findQExpansionCore`: if any nonempty closed $q$-expansion
pair exists in `bipGraphOfAdj nA nB adj`, `findQExpansionCore` succeeds. -/
theorem findQExpansionCore_complete {q nA nB : ℕ} (hq : 1 ≤ q) {adj : List (List Bool)}
    {X₀ : Finset (Fin nA)} {Y₀ : Finset (Fin nB)} (hX₀ne : X₀.Nonempty)
    (hclosed : leftNeighbors (bipGraphOfAdj nA nB adj) Y₀ ⊆ X₀)
    (hexp : HasQExpansion (bipartiteRestrict (bipGraphOfAdj nA nB adj) X₀ Y₀) q) :
    findQExpansionCore q nA nB adj ≠ none := by
  have hinv : ∀ k,
      let st := (qsetStep q adj)^[k] (List.range nA, List.range nB)
      st.1.Nodup ∧ (∀ a ∈ st.1, a < nA) ∧
      st.2.Nodup ∧ (∀ b ∈ st.2, b < nB) ∧
      (∀ a < nA, ∀ b ∈ st.2, (adj.getD a []).getD b false = true → a ∈ st.1) ∧
      (∀ x ∈ X₀, x.1 ∈ st.1) ∧ (∀ y ∈ Y₀, y.1 ∈ st.2) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact ⟨List.nodup_range, fun _ ha => List.mem_range.mp ha,
        List.nodup_range, fun _ hb => List.mem_range.mp hb,
        fun a ha _ _ _ => List.mem_range.mpr ha,
        fun x _ => List.mem_range.mpr x.isLt, fun y _ => List.mem_range.mpr y.isLt⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3, h4, h5, hX, hY⟩ := ih
      obtain ⟨h1', hs1, h3', hs2, _, h5', hcomp, _⟩ := qsetStep_invariants hq adj h1 h2 h3 h4 h5
      obtain ⟨hX', hY'⟩ := hcomp X₀ Y₀ hX₀ne hX hY hclosed hexp
      exact ⟨h1', fun a ha => h2 a (hs1 a ha), h3', fun b hb => h4 b (hs2 b hb), h5', hX', hY'⟩
  obtain ⟨_, _, _, _, _, hX, _⟩ := hinv (nA + 1)
  obtain ⟨x₀, hx₀⟩ := hX₀ne
  have hpos : 0 < ((qsetStep q adj)^[nA + 1] (List.range nA, List.range nB)).1.length :=
    List.length_pos_of_mem (hX x₀ hx₀)
  unfold findQExpansionCore
  dsimp only
  simp only [decide_eq_true_eq, Nat.ne_of_gt hpos, ↓reduceIte, ne_eq, reduceCtorEq,
    not_false_eq_true]

/-- **Executable Lemma 4 (Expansion Lemma, `main.tex:229-232`)**: Under the
hypotheses of the Expansion Lemma (`1 ≤ q`, `1 ≤ nA`, `q * nA ≤ nB`, `NoRightIsolated`),
`findQExpansionCore` returns a nonempty closed $q$-expansion pair `(X, Y)`. -/
theorem findQExpansionCore_of_expansion_hyp {q nA nB : ℕ} (hq : 1 ≤ q) (hA : 1 ≤ nA)
    (hcard : q * nA ≤ nB) {adj : List (List Bool)}
    (hnoiso : NoRightIsolated (bipGraphOfAdj nA nB adj)) :
    ∃ X Y, findQExpansionCore q nA nB adj = some (X, Y) := by
  have hneA : Nonempty (Fin nA) := ⟨⟨0, by omega⟩⟩
  have hcard' : q * Fintype.card (Fin nA) ≤ Fintype.card (Fin nB) := by simpa using hcard
  obtain ⟨X₀, Y₀, hX₀ne, _, hclosed, hexp⟩ :=
    expansion_lemma (bipGraphOfAdj nA nB adj) hq hneA hcard' hnoiso
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp
    (findQExpansionCore_complete hq hX₀ne hclosed hexp)
  exact ⟨p.1, p.2, hp⟩

end QExpansionCore

section QExpansionPolyTimeProofs

attribute [local irreducible] encGraph encNat encUnary encList encPair encBool encOption

private abbrev QSetStepIn := (ℕ × List (List Bool)) × (List ℕ × List ℕ)
private def encQSetPar : (ℕ × List (List Bool)) ↪ List Bool :=
  encPair encUnary (encList (encList encBool))
private def encQSetSt : (List ℕ × List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList encUnary)

/-- Building the left-twin graph is computable in polynomial time. -/
theorem poly_buildLeftTwinGraph :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × (List ℕ × List ℕ) =>
        buildLeftTwinGraph p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList (encList encBool)))
        (encPair (encList encUnary) (encList encUnary)))
      encGraph := by
  let encIn := encPair encQSetPar encQSetSt
  have hq : ComputableInPolyTime (fun p : QSetStepIn => p.1.1) encIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : QSetStepIn => p.1.2)
      encIn (encList (encList encBool)) :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hAs : ComputableInPolyTime (fun p : QSetStepIn => p.2.1) encIn (encList encUnary) :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hBs : ComputableInPolyTime (fun p : QSetStepIn => p.2.2) encIn (encList encUnary) :=
    poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hnL : ComputableInPolyTime (fun p : QSetStepIn => p.2.1.length) encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hAs)
      fun _ => by simp only [Function.comp_apply]
  have hnR : ComputableInPolyTime (fun p : QSetStepIn => p.2.2.length) encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hBs)
      fun _ => by simp only [Function.comp_apply]
  have hoff := unary_mul' hq hnL
  have hverts : ComputableInPolyTime
      (fun p : QSetStepIn => List.range (p.1.1 * p.2.1.length + p.2.2.length))
      encIn (encList encNat) :=
    poly_of_fun_eq ((map unary_to_binary).comp (unary_range' (unary_add' hoff hnR)))
      fun p => by simp only [Function.comp_apply, List.map_id']
  have hedges : ComputableInPolyTime
      (fun p : QSetStepIn =>
        (List.range p.2.1.length).flatMap fun aIdx =>
          (List.range p.1.1).flatMap fun r =>
            ((List.range p.2.2.length).filter fun bIdx =>
              (p.1.2.getD (p.2.1.getD aIdx 0) []).getD (p.2.2.getD bIdx 0) false).map fun bIdx =>
                (aIdx * p.1.1 + r, p.1.1 * p.2.1.length + bIdx))
      encIn (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (unary_range' hnL) ?_
    let enc1 := encPair encIn encUnary
    have hq1 : ComputableInPolyTime (fun x : QSetStepIn × ℕ => x.1.1.1) enc1 encUnary :=
      poly_of_fun_eq (hq.comp (fst _ _)) fun _ => rfl
    refine flatMapWithInput (unary_range' hq1) ?_
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun y : (QSetStepIn × ℕ) × ℕ => y.1.1) enc2 encIn :=
      poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
    have haIdx2 : ComputableInPolyTime (fun y : (QSetStepIn × ℕ) × ℕ => y.1.2) enc2 encUnary :=
      poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    have hr2 : ComputableInPolyTime (fun y : (QSetStepIn × ℕ) × ℕ => y.2) enc2 encUnary :=
      snd _ _
    have hnR2 : ComputableInPolyTime (fun y : (QSetStepIn × ℕ) × ℕ => y.1.1.2.2.length)
        enc2 encUnary := poly_of_fun_eq (hnR.comp hp2) fun _ => rfl
    have hfilt : ComputableInPolyTime
        (fun y : (QSetStepIn × ℕ) × ℕ =>
          (List.range y.1.1.2.2.length).filter fun bIdx =>
            (y.1.1.1.2.getD (y.1.1.2.1.getD y.1.2 0) []).getD
              (y.1.1.2.2.getD bIdx 0) false)
        enc2 (encList encUnary) := by
      refine filterWithInput (unary_range' hnR2) ?_
      let enc3 := encPair enc2 encUnary
      have hp3 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.1.1)
          enc3 encIn := poly_of_fun_eq (hp2.comp (fst _ _)) fun _ => rfl
      have ha3 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ =>
          z.1.1.1.2.1.getD z.1.1.2 0) enc3 encUnary :=
        listGetDWithInput (poly_of_fun_eq (hAs.comp hp3) fun _ => rfl)
          (poly_of_fun_eq (haIdx2.comp (fst _ _)) fun _ => rfl) 0
      have hb3 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ =>
          z.1.1.1.2.2.getD z.2 0) enc3 encUnary :=
        listGetDWithInput (poly_of_fun_eq (hBs.comp hp3) fun _ => rfl) (snd _ _) 0
      have hrow3 := listGetDWithInput (poly_of_fun_eq (hadj.comp hp3) fun _ => rfl) ha3 []
      exact listGetDWithInput hrow3 hb3 false
    refine mapWithInput hfilt ?_
    let enc3 := encPair enc2 encUnary
    have hp3 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.1.1)
        enc3 encIn := poly_of_fun_eq (hp2.comp (fst _ _)) fun _ => rfl
    have haIdx3 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.1.2)
        enc3 encUnary := poly_of_fun_eq (haIdx2.comp (fst _ _)) fun _ => rfl
    have hr3 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.2)
        enc3 encUnary := poly_of_fun_eq (hr2.comp (fst _ _)) fun _ => rfl
    have hq3 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.1.1.1.1)
        enc3 encUnary := poly_of_fun_eq (hq.comp hp3) fun _ => rfl
    have hoff3 : ComputableInPolyTime
        (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.1.1.1.1 * z.1.1.1.2.1.length) enc3 encUnary :=
      poly_of_fun_eq (hoff.comp hp3) fun _ => rfl
    have hl : ComputableInPolyTime
        (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.1.2 * z.1.1.1.1.1 + z.1.2) enc3 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (unary_add' (unary_mul' haIdx3 hq3) hr3))
        fun _ => by simp only [Function.comp_apply]
    have hr : ComputableInPolyTime
        (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ => z.1.1.1.1.1 * z.1.1.1.2.1.length + z.2)
        enc3 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (unary_add' hoff3 (snd _ _)))
        fun _ => by simp only [Function.comp_apply]
    exact hl.prod hr
  exact poly_of_fun_eq (encGraph_mk_polyTime hverts hedges) fun p => by
    rw [buildLeftTwinGraph]

private theorem poly_qsetStep :
    ComputableInPolyTime (fun p : QSetStepIn => qsetStep p.1.1 p.1.2 p.2)
      (encPair encQSetPar encQSetSt) encQSetSt := by
  let encIn := encPair encQSetPar encQSetSt
  have hq : ComputableInPolyTime (fun p : QSetStepIn => p.1.1) encIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : QSetStepIn => p.1.2)
      encIn (encList (encList encBool)) :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hAs : ComputableInPolyTime (fun p : QSetStepIn => p.2.1) encIn (encList encUnary) :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hBs : ComputableInPolyTime (fun p : QSetStepIn => p.2.2) encIn (encList encUnary) :=
    poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hnL : ComputableInPolyTime (fun p : QSetStepIn => p.2.1.length) encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hAs)
      fun _ => by simp only [Function.comp_apply]
  have hnR : ComputableInPolyTime (fun p : QSetStepIn => p.2.2.length) encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hBs)
      fun _ => by simp only [Function.comp_apply]
  have hM : ComputableInPolyTime
      (fun p : QSetStepIn => (buildLeftTwinGraph p.1.1 p.1.2 p.2.1 p.2.2).maximumMatching)
      encIn (encList (encPair encNat encNat)) :=
    poly_of_fun_eq (Graph.computableInPolyTime_maximumMatching.comp poly_buildLeftTwinGraph)
      fun _ => by simp only [Function.comp_apply]
  have hsatIdx : ComputableInPolyTime
      (fun p : QSetStepIn =>
        (List.range p.2.1.length).filter fun aIdx =>
          (List.range p.1.1).all fun r =>
            (buildLeftTwinGraph p.1.1 p.1.2 p.2.1 p.2.2).maximumMatching.any fun e =>
              decide (e.1 = aIdx * p.1.1 + r) || decide (e.2 = aIdx * p.1.1 + r))
      encIn (encList encUnary) := by
    refine filterWithInput (unary_range' hnL) ?_
    let enc1 := encPair encIn encUnary
    refine allWithInput (unary_range' (poly_of_fun_eq (hq.comp (fst _ _)) fun _ => rfl)) ?_
    let enc2 := encPair enc1 encUnary
    have hM2 : ComputableInPolyTime
        (fun y : (QSetStepIn × ℕ) × ℕ =>
          (buildLeftTwinGraph y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2).maximumMatching)
        enc2 (encList (encPair encNat encNat)) :=
      poly_of_fun_eq (hM.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    refine anyWithInput hM2 ?_
    let enc3 := encPair enc2 (encPair encNat encNat)
    have htarget : ComputableInPolyTime
        (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ × ℕ => z.1.1.2 * z.1.1.1.1.1 + z.1.2) enc3 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (unary_add'
        (unary_mul'
          (poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl)
          (poly_of_fun_eq (hq.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl))
        (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)))
        fun _ => by simp only [Function.comp_apply]
    have he1 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ × ℕ => z.2.1)
        enc3 encNat := poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
    have he2 : ComputableInPolyTime (fun z : ((QSetStepIn × ℕ) × ℕ) × ℕ × ℕ => z.2.2)
        enc3 encNat := poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
    exact bool_or' (decide_eq' he1 htarget) (decide_eq' he2 htarget)
  have hAs' : ComputableInPolyTime
      (fun p : QSetStepIn =>
        ((List.range p.2.1.length).filter fun aIdx =>
          (List.range p.1.1).all fun r =>
            (buildLeftTwinGraph p.1.1 p.1.2 p.2.1 p.2.2).maximumMatching.any fun e =>
              decide (e.1 = aIdx * p.1.1 + r) || decide (e.2 = aIdx * p.1.1 + r)).map
          fun aIdx => p.2.1.getD aIdx 0)
      encIn (encList encUnary) :=
    mapWithInput hsatIdx (listGetDWithInput (poly_of_fun_eq (hAs.comp (fst _ _)) fun _ => rfl)
      (snd _ _) 0)
  have hunsatIdx : ComputableInPolyTime
      (fun p : QSetStepIn =>
        let satIdx := (List.range p.2.1.length).filter fun aIdx =>
          (List.range p.1.1).all fun r =>
            (buildLeftTwinGraph p.1.1 p.1.2 p.2.1 p.2.2).maximumMatching.any fun e =>
              decide (e.1 = aIdx * p.1.1 + r) || decide (e.2 = aIdx * p.1.1 + r)
        (List.range p.2.1.length).filter fun aIdx =>
          !(satIdx.any fun k => decide (k = aIdx)))
      encIn (encList encUnary) := by
    refine filterWithInput (unary_range' hnL) ?_
    let enc1 := encPair encIn encUnary
    have hsat1 : ComputableInPolyTime
        (fun x : QSetStepIn × ℕ =>
          (List.range x.1.2.1.length).filter fun aIdx =>
            (List.range x.1.1.1).all fun r =>
              (buildLeftTwinGraph x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2).maximumMatching.any fun e =>
                decide (e.1 = aIdx * x.1.1.1 + r) || decide (e.2 = aIdx * x.1.1.1 + r))
        enc1 (encList encUnary) :=
      poly_of_fun_eq (hsatIdx.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    have haIdx2 : ComputableInPolyTime (fun y : (QSetStepIn × ℕ) × ℕ => y.1.2)
        (encPair enc1 encUnary) encUnary :=
      poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    have hany : ComputableInPolyTime
        (fun x : QSetStepIn × ℕ =>
          ((List.range x.1.2.1.length).filter fun aIdx =>
            (List.range x.1.1.1).all fun r =>
              (buildLeftTwinGraph x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2).maximumMatching.any fun e =>
                decide (e.1 = aIdx * x.1.1.1 + r) || decide (e.2 = aIdx * x.1.1.1 + r)).any
            fun k => decide (k = x.2))
        enc1 encBool :=
      anyWithInput (test := fun (x : QSetStepIn × ℕ) (k : ℕ) => decide (k = x.2)) hsat1
        (unary_eq' (snd _ _) haIdx2)
    exact poly_of_fun_eq (bool_not.comp hany) fun _ => by simp only [Function.comp_apply]
  have hunsatA : ComputableInPolyTime
      (fun p : QSetStepIn =>
        let satIdx := (List.range p.2.1.length).filter fun aIdx =>
          (List.range p.1.1).all fun r =>
            (buildLeftTwinGraph p.1.1 p.1.2 p.2.1 p.2.2).maximumMatching.any fun e =>
              decide (e.1 = aIdx * p.1.1 + r) || decide (e.2 = aIdx * p.1.1 + r)
        ((List.range p.2.1.length).filter fun aIdx =>
          !(satIdx.any fun k => decide (k = aIdx))).map fun aIdx => p.2.1.getD aIdx 0)
      encIn (encList encUnary) := by
    have hAs1 : ComputableInPolyTime (fun x : QSetStepIn × ℕ => x.1.2.1)
        (encPair encIn encUnary) (encList encUnary) :=
      poly_of_fun_eq (hAs.comp (fst _ _)) fun _ => rfl
    exact mapWithInput (f := fun (p : QSetStepIn) (aIdx : ℕ) => p.2.1.getD aIdx 0) hunsatIdx
      (listGetDWithInput hAs1 (snd _ _) 0)
  have hBs' : ComputableInPolyTime
      (fun p : QSetStepIn =>
        let satIdx := (List.range p.2.1.length).filter fun aIdx =>
          (List.range p.1.1).all fun r =>
            (buildLeftTwinGraph p.1.1 p.1.2 p.2.1 p.2.2).maximumMatching.any fun e =>
              decide (e.1 = aIdx * p.1.1 + r) || decide (e.2 = aIdx * p.1.1 + r)
        let unsatA := ((List.range p.2.1.length).filter fun aIdx =>
          !(satIdx.any fun k => decide (k = aIdx))).map fun aIdx => p.2.1.getD aIdx 0
        p.2.2.filter fun b => !(unsatA.any fun a => (p.1.2.getD a []).getD b false))
      encIn (encList encUnary) := by
    refine filterWithInput hBs ?_
    let enc1 := encPair encIn encUnary
    have hu1 : ComputableInPolyTime
        (fun x : QSetStepIn × ℕ =>
          let satIdx := (List.range x.1.2.1.length).filter fun aIdx =>
            (List.range x.1.1.1).all fun r =>
              (buildLeftTwinGraph x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2).maximumMatching.any fun e =>
                decide (e.1 = aIdx * x.1.1.1 + r) || decide (e.2 = aIdx * x.1.1.1 + r)
          ((List.range x.1.2.1.length).filter fun aIdx =>
            !(satIdx.any fun k => decide (k = aIdx))).map fun aIdx => x.1.2.1.getD aIdx 0)
        enc1 (encList encUnary) :=
      poly_of_fun_eq (hunsatA.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    have hadj2 : ComputableInPolyTime (fun y : (QSetStepIn × ℕ) × ℕ => y.1.1.1.2)
        (encPair enc1 encUnary) (encList (encList encBool)) :=
      poly_of_fun_eq (hadj.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hb2 : ComputableInPolyTime (fun y : (QSetStepIn × ℕ) × ℕ => y.1.2)
        (encPair enc1 encUnary) encUnary :=
      poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    have hany : ComputableInPolyTime
        (fun x : QSetStepIn × ℕ =>
          let satIdx := (List.range x.1.2.1.length).filter fun aIdx =>
            (List.range x.1.1.1).all fun r =>
              (buildLeftTwinGraph x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2).maximumMatching.any fun e =>
                decide (e.1 = aIdx * x.1.1.1 + r) || decide (e.2 = aIdx * x.1.1.1 + r)
          let unsatA := ((List.range x.1.2.1.length).filter fun aIdx =>
            !(satIdx.any fun k => decide (k = aIdx))).map fun aIdx => x.1.2.1.getD aIdx 0
          unsatA.any fun a => (x.1.1.2.getD a []).getD x.2 false)
        enc1 encBool :=
      anyWithInput (test := fun (x : QSetStepIn × ℕ) (a : ℕ) => (x.1.1.2.getD a []).getD x.2 false)
        hu1 (listGetDWithInput (listGetDWithInput hadj2 (snd _ _) []) hb2 false)
    exact poly_of_fun_eq (bool_not.comp hany) fun _ => by simp only [Function.comp_apply]
  have hcond := bool_or' (unary_eq' hnL (const 0)) (unary_eq' hnR (const 0))
  exact poly_of_fun_eq (hcond.ite (const ([], [])) (hAs'.prod hBs')) fun p => by
    rw [qsetStep]

/-- **Polynomial-time certificate for Lemma 5 and Lemma 4**:
`findQExpansionCore` runs in polynomial time with unary `q, nA, nB` and adjacency table `adj`. -/
theorem computableInPolyTime_findQExpansionCore :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List Bool) => findQExpansionCore p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encBool)))))
      (encOption (encPair (encList encUnary) (encList encUnary))) := by
  let QIn := ℕ × ℕ × ℕ × List (List Bool)
  let encQIn := encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encBool))))
  have hq : ComputableInPolyTime (fun p : QIn => p.1) encQIn encUnary := fst _ _
  have hnA : ComputableInPolyTime (fun p : QIn => p.2.1) encQIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hnB : ComputableInPolyTime (fun p : QIn => p.2.2.1) encQIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : QIn => p.2.2.2)
      encQIn (encList (encList encBool)) :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hpar : ComputableInPolyTime (fun p : QIn => (p.1, p.2.2.2)) encQIn encQSetPar :=
    hq.prod hadj
  have hinit : ComputableInPolyTime (fun p : QIn => (List.range p.2.1, List.range p.2.2.1))
      encQIn encQSetSt :=
    (unary_range' hnA).prod (unary_range' hnB)
  have hiters := unary_add' hnA (const 1)
  let bnd : QIn → ℕ := fun p =>
    2 * (p.2.1 * (2 * p.2.1 + 1)) + 1 + p.2.2.1 * (2 * p.2.2.1 + 1)
  have hbnd_u : ComputableInPolyTime bnd encQIn encUnary :=
    unary_add'
      (unary_add'
        (unary_mul' (const 2) (unary_mul' hnA (unary_add' (unary_mul' (const 2) hnA) (const 1))))
        (const 1))
      (unary_mul' hnB (unary_add' (unary_mul' (const 2) hnB) (const 1)))
  have hiter := iterateWith (step := fun par => qsetStep par.1 par.2)
    hpar hiters hinit poly_qsetStep (bound := bnd) hbnd_u.polyBounded fun p i _ => by
      have hsub : ∀ k,
          let st := (qsetStep p.1 p.2.2.2)^[k] (List.range p.2.1, List.range p.2.2.1)
          st.1.length ≤ p.2.1 ∧ (∀ a ∈ st.1, a ≤ p.2.1) ∧
          st.2.length ≤ p.2.2.1 ∧ (∀ b ∈ st.2, b ≤ p.2.2.1) := by
        intro k
        induction k with
        | zero =>
          simp only [Function.iterate_zero, id_eq, List.length_range, le_refl, true_and]
          exact ⟨fun _ ha => (List.mem_range.mp ha).le, fun _ hb => (List.mem_range.mp hb).le⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          set st := (qsetStep p.1 p.2.2.2)^[k] (List.range p.2.1, List.range p.2.2.1)
          obtain ⟨h1, h2, h3, h4⟩ := ih
          unfold qsetStep
          dsimp only
          by_cases he : (decide (st.1.length = 0) || decide (st.2.length = 0)) = true
          · simp only [he, ↓reduceIte, List.length_nil, Nat.zero_le, List.not_mem_nil,
              IsEmpty.forall_iff, implies_true, and_self]
          · simp only [he, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.length_map]
              exact ((List.length_filter_le _ _).trans (by simp)).trans h1
            · intro a ha
              obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp ha
              have hlt : idx < st.1.length := List.mem_range.mp (List.mem_filter.mp hidx).1
              rw [List.getD_eq_getElem _ _ hlt]
              exact h2 _ (List.getElem_mem hlt)
            · exact (List.length_filter_le _ _).trans h3
            · intro b hb; exact h4 b (List.mem_filter.mp hb).1
      obtain ⟨h1, h2, h3, h4⟩ := hsub i
      have hL1 := (length_encList_unary_le _ h2).trans (Nat.mul_le_mul_right _ h1)
      have hL2 := (length_encList_unary_le _ h4).trans (Nat.mul_le_mul_right _ h3)
      dsimp only [encQSetSt, bnd]
      rw [length_encPair]
      omega
  have hlen1 : ComputableInPolyTime
      (fun p : QIn =>
        ((qsetStep p.1 p.2.2.2)^[p.2.1 + 1] (List.range p.2.1, List.range p.2.2.1)).1.length)
      encQIn encUnary :=
    poly_of_fun_eq
      ((ComputableInPolyTime.length_list encUnary).comp ((fst _ _).comp hiter))
      fun _ => by simp only [Function.comp_apply]
  have hsome : ComputableInPolyTime
      (fun p : QIn =>
        some ((qsetStep p.1 p.2.2.2)^[p.2.1 + 1] (List.range p.2.1, List.range p.2.2.1)))
      encQIn (encOption encQSetSt) :=
    poly_of_fun_eq ((optionSome encQSetSt).comp hiter) fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq ((unary_eq' hlen1 (const 0)).ite (const none) hsome) fun p => by
    unfold findQExpansionCore
    rfl

end QExpansionPolyTimeProofs

end Papers.arxiv_1610_04711
