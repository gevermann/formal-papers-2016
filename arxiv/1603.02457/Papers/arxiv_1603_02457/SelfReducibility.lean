module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Aborot, Henry Adorna, Jhoirene
   Clemente, "On Self-Reducibility and Reoptimization of Closest Substring Problem",
   arXiv:1603.02457, https://arxiv.org/abs/1603.02457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1603_02457.Defs
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Self-Reducibility: Lemma 2 (MWISP) and Refutations of Lemma 1 (CSP) and Theorem 1

This module formalizes Section 3 (`main.tex:148–228`) of Aborot, Adorna, and Clemente,
*"On Self-Reducibility and Reoptimization of Closest Substring Problem"* (`arXiv:1603.02457`).

## Main definitions

* `Papers.arxiv_1603_02457.AtomOptProblem`: combinatorial optimization problem whose feasible
  solutions are finite sets of atoms (`main.tex:149`).
* `Papers.arxiv_1603_02457.IsSelfReduction`,
  `Papers.arxiv_1603_02457.IsStructurallySelfReducible`, and
  `Papers.arxiv_1603_02457.IsPolyTimeSelfReducible`: Zych's self-reducibility conditions
  (`main.tex:151–156`), both structurally and with Turing-machine polynomial-time computability.
* `Papers.arxiv_1603_02457.WeightedGraph`, `Papers.arxiv_1603_02457.mwispProblem`, and
  `Papers.arxiv_1603_02457.mwispReduce`: Maximum Weighted Independent Set Problem (MWISP) on
  `Cslib.Complexity.Graph` with vertex weights and closed-neighborhood deletion.
* `Papers.arxiv_1603_02457.cspAtomProblem`: atom-set formulation of CSP (`main.tex:165`).

## Main results

* `Papers.arxiv_1603_02457.mwisp_isPolyTimeSelfReducible`: **Lemma 2** (`main.tex:193–195`) —
  MWISP is polynomial-time self-reducible (proving also non-vacuity of the definition).
* `Papers.arxiv_1603_02457.csp_paperDelta_fails_additivity` and
  `Papers.arxiv_1603_02457.csp_not_structurallySelfReducible`: **Refutation of Lemma 1**
  (`main.tex:160–185`) — neither the paper's sequence-deletion reduction nor any reduction
  function `Δ` (even without polynomial-time restriction) satisfies the self-reducibility
  conditions for CSP over any nontrivial alphabet.
* `Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_exact_embedding`,
  `Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_feasibility_bijection`, and
  `Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_polyTimeReducible`: **Refutations of
  Theorem 1** (`thm:gen_selfreduc`, `main.tex:200–225`) — self-reducibility is not preserved
  under polynomial-time many-one reductions (`main.tex:187–188`), feasibility- and
  optimality-preserving polynomial-time bijections (`main.tex:208–209`), or even exact
  cost-, atom-, and solution-preserving polynomial-time embeddings into MWISP.
-/

public section

namespace Papers.arxiv_1603_02457

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Self-reducibility definition (Zych 2012, `main.tex:149–156`) -/

/-- A combinatorial optimization problem whose feasible solutions are finite sets of discrete
atoms (`main.tex:149`). -/
@[ext]
structure AtomOptProblem (Inst Atom : Type*) where
  /-- Instance size `|I|`. -/
  size : Inst → ℕ
  /-- Set of atoms associated with an instance `I`. -/
  atoms : Inst → Set Atom
  /-- Set `R(I)` of feasible solutions, each a finite set of atoms. -/
  feasible : Inst → Set (Finset Atom)
  /-- Every feasible solution consists only of atoms of `I`. -/
  feasible_subset : ∀ I H, H ∈ feasible I → (H : Set Atom) ⊆ atoms I
  /-- Objective cost function `cost(I, H)`. -/
  cost : Inst → Finset Atom → ℕ

/-- The set `R(I | α)` of feasible solutions to `I` containing atom `α` (`main.tex:153`). -/
@[expose] def AtomOptProblem.feasibleWith {Inst Atom : Type*}
    (P : AtomOptProblem Inst Atom) (I : Inst) (a : Atom) : Set (Finset Atom) :=
  {S ∈ P.feasible I | a ∈ S}

/-- Zych's self-reducibility conditions (`main.tex:151–156`) for a reduction map
`Δ : Inst → Atom → Inst`: for every instance `I` and atom `α` belonging to at least one
feasible solution of `I`,
1. `|Δ(I, α)| < |I|`, `α ∉ H` for every `H ∈ R(Δ(I, α))`, and `H ↦ insert α H` is a bijection
   from `R(Δ(I, α))` onto `R(I | α)`;
2. there exists a constant `c = cost(I, α)` (independent of `H`) such that
   `cost(I, insert α H) = cost(Δ(I, α), H) + c` for all `H ∈ R(Δ(I, α))`. -/
def IsSelfReduction {Inst Atom : Type*} [DecidableEq Atom] (P : AtomOptProblem Inst Atom)
    (Δ : Inst → Atom → Inst) : Prop :=
  ∀ I a, (P.feasibleWith I a).Nonempty →
    P.size (Δ I a) < P.size I ∧
    (∀ H ∈ P.feasible (Δ I a), a ∉ H) ∧
    Set.BijOn (insert a) (P.feasible (Δ I a)) (P.feasibleWith I a) ∧
    ∃ c : ℕ, ∀ H ∈ P.feasible (Δ I a), P.cost I (insert a H) = P.cost (Δ I a) H + c

/-- Purely structural self-reducibility (existence of a reduction `Δ` satisfying conditions 1–2,
without imposing polynomial-time computability). Disproving this is strictly stronger than
disproving polynomial-time self-reducibility. -/
def IsStructurallySelfReducible {Inst Atom : Type*} [DecidableEq Atom]
    (P : AtomOptProblem Inst Atom) : Prop :=
  ∃ Δ : Inst → Atom → Inst, IsSelfReduction P Δ

/-- Polynomial-time self-reducibility (`main.tex:151–156`) with respect to binary encodings
`encI` and `encA` in `CslibFrontier`'s multi-tape Turing machine model. -/
def IsPolyTimeSelfReducible {Inst Atom : Type} [DecidableEq Atom]
    (P : AtomOptProblem Inst Atom) (encI : Inst ↪ List Bool) (encA : Atom ↪ List Bool) : Prop :=
  ∃ Δ : Inst → Atom → Inst,
    ComputableInPolyTime (fun p : Inst × Atom ↦ Δ p.1 p.2) (encPair encI encA) encI ∧
    IsSelfReduction P Δ

/-- Polynomial-time self-reducibility implies structural self-reducibility. -/
theorem IsPolyTimeSelfReducible.toStructurally {Inst Atom : Type} [DecidableEq Atom]
    {P : AtomOptProblem Inst Atom} {encI : Inst ↪ List Bool} {encA : Atom ↪ List Bool}
    (h : IsPolyTimeSelfReducible P encI encA) : IsStructurallySelfReducible P :=
  let ⟨Δ, _, hΔ⟩ := h
  ⟨Δ, hΔ⟩

/-! ### Lemma 2 (`main.tex:193–195`): MWISP is self-reducible -/

/-- A vertex-weighted finite graph represented by a `Cslib.Complexity.Graph` and an association
list of vertex weights `(v, w)`. -/
@[ext]
structure WeightedGraph where
  /-- Underlying finite graph `(V, E)`. -/
  graph : Graph
  /-- Association list assigning weights to vertices. -/
  weights : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `WeightedGraph` via `encGraph` and `encList (encPair encNat encNat)`. -/
enc_structure encWeightedGraph : WeightedGraph where
  graph : encGraph,
  weights : (encList (encPair encNat encNat))

attribute [local fun_prop] encWeightedGraph_graph_polyTime
  encWeightedGraph_weights_polyTime encWeightedGraph_mk_polyTime

/-- Weight of vertex `v` in `G` (first entry in `G.weights` matching `v`, or `0` if absent). -/
@[expose] def WeightedGraph.vertexWeight (G : WeightedGraph) (v : ℕ) : ℕ :=
  match G.weights.find? (fun p ↦ p.1 == v) with
  | some p => p.2
  | none => 0

/-- Maximum Weighted Independent Set Problem (MWISP) as an `AtomOptProblem` (`main.tex:193`). -/
@[expose] def mwispProblem : AtomOptProblem WeightedGraph ℕ where
  size G := G.graph.vertices.toFinset.card
  atoms G := {v | v ∈ G.graph.vertices}
  feasible G := {H : Finset ℕ | (∀ v ∈ H, v ∈ G.graph.vertices) ∧
    G.graph.toSimpleGraph.IsIndepSet (H : Set ℕ)}
  feasible_subset _ _ hH := hH.1
  cost G H := ∑ v ∈ H, G.vertexWeight v

/-- Closed-neighborhood deletion `Δ(G, v) = G - N[v]`: removes `v` and all its neighbors from
the declared vertex list while preserving `edges` and `weights`. -/
@[expose] def mwispReduce (G : WeightedGraph) (v : ℕ) : WeightedGraph :=
  ⟨⟨G.graph.vertices.filter fun u ↦ !(u == v || G.graph.adjBool v u), G.graph.edges⟩, G.weights⟩

private theorem mem_mwispReduce_vertices {G : WeightedGraph} {v u : ℕ} :
    u ∈ (mwispReduce G v).graph.vertices ↔
      u ∈ G.graph.vertices ∧ u ≠ v ∧ ¬ G.graph.toSimpleGraph.Adj v u := by
  simp only [mwispReduce, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, Graph.adjBool_eq_false_iff]

/-- `mwispReduce` satisfies Zych's structural self-reducibility conditions for MWISP. -/
theorem mwispReduce_isSelfReduction : IsSelfReduction mwispProblem mwispReduce := by
  intro G v hne
  rcases hne with ⟨S0, ⟨hS0_sub, _⟩, hvS0⟩
  have hv_mem : v ∈ G.graph.vertices := hS0_sub v hvS0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Condition 1a: strict size decrease |V(G - N[v])| < |V(G)|
    change (mwispReduce G v).graph.vertices.toFinset.card < G.graph.vertices.toFinset.card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro u hu
      rw [List.mem_toFinset] at hu ⊢
      exact (mem_mwispReduce_vertices.mp hu).1
    · intro heq
      have hv_in : v ∈ (mwispReduce G v).graph.vertices.toFinset := by
        rw [heq, List.mem_toFinset]
        exact hv_mem
      rw [List.mem_toFinset, mem_mwispReduce_vertices] at hv_in
      exact hv_in.2.1 rfl
  · -- Condition 1b: v ∉ H for every H ∈ R(G - N[v])
    intro H hH hvH
    exact (mem_mwispReduce_vertices.mp (hH.1 v hvH)).2.1 rfl
  · -- Condition 1c: H ↦ insert v H is a bijection R(G - N[v]) ↔ R(G | v)
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v H⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huH
        · exact hv_mem
        · exact (mem_mwispReduce_vertices.mp (hH.1 u huH)).1
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxH
        · rcases hy with rfl | hyH
          · exact absurd rfl hxy
          · exact (mem_mwispReduce_vertices.mp (hH.1 y hyH)).2.2
        · rcases hy with rfl | hyH
          · intro hadj
            exact (mem_mwispReduce_vertices.mp (hH.1 x hxH)).2.2 hadj.symm
          · exact hH.2 hxH hyH hxy
    · intro H₁ hH₁ H₂ hH₂ heq
      have hv₁ : v ∉ H₁ := fun hv ↦ (mem_mwispReduce_vertices.mp (hH₁.1 v hv)).2.1 rfl
      have hv₂ : v ∉ H₂ := fun hv ↦ (mem_mwispReduce_vertices.mp (hH₂.1 v hv)).2.1 rfl
      have := congrArg (fun s ↦ Finset.erase s v) heq
      simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using this
    · intro S hS
      rcases hS with ⟨⟨hS_sub, hS_indep⟩, hvS⟩
      refine ⟨S.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvS⟩
      · intro u hu
        rcases Finset.mem_erase.mp hu with ⟨huv, huS⟩
        rw [mem_mwispReduce_vertices]
        exact ⟨hS_sub u huS, huv, hS_indep hvS huS huv.symm⟩
      · intro x hx y hy hxy
        exact hS_indep (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
  · -- Condition 2: cost(G, insert v H) = cost(G - N[v], H) + weight(v)
    refine ⟨G.vertexWeight v, fun H hH ↦ ?_⟩
    have hvH : v ∉ H := fun hv ↦ (mem_mwispReduce_vertices.mp (hH.1 v hv)).2.1 rfl
    change ∑ u ∈ insert v H, G.vertexWeight u =
      (∑ u ∈ H, (mwispReduce G v).vertexWeight u) + G.vertexWeight v
    rw [Finset.sum_insert hvH, add_comm]
    rfl

/-- `mwispReduce` is polynomial-time computable in `CslibFrontier`'s multi-tape Turing machine
model. -/
theorem computableInPolyTime_mwispReduce :
    ComputableInPolyTime (fun p : WeightedGraph × ℕ ↦ mwispReduce p.1 p.2)
      (encPair encWeightedGraph encNat) encWeightedGraph := by
  have hG : ComputableInPolyTime (fun p : WeightedGraph × ℕ ↦ p.1.graph)
      (encPair encWeightedGraph encNat) encGraph :=
    encWeightedGraph_graph_polyTime (ComputableInPolyTime.fst encWeightedGraph encNat)
  have hW : ComputableInPolyTime (fun p : WeightedGraph × ℕ ↦ p.1.weights)
      (encPair encWeightedGraph encNat) (encList (encPair encNat encNat)) :=
    encWeightedGraph_weights_polyTime (ComputableInPolyTime.fst encWeightedGraph encNat)
  have hV : ComputableInPolyTime (fun p : WeightedGraph × ℕ ↦ p.1.graph.vertices)
      (encPair encWeightedGraph encNat) (encList encNat) :=
    encGraph_vertices_polyTime hG
  have hE : ComputableInPolyTime (fun p : WeightedGraph × ℕ ↦ p.1.graph.edges)
      (encPair encWeightedGraph encNat) (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime hG
  have hpred : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ !(q.2 == q.1.2 || q.1.1.adjBool q.1.2 q.2))
      (encPair (encPair encGraph encNat) encNat) encBool := by
    have hq2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encGraph encNat) encNat) encNat :=
      ComputableInPolyTime.snd (encPair encGraph encNat) encNat
    have hq12 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encGraph encNat) encNat) encNat :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.fst (encPair encGraph encNat) encNat)
    have heq : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2 == q.1.2)
        (encPair (encPair encGraph encNat) encNat) encBool :=
      ComputableInPolyTime.beq hq2 hq12
    have hadj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.adjBool q.1.2 q.2)
        (encPair (encPair encGraph encNat) encNat) encBool :=
      Graph.computableInPolyTime_adjBool
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_or' heq hadj)
  have hpar : ComputableInPolyTime (fun p : WeightedGraph × ℕ ↦ (p.1.graph, p.2))
      (encPair encWeightedGraph encNat) (encPair encGraph encNat) :=
    hG.pair (ComputableInPolyTime.snd encWeightedGraph encNat)
  have hfilt : ComputableInPolyTime
      (fun p : WeightedGraph × ℕ ↦
        p.1.graph.vertices.filter fun u ↦ !(u == p.2 || p.1.graph.adjBool p.2 u))
      (encPair encWeightedGraph encNat) (encList encNat) :=
    ComputableInPolyTime.filterWith hpred hpar hV
  have hgraph' : ComputableInPolyTime
      (fun p : WeightedGraph × ℕ ↦
        Graph.mk (p.1.graph.vertices.filter fun u ↦ !(u == p.2 || p.1.graph.adjBool p.2 u))
          p.1.graph.edges)
      (encPair encWeightedGraph encNat) encGraph :=
    encGraph_mk_polyTime hfilt hE
  exact encWeightedGraph_mk_polyTime hgraph' hW

/-- **Lemma 2** (`main.tex:193–195`): Maximum Weighted Independent Set Problem (MWISP) is
polynomial-time self-reducible. -/
theorem mwisp_isPolyTimeSelfReducible :
    IsPolyTimeSelfReducible mwispProblem encWeightedGraph encNat :=
  ⟨mwispReduce, computableInPolyTime_mwispReduce, mwispReduce_isSelfReduction⟩

/-- Standing-hypothesis non-vacuity witness: `mwispProblem` has a non-degenerate `3`-vertex
weighted instance with nontrivial feasible independent sets and weights. -/
theorem mwisp_nonvacuity_witness :
    ∃ G : WeightedGraph, ∃ H₁ H₂ : Finset ℕ,
      G.graph.vertices.toFinset.card = 3 ∧
      H₁ ∈ mwispProblem.feasible G ∧ H₂ ∈ mwispProblem.feasible G ∧
      H₁ ≠ H₂ ∧ mwispProblem.cost G H₁ < mwispProblem.cost G H₂ := by
  let G : WeightedGraph := ⟨⟨[0, 1, 2], [(0, 1)]⟩, [(0, 2), (1, 3), (2, 4)]⟩
  refine ⟨G, {0}, {1, 2}, by decide, ?_, ?_, by decide, by decide⟩
  · refine ⟨by decide, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · refine ⟨by decide, ?_⟩
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rw [Graph.toSimpleGraph_adj] at hadj
    rcases hadj with ⟨_, hmem | hmem⟩ <;> simp [G] at hmem <;> omega

/-! ### Refutation of Lemma 1 (`main.tex:160–185`): CSP is NOT self-reducible -/

/-- Atom of a CSP instance (`main.tex:165`): a pair `(seqIdx, startPos)` identifying a length-`l`
substring occurrence in sequence `seqIdx`. -/
abbrev CSPAtom : Type := ℕ × ℕ

/-- The set of atoms `(i, sol i)` corresponding to a `CSPSolution I`. -/
@[expose] def cspSolToFinset {α : Type*} (I : CSPInstance α)
    (sol : CSPSolution I) : Finset CSPAtom :=
  Finset.univ.image fun i : Fin I.numSeqs ↦ (i.1, (sol i).1)

/-- `cspSolToFinset I` is injective on `CSPSolution I`. -/
theorem cspSolToFinset_injective {α : Type*} (I : CSPInstance α) :
    Function.Injective (cspSolToFinset I) := by
  intro s₁ s₂ heq
  funext i
  have hmem : (i.1, (s₁ i).1) ∈ cspSolToFinset I s₂ := by
    rw [← heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  have hij : j = i := Fin.ext (Prod.mk.inj hj).1
  subst hij
  exact Fin.ext (Prod.mk.inj hj).2.symm

/-- Every feasible atom set `cspSolToFinset I sol` has cardinality `I.numSeqs`. -/
theorem card_cspSolToFinset {α : Type*} (I : CSPInstance α) (sol : CSPSolution I) :
    (cspSolToFinset I sol).card = I.numSeqs := by
  rw [cspSolToFinset, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (Prod.mk.inj hij).1

/-- Recovering `cspCost` from a feasible atom set `H` (or `0` if `H` is infeasible). -/
noncomputable def cspAtomCost {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (H : Finset CSPAtom) : ℕ :=
  @dite _ (∃ sol : CSPSolution I, cspSolToFinset I sol = H) (Classical.propDecidable _)
    (fun h ↦ cspCost I h.choose) (fun _ ↦ 0)

/-- For every `sol : CSPSolution I`, `cspAtomCost I (cspSolToFinset I sol) = cspCost I sol`. -/
theorem cspAtomCost_cspSolToFinset {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (I : CSPInstance α) (sol : CSPSolution I) :
    cspAtomCost I (cspSolToFinset I sol) = cspCost I sol := by
  have hex : ∃ s : CSPSolution I, cspSolToFinset I s = cspSolToFinset I sol := ⟨sol, rfl⟩
  unfold cspAtomCost
  simp only [hex, ↓reduceDIte]
  have hEq : hex.choose = sol := cspSolToFinset_injective I hex.choose_spec
  rw [hEq]

/-- The Closest Substring Problem framed as an `AtomOptProblem` (`main.tex:165`), parameterized
by an arbitrary size function `sz : CSPInstance α → ℕ` (so the refutation holds for every
choice of instance size measure). -/
noncomputable def cspAtomProblem (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (sz : CSPInstance α → ℕ) :
    AtomOptProblem (CSPInstance α) CSPAtom where
  size := sz
  atoms I := {a | a.1 < I.numSeqs ∧ a.2 < numSubstrings I.seqLen I.patLen}
  feasible I := Set.range (cspSolToFinset I)
  feasible_subset I H hH := by
    rcases hH with ⟨sol, rfl⟩
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact ⟨i.2, (sol i).2⟩
  cost := cspAtomCost

/-- Helper instance on `2` sequences of length `2` over any nontrivial alphabet `α`:
`S_0 = [a, b]`, `S_1 = [a, b]` with `patLen = 1`. -/
@[expose] def twoSeqCounterexample {α : Type*} (a b : α) : CSPInstance α where
  numSeqs := 2
  seqLen := 2
  patLen := 1
  patLen_le := Nat.le_succ 1
  seqs _ j := if j.1 = 0 then a else b

/-- Helper instance on `3` sequences of length `2` over any nontrivial alphabet `α`:
`S_0 = S_1 = S_2 = [a, b]` with `patLen = 1`. -/
@[expose] def threeSeqCounterexample {α : Type*} (a b : α) : CSPInstance α where
  numSeqs := 3
  seqLen := 2
  patLen := 1
  patLen_le := Nat.le_succ 1
  seqs _ j := if j.1 = 0 then a else b

/-- **Refutation of the proof of Lemma 1** (`main.tex:166–185`): the paper's proposed reduction
`Δ(S, y_i) = S \ {S_i}` (removing the sequence `S_i` from which atom `y_i` is drawn) fails the
second self-reducibility condition (`cost(S, H ⊕ y_i) = cost(S \ {S_i}, H) + cost(S, y_i)`)
already on a `3`-sequence instance: extending `H_1 = (a, a)` by `a` changes the cost by `0`,
while extending `H_2 = (b, b)` by `a` changes the cost by `1`. -/
theorem csp_paperDelta_fails_additivity {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {a b : α} (hab : a ≠ b) :
    let I := threeSeqCounterexample a b
    let Ired := twoSeqCounterexample a b
    let H₁ : CSPSolution Ired := fun _ ↦ ⟨0, Nat.zero_lt_succ 1⟩
    let H₂ : CSPSolution Ired := fun _ ↦ ⟨1, Nat.lt_succ_self 1⟩
    let ext₁ : CSPSolution I := fun _ ↦ ⟨0, Nat.zero_lt_succ 1⟩
    let ext₂ : CSPSolution I := fun i ↦
      if i.1 < 2 then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩
    cspCost Ired H₁ = 0 ∧ cspCost Ired H₂ = 0 ∧
    cspCost I ext₁ = 0 ∧ cspCost I ext₂ = 1 ∧
    ¬ ∃ c : ℕ, cspCost I ext₁ = cspCost Ired H₁ + c ∧
      cspCost I ext₂ = cspCost Ired H₂ + c := by
  intro I Ired H₁ H₂ ext₁ ext₂
  have hH₁ : cspCost Ired H₁ = 0 := by
    rw [cspCost_two_seqs Ired rfl H₁]
    have heq : Ired.occ H₁ ⟨0, Nat.zero_lt_succ 1⟩ = Ired.occ H₁ ⟨1, Nat.lt_succ_self 1⟩ := by
      funext j
      simp [Ired, H₁, twoSeqCounterexample, CSPInstance.occ_apply]
    rw [heq, hammingDist_self]
  have hH₂ : cspCost Ired H₂ = 0 := by
    rw [cspCost_two_seqs Ired rfl H₂]
    have heq : Ired.occ H₂ ⟨0, Nat.zero_lt_succ 1⟩ = Ired.occ H₂ ⟨1, Nat.lt_succ_self 1⟩ := by
      funext j
      simp [Ired, H₂, twoSeqCounterexample, CSPInstance.occ_apply]
    rw [heq, hammingDist_self]
  have hext₁ : cspCost I ext₁ = 0 := by
    let va : Fin I.patLen → α := fun _ ↦ a
    have hle := cspCost_le_totalHammingDist I ext₁ va
    have h0 : totalHammingDist I va ext₁ = 0 := by
      rw [totalHammingDist_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have heq : va = I.occ ext₁ i := by
        funext j
        have hj0 : j.1 = 0 := by
          have hj : j.1 < 1 := j.2
          omega
        rw [CSPInstance.occ_apply, substringAt_apply]
        simp [va, I, ext₁, threeSeqCounterexample, hj0]
      rw [← heq, hammingDist_self]
    omega
  have hext₂ : cspCost I ext₂ = 1 := by
    let vb : Fin I.patLen → α := fun _ ↦ b
    let i0 : Fin I.numSeqs := ⟨0, Nat.zero_lt_succ 2⟩
    let i1 : Fin I.numSeqs := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    let i2 : Fin I.numSeqs := ⟨2, Nat.lt_succ_self 2⟩
    apply le_antisymm
    · have hle := cspCost_le_totalHammingDist I ext₂ vb
      have h1 : totalHammingDist I vb ext₂ = 1 := by
        rw [totalHammingDist_eq_sum]
        change ∑ i : Fin 3, hammingDist vb (I.occ ext₂ i) = 1
        rw [Fin.sum_univ_three]
        have hd0 : hammingDist vb (I.occ ext₂ i0) = 0 := by
          have : vb = I.occ ext₂ i0 := by
            funext j
            rw [CSPInstance.occ_apply, substringAt_apply]
            simp [vb, i0, I, ext₂, threeSeqCounterexample]
          rw [← this, hammingDist_self]
        have hd1 : hammingDist vb (I.occ ext₂ i1) = 0 := by
          have : vb = I.occ ext₂ i1 := by
            funext j
            rw [CSPInstance.occ_apply, substringAt_apply]
            simp [vb, i1, I, ext₂, threeSeqCounterexample]
          rw [← this, hammingDist_self]
        have hd2 : hammingDist vb (I.occ ext₂ i2) = 1 := by
          unfold hammingDist
          have hne : vb ⟨0, Nat.zero_lt_one⟩ ≠ I.occ ext₂ i2 ⟨0, Nat.zero_lt_one⟩ := by
            simpa [vb, i2, I, ext₂, threeSeqCounterexample, CSPInstance.occ_apply,
              substringAt_apply] using hab.symm
          have hfilt : (Finset.univ.filter fun j : Fin I.patLen ↦
              vb j ≠ I.occ ext₂ i2 j) = {⟨0, Nat.zero_lt_one⟩} := by
            ext j
            have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
              have hlt : j.1 < 1 := j.2
              have h0 : j.1 = 0 := by omega
              exact Fin.ext h0
            subst hj
            simp [hne]
          rw [hfilt, Finset.card_singleton]
        change hammingDist vb (I.occ ext₂ i0) + hammingDist vb (I.occ ext₂ i1) +
          hammingDist vb (I.occ ext₂ i2) = 1
        omega
      omega
    · by_contra hlt
      have hzero : cspCost I ext₂ = 0 := by omega
      have hall := (cspCost_eq_zero_iff I ext₂).mp hzero
      have h02 := congrFun ((hall i0).trans (hall i2).symm) ⟨0, Nat.zero_lt_one⟩
      simp [i0, i2, I, ext₂, threeSeqCounterexample, CSPInstance.occ_apply, substringAt_apply]
        at h02
      exact hab h02.symm
  refine ⟨hH₁, hH₂, hext₁, hext₂, ?_⟩
  rintro ⟨c, hc1, hc2⟩
  omega

/-- **Full refutation of Lemma 1** (`main.tex:160–185`): over any nontrivial finite alphabet `α`
and for any instance size measure `sz`, **no** reduction function `Δ` whatsoever (even without
polynomial-time computability) makes `cspAtomProblem α sz` self-reducible. -/
theorem csp_not_structurallySelfReducible {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (sz : CSPInstance α → ℕ) :
    ¬ IsStructurallySelfReducible (cspAtomProblem α sz) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have : Nonempty α := ⟨a⟩
  rintro ⟨Δ, hΔ⟩
  let I := twoSeqCounterexample a b
  let sol₀ : CSPSolution I := fun _ ↦ ⟨0, Nat.zero_lt_succ 1⟩
  let sol₁ : CSPSolution I := fun i ↦
    if i.1 = 0 then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩
  let atom₀ : CSPAtom := (1, 0)
  have hS₀ : cspSolToFinset I sol₀ ∈ (cspAtomProblem α sz).feasibleWith I atom₀ := by
    refine ⟨⟨sol₀, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨1, Nat.lt_succ_self 1⟩, Finset.mem_univ _, rfl⟩
  have hS₁ : cspSolToFinset I sol₁ ∈ (cspAtomProblem α sz).feasibleWith I atom₀ := by
    refine ⟨⟨sol₁, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨1, Nat.lt_succ_self 1⟩, Finset.mem_univ _, by simp [sol₁, atom₀]⟩
  obtain ⟨_, hnotmem, hbij, c, hcost⟩ := hΔ I atom₀ ⟨_, hS₀⟩
  obtain ⟨H₀, hH₀_feas, hH₀_ins⟩ := hbij.2.2 hS₀
  obtain ⟨H₁, hH₁_feas, hH₁_ins⟩ := hbij.2.2 hS₁
  rcases hH₀_feas with ⟨sol₀', rfl⟩
  rcases hH₁_feas with ⟨sol₁', rfl⟩
  -- Deduce (Δ I atom₀).numSeqs = 1 from |insert atom₀ H₀| = |S₀| = 2.
  have hcard : (insert atom₀ (cspSolToFinset (Δ I atom₀) sol₀')).card = 2 := by
    rw [hH₀_ins, card_cspSolToFinset]
    rfl
  have hnot₀ : atom₀ ∉ cspSolToFinset (Δ I atom₀) sol₀' := hnotmem _ ⟨sol₀', rfl⟩
  rw [Finset.card_insert_of_notMem hnot₀, card_cspSolToFinset] at hcard
  have hnum1 : (Δ I atom₀).numSeqs = 1 := by omega
  -- Every solution of a 1-sequence instance has cost 0.
  have hc0' : cspCost (Δ I atom₀) sol₀' = 0 :=
    cspCost_eq_zero_of_numSeqs_eq_one (Δ I atom₀) hnum1 sol₀'
  have hc1' : cspCost (Δ I atom₀) sol₁' = 0 :=
    cspCost_eq_zero_of_numSeqs_eq_one (Δ I atom₀) hnum1 sol₁'
  -- Compute cspCost I sol₀ = 0 and cspCost I sol₁ = 1.
  have hc0 : cspCost I sol₀ = 0 := by
    rw [cspCost_two_seqs I rfl sol₀]
    have heq : I.occ sol₀ ⟨0, Nat.zero_lt_succ 1⟩ = I.occ sol₀ ⟨1, Nat.lt_succ_self 1⟩ := by
      funext j; simp [I, sol₀, twoSeqCounterexample, CSPInstance.occ_apply]
    rw [heq, hammingDist_self]
  have hc1 : cspCost I sol₁ = 1 := by
    rw [cspCost_two_seqs I rfl sol₁]
    unfold hammingDist
    have hne : I.occ sol₁ ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_one⟩ ≠
        I.occ sol₁ ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_one⟩ := by
      simpa [I, sol₁, twoSeqCounterexample, CSPInstance.occ_apply, substringAt_apply] using hab.symm
    have hfilt : (Finset.univ.filter fun j : Fin I.patLen ↦
        I.occ sol₁ ⟨0, Nat.zero_lt_succ 1⟩ j ≠ I.occ sol₁ ⟨1, Nat.lt_succ_self 1⟩ j) =
        {⟨0, Nat.zero_lt_one⟩} := by
      ext j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
        have hlt : j.1 < 1 := j.2
        have h0 : j.1 = 0 := by omega
        exact Fin.ext h0
      subst hj
      simp [hne]
    rw [hfilt, Finset.card_singleton]
  have heq0 := hcost _ ⟨sol₀', rfl⟩
  have heq1 := hcost _ ⟨sol₁', rfl⟩
  change cspAtomCost I (insert atom₀ (cspSolToFinset (Δ I atom₀) sol₀')) =
    cspAtomCost (Δ I atom₀) (cspSolToFinset (Δ I atom₀) sol₀') + c at heq0
  change cspAtomCost I (insert atom₀ (cspSolToFinset (Δ I atom₀) sol₁')) =
    cspAtomCost (Δ I atom₀) (cspSolToFinset (Δ I atom₀) sol₁') + c at heq1
  rw [hH₀_ins, cspAtomCost_cspSolToFinset, cspAtomCost_cspSolToFinset, hc0, hc0'] at heq0
  rw [hH₁_ins, cspAtomCost_cspSolToFinset, cspAtomCost_cspSolToFinset, hc1, hc1'] at heq1
  omega

/-- Immediate polynomial-time corollary of `csp_not_structurallySelfReducible`:
CSP is not polynomial-time self-reducible for any binary encodings. -/
theorem csp_not_polyTimeSelfReducible {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (sz : CSPInstance α → ℕ)
    (encI : CSPInstance α ↪ List Bool) (encA : CSPAtom ↪ List Bool) :
    ¬ IsPolyTimeSelfReducible (cspAtomProblem α sz) encI encA :=
  fun h ↦ csp_not_structurallySelfReducible sz h.toStructurally

/-- Standing-hypothesis non-vacuity witness for `cspAtomProblem (Fin 2) CSPInstance.numSeqs`:
exhibits a non-degenerate `3`-sequence instance with distinct feasible solutions of different
costs. -/
theorem cspAtomProblem_nonvacuity_witness :
    ∃ I : CSPInstance (Fin 2), ∃ H₁ H₂ : Finset CSPAtom,
      I.numSeqs = 3 ∧ I.seqLen = 2 ∧ I.patLen = 1 ∧
      H₁ ∈ (cspAtomProblem (Fin 2) CSPInstance.numSeqs).feasible I ∧
      H₂ ∈ (cspAtomProblem (Fin 2) CSPInstance.numSeqs).feasible I ∧
      H₁ ≠ H₂ ∧
      (cspAtomProblem (Fin 2) CSPInstance.numSeqs).cost I H₁ <
        (cspAtomProblem (Fin 2) CSPInstance.numSeqs).cost I H₂ := by
  let I := threeSeqCounterexample (0 : Fin 2) (1 : Fin 2)
  let s₁ : CSPSolution I := fun _ ↦ ⟨0, Nat.zero_lt_succ 1⟩
  let s₂ : CSPSolution I := fun i ↦
    if i.1 < 2 then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩
  have h := csp_paperDelta_fails_additivity (α := Fin 2) (a := 0) (b := 1) (by decide)
  refine ⟨I, cspSolToFinset I s₁, cspSolToFinset I s₂, rfl, rfl, rfl,
    ⟨s₁, rfl⟩, ⟨s₂, rfl⟩, ?_, ?_⟩
  · intro heq
    have hs := cspSolToFinset_injective I heq
    have h0 := congrArg Fin.val (congrFun hs ⟨0, by decide⟩)
    simp [s₁, s₂] at h0
  · change cspAtomCost I (cspSolToFinset I s₁) < cspAtomCost I (cspSolToFinset I s₂)
    rw [cspAtomCost_cspSolToFinset, cspAtomCost_cspSolToFinset]
    have h1 : cspCost I s₁ = 0 := h.2.2.1
    have h2 : cspCost I s₂ = 1 := h.2.2.2.1
    omega

/-! ### Refutations of Theorem 1 (`thm:gen_selfreduc`, `main.tex:200–225`) -/

/-- A `WeightedGraph` whose distinct vertex count is even. -/
@[ext]
structure EvenWeightedGraph where
  /-- Underlying weighted graph. -/
  val : WeightedGraph
  /-- Evenness of the number of distinct vertices. -/
  even_card : Even val.graph.vertices.toFinset.card

/-- Binary encoding of `EvenWeightedGraph` inherited from `encWeightedGraph`. -/
def encEvenWeightedGraph : EvenWeightedGraph ↪ List Bool where
  toFun G := encWeightedGraph G.val
  inj' _ _ h := EvenWeightedGraph.ext (encWeightedGraph.injective h)

/-- MWISP restricted to weighted graphs of even vertex count. -/
@[expose] def evenMwispProblem : AtomOptProblem EvenWeightedGraph ℕ where
  size G := mwispProblem.size G.val
  atoms G := mwispProblem.atoms G.val
  feasible G := mwispProblem.feasible G.val
  feasible_subset G H hH := mwispProblem.feasible_subset G.val H hH
  cost G H := mwispProblem.cost G.val H

/-- **Refutation 1 of Theorem 1** (`thm:gen_selfreduc`, `main.tex:200–225`): even under the
strongest conceivable exact reduction — an injective polynomial-time embedding `f : A ↪ B`
preserving instances, atoms, feasible solutions, and exact objective costs into the
polynomial-time self-reducible problem `B = mwispProblem` — `A = evenMwispProblem` is **not**
even structurally self-reducible. -/
theorem thm_gen_selfreduc_refuted_exact_embedding :
    ComputableInPolyTime EvenWeightedGraph.val encEvenWeightedGraph encWeightedGraph ∧
    Function.Injective EvenWeightedGraph.val ∧
    (∀ I, evenMwispProblem.atoms I = mwispProblem.atoms I.val) ∧
    (∀ I, evenMwispProblem.feasible I = mwispProblem.feasible I.val) ∧
    (∀ I H, evenMwispProblem.cost I H = mwispProblem.cost I.val H) ∧
    IsPolyTimeSelfReducible mwispProblem encWeightedGraph encNat ∧
    ¬ IsStructurallySelfReducible evenMwispProblem := by
  refine ⟨ComputableInPolyTime.of_eq (fun _ ↦ rfl),
    fun _ _ h ↦ EvenWeightedGraph.ext h,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    mwisp_isPolyTimeSelfReducible, ?_⟩
  rintro ⟨Δ, hΔ⟩
  let G0 : WeightedGraph := ⟨⟨[0, 1], []⟩, [(0, 1), (1, 1)]⟩
  let I : EvenWeightedGraph := ⟨G0, by decide⟩
  have hS₁ : ({0} : Finset ℕ) ∈ evenMwispProblem.feasibleWith I 0 := by
    refine ⟨⟨by decide, ?_⟩, Finset.mem_singleton_self 0⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  have hS₂ : ({0, 1} : Finset ℕ) ∈ evenMwispProblem.feasibleWith I 0 := by
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    intro x _ y _ _ hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    simp [I, G0] at hadj
  obtain ⟨hsize, _, hbij, _⟩ := hΔ I 0 ⟨{0}, hS₁⟩
  have hsz2 : evenMwispProblem.size I = 2 := by decide
  rcases (Δ I 0).even_card with ⟨m, hm⟩
  have hzero : (Δ I 0).val.graph.vertices.toFinset.card = 0 := by
    change (Δ I 0).val.graph.vertices.toFinset.card < _ at hsize
    omega
  have hempty : (Δ I 0).val.graph.vertices.toFinset = ∅ :=
    Finset.card_eq_zero.mp hzero
  obtain ⟨H₁, hH₁, hins₁⟩ := hbij.2.2 hS₁
  obtain ⟨H₂, hH₂, hins₂⟩ := hbij.2.2 hS₂
  have hH₁_empty : H₁ = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    have hmem : u ∈ (Δ I 0).val.graph.vertices.toFinset := List.mem_toFinset.mpr (hH₁.1 u hu)
    rw [hempty] at hmem
    exact Finset.notMem_empty u hmem
  have hH₂_empty : H₂ = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    have hmem : u ∈ (Δ I 0).val.graph.vertices.toFinset := List.mem_toFinset.mpr (hH₂.1 u hu)
    rw [hempty] at hmem
    exact Finset.notMem_empty u hmem
  subst hH₁_empty
  subst hH₂_empty
  have hcontra : ({0} : Finset ℕ) = {0, 1} := hins₁.symm.trans hins₂
  have h1mem : (1 : ℕ) ∈ ({0} : Finset ℕ) := by rw [hcontra]; decide
  simp at h1mem

/-- Subset maximization with linear cost `|H|` on a list of available atoms `L : List ℕ`. -/
@[expose] def linearSubsetProblem : AtomOptProblem (List ℕ) ℕ where
  size L := L.toFinset.card
  atoms L := {v | v ∈ L}
  feasible L := {H : Finset ℕ | ∀ v ∈ H, v ∈ L}
  feasible_subset _ _ hH := hH
  cost _ H := H.card

/-- Subset maximization with quadratic cost `|H|^2` on a list of available atoms `L : List ℕ`. -/
@[expose] def quadraticSubsetProblem : AtomOptProblem (List ℕ) ℕ where
  size L := L.toFinset.card
  atoms L := {v | v ∈ L}
  feasible L := {H : Finset ℕ | ∀ v ∈ H, v ∈ L}
  feasible_subset _ _ hH := hH
  cost _ H := H.card ^ 2

/-- `linearSubsetProblem` is polynomial-time self-reducible via `Δ(L, a) = L.filter (· ≠ a)`. -/
theorem linearSubsetProblem_isPolyTimeSelfReducible :
    IsPolyTimeSelfReducible linearSubsetProblem (encList encNat) encNat := by
  let Δ : List ℕ → ℕ → List ℕ := fun L a ↦ L.filter fun u ↦ !(u == a)
  refine ⟨Δ, ?_, ?_⟩
  · have hpred : ComputableInPolyTime (fun p : ℕ × ℕ ↦ !(p.2 == p.1))
        (encPair encNat encNat) encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.snd encNat encNat)
          (ComputableInPolyTime.fst encNat encNat))
    exact ComputableInPolyTime.filterWith hpred
      (ComputableInPolyTime.snd (encList encNat) encNat)
      (ComputableInPolyTime.fst (encList encNat) encNat)
  · intro L a ⟨S0, hS0, haS0⟩
    have haL : a ∈ L := hS0 a haS0
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Δ L a).toFinset.card < L.toFinset.card
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [List.mem_toFinset] at hu ⊢
        exact (List.mem_filter.mp hu).1
      · intro heq
        have ha' : a ∈ (Δ L a).toFinset := by rw [heq, List.mem_toFinset]; exact haL
        rw [List.mem_toFinset] at ha'
        simp [Δ] at ha'
    · intro H hH haH
      have := hH a haH
      simp [Δ] at this
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        refine ⟨?_, Finset.mem_insert_self a H⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huH
        · exact haL
        · exact (List.mem_filter.mp (hH u huH)).1
      · intro H₁ hH₁ H₂ hH₂ heq
        have ha₁ : a ∉ H₁ := fun h ↦ by have := hH₁ a h; simp [Δ] at this
        have ha₂ : a ∉ H₂ := fun h ↦ by have := hH₂ a h; simp [Δ] at this
        have := congrArg (fun s ↦ Finset.erase s a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · intro S ⟨hS, haS⟩
        refine ⟨S.erase a, ?_, Finset.insert_erase haS⟩
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨hua, huS⟩
        simp [Δ, hS u huS, hua]
    · refine ⟨1, fun H hH ↦ ?_⟩
      have haH : a ∉ H := fun h ↦ by have := hH a h; simp [Δ] at this
      change (insert a H).card = H.card + 1
      exact Finset.card_insert_of_notMem haH

/-- `quadraticSubsetProblem` is not structurally self-reducible (for any reduction `Δ`), because
`(card H + 1)^2 - card H ^ 2 = 2 * card H + 1` depends on `card H`. -/
theorem quadraticSubsetProblem_not_structurallySelfReducible :
    ¬ IsStructurallySelfReducible quadraticSubsetProblem := by
  rintro ⟨Δ, hΔ⟩
  let L : List ℕ := [0, 1]
  have hS₁ : ({0} : Finset ℕ) ∈ quadraticSubsetProblem.feasibleWith L 0 := by
    refine ⟨?_, Finset.mem_singleton_self 0⟩
    intro u hu
    simp only [Finset.mem_singleton] at hu
    subst hu
    simp [L]
  have hS₂ : ({0, 1} : Finset ℕ) ∈ quadraticSubsetProblem.feasibleWith L 0 := by
    refine ⟨?_, by decide⟩
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [L]
  obtain ⟨_, hnotmem, hbij, c, hcost⟩ := hΔ L 0 ⟨{0}, hS₁⟩
  obtain ⟨H₁, hH₁, hins₁⟩ := hbij.2.2 hS₁
  obtain ⟨H₂, hH₂, hins₂⟩ := hbij.2.2 hS₂
  have hnot₁ : (0 : ℕ) ∉ H₁ := hnotmem H₁ hH₁
  have hnot₂ : (0 : ℕ) ∉ H₂ := hnotmem H₂ hH₂
  have hcard₁ : H₁.card = 0 := by
    have h := congrArg Finset.card hins₁
    rw [Finset.card_insert_of_notMem hnot₁, Finset.card_singleton] at h
    omega
  have hcard₂ : H₂.card = 1 := by
    have h := congrArg Finset.card hins₂
    rw [Finset.card_insert_of_notMem hnot₂] at h
    have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
    omega
  have hc₁ := hcost H₁ hH₁
  have hc₂ := hcost H₂ hH₂
  change (insert 0 H₁).card ^ 2 = H₁.card ^ 2 + c at hc₁
  change (insert 0 H₂).card ^ 2 = H₂.card ^ 2 + c at hc₂
  rw [hins₁, hcard₁] at hc₁
  rw [hins₂, hcard₂] at hc₂
  have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [h2] at hc₂
  simp at hc₁ hc₂
  omega

/-- **Refutation 2 of Theorem 1** (`thm:gen_selfreduc`, `main.tex:208–209`): even when `f = id`
is a polynomial-time bijection on instances, atoms, feasible solutions, and optimal solutions
(`(I, H) ∈ D_A × R_A(I) ↔ (f I, f H) ∈ D_B × R_B(f I)` and `cost_A` is a strictly monotone
transformation of `cost_B`), `B = linearSubsetProblem` is polynomial-time self-reducible while
`A = quadraticSubsetProblem` is **not** structurally self-reducible. -/
theorem thm_gen_selfreduc_refuted_feasibility_bijection :
    ComputableInPolyTime (id : List ℕ → List ℕ) (encList encNat) (encList encNat) ∧
    (∀ I H, H ∈ quadraticSubsetProblem.feasible I ↔ H ∈ linearSubsetProblem.feasible I) ∧
    (∀ I H₁ H₂, quadraticSubsetProblem.cost I H₁ ≤ quadraticSubsetProblem.cost I H₂ ↔
      linearSubsetProblem.cost I H₁ ≤ linearSubsetProblem.cost I H₂) ∧
    IsPolyTimeSelfReducible linearSubsetProblem (encList encNat) encNat ∧
    ¬ IsStructurallySelfReducible quadraticSubsetProblem := by
  refine ⟨ComputableInPolyTime.id', fun _ _ ↦ Iff.rfl, ?_,
    linearSubsetProblem_isPolyTimeSelfReducible,
    quadraticSubsetProblem_not_structurallySelfReducible⟩
  intro I H₁ H₂
  change H₁.card ^ 2 ≤ H₂.card ^ 2 ↔ H₁.card ≤ H₂.card
  constructor
  · intro h
    by_contra hlt
    have hgt : H₂.card < H₁.card := Nat.lt_of_not_le hlt
    have : H₂.card ^ 2 < H₁.card ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
    omega
  · intro h
    exact Nat.pow_le_pow_left h 2

/-- Decision version of `quadraticSubsetProblem`: pairs `(L, k)` admitting a feasible subset
`H ⊆ L` with `|H|^2 ≥ k`. -/
@[expose] def QuadraticSubsetDecision : Set (List ℕ × ℕ) :=
  {p | ∃ H ∈ quadraticSubsetProblem.feasible p.1, p.2 ≤ quadraticSubsetProblem.cost p.1 H}

/-- Decision version of MWISP: pairs `(G, k)` admitting a feasible independent set `H` of weight
at least `k`. -/
@[expose] def MWISPDecision : Set (WeightedGraph × ℕ) :=
  {p | ∃ H ∈ mwispProblem.feasible p.1, p.2 ≤ mwispProblem.cost p.1 H}

/-- Polynomial-time many-one reduction from `QuadraticSubsetDecision` to `MWISPDecision`. -/
@[expose] def quadToMWISP (p : List ℕ × ℕ) : WeightedGraph × ℕ :=
  let n := (Graph.distinctVertices ⟨p.1, []⟩).length
  if !(decide (n * n < p.2)) then
    (⟨⟨[0], []⟩, [(0, 1)]⟩, 1)
  else
    (⟨⟨[], []⟩, []⟩, 1)

private theorem computableInPolyTime_quadToMWISP :
    ComputableInPolyTime quadToMWISP
      (encPair (encList encNat) encNat) (encPair encWeightedGraph encNat) := by
  have hgraph : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ (⟨p.1, []⟩ : Graph))
      (encPair (encList encNat) encNat) encGraph :=
    encGraph_mk_polyTime
      (ComputableInPolyTime.fst (encList encNat) encNat)
      (ComputableInPolyTime.const [])
  have hdist : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ Graph.distinctVertices ⟨p.1, []⟩)
      (encPair (encList encNat) encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hgraph
  have hlenB : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ (Graph.distinctVertices ⟨p.1, []⟩).length)
      (encPair (encList encNat) encNat) encNat :=
    ComputableInPolyTime.length_list_binary' hdist
  have hsq : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        (Graph.distinctVertices ⟨p.1, []⟩).length * (Graph.distinctVertices ⟨p.1, []⟩).length)
      (encPair (encList encNat) encNat) encNat :=
    ComputableInPolyTime.binary_mul.comp (hlenB.pair hlenB)
  have hlt : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        decide ((Graph.distinctVertices ⟨p.1, []⟩).length *
          (Graph.distinctVertices ⟨p.1, []⟩).length < p.2))
      (encPair (encList encNat) encNat) encBool :=
    ComputableInPolyTime.binary_lt' hsq (ComputableInPolyTime.snd (encList encNat) encNat)
  have hcond : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        !(decide ((Graph.distinctVertices ⟨p.1, []⟩).length *
          (Graph.distinctVertices ⟨p.1, []⟩).length < p.2)))
      (encPair (encList encNat) encNat) encBool :=
    ComputableInPolyTime.bool_not.comp hlt
  have hyes : ComputableInPolyTime
      (fun _ : List ℕ × ℕ ↦ ((⟨⟨[0], []⟩, [(0, 1)]⟩ : WeightedGraph), (1 : ℕ)))
      (encPair (encList encNat) encNat) (encPair encWeightedGraph encNat) :=
    ComputableInPolyTime.const _
  have hno : ComputableInPolyTime
      (fun _ : List ℕ × ℕ ↦ ((⟨⟨[], []⟩, []⟩ : WeightedGraph), (1 : ℕ)))
      (encPair (encList encNat) encNat) (encPair encWeightedGraph encNat) :=
    ComputableInPolyTime.const _
  exact ComputableInPolyTime.ite' (encC := encBool) hcond hyes hno

/-- **Refutation 3 of Theorem 1** (`thm:gen_selfreduc`, `main.tex:187–188, 200–202`): under
standard Karp polynomial-time reducibility (`Cslib.Complexity.PolyTimeReducible`),
`QuadraticSubsetDecision ≤_P MWISPDecision` and `mwispProblem` is polynomial-time
self-reducible, yet `quadraticSubsetProblem` is **not** structurally self-reducible. -/
theorem thm_gen_selfreduc_refuted_polyTimeReducible :
    PolyTimeReducible (encPair (encList encNat) encNat) (encPair encWeightedGraph encNat)
      QuadraticSubsetDecision MWISPDecision ∧
    IsPolyTimeSelfReducible mwispProblem encWeightedGraph encNat ∧
    ¬ IsStructurallySelfReducible quadraticSubsetProblem := by
  refine ⟨?_, mwisp_isPolyTimeSelfReducible, quadraticSubsetProblem_not_structurallySelfReducible⟩
  rw [polyTimeReducible_iff_manyOneReducibleBy]
  refine ⟨quadToMWISP, computableInPolyTime_quadToMWISP, ?_⟩
  · -- Correctness of the reduction
    intro ⟨L, k⟩
    have hcard : (Graph.distinctVertices ⟨L, []⟩).length = L.toFinset.card :=
      Graph.length_distinctVertices ⟨L, []⟩
    have hlhs : (L, k) ∈ QuadraticSubsetDecision ↔
        ¬ ((Graph.distinctVertices ⟨L, []⟩).length *
          (Graph.distinctVertices ⟨L, []⟩).length < k) := by
      rw [hcard]
      constructor
      · rintro ⟨H, hH, hk⟩
        have hsub : H ⊆ L.toFinset := fun u hu ↦ List.mem_toFinset.mpr (hH u hu)
        have hle : H.card ≤ L.toFinset.card := Finset.card_le_card hsub
        change k ≤ H.card ^ 2 at hk
        rw [sq] at hk
        have hmul := Nat.mul_le_mul hle hle
        omega
      · intro hk
        refine ⟨L.toFinset, fun u hu ↦ List.mem_toFinset.mp hu, ?_⟩
        change k ≤ L.toFinset.card ^ 2
        rw [sq]
        omega
    rw [hlhs]
    unfold quadToMWISP
    dsimp only
    by_cases h : (Graph.distinctVertices ⟨L, []⟩).length *
        (Graph.distinctVertices ⟨L, []⟩).length < k
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_true_eq_false,
        false_iff]
      rintro ⟨H, ⟨hH, _⟩, hk⟩
      have hempty : H = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false]
        intro hu
        exact List.not_mem_nil (hH u hu)
      subst hempty
      simp [mwispProblem] at hk
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte, not_false_eq_true, true_iff]
      refine ⟨{0}, ⟨by decide, ?_⟩, by decide⟩
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy

end Papers.arxiv_1603_02457
