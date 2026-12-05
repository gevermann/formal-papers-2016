module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1604_03063.ChromaticPolynomial
public import Papers.arxiv_1604_03063.ChromaticSymmetric

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Max

/-!
# Ambigraphs: Chromatic Symmetric Functions, Broken Circuits, and Chromatic Polynomials

This module formalizes Section 5 (*Ambigraphs*) of Darij Grinberg, *Generalized Whitney formulas
for broken circuits in ambigraphs and matroids* (`arXiv:1604.03063v3`), under standard Lean axioms.

An ambigraph $G = (V, E, \varphi)$ assigns to each edgery $e \in E$ a set $\varphi(e)$ of
$2$-element vertex subsets (encoded canonically as subsets of `offDiagSym2 V`), unifying loopless
multigraphs and hypergraphs. We establish proper colorings, the chromatic symmetric function
$X_G$ (in both `MvPowerSeries ℕ+ k` and `TauCeti.SymmetricFunction k`), edgery unions, cycles,
circuits, singleton-maximum broken circuits, the monochromatic-edgery set $\mathrm{EQS}(G, f)$,
alternating-sum cancellation (`lem_cancel` and `lem_ambiNBCm_moeb`), generalized Whitney formulas
for $X_G$, and the existence, uniqueness, and generalized Whitney formulas for the ambigraph
chromatic polynomial $\chi_G$.

## Main declarations

- `Papers.arxiv_1604_03063.Ambigraph`, `Papers.arxiv_1604_03063.Ambigraph.IsSingleton`,
  `Papers.arxiv_1604_03063.Ambigraph.ofSimpleGraph`, `Papers.arxiv_1604_03063.Ambigraph.delete`:
  ambigraphs, singleton edgeries, embedding of simple graphs, and edgery deletion.
- `Papers.arxiv_1604_03063.IsDichromatic`, `Papers.arxiv_1604_03063.Ambigraph.IsProperColoring`,
  `Papers.arxiv_1604_03063.ambiChromSym`, `Papers.arxiv_1604_03063.ambiChromSymFunc`:
  proper colorings and chromatic symmetric functions of ambigraphs.
- `Papers.arxiv_1604_03063.Ambigraph.unionEdges`, `Papers.arxiv_1604_03063.Ambigraph.unionGraph`,
  `Papers.arxiv_1604_03063.Ambigraph.IsCycle`, `Papers.arxiv_1604_03063.Ambigraph.IsCircuit`,
  `Papers.arxiv_1604_03063.Ambigraph.IsBrokenCircuit`: edgery unions, cycles, circuits, and broken
  circuits of ambigraphs.
- `Papers.arxiv_1604_03063.lem_cancel`, `Papers.arxiv_1604_03063.Ambigraph.eqsSet`,
  `Papers.arxiv_1604_03063.lem_ambiEqs_proper`, `Papers.arxiv_1604_03063.lem_ambiEqs_union`,
  `Papers.arxiv_1604_03063.lem_ambiEqs_circuit`, `Papers.arxiv_1604_03063.lem_ambiEqs_no_bc`,
  `Papers.arxiv_1604_03063.lem_ambiNBCm_moeb`: basic alternating-sum cancellation and the
  monochromatic-edgery lemmas.
- `Papers.arxiv_1604_03063.thm_ambichromsym_empty`,
  `Papers.arxiv_1604_03063.thm_ambichromsym_varis`,
  `Papers.arxiv_1604_03063.cor_ambichromsym_K_free`,
  `Papers.arxiv_1604_03063.cor_ambichromsym_NBC`: generalized Whitney formulas for $X_G$ (and their
  `TauCeti.SymmetricFunction` avatars).
- `Papers.arxiv_1604_03063.thm_ambichrompol_exist`, `Papers.arxiv_1604_03063.ambiChromPoly`,
  `Papers.arxiv_1604_03063.thm_ambichrompol_empty`,
  `Papers.arxiv_1604_03063.thm_ambichrompol_varis`,
  `Papers.arxiv_1604_03063.cor_ambichrompol_K_free`,
  `Papers.arxiv_1604_03063.cor_ambichrompol_NBC`: existence, uniqueness, and generalized Whitney
  formulas for the ambigraph chromatic polynomial $\chi_G$.

## Source correspondence

In `chromatic.tex` (Section 5):

- Definition 5.1 (`def.ambigraph`, `chromatic.tex:6345–6364`): `Ambigraph`, `Ambigraph.IsSingleton`.
- Definition 5.3 (`chromatic.tex:6413–6429`): `IsDichromatic`, `Ambigraph.IsProperColoring`.
- Remark 5.6 (`rmk.ambigraph.Gamb`, `chromatic.tex:6489–6496`): `Ambigraph.ofSimpleGraph`.
- Remark 5.7 (`rmk.ambigraph.l00p`, `chromatic.tex:6498–6504`):
  `Ambigraph.not_isProperColoring_of_edges_eq_empty`, `ambiChromSym_eq_zero_of_edges_eq_empty`.
- Definition 5.8 (`def.ambichromsym`, `chromatic.tex:6511–6528`): `ambiChromSym`,
  `ambiChromSymFunc`.
- Definition 5.11 (`def.ambigraph.union`, `chromatic.tex:6577–6582`): `Ambigraph.unionEdges`,
  `Ambigraph.unionGraph`.
- Theorem 5.13 (`thm.ambichromsym.empty`, `chromatic.tex:6605–6616`): `thm_ambichromsym_empty`,
  `thm_ambichromsym_empty_symmetricFunction`.
- Definition 5.14 (`def.ambigraph.cycle`, `chromatic.tex:6622–6650`): `Ambigraph.IsCycle`,
  `Ambigraph.IsCircuit`, `Ambigraph.IsCycle.two_le_length`.
- Definition 5.16 (`def.ambigraph.BC`, `chromatic.tex:6679–6692`): `Ambigraph.IsBrokenCircuit`.
- Theorem 5.18 (`thm.ambichromsym.varis`, `chromatic.tex:6759–6774`): `thm_ambichromsym_varis`,
  `thm_ambichromsym_varis_mul`, `thm_ambichromsym_varis_symmetricFunction`.
- Corollary 5.19 (`cor.ambichromsym.K-free`, `chromatic.tex:6782–6793`): `cor_ambichromsym_K_free`,
  `cor_ambichromsym_K_free_symmetricFunction`.
- Corollary 5.20 (`cor.ambichromsym.NBC`, `chromatic.tex:6795–6805`): `cor_ambichromsym_NBC`,
  `cor_ambichromsym_NBC_symmetricFunction`.
- Lemma 5.21 (`lem.cancel`, `chromatic.tex:6817–6820`): `lem_cancel`, `lem_cancel_mem_powerset`.
- Definition 5.22 (`def.ambiEQS`, `chromatic.tex:6827–6836`): `Ambigraph.eqsSet`.
- Lemma 5.25 (`lem.ambiEqs.proper`, `chromatic.tex:7002–7007`): `lem_ambiEqs_proper`.
- Lemma 5.26 (`lem.ambiEqs.union`, `chromatic.tex:7192–7200`): `lem_ambiEqs_union`.
- Lemma 5.27 (`lem.ambiEqs.circuit`, `chromatic.tex:7268–7274`): `lem_ambiEqs_circuit`.
- Lemma 5.28 (`lem.ambiEqs.no-bc`, `chromatic.tex:7570–7578`): `lem_ambiEqs_no_bc`.
- Lemma 5.29 (`lem.ambiNBCm.moeb`, `chromatic.tex:7618–7633`): `lem_ambiNBCm_moeb`.
- Theorem 5.30 (`thm.ambichrompol.exist`, `chromatic.tex:8590–8599`): `thm_ambichrompol_exist`.
- Definition 5.31 (`def.ambichrompol`, `chromatic.tex:8601–8609`): `ambiChromPoly`.
- Theorem 5.32 (`thm.ambichrompol.empty`, `chromatic.tex:8611–8622`): `thm_ambichrompol_empty`.
- Theorem 5.33 (`thm.ambichrompol.varis`, `chromatic.tex:8624–8642`): `thm_ambichrompol_varis`,
  `thm_ambichrompol_varis_int`.
- Corollary 5.34 (`cor.ambichrompol.K-free`, `chromatic.tex:8644–8655`): `cor_ambichrompol_K_free`.
- Corollary 5.35 (`cor.ambichrompol.NBC`, `chromatic.tex:8657–8668`): `cor_ambichrompol_NBC`.
-/

public section

open Set Polynomial

namespace Papers.arxiv_1604_03063

/-! ### 1. Ambigraphs, Singleton Edgeries, Colorings, and Unions -/

/-- An ambigraph `(V, E, φ)` with vertex type `V`, edgery type `E`, and map
`edges : E → Set (Sym2 V)` sending each edgery to a set of `2`-element vertex subsets
(`offDiagSym2 V`). -/
@[ext]
structure Ambigraph (V E : Type*) where
  /-- The set of `2`-element edges belonging to each edgery `e : E`. -/
  edges : E → Set (Sym2 V)
  /-- Every edge of every edgery is a non-diagonal unordered pair (`2`-element vertex subset). -/
  edges_subset_offDiag : ∀ e : E, edges e ⊆ offDiagSym2 V

namespace Ambigraph

/-- An edgery `e : E` of an ambigraph `G` is *singleton* if `G.edges e` has cardinality `1`. -/
def IsSingleton {V E : Type*} (G : Ambigraph V E) (e : E) : Prop :=
  (G.edges e).ncard = 1

/-- Unfolding lemma for `Ambigraph.IsSingleton`. -/
theorem isSingleton_def {V E : Type*} (G : Ambigraph V E) (e : E) :
    G.IsSingleton e = ((G.edges e).ncard = 1) := by
  rfl

/-- An edgery `e` is singleton if and only if `G.edges e = {p}` for some unordered pair `p`. -/
theorem isSingleton_iff_exists_singleton {V E : Type*} {G : Ambigraph V E} {e : E} :
    G.IsSingleton e ↔ ∃ p : Sym2 V, G.edges e = {p} :=
  Set.ncard_eq_one

/-- View any simple graph `G : SimpleGraph V` as an ambigraph `G.amb` whose edgery type is
`G.edgeSet` and each edgery `e` has singleton edge set `{e.1}` (Remark 5.6). -/
def ofSimpleGraph {V : Type*} (G : SimpleGraph V) : Ambigraph V G.edgeSet where
  edges e := {(e : Sym2 V)}
  edges_subset_offDiag e := Set.singleton_subset_iff.mpr
    (mem_offDiagSym2_iff.mpr (G.not_isDiag_of_mem_edgeSet e.2))

@[simp]
theorem ofSimpleGraph_edges {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (ofSimpleGraph G).edges e = {(e : Sym2 V)} := by
  rfl

/-- Every edgery of `Ambigraph.ofSimpleGraph G` is singleton. -/
theorem ofSimpleGraph_isSingleton {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (ofSimpleGraph G).IsSingleton e := by
  simp [IsSingleton]

/-- Deleting a subset `F : Set E` of edgeries from an ambigraph `G` restricts `G.edges` to
`{ e : E // e ∉ F }` (used in Section 7, Theorem 7.2). -/
def delete {V E : Type*} (G : Ambigraph V E) (F : Set E) : Ambigraph V { e : E // e ∉ F } where
  edges e := G.edges e.1
  edges_subset_offDiag e := G.edges_subset_offDiag e.1

@[simp]
theorem delete_edges {V E : Type*} (G : Ambigraph V E) (F : Set E) (e : { e : E // e ∉ F }) :
    (G.delete F).edges e = G.edges e.1 := by
  rfl

/-- The union of all edges across a subset `F : Set E` of edgeries (Definition 5.11). -/
def unionEdges {V E : Type*} (G : Ambigraph V E) (F : Set E) : Set (Sym2 V) :=
  ⋃ e ∈ F, G.edges e

/-- Unfolding lemma for `Ambigraph.unionEdges`. -/
theorem unionEdges_def {V E : Type*} (G : Ambigraph V E) (F : Set E) :
    G.unionEdges F = ⋃ e ∈ F, G.edges e := by
  rfl

@[simp]
theorem mem_unionEdges_iff {V E : Type*} {G : Ambigraph V E} {F : Set E} {p : Sym2 V} :
    p ∈ G.unionEdges F ↔ ∃ e ∈ F, p ∈ G.edges e := by
  simp [unionEdges]

/-- Every edge in `G.unionEdges F` is non-diagonal (`offDiagSym2 V`). -/
theorem unionEdges_subset_offDiag {V E : Type*} (G : Ambigraph V E) (F : Set E) :
    G.unionEdges F ⊆ offDiagSym2 V := by
  intro p hp
  obtain ⟨e, _, hpe⟩ := mem_unionEdges_iff.mp hp
  exact G.edges_subset_offDiag e hpe

/-- The simple graph `(V, union F)` obtained by taking the union of edgeries in `F`. -/
def unionGraph {V E : Type*} (G : Ambigraph V E) (F : Set E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.unionEdges F)

/-- Unfolding lemma for `Ambigraph.unionGraph`. -/
theorem unionGraph_def {V E : Type*} (G : Ambigraph V E) (F : Set E) :
    G.unionGraph F = SimpleGraph.fromEdgeSet (G.unionEdges F) := by
  rfl

/-- The edge set of `G.unionGraph F` equals `G.unionEdges F`. -/
@[simp]
theorem edgeSet_unionGraph {V E : Type*} (G : Ambigraph V E) (F : Set E) :
    (G.unionGraph F).edgeSet = G.unionEdges F :=
  edgeSet_fromEdgeSet_of_subset_offDiagSym2 (G.unionEdges_subset_offDiag F)

end Ambigraph

/-- A `2`-element vertex pair `p : Sym2 V` is *`f`-dichromatic* if `p = s(s, t)` with `f s ≠ f t`
(Definition 5.3 (b)). -/
def IsDichromatic {V X : Type*} (f : V → X) (p : Sym2 V) : Prop :=
  ∃ s t : V, p = s(s, t) ∧ f s ≠ f t

/-- Unfolding lemma for `IsDichromatic`. -/
theorem isDichromatic_def {V X : Type*} (f : V → X) (p : Sym2 V) :
    IsDichromatic f p = ∃ s t : V, p = s(s, t) ∧ f s ≠ f t := by
  rfl

/-- On a non-diagonal pair `p ∈ offDiagSym2 V`, `f`-dichromaticity is equivalent to `p ∉ eqs f`. -/
theorem isDichromatic_iff_notMem_eqs {V X : Type*} {f : V → X} {p : Sym2 V}
    (hp : p ∈ offDiagSym2 V) : IsDichromatic f p ↔ p ∉ eqs f := by
  induction p using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := s_mem_offDiagSym2_iff.mp hp
    rw [s_mem_eqs_iff]
    constructor
    · rintro ⟨s, t, hst, hne⟩ ⟨_, hfeq⟩
      rcases Sym2.eq_iff.mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne hfeq
      · exact hne hfeq.symm
    · intro hnot
      exact ⟨u, v, rfl, fun hfeq ↦ hnot ⟨huv, hfeq⟩⟩

namespace Ambigraph

/-- An `X`-coloring `f : V → X` of an ambigraph `G` is *proper* if every edgery `e : E` has at
least one `f`-dichromatic edge (Definition 5.3 (c)). -/
def IsProperColoring {V E X : Type*} (G : Ambigraph V E) (f : V → X) : Prop :=
  ∀ e : E, ∃ s t : V, s(s, t) ∈ G.edges e ∧ f s ≠ f t

/-- Unfolding lemma for `Ambigraph.IsProperColoring`. -/
theorem isProperColoring_def {V E X : Type*} (G : Ambigraph V E) (f : V → X) :
    G.IsProperColoring f = ∀ e : E, ∃ s t : V, s(s, t) ∈ G.edges e ∧ f s ≠ f t := by
  rfl

/-- Characterization of proper colorings of an ambigraph in terms of `IsDichromatic`. -/
theorem isProperColoring_iff_exists_isDichromatic {V E X : Type*} {G : Ambigraph V E}
    {f : V → X} :
    G.IsProperColoring f ↔ ∀ e : E, ∃ p ∈ G.edges e, IsDichromatic f p := by
  constructor
  · intro h e
    obtain ⟨s, t, hmem, hne⟩ := h e
    exact ⟨s(s, t), hmem, s, t, rfl, hne⟩
  · intro h e
    obtain ⟨p, hp, s, t, rfl, hne⟩ := h e
    exact ⟨s, t, hp, hne⟩

/-- Proper colorings of `Ambigraph.ofSimpleGraph G` coincide with proper colorings of `G`
(Remark 5.6). -/
theorem ofSimpleGraph_isProperColoring_iff {V X : Type*} {G : SimpleGraph V} {f : V → X} :
    (ofSimpleGraph G).IsProperColoring f ↔ Papers.arxiv_1604_03063.IsProperColoring G f := by
  rw [isProperColoring_def, isProperColoring_iff_forall_mem_edgeSet]
  constructor
  · intro h s t hst
    obtain ⟨u, v, huv, hne⟩ := h ⟨s(s, t), hst⟩
    simp only [ofSimpleGraph_edges, mem_singleton_iff] at huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  · intro h ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ s t => exact ⟨s, t, by simp, h hp⟩

/-- If an ambigraph has an empty edgery, it admits no proper coloring (Remark 5.7). -/
theorem not_isProperColoring_of_edges_eq_empty {V E X : Type*} {G : Ambigraph V E} {e : E}
    (he : G.edges e = ∅) (f : V → X) : ¬ G.IsProperColoring f := by
  intro hprop
  obtain ⟨s, t, hmem, _⟩ := hprop e
  rw [he] at hmem
  exact hmem

/-- The set `EQS(G, f) = { e : E | G.edges e ⊆ eqs f }` of edgeries monochromatic under `f`
(Definition 5.22). -/
def eqsSet {V E X : Type*} (G : Ambigraph V E) (f : V → X) : Set E :=
  { e : E | G.edges e ⊆ eqs f }

/-- Unfolding lemma for `Ambigraph.eqsSet`. -/
theorem eqsSet_def {V E X : Type*} (G : Ambigraph V E) (f : V → X) :
    G.eqsSet f = { e : E | G.edges e ⊆ eqs f } := by
  rfl

@[simp, grind =]
theorem mem_eqsSet_iff {V E X : Type*} {G : Ambigraph V E} {f : V → X} {e : E} :
    e ∈ G.eqsSet f ↔ G.edges e ⊆ eqs f := by
  rfl

/-! ### 2. Cycles, Circuits, and Broken Circuits of an Ambigraph -/

/-- A cycle `(v₁, e₁, v₂, e₂, ..., vₘ, eₘ, vₘ₊₁)` of an ambigraph `G` (Definition 5.14):
`m ≥ 1`, `vs.length = es.length + 1`, `vₘ₊₁ = v₁`, `v₁, ..., vₘ` pairwise distinct, `e₁, ..., eₘ`
pairwise distinct, and `{vᵢ, vᵢ₊₁} ∈ G.edges eᵢ` for all `i < m`. -/
def IsCycle {V E : Type*} (G : Ambigraph V E) (vs : List V) (es : List E) : Prop :=
  1 ≤ es.length ∧ vs.length = es.length + 1 ∧
    vs.head? = vs.getLast? ∧ vs.dropLast.Nodup ∧ es.Nodup ∧
    ∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
      s(vs[i]'h1, vs[i + 1]'h2) ∈ G.edges es[i]

/-- Unfolding lemma for `Ambigraph.IsCycle`. -/
theorem isCycle_def {V E : Type*} (G : Ambigraph V E) (vs : List V) (es : List E) :
    G.IsCycle vs es =
      (1 ≤ es.length ∧ vs.length = es.length + 1 ∧
        vs.head? = vs.getLast? ∧ vs.dropLast.Nodup ∧ es.Nodup ∧
        ∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
          s(vs[i]'h1, vs[i + 1]'h2) ∈ G.edges es[i]) := by
  rfl

/-- Every cycle of an ambigraph has length `m ≥ 2` (since edges are `2`-element subsets). -/
theorem IsCycle.two_le_length {V E : Type*} {G : Ambigraph V E} {vs : List V} {es : List E}
    (h : G.IsCycle vs es) : 2 ≤ es.length := by
  obtain ⟨h1, hlen, hhl, _, _, hadj⟩ := h
  by_contra hlt
  have heq1 : es.length = 1 := by omega
  have hvs2 : vs.length = 2 := by omega
  have hmem := hadj 0 (by omega) (by omega) (by omega)
  have hne : vs[0]'(by omega) ≠ vs[1]'(by omega) :=
    s_mem_offDiagSym2_iff.mp (G.edges_subset_offDiag (es[0]'(by omega)) hmem)
  have hhead : vs.head? = some (vs[0]'(by omega)) := by
    cases vs with
    | nil => simp at hvs2
    | cons x xs => rfl
  have hlast : vs.getLast? = some (vs[1]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast (by intro h0; simp [h0] at hvs2), List.getLast_eq_getElem]
    have hidx : vs.length - 1 = 1 := by omega
    simp only [hidx]
  rw [hhead, hlast, Option.some.injEq] at hhl
  exact hne hhl

/-- A *circuit* of an ambigraph `G` is the edgery set `{e₁, ..., eₘ}` of some cycle of `G`
(Definition 5.14). -/
def IsCircuit {V E : Type*} (G : Ambigraph V E) (C : Set E) : Prop :=
  ∃ (vs : List V) (es : List E), G.IsCycle vs es ∧ { e : E | e ∈ es } = C

/-- Unfolding lemma for `Ambigraph.IsCircuit`. -/
theorem isCircuit_def {V E : Type*} (G : Ambigraph V E) (C : Set E) :
    G.IsCircuit C = ∃ (vs : List V) (es : List E), G.IsCycle vs es ∧ { e : E | e ∈ es } = C := by
  rfl

/-- A *broken circuit* of an ambigraph `G` with respect to an edgery labeling `ℓ : E → X` into a
linear order is a set `C \ {e}` where `C` is a circuit of `G` and `e ∈ C` is the unique singleton
edgery in `C` maximizing `ℓ` (Definition 5.16). -/
def IsBrokenCircuit {V E X : Type*} [LinearOrder X] (G : Ambigraph V E) (ℓ : E → X)
    (K : Set E) : Prop :=
  ∃ C : Set E, G.IsCircuit C ∧ ∃ e : E, e ∈ C ∧ G.IsSingleton e ∧
    (∀ e' ∈ C, G.IsSingleton e' → ℓ e ≤ ℓ e' → e' = e) ∧
    K = C \ {e}

/-- Unfolding lemma for `Ambigraph.IsBrokenCircuit`. -/
theorem isBrokenCircuit_def {V E X : Type*} [LinearOrder X] (G : Ambigraph V E) (ℓ : E → X)
    (K : Set E) :
    G.IsBrokenCircuit ℓ K =
      (∃ C : Set E, G.IsCircuit C ∧ ∃ e : E, e ∈ C ∧ G.IsSingleton e ∧
        (∀ e' ∈ C, G.IsSingleton e' → ℓ e ≤ ℓ e' → e' = e) ∧
        K = C \ {e}) := by
  rfl

end Ambigraph

/-! ### 3. Cancellation and Monochromatic-Edgery Lemmas (Lemmas 5.21, 5.25–5.29) -/

/-- Basic alternating-sum cancellation identity (Lemma 5.21 of `arXiv:1604.03063v3`):
for any finite set `S`, `∑_{I ⊆ S} (-1)^|I| = [S = ∅]`. -/
theorem lem_cancel {α k : Type*} [CommRing k] {S : Set α} (hS : S.Finite) :
    (∑ᶠ I : { I : Set α // I ⊆ S }, (-1 : k) ^ (I : Set α).ncard) = (iverson (S = ∅) : k) := by
  have h := finsum_powerset_neg_one_pow_mul_prod_eq_iverson (k := k) hS
    (𝔉 := (∅ : Set (Set α))) (fun _ hK ↦ False.elim hK) (fun x ↦ False.elim x.2)
    (fun ⟨d, hd⟩ ↦ ⟨d, hd, fun _ hK ↦ False.elim hK⟩)
  refine Eq.trans ?_ h
  refine finsum_congr fun I ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set α)) // (K : Set α) ⊆ (I : Set α) } :=
    ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, mul_one]

/-- Powerset-membership form of Lemma 5.21 (`lem.cancel`). -/
theorem lem_cancel_mem_powerset {α k : Type*} [CommRing k] {S : Set α} (hS : S.Finite) :
    (∑ᶠ I ∈ 𝒫 S, (-1 : k) ^ I.ncard) = (iverson (S = ∅) : k) := by
  rw [← finsum_set_coe_eq_finsum_mem (𝒫 S) (f := fun I : Set α ↦ (-1 : k) ^ I.ncard)]
  exact lem_cancel hS

/-- Proper coloring characterization for ambigraphs (Lemma 5.25): `f` is a proper `X`-coloring of
`G` if and only if `G.eqsSet f = ∅`. -/
theorem lem_ambiEqs_proper {V E X : Type*} (G : Ambigraph V E) (f : V → X) :
    G.IsProperColoring f ↔ G.eqsSet f = ∅ := by
  rw [G.isProperColoring_iff_exists_isDichromatic, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun e ↦ ?_
  rw [Ambigraph.mem_eqsSet_iff, Set.not_subset]
  exact exists_congr fun p ↦ and_congr_right fun hp ↦
    isDichromatic_iff_notMem_eqs (G.edges_subset_offDiag e hp)

/-- Union characterization for `G.eqsSet f` (Lemma 5.26): `B ⊆ G.eqsSet f` if and only if
`G.unionEdges B ⊆ eqs f`. -/
theorem lem_ambiEqs_union {V E X : Type*} (G : Ambigraph V E) (f : V → X) (B : Set E) :
    B ⊆ G.eqsSet f ↔ G.unionEdges B ⊆ eqs f := by
  rw [Ambigraph.unionEdges_def, Set.iUnion₂_subset_iff]
  rfl

private theorem walk_color_eq_of_steps {V E X : Type*} {G : Ambigraph V E} {f : V → X}
    {vs : List V} {es : List E} (hlen : vs.length = es.length + 1)
    (hadj : ∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
      s(vs[i]'h1, vs[i + 1]'h2) ∈ G.edges es[i])
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ es.length)
    (hsteps : ∀ (i : ℕ) (hi : i < es.length), a ≤ i → i < b → es[i] ∈ G.eqsSet f) :
    f (vs[a]'(by omega)) = f (vs[b]'(by omega)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hak : a ≤ k := by omega
      have h1 : f (vs[a]'(by omega)) = f (vs[k]'(by omega)) :=
        ih hak (by omega) fun i hi hai hik ↦ hsteps i hi hai (by omega)
      have hmem_eqs : s(vs[k]'(by omega), vs[k + 1]'(by omega)) ∈ eqs f :=
        hsteps k (by omega) hak (by omega) (hadj k (by omega) (by omega) (by omega))
      exact h1.trans (s_mem_eqs_iff.mp hmem_eqs).2

/-- Monochromatic-closure lemma for circuits of an ambigraph (Lemma 5.27): if `C` is a circuit of
`G`, `e ∈ C` is a singleton edgery, and `C \ {e} ⊆ G.eqsSet f`, then `e ∈ G.eqsSet f`. -/
theorem lem_ambiEqs_circuit {V E X : Type*} {G : Ambigraph V E} {f : V → X} {C : Set E}
    (hC : G.IsCircuit C) {e : E} (heC : e ∈ C) (hsing : G.IsSingleton e)
    (hsub : C \ {e} ⊆ G.eqsSet f) : e ∈ G.eqsSet f := by
  obtain ⟨vs, es, hcyc, rfl⟩ := hC
  obtain ⟨h1, hlen, hhl, _, hnodup, hadj⟩ := hcyc
  have he_mem : e ∈ es := heC
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he_mem
  have hother : ∀ (i : ℕ) (hi : i < es.length), i ≠ k → es[i] ∈ G.eqsSet f := by
    intro i hi hik
    refine hsub ⟨List.getElem_mem hi, ?_⟩
    intro heq
    have : es[i] = es[k] := heq.trans hke.symm
    exact hik ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨k, hk⟩) this
      |> congrArg Fin.val)
  have hfk0 : f (vs[0]'(by omega)) = f (vs[k]'(by omega)) :=
    walk_color_eq_of_steps hlen hadj (Nat.zero_le k) (by omega) fun i hi _ hik ↦
      hother i hi (by omega)
  have hfk1 : f (vs[k + 1]'(by omega)) = f (vs[es.length]'(by omega)) :=
    walk_color_eq_of_steps hlen hadj (by omega) le_rfl fun i hi hki _ ↦
      hother i hi (by omega)
  have hhead : vs.head? = some (vs[0]'(by omega)) := by
    cases vs with
    | nil => simp at hlen
    | cons x xs => rfl
  have hlast : vs.getLast? = some (vs[es.length]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast (by intro h0; simp [h0] at hlen), List.getLast_eq_getElem]
    have hidx : vs.length - 1 = es.length := by omega
    simp only [hidx]
  rw [hhead, hlast, Option.some.injEq] at hhl
  have hf_eq : f (vs[k]'(by omega)) = f (vs[k + 1]'(by omega)) := by
    rw [← hfk0, hfk1, hhl]
  have hedge_mem : s(vs[k]'(by omega), vs[k + 1]'(by omega)) ∈ G.edges e := by
    rw [← hke]
    exact hadj k hk (by omega) (by omega)
  have hne_v : vs[k]'(by omega) ≠ vs[k + 1]'(by omega) :=
    s_mem_offDiagSym2_iff.mp (G.edges_subset_offDiag e hedge_mem)
  have hedge_eqs : s(vs[k]'(by omega), vs[k + 1]'(by omega)) ∈ eqs f :=
    s_mem_eqs_iff.mpr ⟨hne_v, hf_eq⟩
  obtain ⟨p, hp⟩ := Ambigraph.isSingleton_iff_exists_singleton.mp hsing
  rw [Ambigraph.mem_eqsSet_iff, hp]
  rw [hp, Set.mem_singleton_iff] at hedge_mem
  rw [← hedge_mem]
  exact Set.singleton_subset_iff.mpr hedge_eqs

/-- If `G.eqsSet f` contains no singleton edgery, then no broken circuit of `G` is contained in
`G.eqsSet f` (Lemma 5.28). -/
theorem lem_ambiEqs_no_bc {V E X Y : Type*} [LinearOrder X] {G : Ambigraph V E} (ℓ : E → X)
    {f : V → Y} (hno : ∀ e ∈ G.eqsSet f, ¬ G.IsSingleton e) {K : Set E}
    (hK : G.IsBrokenCircuit ℓ K) : ¬ K ⊆ G.eqsSet f := by
  intro hsub
  obtain ⟨C, hC, e, heC, hsing, _, rfl⟩ := hK
  exact hno e (lem_ambiEqs_circuit hC heC hsing hsub) hsing

/-- Weighted broken-circuit alternating-sum cancellation for ambigraphs (Lemma 5.29):
for any finite ambigraph `G`, edgery labeling `ℓ : E → X`, set `𝔉` of broken circuits of `G`,
weights `a : 𝔉 → k`, and vertex coloring `f : V → Y`,
$$\sum_{B \subseteq \mathrm{EQS}(G, f)} (-1)^{|B|} \prod_{K \in \mathfrak{K},\, K \subseteq B} a_K
  = [\mathrm{EQS}(G, f) = \varnothing].$$ -/
theorem lem_ambiNBCm_moeb {V E X Y k : Type*} [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) (f : V → Y) :
    (∑ᶠ B : { B : Set E // B ⊆ G.eqsSet f },
      (-1 : k) ^ (B : Set E).ncard *
        ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ (B : Set E) }, a K.1) =
      (iverson (G.eqsSet f = ∅) : k) := by
  classical
  by_cases hsing : ∃ e ∈ G.eqsSet f, G.IsSingleton e
  · -- Case 2: `G.eqsSet f` contains at least one singleton edgery.
    let S : Set E := G.eqsSet f
    let Ssing : Set E := { e ∈ S | G.IsSingleton e }
    have hSfin : S.Finite := Set.toFinite S
    have hSsing_fin : Ssing.Finite := Set.toFinite Ssing
    obtain ⟨e₀, he₀S, he₀sing⟩ := hsing
    have hSsing_ne : hSsing_fin.toFinset.Nonempty :=
      ⟨e₀, hSsing_fin.mem_toFinset.mpr ⟨he₀S, he₀sing⟩⟩
    obtain ⟨d, hd_mem, hd_max⟩ := Finset.exists_max_image hSsing_fin.toFinset ℓ hSsing_ne
    have ⟨hdS, hdsing⟩ : d ∈ S ∧ G.IsSingleton d := hSsing_fin.mem_toFinset.mp hd_mem
    have hSne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨d, hdS⟩
    have hcoe :
        (∑ᶠ B : { B : Set E // B ⊆ G.eqsSet f },
          (-1 : k) ^ (B : Set E).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ (B : Set E) }, a K.1) =
        ∑ᶠ B ∈ 𝒫 S,
          (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ B }, a K.1 :=
      finsum_set_coe_eq_finsum_mem (𝒫 S)
        (f := fun B : Set E ↦ (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ B }, a K.1)
    rw [hcoe, finsum_mem_powerset_sdiff_elem hSfin hdS, iverson_of_false hSne, Int.cast_zero]
    have hcancel : ∀ K ∈ 𝔉, ∀ B ⊆ S \ {d}, K ⊆ insert d B → K ⊆ B := by
      intro K hK B hB hKB
      by_contra hnot
      have hdK : d ∈ K := by
        by_contra hd_not
        apply hnot
        intro x hx
        rcases hKB hx with rfl | hxB
        · exact absurd hx hd_not
        · exact hxB
      obtain ⟨C, hC, e, heC, hesing, he_max, rfl⟩ := h𝔉 K hK
      have hdC : d ∈ C := hdK.1
      have hd_ne_e : d ≠ e := hdK.2
      have hC_sdiff : C \ {e} ⊆ G.eqsSet f :=
        hKB.trans (Set.insert_subset hdS (hB.trans sdiff_subset))
      have heS : e ∈ S := lem_ambiEqs_circuit hC heC hesing hC_sdiff
      have hle : ℓ e ≤ ℓ d := hd_max e (hSsing_fin.mem_toFinset.mpr ⟨heS, hesing⟩)
      exact hd_ne_e (he_max d hdC hdsing hle)
    have hcongr :
        (∑ᶠ B ∈ 𝒫 (S \ {d}),
          (-1 : k) ^ (insert d B).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ insert d B }, a K.1) =
        ∑ᶠ B ∈ 𝒫 (S \ {d}),
          -((-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ B }, a K.1) := by
      refine finsum_mem_congr rfl fun B hB ↦ ?_
      have hBsub : B ⊆ S \ {d} := hB
      have hdB : d ∉ B := fun h ↦ (hBsub h).2 rfl
      have hBfin : B.Finite := hSfin.subset (hBsub.trans sdiff_subset)
      rw [Set.ncard_insert_of_notMem hdB hBfin, pow_succ, mul_neg_one, neg_mul]
      congr 2
      let eSub : { K : 𝔉 // (K : Set E) ⊆ insert d B } ≃ { K : 𝔉 // (K : Set E) ⊆ B } :=
        Equiv.subtypeEquivRight fun K ↦
          ⟨hcancel K.1 K.2 B hBsub, fun hKB ↦ hKB.trans (Set.subset_insert d B)⟩
      exact (finprod_comp_equiv eSub.symm
        (f := fun K : { K : 𝔉 // (K : Set E) ⊆ insert d B } ↦ a K.1)).symm
    rw [hcongr]
    have hpow_fin : (𝒫 (S \ {d})).Finite := (hSfin.subset sdiff_subset).powerset
    rw [finsum_mem_eq_finite_toFinset_sum _ hpow_fin,
      finsum_mem_eq_finite_toFinset_sum _ hpow_fin, Finset.sum_neg_distrib, add_neg_cancel]
  · -- Case 1: `G.eqsSet f` contains no singleton edgery.
    push Not at hsing
    have hprod1 : ∀ B : { B : Set E // B ⊆ G.eqsSet f },
        (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ (B : Set E) }, a K.1) = 1 := by
      intro B
      have hempty : IsEmpty { K : 𝔉 // (K : Set E) ⊆ (B : Set E) } :=
        ⟨fun ⟨⟨K, hK⟩, hKB⟩ ↦ lem_ambiEqs_no_bc ℓ hsing (h𝔉 K hK) (hKB.trans B.2)⟩
      exact finprod_of_isEmpty _
    have hrew :
        (∑ᶠ B : { B : Set E // B ⊆ G.eqsSet f },
          (-1 : k) ^ (B : Set E).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ (B : Set E) }, a K.1) =
        ∑ᶠ B : { B : Set E // B ⊆ G.eqsSet f }, (-1 : k) ^ (B : Set E).ncard :=
      finsum_congr fun B ↦ by rw [hprod1 B, mul_one]
    rw [hrew]
    exact lem_cancel (Set.toFinite _)

/-! ### 4. Chromatic Symmetric Function of an Ambigraph (Theorems 5.13, 5.18; Cor. 5.19–5.20) -/

/-- The chromatic symmetric function `X_G ∈ MvPowerSeries ℕ+ k` of a finite ambigraph `G`
(Definition 5.8). -/
noncomputable def ambiChromSym (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    (G : Ambigraph V E) : MvPowerSeries ℕ+ k :=
  formalSum (fun f : { f : V → ℕ+ // G.IsProperColoring f } ↦ coloringMonomial k f.1)

/-- Unfolding lemma for `ambiChromSym`. -/
theorem ambiChromSym_def (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    (G : Ambigraph V E) :
    ambiChromSym k G =
      formalSum (fun f : { f : V → ℕ+ // G.IsProperColoring f } ↦ coloringMonomial k f.1) := by
  rfl

/-- If an ambigraph has an empty edgery, its chromatic symmetric function vanishes (Remark 5.10). -/
theorem ambiChromSym_eq_zero_of_edges_eq_empty (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    {G : Ambigraph V E} {e : E} (he : G.edges e = ∅) : ambiChromSym k G = 0 := by
  have hempty : IsEmpty { f : V → ℕ+ // G.IsProperColoring f } :=
    ⟨fun f ↦ G.not_isProperColoring_of_edges_eq_empty he f.1 f.2⟩
  rw [ambiChromSym_def]
  ext m
  rw [coeff_formalSum, map_zero]
  exact finsum_of_isEmpty _

/-- Generalized weighted broken-circuit formula for the chromatic symmetric function of a finite
ambigraph (Theorem 5.18 of `arXiv:1604.03063v3`). -/
theorem thm_ambichromsym_varis {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    ambiChromSym k G =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) •
            powerSumSeq k (compPartition (G.unionGraph F))) := by
  classical
  let w : Set E → k := fun F ↦
    (-1 : k) ^ F.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1
  have hstep1 : ∀ f : V → ℕ+,
      (if G.IsProperColoring f then coloringMonomial k f else 0) =
        ∑ᶠ F : Set E, if F ⊆ G.eqsSet f then w F • coloringMonomial k f else 0 := by
    intro f
    have hprop : (if G.IsProperColoring f then coloringMonomial k f else 0) =
        ((iverson (G.eqsSet f = ∅) : ℤ) : k) • coloringMonomial k f := by
      rw [lem_ambiEqs_proper, intCast_iverson]
      split_ifs <;> simp
    rw [hprop, ← lem_ambiNBCm_moeb G ℓ h𝔉 a f]
    have hreidx :
        (∑ᶠ B : { B : Set E // B ⊆ G.eqsSet f },
          (-1 : k) ^ (B : Set E).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ (B : Set E) }, a K.1) =
          ∑ᶠ F : Set E, if F ⊆ G.eqsSet f then w F else 0 := by
      rw [finsum_subtype_eq_finsum_cond (p := fun F : Set E ↦ F ⊆ G.eqsSet f) (f := w)]
      exact finsum_congr fun F ↦ finsum_eq_if
    rw [hreidx]
    let _ : Fintype (Set E) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_smul]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    split_ifs <;> simp
  have hcf : ∀ F : Set E,
      IsCoeffFinite
        (fun f : V → ℕ+ ↦ if F ⊆ G.eqsSet f then w F • coloringMonomial k f else 0) := by
    intro F
    refine isCoeffFinite_subtype_ite (fun f : V → ℕ+ ↦ F ⊆ G.eqsSet f) ?_
    have hmul := isCoeffFinite_mul_left (isCoeffFinite_coloringMonomial k (V := V))
      (MvPowerSeries.C (w F))
    simpa only [MvPowerSeries.smul_eq_C_mul] using hmul
  rw [ambiChromSym_def, formalSum_subtype_ite G.IsProperColoring (coloringMonomial k),
    formalSum_congr hstep1, ← formalSum_finsum_comm _ hcf]
  refine finsum_congr fun F ↦ ?_
  have hcond : ∀ f : V → ℕ+, (F ⊆ G.eqsSet f) ↔ (G.unionEdges F ⊆ eqs f) :=
    fun f ↦ lem_ambiEqs_union G f F
  have hcongr_ite :
      (fun f : V → ℕ+ ↦ if F ⊆ G.eqsSet f then w F • coloringMonomial k f else 0) =
        (fun f : V → ℕ+ ↦ if G.unionEdges F ⊆ eqs f then w F • coloringMonomial k f else 0) := by
    funext f
    simp [hcond f]
  rw [hcongr_ite,
    ← formalSum_subtype_ite (fun f : V → ℕ+ ↦ G.unionEdges F ⊆ eqs f)
      (fun f : V → ℕ+ ↦ w F • coloringMonomial k f),
    ← formalSum_smul_left
      (isCoeffFinite_subtype (fun f : V → ℕ+ ↦ G.unionEdges F ⊆ eqs f)
        (isCoeffFinite_coloringMonomial k)) (w F),
    lem_eqs_sum k (G.unionEdges_subset_offDiag F)]
  exact mul_smul ((-1 : k) ^ F.ncard) (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) _

/-- Ring-multiplication variant of `thm_ambichromsym_varis`. -/
theorem thm_ambichromsym_varis_mul {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X]
    [CommRing k] (G : Ambigraph V E) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    ambiChromSym k G =
      ∑ᶠ F : Set E,
        (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          MvPowerSeries.C (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) *
          powerSumSeq k (compPartition (G.unionGraph F)) := by
  rw [thm_ambichromsym_varis G ℓ h𝔉 a]
  refine finsum_congr fun F ↦ ?_
  rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one,
    mul_assoc]

/-- `𝔉`-free chromatic symmetric function expansion for ambigraphs (Corollary 5.19). -/
theorem cor_ambichromsym_K_free {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) :
    ambiChromSym k G =
      ∑ᶠ F : { F : Set E // IsKFree 𝔉 F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set E).ncard *
          powerSumSeq k (compPartition (G.unionGraph F.1)) := by
  classical
  rw [thm_ambichromsym_varis_mul G ℓ h𝔉 (fun _ ↦ (0 : k))]
  let term : Set E → MvPowerSeries ℕ+ k := fun F ↦
    (-1 : MvPowerSeries ℕ+ k) ^ F.ncard * powerSumSeq k (compPartition (G.unionGraph F))
  have hzero : ∀ F : Set E,
      (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          MvPowerSeries.C (∏ᶠ _ : { K : 𝔉 // (K : Set E) ⊆ F }, (0 : k)) *
          powerSumSeq k (compPartition (G.unionGraph F)) =
        if IsKFree 𝔉 F then term F else 0 := by
    intro F
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (Set.toFinite F)]
    split_ifs <;> simp [term]
  rw [finsum_congr hzero, finsum_subtype_eq_finsum_cond (p := IsKFree 𝔉) (f := term)]
  exact finsum_congr fun _ ↦ finsum_eq_if.symm

/-- Non-broken-circuit chromatic symmetric function expansion for ambigraphs (Corollary 5.20). -/
theorem cor_ambichromsym_NBC {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (ℓ : E → X) :
    ambiChromSym k G =
      ∑ᶠ F : { F : Set E // IsKFree { K | G.IsBrokenCircuit ℓ K } F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set E).ncard *
          powerSumSeq k (compPartition (G.unionGraph F.1)) :=
  cor_ambichromsym_K_free G ℓ fun _ hK ↦ hK

/-- Unfiltered subset-expansion formula for the chromatic symmetric function of an ambigraph
(Theorem 5.13). -/
theorem thm_ambichromsym_empty {V E k : Type*} [Finite V] [Finite E] [CommRing k]
    (G : Ambigraph V E) :
    ambiChromSym k G =
      ∑ᶠ F : Set E,
        (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          powerSumSeq k (compPartition (G.unionGraph F)) := by
  rw [thm_ambichromsym_varis_mul G (fun _ : E ↦ PUnit.unit.{1})
    (𝔉 := (∅ : Set (Set E))) (fun _ hK ↦ False.elim hK) (fun x ↦ False.elim x.2)]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set E)) // (K : Set E) ⊆ F } := ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, map_one, mul_one]

/-- The chromatic symmetric function of a finite ambigraph lies in `symmetricFunctions k`. -/
theorem ambiChromSym_mem_symmetricFunctions (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    [Finite E] (G : Ambigraph V E) : ambiChromSym k G ∈ symmetricFunctions k := by
  rw [thm_ambichromsym_empty G]
  let _ : Fintype (Set E) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Subalgebra.sum_mem _ fun F _ ↦ ?_
  refine Subalgebra.mul_mem _ ?_ (powerSumSeq_mem_symmetricFunctions k _)
  have hneg : (-1 : MvPowerSeries ℕ+ k) ^ F.ncard = MvPowerSeries.C ((-1 : k) ^ F.ncard) := by
    simp
  rw [hneg]
  exact Subalgebra.algebraMap_mem _ _

/-- Canonical avatar of `ambiChromSym k G` inside `TauCeti.SymmetricFunction k`. -/
noncomputable def ambiChromSymFunc (k : Type*) [CommRing k] {V E : Type*} [Finite V] [Finite E]
    (G : Ambigraph V E) : TauCeti.SymmetricFunction k :=
  (symmetricFunctionsAlgEquiv k).symm ⟨ambiChromSym k G, ambiChromSym_mem_symmetricFunctions k G⟩

private theorem ambi_ext_seriesOfSymmetricFunctionAlgHom {k : Type*} [CommRing k]
    {x y : TauCeti.SymmetricFunction k}
    (h : seriesOfSymmetricFunctionAlgHom k x = seriesOfSymmetricFunctionAlgHom k y) :
    x = y := by
  apply (symmetricFunctionsAlgEquiv k).injective
  apply Subtype.ext
  rwa [coe_symmetricFunctionsAlgEquiv, coe_symmetricFunctionsAlgEquiv,
    ← seriesOfSymmetricFunctionAlgHom_apply, ← seriesOfSymmetricFunctionAlgHom_apply]

private theorem seriesOfSymmetricFunctionAlgHom_ambiChromSymFunc (k : Type*) [CommRing k]
    {V E : Type*} [Finite V] [Finite E] (G : Ambigraph V E) :
    seriesOfSymmetricFunctionAlgHom k (ambiChromSymFunc k G) = ambiChromSym k G := by
  rw [seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv, ambiChromSymFunc,
    AlgEquiv.apply_symm_apply]

private theorem ambi_seriesOfSymmetricFunctionAlgHom_of_compNatPartition (k : Type*) [CommRing k]
    {V : Type*} [Finite V] (H : SimpleGraph V) :
    seriesOfSymmetricFunctionAlgHom k
        (DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
          (TauCeti.stablePsumPartBases k (compNatPartition H))) =
      powerSumSeq k (compPartition H) := by
  rw [seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
    coe_symmetricFunctionsAlgEquiv_of_stablePsumPart,
    seqPartitionEquivSigmaNatPartition_symm_compNatPartition]

/-- Generalized weighted broken-circuit formula for `ambiChromSymFunc k G` in
`TauCeti.SymmetricFunction k` (Theorem 5.18). -/
theorem thm_ambichromsym_varis_symmetricFunction {V E X k : Type*} [Finite V] [Finite E]
    [LinearOrder X] [CommRing k] (G : Ambigraph V E) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    ambiChromSymFunc k G =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) •
            DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
              (TauCeti.stablePsumPartBases k (compNatPartition (G.unionGraph F)))) := by
  let _ : Fintype (Set E) := Fintype.ofFinite _
  apply ambi_ext_seriesOfSymmetricFunctionAlgHom
  rw [seriesOfSymmetricFunctionAlgHom_ambiChromSymFunc, thm_ambichromsym_varis G ℓ h𝔉 a,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_smul, map_smul, ambi_seriesOfSymmetricFunctionAlgHom_of_compNatPartition]

/-- `𝔉`-free expansion of `ambiChromSymFunc k G` in `TauCeti.SymmetricFunction k`
(Corollary 5.19). -/
theorem cor_ambichromsym_K_free_symmetricFunction {V E X k : Type*} [Finite V] [Finite E]
    [LinearOrder X] [CommRing k] (G : Ambigraph V E) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) :
    ambiChromSymFunc k G =
      ∑ᶠ F : { F : Set E // IsKFree 𝔉 F },
        (-1 : k) ^ (F : Set E).ncard •
          DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
            (TauCeti.stablePsumPartBases k (compNatPartition (G.unionGraph F.1))) := by
  let _ : Fintype { F : Set E // IsKFree 𝔉 F } := Fintype.ofFinite _
  apply ambi_ext_seriesOfSymmetricFunctionAlgHom
  rw [seriesOfSymmetricFunctionAlgHom_ambiChromSymFunc, cor_ambichromsym_K_free G ℓ h𝔉,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_smul, ambi_seriesOfSymmetricFunctionAlgHom_of_compNatPartition,
    MvPowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one]

/-- NBC expansion of `ambiChromSymFunc k G` in `TauCeti.SymmetricFunction k` (Corollary 5.20). -/
theorem cor_ambichromsym_NBC_symmetricFunction {V E X k : Type*} [Finite V] [Finite E]
    [LinearOrder X] [CommRing k] (G : Ambigraph V E) (ℓ : E → X) :
    ambiChromSymFunc k G =
      ∑ᶠ F : { F : Set E // IsKFree { K | G.IsBrokenCircuit ℓ K } F },
        (-1 : k) ^ (F : Set E).ncard •
          DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
            (TauCeti.stablePsumPartBases k (compNatPartition (G.unionGraph F.1))) :=
  cor_ambichromsym_K_free_symmetricFunction G ℓ fun _ hK ↦ hK

/-- Unfiltered subset expansion of `ambiChromSymFunc k G` in `TauCeti.SymmetricFunction k`
(Theorem 5.13). -/
theorem thm_ambichromsym_empty_symmetricFunction {V E k : Type*} [Finite V] [Finite E]
    [CommRing k] (G : Ambigraph V E) :
    ambiChromSymFunc k G =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
            (TauCeti.stablePsumPartBases k (compNatPartition (G.unionGraph F))) := by
  let _ : Fintype (Set E) := Fintype.ofFinite _
  apply ambi_ext_seriesOfSymmetricFunctionAlgHom
  rw [seriesOfSymmetricFunctionAlgHom_ambiChromSymFunc, thm_ambichromsym_empty G,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_smul, ambi_seriesOfSymmetricFunctionAlgHom_of_compNatPartition,
    MvPowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one]

/-! ### 5. Chromatic Polynomial of an Ambigraph (Theorems 5.30, 5.32–5.33; Corollaries 5.34–5.35) -/

/-- Pointwise weighted broken-circuit formula for proper `Set.Icc 1 q`-colorings of an ambigraph. -/
theorem lem_ambichrompol_weak_varis {V E L k : Type*} [Finite V] [Finite E] [LinearOrder L]
    [CommRing k] (G : Ambigraph V E) (ℓ : E → L) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) (q : ℕ) :
    (Nat.card { f : V → Set.Icc 1 q // G.IsProperColoring f } : k) =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard *
          (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) *
          (q : k) ^ connCount (G.unionGraph F) := by
  classical
  have hQfin : Finite (Set.Icc 1 q) := Set.finite_Icc 1 q
  let Q := Set.Icc 1 q
  let _ : Fintype (V → Q) := Fintype.ofFinite (V → Q)
  let _ : Fintype (Set E) := Fintype.ofFinite (Set E)
  let w : Set E → k := fun F ↦
    (-1 : k) ^ F.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1
  have hcard : (Nat.card { f : V → Q // G.IsProperColoring f } : k) =
      ∑ f : V → Q, ((iverson (G.eqsSet f = ∅) : ℤ) : k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [intCast_iverson, lem_ambiEqs_proper]
    split_ifs <;> rfl
  have hinner : ∀ f : V → Q,
      ((iverson (G.eqsSet f = ∅) : ℤ) : k) =
        ∑ F : Set E, if F ⊆ G.eqsSet f then w F else 0 := by
    intro f
    rw [← lem_ambiNBCm_moeb G ℓ h𝔉 a f,
      finsum_subtype_eq_finsum_cond (p := fun F : Set E ↦ F ⊆ G.eqsSet f) (f := w),
      finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun F _ ↦ finsum_eq_if
  rw [hcard, Finset.sum_congr rfl fun f _ ↦ hinner f, Finset.sum_comm, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hrew : (∑ f : V → Q, if F ⊆ G.eqsSet f then w F else 0) =
      w F * ∑ f : V → Q, if G.unionEdges F ⊆ eqs f then (1 : k) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [lem_ambiEqs_union G f F]
    split_ifs <;> simp
  rw [hrew]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, lem_eqs_sum1_natCard (G.unionEdges_subset_offDiag F), Nat.cast_pow]
  rfl

/-- Pointwise all-subsets alternating-sum formula for proper `Set.Icc 1 q`-colorings of an
ambigraph. -/
theorem lem_ambichrompol_weak_empty {V E : Type*} [Finite V] [Finite E] (G : Ambigraph V E)
    (q : ℕ) :
    (Nat.card { f : V → Set.Icc 1 q // G.IsProperColoring f } : ℤ) =
      ∑ᶠ F : Set E, (-1 : ℤ) ^ F.ncard * (q : ℤ) ^ connCount (G.unionGraph F) := by
  rw [lem_ambichrompol_weak_varis G (fun _ : E ↦ (0 : ℕ)) (𝔉 := ∅) (fun _ h ↦ False.elim h)
    (fun x ↦ False.elim x.2) q]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set E)) // (K : Set E) ⊆ F } := ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, mul_one]

/-- The chromatic polynomial `χ_G : Polynomial ℤ` of an ambigraph `G` (Definition 5.31),
defined by the subset expansion and characterized uniquely for finite ambigraphs by Theorem 5.30. -/
noncomputable def ambiChromPoly {V E : Type*} (G : Ambigraph V E) :
    Polynomial ℤ :=
  ∑ᶠ F : Set E, (-1 : Polynomial ℤ) ^ F.ncard * X ^ connCount (G.unionGraph F)

/-- Unfolding lemma for `ambiChromPoly`. -/
theorem ambiChromPoly_def {V E : Type*} (G : Ambigraph V E) :
    ambiChromPoly G =
      ∑ᶠ F : Set E, (-1 : Polynomial ℤ) ^ F.ncard * X ^ connCount (G.unionGraph F) := by
  rfl

/-- Evaluating `ambiChromPoly G` at `(q : ℤ)` yields the number of proper `Set.Icc 1 q`-colorings
of `G`. -/
theorem eval_ambiChromPoly_eq_natCard_properColoring_Icc {V E : Type*} [Finite V] [Finite E]
    (G : Ambigraph V E) (q : ℕ) :
    (ambiChromPoly G).eval (q : ℤ) =
      (Nat.card { f : V → Set.Icc 1 q // G.IsProperColoring f } : ℤ) := by
  rw [lem_ambichrompol_weak_empty G q]
  change (Polynomial.evalRingHom (q : ℤ)).toAddMonoidHom (ambiChromPoly G) = _
  rw [ambiChromPoly_def, AddMonoidHom.map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun F ↦ ?_
  change Polynomial.eval (q : ℤ) _ = _
  simp

/-- Existence and uniqueness of the chromatic polynomial of a finite ambigraph (Theorem 5.30 of
`arXiv:1604.03063v3`). -/
theorem thm_ambichrompol_exist {V E : Type*} [Finite V] [Finite E] (G : Ambigraph V E) :
    ∃! P : Polynomial ℤ,
      ∀ q : ℕ, P.eval (q : ℤ) =
        (Nat.card { f : V → Set.Icc 1 q // G.IsProperColoring f } : ℤ) :=
  ⟨ambiChromPoly G, eval_ambiChromPoly_eq_natCard_properColoring_Icc G, fun P hP ↦
    cor_poly0_eq (fun a b hab ↦ by simpa using hab) fun q ↦ by
      rw [hP q, eval_ambiChromPoly_eq_natCard_properColoring_Icc G q]⟩

/-- Unfiltered subset expansion of the chromatic polynomial of an ambigraph (Theorem 5.32). -/
theorem thm_ambichrompol_empty {V E : Type*} [Finite V] [Finite E] (G : Ambigraph V E) :
    ambiChromPoly G =
      ∑ᶠ F : Set E, (-1 : Polynomial ℤ) ^ F.ncard * X ^ connCount (G.unionGraph F) :=
  ambiChromPoly_def G

/-- Generalized weighted broken-circuit formula for `ambiChromPoly G` over an arbitrary commutative
ring `k` (Theorem 5.33 of `arXiv:1604.03063v3`). -/
theorem thm_ambichrompol_varis {V E L k : Type*} [Finite V] [Finite E] [LinearOrder L] [CommRing k]
    (G : Ambigraph V E) (ℓ : E → L) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    (ambiChromPoly G).map (Int.castRingHom k) =
      ∑ᶠ F : Set E,
        (-1 : Polynomial k) ^ F.ncard *
          C (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) *
          X ^ connCount (G.unionGraph F) := by
  let R := MvPolynomial 𝔉 ℤ
  let P_univ : Polynomial R :=
    ∑ᶠ F : Set E,
      (-1 : Polynomial R) ^ F.ncard *
        C (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, (MvPolynomial.X K.1 : R)) *
        X ^ connCount (G.unionGraph F)
  have hinjR : Function.Injective (Int.castRingHom R) := by
    intro m n hmn
    have hev := congrArg (MvPolynomial.eval (fun _ : 𝔉 ↦ (0 : ℤ))) hmn
    simpa using hev
  have huniv : (ambiChromPoly G).map (Int.castRingHom R) = P_univ := by
    refine cor_poly0_eq hinjR fun q ↦ ?_
    have hL : ((ambiChromPoly G).map (Int.castRingHom R)).eval (q : R) =
        (Nat.card { f : V → Set.Icc 1 q // G.IsProperColoring f } : R) := by
      have hq : (q : R) = Int.castRingHom R (q : ℤ) := by simp
      rw [hq, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        eval_ambiChromPoly_eq_natCard_properColoring_Icc G q]
      simp
    have hR : P_univ.eval (q : R) =
        (Nat.card { f : V → Set.Icc 1 q // G.IsProperColoring f } : R) := by
      rw [lem_ambichrompol_weak_varis G ℓ h𝔉 (fun K : 𝔉 ↦ (MvPolynomial.X K : R)) q]
      change (Polynomial.evalRingHom (q : R)).toAddMonoidHom P_univ = _
      rw [AddMonoidHom.map_finsum _ (Set.toFinite _)]
      refine finsum_congr fun F ↦ ?_
      change Polynomial.eval (q : R) _ = _
      simp
    rw [hL, hR]
  let ev : R →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) a
  let evPoly : Polynomial R →+* Polynomial k := Polynomial.mapRingHom ev
  have hmap := congrArg evPoly huniv
  have hLHS : evPoly ((ambiChromPoly G).map (Int.castRingHom R)) =
      (ambiChromPoly G).map (Int.castRingHom k) := by
    change ((ambiChromPoly G).map (Int.castRingHom R)).map ev = _
    rw [Polynomial.map_map, Subsingleton.elim (ev.comp (Int.castRingHom R)) (Int.castRingHom k)]
  rw [hLHS] at hmap
  rw [hmap]
  change evPoly.toAddMonoidHom P_univ = _
  rw [AddMonoidHom.map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun F ↦ ?_
  change Polynomial.map ev _ = _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X]
  congr 2
  have hfinK : Finite { K : 𝔉 // (K : Set E) ⊆ F } := by
    have : Finite { S : Set E // S ⊆ F } := (Set.toFinite F).powerset
    refine Finite.of_injective
      (fun K : { K : 𝔉 // (K : Set E) ⊆ F } ↦ (⟨K.1.1, K.2⟩ : { S : Set E // S ⊆ F })) ?_
    intro K₁ K₂ h
    exact Subtype.ext (Subtype.ext (congrArg (fun x : { S : Set E // S ⊆ F } ↦ x.1) h))
  let _ : Fintype { K : 𝔉 // (K : Set E) ⊆ F } := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun K _ ↦ ?_
  exact MvPolynomial.eval₂Hom_X' (Int.castRingHom k) a K.1

/-- Integer-coefficient specialization of `thm_ambichrompol_varis`. -/
theorem thm_ambichrompol_varis_int {V E L : Type*} [Finite V] [Finite E] [LinearOrder L]
    (G : Ambigraph V E) (ℓ : E → L) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → ℤ) :
    ambiChromPoly G =
      ∑ᶠ F : Set E,
        (-1 : Polynomial ℤ) ^ F.ncard *
          C (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) *
          X ^ connCount (G.unionGraph F) := by
  have h := thm_ambichrompol_varis G ℓ h𝔉 a
  rwa [Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ), Polynomial.map_id] at h

/-- `𝔉`-free broken-circuit formula for `ambiChromPoly G` (Corollary 5.34). -/
theorem cor_ambichrompol_K_free {V E L : Type*} [Finite V] [Finite E] [LinearOrder L]
    (G : Ambigraph V E) (ℓ : E → L) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) :
    ambiChromPoly G =
      ∑ᶠ F : { F : Set E // IsKFree 𝔉 F },
        (-1 : Polynomial ℤ) ^ (F : Set E).ncard * X ^ connCount (G.unionGraph F.1) := by
  classical
  rw [thm_ambichrompol_varis_int G ℓ h𝔉 (fun _ ↦ (0 : ℤ))]
  let term : Set E → Polynomial ℤ := fun F ↦
    (-1 : Polynomial ℤ) ^ F.ncard * X ^ connCount (G.unionGraph F)
  have hzero : ∀ F : Set E,
      (-1 : Polynomial ℤ) ^ F.ncard *
          C (∏ᶠ _ : { K : 𝔉 // (K : Set E) ⊆ F }, (0 : ℤ)) *
          X ^ connCount (G.unionGraph F) =
        if IsKFree 𝔉 F then term F else 0 := by
    intro F
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (Set.toFinite F)]
    split_ifs <;> simp [term]
  rw [finsum_congr hzero, finsum_subtype_eq_finsum_cond (p := IsKFree 𝔉) (f := term)]
  exact finsum_congr fun _ ↦ finsum_eq_if.symm

/-- Non-broken-circuit formula for `ambiChromPoly G` under an arbitrary edgery labeling
(Corollary 5.35). -/
theorem cor_ambichrompol_NBC {V E L : Type*} [Finite V] [Finite E] [LinearOrder L]
    (G : Ambigraph V E) (ℓ : E → L) :
    ambiChromPoly G =
      ∑ᶠ F : { F : Set E // IsKFree { K | G.IsBrokenCircuit ℓ K } F },
        (-1 : Polynomial ℤ) ^ (F : Set E).ncard * X ^ connCount (G.unionGraph F.1) :=
  cor_ambichrompol_K_free G ℓ fun _ hK ↦ hK

/-- Concrete non-vacuity witness for ambigraphs (Example 5.17 (c)): on `V = Fin 4` and `E = Fin 3`
with `e₀ = {s(0,1)}`, `e₁ = {s(1,2)}`, and non-singleton `e₂ = {s(2,3), s(0,2)}`, the circuit
`{0, 1, 2}` has unique max-label singleton edgery `1` under `ℓ = id`, yielding broken circuit
`{0, 2}` while `e₂` is non-singleton (its larger label `2` is ignored). -/
theorem ambigraph_example_5_17c_witness :
    let G : Ambigraph (Fin 4) (Fin 3) :=
      { edges := fun e ↦
          if e = 0 then {s(0, 1)}
          else if e = 1 then {s(1, 2)}
          else {s(2, 3), s(0, 2)}
        edges_subset_offDiag := fun e p hp ↦ by
          fin_cases e <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one,
            Fin.reduceEq, Fin.reduceFinMk, mem_singleton_iff, mem_insert_iff] at hp
          · rw [hp]; simp
          · rw [hp]; simp
          · rcases hp with rfl | rfl <;> simp }
    G.IsSingleton 0 ∧ G.IsSingleton 1 ∧ ¬ G.IsSingleton 2 ∧
      G.IsCircuit (univ : Set (Fin 3)) ∧
      G.IsBrokenCircuit (id : Fin 3 → Fin 3) ({0, 2} : Set (Fin 3)) ∧
      G.IsProperColoring (id : Fin 4 → Fin 4) := by
  dsimp only
  let G : Ambigraph (Fin 4) (Fin 3) :=
    { edges := fun e ↦
        if e = 0 then {s(0, 1)}
        else if e = 1 then {s(1, 2)}
        else {s(2, 3), s(0, 2)}
      edges_subset_offDiag := fun e p hp ↦ by
        fin_cases e <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one,
          Fin.reduceEq, Fin.reduceFinMk, mem_singleton_iff, mem_insert_iff] at hp
        · rw [hp]; simp
        · rw [hp]; simp
        · rcases hp with rfl | rfl <;> simp }
  have hs0 : G.IsSingleton 0 := by simp [Ambigraph.IsSingleton, G]
  have hs1 : G.IsSingleton 1 := by simp [Ambigraph.IsSingleton, G]
  have hns2 : ¬ G.IsSingleton 2 := by
    have hcard : ({s((2 : Fin 4), 3), s(0, 2)} : Set (Sym2 (Fin 4))).ncard = 2 :=
      Set.ncard_pair (by decide)
    simp [Ambigraph.IsSingleton, G, hcard]
  have hcyc : G.IsCycle [0, 1, 2, 0] [0, 1, 2] := by
    refine ⟨by decide, by decide, rfl, by decide, by decide, fun i hi _ _ ↦ ?_⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi3 with rfl | rfl | rfl
    · simp [G]
    · simp [G]
    · simp [G, Sym2.eq_swap]
  have hcirc : G.IsCircuit (univ : Set (Fin 3)) := by
    refine ⟨[0, 1, 2, 0], [0, 1, 2], hcyc, ?_⟩
    ext e
    fin_cases e <;> simp
  have hbc : G.IsBrokenCircuit (id : Fin 3 → Fin 3) ({0, 2} : Set (Fin 3)) := by
    refine ⟨univ, hcirc, 1, mem_univ _, hs1, fun e' _ he'sing hle ↦ ?_, ?_⟩
    · fin_cases e'
      · exact absurd hle (by decide)
      · rfl
      · exact absurd he'sing hns2
    · ext e
      fin_cases e <;> simp
  have hprop : G.IsProperColoring (id : Fin 4 → Fin 4) := by
    intro e
    fin_cases e
    · exact ⟨0, 1, by simp [G], by decide⟩
    · exact ⟨1, 2, by simp [G], by decide⟩
    · exact ⟨2, 3, by simp [G], by decide⟩
  exact ⟨hs0, hs1, hns2, hcirc, hbc, hprop⟩

end Papers.arxiv_1604_03063
