/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, Magdalen R. C. Dobson,
   Sapna Kumari, Lawrence Wu, "Pixel Arrays: A fast and elementary method for solving nonlinear
   systems", arXiv:1609.00061v2, https://arxiv.org/abs/1609.00061. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Packs, Wiring Diagrams, Entries, Bounding Boxes, and Hypergraphs

Formalizes Section 3.1 (`\label{sec:Packs_and_WDs}`) of Spivak, Dobson, Kumari, and Wu
(`arXiv:1609.00061v2`): packs (`Pack`), entry sets (`Pack.Entr`), bounding boxes (`Pack.BBox`),
size-`P` arrays (`Pack.Arr`, `Pack.BoolArr`), wiring diagrams (`WiringDiagram`), the induced link
pack (`WiringDiagram.linkPack`), projection maps (`entrInner`, `entrOuter`, `bboxInner`,
`bboxOuter`) with injectivity into the inner products, and the weighted pointed multi-hypergraph
interpretation (`WiringDiagram.toMultiHypergraph`).

## Main declarations

- `Papers.arxiv_1609_00061.Pack`: finite port set with real bounds `lo ≤ hi` and resolutions
  `2 ≤ res`.
- `Papers.arxiv_1609_00061.Pack.Entr`, `Papers.arxiv_1609_00061.Pack.BBox`,
  `Papers.arxiv_1609_00061.Pack.Arr`, `Papers.arxiv_1609_00061.Pack.BoolArr`:
  entry grids, half-open bounding boxes equipped with the `l_∞`-metric, and array spaces.
- `Papers.arxiv_1609_00061.WiringDiagram`: wiring diagram `Φ : inner ⟶ outer` with finite link
  set `Link`, surjective inner linking map, compatible bounds/resolutions, and induced `linkPack`.
- `Papers.arxiv_1609_00061.WiringDiagram.entrInner`,
  `Papers.arxiv_1609_00061.WiringDiagram.entrOuter`,
  `Papers.arxiv_1609_00061.WiringDiagram.bboxInner`,
  `Papers.arxiv_1609_00061.WiringDiagram.bboxOuter`: entry and bounding-box projections,
  continuity, and injectivity into the product of inner packs.
- `Papers.arxiv_1609_00061.WiringDiagram.toMultiHypergraph`: weighted pointed multi-hypergraph
  associated to a wiring diagram.

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - `\label{def:pack}`, `\label{eqn:def_Entr}`, `\label{eqn:def_BBox}`: `Pack`, `Pack.Entr`,
    `Pack.BBoxSet`, `Pack.BBox`.
  - `\label{def:wd}`: `WiringDiagram`, `WiringDiagram.linkPack`.
  - `\label{def:entries}`: `Pack.Arr`, `Pack.BoolArr`.
  - `\label{eqn:Entr_map}`, `\label{eqn:BBox_map}`, `\label{eqn:injectivity}`:
    `WiringDiagram.entrInner`, `WiringDiagram.entrOuter`, `WiringDiagram.bboxInner`,
    `WiringDiagram.bboxOuter`, `WiringDiagram.entrProd_injective`,
    `WiringDiagram.bboxProd_injective`.
  - `\label{rem:pointed_hypergraph}`: `WiringDiagram.toMultiHypergraph`.
-/

public section

namespace Papers.arxiv_1609_00061

/-- A *pack* `(P, lo, hi, res)` consists of a finite set of ports `Port`, real interval bounds
`lo p ≤ hi p`, and integer resolutions `2 ≤ res p`. -/
structure Pack : Type 1 where
  /-- Underlying type of ports. -/
  Port : Type
  /-- Finiteness witness for `Port`. -/
  [finitePort : Finite Port]
  /-- Lower bound of each port's range. -/
  lo : Port → ℝ
  /-- Upper bound of each port's range. -/
  hi : Port → ℝ
  /-- Bounds satisfy `lo p ≤ hi p` for every port `p`. -/
  lo_le_hi : ∀ p, lo p ≤ hi p
  /-- Discretization resolution of each port. -/
  res : Port → ℕ
  /-- Every port has resolution at least `2`. -/
  two_le_res : ∀ p, 2 ≤ res p

attribute [local instance] Pack.finitePort

namespace Pack

/-- Every pack has a canonical `Fintype` instance on `P.Port`. -/
noncomputable scoped instance instFintypePort (P : Pack) : Fintype P.Port :=
  Fintype.ofFinite P.Port

/-- A pack has a *nonempty bounding box* if `P.lo p < P.hi p` for every port `p`. -/
@[expose] def IsNonemptyBox (P : Pack) : Prop :=
  ∀ p, P.lo p < P.hi p

lemma isNonemptyBox_def (P : Pack) : P.IsNonemptyBox ↔ ∀ p, P.lo p < P.hi p := Iff.rfl

/-- Positivity of every port resolution. -/
lemma res_pos (P : Pack) (p : P.Port) : 0 < P.res p :=
  lt_of_lt_of_le (by decide) (P.two_le_res p)

/-- The set of grid entries `Entr(P) = ∏ p : P.Port, Fin (P.res p)`. -/
abbrev Entr (P : Pack) : Type :=
  ∀ p : P.Port, Fin (P.res p)

/-- Canonical `Fintype` instance on `P.Entr`. -/
noncomputable scoped instance instFintypeEntr (P : Pack) : Fintype P.Entr := by
  classical
  exact Pi.instFintype

/-- Cardinality of `P.Entr` equals the product of the port resolutions. -/
theorem card_entr (P : Pack) : Fintype.card P.Entr = ∏ p : P.Port, P.res p := by
  classical
  rw [Fintype.card_pi]
  simp

/-- The ambient bounding box subset `BBox(P) = ∏ p, [lo p, hi p) ⊆ (P.Port → ℝ)`. -/
@[expose] def bboxSet (P : Pack) : Set (P.Port → ℝ) :=
  {x | ∀ p, x p ∈ Set.Ico (P.lo p) (P.hi p)}

@[simp, grind =]
theorem mem_bboxSet_iff (P : Pack) (x : P.Port → ℝ) :
    x ∈ P.bboxSet ↔ ∀ p, P.lo p ≤ x p ∧ x p < P.hi p :=
  Iff.rfl

/-- The bounding box `BBox(P)` as a subtype of `P.Port → ℝ` carrying the `l_∞`-metric. -/
abbrev BBox (P : Pack) : Type :=
  {x : P.Port → ℝ // x ∈ P.bboxSet}

/-- `P.BBox` is nonempty if and only if `P.IsNonemptyBox`. -/
theorem nonempty_bbox_iff (P : Pack) : Nonempty P.BBox ↔ P.IsNonemptyBox := by
  constructor
  · rintro ⟨⟨x, hx⟩⟩ p
    exact lt_of_le_of_lt (hx p).1 (hx p).2
  · intro h
    refine ⟨⟨P.lo, fun p ↦ ⟨le_rfl, h p⟩⟩⟩

/-- Canonical midpoint of `P.BBox` when `P.IsNonemptyBox`. -/
@[expose] noncomputable def midpoint (P : Pack) (h : P.IsNonemptyBox) : P.BBox :=
  ⟨fun p ↦ (P.lo p + P.hi p) / 2, fun p ↦ ⟨by linarith [h p], by linarith [h p]⟩⟩

/-- Size-`P` arrays with entries in a coefficient type `β`. -/
abbrev Arr (P : Pack) (β : Type*) :=
  P.Entr → β

/-- Size-`P` boolean arrays with entries in `BoolSemifield = {0, 1}`. -/
abbrev BoolArr (P : Pack) : Type :=
  P.Arr BoolSemifield

/-- Empty pack `∅` with zero ports. -/
@[expose] def empty : Pack where
  Port := PEmpty
  lo := PEmpty.elim
  hi := PEmpty.elim
  lo_le_hi p := p.elim
  res := PEmpty.elim
  two_le_res p := p.elim

/-- `Arr Pack.empty β` is equivalent to `β` (a `0`-dimensional array is a single scalar). -/
@[expose] def arrEmptyEquiv (β : Type*) : Pack.empty.Arr β ≃ β where
  toFun A := A (fun p ↦ p.elim)
  invFun b _ := b
  left_inv A := by
    funext e
    exact congrArg A (funext fun p ↦ p.elim)
  right_inv _ := rfl

@[simp, grind =]
theorem arrEmptyEquiv_apply {β : Type*} (A : Pack.empty.Arr β) :
    arrEmptyEquiv β A = A (fun p ↦ p.elim) := rfl

@[simp, grind =]
theorem arrEmptyEquiv_symm_apply {β : Type*} (b : β) (e : Pack.empty.Entr) :
    (arrEmptyEquiv β).symm b e = b := rfl

end Pack

/-- A *wiring diagram* `Φ : inner ⟶ outer` connecting a finite family of inner packs
`inner : ι → Pack` inside an outer pack `outer` via a finite set of links `Link` onto which
the inner ports surject, with compatible interval bounds and resolutions. -/
structure WiringDiagram {ι : Type} [Finite ι] (inner : ι → Pack) (outer : Pack) : Type 1 where
  /-- Finite set of links (shared variables). -/
  Link : Type
  /-- Finiteness witness for `Link`. -/
  [finiteLink : Finite Link]
  /-- Link assignment for each inner port. -/
  mapInner : (i : ι) → (inner i).Port → Link
  /-- Link assignment for each outer port. -/
  mapOuter : outer.Port → Link
  /-- Every link is connected to at least one inner port. -/
  surj_inner : Function.Surjective (fun p : Σ i, (inner i).Port ↦ mapInner p.1 p.2)
  /-- Lower bound attached to each link. -/
  linkLo : Link → ℝ
  /-- Upper bound attached to each link. -/
  linkHi : Link → ℝ
  /-- Resolution attached to each link. -/
  linkRes : Link → ℕ
  /-- Link lower bounds agree with inner port lower bounds. -/
  linkLo_inner : ∀ i p, linkLo (mapInner i p) = (inner i).lo p
  /-- Link lower bounds agree with outer port lower bounds. -/
  linkLo_outer : ∀ p, linkLo (mapOuter p) = outer.lo p
  /-- Link upper bounds agree with inner port upper bounds. -/
  linkHi_inner : ∀ i p, linkHi (mapInner i p) = (inner i).hi p
  /-- Link upper bounds agree with outer port upper bounds. -/
  linkHi_outer : ∀ p, linkHi (mapOuter p) = outer.hi p
  /-- Link resolutions agree with inner port resolutions. -/
  linkRes_inner : ∀ i p, linkRes (mapInner i p) = (inner i).res p
  /-- Link resolutions agree with outer port resolutions. -/
  linkRes_outer : ∀ p, linkRes (mapOuter p) = outer.res p

attribute [local instance] WiringDiagram.finiteLink

namespace WiringDiagram

open scoped Pack

section Basic

variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- Canonical `Fintype` instance on `Φ.Link`. -/
noncomputable scoped instance instFintypeLink : Fintype Φ.Link :=
  Fintype.ofFinite Φ.Link

/-- Bounds on every link satisfy `linkLo ℓ ≤ linkHi ℓ`. -/
theorem linkLo_le_linkHi (ℓ : Φ.Link) : Φ.linkLo ℓ ≤ Φ.linkHi ℓ := by
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  rw [Φ.linkLo_inner, Φ.linkHi_inner]
  exact (inner i).lo_le_hi p

/-- Every link has resolution at least `2`. -/
theorem two_le_linkRes (ℓ : Φ.Link) : 2 ≤ Φ.linkRes ℓ := by
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  rw [Φ.linkRes_inner]
  exact (inner i).two_le_res p

/-- The pack structure `(Λ, a_Λ, b_Λ, r_Λ)` induced by the links of a wiring diagram. -/
@[expose] def linkPack : Pack where
  Port := Φ.Link
  lo := Φ.linkLo
  hi := Φ.linkHi
  lo_le_hi := Φ.linkLo_le_linkHi
  res := Φ.linkRes
  two_le_res := Φ.two_le_linkRes

@[simp, grind =]
theorem linkPack_port : Φ.linkPack.Port = Φ.Link := rfl

@[simp, grind =]
theorem linkPack_lo : Φ.linkPack.lo = Φ.linkLo := rfl

@[simp, grind =]
theorem linkPack_hi : Φ.linkPack.hi = Φ.linkHi := rfl

@[simp, grind =]
theorem linkPack_res : Φ.linkPack.res = Φ.linkRes := rfl

/-- If every inner pack has a nonempty bounding box, then so does `Φ.linkPack`. -/
theorem linkPack_isNonemptyBox (h : ∀ i, (inner i).IsNonemptyBox) :
    Φ.linkPack.IsNonemptyBox := by
  intro ℓ
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  change Φ.linkLo (Φ.mapInner i p) < Φ.linkHi (Φ.mapInner i p)
  rw [Φ.linkLo_inner, Φ.linkHi_inner]
  exact h i p

/-- Projection `Entr(Λ) → Entr(P_i)` induced by `mapInner i`. -/
@[expose] def entrInner (i : ι) (e : Φ.linkPack.Entr) : (inner i).Entr :=
  fun p ↦ Fin.cast (Φ.linkRes_inner i p) (e (Φ.mapInner i p))

/-- Projection `Entr(Λ) → Entr(P')` induced by `mapOuter`. -/
@[expose] def entrOuter (e : Φ.linkPack.Entr) : outer.Entr :=
  fun p ↦ Fin.cast (Φ.linkRes_outer p) (e (Φ.mapOuter p))

@[simp, grind =]
theorem entrInner_apply_val (i : ι) (e : Φ.linkPack.Entr) (p : (inner i).Port) :
    (Φ.entrInner i e p).val = (e (Φ.mapInner i p)).val := rfl

@[simp, grind =]
theorem entrOuter_apply_val (e : Φ.linkPack.Entr) (p : outer.Port) :
    (Φ.entrOuter e p).val = (e (Φ.mapOuter p)).val := rfl

/-- Product projection `Entr(Λ) → ∏ i, Entr(P_i)` is injective by surjectivity of `mapInner`. -/
theorem entrProd_injective :
    Function.Injective (fun e : Φ.linkPack.Entr ↦ fun i ↦ Φ.entrInner i e) := by
  intro e₁ e₂ h
  funext ℓ
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  have hval := congrArg (fun f ↦ (f i p).val) h
  simp only [entrInner_apply_val] at hval
  exact Fin.ext hval

/-- Projection `BBox(Λ) → BBox(P_i)` induced by `mapInner i`. -/
@[expose] def bboxInner (i : ι) (x : Φ.linkPack.BBox) : (inner i).BBox :=
  ⟨fun p ↦ x.1 (Φ.mapInner i p), fun p ↦ by
    have hp := x.2 (Φ.mapInner i p)
    change x.1 (Φ.mapInner i p) ∈ Set.Ico (Φ.linkLo (Φ.mapInner i p))
      (Φ.linkHi (Φ.mapInner i p)) at hp
    rwa [Φ.linkLo_inner, Φ.linkHi_inner] at hp⟩

/-- Projection `BBox(Λ) → BBox(P')` induced by `mapOuter`. -/
@[expose] def bboxOuter (x : Φ.linkPack.BBox) : outer.BBox :=
  ⟨fun p ↦ x.1 (Φ.mapOuter p), fun p ↦ by
    have hp := x.2 (Φ.mapOuter p)
    change x.1 (Φ.mapOuter p) ∈ Set.Ico (Φ.linkLo (Φ.mapOuter p))
      (Φ.linkHi (Φ.mapOuter p)) at hp
    rwa [Φ.linkLo_outer, Φ.linkHi_outer] at hp⟩

@[simp, grind =]
theorem bboxInner_coe (i : ι) (x : Φ.linkPack.BBox) (p : (inner i).Port) :
    (Φ.bboxInner i x).1 p = x.1 (Φ.mapInner i p) := rfl

@[simp, grind =]
theorem bboxOuter_coe (x : Φ.linkPack.BBox) (p : outer.Port) :
    (Φ.bboxOuter x).1 p = x.1 (Φ.mapOuter p) := rfl

/-- Continuity of `bboxInner i : BBox(Λ) → BBox(P_i)`. -/
theorem continuous_bboxInner (i : ι) : Continuous (Φ.bboxInner i) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun p ↦ (continuous_apply (Φ.mapInner i p)).comp continuous_subtype_val

/-- Continuity of `bboxOuter : BBox(Λ) → BBox(P')`. -/
theorem continuous_bboxOuter : Continuous Φ.bboxOuter := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun p ↦ (continuous_apply (Φ.mapOuter p)).comp continuous_subtype_val

/-- Product projection `BBox(Λ) → ∏ i, BBox(P_i)` is injective by surjectivity of `mapInner`. -/
theorem bboxProd_injective :
    Function.Injective (fun x : Φ.linkPack.BBox ↦ fun i ↦ Φ.bboxInner i x) := by
  intro x₁ x₂ h
  apply Subtype.ext
  funext ℓ
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  exact congrArg (fun f ↦ (f i).1 p) h

end Basic

section Hypergraph

variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- The underlying weighted pointed multi-hypergraph of a wiring diagram (`rem:pointed_hypergraph`):
vertices are `Option ι` (`none` = outer pack, `some i` = inner pack `i`), hyperedges are `Φ.Link`,
and edge `ℓ` is incident to the packs having a port mapped to `ℓ`. -/
@[expose] noncomputable def toMultiHypergraph : MultiHypergraph (Option ι) Φ.Link := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun ℓ ↦
        Finset.univ.filter fun v ↦
          match v with
          | none => ∃ p : outer.Port, Φ.mapOuter p = ℓ
          | some i => ∃ p : (inner i).Port, Φ.mapInner i p = ℓ
      inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ (h (Finset.mem_univ _)).elim }

/-- Every hyperedge in `Φ.toMultiHypergraph` contains at least one inner vertex `some i`. -/
theorem exists_inner_mem_toMultiHypergraph_inc (ℓ : Φ.Link) :
    ∃ i : ι, some i ∈ Φ.toMultiHypergraph.inc ℓ := by
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  refine ⟨i, ?_⟩
  simp [toMultiHypergraph]

/-- Total disjoint port set `\overline{P} = (⨆ i, P_i) ⊔ P'` of a family of inner packs and an
outer pack (`rem:pointed_hypergraph`). -/
abbrev TotalPort {ι : Type} (inner : ι → Pack) (outer : Pack) : Type :=
  (Σ i : ι, (inner i).Port) ⊕ outer.Port

/-- Vertex projection `π : \overline{P} → Option ι` sending inner ports of `i` to `some i` and
outer ports to the distinguished outer vertex `none`. -/
@[expose] def portVertex {ι : Type} {inner : ι → Pack} {outer : Pack} :
    TotalPort inner outer → Option ι
  | .inl ⟨i, _⟩ => some i
  | .inr _ => none

/-- Link assignment `φ : \overline{P} → Φ.Link` on the total port set. -/
@[expose] def portLink : TotalPort inner outer → Φ.Link
  | .inl ⟨i, p⟩ => Φ.mapInner i p
  | .inr p => Φ.mapOuter p

/-- Distinguished outer vertex `none : Option ι` making `H(Φ)` a pointed multi-hypergraph. -/
@[expose] def pointedVertex (_ : WiringDiagram inner outer) : Option ι :=
  none

/-- Number of ports in vertex `v` attached to link `ℓ` (capturing multi-incidence loops when an
edge links to the same pack multiple times). -/
@[expose] noncomputable def portMultiplicity (v : Option ι) (ℓ : Φ.Link) : ℕ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact Finset.card (Finset.univ.filter fun q : TotalPort inner outer ↦
    portVertex q = v ∧ Φ.portLink q = ℓ)

/-- A vertex `v` belongs to `Φ.toMultiHypergraph.inc ℓ` iff at least one port of `v` maps to `ℓ`.
-/
theorem mem_toMultiHypergraph_inc_iff_pos_multiplicity (v : Option ι) (ℓ : Φ.Link) :
    v ∈ Φ.toMultiHypergraph.inc ℓ ↔ 0 < Φ.portMultiplicity v ℓ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  unfold toMultiHypergraph portMultiplicity
  rw [Finset.card_pos, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hv
    rcases v with _ | i
    · rcases hv with ⟨p, hp⟩
      exact ⟨.inr p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hp⟩⟩
    · rcases hv with ⟨p, hp⟩
      exact ⟨.inl ⟨i, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hp⟩⟩
  · rintro ⟨q, hq⟩
    rw [Finset.mem_filter] at hq
    rcases q with ⟨i, p⟩ | p
    · have hv : some i = v := hq.2.1
      subst hv
      exact ⟨p, hq.2.2⟩
    · have hv : (none : Option ι) = v := hq.2.1
      subst hv
      exact ⟨p, hq.2.2⟩

end Hypergraph

end WiringDiagram

end Papers.arxiv_1609_00061
