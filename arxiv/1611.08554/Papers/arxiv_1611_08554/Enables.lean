module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Reiter, "Asynchronous Distributed
   Automata: A Characterization of the Modal Mu-Fragment", arXiv:1611.08554,
   https://arxiv.org/abs/1611.08554, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2017.100.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08554.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Backward Bisimulation, Enriched Runs, and the Enables Relation (Proposition 3 & Lemma 4)

Formalizes the first half of Section 5 (`sec:automata-to-logic`) of Fabian Reiter,
*Asynchronous Distributed Automata: A Characterization of the Modal Mu-Fragment*
(`arXiv:1611.08554`, ICALP 2017), namely backward bisimulation invariance
(Proposition 3, `prp:bisimulation-invariance`), enriched runs and lossless-asynchronous timing
segments, the auxiliary relations `⇝` (`Advances`) and `⊢` (`Enables`), and Lemma 4
(`lem:enables-relation`).

## Main definitions

- `IsBackwardBisimulation`, `BackwardBisimilar`: backward bisimulation between `k`-bit labeled
  directed graphs (Section 5).
- `EnrichedConfig`, `DistributedAutomaton.enrichedRun`, `TimingSegment`,
  `DistributedAutomaton.enrichedRunSegment`: enriched runs recording full node traces and finite
  lossless-asynchronous timing segments (Section 5).
- `DistributedAutomaton.Advances`, `DistributedAutomaton.Enables`: the trace-advancement relation
  `⇝` and inductive enabling relation `⊢` (Section 5).
- `starDigraph`, `StarLeaf`: the star digraph used in Lemma 4.

## Main results

- `bisimulation_invariance` (Proposition 3, `prp:bisimulation-invariance`): distributed automata
  are invariant under backward bisimulation.
- `DistributedAutomaton.enables_syncRun`: in any synchronous enriched run, incoming neighbor traces
  at time `t` enable each node's trace at time `t + 1`.
- `enables_relation` (Lemma 4, `lem:enables-relation`): realizability of `Φ ⊢ σ` by a nonempty
  lossless-asynchronous timing segment on sufficiently large star digraphs.
- `enables_relation_of_assign`: transport of Lemma 4 to an arbitrary finite neighbor index type.
-/

public section

namespace Papers.arxiv_1611_08554

universe u v

/-! ### Backward Bisimulation and Proposition 3 -/

/-- A backward bisimulation between two `k`-bit labeled digraphs `G` and `H` (Section 5). -/
def IsBackwardBisimulation {k : ℕ} {V : Type u} {W : Type v}
    (G : LabeledDigraph k V) (H : LabeledDigraph k W) (R : V → W → Prop) : Prop :=
  ∀ v w, R v w →
    G.label v = H.label w ∧
    (∀ u : V, G.graph.Adj u v → ∃ u' : W, H.graph.Adj u' w ∧ R u u') ∧
    (∀ u' : W, H.graph.Adj u' w → ∃ u : V, G.graph.Adj u v ∧ R u u')

theorem isBackwardBisimulation_iff {k : ℕ} {V : Type u} {W : Type v}
    (G : LabeledDigraph k V) (H : LabeledDigraph k W) (R : V → W → Prop) :
    IsBackwardBisimulation G H R ↔
      ∀ v w, R v w →
        G.label v = H.label w ∧
        (∀ u : V, G.graph.Adj u v → ∃ u' : W, H.graph.Adj u' w ∧ R u u') ∧
        (∀ u' : W, H.graph.Adj u' w → ∃ u : V, G.graph.Adj u v ∧ R u u') := by rfl

/-- Two pointed `k`-bit labeled digraphs `(G, v)` and `(H, w)` are backward bisimilar if some
backward bisimulation relates `v` and `w` (Section 5). -/
def BackwardBisimilar {k : ℕ} {V : Type u} {W : Type v}
    (G : LabeledDigraph k V) (v : V) (H : LabeledDigraph k W) (w : W) : Prop :=
  ∃ R : V → W → Prop, IsBackwardBisimulation G H R ∧ R v w

theorem backwardBisimilar_iff {k : ℕ} {V : Type u} {W : Type v}
    (G : LabeledDigraph k V) (v : V) (H : LabeledDigraph k W) (w : W) :
    BackwardBisimilar G v H w ↔
      ∃ R : V → W → Prop, IsBackwardBisimulation G H R ∧ R v w := by rfl

theorem backwardBisimilar_refl {k : ℕ} {V : Type u} (G : LabeledDigraph k V) (v : V) :
    BackwardBisimilar G v G v := by
  refine ⟨Eq, fun x y hxy ↦ ?_, rfl⟩
  subst hxy
  exact ⟨rfl, fun u hadj ↦ ⟨u, hadj, rfl⟩, fun u' hadj ↦ ⟨u', hadj, rfl⟩⟩

theorem backwardBisimilar_symm {k : ℕ} {V : Type u} {W : Type v}
    {G : LabeledDigraph k V} {v : V} {H : LabeledDigraph k W} {w : W}
    (h : BackwardBisimilar G v H w) : BackwardBisimilar H w G v := by
  obtain ⟨R, hR, hvw⟩ := h
  refine ⟨fun y x ↦ R x y, fun y x hyx ↦ ?_, hvw⟩
  obtain ⟨hl, hforth, hback⟩ := hR x y hyx
  exact ⟨hl.symm, hback, hforth⟩

theorem backwardBisimilar_trans {k : ℕ} {V : Type u} {W : Type v} {X : Type*}
    {G : LabeledDigraph k V} {v : V} {H : LabeledDigraph k W} {w : W}
    {K : LabeledDigraph k X} {x : X}
    (h₁ : BackwardBisimilar G v H w) (h₂ : BackwardBisimilar H w K x) :
    BackwardBisimilar G v K x := by
  obtain ⟨R₁, hR₁, hvw⟩ := h₁
  obtain ⟨R₂, hR₂, hwx⟩ := h₂
  refine ⟨fun a c ↦ ∃ b, R₁ a b ∧ R₂ b c, ?_, ⟨w, hvw, hwx⟩⟩
  rintro a c ⟨b, hab, hbc⟩
  obtain ⟨hl₁, hf₁, hb₁⟩ := hR₁ a b hab
  obtain ⟨hl₂, hf₂, hb₂⟩ := hR₂ b c hbc
  refine ⟨hl₁.trans hl₂, ?_, ?_⟩
  · intro u hadj
    obtain ⟨u', hadj', hu'⟩ := hf₁ u hadj
    obtain ⟨u'', hadj'', hu''⟩ := hf₂ u' hadj'
    exact ⟨u'', hadj'', ⟨u', hu', hu''⟩⟩
  · intro u'' hadj''
    obtain ⟨u', hadj', hu''⟩ := hb₂ u'' hadj''
    obtain ⟨u, hadj, hu'⟩ := hb₁ u' hadj'
    exact ⟨u, hadj, ⟨u', hu', hu''⟩⟩

theorem backwardBisimilar_of_iso {k : ℕ} {V : Type u} {W : Type v}
    {G : LabeledDigraph k V} {H : LabeledDigraph k W} (e : G.Iso H) (v : V) :
    BackwardBisimilar G v H (e.toEquiv v) := by
  refine ⟨fun a b ↦ e.toEquiv a = b, ?_, rfl⟩
  rintro a b rfl
  refine ⟨(e.map_label' a).symm, ?_, ?_⟩
  · intro u hadj
    exact ⟨e.toEquiv u, (e.map_adj' u a).mp hadj, rfl⟩
  · intro u' hadj'
    refine ⟨e.toEquiv.symm u', ?_, Equiv.apply_symm_apply _ _⟩
    have h := (e.symm.map_adj' u' (e.toEquiv a)).mp hadj'
    simpa only [LabeledDigraph.Iso.symm_toEquiv, Equiv.symm_apply_apply] using h

/-- Proposition 3 (`prp:bisimulation-invariance`): distributed automata are invariant under
backward bisimulation. -/
theorem bisimulation_invariance {k : ℕ} {Q : Type*} [Finite Q]
    {V : Type u} {W : Type v} (A : DistributedAutomaton k Q)
    {G : LabeledDigraph k V} {v : V} {H : LabeledDigraph k W} {w : W}
    (hbisim : BackwardBisimilar G v H w) :
    A.Accepts G v ↔ A.Accepts H w := by
  obtain ⟨R, hR, hvw⟩ := hbisim
  have hsync_eq : ∀ t : ℕ, ∀ x y, R x y →
      (A.syncRun G t).node x = (A.syncRun H t).node y := by
    intro t
    induction t with
    | zero =>
      intro x y hxy
      rw [A.syncRun_eq_run G 0, A.syncRun_eq_run H 0,
        A.run_zero_node, A.run_zero_node, (hR x y hxy).1]
    | succ t ih =>
      intro x y hxy
      rw [A.syncRun_succ_node G t x, A.syncRun_succ_node H t y, ih x y hxy]
      congr 1
      ext q
      simp only [mem_incomingFirstStates, A.syncRun_edge, NonemptySeq.first_singleton]
      constructor
      · rintro ⟨u, hadj, rfl⟩
        obtain ⟨u', hadj', hu'⟩ := (hR x y hxy).2.1 u hadj
        exact ⟨u', hadj', (ih u u' hu').symm⟩
      · rintro ⟨u', hadj', rfl⟩
        obtain ⟨u, hadj, hu⟩ := (hR x y hxy).2.2 u' hadj'
        exact ⟨u, hadj, ih u u' hu⟩
  rw [DistributedAutomaton.accepts_iff, DistributedAutomaton.accepts_iff,
    DistributedAutomaton.acceptsUnder_iff, DistributedAutomaton.acceptsUnder_iff]
  refine exists_congr fun t ↦ ?_
  rw [← A.syncRun_eq_run G t, ← A.syncRun_eq_run H t, hsync_eq t v w hvw]

/-! ### Enriched Runs and Timing Segments -/

/-- An enriched configuration `ρ̂_t` recording the full trace traversed by each node together with
the current FIFO buffer on each edge (Section 5). -/
@[ext]
structure EnrichedConfig (Q : Type u) (V : Type v) where
  /-- Full trace traversed so far by each node. -/
  node : V → NonemptySeq Q
  /-- Current FIFO buffer on each edge. -/
  edge : V → V → NonemptySeq Q

/-- Forget past node states in an enriched configuration to recover its underlying `Config`. -/
def EnrichedConfig.toConfig {Q : Type u} {V : Type v} (c : EnrichedConfig Q V) : Config Q V where
  node v := (c.node v).last
  edge := c.edge

@[simp]
theorem EnrichedConfig.toConfig_node {Q : Type u} {V : Type v} (c : EnrichedConfig Q V) (v : V) :
    c.toConfig.node v = (c.node v).last := by rfl

@[simp]
theorem EnrichedConfig.toConfig_edge {Q : Type u} {V : Type v} (c : EnrichedConfig Q V)
    (u w : V) : c.toConfig.edge u w = c.edge u w := by rfl

namespace DistributedAutomaton

variable {k : ℕ} {Q : Type u} {V : Type v}

/-- Initial enriched configuration `ρ̂₀`. -/
def initEnrichedConfig (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) :
    EnrichedConfig Q V where
  node v := NonemptySeq.singleton (A.init (G.label v))
  edge u _ := NonemptySeq.singleton (A.init (G.label u))

@[simp]
theorem initEnrichedConfig_node (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (v : V) :
    (A.initEnrichedConfig G).node v = NonemptySeq.singleton (A.init (G.label v)) := by rfl

@[simp]
theorem initEnrichedConfig_edge (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (u w : V) :
    (A.initEnrichedConfig G).edge u w = NonemptySeq.singleton (A.init (G.label u)) := by rfl

/-- Single step of an enriched run (Section 5). -/
noncomputable def enrichedRunStep [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (actNode : V → Bool) (actEdge : V → V → Bool)
    (c : EnrichedConfig Q V) : EnrichedConfig Q V :=
  let next := A.runStep G actNode actEdge c.toConfig
  { node := fun v ↦ (c.node v).pushlast (next.node v)
    edge := next.edge }

@[simp]
theorem enrichedRunStep_toConfig [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (actNode : V → Bool) (actEdge : V → V → Bool)
    (c : EnrichedConfig Q V) :
    (A.enrichedRunStep G actNode actEdge c).toConfig =
      A.runStep G actNode actEdge c.toConfig :=
  Config.ext (funext fun v ↦ by simp [enrichedRunStep]) rfl

theorem enrichedRunStep_node_true [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) {actNode : V → Bool} {actEdge : V → V → Bool}
    {c : EnrichedConfig Q V} {v : V} (hv : actNode v = true) :
    (A.enrichedRunStep G actNode actEdge c).node v =
      (c.node v).pushlast (A.trans (c.node v).last (incomingFirstStates G c.toConfig v)) := by
  simp only [enrichedRunStep, A.runStep_node_true G hv, EnrichedConfig.toConfig_node]

theorem enrichedRunStep_node_false [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) {actNode : V → Bool} {actEdge : V → V → Bool}
    {c : EnrichedConfig Q V} {v : V} (hv : actNode v = false) :
    (A.enrichedRunStep G actNode actEdge c).node v = c.node v := by
  simp only [enrichedRunStep, A.runStep_node_false G hv, EnrichedConfig.toConfig_node,
    NonemptySeq.pushlast_last_self]

theorem enrichedRunStep_edge_true [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) {actNode : V → Bool} {actEdge : V → V → Bool}
    {c : EnrichedConfig Q V} {u w : V} (he : actEdge u w = true) :
    (A.enrichedRunStep G actNode actEdge c).edge u w =
      ((c.edge u w).pushlast ((A.enrichedRunStep G actNode actEdge c).node u).last).popfirst := by
  simp only [enrichedRunStep, A.runStep_edge_true G he, EnrichedConfig.toConfig_edge,
    NonemptySeq.last_pushlast]

theorem enrichedRunStep_edge_false [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) {actNode : V → Bool} {actEdge : V → V → Bool}
    {c : EnrichedConfig Q V} {u w : V} (he : actEdge u w = false) :
    (A.enrichedRunStep G actNode actEdge c).edge u w =
      (c.edge u w).pushlast ((A.enrichedRunStep G actNode actEdge c).node u).last := by
  simp only [enrichedRunStep, A.runStep_edge_false G he, EnrichedConfig.toConfig_edge,
    NonemptySeq.last_pushlast]

/-- The enriched run `ρ̂ = (ρ̂₀, ρ̂₁, ...)` of `A` on `G` timed by `T` (Section 5). -/
noncomputable def enrichedRun [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) : ℕ → EnrichedConfig Q V
  | 0 => A.initEnrichedConfig G
  | t + 1 => A.enrichedRunStep G (T.node t) (T.edge t) (A.enrichedRun G T t)

@[simp]
theorem enrichedRun_zero [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) :
    A.enrichedRun G T 0 = A.initEnrichedConfig G := by rfl

@[simp]
theorem enrichedRun_succ [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) :
    A.enrichedRun G T (t + 1) =
      A.enrichedRunStep G (T.node t) (T.edge t) (A.enrichedRun G T t) := by rfl

/-- Projecting the enriched run recovers the ordinary run at every step. -/
theorem enrichedRun_toConfig [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) :
    (A.enrichedRun G T t).toConfig = A.run G T t := by
  induction t with
  | zero =>
    ext v <;> simp
  | succ t ih =>
    rw [enrichedRun_succ, enrichedRunStep_toConfig, ih, run_succ]

theorem enrichedRun_node_last [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V) :
    ((A.enrichedRun G T t).node v).last = (A.run G T t).node v :=
  congrArg (fun c : Config Q V ↦ c.node v) (A.enrichedRun_toConfig G T t)

theorem enrichedRun_edge_eq [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (u w : V) :
    (A.enrichedRun G T t).edge u w = (A.run G T t).edge u w :=
  congrArg (fun c : Config Q V ↦ c.edge u w) (A.enrichedRun_toConfig G T t)

theorem enrichedRun_node_succ [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V) :
    (A.enrichedRun G T (t + 1)).node v =
      ((A.enrichedRun G T t).node v).pushlast ((A.run G T (t + 1)).node v) := by
  rw [enrichedRun_succ]
  simp only [enrichedRunStep, A.enrichedRun_toConfig G T t, run_succ]

theorem enrichedRun_node_first [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V) :
    ((A.enrichedRun G T t).node v).first = A.init (G.label v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [enrichedRun_node_succ, NonemptySeq.first_pushlast, ih]

theorem enrichedRun_node_isTrace [Finite Q] (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V) :
    A.IsTrace ((A.enrichedRun G T t).node v) := by
  induction t with
  | zero => exact A.isTrace_singleton _
  | succ t ih =>
    cases hact : T.node t v with
    | false =>
      rw [enrichedRun_succ, A.enrichedRunStep_node_false G hact]
      exact ih
    | true =>
      rw [enrichedRun_succ, A.enrichedRunStep_node_true G hact]
      exact A.isTrace_pushlast_of_trans ih _

end DistributedAutomaton

/-- A finite timing segment `τ = (τ₁, ..., τ_m)` of length `m` on `G` (Section 5). -/
@[ext]
structure TimingSegment {k : ℕ} {V : Type u} (G : LabeledDigraph k V) (m : ℕ) where
  /-- Active nodes at step `t : Fin m`. -/
  node : Fin m → V → Bool
  /-- Active edges at step `t : Fin m`. -/
  edge : Fin m → V → V → Bool

/-- A finite timing segment is lossless-asynchronous if whenever an edge `(u, v)` is active, its
target node `v` is also active (Section 5). -/
def TimingSegment.IsLossless {k : ℕ} {V : Type u} {G : LabeledDigraph k V} {m : ℕ}
    (seg : TimingSegment G m) : Prop :=
  ∀ (t : Fin m) (u v : V), G.graph.Adj u v → seg.edge t u v = true → seg.node t v = true

/-- Every lossless-asynchronous timing segment extends to a full lossless-asynchronous timing. -/
def TimingSegment.extendSync {k : ℕ} {V : Type u} {G : LabeledDigraph k V} {m : ℕ}
    (seg : TimingSegment G m) : Timing G where
  node t v := if h : t < m then seg.node ⟨t, h⟩ v else true
  edge t u v := if h : t < m then seg.edge ⟨t, h⟩ u v else true
  fair_node t _ := ⟨max (t + 1) m, by omega, by
    have h : ¬ (max (t + 1) m < m) := by omega
    simp [h]⟩
  fair_edge t _ _ _ := ⟨max (t + 1) m, by omega, by
    have h : ¬ (max (t + 1) m < m) := by omega
    simp [h]⟩

theorem TimingSegment.extendSync_isLossless {k : ℕ} {V : Type u} {G : LabeledDigraph k V} {m : ℕ}
    {seg : TimingSegment G m} (hseg : seg.IsLossless) : seg.extendSync.IsLossless := by
  rw [Timing.isLossless_iff]
  intro t u v hadj hedge
  change (if h : t < m then seg.node ⟨t, h⟩ v else true) = true
  change (if h : t < m then seg.edge ⟨t, h⟩ u v else true) = true at hedge
  by_cases h : t < m
  · simp only [h, ↓reduceDIte] at hedge ⊢
    exact hseg ⟨t, h⟩ u v hadj hedge
  · simp only [h, ↓reduceDIte]

/-- The enriched run segment `(ρ̂₀, ..., ρ̂_m)` starting from `init` and timed by `seg` (held
constant after step `m`). -/
noncomputable def DistributedAutomaton.enrichedRunSegment {k : ℕ} {Q : Type u} {V : Type v}
    [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) {m : ℕ}
    (seg : TimingSegment G m) (init : EnrichedConfig Q V) : ℕ → EnrichedConfig Q V
  | 0 => init
  | t + 1 =>
    if h : t < m then
      A.enrichedRunStep G (seg.node ⟨t, h⟩) (seg.edge ⟨t, h⟩)
        (A.enrichedRunSegment G seg init t)
    else
      A.enrichedRunSegment G seg init t

@[simp]
theorem DistributedAutomaton.enrichedRunSegment_zero {k : ℕ} {Q : Type u} {V : Type v}
    [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) {m : ℕ}
    (seg : TimingSegment G m) (init : EnrichedConfig Q V) :
    A.enrichedRunSegment G seg init 0 = init := by rfl

theorem DistributedAutomaton.enrichedRunSegment_succ_of_lt {k : ℕ} {Q : Type u} {V : Type v}
    [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) {m : ℕ}
    (seg : TimingSegment G m) (init : EnrichedConfig Q V) {t : ℕ} (ht : t < m) :
    A.enrichedRunSegment G seg init (t + 1) =
      A.enrichedRunStep G (seg.node ⟨t, ht⟩) (seg.edge ⟨t, ht⟩)
        (A.enrichedRunSegment G seg init t) := by
  simp [enrichedRunSegment, ht]

/-! ### The Auxiliary Relations `Advances` (`⇝`) and `Enables` (`⊢`) -/

namespace DistributedAutomaton

variable {k : ℕ} {Q : Type u}

/-- The trace-advancement relation `Φ ⇝ Φ'` on finite sets of traces (Section 5). -/
def Advances (A : DistributedAutomaton k Q) (Φ Φ' : Finset (NonemptySeq Q)) : Prop :=
  (∀ π ∈ Φ, A.IsTrace π) ∧
  (∀ π' ∈ Φ', A.IsTrace π') ∧
  (∀ π ∈ Φ, ∃ p : Q, π.pushlast p ∈ Φ') ∧
  (∀ π' ∈ Φ', ∃ π ∈ Φ, π' = π.pushlast π'.last)

theorem advances_iff (A : DistributedAutomaton k Q) (Φ Φ' : Finset (NonemptySeq Q)) :
    A.Advances Φ Φ' ↔
      (∀ π ∈ Φ, A.IsTrace π) ∧
      (∀ π' ∈ Φ', A.IsTrace π') ∧
      (∀ π ∈ Φ, ∃ p : Q, π.pushlast p ∈ Φ') ∧
      (∀ π' ∈ Φ', ∃ π ∈ Φ, π' = π.pushlast π'.last) := by rfl

/-- The inductive enabling relation `Φ ⊢ σ` between finite sets of neighbor traces and a node
trace (Section 5). -/
inductive Enables (A : DistributedAutomaton k Q) :
    Finset (NonemptySeq Q) → NonemptySeq Q → Prop
  /-- Base case: singleton neighbor traces `N` enable `q.pushlast(δ(q, N))`. -/
  | base (q : Q) (N : Finset Q) (Φ : Finset (NonemptySeq Q))
      (hΦ : ∀ s : NonemptySeq Q, s ∈ Φ ↔ ∃ p ∈ N, s = NonemptySeq.singleton p) :
      Enables A Φ ((NonemptySeq.singleton q).pushlast (A.trans q N))
  /-- Inductive step: if `Φ ⊢ σ` and `Φ ⇝ Φ'`, then `Φ' ⊢ σ.pushlast(δ(σ.last, last(Φ')))`. -/
  | step {Φ Φ' : Finset (NonemptySeq Q)} {σ : NonemptySeq Q}
      (hEn : Enables A Φ σ) (hAdv : A.Advances Φ Φ')
      (N' : Finset Q) (hN' : ∀ p : Q, p ∈ N' ↔ ∃ π' ∈ Φ', π'.last = p) :
      Enables A Φ' (σ.pushlast (A.trans σ.last N'))

theorem enables_isTrace_left {A : DistributedAutomaton k Q} {Φ : Finset (NonemptySeq Q)}
    {σ : NonemptySeq Q} (h : A.Enables Φ σ) : ∀ π ∈ Φ, A.IsTrace π := by
  cases h with
  | base q N Φ hΦ =>
    intro π hπ
    obtain ⟨p, _, rfl⟩ := (hΦ π).mp hπ
    exact A.isTrace_singleton p
  | step _ hAdv _ _ =>
    exact hAdv.2.1

theorem enables_isTrace_right {A : DistributedAutomaton k Q} {Φ : Finset (NonemptySeq Q)}
    {σ : NonemptySeq Q} (h : A.Enables Φ σ) : A.IsTrace σ := by
  induction h with
  | base q N Φ _ =>
    simpa [NonemptySeq.last_singleton] using
      A.isTrace_pushlast_of_trans (A.isTrace_singleton q) N
  | step _ _ N' _ ih =>
    exact A.isTrace_pushlast_of_trans ih N'

/-- Over a finite type `Q`, there are only finitely many nonempty sequences of length `≤ B`. -/
private theorem finite_nonemptySeq_length_le [Finite Q] (B : ℕ) :
    { s : NonemptySeq Q | s.length ≤ B }.Finite := by
  have hsub : NonemptySeq.toList '' { s : NonemptySeq Q | s.length ≤ B } ⊆
      ⋃ n : Fin (B + 1), Set.range (List.ofFn : (Fin n.1 → Q) → List Q) := by
    rintro _ ⟨s, hs, rfl⟩
    have hlen : s.toList.length ≤ B := by
      rw [NonemptySeq.toList_length]
      exact hs
    refine Set.mem_iUnion.mpr ⟨⟨s.toList.length, Nat.lt_succ_of_le hlen⟩,
      ⟨fun i ↦ s.toList.get i, List.ofFn_get s.toList⟩⟩
  exact ((Set.finite_iUnion fun _ ↦ Set.finite_range _).subset hsub).of_finite_image
    NonemptySeq.toList_injective.injOn

private theorem enrichedRun_node_length_le [Finite Q] {V : Type v} (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (u : V) :
    ((A.enrichedRun G T t).node u).length ≤ t + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [enrichedRun_node_succ]
    exact le_trans (NonemptySeq.length_pushlast_le_succ _ _) (Nat.succ_le_succ ih)

/-- In a synchronous enriched run on `G`, the set of traces of incoming neighbors of `v` at time
`t` always enables `v`'s trace at time `t + 1` (Section 5, proof of Proposition 5). -/
theorem enables_syncRun [Finite Q] {V : Type v} (A : DistributedAutomaton k Q)
    (G : LabeledDigraph k V) (t : ℕ) (v : V) (Φ : Finset (NonemptySeq Q))
    (hΦ : ∀ π : NonemptySeq Q, π ∈ Φ ↔
      ∃ u : V, G.graph.Adj u v ∧ (A.enrichedRun G (Timing.sync G) t).node u = π) :
    A.Enables Φ ((A.enrichedRun G (Timing.sync G) (t + 1)).node v) := by
  classical
  induction t generalizing Φ with
  | zero =>
    let N : Finset Q := incomingFirstStates G (A.syncRun G 0) v
    have hΦ_eq : ∀ s : NonemptySeq Q, s ∈ Φ ↔ ∃ p ∈ N, s = NonemptySeq.singleton p := by
      intro s
      rw [hΦ s]
      simp only [N, mem_incomingFirstStates, A.syncRun_edge, NonemptySeq.first_singleton,
        enrichedRun_zero, initEnrichedConfig_node]
      simp only [A.syncRun_eq_run, A.run_zero_node]
      constructor
      · rintro ⟨u, hadj, rfl⟩
        exact ⟨A.init (G.label u), ⟨u, hadj, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨u, hadj, hp⟩, rfl⟩
        exact ⟨u, hadj, congrArg NonemptySeq.singleton hp⟩
    have hnode : (A.enrichedRun G (Timing.sync G) 1).node v =
        (NonemptySeq.singleton (A.init (G.label v))).pushlast (A.trans (A.init (G.label v)) N) :=
      by
      rw [enrichedRun_node_succ, enrichedRun_zero, initEnrichedConfig_node,
        ← A.syncRun_eq_run G 1, A.syncRun_succ_node G 0 v]
      have h0 : (A.syncRun G 0).node v = A.init (G.label v) := by
        rw [A.syncRun_eq_run G 0, A.run_zero_node]
      rw [h0]
    rw [hnode]
    exact Enables.base (A.init (G.label v)) N Φ hΦ_eq
  | succ t ih =>
    have hfin_prev :
        { π : NonemptySeq Q |
          ∃ u : V, G.graph.Adj u v ∧ (A.enrichedRun G (Timing.sync G) t).node u = π }.Finite := by
      refine (finite_nonemptySeq_length_le (Q := Q) (t + 1)).subset ?_
      rintro π ⟨u, _, rfl⟩
      exact A.enrichedRun_node_length_le G (Timing.sync G) t u
    let Φ_prev : Finset (NonemptySeq Q) := hfin_prev.toFinset
    have hΦ_prev : ∀ π : NonemptySeq Q, π ∈ Φ_prev ↔
        ∃ u : V, G.graph.Adj u v ∧ (A.enrichedRun G (Timing.sync G) t).node u = π := by
      intro π; simp [Φ_prev]
    have hEn_prev := ih Φ_prev hΦ_prev
    have hAdv : A.Advances Φ_prev Φ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro π hπ
        obtain ⟨u, _, rfl⟩ := (hΦ_prev π).mp hπ
        exact A.enrichedRun_node_isTrace G (Timing.sync G) t u
      · intro π' hπ'
        obtain ⟨u, _, rfl⟩ := (hΦ π').mp hπ'
        exact A.enrichedRun_node_isTrace G (Timing.sync G) (t + 1) u
      · intro π hπ
        obtain ⟨u, hadj, rfl⟩ := (hΦ_prev π).mp hπ
        refine ⟨(A.run G (Timing.sync G) (t + 1)).node u, (hΦ _).mpr ⟨u, hadj, ?_⟩⟩
        exact A.enrichedRun_node_succ G (Timing.sync G) t u
      · intro π' hπ'
        obtain ⟨u, hadj, rfl⟩ := (hΦ π').mp hπ'
        refine ⟨(A.enrichedRun G (Timing.sync G) t).node u, (hΦ_prev _).mpr ⟨u, hadj, rfl⟩, ?_⟩
        rw [A.enrichedRun_node_succ G (Timing.sync G) t u, NonemptySeq.last_pushlast]
    let N' : Finset Q := incomingFirstStates G (A.syncRun G (t + 1)) v
    have hN' : ∀ p : Q, p ∈ N' ↔ ∃ π' ∈ Φ, π'.last = p := by
      intro p
      simp only [N', mem_incomingFirstStates, A.syncRun_edge, NonemptySeq.first_singleton]
      simp only [A.syncRun_eq_run]
      constructor
      · rintro ⟨u, hadj, rfl⟩
        refine ⟨(A.enrichedRun G (Timing.sync G) (t + 1)).node u, (hΦ _).mpr ⟨u, hadj, rfl⟩, ?_⟩
        exact A.enrichedRun_node_last G (Timing.sync G) (t + 1) u
      · rintro ⟨π', hπ', rfl⟩
        obtain ⟨u, hadj, rfl⟩ := (hΦ π').mp hπ'
        exact ⟨u, hadj, (A.enrichedRun_node_last G (Timing.sync G) (t + 1) u).symm⟩
    have hnode : (A.enrichedRun G (Timing.sync G) (t + 2)).node v =
        ((A.enrichedRun G (Timing.sync G) (t + 1)).node v).pushlast
          (A.trans ((A.enrichedRun G (Timing.sync G) (t + 1)).node v).last N') := by
      rw [A.enrichedRun_node_succ G (Timing.sync G) (t + 1) v,
        A.enrichedRun_node_last G (Timing.sync G) (t + 1) v,
        ← A.syncRun_eq_run G (t + 2), A.syncRun_succ_node G (t + 1) v]
      have ht1 : (A.syncRun G (t + 1)).node v = (A.run G (Timing.sync G) (t + 1)).node v := by
        rw [A.syncRun_eq_run G (t + 1)]
      rw [ht1]
    rw [hnode]
    exact Enables.step hEn_prev hAdv N' hN'

end DistributedAutomaton

/-! ### Star Digraphs and Lemma 4 (`lem:enables-relation`) -/

/-- Star digraph with leaf set `U` and center `none`, whose directed edges are `(some u, none)`
for `u : U`. -/
def starDigraph {k : ℕ} (U : Type u) (lab : Option U → Fin k → Bool) :
    LabeledDigraph k (Option U) where
  graph := ⟨fun a b ↦ (∃ u : U, a = some u) ∧ b = none⟩
  label := lab

theorem starDigraph_adj_iff {k : ℕ} (U : Type u) (lab : Option U → Fin k → Bool)
    (a b : Option U) :
    (starDigraph U lab).graph.Adj a b ↔ (∃ u : U, a = some u) ∧ b = none := by rfl

/-- Leaf index type `Σ π ∈ Φ, Fin (n π)` for the star digraph of Lemma 4. -/
abbrev StarLeaf {Q : Type u} (Φ : Finset (NonemptySeq Q))
    (n : { π // π ∈ Φ } → ℕ) : Type u :=
  Σ π : { π // π ∈ Φ }, Fin (n π)

/-- Enriched run segments transport along isomorphisms of star leaf types. -/
private theorem star_enrichedRunSegment_map {k : ℕ} {Q : Type u} [Finite Q]
    {U₁ : Type*} {U₂ : Type*} (A : DistributedAutomaton k Q) (e : U₁ ≃ U₂)
    (lab₂ : Option U₂ → Fin k → Bool) {m : ℕ}
    (seg₁ : TimingSegment (starDigraph U₁ (fun x ↦ lab₂ (x.map e))) m)
    (c₀₁ : EnrichedConfig Q (Option U₁)) (c₀₂ : EnrichedConfig Q (Option U₂))
    (hnode₀ : ∀ x : Option U₁, c₀₂.node (x.map e) = c₀₁.node x)
    (hedge₀ : ∀ u : U₁, c₀₂.edge (some (e u)) none = c₀₁.edge (some u) none) :
    let seg₂ : TimingSegment (starDigraph U₂ lab₂) m :=
      { node := fun t y ↦ seg₁.node t (y.map e.symm)
        edge := fun t y₁ y₂ ↦ seg₁.edge t (y₁.map e.symm) (y₂.map e.symm) }
    ∀ t ≤ m,
      (∀ x : Option U₁,
        (A.enrichedRunSegment (starDigraph U₂ lab₂) seg₂ c₀₂ t).node (x.map e) =
          (A.enrichedRunSegment (starDigraph U₁ (fun x ↦ lab₂ (x.map e))) seg₁ c₀₁ t).node x) ∧
      (∀ u : U₁,
        (A.enrichedRunSegment (starDigraph U₂ lab₂) seg₂ c₀₂ t).edge (some (e u)) none =
          (A.enrichedRunSegment (starDigraph U₁ (fun x ↦ lab₂ (x.map e))) seg₁ c₀₁ t).edge
            (some u) none) := by
  intro seg₂ t ht
  let G₁ := starDigraph U₁ (fun x ↦ lab₂ (x.map e))
  let G₂ := starDigraph U₂ lab₂
  induction t with
  | zero => exact ⟨hnode₀, hedge₀⟩
  | succ t ih =>
    have hlt : t < m := Nat.lt_of_succ_le ht
    obtain ⟨ihN, ihE⟩ := ih (Nat.le_of_lt hlt)
    let r₁ := A.enrichedRunSegment G₁ seg₁ c₀₁ t
    let r₂ := A.enrichedRunSegment G₂ seg₂ c₀₂ t
    have hin : ∀ x : Option U₁,
        incomingFirstStates G₂ r₂.toConfig (x.map e) = incomingFirstStates G₁ r₁.toConfig x := by
      intro x
      ext q
      simp only [mem_incomingFirstStates, EnrichedConfig.toConfig_edge]
      cases x with
      | some u =>
        simp [G₁, G₂, starDigraph]
      | none =>
        simp only [Option.map_none, G₁, G₂, starDigraph]
        constructor
        · rintro ⟨a, ⟨⟨u₂, rfl⟩, _⟩, hq⟩
          refine ⟨some (e.symm u₂), ⟨⟨e.symm u₂, rfl⟩, trivial⟩, ?_⟩
          have heq := ihE (e.symm u₂)
          simp only [Equiv.apply_symm_apply] at heq
          rwa [← heq]
        · rintro ⟨a, ⟨⟨u₁, rfl⟩, _⟩, hq⟩
          exact ⟨some (e u₁), ⟨⟨e u₁, rfl⟩, trivial⟩, by rw [ihE u₁, hq]⟩
    have hNode : ∀ x : Option U₁,
        (A.enrichedRunSegment G₂ seg₂ c₀₂ (t + 1)).node (x.map e) =
          (A.enrichedRunSegment G₁ seg₁ c₀₁ (t + 1)).node x := by
      intro x
      rw [A.enrichedRunSegment_succ_of_lt G₂ seg₂ c₀₂ hlt,
        A.enrichedRunSegment_succ_of_lt G₁ seg₁ c₀₁ hlt]
      have hsymm : (x.map e).map e.symm = x := by
        cases x <;> simp
      cases hact : seg₁.node ⟨t, hlt⟩ x with
      | false =>
        have hact₂ : seg₂.node ⟨t, hlt⟩ (x.map e) = false := by
          simp only [seg₂, hsymm, hact]
        rw [A.enrichedRunStep_node_false G₂ hact₂, A.enrichedRunStep_node_false G₁ hact]
        exact ihN x
      | true =>
        have hact₂ : seg₂.node ⟨t, hlt⟩ (x.map e) = true := by
          simp only [seg₂, hsymm, hact]
        rw [A.enrichedRunStep_node_true G₂ hact₂, A.enrichedRunStep_node_true G₁ hact]
        change (r₂.node (x.map e)).pushlast
            (A.trans (r₂.node (x.map e)).last (incomingFirstStates G₂ r₂.toConfig (x.map e))) =
          (r₁.node x).pushlast (A.trans (r₁.node x).last (incomingFirstStates G₁ r₁.toConfig x))
        rw [ihN x, hin x]
    refine ⟨hNode, ?_⟩
    intro u
    rw [A.enrichedRunSegment_succ_of_lt G₂ seg₂ c₀₂ hlt,
      A.enrichedRunSegment_succ_of_lt G₁ seg₁ c₀₁ hlt]
    have hsymmU : (Option.some (e u)).map e.symm = some u := by simp
    cases hedge : seg₁.edge ⟨t, hlt⟩ (some u) none with
    | false =>
      have hedge₂ : seg₂.edge ⟨t, hlt⟩ (some (e u)) none = false := by
        simp only [seg₂, hsymmU, Option.map_none, hedge]
      rw [A.enrichedRunStep_edge_false G₂ hedge₂, A.enrichedRunStep_edge_false G₁ hedge]
      have hNu := hNode (some u)
      rw [A.enrichedRunSegment_succ_of_lt G₂ seg₂ c₀₂ hlt,
        A.enrichedRunSegment_succ_of_lt G₁ seg₁ c₀₁ hlt] at hNu
      simp only [Option.map_some] at hNu
      rw [ihE u, hNu]
    | true =>
      have hedge₂ : seg₂.edge ⟨t, hlt⟩ (some (e u)) none = true := by
        simp only [seg₂, hsymmU, Option.map_none, hedge]
      rw [A.enrichedRunStep_edge_true G₂ hedge₂, A.enrichedRunStep_edge_true G₁ hedge]
      have hNu := hNode (some u)
      rw [A.enrichedRunSegment_succ_of_lt G₂ seg₂ c₀₂ hlt,
        A.enrichedRunSegment_succ_of_lt G₁ seg₁ c₀₁ hlt] at hNu
      simp only [Option.map_some] at hNu
      rw [ihE u, hNu]

/-- Core step of the inductive proof of Lemma 4 on a fixed leaf type `U`: extending every leaf
trace `π u` by one state `p u` extends the center's timing segment by one step to produce
`σ.pushlast(δ(σ.last, N'))`. -/
private theorem star_pushlast_step {k : ℕ} {Q : Type u} [Finite Q] {U : Type v}
    (A : DistributedAutomaton k Q) (lab : Option U → Fin k → Bool)
    (π : U → NonemptySeq Q) (p : U → Q) (σ : NonemptySeq Q)
    (N' : Finset Q) (hN' : ∀ q : Q, q ∈ N' ↔ ∃ u : U, p u = q)
    {len : ℕ} (hlen : 1 ≤ len) (seg : TimingSegment (starDigraph U lab) len)
    (hnodeU : ∀ (t : Fin len) (u : U), seg.node t (some u) = false)
    (hnodeV : ∀ t : Fin len, seg.node t none = true)
    (c₀ c₀' : EnrichedConfig Q (Option U))
    (hc₀_u : ∀ u : U, c₀.node (some u) = π u)
    (hc₀_e : ∀ u : U, c₀.edge (some u) none = π u)
    (hc₀_v : c₀.node none = NonemptySeq.singleton σ.first)
    (hc₀'_u : ∀ u : U, c₀'.node (some u) = (π u).pushlast (p u))
    (hc₀'_e : ∀ u : U, c₀'.edge (some u) none = (π u).pushlast (p u))
    (hc₀'_v : c₀'.node none = NonemptySeq.singleton σ.first)
    (hend_e : ∀ u : U,
      (A.enrichedRunSegment (starDigraph U lab) seg c₀ (len - 1)).edge (some u) none =
        NonemptySeq.singleton (π u).last)
    (hend_v : (A.enrichedRunSegment (starDigraph U lab) seg c₀ len).node none = σ) :
    ∃ seg' : TimingSegment (starDigraph U lab) (len + 1),
      seg'.IsLossless ∧
      (∀ (t : Fin (len + 1)) (u : U), seg'.node t (some u) = false) ∧
      (∀ t : Fin (len + 1), seg'.node t none = true) ∧
      (∀ u : U,
        (A.enrichedRunSegment (starDigraph U lab) seg' c₀' len).edge (some u) none =
          NonemptySeq.singleton (p u)) ∧
      (A.enrichedRunSegment (starDigraph U lab) seg' c₀' (len + 1)).node none =
        σ.pushlast (A.trans σ.last N') := by
  classical
  let G := starDigraph U lab
  let ρ := A.enrichedRunSegment G seg c₀
  -- Basic invariants of `ρ` along `0 ≤ t ≤ len`.
  have hρ_inv : ∀ t ≤ len, ∀ u : U,
      (ρ t).node (some u) = π u ∧ ((ρ t).edge (some u) none).last = (π u).last := by
    intro t ht u
    induction t with
    | zero =>
      simp only [ρ, DistributedAutomaton.enrichedRunSegment_zero]
      exact ⟨hc₀_u u, by rw [hc₀_e u]⟩
    | succ t ih =>
      have hlt : t < len := Nat.lt_of_succ_le ht
      obtain ⟨ihN, ihL⟩ := ih (Nat.le_of_lt hlt)
      have hnode_eq : (ρ (t + 1)).node (some u) = π u := by
        simp only [ρ]
        rw [A.enrichedRunSegment_succ_of_lt G seg c₀ hlt,
          A.enrichedRunStep_node_false G (hnodeU ⟨t, hlt⟩ u)]
        exact ihN
      refine ⟨hnode_eq, ?_⟩
      simp only [ρ]
      rw [A.enrichedRunSegment_succ_of_lt G seg c₀ hlt]
      cases hedge : seg.edge ⟨t, hlt⟩ (some u) none with
      | false =>
        rw [A.enrichedRunStep_edge_false G hedge]
        have hN : (A.enrichedRunStep G (seg.node ⟨t, hlt⟩) (seg.edge ⟨t, hlt⟩) (ρ t)).node
            (some u) = π u := by
          rw [A.enrichedRunStep_node_false G (hnodeU ⟨t, hlt⟩ u)]; exact ihN
        rw [hN, NonemptySeq.last_pushlast]
      | true =>
        rw [A.enrichedRunStep_edge_true G hedge]
        have hN : (A.enrichedRunStep G (seg.node ⟨t, hlt⟩) (seg.edge ⟨t, hlt⟩) (ρ t)).node
            (some u) = π u := by
          rw [A.enrichedRunStep_node_false G (hnodeU ⟨t, hlt⟩ u)]; exact ihN
        rw [hN, NonemptySeq.last_popfirst, NonemptySeq.last_pushlast]
  -- Construct modified timing segment `seg'` of length `len + 1`.
  let seg' : TimingSegment G (len + 1) :=
    { node := fun _ x ↦ match x with | none => true | some _ => false
      edge := fun t a b ↦
        if h1 : t.val + 1 < len then
          if ((ρ t.val).edge a b).length = 1 then false
          else seg.edge ⟨t.val, by omega⟩ a b
        else if t.val + 1 = len then
          true
        else
          false }
  let ρ' := A.enrichedRunSegment G seg' c₀'
  have hseg'_loss : seg'.IsLossless := by
    intro t a b hadj _
    rcases hadj with ⟨_, rfl⟩
    rfl
  have hseg'_u : ∀ (t : Fin (len + 1)) (u : U), seg'.node t (some u) = false := fun _ _ ↦ rfl
  have hseg'_v : ∀ t : Fin (len + 1), seg'.node t none = true := fun _ ↦ rfl
  -- Main invariant for `0 ≤ t ≤ len - 1`.
  have hmain : ∀ t ≤ len - 1,
      (∀ u : U, (ρ' t).node (some u) = (π u).pushlast (p u)) ∧
      (∀ u : U, (ρ' t).edge (some u) none = ((ρ t).edge (some u) none).pushlast (p u)) ∧
      (ρ' t).node none = (ρ t).node none := by
    intro t ht
    induction t with
    | zero =>
      simp only [ρ, ρ', DistributedAutomaton.enrichedRunSegment_zero]
      exact ⟨hc₀'_u, fun u ↦ by rw [hc₀'_e u, hc₀_e u], by rw [hc₀'_v, hc₀_v]⟩
    | succ t ih =>
      have hlt_sub : t + 1 < len := by omega
      have hlt : t < len := by omega
      have hlt' : t < len + 1 := by omega
      obtain ⟨ihU, ihE, ihV⟩ := ih (by omega)
      have hU_next : ∀ u : U, (ρ' (t + 1)).node (some u) = (π u).pushlast (p u) := by
        intro u
        simp only [ρ']
        rw [A.enrichedRunSegment_succ_of_lt G seg' c₀' hlt',
          A.enrichedRunStep_node_false G (hseg'_u ⟨t, hlt'⟩ u)]
        exact ihU u
      have hin_eq : incomingFirstStates G (ρ' t).toConfig none =
          incomingFirstStates G (ρ t).toConfig none := by
        ext q
        simp only [mem_incomingFirstStates, EnrichedConfig.toConfig_edge, G, starDigraph]
        constructor
        · rintro ⟨a, ⟨⟨u, rfl⟩, _⟩, hq⟩
          refine ⟨some u, ⟨⟨u, rfl⟩, trivial⟩, ?_⟩
          rw [ihE u, NonemptySeq.first_pushlast] at hq
          exact hq
        · rintro ⟨a, ⟨⟨u, rfl⟩, _⟩, hq⟩
          refine ⟨some u, ⟨⟨u, rfl⟩, trivial⟩, ?_⟩
          rw [ihE u, NonemptySeq.first_pushlast, hq]
      have hV_next : (ρ' (t + 1)).node none = (ρ (t + 1)).node none := by
        simp only [ρ', ρ]
        rw [A.enrichedRunSegment_succ_of_lt G seg' c₀' hlt',
          A.enrichedRunStep_node_true G (hseg'_v ⟨t, hlt'⟩),
          A.enrichedRunSegment_succ_of_lt G seg c₀ hlt,
          A.enrichedRunStep_node_true G (hnodeV ⟨t, hlt⟩)]
        change ((ρ' t).node none).pushlast
            (A.trans ((ρ' t).node none).last (incomingFirstStates G (ρ' t).toConfig none)) =
          ((ρ t).node none).pushlast
            (A.trans ((ρ t).node none).last (incomingFirstStates G (ρ t).toConfig none))
        rw [ihV, hin_eq]
      refine ⟨hU_next, ?_, hV_next⟩
      intro u
      have hρ_last := (hρ_inv t (by omega) u).2
      have hρ_node_next := (hρ_inv (t + 1) (by omega) u).1
      have hρ_push : ((ρ t).edge (some u) none).pushlast ((ρ (t + 1)).node (some u)).last =
          (ρ t).edge (some u) none := by
        rw [hρ_node_next, NonemptySeq.pushlast_eq_self hρ_last]
      have hρ'_push : ((ρ' t).edge (some u) none).pushlast ((ρ' (t + 1)).node (some u)).last =
          ((ρ t).edge (some u) none).pushlast (p u) := by
        rw [ihE u, hU_next u, NonemptySeq.last_pushlast, NonemptySeq.pushlast_eq_self (by simp)]
      have hstep_ρ : A.enrichedRunStep G (seg.node ⟨t, hlt⟩) (seg.edge ⟨t, hlt⟩) (ρ t) =
          ρ (t + 1) := (A.enrichedRunSegment_succ_of_lt G seg c₀ hlt).symm
      have hstep_ρ' : A.enrichedRunStep G (seg'.node ⟨t, hlt'⟩) (seg'.edge ⟨t, hlt'⟩) (ρ' t) =
          ρ' (t + 1) := (A.enrichedRunSegment_succ_of_lt G seg' c₀' hlt').symm
      by_cases hlen1 : ((ρ t).edge (some u) none).length = 1
      · have hedge' : seg'.edge ⟨t, hlt'⟩ (some u) none = false := by
          simp only [seg', hlt_sub, ↓reduceDIte, hlen1, ↓reduceIte]
        have hLHS : (ρ' (t + 1)).edge (some u) none = ((ρ t).edge (some u) none).pushlast (p u) :=
          by
          rw [← hstep_ρ', A.enrichedRunStep_edge_false G hedge', hstep_ρ']
          exact hρ'_push
        have hRHS : (ρ (t + 1)).edge (some u) none = (ρ t).edge (some u) none := by
          rw [← hstep_ρ]
          cases hse : seg.edge ⟨t, hlt⟩ (some u) none with
          | false =>
            rw [A.enrichedRunStep_edge_false G hse, hstep_ρ]
            exact hρ_push
          | true =>
            rw [A.enrichedRunStep_edge_true G hse, hstep_ρ, hρ_push,
              NonemptySeq.popfirst_of_length_eq_one hlen1]
        rw [hLHS, hRHS]
      · have hge2 : 2 ≤ ((ρ t).edge (some u) none).length := by
          have := NonemptySeq.length_pos ((ρ t).edge (some u) none)
          omega
        have hedge_eq : seg'.edge ⟨t, hlt'⟩ (some u) none = seg.edge ⟨t, hlt⟩ (some u) none := by
          simp only [seg', hlt_sub, ↓reduceDIte, hlen1, ↓reduceIte]
        cases hse : seg.edge ⟨t, hlt⟩ (some u) none with
        | false =>
          have hse' : seg'.edge ⟨t, hlt'⟩ (some u) none = false := hedge_eq.trans hse
          rw [← hstep_ρ', A.enrichedRunStep_edge_false G hse', hstep_ρ',
            ← hstep_ρ, A.enrichedRunStep_edge_false G hse, hstep_ρ, hρ'_push, hρ_push]
        | true =>
          have hse' : seg'.edge ⟨t, hlt'⟩ (some u) none = true := hedge_eq.trans hse
          rw [← hstep_ρ', A.enrichedRunStep_edge_true G hse', hstep_ρ',
            ← hstep_ρ, A.enrichedRunStep_edge_true G hse, hstep_ρ, hρ'_push, hρ_push,
            NonemptySeq.pushlast_popfirst_comm hge2 (p u)]
  -- Step `len - 1 → len`: buffers pop to `singleton (p u)` and `none` reaches `σ`.
  obtain ⟨hU_m1, hE_m1, hV_m1⟩ := hmain (len - 1) le_rfl
  have hlen_eq : (len - 1) + 1 = len := by omega
  have hm1_lt : len - 1 < len := by omega
  have hm1_lt' : len - 1 < len + 1 := by omega
  have hstep_m1' :
      A.enrichedRunStep G (seg'.node ⟨len - 1, hm1_lt'⟩) (seg'.edge ⟨len - 1, hm1_lt'⟩)
        (ρ' (len - 1)) = ρ' len := by
    have h := A.enrichedRunSegment_succ_of_lt G seg' c₀' hm1_lt'
    rw [hlen_eq] at h
    exact h.symm
  have hU_len : ∀ u : U, (ρ' len).node (some u) = (π u).pushlast (p u) := by
    intro u
    rw [← hstep_m1', A.enrichedRunStep_node_false G (hseg'_u ⟨len - 1, hm1_lt'⟩ u)]
    exact hU_m1 u
  have hE_len : ∀ u : U, (ρ' len).edge (some u) none = NonemptySeq.singleton (p u) := by
    intro u
    have hedge_m1 : seg'.edge ⟨len - 1, hm1_lt'⟩ (some u) none = true := by
      simp only [seg', hlen_eq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    rw [← hstep_m1', A.enrichedRunStep_edge_true G hedge_m1, hstep_m1', hE_m1 u, hend_e u,
      hU_len u, NonemptySeq.last_pushlast, NonemptySeq.pushlast_eq_self (by simp),
      NonemptySeq.popfirst_pushlast_singleton]
  have hV_len : (ρ' len).node none = σ := by
    have hin_m1 : incomingFirstStates G (ρ' (len - 1)).toConfig none =
        incomingFirstStates G (ρ (len - 1)).toConfig none := by
      ext q
      simp only [mem_incomingFirstStates, EnrichedConfig.toConfig_edge, G, starDigraph]
      constructor
      · rintro ⟨a, ⟨⟨u, rfl⟩, _⟩, hq⟩
        refine ⟨some u, ⟨⟨u, rfl⟩, trivial⟩, ?_⟩
        rw [hE_m1 u, NonemptySeq.first_pushlast] at hq
        exact hq
      · rintro ⟨a, ⟨⟨u, rfl⟩, _⟩, hq⟩
        refine ⟨some u, ⟨⟨u, rfl⟩, trivial⟩, ?_⟩
        rw [hE_m1 u, NonemptySeq.first_pushlast, hq]
    rw [← hstep_m1', A.enrichedRunStep_node_true G (hseg'_v ⟨len - 1, hm1_lt'⟩)]
    have hρ_len : (ρ len).node none = σ := hend_v
    rw [← hlen_eq] at hρ_len
    simp only [ρ] at hρ_len
    rw [A.enrichedRunSegment_succ_of_lt G seg c₀ hm1_lt,
      A.enrichedRunStep_node_true G (hnodeV ⟨len - 1, hm1_lt⟩)] at hρ_len
    rw [hV_m1, hin_m1]
    exact hρ_len
  -- Step `len → len + 1`: `none` reads `N'` and transitions to `σ.pushlast(δ(σ.last, N'))`.
  have hV_final : (ρ' (len + 1)).node none = σ.pushlast (A.trans σ.last N') := by
    have hin_len : incomingFirstStates G (ρ' len).toConfig none = N' := by
      ext q
      rw [mem_incomingFirstStates, hN' q]
      simp only [EnrichedConfig.toConfig_edge, G, starDigraph]
      constructor
      · rintro ⟨a, ⟨⟨u, rfl⟩, _⟩, hq⟩
        rw [hE_len u, NonemptySeq.first_singleton] at hq
        exact ⟨u, hq⟩
      · rintro ⟨u, rfl⟩
        exact ⟨some u, ⟨⟨u, rfl⟩, trivial⟩, by rw [hE_len u, NonemptySeq.first_singleton]⟩
    simp only [ρ']
    rw [A.enrichedRunSegment_succ_of_lt G seg' c₀' (Nat.lt_succ_self len),
      A.enrichedRunStep_node_true G (hseg'_v ⟨len, Nat.lt_succ_self len⟩)]
    change ((ρ' len).node none).pushlast
        (A.trans ((ρ' len).node none).last (incomingFirstStates G (ρ' len).toConfig none)) = _
    rw [hV_len, hin_len]
  exact ⟨seg', hseg'_loss, hseg'_u, hseg'_v, hE_len, hV_final⟩

/-- Lemma 4 (`lem:enables-relation`): for every trace `σ` and finite set of traces `Φ` with
`Φ ⊢ σ`, there exist positive lower bounds `m : Φ → ℕ` (`1 ≤ m π`) such that for any
multiplicities `n ≥ m` on the star digraph `starDigraph (StarLeaf Φ n) lab`, starting from
`c₀(u_i^j) = c₀(u_i^j, v) = π_i` and `c₀(v) = [σ.first]`, there is a nonempty lossless-asynchronous
timing segment `seg` of length `len ≥ 1` with leaves inactive and center active throughout,
reaching `ρ̂_{len-1}(u_i^j, v) = [π_i.last]` and `ρ̂_{len}(v) = σ`. -/
theorem enables_relation {k : ℕ} {Q : Type u} [Finite Q]
    (A : DistributedAutomaton k Q) {Φ : Finset (NonemptySeq Q)} {σ : NonemptySeq Q}
    (hEn : A.Enables Φ σ) :
    ∃ m : { π // π ∈ Φ } → ℕ, (∀ π, 1 ≤ m π) ∧
      ∀ (n : { π // π ∈ Φ } → ℕ), (∀ π, m π ≤ n π) →
        ∀ (lab : Option (StarLeaf Φ n) → Fin k → Bool)
          (c₀ : EnrichedConfig Q (Option (StarLeaf Φ n))),
          (∀ p : StarLeaf Φ n, c₀.node (some p) = p.1.1) →
          (∀ p : StarLeaf Φ n, c₀.edge (some p) none = p.1.1) →
          c₀.node none = NonemptySeq.singleton σ.first →
          ∃ (len : ℕ) (seg : TimingSegment (starDigraph (StarLeaf Φ n) lab) len),
            1 ≤ len ∧ seg.IsLossless ∧
            (∀ (t : Fin len) (p : StarLeaf Φ n), seg.node t (some p) = false) ∧
            (∀ t : Fin len, seg.node t none = true) ∧
            (∀ p : StarLeaf Φ n,
              (A.enrichedRunSegment (starDigraph (StarLeaf Φ n) lab) seg c₀ (len - 1)).edge
                (some p) none = NonemptySeq.singleton p.1.1.last) ∧
            (A.enrichedRunSegment (starDigraph (StarLeaf Φ n) lab) seg c₀ len).node none = σ := by
  classical
  induction hEn with
  | base q N Φ hΦ =>
    refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun n hn lab c₀ hc_u hc_e hc_v ↦ ?_⟩
    let G := starDigraph (StarLeaf Φ n) lab
    let seg : TimingSegment G 1 :=
      { node := fun _ x ↦ match x with | none => true | some _ => false
        edge := fun _ _ _ ↦ false }
    refine ⟨1, seg, le_rfl, ?_, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
    · intro t a b hadj _
      rcases hadj with ⟨_, rfl⟩
      rfl
    · intro p
      simp only [Nat.sub_self, DistributedAutomaton.enrichedRunSegment_zero, hc_e p]
      obtain ⟨r, _, hr⟩ := (hΦ p.1.1).mp p.1.2
      rw [hr, NonemptySeq.last_singleton]
    · rw [A.enrichedRunSegment_succ_of_lt G seg c₀ (Nat.zero_lt_one),
        A.enrichedRunStep_node_true G (by rfl : seg.node ⟨0, Nat.zero_lt_one⟩ none = true)]
      simp only [DistributedAutomaton.enrichedRunSegment_zero, hc_v, NonemptySeq.first_pushlast,
        NonemptySeq.first_singleton, NonemptySeq.last_singleton]
      have hin : incomingFirstStates G c₀.toConfig none = N := by
        ext r
        rw [mem_incomingFirstStates]
        simp only [EnrichedConfig.toConfig_edge, G, starDigraph]
        constructor
        · rintro ⟨a, ⟨⟨p, rfl⟩, _⟩, hr⟩
          rw [hc_e p] at hr
          obtain ⟨r', hr'N, hr'eq⟩ := (hΦ p.1.1).mp p.1.2
          rw [hr'eq, NonemptySeq.first_singleton] at hr
          exact hr ▸ hr'N
        · intro hr
          have hmem : NonemptySeq.singleton r ∈ Φ := (hΦ _).mpr ⟨r, hr, rfl⟩
          let πr : { π // π ∈ Φ } := ⟨NonemptySeq.singleton r, hmem⟩
          have hpos : 0 < n πr := hn πr
          refine ⟨some ⟨πr, ⟨0, hpos⟩⟩, ⟨⟨⟨πr, ⟨0, hpos⟩⟩, rfl⟩, trivial⟩, ?_⟩
          rw [hc_e ⟨πr, ⟨0, hpos⟩⟩]
          simp [πr]
      rw [hin]
  | @step Φ Φ' σ hEn hAdv N' hN' ih =>
    obtain ⟨m, hm_pos, hIH⟩ := ih
    -- Define lower bounds `m' π' = ∑_{π.pushlast(π'.last) = π'} m π`.
    let m' : { π' // π' ∈ Φ' } → ℕ := fun π' ↦
      ∑ π ∈ (Finset.univ : Finset { π // π ∈ Φ }).filter
        (fun π ↦ π.1.pushlast π'.1.last = π'.1), m π
    have hm'_pos : ∀ π' : { π' // π' ∈ Φ' }, 1 ≤ m' π' := by
      intro π'
      obtain ⟨π, hπΦ, hpush⟩ := hAdv.2.2.2 π'.1 π'.2
      have hmem : (⟨π, hπΦ⟩ : { π // π ∈ Φ }) ∈
          (Finset.univ : Finset { π // π ∈ Φ }).filter
            (fun x ↦ x.1.pushlast π'.1.last = π'.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpush.symm
      exact le_trans (hm_pos ⟨π, hπΦ⟩) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
    refine ⟨m', hm'_pos, fun n' hn' lab' c₀' hc'_u hc'_e hc'_v ↦ ?_⟩
    -- Pick a representative predecessor `rep π' ∈ Φ` for each `π' ∈ Φ'`.
    have hrep_ex : ∀ π' : { π' // π' ∈ Φ' },
        ∃ π : { π // π ∈ Φ }, π.1.pushlast π'.1.last = π'.1 := by
      intro π'
      obtain ⟨π, hπΦ, hpush⟩ := hAdv.2.2.2 π'.1 π'.2
      exact ⟨⟨π, hπΦ⟩, hpush.symm⟩
    choose rep hrep using hrep_ex
    -- Construct multiplicity matrix `c π π'` supported on `π.pushlast(π'.last) = π'`.
    let c : { π // π ∈ Φ } → { π' // π' ∈ Φ' } → ℕ := fun π π' ↦
      if π.1.pushlast π'.1.last = π'.1 then
        if π = rep π' then m π + (n' π' - m' π') else m π
      else 0
    have hcol : ∀ π' : { π' // π' ∈ Φ' }, (∑ π : { π // π ∈ Φ }, c π π') = n' π' := by
      intro π'
      let S := (Finset.univ : Finset { π // π ∈ Φ }).filter
        (fun π ↦ π.1.pushlast π'.1.last = π'.1)
      have hrep_mem : rep π' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hrep π'
      have hsum₁ : (∑ π : { π // π ∈ Φ }, c π π') =
          ∑ π ∈ S, (if π = rep π' then m π + (n' π' - m' π') else m π) := by
        rw [Finset.sum_filter]
      have hsum₂ : (∑ π ∈ S, (if π = rep π' then m π + (n' π' - m' π') else m π)) =
          (∑ π ∈ S, m π) + (n' π' - m' π') := by
        have hsplit : ∀ π ∈ S, (if π = rep π' then m π + (n' π' - m' π') else m π) =
            m π + (if π = rep π' then n' π' - m' π' else 0) := by
          intro π _
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' S (rep π')]
        simp only [hrep_mem, ↓reduceIte]
      rw [hsum₁, hsum₂]
      change m' π' + (n' π' - m' π') = n' π'
      have := hn' π'
      omega
    let n : { π // π ∈ Φ } → ℕ := fun π ↦ ∑ π' : { π' // π' ∈ Φ' }, c π π'
    have hn_ge : ∀ π : { π // π ∈ Φ }, m π ≤ n π := by
      intro π
      obtain ⟨p, hp⟩ := hAdv.2.2.1 π.1 π.2
      let π' : { π' // π' ∈ Φ' } := ⟨π.1.pushlast p, hp⟩
      have hpush : π.1.pushlast π'.1.last = π'.1 := by
        simp [π']
      have hcle : m π ≤ c π π' := by
        simp only [c, hpush, ↓reduceIte]
        split_ifs <;> omega
      exact le_trans hcle (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ π'))
    -- Construct bijection `e : StarLeaf Φ n ≃ StarLeaf Φ' n'` with
    -- `x.1.pushlast((e x).1.last) = (e x).1`.
    have he₁ : ∀ π : { π // π ∈ Φ },
        Nonempty (Fin (n π) ≃ Σ π' : { π' // π' ∈ Φ' }, Fin (c π π')) := by
      intro π
      refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin, n]
    let e₁ : ∀ π : { π // π ∈ Φ }, Fin (n π) ≃ Σ π' : { π' // π' ∈ Φ' }, Fin (c π π') :=
      fun π ↦ (he₁ π).some
    have he₂ : ∀ π' : { π' // π' ∈ Φ' },
        Nonempty ((Σ π : { π // π ∈ Φ }, Fin (c π π')) ≃ Fin (n' π')) := by
      intro π'
      refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [Fintype.card_sigma, Fintype.card_fin]
      simpa only [Fintype.card_fin] using hcol π'
    let e₂ : ∀ π' : { π' // π' ∈ Φ' }, (Σ π : { π // π ∈ Φ }, Fin (c π π')) ≃ Fin (n' π') :=
      fun π' ↦ (he₂ π').some
    let eSwap : (Σ π : { π // π ∈ Φ }, Σ π' : { π' // π' ∈ Φ' }, Fin (c π π')) ≃
        (Σ π' : { π' // π' ∈ Φ' }, Σ π : { π // π ∈ Φ }, Fin (c π π')) :=
      { toFun := fun ⟨π, ⟨π', r⟩⟩ ↦ ⟨π', ⟨π, r⟩⟩
        invFun := fun ⟨π', ⟨π, r⟩⟩ ↦ ⟨π, ⟨π', r⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    let e : StarLeaf Φ n ≃ StarLeaf Φ' n' :=
      (Equiv.sigmaCongrRight e₁).trans (eSwap.trans (Equiv.sigmaCongrRight e₂))
    have he_push : ∀ x : StarLeaf Φ n, x.1.1.pushlast (e x).1.1.last = (e x).1.1 := by
      rintro ⟨π, j⟩
      have hr := (e₁ π j).2.isLt
      have hpos : 0 < c π (e₁ π j).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
      have hpush : π.1.pushlast (e₁ π j).1.1.last = (e₁ π j).1.1 := by
        by_contra hne
        simp only [c, hne, ↓reduceIte] at hpos
        exact Nat.lt_irrefl 0 hpos
      have he_fst : (e ⟨π, j⟩).1 = (e₁ π j).1 := rfl
      rw [he_fst]
      exact hpush
    -- Pull back initial data along `e` and invoke IH on `StarLeaf Φ n`.
    let lab : Option (StarLeaf Φ n) → Fin k → Bool := fun x ↦ lab' (x.map e)
    let c₀_base : EnrichedConfig Q (Option (StarLeaf Φ n)) :=
      { node := fun x ↦ match x with
          | none => NonemptySeq.singleton σ.first
          | some p => p.1.1
        edge := fun a _ ↦ match a with
          | none => NonemptySeq.singleton σ.first
          | some p => p.1.1 }
    obtain ⟨len, seg, hlen, _, hnodeU, hnodeV, hend_e, hend_v⟩ :=
      hIH n hn_ge lab c₀_base (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    -- Apply `star_pushlast_step` on `StarLeaf Φ n`.
    let c₀_ext : EnrichedConfig Q (Option (StarLeaf Φ n)) :=
      { node := fun x ↦ c₀'.node (x.map e)
        edge := fun a b ↦ c₀'.edge (a.map e) (b.map e) }
    have hN'_leaf : ∀ q : Q, q ∈ N' ↔ ∃ x : StarLeaf Φ n, (e x).1.1.last = q := by
      intro q
      rw [hN' q]
      constructor
      · rintro ⟨π', hπ', rfl⟩
        have hpos : 0 < n' ⟨π', hπ'⟩ := le_trans (hm'_pos ⟨π', hπ'⟩) (hn' ⟨π', hπ'⟩)
        let y : StarLeaf Φ' n' := ⟨⟨π', hπ'⟩, ⟨0, hpos⟩⟩
        exact ⟨e.symm y, by simp [y]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(e x).1.1, (e x).1.2, rfl⟩
    have hc_ext_u : ∀ x : StarLeaf Φ n, c₀_ext.node (some x) = x.1.1.pushlast (e x).1.1.last := by
      intro x
      simp only [c₀_ext, Option.map_some, hc'_u (e x), he_push x]
    have hc_ext_e : ∀ x : StarLeaf Φ n,
        c₀_ext.edge (some x) none = x.1.1.pushlast (e x).1.1.last := by
      intro x
      simp only [c₀_ext, Option.map_some, Option.map_none, hc'_e (e x), he_push x]
    have hc_ext_v : c₀_ext.node none = NonemptySeq.singleton σ.first := by
      simp only [c₀_ext, Option.map_none, hc'_v, NonemptySeq.first_pushlast]
    obtain ⟨seg_ext, _, hseg_u, hseg_v, hseg_e, hseg_v_end⟩ :=
      star_pushlast_step A lab (fun x : StarLeaf Φ n ↦ x.1.1) (fun x ↦ (e x).1.1.last) σ N'
        hN'_leaf hlen seg hnodeU hnodeV c₀_base c₀_ext (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
        hc_ext_u hc_ext_e hc_ext_v hend_e hend_v
    -- Transport `seg_ext` along `e : StarLeaf Φ n ≃ StarLeaf Φ' n'`.
    let seg' : TimingSegment (starDigraph (StarLeaf Φ' n') lab') (len + 1) :=
      { node := fun t y ↦ seg_ext.node t (y.map e.symm)
        edge := fun t y₁ y₂ ↦ seg_ext.edge t (y₁.map e.symm) (y₂.map e.symm) }
    have hmap := star_enrichedRunSegment_map A e lab' seg_ext c₀_ext c₀'
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine ⟨len + 1, seg', Nat.succ_pos len, ?_, ?_, ?_, ?_, ?_⟩
    · intro t a b hadj _
      rcases hadj with ⟨_, rfl⟩
      simpa only [seg', Option.map_none] using hseg_v t
    · intro t y
      simpa only [seg', Option.map_some] using hseg_u t (e.symm y)
    · intro t
      simpa only [seg', Option.map_none] using hseg_v t
    · intro y
      have hE := (hmap len (Nat.le_succ len)).2 (e.symm y)
      simp only [Equiv.apply_symm_apply] at hE
      simp only [Nat.add_sub_cancel]
      rw [hE, hseg_e (e.symm y), Equiv.apply_symm_apply]
    · have hN := (hmap (len + 1) le_rfl).1 none
      simp only [Option.map_none] at hN
      rw [hN, hseg_v_end]

/-- Transport Lemma 4 (`enables_relation`) to an arbitrary finite leaf type `U` whose trace
assignment `tr : U → NonemptySeq Q` takes values in `Φ` and achieves at least `m π` copies of
every `π ∈ Φ`. -/
theorem enables_relation_of_assign {k : ℕ} {Q : Type u} [Finite Q] [DecidableEq Q]
    (A : DistributedAutomaton k Q) {Φ : Finset (NonemptySeq Q)} {σ : NonemptySeq Q}
    (hEn : A.Enables Φ σ) :
    ∃ m : { π // π ∈ Φ } → ℕ, (∀ π, 1 ≤ m π) ∧
      ∀ {U : Type v} [Fintype U] (tr : U → NonemptySeq Q),
        (∀ u : U, tr u ∈ Φ) →
        (∀ π : { π // π ∈ Φ }, m π ≤ (Finset.univ.filter fun u : U ↦ tr u = π.1).card) →
        ∀ (lab : Option U → Fin k → Bool)
          (c₀ : EnrichedConfig Q (Option U)),
        (∀ u : U, c₀.node (some u) = tr u) →
        (∀ u : U, c₀.edge (some u) none = tr u) →
        c₀.node none = NonemptySeq.singleton σ.first →
        ∃ (len : ℕ) (seg : TimingSegment (starDigraph U lab) len),
          1 ≤ len ∧ seg.IsLossless ∧
          (∀ (t : Fin len) (u : U), seg.node t (some u) = false) ∧
          (∀ t : Fin len, seg.node t none = true) ∧
          (∀ u : U,
            (A.enrichedRunSegment (starDigraph U lab) seg c₀ (len - 1)).edge (some u) none =
              NonemptySeq.singleton (tr u).last) ∧
          (A.enrichedRunSegment (starDigraph U lab) seg c₀ len).node none = σ := by
  classical
  obtain ⟨m, hm_pos, hlem⟩ := enables_relation A hEn
  refine ⟨m, hm_pos, fun {U} _ tr htr hmult lab c₀ hc_u hc_e hc_v ↦ ?_⟩
  let n : { π // π ∈ Φ } → ℕ := fun π ↦ Fintype.card { u : U // tr u = π.1 }
  have hn_ge : ∀ π : { π // π ∈ Φ }, m π ≤ n π := by
    intro π
    have hcard : n π = (Finset.univ.filter fun u : U ↦ tr u = π.1).card :=
      Fintype.card_subtype _
    rw [hcard]
    exact hmult π
  have eFiber : ∀ π : { π // π ∈ Φ }, Fin (n π) ≃ { u : U // tr u = π.1 } := fun π ↦
    (Fintype.equivFin { u : U // tr u = π.1 }).symm
  let e : StarLeaf Φ n ≃ U :=
    { toFun := fun ⟨π, j⟩ ↦ (eFiber π j).1
      invFun := fun u ↦ ⟨⟨tr u, htr u⟩, (eFiber ⟨tr u, htr u⟩).symm ⟨u, rfl⟩⟩
      left_inv := by
        rintro ⟨π, j⟩
        dsimp only
        generalize hval : eFiber π j = u
        have hj : j = (eFiber π).symm u := by rw [← hval, Equiv.symm_apply_apply]
        subst hj
        rcases u with ⟨uval, hu⟩
        rcases π with ⟨πval, hπmem⟩
        dsimp only at hu ⊢
        subst hu
        rfl
      right_inv := fun u ↦ by simp }
  have he_tr : ∀ p : StarLeaf Φ n, tr (e p) = p.1.1 := fun ⟨π, j⟩ ↦ (eFiber π j).2
  let c₀_star : EnrichedConfig Q (Option (StarLeaf Φ n)) :=
    { node := fun x ↦ c₀.node (x.map e)
      edge := fun a b ↦ c₀.edge (a.map e) (b.map e) }
  obtain ⟨len, seg_star, hlen, _, hnodeU, hnodeV, hend_e, hend_v⟩ :=
    hlem n hn_ge (fun x ↦ lab (x.map e)) c₀_star
      (fun p ↦ by simp only [c₀_star, Option.map_some, hc_u (e p), he_tr p])
      (fun p ↦ by simp only [c₀_star, Option.map_some, Option.map_none, hc_e (e p), he_tr p])
      (by simp only [c₀_star, Option.map_none, hc_v])
  let seg : TimingSegment (starDigraph U lab) len :=
    { node := fun t y ↦ seg_star.node t (y.map e.symm)
      edge := fun t y₁ y₂ ↦ seg_star.edge t (y₁.map e.symm) (y₂.map e.symm) }
  have hmap := star_enrichedRunSegment_map A e lab seg_star c₀_star c₀
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨len, seg, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro t a b hadj _
    rcases hadj with ⟨_, rfl⟩
    simpa only [seg, Option.map_none] using hnodeV t
  · intro t u
    simpa only [seg, Option.map_some] using hnodeU t (e.symm u)
  · intro t
    simpa only [seg, Option.map_none] using hnodeV t
  · intro u
    have hE := (hmap (len - 1) (Nat.sub_le len 1)).2 (e.symm u)
    simp only [Equiv.apply_symm_apply] at hE
    rw [hE, hend_e (e.symm u), ← he_tr (e.symm u), Equiv.apply_symm_apply]
  · have hN := (hmap len le_rfl).1 none
    simp only [Option.map_none] at hN
    rw [hN, hend_v]

end Papers.arxiv_1611_08554
