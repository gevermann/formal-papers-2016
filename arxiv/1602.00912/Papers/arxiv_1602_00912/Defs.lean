module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fareed Arif, "From $\mu$-Calculus to
   Alternating Tree Automata using Parity Games", arXiv:1602.00912,
   https://arxiv.org/abs/1602.00912. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Cslib.Logics.Modal.Unimodal.Basic
public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Card
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Core Definitions for `arXiv:1602.00912`

Formalizes the foundational definitions of Sections 2–4 of M. Fareed Arif,
*"From $\mu$-Calculus to Alternating Tree Automata using Parity Games"* (`arXiv:1602.00912`):

## Main definitions

- `TransitionSystem`, `PointedTransitionSystem`: Kripke structures `(S, R, λ)` over atomic
  propositions `P`, with a bidirectional bridge to `Cslib.Logic.Modal.Unimodal.Model`.
- `TransitionCond`, `AlternatingTreeAutomaton`, `AlternatingTreeAutomaton.index`: alternating
  parity tree automata `(Q, q_I, δ, Ω)` and their strongly-connected-component index.
- `Player`, `Arena`, `Play`, `Game`, `MaxParityWin`, `MinParityWin`, `MullerWin`, `ParityGame`,
  `Strategy`, `MemorylessStrategy`, `IsStrategyOn`, `IsWinningStrategyOn`, `PlayerWinsOn`,
  `ParityGame.subgame`: two-player infinite graph games using `Cslib.ωSequence` and
  `Cslib.ωSequence.infOcc`.
- `AlternatingTreeAutomaton.acceptanceGame`, `AlternatingTreeAutomaton.Accepts`,
  `AlternatingTreeAutomaton.language`: parity-game semantics of alternating tree automata.
- `MuFormula`, `MuFormula.WellFormed`, `MuFormula.NormalForm`, `MuFormula.freeVars`,
  `MuFormula.subformulas`, `MuFormula.alternationDepth`, `MuFormula.eval`,
  `MuFormula.Satisfies`, `MuFormula.formulaLanguage`: modal $\mu$-calculus syntax, alternation
  depth, and Knaster–Tarski semantics.

## Main results

- `tarski_knaster_lfp`, `tarski_knaster_gfp`, `lfp_eq_sSup_iterate_finite`,
  `gfp_eq_sInf_iterate_finite`: Tarski–Knaster fixpoint theorem (Section 4.5, `main.tex:399-408`)
  and finite-lattice ascending/descending chain convergence (`main.tex:446-448`), derived directly
  from `Mathlib.Order.FixedPoints`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Section 2: Transition Systems (Kripke Structures) -/

/-- A transition system (Kripke structure) `K = (S, R, λ)` over atomic propositions `P`
(`main.tex:82-95`). -/
@[ext]
structure TransitionSystem (P : Type*) (S : Type*) where
  /-- Transition (accessibility) relation `R ⊆ S × S`. -/
  rel : S → S → Prop
  /-- Labeling `λ : S → 2^P` assigning the atomic propositions true at each state. -/
  label : S → Set P

/-- A pointed transition system (rooted Kripke structure) `(K, s_I)` (`main.tex:97`). -/
@[ext]
structure PointedTransitionSystem (P : Type*) (S : Type*) where
  /-- Underlying transition system `K`. -/
  system : TransitionSystem P S
  /-- Initial state `s_I ∈ S`. -/
  init : S

namespace TransitionSystem

variable {P S : Type*}

/-- Outgoing successor set `sR = {s' ∈ S | (s, s') ∈ R}` (`main.tex:92`). -/
def succs (K : TransitionSystem P S) (s : S) : Set S :=
  { s' | K.rel s s' }

/-- Incoming predecessor set `Rs = {s' ∈ S | (s', s) ∈ R}` (`main.tex:92`). -/
def preds (K : TransitionSystem P S) (s : S) : Set S :=
  { s' | K.rel s' s }

/-- Extension `κ(p) = {s ∈ S | p ∈ λ(s)}` of atomic proposition `p` (`main.tex:411-415`). -/
def propSet (K : TransitionSystem P S) (p : P) : Set S :=
  { s | p ∈ K.label s }

@[simp]
theorem mem_succs_iff (K : TransitionSystem P S) (s s' : S) :
    s' ∈ K.succs s ↔ K.rel s s' :=
  Iff.rfl

@[simp]
theorem mem_preds_iff (K : TransitionSystem P S) (s s' : S) :
    s' ∈ K.preds s ↔ K.rel s' s :=
  Iff.rfl

@[simp]
theorem mem_propSet_iff (K : TransitionSystem P S) (p : P) (s : S) :
    s ∈ K.propSet p ↔ p ∈ K.label s :=
  Iff.rfl

/-- Updated transition system `K[p ↦ S']` reassigning the interpretation of `p` to `S'`
(`main.tex:424-436`). -/
def updateLabel [DecidableEq P] (K : TransitionSystem P S) (p : P) (S' : Set S) :
    TransitionSystem P S where
  rel := K.rel
  label s := { q | if q = p then s ∈ S' else q ∈ K.label s }

@[simp]
theorem updateLabel_rel [DecidableEq P] (K : TransitionSystem P S) (p : P) (S' : Set S) :
    (K.updateLabel p S').rel = K.rel := by
  rfl

@[simp]
theorem mem_updateLabel_label [DecidableEq P] (K : TransitionSystem P S) (p q : P)
    (S' : Set S) (s : S) :
    q ∈ (K.updateLabel p S').label s ↔ if q = p then s ∈ S' else q ∈ K.label s := by
  rfl

@[simp]
theorem propSet_updateLabel_same [DecidableEq P] (K : TransitionSystem P S) (p : P)
    (S' : Set S) :
    (K.updateLabel p S').propSet p = S' := by
  ext s
  simp [propSet]

@[simp]
theorem propSet_updateLabel_ne [DecidableEq P] (K : TransitionSystem P S) {p q : P}
    (hq : q ≠ p) (S' : Set S) :
    (K.updateLabel p S').propSet q = K.propSet q := by
  ext s
  simp [propSet, hq]

theorem updateLabel_updateLabel_same [DecidableEq P] (K : TransitionSystem P S) (p : P)
    (S₁ S₂ : Set S) :
    (K.updateLabel p S₁).updateLabel p S₂ = K.updateLabel p S₂ := by
  ext s q
  · rfl
  · by_cases hqp : q = p <;> simp [hqp]

theorem updateLabel_updateLabel_comm [DecidableEq P] (K : TransitionSystem P S) {p q : P}
    (hpq : p ≠ q) (S₁ S₂ : Set S) :
    (K.updateLabel p S₁).updateLabel q S₂ = (K.updateLabel q S₂).updateLabel p S₁ := by
  ext s r
  · rfl
  · by_cases hrq : r = q
    · subst hrq; simp [hpq.symm]
    · by_cases hrp : r = p
      · subst hrp; simp [hpq]
      · simp [hrq, hrp]

/-- Convert a `TransitionSystem P S` into a `Cslib.Logic.Modal.Unimodal.Model S P`. -/
def toUnimodalModel (K : TransitionSystem P S) : Cslib.Logic.Modal.Unimodal.Model S P where
  toFrame := Cslib.Frame.ofRelation (τ := Cslib.Logic.Modal.τUnimodal P) K.rel
  v s p := p ∈ K.label s

/-- Convert a `Cslib.Logic.Modal.Unimodal.Model S P` into a `TransitionSystem P S`. -/
def ofUnimodalModel (M : Cslib.Logic.Modal.Unimodal.Model S P) : TransitionSystem P S where
  rel := M.rel
  label s := { p | M.v s p }

@[simp]
theorem ofUnimodalModel_toUnimodalModel (K : TransitionSystem P S) :
    ofUnimodalModel (toUnimodalModel K) = K := by
  ext s s' <;> rfl

end TransitionSystem

/-! ### Section 2: Alternating Tree Automata and Index -/

/-- Transition conditions `TC^Q` over atomic propositions `P` and states `Q` (`main.tex:105-111`).
-/
inductive TransitionCond (P : Type*) (Q : Type*) where
  /-- Constant false (`0`). -/
  | false : TransitionCond P Q
  /-- Constant true (`1`). -/
  | true : TransitionCond P Q
  /-- Positive atomic proposition (`p`). -/
  | prop : P → TransitionCond P Q
  /-- Negated atomic proposition (`¬ p`). -/
  | negProp : P → TransitionCond P Q
  /-- Direct state transition (`q`). -/
  | state : Q → TransitionCond P Q
  /-- Universal modal step (`□ q`). -/
  | box : Q → TransitionCond P Q
  /-- Existential modal step (`◇ q`). -/
  | diamond : Q → TransitionCond P Q
  /-- Conjunction (`q₁ ∧ q₂`). -/
  | and : Q → Q → TransitionCond P Q
  /-- Disjunction (`q₁ ∨ q₂`). -/
  | or : Q → Q → TransitionCond P Q
  deriving DecidableEq

namespace TransitionCond

variable {P Q : Type*}

/-- List of automaton states occurring in a transition condition. -/
@[expose] def succList : TransitionCond P Q → List Q
  | .false | .true | .prop _ | .negProp _ => []
  | .state q | .box q | .diamond q => [q]
  | .and q₁ q₂ | .or q₁ q₂ => [q₁, q₂]

@[simp] theorem succList_false : (TransitionCond.false (P := P) (Q := Q)).succList = [] := rfl
@[simp] theorem succList_true : (TransitionCond.true (P := P) (Q := Q)).succList = [] := rfl
@[simp] theorem succList_prop (p : P) : (TransitionCond.prop (Q := Q) p).succList = [] := rfl
@[simp] theorem succList_negProp (p : P) : (TransitionCond.negProp (Q := Q) p).succList = [] := rfl
@[simp] theorem succList_state (q : Q) : (TransitionCond.state (P := P) q).succList = [q] := rfl
@[simp] theorem succList_box (q : Q) : (TransitionCond.box (P := P) q).succList = [q] := rfl
@[simp] theorem succList_diamond (q : Q) :
    (TransitionCond.diamond (P := P) q).succList = [q] := rfl
@[simp] theorem succList_and (q₁ q₂ : Q) :
    (TransitionCond.and (P := P) q₁ q₂).succList = [q₁, q₂] := rfl
@[simp] theorem succList_or (q₁ q₂ : Q) :
    (TransitionCond.or (P := P) q₁ q₂).succList = [q₁, q₂] := rfl

/-- Predicate holding when state `q'` appears in transition condition `tc`. -/
@[expose] def mentions (tc : TransitionCond P Q) (q' : Q) : Prop :=
  q' ∈ tc.succList

theorem mentions_iff_mem_succList (tc : TransitionCond P Q) (q' : Q) :
    tc.mentions q' ↔ q' ∈ tc.succList :=
  Iff.rfl

@[simp]
theorem mentions_false (q' : Q) : ¬ (TransitionCond.false (P := P)).mentions q' := by
  simp [mentions, succList]

@[simp]
theorem mentions_true (q' : Q) : ¬ (TransitionCond.true (P := P)).mentions q' := by
  simp [mentions, succList]

@[simp]
theorem mentions_prop (p : P) (q' : Q) : ¬ (TransitionCond.prop p).mentions q' := by
  simp [mentions, succList]

@[simp]
theorem mentions_negProp (p : P) (q' : Q) : ¬ (TransitionCond.negProp p).mentions q' := by
  simp [mentions, succList]

@[simp]
theorem mentions_state (q q' : Q) : (TransitionCond.state (P := P) q).mentions q' ↔ q' = q := by
  simp [mentions, succList]

@[simp]
theorem mentions_box (q q' : Q) : (TransitionCond.box (P := P) q).mentions q' ↔ q' = q := by
  simp [mentions, succList]

@[simp]
theorem mentions_diamond (q q' : Q) :
    (TransitionCond.diamond (P := P) q).mentions q' ↔ q' = q := by
  simp [mentions, succList]

@[simp]
theorem mentions_and (q₁ q₂ q' : Q) :
    (TransitionCond.and (P := P) q₁ q₂).mentions q' ↔ q' = q₁ ∨ q' = q₂ := by
  simp [mentions, succList]

@[simp]
theorem mentions_or (q₁ q₂ q' : Q) :
    (TransitionCond.or (P := P) q₁ q₂).mentions q' ↔ q' = q₁ ∨ q' = q₂ := by
  simp [mentions, succList]

end TransitionCond

/-- An alternating parity tree automaton `A = (Q, q_I, δ, Ω)` over atomic propositions `P`
(`main.tex:100-114`). Finiteness of `Q` is supplied via `[Finite Q]` or `[Fintype Q]`. -/
@[ext]
structure AlternatingTreeAutomaton (P : Type*) (Q : Type*) where
  /-- Initial state `q_I ∈ Q`. -/
  init : Q
  /-- Transition function `δ : Q → TC^Q`. -/
  trans : Q → TransitionCond P Q
  /-- Priority (coloring) function `Ω : Q → ℕ`. -/
  priority : Q → ℕ

namespace AlternatingTreeAutomaton

variable {P Q : Type*}

/-- Edge relation of the transition graph `G(A)` (`main.tex:117`): `(q, q')` is an edge iff `q'`
appears in `δ(q)`. -/
@[expose] def transEdge (A : AlternatingTreeAutomaton P Q) (q q' : Q) : Prop :=
  (A.trans q).mentions q'

theorem transEdge_iff (A : AlternatingTreeAutomaton P Q) (q q' : Q) :
    A.transEdge q q' ↔ (A.trans q).mentions q' :=
  Iff.rfl

theorem transEdge_iff_mem_succList (A : AlternatingTreeAutomaton P Q) (q q' : Q) :
    A.transEdge q q' ↔ q' ∈ (A.trans q).succList :=
  Iff.rfl

/-- Adjacency-list representation of `G(A)` for `Cslib.Algorithms.Lean.DFS`. -/
@[expose] def transAdj (A : AlternatingTreeAutomaton P Q) (q : Q) : List Q :=
  (A.trans q).succList

/-- Strong connectivity relation on `G(A)`: `q₁` and `q₂` are mutually reachable. -/
@[expose] def SameSCC (A : AlternatingTreeAutomaton P Q) (q₁ q₂ : Q) : Prop :=
  Relation.ReflTransGen A.transEdge q₁ q₂ ∧ Relation.ReflTransGen A.transEdge q₂ q₁

theorem sameSCC_iff_dfs_stronglyConnected (A : AlternatingTreeAutomaton P Q) (q₁ q₂ : Q) :
    A.SameSCC q₁ q₂ ↔ Cslib.Algorithms.Lean.DFS.StronglyConnected A.transAdj q₁ q₂ :=
  Iff.rfl

theorem sameSCC_refl (A : AlternatingTreeAutomaton P Q) (q : Q) : A.SameSCC q q :=
  ⟨.refl, .refl⟩

theorem sameSCC_symm (A : AlternatingTreeAutomaton P Q) {q₁ q₂ : Q} (h : A.SameSCC q₁ q₂) :
    A.SameSCC q₂ q₁ :=
  ⟨h.2, h.1⟩

theorem sameSCC_trans (A : AlternatingTreeAutomaton P Q) {q₁ q₂ q₃ : Q}
    (h₁₂ : A.SameSCC q₁ q₂) (h₂₃ : A.SameSCC q₂ q₃) : A.SameSCC q₁ q₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Strongly connected component of `q` in `G(A)`. -/
@[expose] def sccOf (A : AlternatingTreeAutomaton P Q) (q : Q) : Set Q :=
  { q' | A.SameSCC q q' }

theorem mem_sccOf_iff (A : AlternatingTreeAutomaton P Q) (q q' : Q) :
    q' ∈ A.sccOf q ↔ A.SameSCC q q' :=
  Iff.rfl

@[simp]
theorem mem_sccOf_self (A : AlternatingTreeAutomaton P Q) (q : Q) : q ∈ A.sccOf q :=
  A.sameSCC_refl q

/-- Number of distinct priorities `m_C^A = |{Ω(q) | q ∈ C}|` used in a set `C ⊆ Q`
(`main.tex:121`). -/
@[expose] noncomputable def prioCount (A : AlternatingTreeAutomaton P Q) (C : Set Q) : ℕ :=
  (A.priority '' C).ncard

theorem prioCount_eq_ncard (A : AlternatingTreeAutomaton P Q) (C : Set Q) :
    A.prioCount C = (A.priority '' C).ncard :=
  rfl

/-- Index `index(A) = max({m_C^A | C ∈ C^A} ∪ {0})` of an alternating tree automaton
(`main.tex:125`). -/
@[expose] noncomputable def index (A : AlternatingTreeAutomaton P Q) : ℕ :=
  sSup ({ n : ℕ | ∃ q : Q, n = A.prioCount (A.sccOf q) } ∪ {0})

/-- Index restricted to nontrivial SCCs (those containing at least one directed cycle). -/
@[expose] noncomputable def indexNontrivial (A : AlternatingTreeAutomaton P Q) : ℕ :=
  sSup ({ n : ℕ | ∃ q : Q, Relation.TransGen A.transEdge q q ∧ n = A.prioCount (A.sccOf q) } ∪ {0})

theorem indexNontrivial_eq_sSup (A : AlternatingTreeAutomaton P Q) :
    A.indexNontrivial =
      sSup ({ n : ℕ | ∃ q : Q, Relation.TransGen A.transEdge q q ∧
        n = A.prioCount (A.sccOf q) } ∪ {0}) :=
  rfl

theorem prioCount_le_index [Finite Q] (A : AlternatingTreeAutomaton P Q) (q : Q) :
    A.prioCount (A.sccOf q) ≤ A.index := by
  have hfin : ({ n : ℕ | ∃ q : Q, n = A.prioCount (A.sccOf q) } ∪ {0}).Finite := by
    refine Set.Finite.union ?_ (Set.finite_singleton 0)
    exact (Set.finite_range fun q : Q => A.prioCount (A.sccOf q)).subset (by
      rintro n ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  exact le_csSup hfin.bddAbove (Or.inl ⟨q, rfl⟩)

theorem index_le_of_forall (A : AlternatingTreeAutomaton P Q) {k : ℕ}
    (h : ∀ q : Q, A.prioCount (A.sccOf q) ≤ k) : A.index ≤ k := by
  refine csSup_le (Set.nonempty_of_mem (Or.inr rfl)) ?_
  rintro n (⟨q, rfl⟩ | rfl)
  · exact h q
  · exact Nat.zero_le k

theorem indexNontrivial_le_index [Finite Q] (A : AlternatingTreeAutomaton P Q) :
    A.indexNontrivial ≤ A.index := by
  refine csSup_le (Set.nonempty_of_mem (Or.inr rfl)) ?_
  rintro n (⟨q, _, rfl⟩ | rfl)
  · exact A.prioCount_le_index q
  · exact Nat.zero_le _

end AlternatingTreeAutomaton

/-! ### Section 3: Infinite Games, Plays, Strategies, and Parity Conditions -/

/-- The two players of a graph game: Player 0 and Player 1 (`main.tex:143`). -/
inductive Player where
  /-- Player 0 (Eve / Automaton). -/
  | zero : Player
  /-- Player 1 (Adam / Pathfinder). -/
  | one : Player
  deriving DecidableEq

namespace Player

instance : Fintype Player where
  elems := {.zero, .one}
  complete := fun σ => by cases σ <;> simp

/-- Opponent `σ̄ = 1 - σ` (`main.tex:143`). -/
@[expose] def opp : Player → Player
  | .zero => .one
  | .one => .zero

@[simp]
theorem opp_zero : Player.zero.opp = .one := by rfl

@[simp]
theorem opp_one : Player.one.opp = .zero := by rfl

@[simp]
theorem opp_opp (σ : Player) : σ.opp.opp = σ := by
  cases σ <;> rfl

theorem opp_ne (σ : Player) : σ.opp ≠ σ := by
  cases σ <;> decide

theorem ne_iff_eq_opp {σ τ : Player} : σ ≠ τ ↔ σ = τ.opp := by
  cases σ <;> cases τ <;> decide

end Player

/-- A game arena `A = (V_0, V_1, E)` with vertex partition encoded by `owner : V → Player`
(`main.tex:135-144`). -/
@[ext]
structure Arena (V : Type*) where
  /-- Owner of each vertex (`owner v = .zero` iff `v ∈ V_0`; `owner v = .one` iff `v ∈ V_1`). -/
  owner : V → Player
  /-- Edge relation `E ⊆ V × V`. -/
  edge : V → V → Prop

namespace Arena

variable {V : Type*}

/-- Set of vertices `V_σ` belonging to player `σ`. -/
@[expose] def verticesOf (A : Arena V) (σ : Player) : Set V :=
  { v | A.owner v = σ }

/-- Successor set `vE = {v' ∈ V | (v, v') ∈ E}` (`main.tex:141`). -/
@[expose] def succs (A : Arena V) (v : V) : Set V :=
  { v' | A.edge v v' }

/-- A vertex `v` is a dead-end iff `vE = ∅` (`main.tex:150`). -/
@[expose] def IsDeadEnd (A : Arena V) (v : V) : Prop :=
  ∀ v', ¬ A.edge v v'

theorem verticesOf_disjoint (A : Arena V) : Disjoint (A.verticesOf .zero) (A.verticesOf .one) := by
  rw [Set.disjoint_left]
  intro v h0 h1
  simp only [verticesOf, Set.mem_ofPred_eq] at h0 h1
  exact Player.opp_ne .zero (h1.symm.trans h0)

theorem verticesOf_union (A : Arena V) : A.verticesOf .zero ∪ A.verticesOf .one = Set.univ := by
  ext v
  simp only [Set.mem_union, verticesOf, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  cases h : A.owner v <;> simp

end Arena

/-- A play in arena `A`: either a finite play ending at a dead-end or an infinite play
(`main.tex:146-153`). -/
inductive Play {V : Type*} (A : Arena V) where
  /-- Finite play `v_0 v_1 … v_l ∈ V^+` with `v_l E = ∅`. -/
  | finite (verts : List V) (hne : verts ≠ [])
      (hstep : ∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1])
      (hdead : A.IsDeadEnd (verts.getLast hne)) : Play A
  /-- Infinite play `π = v_0 v_1 … ∈ V^ω`. -/
  | infinite (seq : ωSequence V) (hstep : ∀ i, A.edge (seq i) (seq (i + 1))) : Play A

namespace Play

variable {V : Type*} {A : Arena V}

/-- Initial vertex `v_0` of a play. -/
@[expose] def start : Play A → V
  | .finite verts hne _ _ => verts.head hne
  | .infinite seq _ => seq 0

@[simp] theorem start_finite (verts : List V) (hne : verts ≠ [])
    (hstep : ∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1])
    (hdead : A.IsDeadEnd (verts.getLast hne)) :
    (Play.finite verts hne hstep hdead).start = verts.head hne := rfl

@[simp] theorem start_infinite (seq : ωSequence V)
    (hstep : ∀ i, A.edge (seq i) (seq (i + 1))) :
    (Play.infinite seq hstep).start = seq 0 := rfl

/-- Vertex at position `i` of a play, if `i` is within the play's length. -/
@[expose] def get? : Play A → ℕ → Option V
  | .finite verts _ _ _, i => verts[i]?
  | .infinite seq _, i => some (seq i)

@[simp] theorem get?_finite (verts : List V) (hne : verts ≠ [])
    (hstep : ∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1])
    (hdead : A.IsDeadEnd (verts.getLast hne)) (i : ℕ) :
    (Play.finite verts hne hstep hdead).get? i = verts[i]? := rfl

@[simp] theorem get?_infinite (seq : ωSequence V)
    (hstep : ∀ i, A.edge (seq i) (seq (i + 1))) (i : ℕ) :
    (Play.infinite seq hstep).get? i = some (seq i) := rfl

@[simp]
theorem get?_zero (π : Play A) : π.get? 0 = some π.start := by
  cases π with
  | finite verts hne _ _ =>
    cases verts with
    | nil => exact absurd rfl hne
    | cons v vs => rfl
  | infinite seq _ => rfl

end Play

/-- A game `G = (A, Win)` consisting of an arena and an infinite winning condition `Win ⊆ V^ω`
for Player 0 (`main.tex:131-134`). -/
@[ext]
structure Game (V : Type*) where
  /-- Underlying arena. -/
  arena : Arena V
  /-- Winning set `Win ⊆ V^ω` of infinite plays won by Player 0. -/
  win : Set (ωSequence V)

/-- Winning condition for Player `σ` on a play `π` in game `G` (`main.tex:155-165`):
Player 0 wins a finite play ending at a Player-1 dead-end or an infinite play in `G.win`;
Player 1 wins iff Player 0 does not win. -/
@[expose] def Game.PlayerWinsPlay {V : Type*} (G : Game V) : Player → Play G.arena → Prop
  | .zero, .finite verts hne _ _ => G.arena.owner (verts.getLast hne) = .one
  | .zero, .infinite seq _ => seq ∈ G.win
  | .one, .finite verts hne _ _ => G.arena.owner (verts.getLast hne) = .zero
  | .one, .infinite seq _ => seq ∉ G.win

@[simp] theorem Game.playerWinsPlay_zero_finite {V : Type*} (G : Game V)
    (verts : List V) (hne : verts ≠ [])
    (hstep : ∀ i (hi : i + 1 < verts.length), G.arena.edge verts[i] verts[i + 1])
    (hdead : G.arena.IsDeadEnd (verts.getLast hne)) :
    G.PlayerWinsPlay .zero (.finite verts hne hstep hdead) ↔
      G.arena.owner (verts.getLast hne) = .one := Iff.rfl

@[simp] theorem Game.playerWinsPlay_zero_infinite {V : Type*} (G : Game V)
    (seq : ωSequence V) (hstep : ∀ i, G.arena.edge (seq i) (seq (i + 1))) :
    G.PlayerWinsPlay .zero (.infinite seq hstep) ↔ seq ∈ G.win := Iff.rfl

@[simp] theorem Game.playerWinsPlay_one_finite {V : Type*} (G : Game V)
    (verts : List V) (hne : verts ≠ [])
    (hstep : ∀ i (hi : i + 1 < verts.length), G.arena.edge verts[i] verts[i + 1])
    (hdead : G.arena.IsDeadEnd (verts.getLast hne)) :
    G.PlayerWinsPlay .one (.finite verts hne hstep hdead) ↔
      G.arena.owner (verts.getLast hne) = .zero := Iff.rfl

@[simp] theorem Game.playerWinsPlay_one_infinite {V : Type*} (G : Game V)
    (seq : ωSequence V) (hstep : ∀ i, G.arena.edge (seq i) (seq (i + 1))) :
    G.PlayerWinsPlay .one (.infinite seq hstep) ↔ seq ∉ G.win := Iff.rfl

theorem Game.playerWinsPlay_finite {V : Type*} (G : Game V) (σ : Player)
    (verts : List V) (hne : verts ≠ [])
    (hstep : ∀ i (hi : i + 1 < verts.length), G.arena.edge verts[i] verts[i + 1])
    (hdead : G.arena.IsDeadEnd (verts.getLast hne)) :
    G.PlayerWinsPlay σ (.finite verts hne hstep hdead) ↔
      G.arena.owner (verts.getLast hne) = σ.opp := by
  cases σ <;> rfl

/-- Membership characterization for `Cslib.ωSequence.infOcc`. -/
theorem mem_infOcc_iff {α : Type*} {xs : ωSequence α} {x : α} :
    x ∈ ωSequence.infOcc xs ↔ ∃ᶠ n in Filter.atTop, xs n = x :=
  Iff.rfl

theorem Game.playerWinsPlay_opp_iff {V : Type*} (G : Game V) (σ : Player)
    (π : Play G.arena) :
    G.PlayerWinsPlay σ.opp π ↔ ¬ G.PlayerWinsPlay σ π := by
  cases σ <;> cases π with
  | finite verts hne _ _ =>
    simp only [PlayerWinsPlay, Player.opp]
    cases G.arena.owner (verts.getLast hne) <;> decide
  | infinite seq _ =>
    simp [PlayerWinsPlay, Player.opp]

/-- Max-parity winning set `W_χ`: infinite plays whose maximum color occurring infinitely often
is even (`main.tex:175`). -/
@[expose] def MaxParityWin {V : Type*} (χ : V → ℕ) : Set (ωSequence V) :=
  { π | (ωSequence.infOcc (π.map χ)).Nonempty ∧ BddAbove (ωSequence.infOcc (π.map χ)) ∧
      Even (sSup (ωSequence.infOcc (π.map χ))) }

theorem mem_maxParityWin_iff {V : Type*} (χ : V → ℕ) (π : ωSequence V) :
    π ∈ MaxParityWin χ ↔
      (ωSequence.infOcc (π.map χ)).Nonempty ∧ BddAbove (ωSequence.infOcc (π.map χ)) ∧
        Even (sSup (ωSequence.infOcc (π.map χ))) :=
  Iff.rfl

/-- Min-parity winning set `W_χ`: infinite plays whose minimum color occurring infinitely often
is even (`main.tex:176`). -/
@[expose] def MinParityWin {V : Type*} (χ : V → ℕ) : Set (ωSequence V) :=
  { π | (ωSequence.infOcc (π.map χ)).Nonempty ∧ Even (sInf (ωSequence.infOcc (π.map χ))) }

/-- Muller winning set `W_χ(F)`: infinite plays whose set of infinitely occurring colors lies in `F`
(`main.tex:189`). -/
@[expose] def MullerWin {V : Type*} (χ : V → ℕ) (F : Set (Set ℕ)) : Set (ωSequence V) :=
  { π | ωSequence.infOcc (π.map χ) ∈ F }

/-- A (max-)parity game `G = (A, χ)` equipped with a vertex priority function `χ : V → ℕ`
(`main.tex:169-177`, `main.tex:648`). -/
@[ext]
structure ParityGame (V : Type*) where
  /-- Underlying arena `(V_0, V_1, E)`. -/
  arena : Arena V
  /-- Priority (coloring) function `χ : V → ℕ`. -/
  priority : V → ℕ

namespace ParityGame

variable {V : Type*}

/-- View a parity game as a `Game V` with the max-parity winning condition. -/
@[expose, simps] def toGame (G : ParityGame V) : Game V where
  arena := G.arena
  win := MaxParityWin G.priority

/-- Induced subgame `G ↓ v` on vertices reachable from `v` (`main.tex:743`). -/
@[expose, simps] def subgame (G : ParityGame V) (v : V) :
    ParityGame { u : V // Relation.ReflTransGen G.arena.edge v u } where
  arena :=
    { owner := fun u => G.arena.owner u.1
      edge := fun u w => G.arena.edge u.1 w.1 }
  priority := fun u => G.priority u.1

end ParityGame

/-! ### Section 3.3: Strategies and Winning Regions -/

/-- A history-dependent strategy for a player: given the strict prefix `hist` before current vertex
`v`, returns an optional next vertex (`main.tex:265`). -/
abbrev Strategy (V : Type*) := List V → V → Option V

/-- A memoryless (positional) strategy depending only on the current vertex (`main.tex:745`). -/
abbrev MemorylessStrategy (V : Type*) := V → Option V

/-- View a memoryless strategy as a history-dependent strategy. -/
@[expose] def MemorylessStrategy.toStrategy {V : Type*} (m : MemorylessStrategy V) : Strategy V :=
  fun _ v => m v

theorem MemorylessStrategy.toStrategy_apply {V : Type*} (m : MemorylessStrategy V)
    (hist : List V) (v : V) : m.toStrategy hist v = m v :=
  rfl

/-- Valid finite prefix `(hist, v)` starting at `u ∈ U`, following edges of `A`, and conforming
to strategy `f` for player `σ`. -/
@[expose] def IsConformPrefix {V : Type*} (A : Arena V) (σ : Player) (f : Strategy V) (U : Set V)
    (hist : List V) (v : V) : Prop :=
  let verts := hist ++ [v]
  verts[0]'(by simp [verts]) ∈ U ∧
  (∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1]) ∧
  (∀ i (hi : i + 1 < verts.length), A.owner verts[i] = σ →
    f (verts.take i) verts[i] = some verts[i + 1])

theorem isConformPrefix_iff {V : Type*} (A : Arena V) (σ : Player) (f : Strategy V) (U : Set V)
    (hist : List V) (v : V) :
    IsConformPrefix A σ f U hist v ↔
      let verts := hist ++ [v]
      verts[0]'(by simp [verts]) ∈ U ∧
      (∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1]) ∧
      (∀ i (hi : i + 1 < verts.length), A.owner verts[i] = σ →
        f (verts.take i) verts[i] = some verts[i + 1]) :=
  Iff.rfl

/-- Play `π` conforms to strategy `f` for player `σ` (`main.tex:265`). -/
@[expose] def IsConformPlay {V : Type*} (A : Arena V) (σ : Player) (f : Strategy V) :
    Play A → Prop
  | .finite verts _ _ _ =>
      ∀ i (hi : i + 1 < verts.length), A.owner verts[i] = σ →
        f (verts.take i) verts[i] = some verts[i + 1]
  | .infinite seq _ =>
      ∀ i, A.owner (seq i) = σ → f (seq.take i) (seq i) = some (seq (i + 1))

/-- `f` is a valid strategy for player `σ` on `U ⊆ V` if it defines a legal outgoing move on every
conforming prefix starting in `U` that ends at a non-dead-end vertex of player `σ`
(`main.tex:265`). -/
@[expose] def IsStrategyOn {V : Type*} (A : Arena V) (σ : Player) (f : Strategy V) (U : Set V) :
    Prop :=
  ∀ hist v, IsConformPrefix A σ f U hist v → A.owner v = σ → ¬ A.IsDeadEnd v →
    ∃ v', f hist v = some v' ∧ A.edge v v'

/-- `f` is a winning strategy for player `σ` on `U ⊆ V` in game `G` (`main.tex:265`). -/
@[expose] def IsWinningStrategyOn {V : Type*} (G : Game V) (σ : Player) (f : Strategy V)
    (U : Set V) : Prop :=
  IsStrategyOn G.arena σ f U ∧
  ∀ π : Play G.arena, π.start ∈ U → IsConformPlay G.arena σ f π → G.PlayerWinsPlay σ π

/-- Player `σ` wins game `G` on `U ⊆ V` iff she has a winning strategy on `U` (`main.tex:267-269`).
-/
@[expose] def PlayerWinsOn {V : Type*} (G : Game V) (σ : Player) (U : Set V) : Prop :=
  ∃ f : Strategy V, IsWinningStrategyOn G σ f U

/-- Player `σ` has a memoryless winning strategy on `U ⊆ V` in game `G`. -/
@[expose] def PlayerWinsMemorylessOn {V : Type*} (G : Game V) (σ : Player) (U : Set V) : Prop :=
  ∃ m : MemorylessStrategy V, IsWinningStrategyOn G σ m.toStrategy U

/-- Winning region `W_σ(G) = {v ∈ V | Player σ wins G on {v}}` (`main.tex:271`). -/
@[expose] def Game.winningRegion {V : Type*} (G : Game V) (σ : Player) : Set V :=
  { v | PlayerWinsOn G σ {v} }

theorem playerWinsOn_of_memoryless {V : Type*} {G : Game V} {σ : Player} {U : Set V}
    (h : PlayerWinsMemorylessOn G σ U) : PlayerWinsOn G σ U :=
  let ⟨m, hm⟩ := h
  ⟨m.toStrategy, hm⟩

/-! ### Section 3.2: Acceptance Parity Game of an Alternating Tree Automaton -/

namespace AlternatingTreeAutomaton

variable {P Q S : Type*}

/-- Owner of a vertex `(q, s)` in the acceptance parity game `G(A, K)` (`main.tex:234-252`). -/
@[expose] noncomputable def acceptanceOwner (A : AlternatingTreeAutomaton P Q)
    (K : TransitionSystem P S) : Q × S → Player
  | (q, s) =>
      match A.trans q with
      | .false => .zero
      | .true => .one
      | .prop p => by classical exact if p ∈ K.label s then .one else .zero
      | .negProp p => by classical exact if p ∈ K.label s then .zero else .one
      | .state _ => .zero
      | .or _ _ => .zero
      | .diamond _ => .zero
      | .and _ _ => .one
      | .box _ => .one

/-- Edge relation of the acceptance parity game `G(A, K)` (`main.tex:253-256`). -/
@[expose] def acceptanceEdge (A : AlternatingTreeAutomaton P Q) (K : TransitionSystem P S) :
    Q × S → Q × S → Prop
  | (q, s), (q', s') =>
      match A.trans q with
      | .false | .true | .prop _ | .negProp _ => False
      | .state q₀ => q' = q₀ ∧ s' = s
      | .and q₁ q₂ | .or q₁ q₂ => (q' = q₁ ∨ q' = q₂) ∧ s' = s
      | .box q₀ | .diamond q₀ => q' = q₀ ∧ K.rel s s'

/-- Acceptance parity game `G(A, K)` for alternating tree automaton `A` and transition system `K`
(`main.tex:232-260`). -/
@[expose, simps] noncomputable def acceptanceGame (A : AlternatingTreeAutomaton P Q)
    (K : TransitionSystem P S) : ParityGame (Q × S) where
  arena :=
    { owner := A.acceptanceOwner K
      edge := A.acceptanceEdge K }
  priority v := A.priority v.1

theorem acceptanceOwner_eq (A : AlternatingTreeAutomaton P Q) (K : TransitionSystem P S)
    (q : Q) (s : S) :
    A.acceptanceOwner K (q, s) =
      match A.trans q with
      | .false => .zero
      | .true => .one
      | .prop p => by classical exact if p ∈ K.label s then .one else .zero
      | .negProp p => by classical exact if p ∈ K.label s then .zero else .one
      | .state _ => .zero
      | .or _ _ => .zero
      | .diamond _ => .zero
      | .and _ _ => .one
      | .box _ => .one :=
  rfl

theorem acceptanceEdge_iff (A : AlternatingTreeAutomaton P Q) (K : TransitionSystem P S)
    (q q' : Q) (s s' : S) :
    A.acceptanceEdge K (q, s) (q', s') ↔
      match A.trans q with
      | .false | .true | .prop _ | .negProp _ => False
      | .state q₀ => q' = q₀ ∧ s' = s
      | .and q₁ q₂ | .or q₁ q₂ => (q' = q₁ ∨ q' = q₂) ∧ s' = s
      | .box q₀ | .diamond q₀ => q' = q₀ ∧ K.rel s s' :=
  Iff.rfl

/-- `A` accepts pointed transition system `(K, s_I)` iff Player 0 has a winning strategy from
`(q_I, s_I)` in `G(A, K)` (`main.tex:273-275`). -/
@[expose] def Accepts (A : AlternatingTreeAutomaton P Q) (K : TransitionSystem P S) (s_I : S) :
    Prop :=
  PlayerWinsOn (A.acceptanceGame K).toGame .zero {(A.init, s_I)}

theorem accepts_iff (A : AlternatingTreeAutomaton P Q) (K : TransitionSystem P S) (s_I : S) :
    A.Accepts K s_I ↔ PlayerWinsOn (A.acceptanceGame K).toGame .zero {(A.init, s_I)} :=
  Iff.rfl

/-- Language `L(A)` of pointed transition systems accepted by `A` (`main.tex:278`). -/
@[expose] def language (A : AlternatingTreeAutomaton P Q) (S : Type*) :
    Set (PointedTransitionSystem P S) :=
  { ks | A.Accepts ks.system ks.init }

@[simp]
theorem mem_language_iff (A : AlternatingTreeAutomaton P Q) (ks : PointedTransitionSystem P S) :
    ks ∈ A.language S ↔ A.Accepts ks.system ks.init :=
  Iff.rfl

end AlternatingTreeAutomaton

/-! ### Section 4.4–4.5: Tarski–Knaster Fixpoint Theorem (from `Mathlib.Order.FixedPoints`) -/

/-- **Tarski–Knaster Least Fixpoint Theorem** (`main.tex:399-408`): for a monotone function `f` on
a complete lattice `L`, `sInf {y | f y ≤ y}` is the least fixed point of `f`. -/
theorem tarski_knaster_lfp {L : Type*} [CompleteLattice L] (f : L →o L) :
    IsLeast (Function.fixedPoints f) (sInf { y : L | f y ≤ y }) :=
  f.isLeast_lfp

/-- **Tarski–Knaster Greatest Fixpoint Theorem** (`main.tex:406`): for a monotone function `f` on a
complete lattice `L`, `sSup {y | y ≤ f y}` is the greatest fixed point of `f`. -/
theorem tarski_knaster_gfp {L : Type*} [CompleteLattice L] (f : L →o L) :
    IsGreatest (Function.fixedPoints f) (sSup { y : L | y ≤ f y }) :=
  f.isGreatest_gfp

/-- On a finite complete lattice, the least fixed point of a monotone map equals the supremum of the
ascending chain `⊥ ≤ f ⊥ ≤ f^[2] ⊥ ≤ …` (`main.tex:446`). -/
theorem lfp_eq_sSup_iterate_finite {L : Type*} [CompleteLattice L] [Finite L] (f : L →o L) :
    f.lfp = ⨆ n : ℕ, f^[n] ⊥ := by
  have hmono : Monotone fun n : ℕ => f^[n] ⊥ := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact bot_le
    | succ k ih => simpa only [Function.iterate_succ_apply'] using f.monotone ih
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ f^[i] ⊥ = f^[j] ⊥ := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun n : ℕ => f^[n] ⊥) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (h a b hlt)
      · rfl
      · exact absurd hab.symm (h b a hgt)
    have _ : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  have hstep : f^[i + 1] ⊥ = f^[i] ⊥ :=
    le_antisymm (heq ▸ hmono (Nat.succ_le_of_lt hij)) (hmono (Nat.le_succ i))
  have hfix : f (f^[i] ⊥) = f^[i] ⊥ := by
    simpa only [Function.iterate_succ_apply'] using hstep
  have hle_sup : ∀ n, f^[n] ⊥ ≤ f.lfp := by
    intro n
    induction n with
    | zero => exact bot_le
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (f.monotone ih).trans f.map_lfp.le
  refine le_antisymm ?_ (iSup_le hle_sup)
  exact (f.lfp_le hfix.le).trans (le_iSup (fun n => f^[n] ⊥) i)

/-- On a finite complete lattice, the greatest fixed point of a monotone map equals the infimum of
the descending chain `⊤ ≥ f ⊤ ≥ f^[2] ⊤ ≥ …` (`main.tex:448`). -/
theorem gfp_eq_sInf_iterate_finite {L : Type*} [CompleteLattice L] [Finite L] (f : L →o L) :
    f.gfp = ⨅ n : ℕ, f^[n] ⊤ :=
  lfp_eq_sSup_iterate_finite (L := Lᵒᵈ) f.dual

/-! ### Section 4: Modal $\mu$-Calculus Syntax, Alternation Depth, and Semantics -/

/-- Modal $\mu$-calculus formulas `L_μ` over atomic propositions `P` (`main.tex:300-310`). -/
inductive MuFormula (P : Type*) where
  /-- Falsity (`⊥`). -/
  | bot : MuFormula P
  /-- Truth (`⊤`). -/
  | top : MuFormula P
  /-- Positive propositional variable (`p`). -/
  | var : P → MuFormula P
  /-- Negated propositional variable (`¬ p`). -/
  | negVar : P → MuFormula P
  /-- Disjunction (`φ₁ ∨ φ₂`). -/
  | or : MuFormula P → MuFormula P → MuFormula P
  /-- Conjunction (`φ₁ ∧ φ₂`). -/
  | and : MuFormula P → MuFormula P → MuFormula P
  /-- Universal modality (`□ φ`). -/
  | box : MuFormula P → MuFormula P
  /-- Existential modality (`◇ φ`). -/
  | diamond : MuFormula P → MuFormula P
  /-- Least fixpoint (`μ p . φ`). -/
  | mu : P → MuFormula P → MuFormula P
  /-- Greatest fixpoint (`ν p . φ`). -/
  | nu : P → MuFormula P → MuFormula P
  deriving DecidableEq

namespace MuFormula

variable {P : Type*}

/-- Predicate stating that `p` occurs only positively (never as a free `negVar p`) in `φ`
(`main.tex:308`). -/
@[expose] def PositiveIn (p : P) : MuFormula P → Prop
  | .bot | .top | .var _ => True
  | .negVar q => q ≠ p
  | .or φ₁ φ₂ | .and φ₁ φ₂ => PositiveIn p φ₁ ∧ PositiveIn p φ₂
  | .box φ | .diamond φ => PositiveIn p φ
  | .mu q φ | .nu q φ => q = p ∨ PositiveIn p φ

@[simp] theorem positiveIn_bot (p : P) : PositiveIn p .bot := trivial
@[simp] theorem positiveIn_top (p : P) : PositiveIn p .top := trivial
@[simp] theorem positiveIn_var (p q : P) : PositiveIn p (.var q) := trivial
@[simp] theorem positiveIn_negVar (p q : P) : PositiveIn p (.negVar q) ↔ q ≠ p := Iff.rfl
theorem positiveIn_or (p : P) (φ₁ φ₂ : MuFormula P) :
    PositiveIn p (.or φ₁ φ₂) ↔ PositiveIn p φ₁ ∧ PositiveIn p φ₂ := Iff.rfl
theorem positiveIn_and (p : P) (φ₁ φ₂ : MuFormula P) :
    PositiveIn p (.and φ₁ φ₂) ↔ PositiveIn p φ₁ ∧ PositiveIn p φ₂ := Iff.rfl
@[simp] theorem positiveIn_box (p : P) (φ : MuFormula P) :
    PositiveIn p (.box φ) ↔ PositiveIn p φ := Iff.rfl
@[simp] theorem positiveIn_diamond (p : P) (φ : MuFormula P) :
    PositiveIn p (.diamond φ) ↔ PositiveIn p φ := Iff.rfl
theorem positiveIn_mu (p q : P) (φ : MuFormula P) :
    PositiveIn p (.mu q φ) ↔ q = p ∨ PositiveIn p φ := Iff.rfl
theorem positiveIn_nu (p q : P) (φ : MuFormula P) :
    PositiveIn p (.nu q φ) ↔ q = p ∨ PositiveIn p φ := Iff.rfl

/-- Syntactic well-formedness (`main.tex:308`): every bound variable of a fixpoint operator occurs
only positively in its body. -/
@[expose] def WellFormed : MuFormula P → Prop
  | .bot | .top | .var _ | .negVar _ => True
  | .or φ₁ φ₂ | .and φ₁ φ₂ => WellFormed φ₁ ∧ WellFormed φ₂
  | .box φ | .diamond φ => WellFormed φ
  | .mu p φ | .nu p φ => PositiveIn p φ ∧ WellFormed φ

@[simp] theorem wellFormed_bot : (MuFormula.bot (P := P)).WellFormed := trivial
@[simp] theorem wellFormed_top : (MuFormula.top (P := P)).WellFormed := trivial
@[simp] theorem wellFormed_var (p : P) : (MuFormula.var p).WellFormed := trivial
@[simp] theorem wellFormed_negVar (p : P) : (MuFormula.negVar p).WellFormed := trivial
theorem wellFormed_or (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).WellFormed ↔ φ₁.WellFormed ∧ φ₂.WellFormed := Iff.rfl
theorem wellFormed_and (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).WellFormed ↔ φ₁.WellFormed ∧ φ₂.WellFormed := Iff.rfl
@[simp] theorem wellFormed_box (φ : MuFormula P) :
    (MuFormula.box φ).WellFormed ↔ φ.WellFormed := Iff.rfl
@[simp] theorem wellFormed_diamond (φ : MuFormula P) :
    (MuFormula.diamond φ).WellFormed ↔ φ.WellFormed := Iff.rfl
theorem wellFormed_mu (p : P) (φ : MuFormula P) :
    (MuFormula.mu p φ).WellFormed ↔ PositiveIn p φ ∧ φ.WellFormed := Iff.rfl
theorem wellFormed_nu (p : P) (φ : MuFormula P) :
    (MuFormula.nu p φ).WellFormed ↔ PositiveIn p φ ∧ φ.WellFormed := Iff.rfl

/-- Set `free(φ)` of free variables of a formula (`main.tex:313-319`). -/
@[expose] def freeVars [DecidableEq P] : MuFormula P → Finset P
  | .bot | .top => ∅
  | .var p | .negVar p => {p}
  | .or φ₁ φ₂ | .and φ₁ φ₂ => freeVars φ₁ ∪ freeVars φ₂
  | .box φ | .diamond φ => freeVars φ
  | .mu p φ | .nu p φ => (freeVars φ).erase p

@[simp] theorem freeVars_bot [DecidableEq P] : (MuFormula.bot (P := P)).freeVars = ∅ := rfl
@[simp] theorem freeVars_top [DecidableEq P] : (MuFormula.top (P := P)).freeVars = ∅ := rfl
@[simp] theorem freeVars_var [DecidableEq P] (p : P) : (MuFormula.var p).freeVars = {p} := rfl
@[simp] theorem freeVars_negVar [DecidableEq P] (p : P) :
    (MuFormula.negVar p).freeVars = {p} := rfl
@[simp] theorem freeVars_or [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).freeVars = φ₁.freeVars ∪ φ₂.freeVars := rfl
@[simp] theorem freeVars_and [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).freeVars = φ₁.freeVars ∪ φ₂.freeVars := rfl
@[simp] theorem freeVars_box [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.box φ).freeVars = φ.freeVars := rfl
@[simp] theorem freeVars_diamond [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.diamond φ).freeVars = φ.freeVars := rfl
@[simp] theorem freeVars_mu [DecidableEq P] (p : P) (φ : MuFormula P) :
    (MuFormula.mu p φ).freeVars = φ.freeVars.erase p := rfl
@[simp] theorem freeVars_nu [DecidableEq P] (p : P) (φ : MuFormula P) :
    (MuFormula.nu p φ).freeVars = φ.freeVars.erase p := rfl

/-- Set of variables bound by some `μ` or `ν` operator in `φ`. -/
@[expose] def boundVars [DecidableEq P] : MuFormula P → Finset P
  | .bot | .top | .var _ | .negVar _ => ∅
  | .or φ₁ φ₂ | .and φ₁ φ₂ => boundVars φ₁ ∪ boundVars φ₂
  | .box φ | .diamond φ => boundVars φ
  | .mu p φ | .nu p φ => insert p (boundVars φ)

@[simp] theorem boundVars_bot [DecidableEq P] : (MuFormula.bot (P := P)).boundVars = ∅ := rfl
@[simp] theorem boundVars_top [DecidableEq P] : (MuFormula.top (P := P)).boundVars = ∅ := rfl
@[simp] theorem boundVars_var [DecidableEq P] (p : P) : (MuFormula.var p).boundVars = ∅ := rfl
@[simp] theorem boundVars_negVar [DecidableEq P] (p : P) :
    (MuFormula.negVar p).boundVars = ∅ := rfl
@[simp] theorem boundVars_or [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).boundVars = φ₁.boundVars ∪ φ₂.boundVars := rfl
@[simp] theorem boundVars_and [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).boundVars = φ₁.boundVars ∪ φ₂.boundVars := rfl
@[simp] theorem boundVars_box [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.box φ).boundVars = φ.boundVars := rfl
@[simp] theorem boundVars_diamond [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.diamond φ).boundVars = φ.boundVars := rfl
@[simp] theorem boundVars_mu [DecidableEq P] (p : P) (φ : MuFormula P) :
    (MuFormula.mu p φ).boundVars = insert p φ.boundVars := rfl
@[simp] theorem boundVars_nu [DecidableEq P] (p : P) (φ : MuFormula P) :
    (MuFormula.nu p φ).boundVars = insert p φ.boundVars := rfl

/-- Predicate identifying least-fixpoint formulas `F_μ` (`main.tex:323`). -/
@[expose] def isMu : MuFormula P → Bool
  | .mu _ _ => true
  | _ => false

@[simp] theorem isMu_bot : (MuFormula.bot (P := P)).isMu = false := rfl
@[simp] theorem isMu_top : (MuFormula.top (P := P)).isMu = false := rfl
@[simp] theorem isMu_var (p : P) : (MuFormula.var p).isMu = false := rfl
@[simp] theorem isMu_negVar (p : P) : (MuFormula.negVar p).isMu = false := rfl
@[simp] theorem isMu_or (φ₁ φ₂ : MuFormula P) : (MuFormula.or φ₁ φ₂).isMu = false := rfl
@[simp] theorem isMu_and (φ₁ φ₂ : MuFormula P) : (MuFormula.and φ₁ φ₂).isMu = false := rfl
@[simp] theorem isMu_box (φ : MuFormula P) : (MuFormula.box φ).isMu = false := rfl
@[simp] theorem isMu_diamond (φ : MuFormula P) : (MuFormula.diamond φ).isMu = false := rfl
@[simp] theorem isMu_mu (p : P) (φ : MuFormula P) : (MuFormula.mu p φ).isMu = true := rfl
@[simp] theorem isMu_nu (p : P) (φ : MuFormula P) : (MuFormula.nu p φ).isMu = false := rfl

/-- Predicate identifying greatest-fixpoint formulas `F_ν` (`main.tex:324`). -/
@[expose] def isNu : MuFormula P → Bool
  | .nu _ _ => true
  | _ => false

@[simp] theorem isNu_bot : (MuFormula.bot (P := P)).isNu = false := rfl
@[simp] theorem isNu_top : (MuFormula.top (P := P)).isNu = false := rfl
@[simp] theorem isNu_var (p : P) : (MuFormula.var p).isNu = false := rfl
@[simp] theorem isNu_negVar (p : P) : (MuFormula.negVar p).isNu = false := rfl
@[simp] theorem isNu_or (φ₁ φ₂ : MuFormula P) : (MuFormula.or φ₁ φ₂).isNu = false := rfl
@[simp] theorem isNu_and (φ₁ φ₂ : MuFormula P) : (MuFormula.and φ₁ φ₂).isNu = false := rfl
@[simp] theorem isNu_box (φ : MuFormula P) : (MuFormula.box φ).isNu = false := rfl
@[simp] theorem isNu_diamond (φ : MuFormula P) : (MuFormula.diamond φ).isNu = false := rfl
@[simp] theorem isNu_mu (p : P) (φ : MuFormula P) : (MuFormula.mu p φ).isNu = false := rfl
@[simp] theorem isNu_nu (p : P) (φ : MuFormula P) : (MuFormula.nu p φ).isNu = true := rfl

/-- Predicate identifying fixpoint formulas `F_η = F_μ ∪ F_ν` (`main.tex:327`). -/
@[expose] def isFixpoint (φ : MuFormula P) : Bool :=
  φ.isMu || φ.isNu

theorem isFixpoint_eq_or (φ : MuFormula P) : φ.isFixpoint = (φ.isMu || φ.isNu) := rfl
@[simp] theorem isFixpoint_bot : (MuFormula.bot (P := P)).isFixpoint = false := rfl
@[simp] theorem isFixpoint_top : (MuFormula.top (P := P)).isFixpoint = false := rfl
@[simp] theorem isFixpoint_var (p : P) : (MuFormula.var p).isFixpoint = false := rfl
@[simp] theorem isFixpoint_negVar (p : P) : (MuFormula.negVar p).isFixpoint = false := rfl
@[simp] theorem isFixpoint_or (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).isFixpoint = false := rfl
@[simp] theorem isFixpoint_and (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).isFixpoint = false := rfl
@[simp] theorem isFixpoint_box (φ : MuFormula P) : (MuFormula.box φ).isFixpoint = false := rfl
@[simp] theorem isFixpoint_diamond (φ : MuFormula P) :
    (MuFormula.diamond φ).isFixpoint = false := rfl
@[simp] theorem isFixpoint_mu (p : P) (φ : MuFormula P) :
    (MuFormula.mu p φ).isFixpoint = true := rfl
@[simp] theorem isFixpoint_nu (p : P) (φ : MuFormula P) :
    (MuFormula.nu p φ).isFixpoint = true := rfl

/-- Finite set `Sub(φ)` of subformulas of `φ` (`main.tex:463-470`). -/
@[expose] def subformulas [DecidableEq P] : MuFormula P → Finset (MuFormula P)
  | .bot => {.bot}
  | .top => {.top}
  | .var p => {.var p}
  | .negVar p => {.negVar p}
  | .or φ₁ φ₂ => insert (.or φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂)
  | .and φ₁ φ₂ => insert (.and φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂)
  | .box φ => insert (.box φ) (subformulas φ)
  | .diamond φ => insert (.diamond φ) (subformulas φ)
  | .mu p φ => insert (.mu p φ) (subformulas φ)
  | .nu p φ => insert (.nu p φ) (subformulas φ)

@[simp] theorem subformulas_bot [DecidableEq P] :
    (MuFormula.bot (P := P)).subformulas = {.bot} := rfl
@[simp] theorem subformulas_top [DecidableEq P] :
    (MuFormula.top (P := P)).subformulas = {.top} := rfl
@[simp] theorem subformulas_var [DecidableEq P] (p : P) :
    (MuFormula.var p).subformulas = {.var p} := rfl
@[simp] theorem subformulas_negVar [DecidableEq P] (p : P) :
    (MuFormula.negVar p).subformulas = {.negVar p} := rfl
@[simp] theorem subformulas_or [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).subformulas =
      insert (.or φ₁ φ₂) (φ₁.subformulas ∪ φ₂.subformulas) := rfl
@[simp] theorem subformulas_and [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).subformulas =
      insert (.and φ₁ φ₂) (φ₁.subformulas ∪ φ₂.subformulas) := rfl
@[simp] theorem subformulas_box [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.box φ).subformulas = insert (.box φ) φ.subformulas := rfl
@[simp] theorem subformulas_diamond [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.diamond φ).subformulas = insert (.diamond φ) φ.subformulas := rfl
@[simp] theorem subformulas_mu [DecidableEq P] (p : P) (φ : MuFormula P) :
    (MuFormula.mu p φ).subformulas = insert (.mu p φ) φ.subformulas := rfl
@[simp] theorem subformulas_nu [DecidableEq P] (p : P) (φ : MuFormula P) :
    (MuFormula.nu p φ).subformulas = insert (.nu p φ) φ.subformulas := rfl

@[simp]
theorem self_mem_subformulas [DecidableEq P] (φ : MuFormula P) : φ ∈ subformulas φ := by
  cases φ <;> simp

/-- Syntax-tree size of a formula, used for well-founded recursion on subformulas. -/
@[expose] def size : MuFormula P → ℕ
  | .bot | .top | .var _ | .negVar _ => 1
  | .or φ₁ φ₂ | .and φ₁ φ₂ => size φ₁ + size φ₂ + 1
  | .box φ | .diamond φ | .mu _ φ | .nu _ φ => size φ + 1

@[simp] theorem size_bot : (MuFormula.bot (P := P)).size = 1 := rfl
@[simp] theorem size_top : (MuFormula.top (P := P)).size = 1 := rfl
@[simp] theorem size_var (p : P) : (MuFormula.var p).size = 1 := rfl
@[simp] theorem size_negVar (p : P) : (MuFormula.negVar p).size = 1 := rfl
@[simp] theorem size_or (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).size = φ₁.size + φ₂.size + 1 := rfl
@[simp] theorem size_and (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).size = φ₁.size + φ₂.size + 1 := rfl
@[simp] theorem size_box (φ : MuFormula P) : (MuFormula.box φ).size = φ.size + 1 := rfl
@[simp] theorem size_diamond (φ : MuFormula P) : (MuFormula.diamond φ).size = φ.size + 1 := rfl
@[simp] theorem size_mu (p : P) (φ : MuFormula P) : (MuFormula.mu p φ).size = φ.size + 1 := rfl
@[simp] theorem size_nu (p : P) (φ : MuFormula P) : (MuFormula.nu p φ).size = φ.size + 1 := rfl

theorem size_pos (φ : MuFormula P) : 0 < φ.size := by
  cases φ <;> simp [size]

theorem size_le_of_mem_subformulas [DecidableEq P] {φ ψ : MuFormula P}
    (h : ψ ∈ subformulas φ) : ψ.size ≤ φ.size := by
  induction φ generalizing ψ with
  | bot | top | var _ | negVar _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact le_rfl
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact le_rfl
    · have := ih₁ h₁; simp only [size]; omega
    · have := ih₂ h₂; simp only [size]; omega
  | box φ ih | diamond φ ih | mu _ φ ih | nu _ φ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact le_rfl
    · have := ih h'; simp only [size]; omega

theorem subformulas_subset_of_mem [DecidableEq P] {φ ψ : MuFormula P}
    (h : ψ ∈ subformulas φ) : subformulas ψ ⊆ subformulas φ := by
  induction φ generalizing ψ with
  | bot | top | var _ | negVar _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.refl _
    · exact (ih₁ h₁).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h₂).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box φ ih | diamond φ ih | mu _ φ ih | nu _ φ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact (ih h').trans (Finset.subset_insert _ _)

/-- Syntactic alternation depth `α(φ)` (`main.tex:333-343`). -/
@[expose] def alternationDepth [DecidableEq P] : MuFormula P → ℕ
  | .bot | .top | .var _ | .negVar _ => 0
  | .or φ₁ φ₂ | .and φ₁ φ₂ => max (alternationDepth φ₁) (alternationDepth φ₂)
  | .box φ | .diamond φ => alternationDepth φ
  | .mu p ψ =>
      let base := max 1 (alternationDepth ψ)
      let nested := (subformulas ψ).attach.sup fun ⟨θ, hθ⟩ =>
        match θ, hθ with
        | .nu p' ψ', hθ' =>
            have hlt : (MuFormula.nu p' ψ').size < (MuFormula.mu p ψ).size := by
              have hsz := size_le_of_mem_subformulas hθ'
              simp only [size] at hsz ⊢
              omega
            if p ∈ freeVars (.nu p' ψ') then alternationDepth (.nu p' ψ') + 1 else 0
        | _, _ => 0
      max base nested
  | .nu p ψ =>
      let base := max 1 (alternationDepth ψ)
      let nested := (subformulas ψ).attach.sup fun ⟨θ, hθ⟩ =>
        match θ, hθ with
        | .mu p' ψ', hθ' =>
            have hlt : (MuFormula.mu p' ψ').size < (MuFormula.nu p ψ).size := by
              have hsz := size_le_of_mem_subformulas hθ'
              simp only [size] at hsz ⊢
              omega
            if p ∈ freeVars (.mu p' ψ') then alternationDepth (.mu p' ψ') + 1 else 0
        | _, _ => 0
      max base nested
termination_by φ => φ.size
decreasing_by
  all_goals first | exact hlt | (simp only [size]; omega)

@[simp] theorem alternationDepth_bot [DecidableEq P] :
    (MuFormula.bot (P := P)).alternationDepth = 0 := by rw [alternationDepth.eq_1]
@[simp] theorem alternationDepth_top [DecidableEq P] :
    (MuFormula.top (P := P)).alternationDepth = 0 := by rw [alternationDepth.eq_2]
@[simp] theorem alternationDepth_var [DecidableEq P] (p : P) :
    (MuFormula.var p).alternationDepth = 0 := by rw [alternationDepth.eq_3]
@[simp] theorem alternationDepth_negVar [DecidableEq P] (p : P) :
    (MuFormula.negVar p).alternationDepth = 0 := by rw [alternationDepth.eq_4]
@[simp] theorem alternationDepth_or [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).alternationDepth = max φ₁.alternationDepth φ₂.alternationDepth := by
  rw [alternationDepth.eq_5]
@[simp] theorem alternationDepth_and [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).alternationDepth = max φ₁.alternationDepth φ₂.alternationDepth := by
  rw [alternationDepth.eq_6]
@[simp] theorem alternationDepth_box [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.box φ).alternationDepth = φ.alternationDepth := by rw [alternationDepth.eq_7]
@[simp] theorem alternationDepth_diamond [DecidableEq P] (φ : MuFormula P) :
    (MuFormula.diamond φ).alternationDepth = φ.alternationDepth := by rw [alternationDepth.eq_8]

theorem alternationDepth_mu [DecidableEq P] (p : P) (ψ : MuFormula P) :
    (MuFormula.mu p ψ).alternationDepth =
      max (max 1 ψ.alternationDepth) ((subformulas ψ).attach.sup fun ⟨θ, _⟩ =>
        match θ with
        | .nu p' ψ' => if p ∈ freeVars (.nu p' ψ') then alternationDepth (.nu p' ψ') + 1 else 0
        | _ => 0) := by
  rw [alternationDepth.eq_9]

theorem alternationDepth_nu [DecidableEq P] (p : P) (ψ : MuFormula P) :
    (MuFormula.nu p ψ).alternationDepth =
      max (max 1 ψ.alternationDepth) ((subformulas ψ).attach.sup fun ⟨θ, _⟩ =>
        match θ with
        | .mu p' ψ' => if p ∈ freeVars (.mu p' ψ') then alternationDepth (.mu p' ψ') + 1 else 0
        | _ => 0) := by
  rw [alternationDepth.eq_10]

/-- Variable bound at the top level of a fixpoint formula, if any. -/
@[expose] def boundVar? : MuFormula P → Option P
  | .mu p _ | .nu p _ => some p
  | _ => none

@[simp] theorem boundVar?_bot : (MuFormula.bot (P := P)).boundVar? = none := rfl
@[simp] theorem boundVar?_top : (MuFormula.top (P := P)).boundVar? = none := rfl
@[simp] theorem boundVar?_var (p : P) : (MuFormula.var p).boundVar? = none := rfl
@[simp] theorem boundVar?_negVar (p : P) : (MuFormula.negVar p).boundVar? = none := rfl
@[simp] theorem boundVar?_or (φ₁ φ₂ : MuFormula P) :
    (MuFormula.or φ₁ φ₂).boundVar? = none := rfl
@[simp] theorem boundVar?_and (φ₁ φ₂ : MuFormula P) :
    (MuFormula.and φ₁ φ₂).boundVar? = none := rfl
@[simp] theorem boundVar?_box (φ : MuFormula P) : (MuFormula.box φ).boundVar? = none := rfl
@[simp] theorem boundVar?_diamond (φ : MuFormula P) :
    (MuFormula.diamond φ).boundVar? = none := rfl
@[simp] theorem boundVar?_mu (p : P) (φ : MuFormula P) :
    (MuFormula.mu p φ).boundVar? = some p := rfl
@[simp] theorem boundVar?_nu (p : P) (φ : MuFormula P) :
    (MuFormula.nu p φ).boundVar? = some p := rfl

/-- Normal form (well-namedness) of a modal $\mu$-calculus formula (`main.tex:477`):
(1) `WellFormed φ` (bound variables occur only positively),
(2) every bound variable is bound by a unique fixpoint subformula of `φ`, and
(3) no variable is both free and bound in `φ`. -/
structure NormalForm [DecidableEq P] (φ : MuFormula P) : Prop where
  /-- Bound variables occur only positively in their bodies. -/
  wellFormed : φ.WellFormed
  /-- Each bound variable has a unique defining fixpoint subformula in `φ`. -/
  uniqueBinder : ∀ θ₁ ∈ subformulas φ, ∀ θ₂ ∈ subformulas φ, ∀ p : P,
    θ₁.boundVar? = some p → θ₂.boundVar? = some p → θ₁ = θ₂
  /-- Free and bound variables of `φ` are disjoint. -/
  disjointFreeBound : Disjoint (freeVars φ) (boundVars φ)

/-- Semantics `‖φ‖_K ⊆ S` of a modal $\mu$-calculus formula in a transition system `K`
(`main.tex:411-445`). -/
noncomputable def eval [DecidableEq P] {S : Type*} (K : TransitionSystem P S) :
    MuFormula P → Set S
  | .bot => ∅
  | .top => Set.univ
  | .var p => K.propSet p
  | .negVar p => (K.propSet p)ᶜ
  | .or φ₁ φ₂ => eval K φ₁ ∪ eval K φ₂
  | .and φ₁ φ₂ => eval K φ₁ ∩ eval K φ₂
  | .box φ => { s | ∀ s', K.rel s s' → s' ∈ eval K φ }
  | .diamond φ => { s | ∃ s', K.rel s s' ∧ s' ∈ eval K φ }
  | .mu p φ => ⋂₀ { S' : Set S | eval (K.updateLabel p S') φ ⊆ S' }
  | .nu p φ => ⋃₀ { S' : Set S | S' ⊆ eval (K.updateLabel p S') φ }

/-- Satisfaction `(K, s) ⊨ φ` iff `s ∈ ‖φ‖_K` (`main.tex:422`). -/
@[expose] def Satisfies [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (s : S)
    (φ : MuFormula P) : Prop :=
  s ∈ eval K φ

theorem satisfies_iff [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (s : S)
    (φ : MuFormula P) :
    Satisfies K s φ ↔ s ∈ eval K φ :=
  Iff.rfl

/-- Semantic equivalence `φ ≡ ψ` across all pointed transition systems over a state type `S`
(`main.tex:422`). -/
@[expose] def EquivOn [DecidableEq P] (S : Type*) (φ ψ : MuFormula P) : Prop :=
  ∀ (K : TransitionSystem P S) (s : S), Satisfies K s φ ↔ Satisfies K s ψ

/-- Language `L(φ)` of pointed transition systems over `S` satisfying `φ` (`main.tex:569`). -/
@[expose] def formulaLanguage [DecidableEq P] (φ : MuFormula P) (S : Type*) :
    Set (PointedTransitionSystem P S) :=
  { ks | Satisfies ks.system ks.init φ }

@[simp]
theorem mem_formulaLanguage_iff [DecidableEq P] {S : Type*} (φ : MuFormula P)
    (ks : PointedTransitionSystem P S) :
    ks ∈ φ.formulaLanguage S ↔ Satisfies ks.system ks.init φ :=
  Iff.rfl

@[simp]
theorem eval_bot [DecidableEq P] {S : Type*} (K : TransitionSystem P S) :
    eval K .bot = ∅ := by rfl

@[simp]
theorem eval_top [DecidableEq P] {S : Type*} (K : TransitionSystem P S) :
    eval K .top = Set.univ := by rfl

@[simp]
theorem eval_var [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (p : P) :
    eval K (.var p) = K.propSet p := by rfl

@[simp]
theorem eval_negVar [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (p : P) :
    eval K (.negVar p) = (K.propSet p)ᶜ := by rfl

@[simp]
theorem eval_or [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (φ₁ φ₂ : MuFormula P) :
    eval K (.or φ₁ φ₂) = eval K φ₁ ∪ eval K φ₂ := by rfl

@[simp]
theorem eval_and [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (φ₁ φ₂ : MuFormula P) :
    eval K (.and φ₁ φ₂) = eval K φ₁ ∩ eval K φ₂ := by rfl

@[simp]
theorem mem_eval_box [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (φ : MuFormula P)
    (s : S) :
    s ∈ eval K (.box φ) ↔ ∀ s', K.rel s s' → s' ∈ eval K φ := by rfl

@[simp]
theorem mem_eval_diamond [DecidableEq P] {S : Type*} (K : TransitionSystem P S)
    (φ : MuFormula P) (s : S) :
    s ∈ eval K (.diamond φ) ↔ ∃ s', K.rel s s' ∧ s' ∈ eval K φ := by rfl

theorem eval_mu [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (p : P)
    (φ : MuFormula P) :
    eval K (.mu p φ) = ⋂₀ { S' : Set S | eval (K.updateLabel p S') φ ⊆ S' } := by rfl

theorem eval_nu [DecidableEq P] {S : Type*} (K : TransitionSystem P S) (p : P)
    (φ : MuFormula P) :
    eval K (.nu p φ) = ⋃₀ { S' : Set S | S' ⊆ eval (K.updateLabel p S') φ } := by rfl

end MuFormula

end Papers.arxiv_1602_00912
