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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Relation

/-!
# Digraphs, Distributed Automata, and Asynchronous Runs

Formalizes the graph and automaton preliminaries from Section 2 (`sec:preliminaries`) of
Fabian Reiter, *Asynchronous Distributed Automata: A Characterization of the Modal Mu-Fragment*
(`arXiv:1611.08554`, ICALP 2017).

## Main definitions

- `LabeledDigraph`, `PointedDigraph`, `IsoPointedDigraph`, `DigraphProperty`: finite nonempty
  `k`-bit labeled directed graphs over `Mathlib.Combinatorics.Digraph` and properties modulo
  isomorphism.
- `NonemptySeq`: nonempty finite state sequences with `first`, `last`, `pushlast`, and `popfirst`.
- `DistributedAutomaton`: Definition 1, traces (`IsTrace`), and quasi-acyclicity
  (`IsQuasiAcyclic`).
- `Timing`, `Config`, `DistributedAutomaton.run`: Definition 2 (asynchronous, lossless-asynchronous,
  and synchronous timings and runs), acceptance, consistency, and classes `SA`, `LA`, `AA`, `QSA`,
  `QLA`, `QAA`.

## Main results

- `DistributedAutomaton.isQuasiAcyclic_iff_acyclic` and
  `DistributedAutomaton.isQuasiAcyclic_iff_nodup`: characterizations of quasi-acyclicity on finite
  state spaces.
- `DistributedAutomaton.isAsynchronous_iff_all_univ` and
  `DistributedAutomaton.isLosslessAsynchronous_iff_all_univ`: universe-polymorphic transfer of
  asynchronous consistency.
-/

public section

namespace Papers.arxiv_1611_08554

universe u v

/-! ### Labeled Digraphs and Pointed Digraphs -/

/-- A `k`-bit labeled directed graph `(V, E, λ)` on vertex type `V`, built on `Digraph V`. -/
@[ext]
structure LabeledDigraph (k : ℕ) (V : Type u) where
  /-- The underlying directed edge relation `E ⊆ V × V`. -/
  graph : Digraph V
  /-- The `k`-bit Boolean labeling `λ : V → 𝔹^k`. -/
  label : V → Fin k → Bool

/-- An isomorphism between two `k`-bit labeled directed graphs. -/
structure LabeledDigraph.Iso {k : ℕ} {V : Type u} {W : Type v}
    (G : LabeledDigraph k V) (H : LabeledDigraph k W) where
  /-- The underlying bijection on vertices. -/
  toEquiv : V ≃ W
  /-- Preservation and reflection of directed edges. -/
  map_adj' : ∀ u v : V, G.graph.Adj u v ↔ H.graph.Adj (toEquiv u) (toEquiv v)
  /-- Preservation of node labels. -/
  map_label' : ∀ v : V, H.label (toEquiv v) = G.label v

namespace LabeledDigraph.Iso

/-- Reflexivity of labeled digraph isomorphism. -/
def refl {k : ℕ} {V : Type u} (G : LabeledDigraph k V) : G.Iso G where
  toEquiv := Equiv.refl V
  map_adj' _ _ := Iff.rfl
  map_label' _ := rfl

/-- Symmetry of labeled digraph isomorphism. -/
def symm {k : ℕ} {V : Type u} {W : Type v} {G : LabeledDigraph k V} {H : LabeledDigraph k W}
    (e : G.Iso H) : H.Iso G where
  toEquiv := e.toEquiv.symm
  map_adj' u v := by
    have h := e.map_adj' (e.toEquiv.symm u) (e.toEquiv.symm v)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  map_label' v := by
    have h := e.map_label' (e.toEquiv.symm v)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

@[simp]
theorem symm_toEquiv {k : ℕ} {V : Type u} {W : Type v}
    {G : LabeledDigraph k V} {H : LabeledDigraph k W} (e : G.Iso H) :
    e.symm.toEquiv = e.toEquiv.symm := by rfl

/-- Transitivity of labeled digraph isomorphism. -/
def trans {k : ℕ} {V : Type u} {W : Type v} {X : Type*}
    {G : LabeledDigraph k V} {H : LabeledDigraph k W} {K : LabeledDigraph k X}
    (e₁ : G.Iso H) (e₂ : H.Iso K) : G.Iso K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj' u v := (e₁.map_adj' u v).trans (e₂.map_adj' (e₁.toEquiv u) (e₁.toEquiv v))
  map_label' v := (e₂.map_label' (e₁.toEquiv v)).trans (e₁.map_label' v)

@[simp]
theorem trans_toEquiv {k : ℕ} {V : Type u} {W : Type v} {X : Type*}
    {G : LabeledDigraph k V} {H : LabeledDigraph k W} {K : LabeledDigraph k X}
    (e₁ : G.Iso H) (e₂ : H.Iso K) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

/-- Transport a labeled digraph along a bijection of vertex types. -/
def transport {k : ℕ} {V : Type u} {W : Type v} (G : LabeledDigraph k V) (e : V ≃ W) :
    LabeledDigraph k W where
  graph := ⟨fun w₁ w₂ ↦ G.graph.Adj (e.symm w₁) (e.symm w₂)⟩
  label w := G.label (e.symm w)

/-- The canonical isomorphism between `G` and `transport G e`. -/
def transportIso {k : ℕ} {V : Type u} {W : Type v} (G : LabeledDigraph k V) (e : V ≃ W) :
    G.Iso (transport G e) where
  toEquiv := e
  map_adj' _ _ := by
    simp only [transport, Equiv.symm_apply_apply]
  map_label' _ := by
    simp only [transport, Equiv.symm_apply_apply]

@[simp]
theorem transportIso_toEquiv {k : ℕ} {V : Type u} {W : Type v}
    (G : LabeledDigraph k V) (e : V ≃ W) :
    (transportIso G e).toEquiv = e := by rfl

end LabeledDigraph.Iso

/-- A canonical finite nonempty pointed `k`-bit labeled digraph on `Fin (size + 1)`. -/
@[ext]
structure PointedDigraph (k : ℕ) where
  /-- One less than the number of vertices (ensuring nonemptiness). -/
  size : ℕ
  /-- The underlying `k`-bit labeled directed graph on `Fin (size + 1)`. -/
  digraph : LabeledDigraph k (Fin (size + 1))
  /-- The distinguished root node. -/
  root : Fin (size + 1)

/-- Two pointed digraphs are isomorphic if there is a root-preserving isomorphism. -/
def PointedDigraph.IsIso {k : ℕ} (P Q : PointedDigraph k) : Prop :=
  ∃ e : P.digraph.Iso Q.digraph, e.toEquiv P.root = Q.root

theorem PointedDigraph.isIso_iff {k : ℕ} (P Q : PointedDigraph k) :
    P.IsIso Q ↔ ∃ e : P.digraph.Iso Q.digraph, e.toEquiv P.root = Q.root := by rfl

/-- The equivalence relation of pointed digraph isomorphism. -/
theorem PointedDigraph.isIso_equivalence (k : ℕ) : Equivalence (@PointedDigraph.IsIso k) where
  refl P := ⟨LabeledDigraph.Iso.refl P.digraph, rfl⟩
  symm := by
    rintro P Q ⟨e, hroot⟩
    refine ⟨e.symm, ?_⟩
    rw [LabeledDigraph.Iso.symm_toEquiv, ← hroot, Equiv.symm_apply_apply]
  trans := by
    rintro P Q R ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    exact ⟨e₁.trans e₂, by rw [LabeledDigraph.Iso.trans_toEquiv, Equiv.trans_apply, h₁, h₂]⟩

/-- Setoid of finite nonempty pointed `k`-bit labeled digraphs up to isomorphism. -/
def PointedDigraph.isoSetoid (k : ℕ) : Setoid (PointedDigraph k) where
  r := PointedDigraph.IsIso
  iseqv := PointedDigraph.isIso_equivalence k

theorem PointedDigraph.isoSetoid_rel_iff {k : ℕ} (P Q : PointedDigraph k) :
    (PointedDigraph.isoSetoid k).r P Q ↔ P.IsIso Q := by rfl

/-- Finite nonempty pointed `k`-bit labeled digraphs modulo isomorphism (Section 2). -/
abbrev IsoPointedDigraph (k : ℕ) : Type :=
  Quotient (PointedDigraph.isoSetoid k)

/-- A `k`-bit digraph property: a set of pointed digraphs up to isomorphism. -/
abbrev DigraphProperty (k : ℕ) : Type :=
  Set (IsoPointedDigraph k)

/-- Convert any finite nonempty labeled digraph `(G, v)` into a canonical `PointedDigraph k`
together with an isomorphism from `G` to it. -/
theorem exists_pointedDigraph_iso {k : ℕ} {V : Type u} [Finite V] [Nonempty V]
    (G : LabeledDigraph k V) (v : V) :
    ∃ (P : PointedDigraph k) (e : G.Iso P.digraph), e.toEquiv v = P.root := by
  classical
  let _ := Fintype.ofFinite V
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let eqv : V ≃ Fin (n + 1) := (Fintype.equivFin V).trans (finCongr hn)
  exact ⟨⟨n, LabeledDigraph.Iso.transport G eqv, eqv v⟩,
    LabeledDigraph.Iso.transportIso G eqv, rfl⟩

/-! ### Nonempty State Sequences -/

/-- A finite nonempty sequence of states, supporting `first`, `last`, `pushlast`, and `popfirst`. -/
@[ext]
structure NonemptySeq (Q : Type u) where
  /-- The first element of the sequence. -/
  head : Q
  /-- The remaining elements of the sequence. -/
  tail : List Q
  deriving DecidableEq

namespace NonemptySeq

variable {Q : Type u}

/-- Convert a nonempty sequence to its underlying `List Q`. -/
def toList (s : NonemptySeq Q) : List Q := s.head :: s.tail

/-- A sequence of length `1` consisting of a single state. -/
def singleton (q : Q) : NonemptySeq Q := ⟨q, []⟩

/-- The first state of a nonempty sequence (`π.first`). -/
def first (s : NonemptySeq Q) : Q := s.head

/-- The last state of a nonempty sequence (`π.last`). -/
def last (s : NonemptySeq Q) : Q := s.tail.getLastD s.head

/-- The length of a nonempty sequence (`|π| ≥ 1`). -/
def length (s : NonemptySeq Q) : ℕ := s.tail.length + 1

/-- Append a state `q` at the back unless `q` already equals `s.last` (`π.pushlast(q)`). -/
noncomputable def pushlast (s : NonemptySeq Q) (q : Q) : NonemptySeq Q := by
  classical
  exact if s.last = q then s else ⟨s.head, s.tail ++ [q]⟩

/-- Drop the first state if the sequence has length at least `2` (`π.popfirst`). -/
def popfirst (s : NonemptySeq Q) : NonemptySeq Q :=
  match s.tail with
  | [] => s
  | q :: qs => ⟨q, qs⟩

/-- Apply a function `f` to every state in a nonempty sequence. -/
def map {R : Type v} (f : Q → R) (s : NonemptySeq Q) : NonemptySeq R :=
  ⟨f s.head, s.tail.map f⟩

@[simp]
theorem toList_mk (q : Q) (qs : List Q) :
    (⟨q, qs⟩ : NonemptySeq Q).toList = q :: qs := by rfl

@[simp]
theorem toList_ne_nil (s : NonemptySeq Q) : s.toList ≠ [] := by
  exact List.cons_ne_nil _ _

@[simp]
theorem toList_length (s : NonemptySeq Q) : s.toList.length = s.length := by rfl

theorem toList_injective : Function.Injective (@toList Q) := by
  rintro ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ h
  simp only [toList, List.cons.injEq] at h
  exact NonemptySeq.ext h.1 h.2

@[simp]
theorem singleton_head (q : Q) : (singleton q).head = q := by rfl

@[simp]
theorem singleton_tail (q : Q) : (singleton q).tail = [] := by rfl

@[simp]
theorem singleton_toList (q : Q) : (singleton q).toList = [q] := by rfl

@[simp]
theorem first_mk (q : Q) (qs : List Q) : (⟨q, qs⟩ : NonemptySeq Q).first = q := by rfl

@[simp]
theorem first_singleton (q : Q) : (singleton q).first = q := by rfl

@[simp]
theorem last_singleton (q : Q) : (singleton q).last = q := by rfl

@[simp]
theorem length_singleton (q : Q) : (singleton q).length = 1 := by rfl

@[simp]
theorem length_mk (q : Q) (qs : List Q) :
    (⟨q, qs⟩ : NonemptySeq Q).length = qs.length + 1 := by rfl

theorem length_pos (s : NonemptySeq Q) : 0 < s.length := by
  exact Nat.succ_pos _

theorem last_eq_getLast (s : NonemptySeq Q) :
    s.last = s.toList.getLast s.toList_ne_nil := by
  rcases s with ⟨h, t⟩
  cases t with
  | nil => rfl
  | cons a l =>
    simp only [last, toList, List.getLastD_cons, List.getLast_cons_cons]
    induction l generalizing a with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.getLastD_cons, List.getLast_cons_cons]
      exact ih b

@[simp]
theorem last_mk_nil (q : Q) : (⟨q, []⟩ : NonemptySeq Q).last = q := by rfl

@[simp]
theorem last_mk_cons (q₁ q₂ : Q) (qs : List Q) :
    (⟨q₁, q₂ :: qs⟩ : NonemptySeq Q).last = (⟨q₂, qs⟩ : NonemptySeq Q).last := by
  rw [last_eq_getLast, last_eq_getLast]
  simp [toList]

theorem last_mk_append_singleton (q : Q) (qs : List Q) (r : Q) :
    (⟨q, qs ++ [r]⟩ : NonemptySeq Q).last = r := by
  rw [last_eq_getLast]
  simp only [toList, ← List.cons_append, List.getLast_append_singleton]

theorem mem_toList_first (s : NonemptySeq Q) : s.first ∈ s.toList := by
  simp [first, toList]

theorem mem_toList_last (s : NonemptySeq Q) : s.last ∈ s.toList := by
  rw [last_eq_getLast]
  exact List.getLast_mem _

theorem pushlast_eq_self {s : NonemptySeq Q} {q : Q} (h : s.last = q) :
    s.pushlast q = s := by
  classical
  simp [pushlast, h]

theorem pushlast_of_ne {s : NonemptySeq Q} {q : Q} (h : s.last ≠ q) :
    s.pushlast q = ⟨s.head, s.tail ++ [q]⟩ := by
  classical
  simp [pushlast, h]

@[simp]
theorem pushlast_last_self (s : NonemptySeq Q) : s.pushlast s.last = s :=
  pushlast_eq_self rfl

@[simp]
theorem first_pushlast (s : NonemptySeq Q) (q : Q) : (s.pushlast q).first = s.first := by
  by_cases h : s.last = q
  · rw [pushlast_eq_self h]
  · rw [pushlast_of_ne h]; rfl

@[simp]
theorem last_pushlast (s : NonemptySeq Q) (q : Q) : (s.pushlast q).last = q := by
  by_cases h : s.last = q
  · rw [pushlast_eq_self h, h]
  · rw [pushlast_of_ne h, last_mk_append_singleton]

theorem length_le_length_pushlast (s : NonemptySeq Q) (q : Q) :
    s.length ≤ (s.pushlast q).length := by
  by_cases h : s.last = q
  · rw [pushlast_eq_self h]
  · rw [pushlast_of_ne h]
    simp [length]

theorem length_pushlast_le_succ (s : NonemptySeq Q) (q : Q) :
    (s.pushlast q).length ≤ s.length + 1 := by
  by_cases h : s.last = q
  · rw [pushlast_eq_self h]
    exact Nat.le_succ _
  · rw [pushlast_of_ne h]
    simp [length]

theorem mem_toList_pushlast {s : NonemptySeq Q} {q x : Q} :
    x ∈ (s.pushlast q).toList → x ∈ s.toList ∨ x = q := by
  by_cases h : s.last = q
  · rw [pushlast_eq_self h]
    exact Or.inl
  · rw [pushlast_of_ne h]
    simp only [toList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (rfl | hx | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr rfl

@[simp]
theorem popfirst_singleton (q : Q) : (singleton q).popfirst = singleton q := by rfl

@[simp]
theorem popfirst_mk_cons (q₁ q₂ : Q) (qs : List Q) :
    (⟨q₁, q₂ :: qs⟩ : NonemptySeq Q).popfirst = ⟨q₂, qs⟩ := by rfl

theorem popfirst_of_length_eq_one {s : NonemptySeq Q} (h : s.length = 1) :
    s.popfirst = s := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => rfl
  | cons b bs => simp [length] at h

theorem eq_singleton_of_length_eq_one {s : NonemptySeq Q} (h : s.length = 1) :
    s = singleton s.last := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => rfl
  | cons b bs => simp [length] at h

theorem eq_singleton_first_of_length_eq_one {s : NonemptySeq Q} (h : s.length = 1) :
    s = singleton s.first := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => rfl
  | cons b bs => simp [length] at h

@[simp]
theorem last_popfirst (s : NonemptySeq Q) : s.popfirst.last = s.last := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => rfl
  | cons b bs => rw [popfirst_mk_cons, last_mk_cons]

theorem length_popfirst_of_two_le {s : NonemptySeq Q} (h : 2 ≤ s.length) :
    s.popfirst.length = s.length - 1 := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => simp [length] at h
  | cons b bs => simp [popfirst, length]

theorem mem_toList_popfirst {s : NonemptySeq Q} {x : Q} (hx : x ∈ s.popfirst.toList) :
    x ∈ s.toList := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => exact hx
  | cons b bs => exact List.mem_cons_of_mem a hx

theorem pushlast_popfirst_comm {s : NonemptySeq Q} (h : 2 ≤ s.length) (q : Q) :
    (s.pushlast q).popfirst = s.popfirst.pushlast q := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => simp [length] at h
  | cons b bs =>
    by_cases hlast : (⟨a, b :: bs⟩ : NonemptySeq Q).last = q
    · have hlast' : (⟨b, bs⟩ : NonemptySeq Q).last = q := by simpa using hlast
      rw [pushlast_eq_self hlast, popfirst_mk_cons, pushlast_eq_self hlast']
    · have hlast' : (⟨b, bs⟩ : NonemptySeq Q).last ≠ q := by simpa using hlast
      rw [pushlast_of_ne hlast, popfirst_mk_cons, pushlast_of_ne hlast']
      rfl

@[simp]
theorem popfirst_pushlast_singleton (q₁ q₂ : Q) :
    ((singleton q₁).pushlast q₂).popfirst = singleton q₂ := by
  by_cases h : q₁ = q₂
  · subst h
    rw [pushlast_eq_self (by simp), popfirst_singleton]
  · rw [pushlast_of_ne (by simpa using h)]
    rfl

@[simp]
theorem map_singleton {R : Type v} (f : Q → R) (q : Q) :
    (singleton q).map f = singleton (f q) := by rfl

@[simp]
theorem first_map {R : Type v} (f : Q → R) (s : NonemptySeq Q) :
    (s.map f).first = f s.first := by rfl

@[simp]
theorem toList_map {R : Type v} (f : Q → R) (s : NonemptySeq Q) :
    (s.map f).toList = s.toList.map f := by rfl

@[simp]
theorem last_map {R : Type v} (f : Q → R) (s : NonemptySeq Q) :
    (s.map f).last = f s.last := by
  rw [last_eq_getLast, last_eq_getLast]
  simp only [toList_map]
  exact List.getLast_map (l := s.toList) (f := f) (h := by simp)

theorem map_pushlast_of_injective {R : Type v} {f : Q → R} (hf : Function.Injective f)
    (s : NonemptySeq Q) (q : Q) :
    (s.pushlast q).map f = (s.map f).pushlast (f q) := by
  by_cases h : s.last = q
  · have h' : (s.map f).last = f q := by rw [last_map, h]
    rw [pushlast_eq_self h, pushlast_eq_self h']
  · have h' : (s.map f).last ≠ f q := by
      rw [last_map]
      exact fun heq ↦ h (hf heq)
    rw [pushlast_of_ne h, pushlast_of_ne h']
    simp [map]

@[simp]
theorem map_popfirst {R : Type v} (f : Q → R) (s : NonemptySeq Q) :
    (s.popfirst).map f = (s.map f).popfirst := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => rfl
  | cons b bs => rfl

end NonemptySeq

/-! ### Distributed Automata, Traces, and Quasi-Acyclicity (Definition 1) -/

/-- Definition 1 (Distributed Automaton): a finite-state distributed automaton with `k`-bit input
`𝒜 = (Q, ι, δ, F)`. -/
@[ext]
structure DistributedAutomaton (k : ℕ) (Q : Type u) where
  /-- Initialization function `ι : 𝔹^k → Q`. -/
  init : (Fin k → Bool) → Q
  /-- Transition function `δ : Q × 𝒫(Q) → Q`. -/
  trans : Q → Finset Q → Q
  /-- Set of accepting states `F ⊆ Q`. -/
  accept : Finset Q

namespace DistributedAutomaton

variable {k : ℕ} {Q : Type u}

/-- A strict transition step `q₁ ≠ q₂` with `δ(q₁, N) = q₂` for some `N ⊆ Q`. -/
def StrictStep (A : DistributedAutomaton k Q) (q₁ q₂ : Q) : Prop :=
  q₁ ≠ q₂ ∧ ∃ N : Finset Q, A.trans q₁ N = q₂

theorem strictStep_iff (A : DistributedAutomaton k Q) (q₁ q₂ : Q) :
    A.StrictStep q₁ q₂ ↔ q₁ ≠ q₂ ∧ ∃ N : Finset Q, A.trans q₁ N = q₂ := by rfl

/-- A trace of `A` is a finite nonempty state sequence where consecutive states are related by
`StrictStep A` (Section 2). -/
def IsTrace (A : DistributedAutomaton k Q) (s : NonemptySeq Q) : Prop :=
  List.IsChain A.StrictStep s.toList

theorem isTrace_iff (A : DistributedAutomaton k Q) (s : NonemptySeq Q) :
    A.IsTrace s ↔ List.IsChain A.StrictStep s.toList := by rfl

/-- The set of traces of `A` is finite: `A` is quasi-acyclic (Section 2). -/
def IsQuasiAcyclic (A : DistributedAutomaton k Q) : Prop :=
  { s : NonemptySeq Q | A.IsTrace s }.Finite

theorem isQuasiAcyclic_iff (A : DistributedAutomaton k Q) :
    A.IsQuasiAcyclic ↔ { s : NonemptySeq Q | A.IsTrace s }.Finite := by rfl

theorem isTrace_singleton (A : DistributedAutomaton k Q) (q : Q) :
    A.IsTrace (NonemptySeq.singleton q) := by
  simp [IsTrace]

theorem isTrace_pushlast_of_trans {A : DistributedAutomaton k Q} {s : NonemptySeq Q}
    (hs : A.IsTrace s) (N : Finset Q) :
    A.IsTrace (s.pushlast (A.trans s.last N)) := by
  by_cases h : s.last = A.trans s.last N
  · rw [NonemptySeq.pushlast_eq_self h]
    exact hs
  · rw [NonemptySeq.pushlast_of_ne h]
    change List.IsChain A.StrictStep (s.toList ++ [A.trans s.last N])
    refine List.IsChain.append hs (List.isChain_singleton _) ?_
    intro x hx y hy
    have hx' : x = s.last := by
      rw [NonemptySeq.last_eq_getLast]
      rw [List.getLast?_eq_some_getLast s.toList_ne_nil] at hx
      exact Option.some.inj hx.symm
    have hy' : y = A.trans s.last N := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    subst hx'; subst hy'
    exact ⟨h, N, rfl⟩

theorem isTrace_popfirst {A : DistributedAutomaton k Q} {s : NonemptySeq Q}
    (hs : A.IsTrace s) : A.IsTrace s.popfirst := by
  rcases s with ⟨a, l⟩
  cases l with
  | nil => exact hs
  | cons b bs =>
    exact (List.isChain_cons_cons.mp hs).2

/-- Extract a nonempty strict-step chain from any `Relation.TransGen A.StrictStep x y`. -/
private theorem exists_chain_of_transGen {A : DistributedAutomaton k Q} {x y : Q}
    (hxy : Relation.TransGen A.StrictStep x y) :
    ∃ p : List Q, p ≠ [] ∧ List.IsChain A.StrictStep (x :: p) ∧
      (x :: p).getLast (List.cons_ne_nil _ _) = y := by
  induction hxy with
  | @single b h =>
    exact ⟨[b], List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩, rfl⟩
  | @tail y' z _ hyz ih =>
    obtain ⟨p, hpne, hpch, hplast⟩ := ih
    refine ⟨p ++ [z], by simp, ?_, ?_⟩
    · rw [← List.cons_append]
      refine List.IsChain.append hpch (List.isChain_singleton _) ?_
      intro u hu v hv
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hu
      have hu' : u = y' := by
        rw [Option.mem_def, Option.some.injEq] at hu
        exact hu.symm.trans hplast
      have hv' : v = z := by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        exact hv.symm
      subst hu'; subst hv'; exact hyz
    · simp only [← List.cons_append, List.getLast_append_singleton]

/-- A strict cycle yields infinitely many distinct traces, contradicting quasi-acyclicity. -/
private theorem not_isQuasiAcyclic_of_cycle {A : DistributedAutomaton k Q} {q : Q}
    (hcyc : Relation.TransGen A.StrictStep q q) : ¬ A.IsQuasiAcyclic := by
  obtain ⟨c, hcne, hcch, hclast⟩ := exists_chain_of_transGen hcyc
  have hrep : ∀ n : ℕ, A.IsTrace ⟨q, (List.replicate n c).flatten⟩ ∧
      (q :: (List.replicate n c).flatten).getLast (List.cons_ne_nil _ _) = q := by
    intro n
    induction n with
    | zero => exact ⟨A.isTrace_singleton q, rfl⟩
    | succ n ih =>
      obtain ⟨hch, hlast⟩ := ih
      have hflat : (List.replicate (n + 1) c).flatten = (List.replicate n c).flatten ++ c := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hflat]
      refine ⟨?_, ?_⟩
      · change List.IsChain A.StrictStep ((q :: (List.replicate n c).flatten) ++ c)
        refine List.IsChain.append hch (List.IsChain.tail hcch) ?_
        intro u hu v hv
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hu
        have hu' : u = q := by
          rw [Option.mem_def, Option.some.injEq] at hu
          exact hu.symm.trans hlast
        cases c with
        | nil => exact False.elim (hcne rfl)
        | cons c0 cs =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
          subst hu'; rw [← hv]
          exact (List.isChain_cons_cons.mp hcch).1
      · have heq : q :: ((List.replicate n c).flatten ++ c) =
            (q :: (List.replicate n c).flatten) ++ c := rfl
        have hgl : (q :: ((List.replicate n c).flatten ++ c)).getLast (List.cons_ne_nil _ _) =
            c.getLast hcne := by
          simp only [heq, List.getLast_append_of_ne_nil _ hcne]
        rw [hgl]
        cases c with
        | nil => exact False.elim (hcne rfl)
        | cons c0 cs =>
          simpa only [List.getLast_cons_cons] using hclast
  intro hfin
  have hlenRep : ∀ n : ℕ, ((List.replicate n c).flatten).length = n * c.length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
      omega
  have hinj :
      Function.Injective (fun n : ℕ ↦ (⟨q, (List.replicate n c).flatten⟩ : NonemptySeq Q)) := by
    intro m n hmn
    have hlen : ((List.replicate m c).flatten).length = ((List.replicate n c).flatten).length :=
      congrArg (fun s : NonemptySeq Q ↦ s.tail.length) hmn
    rw [hlenRep m, hlenRep n] at hlen
    exact Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.mpr hcne) hlen
  have hsub : Set.range (fun n : ℕ ↦ (⟨q, (List.replicate n c).flatten⟩ : NonemptySeq Q)) ⊆
      { s : NonemptySeq Q | A.IsTrace s } := by
    rintro _ ⟨n, rfl⟩
    exact (hrep n).1
  exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

/-- Any chain with a repeated element contains a strict cycle. -/
private theorem transGen_of_isChain_not_nodup {R : Q → Q → Prop} {l : List Q}
    (hch : List.IsChain R l) (hnd : ¬ l.Nodup) : ∃ q : Q, Relation.TransGen R q q := by
  induction l with
  | nil => exact False.elim (hnd List.nodup_nil)
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    push Not at hnd
    by_cases ha : a ∈ t
    · refine ⟨a, ?_⟩
      have htrans : List.IsChain (Relation.TransGen R) (a :: t) :=
        hch.imp (fun _ _ h ↦ Relation.TransGen.single h)
      have _ : IsTrans Q (Relation.TransGen R) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
      exact htrans.rel_cons ha
    · exact ih hch.tail (hnd ha)

/-- Over a finite type `Q`, the set of duplicate-free lists is finite. -/
private theorem finite_setOf_nodup [Finite Q] : { l : List Q | l.Nodup }.Finite := by
  classical
  let _ := Fintype.ofFinite Q
  have hsub : { l : List Q | l.Nodup } ⊆
      ⋃ n : Fin (Fintype.card Q + 1), Set.range (List.ofFn : (Fin n.1 → Q) → List Q) := by
    intro l hl
    refine Set.mem_iUnion.mpr ⟨⟨l.length, Nat.lt_succ_of_le hl.length_le_card⟩,
      ⟨fun i ↦ l.get i, List.ofFn_get l⟩⟩
  exact (Set.finite_iUnion fun _ ↦ Set.finite_range _).subset hsub

/-- A finite-state distributed automaton is quasi-acyclic iff its strict transition diagram is
acyclic (no directed cycles of length `≥ 2`). -/
theorem isQuasiAcyclic_iff_acyclic [Finite Q] (A : DistributedAutomaton k Q) :
    A.IsQuasiAcyclic ↔ ∀ q : Q, ¬ Relation.TransGen A.StrictStep q q := by
  constructor
  · intro hqa q hcyc
    exact not_isQuasiAcyclic_of_cycle hcyc hqa
  · intro hacyc
    have hnodup : ∀ s : NonemptySeq Q, A.IsTrace s → s.toList.Nodup := by
      intro s hs
      by_contra hnd
      obtain ⟨q, hcyc⟩ := transGen_of_isChain_not_nodup hs hnd
      exact hacyc q hcyc
    have hsub : NonemptySeq.toList '' { s : NonemptySeq Q | A.IsTrace s } ⊆
        { l : List Q | l.Nodup } := by
      rintro _ ⟨s, hs, rfl⟩
      exact hnodup s hs
    exact (finite_setOf_nodup.subset hsub).of_finite_image NonemptySeq.toList_injective.injOn

/-- A finite-state distributed automaton is quasi-acyclic iff every trace has no repeated states. -/
theorem isQuasiAcyclic_iff_nodup [Finite Q] (A : DistributedAutomaton k Q) :
    A.IsQuasiAcyclic ↔ ∀ s : NonemptySeq Q, A.IsTrace s → s.toList.Nodup := by
  rw [isQuasiAcyclic_iff_acyclic]
  constructor
  · intro hacyc s hs
    by_contra hnd
    obtain ⟨q, hcyc⟩ := transGen_of_isChain_not_nodup hs hnd
    exact hacyc q hcyc
  · intro hnd q hcyc
    have hnot : ¬ A.IsQuasiAcyclic := not_isQuasiAcyclic_of_cycle hcyc
    apply hnot
    have hsub : NonemptySeq.toList '' { s : NonemptySeq Q | A.IsTrace s } ⊆
        { l : List Q | l.Nodup } := by
      rintro _ ⟨s, hs, rfl⟩
      exact hnd s hs
    exact (finite_setOf_nodup.subset hsub).of_finite_image NonemptySeq.toList_injective.injOn

/-- Every trace of a quasi-acyclic automaton on a finite state set `Q` has length at most `|Q|`. -/
theorem trace_length_le_card [Fintype Q] {A : DistributedAutomaton k Q}
    (hqa : A.IsQuasiAcyclic) {s : NonemptySeq Q} (hs : A.IsTrace s) :
    s.length ≤ Fintype.card Q := by
  have hnd : s.toList.Nodup := (A.isQuasiAcyclic_iff_nodup.mp hqa) s hs
  simpa [NonemptySeq.toList_length] using hnd.length_le_card

end DistributedAutomaton

/-! ### Timings, Configurations, and Asynchronous Runs (Definition 2) -/

/-- An asynchronous timing `τ = (τ₁, τ₂, ...)` of a labeled digraph `G`, indexed from `0` (so
`node t` and `edge t` encode `τ_{t+1}`), satisfying the fairness property (Section 2). -/
@[ext]
structure Timing {k : ℕ} {V : Type u} (G : LabeledDigraph k V) where
  /-- Active nodes at step `t` (`τ_{t+1}(v)`). -/
  node : ℕ → V → Bool
  /-- Active edges at step `t` (`τ_{t+1}(u, v)`). -/
  edge : ℕ → V → V → Bool
  /-- Every node is active infinitely often. -/
  fair_node : ∀ t : ℕ, ∀ v : V, ∃ t' > t, node t' v = true
  /-- Every edge of `G` is active infinitely often. -/
  fair_edge : ∀ t : ℕ, ∀ u v : V, G.graph.Adj u v → ∃ t' > t, edge t' u v = true

namespace Timing

variable {k : ℕ} {V : Type u} {W : Type v} {G : LabeledDigraph k V} {H : LabeledDigraph k W}

/-- A timing is lossless-asynchronous if whenever an edge `(u, v)` pops a message, its target node
`v` is simultaneously active (Section 2). -/
def IsLossless (T : Timing G) : Prop :=
  ∀ t : ℕ, ∀ u v : V, G.graph.Adj u v → T.edge t u v = true → T.node t v = true

theorem isLossless_iff (T : Timing G) :
    T.IsLossless ↔
      ∀ t : ℕ, ∀ u v : V, G.graph.Adj u v → T.edge t u v = true → T.node t v = true := by rfl

/-- The unique synchronous timing in which every node and every edge is active at every step. -/
def sync (G : LabeledDigraph k V) : Timing G where
  node _ _ := true
  edge _ _ _ := true
  fair_node t _ := ⟨t + 1, Nat.lt_succ_self t, rfl⟩
  fair_edge t _ _ _ := ⟨t + 1, Nat.lt_succ_self t, rfl⟩

@[simp]
theorem sync_node (G : LabeledDigraph k V) (t : ℕ) (v : V) :
    (sync G).node t v = true := by rfl

@[simp]
theorem sync_edge (G : LabeledDigraph k V) (t : ℕ) (u v : V) :
    (sync G).edge t u v = true := by rfl

theorem sync_isLossless (G : LabeledDigraph k V) : (sync G).IsLossless :=
  fun _ _ _ _ _ ↦ rfl

/-- Transport a timing along a labeled digraph isomorphism. -/
def mapIso (e : G.Iso H) (T : Timing G) : Timing H where
  node t w := T.node t (e.toEquiv.symm w)
  edge t w₁ w₂ := T.edge t (e.toEquiv.symm w₁) (e.toEquiv.symm w₂)
  fair_node t w := T.fair_node t (e.toEquiv.symm w)
  fair_edge t w₁ w₂ hadj :=
    T.fair_edge t (e.toEquiv.symm w₁) (e.toEquiv.symm w₂) ((e.symm.map_adj' w₁ w₂).mp hadj)

@[simp]
theorem mapIso_node (e : G.Iso H) (T : Timing G) (t : ℕ) (w : W) :
    (T.mapIso e).node t w = T.node t (e.toEquiv.symm w) := by rfl

@[simp]
theorem mapIso_edge (e : G.Iso H) (T : Timing G) (t : ℕ) (w₁ w₂ : W) :
    (T.mapIso e).edge t w₁ w₂ = T.edge t (e.toEquiv.symm w₁) (e.toEquiv.symm w₂) := by rfl

theorem mapIso_isLossless (e : G.Iso H) {T : Timing G} (hT : T.IsLossless) :
    (T.mapIso e).IsLossless := by
  intro t w₁ w₂ hadj hedge
  exact hT t (e.toEquiv.symm w₁) (e.toEquiv.symm w₂) ((e.symm.map_adj' w₁ w₂).mp hadj) hedge

end Timing

/-- A configuration `ρ_t` of a distributed automaton on a digraph `G`, assigning a current state
to each node and a FIFO buffer (nonempty state sequence) to each edge. -/
@[ext]
structure Config (Q : Type u) (V : Type v) where
  /-- Current state `ρ_t(v) ∈ Q` at each node. -/
  node : V → Q
  /-- Current FIFO buffer `ρ_t(u, v)` on each edge `(u, v)`. -/
  edge : V → V → NonemptySeq Q

/-- The finite set of front states `{ ρ_t(u, v).first | (u, v) ∈ E }` visible to node `v`. -/
noncomputable def incomingFirstStates {k : ℕ} {Q : Type u} {V : Type v} [Finite Q]
    (G : LabeledDigraph k V) (c : Config Q V) (v : V) : Finset Q :=
  (Set.toFinite { q : Q | ∃ u : V, G.graph.Adj u v ∧ (c.edge u v).first = q }).toFinset

@[simp]
theorem mem_incomingFirstStates {k : ℕ} {Q : Type u} {V : Type v} [Finite Q]
    (G : LabeledDigraph k V) (c : Config Q V) (v : V) (q : Q) :
    q ∈ incomingFirstStates G c v ↔ ∃ u : V, G.graph.Adj u v ∧ (c.edge u v).first = q := by
  simp [incomingFirstStates]

namespace DistributedAutomaton

variable {k : ℕ} {Q : Type u} {V : Type v}

/-- Initial configuration `ρ₀` of `A` on `G`: each node `v` starts in `ι(λ(v))`, and every
outgoing buffer `(v, w)` starts with the length-1 sequence `[ι(λ(v))]`. -/
def initConfig (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) : Config Q V where
  node v := A.init (G.label v)
  edge u _ := NonemptySeq.singleton (A.init (G.label u))

@[simp]
theorem initConfig_node (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (v : V) :
    (A.initConfig G).node v = A.init (G.label v) := by rfl

@[simp]
theorem initConfig_edge (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (u w : V) :
    (A.initConfig G).edge u w = NonemptySeq.singleton (A.init (G.label u)) := by rfl

/-- Single step of Definition 2 (Asynchronous Run) from configuration `c` using node activity
`actNode` and edge activity `actEdge`. -/
noncomputable def runStep [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (actNode : V → Bool) (actEdge : V → V → Bool) (c : Config Q V) : Config Q V :=
  let nextNode : V → Q := fun v ↦
    if actNode v = true then A.trans (c.node v) (incomingFirstStates G c v) else c.node v
  { node := nextNode
    edge := fun u w ↦
      let pushed := (c.edge u w).pushlast (nextNode u)
      if actEdge u w = true then pushed.popfirst else pushed }

/-- Definition 2 (Asynchronous Run): the infinite sequence `ρ = (ρ₀, ρ₁, ...)` of configurations
of `A` on `G` timed by `T`. -/
noncomputable def run [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) : ℕ → Config Q V
  | 0 => A.initConfig G
  | t + 1 => A.runStep G (T.node t) (T.edge t) (A.run G T t)

/-- The synchronous run of `A` on `G` (Definition 2). -/
noncomputable def syncRun [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) :
    ℕ → Config Q V :=
  A.run G (Timing.sync G)

theorem syncRun_eq_run [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (t : ℕ) : A.syncRun G t = A.run G (Timing.sync G) t := by rfl

@[simp]
theorem run_zero [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) : A.run G T 0 = A.initConfig G := by rfl

@[simp]
theorem run_succ [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (t : ℕ) :
    A.run G T (t + 1) = A.runStep G (T.node t) (T.edge t) (A.run G T t) := by rfl

theorem run_zero_node [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (v : V) : (A.run G T 0).node v = A.init (G.label v) := by rfl

theorem run_zero_edge [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (u w : V) :
    (A.run G T 0).edge u w = NonemptySeq.singleton (A.init (G.label u)) := by rfl

theorem runStep_node_true [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    {actNode : V → Bool} {actEdge : V → V → Bool} {c : Config Q V} {v : V}
    (hv : actNode v = true) :
    (A.runStep G actNode actEdge c).node v = A.trans (c.node v) (incomingFirstStates G c v) := by
  simp [runStep, hv]

theorem runStep_node_false [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    {actNode : V → Bool} {actEdge : V → V → Bool} {c : Config Q V} {v : V}
    (hv : actNode v = false) :
    (A.runStep G actNode actEdge c).node v = c.node v := by
  simp [runStep, hv]

theorem runStep_edge_true [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    {actNode : V → Bool} {actEdge : V → V → Bool} {c : Config Q V} {u w : V}
    (he : actEdge u w = true) :
    (A.runStep G actNode actEdge c).edge u w =
      ((c.edge u w).pushlast ((A.runStep G actNode actEdge c).node u)).popfirst := by
  simp [runStep, he]

theorem runStep_edge_false [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    {actNode : V → Bool} {actEdge : V → V → Bool} {c : Config Q V} {u w : V}
    (he : actEdge u w = false) :
    (A.runStep G actNode actEdge c).edge u w =
      (c.edge u w).pushlast ((A.runStep G actNode actEdge c).node u) := by
  simp [runStep, he]

/-- At every step of any run, the last element of buffer `(u, w)` equals the current state of `u`.
-/
theorem run_edge_last [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (t : ℕ) (u w : V) :
    ((A.run G T t).edge u w).last = (A.run G T t).node u := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [run_succ, runStep]
    split_ifs <;> simp

/-- At every step of any run, every edge buffer is a valid trace of `A`. -/
theorem run_edge_isTrace [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (t : ℕ) (u w : V) :
    A.IsTrace ((A.run G T t).edge u w) := by
  induction t with
  | zero => exact A.isTrace_singleton _
  | succ t ih =>
    have hlast : ((A.run G T t).edge u w).last = (A.run G T t).node u :=
      A.run_edge_last G T t u w
    have hpush : A.IsTrace (((A.run G T t).edge u w).pushlast ((A.run G T (t + 1)).node u)) := by
      cases hact : T.node t u with
      | false =>
        rw [run_succ, A.runStep_node_false G hact, ← hlast, NonemptySeq.pushlast_last_self]
        exact ih
      | true =>
        rw [run_succ, A.runStep_node_true G hact, ← hlast]
        exact A.isTrace_pushlast_of_trans ih _
    cases hedge : T.edge t u w with
    | false =>
      rw [run_succ, A.runStep_edge_false G hedge]
      exact hpush
    | true =>
      rw [run_succ, A.runStep_edge_true G hedge]
      exact A.isTrace_popfirst hpush

/-- Every state stored in buffer `(u, w)` at time `t` was the state of `u` at some time `s ≤ t`. -/
theorem run_edge_mem_visited [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (t : ℕ) (u w : V) {q : Q} (hq : q ∈ ((A.run G T t).edge u w).toList) :
    ∃ s ≤ t, (A.run G T s).node u = q := by
  induction t with
  | zero =>
    simp only [run_zero_edge, NonemptySeq.singleton_toList, List.mem_singleton] at hq
    exact ⟨0, le_rfl, hq.symm⟩
  | succ t ih =>
    have hmem : q ∈ (((A.run G T t).edge u w).pushlast ((A.run G T (t + 1)).node u)).toList := by
      cases hedge : T.edge t u w with
      | false =>
        rw [run_succ, A.runStep_edge_false G hedge] at hq
        exact hq
      | true =>
        rw [run_succ, A.runStep_edge_true G hedge] at hq
        exact NonemptySeq.mem_toList_popfirst hq
    rcases NonemptySeq.mem_toList_pushlast hmem with hprev | rfl
    · obtain ⟨s, hs, hsq⟩ := ih hprev
      exact ⟨s, Nat.le_succ_of_le hs, hsq⟩
    · exact ⟨t + 1, le_rfl, rfl⟩

/-- In the synchronous run, every edge buffer `(u, w)` holds only the singleton `[ρ_t(u)]`. -/
theorem syncRun_edge [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (t : ℕ) (u w : V) :
    (A.syncRun G t).edge u w = NonemptySeq.singleton ((A.syncRun G t).node u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (A.runStep G ((Timing.sync G).node t) ((Timing.sync G).edge t)
      (A.syncRun G t)).edge u w = NonemptySeq.singleton ((A.syncRun G (t + 1)).node u)
    rw [A.runStep_edge_true G (Timing.sync_edge G t u w)]
    change (((A.syncRun G t).edge u w).pushlast ((A.syncRun G (t + 1)).node u)).popfirst = _
    rw [ih, NonemptySeq.popfirst_pushlast_singleton]

/-- Synchronous step equation for node states. -/
theorem syncRun_succ_node [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (t : ℕ) (v : V) :
    (A.syncRun G (t + 1)).node v =
      A.trans ((A.syncRun G t).node v) (incomingFirstStates G (A.syncRun G t) v) :=
  A.runStep_node_true G (Timing.sync_node G t v)

/-- Runs transport along labeled digraph isomorphisms. -/
theorem run_mapIso [Finite Q] {W : Type*} {H : LabeledDigraph k W}
    (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (e : G.Iso H)
    (T : Timing G) (t : ℕ) :
    (∀ v : V, (A.run H (T.mapIso e) t).node (e.toEquiv v) = (A.run G T t).node v) ∧
    (∀ u w : V, (A.run H (T.mapIso e) t).edge (e.toEquiv u) (e.toEquiv w) =
      (A.run G T t).edge u w) := by
  induction t with
  | zero =>
    constructor
    · intro v; simp only [run_zero_node, e.map_label' v]
    · intro u w; simp only [run_zero_edge, e.map_label' u]
  | succ t ih =>
    obtain ⟨ihN, ihE⟩ := ih
    have hin : ∀ v : V, incomingFirstStates H (A.run H (T.mapIso e) t) (e.toEquiv v) =
        incomingFirstStates G (A.run G T t) v := by
      intro v
      ext q
      simp only [mem_incomingFirstStates]
      constructor
      · rintro ⟨w, hadj, hq⟩
        have hadj' : G.graph.Adj (e.toEquiv.symm w) v := by
          have h := (e.symm.map_adj' w (e.toEquiv v)).mp hadj
          simpa only [LabeledDigraph.Iso.symm_toEquiv, Equiv.symm_apply_apply] using h
        refine ⟨e.toEquiv.symm w, hadj', ?_⟩
        have hEq := ihE (e.toEquiv.symm w) v
        simp only [Equiv.apply_symm_apply] at hEq
        rwa [← hEq]
      · rintro ⟨u, hadj, hq⟩
        exact ⟨e.toEquiv u, (e.map_adj' u v).mp hadj, by rw [ihE u v, hq]⟩
    have hNode : ∀ v : V,
        (A.run H (T.mapIso e) (t + 1)).node (e.toEquiv v) = (A.run G T (t + 1)).node v := by
      intro v
      cases hact : T.node t v with
      | false =>
        have hact' : (T.mapIso e).node t (e.toEquiv v) = false := by
          simp [hact]
        rw [run_succ, A.runStep_node_false H hact', run_succ, A.runStep_node_false G hact, ihN v]
      | true =>
        have hact' : (T.mapIso e).node t (e.toEquiv v) = true := by
          simp [hact]
        rw [run_succ, A.runStep_node_true H hact', run_succ, A.runStep_node_true G hact,
          ihN v, hin v]
    refine ⟨hNode, ?_⟩
    intro u w
    cases hedge : T.edge t u w with
    | false =>
      have hedge' : (T.mapIso e).edge t (e.toEquiv u) (e.toEquiv w) = false := by
        simp [hedge]
      rw [run_succ, A.runStep_edge_false H hedge', run_succ, A.runStep_edge_false G hedge]
      change ((A.run H (T.mapIso e) t).edge (e.toEquiv u) (e.toEquiv w)).pushlast
          ((A.run H (T.mapIso e) (t + 1)).node (e.toEquiv u)) =
        ((A.run G T t).edge u w).pushlast ((A.run G T (t + 1)).node u)
      rw [ihE u w, hNode u]
    | true =>
      have hedge' : (T.mapIso e).edge t (e.toEquiv u) (e.toEquiv w) = true := by
        simp [hedge]
      rw [run_succ, A.runStep_edge_true H hedge', run_succ, A.runStep_edge_true G hedge]
      change (((A.run H (T.mapIso e) t).edge (e.toEquiv u) (e.toEquiv w)).pushlast
          ((A.run H (T.mapIso e) (t + 1)).node (e.toEquiv u))).popfirst =
        (((A.run G T t).edge u w).pushlast ((A.run G T (t + 1)).node u)).popfirst
      rw [ihE u w, hNode u]

/-! ### Acceptance, Consistency, and Automaton Classes -/

/-- `A` accepts pointed digraph `(G, v)` under timing `T` if `v` visits an accepting state. -/
def AcceptsUnder [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (v : V) : Prop :=
  ∃ t : ℕ, (A.run G T t).node v ∈ A.accept

theorem acceptsUnder_iff [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (v : V) :
    A.AcceptsUnder G T v ↔ ∃ t : ℕ, (A.run G T t).node v ∈ A.accept := by rfl

/-- `A` accepts pointed digraph `(G, v)` if it accepts `(G, v)` under the synchronous timing. -/
def Accepts [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (v : V) : Prop :=
  A.AcceptsUnder G (Timing.sync G) v

theorem accepts_iff [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (v : V) :
    A.Accepts G v ↔ A.AcceptsUnder G (Timing.sync G) v := by rfl

theorem acceptsUnder_mapIso_iff [Finite Q] {W : Type*} {H : LabeledDigraph k W}
    (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (e : G.Iso H)
    (T : Timing G) (v : V) :
    A.AcceptsUnder H (T.mapIso e) (e.toEquiv v) ↔ A.AcceptsUnder G T v := by
  simp only [AcceptsUnder]
  refine exists_congr fun t ↦ ?_
  rw [(A.run_mapIso G e T t).1 v]

theorem accepts_mapIso_iff [Finite Q] {W : Type*} {H : LabeledDigraph k W}
    (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (e : G.Iso H) (v : V) :
    A.Accepts H (e.toEquiv v) ↔ A.Accepts G v := by
  have hsync : (Timing.sync G).mapIso e = Timing.sync H := by
    ext t w <;> rfl
  simpa only [Accepts, hsync] using A.acceptsUnder_mapIso_iff G e (Timing.sync G) v

/-- `A` is consistent for `G` and a set of timings `Ts` if every node either accepts under all
timings in `Ts` or under none of them (Section 2). -/
def Consistent [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (Ts : Set (Timing G)) : Prop :=
  ∀ v : V, (∀ T ∈ Ts, A.AcceptsUnder G T v) ∨ (∀ T ∈ Ts, ¬ A.AcceptsUnder G T v)

theorem consistent_iff [Finite Q] (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (Ts : Set (Timing G)) :
    A.Consistent G Ts ↔
      ∀ v : V, (∀ T ∈ Ts, A.AcceptsUnder G T v) ∨ (∀ T ∈ Ts, ¬ A.AcceptsUnder G T v) := by rfl

/-- `A` is asynchronous if it is consistent for every finite nonempty `k`-bit labeled digraph and
every set of timings (Section 2). -/
def IsAsynchronous [Finite Q] (A : DistributedAutomaton k Q) : Prop :=
  ∀ (n : ℕ) (G : LabeledDigraph k (Fin (n + 1))) (Ts : Set (Timing G)), A.Consistent G Ts

theorem isAsynchronous_iff [Finite Q] (A : DistributedAutomaton k Q) :
    A.IsAsynchronous ↔
      ∀ (n : ℕ) (G : LabeledDigraph k (Fin (n + 1))) (Ts : Set (Timing G)),
        A.Consistent G Ts := by rfl

/-- `A` is lossless-asynchronous if it is consistent for every finite nonempty `k`-bit labeled
digraph and every set of lossless-asynchronous timings (Section 2). -/
def IsLosslessAsynchronous [Finite Q] (A : DistributedAutomaton k Q) : Prop :=
  ∀ (n : ℕ) (G : LabeledDigraph k (Fin (n + 1))) (Ts : Set (Timing G)),
    (∀ T ∈ Ts, T.IsLossless) → A.Consistent G Ts

theorem isLosslessAsynchronous_iff [Finite Q] (A : DistributedAutomaton k Q) :
    A.IsLosslessAsynchronous ↔
      ∀ (n : ℕ) (G : LabeledDigraph k (Fin (n + 1))) (Ts : Set (Timing G)),
        (∀ T ∈ Ts, T.IsLossless) → A.Consistent G Ts := by rfl

theorem isAsynchronous_imp_isLosslessAsynchronous [Finite Q] {A : DistributedAutomaton k Q}
    (h : A.IsAsynchronous) : A.IsLosslessAsynchronous :=
  fun n G Ts _ ↦ h n G Ts

/-- An automaton is asynchronous iff on every finite nonempty digraph (in any universe) acceptance
under any timing coincides with synchronous acceptance. -/
theorem isAsynchronous_iff_all_univ [Finite Q] (A : DistributedAutomaton k Q) :
    A.IsAsynchronous ↔
      ∀ {W : Type v} [Finite W] [Nonempty W] (G : LabeledDigraph k W) (T : Timing G) (w : W),
        A.AcceptsUnder G T w ↔ A.Accepts G w := by
  constructor
  · intro hasync W _ _ G T w
    obtain ⟨P, e, hroot⟩ := exists_pointedDigraph_iso G w
    have hcons := hasync P.size P.digraph {T.mapIso e, Timing.sync P.digraph} P.root
    have haccT : A.AcceptsUnder P.digraph (T.mapIso e) P.root ↔ A.AcceptsUnder G T w := by
      rw [← hroot]
      exact A.acceptsUnder_mapIso_iff G e T w
    have haccS : A.AcceptsUnder P.digraph (Timing.sync P.digraph) P.root ↔ A.Accepts G w := by
      rw [← hroot]
      exact A.accepts_mapIso_iff G e w
    rcases hcons with hall | hnone
    · exact ⟨fun _ ↦ haccS.mp (hall _ (Set.mem_insert_of_mem _ rfl)),
        fun _ ↦ haccT.mp (hall _ (Set.mem_insert _ _))⟩
    · exact ⟨fun h ↦ False.elim (hnone _ (Set.mem_insert _ _) (haccT.mpr h)),
        fun h ↦ False.elim (hnone _ (Set.mem_insert_of_mem _ rfl) (haccS.mpr h))⟩
  · intro hall n G Ts v
    let e := LabeledDigraph.Iso.transportIso G (Equiv.ulift (α := Fin (n + 1))).symm
    by_cases h : A.Accepts G v
    · left
      intro T _
      have h' := (hall (W := ULift (Fin (n + 1)))
        (LabeledDigraph.Iso.transport G Equiv.ulift.symm)
        (T.mapIso e) (ULift.up v)).mpr ((A.accepts_mapIso_iff G e v).mpr h)
      exact (A.acceptsUnder_mapIso_iff G e T v).mp h'
    · right
      intro T _ hT
      have h1 := (A.acceptsUnder_mapIso_iff G e T v).mpr hT
      have h2 := (hall (W := ULift (Fin (n + 1)))
        (LabeledDigraph.Iso.transport G Equiv.ulift.symm) (T.mapIso e) (ULift.up v)).mp h1
      exact h ((A.accepts_mapIso_iff G e v).mp h2)

/-- An automaton is lossless-asynchronous iff on every finite nonempty digraph (in any universe)
acceptance under any lossless timing coincides with synchronous acceptance. -/
theorem isLosslessAsynchronous_iff_all_univ [Finite Q] (A : DistributedAutomaton k Q) :
    A.IsLosslessAsynchronous ↔
      ∀ {W : Type v} [Finite W] [Nonempty W] (G : LabeledDigraph k W) (T : Timing G),
        T.IsLossless → ∀ w : W, A.AcceptsUnder G T w ↔ A.Accepts G w := by
  constructor
  · intro hloss W _ _ G T hT w
    obtain ⟨P, e, hroot⟩ := exists_pointedDigraph_iso G w
    have hTs : ∀ T' ∈ ({T.mapIso e, Timing.sync P.digraph} : Set (Timing P.digraph)),
        T'.IsLossless := by
      rintro T' (rfl | rfl)
      · exact T.mapIso_isLossless e hT
      · exact Timing.sync_isLossless P.digraph
    have hcons := hloss P.size P.digraph {T.mapIso e, Timing.sync P.digraph} hTs P.root
    have haccT : A.AcceptsUnder P.digraph (T.mapIso e) P.root ↔ A.AcceptsUnder G T w := by
      rw [← hroot]
      exact A.acceptsUnder_mapIso_iff G e T w
    have haccS : A.AcceptsUnder P.digraph (Timing.sync P.digraph) P.root ↔ A.Accepts G w := by
      rw [← hroot]
      exact A.accepts_mapIso_iff G e w
    rcases hcons with hall | hnone
    · exact ⟨fun _ ↦ haccS.mp (hall _ (Set.mem_insert_of_mem _ rfl)),
        fun _ ↦ haccT.mp (hall _ (Set.mem_insert _ _))⟩
    · exact ⟨fun h ↦ False.elim (hnone _ (Set.mem_insert _ _) (haccT.mpr h)),
        fun h ↦ False.elim (hnone _ (Set.mem_insert_of_mem _ rfl) (haccS.mpr h))⟩
  · intro hall n G Ts hTs v
    let e := LabeledDigraph.Iso.transportIso G (Equiv.ulift (α := Fin (n + 1))).symm
    by_cases h : A.Accepts G v
    · left
      intro T hTmem
      have h' := (hall (W := ULift (Fin (n + 1)))
        (LabeledDigraph.Iso.transport G Equiv.ulift.symm)
        (T.mapIso e) (T.mapIso_isLossless e (hTs T hTmem)) (ULift.up v)).mpr
        ((A.accepts_mapIso_iff G e v).mpr h)
      exact (A.acceptsUnder_mapIso_iff G e T v).mp h'
    · right
      intro T hTmem hT
      have h1 := (A.acceptsUnder_mapIso_iff G e T v).mpr hT
      have h2 := (hall (W := ULift (Fin (n + 1)))
        (LabeledDigraph.Iso.transport G Equiv.ulift.symm)
        (T.mapIso e) (T.mapIso_isLossless e (hTs T hTmem)) (ULift.up v)).mp h1
      exact h ((A.accepts_mapIso_iff G e v).mp h2)

/-- The digraph property recognized by `A` (on pointed digraphs modulo isomorphism). -/
def Recognizes [Finite Q] (A : DistributedAutomaton k Q) : DigraphProperty k :=
  { x : IsoPointedDigraph k |
      Quotient.lift (fun P : PointedDigraph k ↦ A.Accepts P.digraph P.root)
        (by
          intro P₁ P₂ ⟨e, hroot⟩
          exact propext (by rw [← hroot]; exact (A.accepts_mapIso_iff P₁.digraph e P₁.root).symm))
        x }

@[simp]
theorem mem_recognizes_mk [Finite Q] (A : DistributedAutomaton k Q) (P : PointedDigraph k) :
    (Quotient.mk (PointedDigraph.isoSetoid k) P : IsoPointedDigraph k) ∈ A.Recognizes ↔
      A.Accepts P.digraph P.root := by rfl

/-- Transport a distributed automaton along a state-space bijection `e : Q ≃ R`. -/
def mapStates {R : Type*} [DecidableEq Q] [DecidableEq R] (e : Q ≃ R)
    (A : DistributedAutomaton k Q) : DistributedAutomaton k R where
  init s := e (A.init s)
  trans r N := e (A.trans (e.symm r) (N.image e.symm))
  accept := A.accept.image e

@[simp]
theorem mapStates_init {R : Type*} [DecidableEq Q] [DecidableEq R] (e : Q ≃ R)
    (A : DistributedAutomaton k Q) (s : Fin k → Bool) :
    (A.mapStates e).init s = e (A.init s) := by rfl

@[simp]
theorem mapStates_trans {R : Type*} [DecidableEq Q] [DecidableEq R] (e : Q ≃ R)
    (A : DistributedAutomaton k Q) (r : R) (N : Finset R) :
    (A.mapStates e).trans r N = e (A.trans (e.symm r) (N.image e.symm)) := by rfl

@[simp]
theorem mapStates_accept {R : Type*} [DecidableEq Q] [DecidableEq R] (e : Q ≃ R)
    (A : DistributedAutomaton k Q) :
    (A.mapStates e).accept = A.accept.image e := by rfl

theorem run_mapStates [Finite Q] {R : Type*} [Finite R] [DecidableEq Q] [DecidableEq R]
    (e : Q ≃ R) (A : DistributedAutomaton k Q) (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) :
    (∀ v : V, ((A.mapStates e).run G T t).node v = e ((A.run G T t).node v)) ∧
    (∀ u w : V, ((A.mapStates e).run G T t).edge u w = ((A.run G T t).edge u w).map e) := by
  induction t with
  | zero =>
    constructor
    · intro v; rfl
    · intro u w; rfl
  | succ t ih =>
    obtain ⟨ihN, ihE⟩ := ih
    have hin : ∀ v : V,
        (incomingFirstStates G ((A.mapStates e).run G T t) v).image e.symm =
          incomingFirstStates G (A.run G T t) v := by
      intro v
      ext q
      simp only [Finset.mem_image, mem_incomingFirstStates]
      constructor
      · rintro ⟨r, ⟨u, hadj, hfirst⟩, rfl⟩
        rw [ihE u v, NonemptySeq.first_map] at hfirst
        exact ⟨u, hadj, by rw [← hfirst, Equiv.symm_apply_apply]⟩
      · rintro ⟨u, hadj, hfirst⟩
        refine ⟨e q, ⟨u, hadj, ?_⟩, Equiv.symm_apply_apply e q⟩
        rw [ihE u v, NonemptySeq.first_map, hfirst]
    have hNode : ∀ v : V,
        ((A.mapStates e).run G T (t + 1)).node v = e ((A.run G T (t + 1)).node v) := by
      intro v
      cases hact : T.node t v with
      | false =>
        rw [run_succ, (A.mapStates e).runStep_node_false G hact,
          run_succ, A.runStep_node_false G hact, ihN v]
      | true =>
        rw [run_succ, (A.mapStates e).runStep_node_true G hact,
          run_succ, A.runStep_node_true G hact, mapStates_trans, ihN v,
          Equiv.symm_apply_apply, hin v]
    refine ⟨hNode, ?_⟩
    intro u w
    cases hedge : T.edge t u w with
    | false =>
      rw [run_succ, (A.mapStates e).runStep_edge_false G hedge,
        run_succ, A.runStep_edge_false G hedge]
      change (((A.mapStates e).run G T t).edge u w).pushlast
          (((A.mapStates e).run G T (t + 1)).node u) =
        (((A.run G T t).edge u w).pushlast ((A.run G T (t + 1)).node u)).map e
      rw [ihE u w, hNode u, NonemptySeq.map_pushlast_of_injective e.injective]
    | true =>
      rw [run_succ, (A.mapStates e).runStep_edge_true G hedge,
        run_succ, A.runStep_edge_true G hedge]
      change ((((A.mapStates e).run G T t).edge u w).pushlast
          (((A.mapStates e).run G T (t + 1)).node u)).popfirst =
        ((((A.run G T t).edge u w).pushlast ((A.run G T (t + 1)).node u)).popfirst).map e
      rw [ihE u w, hNode u, NonemptySeq.map_popfirst,
        NonemptySeq.map_pushlast_of_injective e.injective]

theorem acceptsUnder_mapStates_iff [Finite Q] {R : Type*} [Finite R] [DecidableEq Q]
    [DecidableEq R] (e : Q ≃ R) (A : DistributedAutomaton k Q) (G : LabeledDigraph k V)
    (T : Timing G) (v : V) :
    (A.mapStates e).AcceptsUnder G T v ↔ A.AcceptsUnder G T v := by
  simp only [AcceptsUnder, mapStates_accept, Finset.mem_image]
  refine exists_congr fun t ↦ ?_
  rw [(A.run_mapStates e G T t).1 v]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ e.injective heq ▸ hq, fun h ↦ ⟨_, h, rfl⟩⟩

theorem recognizes_mapStates [Finite Q] {R : Type*} [Finite R] [DecidableEq Q] [DecidableEq R]
    (e : Q ≃ R) (A : DistributedAutomaton k Q) :
    (A.mapStates e).Recognizes = A.Recognizes := by
  ext x
  refine Quotient.inductionOn x fun P ↦ ?_
  simp only [mem_recognizes_mk, Accepts]
  exact A.acceptsUnder_mapStates_iff e P.digraph (Timing.sync P.digraph) P.root

theorem isQuasiAcyclic_mapStates [Finite Q] {R : Type*} [Finite R] [DecidableEq Q] [DecidableEq R]
    (e : Q ≃ R) {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic) :
    (A.mapStates e).IsQuasiAcyclic := by
  have hstep : ∀ q₁ q₂ : Q, (A.mapStates e).StrictStep (e q₁) (e q₂) ↔ A.StrictStep q₁ q₂ := by
    intro q₁ q₂
    simp only [StrictStep, mapStates_trans, ne_eq, e.injective.eq_iff, Equiv.symm_apply_apply]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨N, hN⟩
      exact ⟨N.image e.symm, hN⟩
    · rintro ⟨N, hN⟩
      refine ⟨N.image e, ?_⟩
      have hinv : (N.image e).image e.symm = N := by
        ext x; simp
      rw [hinv, hN]
  rw [isQuasiAcyclic_iff_acyclic] at hqa ⊢
  intro r hcyc
  have htrans : ∀ r₁ r₂ : R, Relation.TransGen (A.mapStates e).StrictStep r₁ r₂ →
      Relation.TransGen A.StrictStep (e.symm r₁) (e.symm r₂) := by
    intro r₁ r₂ h
    induction h with
    | single h₁ =>
      refine Relation.TransGen.single ((hstep _ _).mp ?_)
      simpa only [Equiv.apply_symm_apply] using h₁
    | tail _ h₂ ih =>
      refine Relation.TransGen.tail ih ((hstep _ _).mp ?_)
      simpa only [Equiv.apply_symm_apply] using h₂
  exact hqa (e.symm r) (htrans r r hcyc)

theorem isAsynchronous_mapStates [Finite Q] {R : Type*} [Finite R] [DecidableEq Q] [DecidableEq R]
    (e : Q ≃ R) {A : DistributedAutomaton k Q} (h : A.IsAsynchronous) :
    (A.mapStates e).IsAsynchronous := by
  intro n G Ts v
  rcases h n G Ts v with hall | hnone
  · exact Or.inl fun T hT ↦ (A.acceptsUnder_mapStates_iff e G T v).mpr (hall T hT)
  · exact Or.inr fun T hT hA ↦ hnone T hT ((A.acceptsUnder_mapStates_iff e G T v).mp hA)

theorem isLosslessAsynchronous_mapStates [Finite Q] {R : Type*} [Finite R] [DecidableEq Q]
    [DecidableEq R] (e : Q ≃ R) {A : DistributedAutomaton k Q} (h : A.IsLosslessAsynchronous) :
    (A.mapStates e).IsLosslessAsynchronous := by
  intro n G Ts hTs v
  rcases h n G Ts hTs v with hall | hnone
  · exact Or.inl fun T hT ↦ (A.acceptsUnder_mapStates_iff e G T v).mpr (hall T hT)
  · exact Or.inr fun T hT hA ↦ hnone T hT ((A.acceptsUnder_mapStates_iff e G T v).mp hA)

end DistributedAutomaton

/-- `SA`: class of `k`-bit digraph properties recognizable by synchronous distributed automata. -/
def SA (k : ℕ) : Set (DigraphProperty k) :=
  { P | ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)), A.Recognizes = P }

/-- `LA`: class of `k`-bit digraph properties recognizable by lossless-asynchronous automata. -/
def LA (k : ℕ) : Set (DigraphProperty k) :=
  { P | ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsLosslessAsynchronous ∧ A.Recognizes = P }

/-- `AA`: class of `k`-bit digraph properties recognizable by asynchronous automata. -/
def AA (k : ℕ) : Set (DigraphProperty k) :=
  { P | ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsAsynchronous ∧ A.Recognizes = P }

/-- `QSA`: class of `k`-bit digraph properties recognizable by quasi-acyclic synchronous
automata. -/
def QSA (k : ℕ) : Set (DigraphProperty k) :=
  { P | ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsQuasiAcyclic ∧ A.Recognizes = P }

/-- `QLA`: class of `k`-bit digraph properties recognizable by quasi-acyclic lossless-asynchronous
automata. -/
def QLA (k : ℕ) : Set (DigraphProperty k) :=
  { P | ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsQuasiAcyclic ∧ A.IsLosslessAsynchronous ∧ A.Recognizes = P }

/-- `QAA`: class of `k`-bit digraph properties recognizable by quasi-acyclic asynchronous
automata. -/
def QAA (k : ℕ) : Set (DigraphProperty k) :=
  { P | ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsQuasiAcyclic ∧ A.IsAsynchronous ∧ A.Recognizes = P }

theorem mem_sa_iff {k : ℕ} {P : DigraphProperty k} :
    P ∈ SA k ↔ ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)), A.Recognizes = P := by rfl

theorem mem_la_iff {k : ℕ} {P : DigraphProperty k} :
    P ∈ LA k ↔ ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsLosslessAsynchronous ∧ A.Recognizes = P := by rfl

theorem mem_aa_iff {k : ℕ} {P : DigraphProperty k} :
    P ∈ AA k ↔ ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsAsynchronous ∧ A.Recognizes = P := by rfl

theorem mem_qsa_iff {k : ℕ} {P : DigraphProperty k} :
    P ∈ QSA k ↔ ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsQuasiAcyclic ∧ A.Recognizes = P := by rfl

theorem mem_qla_iff {k : ℕ} {P : DigraphProperty k} :
    P ∈ QLA k ↔ ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsQuasiAcyclic ∧ A.IsLosslessAsynchronous ∧ A.Recognizes = P := by rfl

theorem mem_qaa_iff {k : ℕ} {P : DigraphProperty k} :
    P ∈ QAA k ↔ ∃ (m : ℕ) (A : DistributedAutomaton k (Fin m)),
      A.IsQuasiAcyclic ∧ A.IsAsynchronous ∧ A.Recognizes = P := by rfl

/-- Any finite-state quasi-acyclic asynchronous automaton (in any universe) recognizes a property
in `QAA k`. -/
theorem recognizes_mem_qaa {k : ℕ} {Q : Type u} [Finite Q] {A : DistributedAutomaton k Q}
    (hqa : A.IsQuasiAcyclic) (hasync : A.IsAsynchronous) :
    A.Recognizes ∈ QAA k := by
  classical
  let _ := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  exact ⟨Fintype.card Q, A.mapStates e, A.isQuasiAcyclic_mapStates e hqa,
    A.isAsynchronous_mapStates e hasync, A.recognizes_mapStates e⟩

end Papers.arxiv_1611_08554
