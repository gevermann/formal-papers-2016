module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Set.Countable

import Mathlib.Data.Set.Finite.Lattice

/-!
# Partial Coterms over a Ranked Alphabet

This module formalizes partial $\Sigma$-coterms $\mathsf{CT} X$ over a ranked alphabet
`ops : ℕ → Type u` and generator type `X : Type v` as prefix-closed partial labeled trees,
together with their information order, constructors and subtrees (`var`, `op`, `subtree`),
finite-depth truncations (`trunc`), finite approximation relation $t_1 \ll t_2$ (`FinApprox`),
consistency (`IsConsistent`), suprema of consistent subsets (`consistentSup`), and preservation of
suprema by operations (`op_isLUB`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1612_02106.CotermLabel`: node labels (variables `var x` of arity `0` and
  operation symbols `op n f` of arity `n`).
- `Papers.arxiv_1612_02106.Coterm`: partial $\Sigma$-coterms modeled as prefix-closed partial
  maps `List ℕ → Option (CotermLabel ops X)` with `PartialOrder`, `OrderBot`, `var`, `op`,
  `subtree`.
- `Papers.arxiv_1612_02106.Coterm.IsFinite`, `Papers.arxiv_1612_02106.Coterm.FinApprox`,
  `Papers.arxiv_1612_02106.Coterm.trunc`: finite coterms, finite approximation $t_1 \ll t_2$, and
  depth truncation, with structural induction, nonemptiness, countability, directedness, and
  `isLUB_finApprox`.
- `Papers.arxiv_1612_02106.Coterm.IsConsistent`,
  `Papers.arxiv_1612_02106.Coterm.consistentSup`,
  `Papers.arxiv_1612_02106.Coterm.isConsistent_of_directedOn`,
  `Papers.arxiv_1612_02106.Coterm.op_isLUB`: consistency of sets of coterms, consistent suprema,
  and continuity of `op`.

## Source correspondence

Formalizes the partial $\Sigma$-coterm algebra $\mathsf{CT} X$, finite approximation
$t_1 \ll t_2$, depth truncation, consistent subsets and suprema, and continuity of operations
from Section 2 (lines 91–112) and Section 4 (Definition 4.3, lines 320–323; the approximation
step in Theorem 4.5 `\label{thm:Delalg1}`, lines 365–428; and the consistency discussion
preceding Theorem 4.9 `\label{thm:Delalg3}`, lines 488–496) of Zoltán Ésik and Dexter Kozen,
"On Free ω-Continuous and Regular Ordered Algebras", `arXiv:1612.02106v5`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

universe u v w z

/-- A node label in a partial $\Sigma$-coterm over a ranked alphabet `ops` and generator set `X`:
either a generator variable of arity `0` or an `n`-ary operation symbol. -/
inductive CotermLabel (ops : ℕ → Type u) (X : Type v) : Type (max u v)
  | var : X → CotermLabel ops X
  | op : (n : ℕ) → ops n → CotermLabel ops X

namespace CotermLabel

variable {ops : ℕ → Type u} {X : Type v} {Y : Type w} {Z : Type z}

/-- The arity of a coterm node label: `0` for variables and `n` for an `n`-ary operation symbol. -/
def arity : CotermLabel ops X → ℕ
  | .var _ => 0
  | .op n _ => n

@[simp, grind =]
lemma arity_var (x : X) : (CotermLabel.var (ops := ops) x).arity = 0 := rfl

@[simp, grind =]
lemma arity_op (n : ℕ) (f : ops n) : (CotermLabel.op (X := X) n f).arity = n := rfl

/-- Relabel variables in a `CotermLabel` along a function `g : X → Y`. -/
def map (g : X → Y) : CotermLabel ops X → CotermLabel ops Y
  | .var x => .var (g x)
  | .op n f => .op n f

@[simp, grind =]
lemma map_var (g : X → Y) (x : X) : (CotermLabel.var (ops := ops) x).map g = .var (g x) := rfl

@[simp, grind =]
lemma map_op (g : X → Y) (n : ℕ) (f : ops n) :
    (CotermLabel.op (X := X) n f).map g = .op n f := rfl

@[simp, grind =]
lemma arity_map (g : X → Y) (l : CotermLabel ops X) : (l.map g).arity = l.arity := by
  cases l <;> rfl

@[simp]
lemma map_id (l : CotermLabel ops X) : l.map id = l := by
  cases l <;> rfl

@[simp]
lemma map_comp (g : X → Y) (h : Y → Z) (l : CotermLabel ops X) :
    (l.map g).map h = l.map (h ∘ g) := by
  cases l <;> rfl

/-- Relabeling a `CotermLabel` along an injective map is injective. -/
lemma map_injective {g : X → Y} (hg : Function.Injective g) :
    Function.Injective (CotermLabel.map (ops := ops) g) := by
  intro l₁ l₂ h
  cases l₁ <;> cases l₂
  · simp only [map_var, var.injEq] at h; exact congrArg var (hg h)
  · simp at h
  · simp at h
  · simpa using h

end CotermLabel

/-- A partial $\Sigma$-coterm over a ranked alphabet `ops` and generator type `X`, represented as a
prefix-closed partial labeled tree indexed by finite child-index paths `List ℕ`. -/
structure Coterm (ops : ℕ → Type u) (X : Type v) : Type (max u v) where
  /-- The partial node labeling assigning an optional label to each tree address `p : List ℕ`. -/
  label : List ℕ → Option (CotermLabel ops X)
  /-- Prefix closure: any defined child address `p ++ [k]` has a defined parent `p` whose label
  has arity strictly greater than `k`. -/
  prefix_closed : ∀ (p : List ℕ) (k : ℕ) (l' : CotermLabel ops X),
    label (p ++ [k]) = some l' → ∃ l, label p = some l ∧ k < l.arity

namespace Coterm

section Basic

variable {ops : ℕ → Type u} {X : Type v}

/-- Two partial coterms are equal iff they agree on the label at every tree address. -/
@[ext]
lemma ext {t₁ t₂ : Coterm ops X} (h : ∀ p, t₁.label p = t₂.label p) : t₁ = t₂ := by
  cases t₁; cases t₂; congr; exact funext h

lemma ext_iff_some {t₁ t₂ : Coterm ops X}
    (h : ∀ p l, t₁.label p = some l ↔ t₂.label p = some l) : t₁ = t₂ := by
  apply ext
  intro p
  cases h₁ : t₁.label p with
  | some l => exact Eq.symm ((h p l).mp h₁)
  | none =>
    cases h₂ : t₂.label p with
    | none => rfl
    | some l => have h' := (h p l).mpr h₂; rw [h₁] at h'; cases h'

/-- Any prefix of a defined address in a partial coterm is defined. -/
lemma label_prefix_isSome {t : Coterm ops X} {p q : List ℕ} {l' : CotermLabel ops X}
    (h : t.label (p ++ q) = some l') : ∃ l, t.label p = some l := by
  induction q using List.reverseRecOn generalizing l' with
  | nil => rw [List.append_nil] at h; exact ⟨l', h⟩
  | append_singleton q k ih =>
    rw [← List.append_assoc] at h
    obtain ⟨l, hl, _⟩ := t.prefix_closed (p ++ q) k l' h
    exact ih hl

/-- If a tree address is undefined, then every extension of it is also undefined. -/
lemma label_append_eq_none {t : Coterm ops X} {p q : List ℕ} (hp : t.label p = none) :
    t.label (p ++ q) = none := by
  cases h : t.label (p ++ q) with
  | none => rfl
  | some l' => obtain ⟨l, hl⟩ := label_prefix_isSome h; rw [hp] at hl; cases hl

/-- No proper extension of a variable node is defined. -/
lemma label_append_of_var {t : Coterm ops X} {p q : List ℕ} {x : X}
    (hp : t.label p = some (.var x)) (hq : q ≠ []) : t.label (p ++ q) = none := by
  cases q with
  | nil => exact (hq rfl).elim
  | cons k q' =>
    cases h : t.label (p ++ (k :: q')) with
    | none => rfl
    | some l' =>
      have h' : t.label ((p ++ [k]) ++ q') = some l' := by simpa [List.append_assoc] using h
      obtain ⟨l₁, hl₁⟩ := label_prefix_isSome h'
      obtain ⟨l₀, hl₀, hk⟩ := t.prefix_closed p k l₁ hl₁
      rw [hp] at hl₀; injection hl₀ with hl₀; subst hl₀; simp at hk

/-- The information partial order on partial coterms: `t₁ ≤ t₂` iff every defined node of `t₁`
occurs with the same label in `t₂`. -/
instance instPartialOrder : PartialOrder (Coterm ops X) where
  le t₁ t₂ := ∀ p l, t₁.label p = some l → t₂.label p = some l
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ p l hp := h₂₃ p l (h₁₂ p l hp)
  le_antisymm t₁ t₂ h₁₂ h₂₁ := ext_iff_some fun p l ↦ ⟨h₁₂ p l, h₂₁ p l⟩

/-- Characterization of the information partial order on partial coterms. -/
lemma le_def {t₁ t₂ : Coterm ops X} :
    t₁ ≤ t₂ ↔ ∀ p l, t₁.label p = some l → t₂.label p = some l := Iff.rfl

/-- The totally undefined partial coterm `⊥`. -/
instance instOrderBot : OrderBot (Coterm ops X) where
  bot := { label := fun _ ↦ none, prefix_closed := fun _ _ _ h ↦ by cases h }
  bot_le _ _ _ h := by cases h

@[simp, grind =]
lemma label_bot (p : List ℕ) : (⊥ : Coterm ops X).label p = none := rfl

/-- A coterm equals `⊥` iff its root is undefined. -/
lemma label_nil_eq_none_iff {t : Coterm ops X} : t.label [] = none ↔ t = ⊥ := by
  constructor
  · intro h; apply ext; intro p
    exact (label_append_eq_none (p := []) (q := p) h).trans (label_bot p).symm
  · rintro rfl; rfl

/-- The atomic coterm consisting of a single variable `x` at the root. -/
def var (x : X) : Coterm ops X where
  label
    | [] => some (.var x)
    | _ :: _ => none
  prefix_closed p k l' h := by cases p <;> simp at h

@[simp, grind =]
lemma label_var_nil (x : X) : (var (ops := ops) x).label [] = some (.var x) := rfl

@[simp, grind =]
lemma label_var_cons (x : X) (k : ℕ) (p : List ℕ) :
    (var (ops := ops) x).label (k :: p) = none := rfl

lemma label_var_eq_some_iff {x : X} {p : List ℕ} {l : CotermLabel ops X} :
    (var (ops := ops) x).label p = some l ↔ p = [] ∧ l = .var x := by
  cases p with
  | nil => simp [eq_comm]
  | cons k p => simp

/-- Apply an `n`-ary operation symbol `f` to an `n`-tuple of argument coterms `args`. -/
def op {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) : Coterm ops X where
  label
    | [] => some (.op n f)
    | k :: p => if h : k < n then (args ⟨k, h⟩).label p else none
  prefix_closed p k l' h := by
    cases p with
    | nil =>
      simp only [List.nil_append] at h; split_ifs at h with hk; exact ⟨.op n f, rfl, hk⟩
    | cons j p' =>
      simp only [List.cons_append] at h; split_ifs at h with hj
      obtain ⟨l, hl, hk⟩ := (args ⟨j, hj⟩).prefix_closed p' k l' h
      exact ⟨l, by simp [hj, hl], hk⟩

@[simp, grind =]
lemma label_op_nil {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) :
    (op f args).label [] = some (.op n f) := rfl

@[simp, grind =]
lemma label_op_cons {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) (k : ℕ) (p : List ℕ) :
    (op f args).label (k :: p) = if h : k < n then (args ⟨k, h⟩).label p else none := rfl

lemma label_op_cons_lt {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) {k : ℕ} (hk : k < n)
    (p : List ℕ) : (op f args).label (k :: p) = (args ⟨k, hk⟩).label p := by simp [hk]

lemma label_op_cons_of_ge {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) {k : ℕ} (hk : n ≤ k)
    (p : List ℕ) : (op f args).label (k :: p) = none := by simp [Nat.not_lt.mpr hk]

/-- Extract the subtree of `t` rooted at address `p`. -/
def subtree (t : Coterm ops X) (p : List ℕ) : Coterm ops X where
  label q := t.label (p ++ q)
  prefix_closed q k l' h := by
    rw [← List.append_assoc] at h; exact t.prefix_closed (p ++ q) k l' h

@[simp, grind =]
lemma label_subtree (t : Coterm ops X) (p q : List ℕ) :
    (t.subtree p).label q = t.label (p ++ q) := rfl

@[simp]
lemma subtree_nil (t : Coterm ops X) : t.subtree [] = t := by apply ext; intro q; simp

@[simp]
lemma subtree_append (t : Coterm ops X) (p q : List ℕ) :
    (t.subtree p).subtree q = t.subtree (p ++ q) := by
  apply ext; intro r; simp [List.append_assoc]

@[simp]
lemma subtree_bot (p : List ℕ) : (⊥ : Coterm ops X).subtree p = ⊥ := by apply ext; intro q; simp

@[simp]
lemma subtree_var_cons (x : X) (k : ℕ) (p : List ℕ) :
    (var (ops := ops) x).subtree (k :: p) = ⊥ := by apply ext; intro q; simp

@[simp]
lemma subtree_op_cons {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) (i : Fin n) :
    (op f args).subtree [i.val] = args i := by apply ext; intro q; simp [i.isLt]

lemma subtree_op_cons_of_ge {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) {k : ℕ}
    (hk : n ≤ k) (p : List ℕ) : (op f args).subtree (k :: p) = ⊥ := by
  apply ext; intro q; simp [Nat.not_lt.mpr hk]

lemma subtree_mono {t₁ t₂ : Coterm ops X} (h : t₁ ≤ t₂) (p : List ℕ) :
    t₁.subtree p ≤ t₂.subtree p := fun q l hq ↦ h (p ++ q) l hq

/-- If address `p` is labeled by variable `x`, the subtree at `p` is `var x`. -/
lemma subtree_eq_var_of_label_var {t : Coterm ops X} {p : List ℕ} {x : X}
    (hp : t.label p = some (.var x)) : t.subtree p = var x := by
  apply ext; intro q
  cases q with
  | nil => simp [hp]
  | cons k q' =>
    exact (label_append_of_var hp (List.cons_ne_nil k q')).trans (label_var_cons x k q').symm

/-- Every partial coterm is either `⊥`, a variable `var x`, or an operation `op f args`. -/
lemma eq_bot_or_eq_var_or_eq_op (t : Coterm ops X) :
    t = ⊥ ∨ (∃ x : X, t = var x) ∨ (∃ (n : ℕ) (f : ops n) (args : Fin n → Coterm ops X),
      t = op f args) := by
  cases h : t.label [] with
  | none => exact Or.inl (label_nil_eq_none_iff.mp h)
  | some l =>
    cases l with
    | var x =>
      refine Or.inr (Or.inl ⟨x, ?_⟩)
      have := subtree_eq_var_of_label_var h; simpa using this
    | op n f =>
      refine Or.inr (Or.inr ⟨n, f, fun i ↦ t.subtree [i.val], ?_⟩)
      apply ext; intro p
      cases p with
      | nil => simp [h]
      | cons k q =>
        simp only [label_op_cons, label_subtree, List.singleton_append]
        split_ifs with hk
        · rfl
        · cases hkq : t.label (k :: q) with
          | none => rfl
          | some l' =>
            have h' : t.label ([k] ++ q) = some l' := hkq
            obtain ⟨l₁, hl₁⟩ := label_prefix_isSome h'
            obtain ⟨l₀, hl₀, hlt⟩ := t.prefix_closed [] k l₁ (by simpa using hl₁)
            rw [h] at hl₀; injection hl₀ with hl₀; subst hl₀; exact (hk hlt).elim

/-- The constructor `op f` is monotone in its tuple of argument coterms. -/
lemma op_mono {n : ℕ} (f : ops n) : Monotone (op (X := X) f) := by
  intro args₁ args₂ h p l hp
  cases p with
  | nil => simpa using hp
  | cons k p' =>
    simp only [label_op_cons] at hp ⊢
    split_ifs at hp ⊢ with hk
    exact h ⟨k, hk⟩ p' l hp

lemma op_le_op_iff {n : ℕ} {f : ops n} {args₁ args₂ : Fin n → Coterm ops X} :
    op f args₁ ≤ op f args₂ ↔ ∀ i, args₁ i ≤ args₂ i := by
  constructor
  · intro h i p l hp; have := h (i.val :: p) l (by simp [i.isLt, hp]); simpa [i.isLt] using this
  · exact fun h ↦ op_mono f h

/-- The constructor `op` is injective for fixed arity `n`. -/
lemma op_inj {n : ℕ} {f₁ f₂ : ops n} {args₁ args₂ : Fin n → Coterm ops X}
    (h : op f₁ args₁ = op f₂ args₂) : f₁ = f₂ ∧ args₁ = args₂ := by
  have hnil := congrArg (fun t ↦ t.label []) h
  simp only [label_op_nil, Option.some.injEq, CotermLabel.op.injEq, heq_eq_eq, true_and] at hnil
  refine ⟨hnil, funext fun i ↦ ?_⟩
  have hsub := congrArg (fun t ↦ t.subtree [i.val]) h; simpa using hsub

@[simp]
lemma op_eq_op_iff {n : ℕ} {f₁ f₂ : ops n} {args₁ args₂ : Fin n → Coterm ops X} :
    op f₁ args₁ = op f₂ args₂ ↔ f₁ = f₂ ∧ args₁ = args₂ :=
  ⟨op_inj, fun ⟨hf, hargs⟩ ↦ by rw [hf, hargs]⟩

/-- The variable constructor `var` is injective. -/
lemma var_inj {x₁ x₂ : X} (h : var (ops := ops) x₁ = var x₂) : x₁ = x₂ := by
  have hnil := congrArg (fun t ↦ t.label []) h; simpa using hnil

@[simp]
lemma var_eq_var_iff {x₁ x₂ : X} : var (ops := ops) x₁ = var x₂ ↔ x₁ = x₂ :=
  ⟨var_inj, fun h ↦ by rw [h]⟩

/-- A variable coterm is never equal to `⊥`. -/
@[simp]
lemma ne_bot_of_var (x : X) : var (ops := ops) x ≠ ⊥ := by
  intro h; have hnil := congrArg (fun t ↦ t.label []) h; simp at hnil

/-- An operation-headed coterm is never equal to `⊥`. -/
@[simp]
lemma ne_bot_of_op {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) : op f args ≠ ⊥ := by
  intro h; have hnil := congrArg (fun t ↦ t.label []) h; simp at hnil

@[simp]
lemma var_ne_op (x : X) {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) :
    var x ≠ op f args := by
  intro h; have hnil := congrArg (fun t ↦ t.label []) h; simp at hnil

lemma le_var_iff {s : Coterm ops X} {x : X} : s ≤ var x ↔ s = ⊥ ∨ s = var x := by
  constructor
  · intro h
    cases hs : s.label [] with
    | none => exact Or.inl (label_nil_eq_none_iff.mp hs)
    | some l =>
      have hl := h [] l hs; simp only [label_var_nil, Option.some.injEq] at hl; subst hl
      refine Or.inr ?_; have := subtree_eq_var_of_label_var hs; simpa using this
  · rintro (rfl | rfl)
    · exact bot_le
    · exact le_rfl

lemma le_op_iff {s : Coterm ops X} {n : ℕ} {f : ops n} {args : Fin n → Coterm ops X} :
    s ≤ op f args ↔ s = ⊥ ∨ ∃ args', s = op f args' ∧ ∀ i, args' i ≤ args i := by
  constructor
  · intro h
    rcases eq_bot_or_eq_var_or_eq_op s with rfl | ⟨x, rfl⟩ | ⟨m, g, args', rfl⟩
    · exact Or.inl rfl
    · have hl := h [] (.var x) rfl; simp at hl
    · have hl := h [] (.op m g) rfl
      simp only [label_op_nil, Option.some.injEq, CotermLabel.op.injEq] at hl
      rcases hl with ⟨rfl, hg⟩; have hg : f = g := eq_of_heq hg; subst hg
      exact Or.inr ⟨args', rfl, op_le_op_iff.mp h⟩
  · rintro (rfl | ⟨args', rfl, hargs⟩)
    · exact bot_le
    · exact op_mono f hargs

end Basic

section FinApprox

variable {ops : ℕ → Type u} {X : Type v}

/-- The domain of a partial coterm: the set of tree addresses at which `t` is defined. -/
def domain (t : Coterm ops X) : Set (List ℕ) :=
  { p | (t.label p).isSome }

lemma mem_domain_iff {t : Coterm ops X} {p : List ℕ} :
    p ∈ t.domain ↔ ∃ l, t.label p = some l := by
  simp [domain, Option.isSome_iff_exists]

lemma domain_mono {t₁ t₂ : Coterm ops X} (h : t₁ ≤ t₂) : t₁.domain ⊆ t₂.domain := by
  intro p hp; rw [mem_domain_iff] at hp ⊢; obtain ⟨l, hl⟩ := hp; exact ⟨l, h p l hl⟩

/-- A partial coterm is finite iff its domain of defined addresses is finite. -/
def IsFinite (t : Coterm ops X) : Prop :=
  t.domain.Finite

/-- The finite approximation relation $t_1 \ll t_2$: `t₁` is finite and `t₁ ≤ t₂`. -/
def FinApprox (t₁ t₂ : Coterm ops X) : Prop :=
  t₁.IsFinite ∧ t₁ ≤ t₂

lemma finApprox_def {t₁ t₂ : Coterm ops X} : t₁.FinApprox t₂ ↔ t₁.IsFinite ∧ t₁ ≤ t₂ := Iff.rfl

@[simp]
lemma isFinite_bot : (⊥ : Coterm ops X).IsFinite := by
  have h : (⊥ : Coterm ops X).domain = ∅ := by ext p; simp [domain]
  rw [IsFinite, h]; exact Set.finite_empty

@[simp]
lemma isFinite_var (x : X) : (var (ops := ops) x).IsFinite := by
  have h : (var (ops := ops) x).domain = {[]} := by ext p; cases p <;> simp [domain]
  rw [IsFinite, h]; exact Set.finite_singleton []

lemma isFinite_of_le {t₁ t₂ : Coterm ops X} (h : t₁ ≤ t₂) (h₂ : t₂.IsFinite) : t₁.IsFinite :=
  h₂.subset (domain_mono h)

lemma domain_op {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) :
    (op f args).domain = insert [] (⋃ i : Fin n, (fun p ↦ i.val :: p) '' (args i).domain) := by
  ext p
  cases p with
  | nil => simp [domain]
  | cons k q =>
    simp only [domain, label_op_cons, Set.mem_ofPred_eq, Set.mem_insert_iff, List.cons_ne_nil,
      Set.mem_iUnion, Set.mem_image, List.cons.injEq, false_or]
    constructor
    · intro h
      by_cases hk : k < n
      · exact ⟨⟨k, hk⟩, q, by simpa [hk] using h, rfl, rfl⟩
      · simp [hk] at h
    · rintro ⟨i, q', hq', rfl, rfl⟩; simpa [i.isLt] using hq'

lemma isFinite_op_iff {n : ℕ} {f : ops n} {args : Fin n → Coterm ops X} :
    (op f args).IsFinite ↔ ∀ i, (args i).IsFinite := by
  rw [IsFinite, domain_op, Set.finite_insert]
  constructor
  · intro h i
    have hi : ((fun p ↦ i.val :: p) '' (args i).domain).Finite :=
      h.subset (Set.subset_iUnion (fun j : Fin n ↦ (fun p ↦ j.val :: p) '' (args j).domain) i)
    exact hi.of_finite_image (fun p₁ _ p₂ _ hp ↦ (List.cons.inj hp).2)
  · intro h; exact Set.finite_iUnion fun i ↦ (h i).image (fun p ↦ i.val :: p)

/-- Truncate a partial coterm `t` to depth strictly less than `d`. -/
def trunc (d : ℕ) (t : Coterm ops X) : Coterm ops X where
  label p := if p.length < d then t.label p else none
  prefix_closed p k l' h := by
    split_ifs at h with hlen
    have hp : p.length < d := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    obtain ⟨l, hl, hk⟩ := t.prefix_closed p k l' h
    exact ⟨l, by simp [hp, hl], hk⟩

@[simp, grind =]
lemma label_trunc (d : ℕ) (t : Coterm ops X) (p : List ℕ) :
    (t.trunc d).label p = if p.length < d then t.label p else none := rfl

@[simp]
lemma trunc_zero (t : Coterm ops X) : t.trunc 0 = ⊥ := by apply ext; intro p; simp

@[simp]
lemma trunc_bot (d : ℕ) : (⊥ : Coterm ops X).trunc d = ⊥ := by apply ext; intro p; simp

@[simp]
lemma trunc_var_succ (d : ℕ) (x : X) : (var (ops := ops) x).trunc (d + 1) = var x := by
  apply ext; intro p; cases p <;> simp

@[simp]
lemma trunc_op_succ (d : ℕ) {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) :
    (op f args).trunc (d + 1) = op f (fun i ↦ (args i).trunc d) := by
  apply ext; intro p
  cases p with
  | nil => simp
  | cons k q =>
    simp only [label_trunc, List.length_cons, Nat.add_lt_add_iff_right, label_op_cons]
    split_ifs <;> rfl

/-- Every depth truncation `t.trunc d` is a finite coterm. -/
lemma isFinite_trunc (d : ℕ) (t : Coterm ops X) : (t.trunc d).IsFinite := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rcases eq_bot_or_eq_var_or_eq_op t with rfl | ⟨x, rfl⟩ | ⟨n, f, args, rfl⟩
    · simp
    · simp
    · rw [trunc_op_succ, isFinite_op_iff]; exact fun i ↦ ih (args i)

/-- Every depth truncation is below the original coterm. -/
lemma trunc_le (d : ℕ) (t : Coterm ops X) : t.trunc d ≤ t := by
  intro p l h; simp only [label_trunc] at h; split_ifs at h; exact h

/-- Depth truncation is monotone in the depth `d`. -/
lemma trunc_mono (t : Coterm ops X) : Monotone (fun d ↦ t.trunc d) := by
  intro d₁ d₂ hd p l h
  simp only [label_trunc] at h ⊢
  split_ifs at h with h1
  simp [lt_of_lt_of_le h1 hd, h]

/-- Every depth truncation finitely approximates the original coterm. -/
lemma trunc_finApprox (d : ℕ) (t : Coterm ops X) : (t.trunc d).FinApprox t :=
  ⟨isFinite_trunc d t, trunc_le d t⟩

/-- Every finite coterm equals its own truncation at some finite depth. -/
lemma exists_trunc_eq_of_isFinite {t : Coterm ops X} (ht : t.IsFinite) :
    ∃ d : ℕ, t.trunc d = t := by
  classical
  refine ⟨ht.toFinset.sup List.length + 1, ?_⟩
  apply ext; intro p; simp only [label_trunc]
  cases hp : t.label p with
  | none => simp
  | some l =>
    have hmem : p ∈ ht.toFinset := ht.mem_toFinset.mpr (mem_domain_iff.mpr ⟨l, hp⟩)
    have hle : p.length ≤ ht.toFinset.sup List.length := Finset.le_sup (f := List.length) hmem
    simp [Nat.lt_succ_of_le hle]

/-- Every finite approximation of `t` is bounded above by some depth truncation of `t`. -/
lemma exists_le_trunc_of_finApprox {s t : Coterm ops X} (h : s.FinApprox t) :
    ∃ d : ℕ, s ≤ t.trunc d := by
  obtain ⟨d, hd⟩ := exists_trunc_eq_of_isFinite h.1
  refine ⟨d, ?_⟩
  intro p l hp
  rw [← hd] at hp; simp only [label_trunc] at hp ⊢; split_ifs at hp with hlen
  simp [hlen, h.2 p l hp]

/-- Structural induction principle on finite partial coterms. -/
theorem isFinite_induction {P : Coterm ops X → Prop} (hbot : P ⊥) (hvar : ∀ x, P (var x))
    (hop : ∀ (n : ℕ) (f : ops n) (args : Fin n → Coterm ops X),
      (∀ i, (args i).IsFinite) → (∀ i, P (args i)) → P (op f args))
    {t : Coterm ops X} (ht : t.IsFinite) : P t := by
  have htrunc : ∀ d (u : Coterm ops X), P (u.trunc d) := by
    intro d
    induction d with
    | zero => intro u; simpa using hbot
    | succ d ih =>
      intro u
      rcases eq_bot_or_eq_var_or_eq_op u with rfl | ⟨x, rfl⟩ | ⟨n, f, args, rfl⟩
      · simpa using hbot
      · simpa using hvar x
      · rw [trunc_op_succ]
        exact hop n f (fun i ↦ (args i).trunc d) (fun i ↦ isFinite_trunc d (args i))
          (fun i ↦ ih (args i))
  obtain ⟨d, hd⟩ := exists_trunc_eq_of_isFinite ht; rw [← hd]; exact htrunc d t

/-- The set of finite approximations of `t` is nonempty (it contains `⊥`). -/
lemma finApprox_nonempty (t : Coterm ops X) : { s | FinApprox s t }.Nonempty :=
  ⟨⊥, isFinite_bot, bot_le⟩

/-- The set of finite approximations of `t` is countable (even when `ops` and `X` are arbitrary),
since each finite approximation is uniquely determined by its finite domain in `List ℕ`. -/
theorem finApprox_countable (t : Coterm ops X) : { s | FinApprox s t }.Countable := by
  classical
  have hinj : Function.Injective (fun s : { s : Coterm ops X | FinApprox s t } ↦
      s.2.1.toFinset) := by
    intro s₁ s₂ hdom
    apply Subtype.ext; apply ext; intro p
    have hmem : p ∈ s₁.1.domain ↔ p ∈ s₂.1.domain := by
      rw [← Set.Finite.mem_toFinset s₁.2.1, ← Set.Finite.mem_toFinset s₂.2.1]
      exact iff_of_eq (congrArg (fun f : Finset (List ℕ) ↦ p ∈ f) hdom)
    cases h₁ : s₁.1.label p with
    | none =>
      cases h₂ : s₂.1.label p with
      | none => rfl
      | some l₂ =>
        obtain ⟨l₁, hl₁⟩ := mem_domain_iff.mp (hmem.mpr (mem_domain_iff.mpr ⟨l₂, h₂⟩))
        rw [h₁] at hl₁; cases hl₁
    | some l₁ =>
      obtain ⟨l₂, hl₂⟩ := mem_domain_iff.mp (hmem.mp (mem_domain_iff.mpr ⟨l₁, h₁⟩))
      have ht₁ := s₁.2.2 p l₁ h₁; have ht₂ := s₂.2.2 p l₂ hl₂
      rw [ht₁] at ht₂; injection ht₂ with hl; rw [hl₂, hl]
  exact hinj.countable

/-- The set of finite approximations of `t` is directed. -/
theorem finApprox_directed (t : Coterm ops X) : DirectedOn (· ≤ ·) { s | FinApprox s t } := by
  intro s₁ hs₁ s₂ hs₂
  obtain ⟨d₁, hd₁⟩ := exists_le_trunc_of_finApprox hs₁
  obtain ⟨d₂, hd₂⟩ := exists_le_trunc_of_finApprox hs₂
  refine ⟨t.trunc (max d₁ d₂), trunc_finApprox (max d₁ d₂) t, ?_, ?_⟩
  · exact le_trans hd₁ (trunc_mono t (le_max_left d₁ d₂))
  · exact le_trans hd₂ (trunc_mono t (le_max_right d₁ d₂))

/-- Every partial coterm `t` is the least upper bound of its finite approximations. -/
theorem isLUB_finApprox (t : Coterm ops X) : IsLUB { s | FinApprox s t } t := by
  refine ⟨fun s hs ↦ hs.2, fun u hu p l hp ↦ ?_⟩
  have hle : t.trunc (p.length + 1) ≤ u := hu (trunc_finApprox (p.length + 1) t)
  exact hle p l (by simp [hp])

@[simp]
lemma finApprox_bot_iff {s : Coterm ops X} : s.FinApprox ⊥ ↔ s = ⊥ := by
  constructor
  · intro h; exact le_bot_iff.mp h.2
  · rintro rfl; exact ⟨isFinite_bot, le_rfl⟩

lemma finApprox_var_iff {s : Coterm ops X} {x : X} :
    s.FinApprox (var x) ↔ s = ⊥ ∨ s = var x := by
  constructor
  · intro h; exact le_var_iff.mp h.2
  · rintro (rfl | rfl)
    · exact ⟨isFinite_bot, bot_le⟩
    · exact ⟨isFinite_var x, le_rfl⟩

lemma finApprox_op_iff {s : Coterm ops X} {n : ℕ} {f : ops n} {args : Fin n → Coterm ops X} :
    s.FinApprox (op f args) ↔
      s = ⊥ ∨ ∃ args', s = op f args' ∧ ∀ i, (args' i).FinApprox (args i) := by
  constructor
  · rintro ⟨hfin, hle⟩
    rcases le_op_iff.mp hle with rfl | ⟨args', rfl, hargs⟩
    · exact Or.inl rfl
    · have hargsFin := isFinite_op_iff.mp hfin
      exact Or.inr ⟨args', rfl, fun i ↦ ⟨hargsFin i, hargs i⟩⟩
  · rintro (rfl | ⟨args', rfl, hargs⟩)
    · exact ⟨isFinite_bot, bot_le⟩
    · exact ⟨isFinite_op_iff.mpr fun i ↦ (hargs i).1, op_mono f fun i ↦ (hargs i).2⟩

end FinApprox

section Consistent

variable {ops : ℕ → Type u} {X : Type v}

/-- A set `E` of partial coterms is consistent if any two coterms in `E` agree on every address
where both are defined. -/
def IsConsistent (E : Set (Coterm ops X)) : Prop :=
  ∀ t₁ ∈ E, ∀ t₂ ∈ E, ∀ p l₁ l₂, t₁.label p = some l₁ → t₂.label p = some l₂ → l₁ = l₂

/-- Every set of partial coterms with an upper bound is consistent. -/
lemma isConsistent_of_bddAbove {E : Set (Coterm ops X)} (hE : BddAbove E) : IsConsistent E := by
  obtain ⟨u, hu⟩ := hE
  intro t₁ ht₁ t₂ ht₂ p l₁ l₂ h₁ h₂
  have hu₁ := hu ht₁ p l₁ h₁; have hu₂ := hu ht₂ p l₂ h₂; rw [hu₁] at hu₂
  exact Option.some.inj hu₂

/-- Every directed set of partial coterms is consistent. -/
theorem isConsistent_of_directedOn {E : Set (Coterm ops X)} (hE : DirectedOn (· ≤ ·) E) :
    IsConsistent E := by
  intro t₁ ht₁ t₂ ht₂ p l₁ l₂ h₁ h₂
  obtain ⟨t₃, _, h₁₃, h₂₃⟩ := hE t₁ ht₁ t₂ ht₂
  have h₃₁ := h₁₃ p l₁ h₁; have h₃₂ := h₂₃ p l₂ h₂; rw [h₃₁] at h₃₂
  exact Option.some.inj h₃₂

/-- The supremum of a consistent set `E` of partial coterms, defined at every address `p` where
some member of `E` is defined. -/
noncomputable def consistentSup (E : Set (Coterm ops X)) (hE : IsConsistent E) :
    Coterm ops X where
  label p := by
    classical
    exact if h : ∃ t ∈ E, (t.label p).isSome then h.choose.label p else none
  prefix_closed p k l' h := by
    classical
    by_cases hex : ∃ t ∈ E, (t.label (p ++ [k])).isSome
    · rw [dite_eq_left hex] at h
      obtain ⟨htE, _⟩ := hex.choose_spec
      obtain ⟨l, hl, hk⟩ := hex.choose.prefix_closed p k l' h
      have hexp : ∃ t ∈ E, (t.label p).isSome := ⟨hex.choose, htE, by simp [hl]⟩
      refine ⟨l, ?_, hk⟩
      rw [dite_eq_left hexp]
      obtain ⟨ht'E, hsome⟩ := hexp.choose_spec
      obtain ⟨l₀, hl₀⟩ := Option.isSome_iff_exists.mp hsome
      have heq := hE hexp.choose ht'E hex.choose htE p l₀ l hl₀ hl
      rw [hl₀, heq]
    · rw [dite_eq_right hex] at h; cases h

/-- A label appears at address `p` in `consistentSup E hE` iff it appears at `p` in some member
of `E`. -/
lemma label_consistentSup_eq_some_iff {E : Set (Coterm ops X)} (hE : IsConsistent E)
    {p : List ℕ} {l : CotermLabel ops X} :
    (consistentSup E hE).label p = some l ↔ ∃ t ∈ E, t.label p = some l := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ s ∈ E, (s.label p).isSome
    · have h' : hex.choose.label p = some l := by
        simpa only [consistentSup, dite_eq_left hex] using h
      exact ⟨hex.choose, hex.choose_spec.1, h'⟩
    · have h' : (none : Option (CotermLabel ops X)) = some l := by
        simpa only [consistentSup, dite_eq_right hex] using h
      cases h'
  · rintro ⟨t, htE, ht⟩
    have hex : ∃ s ∈ E, (s.label p).isSome := ⟨t, htE, by simp [ht]⟩
    have hsup : (consistentSup E hE).label p = hex.choose.label p := dite_eq_left hex
    obtain ⟨hsE, hsome⟩ := hex.choose_spec
    obtain ⟨l₀, hl₀⟩ := Option.isSome_iff_exists.mp hsome
    rw [hsup, hl₀, hE hex.choose hsE t htE p l₀ l hl₀ ht]

/-- `consistentSup E hE` is the least upper bound of `E`. -/
theorem isLUB_consistentSup {E : Set (Coterm ops X)} (hE : IsConsistent E) :
    IsLUB E (consistentSup E hE) := by
  refine ⟨fun t ht p l hp ↦ (label_consistentSup_eq_some_iff hE).mpr ⟨t, ht, hp⟩, ?_⟩
  intro u hu p l hp
  obtain ⟨t, htE, ht⟩ := (label_consistentSup_eq_some_iff hE).mp hp
  exact hu htE p l ht

/-- Every operation symbol `op f` preserves suprema of nonempty families of subsets. -/
theorem op_isLUB {n : ℕ} (f : ops n) {E : Fin n → Set (Coterm ops X)}
    {u : Fin n → Coterm ops X} (hne : ∀ i, (E i).Nonempty)
    (hu : ∀ i, IsLUB (E i) (u i)) :
    IsLUB { s | ∃ a : Fin n → Coterm ops X, (∀ i, a i ∈ E i) ∧ s = op f a } (op f u) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact op_mono f fun i ↦ (hu i).1 (ha i)
  · intro v hv p l hp
    let a₀ : Fin n → Coterm ops X := fun i ↦ (hne i).some
    have ha₀ : ∀ i, a₀ i ∈ E i := fun i ↦ (hne i).some_mem
    cases p with
    | nil =>
      exact hv ⟨a₀, ha₀, rfl⟩ [] l (by simpa using hp)
    | cons k p' =>
      simp only [label_op_cons] at hp; split_ifs at hp with hk
      let idx : Fin n := ⟨k, hk⟩
      have hcons : IsConsistent (E idx) := isConsistent_of_bddAbove ⟨u idx, (hu idx).1⟩
      have heq : u idx = consistentSup (E idx) hcons := (hu idx).unique (isLUB_consistentSup hcons)
      rw [heq] at hp
      obtain ⟨t, htE, ht⟩ := (label_consistentSup_eq_some_iff hcons).mp hp
      let a : Fin n → Coterm ops X := Function.update a₀ idx t
      have ha : ∀ i, a i ∈ E i := fun i ↦ by
        by_cases hi : i = idx
        · subst hi; simpa [a] using htE
        · simp [a, hi, ha₀ i]
      exact hv ⟨a, ha, rfl⟩ (k :: p') l (by simp [a, idx, hk, ht])

/-- For nonempty consistent families `E : Fin n → Set (Coterm ops X)`, `op f` applied to their
consistent suprema is the least upper bound of `{ op f a | ∀ i, a i ∈ E i }`. -/
theorem op_isLUB_of_isConsistent {n : ℕ} (f : ops n) {E : Fin n → Set (Coterm ops X)}
    (hne : ∀ i, (E i).Nonempty) (hE : ∀ i, IsConsistent (E i)) :
    IsLUB { s | ∃ a : Fin n → Coterm ops X, (∀ i, a i ∈ E i) ∧ s = op f a }
      (op f fun i ↦ consistentSup (E i) (hE i)) :=
  op_isLUB f hne (fun i ↦ isLUB_consistentSup (hE i))

end Consistent

end Coterm

end Papers.arxiv_1612_02106
