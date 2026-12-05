module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.Coterm

import Mathlib.Data.Set.Finite.Lattice

/-!
# Substitution, Variable Support, and Regularity for Partial Coterms

This module develops simultaneous substitution (`bind`), functorial variable relabeling (`map`),
monad multiplication (`join`), variable support (`vars`), pullback along injective variable maps
(`existsUnique_map_eq_of_injective`), and regularity (`IsRegular`) for partial $\Sigma$-coterms
`Papers.arxiv_1612_02106.Coterm`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1612_02106.Coterm.bindRel`, `Papers.arxiv_1612_02106.Coterm.bind`,
  `Papers.arxiv_1612_02106.Coterm.map`, `Papers.arxiv_1612_02106.Coterm.join`: simultaneous
  substitution, monad laws, monotonicity, preservation of consistent suprema (`bind_isLUB`), and
  the finite-approximation law for substitution (`bind_isLUB_finApprox`).
- `Papers.arxiv_1612_02106.Coterm.vars`,
  `Papers.arxiv_1612_02106.Coterm.vars_countable`,
  `Papers.arxiv_1612_02106.Coterm.existsUnique_map_eq_of_injective`: variable support,
  countability of variable occurrences, and unique pullback along injective variable maps.
- `Papers.arxiv_1612_02106.Coterm.IsRegular`,
  `Papers.arxiv_1612_02106.Coterm.vars_finite_of_isRegular`,
  `Papers.arxiv_1612_02106.Coterm.isRegular_bind`: regular partial coterms (finitely many
  distinct subtrees), finiteness of their variable support, and closure under `⊥`, `var`, `op`,
  `bind`, and `map`.

## Source correspondence

Formalizes the monad structure (simultaneous substitution and functorial action), variable support,
and regular coterms from Section 2 (lines 91–112), Section 3 (Example 3.1 `\label{ex:FTCT}`,
lines 183–207), and Section 4 (Example 4.1, lines 292–304; Lemma 4.2, lines 306–318; Definition
4.4 `\label{def:quasireg}`, lines 325–336; and the substitution and regularity properties used in
Theorems 4.5, 4.7, and 4.9 `\label{thm:Delalg1}`–`\label{thm:Delalg3}`, lines 365–504) of
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
`arXiv:1612.02106v5`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

universe u v w z

namespace Coterm

section Substitution

variable {ops : ℕ → Type u} {X : Type v} {Y : Type w} {Z : Type z}

/-- Relation characterizing when address `p` in the substituted coterm `t.bind σ` receives node
label `l`: either directly from an operation node of `t` at `p`, or from `(σ x).label p₂` at a
split `p = p₁ ++ p₂` where `t.label p₁ = some (.var x)`. -/
def bindRel (t : Coterm ops X) (σ : X → Coterm ops Y) (p : List ℕ)
    (l : CotermLabel ops Y) : Prop :=
  (∃ n f, l = .op n f ∧ t.label p = some (.op n f)) ∨
  (∃ p₁ p₂ x, p = p₁ ++ p₂ ∧ t.label p₁ = some (.var x) ∧ (σ x).label p₂ = some l)

private lemma var_prefix_unique {t : Coterm ops X} {p₁ p₂ p₁' p₂' : List ℕ} {x x' : X}
    (heq : p₁ ++ p₂ = p₁' ++ p₂') (h₁ : t.label p₁ = some (.var x))
    (h₁' : t.label p₁' = some (.var x')) : p₁ = p₁' ∧ p₂ = p₂' ∧ x = x' := by
  rcases List.append_eq_append_iff.mp heq with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
  · cases r with
    | nil =>
      rw [List.append_nil] at hr1; rw [List.nil_append] at hr2; subst hr1; subst hr2
      rw [h₁] at h₁'; injection h₁' with hx; injection hx with hx; exact ⟨rfl, rfl, hx⟩
    | cons k r' =>
      rw [hr1] at h₁'; rw [label_append_of_var h₁ (List.cons_ne_nil k r')] at h₁'; cases h₁'
  · cases r with
    | nil =>
      rw [List.append_nil] at hr1; rw [List.nil_append] at hr2; subst hr1; subst hr2
      rw [h₁] at h₁'; injection h₁' with hx; injection hx with hx; exact ⟨rfl, rfl, hx⟩
    | cons k r' =>
      rw [hr1] at h₁; rw [label_append_of_var h₁' (List.cons_ne_nil k r')] at h₁; cases h₁

private lemma bindRel_functional {t : Coterm ops X} {σ : X → Coterm ops Y} {p : List ℕ}
    {l₁ l₂ : CotermLabel ops Y} (h₁ : bindRel t σ p l₁) (h₂ : bindRel t σ p l₂) : l₁ = l₂ := by
  rcases h₁ with ⟨n₁, f₁, rfl, ht₁⟩ | ⟨p₁, p₂, x₁, rfl, ht₁, hσ₁⟩
  · rcases h₂ with ⟨n₂, f₂, rfl, ht₂⟩ | ⟨p₁, p₂, x₂, hp, ht₂, _⟩
    · rw [ht₁] at ht₂; injection ht₂ with h; injection h with hn hf; subst hn; rw [eq_of_heq hf]
    · cases p₂ with
      | nil => rw [List.append_nil] at hp; rw [hp, ht₂] at ht₁; cases ht₁
      | cons k p₂' =>
        rw [hp, label_append_of_var ht₂ (List.cons_ne_nil k p₂')] at ht₁; cases ht₁
  · rcases h₂ with ⟨n₂, f₂, rfl, ht₂⟩ | ⟨p₁', p₂', x₂, hp, ht₂, hσ₂⟩
    · cases p₂ with
      | nil => rw [List.append_nil] at ht₂; rw [ht₁] at ht₂; cases ht₂
      | cons k p₂' =>
        rw [label_append_of_var ht₁ (List.cons_ne_nil k p₂')] at ht₂; cases ht₂
    · obtain ⟨rfl, rfl, rfl⟩ := var_prefix_unique hp ht₁ ht₂; rw [hσ₁] at hσ₂
      exact Option.some.inj hσ₂

private lemma bindRel_prefix_closed {t : Coterm ops X} {σ : X → Coterm ops Y} {p : List ℕ} {k : ℕ}
    {l' : CotermLabel ops Y} (h : bindRel t σ (p ++ [k]) l') :
    ∃ l, bindRel t σ p l ∧ k < l.arity := by
  rcases h with ⟨n, f, rfl, ht⟩ | ⟨p₁, p₂, x, hp, ht, hσ⟩
  · obtain ⟨l, hl, hk⟩ := t.prefix_closed p k (.op n f) ht
    cases l with
    | var x => simp at hk
    | op m g => exact ⟨.op m g, Or.inl ⟨m, g, rfl, hl⟩, hk⟩
  · cases p₂ using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hp; subst hp
      obtain ⟨l, hl, hk⟩ := t.prefix_closed p k (.var x) ht
      cases l with
      | var y => simp at hk
      | op m g => exact ⟨.op m g, Or.inl ⟨m, g, rfl, hl⟩, hk⟩
    | append_singleton q j =>
      rw [← List.append_assoc] at hp
      have hp' := List.append_inj_left' hp rfl
      have hkj : k = j := List.singleton_injective (List.append_inj_right' hp rfl)
      subst hkj
      obtain ⟨l, hl, hk⟩ := (σ x).prefix_closed q k l' hσ
      exact ⟨l, Or.inr ⟨p₁, q, x, hp', ht, hl⟩, hk⟩

/-- Simultaneous substitution `t.bind σ` replacing every occurrence of a variable `x` in `t` with
the partial coterm `σ x`. -/
noncomputable def bind (t : Coterm ops X) (σ : X → Coterm ops Y) : Coterm ops Y where
  label p := by
    classical
    exact if h : ∃ l, bindRel t σ p l then some h.choose else none
  prefix_closed p k l' h := by
    classical
    by_cases hex : ∃ l, bindRel t σ (p ++ [k]) l
    · rw [dite_eq_left hex] at h; injection h with hl'; subst hl'
      obtain ⟨l, hl, hk⟩ := bindRel_prefix_closed hex.choose_spec
      have hexp : ∃ l₀, bindRel t σ p l₀ := ⟨l, hl⟩
      refine ⟨l, ?_, hk⟩
      rw [dite_eq_left hexp]
      exact congrArg some (bindRel_functional hexp.choose_spec hl)
    · rw [dite_eq_right hex] at h; cases h

/-- Exact characterization of the labels of `t.bind σ`. -/
lemma label_bind_eq_some_iff {t : Coterm ops X} {σ : X → Coterm ops Y} {p : List ℕ}
    {l : CotermLabel ops Y} :
    (t.bind σ).label p = some l ↔
      (∃ n f, l = .op n f ∧ t.label p = some (.op n f)) ∨
      (∃ p₁ p₂ x, p = p₁ ++ p₂ ∧ t.label p₁ = some (.var x) ∧ (σ x).label p₂ = some l) := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ l₀, bindRel t σ p l₀
    · have h' : some hex.choose = some l := by
        simpa only [bind, dite_eq_left hex] using h
      injection h' with hl; exact hl ▸ hex.choose_spec
    · have h' : (none : Option (CotermLabel ops Y)) = some l := by
        simpa only [bind, dite_eq_right hex] using h
      cases h'
  · intro h
    have hex : ∃ l₀, bindRel t σ p l₀ := ⟨l, h⟩
    have hbind : (t.bind σ).label p = some hex.choose := dite_eq_left hex
    rw [hbind]
    exact congrArg some (bindRel_functional hex.choose_spec h)

@[simp]
lemma bind_bot (σ : X → Coterm ops Y) : (⊥ : Coterm ops X).bind σ = ⊥ := by
  apply ext; intro p
  cases h : ((⊥ : Coterm ops X).bind σ).label p with
  | none => rfl
  | some l =>
    rcases label_bind_eq_some_iff.mp h with ⟨_, _, _, ht⟩ | ⟨_, _, _, _, ht, _⟩ <;> simp at ht

@[simp]
lemma bind_var (x : X) (σ : X → Coterm ops Y) : (var x).bind σ = σ x := by
  apply ext_iff_some; intro p l; rw [label_bind_eq_some_iff]
  constructor
  · rintro (⟨_, _, _, ht⟩ | ⟨p₁, p₂, x', rfl, ht, hσ⟩)
    · cases p <;> simp at ht
    · obtain ⟨rfl, hx⟩ := label_var_eq_some_iff.mp ht
      injection hx with hx; subst hx; exact hσ
  · intro hσ; exact Or.inr ⟨[], p, x, rfl, label_var_nil x, hσ⟩

@[simp]
lemma bind_op {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) (σ : X → Coterm ops Y) :
    (op f args).bind σ = op f (fun i ↦ (args i).bind σ) := by
  apply ext_iff_some; intro p l; rw [label_bind_eq_some_iff]
  constructor
  · rintro (⟨m, g, rfl, ht⟩ | ⟨p₁, p₂, x, rfl, ht, hσ⟩)
    · cases p with
      | nil =>
        simp only [label_op_nil, Option.some.injEq, CotermLabel.op.injEq] at ht
        rcases ht with ⟨rfl, hg⟩; obtain rfl := eq_of_heq hg; rfl
      | cons k p' =>
        simp only [label_op_cons] at ht; split_ifs at ht with hk
        simpa [hk] using label_bind_eq_some_iff.mpr (Or.inl ⟨m, g, rfl, ht⟩)
    · cases p₁ with
      | nil => simp at ht
      | cons k p₁' =>
        simp only [label_op_cons] at ht; split_ifs at ht with hk
        simpa [hk] using label_bind_eq_some_iff.mpr (Or.inr ⟨p₁', p₂, x, rfl, ht, hσ⟩)
  · intro h
    cases p with
    | nil => simp only [label_op_nil, Option.some.injEq] at h; exact Or.inl ⟨n, f, h.symm, rfl⟩
    | cons k p' =>
      simp only [label_op_cons] at h; split_ifs at h with hk
      rcases label_bind_eq_some_iff.mp h with ⟨m, g, rfl, harg⟩ | ⟨p₁, p₂, x, hp', harg, hσ⟩
      · exact Or.inl ⟨m, g, rfl, by simp [hk, harg]⟩
      · exact Or.inr ⟨k :: p₁, p₂, x, by simp [hp'], by simp [hk, harg], hσ⟩

/-- Right unit law for substitution: substituting `var` leaves every coterm unchanged. -/
@[simp]
lemma bind_var_self (t : Coterm ops X) : t.bind var = t := by
  apply ext_iff_some; intro p l; rw [label_bind_eq_some_iff]
  constructor
  · rintro (⟨n, f, rfl, ht⟩ | ⟨p₁, p₂, x, rfl, ht, hσ⟩)
    · exact ht
    · obtain ⟨rfl, rfl⟩ := label_var_eq_some_iff.mp hσ; simpa using ht
  · intro ht
    cases l with
    | op n f => exact Or.inl ⟨n, f, rfl, ht⟩
    | var x => exact Or.inr ⟨p, [], x, (List.append_nil p).symm, ht, rfl⟩

/-- Associativity law for coterm substitution. -/
theorem bind_assoc (t : Coterm ops X) (σ : X → Coterm ops Y) (τ : Y → Coterm ops Z) :
    (t.bind σ).bind τ = t.bind (fun x ↦ (σ x).bind τ) := by
  apply ext_iff_some; intro p l; simp only [label_bind_eq_some_iff]
  constructor
  · rintro (⟨n, f, rfl, h⟩ | ⟨q₁, q₂, y, rfl, h, hτ⟩)
    · rcases h with ⟨m, g, heq, ht⟩ | ⟨p₁, p₂, x, rfl, ht, hσ⟩
      · injection heq with hn hf; subst hn; obtain rfl := eq_of_heq hf
        exact Or.inl ⟨n, f, rfl, ht⟩
      · exact Or.inr ⟨p₁, p₂, x, rfl, ht, Or.inl ⟨n, f, rfl, hσ⟩⟩
    · rcases h with ⟨_, _, heq, _⟩ | ⟨p₁, r, x, rfl, ht, hσ⟩
      · cases heq
      · exact Or.inr ⟨p₁, r ++ q₂, x, List.append_assoc p₁ r q₂, ht,
          Or.inr ⟨r, q₂, y, rfl, hσ, hτ⟩⟩
  · rintro (⟨n, f, rfl, ht⟩ | ⟨p₁, p₂, x, rfl, ht, h⟩)
    · exact Or.inl ⟨n, f, rfl, Or.inl ⟨n, f, rfl, ht⟩⟩
    · rcases h with ⟨n, f, rfl, hσ⟩ | ⟨r, q₂, y, rfl, hσ, hτ⟩
      · exact Or.inl ⟨n, f, rfl, Or.inr ⟨p₁, p₂, x, rfl, ht, hσ⟩⟩
      · exact Or.inr ⟨p₁ ++ r, q₂, y, (List.append_assoc p₁ r q₂).symm,
          Or.inr ⟨p₁, r, x, rfl, ht, hσ⟩, hτ⟩

/-- Substitution is monotone in both the coterm `t` and the substitution `σ`. -/
lemma bind_mono {t₁ t₂ : Coterm ops X} {σ₁ σ₂ : X → Coterm ops Y}
    (ht : t₁ ≤ t₂) (hσ : ∀ x, σ₁ x ≤ σ₂ x) : t₁.bind σ₁ ≤ t₂.bind σ₂ := by
  intro p l hp
  rcases label_bind_eq_some_iff.mp hp with ⟨n, f, rfl, h⟩ | ⟨p₁, p₂, x, rfl, h₁, h₂⟩
  · exact label_bind_eq_some_iff.mpr (Or.inl ⟨n, f, rfl, ht p (.op n f) h⟩)
  · exact label_bind_eq_some_iff.mpr (Or.inr ⟨p₁, p₂, x, rfl, ht p₁ (.var x) h₁, hσ x p₂ l h₂⟩)

/-- Substitution preserves arbitrary existing suprema in its first argument. -/
theorem bind_isLUB {E : Set (Coterm ops X)} {t : Coterm ops X} (ht : IsLUB E t)
    (σ : X → Coterm ops Y) :
    IsLUB ((fun s ↦ s.bind σ) '' E) (t.bind σ) := by
  have hcons : IsConsistent E := isConsistent_of_bddAbove ⟨t, ht.1⟩
  have heq : t = consistentSup E hcons := ht.unique (isLUB_consistentSup hcons)
  subst heq
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact bind_mono ((isLUB_consistentSup hcons).1 hs) (fun _ ↦ le_rfl)
  · intro u hu p l hp
    rcases label_bind_eq_some_iff.mp hp with ⟨n, f, rfl, h⟩ | ⟨p₁, p₂, x, rfl, h₁, h₂⟩
    · obtain ⟨s, hsE, hs⟩ := (label_consistentSup_eq_some_iff hcons).mp h
      exact hu ⟨s, hsE, rfl⟩ p (.op n f) (label_bind_eq_some_iff.mpr (Or.inl ⟨n, f, rfl, hs⟩))
    · obtain ⟨s, hsE, hs⟩ := (label_consistentSup_eq_some_iff hcons).mp h₁
      exact hu ⟨s, hsE, rfl⟩ (p₁ ++ p₂) l
        (label_bind_eq_some_iff.mpr (Or.inr ⟨p₁, p₂, x, rfl, hs, h₂⟩))

/-- Substitution preserves suprema of consistent sets of coterms. -/
theorem bind_isLUB_of_isConsistent {E : Set (Coterm ops X)} (hE : IsConsistent E)
    (σ : X → Coterm ops Y) :
    IsLUB ((fun s ↦ s.bind σ) '' E) ((consistentSup E hE).bind σ) :=
  bind_isLUB (isLUB_consistentSup hE) σ

/-- The variable support of a partial coterm: all variables appearing at some address in `t`. -/
def vars (t : Coterm ops X) : Set X :=
  { x | ∃ p, t.label p = some (.var x) }

lemma mem_vars_iff {t : Coterm ops X} {x : X} : x ∈ t.vars ↔ ∃ p, t.label p = some (.var x) :=
  Iff.rfl

@[simp]
lemma vars_bot : (⊥ : Coterm ops X).vars = ∅ := by ext x; simp [vars]

@[simp]
lemma vars_var (x : X) : (var (ops := ops) x).vars = {x} := by
  ext y; simp only [vars, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp⟩; obtain ⟨_, h⟩ := label_var_eq_some_iff.mp hp; injection h
  · rintro rfl; exact ⟨[], rfl⟩

lemma vars_op {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) :
    (op f args).vars = ⋃ i : Fin n, (args i).vars := by
  ext x; simp only [vars, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons k q =>
      simp only [label_op_cons] at hp; split_ifs at hp with hk; exact ⟨⟨k, hk⟩, q, hp⟩
  · rintro ⟨i, q, hq⟩; exact ⟨i.val :: q, by simp [i.isLt, hq]⟩

/-- Substitution `t.bind σ` depends only on the values of `σ` on `t.vars`. -/
lemma bind_congr {t : Coterm ops X} {σ₁ σ₂ : X → Coterm ops Y}
    (h : ∀ x ∈ t.vars, σ₁ x = σ₂ x) : t.bind σ₁ = t.bind σ₂ := by
  apply ext_iff_some; intro p l; simp only [label_bind_eq_some_iff]
  constructor
  · rintro (h' | ⟨p₁, p₂, x, rfl, h₁, h₂⟩)
    · exact Or.inl h'
    · exact Or.inr ⟨p₁, p₂, x, rfl, h₁, by rw [← h x ⟨p₁, h₁⟩]; exact h₂⟩
  · rintro (h' | ⟨p₁, p₂, x, rfl, h₁, h₂⟩)
    · exact Or.inl h'
    · exact Or.inr ⟨p₁, p₂, x, rfl, h₁, by rw [h x ⟨p₁, h₁⟩]; exact h₂⟩

/-- Substituting finite coterms into a finite coterm yields a finite coterm. -/
lemma isFinite_bind {s : Coterm ops X} {σ : X → Coterm ops Y}
    (hs : s.IsFinite) (hσ : ∀ x ∈ s.vars, (σ x).IsFinite) : (s.bind σ).IsFinite := by
  refine isFinite_induction
    (P := fun u ↦ (∀ x ∈ u.vars, (σ x).IsFinite) → (u.bind σ).IsFinite)
    (fun _ ↦ by simp) (fun x hx ↦ ?_) (fun n f args _ ih hargs ↦ ?_) hs hσ
  · rw [bind_var]; exact hx x (by simp)
  · rw [bind_op, isFinite_op_iff]; intro i
    exact ih i fun x hx ↦ hargs x (by rw [vars_op]; exact Set.mem_iUnion.mpr ⟨i, hx⟩)

/-- Substituting finite approximations into a finite approximation gives a finite approximation. -/
lemma finApprox_bind {s t : Coterm ops X} {σ' σ : X → Coterm ops Y}
    (hs : s.FinApprox t) (hσ : ∀ x, (σ' x).FinApprox (σ x)) :
    (s.bind σ').FinApprox (t.bind σ) :=
  ⟨isFinite_bind hs.1 (fun x _ ↦ (hσ x).1), bind_mono hs.2 (fun x ↦ (hσ x).2)⟩

/-- Every finite approximation of `t.bind σ` lies below `s.bind σ'` for some finite approximations
`s ≪ t` and `σ' x ≪ σ x`. -/
lemma exists_le_bind_of_finApprox {r : Coterm ops Y} {t : Coterm ops X} {σ : X → Coterm ops Y}
    (hr : r.FinApprox (t.bind σ)) :
    ∃ (s : Coterm ops X) (σ' : X → Coterm ops Y),
      s.FinApprox t ∧ (∀ x, (σ' x).FinApprox (σ x)) ∧ r ≤ s.bind σ' := by
  obtain ⟨d, hd⟩ := exists_trunc_eq_of_isFinite hr.1
  refine ⟨t.trunc d, fun x ↦ (σ x).trunc d, trunc_finApprox d t,
    fun x ↦ trunc_finApprox d (σ x), ?_⟩
  intro p l hp
  have hlen : p.length < d := by
    rw [← hd] at hp; simp only [label_trunc] at hp; split_ifs at hp with hlt; exact hlt
  rcases label_bind_eq_some_iff.mp (hr.2 p l hp) with ⟨n, f, rfl, ht⟩ | ⟨p₁, p₂, x, rfl, ht, hσ⟩
  · exact label_bind_eq_some_iff.mpr (Or.inl ⟨n, f, rfl, by simp [hlen, ht]⟩)
  · simp only [List.length_append] at hlen
    have hp₁ : p₁.length < d := by omega
    have hp₂ : p₂.length < d := by omega
    exact label_bind_eq_some_iff.mpr
      (Or.inr ⟨p₁, p₂, x, rfl, by simp [hp₁, ht], by simp [hp₂, hσ]⟩)

/-- Approximation law for substitution: `t.bind σ` is the least upper bound of all substitutions
`s.bind σ'` with `s ≪ t` and `σ' x ≪ σ x` for all `x`. -/
theorem bind_isLUB_finApprox (t : Coterm ops X) (σ : X → Coterm ops Y) :
    IsLUB { r : Coterm ops Y | ∃ (s : Coterm ops X) (σ' : X → Coterm ops Y),
      s.FinApprox t ∧ (∀ x, (σ' x).FinApprox (σ x)) ∧ r = s.bind σ' } (t.bind σ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, σ', hs, hσ, rfl⟩; exact bind_mono hs.2 (fun x ↦ (hσ x).2)
  · intro u hu p l hp
    have hfin : ((t.bind σ).trunc (p.length + 1)).FinApprox (t.bind σ) :=
      trunc_finApprox (p.length + 1) (t.bind σ)
    obtain ⟨s, σ', hs, hσ, hle⟩ := exists_le_bind_of_finApprox hfin
    exact (le_trans hle (hu ⟨s, σ', hs, hσ, rfl⟩)) p l (by simp [hp])

/-- Functorial action of `Coterm` on variable maps `g : X → Y`. -/
noncomputable def map (g : X → Y) (t : Coterm ops X) : Coterm ops Y :=
  t.bind (fun x ↦ var (g x))

/-- Monad multiplication `join : Coterm ops (Coterm ops X) → Coterm ops X`. -/
noncomputable def join (t : Coterm ops (Coterm ops X)) : Coterm ops X :=
  t.bind id

/-- Label-level formula for `Coterm.map`. -/
lemma map_label_eq (g : X → Y) (t : Coterm ops X) (p : List ℕ) :
    (t.map g).label p = (t.label p).map (CotermLabel.map g) := by
  cases h : t.label p with
  | some l =>
    simp only [Option.map_some]
    refine label_bind_eq_some_iff.mpr ?_
    cases l with
    | op n f => exact Or.inl ⟨n, f, rfl, h⟩
    | var x => exact Or.inr ⟨p, [], x, (List.append_nil p).symm, h, rfl⟩
  | none =>
    simp only [Option.map_none]
    cases h' : (t.map g).label p with
    | none => rfl
    | some l =>
      rcases label_bind_eq_some_iff.mp h' with ⟨_, _, _, ht⟩ | ⟨p₁, p₂, x, hp, ht, hσ⟩
      · rw [h] at ht; cases ht
      · obtain ⟨rfl, _⟩ := label_var_eq_some_iff.mp hσ; rw [List.append_nil] at hp; subst hp
        rw [h] at ht; cases ht

@[simp]
lemma map_id (t : Coterm ops X) : t.map id = t := bind_var_self t

@[simp]
lemma map_comp (g : X → Y) (h : Y → Z) (t : Coterm ops X) :
    (t.map g).map h = t.map (h ∘ g) := by
  simp only [map, bind_assoc, bind_var, Function.comp_apply]

@[simp]
lemma map_bot (g : X → Y) : (⊥ : Coterm ops X).map g = ⊥ := bind_bot _

@[simp]
lemma map_var (g : X → Y) (x : X) : (var (ops := ops) x).map g = var (g x) := bind_var x _

@[simp]
lemma map_op (g : X → Y) {n : ℕ} (f : ops n) (args : Fin n → Coterm ops X) :
    (op f args).map g = op f (fun i ↦ (args i).map g) := bind_op f args _

lemma map_mono (g : X → Y) : Monotone (map (ops := ops) g) :=
  fun _ _ h ↦ bind_mono h (fun _ ↦ le_rfl)

lemma map_injective {g : X → Y} (hg : Function.Injective g) :
    Function.Injective (map (ops := ops) g) := by
  intro t₁ t₂ h; apply ext; intro p
  have hp := congrArg (fun t ↦ t.label p) h
  rw [map_label_eq, map_label_eq] at hp
  exact Option.map_injective (CotermLabel.map_injective hg) hp

lemma domain_map (g : X → Y) (t : Coterm ops X) : (t.map g).domain = t.domain := by
  ext p
  simp only [mem_domain_iff, map_label_eq, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, l, hl, _⟩ ↦ ⟨l, hl⟩, fun ⟨l, hl⟩ ↦ ⟨l.map g, l, hl, rfl⟩⟩

@[simp]
lemma isFinite_map_iff (g : X → Y) (t : Coterm ops X) : (t.map g).IsFinite ↔ t.IsFinite :=
  iff_of_eq (congrArg Set.Finite (domain_map g t))

/-- Finite approximations of `t.map g` are precisely the images under `map g` of finite
approximations of `t`. -/
lemma finApprox_map_iff {g : X → Y} {t : Coterm ops X} {u : Coterm ops Y} :
    u.FinApprox (t.map g) ↔ ∃ s : Coterm ops X, s.FinApprox t ∧ s.map g = u := by
  constructor
  · rintro ⟨hfin, hle⟩
    let s : Coterm ops X :=
      { label := fun p ↦ if (u.label p).isSome then t.label p else none
        prefix_closed := fun p k l' h ↦ by
          split_ifs at h with hsome
          obtain ⟨l₁, hl₁⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨l₀, hl₀, _⟩ := u.prefix_closed p k l₁ hl₁
          obtain ⟨l, hl, hk⟩ := t.prefix_closed p k l' h
          exact ⟨l, by simp [hl₀, hl], hk⟩ }
    have hsle : s ≤ t := fun p l hp ↦ by simp only [s] at hp; split_ifs at hp; exact hp
    have hsdom : s.domain ⊆ u.domain := fun p hp ↦ by
      obtain ⟨l, hl⟩ := mem_domain_iff.mp hp
      simp only [s] at hl; split_ifs at hl with hsome; exact hsome
    refine ⟨s, ⟨hfin.subset hsdom, hsle⟩, ?_⟩
    apply ext; intro p; rw [map_label_eq]
    cases hu : u.label p with
    | none => simp [s, hu]
    | some l => have htg := hle p l hu; rw [map_label_eq] at htg; simp [s, hu, htg]
  · rintro ⟨s, ⟨hfin, hle⟩, rfl⟩; exact ⟨(isFinite_map_iff g s).mpr hfin, map_mono g hle⟩

@[simp]
lemma join_bot : (⊥ : Coterm ops (Coterm ops X)).join = ⊥ := bind_bot id

@[simp]
lemma join_var (t : Coterm ops X) : (var t).join = t := bind_var t id

@[simp]
lemma join_op {n : ℕ} (f : ops n) (args : Fin n → Coterm ops (Coterm ops X)) :
    (op f args).join = op f (fun i ↦ (args i).join) := bind_op f args id

@[simp]
lemma join_map_var (t : Coterm ops X) : (t.map var).join = t := by simp [join, map, bind_assoc]

lemma join_map (g : X → Y) (t : Coterm ops (Coterm ops X)) :
    (t.map (map g)).join = t.join.map g := by simp [join, map, bind_assoc]

lemma join_join (t : Coterm ops (Coterm ops (Coterm ops X))) :
    t.join.join = (t.map join).join := by simp [join, map, bind_assoc]

lemma bind_eq_join_map (t : Coterm ops X) (σ : X → Coterm ops Y) :
    t.bind σ = (t.map σ).join := by simp [join, map, bind_assoc]

end Substitution

section SupportAndRegular

variable {ops : ℕ → Type u} {X : Type v} {Y : Type w}

/-- Every partial coterm contains at most countably many distinct variables. -/
theorem vars_countable (t : Coterm ops X) : t.vars.Countable := by
  classical
  let dom : Set (List ℕ) := { p | ∃ x, t.label p = some (.var x) }
  let f : dom → t.vars := fun p ↦ ⟨p.2.choose, ⟨p.1, p.2.choose_spec⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, p, hp⟩
    refine ⟨⟨p, ⟨x, hp⟩⟩, Subtype.ext ?_⟩
    have hchoose : t.label p = some (.var (⟨x, hp⟩ : ∃ y, t.label p = some (.var y)).choose) :=
      (⟨x, hp⟩ : ∃ y, t.label p = some (.var y)).choose_spec
    have hvar : CotermLabel.var (ops := ops)
        (⟨x, hp⟩ : ∃ y, t.label p = some (.var y)).choose = .var x :=
      Option.some.inj (hchoose.symm.trans hp)
    injection hvar
  exact hsurj.countable

/-- If `h : X → Y` is injective and every variable occurring in `t` lies in `Set.range h`,
then `t` arises uniquely as `s.map h` for a coterm `s` over `X`. -/
theorem existsUnique_map_eq_of_injective {h : X → Y} (hh : Function.Injective h)
    {t : Coterm ops Y} (ht : t.vars ⊆ Set.range h) :
    ∃! s : Coterm ops X, s.map h = t := by
  classical
  let pullLabel : (p : List ℕ) → Option (CotermLabel ops X) := fun p ↦
    match hp : t.label p with
    | none => none
    | some (.op n f) => some (.op n f)
    | some (.var y) => some (.var (ht ⟨p, hp⟩).choose)
  have hmap_pull : ∀ p, (pullLabel p).map (CotermLabel.map h) = t.label p := by
    intro p; dsimp only [pullLabel]; split
    · rename_i hp; exact hp.symm
    · rename_i n f hp; exact hp.symm
    · rename_i y hp
      simp only [Option.map_some, CotermLabel.map_var, (ht ⟨p, hp⟩).choose_spec]; exact hp.symm
  let s : Coterm ops X :=
    { label := pullLabel
      prefix_closed := fun p k l' hl' ↦ by
        have ht' : t.label (p ++ [k]) = some (l'.map h) := by
          rw [← hmap_pull (p ++ [k]), hl']; rfl
        obtain ⟨l, hl, hk⟩ := t.prefix_closed p k (l'.map h) ht'
        have hpull : (pullLabel p).map (CotermLabel.map h) = some l := by rw [hmap_pull p, hl]
        cases hsp : pullLabel p with
        | none => rw [hsp] at hpull; cases hpull
        | some lx =>
          rw [hsp] at hpull; injection hpull with hxl
          exact ⟨lx, rfl, by simpa [← hxl] using hk⟩ }
  have hseq : s.map h = t := by
    apply ext; intro p; exact (map_label_eq h s p).trans (hmap_pull p)
  refine ⟨s, hseq, fun s' hs' ↦ map_injective hh (hs'.trans hseq.symm)⟩

/-- A partial coterm `t` is regular if it has only finitely many distinct subtrees. -/
def IsRegular (t : Coterm ops X) : Prop :=
  (Set.range t.subtree).Finite

@[simp]
lemma isRegular_bot : (⊥ : Coterm ops X).IsRegular := by
  refine (Set.finite_singleton (⊥ : Coterm ops X)).subset ?_; rintro _ ⟨p, rfl⟩; simp

@[simp]
lemma isRegular_var (x : X) : (var (ops := ops) x).IsRegular := by
  refine ((Set.finite_singleton (⊥ : Coterm ops X)).insert (var x)).subset ?_
  rintro _ ⟨p, rfl⟩; cases p <;> simp

/-- Regular coterms are closed under operation symbols `op f`. -/
lemma isRegular_op {n : ℕ} (f : ops n) {args : Fin n → Coterm ops X}
    (h : ∀ i, (args i).IsRegular) : (op f args).IsRegular := by
  have hfin : (insert (op f args) (insert (⊥ : Coterm ops X)
      (⋃ i : Fin n, Set.range (args i).subtree))).Finite :=
    ((Set.finite_iUnion h).insert ⊥).insert (op f args)
  refine hfin.subset ?_
  rintro _ ⟨p, rfl⟩
  cases p with
  | nil => simp
  | cons k q =>
    by_cases hk : k < n
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_)
      refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, q, ?_⟩
      apply ext; intro r; simp [hk]
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl ?_))
      exact subtree_op_cons_of_ge f args (Nat.le_of_not_lt hk) q

/-- Every finite partial coterm is regular. -/
lemma isRegular_of_isFinite {t : Coterm ops X} (ht : t.IsFinite) : t.IsRegular :=
  isFinite_induction isRegular_bot isRegular_var (fun _ f _ _ ih ↦ isRegular_op f ih) ht

/-- Every regular partial coterm has finite variable support. -/
theorem vars_finite_of_isRegular {t : Coterm ops X} (ht : t.IsRegular) : t.vars.Finite := by
  have hsub : var '' t.vars ⊆ Set.range t.subtree := by
    rintro _ ⟨x, ⟨p, hp⟩, rfl⟩; exact ⟨p, subtree_eq_var_of_label_var hp⟩
  exact (ht.subset hsub).of_finite_image (fun _ _ _ _ h ↦ var_inj h)

/-- If no prefix of `p` is labeled by a variable in `t`, then the subtree of `t.bind σ` at `p`
equals `(t.subtree p).bind σ`. -/
lemma subtree_bind_of_no_var_prefix {t : Coterm ops X} {σ : X → Coterm ops Y} {p : List ℕ}
    (hno : ∀ p₁ p₂ x, p = p₁ ++ p₂ → t.label p₁ ≠ some (.var x)) :
    (t.bind σ).subtree p = (t.subtree p).bind σ := by
  apply ext_iff_some; intro q l; simp only [label_subtree, label_bind_eq_some_iff]
  constructor
  · rintro (⟨n, f, rfl, ht⟩ | ⟨p₁, p₂, x, hpq, ht, hσ⟩)
    · exact Or.inl ⟨n, f, rfl, ht⟩
    · rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩
      · exact Or.inr ⟨r, p₂, x, rfl, ht, hσ⟩
      · exact (hno p₁ r x rfl ht).elim
  · rintro (⟨n, f, rfl, ht⟩ | ⟨q₁, p₂, x, rfl, ht, hσ⟩)
    · exact Or.inl ⟨n, f, rfl, ht⟩
    · exact Or.inr ⟨p ++ q₁, p₂, x, (List.append_assoc p q₁ p₂).symm, ht, hσ⟩

/-- If `p = p₁ ++ p₂` with `t.label p₁ = some (.var x)`, then the subtree of `t.bind σ` at `p`
equals `(σ x).subtree p₂`. -/
lemma subtree_bind_of_var_prefix {t : Coterm ops X} {σ : X → Coterm ops Y}
    {p₁ p₂ : List ℕ} {x : X} (hp₁ : t.label p₁ = some (.var x)) :
    (t.bind σ).subtree (p₁ ++ p₂) = (σ x).subtree p₂ := by
  apply ext_iff_some; intro q l
  simp only [label_subtree, label_bind_eq_some_iff, List.append_assoc]
  constructor
  · rintro (⟨n, f, rfl, ht⟩ | ⟨r₁, r₂, x', heq, hr₁, hσ⟩)
    · cases hq : p₂ ++ q with
      | nil => rw [hq, List.append_nil, hp₁] at ht; cases ht
      | cons k r => rw [hq, label_append_of_var hp₁ (List.cons_ne_nil k r)] at ht; cases ht
    · obtain ⟨rfl, rfl, rfl⟩ := var_prefix_unique heq hp₁ hr₁; exact hσ
  · intro hσ; exact Or.inr ⟨p₁, p₂ ++ q, x, rfl, hp₁, hσ⟩

/-- Regular partial coterms are closed under substitution. -/
theorem isRegular_bind {t : Coterm ops X} {σ : X → Coterm ops Y}
    (ht : t.IsRegular) (hσ : ∀ x ∈ t.vars, (σ x).IsRegular) : (t.bind σ).IsRegular := by
  have hfin : (((fun s ↦ s.bind σ) '' Set.range t.subtree) ∪
      (⋃ x ∈ t.vars, Set.range (σ x).subtree)).Finite :=
    (ht.image _).union ((vars_finite_of_isRegular ht).biUnion fun x hx ↦ hσ x hx)
  refine hfin.subset ?_
  rintro _ ⟨p, rfl⟩
  by_cases hpre : ∃ p₁ p₂ x, p = p₁ ++ p₂ ∧ t.label p₁ = some (.var x)
  · obtain ⟨p₁, p₂, x, rfl, hp₁⟩ := hpre
    exact Or.inr (Set.mem_biUnion ⟨p₁, hp₁⟩ ⟨p₂, (subtree_bind_of_var_prefix hp₁).symm⟩)
  · push Not at hpre
    exact Or.inl ⟨t.subtree p, ⟨p, rfl⟩, (subtree_bind_of_no_var_prefix hpre).symm⟩

/-- Regular partial coterms are closed under variable relabeling. -/
lemma isRegular_map (g : X → Y) {t : Coterm ops X} (ht : t.IsRegular) : (t.map g).IsRegular :=
  isRegular_bind ht (fun x _ ↦ isRegular_var (g x))

end SupportAndRegular

end Coterm

end Papers.arxiv_1612_02106
