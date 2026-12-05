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

public import Papers.arxiv_1602_00912.PitermanProof
public import Papers.arxiv_1602_00912.TotalizeCompress

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Finite Non-Emptiness Parity Game Definitions for Alternating Tree Automata

Defines the local step choices, local reachability and odd-cycle detection, the bad-branch
nondeterministic Büchi automaton `badBranchNBA A`, and the finite non-emptiness parity game
`emptinessGame A` (using Piterman determinization of `badBranchNBA A`) for an alternating tree
automaton `A` on `Fin n` states.

## Main definitions

- `LocalChoice n`: proposition truth assignment and disjunctive choice at a world.
- `localEdge`, `reachLocal`, `canReachLe`, `canReachPosLe`, `canReachEq`: local step graph and
  exact bounded-priority reachability predicates.
- `isValidLocal`: admissibility of a local choice (prop consistency, no Player-0 dead-end, no
  odd-priority local cycle).
- `badBranchNBA A`: `n * (2 * n + 1)`-state NBA recognizing infinite modal branches with odd
  maximum infinitely-occurring priority.
- `EmptinessVert n`, `emptinessInit`, `emptinessGame`: the finite non-emptiness parity game.

## Main results

- `mem_reachLocal_iff`: exact characterization of `reachLocal` via reflexive-transitive closure.
- `canReachLe_iff_exists_localPath`, `canReachPosLe_iff_exists_localPath`,
  `canReachEq_iff_exists_localPath`: exact characterizations of bounded-priority local paths.
- `emptinessVert_card_le`: explicit exponential cardinality bound on `EmptinessVert n`.
-/

public section

namespace Papers.arxiv_1602_00912

/-! ### Part 1: Compressed Priorities, Local Choices, and Local Path Characterization -/

/-- Order- and parity-preserving compressed priority of an ATA state into `{0, ..., 2 * n - 1}`. -/
@[expose] def prioA {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) : ℕ :=
  compressedPrio A.priority q

theorem prioA_eq_compressedPrio {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    prioA A q = compressedPrio A.priority q := rfl

theorem prioA_lt {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    prioA A q < 2 * n :=
  compressedPrio_lt A.priority q

theorem prioA_even_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    Even (prioA A q) ↔ Even (A.priority q) :=
  compressedPrio_even_iff A.priority q

theorem prioA_odd_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    Odd (prioA A q) ↔ Odd (A.priority q) := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, prioA_even_iff]

theorem prioA_lt_of_lt {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    {q₁ q₂ : Fin n} (h : A.priority q₁ < A.priority q₂) : prioA A q₁ < prioA A q₂ :=
  compressedPrio_lt_of_lt A.priority h

theorem prioA_eq_of_eq {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    {q₁ q₂ : Fin n} (h : A.priority q₁ = A.priority q₂) : prioA A q₁ = prioA A q₂ :=
  compressedPrio_eq_of_eq A.priority h

theorem prioA_le_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    {q₁ q₂ : Fin n} : prioA A q₁ ≤ prioA A q₂ ↔ A.priority q₁ ≤ A.priority q₂ := by
  constructor
  · intro h
    by_contra hgt
    have := prioA_lt_of_lt A (Nat.lt_of_not_ge hgt)
    omega
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt (prioA_lt_of_lt A hlt)
    · exact le_of_eq (prioA_eq_of_eq A heq)

/-- Local choice at a Kripke world for an `n`-state ATA: `(val, orChoice)` where `val q` gives the
truth value of the proposition tested at `q` and `orChoice q` picks the left (`false`) or right
(`true`) disjunct at `.or` states. -/
abbrev LocalChoice (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

/-- Atomic proposition tested at state `q`, if `A.trans q` is `.prop p` or `.negProp p`. -/
@[expose] def propOf {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    Option P :=
  match A.trans q with
  | .prop p => some p
  | .negProp p => some p
  | _ => none

theorem propOf_eq_match {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    propOf A q = match A.trans q with | .prop p => some p | .negProp p => some p | _ => none := rfl

/-- Whether state `q` has a `.diamond _` transition. -/
@[expose] def isDiamond {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    Bool :=
  match A.trans q with
  | .diamond _ => true
  | _ => false

theorem isDiamond_eq_match {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (q : Fin n) :
    isDiamond A q = match A.trans q with | .diamond _ => true | _ => false := rfl

/-- Local (non-modal) successor states from `q` under Player 0's local choice `c`. -/
@[expose] def localEdge {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (q : Fin n) : List (Fin n) :=
  match A.trans q with
  | .state q' => [q']
  | .and q₁ q₂ => [q₁, q₂]
  | .or q₁ q₂ => [if c.2 q then q₂ else q₁]
  | _ => []

theorem localEdge_eq_match {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (q : Fin n) :
    localEdge A c q =
      match A.trans q with
      | .state q' => [q']
      | .and q₁ q₂ => [q₁, q₂]
      | .or q₁ q₂ => [if c.2 q then q₂ else q₁]
      | _ => [] := rfl

/-- One-step expansion of a state set under `localEdge`. -/
@[expose] def reachLocalStep {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.biUnion fun q => (localEdge A c q).toFinset

theorem reachLocalStep_eq_union {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) :
    reachLocalStep A c S = S ∪ S.biUnion fun q => (localEdge A c q).toFinset := rfl

/-- All states locally reachable from `S` under `localEdge A c` (in `≤ n` steps). -/
@[expose] def reachLocal {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) : Finset (Fin n) :=
  (reachLocalStep A c)^[n] S

/-- A finite nonempty path in the `localEdge A c` graph. -/
@[expose] def LocalPath {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (l : List (Fin n)) : Prop :=
  l ≠ [] ∧ ∀ i (hi : i + 1 < l.length), l[i + 1]'hi ∈ localEdge A c (l[i]'(by omega))

theorem localPath_singleton {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (q : Fin n) : LocalPath A c [q] :=
  ⟨List.cons_ne_nil _ _, fun _ hi => by simp at hi⟩

theorem localPath_cons {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) {q r : Fin n} {tl : List (Fin n)}
    (he : r ∈ localEdge A c q) (hp : LocalPath A c (r :: tl)) :
    LocalPath A c (q :: r :: tl) := by
  refine ⟨List.cons_ne_nil _ _, fun i hi => ?_⟩
  cases i with
  | zero => simpa using he
  | succ i => exact hp.2 i (by simpa using hi)

theorem localPath_append {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) {l₁ l₂ : List (Fin n)} {m : Fin n}
    (h₁ : LocalPath A c l₁) (h₂ : LocalPath A c l₂)
    (hlast : l₁.getLast? = some m) (hhead : l₂.head? = some m) :
    LocalPath A c (l₁ ++ l₂.tail) := by
  cases l₂ with
  | nil => simp at hhead
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    simp only [List.tail_cons]
    refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 _, fun i hi => ?_⟩
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < l₁.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      exact h₁.2 i hlt
    · by_cases heq : i + 1 = l₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hgl : l₁[i]'(by omega) = x := by
          have := List.getLast?_eq_getElem? (l := l₁)
          rw [hlast] at this
          have hpos : 0 < l₁.length := List.length_pos_of_ne_nil h₁.1
          have hi_eq : i = l₁.length - 1 := by omega
          rw [List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos), Option.some.injEq] at this
          simpa [hi_eq] using this.symm
        rw [hgl]
        simpa [show i + 1 - l₁.length = 0 by omega] using h₂.2 0 (by simp; omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have h2 := h₂.2 (i - l₁.length + 1) (by simp; omega)
        simpa [show i + 1 - l₁.length = i - l₁.length + 1 by omega] using h2

private theorem localPath_simple {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (Q : Fin n → Prop) :
    ∀ (k : ℕ) (l : List (Fin n)) (q r : Fin n),
      l.length ≤ k → LocalPath A c l →
      l.head? = some q → l.getLast? = some r → (∀ u ∈ l, Q u) →
      ∃ l', LocalPath A c l' ∧ l'.Nodup ∧ l'.length ≤ n ∧
        l'.head? = some q ∧ l'.getLast? = some r ∧ (∀ u ∈ l', Q u) := by
  intro k
  induction k with
  | zero =>
    intro l _ _ hlen hp _ _ _
    have := List.length_pos_of_ne_nil hp.1; omega
  | succ k ih =>
    intro l q r hlen hp hh hl hQ
    by_cases hnd : l.Nodup
    · have hlen_n : l.length ≤ n := by
        have := List.toFinset_card_of_nodup hnd
        have hle := Finset.card_le_univ l.toFinset
        rw [Fintype.card_fin] at hle; omega
      exact ⟨l, hp, hnd, hlen_n, hh, hl, hQ⟩
    · -- `l` has a repeated vertex `l[i] = l[j]` with `i < j`: excise `l[i+1..j]`!
      have hex : ∃ i j, ∃ (hi : i < l.length) (hj : j < l.length),
          i < j ∧ l[i]'hi = l[j]'hj := by
        simp only [List.nodup_iff_injective_getElem, Function.Injective, not_forall] at hnd
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
        have hne' : i ≠ j := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact ⟨i, j, hi, hj, hlt, heq⟩
        · exact ⟨j, i, hj, hi, hgt, heq.symm⟩
      obtain ⟨i, j, hi, hj, hij, heq⟩ := hex
      let l₁ := l.take (i + 1)
      let l₂ := l.drop j
      have hl1_ne : l₁ ≠ [] := by simp [l₁, hp.1]
      have hl2_ne : l₂ ≠ [] := by simp [l₂]; omega
      have hl1_len : l₁.length = i + 1 := by simp [l₁]; omega
      have hl2_len : l₂.length = l.length - j := by simp [l₂]
      have hp1 : LocalPath A c l₁ := by
        refine ⟨hl1_ne, fun t ht => ?_⟩
        simp only [l₁, List.getElem_take]
        exact hp.2 t (by omega)
      have hp2 : LocalPath A c l₂ := by
        refine ⟨hl2_ne, fun t ht => ?_⟩
        simp only [l₂, List.getElem_drop]
        have := hp.2 (j + t) (by omega)
        simpa [Nat.add_assoc] using this
      have hl1_last : l₁.getLast? = some (l[i]'hi) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [l₁, hl1_len]
      have hl2_head : l₂.head? = some (l[i]'hi) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [l₂, heq]
      have hp_short := localPath_append A c hp1 hp2 hl1_last hl2_head
      have hlen_short : (l₁ ++ l₂.tail).length ≤ k := by
        simp only [List.length_append, List.length_tail, hl1_len, hl2_len]; omega
      have hh_short : (l₁ ++ l₂.tail).head? = some q := by
        rw [List.head?_append_of_ne_nil _ hl1_ne, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by omega)]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hp.1)] at hh
        simpa [l₁] using hh
      have hl_short : (l₁ ++ l₂.tail).getLast? = some r := by
        by_cases htail : l₂.tail = []
        · rw [htail, List.append_nil, hl1_last]
          have hjeq : j = l.length - 1 := by
            have := congrArg List.length htail
            simp only [List.length_tail, hl2_len, List.length_nil] at this; omega
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
          rw [heq]; simpa [hjeq] using hl
        · have h2_ge : 2 ≤ l₂.length := by
            cases hl2 : l₂ with
            | nil => exact absurd hl2 hl2_ne
            | cons _ t =>
              cases t with
              | nil => exact absurd (by simp [hl2]) htail
              | cons _ _ => simp
          rw [List.getLast?_append_of_ne_nil _ htail, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil htail) Nat.one_pos)]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem
            (Nat.sub_lt (List.length_pos_of_ne_nil hp.1) Nat.one_pos)] at hl
          simp only [List.getElem_tail, l₂, List.getElem_drop, List.length_tail, hl2_len]
          have : j + (l.length - j - 1 - 1 + 1) = l.length - 1 := by omega
          simpa [this] using hl
      have hQ_short : ∀ u ∈ l₁ ++ l₂.tail, Q u := by
        intro u hu
        simp only [List.mem_append] at hu
        rcases hu with h1 | h2
        · exact hQ u (List.mem_of_mem_take h1)
        · exact hQ u (List.mem_of_mem_drop (List.mem_of_mem_tail h2))
      exact ih (l₁ ++ l₂.tail) q r hlen_short hp_short hh_short hl_short hQ_short

private theorem localPath_of_reflTransGen {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (c : LocalChoice n) {q r : Fin n}
    (h : Relation.ReflTransGen (fun u v => v ∈ localEdge A c u) q r) :
    ∃ l, LocalPath A c l ∧ l.head? = some q ∧ l.getLast? = some r := by
  induction h with
  | refl => exact ⟨[q], localPath_singleton A c q, rfl, rfl⟩
  | @tail b d _ hbd ih =>
    obtain ⟨l, hp, hh, hl⟩ := ih
    refine ⟨l ++ [d], ?_, ?_, by simp⟩
    · refine ⟨List.append_ne_nil_of_left_ne_nil hp.1 _, fun i hi => ?_⟩
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < l.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
        exact hp.2 i hlt
      · have hi_eq : i = l.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hgl : l[i]'(by omega) = b := by
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hp.1) Nat.one_pos),
            Option.some.injEq] at hl
          simpa [hi_eq] using hl
        simpa [hgl, show i + 1 - l.length = 0 by omega] using hbd
    · rw [List.head?_append_of_ne_nil _ hp.1]; exact hh

private theorem localPath_dropLast {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (c : LocalChoice n) {l : List (Fin n)} {q r : Fin n}
    (hp : LocalPath A c l) (hlen : 2 ≤ l.length)
    (hh : l.head? = some q) (hl : l.getLast? = some r) :
    ∃ u : Fin n, LocalPath A c l.dropLast ∧ l.dropLast.length = l.length - 1 ∧
      l.dropLast.head? = some q ∧ l.dropLast.getLast? = some u ∧
      r ∈ localEdge A c u ∧ r ∈ l := by
  have hl'_ne : l.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hl'_len : l.dropLast.length = l.length - 1 := List.length_dropLast
  let u := l[l.length - 2]'(by omega)
  have hgl_r : l[l.length - 1]'(by omega) = r := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hl
    exact hl
  have hur : r ∈ localEdge A c u := by
    have := hp.2 (l.length - 2) (by omega)
    simpa [u, show l.length - 2 + 1 = l.length - 1 by omega, hgl_r] using this
  refine ⟨u, ⟨hl'_ne, fun i hi => ?_⟩, hl'_len, ?_, ?_, hur,
    hgl_r ▸ List.getElem_mem (by omega)⟩
  · simp only [List.getElem_dropLast]; exact hp.2 i (by omega)
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
    simpa using hh
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [hl'_len, u, show l.length - 1 - 1 = l.length - 2 by omega]

private theorem mem_reachLocalStep_iter_iff {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (c : LocalChoice n) (S : Finset (Fin n)) :
    ∀ k r, r ∈ (reachLocalStep A c)^[k] S ↔
      ∃ l, LocalPath A c l ∧ l.length ≤ k + 1 ∧
        (∃ q ∈ S, l.head? = some q) ∧ l.getLast? = some r := by
  intro k
  induction k with
  | zero =>
    intro r
    simp only [Function.iterate_zero_apply]
    constructor
    · intro hr
      exact ⟨[r], localPath_singleton A c r, by simp, ⟨r, hr, rfl⟩, rfl⟩
    · rintro ⟨l, hp, hlen, ⟨q, hq, hh⟩, hl⟩
      cases l with
      | nil => exact absurd rfl hp.1
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
          subst hh; subst hl; exact hq
        | cons _ _ => simp at hlen
  | succ k ih =>
    intro r
    rw [Function.iterate_succ_apply']
    simp only [reachLocalStep, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro (hr | ⟨u, hu, hur⟩)
      · obtain ⟨l, hp, hlen, hq, hl⟩ := (ih r).mp hr
        exact ⟨l, hp, by omega, hq, hl⟩
      · obtain ⟨l, hp, hlen, hq, hl⟩ := (ih u).mp hu
        refine ⟨l ++ [r], ?_, by simp; omega, ?_, by simp⟩
        · have := localPath_append A c hp (localPath_cons A c hur (localPath_singleton A c r))
            hl rfl
          simpa using this
        · rcases hq with ⟨q, hqS, hh⟩
          exact ⟨q, hqS, by rw [List.head?_append_of_ne_nil _ hp.1]; exact hh⟩
    · rintro ⟨l, hp, hlen, ⟨q, hqS, hh⟩, hl⟩
      by_cases h1 : l.length ≤ k + 1
      · left; exact (ih r).mpr ⟨l, hp, h1, ⟨q, hqS, hh⟩, hl⟩
      · right
        obtain ⟨u, hp', hl'_len, hh', hl', hur, _⟩ :=
          localPath_dropLast A c hp (by omega) hh hl
        exact ⟨u, (ih u).mpr ⟨l.dropLast, hp', by omega, ⟨q, hqS, hh'⟩, hl'⟩, hur⟩

theorem mem_reachLocal_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) (r : Fin n) :
    r ∈ reachLocal A c S ↔
      ∃ q ∈ S, Relation.ReflTransGen (fun u v => v ∈ localEdge A c u) q r := by
  rw [reachLocal, mem_reachLocalStep_iter_iff]
  constructor
  · rintro ⟨l, hp, _, ⟨q, hqS, hh⟩, hl⟩
    refine ⟨q, hqS, ?_⟩
    have hreach : ∀ i (hi : i < l.length),
        Relation.ReflTransGen (fun u v => v ∈ localEdge A c u) q (l[i]'hi) := by
      intro i
      induction i with
      | zero =>
        intro hi
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at hh
        rw [hh]
      | succ i ihi =>
        intro hi
        exact (ihi (by omega)).tail (hp.2 i hi)
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hp.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hl
    rw [← hl]; exact hreach (l.length - 1) (by omega)
  · rintro ⟨q, hqS, hrt⟩
    obtain ⟨l, hp, hh, hl⟩ := localPath_of_reflTransGen A c hrt
    obtain ⟨l', hp', _, hlen', hh', hl', _⟩ :=
      localPath_simple A c (fun _ => True) l.length l q r le_rfl hp hh hl (fun _ _ => trivial)
    exact ⟨l', hp', by omega, ⟨q, hqS, hh'⟩, hl'⟩

theorem subset_reachLocal {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) : S ⊆ reachLocal A c S := fun q hq =>
  (mem_reachLocal_iff A c S q).mpr ⟨q, hq, .refl⟩

theorem reachLocal_closed {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) {q r : Fin n}
    (hq : q ∈ reachLocal A c S) (hr : r ∈ localEdge A c q) : r ∈ reachLocal A c S := by
  obtain ⟨q₀, hq₀, hrt⟩ := (mem_reachLocal_iff A c S q).mp hq
  exact (mem_reachLocal_iff A c S r).mpr ⟨q₀, hq₀, hrt.tail hr⟩

/-! ### Part 2: Bounded-Priority Local Reachability and Exact Max-Priority Paths -/

/-- Boolean reachability in `≤ k` `localEdge` steps keeping all visited `prioA ≤ bound`. -/
@[expose] def canReachLeAux {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (bound : ℕ) : ℕ → Fin n → Fin n → Bool
  | 0, q, r => decide (q = r ∧ prioA A q ≤ bound)
  | k + 1, q, r =>
      canReachLeAux A c bound k q r ||
      (List.finRange n).any fun u =>
        canReachLeAux A c bound k q u && decide (r ∈ localEdge A c u ∧ prioA A r ≤ bound)

/-- Exact reachability via `localEdge A c` keeping all visited `prioA ≤ bound`. -/
@[expose] def canReachLe {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (bound : ℕ) (q r : Fin n) : Bool :=
  canReachLeAux A c bound n q r

/-- Boolean reachability in `1 ≤ len ≤ k` `localEdge` steps keeping all visited `prioA ≤ bound`. -/
@[expose] def canReachPosLeAux {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (bound : ℕ) : ℕ → Fin n → Fin n → Bool
  | 0, _, _ => false
  | k + 1, q, r =>
      decide (r ∈ localEdge A c q ∧ prioA A q ≤ bound ∧ prioA A r ≤ bound) ||
      (List.finRange n).any fun u =>
        canReachPosLeAux A c bound k q u && decide (r ∈ localEdge A c u ∧ prioA A r ≤ bound)

/-- Exact non-empty (`≥ 1` edge) reachability keeping all visited `prioA ≤ bound`. -/
@[expose] def canReachPosLe {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (bound : ℕ) (q r : Fin n) : Bool :=
  canReachPosLeAux A c bound n q r

/-- Exact existence of a `localEdge A c`-path from `q` to `r` whose maximum `prioA` equals `p`. -/
@[expose] def canReachEq {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (p : ℕ) (q r : Fin n) : Bool :=
  (List.finRange n).any fun y =>
    decide (prioA A y = p) && canReachLe A c p q y && canReachLe A c p y r

theorem canReachEq_eq_any {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (p : ℕ) (q r : Fin n) :
    canReachEq A c p q r =
      (List.finRange n).any fun y =>
        decide (prioA A y = p) && canReachLe A c p q y && canReachLe A c p y r := rfl

private theorem canReachLeAux_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (bound : ℕ) :
    ∀ k q r, canReachLeAux A c bound k q r = true ↔
      ∃ l, LocalPath A c l ∧ l.length ≤ k + 1 ∧
        l.head? = some q ∧ l.getLast? = some r ∧ ∀ u ∈ l, prioA A u ≤ bound := by
  intro k
  induction k with
  | zero =>
    intro q r
    simp only [canReachLeAux, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hle⟩
      exact ⟨[q], localPath_singleton A c q, by simp, rfl, rfl, by simpa using hle⟩
    · rintro ⟨l, hp, hlen, hh, hl, hb⟩
      cases l with
      | nil => exact absurd rfl hp.1
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
          subst hh; subst hl
          exact ⟨rfl, hb x (by simp)⟩
        | cons _ _ => simp at hlen
  | succ k ih =>
    intro q r
    simp only [canReachLeAux, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨u, hu, hur, hrb⟩)
      · obtain ⟨l, hp, hlen, hh, hl, hb⟩ := (ih q r).mp h
        exact ⟨l, hp, by omega, hh, hl, hb⟩
      · obtain ⟨l, hp, hlen, hh, hl, hb⟩ := (ih q u).mp hu
        refine ⟨l ++ [r], ?_, by simp; omega, ?_, by simp, ?_⟩
        · have := localPath_append A c hp (localPath_cons A c hur (localPath_singleton A c r))
            hl rfl
          simpa using this
        · rw [List.head?_append_of_ne_nil _ hp.1]; exact hh
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hb x hx
          · exact hrb
    · rintro ⟨l, hp, hlen, hh, hl, hb⟩
      by_cases h1 : l.length ≤ k + 1
      · left; exact (ih q r).mpr ⟨l, hp, h1, hh, hl, hb⟩
      · right
        obtain ⟨u, hp', hl'_len, hh', hl', hur, hrmem⟩ :=
          localPath_dropLast A c hp (by omega) hh hl
        exact ⟨u, (ih q u).mpr ⟨l.dropLast, hp', by omega, hh', hl',
          fun x hx => hb x (List.mem_of_mem_dropLast hx)⟩, hur, hb r hrmem⟩

theorem canReachLe_iff_exists_localPath {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (c : LocalChoice n) (bound : ℕ) (q r : Fin n) :
    canReachLe A c bound q r = true ↔
      ∃ l, LocalPath A c l ∧ l.head? = some q ∧ l.getLast? = some r ∧
        ∀ u ∈ l, prioA A u ≤ bound := by
  rw [canReachLe, canReachLeAux_iff]
  constructor
  · rintro ⟨l, hp, _, hh, hl, hb⟩; exact ⟨l, hp, hh, hl, hb⟩
  · rintro ⟨l, hp, hh, hl, hb⟩
    obtain ⟨l', hp', _, hlen', hh', hl', hb'⟩ :=
      localPath_simple A c (fun u => prioA A u ≤ bound) l.length l q r le_rfl hp hh hl hb
    exact ⟨l', hp', by omega, hh', hl', hb'⟩

private theorem canReachPosLeAux_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (bound : ℕ) :
    ∀ k q r, canReachPosLeAux A c bound k q r = true ↔
      ∃ l, LocalPath A c l ∧ 2 ≤ l.length ∧ l.length ≤ k + 1 ∧
        l.head? = some q ∧ l.getLast? = some r ∧ ∀ u ∈ l, prioA A u ≤ bound := by
  intro k
  induction k with
  | zero =>
    intro q r
    simp only [canReachPosLeAux, Bool.false_eq_true, false_iff, not_exists]
    intro l ⟨_, h2, hle, _, _, _⟩; omega
  | succ k ih =>
    intro q r
    simp only [canReachPosLeAux, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro (⟨hqr, hqb, hrb⟩ | ⟨u, hu, hur, hrb⟩)
      · refine ⟨[q, r], localPath_cons A c hqr (localPath_singleton A c r), by simp, by simp,
          rfl, rfl, fun x hx => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      · obtain ⟨l, hp, h2, hlen, hh, hl, hb⟩ := (ih q u).mp hu
        refine ⟨l ++ [r], ?_, by simp; omega, by simp; omega, ?_, by simp, ?_⟩
        · have := localPath_append A c hp (localPath_cons A c hur (localPath_singleton A c r))
            hl rfl
          simpa using this
        · rw [List.head?_append_of_ne_nil _ hp.1]; exact hh
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hb x hx
          · exact hrb
    · rintro ⟨l, hp, h2, hlen, hh, hl, hb⟩
      by_cases hlen2 : l.length = 2
      · left
        have h0 : l[0]'(by omega) = q := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hh
          exact hh
        have h1 : l[1]'(by omega) = r := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
            Option.some.injEq] at hl
          simpa [hlen2] using hl
        refine ⟨by simpa [h0, h1] using hp.2 0 (by omega),
          hb q (h0 ▸ List.getElem_mem (by omega)),
          hb r (h1 ▸ List.getElem_mem (by omega))⟩
      · right
        obtain ⟨u, hp', hl'_len, hh', hl', hur, hrmem⟩ :=
          localPath_dropLast A c hp (by omega) hh hl
        exact ⟨u, (ih q u).mpr ⟨l.dropLast, hp', by omega, by omega, hh', hl',
          fun x hx => hb x (List.mem_of_mem_dropLast hx)⟩, hur, hb r hrmem⟩

theorem canReachPosLe_iff_exists_localPath {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (c : LocalChoice n) (bound : ℕ) (q r : Fin n) :
    canReachPosLe A c bound q r = true ↔
      ∃ l, LocalPath A c l ∧ 2 ≤ l.length ∧ l.head? = some q ∧ l.getLast? = some r ∧
        ∀ u ∈ l, prioA A u ≤ bound := by
  rw [canReachPosLe, canReachPosLeAux_iff]
  constructor
  · rintro ⟨l, hp, h2, _, hh, hl, hb⟩; exact ⟨l, hp, h2, hh, hl, hb⟩
  · rintro ⟨l, hp, h2, hh, hl, hb⟩
    -- Take first edge `q → q₁` and simplify the suffix `q₁ →* r` to length `≤ n`!
    cases l with
    | nil => exact absurd rfl hp.1
    | cons x tl =>
      cases tl with
      | nil => simp at h2
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have hxy : y ∈ localEdge A c x := by simpa using hp.2 0 (by simp)
        have hp_tl : LocalPath A c (y :: ys) :=
          ⟨List.cons_ne_nil _ _, fun i hi => by
            have := hp.2 (i + 1) (by simpa using hi)
            simpa [List.getElem_cons_succ] using this⟩
        have hl_tl : (y :: ys).getLast? = some r := by
          simpa [List.getLast?_cons_cons] using hl
        obtain ⟨l', hp', _, hlen', hh', hl', hb'⟩ :=
          localPath_simple A c (fun u => prioA A u ≤ bound) (y :: ys).length (y :: ys) y r le_rfl
            hp_tl rfl hl_tl (fun u hu => hb u (List.mem_cons_of_mem _ hu))
        cases l' with
        | nil => exact absurd rfl hp'.1
        | cons y' ys' =>
          simp only [List.head?_cons, Option.some.injEq] at hh'; subst hh'
          refine ⟨x :: y' :: ys', localPath_cons A c hxy hp', by simp,
            by simp at hlen' ⊢; omega,
            rfl, by simpa [List.getLast?_cons_cons] using hl', fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact hb z (by simp)
          · exact hb' z hmem

theorem canReachEq_iff_exists_localPath {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (c : LocalChoice n) (p : ℕ) (q r : Fin n) :
    canReachEq A c p q r = true ↔
      ∃ l, LocalPath A c l ∧ l.head? = some q ∧ l.getLast? = some r ∧
        (∀ u ∈ l, prioA A u ≤ p) ∧ (∃ u ∈ l, prioA A u = p) := by
  simp only [canReachEq, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, canReachLe_iff_exists_localPath]
  constructor
  · rintro ⟨y, ⟨hy_eq, ⟨l₁, hp₁, hh₁, hl₁, hb₁⟩⟩, ⟨l₂, hp₂, hh₂, hl₂, hb₂⟩⟩
    refine ⟨l₁ ++ l₂.tail, localPath_append A c hp₁ hp₂ hl₁ hh₂, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hp₁.1]; exact hh₁
    · cases l₂ with
      | nil => exact absurd rfl hp₂.1
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hh₂; subst hh₂
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl₂; subst hl₂
          simpa using hl₁
        | cons z zs =>
          simp only [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simpa [List.getLast?_cons_cons] using hl₂
    · intro u hu
      simp only [List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hb₁ u h1
      · exact hb₂ u (List.mem_of_mem_tail h2)
    · refine ⟨y, List.mem_append_left _ ?_, hy_eq⟩
      exact List.mem_of_getLast? hl₁
  · rintro ⟨l, hp, hh, hl, hb, ⟨y, hy_mem, hy_eq⟩⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hy_mem
    let l₁ := l.take (idx + 1)
    let l₂ := l.drop idx
    have hl1_ne : l₁ ≠ [] := by simp [l₁, hp.1]
    have hl2_ne : l₂ ≠ [] := by simp [l₂]; omega
    refine ⟨y, ⟨hy_eq, ⟨l₁, ?_, ?_, ?_, ?_⟩⟩, ⟨l₂, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨hl1_ne, fun i hi => ?_⟩
      simp only [l₁, List.getElem_take]
      have hlen1 : l₁.length = idx + 1 := by simp [l₁]; omega
      exact hp.2 i (by omega)
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hl1_ne)]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hp.1)] at hh
      simpa [l₁] using hh
    · have hlen1 : l₁.length = idx + 1 := by simp [l₁]; omega
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp [l₁, hlen1, hidx_eq]
    · intro u hu; exact hb u (List.mem_of_mem_take hu)
    · refine ⟨hl2_ne, fun i hi => ?_⟩
      simp only [l₂, List.getElem_drop]
      have hlen2 : l₂.length = l.length - idx := by simp [l₂]
      simpa [Nat.add_assoc] using hp.2 (idx + i) (by omega)
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hl2_ne)]
      simp [l₂, hidx_eq]
    · have hlen2 : l₂.length = l.length - idx := by simp [l₂]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
      simp only [l₂, List.getElem_drop, hlen2]
      simpa [show idx + (l.length - idx - 1) = l.length - 1 by omega] using hl
    · intro u hu; exact hb u (List.mem_of_mem_drop hu)

/-! ### Part 3: Local Validity, Bad-Branch NBA, and the Finite Non-Emptiness Game -/

/-- A local choice `c` is valid for active set `S` iff:
(1) `c.1` is proposition-consistent across states testing the same proposition,
(2) no state in `reachLocal A c S` is a Player-0 dead-end (`.false` or falsified literal), and
(3) no odd-priority state in `reachLocal A c S` lies on a local cycle of maximum priority equal to
its own priority. -/
@[expose] def isValidLocal {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (S : Finset (Fin n)) (c : LocalChoice n) : Bool :=
  (List.finRange n).all (fun q₁ => (List.finRange n).all fun q₂ =>
    match propOf A q₁, propOf A q₂ with
    | some p₁, some p₂ => if p₁ = p₂ then c.1 q₁ == c.1 q₂ else true
    | _, _ => true) &&
  (List.finRange n).all (fun q =>
    if q ∈ reachLocal A c S then
      (match A.trans q with
       | .false => false
       | .prop _ => c.1 q
       | .negProp _ => !c.1 q
       | _ => true) &&
      (if prioA A q % 2 == 1 then !(canReachPosLe A c (prioA A q) q q) else true)
    else true)

theorem isValidLocal_iff {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (S : Finset (Fin n)) (c : LocalChoice n) :
    isValidLocal A S c = true ↔
      (∀ q₁ q₂ : Fin n, ∀ p : P, propOf A q₁ = some p → propOf A q₂ = some p → c.1 q₁ = c.1 q₂) ∧
      (∀ q ∈ reachLocal A c S,
        (match A.trans q with
         | .false => False
         | .prop _ => c.1 q = true
         | .negProp _ => c.1 q = false
         | _ => True) ∧
        (Odd (prioA A q) → canReachPosLe A c (prioA A q) q q = false)) := by
  simp only [isValidLocal, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hprop, hreach⟩
    refine ⟨fun q₁ q₂ p h1 h2 => ?_, fun q hq => ?_⟩
    · have h := hprop q₁ q₂
      rw [h1, h2] at h
      simpa using h
    · have h := hreach q
      simp only [hq, ↓reduceIte, Bool.and_eq_true] at h
      refine ⟨?_, fun hodd => ?_⟩
      · cases ht : A.trans q <;> simp only [ht] at h ⊢
        · exact Bool.false_ne_true h.1
        · exact h.1
        · cases hb : c.1 q <;> simp_all
      · have hmod : prioA A q % 2 = 1 := Nat.odd_iff.mp hodd
        have h2 := h.2
        simpa [hmod] using h2
  · rintro ⟨hprop, hreach⟩
    refine ⟨fun q₁ q₂ => ?_, fun q => ?_⟩
    · cases h1 : propOf A q₁ with
      | none => rfl
      | some p₁ =>
        cases h2 : propOf A q₂ with
        | none => rfl
        | some p₂ =>
          dsimp only
          split_ifs with heq
          · subst heq; simp [hprop q₁ q₂ p₁ h1 h2]
          · rfl
    · by_cases hq : q ∈ reachLocal A c S
      · simp only [hq, ↓reduceIte, Bool.and_eq_true]
        obtain ⟨hlit, hcyc⟩ := hreach q hq
        refine ⟨?_, ?_⟩
        · cases ht : A.trans q <;> simp only [ht] at hlit ⊢
          · exact hlit
          · cases hb : c.1 q <;> simp_all
        · split_ifs with hmod
          · simp only [beq_iff_eq] at hmod
            simp [hcyc (Nat.odd_iff.mpr hmod)]
          · rfl
      · simp [hq]

/-- Boolean check that `A.trans q = .diamond q'`, avoiding `[DecidableEq P]`. -/
@[expose] def isDiamondTo {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (q q' : Fin n) : Bool :=
  match A.trans q with
  | .diamond r => r == q'
  | _ => false

theorem isDiamondTo_eq_match {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (q q' : Fin n) :
    isDiamondTo A q q' = match A.trans q with | .diamond r => r == q' | _ => false := rfl

theorem isDiamondTo_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (q q' : Fin n) : isDiamondTo A q q' = true ↔ A.trans q = .diamond q' := by
  unfold isDiamondTo; cases A.trans q <;> simp

/-- Boolean check that `A.trans q = .box q'`, avoiding `[DecidableEq P]`. -/
@[expose] def isBoxTo {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (q q' : Fin n) : Bool :=
  match A.trans q with
  | .box r => r == q'
  | _ => false

theorem isBoxTo_eq_match {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (q q' : Fin n) :
    isBoxTo A q q' = match A.trans q with | .box r => r == q' | _ => false := rfl

theorem isBoxTo_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (q q' : Fin n) : isBoxTo A q q' = true ↔ A.trans q = .box q' := by
  unfold isBoxTo; cases A.trans q <;> simp

/-- Next active automaton state set at the child world witnessing diamond `d`. -/
@[expose] def nextActive {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) (d : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun q' =>
    isDiamondTo A d q' || (List.finRange n).any fun b =>
      decide (b ∈ reachLocal A c S) && isBoxTo A b q'

theorem mem_nextActive_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (c : LocalChoice n) (S : Finset (Fin n)) (d q' : Fin n) :
    q' ∈ nextActive A c S d ↔
      A.trans d = .diamond q' ∨ ∃ b ∈ reachLocal A c S, A.trans b = .box q' := by
  simp [nextActive, isDiamondTo_iff, isBoxTo_iff]

/-- Number of states of `badBranchNBA A` for an `n`-state ATA. -/
@[expose] def badBranchStates (n : ℕ) : ℕ := n * (2 * n + 1)

theorem badBranchStates_eq (n : ℕ) : badBranchStates n = n * (2 * n + 1) := rfl

/-- Encode `(q, mode)` into `Fin (badBranchStates n)`. -/
@[expose] def encodeBadState {n : ℕ} (q : Fin n) (mode : Fin (2 * n + 1)) :
    Fin (badBranchStates n) :=
  ⟨q.1 * (2 * n + 1) + mode.1, by
    have hq := q.2; have hm := mode.2
    unfold badBranchStates
    have h1 : (q.1 + 1) * (2 * n + 1) ≤ n * (2 * n + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem encodeBadState_val {n : ℕ} (q : Fin n) (mode : Fin (2 * n + 1)) :
    (encodeBadState q mode).1 = q.1 * (2 * n + 1) + mode.1 := rfl

/-- Recover the ATA state component `q : Fin n` from an encoded bad-branch state. -/
@[expose] def badStateQ {n : ℕ} (s : Fin (badBranchStates n)) : Fin n :=
  ⟨s.1 / (2 * n + 1), by
    have hs := s.2; unfold badBranchStates at hs
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hs⟩

theorem badStateQ_val {n : ℕ} (s : Fin (badBranchStates n)) :
    (badStateQ s).1 = s.1 / (2 * n + 1) := rfl

/-- Recover the mode component `mode : Fin (2 * n + 1)` from an encoded bad-branch state. -/
@[expose] def badStateMode {n : ℕ} (s : Fin (badBranchStates n)) : Fin (2 * n + 1) :=
  ⟨s.1 % (2 * n + 1), Nat.mod_lt _ (by omega)⟩

theorem badStateMode_val {n : ℕ} (s : Fin (badBranchStates n)) :
    (badStateMode s).1 = s.1 % (2 * n + 1) := rfl

@[simp]
theorem badStateQ_encodeBadState {n : ℕ} (q : Fin n) (mode : Fin (2 * n + 1)) :
    badStateQ (encodeBadState q mode) = q := by
  apply Fin.ext
  simp only [badStateQ, encodeBadState]
  rw [Nat.mul_comm q.1 (2 * n + 1), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt mode.2, Nat.add_zero]

@[simp]
theorem badStateMode_encodeBadState {n : ℕ} (q : Fin n) (mode : Fin (2 * n + 1)) :
    badStateMode (encodeBadState q mode) = mode := by
  apply Fin.ext
  simp only [badStateMode, encodeBadState]
  rw [Nat.mul_comm q.1 (2 * n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt mode.2]

@[simp]
theorem encodeBadState_badState {n : ℕ} (s : Fin (badBranchStates n)) :
    encodeBadState (badStateQ s) (badStateMode s) = s := by
  apply Fin.ext
  simp only [encodeBadState, badStateQ, badStateMode]
  have := Nat.div_add_mod s.1 (2 * n + 1)
  rw [Nat.mul_comm] at this; exact this

/-- Single-step modal transition relation inside `badBranchNBA A`. -/
@[expose] def badBranchStep {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (s : Fin (badBranchStates n)) (a : LocalChoice n × Fin n)
    (s' : Fin (badBranchStates n)) : Bool :=
  let q := badStateQ s
  let mode := (badStateMode s).1
  let q' := badStateQ s'
  let mode' := (badStateMode s').1
  let c := a.1
  let d := a.2
  (List.finRange n).any fun x =>
    ((x == d && isDiamondTo A d q') || isBoxTo A x q') &&
    (List.range (2 * n)).any fun p =>
      canReachEq A c p q x &&
      if mode == 0 then
        decide (mode' = 0 ∨ (0 < mode' ∧ mode' % 2 = 1))
      else
        let k := (mode - 1) / 2
        decide (p ≤ 2 * k + 1 ∧ mode' = if p = 2 * k + 1 then 2 * k + 2 else 2 * k + 1)

theorem badBranchStep_eq {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (s : Fin (badBranchStates n)) (a : LocalChoice n × Fin n)
    (s' : Fin (badBranchStates n)) :
    badBranchStep A s a s' =
      (List.finRange n).any fun x =>
        ((x == a.2 && isDiamondTo A a.2 (badStateQ s')) || isBoxTo A x (badStateQ s')) &&
        (List.range (2 * n)).any fun p =>
          canReachEq A a.1 p (badStateQ s) x &&
          if (badStateMode s).1 == 0 then
            decide ((badStateMode s').1 = 0 ∨
              (0 < (badStateMode s').1 ∧ (badStateMode s').1 % 2 = 1))
          else
            let k := ((badStateMode s).1 - 1) / 2
            decide (p ≤ 2 * k + 1 ∧
              (badStateMode s').1 = if p = 2 * k + 1 then 2 * k + 2 else 2 * k + 1) := rfl

/-- Nondeterministic Büchi automaton recognizing infinite modal branches `(c_t, d_t)` that admit
a bad (odd max infinitely-occurring priority) automaton trace from `A.init`. -/
@[expose, simps] def badBranchNBA {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) :
    NBA (badBranchStates n) (LocalChoice n × Fin n) where
  init := {encodeBadState A.init ⟨0, by omega⟩}
  trans s a := (Finset.univ : Finset (Fin (badBranchStates n))).filter fun s' =>
    badBranchStep A s a s' = true
  acc := (Finset.univ : Finset (Fin (badBranchStates n))).filter fun s =>
    0 < (badStateMode s).1 ∧ (badStateMode s).1 % 2 = 0

theorem mem_badBranchNBA_trans_iff {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (s s' : Fin (badBranchStates n)) (c : LocalChoice n) (d : Fin n) :
    s' ∈ (badBranchNBA A).trans s (c, d) ↔
      ∃ x : Fin n, ((x = d ∧ A.trans d = .diamond (badStateQ s')) ∨ A.trans x = .box (badStateQ s'))
        ∧ ∃ p < 2 * n, canReachEq A c p (badStateQ s) x = true ∧
          (if (badStateMode s).1 = 0 then
            (badStateMode s').1 = 0 ∨ (0 < (badStateMode s').1 ∧ (badStateMode s').1 % 2 = 1)
          else
            let k := ((badStateMode s).1 - 1) / 2
            p ≤ 2 * k + 1 ∧
              (badStateMode s').1 = if p = 2 * k + 1 then 2 * k + 2 else 2 * k + 1) := by
  change s' ∈ (Finset.univ : Finset (Fin (badBranchStates n))).filter
      (fun s' => badBranchStep A s (c, d) s' = true) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, badBranchStep,
    List.any_eq_true, List.mem_finRange, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, isDiamondTo_iff, isBoxTo_iff]
  constructor
  · rintro ⟨x, hx, p, hp, hreach, hmode⟩
    refine ⟨x, hx, p, hp, hreach, ?_⟩
    by_cases h0 : (badStateMode s).1 = 0
    · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hmode ⊢
      exact hmode
    · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hmode ⊢
      exact hmode
  · rintro ⟨x, hx, p, hp, hreach, hmode⟩
    refine ⟨x, hx, p, hp, hreach, ?_⟩
    by_cases h0 : (badStateMode s).1 = 0
    · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hmode ⊢
      exact hmode
    · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hmode ⊢
      exact hmode

/-- Vertices of the finite non-emptiness parity game for an `n`-state ATA. -/
inductive EmptinessVert (n : ℕ) where
  /-- Player 0 position: Piterman tree `T`, active state set `S`, and complemented max-parity
  priority `prio`. -/
  | p0 (T : PTree (badBranchStates n)) (S : Finset (Fin n))
       (prio : Fin (2 * badBranchStates n + 3)) : EmptinessVert n
  /-- Player 1 position: Piterman tree `T`, active state set `S`, and Player 0's local choice `c`.
  -/
  | p1 (T : PTree (badBranchStates n)) (S : Finset (Fin n))
       (c : LocalChoice n) : EmptinessVert n

/-- Equivalence exhibiting `EmptinessVert n` as a finite sum of finite products. -/
def emptinessVertEquiv (n : ℕ) :
    EmptinessVert n ≃
      (PTree (badBranchStates n) × Finset (Fin n) × Fin (2 * badBranchStates n + 3)) ⊕
      (PTree (badBranchStates n) × Finset (Fin n) × LocalChoice n) where
  toFun
    | .p0 T S prio => Sum.inl (T, S, prio)
    | .p1 T S c => Sum.inr (T, S, c)
  invFun
    | Sum.inl (T, S, prio) => .p0 T S prio
    | Sum.inr (T, S, c) => .p1 T S c
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

noncomputable instance instFintypeEmptinessVert (n : ℕ) : Fintype (EmptinessVert n) :=
  Fintype.ofEquiv _ (emptinessVertEquiv n).symm

/-- Explicit exponential cardinality bound on the finite non-emptiness game arena. -/
theorem emptinessVert_card_le (n : ℕ) :
    let m := badBranchStates n
    Fintype.card (EmptinessVert n) ≤ (m + 1) ^ (2 * m) * 2 ^ n * (2 * m + 3 + 2 ^ (2 * n)) := by
  intro m
  have heq := Fintype.card_congr (emptinessVertEquiv n)
  rw [heq]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  have hT := PTree.ptree_card_le m
  have h2n : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  rw [h2n]
  calc Fintype.card (PTree m) * (2 ^ n * (2 * m + 3)) +
        Fintype.card (PTree m) * (2 ^ n * 2 ^ (2 * n))
      = Fintype.card (PTree m) * 2 ^ n * (2 * m + 3 + 2 ^ (2 * n)) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
    _ ≤ (m + 1) ^ (2 * m) * 2 ^ n * (2 * m + 3 + 2 ^ (2 * n)) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT)

/-- Successor Player-0 vertex after Player 1 selects diamond `d` at `.p1 T S c`. -/
@[expose] def emptinessStepP0 {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (T : PTree (badBranchStates n)) (S : Finset (Fin n)) (c : LocalChoice n) (d : Fin n) :
    EmptinessVert n :=
  .p0 (pitermanNext (badBranchNBA A) T (c, d))
    (nextActive A c S d)
    ⟨2 * badBranchStates n + 3 - pitermanMinPrio (badBranchNBA A) T (c, d), by
      have h := pitermanMinPrio_bounds (badBranchNBA A) T (c, d); omega⟩

theorem emptinessStepP0_eq {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n))
    (T : PTree (badBranchStates n)) (S : Finset (Fin n)) (c : LocalChoice n) (d : Fin n) :
    emptinessStepP0 A T S c d =
      .p0 (pitermanNext (badBranchNBA A) T (c, d)) (nextActive A c S d)
        ⟨2 * badBranchStates n + 3 - pitermanMinPrio (badBranchNBA A) T (c, d), by
          have h := pitermanMinPrio_bounds (badBranchNBA A) T (c, d); omega⟩ := rfl

/-- Initial vertex of the finite non-emptiness parity game for `A`. -/
@[expose] def emptinessInit {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) :
    EmptinessVert n :=
  .p0 (PTree.ofInit (badBranchNBA A).init) {A.init} ⟨0, by omega⟩

theorem emptinessInit_eq {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) :
    emptinessInit A = .p0 (PTree.ofInit (badBranchNBA A).init) {A.init} ⟨0, by omega⟩ := rfl

/-- Finite non-emptiness parity game `G_∅(A)` (`main.tex:695-698`) for an `n`-state alternating
tree automaton `A`. -/
@[expose, simps] def emptinessGame {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) : ParityGame (EmptinessVert n) where
  arena :=
    { owner := fun
        | .p0 _ _ _ => .zero
        | .p1 _ _ _ => .one
      edge := fun u v =>
        match u, v with
        | .p0 T S _, .p1 T' S' c => T' = T ∧ S' = S ∧ isValidLocal A S c = true
        | .p1 T S c, v' =>
            ∃ d ∈ reachLocal A c S, isDiamond A d = true ∧ v' = emptinessStepP0 A T S c d
        | _, _ => False }
  priority := fun
    | .p0 _ _ prio => prio.1
    | .p1 _ _ _ => 0

@[simp] theorem emptinessGame_owner_p0 {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (T : PTree (badBranchStates n)) (S : Finset (Fin n))
    (prio : Fin (2 * badBranchStates n + 3)) :
    (emptinessGame A).arena.owner (.p0 T S prio) = .zero := rfl

@[simp] theorem emptinessGame_owner_p1 {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (T : PTree (badBranchStates n)) (S : Finset (Fin n))
    (c : LocalChoice n) :
    (emptinessGame A).arena.owner (.p1 T S c) = .one := rfl

@[simp] theorem emptinessGame_priority_p0 {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (T : PTree (badBranchStates n)) (S : Finset (Fin n))
    (prio : Fin (2 * badBranchStates n + 3)) :
    (emptinessGame A).priority (.p0 T S prio) = prio.1 := rfl

@[simp] theorem emptinessGame_priority_p1 {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (T : PTree (badBranchStates n)) (S : Finset (Fin n))
    (c : LocalChoice n) :
    (emptinessGame A).priority (.p1 T S c) = 0 := rfl

theorem emptinessGame_edge_p0_p0 {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (T T' : PTree (badBranchStates n))
    (S S' : Finset (Fin n)) (p p' : Fin (2 * badBranchStates n + 3)) :
    ¬ (emptinessGame A).arena.edge (.p0 T S p) (.p0 T' S' p') := id

theorem emptinessGame_edge_p0_p1 {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (T T' : PTree (badBranchStates n))
    (S S' : Finset (Fin n)) (p : Fin (2 * badBranchStates n + 3)) (c : LocalChoice n) :
    (emptinessGame A).arena.edge (.p0 T S p) (.p1 T' S' c) ↔
      T' = T ∧ S' = S ∧ isValidLocal A S c = true := Iff.rfl

theorem emptinessGame_edge_p1 {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (T : PTree (badBranchStates n))
    (S : Finset (Fin n)) (c : LocalChoice n) (v' : EmptinessVert n) :
    (emptinessGame A).arena.edge (.p1 T S c) v' ↔
      ∃ d ∈ reachLocal A c S, isDiamond A d = true ∧ v' = emptinessStepP0 A T S c d := Iff.rfl

theorem emptinessGame_priority_le {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (v : EmptinessVert n) :
    (emptinessGame A).priority v ≤ 2 * badBranchStates n + 2 := by
  cases v with
  | p0 _ _ prio => simp [emptinessGame]; omega
  | p1 _ _ _ => simp [emptinessGame]

end Papers.arxiv_1602_00912
