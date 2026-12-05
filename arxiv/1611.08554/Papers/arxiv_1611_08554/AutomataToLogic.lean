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

public import Papers.arxiv_1611_08554.Enables
public import Papers.arxiv_1611_08554.Logic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Dedup

/-!
# Capturing Asynchronous Runs Using Least Fixpoints (Proposition 5)

Formalizes the second half of Section 5 (`sec:automata-to-logic`) and Proposition 5
(`prp:automata-to-logic`: `QLA ⊆ Σ₁`) of Fabian Reiter, *Asynchronous Distributed Automata: A
Characterization of the Modal Mu-Fragment* (`arXiv:1611.08554`, ICALP 2017).

## Main definitions

- `allTracesList`, `enablesList`: computable enumeration of all traces of a quasi-acyclic
  automaton and finite fixed-point computation of the enabling relation `⊢` in at most
  `|Π| · 2^{|Π|}` iterations.
- `automatonToFormulaOfList`, `automatonToFormulaFin`, `automatonToFormula`: effective
  translation of a quasi-acyclic distributed automaton into a `MuFormula k` implementing
  equations (a), (b), and (c) of Proposition 5.

## Main results

- `automata_to_logic_of_list` and `automata_to_logic` (Proposition 5, `prp:automata-to-logic`):
  every quasi-acyclic lossless-asynchronous automaton is effectively equivalent on finite digraphs
  to its constructed backward `μ`-fragment formula.
- `qla_subset_sigmaOne`: set-level inclusion `QLA k ⊆ SigmaOne k`.
-/

public section

namespace Papers.arxiv_1611_08554

universe u v

/-! ### Computable Trace and `Enables` Enumeration -/

/-- Computable `pushlast` using `[DecidableEq Q]`. -/
private def pushlastDec {Q : Type u} [DecidableEq Q] (s : NonemptySeq Q) (q : Q) : NonemptySeq Q :=
  if s.last = q then s else ⟨s.head, s.tail ++ [q]⟩

private theorem pushlastDec_eq {Q : Type u} [DecidableEq Q] (s : NonemptySeq Q) (q : Q) :
    pushlastDec s q = s.pushlast q := by
  by_cases h : s.last = q
  · simp [pushlastDec, h, NonemptySeq.pushlast_eq_self h]
  · simp [pushlastDec, h, NonemptySeq.pushlast_of_ne h]

/-- Computable list of all subsets (`Finset α`) of elements from a list `l`. -/
private def powersetList {α : Type u} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | a :: l =>
    let ps := powersetList l
    ps ++ ps.map (insert a)

private theorem mem_powersetList_iff {α : Type u} [DecidableEq α] (l : List α) (S : Finset α) :
    S ∈ powersetList l ↔ ∀ x ∈ S, x ∈ l := by
  induction l generalizing S with
  | nil =>
    simp only [powersetList, List.mem_singleton, List.not_mem_nil, imp_false]
    exact ⟨fun h ↦ by subst h; simp, fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr h⟩
  | cons a l ih =>
    simp only [powersetList, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨T, hT, rfl⟩) x hx
      · exact Or.inr (h x hx)
      · rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact Or.inl rfl
        · exact Or.inr (hT x hxT)
    · intro h
      by_cases ha : a ∈ S
      · right
        refine ⟨S.erase a, ?_, Finset.insert_erase ha⟩
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
        exact (h x hxS).resolve_left hne
      · left
        intro x hx
        exact (h x hx).resolve_left (fun hxa ↦ ha (hxa ▸ hx))

/-- Computable list of all binary strings `Fin k → Bool`. -/
private def bitStringsList : (k : ℕ) → List (Fin k → Bool)
  | 0 => [fun i ↦ Fin.elim0 i]
  | k + 1 =>
    let prev := bitStringsList k
    prev.map (fun s ↦ Fin.cons false s) ++ prev.map (fun s ↦ Fin.cons true s)

private theorem mem_bitStringsList (k : ℕ) (s : Fin k → Bool) : s ∈ bitStringsList k := by
  induction k with
  | zero =>
    simp only [bitStringsList, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [bitStringsList, List.mem_append, List.mem_map]
    cases h0 : s 0 with
    | false =>
      left
      refine ⟨Fin.tail s, ih (Fin.tail s), ?_⟩
      funext i
      refine Fin.cases ?_ (fun j ↦ rfl) i
      exact h0.symm
    | true =>
      right
      refine ⟨Fin.tail s, ih (Fin.tail s), ?_⟩
      funext i
      refine Fin.cases ?_ (fun j ↦ rfl) i
      exact h0.symm

/-- Computable test for `A.StrictStep q₁ q₂` given an exhaustive state list `states`. -/
private def strictStepDec {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) (q₁ q₂ : Q) : Bool :=
  decide (q₁ ≠ q₂) && (powersetList states).any (fun N ↦ decide (A.trans q₁ N = q₂))

private theorem strictStepDec_eq_true_iff {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (q₁ q₂ : Q) :
    strictStepDec A states q₁ q₂ = true ↔ A.StrictStep q₁ q₂ := by
  rw [DistributedAutomaton.strictStep_iff]
  simp only [strictStepDec, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    mem_powersetList_iff]
  refine and_congr Iff.rfl ⟨fun ⟨N, _, hN⟩ ↦ ⟨N, hN⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun x _ ↦ hstates x, hN⟩⟩

/-- Computable list of traces of `A` of length at most `d + 1`. -/
private def tracesUpToList {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) : ℕ → List (NonemptySeq Q)
  | 0 => states.map NonemptySeq.singleton
  | d + 1 =>
    let prev : List (NonemptySeq Q) := tracesUpToList A states d
    (prev ++ prev.flatMap fun (s : NonemptySeq Q) ↦
      (states.filter fun q ↦ strictStepDec A states s.last q = true).map
        fun q ↦ (⟨s.head, s.tail ++ [q]⟩ : NonemptySeq Q)).dedup

private theorem mem_tracesUpToList_iff {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (d : ℕ) (s : NonemptySeq Q) :
    s ∈ tracesUpToList A states d ↔ A.IsTrace s ∧ s.length ≤ d + 1 := by
  induction d generalizing s with
  | zero =>
    simp only [tracesUpToList, List.mem_map]
    constructor
    · rintro ⟨q, _, rfl⟩
      exact ⟨A.isTrace_singleton q, by simp⟩
    · rintro ⟨_, hlen⟩
      have h1 : s.length = 1 := le_antisymm hlen s.length_pos
      exact ⟨s.last, hstates _, (NonemptySeq.eq_singleton_of_length_eq_one h1).symm⟩
  | succ d ih =>
    simp only [tracesUpToList, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, decide_eq_true_eq, ih, strictStepDec_eq_true_iff A hstates]
    constructor
    · rintro (⟨htr, hlen⟩ | ⟨s₀, ⟨htr₀, hlen₀⟩, q, ⟨_, hstep⟩, rfl⟩)
      · exact ⟨htr, Nat.le_succ_of_le hlen⟩
      · refine ⟨?_, ?_⟩
        · obtain ⟨hne, N, rfl⟩ := (DistributedAutomaton.strictStep_iff _ _ _).mp hstep
          have heq : (⟨s₀.head, s₀.tail ++ [A.trans s₀.last N]⟩ : NonemptySeq Q) =
              s₀.pushlast (A.trans s₀.last N) := (NonemptySeq.pushlast_of_ne hne).symm
          rw [heq]
          exact A.isTrace_pushlast_of_trans htr₀ N
        · have hlen_eq : (⟨s₀.head, s₀.tail ++ [q]⟩ : NonemptySeq Q).length = s₀.length + 1 := by
            rw [NonemptySeq.length_mk, List.length_append, List.length_singleton,
              ← NonemptySeq.length_mk s₀.head s₀.tail]
          omega
    · rintro ⟨htr, hlen⟩
      by_cases hle : s.length ≤ d + 1
      · exact Or.inl ⟨htr, hle⟩
      · right
        have hge2 : 2 ≤ s.length := by omega
        rcases s with ⟨a, l⟩
        have hlne : l ≠ [] := by
          intro hnil
          subst hnil
          rw [NonemptySeq.length_mk] at hge2
          simp at hge2
        let q := l.getLast hlne
        let l' := l.dropLast
        have hl_eq : l' ++ [q] = l := List.dropLast_append_getLast hlne
        let s₀ : NonemptySeq Q := ⟨a, l'⟩
        have hs_eq : (⟨s₀.head, s₀.tail ++ [q]⟩ : NonemptySeq Q) = ⟨a, l⟩ :=
          NonemptySeq.ext rfl hl_eq
        have hch : List.IsChain A.StrictStep (s₀.toList ++ [q]) := by
          have : s₀.toList ++ [q] = (⟨a, l⟩ : NonemptySeq Q).toList := by
            simp only [s₀, NonemptySeq.toList_mk, List.cons_append, hl_eq]
          rw [this]
          exact (DistributedAutomaton.isTrace_iff A _).mp htr
        have htr₀ : A.IsTrace s₀ :=
          (DistributedAutomaton.isTrace_iff A s₀).mpr (List.IsChain.left_of_append hch)
        have hstep : A.StrictStep s₀.last q := by
          have hrel := List.IsChain.rel_getLast_head_of_append hch s₀.toList_ne_nil
            (List.cons_ne_nil q [])
          rw [← NonemptySeq.last_eq_getLast] at hrel
          exact hrel
        have hlen₀ : s₀.length ≤ d + 1 := by
          have : (⟨a, l⟩ : NonemptySeq Q).length = s₀.length + 1 := by
            rw [← hs_eq, NonemptySeq.length_mk, List.length_append, List.length_singleton,
              ← NonemptySeq.length_mk s₀.head s₀.tail]
          omega
        exact ⟨s₀, ⟨htr₀, hlen₀⟩, q, ⟨hstates q, hstep⟩, hs_eq⟩

/-- Computable duplicate-free list of all traces of a quasi-acyclic automaton `A` given an
exhaustive state list `states`. -/
def allTracesList {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) : List (NonemptySeq Q) :=
  (tracesUpToList A states states.length).dedup

theorem allTracesList_nodup {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) :
    (allTracesList A states).Nodup :=
  List.nodup_dedup _

theorem mem_allTracesList_iff {k : ℕ} {Q : Type u} [Finite Q] [DecidableEq Q]
    {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states) (s : NonemptySeq Q) :
    s ∈ allTracesList A states ↔ A.IsTrace s := by
  let _ := Fintype.ofFinite Q
  simp only [allTracesList, List.mem_dedup, mem_tracesUpToList_iff A hstates]
  refine ⟨fun h ↦ h.1, fun htr ↦ ⟨htr, ?_⟩⟩
  have hle₁ : s.length ≤ Fintype.card Q := A.trace_length_le_card hqa htr
  have hle₂ : Fintype.card Q ≤ states.length := by
    calc Fintype.card Q = (Finset.univ : Finset Q).card := rfl
      _ ≤ states.toFinset.card := Finset.card_le_card (fun q _ ↦ List.mem_toFinset.mpr (hstates q))
      _ ≤ states.length := List.toFinset_card_le states
  omega

/-- Computable test for `A.Advances Φ Φ'` on subsets of `allTracesList A states`. -/
private def advancesDec {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) (Φ Φ' : Finset (NonemptySeq Q)) : Bool :=
  let tr := allTracesList A states
  decide (∀ π ∈ Φ, π ∈ tr) &&
  decide (∀ π' ∈ Φ', π' ∈ tr) &&
  decide (∀ π ∈ Φ, states.any fun p ↦ decide (pushlastDec π p ∈ Φ')) &&
  decide (∀ π' ∈ Φ', ∃ π ∈ Φ, π' = pushlastDec π π'.last)

private theorem advancesDec_eq_true_iff {k : ℕ} {Q : Type u} [Finite Q] [DecidableEq Q]
    {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states) (Φ Φ' : Finset (NonemptySeq Q)) :
    advancesDec A states Φ Φ' = true ↔ A.Advances Φ Φ' := by
  rw [DistributedAutomaton.advances_iff]
  simp only [advancesDec, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    mem_allTracesList_iff hqa hstates, pushlastDec_eq]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    exact ⟨h₁, h₂, fun π hπ ↦ by obtain ⟨p, _, hp⟩ := h₃ π hπ; exact ⟨p, hp⟩, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨⟨h₁, h₂⟩, fun π hπ ↦ by obtain ⟨p, hp⟩ := h₃ π hπ; exact ⟨p, hstates p, hp⟩⟩, h₄⟩

/-- Base pairs `(Φ, σ)` of `Enables A` (computable). -/
private def enablesBaseList {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) :
    List (Finset (NonemptySeq Q) × NonemptySeq Q) :=
  (states.flatMap fun q ↦
    (powersetList states).map fun N ↦
      (N.image NonemptySeq.singleton, pushlastDec (NonemptySeq.singleton q) (A.trans q N))).dedup

/-- One closure step of the inductive relation `Enables A` (computable). -/
private def enablesStepList {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q)
    (S : List (Finset (NonemptySeq Q) × NonemptySeq Q)) :
    List (Finset (NonemptySeq Q) × NonemptySeq Q) :=
  let trPow := powersetList (allTracesList A states)
  (S ++ S.flatMap fun p ↦
    (trPow.filter fun Φ' ↦ advancesDec A states p.1 Φ' = true).map fun Φ' ↦
      (Φ', pushlastDec p.2 (A.trans p.2.last (Φ'.image NonemptySeq.last)))).dedup

/-- `n`-fold iteration of `enablesStepList` starting from `enablesBaseList`. -/
private def enablesIterList {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) :
    ℕ → List (Finset (NonemptySeq Q) × NonemptySeq Q)
  | 0 => enablesBaseList A states
  | n + 1 => enablesStepList A states (enablesIterList A states n)

/-- Computable list of all pairs `(Φ, σ)` satisfying `A.Enables Φ σ` for a quasi-acyclic
automaton `A`, terminating in `|Π| · 2^{|Π|}` iterations (Section 5, Proposition 5). -/
def enablesList {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) :
    List (Finset (NonemptySeq Q) × NonemptySeq Q) :=
  let m := (allTracesList A states).length
  enablesIterList A states (m * 2 ^ m)

theorem mem_enablesList_iff {k : ℕ} {Q : Type u} [Finite Q] [DecidableEq Q]
    {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (Φ : Finset (NonemptySeq Q)) (σ : NonemptySeq Q) :
    (Φ, σ) ∈ enablesList A states ↔ A.Enables Φ σ := by
  let tr := allTracesList A states
  -- Soundness of `enablesBaseList` and `enablesStepList`.
  have hbase_sound : ∀ p ∈ enablesBaseList A states, A.Enables p.1 p.2 := by
    intro p hp
    simp only [enablesBaseList, List.mem_dedup, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, _, N, _, rfl⟩ := hp
    rw [pushlastDec_eq]
    exact DistributedAutomaton.Enables.base q N (N.image NonemptySeq.singleton)
      (fun s ↦ by simp [eq_comm])
  have hstep_sound : ∀ S : List (Finset (NonemptySeq Q) × NonemptySeq Q),
      (∀ p ∈ S, A.Enables p.1 p.2) →
      ∀ p ∈ enablesStepList A states S, A.Enables p.1 p.2 := by
    intro S hS p hp
    simp only [enablesStepList, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter] at hp
    rcases hp with hpS | ⟨q, hqS, Φ', ⟨_, hAdv⟩, rfl⟩
    · exact hS p hpS
    · rw [pushlastDec_eq]
      exact DistributedAutomaton.Enables.step (hS q hqS)
        ((advancesDec_eq_true_iff hqa hstates q.1 Φ').mp hAdv)
        (Φ'.image NonemptySeq.last) (fun r ↦ by simp)
  have hiter_sound : ∀ n : ℕ, ∀ p ∈ enablesIterList A states n, A.Enables p.1 p.2 := by
    intro n
    induction n with
    | zero => exact hbase_sound
    | succ n ih => exact hstep_sound _ ih
  -- Every generated pair lies in the finite universe `tr.toFinset.powerset ×ˢ tr.toFinset`.
  let U : Finset (Finset (NonemptySeq Q) × NonemptySeq Q) :=
    tr.toFinset.powerset ×ˢ tr.toFinset
  have hiter_sub : ∀ n : ℕ, (enablesIterList A states n).toFinset ⊆ U := by
    intro n p hp
    have hEn := hiter_sound n p (List.mem_toFinset.mp hp)
    simp only [U, Finset.mem_product, Finset.mem_powerset, Finset.subset_iff, List.mem_toFinset,
      tr, mem_allTracesList_iff hqa hstates]
    exact ⟨A.enables_isTrace_left hEn, A.enables_isTrace_right hEn⟩
  have hU_card : U.card = tr.length * 2 ^ tr.length := by
    have htr_card : tr.toFinset.card = tr.length :=
      List.toFinset_card_of_nodup (allTracesList_nodup A states)
    simp only [U, Finset.card_product, Finset.card_powerset, htr_card, mul_comm]
  have hiter_mono : ∀ n : ℕ,
      (enablesIterList A states n).toFinset ⊆ (enablesIterList A states (n + 1)).toFinset := by
    intro n p hp
    simp only [List.mem_toFinset, enablesIterList, enablesStepList, List.mem_dedup,
      List.mem_append] at hp ⊢
    exact Or.inl hp
  -- Step invariance when the finset stabilizes.
  have hstep_ext : ∀ S₁ S₂ : List (Finset (NonemptySeq Q) × NonemptySeq Q),
      S₁.toFinset = S₂.toFinset →
      (enablesStepList A states S₁).toFinset = (enablesStepList A states S₂).toFinset := by
    intro S₁ S₂ hEq
    ext p
    have hmem : ∀ q, q ∈ S₁ ↔ q ∈ S₂ := fun q ↦
      iff_of_eq (by simpa only [List.mem_toFinset] using congrArg (fun T ↦ q ∈ T) hEq)
    simp only [List.mem_toFinset, enablesStepList, List.mem_dedup, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_filter, hmem]
  have hstab_after : ∀ n : ℕ,
      (enablesIterList A states (n + 1)).toFinset = (enablesIterList A states n).toFinset →
      ∀ m ≥ n, (enablesIterList A states m).toFinset = (enablesIterList A states n).toFinset := by
    intro n hn m hm
    induction hm with
    | refl => rfl
    | @step r hr ih =>
      exact (hstep_ext _ _ ih).trans hn
  -- By cardinality bound `≤ tr.length * 2 ^ tr.length`, stabilization occurs by
  -- `tr.length * 2 ^ tr.length`.
  have hstab :
      (enablesIterList A states (tr.length * 2 ^ tr.length + 1)).toFinset =
        (enablesIterList A states (tr.length * 2 ^ tr.length)).toFinset := by
    by_contra hne
    have hstrict : ∀ j ≤ tr.length * 2 ^ tr.length,
        (enablesIterList A states j).toFinset.card <
          (enablesIterList A states (j + 1)).toFinset.card := by
      intro j hj
      have hnej : (enablesIterList A states (j + 1)).toFinset ≠
          (enablesIterList A states j).toFinset := by
        intro heq
        exact hne ((hstab_after j heq (tr.length * 2 ^ tr.length + 1) (by omega)).trans
          (hstab_after j heq (tr.length * 2 ^ tr.length) hj).symm)
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hiter_mono j, fun h ↦ hnej h.symm⟩)
    have hge : ∀ j ≤ tr.length * 2 ^ tr.length + 1,
        j ≤ (enablesIterList A states j).toFinset.card := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hstrict j (by omega)
        omega
    have hbig := hge (tr.length * 2 ^ tr.length + 1) le_rfl
    have hle := Finset.card_le_card (hiter_sub (tr.length * 2 ^ tr.length + 1))
    rw [hU_card] at hle
    omega
  constructor
  · intro h
    exact hiter_sound (tr.length * 2 ^ tr.length) (Φ, σ) h
  · intro hEn
    induction hEn with
    | base q N Φ hΦ =>
      have hΦ_eq : Φ = N.image NonemptySeq.singleton := by
        ext s; rw [hΦ s]; simp [eq_comm]
      have hmem0 : (Φ, (NonemptySeq.singleton q).pushlast (A.trans q N)) ∈
          enablesIterList A states 0 := by
        rw [hΦ_eq]
        simp only [enablesIterList, enablesBaseList, List.mem_dedup, List.mem_flatMap,
          List.mem_map]
        exact ⟨q, hstates q, N, (mem_powersetList_iff states N).mpr fun x _ ↦ hstates x, by
          rw [pushlastDec_eq]⟩
      have hsub0 : ∀ n : ℕ, (enablesIterList A states 0).toFinset ⊆
          (enablesIterList A states n).toFinset := by
        intro n
        induction n with
        | zero => exact Finset.Subset.refl _
        | succ n ih => exact Finset.Subset.trans ih (hiter_mono n)
      exact List.mem_toFinset.mp (hsub0 (tr.length * 2 ^ tr.length) (List.mem_toFinset.mpr hmem0))
    | @step Φ Φ' σ _ hAdv N' hN' ih =>
      have hN'_eq : N' = Φ'.image NonemptySeq.last := by
        ext r; rw [hN' r]; simp
      have hmem_next : (Φ', σ.pushlast (A.trans σ.last N')) ∈
          enablesIterList A states (tr.length * 2 ^ tr.length + 1) := by
        rw [hN'_eq]
        simp only [enablesIterList, enablesStepList, List.mem_dedup, List.mem_append,
          List.mem_flatMap, List.mem_map, List.mem_filter]
        right
        refine ⟨(Φ, σ), ih, Φ', ⟨?_, (advancesDec_eq_true_iff hqa hstates Φ Φ').mpr hAdv⟩, by
          rw [pushlastDec_eq]⟩
        rw [mem_powersetList_iff]
        intro π' hπ'
        exact (mem_allTracesList_iff hqa hstates π').mpr
          (((DistributedAutomaton.advances_iff _ _ _).mp hAdv).2.1 π' hπ')
      have hfin := congrArg (fun T ↦ (Φ', σ.pushlast (A.trans σ.last N')) ∈ T) hstab
      simp only [List.mem_toFinset] at hfin
      exact hfin.mp hmem_next

/-! ### Effective Formula Construction (Proposition 5, Equations (a)–(c)) -/

/-- Variable index associated with a trace `π` in the formula of Proposition 5: index `0` is the
acceptance variable `X₀`, and `idxOf π + 1` is `X_π`. -/
private def varOfTrace {Q : Type u} [DecidableEq Q] (trList : List (NonemptySeq Q))
    (π : NonemptySeq Q) : Fin (trList.length + 1) :=
  if h : π ∈ trList then
    ⟨trList.idxOf π + 1, Nat.succ_lt_succ (List.idxOf_lt_length_of_mem h)⟩
  else
    0

/-- Effective computable translation of a distributed automaton `A` (given an exhaustive list of
states `states`) into a `MuFormula k` via equations (a), (b), and (c) of Proposition 5. -/
def automatonToFormulaOfList {k : ℕ} {Q : Type u} [DecidableEq Q]
    (A : DistributedAutomaton k Q) (states : List Q) : MuFormula k :=
  let trList := allTracesList A states
  let enList := enablesList A states
  { varMax := trList.length
    eqns := fun idx ↦
      if h0 : idx.val = 0 then
        -- Equation (a): `⋁_{π ∈ Π, π.last ∈ F} X_π`
        BModalFormula.bigOr
          ((trList.filter fun π ↦ decide (π.last ∈ A.accept)).map
            fun π ↦ BModalFormula.var (varOfTrace trList π))
      else
        let σ := trList[idx.val - 1]'(by omega)
        if σ.length = 1 then
          -- Equation (b): `⋁_{s ∈ 𝔹^k, ι(s) = q} (⋀_{s(i)=1} C_i ∧ ⋀_{s(i)=0} ¬C_i)`
          BModalFormula.bigOr
            (((bitStringsList k).filter fun s ↦ decide (A.init s = σ.first)).map fun s ↦
              BModalFormula.and
                (BModalFormula.bigAnd
                  (((List.finRange k).filter fun i ↦ s i = true).map BModalFormula.const))
                (BModalFormula.bigAnd
                  (((List.finRange k).filter fun i ↦ s i = false).map BModalFormula.negConst)))
        else
          -- Equation (c): `X_{σ.first} ∧ ⋁_{Φ ⊢ σ} ((⋀_{π ∈ Φ} ◇⁻¹ X_π) ∧ (□⁻¹ ⋁_{π ∈ Φ} X_π))`
          BModalFormula.and
            (BModalFormula.var (varOfTrace trList (NonemptySeq.singleton σ.first)))
            (BModalFormula.bigOr
              ((enList.filter fun p ↦ decide (p.2 = σ)).map fun p ↦
                let mems := trList.filter fun π ↦ decide (π ∈ p.1)
                BModalFormula.and
                  (BModalFormula.bigAnd
                    (mems.map fun π ↦ BModalFormula.bdm (BModalFormula.var (varOfTrace trList π))))
                  (BModalFormula.bbx
                    (BModalFormula.bigOr
                      (mems.map fun π ↦ BModalFormula.var (varOfTrace trList π)))))) }

/-- Computable translation for automata whose state type is `Fin m`. -/
def automatonToFormulaFin {k m : ℕ} (A : DistributedAutomaton k (Fin m)) : MuFormula k :=
  automatonToFormulaOfList A (List.finRange m)

/-- Translation for an arbitrary finite state space `[Fintype Q] [DecidableEq Q]`. -/
noncomputable def automatonToFormula {k : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q]
    (A : DistributedAutomaton k Q) : MuFormula k :=
  automatonToFormulaOfList A Finset.univ.toList

/-! ### Semantic Evaluation Lemmas for Equations (a), (b), and (c) -/

private theorem eval_eqn_zero_iff {k : ℕ} {Q : Type u} {V : Type v} [Finite Q] [DecidableEq Q]
    {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (G : LabeledDigraph k V)
    (val : Fin ((allTracesList A states).length + 1) → Set V) (v : V) :
    v ∈ ((automatonToFormulaOfList A states).eqns 0).eval G val ↔
      ∃ π : NonemptySeq Q, A.IsTrace π ∧ π.last ∈ A.accept ∧
        v ∈ val (varOfTrace (allTracesList A states) π) := by
  simp only [automatonToFormulaOfList, Fin.val_zero, ↓reduceDIte, BModalFormula.mem_eval_bigOr,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨π, ⟨hπtr, hacc⟩, rfl⟩, hv⟩
    rw [BModalFormula.eval_var] at hv
    exact ⟨π, (mem_allTracesList_iff hqa hstates π).mp hπtr, hacc, hv⟩
  · rintro ⟨π, htr, hacc, hv⟩
    refine ⟨BModalFormula.var (varOfTrace (allTracesList A states) π),
      ⟨π, ⟨(mem_allTracesList_iff hqa hstates π).mpr htr, hacc⟩, rfl⟩, ?_⟩
    rwa [BModalFormula.eval_var]

private theorem eval_eqn_singleton_iff {k : ℕ} {Q : Type u} {V : Type v}
    [Finite Q] [DecidableEq Q] {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (G : LabeledDigraph k V)
    (val : Fin ((allTracesList A states).length + 1) → Set V) (v : V) (q : Q) :
    v ∈ ((automatonToFormulaOfList A states).eqns
        (varOfTrace (allTracesList A states) (NonemptySeq.singleton q))).eval G val ↔
      A.init (G.label v) = q := by
  let tr := allTracesList A states
  have hmem : NonemptySeq.singleton q ∈ tr :=
    (mem_allTracesList_iff hqa hstates _).mpr (A.isTrace_singleton q)
  have hlt : tr.idxOf (NonemptySeq.singleton q) < tr.length :=
    List.idxOf_lt_length_of_mem hmem
  have hget : tr[tr.idxOf (NonemptySeq.singleton q)]'hlt = NonemptySeq.singleton q :=
    List.getElem_idxOf hlt
  have hvar : (varOfTrace tr (NonemptySeq.singleton q)).val =
      tr.idxOf (NonemptySeq.singleton q) + 1 := by
    simp only [varOfTrace, hmem, ↓reduceDIte]
  have hne0 : (varOfTrace (allTracesList A states) (NonemptySeq.singleton q)).val ≠ 0 := by
    change (varOfTrace tr (NonemptySeq.singleton q)).val ≠ 0; omega
  have hσ : (allTracesList A states)[
      (varOfTrace (allTracesList A states) (NonemptySeq.singleton q)).val - 1]'(by
        change (varOfTrace tr (NonemptySeq.singleton q)).val - 1 < tr.length; omega) =
      NonemptySeq.singleton q := by
    have : (varOfTrace tr (NonemptySeq.singleton q)).val - 1 =
        tr.idxOf (NonemptySeq.singleton q) := by omega
    simpa only [tr, this] using hget
  simp only [automatonToFormulaOfList, hne0, ↓reduceDIte]
  rw [hσ]
  simp only [NonemptySeq.length_singleton, ↓reduceIte, NonemptySeq.first_singleton,
    BModalFormula.mem_eval_bigOr, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨s, ⟨_, hinit⟩, rfl⟩, hv⟩
    simp only [BModalFormula.eval_and, Set.mem_inter_iff, BModalFormula.mem_eval_bigAnd,
      List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
    obtain ⟨htrue, hfalse⟩ := hv
    have hlab : G.label v = s := by
      funext i
      cases hsi : s i with
      | true =>
        have h := htrue (BModalFormula.const i) ⟨i, hsi, rfl⟩
        simpa only [BModalFormula.eval_const, Set.mem_ofPred_eq] using h
      | false =>
        have h := hfalse (BModalFormula.negConst i) ⟨i, hsi, rfl⟩
        simpa only [BModalFormula.eval_negConst, Set.mem_ofPred_eq] using h
    rw [hlab, hinit]
  · intro hinit
    refine ⟨_, ⟨G.label v, ⟨mem_bitStringsList k (G.label v), hinit⟩, rfl⟩, ?_⟩
    simp only [BModalFormula.eval_and, Set.mem_inter_iff, BModalFormula.mem_eval_bigAnd,
      List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      simpa only [BModalFormula.eval_const, Set.mem_ofPred_eq] using hi
    · rintro _ ⟨i, hi, rfl⟩
      simpa only [BModalFormula.eval_negConst, Set.mem_ofPred_eq] using hi

private theorem eval_eqn_long_iff {k : ℕ} {Q : Type u} {V : Type v}
    [Finite Q] [DecidableEq Q] {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (G : LabeledDigraph k V)
    (val : Fin ((allTracesList A states).length + 1) → Set V) (v : V)
    {σ : NonemptySeq Q} (hσtr : A.IsTrace σ) (hσlen : 2 ≤ σ.length) :
    v ∈ ((automatonToFormulaOfList A states).eqns
        (varOfTrace (allTracesList A states) σ)).eval G val ↔
      v ∈ val (varOfTrace (allTracesList A states) (NonemptySeq.singleton σ.first)) ∧
      ∃ Φ : Finset (NonemptySeq Q), A.Enables Φ σ ∧
        (∀ π ∈ Φ, ∃ u : V, G.graph.Adj u v ∧
          u ∈ val (varOfTrace (allTracesList A states) π)) ∧
        (∀ u : V, G.graph.Adj u v →
          ∃ π ∈ Φ, u ∈ val (varOfTrace (allTracesList A states) π)) := by
  let tr := allTracesList A states
  have hmem : σ ∈ tr := (mem_allTracesList_iff hqa hstates σ).mpr hσtr
  have hlt : tr.idxOf σ < tr.length := List.idxOf_lt_length_of_mem hmem
  have hget : tr[tr.idxOf σ]'hlt = σ := List.getElem_idxOf hlt
  have hvar : (varOfTrace tr σ).val = tr.idxOf σ + 1 := by
    simp only [varOfTrace, hmem, ↓reduceDIte]
  have hne0 : (varOfTrace (allTracesList A states) σ).val ≠ 0 := by
    change (varOfTrace tr σ).val ≠ 0; omega
  have hne1 : σ.length ≠ 1 := by omega
  have hσ : (allTracesList A states)[(varOfTrace (allTracesList A states) σ).val - 1]'(by
      change (varOfTrace tr σ).val - 1 < tr.length; omega) = σ := by
    have : (varOfTrace tr σ).val - 1 = tr.idxOf σ := by omega
    simpa only [tr, this] using hget
  simp only [automatonToFormulaOfList, hne0, ↓reduceDIte]
  rw [hσ]
  simp only [hne1, ↓reduceIte, BModalFormula.eval_and, Set.mem_inter_iff, BModalFormula.eval_var,
    BModalFormula.mem_eval_bigOr, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨Φ, σ'⟩, ⟨hEnMem, rfl⟩, rfl⟩, hv⟩
    simp only [BModalFormula.eval_and, Set.mem_inter_iff, BModalFormula.mem_eval_bigAnd,
      BModalFormula.eval_bbx, BModalFormula.mem_eval_bigOr, Set.mem_ofPred_eq, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at hv
    obtain ⟨hdiam, hbox⟩ := hv
    have hEn : A.Enables Φ σ' := (mem_enablesList_iff hqa hstates Φ σ').mp hEnMem
    refine ⟨Φ, hEn, ?_, ?_⟩
    · intro π hπ
      have hπtr : π ∈ allTracesList A states :=
        (mem_allTracesList_iff hqa hstates π).mpr (A.enables_isTrace_left hEn π hπ)
      simpa only [BModalFormula.eval_bdm, BModalFormula.eval_var, Set.mem_ofPred_eq] using
        hdiam _ ⟨π, ⟨hπtr, hπ⟩, rfl⟩
    · intro u hadj
      obtain ⟨_, ⟨π, ⟨_, hπ⟩, rfl⟩, hu⟩ := hbox u hadj
      exact ⟨π, hπ, by simpa only [BModalFormula.eval_var] using hu⟩
  · rintro ⟨Φ, hEn, hdiam, hbox⟩
    refine ⟨_, ⟨(Φ, σ), ⟨(mem_enablesList_iff hqa hstates Φ σ).mpr hEn, rfl⟩, rfl⟩, ?_⟩
    simp only [BModalFormula.eval_and, Set.mem_inter_iff, BModalFormula.mem_eval_bigAnd,
      BModalFormula.eval_bbx, BModalFormula.mem_eval_bigOr, Set.mem_ofPred_eq, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨π, ⟨_, hπ⟩, rfl⟩
      simpa only [BModalFormula.eval_bdm, BModalFormula.eval_var, Set.mem_ofPred_eq] using
        hdiam π hπ
    · intro u hadj
      obtain ⟨π, hπ, hu⟩ := hbox u hadj
      have hπtr : π ∈ allTracesList A states :=
        (mem_allTracesList_iff hqa hstates π).mpr (A.enables_isTrace_left hEn π hπ)
      exact ⟨BModalFormula.var (varOfTrace (allTracesList A states) π), ⟨π, ⟨hπtr, hπ⟩, rfl⟩,
        by simpa only [BModalFormula.eval_var] using hu⟩

/-! ### Forward Direction: `A.Accepts G v → φ.Satisfies G v` -/

private theorem accepts_imp_automatonToFormulaOfList_satisfies {k : ℕ} {Q : Type u} {V : Type v}
    [Finite Q] [DecidableEq Q] {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (G : LabeledDigraph k V) (v : V) (hacc : A.Accepts G v) :
    (automatonToFormulaOfList A states).Satisfies G v := by
  classical
  let φ := automatonToFormulaOfList A states
  let tr := allTracesList A states
  let L : Fin (tr.length + 1) → Set V := φ.lfp G
  have hfix : ∀ idx : Fin (tr.length + 1), (φ.eqns idx).eval G L = L idx := by
    intro idx
    have h1 := congrFun (φ.operator_lfp G) idx
    have h2 := MuFormula.operator_apply φ G (φ.lfp G) idx
    exact h2.symm.trans h1
  -- Step 1: Every node lies in `L_{ρ̂_t(v)}` for all `t` in the synchronous enriched run.
  have hmem_lfp : ∀ t : ℕ, ∀ w : V,
      w ∈ L (varOfTrace tr ((A.enrichedRun G (Timing.sync G) t).node w)) := by
    intro t
    induction t with
    | zero =>
      intro w
      rw [DistributedAutomaton.enrichedRun_zero, DistributedAutomaton.initEnrichedConfig_node,
        ← hfix]
      exact (eval_eqn_singleton_iff hqa hstates G L w (A.init (G.label w))).mpr rfl
    | succ t ih =>
      intro w
      let σ := (A.enrichedRun G (Timing.sync G) (t + 1)).node w
      by_cases hlen1 : σ.length = 1
      · have hsing : σ = NonemptySeq.singleton (A.init (G.label w)) := by
          rw [NonemptySeq.eq_singleton_first_of_length_eq_one hlen1,
            A.enrichedRun_node_first G (Timing.sync G) (t + 1) w]
        rw [show (A.enrichedRun G (Timing.sync G) (t + 1)).node w = σ from rfl, hsing, ← hfix]
        exact (eval_eqn_singleton_iff hqa hstates G L w (A.init (G.label w))).mpr rfl
      · have hge2 : 2 ≤ σ.length := by have := σ.length_pos; omega
        have hσtr : A.IsTrace σ := A.enrichedRun_node_isTrace G (Timing.sync G) (t + 1) w
        -- Collect the finite set of incoming neighbor traces at time `t`.
        have hfin : { π : NonemptySeq Q |
            ∃ u : V, G.graph.Adj u w ∧ (A.enrichedRun G (Timing.sync G) t).node u = π }.Finite :=
          by
          refine ((DistributedAutomaton.isQuasiAcyclic_iff A).mp hqa).subset ?_
          rintro π ⟨u, _, rfl⟩
          exact A.enrichedRun_node_isTrace G (Timing.sync G) t u
        let Φ : Finset (NonemptySeq Q) := hfin.toFinset
        have hΦ : ∀ π : NonemptySeq Q, π ∈ Φ ↔
            ∃ u : V, G.graph.Adj u w ∧ (A.enrichedRun G (Timing.sync G) t).node u = π := by
          intro π; simp [Φ]
        have hEn : A.Enables Φ σ := A.enables_syncRun G t w Φ hΦ
        rw [show (A.enrichedRun G (Timing.sync G) (t + 1)).node w = σ from rfl, ← hfix]
        refine (eval_eqn_long_iff hqa hstates G L w hσtr hge2).mpr ⟨?_, Φ, hEn, ?_, ?_⟩
        · rw [← hfix]
          exact (eval_eqn_singleton_iff hqa hstates G L w σ.first).mpr
            (A.enrichedRun_node_first G (Timing.sync G) (t + 1) w).symm
        · intro π hπ
          obtain ⟨u, hadj, rfl⟩ := (hΦ π).mp hπ
          exact ⟨u, hadj, ih u⟩
        · intro u hadj
          exact ⟨(A.enrichedRun G (Timing.sync G) t).node u, (hΦ _).mpr ⟨u, hadj, rfl⟩, ih u⟩
  -- Step 2: Acceptance at time `t` witnesses equation (a) at `v`.
  rw [DistributedAutomaton.accepts_iff, DistributedAutomaton.acceptsUnder_iff] at hacc
  obtain ⟨t, ht⟩ := hacc
  rw [MuFormula.satisfies_iff_mem_lfp]
  change v ∈ L 0
  rw [← hfix 0]
  refine (eval_eqn_zero_iff hqa hstates G L v).mpr
    ⟨(A.enrichedRun G (Timing.sync G) t).node v,
      A.enrichedRun_node_isTrace G (Timing.sync G) t v, ?_, hmem_lfp t v⟩
  rw [A.enrichedRun_node_last G (Timing.sync G) t v]
  exact ht

/-! ### Unraveling Construction and Backward Direction (`φ.Satisfies G v → A.Accepts G v`) -/

/-- Vertex type for the unraveling construction: a fresh root `none` together with the disjoint
union of pointed digraphs `P c` for `c : C`. -/
private abbrev UnravelVertex {k : ℕ} {C : Type} (P : C → PointedDigraph k) : Type :=
  Option (Σ c : C, Fin ((P c).size + 1))

/-- Disjoint union of pointed digraphs `P c` (`c : C`) plus a fresh root `none` with edges
`(some ⟨c, (P c).root⟩, none)` (Section 5, Proposition 5). -/
private def unravelDigraph {k : ℕ} {C : Type} (P : C → PointedDigraph k)
    (rootLab : Fin k → Bool) : LabeledDigraph k (UnravelVertex P) where
  graph :=
    ⟨fun a b ↦
      match a, b with
      | some ⟨c₁, x⟩, some ⟨c₂, y⟩ =>
        ∃ h : c₁ = c₂, (P c₁).digraph.graph.Adj x (h ▸ y)
      | some ⟨c, x⟩, none => x = (P c).root
      | none, _ => False⟩
  label x :=
    match x with
    | none => rootLab
    | some ⟨c, y⟩ => (P c).digraph.label y

private theorem unravel_bisimilar {k : ℕ} {V : Type u} {C : Type}
    (G : LabeledDigraph k V) (v : V) (P : C → PointedDigraph k)
    (orig : C → V)
    (horig_adj : ∀ c : C, G.graph.Adj (orig c) v)
    (horig_cov : ∀ u : V, G.graph.Adj u v → ∃ c : C, orig c = u)
    (hbisim : ∀ c : C, BackwardBisimilar G (orig c) (P c).digraph (P c).root) :
    BackwardBisimilar G v (unravelDigraph P (G.label v)) none := by
  have hbisim' : ∀ c : C, ∃ R : V → Fin ((P c).size + 1) → Prop,
      IsBackwardBisimulation G (P c).digraph R ∧ R (orig c) (P c).root :=
    fun c ↦ (backwardBisimilar_iff _ _ _ _).mp (hbisim c)
  choose Rc hRc hRc_root using hbisim'
  rw [backwardBisimilar_iff]
  refine ⟨fun w x ↦
      match x with
      | none => w = v
      | some ⟨c, y⟩ => Rc c w y, ?_, rfl⟩
  rw [isBackwardBisimulation_iff]
  intro w x hwx
  cases x with
  | none =>
    subst hwx
    refine ⟨rfl, ?_, ?_⟩
    · intro u hadj
      obtain ⟨c, rfl⟩ := horig_cov u hadj
      exact ⟨some ⟨c, (P c).root⟩, rfl, hRc_root c⟩
    · intro u' hadj'
      cases u' with
      | none => exact False.elim hadj'
      | some p =>
        rcases p with ⟨c, y⟩
        change y = (P c).root at hadj'
        subst hadj'
        exact ⟨orig c, horig_adj c, hRc_root c⟩
  | some p =>
    rcases p with ⟨c, y⟩
    obtain ⟨hlab, hforth, hback⟩ :=
      ((isBackwardBisimulation_iff G (P c).digraph (Rc c)).mp (hRc c)) w y hwx
    refine ⟨hlab, ?_, ?_⟩
    · intro u hadj
      obtain ⟨y₁, hadj₁, hrel₁⟩ := hforth u hadj
      exact ⟨some ⟨c, y₁⟩, ⟨rfl, hadj₁⟩, hrel₁⟩
    · intro u' hadj'
      cases u' with
      | none => exact False.elim hadj'
      | some p₁ =>
        rcases p₁ with ⟨c₁, y₁⟩
        rcases hadj' with ⟨rfl, hadj₁⟩
        obtain ⟨u, hadj, hrel⟩ := hback y₁ hadj₁
        exact ⟨u, hadj, hrel⟩

/-- Enriched runs transport along labeled digraph isomorphisms. -/
private theorem enrichedRun_mapIso {k : ℕ} {Q : Type u} [Finite Q] {V : Type*} {W : Type*}
    {G : LabeledDigraph k V} {H : LabeledDigraph k W} (A : DistributedAutomaton k Q)
    (e : G.Iso H) (T : Timing G) (t : ℕ) (v : V) :
    (A.enrichedRun H (T.mapIso e) t).node (e.toEquiv v) = (A.enrichedRun G T t).node v := by
  induction t with
  | zero =>
    simp [e.map_label' v]
  | succ t ih =>
    rw [A.enrichedRun_node_succ H (T.mapIso e) t (e.toEquiv v),
      A.enrichedRun_node_succ G T t v, ih, (A.run_mapIso G e T (t + 1)).1 v]

/-- Phase 1 of Proposition 5: running each copy `P c` independently up to `tCopy c` while freezing
the root `none` and its incoming edges loads trace `π_c` into both copy root `⟨c, root⟩` and edge
`(⟨c, root⟩, none)`. -/
private theorem unravel_phase1 {k : ℕ} {Q : Type u} [Finite Q] {C : Type}
    (A : DistributedAutomaton k Q) (P : C → PointedDigraph k) (rootLab : Fin k → Bool)
    (TCopy : ∀ c : C, Timing (P c).digraph) (tCopy : C → ℕ) (t₁ : ℕ)
    (ht₁ : ∀ c : C, tCopy c ≤ t₁) (T' : Timing (unravelDigraph P rootLab))
    (hT'_root : ∀ t < t₁, T'.node t none = false)
    (hT'_star : ∀ t < t₁, ∀ c : C, T'.edge t (some ⟨c, (P c).root⟩) none = false)
    (hT'_copy_node : ∀ t < t₁, ∀ c : C, ∀ x : Fin ((P c).size + 1),
      T'.node t (some ⟨c, x⟩) = if t < tCopy c then (TCopy c).node t x else false)
    (hT'_copy_edge : ∀ t < t₁, ∀ c : C, ∀ x y : Fin ((P c).size + 1),
      T'.edge t (some ⟨c, x⟩) (some ⟨c, y⟩) =
        if t < tCopy c then (TCopy c).edge t x y else false) :
    let G' := unravelDigraph P rootLab
    (A.enrichedRun G' T' t₁).node none = NonemptySeq.singleton (A.init rootLab) ∧
    (∀ c : C,
      (A.enrichedRun G' T' t₁).node (some ⟨c, (P c).root⟩) =
        (A.enrichedRun (P c).digraph (TCopy c) (tCopy c)).node (P c).root) ∧
    (∀ c : C,
      (A.enrichedRun G' T' t₁).edge (some ⟨c, (P c).root⟩) none =
        (A.enrichedRun (P c).digraph (TCopy c) (tCopy c)).node (P c).root) := by
  intro G'
  -- Invariant A: the root `none` stays at its initial singleton trace for `t ≤ t₁`.
  have hroot : ∀ t ≤ t₁,
      (A.enrichedRun G' T' t).node none = NonemptySeq.singleton (A.init rootLab) := by
    intro t ht
    induction t with
    | zero =>
      rw [DistributedAutomaton.enrichedRun_zero, DistributedAutomaton.initEnrichedConfig_node]
      rfl
    | succ t ih =>
      rw [DistributedAutomaton.enrichedRun_succ,
        A.enrichedRunStep_node_false G' (hT'_root t (Nat.lt_of_succ_le ht))]
      exact ih (Nat.le_of_succ_le ht)
  -- Invariant B: inside copy `c`, for `t ≤ tCopy c` the run matches `TCopy c` identically.
  have hcopy_active : ∀ c : C, ∀ t ≤ tCopy c,
      (∀ x : Fin ((P c).size + 1),
        (A.enrichedRun G' T' t).node (some ⟨c, x⟩) =
          (A.enrichedRun (P c).digraph (TCopy c) t).node x) ∧
      (∀ x y : Fin ((P c).size + 1),
        (A.enrichedRun G' T' t).edge (some ⟨c, x⟩) (some ⟨c, y⟩) =
          (A.enrichedRun (P c).digraph (TCopy c) t).edge x y) := by
    intro c t ht
    induction t with
    | zero =>
      exact ⟨fun _ ↦ by
          rw [DistributedAutomaton.enrichedRun_zero, DistributedAutomaton.initEnrichedConfig_node,
            DistributedAutomaton.enrichedRun_zero, DistributedAutomaton.initEnrichedConfig_node]
          rfl,
        fun _ _ ↦ by
          rw [DistributedAutomaton.enrichedRun_zero, DistributedAutomaton.initEnrichedConfig_edge,
            DistributedAutomaton.enrichedRun_zero, DistributedAutomaton.initEnrichedConfig_edge]
          rfl⟩
    | succ t ih =>
      have hlt_c : t < tCopy c := Nat.lt_of_succ_le ht
      have hlt₁ : t < t₁ := Nat.lt_of_lt_of_le hlt_c (ht₁ c)
      obtain ⟨ihN, ihE⟩ := ih (Nat.le_of_lt hlt_c)
      have hin : ∀ x : Fin ((P c).size + 1),
          incomingFirstStates G' (A.enrichedRun G' T' t).toConfig (some ⟨c, x⟩) =
            incomingFirstStates (P c).digraph
              (A.enrichedRun (P c).digraph (TCopy c) t).toConfig x := by
        intro x
        ext q
        simp only [mem_incomingFirstStates, EnrichedConfig.toConfig_edge]
        constructor
        · rintro ⟨a, hadj, hq⟩
          cases a with
          | none => exact False.elim hadj
          | some p =>
            rcases p with ⟨c₁, y⟩
            rcases hadj with ⟨rfl, hadj₁⟩
            exact ⟨y, hadj₁, by rw [← ihE y x, hq]⟩
        · rintro ⟨y, hadj, hq⟩
          exact ⟨some ⟨c, y⟩, ⟨rfl, hadj⟩, by rw [ihE y x, hq]⟩
      have hN : ∀ x : Fin ((P c).size + 1),
          (A.enrichedRun G' T' (t + 1)).node (some ⟨c, x⟩) =
            (A.enrichedRun (P c).digraph (TCopy c) (t + 1)).node x := by
        intro x
        have hact_eq : T'.node t (some ⟨c, x⟩) = (TCopy c).node t x := by
          rw [hT'_copy_node t hlt₁ c x]
          simp only [hlt_c, ↓reduceIte]
        cases hact : (TCopy c).node t x with
        | false =>
          rw [DistributedAutomaton.enrichedRun_succ,
            A.enrichedRunStep_node_false G' (hact_eq.trans hact),
            DistributedAutomaton.enrichedRun_succ,
            A.enrichedRunStep_node_false (P c).digraph hact, ihN x]
        | true =>
          rw [DistributedAutomaton.enrichedRun_succ,
            A.enrichedRunStep_node_true G' (hact_eq.trans hact),
            DistributedAutomaton.enrichedRun_succ,
            A.enrichedRunStep_node_true (P c).digraph hact, ihN x, hin x]
      refine ⟨hN, ?_⟩
      intro x y
      have hedge_eq : T'.edge t (some ⟨c, x⟩) (some ⟨c, y⟩) = (TCopy c).edge t x y := by
        rw [hT'_copy_edge t hlt₁ c x y]
        simp only [hlt_c, ↓reduceIte]
      cases hedge : (TCopy c).edge t x y with
      | false =>
        rw [DistributedAutomaton.enrichedRun_succ,
          A.enrichedRunStep_edge_false G' (hedge_eq.trans hedge),
          DistributedAutomaton.enrichedRun_succ,
          A.enrichedRunStep_edge_false (P c).digraph hedge]
        have hNx := hN x
        rw [DistributedAutomaton.enrichedRun_succ, DistributedAutomaton.enrichedRun_succ] at hNx
        rw [ihE x y, hNx]
      | true =>
        rw [DistributedAutomaton.enrichedRun_succ,
          A.enrichedRunStep_edge_true G' (hedge_eq.trans hedge),
          DistributedAutomaton.enrichedRun_succ,
          A.enrichedRunStep_edge_true (P c).digraph hedge]
        have hNx := hN x
        rw [DistributedAutomaton.enrichedRun_succ, DistributedAutomaton.enrichedRun_succ] at hNx
        rw [ihE x y, hNx]
  -- Invariant C: for `tCopy c ≤ t ≤ t₁`, copy `c` nodes stay frozen.
  have hcopy_frozen : ∀ c : C, ∀ t, tCopy c ≤ t → t ≤ t₁ → ∀ x : Fin ((P c).size + 1),
      (A.enrichedRun G' T' t).node (some ⟨c, x⟩) =
        (A.enrichedRun G' T' (tCopy c)).node (some ⟨c, x⟩) := by
    intro c t hge hle x
    induction hge with
    | refl => rfl
    | @step m hm ih =>
      have hlt₁ : m < t₁ := Nat.lt_of_succ_le hle
      have hnot : ¬ (m < tCopy c) := Nat.not_lt_of_ge hm
      have hact : T'.node m (some ⟨c, x⟩) = false := by
        rw [hT'_copy_node m hlt₁ c x]
        simp only [hnot, ↓reduceIte]
      rw [DistributedAutomaton.enrichedRun_succ, A.enrichedRunStep_node_false G' hact]
      exact ih (Nat.le_of_succ_le hle)
  -- Invariant D: for `t ≤ t₁`, the star edge `(⟨c, root⟩, none)` mirrors node `⟨c, root⟩`'s trace.
  have hstar_edge : ∀ c : C, ∀ t ≤ t₁,
      (A.enrichedRun G' T' t).edge (some ⟨c, (P c).root⟩) none =
        (A.enrichedRun G' T' t).node (some ⟨c, (P c).root⟩) := by
    intro c t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hlt₁ : t < t₁ := Nat.lt_of_succ_le ht
      rw [A.enrichedRun_node_succ G' T' t (some ⟨c, (P c).root⟩),
        DistributedAutomaton.enrichedRun_succ,
        A.enrichedRunStep_edge_false G' (hT'_star t hlt₁ c),
        ih (Nat.le_of_lt hlt₁), ← DistributedAutomaton.enrichedRun_succ,
        A.enrichedRun_node_last G' T' (t + 1) (some ⟨c, (P c).root⟩)]
  refine ⟨hroot t₁ le_rfl, fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [hcopy_frozen c t₁ (ht₁ c) le_rfl (P c).root, (hcopy_active c (tCopy c) le_rfl).1]
  · rw [hstar_edge c t₁ le_rfl, hcopy_frozen c t₁ (ht₁ c) le_rfl (P c).root,
      (hcopy_active c (tCopy c) le_rfl).1]

/-- Phase 2 of Proposition 5: running `none` and its incoming star edges according to a star
timing segment `seg` (while all copies stay inactive) matches `enrichedRunSegment` on the star
digraph. -/
private theorem unravel_phase2 {k : ℕ} {Q : Type u} [Finite Q] {C : Type}
    (A : DistributedAutomaton k Q) (P : C → PointedDigraph k) (rootLab : Fin k → Bool)
    (t₁ len : ℕ) (starLab : Option C → Fin k → Bool)
    (seg : TimingSegment (starDigraph C starLab) len)
    (hseg_u : ∀ (t : Fin len) (c : C), seg.node t (some c) = false)
    (T' : Timing (unravelDigraph P rootLab))
    (hT'_copy_inactive : ∀ s < len, ∀ c : C, ∀ x : Fin ((P c).size + 1),
      T'.node (t₁ + s) (some ⟨c, x⟩) = false)
    (hT'_root : ∀ (s : Fin len), T'.node (t₁ + s.val) none = seg.node s none)
    (hT'_star : ∀ (s : Fin len) (c : C),
      T'.edge (t₁ + s.val) (some ⟨c, (P c).root⟩) none = seg.edge s (some c) none)
    (c₀ : EnrichedConfig Q (Option C))
    (hc₀_u : ∀ c : C, c₀.node (some c) =
      (A.enrichedRun (unravelDigraph P rootLab) T' t₁).node (some ⟨c, (P c).root⟩))
    (hc₀_e : ∀ c : C, c₀.edge (some c) none =
      (A.enrichedRun (unravelDigraph P rootLab) T' t₁).edge (some ⟨c, (P c).root⟩) none)
    (hc₀_v : c₀.node none = (A.enrichedRun (unravelDigraph P rootLab) T' t₁).node none) :
    let G' := unravelDigraph P rootLab
    let Gstar := starDigraph C starLab
    ∀ s ≤ len,
      (A.enrichedRun G' T' (t₁ + s)).node none =
        (A.enrichedRunSegment Gstar seg c₀ s).node none ∧
      (∀ c : C,
        (A.enrichedRun G' T' (t₁ + s)).node (some ⟨c, (P c).root⟩) =
          (A.enrichedRunSegment Gstar seg c₀ s).node (some c)) ∧
      (∀ c : C,
        (A.enrichedRun G' T' (t₁ + s)).edge (some ⟨c, (P c).root⟩) none =
          (A.enrichedRunSegment Gstar seg c₀ s).edge (some c) none) := by
  intro G' Gstar s hs
  induction s with
  | zero =>
    simp only [Nat.add_zero, DistributedAutomaton.enrichedRunSegment_zero]
    exact ⟨hc₀_v.symm, fun c ↦ (hc₀_u c).symm, fun c ↦ (hc₀_e c).symm⟩
  | succ s ih =>
    have hlt : s < len := Nat.lt_of_succ_le hs
    obtain ⟨ihV, ihU, ihE⟩ := ih (Nat.le_of_lt hlt)
    have hin : incomingFirstStates G' (A.enrichedRun G' T' (t₁ + s)).toConfig none =
        incomingFirstStates Gstar (A.enrichedRunSegment Gstar seg c₀ s).toConfig none := by
      ext q
      simp only [mem_incomingFirstStates, EnrichedConfig.toConfig_edge]
      constructor
      · rintro ⟨a, hadj, hq⟩
        cases a with
        | none => exact False.elim hadj
        | some p =>
          rcases p with ⟨c, x⟩
          change x = (P c).root at hadj
          subst hadj
          exact ⟨some c, (starDigraph_adj_iff C starLab _ _).mpr ⟨⟨c, rfl⟩, rfl⟩,
            by rw [← ihE c, hq]⟩
      · rintro ⟨a, hadj, hq⟩
        obtain ⟨⟨c, rfl⟩, _⟩ := (starDigraph_adj_iff C starLab _ _).mp hadj
        exact ⟨some ⟨c, (P c).root⟩, rfl, by rw [ihE c, hq]⟩
    have hV : (A.enrichedRun G' T' (t₁ + (s + 1))).node none =
        (A.enrichedRunSegment Gstar seg c₀ (s + 1)).node none := by
      rw [← Nat.add_assoc, DistributedAutomaton.enrichedRun_succ,
        A.enrichedRunSegment_succ_of_lt Gstar seg c₀ hlt]
      cases hact : seg.node ⟨s, hlt⟩ none with
      | false =>
        rw [A.enrichedRunStep_node_false G' ((hT'_root ⟨s, hlt⟩).trans hact),
          A.enrichedRunStep_node_false Gstar hact, ihV]
      | true =>
        rw [A.enrichedRunStep_node_true G' ((hT'_root ⟨s, hlt⟩).trans hact),
          A.enrichedRunStep_node_true Gstar hact, ihV, hin]
    have hU : ∀ c : C, (A.enrichedRun G' T' (t₁ + (s + 1))).node (some ⟨c, (P c).root⟩) =
        (A.enrichedRunSegment Gstar seg c₀ (s + 1)).node (some c) := by
      intro c
      rw [← Nat.add_assoc, DistributedAutomaton.enrichedRun_succ,
        A.enrichedRunStep_node_false G' (hT'_copy_inactive s hlt c (P c).root),
        A.enrichedRunSegment_succ_of_lt Gstar seg c₀ hlt,
        A.enrichedRunStep_node_false Gstar (hseg_u ⟨s, hlt⟩ c), ihU c]
    refine ⟨hV, hU, fun c ↦ ?_⟩
    rw [← Nat.add_assoc, DistributedAutomaton.enrichedRun_succ,
      A.enrichedRunSegment_succ_of_lt Gstar seg c₀ hlt]
    cases hedge : seg.edge ⟨s, hlt⟩ (some c) none with
    | false =>
      rw [A.enrichedRunStep_edge_false G' ((hT'_star ⟨s, hlt⟩ c).trans hedge),
        A.enrichedRunStep_edge_false Gstar hedge]
      have hUc := hU c
      rw [← Nat.add_assoc, DistributedAutomaton.enrichedRun_succ,
        A.enrichedRunSegment_succ_of_lt Gstar seg c₀ hlt] at hUc
      rw [ihE c, hUc]
    | true =>
      rw [A.enrichedRunStep_edge_true G' ((hT'_star ⟨s, hlt⟩ c).trans hedge),
        A.enrichedRunStep_edge_true Gstar hedge]
      have hUc := hU c
      rw [← Nat.add_assoc, DistributedAutomaton.enrichedRun_succ,
        A.enrichedRunSegment_succ_of_lt Gstar seg c₀ hlt] at hUc
      rw [ihE c, hUc]

/-- Key unraveling claim `(*)` of Proposition 5: if `v ∈ L^j_π`, then some finite pointed digraph
`(P, root)` backward bisimilar to `(G, v)` admits a lossless-asynchronous timing making `root`
traverse `π`. -/
private theorem approximant_traversable {k : ℕ} {Q : Type u} {V : Type v}
    [Finite Q] [DecidableEq Q] [Finite V] [Nonempty V]
    {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    (G : LabeledDigraph k V) (j : ℕ) :
    ∀ (v : V) (π : NonemptySeq Q), A.IsTrace π →
      v ∈ (automatonToFormulaOfList A states).approximant G j
          (varOfTrace (allTracesList A states) π) →
      ∃ (P : PointedDigraph k) (T' : Timing P.digraph) (t : ℕ),
        BackwardBisimilar G v P.digraph P.root ∧
        T'.IsLossless ∧
        (A.enrichedRun P.digraph T' t).node P.root = π := by
  classical
  let _ := Fintype.ofFinite V
  let φ := automatonToFormulaOfList A states
  let tr := allTracesList A states
  induction j with
  | zero =>
    intro v π _ hv
    rw [MuFormula.approximant_zero] at hv
    exact False.elim hv
  | succ j ih =>
    intro v π hπtr hv
    -- Unfold `approximant (j + 1)` to `eqns`.
    have hv_eqn : v ∈ (φ.eqns (varOfTrace tr π)).eval G (φ.approximant G j) := by
      have h1 : φ.approximant G (j + 1) = φ.operator G (φ.approximant G j) :=
        φ.approximant_succ G j
      have h2 : (φ.operator G (φ.approximant G j)) (varOfTrace tr π) =
          (φ.eqns (varOfTrace tr π)).eval G (φ.approximant G j) :=
        MuFormula.operator_apply φ G (φ.approximant G j) (varOfTrace tr π)
      rw [h1] at hv
      exact h2 ▸ hv
    by_cases hlen1 : π.length = 1
    · -- Trivial case `|π| = 1`: `G` itself at time `0` works.
      have hπeq : π = NonemptySeq.singleton π.first :=
        NonemptySeq.eq_singleton_first_of_length_eq_one hlen1
      rw [hπeq] at hv_eqn
      have hinit : A.init (G.label v) = π.first :=
        (eval_eqn_singleton_iff hqa hstates G (φ.approximant G j) v π.first).mp hv_eqn
      obtain ⟨P, e, hroot⟩ := exists_pointedDigraph_iso G v
      refine ⟨P, Timing.sync P.digraph, 0, ?_, Timing.sync_isLossless P.digraph, ?_⟩
      · rw [← hroot]; exact backwardBisimilar_of_iso e v
      · rw [DistributedAutomaton.enrichedRun_zero, DistributedAutomaton.initEnrichedConfig_node,
          ← hroot, e.map_label' v, hinit, ← hπeq]
    · -- Main case `|π| ≥ 2`: apply IH, Lemma 4, and the 3-phase unraveling construction.
      have hge2 : 2 ≤ π.length := by have := π.length_pos; omega
      obtain ⟨hv_first, Φ, hEn, hdiam, hbox⟩ :=
        (eval_eqn_long_iff hqa hstates G (φ.approximant G j) v hπtr hge2).mp hv_eqn
      -- From `v ∈ L^j_{[π.first]}`, deduce `j ≥ 1` and `A.init (G.label v) = π.first`.
      have hinit_v : A.init (G.label v) = π.first := by
        cases j with
        | zero =>
          rw [MuFormula.approximant_zero] at hv_first
          exact False.elim hv_first
        | succ j₀ =>
          have hv_f : v ∈ (φ.eqns (varOfTrace tr (NonemptySeq.singleton π.first))).eval G
              (φ.approximant G j₀) := by
            have h1 := φ.approximant_succ G j₀
            have h2 := MuFormula.operator_apply φ G (φ.approximant G j₀)
              (varOfTrace tr (NonemptySeq.singleton π.first))
            rw [h1] at hv_first
            exact h2 ▸ hv_first
          exact (eval_eqn_singleton_iff hqa hstates G (φ.approximant G j₀) v π.first).mp hv_f
      -- Invoke Lemma 4 (`enables_relation_of_assign`) to get lower bounds `m : Φ → ℕ`.
      obtain ⟨m, hm_pos, hlem4⟩ := enables_relation_of_assign A hEn
      -- Index type of incoming neighbor-trace pairs `(u, ρ)` with `u → v` and `u ∈ L^j_ρ`,
      -- replicated `m ρ` times each (transported to `Type 0` via `Fintype.equivFin`).
      let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let eΦ : { ρ // ρ ∈ Φ } ≃ Fin Φ.card :=
        (Fintype.equivFin { ρ // ρ ∈ Φ }).trans (finCongr (Fintype.card_coe Φ))
      let PairIdx : Type :=
        { p : Fin (Fintype.card V) × Fin Φ.card //
            G.graph.Adj (eV.symm p.1) v ∧
            eV.symm p.1 ∈ φ.approximant G j (varOfTrace tr (eΦ.symm p.2).1) }
      let C : Type := Σ p : PairIdx, Fin (m (eΦ.symm p.1.2))
      -- By IH, choose a witness `(P_p, T_p, t_p)` for each pair `p : PairIdx`.
      have hIH_pair : ∀ p : PairIdx,
          ∃ (P : PointedDigraph k) (T' : Timing P.digraph) (t : ℕ),
            BackwardBisimilar G (eV.symm p.1.1) P.digraph P.root ∧
            T'.IsLossless ∧
            (A.enrichedRun P.digraph T' t).node P.root = (eΦ.symm p.1.2).1 := by
        intro p
        exact ih (eV.symm p.1.1) (eΦ.symm p.1.2).1
          (A.enables_isTrace_left hEn _ (eΦ.symm p.1.2).2) p.2.2
      choose Ppair Tpair tpair hbisimPair hlossPair hrunPair using hIH_pair
      let Pcopy : C → PointedDigraph k := fun c ↦ Ppair c.1
      let Tcopy : ∀ c : C, Timing (Pcopy c).digraph := fun c ↦ Tpair c.1
      let tcopy : C → ℕ := fun c ↦ tpair c.1
      let trCopy : C → NonemptySeq Q := fun c ↦ (eΦ.symm c.1.1.2).1
      -- Check multiplicity condition for `hlem4`: each `ρ ∈ Φ` appears at least `m ρ` times.
      have hmult : ∀ ρ : { ρ // ρ ∈ Φ },
          m ρ ≤ (Finset.univ.filter fun c : C ↦ trCopy c = ρ.1).card := by
        intro ρ
        obtain ⟨u, hadj, hu⟩ := hdiam ρ.1 ρ.2
        let p₀ : PairIdx := ⟨(eV u, eΦ ρ), by simpa using hadj, by simpa using hu⟩
        have hinj : Function.Injective (fun r : Fin (m ρ) ↦
            (⟨p₀, Fin.cast (by simp [p₀]) r⟩ : C)) := by
          intro r₁ r₂ h
          have h2 := eq_of_heq (Sigma.mk.inj h).2
          exact Fin.ext (by simpa using congrArg Fin.val h2)
        have hsub : Finset.univ.image (fun r : Fin (m ρ) ↦ (⟨p₀, Fin.cast (by simp [p₀]) r⟩ : C)) ⊆
            Finset.univ.filter (fun c : C ↦ trCopy c = ρ.1) := by
          intro c hc
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
          obtain ⟨r, rfl⟩ := hc
          simp [trCopy, p₀]
        calc m ρ = (Finset.univ : Finset (Fin (m ρ))).card := (Fintype.card_fin _).symm
          _ = (Finset.univ.image (fun r : Fin (m ρ) ↦
                (⟨p₀, Fin.cast (by simp [p₀]) r⟩ : C))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.filter fun c : C ↦ trCopy c = ρ.1).card := Finset.card_le_card hsub
      -- Build the Phase-2 star timing segment via Lemma 4 (`enables_relation_of_assign`).
      let starLab : Option C → Fin k → Bool := fun _ ↦ G.label v
      let c₀_star : EnrichedConfig Q (Option C) :=
        { node := fun x ↦ match x with
            | none => NonemptySeq.singleton π.first
            | some c => trCopy c
          edge := fun a _ ↦ match a with
            | none => NonemptySeq.singleton π.first
            | some c => trCopy c }
      obtain ⟨len, seg, hlen, hseg_loss, hseg_u, hseg_v, _, hseg_end⟩ :=
        hlem4 trCopy (fun c ↦ (eΦ.symm c.1.1.2).2) hmult starLab c₀_star
          (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      -- Assemble the unraveling digraph `G'` and the 3-phase lossless timing `T'`.
      let G' := unravelDigraph Pcopy (G.label v)
      let t₁ : ℕ := (Finset.univ : Finset C).sup tcopy
      have ht₁ : ∀ c : C, tcopy c ≤ t₁ := fun c ↦ Finset.le_sup (Finset.mem_univ c)
      let T' : Timing G' :=
        { node := fun t x ↦
            if t < t₁ then
              match x with
              | none => false
              | some ⟨c, y⟩ => if t < tcopy c then (Tcopy c).node t y else false
            else if h2 : t - t₁ < len then
              match x with
              | none => seg.node ⟨t - t₁, h2⟩ none
              | some _ => false
            else
              true
          edge := fun t a b ↦
            if t < t₁ then
              match a, b with
              | some ⟨c₁, x⟩, some ⟨c₂, y⟩ =>
                if h : c₁ = c₂ then
                  if t < tcopy c₁ then (Tcopy c₁).edge t x (h ▸ y) else false
                else false
              | _, _ => false
            else if h2 : t - t₁ < len then
              match a, b with
              | some ⟨c, x⟩, none =>
                if x = (Pcopy c).root then seg.edge ⟨t - t₁, h2⟩ (some c) none else false
              | _, _ => false
            else
              true
          fair_node := fun t _ ↦ ⟨max (t + 1) (t₁ + len), by omega, by
            have h1 : ¬ (max (t + 1) (t₁ + len) < t₁) := by omega
            have h2 : ¬ (max (t + 1) (t₁ + len) - t₁ < len) := by omega
            simp [h1, h2]⟩
          fair_edge := fun t _ _ _ ↦ ⟨max (t + 1) (t₁ + len), by omega, by
            have h1 : ¬ (max (t + 1) (t₁ + len) < t₁) := by omega
            have h2 : ¬ (max (t + 1) (t₁ + len) - t₁ < len) := by omega
            simp [h1, h2]⟩ }
      have hT'_loss : T'.IsLossless := by
        rw [Timing.isLossless_iff]
        intro t a b hadj hedge
        by_cases h1 : t < t₁
        · simp only [T', h1, ↓reduceIte] at hedge ⊢
          cases a with
          | none => simp at hedge
          | some p₁ =>
            rcases p₁ with ⟨c₁, x⟩
            cases b with
            | none => simp at hedge
            | some p₂ =>
              rcases p₂ with ⟨c₂, y⟩
              rcases hadj with ⟨rfl, hadj₁⟩
              simp only [↓reduceDIte] at hedge
              by_cases htc : t < tcopy c₁
              · simp only [htc, ↓reduceIte] at hedge ⊢
                exact (Timing.isLossless_iff _).mp (hlossPair c₁.1) t x y hadj₁ hedge
              · simp only [htc, ↓reduceIte] at hedge
                exact False.elim (Bool.false_ne_true hedge)
        · by_cases h2 : t - t₁ < len
          · simp only [T', h1, ↓reduceIte, h2, ↓reduceDIte] at hedge ⊢
            cases a with
            | none => simp at hedge
            | some p₁ =>
              rcases p₁ with ⟨c, x⟩
              cases b with
              | some _ => simp at hedge
              | none =>
                exact hseg_v ⟨t - t₁, h2⟩
          · simp only [T', h1, ↓reduceIte, h2, ↓reduceDIte]
      -- Verify Phase 1 at `t₁`.
      obtain ⟨hp1_root, hp1_u, hp1_e⟩ := unravel_phase1 A Pcopy (G.label v) Tcopy tcopy t₁ ht₁ T'
        (fun t ht ↦ by simp [T', ht])
        (fun t ht c ↦ by simp [T', ht])
        (fun t ht c x ↦ by simp [T', ht])
        (fun t ht c x y ↦ by simp [T', ht])
      -- Verify Phase 2 from `t₁` to `t₁ + len`.
      have hp2 := unravel_phase2 A Pcopy (G.label v) t₁ len starLab seg hseg_u T'
        (fun s hs c x ↦ by
          have h1 : ¬ (t₁ + s < t₁) := by omega
          simp only [T', h1, ↓reduceIte, Nat.add_sub_cancel_left, hs, ↓reduceDIte])
        (fun s ↦ by
          have h1 : ¬ (t₁ + s.val < t₁) := by omega
          simp only [T', h1, ↓reduceIte, Nat.add_sub_cancel_left, s.isLt, ↓reduceDIte, Fin.eta])
        (fun s c ↦ by
          have h1 : ¬ (t₁ + s.val < t₁) := by omega
          simp only [T', h1, ↓reduceIte, Nat.add_sub_cancel_left, s.isLt, ↓reduceDIte, Fin.eta])
        c₀_star
        (fun c ↦ by rw [hp1_u c]; exact (hrunPair c.1).symm)
        (fun c ↦ by rw [hp1_e c]; exact (hrunPair c.1).symm)
        (by rw [hp1_root, hinit_v])
      have hrun_end : (A.enrichedRun G' T' (t₁ + len)).node none = π := by
        rw [(hp2 len le_rfl).1, hseg_end]
      -- Check backward bisimilarity between `(G, v)` and `(G', none)`.
      have hbisimG' : BackwardBisimilar G v G' none := by
        refine unravel_bisimilar G v Pcopy (fun c ↦ eV.symm c.1.1.1)
          (fun c ↦ c.1.2.1) ?_ (fun c ↦ hbisimPair c.1)
        intro u hadj
        obtain ⟨ρ, hρΦ, hu⟩ := hbox u hadj
        let p₀ : PairIdx := ⟨(eV u, eΦ ⟨ρ, hρΦ⟩), by simpa using hadj, by simpa using hu⟩
        have hpos : 0 < m (eΦ.symm p₀.1.2) := hm_pos _
        exact ⟨⟨p₀, ⟨0, hpos⟩⟩, by simp [p₀]⟩
      -- Transport `(G', none)` into a canonical `PointedDigraph k`.
      obtain ⟨Pfinal, eFinal, hrootFinal⟩ := exists_pointedDigraph_iso G' none
      refine ⟨Pfinal, T'.mapIso eFinal, t₁ + len, ?_, T'.mapIso_isLossless eFinal hT'_loss, ?_⟩
      · refine backwardBisimilar_trans hbisimG' ?_
        rw [← hrootFinal]
        exact backwardBisimilar_of_iso eFinal none
      · rw [← hrootFinal, enrichedRun_mapIso A eFinal T' (t₁ + len) none, hrun_end]

/-! ### Proposition 5 (`prp:automata-to-logic`: `QLA ⊆ Σ₁`) -/

/-- Effective equivalence of `automatonToFormulaOfList A states` and `A` for any quasi-acyclic
lossless-asynchronous automaton `A` and exhaustive state list `states` (Proposition 5). -/
theorem automata_to_logic_of_list {k : ℕ} {Q : Type u} [Finite Q] [DecidableEq Q]
    {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic) (hloss : A.IsLosslessAsynchronous)
    {states : List Q} (hstates : ∀ q : Q, q ∈ states)
    {V : Type v} [Finite V] [Nonempty V] (G : LabeledDigraph k V) (v : V) :
    (automatonToFormulaOfList A states).Satisfies G v ↔ A.Accepts G v := by
  constructor
  · intro hsat
    let φ := automatonToFormulaOfList A states
    let tr := allTracesList A states
    obtain ⟨n, _, hne⟩ := φ.approximant_stabilizes G
    have hv_n : v ∈ φ.approximant G n 0 := by
      rw [hne]
      exact (φ.satisfies_iff_mem_lfp G v).mp hsat
    cases n with
    | zero =>
      rw [MuFormula.approximant_zero] at hv_n
      exact False.elim hv_n
    | succ j =>
      have hv_eqn : v ∈ (φ.eqns 0).eval G (φ.approximant G j) := by
        have h1 := φ.approximant_succ G j
        have h2 := MuFormula.operator_apply φ G (φ.approximant G j) 0
        rw [h1] at hv_n
        exact h2 ▸ hv_n
      obtain ⟨π, hπtr, hπacc, hv_π⟩ :=
        (eval_eqn_zero_iff hqa hstates G (φ.approximant G j) v).mp hv_eqn
      obtain ⟨P, T', t, hbisim, hT'loss, hrun⟩ :=
        approximant_traversable hqa hstates G j v π hπtr hv_π
      have hacc_under : A.AcceptsUnder P.digraph T' P.root := by
        rw [DistributedAutomaton.acceptsUnder_iff]
        refine ⟨t, ?_⟩
        rw [← A.enrichedRun_node_last P.digraph T' t P.root, hrun]
        exact hπacc
      have hacc_sync : A.Accepts P.digraph P.root :=
        ((A.isLosslessAsynchronous_iff_all_univ).mp hloss P.digraph T' hT'loss P.root).mp
          hacc_under
      exact (bisimulation_invariance A hbisim).mpr hacc_sync
  · exact accepts_imp_automatonToFormulaOfList_satisfies hqa hstates G v

/-- Proposition 5 (`prp:automata-to-logic`): for every quasi-acyclic lossless-asynchronous
distributed automaton `A`, `automatonToFormula A` is an effectively constructed equivalent formula
of the backward `μ`-fragment on all finite nonempty labeled digraphs. -/
theorem automata_to_logic {k : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q]
    {A : DistributedAutomaton k Q} (hqa : A.IsQuasiAcyclic) (hloss : A.IsLosslessAsynchronous)
    {V : Type v} [Finite V] [Nonempty V] (G : LabeledDigraph k V) (v : V) :
    (automatonToFormula A).Satisfies G v ↔ A.Accepts G v :=
  automata_to_logic_of_list hqa hloss (fun q ↦ Finset.mem_toList.mpr (Finset.mem_univ q)) G v

/-- Computable `Fin m` form of Proposition 5 (`prp:automata-to-logic`). -/
theorem automata_to_logic_fin {k m : ℕ} {A : DistributedAutomaton k (Fin m)}
    (hqa : A.IsQuasiAcyclic) (hloss : A.IsLosslessAsynchronous)
    {V : Type v} [Finite V] [Nonempty V] (G : LabeledDigraph k V) (v : V) :
    (automatonToFormulaFin A).Satisfies G v ↔ A.Accepts G v :=
  automata_to_logic_of_list hqa hloss List.mem_finRange G v

/-- Set-level inclusion `QLA ⊆ Σ₁` from Proposition 5 (`prp:automata-to-logic`). -/
theorem qla_subset_sigmaOne (k : ℕ) : QLA k ⊆ SigmaOne k := by
  intro P hP
  obtain ⟨m, A, hqa, hloss, rfl⟩ := mem_qla_iff.mp hP
  rw [mem_sigmaOne_iff]
  refine ⟨automatonToFormulaFin A, ?_⟩
  ext x
  refine Quotient.inductionOn x fun G ↦ ?_
  simp only [MuFormula.mem_defines_mk, DistributedAutomaton.mem_recognizes_mk]
  exact automata_to_logic_fin hqa hloss G.digraph G.root

end Papers.arxiv_1611_08554
