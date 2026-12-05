module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1610_04711.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Max-Min Allocation Rounding (Section 3)

This module formalizes Section 3 of Kumar and Lokshtanov (`arXiv:1610.04711`):

- **Lemma 1**: `exists_acyclic_allocation` — cycle-canceling transforms any
  bipartite edge-weight allocation `f` into an allocation `f'` preserving every vertex sum whose
  positive-weight subgraph $G_{f'}$ is a forest.
- **Lemma 2**: `exists_unsplitting_allocation` — rooting each tree of $G_{f'}$
  at $r \in A$ (or an arbitrary vertex of $A$ in other components meeting $A$) yields an
  unsplitting allocation $h$ satisfying capacities, preserving $w_a(r)$ at $r$, and losing at most
  $W - 1$ at every other customer $a \in A$, where $w_b(b) \le W$ for all $b \in B$.
-/

public section

namespace Papers.arxiv_1610_04711

section CycleCanceling

/-- For any walk `w` from `u` to `v`, the number of darts leaving `x` and entering `x` agree up to
the endpoints `u` and `v`. -/
private theorem walk_darts_countP_balance {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) (x : V) :
    w.darts.countP (fun d => decide (d.fst = x)) + (if x = v then 1 else 0) =
      w.darts.countP (fun d => decide (d.snd = x)) + (if x = u then 1 else 0) := by
  induction w with
  | nil => simp
  | @cons u₁ u₂ v₁ h w ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.countP_cons, decide_eq_true_eq]
    by_cases h1 : x = u₁ <;> by_cases h2 : x = u₂ <;> by_cases h3 : x = v₁ <;>
      simp_all [eq_comm]

/-- In any closed walk, every vertex has equal out-degree and in-degree among the walk's darts. -/
private theorem closedWalk_darts_countP_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (w : G.Walk v₀ v₀) (x : V) :
    w.darts.countP (fun d => decide (d.fst = x)) =
      w.darts.countP (fun d => decide (d.snd = x)) := by
  have h := walk_darts_countP_balance w x
  omega

/-- Every non-nil closed walk in a bipartite graph contains at least one `inr → inl` dart. -/
private theorem exists_inr_inl_dart_of_bipartite_closed {A B : Type*} {G : SimpleGraph (A ⊕ B)}
    (hBip : IsBipartiteOn G) {v₀ : A ⊕ B} (w : G.Walk v₀ v₀) (hne : w ≠ .nil) :
    ∃ d ∈ w.darts, ∃ b a, d.fst = .inr b ∧ d.snd = .inl a := by
  classical
  cases w with
  | nil => exact absurd rfl hne
  | @cons v₀ u₂ _ h w' =>
    cases v₀ with
    | inr b =>
      cases u₂ with
      | inl a => exact ⟨⟨(Sum.inr b, Sum.inl a), h⟩, by simp, b, a, rfl, rfl⟩
      | inr b' => exact absurd h (hBip.not_adj_inr b b')
    | inl a =>
      cases u₂ with
      | inl a' => exact absurd h (hBip.not_adj_inl a a')
      | inr b =>
        have hbal := closedWalk_darts_countP_eq (.cons h w') (.inl a)
        have hpos : 0 < (SimpleGraph.Walk.cons h w').darts.countP
            (fun d => decide (d.fst = .inl a)) := by
          simp
        rw [hbal, List.countP_pos_iff] at hpos
        obtain ⟨d, hd, hdsnd⟩ := hpos
        simp only [decide_eq_true_eq] at hdsnd
        cases hfst : d.fst with
        | inl a' =>
          have hadj := d.adj
          rw [hfst, hdsnd] at hadj
          exact absurd hadj (hBip.not_adj_inl a' a)
        | inr b' =>
          exact ⟨d, hd, b', a, hfst, hdsnd⟩

/-- Cardinality of the positive support of an edge weight function. -/
private noncomputable def supportCard {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : A × B => 0 < f p.1 p.2).card

/-- Shifting a nonnegative function by `-c` on `S_neg` and `+c` on `S_pos` preserves the total sum
whenever `S_pos` and `S_neg` are disjoint of equal cardinality and `c ≤ g x` on `S_neg`. -/
private theorem sum_shift_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) (Spos Sneg : Finset ι) (c : ℕ)
    (hdisj : Disjoint Spos Sneg) (hcard : Spos.card = Sneg.card)
    (hle : ∀ x ∈ Sneg, c ≤ g x) :
    ∑ x : ι, (if x ∈ Sneg then g x - c else if x ∈ Spos then g x + c else g x) =
      ∑ x : ι, g x := by
  have hcast : ∀ x : ι,
      ((if x ∈ Sneg then g x - c else if x ∈ Spos then g x + c else g x : ℕ) : ℤ) =
        (g x : ℤ) + (if x ∈ Spos then (c : ℤ) else 0) - (if x ∈ Sneg then (c : ℤ) else 0) := by
    intro x
    by_cases hneg : x ∈ Sneg
    · have hnotpos : x ∉ Spos := Finset.disjoint_right.mp hdisj hneg
      have hcx : c ≤ g x := hle x hneg
      simp only [hneg, hnotpos, ↓reduceIte]
      omega
    · by_cases hpos : x ∈ Spos
      · simp only [hneg, hpos, ↓reduceIte]
        omega
      · simp only [hneg, hpos, ↓reduceIte]
        omega
  have hite : ∀ S : Finset ι, (∑ x : ι, if x ∈ S then (c : ℤ) else 0) = (S.card : ℤ) * c := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hz : (∑ x : ι,
      ((if x ∈ Sneg then g x - c else if x ∈ Spos then g x + c else g x : ℕ) : ℤ)) =
      ∑ x : ι, (g x : ℤ) := by
    simp_rw [hcast, Finset.sum_sub_distrib, Finset.sum_add_distrib, hite, hcard]
    ring
  exact_mod_cast hz

/-- One cycle-canceling step on a bipartite edge weight function whose support graph has a cycle. -/
private theorem exists_cycle_cancel_step {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} {f : A → B → ℕ}
    (hf : IsEdgeWeight G f) (hcyc : ¬ (supportGraph f).IsAcyclic) :
    ∃ f' : A → B → ℕ,
      IsEdgeWeight G f' ∧
      (∀ a, ∑ b, f' a b = ∑ b, f a b) ∧
      (∀ b, ∑ a, f' a b = ∑ a, f a b) ∧
      supportCard f' < supportCard f := by
  classical
  obtain ⟨v₀, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hcyc
  have hBip : IsBipartiteOn (supportGraph f) := isBipartiteOn_supportGraph f
  have hEdgesNodup : p.edges.Nodup := hp.edges_nodup
  have hDartsNodup : p.darts.Nodup := List.Nodup.of_map _ hEdgesNodup
  let posE : Finset (A × B) :=
    Finset.univ.filter fun q => ∃ d ∈ p.darts, d.fst = .inl q.1 ∧ d.snd = .inr q.2
  let negE : Finset (A × B) :=
    Finset.univ.filter fun q => ∃ d ∈ p.darts, d.fst = .inr q.2 ∧ d.snd = .inl q.1
  have hDisj : Disjoint posE negE := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hpos hneg
    simp only [posE, negE, Finset.mem_filter, Finset.mem_univ, true_and] at hpos hneg
    obtain ⟨d₁, hd₁, h1f, h1s⟩ := hpos
    obtain ⟨d₂, hd₂, h2f, h2s⟩ := hneg
    have hne : d₁ ≠ d₂ := by
      intro heq
      subst heq
      rw [h1f] at h2f
      exact Sum.inl_ne_inr h2f
    have hedge : d₁.edge = d₂.edge := by
      simp only [SimpleGraph.Dart.edge, h1f, h1s, h2f, h2s, Sym2.eq_swap]
    have hnodup_map : (p.darts.map SimpleGraph.Dart.edge).Nodup := hEdgesNodup
    obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hd₁
    obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hd₂
    have hi_ne : i₁ ≠ i₂ := by
      intro heq
      subst heq
      exact hne (hget₁.symm.trans hget₂)
    have hlen : (p.darts.map SimpleGraph.Dart.edge).length = p.darts.length := List.length_map _
    have hinj := List.nodup_iff_injective_getElem.mp hnodup_map
    have heq_fin : (⟨i₁, hlen ▸ hi₁⟩ : Fin (p.darts.map SimpleGraph.Dart.edge).length) =
        ⟨i₂, hlen ▸ hi₂⟩ :=
      hinj (by simp [hget₁, hget₂, hedge])
    exact hi_ne (congrArg Fin.val heq_fin)
  have hPos_supp : ∀ q ∈ posE, 0 < f q.1 q.2 := by
    rintro ⟨a, b⟩ hq
    simp only [posE, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨d, _, hf', hs'⟩ := hq
    have hadj := d.adj
    rw [hf', hs'] at hadj
    exact hadj
  have hNeg_supp : ∀ q ∈ negE, 0 < f q.1 q.2 := by
    rintro ⟨a, b⟩ hq
    simp only [negE, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨d, _, hf', hs'⟩ := hq
    have hadj := d.adj
    rw [hf', hs'] at hadj
    exact hadj
  have hNeg_nonempty : negE.Nonempty := by
    obtain ⟨d, hd, b, a, hf', hs'⟩ := exists_inr_inl_dart_of_bipartite_closed hBip p hp.ne_nil
    exact ⟨(a, b), by
      simp only [negE, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d, hd, hf', hs'⟩⟩
  obtain ⟨q₀, hq₀, hq₀_min⟩ := Finset.exists_min_image negE (fun q => f q.1 q.2) hNeg_nonempty
  set c := f q₀.1 q₀.2
  have hc_pos : 0 < c := hNeg_supp q₀ hq₀
  let f' : A → B → ℕ := fun a b =>
    if (a, b) ∈ negE then f a b - c
    else if (a, b) ∈ posE then f a b + c
    else f a b
  have hA_bal : ∀ a : A,
      (Finset.univ.filter fun b : B => (a, b) ∈ posE).card =
      (Finset.univ.filter fun b : B => (a, b) ∈ negE).card := by
    intro a
    have hpos_eq : (Finset.univ.filter fun b : B => (a, b) ∈ posE).card =
        p.darts.countP (fun d => decide (d.fst = .inl a)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hDartsNodup.filter _)]
      refine Finset.card_bij
        (fun b hb => (⟨(.inl a, .inr b), hPos_supp (a, b) (Finset.mem_filter.mp hb).2⟩ :
          (supportGraph f).Dart))
        (fun b hb => ?_) (fun b₁ _ b₂ _ heq => ?_) (fun d hd => ?_)
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        obtain ⟨d, hd, hf', hs'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
        have hd_eq : d = ⟨(.inl a, .inr b), hPos_supp (a, b) (Finset.mem_filter.mp hb).2⟩ := by
          ext <;> simp [hf', hs']
        exact ⟨hd_eq ▸ hd, trivial⟩
      · have := congrArg (fun d : (supportGraph f).Dart => d.snd) heq
        exact Sum.inr.inj this
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hd
        cases hsnd : d.snd with
        | inl a' =>
          have hadj := d.adj
          rw [hd.2, hsnd] at hadj
          exact absurd hadj (hBip.not_adj_inl a a')
        | inr b =>
          refine ⟨b, ?_, ?_⟩
          · simp only [posE, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨d, hd.1, hd.2, hsnd⟩
          · ext <;> simp [hd.2, hsnd]
    have hneg_eq : (Finset.univ.filter fun b : B => (a, b) ∈ negE).card =
        p.darts.countP (fun d => decide (d.snd = .inl a)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hDartsNodup.filter _)]
      refine Finset.card_bij
        (fun b hb => (⟨(.inr b, .inl a), hNeg_supp (a, b) (Finset.mem_filter.mp hb).2⟩ :
          (supportGraph f).Dart))
        (fun b hb => ?_) (fun b₁ _ b₂ _ heq => ?_) (fun d hd => ?_)
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        obtain ⟨d, hd, hf', hs'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
        have hd_eq : d = ⟨(.inr b, .inl a), hNeg_supp (a, b) (Finset.mem_filter.mp hb).2⟩ := by
          ext <;> simp [hf', hs']
        exact ⟨hd_eq ▸ hd, trivial⟩
      · have := congrArg (fun d : (supportGraph f).Dart => d.fst) heq
        exact Sum.inr.inj this
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hd
        cases hfst : d.fst with
        | inl a' =>
          have hadj := d.adj
          rw [hfst, hd.2] at hadj
          exact absurd hadj (hBip.not_adj_inl a' a)
        | inr b =>
          refine ⟨b, ?_, ?_⟩
          · simp only [negE, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨d, hd.1, hfst, hd.2⟩
          · ext <;> simp [hfst, hd.2]
    rw [hpos_eq, hneg_eq, closedWalk_darts_countP_eq p (.inl a)]
  have hB_bal : ∀ b : B,
      (Finset.univ.filter fun a : A => (a, b) ∈ posE).card =
      (Finset.univ.filter fun a : A => (a, b) ∈ negE).card := by
    intro b
    have hpos_eq : (Finset.univ.filter fun a : A => (a, b) ∈ posE).card =
        p.darts.countP (fun d => decide (d.snd = .inr b)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hDartsNodup.filter _)]
      refine Finset.card_bij
        (fun a ha => (⟨(.inl a, .inr b), hPos_supp (a, b) (Finset.mem_filter.mp ha).2⟩ :
          (supportGraph f).Dart))
        (fun a ha => ?_) (fun a₁ _ a₂ _ heq => ?_) (fun d hd => ?_)
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        obtain ⟨d, hd, hf', hs'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
        have hd_eq : d = ⟨(.inl a, .inr b), hPos_supp (a, b) (Finset.mem_filter.mp ha).2⟩ := by
          ext <;> simp [hf', hs']
        exact ⟨hd_eq ▸ hd, trivial⟩
      · have := congrArg (fun d : (supportGraph f).Dart => d.fst) heq
        exact Sum.inl.inj this
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hd
        cases hfst : d.fst with
        | inr b' =>
          have hadj := d.adj
          rw [hfst, hd.2] at hadj
          exact absurd hadj (hBip.not_adj_inr b' b)
        | inl a =>
          refine ⟨a, ?_, ?_⟩
          · simp only [posE, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨d, hd.1, hfst, hd.2⟩
          · ext <;> simp [hfst, hd.2]
    have hneg_eq : (Finset.univ.filter fun a : A => (a, b) ∈ negE).card =
        p.darts.countP (fun d => decide (d.fst = .inr b)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hDartsNodup.filter _)]
      refine Finset.card_bij
        (fun a ha => (⟨(.inr b, .inl a), hNeg_supp (a, b) (Finset.mem_filter.mp ha).2⟩ :
          (supportGraph f).Dart))
        (fun a ha => ?_) (fun a₁ _ a₂ _ heq => ?_) (fun d hd => ?_)
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        obtain ⟨d, hd, hf', hs'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
        have hd_eq : d = ⟨(.inr b, .inl a), hNeg_supp (a, b) (Finset.mem_filter.mp ha).2⟩ := by
          ext <;> simp [hf', hs']
        exact ⟨hd_eq ▸ hd, trivial⟩
      · have := congrArg (fun d : (supportGraph f).Dart => d.snd) heq
        exact Sum.inl.inj this
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hd
        cases hsnd : d.snd with
        | inr b' =>
          have hadj := d.adj
          rw [hd.2, hsnd] at hadj
          exact absurd hadj (hBip.not_adj_inr b b')
        | inl a =>
          refine ⟨a, ?_, ?_⟩
          · simp only [negE, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨d, hd.1, hd.2, hsnd⟩
          · ext <;> simp [hd.2, hsnd]
    rw [hpos_eq, hneg_eq, closedWalk_darts_countP_eq p (.inr b)]
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · rw [isEdgeWeight_iff]
    intro a b hna
    have h0 : f a b = 0 := isEdgeWeight_iff.mp hf a b hna
    have hnotneg : (a, b) ∉ negE := fun h => by
      have hpos : 0 < f a b := hNeg_supp (a, b) h
      omega
    have hnotpos : (a, b) ∉ posE := fun h => by
      have hpos : 0 < f a b := hPos_supp (a, b) h
      omega
    simp [f', hnotneg, hnotpos, h0]
  · intro a
    have hdisjA : Disjoint (Finset.univ.filter fun b : B => (a, b) ∈ posE)
        (Finset.univ.filter fun b : B => (a, b) ∈ negE) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    simpa [f'] using sum_shift_eq (fun b => f a b)
      (Finset.univ.filter fun b : B => (a, b) ∈ posE)
      (Finset.univ.filter fun b : B => (a, b) ∈ negE) c hdisjA (hA_bal a)
      (fun b hb => hq₀_min (a, b) (Finset.mem_filter.mp hb).2)
  · intro b
    have hdisjB : Disjoint (Finset.univ.filter fun a : A => (a, b) ∈ posE)
        (Finset.univ.filter fun a : A => (a, b) ∈ negE) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    simpa [f'] using sum_shift_eq (fun a => f a b)
      (Finset.univ.filter fun a : A => (a, b) ∈ posE)
      (Finset.univ.filter fun a : A => (a, b) ∈ negE) c hdisjB (hB_bal b)
      (fun a ha => hq₀_min (a, b) (Finset.mem_filter.mp ha).2)
  · simp only [supportCard]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      by_cases hneg : q ∈ negE
      · exact hNeg_supp q hneg
      · by_cases hpos : q ∈ posE
        · exact hPos_supp q hpos
        · simpa [f', hneg, hpos] using hq
    · intro heq
      have hmem : q₀ ∈ Finset.univ.filter fun q : A × B => 0 < f q.1 q.2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc_pos
      rw [← heq] at hmem
      simp [f', hq₀, c] at hmem

/-- **Lemma 1 (`\label{forrest}`, `main.tex:162-166`)**: Given any bipartite edge-weight allocation
`f` satisfying capacity constraints `w_b` and demand constraints `w_a`, there exists an allocation
`f'` preserving all vertex sums (and hence satisfying `w_b` and `w_a`) whose positive-weight
subgraph `supportGraph f'` is acyclic (a forest). -/
theorem exists_acyclic_allocation {A B : Type*} [Finite A] [Finite B]
    {G : SimpleGraph (A ⊕ B)} {w_a : A → ℕ} {w_b : B → ℕ}
    {f : A → B → ℕ} (hf : IsEdgeWeight G f)
    (hcap : SatisfiesCapacity w_b f) (hdem : SatisfiesDemand w_a f) :
    ∃ f' : A → B → ℕ,
      IsEdgeWeight G f' ∧
      SatisfiesCapacity w_b f' ∧
      SatisfiesDemand w_a f' ∧
      (∀ a, ∑ᶠ b, f' a b = ∑ᶠ b, f a b) ∧
      (∀ b, ∑ᶠ a, f' a b = ∑ᶠ a, f a b) ∧
      (supportGraph f').IsAcyclic := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hmain : ∀ n : ℕ, ∀ f : A → B → ℕ, supportCard f ≤ n → IsEdgeWeight G f →
      ∃ f' : A → B → ℕ,
        IsEdgeWeight G f' ∧
        (∀ a, ∑ b, f' a b = ∑ b, f a b) ∧
        (∀ b, ∑ a, f' a b = ∑ a, f a b) ∧
        (supportGraph f').IsAcyclic := by
    intro n
    induction n with
    | zero =>
      intro f hcard hf'
      refine ⟨f, hf', fun _ => rfl, fun _ => rfl, ?_⟩
      by_contra hcyc
      obtain ⟨_, _, _, _, hlt⟩ := exists_cycle_cancel_step hf' hcyc
      omega
    | succ n ih =>
      intro f hcard hf'
      by_cases hacyc : (supportGraph f).IsAcyclic
      · exact ⟨f, hf', fun _ => rfl, fun _ => rfl, hacyc⟩
      · obtain ⟨f₁, hf₁, hrow₁, hcol₁, hlt⟩ := exists_cycle_cancel_step hf' hacyc
        obtain ⟨f₂, hf₂, hrow₂, hcol₂, hacyc₂⟩ := ih f₁ (by omega) hf₁
        exact ⟨f₂, hf₂, fun a => (hrow₂ a).trans (hrow₁ a),
          fun b => (hcol₂ b).trans (hcol₁ b), hacyc₂⟩
  obtain ⟨f', hf', hrow, hcol, hacyc⟩ := hmain (supportCard f) f le_rfl hf
  refine ⟨f', hf', ?_, ?_, ?_, ?_, hacyc⟩
  · rw [satisfiesCapacity_iff] at hcap ⊢
    intro b
    rw [hcol b]
    exact hcap b
  · rw [satisfiesDemand_iff] at hdem ⊢
    intro a
    rw [hrow a]
    exact hdem a
  · intro a
    simp only [finsum_eq_sum_of_fintype]
    exact hrow a
  · intro b
    simp only [finsum_eq_sum_of_fintype]
    exact hcol b

end CycleCanceling

section TreeRounding

/-- In an acyclic graph, if `x` is adjacent to `y` and closer to `r` than `y`, then `x` is the
unique penultimate vertex of the shortest (and unique) path from `r` to `y`. -/
private theorem acyclic_parent_unique {V : Type*} {H : SimpleGraph V} (hAcyc : H.IsAcyclic)
    {r x₁ x₂ y : V} (hreach : H.Reachable r y)
    (h1 : H.Adj x₁ y ∧ H.dist r x₁ < H.dist r y)
    (h2 : H.Adj x₂ y ∧ H.dist r x₂ < H.dist r y) : x₁ = x₂ := by
  classical
  have key : ∀ x, H.Adj x y → H.dist r x < H.dist r y →
      ∀ p : H.Walk r y, p.IsPath → x = p.penultimate := by
    intro x hadj hlt p hp
    have hrx : H.Reachable r x := hreach.trans hadj.symm.reachable
    obtain ⟨q, hqlen⟩ := hrx.exists_walk_length_eq_dist
    have hqpath : q.IsPath := q.isPath_of_length_eq_dist hqlen
    have hy_not_mem : y ∉ q.support := by
      intro hymem
      have hle := H.dist_le (q.takeUntil y hymem)
      have hlen : (q.takeUntil y hymem).length ≤ q.length :=
        SimpleGraph.Walk.length_takeUntil_le_length _ _
      omega
    have hcat : (q.concat hadj).IsPath := by
      rw [SimpleGraph.Walk.isPath_concat]
      exact ⟨hqpath, hy_not_mem⟩
    have hpeq : q.concat hadj = p := by
      have : Subsingleton (H.Path r y) := hAcyc.subsingleton_path r y
      exact congrArg Subtype.val (Subsingleton.elim ⟨q.concat hadj, hcat⟩ ⟨p, hp⟩)
    rw [← hpeq]
    simp [SimpleGraph.Walk.penultimate_concat]
  obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
  have hp : p.IsPath := p.isPath_of_length_eq_dist hplen
  exact (key x₁ h1.1 h1.2 p hp).trans (key x₂ h2.1 h2.2 p hp).symm

/-- Every vertex distinct from the root `r` of its connected component has a neighbor strictly
closer to `r`. -/
private theorem exists_parent_of_ne_root {V : Type*} {H : SimpleGraph V}
    {r y : V} (hreach : H.Reachable r y) (hne : y ≠ r) :
    ∃ x : V, H.Adj x y ∧ H.dist r x < H.dist r y := by
  obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
  have hlen_rev : p.reverse.length = H.dist r y := by
    rw [SimpleGraph.Walk.length_reverse, hplen]
  generalize hq : p.reverse = q at hlen_rev
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ x _ hadj q' =>
    refine ⟨x, hadj.symm, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hlen_rev
    have hqdist : H.dist r x ≤ q'.reverse.length := H.dist_le q'.reverse
    rw [SimpleGraph.Walk.length_reverse] at hqdist
    omega

/-- **Lemma 2 (`\label{stars}`, `main.tex:178-180`)**: Given a bipartite graph `G`, demands `w_a`,
capacities `w_b` bounded above by `W`, a feasible allocation `f`, and a distinguished customer
`r : A`, there exists an unsplitting allocation `h` satisfying capacities `w_b`, satisfying
`w_a a - (W - 1)` for every `a : A`, and satisfying `w_a r` for `r`. -/
theorem exists_unsplitting_allocation {A B : Type*} [Finite A] [Finite B]
    {G : SimpleGraph (A ⊕ B)} {w_a : A → ℕ} {w_b : B → ℕ}
    {W : ℕ} (hW : ∀ b : B, w_b b ≤ W)
    {f : A → B → ℕ} (hf : IsEdgeWeight G f)
    (hcap : SatisfiesCapacity w_b f) (hdem : SatisfiesDemand w_a f) (r : A) :
    ∃ h : A → B → ℕ,
      IsEdgeWeight G h ∧
      IsUnsplitting h ∧
      SatisfiesCapacity w_b h ∧
      SatisfiesDemand (fun a => w_a a - (W - 1)) h ∧
      w_a r ≤ ∑ᶠ b : B, h r b := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨f', hf', hcap', hdem', -, -, hAcyc⟩ := exists_acyclic_allocation hf hcap hdem
  set H := supportGraph f'
  have hBip : IsBipartiteOn H := isBipartiteOn_supportGraph f'
  have hcap'_sum : ∀ b : B, ∑ a : A, f' a b ≤ w_b b := satisfiesCapacity_iff.mp hcap'
  have hdem'_sum : ∀ a : A, w_a a ≤ ∑ b : B, f' a b := satisfiesDemand_iff.mp hdem'
  let root : H.ConnectedComponent → A ⊕ B := fun c =>
    if H.connectedComponentMk (.inl r) = c then .inl r
    else if h : ∃ a : A, H.connectedComponentMk (.inl a) = c then .inl (Classical.choose h)
    else c.out
  have hroot_mk : ∀ c : H.ConnectedComponent, H.connectedComponentMk (root c) = c := by
    intro c
    simp only [root]
    split_ifs with h1 h2
    · exact h1
    · exact Classical.choose_spec h2
    · exact Quot.out_eq c
  let ρ : A ⊕ B → A ⊕ B := fun v => root (H.connectedComponentMk v)
  have hρ_reach : ∀ v, H.Reachable (ρ v) v := fun v =>
    SimpleGraph.ConnectedComponent.exact (hroot_mk (H.connectedComponentMk v))
  have hρ_adj : ∀ {u v}, H.Adj u v → ρ u = ρ v := by
    intro u v hadj
    simp only [ρ, SimpleGraph.ConnectedComponent.sound hadj.reachable]
  have hρ_r : ρ (.inl r) = .inl r := by
    simp [ρ, root]
  have hρ_isLeft_of_A : ∀ a : A, ∃ a₀ : A, ρ (.inl a) = .inl a₀ := by
    intro a
    simp only [ρ, root]
    split_ifs with h1 h2
    · exact ⟨r, rfl⟩
    · exact ⟨Classical.choose h2, rfl⟩
    · exact absurd ⟨a, rfl⟩ h2
  let isParent : A ⊕ B → A ⊕ B → Prop := fun x y => H.Adj x y ∧ H.dist (ρ y) x < H.dist (ρ y) y
  have hParent_unique : ∀ {x₁ x₂ y}, isParent x₁ y → isParent x₂ y → x₁ = x₂ :=
    fun h1 h2 => acyclic_parent_unique hAcyc (hρ_reach _) h1 h2
  have hEdge_orient : ∀ {x y}, H.Adj x y → isParent x y ∨ isParent y x := by
    intro x y hadj
    have hρeq : ρ x = ρ y := hρ_adj hadj
    rcases hAcyc.dist_eq_dist_add_one_of_adj_of_reachable (ρ y) hadj
        (hρeq ▸ hρ_reach x) with h | h
    · right
      refine ⟨hadj.symm, ?_⟩
      rw [hρeq]
      omega
    · left
      exact ⟨hadj, by omega⟩
  let h : A → B → ℕ := fun a b => if isParent (.inl a) (.inr b) then w_b b else 0
  have hf'_le_wb : ∀ a b, f' a b ≤ w_b b := fun a b =>
    (Finset.single_le_sum (fun x _ => Nat.zero_le (f' x b)) (Finset.mem_univ a)).trans
      (hcap'_sum b)
  have hroot_dem : ∀ a : A, ρ (.inl a) = .inl a → w_a a ≤ ∑ b : B, h a b := by
    intro a hroot_a
    refine (hdem'_sum a).trans (Finset.sum_le_sum fun b _ => ?_)
    by_cases hpos : 0 < f' a b
    · have hadj : H.Adj (.inl a) (.inr b) := hpos
      have hpar : isParent (.inl a) (.inr b) := by
        rcases hEdge_orient hadj with hp | hp
        · exact hp
        · exfalso
          have h0 : H.dist (ρ (.inl a)) (.inl a) = 0 := by rw [hroot_a, SimpleGraph.dist_self]
          have := hp.2
          omega
      simp only [h, hpar, ↓reduceIte]
      exact hf'_le_wb a b
    · have h0 : f' a b = 0 := by omega
      rw [h0]
      exact Nat.zero_le _
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isEdgeWeight_iff]
    intro a b hna
    have hnotpar : ¬ isParent (.inl a) (.inr b) := by
      intro hp
      have hpos : 0 < f' a b := hp.1
      have h0 := isEdgeWeight_iff.mp hf' a b hna
      omega
    simp [h, hnotpar]
  · rw [isUnsplitting_iff]
    intro b a₁ a₂ h1 h2
    have hp1 : isParent (.inl a₁) (.inr b) := by
      by_contra hnp
      simp [h, hnp] at h1
    have hp2 : isParent (.inl a₂) (.inr b) := by
      by_contra hnp
      simp [h, hnp] at h2
    exact Sum.inl.inj (hParent_unique hp1 hp2)
  · rw [satisfiesCapacity_iff]
    intro b
    by_cases hex : ∃ a : A, isParent (.inl a) (.inr b)
    · obtain ⟨a₀, ha₀⟩ := hex
      have hsum : ∑ a : A, h a b = h a₀ b := by
        refine Finset.sum_eq_single a₀ (fun a _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
        have hnp : ¬ isParent (.inl a) (.inr b) := fun hp =>
          hne (Sum.inl.inj (hParent_unique hp ha₀))
        simp [h, hnp]
      rw [hsum]
      simp [h, ha₀]
    · push Not at hex
      have hsum : ∑ a : A, h a b = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [h, hex a]
      rw [hsum]
      exact Nat.zero_le _
  · rw [satisfiesDemand_iff]
    intro a
    by_cases hroot_a : ρ (.inl a) = .inl a
    · exact (Nat.sub_le _ _).trans (hroot_dem a hroot_a)
    · obtain ⟨vstar, hvstar_adj, hvstar_lt⟩ :=
        exists_parent_of_ne_root (hρ_reach (.inl a)) (Ne.symm hroot_a)
      cases vstar with
      | inl a' => exact absurd hvstar_adj (hBip.not_adj_inl a' a)
      | inr bstar =>
        have hpar_a : isParent (.inr bstar) (.inl a) := ⟨hvstar_adj, hvstar_lt⟩
        have hρ_eq : ρ (.inr bstar) = ρ (.inl a) := hρ_adj hvstar_adj
        obtain ⟨a₀, ha₀⟩ := hρ_isLeft_of_A a
        have hbstar_ne : (.inr bstar : A ⊕ B) ≠ ρ (.inr bstar) := by
          rw [hρ_eq, ha₀]
          exact Sum.inr_ne_inl
        obtain ⟨ustar, hustar_adj, hustar_lt⟩ :=
          exists_parent_of_ne_root (hρ_reach (.inr bstar)) hbstar_ne
        cases ustar with
        | inr b' => exact absurd hustar_adj (hBip.not_adj_inr b' bstar)
        | inl astar =>
          have hne_aa : astar ≠ a := by
            intro heq
            subst heq
            rw [hρ_eq] at hustar_lt
            omega
          have hpos_astar : 0 < f' astar bstar := hustar_adj
          have hpos_a : 0 < f' a bstar := hvstar_adj
          have hpair_le : f' astar bstar + f' a bstar ≤ w_b bstar := by
            have hsub : ({astar, a} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => f' x bstar) hsub
              (fun x _ _ => Nat.zero_le (f' x bstar))
            rw [Finset.sum_pair hne_aa] at hsum_le
            exact hsum_le.trans (hcap'_sum bstar)
          have hloss : f' a bstar ≤ W - 1 := by
            have := hW bstar
            omega
          have hother : ∀ b : B, b ≠ bstar → f' a b ≤ h a b := by
            intro b hne
            by_cases hpos : 0 < f' a b
            · have hadj : H.Adj (.inl a) (.inr b) := hpos
              have hpar : isParent (.inl a) (.inr b) := by
                rcases hEdge_orient hadj with hp | hp
                · exact hp
                · exfalso
                  exact hne (Sum.inr.inj (hParent_unique hp hpar_a))
              simp only [h, hpar, ↓reduceIte]
              exact hf'_le_wb a b
            · have h0 : f' a b = 0 := by omega
              rw [h0]
              exact Nat.zero_le _
          have hsum_erase : ∑ b ∈ Finset.univ.erase bstar, f' a b ≤ ∑ b : B, h a b :=
            (Finset.sum_le_sum fun b hb => hother b (Finset.ne_of_mem_erase hb)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => Nat.zero_le _))
          have hsplit : ∑ b ∈ Finset.univ.erase bstar, f' a b + f' a bstar = ∑ b : B, f' a b :=
            Finset.sum_erase_add Finset.univ (fun b => f' a b) (Finset.mem_univ bstar)
          have hda := hdem'_sum a
          omega
  · rw [finsum_eq_sum_of_fintype]
    exact hroot_dem r hρ_r

end TreeRounding

end Papers.arxiv_1610_04711
