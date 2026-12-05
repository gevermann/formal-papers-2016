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

public import Papers.arxiv_1602_00912.EmptinessGameComplete

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Section 6: Finite Non-Emptiness Parity Game Equivalence and Finite Model Property

Proves the soundness direction (`emptinessGame_sound`) and combines it with
`EmptinessGameComplete.emptinessGame_complete` to establish Section 6 Proposition
(`main.tex:695-698`): non-emptiness of a finite alternating parity tree automaton `A` (and
satisfiability of a modal $\mu$-calculus formula `φ`) reduces to solving the finite parity game
`emptinessGame A` built via Piterman determinization of `badBranchNBA A`.

Because `emptinessGame_sound` constructs a Kripke model directly on the finite carrier
`EmptinessVert n` from a memoryless winning strategy, this immediately yields the Finite Model
Property for both alternating parity tree automata and the modal $\mu$-calculus.

## Main results

- `emptinessGame_sound`: a Player-0 winning strategy on `emptinessGame A` yields a finite pointed
  Kripke model on `EmptinessVert n` accepted by `A`.
- `ata_nonEmpty_iff_wins_emptinessGame`: Section 6 Proposition (`main.tex:695-698`) for `Fin n`
  ATAs over arbitrary state universe `Type u`.
- `ata_emptiness_reducible_to_finite_parityGame`: Section 6 Proposition (`main.tex:695-698`) for
  arbitrary `[Fintype Q]` ATAs.
- `ata_finite_model_property`: finite model property for alternating parity tree automata.
- `muSatisfiability_iff_wins_emptinessGame`: modal $\mu$-calculus satisfiability via
  `emptinessGame (muToATA φ).toATA`.
- `muFormula_finite_model_property`: finite model property for the modal $\mu$-calculus.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Part 1: Soundness (`Player 0 Wins → Finite Model on EmptinessVert n`) -/

/-- Soundness of `emptinessGame A`: if Player 0 wins `emptinessGame A` from `emptinessInit A`, then
`A` accepts a finite pointed transition system on `EmptinessVert n`. -/
theorem emptinessGame_sound {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n))
    (hwin : PlayerWinsOn (emptinessGame A).toGame .zero {emptinessInit A}) :
    ∃ ks : PointedTransitionSystem P (EmptinessVert n), ks ∈ A.language (EmptinessVert n) := by
  classical
  -- Step 1: Extract a memoryless winning strategy `σ` for Player 0 on `emptinessGame A`.
  obtain ⟨σ, hσS, hσW⟩ := (playerWinsOn_iff_memoryless_of_bdd (emptinessGame A)
    (emptinessGame_priority_le A) .zero (emptinessInit A)).mp hwin
  let SigmaReach (v : EmptinessVert n) : Prop :=
    ∃ hist, IsConformPrefix (emptinessGame A).arena .zero σ.toStrategy {emptinessInit A} hist v
  have hSR_init : SigmaReach (emptinessInit A) := ⟨[], by simp [isConformPrefix_iff]⟩
  have hSR_p0 : ∀ T S_set prio, SigmaReach (.p0 T S_set prio) →
      ∃ c : LocalChoice n,
        σ (.p0 T S_set prio) = some (.p1 T S_set c) ∧
        isValidLocal A S_set c = true ∧
        SigmaReach (.p1 T S_set c) := by
    intro T S_set prio ⟨hist, hp⟩
    have hnd : ¬ (emptinessGame A).arena.IsDeadEnd (.p0 T S_set prio) := fun hdead => by
      have hp' := hp
      rw [isConformPrefix_iff] at hp'
      let π : Play (emptinessGame A).toGame.arena :=
        Play.finite (hist ++ [.p0 T S_set prio]) (by simp) hp'.2.1
          (by simpa [List.getLast_append_singleton] using hdead)
      have hw := hσW π
        (by change (hist ++ [EmptinessVert.p0 T S_set prio]).head (by simp) ∈ {emptinessInit A}
            rw [List.head_eq_getElem_zero]; exact hp'.1)
        hp'.2.2
      have hw' :
          (emptinessGame A).arena.owner ((hist ++ [EmptinessVert.p0 T S_set prio]).getLast
            (by simp)) = .one := hw
      rw [List.getLast_append_singleton] at hw'; cases hw'
    obtain ⟨v', hv', hedge⟩ := hσS hist (.p0 T S_set prio) hp rfl hnd
    cases v' with
    | p0 _ _ _ => exact False.elim hedge
    | p1 T' S' c =>
      rcases hedge with ⟨hT, hS, hval⟩
      subst T'; subst S'
      have hed : (emptinessGame A).arena.edge (.p0 T S_set prio) (.p1 T S_set c) :=
        ⟨rfl, rfl, hval⟩
      refine ⟨c, hv', hval, hist ++ [.p0 T S_set prio],
        isConformPrefix_extend hp hed (fun _ => hv')⟩
  have hSR_p1_step : ∀ T S_set c d, SigmaReach (.p1 T S_set c) →
      d ∈ reachLocal A c S_set → isDiamond A d = true →
      SigmaReach (emptinessStepP0 A T S_set c d) := by
    intro T S_set c d ⟨hist, hp⟩ hd_mem hd_dia
    have hed : (emptinessGame A).arena.edge (.p1 T S_set c) (emptinessStepP0 A T S_set c d) :=
      ⟨d, hd_mem, hd_dia, rfl⟩
    exact ⟨hist ++ [.p1 T S_set c],
      isConformPrefix_extend hp hed (fun ho => by simp at ho)⟩
  -- Step 2: Build the finite Kripke transition system `K` on `EmptinessVert n`.
  let choiceOf (v : EmptinessVert n) : LocalChoice n :=
    match σ v with
    | some (.p1 _ _ c) => c
    | _ => (fun _ => false, fun _ => false)
  let K : TransitionSystem P (EmptinessVert n) :=
    { rel := fun v v' =>
        match v with
        | .p0 T S_set _ =>
            ∃ d ∈ reachLocal A (choiceOf v) S_set,
              isDiamond A d = true ∧ v' = emptinessStepP0 A T S_set (choiceOf v) d
        | .p1 _ _ _ => False
      label := fun v => { p | ∃ q : Fin n, propOf A q = some p ∧ (choiceOf v).1 q = true } }
  -- Step 3: Build Player 0's memoryless winning strategy `τ` on `A.acceptanceGame K`.
  let τ : MemorylessStrategy (Fin n × EmptinessVert n) := fun (q, v) =>
    match A.trans q with
    | .state q' => some (q', v)
    | .or q₁ q₂ => some (if (choiceOf v).2 q then q₂ else q₁, v)
    | .diamond qd =>
        match v with
        | .p0 T S_set _ => some (qd, emptinessStepP0 A T S_set (choiceOf v) q)
        | .p1 _ _ _ => none
    | _ => none
  let GoodPos (p : Fin n × EmptinessVert n) : Prop :=
    ∃ T S_set prio, p.2 = .p0 T S_set prio ∧
      SigmaReach (.p0 T S_set prio) ∧ p.1 ∈ reachLocal A (choiceOf p.2) S_set
  have hGood_init : GoodPos (A.init, emptinessInit A) :=
    ⟨PTree.ofInit (badBranchNBA A).init, {A.init}, ⟨0, by omega⟩, rfl, hSR_init,
      subset_reachLocal A _ _ (Finset.mem_singleton_self _)⟩
  have hGood_valid : ∀ q v, GoodPos (q, v) →
      ∃ T S_set prio, v = .p0 T S_set prio ∧
        SigmaReach (.p0 T S_set prio) ∧
        σ v = some (.p1 T S_set (choiceOf v)) ∧
        isValidLocal A S_set (choiceOf v) = true ∧
        SigmaReach (.p1 T S_set (choiceOf v)) ∧
        q ∈ reachLocal A (choiceOf v) S_set := by
    intro q v ⟨T, S_set, prio, hv, hsr, hq⟩
    subst hv
    obtain ⟨c, hσc, hval, hsr1⟩ := hSR_p0 T S_set prio hsr
    have hc_eq : choiceOf (.p0 T S_set prio) = c := by simp [choiceOf, hσc]
    rw [hc_eq] at hq ⊢
    exact ⟨T, S_set, prio, rfl, hsr, hσc, hval, hsr1, hq⟩
  have hGood_step : ∀ q v, GoodPos (q, v) →
      ((A.acceptanceGame K).arena.owner (q, v) = .zero →
        ∃ v', τ (q, v) = some v' ∧ (A.acceptanceGame K).arena.edge (q, v) v' ∧ GoodPos v') ∧
      (∀ v', (A.acceptanceGame K).arena.edge (q, v) v' →
        ((A.acceptanceGame K).arena.owner (q, v) = .zero → τ (q, v) = some v') → GoodPos v') := by
    intro q v hG
    obtain ⟨T, S_set, prio, hv, hsr0, hσv, hval, hsr1, hq⟩ := hGood_valid q v hG
    subst hv
    obtain ⟨hprop, hreach⟩ := (isValidLocal_iff A S_set (choiceOf (.p0 T S_set prio))).mp hval
    obtain ⟨hlit, _⟩ := hreach q hq
    constructor
    · intro ho
      cases ht : A.trans q with
      | false => rw [ht] at hlit; exact False.elim hlit
      | true => simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
        AlternatingTreeAutomaton.acceptanceOwner_eq, ht] at ho
      | prop p =>
        rw [ht] at hlit
        have hp_mem : p ∈ K.label (.p0 T S_set prio) := ⟨q, by simp [propOf_eq_match, ht], hlit⟩
        simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq,
          ht, hp_mem] at ho
      | negProp p =>
        rw [ht] at hlit
        have hp_nmem : p ∉ K.label (.p0 T S_set prio) := by
          rintro ⟨q', hq'p, hq't⟩
          have heq := hprop q' q p hq'p (by simp [propOf_eq_match, ht])
          rw [hlit] at heq; rw [heq] at hq't; cases hq't
        simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq,
          ht, hp_nmem] at ho
      | and _ _ | box _ =>
        simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq, ht] at ho
      | state q' =>
        refine ⟨(q', .p0 T S_set prio), by simp [τ, ht],
          by simp [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
            AlternatingTreeAutomaton.acceptanceEdge_iff, ht],
          T, S_set, prio, rfl, hsr0,
          reachLocal_closed A (choiceOf (.p0 T S_set prio)) S_set hq (by simp [localEdge_eq_match,
            ht])⟩
      | or q₁ q₂ =>
        let r := if (choiceOf (.p0 T S_set prio)).2 q then q₂ else q₁
        refine ⟨(r, .p0 T S_set prio), by simp [τ, ht, r],
          by simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
            AlternatingTreeAutomaton.acceptanceEdge_iff, ht]; refine ⟨?_, trivial⟩
             dsimp only [r]; split_ifs <;> simp,
          T, S_set, prio, rfl, hsr0,
          reachLocal_closed A (choiceOf (.p0 T S_set prio)) S_set hq (by simp [localEdge_eq_match,
            ht, r])⟩
      | diamond qd =>
        let v' := emptinessStepP0 A T S_set (choiceOf (.p0 T S_set prio)) q
        have hdia : isDiamond A q = true := by simp [isDiamond_eq_match, ht]
        have hsr' := hSR_p1_step T S_set (choiceOf (.p0 T S_set prio)) q hsr1 hq hdia
        refine ⟨(qd, v'), by simp [τ, ht, v'],
          by simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
            AlternatingTreeAutomaton.acceptanceEdge_iff, ht]; exact ⟨trivial, by
              simp only [K]; exact ⟨q, hq, hdia, rfl⟩⟩,
          _, _, _, rfl, hsr',
          subset_reachLocal A _ _
            ((mem_nextActive_iff A (choiceOf (.p0 T S_set prio)) S_set q qd).mpr
              (Or.inl ht))⟩
    · intro ⟨q', v'⟩ hedge hconf
      cases ht : A.trans q with
      | false | true | prop _ | negProp _ =>
        simp [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at hedge
      | state q₀ =>
        simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at hedge
        rcases hedge with ⟨rfl, rfl⟩
        exact ⟨T, S_set, prio, rfl, hsr0,
          reachLocal_closed A (choiceOf (.p0 T S_set prio)) S_set hq (by simp [localEdge_eq_match,
            ht])⟩
      | and q₁ q₂ =>
        simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at hedge
        rcases hedge with ⟨rfl | rfl, rfl⟩ <;>
          exact ⟨T, S_set, prio, rfl, hsr0,
            reachLocal_closed A (choiceOf (.p0 T S_set prio)) S_set hq (by simp [localEdge_eq_match,
              ht])⟩
      | or q₁ q₂ =>
        have hc := hconf (by simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq, ht])
        simp only [τ, ht, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        exact ⟨T, S_set, prio, rfl, hsr0,
          reachLocal_closed A (choiceOf (.p0 T S_set prio)) S_set hq (by simp [localEdge_eq_match,
            ht])⟩
      | diamond qd =>
        have hc := hconf (by simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq, ht])
        simp only [τ, ht, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        have hdia : isDiamond A q = true := by simp [isDiamond_eq_match, ht]
        exact ⟨_, _, _, rfl, hSR_p1_step T S_set (choiceOf (.p0 T S_set prio)) q hsr1 hq hdia,
          subset_reachLocal A _ _
            ((mem_nextActive_iff A (choiceOf (.p0 T S_set prio)) S_set q qd).mpr
              (Or.inl ht))⟩
      | box qb =>
        simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at hedge
        rcases hedge with ⟨rfl, hrel⟩
        simp only [K] at hrel
        obtain ⟨d, hd_mem, hd_dia, rfl⟩ := hrel
        exact ⟨_, _, _, rfl, hSR_p1_step T S_set (choiceOf (.p0 T S_set prio)) d hsr1 hd_mem hd_dia,
          subset_reachLocal A _ _
            ((mem_nextActive_iff A (choiceOf (.p0 T S_set prio)) S_set d q').mpr
              (Or.inr ⟨q, hq, ht⟩))⟩
  have hGood_prefix : ∀ l : List (Fin n × EmptinessVert n), ∀ hne : l ≠ [],
      l[0]'(List.length_pos_of_ne_nil hne) = (A.init, emptinessInit A) →
      (∀ i (hi : i + 1 < l.length),
        (A.acceptanceGame K).arena.edge (l[i]'(by omega)) (l[i + 1]'hi)) →
      (∀ i (hi : i + 1 < l.length), (A.acceptanceGame K).arena.owner (l[i]'(by omega)) = .zero →
        τ (l[i]'(by omega)) = some (l[i + 1]'hi)) →
      ∀ i (hi : i < l.length), GoodPos (l[i]'hi) := by
    intro l hne h0 hedge hconf i
    induction i with
    | zero => intro hi; rw [h0]; exact hGood_init
    | succ i ihi =>
      intro hi
      exact (hGood_step _ _ (ihi (by omega))).2 (l[i + 1]'hi) (hedge i hi) (hconf i hi)
  -- Step 4: Verify `⟨K, emptinessInit A⟩ ∈ A.language (EmptinessVert n)` via `τ`.
  refine ⟨⟨K, emptinessInit A⟩, playerWinsOn_of_memoryless ⟨τ, ?_, ?_⟩⟩
  · intro hist ⟨q, v⟩ hp ho _
    have hG := hGood_prefix (hist ++ [(q, v)]) (by simp) hp.1 hp.2.1 hp.2.2 hist.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hG
    obtain ⟨v', hv', hedge, _⟩ := (hGood_step q v hG).1 ho
    exact ⟨v', hv', hedge⟩
  · intro π hst hconf
    cases π with
    | finite verts hne hstep hdead =>
      change (A.acceptanceGame K).arena.owner (verts.getLast hne) = .one
      have hG := hGood_prefix verts hne
        (by simpa [List.head_eq_getElem_zero] using hst) hstep hconf
        (verts.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
      rw [← List.getLast_eq_getElem hne] at hG
      cases ho : (A.acceptanceGame K).arena.owner (verts.getLast hne) with
      | one => rfl
      | zero =>
        obtain ⟨v', _, hedge, _⟩ := (hGood_step _ _ hG).1 ho
        exact absurd hedge (hdead v')
    | infinite seq hstep =>
      change seq ∈ MaxParityWin (A.acceptanceGame K).priority
      rw [ata_maxParityWin_iff_prioA A K]
      have hst0 : seq 0 = (A.init, emptinessInit A) := hst
      have hGood_k : ∀ k, GoodPos (seq k) := by
        intro k
        induction k with
        | zero => rw [hst0]; exact hGood_init
        | succ k ih => exact (hGood_step _ _ ih).2 (seq (k + 1)) (hstep k) (hconf k)
      let isModal (q : Fin n) : Prop :=
        (∃ q', A.trans q = .diamond q') ∨ (∃ q', A.trans q = .box q')
      have hnonModal_local : ∀ k, ¬ isModal (seq k).1 →
          (seq (k + 1)).2 = (seq k).2 ∧
          (seq (k + 1)).1 ∈ localEdge A (choiceOf (seq k).2) (seq k).1 := by
        intro k hnm
        have hedge : A.acceptanceEdge K ((seq k).1, (seq k).2)
            ((seq (k + 1)).1, (seq (k + 1)).2) := hstep k
        rw [AlternatingTreeAutomaton.acceptanceEdge_iff] at hedge
        cases ht : A.trans (seq k).1 with
        | false | true | prop _ | negProp _ =>
          rw [ht] at hedge; exact False.elim hedge
        | diamond q' => exact absurd (Or.inl ⟨q', ht⟩) hnm
        | box q' => exact absurd (Or.inr ⟨q', ht⟩) hnm
        | state q' =>
          rw [ht] at hedge
          exact ⟨hedge.2, by simp [localEdge_eq_match, ht, hedge.1]⟩
        | and q₁ q₂ =>
          rw [ht] at hedge
          exact ⟨hedge.2, by simp [localEdge_eq_match, ht, hedge.1]⟩
        | or q₁ q₂ =>
          have ho : (A.acceptanceGame K).toGame.arena.owner (seq k) = .zero := by
            change A.acceptanceOwner K ((seq k).1, (seq k).2) = .zero
            rw [AlternatingTreeAutomaton.acceptanceOwner_eq, ht]
          have hc := hconf k ho
          simp only [MemorylessStrategy.toStrategy_apply, τ, ht, Option.some.injEq] at hc
          exact ⟨(congrArg Prod.snd hc).symm, by
            simp [localEdge_eq_match, ht, ← congrArg Prod.fst hc]⟩
      by_cases hinf : ∃ᶠ k in atTop, isModal (seq k).1
      · -- Case 2: Infinitely many modal steps.
        have hnext_modal : ∀ r, ∃ m ≥ r, isModal (seq m).1 := fun r =>
          (Filter.frequently_atTop.mp hinf) r
        let idx : ℕ → ℕ := Nat.rec 0 fun _ prev =>
          @Nat.find (fun m => m ≥ prev ∧ isModal (seq m).1) (Classical.decPred _)
            (hnext_modal prev) + 1
        have hidx_succ : ∀ t, idx (t + 1) =
            @Nat.find (fun m => m ≥ idx t ∧ isModal (seq m).1) (Classical.decPred _)
              (hnext_modal (idx t)) + 1 :=
          fun _ => rfl
        have hidx_mono : ∀ t, idx t < idx (t + 1) := fun t => by
          rw [hidx_succ t]
          have := (@Nat.find_spec (fun m => m ≥ idx t ∧ isModal (seq m).1) (Classical.decPred _)
            (hnext_modal (idx t))).1
          omega
        have hidx_ge : ∀ t, t ≤ idx t := fun t => by
          induction t with
          | zero => exact le_rfl
          | succ t ih => have := hidx_mono t; omega
        have hidx_modal : ∀ t, isModal (seq (idx (t + 1) - 1)).1 := fun t => by
          rw [hidx_succ t, Nat.add_sub_cancel]
          exact (@Nat.find_spec (fun m => m ≥ idx t ∧ isModal (seq m).1) (Classical.decPred _)
            (hnext_modal (idx t))).2
        have hidx_nonModal : ∀ t r, idx t ≤ r → r < idx (t + 1) - 1 → ¬ isModal (seq r).1 := by
          intro t r h1 h2 hm
          rw [hidx_succ t, Nat.add_sub_cancel] at h2
          exact @Nat.find_min (fun m => m ≥ idx t ∧ isModal (seq m).1) (Classical.decPred _)
            (hnext_modal (idx t)) r h2 ⟨h1, hm⟩
        have hworld_const : ∀ t r, idx t ≤ r → r < idx (t + 1) →
            (seq r).2 = (seq (idx t)).2 := by
          intro t r h1 h2
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
          induction d with
          | zero => rfl
          | succ d ih =>
            have hnm := hidx_nonModal t (idx t + d) (by omega) (by omega)
            have hstep' := (hnonModal_local (idx t + d) hnm).1
            have hih : (seq (idx t + d)).2 = (seq (idx t)).2 := ih (by omega) (by omega)
            exact (show (seq (idx t + (d + 1))).2 = (seq (idx t + d + 1)).2 by
              congr 2).trans (hstep'.trans hih)
        let vSeq : ℕ → EmptinessVert n := fun t => (seq (idx t)).2
        have hvSeq_spec : ∀ t, ∃ (T : PTree (badBranchStates n)) (S_set : Finset (Fin n))
            (prio : Fin (2 * badBranchStates n + 3)) (d : Fin n),
            vSeq t = .p0 T S_set prio ∧
            σ (vSeq t) = some (.p1 T S_set (choiceOf (vSeq t))) ∧
            isValidLocal A S_set (choiceOf (vSeq t)) = true ∧
            d ∈ reachLocal A (choiceOf (vSeq t)) S_set ∧
            isDiamond A d = true ∧
            vSeq (t + 1) = emptinessStepP0 A T S_set (choiceOf (vSeq t)) d ∧
            (((seq (idx (t + 1) - 1)).1 = d ∧ A.trans d = .diamond (seq (idx (t + 1))).1) ∨
              A.trans (seq (idx (t + 1) - 1)).1 = .box (seq (idx (t + 1))).1) := by
          intro t
          set m := idx (t + 1) - 1
          have hm_ge : idx t ≤ m := by have := hidx_mono t; omega
          have hm_w : (seq m).2 = vSeq t := hworld_const t m hm_ge (by have := hidx_mono t; omega)
          have hGm := hGood_k m
          obtain ⟨T, S_set, prio, hvm, _, hσm, hvalm, _, hqm⟩ :=
            hGood_valid (seq m).1 (seq m).2 hGm
          rw [hm_w] at hvm hσm hvalm hqm
          have hed : (A.acceptanceGame K).arena.edge (seq m) (seq (m + 1)) := hstep m
          have hm1 : m + 1 = idx (t + 1) := by have := hidx_mono t; omega
          rw [hm1] at hed
          have hmod_m : isModal (seq m).1 := hidx_modal t
          rcases hmod_m with ⟨qd, hqd⟩ | ⟨qb, hqb⟩
          · have ho : (A.acceptanceGame K).toGame.arena.owner (seq m) = .zero := by
              change A.acceptanceOwner K ((seq m).1, (seq m).2) = .zero
              rw [AlternatingTreeAutomaton.acceptanceOwner_eq, hqd]
            have hc := hconf m ho
            rw [hm1] at hc
            simp only [MemorylessStrategy.toStrategy_apply, τ, hqd, hm_w, hvm,
              Option.some.injEq] at hc
            have hq_eq : (seq (idx (t + 1))).1 = qd := (congrArg Prod.fst hc).symm
            have hv_eq : vSeq (t + 1) =
                emptinessStepP0 A T S_set (choiceOf (vSeq t)) (seq m).1 := by
              change (seq (idx (t + 1))).2 = _
              rw [← congrArg Prod.snd hc, hvm]
            refine ⟨T, S_set, prio, (seq m).1, hvm, hσm, hvalm, hqm, by simp [isDiamond_eq_match,
              hqd],
              hv_eq, Or.inl ⟨rfl, hq_eq ▸ hqd⟩⟩
          · change A.acceptanceEdge K ((seq m).1, (seq m).2)
              ((seq (idx (t + 1))).1, (seq (idx (t + 1))).2) at hed
            rw [AlternatingTreeAutomaton.acceptanceEdge_iff, hqb, hm_w] at hed
            rcases hed with ⟨hq_eq, hrel⟩
            simp only [K, hvm] at hrel
            obtain ⟨d, hd_mem, hd_dia, hv_eq⟩ := hrel
            rw [← hvm] at hd_mem hv_eq
            refine ⟨T, S_set, prio, d, hvm, hσm, hvalm, hd_mem, hd_dia, hv_eq,
              Or.inr (hq_eq ▸ hqb)⟩
        choose TSeq SSeq prioSeq dSeq hv_spec using hvSeq_spec
        let w : ℕ → LocalChoice n × Fin n := fun t => (choiceOf (vSeq t), dSeq t)
        let eSeq : ωSequence (EmptinessVert n) := ⟨fun k =>
          if k % 2 = 0 then vSeq (k / 2)
          else .p1 (TSeq (k / 2)) (SSeq (k / 2)) (choiceOf (vSeq (k / 2)))⟩
        have heSeq_even : ∀ t, eSeq (2 * t) = vSeq t := fun t => by simp [eSeq]
        have heSeq_odd : ∀ t, eSeq (2 * t + 1) = .p1 (TSeq t) (SSeq t) (choiceOf (vSeq t)) :=
          fun t => by
            simp [eSeq, show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega]
        have heSeq_step : ∀ k, (emptinessGame A).arena.edge (eSeq k) (eSeq (k + 1)) := by
          intro k
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · rw [← two_mul, heSeq_even t, heSeq_odd t]
            have h1 := (hv_spec t).1
            have h3 := (hv_spec t).2.2.1
            rw [h1] at h3 ⊢; exact ⟨rfl, rfl, h3⟩
          · rw [heSeq_odd t, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, heSeq_even (t + 1)]
            have hd := (hv_spec t).2.2.2
            exact ⟨dSeq t, hd.1, hd.2.1, hd.2.2.1⟩
        have heSeq_conf : IsConformPlay (emptinessGame A).arena .zero σ.toStrategy
            (Play.infinite eSeq heSeq_step) := by
          intro k hok
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · rw [← two_mul, heSeq_even t, heSeq_odd t]
            exact (hv_spec t).2.1
          · rw [heSeq_odd t] at hok; simp at hok
        have heSeq_win := hσW (Play.infinite eSeq heSeq_step) (by
          change eSeq 0 = emptinessInit A
          rw [show (0 : ℕ) = 2 * 0 by omega, heSeq_even 0]
          change (seq 0).2 = emptinessInit A; rw [hst0]) heSeq_conf
        change eSeq ∈ MaxParityWin (emptinessGame A).priority at heSeq_win
        have heTree_eq : ∀ t, TSeq t = pitermanRun (badBranchNBA A) w t := by
          intro t
          induction t with
          | zero =>
            have h1 := (hv_spec 0).1
            have hv0 : vSeq 0 = emptinessInit A := by change (seq 0).2 = _; rw [hst0]
            have heq := h1.symm.trans hv0
            rw [emptinessInit_eq] at heq
            exact (EmptinessVert.p0.inj heq).1
          | succ t ih =>
            have h1 := (hv_spec (t + 1)).1
            have h2 := (hv_spec t).2.2.2.2.2.1
            have heq := h1.symm.trans h2
            rw [emptinessStepP0_eq] at heq
            have hT := (EmptinessVert.p0.inj heq).1
            rw [hT, pitermanRun_succ, ih]
        have hnot_acc : ¬ (badBranchNBA A).Accepts w :=
          (maxParityWin_even_subseq A w eSeq
            (fun t => by rw [heSeq_odd t]; rfl)
            (fun t => by
              rw [show 2 * t + 2 = 2 * (t + 1) by omega, heSeq_even (t + 1),
                (hv_spec t).2.2.2.2.2.1]
              simp only [emptinessStepP0_eq, emptinessGame_priority_p0, pitermanCompMaxPrio_eq,
                pitermanPrio_eq]
              rw [heTree_eq t])).mp heSeq_win
        obtain ⟨pStar, _, hpStar_freq, hpStar_ev⟩ :=
          exists_max_infOcc_of_le (fun r => prioA A (seq r).1) (fun r => le_of_lt (prioA_lt A _))
        by_cases hev : Even pStar
        · exact (mem_maxParityWin_iff_of_bdd (fun p : Fin n × EmptinessVert n =>
            le_of_lt (prioA_lt A p.1)) seq).mpr ⟨pStar, hev, hpStar_freq, hpStar_ev⟩
        · exfalso
          obtain ⟨k₀, hpStar_eq⟩ := Nat.not_even_iff_odd.mp hev
          have hpStar_lt : pStar < 2 * n := by
            obtain ⟨r, hr⟩ := hpStar_freq.exists; rw [← hr]; exact prioA_lt A (seq r).1
          have hk₀_lt : k₀ < n := by omega
          obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hpStar_ev
          let blkList (t : ℕ) : List (Fin n) :=
            (List.range (idx (t + 1) - idx t)).map fun j => (seq (idx t + j)).1
          have hblk_ne : ∀ t, blkList t ≠ [] := fun t => by
            have := hidx_mono t; simp [blkList]; omega
          have hblk_path : ∀ t, LocalPath A (choiceOf (vSeq t)) (blkList t) := fun t => by
            refine ⟨hblk_ne t, fun j hj => ?_⟩
            simp only [blkList, List.length_map, List.length_range] at hj
            simp only [blkList, List.getElem_map, List.getElem_range]
            have hnm := hidx_nonModal t (idx t + j) (by omega) (by omega)
            have hw := hworld_const t (idx t + j) (by omega) (by omega)
            have hloc := (hnonModal_local (idx t + j) hnm).2
            rw [hw] at hloc
            simpa [Nat.add_assoc] using hloc
          have hblk_head : ∀ t, (blkList t).head? = some (seq (idx t)).1 := fun t => by
            have hpos := List.length_pos_of_ne_nil (hblk_ne t)
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
            simp [blkList]
          have hblk_last : ∀ t, (blkList t).getLast? = some (seq (idx (t + 1) - 1)).1 := fun t => by
            have hpos := List.length_pos_of_ne_nil (hblk_ne t)
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos)]
            have := hidx_mono t
            simp [blkList, show idx t + (idx (t + 1) - idx t - 1) = idx (t + 1) - 1 by omega]
          let pBlk (t : ℕ) : ℕ :=
            (Finset.Ico (idx t) (idx (t + 1))).sup fun r => prioA A (seq r).1
          have hpBlk_spec : ∀ t, pBlk t < 2 * n ∧
              canReachEq A (choiceOf (vSeq t)) (pBlk t) (seq (idx t)).1
                (seq (idx (t + 1) - 1)).1 = true ∧
              (∀ r, idx t ≤ r → r < idx (t + 1) → prioA A (seq r).1 ≤ pBlk t) ∧
              (∃ r, idx t ≤ r ∧ r < idx (t + 1) ∧ prioA A (seq r).1 = pBlk t) := by
            intro t
            have hne_ico : (Finset.Ico (idx t) (idx (t + 1))).Nonempty :=
              ⟨idx t, Finset.mem_Ico.mpr ⟨le_rfl, hidx_mono t⟩⟩
            obtain ⟨rmax, hrmax_mem, hrmax_eq⟩ :=
              Finset.exists_mem_eq_sup _ hne_ico (fun r => prioA A (seq r).1)
            have hle : ∀ r, idx t ≤ r → r < idx (t + 1) → prioA A (seq r).1 ≤ pBlk t :=
              fun r h1 h2 => Finset.le_sup (f := fun r => prioA A (seq r).1)
                (Finset.mem_Ico.mpr ⟨h1, h2⟩)
            refine ⟨by dsimp only [pBlk]; rw [hrmax_eq]; exact prioA_lt A _, ?_, hle,
              rmax, (Finset.mem_Ico.mp hrmax_mem).1, (Finset.mem_Ico.mp hrmax_mem).2,
              hrmax_eq.symm⟩
            rw [canReachEq_iff_exists_localPath]
            refine ⟨blkList t, hblk_path t, hblk_head t, hblk_last t, ?_, ?_⟩
            · intro u hu
              simp only [blkList, List.mem_map, List.mem_range] at hu
              obtain ⟨j, hj, rfl⟩ := hu
              exact hle (idx t + j) (by omega) (by omega)
            · refine ⟨(seq rmax).1, ?_, hrmax_eq.symm⟩
              simp only [blkList, List.mem_map, List.mem_range]
              have hrm := Finset.mem_Ico.mp hrmax_mem
              exact ⟨rmax - idx t, by omega, by rw [Nat.add_sub_of_le hrm.1]⟩
          let ρ : ℕ → Fin (badBranchStates n) := fun t =>
            if t ≤ R₀ then
              encodeBadState (seq (idx t)).1 ⟨0, by omega⟩
            else if t = R₀ + 1 then
              encodeBadState (seq (idx t)).1 ⟨2 * k₀ + 1, by omega⟩
            else
              encodeBadState (seq (idx t)).1
                ⟨if pBlk (t - 1) = 2 * k₀ + 1 then 2 * k₀ + 2 else 2 * k₀ + 1, by
                  split_ifs <;> omega⟩
          apply hnot_acc
          refine ⟨ρ, ?_, ?_, ?_⟩
          · simp only [ρ, Nat.zero_le, ↓reduceIte, badBranchNBA_init, Finset.mem_singleton]
            have h0 : (seq (idx 0)).1 = A.init := by change (seq 0).1 = _; rw [hst0]
            rw [h0]
          · intro t
            rw [mem_badBranchNBA_trans_iff]
            have hstep_t := (hv_spec t).2.2.2.2.2.2
            have hq_ρ : ∀ u, badStateQ (ρ u) = (seq (idx u)).1 := fun u => by
              dsimp only [ρ]; split_ifs <;> simp
            refine ⟨(seq (idx (t + 1) - 1)).1, by simpa [hq_ρ] using hstep_t,
              pBlk t, (hpBlk_spec t).1, by simpa [hq_ρ] using (hpBlk_spec t).2.1, ?_⟩
            by_cases ht1 : t < R₀
            · have hm1 : (badStateMode (ρ t)).1 = 0 := by
                simp [ρ, show t ≤ R₀ by omega]
              have hm2 : (badStateMode (ρ (t + 1))).1 = 0 := by
                simp [ρ, show t + 1 ≤ R₀ by omega]
              simp [hm1, hm2]
            · by_cases ht2 : t = R₀
              · have hm1 : (badStateMode (ρ t)).1 = 0 := by
                  simp [ρ, show t ≤ R₀ by omega]
                have hm2 : (badStateMode (ρ (t + 1))).1 = 2 * k₀ + 1 := by
                  simp [ρ, show t + 1 = R₀ + 1 by omega]
                simp [hm1, hm2]
              · have hm1_pos : (badStateMode (ρ t)).1 = 2 * k₀ + 1 ∨
                    (badStateMode (ρ t)).1 = 2 * k₀ + 2 := by
                  dsimp only [ρ]
                  simp only [show ¬ (t ≤ R₀) by omega, ↓reduceIte]
                  split_ifs <;> simp
                have hk_eq : ((badStateMode (ρ t)).1 - 1) / 2 = k₀ := by
                  rcases hm1_pos with h | h <;> (rw [h]; omega)
                have hne0 : (badStateMode (ρ t)).1 ≠ 0 := by
                  rcases hm1_pos with h | h <;> omega
                have hp_le : pBlk t ≤ 2 * k₀ + 1 := by
                  obtain ⟨r, hr1, _, hr_eq⟩ := (hpBlk_spec t).2.2.2
                  rw [← hr_eq, ← hpStar_eq]
                  exact hR₀ r (by have := hidx_ge t; omega)
                have hm2 : (badStateMode (ρ (t + 1))).1 =
                    if pBlk t = 2 * k₀ + 1 then 2 * k₀ + 2 else 2 * k₀ + 1 := by
                  dsimp only [ρ]
                  simp only [show ¬ (t + 1 ≤ R₀) by omega, show t + 1 ≠ R₀ + 1 by omega,
                    ↓reduceIte, badStateMode_encodeBadState, Nat.add_sub_cancel]
                simp [hne0, hk_eq, hp_le, hm2]
          · rw [Filter.frequently_atTop]
            intro N
            let M := max N (R₀ + 1)
            obtain ⟨r, hr_ge, hr_eq⟩ := (Filter.frequently_atTop.mp hpStar_freq) (idx M)
            obtain ⟨t, htM, ht1, ht2⟩ : ∃ t ≥ M, idx t ≤ r ∧ r < idx (t + 1) := by
              have hex : ∃ t, r < idx (t + 1) :=
                ⟨r, lt_of_le_of_lt (hidx_ge r) (hidx_mono r)⟩
              set t := Nat.find hex
              have hlt : r < idx (t + 1) := Nat.find_spec hex
              have hge : idx t ≤ r := by
                cases ht : t with
                | zero => simp [idx]
                | succ t' => exact le_of_not_gt (Nat.find_min hex (by omega))
              have htM : M ≤ t := by
                by_contra hltM
                have hmono : ∀ a b, a ≤ b → idx a ≤ idx b := by
                  intro a b hab
                  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
                  induction d with
                  | zero => exact le_rfl
                  | succ d ihd => exact (ihd (by omega)).trans (le_of_lt (hidx_mono _))
                have := hmono (t + 1) M (by omega); omega
              exact ⟨t, htM, hge, hlt⟩
            have hp_eq : pBlk t = 2 * k₀ + 1 := by
              have h1 := (hpBlk_spec t).2.2.1 r ht1 ht2
              have h2 : pBlk t ≤ 2 * k₀ + 1 := by
                obtain ⟨r', hr'1, _, hr'_eq⟩ := (hpBlk_spec t).2.2.2
                rw [← hr'_eq, ← hpStar_eq]; exact hR₀ r' (by have := hidx_ge t; omega)
              rw [hr_eq, hpStar_eq] at h1; omega
            refine ⟨t + 1, by omega, ?_⟩
            simp only [badBranchNBA_acc, Finset.mem_filter, Finset.mem_univ, true_and]
            have hm : (badStateMode (ρ (t + 1))).1 = 2 * k₀ + 2 := by
              dsimp only [ρ]
              simp only [show ¬ (t + 1 ≤ R₀) by omega, show t + 1 ≠ R₀ + 1 by omega,
                ↓reduceIte, badStateMode_encodeBadState, Nat.add_sub_cancel, hp_eq]
            rw [hm]; omega
      · -- Case 1: Only finitely many modal steps; stays at one world `v` forever.
        have ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, ¬ isModal (seq k).1 := by
          simpa [Filter.frequently_atTop] using hinf
        let v := (seq N).2
        have hv_const : ∀ k ≥ N, (seq k).2 = v := by
          intro k hk
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
          induction d with
          | zero => rfl
          | succ d ih =>
            rw [← Nat.add_assoc, (hnonModal_local (N + d) (hN (N + d) (by omega))).1, ih (by omega)]
        obtain ⟨pStar, _, hpStar_freq, hpStar_ev⟩ :=
          exists_max_infOcc_of_le (fun k => prioA A (seq k).1) (fun k => le_of_lt (prioA_lt A _))
        by_cases hev : Even pStar
        · exact (mem_maxParityWin_iff_of_bdd (fun p : Fin n × EmptinessVert n =>
            le_of_lt (prioA_lt A p.1)) seq).mpr ⟨pStar, hev, hpStar_freq, hpStar_ev⟩
        · exfalso
          have hodd := Nat.not_even_iff_odd.mp hev
          obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hpStar_ev
          let M := max N M₀
          have hex_q : ∃ k₁ k₂, M ≤ k₁ ∧ k₁ < k₂ ∧ (seq k₁).1 = (seq k₂).1 ∧
              prioA A (seq k₁).1 = pStar := by
            have hnext : ∀ r, ∃ k > r, prioA A (seq k).1 = pStar := fun r => by
              obtain ⟨k, hk1, hk2⟩ := (Filter.frequently_atTop.mp hpStar_freq) (r + 1)
              exact ⟨k, by omega, hk2⟩
            let ks : ℕ → ℕ := Nat.rec (hnext M).choose fun _ prev => (hnext prev).choose
            have hks_gt : ∀ i, M < ks i := fun i => by
              induction i with
              | zero => exact (hnext M).choose_spec.1
              | succ i ih => exact lt_trans ih (hnext (ks i)).choose_spec.1
            have hks_mono : ∀ i j, i < j → ks i < ks j := by
              intro i j hij
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
              induction d with
              | zero => exact (hnext (ks i)).choose_spec.1
              | succ d ih => exact lt_trans (ih (by omega)) (hnext _).choose_spec.1
            have hks_eq : ∀ i, prioA A (seq (ks i)).1 = pStar := fun i => by
              cases i with
              | zero => exact (hnext M).choose_spec.2
              | succ i => exact (hnext (ks i)).choose_spec.2
            have hnot_inj : ¬ Function.Injective (fun i : Fin (n + 1) => (seq (ks i.1)).1) := by
              intro hinj
              have := Fintype.card_le_of_injective _ hinj
              simp only [Fintype.card_fin] at this; omega
            simp only [Function.Injective, not_forall] at hnot_inj
            obtain ⟨i, j, heq, hne⟩ := hnot_inj
            have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · exact ⟨ks i.1, ks j.1, le_of_lt (hks_gt i.1), hks_mono i.1 j.1 hlt, heq, hks_eq i.1⟩
            · exact ⟨ks j.1, ks i.1, le_of_lt (hks_gt j.1), hks_mono j.1 i.1 hgt, heq.symm,
                hks_eq j.1⟩
          obtain ⟨k₁, k₂, hk₁_ge, hk₁₂, hq_eq, hp_eq⟩ := hex_q
          let qStar := (seq k₁).1
          let cyc : List (Fin n) := (List.range (k₂ - k₁ + 1)).map fun j => (seq (k₁ + j)).1
          have hcyc_pos : canReachPosLe A (choiceOf v) (prioA A qStar) qStar qStar = true := by
            rw [canReachPosLe_iff_exists_localPath]
            refine ⟨cyc, ⟨by simp [cyc], fun j hj => ?_⟩, by simp [cyc]; omega,
              by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [cyc])]
                 simp [cyc, qStar],
              by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [cyc])]
                 simp only [cyc, List.length_map, List.length_range, List.getElem_map,
                   List.getElem_range]
                 rw [show k₁ + (k₂ - k₁ + 1 - 1) = k₂ by omega, ← hq_eq], ?_⟩
            · simp only [cyc, List.length_map, List.length_range] at hj
              simp only [cyc, List.getElem_map, List.getElem_range]
              have hloc := (hnonModal_local (k₁ + j) (hN (k₁ + j) (by omega))).2
              rw [hv_const (k₁ + j) (by omega)] at hloc
              simpa [Nat.add_assoc] using hloc
            · intro u hu
              simp only [cyc, List.mem_map, List.mem_range] at hu
              obtain ⟨j, _, rfl⟩ := hu
              rw [hp_eq]; exact hM₀ (k₁ + j) (by omega)
          have hGk₁ := hGood_k k₁
          obtain ⟨_, S_set, _, _, _, _, hval, _, hq_mem⟩ :=
            hGood_valid (seq k₁).1 (seq k₁).2 hGk₁
          rw [hv_const k₁ (by omega)] at hval hq_mem
          have hno_cyc := ((isValidLocal_iff A S_set (choiceOf v)).mp hval).2 qStar hq_mem
          have hodd_q : Odd (prioA A qStar) := by rw [hp_eq]; exact hodd
          have hfalse := hno_cyc.2 hodd_q
          rw [hfalse] at hcyc_pos; cases hcyc_pos

/-! ### Part 2: Section 6 Proposition (`main.tex:695-698`) and Finite Model Property -/

/-- **Section 6 Proposition (`main.tex:695-698`) — `Fin n` version**:
Non-emptiness of an `n`-state alternating parity tree automaton `A` over arbitrary state universe
`Type u` is equivalent to Player 0 winning the finite non-emptiness parity game `emptinessGame A`
from `emptinessInit A`. -/
theorem ata_nonEmpty_iff_wins_emptinessGame.{u} {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) :
    (∃ (S : Type u) (ks : PointedTransitionSystem P S), ks ∈ A.language S) ↔
      PlayerWinsOn (emptinessGame A).toGame .zero {emptinessInit A} := by
  constructor
  · rintro ⟨S, ⟨K, s₀⟩, hacc⟩
    exact emptinessGame_complete A K s₀ hacc
  · intro hwin
    obtain ⟨⟨K, v₀⟩, hacc⟩ := emptinessGame_sound A hwin
    let Ku : TransitionSystem P (ULift.{u} (EmptinessVert n)) :=
      { rel := fun u v => K.rel u.down v.down
        label := fun u => K.label u.down }
    exact ⟨ULift.{u} (EmptinessVert n), ⟨Ku, ULift.up v₀⟩,
      (ata_accepts_ulift_iff A K v₀).mpr hacc⟩

/-- **Finite Model Property for Alternating Parity Tree Automata**:
If an `n`-state alternating tree automaton `A` accepts some pointed transition system over any
universe `Type u`, it accepts a finite pointed transition system on `EmptinessVert n`. -/
theorem ata_finite_model_property.{u} {P : Type*} {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n))
    (hne : ∃ (S : Type u) (ks : PointedTransitionSystem P S), ks ∈ A.language S) :
    ∃ (W : Type) (_ : Fintype W) (ks : PointedTransitionSystem P W), ks ∈ A.language W := by
  classical
  have hwin := (ata_nonEmpty_iff_wins_emptinessGame.{u} A).mp hne
  obtain ⟨ks, hacc⟩ := emptinessGame_sound A hwin
  exact ⟨EmptinessVert n, inferInstance, ks, hacc⟩

/-- **Section 6 Proposition (`main.tex:695-698`) — arbitrary `[Finite Q]` version**:
The non-emptiness problem for any finite alternating parity tree automaton `A` reduces to solving
a finite parity game `(G, v₀)`. -/
theorem ata_emptiness_reducible_to_finite_parityGame.{u} {P Q : Type*} [Finite Q]
    (A : AlternatingTreeAutomaton P Q) :
    ∃ (V : Type) (_ : Fintype V) (G : ParityGame V) (v₀ : V),
      (∃ (S : Type u) (ks : PointedTransitionSystem P S), ks ∈ A.language S) ↔
        PlayerWinsOn G.toGame .zero {v₀} := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let A' := A.reindex e
  refine ⟨EmptinessVert (Fintype.card Q), inferInstance, emptinessGame A', emptinessInit A', ?_⟩
  rw [← ata_nonEmpty_iff_wins_emptinessGame.{u} A']
  constructor
  · rintro ⟨S, ⟨K, s⟩, hacc⟩
    exact ⟨S, ⟨K, s⟩, (reindex_accepts_iff A e K s).mpr hacc⟩
  · rintro ⟨S, ⟨K, s⟩, hacc⟩
    exact ⟨S, ⟨K, s⟩, (reindex_accepts_iff A e K s).mp hacc⟩

/-- **Section 6 Proposition (`main.tex:695-698`) for Modal $\mu$-Calculus Satisfiability**:
Satisfiability of a well-formed modal $\mu$-calculus formula `φ` over arbitrary transition systems
is equivalent to Player 0 winning `emptinessGame (muToATA φ).toATA`. -/
theorem muSatisfiability_iff_wins_emptinessGame.{u} (φ : FinMuFormula) :
    (∃ (S : Type u) (K : TransitionSystem ℕ S) (s : S), MuFormula.Satisfies K s φ.1) ↔
      PlayerWinsOn (emptinessGame (muToATA φ).toATA).toGame .zero
        {emptinessInit (muToATA φ).toATA} := by
  rw [← ata_nonEmpty_iff_wins_emptinessGame.{u} (muToATA φ).toATA]
  constructor
  · rintro ⟨S, K, s, hsat⟩
    exact ⟨S, ⟨K, s⟩, (muToATA_accepts_iff φ K s).mpr hsat⟩
  · rintro ⟨S, ⟨K, s⟩, hacc⟩
    exact ⟨S, K, s, (muToATA_accepts_iff φ K s).mp hacc⟩

/-- **Finite Model Property for the Modal $\mu$-Calculus**:
Every satisfiable well-formed modal $\mu$-calculus formula is satisfied in a finite transition
system. -/
theorem muFormula_finite_model_property.{u} (φ : FinMuFormula)
    (hsat : ∃ (S : Type u) (K : TransitionSystem ℕ S) (s : S), MuFormula.Satisfies K s φ.1) :
    ∃ (W : Type) (_ : Fintype W) (K : TransitionSystem ℕ W) (w : W),
      MuFormula.Satisfies K w φ.1 := by
  have hwin := (muSatisfiability_iff_wins_emptinessGame.{u} φ).mp hsat
  obtain ⟨⟨K, w⟩, hacc⟩ := emptinessGame_sound (muToATA φ).toATA hwin
  exact ⟨EmptinessVert (muToATA φ).states.length, inferInstance, K, w,
    (muToATA_accepts_iff φ K w).mp hacc⟩

end Papers.arxiv_1602_00912
