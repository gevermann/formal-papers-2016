module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kanovich, Tajana Ban Kirigin, Vivek
   Nigam, Andre Scedrov, Carolyn Talcott, "Timed Multiset Rewriting and the Verification of
   Time-Sensitive Distributed Systems", arXiv:1606.07886, https://arxiv.org/abs/1606.07886.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_07886.GroundPTSStep
import Mathlib.Data.List.Perm.Basic

/-!
# Transition Soundness and Completeness for Raw Delta-Configuration Checkers

This module proves exact soundness and completeness of the non-recursive raw `δ`-configuration
transition checkers `rawRuleEnabled`, `rawRuleStep`, `rawLazyStepWith`, and `rawLazyStep` against
`DeltaLazyStepWith` and `DeltaLazyStep` via `Bisimulation.lean`.

## Main results

* `Papers.arxiv_1606_07886.rawLazyStepWith_iff`: exact equivalence of `rawLazyStepWith` with
  `DeltaLazyStepWith` for both instantaneous (`isTick = false`) and Tick (`isTick = true`) steps.
* `Papers.arxiv_1606_07886.rawLazyStep_iff`: exact equivalence of `rawLazyStep` with
  `DeltaLazyStep`.
-/

public section

namespace Papers.arxiv_1606_07886

private theorem list_getD_eq_getElem {α : Type} (l : List α) {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem guard_bounds_of_isValid {n D : ℕ} {r : GroundRule}
    (hr : r.isValid n D = true) (k : ℕ)
    (hlen : r.consumed.length + r.preserved.length = k) :
    ∀ c ∈ r.guard, c.lhs ≤ k ∧ c.rhs ≤ k := by
  intro c hc
  have h := (GroundRule.isValid_iff.mp hr).2.2.2.2.2.2.2 c hc
  exact ⟨hlen ▸ h.1, hlen ▸ h.2.1⟩

private theorem ofList_two_eq_add {α : Type} (a b : α) :
    Multiset.ofList [a, b] = {a} + {b} := by
  rw [← Multiset.coe_singleton b, Multiset.singleton_add]
  rfl

/-! ### Soundness & Completeness of `rawRuleEnabled` -/

private theorem rawRuleEnabled_iff {inst : GroundPTSInstance} {W : RawDeltaConfig}
    (hW : rawValid inst W = true) {r : GroundRule}
    (hr : r.isValid inst.numPreds inst.Dmax = true) :
    rawRuleEnabled r (realizePairs inst W) = true ↔
      (r.toInstRule inst.numPreds inst.Dmax hr).EnabledAt (realizeRawDelta inst W hW) := by
  have hparts := GroundRule.isValid_iff.mp hr
  have hc_pos : 1 ≤ r.consumed.length := hparts.1.1
  have htot : r.consumed.length + r.preserved.length ≤ 2 := hparts.1.2
  have hc_bd : ∀ p ∈ r.consumed, 1 ≤ p ∧ p ≤ inst.numPreds := hparts.2.2.1
  have hp_bd : ∀ p ∈ r.preserved, 1 ≤ p ∧ p ≤ inst.numPreds := hparts.2.2.2.1
  let S := realizeRawDelta inst W hW
  have htT : timeOfPairs (realizePairs inst W) = S.globalTime :=
    timeOfPairs_realizePairs inst W hW
  rw [InstantaneousRule.enabledAt_iff]
  cases hc : r.consumed with
  | nil => simp [hc] at hc_pos
  | cons p1 rc =>
    cases rc with
    | nil =>
      have hp1 := hc_bd p1 (by simp [hc])
      cases hp : r.preserved with
      | nil =>
        have hg_bd := guard_bounds_of_isValid hr 1 (by simp [hc, hp])
        rw [rawRuleEnabled_eq_10 hc hp, htT]
        constructor
        · rintro ⟨j1, hj1, he1p, hguard⟩
          rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
          let t1 := ((realizePairs inst W)[j1]'hj1).2
          have hmem : ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩ ∈ S.body :=
            (pairs_lookup_iff inst W hW hp1.1 hp1.2 t1).mpr
              ⟨j1, hj1, by
                rw [List.getElem?_eq_getElem hj1]
                exact congrArg some (Prod.ext he1p rfl)⟩
          obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hmem
          let τ : ℕ → ℕ := fun k => if k = 0 then S.globalTime else t1
          refine ⟨fun _ => groundDummyTerm, τ, rest, fun _ => groundDummyTerm_wellTyped _, rfl,
            ?_, ?_, ?_⟩
          · intro c hc'
            exact (evalConstraintBool_slot1_iff c S.globalTime t1 (hg_bd c hc').1
              (hg_bd c hc').2 τ rfl rfl).mp (hguard c hc')
          · simp only [GroundRule.toInstRule_preserved, hp, List.zipIdx_nil, List.map_nil,
              InstantaneousRule.instPre_nil, Multiset.coe_nil]
            exact Multiset.zero_le _
          · simpa [S, hc, hp1.2, τ, ← Multiset.singleton_add] using hrest
        · rintro ⟨_, τ, rest, -, hT0, hguard, -, hbody⟩
          have hmem : ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩ ∈ S.body := by
            change _ ∈ (realizeRawDelta inst W hW).body
            rw [hbody]
            simp [hc, hp1.2]
          obtain ⟨j1, hj1, hget1⟩ := (pairs_lookup_iff inst W hW hp1.1 hp1.2 (τ 1)).mp hmem
          rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hget1
          refine ⟨j1, hj1, ?_, fun c hc' => ?_⟩
          · rw [list_getD_eq_getElem _ _ hj1, hget1]
          · rw [list_getD_eq_getElem _ _ hj1, hget1]
            exact (evalConstraintBool_slot1_iff c S.globalTime (τ 1)
              (hg_bd c hc').1 (hg_bd c hc').2 τ hT0 rfl).mpr (hguard c hc')
      | cons p2 rp =>
        cases rp with
        | cons _ _ => simp [hc, hp] at htot; omega
        | nil =>
          have hp2 := hp_bd p2 (by simp [hp])
          have hg_bd := guard_bounds_of_isValid hr 2 (by simp [hc, hp])
          rw [rawRuleEnabled_eq_11 hc hp, htT]
          constructor
          · rintro ⟨j1, hj1, j2, hj2, hne, he1p, he2p, hguard⟩
            rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
            rw [list_getD_eq_getElem _ _ hj2] at he2p hguard
            let t1 := ((realizePairs inst W)[j1]'hj1).2
            let t2 := ((realizePairs inst W)[j2]'hj2).2
            have hle2 := (pairs_two_le_iff inst W hW hp1.1 hp1.2 hp2.1 hp2.2 t1 t2).mpr
              ⟨j1, hj1, j2, hj2, hne,
                by rw [List.getElem?_eq_getElem hj1]; exact congrArg some (Prod.ext he1p rfl),
                by rw [List.getElem?_eq_getElem hj2]; exact congrArg some (Prod.ext he2p rfl)⟩
            obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp hle2
            let rest := {⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, t2⟩} + m
            let τ : ℕ → ℕ := fun k => if k = 0 then S.globalTime else if k = 1 then t1 else t2
            refine ⟨fun _ => groundDummyTerm, τ, rest, fun _ => groundDummyTerm_wellTyped _, rfl,
              ?_, ?_, ?_⟩
            · intro c hc'
              exact (evalConstraintBool_eq_true_iff c S.globalTime t1 t2 (hg_bd c hc').1
                (hg_bd c hc').2 τ rfl rfl rfl).mp (hguard c hc')
            · simp only [GroundRule.toInstRule_preserved, hc, hp, List.length_cons, List.length_nil,
                List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
                InstantaneousRule.instPre_cons, InstantaneousRule.instPre_nil, groundPatMk_subst,
                hp2.2, ↓reduceIte, τ, rest, Multiset.coe_singleton]
              exact Multiset.le_add_right _ _
            · rw [ofList_two_eq_add, add_assoc] at hm
              simpa [hc, hp1.2, τ, rest] using hm
          · rintro ⟨σ, τ, rest, -, hT0, hguard, hpres, hbody⟩
            have hle2 : Multiset.ofList
                [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩,
                 ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩] ≤ S.body := by
              change _ ≤ (realizeRawDelta inst W hW).body
              rw [hbody]
              have hc_eq : Multiset.ofList (InstantaneousRule.instPre σ τ
                  (r.toInstRule inst.numPreds inst.Dmax hr).consumed) =
                  {⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩} := by
                simp [hc, hp1.2]
              have hp_eq : Multiset.ofList (InstantaneousRule.instPre σ τ
                  (r.toInstRule inst.numPreds inst.Dmax hr).preserved) =
                  {⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩} := by
                simp [hc, hp, hp2.2]
              rw [hc_eq, ofList_two_eq_add]
              rw [hp_eq] at hpres
              exact add_le_add le_rfl hpres
            obtain ⟨j1, hj1, j2, hj2, hne, h1, h2⟩ :=
              (pairs_two_le_iff inst W hW hp1.1 hp1.2 hp2.1 hp2.2 (τ 1) (τ 2)).mp hle2
            rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at h1
            rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at h2
            refine ⟨j1, hj1, j2, hj2, hne, ?_, ?_, fun c hc' => ?_⟩
            · rw [list_getD_eq_getElem _ _ hj1, h1]
            · rw [list_getD_eq_getElem _ _ hj2, h2]
            · rw [list_getD_eq_getElem _ _ hj1, list_getD_eq_getElem _ _ hj2, h1, h2]
              exact (evalConstraintBool_eq_true_iff c S.globalTime (τ 1) (τ 2)
                (hg_bd c hc').1 (hg_bd c hc').2 τ hT0 rfl rfl).mpr (hguard c hc')
    | cons p2 rc2 =>
      cases rc2 with
      | cons _ _ => simp [hc] at htot; omega
      | nil =>
        have hp1 := hc_bd p1 (by simp [hc])
        have hp2 := hc_bd p2 (by simp [hc])
        have hp_nil : r.preserved = [] := by
          cases hpr : r.preserved with
          | nil => rfl
          | cons _ _ => simp [hc, hpr] at htot
        have hg_bd := guard_bounds_of_isValid hr 2 (by simp [hc, hp_nil])
        rw [rawRuleEnabled_eq_20 hc hp_nil, htT]
        constructor
        · rintro ⟨j1, hj1, j2, hj2, hne, he1p, he2p, hguard⟩
          rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
          rw [list_getD_eq_getElem _ _ hj2] at he2p hguard
          let t1 := ((realizePairs inst W)[j1]'hj1).2
          let t2 := ((realizePairs inst W)[j2]'hj2).2
          have hle2 := (pairs_two_le_iff inst W hW hp1.1 hp1.2 hp2.1 hp2.2 t1 t2).mpr
            ⟨j1, hj1, j2, hj2, hne,
              by rw [List.getElem?_eq_getElem hj1]; exact congrArg some (Prod.ext he1p rfl),
              by rw [List.getElem?_eq_getElem hj2]; exact congrArg some (Prod.ext he2p rfl)⟩
          obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hle2
          let τ : ℕ → ℕ := fun k => if k = 0 then S.globalTime else if k = 1 then t1 else t2
          refine ⟨fun _ => groundDummyTerm, τ, rest, fun _ => groundDummyTerm_wellTyped _, rfl,
            ?_, ?_, ?_⟩
          · intro c hc'
            exact (evalConstraintBool_eq_true_iff c S.globalTime t1 t2 (hg_bd c hc').1
              (hg_bd c hc').2 τ rfl rfl rfl).mp (hguard c hc')
          · simp only [GroundRule.toInstRule_preserved, hp_nil, List.zipIdx_nil, List.map_nil,
              InstantaneousRule.instPre_nil, Multiset.coe_nil]
            exact Multiset.zero_le _
          · simpa [hc, hp1.2, hp2.2, τ] using hrest
        · rintro ⟨σ, τ, rest, -, hT0, hguard, -, hbody⟩
          have hle2 : Multiset.ofList
              [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩,
               ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩] ≤ S.body := by
            change _ ≤ (realizeRawDelta inst W hW).body
            rw [hbody]
            have hc_eq : Multiset.ofList (InstantaneousRule.instPre σ τ
                (r.toInstRule inst.numPreds inst.Dmax hr).consumed) =
                Multiset.ofList [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩,
                  ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩] := by
              simp [hc, hp1.2, hp2.2]
            rw [hc_eq]
            exact Multiset.le_add_right _ _
          obtain ⟨j1, hj1, j2, hj2, hne, h1, h2⟩ :=
            (pairs_two_le_iff inst W hW hp1.1 hp1.2 hp2.1 hp2.2 (τ 1) (τ 2)).mp hle2
          rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at h1
          rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at h2
          refine ⟨j1, hj1, j2, hj2, hne, ?_, ?_, fun c hc' => ?_⟩
          · rw [list_getD_eq_getElem _ _ hj1, h1]
          · rw [list_getD_eq_getElem _ _ hj2, h2]
          · rw [list_getD_eq_getElem _ _ hj1, list_getD_eq_getElem _ _ hj2, h1, h2]
            exact (evalConstraintBool_eq_true_iff c S.globalTime (τ 1) (τ 2)
              (hg_bd c hc').1 (hg_bd c hc').2 τ hT0 rfl rfl).mpr (hguard c hc')

/-! ### Replacement-Delta Lemmas and Rule-Step Soundness -/

private theorem rawRuleStep_delta_one {inst : GroundPTSInstance} {W₁ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) (j1 : ℕ) (hj1 : j1 < (realizePairs inst W₁).length)
    {p1 q1 d1 tT : ℕ} (hp1b : p1 ≤ inst.numPreds) (hq1 : q1 ≤ inst.numPreds)
    (htT : tT = (realizeRawDelta inst W₁ hW₁).globalTime)
    {rest : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds)))}
    {S₂ : Configuration (GroundSig inst.numPreds)}
    (he1 : ((realizePairs inst W₁)[j1]'hj1).1 = p1)
    (hbody1 : (realizeRawDelta inst W₁ hW₁).body =
      {⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, ((realizePairs inst W₁)[j1]'hj1).2⟩} + rest)
    (hT2 : S₂.globalTime = tT)
    (hbody2 : S₂.body = rest + {⟨groundFactMk inst.numPreds ⟨q1, by omega⟩, tT + d1⟩}) :
    deltaOfPairs inst.Dmax ((realizePairs inst W₁).zipIdx.map fun x =>
      if decide (x.2 = j1) then (q1, tT + d1) else x.1) =
      toRawDelta (toDeltaConfig inst.Dmax S₂) := by
  subst htT
  have hp_bd := (rawValid_iff.mp hW₁).2.2.1
  have hrp_bd : ∀ pt ∈ realizePairs inst W₁, pt.1 ≤ inst.numPreds := by
    intro pt hpt
    rcases (mem_realizePairs_iff inst W₁ pt).mp hpt with ⟨k, hk, rfl⟩
    rw [list_getD_eq_getElem _ _ hk]
    exact hp_bd _ (List.getElem_mem hk)
  let S₁ := realizeRawDelta inst W₁ hW₁
  have hprops := realizeRawDelta_props inst W₁ hW₁
  let toTF : ℕ × ℕ → TimestampedFact (GroundFact (GroundSig inst.numPreds)) := fun pt =>
    ⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
      by split_ifs <;> omega⟩, pt.2⟩
  apply deltaOfPairs_eq_toRawDelta S₂
  · intro pt hpt
    rcases List.mem_map.mp hpt with ⟨x, hx, rfl⟩
    split_ifs
    · exact hq1
    · have hxm : x.1 ∈ realizePairs inst W₁ := by
        rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        rw [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx]
        exact List.getElem_mem hk
      exact hrp_bd x.1 hxm
  · have hrep := list_replace_one_multiset ((realizePairs inst W₁).map toTF)
      (by rw [List.length_map]; exact hj1) (toTF (q1, S₁.globalTime + d1))
    have hmap_eq : (((realizePairs inst W₁).zipIdx.map fun x =>
          if decide (x.2 = j1) then (q1, S₁.globalTime + d1) else x.1).map toTF) =
        (((realizePairs inst W₁).map toTF).zipIdx.map fun x =>
          if decide (x.2 = j1) then toTF (q1, S₁.globalTime + d1) else x.1) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      have hk : k < (realizePairs inst W₁).length := by simpa using hk1
      simp only [List.getElem_map, List.getElem_zipIdx]
      split_ifs <;> rfl
    change Multiset.ofList (((realizePairs inst W₁).zipIdx.map fun x =>
      if decide (x.2 = j1) then (q1, S₁.globalTime + d1) else x.1).map toTF) = S₂.toMultiset
    rw [hmap_eq]
    have hget : ((realizePairs inst W₁).map toTF)[j1]'(by rw [List.length_map]; exact hj1) =
        ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, ((realizePairs inst W₁)[j1]'hj1).2⟩ := by
      simp [toTF, he1, hp1b]
    have hval_q : toTF (q1, S₁.globalTime + d1) =
        ⟨groundFactMk inst.numPreds ⟨q1, by omega⟩, S₁.globalTime + d1⟩ := by
      simp [toTF, hq1]
    have hmult1 : Multiset.ofList ((realizePairs inst W₁).map toTF) = S₁.toMultiset :=
      hprops.2.2.2
    rw [hget, hval_q, hmult1] at hrep
    have hS1_eq : S₁.toMultiset =
        {⟨GroundFact.time (GroundSig inst.numPreds), S₁.globalTime⟩} +
        ({⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, ((realizePairs inst W₁)[j1]'hj1).2⟩} +
          rest) := by
      rw [Configuration.toMultiset_eq_singleton_add, hbody1]
    have hS2_eq : S₂.toMultiset =
        {⟨GroundFact.time (GroundSig inst.numPreds), S₁.globalTime⟩} +
        (rest + {⟨groundFactMk inst.numPreds ⟨q1, by omega⟩, S₁.globalTime + d1⟩}) := by
      rw [Configuration.toMultiset_eq_singleton_add, hT2, hbody2]
    rw [hS1_eq] at hrep
    rw [hS2_eq]
    apply add_right_cancel (b := ({⟨groundFactMk inst.numPreds ⟨p1, by omega⟩,
      ((realizePairs inst W₁)[j1]'hj1).2⟩} : Multiset _))
    simp only [hval_q]
    rw [hrep]
    ac_rfl

private theorem rawRuleStep_delta_two {inst : GroundPTSInstance} {W₁ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) (j1 j2 : ℕ)
    (hj1 : j1 < (realizePairs inst W₁).length) (hj2 : j2 < (realizePairs inst W₁).length)
    (hne : j1 ≠ j2) {p1 p2 q1 q2 d1 d2 tT : ℕ}
    (hp1b : p1 ≤ inst.numPreds) (hp2b : p2 ≤ inst.numPreds)
    (hq1 : q1 ≤ inst.numPreds) (hq2 : q2 ≤ inst.numPreds)
    (htT : tT = (realizeRawDelta inst W₁ hW₁).globalTime)
    {rest : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds)))}
    {S₂ : Configuration (GroundSig inst.numPreds)}
    (he1 : ((realizePairs inst W₁)[j1]'hj1).1 = p1)
    (he2 : ((realizePairs inst W₁)[j2]'hj2).1 = p2)
    (hbody1 : (realizeRawDelta inst W₁ hW₁).body = Multiset.ofList
      [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, ((realizePairs inst W₁)[j1]'hj1).2⟩,
       ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, ((realizePairs inst W₁)[j2]'hj2).2⟩] + rest)
    (hT2 : S₂.globalTime = tT)
    (hbody2 : S₂.body = rest + Multiset.ofList
      [⟨groundFactMk inst.numPreds ⟨q1, by omega⟩, tT + d1⟩,
       ⟨groundFactMk inst.numPreds ⟨q2, by omega⟩, tT + d2⟩]) :
    deltaOfPairs inst.Dmax ((realizePairs inst W₁).zipIdx.map fun x =>
      if decide (x.2 = j1) then (q1, tT + d1)
      else if decide (x.2 = j2) then (q2, tT + d2)
      else x.1) = toRawDelta (toDeltaConfig inst.Dmax S₂) := by
  subst htT
  have hp_bd := (rawValid_iff.mp hW₁).2.2.1
  have hrp_bd : ∀ pt ∈ realizePairs inst W₁, pt.1 ≤ inst.numPreds := by
    intro pt hpt
    rcases (mem_realizePairs_iff inst W₁ pt).mp hpt with ⟨k, hk, rfl⟩
    rw [list_getD_eq_getElem _ _ hk]
    exact hp_bd _ (List.getElem_mem hk)
  let S₁ := realizeRawDelta inst W₁ hW₁
  have hprops := realizeRawDelta_props inst W₁ hW₁
  let toTF : ℕ × ℕ → TimestampedFact (GroundFact (GroundSig inst.numPreds)) := fun pt =>
    ⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
      by split_ifs <;> omega⟩, pt.2⟩
  apply deltaOfPairs_eq_toRawDelta S₂
  · intro pt hpt
    rcases List.mem_map.mp hpt with ⟨x, hx, rfl⟩
    split_ifs
    · exact hq1
    · exact hq2
    · have hxm : x.1 ∈ realizePairs inst W₁ := by
        rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        rw [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx]
        exact List.getElem_mem hk
      exact hrp_bd x.1 hxm
  · have hrep := list_replace_two_multiset ((realizePairs inst W₁).map toTF)
      (by rw [List.length_map]; exact hj1) (by rw [List.length_map]; exact hj2) hne
      (toTF (q1, S₁.globalTime + d1)) (toTF (q2, S₁.globalTime + d2))
    have hmap_eq : (((realizePairs inst W₁).zipIdx.map fun x =>
          if decide (x.2 = j1) then (q1, S₁.globalTime + d1)
          else if decide (x.2 = j2) then (q2, S₁.globalTime + d2)
          else x.1).map toTF) =
        (((realizePairs inst W₁).map toTF).zipIdx.map fun x =>
          if decide (x.2 = j1) then toTF (q1, S₁.globalTime + d1)
          else if decide (x.2 = j2) then toTF (q2, S₁.globalTime + d2)
          else x.1) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      have hk : k < (realizePairs inst W₁).length := by simpa using hk1
      simp only [List.getElem_map, List.getElem_zipIdx]
      split_ifs <;> rfl
    change Multiset.ofList (((realizePairs inst W₁).zipIdx.map fun x =>
      if decide (x.2 = j1) then (q1, S₁.globalTime + d1)
      else if decide (x.2 = j2) then (q2, S₁.globalTime + d2)
      else x.1).map toTF) = S₂.toMultiset
    rw [hmap_eq]
    have hg1 : ((realizePairs inst W₁).map toTF)[j1]'(by rw [List.length_map]; exact hj1) =
        ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, ((realizePairs inst W₁)[j1]'hj1).2⟩ := by
      simp [toTF, he1, hp1b]
    have hg2 : ((realizePairs inst W₁).map toTF)[j2]'(by rw [List.length_map]; exact hj2) =
        ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, ((realizePairs inst W₁)[j2]'hj2).2⟩ := by
      simp [toTF, he2, hp2b]
    have hv1 : toTF (q1, S₁.globalTime + d1) =
        ⟨groundFactMk inst.numPreds ⟨q1, by omega⟩, S₁.globalTime + d1⟩ := by
      simp [toTF, hq1]
    have hv2 : toTF (q2, S₁.globalTime + d2) =
        ⟨groundFactMk inst.numPreds ⟨q2, by omega⟩, S₁.globalTime + d2⟩ := by
      simp [toTF, hq2]
    have hmult1 : Multiset.ofList ((realizePairs inst W₁).map toTF) = S₁.toMultiset :=
      hprops.2.2.2
    rw [hg1, hg2, hv1, hv2, hmult1] at hrep
    have hS1_eq : S₁.toMultiset =
        {⟨GroundFact.time (GroundSig inst.numPreds), S₁.globalTime⟩} +
        (({⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, ((realizePairs inst W₁)[j1]'hj1).2⟩} +
          {⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, ((realizePairs inst W₁)[j2]'hj2).2⟩}) +
          rest) := by
      rw [Configuration.toMultiset_eq_singleton_add, hbody1, ofList_two_eq_add]
    have hS2_eq : S₂.toMultiset =
        {⟨GroundFact.time (GroundSig inst.numPreds), S₁.globalTime⟩} +
        (rest + ({⟨groundFactMk inst.numPreds ⟨q1, by omega⟩, S₁.globalTime + d1⟩} +
          {⟨groundFactMk inst.numPreds ⟨q2, by omega⟩, S₁.globalTime + d2⟩})) := by
      rw [Configuration.toMultiset_eq_singleton_add, hT2, hbody2, ofList_two_eq_add]
    rw [hS1_eq] at hrep
    rw [hS2_eq]
    apply add_right_cancel (b := ({⟨groundFactMk inst.numPreds ⟨p1, by omega⟩,
        ((realizePairs inst W₁)[j1]'hj1).2⟩} : Multiset _) +
      {⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, ((realizePairs inst W₁)[j2]'hj2).2⟩})
    simp only [hv1, hv2]
    rw [hrep]
    ac_rfl

private def mkNextCfgOne {n : ℕ} (S₁ : Configuration (GroundSig n))
    (rest : Multiset (TimestampedFact (GroundFact (GroundSig n))))
    (hrest_sub : rest ≤ S₁.body) (q d : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ n) :
    Configuration (GroundSig n) where
  globalTime := S₁.globalTime
  body := rest + {⟨groundFactMk n ⟨q, by omega⟩, S₁.globalTime + d⟩}
  body_nonTime := by
    intro tf htf heq
    rcases Multiset.mem_add.mp htf with hr' | hq'
    · exact S₁.body_nonTime tf (Multiset.mem_of_le hrest_sub hr') heq
    · rw [Multiset.mem_singleton] at hq'
      rw [hq'] at heq
      have hv := congrArg Fin.val heq
      simp only [groundFactMk_pred, GroundSig_timePred] at hv
      omega
  body_wellTyped := by
    intro tf htf
    rcases Multiset.mem_add.mp htf with hr' | hq'
    · exact S₁.body_wellTyped tf (Multiset.mem_of_le hrest_sub hr')
    · rw [Multiset.mem_singleton] at hq'
      rw [hq']; exact groundFactMk_wellTyped _ _

private def mkNextCfgTwo {n : ℕ} (S₁ : Configuration (GroundSig n))
    (rest : Multiset (TimestampedFact (GroundFact (GroundSig n))))
    (hrest_sub : rest ≤ S₁.body) (q1 d1 q2 d2 : ℕ)
    (hq1a : 1 ≤ q1) (hq1b : q1 ≤ n) (hq2a : 1 ≤ q2) (hq2b : q2 ≤ n) :
    Configuration (GroundSig n) where
  globalTime := S₁.globalTime
  body := rest + Multiset.ofList
    [⟨groundFactMk n ⟨q1, by omega⟩, S₁.globalTime + d1⟩,
     ⟨groundFactMk n ⟨q2, by omega⟩, S₁.globalTime + d2⟩]
  body_nonTime := by
    intro tf htf heq
    rcases Multiset.mem_add.mp htf with hr' | hq'
    · exact S₁.body_nonTime tf (Multiset.mem_of_le hrest_sub hr') heq
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl <;>
      · have hv := congrArg Fin.val heq
        simp only [groundFactMk_pred, GroundSig_timePred] at hv
        omega
  body_wellTyped := by
    intro tf htf
    rcases Multiset.mem_add.mp htf with hr' | hq'
    · exact S₁.body_wellTyped tf (Multiset.mem_of_le hrest_sub hr')
    · simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl <;> exact groundFactMk_wellTyped _ _

private theorem rawRuleStep_iff_10 {inst : GroundPTSInstance} {W₁ W₂ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) {r : GroundRule}
    (hr : r.isValid inst.numPreds inst.Dmax = true)
    {p1 : ℕ} {cr1 : ℕ × ℕ}
    (hc : r.consumed = [p1]) (hp : r.preserved = []) (hcr : r.created = [cr1]) :
    rawRuleStep inst.Dmax r (realizePairs inst W₁) W₂ = true ↔
      ∃ S₂, (r.toInstRule inst.numPreds inst.Dmax hr).AppliesTo (realizeRawDelta inst W₁ hW₁) S₂ ∧
        toRawDelta (toDeltaConfig inst.Dmax S₂) = W₂ := by
  have hparts := GroundRule.isValid_iff.mp hr
  have hp1 := hparts.2.2.1 p1 (by simp [hc])
  have hcr1 := hparts.2.2.2.2.1 cr1 (by simp [hcr])
  have hg_bd := guard_bounds_of_isValid hr 1 (by simp [hc, hp])
  let S₁ := realizeRawDelta inst W₁ hW₁
  have htT : timeOfPairs (realizePairs inst W₁) = S₁.globalTime :=
    timeOfPairs_realizePairs inst W₁ hW₁
  rw [rawRuleStep_eq_10 hc hp hcr, htT]
  constructor
  · rintro ⟨j1, hj1, he1p, hguard, hdelt⟩
    rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
    let t1 := ((realizePairs inst W₁)[j1]'hj1).2
    have hmem : ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩ ∈ S₁.body :=
      (pairs_lookup_iff inst W₁ hW₁ hp1.1 hp1.2 t1).mpr
        ⟨j1, hj1, by rw [List.getElem?_eq_getElem hj1]; exact congrArg some (Prod.ext he1p rfl)⟩
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hmem
    have hbody1 : S₁.body = {⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩} + rest := by
      simpa [← Multiset.singleton_add] using hrest
    let S₂ := mkNextCfgOne S₁ rest (by rw [hbody1]; exact Multiset.le_add_left _ _)
      cr1.1 cr1.2 hcr1.1 hcr1.2.1
    let τ : ℕ → ℕ := fun k => if k = 0 then S₁.globalTime else t1
    have hd := rawRuleStep_delta_one (S₂ := S₂) hW₁ j1 hj1 hp1.2 hcr1.2.1 rfl he1p hbody1 rfl rfl
    refine ⟨S₂, ⟨fun _ => groundDummyTerm, τ, rest, fun _ => groundDummyTerm_wellTyped _,
      rfl, ?_, ?_, ?_, rfl, ?_⟩, hd.symm.trans hdelt⟩
    · intro c hc'
      exact (evalConstraintBool_slot1_iff c S₁.globalTime t1 (hg_bd c hc').1
        (hg_bd c hc').2 τ rfl rfl).mp (hguard c hc')
    · simp only [GroundRule.toInstRule_preserved, hp, List.zipIdx_nil, List.map_nil,
        InstantaneousRule.instPre_nil, Multiset.coe_nil]
      exact Multiset.zero_le _
    · simpa [S₁, hc, hp1.2, τ] using hbody1
    · simp [S₁, S₂, mkNextCfgOne, hcr, hcr1.2.1]
  · rintro ⟨S₂, ⟨_, τ, rest, -, hT0, hguard, -, hbody1, hT2, hbody2⟩, hraw2⟩
    have hbody1' : S₁.body = {⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩} + rest := by
      simpa [S₁, hc, hp1.2] using hbody1
    have hbody2' : S₂.body = rest +
        {⟨groundFactMk inst.numPreds ⟨cr1.1, by omega⟩, S₁.globalTime + cr1.2⟩} := by
      simpa [S₁, hcr, hcr1.2.1] using hbody2
    have hmem : ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩ ∈ S₁.body := by
      rw [hbody1']; simp
    obtain ⟨j1, hj1, hget1⟩ := (pairs_lookup_iff inst W₁ hW₁ hp1.1 hp1.2 (τ 1)).mp hmem
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hget1
    have hd := rawRuleStep_delta_one (S₂ := S₂) hW₁ j1 hj1 hp1.2 hcr1.2.1 rfl
      (congrArg Prod.fst hget1) (by rw [congrArg Prod.snd hget1]; exact hbody1') hT2 hbody2'
    refine ⟨j1, hj1, ?_, fun c hc' => ?_, hd.trans hraw2⟩
    · rw [list_getD_eq_getElem _ _ hj1, hget1]
    · rw [list_getD_eq_getElem _ _ hj1, hget1]
      exact (evalConstraintBool_slot1_iff c S₁.globalTime (τ 1)
        (hg_bd c hc').1 (hg_bd c hc').2 τ hT0 rfl).mpr (hguard c hc')

private theorem rawRuleStep_iff_11 {inst : GroundPTSInstance} {W₁ W₂ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) {r : GroundRule}
    (hr : r.isValid inst.numPreds inst.Dmax = true)
    {p1 p2 : ℕ} {cr1 : ℕ × ℕ}
    (hc : r.consumed = [p1]) (hp : r.preserved = [p2]) (hcr : r.created = [cr1]) :
    rawRuleStep inst.Dmax r (realizePairs inst W₁) W₂ = true ↔
      ∃ S₂, (r.toInstRule inst.numPreds inst.Dmax hr).AppliesTo (realizeRawDelta inst W₁ hW₁) S₂ ∧
        toRawDelta (toDeltaConfig inst.Dmax S₂) = W₂ := by
  have hparts := GroundRule.isValid_iff.mp hr
  have hp1 := hparts.2.2.1 p1 (by simp [hc])
  have hp2 := hparts.2.2.2.1 p2 (by simp [hp])
  have hcr1 := hparts.2.2.2.2.1 cr1 (by simp [hcr])
  have hg_bd := guard_bounds_of_isValid hr 2 (by simp [hc, hp])
  let S₁ := realizeRawDelta inst W₁ hW₁
  have htT : timeOfPairs (realizePairs inst W₁) = S₁.globalTime :=
    timeOfPairs_realizePairs inst W₁ hW₁
  rw [rawRuleStep_eq_11 hc hp hcr, htT]
  constructor
  · rintro ⟨j1, hj1, j2, hj2, hne, he1p, he2p, hguard, hdelt⟩
    rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
    rw [list_getD_eq_getElem _ _ hj2] at he2p hguard
    let t1 := ((realizePairs inst W₁)[j1]'hj1).2
    let t2 := ((realizePairs inst W₁)[j2]'hj2).2
    have hle2 := (pairs_two_le_iff inst W₁ hW₁ hp1.1 hp1.2 hp2.1 hp2.2 t1 t2).mpr
      ⟨j1, hj1, j2, hj2, hne,
        by rw [List.getElem?_eq_getElem hj1]; exact congrArg some (Prod.ext he1p rfl),
        by rw [List.getElem?_eq_getElem hj2]; exact congrArg some (Prod.ext he2p rfl)⟩
    obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp hle2
    let rest := {⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, t2⟩} + m
    have hbody1 : S₁.body = {⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩} + rest := by
      rw [ofList_two_eq_add, add_assoc] at hm
      exact hm
    let S₂ := mkNextCfgOne S₁ rest (by rw [hbody1]; exact Multiset.le_add_left _ _)
      cr1.1 cr1.2 hcr1.1 hcr1.2.1
    let τ : ℕ → ℕ := fun k => if k = 0 then S₁.globalTime else if k = 1 then t1 else t2
    have hd := rawRuleStep_delta_one (S₂ := S₂) hW₁ j1 hj1 hp1.2 hcr1.2.1 rfl he1p hbody1 rfl rfl
    refine ⟨S₂, ⟨fun _ => groundDummyTerm, τ, rest, fun _ => groundDummyTerm_wellTyped _,
      rfl, ?_, ?_, ?_, rfl, ?_⟩, hd.symm.trans hdelt⟩
    · intro c hc'
      exact (evalConstraintBool_eq_true_iff c S₁.globalTime t1 t2
        (hg_bd c hc').1 (hg_bd c hc').2 τ rfl rfl rfl).mp (hguard c hc')
    · simp only [GroundRule.toInstRule_preserved, hc, hp, List.length_cons, List.length_nil,
        List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        InstantaneousRule.instPre_cons, InstantaneousRule.instPre_nil, groundPatMk_subst,
        hp2.2, ↓reduceIte, τ, rest, Multiset.coe_singleton]
      exact Multiset.le_add_right _ _
    · simpa [S₁, hc, hp1.2, τ] using hbody1
    · simp [S₁, S₂, mkNextCfgOne, hcr, hcr1.2.1]
  · rintro ⟨S₂, ⟨_, τ, rest, -, hT0, hguard, hpres, hbody1, hT2, hbody2⟩, hraw2⟩
    have hbody1' : S₁.body = {⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩} + rest := by
      simpa [S₁, hc, hp1.2] using hbody1
    have hpres' : ({⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩} : Multiset _) ≤ rest := by
      simpa [hc, hp, hp2.2] using hpres
    have hbody2' : S₂.body = rest +
        {⟨groundFactMk inst.numPreds ⟨cr1.1, by omega⟩, S₁.globalTime + cr1.2⟩} := by
      simpa [S₁, hcr, hcr1.2.1] using hbody2
    have hle2 : Multiset.ofList
        [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩,
         ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩] ≤ S₁.body := by
      rw [hbody1', ofList_two_eq_add]
      exact add_le_add le_rfl hpres'
    obtain ⟨j1, hj1, j2, hj2, hne, h1, h2⟩ :=
      (pairs_two_le_iff inst W₁ hW₁ hp1.1 hp1.2 hp2.1 hp2.2 (τ 1) (τ 2)).mp hle2
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at h2
    have hd := rawRuleStep_delta_one (S₂ := S₂) hW₁ j1 hj1 hp1.2 hcr1.2.1 rfl
      (congrArg Prod.fst h1) (by rw [congrArg Prod.snd h1]; exact hbody1') hT2 hbody2'
    refine ⟨j1, hj1, j2, hj2, hne, ?_, ?_, fun c hc' => ?_, hd.trans hraw2⟩
    · rw [list_getD_eq_getElem _ _ hj1, h1]
    · rw [list_getD_eq_getElem _ _ hj2, h2]
    · rw [list_getD_eq_getElem _ _ hj1, list_getD_eq_getElem _ _ hj2, h1, h2]
      exact (evalConstraintBool_eq_true_iff c S₁.globalTime (τ 1) (τ 2)
        (hg_bd c hc').1 (hg_bd c hc').2 τ hT0 rfl rfl).mpr (hguard c hc')

private theorem rawRuleStep_iff_20 {inst : GroundPTSInstance} {W₁ W₂ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) {r : GroundRule}
    (hr : r.isValid inst.numPreds inst.Dmax = true)
    {p1 p2 : ℕ} {cr1 cr2 : ℕ × ℕ}
    (hc : r.consumed = [p1, p2]) (hp : r.preserved = []) (hcr : r.created = [cr1, cr2]) :
    rawRuleStep inst.Dmax r (realizePairs inst W₁) W₂ = true ↔
      ∃ S₂, (r.toInstRule inst.numPreds inst.Dmax hr).AppliesTo (realizeRawDelta inst W₁ hW₁) S₂ ∧
        toRawDelta (toDeltaConfig inst.Dmax S₂) = W₂ := by
  have hparts := GroundRule.isValid_iff.mp hr
  have hp1 := hparts.2.2.1 p1 (by simp [hc])
  have hp2 := hparts.2.2.1 p2 (by simp [hc])
  have hcr1 := hparts.2.2.2.2.1 cr1 (by simp [hcr])
  have hcr2 := hparts.2.2.2.2.1 cr2 (by simp [hcr])
  have hg_bd := guard_bounds_of_isValid hr 2 (by simp [hc, hp])
  let S₁ := realizeRawDelta inst W₁ hW₁
  have htT : timeOfPairs (realizePairs inst W₁) = S₁.globalTime :=
    timeOfPairs_realizePairs inst W₁ hW₁
  rw [rawRuleStep_eq_20 hc hp hcr, htT]
  constructor
  · rintro ⟨j1, hj1, j2, hj2, hne, he1p, he2p, hguard, hdelt⟩
    rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
    rw [list_getD_eq_getElem _ _ hj2] at he2p hguard
    let t1 := ((realizePairs inst W₁)[j1]'hj1).2
    let t2 := ((realizePairs inst W₁)[j2]'hj2).2
    have hle2 := (pairs_two_le_iff inst W₁ hW₁ hp1.1 hp1.2 hp2.1 hp2.2 t1 t2).mpr
      ⟨j1, hj1, j2, hj2, hne,
        by rw [List.getElem?_eq_getElem hj1]; exact congrArg some (Prod.ext he1p rfl),
        by rw [List.getElem?_eq_getElem hj2]; exact congrArg some (Prod.ext he2p rfl)⟩
    obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hle2
    let S₂ := mkNextCfgTwo S₁ rest (by rw [hrest]; exact Multiset.le_add_left _ _)
      cr1.1 cr1.2 cr2.1 cr2.2 hcr1.1 hcr1.2.1 hcr2.1 hcr2.2.1
    let τ : ℕ → ℕ := fun k => if k = 0 then S₁.globalTime else if k = 1 then t1 else t2
    have hd := rawRuleStep_delta_two (S₂ := S₂) hW₁ j1 j2 hj1 hj2 hne hp1.2 hp2.2 hcr1.2.1 hcr2.2.1
      rfl he1p he2p hrest rfl rfl
    refine ⟨S₂, ⟨fun _ => groundDummyTerm, τ, rest, fun _ => groundDummyTerm_wellTyped _,
      rfl, ?_, ?_, ?_, rfl, ?_⟩, hd.symm.trans hdelt⟩
    · intro c hc'
      exact (evalConstraintBool_eq_true_iff c S₁.globalTime t1 t2
        (hg_bd c hc').1 (hg_bd c hc').2 τ rfl rfl rfl).mp (hguard c hc')
    · simp only [GroundRule.toInstRule_preserved, hp, List.zipIdx_nil, List.map_nil,
        InstantaneousRule.instPre_nil, Multiset.coe_nil]
      exact Multiset.zero_le _
    · simpa [S₁, hc, hp1.2, hp2.2, τ] using hrest
    · simp [S₁, S₂, mkNextCfgTwo, hcr, hcr1.2.1, hcr2.2.1]
  · rintro ⟨S₂, ⟨_, τ, rest, -, hT0, hguard, -, hbody1, hT2, hbody2⟩, hraw2⟩
    have hbody1' : S₁.body = Multiset.ofList
        [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩,
         ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩] + rest := by
      simpa [S₁, hc, hp1.2, hp2.2] using hbody1
    have hbody2' : S₂.body = rest + Multiset.ofList
        [⟨groundFactMk inst.numPreds ⟨cr1.1, by omega⟩, S₁.globalTime + cr1.2⟩,
         ⟨groundFactMk inst.numPreds ⟨cr2.1, by omega⟩, S₁.globalTime + cr2.2⟩] := by
      simpa [S₁, hcr, hcr1.2.1, hcr2.2.1] using hbody2
    have hle2 : Multiset.ofList
        [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, τ 1⟩,
         ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, τ 2⟩] ≤ S₁.body := by
      rw [hbody1']; exact Multiset.le_add_right _ _
    obtain ⟨j1, hj1, j2, hj2, hne, h1, h2⟩ :=
      (pairs_two_le_iff inst W₁ hW₁ hp1.1 hp1.2 hp2.1 hp2.2 (τ 1) (τ 2)).mp hle2
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at h2
    have hd := rawRuleStep_delta_two (S₂ := S₂) hW₁ j1 j2 hj1 hj2 hne hp1.2 hp2.2 hcr1.2.1 hcr2.2.1
      rfl (congrArg Prod.fst h1) (congrArg Prod.fst h2)
      (by rw [congrArg Prod.snd h1, congrArg Prod.snd h2]; exact hbody1') hT2 hbody2'
    refine ⟨j1, hj1, j2, hj2, hne, ?_, ?_, fun c hc' => ?_, hd.trans hraw2⟩
    · rw [list_getD_eq_getElem _ _ hj1, h1]
    · rw [list_getD_eq_getElem _ _ hj2, h2]
    · rw [list_getD_eq_getElem _ _ hj1, list_getD_eq_getElem _ _ hj2, h1, h2]
      exact (evalConstraintBool_eq_true_iff c S₁.globalTime (τ 1) (τ 2)
        (hg_bd c hc').1 (hg_bd c hc').2 τ hT0 rfl rfl).mpr (hguard c hc')

private theorem rawRuleStep_iff {inst : GroundPTSInstance} {W₁ W₂ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) {r : GroundRule}
    (hr : r.isValid inst.numPreds inst.Dmax = true) :
    rawRuleStep inst.Dmax r (realizePairs inst W₁) W₂ = true ↔
      ∃ S₂, (r.toInstRule inst.numPreds inst.Dmax hr).AppliesTo (realizeRawDelta inst W₁ hW₁) S₂ ∧
        toRawDelta (toDeltaConfig inst.Dmax S₂) = W₂ := by
  have hparts := GroundRule.isValid_iff.mp hr
  have hc_pos := hparts.1.1
  have htot := hparts.1.2
  have hcr_len := hparts.2.1
  cases hc : r.consumed with
  | nil => simp [hc] at hc_pos
  | cons p1 rc =>
    cases rc with
    | nil =>
      cases hcr : r.created with
      | nil => simp [hc, hcr] at hcr_len
      | cons cr1 cr_rest =>
        cases cr_rest with
        | cons _ _ => simp [hc, hcr] at hcr_len
        | nil =>
          cases hp : r.preserved with
          | nil => exact rawRuleStep_iff_10 hW₁ hr hc hp hcr
          | cons p2 rp =>
            cases rp with
            | cons _ _ => simp [hc, hp] at htot; omega
            | nil => exact rawRuleStep_iff_11 hW₁ hr hc hp hcr
    | cons p2 rc2 =>
      cases rc2 with
      | cons _ _ => simp [hc] at htot; omega
      | nil =>
        have hp : r.preserved = [] := by
          cases hpr : r.preserved with
          | nil => rfl
          | cons _ _ => simp [hc, hpr] at htot
        cases hcr : r.created with
        | nil => simp [hc, hcr] at hcr_len
        | cons cr1 cr_rest =>
          cases cr_rest with
          | nil => simp [hc, hcr] at hcr_len
          | cons cr2 cr_rest2 =>
            cases cr_rest2 with
            | cons _ _ => simp [hc, hcr] at hcr_len
            | nil => exact rawRuleStep_iff_20 hW₁ hr hc hp hcr

/-! ### Tick Preservation and Lazy-Step Soundness/Completeness -/

private theorem deltaOfPairs_tickPairs (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) :
    deltaOfPairs inst.Dmax (tickPairs (realizePairs inst W)) =
      toRawDelta (toDeltaConfig inst.Dmax (realizeRawDelta inst W hW).tick) := by
  have hp_bd := (rawValid_iff.mp hW).2.2.1
  have hrp_bd : ∀ pt ∈ realizePairs inst W, pt.1 ≤ inst.numPreds := by
    intro pt hpt
    rcases (mem_realizePairs_iff inst W pt).mp hpt with ⟨k, hk, rfl⟩
    rw [list_getD_eq_getElem _ _ hk]
    exact hp_bd _ (List.getElem_mem hk)
  let S := realizeRawDelta inst W hW
  have hprops := realizeRawDelta_props inst W hW
  let toTF : ℕ × ℕ → TimestampedFact (GroundFact (GroundSig inst.numPreds)) := fun pt =>
    ⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
      by split_ifs <;> omega⟩, pt.2⟩
  apply deltaOfPairs_eq_toRawDelta S.tick
  · intro pt hpt
    rw [tickPairs_eq_map] at hpt
    rcases List.mem_map.mp hpt with ⟨x, hx, rfl⟩
    split_ifs
    · exact Nat.zero_le _
    · exact hrp_bd x hx
  · have htick_fn : ∀ x ∈ realizePairs inst W,
        toTF (if decide (x.1 = 0) then (0, x.2 + 1) else x) =
        (if toTF x = ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime⟩ then
          ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime + 1⟩
         else toTF x) := by
      intro x hx
      have hxb := hrp_bd x hx
      by_cases hx0 : x.1 = 0
      · have hxt : x.2 = S.globalTime := by
          have hmem : toTF x ∈ S.toMultiset := by
            rw [← hprops.2.2.2, Multiset.mem_coe]
            exact List.mem_map.mpr ⟨x, hx, rfl⟩
          rcases (S.mem_toMultiset_iff _).mp hmem with heq | hbody
          · exact congrArg TimestampedFact.time heq
          · exact False.elim (S.body_nonTime _ hbody (by simp [toTF, hx0]; rfl))
        simp [toTF, groundFact_time_eq_mk, hx0, hxt]
      · have hne : toTF x ≠ ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime⟩ := by
          intro h
          have hv := congrArg (fun y => y.fact.pred.val) h
          simp only [toTF, groundFactMk_pred, GroundFact.time_pred, GroundSig_timePred, hxb,
            ↓reduceIte] at hv
          exact hx0 hv
        simp [hx0, hne]
    have hmap : ((tickPairs (realizePairs inst W)).map toTF) =
        ((realizePairs inst W).map toTF).map fun tf =>
          if tf = ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime⟩ then
            ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime + 1⟩
          else tf := by
      rw [tickPairs_eq_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => htick_fn x hx
    rw [hmap, ← Multiset.map_coe, hprops.2.2.2, Configuration.toMultiset_eq_singleton_add,
      Multiset.map_add, Multiset.map_singleton, ite_eq_left rfl]
    have hbody_id : S.body.map (fun tf =>
        if tf = ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime⟩ then
          ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime + 1⟩
        else tf) = S.body := by
      conv_rhs => rw [← Multiset.map_id S.body]
      refine Multiset.map_congr rfl fun tf htf => ?_
      have hne : tf ≠ ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime⟩ := fun h =>
        S.body_nonTime tf htf (congrArg (fun y => y.fact.pred) h)
      simp [hne]
    rw [hbody_id]
    rfl

/-- Soundness and completeness of `rawLazyStepWith` against `DeltaLazyStepWith`. -/
theorem rawLazyStepWith_iff {inst : GroundPTSInstance} (hval : inst.isValid = true)
    {isTick : Bool} {W₁ W₂ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) (hW₂ : rawValid inst W₂ = true) :
    rawLazyStepWith inst isTick W₁ W₂ = true ↔
      DeltaLazyStepWith inst.toTimedMSR inst.Dmax isTick
        (ofRawDelta inst W₁ hW₁) (ofRawDelta inst W₂ hW₂) := by
  have hrules := (GroundPTSInstance.isValid_iff.mp hval).2.1
  have hprops₁ := realizeRawDelta_props inst W₁ hW₁
  let S₁ := realizeRawDelta inst W₁ hW₁
  have hsome_iff : (inst.rules.any fun r => rawRuleEnabled r (realizePairs inst W₁)) = true ↔
      inst.toTimedMSR.SomeInstEnabled S₁ := by
    rw [TimedMSR.someInstEnabled_iff]
    simp only [List.any_eq_true, GroundPTSInstance.toTimedMSR_rules, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr_mem, hen⟩
      have hr := hrules r hr_mem
      obtain ⟨S₂, hstep⟩ := (rawRuleEnabled_iff hW₁ hr).mp hen
      exact ⟨r.toInstRule inst.numPreds inst.Dmax hr, ⟨r, hr_mem, hr, rfl⟩, S₂, hstep⟩
    · rintro ⟨_, ⟨r, hr_mem, hr, rfl⟩, S₂, hstep⟩
      exact ⟨r, hr_mem, (rawRuleEnabled_iff hW₁ hr).mpr ⟨S₂, hstep⟩⟩
  cases isTick
  · rw [rawLazyStepWith_false_iff]
    constructor
    · rintro ⟨r, hr_mem, hstep⟩
      have hr := hrules r hr_mem
      obtain ⟨S₂, hap, hraw2⟩ := (rawRuleStep_iff hW₁ hr).mp hstep
      have hfb₂ : S₂.FutureBounded inst.Dmax :=
        TimedMSR.Step.futureBounded inst.toTimedMSR_offsetsBounded hprops₁.1
          (Or.inr ⟨_, ⟨r, hr_mem, hr, rfl⟩, hap⟩)
      have hcard₂ : S₂.card = inst.initFacts.length + 1 := by
        have hbal := balanced_step_card inst.toTimedMSR_isProgressive.1
          (Or.inr ⟨_, ⟨r, hr_mem, hr, rfl⟩, hap⟩)
        exact hbal.trans hprops₁.2.1
      have hdelta₂ : toDeltaConfig inst.Dmax S₂ = ofRawDelta inst W₂ hW₂ := by
        rw [← ofRawDelta_toRawDelta S₂ hfb₂ hcard₂]
        congr 1
      have hT : S₂.globalTime = S₁.globalTime := by
        rcases hap with ⟨-, -, -, -, -, -, -, -, hT, -⟩; exact hT
      exact ⟨S₁, S₂, hprops₁.1, hprops₁.2.2.1, hdelta₂,
        Or.inl ⟨_, ⟨r, hr_mem, hr, rfl⟩, hap⟩, by simp [hT]⟩
    · intro hdl
      rw [← hprops₁.2.2.1] at hdl
      obtain ⟨S₂, -, hdelta₂, hlazy, hlab⟩ :=
        deltaLazyStepWith_lift inst.toTimedMSR_offsetsBounded hprops₁.1 hdl
      rcases hlazy with ⟨_, ⟨r, hr_mem, hr, rfl⟩, hap⟩ | ⟨-, rfl⟩
      · refine ⟨r, hr_mem, (rawRuleStep_iff hW₁ hr).mpr ⟨S₂, hap, ?_⟩⟩
        rw [hdelta₂, toRawDelta_ofRawDelta]
      · exfalso
        have hlt : S₁.globalTime < S₁.tick.globalTime := Nat.lt_succ_self _
        have hf := hlab.mpr hlt
        cases hf
  · rw [rawLazyStepWith_true_iff]
    constructor
    · rintro ⟨hno, htick⟩
      have hno' : ¬ inst.toTimedMSR.SomeInstEnabled S₁ := fun h => by
        rw [hsome_iff.mpr h] at hno; cases hno
      have hfb₂ : S₁.tick.FutureBounded inst.Dmax := hprops₁.1.tick
      have hcard₂ : S₁.tick.card = inst.initFacts.length + 1 := by
        rw [Configuration.card_tick]; exact hprops₁.2.1
      have hraw2 : toRawDelta (toDeltaConfig inst.Dmax S₁.tick) = W₂ := by
        rw [← deltaOfPairs_tickPairs inst W₁ hW₁, htick]
      have hdelta₂ : toDeltaConfig inst.Dmax S₁.tick = ofRawDelta inst W₂ hW₂ := by
        rw [← ofRawDelta_toRawDelta S₁.tick hfb₂ hcard₂]
        congr 1
      exact ⟨S₁, S₁.tick, hprops₁.1, hprops₁.2.2.1, hdelta₂, Or.inr ⟨hno', rfl⟩, by simp⟩
    · intro hdl
      rw [← hprops₁.2.2.1] at hdl
      obtain ⟨S₂, -, hdelta₂, hlazy, hlab⟩ :=
        deltaLazyStepWith_lift inst.toTimedMSR_offsetsBounded hprops₁.1 hdl
      have hlt : S₁.globalTime < S₂.globalTime := hlab.mp rfl
      rcases hlazy with ⟨r, hr, hap⟩ | ⟨hno, rfl⟩
      · exfalso
        rcases hap with ⟨-, -, -, -, -, -, -, -, hT, -⟩
        change S₂.globalTime = S₁.globalTime at hT
        omega
      · refine ⟨?_, ?_⟩
        · cases h : inst.rules.any (fun r => rawRuleEnabled r (realizePairs inst W₁))
          · rfl
          · exact False.elim (hno (hsome_iff.mp h))
        · rw [deltaOfPairs_tickPairs inst W₁ hW₁, hdelta₂, toRawDelta_ofRawDelta]

/-- Soundness and completeness of `rawLazyStep` against `DeltaLazyStep`. -/
theorem rawLazyStep_iff {inst : GroundPTSInstance} (hval : inst.isValid = true)
    {W₁ W₂ : RawDeltaConfig}
    (hW₁ : rawValid inst W₁ = true) (hW₂ : rawValid inst W₂ = true) :
    rawLazyStep inst W₁ W₂ = true ↔
      DeltaLazyStep inst.toTimedMSR inst.Dmax
        (ofRawDelta inst W₁ hW₁) (ofRawDelta inst W₂ hW₂) := by
  rw [rawLazyStep_eq_true_iff, deltaLazyStep_iff, Bool.exists_bool,
    rawLazyStepWith_iff hval hW₁ hW₂, rawLazyStepWith_iff hval hW₁ hW₂]

end Papers.arxiv_1606_07886
