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

public import Papers.arxiv_1606_07886.GroundPTS
public import CslibFrontier.Logics.Propositional.CNF

/-!
# Appendix G Clause-Chain Encoding and Critical-Pattern Counterexample

This module formalizes the Appendix G sequential clause-chain encoding (`encodeSATAppendixG`) of
Kanovich et al. (`arXiv:1606.07886`, Appendix G, `main.tex:1349-1370`) together with its literal
critical-pattern variant (`encodeSATAppendixG_literal`) and proves under standard Lean axioms that
the literal critical pattern `⟨{Start@T₁, I_j@T₂}, {T₂ ≥ T₁ + n}⟩` (`main.tex:1367`, omitting
`Time@T` and using offset `n` instead of `n + 1`) exhibits both a false negative on a tautological
2-clause formula and a false positive on an unsatisfiable 2-clause formula.

## Main definitions

* `Papers.arxiv_1606_07886.encodeSATAppendixG`: repaired Appendix G sequential clause-chain
  encoding using `⟨{Time@T, Start@T₁, I_j@T₂}, {T ≥ T₁ + (n + 1)}⟩`.
* `Papers.arxiv_1606_07886.encodeSATAppendixG_literal`: literal `main.tex:1367` variant using
  `⟨{Start@T₁, I_j@T₂}, {T₂ ≥ T₁ + n}⟩`.

## Main results

* `Papers.arxiv_1606_07886.appendixG_literal_crit_counterexample`: public disproof witnessing
  both the false-negative and false-positive failures of literal `main.tex:1367`.
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Logic.PL

/-- Repaired Appendix G sequential clause-chain encoding of a CNF formula `φ` (with `n = φ.length`,
time bound `n + 1`, and repaired critical patterns
`⟨{Time@T, Start@T₁, I_j@T₂}, {T ≥ T₁ + (n + 1)}⟩` for `j < n`). -/
@[expose] def encodeSATAppendixG (φ : CNF ℕ) : GroundPTSInstance :=
  let V := φ.vars
  let nV := V.length
  let nC := φ.length
  { numPreds := 1 + 3 * nV + (nC + 1)
    Dmax := nC + 1
    initTime := 0
    initFacts :=
      (1, 0) :: (2 + 3 * nV, 0) :: ((List.range nV).map fun i => (2 + 3 * i, 0))
    rules :=
      ((List.range nV).flatMap fun i =>
        [{ consumed := [2 + 3 * i]
           preserved := []
           created := [(2 + 3 * i + 1, 1)]
           guard := [TimeConstraint.ge 0 1] },
         { consumed := [2 + 3 * i]
           preserved := []
           created := [(2 + 3 * i + 2, 1)]
           guard := [TimeConstraint.ge 0 1] }]) ++
      (φ.zipIdx.flatMap fun cj =>
        cj.1.map fun lit =>
          { consumed := [2 + 3 * nV + cj.2]
            preserved := [if lit.2 then 2 + 3 * (V.idxOf lit.1) + 2
                          else 2 + 3 * (V.idxOf lit.1) + 1]
            created := [(2 + 3 * nV + (cj.2 + 1), 1)]
            guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] })
    crit := (List.range nC).map fun j =>
      { useTime := true
        preds := [1, 2 + 3 * nV + j]
        guard := [{ lhs := 0, rhs := 1, op := .geAdd, offset := nC + 1 }] } }

/-- Literal Appendix G encoding (`main.tex:1367`), using the un-repaired critical patterns
`⟨{Start@T₁, I_j@T₂}, {T₂ ≥ T₁ + n}⟩` (`useTime := false`, `offset := φ.length`) for
`j < φ.length`. -/
@[expose] def encodeSATAppendixG_literal (φ : CNF ℕ) : GroundPTSInstance :=
  let base := encodeSATAppendixG φ
  { base with
    crit := (List.range φ.length).map fun j =>
      { useTime := false
        preds := [1, 2 + 3 * φ.vars.length + j]
        guard := [{ lhs := 2, rhs := 1, op := .geAdd, offset := φ.length }] } }

private theorem pred_eq_of_mk_eq' {n : ℕ} {p q : Fin (n + 1)} {t₁ t₂ : ℕ}
    (h : (⟨groundFactMk n p, t₁⟩ : TimestampedFact (GroundFact (GroundSig n))) =
      ⟨groundFactMk n q, t₂⟩) : p.val = q.val ∧ t₁ = t₂ :=
  ⟨by simpa using congrArg (fun x => x.fact.pred.val) h,
    congrArg TimestampedFact.time h⟩

private theorem groundRule_10_step {inst : GroundPTSInstance}
    {r : GroundRule} (hr_mem : r ∈ inst.rules) (hr_val : r.isValid inst.numPreds inst.Dmax = true)
    {p q d : ℕ} (hc : r.consumed = [p]) (hp : r.preserved = []) (hcr : r.created = [(q, d)])
    (hg : r.guard = [TimeConstraint.ge 0 1])
    {S : Configuration (GroundSig inst.numPreds)} {t1 : ℕ}
    (hp_le : p ≤ inst.numPreds) (hq_le : q ≤ inst.numPreds) (hq_pos : 1 ≤ q)
    (ht1 : t1 ≤ S.globalTime)
    {rest : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds)))}
    (hbody : S.body = {⟨groundFactMk inst.numPreds ⟨p, Nat.lt_succ_of_le hp_le⟩, t1⟩} + rest) :
    ∃ S' : Configuration (GroundSig inst.numPreds),
      S'.globalTime = S.globalTime ∧
      S'.body = rest + {⟨groundFactMk inst.numPreds ⟨q, Nat.lt_succ_of_le hq_le⟩,
        S.globalTime + d⟩} ∧
      inst.toTimedMSR.LazyStep S S' := by
  let S' : Configuration (GroundSig inst.numPreds) :=
    { globalTime := S.globalTime
      body := rest +
        {⟨groundFactMk inst.numPreds ⟨q, Nat.lt_succ_of_le hq_le⟩, S.globalTime + d⟩}
      body_nonTime := by
        intro tf htf heq
        rcases Multiset.mem_add.mp htf with hr' | hq'
        · exact S.body_nonTime tf (by rw [hbody]; exact Multiset.mem_add.mpr (Or.inr hr')) heq
        · rw [Multiset.mem_singleton] at hq'; subst hq'
          have hv := congrArg Fin.val heq
          simp only [groundFactMk_pred, GroundSig_timePred] at hv; omega
      body_wellTyped := by
        intro tf htf
        rcases Multiset.mem_add.mp htf with hr' | hq'
        · exact S.body_wellTyped tf (by rw [hbody]; exact Multiset.mem_add.mpr (Or.inr hr'))
        · rw [Multiset.mem_singleton] at hq'; subst hq'
          exact groundFactMk_wellTyped _ _ }
  refine ⟨S', rfl, rfl, Or.inl ⟨r.toInstRule inst.numPreds inst.Dmax hr_val,
    ⟨r, hr_mem, hr_val, rfl⟩, fun _ => groundDummyTerm,
    fun k => if k = 0 then S.globalTime else t1, rest,
    fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_, rfl, ?_⟩⟩
  · intro c hcm
    simp only [GroundRule.toInstRule_guard, hg, List.mem_singleton] at hcm; subst hcm
    simpa using ht1
  · simp only [GroundRule.toInstRule_preserved, hp, List.zipIdx_nil, List.map_nil,
      InstantaneousRule.instPre_nil, Multiset.coe_nil]; exact Multiset.zero_le _
  · simpa [hc, hp_le] using hbody
  · simp [S', hcr, hq_le]

private theorem groundRule_11_enabled {inst : GroundPTSInstance}
    {r : GroundRule} (hr_mem : r ∈ inst.rules) (hr_val : r.isValid inst.numPreds inst.Dmax = true)
    {p1 p2 : ℕ} (hc : r.consumed = [p1]) (hp : r.preserved = [p2])
    (hg : r.guard = [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2])
    {S : Configuration (GroundSig inst.numPreds)} {t1 t2 : ℕ}
    (hp1_le : p1 ≤ inst.numPreds) (hp2_le : p2 ≤ inst.numPreds)
    (ht1 : t1 ≤ S.globalTime) (ht2 : t2 ≤ S.globalTime)
    (hne : p1 ≠ p2)
    (h1 : ⟨groundFactMk inst.numPreds ⟨p1, Nat.lt_succ_of_le hp1_le⟩, t1⟩ ∈ S.body)
    (h2 : ⟨groundFactMk inst.numPreds ⟨p2, Nat.lt_succ_of_le hp2_le⟩, t2⟩ ∈ S.body) :
    inst.toTimedMSR.SomeInstEnabled S := by
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem h1
  have h2r : ⟨groundFactMk inst.numPreds ⟨p2, Nat.lt_succ_of_le hp2_le⟩, t2⟩ ∈ rest := by
    rw [hrest, Multiset.mem_cons] at h2
    rcases h2 with heq | hr
    · exact False.elim (hne (pred_eq_of_mk_eq' heq).1.symm)
    · exact hr
  refine ⟨r.toInstRule inst.numPreds inst.Dmax hr_val, ⟨r, hr_mem, hr_val, rfl⟩, ?_⟩
  rw [InstantaneousRule.enabledAt_iff]
  refine ⟨fun _ => groundDummyTerm,
    fun k => if k = 0 then S.globalTime else if k = 1 then t1 else t2, rest,
    fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_⟩
  · intro c hcm
    simp only [GroundRule.toInstRule_guard, hg, List.mem_cons, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | rfl
    · simpa using ht1
    · simpa using ht2
  · simp only [GroundRule.toInstRule_preserved, hc, hp, List.length_cons, List.length_nil,
      List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      InstantaneousRule.instPre_cons, InstantaneousRule.instPre_nil, groundPatMk_subst,
      hp2_le, ↓reduceIte, Multiset.coe_singleton]
    exact Multiset.singleton_le.mpr h2r
  · rw [hrest, ← Multiset.singleton_add]
    simp [hc, hp1_le]

/-- **Counterexample to the literal Appendix G critical pattern (`main.tex:1367`)**: under the
literal Appendix G critical pattern `⟨{Start@T₁, I_j@T₂}, {T₂ ≥ T₁ + n}⟩` (`j < n`, without
`Time@T` and with offset `n` rather than `n + 1`), the encoding fails in both directions on
2-clause formulas:

1. **False negative**: on the tautological 2-clause SAT formula `φ_taut = (v₀ ∨ ¬v₀) ∧ (v₀ ∨ ¬v₀)`,
   every lazy trace with at least `2` ticks hits a critical configuration (at `T = 1`, clause 0
   fires `I_0@0 → I_1@2`, which immediately satisfies `T₂ = 2 ≥ 0 + 2 = T₁ + n` with `1 < 2`).
2. **False positive**: on the 2-clause UNSAT formula `φ_unsat = v₀ ∧ ¬v₀`, setting `v₀ = false`
   stalls `I_0@0` forever (`T₂ = 0 < 0 + 2 = T₁ + n`), producing an infinite compliant lazy trace
   (hence both realizable and `k`-time-bounded realizable for every `k : ℕ`). -/
theorem appendixG_literal_crit_counterexample :
    let φ_taut : CNF ℕ := [[(0, true), (0, false)], [(0, true), (0, false)]]
    let φ_unsat : CNF ℕ := [[(0, true)], [(0, false)]]
    (φ_taut.Satisfiable ∧
      (encodeSATAppendixG_literal φ_taut).isValid = true ∧
      ∀ k ≥ 2, ¬ TimeBoundedRealizable k
        (encodeSATAppendixG_literal φ_taut).toTimedMSR
        (encodeSATAppendixG_literal φ_taut).toCriticalSpec
        (encodeSATAppendixG_literal φ_taut).toInitConfig) ∧
    (¬ φ_unsat.Satisfiable ∧
      (encodeSATAppendixG_literal φ_unsat).isValid = true ∧
      Realizable
        (encodeSATAppendixG_literal φ_unsat).toTimedMSR
        (encodeSATAppendixG_literal φ_unsat).toCriticalSpec
        (encodeSATAppendixG_literal φ_unsat).toInitConfig ∧
      ∀ k : ℕ, TimeBoundedRealizable k
        (encodeSATAppendixG_literal φ_unsat).toTimedMSR
        (encodeSATAppendixG_literal φ_unsat).toCriticalSpec
        (encodeSATAppendixG_literal φ_unsat).toInitConfig) := by
  dsimp only
  let φ_taut : CNF ℕ := [[(0, true), (0, false)], [(0, true), (0, false)]]
  let φ_unsat : CNF ℕ := [[(0, true)], [(0, false)]]
  have hisValid_lit : ∀ φ : CNF ℕ, (encodeSATAppendixG_literal φ).isValid = true := by
    intro φ
    rw [GroundPTSInstance.isValid_iff]
    simp only [encodeSATAppendixG_literal, encodeSATAppendixG]
    refine ⟨?_, ?_, ?_⟩
    · intro pt hpt
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hpt
      rcases hpt with rfl | rfl | ⟨i, hi, rfl⟩ <;>
        (dsimp only; exact ⟨by omega, by omega, by omega⟩)
    · intro r hr
      rw [GroundRule.isValid_iff]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at hr
      rcases hr with ⟨i, hi, rfl | rfl⟩ | ⟨⟨c, j⟩, hcj, lit, hlit, rfl⟩
      · refine ⟨⟨by simp, by simp⟩, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨by omega, by omega⟩
        · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
          exact ⟨by omega, by omega, by omega⟩
        · exact ⟨(2 + 3 * i + 1, 1), by simp, le_rfl⟩
        · exact ⟨by simp, Or.inl rfl⟩
        · intro gc hgc; simp only [List.mem_singleton] at hgc; subst hgc
          simp only [TimeConstraint.ge_lhs, TimeConstraint.ge_rhs, TimeConstraint.ge_offset,
            List.length_cons, List.length_nil]
          exact ⟨by omega, by omega, by omega⟩
      · refine ⟨⟨by simp, by simp⟩, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨by omega, by omega⟩
        · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
          exact ⟨by omega, by omega, by omega⟩
        · exact ⟨(2 + 3 * i + 2, 1), by simp, le_rfl⟩
        · exact ⟨by simp, Or.inl rfl⟩
        · intro gc hgc; simp only [List.mem_singleton] at hgc; subst hgc
          simp only [TimeConstraint.ge_lhs, TimeConstraint.ge_rhs, TimeConstraint.ge_offset,
            List.length_cons, List.length_nil]
          exact ⟨by omega, by omega, by omega⟩
      · rcases List.mem_iff_getElem.mp hcj with ⟨k', hk', heq⟩
        rw [List.length_zipIdx] at hk'
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        simp only [List.getElem_zipIdx, Nat.zero_add] at h1 h2
        have hj : j < φ.length := by omega
        have hc_mem : c ∈ φ := h1 ▸ List.getElem_mem hk'
        have hvar_mem : lit.1 ∈ φ.vars :=
          CNF.mem_vars.mpr ⟨c, hc_mem, lit.2, by rcases lit with ⟨v, b⟩; exact hlit⟩
        have hidx_lt : φ.vars.idxOf lit.1 < φ.vars.length :=
          List.idxOf_lt_length_iff.mpr hvar_mem
        refine ⟨⟨by simp, by simp⟩, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨by omega, by omega⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp
          cases lit.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega⟩
        · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
          exact ⟨by omega, by omega, by omega⟩
        · exact ⟨(2 + 3 * φ.vars.length + (j + 1), 1), by simp, le_rfl⟩
        · exact ⟨by simp, Or.inl rfl⟩
        · intro gc hgc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgc
          rcases hgc with rfl | rfl <;>
            simp only [TimeConstraint.ge_lhs, TimeConstraint.ge_rhs, TimeConstraint.ge_offset,
              List.length_cons, List.length_nil] <;>
            exact ⟨by omega, by omega, by omega⟩
    · intro pat hpat
      simp only [List.mem_map, List.mem_range] at hpat
      rcases hpat with ⟨j, hj, rfl⟩
      rw [GroundCritPattern.isValid_iff]
      refine ⟨by simp, ?_, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
      · intro gc hgc; simp only [List.mem_singleton] at hgc; subst hgc
        dsimp only
        exact ⟨Or.inr ⟨by omega, by omega⟩, by simp, by simp, by omega⟩
  have hval_taut : (encodeSATAppendixG_literal φ_taut).isValid = true := hisValid_lit φ_taut
  have hval_unsat : (encodeSATAppendixG_literal φ_unsat).isValid = true := hisValid_lit φ_unsat
  refine ⟨⟨⟨fun _ => true, by decide⟩, hval_taut, ?_⟩, ⟨?_, hval_unsat, ?_⟩⟩
  · -- False negative on `φ_taut`: every lazy trace with `k ≥ 2` ticks hits `I_1@2`!
    intro k hk ⟨L, P, hPlazy, hcomp, hticks⟩
    let inst := encodeSATAppendixG_literal φ_taut
    let mkF (p t : ℕ) (hp : p ≤ inst.numPreds) :
        TimestampedFact (GroundFact (GroundSig inst.numPreds)) :=
      ⟨groundFactMk inst.numPreds ⟨p, Nat.lt_succ_of_le hp⟩, t⟩
    have hb0_taut : inst.toInitConfig.body = Multiset.ofList
        [mkF 1 0 (by decide), mkF 14 0 (by decide), mkF 2 0 (by decide),
         mkF 5 0 (by decide), mkF 8 0 (by decide), mkF 11 0 (by decide)] := by
      have hb := inst.toInitBodyList_eq_map hval_taut
      change Multiset.ofList inst.toInitBodyList = _
      rw [hb]; rfl
    have hgtL : 2 ≤ (P.cfg (Fin.last L)).globalTime := by
      have h := P.last_globalTime_eq
      have hinit : (encodeSATAppendixG_literal φ_taut).toInitConfig.globalTime = 0 := rfl
      omega
    have hgt0 : (P.cfg 0).globalTime = 0 := by rw [P.start_eq]; rfl
    have hrule_val : ∀ r ∈ inst.rules, r.isValid inst.numPreds inst.Dmax = true :=
      (GroundPTSInstance.isValid_iff.mp hval_taut).2.1
    have hcrit_val : ∀ pat ∈ inst.crit, pat.isValid inst.numPreds inst.Dmax = true :=
      (GroundPTSInstance.isValid_iff.mp hval_taut).2.2
    -- Find the first tick `i1` from `globalTime = 1` to `globalTime = 2`.
    have hex1 : ∃ m : ℕ, ∃ hm : m ≤ L, 1 < (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).globalTime :=
      ⟨L, le_rfl, by simpa [Fin.last] using Nat.lt_of_lt_of_le (by omega : 1 < 2) hgtL⟩
    classical
    set m1 := Nat.find hex1 with hm1_def
    have hspec : ∃ hm : m1 ≤ L, 1 < (P.cfg ⟨m1, Nat.lt_succ_of_le hm⟩).globalTime :=
      Nat.find_spec hex1
    obtain ⟨hm1L, hm1_gt⟩ := hspec
    have hm1_pos : 0 < m1 := by
      by_contra h0
      have hze : (⟨m1, Nat.lt_succ_of_le hm1L⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp; omega)
      rw [hze, hgt0] at hm1_gt; omega
    have hm1_prev : (P.cfg ⟨m1 - 1, by omega⟩).globalTime ≤ 1 := by
      by_contra hgt'
      have hmin := Nat.find_min hex1 (by omega : m1 - 1 < Nat.find hex1)
      exact hmin ⟨by omega, by omega⟩
    let i1 : Fin L := ⟨m1 - 1, by omega⟩
    have hi1_cast : i1.castSucc = ⟨m1 - 1, by omega⟩ := rfl
    have hi1_succ : i1.succ = ⟨m1, Nat.lt_succ_of_le hm1L⟩ := Fin.ext (by simp [i1]; omega)
    have hi1_T : (P.cfg i1.castSucc).globalTime = 1 ∧ ¬ inst.toTimedMSR.SomeInstEnabled
        (P.cfg i1.castSucc) := by
      rcases hPlazy i1 with
        ⟨_, -, _, _, _, -, -, -, -, -, hTeq, -⟩ | ⟨hno, htick⟩
      · rw [hi1_cast, hi1_succ] at hTeq; omega
      · rw [hi1_succ] at htick
        have heq : (P.cfg ⟨m1, Nat.lt_succ_of_le hm1L⟩).globalTime =
            (P.cfg i1.castSucc).globalTime + 1 := by rw [htick]; rfl
        rw [hi1_cast] at heq ⊢
        exact ⟨by omega, hno⟩
    -- Static rule summary for `encodeSATAppendixG_literal φ_taut`.
    have hrules_all : ∀ r ∈ inst.rules,
        (∀ cd ∈ r.created, 1 ≤ cd.2) ∧ 1 ∉ r.consumed ∧ 3 ∉ r.consumed ∧ 4 ∉ r.consumed ∧
        (r.consumed = [14] → (r.preserved = [4] ∨ r.preserved = [3]) ∧ r.created = [(15, 1)] ∧
          r.guard = [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2]) ∧
        (r.consumed ≠ [14] → 14 ∉ r.consumed) ∧
        (r.consumed = [2] → r.created = [(3, 1)] ∨ r.created = [(4, 1)]) ∧
        (r.consumed ≠ [2] → 2 ∉ r.consumed) := by
      intro r hr
      have hvt : φ_taut.vars = [0, 0, 0, 0] := rfl
      simp only [inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvt, φ_taut,
        List.length_cons, List.length_nil, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨i, hi, rfl | rfl⟩ | ⟨⟨c, j⟩, heq | heq, lit, hlit, rfl⟩
      · refine ⟨by simp, by simp; omega, by simp; omega, by simp; omega,
          fun h => by simp at h; omega, fun _ => by simp; omega,
          fun h => by simp at h; left; simp [show i = 0 by omega],
          fun h => by simp at h ⊢; omega⟩
      · refine ⟨by simp, by simp; omega, by simp; omega, by simp; omega,
          fun h => by simp at h; omega, fun _ => by simp; omega,
          fun h => by simp at h; right; simp [show i = 0 by omega],
          fun h => by simp at h ⊢; omega⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl <;>
        · refine ⟨by simp, by simp, by simp, by simp,
            fun _ => by simp [List.idxOf_cons_self], fun h => (h rfl).elim,
            fun h => by simp at h, fun _ => by simp⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl <;>
        · refine ⟨by simp, by simp, by simp, by simp,
            fun h => by simp at h, fun _ => by simp,
            fun h => by simp at h, fun _ => by simp⟩
    -- Invariant 1: every fact of predicate `3` or `4` in `(P.cfg m).body` has timestamp `≥ 1`.
    have hval_ge1 : ∀ (m : ℕ) (hm : m ≤ L), ∀ tf ∈ (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).body,
        (tf.fact.pred.val = 3 ∨ tf.fact.pred.val = 4) → 1 ≤ tf.time := by
      intro m
      induction m with
      | zero =>
        intro hm tf htf hp
        have hz : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (L + 1)) = 0 := rfl
        rw [hz, P.start_eq, hb0_taut] at htf
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
        rcases htf with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [mkF, groundFactMk_pred] at hp <;> omega
      | succ m ih =>
        intro hm tf htf hp
        rcases P.step_valid ⟨m, by omega⟩ with htick |
          ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, τ, rest, -, -, -, -, hbody1, -, hbody2⟩
        · have hbeq : (P.cfg ⟨m + 1, Nat.lt_succ_of_le hm⟩).body =
              (P.cfg ⟨m, by omega⟩).body := by
            have := congrArg Configuration.body htick; simpa using this
          rw [hbeq] at htf
          exact ih (by omega) tf htf hp
        · have hrc := (hrules_all r hr_mem).1
          have hcast : (⟨m, by omega⟩ : Fin L).castSucc = ⟨m, by omega⟩ := rfl
          have hsucc : (⟨m, by omega⟩ : Fin L).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
          rw [hcast] at hbody1
          rw [hsucc] at hbody2
          rw [hbody2, Multiset.mem_add] at htf
          rcases htf with hrest | hcr
          · exact ih (by omega) tf (by rw [hbody1]; exact Multiset.mem_add.mpr (Or.inr hrest)) hp
          · rw [Multiset.mem_coe, InstantaneousRule.mem_instCreated_iff] at hcr
            rcases hcr with ⟨pf, hpf, rfl⟩
            simp only [GroundRule.toInstRule_created, List.mem_map] at hpf
            rcases hpf with ⟨⟨p, d⟩, hcd, rfl⟩
            have hd := hrc (p, d) hcd
            dsimp only at hd ⊢
            omega
    -- Helper: if `p ∉ r.consumed` and `mkF p t ∈ S.body`, then `mkF p t ∈ rest`.
    have hkeep : ∀ {r : GroundRule} (hr_val : r.isValid inst.numPreds inst.Dmax = true)
        {σ : ℕ → GroundTerm (GroundSig inst.numPreds).FunSym} {τ : ℕ → ℕ}
        {rest : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds)))}
        {p t : ℕ} (hp_le : p ≤ inst.numPreds),
        p ∉ r.consumed →
        mkF p t hp_le ∈ Multiset.ofList (InstantaneousRule.instPre σ τ
          (r.toInstRule inst.numPreds inst.Dmax hr_val).consumed) + rest →
        mkF p t hp_le ∈ rest := by
      intro r hr_val σ τ rest p t hp_le hnot hmem
      rcases Multiset.mem_add.mp hmem with hcons | hrest
      · exfalso
        rw [Multiset.mem_coe, InstantaneousRule.mem_instPre_iff] at hcons
        rcases hcons with ⟨pf, hpf, heq⟩
        simp only [GroundRule.toInstRule_consumed, List.mem_map] at hpf
        rcases hpf with ⟨⟨p', idx⟩, hpf', rfl⟩
        have hp_mem : p' ∈ r.consumed := by
          rcases List.mem_iff_getElem.mp hpf' with ⟨k', hk', heq'⟩
          rw [List.length_zipIdx] at hk'
          have h1 := congrArg Prod.fst heq'
          simp only [List.getElem_zipIdx] at h1
          exact h1 ▸ List.getElem_mem hk'
        have hp_b : p' ≤ inst.numPreds :=
          ((GroundRule.isValid_iff.mp hr_val).2.2.1 _ hp_mem).2
        have hv := congrArg (fun x => x.fact.pred.val) heq
        simp only [groundPatMk_subst, mkF, groundFactMk_pred, hp_b, ↓reduceIte] at hv
        exact hnot (hv ▸ hp_mem)
      · exact hrest
    -- Invariant 2: `Start@0` (`mkF 1 0`) is always in `(P.cfg m).body`.
    have hstart_mem : ∀ (m : ℕ) (hm : m ≤ L),
        mkF 1 0 (by decide) ∈ (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).body := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hz : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (L + 1)) = 0 := rfl
        rw [hz, P.start_eq, hb0_taut]; simp
      | succ m ih =>
        intro hm
        rcases P.step_valid ⟨m, by omega⟩ with htick |
          ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, τ, rest, -, -, -, -, hbody1, -, hbody2⟩
        · have hbeq : (P.cfg ⟨m + 1, Nat.lt_succ_of_le hm⟩).body =
              (P.cfg ⟨m, by omega⟩).body := by
            have := congrArg Configuration.body htick; simpa using this
          rw [hbeq]; exact ih (by omega)
        · have hcast : (⟨m, by omega⟩ : Fin L).castSucc = ⟨m, by omega⟩ := rfl
          have hsucc : (⟨m, by omega⟩ : Fin L).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
          rw [hcast] at hbody1
          rw [hsucc] at hbody2
          rw [hbody2]
          exact Multiset.mem_add.mpr (Or.inl (hkeep hr_val (by decide) (hrules_all r hr_mem).2.1
            (by rw [← hbody1]; exact ih (by omega))))
    -- Invariant 3: `I_0@0` (`mkF 14 0`) stays in `(P.cfg m).body` for all `m ≤ L` (firing any
    -- clause-0 rule at `T ≥ 1` immediately creates `I_1@(T+1)` with `T + 1 ≥ 2`, which is
    -- critical!).
    have h14_mem : ∀ (m : ℕ) (hm : m ≤ L),
        mkF 14 0 (by decide) ∈ (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).body := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hz : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (L + 1)) = 0 := rfl
        rw [hz, P.start_eq, hb0_taut]; simp
      | succ m ih =>
        intro hm
        rcases P.step_valid ⟨m, by omega⟩ with htick |
          ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, σ, τ, rest, -, hT0, hguard, hpres, hbody1, -, hbody2⟩
        · have hbeq : (P.cfg ⟨m + 1, Nat.lt_succ_of_le hm⟩).body =
              (P.cfg ⟨m, by omega⟩).body := by
            have := congrArg Configuration.body htick; simpa using this
          rw [hbeq]; exact ih (by omega)
        · have hcast : (⟨m, by omega⟩ : Fin L).castSucc = ⟨m, by omega⟩ := rfl
          have hsucc : (⟨m, by omega⟩ : Fin L).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
          rw [hcast] at hT0 hbody1 hbody2
          rw [hsucc] at hbody2
          by_cases hc14 : r.consumed = [14]
          · exfalso
            obtain ⟨hpr_cases, hcr15, hgr⟩ := (hrules_all r hr_mem).2.2.2.2.1 hc14
            have hT0' : τ 0 = (P.cfg ⟨m, by omega⟩).globalTime := by
              simpa using hT0
            have hge2 : τ 2 ≤ (P.cfg ⟨m, by omega⟩).globalTime := by
              have hg := hguard (TimeConstraint.ge 0 2) (by simp [hgr])
              simpa [hT0'] using hg
            have hτ2_ge1 : 1 ≤ τ 2 := by
              rcases hpr_cases with hp4 | hp3
              · have hmem4 : mkF 4 (τ 2) (by decide) ∈ (P.cfg ⟨m, by omega⟩).body := by
                  rw [hbody1]
                  have h4le : 4 ≤ (encodeSATAppendixG_literal
                      [[(0, true), (0, false)], [(0, true), (0, false)]]).numPreds := by decide
                  have hpr_eq : InstantaneousRule.instPre σ τ
                      (r.toInstRule _ _ hr_val).preserved = [mkF 4 (τ 2) (by decide)] := by
                    simp [hc14, hp4, mkF, h4le]; rfl
                  rw [hpr_eq, Multiset.coe_singleton] at hpres
                  change {mkF 4 (τ 2) (by decide)} ≤ rest at hpres
                  exact Multiset.mem_add.mpr (Or.inr (Multiset.singleton_le.mp hpres))
                exact hval_ge1 m (by omega) _ hmem4 (Or.inr rfl)
              · have hmem3 : mkF 3 (τ 2) (by decide) ∈ (P.cfg ⟨m, by omega⟩).body := by
                  rw [hbody1]
                  have h3le : 3 ≤ (encodeSATAppendixG_literal
                      [[(0, true), (0, false)], [(0, true), (0, false)]]).numPreds := by decide
                  have hpr_eq : InstantaneousRule.instPre σ τ
                      (r.toInstRule _ _ hr_val).preserved = [mkF 3 (τ 2) (by decide)] := by
                    simp [hc14, hp3, mkF, h3le]; rfl
                  rw [hpr_eq, Multiset.coe_singleton] at hpres
                  change {mkF 3 (τ 2) (by decide)} ≤ rest at hpres
                  exact Multiset.mem_add.mpr (Or.inr (Multiset.singleton_le.mp hpres))
                exact hval_ge1 m (by omega) _ hmem3 (Or.inl rfl)
            have hmem15 : mkF 15 ((P.cfg ⟨m, by omega⟩).globalTime + 1) (by decide) ∈
                (P.cfg ⟨m + 1, Nat.lt_succ_of_le hm⟩).body := by
              rw [hbody2]
              have h15le : 15 ≤ (encodeSATAppendixG_literal
                  [[(0, true), (0, false)], [(0, true), (0, false)]]).numPreds := by decide
              have hcr_eq : InstantaneousRule.instCreated σ (P.cfg ⟨m, by omega⟩).globalTime
                  (r.toInstRule _ _ hr_val).created =
                  [mkF 15 ((P.cfg ⟨m, by omega⟩).globalTime + 1) (by decide)] := by
                simp [hcr15, mkF, h15le]; rfl
              rw [hcr_eq]; simp
            have hmem1 := hstart_mem (m + 1) hm
            let pat : GroundCritPattern :=
              { useTime := false, preds := [1, 15],
                guard := [{ lhs := 2, rhs := 1, op := .geAdd, offset := 2 }] }
            have hpat_mem : pat ∈ inst.crit := by
              have hvt : φ_taut.vars = [0, 0, 0, 0] := rfl
              simp only [pat, inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvt, φ_taut,
                List.length_cons, List.length_nil, List.mem_map, List.mem_range]
              exact ⟨1, by omega, by simp⟩
            have hpat_val := hcrit_val pat hpat_mem
            apply hcomp ⟨m + 1, Nat.lt_succ_of_le hm⟩
            refine ⟨pat.toCritPattern inst.numPreds inst.Dmax hpat_val,
              ⟨pat, hpat_mem, hpat_val, rfl⟩, fun _ => groundDummyTerm,
              fun j => if j = 1 then 0 else (P.cfg ⟨m, by omega⟩).globalTime + 1,
              fun _ => groundDummyTerm_wellTyped _, ?_, ?_⟩
            · intro c hc
              simp only [GroundCritPattern.toCritPattern_guard, pat, List.mem_singleton] at hc
              subst hc; simp only [TimeConstraint.eval_geAdd, ↓reduceIte, OfNat.ofNat_ne_one]; omega
            · obtain ⟨r1, hr1⟩ := Multiset.exists_cons_of_mem hmem1
              have hmem15r : mkF 15 ((P.cfg ⟨m, by omega⟩).globalTime + 1) (by decide) ∈ r1 := by
                rw [hr1, Multiset.mem_cons] at hmem15
                rcases hmem15 with heq | hr
                · have hv := (pred_eq_of_mk_eq' heq).1; simp at hv
                · exact hr
              obtain ⟨r2, hr2⟩ := Multiset.exists_cons_of_mem hmem15r
              have hble : Multiset.ofList [mkF 1 0 (by decide),
                  mkF 15 ((P.cfg ⟨m, by omega⟩).globalTime + 1) (by decide)] ≤
                  (P.cfg ⟨m + 1, Nat.lt_succ_of_le hm⟩).body := by
                rw [hr1, hr2]
                change (_ ::ₘ _ ::ₘ 0) ≤ _ ::ₘ _ ::ₘ r2
                rw [Multiset.cons_le_cons_iff, Multiset.cons_le_cons_iff]
                exact Multiset.zero_le _
              have hle' : Multiset.ofList [mkF 1 0 (by decide),
                  mkF 15 ((P.cfg ⟨m, by omega⟩).globalTime + 1) (by decide)] ≤
                  (P.cfg ⟨m + 1, Nat.lt_succ_of_le hm⟩).toMultiset := by
                rw [Configuration.toMultiset_eq_singleton_add]
                exact hble.trans (Multiset.le_add_left _ _)
              have hpre : InstantaneousRule.instPre (fun _ => groundDummyTerm)
                  (fun j => if j = 1 then 0 else (P.cfg ⟨m, by omega⟩).globalTime + 1)
                  (pat.toCritPattern inst.numPreds inst.Dmax hpat_val).facts =
                  [mkF 1 0 (by decide),
                    mkF 15 ((P.cfg ⟨m, by omega⟩).globalTime + 1) (by decide)] := by
                have h1le : 1 ≤ inst.numPreds := by decide
                have h15le : 15 ≤ inst.numPreds := by decide
                simp [pat, mkF, h1le, h15le]
              rw [hpre]
              exact hle'
          · rw [hbody2]
            exact Multiset.mem_add.mpr (Or.inl (hkeep hr_val (by decide)
              ((hrules_all r hr_mem).2.2.2.2.2.1 hc14)
              (by rw [← hbody1]; exact ih (by omega))))
    -- Invariant 4: either `(mkF 2 0 ∈ body ∧ globalTime = 0)` or `(mkF 3 1 ∈ body ∨ mkF 4 1 ∈
    -- body)`.
    have hvar0 : ∀ (m : ℕ) (hm : m ≤ L),
        (mkF 2 0 (by decide) ∈ (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).body ∧
          (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).globalTime = 0) ∨
        (mkF 3 1 (by decide) ∈ (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).body ∨
          mkF 4 1 (by decide) ∈ (P.cfg ⟨m, Nat.lt_succ_of_le hm⟩).body) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hz : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (L + 1)) = 0 := rfl
        rw [hz, P.start_eq, hb0_taut]; exact Or.inl ⟨by simp, rfl⟩
      | succ m ih =>
        intro hm
        have hcast : (⟨m, by omega⟩ : Fin L).castSucc = ⟨m, by omega⟩ := rfl
        have hsucc : (⟨m, by omega⟩ : Fin L).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        rcases ih (by omega) with ⟨h2m, hT0⟩ | hval34
        · rcases hPlazy ⟨m, by omega⟩ with
            ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, σ, τ, rest, -, hTτ, -, -, hbody1, hT2, hbody2⟩ |
              ⟨hno, htick⟩
          · rw [hcast] at hTτ hbody1 hT2 hbody2
            rw [hsucc] at hT2 hbody2
            have hTτ0 : τ 0 = 0 := by simpa [hT0] using hTτ
            by_cases hc2 : r.consumed = [2]
            · right
              rcases (hrules_all r hr_mem).2.2.2.2.2.2.1 hc2 with hcr3 | hcr4
              · left
                rw [hbody2]
                have h3le : 3 ≤ (encodeSATAppendixG_literal
                    [[(0, true), (0, false)], [(0, true), (0, false)]]).numPreds := by decide
                have hcr_eq : InstantaneousRule.instCreated σ (P.cfg ⟨m, by omega⟩).globalTime
                    (r.toInstRule _ _ hr_val).created = [mkF 3 1 (by decide)] := by
                  simp [hcr3, mkF, hT0, h3le]; rfl
                rw [hcr_eq]; simp
              · right
                rw [hbody2]
                have h4le : 4 ≤ (encodeSATAppendixG_literal
                    [[(0, true), (0, false)], [(0, true), (0, false)]]).numPreds := by decide
                have hcr_eq : InstantaneousRule.instCreated σ (P.cfg ⟨m, by omega⟩).globalTime
                    (r.toInstRule _ _ hr_val).created = [mkF 4 1 (by decide)] := by
                  simp [hcr4, mkF, hT0, h4le]; rfl
                rw [hcr_eq]; simp
            · left
              refine ⟨?_, by rw [hT2, hT0]⟩
              rw [hbody2]
              exact Multiset.mem_add.mpr (Or.inl (hkeep hr_val (by decide)
                ((hrules_all r hr_mem).2.2.2.2.2.2.2 hc2)
                (by rw [← hbody1]; exact h2m)))
          · -- Tick at `T = 0` while `mkF 2 0 ∈ body` contradicts `hno`!
            exfalso
            rw [hcast] at hno
            let r2 : GroundRule :=
              { consumed := [2], preserved := [], created := [(3, 1)],
                guard := [TimeConstraint.ge 0 1] }
            have hr2_mem : r2 ∈ inst.rules := by
              have hvt : φ_taut.vars = [0, 0, 0, 0] := rfl
              simp only [r2, inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvt, φ_taut,
                List.length_cons, List.length_nil, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
              left; exact ⟨0, by omega, Or.inl rfl⟩
            obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem h2m
            rw [← Multiset.singleton_add] at hrest
            have h2le : 2 ≤ inst.numPreds := by decide
            exact hno (by
              refine ⟨r2.toInstRule inst.numPreds inst.Dmax (hrule_val r2 hr2_mem),
                ⟨r2, hr2_mem, hrule_val r2 hr2_mem, rfl⟩, ?_⟩
              rw [InstantaneousRule.enabledAt_iff]
              refine ⟨fun _ => groundDummyTerm, fun _ => 0, rest,
                fun _ => groundDummyTerm_wellTyped _, by simp [hT0],
                ?_, ?_, ?_⟩
              · intro c hc; simp only [GroundRule.toInstRule_guard, r2, List.mem_singleton] at hc
                subst hc; simp
              · simp only [GroundRule.toInstRule_preserved, r2, List.zipIdx_nil, List.map_nil,
                  InstantaneousRule.instPre_nil, Multiset.coe_nil]
                exact Multiset.zero_le _
              · have hsub : InstantaneousRule.instPre (fun _ => groundDummyTerm) (fun _ => 0)
                    (r2.toInstRule inst.numPreds inst.Dmax (hrule_val r2 hr2_mem)).consumed =
                    [mkF 2 0 h2le] := by
                  simp [r2, mkF, h2le]
                rw [hsub]
                exact hrest)
        · right
          rcases P.step_valid ⟨m, by omega⟩ with htick |
            ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, τ, rest, -, -, -, -, hbody1, -, hbody2⟩
          · have hbeq : (P.cfg ⟨m + 1, Nat.lt_succ_of_le hm⟩).body =
                (P.cfg ⟨m, by omega⟩).body := by
              have := congrArg Configuration.body htick; simpa using this
            rw [hbeq]; exact hval34
          · rw [hcast] at hbody1
            rw [hsucc] at hbody2
            rcases hval34 with h3 | h4
            · left; rw [hbody2]
              exact Multiset.mem_add.mpr (Or.inl (hkeep hr_val (by decide)
                (hrules_all r hr_mem).2.2.1 (by rw [← hbody1]; exact h3)))
            · right; rw [hbody2]
              exact Multiset.mem_add.mpr (Or.inl (hkeep hr_val (by decide)
                (hrules_all r hr_mem).2.2.2.1 (by rw [← hbody1]; exact h4)))
    -- At `i1.castSucc` (`globalTime = 1`), both `mkF 14 0` and (`mkF 3 1` or `mkF 4 1`) are
    -- present,
    -- so a clause-0 rule is enabled, contradicting `hi1_T.2`!
    have h14_i1 : mkF 14 0 (by decide) ∈ (P.cfg i1.castSucc).body :=
      h14_mem i1.val (by omega)
    rcases hvar0 i1.val (by omega) with ⟨-, hTz⟩ | hval_i1
    · have : (P.cfg i1.castSucc).globalTime = 0 := hTz
      omega
    · rcases hval_i1 with h3 | h4
      · let rc : GroundRule :=
          { consumed := [14], preserved := [3], created := [(15, 1)],
            guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] }
        have hrc_mem : rc ∈ inst.rules := by
          have hvt : φ_taut.vars = [0, 0, 0, 0] := rfl
          simp only [rc, inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvt, φ_taut,
            List.length_cons, List.length_nil, List.mem_append, List.mem_flatMap, List.mem_map,
            List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false]
          right
          exact ⟨([(0, true), (0, false)], 0), Or.inl rfl, (0, false), by simp, by
            simp [List.idxOf_cons_self]⟩
        exact hi1_T.2 (groundRule_11_enabled hrc_mem (hrule_val rc hrc_mem) rfl rfl rfl
          (by decide) (by decide) (by omega) (by omega) (by decide) h14_i1 h3)
      · let rc : GroundRule :=
          { consumed := [14], preserved := [4], created := [(15, 1)],
            guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] }
        have hrc_mem : rc ∈ inst.rules := by
          have hvt : φ_taut.vars = [0, 0, 0, 0] := rfl
          simp only [rc, inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvt, φ_taut,
            List.length_cons, List.length_nil, List.mem_append, List.mem_flatMap, List.mem_map,
            List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false]
          right
          exact ⟨([(0, true), (0, false)], 0), Or.inl rfl, (0, true), by simp, by
            simp [List.idxOf_cons_self]⟩
        exact hi1_T.2 (groundRule_11_enabled hrc_mem (hrule_val rc hrc_mem) rfl rfl rfl
          (by decide) (by decide) (by omega) (by omega) (by decide) h14_i1 h4)
  · -- `φ_unsat` is unsatisfiable:
    rintro ⟨σ, hσ⟩
    cases h : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h] at hσ
  · -- False positive on `φ_unsat`: both `Realizable` and `∀ k, TimeBoundedRealizable k`!
    let inst := encodeSATAppendixG_literal φ_unsat
    let mkF (p t : ℕ) (hp : p ≤ inst.numPreds) :
        TimestampedFact (GroundFact (GroundSig inst.numPreds)) :=
      ⟨groundFactMk inst.numPreds ⟨p, Nat.lt_succ_of_le hp⟩, t⟩
    have hS0_body : inst.toInitConfig.body =
        Multiset.ofList [mkF 1 0 (by decide), mkF 8 0 (by decide),
          mkF 2 0 (by decide), mkF 5 0 (by decide)] := by
      have hb := inst.toInitBodyList_eq_map hval_unsat
      change Multiset.ofList inst.toInitBodyList = _
      rw [hb]; rfl
    have hrule_val : ∀ r ∈ inst.rules, r.isValid inst.numPreds inst.Dmax = true :=
      (GroundPTSInstance.isValid_iff.mp hval_unsat).2.1
    let r0 : GroundRule :=
      { consumed := [2], preserved := [], created := [(3, 1)], guard := [TimeConstraint.ge 0 1] }
    let r1 : GroundRule :=
      { consumed := [5], preserved := [], created := [(6, 1)], guard := [TimeConstraint.ge 0 1] }
    have hr0_mem : r0 ∈ inst.rules := by
      have hvu : φ_unsat.vars = [0, 0] := rfl
      simp only [r0, inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvu, φ_unsat,
        List.length_cons, List.length_nil, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; exact ⟨0, by omega, Or.inl rfl⟩
    have hr1_mem : r1 ∈ inst.rules := by
      have hvu : φ_unsat.vars = [0, 0] := rfl
      simp only [r1, inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvu, φ_unsat,
        List.length_cons, List.length_nil, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; exact ⟨1, by omega, Or.inl rfl⟩
    have hstep0_body : inst.toInitConfig.body = {mkF 2 0 (by decide)} +
        Multiset.ofList [mkF 1 0 (by decide), mkF 8 0 (by decide), mkF 5 0 (by decide)] := by
      rw [hS0_body]
      change (mkF 1 0 (by decide) ::ₘ mkF 8 0 (by decide) ::ₘ mkF 2 0 (by decide) ::ₘ
        {mkF 5 0 (by decide)}) = {mkF 2 0 (by decide)} +
        (mkF 1 0 (by decide) ::ₘ mkF 8 0 (by decide) ::ₘ {mkF 5 0 (by decide)})
      simp only [← Multiset.singleton_add]; ac_rfl
    obtain ⟨S1, hS1T, hS1body, hS1step⟩ := groundRule_10_step hr0_mem (hrule_val r0 hr0_mem)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (Nat.zero_le _) hstep0_body
    have hstep1_body : S1.body = {mkF 5 0 (by decide)} +
        Multiset.ofList [mkF 1 0 (by decide), mkF 8 0 (by decide), mkF 3 1 (by decide)] := by
      rw [hS1body]
      change (mkF 1 0 (by decide) ::ₘ mkF 8 0 (by decide) ::ₘ {mkF 5 0 (by decide)}) +
        {mkF 3 1 (by decide)} = {mkF 5 0 (by decide)} +
        (mkF 1 0 (by decide) ::ₘ mkF 8 0 (by decide) ::ₘ {mkF 3 1 (by decide)})
      simp only [← Multiset.singleton_add]; ac_rfl
    obtain ⟨S2, hS2T, hS2body, hS2step⟩ := groundRule_10_step hr1_mem (hrule_val r1 hr1_mem)
      rfl rfl rfl rfl (by decide) (by decide) (by decide)
      (by rw [hS1T]; exact Nat.zero_le _) hstep1_body
    have hS2_noInst : ∀ T : ℕ, ¬ inst.toTimedMSR.SomeInstEnabled { S2 with globalTime := T } := by
      rintro T ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, σ, τ, rest, -, -, -, hpres, hbody1, -, -⟩
      have hr_cases : r.consumed = [2] ∨ r.consumed = [5] ∨
          (r.consumed = [8] ∧ r.preserved = [4]) ∨ r.consumed = [9] := by
        have hvu : φ_unsat.vars = [0, 0] := rfl
        simp only [inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvu, φ_unsat,
          List.length_cons, List.length_nil, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_map, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hr_mem
        rcases hr_mem with ⟨i, hi, rfl | rfl⟩ | ⟨⟨c, j⟩, heq | heq, lit, hlit, rfl⟩
        · have hi' : i = 0 ∨ i = 1 := by omega
          rcases hi' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
        · have hi' : i = 0 ∨ i = 1 := by omega
          rcases hi' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [List.mem_singleton] at hlit; subst hlit
          exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [List.idxOf_cons_self]⟩))
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [List.mem_singleton] at hlit; subst hlit
          exact Or.inr (Or.inr (Or.inr rfl))
      have hS2b : S2.body = Multiset.ofList
          [mkF 1 0 (by decide), mkF 8 0 (by decide),
           mkF 3 1 (by decide), mkF 6 1 (by decide)] := by
        rw [hS2body, hS1T]
        change (mkF 1 0 (by decide) ::ₘ mkF 8 0 (by decide) ::ₘ {mkF 3 1 (by decide)}) +
          {mkF 6 1 (by decide)} =
          (mkF 1 0 (by decide) ::ₘ mkF 8 0 (by decide) ::ₘ mkF 3 1 (by decide) ::ₘ
            {mkF 6 1 (by decide)})
        simp only [← Multiset.singleton_add]; ac_rfl
      have hmem_pred : ∀ p ∈ ({2, 4, 5, 9} : Finset ℕ), ∀ (hp : p ≤ inst.numPreds) (t : ℕ),
          mkF p t hp ∉ S2.body := by
        intro p hp hp_le t hmem
        rw [hS2b] at hmem
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hmem with h | h | h | h <;>
        · have hv := (pred_eq_of_mk_eq' h).1
          dsimp only at hv
          rcases hp with rfl | rfl | rfl | rfl <;> omega
      have h2le : 2 ≤ inst.numPreds := by decide
      have h4le : 4 ≤ inst.numPreds := by decide
      have h5le : 5 ≤ inst.numPreds := by decide
      have h9le : 9 ≤ inst.numPreds := by decide
      rcases hr_cases with hc | hc | ⟨hc, hp⟩ | hc
      · exact hmem_pred 2 (by decide) h2le (τ 1) (by
          rw [hbody1]
          have hceq : InstantaneousRule.instPre σ τ (r.toInstRule _ _ hr_val).consumed =
              [mkF 2 (τ 1) h2le] := by
            simp [hc, mkF, h2le]
          rw [hceq]; simp)
      · exact hmem_pred 5 (by decide) h5le (τ 1) (by
          rw [hbody1]
          have hceq : InstantaneousRule.instPre σ τ (r.toInstRule _ _ hr_val).consumed =
              [mkF 5 (τ 1) h5le] := by
            simp [hc, mkF, h5le]
          rw [hceq]; simp)
      · exact hmem_pred 4 (by decide) h4le (τ 2) (by
          rw [hbody1]
          have hpeq : InstantaneousRule.instPre σ τ (r.toInstRule _ _ hr_val).preserved =
              [mkF 4 (τ 2) h4le] := by
            simp [hc, hp, mkF, h4le]
          rw [hpeq, Multiset.coe_singleton] at hpres
          change {mkF 4 (τ 2) h4le} ≤ rest at hpres
          exact Multiset.mem_add.mpr (Or.inr (Multiset.singleton_le.mp hpres)))
      · exact hmem_pred 9 (by decide) h9le (τ 1) (by
          rw [hbody1]
          have hceq : InstantaneousRule.instPre σ τ (r.toInstRule _ _ hr_val).consumed =
              [mkF 9 (τ 1) h9le] := by
            simp [hc, mkF, h9le]
          rw [hceq]; simp)
    let infCfg : ℕ → Configuration (GroundSig inst.numPreds)
      | 0 => inst.toInitConfig
      | 1 => S1
      | n + 2 => { S2 with globalTime := n }
    have hinf_lazy : ∀ n, inst.toTimedMSR.LazyStep (infCfg n) (infCfg (n + 1)) := by
      intro n
      match n with
      | 0 => exact hS1step
      | 1 =>
        have h2eq : ({ S2 with globalTime := 0 } : Configuration (GroundSig inst.numPreds)) =
            S2 := by
          apply Configuration.ext
          · exact (hS2T.trans hS1T).symm
          · rfl
        simpa [infCfg, h2eq] using hS2step
      | n + 2 => exact Or.inr ⟨hS2_noInst n, rfl⟩
    have hinf_noncrit : ∀ n, ¬ inst.toCriticalSpec.IsCritical (infCfg n) := by
      intro n hcrit
      rw [CriticalSpec.isCritical_iff] at hcrit
      simp only [GroundPTSInstance.toCriticalSpec_patterns] at hcrit
      rcases hcrit with ⟨_, ⟨pat, hpat_mem, hp, rfl⟩, σ, τ, -, hguard, hsub⟩
      have hpat_cases :
          pat = ⟨false, [1, 8], [{ lhs := 2, rhs := 1, op := .geAdd, offset := 2 }]⟩ ∨
          pat = ⟨false, [1, 9], [{ lhs := 2, rhs := 1, op := .geAdd, offset := 2 }]⟩ := by
        have hvu : φ_unsat.vars = [0, 0] := rfl
        simp only [inst, encodeSATAppendixG_literal, encodeSATAppendixG, hvu, φ_unsat,
          List.length_cons, List.length_nil, List.mem_map, List.mem_range] at hpat_mem
        rcases hpat_mem with ⟨j, hj, rfl⟩
        have hj' : j = 0 ∨ j = 1 := by omega
        rcases hj' with rfl | rfl
        · left; rfl
        · right; rfl
      have hge2 : τ 1 + 2 ≤ τ 2 := by
        rcases hpat_cases with rfl | rfl <;>
        · have hg := hguard { lhs := 2, rhs := 1, op := .geAdd, offset := 2 } (by simp)
          simpa using hg
      have hbody_sub : ∀ (p t : ℕ) (hp_le : p ≤ inst.numPreds),
          mkF p t hp_le ∈ (infCfg n).body → (p = 8 → t = 0) ∧ p ≠ 9 := by
        intro p t hp_le hmem
        match n with
        | 0 =>
          change _ ∈ inst.toInitConfig.body at hmem
          rw [hS0_body] at hmem
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h <;>
          · have ⟨hv, ht⟩ := pred_eq_of_mk_eq' h
            dsimp only at hv; exact ⟨fun _ => by omega, by omega⟩
        | 1 =>
          change _ ∈ S1.body at hmem
          rw [hS1body] at hmem
          simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_cons, List.not_mem_nil,
            or_false, Multiset.mem_singleton] at hmem
          rcases hmem with (h | h | h) | h <;>
          · have ⟨hv, ht⟩ := pred_eq_of_mk_eq' h
            dsimp only at hv; exact ⟨fun _ => by omega, by omega⟩
        | n + 2 =>
          change _ ∈ S2.body at hmem
          rw [hS2body, hS1T] at hmem
          simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_cons, List.not_mem_nil,
            or_false, Multiset.mem_singleton] at hmem
          rcases hmem with (h | h | h) | h <;>
          · have ⟨hv, ht⟩ := pred_eq_of_mk_eq' h
            dsimp only at hv; exact ⟨fun _ => by omega, by omega⟩
      rcases hpat_cases with rfl | rfl
      · have h8le : 8 ≤ inst.numPreds := by decide
        have h1le : 1 ≤ inst.numPreds := by decide
        have hpre8 : InstantaneousRule.instPre σ τ
            (GroundCritPattern.toCritPattern _ _ ⟨false, [1, 8], _⟩ hp).facts =
            [mkF 1 (τ 1) h1le, mkF 8 (τ 2) h8le] := by
          simp [mkF, h1le, h8le]
        have hmem8 : mkF 8 (τ 2) h8le ∈ (infCfg n).toMultiset :=
          Multiset.mem_of_le hsub (by rw [hpre8, Multiset.mem_coe]; simp)
        have hmem8b : mkF 8 (τ 2) h8le ∈ (infCfg n).body := by
          rcases ((infCfg n).mem_toMultiset_iff _).mp hmem8 with heq | hb
          · have hv := congrArg (fun x => x.fact.pred.val) heq
            simp only [mkF, groundFactMk_pred, GroundFact.time_pred, GroundSig_timePred] at hv
            omega
          · exact hb
        have h0 := (hbody_sub 8 (τ 2) h8le hmem8b).1 rfl
        omega
      · have h9le : 9 ≤ inst.numPreds := by decide
        have h1le : 1 ≤ inst.numPreds := by decide
        have hpre9 : InstantaneousRule.instPre σ τ
            (GroundCritPattern.toCritPattern _ _ ⟨false, [1, 9], _⟩ hp).facts =
            [mkF 1 (τ 1) h1le, mkF 9 (τ 2) h9le] := by
          simp [mkF, h1le, h9le]
        have hmem9 : mkF 9 (τ 2) h9le ∈ (infCfg n).toMultiset :=
          Multiset.mem_of_le hsub (by rw [hpre9, Multiset.mem_coe]; simp)
        have hmem9b : mkF 9 (τ 2) h9le ∈ (infCfg n).body := by
          rcases ((infCfg n).mem_toMultiset_iff _).mp hmem9 with heq | hb
          · have hv := congrArg (fun x => x.fact.pred.val) heq
            simp only [mkF, groundFactMk_pred, GroundFact.time_pred, GroundSig_timePred] at hv
            omega
          · exact hb
        exact (hbody_sub 9 (τ 2) h9le hmem9b).2 rfl
    refine ⟨⟨⟨infCfg, rfl, fun n => (hinf_lazy n).toStep⟩, hinf_lazy, hinf_noncrit,
        progressive_infTrace_timeTendsToInfty inst.toTimedMSR_isProgressive _⟩, ?_⟩
    intro k
    let Pk : FiniteTrace inst.toTimedMSR inst.toInitConfig (k + 2) :=
      ⟨fun i => infCfg i.val, rfl, fun i => (hinf_lazy i.val).toStep⟩
    refine ⟨k + 2, Pk, fun i => hinf_lazy i.val, fun i => hinf_noncrit i.val, ?_⟩
    have htc := Pk.last_globalTime_eq
    have hlast : (Pk.cfg (Fin.last (k + 2))).globalTime = k := rfl
    have hinit : inst.toInitConfig.globalTime = 0 := rfl
    omega

end Papers.arxiv_1606_07886
