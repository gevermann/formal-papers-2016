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

public import Papers.arxiv_1606_07886.GroundPTSComplexity
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# NP-Hardness and NP-Completeness of Time-Bounded Realizability

This module formalizes the `NP`-hardness and `NP`-completeness of `n`-time-bounded realizability
from Kanovich et al. (`arXiv:1606.07886`, Section 5.2, Theorem 3 & Appendix G):

1. **Fixed `n = 2` parallel-clause reduction**: reduces `Cslib.Complexity.SAT` in polynomial time
   to `BoundedPTSRealizability 2`, establishing `BoundedPTSRealizability_two_npComplete`.
2. **Uniform `n`-time-bounded realizability**: lifts the `n = 2` reduction via `inst ↦ (inst, 2)`
   to establish `UniformBoundedPTSRealizability_npComplete`.

For the Appendix G sequential clause-chain encoding and the compiling counterexample to the literal
critical pattern of `main.tex:1367`, see `Papers.arxiv_1606_07886.AppendixGNotes`.

## Main results

* `Papers.arxiv_1606_07886.BoundedPTSRealizability_two_npHard`,
  `Papers.arxiv_1606_07886.BoundedPTSRealizability_two_npComplete`: `NP`-completeness of
  `2`-time-bounded realizability.
* `Papers.arxiv_1606_07886.UniformBoundedPTSRealizability_npHard`,
  `Papers.arxiv_1606_07886.UniformBoundedPTSRealizability_npComplete`: `NP`-completeness of
  uniform `n`-time-bounded realizability.
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Shared Predicate Layout Helpers for SAT Encodings -/

private def pStart : ℕ := 1
private def pVar (i : ℕ) : ℕ := 2 + 3 * i
private def pVal (i : ℕ) (b : Bool) : ℕ := if b then 2 + 3 * i + 2 else 2 + 3 * i + 1

private theorem pVar_ne_pStart (i : ℕ) : pVar i ≠ pStart := by unfold pVar pStart; omega
private theorem pVal_ne_pStart (i : ℕ) (b : Bool) : pVal i b ≠ pStart := by
  cases b <;> simp [pVal, pStart]
private theorem pVar_ne_pVal (i j : ℕ) (b : Bool) : pVar i ≠ pVal j b := by
  cases b <;> simp [pVar, pVal] <;> omega
private theorem pVar_inj {i j : ℕ} (h : pVar i = pVar j) : i = j := by unfold pVar at h; omega
private theorem pVal_inj {i j : ℕ} {b₁ b₂ : Bool} (h : pVal i b₁ = pVal j b₂) :
    i = j ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [pVal, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨by omega, rfl⟩

private theorem pred_eq_of_mk_eq {n : ℕ} {p q : Fin (n + 1)} {t₁ t₂ : ℕ}
    (h : (⟨groundFactMk n p, t₁⟩ : TimestampedFact (GroundFact (GroundSig n))) =
      ⟨groundFactMk n q, t₂⟩) : p.val = q.val ∧ t₁ = t₂ :=
  ⟨by simpa using congrArg (fun x => x.fact.pred.val) h,
    congrArg TimestampedFact.time h⟩

/-- Count facts in `m` whose predicate ID equals `p`. -/
private def countPred {n : ℕ} (m : Multiset (TimestampedFact (GroundFact (GroundSig n))))
    (p : ℕ) : ℕ :=
  (m.filter fun tf => tf.fact.pred.val = p).card

private theorem countPred_add {n : ℕ}
    (m₁ m₂ : Multiset (TimestampedFact (GroundFact (GroundSig n)))) (p : ℕ) :
    countPred (m₁ + m₂) p = countPred m₁ p + countPred m₂ p := by
  unfold countPred
  rw [Multiset.filter_add, Multiset.card_add]

private theorem countPred_singleton {n : ℕ} (tf : TimestampedFact (GroundFact (GroundSig n)))
    (p : ℕ) :
    countPred {tf} p = if tf.fact.pred.val = p then 1 else 0 := by
  unfold countPred
  by_cases h : tf.fact.pred.val = p
  · simp [Multiset.filter_singleton, h]
  · simp [Multiset.filter_singleton, h]

private theorem countPred_pos_iff_exists {n : ℕ}
    (m : Multiset (TimestampedFact (GroundFact (GroundSig n)))) (p : ℕ) :
    0 < countPred m p ↔ ∃ tf ∈ m, tf.fact.pred.val = p := by
  unfold countPred
  rw [Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter]

private theorem countPred_ofList {n : ℕ} (l : List (TimestampedFact (GroundFact (GroundSig n))))
    (p : ℕ) :
    countPred (Multiset.ofList l) p = l.countP (fun tf => decide (tf.fact.pred.val = p)) := by
  unfold countPred
  change (Multiset.ofList (l.filter fun tf => decide (tf.fact.pred.val = p))).card = _
  rw [Multiset.coe_card, List.countP_eq_length_filter]

private theorem mem_of_countPred_pos_wt {n : ℕ} (S : Configuration (GroundSig n)) {p : ℕ}
    (hp : p ≤ n) (hpos : 0 < countPred S.body p) :
    ∃ t, ⟨groundFactMk n ⟨p, Nat.lt_succ_of_le hp⟩, t⟩ ∈ S.body := by
  obtain ⟨tf, htf, hpeq⟩ := (countPred_pos_iff_exists S.body p).mp hpos
  have hwt := S.body_wellTyped tf htf
  have hargs : tf.fact.args = [] := by
    rw [GroundFact.wellTyped_iff, GroundSig_predArgSorts] at hwt
    cases ha : tf.fact.args with
    | nil => rfl
    | cons _ _ => rw [ha] at hwt; cases hwt
  refine ⟨tf.time, ?_⟩
  have heq : (⟨groundFactMk n ⟨p, Nat.lt_succ_of_le hp⟩, tf.time⟩ :
      TimestampedFact (GroundFact (GroundSig n))) = tf := by
    cases tf with
    | mk fact time =>
      congr 1
      apply GroundFact.ext
      · apply Fin.ext; simpa using hpeq.symm
      · simpa using hargs.symm
  rwa [heq]

/-- Helper: extend a single-fact instantaneous rule step from a `GroundRule` with 1 consumed fact
and 0 preserved facts. -/
private theorem groundRule_10_applies {inst : GroundPTSInstance}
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
      body := rest + {⟨groundFactMk inst.numPreds ⟨q, Nat.lt_succ_of_le hq_le⟩, S.globalTime + d⟩}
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
  · simp [hp]
  · simpa [hc, hp_le] using hbody
  · simp [S', hcr, hq_le]

/-- Helper: fire a `GroundRule` with 1 consumed fact, 1 preserved fact, and guard
`[TimeConstraint.ge 0 1, TimeConstraint.ge 0 2]`. -/
private theorem groundRule_11_applies {inst : GroundPTSInstance}
    {r : GroundRule} (hr_mem : r ∈ inst.rules) (hr_val : r.isValid inst.numPreds inst.Dmax = true)
    {p1 p2 q d : ℕ} (hc : r.consumed = [p1]) (hp : r.preserved = [p2]) (hcr : r.created = [(q, d)])
    (hg : r.guard = [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2])
    {S : Configuration (GroundSig inst.numPreds)} {t1 t2 : ℕ}
    (hp1_le : p1 ≤ inst.numPreds) (hp2_le : p2 ≤ inst.numPreds)
    (hq_le : q ≤ inst.numPreds) (hq_pos : 1 ≤ q)
    (ht1 : t1 ≤ S.globalTime) (ht2 : t2 ≤ S.globalTime)
    {rest : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds)))}
    (hbody : S.body = {⟨groundFactMk inst.numPreds ⟨p1, Nat.lt_succ_of_le hp1_le⟩, t1⟩} + rest)
    (hpres : ⟨groundFactMk inst.numPreds ⟨p2, Nat.lt_succ_of_le hp2_le⟩, t2⟩ ∈ rest) :
    ∃ S' : Configuration (GroundSig inst.numPreds),
      S'.globalTime = S.globalTime ∧
      S'.body = rest + {⟨groundFactMk inst.numPreds ⟨q, Nat.lt_succ_of_le hq_le⟩,
        S.globalTime + d⟩} ∧
      inst.toTimedMSR.LazyStep S S' := by
  let S' : Configuration (GroundSig inst.numPreds) :=
    { globalTime := S.globalTime
      body := rest + {⟨groundFactMk inst.numPreds ⟨q, Nat.lt_succ_of_le hq_le⟩, S.globalTime + d⟩}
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
    fun k => if k = 0 then S.globalTime else if k = 1 then t1 else t2, rest,
    fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_, rfl, ?_⟩⟩
  · intro c hcm
    simp only [GroundRule.toInstRule_guard, hg, List.mem_cons, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | rfl
    · simpa using ht1
    · simpa using ht2
  · simpa [hc, hp, hp2_le] using hpres
  · simpa [hc, hp1_le] using hbody
  · simp [S', hcr, hq_le]

/-! ### Fixed `n = 2` Parallel-Clause Reduction (`BoundedPTSRealizability 2`) -/

private def pUnsat (nV j : ℕ) : ℕ := 2 + 3 * nV + 2 * j
private def pSat (nV j : ℕ) : ℕ := 2 + 3 * nV + 2 * j + 1

/-- Polynomial-time parallel-clause reduction from `SAT` to `2`-time-bounded PTS realizability. -/
private def encodeSATParallel (φ : CNF ℕ) : GroundPTSInstance :=
  let V := φ.vars
  let nV := V.length
  let nC := φ.length
  { numPreds := 1 + 3 * nV + 2 * nC
    Dmax := 2
    initTime := 0
    initFacts :=
      (pStart, 0) ::
        ((List.range nV).map fun i => (pVar i, 0)) ++
        ((List.range nC).map fun j => (pUnsat nV j, 0))
    rules :=
      ((List.range nV).flatMap fun i =>
        [{ consumed := [pVar i]
           preserved := []
           created := [(pVal i false, 1)]
           guard := [TimeConstraint.ge 0 1] },
         { consumed := [pVar i]
           preserved := []
           created := [(pVal i true, 1)]
           guard := [TimeConstraint.ge 0 1] }]) ++
      (φ.zipIdx.flatMap fun cj =>
        cj.1.map fun lit =>
          { consumed := [pUnsat nV cj.2]
            preserved := [pVal (V.idxOf lit.1) lit.2]
            created := [(pSat nV cj.2, 1)]
            guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] })
    crit := (List.range nC).map fun j =>
      { useTime := true
        preds := [pStart, pUnsat nV j]
        guard := [{ lhs := 0, rhs := 1, op := .geAdd, offset := 2 }] } }

private theorem encodeSATParallel_isValid (φ : CNF ℕ) :
    (encodeSATParallel φ).isValid = true := by
  rw [GroundPTSInstance.isValid_iff]
  unfold encodeSATParallel
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  refine ⟨?_, ?_, ?_⟩
  · rintro pt ((rfl | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩)
    · simp only [pStart]; omega
    · simp only [pVar]; omega
    · simp only [pUnsat]; omega
  · rintro r (⟨i, hi, hr⟩ | ⟨⟨c, j⟩, hcj, ⟨v, b⟩, hlit, rfl⟩)
    · simp only [List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [GroundRule.isValid_iff]
        refine ⟨⟨by simp, by simp⟩, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp only [pVar]; omega
        · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
          simp only [pVal, Bool.false_eq_true, ↓reduceIte]; omega
        · exact ⟨(pVal i false, 1), by simp, le_rfl⟩
        · exact ⟨by simp, Or.inl rfl⟩
        · intro c hc; simp only [List.mem_singleton] at hc; subst hc; simp
      · rw [GroundRule.isValid_iff]
        refine ⟨⟨by simp, by simp⟩, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp only [pVar]; omega
        · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
          simp only [pVal, ↓reduceIte]; omega
        · exact ⟨(pVal i true, 1), by simp, le_rfl⟩
        · exact ⟨by simp, Or.inl rfl⟩
        · intro c hc; simp only [List.mem_singleton] at hc; subst hc; simp
    · have hj : j < φ.length := by
        rcases List.mem_iff_getElem.mp hcj with ⟨k, hk, heq⟩
        rw [List.length_zipIdx] at hk
        have h2 := congrArg Prod.snd heq; simp only [List.getElem_zipIdx, Nat.zero_add] at h2; omega
      have hc_mem : c ∈ φ := by
        rcases List.mem_iff_getElem.mp hcj with ⟨k, hk, heq⟩
        rw [List.length_zipIdx] at hk
        have h1 := congrArg Prod.fst heq; simp only [List.getElem_zipIdx] at h1
        rw [← h1]; exact List.getElem_mem hk
      have hv_mem : v ∈ φ.vars := by
        simp only [CNF.vars, List.mem_map, List.mem_flatten]
        exact ⟨(v, b), ⟨c, hc_mem, hlit⟩, rfl⟩
      have hidx_lt : φ.vars.idxOf v < φ.vars.length := List.idxOf_lt_length_of_mem hv_mem
      rw [GroundRule.isValid_iff]
      refine ⟨⟨by simp, by simp⟩, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp only [pUnsat]; omega
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp
        cases b <;> simp only [pVal, Bool.false_eq_true, ↓reduceIte] <;> omega
      · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
        simp only [pSat]; omega
      · exact ⟨(pSat φ.vars.length j, 1), by simp, le_rfl⟩
      · exact ⟨by simp, Or.inl rfl⟩
      · intro c' hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl <;> simp
  · rintro pat ⟨j, hj, rfl⟩
    rw [GroundCritPattern.isValid_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [pStart]; omega
      · simp only [pUnsat]; omega
    · intro c hc
      simp only [List.mem_singleton] at hc; subst hc; simp

private theorem poly_cons' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {h : α → β} {t : α → List β}
    (hh : ComputableInPolyTime h encA encB) (ht : ComputableInPolyTime t encA (encList encB)) :
    ComputableInPolyTime (fun x => h x :: t x) encA (encList encB) :=
  (cons encB).comp (hh.prod ht)

private theorem poly_nil' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} :
    ComputableInPolyTime (fun _ : α => ([] : List β)) encA (encList encB) :=
  const []

private theorem poly_pair_nat_const' {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encA encNat) (k : ℕ) :
    ComputableInPolyTime (fun x => (f x, k)) encA (encPair encNat encNat) :=
  hf.prod (const k)

private theorem computableInPolyTime_encodeSATParallel :
    ComputableInPolyTime encodeSATParallel encCNF encGroundPTSInstance := by
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (encList encNat) := by
    unfold CNF.vars
    exact (map (fst encNat encBool)).comp (flatten (encPair encNat encBool))
  have hnVU : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    (length_list encNat).comp hvars
  have hnCU : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    length_list (encList (encPair encNat encBool))
  have hnVB : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encNat :=
    unary_to_binary.comp hnVU
  have hnCB : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encNat :=
    unary_to_binary.comp hnCU
  have hnp : ComputableInPolyTime (fun φ : CNF ℕ => 1 + 3 * φ.vars.length + 2 * φ.length)
      encCNF encNat :=
    binary_add' (binary_add' (const 1) (binary_mul' (const 3) hnVB)) (binary_mul' (const 2) hnCB)
  have hpVar {β : Type} {encB : β ↪ List Bool} {i : β → ℕ}
      (hi : ComputableInPolyTime i encB encUnary) :
      ComputableInPolyTime (fun x => pVar (i x)) encB encNat := by
    unfold pVar; exact binary_add' (const 2) (binary_mul' (const 3) (unary_to_binary.comp hi))
  have hpVal {β : Type} {encB : β ↪ List Bool} {i : β → ℕ} {b : β → Bool}
      (hi : ComputableInPolyTime i encB encUnary) (hb : ComputableInPolyTime b encB encBool) :
      ComputableInPolyTime (fun x => pVal (i x) (b x)) encB encNat := by
    unfold pVal
    exact hb.ite
      (binary_add' (binary_add' (const 2) (binary_mul' (const 3) (unary_to_binary.comp hi)))
        (const 2))
      (binary_add' (binary_add' (const 2) (binary_mul' (const 3) (unary_to_binary.comp hi)))
        (const 1))
  have hpUnsat {β : Type} {encB : β ↪ List Bool} {nV j : β → ℕ}
      (hnV : ComputableInPolyTime nV encB encNat) (hj : ComputableInPolyTime j encB encUnary) :
      ComputableInPolyTime (fun x => pUnsat (nV x) (j x)) encB encNat := by
    unfold pUnsat
    exact binary_add' (binary_add' (const 2) (binary_mul' (const 3) hnV))
      (binary_mul' (const 2) (unary_to_binary.comp hj))
  have hpSat {β : Type} {encB : β ↪ List Bool} {nV j : β → ℕ}
      (hnV : ComputableInPolyTime nV encB encNat) (hj : ComputableInPolyTime j encB encUnary) :
      ComputableInPolyTime (fun x => pSat (nV x) (j x)) encB encNat := by
    unfold pSat
    exact binary_add' (binary_add' (binary_add' (const 2) (binary_mul' (const 3) hnV))
      (binary_mul' (const 2) (unary_to_binary.comp hj))) (const 1)
  have hinit1 : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.vars.length).map fun i => (pVar i, 0))
      encCNF (encList (encPair encNat encNat)) :=
    (map (poly_pair_nat_const' (hpVar id') 0)).comp (range.comp hnVU)
  have hinit2 : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.length).map fun j => (pUnsat φ.vars.length j, 0))
      encCNF (encList (encPair encNat encNat)) :=
    mapWithInput (range.comp hnCU)
      (poly_pair_nat_const' (hpUnsat (hnVB.comp (fst _ _)) (snd _ _)) 0)
  have hinit : ComputableInPolyTime
      (fun φ : CNF ℕ => (pStart, 0) ::
        ((List.range φ.vars.length).map fun i => (pVar i, 0)) ++
        ((List.range φ.length).map fun j => (pUnsat φ.vars.length j, 0)))
      encCNF (encList (encPair encNat encNat)) :=
    poly_cons' (const (pStart, 0)) ((listAppend (encPair encNat encNat)).comp (hinit1.prod hinit2))
  have hrules1 : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.vars.length).flatMap fun i =>
        [{ consumed := [pVar i], preserved := [], created := [(pVal i false, 1)],
           guard := [TimeConstraint.ge 0 1] },
         { consumed := [pVar i], preserved := [], created := [(pVal i true, 1)],
           guard := [TimeConstraint.ge 0 1] }])
      encCNF (encList encGroundRule) := by
    refine flatMapWithInput (range.comp hnVU) ?_
    have hi : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) (encPair encCNF encUnary) encUnary :=
      snd _ _
    have hrF := computableInPolyTime_mkGroundRule
      (poly_cons' (hpVar hi) poly_nil') poly_nil'
      (poly_cons' (poly_pair_nat_const' (hpVal hi (const false)) 1) poly_nil')
      (const [TimeConstraint.ge 0 1])
    have hrT := computableInPolyTime_mkGroundRule
      (poly_cons' (hpVar hi) poly_nil') poly_nil'
      (poly_cons' (poly_pair_nat_const' (hpVal hi (const true)) 1) poly_nil')
      (const [TimeConstraint.ge 0 1])
    exact poly_cons' hrF (poly_cons' hrT poly_nil')
  have hrules2 : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.zipIdx.flatMap fun cj =>
        cj.1.map fun lit =>
          { consumed := [pUnsat φ.vars.length cj.2]
            preserved := [pVal (φ.vars.idxOf lit.1) lit.2]
            created := [(pSat φ.vars.length cj.2, 1)]
            guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] })
      encCNF (encList encGroundRule) := by
    refine flatMapWithInput (zipIdx (encList (encPair encNat encBool))) ?_
    refine mapWithInput ((fst _ _).comp (snd _ _)) ?_
    have hφ : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.1)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encCNF := (fst _ _).comp (fst _ _)
    have hj : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.2.2)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
    have hlitV : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.1)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encNat := (fst _ _).comp (snd _ _)
    have hlitB : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.2)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encBool := (snd _ _).comp (snd _ _)
    have hidx := idxOfWithInput (hvars.comp hφ) hlitV
    exact computableInPolyTime_mkGroundRule
      (poly_cons' (hpUnsat (hnVB.comp hφ) hj) poly_nil')
      (poly_cons' (hpVal hidx hlitB) poly_nil')
      (poly_cons' (poly_pair_nat_const' (hpSat (hnVB.comp hφ) hj) 1) poly_nil')
      (const [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2])
  have hrules := (listAppend encGroundRule).comp (hrules1.prod hrules2)
  have hcrit : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.length).map fun j =>
        { useTime := true
          preds := [pStart, pUnsat φ.vars.length j]
          guard := [{ lhs := 0, rhs := 1, op := .geAdd, offset := 2 }] })
      encCNF (encList encGroundCritPattern) := by
    refine mapWithInput (range.comp hnCU) ?_
    exact computableInPolyTime_mkGroundCritPattern (const true)
      (poly_cons' (const pStart) (poly_cons' (hpUnsat (hnVB.comp (fst _ _)) (snd _ _)) poly_nil'))
      (const ([{ lhs := 0, rhs := 1, op := .geAdd, offset := 2 }] : List (TimeConstraint ℕ)))
  unfold encodeSATParallel
  exact computableInPolyTime_mkGroundPTSInstance hnp (const 2) (const 0) hinit hrules hcrit

private theorem encodeSATParallel_mem_iff (φ : CNF ℕ) :
    φ ∈ SAT ↔ encodeSATParallel φ ∈ BoundedPTSRealizability 2 := by
  let inst := encodeSATParallel φ
  let V := φ.vars
  let nV := V.length
  let nC := φ.length
  have hval : inst.isValid = true := encodeSATParallel_isValid φ
  have hrule_val : ∀ r ∈ inst.rules, r.isValid inst.numPreds inst.Dmax = true :=
    (GroundPTSInstance.isValid_iff.mp hval).2.1
  have hcrit_val : ∀ p ∈ inst.crit, p.isValid inst.numPreds inst.Dmax = true :=
    (GroundPTSInstance.isValid_iff.mp hval).2.2
  change φ ∈ SAT ↔ inst ∈ BoundedPTSRealizability 2
  rw [mem_BoundedPTSRealizability_iff]
  simp only [hval, true_and, mem_SAT, CNF.Satisfiable]
  constructor
  · rintro ⟨σ, hσ⟩
    -- Build an explicit 2-tick compliant lazy trace:
    -- Phase 0 (T = 0): fire `Var i → Val i (σ V[i])@1` for `i = 0 .. nV - 1`, then Tick `0 → 1`.
    -- Phase 1 (T = 1): fire `Unsat j → Sat j@2` using a true literal of `φ[j]` for `j = 0 .. nC -
    -- 1`,
    -- then Tick `1 → 2`.
    have hbody0 := inst.toInitBodyList_eq_map hval
    let mkTF (p t : ℕ) (hp : p ≤ inst.numPreds) :
        TimestampedFact (GroundFact (GroundSig inst.numPreds)) :=
      ⟨groundFactMk inst.numPreds ⟨p, Nat.lt_succ_of_le hp⟩, t⟩
    have hStart_le : pStart ≤ inst.numPreds := by
      dsimp only [inst, encodeSATParallel, pStart]; omega
    have hVar_le : ∀ i < nV, pVar i ≤ inst.numPreds := fun i hi => by
      dsimp only [inst, encodeSATParallel, pVar, nV, V] at hi ⊢; omega
    have hVal_le : ∀ i < nV, ∀ b, pVal i b ≤ inst.numPreds := fun i hi b => by
      dsimp only [inst, encodeSATParallel, nV, V] at hi ⊢
      cases b <;> simp only [pVal, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hUnsat_le : ∀ j < nC, pUnsat nV j ≤ inst.numPreds := fun j hj => by
      dsimp only [inst, encodeSATParallel, pUnsat, nV, nC, V] at hj ⊢; omega
    have hSat_le : ∀ j < nC, pSat nV j ≤ inst.numPreds := fun j hj => by
      dsimp only [inst, encodeSATParallel, pSat, nV, nC, V] at hj ⊢; omega
    -- Phase 0: `nV` steps from `inst.toInitConfig` at `T = 0`.
    let bodyP0 (k : ℕ) : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds))) :=
      {mkTF pStart 0 hStart_le} +
      Multiset.ofList ((List.finRange nV).map fun i =>
        if i.val < k then mkTF (pVal i.val (σ (V[i.val]'i.isLt))) 1 (hVal_le i.val i.isLt _)
        else mkTF (pVar i.val) 0 (hVar_le i.val i.isLt)) +
      Multiset.ofList ((List.finRange nC).map fun j =>
        mkTF (pUnsat nV j.val) 0 (hUnsat_le j.val j.isLt))
    have hphase0 : ∀ k ≤ nV, ∃ P : FiniteTrace inst.toTimedMSR inst.toInitConfig k,
        P.IsLazy ∧ P.tickCount = 0 ∧
        (∀ idx : Fin (k + 1), (P.cfg idx).globalTime = 0) ∧
        (P.cfg (Fin.last k)).body = bodyP0 k := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨⟨fun _ => inst.toInitConfig, rfl, fun i => Fin.elim0 i⟩,
          fun i => Fin.elim0 i, rfl, fun _ => rfl, ?_⟩
        change Multiset.ofList inst.toInitBodyList = bodyP0 0
        have hinit : inst.initFacts =
            (pStart, 0) :: ((List.range nV).map fun i => (pVar i, 0)) ++
              ((List.range nC).map fun j => (pUnsat nV j, 0)) := rfl
        rw [hbody0, hinit, List.cons_append, List.map_cons, List.map_append,
          List.map_map, List.map_map]
        dsimp only [bodyP0]
        simp only [Nat.not_lt_zero, ↓reduceIte, hStart_le]
        change (mkTF pStart 0 hStart_le ::ₘ
          (Multiset.ofList _ + Multiset.ofList _)) = _
        rw [← Multiset.singleton_add, ← add_assoc]
        congr 1
        · congr 1; congr 1
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          have hi : i < nV := by simpa using hi1
          have hle : pVar i ≤ inst.numPreds := hVar_le i hi
          simp [mkTF, hle]
        · congr 1
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          have hj : j < nC := by simpa using hj1
          have hle : pUnsat nV j ≤ inst.numPreds := hUnsat_le j hj
          simp [mkTF, hle]
      | succ k ih =>
        intro hk
        obtain ⟨P, hPlazy, hPt, hPg, hPbody⟩ := ih (by omega)
        let b := σ (V[k]'(by omega))
        let r : GroundRule :=
          { consumed := [pVar k], preserved := [], created := [(pVal k b, 1)],
            guard := [TimeConstraint.ge 0 1] }
        have hr_mem : r ∈ inst.rules := by
          simp only [inst, encodeSATParallel, List.mem_append, List.mem_flatMap, List.mem_range]
          left; refine ⟨k, by dsimp only [nV, V] at hk; omega, ?_⟩
          cases hb : σ (V[k]'(by omega)) <;> simp [r, b, hb]
        have hr_val := hrule_val r hr_mem
        let idxK : Fin nV := ⟨k, by omega⟩
        let lrest := (List.finRange nV).erase idxK
        have hperm : List.Perm (List.finRange nV) (idxK :: lrest) :=
          List.perm_cons_erase (List.mem_finRange idxK)
        let f0 (i : Fin nV) :=
          if i.val < k then mkTF (pVal i.val (σ (V[i.val]'i.isLt))) 1 (hVal_le i.val i.isLt _)
          else mkTF (pVar i.val) 0 (hVar_le i.val i.isLt)
        let f1 (i : Fin nV) :=
          if i.val < k + 1 then mkTF (pVal i.val (σ (V[i.val]'i.isLt))) 1 (hVal_le i.val i.isLt _)
          else mkTF (pVar i.val) 0 (hVar_le i.val i.isLt)
        have hfl_eq : lrest.map f0 = lrest.map f1 := by
          have hnd : idxK ∉ lrest :=
            (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange nV))).1
          refine List.map_congr_left fun i hi => ?_
          have hne : i.val ≠ k := fun h => hnd ((show i = idxK from Fin.ext h) ▸ hi)
          simp only [f0, f1]
          by_cases hlt : i.val < k
          · simp [hlt, show i.val < k + 1 by omega]
          · simp [hlt, show ¬ (i.val < k + 1) by omega]
        have hsplit0 : Multiset.ofList ((List.finRange nV).map f0) =
            {mkTF (pVar k) 0 (hVar_le k (by omega))} + Multiset.ofList (lrest.map f0) := by
          have hp := Multiset.coe_eq_coe.mpr (hperm.map f0)
          rw [hp, List.map_cons]
          change (f0 idxK ::ₘ Multiset.ofList (lrest.map f0)) = _
          rw [← Multiset.singleton_add]
          simp [f0, idxK]
        have hsplit1 : Multiset.ofList ((List.finRange nV).map f1) =
            {mkTF (pVal k b) 1 (hVal_le k (by omega) b)} + Multiset.ofList (lrest.map f0) := by
          have hp := Multiset.coe_eq_coe.mpr (hperm.map f1)
          rw [hp, List.map_cons, ← hfl_eq]
          change (f1 idxK ::ₘ Multiset.ofList (lrest.map f0)) = _
          rw [← Multiset.singleton_add]
          simp [f1, idxK, b]
        have hbody_k : (P.cfg (Fin.last k)).body =
            {mkTF (pVar k) 0 (hVar_le k (by omega))} +
              ({mkTF pStart 0 hStart_le} + Multiset.ofList (lrest.map f0) +
                Multiset.ofList ((List.finRange nC).map fun j =>
                  mkTF (pUnsat nV j.val) 0 (hUnsat_le j.val j.isLt))) := by
          rw [hPbody]; unfold bodyP0; rw [hsplit0]; ac_rfl
        have hTlast : (P.cfg (Fin.last k)).globalTime = 0 := hPg (Fin.last k)
        obtain ⟨S', hS'T, hS'body, hS'step⟩ := groundRule_10_applies hr_mem hr_val rfl rfl rfl rfl
          (hVar_le k (by omega)) (hVal_le k (by omega) b) (by cases b <;> simp [pVal])
          (by omega : 0 ≤ (P.cfg (Fin.last k)).globalTime) hbody_k
        let cfgs : Fin (k + 2) → Configuration (GroundSig inst.numPreds) := fun i =>
          if h : i.val ≤ k then P.cfg ⟨i.val, Nat.lt_succ_of_le h⟩ else S'
        have hclazy : ∀ i : Fin (k +
          1), inst.toTimedMSR.LazyStep (cfgs i.castSucc) (cfgs i.succ) := by
          intro i
          by_cases hi : i.val < k
          · simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ k),
              dite_eq_left (by omega : i.val + 1 ≤ k)]
            exact hPlazy ⟨i.val, hi⟩
          · have heq : i.val = k := by omega
            simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ k),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ k))]
            have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext heq
            rw [hidx]; exact hS'step
        have hcg0 : ∀ idx : Fin (k + 2), (cfgs idx).globalTime = 0 := by
          intro idx
          by_cases hi : idx.val ≤ k
          · simp only [cfgs, dite_eq_left hi]; exact hPg _
          · simp only [cfgs, dite_eq_right hi, hS'T, hTlast]
        refine ⟨⟨cfgs, by simp [cfgs, P.start_eq], fun i => (hclazy i).toStep⟩, hclazy, ?_,
          hcg0, ?_⟩
        · rw [FiniteTrace.tickCount_eq_card_filter]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro i _; simp [hcg0 i.castSucc, hcg0 i.succ]
        · simp only [cfgs, Fin.val_last, dite_eq_right (by omega : ¬ (k + 1 ≤ k)), hS'body,
            hTlast, Nat.zero_add]
          unfold bodyP0; rw [hsplit1]; ac_rfl
    obtain ⟨P0, hP0lazy, -, hP0g, hP0body⟩ := hphase0 nV le_rfl
    -- Tick `0 → 1`: at `P0.cfg (Fin.last nV)`, no rule is enabled because all `Var` are gone and
    -- all `Val` have timestamp `1 > 0 = globalTime`!
    let S_mid0 := P0.cfg (Fin.last nV)
    have hSmid0_T : S_mid0.globalTime = 0 := hP0g (Fin.last nV)
    have hno0 : ¬ inst.toTimedMSR.SomeInstEnabled S_mid0 := by
      rintro ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, σr, τ, rest, -, hT0, hguard, hpres, hbody1, -, -⟩
      have hT0' : τ 0 = 0 := by simpa [hSmid0_T] using hT0
      simp only [inst, encodeSATParallel, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map] at hr_mem
      rcases hr_mem with ⟨i, hi, hr⟩ | ⟨⟨c, j⟩, hcj, ⟨v, b⟩, hlit, rfl⟩
      · have hcons_eq : r.consumed = [pVar i] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl
        have hmemV : mkTF (pVar i) (τ 1) (hVar_le i hi) ∈ S_mid0.body := by
          rw [hbody1]
          simp [hcons_eq, mkTF, hVar_le i hi]
        rw [hP0body] at hmemV
        simp only [bodyP0, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_coe,
          List.mem_map, List.mem_finRange, true_and] at hmemV
        rcases hmemV with (heq | ⟨i', heq⟩) | ⟨j', heq⟩
        · exact pVar_ne_pStart i (pred_eq_of_mk_eq heq).1
        · simp only [i'.isLt, ↓reduceIte] at heq
          exact pVar_ne_pVal i i'.val _ (pred_eq_of_mk_eq heq).1.symm
        · have hv := (pred_eq_of_mk_eq heq).1
          simp only [pVar, pUnsat] at hv; dsimp only [nV, V] at hv; omega
      · have hge2 : τ 2 ≤ 0 := by
          have hg := hguard (TimeConstraint.ge 0 2) (by simp)
          simpa [hT0'] using hg
        have hc_mem : c ∈ φ := by
          rcases List.mem_iff_getElem.mp hcj with ⟨k, hk, heq⟩
          rw [List.length_zipIdx] at hk
          have h1 := congrArg Prod.fst heq; simp only [List.getElem_zipIdx] at h1
          rw [← h1]; exact List.getElem_mem hk
        have hv_mem : v ∈ V := by
          simp only [V, CNF.vars, List.mem_map, List.mem_flatten]
          exact ⟨(v, b), ⟨c, hc_mem, hlit⟩, rfl⟩
        have hidx_lt : V.idxOf v < nV := List.idxOf_lt_length_of_mem hv_mem
        have hmemVal : mkTF (pVal (V.idxOf v) b) (τ 2) (hVal_le _ hidx_lt b) ∈ S_mid0.body := by
          rw [hbody1]
          have hle := hVal_le (V.idxOf v) hidx_lt b
          exact Multiset.mem_add.mpr (Or.inr (Multiset.singleton_le.mp (by
            simpa [mkTF, show pVal (φ.vars.idxOf v) b ≤ inst.numPreds from hle]
              using hpres)))
        rw [hP0body] at hmemVal
        simp only [bodyP0, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_coe,
          List.mem_map, List.mem_finRange, true_and] at hmemVal
        rcases hmemVal with (heq | ⟨i', heq⟩) | ⟨j', heq⟩
        · exact pVal_ne_pStart _ b (pred_eq_of_mk_eq heq).1
        · simp only [i'.isLt, ↓reduceIte] at heq
          have ht := (pred_eq_of_mk_eq heq).2; omega
        · have hv := (pred_eq_of_mk_eq heq).1
          cases b <;> simp only [pVal, pUnsat, Bool.false_eq_true, ↓reduceIte] at hv <;> omega
    -- Phase 1: from `S_mid0.tick` (at `T = 1`), fire `Unsat j → Sat j@2` for `j = 0 .. nC - 1`.
    let S1_start := S_mid0.tick
    let bodyP1 (k : ℕ) : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds))) :=
      {mkTF pStart 0 hStart_le} +
      Multiset.ofList ((List.finRange nV).map fun i =>
        mkTF (pVal i.val (σ (V[i.val]'i.isLt))) 1 (hVal_le i.val i.isLt _)) +
      Multiset.ofList ((List.finRange nC).map fun j =>
        if j.val < k then mkTF (pSat nV j.val) 2 (hSat_le j.val j.isLt)
        else mkTF (pUnsat nV j.val) 0 (hUnsat_le j.val j.isLt))
    have hphase1 : ∀ k ≤ nC, ∃ P : FiniteTrace inst.toTimedMSR S1_start k,
        P.IsLazy ∧ (∀ idx : Fin (k + 1), (P.cfg idx).globalTime = 1) ∧
        (P.cfg (Fin.last k)).body = bodyP1 k := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨⟨fun _ => S1_start, rfl, fun i => Fin.elim0 i⟩,
          fun i => Fin.elim0 i, fun _ => by simp [S1_start, hSmid0_T], ?_⟩
        simp only [S1_start, S_mid0, Configuration.tick_body, hP0body, bodyP0, bodyP1,
          Nat.not_lt_zero, ↓reduceIte]
        congr 1; congr 1; congr 1
        refine List.map_congr_left fun i _ => by simp [i.isLt]
      | succ k ih =>
        intro hk
        obtain ⟨P, hPlazy, hPg, hPbody⟩ := ih (by omega)
        have hck_mem : φ[k]'(by omega) ∈ φ := List.getElem_mem (by omega)
        have hck_eval : (φ[k]'(by omega)).eval σ = true :=
          (CNF.eval_eq_true_iff σ φ).mp hσ _ hck_mem
        obtain ⟨⟨v, b⟩, hlit, hσv⟩ := (Clause.eval_eq_true_iff σ _).mp hck_eval
        have hv_mem : v ∈ V := by
          simp only [V, CNF.vars, List.mem_map, List.mem_flatten]
          exact ⟨(v, b), ⟨φ[k]'(by omega), hck_mem, hlit⟩, rfl⟩
        have hidx_lt : V.idxOf v < nV := List.idxOf_lt_length_of_mem hv_mem
        have hVget : V[V.idxOf v]'hidx_lt = v := List.getElem_idxOf hidx_lt
        let r : GroundRule :=
          { consumed := [pUnsat nV k], preserved := [pVal (V.idxOf v) b],
            created := [(pSat nV k, 1)],
            guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] }
        have hr_mem : r ∈ inst.rules := by
          simp only [inst, encodeSATParallel, List.mem_append, List.mem_flatMap, List.mem_map]
          right
          refine ⟨(φ[k]'(by omega), k), ?_, (v, b), hlit, rfl⟩
          have hlk : k < φ.zipIdx.length := by rw [List.length_zipIdx]; omega
          have hgz : φ.zipIdx[k]'hlk = (φ[k]'(by omega), k) := by simp [List.getElem_zipIdx]
          rw [← hgz]; exact List.getElem_mem hlk
        have hr_val := hrule_val r hr_mem
        let idxJ : Fin nC := ⟨k, by omega⟩
        let lrest := (List.finRange nC).erase idxJ
        have hperm : List.Perm (List.finRange nC) (idxJ :: lrest) :=
          List.perm_cons_erase (List.mem_finRange idxJ)
        let g0 (j : Fin nC) :=
          if j.val < k then mkTF (pSat nV j.val) 2 (hSat_le j.val j.isLt)
          else mkTF (pUnsat nV j.val) 0 (hUnsat_le j.val j.isLt)
        let g1 (j : Fin nC) :=
          if j.val < k + 1 then mkTF (pSat nV j.val) 2 (hSat_le j.val j.isLt)
          else mkTF (pUnsat nV j.val) 0 (hUnsat_le j.val j.isLt)
        have hgl_eq : lrest.map g0 = lrest.map g1 := by
          have hnd : idxJ ∉ lrest :=
            (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange nC))).1
          refine List.map_congr_left fun j hj => ?_
          have hne : j.val ≠ k := fun h => hnd ((show j = idxJ from Fin.ext h) ▸ hj)
          simp only [g0, g1]
          by_cases hlt : j.val < k
          · simp [hlt, show j.val < k + 1 by omega]
          · simp [hlt, show ¬ (j.val < k + 1) by omega]
        have hsplit0 : Multiset.ofList ((List.finRange nC).map g0) =
            {mkTF (pUnsat nV k) 0 (hUnsat_le k (by omega))} + Multiset.ofList (lrest.map g0) := by
          have hp := Multiset.coe_eq_coe.mpr (hperm.map g0)
          rw [hp, List.map_cons]
          change (g0 idxJ ::ₘ Multiset.ofList (lrest.map g0)) = _
          rw [← Multiset.singleton_add]; simp [g0, idxJ]
        have hsplit1 : Multiset.ofList ((List.finRange nC).map g1) =
            {mkTF (pSat nV k) 2 (hSat_le k (by omega))} + Multiset.ofList (lrest.map g0) := by
          have hp := Multiset.coe_eq_coe.mpr (hperm.map g1)
          rw [hp, List.map_cons, ← hgl_eq]
          change (g1 idxJ ::ₘ Multiset.ofList (lrest.map g0)) = _
          rw [← Multiset.singleton_add]; simp [g1, idxJ]
        let rest := {mkTF pStart 0 hStart_le} +
          Multiset.ofList ((List.finRange nV).map fun i =>
            mkTF (pVal i.val (σ (V[i.val]'i.isLt))) 1 (hVal_le i.val i.isLt _)) +
          Multiset.ofList (lrest.map g0)
        have hbody_k : (P.cfg (Fin.last k)).body =
            {mkTF (pUnsat nV k) 0 (hUnsat_le k (by omega))} + rest := by
          rw [hPbody]; unfold bodyP1; rw [hsplit0]; dsimp only [rest]; ac_rfl
        have hpres_mem : mkTF (pVal (V.idxOf v) b) 1 (hVal_le _ hidx_lt b) ∈ rest := by
          simp only [rest, Multiset.mem_add, Multiset.mem_coe, List.mem_map, List.mem_finRange,
            true_and]
          left; right
          refine ⟨⟨V.idxOf v, hidx_lt⟩, ?_⟩
          simp [hVget, hσv]
        have hTlast : (P.cfg (Fin.last k)).globalTime = 1 := hPg (Fin.last k)
        obtain ⟨S', hS'T, hS'body, hS'step⟩ := groundRule_11_applies hr_mem hr_val rfl rfl rfl rfl
          (hUnsat_le k (by omega)) (hVal_le _ hidx_lt b) (hSat_le k (by omega))
          (by simp only [pSat]; omega) (by omega) (by omega) hbody_k hpres_mem
        let cfgs : Fin (k + 2) → Configuration (GroundSig inst.numPreds) := fun i =>
          if h : i.val ≤ k then P.cfg ⟨i.val, Nat.lt_succ_of_le h⟩ else S'
        have hclazy : ∀ i : Fin (k +
          1), inst.toTimedMSR.LazyStep (cfgs i.castSucc) (cfgs i.succ) := by
          intro i
          by_cases hi : i.val < k
          · simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ k),
              dite_eq_left (by omega : i.val + 1 ≤ k)]
            exact hPlazy ⟨i.val, hi⟩
          · have heq : i.val = k := by omega
            simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ k),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ k))]
            have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext heq
            rw [hidx]; exact hS'step
        refine ⟨⟨cfgs, by simp [cfgs, P.start_eq], fun i => (hclazy i).toStep⟩, hclazy,
          fun idx => by
            by_cases hi : idx.val ≤ k
            · simp only [cfgs, dite_eq_left hi]; exact hPg _
            · simp only [cfgs, dite_eq_right hi, hS'T, hTlast],
          by
            simp only [cfgs, Fin.val_last, dite_eq_right (by omega : ¬ (k + 1 ≤ k)), hS'body,
              hTlast]
            unfold bodyP1; rw [hsplit1]; dsimp only [rest]; ac_rfl⟩
    obtain ⟨P1, hP1lazy, hP1g, hP1body⟩ := hphase1 nC le_rfl
    -- Tick `1 → 2`: at `P1.cfg (Fin.last nC)`, no `Var` and no `Unsat` remain, so no rule is
    -- enabled!
    let S_mid1 := P1.cfg (Fin.last nC)
    have hno1 : ¬ inst.toTimedMSR.SomeInstEnabled S_mid1 := by
      rintro ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, _, τ, rest, -, -, -, -, hbody1, -, -⟩
      simp only [inst, encodeSATParallel, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map] at hr_mem
      rcases hr_mem with ⟨i, hi, hr⟩ | ⟨⟨c, j⟩, hcj, ⟨v, b⟩, -, rfl⟩
      · have hcons_eq : r.consumed = [pVar i] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl
        have hmemV : mkTF (pVar i) (τ 1) (hVar_le i hi) ∈ S_mid1.body := by
          rw [hbody1]
          simp [hcons_eq, mkTF, hVar_le i hi]
        rw [hP1body] at hmemV
        simp only [bodyP1, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_coe,
          List.mem_map, List.mem_finRange, true_and] at hmemV
        rcases hmemV with (heq | ⟨i', heq⟩) | ⟨j', heq⟩
        · exact pVar_ne_pStart i (pred_eq_of_mk_eq heq).1
        · exact pVar_ne_pVal i i'.val _ (pred_eq_of_mk_eq heq).1.symm
        · simp only [j'.isLt, ↓reduceIte] at heq
          have hv := (pred_eq_of_mk_eq heq).1
          simp only [pVar, pSat] at hv
          dsimp only [nV, V] at hv; omega
      · have hj : j < nC := by
          rcases List.mem_iff_getElem.mp hcj with ⟨k, hk, heq⟩
          rw [List.length_zipIdx] at hk
          have h2 := congrArg Prod.snd heq; simp only [List.getElem_zipIdx,
            Nat.zero_add] at h2; dsimp only [nC]; omega
        have hmemU : mkTF (pUnsat nV j) (τ 1) (hUnsat_le j hj) ∈ S_mid1.body := by
          rw [hbody1]
          have hle : pUnsat φ.vars.length j ≤ inst.numPreds := hUnsat_le j hj
          simp [mkTF, hle, nV, V]
        rw [hP1body] at hmemU
        simp only [bodyP1, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_coe,
          List.mem_map, List.mem_finRange, true_and] at hmemU
        rcases hmemU with (heq | ⟨i', heq⟩) | ⟨j', heq⟩
        · have hv := (pred_eq_of_mk_eq heq).1; simp only [pUnsat, pStart] at hv; omega
        · have hv := (pred_eq_of_mk_eq heq).1
          have hi' : i'.val < nV := i'.isLt
          cases hb : σ (V[i'.val]'i'.isLt)
          · rw [hb] at hv; simp only [pUnsat, pVal, Bool.false_eq_true, ↓reduceIte, nV, V] at hi' hv
            omega
          · rw [hb] at hv; simp only [pUnsat, pVal, ↓reduceIte, nV, V] at hi' hv; omega
        · simp only [j'.isLt, ↓reduceIte] at heq
          have hv := (pred_eq_of_mk_eq heq).1; simp only [pUnsat, pSat] at hv; omega
    -- Assemble full trace of length `L = nV + 1 + nC + 1`:
    let L := nV + 1 + nC + 1
    let fullCfg (i : Fin (L + 1)) : Configuration (GroundSig inst.numPreds) :=
      if h1 : i.val ≤ nV then P0.cfg ⟨i.val, Nat.lt_succ_of_le h1⟩
      else if h2 : i.val ≤ nV + 1 + nC then P1.cfg ⟨i.val - (nV + 1), by omega⟩
      else S_mid1.tick
    have hfull_lazy : ∀ i : Fin L,
      inst.toTimedMSR.LazyStep (fullCfg i.castSucc) (fullCfg i.succ) := by
      intro i
      have hiL : i.val < nV + 1 + nC + 1 := i.isLt
      by_cases h1 : i.val < nV
      · simp only [fullCfg, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ nV),
          dite_eq_left (by omega : i.val + 1 ≤ nV)]
        exact hP0lazy ⟨i.val, h1⟩
      · by_cases h1e : i.val = nV
        · simp only [fullCfg, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ nV),
            dite_eq_right (by omega : ¬ (i.val + 1 ≤ nV)),
            dite_eq_left (by omega : i.val + 1 ≤ nV + 1 + nC)]
          have hidx0 : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (nV + 1)) = Fin.last nV :=
            Fin.ext h1e
          have hidx1 : (⟨i.val + 1 - (nV + 1), by omega⟩ : Fin (nC + 1)) = 0 :=
            Fin.ext (by simp; omega)
          rw [hidx0, hidx1, P1.start_eq]
          exact Or.inr ⟨hno0, rfl⟩
        · by_cases h2 : i.val < nV + 1 + nC
          · simp only [fullCfg, Fin.val_castSucc, Fin.val_succ,
              dite_eq_right (by omega : ¬ (i.val ≤ nV)),
              dite_eq_left (by omega : i.val ≤ nV + 1 + nC),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ nV)),
              dite_eq_left (by omega : i.val + 1 ≤ nV + 1 + nC)]
            have h := hP1lazy ⟨i.val - (nV + 1), by omega⟩
            convert h using 2
            · apply Fin.ext; simp
            · apply Fin.ext; simp; omega
          · have h2e : i.val = nV + 1 + nC := by omega
            simp only [fullCfg, Fin.val_castSucc, Fin.val_succ,
              dite_eq_right (by omega : ¬ (i.val ≤ nV)),
              dite_eq_left (by omega : i.val ≤ nV + 1 + nC),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ nV)),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ nV + 1 + nC))]
            have hidx : (⟨i.val - (nV + 1), by omega⟩ : Fin (nC + 1)) = Fin.last nC :=
              Fin.ext (by simp; omega)
            rw [hidx]
            exact Or.inr ⟨hno1, rfl⟩
    let Pfull : FiniteTrace inst.toTimedMSR inst.toInitConfig L :=
      ⟨fullCfg, by simp [fullCfg, P0.start_eq], fun i => (hfull_lazy i).toStep⟩
    refine ⟨L, Pfull, hfull_lazy, ?_, ?_⟩
    · -- Compliance: for `i ≤ nV + 1 + nC`, `globalTime ≤ 1 < 2`; at `i = L`, no `pUnsat` remains!
      intro i hcrit
      rw [CriticalSpec.isCritical_iff] at hcrit
      simp only [GroundPTSInstance.toCriticalSpec_patterns] at hcrit
      rcases hcrit with ⟨_, ⟨pat, hpat, hp, rfl⟩, _, τ, -, hguard, hsub⟩
      simp only [inst, encodeSATParallel, List.mem_map, List.mem_range] at hpat
      rcases hpat with ⟨j, hj, rfl⟩
      have hT0 : τ 0 = (Pfull.cfg i).globalTime := by
        have hmem : ⟨GroundFact.time (GroundSig inst.numPreds), τ 0⟩ ∈ (Pfull.cfg i).toMultiset :=
          Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (by
            simp only [GroundCritPattern.toCritPattern_facts, ↓reduceIte,
              InstantaneousRule.instPre_cons, groundPatMk_subst, groundFact_time_eq_mk]
            exact List.mem_cons_self))
        rcases ((Pfull.cfg i).mem_toMultiset_iff _).mp hmem with heq | hb
        · exact congrArg TimestampedFact.time heq
        · exact False.elim ((Pfull.cfg i).body_nonTime _ hb rfl)
      have hge2 : τ 1 + 2 ≤ τ 0 := by
        have hg := hguard { lhs := 0, rhs := 1, op := .geAdd, offset := 2 } (by simp)
        simpa using hg
      by_cases h1 : i.val ≤ nV
      · have hgi : (Pfull.cfg i).globalTime = 0 := by
          simp only [Pfull, fullCfg, dite_eq_left h1]; exact hP0g _
        omega
      · by_cases h2 : i.val ≤ nV + 1 + nC
        · have hgi : (Pfull.cfg i).globalTime = 1 := by
            simp only [Pfull, fullCfg, dite_eq_right h1, dite_eq_left h2]; exact hP1g _
          omega
        · have hbodyL : (Pfull.cfg i).body = bodyP1 nC := by
            simp only [Pfull, fullCfg, dite_eq_right h1, dite_eq_right h2, S_mid1,
              Configuration.tick_body, hP1body]
          have hmemU : mkTF (pUnsat nV j) (τ 2) (hUnsat_le j hj) ∈ (Pfull.cfg i).toMultiset :=
            Multiset.mem_of_le hsub (by
              have hle : pUnsat φ.vars.length j ≤ inst.numPreds := hUnsat_le j hj
              simp [mkTF, hle, nV, V])
          have hmemUb : mkTF (pUnsat nV j) (τ 2) (hUnsat_le j hj) ∈ bodyP1 nC := by
            rw [← hbodyL]
            rcases ((Pfull.cfg i).mem_toMultiset_iff _).mp hmemU with heq | hb
            · have hv := congrArg (fun x => x.fact.pred.val) heq
              simp only [mkTF, groundFactMk_pred, GroundFact.time_pred, GroundSig_timePred,
                pUnsat] at hv
              omega
            · exact hb
          simp only [bodyP1, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_coe,
            List.mem_map, List.mem_finRange, true_and] at hmemUb
          rcases hmemUb with (heq | ⟨i', heq⟩) | ⟨j', heq⟩
          · have hv := (pred_eq_of_mk_eq heq).1; simp only [pUnsat, pStart] at hv; omega
          · have hv := (pred_eq_of_mk_eq heq).1
            have hi' : i'.val < nV := i'.isLt
            cases hb : σ (V[i'.val]'i'.isLt)
            · rw [hb] at hv
              simp only [pUnsat, pVal, Bool.false_eq_true, ↓reduceIte, nV, V] at hi' hv; omega
            · rw [hb] at hv; simp only [pUnsat, pVal, ↓reduceIte, nV, V] at hi' hv; omega
          · simp only [j'.isLt, ↓reduceIte] at heq
            have hv := (pred_eq_of_mk_eq heq).1; simp only [pUnsat, pSat] at hv; omega
    · -- Tick count = 2 (the only ticks are at `nV` and `nV + 1 + nC`).
      have hg_end : (Pfull.cfg (Fin.last L)).globalTime = 2 := by
        simp only [Pfull, fullCfg, Fin.val_last,
          dite_eq_right (by dsimp only [L]; omega : ¬ (L ≤ nV)),
          dite_eq_right (by dsimp only [L]; omega : ¬ (L ≤ nV + 1 + nC)),
          S_mid1, Configuration.tick_globalTime, hP1g (Fin.last nC)]
      have htc : (Pfull.cfg (Fin.last L)).globalTime =
          inst.toInitConfig.globalTime + Pfull.tickCount := Pfull.last_globalTime_eq
      have hinit : inst.toInitConfig.globalTime = 0 := rfl
      omega
  · -- Reverse direction: extract a satisfying assignment from any 2-tick compliant lazy trace!
    rintro ⟨L, P, -, hcomp, hticks⟩
    -- Invariant along ANY trace of `encodeSATParallel φ`:
    -- (1) `Start@0 ∈ (P.cfg idx).body`
    -- (2) `∀ i < nV, countPred body (pVar i) + countPred body (pVal i false) + countPred body (pVal
    -- i true) = 1`
    -- (3) `∀ j < nC, countPred body (pUnsat nV j) = 0 → ∃ lit ∈ φ[j], 0 < countPred body (pVal
    -- (V.idxOf lit.1) lit.2)`
    have hinv : ∀ idx : Fin (L + 1),
        (⟨groundFactMk inst.numPreds ⟨pStart, by
            dsimp only [inst, encodeSATParallel, pStart]; omega⟩, 0⟩ ∈
          (P.cfg idx).body) ∧
        (∀ i < nV,
          countPred (P.cfg idx).body (pVar i) +
          countPred (P.cfg idx).body (pVal i false) +
          countPred (P.cfg idx).body (pVal i true) = 1) ∧
        (∀ (j : ℕ) (hj : j < nC),
          countPred (P.cfg idx).body (pUnsat nV j) = 0 →
            ∃ lit ∈ φ[j]'hj, 0 < countPred (P.cfg idx).body (pVal (V.idxOf lit.1) lit.2)) := by
      intro ⟨k, hk⟩
      induction k with
      | zero =>
        have hz : (⟨0, hk⟩ : Fin (L + 1)) = 0 := rfl
        rw [hz, P.start_eq]
        have hbody0 := inst.toInitBodyList_eq_map hval
        change _ ∧ _ ∧ _
        have hS0 : inst.toInitConfig.body = Multiset.ofList inst.toInitBodyList := rfl
        rw [hS0, hbody0]
        refine ⟨?_, ?_, ?_⟩
        · rw [Multiset.mem_coe, List.mem_map]
          refine ⟨(pStart, 0), ?_, ?_⟩
          · simp [inst, encodeSATParallel]
          · have h1le : pStart ≤ inst.numPreds := by
              dsimp only [inst, encodeSATParallel, pStart]; omega
            simp [h1le]
        · intro i hi
          rw [countPred_ofList, countPred_ofList, countPred_ofList]
          simp only [inst, encodeSATParallel, List.map_cons, List.map_append, List.map_map,
            List.countP_cons, List.countP_append, List.countP_map, Function.comp_def,
            groundFactMk_pred]
          have hStartLe : pStart ≤ 1 + 3 * nV + 2 * nC := by dsimp only [pStart]; omega
          have h1 : decide ((if pStart ≤ 1 + 3 * nV + 2 * nC then pStart else 0) = pVar i) =
              false := by
            simp only [hStartLe, ↓reduceIte, decide_eq_false_iff_not]; dsimp only [pStart, pVar]
            omega
          have h2 : decide ((if pStart ≤ 1 + 3 * nV + 2 * nC then pStart else 0) = pVal i false) =
              false := by
            simp only [hStartLe, ↓reduceIte, decide_eq_false_iff_not]
            simp only [pStart, pVal, Bool.false_eq_true, ↓reduceIte]; omega
          have h3 : decide ((if pStart ≤ 1 + 3 * nV + 2 * nC then pStart else 0) = pVal i true) =
              false := by
            simp only [hStartLe, ↓reduceIte, decide_eq_false_iff_not]
            simp only [pStart, pVal, ↓reduceIte]; omega
          have hV1 : (List.range nV).countP (fun x =>
              decide ((if pVar x ≤ 1 + 3 * nV + 2 * nC then pVar x else 0) = pVar i)) = 1 := by
            have hcongr : (List.range nV).countP (fun x =>
                decide ((if pVar x ≤ 1 + 3 * nV + 2 * nC then pVar x else 0) = pVar i)) =
                (List.range nV).countP (fun x => decide (x = i)) := by
              refine List.countP_congr fun x hx => ?_
              rw [List.mem_range] at hx
              have hxle : pVar x ≤ 1 + 3 * nV + 2 * nC := by simp [pVar]; omega
              simp only [hxle, ↓reduceIte, decide_eq_true_eq]
              exact ⟨pVar_inj, fun h => h ▸ rfl⟩
            rw [hcongr, List.countP_eq_length_filter]
            have hflt : (List.range nV).filter (fun x => decide (x = i)) = [i] := by
              have hperm := List.perm_cons_erase (List.mem_range.mpr hi)
              have hnd := List.nodup_range (n := nV)
              have hf := hperm.filter (fun x => decide (x = i))
              have hnil : ((List.range nV).erase i).filter (fun x => decide (x = i)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx
                have hne : x ≠ i := fun heq =>
                  (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 (heq ▸ hx)
                simp [hne]
              simp only [List.filter_cons, decide_true, ↓reduceIte, hnil] at hf
              exact List.Perm.eq_singleton hf
            rw [hflt]; rfl
          have hV2 : (List.range nV).countP (fun x =>
              decide ((if pVar x ≤ 1 + 3 * nV + 2 * nC then pVar x else 0) = pVal i false)) =
                0 := by
            rw [List.countP_eq_zero]; intro x hx; rw [List.mem_range] at hx
            have hxle : pVar x ≤ 1 + 3 * nV + 2 * nC := by simp [pVar]; omega
            simp only [hxle, ↓reduceIte, decide_eq_true_eq]; exact pVar_ne_pVal x i false
          have hV3 : (List.range nV).countP (fun x =>
              decide ((if pVar x ≤ 1 + 3 * nV + 2 * nC then pVar x else 0) = pVal i true)) = 0 := by
            rw [List.countP_eq_zero]; intro x hx; rw [List.mem_range] at hx
            have hxle : pVar x ≤ 1 + 3 * nV + 2 * nC := by simp [pVar]; omega
            simp only [hxle, ↓reduceIte, decide_eq_true_eq]; exact pVar_ne_pVal x i true
          have hC0 : ∀ p, p < 2 + 3 * nV →
              (List.range nC).countP (fun x =>
                decide ((if pUnsat nV x ≤ 1 + 3 * nV + 2 * nC then pUnsat nV x else 0) = p)) =
                  0 := by
            intro p hp
            rw [List.countP_eq_zero]; intro x hx; rw [List.mem_range] at hx
            have hxle : pUnsat nV x ≤ 1 + 3 * nV + 2 * nC := by
              dsimp only [pUnsat, nV, nC, V] at hx ⊢; omega
            simp only [hxle, ↓reduceIte, decide_eq_true_eq]
            dsimp only [pUnsat, nV, V] at hp ⊢; omega
          rw [h1, h2, h3, hV1, hV2, hV3,
            hC0 (pVar i) (by simp [pVar]; omega),
            hC0 (pVal i false) (by simp [pVal]; omega),
            hC0 (pVal i true) (by simp [pVal]; omega)]
          simp
        · intro j hj hzero
          exfalso
          have hle : pUnsat nV j ≤ inst.numPreds := by
            dsimp only [inst, encodeSATParallel, pUnsat, nV, nC, V] at hj ⊢; omega
          have hmemU : (⟨groundFactMk inst.numPreds ⟨pUnsat nV j, Nat.lt_succ_of_le hle⟩, 0⟩ :
              TimestampedFact (GroundFact (GroundSig inst.numPreds))) ∈
              Multiset.ofList (inst.initFacts.map fun pt =>
                (⟨groundFactMk inst.numPreds
                  ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0, by split_ifs <;> omega⟩, pt.2⟩ :
                  TimestampedFact (GroundFact (GroundSig inst.numPreds)))) := by
            rw [Multiset.mem_coe, List.mem_map]
            refine ⟨(pUnsat nV j, 0), ?_, ?_⟩
            · dsimp only [inst, encodeSATParallel]
              rw [List.mem_append, List.mem_map]
              exact Or.inr ⟨j, List.mem_range.mpr hj, rfl⟩
            · simp [hle]
          have hpos : 0 < countPred _ (pUnsat nV j) :=
            (countPred_pos_iff_exists _ _).mpr ⟨_, hmemU, by simp⟩
          omega
      | succ k ih =>
        obtain ⟨hStart_k, hVar_k, hCls_k⟩ := ih (by omega)
        have hstep := P.step_valid ⟨k, by omega⟩
        rcases hstep with htick |
          ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, τ, rest, -, -, -, hpres, hbody1, -, hbody2⟩
        · have hb_eq : (P.cfg ⟨k + 1, hk⟩).body = (P.cfg ⟨k, by omega⟩).body := by
            have := congrArg Configuration.body htick; simpa using this
          simpa only [hb_eq] using And.intro hStart_k (And.intro hVar_k hCls_k)
        · have hsucc : (⟨k, by omega⟩ : Fin L).succ = ⟨k + 1, hk⟩ := rfl
          rw [hsucc] at hbody2
          simp only [inst, encodeSATParallel, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map] at hr_mem
          rcases hr_mem with ⟨i0, hi0, hr⟩ | ⟨⟨c, j0⟩, hcj, ⟨v, b⟩, hlit, rfl⟩
          · -- Variable assignment rule `pVar i0 → pVal i0 b0`:
            have hr_cases : ∃ b0 : Bool, r =
                { consumed := [pVar i0], preserved := [], created := [(pVal i0 b0, 1)],
                  guard := [TimeConstraint.ge 0 1] } := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨false, rfl⟩
              · exact ⟨true, rfl⟩
            rcases hr_cases with ⟨b0, rfl⟩
            have hVle : pVar i0 ≤ inst.numPreds := by
              dsimp only [inst, encodeSATParallel, pVar]; omega
            have hB_le : pVal i0 b0 ≤ inst.numPreds := by
              dsimp only [inst, encodeSATParallel]
              cases b0 <;> simp only [pVal, Bool.false_eq_true, ↓reduceIte] <;> omega
            have hb1 : (P.cfg ⟨k, by omega⟩).body =
                {⟨groundFactMk inst.numPreds ⟨pVar i0, Nat.lt_succ_of_le hVle⟩, τ 1⟩} + rest := by
              simpa [hVle] using hbody1
            have hb2 : (P.cfg ⟨k + 1, hk⟩).body = rest +
                {⟨groundFactMk inst.numPreds ⟨pVal i0 b0, Nat.lt_succ_of_le hB_le⟩,
                  (P.cfg ⟨k, by omega⟩).globalTime + 1⟩} := by
              simpa [hB_le] using hbody2
            refine ⟨?_, ?_, ?_⟩
            · rw [hb1, Multiset.mem_add] at hStart_k
              rcases hStart_k with h1 | h2
              · rw [Multiset.mem_singleton] at h1
                exact False.elim (pVar_ne_pStart i0 (pred_eq_of_mk_eq h1).1.symm)
              · rw [hb2]; exact Multiset.mem_add.mpr (Or.inl h2)
            · intro i hi
              have hprev := hVar_k i hi
              rw [hb1, countPred_add, countPred_add, countPred_add, countPred_singleton,
                countPred_singleton, countPred_singleton] at hprev
              rw [hb2, countPred_add, countPred_add, countPred_add, countPred_singleton,
                countPred_singleton, countPred_singleton]
              simp only [groundFactMk_pred] at hprev ⊢
              by_cases hieq : i0 = i
              · subst hieq
                have hneFT : pVal i0 false ≠ pVal i0 true := fun h => by
                  have := (pVal_inj h).2; cases this
                cases b0
                · simp [pVar_ne_pVal, (pVar_ne_pVal i0 i0 false).symm, hneFT] at hprev ⊢; omega
                · simp [pVar_ne_pVal, (pVar_ne_pVal i0 i0 true).symm, hneFT.symm] at hprev ⊢; omega
              · have hneV : pVar i0 ≠ pVar i := fun h => hieq (pVar_inj h)
                have hneF : pVal i0 b0 ≠ pVal i false := fun h => hieq (pVal_inj h).1
                have hneT : pVal i0 b0 ≠ pVal i true := fun h => hieq (pVal_inj h).1
                simp only [hneV, hneF, hneT, pVar_ne_pVal, (pVar_ne_pVal i i0 b0).symm,
                  ↓reduceIte] at hprev ⊢
                omega
            · intro j hj hzero
              have hzero1 : countPred (P.cfg ⟨k, by omega⟩).body (pUnsat nV j) = 0 := by
                rw [hb1, countPred_add, countPred_singleton]
                rw [hb2, countPred_add, countPred_singleton] at hzero
                have hne : pVar i0 ≠ pUnsat nV j := by
                  dsimp only [pVar, pUnsat, nV, V] at hi0 ⊢; omega
                simp only [groundFactMk_pred, hne, ↓reduceIte]
                omega
              obtain ⟨lit, hlit_m, hpos⟩ := hCls_k j hj hzero1
              refine ⟨lit, hlit_m, ?_⟩
              rw [hb1, countPred_add, countPred_singleton] at hpos
              rw [hb2, countPred_add, countPred_singleton]
              have hne : pVar i0 ≠ pVal (V.idxOf lit.1) lit.2 := pVar_ne_pVal _ _ _
              simp only [groundFactMk_pred, hne, ↓reduceIte] at hpos
              omega
          · -- Clause satisfaction rule `pUnsat j0 + pVal (V.idxOf v) b → pSat j0 + pVal`:
            have hj0 : j0 < nC := by
              rcases List.mem_iff_getElem.mp hcj with ⟨k', hk', heq⟩
              rw [List.length_zipIdx] at hk'
              have h2 := congrArg Prod.snd heq; simp only [List.getElem_zipIdx,
                Nat.zero_add] at h2; omega
            have hc_eq : c = φ[j0]'hj0 := by
              rcases List.mem_iff_getElem.mp hcj with ⟨k', hk', heq⟩
              rw [List.length_zipIdx] at hk'
              have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
              simp only [List.getElem_zipIdx, Nat.zero_add] at h1 h2
              subst h2; exact h1.symm
            subst hc_eq
            have hv_mem : v ∈ V := by
              simp only [V, CNF.vars, List.mem_map, List.mem_flatten]
              exact ⟨(v, b), ⟨φ[j0]'hj0, List.getElem_mem hj0, hlit⟩, rfl⟩
            have hidx_lt : V.idxOf v < nV := List.idxOf_lt_length_of_mem hv_mem
            have hUle : pUnsat nV j0 ≤ inst.numPreds := by
              dsimp only [inst, encodeSATParallel, pUnsat, nV, nC, V] at hj0 ⊢; omega
            have hBle : pVal (V.idxOf v) b ≤ inst.numPreds := by
              dsimp only [inst, encodeSATParallel, nV, V] at hidx_lt ⊢
              cases b <;> simp only [pVal, Bool.false_eq_true, ↓reduceIte] <;> omega
            have hSle : pSat nV j0 ≤ inst.numPreds := by
              dsimp only [inst, encodeSATParallel, pSat, nV, nC, V] at hj0 ⊢; omega
            have hUle' : pUnsat φ.vars.length j0 ≤ inst.numPreds := hUle
            have hBle' : pVal (φ.vars.idxOf v) b ≤ inst.numPreds := hBle
            have hSle' : pSat φ.vars.length j0 ≤ inst.numPreds := hSle
            have hb1 : (P.cfg ⟨k, by omega⟩).body =
                {⟨groundFactMk inst.numPreds ⟨pUnsat nV j0, Nat.lt_succ_of_le hUle⟩, τ 1⟩} +
                  rest := by
              simpa [hUle'] using hbody1
            have hpr : ⟨groundFactMk inst.numPreds ⟨pVal (V.idxOf v) b, Nat.lt_succ_of_le hBle⟩,
                τ 2⟩ ∈ rest := by
              simpa [hBle'] using hpres
            have hb2 : (P.cfg ⟨k + 1, hk⟩).body = rest +
                {⟨groundFactMk inst.numPreds ⟨pSat nV j0, Nat.lt_succ_of_le hSle⟩,
                  (P.cfg ⟨k, by omega⟩).globalTime + 1⟩} := by
              simpa [hSle'] using hbody2
            refine ⟨?_, ?_, ?_⟩
            · rw [hb1, Multiset.mem_add] at hStart_k
              rcases hStart_k with h1 | h2
              · rw [Multiset.mem_singleton] at h1
                have hv := (pred_eq_of_mk_eq h1).1; simp only [pStart, pUnsat] at hv; omega
              · rw [hb2]; exact Multiset.mem_add.mpr (Or.inl h2)
            · intro i hi
              have hprev := hVar_k i hi
              have hcount_eq : ∀ p < 2 + 3 * nV,
                  countPred (P.cfg ⟨k + 1, hk⟩).body p =
                    countPred (P.cfg ⟨k, by omega⟩).body p := by
                intro p hp
                rw [hb1, hb2, countPred_add, countPred_add, countPred_singleton,
                  countPred_singleton]
                have hneU : pUnsat nV j0 ≠ p := by simp only [pUnsat]; omega
                have hneS : pSat nV j0 ≠ p := by simp only [pSat]; omega
                simp only [groundFactMk_pred, hneU, hneS, ↓reduceIte]; omega
              rw [hcount_eq (pVar i) (by simp only [pVar]; omega),
                hcount_eq (pVal i false) (by simp [pVal]; omega),
                hcount_eq (pVal i true) (by simp [pVal]; omega)]
              exact hprev
            · intro j hj hzero
              by_cases hjeq : j = j0
              · subst hjeq
                refine ⟨(v, b), hlit, (countPred_pos_iff_exists _ _).mpr
                  ⟨⟨groundFactMk inst.numPreds ⟨pVal (V.idxOf v) b, Nat.lt_succ_of_le hBle⟩, τ 2⟩,
                    hb2 ▸ Multiset.mem_add.mpr (Or.inl hpr), by simp⟩⟩
              · have hzero1 : countPred (P.cfg ⟨k, by omega⟩).body (pUnsat nV j) = 0 := by
                  rw [hb1, countPred_add, countPred_singleton]
                  rw [hb2, countPred_add, countPred_singleton] at hzero
                  have hneU : pUnsat nV j0 ≠ pUnsat nV j := by simp only [pUnsat]; omega
                  simp only [groundFactMk_pred, hneU, ↓reduceIte]; omega
                obtain ⟨lit, hlit_m, hpos⟩ := hCls_k j hj hzero1
                refine ⟨lit, hlit_m, ?_⟩
                rw [hb1, countPred_add, countPred_singleton] at hpos
                rw [hb2, countPred_add, countPred_singleton]
                have hneU : pUnsat nV j0 ≠ pVal (V.idxOf lit.1) lit.2 := by
                  have hlt := List.idxOf_lt_length_of_mem (show lit.1 ∈ V by
                    simp only [V, CNF.vars, List.mem_map, List.mem_flatten]
                    exact ⟨lit, ⟨φ[j]'hj, List.getElem_mem hj, hlit_m⟩, rfl⟩)
                  dsimp only [nV]
                  cases lit.2 <;> simp only [pUnsat, pVal, Bool.false_eq_true, ↓reduceIte] <;> omega
                simp only [groundFactMk_pred, hneU, ↓reduceIte] at hpos
                omega
    obtain ⟨hStart_L, hVar_L, hCls_L⟩ := hinv (Fin.last L)
    have hT_L : (P.cfg (Fin.last L)).globalTime = 2 := by
      have h := P.last_globalTime_eq
      have hinit : inst.toInitConfig.globalTime = 0 := rfl
      omega
    -- By compliance at `Fin.last L` (where `globalTime = 2`), no `pUnsat nV j` can remain!
    have hno_unsat : ∀ (j : ℕ) (hj : j < nC),
        countPred (P.cfg (Fin.last L)).body (pUnsat nV j) = 0 := by
      intro j hj
      by_contra hne
      have hpos : 0 < countPred (P.cfg (Fin.last L)).body (pUnsat nV j) := Nat.pos_of_ne_zero hne
      have hUle : pUnsat nV j ≤ inst.numPreds := by
        dsimp only [inst, encodeSATParallel, pUnsat, nV, nC, V] at hj ⊢; omega
      obtain ⟨tU, hmemU⟩ := mem_of_countPred_pos_wt (P.cfg (Fin.last L)) hUle hpos
      let pat : GroundCritPattern :=
        { useTime := true, preds := [pStart, pUnsat nV j],
          guard := [{ lhs := 0, rhs := 1, op := .geAdd, offset := 2 }] }
      have hpat_mem : pat ∈ inst.crit := by
        simp only [inst, encodeSATParallel, List.mem_map, List.mem_range]
        exact ⟨j, hj, rfl⟩
      have hpat_val := hcrit_val pat hpat_mem
      apply hcomp (Fin.last L)
      refine ⟨pat.toCritPattern inst.numPreds inst.Dmax hpat_val, ⟨pat, hpat_mem, hpat_val, rfl⟩,
        fun _ => groundDummyTerm, fun k => if k = 0 then 2 else if k = 1 then 0 else tU,
        fun _ => groundDummyTerm_wellTyped _, ?_, ?_⟩
      · intro c hc; simp only [GroundCritPattern.toCritPattern_guard, pat, List.mem_singleton] at hc
        subst hc; simp
      · have hStart_le : pStart ≤ inst.numPreds := by
          dsimp only [inst, encodeSATParallel, pStart]; omega
        have hne_SU : (⟨groundFactMk inst.numPreds ⟨pStart, Nat.lt_succ_of_le hStart_le⟩, 0⟩ :
            TimestampedFact (GroundFact (GroundSig inst.numPreds))) ≠
            ⟨groundFactMk inst.numPreds ⟨pUnsat nV j, Nat.lt_succ_of_le hUle⟩, tU⟩ := by
          intro h; have hv := (pred_eq_of_mk_eq h).1; simp only [pStart, pUnsat] at hv; omega
        have hbody_le : Multiset.ofList
            [⟨groundFactMk inst.numPreds ⟨pStart, Nat.lt_succ_of_le hStart_le⟩, 0⟩,
             ⟨groundFactMk inst.numPreds ⟨pUnsat nV j, Nat.lt_succ_of_le hUle⟩, tU⟩] ≤
            (P.cfg (Fin.last L)).body := by
          obtain ⟨r1, hr1⟩ := Multiset.exists_cons_of_mem hStart_L
          have hmem2 : ⟨groundFactMk inst.numPreds ⟨pUnsat nV j, Nat.lt_succ_of_le hUle⟩,
            tU⟩ ∈ r1 := by
            rw [hr1, Multiset.mem_cons] at hmemU
            rcases hmemU with heq | hm
            · exact False.elim (hne_SU heq.symm)
            · exact hm
          obtain ⟨r2, hr2⟩ := Multiset.exists_cons_of_mem hmem2
          rw [hr1, hr2]
          change (_ ::ₘ _ ::ₘ 0) ≤ _ ::ₘ _ ::ₘ r2
          rw [Multiset.cons_le_cons_iff, Multiset.cons_le_cons_iff]
          exact Multiset.zero_le _
        have htoM : Multiset.ofList
            [⟨GroundFact.time (GroundSig inst.numPreds), 2⟩,
             ⟨groundFactMk inst.numPreds ⟨pStart, Nat.lt_succ_of_le hStart_le⟩, 0⟩,
             ⟨groundFactMk inst.numPreds ⟨pUnsat nV j, Nat.lt_succ_of_le hUle⟩, tU⟩] ≤
            (P.cfg (Fin.last L)).toMultiset := by
          rw [Configuration.toMultiset_eq_singleton_add, hT_L]
          change ((⟨GroundFact.time (GroundSig inst.numPreds), 2⟩ :
            TimestampedFact (GroundFact (GroundSig inst.numPreds))) ::ₘ Multiset.ofList _) ≤ _
          rw [← Multiset.singleton_add]
          exact add_le_add le_rfl hbody_le
        simpa [pat, groundFact_time_eq_mk, hStart_le, hUle] using htoM
    -- Define satisfying assignment `σ v := decide (0 < countPred body (pVal (V.idxOf v) true))`.
    let σ : ℕ → Bool :=
      fun v => decide (0 < countPred (P.cfg (Fin.last L)).body (pVal (V.idxOf v) true))
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨lit, hlit, hpos⟩ := hCls_L j hj (hno_unsat j hj)
    rw [Clause.eval_eq_true_iff]
    refine ⟨lit, hlit, ?_⟩
    have hv_mem : lit.1 ∈ V := by
      simp only [V, CNF.vars, List.mem_map, List.mem_flatten]
      exact ⟨lit, ⟨φ[j]'hj, List.getElem_mem hj, hlit⟩, rfl⟩
    have hidx_lt : V.idxOf lit.1 < nV := List.idxOf_lt_length_of_mem hv_mem
    have hsum := hVar_L (V.idxOf lit.1) hidx_lt
    cases hb : lit.2
    · rw [hb] at hpos
      have hT0 : countPred (P.cfg (Fin.last L)).body (pVal (V.idxOf lit.1) true) = 0 := by omega
      simp [σ, hT0]
    · rw [hb] at hpos
      simp [σ, hpos]

/-- **Theorem 3 (Section 5.2, hardness)**: `2`-time-bounded realizability is `NP`-hard. -/
theorem BoundedPTSRealizability_two_npHard :
    NPHard encGroundPTSInstance (BoundedPTSRealizability 2) :=
  CookLevin.SAT_npHard.trans
    ⟨encodeSATParallel, computableInPolyTime_encodeSATParallel, encodeSATParallel_mem_iff⟩

/-- **Theorem 3 (Section 5.2, completeness)**: `2`-time-bounded realizability is `NP`-complete. -/
theorem BoundedPTSRealizability_two_npComplete :
    NPComplete encGroundPTSInstance (BoundedPTSRealizability 2) :=
  ⟨BoundedPTSRealizability_mem_NP 2, BoundedPTSRealizability_two_npHard⟩

/-- **Theorem 3 (`thm:np-feasible`, uniform unary `n`, hardness)**: uniform `n`-time-bounded
realizability is `NP`-hard. -/
theorem UniformBoundedPTSRealizability_npHard :
    NPHard (encPair encGroundPTSInstance encUnary) UniformBoundedPTSRealizability :=
  BoundedPTSRealizability_two_npHard.trans
    ⟨fun inst => (inst, 2), id'.prod (const 2), fun _ => Iff.rfl⟩

/-- **Theorem 3 (`thm:np-feasible`, uniform unary `n`, completeness)**: uniform `n`-time-bounded
realizability is `NP`-complete. -/
theorem UniformBoundedPTSRealizability_npComplete :
    NPComplete (encPair encGroundPTSInstance encUnary) UniformBoundedPTSRealizability :=
  ⟨UniformBoundedPTSRealizability_mem_NP, UniformBoundedPTSRealizability_npHard⟩

end Papers.arxiv_1606_07886
