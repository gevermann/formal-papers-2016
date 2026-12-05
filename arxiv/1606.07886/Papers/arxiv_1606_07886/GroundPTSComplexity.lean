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

public import Papers.arxiv_1606_07886.GroundPTSEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Unconditional PSPACE, NP, and Δ₂ᵖ Upper Bounds for Ground Progressive Timed Systems

This module discharges all four complexity upper bounds of Kanovich et al. (`arXiv:1606.07886`,
Section 5) unconditionally under standard Lean axioms (with zero oracle assumptions):

* **Theorem 1 (`th:PSPACE-feasibility`, `PTSRealizability_mem_PSPACE`)**: realizability of ground
  progressive timed systems lies in `PSPACE`.
* **Theorem 2 (`th:PSPACE-survivability`, `PTSSurvivability_mem_PSPACE`)**: survivability of ground
  progressive timed systems lies in `PSPACE`.
* **Theorem 3 (`thm:np-feasible`, `BoundedPTSRealizability_mem_NP` &
  `UniformBoundedPTSRealizability_mem_NP`)**: `n`-time-bounded realizability lies in `NP` (both
  for every fixed `n : ℕ` and uniformly with `n` in unary).
* **Theorem 4 (`BoundedPTSSurvivability_mem_Delta2P` &
  `UniformBoundedPTSSurvivability_mem_Delta2P`)**: `n`-time-bounded survivability lies in
  `Δ₂ᵖ = P^{NP}` (both for every fixed `n : ℕ` and uniformly with `n` in unary).

## Main results

* `Papers.arxiv_1606_07886.PTSRealizability_mem_PSPACE`: Theorem 1 (`PSPACE`).
* `Papers.arxiv_1606_07886.PTSSurvivability_mem_PSPACE`: Theorem 2 (`PSPACE`).
* `Papers.arxiv_1606_07886.BoundedPTSRealizability_mem_NP`,
  `Papers.arxiv_1606_07886.UniformBoundedPTSRealizability_mem_NP`: Theorem 3 (`NP`).
* `Papers.arxiv_1606_07886.BoundedPTSSurvivability_mem_Delta2P`,
  `Papers.arxiv_1606_07886.UniformBoundedPTSSurvivability_mem_Delta2P`: Theorem 4 (`Δ₂ᵖ`).
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Shared Bridges Between `ValidDeltaConfig` and `RawDeltaConfig` -/

private theorem rawValid_of_deltaLazyStep {inst : GroundPTSInstance}
    {W₁ W₂ : DeltaConfig (GroundSig inst.numPreds) inst.Dmax}
    (hlen₁ : W₁.facts.length = inst.initFacts.length + 1)
    (hstep : DeltaLazyStep inst.toTimedMSR inst.Dmax W₁ W₂) :
    rawValid inst (toRawDelta W₂) = true := by
  rcases hstep with ⟨_, S₁, S₂, hfb₁, rfl, rfl, hlazy, -⟩
  have hcard₁ : S₁.card = inst.initFacts.length + 1 := by
    simpa [sortedFacts_length] using hlen₁
  have hcard₂ : S₂.card = inst.initFacts.length + 1 := by
    rw [balanced_step_card inst.toTimedMSR_isProgressive.1 hlazy.toStep, hcard₁]
  have hfb₂ : S₂.FutureBounded inst.Dmax :=
    hlazy.toStep.futureBounded inst.toTimedMSR_offsetsBounded hfb₁
  exact rawValid_toRawDelta S₂ hfb₂ hcard₂

private theorem ofRawDelta_validDelta {inst : GroundPTSInstance} (hval : inst.isValid = true)
    {W : RawDeltaConfig} (hW : rawValid inst W = true) :
    (ofRawDelta inst W hW).facts.length = inst.toInitConfig.card ∧
    ∀ F ∈ (ofRawDelta inst W hW).facts,
      GroundFact.WellTyped (GroundSig inst.numPreds) F ∧ F.size ≤ 1 := by
  have hprops := realizeRawDelta_props inst W hW
  rw [← hprops.2.2.1, inst.toInitConfig_card hval, ← hprops.2.1]
  exact toDeltaConfig_valid (groundConfig_factSizeBounded_one (realizeRawDelta inst W hW))

private def initG (inst : GroundPTSInstance) : RawDeltaConfig :=
  if inst.isValid then rawInit inst else ([], [])

private def validG (inst : GroundPTSInstance) (W : RawDeltaConfig) : Bool :=
  if inst.isValid then rawValid inst W else decide (W = ([], []))

private def badG (inst : GroundPTSInstance) (W : RawDeltaConfig) : Bool :=
  if inst.isValid then rawCritical inst W else true

private def badEndG (inst : GroundPTSInstance) (W : RawDeltaConfig) : Bool :=
  if inst.isValid then rawCritical inst W else false

private def stepWithG (inst : GroundPTSInstance) (b : Bool)
    (W₁ W₂ : RawDeltaConfig) : Bool :=
  if inst.isValid then rawLazyStepWith inst b W₁ W₂ else false

private def stepG (inst : GroundPTSInstance) (W₁ W₂ : RawDeltaConfig) : Bool :=
  if inst.isValid then rawLazyStep inst W₁ W₂ else false

private theorem poly_initG :
    ComputableInPolyTime initG encGroundPTSInstance encRawDelta := by
  unfold initG
  exact computableInPolyTime_inst_isValid.ite computableInPolyTime_rawInit (const ([], []))

private theorem poly_validG :
    ComputableInPolyTime (fun p : GroundPTSInstance × RawDeltaConfig => validG p.1 p.2)
      (encPair encGroundPTSInstance encRawDelta) encBool := by
  unfold validG
  exact (computableInPolyTime_inst_isValid.comp (fst _ _)).ite
    computableInPolyTime_rawValid (decide_eq' (snd _ _) (const ([], [])))

private theorem poly_badG :
    ComputableInPolyTime (fun p : GroundPTSInstance × RawDeltaConfig => badG p.1 p.2)
      (encPair encGroundPTSInstance encRawDelta) encBool := by
  unfold badG
  exact (computableInPolyTime_inst_isValid.comp (fst _ _)).ite
    computableInPolyTime_rawCritical (const true)

private theorem poly_badEndG :
    ComputableInPolyTime (fun p : GroundPTSInstance × RawDeltaConfig => badEndG p.1 p.2)
      (encPair encGroundPTSInstance encRawDelta) encBool := by
  unfold badEndG
  exact (computableInPolyTime_inst_isValid.comp (fst _ _)).ite
    computableInPolyTime_rawCritical (const false)

private theorem poly_stepWithG :
    ComputableInPolyTime
      (fun p : GroundPTSInstance × Bool × RawDeltaConfig × RawDeltaConfig =>
        stepWithG p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encGroundPTSInstance
        (encPair encBool (encPair encRawDelta encRawDelta))) encBool := by
  unfold stepWithG
  exact (computableInPolyTime_inst_isValid.comp (fst _ _)).ite
    computableInPolyTime_rawLazyStepWith (const false)

private theorem poly_stepG :
    ComputableInPolyTime
      (fun p : GroundPTSInstance × RawDeltaConfig × RawDeltaConfig => stepG p.1 p.2.1 p.2.2)
      (encPair encGroundPTSInstance (encPair encRawDelta encRawDelta)) encBool := by
  unfold stepG
  exact (computableInPolyTime_inst_isValid.comp (fst _ _)).ite
    computableInPolyTime_rawLazyStep (const false)

private theorem validG_initG (inst : GroundPTSInstance) : validG inst (initG inst) = true := by
  unfold validG initG
  cases hval : inst.isValid
  · simp
  · simp only [↓reduceIte]
    rw [rawInit_eq_toRawDelta hval]
    exact rawValid_toRawDelta inst.toInitConfig (inst.toInitConfig_futureBounded hval)
      (inst.toInitConfig_card hval)

private theorem validG_len (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : validG inst W = true) : (encRawDelta W).length ≤ rawBound inst := by
  unfold validG at hW
  cases hval : inst.isValid
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hW
    rw [hW]
    exact length_encRawDelta_nil_le_rawBound inst
  · simp only [hval, ↓reduceIte] at hW
    exact length_encRawDelta_le_rawBound hW

private theorem initG_len (inst : GroundPTSInstance) :
    (encRawDelta (initG inst)).length ≤ rawBound inst :=
  validG_len inst (initG inst) (validG_initG inst)

private theorem ofRawDelta_toRawDelta_of_wt {inst : GroundPTSInstance}
    {D : DeltaConfig (GroundSig inst.numPreds) inst.Dmax}
    (hwt : ∀ F ∈ D.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F)
    (hD : rawValid inst (toRawDelta D) = true) :
    ofRawDelta inst (toRawDelta D) hD = D := by
  apply DeltaConfig.ext
  · simp only [ofRawDelta_facts, toRawDelta_fst, List.map_map]
    conv_rhs => rw [← List.map_id D.facts]
    refine List.map_congr_left fun F hF => ?_
    have hle : F.pred.val ≤ inst.numPreds := Nat.le_of_lt_succ F.pred.isLt
    have hargs : F.args = [] := groundFact_args_eq_nil_of_wellTyped (hwt F hF)
    apply GroundFact.ext
    · apply Fin.ext; simp [hle]
    · simp [hargs]
  · simp only [ofRawDelta_diffs, toRawDelta_snd, List.map_map]
    conv_rhs => rw [← List.map_id D.diffs]
    refine List.map_congr_left fun d _ => ?_
    cases d with
    | infty => rfl
    | finite v =>
      have hv : v.val ≤ inst.Dmax := Nat.le_of_lt_succ v.isLt
      simp [hv]

private theorem ofRawDelta_eq_of_rawEq {inst : GroundPTSInstance}
    {W₁ : RawDeltaConfig} (hW₁ : rawValid inst W₁ = true)
    {D : DeltaConfig (GroundSig inst.numPreds) inst.Dmax}
    (hwt : ∀ F ∈ D.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F)
    (heq : toRawDelta D = W₁) :
    ofRawDelta inst W₁ hW₁ = D := by
  have hD : rawValid inst (toRawDelta D) = true := heq.symm ▸ hW₁
  have h1 : ofRawDelta inst W₁ hW₁ = ofRawDelta inst (toRawDelta D) hD := by
    congr 1; exact heq.symm
  rw [h1, ofRawDelta_toRawDelta_of_wt hwt hD]

/-! ### Unconditional Theorems 1–4 (Section 5 of arXiv:1606.07886) -/

/-- **Theorem 1 (`th:PSPACE-feasibility`, `main.tex:704-706`, unconditional)**:
realizability of ground progressive timed systems lies in `PSPACE` under standard Lean axioms. -/
theorem PTSRealizability_mem_PSPACE :
    PTSRealizability ∈ PSPACE encGroundPTSInstance := by
  have hps := graph_lasso_mem_PSPACE decRawDelta computableInPolyTime_rawBound
    computableInPolyTime_rawDepth poly_initG poly_validG poly_badG poly_stepG
    validG_initG initG_len
  convert hps using 1
  ext inst
  rw [mem_PTSRealizability_iff, Set.mem_ofPred_eq]
  cases hval : inst.isValid with
  | false =>
    simp only [Bool.false_eq_true, false_and, false_iff, not_and]
    intro hbad0
    simp [badG, hval] at hbad0
  | true =>
    simp only [true_and]
    have hfb0 := inst.toInitConfig_futureBounded hval
    have hcard0 := inst.toInitConfig_card hval
    have hiff := realizable_iff_delta_lasso inst.toTimedMSR_isProgressive
      inst.toTimedMSR_offsetsBounded inst.toCriticalSpec_offsetsBounded
      hfb0 (groundConfig_factSizeBounded_one inst.toInitConfig)
      (fun _ S' _ _ => groundConfig_factSizeBounded_one S')
    dsimp only at hiff
    rw [hiff]
    let W₀ := toDeltaConfig inst.Dmax inst.toInitConfig
    have hW₀_wt : ∀ F ∈ W₀.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F :=
      fun F hF => ((toDeltaConfig_valid (groundConfig_factSizeBounded_one inst.toInitConfig)).2
        F hF).1
    have hinit_eq : initG inst = toRawDelta W₀ := by
      simp [initG, hval, rawInit_eq_toRawDelta hval, W₀]
    have hW₀_raw : rawValid inst (toRawDelta W₀) = true :=
      rawValid_toRawDelta inst.toInitConfig hfb0 hcard0
    have hbad0 : ¬ DeltaCritical inst.toCriticalSpec inst.Dmax W₀ ↔
        badG inst (initG inst) = false := by
      rw [hinit_eq, badG, ite_eq_left hval]
      have hc := rawCritical_iff hval hW₀_raw
      rw [ofRawDelta_toRawDelta_of_wt hW₀_wt hW₀_raw] at hc
      rw [← hc]
      cases rawCritical inst (toRawDelta W₀) <;> simp
    refine and_congr hbad0 ?_
    let V := ValidDeltaConfig (GroundSig inst.numPreds) inst.toInitConfig.card 1 inst.Dmax
    let compV (a b : V) : Prop :=
      ¬ DeltaCritical inst.toCriticalSpec inst.Dmax a.val ∧
      ¬ DeltaCritical inst.toCriticalSpec inst.Dmax b.val ∧
      DeltaLazyStep inst.toTimedMSR inst.Dmax a.val b.val
    let compR (a b : RawDeltaConfig) : Prop :=
      validG inst a = true ∧ validG inst b = true ∧ (encRawDelta a).length ≤ rawBound inst ∧
      (encRawDelta b).length ≤ rawBound inst ∧ badG inst a = false ∧ badG inst b = false ∧
      stepG inst a b = true
    have hstep_toRaw : ∀ {a b : V}, rawValid inst (toRawDelta a.val) = true → compV a b →
        compR (toRawDelta a.val) (toRawDelta b.val) ∧ rawValid inst (toRawDelta b.val) = true := by
      intro a b ha hcab
      have hb : rawValid inst (toRawDelta b.val) = true :=
        rawValid_of_deltaLazyStep (hcard0 ▸ a.property.1) hcab.2.2
      have hawt : ∀ F ∈ a.val.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F :=
        fun F hF => (a.property.2 F hF).1
      have hbwt : ∀ F ∈ b.val.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F :=
        fun F hF => (b.property.2 F hF).1
      have hba : rawCritical inst (toRawDelta a.val) = false := by
        cases h : rawCritical inst (toRawDelta a.val)
        · rfl
        · exfalso
          have := (rawCritical_iff hval ha).mp h
          rw [ofRawDelta_toRawDelta_of_wt hawt ha] at this
          exact hcab.1 this
      have hbb : rawCritical inst (toRawDelta b.val) = false := by
        cases h : rawCritical inst (toRawDelta b.val)
        · rfl
        · exfalso
          have := (rawCritical_iff hval hb).mp h
          rw [ofRawDelta_toRawDelta_of_wt hbwt hb] at this
          exact hcab.2.1 this
      have hst : rawLazyStep inst (toRawDelta a.val) (toRawDelta b.val) = true := by
        rw [rawLazyStep_iff hval ha hb, ofRawDelta_toRawDelta_of_wt hawt ha,
          ofRawDelta_toRawDelta_of_wt hbwt hb]
        exact hcab.2.2
      exact ⟨⟨by simp [validG, hval, ha], by simp [validG, hval, hb],
        length_encRawDelta_le_rawBound ha, length_encRawDelta_le_rawBound hb,
        by simp [badG, hval, hba], by simp [badG, hval, hbb], by simp [stepG, hval, hst]⟩, hb⟩
    have hstep_ofRaw : ∀ {a b : RawDeltaConfig} (ha : rawValid inst a = true)
        (hb : rawValid inst b = true),
        compR a b → compV ⟨ofRawDelta inst a ha, ofRawDelta_validDelta hval ha⟩
          ⟨ofRawDelta inst b hb, ofRawDelta_validDelta hval hb⟩ := by
      intro a b ha hb hcab
      simp only [compR, validG, badG, stepG, hval, ↓reduceIte] at hcab
      refine ⟨?_, ?_, (rawLazyStep_iff hval ha hb).mp hcab.2.2.2.2.2.2⟩
      · rw [← rawCritical_iff hval ha, hcab.2.2.2.2.1]; decide
      · rw [← rawCritical_iff hval hb, hcab.2.2.2.2.2.1]; decide
    have hreach_toRaw : ∀ {a b : V} (ha : rawValid inst (toRawDelta a.val) = true),
        (∃ L ≤ numDeltaConfigs (GroundSig inst.numPreds) inst.toInitConfig.card 1 inst.Dmax,
          ∃ s : Fin (L + 1) → V, s 0 = a ∧ s (Fin.last L) = b ∧
            ∀ i : Fin L, compV (s i.castSucc) (s i.succ)) →
        Relation.RelatesWithinSteps compR (toRawDelta a.val) (toRawDelta b.val)
          (2 ^ rawDepth inst) ∧ rawValid inst (toRawDelta b.val) = true := by
      intro a b ha ⟨L, hL, s, hs0, hsl, hs⟩
      have hL' : L ≤ 2 ^ rawDepth inst := by
        rw [hcard0] at hL
        exact hL.trans (numDeltaConfigs_le_two_pow_rawDepth inst)
      suffices ∀ (k : ℕ) (hk : k ≤ L),
          Relation.RelatesInSteps compR (toRawDelta a.val)
            (toRawDelta (s ⟨k, Nat.lt_succ_of_le hk⟩).val) k ∧
          rawValid inst (toRawDelta (s ⟨k, Nat.lt_succ_of_le hk⟩).val) = true by
        have hfin := this L le_rfl
        have hlast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
        rw [hlast, hsl] at hfin
        exact ⟨⟨L, hL', hfin.1⟩, hfin.2⟩
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
        rw [h0, hs0]
        exact ⟨.refl _, ha⟩
      | succ k ih =>
        intro hk
        obtain ⟨hrk, hvk⟩ := ih (by omega)
        have hst := hstep_toRaw hvk (hs ⟨k, by omega⟩)
        exact ⟨.tail _ _ _ k hrk hst.1, hst.2⟩
    have hreach_ofRaw : ∀ {a b : RawDeltaConfig} (ha : rawValid inst a = true)
        (hb : rawValid inst b = true),
        Relation.RelatesWithinSteps compR a b (2 ^ rawDepth inst) →
        ∃ L ≤ numDeltaConfigs (GroundSig inst.numPreds) inst.toInitConfig.card 1 inst.Dmax,
          ∃ s : Fin (L + 1) → V,
            s 0 = ⟨ofRawDelta inst a ha, ofRawDelta_validDelta hval ha⟩ ∧
            s (Fin.last L) = ⟨ofRawDelta inst b hb, ofRawDelta_validDelta hval hb⟩ ∧
            ∀ i : Fin L, compV (s i.castSucc) (s i.succ) := by
      intro a b ha hb hrel
      have hrt : Relation.ReflTransGen compV
          ⟨ofRawDelta inst a ha, ofRawDelta_validDelta hval ha⟩
          ⟨ofRawDelta inst b hb, ofRawDelta_validDelta hval hb⟩ := by
        have hrtR := hrel.reflTransGen
        suffices ∀ {x y : RawDeltaConfig}, Relation.ReflTransGen compR x y →
            ∀ (hx : rawValid inst x = true) (hy : rawValid inst y = true),
              Relation.ReflTransGen compV
                ⟨ofRawDelta inst x hx, ofRawDelta_validDelta hval hx⟩
                ⟨ofRawDelta inst y hy, ofRawDelta_validDelta hval hy⟩ from this hrtR ha hb
        intro x y hrtR
        induction hrtR with
        | refl => intro hx hy; exact .refl
        | @tail y z hyz hst ih =>
          intro hx hz
          have hy : rawValid inst y = true := by simpa [compR, validG, hval] using hst.1
          exact (ih hx hy).tail (hstep_ofRaw hy hz hst)
      obtain ⟨L, seq, hL, hs0, hsl, hs⟩ := reachable_within_card hrt
      exact ⟨L, hL, seq, hs0, hsl, hs⟩
    constructor
    · rintro ⟨u, v, hr1, huv, hr2⟩
      obtain ⟨hr1', hu_raw⟩ := hreach_toRaw hW₀_raw hr1
      obtain ⟨huv', hv_raw⟩ := hstep_toRaw hu_raw huv
      obtain ⟨hr2', -⟩ := hreach_toRaw hv_raw hr2
      refine ⟨toRawDelta u.val, toRawDelta v.val,
        by simp [validG, hval, hu_raw], by simp [validG, hval, hv_raw],
        length_encRawDelta_le_rawBound hu_raw, length_encRawDelta_le_rawBound hv_raw,
        huv'.2.2.2.2.1, huv'.2.2.2.2.2.1, huv'.2.2.2.2.2.2, ?_, hr2'⟩
      simpa [hinit_eq] using hr1'
    · rintro ⟨u, v, hu_v, hv_v, -, -, hbu, hbv, huv, hr1, hr2⟩
      have hu_raw : rawValid inst u = true := by simpa [validG, hval] using hu_v
      have hv_raw : rawValid inst v = true := by simpa [validG, hval] using hv_v
      rw [hinit_eq] at hr1
      have h1 := hreach_ofRaw hW₀_raw hu_raw hr1
      have h2 := hreach_ofRaw hv_raw hu_raw hr2
      have h0eq : (⟨ofRawDelta inst (toRawDelta W₀) hW₀_raw,
            ofRawDelta_validDelta hval hW₀_raw⟩ : V) =
          ⟨W₀, toDeltaConfig_valid (groundConfig_factSizeBounded_one inst.toInitConfig)⟩ :=
        Subtype.ext (ofRawDelta_toRawDelta_of_wt hW₀_wt hW₀_raw)
      rw [h0eq] at h1
      exact ⟨⟨ofRawDelta inst u hu_raw, ofRawDelta_validDelta hval hu_raw⟩,
        ⟨ofRawDelta inst v hv_raw, ofRawDelta_validDelta hval hv_raw⟩,
        h1, hstep_ofRaw hu_raw hv_raw
          ⟨hu_v, hv_v, length_encRawDelta_le_rawBound hu_raw, length_encRawDelta_le_rawBound hv_raw,
            hbu, hbv, huv⟩, h2⟩

/-- **Theorem 2 (`th:PSPACE-survivability`, `main.tex:724-725`, unconditional)**:
survivability of ground progressive timed systems lies in `PSPACE` under standard Lean axioms. -/
theorem PTSSurvivability_mem_PSPACE :
    PTSSurvivability ∈ PSPACE encGroundPTSInstance := by
  have hps := graph_noBadReachable_mem_PSPACE decRawDelta computableInPolyTime_rawBound
    computableInPolyTime_rawDepth poly_initG poly_validG poly_badG poly_stepG
    validG_initG initG_len
  convert hps using 1
  ext inst
  rw [mem_PTSSurvivability_iff, Set.mem_ofPred_eq]
  cases hval : inst.isValid with
  | false =>
    simp only [Bool.false_eq_true, false_and, false_iff, not_not]
    exact ⟨initG inst, validG_initG inst, initG_len inst, by simp [badG, hval],
      ⟨0, Nat.zero_le _, .refl _⟩⟩
  | true =>
    simp only [true_and]
    have hfb0 := inst.toInitConfig_futureBounded hval
    have hcard0 := inst.toInitConfig_card hval
    have hiff := survivable_iff_no_delta_critical_within_bound inst.toTimedMSR_isProgressive
      inst.toTimedMSR_offsetsBounded inst.toCriticalSpec_offsetsBounded
      hfb0 (groundConfig_factSizeBounded_one inst.toInitConfig)
      (fun _ S' _ _ => groundConfig_factSizeBounded_one S')
    dsimp only at hiff
    rw [hiff]
    let W₀ := toDeltaConfig inst.Dmax inst.toInitConfig
    have hW₀_wt : ∀ F ∈ W₀.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F :=
      fun F hF => ((toDeltaConfig_valid (groundConfig_factSizeBounded_one inst.toInitConfig)).2
        F hF).1
    have hinit_eq : initG inst = toRawDelta W₀ := by
      simp [initG, hval, rawInit_eq_toRawDelta hval, W₀]
    have hW₀_raw : rawValid inst (toRawDelta W₀) = true :=
      rawValid_toRawDelta inst.toInitConfig hfb0 hcard0
    let V := ValidDeltaConfig (GroundSig inst.numPreds) inst.toInitConfig.card 1 inst.Dmax
    let edgeV (a b : V) : Prop := DeltaLazyStep inst.toTimedMSR inst.Dmax a.val b.val
    let edgeR (a b : RawDeltaConfig) : Prop :=
      validG inst a = true ∧ validG inst b = true ∧ (encRawDelta a).length ≤ rawBound inst ∧
      (encRawDelta b).length ≤ rawBound inst ∧ stepG inst a b = true
    have hstep_toRaw : ∀ {a b : V}, rawValid inst (toRawDelta a.val) = true → edgeV a b →
        edgeR (toRawDelta a.val) (toRawDelta b.val) ∧ rawValid inst (toRawDelta b.val) = true := by
      intro a b ha hst
      have hb : rawValid inst (toRawDelta b.val) = true :=
        rawValid_of_deltaLazyStep (hcard0 ▸ a.property.1) hst
      have hawt : ∀ F ∈ a.val.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F :=
        fun F hF => (a.property.2 F hF).1
      have hbwt : ∀ F ∈ b.val.facts, GroundFact.WellTyped (GroundSig inst.numPreds) F :=
        fun F hF => (b.property.2 F hF).1
      have hraw : rawLazyStep inst (toRawDelta a.val) (toRawDelta b.val) = true := by
        rw [rawLazyStep_iff hval ha hb, ofRawDelta_toRawDelta_of_wt hawt ha,
          ofRawDelta_toRawDelta_of_wt hbwt hb]
        exact hst
      exact ⟨⟨by simp [validG, hval, ha], by simp [validG, hval, hb],
        length_encRawDelta_le_rawBound ha, length_encRawDelta_le_rawBound hb,
        by simp [stepG, hval, hraw]⟩, hb⟩
    apply not_congr
    constructor
    · rintro ⟨L, seq, hL, h0, hcrit, hsteps⟩
      have hL' : L ≤ 2 ^ rawDepth inst := by
        rw [hcard0] at hL
        exact hL.trans (numDeltaConfigs_le_two_pow_rawDepth inst)
      have hwalk : ∀ (k : ℕ) (hk : k ≤ L),
          Relation.RelatesInSteps edgeR (initG inst)
            (toRawDelta (seq ⟨k, Nat.lt_succ_of_le hk⟩).val) k ∧
          rawValid inst (toRawDelta (seq ⟨k, Nat.lt_succ_of_le hk⟩).val) = true := by
        intro k
        induction k with
        | zero =>
          intro _
          have hz : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
          rw [hz, h0, hinit_eq]
          exact ⟨.refl _, hW₀_raw⟩
        | succ k ih =>
          intro hk
          obtain ⟨hrk, hvk⟩ := ih (by omega)
          have hst := hstep_toRaw hvk (hsteps ⟨k, by omega⟩)
          exact ⟨.tail _ _ _ k hrk hst.1, hst.2⟩
      obtain ⟨hrL, hvL⟩ := hwalk L le_rfl
      have hlast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
      rw [hlast] at hrL hvL
      have hbadL : badG inst (toRawDelta (seq (Fin.last L)).val) = true := by
        simp only [badG, hval, ↓reduceIte]
        rw [rawCritical_iff hval hvL,
          ofRawDelta_toRawDelta_of_wt (fun F hF => ((seq (Fin.last L)).property.2 F hF).1) hvL]
        exact hcrit
      exact ⟨_, by simp [validG, hval, hvL], length_encRawDelta_le_rawBound hvL, hbadL,
        ⟨L, hL', hrL⟩⟩
    · rintro ⟨v, hv_v, -, hbv, hrel⟩
      have hv_raw : rawValid inst v = true := by simpa [validG, hval] using hv_v
      have hrt : Relation.ReflTransGen edgeV
          ⟨ofRawDelta inst (toRawDelta W₀) hW₀_raw, ofRawDelta_validDelta hval hW₀_raw⟩
          ⟨ofRawDelta inst v hv_raw, ofRawDelta_validDelta hval hv_raw⟩ := by
        rw [hinit_eq] at hrel
        have hrtR := hrel.reflTransGen
        suffices ∀ {x y : RawDeltaConfig}, Relation.ReflTransGen edgeR x y →
            ∀ (hx : rawValid inst x = true) (hy : rawValid inst y = true),
              Relation.ReflTransGen edgeV
                ⟨ofRawDelta inst x hx, ofRawDelta_validDelta hval hx⟩
                ⟨ofRawDelta inst y hy, ofRawDelta_validDelta hval hy⟩ from this hrtR hW₀_raw hv_raw
        intro x y hrtR
        induction hrtR with
        | refl => intro hx hy; exact .refl
        | @tail y z hyz hst ih =>
          intro hx hz
          have hy : rawValid inst y = true := by simpa [edgeR, validG, hval] using hst.1
          have hst' : rawLazyStep inst y z = true := by simpa [edgeR, stepG, hval] using hst.2.2.2.2
          exact (ih hx hy).tail ((rawLazyStep_iff hval hy hz).mp hst')
      obtain ⟨L, seq, hL, h0, hlast, hsteps⟩ := reachable_within_card hrt
      have h0eq : (⟨ofRawDelta inst (toRawDelta W₀) hW₀_raw,
            ofRawDelta_validDelta hval hW₀_raw⟩ : V) =
          ⟨W₀, toDeltaConfig_valid (groundConfig_factSizeBounded_one inst.toInitConfig)⟩ :=
        Subtype.ext (ofRawDelta_toRawDelta_of_wt hW₀_wt hW₀_raw)
      rw [h0eq] at h0
      have hcrit : DeltaCritical inst.toCriticalSpec inst.Dmax (seq (Fin.last L)).val := by
        rw [hlast]
        exact (rawCritical_iff hval hv_raw).mp (by simpa [badG, hval] using hbv)
      exact ⟨L, seq, hL, h0, hcrit, hsteps⟩

private theorem rawTrace_iff_concrete {inst : GroundPTSInstance} (hval : inst.isValid = true)
    {badFn : GroundPTSInstance → RawDeltaConfig → Bool}
    (hbad_eq : ∀ W, badFn inst W = rawCritical inst W)
    {maxLen targetTicks : ℕ} {exactTicks wantBadEnd : Bool} :
    (∃ (L : ℕ) (P : FiniteTrace inst.toTimedMSR inst.toInitConfig L),
        L ≤ maxLen ∧ P.IsLazy ∧
        (if exactTicks then P.tickCount = targetTicks else P.tickCount ≤ targetTicks) ∧
        (if wantBadEnd then inst.toCriticalSpec.IsCritical (P.cfg (Fin.last L))
         else P.IsCompliant inst.toCriticalSpec)) ↔
      ∃ steps : List (RawDeltaConfig × Bool),
        checkTraceSteps initG validG stepWithG badFn
          (fun _ => maxLen) (fun _ => targetTicks) exactTicks wantBadEnd (inst, steps) = true := by
  have hfb0 := inst.toInitConfig_futureBounded hval
  let W₀ := toDeltaConfig inst.Dmax inst.toInitConfig
  have hinit_eq : initG inst = toRawDelta W₀ := by
    simp [initG, hval, rawInit_eq_toRawDelta hval, W₀]
  constructor
  · rintro ⟨L, P, hL, hPlazy, hticks, hcond⟩
    let steps : List (RawDeltaConfig × Bool) :=
      (List.finRange L).map fun i =>
        (toRawDelta (toDeltaConfig inst.Dmax (P.cfg i.succ)),
         decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime))
    refine ⟨steps, checkTraceSteps_eq_true_iff.mpr ?_⟩
    have hPraw : ∀ i : Fin (L + 1),
        rawValid inst (toRawDelta (toDeltaConfig inst.Dmax (P.cfg i))) = true := fun i =>
      rawValid_toRawDelta (P.cfg i)
        (P.futureBounded inst.toTimedMSR_offsetsBounded hfb0 i)
        (by rw [balanced_finiteTrace_card inst.toTimedMSR_isProgressive.1 P i,
          inst.toInitConfig_card hval])
    have hPwt : ∀ (i : Fin (L + 1)) (F : GroundFact (GroundSig inst.numPreds)),
        F ∈ (toDeltaConfig inst.Dmax (P.cfg i)).facts →
        GroundFact.WellTyped (GroundSig inst.numPreds) F := fun i F hF =>
      ((toDeltaConfig_valid (groundConfig_factSizeBounded_one (P.cfg i))).2 F hF).1
    have hstates_get : ∀ (i : ℕ) (hi : i < L + 1),
        (initG inst :: steps.map Prod.fst)[i]'(by simp [steps]; omega) =
          toRawDelta (toDeltaConfig inst.Dmax (P.cfg ⟨i, hi⟩)) := by
      intro i hi
      cases i with
      | zero => simp [hinit_eq, W₀, P.start_eq]
      | succ i => simp [steps]
    have hcount : steps.countP Prod.snd = P.tickCount := by
      rw [FiniteTrace.tickCount_eq_card_filter, List.countP_eq_length_filter]
      simp only [steps, List.filter_map, List.length_map]; rfl
    refine ⟨by simpa [steps] using hL, by simpa [hcount] using hticks, validG_initG inst, ?_, ?_⟩
    · intro i hi
      have hiL : i < L := by simpa [steps] using hi
      have hprev := hstates_get i (by omega)
      simp only [hprev, steps, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
        Fin.castSucc_mk, Fin.succ_mk]
      have hvi := hPraw ⟨i, by omega⟩
      have hvi1 := hPraw ⟨i + 1, by omega⟩
      refine ⟨by simp [validG, hval, hvi1], ?_⟩
      simp only [stepWithG, hval, ↓reduceIte]
      rw [rawLazyStepWith_iff hval hvi hvi1,
        ofRawDelta_toRawDelta_of_wt (hPwt ⟨i, by omega⟩) hvi,
        ofRawDelta_toRawDelta_of_wt (hPwt ⟨i + 1, by omega⟩) hvi1]
      exact ⟨P.cfg ⟨i, by omega⟩, P.cfg ⟨i + 1, by omega⟩,
        P.futureBounded inst.toTimedMSR_offsetsBounded hfb0 ⟨i, by omega⟩,
        rfl, rfl, hPlazy ⟨i, hiL⟩, decide_eq_true_iff⟩
    · cases wantBadEnd
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
        intro v hv
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
        have hidx' : idx < L + 1 := by simp [steps] at hidx; omega
        rw [hstates_get idx hidx', hbad_eq]
        cases hc : rawCritical inst (toRawDelta (toDeltaConfig inst.Dmax (P.cfg ⟨idx, hidx'⟩)))
        · rfl
        · exfalso
          have hdc := (rawCritical_iff hval (hPraw ⟨idx, hidx'⟩)).mp hc
          rw [ofRawDelta_toRawDelta_of_wt (hPwt ⟨idx, hidx'⟩) (hPraw ⟨idx, hidx'⟩)] at hdc
          exact hcond ⟨idx, hidx'⟩ ((deltaCritical_toDeltaConfig_iff
            inst.toCriticalSpec_offsetsBounded
            (P.futureBounded inst.toTimedMSR_offsetsBounded hfb0 ⟨idx, hidx'⟩)).mp hdc)
      · simp only [↓reduceIte] at hcond ⊢
        have hlast_eq : (initG inst :: steps.map Prod.fst)[steps.length]'(by simp) =
            toRawDelta (toDeltaConfig inst.Dmax (P.cfg (Fin.last L))) := by
          simpa [steps, Fin.last] using hstates_get L (Nat.lt_succ_self L)
        rw [hlast_eq, hbad_eq, rawCritical_iff hval (hPraw (Fin.last L)),
          ofRawDelta_toRawDelta_of_wt (hPwt (Fin.last L)) (hPraw (Fin.last L)),
          deltaCritical_toDeltaConfig_iff inst.toCriticalSpec_offsetsBounded
            (P.futureBounded inst.toTimedMSR_offsetsBounded hfb0 (Fin.last L))]
        exact hcond
  · rintro ⟨steps, hcheck⟩
    have hok := checkTraceSteps_eq_true_iff.mp hcheck
    let L := steps.length
    let states := initG inst :: steps.map Prod.fst
    have hstates_len : states.length = L + 1 := by simp [states, L]
    have hraw_st : ∀ (i : ℕ) (hi : i < L + 1), rawValid inst (states[i]'(by omega)) = true := by
      intro i hi
      cases i with
      | zero => simpa [states, validG, hval] using hok.2.2.1
      | succ i =>
        have hi' : i < steps.length := by omega
        have h := (hok.2.2.2.1 i hi').1
        simpa [states, validG, hval, List.getElem_cons_succ, List.getElem_map] using h
    have hlift : ∀ (n : ℕ) (hn : n ≤ L),
        ∃ P : FiniteTrace inst.toTimedMSR inst.toInitConfig n, P.IsLazy ∧
          (∀ i : Fin (n + 1),
            toRawDelta (toDeltaConfig inst.Dmax (P.cfg i)) = states[i.val]'(by omega)) ∧
          (∀ i : Fin n,
            (steps[i.val]'(by omega)).2 = true ↔
              (P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨⟨fun _ => inst.toInitConfig, rfl, fun i => Fin.elim0 i⟩,
          fun i => Fin.elim0 i, fun i => ?_, fun i => Fin.elim0 i⟩
        rw [Fin.eq_zero i]; simp [states, hinit_eq, W₀]
      | succ n ih =>
        intro hn
        obtain ⟨P, hPlazy, hPeq, hPtick⟩ := ih (by omega)
        have hfb_last := P.futureBounded inst.toTimedMSR_offsetsBounded hfb0 (Fin.last n)
        have hst_n := hok.2.2.2.1 n (by omega)
        have hvn := hraw_st n (by omega)
        have hvnext : rawValid inst (steps[n]'(by omega)).1 = true := by
          simpa [validG, hval] using hst_n.1
        have hstep_raw : rawLazyStepWith inst (steps[n]'(by omega)).2
            (states[n]'(by omega)) (steps[n]'(by omega)).1 = true := by
          simpa [stepWithG, hval] using hst_n.2
        have hstep_d := (rawLazyStepWith_iff hval hvn hvnext).mp hstep_raw
        rw [ofRawDelta_eq_of_rawEq hvn
          (fun F hF => ((toDeltaConfig_valid
            (groundConfig_factSizeBounded_one (P.cfg (Fin.last n)))).2 F hF).1)
          (hPeq (Fin.last n))] at hstep_d
        obtain ⟨S_next, -, hS_next_eq, hstep_next, htick_next⟩ :=
          deltaLazyStepWith_lift inst.toTimedMSR_offsetsBounded hfb_last hstep_d
        let cfgs : Fin (n + 2) → Configuration (GroundSig inst.numPreds) := fun i =>
          if h : i.val ≤ n then P.cfg ⟨i.val, Nat.lt_succ_of_le h⟩ else S_next
        have hcfgs_lazy : ∀ i : Fin (n + 1),
            inst.toTimedMSR.LazyStep (cfgs i.castSucc) (cfgs i.succ) := by
          intro i
          by_cases hi : i.val < n
          · simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_left (by omega : i.val + 1 ≤ n)]
            exact hPlazy ⟨i.val, hi⟩
          · have heq : i.val = n := by omega
            simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ n))]
            have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n :=
              Fin.ext heq
            rw [hidx]; exact hstep_next
        refine ⟨⟨cfgs, by simp [cfgs, P.start_eq], fun i => (hcfgs_lazy i).toStep⟩,
          hcfgs_lazy, fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.val ≤ n
          · simp only [cfgs, dite_eq_left hi]; exact hPeq ⟨i.val, Nat.lt_succ_of_le hi⟩
          · have heq : i.val = n + 1 := by omega
            simp only [cfgs, dite_eq_right hi, hS_next_eq, toRawDelta_ofRawDelta]
            simp only [states, heq, List.getElem_cons_succ, List.getElem_map]
        · by_cases hi : i.val < n
          · simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_left (by omega : i.val + 1 ≤ n)]
            exact hPtick ⟨i.val, hi⟩
          · have heq : i.val = n := by omega
            simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ n))]
            have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n :=
              Fin.ext heq
            rw [hidx]; simpa [heq] using htick_next
    obtain ⟨P, hPlazy, hPeq, hPtick⟩ := hlift L le_rfl
    have hcount : P.tickCount = steps.countP Prod.snd := by
      rw [FiniteTrace.tickCount_eq_card_filter, List.countP_eq_length_filter]
      have h1 : steps = (List.finRange L).map fun i => steps[i.val] := by
        apply List.ext_getElem (by simp [L]); intro k _ _; simp
      conv_rhs => rw [h1, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun i _ => ?_
      change decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime) = (steps[i.val]).2
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hPtick i).symm
    refine ⟨L, P, hok.1, hPlazy, by simpa [hcount] using hok.2.1, ?_⟩
    have hcond := hok.2.2.2.2
    cases wantBadEnd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      intro i hcrit
      have hi_lt : i.val < states.length := by rw [hstates_len]; exact i.isLt
      have hvi : rawValid inst (states[i.val]'hi_lt) = true := hraw_st i.val i.isLt
      have hdc := (deltaCritical_toDeltaConfig_iff inst.toCriticalSpec_offsetsBounded
        (P.futureBounded inst.toTimedMSR_offsetsBounded hfb0 i)).mpr hcrit
      have htrue : rawCritical inst (states[i.val]'hi_lt) = true := by
        rw [rawCritical_iff hval hvi, ofRawDelta_eq_of_rawEq hvi
          (fun F hF => ((toDeltaConfig_valid
            (groundConfig_factSizeBounded_one (P.cfg i))).2 F hF).1) (hPeq i)]
        exact hdc
      have hfalse := hcond _ (List.getElem_mem hi_lt)
      rw [hbad_eq, htrue] at hfalse
      simp at hfalse
    · simp only [↓reduceIte] at hcond ⊢
      have hL_lt : L < states.length := by rw [hstates_len]; omega
      have hvL : rawValid inst (states[L]'hL_lt) = true := hraw_st L (Nat.lt_succ_self L)
      have htrue : rawCritical inst (states[L]'hL_lt) = true := by
        simpa [states, L, hbad_eq] using hcond
      have hdc := (rawCritical_iff hval hvL).mp htrue
      rw [ofRawDelta_eq_of_rawEq hvL
        (fun F hF => ((toDeltaConfig_valid
          (groundConfig_factSizeBounded_one (P.cfg (Fin.last L)))).2 F hF).1)
        (hPeq (Fin.last L))] at hdc
      exact (deltaCritical_toDeltaConfig_iff inst.toCriticalSpec_offsetsBounded
        (P.futureBounded inst.toTimedMSR_offsetsBounded hfb0 (Fin.last L))).mp hdc

private theorem pts_boundedTrace_mem_NP {ι : Type} {encIn : ι ↪ List Bool}
    (instOf : ι → GroundPTSInstance) (nOf : ι → ℕ)
    (hinstOf : ComputableInPolyTime instOf encIn encGroundPTSInstance)
    (hnOf : ComputableInPolyTime nOf encIn encUnary)
    (exactTicks wantBadEnd : Bool) :
    {x : ι | ∃ steps : List (RawDeltaConfig × Bool),
      checkTraceSteps (fun y => initG (instOf y)) (fun y W => validG (instOf y) W)
        (fun y b W₁ W₂ => stepWithG (instOf y) b W₁ W₂)
        (fun y W => (if wantBadEnd then badEndG else badG) (instOf y) W)
        (fun y => (nOf y + 1) * ((instOf y).initFacts.length + 1))
        nOf exactTicks wantBadEnd (x, steps) = true} ∈ NP encIn := by
  have hlenInit : ComputableInPolyTime (fun inst : GroundPTSInstance => inst.initFacts.length)
      encGroundPTSInstance encUnary :=
    (length_list (encPair encNat encNat)).comp computableInPolyTime_inst_initFacts
  have hmaxLen : ComputableInPolyTime
      (fun y : ι => (nOf y + 1) * ((instOf y).initFacts.length + 1)) encIn encUnary :=
    unary_mul' (unary_add' hnOf (const 1)) (unary_add' (hlenInit.comp hinstOf) (const 1))
  have hbad : ComputableInPolyTime
      (fun p : ι × RawDeltaConfig => (if wantBadEnd then badEndG else badG) (instOf p.1) p.2)
      (encPair encIn encRawDelta) encBool := by
    cases wantBadEnd
    · exact poly_badG.comp ((hinstOf.comp (fst _ _)).prod (snd _ _))
    · exact poly_badEndG.comp ((hinstOf.comp (fst _ _)).prod (snd _ _))
  exact graph_boundedTrace_mem_NP decRawDelta exactTicks wantBadEnd
    (computableInPolyTime_rawBound.comp hinstOf) hmaxLen hnOf (poly_initG.comp hinstOf)
    (poly_validG.comp ((hinstOf.comp (fst _ _)).prod (snd _ _))) hbad
    (poly_stepWithG.comp ((hinstOf.comp (fst _ _)).prod (snd _ _)))
    (fun y W hW => validG_len (instOf y) W hW)

private theorem boundedRealizable_iff_rawTrace (inst : GroundPTSInstance) (n : ℕ) :
    (inst.isValid = true ∧
      TimeBoundedRealizable n inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig) ↔
      ∃ steps : List (RawDeltaConfig × Bool),
        checkTraceSteps initG validG stepWithG badG
          (fun i => (n + 1) * (i.initFacts.length + 1)) (fun _ => n) true false
          (inst, steps) = true := by
  cases hval : inst.isValid with
  | false =>
    simp only [Bool.false_eq_true, false_and, false_iff, not_exists]
    intro steps hcheck
    have hok := checkTraceSteps_eq_true_iff.mp hcheck
    have h0 := hok.2.2.2.2 (initG inst) (List.mem_cons_self ..)
    simp [badG, hval] at h0
  | true =>
    simp only [true_and]
    have hch : ∀ steps,
        checkTraceSteps initG validG stepWithG badG
          (fun i => (n + 1) * (i.initFacts.length + 1)) (fun _ => n) true false (inst, steps) =
        checkTraceSteps initG validG stepWithG badG
          (fun _ => (n + 1) * (inst.initFacts.length + 1)) (fun _ => n) true false
          (inst, steps) := fun _ => rfl
    simp_rw [hch]
    rw [← rawTrace_iff_concrete hval (badFn := badG) (fun W => by simp [badG, hval])
      (exactTicks := true) (wantBadEnd := false), timeBoundedRealizable_iff]
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨L, P, hPlazy, hcomp, hticks⟩
      have hsharp := progressive_finiteTrace_length_le_sharp inst.toTimedMSR_isProgressive P
      rw [inst.toInitConfig_card hval, hticks] at hsharp
      have hmul : (n + 1) * (inst.initFacts.length + 1 - 1) + n ≤
          (n + 1) * (inst.initFacts.length + 1) := by
        rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega
      exact ⟨L, P, hsharp.trans hmul, hPlazy, hticks, hcomp⟩
    · rintro ⟨L, P, -, hPlazy, hticks, hcomp⟩
      exact ⟨L, P, hPlazy, hcomp, hticks⟩

private theorem boundedBadReachable_iff_rawTrace (inst : GroundPTSInstance) (n : ℕ) :
    (inst.isValid = true ∧
      ∃ (L : ℕ) (P : FiniteTrace inst.toTimedMSR inst.toInitConfig L),
        P.IsLazy ∧ P.tickCount ≤ n ∧ inst.toCriticalSpec.IsCritical (P.cfg (Fin.last L))) ↔
      ∃ steps : List (RawDeltaConfig × Bool),
        checkTraceSteps initG validG stepWithG badEndG
          (fun i => (n + 1) * (i.initFacts.length + 1)) (fun _ => n) false true
          (inst, steps) = true := by
  cases hval : inst.isValid with
  | false =>
    simp only [Bool.false_eq_true, false_and, false_iff, not_exists]
    intro steps hcheck
    have hok := checkTraceSteps_eq_true_iff.mp hcheck
    have hlast := hok.2.2.2.2
    simp [badEndG, hval] at hlast
  | true =>
    simp only [true_and]
    have hch : ∀ steps,
        checkTraceSteps initG validG stepWithG badEndG
          (fun i => (n + 1) * (i.initFacts.length + 1)) (fun _ => n) false true (inst, steps) =
        checkTraceSteps initG validG stepWithG badEndG
          (fun _ => (n + 1) * (inst.initFacts.length + 1)) (fun _ => n) false true
          (inst, steps) := fun _ => rfl
    simp_rw [hch]
    rw [← rawTrace_iff_concrete hval (badFn := badEndG) (fun W => by simp [badEndG, hval])
      (exactTicks := false) (wantBadEnd := true)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨L, P, hPlazy, hticks, hcrit⟩
      have hsharp := progressive_finiteTrace_length_le_sharp inst.toTimedMSR_isProgressive P
      rw [inst.toInitConfig_card hval] at hsharp
      have hle : (P.tickCount + 1) * (inst.initFacts.length + 1 - 1) + P.tickCount ≤
          (n + 1) * (inst.initFacts.length + 1) := by
        rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
        have hm := Nat.mul_le_mul_right inst.initFacts.length (by omega : P.tickCount + 1 ≤ n + 1)
        omega
      exact ⟨L, P, hsharp.trans hle, hPlazy, hticks, hcrit⟩
    · rintro ⟨L, P, -, hPlazy, hticks, hcrit⟩
      exact ⟨L, P, hPlazy, hticks, hcrit⟩

/-- **Theorem 3 (`thm:np-feasible`, `main.tex:780-782`, uniform unary `n`, unconditional)**:
uniform `n`-time-bounded realizability of ground progressive timed systems lies in `NP`. -/
theorem UniformBoundedPTSRealizability_mem_NP :
    UniformBoundedPTSRealizability ∈ NP (encPair encGroundPTSInstance encUnary) := by
  have hnp := pts_boundedTrace_mem_NP
    (encIn := encPair encGroundPTSInstance encUnary) Prod.fst Prod.snd
    (fst encGroundPTSInstance encUnary) (snd encGroundPTSInstance encUnary) true false
  convert hnp using 1
  ext ⟨inst, n⟩
  rw [mem_UniformBoundedPTSRealizability_iff, Set.mem_ofPred_eq]
  exact boundedRealizable_iff_rawTrace inst n

/-- **Theorem 3 (`thm:np-feasible`, `main.tex:780-782`, fixed `n`, unconditional)**:
for every fixed `n : ℕ`, `n`-time-bounded realizability of ground progressive timed systems lies
in `NP`. -/
theorem BoundedPTSRealizability_mem_NP (n : ℕ) :
    BoundedPTSRealizability n ∈ NP encGroundPTSInstance := by
  have hnp := pts_boundedTrace_mem_NP (encIn := encGroundPTSInstance) id (fun _ => n)
    id' (const n) true false
  convert hnp using 1
  ext inst
  rw [mem_BoundedPTSRealizability_iff, Set.mem_ofPred_eq]
  exact boundedRealizable_iff_rawTrace inst n

/-- **Theorem 4 (Section 5.2, `main.tex:828-830`, uniform unary `n`, unconditional)**:
uniform `n`-time-bounded survivability of ground progressive timed systems lies in `Δ₂ᵖ`. -/
theorem UniformBoundedPTSSurvivability_mem_Delta2P :
    UniformBoundedPTSSurvivability ∈ Delta2P (encPair encGroundPTSInstance encUnary) := by
  let encP := encPair encGroundPTSInstance encUnary
  let A := UniformBoundedPTSRealizability
  let Bbad : Set (GroundPTSInstance × ℕ) :=
    {p | p.1.isValid = true ∧
      ∃ (L : ℕ) (P : FiniteTrace p.1.toTimedMSR p.1.toInitConfig L),
        P.IsLazy ∧ P.tickCount ≤ p.2 ∧ p.1.toCriticalSpec.IsCritical (P.cfg (Fin.last L))}
  have hA : A ∈ NP encP := UniformBoundedPTSRealizability_mem_NP
  have hBbad : Bbad ∈ NP encP := by
    have hnp := pts_boundedTrace_mem_NP (encIn := encP) Prod.fst Prod.snd
      (fst encGroundPTSInstance encUnary) (snd encGroundPTSInstance encUnary) false true
    convert hnp using 1
    ext ⟨inst, n⟩
    simp only [Bbad, Set.mem_ofPred_eq]
    exact boundedBadReachable_iff_rawTrace inst n
  have hB : Bbadᶜ ∈ coNP encP := by
    change Bbadᶜᶜ ∈ NP encP
    simpa only [compl_compl] using hBbad
  have hmem := inter_NP_coNP_mem_Delta2P hA hB
  convert hmem using 1
  ext ⟨inst, n⟩
  simp only [A, Bbad, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    mem_UniformBoundedPTSSurvivability_iff, mem_UniformBoundedPTSRealizability_iff]
  cases hval : inst.isValid with
  | false => simp
  | true =>
    simp only [true_and]
    exact progressive_timeBoundedSurvivable_iff inst.toTimedMSR_isProgressive n
      inst.toCriticalSpec inst.toInitConfig

/-- **Theorem 4 (Section 5.2, `main.tex:828-830`, fixed `n`, unconditional)**:
for every fixed `n : ℕ`, `n`-time-bounded survivability of ground progressive timed systems lies
in `Δ₂ᵖ`. -/
theorem BoundedPTSSurvivability_mem_Delta2P (n : ℕ) :
    BoundedPTSSurvivability n ∈ Delta2P encGroundPTSInstance := by
  let A := BoundedPTSRealizability n
  let Bbad : Set GroundPTSInstance :=
    {inst | inst.isValid = true ∧
      ∃ (L : ℕ) (P : FiniteTrace inst.toTimedMSR inst.toInitConfig L),
        P.IsLazy ∧ P.tickCount ≤ n ∧ inst.toCriticalSpec.IsCritical (P.cfg (Fin.last L))}
  have hA : A ∈ NP encGroundPTSInstance := BoundedPTSRealizability_mem_NP n
  have hBbad : Bbad ∈ NP encGroundPTSInstance := by
    have hnp := pts_boundedTrace_mem_NP (encIn := encGroundPTSInstance) id (fun _ => n)
      id' (const n) false true
    convert hnp using 1
    ext inst
    simp only [Bbad, Set.mem_ofPred_eq]
    exact boundedBadReachable_iff_rawTrace inst n
  have hB : Bbadᶜ ∈ coNP encGroundPTSInstance := by
    change Bbadᶜᶜ ∈ NP encGroundPTSInstance
    simpa only [compl_compl] using hBbad
  have hmem := inter_NP_coNP_mem_Delta2P hA hB
  convert hmem using 1
  ext inst
  simp only [A, Bbad, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    mem_BoundedPTSSurvivability_iff, mem_BoundedPTSRealizability_iff]
  cases hval : inst.isValid with
  | false => simp
  | true =>
    simp only [true_and]
    exact progressive_timeBoundedSurvivable_iff inst.toTimedMSR_isProgressive n
      inst.toCriticalSpec inst.toInitConfig

end Papers.arxiv_1606_07886
