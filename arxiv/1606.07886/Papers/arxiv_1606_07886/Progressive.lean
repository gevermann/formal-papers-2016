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

public import Papers.arxiv_1606_07886.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Balanced and Progressive Timed Multiset Rewriting Properties

This module proves the structural properties of balanced and progressive timed multiset rewriting
systems (PTS) from Section 2 and Section 5.2 of Kanovich et al. (`arXiv:1606.07886`), together with
the trace-extension and reachability characterizations of survivability used in Section 5.

## Main results

* `Papers.arxiv_1606_07886.balanced_finiteTrace_card`,
  `Papers.arxiv_1606_07886.balanced_infTrace_card`: Proposition 1 (Section 2, `main.tex:270-272`):
  every configuration along any finite or infinite trace of a balanced timed MSR preserves the
  initial fact count `m = S₀.card`.
* `Papers.arxiv_1606_07886.progressive_between_ticks_inst_lt`,
  `Papers.arxiv_1606_07886.progressive_between_ticks_le`: sharp form of Proposition 2
  (`prop:bounded-length`, `main.tex:288-300`): between two consecutive Tick transitions
  `Sᵢ ⟶_Tick Sᵢ₊₁ ⟶ ⋯ ⟶ Sⱼ ⟶_Tick Sⱼ₊₁`, the number of instantaneous transitions is
  `j - (i + 1) ≤ m - 1 < m`, so `j - i ≤ m`.
* `Papers.arxiv_1606_07886.prop_bounded_length_strict_counterexample`: public counterexample
  showing that the literal strict index inequality `j - i < m` printed in `prop:bounded-length`
  fails on a non-degenerate progressive timed MSR under lazy time sampling (`m = 2`, `i = 0`,
  `j = 2`, `j - i = 2 = m`).
* `Papers.arxiv_1606_07886.progressive_infTrace_timeTendsToInfty`: Proposition 3
  (`prop:progressing`, `main.tex:303-308`): in all infinite traces of a PTS, global time tends to
  infinity.
* `Papers.arxiv_1606_07886.progressive_finiteTrace_length_le`: Lemma 3 (`lem:polysize`,
  `main.tex:740-743`): any PTS trace with `n` Tick transitions has length at most `(n + 2) * m + n`.
* `Papers.arxiv_1606_07886.progressive_survivable_iff_no_critical_reachable`,
  `Papers.arxiv_1606_07886.progressive_timeBoundedSurvivable_iff`: exact reachability
  characterizations of unbounded and `n`-time-bounded survivability for PTS.
-/

public section

namespace Papers.arxiv_1606_07886

variable {sig : TypedSignature}

/-! ### Proposition 1: Balanced Systems Preserve Fact Count -/

/-- A single step of a balanced timed MSR preserves the number of facts in a configuration. -/
theorem balanced_step_card {A : TimedMSR sig} (hbal : A.IsBalanced)
    {S S' : Configuration sig} (hstep : A.Step S S') :
    S'.card = S.card := by
  rcases hstep with rfl | ⟨r, hr, σ, τ, rest, -, -, -, -, hbody, -, hbody'⟩
  · rfl
  · have hlen := hbal r hr
    simp only [Configuration.card_eq_body_card_succ, hbody, hbody', Multiset.card_add,
      Multiset.coe_card, InstantaneousRule.length_instPre, InstantaneousRule.length_instCreated]
    omega

/-- **Proposition 1 (Section 2, finite traces)**: in any finite trace of a balanced timed MSR
starting from `S₀`, every configuration has the same number of facts `S₀.card`. -/
theorem balanced_finiteTrace_card {A : TimedMSR sig} (hbal : A.IsBalanced)
    {S₀ : Configuration sig} {L : ℕ} (P : FiniteTrace A S₀ L) (i : Fin (L + 1)) :
    (P.cfg i).card = S₀.card := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => simp [P.start_eq]
  | succ n ih =>
    have hstep := P.step_valid ⟨n, by omega⟩
    exact (balanced_step_card hbal hstep).trans (ih (by omega))

/-- **Proposition 1 (Section 2, infinite traces)**: in any infinite trace of a balanced timed MSR
starting from `S₀`, every configuration has the same number of facts `S₀.card`. -/
theorem balanced_infTrace_card {A : TimedMSR sig} (hbal : A.IsBalanced)
    {S₀ : Configuration sig} (P : InfTrace A S₀) (i : ℕ) :
    (P.cfg i).card = S₀.card := by
  induction i with
  | zero => simp [P.start_eq]
  | succ n ih =>
    exact (balanced_step_card hbal (P.step_valid n)).trans ih

/-! ### Progress Measure for Progressive Timed Systems -/

/-- Every instantaneous transition of a progressive timed MSR strictly increases `futureCount`,
the number of non-`Time` facts with timestamp strictly greater than global time. -/
theorem progressive_instStep_futureCount_lt {A : TimedMSR sig} (hprog : A.IsProgressive)
    {r : InstantaneousRule sig} (hr : r ∈ A.rules) {S S' : Configuration sig}
    (hap : r.AppliesTo S S') :
    S.futureCount < S'.futureCount := by
  obtain ⟨σ, τ, rest, -, hT, hguard, -, hbody, hT', hbody'⟩ := hap
  obtain ⟨⟨q, hq, hqpos⟩, hcons⟩ := hprog.2 r hr
  have hcons_zero :
      (Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed)).filter
        (fun tf => S.globalTime < tf.time) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro tf htf
    obtain ⟨htf_mem, htf_lt⟩ := Multiset.mem_filter.mp htf
    rw [Multiset.mem_coe] at htf_mem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp htf_mem
    have hge : (TimeConstraint.ge r.timeVar f.2).eval τ := hguard _ (hcons f hf)
    rw [TimeConstraint.eval_ge, hT] at hge
    dsimp only at htf_lt
    omega
  have hcre_pos :
      0 < ((Multiset.ofList (InstantaneousRule.instCreated σ S.globalTime r.created)).filter
        (fun tf => S.globalTime < tf.time)).card := by
    rw [Multiset.card_pos_iff_exists_mem]
    refine ⟨⟨q.1.subst σ, S.globalTime + q.2⟩, Multiset.mem_filter.mpr ⟨?_, by dsimp; omega⟩⟩
    rw [Multiset.mem_coe]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  simp only [Configuration.futureCount_eq_card_filter, hbody, hbody', hT', Multiset.filter_add,
    hcons_zero, zero_add, Multiset.card_add]
  omega

/-- Any contiguous run of `d` instantaneous transitions in a PTS increases `futureCount` by at
least `d`, and hence has length at most `S.body.card = S.card - 1`. -/
theorem progressive_inst_run_futureCount_add_le {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} {L : ℕ} (P : FiniteTrace A S₀ L) {a d : ℕ} (had : a + d ≤ L)
    (hinst : ∀ t (ht : t < d), (P.cfg ⟨a + t + 1, by omega⟩).globalTime =
      (P.cfg ⟨a + t, by omega⟩).globalTime) :
    (P.cfg ⟨a, by omega⟩).futureCount + d ≤ (P.cfg ⟨a + d, by omega⟩).futureCount := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (fun t ht => hinst t (by omega))
    have hstep := P.step_valid ⟨a + d, by omega⟩
    have heq : (P.cfg (⟨a + d, by omega⟩ : Fin L).succ).globalTime =
        (P.cfg (⟨a + d, by omega⟩ : Fin L).castSucc).globalTime := by
      simpa only [Fin.castSucc_mk, Fin.succ_mk] using hinst d (Nat.lt_succ_self d)
    obtain ⟨r, hr, hap⟩ := hstep.inst_iff_globalTime_eq.mpr heq
    have hlt := progressive_instStep_futureCount_lt hprog hr hap
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hlt
    have heq_idx : (⟨a + (d + 1), by omega⟩ : Fin (L + 1)) = ⟨a + d + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq_idx]
    omega

/-- Any contiguous run of `d` instantaneous transitions in a PTS starting from `S₀` satisfies
`d < S₀.card` (equivalently `d ≤ S₀.card - 1`). -/
theorem progressive_inst_run_lt_card {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} {L : ℕ} (P : FiniteTrace A S₀ L) {a d : ℕ} (had : a + d ≤ L)
    (hinst : ∀ t (ht : t < d), (P.cfg ⟨a + t + 1, by omega⟩).globalTime =
      (P.cfg ⟨a + t, by omega⟩).globalTime) :
    d < S₀.card := by
  have h1 := progressive_inst_run_futureCount_add_le hprog P had hinst
  have h2 := (P.cfg ⟨a + d, by omega⟩).futureCount_lt_card
  have h3 := balanced_finiteTrace_card hprog.1 P ⟨a + d, by omega⟩
  omega

/-! ### Proposition 2 (`prop:bounded-length`): Sharp Bound and Counterexample -/

/-- **Proposition 2 (`prop:bounded-length`, sharp instantaneous-step count)**: in any finite trace
of a PTS starting from `S₀` with `m = S₀.card` facts, if `Sᵢ ⟶_Tick Sᵢ₊₁ ⟶ ⋯ ⟶ Sⱼ ⟶_Tick Sⱼ₊₁`
has Tick at indices `i` and `j` (`i < j`) and only instantaneous rules strictly between `i + 1`
and `j`, then the number of instantaneous transitions between the two Ticks satisfies
`j - (i + 1) < m` (equivalently `j - (i + 1) ≤ m - 1`). -/
theorem progressive_between_ticks_inst_lt {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} {L : ℕ} (P : FiniteTrace A S₀ L) {i j : ℕ}
    (hij : i < j) (hj : j < L)
    (hinst : ∀ t, i + 1 ≤ t → ∀ (ht₂ : t < j),
      (P.cfg ⟨t + 1, by omega⟩).globalTime = (P.cfg ⟨t, by omega⟩).globalTime) :
    j - (i + 1) < S₀.card := by
  refine progressive_inst_run_lt_card hprog P (a := i + 1) (d := j - (i + 1)) (by omega) ?_
  intro t ht
  exact hinst (i + 1 + t) (by omega) (by omega)

/-- **Proposition 2 (`prop:bounded-length`, sharp index difference)**: under the hypotheses of
`progressive_between_ticks_inst_lt`, the index difference satisfies `j - i ≤ S₀.card`. -/
theorem progressive_between_ticks_le {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} {L : ℕ} (P : FiniteTrace A S₀ L) {i j : ℕ}
    (hij : i < j) (hj : j < L)
    (hinst : ∀ t, i + 1 ≤ t → ∀ (ht₂ : t < j),
      (P.cfg ⟨t + 1, by omega⟩).globalTime = (P.cfg ⟨t, by omega⟩).globalTime) :
    j - i ≤ S₀.card := by
  have h := progressive_between_ticks_inst_lt hprog P hij hj hinst
  omega

/-- Infinite-trace version of Proposition 2 (`prop:bounded-length`): between two consecutive Tick
transitions at `i` and `j` (`i < j`), there are strictly fewer than `S₀.card` instantaneous
transitions, and `j - i ≤ S₀.card`. -/
theorem progressive_infTrace_between_ticks_le {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} (P : InfTrace A S₀) {i j : ℕ} (hij : i < j)
    (hinst : ∀ t, i + 1 ≤ t → t < j → (P.cfg (t + 1)).globalTime = (P.cfg t).globalTime) :
    j - (i + 1) < S₀.card ∧ j - i ≤ S₀.card := by
  have hlt := progressive_between_ticks_inst_lt hprog (P.prefixTrace (j + 1)) hij
    (Nat.lt_succ_self j) (fun t ht1 ht2 => hinst t ht1 ht2)
  exact ⟨hlt, by omega⟩

/-- **Counterexample to the literal strict inequality `j - i < m` in Proposition 2
(`prop:bounded-length`, `main.tex:288-300`)**: there exists a non-degenerate progressive timed MSR
with initial configuration `S₀ = {Time@0, F@1}` (`m = 2` facts) and a lazy-time-sampling trace
`S₀ ⟶_Tick S₁ ⟶_r S₂ ⟶_Tick S₃` with Tick transitions at `i = 0` and `j = 2` and a single
instantaneous transition at `1`, so `j - i = 2 = m`, refuting `j - i < m`. (The number of
instantaneous transitions between the two Ticks is `j - (i + 1) = 1 < 2 = m`, matching
`progressive_between_ticks_inst_lt`.) -/
theorem prop_bounded_length_strict_counterexample :
    ∃ (sig : TypedSignature) (A : TimedMSR sig) (S₀ : Configuration sig)
      (P : FiniteTrace A S₀ 3),
      A.IsProgressive ∧ P.IsLazy ∧ S₀.card = 2 ∧
      P.cfg 1 = (P.cfg 0).tick ∧
      (∃ r ∈ A.rules, r.AppliesTo (P.cfg 1) (P.cfg 2)) ∧
      P.cfg 3 = (P.cfg 2).tick ∧
      ¬ (2 - 0 < S₀.card) := by
  let sig : TypedSignature := {
    SortSym := Unit
    PredSym := Bool
    FunSym := Unit
    predArgSorts := fun _ => []
    funArgSorts := fun _ => []
    funRetSort := fun _ => ()
    timePred := false
    timePred_args := rfl
  }
  let c0 : GroundTerm sig.FunSym := .app () []
  have hc0 : GroundTerm.WellTyped sig c0 () := ⟨rfl, trivial⟩
  let fF : GroundFact sig := ⟨true, []⟩
  let r : InstantaneousRule sig := {
    varSort := fun _ => ()
    timeVar := 0
    preserved := []
    consumed := [(⟨true, []⟩, 1)]
    created := [(⟨true, []⟩, 1)]
    guard := [TimeConstraint.ge 0 1]
    preserved_valid := by simp
    consumed_valid := by simp [sig, Term.WellTypedList]
    created_valid := by simp [sig, Term.WellTypedList]
    guard_vars_bound := by simp
  }
  let A : TimedMSR sig := ⟨{r}⟩
  have hprog : A.IsProgressive := by
    refine ⟨fun r' hr' => ?_, fun r' hr' => ?_⟩
    · rw [Set.mem_singleton_iff] at hr'; subst hr'; rfl
    · rw [Set.mem_singleton_iff] at hr'; subst hr'
      exact ⟨⟨(⟨true, []⟩, 1), by simp [r], le_rfl⟩, by simp [r]⟩
  let mkCfg (t tF : ℕ) : Configuration sig := {
    globalTime := t
    body := {⟨fF, tF⟩}
    body_nonTime := by simp [fF, sig]
    body_wellTyped := by simp [fF, GroundTerm.WellTypedList, sig]
  }
  have hno : ∀ t tF, t < tF → ¬ A.SomeInstEnabled (mkCfg t tF) := by
    rintro t tF hlt ⟨r', hr', S', σ, τ, rest, -, hT, hguard, -, hbody, -, -⟩
    rw [Set.mem_singleton_iff] at hr'; subst hr'
    have hge : τ 1 ≤ τ 0 := by
      simpa only [TimeConstraint.eval_ge] using hguard (TimeConstraint.ge 0 1) (by simp [r])
    have hmem : (⟨fF, τ 1⟩ : TimestampedFact (GroundFact sig)) ∈ (mkCfg t tF).body := by
      rw [hbody]
      simp [r, Term.substList, fF]
    simp only [mkCfg, Multiset.mem_singleton] at hmem
    have ht1 : τ 1 = tF := congrArg TimestampedFact.time hmem
    have ht0 : τ 0 = t := hT
    omega
  have hstep1 : r.AppliesTo (mkCfg 1 1) (mkCfg 1 2) := by
    refine ⟨fun _ => c0, fun _ => 1, 0, fun _ => hc0, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · simp [r]
    · simp [r]
    · simp [mkCfg, r, Term.substList, fF]
    · simp [mkCfg, r, Term.substList, fF]
  let cfgs : Fin 4 → Configuration sig
    | ⟨0, _⟩ => mkCfg 0 1
    | ⟨1, _⟩ => mkCfg 1 1
    | ⟨2, _⟩ => mkCfg 1 2
    | ⟨3, _⟩ => mkCfg 2 2
  have hlazy : ∀ i : Fin 3, A.LazyStep (cfgs i.castSucc) (cfgs i.succ) := by
    intro ⟨k, hk⟩
    match k with
    | 0 => exact Or.inr ⟨hno 0 1 (by omega), rfl⟩
    | 1 => exact Or.inl ⟨r, rfl, hstep1⟩
    | 2 => exact Or.inr ⟨hno 1 2 (by omega), rfl⟩
  let P : FiniteTrace A (mkCfg 0 1) 3 := {
    cfg := cfgs
    start_eq := rfl
    step_valid := fun i => (hlazy i).toStep
  }
  refine ⟨sig, A, mkCfg 0 1, P, hprog, hlazy, ?_, rfl, ⟨r, rfl, hstep1⟩, rfl, ?_⟩
  · simp [Configuration.card_eq_body_card_succ, mkCfg]
  · simp [Configuration.card_eq_body_card_succ, mkCfg]

/-! ### Proposition 3 (`prop:progressing`): Global Time Tends to Infinity -/

/-- In any block of `S₀.card` consecutive transitions of an infinite PTS trace, global time
increases by at least `1`. -/
theorem progressive_infTrace_globalTime_add_card {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} (P : InfTrace A S₀) (a : ℕ) :
    (P.cfg a).globalTime + 1 ≤ (P.cfg (a + S₀.card)).globalTime := by
  by_contra hnot
  have hmono : (P.cfg a).globalTime ≤ (P.cfg (a + S₀.card)).globalTime :=
    P.globalTime_mono (Nat.le_add_right a S₀.card)
  have heq_end : (P.cfg (a + S₀.card)).globalTime = (P.cfg a).globalTime := by omega
  have hinst : ∀ t < S₀.card, (P.cfg (a + t + 1)).globalTime = (P.cfg (a + t)).globalTime := by
    intro t ht
    have h1 : (P.cfg a).globalTime ≤ (P.cfg (a + t)).globalTime := P.globalTime_mono (by omega)
    have h2 : (P.cfg (a + t)).globalTime ≤ (P.cfg (a + t + 1)).globalTime :=
      P.globalTime_mono (by omega)
    have h3 : (P.cfg (a + t + 1)).globalTime ≤ (P.cfg (a + S₀.card)).globalTime :=
      P.globalTime_mono (by omega)
    omega
  have hlt := progressive_inst_run_lt_card hprog (P.prefixTrace (a + S₀.card))
    (a := a) (d := S₀.card) le_rfl (fun t ht => hinst t ht)
  exact lt_irrefl _ hlt

/-- After `q * S₀.card` transitions of an infinite PTS trace, global time has advanced by at
least `q`. -/
theorem progressive_infTrace_globalTime_ge {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} (P : InfTrace A S₀) (q : ℕ) :
    S₀.globalTime + q ≤ (P.cfg (q * S₀.card)).globalTime := by
  induction q with
  | zero => simp [P.start_eq]
  | succ q ih =>
    have hstep := progressive_infTrace_globalTime_add_card hprog P (q * S₀.card)
    rw [Nat.succ_mul]
    omega

/-- **Proposition 3 (`prop:progressing`, Section 2, `main.tex:303-308`)**: in every infinite trace
of a progressive timed MSR, global time tends to infinity. -/
theorem progressive_infTrace_timeTendsToInfty {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} (P : InfTrace A S₀) :
    P.TimeTendsToInfty := by
  rw [InfTrace.timeTendsToInfty_iff, Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨B * S₀.card, fun i hi => ?_⟩
  have h1 : S₀.globalTime + B ≤ (P.cfg (B * S₀.card)).globalTime :=
    progressive_infTrace_globalTime_ge hprog P B
  have h2 : (P.cfg (B * S₀.card)).globalTime ≤ (P.cfg i).globalTime :=
    P.globalTime_mono hi
  omega

/-! ### Lemma 3 (`lem:polysize`): Polynomial Length Bound for `n`-Tick Traces -/

/-- Strong-induction bound: any finite trace `P` of a PTS has length at most
`(P.tickCount + 1) * (S₀.card - 1) + P.tickCount`. -/
theorem progressive_finiteTrace_length_le_sharp {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} {L : ℕ} (P : FiniteTrace A S₀ L) :
    L ≤ (P.tickCount + 1) * (S₀.card - 1) + P.tickCount := by
  have haux : ∀ k j (hj : j ≤ L),
      (P.cfg ⟨j, Nat.lt_succ_of_le hj⟩).globalTime - S₀.globalTime ≤ k →
      j ≤ (k + 1) * (S₀.card - 1) + k := by
    intro k
    induction k with
    | zero =>
      intro j hj hdiff
      have hinst : ∀ t (ht : t < j), (P.cfg ⟨0 + t + 1, by omega⟩).globalTime =
          (P.cfg ⟨0 + t, by omega⟩).globalTime := by
        intro t ht
        have h1 : S₀.globalTime ≤ (P.cfg ⟨t, by omega⟩).globalTime := by
          simpa [P.start_eq] using P.globalTime_mono (Fin.zero_le _)
        have h2 : (P.cfg ⟨t, by omega⟩).globalTime ≤ (P.cfg ⟨t + 1, by omega⟩).globalTime :=
          P.globalTime_mono (Fin.mk_le_mk.mpr (by omega))
        have h3 : (P.cfg ⟨t + 1, by omega⟩).globalTime ≤ (P.cfg ⟨j, by omega⟩).globalTime :=
          P.globalTime_mono (Fin.mk_le_mk.mpr (by omega))
        simp only [Nat.zero_add]
        omega
      have hlt := progressive_inst_run_lt_card hprog P (a := 0) (d := j) (by omega) hinst
      have hpos := S₀.card_pos
      omega
    | succ k ih =>
      intro j hj hdiff
      by_cases hle : (P.cfg ⟨j, Nat.lt_succ_of_le hj⟩).globalTime - S₀.globalTime ≤ k
      · have := ih j hj hle
        have hpos := S₀.card_pos
        nlinarith
      · have hex : ∃ a, ∃ (haj : a ≤ j),
            (P.cfg ⟨a, by omega⟩).globalTime - S₀.globalTime ≤ k ∧
            ∀ b, a < b → ∀ (hbj : b ≤ j),
              k < (P.cfg ⟨b, by omega⟩).globalTime - S₀.globalTime := by
          have h0 : (P.cfg ⟨0, by omega⟩).globalTime - S₀.globalTime ≤ k := by
            simp [P.start_eq]
          classical
          let pred : ℕ → Prop := fun d =>
            d ≤ j ∧ (P.cfg ⟨j - d, by omega⟩).globalTime - S₀.globalTime ≤ k
          have hpred_ex : ∃ d, pred d := ⟨j, le_rfl, by simpa using h0⟩
          let d := Nat.find hpred_ex
          have hd : pred d := Nat.find_spec hpred_ex
          refine ⟨j - d, Nat.sub_le j d, hd.2, fun b hab hbj => ?_⟩
          have hd' : j - b < d := by omega
          have hnot := Nat.find_min hpred_ex hd'
          simp only [pred, not_and, not_le] at hnot
          have hsub : j - (j - b) = b := by omega
          simpa [hsub] using hnot (by omega)
        obtain ⟨a, haj, ha_le, ha_max⟩ := hex
        have ha_lt : a < j := by
          by_contra h
          have : a = j := by omega
          subst this
          omega
        have ha_bound : a ≤ (k + 1) * (S₀.card - 1) + k := ih a (by omega) ha_le
        have hinst : ∀ t (ht : t < j - (a + 1)),
            (P.cfg ⟨(a + 1) + t + 1, by omega⟩).globalTime =
              (P.cfg ⟨(a + 1) + t, by omega⟩).globalTime := by
          intro t ht
          have hlow : k < (P.cfg ⟨a + 1 + t, by omega⟩).globalTime - S₀.globalTime :=
            ha_max (a + 1 + t) (by omega) (by omega)
          have hmono1 : (P.cfg ⟨a + 1 + t, by omega⟩).globalTime ≤
              (P.cfg ⟨a + 1 + t + 1, by omega⟩).globalTime :=
            P.globalTime_mono (Fin.mk_le_mk.mpr (by omega))
          have hmono2 : (P.cfg ⟨a + 1 + t + 1, by omega⟩).globalTime ≤
              (P.cfg ⟨j, by omega⟩).globalTime :=
            P.globalTime_mono (Fin.mk_le_mk.mpr (by omega))
          omega
        have hrun := progressive_inst_run_lt_card hprog P (a := a + 1) (d := j - (a + 1))
          (by omega) hinst
        have hpos := S₀.card_pos
        have hrun' : j ≤ a + 1 + (S₀.card - 1) := by omega
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have hspec := haux P.tickCount L le_rfl (by
    rw [show (⟨L, Nat.lt_succ_of_le le_rfl⟩ : Fin (L + 1)) = Fin.last L from rfl]
    exact le_of_eq P.tickCount_eq_time_diff.symm)
  exact hspec

/-- **Lemma 3 (`lem:polysize`, Section 5.2, `main.tex:740-743`)**: for any trace `P` of a PTS
starting from `S₀` (with `m = S₀.card` facts) having `n` instances of the Tick rule, the length of
`P` is bounded by `(n + 2) * m + n`. -/
theorem progressive_finiteTrace_length_le {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} {L n : ℕ} (P : FiniteTrace A S₀ L) (hticks : P.tickCount = n) :
    L ≤ (n + 2) * S₀.card + n := by
  have h := progressive_finiteTrace_length_le_sharp hprog P
  rw [hticks] at h
  have h1 : (n + 1) * (S₀.card - 1) ≤ (n + 2) * S₀.card :=
    Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  omega

/-! ### Lazy Trace Extension and Survivability Characterizations -/

/-- Because lazy time sampling is serial (`lazyStep_serial`), every finite lazy trace can be
extended to an infinite lazy trace agreeing with it on `0 .. L`. -/
theorem FiniteTrace.exists_inf_extension_lazy {A : TimedMSR sig} {S₀ : Configuration sig} {L : ℕ}
    (P : FiniteTrace A S₀ L) (hlazy : P.IsLazy) :
    ∃ Q : InfTrace A S₀, Q.IsLazy ∧ ∀ i : Fin (L + 1), Q.cfg i.val = P.cfg i := by
  classical
  let nextCfg : Configuration sig → Configuration sig :=
    fun S => Classical.choose (A.lazyStep_serial S)
  have hnext : ∀ S, A.LazyStep S (nextCfg S) :=
    fun S => Classical.choose_spec (A.lazyStep_serial S)
  let seq : ℕ → Configuration sig := fun i =>
    if hi : i ≤ L then P.cfg ⟨i, Nat.lt_succ_of_le hi⟩
    else nextCfg^[i - L] (P.cfg (Fin.last L))
  have hseq_lazy : ∀ i, A.LazyStep (seq i) (seq (i + 1)) := by
    intro i
    by_cases hi : i < L
    · have hi1 : i ≤ L := by omega
      have hi2 : i + 1 ≤ L := by omega
      simp only [seq, dite_eq_left hi1, dite_eq_left hi2]
      exact hlazy ⟨i, hi⟩
    · by_cases heq : i = L
      · subst heq
        have hnot : ¬ (i + 1 ≤ i) := by omega
        simp only [seq, dite_eq_left le_rfl, dite_eq_right hnot, Nat.add_sub_cancel_left,
          Function.iterate_one]
        exact hnext (P.cfg (Fin.last i))
      · have hnot1 : ¬ (i ≤ L) := by omega
        have hnot2 : ¬ (i + 1 ≤ L) := by omega
        simp only [seq, dite_eq_right hnot1, dite_eq_right hnot2]
        have hsub : i + 1 - L = (i - L) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
        exact hnext _
  refine ⟨⟨seq, by simp [seq, P.start_eq], fun i => (hseq_lazy i).toStep⟩, hseq_lazy, ?_⟩
  intro ⟨i, hi⟩
  have hle : i ≤ L := by omega
  simp [seq, dite_eq_left hle]

/-- For a PTS, realizability is equivalent to the existence of an infinite compliant lazy trace
(since Proposition 3 guarantees global time tends to infinity automatically). -/
theorem progressive_realizable_iff {A : TimedMSR sig} (hprog : A.IsProgressive)
    (CS : CriticalSpec sig) (S₀ : Configuration sig) :
    Realizable A CS S₀ ↔ ∃ P : InfTrace A S₀, P.IsLazy ∧ P.IsCompliant CS := by
  constructor
  · rintro ⟨P, hl, hc, -⟩; exact ⟨P, hl, hc⟩
  · rintro ⟨P, hl, hc⟩; exact ⟨P, hl, hc, progressive_infTrace_timeTendsToInfty hprog P⟩

/-- **Survivability reduction (Section 5.1, `main.tex:721` and Appendix E, `main.tex:1287`)**:
a progressive timed MSR `A` satisfies survivability with respect to `CS` and `S₀` if and only if
no critical configuration is reachable from `S₀` via a finite lazy-time-sampling trace. -/
theorem progressive_survivable_iff_no_critical_reachable {A : TimedMSR sig}
    (hprog : A.IsProgressive) (CS : CriticalSpec sig) (S₀ : Configuration sig) :
    Survivable A CS S₀ ↔
      ¬ ∃ (L : ℕ) (P : FiniteTrace A S₀ L),
        P.IsLazy ∧ CS.IsCritical (P.cfg (Fin.last L)) := by
  constructor
  · rintro ⟨-, hall⟩ ⟨L, P, hlazy, hcrit⟩
    obtain ⟨Q, hQlazy, hQeq⟩ := P.exists_inf_extension_lazy hlazy
    have hcomp := (hall Q hQlazy).1
    have hlast := hQeq (Fin.last L)
    simp only [Fin.val_last] at hlast
    exact hcomp L (hlast ▸ hcrit)
  · intro hno
    have hall : ∀ Q : InfTrace A S₀, Q.IsLazy → Q.IsCompliant CS ∧ Q.TimeTendsToInfty := by
      intro Q hQlazy
      refine ⟨fun i hcrit => ?_, progressive_infTrace_timeTendsToInfty hprog Q⟩
      exact hno ⟨i, Q.prefixTrace i, hQlazy.prefixTrace i, hcrit⟩
    let P0 : FiniteTrace A S₀ 0 := ⟨fun _ => S₀, rfl, fun i => Fin.elim0 i⟩
    obtain ⟨Q0, hQ0lazy, -⟩ := P0.exists_inf_extension_lazy (fun i => Fin.elim0 i)
    exact ⟨⟨Q0, hQ0lazy, (hall Q0 hQ0lazy).1, (hall Q0 hQ0lazy).2⟩, hall⟩

/-- Every finite lazy trace of a PTS with at most `n` Tick transitions can be extended to a finite
lazy trace with **exactly** `n` Tick transitions. -/
theorem progressive_extend_lazy_to_exact_ticks {A : TimedMSR sig} (hprog : A.IsProgressive)
    {S₀ : Configuration sig} {L n : ℕ} (P : FiniteTrace A S₀ L) (hlazy : P.IsLazy)
    (hticks : P.tickCount ≤ n) :
    ∃ (L' : ℕ) (hLL' : L ≤ L') (Q : FiniteTrace A S₀ L'),
      Q.IsLazy ∧ Q.tickCount = n ∧ ∀ i : Fin (L + 1), Q.cfg ⟨i.val, by omega⟩ = P.cfg i := by
  obtain ⟨Qinf, hQlazy, hQeq⟩ := P.exists_inf_extension_lazy hlazy
  have hge := progressive_infTrace_globalTime_ge hprog Qinf n
  have hex : ∃ k, L ≤ k ∧ S₀.globalTime + n ≤ (Qinf.cfg k).globalTime :=
    ⟨max L (n * S₀.card), le_max_left _ _,
      hge.trans (Qinf.globalTime_mono (le_max_right _ _))⟩
  classical
  let L' := Nat.find hex
  have hL'_spec : L ≤ L' ∧ S₀.globalTime + n ≤ (Qinf.cfg L').globalTime := Nat.find_spec hex
  have hL'_eq : (Qinf.cfg L').globalTime = S₀.globalTime + n := by
    by_cases hEq : L' = L
    · have hP := P.last_globalTime_eq
      have hQ := hQeq (Fin.last L)
      simp only [Fin.val_last] at hQ
      rw [hEq, hQ, hP] at hL'_spec ⊢
      omega
    · have hprev_lt : L' - 1 < L' := by omega
      have hprev_ge : L ≤ L' - 1 := by omega
      have hnot := Nat.find_min hex hprev_lt
      simp only [not_and, not_le] at hnot
      have hprev_time := hnot hprev_ge
      have hstep := Qinf.step_valid (L' - 1)
      have hsucc : L' - 1 + 1 = L' := by omega
      rw [hsucc] at hstep
      rcases hstep.globalTime_eq_or_succ with heq | hadd <;> omega
  let Q := Qinf.prefixTrace L'
  have hQticks : Q.tickCount = n := by
    rw [Q.tickCount_eq_time_diff]
    change (Qinf.cfg L').globalTime - S₀.globalTime = n
    rw [hL'_eq]
    omega
  refine ⟨L', hL'_spec.1, Q, hQlazy.prefixTrace L', hQticks, fun i => hQeq i⟩

/-- **`n`-time-bounded survivability reduction (Section 5.2, `main.tex:762-767`)**: for a PTS,
`n`-time-bounded survivability holds if and only if `A` is `n`-time-bounded realizable AND no
critical configuration is reachable from `S₀` by a lazy trace with at most `n` Tick transitions. -/
theorem progressive_timeBoundedSurvivable_iff {A : TimedMSR sig} (hprog : A.IsProgressive)
    (n : ℕ) (CS : CriticalSpec sig) (S₀ : Configuration sig) :
    TimeBoundedSurvivable n A CS S₀ ↔
      TimeBoundedRealizable n A CS S₀ ∧
        ¬ ∃ (L : ℕ) (P : FiniteTrace A S₀ L),
          P.IsLazy ∧ P.tickCount ≤ n ∧ CS.IsCritical (P.cfg (Fin.last L)) := by
  constructor
  · rintro ⟨hreal, hall⟩
    refine ⟨hreal, ?_⟩
    rintro ⟨L, P, hlazy, hticks, hcrit⟩
    obtain ⟨L', hLL', Q, hQlazy, hQticks, hQeq⟩ :=
      progressive_extend_lazy_to_exact_ticks hprog P hlazy hticks
    have hcomp := hall L' Q hQlazy hQticks
    have hbad := hcomp ⟨L, by omega⟩
    have hQlast := hQeq (Fin.last L)
    simp only [Fin.val_last] at hQlast
    rw [hQlast] at hbad
    exact hbad hcrit
  · rintro ⟨hreal, hno⟩
    refine ⟨hreal, fun L P hlazy hticks i hcrit => ?_⟩
    let P' := P.take i.val (by omega)
    have hticks' : P'.tickCount ≤ n := by
      rw [P'.tickCount_eq_time_diff, ← hticks, P.tickCount_eq_time_diff]
      have hmono : (P.cfg i).globalTime ≤ (P.cfg (Fin.last L)).globalTime :=
        P.globalTime_mono (Fin.le_last i)
      have hlast : P'.cfg (Fin.last i.val) = P.cfg i := rfl
      rw [hlast]
      omega
    exact hno ⟨i.val, P', hlazy.take i.val (by omega), hticks', hcrit⟩

end Papers.arxiv_1606_07886
