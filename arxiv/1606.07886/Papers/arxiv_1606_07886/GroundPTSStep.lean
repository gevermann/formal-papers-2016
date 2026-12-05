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
import Mathlib.Data.List.Perm.Basic

/-!
# Executable Raw Delta-Configuration Checkers and Criticality Soundness

This module defines the non-recursive boolean checkers `rawInit`, `rawCritical`, `rawRuleEnabled`,
`rawRuleStep`, `rawLazyStepWith`, and `rawLazyStep` on `RawDeltaConfig`, establishes the multiset
and lookup bridges on `realizePairs` / `realizeRawDelta`, and proves soundness and completeness of
`rawCritical` against `DeltaCritical`.

## Main definitions

* `Papers.arxiv_1606_07886.realizeRawDelta`: canonical realization of a valid `RawDeltaConfig`.
* `Papers.arxiv_1606_07886.rawInit`, `Papers.arxiv_1606_07886.timeOfPairs`,
  `Papers.arxiv_1606_07886.rawCritPat`, `Papers.arxiv_1606_07886.rawCritical`,
  `Papers.arxiv_1606_07886.rawRuleEnabled`, `Papers.arxiv_1606_07886.rawRuleStep`,
  `Papers.arxiv_1606_07886.tickPairs`, `Papers.arxiv_1606_07886.rawLazyStepWith`,
  `Papers.arxiv_1606_07886.rawLazyStep`.

## Main results

* `Papers.arxiv_1606_07886.realizeRawDelta_props`,
  `Papers.arxiv_1606_07886.rawValid_toRawDelta`,
  `Papers.arxiv_1606_07886.ofRawDelta_toRawDelta`,
  `Papers.arxiv_1606_07886.rawInit_eq_toRawDelta`: realization, bijection, and initial-state
  projection.
* `Papers.arxiv_1606_07886.rawCritical_iff`: exact equivalence of `rawCritical` with
  `DeltaCritical`.
-/

public section

namespace Papers.arxiv_1606_07886

private theorem list_getD_eq_getElem {α : Type} (l : List α) {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_perm_filter_append_filter_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun a => !p a)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (List.Perm.cons a ih)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons a ih

private theorem sum_take_succ (l : List ℕ) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
    List.sum_singleton]

private theorem sum_take_mono (l : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  have hsplit : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    have h2 := (List.take_append_drop i (l.take j)).symm
    rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h2
    exact h2
  rw [hsplit, List.sum_append]
  omega

/-! ### Canonical Realization and Validity Bijection -/

/-- Concrete future-bounded configuration realizing a valid `RawDeltaConfig`. -/
@[expose] def realizeRawDelta (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (_hW : rawValid inst W = true) : Configuration (GroundSig inst.numPreds) :=
  let pairs := realizePairs inst W
  let iT := W.1.idxOf 0
  let dList := W.2.map (diffStep inst.Dmax)
  { globalTime := (dList.take iT).sum
    body := Multiset.ofList ((pairs.filter fun pt =>
      !decide (pt.1 = 0) && decide (pt.1 ≤ inst.numPreds)).map fun pt =>
      ⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
        by split_ifs <;> omega⟩, pt.2⟩)
    body_nonTime := by
      intro tf htf
      simp only [Multiset.mem_coe, List.mem_map, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at htf
      rcases htf with ⟨pt, ⟨-, hne, hle⟩, rfl⟩
      intro hpred
      have hv := congrArg Fin.val hpred
      dsimp only at hv
      simp only [groundFactMk_pred, GroundSig_timePred, hle, ↓reduceIte] at hv
      exact hne hv
    body_wellTyped := by
      intro tf htf
      simp only [Multiset.mem_coe, List.mem_map] at htf
      rcases htf with ⟨pt, -, rfl⟩
      exact groundFactMk_wellTyped _ _ }

/-- Unique index characterization for a list containing exactly one `0`. -/
theorem unique_zero_idx {l : List ℕ} (hcnt : l.countP (fun p => decide (p = 0)) = 1) :
    l.idxOf 0 < l.length ∧
    l[l.idxOf 0]'(by
      have h0 : 0 ∈ l := by
        have hpos : 0 < l.countP (fun p => decide (p = 0)) := by omega
        obtain ⟨x, hx, hpx⟩ := List.countP_pos_iff.mp hpos
        simpa [of_decide_eq_true hpx] using hx
      exact List.idxOf_lt_length_of_mem h0) = 0 ∧
    ∀ k (hk : k < l.length), l[k] = 0 ↔ k = l.idxOf 0 := by
  have h0 : 0 ∈ l := by
    have hpos : 0 < l.countP (fun p => decide (p = 0)) := by omega
    obtain ⟨x, hx, hpx⟩ := List.countP_pos_iff.mp hpos
    simpa [of_decide_eq_true hpx] using hx
  have hiT : l.idxOf 0 < l.length := List.idxOf_lt_length_of_mem h0
  have hget : l[l.idxOf 0]'hiT = 0 := List.getElem_idxOf hiT
  refine ⟨hiT, hget, fun k hk => ⟨fun hkz => ?_, fun heq => by subst heq; exact hget⟩⟩
  by_contra hne
  have hflt : (l.zipIdx.filter fun xi => decide (xi.1 = 0)).length = 1 := by
    rw [← List.countP_eq_length_filter]
    have h1 : l.zipIdx.countP (fun xi => decide (xi.1 = 0)) =
        l.countP (fun p => decide (p = 0)) := by
      have hfst : l.zipIdx.map Prod.fst = l := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2; simp
      conv_rhs => rw [← hfst]
      rw [List.countP_map]
      rfl
    omega
  have hm1 : (l[k]'hk, k) ∈ l.zipIdx.filter fun xi => decide (xi.1 = 0) := by
    rw [List.mem_filter]
    refine ⟨?_, by simp [hkz]⟩
    have hi : k < l.zipIdx.length := by simpa using hk
    have hg : l.zipIdx[k]'hi = (l[k]'hk, k) := by simp [List.getElem_zipIdx]
    rw [← hg]; exact List.getElem_mem hi
  have hm2 : (l[l.idxOf 0]'hiT, l.idxOf 0) ∈ l.zipIdx.filter fun xi => decide (xi.1 = 0) := by
    rw [List.mem_filter]
    refine ⟨?_, by simp [hget]⟩
    have hi : l.idxOf 0 < l.zipIdx.length := by simpa using hiT
    have hg : l.zipIdx[l.idxOf 0]'hi = (l[l.idxOf 0]'hiT, l.idxOf 0) := by
      simp [List.getElem_zipIdx]
    rw [← hg]; exact List.getElem_mem hi
  cases hfl : l.zipIdx.filter (fun xi => decide (xi.1 = 0)) with
  | nil => simp [hfl] at hflt
  | cons a t =>
    cases t with
    | nil =>
      rw [hfl, List.mem_singleton] at hm1 hm2
      exact hne (congrArg Prod.snd (hm1.trans hm2.symm))
    | cons _ _ => simp [hfl] at hflt

theorem realizeRawDelta_props (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) :
    let S := realizeRawDelta inst W hW
    S.FutureBounded inst.Dmax ∧
    S.card = inst.initFacts.length + 1 ∧
    toDeltaConfig inst.Dmax S = ofRawDelta inst W hW ∧
    Multiset.ofList ((realizePairs inst W).map fun pt =>
      (⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
        by split_ifs <;> omega⟩, pt.2⟩ : TimestampedFact (GroundFact (GroundSig inst.numPreds)))) =
      S.toMultiset := by
  have hW' := rawValid_iff.mp hW
  have hlen1 : W.1.length = inst.initFacts.length + 1 := hW'.1
  have hlen2 : W.2.length = inst.initFacts.length := hW'.2.1
  have hp_bd : ∀ p ∈ W.1, p ≤ inst.numPreds := hW'.2.2.1
  have hcnt0 : W.1.countP (fun p => decide (p = 0)) = 1 := hW'.2.2.2.1
  have hd_bd : ∀ d ∈ W.2, d.isNone = true ∨ d.getD 0 ≤ inst.Dmax := hW'.2.2.2.2.1
  have hmono0 : ∀ i < inst.initFacts.length,
      W.2.getD i none ≠ some 0 ∨ W.1.getD i 0 ≤ W.1.getD (i + 1) 0 := hW'.2.2.2.2.2.1
  have hfut_sum : ((W.2.drop (W.1.idxOf 0)).map (diffStep inst.Dmax)).sum ≤ inst.Dmax :=
    hW'.2.2.2.2.2.2
  obtain ⟨hiT_lt, hget_iT, huniq0⟩ := unique_zero_idx hcnt0
  let iT := W.1.idxOf 0
  let dList := W.2.map (diffStep inst.Dmax)
  have hdList_len : dList.length = inst.initFacts.length := by simp [dList, hlen2]
  let toTF : ℕ × ℕ → TimestampedFact (GroundFact (GroundSig inst.numPreds)) := fun pt =>
    ⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
      by split_ifs <;> omega⟩, pt.2⟩
  have hfilt_eq : (realizePairs inst W).filter (fun pt => !decide (pt.1 = 0)) =
      (realizePairs inst W).filter
        (fun pt => !decide (pt.1 = 0) && decide (pt.1 ≤ inst.numPreds)) := by
    refine List.filter_congr fun pt hpt => ?_
    rcases (mem_realizePairs_iff inst W pt).mp hpt with ⟨k, hk, rfl⟩
    have hkb : W.1.getD k 0 ≤ inst.numPreds := by
      rw [list_getD_eq_getElem _ _ hk]; exact hp_bd _ (List.getElem_mem hk)
    simp only [hkb, decide_true, Bool.and_true]
  have hpart : (realizePairs inst W).Perm
      ((0, (dList.take iT).sum) ::
        (realizePairs inst W).filter
          (fun pt => !decide (pt.1 = 0) && decide (pt.1 ≤ inst.numPreds))) := by
    have hp_filt := list_perm_filter_append_filter_not (fun pt : ℕ × ℕ => decide (pt.1 = 0))
      (realizePairs inst W)
    have hzeros : (realizePairs inst W).filter (fun pt => decide (pt.1 = 0)) =
        [(0, (dList.take iT).sum)] := by
      have h1 : (realizePairs inst W).filter (fun pt => decide (pt.1 = 0)) =
          ((List.range W.1.length).filter (fun k => decide (W.1.getD k 0 = 0))).map
            (fun k => (W.1.getD k 0, (dList.take k).sum)) := by
        rw [realizePairs_eq_map, List.filter_map]; rfl
      rw [h1]
      have hfr : (List.range W.1.length).filter (fun k => decide (W.1.getD k 0 = 0)) = [iT] := by
        have hnod : ((List.range W.1.length).filter
            (fun k => decide (W.1.getD k 0 = 0))).Nodup :=
          List.nodup_range.filter _
        have hmem_iff : ∀ k, k ∈ (List.range W.1.length).filter
            (fun k => decide (W.1.getD k 0 = 0)) ↔ k = iT := by
          intro k
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨hk, h0⟩
            rw [list_getD_eq_getElem _ _ hk] at h0
            exact (huniq0 k hk).mp h0
          · rintro rfl
            exact ⟨hiT_lt, by rw [list_getD_eq_getElem _ _ hiT_lt]; exact hget_iT⟩
        cases hlst : (List.range W.1.length).filter (fun k => decide (W.1.getD k 0 = 0)) with
        | nil =>
          have := (hmem_iff iT).mpr rfl
          rw [hlst] at this; simp at this
        | cons a t =>
          have ha : a = iT := (hmem_iff a).mp (by rw [hlst]; exact List.mem_cons_self ..)
          cases t with
          | nil => rw [ha]
          | cons b t' =>
            have hb : b = iT := (hmem_iff b).mp (by
              rw [hlst]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hlst, List.nodup_cons] at hnod
            exact False.elim (hnod.1 (ha.trans hb.symm ▸ List.mem_cons_self ..))
      rw [hfr, List.map_singleton, list_getD_eq_getElem _ _ hiT_lt, hget_iT]
    rw [hzeros, hfilt_eq] at hp_filt
    simpa [List.singleton_append] using hp_filt.symm
  have hmult : Multiset.ofList ((realizePairs inst W).map toTF) =
      (realizeRawDelta inst W hW).toMultiset := by
    have hperm_tf := hpart.map toTF
    rw [Multiset.coe_eq_coe.mpr hperm_tf, List.map_cons]
    change (toTF (0, (dList.take iT).sum) ::ₘ Multiset.ofList _) = _
    rw [← Multiset.singleton_add, Configuration.toMultiset_eq_singleton_add]
    simp [realizeRawDelta, toTF, groundFact_time_eq_mk, dList, iT]
  have hcard : (realizeRawDelta inst W hW).card = inst.initFacts.length + 1 := by
    rw [Configuration.card_eq_toMultiset_card, ← hmult, Multiset.coe_card, List.length_map,
      length_realizePairs, hlen1]
  have hfut : (realizeRawDelta inst W hW).FutureBounded inst.Dmax := by
    intro tf htf
    have hmem : tf ∈ (realizeRawDelta inst W hW).toMultiset :=
      ((realizeRawDelta inst W hW).mem_toMultiset_iff tf).mpr (Or.inr htf)
    rw [← hmult, Multiset.mem_coe, List.mem_map] at hmem
    rcases hmem with ⟨pt, hpt, rfl⟩
    rcases (mem_realizePairs_iff inst W pt).mp hpt with ⟨k, hk, rfl⟩
    change (dList.take k).sum ≤ (dList.take iT).sum + inst.Dmax
    by_cases hki : k ≤ iT
    · exact (sum_take_mono dList hki).trans (Nat.le_add_right _ _)
    · have hsplit : dList.take k = dList.take iT ++ (dList.drop iT).take (k - iT) := by
        have h2 := (List.take_append_drop iT (dList.take k)).symm
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h2
        exact h2
      rw [hsplit, List.sum_append]
      have htake_le : ((dList.drop iT).take (k - iT)).sum ≤ (dList.drop iT).sum := by
        have hsp := (List.take_append_drop (k - iT) (dList.drop iT)).symm
        conv_rhs => rw [hsp, List.sum_append]
        omega
      have hdrop_eq : (dList.drop iT).sum =
          ((W.2.drop (W.1.idxOf 0)).map (diffStep inst.Dmax)).sum := by
        simp [dList, iT, List.map_drop]
      omega
  have hsorted : (realizePairs inst W).map toTF = sortedFacts (realizeRawDelta inst W hW) := by
    apply eq_sortedFacts_of_pairwise hmult
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < W.1.length := by simpa using hi
    have hj' : j < W.1.length := by simpa using hj
    simp only [List.getElem_map, getElem_realizePairs, toTF, tfLe_iff]
    have hti : (dList.take i).sum ≤ (dList.take j).sum := sum_take_mono dList (by omega)
    rcases lt_or_eq_of_le hti with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [groundFactMk_le_iff]
      have hstep_le : ∀ r, i ≤ r → r < j → W.1.getD r 0 ≤ W.1.getD (r + 1) 0 := by
        intro r hir hrj
        have hr_lt : r < inst.initFacts.length := by omega
        have hr_d : r < dList.length := by rw [hdList_len]; exact hr_lt
        have h2 : (dList.take (r + 1)).sum ≤ (dList.take j).sum := sum_take_mono dList (by omega)
        have h3 : (dList.take i).sum ≤ (dList.take r).sum := sum_take_mono dList hir
        rw [sum_take_succ dList hr_d] at h2
        have hzero : dList[r]'hr_d = 0 := by omega
        have hw2 : W.2.getD r none = some 0 := by
          rw [list_getD_eq_getElem _ _ (by rw [hlen2]; exact hr_lt)]
          simp only [dList, List.getElem_map] at hzero
          cases hopt : W.2[r]'(by rw [hlen2]; exact hr_lt) with
          | none =>
            rw [hopt, diffStep_none] at hzero
            omega
          | some v =>
            rw [hopt, diffStep_some] at hzero
            rw [hzero]
        rcases hmono0 r hr_lt with hne | hle
        · exact False.elim (hne hw2)
        · exact hle
      have hchain : ∀ d, i + d ≤ j → W.1.getD i 0 ≤ W.1.getD (i + d) 0 := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hstep_le (i + d) (by omega) (by omega))
      have hle_ij : W.1.getD i 0 ≤ W.1.getD j 0 := by
        have := hchain (j - i) (by omega)
        rwa [Nat.add_sub_of_le (by omega)] at this
      have hbi : W.1.getD i 0 ≤ inst.numPreds := by
        rw [list_getD_eq_getElem _ _ hi']; exact hp_bd _ (List.getElem_mem hi')
      have hbj : W.1.getD j 0 ≤ inst.numPreds := by
        rw [list_getD_eq_getElem _ _ hj']; exact hp_bd _ (List.getElem_mem hj')
      simp only [hbi, hbj, ↓reduceIte]
      exact hle_ij
  have hdelta : toDeltaConfig inst.Dmax (realizeRawDelta inst W hW) = ofRawDelta inst W hW := by
    apply DeltaConfig.ext
    · simp only [toDeltaConfig_facts, ofRawDelta_facts, ← hsorted, List.map_map,
        realizePairs_eq_map]
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      have hk : k < W.1.length := by simpa using hk2
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, toTF,
        list_getD_eq_getElem _ _ hk]
    · simp only [toDeltaConfig_diffs, ofRawDelta_diffs, ← hsorted, List.map_map,
        realizePairs_eq_map]
      apply List.ext_getElem (by simp [length_adjDiffs, hlen1, hlen2])
      intro i hi1 hi2
      have hi : i < inst.initFacts.length := by simpa [hlen2] using hi2
      rw [getElem_adjDiffs]
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, toTF]
      have hi_d : i < dList.length := by rw [hdList_len]; exact hi
      change TruncDiff.ofNatSub inst.Dmax (dList.take i).sum (dList.take (i + 1)).sum = _
      rw [sum_take_succ dList hi_d]
      have hopt_fn : ∀ opt ∈ W.2,
          TruncDiff.ofNatSub inst.Dmax (dList.take i).sum
            ((dList.take i).sum + diffStep inst.Dmax opt) =
          (match opt with
           | none => .infty
           | some v => if h : v ≤ inst.Dmax then .finite ⟨v, Nat.lt_succ_of_le h⟩ else .infty) := by
        intro opt hopt
        cases opt with
        | none =>
          rw [diffStep_none, TruncDiff.ofNatSub_of_gt (by omega)]
        | some v =>
          have hv : v ≤ inst.Dmax := by
            rcases hd_bd _ hopt with h | h
            · simp at h
            · simpa using h
          rw [diffStep_some, TruncDiff.ofNatSub_of_le (by omega)]
          simp only [Nat.add_sub_cancel_left, hv, ↓reduceDIte]
      have hd_get : dList[i]'hi_d = diffStep inst.Dmax (W.2[i]'(by rw [hlen2]; exact hi)) := by
        simp [dList]
      rw [hd_get]
      exact hopt_fn _ (List.getElem_mem _)
  exact ⟨hfut, hcard, hdelta, hmult⟩

theorem rawValid_toRawDelta {inst : GroundPTSInstance} (S : Configuration (GroundSig inst.numPreds))
    (hfb : S.FutureBounded inst.Dmax) (hcard : S.card = inst.initFacts.length + 1) :
    rawValid inst (toRawDelta (toDeltaConfig inst.Dmax S)) = true := by
  have hlenS : (sortedFacts S).length = inst.initFacts.length + 1 := by
    rw [sortedFacts_length, hcard]
  have hlenD : (adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time)).length =
      inst.initFacts.length := by
    rw [length_adjDiffs, List.length_map, hlenS]; omega
  have hp_bd : ∀ F ∈ (sortedFacts S).map TimestampedFact.fact, F.pred.val ≤ inst.numPreds := by
    intro F _; exact Nat.lt_succ_iff.mp F.pred.isLt
  have hcnt0 : ((sortedFacts S).map (fun tf => tf.fact.pred.val)).countP
      (fun p => decide (p = 0)) = 1 := by
    have h1 := @Configuration.count_timePred_toMultiset (GroundSig inst.numPreds) S
      (inferInstanceAs (DecidableEq (Fin (inst.numPreds + 1))))
    rw [← sortedFacts_coe S, Multiset.filter_coe, Multiset.coe_card] at h1
    rw [List.countP_eq_length_filter, List.filter_map, List.length_map]
    convert h1 using 2
    refine List.filter_congr fun tf _ => ?_
    let p : Fin (inst.numPreds + 1) := tf.fact.pred
    change decide (p.val = 0) = decide (p = ⟨0, Nat.zero_lt_succ inst.numPreds⟩)
    rw [decide_eq_decide]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hd_bd : ∀ d ∈ (adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time)).map toRawDiff,
      d.isNone = true ∨ d.getD 0 ≤ inst.Dmax := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨x, -, rfl⟩
    cases x with
    | finite v => exact Or.inr (Nat.lt_succ_iff.mp v.isLt)
    | infty => exact Or.inl rfl
  have hmono0 : ∀ i < inst.initFacts.length,
      ((adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time)).map toRawDiff).getD i none ≠
        some 0 ∨
      (((sortedFacts S).map TimestampedFact.fact).map fun F => F.pred.val).getD i 0 ≤
        (((sortedFacts S).map TimestampedFact.fact).map fun F => F.pred.val).getD (i + 1) 0 := by
    intro i hi'
    by_cases h0 : ((adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time)).map
        toRawDiff).getD i none = some 0
    · right
      rw [list_getD_eq_getElem _ _ (by simp [hlenD, hi']), List.getElem_map, getElem_adjDiffs] at h0
      simp only [List.getElem_map] at h0
      have hteq : ((sortedFacts S)[i]'(by omega)).time =
          ((sortedFacts S)[i + 1]'(by omega)).time := by
        have hle := sortedFacts_time_mono S (i := i) (j := i + 1) (by omega) (by omega)
        by_cases hleD : ((sortedFacts S)[i + 1]'(by omega)).time -
            ((sortedFacts S)[i]'(by omega)).time ≤ inst.Dmax
        · rw [TruncDiff.ofNatSub_of_le hleD, toRawDiff_finite, Option.some.injEq] at h0
          dsimp only at h0
          omega
        · rw [TruncDiff.ofNatSub_of_gt (by omega), toRawDiff_infty] at h0
          cases h0
      have hp := List.pairwise_iff_getElem.mp (sortedFacts_pairwise S) i (i + 1)
        (by omega) (by omega) (by omega)
      rcases hp with hlt | ⟨-, hfle⟩
      · omega
      · rw [list_getD_eq_getElem _ _ (by simp [hlenS]; omega),
          list_getD_eq_getElem _ _ (by simp [hlenS]; omega)]
        simp only [List.getElem_map]
        have hwi := groundFact_eq_mk_of_wellTyped
          (S.toMultiset_wellTyped (by
            rw [← sortedFacts_coe S, Multiset.mem_coe]
            exact List.getElem_mem (n := i) (by omega)))
        have hwj := groundFact_eq_mk_of_wellTyped
          (S.toMultiset_wellTyped (by
            rw [← sortedFacts_coe S, Multiset.mem_coe]
            exact List.getElem_mem (n := i + 1) (by omega)))
        rw [hwi, hwj] at hfle
        exact (groundFactMk_le_iff (n := inst.numPreds)
          ((sortedFacts S)[i]'(by omega)).fact.pred
          ((sortedFacts S)[i + 1]'(by omega)).fact.pred).mp hfle
    · exact Or.inl h0
  have hfut : ((((adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time)).map toRawDiff).drop
      ((((sortedFacts S).map TimestampedFact.fact).map fun F => F.pred.val).idxOf 0)).map
      (diffStep inst.Dmax)).sum ≤ inst.Dmax := by
    let pList := ((sortedFacts S).map TimestampedFact.fact).map fun F => F.pred.val
    have hpList_eq : pList = (sortedFacts S).map (fun tf => tf.fact.pred.val) := by
      simp [pList, List.map_map, Function.comp_def]
    obtain ⟨hiT_lt, hget_iT, -⟩ := unique_zero_idx (l := pList) (by rw [hpList_eq]; exact hcnt0)
    let iT := pList.idxOf 0
    have hiT_S : iT < (sortedFacts S).length := by
      have hlen_p : pList.length = (sortedFacts S).length := by simp [pList]
      exact hlen_p ▸ hiT_lt
    have htime_iT : ((sortedFacts S)[iT]'hiT_S).time = S.globalTime := by
      have hmem : (sortedFacts S)[iT]'hiT_S ∈ S.toMultiset := by
        rw [← sortedFacts_coe S, Multiset.mem_coe]; exact List.getElem_mem hiT_S
      rcases (S.mem_toMultiset_iff _).mp hmem with heq | hbody
      · exact congrArg TimestampedFact.time heq
      · exfalso
        have hne := S.body_nonTime _ hbody
        have h0 : ((sortedFacts S)[iT]'hiT_S).fact.pred.val = 0 := by
          have hg := hget_iT
          simp only [pList, List.getElem_map] at hg
          exact hg
        exact hne (Fin.ext h0)
    have hmax_le : ∀ k (hk : k < (sortedFacts S).length),
        ((sortedFacts S)[k]'hk).time ≤ S.globalTime + inst.Dmax := by
      intro k hk
      have hmem : (sortedFacts S)[k]'hk ∈ S.toMultiset := by
        rw [← sortedFacts_coe S, Multiset.mem_coe]; exact List.getElem_mem hk
      rcases (S.mem_toMultiset_iff _).mp hmem with heq | hbody
      · rw [heq]; dsimp only; omega
      · exact hfb _ hbody
    let diffsRaw := ((adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time)).map
      toRawDiff).map (diffStep inst.Dmax)
    have hdrop_map : (((adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time)).map
        toRawDiff).drop iT).map (diffStep inst.Dmax) = diffsRaw.drop iT := by
      simp [diffsRaw, List.map_drop]
    rw [hdrop_map]
    have htele : ∀ r (hr : iT + r < (sortedFacts S).length),
        ((diffsRaw.drop iT).take r).sum =
          ((sortedFacts S)[iT + r]'hr).time - ((sortedFacts S)[iT]'hiT_S).time := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hr' : iT + r < (sortedFacts S).length := by omega
        have hr_d : r < (diffsRaw.drop iT).length := by
          simp only [List.length_drop, diffsRaw, List.length_map, hlenD]
          omega
        rw [sum_take_succ (diffsRaw.drop iT) hr_d, ih hr']
        have hget_r : (diffsRaw.drop iT)[r]'hr_d =
            ((sortedFacts S)[iT + (r + 1)]'hr).time - ((sortedFacts S)[iT + r]'hr').time := by
          rw [List.getElem_drop]
          simp only [diffsRaw, List.getElem_map]
          rw [getElem_adjDiffs]
          simp only [List.getElem_map]
          have h1 := sortedFacts_time_mono S (i := iT) (j := iT + r) (by omega) hr'
          have h2 := sortedFacts_time_mono S (i := iT + r) (j := iT + (r + 1)) (by omega) hr
          have h3 := hmax_le (iT + (r + 1)) hr
          rw [htime_iT] at h1
          have hd_le : ((sortedFacts S)[iT + (r + 1)]'hr).time -
              ((sortedFacts S)[iT + r]'hr').time ≤ inst.Dmax := by omega
          have heq_sub : ((sortedFacts S)[iT + r + 1]'(by omega)).time =
              ((sortedFacts S)[iT + (r + 1)]'hr).time := by congr 1
          rw [heq_sub, TruncDiff.ofNatSub_of_le hd_le, toRawDiff_finite, diffStep_some]
        rw [hget_r]
        have h1 := sortedFacts_time_mono S (i := iT) (j := iT + r) (by omega) hr'
        have h2 := sortedFacts_time_mono S (i := iT + r) (j := iT + (r + 1)) (by omega) hr
        omega
    have hlen_drop : (diffsRaw.drop iT).length = (sortedFacts S).length - 1 - iT := by
      simp [diffsRaw, hlenD, hlenS]
    have htake_all : (diffsRaw.drop iT).take ((sortedFacts S).length - 1 - iT) = diffsRaw.drop iT :=
      List.take_of_length_le (le_of_eq hlen_drop)
    rw [← htake_all, htele ((sortedFacts S).length - 1 - iT) (by omega), htime_iT]
    have hlast := hmax_le (iT + ((sortedFacts S).length - 1 - iT)) (by omega)
    omega
  rw [rawValid_iff]
  simp only [toRawDelta_fst, toRawDelta_snd, toDeltaConfig_facts, toDeltaConfig_diffs,
    List.length_map, hlenS, hlenD, true_and]
  refine ⟨?_, ?_, hd_bd, hmono0, hfut⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨F, hF, rfl⟩
    exact hp_bd F hF
  · simpa [List.map_map, Function.comp_def] using hcnt0

/-! ### Round-Trip Lifting and Initial Raw Delta-Configuration -/

theorem ofRawDelta_toRawDelta {inst : GroundPTSInstance}
    (S : Configuration (GroundSig inst.numPreds))
    (hfb : S.FutureBounded inst.Dmax) (hcard : S.card = inst.initFacts.length + 1) :
    ofRawDelta inst (toRawDelta (toDeltaConfig inst.Dmax S))
      (rawValid_toRawDelta S hfb hcard) = toDeltaConfig inst.Dmax S := by
  apply DeltaConfig.ext
  · simp only [ofRawDelta_facts, toRawDelta_fst, toDeltaConfig_facts, List.map_map]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < (sortedFacts S).length := by simpa using hi2
    simp only [List.getElem_map, Function.comp_def]
    have hlt : ((sortedFacts S)[i]'hi).fact.pred.val ≤ inst.numPreds :=
      Nat.lt_succ_iff.mp ((sortedFacts S)[i]'hi).fact.pred.isLt
    simp only [hlt, ↓reduceIte]
    have hwt := S.toMultiset_wellTyped (by
      rw [← sortedFacts_coe S, Multiset.mem_coe]; exact List.getElem_mem hi)
    exact (groundFact_eq_mk_of_wellTyped hwt).symm
  · simp only [ofRawDelta_diffs, toRawDelta_snd, toDeltaConfig_diffs, List.map_map]
    conv_rhs => rw [← List.map_id (adjDiffs inst.Dmax ((sortedFacts S).map TimestampedFact.time))]
    refine List.map_congr_left fun d _ => ?_
    cases d with
    | infty => rfl
    | finite v =>
      have hv : v.val ≤ inst.Dmax := Nat.lt_succ_iff.mp v.isLt
      simp [hv]

/-- Initial `RawDeltaConfig` of a `GroundPTSInstance`. -/
@[expose] def rawInit (inst : GroundPTSInstance) : RawDeltaConfig :=
  deltaOfPairs inst.Dmax ((0, inst.initTime) :: inst.initFacts)

theorem rawInit_eq_toRawDelta {inst : GroundPTSInstance} (hval : inst.isValid = true) :
    rawInit inst = toRawDelta (toDeltaConfig inst.Dmax inst.toInitConfig) := by
  have hval' := GroundPTSInstance.isValid_iff.mp hval
  apply deltaOfPairs_eq_toRawDelta inst.toInitConfig ((0, inst.initTime) :: inst.initFacts)
  · intro pt hpt
    rcases List.mem_cons.mp hpt with rfl | hmem
    · exact Nat.zero_le _
    · exact (hval'.1 pt hmem).2.1
  · rw [Configuration.toMultiset_eq_singleton_add]
    simp only [List.map_cons, Nat.zero_le, ↓reduceIte, GroundPTSInstance.toInitConfig_globalTime,
      GroundPTSInstance.toInitConfig_body, GroundPTSInstance.toInitBodyList_eq_map hval,
      groundFact_time_eq_mk]
    rfl

/-! ### Non-Recursive Raw Delta-Configuration Checkers -/

/-- Lookup global timestamp `T` from a `(predId, timestamp)` list. -/
@[expose] def timeOfPairs (pairs : List (ℕ × ℕ)) : ℕ :=
  ((pairs.find? fun pt => decide (pt.1 = 0)).getD (0, 0)).2

/-- Check if a single `GroundCritPattern` matches a `(predId, timestamp)` pair list. -/
@[expose] def rawCritPat (pat : GroundCritPattern) (pairs : List (ℕ × ℕ)) : Bool :=
  let tT := timeOfPairs pairs
  let len := pairs.length
  let nP := pat.preds.length
  if decide (nP = 0) then
    pat.guard.all fun c => evalConstraintBool c tT 0 0
  else if decide (nP = 1) then
    let p1 := pat.preds.getD 0 0
    (List.range len).any fun j1 =>
      let e1 := pairs.getD j1 (0, 0)
      decide (e1.1 = p1) && pat.guard.all fun c => evalConstraintBool c tT e1.2 0
  else if decide (nP = 2) then
    let p1 := pat.preds.getD 0 0
    let p2 := pat.preds.getD 1 0
    (List.range len).any fun j1 =>
      (List.range len).any fun j2 =>
        let e1 := pairs.getD j1 (0, 0)
        let e2 := pairs.getD j2 (0, 0)
        !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
        pat.guard.all fun c => evalConstraintBool c tT e1.2 e2.2
  else false

/-- Check if a `RawDeltaConfig` is critical for `inst`. -/
@[expose] def rawCritical (inst : GroundPTSInstance) (W : RawDeltaConfig) : Bool :=
  let pairs := realizePairs inst W
  inst.crit.any fun pat => rawCritPat pat pairs

/-- Check if a single `GroundRule` is enabled on a `(predId, timestamp)` pair list. -/
@[expose] def rawRuleEnabled (r : GroundRule) (pairs : List (ℕ × ℕ)) : Bool :=
  let tT := timeOfPairs pairs
  let len := pairs.length
  let nC := r.consumed.length
  let nP := r.preserved.length
  if decide (nC = 1) && decide (nP = 0) then
    let p1 := r.consumed.getD 0 0
    (List.range len).any fun j1 =>
      let e1 := pairs.getD j1 (0, 0)
      decide (e1.1 = p1) && r.guard.all fun c => evalConstraintBool c tT e1.2 0
  else if decide (nC = 1) && decide (nP = 1) then
    let p1 := r.consumed.getD 0 0
    let p2 := r.preserved.getD 0 0
    (List.range len).any fun j1 =>
      (List.range len).any fun j2 =>
        let e1 := pairs.getD j1 (0, 0)
        let e2 := pairs.getD j2 (0, 0)
        !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
        r.guard.all fun c => evalConstraintBool c tT e1.2 e2.2
  else if decide (nC = 2) && decide (nP = 0) then
    let p1 := r.consumed.getD 0 0
    let p2 := r.consumed.getD 1 0
    (List.range len).any fun j1 =>
      (List.range len).any fun j2 =>
        let e1 := pairs.getD j1 (0, 0)
        let e2 := pairs.getD j2 (0, 0)
        !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
        r.guard.all fun c => evalConstraintBool c tT e1.2 e2.2
  else false

/-- Check if applying `r` to `pairs` can produce `targetRaw`. -/
@[expose] def rawRuleStep (Dmax : ℕ) (r : GroundRule) (pairs : List (ℕ × ℕ))
    (targetRaw : RawDeltaConfig) : Bool :=
  let tT := timeOfPairs pairs
  let len := pairs.length
  let nC := r.consumed.length
  let nP := r.preserved.length
  if decide (nC = 1) && decide (nP = 0) then
    let p1 := r.consumed.getD 0 0
    let cr1 := r.created.getD 0 (0, 0)
    (List.range len).any fun j1 =>
      let e1 := pairs.getD j1 (0, 0)
      decide (e1.1 = p1) &&
      r.guard.all (fun c => evalConstraintBool c tT e1.2 0) &&
      decide (deltaOfPairs Dmax (pairs.zipIdx.map fun x =>
        if decide (x.2 = j1) then (cr1.1, tT + cr1.2) else x.1) = targetRaw)
  else if decide (nC = 1) && decide (nP = 1) then
    let p1 := r.consumed.getD 0 0
    let p2 := r.preserved.getD 0 0
    let cr1 := r.created.getD 0 (0, 0)
    (List.range len).any fun j1 =>
      (List.range len).any fun j2 =>
        let e1 := pairs.getD j1 (0, 0)
        let e2 := pairs.getD j2 (0, 0)
        !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
        r.guard.all (fun c => evalConstraintBool c tT e1.2 e2.2) &&
        decide (deltaOfPairs Dmax (pairs.zipIdx.map fun x =>
          if decide (x.2 = j1) then (cr1.1, tT + cr1.2) else x.1) = targetRaw)
  else if decide (nC = 2) && decide (nP = 0) then
    let p1 := r.consumed.getD 0 0
    let p2 := r.consumed.getD 1 0
    let cr1 := r.created.getD 0 (0, 0)
    let cr2 := r.created.getD 1 (0, 0)
    (List.range len).any fun j1 =>
      (List.range len).any fun j2 =>
        let e1 := pairs.getD j1 (0, 0)
        let e2 := pairs.getD j2 (0, 0)
        !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
        r.guard.all (fun c => evalConstraintBool c tT e1.2 e2.2) &&
        decide (deltaOfPairs Dmax (pairs.zipIdx.map fun x =>
          if decide (x.2 = j1) then (cr1.1, tT + cr1.2)
          else if decide (x.2 = j2) then (cr2.1, tT + cr2.2)
          else x.1) = targetRaw)
  else false

/-- Increment the timestamp of `Time` (`predId = 0`) in a pair list. -/
@[expose] def tickPairs (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pairs.map fun pt => if decide (pt.1 = 0) then (0, pt.2 + 1) else pt

/-- Check a labelled lazy-time-sampling step (`isTick : Bool`) on `RawDeltaConfig`. -/
@[expose] def rawLazyStepWith (inst : GroundPTSInstance) (isTick : Bool)
    (W₁ W₂ : RawDeltaConfig) : Bool :=
  let pairs := realizePairs inst W₁
  if isTick then
    !(inst.rules.any fun r => rawRuleEnabled r pairs) &&
      decide (deltaOfPairs inst.Dmax (tickPairs pairs) = W₂)
  else
    inst.rules.any fun r => rawRuleStep inst.Dmax r pairs W₂

/-- Check an unlabelled lazy-time-sampling step on `RawDeltaConfig`. -/
@[expose] def rawLazyStep (inst : GroundPTSInstance) (W₁ W₂ : RawDeltaConfig) : Bool :=
  rawLazyStepWith inst false W₁ W₂ || rawLazyStepWith inst true W₁ W₂

theorem rawRuleEnabled_eq_10 {r : GroundRule} {p1 : ℕ}
    (hc : r.consumed = [p1]) (hp : r.preserved = []) (pairs : List (ℕ × ℕ)) :
    rawRuleEnabled r pairs = true ↔
      ∃ j1 < pairs.length, (pairs.getD j1 (0, 0)).1 = p1 ∧
        ∀ c ∈ r.guard, evalConstraintBool c (timeOfPairs pairs) (pairs.getD j1 (0, 0)).2 0 =
          true := by
  simp only [rawRuleEnabled, hc, hp, List.length_cons, List.length_nil, decide_eq_true_eq,
    and_self, ↓reduceIte, List.getD_cons_zero, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true]

theorem rawRuleEnabled_eq_11 {r : GroundRule} {p1 p2 : ℕ}
    (hc : r.consumed = [p1]) (hp : r.preserved = [p2]) (pairs : List (ℕ × ℕ)) :
    rawRuleEnabled r pairs = true ↔
      ∃ j1 < pairs.length, ∃ j2 < pairs.length,
        j1 ≠ j2 ∧ (pairs.getD j1 (0, 0)).1 = p1 ∧ (pairs.getD j2 (0, 0)).1 = p2 ∧
        ∀ c ∈ r.guard, evalConstraintBool c (timeOfPairs pairs)
          (pairs.getD j1 (0, 0)).2 (pairs.getD j2 (0, 0)).2 = true := by
  simp only [rawRuleEnabled, hc, hp, List.length_cons, List.length_nil, decide_eq_true_eq,
    show ¬ (1 = 0) by omega, and_false, and_self, ↓reduceIte, List.getD_cons_zero,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, and_assoc]

theorem rawRuleEnabled_eq_20 {r : GroundRule} {p1 p2 : ℕ}
    (hc : r.consumed = [p1, p2]) (hp : r.preserved = []) (pairs : List (ℕ × ℕ)) :
    rawRuleEnabled r pairs = true ↔
      ∃ j1 < pairs.length, ∃ j2 < pairs.length,
        j1 ≠ j2 ∧ (pairs.getD j1 (0, 0)).1 = p1 ∧ (pairs.getD j2 (0, 0)).1 = p2 ∧
        ∀ c ∈ r.guard, evalConstraintBool c (timeOfPairs pairs)
          (pairs.getD j1 (0, 0)).2 (pairs.getD j2 (0, 0)).2 = true := by
  simp only [rawRuleEnabled, hc, hp, List.length_cons, List.length_nil, decide_eq_true_eq,
    show ¬ (2 = 1) by omega, false_and, and_self, ↓reduceIte, List.getD_cons_zero,
    List.getD_cons_succ, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, and_assoc]

theorem rawRuleStep_eq_10 {Dmax : ℕ} {r : GroundRule} {p1 : ℕ} {cr1 : ℕ × ℕ}
    (hc : r.consumed = [p1]) (hp : r.preserved = []) (hcr : r.created = [cr1])
    (pairs : List (ℕ × ℕ)) (targetRaw : RawDeltaConfig) :
    rawRuleStep Dmax r pairs targetRaw = true ↔
      ∃ j1 < pairs.length, (pairs.getD j1 (0, 0)).1 = p1 ∧
        (∀ c ∈ r.guard, evalConstraintBool c (timeOfPairs pairs) (pairs.getD j1 (0, 0)).2 0 =
          true) ∧
        deltaOfPairs Dmax (pairs.zipIdx.map fun x =>
          if decide (x.2 = j1) then (cr1.1, timeOfPairs pairs + cr1.2) else x.1) = targetRaw := by
  simp only [rawRuleStep, hc, hp, hcr, List.length_cons, List.length_nil, decide_eq_true_eq,
    and_self, ↓reduceIte, List.getD_cons_zero, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, and_assoc]

theorem rawRuleStep_eq_11 {Dmax : ℕ} {r : GroundRule} {p1 p2 : ℕ} {cr1 : ℕ × ℕ}
    (hc : r.consumed = [p1]) (hp : r.preserved = [p2]) (hcr : r.created = [cr1])
    (pairs : List (ℕ × ℕ)) (targetRaw : RawDeltaConfig) :
    rawRuleStep Dmax r pairs targetRaw = true ↔
      ∃ j1 < pairs.length, ∃ j2 < pairs.length,
        j1 ≠ j2 ∧ (pairs.getD j1 (0, 0)).1 = p1 ∧ (pairs.getD j2 (0, 0)).1 = p2 ∧
        (∀ c ∈ r.guard, evalConstraintBool c (timeOfPairs pairs)
          (pairs.getD j1 (0, 0)).2 (pairs.getD j2 (0, 0)).2 = true) ∧
        deltaOfPairs Dmax (pairs.zipIdx.map fun x =>
          if decide (x.2 = j1) then (cr1.1, timeOfPairs pairs + cr1.2) else x.1) = targetRaw := by
  simp only [rawRuleStep, hc, hp, hcr, List.length_cons, List.length_nil, decide_eq_true_eq,
    show ¬ (1 = 0) by omega, and_false, and_self, ↓reduceIte, List.getD_cons_zero,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, and_assoc]

theorem rawRuleStep_eq_20 {Dmax : ℕ} {r : GroundRule} {p1 p2 : ℕ} {cr1 cr2 : ℕ × ℕ}
    (hc : r.consumed = [p1, p2]) (hp : r.preserved = []) (hcr : r.created = [cr1, cr2])
    (pairs : List (ℕ × ℕ)) (targetRaw : RawDeltaConfig) :
    rawRuleStep Dmax r pairs targetRaw = true ↔
      ∃ j1 < pairs.length, ∃ j2 < pairs.length,
        j1 ≠ j2 ∧ (pairs.getD j1 (0, 0)).1 = p1 ∧ (pairs.getD j2 (0, 0)).1 = p2 ∧
        (∀ c ∈ r.guard, evalConstraintBool c (timeOfPairs pairs)
          (pairs.getD j1 (0, 0)).2 (pairs.getD j2 (0, 0)).2 = true) ∧
        deltaOfPairs Dmax (pairs.zipIdx.map fun x =>
          if decide (x.2 = j1) then (cr1.1, timeOfPairs pairs + cr1.2)
          else if decide (x.2 = j2) then (cr2.1, timeOfPairs pairs + cr2.2)
          else x.1) = targetRaw := by
  simp only [rawRuleStep, hc, hp, hcr, List.length_cons, List.length_nil, decide_eq_true_eq,
    show ¬ (2 = 1) by omega, false_and, and_self, ↓reduceIte, List.getD_cons_zero,
    List.getD_cons_succ, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, and_assoc]

theorem tickPairs_eq_map (pairs : List (ℕ × ℕ)) :
    tickPairs pairs = pairs.map fun pt => if decide (pt.1 = 0) then (0, pt.2 + 1) else pt := rfl

theorem rawLazyStepWith_false_iff (inst : GroundPTSInstance) (W₁ W₂ : RawDeltaConfig) :
    rawLazyStepWith inst false W₁ W₂ = true ↔
      ∃ r ∈ inst.rules, rawRuleStep inst.Dmax r (realizePairs inst W₁) W₂ = true := by
  simp only [rawLazyStepWith, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]

theorem rawLazyStepWith_true_iff (inst : GroundPTSInstance) (W₁ W₂ : RawDeltaConfig) :
    rawLazyStepWith inst true W₁ W₂ = true ↔
      (inst.rules.any fun r => rawRuleEnabled r (realizePairs inst W₁)) = false ∧
      deltaOfPairs inst.Dmax (tickPairs (realizePairs inst W₁)) = W₂ := by
  simp only [rawLazyStepWith, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]

theorem rawLazyStep_eq_true_iff (inst : GroundPTSInstance) (W₁ W₂ : RawDeltaConfig) :
    rawLazyStep inst W₁ W₂ = true ↔
      rawLazyStepWith inst false W₁ W₂ = true ∨ rawLazyStepWith inst true W₁ W₂ = true := by
  simp only [rawLazyStep, Bool.or_eq_true]

/-! ### Shared Multiset, Guard, and Lookup Bridges -/

/-- Guard evaluation bridge when both time-variable slots lie in `{0, 1}`. -/
theorem evalConstraintBool_slot1_iff (c : TimeConstraint ℕ) (t0 t1 : ℕ)
    (hl : c.lhs ≤ 1) (hr : c.rhs ≤ 1) (τ : ℕ → ℕ) (h0 : τ 0 = t0) (h1 : τ 1 = t1) :
    evalConstraintBool c t0 t1 0 = true ↔ c.eval τ := by
  rw [evalConstraintBool_congr_slot2 c t0 t1 0 (τ 2) hl hr]
  exact evalConstraintBool_eq_true_iff c t0 t1 (τ 2) (by omega) (by omega) τ h0 h1 rfl

private theorem list_split_at_perm {α : Type} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.Perm (l[i] :: (l.take i ++ l.drop (i + 1))) := by
  have horig : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    have h := (List.take_append_drop i l).symm
    rwa [List.drop_eq_getElem_cons hi] at h
  conv_lhs => rw [horig]
  exact List.perm_middle

/-- Two-element multiset inclusion in `Multiset.ofList l` iff two distinct indices match. -/
theorem multiset_pair_le_ofList_iff {α : Type} (a b : α) (l : List α) :
    Multiset.ofList [a, b] ≤ Multiset.ofList l ↔
      ∃ i < l.length, ∃ j < l.length, i ≠ j ∧ l[i]? = some a ∧ l[j]? = some b := by
  have hpair_eq : (Multiset.ofList [a, b] : Multiset α) = {a} + {b} := by
    change (a ::ₘ b ::ₘ (0 : Multiset α)) = {a} + {b}
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_zero]
  rw [hpair_eq]
  constructor
  · intro hle
    have ha_mem : a ∈ l := Multiset.mem_coe.mp (Multiset.mem_of_le hle (by simp))
    rcases List.mem_iff_getElem.mp ha_mem with ⟨i, hi, hai⟩
    have hperm := list_split_at_perm l hi
    have hcoe : Multiset.ofList l = {a} + Multiset.ofList (l.take i ++ l.drop (i + 1)) := by
      have hc := Multiset.coe_eq_coe.mpr hperm
      rw [hc, hai]
      change (a ::ₘ Multiset.ofList _) = _
      rw [← Multiset.singleton_add]
    rw [hcoe] at hle
    have hb_mem : b ∈ l.take i ++ l.drop (i + 1) :=
      Multiset.mem_coe.mp (Multiset.singleton_le.mp ((add_le_add_iff_left _).mp hle))
    rcases List.mem_append.mp hb_mem with htake | hdrop
    · rcases List.mem_iff_getElem.mp htake with ⟨j, hj, hbj⟩
      have hji : j < i := by rw [List.length_take] at hj; omega
      have hjl : j < l.length := by omega
      rw [List.getElem_take] at hbj
      exact ⟨i, hi, j, hjl, by omega,
        by rw [List.getElem?_eq_getElem hi, hai], by rw [List.getElem?_eq_getElem hjl, hbj]⟩
    · rcases List.mem_iff_getElem.mp hdrop with ⟨k, hk, hbk⟩
      rw [List.length_drop] at hk
      have hjl : i + 1 + k < l.length := by omega
      rw [List.getElem_drop] at hbk
      exact ⟨i, hi, i + 1 + k, hjl, by omega,
        by rw [List.getElem?_eq_getElem hi, hai], by rw [List.getElem?_eq_getElem hjl, hbk]⟩
  · rintro ⟨i, hi, j, hj, hne, hai, hbj⟩
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hai
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hbj
    have hperm := list_split_at_perm l hi
    have hcoe : Multiset.ofList l = {a} + Multiset.ofList (l.take i ++ l.drop (i + 1)) := by
      have hc := Multiset.coe_eq_coe.mpr hperm
      rw [hc, hai]
      change (a ::ₘ Multiset.ofList _) = _
      rw [← Multiset.singleton_add]
    have hb_mem : b ∈ l.take i ++ l.drop (i + 1) := by
      rw [List.mem_append]
      by_cases hji : j < i
      · left
        have hj' : j < (l.take i).length := by rw [List.length_take]; omega
        have hg : (l.take i)[j]'hj' = b := by rw [List.getElem_take, hbj]
        rw [← hg]; exact List.getElem_mem hj'
      · right
        have hk : j - (i + 1) < (l.drop (i + 1)).length := by rw [List.length_drop]; omega
        have hg : (l.drop (i + 1))[j - (i + 1)]'hk = b := by
          rw [List.getElem_drop]
          have heq : i + 1 + (j - (i + 1)) = j := by omega
          simpa [heq] using hbj
        rw [← hg]; exact List.getElem_mem hk
    rw [hcoe]
    exact add_le_add le_rfl (Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hb_mem))

/-- Multiset identity for replacing one element at index `j` via `zipIdx.map`. -/
theorem list_replace_one_multiset {α : Type} (l : List α)
    {j : ℕ} (hj : j < l.length) (v : α) :
    Multiset.ofList (l.zipIdx.map fun x => if decide (x.2 = j) then v else x.1) + {l[j]} =
      Multiset.ofList l + {v} := by
  have h1 : (l.zipIdx.map fun x => if decide (x.2 = j) then v else x.1) = l.set j v := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < l.length := by simpa using hk2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_set]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [h1]
  have hperm : (l[j] :: l.set j v).Perm (v :: l) := by
    have hset : l.set j v = l.take j ++ v :: l.drop (j + 1) := List.set_eq_take_cons_drop v hj
    have horig : l = l.take j ++ l[j] :: l.drop (j + 1) := by
      have := (List.take_append_drop j l).symm
      rwa [List.drop_eq_getElem_cons hj] at this
    rw [hset]
    conv_rhs => rw [horig]
    have hA : (l[j] :: (l.take j ++ v :: l.drop (j + 1))).Perm
        (l.take j ++ l[j] :: v :: l.drop (j + 1)) := List.perm_middle.symm
    have hB : (v :: (l.take j ++ l[j] :: l.drop (j + 1))).Perm
        (l.take j ++ v :: l[j] :: l.drop (j + 1)) := List.perm_middle.symm
    exact hA.trans ((List.Perm.append_left _ (List.Perm.swap v l[j] _)).trans hB.symm)
  have hcoe : Multiset.ofList (l[j] :: l.set j v) = Multiset.ofList (v :: l) :=
    Multiset.coe_eq_coe.mpr hperm
  change (l[j] ::ₘ Multiset.ofList (l.set j v)) = (v ::ₘ Multiset.ofList l) at hcoe
  rw [← Multiset.singleton_add, ← Multiset.singleton_add] at hcoe
  simpa [add_comm] using hcoe

/-- Multiset identity for replacing two distinct indices `j1 ≠ j2` via `zipIdx.map`. -/
theorem list_replace_two_multiset {α : Type} (l : List α)
    {j1 j2 : ℕ} (hj1 : j1 < l.length) (hj2 : j2 < l.length) (hne : j1 ≠ j2) (v1 v2 : α) :
    Multiset.ofList (l.zipIdx.map fun x =>
      if decide (x.2 = j1) then v1 else if decide (x.2 = j2) then v2 else x.1) +
        ({l[j1]} + {l[j2]}) =
      Multiset.ofList l + ({v1} + {v2}) := by
  let l1 := l.zipIdx.map fun x => if decide (x.2 = j1) then v1 else x.1
  have hl1_len : l1.length = l.length := by simp [l1]
  have hl1_j2 : l1[j2]'(by rw [hl1_len]; exact hj2) = l[j2] := by
    simp [l1, Ne.symm hne]
  have h2_eq : (l.zipIdx.map fun x =>
      if decide (x.2 = j1) then v1 else if decide (x.2 = j2) then v2 else x.1) =
      (l1.zipIdx.map fun x => if decide (x.2 = j2) then v2 else x.1) := by
    apply List.ext_getElem (by simp [l1])
    intro k hk1 hk2
    have hk : k < l.length := by simpa using hk1
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, l1]
    by_cases h1 : k = j1
    · subst h1; simp [hne]
    · by_cases h2 : k = j2
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [h2_eq]
  have hstep1 := list_replace_one_multiset l hj1 v1
  have hstep2 := list_replace_one_multiset l1 (by rw [hl1_len]; exact hj2) v2
  rw [hl1_j2] at hstep2
  have hcalc : (Multiset.ofList (l1.zipIdx.map fun x => if decide (x.2 = j2) then v2 else x.1) +
      {l[j2]}) + {l[j1]} = (Multiset.ofList l1 + {v2}) + {l[j1]} :=
    congrArg (· + {l[j1]}) hstep2
  have hcalc2 : (Multiset.ofList l1 + {l[j1]}) + {v2} = (Multiset.ofList l + {v1}) + {v2} :=
    congrArg (· + {v2}) hstep1
  calc Multiset.ofList (l1.zipIdx.map fun x => if decide (x.2 = j2) then v2 else x.1) +
        ({l[j1]} + {l[j2]})
      = (Multiset.ofList (l1.zipIdx.map fun x => if decide (x.2 = j2) then v2 else x.1) +
          {l[j2]}) + {l[j1]} := by rw [add_comm ({l[j1]} : Multiset α), add_assoc]
    _ = (Multiset.ofList l1 + {l[j1]}) + {v2} := by
        rw [hcalc, add_assoc, add_comm ({v2} : Multiset α), ← add_assoc]
    _ = Multiset.ofList l + ({v1} + {v2}) := by rw [hcalc2, add_assoc]

/-- `timeOfPairs` on `realizePairs inst W` recovers `(realizeRawDelta inst W hW).globalTime`. -/
theorem timeOfPairs_realizePairs (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) :
    timeOfPairs (realizePairs inst W) = (realizeRawDelta inst W hW).globalTime := by
  have hW' := rawValid_iff.mp hW
  obtain ⟨hiT_lt, hget_iT, huniq0⟩ := unique_zero_idx hW'.2.2.2.1
  unfold timeOfPairs
  cases hfind : (realizePairs inst W).find? (fun pt => decide (pt.1 = 0)) with
  | none =>
    exfalso
    have hmem : (0, (realizeRawDelta inst W hW).globalTime) ∈ realizePairs inst W := by
      rw [mem_realizePairs_iff]
      exact ⟨W.1.idxOf 0, hiT_lt, by
        simp only [realizeRawDelta, list_getD_eq_getElem _ _ hiT_lt, hget_iT]⟩
    have hfalse := List.find?_eq_none.mp hfind _ hmem
    simp at hfalse
  | some pt =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hp0 : pt.1 = 0 :=
      of_decide_eq_true (List.find?_some (p := fun pt : ℕ × ℕ => decide (pt.1 = 0)) hfind)
    rcases (mem_realizePairs_iff inst W pt).mp hmem with ⟨k, hk, rfl⟩
    dsimp only at hp0
    rw [list_getD_eq_getElem _ _ hk] at hp0
    have hki : k = W.1.idxOf 0 := (huniq0 k hk).mp hp0
    subst hki
    rfl

/-- Single non-`Time` fact membership in `(realizeRawDelta inst W hW).body`. -/
theorem pairs_lookup_iff (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ inst.numPreds) (t : ℕ) :
    (⟨groundFactMk inst.numPreds ⟨p, by omega⟩, t⟩ :
        TimestampedFact (GroundFact (GroundSig inst.numPreds))) ∈
        (realizeRawDelta inst W hW).body ↔
      ∃ j < (realizePairs inst W).length,
        (realizePairs inst W)[j]? = some (p, t) := by
  have hprops := realizeRawDelta_props inst W hW
  have hp_bd : ∀ q ∈ W.1, q ≤ inst.numPreds := (rawValid_iff.mp hW).2.2.1
  let tf : TimestampedFact (GroundFact (GroundSig inst.numPreds)) :=
    ⟨groundFactMk inst.numPreds ⟨p, by omega⟩, t⟩
  have hne0 : tf ≠ ⟨GroundFact.time (GroundSig inst.numPreds),
      (realizeRawDelta inst W hW).globalTime⟩ := by
    intro h
    have := congrArg (fun x => x.fact.pred.val) h
    simp [tf] at this
    omega
  have hmem_iff : tf ∈ (realizeRawDelta inst W hW).body ↔
      tf ∈ (realizeRawDelta inst W hW).toMultiset := by
    constructor
    · intro hm; exact ((realizeRawDelta inst W hW).mem_toMultiset_iff tf).mpr (Or.inr hm)
    · intro hm
      rcases ((realizeRawDelta inst W hW).mem_toMultiset_iff tf).mp hm with heq | hb
      · exact False.elim (hne0 heq)
      · exact hb
  change tf ∈ (realizeRawDelta inst W hW).body ↔ _
  rw [hmem_iff, ← hprops.2.2.2, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro ⟨pt, hpt, heq⟩
    rcases List.mem_iff_getElem.mp hpt with ⟨j, hj, rfl⟩
    have hq_bd : ((realizePairs inst W)[j]'hj).1 ≤ inst.numPreds := by
      have hj' : j < W.1.length := by simpa using hj
      rw [getElem_realizePairs, list_getD_eq_getElem _ _ hj']
      exact hp_bd _ (List.getElem_mem hj')
    have hp_eq : ((realizePairs inst W)[j]'hj).1 = p := by
      have := congrArg (fun x => x.fact.pred.val) heq
      simpa [tf, hq_bd] using this
    have ht_eq : ((realizePairs inst W)[j]'hj).2 = t := congrArg TimestampedFact.time heq
    exact ⟨j, hj, by rw [List.getElem?_eq_getElem hj]; exact congrArg some (Prod.ext hp_eq ht_eq)⟩
  · rintro ⟨j, hj, hget⟩
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hget
    refine ⟨(p, t), hget ▸ List.getElem_mem hj, ?_⟩
    simp [tf, hp2]

/-- Two non-`Time` facts multiset inclusion in `(realizeRawDelta inst W hW).body`. -/
theorem pairs_two_le_iff (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) {p1 p2 : ℕ}
    (hp1a : 1 ≤ p1) (hp1b : p1 ≤ inst.numPreds) (hp2a : 1 ≤ p2) (hp2b : p2 ≤ inst.numPreds)
    (t1 t2 : ℕ) :
    Multiset.ofList [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩,
        ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, t2⟩] ≤ (realizeRawDelta inst W hW).body ↔
      ∃ j1 < (realizePairs inst W).length, ∃ j2 < (realizePairs inst W).length,
        j1 ≠ j2 ∧ (realizePairs inst W)[j1]? = some (p1, t1) ∧
          (realizePairs inst W)[j2]? = some (p2, t2) := by
  have hprops := realizeRawDelta_props inst W hW
  have hp_bd : ∀ q ∈ W.1, q ≤ inst.numPreds := (rawValid_iff.mp hW).2.2.1
  let tf1 : TimestampedFact (GroundFact (GroundSig inst.numPreds)) :=
    ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩
  let tf2 : TimestampedFact (GroundFact (GroundSig inst.numPreds)) :=
    ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, t2⟩
  let toTF : ℕ × ℕ → TimestampedFact (GroundFact (GroundSig inst.numPreds)) := fun pt =>
    ⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
      by split_ifs <;> omega⟩, pt.2⟩
  have htoTF_eq : ∀ {j} (hj : j < (realizePairs inst W).length) {p t}
      (hp : p ≤ inst.numPreds),
      (toTF ((realizePairs inst W)[j]'hj) = ⟨groundFactMk inst.numPreds ⟨p, by omega⟩, t⟩ ↔
        (realizePairs inst W)[j]'hj = (p, t)) := by
    intro j hj p t hp
    have hq_bd : ((realizePairs inst W)[j]'hj).1 ≤ inst.numPreds := by
      have hj' : j < W.1.length := by simpa using hj
      rw [getElem_realizePairs, list_getD_eq_getElem _ _ hj']
      exact hp_bd _ (List.getElem_mem hj')
    constructor
    · intro h
      have h1 := congrArg (fun x => x.fact.pred.val) h
      have h2 := congrArg TimestampedFact.time h
      simp only [toTF, groundFactMk_pred, hq_bd, ↓reduceIte] at h1 h2
      exact Prod.ext h1 h2
    · intro h; rw [h]; simp [toTF, hp]
  have hle_toMultiset :
      Multiset.ofList [tf1, tf2] ≤ (realizeRawDelta inst W hW).body ↔
      Multiset.ofList [tf1, tf2] ≤ (realizeRawDelta inst W hW).toMultiset := by
    rw [Configuration.toMultiset_eq_singleton_add]
    constructor
    · intro h; exact h.trans (Multiset.le_add_left _ _)
    · intro h
      classical
      have hdisj : ∀ x ∈ Multiset.ofList [tf1, tf2],
          x ≠ ⟨GroundFact.time (GroundSig inst.numPreds),
            (realizeRawDelta inst W hW).globalTime⟩ := by
        intro x hx heq
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;>
        · have := congrArg (fun y => y.fact.pred.val) heq
          simp [tf1, tf2] at this
          omega
      rw [Multiset.le_iff_count] at h ⊢
      intro x
      have hc := h x
      rw [Multiset.count_add] at hc
      by_cases hx : x ∈ Multiset.ofList [tf1, tf2]
      · have h0 : Multiset.count x {⟨GroundFact.time (GroundSig inst.numPreds),
            (realizeRawDelta inst W hW).globalTime⟩} = 0 :=
          Multiset.count_eq_zero.mpr (by simpa using hdisj x hx)
        omega
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  change Multiset.ofList [tf1, tf2] ≤ (realizeRawDelta inst W hW).body ↔ _
  rw [hle_toMultiset, ← hprops.2.2.2, multiset_pair_le_ofList_iff]
  constructor
  · rintro ⟨j1, hj1, j2, hj2, hne, h1, h2⟩
    rw [List.length_map] at hj1 hj2
    rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj1), List.getElem_map,
      Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj2), List.getElem_map,
      Option.some.injEq] at h2
    exact ⟨j1, hj1, j2, hj2, hne,
      by rw [List.getElem?_eq_getElem hj1, (htoTF_eq hj1 hp1b).mp h1],
      by rw [List.getElem?_eq_getElem hj2, (htoTF_eq hj2 hp2b).mp h2]⟩
  · rintro ⟨j1, hj1, j2, hj2, hne, h1, h2⟩
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at h2
    refine ⟨j1, by rw [List.length_map]; exact hj1, j2, by rw [List.length_map]; exact hj2, hne,
      ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj1), List.getElem_map]
      simp [tf1, h1, hp1b]
    · rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj2), List.getElem_map]
      simp [tf2, h2, hp2b]

/-! ### Soundness & Completeness of `rawCritical` -/

private def CritPatMatches {sig : TypedSignature} (cp : CriticalPattern sig)
    (S : Configuration sig) : Prop :=
  ∃ (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ),
    (∀ i, GroundTerm.WellTyped sig (σ i) (cp.varSort i)) ∧
    (∀ c ∈ cp.guard, c.eval τ) ∧
    Multiset.ofList (InstantaneousRule.instPre σ τ cp.facts) ≤ S.toMultiset

private theorem ofList_cons_eq_singleton_add {α : Type} (a : α) (l : List α) :
    Multiset.ofList (a :: l) = {a} + Multiset.ofList l :=
  (Multiset.singleton_add a (Multiset.ofList l)).symm

private theorem ofList_two_eq_singleton_add {α : Type} (a b : α) :
    Multiset.ofList [a, b] = {a} + {b} := by
  rw [ofList_cons_eq_singleton_add, Multiset.coe_singleton]

private theorem rawCritPat_iff {inst : GroundPTSInstance} {W : RawDeltaConfig}
    (hW : rawValid inst W = true) {pat : GroundCritPattern}
    (hp : pat.isValid inst.numPreds inst.Dmax = true) :
    rawCritPat pat (realizePairs inst W) = true ↔
      CritPatMatches (pat.toCritPattern inst.numPreds inst.Dmax hp)
        (realizeRawDelta inst W hW) := by
  have hp' := GroundCritPattern.isValid_iff.mp hp
  have hlen : pat.preds.length ≤ 2 := hp'.1
  have hp_bd : ∀ p ∈ pat.preds, 1 ≤ p ∧ p ≤ inst.numPreds := hp'.2.1
  have hg_bd : ∀ c ∈ pat.guard, c.lhs ≤ pat.preds.length ∧ c.rhs ≤ pat.preds.length := fun c hc =>
    ⟨(hp'.2.2 c hc).2.1, (hp'.2.2 c hc).2.2.1⟩
  let S := realizeRawDelta inst W hW
  have htT : timeOfPairs (realizePairs inst W) = S.globalTime :=
    timeOfPairs_realizePairs inst W hW
  have htime_le : ∀ (m : Multiset (TimestampedFact (GroundFact (GroundSig inst.numPreds)))),
      (∀ x ∈ m, x.fact.pred ≠ (GroundSig inst.numPreds).timePred) →
      ∀ t0,
        (if pat.useTime then
          ({⟨GroundFact.time (GroundSig inst.numPreds), t0⟩} + m ≤ S.toMultiset)
         else m ≤ S.toMultiset) ↔
        ((pat.useTime = true → t0 = S.globalTime) ∧ m ≤ S.body) := by
    intro m hm t0
    cases htu : pat.useTime
    · simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, true_and]
      rw [Configuration.toMultiset_eq_singleton_add]
      constructor
      · intro h
        classical
        rw [Multiset.le_iff_count] at h ⊢
        intro x
        have hc := h x
        rw [Multiset.count_add] at hc
        by_cases hx : x ∈ m
        · have hne : x ≠ ⟨GroundFact.time (GroundSig inst.numPreds), S.globalTime⟩ := fun heq =>
            hm x hx (congrArg (fun y => y.fact.pred) heq)
          have h0 : Multiset.count x {⟨GroundFact.time (GroundSig inst.numPreds),
              S.globalTime⟩} = 0 := Multiset.count_eq_zero.mpr (by simpa using hne)
          omega
        · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
      · intro h; exact h.trans (Multiset.le_add_left _ _)
    · simp only [↓reduceIte, true_implies]
      rw [Configuration.toMultiset_eq_singleton_add]
      constructor
      · intro h
        have hmem : ⟨GroundFact.time (GroundSig inst.numPreds), t0⟩ ∈ S.toMultiset := by
          rw [Configuration.toMultiset_eq_singleton_add]
          exact Multiset.mem_of_le h (by simp)
        rcases (S.mem_toMultiset_iff _).mp hmem with heq | hbody
        · have ht0 : t0 = S.globalTime := congrArg TimestampedFact.time heq
          subst ht0
          exact ⟨rfl, (add_le_add_iff_left _).mp h⟩
        · exact False.elim (S.body_nonTime _ hbody rfl)
      · rintro ⟨rfl, hle⟩
        exact add_le_add le_rfl hle
  cases hpreds : pat.preds with
  | nil =>
    simp only [rawCritPat, hpreds, List.length_nil, decide_true, ↓reduceIte, List.all_eq_true, htT]
    constructor
    · intro hguard
      refine ⟨fun _ => groundDummyTerm, fun _ => S.globalTime,
        fun _ => groundDummyTerm_wellTyped _, ?_, ?_⟩
      · intro c hc
        have hcb := hg_bd c hc
        rw [hpreds, List.length_nil] at hcb
        exact (evalConstraintBool_slot1_iff c S.globalTime S.globalTime (by omega) (by omega)
          (fun _ => S.globalTime) rfl rfl).mp (by
            rw [evalConstraintBool_congr_slot0 c S.globalTime S.globalTime 0 0 0
              (by omega) (by omega)]
            exact hguard c hc)
      · simp only [GroundCritPattern.toCritPattern_facts, hpreds, List.zipIdx_nil, List.map_nil]
        cases pat.useTime
        · simp only [Bool.false_eq_true, ↓reduceIte, InstantaneousRule.instPre_nil,
          Multiset.coe_nil]
          exact Multiset.zero_le _
        · rw [Configuration.toMultiset_eq_singleton_add]
          simp only [↓reduceIte, InstantaneousRule.instPre_cons, InstantaneousRule.instPre_nil,
            groundPatMk_subst, groundFact_time_eq_mk, Multiset.coe_singleton]
          exact Multiset.le_add_right _ _
    · rintro ⟨_, τ, -, hguard, hsub⟩ c hc
      have hcb := hg_bd c hc
      rw [hpreds, List.length_nil] at hcb
      have h0 : τ 0 = S.globalTime := by
        have htu : pat.useTime = true := by
          rcases (hp'.2.2 c hc).1 with h | h
          · exact h
          · omega
        simp only [GroundCritPattern.toCritPattern_facts, hpreds, htu, ↓reduceIte, List.zipIdx_nil,
          List.map_nil, InstantaneousRule.instPre_cons, InstantaneousRule.instPre_nil,
          groundPatMk_subst] at hsub
        have hmem : ⟨GroundFact.time (GroundSig inst.numPreds), τ 0⟩ ∈ S.toMultiset :=
          Multiset.mem_of_le hsub (by
            rw [groundFact_time_eq_mk, Multiset.coe_singleton]
            exact Multiset.mem_singleton_self _)
        rcases (S.mem_toMultiset_iff _).mp hmem with heq | hb
        · exact congrArg TimestampedFact.time heq
        · exact False.elim (S.body_nonTime _ hb rfl)
      have hev := (evalConstraintBool_slot1_iff c S.globalTime (τ 1)
        (by omega) (by omega) τ h0 rfl).mpr (hguard c hc)
      rwa [evalConstraintBool_congr_slot0 c S.globalTime (τ 1) 0 0 0 (by omega) (by omega)] at hev
  | cons p1 rest1 =>
    cases rest1 with
    | nil =>
      have hp1 := hp_bd p1 (by simp [hpreds])
      simp only [rawCritPat, hpreds, List.length_cons, List.length_nil, decide_eq_true_eq,
        show ¬ (1 = 0) by omega, ↓reduceIte, List.getD_cons_zero, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, List.all_eq_true, htT]
      constructor
      · rintro ⟨j1, hj1, he1p, hguard⟩
        rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
        let t1 := ((realizePairs inst W)[j1]'hj1).2
        let τ : ℕ → ℕ := fun k => if k = 0 then S.globalTime else t1
        refine ⟨fun _ => groundDummyTerm, τ, fun _ => groundDummyTerm_wellTyped _, ?_, ?_⟩
        · intro c hc
          have hcb := hg_bd c hc
          rw [hpreds] at hcb
          exact (evalConstraintBool_slot1_iff c S.globalTime t1 (by simpa using hcb.1)
            (by simpa using hcb.2) τ rfl rfl).mp (hguard c hc)
        · have hmem1 : ⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩ ∈ S.body :=
            (pairs_lookup_iff inst W hW hp1.1 hp1.2 t1).mpr
              ⟨j1, hj1, by
                rw [List.getElem?_eq_getElem hj1]
                exact congrArg some (Prod.ext he1p rfl)⟩
          have hle1 : ({⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩} : Multiset _) ≤ S.body :=
            Multiset.singleton_le.mpr hmem1
          have hgoal := (htime_le {⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩} (by
            intro x hx heq
            rw [Multiset.mem_singleton] at hx
            rw [hx] at heq
            have hv := congrArg Fin.val heq
            simp only [groundFactMk_pred, GroundSig_timePred] at hv
            omega) S.globalTime).mpr ⟨fun _ => rfl, hle1⟩
          cases htu : pat.useTime
          · simp only [htu, Bool.false_eq_true, ↓reduceIte] at hgoal
            simpa [hpreds, htu, hp1.2, τ] using hgoal
          · simp only [htu, ↓reduceIte] at hgoal
            rw [← ofList_two_eq_singleton_add, groundFact_time_eq_mk] at hgoal
            simpa [hpreds, htu, hp1.2, τ] using hgoal
      · rintro ⟨_, τ, -, hguard, hsub⟩
        have hm := (htime_le {⟨groundFactMk inst.numPreds ⟨p1, Nat.lt_succ_of_le hp1.2⟩, τ 1⟩} (by
          intro x hx heq
          rw [Multiset.mem_singleton] at hx
          rw [hx] at heq
          have hv := congrArg Fin.val heq
          simp only [groundFactMk_pred, GroundSig_timePred] at hv
          omega) (τ 0)).mp (by
            cases htu : pat.useTime
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simpa [hpreds, htu, hp1.2] using hsub
            · simp only [↓reduceIte]
              rw [← ofList_two_eq_singleton_add, groundFact_time_eq_mk]
              simpa [hpreds, htu, hp1.2] using hsub)
        obtain ⟨j1, hj1, hget1⟩ := (pairs_lookup_iff inst W hW hp1.1 hp1.2 (τ 1)).mp
          (Multiset.singleton_le.mp hm.2)
        rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hget1
        refine ⟨j1, hj1, ?_, fun c hc => ?_⟩
        · rw [list_getD_eq_getElem _ _ hj1, hget1]
        · rw [list_getD_eq_getElem _ _ hj1, hget1]
          have hcb := hg_bd c hc
          rw [hpreds] at hcb
          have h0 : c.lhs = 0 ∨ c.rhs = 0 → τ 0 = S.globalTime := by
            intro hzero
            have htu : pat.useTime = true := by
              rcases (hp'.2.2 c hc).1 with h | h
              · exact h
              · omega
            exact hm.1 htu
          have hτ' : c.eval (fun k => if k = 0 then S.globalTime else τ k) := by
            rw [← TimeConstraint.eval_congr (τ₁ := τ)]
            · exact hguard c hc
            · by_cases h : c.lhs = 0 <;> simp [h, h0]
            · by_cases h : c.rhs = 0 <;> simp [h, h0]
          exact (evalConstraintBool_slot1_iff c S.globalTime (τ 1)
            (by simpa using hcb.1) (by simpa using hcb.2)
            (fun k => if k = 0 then S.globalTime else τ k) rfl rfl).mpr hτ'
    | cons p2 rest2 =>
      cases rest2 with
      | cons _ _ => simp [hpreds] at hlen
      | nil =>
        have hp1 := hp_bd p1 (by simp [hpreds])
        have hp2 := hp_bd p2 (by simp [hpreds])
        simp only [rawCritPat, hpreds, List.length_cons, List.length_nil, decide_eq_true_eq,
          show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte,
          List.getD_cons_zero, List.getD_cons_succ, List.any_eq_true, List.mem_range,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, htT]
        constructor
        · rintro ⟨j1, hj1, j2, hj2, ⟨⟨⟨hne, he1p⟩, he2p⟩, hguard⟩⟩
          rw [list_getD_eq_getElem _ _ hj1] at he1p hguard
          rw [list_getD_eq_getElem _ _ hj2] at he2p hguard
          let t1 := ((realizePairs inst W)[j1]'hj1).2
          let t2 := ((realizePairs inst W)[j2]'hj2).2
          let τ : ℕ → ℕ := fun k => if k = 0 then S.globalTime else if k = 1 then t1 else t2
          refine ⟨fun _ => groundDummyTerm, τ, fun _ => groundDummyTerm_wellTyped _, ?_, ?_⟩
          · intro c hc
            have hcb := hg_bd c hc
            rw [hpreds] at hcb
            exact (evalConstraintBool_eq_true_iff c S.globalTime t1 t2 (by simpa using hcb.1)
              (by simpa using hcb.2) τ rfl rfl rfl).mp (hguard c hc)
          · have hle2 : Multiset.ofList
                [⟨groundFactMk inst.numPreds ⟨p1, by omega⟩, t1⟩,
                 ⟨groundFactMk inst.numPreds ⟨p2, by omega⟩, t2⟩] ≤ S.body :=
              (pairs_two_le_iff inst W hW hp1.1 hp1.2 hp2.1 hp2.2 t1 t2).mpr
                ⟨j1, hj1, j2, hj2, hne,
                  by rw [List.getElem?_eq_getElem hj1]; exact congrArg some (Prod.ext he1p rfl),
                  by rw [List.getElem?_eq_getElem hj2]; exact congrArg some (Prod.ext he2p rfl)⟩
            have hgoal := (htime_le _ (by
              intro x hx heq
              simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;>
              · have hv := congrArg Fin.val heq
                simp only [groundFactMk_pred, GroundSig_timePred] at hv
                omega) S.globalTime).mpr ⟨fun _ => rfl, hle2⟩
            cases htu : pat.useTime
            · simp only [htu, Bool.false_eq_true, ↓reduceIte] at hgoal
              simpa [hpreds, htu, hp1.2, hp2.2, τ] using hgoal
            · simp only [htu, ↓reduceIte] at hgoal
              rw [← ofList_cons_eq_singleton_add, groundFact_time_eq_mk] at hgoal
              simpa [hpreds, htu, hp1.2, hp2.2, τ] using hgoal
        · rintro ⟨_, τ, -, hguard, hsub⟩
          have hm := (htime_le (Multiset.ofList
              [⟨groundFactMk inst.numPreds ⟨p1, Nat.lt_succ_of_le hp1.2⟩, τ 1⟩,
               ⟨groundFactMk inst.numPreds ⟨p2, Nat.lt_succ_of_le hp2.2⟩, τ 2⟩]) (by
            intro x hx heq
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;>
            · have hv := congrArg Fin.val heq
              simp only [groundFactMk_pred, GroundSig_timePred] at hv
              omega) (τ 0)).mp (by
                cases htu : pat.useTime
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  simpa [hpreds, htu, hp1.2, hp2.2] using hsub
                · simp only [↓reduceIte]
                  rw [← ofList_cons_eq_singleton_add, groundFact_time_eq_mk]
                  simpa [hpreds, htu, hp1.2, hp2.2] using hsub)
          obtain ⟨j1, hj1, j2, hj2, hne, h1, h2⟩ :=
            (pairs_two_le_iff inst W hW hp1.1 hp1.2 hp2.1 hp2.2 (τ 1) (τ 2)).mp hm.2
          rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at h1
          rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at h2
          refine ⟨j1, hj1, j2, hj2, ⟨⟨⟨hne, ?_⟩, ?_⟩, fun c hc => ?_⟩⟩
          · rw [list_getD_eq_getElem _ _ hj1, h1]
          · rw [list_getD_eq_getElem _ _ hj2, h2]
          · rw [list_getD_eq_getElem _ _ hj1, list_getD_eq_getElem _ _ hj2, h1, h2]
            have hcb := hg_bd c hc
            rw [hpreds] at hcb
            have h0 : c.lhs = 0 ∨ c.rhs = 0 → τ 0 = S.globalTime := by
              intro hzero
              have htu : pat.useTime = true := by
                rcases (hp'.2.2 c hc).1 with h | h
                · exact h
                · omega
              exact hm.1 htu
            have hτ' : c.eval (fun k => if k = 0 then S.globalTime else τ k) := by
              rw [← TimeConstraint.eval_congr (τ₁ := τ)]
              · exact hguard c hc
              · by_cases h : c.lhs = 0 <;> simp [h, h0]
              · by_cases h : c.rhs = 0 <;> simp [h, h0]
            exact (evalConstraintBool_eq_true_iff c S.globalTime (τ 1) (τ 2)
              (by simpa using hcb.1) (by simpa using hcb.2)
              (fun k => if k = 0 then S.globalTime else τ k) rfl rfl rfl).mpr hτ'

/-- Soundness and completeness of `rawCritical` against `DeltaCritical`. -/
theorem rawCritical_iff {inst : GroundPTSInstance} (hval : inst.isValid = true)
    {W : RawDeltaConfig} (hW : rawValid inst W = true) :
    rawCritical inst W = true ↔
      DeltaCritical inst.toCriticalSpec inst.Dmax (ofRawDelta inst W hW) := by
  have hprops := realizeRawDelta_props inst W hW
  rw [← hprops.2.2.1, deltaCritical_toDeltaConfig_iff inst.toCriticalSpec_offsetsBounded hprops.1]
  have hval' := GroundPTSInstance.isValid_iff.mp hval
  rw [CriticalSpec.isCritical_iff]
  simp only [rawCritical, List.any_eq_true, GroundPTSInstance.toCriticalSpec_patterns,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨pat, hpat, hmatch⟩
    have hp := hval'.2.2 pat hpat
    exact ⟨pat.toCritPattern inst.numPreds inst.Dmax hp, ⟨pat, hpat, hp, rfl⟩,
      (rawCritPat_iff hW hp).mp hmatch⟩
  · rintro ⟨_, ⟨pat, hpat, hp, rfl⟩, hmatch⟩
    exact ⟨pat, hpat, (rawCritPat_iff hW hp).mpr hmatch⟩

end Papers.arxiv_1606_07886
