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

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_1606_07886.DeltaConfig
import Mathlib.Data.List.Perm.Basic

/-!
# Bisimulation Between Concrete Configurations and Delta-Configurations

This module completes the proof of Theorem (`thm:delta configurations`, Appendix A,
`main.tex:1058-1109`) of Kanovich et al. (`arXiv:1606.07886`): `δ`-configuration equivalence
`≡_{Dmax}` preserves instantaneous actions and lazy time sampling on future-bounded configurations,
forms a strong bisimulation (`Cslib.LTS.IsHomBisimulation`), and induces a sound and complete
abstraction between concrete compliant lazy traces and compliant lazy traces over
`δ`-configurations.

## Main definitions

* `Papers.arxiv_1606_07886.lazyFutureBoundedLTS`: lazy-time-sampling `Cslib.LTS` on
  future-bounded configurations, labelled by `isTick : Bool`.
* `Papers.arxiv_1606_07886.DeltaCritical`, `Papers.arxiv_1606_07886.DeltaLazyStepWith`,
  `Papers.arxiv_1606_07886.DeltaLazyStep`: quotient criticality and lazy-step relations on
  `δ`-configurations.
* `Papers.arxiv_1606_07886.FiniteDeltaTrace`, `Papers.arxiv_1606_07886.InfDeltaTrace`:
  finite and infinite lazy traces over `δ`-configurations.

## Main results

* `Papers.arxiv_1606_07886.deltaEquiv_instStep`,
  `Papers.arxiv_1606_07886.deltaEquiv_someInstEnabled_iff`,
  `Papers.arxiv_1606_07886.deltaEquiv_lazyStep`: preservation of instantaneous rule applications
  and lazy-time-sampling steps under `≡_{Dmax}`.
* `Papers.arxiv_1606_07886.deltaEquiv_isHomBisimulation`: strong bisimulation result in
  `Cslib.LTS.IsHomBisimulation` (`thm:delta configurations`).
* `Papers.arxiv_1606_07886.compliant_finiteTrace_iff_deltaTrace`,
  `Papers.arxiv_1606_07886.compliant_infTrace_iff_deltaTrace`,
  `Papers.arxiv_1606_07886.critical_reachable_iff_delta`: soundness and completeness of the
  `δ`-configuration abstraction for finite traces, infinite traces, and reachability.
-/

public section

namespace Papers.arxiv_1606_07886

private theorem truncDiff_shift_add {Dmax t₁ t₂ T₁ T₂ D : ℕ}
    (_hD : D ≤ Dmax) (hfut : t₁ ≤ T₁ + Dmax)
    (hle : t₁ ≤ T₁ ↔ t₂ ≤ T₂) (hge : T₁ ≤ t₁ ↔ T₂ ≤ t₂)
    (htd_le : t₁ ≤ T₁ → TruncDiff.ofNatSub Dmax t₁ T₁ = TruncDiff.ofNatSub Dmax t₂ T₂)
    (htd_ge : T₁ ≤ t₁ → TruncDiff.ofNatSub Dmax T₁ t₁ = TruncDiff.ofNatSub Dmax T₂ t₂) :
    (t₁ ≤ T₁ + D ↔ t₂ ≤ T₂ + D) ∧
    (T₁ + D ≤ t₁ ↔ T₂ + D ≤ t₂) ∧
    (t₁ ≤ T₁ + D → TruncDiff.ofNatSub Dmax t₁ (T₁ + D) = TruncDiff.ofNatSub Dmax t₂ (T₂ + D)) ∧
    (T₁ + D ≤ t₁ → TruncDiff.ofNatSub Dmax (T₁ + D) t₁ = TruncDiff.ofNatSub Dmax (T₂ + D) t₂) := by
  by_cases hpast : t₁ ≤ T₁
  · have hpast2 : t₂ ≤ T₂ := hle.mp hpast
    have htd0 := htd_le hpast
    have hsub_le_iff : TruncDiff.ofNatSub Dmax t₁ (T₁ + D) =
        TruncDiff.ofNatSub Dmax t₂ (T₂ + D) := by
      by_cases ha : T₁ - t₁ ≤ Dmax <;> by_cases hb : T₂ - t₂ ≤ Dmax
      · rw [TruncDiff.ofNatSub_of_le ha, TruncDiff.ofNatSub_of_le hb] at htd0
        injection htd0 with hf
        have hv : T₁ - t₁ = T₂ - t₂ := congrArg Fin.val hf
        exact TruncDiff.ofNatSub_eq_of_sub_eq (by omega)
      · rw [TruncDiff.ofNatSub_of_le ha, TruncDiff.ofNatSub_of_gt hb] at htd0; cases htd0
      · rw [TruncDiff.ofNatSub_of_gt ha, TruncDiff.ofNatSub_of_le hb] at htd0; cases htd0
      · rw [TruncDiff.ofNatSub_of_gt (by omega), TruncDiff.ofNatSub_of_gt (by omega)]
    have heq_iff : t₁ = T₁ ↔ t₂ = T₂ := by
      rw [← TruncDiff.ofNatSub_eq_zero_iff (Dmax := Dmax) hpast,
        ← TruncDiff.ofNatSub_eq_zero_iff (Dmax := Dmax) hpast2, htd0]
    have hge_iff : T₁ + D ≤ t₁ ↔ T₂ + D ≤ t₂ := by omega
    refine ⟨by omega, hge_iff, fun _ => hsub_le_iff, fun hge' => ?_⟩
    have hge2 := hge_iff.mp hge'
    have he1 : t₁ = T₁ + D := by omega
    have he2 : t₂ = T₂ + D := by omega
    rw [he1, he2, TruncDiff.ofNatSub_self, TruncDiff.ofNatSub_self]
  · have hgt1 : T₁ ≤ t₁ := by omega
    have hgt2 : T₂ ≤ t₂ := hge.mp hgt1
    have hsub_le1 : t₁ - T₁ ≤ Dmax := by omega
    have hsub_eq := TruncDiff.sub_eq_of_ofNatSub_eq hsub_le1 (htd_ge hgt1)
    refine ⟨by omega, by omega,
      fun hle' => TruncDiff.ofNatSub_eq_of_sub_eq (by omega),
      fun hge' => TruncDiff.ofNatSub_eq_of_sub_eq (by omega)⟩

/-- Equivalent configurations preserve instantaneous rule applications when the source is
future-bounded, mapping to equivalent successor configurations (Appendix A, `main.tex:1094-1100`).
-/
theorem deltaEquiv_instStep {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {r : InstantaneousRule sig} (hr : r.OffsetsBounded Dmax)
    {S₁ S₂ S₁' : Configuration sig}
    (hfb₁ : S₁.FutureBounded Dmax)
    (heq : DeltaEquiv Dmax S₁ S₂) (hap : r.AppliesTo S₁ S₁') :
    ∃ S₂', r.AppliesTo S₂ S₂' ∧ DeltaEquiv Dmax S₁' S₂' := by
  obtain ⟨σ, τ₁, rest₁, hσ, hT₁, hguard₁, hpres₁, hbody₁, hT₁', hbody₁'⟩ := hap
  obtain ⟨hlen, hfact, hle, htd⟩ := deltaEquiv_sorted_props heq
  obtain ⟨rest₁', hrest₁⟩ := Multiset.le_iff_exists_add.mp hpres₁
  let targetList := [⟨GroundFact.time sig, S₁.globalTime⟩] ++
    InstantaneousRule.instPre σ τ₁ r.consumed ++
    InstantaneousRule.instPre σ τ₁ r.preserved
  have hcons_add : ∀ (x : TimestampedFact (GroundFact sig))
      (l : List (TimestampedFact (GroundFact sig))),
      Multiset.ofList (x :: l) = {x} + Multiset.ofList l :=
    fun x l => (Multiset.singleton_add x (Multiset.ofList l)).symm
  have hS₁_split : Multiset.ofList targetList ≤ Multiset.ofList (sortedFacts S₁) := by
    rw [sortedFacts_coe S₁, Configuration.toMultiset_eq_singleton_add, hbody₁, hrest₁]
    have hcoe : Multiset.ofList targetList =
        ({⟨GroundFact.time sig, S₁.globalTime⟩} : Multiset _) +
          (Multiset.ofList (InstantaneousRule.instPre σ τ₁ r.consumed) +
            Multiset.ofList (InstantaneousRule.instPre σ τ₁ r.preserved)) := by
      simp only [targetList, ← Multiset.coe_add, add_assoc]
      rfl
    rw [hcoe]
    have hre : (({⟨GroundFact.time sig, S₁.globalTime⟩} : Multiset _) +
        (Multiset.ofList (InstantaneousRule.instPre σ τ₁ r.consumed) +
          Multiset.ofList (InstantaneousRule.instPre σ τ₁ r.preserved))) + rest₁' =
      ({⟨GroundFact.time sig, S₁.globalTime⟩} : Multiset _) +
        (Multiset.ofList (InstantaneousRule.instPre σ τ₁ r.consumed) +
          (Multiset.ofList (InstantaneousRule.instPre σ τ₁ r.preserved) + rest₁')) := by
      rw [add_assoc, add_assoc]
    rw [← hre]
    exact Multiset.le_add_right _ _
  obtain ⟨matched, rem, hmlen, hperm, hmatch⟩ :=
    exists_match_indices targetList (sortedFacts S₁) hS₁_split
  let nC := r.consumed.length
  let nP := r.preserved.length
  have hlen_target : targetList.length = 1 + nC + nP := by
    simp only [targetList, List.length_append, List.length_cons, List.length_nil,
      InstantaneousRule.length_instPre, nC, nP]
  have h0_lt : 0 < matched.length := by omega
  let iT : Fin (sortedFacts S₁).length := matched[0]'h0_lt
  have hiT_A : (sortedFacts S₁)[iT.val] = ⟨GroundFact.time sig, S₁.globalTime⟩ := by
    have := hmatch 0 (by omega)
    simpa [targetList, iT] using this
  have hiT_B :
      (sortedFacts S₂)[iT.val]'(hlen ▸ iT.isLt) = ⟨GroundFact.time sig, S₂.globalTime⟩ := by
    have hmem : (sortedFacts S₂)[iT.val]'(hlen ▸ iT.isLt) ∈ S₂.toMultiset := by
      rw [← sortedFacts_coe S₂, Multiset.mem_coe]; exact List.getElem_mem _
    rcases (S₂.mem_toMultiset_iff _).mp hmem with hT | hbody
    · exact hT
    · exfalso
      have hne := S₂.body_nonTime _ hbody
      have hf := hfact iT.val iT.isLt
      rw [hiT_A] at hf
      exact hne (by rw [← hf]; rfl)
  let consIdxs : List (Fin (sortedFacts S₁).length) := (matched.drop 1).take nC
  let presIdxs : List (Fin (sortedFacts S₁).length) := matched.drop (1 + nC)
  have hmatched_split : matched = iT :: (consIdxs ++ presIdxs) := by
    have h1 : matched = matched[0]'h0_lt :: matched.drop 1 := by
      cases matched with
      | nil => simp at h0_lt
      | cons a as => rfl
    have h2 : matched.drop 1 = (matched.drop 1).take nC ++ (matched.drop 1).drop nC :=
      (List.take_append_drop nC (matched.drop 1)).symm
    rw [List.drop_drop] at h2
    simpa only [iT, consIdxs, presIdxs, Nat.add_comm 1 nC] using h1.trans (congrArg (iT :: ·) h2)
  have hcons_len : consIdxs.length = nC := by simp [consIdxs]; omega
  have hpres_len : presIdxs.length = nP := by simp [presIdxs]; omega
  have hcons_get : ∀ (k : ℕ) (hk : k < nC),
      (sortedFacts S₁)[(consIdxs[k]'(by omega)).val] =
        ⟨(r.consumed[k]).1.subst σ, τ₁ (r.consumed[k]).2⟩ := by
    intro k hk
    have h1 := hmatch (1 + k) (by omega)
    have h2 : (matched[1 + k]'(by omega)).val = (consIdxs[k]'(by omega)).val := by
      apply congrArg Fin.val
      simp only [consIdxs, List.getElem_take, List.getElem_drop]
    simp only [h2] at h1
    have hget : targetList[1 + k]'(by omega) =
        ⟨(r.consumed[k]).1.subst σ, τ₁ (r.consumed[k]).2⟩ := by
      simp only [targetList, List.cons_append]
      have hk1 : 1 + k = k + 1 := by omega
      simp only [hk1, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [nC, hk])]
      simp
    exact h1.trans hget
  have hpres_get : ∀ (k : ℕ) (hk : k < nP),
      (sortedFacts S₁)[(presIdxs[k]'(by omega)).val] =
        ⟨(r.preserved[k]).1.subst σ, τ₁ (r.preserved[k]).2⟩ := by
    intro k hk
    have h1 := hmatch (1 + nC + k) (by omega)
    have h2 : (matched[1 + nC + k]'(by omega)).val = (presIdxs[k]'(by omega)).val := by
      apply congrArg Fin.val
      simp only [presIdxs, List.getElem_drop]
    simp only [h2] at h1
    have hget : targetList[1 + nC + k]'(by omega) =
        ⟨(r.preserved[k]).1.subst σ, τ₁ (r.preserved[k]).2⟩ := by
      simp only [targetList, List.cons_append]
      have hkpos : 1 + nC + k = (nC + k) + 1 := by omega
      simp only [hkpos, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [nC])]
      simp [nC]
    exact h1.trans hget
  let preTimeVars : List (ℕ × Fin (sortedFacts S₁).length) :=
    (r.timeVar, iT) ::
      ((List.finRange nC).map fun k =>
        (r.consumed[k.val].2, consIdxs[k.val]'(by omega))) ++
      ((List.finRange nP).map fun k =>
        (r.preserved[k.val].2, presIdxs[k.val]'(by omega)))
  have hpreTV_sound : ∀ p ∈ preTimeVars, (sortedFacts S₁)[p.2.val].time = τ₁ p.1 := by
    intro p hp
    simp only [preTimeVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hp
    rcases hp with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hiT_A]; exact hT₁.symm
    · exact congrArg TimestampedFact.time (hcons_get k.val k.isLt)
    · exact congrArg TimestampedFact.time (hpres_get k.val k.isLt)
  classical
  let τ₂ : ℕ → ℕ := fun v =>
    if hv : ∃ p ∈ preTimeVars, p.1 = v then
      let p := Classical.choose hv
      ((sortedFacts S₂)[p.2.val]'(hlen ▸ p.2.isLt)).time
    else 0
  have hτ₂_of_mem : ∀ {p : ℕ × Fin (sortedFacts S₁).length}, p ∈ preTimeVars →
      ((sortedFacts S₂)[p.2.val]'(hlen ▸ p.2.isLt)).time = τ₂ p.1 := by
    intro p hp
    have hv : ∃ q ∈ preTimeVars, q.1 = p.1 := ⟨p, hp, rfl⟩
    simp only [τ₂, dite_eq_left hv]
    let q := Classical.choose hv
    have hq : q ∈ preTimeVars ∧ q.1 = p.1 := Classical.choose_spec hv
    have hA1 : (sortedFacts S₁)[p.2.val].time = τ₁ p.1 := hpreTV_sound p hp
    have hA2 : (sortedFacts S₁)[q.2.val].time = τ₁ p.1 :=
      (hpreTV_sound q hq.1).trans (congrArg τ₁ hq.2)
    have hB1 := (hle p.2.val q.2.val p.2.isLt q.2.isLt).mp (by omega)
    have hB2 := (hle q.2.val p.2.val q.2.isLt p.2.isLt).mp (by omega)
    exact le_antisymm hB1 hB2
  have hT₂ : τ₂ r.timeVar = S₂.globalTime := by
    have hmem : (r.timeVar, iT) ∈ preTimeVars := by simp [preTimeVars]
    have h := hτ₂_of_mem hmem
    rw [hiT_B] at h
    exact h.symm
  have hguard₂ : ∀ c ∈ r.guard, c.eval τ₂ := by
    intro c hc
    have hbound := r.guard_vars_bound c hc
    have hex_tv : ∀ v, (v = r.timeVar ∨ (∃ p ∈ r.preserved, p.2 = v) ∨
        (∃ p ∈ r.consumed, p.2 = v)) → ∃ idx : Fin (sortedFacts S₁).length,
        (sortedFacts S₁)[idx.val].time = τ₁ v ∧
        ((sortedFacts S₂)[idx.val]'(hlen ▸ idx.isLt)).time = τ₂ v := by
      intro v hv
      rcases hv with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · refine ⟨iT, ?_, ?_⟩
        · exact hpreTV_sound (r.timeVar, iT) (by simp [preTimeVars])
        · exact hτ₂_of_mem (p := (r.timeVar, iT)) (by simp [preTimeVars])
      · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hp
        have hmem : (p.2, presIdxs[k]'(by omega)) ∈ preTimeVars := by
          simp only [preTimeVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_finRange, true_and]
          exact Or.inr (Or.inr ⟨⟨k, hk⟩, by simp [hkeq]⟩)
        exact ⟨presIdxs[k]'(by omega), hpreTV_sound _ hmem, hτ₂_of_mem hmem⟩
      · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hp
        have hmem : (p.2, consIdxs[k]'(by omega)) ∈ preTimeVars := by
          simp only [preTimeVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_finRange, true_and]
          exact Or.inr (Or.inl ⟨⟨k, hk⟩, by simp [hkeq]⟩)
        exact ⟨consIdxs[k]'(by omega), hpreTV_sound _ hmem, hτ₂_of_mem hmem⟩
    obtain ⟨idxl, hAl, hBl⟩ := hex_tv c.lhs hbound.1
    obtain ⟨idxr, hAr, hBr⟩ := hex_tv c.rhs hbound.2
    have hiff := TruncDiff.eval_constraint_iff_of_truncDiff
      (hle idxl.val idxr.val idxl.isLt idxr.isLt)
      (hle idxr.val idxl.val idxr.isLt idxl.isLt)
      (htd idxl.val idxr.val idxl.isLt idxr.isLt)
      (htd idxr.val idxl.val idxr.isLt idxl.isLt)
      c.op (hr.2 c hc)
    rw [hAl, hAr, hBl, hBr] at hiff
    exact (c.eval_iff_bool τ₂).mpr (hiff.mp ((c.eval_iff_bool τ₁).mp (hguard₁ c hc)))
  have hcons_B : consIdxs.map (fun i => (sortedFacts S₂)[i.val]'(hlen ▸ i.isLt)) =
      InstantaneousRule.instPre σ τ₂ r.consumed := by
    apply List.ext_getElem (by simp [hcons_len, nC])
    intro k hk1 hk2
    have hk : k < nC := by simpa [hcons_len] using hk1
    simp only [List.getElem_map, InstantaneousRule.getElem_instPre]
    apply TimestampedFact.ext
    · rw [← hfact _ (consIdxs[k]'(by omega)).isLt]
      have hf := congrArg TimestampedFact.fact (hcons_get k hk)
      exact hf
    · have hmem : ((r.consumed[k]).2, consIdxs[k]'(by omega)) ∈ preTimeVars := by
        simp only [preTimeVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_finRange, true_and]
        exact Or.inr (Or.inl ⟨⟨k, hk⟩, rfl⟩)
      exact hτ₂_of_mem hmem
  have hpres_B : presIdxs.map (fun i => (sortedFacts S₂)[i.val]'(hlen ▸ i.isLt)) =
      InstantaneousRule.instPre σ τ₂ r.preserved := by
    apply List.ext_getElem (by simp [hpres_len, nP])
    intro k hk1 hk2
    have hk : k < nP := by simpa [hpres_len] using hk1
    simp only [List.getElem_map, InstantaneousRule.getElem_instPre]
    apply TimestampedFact.ext
    · rw [← hfact _ (presIdxs[k]'(by omega)).isLt]
      have hf := congrArg TimestampedFact.fact (hpres_get k hk)
      exact hf
    · have hmem : ((r.preserved[k]).2, presIdxs[k]'(by omega)) ∈ preTimeVars := by
        simp only [preTimeVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_finRange, true_and]
        exact Or.inr (Or.inr ⟨⟨k, hk⟩, rfl⟩)
      exact hτ₂_of_mem hmem
  have hcons_A : consIdxs.map (fun i => (sortedFacts S₁)[i.val]) =
      InstantaneousRule.instPre σ τ₁ r.consumed := by
    apply List.ext_getElem (by simp [hcons_len, nC])
    intro k hk1 hk2
    have hk : k < nC := by simpa [hcons_len] using hk1
    simpa only [List.getElem_map, InstantaneousRule.getElem_instPre] using hcons_get k hk
  let keepIdxs := presIdxs ++ rem
  have hfull : (iT :: (consIdxs ++ keepIdxs)).Perm (List.finRange (sortedFacts S₁).length) := by
    have heq_m : iT :: (consIdxs ++ keepIdxs) = matched ++ rem := by
      simp only [keepIdxs, ← List.append_assoc, hmatched_split, List.cons_append]
    rw [heq_m]
    exact hperm
  have hS₁_body_eq : (keepIdxs.map (fun i => (sortedFacts S₁)[i.val]) : Multiset _) = rest₁ := by
    have hmap := hfull.map (fun i : Fin (sortedFacts S₁).length => (sortedFacts S₁)[i.val])
    have hmap_id : (List.finRange (sortedFacts S₁).length).map
        (fun i => (sortedFacts S₁)[i.val]) = sortedFacts S₁ := by
      apply List.ext_getElem (by simp); intro k hk1 hk2; simp
    rw [hmap_id, List.map_cons, hiT_A, List.map_append, hcons_A] at hmap
    have hcoe := Multiset.coe_eq_coe.mpr hmap
    rw [sortedFacts_coe S₁, Configuration.toMultiset_eq_singleton_add, hbody₁, hcons_add,
      ← Multiset.coe_add] at hcoe
    exact add_left_cancel (add_left_cancel hcoe)
  let rest₂ : Multiset (TimestampedFact (GroundFact sig)) :=
    (keepIdxs.map (fun i => (sortedFacts S₂)[i.val]'(hlen ▸ i.isLt)) : Multiset _)
  have hS₂_body_eq :
      S₂.body = Multiset.ofList (InstantaneousRule.instPre σ τ₂ r.consumed) + rest₂ := by
    have hmap := hfull.map (fun i : Fin (sortedFacts S₁).length =>
      (sortedFacts S₂)[i.val]'(hlen ▸ i.isLt))
    have hmap_id : (List.finRange (sortedFacts S₁).length).map
        (fun i => (sortedFacts S₂)[i.val]'(hlen ▸ i.isLt)) = sortedFacts S₂ := by
      apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; simp
    rw [hmap_id, List.map_cons, hiT_B, List.map_append, hcons_B] at hmap
    have hcoe := Multiset.coe_eq_coe.mpr hmap
    rw [sortedFacts_coe S₂, Configuration.toMultiset_eq_singleton_add, hcons_add,
      ← Multiset.coe_add] at hcoe
    exact (add_left_cancel hcoe).symm
  have hpres₂ : Multiset.ofList (InstantaneousRule.instPre σ τ₂ r.preserved) ≤ rest₂ := by
    simp only [rest₂, keepIdxs, List.map_append, hpres_B]
    rw [← Multiset.coe_add]
    exact Multiset.le_add_right _ _
  have hnonTime₂ :
      ∀ tf ∈ rest₂ + Multiset.ofList (InstantaneousRule.instCreated σ S₂.globalTime r.created),
      tf.fact.pred ≠ sig.timePred := by
    intro tf htf
    rcases Multiset.mem_add.mp htf with hrem | hnew
    · exact S₂.body_nonTime tf (hS₂_body_eq ▸ Multiset.mem_add.mpr (Or.inr hrem))
    · rw [Multiset.mem_coe] at hnew
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnew
      exact (r.created_valid p hp).1
  have hwt₂ :
      ∀ tf ∈ rest₂ + Multiset.ofList (InstantaneousRule.instCreated σ S₂.globalTime r.created),
      GroundFact.WellTyped sig tf.fact := by
    intro tf htf
    rcases Multiset.mem_add.mp htf with hrem | hnew
    · exact S₂.body_wellTyped tf (hS₂_body_eq ▸ Multiset.mem_add.mpr (Or.inr hrem))
    · rw [Multiset.mem_coe] at hnew
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnew
      exact (r.created_valid p hp).2.subst hσ
  let S₂' : Configuration sig :=
    ⟨S₂.globalTime,
      rest₂ + Multiset.ofList (InstantaneousRule.instCreated σ S₂.globalTime r.created),
      hnonTime₂, hwt₂⟩
  have hap₂ : r.AppliesTo S₂ S₂' :=
    ⟨σ, τ₂, rest₂, hσ, hT₂, hguard₂, hpres₂, hS₂_body_eq, rfl, rfl⟩
  let oldIdxs := iT :: keepIdxs
  let A := oldIdxs.map (fun i => (sortedFacts S₁)[i.val]) ++
    InstantaneousRule.instCreated σ S₁.globalTime r.created
  let B := oldIdxs.map (fun i => (sortedFacts S₂)[i.val]'(hlen ▸ i.isLt)) ++
    InstantaneousRule.instCreated σ S₂.globalTime r.created
  have hA_coe : (A : Multiset _) = S₁'.toMultiset := by
    have h1 : (A : Multiset _) =
        ({⟨GroundFact.time sig, S₁.globalTime⟩} + rest₁) +
          (InstantaneousRule.instCreated σ S₁.globalTime r.created : Multiset _) := by
      simp only [A, oldIdxs, List.map_cons, hiT_A]
      rw [← Multiset.coe_add, hcons_add, hS₁_body_eq]
    rw [h1, Configuration.toMultiset_eq_singleton_add, hT₁', hbody₁', add_assoc]
  have hB_coe : (B : Multiset _) = S₂'.toMultiset := by
    have h1 : (B : Multiset _) =
        ({⟨GroundFact.time sig, S₂.globalTime⟩} + rest₂) +
          (InstantaneousRule.instCreated σ S₂.globalTime r.created : Multiset _) := by
      simp only [B, oldIdxs, List.map_cons, hiT_B]
      rw [← Multiset.coe_add, hcons_add]
    rw [h1, Configuration.toMultiset_eq_singleton_add, add_assoc]
  have hfut₁ : ∀ i : Fin (sortedFacts S₁).length,
      (sortedFacts S₁)[i.val].time ≤ (sortedFacts S₁)[iT.val].time + Dmax := by
    intro i
    have hmem : (sortedFacts S₁)[i.val] ∈ S₁.toMultiset := by
      rw [← sortedFacts_coe S₁, Multiset.mem_coe]; exact List.getElem_mem i.isLt
    rw [hiT_A]
    rcases (S₁.mem_toMultiset_iff _).mp hmem with hT | hbody
    · rw [hT]; dsimp; omega
    · exact hfb₁ _ hbody
  have hold_cre_le : ∀ (idx : Fin (sortedFacts S₁).length) {D : ℕ}, D ≤ Dmax →
      ((sortedFacts S₁)[idx.val].time ≤ S₁.globalTime + D ↔
        ((sortedFacts S₂)[idx.val]'(hlen ▸ idx.isLt)).time ≤ S₂.globalTime + D) ∧
      (S₁.globalTime + D ≤ (sortedFacts S₁)[idx.val].time ↔
        S₂.globalTime + D ≤ ((sortedFacts S₂)[idx.val]'(hlen ▸ idx.isLt)).time) ∧
      ((sortedFacts S₁)[idx.val].time ≤ S₁.globalTime + D →
        TruncDiff.ofNatSub Dmax (sortedFacts S₁)[idx.val].time (S₁.globalTime + D) =
          TruncDiff.ofNatSub Dmax ((sortedFacts S₂)[idx.val]'(hlen ▸ idx.isLt)).time
            (S₂.globalTime + D)) ∧
      (S₁.globalTime + D ≤ (sortedFacts S₁)[idx.val].time →
        TruncDiff.ofNatSub Dmax (S₁.globalTime + D) (sortedFacts S₁)[idx.val].time =
          TruncDiff.ofNatSub Dmax (S₂.globalTime + D)
            ((sortedFacts S₂)[idx.val]'(hlen ▸ idx.isLt)).time) := by
    intro idx D hD
    have hT1 : (sortedFacts S₁)[iT.val].time = S₁.globalTime := congrArg TimestampedFact.time hiT_A
    have hT2 : ((sortedFacts S₂)[iT.val]'(hlen ▸ iT.isLt)).time = S₂.globalTime :=
      congrArg TimestampedFact.time hiT_B
    have hfut : (sortedFacts S₁)[idx.val].time ≤ S₁.globalTime + Dmax := by
      have := hfut₁ idx; omega
    have hle' := hle idx.val iT.val idx.isLt iT.isLt
    have hge' := hle iT.val idx.val iT.isLt idx.isLt
    have htd_le' := htd idx.val iT.val idx.isLt iT.isLt
    have htd_ge' := htd iT.val idx.val iT.isLt idx.isLt
    rw [hT1, hT2] at hle' hge' htd_le' htd_ge'
    exact truncDiff_shift_add hD hfut hle' hge' htd_le' htd_ge'
  have hAB_len : A.length = B.length := by simp [A, B]
  have hA_old : ∀ (i : ℕ) (hi : i < A.length) (h : i < oldIdxs.length),
      A[i] = (sortedFacts S₁)[oldIdxs[i].val] := fun i _ h => by
    dsimp only [A]
    rw [List.getElem_append_left (by simp [h]), List.getElem_map]
  have hB_old : ∀ (i : ℕ) (hi : i < B.length) (h : i < oldIdxs.length),
      B[i] = (sortedFacts S₂)[oldIdxs[i].val]'(by have := oldIdxs[i].isLt; omega) := fun i _ h => by
    dsimp only [B]
    rw [List.getElem_append_left (by simp [h]), List.getElem_map]
  have hA_new : ∀ (i : ℕ) (hi : i < A.length) (h : ¬ i < oldIdxs.length),
      A[i] = ⟨(r.created[i - oldIdxs.length]'(by
          simp only [A, List.length_append, List.length_map,
            InstantaneousRule.length_instCreated] at hi
          omega)).1.subst σ,
        S₁.globalTime + (r.created[i - oldIdxs.length]'(by
          simp only [A, List.length_append, List.length_map,
            InstantaneousRule.length_instCreated] at hi
          omega)).2⟩ := fun i hi h => by
    dsimp only [A]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, InstantaneousRule.getElem_instCreated]
  have hB_new : ∀ (i : ℕ) (hi : i < B.length) (h : ¬ i < oldIdxs.length),
      B[i] = ⟨(r.created[i - oldIdxs.length]'(by
          simp only [B, List.length_append, List.length_map,
            InstantaneousRule.length_instCreated] at hi
          omega)).1.subst σ,
        S₂.globalTime + (r.created[i - oldIdxs.length]'(by
          simp only [B, List.length_append, List.length_map,
            InstantaneousRule.length_instCreated] at hi
          omega)).2⟩ := fun i hi h => by
    dsimp only [B]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, InstantaneousRule.getElem_instCreated]
  refine ⟨S₂', hap₂, toDeltaConfig_eq_of_list_equiv hA_coe hB_coe hAB_len ?_ ?_ ?_⟩
  · intro i hi
    by_cases h : i < oldIdxs.length
    · rw [hA_old i hi h, hB_old i (hAB_len ▸ hi) h]
      exact hfact _ oldIdxs[i].isLt
    · rw [hA_new i hi h, hB_new i (hAB_len ▸ hi) h]
  · intro i j hi hj
    by_cases hiO : i < oldIdxs.length <;> by_cases hjO : j < oldIdxs.length
    · rw [hA_old i hi hiO, hA_old j hj hjO, hB_old i (hAB_len ▸ hi) hiO,
        hB_old j (hAB_len ▸ hj) hjO]
      exact hle _ _ oldIdxs[i].isLt oldIdxs[j].isLt
    · rw [hA_old i hi hiO, hA_new j hj hjO, hB_old i (hAB_len ▸ hi) hiO,
        hB_new j (hAB_len ▸ hj) hjO]
      have hcre_lt : j - oldIdxs.length < r.created.length := by
        simp only [A, List.length_append, List.length_map,
          InstantaneousRule.length_instCreated] at hj
        omega
      exact (hold_cre_le oldIdxs[i] (hr.1 _ (List.getElem_mem hcre_lt))).1
    · rw [hA_new i hi hiO, hA_old j hj hjO, hB_new i (hAB_len ▸ hi) hiO,
        hB_old j (hAB_len ▸ hj) hjO]
      have hcre_lt : i - oldIdxs.length < r.created.length := by
        simp only [A, List.length_append, List.length_map,
          InstantaneousRule.length_instCreated] at hi
        omega
      exact (hold_cre_le oldIdxs[j] (hr.1 _ (List.getElem_mem hcre_lt))).2.1
    · rw [hA_new i hi hiO, hA_new j hj hjO, hB_new i (hAB_len ▸ hi) hiO,
        hB_new j (hAB_len ▸ hj) hjO]
      dsimp only
      omega
  · intro i j hi hj hleA
    by_cases hiO : i < oldIdxs.length <;> by_cases hjO : j < oldIdxs.length
    · rw [hA_old i hi hiO, hA_old j hj hjO] at hleA
      rw [hA_old i hi hiO, hA_old j hj hjO, hB_old i (hAB_len ▸ hi) hiO,
        hB_old j (hAB_len ▸ hj) hjO]
      exact htd _ _ oldIdxs[i].isLt oldIdxs[j].isLt hleA
    · rw [hA_old i hi hiO, hA_new j hj hjO] at hleA
      rw [hA_old i hi hiO, hA_new j hj hjO, hB_old i (hAB_len ▸ hi) hiO,
        hB_new j (hAB_len ▸ hj) hjO]
      have hcre_lt : j - oldIdxs.length < r.created.length := by
        simp only [A, List.length_append, List.length_map,
          InstantaneousRule.length_instCreated] at hj
        omega
      exact (hold_cre_le oldIdxs[i] (hr.1 _ (List.getElem_mem hcre_lt))).2.2.1 hleA
    · rw [hA_new i hi hiO, hA_old j hj hjO] at hleA
      rw [hA_new i hi hiO, hA_old j hj hjO, hB_new i (hAB_len ▸ hi) hiO,
        hB_old j (hAB_len ▸ hj) hjO]
      have hcre_lt : i - oldIdxs.length < r.created.length := by
        simp only [A, List.length_append, List.length_map,
          InstantaneousRule.length_instCreated] at hi
        omega
      exact (hold_cre_le oldIdxs[j] (hr.1 _ (List.getElem_mem hcre_lt))).2.2.2 hleA
    · rw [hA_new i hi hiO, hA_new j hj hjO, hB_new i (hAB_len ▸ hi) hiO,
        hB_new j (hAB_len ▸ hj) hjO]
      dsimp only
      apply TruncDiff.ofNatSub_eq_of_sub_eq
      have hi' : i - oldIdxs.length < r.created.length := by
        simp only [A, List.length_append, List.length_map,
          InstantaneousRule.length_instCreated] at hi
        omega
      have hj' : j - oldIdxs.length < r.created.length := by
        simp only [A, List.length_append, List.length_map,
          InstantaneousRule.length_instCreated] at hj
        omega
      omega

/-- Equivalent future-bounded configurations enable the same instantaneous rules, and hence
preserve lazy-time-sampling admissibility of Tick. -/
theorem deltaEquiv_someInstEnabled_iff {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} (hA : A.OffsetsBounded Dmax)
    {S₁ S₂ : Configuration sig} (hfb₁ : S₁.FutureBounded Dmax) (hfb₂ : S₂.FutureBounded Dmax)
    (heq : DeltaEquiv Dmax S₁ S₂) :
    A.SomeInstEnabled S₁ ↔ A.SomeInstEnabled S₂ := by
  constructor
  · rintro ⟨r, hr, S₁', hap⟩
    obtain ⟨S₂', hap₂, -⟩ := deltaEquiv_instStep (hA r hr) hfb₁ heq hap
    exact ⟨r, hr, S₂', hap₂⟩
  · rintro ⟨r, hr, S₂', hap⟩
    obtain ⟨S₁', hap₁, -⟩ := deltaEquiv_instStep (hA r hr) hfb₂ heq.symm hap
    exact ⟨r, hr, S₁', hap₁⟩

/-- Equivalent future-bounded configurations preserve lazy-time-sampling transitions (including
whether the step is a Tick or instantaneous transition). -/
theorem deltaEquiv_lazyStep {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} (hA : A.OffsetsBounded Dmax)
    {S₁ S₂ S₁' : Configuration sig}
    (hfb₁ : S₁.FutureBounded Dmax) (hfb₂ : S₂.FutureBounded Dmax)
    (heq : DeltaEquiv Dmax S₁ S₂) (hstep : A.LazyStep S₁ S₁') :
    ∃ S₂', A.LazyStep S₂ S₂' ∧ DeltaEquiv Dmax S₁' S₂' ∧
      (S₁.globalTime < S₁'.globalTime ↔ S₂.globalTime < S₂'.globalTime) := by
  rcases hstep with ⟨r, hr, hap⟩ | ⟨hno, rfl⟩
  · obtain ⟨S₂', hap₂, heq'⟩ := deltaEquiv_instStep (hA r hr) hfb₁ heq hap
    have hT1 : S₁'.globalTime = S₁.globalTime := by
      obtain ⟨_, _, _, _, _, _, _, _, hT, _⟩ := hap; exact hT
    have hT2 : S₂'.globalTime = S₂.globalTime := by
      obtain ⟨_, _, _, _, _, _, _, _, hT, _⟩ := hap₂; exact hT
    exact ⟨S₂', Or.inl ⟨r, hr, hap₂⟩, heq', by omega⟩
  · have hno₂ : ¬ A.SomeInstEnabled S₂ :=
      fun h => hno ((deltaEquiv_someInstEnabled_iff hA hfb₁ hfb₂ heq).mpr h)
    exact ⟨S₂.tick, Or.inr ⟨hno₂, rfl⟩, deltaEquiv_tick hfb₁ hfb₂ heq,
      by simp [Configuration.tick_globalTime]⟩

/-- The labelled transition system of future-bounded configurations of `A` under lazy time
sampling, with Boolean labels indicating whether the transition is a Tick (`true`) or an
instantaneous rule (`false`). -/
@[expose] def lazyFutureBoundedLTS {sig : TypedSignature} (A : TimedMSR sig) (Dmax : ℕ) :
    Cslib.LTS {S : Configuration sig // S.FutureBounded Dmax} Bool where
  Tr S isTick S' :=
    A.LazyStep S.val S'.val ∧ (isTick = true ↔ S.val.globalTime < S'.val.globalTime)

/-- **Theorem (`thm:delta configurations`, Appendix A, `main.tex:1058-1063`, bisimulation)**:
on future-bounded configurations (which include all configurations reachable from `S₀`),
`δ`-configuration equivalence `≡_{Dmax}` is a strong bisimulation (`Cslib.LTS.IsHomBisimulation`)
for the lazy-time-sampling LTS of `A`. -/
theorem deltaEquiv_isHomBisimulation {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} (hA : A.OffsetsBounded Dmax) :
    (lazyFutureBoundedLTS A Dmax).IsHomBisimulation
      (fun S₁ S₂ => DeltaEquiv Dmax S₁.val S₂.val) := by
  intro S₁ S₂ heq isTick
  constructor
  · intro S₁' ⟨hstep, hlab⟩
    obtain ⟨S₂', hstep₂, heq', htick⟩ := deltaEquiv_lazyStep hA S₁.property S₂.property heq hstep
    exact ⟨⟨S₂', hstep₂.toStep.futureBounded hA S₂.property⟩,
      ⟨hstep₂, hlab.trans htick⟩, heq'⟩
  · intro S₂' ⟨hstep, hlab⟩
    obtain ⟨S₁', hstep₁, heq', htick⟩ :=
      deltaEquiv_lazyStep hA S₂.property S₁.property heq.symm hstep
    exact ⟨⟨S₁', hstep₁.toStep.futureBounded hA S₁.property⟩,
      ⟨hstep₁, hlab.trans htick⟩, heq'.symm⟩

/-! ### Quotient Transition System on Delta-Configurations and Trace Equivalence -/

/-- A `δ`-configuration `W` is critical for `CS` if some future-bounded concrete configuration
representing `W` is critical (equivalently, all of them are, by `deltaEquiv_isCritical_iff`). -/
@[expose] def DeltaCritical {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (CS : CriticalSpec sig) (Dmax : ℕ) (W : DeltaConfig sig Dmax) : Prop :=
  ∃ S : Configuration sig, S.FutureBounded Dmax ∧ toDeltaConfig Dmax S = W ∧ CS.IsCritical S

/-- Quotient lazy-time-sampling step on `δ`-configurations, tagged by `isTick : Bool`. -/
@[expose] def DeltaLazyStepWith {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (A : TimedMSR sig) (Dmax : ℕ) (isTick : Bool) (W₁ W₂ : DeltaConfig sig Dmax) : Prop :=
  ∃ S₁ S₂ : Configuration sig,
    S₁.FutureBounded Dmax ∧ toDeltaConfig Dmax S₁ = W₁ ∧ toDeltaConfig Dmax S₂ = W₂ ∧
    A.LazyStep S₁ S₂ ∧ (isTick = true ↔ S₁.globalTime < S₂.globalTime)

/-- Unlabelled quotient lazy-time-sampling step on `δ`-configurations. -/
@[expose] def DeltaLazyStep {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (A : TimedMSR sig) (Dmax : ℕ) (W₁ W₂ : DeltaConfig sig Dmax) : Prop :=
  ∃ isTick : Bool, DeltaLazyStepWith A Dmax isTick W₁ W₂

theorem deltaLazyStep_iff {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (A : TimedMSR sig) (Dmax : ℕ) (W₁ W₂ : DeltaConfig sig Dmax) :
    DeltaLazyStep A Dmax W₁ W₂ ↔ ∃ isTick : Bool, DeltaLazyStepWith A Dmax isTick W₁ W₂ :=
  Iff.rfl

theorem deltaCritical_toDeltaConfig_iff {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {CS : CriticalSpec sig} (hCS : CS.OffsetsBounded Dmax)
    {S : Configuration sig} (hfb : S.FutureBounded Dmax) :
    DeltaCritical CS Dmax (toDeltaConfig Dmax S) ↔ CS.IsCritical S := by
  constructor
  · rintro ⟨S', -, heq, hcrit⟩
    exact (deltaEquiv_isCritical_iff hCS heq).mp hcrit
  · intro hcrit
    exact ⟨S, hfb, rfl, hcrit⟩

theorem deltaLazyStepWith_lift {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} (hA : A.OffsetsBounded Dmax)
    {S₁ : Configuration sig} (hfb₁ : S₁.FutureBounded Dmax)
    {isTick : Bool} {W₂ : DeltaConfig sig Dmax}
    (hstep : DeltaLazyStepWith A Dmax isTick (toDeltaConfig Dmax S₁) W₂) :
    ∃ S₂ : Configuration sig, S₂.FutureBounded Dmax ∧ toDeltaConfig Dmax S₂ = W₂ ∧
      A.LazyStep S₁ S₂ ∧ (isTick = true ↔ S₁.globalTime < S₂.globalTime) := by
  obtain ⟨S₁', S₂', hfb₁', heq₁, rfl, hstep', hlab'⟩ := hstep
  obtain ⟨S₂, hstep₂, heq₂, htick⟩ := deltaEquiv_lazyStep hA hfb₁' hfb₁ heq₁ hstep'
  exact ⟨S₂, hstep₂.toStep.futureBounded hA hfb₁, heq₂.symm, hstep₂, hlab'.trans htick⟩

/-- A finite lazy trace of length `L` over `δ`-configurations starting from `W₀`. -/
structure FiniteDeltaTrace {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (A : TimedMSR sig) (Dmax : ℕ) (W₀ : DeltaConfig sig Dmax) (L : ℕ) : Type where
  /-- Sequence of `L + 1` `δ`-configurations. -/
  cfg : Fin (L + 1) → DeltaConfig sig Dmax
  /-- Starts at `W₀`. -/
  start_eq : cfg 0 = W₀
  /-- Each step is a valid lazy `δ`-step. -/
  step_valid : ∀ i : Fin L, DeltaLazyStep A Dmax (cfg i.castSucc) (cfg i.succ)

/-- An infinite lazy trace over `δ`-configurations starting from `W₀`. -/
structure InfDeltaTrace {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (A : TimedMSR sig) (Dmax : ℕ) (W₀ : DeltaConfig sig Dmax) : Type where
  /-- Infinite sequence of `δ`-configurations. -/
  cfg : ℕ → DeltaConfig sig Dmax
  /-- Starts at `W₀`. -/
  start_eq : cfg 0 = W₀
  /-- Each step is a valid lazy `δ`-step. -/
  step_valid : ∀ i : ℕ, DeltaLazyStep A Dmax (cfg i) (cfg (i + 1))

private theorem lift_finiteDeltaTrace {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} (hA : A.OffsetsBounded Dmax)
    {S₀ : Configuration sig} (hfb₀ : S₀.FutureBounded Dmax) {L : ℕ}
    (Q : FiniteDeltaTrace A Dmax (toDeltaConfig Dmax S₀) L) :
    ∃ P : FiniteTrace A S₀ L, P.IsLazy ∧
      ∀ i : Fin (L + 1), toDeltaConfig Dmax (P.cfg i) = Q.cfg i := by
  have hlift : ∀ (n : ℕ) (hn : n ≤ L),
      ∃ P : FiniteTrace A S₀ n, P.IsLazy ∧
        ∀ i : Fin (n + 1), toDeltaConfig Dmax (P.cfg i) = Q.cfg ⟨i.val, by omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨⟨fun _ => S₀, rfl, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, fun i => ?_⟩
      rw [Fin.eq_zero i]
      exact Q.start_eq.symm
    | succ n ih =>
      intro hn
      obtain ⟨P, hPlazy, hPeq⟩ := ih (by omega)
      have hfb_last := P.futureBounded hA hfb₀ (Fin.last n)
      obtain ⟨isTick, hqstep'⟩ := Q.step_valid ⟨n, by omega⟩
      have hqstep'' : DeltaLazyStepWith A Dmax isTick (Q.cfg ⟨n, by omega⟩)
          (Q.cfg ⟨n + 1, by omega⟩) := hqstep'
      have heq_last : toDeltaConfig Dmax (P.cfg (Fin.last n)) = Q.cfg ⟨n, by omega⟩ :=
        hPeq (Fin.last n)
      rw [← heq_last] at hqstep''
      obtain ⟨S_next, -, hS_next_eq, hstep_next, -⟩ :=
        deltaLazyStepWith_lift hA hfb_last hqstep''
      let cfgs : Fin (n + 2) → Configuration sig := fun i =>
        if h : i.val ≤ n then P.cfg ⟨i.val, Nat.lt_succ_of_le h⟩ else S_next
      have hcfgs_lazy : ∀ i : Fin (n + 1), A.LazyStep (cfgs i.castSucc) (cfgs i.succ) := by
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
          rw [hidx]
          exact hstep_next
      refine ⟨⟨cfgs, by simp [cfgs, P.start_eq], fun i => (hcfgs_lazy i).toStep⟩,
        hcfgs_lazy, fun i => ?_⟩
      by_cases hi : i.val ≤ n
      · simp only [cfgs, dite_eq_left hi]
        exact hPeq ⟨i.val, Nat.lt_succ_of_le hi⟩
      · have heq : i.val = n + 1 := by omega
        simp only [cfgs, dite_eq_right hi, hS_next_eq]
        congr 1
        exact Fin.ext heq.symm
  exact hlift L le_rfl

/-- **Theorem (`thm:delta configurations`, soundness & completeness for finite traces)**:
a compliant lazy concrete trace of length `L` starting from a future-bounded configuration `S₀`
exists if and only if a compliant lazy `δ`-trace of length `L` starting from `toDeltaConfig Dmax S₀`
exists. -/
theorem compliant_finiteTrace_iff_deltaTrace {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    {S₀ : Configuration sig} (hfb₀ : S₀.FutureBounded Dmax) (L : ℕ) :
    (∃ P : FiniteTrace A S₀ L, P.IsLazy ∧ P.IsCompliant CS) ↔
      ∃ Q : FiniteDeltaTrace A Dmax (toDeltaConfig Dmax S₀) L,
        ∀ i : Fin (L + 1), ¬ DeltaCritical CS Dmax (Q.cfg i) := by
  constructor
  · rintro ⟨P, hlazy, hcomp⟩
    refine ⟨⟨fun i => toDeltaConfig Dmax (P.cfg i), by rw [P.start_eq], fun i => ?_⟩, fun i => ?_⟩
    · refine ⟨decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime),
        P.cfg i.castSucc, P.cfg i.succ, P.futureBounded hA hfb₀ i.castSucc, rfl, rfl,
        hlazy i, decide_eq_true_iff⟩
    · rw [deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ i)]
      exact hcomp i
  · rintro ⟨Q, hQcomp⟩
    obtain ⟨P, hPlazy, hPeq⟩ := lift_finiteDeltaTrace hA hfb₀ Q
    refine ⟨P, hPlazy, fun i => ?_⟩
    rw [← deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ i), hPeq i]
    exact hQcomp i

/-- **Theorem (`thm:delta configurations`, soundness & completeness for infinite traces)**:
an infinite compliant lazy concrete trace starting from a future-bounded configuration `S₀` exists
if and only if an infinite compliant lazy `δ`-trace starting from `toDeltaConfig Dmax S₀` exists. -/
theorem compliant_infTrace_iff_deltaTrace {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    {S₀ : Configuration sig} (hfb₀ : S₀.FutureBounded Dmax) :
    (∃ P : InfTrace A S₀, P.IsLazy ∧ P.IsCompliant CS) ↔
      ∃ Q : InfDeltaTrace A Dmax (toDeltaConfig Dmax S₀),
        ∀ i : ℕ, ¬ DeltaCritical CS Dmax (Q.cfg i) := by
  constructor
  · rintro ⟨P, hlazy, hcomp⟩
    refine ⟨⟨fun i => toDeltaConfig Dmax (P.cfg i), by rw [P.start_eq], fun i => ?_⟩, fun i => ?_⟩
    · refine ⟨decide ((P.cfg i).globalTime < (P.cfg (i + 1)).globalTime),
        P.cfg i, P.cfg (i + 1), P.futureBounded hA hfb₀ i, rfl, rfl, hlazy i, decide_eq_true_iff⟩
    · rw [deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ i)]
      exact hcomp i
  · rintro ⟨Q, hQcomp⟩
    classical
    let liftStep (n : ℕ)
        (cur : {S : Configuration sig // S.FutureBounded Dmax ∧ toDeltaConfig Dmax S = Q.cfg n}) :
        {S' : Configuration sig // S'.FutureBounded Dmax ∧
          toDeltaConfig Dmax S' = Q.cfg (n + 1) ∧ A.LazyStep cur.val S'} :=
      let hstep := Q.step_valid n
      let isTick := Classical.choose hstep
      let hstep' : DeltaLazyStepWith A Dmax isTick (toDeltaConfig Dmax cur.val) (Q.cfg (n + 1)) :=
        Eq.subst cur.property.2.symm
          (motive := fun W => DeltaLazyStepWith A Dmax isTick W (Q.cfg (n + 1)))
          (Classical.choose_spec hstep)
      let hex := deltaLazyStepWith_lift hA cur.property.1 hstep'
      ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
        (Classical.choose_spec hex).2.2.1⟩
    let seq : (n : ℕ) →
        {S : Configuration sig // S.FutureBounded Dmax ∧ toDeltaConfig Dmax S = Q.cfg n} :=
      Nat.rec ⟨S₀, hfb₀, Q.start_eq.symm⟩ fun n cur =>
        let nxt := liftStep n cur
        ⟨nxt.val, nxt.property.1, nxt.property.2.1⟩
    have hlazy : ∀ n, A.LazyStep (seq n).val (seq (n + 1)).val :=
      fun n => (liftStep n (seq n)).property.2.2
    refine ⟨⟨fun n => (seq n).val, rfl, fun n => (hlazy n).toStep⟩, hlazy, fun n => ?_⟩
    rw [← deltaCritical_toDeltaConfig_iff hCS (seq n).property.1, (seq n).property.2]
    exact hQcomp n

/-- Reachability of a critical configuration from `S₀` is equivalent to reachability of a critical
`δ`-configuration from `toDeltaConfig Dmax S₀`. -/
theorem critical_reachable_iff_delta {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    {S₀ : Configuration sig} (hfb₀ : S₀.FutureBounded Dmax) (L : ℕ) :
    (∃ P : FiniteTrace A S₀ L, P.IsLazy ∧ CS.IsCritical (P.cfg (Fin.last L))) ↔
      ∃ Q : FiniteDeltaTrace A Dmax (toDeltaConfig Dmax S₀) L,
        DeltaCritical CS Dmax (Q.cfg (Fin.last L)) := by
  constructor
  · rintro ⟨P, hlazy, hcrit⟩
    refine ⟨⟨fun i => toDeltaConfig Dmax (P.cfg i), by rw [P.start_eq], fun i => ?_⟩, ?_⟩
    · exact ⟨decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime),
        P.cfg i.castSucc, P.cfg i.succ, P.futureBounded hA hfb₀ i.castSucc, rfl, rfl,
        hlazy i, decide_eq_true_iff⟩
    · rw [deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ (Fin.last L))]
      exact hcrit
  · rintro ⟨Q, hQcrit⟩
    obtain ⟨P, hPlazy, hPeq⟩ := lift_finiteDeltaTrace hA hfb₀ Q
    refine ⟨P, hPlazy, ?_⟩
    rw [← deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ (Fin.last L)),
      hPeq (Fin.last L)]
    exact hQcrit

end Papers.arxiv_1606_07886
