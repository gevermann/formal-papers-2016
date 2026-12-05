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

public import Papers.arxiv_1602_00912.MuAlphaRename

import Cslib.Foundations.Data.OmegaSequence.Init
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Mathlib.Logic.Relation

/-!
# Soundness of `muToATA` and `UP ∩ co-UP` Modal $\mu$-Calculus Model Checking

Establishes semantic equivalence between the polynomial-time occurrence-based alternating tree
automaton `muToATA φ` and the modal $\mu$-calculus formula `φ` over arbitrary transition systems
(finite or infinite) via parity-game bisimulation against `encodeFormula`.

Combining `cip_muToATA` and `muToATA_accepts_iff` with `ATAWordUP.ataWordProblem_mem_UP_inter_coUP`
proves Section 7 Theorem (`main.tex:700-709`, item 2): modal $\mu$-calculus model checking lies in
`UP ∩ co-UP`.

## Main results

- `muToATA_accepts_iff`: `(muToATA φ).toATA.Accepts K s ↔ MuFormula.Satisfies K s φ.1` for every
  transition system `K` and state `s`.
- `muModelChecking_polyTimeReducible`: polynomial-time reduction from `muModelChecking` to
  `ataWordProblem`.
- `muModelChecking_mem_UP_inter_coUP`: Section 7 Theorem (`main.tex:700-709`, item 2).
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Cslib.Complexity Filter Turing.MultiTapeTM

/-! ### Part 3: Bisimulation Between `muToATA φ` and `encodeFormula φ'` -/

private theorem muToATA_state_getElem (φ : MuFormula ℕ) {i : ℕ}
    (hi : i < (muToATAStates φ.toTokens).length) :
    let m := φ.size
    let t := (subAt φ i).toTokens[0]'(by
      rw [MuFormula.toTokens_length]; exact (subAt φ i).size_pos)
    (muToATAStates φ.toTokens)[i]'hi =
      (if t.1 == 0 then (0, 0, 0, 0, 0)
       else if t.1 == 1 then (0, 1, 0, 0, 0)
       else if t.1 == 2 then
         (tokEnclosingBinder φ.toTokens i t.2).elim (0, 2, t.2, 0, 0) fun j => (0, 4, 0, j, 0)
       else if t.1 == 3 then (0, 3, t.2, 0, 0)
       else if t.1 == 4 then (0, 8, 0, i + 1, tokEndPos φ.toTokens (i + 1))
       else if t.1 == 5 then (0, 7, 0, i + 1, tokEndPos φ.toTokens (i + 1))
       else if t.1 == 6 then (0, 5, 0, i + 1, 0)
       else if t.1 == 7 then (0, 6, 0, i + 1, 0)
       else if t.1 == 8 then (2 * (m - i) + 1, 4, 0, i + 1, 0)
       else (2 * (m - i), 4, 0, i + 1, 0)) := by
  have hi' : i < φ.size := by simpa [(muToATAStates_wf φ).1] using hi
  have hi_tok : i < φ.toTokens.length := by rw [MuFormula.toTokens_length]; exact hi'
  have hget : φ.toTokens.getD i (0, 0) =
      (subAt φ i).toTokens[0]'(by rw [MuFormula.toTokens_length]; exact (subAt φ i).size_pos) := by
    rw [show φ.toTokens.getD i (0, 0) = φ.toTokens[i]'hi_tok by simp [List.getD, hi_tok]]
    exact toTokens_getElem_eq_head φ hi'
  simp only [muToATAStates_eq_map, List.getElem_map, List.getElem_range, MuFormula.toTokens_length,
    hget]

private theorem maxParityWin_iff_of_dominant {V : Type*} (χ : V → ℕ) (seq : ωSequence V)
    (c : ℕ) (hfreq : ∃ᶠ k in atTop, χ (seq k) = c) (hev : ∀ᶠ k in atTop, χ (seq k) ≤ c) :
    seq ∈ MaxParityWin χ ↔ Even c := by
  have hmem : c ∈ ωSequence.infOcc (seq.map χ) := by
    simpa [mem_infOcc_iff, Filter.Frequently] using hfreq
  have hub : ∀ x ∈ ωSequence.infOcc (seq.map χ), x ≤ c := by
    intro x hx
    have hx' : ∃ᶠ k in atTop, χ (seq k) = x := by
      simpa [mem_infOcc_iff, Filter.Frequently] using hx
    obtain ⟨k, hkeq, hkle⟩ := (hx'.and_eventually hev).exists
    omega
  have hsup : sSup (ωSequence.infOcc (seq.map χ)) = c :=
    le_antisymm (csSup_le ⟨c, hmem⟩ hub) (le_csSup ⟨c, hub⟩ hmem)
  simp only [mem_maxParityWin_iff, hsup]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨c, hmem⟩, ⟨c, hub⟩, h⟩⟩

private theorem exists_infOcc_of_lt {m : ℕ} (q : ℕ → ℕ) (hq : ∀ k, q k < m) :
    ∃ i, ∃ᶠ k in atTop, q k = i := by
  by_contra hall
  push Not at hall
  have hfin : ∀ i < m, ∃ N, ∀ k ≥ N, q k ≠ i := fun i _ =>
    Filter.eventually_atTop.mp (by simpa [Filter.not_frequently] using hall i)
  choose N hN using hfin
  let M := (List.range m).foldl (fun acc i => max acc (if hi : i < m then N i hi else 0)) 0
  have hM : ∀ i (hi : i < m), N i hi ≤ M := by
    have hfold : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl (fun acc i =>
        max acc (if hi : i < m then N i hi else 0)) init ∧
        ∀ i ∈ l, ∀ (hi : i < m), N i hi ≤ l.foldl (fun acc i =>
          max acc (if hi : i < m then N i hi else 0)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons a tl ih =>
        intro init
        simp only [List.foldl_cons]
        have hstep := ih (max init (if ha : a < m then N a ha else 0))
        refine ⟨(le_max_left _ _).trans hstep.1, fun i hi_mem hi => ?_⟩
        simp only [List.mem_cons] at hi_mem
        rcases hi_mem with rfl | htl
        · exact (by simp [hi] : N i hi ≤ max init (if hi : i < m then N i hi else 0)).trans hstep.1
        · exact hstep.2 i htl hi
    intro i hi
    exact (hfold (List.range m) 0).2 i (List.mem_range.mpr hi) hi
  exact hN (q M) (hq M) M (hM (q M) (hq M)) rfl

private theorem finATAInst_toATA_trans_of_getElem (A : FinATAInst) (i : Fin A.states.length)
    (prio tag p t1 t2 : ℕ) (hst : A.states[i.1]'i.2 = (prio, tag, p, t1, t2)) :
    (tag = 0 → A.toATA.trans i = .false) ∧
    (tag = 1 → A.toATA.trans i = .true) ∧
    (tag = 2 → A.toATA.trans i = .prop p) ∧
    (tag = 3 → A.toATA.trans i = .negProp p) ∧
    (tag = 4 → ∃ h1, A.toATA.trans i = .state ⟨t1, h1⟩) ∧
    (tag = 5 → ∃ h1, A.toATA.trans i = .box ⟨t1, h1⟩) ∧
    (tag = 6 → ∃ h1, A.toATA.trans i = .diamond ⟨t1, h1⟩) ∧
    (tag = 7 → ∃ h1 h2, A.toATA.trans i = .and ⟨t1, h1⟩ ⟨t2, h2⟩) ∧
    (tag = 8 → ∃ h1 h2, A.toATA.trans i = .or ⟨t1, h1⟩ ⟨t2, h2⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [hst, h]
  · intro h; simp [hst, h]
  · intro h; simp [hst, h]
  · intro h; simp [hst, h]
  · intro h
    have h1 : t1 < A.states.length := by
      have := A.hq1 _ (List.getElem_mem i.2) (by rw [hst]; dsimp only; omega)
      rwa [hst] at this
    exact ⟨h1, by simp [hst, h]⟩
  · intro h
    have h1 : t1 < A.states.length := by
      have := A.hq1 _ (List.getElem_mem i.2) (by rw [hst]; dsimp only; omega)
      rwa [hst] at this
    exact ⟨h1, by simp [hst, h]⟩
  · intro h
    have h1 : t1 < A.states.length := by
      have := A.hq1 _ (List.getElem_mem i.2) (by rw [hst]; dsimp only; omega)
      rwa [hst] at this
    exact ⟨h1, by simp [hst, h]⟩
  · intro h
    have h1 : t1 < A.states.length := by
      have := A.hq1 _ (List.getElem_mem i.2) (by rw [hst]; dsimp only; omega)
      rwa [hst] at this
    have h2 : t2 < A.states.length := by
      have := A.hq2 _ (List.getElem_mem i.2) (by rw [hst]; dsimp only; omega)
      rwa [hst] at this
    exact ⟨h1, h2, by simp [hst, h]⟩
  · intro h
    have h1 : t1 < A.states.length := by
      have := A.hq1 _ (List.getElem_mem i.2) (by rw [hst]; dsimp only; omega)
      rwa [hst] at this
    have h2 : t2 < A.states.length := by
      have := A.hq2 _ (List.getElem_mem i.2) (by rw [hst]; dsimp only; omega)
      rwa [hst] at this
    exact ⟨h1, h2, by simp [hst, h]⟩

/-- Semantic soundness and completeness of `muToATA`: for every well-formed formula `φ`, transition
system `K` (finite or infinite), and world `s`, `(muToATA φ).toATA` accepts `(K, s)` iff
`(K, s) ⊨ φ`. -/
theorem muToATA_accepts_iff {S : Type*} (φ : FinMuFormula) (K : TransitionSystem ℕ S) (s : S) :
    (muToATA φ).toATA.Accepts K s ↔ MuFormula.Satisfies K s φ.1 := by
  classical
  let base := maxProp φ.1 + 1
  let φ' := alphaRename base φ.1 0 []
  have hbase : maxProp φ.1 < base := Nat.lt_succ_self _
  have hnf : φ'.NormalForm := alphaRename_normalForm base φ.1 0 [] hbase (by simp)
  have hsz' : φ'.size = φ.1.size := alphaRename_size base φ.1 0 []
  have heval : MuFormula.eval K φ' = MuFormula.eval K φ.1 :=
    eval_alphaRename base φ.1 0 [] K K hbase φ.2 (by simp) (by simp) rfl (by
      intro p _; simp [lookupAnc_eq_find])
  have hcorr : (encodeFormula φ').Accepts K s ↔ MuFormula.Satisfies K s φ.1 := by
    rw [← satisfies_iff_accepts_encodeFormula hnf K s]
    simp [MuFormula.satisfies_iff, heval]
  rw [← hcorr]
  let A₁ := (muToATA φ).toATA
  let A₂ := encodeFormula φ'
  have hlen : (muToATA φ).states.length = φ.1.size := (muToATAStates_wf φ.1).1
  let hq : Fin (muToATA φ).states.length → SubformulaState φ' := fun i =>
    ⟨subAt φ' i.1, subAt_mem_subformulas φ' i.1 (by omega)⟩
  let h : Fin (muToATA φ).states.length × S → SubformulaState φ' × S := fun p => (hq p.1, p.2)
  -- Helper characterizing `A₁.trans i` and `A₂.trans (hq i)` in lockstep!
  have htrans : ∀ i : Fin (muToATA φ).states.length,
      (match A₁.trans i, A₂.trans (hq i) with
       | .false, .false => True
       | .true, .true => True
       | .prop p₁, .prop p₂ => p₁ = p₂
       | .negProp p₁, .negProp p₂ => p₁ = p₂
       | .state q₁, .state q₂ => hq q₁ = q₂
       | .or a₁ b₁, .or a₂ b₂ => hq a₁ = a₂ ∧ hq b₁ = b₂
       | .and a₁ b₁, .and a₂ b₂ => hq a₁ = a₂ ∧ hq b₁ = b₂
       | .box q₁, .box q₂ => hq q₁ = q₂
       | .diamond q₁, .diamond q₂ => hq q₁ = q₂
       | _, _ => False) := by
    intro i
    have hi : i.1 < φ.1.size := by omega
    have hst : (muToATA φ).states[i.1]'i.2 = _ := muToATA_state_getElem φ.1 i.2
    have hsub' : subAt φ' i.1 = alphaRename base (subAt φ.1 i.1) i.1 (ancsAt φ.1 0 i.1 []) := by
      simpa using subAt_alphaRename base φ.1 0 i.1 [] hi
    have hchild1 : ∀ (a : MuFormula ℕ) (ha : i.1 + 1 < φ.1.size),
        (subAt φ.1 i.1 = .box a ∨ subAt φ.1 i.1 = .diamond a ∨
          (∃ p, subAt φ.1 i.1 = .mu p a) ∨ (∃ p, subAt φ.1 i.1 = .nu p a) ∨
          (∃ b, subAt φ.1 i.1 = .or a b) ∨ (∃ b, subAt φ.1 i.1 = .and a b)) →
        subAt φ' (i.1 + 1) = subAt (subAt φ' i.1) 1 := by
      intro a ha hcase
      have hsz_sub : 1 < (subAt φ' i.1).size := by
        rw [hsub', alphaRename_size]
        rcases hcase with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ <;>
          (rw [h]; simp only [MuFormula.size_box, MuFormula.size_diamond, MuFormula.size_mu,
            MuFormula.size_nu, MuFormula.size_or, MuFormula.size_and]; have := a.size_pos; omega)
      have := subAt_subtree φ' (j := i.1) (i := i.1 + 1) (by omega) (by omega) (by omega)
      simpa using this
    have hchild2 : ∀ (a b : MuFormula ℕ),
        (subAt φ.1 i.1 = .or a b ∨ subAt φ.1 i.1 = .and a b) →
        tokEndPos φ.1.toTokens (i.1 + 1) = i.1 + 1 + a.size ∧
        subAt φ' (i.1 + 1 + a.size) = subAt (subAt φ' i.1) (1 + a.size) := by
      intro a b hcase
      obtain ⟨pref, suff, hplen, hsp⟩ := subAt_split φ.1 i.1 hi
      have hsz_le : i.1 + (subAt φ.1 i.1).size ≤ φ.1.size := by
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen] at this; omega
      have htok : tokEndPos φ.1.toTokens (i.1 + 1) = i.1 + 1 + a.size := by
        rcases hcase with h | h
        · rw [h] at hsp
          have hsp_a : φ.1.toTokens = (pref ++ [(4, 0)]) ++ a.toTokens ++ (b.toTokens ++ suff) := by
            simpa [List.append_assoc] using hsp
          have := tokEndPos_subAt φ.1 (i := i.1 + 1) (by
            rw [h] at hsz_le; simp at hsz_le; have := a.size_pos; omega)
          have hsub_a : subAt φ.1 (i.1 + 1) = a := by
            have := subAt_subtree φ.1 (j := i.1) (i := i.1 + 1) hi (by omega)
              (by rw [h]; simp; have := a.size_pos; omega)
            have ha1 : 1 ≤ a.size := a.size_pos
            rw [h, Nat.add_sub_cancel_left] at this
            simpa [ha1, subAt_zero] using this
          rw [this, hsub_a]
        · rw [h] at hsp
          have := tokEndPos_subAt φ.1 (i := i.1 + 1) (by
            rw [h] at hsz_le; simp at hsz_le; have := a.size_pos; omega)
          have hsub_a : subAt φ.1 (i.1 + 1) = a := by
            have := subAt_subtree φ.1 (j := i.1) (i := i.1 + 1) hi (by omega)
              (by rw [h]; simp; have := a.size_pos; omega)
            have ha1 : 1 ≤ a.size := a.size_pos
            rw [h, Nat.add_sub_cancel_left] at this
            simpa [ha1, subAt_zero] using this
          rw [this, hsub_a]
      refine ⟨htok, ?_⟩
      have hsz_sub : 1 + a.size < (subAt φ' i.1).size := by
        rw [hsub', alphaRename_size]
        rcases hcase with h | h <;>
          (rw [h]; simp only [MuFormula.size_or, MuFormula.size_and]; have := b.size_pos; omega)
      have := subAt_subtree φ' (j := i.1) (i := i.1 + 1 + a.size) (by omega) (by omega) (by omega)
      simpa [show i.1 + 1 + a.size - i.1 = 1 + a.size by omega] using this
    cases hsub : subAt φ.1 i.1 with
    | bot =>
      have hst' : (muToATA φ).states[i.1]'i.2 = (0, 0, 0, 0, 0) := by
        simpa [hsub] using hst
      have hA1 := (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').1 rfl
      have h' : (hq i).1 = .bot := by simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.bot, h' ▸ (hq i).2⟩ := Subtype.ext h'
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂]
    | top =>
      have hst' : (muToATA φ).states[i.1]'i.2 = (0, 1, 0, 0, 0) := by
        simpa [hsub] using hst
      have hA1 := (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.1 rfl
      have h' : (hq i).1 = .top := by simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.top, h' ▸ (hq i).2⟩ := Subtype.ext h'
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂]
    | negVar p =>
      have hst' : (muToATA φ).states[i.1]'i.2 = (0, 3, p, 0, 0) := by
        simpa [hsub] using hst
      have hA1 := (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.1 rfl
      have h' : (hq i).1 = .negVar p := by simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.negVar p, h' ▸ (hq i).2⟩ := Subtype.ext h'
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂]
    | var p =>
      have hbind := tokEnclosingBinder_eq_lookupAnc φ.1 hi p
      cases hlu : lookupAnc (ancsAt φ.1 0 i.1 []) p with
      | none =>
        have hst' : (muToATA φ).states[i.1]'i.2 = (0, 2, p, 0, 0) := by
          simpa [hsub, hbind, hlu] using hst
        have hA1 := (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.1 rfl
        have h' : (hq i).1 = .var p := by simp [hq, hsub', hsub, hlu]
        have hq_eq : hq i = ⟨.var p, h' ▸ (hq i).2⟩ := Subtype.ext h'
        have hp_le : p ≤ maxProp φ.1 := by
          have := maxProp_subAt_le φ.1 i.1 hi; rw [hsub] at this; exact this
        have hp_not_bd : p ∉ φ'.boundVars := fun hbd => by
          have := alphaRename_boundVars_range base φ.1 0 [] hbd; omega
        have hA2 : A₂.trans (hq i) = .prop p := by
          rw [hq_eq]
          simp only [A₂, encodeFormula_trans, encodeTransition_var]
          by_cases hfr : p ∈ φ'.freeVars
          · exact encodeVarTrans_of_free hfr
          · exact encodeVarTrans_of_none hfr
              (MuFormula.findBinder_eq_none_of_notMem_boundVars hp_not_bd)
        rw [show A₁.trans i = _ from hA1, hA2]
      | some j =>
        have hst' : (muToATA φ).states[i.1]'i.2 = (0, 4, 0, j, 0) := by
          simpa [hsub, hbind, hlu] using hst
        obtain ⟨hj_lt, hA1⟩ :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.2.1 rfl
        have h' : (hq i).1 = .var (base + j) := by simp [hq, hsub', hsub, hlu]
        have hq_eq : hq i = ⟨.var (base + j), h' ▸ (hq i).2⟩ := Subtype.ext h'
        have hspec := ancsAt_spec φ.1 0 i.1 [] hi (by simp) List.Pairwise.nil
        have hj_mem : ∃ r, (j, r) ∈ ancsAt φ.1 0 i.1 [] := by
          simp only [lookupAnc_eq_find, Option.map_eq_some_iff] at hlu
          obtain ⟨jp, hfind, rfl⟩ := hlu
          have hm := List.mem_of_find?_eq_some hfind
          rw [List.mem_reverse] at hm
          exact ⟨jp.2, hm⟩
        obtain ⟨r, hr⟩ := hj_mem
        have hjr := (hspec.2.2 j r).mp hr
        rcases hjr with hnil | ⟨_, hjlt, _, b, hb⟩
        · simp at hnil
        · simp only [Nat.zero_add, Nat.sub_zero] at hjlt hb
          have hj_sz : j < φ.1.size := by omega
          have hsub_j' : subAt φ' j = alphaRename base (subAt φ.1 j) j (ancsAt φ.1 0 j []) := by
            simpa using subAt_alphaRename base φ.1 0 j [] hj_sz
          have hbvar : (subAt φ' j).boundVar? = some (base + j) := by
            rw [hsub_j']
            rcases hb with hmu | hnu
            · simp [hmu]
            · simp [hnu]
          have hmem_j : subAt φ' j ∈ φ'.subformulas := subAt_mem_subformulas φ' j (by omega)
          have hbd : base + j ∈ φ'.boundVars :=
            MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨subAt φ' j, hmem_j, hbvar⟩
          have hnfr : base + j ∉ φ'.freeVars :=
            Finset.disjoint_right.mp hnf.disjointFreeBound hbd
          have hfb : MuFormula.findBinder (base + j) φ' = some (subAt φ' j) :=
            MuFormula.findBinder_eq_some_of_normalForm hnf hmem_j hbvar
          have hA2 : A₂.trans (hq i) = .state ⟨subAt φ' j, hmem_j⟩ := by
            rw [hq_eq]
            simp only [A₂, encodeFormula_trans, encodeTransition_var]
            exact encodeVarTrans_of_binder hnfr hfb
          rw [show A₁.trans i = _ from hA1, hA2]
    | box a =>
      have hst' : (muToATA φ).states[i.1]'i.2 = (0, 5, 0, i.1 + 1, 0) := by
        simpa [hsub] using hst
      obtain ⟨_, hA1⟩ :=
        (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.2.2.1 rfl
      have ha_lt : i.1 + 1 < φ.1.size := by
        obtain ⟨_, _, hplen, hsp⟩ := subAt_split φ.1 i.1 hi
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen, hsub,
          MuFormula.size_box] at this
        have := a.size_pos; omega
      have hc1 := hchild1 a ha_lt (Or.inl hsub)
      have h' : (hq i).1 = .box (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [])) := by
        simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.box (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [])),
          h' ▸ (hq i).2⟩ := Subtype.ext h'
      have h1 : subAt φ' (i.1 + 1) = alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []) := by
        rw [hc1, hsub', hsub]; simp [subAt_zero]
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂, hq, h1]
    | diamond a =>
      have hst' : (muToATA φ).states[i.1]'i.2 = (0, 6, 0, i.1 + 1, 0) := by
        simpa [hsub] using hst
      obtain ⟨_, hA1⟩ :=
        (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.2.2.2.1 rfl
      have ha_lt : i.1 + 1 < φ.1.size := by
        obtain ⟨_, _, hplen, hsp⟩ := subAt_split φ.1 i.1 hi
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen, hsub,
          MuFormula.size_diamond] at this
        have := a.size_pos; omega
      have hc1 := hchild1 a ha_lt (Or.inr (Or.inl hsub))
      have h' : (hq i).1 = .diamond (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [])) := by
        simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.diamond (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [])),
          h' ▸ (hq i).2⟩ := Subtype.ext h'
      have h1 : subAt φ' (i.1 + 1) = alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []) := by
        rw [hc1, hsub', hsub]; simp [subAt_zero]
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂, hq, h1]
    | mu p a =>
      have hst' : (muToATA φ).states[i.1]'i.2 = (2 * (φ.1.size - i.1) + 1, 4, 0, i.1 + 1, 0) := by
        simpa [hsub] using hst
      obtain ⟨_, hA1⟩ :=
        (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.2.1 rfl
      have ha_lt : i.1 + 1 < φ.1.size := by
        obtain ⟨_, _, hplen, hsp⟩ := subAt_split φ.1 i.1 hi
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen, hsub,
          MuFormula.size_mu] at this
        have := a.size_pos; omega
      have hc1 := hchild1 a ha_lt (Or.inr (Or.inr (Or.inl ⟨p, hsub⟩)))
      have h' : (hq i).1 = .mu (base + i.1)
          (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [] ++ [(i.1, p)])) := by
        simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.mu (base + i.1)
          (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [] ++ [(i.1, p)])),
          h' ▸ (hq i).2⟩ := Subtype.ext h'
      have h1 : subAt φ' (i.1 + 1) =
          alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [] ++ [(i.1, p)]) := by
        rw [hc1, hsub', hsub]; simp [subAt_zero]
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂, hq, h1]
    | nu p a =>
      have hst' : (muToATA φ).states[i.1]'i.2 = (2 * (φ.1.size - i.1), 4, 0, i.1 + 1, 0) := by
        simpa [hsub] using hst
      obtain ⟨_, hA1⟩ :=
        (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.2.1 rfl
      have ha_lt : i.1 + 1 < φ.1.size := by
        obtain ⟨_, _, hplen, hsp⟩ := subAt_split φ.1 i.1 hi
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen, hsub,
          MuFormula.size_nu] at this
        have := a.size_pos; omega
      have hc1 := hchild1 a ha_lt (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hsub⟩))))
      have h' : (hq i).1 = .nu (base + i.1)
          (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [] ++ [(i.1, p)])) := by
        simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.nu (base + i.1)
          (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [] ++ [(i.1, p)])),
          h' ▸ (hq i).2⟩ := Subtype.ext h'
      have h1 : subAt φ' (i.1 + 1) =
          alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 [] ++ [(i.1, p)]) := by
        rw [hc1, hsub', hsub]; simp [subAt_zero]
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂, hq, h1]
    | or a b =>
      have hst' : (muToATA φ).states[i.1]'i.2 =
          (0, 8, 0, i.1 + 1, tokEndPos φ.1.toTokens (i.1 + 1)) := by
        simpa [hsub] using hst
      obtain ⟨_, _, hA1⟩ :=
        (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.2.2.2.2.2 rfl
      have ha_lt : i.1 + 1 < φ.1.size := by
        obtain ⟨_, _, hplen, hsp⟩ := subAt_split φ.1 i.1 hi
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen, hsub,
          MuFormula.size_or] at this
        have := a.size_pos; omega
      have hc1 := hchild1 a ha_lt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hsub⟩)))))
      obtain ⟨htok, hc2⟩ := hchild2 a b (Or.inl hsub)
      have h' : (hq i).1 = .or (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []))
          (alphaRename base b (i.1 + 1 + a.size) (ancsAt φ.1 0 i.1 [])) := by
        simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.or (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []))
          (alphaRename base b (i.1 + 1 + a.size) (ancsAt φ.1 0 i.1 [])),
          h' ▸ (hq i).2⟩ := Subtype.ext h'
      have h1 : subAt φ' (i.1 + 1) = alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []) := by
        have ha1 : 1 ≤ a.size := a.size_pos
        rw [hc1, hsub', hsub]
        simp [alphaRename_size, ha1, subAt_zero]
      have h2 : subAt φ' (i.1 + 1 + a.size) =
          alphaRename base b (i.1 + 1 + a.size) (ancsAt φ.1 0 i.1 []) := by
        rw [hc2, hsub', hsub]
        have hna : ¬ (1 + a.size ≤ a.size) := by omega
        simp [alphaRename_size, hna, subAt_zero]
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂, hq, htok, h1, h2]
    | and a b =>
      have hst' : (muToATA φ).states[i.1]'i.2 =
          (0, 7, 0, i.1 + 1, tokEndPos φ.1.toTokens (i.1 + 1)) := by
        simpa [hsub] using hst
      obtain ⟨_, _, hA1⟩ :=
        (finATAInst_toATA_trans_of_getElem (muToATA φ) i _ _ _ _ _ hst').2.2.2.2.2.2.2.1 rfl
      have ha_lt : i.1 + 1 < φ.1.size := by
        obtain ⟨_, _, hplen, hsp⟩ := subAt_split φ.1 i.1 hi
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen, hsub,
          MuFormula.size_and] at this
        have := a.size_pos; omega
      have hc1 := hchild1 a ha_lt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hsub⟩)))))
      obtain ⟨htok, hc2⟩ := hchild2 a b (Or.inr hsub)
      have h' : (hq i).1 = .and (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []))
          (alphaRename base b (i.1 + 1 + a.size) (ancsAt φ.1 0 i.1 [])) := by
        simp [hq, hsub', hsub]
      have hq_eq : hq i = ⟨.and (alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []))
          (alphaRename base b (i.1 + 1 + a.size) (ancsAt φ.1 0 i.1 [])),
          h' ▸ (hq i).2⟩ := Subtype.ext h'
      have h1 : subAt φ' (i.1 + 1) = alphaRename base a (i.1 + 1) (ancsAt φ.1 0 i.1 []) := by
        have ha1 : 1 ≤ a.size := a.size_pos
        rw [hc1, hsub', hsub]
        simp [alphaRename_size, ha1, subAt_zero]
      have h2 : subAt φ' (i.1 + 1 + a.size) =
          alphaRename base b (i.1 + 1 + a.size) (ancsAt φ.1 0 i.1 []) := by
        rw [hc2, hsub', hsub]
        have hna : ¬ (1 + a.size ≤ a.size) := by omega
        simp [alphaRename_size, hna, subAt_zero]
      rw [hq_eq, show A₁.trans i = _ from hA1]; simp [A₂, hq, htok, h1, h2]
  -- Now apply `parityGame_bisim_playerWinsOn`!
  have hinit : h (A₁.init, s) = (A₂.init, s) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change subAt φ' 0 = φ'
    exact subAt_zero φ'
  have hbdd₂ : ∀ v : SubformulaState φ' × S, (A₂.acceptanceGame K).priority v ≤
    φ'.alternationDepth := by
    intro ⟨q, _⟩
    exact (formulaPriority_le_alternationDepth q.1).trans
      (MuFormula.alternationDepth_le_of_mem_subformulas q.2)
  change PlayerWinsOn (A₁.acceptanceGame K).toGame .zero {(A₁.init, s)} ↔
    PlayerWinsOn (A₂.acceptanceGame K).toGame .zero {(A₂.init, s)}
  rw [← hinit]
  refine parityGame_bisim_playerWinsOn (A₁.acceptanceGame K) (A₂.acceptanceGame K) h hbdd₂
    ?_ ?_ ?_ ?_ (A₁.init, s)
  · -- Owner preservation
    intro ⟨i, u⟩
    have ht := htrans i
    simp only [h, AlternatingTreeAutomaton.acceptanceGame_arena_owner,
      AlternatingTreeAutomaton.acceptanceOwner_eq]
    cases h1 : A₁.trans i <;> cases h2 : A₂.trans (hq i) <;>
      simp only [h1, h2] at ht
    all_goals try rfl
    all_goals (subst ht; rfl)
  · -- Forward edges
    intro ⟨i, u⟩ ⟨i', u'⟩ hedge
    have ht := htrans i
    simp only [h, AlternatingTreeAutomaton.acceptanceGame_arena_edge,
      AlternatingTreeAutomaton.acceptanceEdge_iff]
      at hedge ⊢
    cases h1 : A₁.trans i <;> cases h2 : A₂.trans (hq i) <;>
      simp only [h1, h2] at ht hedge ⊢
    · rcases hedge with ⟨rfl, rfl⟩; exact ⟨ht, rfl⟩
    · rcases hedge with ⟨rfl, hrel⟩; exact ⟨ht, hrel⟩
    · rcases hedge with ⟨rfl, hrel⟩; exact ⟨ht, hrel⟩
    · rcases hedge with ⟨rfl | rfl, rfl⟩
      · exact ⟨Or.inl ht.1, rfl⟩
      · exact ⟨Or.inr ht.2, rfl⟩
    · rcases hedge with ⟨rfl | rfl, rfl⟩
      · exact ⟨Or.inl ht.1, rfl⟩
      · exact ⟨Or.inr ht.2, rfl⟩
  · -- Backward edges
    intro ⟨i, u⟩ ⟨q', u'⟩ hedge
    have ht := htrans i
    simp only [h, AlternatingTreeAutomaton.acceptanceGame_arena_edge,
      AlternatingTreeAutomaton.acceptanceEdge_iff]
      at hedge ⊢
    cases h1 : A₁.trans i <;> cases h2 : A₂.trans (hq i) <;>
      simp only [h1, h2] at ht hedge ⊢
    · rcases hedge with ⟨rfl, rfl⟩
      exact ⟨(_, u'), by rw [AlternatingTreeAutomaton.acceptanceEdge_iff, h1]; exact ⟨rfl, rfl⟩,
        Prod.ext ht rfl⟩
    · rcases hedge with ⟨rfl, hrel⟩
      exact ⟨(_, u'), by rw [AlternatingTreeAutomaton.acceptanceEdge_iff, h1]; exact ⟨rfl, hrel⟩,
        Prod.ext ht rfl⟩
    · rcases hedge with ⟨rfl, hrel⟩
      exact ⟨(_, u'), by rw [AlternatingTreeAutomaton.acceptanceEdge_iff, h1]; exact ⟨rfl, hrel⟩,
        Prod.ext ht rfl⟩
    · rcases hedge with ⟨rfl | rfl, rfl⟩
      · exact ⟨(_, u'),
          by rw [AlternatingTreeAutomaton.acceptanceEdge_iff, h1]; exact ⟨Or.inl rfl, rfl⟩,
          Prod.ext ht.1 rfl⟩
      · exact ⟨(_, u'),
          by rw [AlternatingTreeAutomaton.acceptanceEdge_iff, h1]; exact ⟨Or.inr rfl, rfl⟩,
          Prod.ext ht.2 rfl⟩
    · rcases hedge with ⟨rfl | rfl, rfl⟩
      · exact ⟨(_, u'),
          by rw [AlternatingTreeAutomaton.acceptanceEdge_iff, h1]; exact ⟨Or.inl rfl, rfl⟩,
          Prod.ext ht.1 rfl⟩
      · exact ⟨(_, u'),
          by rw [AlternatingTreeAutomaton.acceptanceEdge_iff, h1]; exact ⟨Or.inr rfl, rfl⟩,
          Prod.ext ht.2 rfl⟩
  · -- Infinite-play parity equivalence via minimum infinitely-visited index `j₀`
    intro seq hstep
    let qn : ℕ → ℕ := fun k => (seq k).1.1
    have hqn_lt : ∀ k, qn k < φ.1.size := fun k => by
      have h2 : qn k < (muToATA φ).states.length := (seq k).1.2; omega
    -- Step invariant on preorder indices `qn k → qn (k + 1)`
    have hqstep : ∀ k,
        (qn k < qn (k + 1) ∧ qn (k + 1) < qn k + (subAt φ.1 (qn k)).size) ∨
        (qn (k + 1) < qn k ∧ qn k < qn (k + 1) + (subAt φ.1 (qn (k + 1))).size ∧
          ∃ p b, subAt φ.1 (qn (k + 1)) = .mu p b ∨ subAt φ.1 (qn (k + 1)) = .nu p b) := by
      intro k
      have hk := hstep k
      have hst : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = _ :=
        muToATA_state_getElem φ.1 (seq k).1.2
      have hki : qn k < φ.1.size := hqn_lt k
      obtain ⟨pref, suff, hplen, hsp⟩ := subAt_split φ.1 (qn k) hki
      have hsz_le : qn k + (subAt φ.1 (qn k)).size ≤ φ.1.size := by
        have := congrArg List.length hsp
        simp only [MuFormula.toTokens_length, List.length_append, hplen] at this; omega
      change A₁.acceptanceEdge K ((seq k).1, (seq k).2) ((seq (k + 1)).1, (seq (k + 1)).2) at hk
      rw [AlternatingTreeAutomaton.acceptanceEdge_iff] at hk
      have hqn_eq : (seq k).1.1 = qn k := rfl
      cases hsub : subAt φ.1 (qn k) with
      | bot =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = (0, 0, 0, 0, 0) := by
          simpa [hqn_eq, hsub] using hst
        have hA1 := (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').1 rfl
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk; exact False.elim hk
      | top =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = (0, 1, 0, 0, 0) := by
          simpa [hqn_eq, hsub] using hst
        have hA1 :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.1 rfl
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk; exact False.elim hk
      | negVar p =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = (0, 3, p, 0, 0) := by
          simpa [hqn_eq, hsub] using hst
        have hA1 :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.1 rfl
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk; exact False.elim hk
      | var p =>
        have hbind := tokEnclosingBinder_eq_lookupAnc φ.1 hki p
        cases hlu : lookupAnc (ancsAt φ.1 0 (qn k) []) p with
        | none =>
          have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = (0, 2, p, 0, 0) := by
            simpa [hqn_eq, hsub, hbind, hlu] using hst
          have hA1 :=
            (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.1 rfl
          rw [show A₁.trans (seq k).1 = _ from hA1] at hk; exact False.elim hk
        | some j =>
          have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = (0, 4, 0, j, 0) := by
            simpa [hqn_eq, hsub, hbind, hlu] using hst
          obtain ⟨_, hA1⟩ :=
            (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.2.1 rfl
          rw [show A₁.trans (seq k).1 = _ from hA1] at hk
          have hq1_eq : qn (k + 1) = j := by simpa [qn] using congrArg Fin.val hk.1
          have hspec := ancsAt_spec φ.1 0 (qn k) [] hki (by simp) List.Pairwise.nil
          simp only [lookupAnc_eq_find, Option.map_eq_some_iff] at hlu
          obtain ⟨jp, hfind, rfl⟩ := hlu
          have hm := List.mem_of_find?_eq_some hfind
          rw [List.mem_reverse, hspec.2.2 jp.1 jp.2] at hm
          rcases hm with hnil | ⟨_, hjlt, hjend, b, hb⟩
          · simp at hnil
          · right; rw [hq1_eq]
            simp only [Nat.zero_add, Nat.sub_zero] at hjlt hjend hb
            exact ⟨hjlt, hjend, jp.2, b, hb⟩
      | box a =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = (0, 5, 0, qn k + 1, 0) := by
          simpa [hqn_eq, hsub] using hst
        obtain ⟨_, hA1⟩ :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.2.2.1 rfl
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk
        have hq1_eq : qn (k + 1) = qn k + 1 := by simpa [qn] using congrArg Fin.val hk.1
        left; rw [hq1_eq]; simp only [MuFormula.size_box]; have := a.size_pos; omega
      | diamond a =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 = (0, 6, 0, qn k + 1, 0) := by
          simpa [hqn_eq, hsub] using hst
        obtain ⟨_, hA1⟩ :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.2.2.2.1 rfl
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk
        have hq1_eq : qn (k + 1) = qn k + 1 := by simpa [qn] using congrArg Fin.val hk.1
        left; rw [hq1_eq]; simp only [MuFormula.size_diamond]; have := a.size_pos; omega
      | mu _ a =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 =
            (2 * (φ.1.size - qn k) + 1, 4, 0, qn k + 1, 0) := by
          simpa [hqn_eq, hsub] using hst
        obtain ⟨_, hA1⟩ :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.2.1 rfl
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk
        have hq1_eq : qn (k + 1) = qn k + 1 := by simpa [qn] using congrArg Fin.val hk.1
        left; rw [hq1_eq]; simp only [MuFormula.size_mu]; have := a.size_pos; omega
      | nu _ a =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 =
            (2 * (φ.1.size - qn k), 4, 0, qn k + 1, 0) := by
          simpa [hqn_eq, hsub] using hst
        obtain ⟨_, hA1⟩ :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.2.1 rfl
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk
        have hq1_eq : qn (k + 1) = qn k + 1 := by simpa [qn] using congrArg Fin.val hk.1
        left; rw [hq1_eq]; simp only [MuFormula.size_nu]; have := a.size_pos; omega
      | or a b =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 =
            (0, 8, 0, qn k + 1, tokEndPos φ.1.toTokens (qn k + 1)) := by
          simpa [hqn_eq, hsub] using hst
        obtain ⟨_, _, hA1⟩ :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.2.2.2.2.2
            rfl
        rw [hsub] at hsz_le
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk
        have htok : tokEndPos φ.1.toTokens (qn k + 1) = qn k + 1 + a.size := by
          have ha_lt : qn k + 1 < φ.1.size := by
            simp only [MuFormula.size_or] at hsz_le; have := a.size_pos; omega
          have hsub_a : subAt φ.1 (qn k + 1) = a := by
            have := subAt_subtree φ.1 (j := qn k) (i := qn k + 1) hki (by omega)
              (by rw [hsub]; simp; have := a.size_pos; omega)
            have ha1 : 1 ≤ a.size := a.size_pos
            rw [hsub, Nat.add_sub_cancel_left] at this
            simpa [ha1, subAt_zero] using this
          rw [tokEndPos_subAt φ.1 ha_lt, hsub_a]
        rcases hk with ⟨heq | heq, _⟩
        · have hq1_eq : qn (k + 1) = qn k + 1 := by simpa [qn] using congrArg Fin.val heq
          left; rw [hq1_eq]; simp only [MuFormula.size_or]; have := a.size_pos; omega
        · have hq1_eq : qn (k + 1) = qn k + 1 + a.size := by
            have := congrArg Fin.val heq; simp only [qn, htok] at this ⊢; exact this
          left; rw [hq1_eq]; simp only [MuFormula.size_or]; have := b.size_pos; omega
      | and a b =>
        have hst' : (muToATA φ).states[(seq k).1.1]'(seq k).1.2 =
            (0, 7, 0, qn k + 1, tokEndPos φ.1.toTokens (qn k + 1)) := by
          simpa [hqn_eq, hsub] using hst
        obtain ⟨_, _, hA1⟩ :=
          (finATAInst_toATA_trans_of_getElem (muToATA φ) (seq k).1 _ _ _ _ _ hst').2.2.2.2.2.2.2.1
            rfl
        rw [hsub] at hsz_le
        rw [show A₁.trans (seq k).1 = _ from hA1] at hk
        have htok : tokEndPos φ.1.toTokens (qn k + 1) = qn k + 1 + a.size := by
          have ha_lt : qn k + 1 < φ.1.size := by
            simp only [MuFormula.size_and] at hsz_le; have := a.size_pos; omega
          have hsub_a : subAt φ.1 (qn k + 1) = a := by
            have := subAt_subtree φ.1 (j := qn k) (i := qn k + 1) hki (by omega)
              (by rw [hsub]; simp; have := a.size_pos; omega)
            have ha1 : 1 ≤ a.size := a.size_pos
            rw [hsub, Nat.add_sub_cancel_left] at this
            simpa [ha1, subAt_zero] using this
          rw [tokEndPos_subAt φ.1 ha_lt, hsub_a]
        rcases hk with ⟨heq | heq, _⟩
        · have hq1_eq : qn (k + 1) = qn k + 1 := by simpa [qn] using congrArg Fin.val heq
          left; rw [hq1_eq]; simp only [MuFormula.size_and]; have := a.size_pos; omega
        · have hq1_eq : qn (k + 1) = qn k + 1 + a.size := by
            have := congrArg Fin.val heq; simp only [qn, htok] at this ⊢; exact this
          left; rw [hq1_eq]; simp only [MuFormula.size_and]; have := b.size_pos; omega
    -- Minimum infinitely-visited preorder index `j₀`
    have hex_inf := exists_infOcc_of_lt qn hqn_lt
    let j₀ := Nat.find hex_inf
    have hj₀_freq : ∃ᶠ k in atTop, qn k = j₀ := Nat.find_spec hex_inf
    have hj₀_lt : j₀ < φ.1.size := by
      obtain ⟨k, hk⟩ := hj₀_freq.exists; rw [← hk]; exact hqn_lt k
    have hge_ev : ∀ᶠ k in atTop, j₀ ≤ qn k := by
      have hsmall : ∀ i < j₀, ∀ᶠ k in atTop, qn k ≠ i := fun i hi => by
        simpa [Filter.not_frequently] using Nat.find_min hex_inf hi
      have hbound : ∀ m ≤ j₀, ∀ᶠ k in atTop, m ≤ qn k := by
        intro m hm
        induction m with
        | zero => exact Filter.Eventually.of_forall fun _ => Nat.zero_le _
        | succ m ih =>
          refine ((ih (by omega)).and (hsmall m (by omega))).mono fun k hk => ?_
          omega
      exact hbound j₀ le_rfl
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hge_ev
    obtain ⟨k₀, hk₀_ge, hk₀_eq⟩ := (Filter.frequently_atTop.mp hj₀_freq) K₀
    obtain ⟨k₁, hk₁_ge, hk₁_eq⟩ := (Filter.frequently_atTop.mp hj₀_freq) (k₀ + 1)
    -- `j₀` must be a fixpoint binder (reached by a backward jump from `k₁ - 1`)
    have hj₀_fp : ∃ p₀ b₀, subAt φ.1 j₀ = .mu p₀ b₀ ∨ subAt φ.1 j₀ = .nu p₀ b₀ := by
      have hprev := hK₀ (k₁ - 1) (by omega)
      have hst := hqstep (k₁ - 1)
      rw [show k₁ - 1 + 1 = k₁ by omega, hk₁_eq] at hst
      rcases hst with ⟨hlt, _⟩ | ⟨_, _, p₀, b₀, hb⟩
      · omega
      · exact ⟨p₀, b₀, hb⟩
    -- After `k₀`, the play stays forever inside the subtree rooted at `j₀`
    have hstay : ∀ k ≥ k₀, j₀ ≤ qn k ∧ qn k < j₀ + (subAt φ.1 j₀).size := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero =>
        simp only [Nat.add_zero, hk₀_eq]
        exact ⟨le_rfl, by have := (subAt φ.1 j₀).size_pos; omega⟩
      | succ d ih =>
        have hprev := ih (by omega)
        have hge' := hK₀ (k₀ + d + 1) (by omega)
        rw [← Nat.add_assoc]
        refine ⟨hge', ?_⟩
        rcases hqstep (k₀ + d) with ⟨_, hlt_sub⟩ | ⟨hlt_prev, _, _⟩
        · have hsub_eq := subAt_subtree φ.1 hj₀_lt hprev.1 hprev.2
          obtain ⟨pref, suff, hplen, hsp⟩ :=
            subAt_split (subAt φ.1 j₀) (qn (k₀ + d) - j₀) (by omega)
          have hlen_eq := congrArg List.length hsp
          simp only [MuFormula.toTokens_length, List.length_append, hplen, ← hsub_eq] at hlen_eq
          omega
        · omega
    -- Priority of `i` in `A₁` is strictly dominated by `A₁.priority j₀` for all `i > j₀`
    have hprio1_at : ∀ (i : Fin (muToATA φ).states.length),
        A₁.priority i =
          if (subAt φ.1 i.1).isMu then 2 * (φ.1.size - i.1) + 1
          else if (subAt φ.1 i.1).isNu then 2 * (φ.1.size - i.1)
          else 0 := by
      intro i
      have hst := muToATA_state_getElem φ.1 i.2
      change ((muToATAStates φ.1.toTokens)[i.1]'i.2).1 = _
      rw [hst]
      cases hsub : subAt φ.1 i.1 with
      | bot | top | negVar _ | or _ _ | and _ _ | box _ | diamond _ =>
        simp
      | var p =>
        simp only [MuFormula.toTokens_var, List.getElem_cons_zero, OfNat.ofNat_ne_zero, beq_iff_eq,
          Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true, MuFormula.isMu_var, MuFormula.isNu_var]
        cases tokEnclosingBinder φ.1.toTokens i.1 p <;> simp
      | mu _ _ =>
        simp
      | nu _ _ =>
        simp
    have hprio1_j₀ : (A₁.acceptanceGame K).priority (seq k₀) =
        if (subAt φ.1 j₀).isMu then 2 * (φ.1.size - j₀) + 1 else 2 * (φ.1.size - j₀) := by
      change A₁.priority (seq k₀).1 = _
      rw [hprio1_at (seq k₀).1]
      change (if (subAt φ.1 (qn k₀)).isMu = true then 2 * (φ.1.size - qn k₀) + 1
        else if (subAt φ.1 (qn k₀)).isNu = true then 2 * (φ.1.size - qn k₀) else 0) = _
      rw [hk₀_eq]
      obtain ⟨p₀, b₀, hmu | hnu⟩ := hj₀_fp
      · rw [hmu]; simp
      · rw [hnu]; simp
    have hprio1_le : ∀ k ≥ K₀,
        (A₁.acceptanceGame K).priority (seq k) ≤ (A₁.acceptanceGame K).priority (seq k₀) := by
      intro k hk
      rw [hprio1_j₀]
      have hge' := hK₀ k hk
      change A₁.priority (seq k).1 ≤ _
      rw [hprio1_at (seq k).1]
      change (if (subAt φ.1 (qn k)).isMu = true then 2 * (φ.1.size - qn k) + 1
        else if (subAt φ.1 (qn k)).isNu = true then 2 * (φ.1.size - qn k) else 0) ≤ _
      by_cases heq : qn k = j₀
      · rw [heq]
        obtain ⟨p₀, b₀, hmu | hnu⟩ := hj₀_fp
        · rw [hmu]; simp
        · rw [hnu]; simp
      · split_ifs <;> omega
    have hwin1 : seq ∈ MaxParityWin (A₁.acceptanceGame K).priority ↔
      (subAt φ.1 j₀).isNu = true := by
      rw [maxParityWin_iff_of_dominant _ seq ((A₁.acceptanceGame K).priority (seq k₀))
        (hj₀_freq.mono fun k hk => by
          have heq : (seq k).1 = (seq k₀).1 := Fin.ext (hk.trans hk₀_eq.symm)
          simp only [AlternatingTreeAutomaton.acceptanceGame_priority, heq])
        (Filter.eventually_atTop.mpr ⟨K₀, hprio1_le⟩)]
      rw [hprio1_j₀]
      obtain ⟨p₀, b₀, hmu | hnu⟩ := hj₀_fp
      · rw [hmu]
        simp only [MuFormula.isMu_mu, MuFormula.isNu_mu, ↓reduceIte, Bool.false_eq_true, iff_false]
        intro ⟨t, ht⟩; omega
      · rw [hnu]
        simp only [MuFormula.isMu_nu, MuFormula.isNu_nu, Bool.false_eq_true, ↓reduceIte, iff_true]
        exact ⟨φ.1.size - j₀, by omega⟩
    -- In `A₂`, every state visited at `k ≥ k₀` reaches `subAt φ' j₀` inside `encodeFormula (subAt
    -- φ' j₀)`
    let ψ₀ := subAt φ' j₀
    have hψ₀_eq : ψ₀ = alphaRename base (subAt φ.1 j₀) j₀ (ancsAt φ.1 0 j₀ []) := by
      simpa [ψ₀] using subAt_alphaRename base φ.1 0 j₀ [] hj₀_lt
    have hψ₀_nf : ψ₀.NormalForm := by
      rw [hψ₀_eq]
      exact alphaRename_normalForm base (subAt φ.1 j₀) j₀ (ancsAt φ.1 0 j₀ [])
        (lt_of_le_of_lt (maxProp_subAt_le φ.1 j₀ hj₀_lt) hbase)
        (fun jp h => by
          have := (ancsAt_spec φ.1 0 j₀ [] hj₀_lt (by simp) List.Pairwise.nil).2.1 jp h; omega)
    have hmem_ψ₀ : ∀ k ≥ k₀, subAt φ' (qn k) ∈ ψ₀.subformulas := fun k hk => by
      have ⟨h1, h2⟩ := hstay k hk
      have hsz_j0' : ψ₀.size = (subAt φ.1 j₀).size := by rw [hψ₀_eq, alphaRename_size]
      have hsz_j0 : (subAt φ' j₀).size = (subAt φ.1 j₀).size := hsz_j0'
      have hsub := subAt_subtree φ' (j := j₀) (i := qn k) (by omega) h1 (by omega)
      rw [hsub]
      exact subAt_mem_subformulas ψ₀ (qn k - j₀) (by omega)
    have hstep_ψ₀ : ∀ k (hk : k ≥ k₀),
        (encodeFormula ψ₀).transEdge
          ⟨subAt φ' (qn k), hmem_ψ₀ k hk⟩ ⟨subAt φ' (qn (k + 1)), hmem_ψ₀ (k + 1) (by omega)⟩ := by
      intro k hk
      have hht := htrans (seq k).1
      have hedge := hstep k
      have htrans_A2 : A₂.transEdge (hq (seq k).1) (hq (seq (k + 1)).1) := by
        change A₁.acceptanceEdge K ((seq k).1, (seq k).2)
          ((seq (k + 1)).1, (seq (k + 1)).2) at hedge
        rw [AlternatingTreeAutomaton.acceptanceEdge_iff] at hedge
        simp only [AlternatingTreeAutomaton.transEdge_iff]
        cases h1 : A₁.trans (seq k).1 <;> cases h2 : A₂.trans (hq (seq k).1) <;>
          simp only [h1, h2] at hht hedge ⊢
        · rcases hedge with ⟨rfl, _⟩; simp [hht]
        · rcases hedge with ⟨rfl, _⟩; simp [hht]
        · rcases hedge with ⟨rfl, _⟩; simp [hht]
        · rcases hedge with ⟨rfl | rfl, _⟩
          · simp [hht.1]
          · simp [hht.2]
        · rcases hedge with ⟨rfl | rfl, _⟩
          · simp [hht.1]
          · simp [hht.2]
      -- Lift `A₂.transEdge` (in `φ'`) to `(encodeFormula ψ₀).transEdge` (in `ψ₀`)
      suffices ∀ (f : MuFormula ℕ) (hf : f ∈ ψ₀.subformulas) (hf' : f ∈ φ'.subformulas),
          (encodeFormula φ').transEdge ⟨f, hf'⟩
            ⟨subAt φ' (qn (k + 1)), subAt_mem_subformulas φ' (qn (k + 1)) (by
              have := hqn_lt (k + 1); omega)⟩ →
          (encodeFormula ψ₀).transEdge ⟨f, hf⟩
            ⟨subAt φ' (qn (k + 1)), hmem_ψ₀ (k + 1) (by omega)⟩ from
        this (subAt φ' (qn k)) (hmem_ψ₀ k hk) _ htrans_A2
      intro f hf hf' htr
      simp only [AlternatingTreeAutomaton.transEdge_iff, encodeFormula_trans] at htr ⊢
      cases f with
      | bot | top | negVar _ => simp at htr
      | or a b | and a b | box a | diamond a | mu _ a | nu _ a =>
        simpa [Subtype.ext_iff] using htr
      | var x =>
        rw [encodeTransition_var] at htr ⊢
        have hbd_next : (subAt φ' (qn (k + 1))).boundVar? = some x := by
          by_cases hfr : x ∈ φ'.freeVars
          · rw [encodeVarTrans_of_free hfr] at htr; simp at htr
          · cases hfb : MuFormula.findBinder x φ' with
            | none => rw [encodeVarTrans_of_none hfr hfb] at htr; simp at htr
            | some θ =>
              rw [encodeVarTrans_of_binder hfr hfb] at htr
              simp only [TransitionCond.mentions_state, Subtype.ext_iff] at htr
              rw [htr]; exact (MuFormula.findBinder_spec hfb).2
        have hx_bd : x ∈ ψ₀.boundVars :=
          MuFormula.mem_boundVars_iff_exists_binder.mpr
            ⟨subAt φ' (qn (k + 1)), hmem_ψ₀ (k + 1) (by omega), hbd_next⟩
        have hx_nfr : x ∉ ψ₀.freeVars :=
          Finset.disjoint_right.mp hψ₀_nf.disjointFreeBound hx_bd
        have hfb_ψ₀ : MuFormula.findBinder x ψ₀ = some (subAt φ' (qn (k + 1))) :=
          MuFormula.findBinder_eq_some_of_normalForm hψ₀_nf (hmem_ψ₀ (k + 1) (by omega)) hbd_next
        rw [encodeVarTrans_of_binder hx_nfr hfb_ψ₀]
        simp
    have hprio2_le : ∀ k ≥ k₀,
        (A₂.acceptanceGame K).priority ((seq.map h) k) ≤ formulaPriority ψ₀ := by
      intro k hk
      obtain ⟨n, hnk, hnq⟩ := (Filter.frequently_atTop.mp hj₀_freq) k
      have hreach : Relation.ReflTransGen (encodeFormula ψ₀).transEdge
          ⟨subAt φ' (qn k), hmem_ψ₀ k hk⟩ ⟨ψ₀, MuFormula.self_mem_subformulas _⟩ := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
        have hgen : ∀ m, Relation.ReflTransGen (encodeFormula ψ₀).transEdge
            ⟨subAt φ' (qn k), hmem_ψ₀ k hk⟩
            ⟨subAt φ' (qn (k + m)), hmem_ψ₀ (k + m) (by omega)⟩ := by
          intro m
          induction m with
          | zero => exact Relation.ReflTransGen.refl
          | succ m ih => exact ih.tail (hstep_ψ₀ (k + m) (by omega))
        have hfinal := hgen d
        have hsub_eq : (⟨subAt φ' (qn (k + d)), hmem_ψ₀ (k + d) (by omega)⟩ : SubformulaState ψ₀) =
            ⟨ψ₀, MuFormula.self_mem_subformulas _⟩ := by
          apply Subtype.ext; simp [ψ₀, hnq]
        exact hsub_eq ▸ hfinal
      change formulaPriority (subAt φ' (qn k)) ≤ formulaPriority ψ₀
      suffices ∀ (ψ : MuFormula ℕ) (hψnf : ψ.NormalForm) (hψm : subAt φ' (qn k) ∈ ψ.subformulas),
          Relation.ReflTransGen (encodeFormula ψ).transEdge
            ⟨subAt φ' (qn k), hψm⟩ ⟨ψ, MuFormula.self_mem_subformulas ψ⟩ →
          (∃ x body, ψ = .mu x body ∨ ψ = .nu x body) →
          formulaPriority (subAt φ' (qn k)) ≤ formulaPriority ψ from
        this ψ₀ hψ₀_nf (hmem_ψ₀ k hk) hreach (by
          obtain ⟨p₀, b₀, hmu | hnu⟩ := hj₀_fp
          · exact ⟨base + j₀, _, Or.inl (by rw [hψ₀_eq, hmu]; rfl)⟩
          · exact ⟨base + j₀, _, Or.inr (by rw [hψ₀_eq, hnu]; rfl)⟩)
      rintro ψ hψnf hψm hr ⟨x, body, rfl | rfl⟩
      · exact formulaPriority_le_of_reaches_mu hψnf ⟨subAt φ' (qn k), hψm⟩ hr
      · exact formulaPriority_le_of_reaches_nu hψnf ⟨subAt φ' (qn k), hψm⟩ hr
    have hwin2 : seq.map h ∈ MaxParityWin (A₂.acceptanceGame K).priority ↔
        (subAt φ.1 j₀).isNu = true := by
      rw [maxParityWin_iff_of_dominant _ (seq.map h) (formulaPriority ψ₀)
        (hj₀_freq.mono fun k hk => by
          change formulaPriority (subAt φ' (qn k)) = formulaPriority ψ₀
          rw [hk])
        (Filter.eventually_atTop.mpr ⟨k₀, hprio2_le⟩)]
      obtain ⟨p₀, b₀, hmu | hnu⟩ := hj₀_fp
      · have hψ₀_mu : ψ₀ = .mu (base + j₀)
            (alphaRename base b₀ (j₀ + 1) (ancsAt φ.1 0 j₀ [] ++ [(j₀, p₀)])) := by
          rw [hψ₀_eq, hmu]; rfl
        rw [hmu, hψ₀_mu]
        simp only [MuFormula.isNu_mu, Bool.false_eq_true, iff_false]
        exact Nat.not_even_iff_odd.mpr (odd_formulaPriority_mu _ _)
      · have hψ₀_nu : ψ₀ = .nu (base + j₀)
            (alphaRename base b₀ (j₀ + 1) (ancsAt φ.1 0 j₀ [] ++ [(j₀, p₀)])) := by
          rw [hψ₀_eq, hnu]; rfl
        rw [hnu, hψ₀_nu]
        simp only [MuFormula.isNu_nu, iff_true]
        exact even_formulaPriority_nu _ _
    exact hwin1.trans hwin2.symm

/-! ### Part 4: Polynomial-Time Reduction and `UP ∩ co-UP` Model Checking -/

/-- Polynomial-time reduction from `muModelChecking` to `ataWordProblem`. -/
theorem muModelChecking_polyTimeReducible :
    PolyTimeReducible encFinMuMCInst encFinATAWordInst muModelChecking ataWordProblem := by
  rw [polyTimeReducible_iff_manyOneReducibleBy]
  refine ⟨fun p => (muToATA p.1, p.2), ?_, fun p => ?_⟩
  · exact (cip_muToATA.comp' (ComputableInPolyTime.fst encFinMuFormula encFinKripkeInst)).prod
      (ComputableInPolyTime.snd encFinMuFormula encFinKripkeInst)
  · exact (muToATA_accepts_iff p.1 p.2.toFinTS.toTransitionSystem ⟨p.2.init, p.2.hinit⟩).symm

/-- **Section 7 Theorem (`main.tex:700-709`, item 2)**:
Modal $\mu$-calculus model checking lies in `UP ∩ co-UP`. -/
theorem muModelChecking_mem_UP_inter_coUP :
    muModelChecking ∈ UP encFinMuMCInst ∩ coUP encFinMuMCInst :=
  ⟨muModelChecking_polyTimeReducible.mem_UP ataWordProblem_mem_UP_inter_coUP.1,
   muModelChecking_polyTimeReducible.mem_coUP ataWordProblem_mem_UP_inter_coUP.2⟩

end Papers.arxiv_1602_00912
