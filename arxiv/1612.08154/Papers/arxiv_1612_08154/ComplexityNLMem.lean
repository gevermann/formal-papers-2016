module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Angluin, Udi Boker, Dana Fisman,
   "Families of DFAs as Acceptors of $\omega$-Regular Languages", arXiv:1612.08154,
   https://arxiv.org/abs/1612.08154, DOI: https://doi.org/10.23638/LMCS-14(1:15)2018. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_08154.ComplexityNLGraph
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import Mathlib.Tactic.Linarith

/-!
# Logspace Reduction for FDFA Non-Emptiness (`NL` Membership)

This file constructs the deterministic logspace counter program `nonEmptyToSTCONWriter` that
computes `nonEmptyToSTCON : FinFDFA → STCONInstance` from `ComplexityNLGraph.lean`, proves
`computableInLogSpace_nonEmptyToSTCON`, and deduces `fdfaNonEmptiness_mem_NL`
(`thm:non-emptiness`, `main.tex:460-471`) by reducing to `STCON ∈ NL`.

## Main results

- `Papers.arxiv_1612_08154.fdfaNonEmptiness_mem_NL`:
  `fdfaNonEmptiness ∈ Cslib.Complexity.NL encFinFDFA`.
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.CounterProgram
open _root_.Turing.CounterProgram.Expr _root_.Turing.CounterProgram.Instr

public section

/-! ### Counter-program gadgets for `nonEmptyToSTCONWriter` -/

private theorem flatMap_const_eq_replicate (N : ℕ) (b : Bool) :
    (List.range N).flatMap (fun _ => [b]) = List.replicate N b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, List.replicate_succ']

private def emitZerosCode (b u : ℕ) (bound : Expr) (next : ℕ) : List Instr :=
  forCode b u bound (b + 3) next ++ [emit false (b + 2)]

private theorem reachesOut_emitZerosCode {P : CounterProgram} {w : List Bool} {B b u next N : ℕ}
    {bound : Expr} (hcode : P.CodeAt b (emitZerosCode b u bound next))
    (hNB : N ≤ B) (regs₀ : List ℕ) (hu : u < regs₀.length) (hB₀ : ∀ r ∈ regs₀, r ≤ B)
    (hbound : ∀ regs, regs.length = regs₀.length →
      (∀ i < u, regs.getD i 0 = regs₀.getD i 0) → bound.eval regs = N) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs₀) (next, regs') (List.replicate N false) ∧
      regs'.length = regs₀.length ∧ (∀ i < u, regs'.getD i 0 = regs₀.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  have hi (i : ℕ) (h : i < 4) := hcode i (by simpa [emitZerosCode, forCode] using h)
  have hfor : P.CodeAt b (forCode b u bound (b + 3) next) := by
    rw [emitZerosCode, codeAt_append] at hcode; exact hcode.1
  obtain ⟨regs', hr, hl, hp, hB⟩ := reachesOut_forCode_pres (w := w) hfor hNB regs₀ hu hB₀ hbound
    (fun _ => [false]) (fun _ _ rg hl hp hku hB =>
      ⟨rg, ReachesOut.emit (hi 3 (by omega)) hB (.refl _), hl, hp, hku, hB⟩)
  exact ⟨regs', hr.of_eq (flatMap_const_eq_replicate N false), hl, hp, hB⟩

private def emitUnaryCode (b u : ℕ) (bound : Expr) : List Instr :=
  forCode b u bound (b + 3) (b + 4) ++ [emit true (b + 2), emit false (b + 5)]

private theorem reachesOut_emitUnaryCode {P : CounterProgram} {w : List Bool} {B b u N : ℕ}
    {bound : Expr} (hcode : P.CodeAt b (emitUnaryCode b u bound))
    (hNB : N ≤ B) (regs₀ : List ℕ) (hu : u < regs₀.length) (hB₀ : ∀ r ∈ regs₀, r ≤ B)
    (hbound : ∀ regs, regs.length = regs₀.length →
      (∀ i < u, regs.getD i 0 = regs₀.getD i 0) → bound.eval regs = N) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs₀) (b + 5, regs')
        (List.replicate N true ++ [false]) ∧
      regs'.length = regs₀.length ∧ (∀ i < u, regs'.getD i 0 = regs₀.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  have hi (i : ℕ) (h : i < 5) := hcode i (by simpa [emitUnaryCode, forCode] using h)
  have hfor : P.CodeAt b (forCode b u bound (b + 3) (b + 4)) := by
    rw [emitUnaryCode, codeAt_append] at hcode; exact hcode.1
  obtain ⟨regs', hr, hl, hp, hB⟩ := reachesOut_forCode_pres (w := w) hfor hNB regs₀ hu hB₀ hbound
    (fun _ => [true]) (fun _ _ rg hl hp hku hB =>
      ⟨rg, ReachesOut.emit (hi 3 (by omega)) hB (.refl _), hl, hp, hku, hB⟩)
  refine ⟨regs', (hr.trans (ReachesOut.emit (hi 4 (by omega)) hB (.refl _))).of_eq ?_, hl, hp, hB⟩
  rw [flatMap_const_eq_replicate]

private def emitReadBitCode (b : ℕ) (addr : Expr) (next : ℕ) : List Instr :=
  [read addr (b + 1) (b + 2) (b + 2),
   emit true next,
   emit false next]

private theorem reachesOut_emitReadBitCode {P : CounterProgram} {w : List Bool} {B b next : ℕ}
    {addr : Expr} {regs : List ℕ} {bit : Bool}
    (hcode : P.CodeAt b (emitReadBitCode b addr next)) (hB : ∀ r ∈ regs, r ≤ B)
    (hread : w[addr.eval regs]? = some bit) :
    P.ReachesOut w (P.Active B) (b, regs) (next, regs) [bit] := by
  have hi (i : ℕ) (h : i < 3) := hcode i (by simpa [emitReadBitCode] using h)
  refine ReachesOut.read (hi 0 (by omega)) hB ?_
  rw [hread]
  cases bit
  · exact ReachesOut.emit (hi 2 (by omega)) hB (.refl _)
  · exact ReachesOut.emit (hi 1 (by omega)) hB (.refl _)

private def emitCondReadBitCode (b : ℕ) (e1 e2 addr : Expr) (next : ℕ) : List Instr :=
  [lt e1 e2 (b + 4) (b + 1),
   lt e2 e1 (b + 4) (b + 2),
   read addr (b + 3) (b + 4) (b + 4),
   emit true next,
   emit false next]

private theorem reachesOut_emitCondReadBitCode {P : CounterProgram} {w : List Bool} {B b next : ℕ}
    {e1 e2 addr : Expr} {regs : List ℕ} {v1 v2 : ℕ} {bit : Bool}
    (hcode : P.CodeAt b (emitCondReadBitCode b e1 e2 addr next)) (hB : ∀ r ∈ regs, r ≤ B)
    (he1 : e1.eval regs = v1) (he2 : e2.eval regs = v2)
    (hread : v1 = v2 → w[addr.eval regs]? = some bit) :
    P.ReachesOut w (P.Active B) (b, regs) (next, regs) [decide (v1 = v2) && bit] := by
  have hi (i : ℕ) (h : i < 5) := hcode i (by simpa [emitCondReadBitCode] using h)
  by_cases heq : v1 = v2
  · refine ReachesOut.lt (hi 0 (by omega)) hB ?_
    simp only [he1, he2, heq, lt_irrefl, ↓reduceIte]
    refine ReachesOut.lt (hi 1 (by omega)) hB ?_
    simp only [he1, he2, heq, lt_irrefl, ↓reduceIte]
    refine ReachesOut.read (hi 2 (by omega)) hB ?_
    rw [hread heq]
    cases bit
    · simp only [decide_true, Bool.true_and]
      exact ReachesOut.emit (hi 4 (by omega)) hB (.refl _)
    · simp only [decide_true, Bool.true_and]
      exact ReachesOut.emit (hi 3 (by omega)) hB (.refl _)
  · simp only [heq, decide_false, Bool.false_and]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · refine ReachesOut.lt (hi 0 (by omega)) hB ?_
      simp only [he1, he2, hlt, ↓reduceIte]
      exact ReachesOut.emit (hi 4 (by omega)) hB (.refl _)
    · refine ReachesOut.lt (hi 0 (by omega)) hB ?_
      simp only [he1, he2, Nat.not_lt.mpr (le_of_lt hgt), ↓reduceIte]
      refine ReachesOut.lt (hi 1 (by omega)) hB ?_
      simp only [he1, he2, hgt, ↓reduceIte]
      exact ReachesOut.emit (hi 4 (by omega)) hB (.refl _)

private def emitExistsRead1Code (b aReg : ℕ) (alphaExpr addr : Expr) (next : ℕ) : List Instr :=
  [assign aReg (const 0) (b + 1),
   lt (reg aReg) alphaExpr (b + 2) (b + 5),
   read addr (b + 4) (b + 3) (b + 3),
   assign aReg (add (reg aReg) (const 1)) (b + 1),
   emit true next,
   emit false next]

private theorem getD_set_self_lt' (l : List ℕ) {r : ℕ} (hr : r < l.length) (v : ℕ) :
    (l.set r v).getD r 0 = v := by
  simp [List.getD_eq_getElem?_getD, hr]

private theorem getD_set_ne_idx' (l : List ℕ) {r i : ℕ} (hne : i ≠ r) (v : ℕ) :
    (l.set r v).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

private theorem getD_set9_0 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 0 0 = l.getD 0 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_1 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 1 0 = l.getD 1 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_2 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 2 0 = l.getD 2 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_3 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 3 0 = l.getD 3 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_4 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 4 0 = l.getD 4 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_5 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 5 0 = l.getD 5 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_6 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 6 0 = l.getD 6 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_7 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 7 0 = l.getD 7 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_8 (l : List ℕ) (v : ℕ) : (l.set 9 v).getD 8 0 = l.getD 8 0 :=
  getD_set_ne_idx' l (by decide) v

private theorem getD_set9_self (l : List ℕ) (hl : 9 < l.length) (v : ℕ) :
    (l.set 9 v).getD 9 0 = v :=
  getD_set_self_lt' l hl v

private theorem forall_mem_set_le_B' {B r v : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x ≤ B) (hv : v ≤ B) :
    ∀ x ∈ l.set r v, x ≤ B := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
  · exact hl x hmem
  · exact hv

private theorem list_set_set_self' (l : List ℕ) (r a b : ℕ) :
    (l.set r a).set r b = l.set r b := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  by_cases h : i = r
  · subst h; simp
  · simp [List.getElem_set_ne (Ne.symm h)]

private theorem reachesOut_emitExistsRead1Code {P : CounterProgram} {w : List Bool}
    {B b aReg next alpha : ℕ} {alphaExpr addr : Expr} (f : Fin alpha → Bool)
    (hcode : P.CodeAt b (emitExistsRead1Code b aReg alphaExpr addr next))
    (hαB : alpha ≤ B) {regs : List ℕ} (haR : aReg < regs.length) (hB : ∀ r ∈ regs, r ≤ B)
    (halpha : ∀ j ≤ alpha, alphaExpr.eval (regs.set aReg j) = alpha)
    (hread : ∀ (j : ℕ) (hj : j < alpha), w[addr.eval (regs.set aReg j)]? = some (f ⟨j, hj⟩)) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs) (next, regs')
        [decide (∃ a : Fin alpha, f a = true)] ∧
      regs'.length = regs.length ∧ (∀ i ≠ aReg, regs'.getD i 0 = regs.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  have hi (i : ℕ) (h : i < 6) := hcode i (by simpa [emitExistsRead1Code] using h)
  have hloop : ∀ (k : ℕ) (hk : k ≤ alpha),
      (∀ (j : ℕ) (hj : j < k), f ⟨j, lt_of_lt_of_le hj hk⟩ = false) →
      ∃ regs', P.ReachesOut w (P.Active B) (b + 1, regs.set aReg k) (next, regs')
          [decide (∃ a : Fin alpha, f a = true)] ∧
        regs'.length = regs.length ∧ (∀ i ≠ aReg, regs'.getD i 0 = regs.getD i 0) ∧
        ∀ r ∈ regs', r ≤ B := by
    intro k hk
    refine Nat.decreasingInduction
      (motive := fun k hk =>
        (∀ (j : ℕ) (hj : j < k), f ⟨j, lt_of_lt_of_le hj hk⟩ = false) →
        ∃ regs', P.ReachesOut w (P.Active B) (b + 1, regs.set aReg k) (next, regs')
            [decide (∃ a : Fin alpha, f a = true)] ∧
          regs'.length = regs.length ∧ (∀ i ≠ aReg, regs'.getD i 0 = regs.getD i 0) ∧
          ∀ r ∈ regs', r ≤ B)
      (fun k hk ih hprev => ?_) (fun hprev => ?_) hk
    · have hkB : ∀ r ∈ regs.set aReg k, r ≤ B := forall_mem_set_le_B' hB (by omega)
      have hlt : P.ReachesOut w (P.Active B) (b + 1, regs.set aReg k)
          (b + 2, regs.set aReg k) [] := by
        refine ReachesOut.lt (hi 1 (by omega)) hkB ?_
        simp only [eval_reg, getD_set_self_lt' regs haR, halpha k (le_of_lt hk), hk, ↓reduceIte]
        exact .refl _
      cases hf : f ⟨k, hk⟩ with
      | true =>
        have hex : ∃ a : Fin alpha, f a = true := ⟨⟨k, hk⟩, hf⟩
        refine ⟨regs.set aReg k, ?_, by simp, fun i hne => getD_set_ne_idx' regs hne k, hkB⟩
        simp only [hex, decide_true]
        refine (hlt.trans (ReachesOut.read (hi 2 (by omega)) hkB ?_)).of_eq rfl
        rw [hread k hk, hf, readLabel]
        exact ReachesOut.emit (hi 4 (by omega)) hkB (.refl _)
      | false =>
        have hprev' : ∀ (j : ℕ) (hj : j < k + 1),
            f ⟨j, lt_of_lt_of_le hj (Nat.succ_le_of_lt hk)⟩ = false := by
          intro j hj
          by_cases hjk : j < k
          · exact hprev j hjk
          · have : j = k := by omega
            subst this; exact hf
        obtain ⟨regs', hr', hl', hp', hB'⟩ := ih hprev'
        have hstep : P.ReachesOut w (P.Active B) (b + 2, regs.set aReg k)
            (b + 1, regs.set aReg (k + 1)) [] := by
          refine ReachesOut.read (hi 2 (by omega)) hkB ?_
          rw [hread k hk, hf, readLabel]
          refine ReachesOut.assign (hi 3 (by omega)) hkB ?_
          simp only [eval_add, eval_reg, eval_const, getD_set_self_lt' regs haR, list_set_set_self']
          exact .refl _
        exact ⟨regs', (hlt.trans (hstep.trans hr')).of_eq rfl, hl', hp', hB'⟩
    · have hno : ¬ ∃ a : Fin alpha, f a = true := by
        rintro ⟨a, ha⟩
        have := hprev a.val a.isLt
        rw [Fin.eta] at this
        rw [ha] at this
        exact Bool.false_ne_true this.symm
      have hαB' : ∀ r ∈ regs.set aReg alpha, r ≤ B := forall_mem_set_le_B' hB hαB
      refine ⟨regs.set aReg alpha, ?_, by simp, fun i hne => getD_set_ne_idx' regs hne alpha, hαB'⟩
      simp only [hno, decide_false]
      refine ReachesOut.lt (hi 1 (by omega)) hαB' ?_
      simp only [eval_reg, getD_set_self_lt' regs haR, halpha alpha le_rfl, lt_irrefl, ↓reduceIte]
      exact ReachesOut.emit (hi 5 (by omega)) hαB' (.refl _)
  obtain ⟨regs', hr', hl', hp', hB'⟩ := hloop 0 (Nat.zero_le _) (fun _ hj => absurd hj (by omega))
  refine ⟨regs', ?_, hl', hp', hB'⟩
  refine ReachesOut.assign (hi 0 (by omega)) hB ?_
  simp only [eval_const]
  exact hr'

private def emitExistsRead2Code (b aReg : ℕ) (alphaExpr e1 e2 addr1 addr2 : Expr) (next : ℕ) :
    List Instr :=
  [lt e1 e2 (b + 8) (b + 1),
   lt e2 e1 (b + 8) (b + 2),
   assign aReg (const 0) (b + 3),
   lt (reg aReg) alphaExpr (b + 4) (b + 8),
   read addr1 (b + 5) (b + 6) (b + 6),
   read addr2 (b + 7) (b + 6) (b + 6),
   assign aReg (add (reg aReg) (const 1)) (b + 3),
   emit true next,
   emit false next]

private theorem reachesOut_emitExistsRead2Code {P : CounterProgram} {w : List Bool}
    {B b aReg next alpha v1 v2 : ℕ} {alphaExpr e1 e2 addr1 addr2 : Expr}
    (f1 f2 : Fin alpha → Bool)
    (hcode : P.CodeAt b (emitExistsRead2Code b aReg alphaExpr e1 e2 addr1 addr2 next))
    (hαB : alpha ≤ B) {regs : List ℕ} (haR : aReg < regs.length) (hB : ∀ r ∈ regs, r ≤ B)
    (he1 : e1.eval regs = v1) (he2 : e2.eval regs = v2)
    (halpha : v1 = v2 → ∀ j ≤ alpha, alphaExpr.eval (regs.set aReg j) = alpha)
    (hread1 : v1 = v2 → ∀ (j : ℕ) (hj : j < alpha),
      w[addr1.eval (regs.set aReg j)]? = some (f1 ⟨j, hj⟩))
    (hread2 : v1 = v2 → ∀ (j : ℕ) (hj : j < alpha),
      w[addr2.eval (regs.set aReg j)]? = some (f2 ⟨j, hj⟩)) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs) (next, regs')
        [decide (v1 = v2) && decide (∃ a : Fin alpha, f1 a = true ∧ f2 a = true)] ∧
      regs'.length = regs.length ∧ (∀ i ≠ aReg, regs'.getD i 0 = regs.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  have hi (i : ℕ) (h : i < 9) := hcode i (by simpa [emitExistsRead2Code] using h)
  by_cases heq : v1 = v2
  · simp only [heq, decide_true, Bool.true_and]
    have hloop : ∀ (k : ℕ) (hk : k ≤ alpha),
        (∀ (j : ℕ) (hj : j < k), (f1 ⟨j, lt_of_lt_of_le hj hk⟩ &&
            f2 ⟨j, lt_of_lt_of_le hj hk⟩) = false) →
        ∃ regs', P.ReachesOut w (P.Active B) (b + 3, regs.set aReg k) (next, regs')
            [decide (∃ a : Fin alpha, f1 a = true ∧ f2 a = true)] ∧
          regs'.length = regs.length ∧ (∀ i ≠ aReg, regs'.getD i 0 = regs.getD i 0) ∧
          ∀ r ∈ regs', r ≤ B := by
      intro k hk
      refine Nat.decreasingInduction
        (motive := fun k hk =>
          (∀ (j : ℕ) (hj : j < k), (f1 ⟨j, lt_of_lt_of_le hj hk⟩ &&
              f2 ⟨j, lt_of_lt_of_le hj hk⟩) = false) →
          ∃ regs', P.ReachesOut w (P.Active B) (b + 3, regs.set aReg k) (next, regs')
              [decide (∃ a : Fin alpha, f1 a = true ∧ f2 a = true)] ∧
            regs'.length = regs.length ∧ (∀ i ≠ aReg, regs'.getD i 0 = regs.getD i 0) ∧
            ∀ r ∈ regs', r ≤ B)
        (fun k hk ih hprev => ?_) (fun hprev => ?_) hk
      · have hkB : ∀ r ∈ regs.set aReg k, r ≤ B := forall_mem_set_le_B' hB (by omega)
        have hlt : P.ReachesOut w (P.Active B) (b + 3, regs.set aReg k)
            (b + 4, regs.set aReg k) [] := by
          refine ReachesOut.lt (hi 3 (by omega)) hkB ?_
          simp only [eval_reg, getD_set_self_lt' regs haR, halpha heq k (le_of_lt hk), hk,
            ↓reduceIte]
          exact .refl _
        cases hf1 : f1 ⟨k, hk⟩ with
        | false =>
          have hprev' : ∀ (j : ℕ) (hj : j < k + 1),
              (f1 ⟨j, lt_of_lt_of_le hj (Nat.succ_le_of_lt hk)⟩ &&
                f2 ⟨j, lt_of_lt_of_le hj (Nat.succ_le_of_lt hk)⟩) = false := by
            intro j hj
            by_cases hjk : j < k
            · exact hprev j hjk
            · have : j = k := by omega
              subst this; simp [hf1]
          obtain ⟨regs', hr', hl', hp', hB'⟩ := ih hprev'
          have hstep : P.ReachesOut w (P.Active B) (b + 4, regs.set aReg k)
              (b + 3, regs.set aReg (k + 1)) [] := by
            refine ReachesOut.read (hi 4 (by omega)) hkB ?_
            rw [hread1 heq k hk, hf1, readLabel]
            refine ReachesOut.assign (hi 6 (by omega)) hkB ?_
            simp only [eval_add, eval_reg, eval_const, getD_set_self_lt' regs haR,
              list_set_set_self']
            exact .refl _
          exact ⟨regs', (hlt.trans (hstep.trans hr')).of_eq rfl, hl', hp', hB'⟩
        | true =>
          cases hf2 : f2 ⟨k, hk⟩ with
          | true =>
            have hex : ∃ a : Fin alpha, f1 a = true ∧ f2 a = true := ⟨⟨k, hk⟩, hf1, hf2⟩
            refine ⟨regs.set aReg k, ?_, by simp, fun i hne => getD_set_ne_idx' regs hne k, hkB⟩
            simp only [hex, decide_true]
            refine (hlt.trans (ReachesOut.read (hi 4 (by omega)) hkB ?_)).of_eq rfl
            rw [hread1 heq k hk, hf1, readLabel]
            refine ReachesOut.read (hi 5 (by omega)) hkB ?_
            rw [hread2 heq k hk, hf2, readLabel]
            exact ReachesOut.emit (hi 7 (by omega)) hkB (.refl _)
          | false =>
            have hprev' : ∀ (j : ℕ) (hj : j < k + 1),
                (f1 ⟨j, lt_of_lt_of_le hj (Nat.succ_le_of_lt hk)⟩ &&
                  f2 ⟨j, lt_of_lt_of_le hj (Nat.succ_le_of_lt hk)⟩) = false := by
              intro j hj
              by_cases hjk : j < k
              · exact hprev j hjk
              · have : j = k := by omega
                subst this; simp [hf2]
            obtain ⟨regs', hr', hl', hp', hB'⟩ := ih hprev'
            have hstep : P.ReachesOut w (P.Active B) (b + 4, regs.set aReg k)
                (b + 3, regs.set aReg (k + 1)) [] := by
              refine ReachesOut.read (hi 4 (by omega)) hkB ?_
              rw [hread1 heq k hk, hf1, readLabel]
              refine ReachesOut.read (hi 5 (by omega)) hkB ?_
              rw [hread2 heq k hk, hf2, readLabel]
              refine ReachesOut.assign (hi 6 (by omega)) hkB ?_
              simp only [eval_add, eval_reg, eval_const, getD_set_self_lt' regs haR,
                list_set_set_self']
              exact .refl _
            exact ⟨regs', (hlt.trans (hstep.trans hr')).of_eq rfl, hl', hp', hB'⟩
      · have hno : ¬ ∃ a : Fin alpha, f1 a = true ∧ f2 a = true := by
          rintro ⟨a, ha1, ha2⟩
          have := hprev a.val a.isLt
          rw [Fin.eta] at this
          rw [ha1, ha2] at this
          exact Bool.false_ne_true this.symm
        have hαB' : ∀ r ∈ regs.set aReg alpha, r ≤ B := forall_mem_set_le_B' hB hαB
        refine ⟨regs.set aReg alpha, ?_, by simp,
          fun i hne => getD_set_ne_idx' regs hne alpha, hαB'⟩
        simp only [hno, decide_false]
        refine ReachesOut.lt (hi 3 (by omega)) hαB' ?_
        simp only [eval_reg, getD_set_self_lt' regs haR, halpha heq alpha le_rfl, lt_irrefl,
          ↓reduceIte]
        exact ReachesOut.emit (hi 8 (by omega)) hαB' (.refl _)
    obtain ⟨regs', hr', hl', hp', hB'⟩ := hloop 0 (Nat.zero_le _) (fun _ hj => absurd hj (by omega))
    refine ⟨regs', ?_, hl', hp', hB'⟩
    refine ReachesOut.lt (hi 0 (by omega)) hB ?_
    simp only [he1, he2, heq, lt_irrefl, ↓reduceIte]
    refine ReachesOut.lt (hi 1 (by omega)) hB ?_
    simp only [he1, he2, heq, lt_irrefl, ↓reduceIte]
    refine ReachesOut.assign (hi 2 (by omega)) hB ?_
    simp only [eval_const]
    exact hr'
  · refine ⟨regs, ?_, rfl, fun _ _ => rfl, hB⟩
    simp only [heq, decide_false, Bool.false_and]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · refine ReachesOut.lt (hi 0 (by omega)) hB ?_
      simp only [he1, he2, hlt, ↓reduceIte]
      exact ReachesOut.emit (hi 8 (by omega)) hB (.refl _)
    · refine ReachesOut.lt (hi 0 (by omega)) hB ?_
      simp only [he1, he2, Nat.not_lt.mpr (le_of_lt hgt), ↓reduceIte]
      refine ReachesOut.lt (hi 1 (by omega)) hB ?_
      simp only [he1, he2, hgt, ↓reduceIte]
      exact ReachesOut.emit (hi 8 (by omega)) hB (.refl _)

/-! ### Deterministic logspace writer for `nonEmptyToSTCON` -/

private def exprNEStruct (e : Expr) : Expr := add (mul (const 2) e) (const 1)

private def exprNEAcc (idx : Expr) : Expr :=
  add (add (mul (const 2) (exprStructLen (reg 0) (reg 1) (reg 2))) (const 1)) idx

private def exprNENK : Expr := mul (reg 1) (reg 2)

private def exprNENNK : Expr := mul (mul (reg 1) (reg 1)) (reg 2)

private def exprNEV : Expr := add (add (add (const 2) (reg 1)) exprNENK) exprNENNK

/-- Deterministic logspace counter program computing `nonEmptyToSTCON` (registers `0..9`:
`alpha, n, k, u_qc, u_q, u_p, v_qc, v_q, v_p, a`). -/
private def nonEmptyToSTCONWriter : CounterProgram where
  code := List.flatten [
    -- 0..5: read header (alpha, n, k)
    [read (exprNEStruct (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0,
     read (exprNEStruct (add (add (reg 0) (const 1)) (reg 1))) 3 4 4,
     assign 1 (add (reg 1) (const 1)) 2,
     read (exprNEStruct (add (add (add (add (reg 0) (const 1)) (reg 1)) (const 1)) (reg 2)))
       5 6 6,
     assign 2 (add (reg 2) (const 1)) 4],
    -- 6..10: emit 1^V 0
    emitUnaryCode 6 6 exprNEV,
    -- 11..13: emit 0 1 0 (s = 0, t = 1)
    [emit false 12, emit true 13, emit false 14],
    -- 14..25: Row 0 (src)
    [emit false 15, emit false 16],
    forCode 16 6 (reg 1) 19 22,
    emitReadBitCode 19 (exprNEStruct (add (exprOffInitQ (reg 0) (reg 1) (reg 2)) (reg 6))) 18,
    emitZerosCode 22 6 (add exprNENK exprNENNK) 26,
    -- 26..29: Row 1 (dst)
    emitZerosCode 26 6 exprNEV 30,
    -- 30..58: Rows P1 q
    forCode 30 3 (reg 1) 33 59,
    [emit false 34, emit false 35],
    forCode 35 6 (reg 1) 38 44,
    emitExistsRead1Code 38 9 (reg 0)
      (exprNEStruct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 3) (reg 0)) (reg 9)) (reg 1)) (reg 6)))) 37,
    forCode 44 6 (reg 1) 47 55,
    forCode 47 8 (reg 2) 50 46,
    emitCondReadBitCode 50 (reg 6) (reg 3)
      (exprNEStruct (add (exprOffInitP (reg 0) (reg 1) (reg 2))
        (add (mul (reg 3) (reg 2)) (reg 8)))) 49,
    emitZerosCode 55 6 exprNENNK 32,
    -- 59..86: Rows P2_0 qc p
    forCode 59 3 (reg 1) 62 87,
    forCode 62 5 (reg 2) 65 61,
    emitZerosCode 65 6 (add (add (const 2) (reg 1)) exprNENK) 69,
    forCode 69 6 (reg 1) 72 64,
    forCode 72 7 (reg 1) 75 71,
    forCode 75 8 (reg 2) 78 74,
    emitExistsRead2Code 78 9 (reg 0) (reg 6) (reg 3)
      (exprNEStruct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 3) (reg 0)) (reg 9)) (reg 1)) (reg 7))))
      (exprNEStruct (add (exprOffTrP (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (add (mul (reg 3) (reg 2)) (reg 5)) (reg 0)) (reg 9)) (reg 2))
          (reg 8)))) 77,
    -- 87..123: Rows P2_1 qc q p
    forCode 87 3 (reg 1) 90 124,
    forCode 90 4 (reg 1) 93 89,
    forCode 93 5 (reg 2) 96 92,
    [emit false 97],
    emitCondReadBitCode 97 (reg 4) (reg 3) (exprNEAcc (add (mul (reg 3) (reg 2)) (reg 5))) 102,
    emitZerosCode 102 6 (add (reg 1) exprNENK) 106,
    forCode 106 6 (reg 1) 109 95,
    forCode 109 7 (reg 1) 112 108,
    forCode 112 8 (reg 2) 115 111,
    emitExistsRead2Code 115 9 (reg 0) (reg 6) (reg 3)
      (exprNEStruct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 4) (reg 0)) (reg 9)) (reg 1)) (reg 7))))
      (exprNEStruct (add (exprOffTrP (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (add (mul (reg 3) (reg 2)) (reg 5)) (reg 0)) (reg 9)) (reg 2))
          (reg 8)))) 114,
    -- 124: halt
    [halt []]]
  registers := 10

private structure NEHdr (F : FinFDFA) (B : ℕ) (regs : List ℕ) : Prop where
  len : regs.length = 10
  r0 : regs.getD 0 0 = F.alpha
  r1 : regs.getD 1 0 = F.n
  r2 : regs.getD 2 0 = F.k
  bdd : ∀ r ∈ regs, r ≤ B

private theorem neHdr_of_pres {F : FinFDFA} {B : ℕ} {regs regs' : List ℕ}
    (h : NEHdr F B regs) (hlen : regs'.length = 10)
    (hpres : ∀ i < 3, regs'.getD i 0 = regs.getD i 0) (hB : ∀ r ∈ regs', r ≤ B) :
    NEHdr F B regs' where
  len := hlen
  r0 := (hpres 0 (by omega)).trans h.r0
  r1 := (hpres 1 (by omega)).trans h.r1
  r2 := (hpres 2 (by omega)).trans h.r2
  bdd := hB

/-! ### Stage-by-stage verification of `nonEmptyToSTCONWriter` -/

private theorem reachesOut_ne_P1 (F : FinFDFA) {B : ℕ}
    (hB_sz : F.alpha ≤ B ∧ F.n ≤ B ∧ F.k ≤ B ∧ F.n * F.n * F.k ≤ B)
    {regs : List ℕ} (hhdr : NEHdr F B regs) :
    ∃ regs', nonEmptyToSTCONWriter.ReachesOut (encFinFDFA F)
        (nonEmptyToSTCONWriter.Active B) (30, regs) (59, regs') (neRowP1Out F) ∧
      NEHdr F B regs' := by
  have hc30 : nonEmptyToSTCONWriter.CodeAt 30 (forCode 30 3 (reg 1) 33 59) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc35 : nonEmptyToSTCONWriter.CodeAt 35 (forCode 35 6 (reg 1) 38 44) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc38 : nonEmptyToSTCONWriter.CodeAt 38 (emitExistsRead1Code 38 9 (reg 0)
      (exprNEStruct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 3) (reg 0)) (reg 9)) (reg 1)) (reg 6)))) 37) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc44 : nonEmptyToSTCONWriter.CodeAt 44 (forCode 44 6 (reg 1) 47 55) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc47 : nonEmptyToSTCONWriter.CodeAt 47 (forCode 47 8 (reg 2) 50 46) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc50 : nonEmptyToSTCONWriter.CodeAt 50 (emitCondReadBitCode 50 (reg 6) (reg 3)
      (exprNEStruct (add (exprOffInitP (reg 0) (reg 1) (reg 2))
        (add (mul (reg 3) (reg 2)) (reg 8)))) 49) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc55 : nonEmptyToSTCONWriter.CodeAt 55 (emitZerosCode 55 6 exprNENNK 32) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hrlen := hhdr.len
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc30 hB_sz.2.1
    regs (by omega) hhdr.bdd (fun rg _ hp => (hp 1 (by omega)).trans hhdr.r1)
    (fun q => [false, false] ++
      ((List.range F.n).flatMap fun q' =>
        if h : q < F.n ∧ q' < F.n then
          [decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.1⟩ a = ⟨q', h.2⟩)] else []) ++
      ((List.range F.n).flatMap fun qc' => (List.range F.k).flatMap fun p' =>
        if h : q < F.n ∧ p' < F.k then
          [decide (qc' = q) && decide (F.initP ⟨q, h.1⟩ = ⟨p', h.2⟩)] else []) ++
      List.replicate (F.n * F.n * F.k) false)
    (fun q hq rg1 hl1 hp1 hqr hB1 => by
      have hh1 := neHdr_of_pres hhdr (by omega) hp1 hB1
      have h33 : nonEmptyToSTCONWriter.ReachesOut (encFinFDFA F) (nonEmptyToSTCONWriter.Active B)
          (33, rg1) (35, rg1) [false, false] :=
        ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1 (.refl _))
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc35
        hB_sz.2.1 rg1 (by omega) hB1 (fun rg _ hp => (hp 1 (by omega)).trans hh1.r1)
        (fun q' => if h : q < F.n ∧ q' < F.n then
          [decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.1⟩ a = ⟨q', h.2⟩)] else [])
        (fun q' hq' rg2 hl2 hp2 hq'r hB2 => by
          have hh2 := neHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have hq_2 : rg2.getD 3 0 = q := (hp2 3 (by omega)).trans hqr
          obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_emitExistsRead1Code (w := encFinFDFA F)
            (fun a : Fin F.alpha => decide (F.trQ ⟨q, hq⟩ a = ⟨q', hq'⟩)) hc38 hB_sz.1
            (by omega) hB2
            (fun j _ => by rw [eval_reg, getD_set9_0]; exact hh2.r0)
            (fun j hj => by
              simp only [exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, eval_exprOffTrQ,
                getD_set9_0, getD_set9_1, getD_set9_2, getD_set9_3, getD_set9_6,
                getD_set9_self rg2 (by omega), hh2.r0, hh2.r1, hh2.r2, hq_2, hq'r]
              rw [encFinFDFA_apply,
                F.getElem?_encode_struct (FinFDFA.offTrQ_add_lt_structLen hq hj hq')]
              exact F.getElem?_structBits_trQ hq hj hq')
          refine ⟨rg3, ?_, hl3.trans hl2, fun i hi => (hp3 i (by omega)).trans (hp2 i hi),
            (hp3 6 (by omega)).trans hq'r, hB3⟩
          simpa [hq, hq'] using hr3)
      have hh2 := neHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
      have hq_2 : rg2.getD 3 0 = q := (hp2 3 (by omega)).trans hqr
      obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc44
        hB_sz.2.1 rg2 (by omega) hB2 (fun rg _ hp => (hp 1 (by omega)).trans hh2.r1)
        (fun qc' => (List.range F.k).flatMap fun p' =>
          if h : q < F.n ∧ p' < F.k then
            [decide (qc' = q) && decide (F.initP ⟨q, h.1⟩ = ⟨p', h.2⟩)] else [])
        (fun qc' hqc' rg3 hl3 hp3 hqc'r hB3 => by
          have hh3 := neHdr_of_pres hh2 (by omega) (fun i hi => hp3 i (by omega)) hB3
          have hq_3 : rg3.getD 3 0 = q := (hp3 3 (by omega)).trans hq_2
          obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc47
            hB_sz.2.2.1 rg3 (by omega) hB3 (fun rg _ hp => (hp 2 (by omega)).trans hh3.r2)
            (fun p' => if h : q < F.n ∧ p' < F.k then
              [decide (qc' = q) && decide (F.initP ⟨q, h.1⟩ = ⟨p', h.2⟩)] else [])
            (fun p' hp' rg4 hl4 hp4 hp'r hB4 => by
              have hh4 := neHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
              have hq_4 : rg4.getD 3 0 = q := (hp4 3 (by omega)).trans hq_3
              have hqc'_4 : rg4.getD 6 0 = qc' := (hp4 6 (by omega)).trans hqc'r
              refine ⟨rg4, ?_, hl4, hp4, hp'r, hB4⟩
              simp only [hq, hp', and_self, ↓reduceDIte]
              refine reachesOut_emitCondReadBitCode hc50 hB4 hqc'_4 hq_4 fun _ => ?_
              simp only [exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, eval_exprOffInitP,
                hh4.r0, hh4.r1, hh4.r2, hq_4, hp'r]
              rw [encFinFDFA_apply,
                F.getElem?_encode_struct (FinFDFA.offInitP_add_lt_structLen hq hp')]
              exact F.getElem?_structBits_initP hq hp')
          exact ⟨rg4, hr4, hl4.trans hl3, fun i hi => (hp4 i (by omega)).trans (hp3 i hi),
            (hp4 6 (by omega)).trans hqc'r, hB4⟩)
      have hh3 := neHdr_of_pres hh2 (by omega) (fun i hi => hp3 i (by omega)) hB3
      have hq_3 : rg3.getD 3 0 = q := (hp3 3 (by omega)).trans hq_2
      obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_emitZerosCode (w := encFinFDFA F) hc55
        hB_sz.2.2.2 rg3 (by omega) hB3 (fun rg _ hp => by
          simp only [exprNENNK, eval_mul, eval_reg, (hp 1 (by omega)).trans hh3.r1,
            (hp 2 (by omega)).trans hh3.r2])
      exact ⟨rg4, (h33.trans (hr2.trans (hr3.trans hr4))).of_eq (by simp [List.append_assoc]),
        hl4.trans (hl3.trans (hl2.trans hl1)),
        fun i hi => (hp4 i (by omega)).trans ((hp3 i (by omega)).trans
          ((hp2 i (by omega)).trans (hp1 i hi))),
        (hp4 3 (by omega)).trans hq_3, hB4⟩)
  exact ⟨r', hr', neHdr_of_pres hhdr (by omega) hp' hB'⟩

private theorem reachesOut_ne_P20 (F : FinFDFA) {B : ℕ}
    (hB_sz : F.alpha ≤ B ∧ F.n ≤ B ∧ F.k ≤ B ∧ 2 + F.n + F.n * F.k ≤ B)
    {regs : List ℕ} (hhdr : NEHdr F B regs) :
    ∃ regs', nonEmptyToSTCONWriter.ReachesOut (encFinFDFA F)
        (nonEmptyToSTCONWriter.Active B) (59, regs) (87, regs') (neRowP20Out F) ∧
      NEHdr F B regs' := by
  have hc59 : nonEmptyToSTCONWriter.CodeAt 59 (forCode 59 3 (reg 1) 62 87) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc62 : nonEmptyToSTCONWriter.CodeAt 62 (forCode 62 5 (reg 2) 65 61) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc65 : nonEmptyToSTCONWriter.CodeAt 65
      (emitZerosCode 65 6 (add (add (const 2) (reg 1)) exprNENK) 69) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc69 : nonEmptyToSTCONWriter.CodeAt 69 (forCode 69 6 (reg 1) 72 64) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc72 : nonEmptyToSTCONWriter.CodeAt 72 (forCode 72 7 (reg 1) 75 71) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc75 : nonEmptyToSTCONWriter.CodeAt 75 (forCode 75 8 (reg 2) 78 74) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc78 : nonEmptyToSTCONWriter.CodeAt 78 (emitExistsRead2Code 78 9 (reg 0) (reg 6) (reg 3)
      (exprNEStruct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 3) (reg 0)) (reg 9)) (reg 1)) (reg 7))))
      (exprNEStruct (add (exprOffTrP (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (add (mul (reg 3) (reg 2)) (reg 5)) (reg 0)) (reg 9)) (reg 2))
          (reg 8)))) 77) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hrlen := hhdr.len
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc59 hB_sz.2.1
    regs (by omega) hhdr.bdd (fun rg _ hp => (hp 1 (by omega)).trans hhdr.r1)
    (fun qc => (List.range F.k).flatMap fun p =>
      List.replicate (2 + F.n + F.n * F.k) false ++
      ((List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
        (List.range F.k).flatMap fun p' =>
          if h : qc < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
            [decide (qc' = qc) &&
              decide (∃ a : Fin F.alpha, F.trQ ⟨qc, h.1⟩ a = ⟨q', h.2.2.1⟩ ∧
                F.trP ⟨qc, h.1⟩ ⟨p, h.2.1⟩ a = ⟨p', h.2.2.2⟩)] else []))
    (fun qc hqc rg1 hl1 hp1 hqcr hB1 => by
      have hh1 := neHdr_of_pres hhdr (by omega) hp1 hB1
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc62
        hB_sz.2.2.1 rg1 (by omega) hB1 (fun rg _ hp => (hp 2 (by omega)).trans hh1.r2)
        (fun p => List.replicate (2 + F.n + F.n * F.k) false ++
          ((List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
            (List.range F.k).flatMap fun p' =>
              if h : qc < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                [decide (qc' = qc) &&
                  decide (∃ a : Fin F.alpha, F.trQ ⟨qc, h.1⟩ a = ⟨q', h.2.2.1⟩ ∧
                    F.trP ⟨qc, h.1⟩ ⟨p, h.2.1⟩ a = ⟨p', h.2.2.2⟩)] else []))
        (fun p hp rg2 hl2 hp2 hpr hB2 => by
          have hh2 := neHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have hqc_2 : rg2.getD 3 0 = qc := (hp2 3 (by omega)).trans hqcr
          obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_emitZerosCode (w := encFinFDFA F) hc65
            hB_sz.2.2.2 rg2 (by omega) hB2 (fun rg _ hp => by
              simp only [exprNENK, eval_add, eval_mul, eval_const, eval_reg,
                (hp 1 (by omega)).trans hh2.r1, (hp 2 (by omega)).trans hh2.r2])
          have hh3 := neHdr_of_pres hh2 (by omega) (fun i hi => hp3 i (by omega)) hB3
          have hqc_3 : rg3.getD 3 0 = qc := (hp3 3 (by omega)).trans hqc_2
          have hp_3 : rg3.getD 5 0 = p := (hp3 5 (by omega)).trans hpr
          obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc69
            hB_sz.2.1 rg3 (by omega) hB3 (fun rg _ hp => (hp 1 (by omega)).trans hh3.r1)
            (fun qc' => (List.range F.n).flatMap fun q' => (List.range F.k).flatMap fun p' =>
              if h : qc < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                [decide (qc' = qc) &&
                  decide (∃ a : Fin F.alpha, F.trQ ⟨qc, h.1⟩ a = ⟨q', h.2.2.1⟩ ∧
                    F.trP ⟨qc, h.1⟩ ⟨p, h.2.1⟩ a = ⟨p', h.2.2.2⟩)] else [])
            (fun qc' hqc' rg4 hl4 hp4 hqc'r hB4 => by
              have hh4 := neHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
              have hqc_4 : rg4.getD 3 0 = qc := (hp4 3 (by omega)).trans hqc_3
              have hp_4 : rg4.getD 5 0 = p := (hp4 5 (by omega)).trans hp_3
              obtain ⟨rg5, hr5, hl5, hp5, hB5⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc72
                hB_sz.2.1 rg4 (by omega) hB4 (fun rg _ hp => (hp 1 (by omega)).trans hh4.r1)
                (fun q' => (List.range F.k).flatMap fun p' =>
                  if h : qc < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                    [decide (qc' = qc) &&
                      decide (∃ a : Fin F.alpha, F.trQ ⟨qc, h.1⟩ a = ⟨q', h.2.2.1⟩ ∧
                        F.trP ⟨qc, h.1⟩ ⟨p, h.2.1⟩ a = ⟨p', h.2.2.2⟩)] else [])
                (fun q' hq' rg5 hl5 hp5 hq'r hB5 => by
                  have hh5 := neHdr_of_pres hh4 (by omega) (fun i hi => hp5 i (by omega)) hB5
                  have hqc_5 : rg5.getD 3 0 = qc := (hp5 3 (by omega)).trans hqc_4
                  have hp_5 : rg5.getD 5 0 = p := (hp5 5 (by omega)).trans hp_4
                  have hqc'_5 : rg5.getD 6 0 = qc' := (hp5 6 (by omega)).trans hqc'r
                  obtain ⟨rg6, hr6, hl6, hp6, hB6⟩ := reachesOut_forCode_pres (w := encFinFDFA F)
                    hc75 hB_sz.2.2.1 rg5 (by omega) hB5
                    (fun rg _ hp => (hp 2 (by omega)).trans hh5.r2)
                    (fun p' => if h : qc < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                      [decide (qc' = qc) &&
                        decide (∃ a : Fin F.alpha, F.trQ ⟨qc, h.1⟩ a = ⟨q', h.2.2.1⟩ ∧
                          F.trP ⟨qc, h.1⟩ ⟨p, h.2.1⟩ a = ⟨p', h.2.2.2⟩)] else [])
                    (fun p' hp' rg6 hl6 hp6 hp'r hB6 => by
                      have hh6 := neHdr_of_pres hh5 (by omega) (fun i hi => hp6 i (by omega)) hB6
                      have hqc_6 : rg6.getD 3 0 = qc := (hp6 3 (by omega)).trans hqc_5
                      have hp_6 : rg6.getD 5 0 = p := (hp6 5 (by omega)).trans hp_5
                      have hqc'_6 : rg6.getD 6 0 = qc' := (hp6 6 (by omega)).trans hqc'_5
                      have hq'_6 : rg6.getD 7 0 = q' := (hp6 7 (by omega)).trans hq'r
                      obtain ⟨rg7, hr7, hl7, hp7, hB7⟩ := reachesOut_emitExistsRead2Code
                        (w := encFinFDFA F)
                        (fun a : Fin F.alpha => decide (F.trQ ⟨qc, hqc⟩ a = ⟨q', hq'⟩))
                        (fun a : Fin F.alpha => decide (F.trP ⟨qc, hqc⟩ ⟨p, hp⟩ a = ⟨p', hp'⟩))
                        hc78 hB_sz.1 (by omega) hB6 hqc'_6 hqc_6
                        (fun _ j _ => by rw [eval_reg, getD_set9_0]; exact hh6.r0)
                        (fun _ j hj => by
                          simp only [exprNEStruct, eval_add, eval_mul, eval_const, eval_reg,
                            eval_exprOffTrQ, getD_set9_0, getD_set9_1, getD_set9_2,
                            getD_set9_3, getD_set9_7, getD_set9_self rg6 (by omega),
                            hh6.r0, hh6.r1, hh6.r2, hqc_6, hq'_6]
                          rw [encFinFDFA_apply,
                            F.getElem?_encode_struct (FinFDFA.offTrQ_add_lt_structLen hqc hj hq')]
                          exact F.getElem?_structBits_trQ hqc hj hq')
                        (fun _ j hj => by
                          simp only [exprNEStruct, eval_add, eval_mul, eval_const, eval_reg,
                            eval_exprOffTrP, getD_set9_0, getD_set9_1, getD_set9_2, getD_set9_3,
                            getD_set9_5, getD_set9_8, getD_set9_self rg6 (by omega),
                            hh6.r0, hh6.r1, hh6.r2, hqc_6, hp_6, hp'r]
                          rw [encFinFDFA_apply,
                            F.getElem?_encode_struct
                              (FinFDFA.offTrP_add_lt_structLen hqc hp hj hp')]
                          exact F.getElem?_structBits_trP hqc hp hj hp')
                      refine ⟨rg7, ?_, hl7.trans hl6,
                        fun i hi => (hp7 i (by omega)).trans (hp6 i hi),
                        (hp7 8 (by omega)).trans hp'r, hB7⟩
                      simpa [hqc, hp, hq', hp'] using hr7)
                  exact ⟨rg6, hr6, hl6.trans hl5, fun i hi => (hp6 i (by omega)).trans (hp5 i hi),
                    (hp6 7 (by omega)).trans hq'r, hB6⟩)
              exact ⟨rg5, hr5, hl5.trans hl4, fun i hi => (hp5 i (by omega)).trans (hp4 i hi),
                (hp5 6 (by omega)).trans hqc'r, hB5⟩)
          exact ⟨rg4, (hr3.trans hr4).of_eq rfl, hl4.trans (hl3.trans hl2),
            fun i hi => (hp4 i (by omega)).trans ((hp3 i (by omega)).trans (hp2 i hi)),
            (hp4 5 (by omega)).trans hp_3, hB4⟩)
      exact ⟨rg2, hr2, hl2.trans hl1, fun i hi => (hp2 i (by omega)).trans (hp1 i hi),
        (hp2 3 (by omega)).trans hqcr, hB2⟩)
  exact ⟨r', hr', neHdr_of_pres hhdr (by omega) hp' hB'⟩

private theorem reachesOut_ne_P21 (F : FinFDFA) {B : ℕ}
    (hB_sz : F.alpha ≤ B ∧ F.n ≤ B ∧ F.k ≤ B ∧ F.n + F.n * F.k ≤ B)
    {regs : List ℕ} (hhdr : NEHdr F B regs) :
    ∃ regs', nonEmptyToSTCONWriter.ReachesOut (encFinFDFA F)
        (nonEmptyToSTCONWriter.Active B) (87, regs) (124, regs') (neRowP21Out F) ∧
      NEHdr F B regs' := by
  have hc87 : nonEmptyToSTCONWriter.CodeAt 87 (forCode 87 3 (reg 1) 90 124) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc90 : nonEmptyToSTCONWriter.CodeAt 90 (forCode 90 4 (reg 1) 93 89) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc93 : nonEmptyToSTCONWriter.CodeAt 93 (forCode 93 5 (reg 2) 96 92) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc97 : nonEmptyToSTCONWriter.CodeAt 97
      (emitCondReadBitCode 97 (reg 4) (reg 3)
        (exprNEAcc (add (mul (reg 3) (reg 2)) (reg 5))) 102) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc102 : nonEmptyToSTCONWriter.CodeAt 102 (emitZerosCode 102 6 (add (reg 1) exprNENK) 106) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc106 : nonEmptyToSTCONWriter.CodeAt 106 (forCode 106 6 (reg 1) 109 95) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc109 : nonEmptyToSTCONWriter.CodeAt 109 (forCode 109 7 (reg 1) 112 108) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc112 : nonEmptyToSTCONWriter.CodeAt 112 (forCode 112 8 (reg 2) 115 111) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc115 : nonEmptyToSTCONWriter.CodeAt 115 (emitExistsRead2Code 115 9 (reg 0) (reg 6) (reg 3)
      (exprNEStruct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 4) (reg 0)) (reg 9)) (reg 1)) (reg 7))))
      (exprNEStruct (add (exprOffTrP (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (add (mul (reg 3) (reg 2)) (reg 5)) (reg 0)) (reg 9)) (reg 2))
          (reg 8)))) 114) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hrlen := hhdr.len
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc87 hB_sz.2.1
    regs (by omega) hhdr.bdd (fun rg _ hp => (hp 1 (by omega)).trans hhdr.r1)
    (fun qc => (List.range F.n).flatMap fun q => (List.range F.k).flatMap fun p =>
      [false] ++
      (if h : qc < F.n ∧ p < F.k then [decide (q = qc) && F.accP ⟨qc, h.1⟩ ⟨p, h.2⟩] else []) ++
      List.replicate (F.n + F.n * F.k) false ++
      ((List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
        (List.range F.k).flatMap fun p' =>
          if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
            [decide (qc' = qc) &&
              decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)] else []))
    (fun qc hqc rg1 hl1 hp1 hqcr hB1 => by
      have hh1 := neHdr_of_pres hhdr (by omega) hp1 hB1
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc90
        hB_sz.2.1 rg1 (by omega) hB1 (fun rg _ hp => (hp 1 (by omega)).trans hh1.r1)
        (fun q => (List.range F.k).flatMap fun p =>
          [false] ++
          (if h : qc < F.n ∧ p < F.k then [decide (q = qc) && F.accP ⟨qc, h.1⟩ ⟨p, h.2⟩] else []) ++
          List.replicate (F.n + F.n * F.k) false ++
          ((List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
            (List.range F.k).flatMap fun p' =>
              if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                [decide (qc' = qc) &&
                  decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                    F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)] else []))
        (fun q hq rg2 hl2 hp2 hqr hB2 => by
          have hh2 := neHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have hqc_2 : rg2.getD 3 0 = qc := (hp2 3 (by omega)).trans hqcr
          obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc93
            hB_sz.2.2.1 rg2 (by omega) hB2 (fun rg _ hp => (hp 2 (by omega)).trans hh2.r2)
            (fun p => [false] ++
              (if h : qc < F.n ∧ p < F.k then
                [decide (q = qc) && F.accP ⟨qc, h.1⟩ ⟨p, h.2⟩] else []) ++
              List.replicate (F.n + F.n * F.k) false ++
              ((List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
                (List.range F.k).flatMap fun p' =>
                  if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                    [decide (qc' = qc) &&
                      decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                        F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)] else []))
            (fun p hp rg3 hl3 hp3 hpr hB3 => by
              have hh3 := neHdr_of_pres hh2 (by omega) (fun i hi => hp3 i (by omega)) hB3
              have hqc_3 : rg3.getD 3 0 = qc := (hp3 3 (by omega)).trans hqc_2
              have hq_3 : rg3.getD 4 0 = q := (hp3 4 (by omega)).trans hqr
              have h96 : nonEmptyToSTCONWriter.ReachesOut (encFinFDFA F)
                  (nonEmptyToSTCONWriter.Active B) (96, rg3) (97, rg3) [false] :=
                ReachesOut.emit rfl hB3 (.refl _)
              have h97 : nonEmptyToSTCONWriter.ReachesOut (encFinFDFA F)
                  (nonEmptyToSTCONWriter.Active B) (97, rg3) (102, rg3)
                  [decide (q = qc) && F.accP ⟨qc, hqc⟩ ⟨p, hp⟩] := by
                refine reachesOut_emitCondReadBitCode hc97 hB3 hq_3 hqc_3 fun _ => ?_
                simp only [exprNEAcc, eval_add, eval_mul, eval_const, eval_exprStructLen, eval_reg,
                  hh3.r0, hh3.r1, hh3.r2, hqc_3, hpr]
                exact F.getElem?_encode_accP hqc hp
              obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_emitZerosCode (w := encFinFDFA F) hc102
                hB_sz.2.2.2 rg3 (by omega) hB3 (fun rg _ hp => by
                  simp only [exprNENK, eval_add, eval_mul, eval_reg,
                    (hp 1 (by omega)).trans hh3.r1, (hp 2 (by omega)).trans hh3.r2])
              have hh4 := neHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
              have hqc_4 : rg4.getD 3 0 = qc := (hp4 3 (by omega)).trans hqc_3
              have hq_4 : rg4.getD 4 0 = q := (hp4 4 (by omega)).trans hq_3
              have hp_4 : rg4.getD 5 0 = p := (hp4 5 (by omega)).trans hpr
              obtain ⟨rg5, hr5, hl5, hp5, hB5⟩ := reachesOut_forCode_pres (w := encFinFDFA F) hc106
                hB_sz.2.1 rg4 (by omega) hB4 (fun rg _ hp => (hp 1 (by omega)).trans hh4.r1)
                (fun qc' => (List.range F.n).flatMap fun q' => (List.range F.k).flatMap fun p' =>
                  if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                    [decide (qc' = qc) &&
                      decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                        F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)] else [])
                (fun qc' hqc' rg5 hl5 hp5 hqc'r hB5 => by
                  have hh5 := neHdr_of_pres hh4 (by omega) (fun i hi => hp5 i (by omega)) hB5
                  have hqc_5 : rg5.getD 3 0 = qc := (hp5 3 (by omega)).trans hqc_4
                  have hq_5 : rg5.getD 4 0 = q := (hp5 4 (by omega)).trans hq_4
                  have hp_5 : rg5.getD 5 0 = p := (hp5 5 (by omega)).trans hp_4
                  obtain ⟨rg6, hr6, hl6, hp6, hB6⟩ := reachesOut_forCode_pres (w := encFinFDFA F)
                    hc109 hB_sz.2.1 rg5 (by omega) hB5
                    (fun rg _ hp => (hp 1 (by omega)).trans hh5.r1)
                    (fun q' => (List.range F.k).flatMap fun p' =>
                      if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                        [decide (qc' = qc) &&
                          decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                            F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)] else [])
                    (fun q' hq' rg6 hl6 hp6 hq'r hB6 => by
                      have hh6 := neHdr_of_pres hh5 (by omega) (fun i hi => hp6 i (by omega)) hB6
                      have hqc_6 : rg6.getD 3 0 = qc := (hp6 3 (by omega)).trans hqc_5
                      have hq_6 : rg6.getD 4 0 = q := (hp6 4 (by omega)).trans hq_5
                      have hp_6 : rg6.getD 5 0 = p := (hp6 5 (by omega)).trans hp_5
                      have hqc'_6 : rg6.getD 6 0 = qc' := (hp6 6 (by omega)).trans hqc'r
                      obtain ⟨rg7, hr7, hl7, hp7, hB7⟩ := reachesOut_forCode_pres
                        (w := encFinFDFA F) hc112 hB_sz.2.2.1 rg6 (by omega) hB6
                        (fun rg _ hp => (hp 2 (by omega)).trans hh6.r2)
                        (fun p' => if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
                          [decide (qc' = qc) &&
                            decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                              F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)] else [])
                        (fun p' hp' rg7 hl7 hp7 hp'r hB7 => by
                          have hh7 := neHdr_of_pres hh6 (by omega)
                            (fun i hi => hp7 i (by omega)) hB7
                          have hqc_7 : rg7.getD 3 0 = qc := (hp7 3 (by omega)).trans hqc_6
                          have hq_7 : rg7.getD 4 0 = q := (hp7 4 (by omega)).trans hq_6
                          have hp_7 : rg7.getD 5 0 = p := (hp7 5 (by omega)).trans hp_6
                          have hqc'_7 : rg7.getD 6 0 = qc' := (hp7 6 (by omega)).trans hqc'_6
                          have hq'_7 : rg7.getD 7 0 = q' := (hp7 7 (by omega)).trans hq'r
                          obtain ⟨rg8, hr8, hl8, hp8, hB8⟩ := reachesOut_emitExistsRead2Code
                            (w := encFinFDFA F)
                            (fun a : Fin F.alpha => decide (F.trQ ⟨q, hq⟩ a = ⟨q', hq'⟩))
                            (fun a : Fin F.alpha => decide (F.trP ⟨qc, hqc⟩ ⟨p, hp⟩ a = ⟨p', hp'⟩))
                            hc115 hB_sz.1 (by omega) hB7 hqc'_7 hqc_7
                            (fun _ j _ => by rw [eval_reg, getD_set9_0]; exact hh7.r0)
                            (fun _ j hj => by
                              simp only [exprNEStruct, eval_add, eval_mul, eval_const, eval_reg,
                                eval_exprOffTrQ, getD_set9_0, getD_set9_1, getD_set9_2,
                                getD_set9_4, getD_set9_7, getD_set9_self rg7 (by omega),
                                hh7.r0, hh7.r1, hh7.r2, hq_7, hq'_7]
                              rw [encFinFDFA_apply,
                                F.getElem?_encode_struct
                                  (FinFDFA.offTrQ_add_lt_structLen hq hj hq')]
                              exact F.getElem?_structBits_trQ hq hj hq')
                            (fun _ j hj => by
                              simp only [exprNEStruct, eval_add, eval_mul, eval_const, eval_reg,
                                eval_exprOffTrP, getD_set9_0, getD_set9_1, getD_set9_2, getD_set9_3,
                                getD_set9_5, getD_set9_8, getD_set9_self rg7 (by omega),
                                hh7.r0, hh7.r1, hh7.r2, hqc_7, hp_7, hp'r]
                              rw [encFinFDFA_apply,
                                F.getElem?_encode_struct
                                  (FinFDFA.offTrP_add_lt_structLen hqc hp hj hp')]
                              exact F.getElem?_structBits_trP hqc hp hj hp')
                          refine ⟨rg8, ?_, hl8.trans hl7,
                            fun i hi => (hp8 i (by omega)).trans (hp7 i hi),
                            (hp8 8 (by omega)).trans hp'r, hB8⟩
                          simpa [hqc, hq, hp, hq', hp'] using hr8)
                      exact ⟨rg7, hr7, hl7.trans hl6,
                        fun i hi => (hp7 i (by omega)).trans (hp6 i hi),
                        (hp7 7 (by omega)).trans hq'r, hB7⟩)
                  exact ⟨rg6, hr6, hl6.trans hl5, fun i hi => (hp6 i (by omega)).trans (hp5 i hi),
                    (hp6 6 (by omega)).trans hqc'r, hB6⟩)
              exact ⟨rg5,
                (h96.trans (h97.trans (hr4.trans hr5))).of_eq (by
                  simp [hqc, hp]),
                hl5.trans (hl4.trans hl3),
                fun i hi => (hp5 i (by omega)).trans ((hp4 i (by omega)).trans (hp3 i hi)),
                (hp5 5 (by omega)).trans hp_4, hB5⟩)
          exact ⟨rg3, hr3, hl3.trans hl2, fun i hi => (hp3 i (by omega)).trans (hp2 i hi),
            (hp3 4 (by omega)).trans hqr, hB3⟩)
      exact ⟨rg2, hr2, hl2.trans hl1, fun i hi => (hp2 i (by omega)).trans (hp1 i hi),
        (hp2 3 (by omega)).trans hqcr, hB2⟩)
  exact ⟨r', hr', neHdr_of_pres hhdr (by omega) hp' hB'⟩

private theorem computableInLogSpace_nonEmptyToSTCON :
    ComputableInLogSpace nonEmptyToSTCON encFinFDFA encSTCON := by
  refine nonEmptyToSTCONWriter.computableInLogSpace_of_reachesOut 4 fun F => ?_
  set w := encFinFDFA F
  set B := (w.length + 1) ^ 4
  have hwlen : w.length = FinFDFA.encLen F.alpha F.n F.k := by
    simp only [w, encFinFDFA_apply, FinFDFA.length_encode]
  have hα_le : F.alpha ≤ w.length := by
    rw [hwlen]; simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
  have hn_le : F.n ≤ w.length := by
    rw [hwlen]; simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
  have hk_le : F.k ≤ w.length := by
    rw [hwlen]; simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
  have hge3 : 3 ≤ w.length := by
    rw [hwlen]; simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
  have hV_le_B : nonEmptyV F.n F.k ≤ B := by
    have hnk : F.n * F.k ≤ w.length * w.length := Nat.mul_le_mul hn_le hk_le
    have hnnk : F.n * F.n * F.k ≤ w.length * w.length * w.length :=
      Nat.mul_le_mul (Nat.mul_le_mul hn_le hn_le) hk_le
    have h4 : 4 * (w.length + 1) ^ 3 ≤ (w.length + 1) ^ 4 := by
      have hp4 : (w.length + 1) ^ 4 = (w.length + 1) * (w.length + 1) ^ 3 := pow_succ' _ 3
      rw [hp4]
      exact Nat.mul_le_mul_right ((w.length + 1) ^ 3) (by omega)
    have h3 : 2 + w.length + w.length * w.length + w.length * w.length * w.length ≤
        4 * (w.length + 1) ^ 3 := by nlinarith
    simp only [nonEmptyV_eq_closed, B]
    omega
  have hL_le_B : w.length ≤ B := by
    have : w.length + 1 ≤ (w.length + 1) ^ 4 := Nat.le_self_pow (by decide) _
    omega
  have hbd : ∀ {a0 a1 a2 : ℕ}, a0 ≤ B → a1 ≤ B → a2 ≤ B →
      ∀ r ∈ [a0, a1, a2, 0, 0, 0, 0, 0, 0, 0], r ≤ B := by
    intro a0 a1 a2 h0 h1 h2 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hhdr_run : nonEmptyToSTCONWriter.ReachesOut w (nonEmptyToSTCONWriter.Active B)
      nonEmptyToSTCONWriter.init (6, [F.alpha, F.n, F.k, 0, 0, 0, 0, 0, 0, 0]) [] := by
    have hα := reachesOut_count (P := nonEmptyToSTCONWriter) (w := w) (B := B) (c := 0) (u := 0)
      (exit := 2) (n := F.alpha) (fun j => [j, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      rfl rfl (fun _ _ => by simp)
      (fun j hj => hbd (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [w, exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero]
        rw [encFinFDFA_apply,
          F.getElem?_encode_struct (by simp only [FinFDFA.structLen_eq_closed]; omega),
          F.getElem?_structBits_alpha (le_of_lt hj)]
        simp [hj])
      (by
        simp only [w, exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero]
        rw [encFinFDFA_apply, F.getElem?_encode_struct (by
          simp only [FinFDFA.structLen_eq_closed]; omega), F.getElem?_structBits_alpha le_rfl]
        simp) 0 (Nat.zero_le _)
    have hn := reachesOut_count (P := nonEmptyToSTCONWriter) (w := w) (B := B) (c := 2) (u := 1)
      (exit := 4) (n := F.n) (fun j => [F.alpha, j, 0, 0, 0, 0, 0, 0, 0, 0])
      rfl rfl (fun _ _ => by simp)
      (fun j hj => hbd (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [w, exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [encFinFDFA_apply, F.getElem?_encode_struct (by
          simp only [FinFDFA.structLen_eq_closed]; omega), F.getElem?_structBits_n (le_of_lt hj)]
        simp [hj])
      (by
        simp only [w, exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [encFinFDFA_apply, F.getElem?_encode_struct (by
          simp only [FinFDFA.structLen_eq_closed]; omega), F.getElem?_structBits_n le_rfl]
        simp) 0 (Nat.zero_le _)
    have hk := reachesOut_count (P := nonEmptyToSTCONWriter) (w := w) (B := B) (c := 4) (u := 2)
      (exit := 6) (n := F.k) (fun j => [F.alpha, F.n, j, 0, 0, 0, 0, 0, 0, 0])
      rfl rfl (fun _ _ => by simp)
      (fun j hj => hbd (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [w, exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [encFinFDFA_apply, F.getElem?_encode_struct (by
          simp only [FinFDFA.structLen_eq_closed]; omega), F.getElem?_structBits_k (le_of_lt hj)]
        simp [hj])
      (by
        simp only [w, exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [encFinFDFA_apply, F.getElem?_encode_struct (by
          simp only [FinFDFA.structLen_eq_closed]; omega), F.getElem?_structBits_k le_rfl]
        simp) 0 (Nat.zero_le _)
    exact (hα.trans (hn.trans hk)).of_eq rfl
  let r0 : List ℕ := [F.alpha, F.n, F.k, 0, 0, 0, 0, 0, 0, 0]
  have hr0 : r0.length = 10 := rfl
  have hh0 : NEHdr F B r0 := ⟨rfl, rfl, rfl, rfl, hbd (by omega) (by omega) (by omega)⟩
  have hc6 : nonEmptyToSTCONWriter.CodeAt 6 (emitUnaryCode 6 6 exprNEV) := codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r1, hr1, hl1, hp1, hB1⟩ := reachesOut_emitUnaryCode (w := w) (N := nonEmptyV F.n F.k)
    hc6 hV_le_B r0 (by omega) hh0.bdd (fun rg _ hp => by
      simp only [exprNEV, exprNENK, exprNENNK, nonEmptyV_eq_closed, eval_add, eval_mul, eval_const,
        eval_reg, (hp 1 (by omega)).trans hh0.r1, (hp 2 (by omega)).trans hh0.r2]; omega)
  have hh1 := neHdr_of_pres hh0 (by omega) (fun i hi => hp1 i (by omega)) hB1
  have h11 : nonEmptyToSTCONWriter.ReachesOut w (nonEmptyToSTCONWriter.Active B)
      (11, r1) (14, r1) [false, true, false] :=
    ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1 (.refl _)))
  have h14 : nonEmptyToSTCONWriter.ReachesOut w (nonEmptyToSTCONWriter.Active B)
      (14, r1) (16, r1) [false, false] :=
    ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1 (.refl _))
  have hc16 : nonEmptyToSTCONWriter.CodeAt 16 (forCode 16 6 (reg 1) 19 22) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc19 : nonEmptyToSTCONWriter.CodeAt 19
      (emitReadBitCode 19 (exprNEStruct (add (exprOffInitQ (reg 0) (reg 1) (reg 2)) (reg 6))) 18) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := w) hc16 (by omega) r1 (by omega)
    hB1 (fun rg _ hp => (hp 1 (by omega)).trans hh1.r1)
    (fun q' => if h : q' < F.n then [decide (F.initQ = ⟨q', h⟩)] else [])
    (fun q' hq' rg hl hp hq'r hB => by
      have hh := neHdr_of_pres hh1 (by omega) (fun i hi => hp i (by omega)) hB
      refine ⟨rg, ?_, hl, hp, hq'r, hB⟩
      simp only [hq', ↓reduceDIte]
      refine reachesOut_emitReadBitCode hc19 hB ?_
      simp only [w, exprNEStruct, eval_add, eval_mul, eval_const, eval_reg, eval_exprOffInitQ,
        hh.r0, hh.r1, hh.r2, hq'r]
      rw [encFinFDFA_apply, F.getElem?_encode_struct (FinFDFA.offInitQ_add_lt_structLen hq')]
      exact F.getElem?_structBits_initQ hq')
  have hh2 := neHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
  have hc22 : nonEmptyToSTCONWriter.CodeAt 22 (emitZerosCode 22 6 (add exprNENK exprNENNK) 26) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r3, hr3, hl3, hp3, hB3⟩ := reachesOut_emitZerosCode (w := w)
    (N := F.n * F.k + F.n * F.n * F.k) hc22
    (by simp only [nonEmptyV_eq_closed] at hV_le_B; omega) r2 (by omega) hB2
    (fun rg _ hp => by
      simp only [exprNENK, exprNENNK, eval_add, eval_mul, eval_reg,
        (hp 1 (by omega)).trans hh2.r1, (hp 2 (by omega)).trans hh2.r2])
  have hh3 := neHdr_of_pres hh2 (by omega) (fun i hi => hp3 i (by omega)) hB3
  have hc26 : nonEmptyToSTCONWriter.CodeAt 26 (emitZerosCode 26 6 exprNEV 30) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r4, hr4, hl4, hp4, hB4⟩ := reachesOut_emitZerosCode (w := w) (N := nonEmptyV F.n F.k)
    hc26 hV_le_B r3 (by omega) hB3 (fun rg _ hp => by
      simp only [exprNEV, exprNENK, exprNENNK, nonEmptyV_eq_closed, eval_add, eval_mul, eval_const,
        eval_reg, (hp 1 (by omega)).trans hh3.r1, (hp 2 (by omega)).trans hh3.r2]; omega)
  have hh4 := neHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
  obtain ⟨r5, hr5, hh5⟩ := reachesOut_ne_P1 F
    ⟨by omega, by omega, by omega, by simp only [nonEmptyV_eq_closed] at hV_le_B; omega⟩ hh4
  obtain ⟨r6, hr6, hh6⟩ := reachesOut_ne_P20 F
    ⟨by omega, by omega, by omega, by simp only [nonEmptyV_eq_closed] at hV_le_B; omega⟩ hh5
  obtain ⟨r7, hr7, hh7⟩ := reachesOut_ne_P21 F
    ⟨by omega, by omega, by omega, by simp only [nonEmptyV_eq_closed] at hV_le_B; omega⟩ hh6
  have hchain := hhdr_run.trans (hr1.trans (h11.trans (h14.trans (hr2.trans
    (hr3.trans (hr4.trans (hr5.trans (hr6.trans hr7))))))))
  refine ⟨(124, r7), _, [], hchain, rfl, ?_, hh7.bdd⟩
  change (nonEmptyToSTCON F).encode = _
  rw [encode_nonEmptyToSTCON_decomp]
  simp only [List.nil_append, List.append_nil, List.append_assoc]

/-- **Theorem 3 (upper bound, `thm:non-emptiness`, `main.tex:460-471`)**:
FDFA non-emptiness belongs to `NL`. -/
public theorem fdfaNonEmptiness_mem_NL :
    fdfaNonEmptiness ∈ Cslib.Complexity.NL encFinFDFA :=
  LogSpaceReducible.mem_NL
    ⟨nonEmptyToSTCON, computableInLogSpace_nonEmptyToSTCON,
      fun F => (nonEmptyToSTCON_mem_iff F).symm⟩
    STCON.mem_NL

end

end Papers.arxiv_1612_08154
