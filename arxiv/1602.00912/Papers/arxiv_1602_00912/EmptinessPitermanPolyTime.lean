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

public import Papers.arxiv_1602_00912.EmptinessPolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificates for Piterman–Safra Step and Game Callbacks

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` for the Piterman–Safra tree transition
`empPitermanStep` and the concrete non-emptiness parity-game callbacks `empOwnerIsOne`, `empPrio`,
and `empAdj`, completing the polynomial-time oracle layer for `EmptinessExpTime.lean`.

## Main results

- `cip_empOwnerIsOne`: polynomial-time owner oracle on binary vertex indices.
- `cip_empPrio`: polynomial-time priority oracle returning unary priorities `≤ 2 * m + 2`.
- `cip_empAdj`: polynomial-time adjacency-list oracle for `emptinessFinGame`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem cip_empIsAncStep :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × (Bool × ℕ) => empIsAncStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) (encPair encBool encUnary))
      (encPair encBool encUnary) := by
  have h1 := fst (encPair (encList encUnary) encUnary) (encPair encBool encUnary)
  have hpar := h1.fst'
  have hu := h1.snd'
  have hst := snd (encPair (encList encUnary) encUnary) (encPair encBool encUnary)
  have hst1 := hst.fst'
  have hst2 := hst.snd'
  have hz := unary_beq hst2 (const 0)
  have hsub := unary_sub' hst2 (const 1)
  have hhit := unary_beq hsub hu
  have hnext := (const (encOut := encBool) false).prod (listGetDWithInput hpar hsub 0)
  simp only [empIsAncStep_eq_ite]
  exact hst1.ite (const (true, 0))
    (hz.ite (const (false, 0)) (hhit.ite (const (true, 0)) hnext))

private theorem cip_empIsAnc :
    ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => empIsAnc p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary) encBool := by
  have h1 := fst (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary
  have hpar := h1.fst'.fst'
  have hm := h1.fst'.snd'
  have hu := h1.snd'
  have hv := snd (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary
  have hbound : PolyBounded
      (fun p : ((List ℕ × ℕ) × ℕ) × ℕ =>
        (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary p).length)
      (fun p => 3 + (p.2 + 1) + (encList encUnary p.1.1.1).length) :=
    ((PolyBounded.const 3).add (hv.polyBounded.add (.const 1))).add hpar.polyBounded_length
  have hstep_le : ∀ (par : List ℕ) (u v i : ℕ),
      ((empIsAncStep par u)^[i] (false, v + 1)).2 ≤ v + 1 + (encList encUnary par).length := by
    intro par u v i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set st := (empIsAncStep par u)^[i] (false, v + 1)
      simp only [empIsAncStep_eq_ite]
      split_ifs
      · omega
      · omega
      · omega
      · dsimp only
        by_cases hlt : st.2 - 1 < par.length
        · rw [List.getD_eq_getElem _ _ hlt]
          have hmem := SizedListEncoding.length_elem_le (encA := encUnary)
            (encL := encList encUnary) par par[st.2 - 1] (List.getElem_mem hlt)
          simp only [encUnary_apply, List.length_replicate] at hmem
          omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
          omega
  let stepFn : (List ℕ × ℕ) → Bool × ℕ → Bool × ℕ := fun p => empIsAncStep p.1 p.2
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × (Bool × ℕ) => stepFn p.1 p.2)
      (encPair (encPair (encList encUnary) encUnary) (encPair encBool encUnary))
      (encPair encBool encUnary) := cip_empIsAncStep
  have hiter := @ComputableInPolyTime.iterateWith
    (((List ℕ × ℕ) × ℕ) × ℕ) (Bool × ℕ) (List ℕ × ℕ)
    (encPair (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary)
    (encPair encBool encUnary) (encPair (encList encUnary) encUnary)
    (fun p => (p.1.1.1, p.1.2)) (fun p => p.1.1.2 + 1)
    (fun p => (false, p.2 + 1)) stepFn
    (hpar.prod hu) (unary_add' hm (const 1))
    ((const (encOut := encBool) false).prod (unary_add' hv (const 1))) hstep
    (fun p => 3 + (p.2 + 1) + (encList encUnary p.1.1.1).length) hbound
    (fun p i _ => by
      have h2 := hstep_le p.1.1.1 p.1.2 p.2 i
      simp only [length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
        List.length_replicate, stepFn]
      omega)
  exact hiter.fst'.of_enc_eq fun _ => congrArg encBool (by rw [empIsAnc_eq_iter])

private theorem cip_empMergeRow :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List ℕ) × List (List Bool)) × List (List Bool)) × ℕ =>
        empMergeRow p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encUnary) (encList encUnary))
          (encList (encList encBool))) (encList (encList encBool)))
        encUnary)
      (encList encBool) := by
  let encL := encPair (encPair (encPair (encPair encUnary encUnary) (encList encUnary))
    (encList (encList encBool))) (encList (encList encBool))
  let enc0 := encPair encL encUnary
  have h1 := fst encL encUnary
  have hm := h1.fst'.fst'.fst'.fst'
  have hsz := h1.fst'.fst'.fst'.snd'
  have hrawPar := h1.fst'.fst'.snd'
  have hrawLab := h1.fst'.snd'
  have hacc := h1.snd'
  have hw := snd encL encUnary
  have hrep := replicate hm (const (encOut := encBool) false)
  have hpCode := listGetDWithInput hrawPar hw 0
  have hbr0 := (unary_lt' hw hsz).ite (cip_listGetD_default [] hrawLab hw hrep) hrep
  have hbr1 : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List ℕ) × List (List Bool)) × List (List Bool)) × ℕ =>
        let pCode := p.1.1.1.2.getD p.2 0
        let p' := pCode - 1
        let rowW := p.1.1.2.getD p.2 (List.replicate p.1.1.1.1.1 false)
        let rowP := p.1.2.getD p' (List.replicate p.1.1.1.1.1 false)
        (List.range p.1.1.1.1.1).map fun q =>
          rowW.getD q false && rowP.getD q false &&
          !((List.range p.2).any fun w' =>
            p.1.1.1.2.getD w' 0 == pCode &&
              (p.1.2.getD w' (List.replicate p.1.1.1.1.1 false)).getD q false))
      enc0 (encList encBool) := by
    refine mapWithInput (range.comp hm) ?_
    have ha := fst enc0 encUnary
    have hq := snd enc0 encUnary
    have hm' := ha.fst'.fst'.fst'.fst'.fst'
    have hrawPar' := ha.fst'.fst'.fst'.snd'
    have hrawLab' := ha.fst'.fst'.snd'
    have hacc' := ha.fst'.snd'
    have hw' := ha.snd'
    have hrep' := replicate hm' (const (encOut := encBool) false)
    have hpCode' := listGetDWithInput hrawPar' hw' 0
    have hrowW := cip_listGetD_default [] hrawLab' hw' hrep'
    have hrowP := cip_listGetD_default [] hacc' (unary_sub' hpCode' (const 1)) hrep'
    have h12 := bool_and.comp
      ((listGetDWithInput hrowW hq false).prod (listGetDWithInput hrowP hq false))
    have hany : ComputableInPolyTime
        (fun z : (((((ℕ × ℕ) × List ℕ) × List (List Bool)) × List (List Bool)) × ℕ) × ℕ =>
          (List.range z.1.2).any fun w' =>
            z.1.1.1.1.2.getD w' 0 == z.1.1.1.1.2.getD z.1.2 0 &&
              (z.1.1.2.getD w' (List.replicate z.1.1.1.1.1.1 false)).getD z.2 false)
        (encPair enc0 encUnary) encBool := by
      refine anyWithInput (range.comp hw') ?_
      have hb := fst (encPair enc0 encUnary) encUnary
      have hw'' := snd (encPair enc0 encUnary) encUnary
      have hrawPar'' := hb.fst'.fst'.fst'.fst'.snd'
      have hacc'' := hb.fst'.fst'.snd'
      have hm'' := hb.fst'.fst'.fst'.fst'.fst'.fst'
      have hrep'' := replicate hm'' (const (encOut := encBool) false)
      have heqP := unary_beq (listGetDWithInput hrawPar'' hw'' 0)
        (listGetDWithInput hrawPar'' hb.fst'.snd' 0)
      have haccQ := listGetDWithInput (cip_listGetD_default [] hacc'' hw'' hrep'') hb.snd' false
      exact bool_and.comp (heqP.prod haccQ)
    exact bool_and.comp (h12.prod (bool_not.comp hany))
  simp only [empMergeRow_eq_ite]
  exact (unary_beq hpCode (const 0)).ite hbr0 hbr1

private theorem cip_empAliveStep :
    ComputableInPolyTime
      (fun p : ((((ℕ × List ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ =>
        empAliveStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair
        (encPair (encPair (encPair (encPair encUnary (encList encUnary))
          (encList (encList encBool))) (encList encBool)) (encList encBool))
        encUnary)
      encBool := by
  let encL := encPair (encPair (encPair (encPair encUnary (encList encUnary))
    (encList (encList encBool))) (encList encBool)) (encList encBool)
  let enc0 := encPair encL encUnary
  have h1 := fst encL encUnary
  have hsz := h1.fst'.fst'.fst'.fst'
  have hrawPar := h1.fst'.fst'.fst'.snd'
  have hmergeLab := h1.fst'.fst'.snd'
  have hgreen := h1.fst'.snd'
  have hacc := h1.snd'
  have hu := snd encL encUnary
  have hlt := unary_lt' hu (unary_mul' (const 2) hsz)
  have hne : ComputableInPolyTime
      (fun p : ((((ℕ × List ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ =>
        (p.1.1.1.2.getD p.2 []).any id)
      enc0 encBool :=
    anyWithInput (test := fun _ b => b) (listGetDWithInput hmergeLab hu []) (snd enc0 encBool)
  have hpCode := listGetDWithInput hrawPar hu 0
  have hp := unary_sub' hpCode (const 1)
  have hbr0 := bool_and.comp ((unary_lt' hu hsz).prod hne)
  have hbr1 := bool_and.comp
    ((bool_and.comp ((listGetDWithInput hacc hp false).prod
      (bool_not.comp (listGetDWithInput hgreen hp false)))).prod hne)
  simp only [empAliveStep_eq_ite]
  exact hlt.ite ((unary_beq hpCode (const 0)).ite hbr0 hbr1) (const false)

private theorem empMergeRow_length (m sz : ℕ) (rawPar : List ℕ)
    (rawLab acc : List (List Bool)) (w : ℕ)
    (hraw : ∀ row ∈ rawLab, row.length = m) :
    (empMergeRow m sz rawPar rawLab acc w).length = m := by
  simp only [empMergeRow_eq_ite]
  split_ifs
  · by_cases hw : w < rawLab.length
    · rw [List.getD_eq_getElem _ _ hw]; exact hraw _ (List.getElem_mem hw)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hw)]; simp
  · simp
  · simp

private theorem cip_empPitermanStep :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        empPitermanStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encATAStates encNat) encUnary) encNat)
      (encPair encNat encUnary) := by
  let P := ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ
  let encP : P ↪ List Bool := encPair (encPair (encPair encATAStates encNat) encUnary) encNat
  let mFn : P → ℕ := fun p => empM p.1.1.1.length
  let parFn : P → List ℕ := fun p =>
    (List.range (mFn p)).map fun i => (p.2 / (mFn p + 1) ^ i) % (mFn p + 1)
  let deepFn : P → List ℕ := fun p =>
    (List.range (mFn p)).map fun i => (p.2 / (mFn p + 1) ^ (mFn p + i)) % (mFn p + 1)
  let labelTabFn : P → List (List Bool) := fun p =>
    (List.range (mFn p)).map fun v =>
      (List.range (mFn p)).map fun q =>
        let dq := (deepFn p).getD q 0
        !(dq == 0) && empIsAnc (parFn p) (mFn p) v (dq - 1)
  let szFn : P → ℕ := fun p =>
    (List.range (mFn p)).countP fun v => ((labelTabFn p).getD v []).any id
  let rawParFn : P → List ℕ := fun p =>
    (List.range (2 * mFn p)).map fun w =>
      if decide (w < szFn p) then (parFn p).getD w 0
      else if decide (w < 2 * szFn p) then (w - szFn p) + 1
      else 0
  let stepMatFn : P → List (List Bool) := fun p =>
    (List.range (mFn p)).map fun q =>
      (List.range (mFn p)).map fun q' => empBadBranchStep p.1.1.1 p.1.1.2 p.1.2 q q'
  let rawLabFn : P → List (List Bool) := fun p =>
    (List.range (2 * mFn p)).map fun w =>
      if decide (w < szFn p) then
        let row := (labelTabFn p).getD w []
        (List.range (mFn p)).map fun q' =>
          (List.range (mFn p)).any fun q =>
            row.getD q false && ((stepMatFn p).getD q []).getD q' false
      else if decide (w < 2 * szFn p) then
        let row := (labelTabFn p).getD (w - szFn p) []
        (List.range (mFn p)).map fun q' =>
          let mode' := q' % (2 * p.1.1.1.length + 1)
          decide (0 < mode' ∧ mode' % 2 = 0) &&
            (List.range (mFn p)).any fun q =>
              row.getD q false && ((stepMatFn p).getD q []).getD q' false
      else List.replicate (mFn p) false
  let mergeLabFn : P → List (List Bool) := fun p =>
    (List.range (2 * mFn p)).foldl
      (fun acc w => acc ++ [empMergeRow (mFn p) (szFn p) (rawParFn p) (rawLabFn p) acc w]) []
  let greenListFn : P → List Bool := fun p =>
    (List.range (2 * mFn p)).map fun u =>
      let rowU := (mergeLabFn p).getD u []
      rowU.any id &&
      (List.range (mFn p)).all fun q =>
        !(rowU.getD q false) ||
        (List.range (2 * mFn p)).any fun w =>
          (rawParFn p).getD w 0 == u + 1 && ((mergeLabFn p).getD w []).getD q false
  let aliveListFn : P → List Bool := fun p =>
    (List.range (2 * mFn p)).foldl
      (fun acc u => acc ++ [empAliveStep (szFn p) (rawParFn p) (mergeLabFn p)
        (greenListFn p) acc u]) []
  let survFn : P → List ℕ := fun p =>
    (List.range (2 * mFn p)).filter fun u => (aliveListFn p).getD u false
  let survLenFn : P → ℕ := fun p => min (survFn p).length (mFn p)
  let newParFn : P → List ℕ := fun p =>
    (List.range (mFn p)).map fun i =>
      if decide (i < survLenFn p) then
        let pCode := (rawParFn p).getD ((survFn p).getD i 0) 0
        if pCode == 0 then 0
        else empLastWherePlusOne (survLenFn p) fun j => (survFn p).getD j 0 == pCode - 1
      else 0
  let newDeepFn : P → List ℕ := fun p =>
    (List.range (mFn p)).map fun q =>
      empLastWherePlusOne (survLenFn p) fun i =>
        ((mergeLabFn p).getD ((survFn p).getD i 0) []).getD q false
  have hst : ComputableInPolyTime (fun p : P => p.1.1.1) encP encATAStates :=
    (fst (encPair (encPair encATAStates encNat) encUnary) encNat).fst'.fst'
  have hc : ComputableInPolyTime (fun p : P => p.1.1.2) encP encNat :=
    (fst (encPair (encPair encATAStates encNat) encUnary) encNat).fst'.snd'
  have hd : ComputableInPolyTime (fun p : P => p.1.2) encP encUnary :=
    (fst (encPair (encPair encATAStates encNat) encUnary) encNat).snd'
  have ht : ComputableInPolyTime (fun p : P => p.2) encP encNat :=
    snd (encPair (encPair encATAStates encNat) encUnary) encNat
  have hn := (length_list _).comp hst
  have hm : ComputableInPolyTime mFn encP encUnary := cip_empM.comp hn
  have hbase := unary_add' hm (const 1)
  have hpar : ComputableInPolyTime parFn encP (encList encUnary) := by
    refine mapWithInput (range.comp hm) ?_
    have hp := fst encP encUnary
    have hi := snd encP encUnary
    have hbu := hbase.comp hp
    have hpow := binary_pow' (unary_to_binary.comp hbu) hi
    exact cip_binary_mod_pos_unary (binary_div.comp ((ht.comp hp).prod hpow)) hbu
      (fun _ => Nat.succ_pos _)
  have hdeep : ComputableInPolyTime deepFn encP (encList encUnary) := by
    refine mapWithInput (range.comp hm) ?_
    have hp := fst encP encUnary
    have hi := snd encP encUnary
    have hbu := hbase.comp hp
    have hpow := binary_pow' (unary_to_binary.comp hbu) (unary_add' (hm.comp hp) hi)
    exact cip_binary_mod_pos_unary (binary_div.comp ((ht.comp hp).prod hpow)) hbu
      (fun _ => Nat.succ_pos _)
  have hlabelTab : ComputableInPolyTime labelTabFn encP (encList (encList encBool)) := by
    refine mapWithInput (range.comp hm) ?_
    have hp := fst encP encUnary
    refine mapWithInput (range.comp (hm.comp hp)) ?_
    have ha := fst (encPair encP encUnary) encUnary
    have hq := snd (encPair encP encUnary) encUnary
    have hdq := listGetDWithInput (hdeep.comp ha.fst') hq 0
    have hnz := bool_not.comp (unary_beq hdq (const 0))
    have hanc := cip_empIsAnc.comp
      ((((hpar.comp ha.fst').prod (hm.comp ha.fst')).prod ha.snd').prod (unary_sub' hdq (const 1)))
    exact bool_and.comp (hnz.prod hanc)
  have hsz : ComputableInPolyTime szFn encP encUnary := by
    refine countPWithInput (range.comp hm) ?_
    exact anyWithInput (test := fun _ b => b)
      (listGetDWithInput (hlabelTab.comp (fst encP encUnary)) (snd encP encUnary) [])
      (snd (encPair encP encUnary) encBool)
  have hrawPar : ComputableInPolyTime rawParFn encP (encList encUnary) := by
    refine mapWithInput (range.comp (unary_mul' (const 2) hm)) ?_
    have hp := fst encP encUnary
    have hw := snd encP encUnary
    have hsz' := hsz.comp hp
    exact (unary_lt' hw hsz').ite (listGetDWithInput (hpar.comp hp) hw 0)
      ((unary_lt' hw (unary_mul' (const 2) hsz')).ite
        (unary_add' (unary_sub' hw hsz') (const 1)) (const 0))
  have hstepMat : ComputableInPolyTime stepMatFn encP (encList (encList encBool)) := by
    refine mapWithInput (range.comp hm) ?_
    have hp := fst encP encUnary
    refine mapWithInput (range.comp (hm.comp hp)) ?_
    have ha := fst (encPair encP encUnary) encUnary
    have hq' := snd (encPair encP encUnary) encUnary
    exact cip_empBadBranchStep.comp
      (((((hst.comp ha.fst').prod (hc.comp ha.fst')).prod (hd.comp ha.fst')).prod ha.snd').prod hq')
  have hrawLab : ComputableInPolyTime rawLabFn encP (encList (encList encBool)) := by
    refine mapWithInput (range.comp (unary_mul' (const 2) hm)) ?_
    have hp := fst encP encUnary
    have hw := snd encP encUnary
    have hsz' := hsz.comp hp
    have hm' := hm.comp hp
    have hbr0 : ComputableInPolyTime
        (fun a : P × ℕ =>
          let row := (labelTabFn a.1).getD a.2 []
          (List.range (mFn a.1)).map fun q' =>
            (List.range (mFn a.1)).any fun q =>
              row.getD q false && ((stepMatFn a.1).getD q []).getD q' false)
        (encPair encP encUnary) (encList encBool) := by
      refine mapWithInput (range.comp hm') ?_
      have hb := fst (encPair encP encUnary) encUnary
      refine anyWithInput (range.comp (hm.comp hb.fst')) ?_
      have hc' := fst (encPair (encPair encP encUnary) encUnary) encUnary
      have hq := snd (encPair (encPair encP encUnary) encUnary) encUnary
      have hrow := listGetDWithInput (hlabelTab.comp hc'.fst'.fst') hc'.fst'.snd' []
      have hsm := listGetDWithInput (hstepMat.comp hc'.fst'.fst') hq []
      exact bool_and.comp ((listGetDWithInput hrow hq false).prod
        (listGetDWithInput hsm hc'.snd' false))
    have hbr1 : ComputableInPolyTime
        (fun a : P × ℕ =>
          let row := (labelTabFn a.1).getD (a.2 - szFn a.1) []
          (List.range (mFn a.1)).map fun q' =>
            let mode' := q' % (2 * a.1.1.1.1.length + 1)
            decide (0 < mode' ∧ mode' % 2 = 0) &&
              (List.range (mFn a.1)).any fun q =>
                row.getD q false && ((stepMatFn a.1).getD q []).getD q' false)
        (encPair encP encUnary) (encList encBool) := by
      refine mapWithInput (range.comp hm') ?_
      have hb := fst (encPair encP encUnary) encUnary
      have hq' := snd (encPair encP encUnary) encUnary
      have hn'' := hn.comp hb.fst'
      have hmode' := cip_unary_mod hq' (unary_add' (unary_mul' (const 2) hn'') (const 1))
      have hacc : ComputableInPolyTime
          (fun b : (P × ℕ) × ℕ =>
            let mode' := b.2 % (2 * b.1.1.1.1.1.length + 1)
            decide (0 < mode' ∧ mode' % 2 = 0))
          (encPair (encPair encP encUnary) encUnary) encBool := by
        have h := bool_and.comp
          ((unary_lt' (const 0) hmode').prod
            (decide_eq' (cip_unary_mod hmode' (const 2)) (const 0)))
        refine h.of_enc_eq fun b => ?_
        simp [Bool.decide_and]
      have hany : ComputableInPolyTime
          (fun b : (P × ℕ) × ℕ =>
            let row := (labelTabFn b.1.1).getD (b.1.2 - szFn b.1.1) []
            (List.range (mFn b.1.1)).any fun q =>
              row.getD q false && ((stepMatFn b.1.1).getD q []).getD b.2 false)
          (encPair (encPair encP encUnary) encUnary) encBool := by
        refine anyWithInput (range.comp (hm.comp hb.fst')) ?_
        have hc' := fst (encPair (encPair encP encUnary) encUnary) encUnary
        have hq := snd (encPair (encPair encP encUnary) encUnary) encUnary
        have hrow := listGetDWithInput (hlabelTab.comp hc'.fst'.fst')
          (unary_sub' hc'.fst'.snd' (hsz.comp hc'.fst'.fst')) []
        have hsm := listGetDWithInput (hstepMat.comp hc'.fst'.fst') hq []
        exact bool_and.comp ((listGetDWithInput hrow hq false).prod
          (listGetDWithInput hsm hc'.snd' false))
      exact bool_and.comp (hacc.prod hany)
    exact (unary_lt' hw hsz').ite hbr0
      ((unary_lt' hw (unary_mul' (const 2) hsz')).ite hbr1 (replicate hm' (const false)))
  have hmergeLab : ComputableInPolyTime mergeLabFn encP (encList (encList encBool)) := by
    let encParM := encPair (encPair (encPair encUnary encUnary) (encList encUnary))
      (encList (encList encBool))
    have hparM := ((hm.prod hsz).prod hrawPar).prod hrawLab
    have hstepM : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × List (List Bool)) × List (List Bool)) × ℕ =>
          q.1.2 ++ [empMergeRow q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2])
        (encPair (encPair encParM (encList (encList encBool))) encUnary)
        (encList (encList encBool)) :=
      (snoc (encList encBool)).comp ((fst (encPair encParM (encList (encList encBool)))
        encUnary).snd'.prod cip_empMergeRow)
    have hbound : PolyBounded (fun p : P => (encP p).length)
        (fun p => (2 * mFn p) * (2 * (mFn p * 3) + 1)) :=
      ((PolyBounded.const 2).mul hm.polyBounded).mul
        (((PolyBounded.const 2).mul (hm.polyBounded.mul (.const 3))).add (.const 1))
    exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
      (encP := encParM) (encB := encList (encList encBool))
      (par := fun p => (((mFn p, szFn p), rawParFn p), rawLabFn p))
      (list := fun p => List.range (2 * mFn p)) (init := fun _ => [])
      (step := fun par acc w => acc ++ [empMergeRow par.1.1.1 par.1.1.2 par.1.2 par.2 acc w])
      hparM (range.comp (unary_mul' (const 2) hm)) (const []) hstepM
      (fun p consumed acc => acc.length = consumed.length ∧ ∀ row ∈ acc, row.length = mFn p)
      (fun _ => ⟨rfl, fun _ h => by simp at h⟩)
      (fun p consumed acc w _ hinv => by
        refine ⟨by simp [hinv.1], fun row hrow => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hrow
        rcases hrow with h1 | rfl
        · exact hinv.2 row h1
        · refine empMergeRow_length _ _ _ _ _ _ fun r hr => ?_
          simp only [rawLabFn, List.mem_map, List.mem_range] at hr
          obtain ⟨w', _, rfl⟩ := hr
          split_ifs <;> simp)
      hbound
      (fun p consumed acc hpref hinv => by
        have hlen_le : acc.length ≤ 2 * mFn p := by
          rw [hinv.1]
          have := hpref.length_le
          simpa [List.length_range] using this
        have hrow_le : ∀ row ∈ acc, (encList encBool row).length ≤ mFn p * 3 := by
          intro row hrow
          have h := length_encList_le encBool row (b := 1) (fun _ _ => by simp)
          rw [hinv.2 row hrow] at h
          exact h
        exact (length_encList_le (encList encBool) acc hrow_le).trans
          (Nat.mul_le_mul_right _ hlen_le))).1
  have hgreenList : ComputableInPolyTime greenListFn encP (encList encBool) := by
    refine mapWithInput (range.comp (unary_mul' (const 2) hm)) ?_
    have hp := fst encP encUnary
    have hu := snd encP encUnary
    have hrowU := listGetDWithInput (hmergeLab.comp hp) hu []
    have hne := anyWithInput (test := fun _ b => b) hrowU (snd (encPair encP encUnary) encBool)
    have hall : ComputableInPolyTime
        (fun a : P × ℕ =>
          let rowU := (mergeLabFn a.1).getD a.2 []
          (List.range (mFn a.1)).all fun q =>
            !(rowU.getD q false) ||
            (List.range (2 * mFn a.1)).any fun w =>
              (rawParFn a.1).getD w 0 == a.2 + 1 && ((mergeLabFn a.1).getD w []).getD q false)
        (encPair encP encUnary) encBool := by
      refine cip_allWithInput (range.comp (hm.comp hp)) ?_
      have hb := fst (encPair encP encUnary) encUnary
      have hq := snd (encPair encP encUnary) encUnary
      have hnot := bool_not.comp (listGetDWithInput
        (listGetDWithInput (hmergeLab.comp hb.fst') hb.snd' []) hq false)
      have hany : ComputableInPolyTime
          (fun c : (P × ℕ) × ℕ =>
            (List.range (2 * mFn c.1.1)).any fun w =>
              (rawParFn c.1.1).getD w 0 == c.1.2 + 1 &&
                ((mergeLabFn c.1.1).getD w []).getD c.2 false)
          (encPair (encPair encP encUnary) encUnary) encBool := by
        refine anyWithInput (range.comp (unary_mul' (const 2) (hm.comp hb.fst'))) ?_
        have hd' := fst (encPair (encPair encP encUnary) encUnary) encUnary
        have hw := snd (encPair (encPair encP encUnary) encUnary) encUnary
        have heq := unary_beq (listGetDWithInput (hrawPar.comp hd'.fst'.fst') hw 0)
          (unary_add' hd'.fst'.snd' (const 1))
        have hmem := listGetDWithInput (listGetDWithInput (hmergeLab.comp hd'.fst'.fst') hw [])
          hd'.snd' false
        exact bool_and.comp (heq.prod hmem)
      exact bool_or' hnot hany
    exact bool_and.comp (hne.prod hall)
  have haliveList : ComputableInPolyTime aliveListFn encP (encList encBool) := by
    let encParA := encPair (encPair (encPair encUnary (encList encUnary))
      (encList (encList encBool))) (encList encBool)
    have hparA := ((hsz.prod hrawPar).prod hmergeLab).prod hgreenList
    have hstepA : ComputableInPolyTime
        (fun q : ((((ℕ × List ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ =>
          q.1.2 ++ [empAliveStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2])
        (encPair (encPair encParA (encList encBool)) encUnary) (encList encBool) :=
      (snoc encBool).comp ((fst (encPair encParA (encList encBool)) encUnary).snd'.prod
        cip_empAliveStep)
    have hbound : PolyBounded (fun p : P => (encP p).length) (fun p => (2 * mFn p) * 3) :=
      ((PolyBounded.const 2).mul hm.polyBounded).mul (.const 3)
    exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
      (encP := encParA) (encB := encList encBool)
      (par := fun p => (((szFn p, rawParFn p), mergeLabFn p), greenListFn p))
      (list := fun p => List.range (2 * mFn p)) (init := fun _ => [])
      (step := fun par acc u => acc ++ [empAliveStep par.1.1.1 par.1.1.2 par.1.2 par.2 acc u])
      hparA (range.comp (unary_mul' (const 2) hm)) (const []) hstepA
      (fun _ consumed acc => acc.length = consumed.length)
      (fun _ => rfl)
      (fun _ _ _ _ _ h => by simp [h])
      hbound
      (fun p consumed acc hpref hinv => by
        have hlen_le : acc.length ≤ 2 * mFn p := by
          rw [hinv]; simpa [List.length_range] using hpref.length_le
        exact (length_encList_le encBool acc (b := 1) (fun _ _ => by simp)).trans
          (Nat.mul_le_mul_right 3 hlen_le))).1
  have hsurv : ComputableInPolyTime survFn encP (encList encUnary) :=
    filterWithInput (range.comp (unary_mul' (const 2) hm))
      (listGetDWithInput (haliveList.comp (fst encP encUnary)) (snd encP encUnary) false)
  have hsurvLen : ComputableInPolyTime survLenFn encP encUnary :=
    unary_min.comp (((length_list encUnary).comp hsurv).prod hm)
  have hnewPar : ComputableInPolyTime newParFn encP (encList encUnary) := by
    refine mapWithInput (range.comp hm) ?_
    have hp := fst encP encUnary
    have hi := snd encP encUnary
    have hsl := hsurvLen.comp hp
    have hpCode := listGetDWithInput (hrawPar.comp hp)
      (listGetDWithInput (hsurv.comp hp) hi 0) 0
    have hlast := cip_empLastWherePlusOne
      (pred := fun (a : P × ℕ) j =>
        (survFn a.1).getD j 0 == (rawParFn a.1).getD ((survFn a.1).getD a.2 0) 0 - 1) hsl (by
      have ha := fst (encPair encP encUnary) encUnary
      have hj := snd (encPair encP encUnary) encUnary
      have hpC := listGetDWithInput (hrawPar.comp ha.fst')
        (listGetDWithInput (hsurv.comp ha.fst') ha.snd' 0) 0
      exact unary_beq (listGetDWithInput (hsurv.comp ha.fst') hj 0) (unary_sub' hpC (const 1)))
    exact (unary_lt' hi hsl).ite ((unary_beq hpCode (const 0)).ite (const 0) hlast) (const 0)
  have hnewDeep : ComputableInPolyTime newDeepFn encP (encList encUnary) := by
    refine mapWithInput (range.comp hm) ?_
    have hp := fst encP encUnary
    exact cip_empLastWherePlusOne
      (pred := fun (a : P × ℕ) i =>
        ((mergeLabFn a.1).getD ((survFn a.1).getD i 0) []).getD a.2 false)
      (hsurvLen.comp hp) (by
      have ha := fst (encPair encP encUnary) encUnary
      have hi := snd (encPair encP encUnary) encUnary
      have hrow := listGetDWithInput (hmergeLab.comp ha.fst')
        (listGetDWithInput (hsurv.comp ha.fst') hi 0) []
      exact listGetDWithInput hrow ha.snd' false)
  have htCode' := cip_empDigitsToNat.comp
    (hbase.prod ((listAppend encUnary).comp (hnewPar.prod hnewDeep)))
  have heIdx := cip_empFirstWhere
    (pred := fun p u => (aliveListFn p).getD u false && (greenListFn p).getD u false) hsz hm (by
    have hp := fst encP encUnary
    have hu := snd encP encUnary
    exact bool_and.comp
      ((listGetDWithInput (haliveList.comp hp) hu false).prod
        (listGetDWithInput (hgreenList.comp hp) hu false)))
  have hfIdx := cip_empFirstWhere
    (pred := fun p u => !((aliveListFn p).getD u false)) hsz hm (by
    have hp := fst encP encUnary
    have hu := snd encP encUnary
    exact bool_not.comp (listGetDWithInput (haliveList.comp hp) hu false))
  have hminPrio := (unary_beq hsz (const 0)).ite (const 1)
    (unary_min.comp ((unary_add' (unary_mul' (const 2) hfIdx) (const 1)).prod
      (unary_min.comp ((unary_add' (unary_mul' (const 2) heIdx) (const 2)).prod
        (unary_add' (unary_mul' (const 2) hm) (const 1))))))
  exact htCode'.prod hminPrio

/-! ### Concrete Game Oracle Callbacks (`empOwnerIsOne`, `empPrio`, `empAdj`) -/

theorem cip_empOwnerIsOne :
    ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => empOwnerIsOne p.1 p.2)
      (encPair encATAStates encNat) encBool := by
  have hst := fst encATAStates encNat
  have hv := snd encATAStates encNat
  have hn := (length_list _).comp hst
  simp only [empOwnerIsOne_eq]
  exact binary_le.comp ((cip_empP0Count.comp hn).prod hv)

theorem cip_empPrio :
    ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => empPrio p.1 p.2)
      (encPair encATAStates encNat) encUnary := by
  have hst := fst encATAStates encNat
  have hv := snd encATAStates encNat
  have hn := (length_list _).comp hst
  have hlt := binary_lt' hv (cip_empP0Count.comp hn)
  have hmod := cip_binary_mod_pos_unary hv (cip_empPBound.comp hn)
    (fun p => empPBound_pos p.1.length)
  simp only [empPrio_eq]
  exact hlt.ite hmod (const 0)

theorem cip_empAdj :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => empAdj p.1.1 p.1.2 p.2)
      (encPair (encPair encATAStates encUnary) encNat) (encList encNat) := by
  let Q := (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ
  let encQ : Q ↪ List Bool := encPair (encPair encATAStates encUnary) encNat
  have h1 := fst (encPair encATAStates encUnary) encNat
  have hst := h1.fst'
  have hcB := h1.snd'
  have hv := snd (encPair encATAStates encUnary) encNat
  have hn := (length_list _).comp hst
  have hp0c := cip_empP0Count.comp hn
  have hsB := cip_empSBound.comp hn
  have hpB := unary_to_binary.comp (cip_empPBound.comp hn)
  have hcBbin := cip_empCBound.comp hn
  have hbr0 : ComputableInPolyTime
      (fun p : Q =>
        let n := p.1.1.length
        let qv := p.2 / empPBound n
        let sCode := qv % empSBound n
        let tCode := qv / empSBound n
        ((List.range p.1.2).filter fun cCode => empIsValidLocal p.1.1 sCode cCode).map
          fun cCode => empEncodeP1 n tCode sCode cCode)
      encQ (encList encNat) := by
    have hqv := binary_div.comp (hv.prod hpB)
    have hsCode := binary_mod.comp (hqv.prod hsB)
    have htCode := binary_div.comp (hqv.prod hsB)
    have hfilt := filterWithInput
      (test := fun (p : Q) cCode =>
        empIsValidLocal p.1.1 ((p.2 / empPBound p.1.1.length) % empSBound p.1.1.length) cCode)
      (range.comp hcB) (by
        have hp := fst encQ encUnary
        have hc := unary_to_binary.comp (snd encQ encUnary)
        exact cip_empIsValidLocal.comp (((hst.comp hp).prod (hsCode.comp hp)).prod hc))
    refine mapWithInput hfilt ?_
    have hp := fst encQ encUnary
    have hc := unary_to_binary.comp (snd encQ encUnary)
    have hmap := cip_empEncodeP1.comp
      ((((hn.comp hp).prod (htCode.comp hp)).prod (hsCode.comp hp)).prod hc)
    exact hmap.of_enc_eq fun x => congrArg encNat (by dsimp only [Function.comp_def, id_eq])
  have hbr1 : ComputableInPolyTime
      (fun p : Q =>
        let n := p.1.1.length
        let r := p.2 - empP0Count n
        let cCode := r % empCBound n
        let qr := r / empCBound n
        let sCode := qr % empSBound n
        let tCode := qr / empSBound n
        let reach := empReachLocal p.1.1 cCode sCode
        ((List.range n).filter fun d =>
          reach.getD d false && (p.1.1.getD d (0, 0, 0, 0, 0)).2.1 == 6).map fun d =>
          let res := empPitermanStep p.1.1 cCode d tCode
          let sCode' := empNextActive p.1.1 cCode sCode d
          empEncodeP0 n res.1 sCode' (2 * empM n + 3 - res.2))
      encQ (encList encNat) := by
    have hr := binary_sub' hv hp0c
    have hcCode := binary_mod.comp (hr.prod hcBbin)
    have hqr := binary_div.comp (hr.prod hcBbin)
    have hsCode := binary_mod.comp (hqr.prod hsB)
    have htCode := binary_div.comp (hqr.prod hsB)
    have hreach := cip_empReachLocal.comp ((hst.prod hcCode).prod hsCode)
    have hfilt := filterWithInput
      (test := fun (p : Q) d =>
        let n := p.1.1.length
        let r := p.2 - empP0Count n
        let cCode := r % empCBound n
        let sCode := (r / empCBound n) % empSBound n
        (empReachLocal p.1.1 cCode sCode).getD d false &&
          (p.1.1.getD d (0, 0, 0, 0, 0)).2.1 == 6)
      (range.comp hn) (by
        have hp := fst encQ encUnary
        have hd := snd encQ encUnary
        have hrd := listGetDWithInput (hreach.comp hp) hd false
        have htag := (listGetDWithInput (hst.comp hp) hd (0, 0, 0, 0, 0)).snd'.fst'
        have htest := bool_and.comp (hrd.prod (unary_beq htag (const 6)))
        exact htest.of_enc_eq fun x => congrArg encBool (by dsimp only [Function.comp_def, id_eq]))
    refine mapWithInput hfilt ?_
    have hp := fst encQ encUnary
    have hd := snd encQ encUnary
    have hres := cip_empPitermanStep.comp
      ((((hst.comp hp).prod (hcCode.comp hp)).prod hd).prod (htCode.comp hp))
    have hs' := cip_empNextActive.comp
      ((((hst.comp hp).prod (hcCode.comp hp)).prod (hsCode.comp hp)).prod hd)
    have hpr := unary_sub' (unary_add' (unary_mul' (const 2) (cip_empM.comp (hn.comp hp)))
      (const 3)) hres.snd'
    have hmap := cip_empEncodeP0.comp ((((hn.comp hp).prod hres.fst').prod hs').prod hpr)
    exact hmap.of_enc_eq fun x => congrArg encNat (by dsimp only [Function.comp_def, id_eq])
  exact ((binary_lt' hv hp0c).ite hbr0 hbr1).of_enc_eq fun p =>
    congrArg (encList encNat) (by rw [empAdj_eq]; dsimp only [Function.comp_def])

end Papers.arxiv_1602_00912
