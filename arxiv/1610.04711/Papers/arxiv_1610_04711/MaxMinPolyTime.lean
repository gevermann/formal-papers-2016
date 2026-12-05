module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_1610_04711.MaxMinAcyclicAlg
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.List.GetD
import Papers.arxiv_1610_04711.GraphPolyTime

/-!
# Polynomial-Time Certificates for Max-Min Allocation and Strict Expansion Rounding (Lemmas 1, 2, 7)

This module provides native multi-tape Turing machine polynomial-time certificates
(`ComputableInPolyTime`) for `acyclicAlloc` (Lemma 1 `\label{forrest}`), `unsplittingAlloc`
(Lemma 2 `\label{stars}`), and `roundWeightedQExpansion` (repaired Lemma 7 `\label{qstrict}`).
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section MaxMinPolyTimeProofs

attribute [local irreducible] encGraph encNat encUnary encList encPair encBool encOption

private abbrev encMat := encList (encList encNat)

private theorem poly_range_bin {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encNat) :=
  poly_of_fun_eq
    (mapWithInput (f := fun (_ : α) (n : ℕ) => n) (unary_range' hf)
      (poly_of_fun_eq (unary_to_binary.comp (snd encIn encUnary))
        fun _ => by simp only [Function.comp_apply]))
    fun _ => by simp

private abbrev encAllocIn := encPair (encPair encUnary encUnary) encMat

private theorem poly_allocIn_nA :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.1) encAllocIn encUnary :=
  poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl

private theorem poly_allocIn_nB :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.2) encAllocIn encUnary :=
  poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl

private theorem poly_normAlloc :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => normAlloc p.1.1 p.1.2 p.2)
      encAllocIn encMat := by
  refine poly_of_fun_eq (mapWithInput (unary_range' poly_allocIn_nA) ?_) fun p => by
    rw [normAlloc_eq]
  let enc1 := encPair encAllocIn encUnary
  have hnB1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.1.2)
      enc1 encUnary :=
    poly_of_fun_eq (poly_allocIn_nB.comp (fst _ _)) fun _ => rfl
  refine mapWithInput (unary_range' hnB1) ?_
  let enc2 := encPair enc1 encUnary
  have hf2 : ComputableInPolyTime (fun y : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ => y.1.1.2)
      enc2 encMat :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have ha2 : ComputableInPolyTime (fun y : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ => y.1.2)
      enc2 encUnary :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  exact listGetDWithInput (listGetDWithInput hf2 ha2 []) (snd _ _) 0

private theorem poly_supportGraphOfAlloc :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => supportGraphOfAlloc p.1.1 p.1.2 p.2)
      encAllocIn encGraph := by
  have hV : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => List.range (p.1.1 + p.1.2))
      encAllocIn (encList encNat) := poly_range_bin (unary_add' poly_allocIn_nA poly_allocIn_nB)
  have hE : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        (List.range p.1.1).flatMap fun a =>
          ((List.range p.1.2).filter fun b => decide (0 < (p.2.getD a []).getD b 0)).map
            fun b => (a, p.1.1 + b))
      encAllocIn (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (unary_range' poly_allocIn_nA) ?_
    let enc1 := encPair encAllocIn encUnary
    have hnB1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.1.2)
        enc1 encUnary :=
      poly_of_fun_eq (poly_allocIn_nB.comp (fst _ _)) fun _ => rfl
    have hfilt : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
          (List.range x.1.1.2).filter fun b => decide (0 < (x.1.2.getD x.2 []).getD b 0))
        enc1 (encList encUnary) := by
      refine filterWithInput (unary_range' hnB1) ?_
      let enc2 := encPair enc1 encUnary
      have hf2 : ComputableInPolyTime (fun y : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ => y.1.1.2)
          enc2 encMat := poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
      have ha2 : ComputableInPolyTime (fun y : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ => y.1.2)
          enc2 encUnary := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
      exact poly_of_fun_eq
        (binary_pos.comp (listGetDWithInput (listGetDWithInput hf2 ha2 []) (snd _ _) 0))
        fun _ => by simp only [Function.comp_apply]
    refine mapWithInput hfilt ?_
    let enc2 := encPair enc1 encUnary
    have ha2 : ComputableInPolyTime (fun y : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ => y.1.2)
        enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
        fun _ => by simp only [Function.comp_apply]
    have hnA2 : ComputableInPolyTime (fun y : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ => y.1.1.1.1)
        enc2 encUnary :=
      poly_of_fun_eq (poly_allocIn_nA.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hb2 : ComputableInPolyTime
        (fun y : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ => y.1.1.1.1 + y.2) enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (unary_add' hnA2 (snd _ _)))
        fun _ => by simp only [Function.comp_apply]
    exact ha2.prod hb2
  exact poly_of_fun_eq (encGraph_mk_polyTime hV hE) fun p => by rw [supportGraphOfAlloc_eq]

private theorem poly_deleteBipEdge :
    ComputableInPolyTime (fun p : (ℕ × Graph) × ℕ × ℕ => deleteBipEdge p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encGraph) (encPair encUnary encUnary)) encGraph := by
  let encIn := encPair (encPair encUnary encGraph) (encPair encUnary encUnary)
  have hH : ComputableInPolyTime (fun p : (ℕ × Graph) × ℕ × ℕ => p.1.2) encIn encGraph :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hV : ComputableInPolyTime (fun p : (ℕ × Graph) × ℕ × ℕ => p.1.2.vertices)
      encIn (encList encNat) :=
    poly_of_fun_eq ((by fun_prop : ComputableInPolyTime Graph.vertices encGraph _).comp hH)
      fun _ => by simp only [Function.comp_apply]
  have hE0 : ComputableInPolyTime (fun p : (ℕ × Graph) × ℕ × ℕ => p.1.2.edges)
      encIn (encList (encPair encNat encNat)) :=
    poly_of_fun_eq ((by fun_prop : ComputableInPolyTime Graph.edges encGraph _).comp hH)
      fun _ => by simp only [Function.comp_apply]
  have hE : ComputableInPolyTime
      (fun p : (ℕ × Graph) × ℕ × ℕ =>
        p.1.2.edges.filter fun e =>
          !((decide (e.1 = p.2.1) && decide (e.2 = p.1.1 + p.2.2)) ||
            (decide (e.1 = p.1.1 + p.2.2) && decide (e.2 = p.2.1))))
      encIn (encList (encPair encNat encNat)) := by
    refine filterWithInput hE0 ?_
    let enc1 := encPair encIn (encPair encNat encNat)
    have he1 : ComputableInPolyTime (fun x : ((ℕ × Graph) × ℕ × ℕ) × ℕ × ℕ => x.2.1) enc1 encNat :=
      poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
    have he2 : ComputableInPolyTime (fun x : ((ℕ × Graph) × ℕ × ℕ) × ℕ × ℕ => x.2.2) enc1 encNat :=
      poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
    have ha0 : ComputableInPolyTime (fun x : ((ℕ × Graph) × ℕ × ℕ) × ℕ × ℕ => x.1.2.1)
        enc1 encNat :=
      poly_of_fun_eq (unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp (fst _ _))))
        fun _ => by simp only [Function.comp_apply]
    have hb0 : ComputableInPolyTime (fun x : ((ℕ × Graph) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 + x.1.2.2)
        enc1 encNat :=
      poly_of_fun_eq
        (unary_to_binary.comp (unary_add'
          (poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl)
          (poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (fst _ _))) fun _ => rfl)))
        fun _ => by simp only [Function.comp_apply]
    exact poly_of_fun_eq
      ((bool_or'
        (bool_and' (decide_eq' he1 ha0) (decide_eq' he2 hb0))
        (bool_and' (decide_eq' he1 hb0) (decide_eq' he2 ha0))).ite (const false) (const true))
      fun x => by
        cases ((decide (x.2.1 = x.1.2.1) && decide (x.2.2 = x.1.1.1 + x.1.2.2)) ||
          (decide (x.2.1 = x.1.1.1 + x.1.2.2) && decide (x.2.2 = x.1.2.1))) <;> rfl
  exact poly_of_fun_eq (encGraph_mk_polyTime hV hE) fun p => by rw [deleteBipEdge_eq]

private theorem poly_reachStep' :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  let encP1 := encPair encIn encNat
  let encP2 := encPair encP1 encNat
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hcur : ComputableInPolyTime (fun p : ((Graph × List ℕ) × List ℕ) × ℕ => p.1.2)
      encP1 (encList encNat) := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hG2 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
      encP2 encGraph :=
    poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
  have hv2 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
      encP2 encNat := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  exact poly_of_fun_eq
    (filterWithInput hS (anyWithInput hcur
      (bool_or' (decide_eq' (snd _ _) hv2)
        (Graph.computableInPolyTime_adjBool_comp hG2 (snd _ _) hv2))))
    fun p => by rw [reachStep_eq]

private theorem poly_bfsReachAt :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => bfsReachAt p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encUnary) (encList encNat) := by
  let encIn := encPair (encPair (encPair encGraph (encList encNat)) encNat) encUnary
  have hpar : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1)
      encIn (encPair encGraph (encList encNat)) :=
    poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have hS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encIn (encList encNat) :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2.filter fun v => decide (v = p.1.2))
      encIn (encList encNat) :=
    filterWithInput hS
      (decide_eq' (snd _ _)
        (poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl))
  have hbound : PolyBounded (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (encIn p).length)
      (fun p => (encList encNat p.1.1.2).length) :=
    (poly_of_fun_eq ((ComputableInPolyTime.encoding_length (encList encNat)).comp hS)
      fun _ => by simp only [Function.comp_apply]).polyBounded
  have hiter := iterateWith (step := fun (par : Graph × List ℕ) (cur : List ℕ) =>
      reachStep par.1 par.2 cur) hpar (snd _ _) hinit poly_reachStep' hbound fun p i _ => by
    cases i with
    | zero => exact length_encList_filter_le encNat p.1.1.2 _
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact length_encList_filter_le encNat p.1.1.2 _
  exact poly_of_fun_eq hiter fun p => by rw [bfsReachAt_eq]

private theorem poly_bfsDist :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => bfsDist p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encUnary := by
  let encIn := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encIn (encList encNat) :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hlen : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2.length)
      encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hS)
      fun _ => by simp only [Function.comp_apply]
  have hfind : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.2.length).find? fun d =>
          (bfsReachAt p.1.1.1 p.1.1.2 p.1.2 d).any fun w => decide (w = p.2))
      encIn (encOption encUnary) := by
    refine findWithInput (unary_range' hlen) ?_
    let enc1 := encPair encIn encUnary
    have hbfs : ComputableInPolyTime
        (fun x : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => bfsReachAt x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2)
        enc1 (encList encNat) :=
      poly_of_fun_eq
        (poly_bfsReachAt.comp
          ((poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl).prod (snd _ _)))
        fun _ => by simp only [Function.comp_apply]
    exact anyWithInput hbfs
      (decide_eq' (snd _ _)
        (poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl))
  exact poly_of_fun_eq (optionGetDWithInput hfind hlen) fun p => by rw [bfsDist_eq]

private theorem poly_backtrackStep :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × List ℕ => backtrackStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat))
      (encList encNat) := by
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  let encIn := encPair encP (encList encNat)
  have hlen2 : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × List ℕ => p.2.length)
      encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp (snd _ _))
      fun _ => by simp only [Function.comp_apply]
  have hcur : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × List ℕ => p.2.getD 0 p.1.2) encIn encNat :=
    poly_of_fun_eq
      ((unary_eq' hlen2 (const 0)).ite
        (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)
        (listGetDWithInput (snd _ _) (const 0) 0))
      fun p => by cases p.2 <;> rfl
  have hd : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × List ℕ => bfsDist p.1.1.1 p.1.1.2 p.1.2 (p.2.getD 0 p.1.2))
      encIn encUnary :=
    poly_of_fun_eq (poly_bfsDist.comp ((fst _ _).prod hcur))
      fun _ => by simp only [Function.comp_apply]
  have hS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × List ℕ => p.1.1.2)
      encIn (encList encNat) :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hfind : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × List ℕ =>
        p.1.1.2.find? fun x =>
          p.1.1.1.adjBool x (p.2.getD 0 p.1.2) &&
          (bfsReachAt p.1.1.1 p.1.1.2 p.1.2
            (bfsDist p.1.1.1 p.1.1.2 p.1.2 (p.2.getD 0 p.1.2) - 1)).any fun w => decide (w = x))
      encIn (encOption encNat) := by
    refine findWithInput hS ?_
    let enc1 := encPair encIn encNat
    have hH1 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × List ℕ) × ℕ => q.1.1.1.1)
        enc1 encGraph :=
      poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
    have hcur1 : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × ℕ) × List ℕ) × ℕ => q.1.2.getD 0 q.1.1.2) enc1 encNat :=
      poly_of_fun_eq (hcur.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    have hdm1 : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × ℕ) × List ℕ) × ℕ =>
          bfsDist q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2.getD 0 q.1.1.2) - 1) enc1 encUnary :=
      unary_sub' (poly_of_fun_eq (hd.comp (fst _ _)) fun _ => by simp only [Function.comp_apply])
        (const 1)
    have hbfs1 : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × ℕ) × List ℕ) × ℕ =>
          bfsReachAt q.1.1.1.1 q.1.1.1.2 q.1.1.2
            (bfsDist q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2.getD 0 q.1.1.2) - 1))
        enc1 (encList encNat) :=
      poly_of_fun_eq
        (poly_bfsReachAt.comp
          ((poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl).prod hdm1))
        fun _ => by simp only [Function.comp_apply]
    exact bool_and'
      (Graph.computableInPolyTime_adjBool_comp hH1 (snd _ _) hcur1)
      (anyWithInput hbfs1
        (decide_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)))
  have hprev : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × List ℕ =>
        (p.1.1.2.find? fun x =>
          p.1.1.1.adjBool x (p.2.getD 0 p.1.2) &&
          (bfsReachAt p.1.1.1 p.1.1.2 p.1.2
            (bfsDist p.1.1.1 p.1.1.2 p.1.2 (p.2.getD 0 p.1.2) - 1)).any fun w =>
              decide (w = x)).getD p.1.2)
      encIn encNat :=
    optionGetDWithInput hfind (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)
  have hcons : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × List ℕ =>
        (p.1.1.2.find? fun x =>
          p.1.1.1.adjBool x (p.2.getD 0 p.1.2) &&
          (bfsReachAt p.1.1.1 p.1.1.2 p.1.2
            (bfsDist p.1.1.1 p.1.1.2 p.1.2 (p.2.getD 0 p.1.2) - 1)).any fun w =>
              decide (w = x)).getD p.1.2 :: p.2)
      encIn (encList encNat) :=
    poly_of_fun_eq ((ComputableInPolyTime.cons encNat).comp (hprev.prod (snd _ _)))
      fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq ((unary_eq' hd (const 0)).ite (snd _ _) hcons) fun p => by
    rw [backtrackStep_eq]

private theorem poly_shortestPath :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => shortestPath p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat) := by
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  let encIn := encPair encP encNat
  have hS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encIn (encList encNat) :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hinit : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => [p.2])
      encIn (encList encNat) :=
    poly_of_fun_eq ((ComputableInPolyTime.cons encNat).comp ((snd _ _).prod (const [])))
      fun _ => by simp only [Function.comp_apply]
  have hbound_fn : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (p.1.1.2.length + 1) *
          (2 * ((encList encNat p.1.1.2).length + (encNat p.1.2).length +
            (encNat p.2).length) + 1))
      encIn encUnary := by
    have hlen : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2.length)
        encIn encUnary :=
      poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hS)
        fun _ => by simp only [Function.comp_apply]
    have hLS : ComputableInPolyTime
        (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (encList encNat p.1.1.2).length) encIn encUnary :=
      poly_of_fun_eq ((ComputableInPolyTime.encoding_length (encList encNat)).comp hS)
        fun _ => by simp only [Function.comp_apply]
    have hLu : ComputableInPolyTime
        (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (encNat p.1.2).length) encIn encUnary :=
      poly_of_fun_eq
        ((ComputableInPolyTime.encoding_length encNat).comp
          (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl))
        fun _ => by simp only [Function.comp_apply]
    have hLv : ComputableInPolyTime
        (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (encNat p.2).length) encIn encUnary :=
      poly_of_fun_eq ((ComputableInPolyTime.encoding_length encNat).comp (snd _ _))
        fun _ => by simp only [Function.comp_apply]
    exact unary_mul' (unary_add' hlen (const 1))
      (unary_add' (unary_mul' (const 2) (unary_add' (unary_add' hLS hLu) hLv)) (const 1))
  have hstep_inv : ∀ (p : ((Graph × List ℕ) × ℕ) × ℕ) (i : ℕ),
      let path := (backtrackStep p.1.1.1 p.1.1.2 p.1.2)^[i] [p.2]
      path.length ≤ i + 1 ∧
      ∀ x ∈ path, x ∈ p.1.1.2 ∨ x = p.1.2 ∨ x = p.2 := by
    intro p i
    induction i with
    | zero => exact ⟨le_rfl, fun x hx => Or.inr (Or.inr (List.mem_singleton.mp hx))⟩
    | succ i ih =>
      obtain ⟨hlen, hmem⟩ := ih
      set path := (backtrackStep p.1.1.1 p.1.1.2 p.1.2)^[i] [p.2]
      rw [Function.iterate_succ_apply']
      change (backtrackStep p.1.1.1 p.1.1.2 p.1.2 path).length ≤ i + 1 + 1 ∧
        ∀ x ∈ backtrackStep p.1.1.1 p.1.1.2 p.1.2 path, x ∈ p.1.1.2 ∨ x = p.1.2 ∨ x = p.2
      rw [backtrackStep_eq]
      dsimp only
      split_ifs
      · exact ⟨by omega, hmem⟩
      · refine ⟨by simp; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · cases hf : p.1.1.2.find? _ with
          | none => exact Or.inr (Or.inl rfl)
          | some y => exact Or.inl (List.mem_of_find?_eq_some hf)
        · exact hmem x htl
  have hd_le : ∀ p : ((Graph × List ℕ) × ℕ) × ℕ,
      bfsDist p.1.1.1 p.1.1.2 p.1.2 p.2 ≤ p.1.1.2.length := by
    intro p
    rw [bfsDist_eq]
    cases hf : (List.range p.1.1.2.length).find? _ with
    | none => exact le_rfl
    | some d => exact le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))
  have hiter := iterateWith (step := fun (par : (Graph × List ℕ) × ℕ) (path : List ℕ) =>
      backtrackStep par.1.1 par.1.2 par.2 path)
    (fst _ _) poly_bfsDist hinit poly_backtrackStep hbound_fn.polyBounded fun p i hi => by
      obtain ⟨hlen, hmem⟩ := hstep_inv p i
      have hi_le : i ≤ p.1.1.2.length := hi.trans (hd_le p)
      have h1 := length_encList_le encNat ((backtrackStep p.1.1.1 p.1.1.2 p.1.2)^[i] [p.2])
        (b := (encList encNat p.1.1.2).length + (encNat p.1.2).length + (encNat p.2).length)
        fun x hx => by
          rcases hmem x hx with hxS | rfl | rfl
          · have := length_le_encList_of_mem encNat hxS; omega
          · omega
          · omega
      exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  exact poly_of_fun_eq hiter fun p => by rw [shortestPath_eq]

private theorem poly_findCycleEdge :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => findCycleEdge p.1.1 p.1.2 p.2)
      encAllocIn (encOption (encPair encUnary encUnary)) := by
  have hpairs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        (List.range p.1.1).flatMap fun a => (List.range p.1.2).map fun b => (a, b))
      encAllocIn (encList (encPair encUnary encUnary)) := by
    refine flatMapWithInput (unary_range' poly_allocIn_nA) ?_
    let enc1 := encPair encAllocIn encUnary
    refine mapWithInput (unary_range' (poly_of_fun_eq (poly_allocIn_nB.comp (fst _ _))
      fun _ => rfl)) ?_
    exact (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl).prod (snd _ _)
  refine poly_of_fun_eq (findWithInput hpairs ?_) fun p => by rw [findCycleEdge_eq]
  let enc1 := encPair encAllocIn (encPair encUnary encUnary)
  have hf1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => x.1.2)
      enc1 encMat := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have ha1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => x.2.1)
      enc1 encUnary := poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hb1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => x.2.2)
      enc1 encUnary := poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hpos : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => decide (0 < (x.1.2.getD x.2.1 []).getD x.2.2 0))
      enc1 encBool :=
    poly_of_fun_eq (binary_pos.comp (listGetDWithInput (listGetDWithInput hf1 ha1 []) hb1 0))
      fun _ => by simp only [Function.comp_apply]
  have hnA1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => x.1.1.1)
      enc1 encUnary := poly_of_fun_eq (poly_allocIn_nA.comp (fst _ _)) fun _ => rfl
  have hnB1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => x.1.1.2)
      enc1 encUnary := poly_of_fun_eq (poly_allocIn_nB.comp (fst _ _)) fun _ => rfl
  have hH1 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2)
      enc1 encGraph :=
    poly_of_fun_eq (poly_supportGraphOfAlloc.comp (fst _ _))
      fun _ => by simp only [Function.comp_apply]
  have hHdel1 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ =>
        deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2)
      enc1 encGraph :=
    poly_of_fun_eq (poly_deleteBipEdge.comp ((hnA1.prod hH1).prod (snd _ _)))
      fun _ => by simp only [Function.comp_apply]
  have hV1 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => List.range (x.1.1.1 + x.1.1.2))
      enc1 (encList encNat) := poly_range_bin (unary_add' hnA1 hnB1)
  have ha1_bin : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => x.2.1)
      enc1 encNat :=
    poly_of_fun_eq (unary_to_binary.comp ha1) fun _ => by simp only [Function.comp_apply]
  have hreach1 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ =>
        reachIn (deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2)
          (List.range (x.1.1.1 + x.1.1.2)) x.2.1)
      enc1 (encList encNat) :=
    poly_of_fun_eq (computableInPolyTime_reachIn.comp ((hHdel1.prod hV1).prod ha1_bin))
      fun _ => by simp only [Function.comp_apply]
  have htarget1 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ => x.1.1.1 + x.2.2) enc1 encNat :=
    poly_of_fun_eq (unary_to_binary.comp (unary_add' hnA1 hb1))
      fun _ => by simp only [Function.comp_apply]
  have hany : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ =>
        (reachIn (deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2)
          (List.range (x.1.1.1 + x.1.1.2)) x.2.1).any fun v => decide (v = x.1.1.1 + x.2.2))
      enc1 encBool :=
    anyWithInput hreach1
      (decide_eq' (snd _ _)
        (poly_of_fun_eq (htarget1.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]))
  exact bool_and' hpos hany

private theorem poly_acyclicAllocStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => acyclicAllocStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encMat) encMat := by
  let encIn := encPair (encPair encUnary encUnary) encMat
  refine poly_of_fun_eq (optionElimWithInput poly_findCycleEdge (snd _ _) ?_) fun p => by
    rw [acyclicAllocStep_eq]
    cases findCycleEdge p.1.1 p.1.2 p.2 <;> rfl
  let enc1 := encPair encIn (encPair encUnary encUnary)
  let Ty1 := ((ℕ × ℕ) × List (List ℕ)) × ℕ × ℕ
  have hnA1 : ComputableInPolyTime (fun x : Ty1 => x.1.1.1) enc1 encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hnB1 : ComputableInPolyTime (fun x : Ty1 => x.1.1.2) enc1 encUnary :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hf1 : ComputableInPolyTime (fun x : Ty1 => x.1.2) enc1 encMat :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have ha0 : ComputableInPolyTime (fun x : Ty1 => x.2.1) enc1 encUnary :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hb0 : ComputableInPolyTime (fun x : Ty1 => x.2.2) enc1 encUnary :=
    poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hH1 : ComputableInPolyTime
      (fun x : Ty1 => supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) enc1 encGraph :=
    poly_of_fun_eq (poly_supportGraphOfAlloc.comp (fst _ _))
      fun _ => by simp only [Function.comp_apply]
  have hHdel1 : ComputableInPolyTime
      (fun x : Ty1 => deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2)
      enc1 encGraph :=
    poly_of_fun_eq (poly_deleteBipEdge.comp ((hnA1.prod hH1).prod (snd _ _)))
      fun _ => by simp only [Function.comp_apply]
  have hV1 : ComputableInPolyTime (fun x : Ty1 => List.range (x.1.1.1 + x.1.1.2))
      enc1 (encList encNat) := poly_range_bin (unary_add' hnA1 hnB1)
  have ha0_bin : ComputableInPolyTime (fun x : Ty1 => x.2.1) enc1 encNat :=
    poly_of_fun_eq (unary_to_binary.comp ha0) fun _ => by simp only [Function.comp_apply]
  have hnb0_bin : ComputableInPolyTime (fun x : Ty1 => x.1.1.1 + x.2.2) enc1 encNat :=
    poly_of_fun_eq (unary_to_binary.comp (unary_add' hnA1 hb0))
      fun _ => by simp only [Function.comp_apply]
  have hd1 : ComputableInPolyTime
      (fun x : Ty1 =>
        bfsDist (deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2)
          (List.range (x.1.1.1 + x.1.1.2)) x.2.1 (x.1.1.1 + x.2.2))
      enc1 encUnary :=
    poly_of_fun_eq (poly_bfsDist.comp (((hHdel1.prod hV1).prod ha0_bin).prod hnb0_bin))
      fun _ => by simp only [Function.comp_apply]
  have hP1 : ComputableInPolyTime
      (fun x : Ty1 =>
        shortestPath (deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2)
          (List.range (x.1.1.1 + x.1.1.2)) x.2.1 (x.1.1.1 + x.2.2))
      enc1 (encList encNat) :=
    poly_of_fun_eq (poly_shortestPath.comp (((hHdel1.prod hV1).prod ha0_bin).prod hnb0_bin))
      fun _ => by simp only [Function.comp_apply]
  have heven1 : ComputableInPolyTime
      (fun x : Ty1 =>
        let d := bfsDist (deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2)
          x.2.1 x.2.2) (List.range (x.1.1.1 + x.1.1.2)) x.2.1 (x.1.1.1 + x.2.2)
        ((List.range d).map fun k => k + k).filter fun i => decide (i < d))
      enc1 (encList encUnary) :=
    filterWithInput
      (mapWithInput (unary_range' hd1) (unary_add' (snd _ _) (snd _ _)))
      (poly_unary_lt' (snd _ _)
        (poly_of_fun_eq (hd1.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]))
  have hodd1 : ComputableInPolyTime
      (fun x : Ty1 =>
        let d := bfsDist (deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2)
          x.2.1 x.2.2) (List.range (x.1.1.1 + x.1.1.2)) x.2.1 (x.1.1.1 + x.2.2)
        ((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d))
      enc1 (encList encUnary) :=
    filterWithInput
      (mapWithInput (unary_range' hd1) (unary_add' (unary_add' (snd _ _) (snd _ _)) (const 1)))
      (poly_unary_lt' (unary_add' (snd _ _) (const 1))
        (poly_of_fun_eq (hd1.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]))
  have hposE1 : ComputableInPolyTime
      (fun x : Ty1 =>
        let Hdel := deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2
        let V := List.range (x.1.1.1 + x.1.1.2)
        let d := bfsDist Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let P := shortestPath Hdel V x.2.1 (x.1.1.1 + x.2.2)
        (((List.range d).map fun k => k + k).filter fun i => decide (i < d)).map
          fun i => (P.getD i 0, P.getD (i + 1) 0 - x.1.1.1))
      enc1 (encList (encPair encNat encNat)) := by
    refine mapWithInput heven1 ?_
    let enc2 := encPair enc1 encUnary
    have hP2 : ComputableInPolyTime (fun y : Ty1 × ℕ =>
        shortestPath (deleteBipEdge y.1.1.1.1 (supportGraphOfAlloc y.1.1.1.1 y.1.1.1.2 y.1.1.2)
          y.1.2.1 y.1.2.2) (List.range (y.1.1.1.1 + y.1.1.1.2)) y.1.2.1 (y.1.1.1.1 + y.1.2.2))
        enc2 (encList encNat) :=
      poly_of_fun_eq (hP1.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    have hnA2_bin : ComputableInPolyTime (fun y : Ty1 × ℕ => y.1.1.1.1) enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (hnA1.comp (fst _ _)))
        fun _ => by simp only [Function.comp_apply]
    exact (listGetDWithInput hP2 (snd _ _) 0).prod
      (binary_sub' (listGetDWithInput hP2 (unary_add' (snd _ _) (const 1)) 0) hnA2_bin)
  have hnegE_tail : ComputableInPolyTime
      (fun x : Ty1 =>
        let Hdel := deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2
        let V := List.range (x.1.1.1 + x.1.1.2)
        let d := bfsDist Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let P := shortestPath Hdel V x.2.1 (x.1.1.1 + x.2.2)
        (((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)).map
          fun i => (P.getD (i + 1) 0, P.getD i 0 - x.1.1.1))
      enc1 (encList (encPair encNat encNat)) := by
    refine mapWithInput hodd1 ?_
    let enc2 := encPair enc1 encUnary
    have hP2 : ComputableInPolyTime (fun y : Ty1 × ℕ =>
        shortestPath (deleteBipEdge y.1.1.1.1 (supportGraphOfAlloc y.1.1.1.1 y.1.1.1.2 y.1.1.2)
          y.1.2.1 y.1.2.2) (List.range (y.1.1.1.1 + y.1.1.1.2)) y.1.2.1 (y.1.1.1.1 + y.1.2.2))
        enc2 (encList encNat) :=
      poly_of_fun_eq (hP1.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    have hnA2_bin : ComputableInPolyTime (fun y : Ty1 × ℕ => y.1.1.1.1) enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (hnA1.comp (fst _ _)))
        fun _ => by simp only [Function.comp_apply]
    exact (listGetDWithInput hP2 (unary_add' (snd _ _) (const 1)) 0).prod
      (binary_sub' (listGetDWithInput hP2 (snd _ _) 0) hnA2_bin)
  have hb0_bin : ComputableInPolyTime (fun x : Ty1 => x.2.2) enc1 encNat :=
    poly_of_fun_eq (unary_to_binary.comp hb0) fun _ => by simp only [Function.comp_apply]
  have hnegE1 : ComputableInPolyTime
      (fun x : Ty1 =>
        let Hdel := deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2
        let V := List.range (x.1.1.1 + x.1.1.2)
        let d := bfsDist Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let P := shortestPath Hdel V x.2.1 (x.1.1.1 + x.2.2)
        (x.2.1, x.2.2) ::
          (((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)).map
            fun i => (P.getD (i + 1) 0, P.getD i 0 - x.1.1.1))
      enc1 (encList (encPair encNat encNat)) :=
    poly_of_fun_eq
      ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
        ((ha0_bin.prod hb0_bin).prod hnegE_tail))
      fun _ => by simp only [Function.comp_apply]
  -- Compute minimum `c` via `foldlWith` (capping indices to unary with `binary_min_unary'`).
  have hinit_c : ComputableInPolyTime (fun x : Ty1 => (x.1.2.getD x.2.1 []).getD x.2.2 0)
      enc1 encNat :=
    listGetDWithInput (listGetDWithInput hf1 ha0 []) hb0 0
  have hbound_c : PolyBounded (fun x : Ty1 => (enc1 x).length)
      (fun x => (encNat ((x.1.2.getD x.2.1 []).getD x.2.2 0)).length) :=
    (poly_of_fun_eq ((ComputableInPolyTime.encoding_length encNat).comp hinit_c)
      fun _ => by simp only [Function.comp_apply]).polyBounded
  have hstep_c : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ × ℕ =>
        let w := (q.1.1.1.getD q.2.1 []).getD q.2.2 0
        if decide (w ≤ q.1.2) then w else q.1.2)
      (encPair (encPair (encPair encMat encUnary) encNat) (encPair encNat encNat)) encNat := by
    let encQ := encPair (encPair (encPair encMat encUnary) encNat) (encPair encNat encNat)
    let TyQ := ((List (List ℕ) × ℕ) × ℕ) × ℕ × ℕ
    have hfQ : ComputableInPolyTime (fun q : TyQ => q.1.1.1) encQ encMat :=
      poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hcapQ : ComputableInPolyTime (fun q : TyQ => q.1.1.2) encQ encUnary :=
      poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have haccQ : ComputableInPolyTime (fun q : TyQ => q.1.2) encQ encNat :=
      poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    have he1Q : ComputableInPolyTime (fun q : TyQ => q.2.1) encQ encNat :=
      poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
    have he2Q : ComputableInPolyTime (fun q : TyQ => q.2.2) encQ encNat :=
      poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
    -- Cap binary coordinates by `f.length + 1` (or row length + 1) to read `getD` in unary!
    have hflQ : ComputableInPolyTime (fun q : TyQ => q.1.1.1.length) encQ encUnary :=
      poly_of_fun_eq ((ComputableInPolyTime.length_list (encList encNat)).comp hfQ)
        fun _ => by simp only [Function.comp_apply]
    have haQ_u : ComputableInPolyTime (fun q : TyQ => min q.1.1.1.length q.2.1) encQ encUnary :=
      binary_min_unary' hflQ he1Q
    have hrowQ : ComputableInPolyTime (fun q : TyQ => q.1.1.1.getD q.2.1 [])
        encQ (encList encNat) :=
      poly_of_fun_eq (listGetDWithInput hfQ haQ_u []) fun q => by
        by_cases h : q.2.1 < q.1.1.1.length
        · simp [Nat.min_eq_right h.le]
        · rw [Nat.min_eq_left (by omega), List.getD_eq_default _ _ le_rfl,
            List.getD_eq_default _ _ (by omega)]
    have hrlQ : ComputableInPolyTime (fun q : TyQ => (q.1.1.1.getD q.2.1 []).length)
        encQ encUnary :=
      poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hrowQ)
        fun _ => by simp only [Function.comp_apply]
    have hbQ_u : ComputableInPolyTime
        (fun q : TyQ => min (q.1.1.1.getD q.2.1 []).length q.2.2) encQ encUnary :=
      binary_min_unary' hrlQ he2Q
    have hwQ : ComputableInPolyTime (fun q : TyQ => (q.1.1.1.getD q.2.1 []).getD q.2.2 0)
        encQ encNat :=
      poly_of_fun_eq (listGetDWithInput hrowQ hbQ_u 0) fun q => by
        by_cases h : q.2.2 < (q.1.1.1.getD q.2.1 []).length
        · rw [Nat.min_eq_right h.le]
        · rw [Nat.min_eq_left (by omega), List.getD_eq_default _ _ le_rfl,
            List.getD_eq_default _ _ (by omega)]
    exact (binary_le' hwQ haccQ).ite hwQ haccQ
  have hfold_le : ∀ (f : List (List ℕ)) (L : List (ℕ × ℕ)) (init : ℕ),
      L.foldl (fun acc e => let w := (f.getD e.1 []).getD e.2 0;
        if decide (w ≤ acc) then w else acc) init ≤ init := by
    intro f L
    induction L with
    | nil => intro init; exact le_rfl
    | cons e tl ih =>
      intro init
      refine (ih _).trans ?_
      dsimp only
      split_ifs with h
      · exact of_decide_eq_true h
      · exact le_rfl
  have hc1 : ComputableInPolyTime
      (fun x : Ty1 =>
        let Hdel := deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2
        let V := List.range (x.1.1.1 + x.1.1.2)
        let d := bfsDist Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let P := shortestPath Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let negE := (x.2.1, x.2.2) ::
          (((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)).map
            fun i => (P.getD (i + 1) 0, P.getD i 0 - x.1.1.1)
        negE.foldl (fun acc e =>
          let w := (x.1.2.getD e.1 []).getD e.2 0
          if decide (w ≤ acc) then w else acc) ((x.1.2.getD x.2.1 []).getD x.2.2 0))
      enc1 encNat :=
    foldlWith (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat))
      (step := fun (par : List (List ℕ) × ℕ) (acc : ℕ) (e : ℕ × ℕ) =>
        let w := (par.1.getD e.1 []).getD e.2 0
        if decide (w ≤ acc) then w else acc)
      (hf1.prod hnA1) hnegE1 hinit_c hstep_c hbound_c fun x i _ => by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size (hfold_le x.1.2 _ _)
  -- Build the updated matrix `f'`.
  refine mapWithInput (unary_range' hnA1) ?_
  let enc2 := encPair enc1 encUnary
  refine mapWithInput (unary_range' (poly_of_fun_eq (hnB1.comp (fst _ _)) fun _ => rfl)) ?_
  let enc3 := encPair enc2 encUnary
  let Ty3 := (Ty1 × ℕ) × ℕ
  have hx3 : ComputableInPolyTime (fun z : Ty3 => z.1.1) enc3 enc1 :=
    poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have ha3 : ComputableInPolyTime (fun z : Ty3 => z.1.2) enc3 encUnary :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have ha3_bin : ComputableInPolyTime (fun z : Ty3 => z.1.2) enc3 encNat :=
    poly_of_fun_eq (unary_to_binary.comp ha3) fun _ => by simp only [Function.comp_apply]
  have hb3_bin : ComputableInPolyTime (fun z : Ty3 => z.2) enc3 encNat :=
    poly_of_fun_eq (unary_to_binary.comp (snd _ _)) fun _ => by simp only [Function.comp_apply]
  have hf3 : ComputableInPolyTime (fun z : Ty3 => z.1.1.1.2) enc3 encMat :=
    poly_of_fun_eq (hf1.comp hx3) fun _ => rfl
  have hval3 : ComputableInPolyTime (fun z : Ty3 => (z.1.1.1.2.getD z.1.2 []).getD z.2 0)
      enc3 encNat :=
    listGetDWithInput (listGetDWithInput hf3 ha3 []) (snd _ _) 0
  have hc3 : ComputableInPolyTime
      (fun z : Ty3 =>
        let x := z.1.1
        let Hdel := deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2
        let V := List.range (x.1.1.1 + x.1.1.2)
        let d := bfsDist Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let P := shortestPath Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let negE := (x.2.1, x.2.2) ::
          (((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)).map
            fun i => (P.getD (i + 1) 0, P.getD i 0 - x.1.1.1)
        negE.foldl (fun acc e =>
          let w := (x.1.2.getD e.1 []).getD e.2 0
          if decide (w ≤ acc) then w else acc) ((x.1.2.getD x.2.1 []).getD x.2.2 0))
      enc3 encNat :=
    poly_of_fun_eq (hc1.comp hx3) fun _ => by simp only [Function.comp_apply]
  have hneg3 : ComputableInPolyTime
      (fun z : Ty3 =>
        let x := z.1.1
        let Hdel := deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2
        let V := List.range (x.1.1.1 + x.1.1.2)
        let d := bfsDist Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let P := shortestPath Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let negE := (x.2.1, x.2.2) ::
          (((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)).map
            fun i => (P.getD (i + 1) 0, P.getD i 0 - x.1.1.1)
        negE.any fun e => decide (e.1 = z.1.2) && decide (e.2 = z.2))
      enc3 encBool :=
    anyWithInput (poly_of_fun_eq (hnegE1.comp hx3) fun _ => by simp only [Function.comp_apply])
      (bool_and'
        (decide_eq' (poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl)
          (poly_of_fun_eq (ha3_bin.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]))
        (decide_eq' (poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl)
          (poly_of_fun_eq (hb3_bin.comp (fst _ _)) fun _ => by simp only [Function.comp_apply])))
  have hpos3 : ComputableInPolyTime
      (fun z : Ty3 =>
        let x := z.1.1
        let Hdel := deleteBipEdge x.1.1.1 (supportGraphOfAlloc x.1.1.1 x.1.1.2 x.1.2) x.2.1 x.2.2
        let V := List.range (x.1.1.1 + x.1.1.2)
        let d := bfsDist Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let P := shortestPath Hdel V x.2.1 (x.1.1.1 + x.2.2)
        let posE := (((List.range d).map fun k => k + k).filter fun i => decide (i < d)).map
          fun i => (P.getD i 0, P.getD (i + 1) 0 - x.1.1.1)
        posE.any fun e => decide (e.1 = z.1.2) && decide (e.2 = z.2))
      enc3 encBool :=
    anyWithInput (poly_of_fun_eq (hposE1.comp hx3) fun _ => by simp only [Function.comp_apply])
      (bool_and'
        (decide_eq' (poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl)
          (poly_of_fun_eq (ha3_bin.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]))
        (decide_eq' (poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl)
          (poly_of_fun_eq (hb3_bin.comp (fst _ _)) fun _ => by simp only [Function.comp_apply])))
  exact hneg3.ite (binary_sub' hval3 hc3) (hpos3.ite (binary_add' hval3 hc3) hval3)

/-- **Polynomial-time certificate for Lemma 1**: `acyclicAlloc` is computable
in polynomial time with unary dimensions `(nA, nB)` and binary integer edge weights `f`. -/
theorem computableInPolyTime_acyclicAlloc :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => acyclicAlloc p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encNat)))
      (encList (encList encNat)) := by
  have hnA := poly_allocIn_nA
  have hnB := poly_allocIn_nB
  have hsum : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => ((normAlloc p.1.1 p.1.2 p.2).map List.sum).sum)
      encAllocIn encNat :=
    poly_of_fun_eq
      (binary_sum.comp (mapWithInput (f := fun (_ : (ℕ × ℕ) × List (List ℕ)) (r : List ℕ) => r.sum)
        poly_normAlloc
        (poly_of_fun_eq (binary_sum.comp (snd encAllocIn (encList encNat)))
          fun _ => by simp only [Function.comp_apply])))
      fun _ => by simp only [Function.comp_apply]
  have hbits : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => (((normAlloc p.1.1 p.1.2 p.2).map List.sum).sum).size)
      encAllocIn encUnary :=
    poly_of_fun_eq (binary_size.comp hsum) fun _ => by simp only [Function.comp_apply]
  have hbound_fn : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        p.1.1 * (2 * (p.1.2 * (2 * (((normAlloc p.1.1 p.1.2 p.2).map List.sum).sum).size + 1)) + 1))
      encAllocIn encUnary :=
    unary_mul' hnA (unary_add' (unary_mul' (const 2)
      (unary_mul' hnB (unary_add' (unary_mul' (const 2) hbits) (const 1)))) (const 1))
  -- Every iterate preserves shape `nA × nB` and row sums, so every entry is `≤ totalSum`.
  have hinv : ∀ (p : (ℕ × ℕ) × List (List ℕ)) (i : ℕ),
      let fi := (acyclicAllocStep p.1.1 p.1.2)^[i] (normAlloc p.1.1 p.1.2 p.2)
      fi.length = p.1.1 ∧ (∀ row ∈ fi, row.length = p.1.2) ∧
      (∀ a : Fin p.1.1, ∑ b : Fin p.1.2, allocFn p.1.1 p.1.2 fi a b =
        ∑ b : Fin p.1.2, allocFn p.1.1 p.1.2 p.2 a b) := by
    intro p i
    induction i with
    | zero =>
      refine ⟨normAlloc_length p.1.1 p.1.2 p.2, fun row hrow => normAlloc_row_length hrow,
        fun a => ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Function.iterate_zero, id_eq]
      have hrow : (normAlloc p.1.1 p.1.2 p.2).getD a.1 [] =
          (List.range p.1.2).map fun b' => (p.2.getD a.1 []).getD b' 0 := by
        rw [normAlloc_eq, List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map,
          List.getElem_range]
      rw [allocFn_apply, allocFn_apply, hrow, List.getD_eq_getElem _ _ (by simp [b.isLt]),
        List.getElem_map, List.getElem_range]
    | succ i ih =>
      obtain ⟨hlen, hrows, hrow⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hlen', hrows', -, hrow', -, -⟩ := acyclicAllocStep_spec hlen hrows
      exact ⟨hlen', hrows', fun a => (hrow' a).trans (hrow a)⟩
  have hiter := iterateWith (step := fun (par : ℕ × ℕ) (f : List (List ℕ)) =>
      acyclicAllocStep par.1 par.2 f)
    (fst _ _) (unary_mul' hnA hnB) poly_normAlloc poly_acyclicAllocStep hbound_fn.polyBounded
    fun p i _ => by
      obtain ⟨hlen, hrows, hrow⟩ := hinv p i
      set fi := (acyclicAllocStep p.1.1 p.1.2)^[i] (normAlloc p.1.1 p.1.2 p.2)
      set S := ((normAlloc p.1.1 p.1.2 p.2).map List.sum).sum
      have hentry_le : ∀ row ∈ fi, ∀ x ∈ row, x ≤ S := by
        intro row hrm x hxm
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hrm
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hxm
        have ha' : a < p.1.1 := hlen ▸ ha
        have hb' : b < p.1.2 := (hrows _ hrm) ▸ hb
        have h1 : fi[a][b] ≤ ∑ b' : Fin p.1.2, allocFn p.1.1 p.1.2 fi ⟨a, ha'⟩ b' := by
          have hle := Finset.single_le_sum
            (f := fun b' : Fin p.1.2 => allocFn p.1.1 p.1.2 fi ⟨a, ha'⟩ b')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨b, hb'⟩)
          have heval : allocFn p.1.1 p.1.2 fi ⟨a, ha'⟩ ⟨b, hb'⟩ = fi[a][b] := by
            rw [allocFn_apply, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
          exact heval ▸ hle
        have h2 := (normAlloc_getElem_sum p.1.1 p.1.2 p.2 ⟨a, ha'⟩).symm
        have h3 : ((normAlloc p.1.1 p.1.2 p.2)[a]'(by rw [normAlloc_length]; exact ha')).sum ≤ S :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
        rw [hrow ⟨a, ha'⟩, h2] at h1
        exact h1.trans h3
      have hrow_len_bound : ∀ row ∈ fi, (encList encNat row).length ≤ p.1.2 * (2 * S.size + 1) := by
        intro row hrm
        have h1 := length_encList_le encNat row (b := S.size) fun x hxm => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size (hentry_le row hrm x hxm)
        rwa [hrows row hrm] at h1
      have htot := length_encList_le (encList encNat) fi
        (b := p.1.2 * (2 * S.size + 1)) hrow_len_bound
      rwa [hlen] at htot
  exact poly_of_fun_eq hiter fun p => by rw [acyclicAlloc_eq]

/-- **Polynomial-time certificate for Lemma 2**: `unsplittingAlloc` runs in
polynomial time with unary `(nA, nB, r)` and binary integer capacities `w_b` and weights `f`. -/
theorem computableInPolyTime_unsplittingAlloc :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × (List (List ℕ) × ℕ) =>
        unsplittingAlloc p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encNat))
        (encPair (encList (encList encNat)) encUnary))
      (encList (encList encNat)) := by
  let InTy := ((ℕ × ℕ) × List ℕ) × (List (List ℕ) × ℕ)
  let encIn := encPair (encPair (encPair encUnary encUnary) (encList encNat))
    (encPair encMat encUnary)
  have hnA : ComputableInPolyTime (fun p : InTy => p.1.1.1) encIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hnB : ComputableInPolyTime (fun p : InTy => p.1.1.2) encIn encUnary :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hwb : ComputableInPolyTime (fun p : InTy => p.1.2) encIn (encList encNat) :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hf : ComputableInPolyTime (fun p : InTy => p.2.1) encIn encMat :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hr : ComputableInPolyTime (fun p : InTy => p.2.2) encIn encUnary :=
    poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hf' : ComputableInPolyTime (fun p : InTy => acyclicAlloc p.1.1.1 p.1.1.2 p.2.1)
      encIn encMat :=
    poly_of_fun_eq (computableInPolyTime_acyclicAlloc.comp ((hnA.prod hnB).prod hf))
      fun _ => by simp only [Function.comp_apply]
  have hH : ComputableInPolyTime
      (fun p : InTy => supportGraphOfAlloc p.1.1.1 p.1.1.2 (acyclicAlloc p.1.1.1 p.1.1.2 p.2.1))
      encIn encGraph :=
    poly_of_fun_eq (poly_supportGraphOfAlloc.comp ((hnA.prod hnB).prod hf'))
      fun _ => by simp only [Function.comp_apply]
  have hV : ComputableInPolyTime (fun p : InTy => List.range (p.1.1.1 + p.1.1.2))
      encIn (encList encNat) := poly_range_bin (unary_add' hnA hnB)
  refine poly_of_fun_eq (mapWithInput (unary_range' hnA) ?_) fun p => by rw [unsplittingAlloc_eq]
  let enc1 := encPair encIn encUnary
  refine mapWithInput (unary_range' (poly_of_fun_eq (hnB.comp (fst _ _)) fun _ => rfl)) ?_
  let enc2 := encPair enc1 encUnary
  let Ty2 := (InTy × ℕ) × ℕ
  have hp2 : ComputableInPolyTime (fun z : Ty2 => z.1.1) enc2 encIn :=
    poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have hnA2 : ComputableInPolyTime (fun z : Ty2 => z.1.1.1.1.1) enc2 encUnary :=
    poly_of_fun_eq (hnA.comp hp2) fun _ => rfl
  have hnA2_bin : ComputableInPolyTime (fun z : Ty2 => z.1.1.1.1.1) enc2 encNat :=
    poly_of_fun_eq (unary_to_binary.comp hnA2) fun _ => by simp only [Function.comp_apply]
  have ha2 : ComputableInPolyTime (fun z : Ty2 => z.1.2) enc2 encUnary :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have ha2_bin : ComputableInPolyTime (fun z : Ty2 => z.1.2) enc2 encNat :=
    poly_of_fun_eq (unary_to_binary.comp ha2) fun _ => by simp only [Function.comp_apply]
  have hnb2_bin : ComputableInPolyTime (fun z : Ty2 => z.1.1.1.1.1 + z.2) enc2 encNat :=
    poly_of_fun_eq (unary_to_binary.comp (unary_add' hnA2 (snd _ _)))
      fun _ => by simp only [Function.comp_apply]
  have hr2_bin : ComputableInPolyTime (fun z : Ty2 => z.1.1.2.2) enc2 encNat :=
    poly_of_fun_eq (unary_to_binary.comp (hr.comp hp2)) fun _ => by simp only [Function.comp_apply]
  have hf'2 : ComputableInPolyTime
      (fun z : Ty2 => acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1) enc2 encMat :=
    poly_of_fun_eq (hf'.comp hp2) fun _ => by simp only [Function.comp_apply]
  have hH2 : ComputableInPolyTime
      (fun z : Ty2 =>
        supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2
          (acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1))
      enc2 encGraph :=
    poly_of_fun_eq (hH.comp hp2) fun _ => by simp only [Function.comp_apply]
  have hV2 : ComputableInPolyTime (fun z : Ty2 => List.range (z.1.1.1.1.1 + z.1.1.1.1.2))
      enc2 (encList encNat) :=
    poly_of_fun_eq (hV.comp hp2) fun _ => by simp only [Function.comp_apply]
  have hcomp2 : ComputableInPolyTime
      (fun z : Ty2 =>
        reachIn (supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2
          (acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1))
          (List.range (z.1.1.1.1.1 + z.1.1.1.1.2)) (z.1.1.1.1.1 + z.2))
      enc2 (encList encNat) :=
    poly_of_fun_eq (computableInPolyTime_reachIn.comp ((hH2.prod hV2).prod hnb2_bin))
      fun _ => by simp only [Function.comp_apply]
  have hhasR : ComputableInPolyTime
      (fun z : Ty2 =>
        (reachIn (supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2
          (acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1))
          (List.range (z.1.1.1.1.1 + z.1.1.1.1.2)) (z.1.1.1.1.1 + z.2)).any
          fun u => decide (u = z.1.1.2.2))
      enc2 encBool :=
    anyWithInput hcomp2
      (decide_eq' (snd _ _)
        (poly_of_fun_eq (hr2_bin.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]))
  have hfindA : ComputableInPolyTime
      (fun z : Ty2 =>
        ((reachIn (supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2
          (acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1))
          (List.range (z.1.1.1.1.1 + z.1.1.1.1.2)) (z.1.1.1.1.1 + z.2)).find?
          fun u => decide (u < z.1.1.1.1.1)).getD (z.1.1.1.1.1 + z.2))
      enc2 encNat :=
    optionGetDWithInput
      (findWithInput hcomp2
        (binary_lt' (snd _ _)
          (poly_of_fun_eq (hnA2_bin.comp (fst _ _)) fun _ => by simp only [Function.comp_apply])))
      hnb2_bin
  have hroot2 : ComputableInPolyTime
      (fun z : Ty2 =>
        let comp := reachIn (supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2
          (acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1))
          (List.range (z.1.1.1.1.1 + z.1.1.1.1.2)) (z.1.1.1.1.1 + z.2)
        if comp.any fun u => decide (u = z.1.1.2.2) then z.1.1.2.2
        else (comp.find? fun u => decide (u < z.1.1.1.1.1)).getD (z.1.1.1.1.1 + z.2))
      enc2 encNat :=
    hhasR.ite hr2_bin hfindA
  have hHdel2 : ComputableInPolyTime
      (fun z : Ty2 =>
        deleteBipEdge z.1.1.1.1.1
          (supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2
            (acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1)) z.1.2 z.2)
      enc2 encGraph :=
    poly_of_fun_eq (poly_deleteBipEdge.comp ((hnA2.prod hH2).prod (ha2.prod (snd _ _))))
      fun _ => by simp only [Function.comp_apply]
  have hreach_del : ComputableInPolyTime
      (fun z : Ty2 =>
        let f' := acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1
        let H := supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2 f'
        let V := List.range (z.1.1.1.1.1 + z.1.1.1.1.2)
        let comp := reachIn H V (z.1.1.1.1.1 + z.2)
        let root := if comp.any fun u => decide (u = z.1.1.2.2) then z.1.1.2.2
          else (comp.find? fun u => decide (u < z.1.1.1.1.1)).getD (z.1.1.1.1.1 + z.2)
        reachIn (deleteBipEdge z.1.1.1.1.1 H z.1.2 z.2) V root)
      enc2 (encList encNat) :=
    poly_of_fun_eq (computableInPolyTime_reachIn.comp ((hHdel2.prod hV2).prod hroot2))
      fun _ => by simp only [Function.comp_apply]
  have hpos2 : ComputableInPolyTime
      (fun z : Ty2 =>
        decide (0 < ((acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1).getD z.1.2 []).getD z.2 0))
      enc2 encBool :=
    poly_of_fun_eq (binary_pos.comp (listGetDWithInput (listGetDWithInput hf'2 ha2 []) (snd _ _) 0))
      fun _ => by simp only [Function.comp_apply]
  have hpar2 : ComputableInPolyTime
      (fun z : Ty2 =>
        let f' := acyclicAlloc z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2.1
        let H := supportGraphOfAlloc z.1.1.1.1.1 z.1.1.1.1.2 f'
        let V := List.range (z.1.1.1.1.1 + z.1.1.1.1.2)
        let comp := reachIn H V (z.1.1.1.1.1 + z.2)
        let root := if comp.any fun u => decide (u = z.1.1.2.2) then z.1.1.2.2
          else (comp.find? fun u => decide (u < z.1.1.1.1.1)).getD (z.1.1.1.1.1 + z.2)
        (reachIn (deleteBipEdge z.1.1.1.1.1 H z.1.2 z.2) V root).any fun u => decide (u = z.1.2))
      enc2 encBool :=
    anyWithInput hreach_del
      (decide_eq' (snd _ _)
        (poly_of_fun_eq (ha2_bin.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]))
  have hwb2 : ComputableInPolyTime (fun z : Ty2 => z.1.1.1.2.getD z.2 0) enc2 encNat :=
    listGetDWithInput (poly_of_fun_eq (hwb.comp hp2) fun _ => rfl) (snd _ _) 0
  exact (bool_and' hpos2 hpar2).ite hwb2 (const 0)

/-- **Polynomial-time certificate for Lemma 7 (`\label{qstrict}`, repaired)**:
`roundWeightedQExpansion` is computable in polynomial time. -/
theorem computableInPolyTime_roundWeightedQExpansion :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × (List (List ℕ) × ℕ) =>
        roundWeightedQExpansion p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encNat))
        (encPair (encList (encList encNat)) encUnary))
      (encList (encList encNat)) :=
  computableInPolyTime_unsplittingAlloc

end MaxMinPolyTimeProofs

end Papers.arxiv_1610_04711
