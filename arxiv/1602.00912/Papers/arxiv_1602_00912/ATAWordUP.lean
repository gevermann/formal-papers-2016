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

public import Papers.arxiv_1602_00912.UPComplexity
public import Papers.arxiv_1602_00912.SmallProgressMeasuresBounds

import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# `UP ∩ co-UP` Membership of the Alternating Tree Automaton Word Problem

Formalizes concrete finite alternating tree automata (`FinATAInst`) and finite pointed Kripke
structures (`FinKripkeInst`) with injective binary/unary bit-string encodings, together with a
polynomial-time many-one reduction `ataWordToParityGame` to finite parity-game solving
(`UPComplexity.finParityGameWin`), proving Section 7 Theorem (`main.tex:712-720`, item 2) of
`arXiv:1602.00912`:

- `ataWordProblem_mem_UP_inter_coUP`: the word (acceptance) problem for finite alternating tree
  automata lies in `UP ∩ co-UP`.

## Main definitions

- `FinATAInst`, `encFinATAInst`, `FinATAInst.toATA`.
- `FinKripkeInst`, `encFinKripkeInst`, `FinKripkeInst.toFinTS`.
- `FinATAWordInst`, `encFinATAWordInst`, `ataWordProblem`, `ataWordToParityGame`.

## Main results

- `ataWordToParityGame_iff`: soundness and completeness of the acceptance-game reduction.
- `ataWordProblem_polyTimeReducible`: polynomial-time reduction to `finParityGameWin`.
- `ataWordProblem_mem_UP_inter_coUP`: Section 7 Theorem (`main.tex:712-720`, item 2).
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Cslib.Complexity Turing.MultiTapeTM

private theorem ata_list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

/-- A concrete finite alternating tree automaton on `Fin states.length` over atomic
propositions `ℕ`. Each state entry `(prio, tag, propId, q1, q2)` specifies priority `prio` and
transition condition:
- `0`: `.false`, `1`: `.true`, `2`: `.prop propId`, `3`: `.negProp propId`,
- `4`: `.state q1`, `5`: `.box q1`, `6`: `.diamond q1`,
- `7`: `.and q1 q2`, `8`: `.or q1 q2`. -/
@[ext]
structure FinATAInst where
  /-- State table `(prio, tag, propId, q1, q2)`. -/
  states : List (ℕ × ℕ × ℕ × ℕ × ℕ)
  /-- Initial state index. -/
  init : ℕ
  /-- Initial state lies in range. -/
  hinit : init < states.length
  /-- Transition tag lies in `{0, ..., 8}`. -/
  htag : ∀ st ∈ states, st.2.1 < 9
  /-- First target state lies in range for state/modal/binary tags `4..8`. -/
  hq1 : ∀ st ∈ states, 4 ≤ st.2.1 → st.2.2.2.1 < states.length
  /-- Second target state lies in range for binary tags `7..8`. -/
  hq2 : ∀ st ∈ states, 7 ≤ st.2.1 → st.2.2.2.2 < states.length

/-- Raw encoding of `(states, init)` for `FinATAInst`. -/
@[expose] def encATAData : List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↪ List Bool :=
  encPair
    (encList (encPair encNat (encPair encUnary (encPair encNat (encPair encUnary encUnary)))))
    encUnary

/-- Injective bit-string encoding of `FinATAInst`. -/
@[expose] def encFinATAInst : FinATAInst ↪ List Bool where
  toFun A := encATAData (A.states, A.init)
  inj' A₁ A₂ h := by
    have hpair := encATAData.injective h
    exact FinATAInst.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

/-- Underlying `AlternatingTreeAutomaton ℕ (Fin A.states.length)` of a `FinATAInst`. -/
@[expose, simps] def FinATAInst.toATA (A : FinATAInst) :
    AlternatingTreeAutomaton ℕ (Fin A.states.length) where
  init := ⟨A.init, A.hinit⟩
  priority q := (A.states[q.1]'q.2).1
  trans q :=
    let st := A.states[q.1]'q.2
    let tag := st.2.1
    let p := st.2.2.1
    let q1 := st.2.2.2.1
    let q2 := st.2.2.2.2
    if h0 : tag = 0 then .false
    else if h1 : tag = 1 then .true
    else if h2 : tag = 2 then .prop p
    else if h3 : tag = 3 then .negProp p
    else if h4 : tag = 4 then .state ⟨q1, A.hq1 st (List.getElem_mem q.2) (by omega)⟩
    else if h5 : tag = 5 then .box ⟨q1, A.hq1 st (List.getElem_mem q.2) (by omega)⟩
    else if h6 : tag = 6 then .diamond ⟨q1, A.hq1 st (List.getElem_mem q.2) (by omega)⟩
    else if h7 : tag = 7 then
      .and ⟨q1, A.hq1 st (List.getElem_mem q.2) (by omega)⟩
        ⟨q2, A.hq2 st (List.getElem_mem q.2) (by omega)⟩
    else
      .or ⟨q1, A.hq1 st (List.getElem_mem q.2) (by omega)⟩
        ⟨q2, A.hq2 st (List.getElem_mem q.2) (by omega)⟩

/-- A concrete finite pointed Kripke structure on `Fin worlds.length` over atomic propositions `ℕ`.
Each world entry `(adj, labels)` lists successor world indices `< worlds.length` and true atomic
propositions. -/
@[ext]
structure FinKripkeInst where
  /-- Per-world `(succList, trueProps)` table. -/
  worlds : List (List ℕ × List ℕ)
  /-- Initial world index. -/
  init : ℕ
  /-- Initial world lies in range. -/
  hinit : init < worlds.length
  /-- Every accessibility edge target lies in range. -/
  hedge : ∀ w ∈ worlds, ∀ s' ∈ w.1, s' < worlds.length

/-- Raw encoding of `(worlds, init)` for `FinKripkeInst`. -/
@[expose] def encKripkeData : List (List ℕ × List ℕ) × ℕ ↪ List Bool :=
  encPair (encList (encPair (encList encUnary) (encList encNat))) encUnary

/-- Injective bit-string encoding of `FinKripkeInst`. -/
@[expose] def encFinKripkeInst : FinKripkeInst ↪ List Bool where
  toFun K := encKripkeData (K.worlds, K.init)
  inj' K₁ K₂ h := by
    have hpair := encKripkeData.injective h
    exact FinKripkeInst.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

/-- Underlying `FinTransitionSystem ℕ K.worlds.length` of a `FinKripkeInst`. -/
@[expose] def FinKripkeInst.toFinTS (K : FinKripkeInst) :
    FinTransitionSystem ℕ K.worlds.length where
  adj s := (K.worlds[s.1]'s.2).1.pmap (fun s' hs' => ⟨s', hs'⟩)
    (fun s' hs' => K.hedge _ (List.getElem_mem s.2) s' hs')
  label s p := (K.worlds[s.1]'s.2).2.any fun q => decide (q = p)

/-- Concrete instance of the finite ATA word (acceptance) problem. -/
abbrev FinATAWordInst := FinATAInst × FinKripkeInst

/-- Injective bit-string encoding of `FinATAWordInst`. -/
@[expose] def encFinATAWordInst : FinATAWordInst ↪ List Bool :=
  encPair encFinATAInst encFinKripkeInst

/-- Word (acceptance) problem for finite alternating tree automata (`main.tex:712-720`). -/
@[expose] def ataWordProblem : Set FinATAWordInst :=
  { p | p.1.toATA.Accepts p.2.toFinTS.toTransitionSystem ⟨p.2.init, p.2.hinit⟩ }

/-- Raw vertex-list construction for the acceptance parity game `G(A, K)` with vertex `(q, s)`
at index `q * K.worlds.length + s`. -/
@[expose] def ataWordGameVerts (p : FinATAWordInst) : List (Bool × ℕ × List ℕ) :=
  let A := p.1
  let K := p.2
  let k := K.worlds.length
  (List.range A.states.length).flatMap fun q =>
    let st := A.states.getD q (0, 0, 0, 0, 0)
    let prio := st.1
    let tag := st.2.1
    let propId := st.2.2.1
    let q1 := st.2.2.2.1
    let q2 := st.2.2.2.2
    (List.range k).map fun s =>
      let w := K.worlds.getD s ([], [])
      let hasP := w.2.any fun r => decide (r = propId)
      let ownerIsOne : Bool :=
        if tag == 0 then false
        else if tag == 1 then true
        else if tag == 2 then hasP
        else if tag == 3 then !hasP
        else if tag == 4 then false
        else if tag == 5 then true
        else if tag == 6 then false
        else if tag == 7 then true
        else false
      let adj : List ℕ :=
        if decide (tag ≤ 3) then []
        else if tag == 4 then [q1 * k + s]
        else if tag == 5 || tag == 6 then w.1.map fun s' => q1 * k + s'
        else [q1 * k + s, q2 * k + s]
      (ownerIsOne, prio, adj)

private theorem ataWordGameVerts_length (p : FinATAWordInst) :
    (ataWordGameVerts p).length = p.1.states.length * p.2.worlds.length := by
  simp only [ataWordGameVerts, List.length_flatMap, List.length_map, List.length_range]
  have hmap : ((List.range p.1.states.length).map fun _ => p.2.worlds.length) =
      List.replicate p.1.states.length p.2.worlds.length := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem ataWordGameVerts_getElem (p : FinATAWordInst)
    (q : Fin p.1.states.length) (s : Fin p.2.worlds.length)
    (hidx : q.1 * p.2.worlds.length + s.1 < (ataWordGameVerts p).length) :
    (ataWordGameVerts p)[q.1 * p.2.worlds.length + s.1]'hidx =
      (if (p.1.states[q.1]'q.2).2.1 == 0 then false
       else if (p.1.states[q.1]'q.2).2.1 == 1 then true
       else if (p.1.states[q.1]'q.2).2.1 == 2 then
         (p.2.worlds[s.1]'s.2).2.any fun r => decide (r = (p.1.states[q.1]'q.2).2.2.1)
       else if (p.1.states[q.1]'q.2).2.1 == 3 then
         !((p.2.worlds[s.1]'s.2).2.any fun r => decide (r = (p.1.states[q.1]'q.2).2.2.1))
       else if (p.1.states[q.1]'q.2).2.1 == 4 then false
       else if (p.1.states[q.1]'q.2).2.1 == 5 then true
       else if (p.1.states[q.1]'q.2).2.1 == 6 then false
       else if (p.1.states[q.1]'q.2).2.1 == 7 then true
       else false,
       (p.1.states[q.1]'q.2).1,
       if decide ((p.1.states[q.1]'q.2).2.1 ≤ 3) then []
       else if (p.1.states[q.1]'q.2).2.1 == 4 then
         [(p.1.states[q.1]'q.2).2.2.2.1 * p.2.worlds.length + s.1]
       else if (p.1.states[q.1]'q.2).2.1 == 5 || (p.1.states[q.1]'q.2).2.1 == 6 then
         (p.2.worlds[s.1]'s.2).1.map fun s' =>
           (p.1.states[q.1]'q.2).2.2.2.1 * p.2.worlds.length + s'
       else
         [(p.1.states[q.1]'q.2).2.2.2.1 * p.2.worlds.length + s.1,
          (p.1.states[q.1]'q.2).2.2.2.2 * p.2.worlds.length + s.1]) := by
  have hflat : ∀ (n k : ℕ) (f : ℕ → ℕ → Bool × ℕ × List ℕ) (a b : ℕ)
      (ha : a < n) (hb : b < k),
      have hlen : ((List.range n).flatMap fun i => (List.range k).map fun j => f i j).length =
          n * k := by
        simp only [List.length_flatMap, List.length_map, List.length_range]
        have hm : ((List.range n).map fun _ => k) = List.replicate n k := by
          apply List.ext_getElem (by simp); intro i _ _; simp
        rw [hm, List.sum_replicate, smul_eq_mul]
      have hlt : a * k + b < ((List.range n).flatMap fun i =>
          (List.range k).map fun j => f i j).length := by
        rw [hlen]
        have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt ha)
        nlinarith
      ((List.range n).flatMap fun i => (List.range k).map fun j => f i j)[a * k + b]'hlt =
        f a b := by
    intro n k f
    induction n with
    | zero => intro _ _ ha; omega
    | succ m ihm =>
      intro a b ha hb
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen_m : ((List.range m).flatMap fun i => (List.range k).map fun j => f i j).length =
          m * k := by
        simp only [List.length_flatMap, List.length_map, List.length_range]
        have hm : ((List.range m).map fun _ => k) = List.replicate m k := by
          apply List.ext_getElem (by simp); intro i _ _; simp
        rw [hm, List.sum_replicate, smul_eq_mul]
      by_cases ham : a < m
      · have hlt_m : a * k + b <
            ((List.range m).flatMap fun i => (List.range k).map fun j => f i j).length := by
          rw [hlen_m]
          have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt ham)
          nlinarith
        rw [List.getElem_append_left hlt_m]
        exact ihm a b ham hb
      · have hae : a = m := by omega
        subst hae
        rw [List.getElem_append_right (by rw [hlen_m]; omega)]
        simp [hlen_m]
  have hmain := hflat p.1.states.length p.2.worlds.length
    (fun q' s' =>
      let st := p.1.states.getD q' (0, 0, 0, 0, 0)
      let w := p.2.worlds.getD s' ([], [])
      let hasP := w.2.any fun r => decide (r = st.2.2.1)
      (if st.2.1 == 0 then false
       else if st.2.1 == 1 then true
       else if st.2.1 == 2 then hasP
       else if st.2.1 == 3 then !hasP
       else if st.2.1 == 4 then false
       else if st.2.1 == 5 then true
       else if st.2.1 == 6 then false
       else if st.2.1 == 7 then true
       else false,
       st.1,
       if decide (st.2.1 ≤ 3) then []
       else if st.2.1 == 4 then [st.2.2.2.1 * p.2.worlds.length + s']
       else if st.2.1 == 5 || st.2.1 == 6 then
         w.1.map fun s'' => st.2.2.2.1 * p.2.worlds.length + s''
       else [st.2.2.2.1 * p.2.worlds.length + s', st.2.2.2.2 * p.2.worlds.length + s']))
    q.1 s.1 q.2 s.2
  simpa only [ataWordGameVerts, ata_list_getD_eq_getElem _ _ q.2,
    ata_list_getD_eq_getElem _ _ s.2] using hmain

/-- Polynomial-time reduction from `FinATAWordInst` to `FinParityGameInst`. -/
@[expose] def ataWordToParityGame (p : FinATAWordInst) : FinParityGameInst where
  verts := ataWordGameVerts p
  start := p.1.init * p.2.worlds.length + p.2.init
  hstart := by
    rw [ataWordGameVerts_length]
    have := Nat.mul_le_mul_right p.2.worlds.length (Nat.succ_le_of_lt p.1.hinit)
    nlinarith [p.2.hinit]
  hedge := by
    intro v hv u hu
    rw [ataWordGameVerts_length]
    simp only [ataWordGameVerts, List.mem_flatMap, List.mem_map, List.mem_range] at hv
    obtain ⟨q, hq, s, hs, rfl⟩ := hv
    dsimp only at hu
    have hst_mem : p.1.states[q]'hq ∈ p.1.states := List.getElem_mem hq
    have hw_mem : p.2.worlds[s]'hs ∈ p.2.worlds := List.getElem_mem hs
    simp only [ata_list_getD_eq_getElem _ _ hq, ata_list_getD_eq_getElem _ _ hs] at hu
    split_ifs at hu with h1 h2 h3
    · simp at hu
    · simp only [List.mem_singleton] at hu
      simp only [decide_eq_true_eq] at h1
      have hq1 := p.1.hq1 _ hst_mem (by omega)
      have := Nat.mul_le_mul_right p.2.worlds.length (Nat.succ_le_of_lt hq1)
      nlinarith
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hu
      simp only [decide_eq_true_eq] at h1
      have hq1 := p.1.hq1 _ hst_mem (by omega)
      have hs'lt := p.2.hedge _ hw_mem s' hs'
      have := Nat.mul_le_mul_right p.2.worlds.length (Nat.succ_le_of_lt hq1)
      nlinarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [decide_eq_true_eq] at h1
      have hq1 := p.1.hq1 _ hst_mem (by omega)
      have hq2 := p.1.hq2 _ hst_mem (by
        have hlt := p.1.htag _ hst_mem
        simp only [beq_iff_eq] at h2
        simp only [Bool.or_eq_true, beq_iff_eq] at h3
        omega)
      rcases hu with rfl | rfl
      · have := Nat.mul_le_mul_right p.2.worlds.length (Nat.succ_le_of_lt hq1)
        nlinarith
      · have := Nat.mul_le_mul_right p.2.worlds.length (Nat.succ_le_of_lt hq2)
        nlinarith

private theorem cip_ataWordToParityGame :
    ComputableInPolyTime ataWordToParityGame encFinATAWordInst encFinParityGameInst := by
  have hA := ComputableInPolyTime.fst encFinATAInst encFinKripkeInst
  have hK := ComputableInPolyTime.snd encFinATAInst encFinKripkeInst
  have hAraw : ComputableInPolyTime (fun p : FinATAWordInst => (p.1.states, p.1.init))
      encFinATAWordInst encATAData :=
    (ComputableInPolyTime.of_eq (fun _ : FinATAInst => rfl)).comp' hA
  have hKraw : ComputableInPolyTime (fun p : FinATAWordInst => (p.2.worlds, p.2.init))
      encFinATAWordInst encKripkeData :=
    (ComputableInPolyTime.of_eq (fun _ : FinKripkeInst => rfl)).comp' hK
  have hstates := (ComputableInPolyTime.fst _ _).comp' hAraw
  have hAinit := (ComputableInPolyTime.snd _ _).comp' hAraw
  have hworlds := (ComputableInPolyTime.fst _ _).comp' hKraw
  have hKinit := (ComputableInPolyTime.snd _ _).comp' hKraw
  have hn := (ComputableInPolyTime.length_list _).comp' hstates
  have hk := (ComputableInPolyTime.length_list _).comp' hworlds
  have hstart := ComputableInPolyTime.unary_add.comp'
    ((ComputableInPolyTime.unary_mul.comp' (hAinit.prod hk)).prod hKinit)
  have hverts : ComputableInPolyTime ataWordGameVerts encFinATAWordInst
      (encList (encPair encBool (encPair encNat (encList encUnary)))) := by
    unfold ataWordGameVerts
    refine ComputableInPolyTime.flatMapWith
      (encP := encFinATAWordInst) (encA := encUnary)
      (f := fun pq : FinATAWordInst × ℕ =>
        let A := pq.1.1
        let K := pq.1.2
        let k := K.worlds.length
        let st := A.states.getD pq.2 (0, 0, 0, 0, 0)
        (List.range k).map fun s =>
          let w := K.worlds.getD s ([], [])
          let hasP := w.2.any fun r => decide (r = st.2.2.1)
          let ownerIsOne : Bool :=
            if st.2.1 == 0 then false
            else if st.2.1 == 1 then true
            else if st.2.1 == 2 then hasP
            else if st.2.1 == 3 then !hasP
            else if st.2.1 == 4 then false
            else if st.2.1 == 5 then true
            else if st.2.1 == 6 then false
            else if st.2.1 == 7 then true
            else false
          let adj : List ℕ :=
            if decide (st.2.1 ≤ 3) then []
            else if st.2.1 == 4 then [st.2.2.2.1 * k + s]
            else if st.2.1 == 5 || st.2.1 == 6 then w.1.map fun s' => st.2.2.2.1 * k + s'
            else [st.2.2.2.1 * k + s, st.2.2.2.2 * k + s]
          (ownerIsOne, st.1, adj))
      ?_ ComputableInPolyTime.id' (ComputableInPolyTime.unary_range' hn)
    let E1 := encPair encFinATAWordInst encUnary
    have hp1 := ComputableInPolyTime.fst encFinATAWordInst encUnary
    have hq1 := ComputableInPolyTime.snd encFinATAWordInst encUnary
    have hk1 := hk.comp' hp1
    refine ComputableInPolyTime.mapWith (encP := E1) (encA := encUnary)
      (f := fun pqs : (FinATAWordInst × ℕ) × ℕ =>
        let A := pqs.1.1.1
        let K := pqs.1.1.2
        let k := K.worlds.length
        let st := A.states.getD pqs.1.2 (0, 0, 0, 0, 0)
        let s := pqs.2
        let w := K.worlds.getD s ([], [])
        let hasP := w.2.any fun r => decide (r = st.2.2.1)
        let ownerIsOne : Bool :=
          if st.2.1 == 0 then false
          else if st.2.1 == 1 then true
          else if st.2.1 == 2 then hasP
          else if st.2.1 == 3 then !hasP
          else if st.2.1 == 4 then false
          else if st.2.1 == 5 then true
          else if st.2.1 == 6 then false
          else if st.2.1 == 7 then true
          else false
        let adj : List ℕ :=
          if decide (st.2.1 ≤ 3) then []
          else if st.2.1 == 4 then [st.2.2.2.1 * k + s]
          else if st.2.1 == 5 || st.2.1 == 6 then w.1.map fun s' => st.2.2.2.1 * k + s'
          else [st.2.2.2.1 * k + s, st.2.2.2.2 * k + s]
        (ownerIsOne, st.1, adj))
      ?_ ComputableInPolyTime.id' (ComputableInPolyTime.unary_range' hk1)
    let E2 := encPair E1 encUnary
    have hpq := ComputableInPolyTime.fst E1 encUnary
    have hs := ComputableInPolyTime.snd E1 encUnary
    have hp2 := hp1.comp' hpq
    have hq2 := hq1.comp' hpq
    have hk2 := hk.comp' hp2
    have hst := ComputableInPolyTime.listGetDWithInput (hstates.comp' hp2) hq2 (0, 0, 0, 0, 0)
    have hprio := (ComputableInPolyTime.fst _ _).comp' hst
    have hst2 := (ComputableInPolyTime.snd _ _).comp' hst
    have htag := (ComputableInPolyTime.fst _ _).comp' hst2
    have hst3 := (ComputableInPolyTime.snd _ _).comp' hst2
    have hprop := (ComputableInPolyTime.fst _ _).comp' hst3
    have hst4 := (ComputableInPolyTime.snd _ _).comp' hst3
    have ht1 := (ComputableInPolyTime.fst _ _).comp' hst4
    have ht2 := (ComputableInPolyTime.snd _ _).comp' hst4
    have hw := ComputableInPolyTime.listGetDWithInput (hworlds.comp' hp2) hs ([], [])
    have hwadj := (ComputableInPolyTime.fst _ _).comp' hw
    have hwlab := (ComputableInPolyTime.snd _ _).comp' hw
    have hhasP := ComputableInPolyTime.anyWithInput
      (test := fun (pqs : (FinATAWordInst × ℕ) × ℕ) (r : ℕ) =>
        decide (r = (pqs.1.1.1.states.getD pqs.1.2 (0, 0, 0, 0, 0)).2.2.1))
      hwlab
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd E2 encNat)
        (hprop.comp' (ComputableInPolyTime.fst E2 encNat)))
    have hnotP :=
      (ComputableInPolyTime.of_finite (encOut := encBool) fun b : Bool => !b).comp' hhasP
    have hown :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 2))
        hhasP
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 3))
        hnotP
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 5))
        (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 6))
        (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 7))
        (ComputableInPolyTime.const true)
        (ComputableInPolyTime.const false))))))))
    have hbase1 := ComputableInPolyTime.unary_mul.comp' (ht1.prod hk2)
    have hbase2 := ComputableInPolyTime.unary_mul.comp' (ht2.prod hk2)
    have hidx1 := ComputableInPolyTime.unary_add.comp' (hbase1.prod hs)
    have hidx2 := ComputableInPolyTime.unary_add.comp' (hbase2.prod hs)
    have hsing1 := ComputableInPolyTime.cons' hidx1 (ComputableInPolyTime.const [])
    have hpair12 := ComputableInPolyTime.cons' hidx1
      (ComputableInPolyTime.cons' hidx2 (ComputableInPolyTime.const []))
    have hmodAdj := ComputableInPolyTime.mapWith
      (encP := E2) (encA := encUnary)
      (ComputableInPolyTime.unary_add.comp'
        ((hbase1.comp' (ComputableInPolyTime.fst E2 encUnary)).prod
          (ComputableInPolyTime.snd E2 encUnary)))
      ComputableInPolyTime.id' hwadj
    have hadj :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_le' htag (ComputableInPolyTime.const 3))
        (ComputableInPolyTime.const [])
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 4))
        hsing1
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 5))
          (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 6)))
        hmodAdj hpair12))
    exact hown.prod (hprio.prod hadj)
  exact ComputableInPolyTime.of_enc_eq (hverts.prod hstart) fun _ => rfl

theorem ataWordToParityGame_iff (p : FinATAWordInst) :
    p ∈ ataWordProblem ↔ ataWordToParityGame p ∈ finParityGameWin := by
  let A := p.1.toATA
  let K := p.2.toFinTS
  have hacc := acceptanceFinParityGame_wins_iff A K ⟨p.1.init, p.1.hinit⟩ ⟨p.2.init, p.2.hinit⟩
  have hlen : (ataWordToParityGame p).verts.length = p.1.states.length * p.2.worlds.length :=
    ataWordGameVerts_length p
  let e : Fin (p.1.states.length * p.2.worlds.length) ≃
      Fin (ataWordToParityGame p).verts.length := finCongr hlen.symm
  have heqv : PlayerWinsOn (ataWordToParityGame p).toFinParityGame.toParityGame.toGame .zero
        {e (finProdFinEquiv (⟨p.1.init, p.1.hinit⟩, ⟨p.2.init, p.2.hinit⟩))} ↔
      PlayerWinsOn (acceptanceFinParityGame A K).toParityGame.toGame .zero
        {finProdFinEquiv (⟨p.1.init, p.1.hinit⟩, ⟨p.2.init, p.2.hinit⟩)} := by
    refine parityGame_equiv_playerWinsOn (acceptanceFinParityGame A K).toParityGame
      (ataWordToParityGame p).toFinParityGame.toParityGame e ?_ ?_ ?_ _
    · intro x
      obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective x
      have hval : (e (finProdFinEquiv (q, s))).1 = q.1 * p.2.worlds.length + s.1 := by
        simp [e, finProdFinEquiv]; ring
      have hidx_lt : q.1 * p.2.worlds.length + s.1 < (ataWordGameVerts p).length :=
        hval ▸ (e (finProdFinEquiv (q, s))).2
      have hge := ataWordGameVerts_getElem p q s hidx_lt
      change (ataWordToParityGame p).toFinParityGame.owner (e (finProdFinEquiv (q, s))) =
        (acceptanceFinParityGame A K).owner (finProdFinEquiv (q, s))
      simp only [FinParityGameInst.toFinParityGame_owner, acceptanceFinParityGame_owner,
        Equiv.symm_apply_apply]
      have hget :
          (ataWordToParityGame p).verts[(e (finProdFinEquiv (q, s))).1]'(e (finProdFinEquiv (q,
            s))).2 =
          (ataWordGameVerts p)[q.1 * p.2.worlds.length + s.1]'hidx_lt := by
        simp only [ataWordToParityGame]; congr 1
      rw [hget, hge]
      simp only [A, K, FinATAInst.toATA, FinKripkeInst.toFinTS]
      have htag := p.1.htag _ (List.getElem_mem q.2)
      have hcases : (p.1.states[q.1]'q.2).2.1 = 0 ∨ (p.1.states[q.1]'q.2).2.1 = 1 ∨
          (p.1.states[q.1]'q.2).2.1 = 2 ∨ (p.1.states[q.1]'q.2).2.1 = 3 ∨
          (p.1.states[q.1]'q.2).2.1 = 4 ∨ (p.1.states[q.1]'q.2).2.1 = 5 ∨
          (p.1.states[q.1]'q.2).2.1 = 6 ∨ (p.1.states[q.1]'q.2).2.1 = 7 ∨
          (p.1.states[q.1]'q.2).2.1 = 8 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp only [h, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte]
        cases ((p.2.worlds[s.1]'s.2).2.any fun r => decide (r = (p.1.states[q.1]'q.2).2.2.1)) <;>
          simp
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    · intro x y
      obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective x
      have hval : (e (finProdFinEquiv (q, s))).1 = q.1 * p.2.worlds.length + s.1 := by
        simp [e, finProdFinEquiv]; ring
      have hidx_lt : q.1 * p.2.worlds.length + s.1 < (ataWordGameVerts p).length :=
        hval ▸ (e (finProdFinEquiv (q, s))).2
      have hge := ataWordGameVerts_getElem p q s hidx_lt
      change e y ∈ (ataWordToParityGame p).toFinParityGame.adj (e (finProdFinEquiv (q, s))) ↔
        y ∈ (acceptanceFinParityGame A K).adj (finProdFinEquiv (q, s))
      simp only [FinParityGameInst.toFinParityGame_adj, acceptanceFinParityGame_adj,
        Equiv.symm_apply_apply, List.mem_pmap, Fin.ext_iff]
      have hget :
          (ataWordToParityGame p).verts[(e (finProdFinEquiv (q, s))).1]'(e (finProdFinEquiv (q,
            s))).2 =
          (ataWordGameVerts p)[q.1 * p.2.worlds.length + s.1]'hidx_lt := by
        simp only [ataWordToParityGame]; congr 1
      have hmem_iff :
          (∃ a, (∃ (_ : a ∈ ((ataWordToParityGame p).verts[
              (e (finProdFinEquiv (q, s))).1]'(e (finProdFinEquiv (q, s))).2).2.2),
            a = (e y).1)) ↔
          (∃ a ∈ ((ataWordGameVerts p)[q.1 * p.2.worlds.length + s.1]'hidx_lt).2.2,
            a = (e y).1) := by
        simp only [hget, exists_prop]
      rw [hmem_iff, hge]
      simp only [A, K, FinATAInst.toATA, FinKripkeInst.toFinTS]
      have htag := p.1.htag _ (List.getElem_mem q.2)
      have hcases : (p.1.states[q.1]'q.2).2.1 = 0 ∨ (p.1.states[q.1]'q.2).2.1 = 1 ∨
          (p.1.states[q.1]'q.2).2.1 = 2 ∨ (p.1.states[q.1]'q.2).2.1 = 3 ∨
          (p.1.states[q.1]'q.2).2.1 = 4 ∨ (p.1.states[q.1]'q.2).2.1 = 5 ∨
          (p.1.states[q.1]'q.2).2.1 = 6 ∨ (p.1.states[q.1]'q.2).2.1 = 7 ∨
          (p.1.states[q.1]'q.2).2.1 = 8 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp only [h, Nat.reduceLeDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Nat.reduceEqDiff, ↓reduceDIte, List.mem_singleton, exists_eq_left,
          Fin.ext_iff]
        constructor
        · intro heq
          simp only [e, finCongr_apply, Fin.val_cast] at heq
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
          rw [← heq]; ring
        · intro heq
          simp only [e, finCongr_apply, Fin.val_cast]
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at heq
          rw [heq]; ring
      · simp only [h, Nat.reduceLeDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, beq_iff_eq, Nat.reduceEqDiff, ↓reduceDIte, true_or, List.mem_map,
          List.mem_pmap]
        constructor
        · rintro ⟨_, ⟨s', hs', rfl⟩, hy⟩
          refine ⟨⟨s', p.2.hedge _ (List.getElem_mem s.2) s' hs'⟩, ⟨s', hs', rfl⟩, ?_⟩
          apply Fin.ext
          simp only [e, finCongr_apply, Fin.val_cast] at hy
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
          rw [← hy]; ring
        · rintro ⟨s', ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨_, ⟨u, hu, rfl⟩, by simp [e, finProdFinEquiv]; ring⟩
      · simp only [h, Nat.reduceLeDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, beq_iff_eq, Nat.reduceEqDiff, ↓reduceDIte, or_true, List.mem_map,
          List.mem_pmap]
        constructor
        · rintro ⟨_, ⟨s', hs', rfl⟩, hy⟩
          refine ⟨⟨s', p.2.hedge _ (List.getElem_mem s.2) s' hs'⟩, ⟨s', hs', rfl⟩, ?_⟩
          apply Fin.ext
          simp only [e, finCongr_apply, Fin.val_cast] at hy
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
          rw [← hy]; ring
        · rintro ⟨s', ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨_, ⟨u, hu, rfl⟩, by simp [e, finProdFinEquiv]; ring⟩
      · simp only [h, Nat.reduceLeDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, beq_iff_eq, Nat.reduceEqDiff, ↓reduceDIte, or_self, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ⟨_, hmem, hy⟩
          simp only [e, finCongr_apply, Fin.val_cast] at hy
          rcases hmem with rfl | rfl
          · left; apply Fin.ext
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; rw [← hy]; ring
          · right; apply Fin.ext
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; rw [← hy]; ring
        · rintro (rfl | rfl)
          · exact ⟨_, Or.inl rfl, by simp [e, finProdFinEquiv]; ring⟩
          · exact ⟨_, Or.inr rfl, by simp [e, finProdFinEquiv]; ring⟩
      · simp only [h, Nat.reduceLeDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, beq_iff_eq, Nat.reduceEqDiff, ↓reduceDIte, or_self, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ⟨_, hmem, hy⟩
          simp only [e, finCongr_apply, Fin.val_cast] at hy
          rcases hmem with rfl | rfl
          · left; apply Fin.ext
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; rw [← hy]; ring
          · right; apply Fin.ext
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; rw [← hy]; ring
        · rintro (rfl | rfl)
          · exact ⟨_, Or.inl rfl, by simp [e, finProdFinEquiv]; ring⟩
          · exact ⟨_, Or.inr rfl, by simp [e, finProdFinEquiv]; ring⟩
    · intro x
      obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective x
      have hval : (e (finProdFinEquiv (q, s))).1 = q.1 * p.2.worlds.length + s.1 := by
        simp [e, finProdFinEquiv]; ring
      have hidx_lt : q.1 * p.2.worlds.length + s.1 < (ataWordGameVerts p).length :=
        hval ▸ (e (finProdFinEquiv (q, s))).2
      have hge := ataWordGameVerts_getElem p q s hidx_lt
      change (ataWordToParityGame p).toFinParityGame.prio (e (finProdFinEquiv (q, s))) =
        (acceptanceFinParityGame A K).prio (finProdFinEquiv (q, s))
      simp only [FinParityGameInst.toFinParityGame_prio, acceptanceFinParityGame_prio,
        Equiv.symm_apply_apply]
      have hget :
          (ataWordToParityGame p).verts[(e (finProdFinEquiv (q, s))).1]'(e (finProdFinEquiv (q,
            s))).2 =
          (ataWordGameVerts p)[q.1 * p.2.worlds.length + s.1]'hidx_lt := by
        simp only [ataWordToParityGame]; congr 1
      rw [hget, hge]; rfl
  have hstart_eq : e (finProdFinEquiv (⟨p.1.init, p.1.hinit⟩, ⟨p.2.init, p.2.hinit⟩)) =
      ⟨(ataWordToParityGame p).start, (ataWordToParityGame p).hstart⟩ := by
    apply Fin.ext
    change (e (finProdFinEquiv (⟨p.1.init, p.1.hinit⟩, ⟨p.2.init, p.2.hinit⟩))).1 =
      p.1.init * p.2.worlds.length + p.2.init
    simp [e, finProdFinEquiv]; ring
  rw [hstart_eq] at heqv
  exact hacc.symm.trans heqv.symm

/-- Polynomial-time reduction from `ataWordProblem` to `finParityGameWin`. -/
theorem ataWordProblem_polyTimeReducible :
    PolyTimeReducible encFinATAWordInst encFinParityGameInst ataWordProblem finParityGameWin := by
  rw [polyTimeReducible_iff_manyOneReducibleBy]
  exact ⟨ataWordToParityGame, cip_ataWordToParityGame, ataWordToParityGame_iff⟩

/-- **Section 7 Theorem (`main.tex:712-720`, item 2)**:
The word (acceptance) problem for finite alternating tree automata is in `UP ∩ co-UP`. -/
theorem ataWordProblem_mem_UP_inter_coUP :
    ataWordProblem ∈ UP encFinATAWordInst ∩ coUP encFinATAWordInst :=
  ⟨ataWordProblem_polyTimeReducible.mem_UP finParityGameWin_mem_UP,
   ataWordProblem_polyTimeReducible.mem_coUP finParityGameWin_mem_coUP⟩

end Papers.arxiv_1602_00912
