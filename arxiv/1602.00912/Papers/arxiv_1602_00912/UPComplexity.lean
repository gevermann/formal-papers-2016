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

public import Papers.arxiv_1602_00912.DiscountedGames
public import CslibFrontier.Computability.Complexity.Classes.UP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Size

/-!
# `UP ∩ co-UP` Membership of Finite Parity-Game Solving

Formalizes Jurdziński's (1998) `UP ∩ co-UP` membership of finite parity-game solving:

1. Concrete finite parity-game instances `FinParityGameInst` with injective binary/unary encoding
   `encFinParityGameInst` and winning language `finParityGameWin`.
2. Polynomial-time unique-witness verifier `pgVerifier` checking canonical rational encodings of
   the unique Bellman fixed point (`DiscountedGames.exists_unique_bellmanFixedPoint`), proving
   `finParityGameWin ∈ UP ∩ coUP` (`finParityGameWin_mem_UP`, `finParityGameWin_mem_coUP`).

## Main definitions

- `FinParityGameInst`, `encFinParityGameInst`, `finParityGameWin`.

## Main results

- `finParityGameWin_mem_UP`, `finParityGameWin_mem_coUP`: finite parity games lie in `UP ∩ coUP`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Concrete Finite Parity Game Instances and `UP ∩ coUP` Verifier -/

/-- A concrete finite parity game instance on `Fin verts.length` with initial vertex `start`.
Each vertex entry `(isOne, prio, adj)` specifies its owner (`false` = Player 0, `true` = Player 1),
priority `prio : ℕ`, and adjacency list `adj : List ℕ` of successor indices `< verts.length`. -/
@[ext]
structure FinParityGameInst where
  /-- Per-vertex `(ownerIsOne, priority, adjacencyList)` table. -/
  verts : List (Bool × ℕ × List ℕ)
  /-- Initial vertex index. -/
  start : ℕ
  /-- The initial vertex index lies in range. -/
  hstart : start < verts.length
  /-- Every outgoing edge target lies in range. -/
  hedge : ∀ v ∈ verts, ∀ u ∈ v.2.2, u < verts.length

/-- Raw encoding of `(verts, start)` for `FinParityGameInst`. -/
@[expose] def encPGData : List (Bool × ℕ × List ℕ) × ℕ ↪ List Bool :=
  encPair (encList (encPair encBool (encPair encNat (encList encUnary)))) encUnary

/-- Injective bit-string encoding of `FinParityGameInst`. -/
@[expose] def encFinParityGameInst : FinParityGameInst ↪ List Bool where
  toFun g := encPGData (g.verts, g.start)
  inj' g₁ g₂ h := by
    have hpair := encPGData.injective h
    have hv : g₁.verts = g₂.verts := congrArg Prod.fst hpair
    have hs : g₁.start = g₂.start := congrArg Prod.snd hpair
    exact FinParityGameInst.ext hv hs

/-- Underlying `FinParityGame g.verts.length` of a `FinParityGameInst`. -/
@[expose, simps] def FinParityGameInst.toFinParityGame (g : FinParityGameInst) :
    FinParityGame g.verts.length where
  owner v := if g.verts[v.1].1 then .one else .zero
  prio v := g.verts[v.1].2.1
  adj v := g.verts[v.1].2.2.pmap (fun u hu => ⟨u, hu⟩)
    (fun u hu => g.hedge _ (List.getElem_mem v.2) u hu)

/-- Decision problem for finite parity games: Player 0 wins from the initial vertex. -/
@[expose] def finParityGameWin : Set FinParityGameInst :=
  { g | PlayerWinsOn g.toFinParityGame.toParityGame.toGame .zero {⟨g.start, g.hstart⟩} }

/-! #### List-level totalization, compression, and Bellman verification -/

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private def pgM (g : FinParityGameInst) : ℕ := g.verts.length + 2

private def pgTotOwner (g : FinParityGameInst) (v : ℕ) : Bool :=
  if decide (v < g.verts.length) then (g.verts.getD v (false, 0, [])).1 else false

private def pgTotPrioRaw (g : FinParityGameInst) (v : ℕ) : ℕ :=
  if decide (v < g.verts.length) then (g.verts.getD v (false, 0, [])).2.1
  else if v == g.verts.length then 0 else 1

private def pgTotAdj (g : FinParityGameInst) (v : ℕ) : List ℕ :=
  if decide (v < g.verts.length) then
    let entry := g.verts.getD v (false, 0, [])
    if entry.2.2.isEmpty then
      if entry.1 then [g.verts.length] else [g.verts.length + 1]
    else entry.2.2
  else if v == g.verts.length then [g.verts.length] else [g.verts.length + 1]

private def pgCompPrio (g : FinParityGameInst) (v : ℕ) : ℕ :=
  let pv := pgTotPrioRaw g v
  2 * ((List.range (pgM g)).countP fun u => decide (pgTotPrioRaw g u < pv)) +
    (pv.testBit 0).toNat

private def pgDenom (g : FinParityGameInst) : ℕ :=
  let M := pgM g
  4 * (M * M) * (M + 1) * (M + 1) ^ (2 * M)

private def pgGamma (g : FinParityGameInst) : ℚ :=
  let D := pgDenom g
  (((D - 1 : ℕ) : ℚ)) / (D : ℚ)

private def pgOneSubGamma (g : FinParityGameInst) : ℚ :=
  (1 : ℚ) - pgGamma g

private def pgWeight (g : FinParityGameInst) (p : ℕ) : ℚ :=
  (-(((pgM g + 1 : ℕ) : ℚ))) ^ p

/-- Witness decoder extracting `(rawRatPairs, padBits)` from a bit-string witness. -/
private def pgWitnessDecoder : Decoder (encPair (encList encRatData) encBits) :=
  Decoder.pair (Decoder.list (Decoder.pair Decoder.intBin Decoder.nat)) Decoder.bits

/-- Polynomial-time unique-witness verifier for `finParityGameWin` (`wantPos = true`) and its
complement (`wantPos = false`). -/
private def pgVerifier (wantPos : Bool) (inp : FinParityGameInst × List Bool) : Bool :=
  let g := inp.1
  let w := inp.2
  let dec := pgWitnessDecoder.decode w
  let xs : List ℚ := dec.1.map fun p => Rat.divInt p.1 (p.2 : ℤ)
  let pad : List Bool := dec.2
  let M := pgM g
  let γ := pgGamma g
  let omγ := pgOneSubGamma g
  let canonOk : Bool :=
    (w == encPair (encList encRat) encBits (xs, pad)) &&
    (pad.all fun b => !b) &&
    (xs.length == M)
  let bellmanOk : Bool :=
    (List.range M).all fun v =>
      let y := xs.getD v 0
      let base := omγ * pgWeight g (pgCompPrio g v)
      let adj := pgTotAdj g v
      let hasEq := adj.any fun u => decide (base + γ * xs.getD u 0 = y)
      let boundOk :=
        if pgTotOwner g v then
          adj.all fun u => decide (y ≤ base + γ * xs.getD u 0)
        else
          adj.all fun u => decide (base + γ * xs.getD u 0 ≤ y)
      hasEq && boundOk
  let signOk : Bool :=
    if wantPos then decide (0 < xs.getD g.start 0)
    else decide (xs.getD g.start 0 < 0)
  canonOk && bellmanOk && signOk

/-! #### Equivalence between list helpers and `compressGame (totalizeGame g.toFinParityGame)` -/

private theorem pgDenom_eq_discDenom (g : FinParityGameInst) :
    pgDenom g = discDenom (pgM g) := by
  simp only [pgDenom, discDenom_eq_mul, sq]

private theorem pgGamma_eq_discGamma (g : FinParityGameInst) :
    pgGamma g = discGamma (pgM g) := by
  simp only [pgGamma, discGamma_eq_div, pgDenom_eq_discDenom]

private theorem pgWeight_eq_discWeight (g : FinParityGameInst) (p : ℕ) :
    pgWeight g p = discWeight (pgM g) p := by
  simp only [pgWeight, discWeight_eq_pow, discBase_eq_succ]

private theorem pgTotOwner_eq (g : FinParityGameInst) (v : Fin (pgM g)) :
    (compressGame (totalizeGame g.toFinParityGame)).owner v =
      if pgTotOwner g v.1 then .one else .zero := by
  change (compressGame (totalizeGame g.toFinParityGame)).owner ⟨v.1, v.2⟩ = _
  rw [compressGame_owner, totalizeGame_owner]
  simp only [FinParityGameInst.toFinParityGame_owner, pgTotOwner]
  by_cases h1 : v.1 < g.verts.length
  · simp only [h1, ↓reduceDIte, decide_true, ↓reduceIte, list_getD_eq_getElem _ _ h1]
  · simp only [h1, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem pgTotPrioRaw_eq (g : FinParityGameInst) (v : Fin (pgM g)) :
    (totalizeGame g.toFinParityGame).prio v = pgTotPrioRaw g v.1 := by
  change (totalizeGame g.toFinParityGame).prio ⟨v.1, v.2⟩ = _
  rw [totalizeGame_prio]
  simp only [FinParityGameInst.toFinParityGame_prio, pgTotPrioRaw]
  by_cases h1 : v.1 < g.verts.length
  · simp only [h1, ↓reduceDIte, decide_true, ↓reduceIte, list_getD_eq_getElem _ _ h1]
  · simp only [h1, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : v.1 = g.verts.length
    · simp only [h2, ↓reduceIte, beq_self_eq_true]
    · simp only [h2, ↓reduceIte, beq_iff_eq]

private theorem pgCompPrio_eq (g : FinParityGameInst) (v : Fin (pgM g)) :
    (compressGame (totalizeGame g.toFinParityGame)).prio v = pgCompPrio g v.1 := by
  change (compressGame (totalizeGame g.toFinParityGame)).prio ⟨v.1, v.2⟩ = _
  rw [compressGame_prio, compressedPrio_eq]
  simp only [pgCompPrio]
  congr 1
  · congr 1
    have hfin : List.finRange (g.verts.length + 2) =
        (List.range (pgM g)).pmap (fun u hu => ⟨u, hu⟩) (fun u hu => List.mem_range.mp hu) := by
      apply List.ext_getElem (by simp [pgM])
      intro i hi1 _
      simp
    have h2 : List.countP (fun u => decide (pgTotPrioRaw g u < pgTotPrioRaw g v.1))
        (List.range (pgM g)) =
      List.countP (fun x : { u // u ∈ List.range (pgM g) } =>
        decide (pgTotPrioRaw g x.1 < pgTotPrioRaw g v.1)) (List.range (pgM g)).attach := by
      have hm : (List.range (pgM g)).attach.map Subtype.val = List.range (pgM g) := by
        simp
      conv_lhs => rw [← hm]
      exact List.countP_map
    rw [hfin, List.countP_pmap, h2]
    refine List.countP_congr fun x _ => ?_
    have h1 : (totalizeGame g.toFinParityGame).prio ⟨x.1, List.mem_range.mp x.2⟩ =
        pgTotPrioRaw g x.1 := pgTotPrioRaw_eq g ⟨x.1, List.mem_range.mp x.2⟩
    have h2' : (totalizeGame g.toFinParityGame).prio ⟨v.1, v.2⟩ = pgTotPrioRaw g v.1 :=
      pgTotPrioRaw_eq g v
    simp only [h1, h2']
  · have h2' : (totalizeGame g.toFinParityGame).prio ⟨v.1, v.2⟩ = pgTotPrioRaw g v.1 :=
      pgTotPrioRaw_eq g v
    rw [h2', Nat.testBit_zero]
    cases h : pgTotPrioRaw g v.1 % 2 with
    | zero => simp
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp

private theorem pgTotAdj_eq (g : FinParityGameInst) (v : Fin (pgM g)) :
    ((compressGame (totalizeGame g.toFinParityGame)).adj v).map Fin.val = pgTotAdj g v.1 := by
  change ((compressGame (totalizeGame g.toFinParityGame)).adj ⟨v.1, v.2⟩).map Fin.val = _
  rw [compressGame_adj, totalizeGame_adj]
  simp only [FinParityGameInst.toFinParityGame_adj, FinParityGameInst.toFinParityGame_owner,
    pgTotAdj]
  by_cases hv : v.1 < g.verts.length
  · simp only [hv, ↓reduceDIte, decide_true, ↓reduceIte, list_getD_eq_getElem _ _ hv]
    by_cases hemp : (g.verts[v.1]'hv).2.2.isEmpty
    · have hemp' : ((g.verts[v.1]'hv).2.2.pmap (fun u hu => (⟨u, hu⟩ : Fin g.verts.length))
          (fun u hu => g.hedge _ (List.getElem_mem hv) u hu)).isEmpty = true := by
        simpa [List.isEmpty_iff] using hemp
      simp only [hemp, hemp', ↓reduceIte]
      cases (g.verts[v.1]'hv).1 <;> simp
    · have hemp' : ¬ ((g.verts[v.1]'hv).2.2.pmap (fun u hu => (⟨u, hu⟩ : Fin g.verts.length))
          (fun u hu => g.hedge _ (List.getElem_mem hv) u hu)).isEmpty = true := by
        simpa [List.isEmpty_iff] using hemp
      simp only [hemp, hemp', List.map_pmap]
      apply List.ext_getElem (by simp)
      intro i hi1 _
      simp
  · simp only [hv, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hvN : v.1 = g.verts.length
    · simp only [hvN, ↓reduceIte, beq_self_eq_true, List.map_cons, List.map_nil]
    · simp only [hvN, ↓reduceIte, beq_iff_eq, List.map_cons, List.map_nil]

private theorem pgTotAdj_lt (g : FinParityGameInst) (v : Fin (pgM g)) {u : ℕ}
    (hu : u ∈ pgTotAdj g v.1) : u < pgM g := by
  rw [← pgTotAdj_eq g v] at hu
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
  exact w.2

/-! #### `ComputableInPolyTime` for `pgVerifier` -/

private theorem cip_pgVerts :
    ComputableInPolyTime (fun g : FinParityGameInst => g.verts) encFinParityGameInst
      (encList (encPair encBool (encPair encNat (encList encUnary)))) := by
  have hraw : ComputableInPolyTime (fun g : FinParityGameInst => (g.verts, g.start))
      encFinParityGameInst encPGData :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst _ _).comp' hraw

private theorem cip_pgStart :
    ComputableInPolyTime (fun g : FinParityGameInst => g.start) encFinParityGameInst encUnary := by
  have hraw : ComputableInPolyTime (fun g : FinParityGameInst => (g.verts, g.start))
      encFinParityGameInst encPGData :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd _ _).comp' hraw

private theorem cip_pgVertsLen :
    ComputableInPolyTime (fun g : FinParityGameInst => g.verts.length)
      encFinParityGameInst encUnary :=
  (ComputableInPolyTime.length_list _).comp' cip_pgVerts

private theorem cip_pgM :
    ComputableInPolyTime pgM encFinParityGameInst encUnary :=
  ComputableInPolyTime.unary_add.comp'
    (cip_pgVertsLen.prod (ComputableInPolyTime.const 2))

private theorem cip_pgTotOwner :
    ComputableInPolyTime (fun p : FinParityGameInst × ℕ => pgTotOwner p.1 p.2)
      (encPair encFinParityGameInst encUnary) encBool := by
  unfold pgTotOwner
  have hg : ComputableInPolyTime (fun p : FinParityGameInst × ℕ => p.1)
      (encPair encFinParityGameInst encUnary) encFinParityGameInst :=
    ComputableInPolyTime.fst _ _
  have hv : ComputableInPolyTime (fun p : FinParityGameInst × ℕ => p.2)
      (encPair encFinParityGameInst encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hcond := ComputableInPolyTime.unary_lt' hv (cip_pgVertsLen.comp' hg)
  have hentry := ComputableInPolyTime.listGetDWithInput (cip_pgVerts.comp' hg) hv (false, 0, [])
  exact ComputableInPolyTime.ite' hcond
    ((ComputableInPolyTime.fst _ _).comp' hentry)
    (ComputableInPolyTime.const false)

private theorem cip_pgTotPrioRaw :
    ComputableInPolyTime (fun p : FinParityGameInst × ℕ => pgTotPrioRaw p.1 p.2)
      (encPair encFinParityGameInst encUnary) encNat := by
  unfold pgTotPrioRaw
  have hg := ComputableInPolyTime.fst encFinParityGameInst encUnary
  have hv := ComputableInPolyTime.snd encFinParityGameInst encUnary
  have hlen := cip_pgVertsLen.comp' hg
  have hentry := ComputableInPolyTime.listGetDWithInput (cip_pgVerts.comp' hg) hv (false, 0, [])
  have hprio := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hentry)
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hv hlen) hprio
    (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hv hlen)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1))

private theorem cip_pgTotAdj :
    ComputableInPolyTime (fun p : FinParityGameInst × ℕ => pgTotAdj p.1 p.2)
      (encPair encFinParityGameInst encUnary) (encList encUnary) := by
  unfold pgTotAdj
  have hg := ComputableInPolyTime.fst encFinParityGameInst encUnary
  have hv := ComputableInPolyTime.snd encFinParityGameInst encUnary
  have hlen := cip_pgVertsLen.comp' hg
  have hlen1 := ComputableInPolyTime.unary_add.comp' (hlen.prod (ComputableInPolyTime.const 1))
  have hsN := ComputableInPolyTime.cons' hlen (ComputableInPolyTime.const [])
  have hsN1 := ComputableInPolyTime.cons' hlen1 (ComputableInPolyTime.const [])
  have hentry := ComputableInPolyTime.listGetDWithInput (cip_pgVerts.comp' hg) hv (false, 0, [])
  have hown := (ComputableInPolyTime.fst _ _).comp' hentry
  have hadj := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hentry)
  have hemp := (ComputableInPolyTime.listIsEmpty' encUnary).comp' hadj
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hv hlen)
    (ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.ite' hown hsN hsN1) hadj)
    (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hv hlen) hsN hsN1)

private theorem cip_pgCompPrio :
    ComputableInPolyTime (fun p : FinParityGameInst × ℕ => pgCompPrio p.1 p.2)
      (encPair encFinParityGameInst encUnary) encUnary := by
  unfold pgCompPrio
  have hg := ComputableInPolyTime.fst encFinParityGameInst encUnary
  have hrange := ComputableInPolyTime.unary_range' (cip_pgM.comp' hg)
  have htest : ComputableInPolyTime
      (fun q : (FinParityGameInst × ℕ) × ℕ =>
        decide (pgTotPrioRaw q.1.1 q.2 < pgTotPrioRaw q.1.1 q.1.2))
      (encPair (encPair encFinParityGameInst encUnary) encUnary) encBool := by
    have h1 := ComputableInPolyTime.fst (encPair encFinParityGameInst encUnary) encUnary
    have hu := ComputableInPolyTime.snd (encPair encFinParityGameInst encUnary) encUnary
    have hg1 := (ComputableInPolyTime.fst encFinParityGameInst encUnary).comp' h1
    exact ComputableInPolyTime.binary_lt'
      (cip_pgTotPrioRaw.comp' (hg1.prod hu))
      (cip_pgTotPrioRaw.comp' h1)
  have hcnt := ComputableInPolyTime.countPWithInput
    (test := fun (p : FinParityGameInst × ℕ) (u : ℕ) =>
      decide (pgTotPrioRaw p.1 u < pgTotPrioRaw p.1 p.2)) hrange htest
  have h2cnt := ComputableInPolyTime.unary_mul.comp' ((ComputableInPolyTime.const 2).prod hcnt)
  have hbit := ComputableInPolyTime.bool_toUnary.comp'
    (ComputableInPolyTime.binary_testBit cip_pgTotPrioRaw (ComputableInPolyTime.const 0))
  exact ComputableInPolyTime.unary_add.comp' (h2cnt.prod hbit)

private theorem cip_pgDenom :
    ComputableInPolyTime pgDenom encFinParityGameInst encNat := by
  unfold pgDenom
  have hM_bin := ComputableInPolyTime.unary_to_binary.comp' cip_pgM
  have hM1_un := ComputableInPolyTime.unary_add.comp' (cip_pgM.prod (ComputableInPolyTime.const 1))
  have hM1_bin := ComputableInPolyTime.unary_to_binary.comp' hM1_un
  have h2M_un := ComputableInPolyTime.unary_mul.comp' ((ComputableInPolyTime.const 2).prod cip_pgM)
  have hM2 := ComputableInPolyTime.binary_mul.comp' (hM_bin.prod hM_bin)
  have h4M2 := ComputableInPolyTime.binary_mul.comp' ((ComputableInPolyTime.const 4).prod hM2)
  have h4M2M1 := ComputableInPolyTime.binary_mul.comp' (h4M2.prod hM1_bin)
  have hpow := ComputableInPolyTime.binary_pow' hM1_bin h2M_un
  exact ComputableInPolyTime.binary_mul.comp' (h4M2M1.prod hpow)

private theorem cip_pgGamma :
    ComputableInPolyTime pgGamma encFinParityGameInst encRat := by
  unfold pgGamma
  have hD_rat := ComputableInPolyTime.rat_natCast.comp' cip_pgDenom
  have hD1_nat := ComputableInPolyTime.binary_sub' cip_pgDenom (ComputableInPolyTime.const 1)
  have hD1_rat := ComputableInPolyTime.rat_natCast.comp' hD1_nat
  exact ComputableInPolyTime.rat_div' hD1_rat hD_rat

private theorem cip_pgOneSubGamma :
    ComputableInPolyTime pgOneSubGamma encFinParityGameInst encRat :=
  ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const 1) cip_pgGamma

private theorem cip_pgWeight :
    ComputableInPolyTime (fun p : FinParityGameInst × ℕ => pgWeight p.1 p.2)
      (encPair encFinParityGameInst encUnary) encRat := by
  unfold pgWeight
  have hg := ComputableInPolyTime.fst encFinParityGameInst encUnary
  have hp := ComputableInPolyTime.snd encFinParityGameInst encUnary
  have hB_un := ComputableInPolyTime.unary_add.comp'
    ((cip_pgM.comp' hg).prod (ComputableInPolyTime.const 1))
  have hB_rat := ComputableInPolyTime.rat_natCast.comp'
    (ComputableInPolyTime.unary_to_binary.comp' hB_un)
  exact ComputableInPolyTime.rat_pow' (ComputableInPolyTime.rat_neg' hB_rat) hp

private theorem cip_pgVerifier (wantPos : Bool) :
    ComputableInPolyTime (pgVerifier wantPos) (encPair encFinParityGameInst encBits) encBool := by
  unfold pgVerifier
  have hg := ComputableInPolyTime.fst encFinParityGameInst encBits
  have hw := ComputableInPolyTime.snd encFinParityGameInst encBits
  have hdec := pgWitnessDecoder.computableInPolyTime.comp' hw
  have hraw := (ComputableInPolyTime.fst (encList encRatData) encBits).comp' hdec
  have hpad := (ComputableInPolyTime.snd (encList encRatData) encBits).comp' hdec
  have hpairToRat : ComputableInPolyTime (fun p : ℤ × ℕ => Rat.divInt p.1 (p.2 : ℤ))
      encRatData encRat :=
    ComputableInPolyTime.rat_divInt'
      (ComputableInPolyTime.fst encIntBin encNat)
      (ComputableInPolyTime.intBin_natCast.comp' (ComputableInPolyTime.snd encIntBin encNat))
  have hxs : ComputableInPolyTime
      (fun inp : FinParityGameInst × List Bool =>
        (pgWitnessDecoder.decode inp.2).1.map fun p => Rat.divInt p.1 (p.2 : ℤ))
      (encPair encFinParityGameInst encBits) (encList encRat) :=
    (ComputableInPolyTime.map hpairToRat).comp' hraw
  have hM := cip_pgM.comp' hg
  have hγ := cip_pgGamma.comp' hg
  have homγ := cip_pgOneSubGamma.comp' hg
  have hreenc : ComputableInPolyTime
      (fun inp : FinParityGameInst × List Bool =>
        encPair (encList encRat) encBits
          ((pgWitnessDecoder.decode inp.2).1.map (fun p => Rat.divInt p.1 (p.2 : ℤ)),
            (pgWitnessDecoder.decode inp.2).2))
      (encPair encFinParityGameInst encBits) encBits :=
    ComputableInPolyTime.encoding_comp (hxs.pair hpad)
  have hpadAll : ComputableInPolyTime
      (fun inp : FinParityGameInst × List Bool =>
        (pgWitnessDecoder.decode inp.2).2.all fun b => !b)
      (encPair encFinParityGameInst encBits) encBool :=
    ComputableInPolyTime.bitsAllWithInput hpad
      (ComputableInPolyTime.of_finite (fun b : Bool => !b) |>.comp'
        (ComputableInPolyTime.snd (encPair encFinParityGameInst encBits) encBool))
  have hlenEq := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encRat).comp' hxs) hM
  have hcanon := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq hw hreenc) hpadAll) hlenEq
  have hbellman : ComputableInPolyTime
      (fun inp : FinParityGameInst × List Bool =>
        let g := inp.1
        let dec := pgWitnessDecoder.decode inp.2
        let xs : List ℚ := dec.1.map fun p => Rat.divInt p.1 (p.2 : ℤ)
        (List.range (pgM g)).all fun v =>
          let y := xs.getD v 0
          let base := pgOneSubGamma g * pgWeight g (pgCompPrio g v)
          let adj := pgTotAdj g v
          let hasEq := adj.any fun u => decide (base + pgGamma g * xs.getD u 0 = y)
          let boundOk :=
            if pgTotOwner g v then
              adj.all fun u => decide (y ≤ base + pgGamma g * xs.getD u 0)
            else
              adj.all fun u => decide (base + pgGamma g * xs.getD u 0 ≤ y)
          hasEq && boundOk)
      (encPair encFinParityGameInst encBits) encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hM) ?_
    let E := encPair (encPair encFinParityGameInst encBits) encUnary
    have hinp : ComputableInPolyTime (fun q : (FinParityGameInst × List Bool) × ℕ => q.1)
        E (encPair encFinParityGameInst encBits) := ComputableInPolyTime.fst _ _
    have hv : ComputableInPolyTime (fun q : (FinParityGameInst × List Bool) × ℕ => q.2)
        E encUnary := ComputableInPolyTime.snd _ _
    have hg' := hg.comp' hinp
    have hxs' := hxs.comp' hinp
    have hγ' := hγ.comp' hinp
    have homγ' := homγ.comp' hinp
    have hy := ComputableInPolyTime.listGetDWithInput hxs' hv 0
    have hbase := ComputableInPolyTime.rat_mul' homγ'
      (cip_pgWeight.comp' (hg'.prod (cip_pgCompPrio.comp' (hg'.prod hv))))
    have hadj := cip_pgTotAdj.comp' (hg'.prod hv)
    have hown := cip_pgTotOwner.comp' (hg'.prod hv)
    have hq : ComputableInPolyTime (fun r : ((FinParityGameInst × List Bool) × ℕ) × ℕ => r.1)
        (encPair E encUnary) E := ComputableInPolyTime.fst _ _
    have hu : ComputableInPolyTime (fun r : ((FinParityGameInst × List Bool) × ℕ) × ℕ => r.2)
        (encPair E encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hrhs : ComputableInPolyTime
        (fun r : ((FinParityGameInst × List Bool) × ℕ) × ℕ =>
          pgOneSubGamma r.1.1.1 * pgWeight r.1.1.1 (pgCompPrio r.1.1.1 r.1.2) +
            pgGamma r.1.1.1 *
              ((pgWitnessDecoder.decode r.1.1.2).1.map
                (fun p => Rat.divInt p.1 (p.2 : ℤ))).getD r.2 0)
        (encPair E encUnary) encRat :=
      ComputableInPolyTime.rat_add' (hbase.comp' hq)
        (ComputableInPolyTime.rat_mul' (hγ'.comp' hq)
          (ComputableInPolyTime.listGetDWithInput (hxs'.comp' hq) hu 0))
    have hhasEq := ComputableInPolyTime.anyWithInput
      (test := fun (q : (FinParityGameInst × List Bool) × ℕ) (u : ℕ) =>
        decide (pgOneSubGamma q.1.1 * pgWeight q.1.1 (pgCompPrio q.1.1 q.2) +
          pgGamma q.1.1 * ((pgWitnessDecoder.decode q.1.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD u 0 =
          ((pgWitnessDecoder.decode q.1.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD q.2 0))
      hadj (ComputableInPolyTime.rat_eq' hrhs (hy.comp' hq))
    have hall1 := ComputableInPolyTime.allWithInput
      (test := fun (q : (FinParityGameInst × List Bool) × ℕ) (u : ℕ) =>
        decide (((pgWitnessDecoder.decode q.1.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD q.2 0 ≤
          pgOneSubGamma q.1.1 * pgWeight q.1.1 (pgCompPrio q.1.1 q.2) +
          pgGamma q.1.1 * ((pgWitnessDecoder.decode q.1.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD u 0))
      hadj (ComputableInPolyTime.rat_le' (hy.comp' hq) hrhs)
    have hall0 := ComputableInPolyTime.allWithInput
      (test := fun (q : (FinParityGameInst × List Bool) × ℕ) (u : ℕ) =>
        decide (pgOneSubGamma q.1.1 * pgWeight q.1.1 (pgCompPrio q.1.1 q.2) +
          pgGamma q.1.1 * ((pgWitnessDecoder.decode q.1.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD u 0 ≤
          ((pgWitnessDecoder.decode q.1.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD q.2 0))
      hadj (ComputableInPolyTime.rat_le' hrhs (hy.comp' hq))
    exact ComputableInPolyTime.bool_and' hhasEq
      (ComputableInPolyTime.ite' hown hall1 hall0)
  have hxstart := ComputableInPolyTime.listGetDWithInput hxs (cip_pgStart.comp' hg) 0
  have hsign : ComputableInPolyTime
      (fun inp : FinParityGameInst × List Bool =>
        if wantPos then
          decide (0 < ((pgWitnessDecoder.decode inp.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD inp.1.start 0)
        else
          decide (((pgWitnessDecoder.decode inp.2).1.map
            fun p => Rat.divInt p.1 (p.2 : ℤ)).getD inp.1.start 0 < 0))
      (encPair encFinParityGameInst encBits) encBool := by
    cases wantPos
    · exact ComputableInPolyTime.rat_lt' hxstart (ComputableInPolyTime.const 0)
    · exact ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0) hxstart
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hcanon hbellman) hsign

/-! #### Witness length polynomial and correctness (`UP` and `coUP`) -/

private theorem length_frame_eq (w : List Bool) : (frame w).length = 2 * w.length + 1 := by
  have h := length_encPair (enc₁ := encBits) (enc₂ := encBits) (w, [])
  simp only [encPair_apply, encBits_apply, List.append_nil, List.length_nil, add_zero] at h
  exact h

private theorem length_encList_eq {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = (l.map fun a => 2 * (enc a).length + 1).sum := by
  induction l with
  | nil => simp [encList_nil]
  | cons a t ih =>
    simp only [encList_cons, List.length_append, length_frame_eq, ih, List.map_cons, List.sum_cons]

private theorem length_le_length_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a t ih =>
    simp only [encList_cons, List.length_append, length_frame_eq, List.length_cons]
    omega

private theorem pgVertsLen_le_encLen (g : FinParityGameInst) :
    g.verts.length ≤ (encFinParityGameInst g).length := by
  calc
    g.verts.length ≤
      (encList (encPair encBool (encPair encNat (encList encUnary))) g.verts).length :=
      length_le_length_encList _ g.verts
    _ ≤ (encFinParityGameInst g).length :=
      length_le_encPair_left _ _ (g.verts, g.start)

private theorem encList_encRat_eq (xs : List ℚ) :
    encList encRat xs = encList encRatData (xs.map fun q => (q.num, q.den)) := by
  induction xs with
  | nil => simp [encList_nil]
  | cons q t ih =>
    simp only [List.map_cons, encList_cons, encRat_apply, ih]

private theorem pgWitness_decode_roundtrip (xs : List ℚ) (pad : List Bool) :
    let w := encPair (encList encRat) encBits (xs, pad)
    (pgWitnessDecoder.decode w).1.map (fun p => Rat.divInt p.1 (p.2 : ℤ)) = xs ∧
    (pgWitnessDecoder.decode w).2 = pad := by
  have heq : encPair (encList encRat) encBits (xs, pad) =
      encPair (encList encRatData) encBits (xs.map (fun q => (q.num, q.den)), pad) := by
    simp only [encPair_apply, encList_encRat_eq]
  have hdec : pgWitnessDecoder.decode (encPair (encList encRat) encBits (xs, pad)) =
      (xs.map (fun q => (q.num, q.den)), pad) := by
    rw [heq]; exact pgWitnessDecoder.decode_enc _
  simp only [hdec, List.map_map]
  refine ⟨?_, trivial⟩
  have hfun : ((fun p : ℤ × ℕ => Rat.divInt p.1 (p.2 : ℤ)) ∘ fun q : ℚ => (q.num, q.den)) = id := by
    funext q
    simp only [Function.comp_apply, id_eq]
    rw [Rat.divInt_eq_div, Int.cast_natCast, Rat.num_div_den]
  rw [hfun, List.map_id]

private noncomputable def pgWitnessPoly : Polynomial ℕ :=
  Polynomial.C 286 * (Polynomial.X + Polynomial.C 2) ^ 4 + Polynomial.C 1

private theorem pgWitness_len_bound (g : FinParityGameInst) (x : Fin (pgM g) → ℚ)
    (hbounds : ∀ v : Fin (pgM g),
      (x v).den ≤ (discDenom (pgM g)) ^ (2 * pgM g) ∧
      (x v).num.natAbs ≤ (discBase (pgM g)) ^ (2 * pgM g) * (discDenom (pgM g)) ^ (2 * pgM g)) :
    2 * (encList encRat (List.ofFn x)).length + 1 ≤
      pgWitnessPoly.eval (encFinParityGameInst g).length := by
  let M := pgM g
  have hM2 : 2 ≤ M := by simp only [M, pgM]; omega
  let B := discBase M
  let D := discDenom M
  have hB_lt : B < 2 ^ (M + 1) := by
    simpa only [B, discBase_eq_succ] using Nat.lt_two_pow_self (n := M + 1)
  have hM_lt : M < 2 ^ M := Nat.lt_two_pow_self
  have hD_lt : D < 2 ^ (10 * M ^ 2) := by
    have h4 : 4 = 2 ^ 2 := by norm_num
    have hM2_lt : M ^ 2 < 2 ^ (2 * M) := by
      calc M ^ 2 < (2 ^ M) ^ 2 := Nat.pow_lt_pow_left hM_lt (by omega)
        _ = 2 ^ (2 * M) := by rw [← pow_mul, mul_comm]
    have hpow_lt : (M + 1) ^ (2 * M) < 2 ^ (2 * M * (M + 1)) := by
      calc (M + 1) ^ (2 * M) < (2 ^ (M + 1)) ^ (2 * M) :=
            Nat.pow_lt_pow_left hB_lt (by omega)
        _ = 2 ^ (2 * M * (M + 1)) := by rw [← pow_mul, mul_comm]
    have hexp : 2 + 2 * M + (M + 1) + 2 * M * (M + 1) ≤ 10 * M ^ 2 := by nlinarith
    calc
      D = 4 * M ^ 2 * (M + 1) * (M + 1) ^ (2 * M) := rfl
      _ < 2 ^ 2 * 2 ^ (2 * M) * 2 ^ (M + 1) * 2 ^ (2 * M * (M + 1)) := by
        rw [h4]
        exact Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left hM2_lt (by positivity))
            hB_lt) hpow_lt
      _ = 2 ^ (2 + 2 * M + (M + 1) + 2 * M * (M + 1)) := by simp only [pow_add]
      _ ≤ 2 ^ (10 * M ^ 2) := Nat.pow_le_pow_right (by omega) hexp
  have hDpow_lt : D ^ (2 * M) < 2 ^ (20 * M ^ 3) := by
    calc D ^ (2 * M) < (2 ^ (10 * M ^ 2)) ^ (2 * M) := Nat.pow_lt_pow_left hD_lt (by omega)
      _ = 2 ^ (20 * M ^ 3) := by rw [← pow_mul]; congr 1; ring
  have hBD_lt : B ^ (2 * M) * D ^ (2 * M) < 2 ^ (24 * M ^ 3) := by
    have hBp : B ^ (2 * M) < 2 ^ (2 * M * (M + 1)) := by
      calc B ^ (2 * M) < (2 ^ (M + 1)) ^ (2 * M) := Nat.pow_lt_pow_left hB_lt (by omega)
        _ = 2 ^ (2 * M * (M + 1)) := by rw [← pow_mul, mul_comm]
    have hM2_le : M ^ 2 ≤ M ^ 3 := by
      have : M ^ 3 = M ^ 2 * M := by ring
      nlinarith
    have hM_le2 : M ≤ M ^ 2 := by nlinarith
    have hexp : 2 * M * (M + 1) + 20 * M ^ 3 ≤ 24 * M ^ 3 := by nlinarith
    calc B ^ (2 * M) * D ^ (2 * M) < 2 ^ (2 * M * (M + 1)) * 2 ^ (20 * M ^ 3) :=
          Nat.mul_lt_mul_of_lt_of_lt hBp hDpow_lt
      _ = 2 ^ (2 * M * (M + 1) + 20 * M ^ 3) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (24 * M ^ 3) := Nat.pow_le_pow_right (by omega) hexp
  have hszD : (D ^ (2 * M)).size ≤ 20 * M ^ 3 := Nat.size_le.mpr hDpow_lt
  have hszBD : (B ^ (2 * M) * D ^ (2 * M)).size ≤ 24 * M ^ 3 := Nat.size_le.mpr hBD_lt
  have hrat_len : ∀ q ∈ List.ofFn x, 2 * (encRat q).length + 1 ≤ 143 * M ^ 3 := by
    intro q hq
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
    have hq_len := length_encRat_le (x v) (hbounds v).2 (hbounds v).1
    have h1 : (encRat (x v)).length ≤ 68 * M ^ 3 + 3 := by
      dsimp only [M, B, D] at hszD hszBD ⊢
      omega
    have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
    nlinarith
  have hlist_len : (encList encRat (List.ofFn x)).length ≤ 143 * M ^ 4 := by
    rw [length_encList_eq]
    have hsum : ((List.ofFn x).map fun q => 2 * (encRat q).length + 1).sum ≤
        (List.ofFn x).length * (143 * M ^ 3) := by
      have hle : ∀ y ∈ (List.ofFn x).map (fun q => 2 * (encRat q).length + 1), y ≤ 143 * M ^ 3 := by
        intro y hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact hrat_len q hq
      calc
        ((List.ofFn x).map fun q => 2 * (encRat q).length + 1).sum
            ≤ ((List.ofFn x).map fun q => 2 * (encRat q).length + 1).length * (143 * M ^ 3) :=
          List.sum_le_length_nsmul _ _ hle
        _ = (List.ofFn x).length * (143 * M ^ 3) := by simp
    rw [List.length_ofFn] at hsum
    calc
      ((List.ofFn x).map fun q => 2 * (encRat q).length + 1).sum ≤ M * (143 * M ^ 3) := hsum
      _ = 143 * M ^ 4 := by ring
  have hM_le : M ≤ (encFinParityGameInst g).length + 2 := by
    have := pgVertsLen_le_encLen g
    simp only [M, pgM]; omega
  have hpow4 : M ^ 4 ≤ ((encFinParityGameInst g).length + 2) ^ 4 := Nat.pow_le_pow_left hM_le 4
  have heval : pgWitnessPoly.eval (encFinParityGameInst g).length =
      286 * ((encFinParityGameInst g).length + 2) ^ 4 + 1 := by
    simp [pgWitnessPoly]
  rw [heval]
  have h286 := Nat.mul_le_mul_left 286 hpow4
  omega

private theorem pgVerifier_true_iff (wantPos : Bool) (g : FinParityGameInst) (w : List Bool) :
    pgVerifier wantPos (g, w) = true ↔
      ∃ (x : Fin (pgM g) → ℚ) (pad : List Bool),
        w = encPair (encList encRat) encBits (List.ofFn x, pad) ∧
        (∀ b ∈ pad, b = false) ∧
        IsBellmanFixedPoint (compressGame (totalizeGame g.toFinParityGame)) x ∧
        (if wantPos then 0 < x ⟨g.start, by simp only [pgM]; have := g.hstart; omega⟩
         else x ⟨g.start, by simp only [pgM]; have := g.hstart; omega⟩ < 0) := by
  let G' := compressGame (totalizeGame g.toFinParityGame)
  constructor
  · intro hv
    simp only [pgVerifier, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hw_eq, hpad_all⟩, hlen_eq⟩, hbell⟩, hsign⟩ := hv
    set xs := (pgWitnessDecoder.decode w).1.map fun p => Rat.divInt p.1 (p.2 : ℤ)
    set pad := (pgWitnessDecoder.decode w).2
    let x : Fin (pgM g) → ℚ := fun v => xs[v.1]'(hlen_eq.symm ▸ v.2)
    have hxs_eq : xs = List.ofFn x := by
      apply List.ext_getElem (by simp [hlen_eq])
      intro i hi1 _
      simp [x]
    have hgetD : ∀ v : Fin (pgM g), xs.getD v.1 0 = x v := fun v => by
      have hv_lt : v.1 < xs.length := by omega
      rw [list_getD_eq_getElem xs 0 hv_lt]
    refine ⟨x, pad, hxs_eq ▸ hw_eq, fun b hb => by simpa using hpad_all b hb, ?_, ?_⟩
    · intro v
      have hbv := hbell v.1 (List.mem_range.mpr v.2)
      obtain ⟨⟨u, hu_mem, hu_eq⟩, hbound⟩ := hbv
      have hown := pgTotOwner_eq g v
      have hcp := pgCompPrio_eq g v
      have hadj_map := pgTotAdj_eq g v
      rw [hown]
      cases ho : pgTotOwner g v.1 with
      | false =>
        simp only [ho, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
          at hbound ⊢
        constructor
        · intro w' hw'
          have hw'_mem : w'.1 ∈ pgTotAdj g v.1 := by
            rw [← hadj_map]; exact List.mem_map_of_mem hw'
          have hle := hbound w'.1 hw'_mem
          rw [hcp]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM,
            hgetD v, hgetD w'] using hle
        · have hu_lt : u < pgM g := pgTotAdj_lt g v hu_mem
          have hu_adj : (⟨u, hu_lt⟩ : Fin (pgM g)) ∈ G'.adj v := by
            rw [← hadj_map] at hu_mem
            obtain ⟨w', hw', hval⟩ := List.mem_map.mp hu_mem
            have heq : w' = ⟨u, hu_lt⟩ := Fin.ext hval
            exact heq ▸ hw'
          refine ⟨⟨u, hu_lt⟩, hu_adj, ?_⟩
          rw [hcp]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM,
            hgetD v, hgetD ⟨u, hu_lt⟩] using hu_eq
      | true =>
        simp only [ho, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hbound ⊢
        constructor
        · intro w' hw'
          have hw'_mem : w'.1 ∈ pgTotAdj g v.1 := by
            rw [← hadj_map]; exact List.mem_map_of_mem hw'
          have hle := hbound w'.1 hw'_mem
          rw [hcp]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM,
            hgetD v, hgetD w'] using hle
        · have hu_lt : u < pgM g := pgTotAdj_lt g v hu_mem
          have hu_adj : (⟨u, hu_lt⟩ : Fin (pgM g)) ∈ G'.adj v := by
            rw [← hadj_map] at hu_mem
            obtain ⟨w', hw', hval⟩ := List.mem_map.mp hu_mem
            have heq : w' = ⟨u, hu_lt⟩ := Fin.ext hval
            exact heq ▸ hw'
          refine ⟨⟨u, hu_lt⟩, hu_adj, ?_⟩
          rw [hcp]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM,
            hgetD v, hgetD ⟨u, hu_lt⟩] using hu_eq
    · cases wantPos
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign ⊢
        simpa only [hgetD ⟨g.start, by simp only [pgM]; have := g.hstart; omega⟩] using hsign
      · simp only [↓reduceIte, decide_eq_true_eq] at hsign ⊢
        simpa only [hgetD ⟨g.start, by simp only [pgM]; have := g.hstart; omega⟩] using hsign
  · rintro ⟨x, pad, rfl, hpad, hbell, hsign⟩
    have hrt := pgWitness_decode_roundtrip (List.ofFn x) pad
    simp only [pgVerifier, hrt.1, hrt.2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, decide_eq_true_eq, List.length_ofFn]
    have hgetD : ∀ v : Fin (pgM g), (List.ofFn x).getD v.1 0 = x v := fun v => by
      rw [list_getD_eq_getElem _ _ (by simp [v.2]), List.getElem_ofFn]
    refine ⟨⟨⟨⟨trivial, fun b hb => by simp [hpad b hb]⟩, trivial⟩, fun v hv => ?_⟩, ?_⟩
    · have hv' : v < pgM g := List.mem_range.mp hv
      let vf : Fin (pgM g) := ⟨v, hv'⟩
      have hbv := hbell vf
      have hown := pgTotOwner_eq g vf
      have hcp : (compressGame (totalizeGame g.toFinParityGame)).prio vf = pgCompPrio g v :=
        pgCompPrio_eq g vf
      have hadj_map := pgTotAdj_eq g vf
      have hget_v : (List.ofFn x).getD v 0 = x vf := hgetD vf
      rw [hown] at hbv
      change match if pgTotOwner g v = true then Player.one else Player.zero with
        | .zero => _ | .one => _ at hbv
      cases ho : pgTotOwner g v with
      | false =>
        simp only [ho, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
          at hbv ⊢
        obtain ⟨hle, u, hu_adj, hu_eq⟩ := hbv
        refine ⟨⟨u.1, ?_, ?_⟩, fun w hw => ?_⟩
        · rw [← hadj_map]; exact List.mem_map_of_mem hu_adj
        · rw [hcp] at hu_eq
          rw [hget_v, hgetD u]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM] using hu_eq
        · have hw_lt : w < pgM g := pgTotAdj_lt g vf hw
          have hw_adj : (⟨w, hw_lt⟩ : Fin (pgM g)) ∈ G'.adj vf := by
            rw [← hadj_map] at hw
            obtain ⟨w', hw', hval⟩ := List.mem_map.mp hw
            have heq : w' = ⟨w, hw_lt⟩ := Fin.ext hval
            exact heq ▸ hw'
          have hlew := hle ⟨w, hw_lt⟩ hw_adj
          rw [hcp] at hlew
          have hget_w : (List.ofFn x).getD w 0 = x ⟨w, hw_lt⟩ := hgetD ⟨w, hw_lt⟩
          rw [hget_v, hget_w]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM] using hlew
      | true =>
        simp only [ho, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hbv ⊢
        obtain ⟨hle, u, hu_adj, hu_eq⟩ := hbv
        refine ⟨⟨u.1, ?_, ?_⟩, fun w hw => ?_⟩
        · rw [← hadj_map]; exact List.mem_map_of_mem hu_adj
        · rw [hcp] at hu_eq
          rw [hget_v, hgetD u]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM] using hu_eq
        · have hw_lt : w < pgM g := pgTotAdj_lt g vf hw
          have hw_adj : (⟨w, hw_lt⟩ : Fin (pgM g)) ∈ G'.adj vf := by
            rw [← hadj_map] at hw
            obtain ⟨w', hw', hval⟩ := List.mem_map.mp hw
            have heq : w' = ⟨w, hw_lt⟩ := Fin.ext hval
            exact heq ▸ hw'
          have hlew := hle ⟨w, hw_lt⟩ hw_adj
          rw [hcp] at hlew
          have hget_w : (List.ofFn x).getD w 0 = x ⟨w, hw_lt⟩ := hgetD ⟨w, hw_lt⟩
          rw [hget_v, hget_w]
          simpa only [pgOneSubGamma, pgGamma_eq_discGamma, pgWeight_eq_discWeight, pgM] using hlew
    · cases wantPos
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign ⊢
        simpa only [hgetD ⟨g.start, by simp only [pgM]; have := g.hstart; omega⟩] using hsign
      · simp only [↓reduceIte, decide_eq_true_eq] at hsign ⊢
        simpa only [hgetD ⟨g.start, by simp only [pgM]; have := g.hstart; omega⟩] using hsign

private theorem pgVerifier_mem_UP_aux (wantPos : Bool) :
    { g : FinParityGameInst |
        if wantPos then g ∈ finParityGameWin else g ∉ finParityGameWin } ∈
      UP encFinParityGameInst := by
  rw [mem_UP]
  have hle1 : ∀ g : FinParityGameInst,
      acceptCount (pgVerifier wantPos) g
        (pgWitnessPoly.eval (encFinParityGameInst g).length) ≤ 1 := by
    intro g
    rw [acceptCount, Finset.card_le_one]
    intro f₁ hf₁ f₂ hf₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    obtain ⟨x₁, pad₁, hw₁, hpad₁, hb₁, _⟩ := (pgVerifier_true_iff wantPos g _).mp hf₁
    obtain ⟨x₂, pad₂, hw₂, hpad₂, hb₂, _⟩ := (pgVerifier_true_iff wantPos g _).mp hf₂
    have hM1 : 1 ≤ pgM g := by simp only [pgM]; omega
    have hx_eq : x₁ = x₂ := bellmanFixedPoint_unique hM1 _ hb₁ hb₂
    subst hx_eq
    have hlen1 := congrArg List.length hw₁
    have hlen2 := congrArg List.length hw₂
    simp only [List.length_ofFn, length_encPair, encBits_apply] at hlen1 hlen2
    have hpad_len : pad₁.length = pad₂.length := by omega
    have hpad_eq : pad₁ = pad₂ := by
      apply List.ext_getElem hpad_len
      intro i hi1 hi2
      rw [hpad₁ _ (List.getElem_mem hi1), hpad₂ _ (List.getElem_mem hi2)]
    have hof : List.ofFn f₁ = List.ofFn f₂ := by rw [hw₁, hw₂, hpad_eq]
    funext i
    have := congrArg (fun l => l[i.1]?) hof
    simpa [i.2] using this
  refine ⟨pgWitnessPoly, pgVerifier wantPos, cip_pgVerifier wantPos, hle1, fun g => ?_⟩
  have hM1 : 1 ≤ pgM g := by simp only [pgM]; omega
  let G' := compressGame (totalizeGame g.toFinParityGame)
  have htot : ∀ v, G'.adj v ≠ [] := fun v => totalizeGame_adj_ne_nil g.toFinParityGame v
  have hprio : ∀ v, G'.prio v < 2 * pgM g := fun v =>
    compressedPrio_lt (totalizeGame g.toFinParityGame).prio v
  obtain ⟨xstar, ⟨hx_bell, hx_spec⟩, _⟩ := exists_unique_bellmanFixedPoint hM1 G' htot hprio
  have hwin_eq : PlayerWinsOn G'.toParityGame.toGame .zero
        {⟨g.start, by have := g.hstart; omega⟩} ↔
      g ∈ finParityGameWin :=
    (compressGame_wins_iff (totalizeGame g.toFinParityGame) _).trans
      (totalizeGame_wins_iff g.toFinParityGame ⟨g.start, g.hstart⟩)
  have h1_iff : acceptCount (pgVerifier wantPos) g
        (pgWitnessPoly.eval (encFinParityGameInst g).length) = 1 ↔
      ∃ w : List Bool, w.length = pgWitnessPoly.eval (encFinParityGameInst g).length ∧
        pgVerifier wantPos (g, w) = true := by
    have := hle1 g
    rw [← acceptCount_pos_iff]; omega
  rw [h1_iff]
  let v₀ : Fin (pgM g) := ⟨g.start, by simp only [pgM]; have := g.hstart; omega⟩
  constructor
  · intro hmem
    have hlen_le := pgWitness_len_bound g xstar fun v => ⟨(hx_spec v).2.2.1, (hx_spec v).2.2.2⟩
    let pad := List.replicate
      (pgWitnessPoly.eval (encFinParityGameInst g).length -
        (2 * (encList encRat (List.ofFn xstar)).length + 1)) false
    refine ⟨encPair (encList encRat) encBits (List.ofFn xstar, pad), ?_, ?_⟩
    · simp only [length_encPair, pad, List.length_replicate, encBits_apply]
      omega
    · rw [pgVerifier_true_iff]
      refine ⟨xstar, pad, rfl, fun b hb => (List.mem_replicate.mp hb).2, hx_bell, ?_⟩
      cases wantPos
      · simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        exact (hx_spec v₀).2.1.mpr (fun h => hmem (hwin_eq.mp h))
      · simp only [Set.mem_ofPred_eq, ↓reduceIte] at hmem ⊢
        exact (hx_spec v₀).1.mpr (hwin_eq.mpr hmem)
  · rintro ⟨w, _, hvw⟩
    obtain ⟨x, _, _, _, hxb, hsign⟩ := (pgVerifier_true_iff wantPos g w).mp hvw
    have hx_eq : x = xstar := bellmanFixedPoint_unique hM1 G' hxb hx_bell
    subst hx_eq
    cases wantPos
    · simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at hsign ⊢
      exact fun h => (hx_spec v₀).2.1.mp hsign (hwin_eq.mpr h)
    · simp only [Set.mem_ofPred_eq, ↓reduceIte] at hsign ⊢
      exact hwin_eq.mp ((hx_spec v₀).1.mp hsign)

/-- **Jurdziński (1998)**: Finite parity-game solving is in `UP`. -/
theorem finParityGameWin_mem_UP : finParityGameWin ∈ UP encFinParityGameInst := by
  simpa using pgVerifier_mem_UP_aux true

/-- **Jurdziński (1998)**: Finite parity-game solving is in `co-UP`. -/
theorem finParityGameWin_mem_coUP : finParityGameWin ∈ coUP encFinParityGameInst := by
  rw [mem_coUP]
  simpa [Set.compl_def] using pgVerifier_mem_UP_aux false

end Papers.arxiv_1602_00912
