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

public import Papers.arxiv_1602_00912.EmptinessGame
public import Papers.arxiv_1602_00912.EmptinessSyncSPM

import Mathlib.Data.Nat.Bitwise

/-!
# Concrete Integer-Indexed Encoding of the Non-Emptiness Parity Game (Definitions)

Provides a concrete `FinParityGame (empNumVerts A.states.length)` realization `emptinessFinGame A`
of the finite non-emptiness parity game `emptinessGame A.toATA` for every `A : FinATAInst`, using
pure list-and-integer encodings of Piterman–Safra trees (`(parent, deepest)` in base `m + 1`),
active state sets (bitmasks `< 2 ^ n`), and local choices (bitmasks `< 2 ^ (2 * n)`).

Proves exact bisimulation equivalence (`emptinessFinGame_wins_iff`) via
`parityGame_bisim_playerWinsOn` together with the explicit polynomial-exponent bound
`empExpBound_spec` guaranteeing `V * (V + 1) ^ (m + 1) + 1 ≤ 2 ^ empExpBound A`.

## Main definitions

- `empM`, `empNumVerts`, `empInitCode`, `empOwnerIsOne`, `empPrio`, `empAdj`: list-level game
  callbacks for `FinATAInst`.
- `emptinessFinGame`: concrete `FinParityGame (empNumVerts A.states.length)`.
- `empExpBound`: polynomial-in-`|A|` exponent bounding the synchronous SPM iteration budget.

## Main results

- `emptinessFinGame_wins_iff`: Player 0 wins `emptinessFinGame A` from `empInitCode A` iff Player 0
  wins `emptinessGame A.toATA` from `emptinessInit A.toATA`.
- `empExpBound_spec`: `empNumVerts n * (empNumVerts n + 1) ^ (m + 1) + 1 ≤ 2 ^ empExpBound A`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-! ### Part 1: Bitmask and Mixed-Radix List Encodings -/

/-- Decode a bitmask `mask` into its first `n` least-significant bits. -/
@[expose] def empMaskToBoolList (n mask : ℕ) : List Bool :=
  (List.range n).map fun q => mask.testBit q

/-- Encode a list of booleans as a natural number (index `0` = least-significant bit). -/
@[expose] def empBitsToNat (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + b.toNat) 0

theorem empBitsToNat_nil : empBitsToNat [] = 0 := rfl

theorem empBitsToNat_cons (b : Bool) (bs : List Bool) :
    empBitsToNat (b :: bs) = 2 * empBitsToNat bs + b.toNat := by
  simp [empBitsToNat]

theorem empBitsToNat_lt (bs : List Bool) : empBitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [empBitsToNat]
  | cons b bs ih =>
    rw [empBitsToNat_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem empBitsToNat_testBit (bs : List Bool) (i : ℕ) :
    (empBitsToNat bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [empBitsToNat]
  | cons b bs ih =>
    rw [empBitsToNat_cons]
    cases i with
    | zero =>
      cases b <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [show 2 * empBitsToNat bs + b.toNat = Nat.bit b (empBitsToNat bs) by
        cases b <;> simp [Nat.bit]]
      rw [Nat.testBit_bit_succ, ih i]
      rfl

/-- Encode a list of base-`base` digits into a natural number (index `0` = least significant). -/
@[expose] def empDigitsToNat (base : ℕ) (ds : List ℕ) : ℕ :=
  ds.reverse.foldl (fun acc d => acc * base + d) 0

theorem empDigitsToNat_nil (base : ℕ) : empDigitsToNat base [] = 0 := rfl

theorem empDigitsToNat_cons (base d : ℕ) (ds : List ℕ) :
    empDigitsToNat base (d :: ds) = empDigitsToNat base ds * base + d := by
  simp [empDigitsToNat]

theorem empDigitsToNat_lt {base : ℕ} (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < base) : empDigitsToNat base ds < base ^ ds.length := by
  induction ds with
  | nil => simp [empDigitsToNat]
  | cons d ds ih =>
    rw [empDigitsToNat_cons, List.length_cons, Nat.pow_succ]
    have h1 := ih fun x hx => hd x (List.mem_cons_of_mem d hx)
    have h2 := hd d List.mem_cons_self
    have h3 : (empDigitsToNat base ds + 1) * base ≤ base ^ ds.length * base :=
      Nat.mul_le_mul_right base h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

theorem empDigitsToNat_div_mod {base : ℕ} (hpos : 0 < base) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < base) (i : ℕ) :
    (empDigitsToNat base ds / base ^ i) % base = ds.getD i 0 := by
  induction ds generalizing i with
  | nil => simp [empDigitsToNat]
  | cons d ds ih =>
    rw [empDigitsToNat_cons]
    have hd0 := hd d List.mem_cons_self
    have hds := fun x hx => hd x (List.mem_cons_of_mem d hx)
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd0]
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_comm (empDigitsToNat base ds) base,
        Nat.mul_add_div hpos, Nat.div_eq_of_lt hd0, Nat.add_zero]
      exact ih hds i

/-- Find the smallest `u < sz` satisfying `pred u`, or `default` if none exists. -/
@[expose] def empFirstWhere (sz : ℕ) (pred : ℕ → Bool) (default : ℕ) : ℕ :=
  (List.range sz).reverse.foldl (fun acc u => if pred u then u else acc) default

theorem empFirstWhere_eq_find? (sz : ℕ) (pred : ℕ → Bool) (default : ℕ) :
    empFirstWhere sz pred default = ((List.range sz).find? pred).getD default := by
  have hgen : ∀ (l : List ℕ) (d : ℕ),
      l.reverse.foldl (fun acc u => if pred u then u else acc) d = (l.find? pred).getD d := by
    intro l
    induction l with
    | nil => intro d; rfl
    | cons x xs ih =>
      intro d
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.find?_cons]
      rw [ih d]
      cases h : pred x <;> simp
  exact hgen (List.range sz) default

/-- Find the largest `i < len` satisfying `pred i` encoded as `i + 1`, or `0` if none exists. -/
@[expose] def empLastWherePlusOne (len : ℕ) (pred : ℕ → Bool) : ℕ :=
  (List.range len).foldl (fun acc i => if pred i then i + 1 else acc) 0

theorem empLastWherePlusOne_eq_find? (len : ℕ) (pred : ℕ → Bool) :
    empLastWherePlusOne len pred =
      match (List.range len).reverse.find? pred with
      | none => 0
      | some i => i + 1 := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a i => if pred i then i + 1 else a) acc =
        match l.reverse.find? pred with
        | none => acc
        | some i => i + 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro acc; rfl
    | append_singleton xs x ih =>
      intro acc
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.find?_cons]
      cases h : pred x with
      | true => rfl
      | false => simpa using ih acc
  exact hgen (List.range len) 0

/-! ### Part 2: Arena Dimensions and Concrete Game Callbacks -/

/-- Number of bad-branch NBA states `n * (2 * n + 1)`. -/
abbrev empM (n : ℕ) : ℕ := badBranchStates n

/-- Number of raw base-`(m + 1)` tree codes `(m + 1) ^ (2 * m)`. -/
@[expose] def empTBound (n : ℕ) : ℕ := (empM n + 1) ^ (2 * empM n)

/-- Number of active-set bitmasks `2 ^ n`. -/
@[expose] def empSBound (n : ℕ) : ℕ := 2 ^ n

/-- Number of priority values `2 * m + 3`. -/
@[expose] def empPBound (n : ℕ) : ℕ := 2 * empM n + 3

/-- Number of local-choice bitmasks `2 ^ (2 * n)`. -/
@[expose] def empCBound (n : ℕ) : ℕ := 2 ^ (2 * n)

/-- Number of raw Player-0 vertex codes. -/
@[expose] def empP0Count (n : ℕ) : ℕ := empTBound n * empSBound n * empPBound n

/-- Number of raw Player-1 vertex codes. -/
@[expose] def empP1Count (n : ℕ) : ℕ := empTBound n * empSBound n * empCBound n

/-- Total number of vertices in the concrete integer-indexed non-emptiness parity game. -/
@[expose] def empNumVerts (n : ℕ) : ℕ := empP0Count n + empP1Count n

/-- Encode a Player-0 vertex triple `(tCode, sCode, prio)` into `ℕ`. -/
@[expose] def empEncodeP0 (n tCode sCode prio : ℕ) : ℕ :=
  (tCode * empSBound n + sCode) * empPBound n + prio

/-- Encode a Player-1 vertex triple `(tCode, sCode, cCode)` into `ℕ`. -/
@[expose] def empEncodeP1 (n tCode sCode cCode : ℕ) : ℕ :=
  empP0Count n + (tCode * empSBound n + sCode) * empCBound n + cCode

/-- Compressed priority of ATA state `q` in raw state table `st`. -/
@[expose] def empPrioA (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (q : ℕ) : ℕ :=
  let n := st.length
  let pv := (st.getD q (0, 0, 0, 0, 0)).1
  2 * ((List.range n).countP fun u => decide ((st.getD u (0, 0, 0, 0, 0)).1 < pv)) + pv % 2

/-- Local (non-modal) outgoing edges from state `q` under local-choice bitmask `cCode`. -/
@[expose] def empLocalEdge (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode q : ℕ) : List ℕ :=
  let n := st.length
  let ent := st.getD q (0, 0, 0, 0, 0)
  let tag := ent.2.1
  let q1 := ent.2.2.2.1
  let q2 := ent.2.2.2.2
  if tag == 4 then [q1]
  else if tag == 7 then [q1, q2]
  else if tag == 8 then [if cCode.testBit (n + q) then q2 else q1]
  else []

/-- One BFS expansion step for `empReachLocal`. -/
@[expose] def empReachStep (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode : ℕ) (cur : List Bool) :
    List Bool :=
  let n := st.length
  (List.range n).map fun r =>
    cur.getD r false ||
    (List.range n).any fun q => cur.getD q false && (empLocalEdge st cCode q).any (· == r)

/-- Boolean reachability vector of all states locally reachable from bitmask `sCode`. -/
@[expose] def empReachLocal (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode sCode : ℕ) : List Bool :=
  (empReachStep st cCode)^[st.length] (empMaskToBoolList st.length sCode)

/-- One BFS expansion step for `empCanReachLe` restricted to states with `empPrioA ≤ p`. -/
@[expose] def empCanReachLeStep (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p : ℕ) (cur : List Bool) :
    List Bool :=
  let n := st.length
  (List.range n).map fun r =>
    cur.getD r false ||
    (decide (empPrioA st r ≤ p) &&
      (List.range n).any fun q => cur.getD q false && (empLocalEdge st cCode q).any (· == r))

/-- Boolean vector of all states reachable from `q` via local paths of priority `≤ p`. -/
@[expose] def empCanReachLe (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p q : ℕ) : List Bool :=
  let n := st.length
  let init := (List.range n).map fun r => decide (r = q ∧ empPrioA st q ≤ p)
  (empCanReachLeStep st cCode p)^[n] init

/-- Non-empty (`≥ 1`-step) local reachability from `q` to `r` via priority `≤ p`. -/
@[expose] def empCanReachPosLe (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p q r : ℕ) : Bool :=
  decide (empPrioA st q ≤ p) &&
    (empLocalEdge st cCode q).any fun u => (empCanReachLe st cCode p u).getD r false

/-- Local reachability from `q` to `r` with maximum priority equal to `p`. -/
@[expose] def empCanReachEq (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p q r : ℕ) : Bool :=
  (List.range st.length).any fun y =>
    decide (empPrioA st y = p) &&
    (empCanReachLe st cCode p q).getD y false &&
    (empCanReachLe st cCode p y).getD r false

/-- List-level admissibility test for local-choice bitmask `cCode` at active bitmask `sCode`. -/
@[expose] def empIsValidLocal (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (sCode cCode : ℕ) : Bool :=
  let n := st.length
  let reach := empReachLocal st cCode sCode
  (List.range n).all (fun q₁ =>
    let e₁ := st.getD q₁ (0, 0, 0, 0, 0)
    (List.range n).all fun q₂ =>
      let e₂ := st.getD q₂ (0, 0, 0, 0, 0)
      if (e₁.2.1 == 2 || e₁.2.1 == 3) && (e₂.2.1 == 2 || e₂.2.1 == 3) &&
          decide (e₁.2.2.1 = e₂.2.2.1) then
        cCode.testBit q₁ == cCode.testBit q₂
      else true) &&
  (List.range n).all fun q =>
    if reach.getD q false then
      let tag := (st.getD q (0, 0, 0, 0, 0)).2.1
      let litOk :=
        if tag == 0 then false
        else if tag == 2 then cCode.testBit q
        else if tag == 3 then !(cCode.testBit q)
        else true
      let pq := empPrioA st q
      litOk && (if pq % 2 == 1 then !(empCanReachPosLe st cCode pq q q) else true)
    else true

/-- Next active-state bitmask at the child world witnessing diamond `d`. -/
@[expose] def empNextActive (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode sCode d : ℕ) : ℕ :=
  let n := st.length
  let reach := empReachLocal st cCode sCode
  let dEnt := st.getD d (0, 0, 0, 0, 0)
  let bs := (List.range n).map fun q' =>
    (dEnt.2.1 == 6 && dEnt.2.2.2.1 == q') ||
    (List.range n).any fun b =>
      reach.getD b false &&
      let bEnt := st.getD b (0, 0, 0, 0, 0)
      bEnt.2.1 == 5 && bEnt.2.2.2.1 == q'
  empBitsToNat bs

/-- List-level single-step transition of `badBranchNBA`. -/
@[expose] def empBadBranchStep (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode d s s' : ℕ) : Bool :=
  let n := st.length
  let q := s / (2 * n + 1)
  let mode := s % (2 * n + 1)
  let q' := s' / (2 * n + 1)
  let mode' := s' % (2 * n + 1)
  let dEnt := st.getD d (0, 0, 0, 0, 0)
  (List.range n).any fun x =>
    let xEnt := st.getD x (0, 0, 0, 0, 0)
    ((x == d && dEnt.2.1 == 6 && dEnt.2.2.2.1 == q') ||
      (xEnt.2.1 == 5 && xEnt.2.2.2.1 == q')) &&
    (List.range (2 * n)).any fun p =>
      empCanReachEq st cCode p q x &&
      if mode == 0 then
        decide (mode' = 0 ∨ (0 < mode' ∧ mode' % 2 = 1))
      else
        let k := (mode - 1) / 2
        decide (p ≤ 2 * k + 1 ∧ mode' = if p = 2 * k + 1 then 2 * k + 2 else 2 * k + 1)

/-- One ancestor-climbing step used by `empIsAnc` (`cur = 0` = stopped, `cur = x + 1` = node `x`).
-/
@[expose] def empIsAncStep (par : List ℕ) (u : ℕ) (st : Bool × ℕ) : Bool × ℕ :=
  if st.1 then (true, 0)
  else if st.2 == 0 then (false, 0)
  else if st.2 - 1 == u then (true, 0)
  else (false, par.getD (st.2 - 1) 0)

/-- Decide whether node `u` is an ancestor-or-equal of node `v` in `par` within `m` parent hops. -/
@[expose] def empIsAnc (par : List ℕ) (m u v : ℕ) : Bool :=
  ((empIsAncStep par u)^[m + 1] (false, v + 1)).1

/-- Compute row `w` of `mergeLab` given previously computed rows `acc` (length `w`). -/
@[expose] def empMergeRow (m sz : ℕ) (rawPar : List ℕ) (rawLab acc : List (List Bool)) (w : ℕ) :
    List Bool :=
  let pCode := rawPar.getD w 0
  if pCode == 0 then
    if decide (w < sz) then rawLab.getD w (List.replicate m false)
    else List.replicate m false
  else
    let p := pCode - 1
    let rowW := rawLab.getD w (List.replicate m false)
    let rowP := acc.getD p (List.replicate m false)
    (List.range m).map fun q =>
      rowW.getD q false && rowP.getD q false &&
      !((List.range w).any fun w' =>
        rawPar.getD w' 0 == pCode && (acc.getD w' (List.replicate m false)).getD q false)

/-- Compute `isAlive u` given previously computed prefix `acc` (length `u`). -/
@[expose] def empAliveStep (sz : ℕ) (rawPar : List ℕ) (mergeLab : List (List Bool))
    (greenList acc : List Bool) (u : ℕ) : Bool :=
  if decide (u < 2 * sz) then
    let ne := (mergeLab.getD u []).any id
    let pCode := rawPar.getD u 0
    if pCode == 0 then decide (u < sz) && ne
    else
      let p := pCode - 1
      acc.getD p false && !(greenList.getD p false) && ne
  else false

/-- List-level Piterman transition returning `(nextTreeCode, minPrio)`. -/
@[expose] def empPitermanStep (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode d tCode : ℕ) : ℕ × ℕ :=
  let n := st.length
  let m := empM n
  let base := m + 1
  let par : List ℕ := (List.range m).map fun i => (tCode / base ^ i) % base
  let deep : List ℕ := (List.range m).map fun i => (tCode / base ^ (m + i)) % base
  let labelTab : List (List Bool) :=
    (List.range m).map fun v =>
      (List.range m).map fun q =>
        let dq := deep.getD q 0
        !(dq == 0) && empIsAnc par m v (dq - 1)
  let sz : ℕ := (List.range m).countP fun v => (labelTab.getD v []).any id
  let rawPar : List ℕ :=
    (List.range (2 * m)).map fun w =>
      if decide (w < sz) then par.getD w 0
      else if decide (w < 2 * sz) then (w - sz) + 1
      else 0
  let stepMat : List (List Bool) :=
    (List.range m).map fun q =>
      (List.range m).map fun q' => empBadBranchStep st cCode d q q'
  let rawLab : List (List Bool) :=
    (List.range (2 * m)).map fun w =>
      if decide (w < sz) then
        let row := labelTab.getD w []
        (List.range m).map fun q' =>
          (List.range m).any fun q => row.getD q false && (stepMat.getD q []).getD q' false
      else if decide (w < 2 * sz) then
        let row := labelTab.getD (w - sz) []
        (List.range m).map fun q' =>
          let mode' := q' % (2 * n + 1)
          decide (0 < mode' ∧ mode' % 2 = 0) &&
            (List.range m).any fun q => row.getD q false && (stepMat.getD q []).getD q' false
      else List.replicate m false
  let mergeLab : List (List Bool) :=
    (List.range (2 * m)).foldl (fun acc w => acc ++ [empMergeRow m sz rawPar rawLab acc w]) []
  let greenList : List Bool :=
    (List.range (2 * m)).map fun u =>
      let rowU := mergeLab.getD u []
      rowU.any id &&
      (List.range m).all fun q =>
        !(rowU.getD q false) ||
        (List.range (2 * m)).any fun w =>
          rawPar.getD w 0 == u + 1 && (mergeLab.getD w []).getD q false
  let aliveList : List Bool :=
    (List.range (2 * m)).foldl
      (fun acc u => acc ++ [empAliveStep sz rawPar mergeLab greenList acc u]) []
  let surv : List ℕ := (List.range (2 * m)).filter fun u => aliveList.getD u false
  let survLen : ℕ := min surv.length m
  let newPar : List ℕ :=
    (List.range m).map fun i =>
      if decide (i < survLen) then
        let pCode := rawPar.getD (surv.getD i 0) 0
        if pCode == 0 then 0
        else empLastWherePlusOne survLen fun j => surv.getD j 0 == pCode - 1
      else 0
  let newDeep : List ℕ :=
    (List.range m).map fun q =>
      empLastWherePlusOne survLen fun i => (mergeLab.getD (surv.getD i 0) []).getD q false
  let tCode' := empDigitsToNat base (newPar ++ newDeep)
  let eIdx := empFirstWhere sz (fun u => aliveList.getD u false && greenList.getD u false) m
  let fIdx := empFirstWhere sz (fun u => !(aliveList.getD u false)) m
  let minPrio :=
    if sz == 0 then 1
    else min (2 * fIdx + 1) (min (2 * eIdx + 2) (2 * m + 1))
  (tCode', minPrio)

/-- Initial Piterman tree code for singleton `{init * (2 * n + 1)}`. -/
@[expose] def empInitTreeCode (n init : ℕ) : ℕ :=
  (empM n + 1) ^ (empM n + init * (2 * n + 1))

/-- Initial vertex code of the concrete non-emptiness parity game for `A : FinATAInst`. -/
@[expose] def empInitCode (A : FinATAInst) : ℕ :=
  empEncodeP0 A.states.length (empInitTreeCode A.states.length A.init) (2 ^ A.init) 0

/-- Owner callback (`true` = Player 1, `false` = Player 0) on vertex index `v`. -/
@[expose] def empOwnerIsOne (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (v : ℕ) : Bool :=
  decide (empP0Count st.length ≤ v)

/-- Priority callback on vertex index `v`. -/
@[expose] def empPrio (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  if decide (v < empP0Count st.length) then v % empPBound st.length else 0

/-- Adjacency-list callback on vertex index `v` with explicit unary `cBound` (`= empCBound n` when
solving). -/
@[expose] def empAdj (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cBound v : ℕ) : List ℕ :=
  let n := st.length
  let p0c := empP0Count n
  let sB := empSBound n
  let pB := empPBound n
  let cB := empCBound n
  if decide (v < p0c) then
    let qv := v / pB
    let sCode := qv % sB
    let tCode := qv / sB
    ((List.range cBound).filter fun cCode => empIsValidLocal st sCode cCode).map fun cCode =>
      empEncodeP1 n tCode sCode cCode
  else
    let r := v - p0c
    let cCode := r % cB
    let qr := r / cB
    let sCode := qr % sB
    let tCode := qr / sB
    let reach := empReachLocal st cCode sCode
    ((List.range n).filter fun d =>
      reach.getD d false && (st.getD d (0, 0, 0, 0, 0)).2.1 == 6).map fun d =>
      let res := empPitermanStep st cCode d tCode
      let sCode' := empNextActive st cCode sCode d
      empEncodeP0 n res.1 sCode' (2 * empM n + 3 - res.2)

/-! ### Part 3: Bounds and Semantic Equivalence Proofs -/

theorem empTBound_pos (n : ℕ) : 0 < empTBound n :=
  Nat.pow_pos (Nat.succ_pos _)

theorem empSBound_pos (n : ℕ) : 0 < empSBound n :=
  Nat.pow_pos (by omega)

theorem empPBound_pos (n : ℕ) : 0 < empPBound n := by
  unfold empPBound; omega

theorem empCBound_pos (n : ℕ) : 0 < empCBound n :=
  Nat.pow_pos (by omega)

theorem empEncodeP0_lt {n tCode sCode prio : ℕ}
    (ht : tCode < empTBound n) (hs : sCode < empSBound n) (hp : prio < empPBound n) :
    empEncodeP0 n tCode sCode prio < empP0Count n := by
  unfold empEncodeP0 empP0Count
  have h1 : tCode * empSBound n + sCode < empTBound n * empSBound n := by
    have := Nat.mul_le_mul_right (empSBound n) (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_right (empPBound n) (Nat.succ_le_of_lt h1)
  rw [Nat.succ_mul] at h2; omega

theorem empEncodeP1_lt {n tCode sCode cCode : ℕ}
    (ht : tCode < empTBound n) (hs : sCode < empSBound n) (hc : cCode < empCBound n) :
    empEncodeP1 n tCode sCode cCode < empNumVerts n := by
  unfold empEncodeP1 empNumVerts empP1Count
  have h1 : tCode * empSBound n + sCode < empTBound n * empSBound n := by
    have := Nat.mul_le_mul_right (empSBound n) (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_right (empCBound n) (Nat.succ_le_of_lt h1)
  rw [Nat.succ_mul] at h2; omega

theorem empEncodeP0_decode {n tCode sCode prio : ℕ}
    (hs : sCode < empSBound n) (hp : prio < empPBound n) :
    empEncodeP0 n tCode sCode prio % empPBound n = prio ∧
    (empEncodeP0 n tCode sCode prio / empPBound n) % empSBound n = sCode ∧
    (empEncodeP0 n tCode sCode prio / empPBound n) / empSBound n = tCode := by
  unfold empEncodeP0
  have hpB := empPBound_pos n
  have hsB := empSBound_pos n
  have hdiv : ((tCode * empSBound n + sCode) * empPBound n + prio) / empPBound n =
      tCode * empSBound n + sCode := by
    rw [Nat.mul_comm _ (empPBound n), Nat.mul_add_div hpB, Nat.div_eq_of_lt hp, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm _ (empPBound n), Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  · rw [hdiv, Nat.mul_comm tCode (empSBound n), Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  · rw [hdiv, Nat.mul_comm tCode (empSBound n), Nat.mul_add_div hsB, Nat.div_eq_of_lt hs,
      Nat.add_zero]

theorem empEncodeP1_decode {n tCode sCode cCode : ℕ}
    (hs : sCode < empSBound n) (hc : cCode < empCBound n) :
    (empEncodeP1 n tCode sCode cCode - empP0Count n) % empCBound n = cCode ∧
    ((empEncodeP1 n tCode sCode cCode - empP0Count n) / empCBound n) % empSBound n = sCode ∧
    ((empEncodeP1 n tCode sCode cCode - empP0Count n) / empCBound n) / empSBound n = tCode := by
  unfold empEncodeP1
  have hcB := empCBound_pos n
  have hsB := empSBound_pos n
  have hsub : empP0Count n + (tCode * empSBound n + sCode) * empCBound n + cCode - empP0Count n =
      (tCode * empSBound n + sCode) * empCBound n + cCode := by omega
  rw [hsub]
  have hdiv : ((tCode * empSBound n + sCode) * empCBound n + cCode) / empCBound n =
      tCode * empSBound n + sCode := by
    rw [Nat.mul_comm _ (empCBound n), Nat.mul_add_div hcB, Nat.div_eq_of_lt hc, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm _ (empCBound n), Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  · rw [hdiv, Nat.mul_comm tCode (empSBound n), Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  · rw [hdiv, Nat.mul_comm tCode (empSBound n), Nat.mul_add_div hsB, Nat.div_eq_of_lt hs,
      Nat.add_zero]

theorem empLastWherePlusOne_le (len : ℕ) (pred : ℕ → Bool) :
    empLastWherePlusOne len pred ≤ len := by
  rw [empLastWherePlusOne_eq_find?]
  cases hf : (List.range len).reverse.find? pred with
  | none => exact Nat.zero_le _
  | some i =>
    have hmem := List.mem_of_find?_eq_some hf
    rw [List.mem_reverse, List.mem_range] at hmem
    exact Nat.succ_le_of_lt hmem

private theorem ite_lt_of_lt {p : Prop} [Decidable p] {a b c : ℕ}
    (ha : a < c) (hb : b < c) : (if p then a else b) < c := by
  by_cases hp : p <;> simp [hp, ha, hb]

private theorem ite_le_of_le {p : Prop} [Decidable p] {a b c : ℕ}
    (ha : a ≤ c) (hb : b ≤ c) : (if p then a else b) ≤ c := by
  by_cases hp : p <;> simp [hp, ha, hb]

private theorem le_ite_of_le {p : Prop} [Decidable p] {a b c : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ (if p then a else b) := by
  by_cases hp : p <;> simp [hp, ha, hb]

theorem empPitermanStep_bounds (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode d tCode : ℕ) :
    (empPitermanStep st cCode d tCode).1 < empTBound st.length ∧
    1 ≤ (empPitermanStep st cCode d tCode).2 ∧
    (empPitermanStep st cCode d tCode).2 ≤ 2 * empM st.length + 1 := by
  unfold empPitermanStep empTBound
  dsimp only
  set m := empM st.length
  refine ⟨?_, ?_, ?_⟩
  · refine (empDigitsToNat_lt _ ?_).trans_eq ?_
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨i, _, rfl⟩ := h1
        exact ite_lt_of_lt
          (ite_lt_of_lt (Nat.succ_pos m)
            (Nat.lt_succ_of_le ((empLastWherePlusOne_le _ _).trans (Nat.min_le_right _ _))))
          (Nat.succ_pos m)
      · rw [List.mem_map] at h2
        obtain ⟨q, _, rfl⟩ := h2
        exact Nat.lt_succ_of_le ((empLastWherePlusOne_le _ _).trans (Nat.min_le_right _ _))
    · congr 1
      simp only [List.length_append, List.length_map, List.length_range]
      omega
  · exact le_ite_of_le le_rfl (le_min (Nat.succ_le_succ (Nat.zero_le _))
      (le_min (by omega) (by omega)))
  · exact ite_le_of_le (by omega) ((min_le_right _ _).trans (min_le_right _ _))

theorem empNextActive_lt (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode sCode d : ℕ) :
    empNextActive st cCode sCode d < empSBound st.length := by
  unfold empNextActive empSBound
  simpa using empBitsToNat_lt ((List.range st.length).map _)

theorem empAdj_mem_lt (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) {cBound v u : ℕ}
    (hcB : cBound ≤ empCBound st.length)
    (hu : u ∈ empAdj st cBound v) : u < empNumVerts st.length := by
  unfold empAdj at hu
  dsimp only at hu
  split_ifs at hu with h0
  · rw [List.mem_map] at hu
    obtain ⟨cCode, hcMem, rfl⟩ := hu
    rw [List.mem_filter, List.mem_range] at hcMem
    have hqv : v / empPBound st.length < empTBound st.length * empSBound st.length :=
      (Nat.div_lt_iff_lt_mul (empPBound_pos st.length)).mpr (by
        simpa [empP0Count, Nat.mul_assoc] using h0)
    have ht : (v / empPBound st.length) / empSBound st.length < empTBound st.length :=
      (Nat.div_lt_iff_lt_mul (empSBound_pos st.length)).mpr hqv
    exact empEncodeP1_lt ht (Nat.mod_lt _ (empSBound_pos st.length)) (lt_of_lt_of_le hcMem.1 hcB)
  · rw [List.mem_map] at hu
    obtain ⟨d, _, rfl⟩ := hu
    have hres := empPitermanStep_bounds st
      ((v - empP0Count st.length) % empCBound st.length) d
      (((v - empP0Count st.length) / empCBound st.length) / empSBound st.length)
    have hs := empNextActive_lt st
      ((v - empP0Count st.length) % empCBound st.length)
      (((v - empP0Count st.length) / empCBound st.length) % empSBound st.length) d
    have hp : 2 * empM st.length + 3 -
        (empPitermanStep st ((v - empP0Count st.length) % empCBound st.length) d
          (((v - empP0Count st.length) / empCBound st.length) / empSBound st.length)).2 <
        empPBound st.length := by
      unfold empPBound; omega
    exact (empEncodeP0_lt hres.1 hs hp).trans_le (Nat.le_add_right _ _)

/-- Concrete `FinParityGame` realization of `emptinessGame A.toATA`. -/
@[expose, simps] def emptinessFinGame (A : FinATAInst) :
    FinParityGame (empNumVerts A.states.length) where
  owner v := if empOwnerIsOne A.states v.1 then .one else .zero
  prio v := empPrio A.states v.1
  adj v := (empAdj A.states (empCBound A.states.length) v.1).pmap
    (fun u hu => ⟨u, hu⟩) (fun _ hu => empAdj_mem_lt A.states le_rfl hu)

theorem emptinessFinGame_prio_le (A : FinATAInst) (v : Fin (empNumVerts A.states.length)) :
    (emptinessFinGame A).prio v ≤ 2 * empM A.states.length + 2 := by
  simp only [emptinessFinGame, empPrio]
  split_ifs
  · have hlt := Nat.mod_lt v.1 (empPBound_pos A.states.length)
    unfold empPBound at hlt ⊢; omega
  · omega

/-! ### Part 4: Semantic Encoders and Bisimulation with `emptinessGame A.toATA` -/

/-- Encode `S : Finset (Fin n)` into a bitmask `< 2 ^ n`. -/
@[expose] def empEncodeFinset {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  empBitsToNat ((List.finRange n).map fun q => decide (q ∈ S))

/-- Decode a bitmask `sCode` into a `Finset (Fin n)`. -/
@[expose] def empDecodeFinset (n sCode : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun q : Fin n => sCode.testBit q.1 = true

/-- Encode `c : LocalChoice n` into a bitmask `< 2 ^ (2 * n)`. -/
@[expose] def empEncodeChoice {n : ℕ} (c : LocalChoice n) : ℕ :=
  empBitsToNat (((List.finRange n).map c.1) ++ ((List.finRange n).map c.2))

/-- Decode a bitmask `cCode` into `LocalChoice n`. -/
@[expose] def empDecodeChoice (n cCode : ℕ) : LocalChoice n :=
  (fun q => cCode.testBit q.1, fun q => cCode.testBit (n + q.1))

/-- Encode `T : PTree m` into a base-`(m + 1)` integer `< (m + 1) ^ (2 * m)`. -/
@[expose] def empEncodeTree {m : ℕ} (T : PTree m) : ℕ :=
  let par := (List.finRange m).map fun v => match T.parent v with | none => 0 | some u => u.1 + 1
  let deep := (List.finRange m).map fun q => match T.deepest q with | none => 0 | some v => v.1 + 1
  empDigitsToNat (m + 1) (par ++ deep)

theorem empEncodeFinset_lt {n : ℕ} (S : Finset (Fin n)) :
    empEncodeFinset S < empSBound n := by
  simpa [empEncodeFinset, empSBound] using
    empBitsToNat_lt ((List.finRange n).map fun q => decide (q ∈ S))

theorem empDecodeFinset_encodeFinset {n : ℕ} (S : Finset (Fin n)) :
    empDecodeFinset n (empEncodeFinset S) = S := by
  ext q
  simp only [empDecodeFinset, Finset.mem_filter, Finset.mem_univ, true_and, empEncodeFinset,
    empBitsToNat_testBit]
  have hlt : q.1 < ((List.finRange n).map fun q => decide (q ∈ S)).length := by simp
  rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp

theorem empEncodeChoice_lt {n : ℕ} (c : LocalChoice n) :
    empEncodeChoice c < empCBound n := by
  have h := empBitsToNat_lt (((List.finRange n).map c.1) ++ ((List.finRange n).map c.2))
  simpa [empEncodeChoice, empCBound, two_mul] using h

theorem empDecodeChoice_encodeChoice {n : ℕ} (c : LocalChoice n) :
    empDecodeChoice n (empEncodeChoice c) = c := by
  ext q
  · simp only [empDecodeChoice, empEncodeChoice, empBitsToNat_testBit]
    have hlt : q.1 < (((List.finRange n).map c.1) ++ ((List.finRange n).map c.2)).length := by
      simp; omega
    rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_left (by simp)]
    simp
  · simp only [empDecodeChoice, empEncodeChoice, empBitsToNat_testBit]
    have hlt : n + q.1 < (((List.finRange n).map c.1) ++ ((List.finRange n).map c.2)).length := by
      simp
    rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_right (by simp)]
    simp

theorem empEncodeChoice_decodeChoice {n cCode : ℕ} (hc : cCode < empCBound n) :
    empEncodeChoice (empDecodeChoice n cCode) = cCode := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [empEncodeChoice, empBitsToNat_testBit]
  by_cases hi1 : i < n
  · have hlt : i < (((List.finRange n).map (empDecodeChoice n cCode).1) ++
        ((List.finRange n).map (empDecodeChoice n cCode).2)).length := by simp; omega
    rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_left (by simp [hi1])]
    simp [empDecodeChoice]
  · by_cases hi2 : i < 2 * n
    · have hlt : i < (((List.finRange n).map (empDecodeChoice n cCode).1) ++
          ((List.finRange n).map (empDecodeChoice n cCode).2)).length := by simp; omega
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
        empDecodeChoice, Fin.val_cast]
      congr 1; omega
    · have hge : (((List.finRange n).map (empDecodeChoice n cCode).1) ++
          ((List.finRange n).map (empDecodeChoice n cCode).2)).length ≤ i := by simp; omega
      rw [List.getD, List.getElem?_eq_none hge, Option.getD_none]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega)
        (by omega)))).symm

theorem empEncodeTree_lt {m : ℕ} (T : PTree m) :
    empEncodeTree T < (m + 1) ^ (2 * m) := by
  unfold empEncodeTree
  dsimp only
  refine (empDigitsToNat_lt _ ?_).trans_eq ?_
  · intro d hd
    rw [List.mem_append] at hd
    rcases hd with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨v, _, rfl⟩ := h1
      cases T.parent v with
      | none => exact Nat.succ_pos m
      | some u => exact Nat.succ_lt_succ u.2
    · rw [List.mem_map] at h2; obtain ⟨q, _, rfl⟩ := h2
      cases T.deepest q with
      | none => exact Nat.succ_pos m
      | some v => exact Nat.succ_lt_succ v.2
  · congr 1
    simp only [List.length_append, List.length_map, List.length_finRange]
    omega

theorem empEncodeTree_par_digit {m : ℕ} (T : PTree m) (v : Fin m) :
    (empEncodeTree T / (m + 1) ^ v.1) % (m + 1) =
      match T.parent v with | none => 0 | some u => u.1 + 1 := by
  unfold empEncodeTree
  dsimp only
  rw [empDigitsToNat_div_mod (Nat.succ_pos m)]
  · let par := (List.finRange m).map fun w =>
      match T.parent w with | none => 0 | some u => u.1 + 1
    let deep := (List.finRange m).map fun q =>
      match T.deepest q with | none => 0 | some w => w.1 + 1
    change (par ++ deep).getD v.1 0 = _
    have hlt : v.1 < (par ++ deep).length := by simp [par, deep]; omega
    rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_left (by simp [par])]
    simp [par]
  · intro d hd; rw [List.mem_append] at hd
    rcases hd with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨w, _, rfl⟩ := h1
      cases T.parent w with
      | none => exact Nat.succ_pos m
      | some u => exact Nat.succ_lt_succ u.2
    · rw [List.mem_map] at h2; obtain ⟨q, _, rfl⟩ := h2
      cases T.deepest q with
      | none => exact Nat.succ_pos m
      | some u => exact Nat.succ_lt_succ u.2

theorem empEncodeTree_deep_digit {m : ℕ} (T : PTree m) (q : Fin m) :
    (empEncodeTree T / (m + 1) ^ (m + q.1)) % (m + 1) =
      match T.deepest q with | none => 0 | some v => v.1 + 1 := by
  unfold empEncodeTree
  dsimp only
  rw [empDigitsToNat_div_mod (Nat.succ_pos m)]
  · let par := (List.finRange m).map fun w =>
      match T.parent w with | none => 0 | some u => u.1 + 1
    let deep := (List.finRange m).map fun r =>
      match T.deepest r with | none => 0 | some w => w.1 + 1
    change (par ++ deep).getD (m + q.1) 0 = _
    have hlt : m + q.1 < (par ++ deep).length := by simp [par, deep]
    rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_right (by simp [par])]
    simp [par, deep]
  · intro d hd; rw [List.mem_append] at hd
    rcases hd with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨w, _, rfl⟩ := h1
      cases T.parent w with
      | none => exact Nat.succ_pos m
      | some u => exact Nat.succ_lt_succ u.2
    · rw [List.mem_map] at h2; obtain ⟨r, _, rfl⟩ := h2
      cases T.deepest r with
      | none => exact Nat.succ_pos m
      | some u => exact Nat.succ_lt_succ u.2

/-- Embedding of `EmptinessVert n` into `Fin (empNumVerts n)`. -/
@[expose] def empEncodeVert {n : ℕ} : EmptinessVert n → Fin (empNumVerts n)
  | .p0 T S prio =>
      ⟨empEncodeP0 n (empEncodeTree T) (empEncodeFinset S) prio.1,
        (empEncodeP0_lt (empEncodeTree_lt T) (empEncodeFinset_lt S) prio.2).trans_le
          (Nat.le_add_right _ _)⟩
  | .p1 T S c =>
      ⟨empEncodeP1 n (empEncodeTree T) (empEncodeFinset S) (empEncodeChoice c),
        empEncodeP1_lt (empEncodeTree_lt T) (empEncodeFinset_lt S) (empEncodeChoice_lt c)⟩

@[simp] theorem empEncodeVert_p0_val {n : ℕ} (T : PTree (badBranchStates n))
    (S : Finset (Fin n)) (prio : Fin (2 * badBranchStates n + 3)) :
    (empEncodeVert (.p0 T S prio)).1 =
      empEncodeP0 n (empEncodeTree T) (empEncodeFinset S) prio.1 := rfl

@[simp] theorem empEncodeVert_p1_val {n : ℕ} (T : PTree (badBranchStates n))
    (S : Finset (Fin n)) (c : LocalChoice n) :
    (empEncodeVert (.p1 T S c)).1 =
      empEncodeP1 n (empEncodeTree T) (empEncodeFinset S) (empEncodeChoice c) := rfl

theorem empInitCode_eq (A : FinATAInst) :
    (empEncodeVert (emptinessInit A.toATA)).1 = empInitCode A := by
  simp only [empEncodeVert, emptinessInit_eq, empInitCode]
  congr 1
  · -- Tree code of `PTree.ofInit {encodeBadState A.init 0}` equals `empInitTreeCode`!
    set n := A.states.length
    set m := badBranchStates n
    set q₀ : Fin m := encodeBadState ⟨A.init, A.hinit⟩ ⟨0, by omega⟩
    have hq₀_val : q₀.1 = A.init * (2 * n + 1) := by simp [q₀, encodeBadState_val]
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) q₀.2
    have hpar_zero : ∀ v : Fin m, (PTree.ofInit (badBranchNBA A.toATA).init).parent v = none := by
      intro v
      exact PTree.ofInit_parent _ v
    have hdeep_eq : ∀ q : Fin m, (PTree.ofInit (badBranchNBA A.toATA).init).deepest q =
        if q = q₀ then some ⟨0, hm_pos⟩ else none := by
      intro q
      have hlab : ∀ v : Fin m, q ∈ (PTree.ofInit (badBranchNBA A.toATA).init).label v ↔
          v.1 = 0 ∧ q = q₀ := fun v => by
        simp only [PTree.ofInit_label, badBranchNBA_init, Finset.singleton_nonempty, true_and]
        split_ifs with hv0
        · simp only [hv0, true_and, Finset.mem_singleton, q₀]
          have hinit : A.toATA.init = ⟨A.init, A.hinit⟩ := rfl
          rw [hinit]
        · simp only [hv0, false_and, iff_false]; exact Finset.notMem_empty _
      rw [PTree.deepest_eq_find]
      by_cases hqq : q = q₀
      · subst hqq
        have hmem : ⟨0, hm_pos⟩ ∈ (List.finRange m).reverse := by simp
        cases hf : (List.finRange m).reverse.find? (fun v =>
            decide (q₀ ∈ (PTree.ofInit (badBranchNBA A.toATA).init).label v)) with
        | none =>
          have := List.find?_eq_none.mp hf ⟨0, hm_pos⟩ hmem
          simp only [decide_eq_true_eq, hlab, true_and, not_true_eq_false] at this
        | some v =>
          have hv := List.find?_some hf
          simp only [decide_eq_true_eq, hlab] at hv
          simp only [↓reduceIte]
          exact congrArg some (Fin.ext hv.1)
      · simp only [hqq, ↓reduceIte]
        apply List.find?_eq_none.mpr
        intro v _
        simp only [decide_eq_true_eq, hlab, hqq, and_false, not_false_eq_true]
    unfold empEncodeTree empInitTreeCode
    dsimp only
    have hlist :
        ((List.finRange m).map fun v =>
            match (PTree.ofInit (badBranchNBA A.toATA).init).parent v with
            | none => 0 | some u => u.1 + 1) ++
        ((List.finRange m).map fun q =>
            match (PTree.ofInit (badBranchNBA A.toATA).init).deepest q with
            | none => 0 | some v => v.1 + 1) =
        (List.range (2 * m)).map fun i => if i = m + q₀.1 then 1 else 0 := by
      apply List.ext_getElem (by
        simp only [List.length_append, List.length_map, List.length_finRange, List.length_range]
        omega)
      intro i hi1 hi2
      simp only [List.length_append, List.length_map, List.length_finRange] at hi1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hi : i < m
      · rw [List.getElem_append_left (by simp [hi])]
        simp only [List.getElem_map, hpar_zero]
        have : i ≠ m + q₀.1 := by omega
        simp [this]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
          hdeep_eq]
        by_cases heq : i = m + q₀.1
        · simp [heq]
        · have hfq : (⟨i - m, by omega⟩ : Fin m) ≠ q₀ := fun h => heq (by
            have := congrArg Fin.val h; dsimp at this; omega)
          simp [heq, hfq]
    have hsingle : ∀ (len pos : ℕ), pos < len →
        empDigitsToNat (m + 1) ((List.range len).map fun i => if i = pos then 1 else 0) =
          (m + 1) ^ pos := by
      intro len
      induction len with
      | zero => intro _ h; omega
      | succ len ih =>
        intro pos hpos
        rw [List.range_succ, List.map_append, List.map_singleton]
        unfold empDigitsToNat
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons,
          Nat.zero_mul, Nat.zero_add]
        by_cases hlast : len = pos
        · subst hlast
          have hzeros : ((List.range len).map fun i => if i = len then 1 else 0) =
              List.replicate len 0 := by
            apply List.ext_getElem (by simp)
            intro j hj1 _
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
            have : j ≠ len := by simp at hj1; omega
            simp [this]
          rw [hzeros, List.reverse_replicate]
          have hmul : ∀ k a, (List.replicate k 0).foldl (fun acc d => acc * (m + 1) + d) a =
              a * (m + 1) ^ k := by
            intro k; induction k with
            | zero => intro a; simp
            | succ k ihk =>
              intro a
              rw [List.replicate_succ, List.foldl_cons, Nat.add_zero, ihk, pow_succ']
              ring
          simpa using hmul len 1
        · simp only [hlast, ↓reduceIte]
          exact ih pos (by omega)
    have hres := (congrArg (empDigitsToNat (m + 1)) hlist).trans
      ((hsingle (2 * m) (m + q₀.1) (by omega)).trans (by rw [hq₀_val]))
    dsimp only [n, m, empM] at hres ⊢
    convert hres
    · rename_i x; cases (PTree.ofInit (badBranchNBA A.toATA).init).parent x <;> rfl
    · rename_i x; cases (PTree.ofInit (badBranchNBA A.toATA).init).deepest x <;> rfl
  · -- Finset code of `{A.toATA.init}` equals `2 ^ A.init`!
    apply Nat.eq_of_testBit_eq
    intro i
    rw [empEncodeFinset, empBitsToNat_testBit, Nat.testBit_two_pow]
    by_cases hi : i < A.states.length
    · have hlt : i < ((List.finRange A.states.length).map fun q =>
          decide (q ∈ ({A.toATA.init} : Finset _))).length := by simp [hi]
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hinit : A.toATA.init = ⟨A.init, A.hinit⟩ := rfl
      simp only [List.getElem_map, List.getElem_finRange, Finset.mem_singleton, hinit, Fin.ext_iff]
      by_cases hia : A.init = i
      · simp [hia]
      · simp [hia, Ne.symm hia]
    · have hge : ((List.finRange A.states.length).map fun q =>
          decide (q ∈ ({A.toATA.init} : Finset _))).length ≤ i := by simp; omega
      rw [List.getD, List.getElem?_eq_none hge, Option.getD_none]
      have : A.init ≠ i := by have := A.hinit; omega
      simp [this]

theorem empInitCode_lt (A : FinATAInst) : empInitCode A < empNumVerts A.states.length := by
  rw [← empInitCode_eq A]; exact (empEncodeVert (emptinessInit A.toATA)).2

/-! ### Part 5: Semantic Projection & Equation API -/

theorem empTBound_eq (n : ℕ) : empTBound n = (empM n + 1) ^ (2 * empM n) := rfl
theorem empSBound_eq (n : ℕ) : empSBound n = 2 ^ n := rfl
theorem empPBound_eq (n : ℕ) : empPBound n = 2 * empM n + 3 := rfl
theorem empCBound_eq (n : ℕ) : empCBound n = 2 ^ (2 * n) := rfl
theorem empP0Count_eq (n : ℕ) : empP0Count n = empTBound n * empSBound n * empPBound n := rfl
theorem empP1Count_eq (n : ℕ) : empP1Count n = empTBound n * empSBound n * empCBound n := rfl
theorem empNumVerts_eq (n : ℕ) : empNumVerts n = empP0Count n + empP1Count n := rfl

theorem empEncodeP0_eq (n tCode sCode prio : ℕ) :
    empEncodeP0 n tCode sCode prio = (tCode * empSBound n + sCode) * empPBound n + prio := rfl

theorem empEncodeP1_eq (n tCode sCode cCode : ℕ) :
    empEncodeP1 n tCode sCode cCode =
      empP0Count n + (tCode * empSBound n + sCode) * empCBound n + cCode := rfl

theorem empMaskToBoolList_eq (n mask : ℕ) :
    empMaskToBoolList n mask = (List.range n).map fun q => mask.testBit q := rfl

theorem empDecodeChoice_eq (n cCode : ℕ) :
    empDecodeChoice n cCode =
      (fun q => cCode.testBit q.1, fun q => cCode.testBit (n + q.1)) := rfl

theorem mem_empDecodeFinset_iff (n sCode : ℕ) (q : Fin n) :
    q ∈ empDecodeFinset n sCode ↔ sCode.testBit q.1 = true := by
  simp [empDecodeFinset]

theorem empEncodeFinset_eq {n : ℕ} (S : Finset (Fin n)) :
    empEncodeFinset S = empBitsToNat ((List.finRange n).map fun q => decide (q ∈ S)) := rfl

theorem empEncodeTree_eq {m : ℕ} (T : PTree m) :
    empEncodeTree T =
      empDigitsToNat (m + 1)
        (((List.finRange m).map fun v => match T.parent v with | none => 0 | some u => u.1 + 1) ++
         ((List.finRange m).map fun q =>
           match T.deepest q with | none => 0 | some v => v.1 + 1)) := rfl

theorem empInitCode_eq_encodeP0 (A : FinATAInst) :
    empInitCode A =
      empEncodeP0 A.states.length (empInitTreeCode A.states.length A.init) (2 ^ A.init) 0 := rfl

theorem empOwnerIsOne_eq (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (v : ℕ) :
    empOwnerIsOne st v = decide (empP0Count st.length ≤ v) := rfl

theorem empPrio_eq (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (v : ℕ) :
    empPrio st v = if decide (v < empP0Count st.length) then v % empPBound st.length else 0 := rfl

theorem empAdj_eq (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cBound v : ℕ) :
    empAdj st cBound v =
      let n := st.length
      let p0c := empP0Count n
      let sB := empSBound n
      let pB := empPBound n
      let cB := empCBound n
      if decide (v < p0c) then
        let qv := v / pB
        let sCode := qv % sB
        let tCode := qv / sB
        ((List.range cBound).filter fun cCode => empIsValidLocal st sCode cCode).map fun cCode =>
          empEncodeP1 n tCode sCode cCode
      else
        let r := v - p0c
        let cCode := r % cB
        let qr := r / cB
        let sCode := qr % sB
        let tCode := qr / sB
        let reach := empReachLocal st cCode sCode
        ((List.range n).filter fun d =>
          reach.getD d false && (st.getD d (0, 0, 0, 0, 0)).2.1 == 6).map fun d =>
          let res := empPitermanStep st cCode d tCode
          let sCode' := empNextActive st cCode sCode d
          empEncodeP0 n res.1 sCode' (2 * empM n + 3 - res.2) := rfl

theorem empPrioA_eq_countP (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (q : ℕ) :
    empPrioA st q =
      let pv := (st.getD q (0, 0, 0, 0, 0)).1
      2 * ((List.range st.length).countP fun u => decide ((st.getD u (0, 0, 0, 0, 0)).1 < pv)) +
        pv % 2 := rfl

theorem empLocalEdge_eq_ite (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode q : ℕ) :
    empLocalEdge st cCode q =
      let ent := st.getD q (0, 0, 0, 0, 0)
      if ent.2.1 == 4 then [ent.2.2.2.1]
      else if ent.2.1 == 7 then [ent.2.2.2.1, ent.2.2.2.2]
      else if ent.2.1 == 8 then
        [if cCode.testBit (st.length + q) then ent.2.2.2.2 else ent.2.2.2.1]
      else [] := rfl

theorem empReachStep_eq_map (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode : ℕ) (cur : List Bool) :
    empReachStep st cCode cur =
      (List.range st.length).map fun r =>
        cur.getD r false ||
        (List.range st.length).any fun q =>
          cur.getD q false && (empLocalEdge st cCode q).any (· == r) := rfl

theorem empReachLocal_eq_iter (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode sCode : ℕ) :
    empReachLocal st cCode sCode =
      (empReachStep st cCode)^[st.length] (empMaskToBoolList st.length sCode) := rfl

theorem empCanReachLeStep_eq_map (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p : ℕ) (cur : List Bool) :
    empCanReachLeStep st cCode p cur =
      (List.range st.length).map fun r =>
        cur.getD r false ||
        (decide (empPrioA st r ≤ p) &&
          (List.range st.length).any fun q =>
            cur.getD q false && (empLocalEdge st cCode q).any (· == r)) := rfl

theorem empCanReachLe_eq_iter (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p q : ℕ) :
    empCanReachLe st cCode p q =
      (empCanReachLeStep st cCode p)^[st.length]
        ((List.range st.length).map fun r => decide (r = q ∧ empPrioA st q ≤ p)) := rfl

theorem empCanReachPosLe_eq_and (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p q r : ℕ) :
    empCanReachPosLe st cCode p q r =
      (decide (empPrioA st q ≤ p) &&
        (empLocalEdge st cCode q).any fun u => (empCanReachLe st cCode p u).getD r false) := rfl

theorem empCanReachEq_eq_any (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p q r : ℕ) :
    empCanReachEq st cCode p q r =
      (List.range st.length).any fun y =>
        decide (empPrioA st y = p) &&
        (empCanReachLe st cCode p q).getD y false &&
        (empCanReachLe st cCode p y).getD r false := rfl

theorem empIsValidLocal_eq_and (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (sCode cCode : ℕ) :
    empIsValidLocal st sCode cCode =
      let n := st.length
      let reach := empReachLocal st cCode sCode
      ((List.range n).all fun q₁ =>
        let e₁ := st.getD q₁ (0, 0, 0, 0, 0)
        (List.range n).all fun q₂ =>
          let e₂ := st.getD q₂ (0, 0, 0, 0, 0)
          if (e₁.2.1 == 2 || e₁.2.1 == 3) && (e₂.2.1 == 2 || e₂.2.1 == 3) &&
              decide (e₁.2.2.1 = e₂.2.2.1) then
            cCode.testBit q₁ == cCode.testBit q₂
          else true) &&
      (List.range n).all fun q =>
        if reach.getD q false then
          let tag := (st.getD q (0, 0, 0, 0, 0)).2.1
          let litOk :=
            if tag == 0 then false
            else if tag == 2 then cCode.testBit q
            else if tag == 3 then !(cCode.testBit q)
            else true
          let pq := empPrioA st q
          litOk && (if pq % 2 == 1 then !(empCanReachPosLe st cCode pq q q) else true)
        else true := rfl

theorem empNextActive_eq_bits (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode sCode d : ℕ) :
    empNextActive st cCode sCode d =
      let n := st.length
      let reach := empReachLocal st cCode sCode
      let dEnt := st.getD d (0, 0, 0, 0, 0)
      empBitsToNat ((List.range n).map fun q' =>
        (dEnt.2.1 == 6 && dEnt.2.2.2.1 == q') ||
        (List.range n).any fun b =>
          reach.getD b false &&
          let bEnt := st.getD b (0, 0, 0, 0, 0)
          bEnt.2.1 == 5 && bEnt.2.2.2.1 == q') := rfl

theorem empBadBranchStep_eq_any (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode d s s' : ℕ) :
    empBadBranchStep st cCode d s s' =
      let n := st.length
      let q := s / (2 * n + 1)
      let mode := s % (2 * n + 1)
      let q' := s' / (2 * n + 1)
      let mode' := s' % (2 * n + 1)
      let dEnt := st.getD d (0, 0, 0, 0, 0)
      (List.range n).any fun x =>
        let xEnt := st.getD x (0, 0, 0, 0, 0)
        ((x == d && dEnt.2.1 == 6 && dEnt.2.2.2.1 == q') ||
          (xEnt.2.1 == 5 && xEnt.2.2.2.1 == q')) &&
        (List.range (2 * n)).any fun p =>
          empCanReachEq st cCode p q x &&
          if mode == 0 then
            decide (mode' = 0 ∨ (0 < mode' ∧ mode' % 2 = 1))
          else
            let k := (mode - 1) / 2
            decide (p ≤ 2 * k + 1 ∧ mode' = if p = 2 * k + 1 then 2 * k + 2 else 2 * k + 1) := rfl

theorem empIsAncStep_eq_ite (par : List ℕ) (u : ℕ) (st : Bool × ℕ) :
    empIsAncStep par u st =
      if st.1 then (true, 0)
      else if st.2 == 0 then (false, 0)
      else if st.2 - 1 == u then (true, 0)
      else (false, par.getD (st.2 - 1) 0) := rfl

theorem empIsAnc_eq_iter (par : List ℕ) (m u v : ℕ) :
    empIsAnc par m u v = ((empIsAncStep par u)^[m + 1] (false, v + 1)).1 := rfl

theorem empMergeRow_eq_ite (m sz : ℕ) (rawPar : List ℕ) (rawLab acc : List (List Bool)) (w : ℕ) :
    empMergeRow m sz rawPar rawLab acc w =
      let pCode := rawPar.getD w 0
      if pCode == 0 then
        if decide (w < sz) then rawLab.getD w (List.replicate m false)
        else List.replicate m false
      else
        let p := pCode - 1
        let rowW := rawLab.getD w (List.replicate m false)
        let rowP := acc.getD p (List.replicate m false)
        (List.range m).map fun q =>
          rowW.getD q false && rowP.getD q false &&
          !((List.range w).any fun w' =>
            rawPar.getD w' 0 == pCode &&
              (acc.getD w' (List.replicate m false)).getD q false) := rfl

theorem empAliveStep_eq_ite (sz : ℕ) (rawPar : List ℕ) (mergeLab : List (List Bool))
    (greenList acc : List Bool) (u : ℕ) :
    empAliveStep sz rawPar mergeLab greenList acc u =
      if decide (u < 2 * sz) then
        let ne := (mergeLab.getD u []).any id
        let pCode := rawPar.getD u 0
        if pCode == 0 then decide (u < sz) && ne
        else
          let p := pCode - 1
          acc.getD p false && !(greenList.getD p false) && ne
      else false := rfl

theorem empPitermanStep_eq_pair (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode d tCode : ℕ) :
    empPitermanStep st cCode d tCode =
      let n := st.length
      let m := empM n
      let base := m + 1
      let par : List ℕ := (List.range m).map fun i => (tCode / base ^ i) % base
      let deep : List ℕ := (List.range m).map fun i => (tCode / base ^ (m + i)) % base
      let labelTab : List (List Bool) :=
        (List.range m).map fun v =>
          (List.range m).map fun q =>
            let dq := deep.getD q 0
            !(dq == 0) && empIsAnc par m v (dq - 1)
      let sz : ℕ := (List.range m).countP fun v => (labelTab.getD v []).any id
      let rawPar : List ℕ :=
        (List.range (2 * m)).map fun w =>
          if decide (w < sz) then par.getD w 0
          else if decide (w < 2 * sz) then (w - sz) + 1
          else 0
      let stepMat : List (List Bool) :=
        (List.range m).map fun q =>
          (List.range m).map fun q' => empBadBranchStep st cCode d q q'
      let rawLab : List (List Bool) :=
        (List.range (2 * m)).map fun w =>
          if decide (w < sz) then
            let row := labelTab.getD w []
            (List.range m).map fun q' =>
              (List.range m).any fun q => row.getD q false && (stepMat.getD q []).getD q' false
          else if decide (w < 2 * sz) then
            let row := labelTab.getD (w - sz) []
            (List.range m).map fun q' =>
              let mode' := q' % (2 * n + 1)
              decide (0 < mode' ∧ mode' % 2 = 0) &&
                (List.range m).any fun q =>
                  row.getD q false && (stepMat.getD q []).getD q' false
          else List.replicate m false
      let mergeLab : List (List Bool) :=
        (List.range (2 * m)).foldl
          (fun acc w => acc ++ [empMergeRow m sz rawPar rawLab acc w]) []
      let greenList : List Bool :=
        (List.range (2 * m)).map fun u =>
          let rowU := mergeLab.getD u []
          rowU.any id &&
          (List.range m).all fun q =>
            !(rowU.getD q false) ||
            (List.range (2 * m)).any fun w =>
              rawPar.getD w 0 == u + 1 && (mergeLab.getD w []).getD q false
      let aliveList : List Bool :=
        (List.range (2 * m)).foldl
          (fun acc u => acc ++ [empAliveStep sz rawPar mergeLab greenList acc u]) []
      let surv : List ℕ := (List.range (2 * m)).filter fun u => aliveList.getD u false
      let survLen : ℕ := min surv.length m
      let newPar : List ℕ :=
        (List.range m).map fun i =>
          if decide (i < survLen) then
            let pCode := rawPar.getD (surv.getD i 0) 0
            if pCode == 0 then 0
            else empLastWherePlusOne survLen fun j => surv.getD j 0 == pCode - 1
          else 0
      let newDeep : List ℕ :=
        (List.range m).map fun q =>
          empLastWherePlusOne survLen fun i => (mergeLab.getD (surv.getD i 0) []).getD q false
      let tCode' := empDigitsToNat base (newPar ++ newDeep)
      let eIdx := empFirstWhere sz (fun u => aliveList.getD u false && greenList.getD u false) m
      let fIdx := empFirstWhere sz (fun u => !(aliveList.getD u false)) m
      let minPrio :=
        if sz == 0 then 1
        else min (2 * fIdx + 1) (min (2 * eIdx + 2) (2 * m + 1))
      (tCode', minPrio) := rfl


theorem empDigitsToNat_eq_foldl (base : ℕ) (ds : List ℕ) :
    empDigitsToNat base ds = ds.reverse.foldl (fun acc d => acc * base + d) 0 := rfl

theorem empFirstWhere_eq_foldl (sz : ℕ) (pred : ℕ → Bool) (default : ℕ) :
    empFirstWhere sz pred default =
      (List.range sz).reverse.foldl (fun acc u => if pred u then u else acc) default := rfl

theorem empLastWherePlusOne_eq_foldl (len : ℕ) (pred : ℕ → Bool) :
    empLastWherePlusOne len pred =
      (List.range len).foldl (fun acc i => if pred i then i + 1 else acc) 0 := rfl

theorem empInitTreeCode_eq_pow (n init : ℕ) :
    empInitTreeCode n init = (empM n + 1) ^ (empM n + init * (2 * n + 1)) := rfl

end Papers.arxiv_1602_00912
