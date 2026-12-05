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

public import Papers.arxiv_1602_00912.EmptinessPitermanPolyTime
public import Papers.arxiv_1602_00912.MuWordUP
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.List.GetD

/-!
# `EXPTIME` Decidability of ATA Emptiness and Modal $\mu$-Calculus Satisfiability

Formalizes the Section 7 Proposition (`main.tex:725-730`) of `arXiv:1602.00912`: both the
non-emptiness / emptiness problem for alternating parity tree automata (`ataNonEmptiness`,
`ataEmptiness`) and the satisfiability problem for the modal $\mu$-calculus (`muSatisfiability`)
lie in `EXPTIME` (`Cslib.Complexity.EXP`).

The decision procedure pairs an instance `A : FinATAInst` with exponential unary padding
`B = 2 ^ empExpBound A` and executes the list-level synchronous Small Progress Measures solver
`spmSyncListStep` (`EmptinessSyncSPM.lean`) on the concrete integer-indexed non-emptiness parity
game `emptinessFinGame A` (`EmptinessGameCode.lean`) in polynomial time in `|(A, B)|`, invoking
`Cslib.Complexity.setOf_mem_EXP_of_computableInPolyTime_pad`. Modal $\mu$-calculus satisfiability
follows immediately via the polynomial-time reduction `muToATA` (`MuPolyTimeReduction.lean`,
`MuWordUP.lean`).

## Main definitions

- `ataNonEmptiness`, `ataEmptiness`: finite alternating parity tree automaton non-emptiness and
  emptiness languages over `FinATAInst`.
- `muSatisfiability`: modal $\mu$-calculus satisfiability language over `FinMuFormula`.
- `empDecidePadded`: polynomial-time synchronous SPM decision procedure on exponentially padded
  instances `(A, B)`.

## Main results

- `ataNonEmptiness_mem_EXP`: `ataNonEmptiness ∈ Cslib.Complexity.EXP encFinATAInst`.
- `ataEmptiness_mem_EXP`: `ataEmptiness ∈ Cslib.Complexity.EXP encFinATAInst`.
- `muSatisfiability_polyTimeReducible`: polynomial-time many-one reduction from `muSatisfiability`
  to `ataNonEmptiness`.
- `muSatisfiability_mem_EXP`: `muSatisfiability ∈ Cslib.Complexity.EXP encFinMuFormula`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Decision Languages and Padded Synchronous SPM Decider -/

/-- Non-emptiness problem for finite alternating parity tree automata (`main.tex:725-730`). -/
@[expose] def ataNonEmptiness : Set FinATAInst :=
  { A | ∃ (S : Type) (ks : PointedTransitionSystem ℕ S), ks ∈ A.toATA.language S }

/-- Emptiness problem for finite alternating parity tree automata (`main.tex:725-730`). -/
@[expose] def ataEmptiness : Set FinATAInst :=
  { A | ∀ (S : Type) (ks : PointedTransitionSystem ℕ S), ks ∉ A.toATA.language S }

/-- Satisfiability problem for well-formed modal $\mu$-calculus formulas (`main.tex:725-730`). -/
@[expose] def muSatisfiability : Set FinMuFormula :=
  { φ | ∃ (S : Type) (K : TransitionSystem ℕ S) (s : S), MuFormula.Satisfies K s φ.1 }

/-- Padding-safe synchronous SPM decision procedure on `(A, B)`: when `B` exceeds both the vertex
count `V = empNumVerts n` and the SPM iteration budget `K = V * (V + 1) ^ (m + 1) + 1`, executes
`K` synchronous SPM lifting passes on `emptinessFinGame A` and tests whether the initial vertex
remains below `⊤ = (V + 1) ^ (m + 1)`. -/
@[expose] def empDecidePadded (p : FinATAInst × ℕ) : Bool :=
  let A := p.1
  let B := p.2
  let n := A.states.length
  let m := empM n
  let V := empNumVerts n
  let M := (V + 1) ^ (m + 1)
  let K := V * M + 1
  let cB := empCBound n
  let ok := decide (V ≤ B) && decide (K ≤ B)
  let effV := if ok then min B V else 0
  let effC := if ok then min B cB else 0
  let effK := if ok then min B K else 0
  let μ := (spmSyncListStep (empOwnerIsOne A.states) (empPrio A.states)
    (empAdj A.states effC) effV m)^[effK] (List.replicate effV 0)
  ok && decide (μ.getD (empInitCode A) M < M)

/-! ### Part 2: Polynomial-Time Certificates for `progRank`, `spmSyncListStep`, `empDecidePadded` -/

private theorem nat_size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_size_self b))

private theorem cip_progRank :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => progRank p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNat) encNat := by
  have h1 := fst (encPair (encPair encUnary encUnary) encUnary) encNat
  have hV := h1.fst'.fst'
  have hm := h1.fst'.snd'
  have hp := h1.snd'
  have hr := snd (encPair (encPair encUnary encUnary) encUnary) encNat
  have hV1 := unary_to_binary.comp (unary_add' hV (const 1))
  have hM := binary_pow' hV1 (unary_add' hm (const 1))
  have hstep := binary_pow' hV1 (cip_unary_div hp (const 2))
  have hq := binary_div.comp (hr.prod hstep)
  have hge := binary_le.comp (hM.prod hr)
  have heven := decide_eq' (cip_unary_mod hp (const 2)) (const 0)
  have hbrEven := binary_mul' hq hstep
  have hbrOdd := cip_binary_min hM (binary_mul' (binary_add' hq (const 1)) hstep)
  have h := hge.ite hM (heven.ite hbrEven hbrOdd)
  refine h.of_enc_eq fun p => ?_
  simp only [progRank_eq_ite, Function.comp_def, decide_eq_true_eq]

private theorem cip_empSyncStep :
    ComputableInPolyTime
      (fun p : ((((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × List ℕ) =>
        spmSyncListStep (empOwnerIsOne p.1.1.1.1) (empPrio p.1.1.1.1)
          (empAdj p.1.1.1.1 p.1.1.1.2) p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encATAStates encUnary) encUnary) encUnary)
        (encList encNat))
      (encList encNat) := by
  let Par := ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ
  let encPar : Par ↪ List Bool :=
    encPair (encPair (encPair encATAStates encUnary) encUnary) encUnary
  let enc0 := encPair encPar (encList encNat)
  have hpar := fst encPar (encList encNat)
  have hV := hpar.fst'.snd'
  simp only [spmSyncListStep_eq_map]
  refine mapWithInput (range.comp hV) ?_
  let E := (Par × List ℕ) × ℕ
  let encE : E ↪ List Bool := encPair enc0 encUnary
  have he := fst enc0 encUnary
  have hv := snd enc0 encUnary
  have hvBin := unary_to_binary.comp hv
  have hst := he.fst'.fst'.fst'.fst'
  have hcB := he.fst'.fst'.fst'.snd'
  have hV' := he.fst'.fst'.snd'
  have hm' := he.fst'.snd'
  have hμ := he.snd'
  have hM : ComputableInPolyTime (fun e : E => (e.1.1.1.2 + 1) ^ (e.1.1.2 + 1)) encE encNat :=
    binary_pow' (unary_to_binary.comp (unary_add' hV' (const 1))) (unary_add' hm' (const 1))
  have hp := cip_empPrio.comp (hst.prod hvBin)
  have hnexts := cip_empAdj.comp ((hst.prod hcB).prod hvBin)
  have hown := cip_empOwnerIsOne.comp (hst.prod hvBin)
  have hstepVal : ComputableInPolyTime
      (fun q : (E × ℕ) × ℕ =>
        progRank q.1.1.1.1.1.2 q.1.1.1.1.2 (empPrio q.1.1.1.1.1.1.1 q.1.1.2)
          (q.1.1.1.2.getD q.2 ((q.1.1.1.1.1.2 + 1) ^ (q.1.1.1.1.2 + 1))))
      (encPair (encPair encE encNat) encNat) encNat := by
    have ha := fst (encPair encE encNat) encNat
    have hu := snd (encPair encE encNat) encNat
    have he' := ha.fst'
    have hget := cip_listGetD_binary_default 0 (hμ.comp he') hu (hM.comp he')
    exact cip_progRank.comp ((((hV'.comp he').prod (hm'.comp he')).prod (hp.comp he')).prod hget)
  have hbound : PolyBounded (fun e : E => (encE e).length)
      (fun e => (encNat ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1))).length) := hM.polyBounded_length
  have hfoldMax : ComputableInPolyTime
      (fun e : E =>
        (empAdj e.1.1.1.1.1 e.1.1.1.1.2 e.2).foldl
          (fun acc u => max acc (progRank e.1.1.1.2 e.1.1.2 (empPrio e.1.1.1.1.1 e.2)
            (e.1.2.getD u ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1))))) 0)
      encE encNat := by
    have hstep : ComputableInPolyTime
        (fun q : (E × ℕ) × ℕ =>
          max q.1.2 (progRank q.1.1.1.1.1.2 q.1.1.1.1.2 (empPrio q.1.1.1.1.1.1.1 q.1.1.2)
            (q.1.1.1.2.getD q.2 ((q.1.1.1.1.1.2 + 1) ^ (q.1.1.1.1.2 + 1)))))
        (encPair (encPair encE encNat) encNat) encNat :=
      cip_binary_max (fst (encPair encE encNat) encNat).snd' hstepVal
    have hinv : ∀ (e : E) (l : List ℕ) (acc : ℕ), acc ≤ (e.1.1.1.2 + 1) ^ (e.1.1.2 + 1) →
        l.foldl (fun acc u => max acc (progRank e.1.1.1.2 e.1.1.2 (empPrio e.1.1.1.1.1 e.2)
          (e.1.2.getD u ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1))))) acc ≤
          (e.1.1.1.2 + 1) ^ (e.1.1.2 + 1) := by
      intro e l
      induction l with
      | nil => intro acc h; exact h
      | cons a tl ih =>
        intro acc h
        rw [List.foldl_cons]
        exact ih _ (max_le h (progRank_le _ _ _ _))
    exact foldlWith (encA := encNat) (encL := encList encNat) (encP := encE) (encB := encNat)
      (par := id) (list := fun e => empAdj e.1.1.1.1.1 e.1.1.1.1.2 e.2) (init := fun _ => 0)
      (step := fun e acc u => max acc (progRank e.1.1.1.2 e.1.1.2 (empPrio e.1.1.1.1.1 e.2)
        (e.1.2.getD u ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1)))))
      id' hnexts (const 0) hstep hbound (fun e i _ => by
        simp only [encNat_apply, Nat.size_eq_bits_len, id_eq]
        exact nat_size_le_of_le (hinv e _ 0 (Nat.zero_le _)))
  have hfoldMin : ComputableInPolyTime
      (fun e : E =>
        (empAdj e.1.1.1.1.1 e.1.1.1.1.2 e.2).foldl
          (fun acc u => min acc (progRank e.1.1.1.2 e.1.1.2 (empPrio e.1.1.1.1.1 e.2)
            (e.1.2.getD u ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1)))))
          ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1)))
      encE encNat := by
    have hstep : ComputableInPolyTime
        (fun q : (E × ℕ) × ℕ =>
          min q.1.2 (progRank q.1.1.1.1.1.2 q.1.1.1.1.2 (empPrio q.1.1.1.1.1.1.1 q.1.1.2)
            (q.1.1.1.2.getD q.2 ((q.1.1.1.1.1.2 + 1) ^ (q.1.1.1.1.2 + 1)))))
        (encPair (encPair encE encNat) encNat) encNat :=
      cip_binary_min (fst (encPair encE encNat) encNat).snd' hstepVal
    have hinv : ∀ (e : E) (l : List ℕ) (acc : ℕ), acc ≤ (e.1.1.1.2 + 1) ^ (e.1.1.2 + 1) →
        l.foldl (fun acc u => min acc (progRank e.1.1.1.2 e.1.1.2 (empPrio e.1.1.1.1.1 e.2)
          (e.1.2.getD u ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1))))) acc ≤
          (e.1.1.1.2 + 1) ^ (e.1.1.2 + 1) := by
      intro e l
      induction l with
      | nil => intro acc h; exact h
      | cons a tl ih =>
        intro acc h
        rw [List.foldl_cons]
        exact ih _ ((min_le_left _ _).trans h)
    exact foldlWith (encA := encNat) (encL := encList encNat) (encP := encE) (encB := encNat)
      (par := id) (list := fun e => empAdj e.1.1.1.1.1 e.1.1.1.1.2 e.2)
      (init := fun e => (e.1.1.1.2 + 1) ^ (e.1.1.2 + 1))
      (step := fun e acc u => min acc (progRank e.1.1.1.2 e.1.1.2 (empPrio e.1.1.1.1.1 e.2)
        (e.1.2.getD u ((e.1.1.1.2 + 1) ^ (e.1.1.2 + 1)))))
      id' hnexts hM hstep hbound (fun e i _ => by
        simp only [encNat_apply, Nat.size_eq_bits_len, id_eq]
        exact nat_size_le_of_le (hinv e _ _ le_rfl))
  exact hown.ite hfoldMax hfoldMin

theorem cip_empDecidePadded :
    ComputableInPolyTime empDecidePadded (encPair encFinATAInst encUnary) encBool := by
  let enc0 := encPair encFinATAInst encUnary
  have hA := fst encFinATAInst encUnary
  have hB := snd encFinATAInst encUnary
  have hBbin := unary_to_binary.comp hB
  have hst := cip_finATAInst_states.comp hA
  have hn := (length_list _).comp hst
  have hm := cip_empM.comp hn
  have hV := cip_empNumVerts.comp hn
  have hM := binary_pow' (binary_add' hV (const 1)) (unary_add' hm (const 1))
  have hK := binary_add' (binary_mul' hV hM) (const 1)
  have hcB := cip_empCBound.comp hn
  have hok := bool_and.comp ((binary_le.comp (hV.prod hBbin)).prod (binary_le.comp (hK.prod hBbin)))
  have heffV := hok.ite (binary_min_unary' hB hV) (const 0)
  have heffC := hok.ite (binary_min_unary' hB hcB) (const 0)
  have heffK := hok.ite (binary_min_unary' hB hK) (const 0)
  have hpar := ((hst.prod heffC).prod heffV).prod hm
  have hinit := replicate heffV (const (encOut := encNat) 0)
  have hbound : PolyBounded (fun p : FinATAInst × ℕ => (enc0 p).length)
      (fun p => p.2 * (2 * (encNat ((empNumVerts p.1.states.length + 1) ^
        (empM p.1.states.length + 1))).length + 1)) :=
    hB.polyBounded.mul (((PolyBounded.const 2).mul hM.polyBounded_length).add (.const 1))
  have hμ := iterateWith
    (step := fun (par : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) (μ : List ℕ) =>
      spmSyncListStep (empOwnerIsOne par.1.1.1) (empPrio par.1.1.1)
        (empAdj par.1.1.1 par.1.1.2) par.1.2 par.2 μ)
    hpar heffK hinit cip_empSyncStep hbound (fun p i _ => by
      let n := p.1.states.length
      let m := empM n
      let V := empNumVerts n
      let M := (V + 1) ^ (m + 1)
      let ok := decide (V ≤ p.2) && decide (V * M + 1 ≤ p.2)
      let effV := if ok then min p.2 V else 0
      let effC := if ok then min p.2 (empCBound n) else 0
      have heffV_le_B : effV ≤ p.2 := by dsimp [effV]; split_ifs <;> omega
      have heffV_le_V : effV ≤ V := by dsimp [effV]; split_ifs <;> omega
      have hlen : ((spmSyncListStep (empOwnerIsOne p.1.states) (empPrio p.1.states)
          (empAdj p.1.states effC) effV m)^[i] (List.replicate effV 0)).length = effV := by
        cases i with
        | zero => simp
        | succ i => rw [Function.iterate_succ_apply']; exact spmSyncListStep_length _ _ _ _ _ _
      have hmem : ∀ r ∈ (spmSyncListStep (empOwnerIsOne p.1.states) (empPrio p.1.states)
          (empAdj p.1.states effC) effV m)^[i] (List.replicate effV 0),
          (encNat r).length ≤ (encNat M).length := by
        intro r hr
        simp only [encNat_apply, Nat.size_eq_bits_len]
        cases i with
        | zero =>
          simp only [Function.iterate_zero, id_eq, List.mem_replicate] at hr
          rw [hr.2]; exact nat_size_le_of_le (Nat.zero_le M)
        | succ i =>
          rw [Function.iterate_succ_apply'] at hr
          have hr_le := spmSyncListStep_mem_le _ _ _ _ _ _ hr
          have hpow : (effV + 1) ^ (m + 1) ≤ (V + 1) ^ (m + 1) :=
            Nat.pow_le_pow_left (Nat.add_le_add_right heffV_le_V 1) _
          exact nat_size_le_of_le (hr_le.trans hpow)
      have hle := length_encList_le encNat _ hmem
      rw [hlen] at hle
      exact hle.trans (Nat.mul_le_mul_right _ heffV_le_B))
  have hget := cip_listGetD_binary_default 0 hμ (cip_empInitCode.comp hA) hM
  have hres := bool_and.comp (hok.prod (binary_lt' hget hM))
  exact hres.of_enc_eq fun _ => rfl

/-! ### Part 3: Section 7 Proposition (`main.tex:725-730`) — `EXPTIME` Membership -/

private theorem empCBound_le_empNumVerts (n : ℕ) : empCBound n ≤ empNumVerts n := by
  have hT : 1 ≤ empTBound n := empTBound_pos n
  have hS : 1 ≤ empSBound n := empSBound_pos n
  have hTS : 1 ≤ empTBound n * empSBound n := Nat.mul_pos hT hS
  have h1 : empCBound n ≤ empP1Count n := by
    rw [empP1Count_eq]
    calc empCBound n = 1 * empCBound n := (Nat.one_mul _).symm
      _ ≤ empTBound n * empSBound n * empCBound n := Nat.mul_le_mul_right _ hTS
  rw [empNumVerts_eq]
  omega

/-- Exact decision equivalence of `empDecidePadded` at padding `B = 2 ^ empExpBound A`. -/
theorem empDecidePadded_iff (A : FinATAInst) :
    empDecidePadded (A, 2 ^ empExpBound A) = true ↔ A ∈ ataNonEmptiness := by
  let n := A.states.length
  let m := empM n
  let V := empNumVerts n
  let M := (V + 1) ^ (m + 1)
  let K := V * M + 1
  let B := 2 ^ empExpBound A
  have hK_le : K ≤ B := empExpBound_spec A
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos V)
  have hV_le_K : V ≤ K := by
    have : V ≤ V * M := Nat.le_mul_of_pos_right V hM_pos
    omega
  have hV_le_B : V ≤ B := hV_le_K.trans hK_le
  have hcB_le_B : empCBound n ≤ B := (empCBound_le_empNumVerts n).trans hV_le_B
  have hdec : empDecidePadded (A, B) = true ↔
      ((spmSyncListStep (empOwnerIsOne A.states) (empPrio A.states)
        (empAdj A.states (empCBound n)) V m)^[K] (List.replicate V 0)).getD (empInitCode A) M <
          M := by
    have hVB : empNumVerts A.states.length ≤ 2 ^ empExpBound A := hV_le_B
    have hcB : empCBound A.states.length ≤ 2 ^ empExpBound A := hcB_le_B
    have hKB : empNumVerts A.states.length *
        (empNumVerts A.states.length + 1) ^ (empM A.states.length + 1) + 1 ≤
        2 ^ empExpBound A := hK_le
    unfold empDecidePadded
    dsimp only [n, m, V, M, K, B]
    simp only [hVB, hKB, decide_true, Bool.and_self, ↓reduceIte,
      Nat.min_eq_right hVB, Nat.min_eq_right hcB, Nat.min_eq_right hKB,
      Bool.true_and, decide_eq_true_eq]
  rw [hdec]
  have hown : ∀ v : Fin V, empOwnerIsOne A.states v.1 =
      decide ((emptinessFinGame A).owner v = .one) := fun v => by
    simp only [emptinessFinGame_owner]
    by_cases h : empOwnerIsOne A.states v.1 = true <;> simp [h]
  have hprio_eq : ∀ v : Fin V, empPrio A.states v.1 = (emptinessFinGame A).prio v := fun _ => rfl
  have hadj : ∀ v : Fin V, empAdj A.states (empCBound n) v.1 =
      ((emptinessFinGame A).adj v).map Fin.val := fun v => by
    simp only [emptinessFinGame_adj, List.map_pmap]
    symm
    exact (List.pmap_eq_map _).trans (List.map_id _)
  rw [spmSyncList_wins_iff (emptinessFinGame A) (emptinessFinGame_prio_le A)
    (empOwnerIsOne A.states) (empPrio A.states) (empAdj A.states (empCBound n))
    hown hprio_eq hadj ⟨empInitCode A, empInitCode_lt A⟩ (le_refl K)]
  rw [emptinessFinGame_wins_iff A, ← ata_nonEmpty_iff_wins_emptinessGame.{0} A.toATA]
  rfl

/-- **Section 7 Proposition (`main.tex:725-730`) — ATA non-emptiness**:
The non-emptiness problem for finite alternating parity tree automata lies in `EXPTIME`. -/
theorem ataNonEmptiness_mem_EXP : ataNonEmptiness ∈ EXP encFinATAInst := by
  have h := setOf_mem_EXP_of_computableInPolyTime_pad cip_empDecidePadded cip_empExpBound
  have heq : { A : FinATAInst | empDecidePadded (A, 2 ^ empExpBound A) = true } =
      ataNonEmptiness := by
    ext A
    exact empDecidePadded_iff A
  rwa [heq] at h

/-- **Section 7 Proposition (`main.tex:725-730`) — ATA emptiness**:
The emptiness problem for finite alternating parity tree automata lies in `EXPTIME`. -/
theorem ataEmptiness_mem_EXP : ataEmptiness ∈ EXP encFinATAInst := by
  have heq : ataEmptiness = ataNonEmptinessᶜ := by
    ext A
    simp [ataEmptiness, ataNonEmptiness]
  rw [heq]
  exact compl_mem_EXP ataNonEmptiness_mem_EXP

/-- Polynomial-time many-one reduction from modal $\mu$-calculus satisfiability to finite ATA
non-emptiness via `muToATA`. -/
theorem muSatisfiability_polyTimeReducible :
    PolyTimeReducible encFinMuFormula encFinATAInst muSatisfiability ataNonEmptiness := by
  rw [polyTimeReducible_iff_manyOneReducibleBy]
  refine ⟨muToATA, cip_muToATA, fun φ => ?_⟩
  constructor
  · rintro ⟨S, K, s, hsat⟩
    exact ⟨S, ⟨K, s⟩, (muToATA_accepts_iff φ K s).mpr hsat⟩
  · rintro ⟨S, ⟨K, s⟩, hacc⟩
    exact ⟨S, K, s, (muToATA_accepts_iff φ K s).mp hacc⟩

/-- **Section 7 Proposition (`main.tex:725-730`) — Modal $\mu$-calculus satisfiability**:
The satisfiability problem for the modal $\mu$-calculus lies in `EXPTIME`. -/
theorem muSatisfiability_mem_EXP : muSatisfiability ∈ EXP encFinMuFormula :=
  muSatisfiability_polyTimeReducible.mem_EXP ataNonEmptiness_mem_EXP

end Papers.arxiv_1602_00912
