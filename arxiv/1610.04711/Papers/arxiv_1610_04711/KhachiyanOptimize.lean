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

public import Papers.arxiv_1610_04711.KhachiyanEllipsoid
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational LP Optimization via Binary Search, Euclidean Reconstruction, and `ratSolve`

Built on top of the Khachiyan feasibility oracle `lpFeasible` (`KhachiyanEllipsoid.lean`) and
Bareiss–Jordan rational linear solving `Cslib.LinearAlgebra.ratSolve`, this module implements
exact rational minimization of `∑ j < n, x j` over unit-box-bounded integer linear programs
(`lpMinimizeUnitBox`) and proves its exact optimality under standard Lean axioms.

## Main definitions

* `euclidReconstruct`: exact rational recovery from a `1 / (4 D²)`-wide dyadic interval.
* `lpOptVal`: exact optimal rational objective value via binary search + `euclidReconstruct`.
* `lpMinimizeUnitBox`: exact optimal rational primal vector via tight-constraint accumulation and
  `Cslib.LinearAlgebra.ratSolve`.

## Main results

* `euclidReconstruct_eq`: exact rational reconstruction theorem.
* `lpOptVal_spec`: `lpOptVal n C` equals the exact minimum of `∑ j, x j`.
* `lpMinimizeUnitBox_spec`: `lpMinimizeUnitBox n C` is an exact feasible optimal rational solution.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Cslib.LinearAlgebra
open scoped Matrix Nat

section ExecutableOptDefs

/-- State of Euclidean rational reconstruction: `(rPrev, rCurr, sPrev, sCurr, tPrev, tCurr)`. -/
abbrev EuclidState := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- One step of Euclidean rational reconstruction, freezing once `2 * D0 * rCurr < N0`. -/
@[expose] def euclidStep (N0 D0 : ℕ) (st : EuclidState) : EuclidState :=
  let rPrev := st.1
  let rCurr := st.2.1
  let sPrev := st.2.2.1
  let sCurr := st.2.2.2.1
  let tPrev := st.2.2.2.2.1
  let tCurr := st.2.2.2.2.2
  if decide (2 * D0 * rCurr < N0) || decide (rCurr = 0) then
    st
  else
    let q := rPrev / rCurr
    (rCurr, rPrev % rCurr, sCurr, sPrev + q * sCurr, tCurr, tPrev + q * tCurr)

/-- Reconstruct a rational `P / d ∈ [0, 1]` with `1 ≤ d ≤ D0` from `M0 / N0`
(`|P / d - M0 / N0| ≤ 1 / N0`, `4 * D0 ^ 2 < N0`, `0 < M0 < N0`). -/
@[expose] def euclidReconstruct (N0 M0 D0 steps : ℕ) : ℚ :=
  let init : EuclidState := (N0, M0, 1, 0, 0, 1)
  let fin := (euclidStep N0 D0)^[steps] init
  Rat.divInt (fin.2.2.2.1 : ℤ) (fin.2.2.2.2.2 : ℤ)

/-- Denominator exponent for an optimal basic solution of the primal-dual system. -/
@[expose] def khachOptDenExp (n m b : ℕ) : ℕ :=
  khachE0 (n + m) (2 * m + 2 * n + 1) b

/-- One binary-search step on `[lo, hi]` scaled by `twoPowT`, testing `∑ x_j ≤ mid / twoPowT`. -/
@[expose] def binSearchStep (par : List LinearInequality × ℕ × ℤ) (lh : ℕ × ℕ) : ℕ × ℕ :=
  let C := par.1
  let n := par.2.1
  let twoPowT := par.2.2
  let mid := (lh.1 + lh.2) / 2
  let row : LinearInequality := ⟨List.replicate n twoPowT, (mid : ℤ)⟩
  if lpFeasible (C ++ [row]) then (lh.1, mid) else (mid, lh.2)

/-- Exact rational minimum of `∑ j < n, x j` over a feasible unit-box LP `C`. -/
@[expose] def lpOptVal (n : ℕ) (C : List LinearInequality) : ℚ :=
  let m := C.length
  let b := sysMaxBitSize C
  let denExp := khachOptDenExp n m b
  let T := 2 * denExp + 4
  let twoPowTNat : ℕ := 2 ^ T
  let twoPowT : ℤ := (2 : ℤ) ^ T
  let steps := T + n + 4
  let lh := (binSearchStep (C, n, twoPowT))^[steps] (0, n * twoPowTNat)
  let lo := lh.1
  let intPart := lo / twoPowTNat
  let rem := lo % twoPowTNat
  let N0 := 2 ^ (T + 1)
  let M0 := 2 * rem + 1
  let D0 := 2 ^ denExp
  (intPart : ℚ) + euclidReconstruct N0 M0 D0 (2 * (T + 4))

/-- Negate a linear inequality `aᵀ x ≤ b` to `-aᵀ x ≤ -b` (for forcing `aᵀ x = b`). -/
@[expose] def negIneq (c : LinearInequality) : LinearInequality :=
  ⟨c.coeffs.map Neg.neg, -c.bound⟩

/-- Tight-constraint fold step: if `cur ++ [negIneq c]` stays feasible, add it and record `c`. -/
@[expose] def tightenStep (st : List LinearInequality × List LinearInequality)
    (c : LinearInequality) : List LinearInequality × List LinearInequality :=
  let negC := negIneq c
  if lpFeasible (st.1 ++ [negC]) then (st.1 ++ [negC], st.2 ++ [c]) else st

/-- Build a `LinearSystemInput` from a list of linear inequalities treated as equations. -/
@[expose] def eqsToLinearSystem (n : ℕ) (eqs : List LinearInequality) : LinearSystemInput :=
  let rows : List (List ℚ) :=
    eqs.map fun c => (List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)
  let rhs : List ℚ := eqs.map fun c => (c.bound : ℚ)
  ⟨⟨eqs.length, n, rows⟩, rhs⟩

/-- Exact rational minimizer of `∑ j < n, x j` over a feasible unit-box LP `C`. -/
@[expose] def lpMinimizeUnitBox (n : ℕ) (C : List LinearInequality) : List ℚ :=
  let vStar := lpOptVal n C
  let optRow : LinearInequality := ⟨List.replicate n (vStar.den : ℤ), vStar.num⟩
  let C_opt := C ++ [optRow]
  let eqs := (C_opt.foldl tightenStep (C_opt, [])).2
  let res := ratSolve (eqsToLinearSystem n eqs)
  res.solution.getD (List.replicate n 0)

theorem euclidStep_eq (N0 D0 : ℕ) (st : EuclidState) :
    euclidStep N0 D0 st =
      let rPrev := st.1
      let rCurr := st.2.1
      let sPrev := st.2.2.1
      let sCurr := st.2.2.2.1
      let tPrev := st.2.2.2.2.1
      let tCurr := st.2.2.2.2.2
      if decide (2 * D0 * rCurr < N0) || decide (rCurr = 0) then st
      else
        let q := rPrev / rCurr
        (rCurr, rPrev % rCurr, sCurr, sPrev + q * sCurr, tCurr, tPrev + q * tCurr) := rfl

theorem euclidReconstruct_eq_iter (N0 M0 D0 steps : ℕ) :
    euclidReconstruct N0 M0 D0 steps =
      let fin := (euclidStep N0 D0)^[steps] (N0, M0, 1, 0, 0, 1)
      Rat.divInt (fin.2.2.2.1 : ℤ) (fin.2.2.2.2.2 : ℤ) := rfl

theorem khachOptDenExp_eq (n m b : ℕ) :
    khachOptDenExp n m b = khachE0 (n + m) (2 * m + 2 * n + 1) b := rfl

theorem binSearchStep_eq (par : List LinearInequality × ℕ × ℤ) (lh : ℕ × ℕ) :
    binSearchStep par lh =
      let mid := (lh.1 + lh.2) / 2
      let row : LinearInequality := ⟨List.replicate par.2.1 par.2.2, (mid : ℤ)⟩
      if lpFeasible (par.1 ++ [row]) then (lh.1, mid) else (mid, lh.2) := rfl

theorem lpOptVal_eq (n : ℕ) (C : List LinearInequality) :
    lpOptVal n C =
      let m := C.length
      let b := sysMaxBitSize C
      let denExp := khachOptDenExp n m b
      let T := 2 * denExp + 4
      let twoPowTNat : ℕ := 2 ^ T
      let twoPowT : ℤ := (2 : ℤ) ^ T
      let steps := T + n + 4
      let lh := (binSearchStep (C, n, twoPowT))^[steps] (0, n * twoPowTNat)
      let lo := lh.1
      let intPart := lo / twoPowTNat
      let rem := lo % twoPowTNat
      let N0 := 2 ^ (T + 1)
      let M0 := 2 * rem + 1
      let D0 := 2 ^ denExp
      (intPart : ℚ) + euclidReconstruct N0 M0 D0 (2 * (T + 4)) := rfl

theorem negIneq_eq (c : LinearInequality) :
    negIneq c = ⟨c.coeffs.map Neg.neg, -c.bound⟩ := rfl

theorem negIneq_coeffs (c : LinearInequality) :
    (negIneq c).coeffs = c.coeffs.map Neg.neg := rfl

theorem negIneq_bound (c : LinearInequality) :
    (negIneq c).bound = -c.bound := rfl

theorem tightenStep_eq (st : List LinearInequality × List LinearInequality)
    (c : LinearInequality) :
    tightenStep st c =
      let negC := negIneq c
      if lpFeasible (st.1 ++ [negC]) then (st.1 ++ [negC], st.2 ++ [c]) else st := rfl

theorem eqsToLinearSystem_eq (n : ℕ) (eqs : List LinearInequality) :
    eqsToLinearSystem n eqs =
      ⟨⟨eqs.length, n,
          eqs.map fun c => (List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)⟩,
        eqs.map fun c => (c.bound : ℚ)⟩ := rfl

theorem lpMinimizeUnitBox_eq (n : ℕ) (C : List LinearInequality) :
    lpMinimizeUnitBox n C =
      let vStar := lpOptVal n C
      let optRow : LinearInequality := ⟨List.replicate n (vStar.den : ℤ), vStar.num⟩
      let C_opt := C ++ [optRow]
      let eqs := (C_opt.foldl tightenStep (C_opt, [])).2
      (ratSolve (eqsToLinearSystem n eqs)).solution.getD (List.replicate n 0) := rfl

end ExecutableOptDefs

section EuclidProofs

/-- For `0 < b < a`, `2 * (a % b) < a`. -/
private theorem two_mul_mod_lt {a b : ℕ} (hb : 0 < b) (hba : b < a) : 2 * (a % b) < a := by
  by_cases h : 2 * b ≤ a
  · have hlt := Nat.mod_lt a hb
    omega
  · have hq : a / b = 1 := by
      have h1 : 1 ≤ a / b := Nat.div_pos hba.le hb
      have h2 : a / b < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hdiv := Nat.div_add_mod a b
    rw [hq, mul_one] at hdiv
    omega

/-- Invariant of `euclidStep`, including exact bounds `≤ N0` on all 6 entries. -/
theorem euclidStep_inv (N0 M0 D0 : ℕ) (hM0_pos : 0 < M0) (hM0_lt : M0 < N0) :
    ∀ k : ℕ,
      let st := (euclidStep N0 D0)^[k] (N0, M0, 1, 0, 0, 1)
      let rPrev := st.1; let rCurr := st.2.1
      let sPrev := st.2.2.1; let sCurr := st.2.2.2.1
      let tPrev := st.2.2.2.2.1; let tCurr := st.2.2.2.2.2
      rPrev ≤ N0 ∧ rCurr ≤ N0 ∧ sPrev ≤ N0 ∧ sCurr ≤ N0 ∧ tPrev ≤ N0 ∧ tCurr ≤ N0 ∧
      0 < tCurr ∧ rCurr < rPrev ∧
      rPrev * tCurr + rCurr * tPrev = N0 ∧
      (tCurr = 1 ∨ N0 ≤ 2 * D0 * rPrev) ∧
      (∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        (tCurr : ℤ) * (M0 : ℤ) - (sCurr : ℤ) * (N0 : ℤ) = σ * (rCurr : ℤ) ∧
        (tPrev : ℤ) * (M0 : ℤ) - (sPrev : ℤ) * (N0 : ℤ) = (-σ) * (rPrev : ℤ)) ∧
      (2 * D0 * rCurr < N0 ∨ 2 ^ k * (rPrev * rCurr) ≤ N0 * M0) := by
  intro k
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    refine ⟨le_rfl, hM0_lt.le, by omega, by omega, by omega, by omega, by omega, hM0_lt,
      by ring, Or.inl rfl, ⟨1, Or.inl rfl, by ring, by ring⟩, Or.inr (by simp)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set st := (euclidStep N0 D0)^[k] (N0, M0, 1, 0, 0, 1)
    rcases ih with ⟨hrP, hrC, hsP, hsC, htP, htC, htC_pos, hlt, hdet, hprev_bd,
      ⟨σ, hσ, hbezC, hbezP⟩, hterm⟩
    unfold euclidStep
    dsimp only
    by_cases hstop : (decide (2 * D0 * st.2.1 < N0) || decide (st.2.1 = 0)) = true
    · simp only [hstop, ↓reduceIte]
      have hterm' : 2 * D0 * st.2.1 < N0 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
        rcases hstop with h | h
        · exact h
        · rw [h]; omega
      exact ⟨hrP, hrC, hsP, hsC, htP, htC, htC_pos, hlt, hdet, hprev_bd, ⟨σ, hσ, hbezC, hbezP⟩,
        Or.inl hterm'⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hstop
      obtain ⟨hnot_small, hrC_ne0⟩ := hstop
      have hrC_pos : 0 < st.2.1 := Nat.pos_of_ne_zero hrC_ne0
      let q := st.1 / st.2.1
      let rNext := st.1 % st.2.1
      let sNext := st.2.2.1 + q * st.2.2.2.1
      let tNext := st.2.2.2.2.1 + q * st.2.2.2.2.2
      have hdiv : st.2.1 * q + rNext = st.1 := Nat.div_add_mod st.1 st.2.1
      have hq_pos : 1 ≤ q := Nat.div_pos hlt.le hrC_pos
      have hrNext_lt : rNext < st.2.1 := Nat.mod_lt st.1 hrC_pos
      have hdet' : st.2.1 * tNext + rNext * st.2.2.2.2.2 = N0 := by
        dsimp only [tNext]
        have : st.2.1 * (st.2.2.2.2.1 + q * st.2.2.2.2.2) + rNext * st.2.2.2.2.2 =
            (st.2.1 * q + rNext) * st.2.2.2.2.2 + st.2.1 * st.2.2.2.2.1 := by ring
        rw [this, hdiv, hdet]
      have htNext_pos : 0 < tNext := by
        dsimp only [tNext]
        have : 1 ≤ q * st.2.2.2.2.2 := Nat.mul_pos hq_pos htC_pos
        omega
      have htNext_le : tNext ≤ N0 := by
        have h1 : 1 * tNext ≤ st.2.1 * tNext := Nat.mul_le_mul_right tNext hrC_pos
        omega
      have hbezNext : (tNext : ℤ) * (M0 : ℤ) - (sNext : ℤ) * (N0 : ℤ) = (-σ) * (rNext : ℤ) := by
        have hdivZ : (rNext : ℤ) = (st.1 : ℤ) - (q : ℤ) * (st.2.1 : ℤ) := by
          have : (st.2.1 : ℤ) * (q : ℤ) + (rNext : ℤ) = (st.1 : ℤ) := by exact_mod_cast hdiv
          linarith
        dsimp only [tNext, sNext]
        push_cast
        have halg : ((st.2.2.2.2.1 : ℤ) + (q : ℤ) * (st.2.2.2.2.2 : ℤ)) * (M0 : ℤ) -
            ((st.2.2.1 : ℤ) + (q : ℤ) * (st.2.2.2.1 : ℤ)) * (N0 : ℤ) =
            ((st.2.2.2.2.1 : ℤ) * (M0 : ℤ) - (st.2.2.1 : ℤ) * (N0 : ℤ)) +
              (q : ℤ) * ((st.2.2.2.2.2 : ℤ) * (M0 : ℤ) - (st.2.2.2.1 : ℤ) * (N0 : ℤ)) := by ring
        rw [halg, hbezP, hbezC, hdivZ]
        ring
      have hsNext_le : sNext ≤ N0 := by
        have hN0_pos : (0 : ℤ) < (N0 : ℤ) := by omega
        have habs : (sNext : ℤ) * (N0 : ℤ) ≤ (tNext : ℤ) * (M0 : ℤ) + (rNext : ℤ) := by
          rcases hσ with rfl | rfl <;> linarith only [hbezNext]
        have h1 : (tNext : ℤ) * (M0 : ℤ) + (rNext : ℤ) ≤ (N0 : ℤ) * ((N0 : ℤ) - 1) + (N0 : ℤ) := by
          have hM : (M0 : ℤ) ≤ (N0 : ℤ) - 1 := by omega
          have hT : (tNext : ℤ) ≤ (N0 : ℤ) := by exact_mod_cast htNext_le
          have hR : (rNext : ℤ) ≤ (N0 : ℤ) := by
            have : rNext ≤ N0 := hrNext_lt.le.trans hrC
            exact_mod_cast this
          have hm : (tNext : ℤ) * (M0 : ℤ) ≤ (N0 : ℤ) * ((N0 : ℤ) - 1) :=
            mul_le_mul hT hM (by omega) (by omega)
          linarith only [hm, hR]
        have h2 : (sNext : ℤ) * (N0 : ℤ) ≤ (N0 : ℤ) * (N0 : ℤ) := by linarith only [habs, h1]
        have h3 : (sNext : ℤ) ≤ (N0 : ℤ) := le_of_mul_le_mul_right h2 hN0_pos
        exact_mod_cast h3
      have hterm' : 2 * D0 * rNext < N0 ∨ 2 ^ (k + 1) * (st.2.1 * rNext) ≤ N0 * M0 := by
        rcases hterm with hlt' | hpow'
        · omega
        · right
          have hhalf : 2 * rNext < st.1 := two_mul_mod_lt hrC_pos hlt
          have hmul : 2 * (st.2.1 * rNext) ≤ st.1 * st.2.1 :=
            calc 2 * (st.2.1 * rNext) = (2 * rNext) * st.2.1 := by ring
              _ ≤ st.1 * st.2.1 := Nat.mul_le_mul_right _ hhalf.le
          calc 2 ^ (k + 1) * (st.2.1 * rNext)
              = 2 ^ k * (2 * (st.2.1 * rNext)) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k * (st.1 * st.2.1) := Nat.mul_le_mul_left _ hmul
            _ ≤ N0 * M0 := hpow'
      refine ⟨hrC, hrNext_lt.le.trans hrC, hsC, hsNext_le, htC, htNext_le, htNext_pos, hrNext_lt,
        hdet', Or.inr hnot_small, ⟨-σ, by rcases hσ with rfl | rfl <;> simp, hbezNext, by
          simpa using hbezC⟩, hterm'⟩

/-- **Exact rational reconstruction**: if `P / d ∈ [0, 1]` (`1 ≤ d ≤ D0`), `4 * D0 ^ 2 < N0`,
`0 < M0 < N0`, `|P / d - M0 / N0| ≤ 1 / N0`, and `N0 * M0 < 2 ^ steps`, then
`euclidReconstruct N0 M0 D0 steps = P / d`. -/
theorem euclidReconstruct_eq {N0 M0 D0 steps : ℕ} {P d : ℕ}
    (hd_pos : 0 < d) (hd_le : d ≤ D0) (hD0_pos : 0 < D0)
    (hM0_pos : 0 < M0) (hM0_lt : M0 < N0)
    (hN0_big : 4 * D0 ^ 2 < N0) (hsteps : N0 * M0 < 2 ^ steps)
    (happrox : |(P : ℚ) / (d : ℚ) - (M0 : ℚ) / (N0 : ℚ)| ≤ 1 / (N0 : ℚ)) :
    euclidReconstruct N0 M0 D0 steps = (P : ℚ) / (d : ℚ) := by
  unfold euclidReconstruct
  obtain ⟨_, _, _, _, _, _, htC_pos, hlt, hdet, hprev_bd, ⟨σ, hσ, hbezC, _⟩, hterm⟩ :=
    euclidStep_inv N0 M0 D0 hM0_pos hM0_lt steps
  set fin := (euclidStep N0 D0)^[steps] (N0, M0, 1, 0, 0, 1)
  have hN0_pos : 0 < N0 := by omega
  have hsmall : 2 * D0 * fin.2.1 < N0 := by
    rcases hterm with h | hpow
    · exact h
    · by_contra hge
      push Not at hge
      have hpos_r : 1 ≤ fin.2.1 := by
        by_contra h0
        have h0' : fin.2.1 = 0 := by omega
        rw [h0', mul_zero] at hge
        omega
      have hpos_p : 1 ≤ fin.1 := by omega
      have hprod : 1 ≤ fin.1 * fin.2.1 := Nat.mul_pos hpos_p hpos_r
      have h1 : 2 ^ steps ≤ 2 ^ steps * (fin.1 * fin.2.1) := Nat.le_mul_of_pos_right _ hprod
      exact absurd (h1.trans hpow) (not_le.mpr hsteps)
  have htC_le : fin.2.2.2.2.2 ≤ 2 * D0 := by
    rcases hprev_bd with h1 | hprev
    · rw [h1]; omega
    · have h1 : fin.1 * fin.2.2.2.2.2 ≤ N0 := Nat.le_of_add_right_le hdet.le
      have h2 : N0 ≤ fin.1 * (2 * D0) := by rw [mul_comm]; exact hprev
      have hmul : N0 * fin.2.2.2.2.2 ≤ N0 * (2 * D0) :=
        calc N0 * fin.2.2.2.2.2
            ≤ (fin.1 * (2 * D0)) * fin.2.2.2.2.2 := Nat.mul_le_mul_right _ h2
          _ = (2 * D0) * (fin.1 * fin.2.2.2.2.2) := by ring
          _ ≤ (2 * D0) * N0 := Nat.mul_le_mul_left _ h1
          _ = N0 * (2 * D0) := mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hmul hN0_pos
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have htQ : (0 : ℚ) < (fin.2.2.2.2.2 : ℚ) := Nat.cast_pos.mpr htC_pos
  have hN0Q : (0 : ℚ) < (N0 : ℚ) := Nat.cast_pos.mpr hN0_pos
  have hbezQ : |(M0 : ℚ) / (N0 : ℚ) - (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ)| =
      (fin.2.1 : ℚ) / ((fin.2.2.2.2.2 : ℚ) * (N0 : ℚ)) := by
    have h1 : (fin.2.2.2.2.2 : ℚ) * (M0 : ℚ) - (fin.2.2.2.1 : ℚ) * (N0 : ℚ) =
        (σ : ℚ) * (fin.2.1 : ℚ) := by exact_mod_cast hbezC
    have h2 : (M0 : ℚ) / (N0 : ℚ) - (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ) =
        ((σ : ℚ) * (fin.2.1 : ℚ)) / ((fin.2.2.2.2.2 : ℚ) * (N0 : ℚ)) := by
      rw [← h1]; field_simp
    rw [h2, abs_div, abs_mul, abs_of_pos (mul_pos htQ hN0Q)]
    rcases hσ with rfl | rfl <;> simp
  have hdiff_lt : |(P : ℚ) / (d : ℚ) - (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ)| <
      1 / ((d : ℚ) * (fin.2.2.2.2.2 : ℚ)) := by
    have htri : |(P : ℚ) / (d : ℚ) - (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ)| ≤
        |(P : ℚ) / (d : ℚ) - (M0 : ℚ) / (N0 : ℚ)| +
        |(M0 : ℚ) / (N0 : ℚ) - (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ)| :=
      abs_sub_le _ _ _
    rw [hbezQ] at htri
    have hpart1 : (d : ℚ) * (fin.2.2.2.2.2 : ℚ) * (1 / (N0 : ℚ)) < 1 / 2 := by
      have h1 : (d : ℚ) * (fin.2.2.2.2.2 : ℚ) ≤ 2 * (D0 : ℚ) ^ 2 := by
        have hnat : d * fin.2.2.2.2.2 ≤ 2 * D0 ^ 2 :=
          calc d * fin.2.2.2.2.2 ≤ D0 * (2 * D0) := Nat.mul_le_mul hd_le htC_le
            _ = 2 * D0 ^ 2 := by ring
        have hQ : ((d * fin.2.2.2.2.2 : ℕ) : ℚ) ≤ ((2 * D0 ^ 2 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hQ; exact hQ
      have h2 : 4 * (D0 : ℚ) ^ 2 < (N0 : ℚ) := by
        have hQ : ((4 * D0 ^ 2 : ℕ) : ℚ) < (N0 : ℚ) := by exact_mod_cast hN0_big
        push_cast at hQ; exact hQ
      rw [mul_one_div, div_lt_div_iff₀ hN0Q (by norm_num)]
      linarith only [h1, h2]
    have hpart2 : (d : ℚ) * (fin.2.2.2.2.2 : ℚ) *
        ((fin.2.1 : ℚ) / ((fin.2.2.2.2.2 : ℚ) * (N0 : ℚ))) < 1 / 2 := by
      have h1 : (d : ℚ) * (fin.2.2.2.2.2 : ℚ) *
          ((fin.2.1 : ℚ) / ((fin.2.2.2.2.2 : ℚ) * (N0 : ℚ))) =
          ((d : ℚ) * (fin.2.1 : ℚ)) / (N0 : ℚ) := by
        field_simp
      rw [h1, div_lt_div_iff₀ hN0Q (by norm_num)]
      have hnat : 2 * (d * fin.2.1) < N0 :=
        calc 2 * (d * fin.2.1) = 2 * d * fin.2.1 := by ring
          _ ≤ 2 * D0 * fin.2.1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd_le)
          _ < N0 := hsmall
      have hQ : ((2 * (d * fin.2.1) : ℕ) : ℚ) < (N0 : ℚ) := by exact_mod_cast hnat
      push_cast at hQ; linarith only [hQ]
    have hprod_lt : (d : ℚ) * (fin.2.2.2.2.2 : ℚ) *
        |(P : ℚ) / (d : ℚ) - (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ)| < 1 := by
      have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add happrox le_rfl))
        (mul_pos hdQ htQ).le
      rw [mul_add] at hmul
      linarith only [hmul, hpart1, hpart2]
    rw [lt_div_iff₀' (mul_pos hdQ htQ)]
    exact hprod_lt
  have hint_zero : (P : ℤ) * (fin.2.2.2.2.2 : ℤ) - (d : ℤ) * (fin.2.2.2.1 : ℤ) = 0 := by
    have h1 : |((P : ℤ) * (fin.2.2.2.2.2 : ℤ) - (d : ℤ) * (fin.2.2.2.1 : ℤ) : ℤ)| < (1 : ℚ) := by
      have hrew : ((P : ℚ) * (fin.2.2.2.2.2 : ℚ) - (d : ℚ) * (fin.2.2.2.1 : ℚ)) =
          ((d : ℚ) * (fin.2.2.2.2.2 : ℚ)) *
            ((P : ℚ) / (d : ℚ) - (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ)) := by
        field_simp
      have h2 : |(P : ℚ) * (fin.2.2.2.2.2 : ℚ) - (d : ℚ) * (fin.2.2.2.1 : ℚ)| < 1 := by
        rw [hrew, abs_mul, abs_of_pos (mul_pos hdQ htQ)]
        exact (lt_div_iff₀' (mul_pos hdQ htQ)).mp hdiff_lt
      exact_mod_cast h2
    have hZ : |(P : ℤ) * (fin.2.2.2.2.2 : ℤ) - (d : ℤ) * (fin.2.2.2.1 : ℤ)| < 1 := by
      exact_mod_cast h1
    have hltZ := abs_lt.mp hZ
    omega
  have hdivInt : Rat.divInt (fin.2.2.2.1 : ℤ) (fin.2.2.2.2.2 : ℤ) =
      (fin.2.2.2.1 : ℚ) / (fin.2.2.2.2.2 : ℚ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [hdivInt, div_eq_div_iff htQ.ne' hdQ.ne']
  have hQ : (P : ℚ) * (fin.2.2.2.2.2 : ℚ) - (d : ℚ) * (fin.2.2.2.1 : ℚ) = 0 := by
    exact_mod_cast hint_zero
  linarith

end EuclidProofs

section PrimalDualAndBinSearch

/-- **Primal-dual optimal denominator bound**: for a feasible unit-box LP `C` (`1 ≤ n`,
`∀ c ∈ C, c.coeffs.length ≤ n`), there exists an optimal rational solution `p / d` minimizing
`∑ j, x j` with `1 ≤ d ≤ 2 ^ khachOptDenExp n C.length (sysMaxBitSize C)`. -/
private theorem exists_opt_with_bounded_den {n : ℕ}
    {C : List LinearInequality} (hn : ∀ c ∈ C, c.coeffs.length ≤ n)
    (hfeas : C ∈ LPFeasibility)
    (hbox : ∀ x : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        (fun i => (LPFeasibility.rhs C i : ℚ)) →
      ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) :
    let m := C.length
    let b := sysMaxBitSize C
    ∃ (d : ℕ) (p : Fin n → ℚ),
      0 < d ∧ d ≤ 2 ^ khachOptDenExp n m b ∧
      (∃ P : ℕ, (∑ j : Fin n, p j) = (P : ℚ) / (d : ℚ)) ∧
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ p ≤
        fun i => (LPFeasibility.rhs C i : ℚ)) ∧
      ∀ y : Fin n → ℚ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ y ≤
          (fun i => (LPFeasibility.rhs C i : ℚ)) →
        ∑ j : Fin n, p j ≤ ∑ j : Fin n, y j := by
  intro m b
  set A := LPFeasibility.matrix C n
  set rhs := LPFeasibility.rhs C
  set AQ : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  set rhsQ : Fin m → ℚ := fun i => (rhs i : ℚ)
  set cObj : Fin n → ℚ := fun _ => -1
  have hP : ∃ x : Fin n → ℚ, AQ *ᵥ x ≤ rhsQ := (LPFeasibility.mem_iff_exists_mulVec_le hn).mp hfeas
  have hbdd : BddAbove ((cObj ⬝ᵥ ·) '' {x : Fin n → ℚ | AQ *ᵥ x ≤ rhsQ}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hnn : 0 ≤ ∑ j : Fin n, x j := Finset.sum_nonneg fun j _ => (hbox x hx j).1
    have hdot : cObj ⬝ᵥ x = -(∑ j : Fin n, x j) := by
      simp [cObj, dotProduct]
    dsimp only
    rw [hdot]
    linarith
  obtain ⟨x₀, y₀, hx₀, hy₀, hy₀A, hy₀_eq⟩ := Matrix.exists_dual_eq_of_bddAbove AQ rhsQ cObj hP hbdd
  -- Build the combined primal-dual integer matrix `M` with `n + m` cols and `2m + 2n + 1` rows.
  let M : Matrix ((Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) ⊕ Unit) (Fin n ⊕ Fin m) ℤ :=
    Matrix.of fun r col =>
    match r, col with
    | .inl (.inl i), .inl j => A i j
    | .inl (.inl _), .inr _ => 0
    | .inl (.inr _), .inl _ => 0
    | .inl (.inr i), .inr i' => if i = i' then -1 else 0
    | .inr (.inl (.inl _)), .inl _ => 0
    | .inr (.inl (.inl j)), .inr i => A i j
    | .inr (.inl (.inr _)), .inl _ => 0
    | .inr (.inl (.inr j)), .inr i => -A i j
    | .inr (.inr ()), .inl _ => 1
    | .inr (.inr ()), .inr i => rhs i
  let brhs : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) ⊕ Unit → ℤ := fun r =>
    match r with
    | .inl (.inl i) => rhs i
    | .inl (.inr _) => 0
    | .inr (.inl (.inl _)) => -1
    | .inr (.inl (.inr _)) => 1
    | .inr (.inr ()) => 0
  obtain ⟨hb1, hCbounds⟩ := sysMaxBitSize_bounds C
  have hA_le : ∀ i j, |A i j| ≤ ((2 ^ b : ℕ) : ℤ) := fun i j => by
    simp only [A, LPFeasibility.matrix, Matrix.of_apply]
    by_cases hj : j.1 < C[i.1].coeffs.length
    · exact (hCbounds _ (List.getElem_mem i.2)).2 _ (List.getD_mem 0 hj) |>.le
    · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
  have hrhs_le : ∀ i, |rhs i| ≤ ((2 ^ b : ℕ) : ℤ) := fun i =>
    (hCbounds _ (List.getElem_mem i.2)).1.le
  have h1_le : (1 : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hM_le : ∀ r col, |M r col| ≤ ((2 ^ b : ℕ) : ℤ) := by
    rintro ((i | i) | (j | j) | ⟨⟩) (k | l) <;> simp only [M, Matrix.of_apply]
    · exact hA_le i k
    · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity
    · split_ifs
      · rw [abs_neg, abs_one]; exact h1_le
      · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity
    · exact hA_le l j
    · rw [abs_zero]; positivity
    · rw [abs_neg]; exact hA_le l j
    · simpa using h1_le
    · exact hrhs_le l
  have hbrhs_le : ∀ r, |brhs r| ≤ ((2 ^ b : ℕ) : ℤ) := by
    rintro ((i | i) | (j | j) | ⟨⟩) <;> simp only [brhs]
    · exact hrhs_le i
    · rw [abs_zero]; positivity
    · simpa using h1_le
    · simpa using h1_le
    · rw [abs_zero]; positivity
  -- Verify `Sum.elim x₀ y₀` satisfies `M *ᵥ z ≤ brhs`.
  have hz_feas : M.map (Int.cast : ℤ → ℚ) *ᵥ Sum.elim x₀ y₀ ≤ fun r => (brhs r : ℚ) := by
    rintro ((i | i) | (j | j) | ⟨⟩)
    · have hi := hx₀ i
      simpa [M, brhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, AQ, rhsQ] using hi
    · have hi : 0 ≤ y₀ i := hy₀ i
      simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, apply_ite (Int.cast : ℤ → ℚ), Int.cast_neg, Int.cast_one,
        ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
    · have hj := congrFun hy₀A j
      simp only [Matrix.vecMul, dotProduct, AQ, cObj, Matrix.map_apply] at hj
      simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, Int.cast_neg, Int.cast_one]
      have hcomm : ∑ i : Fin m, (A i j : ℚ) * y₀ i = ∑ i : Fin m, y₀ i * (A i j : ℚ) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]; linarith
    · have hj := congrFun hy₀A j
      simp only [Matrix.vecMul, dotProduct, AQ, cObj, Matrix.map_apply] at hj
      simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, Int.cast_neg, Int.cast_one, neg_mul,
        Finset.sum_neg_distrib]
      have hcomm : ∑ i : Fin m, (A i j : ℚ) * y₀ i = ∑ i : Fin m, y₀ i * (A i j : ℚ) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]; linarith
    · simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_one, one_mul, Int.cast_zero]
      have h1 : y₀ ⬝ᵥ rhsQ = ∑ i : Fin m, (rhs i : ℚ) * y₀ i := by
        simp only [dotProduct, rhsQ]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2 : cObj ⬝ᵥ x₀ = -(∑ j : Fin n, x₀ j) := by simp [cObj, dotProduct]
      linarith
  obtain ⟨dZ, pqZ, hdZ, hMpq, hdZ_bd, _⟩ := Matrix.exists_int_mulVec_le hM_le hbrhs_le hz_feas
  have hcard_col : Fintype.card (Fin n ⊕ Fin m) = n + m := by simp
  have hcard_row : Fintype.card ((Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) ⊕ Unit) = 2 * m + 2 * n + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  rw [hcard_col, hcard_row] at hdZ_bd
  have hK := (khachE0_dominates (n + m) (2 * m + 2 * n + 1) b hb1).1
  have hd_nat_pos : 0 < dZ.toNat := by omega
  have hd_toNat : (dZ.toNat : ℤ) = dZ := Int.toNat_of_nonneg hdZ.le
  have hd_le : dZ.toNat ≤ 2 ^ khachOptDenExp n m b := by
    have h1 : dZ ≤ ((2 ^ khachOptDenExp n m b : ℕ) : ℤ) :=
      hdZ_bd.trans (by unfold khachOptDenExp; exact_mod_cast hK)
    omega
  have hdQ : (0 : ℚ) < (dZ.toNat : ℚ) := Nat.cast_pos.mpr hd_nat_pos
  let xOpt : Fin n → ℚ := fun j => (pqZ (.inl j) : ℚ) / (dZ.toNat : ℚ)
  let yOpt : Fin m → ℚ := fun i => (pqZ (.inr i) : ℚ) / (dZ.toNat : ℚ)
  have hxOpt_feas : AQ *ᵥ xOpt ≤ rhsQ := fun i => by
    have h := hMpq (.inl (.inl i))
    simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul] at h
    have hQ : ∑ j : Fin n, (A i j : ℚ) * (pqZ (.inl j) : ℚ) ≤ (dZ.toNat : ℚ) * (rhs i : ℚ) := by
      rw [← hd_toNat] at h; exact_mod_cast h
    have hmul : (AQ *ᵥ xOpt) i * (dZ.toNat : ℚ) =
        ∑ j : Fin n, (A i j : ℚ) * (pqZ (.inl j) : ℚ) := by
      simp only [AQ, xOpt, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc, div_mul_cancel₀ _ hdQ.ne']
    exact le_of_mul_le_mul_right (by rw [hmul, mul_comm (rhsQ i)]; exact hQ) hdQ
  have hyOpt_nn : 0 ≤ yOpt := fun i => by
    have h := hMpq (.inl (.inr i))
    simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero] at h
    have hp : (0 : ℚ) ≤ (pqZ (.inr i) : ℚ) := by exact_mod_cast (by omega : 0 ≤ pqZ (.inr i))
    exact div_nonneg hp hdQ.le
  have hyOpt_A : yOpt ᵥ* AQ = cObj := by
    funext j
    have h1 := hMpq (.inr (.inl (.inl j)))
    have h2 := hMpq (.inr (.inl (.inr j)))
    simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
      Pi.smul_apply, smul_eq_mul, mul_neg, mul_one] at h1 h2
    have heqZ : ∑ i : Fin m, A i j * pqZ (.inr i) = -dZ := by omega
    have heqQ : ∑ i : Fin m, (pqZ (.inr i) : ℚ) * (A i j : ℚ) = -(dZ.toNat : ℚ) := by
      have : ∑ i : Fin m, pqZ (.inr i) * A i j = -(dZ.toNat : ℤ) := by
        rw [hd_toNat, ← heqZ]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      exact_mod_cast this
    simp only [Matrix.vecMul, dotProduct, yOpt, AQ, cObj, Matrix.map_apply]
    have hmul : (∑ i : Fin m, (pqZ (.inr i) : ℚ) / (dZ.toNat : ℚ) * (A i j : ℚ)) * (dZ.toNat : ℚ) =
        -(dZ.toNat : ℚ) := by
      rw [Finset.sum_mul, ← heqQ]
      refine Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hdQ.ne']
    exact mul_right_cancel₀ hdQ.ne' (by rw [hmul]; ring)
  have hstrong : ∑ j : Fin n, xOpt j + yOpt ⬝ᵥ rhsQ ≤ 0 := by
    have h := hMpq (.inr (.inr ()))
    simp only [M, brhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      one_mul, Pi.smul_apply, smul_eq_mul, mul_zero] at h
    have hQ : (∑ j : Fin n, (pqZ (.inl j) : ℚ)) +
        ∑ i : Fin m, (rhs i : ℚ) * (pqZ (.inr i) : ℚ) ≤ 0 := by
      exact_mod_cast h
    have hdiv := div_le_div_of_nonneg_right hQ hdQ.le
    rw [zero_div, add_div, Finset.sum_div, Finset.sum_div] at hdiv
    have h1 : yOpt ⬝ᵥ rhsQ = ∑ i : Fin m, (rhs i : ℚ) * (pqZ (.inr i) : ℚ) / (dZ.toNat : ℚ) := by
      simp only [dotProduct, yOpt, rhsQ]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [← h1] at hdiv
    exact hdiv
  have hopt_xOpt : ∀ y : Fin n → ℚ, AQ *ᵥ y ≤ rhsQ → ∑ j : Fin n, xOpt j ≤ ∑ j : Fin n, y j := by
    intro y hy
    have hweak := Matrix.dotProduct_le_dotProduct_of_mulVec_le hy hyOpt_nn hyOpt_A
    have hdot : cObj ⬝ᵥ y = -(∑ j : Fin n, y j) := by simp [cObj, dotProduct]
    rw [hdot] at hweak
    linarith
  have hsum_nn : 0 ≤ ∑ j : Fin n, pqZ (.inl j) := by
    have hnnQ : 0 ≤ ∑ j : Fin n, xOpt j := Finset.sum_nonneg fun j _ => (hbox xOpt hxOpt_feas j).1
    have hmul : (∑ j : Fin n, xOpt j) * (dZ.toNat : ℚ) = ∑ j : Fin n, (pqZ (.inl j) : ℚ) := by
      simp only [xOpt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => div_mul_cancel₀ _ hdQ.ne'
    have hQ : (0 : ℚ) ≤ ((∑ j : Fin n, pqZ (.inl j) : ℤ) : ℚ) := by
      push_cast; rw [← hmul]; exact mul_nonneg hnnQ hdQ.le
    exact_mod_cast hQ
  refine ⟨dZ.toNat, xOpt, hd_nat_pos, hd_le, ⟨(∑ j : Fin n, pqZ (.inl j)).toNat, ?_⟩,
    hxOpt_feas, hopt_xOpt⟩
  have hcast : (((∑ j : Fin n, pqZ (.inl j)).toNat : ℕ) : ℚ) = ∑ j : Fin n, (pqZ (.inl j) : ℚ) := by
    have : ((∑ j : Fin n, pqZ (.inl j)).toNat : ℤ) = ∑ j : Fin n, pqZ (.inl j) :=
      Int.toNat_of_nonneg hsum_nn
    have hQ : (((∑ j : Fin n, pqZ (.inl j)).toNat : ℕ) : ℚ) =
        ((∑ j : Fin n, pqZ (.inl j) : ℤ) : ℚ) := by exact_mod_cast this
    simpa using hQ
  rw [hcast, Finset.sum_div]

/-- Feasibility of `C ++ [⟨List.replicate n D, num⟩]` iff `C` has a feasible point with
`∑ j, x j ≤ num / D`. -/
private theorem lpFeasible_append_sum_le {n : ℕ} {C : List LinearInequality}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) {D : ℤ} (hD : 0 < D) (num : ℤ) :
    lpFeasible (C ++ [⟨List.replicate n D, num⟩]) = true ↔
      ∃ x : Fin n → ℚ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
          (fun i => (LPFeasibility.rhs C i : ℚ)) ∧
        ∑ j : Fin n, x j ≤ (num : ℚ) / (D : ℚ) := by
  rw [lpFeasible_eq_true_iff]
  have hn' : ∀ c ∈ C ++ [⟨List.replicate n D, num⟩], c.coeffs.length ≤ n := fun c hc => by
    rcases List.mem_append.mp hc with hcC | hcs
    · exact hn c hcC
    · rw [List.mem_singleton.mp hcs]; simp
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j.1, ?_, ?_⟩
    · have hC : C ∈ LPFeasibility := ⟨x, fun c hc => hx c (List.mem_append_left _ hc)⟩
      intro i
      have hrow := hx C[i.1] (List.mem_append_left _ (List.getElem_mem i.2))
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply,
        LPFeasibility.rhs]
      rw [Fin.sum_univ_eq_sum_range (fun j => (C[i.1].coeffs.getD j 0 : ℚ) * x j) n]
      have hsum_eq : ∑ j ∈ Finset.range C[i.1].coeffs.length, (C[i.1].coeffs.getD j 0 : ℚ) * x j =
          ∑ j ∈ Finset.range n, (C[i.1].coeffs.getD j 0 : ℚ) * x j := by
        refine Finset.sum_subset (Finset.range_mono (hn _ (List.getElem_mem i.2))) fun j _ hj => ?_
        rw [Finset.mem_range] at hj
        rw [List.getD_eq_default _ _ (not_lt.mp hj), Int.cast_zero, zero_mul]
      rw [← hsum_eq]
      exact hrow
    · have hsum :=
        hx ⟨List.replicate n D, num⟩ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      simp only [List.length_replicate] at hsum
      have heq : ∑ j ∈ Finset.range n, ((List.replicate n D).getD j 0 : ℚ) * x j =
          (D : ℚ) * ∑ j : Fin n, x j.1 := by
        rw [Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
      rw [heq] at hsum
      exact (le_div_iff₀' hDQ).mpr hsum
  · rintro ⟨x, hxC, hxsum⟩
    refine ⟨fun j => if h : j < n then x ⟨j, h⟩ else 0, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hcC | hcs
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcC
      have hrow := hxC ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply,
        LPFeasibility.rhs] at hrow
      have h2 : ∑ j : Fin n, (C[i].coeffs.getD j.1 0 : ℚ) *
          (if h : j.1 < n then x ⟨j.1, h⟩ else 0) =
          ∑ j : Fin n, (C[i].coeffs.getD j.1 0 : ℚ) * x j :=
        Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [← h2, Fin.sum_univ_eq_sum_range (fun j => (C[i].coeffs.getD j 0 : ℚ) *
        if h : j < n then x ⟨j, h⟩ else 0) n] at hrow
      have hsub : ∑ j ∈ Finset.range C[i].coeffs.length,
            (C[i].coeffs.getD j 0 : ℚ) * (if h : j < n then x ⟨j, h⟩ else 0) =
          ∑ j ∈ Finset.range n,
            (C[i].coeffs.getD j 0 : ℚ) * (if h : j < n then x ⟨j, h⟩ else 0) := by
        refine Finset.sum_subset (Finset.range_mono (hn _ hcC)) fun j _ hj => ?_
        rw [Finset.mem_range] at hj
        rw [List.getD_eq_default _ _ (not_lt.mp hj), Int.cast_zero, zero_mul]
      rw [hsub]
      exact hrow
    · rw [List.mem_singleton.mp hcs]
      simp only [List.length_replicate]
      have hrew : (D : ℚ) * ∑ j : Fin n, x j =
          (D : ℚ) * ∑ j : Fin n, (if h : j.1 < n then x ⟨j.1, h⟩ else 0) := by
        congr 1; exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      have hcalc : ∑ j ∈ Finset.range n, ((List.replicate n D).getD j 0 : ℚ) *
            (if h : j < n then x ⟨j, h⟩ else 0) = (D : ℚ) * ∑ j : Fin n, x j := by
        rw [hrew, Fin.sum_univ_eq_sum_range (fun j => if h : j < n then x ⟨j, h⟩ else 0) n,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
      rw [hcalc]
      exact (le_div_iff₀' hDQ).mp hxsum

/-- Binary search invariant for `binSearchStep` parameterized by an abstract scale `T`. -/
private theorem binSearchStep_inv {n T : ℕ} {C : List LinearInequality}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n)
    {x_opt : Fin n → ℚ}
    (hx_feas : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x_opt ≤
      fun i => (LPFeasibility.rhs C i : ℚ))
    (hx_opt : ∀ y : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ y ≤
        (fun i => (LPFeasibility.rhs C i : ℚ)) →
      ∑ j : Fin n, x_opt j ≤ ∑ j : Fin n, y j)
    (hv_bounds : 0 ≤ ∑ j : Fin n, x_opt j ∧ ∑ j : Fin n, x_opt j ≤ (n : ℚ)) (k : ℕ) :
    let lh := (binSearchStep (C, n, (2 : ℤ) ^ T))^[k] (0, n * 2 ^ T)
    lh.1 ≤ lh.2 ∧
    (lh.1 : ℚ) / ((2 ^ T : ℕ) : ℚ) ≤ ∑ j : Fin n, x_opt j ∧
    ∑ j : Fin n, x_opt j ≤ (lh.2 : ℚ) / ((2 ^ T : ℕ) : ℚ) ∧
    (lh.2 - lh.1 = 0 ∨ 2 ^ k * (lh.2 - lh.1 - 1) ≤ n * 2 ^ T) := by
  have h2T_pos : (0 : ℚ) < ((2 ^ T : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos T)
  have h2TZ_pos : (0 : ℤ) < (2 : ℤ) ^ T := pow_pos (by norm_num) T
  set vStar : ℚ := ∑ j : Fin n, x_opt j
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    refine ⟨Nat.zero_le _, by simp only [Nat.cast_zero, zero_div, hv_bounds.1], ?_,
      Or.inr (by omega)⟩
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ h2T_pos.ne']
    exact hv_bounds.2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨lh, hlh_eq, hle, hlo, hhi, hwid⟩ :
        ∃ lh : ℕ × ℕ, lh = (binSearchStep (C, n, (2 : ℤ) ^ T))^[k] (0, n * 2 ^ T) ∧
          lh.1 ≤ lh.2 ∧
          (lh.1 : ℚ) / ((2 ^ T : ℕ) : ℚ) ≤ vStar ∧
          vStar ≤ (lh.2 : ℚ) / ((2 ^ T : ℕ) : ℚ) ∧
          (lh.2 - lh.1 = 0 ∨ 2 ^ k * (lh.2 - lh.1 - 1) ≤ n * 2 ^ T) := ⟨_, rfl, ih⟩
    rw [← hlh_eq]
    unfold binSearchStep
    dsimp only
    set mid := (lh.1 + lh.2) / 2
    have hmid_bounds : lh.1 ≤ mid ∧ mid ≤ lh.2 := by omega
    by_cases htest : lpFeasible (C ++ [⟨List.replicate n ((2 : ℤ) ^ T), (mid : ℤ)⟩]) = true
    · simp only [htest, ↓reduceIte]
      obtain ⟨y, hyC, hysum⟩ := (lpFeasible_append_sum_le hn h2TZ_pos (mid : ℤ)).mp htest
      have hv_le : vStar ≤ (mid : ℚ) / ((2 ^ T : ℕ) : ℚ) := by
        have hcast : ((mid : ℤ) : ℚ) / (((2 : ℤ) ^ T : ℤ) : ℚ) =
            (mid : ℚ) / ((2 ^ T : ℕ) : ℚ) := by push_cast; rfl
        exact (hx_opt y hyC).trans (hcast ▸ hysum)
      refine ⟨hmid_bounds.1, hlo, hv_le, ?_⟩
      rcases hwid with h0 | hpow
      · left; omega
      · by_cases h1 : mid - lh.1 = 0
        · exact Or.inl h1
        · right
          have hhalf : 2 * (mid - lh.1 - 1) ≤ lh.2 - lh.1 - 1 := by omega
          calc 2 ^ (k + 1) * (mid - lh.1 - 1)
              = 2 ^ k * (2 * (mid - lh.1 - 1)) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k * (lh.2 - lh.1 - 1) := Nat.mul_le_mul_left _ hhalf
            _ ≤ n * 2 ^ T := hpow
    · simp only [htest, Bool.false_eq_true, ↓reduceIte]
      have hmid_lt : (mid : ℚ) / ((2 ^ T : ℕ) : ℚ) < vStar := by
        by_contra hle_mid
        push Not at hle_mid
        have hcast : ((mid : ℤ) : ℚ) / (((2 : ℤ) ^ T : ℤ) : ℚ) =
            (mid : ℚ) / ((2 ^ T : ℕ) : ℚ) := by push_cast; rfl
        exact htest ((lpFeasible_append_sum_le hn h2TZ_pos (mid : ℤ)).mpr
          ⟨x_opt, hx_feas, hcast.symm ▸ hle_mid⟩)
      refine ⟨hmid_bounds.2, hmid_lt.le, hhi, ?_⟩
      rcases hwid with h0 | hpow
      · left; omega
      · by_cases h1 : lh.2 - mid = 0
        · exact Or.inl h1
        · right
          have hhalf : 2 * (lh.2 - mid - 1) ≤ lh.2 - lh.1 - 1 := by omega
          calc 2 ^ (k + 1) * (lh.2 - mid - 1)
              = 2 ^ k * (2 * (lh.2 - mid - 1)) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k * (lh.2 - lh.1 - 1) := Nat.mul_le_mul_left _ hhalf
            _ ≤ n * 2 ^ T := hpow

/-- **Exact optimal value theorem**: `lpOptVal n C` equals the exact minimum of `∑ j, x j` over
all feasible rational points of `C`. -/
theorem lpOptVal_spec {n : ℕ} {C : List LinearInequality}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) (hfeas : C ∈ LPFeasibility)
    (hbox : ∀ x : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        (fun i => (LPFeasibility.rhs C i : ℚ)) →
      ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ x_opt : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x_opt ≤
        (fun i => (LPFeasibility.rhs C i : ℚ)) ∧
      (∑ j : Fin n, x_opt j) = lpOptVal n C ∧
      ∀ y : Fin n → ℚ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ y ≤
          (fun i => (LPFeasibility.rhs C i : ℚ)) →
        lpOptVal n C ≤ ∑ j : Fin n, y j := by
  obtain ⟨d, x_opt, hd_pos, hd_le, ⟨P, hP_eq⟩, hx_feas, hx_opt⟩ :=
    exists_opt_with_bounded_den hn hfeas hbox
  have hval_eq : ∑ j : Fin n, x_opt j = lpOptVal n C := by
    set m := C.length
    set b := sysMaxBitSize C
    set denExp := khachOptDenExp n m b
    set T := 2 * denExp + 4
    set twoPowTNat : ℕ := 2 ^ T
    set twoPowT : ℤ := (2 : ℤ) ^ T
    set steps := T + n + 4
    have h2T_pos : (0 : ℚ) < (twoPowTNat : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos T)
    set vStar : ℚ := ∑ j : Fin n, x_opt j
    have hv_bounds : 0 ≤ vStar ∧ vStar ≤ (n : ℚ) := by
      refine ⟨Finset.sum_nonneg fun j _ => (hbox x_opt hx_feas j).1, ?_⟩
      calc vStar ≤ ∑ _j : Fin n, (1 : ℚ) := Finset.sum_le_sum fun j _ => (hbox x_opt hx_feas j).2
        _ = (n : ℚ) := by simp
    obtain ⟨lh, hlh_eq, hle, hlo, hhi, hwid⟩ :
        ∃ lh : ℕ × ℕ, lh = (binSearchStep (C, n, twoPowT))^[steps] (0, n * twoPowTNat) ∧
          lh.1 ≤ lh.2 ∧
          (lh.1 : ℚ) / (twoPowTNat : ℚ) ≤ vStar ∧
          vStar ≤ (lh.2 : ℚ) / (twoPowTNat : ℚ) ∧
          (lh.2 - lh.1 = 0 ∨ 2 ^ steps * (lh.2 - lh.1 - 1) ≤ n * twoPowTNat) :=
      ⟨_, rfl, binSearchStep_inv hn hx_feas hx_opt hv_bounds steps⟩
    have hdiff_le1 : lh.2 - lh.1 ≤ 1 := by
      rcases hwid with h0 | hpow
      · omega
      · by_contra hgt
        have hge1 : 1 ≤ lh.2 - lh.1 - 1 := by omega
        have h1 : 2 ^ steps ≤ n * twoPowTNat :=
          (Nat.le_mul_of_pos_right _ hge1).trans hpow
        have h2 : n * twoPowTNat < 2 ^ steps := by
          have hn2 : n < 2 ^ (n + 4) := (by omega : n < n + 4).trans Nat.lt_two_pow_self
          have hexp : steps = (n + 4) + T := by omega
          rw [hexp, pow_add]
          exact Nat.mul_lt_mul_of_pos_right hn2 (Nat.two_pow_pos T)
        exact absurd h1 (not_le.mpr h2)
    -- Split `lo = intPart * 2^T + rem` and apply `euclidReconstruct_eq` to `v* - intPart`.
    set lo := lh.1
    set intPart := lo / twoPowTNat
    set rem := lo % twoPowTNat
    have hlo_eq : twoPowTNat * intPart + rem = lo := Nat.div_add_mod lo twoPowTNat
    have hrem_lt : rem < twoPowTNat := Nat.mod_lt lo (Nat.two_pow_pos T)
    have hint_le_v : (intPart : ℚ) ≤ vStar := by
      have h1 : (twoPowTNat * intPart : ℕ) ≤ lo := by omega
      have h2 : (intPart : ℚ) ≤ (lo : ℚ) / (twoPowTNat : ℚ) := by
        rw [le_div_iff₀ h2T_pos, mul_comm]
        exact_mod_cast h1
      exact h2.trans hlo
    have hP_ge : d * intPart ≤ P := by
      have h1 : (intPart : ℚ) ≤ (P : ℚ) / (d : ℚ) := hP_eq ▸ hint_le_v
      have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
      have h2 : (intPart : ℚ) * (d : ℚ) ≤ (P : ℚ) := (le_div_iff₀ hdQ).mp h1
      have h3 : ((d * intPart : ℕ) : ℚ) ≤ (P : ℚ) := by push_cast; linarith
      exact_mod_cast h3
    let P' : ℕ := P - d * intPart
    have hv'_eq : vStar - (intPart : ℚ) = (P' : ℚ) / (d : ℚ) := by
      rw [hP_eq]
      have hP'Q : (P' : ℚ) = (P : ℚ) - (d : ℚ) * (intPart : ℚ) := by
        dsimp only [P']; rw [Nat.cast_sub hP_ge]; push_cast; rfl
      rw [hP'Q]
      have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
      field_simp
    let N0 := 2 ^ (T + 1)
    let M0 := 2 * rem + 1
    let D0 := 2 ^ denExp
    have hN0_eq : N0 = 2 * twoPowTNat := by dsimp only [N0, twoPowTNat]; rw [pow_succ, mul_comm]
    have happrox : |(P' : ℚ) / (d : ℚ) - (M0 : ℚ) / (N0 : ℚ)| ≤ 1 / (N0 : ℚ) := by
      rw [← hv'_eq]
      have hlo' : (rem : ℚ) / (twoPowTNat : ℚ) ≤ vStar - (intPart : ℚ) := by
        have h1 : (lo : ℚ) / (twoPowTNat : ℚ) = (intPart : ℚ) + (rem : ℚ) / (twoPowTNat : ℚ) := by
          have hQ : (twoPowTNat : ℚ) * (intPart : ℚ) + (rem : ℚ) = (lo : ℚ) := by
            exact_mod_cast hlo_eq
          rw [← hQ, add_div, mul_div_cancel_left₀ _ h2T_pos.ne']
        linarith
      have hhi' : vStar - (intPart : ℚ) ≤ ((rem : ℚ) + 1) / (twoPowTNat : ℚ) := by
        have h1 : (lh.2 : ℚ) ≤ (lo : ℚ) + 1 := by exact_mod_cast (by omega : lh.2 ≤ lo + 1)
        have h2 : (lo : ℚ) = (twoPowTNat : ℚ) * (intPart : ℚ) + (rem : ℚ) := by
          exact_mod_cast hlo_eq.symm
        have h3 : (lh.2 : ℚ) / (twoPowTNat : ℚ) ≤
            (intPart : ℚ) + ((rem : ℚ) + 1) / (twoPowTNat : ℚ) := by
          have : (lh.2 : ℚ) ≤ (twoPowTNat : ℚ) * (intPart : ℚ) + ((rem : ℚ) + 1) := by linarith
          calc (lh.2 : ℚ) / (twoPowTNat : ℚ)
              ≤ ((twoPowTNat : ℚ) * (intPart : ℚ) + ((rem : ℚ) + 1)) / (twoPowTNat : ℚ) :=
                div_le_div_of_nonneg_right this h2T_pos.le
            _ = (intPart : ℚ) + ((rem : ℚ) + 1) / (twoPowTNat : ℚ) := by
                rw [add_div, mul_div_cancel_left₀ _ h2T_pos.ne']
        linarith
      have hN0Q : (N0 : ℚ) = 2 * (twoPowTNat : ℚ) := by exact_mod_cast hN0_eq
      have hM0Q : (M0 : ℚ) = 2 * (rem : ℚ) + 1 := by dsimp only [M0]; push_cast; rfl
      rw [hN0Q, hM0Q, abs_le]
      have h1 : (2 * (rem : ℚ) + 1) / (2 * (twoPowTNat : ℚ)) - 1 / (2 * (twoPowTNat : ℚ)) =
          (rem : ℚ) / (twoPowTNat : ℚ) := by field_simp; ring
      have h2 : (2 * (rem : ℚ) + 1) / (2 * (twoPowTNat : ℚ)) + 1 / (2 * (twoPowTNat : ℚ)) =
          ((rem : ℚ) + 1) / (twoPowTNat : ℚ) := by field_simp; ring
      constructor <;> linarith
    have hM0_lt : M0 < N0 := by
      dsimp only [M0]; rw [hN0_eq]; omega
    have hN0_big : 4 * D0 ^ 2 < N0 := by
      dsimp only [N0, D0, T]
      calc 4 * (2 ^ denExp) ^ 2 = 2 ^ 2 * 2 ^ (2 * denExp) := by
            rw [← pow_mul, mul_comm denExp 2]; rfl
        _ = 2 ^ (2 * denExp + 2) := by rw [← pow_add, add_comm]
        _ < 2 ^ (2 * denExp + 4 + 1) :=
            Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hsteps_big : N0 * M0 < 2 ^ (2 * (T + 4)) := by
      have hlt : N0 * M0 < N0 * N0 :=
        Nat.mul_lt_mul_of_pos_left hM0_lt (Nat.two_pow_pos (T + 1))
      have hsq : N0 * N0 = 2 ^ (2 * (T + 1)) := by
        dsimp only [N0]; rw [← pow_add, two_mul]
      calc N0 * M0 < N0 * N0 := hlt
        _ = 2 ^ (2 * (T + 1)) := hsq
        _ ≤ 2 ^ (2 * (T + 4)) :=
            Nat.pow_le_pow_right (by decide : 0 < 2)
              (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (by decide : 1 ≤ 4) T))
    have hrec := euclidReconstruct_eq (N0 := N0) (M0 := M0) (D0 := D0) (steps := 2 * (T + 4))
      hd_pos hd_le (Nat.two_pow_pos denExp) (Nat.succ_pos _) hM0_lt hN0_big hsteps_big happrox
    unfold lpOptVal
    dsimp only
    have hlh_symm :
        (binSearchStep (C, n, (2 : ℤ) ^ (2 * khachOptDenExp n C.length (sysMaxBitSize C) + 4)))^[
          2 * khachOptDenExp n C.length (sysMaxBitSize C) + 4 + n + 4]
          (0, n * 2 ^ (2 * khachOptDenExp n C.length (sysMaxBitSize C) + 4)) = lh :=
      hlh_eq.symm
    rw [hlh_symm]
    change vStar = (intPart : ℚ) + euclidReconstruct N0 M0 D0 (2 * (T + 4))
    rw [hrec, ← hv'_eq]
    ring
  exact ⟨x_opt, hx_feas, hval_eq, fun y hy => hval_eq ▸ hx_opt y hy⟩

end PrimalDualAndBinSearch

section VertexExtraction

/-- Helper: row evaluation `∑ j < n, c.coeffs[j] * x j`. -/
private def evalRow (n : ℕ) (c : LinearInequality) (x : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (c.coeffs.getD j.1 0 : ℚ) * x j

private theorem evalRow_negIneq (n : ℕ) (c : LinearInequality) (x : Fin n → ℚ) :
    evalRow n (negIneq c) x = -evalRow n c x := by
  simp only [evalRow, negIneq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.1 < c.coeffs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hj, Int.cast_neg, neg_mul]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (not_lt.mp hj),
      Int.cast_zero, zero_mul, neg_zero]

private theorem evalRow_add (n : ℕ) (c : LinearInequality) (x y : Fin n → ℚ) :
    evalRow n c (x + y) = evalRow n c x + evalRow n c y := by
  simp only [evalRow, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem evalRow_smul (n : ℕ) (c : LinearInequality) (t : ℚ) (x : Fin n → ℚ) :
    evalRow n c (t • x) = t * evalRow n c x := by
  simp only [evalRow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem mem_LPFeasibility_iff_evalRow {n : ℕ} {S : List LinearInequality}
    (hn : ∀ c ∈ S, c.coeffs.length ≤ n) :
    S ∈ LPFeasibility ↔ ∃ x : Fin n → ℚ, ∀ c ∈ S, evalRow n c x ≤ (c.bound : ℚ) := by
  rw [LPFeasibility.mem_iff_exists_mulVec_le hn]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    simpa [evalRow, Matrix.mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using
      hx ⟨i, hi⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i => ?_⟩
    simpa [evalRow, Matrix.mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using
      hx S[i.1] (List.getElem_mem i.2)

/-- Fold invariant for `tightenStep`: after processing prefix `L` of `C_opt`, `(cur, eqs)`
satisfies:
1. `cur` is feasible and every row in `cur` has length `≤ n`,
2. `C_opt ⊆ cur`, `eqs ⊆ L`, every `c ∈ eqs` has `negIneq c ∈ cur`,
3. for every `c ∈ L`, if `c ∉ eqs`, then no point satisfying `cur` satisfies
   `evalRow n c x = c.bound` (in fact, `cur ++ [negIneq c]` is infeasible!). -/
private theorem tightenStep_foldl_inv {n : ℕ} {C_opt : List LinearInequality}
    (hn : ∀ c ∈ C_opt, c.coeffs.length ≤ n) (hfeas0 : C_opt ∈ LPFeasibility) :
    ∀ L : List LinearInequality,
      (∀ c ∈ L, c ∈ C_opt) →
      let st := L.foldl tightenStep (C_opt, [])
      (∀ c ∈ st.1, c.coeffs.length ≤ n) ∧
      st.1 ∈ LPFeasibility ∧
      (∀ c ∈ C_opt, c ∈ st.1) ∧
      (∀ c ∈ st.2, c ∈ L ∧ negIneq c ∈ st.1) ∧
      (∀ c ∈ L, c ∉ st.2 → (st.1 ++ [negIneq c]) ∉ LPFeasibility) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _
    dsimp only [List.foldl_nil]
    refine ⟨hn, hfeas0, fun _ h => h, ?_, ?_⟩ <;> simp
  | append_singleton L c₀ ih =>
    intro hsub
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hcur_len, hcur_feas, hC_sub, heqs_sub, hnot_eq⟩ :=
      ih fun c hc => hsub c (List.mem_append_left _ hc)
    set st := L.foldl tightenStep (C_opt, [])
    have hc₀_len : (negIneq c₀).coeffs.length ≤ n := by
      simp only [negIneq, List.length_map]
      exact hn c₀ (hsub c₀ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    unfold tightenStep
    by_cases htest : lpFeasible (st.1 ++ [negIneq c₀]) = true
    · simp only [htest, ↓reduceIte]
      have hfeas' : (st.1 ++ [negIneq c₀]) ∈ LPFeasibility := (lpFeasible_eq_true_iff _).mp htest
      refine ⟨fun c hc => ?_, hfeas', fun c hc => List.mem_append_left _ (hC_sub c hc),
        fun c hc => ?_, fun c hc hcnot => ?_⟩
      · rcases List.mem_append.mp hc with h | h
        · exact hcur_len c h
        · rw [List.mem_singleton.mp h]; exact hc₀_len
      · rcases List.mem_append.mp hc with h | h
        · obtain ⟨hL, hneg⟩ := heqs_sub c h
          exact ⟨List.mem_append_left _ hL, List.mem_append_left _ hneg⟩
        · rw [List.mem_singleton.mp h]
          exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl),
            List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
      · rcases List.mem_append.mp hc with hL | hsing
        · have hnot1 : c ∉ st.2 := fun h => hcnot (List.mem_append_left _ h)
          intro hfe
          apply hnot_eq c hL hnot1
          obtain ⟨x, hx⟩ := hfe
          refine ⟨x, fun r hr => hx r ?_⟩
          rcases List.mem_append.mp hr with hr1 | hr2
          · exact List.mem_append_left _ (List.mem_append_left _ hr1)
          · exact List.mem_append_right _ hr2
        · exfalso
          exact hcnot (List.mem_append_right _ hsing)
    · simp only [htest, Bool.false_eq_true, ↓reduceIte]
      have hinfeas' : (st.1 ++ [negIneq c₀]) ∉ LPFeasibility := fun h =>
        htest ((lpFeasible_eq_true_iff _).mpr h)
      refine ⟨hcur_len, hcur_feas, hC_sub, fun c hc => ?_, fun c hc hcnot => ?_⟩
      · obtain ⟨hL, hneg⟩ := heqs_sub c hc
        exact ⟨List.mem_append_left _ hL, hneg⟩
      · rcases List.mem_append.mp hc with hL | hsing
        · exact hnot_eq c hL hcnot
        · rw [List.mem_singleton.mp hsing]; exact hinfeas'

/-- **Exact optimal primal vector theorem**: for any feasible unit-box LP `C`
(`∀ c ∈ C, c.coeffs.length ≤ n`), `lpMinimizeUnitBox n C` returns a length-`n` rational vector
that is feasible for `C` and attains the exact minimum of `∑ j, x j`. -/
theorem lpMinimizeUnitBox_spec {n : ℕ} {C : List LinearInequality}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) (hfeas : C ∈ LPFeasibility)
    (hbox : ∀ x : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        (fun i => (LPFeasibility.rhs C i : ℚ)) →
      ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) :
    let xList := lpMinimizeUnitBox n C
    let x : Fin n → ℚ := fun j => xList.getD j.1 0
    xList.length = n ∧
    (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
      (fun i => (LPFeasibility.rhs C i : ℚ)) ∧
    ∀ y : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ y ≤
        (fun i => (LPFeasibility.rhs C i : ℚ)) →
      ∑ j : Fin n, x j ≤ ∑ j : Fin n, y j := by
  intro xList x
  obtain ⟨x_opt, hx_opt_feas, hv_eq, hv_min⟩ := lpOptVal_spec hn hfeas hbox
  set vStar := lpOptVal n C
  set optRow : LinearInequality := ⟨List.replicate n (vStar.den : ℤ), vStar.num⟩
  set C_opt := C ++ [optRow]
  have hn_opt : ∀ c ∈ C_opt, c.coeffs.length ≤ n := fun c hc => by
    rcases List.mem_append.mp hc with hcC | hsing
    · exact hn c hcC
    · rw [List.mem_singleton.mp hsing]; simp [optRow]
  have hden_pos : (0 : ℤ) < (vStar.den : ℤ) := by exact_mod_cast vStar.den_pos
  have hC_opt_feas : C_opt ∈ LPFeasibility := by
    rw [← lpFeasible_eq_true_iff]
    refine (lpFeasible_append_sum_le hn hden_pos vStar.num).mpr ⟨x_opt, hx_opt_feas, ?_⟩
    rw [hv_eq]
    have hrat : (vStar.num : ℚ) / ((vStar.den : ℤ) : ℚ) = vStar := by
      rw [Int.cast_natCast, Rat.num_div_den]
    rw [hrat]
  obtain ⟨hcur_len, hcur_feas, hC_sub, heqs_sub, hnot_eq⟩ :=
    tightenStep_foldl_inv hn_opt hC_opt_feas C_opt (fun _ h => h)
  set st := C_opt.foldl tightenStep (C_opt, [])
  set eqs := st.2
  obtain ⟨x₀, hx₀_cur⟩ := (mem_LPFeasibility_iff_evalRow hcur_len).mp hcur_feas
  -- Verify `x₀` satisfies all equations in `eqs`, and `x₀` is feasible & optimal for `C`.
  have hx₀_Copt : ∀ c ∈ C_opt, evalRow n c x₀ ≤ (c.bound : ℚ) :=
    fun c hc => hx₀_cur c (hC_sub c hc)
  have hx₀_eqs : ∀ c ∈ eqs, evalRow n c x₀ = (c.bound : ℚ) := fun c hc => by
    obtain ⟨hcC, hneg⟩ := heqs_sub c hc
    have hle := hx₀_Copt c hcC
    have hge := hx₀_cur (negIneq c) hneg
    rw [evalRow_negIneq] at hge
    simp only [negIneq, Int.cast_neg] at hge
    linarith
  have hx₀_C_mat : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x₀ ≤
      fun i => (LPFeasibility.rhs C i : ℚ) := fun i => by
    simpa [evalRow, Matrix.mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using
      hx₀_Copt C[i.1] (List.mem_append_left _ (List.getElem_mem i.2))
  have hx₀_sum : ∑ j : Fin n, x₀ j = vStar := by
    have hge : vStar ≤ ∑ j : Fin n, x₀ j := hv_min x₀ hx₀_C_mat
    have hle_row := hx₀_Copt optRow (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have heval : evalRow n optRow x₀ = (vStar.den : ℚ) * ∑ j : Fin n, x₀ j := by
      simp only [evalRow, optRow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_replicate, Int.cast_natCast]
    rw [heval] at hle_row
    have hdenQ : (0 : ℚ) < (vStar.den : ℚ) := Nat.cast_pos.mpr vStar.den_pos
    have hle : ∑ j : Fin n, x₀ j ≤ vStar := by
      have hmul_den : (vStar.den : ℚ) * vStar = (vStar.num : ℚ) := by
        rw [mul_comm, Rat.mul_den_eq_num]
      exact le_of_mul_le_mul_left (hmul_den.symm ▸ hle_row) hdenQ
    exact le_antisymm hle hge
  -- Key uniqueness claim: any `z : Fin n → ℚ` satisfying all equations in `eqs` MUST equal `x₀`!
  have huniq : ∀ z : Fin n → ℚ, (∀ c ∈ eqs, evalRow n c z = (c.bound : ℚ)) → z = x₀ := by
    intro z hz_eqs
    by_contra hne
    -- Let `d = z - x₀ ≠ 0`. Since `x₀` is bounded in `[0, 1]^n`, ray `x₀ + t • d` must hit a row!
    let d : Fin n → ℚ := z - x₀
    have hd_eqs : ∀ c ∈ eqs, evalRow n c d = 0 := fun c hc => by
      have hadd : x₀ + d = z := by ext j; simp [d]
      have h1 := evalRow_add n c x₀ d
      rw [hadd, hz_eqs c hc, hx₀_eqs c hc] at h1
      linarith
    have hd_ne0 : ∃ j : Fin n, d j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (funext fun j => sub_eq_zero.mp (hall j))
    -- Pick a row `c ∈ C_opt` with `evalRow n c d > 0` (else `x₀ + t • d` stays in `[0, 1]^n`).
    have hex_pos : ∃ c ∈ C_opt, 0 < evalRow n c d := by
      by_contra hnone
      push Not at hnone
      obtain ⟨j₀, hj₀⟩ := hd_ne0
      -- For large enough `t > 0`, `x₀ + t • d` leaves `[0, 1]` at `j₀`!
      let t : ℚ := 2 / |d j₀|
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      let w : Fin n → ℚ := x₀ + t • d
      have hw_C : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ w ≤
          fun i => (LPFeasibility.rhs C i : ℚ) := fun i => by
        have hci : C[i.1] ∈ C_opt := List.mem_append_left _ (List.getElem_mem i.2)
        have h1 : evalRow n C[i.1] w ≤ (C[i.1].bound : ℚ) := by
          rw [evalRow_add, evalRow_smul]
          have hle0 := hx₀_Copt C[i.1] hci
          have hle_d := hnone C[i.1] hci
          nlinarith
        simpa [evalRow, Matrix.mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using h1
      have hw_box := hbox w hw_C j₀
      have hx₀_box := hbox x₀ hx₀_C_mat j₀
      have hdist : |w j₀ - x₀ j₀| = 2 := by
        have : w j₀ - x₀ j₀ = t * d j₀ := by simp [w]
        rw [this, abs_mul, abs_of_pos ht_pos]
        dsimp only [t]
        exact div_mul_cancel₀ _ (abs_ne_zero.mpr hj₀)
      have hdist_le1 : |w j₀ - x₀ j₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    -- Pick `c_star ∈ C_opt` with `evalRow n c_star d > 0` minimizing the ray step length.
    classical
    let posRows : Finset LinearInequality := C_opt.toFinset.filter fun c => 0 < evalRow n c d
    have hpos_ne : posRows.Nonempty := by
      obtain ⟨c, hc, hpos⟩ := hex_pos
      exact ⟨c, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, hpos⟩⟩
    obtain ⟨c_star, hc_star_mem, hc_star_min⟩ :=
      Finset.exists_min_image posRows (fun c => ((c.bound : ℚ) - evalRow n c x₀) / evalRow n c d)
        hpos_ne
    have hc_star_Copt : c_star ∈ C_opt := List.mem_toFinset.mp (Finset.mem_filter.mp hc_star_mem).1
    have hc_star_pos : 0 < evalRow n c_star d := (Finset.mem_filter.mp hc_star_mem).2
    have hc_star_not_eqs : c_star ∉ eqs := fun h => by linarith [hd_eqs c_star h]
    let t_star : ℚ := ((c_star.bound : ℚ) - evalRow n c_star x₀) / evalRow n c_star d
    have ht_star_nn : 0 ≤ t_star :=
      div_nonneg (sub_nonneg.mpr (hx₀_Copt c_star hc_star_Copt)) hc_star_pos.le
    let x' : Fin n → ℚ := x₀ + t_star • d
    -- Show `x'` satisfies `st.1 ++ [negIneq c_star]`, contradicting `hnot_eq c_star`!
    have hx'_feas : (st.1 ++ [negIneq c_star]) ∈ LPFeasibility := by
      have hlen' : ∀ r ∈ st.1 ++ [negIneq c_star], r.coeffs.length ≤ n := fun r hr => by
        rcases List.mem_append.mp hr with hr1 | hr2
        · exact hcur_len r hr1
        · rw [List.mem_singleton.mp hr2]; simp only [negIneq, List.length_map]
          exact hn_opt c_star hc_star_Copt
      rw [mem_LPFeasibility_iff_evalRow hlen']
      refine ⟨x', fun r hr => ?_⟩
      -- Every row in `st.1` is either in `C_opt` or is `negIneq c` for some `c ∈ eqs`.
      have hst_rows : ∀ r ∈ st.1, r ∈ C_opt ∨ ∃ c ∈ eqs, r = negIneq c := by
        have hgen : ∀ L : List LinearInequality,
            ∀ r ∈ (L.foldl tightenStep (C_opt, [])).1,
              r ∈ C_opt ∨ ∃ c ∈ (L.foldl tightenStep (C_opt, [])).2, r = negIneq c := by
          intro L
          induction L using List.reverseRecOn with
          | nil => intro r hr; exact Or.inl hr
          | append_singleton L c₀ ih =>
            intro r hr
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hr ⊢
            set s0 := L.foldl tightenStep (C_opt, [])
            unfold tightenStep at hr ⊢
            by_cases htest : lpFeasible (s0.1 ++ [negIneq c₀]) = true
            · simp only [htest, ↓reduceIte] at hr ⊢
              rcases List.mem_append.mp hr with hr1 | hr2
              · rcases ih r hr1 with h | ⟨c, hc, rfl⟩
                · exact Or.inl h
                · exact Or.inr ⟨c, List.mem_append_left _ hc, rfl⟩
              · exact Or.inr ⟨c₀, List.mem_append_right _ (List.mem_singleton.mpr rfl),
                  List.mem_singleton.mp hr2⟩
            · simp only [htest, Bool.false_eq_true, ↓reduceIte] at hr ⊢
              exact ih r hr
        exact hgen C_opt
      rcases List.mem_append.mp hr with hr1 | hr2
      · rcases hst_rows r hr1 with hrC | ⟨c, hc_eqs, rfl⟩
        · rw [evalRow_add, evalRow_smul]
          by_cases hpos : 0 < evalRow n r d
          · have hr_mem : r ∈ posRows := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hrC, hpos⟩
            have hle_t : t_star ≤ ((r.bound : ℚ) - evalRow n r x₀) / evalRow n r d :=
              hc_star_min r hr_mem
            have hmul := (le_div_iff₀ hpos).mp hle_t
            linarith
          · have hle0 := hx₀_Copt r hrC
            have hdn : evalRow n r d ≤ 0 := not_lt.mp hpos
            nlinarith
        · rw [evalRow_negIneq, evalRow_add, evalRow_smul, hd_eqs c hc_eqs, mul_zero, add_zero,
            hx₀_eqs c hc_eqs]
          simp [negIneq]
      · rw [List.mem_singleton.mp hr2, evalRow_negIneq, evalRow_add, evalRow_smul]
        have hmul : t_star * evalRow n c_star d = (c_star.bound : ℚ) - evalRow n c_star x₀ :=
          div_mul_cancel₀ _ hc_star_pos.ne'
        rw [hmul]
        simp [negIneq]
    exact hnot_eq c_star hc_star_Copt hc_star_not_eqs hx'_feas
  -- Now apply `Cslib.LinearAlgebra.ratSolve_spec` to `eqsToLinearSystem n eqs`!
  set sys := eqsToLinearSystem n eqs
  have hsys_spec := Cslib.LinearAlgebra.ratSolve_spec sys
  have hsys_eval : ∀ (y : Fin n → ℚ),
      sys.matrix.toMatrix *ᵥ y = (fun i : Fin sys.matrix.numRows => sys.rhs.getD i.1 0) ↔
      ∀ c ∈ eqs, evalRow n c y = (c.bound : ℚ) := by
    intro y
    have hrow_at : ∀ {i : ℕ} (hi : i < eqs.length),
        (sys.matrix.rows.getD i []) = (List.range n).map fun j => (eqs[i].coeffs.getD j 0 : ℚ) := by
      intro i hi
      dsimp only [sys, eqsToLinearSystem]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    have hlhs_at : ∀ (i : Fin sys.matrix.numRows),
        (sys.matrix.toMatrix *ᵥ y) i = evalRow n eqs[i.1] y := fun i => by
      have hi : i.1 < eqs.length := i.isLt
      simp only [Matrix.mulVec, dotProduct, Cslib.RowTable.toMatrix, Cslib.RowTable.entry,
        Matrix.of_apply, evalRow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.1 < n := j.isLt
      rw [hrow_at hi, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
        List.getElem_range]
    have hrhs_at : ∀ (i : Fin sys.matrix.numRows),
        sys.rhs.getD i.1 0 = (eqs[i.1].bound : ℚ) := fun i => by
      have hi : i.1 < eqs.length := i.isLt
      dsimp only [sys, eqsToLinearSystem]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    constructor
    · intro hmat c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hrow := congrFun hmat ⟨i, hi⟩
      rw [hlhs_at ⟨i, hi⟩, hrhs_at ⟨i, hi⟩] at hrow
      exact hrow
    · intro hall
      funext i
      rw [hlhs_at i, hrhs_at i]
      exact hall eqs[i.1] (List.getElem_mem i.isLt)
  have hcons : ∃ y : Fin sys.matrix.numCols → ℚ,
      sys.matrix.toMatrix *ᵥ y = fun i : Fin sys.matrix.numRows => sys.rhs.getD i.1 0 :=
    ⟨x₀, (hsys_eval x₀).mpr hx₀_eqs⟩
  have hne_none : (ratSolve sys).solution ≠ none := by
    intro hnone
    exact (hsys_spec.2.mp hnone) hcons
  obtain ⟨sol, hsol⟩ := Option.ne_none_iff_exists'.mp hne_none
  obtain ⟨hsol_len, hsol_eq⟩ := hsys_spec.1 sol hsol
  have hxList_eq : xList = sol := by
    dsimp only [xList, lpMinimizeUnitBox]
    change (ratSolve sys).solution.getD (List.replicate n 0) = sol
    rw [hsol]
    rfl
  have hx_eq_x₀ : x = x₀ := by
    apply huniq
    rw [← hsys_eval x]
    have hx_rew : x = fun j : Fin sys.matrix.numCols => sol.getD j.1 0 := by
      ext j; simp [x, hxList_eq]
    rw [hx_rew]
    exact hsol_eq
  refine ⟨hxList_eq ▸ hsol_len, hx_eq_x₀ ▸ hx₀_C_mat, fun y hy => ?_⟩
  rw [hx_eq_x₀, hx₀_sum]
  exact hv_min y hy

end VertexExtraction

end Papers.arxiv_1610_04711

