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

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Khachiyan Ellipsoid Algorithm for Rational LP Feasibility

This module defines an executable, fixed-point integer implementation of Khachiyan's ellipsoid
method (`lpFeasible`) for rational linear-programming feasibility (`Cslib.Complexity.LPFeasibility`)
and proves its complete mathematical soundness and completeness under standard Lean axioms.

The polynomial-time Turing-machine certificate (`ComputableInPolyTime`) is proved in
`KhachiyanPolyTime.lean`, and exact rational LP optimization / vertex extraction is built on top
in `KhachiyanOptimize.lean`.

## Main definitions

* `intDiv`: signed integer division truncating toward zero.
* `ellipsoidStep`: one fixed-point dyadic central-cut ellipsoid update with explicit entry guard.
* `lpFeasible`: decision procedure for `Cslib.Complexity.LPFeasibility`.

## Main results

* `lpFeasible_eq_true_iff`: `lpFeasible C = true ↔ C ∈ Cslib.Complexity.LPFeasibility`.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity
open scoped Matrix Nat

section ExecutableDefs

/-- Signed integer division truncating toward zero, built from `Int.natAbs` and `Nat.div` so it
maps directly to `ComputableInPolyTime` primitives on `encIntBin` / `encNat`. -/
@[expose] def intDiv (a : ℤ) (d : ℕ) : ℤ :=
  if a < 0 then -((a.natAbs / d : ℕ) : ℤ) else ((a.natAbs / d : ℕ) : ℤ)

/-- Integer dot product of the first `n` entries of two integer lists (missing entries are `0`). -/
@[expose] def dotZ (n : ℕ) (u v : List ℤ) : ℤ :=
  ((List.range n).map fun j => u.getD j 0 * v.getD j 0).sum

/-- Maximum number of listed coefficients across all rows of `C`. -/
@[expose] def sysMaxCols (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c => max acc c.coeffs.length) 0

/-- Maximum binary bit-length (`Nat.size`) across all coefficients and bounds of `C`, at least 1. -/
@[expose] def sysMaxBitSize (C : List LinearInequality) : ℕ :=
  max 1 (C.foldl (fun acc c =>
    max acc (max c.bound.natAbs.size
      (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) 0)

/-- Exponent `e0` dominating basic solution and Farkas denominators (`2 ^ e0`). -/
@[expose] def khachE0 (n m b : ℕ) : ℕ :=
  let d0 := 2 * n + m + 1
  4 * d0 * (d0 + b + 1) + 4

/-- Exponent `e1` for perturbation `ε = 2 ^ (-e1)` and bounding radius `R = 2 ^ e1`. -/
@[expose] def khachE1 (n m b : ℕ) : ℕ :=
  khachE0 n m b + (2 * n + m + 1) + 4

/-- Exponent `e2` for inner ball radius `δ = 2 ^ (-e2)`. -/
@[expose] def khachE2 (n m b : ℕ) : ℕ :=
  khachE1 n m b + (2 * n + m + 1) + b + 4

/-- Number of ellipsoid iterations `N`. -/
@[expose] def khachNumIters (n m b : ℕ) : ℕ :=
  4 * n * (n + 1) * (khachE1 n m b + khachE2 n m b + 1) + 1

/-- Half-precision exponent `h` (`p = 2 * h` binary fractional bits). -/
@[expose] def khachHalfPrec (n m b : ℕ) : ℕ :=
  khachNumIters n m b + 2 * khachE1 n m b + 3 * khachE2 n m b + 4 * n + b + 20

/-- Entry-magnitude guard exponent `capExp`: stored entries stay in `[-2^capExp, 2^capExp]`. -/
@[expose] def khachCapExp (n m b : ℕ) : ℕ :=
  khachNumIters n m b + 2 * khachE1 n m b + 2 * khachHalfPrec n m b + 6

/-- Initial scaled diagonal matrix `R^2 * 2^p * I` of dimension `n × n`. -/
@[expose] def initShape (n : ℕ) (diagVal : ℤ) : List (List ℤ) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then diagVal else 0

/-- Check whether `cHat` (representing `c = cHat / 2^p`) violates row `row` of the `ε`-perturbed
system `a^T c ≤ b + 2^(-e1)`. -/
@[expose] def isRowViolated (n : ℕ) (twoPowP twoPowPEps : ℤ) (cHat : List ℤ)
    (row : LinearInequality) : Bool :=
  decide (row.bound * twoPowP + twoPowPEps < dotZ n row.coeffs cHat)

/-- Check whether every entry of a list of integers has `|z| ≤ cap`. -/
@[expose] def vecWithinCap (cap : ℤ) (v : List ℤ) : Bool :=
  v.all fun z => decide (-cap ≤ z) && decide (z ≤ cap)

/-- Check whether every entry of a matrix of integers has `|z| ≤ cap`. -/
@[expose] def matWithinCap (cap : ℤ) (M : List (List ℤ)) : Bool :=
  M.all (vecWithinCap cap)

/-- Fixed parameters precomputed once before the ellipsoid loop:
`(C, (n, (twoPowH, (twoPowP, (twoPowPEps, cap)))))`. -/
abbrev EllipsoidParams :=
  List LinearInequality × ℕ × ℤ × ℤ × ℤ × ℤ

/-- Ellipsoid loop state: `(found, failed, center, shape)`. -/
abbrev EllipsoidState :=
  Bool × Bool × List ℤ × List (List ℤ)

/-- One fixed-point central-cut ellipsoid update with pre-dilation `(K + 3) / K` where
`K = 16 * n * (n + 1)` and explicit magnitude guard `cap`. -/
@[expose] def ellipsoidStep (par : EllipsoidParams) (st : EllipsoidState) : EllipsoidState :=
  let C := par.1
  let n := par.2.1
  let twoPowH := par.2.2.1
  let twoPowP := par.2.2.2.1
  let twoPowPEps := par.2.2.2.2.1
  let cap := par.2.2.2.2.2
  let found := st.1
  let failed := st.2.1
  let cHat := st.2.2.1
  let AHat := st.2.2.2
  if found || failed then
    st
  else
    match C.find? (isRowViolated n twoPowP twoPowPEps cHat) with
    | none => (true, false, [], [])
    | some row =>
      let w : List ℤ := (List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs
      let q : ℤ := dotZ n row.coeffs w
      if decide (q ≤ 0) then
        (false, true, [], [])
      else
        let s : ℕ := Nat.sqrt q.toNat
        if decide (s = 0) then
          (false, true, [], [])
        else
          let kTau : ℕ := 16 * n * (n + 1)
          let cNew : List ℤ := (List.range n).map fun i =>
            cHat.getD i 0 - intDiv (w.getD i 0 * twoPowH) ((n + 1) * s)
          let ANew : List (List ℤ) :=
            if decide (n = 1) then
              let a00 := (AHat.getD 0 []).getD 0 0
              [[intDiv (((kTau + 3 : ℕ) : ℤ) * a00) (4 * kTau)]]
            else
              let numScale : ℤ := ((kTau + 3 : ℕ) : ℤ) * ((n * n : ℕ) : ℤ)
              let denNat : ℕ := kTau * (n * n - 1) * (n + 1) * q.toNat
              (List.range n).map fun i =>
                let wi := w.getD i 0
                let rowA := AHat.getD i []
                (List.range n).map fun j =>
                  let wj := w.getD j 0
                  let aij := rowA.getD j 0
                  intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat
          if vecWithinCap cap cNew && matWithinCap cap ANew then
            (false, false, cNew, ANew)
          else
            (false, true, [], [])

/-- Executable Khachiyan ellipsoid feasibility decider for `Cslib.Complexity.LPFeasibility`. -/
@[expose] def lpFeasible (C : List LinearInequality) : Bool :=
  let n := sysMaxCols C
  if decide (n = 0) then
    C.all fun c => decide (0 ≤ c.bound)
  else
    let m := C.length
    let b := sysMaxBitSize C
    let e1 := khachE1 n m b
    let h := khachHalfPrec n m b
    let p := 2 * h
    let numIters := khachNumIters n m b
    let twoPowH : ℤ := (2 : ℤ) ^ h
    let twoPowP : ℤ := (2 : ℤ) ^ p
    let twoPowPEps : ℤ := (2 : ℤ) ^ (p - e1)
    let diagVal : ℤ := (2 : ℤ) ^ (2 * e1 + p)
    let cap : ℤ := (2 : ℤ) ^ (khachCapExp n m b)
    let par : EllipsoidParams := (C, n, twoPowH, twoPowP, twoPowPEps, cap)
    let init : EllipsoidState := (false, false, List.replicate n 0, initShape n diagVal)
    let finalSt := (ellipsoidStep par)^[numIters + 1] init
    finalSt.1

theorem intDiv_eq (a : ℤ) (d : ℕ) :
    intDiv a d = if a < 0 then -((a.natAbs / d : ℕ) : ℤ) else ((a.natAbs / d : ℕ) : ℤ) := rfl

theorem dotZ_eq (n : ℕ) (u v : List ℤ) :
    dotZ n u v = ((List.range n).map fun j => u.getD j 0 * v.getD j 0).sum := rfl

theorem sysMaxCols_eq (C : List LinearInequality) :
    sysMaxCols C = C.foldl (fun acc c => max acc c.coeffs.length) 0 := rfl

theorem sysMaxBitSize_eq (C : List LinearInequality) :
    sysMaxBitSize C = max 1 (C.foldl (fun acc c =>
      max acc (max c.bound.natAbs.size
        (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) 0) := rfl

theorem khachE0_eq (n m b : ℕ) :
    khachE0 n m b = 4 * (2 * n + m + 1) * ((2 * n + m + 1) + b + 1) + 4 := rfl

theorem khachE1_eq (n m b : ℕ) :
    khachE1 n m b = khachE0 n m b + (2 * n + m + 1) + 4 := rfl

theorem khachE2_eq (n m b : ℕ) :
    khachE2 n m b = khachE1 n m b + (2 * n + m + 1) + b + 4 := rfl

theorem khachNumIters_eq (n m b : ℕ) :
    khachNumIters n m b = 4 * n * (n + 1) * (khachE1 n m b + khachE2 n m b + 1) + 1 := rfl

theorem khachHalfPrec_eq (n m b : ℕ) :
    khachHalfPrec n m b =
      khachNumIters n m b + 2 * khachE1 n m b + 3 * khachE2 n m b + 4 * n + b + 20 := rfl

theorem khachCapExp_eq (n m b : ℕ) :
    khachCapExp n m b =
      khachNumIters n m b + 2 * khachE1 n m b + 2 * khachHalfPrec n m b + 6 := rfl

theorem initShape_eq (n : ℕ) (diagVal : ℤ) :
    initShape n diagVal =
      (List.range n).map fun i => (List.range n).map fun j => if i == j then diagVal else 0 := rfl

theorem initShape_length (n : ℕ) (diagVal : ℤ) : (initShape n diagVal).length = n := by
  simp [initShape]

theorem initShape_row_length {n : ℕ} {diagVal : ℤ} {row : List ℤ}
    (hrow : row ∈ initShape n diagVal) : row.length = n := by
  simp only [initShape, List.mem_map] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

theorem isRowViolated_eq (n : ℕ) (twoPowP twoPowPEps : ℤ) (cHat : List ℤ)
    (row : LinearInequality) :
    isRowViolated n twoPowP twoPowPEps cHat row =
      decide (row.bound * twoPowP + twoPowPEps < dotZ n row.coeffs cHat) := rfl

theorem isRowViolated_eq_true_iff (n : ℕ) (twoPowP twoPowPEps : ℤ) (cHat : List ℤ)
    (row : LinearInequality) :
    isRowViolated n twoPowP twoPowPEps cHat row = true ↔
      row.bound * twoPowP + twoPowPEps < dotZ n row.coeffs cHat :=
  decide_eq_true_iff

theorem vecWithinCap_eq (cap : ℤ) (v : List ℤ) :
    vecWithinCap cap v = v.all fun z => decide (-cap ≤ z) && decide (z ≤ cap) := rfl

theorem vecWithinCap_eq_true_iff (cap : ℤ) (v : List ℤ) :
    vecWithinCap cap v = true ↔ ∀ z ∈ v, -cap ≤ z ∧ z ≤ cap := by
  simp [vecWithinCap]

theorem matWithinCap_eq (cap : ℤ) (M : List (List ℤ)) :
    matWithinCap cap M = M.all (vecWithinCap cap) := rfl

theorem matWithinCap_eq_true_iff (cap : ℤ) (M : List (List ℤ)) :
    matWithinCap cap M = true ↔ ∀ row ∈ M, ∀ z ∈ row, -cap ≤ z ∧ z ≤ cap := by
  simp [matWithinCap, vecWithinCap]

theorem ellipsoidStep_eq (par : EllipsoidParams) (st : EllipsoidState) :
    ellipsoidStep par st =
      let C := par.1
      let n := par.2.1
      let twoPowH := par.2.2.1
      let twoPowP := par.2.2.2.1
      let twoPowPEps := par.2.2.2.2.1
      let cap := par.2.2.2.2.2
      let found := st.1
      let failed := st.2.1
      let cHat := st.2.2.1
      let AHat := st.2.2.2
      if found || failed then st
      else
        match C.find? (isRowViolated n twoPowP twoPowPEps cHat) with
        | none => (true, false, [], [])
        | some row =>
          let w : List ℤ := (List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs
          let q : ℤ := dotZ n row.coeffs w
          if decide (q ≤ 0) then (false, true, [], [])
          else
            let s : ℕ := Nat.sqrt q.toNat
            if decide (s = 0) then (false, true, [], [])
            else
              let kTau : ℕ := 16 * n * (n + 1)
              let cNew : List ℤ := (List.range n).map fun i =>
                cHat.getD i 0 - intDiv (w.getD i 0 * twoPowH) ((n + 1) * s)
              let ANew : List (List ℤ) :=
                if decide (n = 1) then
                  let a00 := (AHat.getD 0 []).getD 0 0
                  [[intDiv (((kTau + 3 : ℕ) : ℤ) * a00) (4 * kTau)]]
                else
                  let numScale : ℤ := ((kTau + 3 : ℕ) : ℤ) * ((n * n : ℕ) : ℤ)
                  let denNat : ℕ := kTau * (n * n - 1) * (n + 1) * q.toNat
                  (List.range n).map fun i =>
                    let wi := w.getD i 0
                    let rowA := AHat.getD i []
                    (List.range n).map fun j =>
                      let wj := w.getD j 0
                      let aij := rowA.getD j 0
                      intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat
              if vecWithinCap cap cNew && matWithinCap cap ANew then (false, false, cNew, ANew)
              else (false, true, [], []) := rfl

theorem lpFeasible_eq (C : List LinearInequality) :
    lpFeasible C =
      let n := sysMaxCols C
      if decide (n = 0) then C.all fun c => decide (0 ≤ c.bound)
      else
        let m := C.length
        let b := sysMaxBitSize C
        let e1 := khachE1 n m b
        let h := khachHalfPrec n m b
        let p := 2 * h
        let numIters := khachNumIters n m b
        let twoPowH : ℤ := (2 : ℤ) ^ h
        let twoPowP : ℤ := (2 : ℤ) ^ p
        let twoPowPEps : ℤ := (2 : ℤ) ^ (p - e1)
        let diagVal : ℤ := (2 : ℤ) ^ (2 * e1 + p)
        let cap : ℤ := (2 : ℤ) ^ (khachCapExp n m b)
        let par : EllipsoidParams := (C, n, twoPowH, twoPowP, twoPowPEps, cap)
        let init : EllipsoidState := (false, false, List.replicate n 0, initShape n diagVal)
        ((ellipsoidStep par)^[numIters + 1] init).1 := rfl

end ExecutableDefs

section ElementaryLemmas

theorem intDiv_abs_sub_le_one (a : ℤ) {d : ℕ} (hd : 0 < d) :
    |(a : ℝ) / (d : ℝ) - (intDiv a d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmod : a.natAbs % d < d := Nat.mod_lt a.natAbs hd
  have hdiv : d * (a.natAbs / d) + a.natAbs % d = a.natAbs := Nat.div_add_mod a.natAbs d
  have hdivR : (d : ℝ) * ((a.natAbs / d : ℕ) : ℝ) + ((a.natAbs % d : ℕ) : ℝ) = (a.natAbs : ℝ) := by
    exact_mod_cast hdiv
  have hmodR : (0 : ℝ) ≤ ((a.natAbs % d : ℕ) : ℝ) ∧ ((a.natAbs % d : ℕ) : ℝ) ≤ (d : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hmod.le⟩
  unfold intDiv
  split_ifs with hneg
  · have ha : (a : ℝ) = -(a.natAbs : ℝ) := by
      have : a = -(a.natAbs : ℤ) := by omega
      exact_mod_cast this
    rw [ha, Int.cast_neg, Int.cast_natCast]
    have hdiff : -(a.natAbs : ℝ) / (d : ℝ) - -((a.natAbs / d : ℕ) : ℝ) =
        -((a.natAbs % d : ℕ) : ℝ) / (d : ℝ) := by
      field_simp
      linarith
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg hmodR.1, abs_of_pos hdR]
    exact (div_le_one hdR).mpr hmodR.2
  · have ha : (a : ℝ) = (a.natAbs : ℝ) := by
      have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (not_lt.mp hneg)
      rw [← Int.cast_natCast, h1]
    rw [ha, Int.cast_natCast]
    have hdiff : (a.natAbs : ℝ) / (d : ℝ) - ((a.natAbs / d : ℕ) : ℝ) =
        ((a.natAbs % d : ℕ) : ℝ) / (d : ℝ) := by
      field_simp
      linarith
    rw [hdiff, abs_div, abs_of_nonneg hmodR.1, abs_of_pos hdR]
    exact (div_le_one hdR).mpr hmodR.2

theorem dotZ_eq_sum (n : ℕ) (u v : List ℤ) :
    dotZ n u v = ∑ j : Fin n, u.getD j.1 0 * v.getD j.1 0 := by
  unfold dotZ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem sysMaxCols_ge (C : List LinearInequality) :
    ∀ c ∈ C, c.coeffs.length ≤ sysMaxCols C := by
  have hfold : ∀ (l : List LinearInequality) (acc : ℕ),
      acc ≤ l.foldl (fun a c => max a c.coeffs.length) acc ∧
      ∀ c ∈ l, c.coeffs.length ≤ l.foldl (fun a c => max a c.coeffs.length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨hacc, hmem⟩ := ih (max acc x.coeffs.length)
      refine ⟨(le_max_left _ _).trans hacc, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hxs
      · exact (le_max_right _ _).trans hacc
      · exact hmem c hxs
  exact (hfold C 0).2

theorem sysMaxBitSize_bounds (C : List LinearInequality) :
    1 ≤ sysMaxBitSize C ∧
    ∀ c ∈ C,
      |c.bound| < ((2 ^ sysMaxBitSize C : ℕ) : ℤ) ∧
      ∀ z ∈ c.coeffs, |z| < ((2 ^ sysMaxBitSize C : ℕ) : ℤ) := by
  have hinner : ∀ (l : List ℤ) (acc : ℕ),
      acc ≤ l.foldl (fun a z => max a z.natAbs.size) acc ∧
      ∀ z ∈ l, z.natAbs.size ≤ l.foldl (fun a z => max a z.natAbs.size) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨hacc, hmem⟩ := ih (max acc x.natAbs.size)
      refine ⟨(le_max_left _ _).trans hacc, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hxs
      · exact (le_max_right _ _).trans hacc
      · exact hmem z hxs
  have houter : ∀ (l : List LinearInequality) (acc : ℕ),
      acc ≤ l.foldl (fun a c =>
        max a (max c.bound.natAbs.size
          (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) acc ∧
      ∀ c ∈ l,
        c.bound.natAbs.size ≤ l.foldl (fun a c =>
          max a (max c.bound.natAbs.size
            (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) acc ∧
        ∀ z ∈ c.coeffs, z.natAbs.size ≤ l.foldl (fun a c =>
          max a (max c.bound.natAbs.size
            (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro acc
      let step := max acc (max x.bound.natAbs.size
        (x.coeffs.foldl (fun a z => max a z.natAbs.size) 0))
      obtain ⟨hacc, hmem⟩ := ih step
      refine ⟨(le_max_left _ _).trans hacc, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hxs
      · refine ⟨((le_max_left _ _).trans (le_max_right _ _)).trans hacc, fun z hz => ?_⟩
        exact (((hinner c.coeffs 0).2 z hz).trans
          ((le_max_right _ _).trans (le_max_right _ _))).trans hacc
      · exact hmem c hxs
  refine ⟨le_max_left _ _, fun c hc => ?_⟩
  obtain ⟨hb, hcs⟩ := (houter C 0).2 c hc
  have hlt_of_size : ∀ z : ℤ, z.natAbs.size ≤ sysMaxBitSize C →
      |z| < ((2 ^ sysMaxBitSize C : ℕ) : ℤ) := fun z hz => by
    have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
    have h2 : 2 ^ z.natAbs.size ≤ 2 ^ sysMaxBitSize C := Nat.pow_le_pow_right (by norm_num) hz
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans_le h2
  exact ⟨hlt_of_size c.bound (hb.trans (le_max_right _ _)),
    fun z hz => hlt_of_size z ((hcs z hz).trans (le_max_right _ _))⟩

theorem khachE0_dominates (n m b : ℕ) (hb : 1 ≤ b) :
    (2 * n + m)! * (m * (2 ^ b + 1) ^ 2 + 1) ^ (2 * n + m) ≤ 2 ^ khachE0 n m b ∧
    m ! * ((n + 1) * (2 ^ b + 1) ^ 2 + 1) ^ m ≤ 2 ^ khachE0 n m b := by
  let d0 := 2 * n + m + 1
  let T := 2 ^ (2 * d0 + 2 * b + 2)
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have h2b1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have h2b_sq : (2 ^ b + 1) ^ 2 ≤ 2 ^ (2 * b + 2) := by
    calc (2 ^ b + 1) ^ 2 ≤ (2 ^ (b + 1)) ^ 2 := Nat.pow_le_pow_left h2b1 2
      _ = 2 ^ (2 * b + 2) := by rw [← pow_mul]; ring_nf
  have hbase_le : ∀ l : ℕ, l ≤ d0 → l * (2 ^ b + 1) ^ 2 + 1 ≤ T := fun l hl => by
    have h1 : l * (2 ^ b + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ b + 1) ^ 2 := by
      have : 1 ≤ (2 ^ b + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (2 * d0) := by
      have hd : l + 1 ≤ 2 * d0 := by omega
      exact hd.trans Nat.lt_two_pow_self.le
    calc l * (2 ^ b + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ b + 1) ^ 2 := h1
      _ ≤ 2 ^ (2 * d0) * 2 ^ (2 * b + 2) := Nat.mul_le_mul h2 h2b_sq
      _ = T := by dsimp only [T]; rw [← pow_add]; ring_nf
  have hgen : ∀ k l : ℕ, k ≤ d0 → l ≤ d0 →
      k ! * (l * (2 ^ b + 1) ^ 2 + 1) ^ k ≤ 2 ^ khachE0 n m b := fun k l hk hl => by
    have hkT : k ≤ T :=
      hk.trans ((by omega : d0 ≤ 2 * d0 + 2 * b + 2).trans Nat.lt_two_pow_self.le)
    have hpow : (2 * d0 + 2 * b + 2) * (2 * d0) ≤ khachE0 n m b := by
      unfold khachE0; dsimp only [d0]; nlinarith
    calc k ! * (l * (2 ^ b + 1) ^ 2 + 1) ^ k
        ≤ T ^ k * T ^ k :=
          Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
            (Nat.pow_le_pow_left (hbase_le l hl) k)
      _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
      _ ≤ T ^ (2 * d0) := Nat.pow_le_pow_right hT1 (by omega)
      _ = 2 ^ ((2 * d0 + 2 * b + 2) * (2 * d0)) := by dsimp only [T]; rw [← pow_mul]
      _ ≤ 2 ^ khachE0 n m b := Nat.pow_le_pow_right (by norm_num) hpow
  exact ⟨hgen (2 * n + m) m (by omega) (by omega),
    hgen m (n + 1) (by omega) (by omega)⟩

end ElementaryLemmas

section Perturbation

/-- **Perturbation soundness**: if `C` is infeasible over `ℚ`, then no real vector satisfies
`A x ≤ b + 2 ^ (-khachE1 n m b)`. -/
theorem perturbation_infeasible {C : List LinearInequality} {n : ℕ}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n)
    (hinfeas : C ∉ LPFeasibility) :
    let m := C.length
    let b := sysMaxBitSize C
    let A : Matrix (Fin m) (Fin n) ℤ := LPFeasibility.matrix C n
    let rhs : Fin m → ℤ := LPFeasibility.rhs C
    let eps : ℝ := ((2 ^ khachE1 n m b : ℕ) : ℝ)⁻¹
    ¬ ∃ x : Fin n → ℝ, ∀ i : Fin m,
      (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (rhs i : ℝ) + eps := by
  intro m b A rhs eps
  have hnotQ : ¬ ∃ x : Fin n → ℚ,
      A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (rhs i : ℚ) :=
    fun h => hinfeas ((LPFeasibility.mem_iff_exists_mulVec_le hn).mpr h)
  obtain ⟨hb1, hCbounds⟩ := sysMaxBitSize_bounds C
  have hA_le : ∀ i j, |A i j| ≤ ((2 ^ b : ℕ) : ℤ) := fun i j => by
    simp only [A, LPFeasibility.matrix, Matrix.of_apply]
    by_cases hj : j.1 < C[i.1].coeffs.length
    · exact (hCbounds _ (List.getElem_mem i.2)).2 _ (List.getD_mem 0 hj) |>.le
    · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
  have hrhs_le : ∀ i, |rhs i| ≤ ((2 ^ b : ℕ) : ℤ) := fun i =>
    (hCbounds _ (List.getElem_mem i.2)).1.le
  obtain ⟨y, hy0, hyA, hyb, hybound⟩ :=
    Matrix.exists_int_farkas_certificate (K := ℚ) hA_le hrhs_le hnotQ
  rintro ⟨x, hx⟩
  have hy_sum : ∑ i : Fin m, (y i : ℝ) * ((A.map (Int.cast : ℤ → ℝ) *ᵥ x) i) = 0 := by
    have hdot : (fun i => (y i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) =
        ((fun i => (y i : ℝ)) ᵥ* A.map (Int.cast : ℤ → ℝ)) ⬝ᵥ x :=
      Matrix.dotProduct_mulVec _ _ _
    have hvec : (fun i => (y i : ℝ)) ᵥ* A.map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have hj := congrFun hyA j
      have hcast : ((∑ i : Fin m, y i * A i j : ℤ) : ℝ) = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrArg (Int.cast : ℤ → ℝ) hj
      simpa [Matrix.vecMul, dotProduct] using hcast
    simpa [dotProduct, hvec] using hdot
  have hyb_le : ∑ i : Fin m, (y i : ℝ) * (rhs i : ℝ) ≤ -1 := by
    have : (∑ i : Fin m, y i * rhs i) ≤ -1 := by
      have : y ⬝ᵥ rhs < 0 := hyb
      simpa [dotProduct] using Int.le_sub_one_of_lt this
    exact_mod_cast this
  have hsum_y_le : ∑ i : Fin m, (y i : ℝ) < ((2 ^ khachE1 n m b : ℕ) : ℝ) := by
    have hK := (khachE0_dominates n m b hb1).2
    rw [Fintype.card_fin, Fintype.card_fin] at hybound
    have hyeach : ∀ i : Fin m, (y i : ℝ) ≤ ((2 ^ khachE0 n m b : ℕ) : ℝ) := fun i => by
      have hi : y i ≤ ((2 ^ khachE0 n m b : ℕ) : ℤ) :=
        (hybound i).trans (by exact_mod_cast hK)
      exact_mod_cast hi
    have hm_lt : m < 2 ^ (2 * n + m + 1 + 4) :=
      (by omega : m < 2 * n + m + 1 + 4).trans Nat.lt_two_pow_self
    have hmul : m * 2 ^ khachE0 n m b < 2 ^ khachE1 n m b := by
      unfold khachE1
      rw [Nat.add_assoc, pow_add, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left hm_lt (by positivity : 0 < 2 ^ khachE0 n m b)
    calc ∑ i : Fin m, (y i : ℝ)
        ≤ ∑ _i : Fin m, ((2 ^ khachE0 n m b : ℕ) : ℝ) := Finset.sum_le_sum fun i _ => hyeach i
      _ = (m : ℝ) * ((2 ^ khachE0 n m b : ℕ) : ℝ) := by simp
      _ < ((2 ^ khachE1 n m b : ℕ) : ℝ) := by exact_mod_cast hmul
  have hpos_pow : (0 : ℝ) < ((2 ^ khachE1 n m b : ℕ) : ℝ) := by positivity
  have hmain : (0 : ℝ) ≤ ∑ i : Fin m, (y i : ℝ) * ((rhs i : ℝ) + eps) := by
    rw [← hy_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hx i) (by exact_mod_cast hy0 i)
  have hsplit : ∑ i : Fin m, (y i : ℝ) * ((rhs i : ℝ) + eps) =
      (∑ i : Fin m, (y i : ℝ) * (rhs i : ℝ)) + eps * ∑ i : Fin m, (y i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have heps_mul : eps * ∑ i : Fin m, (y i : ℝ) < 1 := by
    dsimp only [eps]
    rw [inv_mul_lt_iff₀ hpos_pow, mul_one]
    exact hsum_y_le
  linarith

/-- **Perturbation completeness**: if `C` is feasible over `ℚ` and `1 ≤ n`, then there exists
`x* : Fin n → ℝ` such that the closed Euclidean ball `B(x*, δ)` (`δ = 2 ^ (-khachE2 n m b)`) is
contained in both the `ε`-perturbed polyhedron and the initial ball `E(R^2 • 1, 0)`
(`R = 2 ^ khachE1 n m b`). -/
theorem perturbation_feasible_ball {C : List LinearInequality} {n : ℕ}
    (hn_pos : 1 ≤ n) (hn : ∀ c ∈ C, c.coeffs.length ≤ n)
    (hfeas : C ∈ LPFeasibility) :
    let m := C.length
    let b := sysMaxBitSize C
    let A : Matrix (Fin m) (Fin n) ℤ := LPFeasibility.matrix C n
    let rhs : Fin m → ℤ := LPFeasibility.rhs C
    let eps : ℝ := ((2 ^ khachE1 n m b : ℕ) : ℝ)⁻¹
    let R : ℝ := ((2 ^ khachE1 n m b : ℕ) : ℝ)
    let delta : ℝ := ((2 ^ khachE2 n m b : ℕ) : ℝ)⁻¹
    ∃ x_star : Fin n → ℝ,
      (∀ j, |x_star j| ≤ ((2 ^ khachE0 n m b : ℕ) : ℝ)) ∧
      Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star ⊆
        Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 ∧
      ∀ x ∈ Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star,
        ∀ i : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (rhs i : ℝ) + eps := by
  intro m b A rhs eps R delta
  obtain ⟨xQ, hxQ⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hn).mp hfeas
  obtain ⟨hb1, hCbounds⟩ := sysMaxBitSize_bounds C
  have hA_le : ∀ i j, |A i j| ≤ ((2 ^ b : ℕ) : ℤ) := fun i j => by
    simp only [A, LPFeasibility.matrix, Matrix.of_apply]
    by_cases hj : j.1 < C[i.1].coeffs.length
    · exact (hCbounds _ (List.getElem_mem i.2)).2 _ (List.getD_mem 0 hj) |>.le
    · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
  have hrhs_le : ∀ i, |rhs i| ≤ ((2 ^ b : ℕ) : ℤ) := fun i =>
    (hCbounds _ (List.getElem_mem i.2)).1.le
  obtain ⟨d, p, hd, hAp, _, hp_bound⟩ :=
    Matrix.exists_int_mulVec_le (K := ℚ) hA_le hrhs_le hxQ
  have hK := (khachE0_dominates n m b hb1).1
  rw [Fintype.card_fin, Fintype.card_fin] at hp_bound
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    have : (1 : ℤ) ≤ d := by omega
    exact_mod_cast this
  let x_star : Fin n → ℝ := fun j => (p j : ℝ) / (d : ℝ)
  have hx_star_bound : ∀ j : Fin n, |x_star j| ≤ ((2 ^ khachE0 n m b : ℕ) : ℝ) := fun j => by
    have hpj : |p j| ≤ ((2 ^ khachE0 n m b : ℕ) : ℤ) :=
      (hp_bound j).trans (by exact_mod_cast hK)
    have hpjR : |(p j : ℝ)| ≤ ((2 ^ khachE0 n m b : ℕ) : ℝ) := by exact_mod_cast hpj
    calc |x_star j| = |(p j : ℝ)| / (d : ℝ) := by
          dsimp only [x_star]; rw [abs_div, abs_of_pos hdR]
      _ ≤ |(p j : ℝ)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hd1
      _ = |(p j : ℝ)| := div_one _
      _ ≤ ((2 ^ khachE0 n m b : ℕ) : ℝ) := hpjR
  have hx_star_feas : ∀ i : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ x_star) i ≤ (rhs i : ℝ) := by
    intro i
    have hi : ∑ j : Fin n, A i j * p j ≤ d * rhs i := by
      simpa [Matrix.mulVec, dotProduct] using hAp i
    have hiR : ∑ j : Fin n, (A i j : ℝ) * (p j : ℝ) ≤ (d : ℝ) * (rhs i : ℝ) := by exact_mod_cast hi
    have hmul : (A.map (Int.cast : ℤ → ℝ) *ᵥ x_star) i * (d : ℝ) =
        ∑ j : Fin n, (A i j : ℝ) * (p j : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, div_mul_cancel₀ _ hdR.ne']
    have hle : (A.map (Int.cast : ℤ → ℝ) *ᵥ x_star) i * (d : ℝ) ≤ (rhs i : ℝ) * (d : ℝ) := by
      rw [hmul, mul_comm (rhs i : ℝ)]; exact hiR
    exact le_of_mul_le_mul_right hle hdR
  have hdelta_pos : (0 : ℝ) < delta := by dsimp only [delta]; positivity
  have hR_pos : (0 : ℝ) < R := by dsimp only [R]; positivity
  refine ⟨x_star, hx_star_bound, ?_, ?_⟩
  · intro x hx
    rw [Matrix.ellipsoid_sq_smul_one hdelta_pos.ne'] at hx
    rw [Matrix.ellipsoid_sq_smul_one hR_pos.ne']
    rw [Set.mem_ofPred_eq, sub_zero]
    rw [Set.mem_ofPred_eq] at hx
    -- `‖x‖² ≤ 2 ‖x_star‖² + 2 ‖x - x_star‖² ≤ R²`.
    have htri : x ⬝ᵥ x ≤ 2 * (x_star ⬝ᵥ x_star) + 2 * ((x - x_star) ⬝ᵥ (x - x_star)) := by
      have h0 : 0 ≤ (2 • x_star - x) ⬝ᵥ (2 • x_star - x) :=
        Finset.sum_nonneg fun j _ => mul_self_nonneg _
      have hid : 2 * (x_star ⬝ᵥ x_star) + 2 * ((x - x_star) ⬝ᵥ (x - x_star)) - x ⬝ᵥ x =
          (2 • x_star - x) ⬝ᵥ (2 • x_star - x) := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
      linarith
    have hxstar_sq : x_star ⬝ᵥ x_star ≤ (n : ℝ) * (((2 ^ khachE0 n m b : ℕ) : ℝ) ^ 2) := by
      simp only [dotProduct]
      calc ∑ j : Fin n, x_star j * x_star j
          ≤ ∑ _j : Fin n, (((2 ^ khachE0 n m b : ℕ) : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq, ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (x_star j), hx_star_bound j]) (hx_star_bound j)
        _ = (n : ℝ) * (((2 ^ khachE0 n m b : ℕ) : ℝ) ^ 2) := by simp
    have hdelta_le1 : delta ^ 2 ≤ 1 := by
      have h1 : delta ≤ 1 := by
        dsimp only [delta]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
      nlinarith
    have h4n : 4 * n * (2 ^ khachE0 n m b) ^ 2 + 2 ≤ (2 ^ khachE1 n m b) ^ 2 := by
      have h1 : 4 * n + 2 ≤ 2 ^ (2 * (2 * n + m + 1 + 4)) := by
        have : 4 * n + 2 ≤ 2 * (2 * n + m + 1 + 4) := by omega
        exact this.trans Nat.lt_two_pow_self.le
      have hpow : (2 ^ khachE1 n m b) ^ 2 =
          2 ^ (2 * (2 * n + m + 1 + 4)) * (2 ^ khachE0 n m b) ^ 2 := by
        unfold khachE1
        rw [Nat.add_assoc, pow_add, mul_pow, mul_comm]
        rw [← pow_mul, mul_comm _ 2]
      have hpos : 1 ≤ (2 ^ khachE0 n m b) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
      calc 4 * n * (2 ^ khachE0 n m b) ^ 2 + 2
          ≤ 4 * n * (2 ^ khachE0 n m b) ^ 2 + 2 * (2 ^ khachE0 n m b) ^ 2 :=
            Nat.add_le_add_left (by omega) _
        _ = (4 * n + 2) * (2 ^ khachE0 n m b) ^ 2 := by ring
        _ ≤ 2 ^ (2 * (2 * n + m + 1 + 4)) * (2 ^ khachE0 n m b) ^ 2 :=
            Nat.mul_le_mul_right _ h1
        _ = (2 ^ khachE1 n m b) ^ 2 := hpow.symm
    have h4nR : 2 * ((n : ℝ) * (((2 ^ khachE0 n m b : ℕ) : ℝ) ^ 2)) + 2 * 1 ≤ R ^ 2 := by
      dsimp only [R]
      have hcast :
          (4 : ℝ) * (n : ℝ) * ((2 ^ khachE0 n m b : ℕ) : ℝ) ^ 2 + 2 ≤
            ((2 ^ khachE1 n m b : ℕ) : ℝ) ^ 2 := by
        have h := (Nat.cast_le (α := ℝ)).mpr h4n
        push_cast at h ⊢
        linarith
      have hnn : (0 : ℝ) ≤ (n : ℝ) * ((2 ^ khachE0 n m b : ℕ) : ℝ) ^ 2 := by positivity
      linarith
    linarith
  · intro x hx i
    rw [Matrix.ellipsoid_sq_smul_one hdelta_pos.ne', Set.mem_ofPred_eq] at hx
    have hcoord : ∀ j : Fin n, |x j - x_star j| ≤ delta := fun j => by
      have hj : (x j - x_star j) ^ 2 ≤ delta ^ 2 := by
        have hsum : (x j - x_star j) * (x j - x_star j) ≤ (x - x_star) ⬝ᵥ (x - x_star) :=
          Finset.single_le_sum (f := fun k => (x k - x_star k) * (x k - x_star k))
            (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
        rw [sq]
        exact hsum.trans hx
      have hsq : |x j - x_star j| ^ 2 ≤ delta ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (x j - x_star j)]
    have hdiff : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i - (A.map (Int.cast : ℤ → ℝ) *ᵥ x_star) i ≤
        eps := by
      have heq : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i - (A.map (Int.cast : ℤ → ℝ) *ᵥ x_star) i =
          ∑ j : Fin n, (A i j : ℝ) * (x j - x_star j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      have hnb : n * 2 ^ b ≤ 2 ^ (khachE2 n m b - khachE1 n m b) := by
        have hsub : khachE2 n m b - khachE1 n m b = (2 * n + m + 1) + b + 4 := by
          unfold khachE2; omega
        rw [hsub, Nat.add_right_comm, pow_add]
        have hn2 : n ≤ 2 ^ (2 * n + m + 1 + 4) :=
          (by omega : n ≤ 2 * n + m + 1 + 4).trans Nat.lt_two_pow_self.le
        exact Nat.mul_le_mul_right (2 ^ b) hn2
      have hnb_mul : (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * delta ≤ eps := by
        dsimp only [delta, eps]
        have hpow_eq : (2 ^ khachE2 n m b : ℕ) =
            2 ^ khachE1 n m b * 2 ^ (khachE2 n m b - khachE1 n m b) := by
          rw [← pow_add, Nat.add_sub_of_le (by unfold khachE2; omega)]
        have hpos1 : (0 : ℝ) < ((2 ^ khachE1 n m b : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((2 ^ khachE2 n m b : ℕ) : ℝ) := by positivity
        rw [mul_inv_le_iff₀ hpos2, inv_mul_eq_div, le_div_iff₀ hpos1]
        have : (n * 2 ^ b * 2 ^ khachE1 n m b : ℕ) ≤ 2 ^ khachE2 n m b := by
          rw [hpow_eq, mul_comm (2 ^ khachE1 n m b)]
          exact Nat.mul_le_mul_right _ hnb
        exact_mod_cast this
      calc ∑ j : Fin n, (A i j : ℝ) * (x j - x_star j)
          ≤ ∑ j : Fin n, |(A i j : ℝ) * (x j - x_star j)| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ _j : Fin n, ((2 ^ b : ℕ) : ℝ) * delta := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hA_le i j) (hcoord j)
              (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * delta := by simp [mul_assoc]
        _ ≤ eps := hnb_mul
    linarith [hx_star_feas i]

end Perturbation

section MatrixInequalities

variable {n : ℕ}

/-- **Loewner inversion monotonicity** (elementary 3-line ring proof, zero spectral theory):
if `P` and `Q` are positive definite and `P ⪯ Q` (meaning `∀ v, vᵀ P v ≤ vᵀ Q v`), then
`Q⁻¹ ⪯ P⁻¹`. -/
theorem inv_le_inv_of_posDef_le {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hle : ∀ v : Fin n → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v)) :
    ∀ v : Fin n → ℝ, v ⬝ᵥ (Q⁻¹ *ᵥ v) ≤ v ⬝ᵥ (P⁻¹ *ᵥ v) := by
  intro v
  let u := Q⁻¹ *ᵥ v
  let w := P⁻¹ *ᵥ v
  have hPu : P *ᵥ w = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), Matrix.one_mulVec]
  have hQu : Q *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit), Matrix.one_mulVec]
  have hP_nonneg : 0 ≤ (u - w) ⬝ᵥ (P *ᵥ (u - w)) := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (u - w)
  have hQP_nonneg : 0 ≤ u ⬝ᵥ (Q *ᵥ u) - u ⬝ᵥ (P *ᵥ u) := sub_nonneg.mpr (hle u)
  have hsym : u ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ u) := hP.isHermitian.isSymm.dotProduct_mulVec_comm
  have hvu : v ⬝ᵥ u = u ⬝ᵥ v := dotProduct_comm _ _
  have hvw : v ⬝ᵥ w = w ⬝ᵥ v := dotProduct_comm _ _
  have hid : v ⬝ᵥ w - v ⬝ᵥ u = (u - w) ⬝ᵥ (P *ᵥ (u - w)) + (u ⬝ᵥ (Q *ᵥ u) - u ⬝ᵥ (P *ᵥ u)) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hPu, hQu]
    have h1 : w ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ v := by rw [← hsym, hPu]
    rw [h1, hvu, hvw]
    ring
  change v ⬝ᵥ u ≤ v ⬝ᵥ w
  linarith

/-- **Parallelogram + Cauchy–Schwarz spectral lower bound**: if `B(x*, δ) ⊆ E(A, c)` with `A`
positive definite and `δ > 0`, then `vᵀ A⁻¹ v ≤ δ⁻² ‖v‖²` and `δ² ‖v‖² ≤ vᵀ A v` for every `v`. -/
theorem spectral_lower_bound_of_ball_subset {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {c x_star : Fin n → ℝ} {delta : ℝ} (hdelta : 0 < delta)
    (hsub : Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star ⊆
      Matrix.ellipsoid A c) :
    (∀ v : Fin n → ℝ, v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ delta⁻¹ ^ 2 * (v ⬝ᵥ v)) ∧
    (∀ v : Fin n → ℝ, delta ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) := by
  have hinv_le : ∀ v : Fin n → ℝ, v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ delta⁻¹ ^ 2 * (v ⬝ᵥ v) := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hv2 : 0 < v ⬝ᵥ v := by
        have hpos : 0 < v ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) :=
          Matrix.PosDef.one.dotProduct_mulVec_pos hv
        simpa using hpos
      let r : ℝ := Real.sqrt (v ⬝ᵥ v)
      have hr : 0 < r := Real.sqrt_pos.mpr hv2
      let u : Fin n → ℝ := (delta / r) • v
      have hu_norm : u ⬝ᵥ u = delta ^ 2 := by
        simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hrsq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv2.le
        field_simp
        rw [hrsq]
      have hplus : x_star + u ∈ Matrix.ellipsoid A c := by
        apply hsub
        rw [Matrix.ellipsoid_sq_smul_one hdelta.ne', Set.mem_ofPred_eq]
        simpa [add_sub_cancel_left] using hu_norm.le
      have hminus : x_star - u ∈ Matrix.ellipsoid A c := by
        apply hsub
        rw [Matrix.ellipsoid_sq_smul_one hdelta.ne', Set.mem_ofPred_eq]
        have : (x_star - u - x_star) ⬝ᵥ (x_star - u - x_star) = u ⬝ᵥ u := by
          simp [sub_sub_cancel_left]
        rw [this]
        exact hu_norm.le
      rw [Matrix.mem_ellipsoid] at hplus hminus
      let d0 := x_star - c
      have h1 : x_star + u - c = d0 + u := by dsimp only [d0]; abel
      have h2 : x_star - u - c = d0 - u := by dsimp only [d0]; abel
      rw [h1] at hplus
      rw [h2] at hminus
      have hsym : d0 ⬝ᵥ (A⁻¹ *ᵥ u) = u ⬝ᵥ (A⁻¹ *ᵥ d0) :=
        hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm
      have hpara : (d0 + u) ⬝ᵥ (A⁻¹ *ᵥ (d0 + u)) + (d0 - u) ⬝ᵥ (A⁻¹ *ᵥ (d0 - u)) =
          2 * (d0 ⬝ᵥ (A⁻¹ *ᵥ d0)) + 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
          add_dotProduct, sub_dotProduct, hsym]
        ring
      have hd0_nn : 0 ≤ d0 ⬝ᵥ (A⁻¹ *ᵥ d0) := by
        simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg d0
      have hu_le1 : u ⬝ᵥ (A⁻¹ *ᵥ u) ≤ 1 := by linarith
      have hu_scale : u ⬝ᵥ (A⁻¹ *ᵥ u) = (delta / r) ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
        simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hu_scale] at hu_le1
      have hrsq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv2.le
      have hscale_pos : 0 < (delta / r) ^ 2 := by positivity
      have hdiv : v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ 1 / (delta / r) ^ 2 :=
        (le_div_iff₀' hscale_pos).mpr hu_le1
      calc v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ 1 / (delta / r) ^ 2 := hdiv
        _ = delta⁻¹ ^ 2 * (v ⬝ᵥ v) := by rw [← hrsq]; field_simp
  refine ⟨hinv_le, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hv2 : 0 < v ⬝ᵥ v := by
      have hpos : 0 < v ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) :=
        Matrix.PosDef.one.dotProduct_mulVec_pos hv
      simpa using hpos
    have hcs := hA.star_dotProduct_mulVec_mul_le v (A⁻¹ *ᵥ v)
    have hAA : A *ᵥ (A⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
    simp only [star_trivial, hAA] at hcs
    have hsym : (A⁻¹ *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (A⁻¹ *ᵥ v) := dotProduct_comm _ _
    rw [hsym] at hcs
    have hle := hinv_le v
    have hApos : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
    have hprod : (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (A *ᵥ v)) * (delta⁻¹ ^ 2 * (v ⬝ᵥ v)) := by
      calc (v ⬝ᵥ v) ^ 2 = (v ⬝ᵥ v) * (v ⬝ᵥ v) := sq _
        _ ≤ (v ⬝ᵥ (A *ᵥ v)) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := hcs
        _ ≤ (v ⬝ᵥ (A *ᵥ v)) * (delta⁻¹ ^ 2 * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hle hApos
    have hcancel : v ⬝ᵥ v ≤ (v ⬝ᵥ (A *ᵥ v)) * delta⁻¹ ^ 2 := by
      nlinarith
    have hmul : delta ^ 2 * (v ⬝ᵥ v) ≤ delta ^ 2 * ((v ⬝ᵥ (A *ᵥ v)) * delta⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hcancel (sq_nonneg _)
    have hsimp : delta ^ 2 * ((v ⬝ᵥ (A *ᵥ v)) * delta⁻¹ ^ 2) = v ⬝ᵥ (A *ᵥ v) := by
      field_simp
    linarith

/-- Quadratic form bound for a symmetric matrix from an entrywise bound `|E i j| ≤ η`:
`|vᵀ E v| ≤ n * η * ‖v‖²`. -/
theorem abs_dotProduct_mulVec_le {E : Matrix (Fin n) (Fin n) ℝ} {eta : ℝ}
    (heta : 0 ≤ eta) (hE : ∀ i j, |E i j| ≤ eta) (v : Fin n → ℝ) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ (n : ℝ) * eta * (v ⬝ᵥ v) := by
  have h1 : |v ⬝ᵥ (E *ᵥ v)| ≤ eta * (∑ i : Fin n, |v i|) ^ 2 := by
    have hsum : v ⬝ᵥ (E *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, v i * E i j * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    calc |∑ i : Fin n, ∑ j : Fin n, v i * E i j * v j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, v i * E i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * E i j * v j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, eta * (|v i| * |v j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h := mul_le_mul_of_nonneg_left (hE i j)
            (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
          linarith
      _ = eta * (∑ i : Fin n, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * (v ⬝ᵥ v) := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|v i| - |v j|) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hid : ∑ i : Fin n, ∑ j : Fin n, (|v i| - |v j|) ^ 2 =
        2 * ((n : ℝ) * (v ⬝ᵥ v) - (∑ i : Fin n, |v i|) ^ 2) := by
      have hexp : ∑ i : Fin n, ∑ j : Fin n, (|v i| - |v j|) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (v i * v i + v j * v j - 2 * (|v i| * |v j|)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have h1 : |v i| ^ 2 = v i * v i := by rw [sq_abs, sq]
        have h2 : |v j| ^ 2 = v j * v j := by rw [sq_abs, sq]
        linarith [show (|v i| - |v j|) ^ 2 = |v i| ^ 2 + |v j| ^ 2 - 2 * (|v i| * |v j|) by ring]
      rw [hexp]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, dotProduct, sq]
      ring
    linarith
  calc |v ⬝ᵥ (E *ᵥ v)| ≤ eta * (∑ i : Fin n, |v i|) ^ 2 := h1
    _ ≤ eta * ((n : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs heta
    _ = (n : ℝ) * eta * (v ⬝ᵥ v) := by ring

/-- Upper Loewner bound for `centralCutShape`: for `n ≥ 1`, `centralCutShape A a ⪯ (4 / 3) A`. -/
theorem centralCutShape_le_four_thirds {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (v : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.centralCutShape A a *ᵥ v) ≤ (4 / 3 : ℝ) * (v ⬝ᵥ (A *ᵥ v)) := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact ha (Subsingleton.elim _ _)
  have hn1 : 1 ≤ n := hn_pos
  rcases eq_or_lt_of_le hn1 with h1 | h2
  · have hcard : Fintype.card (Fin n) = 1 := by rw [Fintype.card_fin]; omega
    rw [Matrix.centralCutShape_of_card_eq_one hA ha hcard, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
    linarith
  · have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    rw [Matrix.centralCutShape_of_two_le_card A a hcard]
    simp only [Fintype.card_fin, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul,
      dotProduct_sub, smul_eq_mul]
    have hbb : 0 ≤ v ⬝ᵥ
        (Matrix.vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) *ᵥ v) := by
      have h := Matrix.posSemidef_vecMulVec_self_star (Matrix.centralCutDir A a)
      simpa using h.dotProduct_mulVec_nonneg v
    have hcoeff_pos : 0 ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      have : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have hcoeff_le : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ 4 / 3 := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      have hden : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
      rw [div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    have h2n1 : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
    have hsub_le : v ⬝ᵥ (A *ᵥ v) -
        2 / ((n : ℝ) + 1) *
          (v ⬝ᵥ (Matrix.vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) *ᵥ v)) ≤
        v ⬝ᵥ (A *ᵥ v) := by nlinarith
    have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
    calc (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) *
          (v ⬝ᵥ (A *ᵥ v) -
            2 / ((n : ℝ) + 1) *
              (v ⬝ᵥ (Matrix.vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) *ᵥ v)))
        ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) * (v ⬝ᵥ (A *ᵥ v)) :=
          mul_le_mul_of_nonneg_left hsub_le hcoeff_pos
      _ ≤ (4 / 3 : ℝ) * (v ⬝ᵥ (A *ᵥ v)) := mul_le_mul_of_nonneg_right hcoeff_le hnn

/-- Entry bound from an upper Loewner bound `A ⪯ M I`: every entry satisfies `|A i j| ≤ M`. -/
theorem abs_entry_le_of_quad_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {M : ℝ}
    (hle : ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ M * (v ⬝ᵥ v)) (i j : Fin n) :
    |A i j| ≤ M := by
  let ei : Fin n → ℝ := Pi.single i 1
  let ej : Fin n → ℝ := Pi.single j 1
  have hsingle_A : ∀ p q : Fin n, (Pi.single p (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single q (1 : ℝ)) = A p q :=
    fun p q => by simp [Matrix.mulVec_single, single_dotProduct]
  have hsingle_dot : ∀ p : Fin n, (Pi.single p (1 : ℝ)) ⬝ᵥ (Pi.single p (1 : ℝ)) = 1 :=
    fun p => by simp
  have hdiag : ∀ k : Fin n, A k k ≤ M := fun k => by
    have hk := hle (Pi.single k 1)
    rwa [hsingle_A k k, hsingle_dot k, mul_one] at hk
  have hsym : A j i = A i j := (congrFun (congrFun hA.isHermitian.isSymm.eq i) j)
  have hplus : 0 ≤ (ei + ej) ⬝ᵥ (A *ᵥ (ei + ej)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (ei + ej)
  have hminus : 0 ≤ (ei - ej) ⬝ᵥ (A *ᵥ (ei - ej)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (ei - ej)
  have hqp : (ei + ej) ⬝ᵥ (A *ᵥ (ei + ej)) = A i i + A j j + 2 * A i j := by
    simp only [ei, ej, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsingle_A, hsym]
    ring
  have hqm : (ei - ej) ⬝ᵥ (A *ᵥ (ei - ej)) = A i i + A j j - 2 * A i j := by
    simp only [ei, ej, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsingle_A, hsym]
    ring
  rw [hqp] at hplus
  rw [hqm] at hminus
  have hi := hdiag i
  have hj := hdiag j
  rw [abs_le]
  constructor <;> linarith

/-- Center coordinate bound: if `x* ∈ E(A, c)` and `A ⪯ M I`, then `|c i - x* i| ≤ √M`. -/
theorem abs_center_sub_le_sqrt {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {c x_star : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ M * (v ⬝ᵥ v))
    (hx : x_star ∈ Matrix.ellipsoid A c) (i : Fin n) :
    |c i - x_star i| ≤ Real.sqrt M := by
  let ei : Fin n → ℝ := Pi.single i 1
  let d := x_star - c
  have hcs := hA.star_dotProduct_mulVec_mul_le ei (A⁻¹ *ᵥ d)
  have hAA : A *ᵥ (A⁻¹ *ᵥ d) = d := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  simp only [star_trivial, hAA] at hcs
  have heid : ei ⬝ᵥ d = x_star i - c i := by
    simp [ei, d, single_dotProduct]
  have hAei : ei ⬝ᵥ (A *ᵥ ei) ≤ M := by
    have h := hle ei
    have h1 : ei ⬝ᵥ ei = 1 := by simp [ei]
    rwa [h1, mul_one] at h
  have hd_le1 : (A⁻¹ *ᵥ d) ⬝ᵥ d ≤ 1 := by
    rw [dotProduct_comm]
    exact Matrix.mem_ellipsoid.mp hx
  have hAei_nn : 0 ≤ ei ⬝ᵥ (A *ᵥ ei) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg ei
  have hd_nn : 0 ≤ (A⁻¹ *ᵥ d) ⬝ᵥ d := by
    rw [dotProduct_comm]
    simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg d
  have hsq : (c i - x_star i) ^ 2 ≤ M := by
    have h1 : (x_star i - c i) ^ 2 ≤ (ei ⬝ᵥ (A *ᵥ ei)) * ((A⁻¹ *ᵥ d) ⬝ᵥ d) := by
      rw [← heid, sq]; exact hcs
    have h2 : (ei ⬝ᵥ (A *ᵥ ei)) * ((A⁻¹ *ᵥ d) ⬝ᵥ d) ≤ M * 1 :=
      mul_le_mul hAei hd_le1 hd_nn hM
    nlinarith
  have hsq_abs : |c i - x_star i| ^ 2 ≤ (Real.sqrt M) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt hM]; exact hsq
  nlinarith [abs_nonneg (c i - x_star i), Real.sqrt_nonneg M]

/-- **Perturbed ellipsoid containment**: if `A'` is `PosDef`, `B(x*, δ) ⊆ E(A', c')`,
`(1 + 2τ) A' ⪯ Ã` with `0 < τ ≤ 1/16`, and `‖c̃ - c'‖₂ ≤ (τ/2) δ`, then
`E(A', c') ⊆ E(Ã, c̃)`. -/
theorem ellipsoid_subset_of_approx {A' Atilde : Matrix (Fin n) (Fin n) ℝ}
    (hA' : A'.PosDef) (hAtilde : Atilde.PosDef)
    {c' ctilde x_star : Fin n → ℝ} {delta tau : ℝ}
    (hdelta : 0 < delta) (htau_pos : 0 < tau) (htau_le : tau ≤ 1 / 16)
    (hball : Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star ⊆
      Matrix.ellipsoid A' c')
    (hloew : ∀ v : Fin n → ℝ, (1 + 2 * tau) * (v ⬝ᵥ (A' *ᵥ v)) ≤ v ⬝ᵥ (Atilde *ᵥ v))
    (hc : (c' - ctilde) ⬝ᵥ (c' - ctilde) ≤ (tau / 2 * delta) ^ 2) :
    Matrix.ellipsoid A' c' ⊆ Matrix.ellipsoid Atilde ctilde := by
  have hinv_ball := (spectral_lower_bound_of_ball_subset hA' hdelta hball).1
  have hpos_fac : 0 < 1 + 2 * tau := by linarith
  have hscale_pd : ((1 + 2 * tau) • A').PosDef := hA'.smul hpos_fac
  have hinv_le : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (Atilde⁻¹ *ᵥ v) ≤ (1 + 2 * tau)⁻¹ * (v ⬝ᵥ (A'⁻¹ *ᵥ v)) := by
    intro v
    have h := inv_le_inv_of_posDef_le hscale_pd hAtilde (fun w => by
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hloew w) v
    have hinv_smul : ((1 + 2 * tau) • A')⁻¹ = (1 + 2 * tau)⁻¹ • A'⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hpos_fac.ne', one_smul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A').mp hA'.isUnit)]
    simpa [hinv_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using h
  intro x hx
  rw [Matrix.mem_ellipsoid] at hx ⊢
  let u := x - c'
  let e := c' - ctilde
  have hsplit : x - ctilde = u + e := by dsimp only [u, e]; abel
  rw [hsplit]
  -- Young's inequality for PSD quadratic form `M = Atilde⁻¹`:
  -- `(u + e)ᵀ M (u + e) ≤ (1 + τ) uᵀ M u + (1 + τ⁻¹) eᵀ M e`.
  have hyoung : (u + e) ⬝ᵥ (Atilde⁻¹ *ᵥ (u + e)) ≤
      (1 + tau) * (u ⬝ᵥ (Atilde⁻¹ *ᵥ u)) + (1 + tau⁻¹) * (e ⬝ᵥ (Atilde⁻¹ *ᵥ e)) := by
    have hnn : 0 ≤ (tau • u - e) ⬝ᵥ (Atilde⁻¹ *ᵥ (tau • u - e)) := by
      simpa using hAtilde.inv.posSemidef.dotProduct_mulVec_nonneg (tau • u - e)
    have hsym : u ⬝ᵥ (Atilde⁻¹ *ᵥ e) = e ⬝ᵥ (Atilde⁻¹ *ᵥ u) :=
      hAtilde.inv.isHermitian.isSymm.dotProduct_mulVec_comm
    have hexp : (tau • u - e) ⬝ᵥ (Atilde⁻¹ *ᵥ (tau • u - e)) =
        tau ^ 2 * (u ⬝ᵥ (Atilde⁻¹ *ᵥ u)) - 2 * tau * (u ⬝ᵥ (Atilde⁻¹ *ᵥ e)) +
          e ⬝ᵥ (Atilde⁻¹ *ᵥ e) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
      ring
    have hexp2 : (u + e) ⬝ᵥ (Atilde⁻¹ *ᵥ (u + e)) =
        u ⬝ᵥ (Atilde⁻¹ *ᵥ u) + 2 * (u ⬝ᵥ (Atilde⁻¹ *ᵥ e)) + e ⬝ᵥ (Atilde⁻¹ *ᵥ e) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsym]
      ring
    have hdiv : 2 * (u ⬝ᵥ (Atilde⁻¹ *ᵥ e)) ≤
        tau * (u ⬝ᵥ (Atilde⁻¹ *ᵥ u)) + tau⁻¹ * (e ⬝ᵥ (Atilde⁻¹ *ᵥ e)) := by
      have : 2 * tau * (u ⬝ᵥ (Atilde⁻¹ *ᵥ e)) ≤
          tau ^ 2 * (u ⬝ᵥ (Atilde⁻¹ *ᵥ u)) + e ⬝ᵥ (Atilde⁻¹ *ᵥ e) := by linarith
      have hmul := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr htau_pos.le)
      have h1 : tau⁻¹ * (2 * tau * (u ⬝ᵥ (Atilde⁻¹ *ᵥ e))) = 2 * (u ⬝ᵥ (Atilde⁻¹ *ᵥ e)) := by
        field_simp
      have h2 : tau⁻¹ * (tau ^ 2 * (u ⬝ᵥ (Atilde⁻¹ *ᵥ u)) + e ⬝ᵥ (Atilde⁻¹ *ᵥ e)) =
          tau * (u ⬝ᵥ (Atilde⁻¹ *ᵥ u)) + tau⁻¹ * (e ⬝ᵥ (Atilde⁻¹ *ᵥ e)) := by
        field_simp
      linarith
    linarith
  have hu_le : u ⬝ᵥ (Atilde⁻¹ *ᵥ u) ≤ (1 + 2 * tau)⁻¹ := by
    calc u ⬝ᵥ (Atilde⁻¹ *ᵥ u) ≤ (1 + 2 * tau)⁻¹ * (u ⬝ᵥ (A'⁻¹ *ᵥ u)) := hinv_le u
      _ ≤ (1 + 2 * tau)⁻¹ * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (1 + 2 * tau)⁻¹ := mul_one _
  have he_le : e ⬝ᵥ (Atilde⁻¹ *ᵥ e) ≤ (1 + 2 * tau)⁻¹ * (tau ^ 2 / 4) := by
    have he1 : e ⬝ᵥ (A'⁻¹ *ᵥ e) ≤ tau ^ 2 / 4 := by
      calc e ⬝ᵥ (A'⁻¹ *ᵥ e) ≤ delta⁻¹ ^ 2 * (e ⬝ᵥ e) := hinv_ball e
        _ ≤ delta⁻¹ ^ 2 * (tau / 2 * delta) ^ 2 := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = tau ^ 2 / 4 := by field_simp; ring
    exact (hinv_le e).trans (mul_le_mul_of_nonneg_left he1 (by positivity))
  have hcomb :
      (1 + tau) * (1 + 2 * tau)⁻¹ + (1 + tau⁻¹) * ((1 + 2 * tau)⁻¹ * (tau ^ 2 / 4)) ≤ 1 := by
    have hnum : (1 + tau) + (1 + tau⁻¹) * (tau ^ 2 / 4) ≤ 1 + 2 * tau := by
      have h1 : (1 + tau⁻¹) * (tau ^ 2 / 4) = (tau ^ 2 + tau) / 4 := by field_simp
      rw [h1]
      nlinarith
    have hfact : (1 + tau) * (1 + 2 * tau)⁻¹ + (1 + tau⁻¹) * ((1 + 2 * tau)⁻¹ * (tau ^ 2 / 4)) =
        ((1 + tau) + (1 + tau⁻¹) * (tau ^ 2 / 4)) / (1 + 2 * tau) := by
      field_simp
    rw [hfact, div_le_one hpos_fac]
    exact hnum
  have h1 : (1 + tau) * (u ⬝ᵥ (Atilde⁻¹ *ᵥ u)) ≤ (1 + tau) * (1 + 2 * tau)⁻¹ :=
    mul_le_mul_of_nonneg_left hu_le (by positivity)
  have h2 : (1 + tau⁻¹) * (e ⬝ᵥ (Atilde⁻¹ *ᵥ e)) ≤
      (1 + tau⁻¹) * ((1 + 2 * tau)⁻¹ * (tau ^ 2 / 4)) :=
    mul_le_mul_of_nonneg_left he_le (by positivity)
  linarith

/-- **Perturbed volume bound** (via `measure_mono`, zero determinant monotonicity!):
if `Atilde ⪯ (1 + 4τ) A'` with `τ ≤ 1 / (16 n (n + 1))` and `n ≥ 1`, then
`vol E(Atilde, ctilde) < exp (-1 / (4 (n + 1))) * vol E(A, c)`. -/
theorem volume_perturbed_lt {A A' Atilde : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hAtilde : Atilde.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0)
    (hA'_eq : A' = Matrix.centralCutShape A a)
    (c ctilde : Fin n → ℝ) {tau : ℝ} (htau_pos : 0 < tau)
    (htau_le : tau ≤ 1 / (16 * (n : ℝ) * ((n : ℝ) + 1)))
    (hupper : ∀ v : Fin n → ℝ, v ⬝ᵥ (Atilde *ᵥ v) ≤ (1 + 4 * tau) * (v ⬝ᵥ (A' *ᵥ v))) :
    MeasureTheory.volume (Matrix.ellipsoid Atilde ctilde) <
      ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
        MeasureTheory.volume (Matrix.ellipsoid A c) := by
  have hA' : A'.PosDef := hA'_eq ▸ hA.centralCutShape ha
  have hfac_pos : 0 < 1 + 4 * tau := by linarith
  have hscale_pd : ((1 + 4 * tau) • A').PosDef := hA'.smul hfac_pos
  have hsub0 : Matrix.ellipsoid Atilde 0 ⊆ Matrix.ellipsoid ((1 + 4 * tau) • A') 0 := by
    intro x hx
    rw [Matrix.mem_ellipsoid, sub_zero] at hx ⊢
    have hinv := inv_le_inv_of_posDef_le hAtilde hscale_pd (fun v => by
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hupper v) x
    exact hinv.trans hx
  have hvol_eq_c : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (z : Fin n → ℝ),
      MeasureTheory.volume (Matrix.ellipsoid M z) = MeasureTheory.volume (Matrix.ellipsoid M 0) :=
    fun M hM z => by rw [Matrix.volume_ellipsoid hM z, Matrix.volume_ellipsoid hM 0]
  have hvol_scale : MeasureTheory.volume (Matrix.ellipsoid ((1 + 4 * tau) • A') 0) =
      ENNReal.ofReal (Real.sqrt ((1 + 4 * tau) ^ n)) *
        MeasureTheory.volume (Matrix.ellipsoid A' (Matrix.centralCutCenter A c a)) := by
    rw [Matrix.volume_ellipsoid hscale_pd 0,
      Matrix.volume_ellipsoid hA' (Matrix.centralCutCenter A c a),
      Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
  have hsqrt_le : Real.sqrt ((1 + 4 * tau) ^ n) ≤ Real.exp (1 / (4 * ((n : ℝ) + 1))) := by
    have hpow : (1 + 4 * tau) ^ n ≤ Real.exp (4 * tau * (n : ℝ)) := by
      calc (1 + 4 * tau) ^ n ≤ (Real.exp (4 * tau)) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * tau)]) n
        _ = Real.exp ((n : ℝ) * (4 * tau)) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (4 * tau * (n : ℝ)) := by ring_nf
    have hexp_le : 4 * tau * (n : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have hn0 : 0 < n := by
          by_contra h0
          have hzero : n = 0 := by omega
          subst hzero
          exact ha (Subsingleton.elim _ _)
        exact_mod_cast hn0
      have h1 : 4 * tau * (n : ℝ) ≤ 4 * (1 / (16 * (n : ℝ) * ((n : ℝ) + 1))) * (n : ℝ) := by
        gcongr
      have h2 : 4 * (1 / (16 * (n : ℝ) * ((n : ℝ) + 1))) * (n : ℝ) = 1 / (4 * ((n : ℝ) + 1)) := by
        field_simp; ring
      have h3 : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
        have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hsqrt_exp : Real.sqrt (Real.exp (1 / (2 * ((n : ℝ) + 1)))) =
        Real.exp (1 / (4 * ((n : ℝ) + 1))) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    calc Real.sqrt ((1 + 4 * tau) ^ n)
        ≤ Real.sqrt (Real.exp (4 * tau * (n : ℝ))) := Real.sqrt_le_sqrt hpow
      _ ≤ Real.sqrt (Real.exp (1 / (2 * ((n : ℝ) + 1)))) :=
          Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hexp_le)
      _ = Real.exp (1 / (4 * ((n : ℝ) + 1))) := hsqrt_exp
  have hcut := Matrix.volume_ellipsoid_centralCut_lt hA ha c
  rw [Fintype.card_fin] at hcut
  have h1 : MeasureTheory.volume (Matrix.ellipsoid Atilde ctilde) ≤
      ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) *
        MeasureTheory.volume (Matrix.ellipsoid A' (Matrix.centralCutCenter A c a)) := by
    rw [hvol_eq_c Atilde hAtilde ctilde]
    calc MeasureTheory.volume (Matrix.ellipsoid Atilde 0)
        ≤ MeasureTheory.volume (Matrix.ellipsoid ((1 + 4 * tau) • A') 0) :=
          MeasureTheory.measure_mono hsub0
      _ = ENNReal.ofReal (Real.sqrt ((1 + 4 * tau) ^ n)) *
            MeasureTheory.volume (Matrix.ellipsoid A' (Matrix.centralCutCenter A c a)) := hvol_scale
      _ ≤ ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) *
            MeasureTheory.volume (Matrix.ellipsoid A' (Matrix.centralCutCenter A c a)) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hsqrt_le) (by positivity)
  have h2 : ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) *
      MeasureTheory.volume (Matrix.ellipsoid A' (Matrix.centralCutCenter A c a)) <
      ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
        MeasureTheory.volume (Matrix.ellipsoid A c) := by
    have hne0 : ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hnetop : ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hlt := ENNReal.mul_lt_mul_right hne0 hnetop (hA'_eq ▸ hcut)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hlt
    have hexp_eq : 1 / (4 * ((n : ℝ) + 1)) + -1 / (2 * ((n : ℝ) + 1)) =
        -1 / (4 * ((n : ℝ) + 1)) := by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rwa [hexp_eq] at hlt
  exact lt_of_le_of_lt h1 h2

end MatrixInequalities

end Papers.arxiv_1610_04711
