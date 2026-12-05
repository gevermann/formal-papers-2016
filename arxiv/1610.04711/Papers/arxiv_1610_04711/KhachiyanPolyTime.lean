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

public import Papers.arxiv_1610_04711.KhachiyanOptimize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.PolyTime.ParityFactorEval
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Turing Machine Polynomial-Time Certificates for Khachiyan LP Optimization

This module certifies `Turing.MultiTapeTM.ComputableInPolyTime` for the finite-precision Khachiyan
ellipsoid feasibility decider `lpFeasible`, exact rational optimal-value solver `lpOptVal`, and
exact rational unit-box LP minimizer `lpMinimizeUnitBox`.

## Main results

* `computableInPolyTime_lpFeasible`: `lpFeasible` runs in polynomial time on
  `LPFeasibility.encSystem`.
* `computableInPolyTime_lpOptVal`: `lpOptVal` runs in polynomial time on
  `encPair encUnary LPFeasibility.encSystem`.
* `computableInPolyTime_lpMinimizeUnitBox`: `lpMinimizeUnitBox` runs in polynomial time on
  `encPair encUnary LPFeasibility.encSystem`.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped RatTable LinearSystemInput LinearSolveResult

section EncodingHelpers

/-- Encoding of `EllipsoidParams`: system, unary dimension, and four signed-binary constants. -/
private abbrev encEllipsoidParams : EllipsoidParams ↪ List Bool :=
  encPair LPFeasibility.encSystem
    (encPair encUnary (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))))

/-- Encoding of `EllipsoidState`: two booleans, scaled integer center, scaled integer matrix. -/
private abbrev encEllipsoidState : EllipsoidState ↪ List Bool :=
  encPair encBool (encPair encBool (encPair (encList encIntBin) (encList (encList encIntBin))))

/-- Encoding of `EuclidState`: six binary natural numbers. -/
private abbrev encEuclidState : EuclidState ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

private theorem length_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [length_encList, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem elem_enc_le_encList {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  have hsum := sum_length_le_length_encList (enc := enc) l
  have hmem : (enc a).length ≤ (l.map fun x => (enc x).length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  exact hmem.trans hsum

private theorem length_encLinearInequality (c : LinearInequality) :
    (encLinearInequality c).length =
      2 * (encList encIntBin c.coeffs).length + 1 + (encIntBin c.bound).length := by
  change (encPair (encList encIntBin) encIntBin (c.coeffs, c.bound)).length = _
  exact length_encPair (enc₁ := encList encIntBin) (enc₂ := encIntBin) (c.coeffs, c.bound)

private theorem length_encBool_le (b : Bool) : (encBool b).length ≤ 1 := by
  cases b <;> decide

private theorem length_encEllipsoidState_le {n capExp : ℕ} {st : EllipsoidState}
    (hc_len : st.2.2.1.length ≤ n)
    (hc_val : ∀ z ∈ st.2.2.1, z.natAbs ≤ 2 ^ capExp)
    (hA_len : st.2.2.2.length ≤ n)
    (hA_rows : ∀ r ∈ st.2.2.2, r.length ≤ n ∧ ∀ z ∈ r, z.natAbs ≤ 2 ^ capExp) :
    (encEllipsoidState st).length ≤
      7 + 2 * (n * (2 * (capExp + 2) + 1)) + n * (2 * (n * (2 * (capExp + 2) + 1)) + 1) := by
  have hc_enc : (encList encIntBin st.2.2.1).length ≤ n * (2 * (capExp + 2) + 1) := by
    have h1 := length_encList_le encIntBin st.2.2.1 (b := capExp + 2) fun z hz =>
      Cslib.length_encIntBin_le_of_natAbs_le (hc_val z hz)
    exact h1.trans (Nat.mul_le_mul_right _ hc_len)
  have hA_enc : (encList (encList encIntBin) st.2.2.2).length ≤
      n * (2 * (n * (2 * (capExp + 2) + 1)) + 1) := by
    have h1 := length_encList_le (encList encIntBin) st.2.2.2
      (b := n * (2 * (capExp + 2) + 1)) fun r hr => by
        obtain ⟨hr_len, hr_val⟩ := hA_rows r hr
        exact (length_encList_le encIntBin r (b := capExp + 2) fun z hz =>
          Cslib.length_encIntBin_le_of_natAbs_le (hr_val z hz)).trans
            (Nat.mul_le_mul_right _ hr_len)
    exact h1.trans (Nat.mul_le_mul_right _ hA_len)
  simp only [encEllipsoidState, length_encPair]
  have hb1 := length_encBool_le st.1
  have hb2 := length_encBool_le st.2.1
  omega

private theorem length_encLinearInequality_negIneq (c : LinearInequality) :
    (encLinearInequality (negIneq c)).length = (encLinearInequality c).length := by
  rw [length_encLinearInequality, length_encLinearInequality, negIneq_coeffs, negIneq_bound]
  simp only [length_encIntBin, Int.natAbs_neg, length_encList, List.map_map, Function.comp_def]

private theorem polyBounded_id {α : Type*} (enc : α ↪ List Bool) :
    PolyBounded (fun x : α => (enc x).length) (fun x : α => (enc x).length) :=
  PolyBounded.of_forall_le 1 1 fun _ => by simp

end EncodingHelpers

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encBool
  encLinearInequality

section PrimitivePolyTime

private theorem poly_binary_eq_zero {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun x => decide (f x = 0)) input encBool := by
  have heq : (fun x => decide (f x = 0)) = fun x => decide (f x ≤ 0) := by
    funext x; by_cases h : f x = 0 <;> simp [h]
  rw [heq]
  exact binary_le' hf (const 0)

private theorem poly_intDiv :
    ComputableInPolyTime (fun p : ℤ × ℕ => intDiv p.1 p.2)
      (encPair encIntBin encNat) encIntBin := by
  have heq : (fun p : ℤ × ℕ => intDiv p.1 p.2) = fun p =>
      if decide (p.1 < 0) then -((p.1.natAbs / p.2 : ℕ) : ℤ)
      else ((p.1.natAbs / p.2 : ℕ) : ℤ) := by
    funext p; rw [intDiv_eq]; simp
  rw [heq]
  have hcond : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1 < 0))
      (encPair encIntBin encNat) encBool :=
    intBin_lt' (by fun_prop) (const 0)
  have hquot : ComputableInPolyTime (fun p : ℤ × ℕ => ((p.1.natAbs / p.2 : ℕ) : ℤ))
      (encPair encIntBin encNat) encIntBin :=
    intBin_natCast.comp (binary_div' (intBin_natAbs.comp (by fun_prop)) (by fun_prop))
  exact hcond.ite (intBin_neg.comp hquot) hquot

private theorem poly_intDiv' {α : Type} {input : α ↪ List Bool} {a : α → ℤ} {d : α → ℕ}
    (ha : ComputableInPolyTime a input encIntBin) (hd : ComputableInPolyTime d input encNat) :
    ComputableInPolyTime (fun x => intDiv (a x) (d x)) input encIntBin :=
  poly_intDiv.comp (ha.prod hd)

private theorem poly_dotZ :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ => dotZ p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) encIntBin := by
  simp_rw [dotZ_eq]
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℤ × List ℤ =>
        (List.range p.1).map fun j => p.2.1.getD j 0 * p.2.2.getD j 0)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) (encList encIntBin) :=
    mapWithInput (unary_range' (by fun_prop))
      (intBin_mul'
        (listGetDWithInput (by fun_prop) (by fun_prop) 0)
        (listGetDWithInput (by fun_prop) (by fun_prop) 0))
  exact intBin_sum.comp hmap

private theorem poly_dotZ' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {u v : α → List ℤ}
    (hn : ComputableInPolyTime n input encUnary)
    (hu : ComputableInPolyTime u input (encList encIntBin))
    (hv : ComputableInPolyTime v input (encList encIntBin)) :
    ComputableInPolyTime (fun x => dotZ (n x) (u x) (v x)) input encIntBin :=
  poly_dotZ.comp (hn.prod (hu.prod hv))

private theorem poly_sysMaxCols :
    ComputableInPolyTime sysMaxCols LPFeasibility.encSystem encUnary := by
  rw [show sysMaxCols = fun C => C.foldl (fun acc c => max acc c.coeffs.length) 0 from
    funext sysMaxCols_eq]
  refine foldl' (encA := encLinearInequality) (encB := encUnary) (encL := LPFeasibility.encSystem)
    (by fun_prop) (const 0) ?_ (B := fun C => (LPFeasibility.encSystem C).length)
    (polyBounded_id LPFeasibility.encSystem) ?_
  · exact unary_max.comp (ComputableInPolyTime.prod (by fun_prop) (by fun_prop))
  · intro C i _
    have hlen_u : ∀ m : ℕ, (encUnary m).length = m := fun m => by
      rw [encUnary_apply, List.length_replicate]
    rw [hlen_u]
    have hsub : ∀ c ∈ C.take i,
        c.coeffs.length ≤ (LPFeasibility.encSystem C).length := fun c hc => by
      have hcC : c ∈ C := List.mem_of_mem_take hc
      have h1 := length_le_encList encIntBin c.coeffs
      have h2 := elem_enc_le_encList encLinearInequality hcC
      rw [length_encLinearInequality] at h2
      dsimp only [LPFeasibility.encSystem]
      omega
    have hgen : ∀ (L : List LinearInequality) (acc : ℕ),
        (∀ c ∈ L, c.coeffs.length ≤ (LPFeasibility.encSystem C).length) →
        acc ≤ (LPFeasibility.encSystem C).length →
        L.foldl (fun a c => max a c.coeffs.length) acc ≤ (LPFeasibility.encSystem C).length := by
      intro L
      induction L with
      | nil => intro acc _ hacc; exact hacc
      | cons c tl ih =>
        intro acc hsub' hacc
        exact ih _ (fun r hr => hsub' r (List.mem_cons_of_mem c hr))
          (max_le hacc (hsub' c List.mem_cons_self))
    exact hgen (C.take i) 0 hsub (Nat.zero_le _)

private theorem poly_listMaxBitSize :
    ComputableInPolyTime (fun l : List ℤ => l.foldl (fun a z => max a z.natAbs.size) 0)
      (encList encIntBin) encUnary := by
  refine foldl' (encA := encIntBin) (encB := encUnary) (encL := encList encIntBin)
    (by fun_prop) (const 0) ?_ (B := fun l => (encList encIntBin l).length)
    (polyBounded_id (encList encIntBin)) ?_
  · exact unary_max.comp
      (ComputableInPolyTime.prod (by fun_prop)
        (binary_size.comp (intBin_natAbs.comp (by fun_prop))))
  · intro l i _
    have hlen_u : ∀ m : ℕ, (encUnary m).length = m := fun m => by
      rw [encUnary_apply, List.length_replicate]
    rw [hlen_u]
    have hsub : ∀ z ∈ l.take i, z.natAbs.size ≤ (encList encIntBin l).length := fun z hz => by
      have hzl := List.mem_of_mem_take hz
      have h1 := elem_enc_le_encList encIntBin hzl
      have h2 := length_encIntBin z
      omega
    have hgen : ∀ (L : List ℤ) (acc : ℕ),
        (∀ z ∈ L, z.natAbs.size ≤ (encList encIntBin l).length) →
        acc ≤ (encList encIntBin l).length →
        L.foldl (fun a z => max a z.natAbs.size) acc ≤ (encList encIntBin l).length := by
      intro L
      induction L with
      | nil => intro acc _ hacc; exact hacc
      | cons z tl ih =>
        intro acc hsub' hacc
        exact ih _ (fun w hw => hsub' w (List.mem_cons_of_mem z hw))
          (max_le hacc (hsub' z List.mem_cons_self))
    exact hgen (l.take i) 0 hsub (Nat.zero_le _)

private theorem poly_sysMaxBitSize :
    ComputableInPolyTime sysMaxBitSize LPFeasibility.encSystem encUnary := by
  rw [show sysMaxBitSize = fun C => max 1 (C.foldl (fun acc c =>
      max acc (max c.bound.natAbs.size
        (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) 0) from funext sysMaxBitSize_eq]
  have hfold : ComputableInPolyTime
      (fun C : List LinearInequality => C.foldl (fun acc c =>
        max acc (max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) 0)
      LPFeasibility.encSystem encUnary := by
    refine foldl' (encA := encLinearInequality) (encB := encUnary) (encL := LPFeasibility.encSystem)
      (by fun_prop) (const 0) ?_ (B := fun C => (LPFeasibility.encSystem C).length)
      (polyBounded_id LPFeasibility.encSystem) ?_
    · have hrow : ComputableInPolyTime
          (fun p : ℕ × LinearInequality =>
            max p.2.bound.natAbs.size (p.2.coeffs.foldl (fun a z => max a z.natAbs.size) 0))
          (encPair encUnary encLinearInequality) encUnary :=
        unary_max.comp
          (ComputableInPolyTime.prod
            (binary_size.comp (intBin_natAbs.comp (by fun_prop)))
            (poly_listMaxBitSize.comp (by fun_prop)))
      exact unary_max.comp (ComputableInPolyTime.prod (by fun_prop) hrow)
    · intro C i _
      have hlen_u : ∀ m : ℕ, (encUnary m).length = m := fun m => by
        rw [encUnary_apply, List.length_replicate]
      rw [hlen_u]
      have hinner : ∀ (l : List ℤ) (acc B : ℕ),
          (∀ z ∈ l, z.natAbs.size ≤ B) → acc ≤ B →
          l.foldl (fun a z => max a z.natAbs.size) acc ≤ B := by
        intro l
        induction l with
        | nil => intro acc B _ hacc; exact hacc
        | cons z tl ih =>
          intro acc B hsub hacc
          exact ih _ B (fun w hw => hsub w (List.mem_cons_of_mem z hw))
            (max_le hacc (hsub z List.mem_cons_self))
      have hsub : ∀ c ∈ C.take i,
          max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0) ≤
            (LPFeasibility.encSystem C).length := fun c hc => by
        have hcC := List.mem_of_mem_take hc
        have h1 := elem_enc_le_encList encLinearInequality hcC
        rw [length_encLinearInequality] at h1
        dsimp only [LPFeasibility.encSystem]
        refine max_le ?_ (hinner c.coeffs 0 _ (fun z hz => ?_) (Nat.zero_le _))
        · have hb := length_encIntBin c.bound; omega
        · have hz1 := elem_enc_le_encList encIntBin hz
          have hz2 := length_encIntBin z
          omega
      have hgen : ∀ (L : List LinearInequality) (acc : ℕ),
          (∀ c ∈ L, max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0) ≤
            (LPFeasibility.encSystem C).length) →
          acc ≤ (LPFeasibility.encSystem C).length →
          L.foldl (fun acc c => max acc (max c.bound.natAbs.size
            (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) acc ≤
              (LPFeasibility.encSystem C).length := by
        intro L
        induction L with
        | nil => intro acc _ hacc; exact hacc
        | cons c tl ih =>
          intro acc hsub' hacc
          exact ih _ (fun r hr => hsub' r (List.mem_cons_of_mem c hr))
            (max_le hacc (hsub' c List.mem_cons_self))
      exact hgen (C.take i) 0 hsub (Nat.zero_le _)
  exact unary_max.comp (ComputableInPolyTime.prod (const 1) hfold)

private abbrev encTripleU := encPair encUnary (encPair encUnary encUnary)

private theorem poly_triple1 :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encTripleU encUnary := fst _ _

private theorem poly_triple2 :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encTripleU encUnary :=
  (fst _ _).comp (snd _ _)

private theorem poly_triple3 :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encTripleU encUnary :=
  (snd _ _).comp (snd _ _)

private theorem poly_khachE0 :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => khachE0 p.1 p.2.1 p.2.2) encTripleU encUnary := by
  simp_rw [khachE0_eq]
  have hd0 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => 2 * p.1 + p.2.1 + 1) encTripleU encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) poly_triple1) poly_triple2) (const 1)
  exact unary_add'
    (unary_mul' (unary_mul' (const 4) hd0) (unary_add' (unary_add' hd0 poly_triple3) (const 1)))
    (const 4)

private theorem poly_khachE1 :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => khachE1 p.1 p.2.1 p.2.2) encTripleU encUnary := by
  simp_rw [khachE1_eq]
  have hd0 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => 2 * p.1 + p.2.1 + 1) encTripleU encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) poly_triple1) poly_triple2) (const 1)
  exact unary_add' (unary_add' poly_khachE0 hd0) (const 4)

private theorem poly_khachE2 :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => khachE2 p.1 p.2.1 p.2.2) encTripleU encUnary := by
  simp_rw [khachE2_eq]
  have hd0 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => 2 * p.1 + p.2.1 + 1) encTripleU encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) poly_triple1) poly_triple2) (const 1)
  exact unary_add' (unary_add' (unary_add' poly_khachE1 hd0) poly_triple3) (const 4)

private theorem poly_khachNumIters :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => khachNumIters p.1 p.2.1 p.2.2)
      encTripleU encUnary := by
  simp_rw [khachNumIters_eq]
  exact unary_add'
    (unary_mul' (unary_mul' (unary_mul' (const 4) poly_triple1) (unary_add' poly_triple1 (const 1)))
      (unary_add' (unary_add' poly_khachE1 poly_khachE2) (const 1)))
    (const 1)

private theorem poly_khachHalfPrec :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => khachHalfPrec p.1 p.2.1 p.2.2)
      encTripleU encUnary := by
  simp_rw [khachHalfPrec_eq]
  exact unary_add'
    (unary_add'
      (unary_add'
        (unary_add' (unary_add' poly_khachNumIters (unary_mul' (const 2) poly_khachE1))
          (unary_mul' (const 3) poly_khachE2))
        (unary_mul' (const 4) poly_triple1))
      poly_triple3)
    (const 20)

private theorem poly_khachCapExp :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => khachCapExp p.1 p.2.1 p.2.2)
      encTripleU encUnary := by
  simp_rw [khachCapExp_eq]
  exact unary_add'
    (unary_add' (unary_add' poly_khachNumIters (unary_mul' (const 2) poly_khachE1))
      (unary_mul' (const 2) poly_khachHalfPrec))
    (const 6)

private theorem poly_khachOptDenExp :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => khachOptDenExp p.1 p.2.1 p.2.2)
      encTripleU encUnary := by
  simp_rw [khachOptDenExp_eq]
  exact poly_khachE0.comp
    (ComputableInPolyTime.prod (unary_add' poly_triple1 poly_triple2)
      (ComputableInPolyTime.prod
        (unary_add' (unary_add' (unary_mul' (const 2) poly_triple2)
          (unary_mul' (const 2) poly_triple1)) (const 1))
        poly_triple3))

private theorem poly_initShape :
    ComputableInPolyTime (fun p : ℕ × ℤ => initShape p.1 p.2)
      (encPair encUnary encIntBin) (encList (encList encIntBin)) := by
  simp_rw [initShape_eq]
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  exact (unary_beq' (by fun_prop) (by fun_prop)).ite (by fun_prop) (const 0)

private theorem poly_isRowViolated :
    ComputableInPolyTime
      (fun p : (ℕ × ℤ × ℤ × List ℤ) × LinearInequality =>
        isRowViolated p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encIntBin (encPair encIntBin (encList encIntBin))))
        encLinearInequality) encBool := by
  simp_rw [isRowViolated_eq]
  exact intBin_lt'
    (intBin_add' (intBin_mul' (by fun_prop) (by fun_prop)) (by fun_prop))
    (poly_dotZ' (by fun_prop) (by fun_prop) (by fun_prop))

private theorem poly_vecWithinCap :
    ComputableInPolyTime (fun p : ℤ × List ℤ => vecWithinCap p.1 p.2)
      (encPair encIntBin (encList encIntBin)) encBool := by
  simp_rw [vecWithinCap_eq]
  refine allWithInput (by fun_prop) ?_
  exact bool_and'
    (intBin_le' (intBin_neg.comp (by fun_prop)) (by fun_prop))
    (intBin_le' (by fun_prop) (by fun_prop))

private theorem poly_matWithinCap :
    ComputableInPolyTime (fun p : ℤ × List (List ℤ) => matWithinCap p.1 p.2)
      (encPair encIntBin (encList (encList encIntBin))) encBool := by
  simp_rw [matWithinCap_eq]
  refine allWithInput (by fun_prop) ?_
  exact poly_vecWithinCap.comp (ComputableInPolyTime.prod (by fun_prop) (by fun_prop))

private def finishEllipsoidCut (cap : ℤ) (cNew : List ℤ) (ANew : List (List ℤ)) : EllipsoidState :=
  if vecWithinCap cap cNew && matWithinCap cap ANew then
    (false, false, cNew, ANew)
  else
    (false, true, [], [])

private theorem poly_finishEllipsoidCut :
    ComputableInPolyTime
      (fun p : ℤ × List ℤ × List (List ℤ) => finishEllipsoidCut p.1 p.2.1 p.2.2)
      (encPair encIntBin (encPair (encList encIntBin) (encList (encList encIntBin))))
      encEllipsoidState := by
  unfold finishEllipsoidCut
  have hcap := fst encIntBin (encPair (encList encIntBin) (encList (encList encIntBin)))
  have hc := (fst (encList encIntBin) (encList (encList encIntBin))).comp (snd encIntBin _)
  have hA := (snd (encList encIntBin) (encList (encList encIntBin))).comp (snd encIntBin _)
  exact (bool_and' (poly_vecWithinCap.comp (hcap.prod hc))
      (poly_matWithinCap.comp (hcap.prod hA))).ite
    (ComputableInPolyTime.prod (const false) (ComputableInPolyTime.prod (const false) (hc.prod hA)))
    (const (false, true, [], []))

private def cutW (n : ℕ) (AHat : List (List ℤ)) (coeffs : List ℤ) : List ℤ :=
  (List.range n).map fun i => dotZ n (AHat.getD i []) coeffs

private theorem poly_cutW :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) × List ℤ => cutW p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin)))
      (encList encIntBin) := by
  unfold cutW
  let encP := encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin))
  have hn : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ => p.1) encP encUnary :=
    fst _ _
  have hA : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ => p.2.1)
      encP (encList (encList encIntBin)) := (fst _ _).comp (snd _ _)
  have hc : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ => p.2.2)
      encP (encList encIntBin) := (snd _ _).comp (snd _ _)
  exact mapWithInput (unary_range' hn)
    (poly_dotZ' (hn.comp (fst _ _)) (listGetDWithInput (hA.comp (fst _ _)) (snd _ _) [])
      (hc.comp (fst _ _)))

private def cutCNew (n : ℕ) (twoPowH : ℤ) (cHat w : List ℤ) (s : ℕ) : List ℤ :=
  (List.range n).map fun i => cHat.getD i 0 - intDiv (w.getD i 0 * twoPowH) ((n + 1) * s)

private theorem poly_cutCNew :
    ComputableInPolyTime
      (fun p : ℕ × ℤ × List ℤ × List ℤ × ℕ => cutCNew p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encIntBin (encPair (encList encIntBin)
        (encPair (encList encIntBin) encNat))))
      (encList encIntBin) := by
  unfold cutCNew
  let encP := encPair encUnary (encPair encIntBin (encPair (encList encIntBin)
    (encPair (encList encIntBin) encNat)))
  have hn : ComputableInPolyTime (fun p : ℕ × ℤ × List ℤ × List ℤ × ℕ => p.1) encP encUnary :=
    fst _ _
  have h2h : ComputableInPolyTime (fun p : ℕ × ℤ × List ℤ × List ℤ × ℕ => p.2.1) encP encIntBin :=
    (fst _ _).comp (snd _ _)
  have hc : ComputableInPolyTime (fun p : ℕ × ℤ × List ℤ × List ℤ × ℕ => p.2.2.1)
      encP (encList encIntBin) := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hw : ComputableInPolyTime (fun p : ℕ × ℤ × List ℤ × List ℤ × ℕ => p.2.2.2.1)
      encP (encList encIntBin) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hs : ComputableInPolyTime (fun p : ℕ × ℤ × List ℤ × List ℤ × ℕ => p.2.2.2.2) encP encNat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  refine mapWithInput (unary_range' hn) ?_
  refine intBin_sub' (listGetDWithInput (hc.comp (fst _ _)) (snd _ _) 0) ?_
  exact poly_intDiv'
    (intBin_mul' (listGetDWithInput (hw.comp (fst _ _)) (snd _ _) 0) (h2h.comp (fst _ _)))
    (binary_mul' (binary_add' ((unary_to_binary.comp hn).comp (fst _ _)) (const 1))
      (hs.comp (fst _ _)))

private def cutANew (n : ℕ) (AHat : List (List ℤ)) (w : List ℤ) (q : ℤ) : List (List ℤ) :=
  let kTau : ℕ := 16 * n * (n + 1)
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

private theorem poly_cutANew :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) × List ℤ × ℤ => cutANew p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair (encList (encList encIntBin)) (encPair (encList encIntBin)
        encIntBin)))
      (encList (encList encIntBin)) := by
  unfold cutANew
  let encP := encPair encUnary (encPair (encList (encList encIntBin))
    (encPair (encList encIntBin) encIntBin))
  have hn : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ × ℤ => p.1) encP encUnary :=
    fst _ _
  have hA : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ × ℤ => p.2.1)
      encP (encList (encList encIntBin)) := (fst _ _).comp (snd _ _)
  have hw : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ × ℤ => p.2.2.1)
      encP (encList encIntBin) := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hq : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ × ℤ => p.2.2.2)
      encP encIntBin := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hkTau_u := unary_mul' (unary_mul' (const 16) hn) (unary_add' hn (const 1))
  have hkTau_b := unary_to_binary.comp hkTau_u
  have h1 : ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) × List ℤ × ℤ =>
        let kTau := 16 * p.1 * (p.1 + 1)
        let a00 := (p.2.1.getD 0 []).getD 0 0
        [[intDiv (((kTau + 3 : ℕ) : ℤ) * a00) (4 * kTau)]])
      encP (encList (encList encIntBin)) :=
    cons' (cons' (poly_intDiv'
      (intBin_mul' (intBin_natCast_unary.comp (unary_add' hkTau_u (const 3)))
        (listGetDWithInput (listGetDWithInput hA (const 0) []) (const 0) 0))
      (binary_mul' (const 4) hkTau_b)) (const [])) (const [])
  have h2 : ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) × List ℤ × ℤ =>
        let kTau := 16 * p.1 * (p.1 + 1)
        let numScale : ℤ := ((kTau + 3 : ℕ) : ℤ) * ((p.1 * p.1 : ℕ) : ℤ)
        let denNat : ℕ := kTau * (p.1 * p.1 - 1) * (p.1 + 1) * p.2.2.2.toNat
        (List.range p.1).map fun i =>
          let wi := p.2.2.1.getD i 0
          let rowA := p.2.1.getD i []
          (List.range p.1).map fun j =>
            let wj := p.2.2.1.getD j 0
            let aij := rowA.getD j 0
            intDiv (numScale * (((p.1 + 1 : ℕ) : ℤ) * p.2.2.2 * aij - 2 * wi * wj)) denNat)
      encP (encList (encList encIntBin)) := by
    have hnumScale := intBin_mul' (intBin_natCast_unary.comp (unary_add' hkTau_u (const 3)))
      (intBin_natCast_unary.comp (unary_mul' hn hn))
    have hdenNat := binary_mul'
      (unary_to_binary.comp
        (unary_mul' (unary_mul' hkTau_u (unary_sub' (unary_mul' hn hn) (const 1)))
          (unary_add' hn (const 1))))
      (intBin_toNat.comp hq)
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (hn.comp (fst _ _))) ?_
    have hP : ComputableInPolyTime
        (fun y : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ => y.1.1)
        (encPair (encPair encP encUnary) encUnary) encP := (fst _ _).comp (fst _ _)
    have hi : ComputableInPolyTime
        (fun y : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ => y.1.2)
        (encPair (encPair encP encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime
        (fun y : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ => y.2)
        (encPair (encPair encP encUnary) encUnary) encUnary := snd _ _
    have hwi := listGetDWithInput (hw.comp hP) hi 0
    have hwj := listGetDWithInput (hw.comp hP) hj 0
    have haij := listGetDWithInput (listGetDWithInput (hA.comp hP) hi []) hj 0
    exact poly_intDiv'
      (intBin_mul' (hnumScale.comp hP)
        (intBin_sub'
          (intBin_mul'
            (intBin_mul' (intBin_natCast_unary.comp (unary_add' (hn.comp hP) (const 1)))
              (hq.comp hP))
            haij)
          (intBin_mul' (intBin_mul' (const 2) hwi) hwj)))
      (hdenNat.comp hP)
  exact (unary_eq' hn (const 1)).ite h1 h2

private def cutSome (n : ℕ) (twoPowH cap : ℤ) (cHat : List ℤ) (AHat : List (List ℤ))
    (coeffs : List ℤ) : EllipsoidState :=
  let w := cutW n AHat coeffs
  let q := dotZ n coeffs w
  if decide (q ≤ 0) then (false, true, [], [])
  else
    let s := Nat.sqrt q.toNat
    if decide (s = 0) then (false, true, [], [])
    else finishEllipsoidCut cap (cutCNew n twoPowH cHat w s) (cutANew n AHat w q)

private theorem poly_cutSome :
    ComputableInPolyTime
      (fun p : ℕ × ℤ × ℤ × List ℤ × List (List ℤ) × List ℤ =>
        cutSome p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encUnary (encPair encIntBin (encPair encIntBin
        (encPair (encList encIntBin) (encPair (encList (encList encIntBin)) (encList encIntBin))))))
      encEllipsoidState := by
  unfold cutSome
  let encP := encPair encUnary (encPair encIntBin (encPair encIntBin
    (encPair (encList encIntBin) (encPair (encList (encList encIntBin)) (encList encIntBin)))))
  have hn : ComputableInPolyTime (fun p : ℕ × ℤ × ℤ × List ℤ × List (List ℤ) × List ℤ => p.1)
      encP encUnary := fst _ _
  have h2h : ComputableInPolyTime (fun p : ℕ × ℤ × ℤ × List ℤ × List (List ℤ) × List ℤ => p.2.1)
      encP encIntBin := (fst _ _).comp (snd _ _)
  have hcap : ComputableInPolyTime (fun p : ℕ × ℤ × ℤ × List ℤ × List (List ℤ) × List ℤ => p.2.2.1)
      encP encIntBin := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hcHat : ComputableInPolyTime
      (fun p : ℕ × ℤ × ℤ × List ℤ × List (List ℤ) × List ℤ => p.2.2.2.1)
      encP (encList encIntBin) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hAHat : ComputableInPolyTime
      (fun p : ℕ × ℤ × ℤ × List ℤ × List (List ℤ) × List ℤ => p.2.2.2.2.1)
      encP (encList (encList encIntBin)) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hcoeffs : ComputableInPolyTime
      (fun p : ℕ × ℤ × ℤ × List ℤ × List (List ℤ) × List ℤ => p.2.2.2.2.2)
      encP (encList encIntBin) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hw := poly_cutW.comp (hn.prod (hAHat.prod hcoeffs))
  have hq := poly_dotZ' hn hcoeffs hw
  have hs := binary_sqrt' (intBin_toNat.comp hq)
  have hcNew := poly_cutCNew.comp (hn.prod (h2h.prod (hcHat.prod (hw.prod hs))))
  have hANew := poly_cutANew.comp (hn.prod (hAHat.prod (hw.prod hq)))
  have hfin := poly_finishEllipsoidCut.comp (hcap.prod (hcNew.prod hANew))
  exact (intBin_le' hq (const 0)).ite (const (false, true, [], []))
    ((poly_binary_eq_zero hs).ite (const (false, true, [], [])) hfin)

private theorem of_fun_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun x => congrArg encB (h x).symm

private theorem iterate_congr {α : Type*} {f g : α → α} {m n : ℕ} {x y : α}
    (hf : f = g) (hk : m = n) (hx : x = y) : f^[m] x = g^[n] y := by
  subst hf hk hx; rfl

private theorem poly_ellipsoidStep :
    ComputableInPolyTime (fun p : EllipsoidParams × EllipsoidState => ellipsoidStep p.1 p.2)
      (encPair encEllipsoidParams encEllipsoidState) encEllipsoidState := by
  let encPS := encPair encEllipsoidParams encEllipsoidState
  let encX := encPair encPS encLinearInequality
  let X := (EllipsoidParams × EllipsoidState) × LinearInequality
  have hC_ps : ComputableInPolyTime (fun p : EllipsoidParams × EllipsoidState => p.1.1)
      encPS LPFeasibility.encSystem := of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have hnX : ComputableInPolyTime (fun x : X => x.1.1.2.1) encX encUnary :=
    of_fun_eq ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
  have hcX : ComputableInPolyTime (fun x : X => x.1.2.2.2.1) encX (encList encIntBin) :=
    of_fun_eq ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
      fun _ => rfl
  have hpred : ComputableInPolyTime
      (fun x : X => isRowViolated x.1.1.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2.1 x.1.2.2.2.1 x.2)
      encX encBool := by
    have h2p : ComputableInPolyTime (fun x : X => x.1.1.2.2.2.1) encX encIntBin :=
      of_fun_eq ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
        ((fst _ _).comp (fst _ _)))))) fun _ => rfl
    have h2pe : ComputableInPolyTime (fun x : X => x.1.1.2.2.2.2.1) encX encIntBin :=
      of_fun_eq ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
        ((snd _ _).comp ((fst _ _).comp (fst _ _))))))) fun _ => rfl
    exact of_fun_eq (poly_isRowViolated.comp
      ((hnX.prod (h2p.prod (h2pe.prod hcX))).prod (snd _ _)))
      fun _ => by simp only [Function.comp_apply]
  have hfind := findWithInput
    (test := fun (q : EllipsoidParams × EllipsoidState) (row : LinearInequality) =>
      isRowViolated q.1.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.2.2.2.1 row) hC_ps hpred
  have hsome : ComputableInPolyTime
      (fun x : X =>
        cutSome x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.2.2 x.1.2.2.2.1 x.1.2.2.2.2 x.2.coeffs)
      encX encEllipsoidState := by
    have h2h : ComputableInPolyTime (fun x : X => x.1.1.2.2.1) encX encIntBin :=
      of_fun_eq ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
        fun _ => rfl
    have hcap : ComputableInPolyTime (fun x : X => x.1.1.2.2.2.2.2) encX encIntBin :=
      of_fun_eq ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
        ((snd _ _).comp ((fst _ _).comp (fst _ _))))))) fun _ => rfl
    have hA : ComputableInPolyTime (fun x : X => x.1.2.2.2.2) encX (encList (encList encIntBin)) :=
      of_fun_eq ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
        fun _ => rfl
    have hco : ComputableInPolyTime (fun x : X => x.2.coeffs) encX (encList encIntBin) :=
      of_fun_eq ((by fun_prop : ComputableInPolyTime LinearInequality.coeffs encLinearInequality
        (encList encIntBin)).comp (snd _ _)) fun _ => rfl
    exact of_fun_eq (poly_cutSome.comp (hnX.prod (h2h.prod (hcap.prod (hcX.prod (hA.prod hco))))))
      fun _ => by simp only [Function.comp_apply]
  have helse : ComputableInPolyTime
      (fun p : EllipsoidParams × EllipsoidState =>
        (p.1.1.find? (isRowViolated p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.2.2.2.1)).elim
          (true, false, [], [])
          (fun row => cutSome p.1.2.1 p.1.2.2.1 p.1.2.2.2.2.2 p.2.2.2.1 p.2.2.2.2 row.coeffs))
      encPS encEllipsoidState :=
    optionElimWithInput hfind (const (true, false, [], [])) hsome
  have hfound : ComputableInPolyTime (fun p : EllipsoidParams × EllipsoidState => p.2.1)
      encPS encBool := of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hfailed : ComputableInPolyTime (fun p : EllipsoidParams × EllipsoidState => p.2.2.1)
      encPS encBool := of_fun_eq ((fst _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hcomb := (bool_or' hfound hfailed).ite (snd _ _) helse
  exact of_fun_eq hcomb fun p => by
    rw [ellipsoidStep_eq]
    dsimp only
    by_cases h1 : (p.2.1 || p.2.2.1) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases p.1.1.find? (isRowViolated p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.2.2.2.1) with
      | none => rfl
      | some row =>
        rw [Option.elim, cutSome, cutW]
        dsimp only
        set w := (List.range p.1.2.1).map fun i => dotZ p.1.2.1 (p.2.2.2.2.getD i []) row.coeffs
        set q := dotZ p.1.2.1 row.coeffs w
        by_cases hq : decide (q ≤ 0) = true
        · simp only [hq, ↓reduceIte]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          set s := Nat.sqrt q.toNat
          by_cases hs : decide (s = 0) = true
          · simp only [hs, ↓reduceIte]
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            rw [finishEllipsoidCut, cutCNew, cutANew]

end PrimitivePolyTime

section LPFeasiblePolyTime

/-- Unconditional entry-magnitude & dimension invariant preserved by `ellipsoidStep`. -/
private theorem ellipsoidStep_cap_inv {C : List LinearInequality} {n capExp : ℕ}
    {twoPowH twoPowP twoPowPEps : ℤ} (hn : 1 ≤ n)
    {st : EllipsoidState}
    (hc_len : st.2.2.1.length ≤ n)
    (hc_val : ∀ z ∈ st.2.2.1, z.natAbs ≤ 2 ^ capExp)
    (hA_len : st.2.2.2.length ≤ n)
    (hA_rows : ∀ r ∈ st.2.2.2, r.length ≤ n ∧ ∀ z ∈ r, z.natAbs ≤ 2 ^ capExp) :
    let st' := ellipsoidStep (C, n, twoPowH, twoPowP, twoPowPEps, (2 : ℤ) ^ capExp) st
    st'.2.2.1.length ≤ n ∧
    (∀ z ∈ st'.2.2.1, z.natAbs ≤ 2 ^ capExp) ∧
    st'.2.2.2.length ≤ n ∧
    (∀ r ∈ st'.2.2.2, r.length ≤ n ∧ ∀ z ∈ r, z.natAbs ≤ 2 ^ capExp) := by
  dsimp only
  rw [ellipsoidStep_eq]
  dsimp only
  by_cases h1 : (st.1 || st.2.1) = true
  · simp only [h1, ↓reduceIte]
    exact ⟨hc_len, hc_val, hA_len, hA_rows⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases hfind : C.find? (isRowViolated n twoPowP twoPowPEps st.2.2.1) with
    | none => simp
    | some row =>
      dsimp only
      by_cases hq : decide (dotZ n row.coeffs
          ((List.range n).map fun i => dotZ n (st.2.2.2.getD i []) row.coeffs) ≤ 0) = true
      · simp only [hq, ↓reduceIte, List.length_nil, Nat.zero_le, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, and_self]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : decide (Nat.sqrt (dotZ n row.coeffs
            ((List.range n).map fun i => dotZ n (st.2.2.2.getD i []) row.coeffs)).toNat = 0) = true
        · simp only [hs, ↓reduceIte, List.length_nil, Nat.zero_le, List.not_mem_nil,
            IsEmpty.forall_iff, implies_true, and_self]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          set w := (List.range n).map fun i => dotZ n (st.2.2.2.getD i []) row.coeffs
          set q := dotZ n row.coeffs w
          set s := Nat.sqrt q.toNat
          set kTau := 16 * n * (n + 1)
          set cNew : List ℤ := (List.range n).map fun i =>
            st.2.2.1.getD i 0 - intDiv (w.getD i 0 * twoPowH) ((n + 1) * s)
          set ANew : List (List ℤ) :=
            if decide (n = 1) then
              [[intDiv (((kTau + 3 : ℕ) : ℤ) * (st.2.2.2.getD 0 []).getD 0 0) (4 * kTau)]]
            else
              let numScale : ℤ := ((kTau + 3 : ℕ) : ℤ) * ((n * n : ℕ) : ℤ)
              let denNat : ℕ := kTau * (n * n - 1) * (n + 1) * q.toNat
              (List.range n).map fun i =>
                let wi := w.getD i 0
                let rowA := st.2.2.2.getD i []
                (List.range n).map fun j =>
                  let wj := w.getD j 0
                  let aij := rowA.getD j 0
                  intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat
          by_cases hguard : (vecWithinCap ((2 : ℤ) ^ capExp) cNew &&
              matWithinCap ((2 : ℤ) ^ capExp) ANew) = true
          · simp only [hguard, ↓reduceIte]
            rw [Bool.and_eq_true, vecWithinCap_eq_true_iff, matWithinCap_eq_true_iff] at hguard
            obtain ⟨hvc, hmc⟩ := hguard
            have hpow : (((2 ^ capExp : ℕ) : ℤ)) = (2 : ℤ) ^ capExp := by push_cast; rfl
            refine ⟨by simp [cNew], fun z hz => ?_, ?_, fun r hr => ?_⟩
            · obtain ⟨hl, hu⟩ := hvc z hz; omega
            · by_cases hn1 : n = 1
              · simp [ANew, hn1]
              · simp [ANew, hn1]
            · refine ⟨?_, fun z hz => ?_⟩
              · by_cases hn1 : n = 1
                · simp only [ANew, hn1, decide_true, ↓reduceIte, List.mem_singleton] at hr
                  rw [hr]; simp; omega
                · simp only [ANew, hn1, decide_false, Bool.false_eq_true, ↓reduceIte,
                    List.mem_map, List.mem_range] at hr
                  obtain ⟨_, _, rfl⟩ := hr; simp
              · obtain ⟨hl, hu⟩ := hmc r hr z hz; omega
          · simp only [hguard, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_le,
              List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self]

/-- Helper: unconditional encoding-length bound on every reachable iterate of `ellipsoidStep`. -/
private theorem ellipsoidIter_enc_bound (C : List LinearInequality) (i : ℕ) :
    let n := sysMaxCols C
    let m := C.length
    let b := sysMaxBitSize C
    let e1 := khachE1 n m b
    let h := khachHalfPrec n m b
    let p := 2 * h
    let capExp := khachCapExp n m b
    let par : EllipsoidParams :=
      (C, n, (2 : ℤ) ^ h, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - e1), (2 : ℤ) ^ capExp)
    let init : EllipsoidState :=
      (false, false, List.replicate n 0, initShape n ((2 : ℤ) ^ (2 * e1 + p)))
    (encEllipsoidState ((ellipsoidStep par)^[i] init)).length ≤
      7 + 2 * (n * (2 * (capExp + 2) + 1)) + n * (2 * (n * (2 * (capExp + 2) + 1)) + 1) + 20 := by
  intro n m b e1 h p capExp par init
  by_cases hn0 : n = 0
  · have hsmall : ∀ k : ℕ,
        let st := (ellipsoidStep (C, 0, (2 : ℤ) ^ h, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - e1),
          (2 : ℤ) ^ capExp))^[k] (false, false, [], [])
        st.2.2.1 = [] ∧ st.2.2.2 = [] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        set st := (ellipsoidStep (C, 0, (2 : ℤ) ^ h, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - e1),
          (2 : ℤ) ^ capExp))^[k] (false, false, [], [])
        obtain ⟨hc0, hA0⟩ := ih
        rw [ellipsoidStep_eq]
        dsimp only
        by_cases h1 : (st.1 || st.2.1) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨hc0, hA0⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          cases C.find? _ with
          | none => simp
          | some row =>
            dsimp only
            have hq0 : decide (dotZ 0 row.coeffs
                ((List.range 0).map fun idx => dotZ 0 (st.2.2.2.getD idx []) row.coeffs) ≤ 0) =
                true := by
              rw [dotZ_eq]; simp
            simp only [hq0, ↓reduceIte, and_self]
    have hst := hsmall i
    have hst_eq : ((ellipsoidStep par)^[i] init).2.2 = ([], []) := by
      dsimp only [par, init]
      simp only [hn0, List.replicate_zero, initShape_eq, List.range_zero, List.map_nil]
      exact Prod.ext hst.1 hst.2
    simp only [encEllipsoidState, length_encPair, hst_eq]
    have hb1 := length_encBool_le ((ellipsoidStep par)^[i] init).1
    have hb2 := length_encBool_le ((ellipsoidStep par)^[i] init).2.1
    have hnil1 : (encList encIntBin []).length = 0 := by simp
    have hnil2 : (encList (encList encIntBin) []).length = 0 := by simp
    rw [hnil1, hnil2]
    omega
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hexp : 2 * e1 + p ≤ capExp := by
      dsimp only [capExp, p]; rw [khachCapExp_eq]; omega
    have hinv : ∀ k : ℕ,
        let st := (ellipsoidStep par)^[k] init
        st.2.2.1.length ≤ n ∧
        (∀ z ∈ st.2.2.1, z.natAbs ≤ 2 ^ capExp) ∧
        st.2.2.2.length ≤ n ∧
        (∀ r ∈ st.2.2.2, r.length ≤ n ∧ ∀ z ∈ r, z.natAbs ≤ 2 ^ capExp) := by
      intro k
      induction k with
      | zero =>
        dsimp only [Function.iterate_zero, id_eq, init]
        refine ⟨by simp, fun z hz => ?_, by rw [initShape_length], fun r hr => ?_⟩
        · rw [List.mem_replicate] at hz; rw [hz.2]; simp
        · rw [initShape_eq] at hr
          simp only [List.mem_map, List.mem_range] at hr
          obtain ⟨idx, _, rfl⟩ := hr
          refine ⟨by simp, fun z hz => ?_⟩
          simp only [List.mem_map, List.mem_range] at hz
          obtain ⟨jdx, _, rfl⟩ := hz
          split_ifs
          · have hna : ((2 : ℤ) ^ (2 * e1 + p)).natAbs = 2 ^ (2 * e1 + p) := by simp
            rw [hna]
            exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp
          · simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h1, h2, h3, h4⟩ := ih
        exact ellipsoidStep_cap_inv hn_pos h1 h2 h3 h4
    obtain ⟨h1, h2, h3, h4⟩ := hinv i
    exact (length_encEllipsoidState_le h1 h2 h3 h4).trans (by omega)

private def lpFeasiblePar (C : List LinearInequality) : EllipsoidParams :=
  let n := sysMaxCols C
  let m := C.length
  let b := sysMaxBitSize C
  let e1 := khachE1 n m b
  let h := khachHalfPrec n m b
  let p := 2 * h
  (C, n, (2 : ℤ) ^ h, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - e1), (2 : ℤ) ^ khachCapExp n m b)

private def lpFeasibleInit (C : List LinearInequality) : EllipsoidState :=
  let n := sysMaxCols C
  let m := C.length
  let b := sysMaxBitSize C
  let e1 := khachE1 n m b
  let h := khachHalfPrec n m b
  let p := 2 * h
  (false, false, List.replicate n 0, initShape n ((2 : ℤ) ^ (2 * e1 + p)))

private def lpFeasibleIters (C : List LinearInequality) : ℕ :=
  khachNumIters (sysMaxCols C) C.length (sysMaxBitSize C) + 1

/-- **`lpFeasible` is computable in polynomial time** on multi-tape Turing machines. -/
theorem computableInPolyTime_lpFeasible :
    ComputableInPolyTime lpFeasible LPFeasibility.encSystem encBool := by
  have hn_u : ComputableInPolyTime sysMaxCols LPFeasibility.encSystem encUnary := poly_sysMaxCols
  have hm_u : ComputableInPolyTime (fun C : List LinearInequality => C.length)
      LPFeasibility.encSystem encUnary := ComputableInPolyTime.length_list encLinearInequality
  have hb_u : ComputableInPolyTime sysMaxBitSize LPFeasibility.encSystem encUnary :=
    poly_sysMaxBitSize
  have htriple : ComputableInPolyTime
      (fun C : List LinearInequality => (sysMaxCols C, C.length, sysMaxBitSize C))
      LPFeasibility.encSystem (encPair encUnary (encPair encUnary encUnary)) :=
    hn_u.prod (hm_u.prod hb_u)
  have he1_u : ComputableInPolyTime
      (fun C => khachE1 (sysMaxCols C) C.length (sysMaxBitSize C))
      LPFeasibility.encSystem encUnary :=
    of_fun_eq (poly_khachE1.comp htriple) fun _ => by simp only [Function.comp_apply]
  have hN_u : ComputableInPolyTime
      (fun C => khachNumIters (sysMaxCols C) C.length (sysMaxBitSize C))
      LPFeasibility.encSystem encUnary :=
    of_fun_eq (poly_khachNumIters.comp htriple) fun _ => by simp only [Function.comp_apply]
  have hH_u : ComputableInPolyTime
      (fun C => khachHalfPrec (sysMaxCols C) C.length (sysMaxBitSize C))
      LPFeasibility.encSystem encUnary :=
    of_fun_eq (poly_khachHalfPrec.comp htriple) fun _ => by simp only [Function.comp_apply]
  have hCap_u : ComputableInPolyTime
      (fun C => khachCapExp (sysMaxCols C) C.length (sysMaxBitSize C))
      LPFeasibility.encSystem encUnary :=
    of_fun_eq (poly_khachCapExp.comp htriple) fun _ => by simp only [Function.comp_apply]
  have hzero_branch : ComputableInPolyTime
      (fun C : List LinearInequality => C.all fun c => decide (0 ≤ c.bound))
      LPFeasibility.encSystem encBool :=
    allWithInput ComputableInPolyTime.id'
      (intBin_le' (const 0)
        ((by fun_prop : ComputableInPolyTime LinearInequality.bound encLinearInequality
          encIntBin).comp (snd _ _)))
  have hpar : ComputableInPolyTime lpFeasiblePar LPFeasibility.encSystem encEllipsoidParams := by
    have h2h := intBin_pow' (const 2) hH_u
    have hp_u := unary_mul' (const 2) hH_u
    have h2p := intBin_pow' (const 2) hp_u
    have h2pe := intBin_pow' (const 2) (unary_sub' hp_u he1_u)
    have h2cap := intBin_pow' (const 2) hCap_u
    exact of_fun_eq (ComputableInPolyTime.prod ComputableInPolyTime.id'
      (hn_u.prod (h2h.prod (h2p.prod (h2pe.prod h2cap))))) fun C => by rw [lpFeasiblePar]
  have hinit : ComputableInPolyTime lpFeasibleInit LPFeasibility.encSystem encEllipsoidState := by
    have hdiagExp := unary_add' (unary_mul' (const 2) he1_u) (unary_mul' (const 2) hH_u)
    have hdiag := intBin_pow' (const 2) hdiagExp
    exact of_fun_eq (ComputableInPolyTime.prod (const false)
      (ComputableInPolyTime.prod (const false)
        ((replicate hn_u (const 0)).prod (poly_initShape.comp (hn_u.prod hdiag)))))
      fun C => by rw [lpFeasibleInit]; simp only [Function.comp_apply]
  have hiters : ComputableInPolyTime lpFeasibleIters LPFeasibility.encSystem encUnary :=
    of_fun_eq (unary_add' hN_u (const 1)) fun C => by rw [lpFeasibleIters]
  let boundFn : List LinearInequality → ℕ := fun C =>
    let n := sysMaxCols C
    let capExp := khachCapExp n C.length (sysMaxBitSize C)
    7 + 2 * (n * (2 * (capExp + 2) + 1)) + n * (2 * (n * (2 * (capExp + 2) + 1)) + 1) + 20
  have hbound_u : ComputableInPolyTime boundFn LPFeasibility.encSystem encUnary := by
    dsimp only [boundFn]
    have hrowB :=
      unary_mul' hn_u (unary_add' (unary_mul' (const 2) (unary_add' hCap_u (const 2))) (const 1))
    have hmatB := unary_mul' hn_u (unary_add' (unary_mul' (const 2) hrowB) (const 1))
    exact unary_add' (unary_add' (unary_add' (const 7) (unary_mul' (const 2) hrowB)) hmatB)
      (const 20)
  have hiter : ComputableInPolyTime
      (fun C : List LinearInequality => (ellipsoidStep (lpFeasiblePar C))^[lpFeasibleIters C]
        (lpFeasibleInit C))
      LPFeasibility.encSystem encEllipsoidState :=
    iterateWith hpar hiters hinit poly_ellipsoidStep
      (bound := boundFn) hbound_u.polyBounded fun C i _ => by
        have heq := iterate_congr (f := ellipsoidStep (lpFeasiblePar C)) (m := i) (n := i)
          (x := lpFeasibleInit C)
          (g := ellipsoidStep (C, sysMaxCols C,
            (2 : ℤ) ^ khachHalfPrec (sysMaxCols C) C.length (sysMaxBitSize C),
            (2 : ℤ) ^ (2 * khachHalfPrec (sysMaxCols C) C.length (sysMaxBitSize C)),
            (2 : ℤ) ^ (2 * khachHalfPrec (sysMaxCols C) C.length (sysMaxBitSize C) -
              khachE1 (sysMaxCols C) C.length (sysMaxBitSize C)),
            (2 : ℤ) ^ khachCapExp (sysMaxCols C) C.length (sysMaxBitSize C)))
          (congrArg ellipsoidStep (by rw [lpFeasiblePar])) rfl
          (show lpFeasibleInit C = _ by rw [lpFeasibleInit])
        rw [heq]
        exact ellipsoidIter_enc_bound C i
  have hcomb := (unary_eq' hn_u (const 0)).ite hzero_branch
    ((ComputableInPolyTime.fst encBool
      (encPair encBool (encPair (encList encIntBin) (encList (encList encIntBin))))).comp hiter)
  exact of_fun_eq hcomb fun C => by
    rw [lpFeasible_eq]
    by_cases h0 : decide (sysMaxCols C = 0) = true
    · simp only [h0, ↓reduceIte]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      exact congrArg Prod.fst (iterate_congr (congrArg ellipsoidStep (by rw [lpFeasiblePar]))
        (by rw [lpFeasibleIters]) (by rw [lpFeasibleInit]))

end LPFeasiblePolyTime

section LPOptimizePolyTime

private theorem poly_euclidStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × EuclidState => euclidStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encEuclidState) encEuclidState := by
  simp_rw [euclidStep_eq]
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × EuclidState =>
        decide (2 * p.1.2 * p.2.2.1 < p.1.1) || decide (p.2.2.1 = 0))
      (encPair (encPair encNat encNat) encEuclidState) encBool :=
    bool_or'
      (binary_lt' (binary_mul' (binary_mul' (const 2) (by fun_prop)) (by fun_prop))
        (by fun_prop))
      (poly_binary_eq_zero (by fun_prop))
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × EuclidState => p.2.1 / p.2.2.1)
      (encPair (encPair encNat encNat) encEuclidState) encNat :=
    binary_div' (by fun_prop) (by fun_prop)
  have hmod : ComputableInPolyTime (fun p : (ℕ × ℕ) × EuclidState => p.2.1 % p.2.2.1)
      (encPair (encPair encNat encNat) encEuclidState) encNat :=
    binary_mod' (by fun_prop) (by fun_prop)
  have hsNext : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × EuclidState => p.2.2.2.1 + (p.2.1 / p.2.2.1) * p.2.2.2.2.1)
      (encPair (encPair encNat encNat) encEuclidState) encNat :=
    binary_add' (by fun_prop) (binary_mul' hq (by fun_prop))
  have htNext : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × EuclidState => p.2.2.2.2.2.1 + (p.2.1 / p.2.2.1) * p.2.2.2.2.2.2)
      (encPair (encPair encNat encNat) encEuclidState) encNat :=
    binary_add' (by fun_prop) (binary_mul' hq (by fun_prop))
  exact hcond.ite (by fun_prop)
    (ComputableInPolyTime.prod (by fun_prop)
      (hmod.prod (ComputableInPolyTime.prod (by fun_prop)
        (hsNext.prod (ComputableInPolyTime.prod (by fun_prop) htNext)))))

private theorem poly_binSearchStep :
    ComputableInPolyTime
      (fun p : (List LinearInequality × ℕ × ℤ) × (ℕ × ℕ) => binSearchStep p.1 p.2)
      (encPair (encPair LPFeasibility.encSystem (encPair encUnary encIntBin))
        (encPair encNat encNat))
      (encPair encNat encNat) := by
  simp_rw [binSearchStep_eq]
  have hmid : ComputableInPolyTime
      (fun p : (List LinearInequality × ℕ × ℤ) × (ℕ × ℕ) => (p.2.1 + p.2.2) / 2)
      (encPair (encPair LPFeasibility.encSystem (encPair encUnary encIntBin))
        (encPair encNat encNat)) encNat :=
    binary_div' (binary_add' (by fun_prop) (by fun_prop)) (const 2)
  have hrow : ComputableInPolyTime
      (fun p : (List LinearInequality × ℕ × ℤ) × (ℕ × ℕ) =>
        LinearInequality.mk (List.replicate p.1.2.1 p.1.2.2) (((p.2.1 + p.2.2) / 2 : ℕ) : ℤ))
      (encPair (encPair LPFeasibility.encSystem (encPair encUnary encIntBin))
        (encPair encNat encNat)) encLinearInequality := by
    have hcoeffs : ComputableInPolyTime
        (fun p : (List LinearInequality × ℕ × ℤ) × (ℕ × ℕ) => List.replicate p.1.2.1 p.1.2.2)
        (encPair (encPair LPFeasibility.encSystem (encPair encUnary encIntBin))
          (encPair encNat encNat)) (encList encIntBin) :=
      replicate (by fun_prop) (by fun_prop)
    have hbd : ComputableInPolyTime
        (fun p : (List LinearInequality × ℕ × ℤ) × (ℕ × ℕ) => (((p.2.1 + p.2.2) / 2 : ℕ) : ℤ))
        (encPair (encPair LPFeasibility.encSystem (encPair encUnary encIntBin))
          (encPair encNat encNat)) encIntBin :=
      intBin_natCast.comp hmid
    fun_prop
  have hsys : ComputableInPolyTime
      (fun p : (List LinearInequality × ℕ × ℤ) × (ℕ × ℕ) =>
        p.1.1 ++ [LinearInequality.mk (List.replicate p.1.2.1 p.1.2.2)
          (((p.2.1 + p.2.2) / 2 : ℕ) : ℤ)])
      (encPair (encPair LPFeasibility.encSystem (encPair encUnary encIntBin))
        (encPair encNat encNat)) LPFeasibility.encSystem := by fun_prop
  exact (computableInPolyTime_lpFeasible.comp hsys).ite
    (ComputableInPolyTime.prod (by fun_prop) hmid)
    (hmid.prod (by fun_prop))

/-- Helper: encoding-length bound for `binSearchStep` iterates. -/
private theorem binSearchIter_enc_bound (n T : ℕ) (C : List LinearInequality) (i : ℕ) :
    (encPair encNat encNat ((binSearchStep (C, n, (2 : ℤ) ^ T))^[i] (0, n * 2 ^ T))).length ≤
      3 * (T + n + 2) + 1 := by
  have hle_init : ∀ k : ℕ,
      let lh := (binSearchStep (C, n, (2 : ℤ) ^ T))^[k] (0, n * 2 ^ T)
      lh.1 ≤ n * 2 ^ T ∧ lh.2 ≤ n * 2 ^ T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set lh := (binSearchStep (C, n, (2 : ℤ) ^ T))^[k] (0, n * 2 ^ T)
      rw [binSearchStep_eq]
      dsimp only
      split_ifs <;> omega
  obtain ⟨h1, h2⟩ := hle_init i
  have hlt_pow : n * 2 ^ T < 2 ^ (T + n + 2) := by
    have hn2 : n < 2 ^ (n + 2) := (by omega : n < n + 2).trans Nat.lt_two_pow_self
    have hexp : T + n + 2 = (n + 2) + T := by omega
    rw [hexp, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hn2 (Nat.two_pow_pos T)
  have hl1 := length_encNat_le_of_lt_two_pow (h1.trans_lt hlt_pow)
  have hl2 := length_encNat_le_of_lt_two_pow (h2.trans_lt hlt_pow)
  rw [length_encPair]
  omega

/-- Helper: encoding-length bound for `euclidStep` iterates when `rem < 2 ^ T`. -/
private theorem euclidIter_enc_bound (T denExp rem i : ℕ) (hrem_lt : rem < 2 ^ T) :
    (encEuclidState ((euclidStep (2 ^ (T + 1)) (2 ^ denExp))^[i]
      (2 ^ (T + 1), 2 * rem + 1, 1, 0, 0, 1))).length ≤ 20 * (T + 2) + 10 := by
  have hM0_lt : 2 * rem + 1 < 2 ^ (T + 1) := by
    have hpow : 2 ^ (T + 1) = 2 * 2 ^ T := by rw [pow_succ, mul_comm]
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := euclidStep_inv (2 ^ (T + 1)) (2 * rem + 1) (2 ^ denExp)
    (Nat.succ_pos _) hM0_lt i
  have hlt2 : 2 ^ (T + 1) < 2 ^ (T + 2) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hl1 := length_encNat_le_of_lt_two_pow (h1.trans_lt hlt2)
  have hl2 := length_encNat_le_of_lt_two_pow (h2.trans_lt hlt2)
  have hl3 := length_encNat_le_of_lt_two_pow (h3.trans_lt hlt2)
  have hl4 := length_encNat_le_of_lt_two_pow (h4.trans_lt hlt2)
  have hl5 := length_encNat_le_of_lt_two_pow (h5.trans_lt hlt2)
  have hl6 := length_encNat_le_of_lt_two_pow (h6.trans_lt hlt2)
  simp only [encEuclidState, length_encPair]
  omega

private def optT (p : ℕ × List LinearInequality) : ℕ :=
  2 * khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2) + 4

private def optBinSteps (p : ℕ × List LinearInequality) : ℕ :=
  optT p + p.1 + 4

private def optBinPar (p : ℕ × List LinearInequality) : List LinearInequality × ℕ × ℤ :=
  (p.2, p.1, (2 : ℤ) ^ optT p)

private def optBinInit (p : ℕ × List LinearInequality) : ℕ × ℕ :=
  (0, p.1 * 2 ^ optT p)

private def optBinLo (p : ℕ × List LinearInequality) : ℕ :=
  ((binSearchStep (optBinPar p))^[optBinSteps p] (optBinInit p)).1

private def optEuclidPar (p : ℕ × List LinearInequality) : ℕ × ℕ :=
  (2 ^ (optT p + 1), 2 ^ khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2))

private def optEuclidSteps (p : ℕ × List LinearInequality) : ℕ :=
  2 * (optT p + 4)

private def optEuclidInit (p : ℕ × List LinearInequality) : EuclidState :=
  (2 ^ (optT p + 1), 2 * (optBinLo p % 2 ^ optT p) + 1, 1, 0, 0, 1)

/-- **`lpOptVal` is computable in polynomial time** on `(n, C)` with unary `n`. -/
theorem computableInPolyTime_lpOptVal :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => lpOptVal p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) encRat := by
  let encIn := encPair encUnary LPFeasibility.encSystem
  have hn_u : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.1) encIn encUnary :=
    fst _ _
  have hC : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2)
      encIn LPFeasibility.encSystem := snd _ _
  have hm_u : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2.length)
      encIn encUnary := (ComputableInPolyTime.length_list encLinearInequality).comp hC
  have hb_u : ComputableInPolyTime (fun p : ℕ × List LinearInequality => sysMaxBitSize p.2)
      encIn encUnary := poly_sysMaxBitSize.comp hC
  have hdenExp : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality => khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2))
      encIn encUnary :=
    of_fun_eq (poly_khachOptDenExp.comp (hn_u.prod (hm_u.prod hb_u)))
      fun _ => by simp only [Function.comp_apply]
  have hT : ComputableInPolyTime optT encIn encUnary :=
    of_fun_eq (unary_add' (unary_mul' (const 2) hdenExp) (const 4)) fun p => by rw [optT]
  have h2TN : ComputableInPolyTime (fun p : ℕ × List LinearInequality => 2 ^ optT p) encIn encNat :=
    of_fun_eq (binary_two_pow.comp hT) fun _ => by simp only [Function.comp_apply]
  have h2TZ := intBin_pow' (const 2) hT
  have hsteps : ComputableInPolyTime optBinSteps encIn encUnary :=
    of_fun_eq (unary_add' (unary_add' hT hn_u) (const 4)) fun p => by rw [optBinSteps]
  have hbinPar : ComputableInPolyTime optBinPar encIn
      (encPair LPFeasibility.encSystem (encPair encUnary encIntBin)) :=
    of_fun_eq (hC.prod (hn_u.prod h2TZ)) fun p => by rw [optBinPar]
  have hn_b : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.1) encIn encNat :=
    of_fun_eq (unary_to_binary.comp hn_u) fun _ => by simp only [Function.comp_apply]
  have hbinInit : ComputableInPolyTime optBinInit encIn (encPair encNat encNat) :=
    of_fun_eq (ComputableInPolyTime.prod (const 0) (binary_mul' hn_b h2TN))
      fun p => by rw [optBinInit]
  let bsBound : ℕ × List LinearInequality → ℕ := fun p => 3 * (optT p + p.1 + 2) + 1
  have hbsBound_u : ComputableInPolyTime bsBound encIn encUnary :=
    unary_add' (unary_mul' (const 3) (unary_add' (unary_add' hT hn_u) (const 2))) (const 1)
  have hbinSearch := iterateWith hbinPar hsteps hbinInit poly_binSearchStep
    (bound := bsBound) hbsBound_u.polyBounded fun p i _ => by
      have heq := iterate_congr (f := binSearchStep (optBinPar p)) (m := i) (n := i)
        (x := optBinInit p) (g := binSearchStep (p.2, p.1, (2 : ℤ) ^ optT p))
        (congrArg binSearchStep (by rw [optBinPar])) rfl (show optBinInit p = _ by rw [optBinInit])
      rw [heq]
      exact binSearchIter_enc_bound p.1 (optT p) p.2 i
  have hlo : ComputableInPolyTime optBinLo encIn encNat :=
    of_fun_eq ((ComputableInPolyTime.fst encNat encNat).comp hbinSearch)
      fun p => by rw [optBinLo]; simp only [Function.comp_apply]
  have hintPart := binary_div' hlo h2TN
  have hrem := binary_mod' hlo h2TN
  have hN0 : ComputableInPolyTime (fun p : ℕ × List LinearInequality => 2 ^ (optT p + 1))
      encIn encNat :=
    of_fun_eq (binary_two_pow.comp (unary_add' hT (const 1)))
      fun _ => by simp only [Function.comp_apply]
  have hM0 := binary_add' (binary_mul' (const 2) hrem) (const 1)
  have hD0 : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality => 2 ^ khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2))
      encIn encNat :=
    of_fun_eq (binary_two_pow.comp hdenExp) fun _ => by simp only [Function.comp_apply]
  have heucPar : ComputableInPolyTime optEuclidPar encIn (encPair encNat encNat) :=
    of_fun_eq (hN0.prod hD0) fun p => by rw [optEuclidPar]
  have heucSteps : ComputableInPolyTime optEuclidSteps encIn encUnary :=
    of_fun_eq (unary_mul' (const 2) (unary_add' hT (const 4))) fun p => by rw [optEuclidSteps]
  have heucInit : ComputableInPolyTime optEuclidInit encIn encEuclidState :=
    of_fun_eq (hN0.prod (hM0.prod (ComputableInPolyTime.prod (const 1)
      (ComputableInPolyTime.prod (const 0)
        (ComputableInPolyTime.prod (const 0) (const 1))))))
      fun p => by rw [optEuclidInit]
  let euclidBound : ℕ × List LinearInequality → ℕ := fun p => 20 * (optT p + 2) + 10
  have heuclidBound_u : ComputableInPolyTime euclidBound encIn encUnary :=
    unary_add' (unary_mul' (const 20) (unary_add' hT (const 2))) (const 10)
  have heuclid := iterateWith (step := fun (par : ℕ × ℕ) (st : EuclidState) =>
      euclidStep par.1 par.2 st)
    heucPar heucSteps heucInit poly_euclidStep
    (bound := euclidBound) heuclidBound_u.polyBounded fun p i _ => by
      have heq := iterate_congr
        (f := fun st => euclidStep (optEuclidPar p).1 (optEuclidPar p).2 st) (m := i) (n := i)
        (x := optEuclidInit p)
        (g := euclidStep (2 ^ (optT p + 1)) (2 ^ khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2)))
        (by funext st; rw [optEuclidPar]) rfl (show optEuclidInit p = _ by rw [optEuclidInit])
      rw [heq]
      exact euclidIter_enc_bound (optT p) _ _ i (Nat.mod_lt _ (Nat.two_pow_pos _))
  have hcomb := rat_add'
    (rat_natCast.comp hintPart)
    (rat_divInt'
      (intBin_natCast.comp ((ComputableInPolyTime.fst encNat _).comp
        ((ComputableInPolyTime.snd encNat _).comp
          ((ComputableInPolyTime.snd encNat _).comp
            ((ComputableInPolyTime.snd encNat _).comp heuclid)))))
      (intBin_natCast.comp ((ComputableInPolyTime.snd encNat _).comp
        ((ComputableInPolyTime.snd encNat _).comp
          ((ComputableInPolyTime.snd encNat _).comp
            ((ComputableInPolyTime.snd encNat _).comp
              ((ComputableInPolyTime.snd encNat _).comp heuclid)))))))
  exact hcomb.of_enc_eq fun p => congrArg encRat (by
    rw [lpOptVal_eq]
    dsimp only
    rw [euclidReconstruct_eq_iter]
    have hlo_eq : optBinLo p =
        ((binSearchStep (p.2, p.1, (2 : ℤ) ^ (2 * khachOptDenExp p.1 p.2.length
          (sysMaxBitSize p.2) + 4)))^[2 * khachOptDenExp p.1 p.2.length
          (sysMaxBitSize p.2) + 4 + p.1 + 4]
          (0, p.1 * 2 ^ (2 * khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2) + 4))).1 := by
      rw [optBinLo]
      exact congrArg Prod.fst (iterate_congr (congrArg binSearchStep (by rw [optBinPar, optT]))
        (by rw [optBinSteps, optT]) (by rw [optBinInit, optT]))
    have hfin_eq :
        (fun st => euclidStep (optEuclidPar p).1 (optEuclidPar p).2 st)^[optEuclidSteps p]
          (optEuclidInit p) =
        (euclidStep (2 ^ (2 * khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2) + 4 + 1))
          (2 ^ khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2)))^[2 *
          (2 * khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2) + 4 + 4)]
          (2 ^ (2 * khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2) + 4 + 1),
            2 * (optBinLo p % 2 ^ (2 * khachOptDenExp p.1 p.2.length (sysMaxBitSize p.2) + 4)) + 1,
            1, 0, 0, 1) :=
      iterate_congr (by funext st; rw [optEuclidPar, optT]) (by rw [optEuclidSteps, optT])
        (by rw [optEuclidInit, optT])
    dsimp only [Function.comp_def]
    rw [hfin_eq, ← hlo_eq, optT])

private theorem poly_negIneq :
    ComputableInPolyTime negIneq encLinearInequality encLinearInequality := by
  rw [show negIneq = fun c => ⟨c.coeffs.map Neg.neg, -c.bound⟩ from funext negIneq_eq]
  have hcoeffs : ComputableInPolyTime (fun c : LinearInequality => c.coeffs.map Neg.neg)
      encLinearInequality (encList encIntBin) :=
    mapWithInput (by fun_prop) (intBin_neg.comp (by fun_prop))
  have hbd : ComputableInPolyTime (fun c : LinearInequality => -c.bound)
      encLinearInequality encIntBin := intBin_neg.comp (by fun_prop)
  fun_prop

private theorem poly_tightenStep :
    ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        tightenStep p.1 p.2)
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      (encPair LPFeasibility.encSystem LPFeasibility.encSystem) := by
  simp_rw [tightenStep_eq]
  have hneg : ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality => negIneq p.2)
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      encLinearInequality := poly_negIneq.comp (by fun_prop)
  have happ : ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        p.1.1 ++ [negIneq p.2])
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      LPFeasibility.encSystem := by fun_prop
  have happ2 : ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        p.1.2 ++ [p.2])
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      LPFeasibility.encSystem := by fun_prop
  exact (computableInPolyTime_lpFeasible.comp happ).ite (happ.prod happ2) (by fun_prop)

private theorem poly_eqsToLinearSystem :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => eqsToLinearSystem p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) LinearSystemInput.enc := by
  simp_rw [eqsToLinearSystem_eq]
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        p.2.map fun c => (List.range p.1).map fun j => (c.coeffs.getD j 0 : ℚ))
      (encPair encUnary LPFeasibility.encSystem) (encList (encList encRat)) := by
    refine mapWithInput (by fun_prop) ?_
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact rat_intCast.comp (listGetDWithInput (by fun_prop) (by fun_prop) 0)
  have hrhs : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality => p.2.map fun c => (c.bound : ℚ))
      (encPair encUnary LPFeasibility.encSystem) (encList encRat) :=
    mapWithInput (by fun_prop) (rat_intCast.comp (by fun_prop))
  have htab : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        Cslib.RowTable.mk p.2.length p.1
          (p.2.map fun c => (List.range p.1).map fun j => (c.coeffs.getD j 0 : ℚ)))
      (encPair encUnary LPFeasibility.encSystem) RatTable.enc := by fun_prop
  fun_prop

/-- **`lpMinimizeUnitBox` is computable in polynomial time** on `(n, C)` with unary `n`. -/
theorem computableInPolyTime_lpMinimizeUnitBox :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => lpMinimizeUnitBox p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) (encList encRat) := by
  let encIn := encPair encUnary LPFeasibility.encSystem
  have hvStar : ComputableInPolyTime (fun p : ℕ × List LinearInequality => lpOptVal p.1 p.2)
      encIn encRat := computableInPolyTime_lpOptVal
  have hoptRow : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        LinearInequality.mk (List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
          (lpOptVal p.1 p.2).num)
      encIn encLinearInequality := by
    have hcoeffs : ComputableInPolyTime
        (fun p : ℕ × List LinearInequality =>
          List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
        encIn (encList encIntBin) :=
      replicate (by fun_prop) (intBin_natCast.comp (rat_den.comp hvStar))
    have hbd : ComputableInPolyTime (fun p : ℕ × List LinearInequality => (lpOptVal p.1 p.2).num)
        encIn encIntBin := rat_num.comp hvStar
    fun_prop
  have hC_opt : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        p.2 ++ [LinearInequality.mk (List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
          (lpOptVal p.1 p.2).num])
      encIn LPFeasibility.encSystem := by fun_prop
  obtain ⟨cOpt, dOpt, hOptBd⟩ := hC_opt.polyBounded_length.exists_le
  let foldBound : ℕ × List LinearInequality → ℕ := fun p =>
    let L := cOpt * ((encIn p).length + 1) ^ dOpt
    2 * (2 * L * (2 * L + 1)) + 1 + L * (2 * L + 1)
  have hfoldBound : PolyBounded (fun p => (encIn p).length) foldBound := by
    let P : ℕ → ℕ := fun m =>
      let L := cOpt * (m + 1) ^ dOpt
      2 * (2 * L * (2 * L + 1)) + 1 + L * (2 * L + 1)
    have hP : Cslib.PolynomiallyBounded P := by dsimp only [P]; fun_prop
    obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hP
    exact PolyBounded.of_forall_le c d fun p => hcd (encIn p).length
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        let C_opt := p.2 ++ [LinearInequality.mk (List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
          (lpOptVal p.1 p.2).num]
        C_opt.foldl tightenStep (C_opt, []))
      encIn (encPair LPFeasibility.encSystem LPFeasibility.encSystem) := by
    refine foldl' (encA := encLinearInequality)
      (encB := encPair LPFeasibility.encSystem LPFeasibility.encSystem)
      (encL := LPFeasibility.encSystem) hC_opt (hC_opt.prod (const [])) poly_tightenStep
      (B := foldBound) hfoldBound ?_
    intro p i hi
    set C_opt := p.2 ++ [LinearInequality.mk (List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
      (lpOptVal p.1 p.2).num]
    set L0 := (LPFeasibility.encSystem C_opt).length
    have hinv : ∀ (L : List LinearInequality),
        (∀ c ∈ L, (encLinearInequality c).length ≤ L0) →
        let st := L.foldl tightenStep (C_opt, [])
        st.1.length ≤ C_opt.length + L.length ∧
        st.2.length ≤ L.length ∧
        (∀ c ∈ st.1, (encLinearInequality c).length ≤ L0) ∧
        (∀ c ∈ st.2, (encLinearInequality c).length ≤ L0) := by
      intro L
      induction L using List.reverseRecOn with
      | nil =>
        intro _
        simp only [List.foldl_nil, List.length_nil, add_zero, le_refl, true_and]
        exact ⟨fun c hc => elem_enc_le_encList encLinearInequality hc, fun _ h => nomatch h⟩
      | append_singleton L c₀ ih =>
        intro hsub
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨h1, h2, h3, h4⟩ := ih fun c hc => hsub c (List.mem_append_left _ hc)
        have hc₀_le : (encLinearInequality c₀).length ≤ L0 :=
          hsub c₀ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        set s0 := L.foldl tightenStep (C_opt, [])
        dsimp only
        rw [tightenStep_eq]
        dsimp only
        by_cases htest : lpFeasible (s0.1 ++ [negIneq c₀]) = true
        · simp only [htest, ↓reduceIte]
          refine ⟨by simp; omega, by simp; omega, fun c hc => ?_, fun c hc => ?_⟩
          · rcases List.mem_append.mp hc with h | h
            · exact h3 c h
            · rw [List.mem_singleton.mp h, length_encLinearInequality_negIneq]; exact hc₀_le
          · rcases List.mem_append.mp hc with h | h
            · exact h4 c h
            · rw [List.mem_singleton.mp h]; exact hc₀_le
        · simp only [htest, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp; omega, by simp; omega, h3, h4⟩
    obtain ⟨h1, h2, h3, h4⟩ := hinv (C_opt.take i) fun c hc =>
      elem_enc_le_encList encLinearInequality (List.mem_of_mem_take hc)
    have hlenC : C_opt.length ≤ L0 := length_le_encList encLinearInequality C_opt
    have htake : (C_opt.take i).length ≤ L0 := by
      have := List.length_take_le i C_opt; omega
    have hL0_le : L0 ≤ cOpt * ((encIn p).length + 1) ^ dOpt := hOptBd p
    have hst1_enc :
        (LPFeasibility.encSystem ((C_opt.take i).foldl tightenStep (C_opt, [])).1).length
          ≤ 2 * L0 * (2 * L0 + 1) :=
      (length_encList_le encLinearInequality _ h3).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hst2_enc :
        (LPFeasibility.encSystem ((C_opt.take i).foldl tightenStep (C_opt, [])).2).length
          ≤ L0 * (2 * L0 + 1) :=
      (length_encList_le encLinearInequality _ h4).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hmono : ∀ a b : ℕ, a ≤ b →
        2 * (2 * a * (2 * a + 1)) + 1 + a * (2 * a + 1) ≤
        2 * (2 * b * (2 * b + 1)) + 1 + b * (2 * b + 1) := by
      intro a b hab
      have hmul1 : a * (2 * a + 1) ≤ b * (2 * b + 1) := Nat.mul_le_mul hab (by omega)
      have hmul2 : 2 * a * (2 * a + 1) ≤ 2 * b * (2 * b + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    simp only [length_encPair]
    calc 2 * (LPFeasibility.encSystem ((C_opt.take i).foldl tightenStep (C_opt, [])).1).length + 1 +
          (LPFeasibility.encSystem ((C_opt.take i).foldl tightenStep (C_opt, [])).2).length
        ≤ 2 * (2 * L0 * (2 * L0 + 1)) + 1 + L0 * (2 * L0 + 1) := by omega
      _ ≤ foldBound p := hmono L0 _ hL0_le
  have heqs : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        let C_opt := p.2 ++ [LinearInequality.mk (List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
          (lpOptVal p.1 p.2).num]
        (C_opt.foldl tightenStep (C_opt, [])).2)
      encIn LPFeasibility.encSystem :=
    (ComputableInPolyTime.snd LPFeasibility.encSystem LPFeasibility.encSystem).comp hfold
  have hres : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        let C_opt := p.2 ++ [LinearInequality.mk (List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
          (lpOptVal p.1 p.2).num]
        ratSolve (eqsToLinearSystem p.1 (C_opt.foldl tightenStep (C_opt, [])).2))
      encIn LinearSolveResult.enc :=
    ratSolve_computableInPolyTime.comp
      (poly_eqsToLinearSystem.comp (ComputableInPolyTime.prod (by fun_prop) heqs))
  have hsol : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        let C_opt := p.2 ++ [LinearInequality.mk (List.replicate p.1 ((lpOptVal p.1 p.2).den : ℤ))
          (lpOptVal p.1 p.2).num]
        (ratSolve (eqsToLinearSystem p.1 (C_opt.foldl tightenStep (C_opt, [])).2)).solution)
      encIn (encOption (encList encRat)) :=
    (by fun_prop : ComputableInPolyTime LinearSolveResult.solution LinearSolveResult.enc
      (encOption (encList encRat))).comp hres
  simp_rw [lpMinimizeUnitBox_eq]
  exact (optionGetD (encList encRat)).comp
    (hsol.prod (replicate (by fun_prop) (const 0)))

end LPOptimizePolyTime

end Papers.arxiv_1610_04711
