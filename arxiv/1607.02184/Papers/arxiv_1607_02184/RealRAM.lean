module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strongly-Polynomial Real-RAM Computation Model

Provides an uncheatable, strongly-polynomial Real-RAM computation model built on `Cslib.FreeM` and
`Cslib.CostIsBigO` for all algorithmic complexity theorems in David Eppstein, *"Maximizing the Sum
of Radii of Disjoint Balls or Disks"* (`arXiv:1607.02184`).

Algorithms are written polymorphically in an opaque scalar type `R : Type` inside
`Cslib.FreeM (RealOp R Q) α`, so every real arithmetic operation, comparison, square root,
input query, and control-flow step emits a query node counted by `Cslib.FreeM.countQueries`.

## Main definitions

* `RealOp`: primitive Real-RAM operations parameterized by opaque scalar `R` and oracle query `Q`.
* `RealOp.honest`: standard real-number semantics for `RealOp ℝ Q`.
* `RealM`, `rOfNat`, `rAdd`, `rSub`, `rMul`, `rDiv`, `rSqrt`, `rLe`, `rLt`, `rQuery`, `rStep`,
  `rMin`, `rMax`, `rAbs`, `forFinM`: core monadic primitives and counted loops.
* `mergeSortM`: deterministic `O(n log n)` comparison merge sort in `RealM`.
* `selectM`: deterministic `O(n)` BFPRT median-of-medians selection algorithm in `RealM`.

## Main results

* `mergeSortM_perm`, `mergeSortM_sorted`, `mergeSortM_cost`: correctness and `O(n log n)` bound
  for `mergeSortM`.
* `selectM_correct`, `selectM_cost`: exact `k`-th order-statistic correctness and linear
  `≤ 1200 * n + 1200` step bound for `selectM`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib

/-! ### Core Real-RAM Operations and Honest Semantics -/

/-- Primitive Real-RAM operations parameterized by an opaque scalar type `R` and an input-query
index type `Q` (e.g., pairwise distances `Fin n × Fin n` or point coordinates `Fin n × Fin d`). -/
inductive RealOp (R Q : Type) : Type → Type where
  /-- Load a natural-number constant as a scalar. -/
  | ofNat (k : ℕ) : RealOp R Q R
  /-- Scalar addition. -/
  | add (a b : R) : RealOp R Q R
  /-- Scalar subtraction. -/
  | sub (a b : R) : RealOp R Q R
  /-- Scalar multiplication. -/
  | mul (a b : R) : RealOp R Q R
  /-- Scalar division. -/
  | div (a b : R) : RealOp R Q R
  /-- Scalar square root. -/
  | sqrt (a : R) : RealOp R Q R
  /-- Non-strict scalar comparison `a ≤ b`. -/
  | le (a b : R) : RealOp R Q Bool
  /-- Strict scalar comparison `a < b`. -/
  | lt (a b : R) : RealOp R Q Bool
  /-- Read one scalar from the input oracle (distance or coordinate). -/
  | query (q : Q) : RealOp R Q R
  /-- Account for one unit-cost control-flow / integer-indexing step. -/
  | step : RealOp R Q Unit

/-- Real-RAM computation monad on top of `Cslib.FreeM`. -/
abbrev RealM (R Q : Type) := FreeM (RealOp R Q)

/-- Standard real-number interpreter for `RealOp ℝ Q` given an input oracle `inp : Q → ℝ`. -/
noncomputable def RealOp.honest {Q : Type} (inp : Q → ℝ) :
    {ι : Type} → RealOp ℝ Q ι → ι
  | _, .ofNat k => (k : ℝ)
  | _, .add a b => a + b
  | _, .sub a b => a - b
  | _, .mul a b => a * b
  | _, .div a b => a / b
  | _, .sqrt a => Real.sqrt a
  | _, .le a b => decide (a ≤ b)
  | _, .lt a b => decide (a < b)
  | _, .query q => inp q
  | _, .step => ()

section Primitives

variable {R Q : Type}

/-- Embed natural constant `k` into `RealM`. -/
def rOfNat (k : ℕ) : RealM R Q R := FreeM.lift (.ofNat k)
/-- Real-RAM addition. -/
def rAdd (a b : R) : RealM R Q R := FreeM.lift (.add a b)
/-- Real-RAM subtraction. -/
def rSub (a b : R) : RealM R Q R := FreeM.lift (.sub a b)
/-- Real-RAM multiplication. -/
def rMul (a b : R) : RealM R Q R := FreeM.lift (.mul a b)
/-- Real-RAM division. -/
def rDiv (a b : R) : RealM R Q R := FreeM.lift (.div a b)
/-- Real-RAM square root. -/
def rSqrt (a : R) : RealM R Q R := FreeM.lift (.sqrt a)
/-- Real-RAM `≤` comparison. -/
def rLe (a b : R) : RealM R Q Bool := FreeM.lift (.le a b)
/-- Real-RAM `<` comparison. -/
def rLt (a b : R) : RealM R Q Bool := FreeM.lift (.lt a b)
/-- Real-RAM input-oracle query. -/
def rQuery (q : Q) : RealM R Q R := FreeM.lift (.query q)
/-- Unit control-flow accounting step in `RealM`. -/
def rStep : RealM R Q Unit := FreeM.lift .step

/-- Real-RAM minimum of two scalars. -/
def rMin (a b : R) : RealM R Q R := do
  let c ← rLe a b
  pure (if c then a else b)

/-- Real-RAM maximum of two scalars. -/
def rMax (a b : R) : RealM R Q R := do
  let c ← rLe a b
  pure (if c then b else a)

/-- Real-RAM absolute value. -/
def rAbs (a : R) : RealM R Q R := do
  let z ← rOfNat 0
  let neg ← rLt a z
  if neg then rSub z a else pure a

/-- Counted `for`-loop over `Fin n`, explicitly charging one `.step` per iteration. -/
def forFinAux {α : Type} (n : ℕ) (f : Fin n → α → RealM R Q α) :
    (k : ℕ) → k ≤ n → α → RealM R Q α
  | 0, _, acc => pure acc
  | k + 1, hk, acc => do
    let acc' ← forFinAux n f k (Nat.le_of_succ_le hk) acc
    let _ ← rStep
    f ⟨k, hk⟩ acc'

/-- Counted fold over `i = 0, 1, ..., n - 1`. -/
def forFinM {α : Type} (n : ℕ) (init : α) (f : Fin n → α → RealM R Q α) : RealM R Q α :=
  forFinAux n f n le_rfl init

end Primitives

section PrimitiveLemmas

variable {Q : Type} (inp : Q → ℝ)

@[simp]
theorem eval_rOfNat (k : ℕ) : (rOfNat (Q := Q) k).eval (RealOp.honest inp) = (k : ℝ) := by
  simp [rOfNat, RealOp.honest]

@[simp]
theorem eval_rAdd (a b : ℝ) : (rAdd (Q := Q) a b).eval (RealOp.honest inp) = a + b := by
  simp [rAdd, RealOp.honest]

@[simp]
theorem eval_rSub (a b : ℝ) : (rSub (Q := Q) a b).eval (RealOp.honest inp) = a - b := by
  simp [rSub, RealOp.honest]

@[simp]
theorem eval_rMul (a b : ℝ) : (rMul (Q := Q) a b).eval (RealOp.honest inp) = a * b := by
  simp [rMul, RealOp.honest]

@[simp]
theorem eval_rDiv (a b : ℝ) : (rDiv (Q := Q) a b).eval (RealOp.honest inp) = a / b := by
  simp [rDiv, RealOp.honest]

@[simp]
theorem eval_rSqrt (a : ℝ) : (rSqrt (Q := Q) a).eval (RealOp.honest inp) = Real.sqrt a := by
  simp [rSqrt, RealOp.honest]

@[simp]
theorem eval_rLe (a b : ℝ) [Decidable (a ≤ b)] :
    (rLe (Q := Q) a b).eval (RealOp.honest inp) = decide (a ≤ b) := by
  simp only [rLe, RealOp.honest, FreeM.eval_lift]
  by_cases h : a ≤ b <;> simp [h]

@[simp]
theorem eval_rLt (a b : ℝ) [Decidable (a < b)] :
    (rLt (Q := Q) a b).eval (RealOp.honest inp) = decide (a < b) := by
  simp only [rLt, RealOp.honest, FreeM.eval_lift]
  by_cases h : a < b <;> simp [h]

@[simp]
theorem eval_rQuery (q : Q) : (rQuery q).eval (RealOp.honest inp) = inp q := by
  simp [rQuery, RealOp.honest]

@[simp]
theorem eval_rStep : (rStep (R := ℝ) (Q := Q)).eval (RealOp.honest inp) = () := by
  simp [rStep, RealOp.honest]

@[simp]
theorem eval_rMin (a b : ℝ) : (rMin (Q := Q) a b).eval (RealOp.honest inp) = min a b := by
  classical
  simp only [rMin, FreeM.eval_bind, eval_rLe, FreeM.eval_pure]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

@[simp]
theorem eval_rMax (a b : ℝ) : (rMax (Q := Q) a b).eval (RealOp.honest inp) = max a b := by
  classical
  simp only [rMax, FreeM.eval_bind, eval_rLe, FreeM.eval_pure]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

@[simp]
theorem eval_rAbs (a : ℝ) : (rAbs (Q := Q) a).eval (RealOp.honest inp) = |a| := by
  classical
  simp only [rAbs, FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, eval_rLt]
  by_cases h : a < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

@[simp] theorem cost_rOfNat (k : ℕ) : (rOfNat (Q := Q) k).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rAdd (a b : ℝ) : (rAdd (Q := Q) a b).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rSub (a b : ℝ) : (rSub (Q := Q) a b).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rMul (a b : ℝ) : (rMul (Q := Q) a b).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rDiv (a b : ℝ) : (rDiv (Q := Q) a b).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rSqrt (a : ℝ) : (rSqrt (Q := Q) a).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rLe (a b : ℝ) : (rLe (Q := Q) a b).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rLt (a b : ℝ) : (rLt (Q := Q) a b).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rQuery (q : Q) : (rQuery q).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rStep : (rStep (R := ℝ) (Q := Q)).countQueries (RealOp.honest inp) = 1 :=
  FreeM.countQueries_lift _ _

@[simp] theorem cost_rMin (a b : ℝ) : (rMin (Q := Q) a b).countQueries (RealOp.honest inp) = 1 := by
  simp [rMin]

@[simp] theorem cost_rMax (a b : ℝ) : (rMax (Q := Q) a b).countQueries (RealOp.honest inp) = 1 := by
  simp [rMax]

theorem cost_rAbs_le (a : ℝ) : (rAbs (Q := Q) a).countQueries (RealOp.honest inp) ≤ 3 := by
  classical
  simp only [rAbs, FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
    cost_rLt, eval_rLt]
  split_ifs <;> simp

@[simp]
theorem eval_forFinAux_zero {α : Type} {n : ℕ} {f : Fin n → α → RealM ℝ Q α} (hk : 0 ≤ n)
    (init : α) : (forFinAux n f 0 hk init).eval (RealOp.honest inp) = init := by
  simp [forFinAux]

@[simp]
theorem eval_forFinAux_succ {α : Type} {n : ℕ} {f : Fin n → α → RealM ℝ Q α} {k : ℕ}
    (hk : k + 1 ≤ n) (init : α) :
    (forFinAux n f (k + 1) hk init).eval (RealOp.honest inp) =
      (f ⟨k, hk⟩ ((forFinAux n f k (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp))).eval
        (RealOp.honest inp) := by
  simp [forFinAux]

@[simp]
theorem countQueries_forFinAux_zero {α : Type} {n : ℕ} {f : Fin n → α → RealM ℝ Q α} (hk : 0 ≤ n)
    (init : α) : (forFinAux n f 0 hk init).countQueries (RealOp.honest inp) = 0 := by
  simp [forFinAux]

@[simp]
theorem countQueries_forFinAux_succ {α : Type} {n : ℕ} {f : Fin n → α → RealM ℝ Q α} {k : ℕ}
    (hk : k + 1 ≤ n) (init : α) :
    (forFinAux n f (k + 1) hk init).countQueries (RealOp.honest inp) =
      (forFinAux n f k (Nat.le_of_succ_le hk) init).countQueries (RealOp.honest inp) + 1 +
      (f ⟨k, hk⟩ ((forFinAux n f k (Nat.le_of_succ_le hk) init).eval
        (RealOp.honest inp))).countQueries (RealOp.honest inp) := by
  simp [forFinAux, add_assoc]

theorem eval_forFinM {α : Type} {n : ℕ} {init : α} {f : Fin n → α → RealM ℝ Q α} :
    (forFinM n init f).eval (RealOp.honest inp) =
      (forFinAux n f n le_rfl init).eval (RealOp.honest inp) := by
  rfl

theorem countQueries_forFinM {α : Type} {n : ℕ} {init : α} {f : Fin n → α → RealM ℝ Q α} :
    (forFinM n init f).countQueries (RealOp.honest inp) =
      (forFinAux n f n le_rfl init).countQueries (RealOp.honest inp) := by
  rfl

theorem cost_forFinAux_le {α : Type} {n : ℕ} {f : Fin n → α → RealM ℝ Q α} {B : ℕ}
    (hf : ∀ i a, (f i a).countQueries (RealOp.honest inp) ≤ B) :
    ∀ k (hk : k ≤ n) (init : α),
      (forFinAux n f k hk init).countQueries (RealOp.honest inp) ≤ k * (B + 1) := by
  intro k
  induction k with
  | zero => intro _ _; simp [forFinAux]
  | succ k ih =>
    intro hk init
    simp only [forFinAux, FreeM.countQueries_bind, cost_rStep]
    have h1 := ih (Nat.le_of_succ_le hk) init
    have h2 := hf ⟨k, hk⟩
      ((forFinAux n f k (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp))
    have hmul : (k + 1) * (B + 1) = k * (B + 1) + (B + 1) := by ring
    omega

theorem cost_forFinM_le {α : Type} {n : ℕ} {init : α} {f : Fin n → α → RealM ℝ Q α} {B : ℕ}
    (hf : ∀ i a, (f i a).countQueries (RealOp.honest inp) ≤ B) :
    (forFinM n init f).countQueries (RealOp.honest inp) ≤ n * (B + 1) :=
  cost_forFinAux_le inp hf n le_rfl init

theorem eval_forFinAux_inv {α : Type} {n : ℕ} {f : Fin n → α → RealM ℝ Q α}
    (P : ℕ → α → Prop)
    (hstep : ∀ (i : Fin n) a, P i.val a → P (i.val + 1) ((f i a).eval (RealOp.honest inp))) :
    ∀ k (hk : k ≤ n) (init : α), P 0 init →
      P k ((forFinAux n f k hk init).eval (RealOp.honest inp)) := by
  intro k
  induction k with
  | zero => intro _ init h0; simpa [forFinAux] using h0
  | succ k ih =>
    intro hk init h0
    simp only [forFinAux, FreeM.eval_bind]
    exact hstep ⟨k, hk⟩ _ (ih (Nat.le_of_succ_le hk) init h0)

theorem eval_forFinM_inv {α : Type} {n : ℕ} {init : α} {f : Fin n → α → RealM ℝ Q α}
    (P : ℕ → α → Prop) (h0 : P 0 init)
    (hstep : ∀ (i : Fin n) a, P i.val a → P (i.val + 1) ((f i a).eval (RealOp.honest inp))) :
    P n ((forFinM n init f).eval (RealOp.honest inp)) :=
  eval_forFinAux_inv inp P hstep n le_rfl init h0

end PrimitiveLemmas

/-! ### Counted `O(n log n)` Merge Sort in `RealM` -/

section MergeSort

variable {R Q α : Type}

/-- Counted merge of two sorted key-value lists. -/
def mergeM : List (α × R) → List (α × R) → RealM R Q (List (α × R))
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys => do
    let le ← rLe x.2 y.2
    if le then
      let rest ← mergeM xs (y :: ys)
      pure (x :: rest)
    else
      let rest ← mergeM (x :: xs) ys
      pure (y :: rest)

/-- Split a list into two alternating halves of sizes `⌈n/2⌉` and `⌊n/2⌋`. -/
def splitHalves : List (α × R) → List (α × R) × List (α × R)
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (l, r) := splitHalves rest
    (x :: l, y :: r)

theorem splitHalves_length (xs : List (α × R)) :
    (splitHalves xs).1.length = (xs.length + 1) / 2 ∧
    (splitHalves xs).2.length = xs.length / 2 := by
  match xs with
  | [] => simp [splitHalves]
  | [x] => simp [splitHalves]
  | x :: y :: rest =>
    have ih := splitHalves_length rest
    simp only [splitHalves, List.length_cons]
    constructor <;> omega

theorem splitHalves_perm (xs : List (α × R)) :
    ((splitHalves xs).1 ++ (splitHalves xs).2).Perm xs := by
  match xs with
  | [] => simp [splitHalves]
  | [x] => simp [splitHalves]
  | x :: y :: rest =>
    have ih := splitHalves_perm rest
    simp only [splitHalves, List.cons_append]
    have h1 : (x :: ((splitHalves rest).1 ++ y :: (splitHalves rest).2)).Perm
        (x :: y :: ((splitHalves rest).1 ++ (splitHalves rest).2)) :=
      List.Perm.cons x List.perm_middle
    exact h1.trans (List.Perm.cons x (List.Perm.cons y ih))

/-- Counted merge sort with fuel `fuel` (use `fuel = xs.length`). -/
def mergeSortAux : ℕ → List (α × R) → RealM R Q (List (α × R))
  | 0, xs => pure xs
  | _ + 1, [] => pure []
  | _ + 1, [x] => pure [x]
  | fuel + 1, xs => do
    let _ ← rStep
    let (l, r) := splitHalves xs
    let sl ← mergeSortAux fuel l
    let sr ← mergeSortAux fuel r
    mergeM sl sr

/-- Deterministic `O(n log n)` merge sort on key-value lists in `RealM`. -/
def mergeSortM (xs : List (α × R)) : RealM R Q (List (α × R)) :=
  mergeSortAux xs.length xs

end MergeSort

section MergeSortProofs

variable {Q α : Type} (inp : Q → ℝ)

private theorem mergeM_perm (xs ys : List (α × ℝ)) :
    ((mergeM (Q := Q) xs ys).eval (RealOp.honest inp)).Perm (xs ++ ys) := by
  match xs, ys with
  | [], ys => simp [mergeM]
  | x :: xs, [] => simp [mergeM]
  | x :: xs, y :: ys =>
    classical
    simp only [mergeM, FreeM.eval_bind, eval_rLe]
    by_cases h : x.2 ≤ y.2
    · simp only [h, decide_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
      exact (mergeM_perm xs (y :: ys)).cons x
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
      exact ((mergeM_perm (x :: xs) ys).cons y).trans List.perm_middle.symm

private theorem mergeM_sorted {xs ys : List (α × ℝ)}
    (hxs : xs.Pairwise fun a b ↦ a.2 ≤ b.2) (hys : ys.Pairwise fun a b ↦ a.2 ≤ b.2) :
    ((mergeM (Q := Q) xs ys).eval (RealOp.honest inp)).Pairwise fun a b ↦ a.2 ≤ b.2 := by
  match xs, ys with
  | [], ys => simpa [mergeM] using hys
  | x :: xs, [] => simpa [mergeM] using hxs
  | x :: xs, y :: ys =>
    classical
    simp only [mergeM, FreeM.eval_bind, eval_rLe]
    rw [List.pairwise_cons] at hxs hys
    by_cases h : x.2 ≤ y.2
    · simp only [h, decide_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, mergeM_sorted hxs.2 (List.pairwise_cons.mpr hys)⟩
      have hmem := (mergeM_perm inp xs (y :: ys)).subset hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hx | rfl | hy
      · exact hxs.1 z hx
      · exact h
      · exact h.trans (hys.1 z hy)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure,
        List.pairwise_cons]
      have hyx : y.2 ≤ x.2 := le_of_not_ge h
      refine ⟨fun z hz ↦ ?_, mergeM_sorted (List.pairwise_cons.mpr hxs) hys.2⟩
      have hmem := (mergeM_perm inp (x :: xs) ys).subset hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (rfl | hx) | hy
      · exact hyx
      · exact hyx.trans (hxs.1 z hx)
      · exact hys.1 z hy

private theorem mergeM_cost (xs ys : List (α × ℝ)) :
    (mergeM (Q := Q) xs ys).countQueries (RealOp.honest inp) ≤ xs.length + ys.length := by
  match xs, ys with
  | [], ys => simp [mergeM]
  | x :: xs, [] => simp [mergeM]
  | x :: xs, y :: ys =>
    classical
    simp only [mergeM, FreeM.countQueries_bind, cost_rLe, eval_rLe]
    split_ifs
    · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      have ih := mergeM_cost xs (y :: ys)
      simp only [List.length_cons] at ih ⊢; omega
    · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      have ih := mergeM_cost (x :: xs) ys
      simp only [List.length_cons] at ih ⊢; omega

private theorem mergeSortAux_perm : ∀ fuel (xs : List (α × ℝ)),
    ((mergeSortAux (Q := Q) fuel xs).eval (RealOp.honest inp)).Perm xs
  | 0, xs => by simp [mergeSortAux]
  | _ + 1, [] => by simp [mergeSortAux]
  | _ + 1, [x] => by simp [mergeSortAux]
  | fuel + 1, x :: y :: rest => by
    simp only [mergeSortAux, FreeM.eval_bind]
    have h1 := mergeM_perm inp
      ((mergeSortAux (Q := Q) fuel (splitHalves (x :: y :: rest)).1).eval (RealOp.honest inp))
      ((mergeSortAux (Q := Q) fuel (splitHalves (x :: y :: rest)).2).eval (RealOp.honest inp))
    have h2 := (mergeSortAux_perm fuel (splitHalves (x :: y :: rest)).1).append
      (mergeSortAux_perm fuel (splitHalves (x :: y :: rest)).2)
    exact (h1.trans h2).trans (splitHalves_perm (x :: y :: rest))

private theorem mergeSortAux_sorted : ∀ fuel (xs : List (α × ℝ)),
    xs.length ≤ fuel →
    ((mergeSortAux (Q := Q) fuel xs).eval (RealOp.honest inp)).Pairwise fun a b ↦ a.2 ≤ b.2
  | 0, xs, hlen => by
    have : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst this; simp [mergeSortAux]
  | _ + 1, [], _ => by simp [mergeSortAux]
  | _ + 1, [x], _ => by simp [mergeSortAux]
  | fuel + 1, x :: y :: rest, hlen => by
    simp only [mergeSortAux, FreeM.eval_bind]
    have hsp := splitHalves_length (x :: y :: rest)
    simp only [List.length_cons] at hlen hsp
    exact mergeM_sorted inp
      (mergeSortAux_sorted fuel _ (by omega))
      (mergeSortAux_sorted fuel _ (by omega))

private theorem clog2_half_add_one (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 ((n + 1) / 2) + 1 ≤ Nat.clog 2 n := by
  have h1 : (n + 1) / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by
    have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have hsub : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [hsub]
      rw [pow_succ, mul_comm]
    omega
  have h2 : Nat.clog 2 ((n + 1) / 2) ≤ Nat.clog 2 n - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr h1
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  omega

private theorem mergeSortAux_cost : ∀ fuel (xs : List (α × ℝ)),
    (mergeSortAux (Q := Q) fuel xs).countQueries (RealOp.honest inp) ≤
      2 * xs.length * Nat.clog 2 xs.length
  | 0, xs => by simp [mergeSortAux]
  | _ + 1, [] => by simp [mergeSortAux]
  | _ + 1, [x] => by simp [mergeSortAux]
  | fuel + 1, x :: y :: rest => by
    simp only [mergeSortAux, FreeM.countQueries_bind, cost_rStep]
    set xs := x :: y :: rest
    have hsp := splitHalves_length xs
    have hn : 2 ≤ xs.length := by simp [xs]
    have hcl1 := clog2_half_add_one xs.length hn
    have hcl2 : Nat.clog 2 (xs.length / 2) ≤ Nat.clog 2 ((xs.length + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hc1 := mergeSortAux_cost fuel (splitHalves xs).1
    have hc2 := mergeSortAux_cost fuel (splitHalves xs).2
    have hm := mergeM_cost inp
      ((mergeSortAux (Q := Q) fuel (splitHalves xs).1).eval (RealOp.honest inp))
      ((mergeSortAux (Q := Q) fuel (splitHalves xs).2).eval (RealOp.honest inp))
    have hlen1 : ((mergeSortAux (Q := Q) fuel (splitHalves xs).1).eval
        (RealOp.honest inp)).length = (splitHalves xs).1.length :=
      (mergeSortAux_perm inp fuel _).length_eq
    have hlen2 : ((mergeSortAux (Q := Q) fuel (splitHalves xs).2).eval
        (RealOp.honest inp)).length = (splitHalves xs).2.length :=
      (mergeSortAux_perm inp fuel _).length_eq
    rw [hlen1, hlen2, hsp.1, hsp.2] at hm
    rw [hsp.1, Nat.mul_assoc] at hc1
    rw [hsp.2, Nat.mul_assoc] at hc2
    have hmul1 : (xs.length + 1) / 2 * Nat.clog 2 ((xs.length + 1) / 2) +
        xs.length / 2 * Nat.clog 2 (xs.length / 2) ≤
        xs.length * (Nat.clog 2 xs.length - 1) := by
      have ha : Nat.clog 2 ((xs.length + 1) / 2) ≤ Nat.clog 2 xs.length - 1 := by omega
      have hb : Nat.clog 2 (xs.length / 2) ≤ Nat.clog 2 xs.length - 1 := by omega
      have h1 := Nat.mul_le_mul_left ((xs.length + 1) / 2) ha
      have h2 := Nat.mul_le_mul_left (xs.length / 2) hb
      have hsum : (xs.length + 1) / 2 + xs.length / 2 = xs.length := by omega
      calc
        (xs.length + 1) / 2 * Nat.clog 2 ((xs.length + 1) / 2) +
            xs.length / 2 * Nat.clog 2 (xs.length / 2)
            ≤ (xs.length + 1) / 2 * (Nat.clog 2 xs.length - 1) +
              xs.length / 2 * (Nat.clog 2 xs.length - 1) := Nat.add_le_add h1 h2
        _ = ((xs.length + 1) / 2 + xs.length / 2) * (Nat.clog 2 xs.length - 1) := by ring
        _ = xs.length * (Nat.clog 2 xs.length - 1) := by rw [hsum]
    have hclog_pos : 1 ≤ Nat.clog 2 xs.length := Nat.clog_pos (by norm_num) (by omega)
    have htot : 2 * (xs.length * (Nat.clog 2 xs.length - 1)) + 2 * xs.length =
        2 * xs.length * Nat.clog 2 xs.length := by
      have : Nat.clog 2 xs.length = (Nat.clog 2 xs.length - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    omega

theorem mergeSortM_perm (xs : List (α × ℝ)) :
    ((mergeSortM (Q := Q) xs).eval (RealOp.honest inp)).Perm xs :=
  mergeSortAux_perm inp xs.length xs

theorem mergeSortM_sorted (xs : List (α × ℝ)) :
    ((mergeSortM (Q := Q) xs).eval (RealOp.honest inp)).Pairwise fun a b ↦ a.2 ≤ b.2 :=
  mergeSortAux_sorted inp xs.length xs le_rfl

theorem mergeSortM_cost (xs : List (α × ℝ)) :
    (mergeSortM (Q := Q) xs).countQueries (RealOp.honest inp) ≤
      2 * xs.length * Nat.clog 2 xs.length :=
  mergeSortAux_cost inp xs.length xs

end MergeSortProofs

/-! ### Deterministic `O(n)` BFPRT Selection (`selectM`) in `RealM` -/

section LinearSelect

variable {R Q α : Type}

/-- Group a list into chunks of size `5` (final chunk has size `1..5`). -/
def chunks5 : List (α × R) → List (List (α × R))
  | [] => []
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: chunks5 rest
  | xs => [xs]

theorem chunks5_length (xs : List (α × R)) : (chunks5 xs).length = (xs.length + 4) / 5 := by
  match xs with
  | [] => simp [chunks5]
  | [_] => simp [chunks5]
  | [_, _] => simp [chunks5]
  | [_, _, _] => simp [chunks5]
  | [_, _, _, _] => simp [chunks5]
  | _ :: _ :: _ :: _ :: _ :: rest =>
    have ih := chunks5_length rest
    simp only [chunks5, List.length_cons]
    omega

theorem chunks5_flatten (xs : List (α × R)) : (chunks5 xs).flatten = xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | a :: b :: c :: d :: e :: rest =>
    simp [chunks5, chunks5_flatten rest]

theorem chunks5_mem_length_le {xs : List (α × R)} {g : List (α × R)} (hg : g ∈ chunks5 xs) :
    1 ≤ g.length ∧ g.length ≤ 5 := by
  match xs with
  | [] => simp [chunks5] at hg
  | [_] => simp only [chunks5, List.mem_singleton] at hg; subst hg; simp
  | [_, _] => simp only [chunks5, List.mem_singleton] at hg; subst hg; simp
  | [_, _, _] => simp only [chunks5, List.mem_singleton] at hg; subst hg; simp
  | [_, _, _, _] => simp only [chunks5, List.mem_singleton] at hg; subst hg; simp
  | a :: b :: c :: d :: e :: rest =>
    simp only [chunks5, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · simp
    · exact chunks5_mem_length_le hg'

/-- Compute the median of each chunk using `mergeSortM`. -/
def groupMediansM : List (List (α × R)) → RealM R Q (List (α × R))
  | [] => pure []
  | g :: gs => do
    let sg ← mergeSortM g
    let rest ← groupMediansM gs
    match sg[sg.length / 2]? with
    | some m => pure (m :: rest)
    | none => pure rest

/-- Three-way partition of `xs` around pivot key `p`: `(lt, eq, gt)`. -/
def partition3M (p : R) :
    List (α × R) → RealM R Q (List (α × R) × List (α × R) × List (α × R))
  | [] => pure ([], [], [])
  | x :: xs => do
    let isLt ← rLt x.2 p
    let (l, e, g) ← partition3M p xs
    if isLt then
      pure (x :: l, e, g)
    else
      let isGt ← rLt p x.2
      if isGt then pure (l, e, x :: g)
      else pure (l, x :: e, g)

/-- Counted deterministic BFPRT selection returning the `k`-th smallest element (0-indexed) of a
nonempty list `xs` (with fallback `default` if `xs = []` or fuel exhausted). -/
def selectAux (default : α × R) : ℕ → List (α × R) → ℕ → RealM R Q (α × R)
  | 0, _, _ => pure default
  | fuel + 1, xs, k => do
    let _ ← rStep
    if xs.length ≤ 120 then
      let s ← mergeSortM xs
      pure (s.getD k default)
    else
      let meds ← groupMediansM (chunks5 xs)
      let piv ← selectAux default fuel meds (meds.length / 2)
      let (lt, eq, gt) ← partition3M piv.2 xs
      if k < lt.length then
        selectAux default fuel lt k
      else if k < lt.length + eq.length then
        pure piv
      else
        selectAux default fuel gt (k - lt.length - eq.length)

/-- Deterministic linear-time selection of the `k`-th smallest element (`0 ≤ k < xs.length`). -/
def selectM (default : α × R) (xs : List (α × R)) (k : ℕ) : RealM R Q (α × R) :=
  selectAux default xs.length xs k

end LinearSelect

section LinearSelectProofs

variable {Q α : Type} (inp : Q → ℝ)

private noncomputable def decLt (a b : ℝ) : Bool :=
  decide (a < b)

private noncomputable def decLe (a b : ℝ) : Bool :=
  decide (a ≤ b)

private noncomputable def decEq (a b : ℝ) : Bool :=
  decide (a = b)

private theorem decLt_eq_true (a b : ℝ) : decLt a b = true ↔ a < b := by
  classical simp [decLt]

private theorem decLe_eq_true (a b : ℝ) : decLe a b = true ↔ a ≤ b := by
  classical simp [decLe]

private theorem decEq_eq_true (a b : ℝ) : decEq a b = true ↔ a = b := by
  classical simp [decEq]

private theorem list_length_filter_add_not {β : Type} (l : List β) (p : β → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem list_length_filter_mono {β : Type} (l : List β) {p q : β → Bool}
    (h : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    cases hp : p x
    · cases q x <;> simp <;> omega
    · simp [h x hp]; omega

private theorem list_length_filter_disj_union {β : Type} (l : List β) {p q r : β → Bool}
    (h : ∀ x, r x = true ↔ (p x = true ∨ q x = true))
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    (l.filter r).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · have hr : r x = false := by
        cases hrx : r x
        · rfl
        · rcases (h x).mp hrx with h1 | h2 <;> simp_all
      simp [hr, ih]
    · have hr : r x = true := (h x).mpr (Or.inr hq)
      simp [hr, ih]; omega
    · have hr : r x = true := (h x).mpr (Or.inl hp)
      simp [hr, ih]; omega
    · exact (hdisj x ⟨hp, hq⟩).elim

private theorem partition3M_eval (p : ℝ) (xs : List (α × ℝ)) :
    (partition3M (Q := Q) p xs).eval (RealOp.honest inp) =
      (xs.filter (fun x ↦ decLt x.2 p),
       xs.filter (fun x ↦ decEq x.2 p),
       xs.filter (fun x ↦ decLt p x.2)) := by
  classical
  induction xs with
  | nil => simp [partition3M]
  | cons x xs ih =>
    simp only [partition3M, FreeM.eval_bind, eval_rLt, ih, List.filter_cons]
    by_cases h1 : x.2 < p
    · have hne : x.2 ≠ p := ne_of_lt h1
      have hng : ¬ p < x.2 := not_lt.mpr h1.le
      simp [h1, hne, hng, decLt, decEq]
    · by_cases h2 : p < x.2
      · have hne : x.2 ≠ p := ne_of_gt h2
        simp [h1, h2, hne, decLt, decEq]
      · have heq : x.2 = p := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp [heq, decLt, decEq]

private theorem partition3M_cost (p : ℝ) (xs : List (α × ℝ)) :
    (partition3M (Q := Q) p xs).countQueries (RealOp.honest inp) ≤ 2 * xs.length := by
  classical
  induction xs with
  | nil => simp [partition3M]
  | cons x xs ih =>
    simp only [partition3M, FreeM.countQueries_bind, cost_rLt, eval_rLt, List.length_cons]
    split_ifs
    · simp only [FreeM.countQueries_pure, add_zero]; omega
    · simp only [FreeM.countQueries_bind, cost_rLt, eval_rLt]
      split_ifs <;> (simp only [FreeM.countQueries_pure, add_zero]; omega)

private theorem groupMediansM_cost (gs : List (List (α × ℝ)))
    (hgs : ∀ g ∈ gs, g.length ≤ 5) :
    (groupMediansM (Q := Q) gs).countQueries (RealOp.honest inp) ≤ 30 * gs.length := by
  induction gs with
  | nil => simp [groupMediansM]
  | cons g gs ih =>
    simp only [groupMediansM, FreeM.countQueries_bind, List.length_cons]
    have hg : g.length ≤ 5 := hgs g (List.mem_cons_self ..)
    have hsort := mergeSortM_cost inp g
    rw [Nat.mul_assoc] at hsort
    have hclog : Nat.clog 2 g.length ≤ 3 :=
      (Nat.clog_mono_right 2 hg).trans (by decide)
    have hmul : g.length * Nat.clog 2 g.length ≤ 5 * 3 := Nat.mul_le_mul hg hclog
    have hrest := ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    cases h : ((mergeSortM (Q := Q) g).eval (RealOp.honest inp))[
        ((mergeSortM (Q := Q) g).eval (RealOp.honest inp)).length / 2]? <;>
      (simp only [FreeM.countQueries_pure, add_zero]; omega)

private theorem groupMediansM_spec (gs : List (List (α × ℝ)))
    (hne : ∀ g ∈ gs, 1 ≤ g.length) :
    ∃ hlen : ((groupMediansM (Q := Q) gs).eval (RealOp.honest inp)).length = gs.length,
    ∀ i (hi : i < gs.length),
      let g := gs[i]
      let m := ((groupMediansM (Q := Q) gs).eval (RealOp.honest inp))[i]'(hlen.symm ▸ hi)
      m ∈ g ∧
      g.length / 2 + 1 ≤ (g.filter fun x ↦ decLe x.2 m.2).length ∧
      (g.length + 1) / 2 ≤ (g.filter fun x ↦ decLe m.2 x.2).length := by
  classical
  induction gs with
  | nil => exact ⟨by simp [groupMediansM], fun i hi ↦ by simp at hi⟩
  | cons g gs ih =>
    have hg1 : 1 ≤ g.length := hne g (List.mem_cons_self ..)
    obtain ⟨ih_len, ih_spec⟩ := ih fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg')
    set sg := (mergeSortM (Q := Q) g).eval (RealOp.honest inp)
    have hperm : sg.Perm g := mergeSortM_perm inp g
    have hsort : sg.Pairwise fun a b ↦ a.2 ≤ b.2 := mergeSortM_sorted inp g
    have hlen : sg.length = g.length := hperm.length_eq
    have hmid : sg.length / 2 < sg.length := by omega
    have hsome : sg[sg.length / 2]? = some (sg[sg.length / 2]'hmid) := List.getElem?_eq_getElem hmid
    have heval : (groupMediansM (Q := Q) (g :: gs)).eval (RealOp.honest inp) =
        (sg[sg.length / 2]'hmid) :: (groupMediansM (Q := Q) gs).eval (RealOp.honest inp) := by
      simp [groupMediansM, sg, hsome]
    refine ⟨by rw [heval, List.length_cons, ih_len, List.length_cons], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      have hm_eq : ((groupMediansM (Q := Q) (g :: gs)).eval (RealOp.honest inp))[0]'(by
          rw [heval, List.length_cons]; exact Nat.zero_lt_succ _) = sg[sg.length / 2]'hmid := by
        simp [heval]
      simp only [List.getElem_cons_zero, hm_eq]
      set m := sg[sg.length / 2]'hmid
      have hm_mem : m ∈ g := hperm.subset (List.getElem_mem hmid)
      have hpw_le : ∀ j (hj : j < sg.length), j ≤ sg.length / 2 → (sg[j]'hj).2 ≤ m.2 := by
        intro j hj hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort j (sg.length / 2) hj hmid hlt
      have hpw_ge : ∀ j (hj : j < sg.length), sg.length / 2 ≤ j → m.2 ≤ (sg[j]'hj).2 := by
        intro j hj hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort (sg.length / 2) j hmid hj hlt
      have hcnt_le : sg.length / 2 + 1 ≤ (sg.filter fun x ↦ decLe x.2 m.2).length := by
        have htake : (sg.take (sg.length / 2 + 1)).filter (fun x ↦ decLe x.2 m.2) =
            sg.take (sg.length / 2 + 1) := by
          rw [List.filter_eq_self]
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          have hj1 : j < sg.length / 2 + 1 := by simp at hj; omega
          have hj2 : j < sg.length := by omega
          rw [List.getElem_take, decLe_eq_true]
          exact hpw_le j hj2 (by omega)
        have hsub : sg = sg.take (sg.length / 2 + 1) ++ sg.drop (sg.length / 2 + 1) :=
          (List.take_append_drop _ _).symm
        calc
          sg.length / 2 + 1 = (sg.take (sg.length / 2 + 1)).length := by
            rw [List.length_take]; omega
          _ = ((sg.take (sg.length / 2 + 1)).filter (fun x ↦ decLe x.2 m.2)).length := by
            rw [htake]
          _ ≤ (sg.filter (fun x ↦ decLe x.2 m.2)).length := by
            conv_rhs => rw [hsub, List.filter_append, List.length_append]
            omega
      have hcnt_ge : (sg.length + 1) / 2 ≤ (sg.filter fun x ↦ decLe m.2 x.2).length := by
        have hdrop : (sg.drop (sg.length / 2)).filter (fun x ↦ decLe m.2 x.2) =
            sg.drop (sg.length / 2) := by
          rw [List.filter_eq_self]
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          rw [List.getElem_drop, decLe_eq_true]
          exact hpw_ge (sg.length / 2 + j) (by simp at hj; omega) (by omega)
        have hsub : sg = sg.take (sg.length / 2) ++ sg.drop (sg.length / 2) :=
          (List.take_append_drop _ _).symm
        calc
          (sg.length + 1) / 2 = (sg.drop (sg.length / 2)).length := by
            rw [List.length_drop]; omega
          _ = ((sg.drop (sg.length / 2)).filter (fun x ↦ decLe m.2 x.2)).length := by
            rw [hdrop]
          _ ≤ (sg.filter (fun x ↦ decLe m.2 x.2)).length := by
            conv_rhs => rw [hsub, List.filter_append, List.length_append]
            omega
      have hperm_le : (sg.filter fun x ↦ decLe x.2 m.2).length =
          (g.filter fun x ↦ decLe x.2 m.2).length := (hperm.filter _).length_eq
      have hperm_ge : (sg.filter fun x ↦ decLe m.2 x.2).length =
          (g.filter fun x ↦ decLe m.2 x.2).length := (hperm.filter _).length_eq
      rw [← hlen, ← hperm_le, ← hperm_ge]
      exact ⟨hm_mem, hcnt_le, hcnt_ge⟩
    | succ j =>
      have hj : j < gs.length := Nat.lt_of_succ_lt_succ hi
      have hm_eq : ((groupMediansM (Q := Q) (g :: gs)).eval (RealOp.honest inp))[j + 1]'(by
          rw [heval, List.length_cons, ih_len]; exact hi) =
          ((groupMediansM (Q := Q) gs).eval (RealOp.honest inp))[j]'(ih_len.symm ▸ hj) := by
        simp [heval]
      simp only [List.getElem_cons_succ, hm_eq]
      exact ih_spec j hj

/-- A pivot `piv` satisfies the order-statistic specification of rank `k` in `xs` if `piv ∈ xs`,
at most `k` elements are strictly smaller than `piv`, and at least `k + 1` elements are `≤ piv`. -/
def IsOrderStat (xs : List (α × ℝ)) (k : ℕ) (piv : α × ℝ) : Prop :=
  piv ∈ xs ∧
  (xs.filter fun x ↦ decLt x.2 piv.2).length ≤ k ∧
  k < (xs.filter fun x ↦ decLe x.2 piv.2).length

private theorem count_filter_flatten (gs : List (List (α × ℝ))) (p : α × ℝ → Bool) :
    (gs.flatten.filter p).length = (gs.map fun g ↦ (g.filter p).length).sum := by
  induction gs with
  | nil => simp
  | cons g gs _ => simp [List.filter_append, Function.comp_def]

private theorem sum_ge_of_subset_indices {gs : List (List (α × ℝ))} {f : List (α × ℝ) → ℕ}
    {P : ℕ → Prop} [DecidablePred P] {c : ℕ}
    (hge : ∀ i (hi : i < gs.length), P i → c ≤ f (gs[i]'hi)) :
    c * ((List.range gs.length).filter (fun i ↦ decide (P i))).length ≤ (gs.map f).sum := by
  induction gs generalizing P with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hrange : List.range (gs.length + 1) = 0 :: (List.range gs.length).map Nat.succ := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.filter_cons]
    have hshift :
        (((List.range gs.length).map Nat.succ).filter fun i ↦ decide (P i)).length =
          ((List.range gs.length).filter fun i ↦ decide (P (i + 1))).length := by
      rw [List.filter_map, List.length_map]
      rfl
    have ih' := ih (P := fun i ↦ P (i + 1)) fun i hi hp ↦ hge (i + 1) (Nat.succ_lt_succ hi) hp
    by_cases h0 : P 0
    · simp only [h0, decide_true, ↓reduceIte, List.length_cons, hshift]
      have hg0 := hge 0 (Nat.zero_lt_succ _) h0
      dsimp only [List.getElem_cons_zero] at hg0
      have hmul : c * (((List.range gs.length).filter fun i ↦ decide (P (i + 1))).length + 1) =
          c + c * ((List.range gs.length).filter fun i ↦ decide (P (i + 1))).length := by ring
      omega
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, hshift]
      omega

private theorem bfprt_partition_bounds {xs : List (α × ℝ)} (h25 : 25 < xs.length)
    {piv : α × ℝ}
    (hmed : IsOrderStat ((groupMediansM (Q := Q) (chunks5 xs)).eval (RealOp.honest inp))
      (((groupMediansM (Q := Q) (chunks5 xs)).eval (RealOp.honest inp)).length / 2) piv) :
    (xs.filter fun x ↦ decLt x.2 piv.2).length ≤ 7 * xs.length / 10 + 6 ∧
    (xs.filter fun x ↦ decLt piv.2 x.2).length ≤ 7 * xs.length / 10 + 6 := by
  classical
  set gs := chunks5 xs
  set meds := (groupMediansM (Q := Q) gs).eval (RealOp.honest inp)
  have hgs_len : gs.length = (xs.length + 4) / 5 := chunks5_length xs
  have hgs_flat : gs.flatten = xs := chunks5_flatten xs
  have hgs_bds : ∀ g ∈ gs, 1 ≤ g.length ∧ g.length ≤ 5 := fun g hg ↦ chunks5_mem_length_le hg
  obtain ⟨hmlen, hspec⟩ := groupMediansM_spec inp gs (fun g hg ↦ (hgs_bds g hg).1)
  change meds.length = gs.length at hmlen
  have hfull : ∀ i (hi : i < gs.length), i + 1 < gs.length → (gs[i]'hi).length = 5 :=
    hfull_rec xs
  have hcount_med_ge :
      gs.length - gs.length / 2 ≤
        ((List.range gs.length).filter fun i ↦
          if h : i < meds.length then decLe piv.2 (meds[i]'h).2 else false).length := by
    have hlt_le : (meds.filter fun m ↦ decLt m.2 piv.2).length ≤ meds.length / 2 := hmed.2.1
    have hcomp : (meds.filter fun m ↦ decLt m.2 piv.2).length +
        (meds.filter fun m ↦ decLe piv.2 m.2).length = meds.length := by
      have hnot : (fun m : α × ℝ ↦ !decLt m.2 piv.2) = fun m ↦ decLe piv.2 m.2 := by
        funext m; simp only [decLt, decLe]
        by_cases h : m.2 < piv.2
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      rw [← hnot]
      exact list_length_filter_add_not meds _
    have hbij : (meds.filter fun m ↦ decLe piv.2 m.2).length =
        ((List.range gs.length).filter fun i ↦
          if h : i < meds.length then decLe piv.2 (meds[i]'h).2 else false).length := by
      rw [← hmlen]
      have hmap : meds = (List.range meds.length).map (fun i ↦ meds.getD i piv) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          rw [List.getElem_map, List.getElem_range]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      conv_lhs => rw [hmap, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun i hi ↦ ?_
      have hilt : i < meds.length := List.mem_range.mp hi
      simp [hilt, List.getD_eq_getElem?_getD]
    rw [← hbij, ← hmlen]
    omega
  have hcount_med_le :
      gs.length / 2 + 1 ≤
        ((List.range gs.length).filter fun i ↦
          if h : i < meds.length then decLe (meds[i]'h).2 piv.2 else false).length := by
    have hle_gt : meds.length / 2 < (meds.filter fun m ↦ decLe m.2 piv.2).length := hmed.2.2
    have hbij : (meds.filter fun m ↦ decLe m.2 piv.2).length =
        ((List.range gs.length).filter fun i ↦
          if h : i < meds.length then decLe (meds[i]'h).2 piv.2 else false).length := by
      rw [← hmlen]
      have hmap : meds = (List.range meds.length).map (fun i ↦ meds.getD i piv) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          rw [List.getElem_map, List.getElem_range]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      conv_lhs => rw [hmap, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun i hi ↦ ?_
      have hilt : i < meds.length := List.mem_range.mp hi
      simp [hilt, List.getD_eq_getElem?_getD]
    rw [← hbij, ← hmlen]
    omega
  have hge_total : 3 * (gs.length - gs.length / 2 - 1) ≤
      (xs.filter fun x ↦ decLe piv.2 x.2).length := by
    rw [← hgs_flat, count_filter_flatten]
    have h1 := sum_ge_of_subset_indices (gs := gs)
      (f := fun g ↦ (g.filter fun x ↦ decLe piv.2 x.2).length)
      (P := fun i ↦ i + 1 < gs.length ∧
        ∃ h : i < meds.length, piv.2 ≤ (meds[i]'h).2) (c := 3) fun i hi ⟨hlast, hmi, hge⟩ ↦ by
      have hlen5 : (gs[i]'hi).length = 5 := hfull i hi hlast
      have hsp := (hspec i hi).2.2
      rw [hlen5] at hsp
      change 5 - 5 / 2 ≤ ((gs[i]'hi).filter fun x ↦ decLe (meds[i]'hmi).2 x.2).length at hsp
      have hmono : ((gs[i]'hi).filter fun x ↦ decLe (meds[i]'hmi).2 x.2).length ≤
          ((gs[i]'hi).filter fun x ↦ decLe piv.2 x.2).length :=
        list_length_filter_mono (gs[i]'hi) fun x hx ↦
          (decLe_eq_true _ _).mpr (hge.trans ((decLe_eq_true _ _).mp hx))
      omega
    have hidx_cnt : gs.length - gs.length / 2 - 1 ≤
        ((List.range gs.length).filter fun i ↦
          decide (i + 1 < gs.length ∧ ∃ h : i < meds.length, piv.2 ≤ (meds[i]'h).2)).length := by
      have hdiff :
          ((List.range gs.length).filter fun i ↦
            if h : i < meds.length then decLe piv.2 (meds[i]'h).2 else false).length ≤
          ((List.range gs.length).filter fun i ↦
            decide (i + 1 < gs.length ∧ ∃ h : i < meds.length, piv.2 ≤ (meds[i]'h).2)).length +
            1 := by
        have hlen_pos : 0 < gs.length := by omega
        have hsplit : List.range gs.length = List.range (gs.length - 1) ++ [gs.length - 1] := by
          have : gs.length = (gs.length - 1) + 1 := by omega
          conv_lhs => rw [this, List.range_succ]
        rw [hsplit, List.filter_append, List.filter_append, List.length_append, List.length_append]
        have heq_init :
            ((List.range (gs.length - 1)).filter fun i ↦
              if h : i < meds.length then decLe piv.2 (meds[i]'h).2 else false) =
            ((List.range (gs.length - 1)).filter fun i ↦
              decide (i + 1 < gs.length ∧ ∃ h : i < meds.length, piv.2 ≤ (meds[i]'h).2)) := by
          refine List.filter_congr fun i hi ↦ ?_
          have hilt : i < gs.length - 1 := List.mem_range.mp hi
          have hilt1 : i + 1 < gs.length := by omega
          have hmi : i < meds.length := by omega
          simp [hilt1, hmi, decLe]
        rw [heq_init]
        have hlast_le : (([gs.length - 1]).filter fun i ↦
            if h : i < meds.length then decLe piv.2 (meds[i]'h).2 else false).length ≤ 1 :=
          List.length_filter_le _ _
        omega
      omega
    exact (Nat.mul_le_mul_left 3 hidx_cnt).trans h1
  have hle_total : 3 * (gs.length / 2) ≤ (xs.filter fun x ↦ decLe x.2 piv.2).length := by
    rw [← hgs_flat, count_filter_flatten]
    have h1 := sum_ge_of_subset_indices (gs := gs)
      (f := fun g ↦ (g.filter fun x ↦ decLe x.2 piv.2).length)
      (P := fun i ↦ i + 1 < gs.length ∧
        ∃ h : i < meds.length, (meds[i]'h).2 ≤ piv.2) (c := 3) fun i hi ⟨hlast, hmi, hle⟩ ↦ by
      have hlen5 : (gs[i]'hi).length = 5 := hfull i hi hlast
      have hsp := (hspec i hi).2.1
      rw [hlen5] at hsp
      change 5 / 2 < ((gs[i]'hi).filter fun x ↦ decLe x.2 (meds[i]'hmi).2).length at hsp
      have hmono : ((gs[i]'hi).filter fun x ↦ decLe x.2 (meds[i]'hmi).2).length ≤
          ((gs[i]'hi).filter fun x ↦ decLe x.2 piv.2).length :=
        list_length_filter_mono (gs[i]'hi) fun x hx ↦
          (decLe_eq_true _ _).mpr (((decLe_eq_true _ _).mp hx).trans hle)
      omega
    have hidx_cnt : gs.length / 2 ≤
        ((List.range gs.length).filter fun i ↦
          decide (i + 1 < gs.length ∧ ∃ h : i < meds.length, (meds[i]'h).2 ≤ piv.2)).length := by
      have hdiff :
          ((List.range gs.length).filter fun i ↦
            if h : i < meds.length then decLe (meds[i]'h).2 piv.2 else false).length ≤
          ((List.range gs.length).filter fun i ↦
            decide (i + 1 < gs.length ∧ ∃ h : i < meds.length, (meds[i]'h).2 ≤ piv.2)).length +
            1 := by
        have hlen_pos : 0 < gs.length := by omega
        have hsplit : List.range gs.length = List.range (gs.length - 1) ++ [gs.length - 1] := by
          have : gs.length = (gs.length - 1) + 1 := by omega
          conv_lhs => rw [this, List.range_succ]
        rw [hsplit, List.filter_append, List.filter_append, List.length_append, List.length_append]
        have heq_init :
            ((List.range (gs.length - 1)).filter fun i ↦
              if h : i < meds.length then decLe (meds[i]'h).2 piv.2 else false) =
            ((List.range (gs.length - 1)).filter fun i ↦
              decide (i + 1 < gs.length ∧ ∃ h : i < meds.length, (meds[i]'h).2 ≤ piv.2)) := by
          refine List.filter_congr fun i hi ↦ ?_
          have hilt : i < gs.length - 1 := List.mem_range.mp hi
          have hilt1 : i + 1 < gs.length := by omega
          have hmi : i < meds.length := by omega
          simp [hilt1, hmi, decLe]
        rw [heq_init]
        have hlast_le : (([gs.length - 1]).filter fun i ↦
            if h : i < meds.length then decLe (meds[i]'h).2 piv.2 else false).length ≤ 1 :=
          List.length_filter_le _ _
        omega
      omega
    exact (Nat.mul_le_mul_left 3 hidx_cnt).trans h1
  have hcomp1 : (xs.filter fun x ↦ decLt x.2 piv.2).length +
      (xs.filter fun x ↦ decLe piv.2 x.2).length = xs.length := by
    have hnot : (fun x : α × ℝ ↦ !decLt x.2 piv.2) = fun x ↦ decLe piv.2 x.2 := by
      funext x; simp only [decLt, decLe]
      by_cases h : x.2 < piv.2
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [← hnot]; exact list_length_filter_add_not xs _
  have hcomp2 : (xs.filter fun x ↦ decLe x.2 piv.2).length +
      (xs.filter fun x ↦ decLt piv.2 x.2).length = xs.length := by
    have hnot : (fun x : α × ℝ ↦ !decLe x.2 piv.2) = fun x ↦ decLt piv.2 x.2 := by
      funext x; simp only [decLe, decLt]
      by_cases h : x.2 ≤ piv.2
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [← hnot]; exact list_length_filter_add_not xs _
  constructor <;> omega
where
  hfull_rec : ∀ (ys : List (α × ℝ)) (i : ℕ) (hi : i < (chunks5 ys).length),
      i + 1 < (chunks5 ys).length → ((chunks5 ys)[i]'hi).length = 5
    | [], _, hi, _ => by simp [chunks5] at hi
    | [_], _, _, hlt => by simp [chunks5] at hlt
    | [_, _], _, _, hlt => by simp [chunks5] at hlt
    | [_, _, _], _, _, hlt => by simp [chunks5] at hlt
    | [_, _, _, _], _, _, hlt => by simp [chunks5] at hlt
    | _ :: _ :: _ :: _ :: _ :: rest, 0, _, _ => by simp [chunks5]
    | _ :: _ :: _ :: _ :: _ :: rest, j + 1, hi, hlt => by
      simp only [chunks5, List.getElem_cons_succ]
      exact hfull_rec rest j (by simp [chunks5] at hi; omega) (by simp [chunks5] at hlt; omega)

private theorem selectAux_correct_and_cost (default : α × ℝ) :
    ∀ fuel (xs : List (α × ℝ)) (k : ℕ),
      xs.length ≤ fuel → k < xs.length →
      IsOrderStat xs k ((selectAux (Q := Q) default fuel xs k).eval (RealOp.honest inp)) ∧
      (selectAux (Q := Q) default fuel xs k).countQueries (RealOp.honest inp) ≤
        1000 * xs.length := by
  classical
  intro fuel
  induction fuel with
  | zero => intro xs k hlen hk; omega
  | succ fuel ih =>
    intro xs k hlen hk
    simp only [selectAux, FreeM.eval_bind, FreeM.countQueries_bind, cost_rStep]
    by_cases h120 : xs.length ≤ 120
    · simp only [h120, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero]
      set s := (mergeSortM (Q := Q) xs).eval (RealOp.honest inp)
      have hperm : s.Perm xs := mergeSortM_perm inp xs
      have hsort : s.Pairwise fun a b ↦ a.2 ≤ b.2 := mergeSortM_sorted inp xs
      have hslen : s.length = xs.length := hperm.length_eq
      have hks : k < s.length := hslen ▸ hk
      have hgetD : s.getD k default = s[k]'hks := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hks]
      rw [hgetD]
      constructor
      · refine ⟨hperm.subset (List.getElem_mem hks), ?_, ?_⟩
        · rw [← (hperm.filter _).length_eq]
          set sk := (s[k]'hks).2
          have hdrop : (s.drop k).filter (fun x ↦ decLt x.2 sk) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            rw [List.getElem_drop]
            have hge : sk ≤ (s[k + j]'(by simp at hj; omega)).2 := by
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · exact le_rfl
              · exact List.pairwise_iff_getElem.mp hsort k (k + j) hks (by simp at hj; omega)
                  (by omega)
            simp [decLt, not_lt.mpr hge]
          have hsp : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
          conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
          exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
        · rw [← (hperm.filter _).length_eq]
          set sk := (s[k]'hks).2
          have htake : (s.take (k + 1)).filter (fun x ↦ decLe x.2 sk) =
              s.take (k + 1) := by
            rw [List.filter_eq_self]
            intro x hx
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            have hj1 : j < k + 1 := by simp at hj; omega
            rw [List.getElem_take, decLe_eq_true]
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj1) with rfl | hlt
            · exact le_rfl
            · exact List.pairwise_iff_getElem.mp hsort j k (by omega) hks hlt
          have hsp : s = s.take (k + 1) ++ s.drop (k + 1) := (List.take_append_drop (k + 1) s).symm
          have h1 : k + 1 = ((s.take (k + 1)).filter fun x ↦ decLe x.2 sk).length := by
            rw [htake, List.length_take]; omega
          conv_rhs => rw [hsp, List.filter_append, List.length_append]
          omega
      · have hsort_cost := mergeSortM_cost inp xs
        rw [Nat.mul_assoc] at hsort_cost
        have hcl : Nat.clog 2 xs.length ≤ 7 :=
          (Nat.clog_mono_right 2 h120).trans (by decide)
        have hmul : xs.length * Nat.clog 2 xs.length ≤ xs.length * 7 :=
          Nat.mul_le_mul_left xs.length hcl
        omega
    · simp only [h120, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind]
      have hgt25 : 25 < xs.length := by omega
      set gs := chunks5 xs
      have hgs_len : gs.length = (xs.length + 4) / 5 := chunks5_length xs
      have hgs_bds : ∀ g ∈ gs, 1 ≤ g.length ∧ g.length ≤ 5 := fun g hg ↦ chunks5_mem_length_le hg
      set meds := (groupMediansM (Q := Q) gs).eval (RealOp.honest inp)
      obtain ⟨hmlen, hspec⟩ := groupMediansM_spec inp gs (fun g hg ↦ (hgs_bds g hg).1)
      change meds.length = gs.length at hmlen
      have hmeds_pos : 0 < meds.length := by omega
      have hmeds_fuel : meds.length ≤ fuel := by omega
      have ih_med := ih meds (meds.length / 2) hmeds_fuel (by omega)
      set piv := (selectAux (Q := Q) default fuel meds (meds.length / 2)).eval (RealOp.honest inp)
      have hpiv_mem : piv ∈ xs := by
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ih_med.1.1
        have hgi : i < gs.length := hmlen ▸ hi
        have hmem_g : piv ∈ gs[i]'hgi := heq ▸ (hspec i hgi).1
        rw [← chunks5_flatten xs]
        exact List.mem_flatten.mpr ⟨gs[i]'hgi, List.getElem_mem hgi, hmem_g⟩
      have hpart_eval := partition3M_eval inp piv.2 xs
      set lt := xs.filter fun x ↦ decLt x.2 piv.2
      set eq := xs.filter fun x ↦ decEq x.2 piv.2
      set gt := xs.filter fun x ↦ decLt piv.2 x.2
      have hle_eq : (xs.filter fun x ↦ decLe x.2 piv.2).length = lt.length + eq.length :=
        list_length_filter_disj_union xs
          (fun x ↦ by
            simp only [decLe_eq_true, decLt_eq_true, decEq_eq_true]
            exact le_iff_lt_or_eq)
          (fun x ⟨h1, h2⟩ ↦ by
            rw [decLt_eq_true] at h1; rw [decEq_eq_true] at h2; linarith)
      have htot_len : lt.length + eq.length + gt.length = xs.length := by
        have hcomp : (xs.filter fun x ↦ decLe x.2 piv.2).length + gt.length = xs.length := by
          have hnot : (fun x : α × ℝ ↦ !decLe x.2 piv.2) = fun x ↦ decLt piv.2 x.2 := by
            funext x; simp only [decLe, decLt]
            by_cases h : x.2 ≤ piv.2
            · simp [h, not_lt.mpr h]
            · simp [h, not_le.mp h]
          dsimp only [gt]
          rw [← hnot]; exact list_length_filter_add_not xs _
        omega
      have hbfprt := bfprt_partition_bounds inp hgt25 ih_med.1
      have hlt_bf : lt.length ≤ 7 * xs.length / 10 + 6 := hbfprt.1
      have hgt_bf : gt.length ≤ 7 * xs.length / 10 + 6 := hbfprt.2
      have hcost_meds := groupMediansM_cost inp gs (fun g hg ↦ (hgs_bds g hg).2)
      have hcost_part := partition3M_cost inp piv.2 xs
      have hlt_fuel : lt.length ≤ fuel := by omega
      have hgt_fuel : gt.length ≤ fuel := by omega
      rw [hpart_eval]
      dsimp only
      by_cases hk1 : k < lt.length
      · simp only [hk1, ↓reduceIte]
        have ih_lt := ih lt k hlt_fuel hk1
        constructor
        · obtain ⟨hmem_lt, hlt_lt, hle_lt⟩ := ih_lt.1
          set res := (selectAux (Q := Q) default fuel lt k).eval (RealOp.honest inp)
          have hres_lt : res.2 < piv.2 := (decLt_eq_true _ _).mp (List.mem_filter.mp hmem_lt).2
          have hflt1 : xs.filter (fun x ↦ decLt x.2 res.2) =
              lt.filter (fun x ↦ decLt x.2 res.2) := by
            dsimp only [lt]; rw [List.filter_filter]
            refine List.filter_congr fun x _ ↦ ?_
            simp only [decLt]
            by_cases h : x.2 < res.2
            · simp [h, h.trans hres_lt]
            · simp [h]
          have hflt2 : xs.filter (fun x ↦ decLe x.2 res.2) =
              lt.filter (fun x ↦ decLe x.2 res.2) := by
            dsimp only [lt]; rw [List.filter_filter]
            refine List.filter_congr fun x _ ↦ ?_
            simp only [decLe, decLt]
            by_cases h : x.2 ≤ res.2
            · simp [h, lt_of_le_of_lt h hres_lt]
            · simp [h]
          exact ⟨(List.mem_filter.mp hmem_lt).1, by rwa [hflt1], by rwa [hflt2]⟩
        · have hc_sub := ih_lt.2
          have hc_piv := ih_med.2
          omega
      · simp only [hk1, ↓reduceIte]
        by_cases hk2 : k < lt.length + eq.length
        · simp only [hk2, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure]
          constructor
          · exact ⟨hpiv_mem, by change lt.length ≤ k; omega, by rw [hle_eq]; omega⟩
          · have hc_piv := ih_med.2; omega
        · simp only [hk2, ↓reduceIte]
          have hk_gt : k - lt.length - eq.length < gt.length := by omega
          have ih_gt := ih gt (k - lt.length - eq.length) hgt_fuel hk_gt
          constructor
          · obtain ⟨hmem_gt, hlt_gt, hle_gt⟩ := ih_gt.1
            set res :=
              (selectAux (Q := Q) default fuel gt (k - lt.length - eq.length)).eval
                (RealOp.honest inp)
            have hres_gt : piv.2 < res.2 := (decLt_eq_true _ _).mp (List.mem_filter.mp hmem_gt).2
            have hcnt1 : (xs.filter fun x ↦ decLt x.2 res.2).length =
                lt.length + eq.length + (gt.filter fun x ↦ decLt x.2 res.2).length := by
              have hsplit : (xs.filter fun x ↦ decLt x.2 res.2).length =
                  (xs.filter fun x ↦ decLe x.2 piv.2).length +
                  (xs.filter fun x ↦ decLt piv.2 x.2 && decLt x.2 res.2).length :=
                list_length_filter_disj_union xs
                  (fun x ↦ by
                    simp only [Bool.and_eq_true, decLt_eq_true, decLe_eq_true]
                    constructor
                    · intro hx
                      rcases le_or_gt x.2 piv.2 with h1 | h1
                      · exact Or.inl h1
                      · exact Or.inr ⟨h1, hx⟩
                    · rintro (h1 | ⟨_, h2⟩)
                      · exact lt_of_le_of_lt h1 hres_gt
                      · exact h2)
                  (fun x ⟨h1, h2⟩ ↦ by
                    simp only [Bool.and_eq_true, decLt_eq_true, decLe_eq_true] at h1 h2
                    linarith)
              have hgt_flt : (gt.filter fun x ↦ decLt x.2 res.2) =
                  xs.filter (fun x ↦ decLt piv.2 x.2 && decLt x.2 res.2) := by
                dsimp only [gt]; rw [List.filter_filter]
                refine List.filter_congr fun x _ ↦ Bool.and_comm _ _
              rw [hgt_flt]; omega
            have hcnt2 : (xs.filter fun x ↦ decLe x.2 res.2).length =
                lt.length + eq.length + (gt.filter fun x ↦ decLe x.2 res.2).length := by
              have hsplit : (xs.filter fun x ↦ decLe x.2 res.2).length =
                  (xs.filter fun x ↦ decLe x.2 piv.2).length +
                  (xs.filter fun x ↦ decLt piv.2 x.2 && decLe x.2 res.2).length :=
                list_length_filter_disj_union xs
                  (fun x ↦ by
                    simp only [Bool.and_eq_true, decLt_eq_true, decLe_eq_true]
                    constructor
                    · intro hx
                      rcases le_or_gt x.2 piv.2 with h1 | h1
                      · exact Or.inl h1
                      · exact Or.inr ⟨h1, hx⟩
                    · rintro (h1 | ⟨_, h2⟩)
                      · exact h1.trans hres_gt.le
                      · exact h2)
                  (fun x ⟨h1, h2⟩ ↦ by
                    simp only [Bool.and_eq_true, decLt_eq_true, decLe_eq_true] at h1 h2
                    linarith)
              have hgt_flt : (gt.filter fun x ↦ decLe x.2 res.2) =
                  xs.filter (fun x ↦ decLt piv.2 x.2 && decLe x.2 res.2) := by
                dsimp only [gt]; rw [List.filter_filter]
                refine List.filter_congr fun x _ ↦ Bool.and_comm _ _
              rw [hgt_flt]; omega
            exact ⟨(List.mem_filter.mp hmem_gt).1, by omega, by omega⟩
          · have hc_sub := ih_gt.2
            have hc_piv := ih_med.2
            omega

/-- Membership accessor for `IsOrderStat`. -/
theorem isOrderStat_mem {xs : List (α × ℝ)} {k : ℕ} {piv : α × ℝ}
    (h : IsOrderStat xs k piv) : piv ∈ xs :=
  h.1

/-- Upper bound on the number of elements strictly smaller than an order statistic `piv`. -/
theorem isOrderStat_count_lt_le {xs : List (α × ℝ)} {k : ℕ} {piv : α × ℝ}
    (h : IsOrderStat xs k piv) (p : ℝ → Bool) (hp : ∀ t, p t = true ↔ t < piv.2) :
    (xs.filter fun x ↦ p x.2).length ≤ k := by
  have heq : (xs.filter fun x ↦ p x.2) = xs.filter (fun x ↦ decLt x.2 piv.2) :=
    List.filter_congr fun x _ ↦ by
      rw [Bool.eq_iff_iff, hp, decLt_eq_true]
  rw [heq]
  exact h.2.1

/-- Lower bound on the number of elements `≤ piv` for an order statistic `piv`. -/
theorem isOrderStat_lt_count_le {xs : List (α × ℝ)} {k : ℕ} {piv : α × ℝ}
    (h : IsOrderStat xs k piv) (p : ℝ → Bool) (hp : ∀ t, p t = true ↔ t ≤ piv.2) :
    k < (xs.filter fun x ↦ p x.2).length := by
  have heq : (xs.filter fun x ↦ p x.2) = xs.filter (fun x ↦ decLe x.2 piv.2) :=
    List.filter_congr fun x _ ↦ by
      rw [Bool.eq_iff_iff, hp, decLe_eq_true]
  rw [heq]
  exact h.2.2

/-- Correctness of deterministic BFPRT selection: returns an exact `k`-th order statistic. -/
theorem selectM_correct (default : α × ℝ) {xs : List (α × ℝ)} {k : ℕ} (hk : k < xs.length) :
    IsOrderStat xs k ((selectM (Q := Q) default xs k).eval (RealOp.honest inp)) :=
  (selectAux_correct_and_cost inp default xs.length xs k le_rfl hk).1

/-- Linear query/step complexity of deterministic BFPRT selection: `≤ 1000 * n`. -/
theorem selectM_cost (default : α × ℝ) {xs : List (α × ℝ)} {k : ℕ} (hk : k < xs.length) :
    (selectM (Q := Q) default xs k).countQueries (RealOp.honest inp) ≤ 1000 * xs.length :=
  (selectAux_correct_and_cost inp default xs.length xs k le_rfl hk).2

end LinearSelectProofs

end Papers.arxiv_1607_02184
