module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Angluin, Udi Boker, Dana Fisman,
   "Families of DFAs as Acceptors of $\omega$-Regular Languages", arXiv:1612.08154,
   https://arxiv.org/abs/1612.08154, DOI: https://doi.org/10.23638/LMCS-14(1:15)2018. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_08154.BooleanOps
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete FDFA Encodings and Theorem 1 (Zero-Space Complementation)

This file defines concrete finite FDFAs (`FinFDFA`), their injective binary table encoding
`encFinFDFA : FinFDFA ↪ List Bool`, reusable counter-program output combinators, and proves
the complexity half of Theorem 1 of Angluin, Boker, and Fisman (`arXiv:1612.08154`):

- **Theorem 1 (complexity, `main.tex:365-376`)**: Complementation (`FinFDFA.compl`) is computed by
  a 3-state finite-state transducer in linear time and literal zero work space (`fun _ => 0`),
  hence also in deterministic logarithmic space (`finFDFA_compl_zeroSpace`,
  `finFDFA_compl_logSpace`).

## Main definitions

- `Papers.arxiv_1612_08154.FinFDFA`: concrete finite FDFA over `Fin alpha`, `Fin n`, `Fin k`.
- `Papers.arxiv_1612_08154.encFinFDFA`: injective binary encoding of `FinFDFA`.
- `Papers.arxiv_1612_08154.FinFDFA.compl`: concrete complement of a `FinFDFA`.

## Main results

- `Papers.arxiv_1612_08154.finFDFA_compl_correct`: semantic correctness of `FinFDFA.compl`.
- `Papers.arxiv_1612_08154.finFDFA_compl_zeroSpace`: Theorem 1 (zero-space complementation).
- `Papers.arxiv_1612_08154.finFDFA_compl_logSpace`: logspace corollary for complementation.
-/

namespace Papers.arxiv_1612_08154

open Cslib Turing Turing.MultiTapeTM Turing.CounterProgram
open Turing.CounterProgram.Instr Turing.CounterProgram.Expr

public section

/-! ### Arithmetic and flat-table helpers -/

/-- Row-major product index bound: `i < m` and `j < n` imply `i * n + j < m * n`. -/
public theorem mul_add_lt_mul {i j m n : ℕ} (hi : i < m) (hj : j < n) :
    i * n + j < m * n := by
  have h1 := Nat.mul_le_mul_right n (Nat.le_sub_one_of_lt hi)
  have h2 : (m - 1) * n + n = m * n := by
    cases m with
    | zero => omega
    | succ r => simp [Nat.succ_mul]
  omega

/-- Length of a `flatMap` whose fibres all have constant length `m`. -/
public theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hlen a List.mem_cons_self,
      ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- Indexed lookup into a constant-fibre-length `flatMap`. -/
public theorem getElem?_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = m) {i j : ℕ} (hi : i < l.length) (hj : j < m) :
    (l.flatMap f)[i * m + j]? = (f (l[i]'hi))[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hlen a List.mem_cons_self]; exact hj)]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, show i * m + m + j = m + (i * m + j) by omega,
        List.getElem?_append_right (by rw [hlen a List.mem_cons_self]; omega),
        hlen a List.mem_cons_self, Nat.add_sub_cancel_left]
      exact ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) (by simpa using hi)

/-- Injectivity of unary `1^a 0 ++ u`. -/
public theorem replicate_true_false_inj {a b : ℕ} {u v : List Bool}
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-! ### Concrete finite FDFAs -/

/-- A concrete finite FDFA over alphabet `Fin alpha` with leading state space `Fin n` and uniform
progress state space `Fin k` (`alpha, n, k > 0`). -/
@[ext]
public structure FinFDFA : Type where
  /-- Alphabet size `|Σ| > 0`. -/
  alpha : ℕ
  /-- Number of leading states `n > 0`. -/
  n : ℕ
  /-- Number of progress states `k > 0`. -/
  k : ℕ
  /-- Positivity of alphabet size. -/
  halpha : 0 < alpha
  /-- Positivity of leading state count. -/
  hn : 0 < n
  /-- Positivity of progress state count. -/
  hk : 0 < k
  /-- Initial leading state. -/
  initQ : Fin n
  /-- Transition function of the leading automaton `Q`. -/
  trQ : Fin n → Fin alpha → Fin n
  /-- Initial state of each progress automaton `P_q`. -/
  initP : Fin n → Fin k
  /-- Transition function of each progress automaton `P_q`. -/
  trP : Fin n → Fin k → Fin alpha → Fin k
  /-- Accepting-state indicator of each progress automaton `P_q`. -/
  accP : Fin n → Fin k → Bool

namespace FinFDFA

/-- View a `FinFDFA` as an abstract `FDFA`. -/
@[expose] public def toFDFA (F : FinFDFA) :
    FDFA (Fin F.n) (fun _ => Fin F.k) (Fin F.alpha) where
  leading := { start := F.initQ, tr := F.trQ }
  progress q :=
    { start := F.initP q
      tr := F.trP q
      accept := { p | F.accP q p = true } }

/-- The FDFA size of `F.toFDFA` is `(F.n, F.k)`. -/
public theorem size_toFDFA (F : FinFDFA) : F.toFDFA.size = (F.n, F.k) := by
  rw [FDFA.size_eq]
  refine Prod.ext (by simp) ?_
  dsimp only
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => by simp
  · have hmem : (⟨0, F.hn⟩ : Fin F.n) ∈ Finset.univ := Finset.mem_univ _
    simpa using Finset.le_sup (f := fun _ : Fin F.n => Fintype.card (Fin F.k)) hmem

/-! ### Binary table encoding of `FinFDFA` -/

/-- Unary header `1^alpha 0 1^n 0 1^k 0`. -/
@[expose] public def headerBits (F : FinFDFA) : List Bool :=
  List.replicate F.alpha true ++ false ::
    (List.replicate F.n true ++ false :: (List.replicate F.k true ++ [false]))

/-- 1-hot bit-vector for `initQ` (length `F.n`). -/
@[expose] public def initQBits (F : FinFDFA) : List Bool :=
  List.ofFn fun j : Fin F.n => decide (F.initQ = j)

/-- Row-major 1-hot transition table for `trQ` (length `F.n * F.alpha * F.n`). -/
@[expose] public def trQBits (F : FinFDFA) : List Bool :=
  (List.finRange F.n).flatMap fun q =>
    (List.finRange F.alpha).flatMap fun a =>
      List.ofFn fun q' : Fin F.n => decide (F.trQ q a = q')

/-- Row-major 1-hot table for `initP` (length `F.n * F.k`). -/
@[expose] public def initPBits (F : FinFDFA) : List Bool :=
  (List.finRange F.n).flatMap fun q =>
    List.ofFn fun p : Fin F.k => decide (F.initP q = p)

/-- Row-major 1-hot transition table for `trP` (length `F.n * F.k * F.alpha * F.k`). -/
@[expose] public def trPBits (F : FinFDFA) : List Bool :=
  (List.finRange F.n).flatMap fun q =>
    (List.finRange F.k).flatMap fun p =>
      (List.finRange F.alpha).flatMap fun a =>
        List.ofFn fun p' : Fin F.k => decide (F.trP q p a = p')

/-- Structural part of `F` (everything except accepting states). -/
@[expose] public def structBits (F : FinFDFA) : List Bool :=
  F.headerBits ++ F.initQBits ++ F.trQBits ++ F.initPBits ++ F.trPBits

/-- Row-major accepting-state bit-vector for `accP` (length `F.n * F.k`). -/
@[expose] public def accPBits (F : FinFDFA) : List Bool :=
  (List.finRange F.n).flatMap fun q =>
    List.ofFn fun p : Fin F.k => F.accP q p

/-- Binary encoding of `F`: framed structural tables followed by raw accepting-state bits. -/
@[expose] public def encode (F : FinFDFA) : List Bool :=
  frame F.structBits ++ F.accPBits

/-- Offset of `initQBits` inside `structBits`. -/
@[expose] public def offInitQ (alpha n k : ℕ) : ℕ := alpha + n + k + 3

/-- Offset of `trQBits` inside `structBits`. -/
@[expose] public def offTrQ (alpha n k : ℕ) : ℕ := offInitQ alpha n k + n

/-- Offset of `initPBits` inside `structBits`. -/
@[expose] public def offInitP (alpha n k : ℕ) : ℕ := offTrQ alpha n k + n * alpha * n

/-- Offset of `trPBits` inside `structBits`. -/
@[expose] public def offTrP (alpha n k : ℕ) : ℕ := offInitP alpha n k + n * k

/-- Total length of `structBits` as a function of `(alpha, n, k)`. -/
@[expose] public def structLen (alpha n k : ℕ) : ℕ :=
  offTrP alpha n k + n * k * alpha * k

/-- Total length of `encode` as a function of `(alpha, n, k)`. -/
@[expose] public def encLen (alpha n k : ℕ) : ℕ :=
  2 * structLen alpha n k + 1 + n * k

/-! ### Length and lookup lemmas for `FinFDFA.encode` -/

/-- Length of `headerBits`. -/
public theorem length_headerBits (F : FinFDFA) :
    F.headerBits.length = F.alpha + F.n + F.k + 3 := by
  simp only [headerBits, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- Length of `initQBits`. -/
public theorem length_initQBits (F : FinFDFA) : F.initQBits.length = F.n := by
  simp [initQBits]

/-- Length of `trQBits`. -/
public theorem length_trQBits (F : FinFDFA) : F.trQBits.length = F.n * F.alpha * F.n := by
  rw [trQBits, length_flatMap_const _ _ (F.alpha * F.n) (fun q _ => by
    rw [length_flatMap_const _ _ F.n (fun _ _ => by simp), List.length_finRange])]
  rw [List.length_finRange, Nat.mul_assoc]

/-- Length of `initPBits`. -/
public theorem length_initPBits (F : FinFDFA) : F.initPBits.length = F.n * F.k := by
  rw [initPBits, length_flatMap_const _ _ F.k (fun _ _ => by simp), List.length_finRange]

/-- Length of `trPBits`. -/
public theorem length_trPBits (F : FinFDFA) :
    F.trPBits.length = F.n * F.k * F.alpha * F.k := by
  rw [trPBits, length_flatMap_const _ _ (F.k * (F.alpha * F.k)) (fun q _ => by
    rw [length_flatMap_const _ _ (F.alpha * F.k) (fun p _ => by
      rw [length_flatMap_const _ _ F.k (fun _ _ => by simp), List.length_finRange]),
      List.length_finRange])]
  rw [List.length_finRange]
  ring

/-- Length of `structBits`. -/
public theorem length_structBits (F : FinFDFA) :
    F.structBits.length = structLen F.alpha F.n F.k := by
  simp only [structBits, List.length_append, length_headerBits, length_initQBits,
    length_trQBits, length_initPBits, length_trPBits, structLen, offTrP, offInitP, offTrQ,
    offInitQ]

/-- Length of `accPBits`. -/
public theorem length_accPBits (F : FinFDFA) : F.accPBits.length = F.n * F.k := by
  rw [accPBits, length_flatMap_const _ _ F.k (fun _ _ => by simp), List.length_finRange]

/-- Length of `encode`. -/
public theorem length_encode (F : FinFDFA) : F.encode.length = encLen F.alpha F.n F.k := by
  simp only [encode, List.length_append, length_frame, length_structBits, length_accPBits, encLen]

/-- Lookup in `initQBits`. -/
public theorem getElem?_initQBits (F : FinFDFA) {j : ℕ} (hj : j < F.n) :
    F.initQBits[j]? = some (decide (F.initQ = ⟨j, hj⟩)) := by
  simp [initQBits, hj]

/-- Lookup in `trQBits`. -/
public theorem getElem?_trQBits (F : FinFDFA) {q a q' : ℕ}
    (hq : q < F.n) (ha : a < F.alpha) (hq' : q' < F.n) :
    F.trQBits[(q * F.alpha + a) * F.n + q']? =
      some (decide (F.trQ ⟨q, hq⟩ ⟨a, ha⟩ = ⟨q', hq'⟩)) := by
  have h1 : (q * F.alpha + a) * F.n + q' = q * (F.alpha * F.n) + (a * F.n + q') := by ring
  rw [trQBits, h1, getElem?_flatMap_const _ _ (F.alpha * F.n)
    (fun _ _ => by rw [length_flatMap_const _ _ F.n (fun _ _ => by simp), List.length_finRange])
    (by simpa using hq) (mul_add_lt_mul ha hq')]
  rw [List.getElem_finRange]
  rw [getElem?_flatMap_const _ _ F.n (fun _ _ => by simp) (by simpa using ha) hq']
  simp [hq']

/-- Lookup in `initPBits`. -/
public theorem getElem?_initPBits (F : FinFDFA) {q p : ℕ} (hq : q < F.n) (hp : p < F.k) :
    F.initPBits[q * F.k + p]? = some (decide (F.initP ⟨q, hq⟩ = ⟨p, hp⟩)) := by
  rw [initPBits, getElem?_flatMap_const _ _ F.k (fun _ _ => by simp) (by simpa using hq) hp]
  simp [hp]

/-- Lookup in `trPBits`. -/
public theorem getElem?_trPBits (F : FinFDFA) {q p a p' : ℕ}
    (hq : q < F.n) (hp : p < F.k) (ha : a < F.alpha) (hp' : p' < F.k) :
    F.trPBits[((q * F.k + p) * F.alpha + a) * F.k + p']? =
      some (decide (F.trP ⟨q, hq⟩ ⟨p, hp⟩ ⟨a, ha⟩ = ⟨p', hp'⟩)) := by
  have h1 : ((q * F.k + p) * F.alpha + a) * F.k + p' =
      q * (F.k * (F.alpha * F.k)) + (p * (F.alpha * F.k) + (a * F.k + p')) := by ring
  have hap' : a * F.k + p' < F.alpha * F.k := mul_add_lt_mul ha hp'
  have hpap' : p * (F.alpha * F.k) + (a * F.k + p') < F.k * (F.alpha * F.k) :=
    mul_add_lt_mul hp hap'
  rw [trPBits, h1, getElem?_flatMap_const _ _ (F.k * (F.alpha * F.k))
    (fun _ _ => by
      rw [length_flatMap_const _ _ (F.alpha * F.k) (fun _ _ => by
        rw [length_flatMap_const _ _ F.k (fun _ _ => by simp), List.length_finRange]),
        List.length_finRange])
    (by simpa using hq) hpap']
  rw [List.getElem_finRange]
  rw [getElem?_flatMap_const _ _ (F.alpha * F.k)
    (fun _ _ => by rw [length_flatMap_const _ _ F.k (fun _ _ => by simp), List.length_finRange])
    (by simpa using hp) hap']
  rw [List.getElem_finRange]
  rw [getElem?_flatMap_const _ _ F.k (fun _ _ => by simp) (by simpa using ha) hp']
  simp [hp']

/-- Lookup in `accPBits`. -/
public theorem getElem?_accPBits (F : FinFDFA) {q p : ℕ} (hq : q < F.n) (hp : p < F.k) :
    F.accPBits[q * F.k + p]? = some (F.accP ⟨q, hq⟩ ⟨p, hp⟩) := by
  rw [accPBits, getElem?_flatMap_const _ _ F.k (fun _ _ => by simp) (by simpa using hq) hp]
  simp [hp]

/-- Lookup of the unary `alpha` block in `structBits`. -/
public theorem getElem?_structBits_alpha (F : FinFDFA) {i : ℕ} (hi : i ≤ F.alpha) :
    F.structBits[i]? = some (decide (i < F.alpha)) := by
  have hlt : i < F.headerBits.length := by rw [length_headerBits]; omega
  simp only [structBits, List.append_assoc]
  rw [List.getElem?_append_left hlt, headerBits]
  rcases lt_or_eq_of_le hi with hlt' | rfl
  · rw [List.getElem?_append_left (by simpa using hlt')]
    simp [hlt']
  · rw [List.getElem?_append_right (by simp)]
    simp

/-- Lookup of the unary `n` block in `structBits`. -/
public theorem getElem?_structBits_n (F : FinFDFA) {i : ℕ} (hi : i ≤ F.n) :
    F.structBits[F.alpha + 1 + i]? = some (decide (i < F.n)) := by
  have hlt : F.alpha + 1 + i < F.headerBits.length := by rw [length_headerBits]; omega
  simp only [structBits, List.append_assoc]
  rw [List.getElem?_append_left hlt, headerBits]
  rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
    show F.alpha + 1 + i - F.alpha = i + 1 by omega, List.getElem?_cons_succ]
  rcases lt_or_eq_of_le hi with hlt' | rfl
  · rw [List.getElem?_append_left (by simpa using hlt')]
    simp [hlt']
  · rw [List.getElem?_append_right (by simp)]
    simp

/-- Lookup of the unary `k` block in `structBits`. -/
public theorem getElem?_structBits_k (F : FinFDFA) {i : ℕ} (hi : i ≤ F.k) :
    F.structBits[F.alpha + 1 + F.n + 1 + i]? = some (decide (i < F.k)) := by
  have hlt : F.alpha + 1 + F.n + 1 + i < F.headerBits.length := by rw [length_headerBits]; omega
  simp only [structBits, List.append_assoc]
  rw [List.getElem?_append_left hlt, headerBits]
  rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
    show F.alpha + 1 + F.n + 1 + i - F.alpha = (F.n + 1 + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp; omega), List.length_replicate,
    show F.n + 1 + i - F.n = i + 1 by omega, List.getElem?_cons_succ]
  rcases lt_or_eq_of_le hi with hlt' | rfl
  · rw [List.getElem?_append_left (by simpa using hlt')]
    simp [hlt']
  · rw [List.getElem?_append_right (by simp)]
    simp

/-- Lookup of `initQ` in `structBits`. -/
public theorem getElem?_structBits_initQ (F : FinFDFA) {j : ℕ} (hj : j < F.n) :
    F.structBits[offInitQ F.alpha F.n F.k + j]? = some (decide (F.initQ = ⟨j, hj⟩)) := by
  have hlen1 := length_headerBits F
  have hlen2 := length_initQBits F
  simp only [structBits, List.append_assoc]
  have hsub : offInitQ F.alpha F.n F.k + j - (F.alpha + F.n + F.k + 3) = j := by
    simp only [offInitQ]; omega
  rw [List.getElem?_append_right (by simp only [offInitQ]; omega), hlen1, hsub,
    List.getElem?_append_left (by omega)]
  exact getElem?_initQBits F hj

/-- Lookup of `trQ` in `structBits`. -/
public theorem getElem?_structBits_trQ (F : FinFDFA) {q a q' : ℕ}
    (hq : q < F.n) (ha : a < F.alpha) (hq' : q' < F.n) :
    F.structBits[offTrQ F.alpha F.n F.k + ((q * F.alpha + a) * F.n + q')]? =
      some (decide (F.trQ ⟨q, hq⟩ ⟨a, ha⟩ = ⟨q', hq'⟩)) := by
  have hidx_lt : (q * F.alpha + a) * F.n + q' < F.n * F.alpha * F.n :=
    mul_add_lt_mul (mul_add_lt_mul hq ha) hq'
  have h1 := length_headerBits F
  have h2 := length_initQBits F
  have h3 := length_trQBits F
  simp only [structBits, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [offTrQ, offInitQ]; omega), h1,
    List.getElem?_append_right (by simp only [offTrQ, offInitQ]; omega), h2,
    List.getElem?_append_left (by simp only [offTrQ, offInitQ]; omega)]
  have hsub : offTrQ F.alpha F.n F.k + ((q * F.alpha + a) * F.n + q') -
      (F.alpha + F.n + F.k + 3) - F.n = (q * F.alpha + a) * F.n + q' := by
    simp only [offTrQ, offInitQ]; omega
  rw [hsub]
  exact getElem?_trQBits F hq ha hq'

/-- Lookup of `initP` in `structBits`. -/
public theorem getElem?_structBits_initP (F : FinFDFA) {q p : ℕ} (hq : q < F.n) (hp : p < F.k) :
    F.structBits[offInitP F.alpha F.n F.k + (q * F.k + p)]? =
      some (decide (F.initP ⟨q, hq⟩ = ⟨p, hp⟩)) := by
  have hidx_lt : q * F.k + p < F.n * F.k := mul_add_lt_mul hq hp
  have h1 := length_headerBits F
  have h2 := length_initQBits F
  have h3 := length_trQBits F
  have h4 := length_initPBits F
  simp only [structBits, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [offInitP, offTrQ, offInitQ]; omega), h1,
    List.getElem?_append_right (by simp only [offInitP, offTrQ, offInitQ]; omega), h2,
    List.getElem?_append_right (by simp only [offInitP, offTrQ, offInitQ]; omega), h3,
    List.getElem?_append_left (by simp only [offInitP, offTrQ, offInitQ]; omega)]
  have hsub : offInitP F.alpha F.n F.k + (q * F.k + p) - (F.alpha + F.n + F.k + 3) - F.n -
      F.n * F.alpha * F.n = q * F.k + p := by
    simp only [offInitP, offTrQ, offInitQ]; omega
  rw [hsub]
  exact getElem?_initPBits F hq hp

/-- Lookup of `trP` in `structBits`. -/
public theorem getElem?_structBits_trP (F : FinFDFA) {q p a p' : ℕ}
    (hq : q < F.n) (hp : p < F.k) (ha : a < F.alpha) (hp' : p' < F.k) :
    F.structBits[offTrP F.alpha F.n F.k + (((q * F.k + p) * F.alpha + a) * F.k + p')]? =
      some (decide (F.trP ⟨q, hq⟩ ⟨p, hp⟩ ⟨a, ha⟩ = ⟨p', hp'⟩)) := by
  have h1 := length_headerBits F
  have h2 := length_initQBits F
  have h3 := length_trQBits F
  have h4 := length_initPBits F
  simp only [structBits, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [offTrP, offInitP, offTrQ, offInitQ]; omega), h1,
    List.getElem?_append_right (by simp only [offTrP, offInitP, offTrQ, offInitQ]; omega), h2,
    List.getElem?_append_right (by simp only [offTrP, offInitP, offTrQ, offInitQ]; omega), h3,
    List.getElem?_append_right (by simp only [offTrP, offInitP, offTrQ, offInitQ]; omega), h4]
  have hsub : offTrP F.alpha F.n F.k + (((q * F.k + p) * F.alpha + a) * F.k + p') -
      (F.alpha + F.n + F.k + 3) - F.n - F.n * F.alpha * F.n - F.n * F.k =
      ((q * F.k + p) * F.alpha + a) * F.k + p' := by
    simp only [offTrP, offInitP, offTrQ, offInitQ]; omega
  rw [hsub]
  exact getElem?_trPBits F hq hp ha hp'

/-- Bit `i < structLen` of `F.structBits` sits at position `2 * i + 1` of `F.encode`. -/
public theorem getElem?_encode_struct (F : FinFDFA) {i : ℕ} (hi : i < structLen F.alpha F.n F.k) :
    F.encode[2 * i + 1]? = F.structBits[i]? := by
  have hi' : i < F.structBits.length := by rw [length_structBits]; exact hi
  rw [encode, List.getElem?_append_left (by rw [length_frame]; omega),
    getElem?_frame_two_mul_add_one hi']

/-- Bit `idx` of `F.accPBits` sits at `2 * structLen + 1 + idx` of `F.encode`. -/
public theorem getElem?_encode_accP (F : FinFDFA) {q p : ℕ} (hq : q < F.n) (hp : p < F.k) :
    F.encode[2 * structLen F.alpha F.n F.k + 1 + (q * F.k + p)]? =
      some (F.accP ⟨q, hq⟩ ⟨p, hp⟩) := by
  rw [encode, List.getElem?_append_right (by rw [length_frame, length_structBits]; omega),
    length_frame, length_structBits, Nat.add_sub_cancel_left]
  exact getElem?_accPBits F hq hp

/-- `FinFDFA.encode` is injective. -/
public theorem encode_injective : Function.Injective FinFDFA.encode := by
  rintro ⟨α₁, n₁, k₁, hα₁, hn₁, hk₁, iq₁, tq₁, ip₁, tp₁, ap₁⟩
         ⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩ h
  obtain ⟨hstruct, hacc⟩ := frame_append_inj h
  have hhdr : (⟨α₁, n₁, k₁, hα₁, hn₁, hk₁, iq₁, tq₁, ip₁, tp₁, ap₁⟩ : FinFDFA).headerBits ++
      ((⟨α₁, n₁, k₁, hα₁, hn₁, hk₁, iq₁, tq₁, ip₁, tp₁, ap₁⟩ : FinFDFA).initQBits ++
        (⟨α₁, n₁, k₁, hα₁, hn₁, hk₁, iq₁, tq₁, ip₁, tp₁, ap₁⟩ : FinFDFA).trQBits ++
        (⟨α₁, n₁, k₁, hα₁, hn₁, hk₁, iq₁, tq₁, ip₁, tp₁, ap₁⟩ : FinFDFA).initPBits ++
        (⟨α₁, n₁, k₁, hα₁, hn₁, hk₁, iq₁, tq₁, ip₁, tp₁, ap₁⟩ : FinFDFA).trPBits) =
      (⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩ : FinFDFA).headerBits ++
      ((⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩ : FinFDFA).initQBits ++
        (⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩ : FinFDFA).trQBits ++
        (⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩ : FinFDFA).initPBits ++
        (⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩ : FinFDFA).trPBits) := by
    simpa only [structBits, List.append_assoc] using hstruct
  simp only [headerBits, List.append_assoc, List.cons_append] at hhdr
  obtain ⟨rfl, hhdr1⟩ := replicate_true_false_inj hhdr
  obtain ⟨rfl, hhdr2⟩ := replicate_true_false_inj hhdr1
  obtain ⟨rfl, _⟩ := replicate_true_false_inj hhdr2
  let G₁ : FinFDFA := ⟨α₁, n₁, k₁, hα₁, hn₁, hk₁, iq₁, tq₁, ip₁, tp₁, ap₁⟩
  let G₂ : FinFDFA := ⟨α₁, n₁, k₁, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩
  congr 1
  · have hgi : G₁.structBits[offInitQ α₁ n₁ k₁ + iq₁.val]? =
        G₂.structBits[offInitQ α₁ n₁ k₁ + iq₁.val]? :=
      congrArg (·[offInitQ α₁ n₁ k₁ + iq₁.val]?) hstruct
    rw [getElem?_structBits_initQ G₁ iq₁.isLt, getElem?_structBits_initQ G₂ iq₁.isLt] at hgi
    have heq : decide (iq₂ = iq₁) = true := by
      simpa [G₁, G₂] using (Option.some.inj hgi).symm
    exact (of_decide_eq_true heq).symm
  · funext q a
    have hgi : G₁.structBits[offTrQ α₁ n₁ k₁ + ((q.val * α₁ + a.val) * n₁ + (tq₁ q a).val)]? =
        G₂.structBits[offTrQ α₁ n₁ k₁ + ((q.val * α₁ + a.val) * n₁ + (tq₁ q a).val)]? :=
      congrArg (·[offTrQ α₁ n₁ k₁ + ((q.val * α₁ + a.val) * n₁ + (tq₁ q a).val)]?) hstruct
    rw [getElem?_structBits_trQ G₁ q.isLt a.isLt (tq₁ q a).isLt,
      getElem?_structBits_trQ G₂ q.isLt a.isLt (tq₁ q a).isLt] at hgi
    have heq : decide (tq₂ q a = tq₁ q a) = true := by
      simpa [G₁, G₂] using (Option.some.inj hgi).symm
    exact (of_decide_eq_true heq).symm
  · funext q
    have hgi : G₁.structBits[offInitP α₁ n₁ k₁ + (q.val * k₁ + (ip₁ q).val)]? =
        G₂.structBits[offInitP α₁ n₁ k₁ + (q.val * k₁ + (ip₁ q).val)]? :=
      congrArg (·[offInitP α₁ n₁ k₁ + (q.val * k₁ + (ip₁ q).val)]?) hstruct
    rw [getElem?_structBits_initP G₁ q.isLt (ip₁ q).isLt,
      getElem?_structBits_initP G₂ q.isLt (ip₁ q).isLt] at hgi
    have heq : decide (ip₂ q = ip₁ q) = true := by
      simpa [G₁, G₂] using (Option.some.inj hgi).symm
    exact (of_decide_eq_true heq).symm
  · funext q p a
    have hgi : G₁.structBits[offTrP α₁ n₁ k₁ +
          (((q.val * k₁ + p.val) * α₁ + a.val) * k₁ + (tp₁ q p a).val)]? =
        G₂.structBits[offTrP α₁ n₁ k₁ +
          (((q.val * k₁ + p.val) * α₁ + a.val) * k₁ + (tp₁ q p a).val)]? :=
      congrArg (·[offTrP α₁ n₁ k₁ +
        (((q.val * k₁ + p.val) * α₁ + a.val) * k₁ + (tp₁ q p a).val)]?) hstruct
    rw [getElem?_structBits_trP G₁ q.isLt p.isLt a.isLt (tp₁ q p a).isLt,
      getElem?_structBits_trP G₂ q.isLt p.isLt a.isLt (tp₁ q p a).isLt] at hgi
    have heq : decide (tp₂ q p a = tp₁ q p a) = true := by
      simpa [G₁, G₂] using (Option.some.inj hgi).symm
    exact (of_decide_eq_true heq).symm
  · funext q p
    have hgi : G₁.accPBits[q.val * k₁ + p.val]? = G₂.accPBits[q.val * k₁ + p.val]? :=
      congrArg (·[q.val * k₁ + p.val]?) hacc
    rw [getElem?_accPBits G₁ q.isLt p.isLt, getElem?_accPBits G₂ q.isLt p.isLt] at hgi
    simpa [G₁, G₂] using Option.some.inj hgi

end FinFDFA

/-- Injective binary encoding of concrete finite FDFAs. -/
@[expose] public def encFinFDFA : FinFDFA ↪ List Bool :=
  ⟨FinFDFA.encode, FinFDFA.encode_injective⟩

/-- Evaluation of `encFinFDFA`. -/
public theorem encFinFDFA_apply (F : FinFDFA) : encFinFDFA F = F.encode := rfl

/-! ### Theorem 1 (complexity, `main.tex:365-376`): Zero-space complementation -/

/-- Complement of a concrete `FinFDFA`: flip all progress accepting bits. -/
@[expose] public def FinFDFA.compl (F : FinFDFA) : FinFDFA :=
  { F with accP := fun q p => !F.accP q p }

/-- `FinFDFA.compl` is an involution. -/
public theorem FinFDFA.compl_compl (F : FinFDFA) : F.compl.compl = F := by
  ext <;> simp [FinFDFA.compl]

/-- Language of `F.compl.toFDFA` is the complement of `F.toFDFA.language`. -/
public theorem FinFDFA.language_compl (F : FinFDFA) :
    F.compl.toFDFA.language = F.toFDFA.languageᶜ := by
  ext xy
  have h1 : xy ∈ F.compl.toFDFA.language ↔ F.compl.toFDFA.Accepts xy := FDFA.mem_language _ _
  have h2 : xy ∈ F.toFDFA.languageᶜ ↔ ¬ F.toFDFA.Accepts xy := by
    change ¬ xy ∈ F.toFDFA.language ↔ _
    exact not_congr (FDFA.mem_language _ _)
  have h3a := FDFA.accepts_iff F.compl.toFDFA xy
  have h3b := FDFA.accepts_iff F.toFDFA xy
  have h3c : ∀ (q : Fin F.n) (p : Fin F.k), (!F.accP q p = true) ↔ ¬ (F.accP q p = true) :=
    fun _ _ => by simp
  exact h1.trans ((h3a.trans ((h3c _ _).trans (not_congr h3b.symm))).trans h2.symm)

/-- **Theorem 1 (correctness of `FinFDFA.compl`, `main.tex:365-376`)**: on any `FinFDFA`,
complementation preserves size, complements the recognized language, and preserves saturation
iff the original FDFA is saturated. -/
public theorem finFDFA_compl_correct (F : FinFDFA) :
    (F.compl.toFDFA.IsSaturated ↔ F.toFDFA.IsSaturated) ∧
    F.compl.toFDFA.size = F.toFDFA.size ∧
    F.compl.toFDFA.language = F.toFDFA.languageᶜ := by
  refine ⟨?_, by rw [F.compl.size_toFDFA, F.size_toFDFA]; rfl, F.language_compl⟩
  have hmem (p : UpPair (Fin F.alpha)) :
      p ∈ F.compl.toFDFA.language ↔ p ∉ F.toFDFA.language := by
    rw [F.language_compl]; rfl
  rw [FDFA.isSaturated_iff, FDFA.isSaturated_iff]
  exact ⟨fun h p₁ p₂ heq => not_iff_not.mp ((hmem p₁).symm.trans ((h p₁ p₂ heq).trans (hmem p₂))),
    fun h p₁ p₂ heq => (hmem p₁).trans ((not_congr (h p₁ p₂ heq)).trans (hmem p₂).symm)⟩

/-- 3-state finite-state transducer copying `frame s` verbatim and negating every bit after the
frame terminator `false`. -/
private def complTransducer : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b := match q with
    | ⟨0, _⟩ => if b then (1, [true]) else (2, [false])
    | ⟨1, _⟩ => (0, [b])
    | ⟨2, _⟩ => (2, [!b])
  final _ := []
  length_step_le q b := by
    fin_cases q <;> cases b <;> decide
  length_final_le _ := by decide

private theorem complTransducer_run_two (acc : List Bool) :
    complTransducer.run 2 acc = acc.map (!·) := by
  induction acc with
  | nil => rfl
  | cons b acc ih =>
    rw [Transducer.run_cons]
    change [!b] ++ complTransducer.run 2 acc = (!b) :: acc.map (!·)
    rw [ih]; rfl

private theorem complTransducer_run_frame (w acc : List Bool) :
    complTransducer.run 0 (frame w ++ acc) = frame w ++ acc.map (!·) := by
  induction w with
  | nil =>
    rw [frame_nil, List.singleton_append, Transducer.run_cons]
    change [false] ++ complTransducer.run 2 acc = false :: acc.map (!·)
    rw [complTransducer_run_two]; rfl
  | cons b w ih =>
    rw [frame_cons, List.cons_append, List.cons_append, Transducer.run_cons, Transducer.run_cons]
    change [true] ++ ([b] ++ complTransducer.run 0 (frame w ++ acc)) =
      true :: b :: (frame w ++ acc.map (!·))
    rw [ih]; rfl

private theorem encode_compl (F : FinFDFA) :
    F.compl.encode = frame F.structBits ++ F.accPBits.map (!·) := by
  have hstruct : F.compl.structBits = F.structBits := rfl
  have hacc : F.compl.accPBits = F.accPBits.map (!·) := by
    simp only [FinFDFA.accPBits, FinFDFA.compl, List.map_flatMap]
    refine List.flatMap_congr fun q _ => ?_
    rw [List.map_ofFn]
    rfl
  rw [FinFDFA.encode, hstruct, hacc]

/-- **Theorem 1 (zero-space complexity, `main.tex:365-376`)**: Complementation of FDFAs is computed
in linear time and literal zero work space (`0` work-tape cells) by a 3-state transducer. -/
public theorem finFDFA_compl_zeroSpace :
    ComputableInTimeAndSpace FinFDFA.compl encFinFDFA encFinFDFA
      (fun F => 4 * (encFinFDFA F).length + 8) (fun _ => 0) :=
  complTransducer.computableInTimeAndSpace fun F => by
    rw [encFinFDFA_apply, encFinFDFA_apply, encode_compl, FinFDFA.encode]
    exact (complTransducer_run_frame F.structBits F.accPBits).symm

/-- **Theorem 1 (logspace corollary)**: Complementation of FDFAs is computable in logarithmic
space. -/
public theorem finFDFA_compl_logSpace :
    ComputableInLogSpace FinFDFA.compl encFinFDFA encFinFDFA :=
  complTransducer.computableInLogSpace fun F => by
    rw [encFinFDFA_apply, encFinFDFA_apply, encode_compl, FinFDFA.encode]
    exact (complTransducer_run_frame F.structBits F.accPBits).symm

/-! ### Reusable `CounterProgram` output combinators and offset expressions -/

private theorem getD_set_self_of_lt {α : Type*} (l : List α) {u : ℕ} (hu : u < l.length)
    (v d : α) : (l.set u v).getD u d = v := by
  simp [List.getD_eq_getElem?_getD, hu]

private theorem getD_set_ne_of_ne {α : Type*} (l : List α) {u i : ℕ} (hne : i ≠ u)
    (v d : α) : (l.set u v).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

private theorem forall_mem_set_le {B u v : ℕ} {l : List ℕ} (hl : ∀ r ∈ l, r ≤ B) (hv : v ≤ B) :
    ∀ r ∈ l.set u v, r ≤ B := by
  intro r hr
  rcases List.mem_or_eq_of_mem_set hr with hmem | rfl
  · exact hl r hmem
  · exact hv

/-- Generic `forCode` helper when the body preserves registers `< u` and returns at `b + 2`
with register `u` unchanged. -/
public theorem reachesOut_forCode_pres {P : CounterProgram} {w : List Bool} {B b u body exit N : ℕ}
    {bound : Expr} (hcode : P.CodeAt b (forCode b u bound body exit))
    (hNB : N ≤ B) (regs₀ : List ℕ) (hu : u < regs₀.length) (hB₀ : ∀ r ∈ regs₀, r ≤ B)
    (hbound : ∀ regs, regs.length = regs₀.length →
      (∀ i < u, regs.getD i 0 = regs₀.getD i 0) → bound.eval regs = N)
    (o : ℕ → List Bool)
    (hbody : ∀ k < N, ∀ regs, regs.length = regs₀.length →
      (∀ i < u, regs.getD i 0 = regs₀.getD i 0) → regs.getD u 0 = k → (∀ r ∈ regs, r ≤ B) →
      ∃ regs', P.ReachesOut w (P.Active B) (body, regs) (b + 2, regs') (o k) ∧
        regs'.length = regs₀.length ∧ (∀ i < u, regs'.getD i 0 = regs₀.getD i 0) ∧
        regs'.getD u 0 = k ∧ ∀ r ∈ regs', r ≤ B) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs₀) (exit, regs') ((List.range N).flatMap o) ∧
      regs'.length = regs₀.length ∧ (∀ i < u, regs'.getD i 0 = regs₀.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  let Inv : ℕ → List ℕ → Prop := fun k regs =>
    regs.length = regs₀.length ∧ (∀ i < u, regs.getD i 0 = regs₀.getD i 0) ∧
      regs.getD u 0 = k ∧ ∀ r ∈ regs, r ≤ B
  obtain ⟨regs', hreach, hlen', hpres', -, hB'⟩ := reachesOut_forCode hcode Inv o hNB
    (fun k regs ⟨hlen, hpres, hku, hB⟩ =>
      ⟨hku, hbound regs hlen hpres, hlen ▸ hu, hB⟩)
    (fun k hk regs ⟨hlen, hpres, hku, hB⟩ => by
      obtain ⟨regs', hr', hlen', hpres', hku', hB'⟩ := hbody k hk regs hlen hpres hku hB
      refine ⟨regs', hr', hku', hB', by simp [hlen'], fun i hi => ?_,
        getD_set_self_of_lt regs' (by omega) _ _, forall_mem_set_le hB' (by omega)⟩
      rw [getD_set_ne_of_ne regs' (by omega)]
      exact hpres' i hi)
    regs₀ hB₀
    ⟨by simp, fun i hi => getD_set_ne_of_ne regs₀ (by omega) _ _,
      getD_set_self_of_lt regs₀ hu _ _, forall_mem_set_le hB₀ (Nat.zero_le _)⟩
  exact ⟨regs', hreach, hlen', hpres', hB'⟩

/-- Code emitting framed `1^bound ++ [false]` using loop register `u` (7 instructions,
continuing at `b + 7`). -/
@[expose] public def emitFramedUnaryCode (b u : ℕ) (bound : Expr) : List Instr :=
  forCode b u bound (b + 3) (b + 5) ++
  [emit true (b + 4),
   emit true (b + 2),
   emit true (b + 6),
   emit false (b + 7)]

/-- Correctness of `emitFramedUnaryCode`. -/
public theorem reachesOut_emitFramedUnaryCode {P : CounterProgram} {w : List Bool} {B b u N : ℕ}
    {bound : Expr} (hcode : P.CodeAt b (emitFramedUnaryCode b u bound))
    (hNB : N ≤ B) (regs₀ : List ℕ) (hu : u < regs₀.length) (hB₀ : ∀ r ∈ regs₀, r ≤ B)
    (hbound : ∀ regs, regs.length = regs₀.length →
      (∀ i < u, regs.getD i 0 = regs₀.getD i 0) → bound.eval regs = N) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs₀) (b + 7, regs')
        ((List.replicate N true ++ [false]).flatMap fun c => [true, c]) ∧
      regs'.length = regs₀.length ∧ (∀ i < u, regs'.getD i 0 = regs₀.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  have hi (i : ℕ) (h : i < 7) := hcode i (by simpa [emitFramedUnaryCode, forCode] using h)
  have hfor : P.CodeAt b (forCode b u bound (b + 3) (b + 5)) := by
    rw [emitFramedUnaryCode, codeAt_append] at hcode; exact hcode.1
  obtain ⟨regs', hr, hlen', hpres', hB'⟩ := reachesOut_forCode_pres hfor hNB regs₀ hu hB₀ hbound
    (fun _ => [true, true]) (fun k _ regs hlen hpres hku hB =>
      ⟨regs, ReachesOut.emit (hi 3 (by omega)) hB (ReachesOut.emit (hi 4 (by omega)) hB (.refl _)),
        hlen, hpres, hku, hB⟩)
  refine ⟨regs', (hr.trans (ReachesOut.emit (hi 5 (by omega)) hB'
    (ReachesOut.emit (hi 6 (by omega)) hB' (.refl _)))).of_eq ?_, hlen', hpres', hB'⟩
  have hrep : ∀ M, (List.range M).flatMap (fun _ => [true, true]) =
      (List.replicate M true).flatMap (fun c => [true, c]) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ',
        List.flatMap_append]; simp
  rw [List.flatMap_append, List.flatMap_singleton, hrep N]

/-- Counter-program expression for `FinFDFA.offInitQ`. -/
@[expose] public def exprOffInitQ (rA rN rK : Expr) : Expr :=
  add (add (add rA rN) rK) (const 3)

/-- Counter-program expression for `FinFDFA.offTrQ`. -/
@[expose] public def exprOffTrQ (rA rN rK : Expr) : Expr :=
  add (exprOffInitQ rA rN rK) rN

/-- Counter-program expression for `FinFDFA.offInitP`. -/
@[expose] public def exprOffInitP (rA rN rK : Expr) : Expr :=
  add (exprOffTrQ rA rN rK) (mul (mul rN rA) rN)

/-- Counter-program expression for `FinFDFA.offTrP`. -/
@[expose] public def exprOffTrP (rA rN rK : Expr) : Expr :=
  add (exprOffInitP rA rN rK) (mul rN rK)

/-- Counter-program expression for `FinFDFA.structLen`. -/
@[expose] public def exprStructLen (rA rN rK : Expr) : Expr :=
  add (exprOffTrP rA rN rK) (mul (mul (mul rN rK) rA) rK)

/-- Counter-program expression for `FinFDFA.encLen`. -/
@[expose] public def exprEncLen (rA rN rK : Expr) : Expr :=
  add (add (mul (const 2) (exprStructLen rA rN rK)) (const 1)) (mul rN rK)

/-- Evaluation of `exprOffInitQ`. -/
public theorem eval_exprOffInitQ (regs : List ℕ) (rA rN rK : Expr) :
    (exprOffInitQ rA rN rK).eval regs =
      FinFDFA.offInitQ (rA.eval regs) (rN.eval regs) (rK.eval regs) := by
  simp [exprOffInitQ, FinFDFA.offInitQ]

/-- Evaluation of `exprOffTrQ`. -/
public theorem eval_exprOffTrQ (regs : List ℕ) (rA rN rK : Expr) :
    (exprOffTrQ rA rN rK).eval regs =
      FinFDFA.offTrQ (rA.eval regs) (rN.eval regs) (rK.eval regs) := by
  simp [exprOffTrQ, eval_exprOffInitQ, FinFDFA.offTrQ]

/-- Evaluation of `exprOffInitP`. -/
public theorem eval_exprOffInitP (regs : List ℕ) (rA rN rK : Expr) :
    (exprOffInitP rA rN rK).eval regs =
      FinFDFA.offInitP (rA.eval regs) (rN.eval regs) (rK.eval regs) := by
  simp [exprOffInitP, eval_exprOffTrQ, FinFDFA.offInitP]

/-- Evaluation of `exprOffTrP`. -/
public theorem eval_exprOffTrP (regs : List ℕ) (rA rN rK : Expr) :
    (exprOffTrP rA rN rK).eval regs =
      FinFDFA.offTrP (rA.eval regs) (rN.eval regs) (rK.eval regs) := by
  simp [exprOffTrP, eval_exprOffInitP, FinFDFA.offTrP]

/-- Evaluation of `exprStructLen`. -/
public theorem eval_exprStructLen (regs : List ℕ) (rA rN rK : Expr) :
    (exprStructLen rA rN rK).eval regs =
      FinFDFA.structLen (rA.eval regs) (rN.eval regs) (rK.eval regs) := by
  simp [exprStructLen, eval_exprOffTrP, FinFDFA.structLen]

/-- Evaluation of `exprEncLen`. -/
public theorem eval_exprEncLen (regs : List ℕ) (rA rN rK : Expr) :
    (exprEncLen rA rN rK).eval regs =
      FinFDFA.encLen (rA.eval regs) (rN.eval regs) (rK.eval regs) := by
  simp [exprEncLen, eval_exprStructLen, FinFDFA.encLen]

/-- Closed-form offset for `initQBits`. -/
public theorem FinFDFA.offInitQ_eq_closed (a n k : ℕ) :
    FinFDFA.offInitQ a n k = 3 + a + n + k := by
  simp [FinFDFA.offInitQ]; omega

/-- Closed-form offset for `trQBits`. -/
public theorem FinFDFA.offTrQ_eq_closed (a n k : ℕ) :
    FinFDFA.offTrQ a n k = 3 + a + 2 * n + k := by
  simp [FinFDFA.offTrQ, FinFDFA.offInitQ]; omega

/-- Closed-form offset for `initPBits`. -/
public theorem FinFDFA.offInitP_eq_closed (a n k : ℕ) :
    FinFDFA.offInitP a n k = 3 + a + 2 * n + k + n * a * n := by
  simp [FinFDFA.offInitP, FinFDFA.offTrQ, FinFDFA.offInitQ]; omega

/-- Closed-form offset for `trPBits`. -/
public theorem FinFDFA.offTrP_eq_closed (a n k : ℕ) :
    FinFDFA.offTrP a n k = 3 + a + 2 * n + k + n * a * n + n * k := by
  simp [FinFDFA.offTrP, FinFDFA.offInitP, FinFDFA.offTrQ, FinFDFA.offInitQ]; omega

/-- Closed-form length of `structBits`. -/
public theorem FinFDFA.structLen_eq_closed (a n k : ℕ) :
    FinFDFA.structLen a n k = 3 + a + 2 * n + k + n * a * n + n * k + n * k * a * k := by
  simp [FinFDFA.structLen, FinFDFA.offTrP, FinFDFA.offInitP, FinFDFA.offTrQ, FinFDFA.offInitQ]
  omega

/-- Closed-form length of `encode`. -/
public theorem FinFDFA.encLen_eq_closed (a n k : ℕ) :
    FinFDFA.encLen a n k = 1 + 2 * FinFDFA.structLen a n k + n * k := by
  simp [FinFDFA.encLen]; omega

/-- Index bound for `initQBits` inside `structBits`. -/
public theorem FinFDFA.offInitQ_add_lt_structLen {a n k j : ℕ} (hj : j < n) :
    FinFDFA.offInitQ a n k + j < FinFDFA.structLen a n k := by
  simp only [FinFDFA.offInitQ_eq_closed, FinFDFA.structLen_eq_closed]; omega

/-- Index bound for `trQBits` inside `structBits`. -/
public theorem FinFDFA.offTrQ_add_lt_structLen {a n k q c q' : ℕ}
    (hq : q < n) (hc : c < a) (hq' : q' < n) :
    FinFDFA.offTrQ a n k + ((q * a + c) * n + q') < FinFDFA.structLen a n k := by
  have h := mul_add_lt_mul (mul_add_lt_mul hq hc) hq'
  simp only [FinFDFA.offTrQ_eq_closed, FinFDFA.structLen_eq_closed]; omega

/-- Index bound for `initPBits` inside `structBits`. -/
public theorem FinFDFA.offInitP_add_lt_structLen {a n k q p : ℕ} (hq : q < n) (hp : p < k) :
    FinFDFA.offInitP a n k + (q * k + p) < FinFDFA.structLen a n k := by
  have h := mul_add_lt_mul hq hp
  simp only [FinFDFA.offInitP_eq_closed, FinFDFA.structLen_eq_closed]; omega

/-- Index bound for `trPBits` inside `structBits`. -/
public theorem FinFDFA.offTrP_add_lt_structLen {a n k q p c p' : ℕ}
    (hq : q < n) (hp : p < k) (hc : c < a) (hp' : p' < k) :
    FinFDFA.offTrP a n k + (((q * k + p) * a + c) * k + p') < FinFDFA.structLen a n k := by
  have h := mul_add_lt_mul (mul_add_lt_mul (mul_add_lt_mul hq hp) hc) hp'
  simp only [FinFDFA.offTrP_eq_closed, FinFDFA.structLen_eq_closed]; omega

/-- Encoding of `F` equals `frame F.structBits ++ F.accPBits`. -/
public theorem FinFDFA.encFinFDFA_eq_frame_append (F : FinFDFA) :
    encFinFDFA F = frame F.structBits ++ F.accPBits := rfl

/-- Explicit header decomposition of `F.structBits`. -/
public theorem FinFDFA.structBits_header_decomp (F : FinFDFA) :
    F.structBits =
      (List.replicate F.alpha true ++ [false]) ++
      (List.replicate F.n true ++ [false]) ++
      (List.replicate F.k true ++ [false]) ++
      (F.initQBits ++ F.trQBits ++ F.initPBits ++ F.trPBits) := by
  simp [FinFDFA.structBits, FinFDFA.headerBits, List.append_assoc]

/-- Decomposition of `F.encode` into framed header, framed transition tables, separator, and
unframed `accPBits`. -/
public theorem FinFDFA.encode_eq_parts (F : FinFDFA) :
    F.encode =
      ((List.replicate F.alpha true ++ [false]).flatMap fun c => [true, c]) ++
      ((List.replicate F.n true ++ [false]).flatMap fun c => [true, c]) ++
      ((List.replicate F.k true ++ [false]).flatMap fun c => [true, c]) ++
      (F.initQBits.flatMap fun c => [true, c]) ++
      (F.trQBits.flatMap fun c => [true, c]) ++
      (F.initPBits.flatMap fun c => [true, c]) ++
      (F.trPBits.flatMap fun c => [true, c]) ++ [false] ++ F.accPBits := by
  rw [FinFDFA.encode, frame, FinFDFA.structBits_header_decomp]
  simp only [List.flatMap_append, List.append_assoc]

/-- Range-based representation of `F.initQBits.flatMap f`. -/
public theorem FinFDFA.initQBits_flatMap (F : FinFDFA) (f : Bool → List Bool) :
    F.initQBits.flatMap f =
      (List.ofFn fun j : Fin F.n => decide (F.initQ = j)).flatMap f := rfl

/-- Range-based representation of `F.trQBits.flatMap f`. -/
public theorem FinFDFA.trQBits_flatMap (F : FinFDFA) (f : Bool → List Bool) :
    F.trQBits.flatMap f =
      (List.finRange F.n).flatMap fun q =>
        (List.finRange F.alpha).flatMap fun a =>
          (List.ofFn fun q' : Fin F.n => decide (F.trQ q a = q')).flatMap f := by
  simp only [FinFDFA.trQBits, List.flatMap_assoc]

/-- Range-based representation of `F.initPBits.flatMap f`. -/
public theorem FinFDFA.initPBits_flatMap (F : FinFDFA) (f : Bool → List Bool) :
    F.initPBits.flatMap f =
      (List.finRange F.n).flatMap fun q =>
        (List.ofFn fun p : Fin F.k => decide (F.initP q = p)).flatMap f := by
  simp only [FinFDFA.initPBits, List.flatMap_assoc]

/-- Range-based representation of `F.trPBits.flatMap f`. -/
public theorem FinFDFA.trPBits_flatMap (F : FinFDFA) (f : Bool → List Bool) :
    F.trPBits.flatMap f =
      (List.finRange F.n).flatMap fun q =>
        (List.finRange F.k).flatMap fun p =>
          (List.finRange F.alpha).flatMap fun a =>
            (List.ofFn fun p' : Fin F.k => decide (F.trP q p a = p')).flatMap f := by
  simp only [FinFDFA.trPBits, List.flatMap_assoc]

/-- `flatMap`-wrapped representation of `F.accPBits`. -/
public theorem FinFDFA.accPBits_eq_flatMap_single (F : FinFDFA) :
    F.accPBits =
      (List.finRange F.n).flatMap fun q =>
        (List.ofFn fun p : Fin F.k => F.accP q p).flatMap fun b => [b] := by
  simp [FinFDFA.accPBits]

end

end Papers.arxiv_1612_08154
