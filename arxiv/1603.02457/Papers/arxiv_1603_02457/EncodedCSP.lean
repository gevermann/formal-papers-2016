module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Aborot, Henry Adorna, Jhoirene
   Clemente, "On Self-Reducibility and Reoptimization of Closest Substring Problem",
   arXiv:1603.02457, https://arxiv.org/abs/1603.02457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1603_02457.Defs
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Encoded CSP, 2-Sequence Exact Solver, and Iterative Reoptimization Reduction

This module provides the concrete binary-encoded Closest Substring Problem and reoptimization
carriers used to formalize **Theorem 2** (`thm:hard`, `main.tex:247–258`) in `CslibFrontier`'s
multi-tape Turing machine complexity framework.

## Main definitions

* `Papers.arxiv_1603_02457.EncodedCSPInstance`,
  `Papers.arxiv_1603_02457.encEncodedCSPInstance`: list-based CSP instance `(seqs, patLen)`
  encoded over `List Bool` with binary symbols (`encNat`) and unary pattern length (`encUnary`).
* `Papers.arxiv_1603_02457.listHammingDist`, `Papers.arxiv_1603_02457.listSubstrings`,
  `Papers.arxiv_1603_02457.listBestAlignDist`, `Papers.arxiv_1603_02457.encodedPatternCost`:
  computable Hamming distance and alignment costs on `List ℕ`.
* `Papers.arxiv_1603_02457.CSPDecision`, `Papers.arxiv_1603_02457.ReoptCSPPlusDecision`,
  `Papers.arxiv_1603_02457.ReoptCSPKPlusDecision`: decision languages for CSP,
  `Reopt-CSP_{M_+}`, and `Reopt-CSP_{M_{k^+}}`.
* `Papers.arxiv_1603_02457.solveTwoSeqCSP`: exact `O(l · n^2)` brute-force solver for
  `2`-sequence CSP (`main.tex:254`).
* `Papers.arxiv_1603_02457.solveCSPFromReopt`: iterative Cook/Turing reduction solving
  arbitrary-size CSP from any exact solver for `Reopt-CSP_{M_+}` (`main.tex:252–256`).

## Main results

* `Papers.arxiv_1603_02457.solveTwoSeqCSP_isOptPat`: exact optimality of `solveTwoSeqCSP`.
* `Papers.arxiv_1603_02457.computableInPolyTime_solveTwoSeqCSP`: `solveTwoSeqCSP` runs in
  polynomial time on multi-tape Turing machines.
* `Papers.arxiv_1603_02457.solveCSPFromReopt_isOptPat` and
  `Papers.arxiv_1603_02457.cspDecision_mem_P_of_polyTime_reoptSolver`: any polynomial-time
  exact solver for `Reopt-CSP_{M_+}` places `CSPDecision ∈ P`.
-/

public section

namespace Papers.arxiv_1603_02457

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoded CSP carrier and list-based Hamming distance -/

/-- Concrete encoded CSP instance: a list of sequences over `ℕ` and a pattern length `patLen`. -/
@[ext]
structure EncodedCSPInstance where
  /-- Input sequences `S_1, ..., S_t`. -/
  seqs : List (List ℕ)
  /-- Target pattern length `l`. -/
  patLen : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncodedCSPInstance` with framed lists of binary symbols and unary
pattern length (which is bounded by the input sequence length on well-formed instances). -/
enc_structure encEncodedCSPInstance : EncodedCSPInstance where
  seqs : (encList (encList encNat)),
  patLen : encUnary

/-- An instance of `Reopt-CSP_{M_+}` in concrete encoded form: `(orig, optPat, newSeq)`. -/
@[ext]
structure EncodedReoptPlus where
  /-- Original CSP instance `S`. -/
  orig : EncodedCSPInstance
  /-- Given optimal closest substring `v_opt` of `S`. -/
  optPat : List ℕ
  /-- Single additional sequence `S_{t+1}`. -/
  newSeq : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncodedReoptPlus`. -/
enc_structure encEncodedReoptPlus : EncodedReoptPlus where
  orig : encEncodedCSPInstance,
  optPat : (encList encNat),
  newSeq : (encList encNat)

/-- An instance of `Reopt-CSP_{M_{k^+}}` in concrete encoded form: `(orig, optPat, extra)`. -/
@[ext]
structure EncodedReoptKPlus where
  /-- Original CSP instance `S`. -/
  orig : EncodedCSPInstance
  /-- Given optimal closest substring `v_opt` of `S`. -/
  optPat : List ℕ
  /-- Additional sequences `{S_{t+1}, ..., S_{t+k}}`. -/
  extra : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncodedReoptKPlus`. -/
enc_structure encEncodedReoptKPlus : EncodedReoptKPlus where
  orig : encEncodedCSPInstance,
  optPat : (encList encNat),
  extra : (encList (encList encNat))

/-- Hamming distance between two lists of natural numbers (over their common prefix). -/
@[expose] def listHammingDist (u v : List ℕ) : ℕ :=
  ((u.zip v).filter fun p ↦ p.1 != p.2).length

/-- All contiguous length-`l` substrings of `s` (indexed by starting offsets `0 .. s.length - l`).
-/
@[expose] def listSubstrings (l : ℕ) (s : List ℕ) : List (List ℕ) :=
  (List.range (s.length - l + 1)).map fun p ↦ (s.drop p).take l

/-- Minimum Hamming distance from `v` to any length-`l` substring of `s`, capped at `l`. -/
@[expose] def listBestAlignDist (l : ℕ) (s v : List ℕ) : ℕ :=
  ((listSubstrings l s).map fun y ↦ listHammingDist v y).foldl min l

/-- Total alignment cost `∑_{s ∈ I.seqs} min_{y ⊆_l s} d(v, y)` of pattern `v` on `I`. -/
@[expose] def encodedPatternCost (I : EncodedCSPInstance) (v : List ℕ) : ℕ :=
  (I.seqs.map fun s ↦ listBestAlignDist I.patLen s v).sum

/-- Sum formula for `encodedPatternCost`. -/
theorem encodedPatternCost_eq_sum (I : EncodedCSPInstance) (v : List ℕ) :
    encodedPatternCost I v = (I.seqs.map fun s ↦ listBestAlignDist I.patLen s v).sum := rfl

/-- Well-formedness of an encoded CSP instance (`main.tex:66, 239`): nonempty list of pairwise
distinct sequences all of uniform length `n ≥ patLen`. -/
@[expose] def EncodedCSPInstance.WellFormed (I : EncodedCSPInstance) : Prop :=
  I.seqs ≠ [] ∧ (∃ n, I.patLen ≤ n ∧ ∀ s ∈ I.seqs, s.length = n) ∧ I.seqs.Nodup

/-- `v` is an optimal closest substring pattern of length `I.patLen` for `I`. -/
@[expose] def EncodedCSPInstance.IsOptPat (I : EncodedCSPInstance) (v : List ℕ) : Prop :=
  v.length = I.patLen ∧ ∀ w : List ℕ, w.length = I.patLen →
    encodedPatternCost I v ≤ encodedPatternCost I w

/-- Decision version of the Closest Substring Problem (Consensus Pattern Problem):
pairs `(I, K)` where `I` is well-formed and admits a pattern `v` of length `I.patLen` with
total Hamming distance at most `K`. -/
@[expose] def CSPDecision : Set (EncodedCSPInstance × ℕ) :=
  {p | p.1.WellFormed ∧ ∃ v : List ℕ, v.length = p.1.patLen ∧ encodedPatternCost p.1 v ≤ p.2}

/-- Membership characterization for `CSPDecision`. -/
theorem mem_cspDecision_iff (p : EncodedCSPInstance × ℕ) :
    p ∈ CSPDecision ↔
      p.1.WellFormed ∧ ∃ v : List ℕ, v.length = p.1.patLen ∧ encodedPatternCost p.1 v ≤ p.2 :=
  Iff.rfl

/-- Decision version of `Reopt-CSP_{M_+}` (Definition 1, `main.tex:242–245`). -/
@[expose] def ReoptCSPPlusDecision : Set (EncodedReoptPlus × ℕ) :=
  {q | q.1.orig.WellFormed ∧
       q.1.orig.IsOptPat q.1.optPat ∧
       q.1.newSeq ∉ q.1.orig.seqs ∧
       (∃ n, q.1.orig.patLen ≤ n ∧ (∀ s ∈ q.1.orig.seqs, s.length = n) ∧
         q.1.newSeq.length = n) ∧
       ∃ v' : List ℕ, v'.length = q.1.orig.patLen ∧
         encodedPatternCost ⟨q.1.orig.seqs ++ [q.1.newSeq], q.1.orig.patLen⟩ v' ≤ q.2}

/-- Membership characterization for `ReoptCSPPlusDecision`. -/
theorem mem_reoptCSPPlusDecision_iff (q : EncodedReoptPlus × ℕ) :
    q ∈ ReoptCSPPlusDecision ↔
      q.1.orig.WellFormed ∧
      q.1.orig.IsOptPat q.1.optPat ∧
      q.1.newSeq ∉ q.1.orig.seqs ∧
      (∃ n, q.1.orig.patLen ≤ n ∧ (∀ s ∈ q.1.orig.seqs, s.length = n) ∧
        q.1.newSeq.length = n) ∧
      ∃ v' : List ℕ, v'.length = q.1.orig.patLen ∧
        encodedPatternCost ⟨q.1.orig.seqs ++ [q.1.newSeq], q.1.orig.patLen⟩ v' ≤ q.2 :=
  Iff.rfl

/-- Decision version of `Reopt-CSP_{M_{k^+}}` (Definition 2, `main.tex:339–342`) for fixed `k`. -/
@[expose] def ReoptCSPKPlusDecision (k : ℕ) : Set (EncodedReoptKPlus × ℕ) :=
  {q | q.1.orig.WellFormed ∧
       q.1.orig.IsOptPat q.1.optPat ∧
       q.1.extra.length = k ∧
       q.1.extra.Nodup ∧
       (∀ s ∈ q.1.extra, s ∉ q.1.orig.seqs) ∧
       (∃ n, q.1.orig.patLen ≤ n ∧ (∀ s ∈ q.1.orig.seqs, s.length = n) ∧
         (∀ s ∈ q.1.extra, s.length = n)) ∧
       ∃ v' : List ℕ, v'.length = q.1.orig.patLen ∧
         encodedPatternCost ⟨q.1.orig.seqs ++ q.1.extra, q.1.orig.patLen⟩ v' ≤ q.2}

/-- Membership characterization for `ReoptCSPKPlusDecision`. -/
theorem mem_reoptCSPKPlusDecision_iff (k : ℕ) (q : EncodedReoptKPlus × ℕ) :
    q ∈ ReoptCSPKPlusDecision k ↔
      q.1.orig.WellFormed ∧
      q.1.orig.IsOptPat q.1.optPat ∧
      q.1.extra.length = k ∧
      q.1.extra.Nodup ∧
      (∀ s ∈ q.1.extra, s ∉ q.1.orig.seqs) ∧
      (∃ n, q.1.orig.patLen ≤ n ∧ (∀ s ∈ q.1.orig.seqs, s.length = n) ∧
        (∀ s ∈ q.1.extra, s.length = n)) ∧
      ∃ v' : List ℕ, v'.length = q.1.orig.patLen ∧
        encodedPatternCost ⟨q.1.orig.seqs ++ q.1.extra, q.1.orig.patLen⟩ v' ≤ q.2 :=
  Iff.rfl

/-! ### Elementary properties of `listHammingDist` and `listBestAlignDist` -/

theorem listHammingDist_nil_left (v : List ℕ) : listHammingDist [] v = 0 := rfl

theorem listHammingDist_cons (a b : ℕ) (u v : List ℕ) :
    listHammingDist (a :: u) (b :: v) = (if a ≠ b then 1 else 0) + listHammingDist u v := by
  unfold listHammingDist
  simp only [List.zip_cons_cons, List.filter_cons]
  by_cases h : a = b
  · simp [h]
  · simp [h, Nat.add_comm]

theorem listHammingDist_self (u : List ℕ) : listHammingDist u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [listHammingDist_cons, ih]

theorem listHammingDist_comm (u v : List ℕ) : listHammingDist u v = listHammingDist v u := by
  induction u generalizing v with
  | nil =>
    cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [listHammingDist_cons, listHammingDist_cons, ih v]
      by_cases h : a = b
      · simp [h]
      · simp [h, Ne.symm h]

theorem listHammingDist_le_left (u v : List ℕ) : listHammingDist u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [listHammingDist]
  | cons a u ih =>
    cases v with
    | nil => simp [listHammingDist]
    | cons b v =>
      rw [listHammingDist_cons, List.length_cons]
      have h := ih v
      split_ifs <;> omega

theorem listHammingDist_le_right (u v : List ℕ) : listHammingDist u v ≤ v.length := by
  rw [listHammingDist_comm]
  exact listHammingDist_le_left v u

theorem listHammingDist_triangle {u v w : List ℕ} (huv : u.length = v.length)
    (hvw : v.length = w.length) :
    listHammingDist u w ≤ listHammingDist u v + listHammingDist v w := by
  induction u generalizing v w with
  | nil => simp [listHammingDist]
  | cons a u ih =>
    cases v with
    | nil => simp at huv
    | cons b v =>
      cases w with
      | nil => simp at hvw
      | cons c w =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at huv hvw
        rw [listHammingDist_cons, listHammingDist_cons, listHammingDist_cons]
        have h := ih huv hvw
        by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c
        all_goals simp only [hab, hbc, hac, ne_eq, not_true_eq_false, not_false_eq_true,
          ↓reduceIte]; omega

theorem listHammingDist_append {u₁ u₂ v₁ v₂ : List ℕ} (hlen : u₁.length = v₁.length) :
    listHammingDist (u₁ ++ u₂) (v₁ ++ v₂) = listHammingDist u₁ v₁ + listHammingDist u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp [listHammingDist]
    | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases v₁ with
    | nil => simp at hlen
    | cons b v₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, listHammingDist_cons, ih hlen, Nat.add_assoc]

/-- Exact coordinatewise characterization of `listHammingDist` on equal-length lists. -/
theorem listHammingDist_eq_card_fin {u v : List ℕ} {l : ℕ}
    (hu : u.length = l) (hv : v.length = l) :
    listHammingDist u v =
      (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) ≠ v[j.1]'(by omega)).card := by
  induction l generalizing u v with
  | zero =>
    cases u <;> cases v
    · simp [listHammingDist]
    · simp at hv
    · simp at hu
    · simp at hu
  | succ l ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
        rw [listHammingDist_cons, ih hu hv]
        have hsplit : (Finset.univ.filter fun j : Fin (l + 1) ↦
            (a :: u)[j.1]'(by omega) ≠ (b :: v)[j.1]'(by omega)).card =
            (if a ≠ b then 1 else 0) +
              (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) ≠ v[j.1]'(by omega)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rfl
        exact hsplit.symm

/-- Number of matching coordinates plus `listHammingDist` equals `l`. -/
theorem listHammingDist_add_matches {u v : List ℕ} {l : ℕ}
    (hu : u.length = l) (hv : v.length = l) :
    listHammingDist u v +
      (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) = v[j.1]'(by omega)).card = l := by
  rw [listHammingDist_eq_card_fin hu hv]
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) ≠ v[j.1]'(by omega))
      (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) = v[j.1]'(by omega)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact h1 h2
  have hunion :
      (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) ≠ v[j.1]'(by omega)) ∪
      (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) = v[j.1]'(by omega)) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em _ |>.symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Bridge between `listHammingDist` and Mathlib's `hammingDist` on `Fin l → ℕ`. -/
theorem listHammingDist_eq_hammingDist {u v : List ℕ} {l : ℕ}
    (hu : u.length = l) (hv : v.length = l) :
    listHammingDist u v =
      hammingDist (fun j : Fin l ↦ u[j.1]'(by omega)) (fun j : Fin l ↦ v[j.1]'(by omega)) := by
  rw [listHammingDist_eq_card_fin hu hv]
  rfl

private theorem foldl_min_le_init (xs : List ℕ) (a : ℕ) : xs.foldl min a ≤ a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min a x)) (Nat.min_le_left a x)

private theorem foldl_min_le_of_mem {xs : List ℕ} {a x : ℕ} (hx : x ∈ xs) :
    xs.foldl min a ≤ x := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (foldl_min_le_init ys (min a x)) (Nat.min_le_right a x)
    · exact ih hmem

private theorem le_foldl_min_iff {xs : List ℕ} {a c : ℕ} :
    c ≤ xs.foldl min a ↔ c ≤ a ∧ ∀ x ∈ xs, c ≤ x := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem foldl_min_mem_or_eq (xs : List ℕ) (a : ℕ) :
    xs.foldl min a = a ∨ xs.foldl min a ∈ xs := by
  induction xs generalizing a with
  | nil => left; rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (min a y) with h | h
    · rw [h]
      by_cases hle : a ≤ y
      · left; exact Nat.min_eq_left hle
      · right; rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_self
    · right; exact List.mem_cons_of_mem y h

/-- `listBestAlignDist l s v` is bounded above by `listHammingDist v ((s.drop p).take l)` for
every valid starting offset `p < s.length - l + 1`. -/
theorem listBestAlignDist_le {l : ℕ} {s v : List ℕ} {p : ℕ} (hp : p < s.length - l + 1) :
    listBestAlignDist l s v ≤ listHammingDist v ((s.drop p).take l) := by
  unfold listBestAlignDist listSubstrings
  apply foldl_min_le_of_mem
  exact List.mem_map.mpr ⟨(s.drop p).take l,
    List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩, rfl⟩

/-- Lower bound characterization of `listBestAlignDist`: if every length-`l` substring of `s` has
Hamming distance at least `c` from `v`, and `c ≤ l`, then `c ≤ listBestAlignDist l s v`. -/
theorem le_listBestAlignDist {l c : ℕ} {s v : List ℕ} (hcl : c ≤ l)
    (h : ∀ p < s.length - l + 1, c ≤ listHammingDist v ((s.drop p).take l)) :
    c ≤ listBestAlignDist l s v := by
  unfold listBestAlignDist listSubstrings
  rw [le_foldl_min_iff]
  refine ⟨hcl, ?_⟩
  intro x hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  exact h p (List.mem_range.mp hp)

/-- Attainment of `listBestAlignDist`: when `v.length = l`, there exists an offset
`p < s.length - l + 1` achieving `listBestAlignDist l s v = listHammingDist v ((s.drop p).take l)`.
-/
theorem exists_listBestAlignDist {l : ℕ} {s v : List ℕ} (hv : v.length = l) :
    ∃ p < s.length - l + 1, listBestAlignDist l s v = listHammingDist v ((s.drop p).take l) := by
  unfold listBestAlignDist
  rcases foldl_min_mem_or_eq ((listSubstrings l s).map fun y ↦ listHammingDist v y) l with h | h
  · have h0 : 0 < s.length - l + 1 := Nat.succ_pos _
    have hle := listBestAlignDist_le (l := l) (s := s) (v := v) h0
    have hlen : listHammingDist v ((s.drop 0).take l) ≤ l := by
      have := listHammingDist_le_left v ((s.drop 0).take l)
      omega
    unfold listBestAlignDist at hle
    exact ⟨0, h0, by omega⟩
  · rcases List.mem_map.mp h with ⟨y, hy, heq⟩
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_range.mp hp, heq.symm⟩

theorem encodedPatternCost_append (seqs₁ seqs₂ : List (List ℕ)) (l : ℕ) (v : List ℕ) :
    encodedPatternCost ⟨seqs₁ ++ seqs₂, l⟩ v =
      encodedPatternCost ⟨seqs₁, l⟩ v + encodedPatternCost ⟨seqs₂, l⟩ v := by
  simp [encodedPatternCost, List.map_append, List.sum_append]

theorem encodedPatternCost_cons (s : List ℕ) (seqs : List (List ℕ)) (l : ℕ) (v : List ℕ) :
    encodedPatternCost ⟨s :: seqs, l⟩ v =
      listBestAlignDist l s v + encodedPatternCost ⟨seqs, l⟩ v := by
  simp [encodedPatternCost]

theorem encodedPatternCost_nil (l : ℕ) (v : List ℕ) :
    encodedPatternCost ⟨[], l⟩ v = 0 := rfl

/-! ### Polynomial-time computability of basic CSP primitives -/

theorem computableInPolyTime_listHammingDist :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ listHammingDist p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encUnary := by
  have hzip : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ p.1.zip p.2)
      (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.zip encNat encNat
  have hne : ComputableInPolyTime (fun q : Unit × (ℕ × ℕ) ↦ q.2.1 != q.2.2)
      (encPair encUnit (encPair encNat encNat)) encBool := by
    have hq2 := ComputableInPolyTime.snd encUnit (encPair encNat encNat)
    exact ComputableInPolyTime.bne (ComputableInPolyTime.fst' hq2) (ComputableInPolyTime.snd' hq2)
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × List ℕ ↦ (p.1.zip p.2).filter fun q ↦ q.1 != q.2)
      (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.filterWith hne (ComputableInPolyTime.const ()) hzip
  exact (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hfilt

theorem computableInPolyTime_listSubstrings :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ listSubstrings p.1 p.2)
      (encPair encUnary (encList encNat)) (encList (encList encNat)) := by
  have hl : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.1)
      (encPair encUnary (encList encNat)) encUnary :=
    ComputableInPolyTime.fst encUnary (encList encNat)
  have hs : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2)
      (encPair encUnary (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd encUnary (encList encNat)
  have hslen : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.length)
      (encPair encUnary (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hs
  have hcnt : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.length - p.1 + 1)
      (encPair encUnary (encList encNat)) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_sub' hslen hl)
      (ComputableInPolyTime.const 1)
  have hrng : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ List.range (p.2.length - p.1 + 1))
      (encPair encUnary (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp hcnt
  have hslice : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ (q.1.2.drop q.2).take q.1.1)
      (encPair (encPair encUnary (encList encNat)) encUnary) (encList encNat) := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary (encList encNat)) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair encUnary (encList encNat)) encUnary
    have hdrop := ComputableInPolyTime.listDropWithInput (ComputableInPolyTime.snd' hq1) hq2
    exact ComputableInPolyTime.listTakeWithInput hdrop (ComputableInPolyTime.fst' hq1)
  exact ComputableInPolyTime.mapWithInput hrng hslice

theorem computableInPolyTime_listBestAlignDist :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ listBestAlignDist p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) (encList encNat)) encUnary := by
  let encIn := encPair (encPair encUnary (encList encNat)) (encList encNat)
  have hp1 := ComputableInPolyTime.fst (encPair encUnary (encList encNat)) (encList encNat)
  have hp2 := ComputableInPolyTime.snd (encPair encUnary (encList encNat)) (encList encNat)
  have hl := ComputableInPolyTime.fst' hp1
  have hsubs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ listSubstrings p.1.1 p.1.2)
      encIn (encList (encList encNat)) :=
    computableInPolyTime_listSubstrings.comp hp1
  have hdist : ComputableInPolyTime
      (fun q : List ℕ × List ℕ ↦ listHammingDist q.1 q.2)
      (encPair (encList encNat) (encList encNat)) encUnary :=
    computableInPolyTime_listHammingDist
  have hdists : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ ↦
        (listSubstrings p.1.1 p.1.2).map fun y ↦ listHammingDist p.2 y)
      encIn (encList encUnary) :=
    ComputableInPolyTime.mapWith hdist hp2 hsubs
  have hfold := ComputableInPolyTime.foldl_of_bounded_growth
    (encIn := encIn) (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    hdists hl ComputableInPolyTime.unary_min (growth := 0) (fun state value ↦ by
      simp only [encUnary_apply, List.length_replicate, Nat.add_zero]
      exact Nat.min_le_left state value)
  exact hfold

theorem computableInPolyTime_encodedPatternCost :
    ComputableInPolyTime (fun p : EncodedCSPInstance × List ℕ ↦ encodedPatternCost p.1 p.2)
      (encPair encEncodedCSPInstance (encList encNat)) encNat := by
  let encIn := encPair encEncodedCSPInstance (encList encNat)
  have hI := ComputableInPolyTime.fst encEncodedCSPInstance (encList encNat)
  have hv := ComputableInPolyTime.snd encEncodedCSPInstance (encList encNat)
  have hseqs := encEncodedCSPInstance_seqs_polyTime hI
  have hl := encEncodedCSPInstance_patLen_polyTime hI
  have hpar : ComputableInPolyTime (fun p : EncodedCSPInstance × List ℕ ↦ (p.1.patLen, p.2))
      encIn (encPair encUnary (encList encNat)) := hl.pair hv
  have hterm : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List ℕ ↦ listBestAlignDist q.1.1 q.2 q.1.2)
      (encPair (encPair encUnary (encList encNat)) (encList encNat)) encNat := by
    let encQ := encPair (encPair encUnary (encList encNat)) (encList encNat)
    have hq1 := ComputableInPolyTime.fst (encPair encUnary (encList encNat)) (encList encNat)
    have hq2 := ComputableInPolyTime.snd (encPair encUnary (encList encNat)) (encList encNat)
    have harg : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × List ℕ ↦ ((q.1.1, q.2), q.1.2))
        encQ (encPair (encPair encUnary (encList encNat)) (encList encNat)) :=
      ((ComputableInPolyTime.fst' hq1).prod hq2).prod (ComputableInPolyTime.snd' hq1)
    exact ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_listBestAlignDist.comp harg)
  have hcosts : ComputableInPolyTime
      (fun p : EncodedCSPInstance × List ℕ ↦
        p.1.seqs.map fun s ↦ listBestAlignDist p.1.patLen s p.2)
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWith hterm hpar hseqs
  exact ComputableInPolyTime.binary_sum.comp hcosts

/-! ### Exact `O(l · n^2)` solver for `2`-sequence CSP (`main.tex:254`) -/

/-- Pick the cheaper of two candidate length-`l` patterns on `2`-sequence CSP `[s₁, s₂]`
(equivalently, pick `y₁` from `s₁` minimizing `listBestAlignDist l s₂ y₁`). -/
@[expose] def solveTwoSeqCSP (l : ℕ) (s₁ s₂ : List ℕ) : List ℕ :=
  let subs := listSubstrings l s₁
  let init := (s₁.take l, listBestAlignDist l s₂ (s₁.take l))
  (subs.foldl (fun acc y ↦
    let d := listBestAlignDist l s₂ y
    if d < acc.2 then (y, d) else acc) init).1

/-- Operation count model for `solveTwoSeqCSP` (`main.tex:254`):
checking all `(n - l + 1)^2` pairs of length-`l` substrings with `l` comparisons each takes
`l * (n - l + 1)^2 ≤ l * (n + 1)^2` operations (`O(l · n^2)`). -/
@[expose] def solveTwoSeqCSPOps (n l : ℕ) : ℕ := l * (numSubstrings n l) ^ 2

/-- `solveTwoSeqCSP` runs in `O(l · n^2)` operations (`main.tex:254`). -/
theorem solveTwoSeqCSPOps_le (n l : ℕ) : solveTwoSeqCSPOps n l ≤ l * (n + 1) ^ 2 := by
  unfold solveTwoSeqCSPOps
  exact Nat.mul_le_mul_left l (Nat.pow_le_pow_left (numSubstrings_le_succ n l) 2)

private theorem foldl_best_inv (l : ℕ) (s₂ : List ℕ) (xs : List (List ℕ)) (init : List ℕ × ℕ)
    (hinit_len : init.1.length = l)
    (hinit_cost : init.2 = listBestAlignDist l s₂ init.1)
    (hxs_len : ∀ y ∈ xs, y.length = l) :
    let res := xs.foldl (fun acc y ↦
      let d := listBestAlignDist l s₂ y
      if d < acc.2 then (y, d) else acc) init
    res.1.length = l ∧
    res.2 = listBestAlignDist l s₂ res.1 ∧
    res.2 ≤ init.2 ∧
    (∀ y ∈ xs, res.2 ≤ listBestAlignDist l s₂ y) ∧
    (res.1 = init.1 ∨ res.1 ∈ xs) := by
  induction xs generalizing init with
  | nil =>
    exact ⟨hinit_len, hinit_cost, le_rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | cons y ys ih =>
    have hy_len : y.length = l := hxs_len y List.mem_cons_self
    have hys_len : ∀ z ∈ ys, z.length = l := fun z hz ↦ hxs_len z (List.mem_cons_of_mem y hz)
    let d := listBestAlignDist l s₂ y
    let next := if d < init.2 then (y, d) else init
    have hnext_len : next.1.length = l := by
      dsimp only [next]
      split_ifs <;> assumption
    have hnext_cost : next.2 = listBestAlignDist l s₂ next.1 := by
      dsimp only [next, d]
      split_ifs <;> simp [hinit_cost]
    have hnext_le_init : next.2 ≤ init.2 := by
      dsimp only [next, d]
      split_ifs with h <;> omega
    have hnext_le_y : next.2 ≤ d := by
      dsimp only [next, d]
      split_ifs with h <;> omega
    have hih := ih next hnext_len hnext_cost hys_len
    simp only [List.foldl_cons]
    refine ⟨hih.1, hih.2.1, le_trans hih.2.2.1 hnext_le_init, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact le_trans hih.2.2.1 hnext_le_y
      · exact hih.2.2.2.1 z hmem
    · rcases hih.2.2.2.2 with heq | hmem
      · by_cases hlt : d < init.2
        · right
          have hnext_eq : next = (y, d) := by simp [next, hlt]
          change (ys.foldl _ next).1 ∈ y :: ys
          rw [heq, hnext_eq]
          exact List.mem_cons_self
        · left
          have hnext_eq : next = init := by simp [next, hlt]
          change (ys.foldl _ next).1 = init.1
          rw [heq, hnext_eq]
      · right; exact List.mem_cons_of_mem y hmem

/-- Exact optimality of `solveTwoSeqCSP` (`main.tex:254`): for any two sequences `s₁, s₂` of
length at least `l`, `solveTwoSeqCSP l s₁ s₂` is an optimal closest substring pattern of
`⟨[s₁, s₂], l⟩`. -/
theorem solveTwoSeqCSP_isOptPat {l : ℕ} {s₁ s₂ : List ℕ}
    (hs₁ : l ≤ s₁.length) (hs₂ : l ≤ s₂.length) :
    (⟨[s₁, s₂], l⟩ : EncodedCSPInstance).IsOptPat (solveTwoSeqCSP l s₁ s₂) := by
  have hsubs_len : ∀ y ∈ listSubstrings l s₁, y.length = l := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    have hp' := List.mem_range.mp hp
    rw [List.length_take, List.length_drop]
    omega
  have hinit_len : (s₁.take l).length = l := by rw [List.length_take]; omega
  have hinv := foldl_best_inv l s₂ (listSubstrings l s₁)
    (s₁.take l, listBestAlignDist l s₂ (s₁.take l))
    hinit_len rfl hsubs_len
  refine ⟨hinv.1, fun w hw ↦ ?_⟩
  -- Upper bound on encodedPatternCost ⟨[s₁, s₂], l⟩ (solveTwoSeqCSP l s₁ s₂):
  -- Since solveTwoSeqCSP l s₁ s₂ is a substring of s₁, its distance to s₁ is 0.
  have hmem_sub : solveTwoSeqCSP l s₁ s₂ ∈ listSubstrings l s₁ := by
    rcases hinv.2.2.2.2 with heq | hmem
    · change solveTwoSeqCSP l s₁ s₂ = s₁.take l at heq
      rw [heq]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), by simp⟩
    · exact hmem
  rcases List.mem_map.mp hmem_sub with ⟨p0, hp0, hp0_eq⟩
  have hd1_zero : listBestAlignDist l s₁ (solveTwoSeqCSP l s₁ s₂) = 0 := by
    have hle := listBestAlignDist_le (l := l) (s := s₁) (v := solveTwoSeqCSP l s₁ s₂)
      (List.mem_range.mp hp0)
    rw [hp0_eq, listHammingDist_self] at hle
    exact Nat.eq_zero_of_le_zero hle
  -- Lower bound on encodedPatternCost ⟨[s₁, s₂], l⟩ w via triangle inequality:
  obtain ⟨p₁, hp₁, hd1w⟩ := exists_listBestAlignDist (l := l) (s := s₁) hw
  obtain ⟨p₂, hp₂, hd2w⟩ := exists_listBestAlignDist (l := l) (s := s₂) hw
  let y₁ := (s₁.drop p₁).take l
  let y₂ := (s₂.drop p₂).take l
  have hy₁_len : y₁.length = l := by rw [List.length_take, List.length_drop]; omega
  have hy₂_len : y₂.length = l := by rw [List.length_take, List.length_drop]; omega
  have hy₁_mem : y₁ ∈ listSubstrings l s₁ :=
    List.mem_map.mpr ⟨p₁, List.mem_range.mpr hp₁, rfl⟩
  have hres_le : listBestAlignDist l s₂ (solveTwoSeqCSP l s₁ s₂) ≤ listBestAlignDist l s₂ y₁ := by
    have h1 : listBestAlignDist l s₂ (solveTwoSeqCSP l s₁ s₂) = _ := hinv.2.1.symm
    rw [h1]
    exact hinv.2.2.2.1 y₁ hy₁_mem
  have htri : listHammingDist y₁ y₂ ≤ listHammingDist w y₁ + listHammingDist w y₂ := by
    rw [listHammingDist_comm w y₁]
    exact listHammingDist_triangle (hy₁_len.trans hw.symm) (hw.trans hy₂_len.symm)
  have hle_s₂ : listBestAlignDist l s₂ y₁ ≤ listHammingDist y₁ y₂ :=
    listBestAlignDist_le hp₂
  simp only [encodedPatternCost_cons, encodedPatternCost_nil, add_zero, hd1_zero, zero_add]
  dsimp only [y₁, y₂] at hres_le htri hle_s₂
  omega

/-- `solveTwoSeqCSP` is polynomial-time computable in `CslibFrontier`'s multi-tape Turing machine
model (`main.tex:254`). -/
theorem computableInPolyTime_solveTwoSeqCSP :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ solveTwoSeqCSP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encPair encUnary (encList encNat)) (encList encNat)
  let encAcc := encPair (encList encNat) encUnary
  let encPar := encPair encUnary (encList encNat)
  have hp1 := ComputableInPolyTime.fst (encPair encUnary (encList encNat)) (encList encNat)
  have hs₂ := ComputableInPolyTime.snd (encPair encUnary (encList encNat)) (encList encNat)
  have hl := ComputableInPolyTime.fst' hp1
  have hs₁ := ComputableInPolyTime.snd' hp1
  have hpar : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ (p.1.1, p.2)) encIn encPar :=
    hl.pair hs₂
  have hsubs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ listSubstrings p.1.1 p.1.2)
      encIn (encList (encList encNat)) :=
    computableInPolyTime_listSubstrings.comp hp1
  have htake : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.1.2.take p.1.1)
      encIn (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hs₁ hl
  have hinitD : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ ↦ listBestAlignDist p.1.1 p.2 (p.1.2.take p.1.1))
      encIn encUnary :=
    computableInPolyTime_listBestAlignDist.comp (hpar.pair htake)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ ↦
        (p.1.2.take p.1.1, listBestAlignDist p.1.1 p.2 (p.1.2.take p.1.1)))
      encIn encAcc :=
    htake.pair hinitD
  let step : (ℕ × List ℕ) → (List ℕ × ℕ) → List ℕ → (List ℕ × ℕ) :=
    fun par acc y ↦
      let d := listBestAlignDist par.1 par.2 y
      if d < acc.2 then (y, d) else acc
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (List ℕ × ℕ)) × List ℕ ↦ step q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encAcc) (encList encNat)) encAcc := by
    let encQ := encPair (encPair encPar encAcc) (encList encNat)
    have hq1 := ComputableInPolyTime.fst (encPair encPar encAcc) (encList encNat)
    have hy := ComputableInPolyTime.snd (encPair encPar encAcc) (encList encNat)
    have hqpar := ComputableInPolyTime.fst' hq1
    have hqacc := ComputableInPolyTime.snd' hq1
    have hd : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (List ℕ × ℕ)) × List ℕ ↦ listBestAlignDist q.1.1.1 q.1.1.2 q.2)
        encQ encUnary :=
      computableInPolyTime_listBestAlignDist.comp (hqpar.pair hy)
    have hacc2 := ComputableInPolyTime.snd' hqacc
    have hlt : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (List ℕ × ℕ)) × List ℕ ↦
          decide (listBestAlignDist q.1.1.1 q.1.1.2 q.2 < q.1.2.2))
        encQ encBool := by
      have hsub := ComputableInPolyTime.unary_sub' hacc2 hd
      have hzero := ComputableInPolyTime.unary_beq hsub (ComputableInPolyTime.const 0)
      have hnot := ComputableInPolyTime.bool_not.comp hzero
      convert hnot using 1
      funext q
      by_cases h : listBestAlignDist q.1.1.1 q.1.1.2 q.2 < q.1.2.2
      · have hne : q.1.2.2 - listBestAlignDist q.1.1.1 q.1.1.2 q.2 ≠ 0 := by omega
        simp [h, hne]
      · have heq : q.1.2.2 - listBestAlignDist q.1.1.1 q.1.1.2 q.2 = 0 := by omega
        simp [h, heq]
    have hbranch : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (List ℕ × ℕ)) × List ℕ ↦
          (q.2, listBestAlignDist q.1.1.1 q.1.1.2 q.2))
        encQ encAcc := hy.pair hd
    have hite := ComputableInPolyTime.ite' (encC := encBool) hlt hbranch hqacc
    convert hite using 1
    funext q
    simp [step]
  -- Invariant: acc.1 is a contiguous slice of s₁ (hence encoded length ≤ |enc(s₁)|) and acc.2 ≤ l.
  let inv : ((ℕ × List ℕ) × List ℕ) → List (List ℕ) → (List ℕ × ℕ) → Prop :=
    fun p _ acc ↦
      (∃ idx, acc.1 = (p.1.2.drop idx).take p.1.1) ∧ acc.2 ≤ p.1.1
  have hlen_slice : ∀ (s : List ℕ) (i l : ℕ),
      (encList encNat ((s.drop i).take l)).length ≤ (encList encNat s).length := by
    intro s i l
    have h1 := length_encList_take_le encNat (s.drop i) l
    have h2 : (encList encNat (s.drop i)).length ≤ (encList encNat s).length := by
      have hsp := List.take_append_drop i s
      have heq := congrArg (fun xs ↦ (encList encNat xs).length) hsp
      rw [encList_append, List.length_append] at heq
      omega
    exact le_trans h1 h2
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encList encNat) (encB := encAcc)
    (encL := encList (encList encNat))
    hpar hsubs hinit hstep inv
    (fun p ↦ ⟨⟨0, by simp⟩, foldl_min_le_init _ _⟩)
    (fun p consumed state value hpref hinv ↦ by
      have hval_mem : value ∈ listSubstrings p.1.1 p.1.2 :=
        hpref.subset (by simp)
      rcases List.mem_map.mp hval_mem with ⟨idx, _, rfl⟩
      dsimp only [step]
      split_ifs with hlt
      · exact ⟨⟨idx, rfl⟩, le_trans (Nat.le_of_lt hlt) hinv.2⟩
      · exact hinv)
    (size := fun p ↦ 3 * (encIn p).length + 1)
    (PolyBounded.of_forall_le 4 1 fun p ↦ by simp; omega)
    (fun p _ state _ hinv ↦ by
      rcases hinv with ⟨⟨idx, hst⟩, hdle⟩
      have h1 : (encList encNat state.1).length ≤ (encList encNat p.1.2).length := by
        rw [hst]; exact hlen_slice p.1.2 idx p.1.1
      have h2 : (encUnary state.2).length ≤ (encUnary p.1.1).length := by
        simp only [encUnary_apply, List.length_replicate]; exact hdle
      have hacc : (encAcc state).length =
          2 * (encList encNat state.1).length + 1 + (encUnary state.2).length :=
        length_encPair state
      have hin : (encIn p).length =
          2 * (2 * (encUnary p.1.1).length + 1 + (encList encNat p.1.2).length) + 1 +
            (encList encNat p.2).length := by
        simp only [encIn, length_encPair]
      omega)
  exact ComputableInPolyTime.fst' hfold.1

/-! ### Symbol clamping and iterative Cook/Turing reduction (`main.tex:252–256`) -/

/-- Replace any symbol in `v.take l` that does not occur in any sequence of `seqs` by `0`.
This preserves or improves the alignment cost on `⟨seqs, l⟩` while bounding the encoded length
of the pattern polynomially in `(seqs, l)`. -/
@[expose] def clampPattern (seqs : List (List ℕ)) (l : ℕ) (v : List ℕ) : List ℕ :=
  (v.take l).map fun c ↦ if seqs.any (fun s ↦ s.any (fun a ↦ a == c)) then c else 0

private theorem listHammingDist_clamp_le (seqs : List (List ℕ)) (u y : List ℕ)
    (hy : ∀ a ∈ y, ∃ s ∈ seqs, a ∈ s) :
    listHammingDist
      (u.map fun c ↦ if seqs.any (fun s ↦ s.any (fun a ↦ a == c)) then c else 0) y ≤
      listHammingDist u y := by
  induction u generalizing y with
  | nil => simp [listHammingDist]
  | cons c u ih =>
    cases y with
    | nil => simp [listHammingDist]
    | cons a y =>
      simp only [List.map_cons, listHammingDist_cons]
      have htail := ih y fun b hb ↦ hy b (List.mem_cons_of_mem a hb)
      by_cases hocc : seqs.any (fun s ↦ s.any (fun x ↦ x == c)) = true
      · simp only [hocc, ↓reduceIte]
        omega
      · simp only [hocc, Bool.false_eq_true, ↓reduceIte]
        have hne : c ≠ a := by
          rintro rfl
          obtain ⟨s, hs, ha⟩ := hy c List.mem_cons_self
          have htrue : seqs.any (fun t ↦ t.any (fun x ↦ x == c)) = true :=
            List.any_eq_true.mpr ⟨s, hs, List.any_eq_true.mpr ⟨c, ha, by simp⟩⟩
          exact hocc htrue
        simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
        split_ifs <;> omega

/-- Clamping unused symbols never increases the total alignment cost of a length-`patLen` pattern.
-/
theorem encodedPatternCost_clampPattern_le (I : EncodedCSPInstance) {v : List ℕ}
    (hv : v.length = I.patLen) :
    encodedPatternCost I (clampPattern I.seqs I.patLen v) ≤ encodedPatternCost I v := by
  have htake : v.take I.patLen = v := List.take_of_length_le (le_of_eq hv)
  have hsub : ∀ s ∈ I.seqs,
      listBestAlignDist I.patLen s (clampPattern I.seqs I.patLen v) ≤
        listBestAlignDist I.patLen s v := by
    intro s hs
    obtain ⟨p, hp, hdist⟩ := exists_listBestAlignDist (l := I.patLen) (s := s) hv
    rw [hdist]
    refine le_trans (listBestAlignDist_le hp) ?_
    unfold clampPattern
    rw [htake]
    refine listHammingDist_clamp_le I.seqs v ((s.drop p).take I.patLen) fun a ha ↦ ?_
    exact ⟨s, hs, List.mem_of_mem_drop (List.mem_of_mem_take ha)⟩
  unfold encodedPatternCost
  have hsum : ∀ xs : List (List ℕ), (∀ s ∈ xs, s ∈ I.seqs) →
      (xs.map fun s ↦ listBestAlignDist I.patLen s (clampPattern I.seqs I.patLen v)).sum ≤
        (xs.map fun s ↦ listBestAlignDist I.patLen s v).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons s xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hsub s (hxs s List.mem_cons_self)
      have h2 := ih fun t ht ↦ hxs t (List.mem_cons_of_mem s ht)
      omega
  exact hsum I.seqs fun _ hs ↦ hs

theorem clampPattern_length {seqs : List (List ℕ)} {l : ℕ} {v : List ℕ} (hv : v.length = l) :
    (clampPattern seqs l v).length = l := by
  unfold clampPattern
  rw [List.length_map, List.length_take]
  omega

private theorem length_enc_le_length_encList {α : Type} (enc : α ↪ List Bool) {l : List α}
    {x : α} (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [length_encList]
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have h := ih hmem
      rw [length_encList] at h
      omega

private theorem computableInPolyTime_clampPattern :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ clampPattern p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) (encList encNat))
      (encList encNat) := by
  let encP := encPair (encList (encList encNat)) encUnary
  let encIn := encPair encP (encList encNat)
  have hp1 := ComputableInPolyTime.fst encP (encList encNat)
  have hv := ComputableInPolyTime.snd encP (encList encNat)
  have hseqs := ComputableInPolyTime.fst' hp1
  have hl := ComputableInPolyTime.snd' hp1
  have htake : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ p.2.take p.1.2) encIn (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hv hl
  have hocc_inner : ComputableInPolyTime
      (fun q : ℕ × List ℕ ↦ q.2.any fun a ↦ a == q.1)
      (encPair encNat (encList encNat)) encBool := by
    have hq1 := ComputableInPolyTime.fst encNat (encList encNat)
    have hq2 := ComputableInPolyTime.snd encNat (encList encNat)
    have heq : ComputableInPolyTime (fun r : ℕ × ℕ ↦ r.2 == r.1)
        (encPair encNat encNat) encBool :=
      ComputableInPolyTime.beq (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat)
    exact ComputableInPolyTime.anyWith heq hq1 hq2
  have hocc : ComputableInPolyTime
      (fun q : List (List ℕ) × ℕ ↦ q.1.any fun s ↦ s.any fun a ↦ a == q.2)
      (encPair (encList (encList encNat)) encNat) encBool := by
    have hq1 := ComputableInPolyTime.fst (encList (encList encNat)) encNat
    have hq2 := ComputableInPolyTime.snd (encList (encList encNat)) encNat
    exact ComputableInPolyTime.anyWith hocc_inner hq2 hq1
  have hsym : ComputableInPolyTime
      (fun q : List (List ℕ) × ℕ ↦
        if q.1.any (fun s ↦ s.any fun a ↦ a == q.2) = true then q.2 else 0)
      (encPair (encList (encList encNat)) encNat) encNat :=
    ComputableInPolyTime.ite' (encC := encBool) hocc
      (ComputableInPolyTime.snd (encList (encList encNat)) encNat)
      (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.mapWith hsym hseqs htake

/-- Validity predicate for an instance of `Reopt-CSP_{M_+}` (`main.tex:242–245`). -/
@[expose] def IsValidReoptPlus (q : EncodedReoptPlus) : Prop :=
  q.orig.WellFormed ∧
  q.orig.IsOptPat q.optPat ∧
  q.newSeq ∉ q.orig.seqs ∧
  (∃ n, q.orig.patLen ≤ n ∧ (∀ s ∈ q.orig.seqs, s.length = n) ∧ q.newSeq.length = n)

/-- Iterative Cook/Turing reduction solving arbitrary CSP instances using any solver `reopt` for
`Reopt-CSP_{M_+}` (`main.tex:252–256`): solve the first two sequences in `O(l · n^2)` via
`solveTwoSeqCSP`, then iteratively incorporate each remaining sequence via `reopt`. -/
@[expose] def solveCSPFromReopt (reopt : EncodedReoptPlus → List ℕ) (I : EncodedCSPInstance) :
    List ℕ :=
  if I.seqs.length < 2 then
    if I.seqs.isEmpty then List.replicate I.patLen 0
    else (I.seqs.headD []).take I.patLen
  else
    let s₁ := I.seqs.headD []
    let s₂ := I.seqs.tail.headD []
    let rest := I.seqs.tail.tail
    let init : List (List ℕ) × List ℕ := ([s₁, s₂], solveTwoSeqCSP I.patLen s₁ s₂)
    (rest.foldl (fun acc s ↦
      let nextSeqs := acc.1 ++ [s]
      let nextV := clampPattern nextSeqs I.patLen (reopt ⟨⟨acc.1, I.patLen⟩, acc.2, s⟩)
      (nextSeqs, nextV)) init).2

/-- Correctness of the iterative Cook/Turing reduction (`main.tex:252–256`): whenever `reopt`
returns an optimal pattern on every valid `Reopt-CSP_{M_+}` instance, `solveCSPFromReopt reopt`
returns an optimal pattern on every well-formed CSP instance `I`. -/
theorem solveCSPFromReopt_isOptPat (reopt : EncodedReoptPlus → List ℕ)
    (hopt : ∀ q, IsValidReoptPlus q →
      (⟨q.orig.seqs ++ [q.newSeq], q.orig.patLen⟩ : EncodedCSPInstance).IsOptPat (reopt q))
    {I : EncodedCSPInstance} (hI : I.WellFormed) :
    I.IsOptPat (solveCSPFromReopt reopt I) := by
  rcases hI with ⟨hne, ⟨n, hln, hlen⟩, hnodup⟩
  cases hseqs : I.seqs with
  | nil => exact absurd hseqs hne
  | cons s₁ tail₁ =>
    cases tail₁ with
    | nil =>
      -- Single sequence: `s₁.take I.patLen` has cost 0, hence is optimal.
      have hs₁_len : s₁.length = n := hlen s₁ (by rw [hseqs]; exact List.mem_cons_self)
      have hsolve : solveCSPFromReopt reopt I = s₁.take I.patLen := by
        unfold solveCSPFromReopt
        simp [hseqs]
      rw [hsolve]
      refine ⟨by rw [List.length_take]; omega, fun w _ ↦ ?_⟩
      have hd0 : listBestAlignDist I.patLen s₁ (s₁.take I.patLen) = 0 := by
        have hle := listBestAlignDist_le (l := I.patLen) (s := s₁) (v := s₁.take I.patLen)
          (p := 0) (Nat.succ_pos _)
        simp only [List.drop_zero, listHammingDist_self] at hle
        exact Nat.eq_zero_of_le_zero hle
      have hcost0 : encodedPatternCost I (s₁.take I.patLen) = 0 := by
        cases I with
        | mk seqs l =>
          dsimp only at hseqs
          subst hseqs
          simp [encodedPatternCost_cons, encodedPatternCost_nil, hd0]
      omega
    | cons s₂ rest =>
      have hs₁_len : s₁.length = n := hlen s₁ (by rw [hseqs]; exact List.mem_cons_self)
      have hs₂_len : s₂.length = n :=
        hlen s₂ (by rw [hseqs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hsolve : solveCSPFromReopt reopt I =
          (rest.foldl (fun acc s ↦
            let nextSeqs := acc.1 ++ [s]
            let nextV := clampPattern nextSeqs I.patLen (reopt ⟨⟨acc.1, I.patLen⟩, acc.2, s⟩)
            (nextSeqs, nextV)) ([s₁, s₂], solveTwoSeqCSP I.patLen s₁ s₂)).2 := by
        unfold solveCSPFromReopt
        simp [hseqs]
      rw [hsolve]
      have hstep_inv : ∀ (xs accSeqs : List (List ℕ)) (accV : List ℕ),
          (accSeqs ++ xs).Nodup →
          accSeqs ≠ [] →
          (∀ s ∈ accSeqs, s.length = n) →
          (∀ s ∈ xs, s.length = n) →
          (⟨accSeqs, I.patLen⟩ : EncodedCSPInstance).IsOptPat accV →
          let res := xs.foldl (fun acc s ↦
            let nextSeqs := acc.1 ++ [s]
            let nextV := clampPattern nextSeqs I.patLen (reopt ⟨⟨acc.1, I.patLen⟩, acc.2, s⟩)
            (nextSeqs, nextV)) (accSeqs, accV)
          res.1 = accSeqs ++ xs ∧
            (⟨accSeqs ++ xs, I.patLen⟩ : EncodedCSPInstance).IsOptPat res.2 := by
        intro xs
        induction xs with
        | nil =>
          intro accSeqs accV _ _ _ _ haccOpt
          simp [haccOpt]
        | cons s xs ih =>
          intro accSeqs accV hnd haccNe haccLen hxsLen haccOpt
          simp only [List.foldl_cons]
          have hs_not_mem : s ∉ accSeqs := by
            intro hs_in
            have hnd' := List.nodup_append.mp hnd
            exact hnd'.2.2 s hs_in s List.mem_cons_self rfl
          have hacc_nd : accSeqs.Nodup := (List.nodup_append.mp hnd).1
          have hs_len : s.length = n := hxsLen s List.mem_cons_self
          have hvalid : IsValidReoptPlus ⟨⟨accSeqs, I.patLen⟩, accV, s⟩ :=
            ⟨⟨haccNe, ⟨n, hln, haccLen⟩, hacc_nd⟩, haccOpt, hs_not_mem, ⟨n, hln, haccLen, hs_len⟩⟩
          have hreoptOpt :
              (⟨accSeqs ++ [s], I.patLen⟩ : EncodedCSPInstance).IsOptPat
                (reopt ⟨⟨accSeqs, I.patLen⟩, accV, s⟩) :=
            hopt _ hvalid
          have hclampOpt :
              (⟨accSeqs ++ [s], I.patLen⟩ : EncodedCSPInstance).IsOptPat
                (clampPattern (accSeqs ++ [s]) I.patLen
                  (reopt ⟨⟨accSeqs, I.patLen⟩, accV, s⟩)) := by
            refine ⟨clampPattern_length hreoptOpt.1, fun w hw ↦ ?_⟩
            exact le_trans
              (encodedPatternCost_clampPattern_le ⟨accSeqs ++ [s], I.patLen⟩ hreoptOpt.1)
              (hreoptOpt.2 w hw)
          have hnd_next : ((accSeqs ++ [s]) ++ xs).Nodup := by
            simpa [List.append_assoc] using hnd
          have haccLen_next : ∀ t ∈ accSeqs ++ [s], t.length = n := by
            intro t ht
            rcases List.mem_append.mp ht with ht | ht
            · exact haccLen t ht
            · rw [List.mem_singleton.mp ht]; exact hs_len
          have hres := ih (accSeqs ++ [s])
            (clampPattern (accSeqs ++ [s]) I.patLen (reopt ⟨⟨accSeqs, I.patLen⟩, accV, s⟩))
            hnd_next (by simp) haccLen_next
            (fun t ht ↦ hxsLen t (List.mem_cons_of_mem s ht)) hclampOpt
          simpa [List.append_assoc] using hres
      have hinitOpt : (⟨[s₁, s₂], I.patLen⟩ : EncodedCSPInstance).IsOptPat
          (solveTwoSeqCSP I.patLen s₁ s₂) :=
        solveTwoSeqCSP_isOptPat (by omega) (by omega)
      have hnd' : ([s₁, s₂] ++ rest).Nodup := by simpa [hseqs] using hnodup
      have hres := hstep_inv rest [s₁, s₂] (solveTwoSeqCSP I.patLen s₁ s₂) hnd' (by simp)
        (fun s hs ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> assumption)
        (fun s hs ↦
          hlen s (by rw [hseqs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
        hinitOpt
      have hIeq : (⟨[s₁, s₂] ++ rest, I.patLen⟩ : EncodedCSPInstance) = I := by
        cases I with
        | mk seqs l =>
          dsimp only at hseqs
          subst hseqs
          rfl
      rw [hIeq] at hres
      exact hres.2

private theorem mem_solveTwoSeqCSP_mem_left {l : ℕ} {s₁ s₂ : List ℕ} {x : ℕ}
    (hx : x ∈ solveTwoSeqCSP l s₁ s₂) : x ∈ s₁ := by
  have hinv : ∀ (xs : List (List ℕ)) (init : List ℕ × ℕ),
      (∀ a ∈ init.1, a ∈ s₁) →
      (∀ y ∈ xs, ∀ a ∈ y, a ∈ s₁) →
      ∀ a ∈ (xs.foldl (fun acc y ↦
        let d := listBestAlignDist l s₂ y
        if d < acc.2 then (y, d) else acc) init).1, a ∈ s₁ := by
    intro xs
    induction xs with
    | nil => intro init h _; exact h
    | cons y ys ih =>
      intro init hinit hxs
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun z hz ↦ hxs z (List.mem_cons_of_mem y hz))
      split_ifs
      · exact hxs y List.mem_cons_self
      · exact hinit
  unfold solveTwoSeqCSP at hx
  refine hinv (listSubstrings l s₁) (s₁.take l, listBestAlignDist l s₂ (s₁.take l))
    (fun a ha ↦ List.mem_of_mem_take ha) (fun y hy a ha ↦ ?_) x hx
  rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
  exact List.mem_of_mem_drop (List.mem_of_mem_take ha)

private theorem length_solveTwoSeqCSP_le (l : ℕ) (s₁ s₂ : List ℕ) :
    (solveTwoSeqCSP l s₁ s₂).length ≤ s₁.length := by
  have hinv : ∀ (xs : List (List ℕ)) (init : List ℕ × ℕ),
      init.1.length ≤ s₁.length →
      (∀ y ∈ xs, y.length ≤ s₁.length) →
      (xs.foldl (fun acc y ↦
        let d := listBestAlignDist l s₂ y
        if d < acc.2 then (y, d) else acc) init).1.length ≤ s₁.length := by
    intro xs
    induction xs with
    | nil => intro init h _; exact h
    | cons y ys ih =>
      intro init hinit hxs
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun z hz ↦ hxs z (List.mem_cons_of_mem y hz))
      split_ifs
      · exact hxs y List.mem_cons_self
      · exact hinit
  unfold solveTwoSeqCSP
  refine hinv (listSubstrings l s₁) (s₁.take l, listBestAlignDist l s₂ (s₁.take l))
    (by simp) (fun y hy ↦ ?_)
  rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
  rw [List.length_take, List.length_drop]
  omega

/-- If `reopt` runs in polynomial time, then `solveCSPFromReopt reopt` runs in polynomial time
(`main.tex:252–257`). -/
theorem computableInPolyTime_solveCSPFromReopt (reopt : EncodedReoptPlus → List ℕ)
    (hpoly : ComputableInPolyTime reopt encEncodedReoptPlus (encList encNat)) :
    ComputableInPolyTime (solveCSPFromReopt reopt) encEncodedCSPInstance (encList encNat) := by
  let encIn := encEncodedCSPInstance
  let encAcc := encPair (encList (encList encNat)) (encList encNat)
  have hseqs : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs)
      encIn (encList (encList encNat)) :=
    encEncodedCSPInstance_seqs_polyTime ComputableInPolyTime.id'
  have hl : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.patLen) encIn encUnary :=
    encEncodedCSPInstance_patLen_polyTime ComputableInPolyTime.id'
  have hlen : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hseqs
  have hlt2 : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ decide (I.seqs.length < 2))
      encIn encBool := by
    have hsub := ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 2) hlen
    have hz := ComputableInPolyTime.unary_beq hsub (ComputableInPolyTime.const 0)
    have hnot := ComputableInPolyTime.bool_not.comp hz
    convert hnot using 1
    funext I
    by_cases h : I.seqs.length < 2
    · have hne : 2 - I.seqs.length ≠ 0 := by omega
      simp [h, hne]
    · have heq : 2 - I.seqs.length = 0 := by omega
      simp [h, heq]
  have hempty : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs.isEmpty) encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hseqs
  have hs₁ : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs.headD [])
      encIn (encList encNat) :=
    (ComputableInPolyTime.headD (encA := encList encNat) []).comp hseqs
  have htail₁ : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs.tail)
      encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.listTail (encList encNat)).comp hseqs
  have hs₂ : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs.tail.headD [])
      encIn (encList encNat) :=
    (ComputableInPolyTime.headD (encA := encList encNat) []).comp htail₁
  have hrest : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs.tail.tail)
      encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.listTail (encList encNat)).comp htail₁
  have hrep : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ List.replicate I.patLen 0)
      encIn (encList encNat) :=
    ComputableInPolyTime.replicate hl (ComputableInPolyTime.const 0)
  have htake1 : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ (I.seqs.headD []).take I.patLen)
      encIn (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hs₁ hl
  have hshort : ComputableInPolyTime
      (fun I : EncodedCSPInstance ↦
        if I.seqs.isEmpty = true then List.replicate I.patLen 0
        else (I.seqs.headD []).take I.patLen)
      encIn (encList encNat) :=
    ComputableInPolyTime.ite' (encC := encBool) hempty hrep htake1
  have hpair12 : ComputableInPolyTime
      (fun I : EncodedCSPInstance ↦ [I.seqs.headD [], I.seqs.tail.headD []])
      encIn (encList (encList encNat)) :=
    ComputableInPolyTime.cons' hs₁
      (ComputableInPolyTime.cons' hs₂ (ComputableInPolyTime.const []))
  have htwo : ComputableInPolyTime
      (fun I : EncodedCSPInstance ↦
        solveTwoSeqCSP I.patLen (I.seqs.headD []) (I.seqs.tail.headD []))
      encIn (encList encNat) :=
    computableInPolyTime_solveTwoSeqCSP.comp ((hl.prod hs₁).prod hs₂)
  have hinit : ComputableInPolyTime
      (fun I : EncodedCSPInstance ↦
        ([I.seqs.headD [], I.seqs.tail.headD []],
          solveTwoSeqCSP I.patLen (I.seqs.headD []) (I.seqs.tail.headD [])))
      encIn encAcc :=
    hpair12.pair htwo
  let step : ℕ → (List (List ℕ) × List ℕ) → List ℕ → (List (List ℕ) × List ℕ) :=
    fun l acc s ↦
      let nextSeqs := acc.1 ++ [s]
      let nextV := clampPattern nextSeqs l (reopt ⟨⟨acc.1, l⟩, acc.2, s⟩)
      (nextSeqs, nextV)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (List (List ℕ) × List ℕ)) × List ℕ ↦ step q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encAcc) (encList encNat)) encAcc := by
    let encQ := encPair (encPair encUnary encAcc) (encList encNat)
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encAcc) (encList encNat)
    have hs := ComputableInPolyTime.snd (encPair encUnary encAcc) (encList encNat)
    have hql := ComputableInPolyTime.fst' hq1
    have hqacc := ComputableInPolyTime.snd' hq1
    have hqseqs := ComputableInPolyTime.fst' hqacc
    have hqv := ComputableInPolyTime.snd' hqacc
    have hnextSeqs : ComputableInPolyTime
        (fun q : (ℕ × (List (List ℕ) × List ℕ)) × List ℕ ↦ q.1.2.1 ++ [q.2])
        encQ (encList (encList encNat)) :=
      (ComputableInPolyTime.listAppend (encList encNat)).comp
        (hqseqs.pair (ComputableInPolyTime.cons' hs (ComputableInPolyTime.const [])))
    have horig : ComputableInPolyTime
        (fun q : (ℕ × (List (List ℕ) × List ℕ)) × List ℕ ↦
          (⟨q.1.2.1, q.1.1⟩ : EncodedCSPInstance))
        encQ encEncodedCSPInstance :=
      encEncodedCSPInstance_mk_polyTime hqseqs hql
    have hreoptIn : ComputableInPolyTime
        (fun q : (ℕ × (List (List ℕ) × List ℕ)) × List ℕ ↦
          (⟨⟨q.1.2.1, q.1.1⟩, q.1.2.2, q.2⟩ : EncodedReoptPlus))
        encQ encEncodedReoptPlus :=
      encEncodedReoptPlus_mk_polyTime horig hqv hs
    have hreoptOut : ComputableInPolyTime
        (fun q : (ℕ × (List (List ℕ) × List ℕ)) × List ℕ ↦
          reopt ⟨⟨q.1.2.1, q.1.1⟩, q.1.2.2, q.2⟩)
        encQ (encList encNat) :=
      hpoly.comp hreoptIn
    have hnextV : ComputableInPolyTime
        (fun q : (ℕ × (List (List ℕ) × List ℕ)) × List ℕ ↦
          clampPattern (q.1.2.1 ++ [q.2]) q.1.1 (reopt ⟨⟨q.1.2.1, q.1.1⟩, q.1.2.2, q.2⟩))
        encQ (encList encNat) :=
      computableInPolyTime_clampPattern.comp ((hnextSeqs.prod hql).prod hreoptOut)
    exact hnextSeqs.pair hnextV
  let inv : EncodedCSPInstance → List (List ℕ) → (List (List ℕ) × List ℕ) → Prop :=
    fun I consumed acc ↦
      acc.1 = [I.seqs.headD [], I.seqs.tail.headD []] ++ consumed ∧
      (∀ x ∈ acc.2,
        (encNat x).length ≤ (encList (encList encNat) I.seqs).length + (encNat 0).length) ∧
      acc.2.length ≤ I.patLen + (I.seqs.headD []).length
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encUnary) (encA := encList encNat) (encB := encAcc)
    (encL := encList (encList encNat))
    hl hrest hinit hstep inv
    (fun I ↦ by
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        have hxs₁ : x ∈ I.seqs.headD [] := mem_solveTwoSeqCSP_mem_left hx
        cases hI : I.seqs with
        | nil => simp [hI] at hxs₁
        | cons a l =>
          simp only [hI, List.headD_cons] at hxs₁
          have h1 : (encNat x).length ≤ (encList encNat a).length :=
            length_enc_le_length_encList encNat hxs₁
          have h2 : (encList encNat a).length ≤ (encList (encList encNat) (a :: l)).length :=
            length_enc_le_length_encList (encList encNat) List.mem_cons_self
          omega
      · dsimp only
        have hle := length_solveTwoSeqCSP_le I.patLen (I.seqs.headD []) (I.seqs.tail.headD [])
        omega)
    (fun I consumed state value hpref hinv ↦ by
      have hsub : [I.seqs.headD [], I.seqs.tail.headD []] ++ (consumed ++ [value]) <+: I.seqs := by
        cases hI : I.seqs with
        | nil =>
          simp only [hI, List.tail_nil] at hpref
          have hnil := List.prefix_nil.mp hpref
          simp at hnil
        | cons a l =>
          cases l with
          | nil =>
            simp only [hI, List.tail_cons, List.tail_nil] at hpref
            have hnil := List.prefix_nil.mp hpref
            simp at hnil
          | cons b rest =>
            simp only [hI, List.tail_cons] at hpref
            simp only [List.headD_cons, List.tail_cons, List.cons_append, List.nil_append]
            exact List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, hpref⟩⟩
      dsimp only [step]
      refine ⟨by rw [hinv.1, List.append_assoc], ?_, ?_⟩
      · intro x hx
        unfold clampPattern at hx
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        by_cases hocc :
            (state.1 ++ [value]).any (fun s ↦ s.any fun a ↦ a == c) = true
        · simp only [hocc, ↓reduceIte]
          rcases List.any_eq_true.mp hocc with ⟨s, hs, hc⟩
          rcases List.any_eq_true.mp hc with ⟨a, ha, hac⟩
          have hac_eq : a = c := beq_iff_eq.mp hac
          subst hac_eq
          have hs_in : s ∈ I.seqs := by
            apply hsub.subset
            simpa [hinv.1, List.append_assoc] using hs
          have h1 := length_enc_le_length_encList encNat ha
          have h2 := length_enc_le_length_encList (encList encNat) hs_in
          omega
        · simp only [hocc, Bool.false_eq_true, ↓reduceIte]
          omega
      · unfold clampPattern
        rw [List.length_map, List.length_take]
        omega)
    (size := fun I ↦
      2 * ((encList (encList encNat) I.seqs).length + 4) + 1 +
        (I.patLen + (I.seqs.headD []).length) *
          (2 * ((encList (encList encNat) I.seqs).length + (encNat 0).length) + 1))
    (by
      let c0 := (encNat 0).length
      refine PolyBounded.of_forall_le (4 * (2 * c0 + 5) + 20) 2 fun I ↦ ?_
      have hInLen : (encIn I).length =
          2 * (encList (encList encNat) I.seqs).length + 1 + I.patLen := by
        change (encPair (encList (encList encNat)) encUnary (I.seqs, I.patLen)).length = _
        simp
      have hhd_le : (I.seqs.headD []).length ≤ (encList (encList encNat) I.seqs).length := by
        cases hI : I.seqs with
        | nil => simp
        | cons a l =>
          simp only [List.headD_cons]
          have h1 : a.length ≤ (encList encNat a).length := length_le_length_encList encNat a
          have h2 := length_enc_le_length_encList (encList encNat) (l := a :: l) List.mem_cons_self
          omega
      set N := (encIn I).length
      set S := (encList (encList encNat) I.seqs).length
      have hS_le : S ≤ N := by omega
      have hP_le : I.patLen ≤ N := by omega
      have hterm1 : 2 * (S + 4) + 1 ≤ 2 * N + 9 := by omega
      have hterm2 : (I.patLen + (I.seqs.headD []).length) * (2 * (S + c0) + 1) ≤
          (2 * N) * (2 * N + 2 * c0 + 1) := by
        exact Nat.mul_le_mul (by omega) (by omega)
      have hsq : (2 * N) * (2 * N + 2 * c0 + 1) ≤ (4 * c0 + 6) * (N + 1) ^ 2 := by
        have h1 : 2 * N ≤ 2 * (N + 1) := by omega
        have h2 : 2 * N + 2 * c0 + 1 ≤ (2 * c0 + 3) * (N + 1) := by nlinarith
        calc (2 * N) * (2 * N + 2 * c0 + 1)
            ≤ (2 * (N + 1)) * ((2 * c0 + 3) * (N + 1)) := Nat.mul_le_mul h1 h2
          _ = (4 * c0 + 6) * (N + 1) ^ 2 := by ring
      have hlin : 2 * N + 9 ≤ 11 * (N + 1) ^ 2 := by nlinarith
      have hcomb : (4 * c0 + 6) * (N + 1) ^ 2 + 11 * (N + 1) ^ 2 ≤
          (4 * (2 * c0 + 5) + 20) * (N + 1) ^ 2 := by
        have hcoef : 4 * c0 + 6 + 11 ≤ 4 * (2 * c0 + 5) + 20 := by omega
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right ((N + 1) ^ 2) hcoef
      change 2 * (S + 4) + 1 + (I.patLen + (I.seqs.headD []).length) * (2 * (S + c0) + 1) ≤ _
      omega)
    (fun I consumed state hpref hinv ↦ by
      rw [length_encPair]
      have hacc1_le : (encList (encList encNat) state.1).length ≤
          (encList (encList encNat) I.seqs).length + 4 := by
        rw [hinv.1]
        cases hI : I.seqs with
        | nil =>
          simp only [hI, List.tail_nil] at hpref
          have hnil := List.prefix_nil.mp hpref
          subst hnil
          simp
        | cons a l =>
          cases l with
          | nil =>
            simp only [hI, List.tail_cons, List.tail_nil] at hpref
            have hnil := List.prefix_nil.mp hpref
            subst hnil
            simp [length_encList]
          | cons b rest =>
            simp only [hI, List.tail_cons] at hpref
            have hpref_all : [a, b] ++ consumed <+: a :: b :: rest :=
              List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, hpref⟩⟩
            have hsub := length_encList_sublist (encList encNat) hpref_all.sublist
            simpa [List.headD_cons, List.tail_cons] using Nat.le_trans hsub (Nat.le_add_right _ 4)
      have hacc2_le : (encList encNat state.2).length ≤
          (I.patLen + (I.seqs.headD []).length) *
            (2 * ((encList (encList encNat) I.seqs).length + (encNat 0).length) + 1) := by
        have h1 := length_encList_le encNat state.2 hinv.2.1
        exact le_trans h1 (Nat.mul_le_mul_right _ hinv.2.2)
      omega)
  have hlong := ComputableInPolyTime.snd' hfold.1
  have hite := ComputableInPolyTime.ite' (encC := encBool) hlt2 hshort hlong
  convert hite using 1
  funext I
  simp [solveCSPFromReopt, step]

/-- Computable Boolean verifier for `EncodedCSPInstance.WellFormed`. -/
@[expose] def isWellFormedBool (I : EncodedCSPInstance) : Bool :=
  !I.seqs.isEmpty &&
  decide (I.patLen ≤ (I.seqs.headD []).length) &&
  (I.seqs.all fun s ↦ s.length == (I.seqs.headD []).length) &&
  decide I.seqs.Nodup

theorem isWellFormedBool_eq_true_iff (I : EncodedCSPInstance) :
    isWellFormedBool I = true ↔ I.WellFormed := by
  unfold isWellFormedBool EncodedCSPInstance.WellFormed
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hne, hle⟩, hall⟩, hnd⟩
    exact ⟨hne, ⟨(I.seqs.headD []).length, hle, hall⟩, hnd⟩
  · rintro ⟨hne, ⟨n, hln, hlen⟩, hnd⟩
    cases hseqs : I.seqs with
    | nil => exact absurd hseqs hne
    | cons a l =>
      have ha : a.length = n := hlen a (by rw [hseqs]; exact List.mem_cons_self)
      simp only [List.headD_cons, ha]
      rw [hseqs] at hnd
      refine ⟨⟨⟨by simp, hln⟩, fun s hs ↦ ?_⟩, hnd⟩
      exact hlen s (by rw [hseqs]; exact hs)

theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime isWellFormedBool encEncodedCSPInstance encBool := by
  let encIn := encEncodedCSPInstance
  have hseqs : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.seqs)
      encIn (encList (encList encNat)) :=
    encEncodedCSPInstance_seqs_polyTime ComputableInPolyTime.id'
  have hl : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ I.patLen) encIn encUnary :=
    encEncodedCSPInstance_patLen_polyTime ComputableInPolyTime.id'
  have hne : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ !I.seqs.isEmpty) encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hseqs)
  have hhdLen : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ (I.seqs.headD []).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.headD (encA := encList encNat) []).comp hseqs)
  have hle : ComputableInPolyTime
      (fun I : EncodedCSPInstance ↦ decide (I.patLen ≤ (I.seqs.headD []).length))
      encIn encBool := by
    have hsub := ComputableInPolyTime.unary_sub' hl hhdLen
    have hz := ComputableInPolyTime.unary_beq hsub (ComputableInPolyTime.const 0)
    convert hz using 1
    funext I
    by_cases h : I.patLen ≤ (I.seqs.headD []).length
    · have heq : I.patLen - (I.seqs.headD []).length = 0 := by omega
      simp only [h, heq, decide_true, beq_self_eq_true]
    · have hne' : I.patLen - (I.seqs.headD []).length ≠ 0 := by omega
      have hbeq : (I.patLen - (I.seqs.headD []).length == 0) = false := beq_false_of_ne hne'
      simp only [h, decide_false, hbeq]
  have hall : ComputableInPolyTime
      (fun I : EncodedCSPInstance ↦ I.seqs.all fun s ↦ s.length == (I.seqs.headD []).length)
      encIn encBool := by
    have htest : ComputableInPolyTime
        (fun q : ℕ × List ℕ ↦ q.2.length == q.1)
        (encPair encUnary (encList encNat)) encBool :=
      ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.length_list encNat).comp
          (ComputableInPolyTime.snd encUnary (encList encNat)))
        (ComputableInPolyTime.fst encUnary (encList encNat))
    exact ComputableInPolyTime.allWith htest hhdLen hseqs
  have hnd : ComputableInPolyTime (fun I : EncodedCSPInstance ↦ decide I.seqs.Nodup)
      encIn encBool :=
    ComputableInPolyTime.decide_nodup hseqs
  have h1 := ComputableInPolyTime.bool_and' hne hle
  have h2 := ComputableInPolyTime.bool_and' h1 hall
  exact ComputableInPolyTime.bool_and' h2 hnd

/-- Paper's Cook/Turing reduction for **Theorem 2** (`thm:hard`, `main.tex:251–258`):
if `Reopt-CSP_{M_+}` admits a polynomial-time exact solver `reopt`, then `CSPDecision ∈ P`. -/
theorem cspDecision_mem_P_of_polyTime_reoptSolver
    (reopt : EncodedReoptPlus → List ℕ)
    (hpoly : ComputableInPolyTime reopt encEncodedReoptPlus (encList encNat))
    (hopt : ∀ q, IsValidReoptPlus q →
      (⟨q.orig.seqs ++ [q.newSeq], q.orig.patLen⟩ : EncodedCSPInstance).IsOptPat (reopt q)) :
    CSPDecision ∈ P (encPair encEncodedCSPInstance encNat) := by
  let encIn := encPair encEncodedCSPInstance encNat
  let dec : EncodedCSPInstance × ℕ → Bool := fun p ↦
    isWellFormedBool p.1 && decide (encodedPatternCost p.1 (solveCSPFromReopt reopt p.1) ≤ p.2)
  refine ⟨dec, ?_, ?_⟩
  · have hI := ComputableInPolyTime.fst encEncodedCSPInstance encNat
    have hK := ComputableInPolyTime.snd encEncodedCSPInstance encNat
    have hwf := computableInPolyTime_isWellFormedBool.comp hI
    have hsol := (computableInPolyTime_solveCSPFromReopt reopt hpoly).comp hI
    have hcost := computableInPolyTime_encodedPatternCost.comp (hI.pair hsol)
    have hle := ComputableInPolyTime.binary_le' hcost hK
    exact ComputableInPolyTime.bool_and' hwf hle
  · intro ⟨I, K⟩
    simp only [CSPDecision, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
      isWellFormedBool_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, v, hvlen, hvle⟩
      have hvopt := solveCSPFromReopt_isOptPat reopt hopt hwf
      exact ⟨hwf, le_trans (hvopt.2 v hvlen) hvle⟩
    · rintro ⟨hwf, hle⟩
      have hvopt := solveCSPFromReopt_isOptPat reopt hopt hwf
      exact ⟨hwf, solveCSPFromReopt reopt I, hvopt.1, hle⟩

end Papers.arxiv_1603_02457
