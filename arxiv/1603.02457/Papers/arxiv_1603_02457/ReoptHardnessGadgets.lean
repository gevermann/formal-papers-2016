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

public import Papers.arxiv_1603_02457.EncodedCSP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Reduction Gadgets for NP-Hardness of CSP and Reoptimization

This module defines the sequence gadgets (`anchorSeq`, `litBlock`, `clauseSeq`, `addedSeq`) and
proves their exact alignment bounds, counting inequalities, and polynomial-time computability.
They are assembled in `Papers.arxiv_1603_02457.ReoptHardness` to prove **Theorem 2**
(`thm:hard`, `main.tex:247–258`) and its `M_{k^+}` generalization (`main.tex:343`).

## Main definitions

* `Papers.arxiv_1603_02457.anchorSeq`: anchor sequence `2^A bit^N sep^(2·cMax·l) 9^l`.
* `Papers.arxiv_1603_02457.litBlock`: literal block `2^A ++ w_lit` encoding one SAT literal.
* `Papers.arxiv_1603_02457.clauseSeq`: clause sequence separating `litBlock`s by `sep^l` blocks
  and ending with the decoy block `9^l`.
* `Papers.arxiv_1603_02457.addedSeq`: added sequence `2^A 3^N sep^((2·cMax+1)·l)` forbidding the
  decoy symbol `9` and forcing `2^A ++ {0, 1}^N`.

## Main results

* `Papers.arxiv_1603_02457.anchorSeq_dist_ge` and
  `Papers.arxiv_1603_02457.anchorSeq_dist_ge_of_misplaced_two`: anchor lower bounds forcing
  exact symbol counts and prefix alignment `2^A`.
* `Papers.arxiv_1603_02457.clauseSeq_cost_ge_and_sat`: clause alignment lower bound `≥ N - 1`
  with equality iff a literal of the clause is satisfied.
* `Papers.arxiv_1603_02457.computableInPolyTime_anchorSeq`,
  `Papers.arxiv_1603_02457.computableInPolyTime_addedSeq`,
  `Papers.arxiv_1603_02457.computableInPolyTime_clauseSeq`: polynomial-time gadget builders.
-/

public section

namespace Papers.arxiv_1603_02457

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Gadget definitions -/

/-- Anchor sequence `2^A bit^N sep^(2·cMax·(A+N)) 9^(A+N)`. -/
@[expose] def anchorSeq (bit A N cMax sep : ℕ) : List ℕ :=
  List.replicate A 2 ++ List.replicate N bit ++
    List.replicate (2 * cMax * (A + N)) sep ++ List.replicate (A + N) 9

/-- Literal block encoding `(x, pol)` over distinct variable list `vars`: `2^A` followed by a
length-`vars.length` vector with `1`/`0` at `x` and `3` elsewhere. -/
@[expose] def litBlock (vars : List ℕ) (A : ℕ) (lit : Literal ℕ) : List ℕ :=
  List.replicate A 2 ++
    vars.map fun y ↦ if y == lit.1 then (if lit.2 then 1 else 0) else 3

/-- Clause sequence consisting of `litBlock`s separated by `sep^(A+N)` blocks, padded to
`(2·cMax + 1)·(A+N)` symbols with `sep`, and ending with the decoy block `9^(A+N)`. -/
@[expose] def clauseSeq (vars : List ℕ) (A cMax sep : ℕ) (C : Clause ℕ) : List ℕ :=
  let l := A + vars.length
  C.flatMap (fun lit ↦ litBlock vars A lit ++ List.replicate l sep) ++
    List.replicate ((2 * cMax + 1 - 2 * C.length) * l) sep ++ List.replicate l 9

/-- Added sequence `2^A 3^N sep^((2·cMax+1)·(A+N))`, containing neither `0`, `1`, nor `9`. -/
@[expose] def addedSeq (A N cMax sep : ℕ) : List ℕ :=
  List.replicate A 2 ++ List.replicate N 3 ++ List.replicate ((2 * cMax + 1) * (A + N)) sep

/-! ### Elementary list, drop, and counting lemmas -/

private theorem drop_append_right {α : Type*} {l₁ l₂ : List α} {n : ℕ} (h : l₁.length ≤ n) :
    (l₁ ++ l₂).drop n = l₂.drop (n - l₁.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem two_mul_add_two_eq (c l : ℕ) : (2 * c + 2) * l = (2 * c + 1) * l + l := by
  ring

private theorem two_mul_add_two_sub (c l : ℕ) : (2 * c + 2) * l - l = (2 * c + 1) * l := by
  rw [two_mul_add_two_eq, Nat.add_sub_cancel]

private theorem count_sublist_le (a : ℕ) {xs ys : List ℕ} (h : List.Sublist xs ys) :
    xs.count a ≤ ys.count a :=
  List.Sublist.count_le a h

private theorem count_drop_take_le (s : List ℕ) (p l a : ℕ) :
    ((s.drop p).take l).count a ≤ s.count a :=
  count_sublist_le a ((List.take_sublist l (s.drop p)).trans (List.drop_sublist p s))

theorem length_anchorSeq (bit A N cMax sep : ℕ) :
    (anchorSeq bit A N cMax sep).length = (2 * cMax + 2) * (A + N) := by
  unfold anchorSeq
  simp only [List.length_append, List.length_replicate]
  ring

/-- The length-`(A + N)` prefix of `anchorSeq bit A N cMax sep` is `2^A bit^N`. -/
theorem take_anchorSeq (bit A N cMax sep : ℕ) :
    ((anchorSeq bit A N cMax sep).drop 0).take (A + N) =
      List.replicate A 2 ++ List.replicate N bit := by
  unfold anchorSeq
  rw [List.drop_zero,
    List.take_append_of_le_length (by simp),
    List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

theorem length_litBlock (vars : List ℕ) (A : ℕ) (lit : Literal ℕ) :
    (litBlock vars A lit).length = A + vars.length := by
  unfold litBlock
  simp

theorem length_clauseSeq {vars : List ℕ} {A cMax sep : ℕ} {C : Clause ℕ}
    (hC : C.length ≤ cMax) :
    (clauseSeq vars A cMax sep C).length = (2 * cMax + 2) * (A + vars.length) := by
  unfold clauseSeq
  simp only [List.length_append, List.length_replicate, List.length_flatMap]
  have hmap : (C.map fun lit ↦ (litBlock vars A lit).length + (A + vars.length)) =
      List.replicate C.length (2 * (A + vars.length)) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_map, List.getElem_replicate, length_litBlock]
    ring
  rw [hmap, List.sum_replicate, smul_eq_mul]
  have hle : 2 * C.length ≤ 2 * cMax + 1 := by omega
  have hsub : (2 * cMax + 1 - 2 * C.length) * (A + vars.length) +
      2 * C.length * (A + vars.length) = (2 * cMax + 1) * (A + vars.length) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  calc C.length * (2 * (A + vars.length)) +
        (2 * cMax + 1 - 2 * C.length) * (A + vars.length) + (A + vars.length)
      = (2 * cMax + 1 - 2 * C.length) * (A + vars.length) +
          2 * C.length * (A + vars.length) + (A + vars.length) := by ring
    _ = (2 * cMax + 1) * (A + vars.length) + (A + vars.length) := by rw [hsub]
    _ = (2 * cMax + 2) * (A + vars.length) := by ring

theorem length_addedSeq (A N cMax sep : ℕ) :
    (addedSeq A N cMax sep).length = (2 * cMax + 2) * (A + N) := by
  unfold addedSeq
  simp only [List.length_append, List.length_replicate]
  ring

theorem anchorSeq_getElem_at_l {bit A N cMax sep : ℕ} (hcMax : 1 ≤ cMax) (hl : 1 ≤ A + N) :
    (anchorSeq bit A N cMax sep)[A + N]'(by rw [length_anchorSeq]; nlinarith) = sep := by
  have hlen1 : (List.replicate A 2 ++ List.replicate N bit).length = A + N := by simp
  have hpos : 0 < 2 * cMax * (A + N) := by nlinarith
  have heq : anchorSeq bit A N cMax sep =
      (List.replicate A 2 ++ List.replicate N bit) ++
        (List.replicate (2 * cMax * (A + N)) sep ++ List.replicate (A + N) 9) := by
    unfold anchorSeq; simp [List.append_assoc]
  have h1 : (List.replicate A 2 ++ List.replicate N bit).length ≤ A + N := by omega
  have h2 : 0 < (List.replicate (2 * cMax * (A + N)) sep).length := by simp; omega
  simp only [heq, List.getElem_append_right h1, hlen1, Nat.sub_self,
    List.getElem_append_left h2, List.getElem_replicate]

theorem clauseSeq_getElem_at_l {vars : List ℕ} {A cMax sep : ℕ} {C : Clause ℕ}
    (hCne : C ≠ []) (hC : C.length ≤ cMax) (hl : 1 ≤ A + vars.length) :
    (clauseSeq vars A cMax sep C)[A + vars.length]'(by
      rw [length_clauseSeq hC]
      have : 1 ≤ cMax := by
        cases C with
        | nil => exact absurd rfl hCne
        | cons _ _ => simp at hC; omega
      nlinarith) = sep := by
  cases C with
  | nil => exact absurd rfl hCne
  | cons lit rest =>
    have heq : clauseSeq vars A cMax sep (lit :: rest) =
        litBlock vars A lit ++
          (List.replicate (A + vars.length) sep ++
            (rest.flatMap (fun lt ↦ litBlock vars A lt ++ List.replicate (A + vars.length) sep) ++
              List.replicate ((2 * cMax + 1 - 2 * (lit :: rest).length) * (A + vars.length)) sep ++
              List.replicate (A + vars.length) 9)) := by
      unfold clauseSeq
      simp [List.flatMap_cons, List.append_assoc]
    have hlb : (litBlock vars A lit).length = A + vars.length := length_litBlock vars A lit
    have h1 : (litBlock vars A lit).length ≤ A + vars.length := by omega
    have h2 : 0 < (List.replicate (A + vars.length) sep).length := by simp; omega
    simp only [heq, List.getElem_append_right h1, hlb, Nat.sub_self,
      List.getElem_append_left h2, List.getElem_replicate]

theorem addedSeq_getElem_at_l {A N cMax sep : ℕ} (hl : 1 ≤ A + N) :
    (addedSeq A N cMax sep)[A + N]'(by rw [length_addedSeq]; nlinarith) = sep := by
  have hlen1 : (List.replicate A 2 ++ List.replicate N 3).length = A + N := by simp
  have hpos : 0 < (2 * cMax + 1) * (A + N) := by nlinarith
  have heq : addedSeq A N cMax sep =
      (List.replicate A 2 ++ List.replicate N 3) ++
        List.replicate ((2 * cMax + 1) * (A + N)) sep := by
    unfold addedSeq; simp [List.append_assoc]
  have h1 : (List.replicate A 2 ++ List.replicate N 3).length ≤ A + N := by omega
  simp only [heq, List.getElem_append_right h1, hlen1, Nat.sub_self, List.getElem_replicate]

theorem count_eq_card_fin (u : List ℕ) {l : ℕ} (hu : u.length = l) (a : ℕ) :
    u.count a = (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) = a).card := by
  induction l generalizing u with
  | zero =>
    cases u with
    | nil => simp
    | cons _ _ => simp at hu
  | succ l ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
      rw [List.count_cons, ih u hu]
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      by_cases hba : b = a
      · simp only [Fin.val_zero, List.getElem_cons_zero, hba, ↓reduceIte,
          Fin.val_succ, List.getElem_cons_succ, beq_self_eq_true, Nat.add_comm]
      · have hba' : (b == a) = false := beq_false_of_ne hba
        simp only [Fin.val_zero, List.getElem_cons_zero, hba, ↓reduceIte,
          Fin.val_succ, List.getElem_cons_succ, hba', Bool.false_eq_true, zero_add, add_zero]

theorem list_count_partition (v : List ℕ) :
    v.length = v.count 2 + v.count 0 + v.count 1 +
      v.countP (fun a ↦ decide (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2)) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.length_cons, List.count_cons, List.countP_cons]
    by_cases h0 : a = 0
    · subst h0
      simp only [show (0 == 2) = false by decide, show (0 == 0) = true by decide,
        show (0 == 1) = false by decide,
        show decide (0 ≠ 0 ∧ 0 ≠ 1 ∧ 0 ≠ 2) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases h1 : a = 1
      · subst h1
        simp only [show (1 == 2) = false by decide, show (1 == 0) = false by decide,
          show (1 == 1) = true by decide,
          show decide (1 ≠ 0 ∧ 1 ≠ 1 ∧ 1 ≠ 2) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        omega
      · by_cases h2 : a = 2
        · subst h2
          simp only [show (2 == 2) = true by decide, show (2 == 0) = false by decide,
            show (2 == 1) = false by decide,
            show decide (2 ≠ 0 ∧ 2 ≠ 1 ∧ 2 ≠ 2) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          omega
        · have hb0 : (a == 0) = false := beq_false_of_ne h0
          have hb1 : (a == 1) = false := beq_false_of_ne h1
          have hb2 : (a == 2) = false := beq_false_of_ne h2
          have hd : decide (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2) = true :=
            decide_eq_true ⟨h0, h1, h2⟩
          simp only [hb0, hb1, hb2, hd, Bool.false_eq_true, ↓reduceIte]
          omega

theorem sum_count_nodup_le_countP (v : List ℕ) (P : ℕ → Bool) {xs : List ℕ}
    (hnd : xs.Nodup) (hP : ∀ x ∈ xs, P x = true) :
    (xs.map fun x ↦ v.count x).sum ≤ v.countP P := by
  induction v with
  | nil =>
    have h0 : (xs.map fun x ↦ ([] : List ℕ).count x) = List.replicate xs.length 0 := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp
    rw [h0, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
    exact Nat.zero_le _
  | cons a v ih =>
    simp only [List.count_cons, List.countP_cons]
    have hsplit : (xs.map fun x ↦ v.count x + if (a == x) = true then 1 else 0).sum =
        (xs.map fun x ↦ v.count x).sum + (xs.map fun x ↦ if a = x then 1 else 0).sum := by
      clear ih hnd hP
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihy]
        simp only [beq_iff_eq]
        omega
    rw [hsplit]
    have hhead : (xs.map fun x ↦ if a = x then 1 else 0).sum ≤ if P a = true then 1 else 0 := by
      by_cases ha : a ∈ xs
      · have hPa : P a = true := hP a ha
        simp only [hPa, ↓reduceIte]
        have hsum_eq : ∀ ys : List ℕ, ys.Nodup →
            (ys.map fun x ↦ if a = x then 1 else 0).sum ≤ 1 := by
          intro ys hys
          induction ys with
          | nil => simp
          | cons y ys ihy =>
            rw [List.nodup_cons] at hys
            simp only [List.map_cons, List.sum_cons]
            by_cases hay : a = y
            · subst hay
              have hzero : (ys.map fun x ↦ if a = x then 1 else 0).sum = 0 := by
                have hrep : (ys.map fun x ↦ if a = x then 1 else 0) =
                    List.replicate ys.length 0 := by
                  apply List.ext_getElem (by simp)
                  intro i hi _
                  simp only [List.getElem_map, List.getElem_replicate]
                  have hne : a ≠ ys[i]'(by simpa using hi) := fun h ↦ hys.1 (h ▸ List.getElem_mem _)
                  simp [hne]
                rw [hrep, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
              simp [hzero]
            · simp only [hay, ↓reduceIte, zero_add]
              exact ihy hys.2
        exact hsum_eq xs hnd
      · have hzero : (xs.map fun x ↦ if a = x then 1 else 0).sum = 0 := by
          have hrep : (xs.map fun x ↦ if a = x then 1 else 0) = List.replicate xs.length 0 := by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.getElem_map, List.getElem_replicate]
            have hne : a ≠ xs[i]'(by simpa using hi) := fun h ↦ ha (h ▸ List.getElem_mem _)
            simp [hne]
          rw [hrep, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
        rw [hzero]
        exact Nat.zero_le _
    omega

theorem matches_le_sum_min_counts {u y : List ℕ} {l : ℕ}
    (hu : u.length = l) (hy : y.length = l) {allowed : List ℕ}
    (hall : ∀ a ∈ y, a ∈ allowed) :
    (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) = y[j.1]'(by omega)).card ≤
      (allowed.map fun a ↦ min (u.count a) (y.count a)).sum := by
  have hsub : ∀ xs : List ℕ,
      (Finset.univ.filter fun j : Fin l ↦
        u[j.1]'(by omega) = y[j.1]'(by omega) ∧ y[j.1]'(by omega) ∈ xs).card ≤
      (xs.map fun a ↦ min (u.count a) (y.count a)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hunion :
          (Finset.univ.filter fun j : Fin l ↦
            u[j.1]'(by omega) = y[j.1]'(by omega) ∧ y[j.1]'(by omega) ∈ a :: xs) ⊆
          (Finset.univ.filter fun j : Fin l ↦
            u[j.1]'(by omega) = a ∧ y[j.1]'(by omega) = a) ∪
          (Finset.univ.filter fun j : Fin l ↦
            u[j.1]'(by omega) = y[j.1]'(by omega) ∧ y[j.1]'(by omega) ∈ xs) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hj
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj.2 with rfl | hmem
        · left; exact ⟨hj.1, rfl⟩
        · right; exact ⟨hj.1, hmem⟩
      have hcard_a : (Finset.univ.filter fun j : Fin l ↦
          u[j.1]'(by omega) = a ∧ y[j.1]'(by omega) = a).card ≤ min (u.count a) (y.count a) := by
        rw [le_min_iff, count_eq_card_fin u hu a, count_eq_card_fin y hy a]
        constructor
        · exact Finset.card_le_card fun j hj ↦ by simp_all
        · exact Finset.card_le_card fun j hj ↦ by simp_all
      calc (Finset.univ.filter fun j : Fin l ↦
              u[j.1]'(by omega) = y[j.1]'(by omega) ∧ y[j.1]'(by omega) ∈ a :: xs).card
          ≤ ((Finset.univ.filter fun j : Fin l ↦
              u[j.1]'(by omega) = a ∧ y[j.1]'(by omega) = a) ∪
            (Finset.univ.filter fun j : Fin l ↦
              u[j.1]'(by omega) = y[j.1]'(by omega) ∧ y[j.1]'(by omega) ∈ xs)).card :=
            Finset.card_le_card hunion
        _ ≤ (Finset.univ.filter fun j : Fin l ↦
              u[j.1]'(by omega) = a ∧ y[j.1]'(by omega) = a).card +
            (Finset.univ.filter fun j : Fin l ↦
              u[j.1]'(by omega) = y[j.1]'(by omega) ∧ y[j.1]'(by omega) ∈ xs).card :=
            Finset.card_union_le _ _
        _ ≤ min (u.count a) (y.count a) + (xs.map fun b ↦ min (u.count b) (y.count b)).sum :=
            Nat.add_le_add hcard_a ih
  have heq : (Finset.univ.filter fun j : Fin l ↦ u[j.1]'(by omega) = y[j.1]'(by omega)) =
      (Finset.univ.filter fun j : Fin l ↦
        u[j.1]'(by omega) = y[j.1]'(by omega) ∧ y[j.1]'(by omega) ∈ allowed) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
    intro _
    exact hall _ (List.getElem_mem _)
  rw [heq]
  exact hsub allowed

private theorem countP_eq_card_fin (P : ℕ → Bool) :
    ∀ {l : ℕ} {u : List ℕ} (hu : u.length = l),
      u.countP P = (Finset.univ.filter fun j : Fin l ↦ P (u[j.1]'(by omega)) = true).card := by
  intro l
  induction l with
  | zero =>
    intro u hu
    cases u with
    | nil => simp
    | cons _ _ => simp at hu
  | succ l ih =>
    intro u hu
    cases u with
    | nil => simp at hu
    | cons b u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
      rw [List.countP_cons, ih hu]
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      by_cases hPb : P b = true
      · simp only [Fin.val_zero, List.getElem_cons_zero, hPb, ↓reduceIte,
          Fin.val_succ, List.getElem_cons_succ, Nat.add_comm]
      · have hPb' : P b = false := Bool.eq_false_iff.mpr hPb
        simp only [Fin.val_zero, List.getElem_cons_zero, hPb', Bool.false_eq_true, ↓reduceIte,
          Fin.val_succ, List.getElem_cons_succ, zero_add, add_zero]

theorem listHammingDist_ge_of_disjoint_pred {u y : List ℕ} {l : ℕ}
    (hu : u.length = l) (hy : y.length = l) (P : ℕ → Bool)
    (hdisj : ∀ a ∈ y, P a = false) :
    u.countP P ≤ listHammingDist u y := by
  rw [listHammingDist_eq_card_fin hu hy, countP_eq_card_fin P hu]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  intro heq
  have hf := hdisj _ (List.getElem_mem (by omega : j.1 < y.length))
  rw [← heq] at hf
  simp [hj] at hf

/-! ### Completeness (upper-bound) gadget lemmas -/

theorem anchorSeq_cost_zero_pat9 (bit A N cMax sep : ℕ) :
    listBestAlignDist (A + N) (anchorSeq bit A N cMax sep) (List.replicate (A + N) 9) = 0 := by
  have hp : (2 * cMax + 1) * (A + N) < (anchorSeq bit A N cMax sep).length - (A + N) + 1 := by
    rw [length_anchorSeq, two_mul_add_two_sub]
    exact Nat.lt_succ_self _
  have hle := listBestAlignDist_le (l := A + N) (s := anchorSeq bit A N cMax sep)
    (v := List.replicate (A + N) 9) hp
  have hpref : (List.replicate A 2 ++ List.replicate N bit ++
      List.replicate (2 * cMax * (A + N)) sep).length = (2 * cMax + 1) * (A + N) := by
    simp only [List.length_append, List.length_replicate]; ring
  have hdrop : (anchorSeq bit A N cMax sep).drop ((2 * cMax + 1) * (A + N)) =
      List.replicate (A + N) 9 := by
    unfold anchorSeq
    rw [drop_append_right (by omega), hpref, Nat.sub_self, List.drop_zero]
  rw [hdrop, List.take_of_length_le (by simp), listHammingDist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

theorem clauseSeq_cost_zero_pat9 {vars : List ℕ} {A cMax sep : ℕ} {C : Clause ℕ}
    (hC : C.length ≤ cMax) :
    listBestAlignDist (A + vars.length) (clauseSeq vars A cMax sep C)
      (List.replicate (A + vars.length) 9) = 0 := by
  have hlen := length_clauseSeq (vars := vars) (A := A) (cMax := cMax) (sep := sep) hC
  have hp : (2 * cMax + 1) * (A + vars.length) <
      (clauseSeq vars A cMax sep C).length - (A + vars.length) + 1 := by
    rw [hlen, two_mul_add_two_sub]
    exact Nat.lt_succ_self _
  have hle := listBestAlignDist_le (l := A + vars.length) (s := clauseSeq vars A cMax sep C)
    (v := List.replicate (A + vars.length) 9) hp
  have hpref : (C.flatMap (fun lit ↦ litBlock vars A lit ++ List.replicate (A + vars.length) sep) ++
      List.replicate ((2 * cMax + 1 - 2 * C.length) * (A + vars.length)) sep).length =
      (2 * cMax + 1) * (A + vars.length) := by
    have htotal := hlen
    unfold clauseSeq at htotal
    rw [List.length_append, List.length_replicate] at htotal
    have hsub := two_mul_add_two_sub cMax (A + vars.length)
    omega
  have hdrop : (clauseSeq vars A cMax sep C).drop ((2 * cMax + 1) * (A + vars.length)) =
      List.replicate (A + vars.length) 9 := by
    unfold clauseSeq
    rw [drop_append_right (by omega), hpref, Nat.sub_self, List.drop_zero]
  rw [hdrop, List.take_of_length_le (by simp), listHammingDist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

theorem listHammingDist_assign_anchor (vars : List ℕ) (σ : ℕ → Bool) (A : ℕ) :
    listHammingDist (List.replicate A 2 ++ vars.map fun x ↦ if σ x then 1 else 0)
        (List.replicate A 2 ++ List.replicate vars.length 0) +
      listHammingDist (List.replicate A 2 ++ vars.map fun x ↦ if σ x then 1 else 0)
        (List.replicate A 2 ++ List.replicate vars.length 1) = vars.length := by
  rw [listHammingDist_append (by simp), listHammingDist_append (by simp),
    listHammingDist_self, zero_add, zero_add]
  induction vars with
  | nil => simp [listHammingDist_nil_left]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, listHammingDist_cons]
    cases σ x <;> simp <;> omega

private theorem listHammingDist_assign_litBlock {vars : List ℕ} (σ : ℕ → Bool) (A : ℕ)
    {lit : Literal ℕ} (hmem : lit.1 ∈ vars) (hsat : σ lit.1 = lit.2) :
    listHammingDist (List.replicate A 2 ++ vars.map fun x ↦ if σ x then 1 else 0)
      (litBlock vars A lit) ≤ vars.length - 1 := by
  unfold litBlock
  rw [listHammingDist_append (by simp), listHammingDist_self, zero_add]
  induction vars with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.map_cons, List.length_cons, listHammingDist_cons]
    rcases List.mem_cons.mp hmem with rfl | hy
    · have hmatch : (if σ lit.1 = true then 1 else 0) =
          (if (lit.1 == lit.1) = true then (if lit.2 = true then 1 else 0) else 3) := by
        simp [hsat]
      have htail := listHammingDist_le_left (ys.map fun x ↦ if σ x = true then 1 else 0)
        (ys.map fun y ↦ if (y == lit.1) = true then (if lit.2 = true then 1 else 0) else 3)
      rw [List.length_map] at htail
      rw [hmatch]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      omega
    · have hih := ih hy
      have hpos : 1 ≤ ys.length := List.length_pos_of_mem hy
      have hite : (if (if σ y = true then 1 else 0) ≠
          (if (y == lit.1) = true then (if lit.2 = true then 1 else 0) else 3)
          then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega

theorem listBestAlignDist_clauseSeq_of_sat {vars : List ℕ} {A cMax sep : ℕ}
    {C : Clause ℕ} (σ : ℕ → Bool) (hC : C.length ≤ cMax)
    (hvars : ∀ lit ∈ C, lit.1 ∈ vars) (hsat : C.eval σ = true) :
    listBestAlignDist (A + vars.length) (clauseSeq vars A cMax sep C)
      (List.replicate A 2 ++ vars.map fun x ↦ if σ x then 1 else 0) ≤ vars.length - 1 := by
  obtain ⟨lit, hlit_mem, hlit_sat⟩ := (Clause.eval_eq_true_iff σ C).mp hsat
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hlit_mem
  have hlen := length_clauseSeq (vars := vars) (A := A) (cMax := cMax) (sep := sep) hC
  have hp : 2 * idx * (A + vars.length) <
      (clauseSeq vars A cMax sep C).length - (A + vars.length) + 1 := by
    rw [hlen, two_mul_add_two_sub]
    have h1 : 2 * idx ≤ 2 * cMax + 1 := by omega
    have h2 : 2 * idx * (A + vars.length) ≤ (2 * cMax + 1) * (A + vars.length) :=
      Nat.mul_le_mul_right _ h1
    omega
  refine le_trans (listBestAlignDist_le hp) ?_
  have hslice : ((clauseSeq vars A cMax sep C).drop (2 * idx * (A + vars.length))).take
      (A + vars.length) = litBlock vars A lit := by
    have hsplit_C : C = C.take idx ++ lit :: C.drop (idx + 1) := by
      have := List.take_append_drop idx C
      have hdrop : C.drop idx = lit :: C.drop (idx + 1) := by
        rw [← hidx_eq]
        exact List.drop_eq_getElem_cons hidx_lt
      simpa [hdrop] using this.symm
    have hpref_len : ((C.take idx).flatMap
        (fun lt ↦ litBlock vars A lt ++ List.replicate (A + vars.length) sep)).length =
        2 * idx * (A + vars.length) := by
      rw [List.length_flatMap]
      have hmap : ((C.take idx).map fun lt ↦
          (litBlock vars A lt ++ List.replicate (A + vars.length) sep).length) =
          List.replicate idx (2 * (A + vars.length)) := by
        apply List.ext_getElem (by simp; omega)
        intro i _ _
        simp only [List.getElem_map, List.getElem_replicate, List.length_append,
          length_litBlock, List.length_replicate]
        ring
      rw [hmap, List.sum_replicate, smul_eq_mul]
      ring
    unfold clauseSeq
    conv_lhs => rw [hsplit_C]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rw [drop_append_right (by omega), hpref_len, Nat.sub_self, List.drop_zero]
    rw [List.take_append_of_le_length (by rw [length_litBlock]),
      List.take_of_length_le (by rw [length_litBlock])]
  rw [hslice]
  exact listHammingDist_assign_litBlock σ A (hvars lit hlit_mem) hlit_sat

theorem listBestAlignDist_addedSeq_assign (vars : List ℕ) (σ : ℕ → Bool) (A cMax sep : ℕ) :
    listBestAlignDist (A + vars.length) (addedSeq A vars.length cMax sep)
      (List.replicate A 2 ++ vars.map fun x ↦ if σ x then 1 else 0) ≤ vars.length := by
  have hle := listBestAlignDist_le (l := A + vars.length) (s := addedSeq A vars.length cMax sep)
    (v := List.replicate A 2 ++ vars.map fun x ↦ if σ x then 1 else 0) (p := 0) (Nat.succ_pos _)
  have htake : ((addedSeq A vars.length cMax sep).drop 0).take (A + vars.length) =
      List.replicate A 2 ++ List.replicate vars.length 3 := by
    unfold addedSeq
    simp only [List.drop_zero]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  rw [htake, listHammingDist_append (by simp), listHammingDist_self, zero_add] at hle
  have hlen := listHammingDist_le_left (vars.map fun x ↦ if σ x then 1 else 0)
    (List.replicate vars.length 3)
  rw [List.length_map] at hlen
  omega

/-! ### Soundness (lower-bound) gadget lemmas -/

theorem addedSeq_symbols {A N cMax sep a : ℕ} (ha : a ∈ addedSeq A N cMax sep) :
    a = 2 ∨ a = 3 ∨ a = sep := by
  unfold addedSeq at ha
  simp only [List.mem_append, List.mem_replicate] at ha
  rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem addedSeq_count_forbidden_le {A N cMax sep K : ℕ} {v : List ℕ}
    (hv : v.length = A + N)
    (hcost : listBestAlignDist (A + N) (addedSeq A N cMax sep) v ≤ K) :
    v.countP (fun a ↦ decide (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ sep)) ≤ K := by
  obtain ⟨p, hp, hdist⟩ := exists_listBestAlignDist (l := A + N) (s := addedSeq A N cMax sep) hv
  have hy_len : (((addedSeq A N cMax sep).drop p).take (A + N)).length = A + N := by
    rw [List.length_take, List.length_drop, length_addedSeq, two_mul_add_two_eq]
    rw [length_addedSeq, two_mul_add_two_sub] at hp
    omega
  have hge := listHammingDist_ge_of_disjoint_pred hv hy_len
    (fun a ↦ decide (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ sep)) (fun a ha ↦ by
      have hmem : a ∈ addedSeq A N cMax sep :=
        List.mem_of_mem_drop (List.mem_of_mem_take ha)
      rcases addedSeq_symbols hmem with rfl | rfl | rfl <;> simp)
  omega

theorem anchorSeq_dist_ge {bit A N cMax sep K : ℕ} {v : List ℕ}
    (hbit : bit = 0 ∨ bit = 1) (hcMax : 1 ≤ cMax) (hsep : 10 ≤ sep)
    (hA : 2 * K + 2 = A) (hv : v.length = A + N)
    (hforb : v.count 9 + v.count sep ≤ K)
    (hcost : listBestAlignDist (A + N) (anchorSeq bit A N cMax sep) v ≤ K) :
    A + N - min (v.count 2) A - v.count bit - v.count sep ≤
      listBestAlignDist (A + N) (anchorSeq bit A N cMax sep) v := by
  set l := A + N
  obtain ⟨p, hp, hdist⟩ := exists_listBestAlignDist (l := l) (s := anchorSeq bit A N cMax sep) hv
  set y := ((anchorSeq bit A N cMax sep).drop p).take l
  have hy_len : y.length = l := by
    rw [List.length_take, List.length_drop, length_anchorSeq, two_mul_add_two_eq]
    rw [length_anchorSeq, two_mul_add_two_sub] at hp
    omega
  have hadd := listHammingDist_add_matches hv hy_len
  by_cases hpl : l ≤ p
  · have hall : ∀ a ∈ y, a ∈ [sep, 9] := by
      intro a ha
      have hdrop_eq : (anchorSeq bit A N cMax sep).drop p =
          (List.replicate (2 * cMax * l) sep ++ List.replicate l 9).drop (p - l) := by
        unfold anchorSeq
        have hlen1 : (List.replicate A 2 ++ List.replicate N bit).length = l := by simp [l]
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.replicate A 2)]
        rw [drop_append_right (by omega), hlen1]
      have ha' : a ∈ List.replicate (2 * cMax * l) sep ++ List.replicate l 9 := by
        have h1 : a ∈ (anchorSeq bit A N cMax sep).drop p := List.mem_of_mem_take ha
        rw [hdrop_eq] at h1
        exact List.mem_of_mem_drop h1
      simp only [List.mem_append, List.mem_replicate] at ha'
      rcases ha' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hmat := matches_le_sum_min_counts hv hy_len hall
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmat
    have hle1 : min (v.count sep) (y.count sep) ≤ v.count sep := Nat.min_le_left _ _
    have hle2 : min (v.count 9) (y.count 9) ≤ v.count 9 := Nat.min_le_left _ _
    omega
  · have hall : ∀ a ∈ y, a ∈ [2, bit, sep] := by
      intro a ha
      have htake_eq : y =
          ((List.replicate A 2 ++ List.replicate N bit ++
            List.replicate (2 * cMax * l) sep).drop p).take l := by
        unfold y anchorSeq
        have hp_le : p ≤ (List.replicate A 2 ++ List.replicate N bit ++
            List.replicate (2 * cMax * (A + N)) sep).length := by
          simp only [List.length_append, List.length_replicate]
          have : A + N = l := rfl
          nlinarith
        rw [List.drop_append_of_le_length hp_le]
        have hdrop_len : l ≤ ((List.replicate A 2 ++ List.replicate N bit ++
            List.replicate (2 * cMax * (A + N)) sep).drop p).length := by
          rw [List.length_drop]
          simp only [List.length_append, List.length_replicate]
          have : 2 * l ≤ 2 * cMax * (A + N) := by
            have : A + N = l := rfl
            nlinarith
          omega
        rw [List.take_append_of_le_length hdrop_len]
      rw [htake_eq] at ha
      have ha' : a ∈ List.replicate A 2 ++ List.replicate N bit ++
          List.replicate (2 * cMax * l) sep :=
        List.mem_of_mem_drop (List.mem_of_mem_take ha)
      simp only [List.mem_append, List.mem_replicate] at ha'
      rcases ha' with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp
    have hmat := matches_le_sum_min_counts hv hy_len hall
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmat
    have hy2 : y.count 2 ≤ A := by
      have hc : y.count 2 ≤ (anchorSeq bit A N cMax sep).count 2 :=
        count_drop_take_le (anchorSeq bit A N cMax sep) p l 2
      have hcnt : (anchorSeq bit A N cMax sep).count 2 = A := by
        unfold anchorSeq
        have hsep2 : sep ≠ 2 := by omega
        simp only [List.count_append, List.count_replicate]
        rcases hbit with rfl | rfl <;> simp [hsep2]
      omega
    have hle2 : min (v.count 2) (y.count 2) ≤ min (v.count 2) A := min_le_min_left _ hy2
    have hleb : min (v.count bit) (y.count bit) ≤ v.count bit := Nat.min_le_left _ _
    have hles : min (v.count sep) (y.count sep) ≤ v.count sep := Nat.min_le_left _ _
    omega

theorem anchorSeq_dist_ge_of_misplaced_two {bit A N cMax sep K : ℕ} {v : List ℕ}
    (hbit : bit = 0 ∨ bit = 1) (hcMax : 1 ≤ cMax) (hsep : 10 ≤ sep)
    (hA : 2 * K + 2 = A) (hv : v.length = A + N)
    (hv_only : ∀ a ∈ v, a = 0 ∨ a = 1 ∨ a = 2)
    (hmis : ∃ i, ∃ hi : i < A, v[i]'(by omega) ≠ 2)
    (hcost : listBestAlignDist (A + N) (anchorSeq bit A N cMax sep) v ≤ K) :
    N + 1 - v.count bit ≤ listBestAlignDist (A + N) (anchorSeq bit A N cMax sep) v := by
  set l := A + N
  obtain ⟨p, hp, hdist⟩ := exists_listBestAlignDist (l := l) (s := anchorSeq bit A N cMax sep) hv
  set y := ((anchorSeq bit A N cMax sep).drop p).take l
  have hy_len : y.length = l := by
    rw [List.length_take, List.length_drop, length_anchorSeq, two_mul_add_two_eq]
    rw [length_anchorSeq, two_mul_add_two_sub] at hp
    omega
  have hadd := listHammingDist_add_matches hv hy_len
  have hcnt9 : v.count 9 = 0 := List.count_eq_zero.mpr fun h ↦ by
    rcases hv_only 9 h with h' | h' | h' <;> omega
  have hcnts : v.count sep = 0 := List.count_eq_zero.mpr fun h ↦ by
    rcases hv_only sep h with h' | h' | h' <;> omega
  by_cases hpl : l ≤ p
  · have hall : ∀ a ∈ y, a ∈ [sep, 9] := by
      intro a ha
      have hdrop_eq : (anchorSeq bit A N cMax sep).drop p =
          (List.replicate (2 * cMax * l) sep ++ List.replicate l 9).drop (p - l) := by
        unfold anchorSeq
        have hlen1 : (List.replicate A 2 ++ List.replicate N bit).length = l := by simp [l]
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.replicate A 2)]
        rw [drop_append_right (by omega), hlen1]
      have ha' : a ∈ List.replicate (2 * cMax * l) sep ++ List.replicate l 9 := by
        have h1 : a ∈ (anchorSeq bit A N cMax sep).drop p := List.mem_of_mem_take ha
        rw [hdrop_eq] at h1
        exact List.mem_of_mem_drop h1
      simp only [List.mem_append, List.mem_replicate] at ha'
      rcases ha' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hmat := matches_le_sum_min_counts hv hy_len hall
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hcnts, hcnt9, Nat.zero_min] at hmat
    omega
  · have hy_syms : ∀ a ∈ y, a = 2 ∨ a = bit ∨ a = sep := by
      intro a ha
      have htake_eq : y =
          ((List.replicate A 2 ++ List.replicate N bit ++
            List.replicate (2 * cMax * l) sep).drop p).take l := by
        unfold y anchorSeq
        have hp_le : p ≤ (List.replicate A 2 ++ List.replicate N bit ++
            List.replicate (2 * cMax * (A + N)) sep).length := by
          simp only [List.length_append, List.length_replicate]
          have : A + N = l := rfl
          nlinarith
        rw [List.drop_append_of_le_length hp_le]
        have hdrop_len : l ≤ ((List.replicate A 2 ++ List.replicate N bit ++
            List.replicate (2 * cMax * (A + N)) sep).drop p).length := by
          rw [List.length_drop]
          simp only [List.length_append, List.length_replicate]
          have : 2 * l ≤ 2 * cMax * (A + N) := by
            have : A + N = l := rfl
            nlinarith
          omega
        rw [List.take_append_of_le_length hdrop_len]
      rw [htake_eq] at ha
      have ha' : a ∈ List.replicate A 2 ++ List.replicate N bit ++
          List.replicate (2 * cMax * l) sep :=
        List.mem_of_mem_drop (List.mem_of_mem_take ha)
      simp only [List.mem_append, List.mem_replicate] at ha'
      rcases ha' with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hsplit_mat :
        (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = y[j.1]'(by omega)) ⊆
        (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2) ∪
        (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = bit) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hyj := hy_syms (y[j.1]'(by omega)) (List.getElem_mem (by omega : j.1 < y.length))
      have hvj := hv_only (v[j.1]'(by omega)) (List.getElem_mem (by omega : j.1 < v.length))
      rcases hyj with h2 | hb | hs
      · left; exact ⟨hj.trans h2, h2⟩
      · right; exact hj.trans hb
      · rw [hs] at hj
        rcases hvj with h | h | h <;> omega
    have hcard_two : (Finset.univ.filter fun j : Fin l ↦
        v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2).card ≤ A - 1 := by
      by_cases hp0 : p = 0
      · obtain ⟨i, hiA, hvi⟩ := hmis
        have hy_take : y = List.replicate A 2 ++ List.replicate N bit := by
          unfold y anchorSeq
          rw [hp0, List.drop_zero, List.append_assoc, List.append_assoc,
            ← List.append_assoc (List.replicate A 2)]
          rw [List.take_append_of_le_length (by simp [l]), List.take_of_length_le (by simp [l])]
        have hsub : (Finset.univ.filter fun j : Fin l ↦
            v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2) ⊆
            (Finset.univ.filter fun j : Fin l ↦ j.1 < A).erase ⟨i, by omega⟩ := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun heq ↦ hvi (by cases heq; exact hj.1), ?_⟩
          by_contra hge
          have hge' : A ≤ j.1 := by omega
          have hyj : y[j.1]'(by omega) = bit := by
            simp only [hy_take,
              List.getElem_append_right (by simp; omega : (List.replicate A 2).length ≤ j.1),
              List.length_replicate, List.getElem_replicate]
          rw [hyj] at hj
          rcases hbit with rfl | rfl <;> omega
        have hcard_lt : (Finset.univ.filter fun j : Fin l ↦ j.1 < A).card = A := by
          have hbij : (Finset.univ.filter fun j : Fin l ↦ j.1 < A) =
              Finset.univ.image fun k : Fin A ↦ (⟨k.1, by omega⟩ : Fin l) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
            · rintro ⟨k, rfl⟩; exact k.2
          rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simpa using h)),
            Finset.card_univ, Fintype.card_fin]
        have hmem_i : (⟨i, by omega⟩ : Fin l) ∈ Finset.univ.filter fun j : Fin l ↦ j.1 < A := by
          simp [hiA]
        have herase := Finset.card_erase_of_mem hmem_i
        exact le_trans (Finset.card_le_card hsub) (by omega)
      · have hy2_le : y.count 2 ≤ A - 1 := by
          have hsep2 : sep ≠ 2 := by omega
          have hdrop_two : ((anchorSeq bit A N cMax sep).drop p).count 2 ≤ A - 1 := by
            unfold anchorSeq
            by_cases hpA : p ≤ A
            · rw [List.append_assoc, List.append_assoc,
                List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
              simp only [List.count_append, List.count_replicate]
              rcases hbit with rfl | rfl <;> simp [hsep2] <;> omega
            · rw [List.append_assoc, List.append_assoc,
                drop_append_right (by simp; omega)]
              have hc : (List.drop (p - (List.replicate A 2).length)
                  (List.replicate N bit ++ (List.replicate (2 * cMax * (A + N)) sep ++
                    List.replicate (A + N) 9))).count 2 ≤
                  (List.replicate N bit ++ (List.replicate (2 * cMax * (A + N)) sep ++
                    List.replicate (A + N) 9)).count 2 :=
                count_sublist_le 2 (List.drop_sublist _ _)
              have hcnt0 : (List.replicate N bit ++ (List.replicate (2 * cMax * (A + N)) sep ++
                  List.replicate (A + N) 9)).count 2 = 0 := by
                simp only [List.count_append, List.count_replicate]
                rcases hbit with rfl | rfl <;> simp [hsep2]
              omega
          have h1 := count_sublist_le 2 (List.take_sublist l ((anchorSeq bit A N cMax sep).drop p))
          exact le_trans h1 hdrop_two
        have hsub2 : (Finset.univ.filter fun j : Fin l ↦
            v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2).card ≤ y.count 2 := by
          rw [count_eq_card_fin y hy_len 2]
          exact Finset.card_le_card fun j hj ↦ by simp_all
        omega
    have hcard_bit : (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = bit).card =
        v.count bit := (count_eq_card_fin v hv bit).symm
    have hmat_le : (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = y[j.1]'(by omega)).card ≤
        (A - 1) + v.count bit := by
      calc _ ≤ ((Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2) ∪
                (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = bit)).card :=
              Finset.card_le_card hsplit_mat
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ (A - 1) + v.count bit := by omega
    omega

/-! ### Block decomposition and lower bound for `clauseSeq` -/

private def clauseBlocks (vars : List ℕ) (A cMax sep : ℕ) (C : Clause ℕ) : List (List ℕ) :=
  let l := A + vars.length
  C.flatMap (fun lit ↦ [litBlock vars A lit, List.replicate l sep]) ++
    List.replicate (2 * cMax + 1 - 2 * C.length) (List.replicate l sep) ++
    [List.replicate l 9]

private theorem flatten_clauseBlocks (vars : List ℕ) (A cMax sep : ℕ) (C : Clause ℕ) :
    (clauseBlocks vars A cMax sep C).flatten = clauseSeq vars A cMax sep C := by
  unfold clauseBlocks clauseSeq
  simp only [List.flatten_append, List.flatten_singleton, List.flatten_replicate_replicate]
  congr 2
  induction C with
  | nil => simp
  | cons lit rest ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, ih, List.append_assoc]

private theorem length_clauseBlocks {vars : List ℕ} {A cMax sep : ℕ} {C : Clause ℕ}
    (hC : C.length ≤ cMax) :
    (clauseBlocks vars A cMax sep C).length = 2 * cMax + 2 := by
  unfold clauseBlocks
  simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_flatMap]
  have hmap : (C.map fun lit ↦ [litBlock vars A lit, List.replicate (A + vars.length) sep].length) =
      List.replicate C.length 2 := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private theorem mem_clauseBlocks_length {vars : List ℕ} {A cMax sep : ℕ} {C : Clause ℕ}
    {b : List ℕ} (hb : b ∈ clauseBlocks vars A cMax sep C) :
    b.length = A + vars.length := by
  unfold clauseBlocks at hb
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hb
  rcases hb with (⟨lit, _, rfl | rfl⟩ | ⟨_, rfl⟩) | rfl
  · exact length_litBlock vars A lit
  · simp
  · simp
  · simp

private theorem length_flatMap_pair (vars : List ℕ) (A sep : ℕ) (xs : List (Literal ℕ)) :
    (xs.flatMap fun lit ↦ [litBlock vars A lit, List.replicate (A + vars.length) sep]).length =
      2 * xs.length := by
  rw [List.length_flatMap]
  have hmap : (xs.map fun lit ↦
      [litBlock vars A lit, List.replicate (A + vars.length) sep].length) =
      List.replicate xs.length 2 := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private theorem clauseBlocks_getElem_spec {vars : List ℕ} {A cMax sep : ℕ} {C : Clause ℕ}
    (hC : C.length ≤ cMax) {q : ℕ} (hq : q < (clauseBlocks vars A cMax sep C).length) :
    (∃ i, ∃ hi : i < C.length, q = 2 * i ∧
        (clauseBlocks vars A cMax sep C)[q] = litBlock vars A C[i]) ∨
    (∀ a ∈ (clauseBlocks vars A cMax sep C)[q], a = sep ∨ a = 9) := by
  have hC2 := length_flatMap_pair vars A sep C
  have hdef : clauseBlocks vars A cMax sep C =
      (C.flatMap fun lit ↦ [litBlock vars A lit, List.replicate (A + vars.length) sep]) ++
        (List.replicate (2 * cMax + 1 - 2 * C.length) (List.replicate (A + vars.length) sep) ++
          [List.replicate (A + vars.length) 9]) := by
    unfold clauseBlocks; simp [List.append_assoc]
  by_cases hqC : q < 2 * C.length
  · have hget_pref : (clauseBlocks vars A cMax sep C)[q] =
        (C.flatMap fun lit ↦
          [litBlock vars A lit, List.replicate (A + vars.length) sep])[q]'(by omega) := by
      simp only [hdef, List.getElem_append_left (by omega : q <
        (C.flatMap fun lit ↦ [litBlock vars A lit, List.replicate (A + vars.length) sep]).length)]
    rw [hget_pref]
    have hflat_get : ∀ (xs : List (Literal ℕ)) (idx : ℕ) (hidx : idx < 2 * xs.length),
        let flat := xs.flatMap fun lit ↦ [litBlock vars A lit, List.replicate (A + vars.length) sep]
        (∃ i, ∃ hi : i < xs.length, idx = 2 * i ∧
          flat[idx]'(by rw [length_flatMap_pair]; omega) = litBlock vars A xs[i]) ∨
        (∀ a ∈ flat[idx]'(by rw [length_flatMap_pair]; omega), a = sep ∨ a = 9) := by
      intro xs
      induction xs with
      | nil => intro idx hidx; simp at hidx
      | cons lit rest ih =>
        intro idx hidx
        cases idx with
        | zero =>
          left; refine ⟨0, by simp, rfl, ?_⟩; simp [List.flatMap_cons]
        | succ idx' =>
          cases idx' with
          | zero =>
            right; intro a ha
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.getElem_cons_succ, List.getElem_cons_zero, List.mem_replicate] at ha
            exact Or.inl ha.2
          | succ idx'' =>
            have hidx'' : idx'' < 2 * rest.length := by simp at hidx; omega
            rcases ih idx'' hidx'' with ⟨i, hi, heq, hblock⟩ | hsep9
            · left; refine ⟨i + 1, by simp; omega, by omega, ?_⟩
              simpa [List.flatMap_cons] using hblock
            · right; simpa [List.flatMap_cons] using hsep9
    exact hflat_get C q hqC
  · right
    have hq_len := length_clauseBlocks (vars := vars) (A := A) (cMax := cMax) (sep := sep) hC
    set klen :=
      (C.flatMap fun lit ↦ [litBlock vars A lit, List.replicate (A + vars.length) sep]).length
    have hget_suf : (clauseBlocks vars A cMax sep C)[q] =
        (List.replicate (2 * cMax + 1 - 2 * C.length) (List.replicate (A + vars.length) sep) ++
          [List.replicate (A + vars.length) 9])[q - klen]'(by simp; omega) := by
      simp only [hdef, List.getElem_append_right (by omega : klen ≤ q)]
      rfl
    rw [hget_suf]
    by_cases hlast : q - klen < 2 * cMax + 1 - 2 * C.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      intro a ha
      exact Or.inl (List.mem_replicate.mp ha).2
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      have hidx0 : q - klen - (2 * cMax + 1 - 2 * C.length) = 0 := by omega
      simp only [hidx0, List.getElem_singleton]
      intro a ha
      exact Or.inr (List.mem_replicate.mp ha).2

private theorem length_flatten_uniform {blocks : List (List ℕ)} {l : ℕ}
    (hlen : ∀ b ∈ blocks, b.length = l) : blocks.flatten.length = blocks.length * l := by
  rw [List.length_flatten]
  have hm : blocks.map List.length = List.replicate blocks.length l := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [hlen _ (List.getElem_mem _)]
  rw [hm, List.sum_replicate, smul_eq_mul]

private theorem drop_take_flatten_blocks {blocks : List (List ℕ)} {l q r : ℕ}
    (hlen : ∀ b ∈ blocks, b.length = l) (hr : r < l)
    (hq : q * l + r + l ≤ blocks.flatten.length) :
    ((blocks.flatten.drop (q * l + r)).take l) =
      if hr0 : r = 0 then blocks[q]'(by rw [length_flatten_uniform hlen] at hq; nlinarith)
      else (blocks[q]'(by rw [length_flatten_uniform hlen] at hq; nlinarith)).drop r ++
        (blocks[q + 1]'(by
          rw [length_flatten_uniform hlen] at hq
          have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          nlinarith)).take r := by
  have hfl := length_flatten_uniform hlen
  have hq_lt : q < blocks.length := by nlinarith
  have htake_pref : (blocks.take q).flatten.length = q * l := by
    rw [length_flatten_uniform (fun b hb ↦ hlen b (List.mem_of_mem_take hb)),
      List.length_take, Nat.min_eq_left (by omega)]
  have hsplit1 : blocks = blocks.take q ++ blocks[q] :: blocks.drop (q + 1) := by
    have := List.take_append_drop q blocks
    rw [List.drop_eq_getElem_cons hq_lt] at this
    exact this.symm
  have hdrop_q : blocks.flatten.drop (q * l) = blocks[q] ++ (blocks.drop (q + 1)).flatten := by
    conv_lhs => rw [hsplit1]
    rw [List.flatten_append, List.flatten_cons,
      drop_append_right (by omega), htake_pref, Nat.sub_self, List.drop_zero]
  have hbq_len : blocks[q].length = l := hlen _ (List.getElem_mem _)
  conv_lhs => rw [← List.drop_drop, hdrop_q]
  split_ifs with hr0
  · subst hr0
    simp only [List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hq1_lt : q + 1 < blocks.length := by nlinarith
    have hdrop_next : blocks.drop (q + 1) = blocks[q + 1] :: blocks.drop (q + 2) :=
      List.drop_eq_getElem_cons hq1_lt
    have hbq1_len : blocks[q + 1].length = l := hlen _ (List.getElem_mem _)
    rw [hdrop_next, List.flatten_cons,
      List.drop_append_of_le_length (by omega),
      List.take_append, List.length_drop, hbq_len,
      show l - (l - r) = r by omega,
      List.take_append_of_le_length (by omega)]
    rw [List.take_of_length_le (by rw [List.length_drop, hbq_len]; omega)]

private theorem litBlock_count_zero_one {vars : List ℕ} (hnd : vars.Nodup) (A : ℕ)
    (lit : Literal ℕ) :
    (litBlock vars A lit).count 0 + (litBlock vars A lit).count 1 ≤ 1 := by
  unfold litBlock
  simp only [List.count_append, List.count_replicate]
  simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, zero_add]
  induction vars with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.count_cons]
    by_cases hy : y = lit.1
    · subst hy
      have hrest0 : (ys.map fun z ↦
          if (z == lit.1) = true then (if lit.2 = true then 1 else 0) else 3).count 0 = 0 := by
        rw [List.count_eq_zero]; intro hmem
        rcases List.mem_map.mp hmem with ⟨z, hz, heq⟩
        have hne : z ≠ lit.1 := fun h ↦ hnd.1 (h ▸ hz)
        simp [hne] at heq
      have hrest1 : (ys.map fun z ↦
          if (z == lit.1) = true then (if lit.2 = true then 1 else 0) else 3).count 1 = 0 := by
        rw [List.count_eq_zero]; intro hmem
        rcases List.mem_map.mp hmem with ⟨z, hz, heq⟩
        have hne : z ≠ lit.1 := fun h ↦ hnd.1 (h ▸ hz)
        simp [hne] at heq
      rw [hrest0, hrest1]
      cases lit.2 <;> simp
    · have hne : (y == lit.1) = false := beq_false_of_ne hy
      have hih := ih hnd.2
      simp only [hne, Bool.false_eq_true, ↓reduceIte, show (3 == 0) = false by decide,
        show (3 == 1) = false by decide, add_zero]
      exact hih

private theorem clauseSeq_misaligned_ge {vars : List ℕ} {A cMax sep q r : ℕ} {C : Clause ℕ}
    {v_var y : List ℕ} (hnd : vars.Nodup) (hA : 1 ≤ A) (hsep : 10 ≤ sep)
    (hC : C.length ≤ cMax) (hv_len : v_var.length = vars.length)
    (hv_bits : ∀ b ∈ v_var, b = 0 ∨ b = 1) (hr1 : 1 ≤ r) (hrl : r < A + vars.length)
    (hq1 : q + 1 < (clauseBlocks vars A cMax sep C).length)
    (hy_eq : y = ((clauseBlocks vars A cMax sep C)[q]'(by omega)).drop r ++
      ((clauseBlocks vars A cMax sep C)[q + 1]'hq1).take r) :
    vars.length ≤ listHammingDist (List.replicate A 2 ++ v_var) y := by
  set l := A + vars.length
  set v := List.replicate A 2 ++ v_var
  set blocks := clauseBlocks vars A cMax sep C
  have hvlen : v.length = l := by simp [v, l, hv_len]
  have hq_lt : q < blocks.length := by omega
  have hbq_len : blocks[q].length = l := mem_clauseBlocks_length (List.getElem_mem hq_lt)
  have hbq1_len : blocks[q + 1].length = l := mem_clauseBlocks_length (List.getElem_mem hq1)
  have hy_len : y.length = l := by
    rw [hy_eq, List.length_append, List.length_drop, List.length_take, hbq_len, hbq1_len]
    omega
  have hadd := listHammingDist_add_matches hvlen hy_len
  have hv_only : ∀ a ∈ v, a = 0 ∨ a = 1 ∨ a = 2 := by
    intro a ha
    simp only [v, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ha'
    · exact Or.inr (Or.inr rfl)
    · rcases hv_bits a ha' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  rcases clauseBlocks_getElem_spec hC hq_lt with ⟨i, hiC, hq_even, hblkq⟩ | hsepq
  · have hsepq1 : ∀ a ∈ blocks[q + 1], a = sep ∨ a = 9 := by
      rcases clauseBlocks_getElem_spec hC hq1 with ⟨i', _, hq1_even, _⟩ | h
      · omega
      · exact h
    have hy2 : y.count 2 ≤ A - 1 := by
      have hright0 : ((clauseBlocks vars A cMax sep C)[q + 1].take r).count 2 = 0 := by
        rw [List.count_eq_zero]; intro hm
        rcases hsepq1 2 (List.mem_of_mem_take hm) with h | h <;> omega
      have hleft : ((litBlock vars A C[i]).drop r).count 2 ≤ A - 1 := by
        unfold litBlock
        have htail0 : (vars.map fun x ↦
            if x == C[i].1 then (if C[i].2 then 1 else 0) else 3).count 2 = 0 := by
          rw [List.count_eq_zero]; intro hm
          rcases List.mem_map.mp hm with ⟨x, _, hx⟩
          split_ifs at hx <;> omega
        by_cases hrA : r ≤ A
        · rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
            List.count_append, List.count_replicate]
          simp only [beq_self_eq_true, ↓reduceIte, htail0, add_zero]
          omega
        · rw [drop_append_right (by simp; omega)]
          have hsub := count_sublist_le 2 (List.drop_sublist (r - (List.replicate A 2).length)
            (vars.map fun x ↦ if x == C[i].1 then (if C[i].2 then 1 else 0) else 3))
          omega
      rw [hy_eq, hblkq, List.count_append, hright0, add_zero]
      exact hleft
    have hy01 : y.count 0 + y.count 1 ≤ 1 := by
      have hr0' : ((clauseBlocks vars A cMax sep C)[q + 1].take r).count 0 = 0 := by
        rw [List.count_eq_zero]; intro hm
        rcases hsepq1 0 (List.mem_of_mem_take hm) with h | h <;> omega
      have hr1' : ((clauseBlocks vars A cMax sep C)[q + 1].take r).count 1 = 0 := by
        rw [List.count_eq_zero]; intro hm
        rcases hsepq1 1 (List.mem_of_mem_take hm) with h | h <;> omega
      have h0 := count_sublist_le 0 (List.drop_sublist r (litBlock vars A C[i]))
      have h1 := count_sublist_le 1 (List.drop_sublist r (litBlock vars A C[i]))
      have h01 := litBlock_count_zero_one hnd A C[i]
      rw [hy_eq, hblkq, List.count_append, List.count_append, hr0', hr1']
      omega
    have hmat_sub :
        (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = y[j.1]'(by omega)) ⊆
        (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 2) ∪
        ((Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 0) ∪
         (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 1)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv_only _ (List.getElem_mem _) with h0 | h1 | h2
      · right; left; exact hj.symm.trans h0
      · right; right; exact hj.symm.trans h1
      · left; exact hj.symm.trans h2
    have hc2 := (count_eq_card_fin y hy_len 2).symm
    have hc0 := (count_eq_card_fin y hy_len 0).symm
    have hc1 := (count_eq_card_fin y hy_len 1).symm
    have hmat_le : (Finset.univ.filter fun j : Fin l ↦
        v[j.1]'(by omega) = y[j.1]'(by omega)).card ≤ A := by
      calc _ ≤ ((Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 2) ∪
                ((Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 0) ∪
                 (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 1))).card :=
              Finset.card_le_card hmat_sub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 2).card +
            ((Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 0).card +
             (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 1).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ A := by omega
    omega
  · rcases clauseBlocks_getElem_spec hC hq1 with ⟨i, hiC, _, hblkq1⟩ | hsepq1
    · have hy0_ne2 : y[0]'(by omega) ≠ 2 := by
        have hdrop_pos : 0 < (blocks[q].drop r).length := by rw [List.length_drop, hbq_len]; omega
        have hget0 : y[0]'(by omega) = (blocks[q].drop r)[0]'hdrop_pos := by
          simp only [hy_eq]
          exact List.getElem_append_left hdrop_pos
        rw [hget0]
        rcases hsepq _ (List.mem_of_mem_drop (List.getElem_mem hdrop_pos)) with h | h <;> omega
      have hcard_two : (Finset.univ.filter fun j : Fin l ↦
          v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2).card ≤ A - 1 := by
        have hsub : (Finset.univ.filter fun j : Fin l ↦
            v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2) ⊆
            (Finset.univ.filter fun j : Fin l ↦ j.1 < A).erase ⟨0, by omega⟩ := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun heq ↦ hy0_ne2 (by cases heq; exact hj.2), ?_⟩
          by_contra hge
          have hge' : A ≤ j.1 := by omega
          have hvj : v[j.1]'(by omega) = v_var[j.1 - A]'(by omega) := by
            simp only [v,
              List.getElem_append_right (by simp; omega : (List.replicate A 2).length ≤ j.1),
              List.length_replicate]
          rw [hvj] at hj
          rcases hv_bits _ (List.getElem_mem (by omega : j.1 - A < v_var.length)) with h | h <;>
            omega
        have hcard_lt : (Finset.univ.filter fun j : Fin l ↦ j.1 < A).card = A := by
          have hbij : (Finset.univ.filter fun j : Fin l ↦ j.1 < A) =
              Finset.univ.image fun k : Fin A ↦ (⟨k.1, by omega⟩ : Fin l) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
            · rintro ⟨k, rfl⟩; exact k.2
          rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simpa using h)),
            Finset.card_univ, Fintype.card_fin]
        have hmem0 : (⟨0, by omega⟩ : Fin l) ∈ Finset.univ.filter fun j : Fin l ↦ j.1 < A := by
          simp
          omega
        have herase := Finset.card_erase_of_mem hmem0
        exact le_trans (Finset.card_le_card hsub) (by omega)
      have hy01 : y.count 0 + y.count 1 ≤ 1 := by
        have hl0 : ((clauseBlocks vars A cMax sep C)[q].drop r).count 0 = 0 := by
          rw [List.count_eq_zero]; intro hm
          rcases hsepq 0 (List.mem_of_mem_drop hm) with h | h <;> omega
        have hl1 : ((clauseBlocks vars A cMax sep C)[q].drop r).count 1 = 0 := by
          rw [List.count_eq_zero]; intro hm
          rcases hsepq 1 (List.mem_of_mem_drop hm) with h | h <;> omega
        have h0 := count_sublist_le 0 (List.take_sublist r (litBlock vars A C[i]))
        have h1 := count_sublist_le 1 (List.take_sublist r (litBlock vars A C[i]))
        have h01 := litBlock_count_zero_one hnd A C[i]
        rw [hy_eq, hblkq1, List.count_append, List.count_append, hl0, hl1]
        omega
      have hmat_sub :
          (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = y[j.1]'(by omega)) ⊆
          (Finset.univ.filter fun j : Fin l ↦ v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2) ∪
          ((Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 0) ∪
           (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 1)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv_only _ (List.getElem_mem _) with h0 | h1 | h2
        · right; left; exact hj.symm.trans h0
        · right; right; exact hj.symm.trans h1
        · left; exact ⟨h2, hj.symm.trans h2⟩
      have hc0 := (count_eq_card_fin y hy_len 0).symm
      have hc1 := (count_eq_card_fin y hy_len 1).symm
      have hmat_le : (Finset.univ.filter fun j : Fin l ↦
          v[j.1]'(by omega) = y[j.1]'(by omega)).card ≤ A := by
        calc _ ≤ ((Finset.univ.filter fun j : Fin l ↦
                    v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2) ∪
                  ((Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 0) ∪
                   (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 1))).card :=
                Finset.card_le_card hmat_sub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (Finset.univ.filter fun j : Fin l ↦
                v[j.1]'(by omega) = 2 ∧ y[j.1]'(by omega) = 2).card +
              ((Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 0).card +
               (Finset.univ.filter fun j : Fin l ↦ y[j.1]'(by omega) = 1).card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ A := by omega
      omega
    · have hmat0 : (Finset.univ.filter fun j : Fin l ↦
          v[j.1]'(by omega) = y[j.1]'(by omega)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ heq
        have hvj := hv_only (v[j.1]'(by omega)) (List.getElem_mem (by omega : j.1 < v.length))
        have hyj : y[j.1]'(by omega) = sep ∨ y[j.1]'(by omega) = 9 := by
          have hm : y[j.1]'(by omega) ∈ blocks[q].drop r ++ blocks[q + 1].take r := by
            rw [← hy_eq]
            exact List.getElem_mem (by omega : j.1 < y.length)
          rcases List.mem_append.mp hm with hm | hm
          · exact hsepq _ (List.mem_of_mem_drop hm)
          · exact hsepq1 _ (List.mem_of_mem_take hm)
        rw [heq] at hvj
        rcases hvj with h | h | h <;> rcases hyj with h' | h' <;> omega
      omega

theorem clauseSeq_cost_ge_and_sat {vars : List ℕ} {A cMax sep : ℕ} {C : Clause ℕ}
    {v_var : List ℕ} (hnd : vars.Nodup) (hA : 1 ≤ A) (hsep : 10 ≤ sep)
    (hC : C.length ≤ cMax) (hv_len : v_var.length = vars.length)
    (hv_bits : ∀ b ∈ v_var, b = 0 ∨ b = 1) :
    let v := List.replicate A 2 ++ v_var
    let l := A + vars.length
    vars.length - 1 ≤ listBestAlignDist l (clauseSeq vars A cMax sep C) v ∧
    (listBestAlignDist l (clauseSeq vars A cMax sep C) v < vars.length →
      ∃ lit ∈ C, ∃ idx : ℕ, ∃ hidx : idx < vars.length,
        vars[idx] = lit.1 ∧ v_var[idx]'(by omega) = (if lit.2 then 1 else 0)) := by
  intro v l
  have hvlen : v.length = l := by simp [v, l, hv_len]
  have hvl_pos : 0 < l := by omega
  obtain ⟨p, hp, hdist⟩ :=
    exists_listBestAlignDist (l := l) (s := clauseSeq vars A cMax sep C) hvlen
  set y := ((clauseSeq vars A cMax sep C).drop p).take l
  have hcs_len := length_clauseSeq (vars := vars) (A := A) (cMax := cMax) (sep := sep) hC
  have hy_len : y.length = l := by
    rw [List.length_take, List.length_drop, hcs_len, two_mul_add_two_eq]
    rw [hcs_len, two_mul_add_two_sub] at hp
    omega
  set blocks := clauseBlocks vars A cMax sep C
  have hflat : blocks.flatten = clauseSeq vars A cMax sep C :=
    flatten_clauseBlocks vars A cMax sep C
  have hblen : ∀ b ∈ blocks, b.length = l := fun b hb ↦ mem_clauseBlocks_length hb
  set q := p / l
  set r := p % l
  have hp_qr : p = q * l + r := by
    have := Nat.div_add_mod p l
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr_lt : r < l := Nat.mod_lt p hvl_pos
  have hq_bound : q * l + r + l ≤ blocks.flatten.length := by
    rw [hflat, hcs_len, two_mul_add_two_eq]
    rw [hcs_len, two_mul_add_two_sub] at hp
    omega
  have hfl_len : blocks.flatten.length = blocks.length * l := length_flatten_uniform hblen
  have hy_eq_dite := drop_take_flatten_blocks hblen hr_lt hq_bound
  have hy_eq : y =
      if hr0 : r = 0 then blocks[q]'(by nlinarith)
      else (blocks[q]'(by nlinarith)).drop r ++
        (blocks[q + 1]'(by have : 1 ≤ r := Nat.pos_of_ne_zero hr0; nlinarith)).take r := by
    unfold y
    rw [← hflat, hp_qr]
    exact hy_eq_dite
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceDIte] at hy_eq
    have hq_lt : q < blocks.length := by nlinarith
    rcases clauseBlocks_getElem_spec hC hq_lt with ⟨i, hiC, _, hblk⟩ | hsep9
    · set lit := C[i]
      have hy_lit : y = litBlock vars A lit := hy_eq.trans hblk
      have hdist_lit : listHammingDist v y =
          listHammingDist v_var
            (vars.map fun x ↦ if x == lit.1 then (if lit.2 then 1 else 0) else 3) := by
        rw [hy_lit]
        unfold v litBlock
        rw [listHammingDist_append (by simp), listHammingDist_self, zero_add]
      set w := vars.map fun x ↦ if x == lit.1 then (if lit.2 then 1 else 0) else 3
      have hw_len : w.length = vars.length := by simp [w]
      have hadd_w := listHammingDist_add_matches hv_len hw_len
      have hsub_w : (Finset.univ.filter fun j : Fin vars.length ↦
          v_var[j.1]'(by omega) = w[j.1]'(by omega)) ⊆
          (Finset.univ.filter fun j : Fin vars.length ↦ vars[j.1] = lit.1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hne
        have hwj : w[j.1]'(by omega) = 3 := by simp [w, hne]
        rw [hwj] at hj
        rcases hv_bits _ (List.getElem_mem (by omega : j.1 < v_var.length)) with h0 | h1 <;> omega
      have hcard_one :
          (Finset.univ.filter fun j : Fin vars.length ↦ vars[j.1] = lit.1).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (ha.trans hb.symm))
      have hmat_le1 : (Finset.univ.filter fun j : Fin vars.length ↦
          v_var[j.1]'(by omega) = w[j.1]'(by omega)).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub_w) hcard_one
      refine ⟨by omega, fun hlt ↦ ?_⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin vars.length ↦
          v_var[j.1]'(by omega) = w[j.1]'(by omega)).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hj_eq : v_var[j.1]'(by omega) = w[j.1]'(by omega) := (Finset.mem_filter.mp hj).2
      have hvar_eq : vars[j.1] = lit.1 := (Finset.mem_filter.mp (hsub_w hj)).2
      have hwj : w[j.1]'(by omega) = (if lit.2 then 1 else 0) := by simp [w, hvar_eq]
      exact ⟨lit, List.getElem_mem hiC, j.1, j.2, hvar_eq, hj_eq.trans hwj⟩
    · have hadd := listHammingDist_add_matches hvlen hy_len
      have hmat0 : (Finset.univ.filter fun j : Fin l ↦
          v[j.1]'(by omega) = y[j.1]'(by omega)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ heq
        have hvj : v[j.1]'(by omega) = 0 ∨ v[j.1]'(by omega) = 1 ∨ v[j.1]'(by omega) = 2 := by
          have hm : v[j.1]'(by omega) ∈ v := List.getElem_mem _
          simp only [v, List.mem_append, List.mem_replicate] at hm
          rcases hm with ⟨_, h⟩ | hm'
          · exact Or.inr (Or.inr h)
          · rcases hv_bits _ hm' with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        have hyj : y[j.1]'(by omega) = sep ∨ y[j.1]'(by omega) = 9 := by
          have hm : y[j.1]'(by omega) ∈ blocks[q] := by
            rw [← hy_eq]
            exact List.getElem_mem _
          exact hsep9 _ hm
        rw [heq] at hvj
        rcases hvj with h | h | h <;> rcases hyj with h' | h' <;> omega
      exact ⟨by omega, fun hlt ↦ by omega⟩
  · simp only [hr0, ↓reduceDIte] at hy_eq
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hq1_lt : q + 1 < blocks.length := by nlinarith
    have hge_N := clauseSeq_misaligned_ge hnd hA hsep hC hv_len hv_bits hr1 hr_lt hq1_lt hy_eq
    change vars.length ≤ listHammingDist v y at hge_N
    exact ⟨by omega, fun hlt ↦ by omega⟩

/-! ### Polynomial-time computability of the sequence gadgets -/

theorem computableInPolyTime_anchorSeq (bit : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ anchorSeq bit p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNat) (encList encNat) := by
  have hp1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) encNat
  have hsep := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encNat
  have hAN := ComputableInPolyTime.fst' hp1
  have hcMax := ComputableInPolyTime.snd' hp1
  have hA := ComputableInPolyTime.fst' hAN
  have hN := ComputableInPolyTime.snd' hAN
  have hl := ComputableInPolyTime.unary_add' hA hN
  have h2c := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hcMax
  have hpadLen := ComputableInPolyTime.unary_mul' h2c hl
  have hp1_rep := ComputableInPolyTime.replicate (encA := encNat) hA (ComputableInPolyTime.const 2)
  have hp2_rep :=
    ComputableInPolyTime.replicate (encA := encNat) hN (ComputableInPolyTime.const bit)
  have hp3_rep := ComputableInPolyTime.replicate (encA := encNat) hpadLen hsep
  have hp4_rep := ComputableInPolyTime.replicate (encA := encNat) hl (ComputableInPolyTime.const 9)
  have ha12 := (ComputableInPolyTime.listAppend encNat).comp (hp1_rep.prod hp2_rep)
  have ha123 := (ComputableInPolyTime.listAppend encNat).comp (ha12.prod hp3_rep)
  exact (ComputableInPolyTime.listAppend encNat).comp (ha123.prod hp4_rep)

theorem computableInPolyTime_addedSeq :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ addedSeq p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNat) (encList encNat) := by
  have hp1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) encNat
  have hsep := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encNat
  have hAN := ComputableInPolyTime.fst' hp1
  have hcMax := ComputableInPolyTime.snd' hp1
  have hA := ComputableInPolyTime.fst' hAN
  have hN := ComputableInPolyTime.snd' hAN
  have hl := ComputableInPolyTime.unary_add' hA hN
  have h2c1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hcMax)
    (ComputableInPolyTime.const 1)
  have hpadLen := ComputableInPolyTime.unary_mul' h2c1 hl
  have hp1_rep := ComputableInPolyTime.replicate (encA := encNat) hA (ComputableInPolyTime.const 2)
  have hp2_rep := ComputableInPolyTime.replicate (encA := encNat) hN (ComputableInPolyTime.const 3)
  have hp3_rep := ComputableInPolyTime.replicate (encA := encNat) hpadLen hsep
  have ha12 := (ComputableInPolyTime.listAppend encNat).comp (hp1_rep.prod hp2_rep)
  exact (ComputableInPolyTime.listAppend encNat).comp (ha12.prod hp3_rep)

theorem computableInPolyTime_litBlock :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Literal ℕ ↦ litBlock p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) (encPair encNat encBool)) (encList encNat) := by
  have hp1 := ComputableInPolyTime.fst (encPair (encList encNat) encUnary) (encPair encNat encBool)
  have hlit := ComputableInPolyTime.snd (encPair (encList encNat) encUnary) (encPair encNat encBool)
  have hvars := ComputableInPolyTime.fst' hp1
  have hA := ComputableInPolyTime.snd' hp1
  have hrep2 := ComputableInPolyTime.replicate (encA := encNat) hA (ComputableInPolyTime.const 2)
  have hsym : ComputableInPolyTime
      (fun q : Literal ℕ × ℕ ↦ if q.2 == q.1.1 then (if q.1.2 then 1 else 0) else 3)
      (encPair (encPair encNat encBool) encNat) encNat := by
    have hq1 := ComputableInPolyTime.fst (encPair encNat encBool) encNat
    have hy := ComputableInPolyTime.snd (encPair encNat encBool) encNat
    have hx := ComputableInPolyTime.fst' hq1
    have hpol := ComputableInPolyTime.snd' hq1
    have heq := ComputableInPolyTime.beq hy hx
    have hbit := ComputableInPolyTime.ite' (encMid := encNat) (encC := encBool) hpol
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.ite' (encC := encBool) heq hbit (ComputableInPolyTime.const 3)
  have hmap := ComputableInPolyTime.mapWith hsym hlit hvars
  exact (ComputableInPolyTime.listAppend encNat).comp (hrep2.prod hmap)

theorem computableInPolyTime_clauseSeq :
    ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × ℕ) × (Clause ℕ × ℕ) ↦
        clauseSeq p.1.1.1 p.1.1.2 p.1.2 p.2.2 p.2.1)
      (encPair (encPair (encPair (encList encNat) encUnary) encUnary)
        (encPair (encList (encPair encNat encBool)) encNat))
      (encList encNat) := by
  let encPar := encPair (encPair (encList encNat) encUnary) encUnary
  let encC := encPair (encList (encPair encNat encBool)) encNat
  have hp1 := ComputableInPolyTime.fst encPar encC
  have hp2 := ComputableInPolyTime.snd encPar encC
  have hvA := ComputableInPolyTime.fst' hp1
  have hcMax := ComputableInPolyTime.snd' hp1
  have hvars := ComputableInPolyTime.fst' hvA
  have hA := ComputableInPolyTime.snd' hvA
  have hC := ComputableInPolyTime.fst' hp2
  have hsep := ComputableInPolyTime.snd' hp2
  have hN := (ComputableInPolyTime.length_list encNat).comp hvars
  have hl := ComputableInPolyTime.unary_add' hA hN
  have hblock : ComputableInPolyTime
      (fun q : (((List ℕ × ℕ) × ℕ) × ℕ) × Literal ℕ ↦
        litBlock q.1.1.1.1 q.1.1.1.2 q.2 ++ List.replicate q.1.1.2 q.1.2)
      (encPair (encPair (encPair (encPair (encList encNat) encUnary) encUnary) encNat)
        (encPair encNat encBool))
      (encList encNat) := by
    let encBPar := encPair (encPair (encPair (encList encNat) encUnary) encUnary) encNat
    have hq1 := ComputableInPolyTime.fst encBPar (encPair encNat encBool)
    have hlit := ComputableInPolyTime.snd encBPar (encPair encNat encBool)
    have hq11 := ComputableInPolyTime.fst' hq1
    have hqsep := ComputableInPolyTime.snd' hq1
    have hqvA := ComputableInPolyTime.fst' hq11
    have hql := ComputableInPolyTime.snd' hq11
    have hlb := computableInPolyTime_litBlock.comp (hqvA.prod hlit)
    have hrep := ComputableInPolyTime.replicate (encA := encNat) hql hqsep
    exact (ComputableInPolyTime.listAppend encNat).comp (hlb.prod hrep)
  have hbody := ComputableInPolyTime.flatMapWith hblock ((hvA.prod hl).prod hsep) hC
  have hClen := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hC
  have h2c1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hcMax)
    (ComputableInPolyTime.const 1)
  have h2C := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hClen
  have hpadCnt := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_sub' h2c1 h2C) hl
  have hpad := ComputableInPolyTime.replicate (encA := encNat) hpadCnt hsep
  have hdecoy := ComputableInPolyTime.replicate (encA := encNat) hl (ComputableInPolyTime.const 9)
  have h12 := (ComputableInPolyTime.listAppend encNat).comp (hbody.prod hpad)
  exact (ComputableInPolyTime.listAppend encNat).comp (h12.prod hdecoy)

end Papers.arxiv_1603_02457
