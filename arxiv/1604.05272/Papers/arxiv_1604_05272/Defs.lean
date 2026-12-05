module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vangipuram Radhakrishna, P. V. Kumar, V.
   Janaki, "A Novel Approach for Mining Similarity Profiled Temporal Association Patterns",
   arXiv:1604.05272, https://arxiv.org/abs/1604.05272. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Similarity-Profiled Temporal Association Pattern Mining: Core Definitions

Core definitions for the formalization of Vangipuram Radhakrishna, P. V. Kumar, and V. Janaki,
*A Novel Approach for Mining Similarity Profiled Temporal Association Patterns* (`arXiv:1604.05272`,
Sections 3.2, 3.4, 3.5–3.7).

## Main definitions

* `TemporalDatabase`: a finite item universe `items : Finset α` paired with a nonempty list of
  transactions `slots t` for each time slot `t : τ` (§3.2).
* `TemporalDatabase.positiveSupport`, `TemporalDatabase.negativeSupport`,
  `TemporalDatabase.mixedSupport`: per-slot empirical probabilities of an itemset `P`, its
  complement `¬ P`, and the mixed event `P ∧ ¬ Q` (§3.4, §3.6).
* `TemporalDatabase.positiveSupportSeq`, `TemporalDatabase.negativeSupportSeq`,
  `TemporalDatabase.mixedSupportSeq`: support time sequences in `EuclideanSpace ℝ τ` (§3.4).
* `TemporalDatabase.IsTemporallySimilar`: true Euclidean similarity `dist (S P) R ≤ θ` (§3.2–3.4).
* `ubsts`, `lbsts`: upper-bound and lower-bound support time sequence operators (Equations 8–9,
  §3.7.1).
* `vennMinSeq`, `vennMaxSeq`: Venn-diagram negative-support min/max sequence formulas
  (Equations 5–6, §3.6).
* `eq2Case1`–`eq2Case4`, `stepMin`, `stepMax`, `dpBounds`: four-case multi-level dynamic
  programming recurrence (Equations 1–2, §3.5 Step 5).
* `frechetLower`, `frechetUpper`, `frechetLowerSeq`, `frechetUpperSeq`: closed-form `k`-way
  Fréchet–Bonferroni lower and upper support time sequences.
* `ulbDist`, `llbDist`, `paperLbDist`, `euclideanLbDist`, `euclideanUbDist`: upper-lower bound
  distance (§3.7.2), lower-lower bound distance (§3.7.3), the paper's additive lower bound
  (Equation 10, §3.7.4), and the sharp Euclidean box lower and upper distance bounds.
-/

public section

namespace Papers.arxiv_1604_05272

universe u v

/-- A temporal database `D_temporal = D_1 ∪ ... ∪ D_m` over a finite item universe `items` and
pairwise disjoint time slots indexed by `τ` (§3.2(i)–(iv)). Each slot `t : τ` stores a nonempty
list of transaction itemsets, allowing multiple distinct transactions in the same time slot to
contain identical itemsets (as in Section 4, Table 1). -/
@[ext]
public structure TemporalDatabase (α : Type u) (τ : Type v) where
  /-- The finite universe `I` of singleton items (§3.2(i)). -/
  items : Finset α
  /-- Transactions `D_t` occurring in time slot `t` (§3.2(ii)–(iv)). -/
  slots : τ → List (Finset α)
  /-- Each time slot contains at least one transaction so empirical support probabilities are
  well-defined without division by zero. -/
  slots_nonempty : ∀ t, slots t ≠ []
  /-- Every transaction itemset is a subset of the item universe `items` (§3.2(iv)). -/
  mem_items : ∀ t, ∀ d ∈ slots t, d ⊆ items

section CountsAndSupports

variable {α : Type u} {τ : Type v} (D : TemporalDatabase α τ)

private lemma card_filter_fin_eq_countP {β : Type*} (l : List β) (p : β → Bool) :
    (Finset.univ.filter (fun k : Fin l.length ↦ p l[k] = true)).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter, List.countP_cons, ← ih, Finset.card_filter]
    have hsum :
        (∑ k : Fin (a :: t).length, if p (a :: t)[k] = true then 1 else 0) =
          (if p a = true then 1 else 0) +
            ∑ k : Fin t.length, if p t[k] = true then 1 else 0 :=
      Fin.sum_univ_succ (f := fun k : Fin (t.length + 1) ↦
        if p (a :: t)[k] = true then 1 else 0)
    rw [hsum]
    cases p a <;> simp [Nat.add_comm]

/-- Number of transactions in time slot `t` containing itemset `P`. -/
public noncomputable def TemporalDatabase.positiveCount (t : τ) (P : Finset α) : ℕ :=
  Nat.card {k : Fin (D.slots t).length // P ⊆ (D.slots t)[k]}

/-- Number of transactions in time slot `t` not containing itemset `P`. -/
public noncomputable def TemporalDatabase.negativeCount (t : τ) (P : Finset α) : ℕ :=
  Nat.card {k : Fin (D.slots t).length // ¬ P ⊆ (D.slots t)[k]}

/-- Number of transactions in time slot `t` containing `P` and not containing `Q`
(representing the mixed pattern `P Q̄` in Equations 3–6). -/
public noncomputable def TemporalDatabase.mixedCount (t : τ) (P Q : Finset α) : ℕ :=
  Nat.card {k : Fin (D.slots t).length // P ⊆ (D.slots t)[k] ∧ ¬ Q ⊆ (D.slots t)[k]}

/-- Positive support of itemset `P` at time slot `t`: the empirical probability that `P` occurs
in a transaction of `D_t` (§3.4). -/
public noncomputable def TemporalDatabase.positiveSupport (P : Finset α) (t : τ) : ℝ :=
  (D.positiveCount t P : ℝ) / ((D.slots t).length : ℝ)

/-- Negative support of itemset `P` at time slot `t`: the empirical probability that `P` does
not occur in a transaction of `D_t` (§3.4). -/
public noncomputable def TemporalDatabase.negativeSupport (P : Finset α) (t : τ) : ℝ :=
  (D.negativeCount t P : ℝ) / ((D.slots t).length : ℝ)

/-- Mixed support of `P ∧ ¬ Q` at time slot `t`: the empirical probability that `P` occurs and
`Q` is absent in a transaction of `D_t` (used for `I_i \bar{I}_j` in §3.5–3.6). -/
public noncomputable def TemporalDatabase.mixedSupport (P Q : Finset α) (t : τ) : ℝ :=
  (D.mixedCount t P Q : ℝ) / ((D.slots t).length : ℝ)

/-- Each time slot has strictly positive transaction count. -/
public theorem TemporalDatabase.slots_length_pos (t : τ) : 0 < (D.slots t).length :=
  List.length_pos_iff.mpr (D.slots_nonempty t)

/-- Real-valued transaction count in each time slot is strictly positive. -/
public theorem TemporalDatabase.slots_length_real_pos (t : τ) :
    (0 : ℝ) < ((D.slots t).length : ℝ) :=
  Nat.cast_pos.mpr (D.slots_length_pos t)

/-- Equation relating `positiveSupport` to `positiveCount` divided by slot size. -/
public theorem TemporalDatabase.positiveSupport_eq_div (P : Finset α) (t : τ) :
    D.positiveSupport P t = (D.positiveCount t P : ℝ) / ((D.slots t).length : ℝ) := by
  rfl

/-- Equation relating `negativeSupport` to `negativeCount` divided by slot size. -/
public theorem TemporalDatabase.negativeSupport_eq_div (P : Finset α) (t : τ) :
    D.negativeSupport P t = (D.negativeCount t P : ℝ) / ((D.slots t).length : ℝ) := by
  rfl

/-- Equation relating `mixedSupport` to `mixedCount` divided by slot size. -/
public theorem TemporalDatabase.mixedSupport_eq_div (P Q : Finset α) (t : τ) :
    D.mixedSupport P Q t = (D.mixedCount t P Q : ℝ) / ((D.slots t).length : ℝ) := by
  rfl

/-- Under decidable equality on items, `positiveCount` equals `List.countP` on `slots t`. -/
public theorem TemporalDatabase.positiveCount_eq_countP [DecidableEq α] (t : τ) (P : Finset α) :
    D.positiveCount t P = (D.slots t).countP (fun d ↦ decide (P ⊆ d)) := by
  classical
  unfold TemporalDatabase.positiveCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_fin_eq_countP]
  refine congr_arg Finset.card ?_
  ext k
  simp

/-- Under decidable equality on items, `negativeCount` equals `List.countP` for absence of `P`. -/
public theorem TemporalDatabase.negativeCount_eq_countP [DecidableEq α] (t : τ) (P : Finset α) :
    D.negativeCount t P = (D.slots t).countP (fun d ↦ !decide (P ⊆ d)) := by
  classical
  unfold TemporalDatabase.negativeCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_fin_eq_countP]
  refine congr_arg Finset.card ?_
  ext k
  simp

/-- Under decidable equality on items, `mixedCount` equals `List.countP` for `P ⊆ d ∧ ¬ Q ⊆ d`. -/
public theorem TemporalDatabase.mixedCount_eq_countP [DecidableEq α] (t : τ) (P Q : Finset α) :
    D.mixedCount t P Q =
      (D.slots t).countP (fun d ↦ decide (P ⊆ d) && !decide (Q ⊆ d)) := by
  classical
  unfold TemporalDatabase.mixedCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_fin_eq_countP]
  refine congr_arg Finset.card ?_
  ext k
  simp

/-- `positiveCount` is at most the slot transaction count. -/
public theorem TemporalDatabase.positiveCount_le_length (t : τ) (P : Finset α) :
    D.positiveCount t P ≤ (D.slots t).length := by
  classical
  unfold TemporalDatabase.positiveCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (Finset.univ.filter (fun k : Fin (D.slots t).length ↦ P ⊆ (D.slots t)[k])).card
        ≤ (Finset.univ : Finset (Fin (D.slots t).length)).card := Finset.card_filter_le _ _
    _ = (D.slots t).length := by simp

/-- Positive and negative counts partition the transactions in time slot `t`. -/
public theorem TemporalDatabase.positiveCount_add_negativeCount (t : τ) (P : Finset α) :
    D.positiveCount t P + D.negativeCount t P = (D.slots t).length := by
  classical
  unfold TemporalDatabase.positiveCount TemporalDatabase.negativeCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  simpa using Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (D.slots t).length)))
    (p := fun k ↦ P ⊆ (D.slots t)[k])

/-- Disjoint partition of transactions containing `P` into those containing `P ∪ Q` and those
containing `P` but not `Q` (the combinatorial Venn-diagram identity underlying Equations 3–4). -/
public theorem TemporalDatabase.positiveCount_union_add_mixedCount [DecidableEq α]
    (t : τ) (P Q : Finset α) :
    D.positiveCount t (P ∪ Q) + D.mixedCount t P Q = D.positiveCount t P := by
  classical
  unfold TemporalDatabase.positiveCount TemporalDatabase.mixedCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  have h1 :
      Finset.univ.filter (fun k : Fin (D.slots t).length ↦ P ∪ Q ⊆ (D.slots t)[k]) =
        (Finset.univ.filter (fun k : Fin (D.slots t).length ↦ P ⊆ (D.slots t)[k])).filter
          (fun k ↦ Q ⊆ (D.slots t)[k]) := by
    ext k
    simp [Finset.union_subset_iff]
  have h2 :
      Finset.univ.filter
        (fun k : Fin (D.slots t).length ↦ P ⊆ (D.slots t)[k] ∧ ¬ Q ⊆ (D.slots t)[k]) =
        (Finset.univ.filter (fun k : Fin (D.slots t).length ↦ P ⊆ (D.slots t)[k])).filter
          (fun k ↦ ¬ Q ⊆ (D.slots t)[k]) := by
    ext k
    simp
  rw [h1, h2]
  exact Finset.card_filter_add_card_filter_not _

/-- Monotonicity (anti-monotonicity) of `positiveCount` with respect to itemset inclusion. -/
public theorem TemporalDatabase.positiveCount_antitone (t : τ) {P Q : Finset α} (hPQ : P ⊆ Q) :
    D.positiveCount t Q ≤ D.positiveCount t P := by
  classical
  unfold TemporalDatabase.positiveCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_le_card ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hPQ.trans hk

/-- Every transaction contains the empty itemset. -/
public theorem TemporalDatabase.positiveCount_empty (t : τ) :
    D.positiveCount t ∅ = (D.slots t).length := by
  classical
  unfold TemporalDatabase.positiveCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- Inclusion–exclusion lower bound on counts: `|P ∪ Q| + |D_t| ≥ |P| + |Q|`. -/
public theorem TemporalDatabase.positiveCount_add_le_union_add_length [DecidableEq α]
    (t : τ) (P Q : Finset α) :
    D.positiveCount t P + D.positiveCount t Q ≤
      D.positiveCount t (P ∪ Q) + (D.slots t).length := by
  classical
  unfold TemporalDatabase.positiveCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  set sP := Finset.univ.filter (fun k : Fin (D.slots t).length ↦ P ⊆ (D.slots t)[k])
  set sQ := Finset.univ.filter (fun k : Fin (D.slots t).length ↦ Q ⊆ (D.slots t)[k])
  have hinter :
      sP ∩ sQ =
        Finset.univ.filter (fun k : Fin (D.slots t).length ↦ P ∪ Q ⊆ (D.slots t)[k]) := by
    ext k
    simp [sP, sQ, Finset.union_subset_iff]
  have hunion_le : (sP ∪ sQ).card ≤ (D.slots t).length := by
    calc
      (sP ∪ sQ).card ≤ (Finset.univ : Finset (Fin (D.slots t).length)).card :=
        Finset.card_le_univ _
      _ = (D.slots t).length := by simp
  have hcard := Finset.card_union_add_card_inter sP sQ
  rw [hinter] at hcard
  omega

/-- `mixedCount t P Q` is bounded above by `positiveCount t P`. -/
public theorem TemporalDatabase.mixedCount_le_positiveCount (t : τ) (P Q : Finset α) :
    D.mixedCount t P Q ≤ D.positiveCount t P := by
  classical
  unfold TemporalDatabase.mixedCount TemporalDatabase.positiveCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_le_card ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.1

/-- `mixedCount t P Q` is bounded above by `negativeCount t Q`. -/
public theorem TemporalDatabase.mixedCount_le_negativeCount (t : τ) (P Q : Finset α) :
    D.mixedCount t P Q ≤ D.negativeCount t Q := by
  classical
  unfold TemporalDatabase.mixedCount TemporalDatabase.negativeCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_le_card ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.2

/-- Inclusion–exclusion lower bound for `mixedCount`: `|P| + |¬ Q| ≤ |P ∧ ¬ Q| + |D_t|`. -/
public theorem TemporalDatabase.positiveCount_add_negativeCount_le_mixedCount_add_length
    (t : τ) (P Q : Finset α) :
    D.positiveCount t P + D.negativeCount t Q ≤
      D.mixedCount t P Q + (D.slots t).length := by
  classical
  unfold TemporalDatabase.positiveCount TemporalDatabase.negativeCount TemporalDatabase.mixedCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  set sP := Finset.univ.filter (fun k : Fin (D.slots t).length ↦ P ⊆ (D.slots t)[k])
  set sQ := Finset.univ.filter (fun k : Fin (D.slots t).length ↦ ¬ Q ⊆ (D.slots t)[k])
  have hinter :
      sP ∩ sQ =
        Finset.univ.filter
          (fun k : Fin (D.slots t).length ↦ P ⊆ (D.slots t)[k] ∧ ¬ Q ⊆ (D.slots t)[k]) := by
    ext k
    simp [sP, sQ]
  have hunion_le : (sP ∪ sQ).card ≤ (D.slots t).length := by
    calc
      (sP ∪ sQ).card ≤ (Finset.univ : Finset (Fin (D.slots t).length)).card :=
        Finset.card_le_univ _
      _ = (D.slots t).length := by simp
  have hcard := Finset.card_union_add_card_inter sP sQ
  rw [hinter] at hcard
  omega

end CountsAndSupports

section SupportSequences

variable {α : Type u} {τ : Type v}

/-- Constant all-ones support sequence `⟨1, ..., 1⟩` in `EuclideanSpace ℝ τ`. -/
public noncomputable def oneSeq : EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (fun _ : τ ↦ (1 : ℝ))

/-- Evaluation of `oneSeq` at time slot `t`. -/
public theorem oneSeq_apply (t : τ) : (oneSeq : EuclideanSpace ℝ τ) t = 1 := by
  rfl

/-- Positive support time sequence `S_{θ_P}(P)` of an itemset `P` as a vector in
`EuclideanSpace ℝ τ` (§3.4). -/
public noncomputable def TemporalDatabase.positiveSupportSeq
    (D : TemporalDatabase α τ) (P : Finset α) : EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (D.positiveSupport P)

/-- Negative support time sequence `S_{θ_N}(P)` of an itemset `P` as a vector in
`EuclideanSpace ℝ τ` (§3.4). -/
public noncomputable def TemporalDatabase.negativeSupportSeq
    (D : TemporalDatabase α τ) (P : Finset α) : EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (D.negativeSupport P)

/-- Mixed support time sequence of `P ∧ ¬ Q` as a vector in `EuclideanSpace ℝ τ`. -/
public noncomputable def TemporalDatabase.mixedSupportSeq
    (D : TemporalDatabase α τ) (P Q : Finset α) : EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (D.mixedSupport P Q)

/-- Coordinate evaluation of `positiveSupportSeq`. -/
public theorem TemporalDatabase.positiveSupportSeq_apply
    (D : TemporalDatabase α τ) (P : Finset α) (t : τ) :
    D.positiveSupportSeq P t = D.positiveSupport P t := by
  rfl

/-- Coordinate evaluation of `negativeSupportSeq`. -/
public theorem TemporalDatabase.negativeSupportSeq_apply
    (D : TemporalDatabase α τ) (P : Finset α) (t : τ) :
    D.negativeSupportSeq P t = D.negativeSupport P t := by
  rfl

/-- Coordinate evaluation of `mixedSupportSeq`. -/
public theorem TemporalDatabase.mixedSupportSeq_apply
    (D : TemporalDatabase α τ) (P Q : Finset α) (t : τ) :
    D.mixedSupportSeq P Q t = D.mixedSupport P Q t := by
  rfl

/-- True temporal similarity of an itemset `P` with respect to reference support sequence `R`
and user-specified dissimilarity threshold `θ`: `dist (S_P) R ≤ θ` under Euclidean distance
(§3.2, §3.3, §3.4). -/
public def TemporalDatabase.IsTemporallySimilar [Fintype τ]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) (P : Finset α) : Prop :=
  dist (D.positiveSupportSeq P) R ≤ θ

/-- Characterization of `IsTemporallySimilar`. -/
public theorem TemporalDatabase.isTemporallySimilar_iff [Fintype τ]
    (D : TemporalDatabase α τ) (R : EuclideanSpace ℝ τ) (θ : ℝ) (P : Finset α) :
    D.IsTemporallySimilar R θ P ↔ dist (D.positiveSupportSeq P) R ≤ θ := by
  rfl

end SupportSequences

section BoundOperators

variable {α : Type u} {τ : Type v}

/-- Upper-bound support time sequence `UBSTS(u, v)` computed coordinatewise as `min (u t) (v t)`
(Equation 8, §3.7.1). -/
public noncomputable def ubsts (u v : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (fun t ↦ min (u t) (v t))

/-- Lower-bound support time sequence `LBSTS(u, v)` computed coordinatewise as
`max (u t + v t - 1) 0` (Equation 9, §3.7.1; correcting the typographical `\min` on the final
term of line 222 to `\max`, matching the leading terms and all Section 4 calculations). -/
public noncomputable def lbsts (u v : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (fun t ↦ max (u t + v t - 1) 0)

/-- Coordinate evaluation of `ubsts`. -/
public theorem ubsts_apply (u v : EuclideanSpace ℝ τ) (t : τ) :
    ubsts u v t = min (u t) (v t) := by
  rfl

/-- Coordinate evaluation of `lbsts`. -/
public theorem lbsts_apply (u v : EuclideanSpace ℝ τ) (t : τ) :
    lbsts u v t = max (u t + v t - 1) 0 := by
  rfl

/-- Minimum support time sequence of `I_i I_j` obtained from `I_i` and the negative support
sequence `vBar = S(Ī_j)` via Equation (5): `I_i - UBSTS(I_i, Ī_j)` (§3.6 Step 4.2). -/
public noncomputable def vennMinSeq (u vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  u - ubsts u vBar

/-- Maximum support time sequence of `I_i I_j` obtained from `I_i` and the negative support
sequence `vBar = S(Ī_j)` via Equation (6): `I_i - LBSTS(I_i, Ī_j)` (§3.6 Step 4.2). -/
public noncomputable def vennMaxSeq (u vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  u - lbsts u vBar

/-- Coordinate evaluation of `vennMinSeq`. -/
public theorem vennMinSeq_apply (u vBar : EuclideanSpace ℝ τ) (t : τ) :
    vennMinSeq u vBar t = u t - min (u t) (vBar t) := by
  rfl

/-- Coordinate evaluation of `vennMaxSeq`. -/
public theorem vennMaxSeq_apply (u vBar : EuclideanSpace ℝ τ) (t : τ) :
    vennMaxSeq u vBar t = u t - max (u t + vBar t - 1) 0 := by
  rfl

/-- First branch of Equation (2) (§3.5 Step 5): `L - UBSTS(L, Ī_j)`. -/
public noncomputable def eq2Case1 (L vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  vennMinSeq L vBar

/-- Second branch of Equation (2) (§3.5 Step 5): `L - LBSTS(L, Ī_j)`. -/
public noncomputable def eq2Case2 (L vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  vennMaxSeq L vBar

/-- Third branch of Equation (2) (§3.5 Step 5): `U - UBSTS(U, Ī_j)`. -/
public noncomputable def eq2Case3 (U vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  vennMinSeq U vBar

/-- Fourth branch of Equation (2) (§3.5 Step 5): `U - LBSTS(U, Ī_j)`. -/
public noncomputable def eq2Case4 (U vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  vennMaxSeq U vBar

/-- Coordinatewise minimum over the four branches of Equation (2) (§3.5 Step 5, §4 Step 5). -/
public noncomputable def stepMin (L U vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  eq2Case1 L vBar ⊓ eq2Case2 L vBar ⊓ eq2Case3 U vBar ⊓ eq2Case4 U vBar

/-- Coordinatewise maximum over the four branches of Equation (2) (§3.5 Step 5, §4 Step 5). -/
public noncomputable def stepMax (L U vBar : EuclideanSpace ℝ τ) : EuclideanSpace ℝ τ :=
  eq2Case1 L vBar ⊔ eq2Case2 L vBar ⊔ eq2Case3 U vBar ⊔ eq2Case4 U vBar

/-- Branch 1 of Equation (2) coincides with `vennMinSeq`. -/
public theorem eq2Case1_eq (L vBar : EuclideanSpace ℝ τ) :
    eq2Case1 L vBar = vennMinSeq L vBar := by
  rfl

/-- Branch 2 of Equation (2) coincides with `vennMaxSeq`. -/
public theorem eq2Case2_eq (L vBar : EuclideanSpace ℝ τ) :
    eq2Case2 L vBar = vennMaxSeq L vBar := by
  rfl

/-- Branch 3 of Equation (2) coincides with `vennMinSeq`. -/
public theorem eq2Case3_eq (U vBar : EuclideanSpace ℝ τ) :
    eq2Case3 U vBar = vennMinSeq U vBar := by
  rfl

/-- Branch 4 of Equation (2) coincides with `vennMaxSeq`. -/
public theorem eq2Case4_eq (U vBar : EuclideanSpace ℝ τ) :
    eq2Case4 U vBar = vennMaxSeq U vBar := by
  rfl

/-- Coordinate evaluation of `eq2Case1`. -/
public theorem eq2Case1_apply (L vBar : EuclideanSpace ℝ τ) (t : τ) :
    eq2Case1 L vBar t = L t - min (L t) (vBar t) := by
  rfl

/-- Coordinate evaluation of `eq2Case2`. -/
public theorem eq2Case2_apply (L vBar : EuclideanSpace ℝ τ) (t : τ) :
    eq2Case2 L vBar t = L t - max (L t + vBar t - 1) 0 := by
  rfl

/-- Coordinate evaluation of `eq2Case3`. -/
public theorem eq2Case3_apply (U vBar : EuclideanSpace ℝ τ) (t : τ) :
    eq2Case3 U vBar t = U t - min (U t) (vBar t) := by
  rfl

/-- Coordinate evaluation of `eq2Case4`. -/
public theorem eq2Case4_apply (U vBar : EuclideanSpace ℝ τ) (t : τ) :
    eq2Case4 U vBar t = U t - max (U t + vBar t - 1) 0 := by
  rfl

/-- Coordinate evaluation of `stepMin`. -/
public theorem stepMin_apply (L U vBar : EuclideanSpace ℝ τ) (t : τ) :
    stepMin L U vBar t =
      min (min (min (eq2Case1 L vBar t) (eq2Case2 L vBar t)) (eq2Case3 U vBar t))
        (eq2Case4 U vBar t) := by
  rfl

/-- Coordinate evaluation of `stepMax`. -/
public theorem stepMax_apply (L U vBar : EuclideanSpace ℝ τ) (t : τ) :
    stepMax L U vBar t =
      max (max (max (eq2Case1 L vBar t) (eq2Case2 L vBar t)) (eq2Case3 U vBar t))
        (eq2Case4 U vBar t) := by
  rfl

/-- Recursive single-scan dynamic programming bounds `(L, U)` for the nonempty item sequence
`x :: xs`: initializes at the exact singleton support `(S(x), S(x))` (Step 3) and iterates
`(stepMin, stepMax)` using only negative singleton support sequences `S(ȳ)` for `y ∈ xs`
(Steps 4–5, Equations 1–6). -/
public noncomputable def dpBounds (D : TemporalDatabase α τ) (x : α) (xs : List α) :
    EuclideanSpace ℝ τ × EuclideanSpace ℝ τ :=
  xs.foldl
    (fun acc y ↦
      (stepMin acc.1 acc.2 (D.negativeSupportSeq {y}),
       stepMax acc.1 acc.2 (D.negativeSupportSeq {y})))
    (D.positiveSupportSeq {x}, D.positiveSupportSeq {x})

/-- Base case of `dpBounds` on a singleton itemset. -/
public theorem dpBounds_nil (D : TemporalDatabase α τ) (x : α) :
    dpBounds D x [] = (D.positiveSupportSeq {x}, D.positiveSupportSeq {x}) := by
  rfl

/-- Appending one more item `y` to `dpBounds` applies one `(stepMin, stepMax)` transition. -/
public theorem dpBounds_concat (D : TemporalDatabase α τ) (x : α) (xs : List α) (y : α) :
    dpBounds D x (xs ++ [y]) =
      (stepMin (dpBounds D x xs).1 (dpBounds D x xs).2 (D.negativeSupportSeq {y}),
       stepMax (dpBounds D x xs).1 (dpBounds D x xs).2 (D.negativeSupportSeq {y})) := by
  simp [dpBounds]

/-- Closed-form `k`-way Fréchet–Bonferroni lower support bound at time slot `t`:
`max (1 - ∑ x ∈ P, S_N({x}, t)) 0 = max ((∑ x ∈ P, S_P({x}, t)) - (|P| - 1)) 0`. -/
public noncomputable def frechetLower (D : TemporalDatabase α τ) (P : Finset α) (t : τ) : ℝ :=
  max (1 - ∑ x ∈ P, D.negativeSupport {x} t) 0

/-- Closed-form `k`-way Fréchet upper support bound at time slot `t`: `min_{x ∈ P} S_P({x}, t)`
for nonempty `P`, and `1` for `P = ∅`. -/
public noncomputable def frechetUpper (D : TemporalDatabase α τ) (P : Finset α) (t : τ) : ℝ :=
  if h : P.Nonempty then P.inf' h (fun x ↦ D.positiveSupport {x} t) else 1

/-- Closed-form `k`-way Fréchet–Bonferroni lower support time sequence in `EuclideanSpace ℝ τ`. -/
public noncomputable def frechetLowerSeq (D : TemporalDatabase α τ) (P : Finset α) :
    EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (frechetLower D P)

/-- Closed-form `k`-way Fréchet upper support time sequence in `EuclideanSpace ℝ τ`. -/
public noncomputable def frechetUpperSeq (D : TemporalDatabase α τ) (P : Finset α) :
    EuclideanSpace ℝ τ :=
  WithLp.toLp 2 (frechetUpper D P)

/-- Coordinate evaluation of `frechetLowerSeq`. -/
public theorem frechetLowerSeq_apply (D : TemporalDatabase α τ) (P : Finset α) (t : τ) :
    frechetLowerSeq D P t = max (1 - ∑ x ∈ P, D.negativeSupport {x} t) 0 := by
  rfl

/-- Coordinate evaluation of `frechetUpperSeq` on a nonempty itemset. -/
public theorem frechetUpperSeq_apply_of_nonempty (D : TemporalDatabase α τ) {P : Finset α}
    (hP : P.Nonempty) (t : τ) :
    frechetUpperSeq D P t = P.inf' hP (fun x ↦ D.positiveSupport {x} t) := by
  simp [frechetUpperSeq, frechetUpper, hP]

/-- Coordinate evaluation of `frechetUpperSeq` on the empty itemset. -/
public theorem frechetUpperSeq_empty_apply (D : TemporalDatabase α τ) (t : τ) :
    frechetUpperSeq D ∅ t = 1 := by
  simp [frechetUpperSeq, frechetUpper]

end BoundOperators

section DistanceBounds

variable {τ : Type v} [Fintype τ]

/-- Upper-lower bound distance `ULB(R, U)` between reference sequence `R` and upper-bound support
sequence `U` (§3.7.2): Euclidean distance over slots where `R t > U t`. -/
public noncomputable def ulbDist (R U : EuclideanSpace ℝ τ) : ℝ :=
  Real.sqrt (∑ t : τ, (max (R t - U t) 0) ^ 2)

/-- Lower-lower bound distance `LLB(R, L)` between reference sequence `R` and lower-bound support
sequence `L` (§3.7.3): Euclidean distance over slots where `R t < L t`. -/
public noncomputable def llbDist (R L : EuclideanSpace ℝ τ) : ℝ :=
  Real.sqrt (∑ t : τ, (max (L t - R t) 0) ^ 2)

/-- The paper's additive lower-bound distance formula `LB = ULB + LLB` (Equation 10, §3.6 Step 4.4
and §3.7.4). Note: when both `ULB > 0` and `LLB > 0`, this strictly overestimates the true
Euclidean lower bound `euclideanLbDist` and can exceed `dist S R` (see `DistancePruning.lean`). -/
public noncomputable def paperLbDist (R L U : EuclideanSpace ℝ τ) : ℝ :=
  ulbDist R U + llbDist R L

/-- Sharp Euclidean (`ℓ₂`) lower-bound distance `√(ULB² + LLB²)` between reference sequence `R`
and any support sequence `S ∈ [L, U]` (the exact distance from `R` to the box `[L, U]`). -/
public noncomputable def euclideanLbDist (R L U : EuclideanSpace ℝ τ) : ℝ :=
  Real.sqrt (ulbDist R U ^ 2 + llbDist R L ^ 2)

/-- Sharp Euclidean (`ℓ₂`) upper-bound distance between reference sequence `R` and any support
sequence `S ∈ [L, U]`: `√(∑ t, max |R t - L t| |R t - U t| ^ 2)`. -/
public noncomputable def euclideanUbDist (R L U : EuclideanSpace ℝ τ) : ℝ :=
  Real.sqrt (∑ t : τ, (max |R t - L t| |R t - U t|) ^ 2)

/-- Formula for `ulbDist`. -/
public theorem ulbDist_eq_sqrt_sum (R U : EuclideanSpace ℝ τ) :
    ulbDist R U = Real.sqrt (∑ t : τ, (max (R t - U t) 0) ^ 2) := by
  rfl

/-- Formula for `llbDist`. -/
public theorem llbDist_eq_sqrt_sum (R L : EuclideanSpace ℝ τ) :
    llbDist R L = Real.sqrt (∑ t : τ, (max (L t - R t) 0) ^ 2) := by
  rfl

/-- Formula for `paperLbDist` (Equation 10). -/
public theorem paperLbDist_eq_add (R L U : EuclideanSpace ℝ τ) :
    paperLbDist R L U = ulbDist R U + llbDist R L := by
  rfl

/-- Formula for `euclideanLbDist`. -/
public theorem euclideanLbDist_eq_sqrt (R L U : EuclideanSpace ℝ τ) :
    euclideanLbDist R L U = Real.sqrt (ulbDist R U ^ 2 + llbDist R L ^ 2) := by
  rfl

/-- Formula for `euclideanUbDist`. -/
public theorem euclideanUbDist_eq_sqrt_sum (R L U : EuclideanSpace ℝ τ) :
    euclideanUbDist R L U = Real.sqrt (∑ t : τ, (max |R t - L t| |R t - U t|) ^ 2) := by
  rfl

/-- Nonnegativity of `ulbDist`. -/
public theorem ulbDist_nonneg (R U : EuclideanSpace ℝ τ) : 0 ≤ ulbDist R U :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `llbDist`. -/
public theorem llbDist_nonneg (R L : EuclideanSpace ℝ τ) : 0 ≤ llbDist R L :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `paperLbDist`. -/
public theorem paperLbDist_nonneg (R L U : EuclideanSpace ℝ τ) : 0 ≤ paperLbDist R L U :=
  add_nonneg (ulbDist_nonneg R U) (llbDist_nonneg R L)

/-- Nonnegativity of `euclideanLbDist`. -/
public theorem euclideanLbDist_nonneg (R L U : EuclideanSpace ℝ τ) : 0 ≤ euclideanLbDist R L U :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `euclideanUbDist`. -/
public theorem euclideanUbDist_nonneg (R L U : EuclideanSpace ℝ τ) : 0 ≤ euclideanUbDist R L U :=
  Real.sqrt_nonneg _

end DistanceBounds

end Papers.arxiv_1604_05272

end
