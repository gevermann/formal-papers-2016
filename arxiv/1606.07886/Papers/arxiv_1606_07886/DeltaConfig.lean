module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kanovich, Tajana Ban Kirigin, Vivek
   Nigam, Andre Scedrov, Carolyn Talcott, "Timed Multiset Rewriting and the Verification of
   Time-Sensitive Distributed Systems", arXiv:1606.07886, https://arxiv.org/abs/1606.07886.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_1606_07886.Progressive
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Delta-Configurations and Truncated Time Differences

This module formalizes truncated time differences, canonical `δ`-configurations, the equivalence
relation `≡_{Dmax}` (Section 5.1 of Kanovich et al., `arXiv:1606.07886`), and invariance of
critical configurations and Tick transitions (the first half of Appendix A,
`thm:delta configurations`).

## Main definitions

* `Papers.arxiv_1606_07886.TruncDiff`: truncated time differences `{0, ..., Dmax} ∪ {∞}`.
* `Papers.arxiv_1606_07886.DeltaConfig`: canonical `δ`-configuration
  `[Q₁, δ_{Q₁,Q₂}, Q₂, ..., δ_{Q_{m-1},Q_m}, Q_m]`.
* `Papers.arxiv_1606_07886.toDeltaConfig`, `Papers.arxiv_1606_07886.DeltaEquiv`:
  projection of a configuration to its `δ`-configuration and equivalence `S₁ ≡_{Dmax} S₂`.

## Main results

* `Papers.arxiv_1606_07886.deltaEquiv_sorted_props`: pointwise fact equality, timestamp-order
  equivalence, and pairwise truncated-difference equality on sorted fact lists.
* `Papers.arxiv_1606_07886.toDeltaConfig_eq_of_list_equiv`: sufficient criterion for
  `DeltaEquiv Dmax S₁ S₂` from pointwise-equivalent multiset representatives.
* `Papers.arxiv_1606_07886.deltaEquiv_isCritical_iff`: equivalent configurations satisfy the
  exact same critical configuration specifications (`Dmax`-bounded offsets).
* `Papers.arxiv_1606_07886.deltaEquiv_tick`: equivalent future-bounded configurations remain
  equivalent after a Tick transition.
-/

public section

namespace Papers.arxiv_1606_07886

/-! ### Truncated Time Differences -/

/-- Truncated time difference for threshold `Dmax`: either an exact difference `d ≤ Dmax` or `∞`
(Section 5.1, `main.tex:646-656`). -/
inductive TruncDiff (Dmax : ℕ) : Type where
  /-- Exact difference `val ≤ Dmax`. -/
  | finite (val : Fin (Dmax + 1))
  /-- Difference strictly greater than `Dmax`. -/
  | infty
  deriving DecidableEq

namespace TruncDiff

/-- Equivalence between `TruncDiff Dmax` and `Option (Fin (Dmax + 1))`. -/
@[expose] def toOptionEquiv (Dmax : ℕ) : TruncDiff Dmax ≃ Option (Fin (Dmax + 1)) where
  toFun
    | .finite v => some v
    | .infty => none
  invFun
    | some v => .finite v
    | none => .infty
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (Dmax : ℕ) : Fintype (TruncDiff Dmax) :=
  Fintype.ofEquiv (Option (Fin (Dmax + 1))) (toOptionEquiv Dmax).symm

/-- There are `Dmax + 2` distinct truncated time differences (`0, 1, ..., Dmax, ∞`). -/
@[simp]
theorem card_eq (Dmax : ℕ) : Fintype.card (TruncDiff Dmax) = Dmax + 2 := by
  rw [Fintype.card_congr (toOptionEquiv Dmax), Fintype.card_option, Fintype.card_fin]

/-- Truncated difference `δ(t₁, t₂)` for `t₁ ≤ t₂`. -/
@[expose] def ofNatSub (Dmax t₁ t₂ : ℕ) : TruncDiff Dmax :=
  if h : t₂ - t₁ ≤ Dmax then .finite ⟨t₂ - t₁, Nat.lt_succ_of_le h⟩ else .infty

/-- Truncated addition of two truncated differences. -/
@[expose] def add (Dmax : ℕ) : TruncDiff Dmax → TruncDiff Dmax → TruncDiff Dmax
  | .finite a, .finite b =>
      if h : a.val + b.val ≤ Dmax then .finite ⟨a.val + b.val, Nat.lt_succ_of_le h⟩ else .infty
  | _, _ => .infty

theorem ofNatSub_self (Dmax t : ℕ) :
    ofNatSub Dmax t t = .finite ⟨0, Nat.zero_lt_succ Dmax⟩ := by
  simp [ofNatSub]

theorem ofNatSub_of_le {Dmax t₁ t₂ : ℕ} (h : t₂ - t₁ ≤ Dmax) :
    ofNatSub Dmax t₁ t₂ = .finite ⟨t₂ - t₁, Nat.lt_succ_of_le h⟩ := by
  simp [ofNatSub, h]

theorem ofNatSub_of_gt {Dmax t₁ t₂ : ℕ} (h : ¬ t₂ - t₁ ≤ Dmax) :
    ofNatSub Dmax t₁ t₂ = .infty := by
  simp [ofNatSub, h]

theorem ofNatSub_eq_of_sub_eq {Dmax a₁ b₁ a₂ b₂ : ℕ} (h : b₁ - a₁ = b₂ - a₂) :
    ofNatSub Dmax a₁ b₁ = ofNatSub Dmax a₂ b₂ := by
  simp [ofNatSub, h]

theorem ofNatSub_eq_zero_iff {Dmax t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ofNatSub Dmax t₁ t₂ = .finite ⟨0, Nat.zero_lt_succ Dmax⟩ ↔ t₁ = t₂ := by
  unfold ofNatSub
  split_ifs with h
  · simp only [finite.injEq, Fin.mk.injEq]
    omega
  · constructor
    · intro hc; cases hc
    · intro heq; omega

theorem ofNatSub_add {Dmax t₁ t₂ t₃ : ℕ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    ofNatSub Dmax t₁ t₃ = add Dmax (ofNatSub Dmax t₁ t₂) (ofNatSub Dmax t₂ t₃) := by
  unfold ofNatSub
  split_ifs with h13 h12' h23'
  · simp only [add, show (t₂ - t₁) + (t₃ - t₂) ≤ Dmax by omega, ↓reduceDIte, finite.injEq,
      Fin.mk.injEq]
    omega
  · simp only [add]; omega
  · simp only [add]; omega
  · omega
  · simp only [add, show ¬ ((t₂ - t₁) + (t₃ - t₂) ≤ Dmax) by omega, ↓reduceDIte]
  · simp only [add]
  · simp only [add]
  · simp only [add]

/-- If `b₁ - a₁ ≤ Dmax` and the truncated differences agree, then the exact differences agree. -/
theorem sub_eq_of_ofNatSub_eq {Dmax a₁ b₁ a₂ b₂ : ℕ} (h1 : b₁ - a₁ ≤ Dmax)
    (heq : ofNatSub Dmax a₁ b₁ = ofNatSub Dmax a₂ b₂) :
    b₁ - a₁ = b₂ - a₂ := by
  unfold ofNatSub at heq
  rw [dite_eq_left h1] at heq
  by_cases h2 : b₂ - a₂ ≤ Dmax
  · rw [dite_eq_left h2] at heq
    injection heq with hf
    exact congrArg Fin.val hf
  · rw [dite_eq_right h2] at heq
    cases heq

/-- Any time constraint with offset `≤ Dmax` depends only on the ordering and truncated
differences of the two timestamps. -/
theorem eval_constraint_iff_of_truncDiff {Dmax : ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (hle : a₁ ≤ b₁ ↔ a₂ ≤ b₂) (hge : b₁ ≤ a₁ ↔ b₂ ≤ a₂)
    (hab : a₁ ≤ b₁ → ofNatSub Dmax a₁ b₁ = ofNatSub Dmax a₂ b₂)
    (hba : b₁ ≤ a₁ → ofNatSub Dmax b₁ a₁ = ofNatSub Dmax b₂ a₂)
    (op : ConstraintOp) {N : ℕ} (hN : N ≤ Dmax) :
    (⟨true, false, op, N⟩ : TimeConstraint Bool).eval (fun x => if x then a₁ else b₁) ↔
      (⟨true, false, op, N⟩ : TimeConstraint Bool).eval (fun x => if x then a₂ else b₂) := by
  have heq_sub : ∀ {x₁ y₁ x₂ y₂ : ℕ}, x₁ ≤ y₁ → x₂ ≤ y₂ →
      ofNatSub Dmax x₁ y₁ = ofNatSub Dmax x₂ y₂ →
      ((y₁ - x₁ = N ↔ y₂ - x₂ = N) ∧ (y₁ - x₁ > N ↔ y₂ - x₂ > N) ∧
       (y₁ - x₁ < N ↔ y₂ - x₂ < N) ∧ (y₁ - x₁ ≥ N ↔ y₂ - x₂ ≥ N) ∧
       (y₁ - x₁ ≤ N ↔ y₂ - x₂ ≤ N)) := by
    intro x₁ y₁ x₂ y₂ _ _ htd
    unfold ofNatSub at htd
    by_cases h1 : y₁ - x₁ ≤ Dmax <;> by_cases h2 : y₂ - x₂ ≤ Dmax
    · rw [dite_eq_left h1, dite_eq_left h2] at htd
      injection htd with hf
      have hv : y₁ - x₁ = y₂ - x₂ := congrArg Fin.val hf
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rw [dite_eq_left h1, dite_eq_right h2] at htd
      cases htd
    · rw [dite_eq_right h1, dite_eq_left h2] at htd
      cases htd
    · refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hcases : (a₁ ≤ b₁ ∧ a₂ ≤ b₂) ∨ (b₁ ≤ a₁ ∧ b₂ ≤ a₂) := by
    rcases le_total a₁ b₁ with h | h
    · exact Or.inl ⟨h, hle.mp h⟩
    · exact Or.inr ⟨h, hge.mp h⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd := heq_sub h1 h2 (hab h1)
    have heq_iff : a₁ = b₁ ↔ a₂ = b₂ :=
      ⟨fun h => by have := hge.mp (le_of_eq h.symm); omega,
       fun h => by have := hge.mpr (le_of_eq h.symm); omega⟩
    cases op <;> simp only [TimeConstraint.eval_gtAdd, TimeConstraint.eval_gtSub,
      TimeConstraint.eval_eqAdd, TimeConstraint.eval_eqSub, TimeConstraint.eval_geAdd,
      TimeConstraint.eval_geSub, ite_true, Bool.false_eq_true, ite_false, gt_iff_lt, ge_iff_le] <;>
      omega
  · have hd := heq_sub h1 h2 (hba h1)
    have heq_iff : a₁ = b₁ ↔ a₂ = b₂ :=
      ⟨fun h => by have := hle.mp (le_of_eq h); omega,
       fun h => by have := hle.mpr (le_of_eq h); omega⟩
    cases op <;> simp only [TimeConstraint.eval_gtAdd, TimeConstraint.eval_gtSub,
      TimeConstraint.eval_eqAdd, TimeConstraint.eval_eqSub, TimeConstraint.eval_geAdd,
      TimeConstraint.eval_geSub, ite_true, Bool.false_eq_true, ite_false, gt_iff_lt, ge_iff_le] <;>
      omega

end TruncDiff

/-! ### Canonical Delta-Configurations -/

/-- Lexicographic comparison `(a.time, a.fact) ≤ (b.time, b.fact)` on timestamped ground facts. -/
@[expose] def tfLe {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (a b : TimestampedFact (GroundFact sig)) : Prop :=
  a.time < b.time ∨ (a.time = b.time ∧ a.fact ≤ b.fact)

theorem tfLe_iff {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (a b : TimestampedFact (GroundFact sig)) :
    tfLe a b ↔ a.time < b.time ∨ (a.time = b.time ∧ a.fact ≤ b.fact) := Iff.rfl

instance {sig : TypedSignature} [LinearOrder (GroundFact sig)] :
    DecidableRel (tfLe (sig := sig)) := fun a b =>
  inferInstanceAs (Decidable (a.time < b.time ∨ (a.time = b.time ∧ a.fact ≤ b.fact)))

theorem tfLe_isTrans {sig : TypedSignature} [LinearOrder (GroundFact sig)] :
    IsTrans (TimestampedFact (GroundFact sig)) tfLe where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1t, h1f⟩ <;> rcases hbc with h2 | ⟨h2t, h2f⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2t ▸ h1)
    · exact Or.inl (h1t.symm ▸ h2)
    · exact Or.inr ⟨h1t.trans h2t, le_trans h1f h2f⟩

theorem tfLe_antisymm {sig : TypedSignature} [LinearOrder (GroundFact sig)] :
    Std.Antisymm (tfLe (sig := sig)) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1t, h1f⟩ <;> rcases hba with h2 | ⟨h2t, h2f⟩
    · omega
    · omega
    · omega
    · exact TimestampedFact.ext (le_antisymm h1f h2f) h1t

theorem tfLe_total {sig : TypedSignature} [LinearOrder (GroundFact sig)] :
    Std.Total (tfLe (sig := sig)) where
  total a b := by
    rcases lt_trichotomy a.time b.time with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.fact b.fact with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- Canonical `(time, fact)`-sorted list of all facts (including `Time@t`) in configuration `S`. -/
@[expose] def sortedFacts {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (S : Configuration sig) : List (TimestampedFact (GroundFact sig)) :=
  let _ : IsTrans _ (tfLe (sig := sig)) := tfLe_isTrans
  let _ : Std.Antisymm (tfLe (sig := sig)) := tfLe_antisymm
  let _ : Std.Total (tfLe (sig := sig)) := tfLe_total
  S.toMultiset.sort tfLe

theorem sortedFacts_coe {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (S : Configuration sig) :
    (sortedFacts S : Multiset (TimestampedFact (GroundFact sig))) = S.toMultiset := by
  let _ : IsTrans _ (tfLe (sig := sig)) := tfLe_isTrans
  let _ : Std.Antisymm (tfLe (sig := sig)) := tfLe_antisymm
  let _ : Std.Total (tfLe (sig := sig)) := tfLe_total
  exact Multiset.sort_eq S.toMultiset tfLe

theorem sortedFacts_length {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (S : Configuration sig) :
    (sortedFacts S).length = S.card := by
  rw [S.card_eq_toMultiset_card, ← sortedFacts_coe S, Multiset.coe_card]

theorem sortedFacts_pairwise {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (S : Configuration sig) :
    (sortedFacts S).Pairwise tfLe := by
  let _ : IsTrans _ (tfLe (sig := sig)) := tfLe_isTrans
  let _ : Std.Antisymm (tfLe (sig := sig)) := tfLe_antisymm
  let _ : Std.Total (tfLe (sig := sig)) := tfLe_total
  exact Multiset.pairwise_sort S.toMultiset tfLe

theorem sortedFacts_time_mono {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (S : Configuration sig) {i j : ℕ} (hij : i ≤ j) (hj : j < (sortedFacts S).length) :
    (sortedFacts S)[i].time ≤ (sortedFacts S)[j].time := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hp := List.pairwise_iff_getElem.mp (sortedFacts_pairwise S) i j (by omega) hj hlt
    rcases hp with h | ⟨h, -⟩ <;> omega

/-- Any `tfLe`-sorted list representing `S.toMultiset` equals `sortedFacts S`. -/
theorem eq_sortedFacts_of_pairwise {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {S : Configuration sig} {L : List (TimestampedFact (GroundFact sig))}
    (hcoe : (L : Multiset _) = S.toMultiset) (hp : L.Pairwise tfLe) :
    L = sortedFacts S := by
  have hperm : L.Perm (sortedFacts S) :=
    Multiset.coe_eq_coe.mp (hcoe.trans (sortedFacts_coe S).symm)
  exact hperm.eq_of_pairwise (fun _ _ _ _ => tfLe_antisymm.antisymm _ _) hp (sortedFacts_pairwise S)

/-- Adjacent truncated time differences of a list of timestamps. -/
@[expose] def adjDiffs (Dmax : ℕ) : List ℕ → List (TruncDiff Dmax)
  | [] => []
  | [_] => []
  | t₁ :: t₂ :: ts => TruncDiff.ofNatSub Dmax t₁ t₂ :: adjDiffs Dmax (t₂ :: ts)

theorem length_adjDiffs (Dmax : ℕ) : ∀ l : List ℕ, (adjDiffs Dmax l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: t₂ :: ts => by
    simp only [adjDiffs, List.length_cons, length_adjDiffs Dmax (t₂ :: ts)]
    omega

theorem getElem_adjDiffs (Dmax : ℕ) :
    ∀ (l : List ℕ) (i : ℕ) (hi : i < (adjDiffs Dmax l).length),
      (adjDiffs Dmax l)[i] =
        TruncDiff.ofNatSub Dmax
          (l[i]'(by rw [length_adjDiffs] at hi; omega))
          (l[i + 1]'(by rw [length_adjDiffs] at hi; omega))
  | [], _, hi => by simp [adjDiffs] at hi
  | [_], _, hi => by simp [adjDiffs] at hi
  | _ :: t₂ :: ts, 0, _ => rfl
  | _ :: t₂ :: ts, i + 1, hi => by
    simpa [adjDiffs] using getElem_adjDiffs Dmax (t₂ :: ts) i (by simpa [adjDiffs] using hi)

/-- A `δ`-configuration `[Q₁, δ_{Q₁,Q₂}, Q₂, ..., δ_{Q_{m-1},Q_m}, Q_m]` over signature `sig`
with truncation threshold `Dmax` (Section 5.1, `main.tex:658-665`). -/
@[ext]
structure DeltaConfig (sig : TypedSignature) (Dmax : ℕ) : Type where
  /-- Sequence of ground facts `[Q₁, ..., Q_m]` in non-decreasing timestamp order. -/
  facts : List (GroundFact sig)
  /-- Sequence of `m - 1` adjacent truncated time differences `[δ_{Q₁,Q₂}, ..., δ_{Q_{m-1},Q_m}]`.
  -/
  diffs : List (TruncDiff Dmax)
  /-- There are `m - 1` adjacent differences for `m` facts. -/
  len_diffs : diffs.length = facts.length - 1

instance {sig : TypedSignature} [DecidableEq sig.PredSym] [DecidableEq sig.FunSym] (Dmax : ℕ) :
    DecidableEq (DeltaConfig sig Dmax) := fun a b =>
  match decEq a.facts b.facts, decEq a.diffs b.diffs with
  | isTrue hf, isTrue hd => isTrue (DeltaConfig.ext hf hd)
  | isFalse hf, _ => isFalse (fun h => hf (congrArg DeltaConfig.facts h))
  | _, isFalse hd => isFalse (fun h => hd (congrArg DeltaConfig.diffs h))

/-- Canonical `δ`-configuration `δ_{S, Dmax}` of a concrete configuration `S`. -/
@[expose, simps] def toDeltaConfig {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (Dmax : ℕ) (S : Configuration sig) : DeltaConfig sig Dmax where
  facts := (sortedFacts S).map TimestampedFact.fact
  diffs := adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)
  len_diffs := by simp [length_adjDiffs]

/-- **Equivalence `S₁ ≡_{Dmax} S₂` (Section 5.1, `main.tex:667-668`)**: two configurations are
equivalent if and only if they have the exact same `δ`-configuration. -/
@[expose] def DeltaEquiv {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (Dmax : ℕ) (S₁ S₂ : Configuration sig) : Prop :=
  toDeltaConfig Dmax S₁ = toDeltaConfig Dmax S₂

theorem deltaEquiv_refl {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    (Dmax : ℕ) (S : Configuration sig) : DeltaEquiv Dmax S S := rfl

theorem deltaEquiv_symm {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {S₁ S₂ : Configuration sig} (h : DeltaEquiv Dmax S₁ S₂) :
    DeltaEquiv Dmax S₂ S₁ := h.symm

theorem deltaEquiv_trans {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {S₁ S₂ S₃ : Configuration sig}
    (h₁₂ : DeltaEquiv Dmax S₁ S₂) (h₂₃ : DeltaEquiv Dmax S₂ S₃) :
    DeltaEquiv Dmax S₁ S₃ := h₁₂.trans h₂₃

/-! ### Pairwise Truncated-Difference Characterization & Permutation Lemma -/

/-- Equivalent configurations have sorted lists of the same length, identical facts at every index,
identical timestamp orderings, and identical pairwise truncated differences at all index pairs. -/
theorem deltaEquiv_sorted_props {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {S₁ S₂ : Configuration sig} (h : DeltaEquiv Dmax S₁ S₂) :
    ∃ (hlen : (sortedFacts S₁).length = (sortedFacts S₂).length),
      (∀ (i : ℕ) (hi : i < (sortedFacts S₁).length),
        (sortedFacts S₁)[i].fact = ((sortedFacts S₂)[i]'(hlen ▸ hi)).fact) ∧
      (∀ (i j : ℕ) (hi : i < (sortedFacts S₁).length) (hj : j < (sortedFacts S₁).length),
        (sortedFacts S₁)[i].time ≤ (sortedFacts S₁)[j].time ↔
          ((sortedFacts S₂)[i]'(hlen ▸ hi)).time ≤ ((sortedFacts S₂)[j]'(hlen ▸ hj)).time) ∧
      (∀ (i j : ℕ) (hi : i < (sortedFacts S₁).length) (hj : j < (sortedFacts S₁).length),
        (sortedFacts S₁)[i].time ≤ (sortedFacts S₁)[j].time →
        TruncDiff.ofNatSub Dmax (sortedFacts S₁)[i].time (sortedFacts S₁)[j].time =
          TruncDiff.ofNatSub Dmax ((sortedFacts S₂)[i]'(hlen ▸ hi)).time
            ((sortedFacts S₂)[j]'(hlen ▸ hj)).time) := by
  have hfacts : (sortedFacts S₁).map TimestampedFact.fact =
      (sortedFacts S₂).map TimestampedFact.fact := congrArg DeltaConfig.facts h
  have hdiffs : adjDiffs Dmax ((sortedFacts S₁).map TimestampedFact.time) =
      adjDiffs Dmax ((sortedFacts S₂).map TimestampedFact.time) := congrArg DeltaConfig.diffs h
  have hlen : (sortedFacts S₁).length = (sortedFacts S₂).length := by
    have := congrArg List.length hfacts
    simpa using this
  have htd_le : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < (sortedFacts S₁).length),
      TruncDiff.ofNatSub Dmax (sortedFacts S₁)[i].time (sortedFacts S₁)[j].time =
        TruncDiff.ofNatSub Dmax ((sortedFacts S₂)[i]'(by omega)).time
          ((sortedFacts S₂)[j]'(by omega)).time := by
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp only [Nat.add_zero, TruncDiff.ofNatSub_self]
    | succ d ih =>
      have hprev := ih (by omega)
      have hmono1 : (sortedFacts S₁)[i].time ≤ (sortedFacts S₁)[i + d].time :=
        sortedFacts_time_mono S₁ (Nat.le_add_right i d) (by omega)
      have hmono1' : (sortedFacts S₁)[i + d].time ≤ (sortedFacts S₁)[i + d + 1].time :=
        sortedFacts_time_mono S₁ (Nat.le_succ _) (by omega)
      have hmono2 : ((sortedFacts S₂)[i]'(by omega)).time ≤
          ((sortedFacts S₂)[i + d]'(by omega)).time :=
        sortedFacts_time_mono S₂ (Nat.le_add_right i d) (by omega)
      have hmono2' : ((sortedFacts S₂)[i + d]'(by omega)).time ≤
          ((sortedFacts S₂)[i + d + 1]'(by omega)).time :=
        sortedFacts_time_mono S₂ (Nat.le_succ _) (by omega)
      have hadj : TruncDiff.ofNatSub Dmax (sortedFacts S₁)[i + d].time
          (sortedFacts S₁)[i + d + 1].time =
          TruncDiff.ofNatSub Dmax ((sortedFacts S₂)[i + d]'(by omega)).time
            ((sortedFacts S₂)[i + d + 1]'(by omega)).time := by
        have hlt1 : i + d < (adjDiffs Dmax ((sortedFacts S₁).map TimestampedFact.time)).length := by
          rw [length_adjDiffs, List.length_map]; omega
        have hlt2 : i + d < (adjDiffs Dmax ((sortedFacts S₂).map TimestampedFact.time)).length := by
          rw [← hdiffs]; exact hlt1
        have h1 := getElem_adjDiffs Dmax ((sortedFacts S₁).map TimestampedFact.time) (i + d) hlt1
        have h2 := getElem_adjDiffs Dmax ((sortedFacts S₂).map TimestampedFact.time) (i + d) hlt2
        have hget : (adjDiffs Dmax ((sortedFacts S₁).map TimestampedFact.time))[i + d]'hlt1 =
            (adjDiffs Dmax ((sortedFacts S₂).map TimestampedFact.time))[i + d]'hlt2 := by
          have := congrArg (fun l => l[i + d]?) hdiffs
          simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
            Option.some.injEq] at this
          exact this
        rw [h1, h2] at hget
        simpa only [List.getElem_map] using hget
      have hadd1 := TruncDiff.ofNatSub_add (Dmax := Dmax) hmono1 hmono1'
      have hadd2 := TruncDiff.ofNatSub_add (Dmax := Dmax) hmono2 hmono2'
      change TruncDiff.ofNatSub Dmax (sortedFacts S₁)[i].time (sortedFacts S₁)[i + d + 1].time =
        TruncDiff.ofNatSub Dmax ((sortedFacts S₂)[i]'(by omega)).time
          ((sortedFacts S₂)[i + d + 1]'(by omega)).time
      rw [hadd1, hadd2, hprev, hadj]
  have hle_iff : ∀ (i j : ℕ) (hi : i < (sortedFacts S₁).length) (hj : j < (sortedFacts S₁).length),
      (sortedFacts S₁)[i].time ≤ (sortedFacts S₁)[j].time ↔
        ((sortedFacts S₂)[i]'(hlen ▸ hi)).time ≤ ((sortedFacts S₂)[j]'(hlen ▸ hj)).time := by
    intro i j hi hj
    rcases le_total i j with hij | hji
    · exact ⟨fun _ => sortedFacts_time_mono S₂ hij (hlen ▸ hj),
        fun _ => sortedFacts_time_mono S₁ hij hj⟩
    · have h1 := sortedFacts_time_mono S₁ hji hi
      have h2 := sortedFacts_time_mono S₂ hji (hlen ▸ hi)
      have heq := htd_le j i hji hi
      have heq_iff : (sortedFacts S₁)[j].time = (sortedFacts S₁)[i].time ↔
          ((sortedFacts S₂)[j]'(by omega)).time = ((sortedFacts S₂)[i]'(by omega)).time := by
        rw [← TruncDiff.ofNatSub_eq_zero_iff (Dmax := Dmax) h1,
          ← TruncDiff.ofNatSub_eq_zero_iff (Dmax := Dmax) h2, heq]
      omega
  refine ⟨hlen, fun i hi => ?_, hle_iff, fun i j hi hj hle => ?_⟩
  · have hgi := congrArg (fun l => l[i]?) hfacts
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlen ▸ hi), Option.map_some, Option.some.injEq] at hgi
    exact hgi
  · rcases le_total i j with hij | hji
    · exact htd_le i j hij hj
    · have h1 := sortedFacts_time_mono S₁ hji hi
      have h2 := sortedFacts_time_mono S₂ hji (hlen ▸ hi)
      have hle2 := (hle_iff i j hi hj).mp hle
      have he1 : (sortedFacts S₁)[i].time = (sortedFacts S₁)[j].time := le_antisymm hle h1
      have he2 : ((sortedFacts S₂)[i]'(hlen ▸ hi)).time = ((sortedFacts S₂)[j]'(hlen ▸ hj)).time :=
        le_antisymm hle2 h2
      rw [he1, he2, TruncDiff.ofNatSub_self, TruncDiff.ofNatSub_self]

/-- Two pointwise-equivalent lists representing `S₁.toMultiset` and `S₂.toMultiset` yield
identical `δ`-configurations (`DeltaEquiv Dmax S₁ S₂`). -/
theorem toDeltaConfig_eq_of_list_equiv {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {S₁ S₂ : Configuration sig}
    {A B : List (TimestampedFact (GroundFact sig))}
    (hA : (A : Multiset _) = S₁.toMultiset) (hB : (B : Multiset _) = S₂.toMultiset)
    (hlen : A.length = B.length)
    (hfact : ∀ (i : ℕ) (hi : i < A.length), A[i].fact = (B[i]'(hlen ▸ hi)).fact)
    (hle : ∀ (i j : ℕ) (hi : i < A.length) (hj : j < A.length),
      A[i].time ≤ A[j].time ↔ (B[i]'(hlen ▸ hi)).time ≤ (B[j]'(hlen ▸ hj)).time)
    (htd : ∀ (i j : ℕ) (hi : i < A.length) (hj : j < A.length),
      A[i].time ≤ A[j].time →
      TruncDiff.ofNatSub Dmax A[i].time A[j].time =
        TruncDiff.ofNatSub Dmax (B[i]'(hlen ▸ hi)).time (B[j]'(hlen ▸ hj)).time) :
    DeltaEquiv Dmax S₁ S₂ := by
  let idxRel (i j : Fin A.length) : Prop :=
    A[i.val].time < A[j.val].time ∨
      (A[i.val].time = A[j.val].time ∧
        (A[i.val].fact < A[j.val].fact ∨ (A[i.val].fact = A[j.val].fact ∧ i.val ≤ j.val)))
  let _ : DecidableRel idxRel := fun i j =>
    inferInstanceAs (Decidable (A[i.val].time < A[j.val].time ∨
      (A[i.val].time = A[j.val].time ∧
        (A[i.val].fact < A[j.val].fact ∨ (A[i.val].fact = A[j.val].fact ∧ i.val ≤ j.val)))))
  let _ : IsTrans (Fin A.length) idxRel := ⟨fun i j k h1 h2 => by
    rcases h1 with h1t | ⟨h1t, h1f | ⟨h1f, h1i⟩⟩ <;>
      rcases h2 with h2t | ⟨h2t, h2f | ⟨h2f, h2i⟩⟩
    · exact Or.inl (lt_trans h1t h2t)
    · exact Or.inl (h2t ▸ h1t)
    · exact Or.inl (h2t ▸ h1t)
    · exact Or.inl (h1t.symm ▸ h2t)
    · exact Or.inr ⟨h1t.trans h2t, Or.inl (lt_trans h1f h2f)⟩
    · exact Or.inr ⟨h1t.trans h2t, Or.inl (h2f ▸ h1f)⟩
    · exact Or.inl (h1t.symm ▸ h2t)
    · exact Or.inr ⟨h1t.trans h2t, Or.inl (h1f.symm ▸ h2f)⟩
    · exact Or.inr ⟨h1t.trans h2t, Or.inr ⟨h1f.trans h2f, le_trans h1i h2i⟩⟩⟩
  let _ : Std.Antisymm idxRel := ⟨fun i j h1 h2 => by
    rcases h1 with h1t | ⟨h1t, h1f | ⟨h1f, h1i⟩⟩ <;>
      rcases h2 with h2t | ⟨h2t, h2f | ⟨h2f, h2i⟩⟩
    · omega
    · omega
    · omega
    · omega
    · exact False.elim (lt_asymm h1f h2f)
    · exact False.elim (ne_of_lt h1f h2f.symm)
    · omega
    · exact False.elim (ne_of_lt h2f h1f.symm)
    · exact Fin.ext (le_antisymm h1i h2i)⟩
  let _ : Std.Total idxRel := ⟨fun i j => by
    rcases lt_trichotomy A[i.val].time A[j.val].time with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy A[i.val].fact A[j.val].fact with hfl | hfe | hfg
      · exact Or.inl (Or.inr ⟨heq, Or.inl hfl⟩)
      · rcases le_total i.val j.val with hil | hig
        · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨hfe, hil⟩⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨hfe.symm, hig⟩⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inl hfg⟩)
    · exact Or.inr (Or.inl hgt)⟩
  let idxs : List (Fin A.length) := (List.finRange A.length : Multiset (Fin A.length)).sort idxRel
  have hidxs_perm : idxs.Perm (List.finRange A.length) :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq _ idxRel)
  have hidxs_pair : idxs.Pairwise idxRel := Multiset.pairwise_sort _ idxRel
  let Asort : List (TimestampedFact (GroundFact sig)) := idxs.map fun i => A[i.val]
  let Bsort : List (TimestampedFact (GroundFact sig)) := idxs.map fun i => B[i.val]'(hlen ▸ i.isLt)
  have hAsort_coe : (Asort : Multiset _) = S₁.toMultiset := by
    rw [← hA]
    have h1 : (List.finRange A.length).map (fun i : Fin A.length => A[i.val]) = A := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp
    exact (Multiset.coe_eq_coe.mpr (hidxs_perm.map _)).trans (by rw [h1])
  have hBsort_coe : (Bsort : Multiset _) = S₂.toMultiset := by
    rw [← hB]
    have h1 : (List.finRange A.length).map
        (fun i : Fin A.length => B[i.val]'(hlen ▸ i.isLt)) = B := by
      apply List.ext_getElem (by simp [hlen])
      intro k hk1 hk2; simp
    exact (Multiset.coe_eq_coe.mpr (hidxs_perm.map _)).trans (by rw [h1])
  have hAsort_pair : Asort.Pairwise tfLe := by
    rw [List.pairwise_map]
    refine hidxs_pair.imp fun {i j} hij => ?_
    rcases hij with ht | ⟨ht, hf | ⟨hf, -⟩⟩
    · exact Or.inl ht
    · exact Or.inr ⟨ht, le_of_lt hf⟩
    · exact Or.inr ⟨ht, le_of_eq hf⟩
  have hBsort_pair : Bsort.Pairwise tfLe := by
    rw [List.pairwise_map]
    refine hidxs_pair.imp fun {i j} hij => ?_
    have hlt_iff : A[i.val].time < A[j.val].time ↔
        (B[i.val]'(hlen ▸ i.isLt)).time < (B[j.val]'(hlen ▸ j.isLt)).time := by
      have h1 := hle i.val j.val i.isLt j.isLt
      have h2 := hle j.val i.val j.isLt i.isLt
      omega
    have heq_iff : A[i.val].time = A[j.val].time ↔
        (B[i.val]'(hlen ▸ i.isLt)).time = (B[j.val]'(hlen ▸ j.isLt)).time := by
      have h1 := hle i.val j.val i.isLt j.isLt
      have h2 := hle j.val i.val j.isLt i.isLt
      omega
    rcases hij with ht | ⟨ht, hf | ⟨hf, -⟩⟩
    · exact Or.inl (hlt_iff.mp ht)
    · exact Or.inr ⟨heq_iff.mp ht, by
        rw [← hfact i.val i.isLt, ← hfact j.val j.isLt]; exact le_of_lt hf⟩
    · exact Or.inr ⟨heq_iff.mp ht, by
        rw [← hfact i.val i.isLt, ← hfact j.val j.isLt]; exact le_of_eq hf⟩
  have hS₁ : Asort = sortedFacts S₁ := eq_sortedFacts_of_pairwise hAsort_coe hAsort_pair
  have hS₂ : Bsort = sortedFacts S₂ := eq_sortedFacts_of_pairwise hBsort_coe hBsort_pair
  unfold DeltaEquiv toDeltaConfig
  apply DeltaConfig.ext
  · dsimp only
    rw [← hS₁, ← hS₂]
    simp only [Asort, Bsort, List.map_map]
    refine List.map_congr_left fun i _ => hfact i.val i.isLt
  · dsimp only
    rw [← hS₁, ← hS₂]
    apply List.ext_getElem (by simp [Asort, Bsort, length_adjDiffs])
    intro k hk1 hk2
    rw [getElem_adjDiffs, getElem_adjDiffs]
    have hkl : k + 1 < idxs.length := by
      rw [length_adjDiffs, List.length_map] at hk1
      simp only [Asort, List.length_map] at hk1
      omega
    simp only [Asort, Bsort, List.getElem_map]
    have hidx_le : idxRel idxs[k] idxs[k + 1] :=
      List.pairwise_iff_getElem.mp hidxs_pair k (k + 1) (by omega) hkl (Nat.lt_succ_self k)
    have htime_le : A[idxs[k].val].time ≤ A[idxs[k + 1].val].time := by
      rcases hidx_le with ht | ⟨ht, -⟩ <;> omega
    exact htd idxs[k].val idxs[k + 1].val idxs[k].isLt idxs[k + 1].isLt htime_le

/-! ### Multiset Sub-List Index Extraction -/

private theorem perm_cons_eraseIdx {α : Type} :
    ∀ (L : List α) (idx : ℕ) (hidx : idx < L.length), (L[idx] :: L.eraseIdx idx).Perm L
  | [], _, hidx => by simp at hidx
  | a :: as, 0, _ => List.Perm.refl _
  | a :: as, idx + 1, hidx => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.swap _ _ _).trans ((perm_cons_eraseIdx as idx (by simpa using hidx)).cons a)

/-- Given a list `l` whose multiset is contained in `Multiset.ofList L`, we can extract distinct
indices in `L` matching `l`, together with a complementary list of remaining indices. -/
theorem exists_match_indices {α : Type} :
    ∀ (l L : List α), (l : Multiset α) ≤ (L : Multiset α) →
      ∃ (matched rem : List (Fin L.length)),
        ∃ (hmlen : matched.length = l.length),
        (matched ++ rem).Perm (List.finRange L.length) ∧
        (∀ (k : ℕ) (hk : k < l.length),
          L[(matched[k]'(hmlen ▸ hk)).val] = l[k]) := by
  intro l
  induction l with
  | nil =>
    intro L _
    exact ⟨[], List.finRange L.length, rfl, List.Perm.refl _, fun _ hk => by simp at hk⟩
  | cons x xs ih =>
    intro L hle
    have hx_mem : x ∈ L := by
      have : x ∈ (L : Multiset α) := Multiset.mem_of_le hle (by simp)
      exact Multiset.mem_coe.mp this
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hx_mem
    let L' := L.eraseIdx idx
    have hL' : L'.length = L.length - 1 := List.length_eraseIdx_of_lt hidx_lt
    have hperm_L : (x :: L').Perm L := hidx_eq ▸ perm_cons_eraseIdx L idx hidx_lt
    have hle' : (xs : Multiset α) ≤ (L' : Multiset α) := by
      have hcoe : (L : Multiset α) = x ::ₘ (L' : Multiset α) :=
        Multiset.coe_eq_coe.mpr hperm_L.symm
      rw [hcoe] at hle
      have hle_add : ({x} + (xs : Multiset α)) ≤ ({x} + (L' : Multiset α)) := by
        simpa [Multiset.singleton_add] using hle
      exact (add_le_add_iff_left {x}).mp hle_add
    obtain ⟨m', r', hm'_len, hperm', hmatch'⟩ := ih L' hle'
    let lift (j : Fin L'.length) : Fin L.length :=
      if h : j.val < idx then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hlift_get : ∀ j : Fin L'.length, L[(lift j).val] = L'[j.val] := by
      intro j
      dsimp only [lift]
      split_ifs with hj
      · exact (List.getElem_eraseIdx_of_lt (l := L) (i := idx) (j := j.val)
          j.isLt hj).symm
      · exact (List.getElem_eraseIdx_of_ge (l := L) (i := idx) (j := j.val)
          j.isLt (by omega)).symm
    have hlift_range : (⟨idx, hidx_lt⟩ :: (List.finRange L'.length).map lift).Perm
        (List.finRange L.length) := by
      have hnodup : (⟨idx, hidx_lt⟩ :: (List.finRange L'.length).map lift).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
          intro j hj
          have hv := congrArg Fin.val hj
          dsimp only [lift] at hv
          split_ifs at hv <;> dsimp only at hv <;> omega
        · refine (List.nodup_finRange L'.length).map ?_
          intro a b hab
          have hv := congrArg Fin.val hab
          dsimp only [lift] at hv
          split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
      refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange L.length)).mpr ?_
      intro a
      simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, iff_true]
      by_cases hlt : a.val < idx
      · exact Or.inr ⟨⟨a.val, by omega⟩, Fin.ext (by simp [lift, hlt])⟩
      · by_cases heq : a.val = idx
        · exact Or.inl (Fin.ext heq)
        · refine Or.inr ⟨⟨a.val - 1, by omega⟩, Fin.ext ?_⟩
          have hnot : ¬ (a.val - 1 < idx) := by omega
          simp only [lift, hnot, ↓reduceDIte]
          omega
    refine ⟨⟨idx, hidx_lt⟩ :: m'.map lift, r'.map lift, by simp [hm'_len], ?_, ?_⟩
    · have hperm_lift : ((m' ++ r').map lift).Perm ((List.finRange L'.length).map lift) :=
        hperm'.map lift
      rw [List.map_append] at hperm_lift
      exact (List.Perm.cons ⟨idx, hidx_lt⟩ hperm_lift).trans hlift_range
    · intro k hk
      cases k with
      | zero => simpa using hidx_eq
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_map]
        rw [hlift_get, hmatch' k (by simpa using hk)]

/-! ### Invariance of Critical Configurations and Tick -/

/-- Equivalent configurations satisfy the exact same critical configuration specifications
(provided `Dmax` bounds all constraint offsets in `CS`). -/
theorem deltaEquiv_isCritical_iff {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {CS : CriticalSpec sig} (hCS : CS.OffsetsBounded Dmax)
    {S₁ S₂ : Configuration sig} (heq : DeltaEquiv Dmax S₁ S₂) :
    CS.IsCritical S₁ ↔ CS.IsCritical S₂ := by
  suffices hdir : ∀ {A B : Configuration sig}, DeltaEquiv Dmax A B →
      CS.IsCritical A → CS.IsCritical B from
    ⟨hdir heq, hdir heq.symm⟩
  intro A B hAB ⟨cp, hcp, σ, τ₁, hσ, hguard₁, hsub₁⟩
  obtain ⟨hlen, hfact, hle, htd⟩ := deltaEquiv_sorted_props hAB
  rw [← sortedFacts_coe A] at hsub₁
  obtain ⟨matched, rem, hmlen, hperm, hmatch⟩ := exists_match_indices _ (sortedFacts A) hsub₁
  have hmlen' : matched.length = cp.facts.length := by
    simpa using hmlen
  classical
  let τ₂ : ℕ → ℕ := fun v =>
    if hv : ∃ k : Fin cp.facts.length, cp.facts[k.val].2 = v then
      let k := Classical.choose hv
      ((sortedFacts B)[(matched[k.val]'(by omega)).val]'(by
        have := (matched[k.val]'(by omega)).isLt; omega)).time
    else 0
  have hτ₂_match : ∀ (k : Fin cp.facts.length),
      ∃ (idx : Fin (sortedFacts A).length),
        (sortedFacts A)[idx.val].time = τ₁ cp.facts[k.val].2 ∧
        ((sortedFacts B)[idx.val]'(hlen ▸ idx.isLt)).time = τ₂ cp.facts[k.val].2 := by
    intro k
    have hv : ∃ j : Fin cp.facts.length, cp.facts[j.val].2 = cp.facts[k.val].2 := ⟨k, rfl⟩
    let j := Classical.choose hv
    have hj_eq : cp.facts[j.val].2 = cp.facts[k.val].2 := Classical.choose_spec hv
    have hj_lt : j.val < (InstantaneousRule.instPre σ τ₁ cp.facts).length := by
      simp
    let idx := matched[j.val]'(by omega)
    refine ⟨idx, ?_, ?_⟩
    · have hm := hmatch j.val hj_lt
      have ht := congrArg TimestampedFact.time hm
      simp only [InstantaneousRule.getElem_instPre] at ht
      exact ht.trans (congrArg τ₁ hj_eq)
    · simp only [τ₂, dite_eq_left hv]
      rfl
  have hmatched_time_B : ∀ (k : Fin cp.facts.length),
      ((sortedFacts B)[(matched[k.val]'(by omega)).val]'(by
        have := (matched[k.val]'(by omega)).isLt; omega)).time = τ₂ cp.facts[k.val].2 := by
    intro k
    obtain ⟨idx, hAidx, hBidx⟩ := hτ₂_match k
    have hk_lt : k.val < (InstantaneousRule.instPre σ τ₁ cp.facts).length := by
      simp
    let idx_k := matched[k.val]'(by omega)
    have hAidx_k : (sortedFacts A)[idx_k.val].time = τ₁ cp.facts[k.val].2 := by
      have hm := congrArg TimestampedFact.time (hmatch k.val hk_lt)
      simpa only [InstantaneousRule.getElem_instPre] using hm
    have hle1 : (sortedFacts A)[idx_k.val].time ≤ (sortedFacts A)[idx.val].time := by omega
    have hle2 : (sortedFacts A)[idx.val].time ≤ (sortedFacts A)[idx_k.val].time := by omega
    have hB1 := (hle idx_k.val idx.val idx_k.isLt idx.isLt).mp hle1
    have hB2 := (hle idx.val idx_k.val idx.isLt idx_k.isLt).mp hle2
    rw [← hBidx]
    exact le_antisymm hB1 hB2
  refine ⟨cp, hcp, σ, τ₂, hσ, ?_, ?_⟩
  · intro c hc
    obtain ⟨⟨pl, hpl, hpl_eq⟩, ⟨pr, hpr, hpr_eq⟩⟩ := cp.guard_vars_bound c hc
    obtain ⟨kl, hkl_lt, hkl_eq⟩ := List.getElem_of_mem hpl
    obtain ⟨kr, hkr_lt, hkr_eq⟩ := List.getElem_of_mem hpr
    obtain ⟨idxl, hAl, hBl⟩ := hτ₂_match ⟨kl, hkl_lt⟩
    obtain ⟨idxr, hAr, hBr⟩ := hτ₂_match ⟨kr, hkr_lt⟩
    rw [hkl_eq, hpl_eq] at hAl hBl
    rw [hkr_eq, hpr_eq] at hAr hBr
    have hc1 := hguard₁ c hc
    have hiff := TruncDiff.eval_constraint_iff_of_truncDiff
      (hle idxl.val idxr.val idxl.isLt idxr.isLt)
      (hle idxr.val idxl.val idxr.isLt idxl.isLt)
      (htd idxl.val idxr.val idxl.isLt idxr.isLt)
      (htd idxr.val idxl.val idxr.isLt idxl.isLt)
      c.op (hCS cp hcp c hc)
    rw [hAl, hAr, hBl, hBr] at hiff
    exact (c.eval_iff_bool τ₂).mpr (hiff.mp ((c.eval_iff_bool τ₁).mp hc1))
  · rw [← sortedFacts_coe B]
    have hmap_eq : InstantaneousRule.instPre σ τ₂ cp.facts =
        matched.map (fun i => (sortedFacts B)[i.val]'(hlen ▸ i.isLt)) := by
      apply List.ext_getElem
      · simp [hmlen']
      · intro k hk1 hk2
        have hk_cp : k < cp.facts.length := by simpa using hk1
        have hk_pre : k < (InstantaneousRule.instPre σ τ₁ cp.facts).length := by
          simpa using hk_cp
        simp only [InstantaneousRule.getElem_instPre, List.getElem_map]
        apply TimestampedFact.ext
        · have hm := congrArg TimestampedFact.fact (hmatch k hk_pre)
          simp only [InstantaneousRule.getElem_instPre] at hm
          rw [← hfact _ (matched[k]'(by omega)).isLt, hm]
        · exact (hmatched_time_B ⟨k, hk_cp⟩).symm
    rw [hmap_eq]
    have hperm_B : (matched.map (fun i => (sortedFacts B)[i.val]'(hlen ▸ i.isLt)) ++
        rem.map (fun i => (sortedFacts B)[i.val]'(hlen ▸ i.isLt))).Perm (sortedFacts B) := by
      rw [← List.map_append]
      have h1 : (List.finRange (sortedFacts A).length).map
          (fun i => (sortedFacts B)[i.val]'(hlen ▸ i.isLt)) = sortedFacts B := by
        apply List.ext_getElem (by simp [hlen])
        intro k hk1 hk2; simp
      exact (hperm.map _).trans (by rw [h1])
    have hcoe_B : (sortedFacts B : Multiset _) =
        Multiset.ofList (matched.map (fun i => (sortedFacts B)[i.val]'(hlen ▸ i.isLt))) +
        Multiset.ofList (rem.map (fun i => (sortedFacts B)[i.val]'(hlen ▸ i.isLt))) := by
      rw [Multiset.coe_add]
      exact Multiset.coe_eq_coe.mpr hperm_B.symm
    rw [hcoe_B]
    exact Multiset.le_add_right _ _

/-- Equivalent future-bounded configurations remain equivalent after a Tick transition
(Appendix A, `main.tex:1085-1091`). -/
theorem deltaEquiv_tick {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax : ℕ} {S₁ S₂ : Configuration sig}
    (hfb₁ : S₁.FutureBounded Dmax) (hfb₂ : S₂.FutureBounded Dmax)
    (heq : DeltaEquiv Dmax S₁ S₂) :
    DeltaEquiv Dmax S₁.tick S₂.tick := by
  obtain ⟨hlen, hfact, hle, htd⟩ := deltaEquiv_sorted_props heq
  have htime_mem : ⟨GroundFact.time sig, S₁.globalTime⟩ ∈ sortedFacts S₁ := by
    rw [← Multiset.mem_coe, sortedFacts_coe S₁]
    exact S₁.time_mem_toMultiset
  obtain ⟨iT, hiT_lt, hiT_eq⟩ := List.getElem_of_mem htime_mem
  have hiT_B : (sortedFacts S₂)[iT]'(hlen ▸ hiT_lt) = ⟨GroundFact.time sig, S₂.globalTime⟩ := by
    have hmem : (sortedFacts S₂)[iT]'(hlen ▸ hiT_lt) ∈ S₂.toMultiset := by
      rw [← sortedFacts_coe S₂, Multiset.mem_coe]
      exact List.getElem_mem _
    rcases (S₂.mem_toMultiset_iff _).mp hmem with hT | hbody
    · exact hT
    · exfalso
      have hne := S₂.body_nonTime _ hbody
      have hf := hfact iT hiT_lt
      rw [hiT_eq] at hf
      exact hne (by rw [← hf]; rfl)
  let upd (L : List (TimestampedFact (GroundFact sig))) : List (TimestampedFact (GroundFact sig)) :=
    (List.finRange L.length).map fun i =>
      if i.val = iT then ⟨L[i.val].fact, L[i.val].time + 1⟩ else L[i.val]
  let A := upd (sortedFacts S₁)
  let B := upd (sortedFacts S₂)
  have hupd_coe : ∀ (S : Configuration sig) (hS : iT < (sortedFacts S).length)
      (hST : (sortedFacts S)[iT] = ⟨GroundFact.time sig, S.globalTime⟩),
      (upd (sortedFacts S) : Multiset _) = S.tick.toMultiset := by
    intro S hS hST
    have hperm_idx : (⟨iT, hS⟩ :: (List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).Perm
        (List.finRange (sortedFacts S).length) :=
      (List.perm_cons_erase (List.mem_finRange _)).symm
    have hmap_id : ((List.finRange (sortedFacts S).length).map fun i => (sortedFacts S)[i.val]) =
        sortedFacts S := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp
    have hbody_eq : (((List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).map
        fun i => (sortedFacts S)[i.val] : Multiset _) = S.body := by
      have h1 : (⟨GroundFact.time sig, S.globalTime⟩ ::
          ((List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).map
            fun i => (sortedFacts S)[i.val]).Perm (sortedFacts S) := by
        have := hperm_idx.map (fun i : Fin (sortedFacts S).length => (sortedFacts S)[i.val])
        simpa only [List.map_cons, hST, hmap_id] using this
      have h2 : {⟨GroundFact.time sig, S.globalTime⟩} +
          (((List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).map
            fun i => (sortedFacts S)[i.val] : Multiset _) = S.toMultiset := by
        rw [← sortedFacts_coe S, Multiset.singleton_add]
        exact Multiset.coe_eq_coe.mpr h1
      rw [Configuration.toMultiset_eq_singleton_add] at h2
      exact add_left_cancel h2
    have hupd_perm : (upd (sortedFacts S)).Perm
        (⟨GroundFact.time sig, S.globalTime + 1⟩ ::
          ((List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).map
            fun i => (sortedFacts S)[i.val]) := by
      have h1 := hperm_idx.symm.map (fun i : Fin (sortedFacts S).length =>
        if i.val = iT then ⟨(sortedFacts S)[i.val].fact, (sortedFacts S)[i.val].time + 1⟩
        else (sortedFacts S)[i.val])
      simp only [List.map_cons, ↓reduceIte, hST] at h1
      have h2 : ((List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).map
          (fun i : Fin (sortedFacts S).length =>
            if i.val = iT then ⟨(sortedFacts S)[i.val].fact, (sortedFacts S)[i.val].time + 1⟩
            else (sortedFacts S)[i.val]) =
          ((List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).map
            (fun i => (sortedFacts S)[i.val]) := by
        refine List.map_congr_left fun j hj => ?_
        have hne : j ≠ ⟨iT, hS⟩ := by
          intro hjeq
          have hnd : (List.finRange (sortedFacts S).length).Nodup := List.nodup_finRange _
          exact ((List.nodup_cons.mp (hperm_idx.nodup_iff.mpr hnd)).1) (hjeq ▸ hj)
        have hv : j.val ≠ iT := fun hv => hne (Fin.ext hv)
        simp [hv]
      rw [h2] at h1
      exact h1
    have hcoe := Multiset.coe_eq_coe.mpr hupd_perm
    rw [hcoe]
    have hcons : (({ fact := GroundFact.time sig, time := S.globalTime + 1 } ::
        ((List.finRange (sortedFacts S).length).erase ⟨iT, hS⟩).map
          fun i => (sortedFacts S)[i.val]) : Multiset _) =
        {⟨GroundFact.time sig, S.globalTime + 1⟩} + S.body := by
      rw [Multiset.singleton_add, ← hbody_eq]
      rfl
    rw [hcons]
    simp only [Configuration.toMultiset_eq_singleton_add, Configuration.tick_globalTime,
      Configuration.tick_body]
  have hA_coe : (A : Multiset _) = S₁.tick.toMultiset := hupd_coe S₁ hiT_lt hiT_eq
  have hB_coe : (B : Multiset _) = S₂.tick.toMultiset := hupd_coe S₂ (hlen ▸ hiT_lt) hiT_B
  have hfut₁ : ∀ (i : ℕ) (hi : i < (sortedFacts S₁).length),
      (sortedFacts S₁)[i].time ≤ (sortedFacts S₁)[iT].time + Dmax := by
    intro i hi
    have hmem : (sortedFacts S₁)[i] ∈ S₁.toMultiset := by
      rw [← sortedFacts_coe S₁, Multiset.mem_coe]; exact List.getElem_mem hi
    rw [hiT_eq]
    rcases (S₁.mem_toMultiset_iff _).mp hmem with hT | hbody
    · rw [hT]; dsimp; omega
    · exact hfb₁ _ hbody
  have hfut₂ : ∀ (i : ℕ) (hi : i < (sortedFacts S₂).length),
      (sortedFacts S₂)[i].time ≤ ((sortedFacts S₂)[iT]'(hlen ▸ hiT_lt)).time + Dmax := by
    intro i hi
    have hmem : (sortedFacts S₂)[i] ∈ S₂.toMultiset := by
      rw [← sortedFacts_coe S₂, Multiset.mem_coe]; exact List.getElem_mem hi
    rw [hiT_B]
    rcases (S₂.mem_toMultiset_iff _).mp hmem with hT | hbody
    · rw [hT]; dsimp; omega
    · exact hfb₂ _ hbody
  refine toDeltaConfig_eq_of_list_equiv hA_coe hB_coe (by simp [A, B, upd, hlen]) ?_ ?_ ?_
  · intro i hi
    have hi' : i < (sortedFacts S₁).length := by simpa [A, upd] using hi
    simp only [A, B, upd, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    split_ifs <;> exact hfact i hi'
  · intro i j hi hj
    have hi' : i < (sortedFacts S₁).length := by simpa [A, upd] using hi
    have hj' : j < (sortedFacts S₁).length := by simpa [A, upd] using hj
    simp only [A, B, upd, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    by_cases h1 : i = iT <;> by_cases h2 : j = iT
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      have hle_ij := hle iT j hiT_lt hj'
      have hle_ji := hle j iT hj' hiT_lt
      omega
    · simp only [h1, h2, ↓reduceIte]
      have hle_ij := hle i iT hi' hiT_lt
      have hle_ji := hle iT i hiT_lt hi'
      by_cases hpast : (sortedFacts S₁)[i].time ≤ (sortedFacts S₁)[iT].time
      · have hpast2 := hle_ij.mp hpast
        omega
      · have hgt1 : (sortedFacts S₁)[iT].time ≤ (sortedFacts S₁)[i].time := by omega
        have hgt2 := hle_ji.mp hgt1
        have hsub1 : (sortedFacts S₁)[i].time - (sortedFacts S₁)[iT].time ≤ Dmax := by
          have := hfut₁ i hi'; omega
        have hsub_eq := TruncDiff.sub_eq_of_ofNatSub_eq hsub1 (htd iT i hiT_lt hi' hgt1)
        omega
    · simp only [h1, h2, ↓reduceIte]
      exact hle i j hi' hj'
  · intro i j hi hj hleA
    have hi' : i < (sortedFacts S₁).length := by simpa [A, upd] using hi
    have hj' : j < (sortedFacts S₁).length := by simpa [A, upd] using hj
    simp only [A, B, upd, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hleA ⊢
    by_cases h1 : i = iT <;> by_cases h2 : j = iT
    · simp [h1, h2, TruncDiff.ofNatSub_self]
    · simp only [h1, h2, ↓reduceIte] at hleA ⊢
      have hle1 : (sortedFacts S₁)[iT].time ≤ (sortedFacts S₁)[j].time := by omega
      have hle2 : ((sortedFacts S₂)[iT]'(hlen ▸ hiT_lt)).time ≤
          ((sortedFacts S₂)[j]'(hlen ▸ hj')).time := (hle iT j hiT_lt hj').mp hle1
      have htd0 := htd iT j hiT_lt hj' hle1
      have hsub_le1 : (sortedFacts S₁)[j].time - (sortedFacts S₁)[iT].time ≤ Dmax := by
        have := hfut₁ j hj'; omega
      have hsub_eq := TruncDiff.sub_eq_of_ofNatSub_eq hsub_le1 htd0
      have hsub_le2 : ((sortedFacts S₂)[j]'(hlen ▸ hj')).time -
          ((sortedFacts S₂)[iT]'(hlen ▸ hiT_lt)).time ≤ Dmax := by
        have := hfut₂ j (hlen ▸ hj'); omega
      unfold TruncDiff.ofNatSub
      split_ifs <;> first | omega | exact congrArg TruncDiff.finite (Fin.ext (by dsimp; omega))
    · simp only [h1, h2, ↓reduceIte] at hleA ⊢
      by_cases hpast : (sortedFacts S₁)[i].time ≤ (sortedFacts S₁)[iT].time
      · have hpast2 := (hle i iT hi' hiT_lt).mp hpast
        have htd0 := htd i iT hi' hiT_lt hpast
        unfold TruncDiff.ofNatSub at htd0 ⊢
        by_cases ha : (sortedFacts S₁)[iT].time - (sortedFacts S₁)[i].time ≤ Dmax <;>
          by_cases hb : ((sortedFacts S₂)[iT]'(hlen ▸ hiT_lt)).time -
            ((sortedFacts S₂)[i]'(hlen ▸ hi')).time ≤ Dmax
        · rw [dite_eq_left ha, dite_eq_left hb] at htd0
          injection htd0 with hf
          have hv := congrArg Fin.val hf
          dsimp only at hv
          split_ifs <;>
            first | rfl | omega | exact congrArg TruncDiff.finite (Fin.ext (by dsimp; omega))
        · rw [dite_eq_left ha, dite_eq_right hb] at htd0; cases htd0
        · rw [dite_eq_right ha, dite_eq_left hb] at htd0; cases htd0
        · split_ifs <;> first | rfl | omega
      · have hgt1 : (sortedFacts S₁)[iT].time ≤ (sortedFacts S₁)[i].time := by omega
        have htd0 := htd iT i hiT_lt hi' hgt1
        have hsub1 : (sortedFacts S₁)[i].time - (sortedFacts S₁)[iT].time ≤ Dmax := by
          have := hfut₁ i hi'; omega
        have hsub_eq := TruncDiff.sub_eq_of_ofNatSub_eq hsub1 htd0
        have hle2 : ((sortedFacts S₂)[iT]'(hlen ▸ hiT_lt)).time ≤
            ((sortedFacts S₂)[i]'(hlen ▸ hi')).time := (hle iT i hiT_lt hi').mp hgt1
        have heq1 : (sortedFacts S₁)[i].time = (sortedFacts S₁)[iT].time + 1 := by omega
        have heq2 : ((sortedFacts S₂)[i]'(hlen ▸ hi')).time =
            ((sortedFacts S₂)[iT]'(hlen ▸ hiT_lt)).time + 1 := by omega
        rw [heq1, heq2, TruncDiff.ofNatSub_self, TruncDiff.ofNatSub_self]
    · simp only [h1, h2, ↓reduceIte] at hleA ⊢
      exact htd i j hi' hj' hleA

end Papers.arxiv_1606_07886
