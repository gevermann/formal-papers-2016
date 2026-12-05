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

public import Papers.arxiv_1604_05272.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Venn-Diagram Identities, Fréchet Bounds, and Single-Scan DP Recurrence

Formalizes the support-sequence algebra and multi-level dynamic programming recurrence of
Vangipuram Radhakrishna, P. V. Kumar, and V. Janaki, *A Novel Approach for Mining Similarity
Profiled Temporal Association Patterns* (`arXiv:1604.05272`, Sections 3.4–3.7.1, Equations 1–9).

## Main results

* `TemporalDatabase.positiveSupport_add_negativeSupport`: `S_P(P, t) + S_N(P, t) = 1` (§3.4).
* `TemporalDatabase.positiveSupportSeq_union_eq_sub_mixed_left` and
  `TemporalDatabase.positiveSupportSeq_union_eq_sub_mixed_right`: Venn-diagram complementation
  identities `I_i I_j = I_i - I_i \bar{I}_j = I_j - I_j \bar{I}_i` (Equations 3–4, §3.6).
* `vennMinSeq_oneSeq_sub`, `vennMaxSeq_oneSeq_sub`, `vennMinSeq_oneSeq_sub_comm`,
  `vennMaxSeq_oneSeq_sub_comm`: exact equivalence of Equations (5)–(6) with the Fréchet bounds
  `LBSTS`/`UBSTS` (Equations 8–9) and symmetry of both Venn-diagram forms (§3.5 Step 4, §4A).
* `stepMin_oneSeq_sub`, `stepMax_oneSeq_sub`: exact collapse of the four-case recurrence
  (Equations 1–2, §3.5 Step 5) to `(lbsts L v, ubsts U v)`.
* `dpBounds_fst_eq_frechetLowerSeq`, `dpBounds_snd_eq_frechetUpperSeq`,
  `dpBounds_eq_of_toFinset_eq`, `dpBounds_sound`: closed-form `k`-way Fréchet–Bonferroni
  characterization, order-invariance, and universal soundness of the single-scan dynamic
  programming recurrence for arbitrary itemset size `k ≥ 1`.
-/

public section

namespace Papers.arxiv_1604_05272

universe u v

private lemma euclideanSpace_le_iff {τ : Type v} {u v : EuclideanSpace ℝ τ} :
    u ≤ v ↔ ∀ t : τ, u t ≤ v t := by
  rfl

section BasicSupports

variable {α : Type u} {τ : Type v} (D : TemporalDatabase α τ)

/-- Positive support is nonnegative. -/
public theorem TemporalDatabase.positiveSupport_nonneg (P : Finset α) (t : τ) :
    0 ≤ D.positiveSupport P t := by
  rw [TemporalDatabase.positiveSupport_eq_div]
  positivity

/-- Positive support is at most `1`. -/
public theorem TemporalDatabase.positiveSupport_le_one (P : Finset α) (t : τ) :
    D.positiveSupport P t ≤ 1 := by
  rw [TemporalDatabase.positiveSupport_eq_div, div_le_one (D.slots_length_real_pos t)]
  exact_mod_cast D.positiveCount_le_length t P

/-- Positive and negative supports sum to `1` in every time slot (§3.4, Table 4). -/
public theorem TemporalDatabase.positiveSupport_add_negativeSupport (P : Finset α) (t : τ) :
    D.positiveSupport P t + D.negativeSupport P t = 1 := by
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.negativeSupport_eq_div, ← add_div]
  have hcast :
      (D.positiveCount t P : ℝ) + (D.negativeCount t P : ℝ) = ((D.slots t).length : ℝ) := by
    exact_mod_cast D.positiveCount_add_negativeCount t P
  rw [hcast, div_self (ne_of_gt (D.slots_length_real_pos t))]

/-- Negative support equals `1 - positiveSupport` (§3.4, §3.6 Step 1). -/
public theorem TemporalDatabase.negativeSupport_eq_one_sub (P : Finset α) (t : τ) :
    D.negativeSupport P t = 1 - D.positiveSupport P t := by
  linarith [D.positiveSupport_add_negativeSupport P t]

/-- Negative support is nonnegative. -/
public theorem TemporalDatabase.negativeSupport_nonneg (P : Finset α) (t : τ) :
    0 ≤ D.negativeSupport P t := by
  rw [TemporalDatabase.negativeSupport_eq_div]
  positivity

/-- Negative support is at most `1`. -/
public theorem TemporalDatabase.negativeSupport_le_one (P : Finset α) (t : τ) :
    D.negativeSupport P t ≤ 1 := by
  linarith [D.positiveSupport_nonneg P t, D.positiveSupport_add_negativeSupport P t]

/-- Mixed support is nonnegative. -/
public theorem TemporalDatabase.mixedSupport_nonneg (P Q : Finset α) (t : τ) :
    0 ≤ D.mixedSupport P Q t := by
  rw [TemporalDatabase.mixedSupport_eq_div]
  positivity

/-- Mixed support is at most `1`. -/
public theorem TemporalDatabase.mixedSupport_le_one (P Q : Finset α) (t : τ) :
    D.mixedSupport P Q t ≤ 1 := by
  rw [TemporalDatabase.mixedSupport_eq_div, div_le_one (D.slots_length_real_pos t)]
  exact_mod_cast (D.mixedCount_le_positiveCount t P Q).trans (D.positiveCount_le_length t P)

/-- Negative support sequence equals `oneSeq - positiveSupportSeq`. -/
public theorem TemporalDatabase.negativeSupportSeq_eq_oneSeq_sub (P : Finset α) :
    D.negativeSupportSeq P = oneSeq - D.positiveSupportSeq P := by
  ext t
  rw [D.negativeSupportSeq_apply, PiLp.sub_apply, oneSeq_apply, D.positiveSupportSeq_apply]
  exact D.negativeSupport_eq_one_sub P t

/-- Positive support of the empty itemset is identically `1`. -/
public theorem TemporalDatabase.positiveSupport_empty (t : τ) :
    D.positiveSupport ∅ t = 1 := by
  rw [TemporalDatabase.positiveSupport_eq_div, D.positiveCount_empty t,
    div_self (ne_of_gt (D.slots_length_real_pos t))]

/-- Negative support of the empty itemset is identically `0`. -/
public theorem TemporalDatabase.negativeSupport_empty (t : τ) :
    D.negativeSupport ∅ t = 0 := by
  rw [D.negativeSupport_eq_one_sub, D.positiveSupport_empty, sub_self]

/-- Apriori anti-monotonicity of positive support: `P ⊆ Q` implies `S_P(Q, t) ≤ S_P(P, t)`. -/
public theorem TemporalDatabase.positiveSupport_antitone {P Q : Finset α} (hPQ : P ⊆ Q) (t : τ) :
    D.positiveSupport Q t ≤ D.positiveSupport P t := by
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.positiveSupport_eq_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (D.positiveCount_antitone t hPQ))
    (le_of_lt (D.slots_length_real_pos t))

/-- Monotonicity of negative support: `P ⊆ Q` implies `S_N(P, t) ≤ S_N(Q, t)`. -/
public theorem TemporalDatabase.negativeSupport_mono {P Q : Finset α} (hPQ : P ⊆ Q) (t : τ) :
    D.negativeSupport P t ≤ D.negativeSupport Q t := by
  linarith [D.positiveSupport_antitone hPQ t,
    D.negativeSupport_eq_one_sub P t, D.negativeSupport_eq_one_sub Q t]

/-- Vector anti-monotonicity of positive support sequences. -/
public theorem TemporalDatabase.positiveSupportSeq_antitone {P Q : Finset α} (hPQ : P ⊆ Q) :
    D.positiveSupportSeq Q ≤ D.positiveSupportSeq P := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [D.positiveSupportSeq_apply, D.positiveSupportSeq_apply]
  exact D.positiveSupport_antitone hPQ t

/-- Positive support sequences are nonnegative. -/
public theorem TemporalDatabase.positiveSupportSeq_nonneg (P : Finset α) :
    0 ≤ D.positiveSupportSeq P := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [PiLp.zero_apply, D.positiveSupportSeq_apply]
  exact D.positiveSupport_nonneg P t

/-- Positive support sequences are bounded above by `oneSeq`. -/
public theorem TemporalDatabase.positiveSupportSeq_le_oneSeq (P : Finset α) :
    D.positiveSupportSeq P ≤ oneSeq := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [D.positiveSupportSeq_apply, oneSeq_apply]
  exact D.positiveSupport_le_one P t

/-- Negative support sequences are nonnegative. -/
public theorem TemporalDatabase.negativeSupportSeq_nonneg (P : Finset α) :
    0 ≤ D.negativeSupportSeq P := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [PiLp.zero_apply, D.negativeSupportSeq_apply]
  exact D.negativeSupport_nonneg P t

/-- Negative support sequences are bounded above by `oneSeq`. -/
public theorem TemporalDatabase.negativeSupportSeq_le_oneSeq (P : Finset α) :
    D.negativeSupportSeq P ≤ oneSeq := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [D.negativeSupportSeq_apply, oneSeq_apply]
  exact D.negativeSupport_le_one P t

end BasicSupports

section VennAndFrechet

variable {α : Type u} {τ : Type v} (D : TemporalDatabase α τ)

/-- **Equation (4)** (§3.5 Step 4, §3.6 Step 4.1): pointwise Venn-diagram complementation identity
`S_P(P ∪ Q, t) = S_P(P, t) - S(P ∧ ¬ Q, t)`. -/
public theorem TemporalDatabase.positiveSupport_union_eq_sub_mixed_left [DecidableEq α]
    (P Q : Finset α) (t : τ) :
    D.positiveSupport (P ∪ Q) t = D.positiveSupport P t - D.mixedSupport P Q t := by
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.positiveSupport_eq_div,
    TemporalDatabase.mixedSupport_eq_div, ← sub_div]
  have hcast :
      (D.positiveCount t (P ∪ Q) : ℝ) + (D.mixedCount t P Q : ℝ) = (D.positiveCount t P : ℝ) := by
    exact_mod_cast D.positiveCount_union_add_mixedCount t P Q
  have hsub :
      (D.positiveCount t (P ∪ Q) : ℝ) = (D.positiveCount t P : ℝ) - (D.mixedCount t P Q : ℝ) := by
    linarith
  rw [hsub]

/-- **Equation (3)** (§3.5 Step 4, §3.6 Step 4.1): symmetric Venn-diagram complementation identity
`S_P(P ∪ Q, t) = S_P(Q, t) - S(Q ∧ ¬ P, t)`. -/
public theorem TemporalDatabase.positiveSupport_union_eq_sub_mixed_right [DecidableEq α]
    (P Q : Finset α) (t : τ) :
    D.positiveSupport (P ∪ Q) t = D.positiveSupport Q t - D.mixedSupport Q P t := by
  rw [Finset.union_comm]
  exact D.positiveSupport_union_eq_sub_mixed_left Q P t

/-- Vector form of **Equation (4)**: `S(P ∪ Q) = S(P) - S(P ∧ ¬ Q)`. -/
public theorem TemporalDatabase.positiveSupportSeq_union_eq_sub_mixed_left [DecidableEq α]
    (P Q : Finset α) :
    D.positiveSupportSeq (P ∪ Q) = D.positiveSupportSeq P - D.mixedSupportSeq P Q := by
  ext t
  rw [D.positiveSupportSeq_apply, PiLp.sub_apply, D.positiveSupportSeq_apply,
    D.mixedSupportSeq_apply]
  exact D.positiveSupport_union_eq_sub_mixed_left P Q t

/-- Vector form of **Equation (3)**: `S(P ∪ Q) = S(Q) - S(Q ∧ ¬ P)`. -/
public theorem TemporalDatabase.positiveSupportSeq_union_eq_sub_mixed_right [DecidableEq α]
    (P Q : Finset α) :
    D.positiveSupportSeq (P ∪ Q) = D.positiveSupportSeq Q - D.mixedSupportSeq Q P := by
  ext t
  rw [D.positiveSupportSeq_apply, PiLp.sub_apply, D.positiveSupportSeq_apply,
    D.mixedSupportSeq_apply]
  exact D.positiveSupport_union_eq_sub_mixed_right P Q t

/-- Equivalence of Equations (3) and (4) (§3.5 Step 4, §4A: "Both these expressions give same
result"): `S(P) - S(P ∧ ¬ Q) = S(Q) - S(Q ∧ ¬ P)`. -/
public theorem TemporalDatabase.sub_mixedSupportSeq_comm (P Q : Finset α) :
    D.positiveSupportSeq P - D.mixedSupportSeq P Q =
      D.positiveSupportSeq Q - D.mixedSupportSeq Q P := by
  classical
  rw [← D.positiveSupportSeq_union_eq_sub_mixed_left,
    ← D.positiveSupportSeq_union_eq_sub_mixed_right]

/-- Soundness of **Equation (9)** (`LBSTS`) for joint positive support `P ∪ Q`. -/
public theorem TemporalDatabase.lbsts_le_positiveSupportSeq_union [DecidableEq α]
    (P Q : Finset α) :
    lbsts (D.positiveSupportSeq P) (D.positiveSupportSeq Q) ≤ D.positiveSupportSeq (P ∪ Q) := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [lbsts_apply, D.positiveSupportSeq_apply, D.positiveSupportSeq_apply,
    D.positiveSupportSeq_apply]
  refine max_le ?_ (D.positiveSupport_nonneg (P ∪ Q) t)
  have hpos := D.slots_length_real_pos t
  have hcard :
      (D.positiveCount t P : ℝ) + (D.positiveCount t Q : ℝ) ≤
        (D.positiveCount t (P ∪ Q) : ℝ) + ((D.slots t).length : ℝ) := by
    exact_mod_cast D.positiveCount_add_le_union_add_length t P Q
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.positiveSupport_eq_div,
    TemporalDatabase.positiveSupport_eq_div]
  have hdiv :
      ((D.positiveCount t P : ℝ) + (D.positiveCount t Q : ℝ) - ((D.slots t).length : ℝ)) /
          ((D.slots t).length : ℝ) ≤
        (D.positiveCount t (P ∪ Q) : ℝ) / ((D.slots t).length : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  have hne := ne_of_gt hpos
  calc
    (D.positiveCount t P : ℝ) / ((D.slots t).length : ℝ) +
        (D.positiveCount t Q : ℝ) / ((D.slots t).length : ℝ) - 1
        = ((D.positiveCount t P : ℝ) + (D.positiveCount t Q : ℝ) - ((D.slots t).length : ℝ)) /
            ((D.slots t).length : ℝ) := by
          field_simp [hne]
    _ ≤ (D.positiveCount t (P ∪ Q) : ℝ) / ((D.slots t).length : ℝ) := hdiv

/-- Soundness of **Equation (8)** (`UBSTS`) for joint positive support `P ∪ Q`. -/
public theorem TemporalDatabase.positiveSupportSeq_union_le_ubsts [DecidableEq α]
    (P Q : Finset α) :
    D.positiveSupportSeq (P ∪ Q) ≤ ubsts (D.positiveSupportSeq P) (D.positiveSupportSeq Q) := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [ubsts_apply, D.positiveSupportSeq_apply, D.positiveSupportSeq_apply,
    D.positiveSupportSeq_apply]
  exact le_min (D.positiveSupport_antitone Finset.subset_union_left t)
    (D.positiveSupport_antitone Finset.subset_union_right t)

/-- Soundness of **Equation (9)** (`LBSTS`) for mixed support `P ∧ ¬ Q`. -/
public theorem TemporalDatabase.lbsts_le_mixedSupportSeq (P Q : Finset α) :
    lbsts (D.positiveSupportSeq P) (D.negativeSupportSeq Q) ≤ D.mixedSupportSeq P Q := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [lbsts_apply, D.positiveSupportSeq_apply, D.negativeSupportSeq_apply,
    D.mixedSupportSeq_apply]
  refine max_le ?_ (D.mixedSupport_nonneg P Q t)
  have hpos := D.slots_length_real_pos t
  have hcard :
      (D.positiveCount t P : ℝ) + (D.negativeCount t Q : ℝ) ≤
        (D.mixedCount t P Q : ℝ) + ((D.slots t).length : ℝ) := by
    exact_mod_cast D.positiveCount_add_negativeCount_le_mixedCount_add_length t P Q
  rw [TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.negativeSupport_eq_div,
    TemporalDatabase.mixedSupport_eq_div]
  have hdiv :
      ((D.positiveCount t P : ℝ) + (D.negativeCount t Q : ℝ) - ((D.slots t).length : ℝ)) /
          ((D.slots t).length : ℝ) ≤
        (D.mixedCount t P Q : ℝ) / ((D.slots t).length : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  have hne := ne_of_gt hpos
  calc
    (D.positiveCount t P : ℝ) / ((D.slots t).length : ℝ) +
        (D.negativeCount t Q : ℝ) / ((D.slots t).length : ℝ) - 1
        = ((D.positiveCount t P : ℝ) + (D.negativeCount t Q : ℝ) - ((D.slots t).length : ℝ)) /
            ((D.slots t).length : ℝ) := by
          field_simp [hne]
    _ ≤ (D.mixedCount t P Q : ℝ) / ((D.slots t).length : ℝ) := hdiv

/-- Soundness of **Equation (8)** (`UBSTS`) for mixed support `P ∧ ¬ Q`. -/
public theorem TemporalDatabase.mixedSupportSeq_le_ubsts (P Q : Finset α) :
    D.mixedSupportSeq P Q ≤ ubsts (D.positiveSupportSeq P) (D.negativeSupportSeq Q) := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [ubsts_apply, D.mixedSupportSeq_apply, D.positiveSupportSeq_apply,
    D.negativeSupportSeq_apply, TemporalDatabase.mixedSupport_eq_div,
    TemporalDatabase.positiveSupport_eq_div, TemporalDatabase.negativeSupport_eq_div]
  have hnn := le_of_lt (D.slots_length_real_pos t)
  exact le_min
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (D.mixedCount_le_positiveCount t P Q)) hnn)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (D.mixedCount_le_negativeCount t P Q)) hnn)

/-- Algebraic duality for **Equation (5)**: `u - UBSTS(u, 1 - v) = LBSTS(u, v)` for all vectors
`u, v : EuclideanSpace ℝ τ`. -/
public theorem vennMinSeq_oneSeq_sub (u v : EuclideanSpace ℝ τ) :
    vennMinSeq u (oneSeq - v) = lbsts u v := by
  ext t
  rw [vennMinSeq_apply, lbsts_apply, PiLp.sub_apply, oneSeq_apply]
  rcases le_total (u t) (1 - v t) with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

/-- Algebraic duality for **Equation (6)**: `u - LBSTS(u, 1 - v) = UBSTS(u, v)` for all vectors
`u, v : EuclideanSpace ℝ τ`. -/
public theorem vennMaxSeq_oneSeq_sub (u v : EuclideanSpace ℝ τ) :
    vennMaxSeq u (oneSeq - v) = ubsts u v := by
  ext t
  rw [vennMaxSeq_apply, ubsts_apply, PiLp.sub_apply, oneSeq_apply]
  rcases le_total (u t) (v t) with h | h
  · rw [max_eq_right (by linarith), sub_zero, min_eq_left h]
  · rw [max_eq_left (by linarith), min_eq_right h]
    ring

/-- Symmetry of **Equation (5)** (§3.5 Step 4, §4A: "both methods give same values, left to
reader to evaluate"): computing `I_i I_j` via `I_i - UBSTS(I_i, Ī_j)` or `I_j - UBSTS(I_j, Ī_i)`
produces identical minimum support sequences. -/
public theorem vennMinSeq_oneSeq_sub_comm (u v : EuclideanSpace ℝ τ) :
    vennMinSeq u (oneSeq - v) = vennMinSeq v (oneSeq - u) := by
  rw [vennMinSeq_oneSeq_sub, vennMinSeq_oneSeq_sub]
  ext t
  simp only [lbsts_apply]
  rw [add_comm (u t) (v t)]

/-- Symmetry of **Equation (6)** (§3.5 Step 4, §4A): computing `I_i I_j` via
`I_i - LBSTS(I_i, Ī_j)` or `I_j - LBSTS(I_j, Ī_i)` produces identical maximum support
sequences. -/
public theorem vennMaxSeq_oneSeq_sub_comm (u v : EuclideanSpace ℝ τ) :
    vennMaxSeq u (oneSeq - v) = vennMaxSeq v (oneSeq - u) := by
  rw [vennMaxSeq_oneSeq_sub, vennMaxSeq_oneSeq_sub]
  ext t
  simp only [ubsts_apply]
  exact min_comm (u t) (v t)

/-- Soundness of **Equation (5)** for any two itemsets `P, Q` in `D`. -/
public theorem TemporalDatabase.vennMinSeq_le_positiveSupportSeq_union [DecidableEq α]
    (P Q : Finset α) :
    vennMinSeq (D.positiveSupportSeq P) (D.negativeSupportSeq Q) ≤
      D.positiveSupportSeq (P ∪ Q) := by
  rw [D.negativeSupportSeq_eq_oneSeq_sub, vennMinSeq_oneSeq_sub]
  exact D.lbsts_le_positiveSupportSeq_union P Q

/-- Soundness of **Equation (6)** for any two itemsets `P, Q` in `D`. -/
public theorem TemporalDatabase.positiveSupportSeq_union_le_vennMaxSeq [DecidableEq α]
    (P Q : Finset α) :
    D.positiveSupportSeq (P ∪ Q) ≤
      vennMaxSeq (D.positiveSupportSeq P) (D.negativeSupportSeq Q) := by
  rw [D.negativeSupportSeq_eq_oneSeq_sub, vennMaxSeq_oneSeq_sub]
  exact D.positiveSupportSeq_union_le_ubsts P Q

/-- Monotonicity of `lbsts` in both arguments. -/
public theorem lbsts_mono {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ τ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    lbsts u₁ v₁ ≤ lbsts u₂ v₂ := by
  rw [euclideanSpace_le_iff] at hu hv ⊢
  intro t
  rw [lbsts_apply, lbsts_apply]
  exact max_le_max_right 0 (by linarith [hu t, hv t])

/-- Monotonicity of `ubsts` in both arguments. -/
public theorem ubsts_mono {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ τ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    ubsts u₁ v₁ ≤ ubsts u₂ v₂ := by
  rw [euclideanSpace_le_iff] at hu hv ⊢
  intro t
  rw [ubsts_apply, ubsts_apply]
  exact min_le_min (hu t) (hv t)

/-- `lbsts u v` is always nonnegative. -/
public theorem lbsts_nonneg (u v : EuclideanSpace ℝ τ) : 0 ≤ lbsts u v := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [PiLp.zero_apply, lbsts_apply]
  exact le_max_right _ _

/-- `lbsts u v ≤ ubsts u v` whenever `0 ≤ u, v ≤ oneSeq`. -/
public theorem lbsts_le_ubsts {u v : EuclideanSpace ℝ τ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ oneSeq) (hv0 : 0 ≤ v) (hv1 : v ≤ oneSeq) :
    lbsts u v ≤ ubsts u v := by
  rw [euclideanSpace_le_iff] at hu0 hu1 hv0 hv1 ⊢
  intro t
  rw [lbsts_apply, ubsts_apply]
  have hu0t : 0 ≤ u t := by simpa [PiLp.zero_apply] using hu0 t
  have hu1t : u t ≤ 1 := by simpa [oneSeq_apply] using hu1 t
  have hv0t : 0 ≤ v t := by simpa [PiLp.zero_apply] using hv0 t
  have hv1t : v t ≤ 1 := by simpa [oneSeq_apply] using hv1 t
  exact max_le (le_min (by linarith) (by linarith)) (le_min hu0t hv0t)

/-- `ubsts u v ≤ oneSeq` whenever `u ≤ oneSeq`. -/
public theorem ubsts_le_oneSeq {u v : EuclideanSpace ℝ τ} (hu1 : u ≤ oneSeq) :
    ubsts u v ≤ oneSeq := by
  rw [euclideanSpace_le_iff] at hu1 ⊢
  intro t
  rw [ubsts_apply]
  exact (min_le_left _ _).trans (hu1 t)

end VennAndFrechet

section MultiLevelDP

variable {α : Type u} {τ : Type v}

/-- Ordering among the four branches of **Equation (2)** (§3.5 Step 5): branch 1 is `≤` branch 2
when `0 ≤ L ≤ 1` and `0 ≤ v ≤ 1`. -/
public theorem eq2Case1_le_eq2Case2 {L v : EuclideanSpace ℝ τ}
    (hL0 : 0 ≤ L) (hL1 : L ≤ oneSeq) (hv0 : 0 ≤ v) (hv1 : v ≤ oneSeq) :
    eq2Case1 L (oneSeq - v) ≤ eq2Case2 L (oneSeq - v) := by
  rw [eq2Case1_eq, eq2Case2_eq, vennMinSeq_oneSeq_sub, vennMaxSeq_oneSeq_sub]
  exact lbsts_le_ubsts hL0 hL1 hv0 hv1

/-- Branch 1 of **Equation (2)** is `≤` branch 3 whenever `L ≤ U`. -/
public theorem eq2Case1_le_eq2Case3 {L U v : EuclideanSpace ℝ τ} (hLU : L ≤ U) :
    eq2Case1 L (oneSeq - v) ≤ eq2Case3 U (oneSeq - v) := by
  rw [eq2Case1_eq, eq2Case3_eq, vennMinSeq_oneSeq_sub, vennMinSeq_oneSeq_sub]
  exact lbsts_mono hLU le_rfl

/-- Branch 2 of **Equation (2)** is `≤` branch 4 whenever `L ≤ U`. -/
public theorem eq2Case2_le_eq2Case4 {L U v : EuclideanSpace ℝ τ} (hLU : L ≤ U) :
    eq2Case2 L (oneSeq - v) ≤ eq2Case4 U (oneSeq - v) := by
  rw [eq2Case2_eq, eq2Case4_eq, vennMaxSeq_oneSeq_sub, vennMaxSeq_oneSeq_sub]
  exact ubsts_mono hLU le_rfl

/-- Branch 3 of **Equation (2)** is `≤` branch 4 when `0 ≤ U ≤ 1` and `0 ≤ v ≤ 1`. -/
public theorem eq2Case3_le_eq2Case4 {U v : EuclideanSpace ℝ τ}
    (hU0 : 0 ≤ U) (hU1 : U ≤ oneSeq) (hv0 : 0 ≤ v) (hv1 : v ≤ oneSeq) :
    eq2Case3 U (oneSeq - v) ≤ eq2Case4 U (oneSeq - v) := by
  rw [eq2Case3_eq, eq2Case4_eq, vennMinSeq_oneSeq_sub, vennMaxSeq_oneSeq_sub]
  exact lbsts_le_ubsts hU0 hU1 hv0 hv1

/-- **Reduction of Equation (2) minimum**: the coordinatewise minimum of the four branches of
Equation (2) equals the first branch `L - UBSTS(L, 1 - v) = LBSTS(L, v)`. -/
public theorem stepMin_oneSeq_sub {L U v : EuclideanSpace ℝ τ}
    (hL0 : 0 ≤ L) (hLU : L ≤ U) (hU1 : U ≤ oneSeq) (hv0 : 0 ≤ v) (hv1 : v ≤ oneSeq) :
    stepMin L U (oneSeq - v) = lbsts L v := by
  have hL1 : L ≤ oneSeq := hLU.trans hU1
  have h12 := euclideanSpace_le_iff.mp (eq2Case1_le_eq2Case2 hL0 hL1 hv0 hv1)
  have h13 := euclideanSpace_le_iff.mp (eq2Case1_le_eq2Case3 (v := v) hLU)
  have h14 := euclideanSpace_le_iff.mp
    ((eq2Case1_le_eq2Case2 hL0 hL1 hv0 hv1).trans (eq2Case2_le_eq2Case4 (v := v) hLU))
  ext t
  rw [stepMin_apply, min_eq_left (h12 t), min_eq_left (h13 t), min_eq_left (h14 t),
    eq2Case1_eq, vennMinSeq_oneSeq_sub]

/-- **Reduction of Equation (2) maximum**: the coordinatewise maximum of the four branches of
Equation (2) equals the fourth branch `U - LBSTS(U, 1 - v) = UBSTS(U, v)`. -/
public theorem stepMax_oneSeq_sub {L U v : EuclideanSpace ℝ τ}
    (hL0 : 0 ≤ L) (hLU : L ≤ U) (hU1 : U ≤ oneSeq) (hv0 : 0 ≤ v) (hv1 : v ≤ oneSeq) :
    stepMax L U (oneSeq - v) = ubsts U v := by
  have hU0 : 0 ≤ U := hL0.trans hLU
  have h24 := euclideanSpace_le_iff.mp (eq2Case2_le_eq2Case4 (v := v) hLU)
  have h34 := euclideanSpace_le_iff.mp (eq2Case3_le_eq2Case4 hU0 hU1 hv0 hv1)
  have h14 := euclideanSpace_le_iff.mp
    ((eq2Case1_le_eq2Case3 (v := v) hLU).trans (eq2Case3_le_eq2Case4 hU0 hU1 hv0 hv1))
  ext t
  rw [stepMax_apply]
  have h12_le : max (eq2Case1 L (oneSeq - v) t) (eq2Case2 L (oneSeq - v) t) ≤
      eq2Case4 U (oneSeq - v) t := max_le (h14 t) (h24 t)
  have h123_le : max (max (eq2Case1 L (oneSeq - v) t) (eq2Case2 L (oneSeq - v) t))
      (eq2Case3 U (oneSeq - v) t) ≤ eq2Case4 U (oneSeq - v) t := max_le h12_le (h34 t)
  rw [max_eq_right h123_le, eq2Case4_eq, vennMaxSeq_oneSeq_sub]

/-- Single-step inductive soundness of Equations (1)–(2): valid support bounds `[L, U]` for `P`
propagate to valid support bounds `[stepMin L U S_N(Q), stepMax L U S_N(Q)]` for `P ∪ Q`. -/
public theorem TemporalDatabase.step_bounds_sound [DecidableEq α]
    (D : TemporalDatabase α τ) {P Q : Finset α} {L U : EuclideanSpace ℝ τ}
    (hL0 : 0 ≤ L) (hLP : L ≤ D.positiveSupportSeq P)
    (hPU : D.positiveSupportSeq P ≤ U) (hU1 : U ≤ oneSeq) :
    0 ≤ stepMin L U (D.negativeSupportSeq Q) ∧
      stepMin L U (D.negativeSupportSeq Q) ≤ D.positiveSupportSeq (P ∪ Q) ∧
      D.positiveSupportSeq (P ∪ Q) ≤ stepMax L U (D.negativeSupportSeq Q) ∧
      stepMax L U (D.negativeSupportSeq Q) ≤ oneSeq := by
  have hLU : L ≤ U := hLP.trans hPU
  rw [D.negativeSupportSeq_eq_oneSeq_sub Q,
    stepMin_oneSeq_sub hL0 hLU hU1 (D.positiveSupportSeq_nonneg Q)
      (D.positiveSupportSeq_le_oneSeq Q),
    stepMax_oneSeq_sub hL0 hLU hU1 (D.positiveSupportSeq_nonneg Q)
      (D.positiveSupportSeq_le_oneSeq Q)]
  refine ⟨lbsts_nonneg _ _, ?_, ?_, ubsts_le_oneSeq hU1⟩
  · exact (lbsts_mono hLP le_rfl).trans (D.lbsts_le_positiveSupportSeq_union P Q)
  · exact (D.positiveSupportSeq_union_le_ubsts P Q).trans (ubsts_mono hPU le_rfl)

/-- Closed-form rewrite of `frechetLowerSeq` in terms of positive singleton supports:
`max ((∑ x ∈ P, S_P({x}, t)) - (|P| - 1)) 0`. -/
public theorem frechetLowerSeq_apply_eq_sum_sub_card (D : TemporalDatabase α τ) (P : Finset α)
    (t : τ) :
    frechetLowerSeq D P t =
      max ((∑ x ∈ P, D.positiveSupport {x} t) - ((P.card : ℝ) - 1)) 0 := by
  rw [frechetLowerSeq_apply]
  have hsum :
      ∑ x ∈ P, D.negativeSupport {x} t =
        (P.card : ℝ) - ∑ x ∈ P, D.positiveSupport {x} t := by
    calc
      ∑ x ∈ P, D.negativeSupport {x} t
          = ∑ x ∈ P, (1 - D.positiveSupport {x} t) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            exact D.negativeSupport_eq_one_sub {x} t
      _ = (∑ _x ∈ P, (1 : ℝ)) - ∑ x ∈ P, D.positiveSupport {x} t := Finset.sum_sub_distrib _ _
      _ = (P.card : ℝ) - ∑ x ∈ P, D.positiveSupport {x} t := by simp
  rw [hsum]
  congr 1
  ring

/-- `frechetLowerSeq` is nonnegative. -/
public theorem frechetLowerSeq_nonneg (D : TemporalDatabase α τ) (P : Finset α) :
    0 ≤ frechetLowerSeq D P := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [PiLp.zero_apply, frechetLowerSeq_apply]
  exact le_max_right _ _

/-- `frechetLowerSeq` is bounded above by `oneSeq`. -/
public theorem frechetLowerSeq_le_oneSeq (D : TemporalDatabase α τ) (P : Finset α) :
    frechetLowerSeq D P ≤ oneSeq := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [frechetLowerSeq_apply, oneSeq_apply]
  refine max_le ?_ zero_le_one
  have hnn : 0 ≤ ∑ x ∈ P, D.negativeSupport {x} t :=
    Finset.sum_nonneg (fun x _ ↦ D.negativeSupport_nonneg {x} t)
  linarith

/-- `frechetUpperSeq` is nonnegative. -/
public theorem frechetUpperSeq_nonneg (D : TemporalDatabase α τ) (P : Finset α) :
    0 ≤ frechetUpperSeq D P := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [PiLp.zero_apply]
  by_cases hP : P.Nonempty
  · rw [frechetUpperSeq_apply_of_nonempty D hP]
    exact Finset.le_inf' hP _ (fun x _ ↦ D.positiveSupport_nonneg {x} t)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, frechetUpperSeq_empty_apply]
    exact zero_le_one

/-- `frechetUpperSeq` is bounded above by `oneSeq`. -/
public theorem frechetUpperSeq_le_oneSeq (D : TemporalDatabase α τ) (P : Finset α) :
    frechetUpperSeq D P ≤ oneSeq := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [oneSeq_apply]
  by_cases hP : P.Nonempty
  · rw [frechetUpperSeq_apply_of_nonempty D hP]
    obtain ⟨x, hx⟩ := hP
    exact (Finset.inf'_le _ hx).trans (D.positiveSupport_le_one {x} t)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, frechetUpperSeq_empty_apply]

/-- On a singleton `{x}`, `frechetLowerSeq` equals the exact positive singleton support sequence. -/
public theorem frechetLowerSeq_singleton (D : TemporalDatabase α τ) (x : α) :
    frechetLowerSeq D {x} = D.positiveSupportSeq {x} := by
  ext t
  rw [frechetLowerSeq_apply, D.positiveSupportSeq_apply, Finset.sum_singleton,
    D.negativeSupport_eq_one_sub {x} t]
  have hnn := D.positiveSupport_nonneg {x} t
  rw [show 1 - (1 - D.positiveSupport {x} t) = D.positiveSupport {x} t by ring, max_eq_left hnn]

/-- On a singleton `{x}`, `frechetUpperSeq` equals the exact positive singleton support sequence. -/
public theorem frechetUpperSeq_singleton (D : TemporalDatabase α τ) (x : α) :
    frechetUpperSeq D {x} = D.positiveSupportSeq {x} := by
  ext t
  rw [frechetUpperSeq_apply_of_nonempty D (Finset.singleton_nonempty x),
    D.positiveSupportSeq_apply, Finset.inf'_singleton]

/-- Inserting a fresh item `y ∉ P` into `frechetLowerSeq` applies `lbsts` with `S_P({y})`. -/
public theorem frechetLowerSeq_insert [DecidableEq α] (D : TemporalDatabase α τ)
    {P : Finset α} {y : α} (hy : y ∉ P) :
    frechetLowerSeq D (insert y P) = lbsts (frechetLowerSeq D P) (D.positiveSupportSeq {y}) := by
  ext t
  rw [frechetLowerSeq_apply, lbsts_apply, frechetLowerSeq_apply,
    D.positiveSupportSeq_apply, Finset.sum_insert hy]
  have hy1 : D.positiveSupport {y} t ≤ 1 := D.positiveSupport_le_one {y} t
  have hneg := D.negativeSupport_eq_one_sub {y} t
  set A := 1 - ∑ x ∈ P, D.negativeSupport {x} t
  have h1 : 1 - (D.negativeSupport {y} t + ∑ x ∈ P, D.negativeSupport {x} t) =
      A + D.positiveSupport {y} t - 1 := by
    simp only [A]
    linarith
  rw [h1]
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left hA]

/-- Inserting any item `y` into `frechetUpperSeq` applies `ubsts` with `S_P({y})`. -/
public theorem frechetUpperSeq_insert [DecidableEq α] (D : TemporalDatabase α τ)
    (P : Finset α) (y : α) :
    frechetUpperSeq D (insert y P) = ubsts (frechetUpperSeq D P) (D.positiveSupportSeq {y}) := by
  ext t
  rw [ubsts_apply, D.positiveSupportSeq_apply]
  by_cases hP : P.Nonempty
  · rw [frechetUpperSeq_apply_of_nonempty D (Finset.insert_nonempty y P),
      frechetUpperSeq_apply_of_nonempty D hP, Finset.inf'_insert hP, min_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, frechetUpperSeq_empty_apply,
      show (insert y ∅ : Finset α) = {y} from rfl,
      frechetUpperSeq_apply_of_nonempty D (Finset.singleton_nonempty y),
      Finset.inf'_singleton, min_eq_right (D.positiveSupport_le_one {y} t)]

/-- Universal lower-bound soundness of `frechetLowerSeq` for every itemset `P`. -/
public theorem frechetLowerSeq_le_positiveSupportSeq (D : TemporalDatabase α τ) (P : Finset α) :
    frechetLowerSeq D P ≤ D.positiveSupportSeq P := by
  classical
  induction P using Finset.induction with
  | empty =>
    rw [euclideanSpace_le_iff]
    intro t
    rw [frechetLowerSeq_apply, D.positiveSupportSeq_apply, Finset.sum_empty,
      sub_zero, max_eq_left zero_le_one, D.positiveSupport_empty t]
  | @insert y P hy ih =>
    rw [frechetLowerSeq_insert D hy]
    have hstep := (lbsts_mono ih le_rfl).trans (D.lbsts_le_positiveSupportSeq_union P {y})
    have hins : P ∪ {y} = insert y P := by
      rw [Finset.union_comm, ← Finset.insert_eq]
    rwa [hins] at hstep

/-- Universal upper-bound soundness of `frechetUpperSeq` for every itemset `P`. -/
public theorem positiveSupportSeq_le_frechetUpperSeq (D : TemporalDatabase α τ) (P : Finset α) :
    D.positiveSupportSeq P ≤ frechetUpperSeq D P := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [D.positiveSupportSeq_apply]
  by_cases hP : P.Nonempty
  · rw [frechetUpperSeq_apply_of_nonempty D hP]
    exact Finset.le_inf' hP _ (fun x hx ↦
      D.positiveSupport_antitone (Finset.singleton_subset_iff.mpr hx) t)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, frechetUpperSeq_empty_apply,
      D.positiveSupport_empty t]

/-- `frechetLowerSeq D P ≤ frechetUpperSeq D P` for every itemset `P`. -/
public theorem frechetLowerSeq_le_frechetUpperSeq (D : TemporalDatabase α τ) (P : Finset α) :
    frechetLowerSeq D P ≤ frechetUpperSeq D P :=
  (frechetLowerSeq_le_positiveSupportSeq D P).trans (positiveSupportSeq_le_frechetUpperSeq D P)

/-- Anti-monotonicity of `frechetUpperSeq`: `P ⊆ Q` implies
`frechetUpperSeq D Q ≤ frechetUpperSeq D P`. -/
public theorem frechetUpperSeq_antitone (D : TemporalDatabase α τ) {P Q : Finset α}
    (hPQ : P ⊆ Q) :
    frechetUpperSeq D Q ≤ frechetUpperSeq D P := by
  rw [euclideanSpace_le_iff]
  intro t
  by_cases hP : P.Nonempty
  · have hQ : Q.Nonempty := hP.mono hPQ
    rw [frechetUpperSeq_apply_of_nonempty D hP, frechetUpperSeq_apply_of_nonempty D hQ]
    exact Finset.inf'_mono (f := fun x ↦ D.positiveSupport {x} t) hPQ hP
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, frechetUpperSeq_empty_apply]
    simpa [oneSeq_apply] using euclideanSpace_le_iff.mp (frechetUpperSeq_le_oneSeq D Q) t

/-- Anti-monotonicity of `frechetLowerSeq`: `P ⊆ Q` implies
`frechetLowerSeq D Q ≤ frechetLowerSeq D P`. -/
public theorem frechetLowerSeq_antitone (D : TemporalDatabase α τ) {P Q : Finset α}
    (hPQ : P ⊆ Q) :
    frechetLowerSeq D Q ≤ frechetLowerSeq D P := by
  rw [euclideanSpace_le_iff]
  intro t
  rw [frechetLowerSeq_apply, frechetLowerSeq_apply]
  have hsum : ∑ x ∈ P, D.negativeSupport {x} t ≤ ∑ x ∈ Q, D.negativeSupport {x} t :=
    Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun x _ _ ↦ D.negativeSupport_nonneg {x} t)
  exact max_le_max_right 0 (by linarith)

/-- **Closed-form characterization of single-scan DP bounds**: for any duplicate-free nonempty item
sequence `x :: xs`, the recursive four-case recurrence `dpBounds` (Equations 1–6) computes
exactly `(frechetLowerSeq D (x :: xs).toFinset, frechetUpperSeq D (x :: xs).toFinset)`. -/
public theorem dpBounds_eq_frechet [DecidableEq α] (D : TemporalDatabase α τ) (x : α)
    (xs : List α) (hnodup : (x :: xs).Nodup) :
    dpBounds D x xs =
      (frechetLowerSeq D (x :: xs).toFinset, frechetUpperSeq D (x :: xs).toFinset) := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [dpBounds_nil]
    simp [frechetLowerSeq_singleton, frechetUpperSeq_singleton]
  | append_singleton xs y ih =>
    have hcons : x :: (xs ++ [y]) = (x :: xs) ++ [y] := rfl
    rw [hcons, List.nodup_append] at hnodup
    rcases hnodup with ⟨hnodup_xs, _, hdisj⟩
    have hy_not_mem : y ∉ (x :: xs).toFinset := by
      rw [List.mem_toFinset]
      intro hy
      exact hdisj y hy y (List.mem_singleton_self y) rfl
    rw [dpBounds_concat, ih hnodup_xs]
    have hL0 := frechetLowerSeq_nonneg D (x :: xs).toFinset
    have hLU := frechetLowerSeq_le_frechetUpperSeq D (x :: xs).toFinset
    have hU1 := frechetUpperSeq_le_oneSeq D (x :: xs).toFinset
    have hv0 := D.positiveSupportSeq_nonneg {y}
    have hv1 := D.positiveSupportSeq_le_oneSeq {y}
    rw [D.negativeSupportSeq_eq_oneSeq_sub {y},
      stepMin_oneSeq_sub hL0 hLU hU1 hv0 hv1,
      stepMax_oneSeq_sub hL0 hLU hU1 hv0 hv1]
    have htoFinset : (x :: (xs ++ [y])).toFinset = insert y (x :: xs).toFinset := by
      ext z
      simp [or_left_comm]
    rw [htoFinset, frechetLowerSeq_insert D hy_not_mem, frechetUpperSeq_insert D]

/-- Closed-form lower bound of `dpBounds`. -/
public theorem dpBounds_fst_eq_frechetLowerSeq [DecidableEq α] (D : TemporalDatabase α τ) (x : α)
    (xs : List α) (hnodup : (x :: xs).Nodup) :
    (dpBounds D x xs).1 = frechetLowerSeq D (x :: xs).toFinset :=
  congr_arg Prod.fst (dpBounds_eq_frechet D x xs hnodup)

/-- Closed-form upper bound of `dpBounds`. -/
public theorem dpBounds_snd_eq_frechetUpperSeq [DecidableEq α] (D : TemporalDatabase α τ) (x : α)
    (xs : List α) (hnodup : (x :: xs).Nodup) :
    (dpBounds D x xs).2 = frechetUpperSeq D (x :: xs).toFinset :=
  congr_arg Prod.snd (dpBounds_eq_frechet D x xs hnodup)

/-- **Order-invariance of single-scan DP bounds**: any two duplicate-free orderings of the same
nonempty itemset produce identical lower and upper support time sequences under
Equations (1)–(6). -/
public theorem dpBounds_eq_of_toFinset_eq [DecidableEq α] (D : TemporalDatabase α τ)
    {x y : α} {xs ys : List α}
    (hx : (x :: xs).Nodup) (hy : (y :: ys).Nodup)
    (heq : (x :: xs).toFinset = (y :: ys).toFinset) :
    dpBounds D x xs = dpBounds D y ys := by
  rw [dpBounds_eq_frechet D x xs hx, dpBounds_eq_frechet D y ys hy, heq]

/-- **Universal soundness of single-scan DP bounds**: for every duplicate-free nonempty item
sequence `x :: xs`, the true support time sequence lies coordinatewise between `(dpBounds D x xs).1`
and `(dpBounds D x xs).2`. -/
public theorem dpBounds_sound [DecidableEq α] (D : TemporalDatabase α τ) (x : α)
    (xs : List α) (hnodup : (x :: xs).Nodup) :
    (dpBounds D x xs).1 ≤ D.positiveSupportSeq (x :: xs).toFinset ∧
      D.positiveSupportSeq (x :: xs).toFinset ≤ (dpBounds D x xs).2 := by
  rw [dpBounds_eq_frechet D x xs hnodup]
  exact ⟨frechetLowerSeq_le_positiveSupportSeq D _, positiveSupportSeq_le_frechetUpperSeq D _⟩

end MultiLevelDP

end Papers.arxiv_1604_05272

end
