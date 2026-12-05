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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Analytical Bounds for the CSP PTAS

This module establishes the self-contained, elementary inequalities underlying the Li–Ma–Wang
sampling PTAS (Algorithm 1, `main.tex:119–146`) and its reoptimization variant (Algorithm 4 and
Theorem 3, `main.tex:383–423`) in Aborot, Adorna, and Clemente, *"On Self-Reducibility and
Reoptimization of Closest Substring Problem"* (`arXiv:1603.02457`).

## Main definitions

* `Papers.arxiv_1603_02457.lmwExcessFactor`: the Li–Ma–Wang excess factor
  `(4 * |Σ| - 4) / (√e * (√(4r + 1) - 3))` (`main.tex:378, 416`).
* `Papers.arxiv_1603_02457.lmwApproxRatio`: the approximation ratio `1 + lmwExcessFactor`.

## Main results

* `Papers.arxiv_1603_02457.esymm_le_choose_mul_avg_pow`: Maclaurin's elementary symmetric
  inequality `∑_{|U| = r} ∏_{i ∈ U} f i ≤ C(|s|, r) * ((∑ f i) / |s|)^r`, proved by finite
  Robin-Hood averaging induction.
* `Papers.arxiv_1603_02457.card_sample_ge_le_hellinger`: hypergeometric Hellinger-Chernoff
  bound on the number of `r`-subsets where a competing symbol `b` beats or ties `a`.
* `Papers.arxiv_1603_02457.hellinger_excess_le_lmw`: zero-calculus proof that for every `r ≥ 3`
  and `0 ≤ p_b ≤ p_a < 1` with `p_a + p_b ≤ 1`,
  `((r + 1) / r) * ((p_a - p_b) / (1 - p_a)) * (1 - (√p_a - √p_b)^2)^r ≤ 4 / (√e * (√(4r+1) - 3))`.
* `Papers.arxiv_1603_02457.sum_column_excess_le_lmw`: master columnwise excess bound across all
  `r`-subsets of a `t`-row column, including the `r / (r + 1)` slack that yields both Algorithm 1
  and Algorithm 4 (Theorem 3) in one unified argument.
-/

public section

namespace Papers.arxiv_1603_02457

/-! ### Li–Ma–Wang approximation ratio -/

/-- The Li–Ma–Wang excess constant `(4 * sig - 4) / (√e * (√(4r + 1) - 3))`
(`main.tex:378, 416`). -/
@[expose] noncomputable def lmwExcessFactor (sig r : ℕ) : ℝ :=
  (4 * (sig : ℝ) - 4) / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3))

/-- The Li–Ma–Wang approximation ratio `1 + (4 * |Σ| - 4) / (√e * (√(4r + 1) - 3))`
(`main.tex:378, 416`). -/
@[expose] noncomputable def lmwApproxRatio (sig r : ℕ) : ℝ :=
  1 + lmwExcessFactor sig r

/-- For `r ≥ 3`, `√(4r + 1) - 3 > 0`. -/
theorem sqrt_four_mul_add_one_sub_three_pos {r : ℕ} (hr : 3 ≤ r) :
    0 < Real.sqrt (4 * (r : ℝ) + 1) - 3 := by
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlt : (3 : ℝ) < Real.sqrt (4 * (r : ℝ) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  linarith

/-- For `r ≥ 3`, the denominator `√e * (√(4r + 1) - 3)` is strictly positive. -/
theorem lmwDenom_pos {r : ℕ} (hr : 3 ≤ r) :
    0 < Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3) :=
  mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (sqrt_four_mul_add_one_sub_three_pos hr)

/-- For `sig ≥ 1` and `r ≥ 3`, `lmwExcessFactor sig r ≥ 0`. -/
theorem lmwExcessFactor_nonneg {sig r : ℕ} (hsig : 1 ≤ sig) (hr : 3 ≤ r) :
    0 ≤ lmwExcessFactor sig r := by
  unfold lmwExcessFactor
  have h1 : (1 : ℝ) ≤ (sig : ℝ) := Nat.one_le_cast.mpr hsig
  exact div_nonneg (by linarith) (lmwDenom_pos hr).le

/-- Expansion of `lmwApproxRatio` as `1 + lmwExcessFactor`. -/
theorem lmwApproxRatio_eq_one_add (sig r : ℕ) :
    lmwApproxRatio sig r = 1 + lmwExcessFactor sig r := rfl

/-! ### Maclaurin's inequality via finite Robin-Hood induction -/

private theorem esymm_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ι} (ha : a ∉ s)
    (f : ι → ℝ) (r : ℕ) :
    ∑ U ∈ (insert a s).powersetCard (r + 1), ∏ i ∈ U, f i =
      (∑ U ∈ s.powersetCard (r + 1), ∏ i ∈ U, f i) +
      f a * (∑ U ∈ s.powersetCard r, ∏ i ∈ U, f i) := by
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun U hU ↦ ?_
      have haU : a ∉ U := fun h ↦ ha ((Finset.mem_powersetCard.mp hU).1 h)
      rw [Finset.prod_insert haU]
    · intro U hU V hV hEq
      have haU : a ∉ U := fun h ↦ ha ((Finset.mem_powersetCard.mp hU).1 h)
      have haV : a ∉ V := fun h ↦ ha ((Finset.mem_powersetCard.mp hV).1 h)
      simpa [Finset.erase_insert haU, Finset.erase_insert haV] using
        congrArg (fun W ↦ W.erase a) hEq
  · rw [Finset.disjoint_left]
    intro W hW1 hW2
    rcases Finset.mem_image.mp hW2 with ⟨U, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hW1).1 (Finset.mem_insert_self a U))

private theorem esymm_insert_two {ι : Type*} [DecidableEq ι] (s : Finset ι) {a b : ι}
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (f : ι → ℝ) (r : ℕ) :
    ∑ U ∈ (insert a (insert b s)).powersetCard r, ∏ i ∈ U, f i =
      match r with
      | 0 => 1
      | 1 => (∑ U ∈ s.powersetCard 1, ∏ i ∈ U, f i) + (f a + f b)
      | k + 2 =>
          (∑ U ∈ s.powersetCard (k + 2), ∏ i ∈ U, f i) +
          (f a + f b) * (∑ U ∈ s.powersetCard (k + 1), ∏ i ∈ U, f i) +
          (f a * f b) * (∑ U ∈ s.powersetCard k, ∏ i ∈ U, f i) := by
  have ha' : a ∉ insert b s := by simp [ha, hab]
  cases r with
  | zero => simp
  | succ r' =>
    cases r' with
    | zero =>
      rw [esymm_insert (insert b s) ha' f 0, esymm_insert s hb f 0]
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
      ring
    | succ k =>
      rw [esymm_insert (insert b s) ha' f (k + 1), esymm_insert s hb f (k + 1),
        esymm_insert s hb f k]
      ring

private theorem esymm_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℕ) :
    0 ≤ ∑ U ∈ s.powersetCard r, ∏ i ∈ U, f i :=
  Finset.sum_nonneg fun _U hU ↦
    Finset.prod_nonneg fun i hi ↦ hf i ((Finset.mem_powersetCard.mp hU).1 hi)

private theorem esymm_robinHood_step {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    {μ : ℝ} (hfa : f a < μ) (hfb : μ < f b) (r : ℕ) :
    let f' : ι → ℝ := Function.update (Function.update f b (f a + f b - μ)) a μ
    ∑ U ∈ s.powersetCard r, ∏ i ∈ U, f i ≤ ∑ U ∈ s.powersetCard r, ∏ i ∈ U, f' i := by
  intro f'
  set s₀ := (s.erase a).erase b
  have ha₀ : a ∉ s₀ := by simp [s₀]
  have hb₀ : b ∉ s₀ := by simp [s₀]
  have hs_eq : s = insert a (insert b s₀) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, s₀]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · by_cases hxb : x = b
      · subst hxb; simp [hb]
      · simp [hxa, hxb]
  have hagree : ∀ x ∈ s₀, f' x = f x := by
    intro x hx
    have hxa : x ≠ a := fun h ↦ ha₀ (h ▸ hx)
    have hxb : x ≠ b := fun h ↦ hb₀ (h ▸ hx)
    simp [f', hxa, hxb]
  have hcongr : ∀ m,
      ∑ U ∈ s₀.powersetCard m, ∏ i ∈ U, f' i = ∑ U ∈ s₀.powersetCard m, ∏ i ∈ U, f i := fun m ↦
    Finset.sum_congr rfl fun U hU ↦ Finset.prod_congr rfl fun i hi ↦
      hagree i ((Finset.mem_powersetCard.mp hU).1 hi)
  have hf'a : f' a = μ := by simp [f']
  have hf'b : f' b = f a + f b - μ := by simp [f', hab.symm]
  have hsum_ab : f' a + f' b = f a + f b := by rw [hf'a, hf'b]; ring
  have hprod_le : f a * f b ≤ f' a * f' b := by
    rw [hf'a, hf'b]
    nlinarith
  rw [hs_eq, esymm_insert_two s₀ ha₀ hb₀ hab f r, esymm_insert_two s₀ ha₀ hb₀ hab f' r]
  cases r with
  | zero => exact le_rfl
  | succ r' =>
    cases r' with
    | zero => dsimp only; rw [hcongr 1, hsum_ab]
    | succ k =>
      dsimp only
      rw [hcongr (k + 2), hcongr (k + 1), hcongr k, hsum_ab]
      have hnn : 0 ≤ ∑ U ∈ s₀.powersetCard k, ∏ i ∈ U, f i :=
        esymm_nonneg s₀ f (fun i hi ↦ hf i (by
          rw [hs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))) k
      nlinarith

/-- **Maclaurin's elementary symmetric inequality**: for any nonempty finite set `s` and
nonnegative weights `f : ι → ℝ`,
`∑_{U ⊆ s, |U| = r} ∏_{i ∈ U} f i ≤ C(|s|, r) * ((∑_{i ∈ s} f i) / |s|) ^ r`. -/
theorem esymm_le_choose_mul_avg_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℕ) :
    ∑ U ∈ s.powersetCard r, ∏ i ∈ U, f i ≤
      (s.card.choose r : ℝ) * ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ r := by
  classical
  set μ : ℝ := (∑ i ∈ s, f i) / (s.card : ℝ)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hμ_sum : ∑ i ∈ s, f i = (s.card : ℝ) * μ := by
    dsimp only [μ]; field_simp
  suffices h : ∀ (k : ℕ) (g : ι → ℝ),
      (∀ i ∈ s, 0 ≤ g i) →
      ∑ i ∈ s, g i = (s.card : ℝ) * μ →
      (s.filter fun i ↦ g i ≠ μ).card ≤ k →
      ∑ U ∈ s.powersetCard r, ∏ i ∈ U, g i ≤ (s.card.choose r : ℝ) * μ ^ r by
    exact h (s.filter fun i ↦ f i ≠ μ).card f hf hμ_sum le_rfl
  intro k
  induction k with
  | zero =>
    intro g _ _ hcard0
    have hall : ∀ i ∈ s, g i = μ := by
      intro i hi
      by_contra hne
      have hmem : i ∈ s.filter fun j ↦ g j ≠ μ := Finset.mem_filter.mpr ⟨hi, hne⟩
      have hpos : 0 < (s.filter fun j ↦ g j ≠ μ).card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hprod : ∀ U ∈ s.powersetCard r, ∏ i ∈ U, g i = μ ^ r := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hUs, hUr⟩
      calc ∏ i ∈ U, g i = ∏ _i ∈ U, μ := Finset.prod_congr rfl fun i hi ↦ hall i (hUs hi)
        _ = μ ^ U.card := Finset.prod_const μ
        _ = μ ^ r := by rw [hUr]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  | succ k ih =>
    intro g hg hsum hcard
    by_cases h0 : (s.filter fun i ↦ g i ≠ μ).card = 0
    · exact ih g hg hsum (by omega)
    · have hex_lt : ∃ a ∈ s, g a < μ := by
        by_contra hno
        push Not at hno
        have hsum_diff : ∑ i ∈ s, (g i - μ) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum, sub_self]
        have hall_eq : ∀ i ∈ s, g i - μ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ sub_nonneg.mpr (hno i hi)).mp hsum_diff
        have : s.filter (fun i ↦ g i ≠ μ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          push Not
          linarith [hall_eq i hi]
        rw [this, Finset.card_empty] at h0
        exact h0 rfl
      have hex_gt : ∃ b ∈ s, μ < g b := by
        by_contra hno
        push Not at hno
        have hsum_diff : ∑ i ∈ s, (μ - g i) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum, sub_self]
        have hall_eq : ∀ i ∈ s, μ - g i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ sub_nonneg.mpr (hno i hi)).mp hsum_diff
        have : s.filter (fun i ↦ g i ≠ μ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          push Not
          linarith [hall_eq i hi]
        rw [this, Finset.card_empty] at h0
        exact h0 rfl
      obtain ⟨a, ha, hga⟩ := hex_lt
      obtain ⟨b, hb, hgb⟩ := hex_gt
      have hab : a ≠ b := fun h ↦ by subst h; linarith
      set g' : ι → ℝ := Function.update (Function.update g b (g a + g b - μ)) a μ
      have hg' : ∀ i ∈ s, 0 ≤ g' i := by
        intro i hi
        by_cases hia : i = a
        · rw [hia]; simp only [g', Function.update_self]; linarith [hg a ha]
        · by_cases hib : i = b
          · rw [hib]
            simp only [g', Function.update_of_ne (Ne.symm hab), Function.update_self]
            linarith [hg a ha]
          · simp only [g', Function.update_of_ne hia, Function.update_of_ne hib]
            exact hg i hi
      have hsum' : ∑ i ∈ s, g' i = (s.card : ℝ) * μ := by
        have hdiff : ∑ i ∈ s, (g' i - g i) = 0 := by
          have hsub : s = insert a (insert b ((s.erase a).erase b)) := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hxa : x = a
            · subst hxa; simp [ha]
            · by_cases hxb : x = b
              · subst hxb; simp [hb]
              · simp [hxa, hxb]
          have ha' : a ∉ insert b ((s.erase a).erase b) := by simp [hab]
          have hb' : b ∉ (s.erase a).erase b := by simp
          rw [hsub, Finset.sum_insert ha', Finset.sum_insert hb']
          have hrest : ∑ x ∈ (s.erase a).erase b, (g' x - g x) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
              simp [g', hxa, hxb]
          rw [hrest, add_zero]
          simp only [g', Function.update_self, Function.update_of_ne hab.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hcard' : (s.filter fun i ↦ g' i ≠ μ).card ≤ k := by
        have hsub : s.filter (fun i ↦ g' i ≠ μ) ⊆ (s.filter fun i ↦ g i ≠ μ).erase a := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨his, hgi⟩
          have hia : i ≠ a := by
            intro h; subst h; simp [g'] at hgi
          refine Finset.mem_erase.mpr ⟨hia, Finset.mem_filter.mpr ⟨his, ?_⟩⟩
          by_cases hib : i = b
          · subst hib; exact ne_of_gt hgb
          · simpa [g', hia, hib] using hgi
        have ha_mem : a ∈ s.filter fun i ↦ g i ≠ μ :=
          Finset.mem_filter.mpr ⟨ha, ne_of_lt hga⟩
        have hlt : (s.filter fun i ↦ g' i ≠ μ).card ≤
            (s.filter fun i ↦ g i ≠ μ).card - 1 := by
          simpa [Finset.card_erase_of_mem ha_mem] using Finset.card_le_card hsub
        omega
      calc ∑ U ∈ s.powersetCard r, ∏ i ∈ U, g i
          ≤ ∑ U ∈ s.powersetCard r, ∏ i ∈ U, g' i :=
            esymm_robinHood_step s g hg ha hb hab hga hgb r
        _ ≤ (s.card.choose r : ℝ) * μ ^ r := ih g' hg' hsum' hcard'

/-! ### Hypergeometric Hellinger-Chernoff bound -/

/-- For any column `y : Fin t → α` and distinct symbols `a ≠ b` with `n_b ≤ n_a`, the number of
`r`-subsets `U ⊆ Fin t` where `b` occurs at least as often as `a` is bounded by
`C(t, r) * (1 - (√p_a - √p_b)^2)^r`, where `p_a = n_a / t` and `p_b = n_b / t`. -/
theorem card_sample_ge_le_hellinger {α : Type*} [DecidableEq α] {t r : ℕ} (ht : 0 < t)
    (y : Fin t → α) {a b : α} (hab : a ≠ b)
    (hba : (Finset.univ.filter fun i : Fin t ↦ y i = b).card ≤
      (Finset.univ.filter fun i : Fin t ↦ y i = a).card) :
    let nA := (Finset.univ.filter fun i : Fin t ↦ y i = a).card
    let nB := (Finset.univ.filter fun i : Fin t ↦ y i = b).card
    let pA : ℝ := (nA : ℝ) / (t : ℝ)
    let pB : ℝ := (nB : ℝ) / (t : ℝ)
    (((Finset.univ : Finset (Fin t)).powersetCard r).filter fun U ↦
        (U.filter fun i ↦ y i = a).card ≤ (U.filter fun i ↦ y i = b).card).card ≤
      (t.choose r : ℝ) * (1 - (Real.sqrt pA - Real.sqrt pB) ^ 2) ^ r := by
  intro nA nB pA pB
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have huniv_ne : (Finset.univ : Finset (Fin t)).Nonempty :=
    Finset.card_pos.mp (by simpa using ht)
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin t ↦ y i = a)
      (Finset.univ.filter fun i : Fin t ↦ y i = b) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hab (h1.symm.trans h2)
  have hn_sum_le : nA + nB ≤ t := by
    have hsub := Finset.card_le_univ
      ((Finset.univ.filter fun i : Fin t ↦ y i = a) ∪
        (Finset.univ.filter fun i : Fin t ↦ y i = b))
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hsub
    exact hsub
  have hpA_nn : 0 ≤ pA := by positivity
  have hpB_nn : 0 ≤ pB := by positivity
  by_cases hnB0 : nB = 0
  · -- When `n_b = 0`, every qualifying `U` avoids `a` completely.
    have hpB0 : pB = 0 := by simp [pB, hnB0]
    let f : Fin t → ℝ := fun i ↦ if y i = a then 0 else 1
    have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin t)), 0 ≤ f i := by
      intro i _; by_cases h : y i = a <;> simp [f, h]
    have hle_sum :
        ((((Finset.univ : Finset (Fin t)).powersetCard r).filter fun U ↦
          (U.filter fun i ↦ y i = a).card ≤ (U.filter fun i ↦ y i = b).card).card : ℝ) ≤
          ∑ U ∈ (Finset.univ : Finset (Fin t)).powersetCard r, ∏ i ∈ U, f i := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      calc ∑ _U ∈ ((Finset.univ : Finset (Fin t)).powersetCard r).filter _, (1 : ℝ)
          ≤ ∑ U ∈ ((Finset.univ : Finset (Fin t)).powersetCard r).filter _, ∏ i ∈ U, f i := by
            refine Finset.sum_le_sum fun U hU ↦ ?_
            have hcond := (Finset.mem_filter.mp hU).2
            have hUb0 : (U.filter fun i ↦ y i = b).card = 0 := by
              have hsub : U.filter (fun i ↦ y i = b) ⊆
                  Finset.univ.filter (fun i ↦ y i = b) := fun i hi ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
              have := Finset.card_le_card hsub
              omega
            have hUa0 : (U.filter fun i ↦ y i = a).card = 0 := by omega
            have hprod1 : ∏ i ∈ U, f i = 1 := by
              refine Finset.prod_eq_one fun i hi ↦ ?_
              have hne : y i ≠ a := by
                intro heq
                have := Finset.card_pos.mpr
                  ⟨i, (Finset.mem_filter (p := fun j ↦ y j = a)).mpr ⟨hi, heq⟩⟩
                omega
              simp [f, hne]
            rw [hprod1]
        _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin t)).powersetCard r, ∏ i ∈ U, f i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun U _ _ ↦
              Finset.prod_nonneg fun i _ ↦ hf_nn i (Finset.mem_univ i)
    have havg : (∑ i : Fin t, f i) / (t : ℝ) = 1 - (Real.sqrt pA - Real.sqrt pB) ^ 2 := by
      have hsumf : ∑ i : Fin t, f i = (t : ℝ) - (nA : ℝ) := by
        have h1 : ∑ i : Fin t, f i =
            ((Finset.univ.filter fun i : Fin t ↦ y i ≠ a).card : ℝ) := by
          simp only [f, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
            nsmul_eq_mul, mul_one]
        have h2 : nA + (Finset.univ.filter fun i : Fin t ↦ y i ≠ a).card = t := by
          have hd : Disjoint (Finset.univ.filter fun i : Fin t ↦ y i = a)
              (Finset.univ.filter fun i : Fin t ↦ y i ≠ a) := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
          have hu : (Finset.univ.filter fun i : Fin t ↦ y i = a) ∪
              (Finset.univ.filter fun i : Fin t ↦ y i ≠ a) = Finset.univ := by
            ext i; simp [em]
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have h2' : (nA : ℝ) + ((Finset.univ.filter fun i : Fin t ↦ y i ≠ a).card : ℝ) =
            (t : ℝ) := by exact_mod_cast h2
        linarith
      rw [hsumf, hpB0, Real.sqrt_zero, sub_zero, Real.sq_sqrt hpA_nn]
      dsimp only [pA]
      field_simp
    have hmac := esymm_le_choose_mul_avg_pow Finset.univ huniv_ne f
      (fun i _ ↦ hf_nn i (Finset.mem_univ i)) r
    simp only [Finset.card_univ, Fintype.card_fin] at hmac
    rw [havg] at hmac
    exact le_trans hle_sum hmac
  · -- When `0 < n_b ≤ n_a`, apply exponential tilting with `λ = √(p_a / p_b) ≥ 1`.
    have hnB_pos : 0 < nB := Nat.pos_of_ne_zero hnB0
    have hpB_pos : 0 < pB := div_pos (Nat.cast_pos.mpr hnB_pos) ht_pos
    have hpA_ge_pB : pB ≤ pA := div_le_div_of_nonneg_right (by exact_mod_cast hba) ht_pos.le
    have hpA_pos : 0 < pA := lt_of_lt_of_le hpB_pos hpA_ge_pB
    set lam : ℝ := Real.sqrt (pA / pB)
    have hlam_ge1 : 1 ≤ lam := by
      rw [Real.le_sqrt (by norm_num) (div_nonneg hpA_nn hpB_nn)]
      rw [one_pow, one_le_div hpB_pos]
      exact hpA_ge_pB
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
    let f : Fin t → ℝ := fun i ↦ if y i = b then lam else if y i = a then lam⁻¹ else 1
    have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin t)), 0 ≤ f i := by
      intro i _
      dsimp only [f]
      split_ifs <;> positivity
    have hprod_ge1 : ∀ U : Finset (Fin t),
        (U.filter fun i ↦ y i = a).card ≤ (U.filter fun i ↦ y i = b).card →
        1 ≤ ∏ i ∈ U, f i := by
      intro U hcond
      set Ua := U.filter fun i ↦ y i = a
      set Ub := U.filter fun i ↦ y i = b
      set Ur := U.filter fun i ↦ y i ≠ a ∧ y i ≠ b
      have hdisj_ab : Disjoint Ua Ub := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact hab (h1.symm.trans h2)
      have hdisj_abr : Disjoint (Ua ∪ Ub) Ur := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rcases Finset.mem_filter.mp hi2 with ⟨_, hna, hnb⟩
        rcases Finset.mem_union.mp hi1 with h1 | h2
        · exact hna (Finset.mem_filter.mp h1).2
        · exact hnb (Finset.mem_filter.mp h2).2
      have hunion : Ua ∪ Ub ∪ Ur = U := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Ua, Ub, Ur]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hi
          by_cases h1 : y i = a
          · exact Or.inl (Or.inl ⟨hi, h1⟩)
          · by_cases h2 : y i = b
            · exact Or.inl (Or.inr ⟨hi, h2⟩)
            · exact Or.inr ⟨hi, h1, h2⟩
      have hprod_eq : ∏ i ∈ U, f i = lam⁻¹ ^ Ua.card * lam ^ Ub.card := by
        rw [← hunion, Finset.prod_union hdisj_abr, Finset.prod_union hdisj_ab]
        have hp_a : ∏ i ∈ Ua, f i = lam⁻¹ ^ Ua.card := by
          calc ∏ i ∈ Ua, f i = ∏ _i ∈ Ua, lam⁻¹ := Finset.prod_congr rfl fun i hi ↦ by
                have hya : y i = a := (Finset.mem_filter.mp hi).2
                simp [f, hya, hab]
            _ = lam⁻¹ ^ Ua.card := Finset.prod_const _
        have hp_b : ∏ i ∈ Ub, f i = lam ^ Ub.card := by
          calc ∏ i ∈ Ub, f i = ∏ _i ∈ Ub, lam := Finset.prod_congr rfl fun i hi ↦ by
                have hyb : y i = b := (Finset.mem_filter.mp hi).2
                simp [f, hyb]
            _ = lam ^ Ub.card := Finset.prod_const _
        have hp_r : ∏ i ∈ Ur, f i = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            rcases (Finset.mem_filter.mp hi).2 with ⟨hna, hnb⟩
            simp [f, hna, hnb]
        rw [hp_a, hp_b, hp_r, mul_one]
      rw [hprod_eq]
      have hpow_le : lam ^ Ua.card ≤ lam ^ Ub.card :=
        pow_le_pow_right₀ hlam_ge1 hcond
      have hmul : lam⁻¹ ^ Ua.card * lam ^ Ua.card = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow]
      calc (1 : ℝ) = lam⁻¹ ^ Ua.card * lam ^ Ua.card := hmul.symm
        _ ≤ lam⁻¹ ^ Ua.card * lam ^ Ub.card :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hle_sum :
        ((((Finset.univ : Finset (Fin t)).powersetCard r).filter fun U ↦
          (U.filter fun i ↦ y i = a).card ≤ (U.filter fun i ↦ y i = b).card).card : ℝ) ≤
          ∑ U ∈ (Finset.univ : Finset (Fin t)).powersetCard r, ∏ i ∈ U, f i := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      calc ∑ _U ∈ ((Finset.univ : Finset (Fin t)).powersetCard r).filter _, (1 : ℝ)
          ≤ ∑ U ∈ ((Finset.univ : Finset (Fin t)).powersetCard r).filter _, ∏ i ∈ U, f i :=
            Finset.sum_le_sum fun U hU ↦ hprod_ge1 U (Finset.mem_filter.mp hU).2
        _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin t)).powersetCard r, ∏ i ∈ U, f i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun U _ _ ↦
              Finset.prod_nonneg fun i _ ↦ hf_nn i (Finset.mem_univ i)
    have havg : (∑ i : Fin t, f i) / (t : ℝ) = 1 - (Real.sqrt pA - Real.sqrt pB) ^ 2 := by
      set Sa := Finset.univ.filter fun i : Fin t ↦ y i = a
      set Sb := Finset.univ.filter fun i : Fin t ↦ y i = b
      set Sr := Finset.univ.filter fun i : Fin t ↦ y i ≠ a ∧ y i ≠ b
      have hdisj_abr : Disjoint (Sa ∪ Sb) Sr := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rcases Finset.mem_filter.mp hi2 with ⟨_, hna, hnb⟩
        rcases Finset.mem_union.mp hi1 with h1 | h2
        · exact hna (Finset.mem_filter.mp h1).2
        · exact hnb (Finset.mem_filter.mp h2).2
      have hunion : Sa ∪ Sb ∪ Sr = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sa, Sb, Sr,
          iff_true]
        by_cases h1 : y i = a
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : y i = b
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨h1, h2⟩
      have hcard_r : nA + nB + Sr.card = t := by
        have := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj_abr, Finset.card_union_of_disjoint hdisj,
          Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hsumf : ∑ i : Fin t, f i =
          (nA : ℝ) * lam⁻¹ + (nB : ℝ) * lam + ((t : ℝ) - (nA : ℝ) - (nB : ℝ)) := by
        rw [← hunion, Finset.sum_union hdisj_abr, Finset.sum_union hdisj]
        have hs_a : ∑ i ∈ Sa, f i = (nA : ℝ) * lam⁻¹ := by
          calc ∑ i ∈ Sa, f i = ∑ _i ∈ Sa, lam⁻¹ := Finset.sum_congr rfl fun i hi ↦ by
                have hya : y i = a := (Finset.mem_filter.mp hi).2
                simp [f, hya, hab]
            _ = (nA : ℝ) * lam⁻¹ := by simp [Sa, nA]
        have hs_b : ∑ i ∈ Sb, f i = (nB : ℝ) * lam := by
          calc ∑ i ∈ Sb, f i = ∑ _i ∈ Sb, lam := Finset.sum_congr rfl fun i hi ↦ by
                have hyb : y i = b := (Finset.mem_filter.mp hi).2
                simp [f, hyb]
            _ = (nB : ℝ) * lam := by simp [Sb, nB]
        have hs_r : ∑ i ∈ Sr, f i = (Sr.card : ℝ) := by
          calc ∑ i ∈ Sr, f i = ∑ _i ∈ Sr, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
                rcases (Finset.mem_filter.mp hi).2 with ⟨hna, hnb⟩
                simp [f, hna, hnb]
            _ = (Sr.card : ℝ) := by simp
        have hcr : (nA : ℝ) + (nB : ℝ) + (Sr.card : ℝ) = (t : ℝ) := by exact_mod_cast hcard_r
        rw [hs_a, hs_b, hs_r]
        linarith
      rw [hsumf]
      have hlam_eq : lam = Real.sqrt pA / Real.sqrt pB := Real.sqrt_div hpA_nn pB
      have hspA : Real.sqrt pA ^ 2 = pA := Real.sq_sqrt hpA_nn
      have hspB : Real.sqrt pB ^ 2 = pB := Real.sq_sqrt hpB_nn
      have hspA_pos : 0 < Real.sqrt pA := Real.sqrt_pos.mpr hpA_pos
      have hspB_pos : 0 < Real.sqrt pB := Real.sqrt_pos.mpr hpB_pos
      have hterm : pA * lam⁻¹ + pB * lam = 2 * (Real.sqrt pA * Real.sqrt pB) := by
        rw [hlam_eq, inv_div]
        field_simp [hspA_pos.ne', hspB_pos.ne']
        nlinarith [hspA, hspB]
      have hdiv : ((nA : ℝ) * lam⁻¹ + (nB : ℝ) * lam + ((t : ℝ) - (nA : ℝ) - (nB : ℝ))) / (t : ℝ) =
          pA * lam⁻¹ + pB * lam + (1 - pA - pB) := by
        dsimp only [pA, pB]
        field_simp [ht_pos.ne']
      rw [hdiv, hterm]
      nlinarith [hspA, hspB]
    have hmac := esymm_le_choose_mul_avg_pow Finset.univ huniv_ne f
      (fun i _ ↦ hf_nn i (Finset.mem_univ i)) r
    simp only [Finset.card_univ, Fintype.card_fin] at hmac
    rw [havg] at hmac
    exact le_trans hle_sum hmac

/-! ### Elementary zero-calculus analytical inequalities -/

private theorem pow_one_sub_le_exp {x : ℝ} (hx1 : x ≤ 1) (r : ℕ) :
    (1 - x) ^ r ≤ Real.exp (-(r : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ r ≤ (Real.exp (-x)) ^ r := pow_le_pow_left₀ (by linarith) h1 r
    _ = Real.exp ((r : ℝ) * (-x)) := (Real.exp_nat_mul (-x) r).symm
    _ = Real.exp (-(r : ℝ) * x) := by ring_nf

private theorem mul_exp_neg_le_exp_neg_one (y : ℝ) :
    y * Real.exp (-y) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (y - 1)
  have h1 : y ≤ Real.exp (y - 1) := by linarith
  have h2 : y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  convert h2 using 2
  ring

private theorem sqrt_mul_exp_neg_half_le {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt y * Real.exp (-y / 2) ≤ 1 / Real.sqrt (Real.exp 1) := by
  have hsq : (Real.sqrt y * Real.exp (-y / 2)) ^ 2 ≤ (1 / Real.sqrt (Real.exp 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hy, ← Real.exp_nat_mul, div_pow, one_pow,
      Real.sq_sqrt (Real.exp_pos 1).le]
    have hexp : (2 : ℕ) * (-y / 2) = -y := by push_cast; ring
    rw [hexp, one_div, ← Real.exp_neg]
    exact mul_exp_neg_le_exp_neg_one y
  have hnn1 : 0 ≤ Real.sqrt y * Real.exp (-y / 2) := by positivity
  have hnn2 : 0 ≤ 1 / Real.sqrt (Real.exp 1) := by positivity
  nlinarith

private theorem tail_monotone_zero_calc {r : ℕ} (hr : 1 ≤ r) {u₀ u : ℝ}
    (hu₀ : 0 < u₀) (hle : u₀ ≤ u) (hu1 : u ≤ 1) (hcond : 1 ≤ 2 * (r : ℝ) * u₀ ^ 2) :
    u * (1 - u ^ 2) ^ r ≤ u₀ * (1 - u₀ ^ 2) ^ r := by
  by_cases h1 : u = 1
  · subst h1
    have hr0 : r ≠ 0 := by omega
    rw [one_pow, sub_self, zero_pow hr0, mul_zero]
    have : 0 ≤ 1 - u₀ ^ 2 := by nlinarith
    positivity
  · have hu_lt : u < 1 := lt_of_le_of_ne hu1 h1
    have hden_pos : 0 < 1 - u₀ ^ 2 := by nlinarith
    have hden_le1 : 1 - u₀ ^ 2 ≤ 1 := by nlinarith
    have hdiff_nn : 0 ≤ u ^ 2 - u₀ ^ 2 := by nlinarith
    have hfrac_le : (1 - u ^ 2) / (1 - u₀ ^ 2) ≤ Real.exp (-(u ^ 2 - u₀ ^ 2)) := by
      have hstep : (1 - u ^ 2) / (1 - u₀ ^ 2) = 1 - (u ^ 2 - u₀ ^ 2) / (1 - u₀ ^ 2) := by
        field_simp [hden_pos.ne']
        ring
      have hge : u ^ 2 - u₀ ^ 2 ≤ (u ^ 2 - u₀ ^ 2) / (1 - u₀ ^ 2) :=
        le_div_iff₀ hden_pos |>.mpr (by nlinarith)
      rw [hstep]
      linarith [Real.add_one_le_exp (-(u ^ 2 - u₀ ^ 2))]
    have hpow : ((1 - u ^ 2) / (1 - u₀ ^ 2)) ^ r ≤ Real.exp (-(r : ℝ) * (u ^ 2 - u₀ ^ 2)) := by
      have hnn : 0 ≤ (1 - u ^ 2) / (1 - u₀ ^ 2) := div_nonneg (by nlinarith) hden_pos.le
      calc ((1 - u ^ 2) / (1 - u₀ ^ 2)) ^ r
          ≤ (Real.exp (-(u ^ 2 - u₀ ^ 2))) ^ r := pow_le_pow_left₀ hnn hfrac_le r
        _ = Real.exp ((r : ℝ) * (-(u ^ 2 - u₀ ^ 2))) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (-(r : ℝ) * (u ^ 2 - u₀ ^ 2)) := by ring_nf
    set s := u / u₀
    have hs_ge1 : 1 ≤ s := (one_le_div hu₀).mpr hle
    have hru_eq : (r : ℝ) * (u ^ 2 - u₀ ^ 2) = (r : ℝ) * u₀ ^ 2 * (s ^ 2 - 1) := by
      dsimp only [s]; field_simp [hu₀.ne']
    have hru_ge : (s ^ 2 - 1) / 2 ≤ (r : ℝ) * (u ^ 2 - u₀ ^ 2) := by
      rw [hru_eq]
      have : 0 ≤ s ^ 2 - 1 := by nlinarith
      nlinarith
    have hs_exp : s * Real.exp (-(r : ℝ) * (u ^ 2 - u₀ ^ 2)) ≤ 1 := by
      have hexp_le : Real.exp (-(r : ℝ) * (u ^ 2 - u₀ ^ 2)) ≤ Real.exp (-(s ^ 2 - 1) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hs_le : s ≤ Real.exp ((s ^ 2 - 1) / 2) := by
        have hsq : s ^ 2 ≤ (Real.exp ((s ^ 2 - 1) / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h2 : (2 : ℕ) * ((s ^ 2 - 1) / 2) = s ^ 2 - 1 := by push_cast; ring
          rw [h2]
          linarith [Real.add_one_le_exp (s ^ 2 - 1)]
        have hs0 : 0 ≤ s := by linarith
        have he0 : 0 ≤ Real.exp ((s ^ 2 - 1) / 2) := (Real.exp_pos _).le
        nlinarith
      calc s * Real.exp (-(r : ℝ) * (u ^ 2 - u₀ ^ 2))
          ≤ s * Real.exp (-(s ^ 2 - 1) / 2) := mul_le_mul_of_nonneg_left hexp_le (by linarith)
        _ ≤ Real.exp ((s ^ 2 - 1) / 2) * Real.exp (-(s ^ 2 - 1) / 2) :=
            mul_le_mul_of_nonneg_right hs_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hfinal : s * ((1 - u ^ 2) / (1 - u₀ ^ 2)) ^ r ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hpow (by linarith)) hs_exp
    rw [div_pow] at hfinal
    have hden_r : 0 < (1 - u₀ ^ 2) ^ r := pow_pos hden_pos r
    have hmul := mul_le_mul_of_nonneg_right hfinal (mul_pos hu₀ hden_r).le
    have hsimp : s * ((1 - u ^ 2) ^ r / (1 - u₀ ^ 2) ^ r) * (u₀ * (1 - u₀ ^ 2) ^ r) =
        u * (1 - u ^ 2) ^ r := by
      dsimp only [s]; field_simp [hu₀.ne', hden_r.ne']
    linarith

private theorem sqrt_four_mul_add_one_le {r : ℝ} (hr : 0 < r) :
    Real.sqrt (4 * r + 1) ≤ 2 * Real.sqrt r + 1 / (4 * Real.sqrt r) := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hpos : 0 ≤ (1 / (4 * Real.sqrt r)) ^ 2 := sq_nonneg _
  have hexp : (2 * Real.sqrt r + 1 / (4 * Real.sqrt r)) ^ 2 =
      4 * Real.sqrt r ^ 2 + 1 + (1 / (4 * Real.sqrt r)) ^ 2 := by
    field_simp [hsr.ne']; ring
  rw [hexp, hsq]
  linarith

private theorem sqrt_sub_two_le {r : ℝ} (hr : 2 ≤ r) :
    Real.sqrt (r - 2) ≤ Real.sqrt r - 1 / Real.sqrt r := by
  have hrpos : 0 < r := by linarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have hsr_ge1 : 1 ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hrpos.le]; linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by
    have : 1 / Real.sqrt r ≤ 1 := (div_le_one hsr).mpr hsr_ge1
    linarith, ?_⟩
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  have hpos : 0 ≤ (1 / Real.sqrt r) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt r - 1 / Real.sqrt r) ^ 2 =
      Real.sqrt r ^ 2 - 2 + (1 / Real.sqrt r) ^ 2 := by
    field_simp [hsr.ne']; ring
  rw [hexp, hsq]
  linarith

private theorem qMin_bound {r : ℕ} (hr : 3 ≤ r) :
    ((r : ℝ) + 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3) ≤
      2 * (r : ℝ) * (Real.sqrt (r : ℝ) - 1) := by
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  set x := Real.sqrt (r : ℝ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hrpos
  have hx_sq : x ^ 2 = (r : ℝ) := Real.sq_sqrt hrpos.le
  have hx_ge : (17 / 10 : ℝ) ≤ x := by
    rw [Real.le_sqrt (by norm_num) hrpos.le]
    linarith
  have hs_le := sqrt_four_mul_add_one_le hrpos
  have hstep : ((r : ℝ) + 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3) ≤
      ((r : ℝ) + 1) * (2 * x + 1 / (4 * x) - 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  suffices hpoly : ((r : ℝ) + 1) * (2 * x + 1 / (4 * x) - 3) ≤ 2 * (r : ℝ) * (x - 1) by
    exact le_trans hstep hpoly
  have hmul : 0 ≤ 4 * x * (2 * (r : ℝ) * (x - 1) - ((r : ℝ) + 1) * (2 * x + 1 / (4 * x) - 3)) := by
    set y := x - 17 / 10 with hy_def
    have hy : 0 ≤ y := by linarith
    have hid : 4 * x * (2 * x ^ 2 * (x - 1) - (x ^ 2 + 1) * (2 * x + 1 / (4 * x) - 3)) =
        4 * y ^ 3 + (114 / 10 : ℝ) * y ^ 2 + (1608 / 100 : ℝ) * y + (13042 / 1000 : ℝ) := by
      have hx_eq : x = y + 17 / 10 := by linarith
      field_simp [hx_pos.ne']
      rw [hx_eq]
      ring
    rw [← hx_sq, hid]
    positivity
  nlinarith

private theorem bSimple_poly_bound {r : ℕ} (hr : 3 ≤ r) :
    ((r : ℝ) + 1) * (2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2) *
        (Real.sqrt (4 * (r : ℝ) + 1) - 3) ≤
      4 * (r : ℝ) * ((r : ℝ) - 2) := by
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  set x := Real.sqrt (r : ℝ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hrpos
  have hx_sq : x ^ 2 = (r : ℝ) := Real.sq_sqrt hrpos.le
  have hx_ge : (17 / 10 : ℝ) ≤ x := by
    rw [Real.le_sqrt (by norm_num) hrpos.le]
    linarith
  have ha_le := sqrt_sub_two_le (r := (r : ℝ)) (by linarith)
  have hs_le := sqrt_four_mul_add_one_le hrpos
  have hs_pos : 0 < Real.sqrt (4 * (r : ℝ) + 1) - 3 := sqrt_four_mul_add_one_sub_three_pos hr
  have ha_nn : 0 ≤ 2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2 := by positivity
  have h1 : ((r : ℝ) + 1) * (2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2) *
        (Real.sqrt (4 * (r : ℝ) + 1) - 3) ≤
      ((r : ℝ) + 1) * (2 * (x - 1 / x) + 5 / 2) * (2 * x + 1 / (4 * x) - 3) := by
    have hfirst : ((r : ℝ) + 1) * (2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2) ≤
        ((r : ℝ) + 1) * (2 * (x - 1 / x) + 5 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact mul_le_mul hfirst (by linarith) hs_pos.le (by
      have : 0 ≤ 2 * (x - 1 / x) + 5 / 2 := by linarith
      positivity)
  suffices hpoly :
      ((r : ℝ) + 1) * (2 * (x - 1 / x) + 5 / 2) * (2 * x + 1 / (4 * x) - 3) ≤
        4 * (r : ℝ) * ((r : ℝ) - 2) by
    exact le_trans h1 hpoly
  have hmul : 0 ≤ 8 * x ^ 2 * (4 * (r : ℝ) * ((r : ℝ) - 2) -
      ((r : ℝ) + 1) * (2 * (x - 1 / x) + 5 / 2) * (2 * x + 1 / (4 * x) - 3)) := by
    set y := x - 17 / 10 with hy_def
    have hy : 0 ≤ y := by linarith
    have hid : 8 * x ^ 2 * (4 * x ^ 2 * (x ^ 2 - 2) -
        (x ^ 2 + 1) * (2 * (x - 1 / x) + 5 / 2) * (2 * x + 1 / (4 * x) - 3)) =
        8 * y ^ 5 + 60 * y ^ 4 + (1318 / 10 : ℝ) * y ^ 3 + (11682 / 100 : ℝ) * y ^ 2 +
          (46518 / 1000 : ℝ) * y + (546676 / 100000 : ℝ) := by
      have hx_eq : x = y + 17 / 10 := by linarith
      field_simp [hx_pos.ne']
      rw [hx_eq]
      ring
    rw [← hx_sq, hid]
    positivity
  have h8x2 : 0 < 8 * x ^ 2 := by positivity
  nlinarith

private theorem four_div_sqrt_exp_one_le :
    4 / Real.sqrt (Real.exp 1) ≤ (5 / 2 : ℝ) := by
  have he : (16 / 10 : ℝ) ^ 2 ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at *
    linarith
  have hse : (16 / 10 : ℝ) ≤ Real.sqrt (Real.exp 1) := by
    rw [Real.le_sqrt (by norm_num) (Real.exp_pos 1).le]
    exact he
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos 1))]
  linarith

private theorem tail_t_bound {r : ℕ} (hr : 3 ≤ r) {q : ℝ}
    (hq_pos : 0 < q) (hq_lt_half : q < 1 / 2) :
    (((r : ℝ) + 1) / (r : ℝ)) *
        (Real.sqrt 2 * (Real.sqrt (1 - q) - Real.sqrt q) / q *
          (2 * Real.sqrt (q * (1 - q))) ^ r) ≤
      4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hse_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hs_pos : 0 < Real.sqrt (4 * (r : ℝ) + 1) - 3 := sqrt_four_mul_add_one_sub_three_pos hr
  set u₀ := Real.sqrt (1 - q) - Real.sqrt q
  have hu₀_pos : 0 < u₀ := by
    have : Real.sqrt q < Real.sqrt (1 - q) := Real.sqrt_lt_sqrt hq_pos.le (by linarith)
    linarith
  set t := 2 * Real.sqrt (q * (1 - q))
  have hq1q_pos : 0 < q * (1 - q) := mul_pos hq_pos (by linarith)
  have ht_pos : 0 < t := by positivity
  have ht2 : t ^ 2 = 4 * q * (1 - q) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt hq1q_pos.le]; ring
  have ht_lt1 : t < 1 := by
    have hsq : t ^ 2 < 1 := by rw [ht2]; nlinarith
    nlinarith
  have hu₀_sq : u₀ ^ 2 = 1 - t := by
    dsimp only [u₀, t]
    have h1 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
    have h3 : Real.sqrt (1 - q) * Real.sqrt q = Real.sqrt (q * (1 - q)) := by
      rw [← Real.sqrt_mul (by linarith), mul_comm]
    nlinarith
  have hq_t : t ^ 2 / (2 * (1 + Real.sqrt (1 - t ^ 2))) = q := by
    have h1mt2 : Real.sqrt (1 - t ^ 2) = 1 - 2 * q := by
      rw [ht2]
      have : 1 - 4 * q * (1 - q) = (1 - 2 * q) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    rw [h1mt2, ht2, div_eq_iff (by linarith : (2 : ℝ) * (1 + (1 - 2 * q)) ≠ 0)]
    ring
  have hu₀_eq : u₀ = Real.sqrt (1 - t) := by
    rw [← hu₀_sq, Real.sqrt_sq hu₀_pos.le]
  set z := 1 - t with hz_def
  have hz_pos : 0 < z := by linarith
  have hz_lt1 : z < 1 := by linarith
  have hrt_split : t ^ r = t ^ 2 * t ^ (r - 2) := by
    have : r = 2 + (r - 2) := by omega
    conv_lhs => rw [this, pow_add]
  have hrew : Real.sqrt 2 * u₀ / q * t ^ r =
      2 * Real.sqrt 2 * (1 + Real.sqrt (1 - t ^ 2)) * Real.sqrt z * t ^ (r - 2) := by
    rw [← hq_t, hu₀_eq, hrt_split]
    have h1s : 0 < 1 + Real.sqrt (1 - t ^ 2) := by positivity
    field_simp [ht_pos.ne', h1s.ne']
  have h1mt2_le : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (2 * z) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have htr_exp : t ^ (r - 2) ≤ Real.exp (-((r - 2 : ℕ) : ℝ) * z) := by
    have ht_eq : t = 1 - z := by linarith
    rw [ht_eq]
    exact pow_one_sub_le_exp hz_lt1.le (r - 2)
  have hrm2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm2_eq : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
  have hr2_pos : 0 < (r : ℝ) - 2 := by rw [← hrm2_eq]; exact hrm2_pos
  have hterm1 : Real.sqrt z * Real.exp (-((r - 2 : ℕ) : ℝ) * z) ≤
      1 / (Real.sqrt 2 * Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) := by
    have hy_nn : 0 ≤ 2 * ((r - 2 : ℕ) : ℝ) * z := by positivity
    have hb := sqrt_mul_exp_neg_half_le hy_nn
    have hsq : Real.sqrt (2 * ((r - 2 : ℕ) : ℝ) * z) =
        Real.sqrt 2 * Real.sqrt ((r - 2 : ℕ) : ℝ) * Real.sqrt z := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    have hexp : -(2 * ((r - 2 : ℕ) : ℝ) * z) / 2 = -((r - 2 : ℕ) : ℝ) * z := by ring
    rw [hsq, hexp, hrm2_eq] at hb
    have hden_pos : 0 < Real.sqrt 2 * Real.sqrt ((r : ℝ) - 2) := by positivity
    rw [hrm2_eq]
    have hmul := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hden_pos.le)
    calc Real.sqrt z * Real.exp (-((r : ℝ) - 2) * z)
        = Real.sqrt 2 * Real.sqrt ((r : ℝ) - 2) * Real.sqrt z *
            Real.exp (-((r : ℝ) - 2) * z) * (Real.sqrt 2 * Real.sqrt ((r : ℝ) - 2))⁻¹ := by
          field_simp [hden_pos.ne']
      _ ≤ 1 / Real.sqrt (Real.exp 1) * (Real.sqrt 2 * Real.sqrt ((r : ℝ) - 2))⁻¹ := hmul
      _ = 1 / (Real.sqrt 2 * Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) := by
          field_simp
  have hterm2 : Real.sqrt (2 * z) * Real.sqrt z * Real.exp (-((r - 2 : ℕ) : ℝ) * z) ≤
      Real.sqrt 2 / (Real.exp 1 * ((r : ℝ) - 2)) := by
    have hsq : Real.sqrt (2 * z) * Real.sqrt z = Real.sqrt 2 * z := by
      rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt hz_pos.le]
    rw [hsq]
    have hb := mul_exp_neg_le_exp_neg_one (((r - 2 : ℕ) : ℝ) * z)
    rw [← neg_mul, Real.exp_neg 1, hrm2_eq] at hb
    rw [hrm2_eq]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hr2_pos.le)) (Real.sqrt_nonneg 2)
    calc Real.sqrt 2 * z * Real.exp (-((r : ℝ) - 2) * z)
        = Real.sqrt 2 * (((r : ℝ) - 2) * z * Real.exp (-((r : ℝ) - 2) * z) *
            ((r : ℝ) - 2)⁻¹) := by field_simp [hr2_pos.ne']
      _ ≤ Real.sqrt 2 * ((Real.exp 1)⁻¹ * ((r : ℝ) - 2)⁻¹) := hmul
      _ = Real.sqrt 2 / (Real.exp 1 * ((r : ℝ) - 2)) := by field_simp
  have hcomb :
      2 * Real.sqrt 2 * (1 + Real.sqrt (1 - t ^ 2)) * Real.sqrt z * t ^ (r - 2) ≤
        2 / (Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) +
        4 / (Real.exp 1 * ((r : ℝ) - 2)) := by
    have h1 : 2 * Real.sqrt 2 * (1 + Real.sqrt (1 - t ^ 2)) * Real.sqrt z * t ^ (r - 2) ≤
        2 * Real.sqrt 2 * (1 + Real.sqrt (2 * z)) * Real.sqrt z *
          Real.exp (-((r - 2 : ℕ) : ℝ) * z) := by
      have hstepA : 2 * Real.sqrt 2 * (1 + Real.sqrt (1 - t ^ 2)) * Real.sqrt z ≤
          2 * Real.sqrt 2 * (1 + Real.sqrt (2 * z)) * Real.sqrt z := by gcongr
      exact mul_le_mul hstepA htr_exp (by positivity) (by positivity)
    have hsplit : 2 * Real.sqrt 2 * (1 + Real.sqrt (2 * z)) * Real.sqrt z *
          Real.exp (-((r - 2 : ℕ) : ℝ) * z) =
        2 * Real.sqrt 2 * (Real.sqrt z * Real.exp (-((r - 2 : ℕ) : ℝ) * z)) +
        2 * Real.sqrt 2 * (Real.sqrt (2 * z) * Real.sqrt z *
          Real.exp (-((r - 2 : ℕ) : ℝ) * z)) := by ring
    have hbound1 : 2 * Real.sqrt 2 * (Real.sqrt z * Real.exp (-((r - 2 : ℕ) : ℝ) * z)) ≤
        2 / (Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) := by
      calc 2 * Real.sqrt 2 * (Real.sqrt z * Real.exp (-((r - 2 : ℕ) : ℝ) * z))
          ≤ 2 * Real.sqrt 2 *
              (1 / (Real.sqrt 2 * Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2))) :=
            mul_le_mul_of_nonneg_left hterm1 (by positivity)
        _ = 2 / (Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) := by
            have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hs2]
    have hbound2 : 2 * Real.sqrt 2 * (Real.sqrt (2 * z) * Real.sqrt z *
          Real.exp (-((r - 2 : ℕ) : ℝ) * z)) ≤
        4 / (Real.exp 1 * ((r : ℝ) - 2)) := by
      calc 2 * Real.sqrt 2 * (Real.sqrt (2 * z) * Real.sqrt z *
              Real.exp (-((r - 2 : ℕ) : ℝ) * z))
          ≤ 2 * Real.sqrt 2 * (Real.sqrt 2 / (Real.exp 1 * ((r : ℝ) - 2))) :=
            mul_le_mul_of_nonneg_left hterm2 (by positivity)
        _ = 4 / (Real.exp 1 * ((r : ℝ) - 2)) := by
            have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have : 2 * Real.sqrt 2 * (Real.sqrt 2 / (Real.exp 1 * ((r : ℝ) - 2))) =
                2 * (Real.sqrt 2 * Real.sqrt 2) / (Real.exp 1 * ((r : ℝ) - 2)) := by ring
            rw [this, h2]; norm_num
    linarith
  have hb_le_lmw :
      (((r : ℝ) + 1) / (r : ℝ)) *
          (2 / (Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) +
            4 / (Real.exp 1 * ((r : ℝ) - 2))) ≤
        4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := by
    have hsr2_pos : 0 < Real.sqrt ((r : ℝ) - 2) := Real.sqrt_pos.mpr hr2_pos
    have hse_sq : Real.sqrt (Real.exp 1) * Real.sqrt (Real.exp 1) = Real.exp 1 :=
      Real.mul_self_sqrt (Real.exp_pos 1).le
    have hfac :
        2 / (Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) +
            4 / (Real.exp 1 * ((r : ℝ) - 2)) =
          (2 * Real.sqrt ((r : ℝ) - 2) + 4 / Real.sqrt (Real.exp 1)) /
            (Real.sqrt (Real.exp 1) * ((r : ℝ) - 2)) := by
      set se := Real.sqrt (Real.exp 1)
      set sr2 := Real.sqrt ((r : ℝ) - 2)
      have hsq2 : sr2 * sr2 = (r : ℝ) - 2 := Real.mul_self_sqrt hr2_pos.le
      have h1 : 2 / (se * sr2) = (2 * sr2) / (se * ((r : ℝ) - 2)) := by
        rw [← hsq2]; field_simp [hse_pos.ne', hsr2_pos.ne']
      have h2 : 4 / (Real.exp 1 * ((r : ℝ) - 2)) = (4 / se) / (se * ((r : ℝ) - 2)) := by
        rw [← hse_sq]; field_simp [hse_pos.ne', hr2_pos.ne']
      rw [h1, h2, ← add_div]
    rw [hfac]
    have h4e := four_div_sqrt_exp_one_le
    have hpoly := bSimple_poly_bound hr
    have hnum_le : 2 * Real.sqrt ((r : ℝ) - 2) + 4 / Real.sqrt (Real.exp 1) ≤
        2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2 := by linarith
    calc (((r : ℝ) + 1) / (r : ℝ)) *
          ((2 * Real.sqrt ((r : ℝ) - 2) + 4 / Real.sqrt (Real.exp 1)) /
            (Real.sqrt (Real.exp 1) * ((r : ℝ) - 2)))
        ≤ (((r : ℝ) + 1) / (r : ℝ)) *
          ((2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2) /
            (Real.sqrt (Real.exp 1) * ((r : ℝ) - 2))) := by gcongr
      _ ≤ 4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := by
          rw [← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hstep :
              ((r : ℝ) + 1) * (2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2) *
                  (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) =
                Real.sqrt (Real.exp 1) * (((r : ℝ) + 1) *
                  (2 * Real.sqrt ((r : ℝ) - 2) + 5 / 2) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := by
            ring
          have hstep2 :
              4 * ((r : ℝ) * (Real.sqrt (Real.exp 1) * ((r : ℝ) - 2))) =
                Real.sqrt (Real.exp 1) * (4 * (r : ℝ) * ((r : ℝ) - 2)) := by ring
          rw [hstep, hstep2]
          exact mul_le_mul_of_nonneg_left hpoly hse_pos.le
  calc (((r : ℝ) + 1) / (r : ℝ)) * (Real.sqrt 2 * u₀ / q * t ^ r)
      = (((r : ℝ) + 1) / (r : ℝ)) *
          (2 * Real.sqrt 2 * (1 + Real.sqrt (1 - t ^ 2)) * Real.sqrt z * t ^ (r - 2)) := by
        rw [hrew]
    _ ≤ (((r : ℝ) + 1) / (r : ℝ)) *
          (2 / (Real.sqrt (Real.exp 1) * Real.sqrt ((r : ℝ) - 2)) +
            4 / (Real.exp 1 * ((r : ℝ) - 2))) := by gcongr
    _ ≤ 4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := hb_le_lmw

/-- **Zero-calculus Hellinger-to-LMW analytical inequality**: for every `r ≥ 3` and every
`0 ≤ p_b ≤ p_a < 1` with `p_a + p_b ≤ 1`,
`((r + 1) / r) * ((p_a - p_b) / (1 - p_a)) * (1 - (√p_a - √p_b)^2)^r ≤ 4 / (√e * (√(4r+1) - 3))`.
-/
theorem hellinger_excess_le_lmw {r : ℕ} (hr : 3 ≤ r) {pA pB : ℝ}
    (hpB0 : 0 ≤ pB) (hBA : pB ≤ pA) (hpA1 : pA < 1) (hsum : pA + pB ≤ 1) :
    (((r : ℝ) + 1) / (r : ℝ)) * ((pA - pB) / (1 - pA)) *
        (1 - (Real.sqrt pA - Real.sqrt pB) ^ 2) ^ r ≤
      4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpA0 : 0 ≤ pA := le_trans hpB0 hBA
  set q := 1 - pA
  have hq_pos : 0 < q := by linarith
  set u := Real.sqrt pA - Real.sqrt pB
  have hu_nn : 0 ≤ u := sub_nonneg.mpr (Real.sqrt_le_sqrt hBA)
  have hu_le1 : u ≤ 1 := by
    have hspA : Real.sqrt pA ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have hspB : 0 ≤ Real.sqrt pB := Real.sqrt_nonneg pB
    linarith
  have hs_le : Real.sqrt pA + Real.sqrt pB ≤ Real.sqrt 2 := by
    have hsq : (Real.sqrt pA + Real.sqrt pB) ^ 2 ≤ 2 := by
      have h1 : Real.sqrt pA ^ 2 = pA := Real.sq_sqrt hpA0
      have h2 : Real.sqrt pB ^ 2 = pB := Real.sq_sqrt hpB0
      have h3 : 0 ≤ (Real.sqrt pA - Real.sqrt pB) ^ 2 := sq_nonneg _
      nlinarith
    rw [Real.le_sqrt (by positivity) (by norm_num)]
    exact hsq
  have hdiff_le : pA - pB ≤ Real.sqrt 2 * u := by
    have hfac : pA - pB = (Real.sqrt pA + Real.sqrt pB) * u := by
      have h1 : Real.sqrt pA ^ 2 = pA := Real.sq_sqrt hpA0
      have h2 : Real.sqrt pB ^ 2 = pB := Real.sq_sqrt hpB0
      nlinarith
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hs_le hu_nn
  have h1mu2_nn : 0 ≤ 1 - u ^ 2 := by nlinarith
  set qMin : ℝ := ((r : ℝ) + 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3) /
    (4 * (r : ℝ) * Real.sqrt (r : ℝ))
  have hs_pos : 0 < Real.sqrt (4 * (r : ℝ) + 1) - 3 := sqrt_four_mul_add_one_sub_three_pos hr
  have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hse_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  by_cases hq_ge : qMin ≤ q
  · -- Case 1: `q ≥ qMin` (covers all `p_a ≤ 1/2` and the bulk region).
    have hexp : (1 - u ^ 2) ^ r ≤ Real.exp (-(r : ℝ) * u ^ 2) :=
      pow_one_sub_le_exp (by nlinarith) r
    have hgauss : Real.sqrt 2 * u * Real.exp (-(r : ℝ) * u ^ 2) ≤
        1 / (Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ)) := by
      have hy_nn : 0 ≤ 2 * (r : ℝ) * u ^ 2 := by positivity
      have hbound := sqrt_mul_exp_neg_half_le hy_nn
      have hsqrt_eq : Real.sqrt (2 * (r : ℝ) * u ^ 2) =
          Real.sqrt 2 * Real.sqrt (r : ℝ) * u := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hu_nn]
      have hexp_eq : -(2 * (r : ℝ) * u ^ 2) / 2 = -(r : ℝ) * u ^ 2 := by ring
      rw [hsqrt_eq, hexp_eq] at hbound
      have hmul := mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hsr_pos.le)
      calc Real.sqrt 2 * u * Real.exp (-(r : ℝ) * u ^ 2)
          = Real.sqrt 2 * Real.sqrt (r : ℝ) * u * Real.exp (-(r : ℝ) * u ^ 2) *
              (Real.sqrt (r : ℝ))⁻¹ := by field_simp [hsr_pos.ne']
        _ ≤ 1 / Real.sqrt (Real.exp 1) * (Real.sqrt (r : ℝ))⁻¹ := hmul
        _ = 1 / (Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ)) := by field_simp
    have hqMin_pos : 0 < qMin := by dsimp only [qMin]; positivity
    have hstep1 : ((pA - pB) / q) * (1 - u ^ 2) ^ r ≤
        1 / (q * Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ)) := by
      calc ((pA - pB) / q) * (1 - u ^ 2) ^ r
          ≤ (Real.sqrt 2 * u / q) * Real.exp (-(r : ℝ) * u ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hdiff_le hq_pos.le) hexp
              (by positivity) (by positivity)
        _ = (Real.sqrt 2 * u * Real.exp (-(r : ℝ) * u ^ 2)) / q := by ring
        _ ≤ (1 / (Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ))) / q :=
            div_le_div_of_nonneg_right hgauss hq_pos.le
        _ = 1 / (q * Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ)) := by
            rw [div_div]; ring_nf
    have hstep2 :
        (((r : ℝ) + 1) / (r : ℝ)) * (1 / (q * Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ))) ≤
        (((r : ℝ) + 1) / (r : ℝ)) * (1 / (qMin * Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have heq_rhs :
        (((r : ℝ) + 1) / (r : ℝ)) * (1 / (qMin * Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ))) =
          4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := by
      dsimp only [qMin]
      field_simp [hr_pos.ne', hsr_pos.ne', hse_pos.ne', hs_pos.ne']
    calc (((r : ℝ) + 1) / (r : ℝ)) * ((pA - pB) / q) * (1 - u ^ 2) ^ r
        = (((r : ℝ) + 1) / (r : ℝ)) * (((pA - pB) / q) * (1 - u ^ 2) ^ r) := by ring
      _ ≤ (((r : ℝ) + 1) / (r : ℝ)) * (1 / (q * Real.sqrt (Real.exp 1) * Real.sqrt (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ ≤ 4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) := by
          rw [← heq_rhs]; exact hstep2
  · -- Case 2: `0 < q < qMin` (tail region near `p_a → 1`).
    have hq_lt : q < qMin := lt_of_not_ge hq_ge
    have h2qMin : 2 * qMin ≤ 1 - 1 / Real.sqrt (r : ℝ) := by
      have hqb := qMin_bound hr
      dsimp only [qMin]
      have h1 : 2 * (((r : ℝ) + 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3) /
          (4 * (r : ℝ) * Real.sqrt (r : ℝ))) ≤
          2 * (2 * (r : ℝ) * (Real.sqrt (r : ℝ) - 1) / (4 * (r : ℝ) * Real.sqrt (r : ℝ))) := by
        gcongr
      have h2 : 2 * (2 * (r : ℝ) * (Real.sqrt (r : ℝ) - 1) / (4 * (r : ℝ) * Real.sqrt (r : ℝ))) =
          1 - 1 / Real.sqrt (r : ℝ) := by
        field_simp [hr_pos.ne', hsr_pos.ne']
        ring
      linarith
    have h1m2q_ge : 1 / Real.sqrt (r : ℝ) ≤ 1 - 2 * q := by linarith
    have hq_lt_half : q < 1 / 2 := by
      have : 0 < 1 / Real.sqrt (r : ℝ) := by positivity
      linarith
    have hpB_le_q : pB ≤ q := by linarith
    set u₀ := Real.sqrt (1 - q) - Real.sqrt q
    have hu₀_pos : 0 < u₀ := by
      have : Real.sqrt q < Real.sqrt (1 - q) := Real.sqrt_lt_sqrt hq_pos.le (by linarith)
      linarith
    have hu₀_le_u : u₀ ≤ u := by
      have h1 : 1 - q = pA := by ring
      have h2 : Real.sqrt pB ≤ Real.sqrt q := Real.sqrt_le_sqrt hpB_le_q
      dsimp only [u₀, u]
      rw [h1]
      linarith
    set t := 2 * Real.sqrt (q * (1 - q))
    have ht_pos : 0 < t := by
      have : 0 < q * (1 - q) := mul_pos hq_pos (by linarith)
      positivity
    have ht_lt1 : t < 1 := by
      have hsq : (2 * Real.sqrt (q * (1 - q))) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        nlinarith
      nlinarith
    have hu₀_sq : u₀ ^ 2 = 1 - t := by
      dsimp only [u₀, t]
      have h1 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
      have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
      have h3 : Real.sqrt (1 - q) * Real.sqrt q = Real.sqrt (q * (1 - q)) := by
        rw [← Real.sqrt_mul (by linarith), mul_comm]
      nlinarith
    have hu₀_sq_lb : (1 - 2 * q) ^ 2 / 2 ≤ u₀ ^ 2 := by
      rw [hu₀_sq]
      have hsq : 0 ≤ (1 / Real.sqrt 2 - Real.sqrt (2 * q * (1 - q))) ^ 2 := sq_nonneg _
      have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have h2 : Real.sqrt (2 * q * (1 - q)) ^ 2 = 2 * q * (1 - q) :=
        Real.sq_sqrt (by nlinarith)
      have h3 : 2 * (1 / Real.sqrt 2) * Real.sqrt (2 * q * (1 - q)) = t := by
        dsimp only [t]
        have hm : Real.sqrt (2 * q * (1 - q)) = Real.sqrt 2 * Real.sqrt (q * (1 - q)) := by
          rw [mul_assoc, Real.sqrt_mul (by norm_num)]
        rw [hm]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2]
      nlinarith
    have h2ru₀ : 1 ≤ 2 * (r : ℝ) * u₀ ^ 2 := by
      have h1 : 1 / (r : ℝ) ≤ (1 - 2 * q) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (r : ℝ)) h1m2q_ge 2
        rw [div_pow, one_pow, Real.sq_sqrt hr_pos.le] at hsq
        exact hsq
      have h2 : 1 ≤ (r : ℝ) * (1 - 2 * q) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 hr_pos.le
        rwa [mul_one_div_cancel hr_pos.ne'] at this
      calc (1 : ℝ) ≤ (r : ℝ) * (1 - 2 * q) ^ 2 := h2
        _ = 2 * (r : ℝ) * ((1 - 2 * q) ^ 2 / 2) := by ring
        _ ≤ 2 * (r : ℝ) * u₀ ^ 2 := mul_le_mul_of_nonneg_left hu₀_sq_lb (by positivity)
    have hmono := tail_monotone_zero_calc (by omega : 1 ≤ r) hu₀_pos hu₀_le_u hu_le1 h2ru₀
    have h1mu₀ : 1 - u₀ ^ 2 = t := by linarith [hu₀_sq]
    rw [h1mu₀] at hmono
    calc (((r : ℝ) + 1) / (r : ℝ)) * ((pA - pB) / q) * (1 - u ^ 2) ^ r
        ≤ (((r : ℝ) + 1) / (r : ℝ)) * (Real.sqrt 2 * u / q) * (1 - u ^ 2) ^ r := by
          have : (pA - pB) / q ≤ Real.sqrt 2 * u / q :=
            div_le_div_of_nonneg_right hdiff_le hq_pos.le
          have h1 : (((r : ℝ) + 1) / (r : ℝ)) * ((pA - pB) / q) ≤
              (((r : ℝ) + 1) / (r : ℝ)) * (Real.sqrt 2 * u / q) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (((r : ℝ) + 1) / (r : ℝ)) * (Real.sqrt 2 / q * (u * (1 - u ^ 2) ^ r)) := by ring
      _ ≤ (((r : ℝ) + 1) / (r : ℝ)) * (Real.sqrt 2 / q * (u₀ * t ^ r)) := by gcongr
      _ = (((r : ℝ) + 1) / (r : ℝ)) * (Real.sqrt 2 * u₀ / q * t ^ r) := by ring
      _ ≤ 4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)) :=
          tail_t_bound hr hq_pos hq_lt_half

/-! ### Master columnwise excess bound -/

/-- **Master columnwise excess bound**: given a single column `y : Fin t → α` with optimal
plurality symbol `aOpt` (`n_a ≤ n_{aOpt}` for all `a`) and any choice `pick : Finset (Fin t) → α`
that picks a plurality symbol on each `r`-subset `U` (`r ≥ 3`, `r ≤ t`), the sum of columnwise
excess mismatches over all `r`-subsets satisfies
`∑_{|U|=r} (colCost(pick U) - colCost(aOpt)) ≤ C(t, r) * (r / (r + 1)) * lmwExcessFactor * c*`.
-/
theorem sum_column_excess_le_lmw {α : Type*} [Fintype α] [DecidableEq α] {t r : ℕ}
    (hr : 3 ≤ r) (hrt : r ≤ t) (y : Fin t → α) (aOpt : α)
    (haOpt : ∀ b : α,
      (Finset.univ.filter fun i : Fin t ↦ y i = b).card ≤
      (Finset.univ.filter fun i : Fin t ↦ y i = aOpt).card)
    (pick : Finset (Fin t) → α)
    (hpick : ∀ U ∈ (Finset.univ : Finset (Fin t)).powersetCard r, ∀ a : α,
      (U.filter fun i ↦ y i = a).card ≤ (U.filter fun i ↦ y i = pick U).card) :
    let nOpt := (Finset.univ.filter fun i : Fin t ↦ y i = aOpt).card
    let cOpt : ℕ := t - nOpt
    ∑ U ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
        (((t - (Finset.univ.filter fun i : Fin t ↦ y i = pick U).card : ℕ) : ℝ) - (cOpt : ℝ)) ≤
      (t.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
        lmwExcessFactor (Fintype.card α) r * (cOpt : ℝ) := by
  intro nOpt cOpt
  have ht_pos : 0 < t := by omega
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_t : ∀ a : α, (Finset.univ.filter fun i : Fin t ↦ y i = a).card ≤ t := fun a ↦ by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun i ↦ y i = a)
  by_cases hc0 : cOpt = 0
  · -- Zero mismatches: every row equals `aOpt`, so every `r`-subset (`r ≥ 3 > 0`) picks `aOpt`.
    have hall : ∀ i : Fin t, y i = aOpt := by
      have hn : nOpt = t := by have := hle_t aOpt; omega
      have hfilt : (Finset.univ.filter fun i : Fin t ↦ y i = aOpt) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hn)
      intro i
      have hi : i ∈ Finset.univ.filter fun j : Fin t ↦ y j = aOpt := by
        rw [hfilt]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hzero : ∀ U ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
        (((t - (Finset.univ.filter fun i : Fin t ↦ y i = pick U).card : ℕ) : ℝ) - (cOpt : ℝ)) =
          0 := by
      intro U hU
      have hUcard : U.card = r := (Finset.mem_powersetCard.mp hU).2
      have hUa : (U.filter fun i ↦ y i = aOpt).card = r := by
        have : U.filter (fun i ↦ y i = aOpt) = U :=
          Finset.filter_true_of_mem fun i _ ↦ hall i
        rw [this, hUcard]
      have hUb : r ≤ (U.filter fun i ↦ y i = pick U).card := by
        rw [← hUa]; exact hpick U hU aOpt
      have hne_empty : (U.filter fun i ↦ y i = pick U).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne_empty
      have hpick_eq : pick U = aOpt := (Finset.mem_filter.mp hi).2.symm.trans (hall i)
      rw [hpick_eq]
      simp [cOpt, nOpt]
    rw [Finset.sum_eq_zero hzero, hc0]
    simp
  · -- Positive mismatch count `cOpt ≥ 1`, so `pOpt = nOpt / t < 1`.
    have hc_pos : 0 < cOpt := Nat.pos_of_ne_zero hc0
    have hc_rpos : (0 : ℝ) < (cOpt : ℝ) := Nat.cast_pos.mpr hc_pos
    have hnOpt_lt : nOpt < t := by have := hle_t aOpt; omega
    set P := (Finset.univ : Finset (Fin t)).powersetCard r
    have hterm_eq : ∀ U ∈ P,
        (((t - (Finset.univ.filter fun i : Fin t ↦ y i = pick U).card : ℕ) : ℝ) - (cOpt : ℝ)) =
          ∑ b ∈ Finset.univ.erase aOpt,
            if pick U = b then ((nOpt : ℝ) -
              ((Finset.univ.filter fun i : Fin t ↦ y i = b).card : ℝ)) else 0 := by
      intro U _
      by_cases hp : pick U = aOpt
      · rw [hp]
        have h1 : (((t - nOpt : ℕ) : ℝ) - (cOpt : ℝ)) = 0 := by simp [cOpt]
        rw [h1]
        symm
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hba : aOpt ≠ b := (Finset.mem_erase.mp hb).1.symm
        simp [hba]
      · have hmem : pick U ∈ Finset.univ.erase aOpt :=
          Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (pick U)]
        · simp only [↓reduceIte]
          have h1 := hle_t (pick U)
          have h2 := hle_t aOpt
          have h3 := haOpt (pick U)
          rw [Nat.cast_sub h1]
          have hc_cast : (cOpt : ℝ) = (t : ℝ) - (nOpt : ℝ) := by
            dsimp only [cOpt]; rw [Nat.cast_sub h2]
          linarith
        · intro b _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    set pOpt : ℝ := (nOpt : ℝ) / (t : ℝ)
    have h1mpOpt : 1 - pOpt = (cOpt : ℝ) / (t : ℝ) := by
      have h2 := hle_t aOpt
      have hc_cast : (cOpt : ℝ) = (t : ℝ) - (nOpt : ℝ) := by
        dsimp only [cOpt]; rw [Nat.cast_sub h2]
      dsimp only [pOpt]
      rw [hc_cast]
      field_simp [ht_rpos.ne']
    have hpOpt_lt1 : pOpt < 1 := by
      have : 0 < 1 - pOpt := by rw [h1mpOpt]; positivity
      linarith
    have hper_b : ∀ b ∈ Finset.univ.erase aOpt,
        ∑ U ∈ P, (if pick U = b then
            ((nOpt : ℝ) - ((Finset.univ.filter fun i : Fin t ↦ y i = b).card : ℝ)) else 0) ≤
          (t.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
            (4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3))) * (cOpt : ℝ) := by
      intro b hb
      have hba_ne : aOpt ≠ b := (Finset.mem_erase.mp hb).1.symm
      set nB := (Finset.univ.filter fun i : Fin t ↦ y i = b).card
      have hnB_le : nB ≤ nOpt := haOpt b
      have hdiff_nn : 0 ≤ (nOpt : ℝ) - (nB : ℝ) := by
        have : (nB : ℝ) ≤ (nOpt : ℝ) := by exact_mod_cast hnB_le
        linarith
      have hsum_filt :
          ∑ U ∈ P, (if pick U = b then ((nOpt : ℝ) - (nB : ℝ)) else 0) =
            ((P.filter fun U ↦ pick U = b).card : ℝ) * ((nOpt : ℝ) - (nB : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_filt]
      have hsub_filt : P.filter (fun U ↦ pick U = b) ⊆
          P.filter (fun U ↦
            (U.filter fun i ↦ y i = aOpt).card ≤ (U.filter fun i ↦ y i = b).card) := by
        intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUP, hpb⟩
        refine Finset.mem_filter.mpr ⟨hUP, ?_⟩
        rw [← hpb]
        exact hpick U hUP aOpt
      have hcard_le : ((P.filter fun U ↦ pick U = b).card : ℝ) ≤
          ((P.filter fun U ↦
            (U.filter fun i ↦ y i = aOpt).card ≤ (U.filter fun i ↦ y i = b).card).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_filt
      have hhell := card_sample_ge_le_hellinger ht_pos y hba_ne hnB_le (r := r)
      set pB : ℝ := (nB : ℝ) / (t : ℝ)
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin t ↦ y i = aOpt)
          (Finset.univ.filter fun i : Fin t ↦ y i = b) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact hba_ne (h1.symm.trans h2)
      have hsum_le1 : pOpt + pB ≤ 1 := by
        have hn_sum : nOpt + nB ≤ t := by
          have := Finset.card_le_univ
            ((Finset.univ.filter fun i : Fin t ↦ y i = aOpt) ∪
              (Finset.univ.filter fun i : Fin t ↦ y i = b))
          rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
          exact this
        have hn_sum' : (nOpt : ℝ) + (nB : ℝ) ≤ (t : ℝ) := by exact_mod_cast hn_sum
        dsimp only [pOpt, pB]
        rw [← add_div, div_le_one ht_rpos]
        exact hn_sum'
      have hana := hellinger_excess_le_lmw hr (pA := pOpt) (pB := pB) (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hnB_le) ht_rpos.le) hpOpt_lt1 hsum_le1
      have hratio_eq : ((nOpt : ℝ) - (nB : ℝ)) = ((pOpt - pB) / (1 - pOpt)) * (cOpt : ℝ) := by
        rw [h1mpOpt]
        dsimp only [pOpt, pB]
        field_simp [ht_rpos.ne', hc_rpos.ne']
      have hmul_r : ((pOpt - pB) / (1 - pOpt)) * (1 - (Real.sqrt pOpt - Real.sqrt pB) ^ 2) ^ r ≤
          ((r : ℝ) / ((r : ℝ) + 1)) *
            (4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3))) := by
        have hpos_f : (0 : ℝ) < ((r : ℝ) + 1) / (r : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hana
          (show (0 : ℝ) ≤ (r : ℝ) / ((r : ℝ) + 1) by positivity)
        have hcancel : ((r : ℝ) / ((r : ℝ) + 1)) * ((((r : ℝ) + 1) / (r : ℝ)) *
            ((pOpt - pB) / (1 - pOpt)) * (1 - (Real.sqrt pOpt - Real.sqrt pB) ^ 2) ^ r) =
            ((pOpt - pB) / (1 - pOpt)) * (1 - (Real.sqrt pOpt - Real.sqrt pB) ^ 2) ^ r := by
          field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith)]
        linarith
      calc ((P.filter fun U ↦ pick U = b).card : ℝ) * ((nOpt : ℝ) - (nB : ℝ))
          ≤ ((P.filter fun U ↦ (U.filter fun i ↦ y i = aOpt).card ≤
                (U.filter fun i ↦ y i = b).card).card : ℝ) * ((nOpt : ℝ) - (nB : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le hdiff_nn
        _ ≤ (t.choose r : ℝ) * (1 - (Real.sqrt pOpt - Real.sqrt pB) ^ 2) ^ r *
              ((nOpt : ℝ) - (nB : ℝ)) :=
            mul_le_mul_of_nonneg_right hhell hdiff_nn
        _ = (t.choose r : ℝ) * (((pOpt - pB) / (1 - pOpt)) *
              (1 - (Real.sqrt pOpt - Real.sqrt pB) ^ 2) ^ r) * (cOpt : ℝ) := by
            rw [hratio_eq]; ring
        _ ≤ (t.choose r : ℝ) * (((r : ℝ) / ((r : ℝ) + 1)) *
              (4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3)))) * (cOpt : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hmul_r (Nat.cast_nonneg (t.choose r))
            exact mul_le_mul_of_nonneg_right h1 hc_rpos.le
        _ = (t.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
              (4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3))) * (cOpt : ℝ) := by
            ring
    calc ∑ b ∈ Finset.univ.erase aOpt,
            ∑ U ∈ P, (if pick U = b then
              ((nOpt : ℝ) - ((Finset.univ.filter fun i : Fin t ↦ y i = b).card : ℝ)) else 0)
        ≤ ∑ _b ∈ Finset.univ.erase aOpt,
            (t.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
              (4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3))) * (cOpt : ℝ) :=
          Finset.sum_le_sum hper_b
      _ = ((Finset.univ.erase aOpt).card : ℝ) *
            ((t.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
              (4 / (Real.sqrt (Real.exp 1) * (Real.sqrt (4 * (r : ℝ) + 1) - 3))) * (cOpt : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (t.choose r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
            lmwExcessFactor (Fintype.card α) r * (cOpt : ℝ) := by
          have hcard_erase : ((Finset.univ.erase aOpt).card : ℝ) = (Fintype.card α : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ aOpt), Finset.card_univ]
            have h1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨aOpt⟩
            rw [Nat.cast_sub h1, Nat.cast_one]
          rw [hcard_erase]
          unfold lmwExcessFactor
          ring

end Papers.arxiv_1603_02457
