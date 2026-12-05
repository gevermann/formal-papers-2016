module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, Kent Quanrud, "Notes on
   Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs", arXiv:1603.03098,
   https://arxiv.org/abs/1603.03098. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1603_03098.Defs
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Section 3 (Part A): Shadowing, Exposed Intervals, and Metric Primitives

Formalization of Section 3 up to Section 3.1.1 (`main.tex:1556-1709`) of Sariel Har-Peled and
Kent Quanrud, *Notes on Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs*
(`arXiv:1603.03098`): Observation 3.1, the counterexample and sharp repair for Lemma 3.2,
Lemma 3.3 on `σ`-exposed intervals through a common point, and segment diameter/translation
primitives used in `ExposedSegments.lean`.

## Main results

* `Papers.arxiv_1603_03098.containing_sets_shadow`: Observation 3.1 (`main.tex:1590-1595`).
* `Papers.arxiv_1603_03098.not_literal_overlapping_intervals_exposed_bound`: counterexample
  to the unordered literal wording of Lemma 3.2 (`main.tex:1633-1641`).
* `Papers.arxiv_1603_03098.overlapping_intervals_exposed_bound` and
  `Papers.arxiv_1603_03098.overlapping_intervals_exposed_bound_symm`: repaired Lemma 3.2.
* `Papers.arxiv_1603_03098.exposed_intervals_common_point_card_le` and
  `Papers.arxiv_1603_03098.exposed_intervals_common_point_card_le_sq`: Lemma 3.3
  (`main.tex:1659-1708`).
-/

public section

namespace Papers.arxiv_1603_03098

/-! ### Part 1: Observation 3.1 and Metric/Segment Primitives -/

section ShadowPrimitives

variable {E : Type*} [NormedAddCommGroup E]

/-- **Observation 3.1** (`\obslab{containing-sets-shadow}`, `main.tex:1590-1595`): for `σ ≥ 0`,
if `f ⊆ g`, then `g` `σ`-shadows `f`. -/
theorem containing_sets_shadow {σ : ℝ} (hσ : 0 ≤ σ) {f g : Set E} (hsub : f ⊆ g) :
    Shadows σ g f := by
  rw [shadows_iff]
  intro q hq
  refine ⟨q, hsub hq, ?_⟩
  rw [dist_self]
  exact mul_nonneg hσ Metric.diam_nonneg

/-- Diameter of a closed real interval `[l, r]` (`l ≤ r`) equals `r - l`. -/
theorem diam_Icc_eq {l r : ℝ} (hlr : l ≤ r) : Metric.diam (Set.Icc l r) = r - l := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    intro x hx y hy
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · have hdist : dist l r ≤ Metric.diam (Set.Icc l r) :=
      Metric.dist_le_diam_of_mem (Metric.isBounded_Icc l r)
        (Set.left_mem_Icc.mpr hlr) (Set.right_mem_Icc.mpr hlr)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hdist
    linarith

/-- Diameter of a closed line segment `segment ℝ a b` equals `dist a b`. -/
theorem diam_segment_eq [NormedSpace ℝ E] (a b : E) :
    Metric.diam (segment ℝ a b) = dist a b := by
  have hbdd : Bornology.IsBounded (segment ℝ a b) := by
    rw [Metric.isBounded_iff_subset_closedBall a]
    refine ⟨dist a b, ?_⟩
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : a + t • (b - a) - a = t • (b - a) := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
    nlinarith [ht.2, dist_nonneg (x := a) (y := b)]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
    intro x hx y hy
    rw [segment_eq_image'] at hx hy
    obtain ⟨t₁, ht₁, rfl⟩ := hx
    obtain ⟨t₂, ht₂, rfl⟩ := hy
    rw [dist_eq_norm]
    have hdiff : (a + t₁ • (b - a)) - (a + t₂ • (b - a)) = (t₁ - t₂) • (b - a) := by
      rw [sub_smul]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
    have habs : |t₁ - t₂| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    nlinarith [dist_nonneg (x := a) (y := b)]
  · exact Metric.dist_le_diam_of_mem hbdd (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

/-- A closed segment in `ℝ` equals `Set.Icc (min a b) (max a b)`. -/
theorem segment_real_eq_Icc (a b : ℝ) : segment ℝ a b = Set.Icc (min a b) (max a b) := by
  ext x
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [smul_eq_mul, Set.mem_Icc, min_le_iff, le_max_iff]
    by_cases h : a ≤ b
    · exact ⟨Or.inl (by nlinarith), Or.inr (by nlinarith)⟩
    · exact ⟨Or.inr (by nlinarith), Or.inl (by nlinarith)⟩
  · rintro ⟨hmin, hmax⟩
    by_cases hab : a = b
    · subst hab
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [min_self, max_self] at hmin hmax
      simp only [zero_smul, add_zero]
      linarith
    · refine ⟨(x - a) / (b - a), ⟨?_, ?_⟩, ?_⟩
      · by_cases h : a < b
        · rw [min_eq_left h.le] at hmin
          exact div_nonneg (by linarith) (by linarith)
        · have hba : b < a := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hab)
          rw [max_eq_left hba.le] at hmax
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · by_cases h : a < b
        · rw [max_eq_right h.le] at hmax
          exact (div_le_one (by linarith)).mpr (by linarith)
        · have hba : b < a := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hab)
          rw [min_eq_right hba.le] at hmin
          rw [div_le_iff_of_neg (by linarith)]
          linarith
      · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        simp only [smul_eq_mul]
        field_simp
        ring

/-- Every closed real interval `[l, r]` (`l ≤ r`) is a closed line segment in `ℝ`. -/
theorem isSegment_Icc {l r : ℝ} (hlr : l ≤ r) : IsSegment (Set.Icc l r) := by
  rw [isSegment_iff]
  refine ⟨l, r, ?_⟩
  rw [segment_real_eq_Icc, min_eq_left hlr, max_eq_right hlr]

/-- Translation preserves `Metric.diam`. -/
theorem diam_image_add_right (t : E) (s : Set E) :
    Metric.diam ((fun x ↦ x + t) '' s) = Metric.diam s := by
  have hisom : Isometry (fun x : E ↦ x + t) := Isometry.of_dist_eq (fun x y ↦ by simp)
  exact hisom.diam_image s

/-- Translation of a segment is a segment. -/
theorem image_add_segment [NormedSpace ℝ E] (t a b : E) :
    (fun x ↦ x + t) '' segment ℝ a b = segment ℝ (a + t) (b + t) := by
  ext y
  simp only [Set.mem_image, segment_eq_image']
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    have hsub : (b + t) - (a + t) = b - a := by abel
    rw [hsub]
    abel
  · rintro ⟨s, hs, rfl⟩
    refine ⟨a + s • (b - a), ⟨s, hs, rfl⟩, ?_⟩
    have hsub : (b + t) - (a + t) = b - a := by abel
    rw [hsub]
    abel

/-- Shadowing perturbation lemma for translations (used in Lemma 3.6): translating `f` and `g`
by vectors of norm `≤ δ` with `2 * δ ≤ (σ / 2) * diam g` turns `(σ / 2)`-shadowing into
`σ`-shadowing. -/
theorem shadows_of_translated_shadows {σ δ : ℝ} {f g : Set E} {t₁ t₂ : E}
    (ht₁ : ‖t₁‖ ≤ δ) (ht₂ : ‖t₂‖ ≤ δ)
    (hδ : 2 * δ ≤ (σ / 2) * Metric.diam g)
    (hsh : Shadows (σ / 2) ((fun x ↦ x + t₁) '' f) ((fun x ↦ x + t₂) '' g)) :
    Shadows σ f g := by
  rw [shadows_iff] at hsh ⊢
  intro q hq
  obtain ⟨u', hu', hdist⟩ := hsh (q + t₂) ⟨q, hq, rfl⟩
  rw [diam_image_add_right] at hdist
  obtain ⟨u, hu, rfl⟩ := hu'
  refine ⟨u, hu, ?_⟩
  have htri : dist q u ≤ dist (q + t₂) (u + t₁) + ‖t₂‖ + ‖t₁‖ := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : q - u = ((q + t₂) - (u + t₁)) + (-t₂) + t₁ := by abel
    rw [heq]
    calc ‖((q + t₂) - (u + t₁)) + (-t₂) + t₁‖
        ≤ ‖((q + t₂) - (u + t₁)) + (-t₂)‖ + ‖t₁‖ := norm_add_le _ _
      _ ≤ ‖(q + t₂) - (u + t₁)‖ + ‖-t₂‖ + ‖t₁‖ := by
          linarith [norm_add_le ((q + t₂) - (u + t₁)) (-t₂)]
      _ = ‖(q + t₂) - (u + t₁)‖ + ‖t₂‖ + ‖t₁‖ := by rw [norm_neg]
  linarith

/-- Endpoint characterization of `Shadows` for two closed real intervals `[l, r]` and
`[l', r']` (`main.tex:1621-1625`). -/
theorem shadows_Icc_iff {σ l r l' r' : ℝ} (hσ : 0 ≤ σ) (hlr : l ≤ r) (hl'r' : l' ≤ r') :
    Shadows σ (Set.Icc l r) (Set.Icc l' r') ↔
      l - σ * (r' - l') ≤ l' ∧ r' ≤ r + σ * (r' - l') := by
  rw [shadows_iff, diam_Icc_eq hl'r']
  constructor
  · intro h
    obtain ⟨u₁, hu₁, hd₁⟩ := h l' (Set.left_mem_Icc.mpr hl'r')
    obtain ⟨u₂, hu₂, hd₂⟩ := h r' (Set.right_mem_Icc.mpr hl'r')
    rw [Real.dist_eq, abs_le] at hd₁ hd₂
    constructor <;> linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
  · rintro ⟨hl_bd, hr_bd⟩ q ⟨hq1, hq2⟩
    let u : ℝ := max l (min r q)
    have hu_mem : u ∈ Set.Icc l r := by
      refine ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩
    refine ⟨u, hu_mem, ?_⟩
    rw [Real.dist_eq, abs_le]
    have hu_le : u ≤ max l q := max_le_max_left l (min_le_right r q)
    have hu_ge : min r q ≤ u := le_max_right l (min r q)
    constructor
    · -- `-(σ * (r' - l')) ≤ q - u`, i.e., `u - q ≤ σ * (r' - l')`
      by_cases hql : l ≤ q
      · have : u ≤ q := hu_le.trans (max_eq_right hql).le
        have : 0 ≤ σ * (r' - l') := mul_nonneg hσ (by linarith)
        linarith
      · have : u ≤ l := hu_le.trans (max_eq_left (le_of_not_ge hql)).le
        linarith
    · -- `q - u ≤ σ * (r' - l')`
      by_cases hqr : q ≤ r
      · have : q ≤ u := (min_eq_right hqr).symm.le.trans hu_ge
        have : 0 ≤ σ * (r' - l') := mul_nonneg hσ (by linarith)
        linarith
      · have : r ≤ u := (min_eq_left (le_of_not_ge hqr)).symm.le.trans hu_ge
        linarith

end ShadowPrimitives

/-! ### Part 2: Lemma 3.2 (Counterexample to Literal Unordered Statement & Sharp Repair) -/

section Lemma32

/-- Disproof of the literal unordered wording of Lemma 3.2 (`\lemlab{n:s:intervals}`,
`main.tex:1633-1641`): for `σ = 1/2`, the overlapping intervals `I = [10, 100]` and `I' = [0, 11]`
mutually `(1/2)`-expose each other, yet `|0 - 10| = 10 < 45 = (1/2) * diam [10, 100]`. -/
theorem not_literal_overlapping_intervals_exposed_bound :
    let σ : ℝ := 1 / 2
    let I : Set ℝ := Set.Icc 10 100
    let I' : Set ℝ := Set.Icc 0 11
    0 < σ ∧ (I ∩ I').Nonempty ∧
      ¬ Shadows σ I I' ∧ ¬ Shadows σ I' I ∧
      |(0 : ℝ) - 10| < σ * Metric.diam I := by
  intro σ I I'
  refine ⟨by norm_num, ⟨10, by simp only [I, I', Set.mem_inter_iff, Set.mem_Icc]; norm_num⟩,
    ?_, ?_, ?_⟩
  · rw [shadows_Icc_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [shadows_Icc_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [diam_Icc_eq (by norm_num)]
    norm_num

/-- **Repaired Lemma 3.2** (`\lemlab{n:s:intervals}`, `main.tex:1633-1657`): if two overlapping
closed intervals `I = [l, r]` and `I' = [l', r']` satisfy `l ≤ l'` and mutually `σ`-expose each
other (`σ ≥ 0`), then `σ * (r - l) < l' - l` and `σ * (r' - l') < r' - r`. -/
theorem overlapping_intervals_exposed_bound {σ l r l' r' : ℝ} (hσ : 0 ≤ σ)
    (hlr : l ≤ r) (hl'r' : l' ≤ r') (hll' : l ≤ l')
    (hoverlap : (Set.Icc l r ∩ Set.Icc l' r').Nonempty)
    (h1 : ¬ Shadows σ (Set.Icc l r) (Set.Icc l' r'))
    (h2 : ¬ Shadows σ (Set.Icc l' r') (Set.Icc l r)) :
    σ * (r - l) < l' - l ∧ σ * (r' - l') < r' - r := by
  obtain ⟨x, ⟨hxl, hxr⟩, ⟨hxl', hxr'⟩⟩ := hoverlap
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    have hsub : Set.Icc l' r' ⊆ Set.Icc l r := fun y hy ↦ ⟨hll'.trans hy.1, hy.2.trans hle⟩
    exact h1 (containing_sets_shadow hσ hsub)
  rw [shadows_Icc_iff hσ hlr hl'r'] at h1
  rw [shadows_Icc_iff hσ hl'r' hlr] at h2
  have hnn1 : 0 ≤ σ * (r' - l') := mul_nonneg hσ (by linarith)
  have hnn2 : 0 ≤ σ * (r - l) := mul_nonneg hσ (by linarith)
  have hr_bd : σ * (r' - l') < r' - r := by
    by_contra h
    push Not at h
    exact h1 ⟨by linarith, by linarith⟩
  have hl_bd : σ * (r - l) < l' - l := by
    by_contra h
    push Not at h
    exact h2 ⟨by linarith, by linarith⟩
  exact ⟨hl_bd, hr_bd⟩

/-- Unordered symmetric form of repaired Lemma 3.2: for any two overlapping, mutually
`σ`-exposed closed intervals `I = [l, r]` and `I' = [l', r']`, one of the two endpoint orderings
satisfies the asymmetric length-extension inequalities. -/
theorem overlapping_intervals_exposed_bound_symm {σ l r l' r' : ℝ} (hσ : 0 ≤ σ)
    (hlr : l ≤ r) (hl'r' : l' ≤ r')
    (hoverlap : (Set.Icc l r ∩ Set.Icc l' r').Nonempty)
    (h1 : ¬ Shadows σ (Set.Icc l r) (Set.Icc l' r'))
    (h2 : ¬ Shadows σ (Set.Icc l' r') (Set.Icc l r)) :
    (l ≤ l' ∧ σ * (r - l) < l' - l ∧ σ * (r' - l') < r' - r) ∨
      (l' ≤ l ∧ σ * (r' - l') < l - l' ∧ σ * (r - l) < r - r') := by
  rcases le_total l l' with hll' | hl'l
  · exact Or.inl ⟨hll', overlapping_intervals_exposed_bound hσ hlr hl'r' hll' hoverlap h1 h2⟩
  · have hoverlap' : (Set.Icc l' r' ∩ Set.Icc l r).Nonempty := by
      rwa [Set.inter_comm]
    exact Or.inr ⟨hl'l, overlapping_intervals_exposed_bound hσ hl'r' hlr hl'l hoverlap' h2 h1⟩

end Lemma32

/-! ### Part 3: Lemma 3.3 (`σ`-Exposed Intervals Through a Common Point) -/

section Lemma33

/-- Telescoping bound for a strictly increasing sequence of `σ`-exposed intervals containing `p`
whose left half-lengths dominate their right half-lengths. -/
private theorem exposed_intervals_left_heavy_card_le {σ p : ℝ} (hσ : 0 < σ) {t : ℕ}
    (l r : Fin t → ℝ)
    (hlp : ∀ i, l i ≤ p) (hpr : ∀ i, p ≤ r i)
    (hl_mono : StrictMono l)
    (hheavy : ∀ i, r i - p ≤ p - l i)
    (hexp : ∀ i j : Fin t, i ≠ j → ¬ Shadows σ (Set.Icc (l i) (r i)) (Set.Icc (l j) (r j))) :
    t ≤ ⌈1 / σ⌉₊ + 1 := by
  by_contra hgt
  push Not at hgt
  have ht2 : 2 ≤ t := by omega
  let i0 : Fin t := ⟨0, by omega⟩
  let ilast : Fin t := ⟨t - 1, by omega⟩
  have hpos_left : 0 < p - l ilast := by
    by_contra hle
    push Not at hle
    have hl_eq : l ilast = p := by linarith [hlp ilast]
    have hr_eq : r ilast = p := by linarith [hpr ilast, hheavy ilast]
    have hsub : Set.Icc (l ilast) (r ilast) ⊆ Set.Icc (l i0) (r i0) := by
      intro x hx
      have hxp : x = p := by linarith [hx.1, hx.2]
      exact hxp ▸ ⟨hlp i0, hpr i0⟩
    have hne : i0 ≠ ilast := by
      intro h
      have := congrArg Fin.val h
      dsimp only [i0, ilast] at this
      omega
    exact hexp i0 ilast hne (containing_sets_shadow hσ.le hsub)
  -- Step inequality: `σ * (p - l ilast) < r (k + 1) - r k` for all `k + 1 < t`
  have hstep : ∀ k (hk : k + 1 < t),
      σ * (p - l ilast) < r ⟨k + 1, hk⟩ - r ⟨k, by omega⟩ := by
    intro k hk
    let a : Fin t := ⟨k, by omega⟩
    let b : Fin t := ⟨k + 1, hk⟩
    have hab : a < b := by
      change k < k + 1
      omega
    have hne : a ≠ b := hab.ne
    have hll' : l a ≤ l b := (hl_mono hab).le
    have hover : (Set.Icc (l a) (r a) ∩ Set.Icc (l b) (r b)).Nonempty :=
      ⟨p, ⟨hlp a, hpr a⟩, ⟨hlp b, hpr b⟩⟩
    have h32 := overlapping_intervals_exposed_bound hσ.le ((hlp a).trans (hpr a))
      ((hlp b).trans (hpr b)) hll' hover (hexp a b hne) (hexp b a hne.symm)
    have hble : b ≤ ilast := by
      change k + 1 ≤ t - 1
      omega
    have hl_b_le : l b ≤ l ilast := hl_mono.monotone hble
    have hlen_ge : p - l ilast ≤ r b - l b := by linarith [hpr b]
    calc σ * (p - l ilast) ≤ σ * (r b - l b) := mul_le_mul_of_nonneg_left hlen_ge hσ.le
      _ < r b - r a := h32.2
  -- Telescope by induction on `n ≤ t - 1`: `n * (σ * (p - l ilast)) ≤ r n - r 0`
  have htele : ∀ n (hn : n < t),
      (n : ℝ) * (σ * (p - l ilast)) ≤ r ⟨n, hn⟩ - r i0 := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [i0]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n hn
      push_cast
      linarith
  have hbound := htele (t - 1) (by omega)
  have htm1_gt : 1 / σ < ((t - 1 : ℕ) : ℝ) := by
    have hceil : 1 / σ ≤ (⌈1 / σ⌉₊ : ℝ) := Nat.le_ceil (1 / σ)
    have hnat : (⌈1 / σ⌉₊ : ℝ) + 1 ≤ ((t - 1 : ℕ) : ℝ) := by
      have : ⌈1 / σ⌉₊ + 1 ≤ t - 1 := by omega
      exact_mod_cast this
    linarith
  have hprod_gt : 1 < ((t - 1 : ℕ) : ℝ) * σ := (div_lt_iff₀ hσ).mp htm1_gt
  have hmul_gt : p - l ilast < ((t - 1 : ℕ) : ℝ) * (σ * (p - l ilast)) := by
    nlinarith
  have hr_last : r ilast - r i0 ≤ r ilast - p := by linarith [hpr i0]
  linarith [hheavy ilast]

/-- Symmetric telescoping bound for right-heavy `σ`-exposed intervals containing `p`. -/
private theorem exposed_intervals_right_heavy_card_le {σ p : ℝ} (hσ : 0 < σ) {t : ℕ}
    (l r : Fin t → ℝ)
    (hlp : ∀ i, l i ≤ p) (hpr : ∀ i, p ≤ r i)
    (hl_mono : StrictMono l) (hr_mono : StrictMono r)
    (hheavy : ∀ i, p - l i < r i - p)
    (hexp : ∀ i j : Fin t, i ≠ j → ¬ Shadows σ (Set.Icc (l i) (r i)) (Set.Icc (l j) (r j))) :
    t ≤ ⌈1 / σ⌉₊ + 1 := by
  by_contra hgt
  push Not at hgt
  have ht2 : 2 ≤ t := by omega
  let i0 : Fin t := ⟨0, by omega⟩
  let ilast : Fin t := ⟨t - 1, by omega⟩
  have hpos_right : 0 < r i0 - p := by linarith [hlp i0, hheavy i0]
  have hstep : ∀ k (hk : k + 1 < t),
      σ * (r i0 - p) < l ⟨k + 1, hk⟩ - l ⟨k, by omega⟩ := by
    intro k hk
    let a : Fin t := ⟨k, by omega⟩
    let b : Fin t := ⟨k + 1, hk⟩
    have hab : a < b := by
      change k < k + 1
      omega
    have hne : a ≠ b := hab.ne
    have hll' : l a ≤ l b := (hl_mono hab).le
    have hover : (Set.Icc (l a) (r a) ∩ Set.Icc (l b) (r b)).Nonempty :=
      ⟨p, ⟨hlp a, hpr a⟩, ⟨hlp b, hpr b⟩⟩
    have h32 := overlapping_intervals_exposed_bound hσ.le ((hlp a).trans (hpr a))
      ((hlp b).trans (hpr b)) hll' hover (hexp a b hne) (hexp b a hne.symm)
    have h0le : i0 ≤ a := Nat.zero_le k
    have hr_le : r i0 ≤ r a := hr_mono.monotone h0le
    have hlen_ge : r i0 - p ≤ r a - l a := by linarith [hlp a]
    calc σ * (r i0 - p) ≤ σ * (r a - l a) := mul_le_mul_of_nonneg_left hlen_ge hσ.le
      _ < l b - l a := h32.1
  have htele : ∀ n (hn : n < t),
      (n : ℝ) * (σ * (r i0 - p)) ≤ l ⟨n, hn⟩ - l i0 := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [i0]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n hn
      push_cast
      linarith
  have hbound := htele (t - 1) (by omega)
  have htm1_gt : 1 / σ < ((t - 1 : ℕ) : ℝ) := by
    have hceil : 1 / σ ≤ (⌈1 / σ⌉₊ : ℝ) := Nat.le_ceil (1 / σ)
    have hnat : (⌈1 / σ⌉₊ : ℝ) + 1 ≤ ((t - 1 : ℕ) : ℝ) := by
      have : ⌈1 / σ⌉₊ + 1 ≤ t - 1 := by omega
      exact_mod_cast this
    linarith
  have hprod_gt : 1 < ((t - 1 : ℕ) : ℝ) * σ := (div_lt_iff₀ hσ).mp htm1_gt
  have hmul_gt : r i0 - p < ((t - 1 : ℕ) : ℝ) * (σ * (r i0 - p)) := by
    nlinarith
  have hl_last : l ilast - l i0 ≤ p - l i0 := by linarith [hlp ilast]
  linarith [hheavy i0]

/-- Finite version of **Lemma 3.3** (`\lemlab{int:low:density}`, `main.tex:1659-1708`): every
finite `σ`-exposed family of closed intervals in `ℝ` covering a common point `p` has size at
most `2 * (⌈1 / σ⌉₊ + 1)`. -/
private theorem exposed_intervals_common_point_finset_card_le {σ p : ℝ} (hσ : 0 < σ)
    (F : Finset (Set ℝ))
    (hseg : ∀ I ∈ F, ∃ l r : ℝ, l ≤ r ∧ I = Set.Icc l r)
    (hmem : ∀ I ∈ F, p ∈ I)
    (hexp : IsExposed σ (F : Set (Set ℝ))) :
    F.card ≤ 2 * (⌈1 / σ⌉₊ + 1) := by
  classical
  -- Extract canonical endpoints for every `I ∈ F`
  let lOf : Set ℝ → ℝ := fun I ↦
    if h : ∃ l r : ℝ, l ≤ r ∧ I = Set.Icc l r then h.choose else 0
  let rOf : Set ℝ → ℝ := fun I ↦
    if h : ∃ l r : ℝ, l ≤ r ∧ I = Set.Icc l r then h.choose_spec.choose else 0
  have hIcc : ∀ I ∈ F, lOf I ≤ rOf I ∧ I = Set.Icc (lOf I) (rOf I) := by
    intro I hI
    have h := hseg I hI
    simp only [lOf, rOf, h, ↓reduceDIte]
    exact h.choose_spec.choose_spec
  have hlp : ∀ I ∈ F, lOf I ≤ p := fun I hI ↦ by
    have hp := hmem I hI
    rw [(hIcc I hI).2] at hp
    exact hp.1
  have hpr : ∀ I ∈ F, p ≤ rOf I := fun I hI ↦ by
    have hp := hmem I hI
    rw [(hIcc I hI).2] at hp
    exact hp.2
  -- Left endpoints are injective on `F`, and strictly increasing `l` forces strictly increasing `r`
  have hl_inj : Set.InjOn lOf (F : Set (Set ℝ)) := by
    intro I hI J hJ hEq
    by_contra hne
    rcases le_total (rOf I) (rOf J) with hIJ | hJI
    · have hsub : I ⊆ J := by
        rw [(hIcc I hI).2, (hIcc J hJ).2, hEq]
        exact Set.Icc_subset_Icc_right hIJ
      exact (isExposed_iff.mp hexp) J hJ I hI (Ne.symm hne) (containing_sets_shadow hσ.le hsub)
    · have hsub : J ⊆ I := by
        rw [(hIcc I hI).2, (hIcc J hJ).2, hEq]
        exact Set.Icc_subset_Icc_right hJI
      exact (isExposed_iff.mp hexp) I hI J hJ hne (containing_sets_shadow hσ.le hsub)
  have hr_lt_of_l_lt : ∀ I ∈ F, ∀ J ∈ F, lOf I < lOf J → rOf I < rOf J := by
    intro I hI J hJ hlt
    by_contra hle
    push Not at hle
    have hne : I ≠ J := fun h ↦ (h ▸ hlt).false
    have hsub : J ⊆ I := by
      rw [(hIcc I hI).2, (hIcc J hJ).2]
      exact Set.Icc_subset_Icc hlt.le hle
    exact (isExposed_iff.mp hexp) I hI J hJ hne (containing_sets_shadow hσ.le hsub)
  -- Split `F` into left-heavy and right-heavy subfamilies
  let A : Finset (Set ℝ) := F.filter (fun I ↦ rOf I - p ≤ p - lOf I)
  let B : Finset (Set ℝ) := F.filter (fun I ↦ p - lOf I < rOf I - p)
  have hcard_split : F.card = A.card + B.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro I hIA hIB
      have h1 := (Finset.mem_filter.mp hIA).2
      have h2 := (Finset.mem_filter.mp hIB).2
      linarith
    have hunion : A ∪ B = F := by
      ext I
      simp only [Finset.mem_union, Finset.mem_filter, A, B]
      constructor
      · rintro (⟨hI, _⟩ | ⟨hI, _⟩) <;> exact hI
      · intro hI
        by_cases h : rOf I - p ≤ p - lOf I
        · exact Or.inl ⟨hI, h⟩
        · exact Or.inr ⟨hI, lt_of_not_ge h⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Sort any subfamily `S ⊆ F` by `lOf`
  have hsort : ∀ (S : Finset (Set ℝ)), S ⊆ F →
      ∃ (I : Fin S.card → Set ℝ),
        (∀ i, I i ∈ S) ∧
        StrictMono (fun i ↦ lOf (I i)) ∧
        StrictMono (fun i ↦ rOf (I i)) ∧
        Function.Injective I := by
    intro S hSF
    let L : Finset ℝ := S.image lOf
    have hL_card : L.card = S.card :=
      Finset.card_image_of_injOn (hl_inj.mono (Finset.coe_subset.mpr hSF))
    let emb : Fin S.card ↪o ℝ := L.orderEmbOfFin hL_card
    have hex : ∀ i : Fin S.card, ∃ J ∈ S, lOf J = emb i := fun i ↦
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem L hL_card i)
    let I : Fin S.card → Set ℝ := fun i ↦ (hex i).choose
    have hI_mem : ∀ i, I i ∈ S := fun i ↦ (hex i).choose_spec.1
    have hI_l : ∀ i, lOf (I i) = emb i := fun i ↦ (hex i).choose_spec.2
    have hl_sm : StrictMono (fun i ↦ lOf (I i)) := by
      intro i j hij
      dsimp only
      rw [hI_l i, hI_l j]
      exact emb.strictMono hij
    have hr_sm : StrictMono (fun i ↦ rOf (I i)) := fun i j hij ↦
      hr_lt_of_l_lt (I i) (hSF (hI_mem i)) (I j) (hSF (hI_mem j)) (hl_sm hij)
    have hI_inj : Function.Injective I := fun i j hij ↦ by
      have : lOf (I i) = lOf (I j) := congrArg lOf hij
      exact hl_sm.injective this
    exact ⟨I, hI_mem, hl_sm, hr_sm, hI_inj⟩
  have hA_le : A.card ≤ ⌈1 / σ⌉₊ + 1 := by
    obtain ⟨I, hIA, hl_sm, _, hI_inj⟩ := hsort A (Finset.filter_subset _ _)
    have hIF : ∀ i, I i ∈ F := fun i ↦ Finset.filter_subset _ _ (hIA i)
    refine exposed_intervals_left_heavy_card_le hσ (fun i ↦ lOf (I i)) (fun i ↦ rOf (I i))
      (fun i ↦ hlp (I i) (hIF i)) (fun i ↦ hpr (I i) (hIF i)) hl_sm
      (fun i ↦ (Finset.mem_filter.mp (hIA i)).2) ?_
    intro i j hij
    rw [← (hIcc (I i) (hIF i)).2, ← (hIcc (I j) (hIF j)).2]
    exact (isExposed_iff.mp hexp) (I i) (hIF i) (I j) (hIF j) (hI_inj.ne hij)
  have hB_le : B.card ≤ ⌈1 / σ⌉₊ + 1 := by
    obtain ⟨I, hIB, hl_sm, hr_sm, hI_inj⟩ := hsort B (Finset.filter_subset _ _)
    have hIF : ∀ i, I i ∈ F := fun i ↦ Finset.filter_subset _ _ (hIB i)
    refine exposed_intervals_right_heavy_card_le hσ (fun i ↦ lOf (I i)) (fun i ↦ rOf (I i))
      (fun i ↦ hlp (I i) (hIF i)) (fun i ↦ hpr (I i) (hIF i)) hl_sm hr_sm
      (fun i ↦ (Finset.mem_filter.mp (hIB i)).2) ?_
    intro i j hij
    rw [← (hIcc (I i) (hIF i)).2, ← (hIcc (I j) (hIF j)).2]
    exact (isExposed_iff.mp hexp) (I i) (hIF i) (I j) (hIF j) (hI_inj.ne hij)
  omega

/-- **Lemma 3.3** (`\lemlab{int:low:density}`, `main.tex:1659-1708`, sharp linear bound): for
every `σ > 0`, any `σ`-exposed set `ℐ` of closed intervals in `ℝ` all containing a common point
`p` has cardinality at most `2 * (⌈1 / σ⌉₊ + 1)`. -/
theorem exposed_intervals_common_point_card_le {σ p : ℝ} (hσ : 0 < σ)
    (ℐ : Set (Set ℝ))
    (hseg : ∀ I ∈ ℐ, ∃ l r : ℝ, l ≤ r ∧ I = Set.Icc l r)
    (hmem : ∀ I ∈ ℐ, p ∈ I)
    (hexp : IsExposed σ ℐ) :
    ℐ.encard ≤ 2 * (⌈1 / σ⌉₊ + 1) := by
  by_cases hfin : ℐ.Finite
  · let F : Finset (Set ℝ) := hfin.toFinset
    have hF_eq : (F : Set (Set ℝ)) = ℐ := hfin.coe_toFinset
    have hF_le : F.card ≤ 2 * (⌈1 / σ⌉₊ + 1) :=
      exposed_intervals_common_point_finset_card_le hσ F
        (fun I hI ↦ hseg I (hF_eq ▸ hI))
        (fun I hI ↦ hmem I (hF_eq ▸ hI))
        (hF_eq.symm ▸ hexp)
    rw [← hF_eq, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hF_le
  · exfalso
    obtain ⟨F, hFsub, hFcard⟩ :=
      Set.Infinite.exists_subset_card_eq hfin (2 * (⌈1 / σ⌉₊ + 1) + 1)
    have hF_le : F.card ≤ 2 * (⌈1 / σ⌉₊ + 1) :=
      exposed_intervals_common_point_finset_card_le hσ F
        (fun I hI ↦ hseg I (hFsub hI))
        (fun I hI ↦ hmem I (hFsub hI))
        (isExposed_iff.mpr fun f hf g hg hne ↦
          (isExposed_iff.mp hexp) f (hFsub hf) g (hFsub hg) hne)
    omega

/-- **Lemma 3.3** (`\lemlab{int:low:density}`, `main.tex:1659-1708`, `O(1 / σ^2)` form): for
`σ ∈ (0, 1]`, any `σ`-exposed set of closed intervals in `ℝ` covering a common point `p` has
cardinality at most `⌈6 / σ^2⌉₊` (in fact `≤ ⌈6 / σ⌉₊`). -/
theorem exposed_intervals_common_point_card_le_sq {σ p : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (ℐ : Set (Set ℝ))
    (hseg : ∀ I ∈ ℐ, ∃ l r : ℝ, l ≤ r ∧ I = Set.Icc l r)
    (hmem : ∀ I ∈ ℐ, p ∈ I)
    (hexp : IsExposed σ ℐ) :
    ℐ.encard ≤ (⌈6 / σ ^ 2⌉₊ : ℕ) := by
  refine (exposed_intervals_common_point_card_le hσ ℐ hseg hmem hexp).trans ?_
  have hnat : 2 * (⌈1 / σ⌉₊ + 1) ≤ ⌈6 / σ ^ 2⌉₊ := by
    have h1 : (⌈1 / σ⌉₊ : ℝ) < 1 / σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hinv : 1 ≤ 1 / σ := (one_le_div hσ).mpr hσ1
    have hsq : 1 / σ ≤ 1 / σ ^ 2 := by
      rw [div_le_div_iff₀ hσ (sq_pos_of_pos hσ)]
      nlinarith
    have h1sq : 1 ≤ 1 / σ ^ 2 := hinv.trans hsq
    have h6eq : 6 / σ ^ 2 = 6 * (1 / σ ^ 2) := by ring
    have h2 : (2 * (⌈1 / σ⌉₊ + 1) : ℝ) ≤ 6 / σ ^ 2 := by
      rw [h6eq]
      linarith
    have hcast : ((2 * (⌈1 / σ⌉₊ + 1) : ℕ) : ℝ) ≤ (⌈6 / σ ^ 2⌉₊ : ℝ) := by
      push_cast
      exact h2.trans (Nat.le_ceil _)
    exact_mod_cast hcast
  exact_mod_cast hnat

end Lemma33

end Papers.arxiv_1603_03098
