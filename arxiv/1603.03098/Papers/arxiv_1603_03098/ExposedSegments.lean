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
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_1603_03098.ExposedIntervals
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 3 (Part B): Exposed Line Segments in `ℝ^d` and `(σ, k)`-Shadowing Density

Formalization of Sections 3.1.2–3.2 (`main.tex:1711-1906`) of Sariel Har-Peled and Kent Quanrud,
*Notes on Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs*
(`arXiv:1603.03098`).

## Main results

* `Papers.arxiv_1603_03098.exposed_segments_small_angles_card_le` and
  `Papers.arxiv_1603_03098.exposed_segments_small_angles_card_le_sq`: Lemma 3.4
  (`\lemlab{small:angles}`, `main.tex:1713-1803`).
* `Papers.arxiv_1603_03098.exposed_segments_through_point_card_le`: Lemma 3.5
  (`\lemlab{segs:through:p}`, `main.tex:1805-1821`).
* `Papers.arxiv_1603_03098.exposed_large_segments_intersecting_ball_card_le`: Lemma 3.6
  (`\lemlab{large:segments}`, `main.tex:1825-1858`).
* `Papers.arxiv_1603_03098.exposed_segments_density_le`: Lemma 3.7 (`main.tex:1862-1872`).
* `Papers.arxiv_1603_03098.k_exposed_density_le`: Lemma 3.8 (`main.tex:1879-1899`), reusing
  `SimpleGraph.IsSubgraphDegenerate.colorable_of_finite` from
  `PaperLib.Combinatorics.SimpleGraph.Degeneracy`.
* `Papers.arxiv_1603_03098.not_literal_k_exposed_segments_density_pow_four`: disproof of the
  literal dimension-independent `O(k * σ^(-4))` bound of Corollary 3.9 (`main.tex:1901-1905`)
  in `ℝ^6`.
* `Papers.arxiv_1603_03098.k_exposed_segments_density_le`: repaired Corollary 3.9 giving
  density `O((2k + 1) * σ^(-2d-2))`.
-/

public section

namespace Papers.arxiv_1603_03098

/-! ### Part 1: Lemma 3.4 (Small-Angle Exposed Segments Through a Common Point) -/

section Lemma34

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal decomposition identity along a unit vector `e`:
`‖v - ⟪v, e⟫ • e‖ ^ 2 + ⟪v, e⟫ ^ 2 = ‖v‖ ^ 2`. -/
private theorem norm_sub_proj_sq_add_inner_sq {e : F} (he : ‖e‖ = 1) (v : F) :
    ‖v - (@inner ℝ F _ v e) • e‖ ^ 2 + (@inner ℝ F _ v e) ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right,
    real_inner_comm]
  ring

/-- For a unit vector `e` and nonzero vector `v` whose unoriented line angle with `e` is at most
`θ ∈ (0, π / 2)`, the perpendicular component satisfies `‖v - ⟪v, e⟫ • e‖ ≤ ‖v‖ * sin θ` and
the parallel coordinate satisfies `‖v‖ * cos θ ≤ |⟪v, e⟫|`. -/
private theorem perp_and_proj_bounds_of_angle_le {e v : F} (he : ‖e‖ = 1) (hv : v ≠ 0)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hang : min (InnerProductGeometry.angle e v) (InnerProductGeometry.angle e (-v)) ≤ θ) :
    ‖v - (@inner ℝ F _ v e) • e‖ ≤ ‖v‖ * Real.sin θ ∧
      ‖v‖ * Real.cos θ ≤ |@inner ℝ F _ v e| := by
  let α : ℝ := min (InnerProductGeometry.angle e v) (InnerProductGeometry.angle e (-v))
  have hα_nonneg : 0 ≤ α :=
    le_min (InnerProductGeometry.angle_nonneg e v) (InnerProductGeometry.angle_nonneg e (-v))
  have hα_le_θ : α ≤ θ := hang
  have hα_lt_pi2 : α < Real.pi / 2 := lt_of_le_of_lt hα_le_θ hθpi
  have hcos_eq : Real.cos α = |@inner ℝ F _ v e| / ‖v‖ := by
    have hcos_ev : Real.cos (InnerProductGeometry.angle e v) = (@inner ℝ F _ v e) / ‖v‖ := by
      rw [InnerProductGeometry.cos_angle, he, one_mul, real_inner_comm]
    have hcos_neg : Real.cos (InnerProductGeometry.angle e (-v)) = -((@inner ℝ F _ v e) / ‖v‖) := by
      rw [InnerProductGeometry.angle_neg_right, Real.cos_pi_sub, hcos_ev]
    have hcosα_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hα_lt_pi2.le⟩
    rcases le_total (InnerProductGeometry.angle e v) (InnerProductGeometry.angle e (-v)) with h | h
    · have hα_eq : α = InnerProductGeometry.angle e v := min_eq_left h
      rw [hα_eq, hcos_ev] at hcosα_nn ⊢
      have hinner_nn : 0 ≤ @inner ℝ F _ v e := by
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        exact (div_nonneg_iff.mp hcosα_nn).elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)
      rw [abs_of_nonneg hinner_nn]
    · have hα_eq : α = InnerProductGeometry.angle e (-v) := min_eq_right h
      rw [hα_eq, hcos_neg] at hcosα_nn ⊢
      have hinner_np : @inner ℝ F _ v e ≤ 0 := by
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have : 0 ≤ -(@inner ℝ F _ v e) / ‖v‖ := by simpa [neg_div] using hcosα_nn
        have : 0 ≤ -(@inner ℝ F _ v e) :=
          (div_nonneg_iff.mp this).elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)
        linarith
      rw [abs_of_nonpos hinner_np, neg_div]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner_abs : |@inner ℝ F _ v e| = ‖v‖ * Real.cos α := by
    rw [hcos_eq, mul_div_cancel₀ _ hvpos.ne']
  have hcos_ge : Real.cos θ ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hα_nonneg, hα_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨hθ0.le, hθpi.le.trans (by linarith [Real.pi_pos])⟩ hα_le_θ
  have hsin_le : Real.sin α ≤ Real.sin θ :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hα_lt_pi2.le⟩
      ⟨by linarith [Real.pi_pos], hθpi.le⟩ hα_le_θ
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_nonneg
    (hα_lt_pi2.le.trans (by linarith [Real.pi_pos]))
  have hperp_sq : ‖v - (@inner ℝ F _ v e) • e‖ ^ 2 = (‖v‖ * Real.sin α) ^ 2 := by
    have hpyth := norm_sub_proj_sq_add_inner_sq he v
    have hsq_inner : (@inner ℝ F _ v e) ^ 2 = ‖v‖ ^ 2 * (Real.cos α) ^ 2 := by
      rw [← sq_abs, hinner_abs, mul_pow]
    have htrig : (Real.sin α) ^ 2 + (Real.cos α) ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    nlinarith
  have hperp_eq : ‖v - (@inner ℝ F _ v e) • e‖ = ‖v‖ * Real.sin α := by
    have hnn1 : 0 ≤ ‖v - (@inner ℝ F _ v e) • e‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖v‖ * Real.sin α := mul_nonneg hvpos.le hsin_nn
    nlinarith
  constructor
  · rw [hperp_eq]
    exact mul_le_mul_of_nonneg_left hsin_le hvpos.le
  · rw [hinner_abs]
    exact mul_le_mul_of_nonneg_left hcos_ge hvpos.le

/-- Projection of a closed line segment `segment ℝ a b` onto the line through `p` in direction
`e` is a closed real interval. -/
private theorem image_proj_segment_eq_Icc (p e a b : F) :
    (fun x ↦ @inner ℝ F _ (x - p) e) '' segment ℝ a b =
      Set.Icc (min (@inner ℝ F _ (a - p) e) (@inner ℝ F _ (b - p) e))
              (max (@inner ℝ F _ (a - p) e) (@inner ℝ F _ (b - p) e)) := by
  let φ : F → ℝ := fun x ↦ @inner ℝ F _ (x - p) e
  have haff : ∀ t : ℝ, φ (a + t • (b - a)) = φ a + t * (φ b - φ a) := by
    intro t
    dsimp only [φ]
    have h1 : a + t • (b - a) - p = (a - p) + t • ((b - p) - (a - p)) := by
      rw [sub_sub_sub_cancel_right]
      abel
    simp only [h1, inner_add_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  rw [← segment_real_eq_Icc (φ a) (φ b), segment_eq_image', segment_eq_image']
  ext y
  simp only [Set.mem_image, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (haff t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨a + t • (b - a), ⟨t, ht, rfl⟩, haff t⟩

/-- **Lemma 3.4** (`\lemlab{small:angles}`, `main.tex:1713-1803`, sharp linear bound): in any real
inner product space `F`, if `σ > 0`, `θ ∈ (0, π / 2)` satisfies `sin θ ≤ σ / 4`, and `ℒ` is a
`σ`-exposed set of segments sharing a common point with pairwise unoriented line angle `≤ θ`,
then `ℒ.encard ≤ 2 * (⌈4 / σ⌉₊ + 1)`. -/
theorem exposed_segments_small_angles_card_le {σ θ : ℝ}
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hsin : Real.sin θ ≤ σ / 4)
    (ℒ : Set (Set F))
    (hseg : ∀ s ∈ ℒ, IsSegment s)
    (hexp : IsExposed σ ℒ)
    (hcommon : (⋂ s ∈ ℒ, s).Nonempty)
    (hangle : ∀ s₁ ∈ ℒ, ∀ s₂ ∈ ℒ, SegmentAngleLe θ s₁ s₂) :
    ℒ.encard ≤ 2 * (⌈4 / σ⌉₊ + 1) := by
  obtain ⟨p, hp⟩ := hcommon
  have hp_mem : ∀ s ∈ ℒ, p ∈ s := fun s hs ↦ by
    have := Set.mem_iInter.mp hp s
    exact Set.mem_iInter.mp this hs
  -- Case 1: `σ ≥ 1` — any two segments containing `p` `σ`-shadow each other via `p`
  by_cases hσ1 : 1 ≤ σ
  · have hsubsing : ℒ.Subsingleton := by
      intro s₁ hs₁ s₂ hs₂
      by_contra hne
      have hsh : Shadows σ s₁ s₂ := by
        rw [shadows_iff]
        intro q hq
        refine ⟨p, hp_mem s₁ hs₁, ?_⟩
        obtain ⟨a, b, rfl⟩ := isSegment_iff.mp (hseg s₂ hs₂)
        have hbdd : Bornology.IsBounded (segment ℝ a b) := by
          rw [Metric.isBounded_iff_subset_closedBall a]
          refine ⟨dist a b, fun x hx ↦ ?_⟩
          rw [segment_eq_image'] at hx
          obtain ⟨t, ht, rfl⟩ := hx
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : a + t • (b - a) - a = t • (b - a) := by abel
          rw [hsub, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
          nlinarith [ht.2, dist_nonneg (x := a) (y := b)]
        have hdist : dist q p ≤ Metric.diam (segment ℝ a b) :=
          Metric.dist_le_diam_of_mem hbdd hq (hp_mem _ hs₂)
        nlinarith [Metric.diam_nonneg (s := segment ℝ a b)]
      exact (isExposed_iff.mp hexp) s₁ hs₁ s₂ hs₂ hne hsh
    exact (Set.encard_le_one_iff.mpr fun a b ha hb ↦ hsubsing ha hb).trans (by norm_cast; omega)
  push Not at hσ1
  -- Case 2: `ℒ` has at most 1 element, or contains a singleton `{p}`
  by_cases hsing : ({p} : Set F) ∈ ℒ
  · have hsubsing : ℒ.Subsingleton := by
      intro s₁ hs₁ s₂ hs₂
      have h1 : s₁ = {p} := by
        by_contra hne
        exact (isExposed_iff.mp hexp) s₁ hs₁ {p} hsing hne
          (containing_sets_shadow hσ.le (Set.singleton_subset_iff.mpr (hp_mem s₁ hs₁)))
      have h2 : s₂ = {p} := by
        by_contra hne
        exact (isExposed_iff.mp hexp) s₂ hs₂ {p} hsing hne
          (containing_sets_shadow hσ.le (Set.singleton_subset_iff.mpr (hp_mem s₂ hs₂)))
      exact h1.trans h2.symm
    exact (Set.encard_le_one_iff.mpr fun a b ha hb ↦ hsubsing ha hb).trans (by norm_cast; omega)
  by_cases hemp : ℒ = ∅
  · simp [hemp]
  obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  -- Extract a nonzero chord vector `b₀ - a₀` along `s₀` and normalize to unit vector `e`
  have hs₀_ne : ∃ a₀ b₀ : F, a₀ ∈ s₀ ∧ b₀ ∈ s₀ ∧ a₀ ≠ b₀ := by
    by_contra hall
    push Not at hall
    have heq : s₀ = {p} := by
      ext x
      simp only [Set.mem_singleton_iff]
      exact ⟨fun hx ↦ hall x p hx (hp_mem s₀ hs₀), fun h ↦ h ▸ hp_mem s₀ hs₀⟩
    exact hsing (heq ▸ hs₀)
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hs₀_ne
  have hba₀_ne : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hab₀)
  let e : F := (‖b₀ - a₀‖)⁻¹ • (b₀ - a₀)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hba₀_ne)]
  have hcosθ_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    have hsin_sq : (Real.sin θ) ^ 2 ≤ 1 / 16 := by
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (hθpi.le.trans (by linarith [Real.pi_pos]))
      nlinarith
    have hcos_sq : 15 / 16 ≤ (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith
  let φ : F → ℝ := fun x ↦ @inner ℝ F _ (x - p) e
  -- Every segment `s ∈ ℒ` projects to a closed interval containing `0`
  have hproj_Icc : ∀ s ∈ ℒ, ∃ l r : ℝ, l ≤ r ∧ φ '' s = Set.Icc l r := by
    intro s hs
    obtain ⟨a, b, rfl⟩ := isSegment_iff.mp (hseg s hs)
    exact ⟨min (φ a) (φ b), max (φ a) (φ b), min_le_max, image_proj_segment_eq_Icc p e a b⟩
  have hproj_zero : ∀ s ∈ ℒ, (0 : ℝ) ∈ φ '' s := fun s hs ↦
    ⟨p, hp_mem s hs, by simp [φ]⟩
  -- Key projection-to-segment shadowing lift (`main.tex:1740-1797`)
  have hlift_shadow : ∀ s ∈ ℒ, ∀ s' ∈ ℒ,
      Shadows (σ / 4) (φ '' s) (φ '' s') → Shadows σ s s' := by
    intro s hs s' hs' hsh
    obtain ⟨l, r, hlr, hs_eq⟩ := hproj_Icc s hs
    obtain ⟨l', r', hl'r', hs'_eq⟩ := hproj_Icc s' hs'
    have h0_in : (0 : ℝ) ∈ Set.Icc l r := hs_eq ▸ hproj_zero s hs
    have hdiam_le : Metric.diam (φ '' s') ≤ Metric.diam s' := by
      refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hdist_le : dist (φ x) (φ y) ≤ dist x y := by
        rw [Real.dist_eq, dist_eq_norm]
        have hsub : φ x - φ y = @inner ℝ F _ (x - y) e := by
          dsimp only [φ]
          rw [← inner_sub_left]
          congr 1
          abel
        rw [hsub]
        calc |@inner ℝ F _ (x - y) e| ≤ ‖x - y‖ * ‖e‖ := abs_real_inner_le_norm (x - y) e
          _ = ‖x - y‖ := by rw [he_norm, mul_one]
      obtain ⟨a', b', rfl⟩ := isSegment_iff.mp (hseg s' hs')
      have hbdd : Bornology.IsBounded (segment ℝ a' b') := by
        rw [Metric.isBounded_iff_subset_closedBall a']
        refine ⟨dist a' b', fun z hz ↦ ?_⟩
        rw [segment_eq_image'] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub' : a' + t • (b' - a') - a' = t • (b' - a') := by abel
        rw [hsub', norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
        nlinarith [ht.2, dist_nonneg (x := a') (y := b')]
      exact hdist_le.trans (Metric.dist_le_diam_of_mem hbdd hx hy)
    -- Helper: angle between `e` and any nonzero `x - p` (`x ∈ S ∈ ℒ`) is `≤ θ`
    have hang_e : ∀ S ∈ ℒ, ∀ x ∈ S, x ≠ p →
        min (InnerProductGeometry.angle e (x - p))
          (InnerProductGeometry.angle e (-(x - p))) ≤ θ := by
      intro S hS x hx hxp
      have h1 := (segmentAngleLe_iff.mp (hangle s₀ hs₀ S hS)) ha₀ hb₀ hab₀ (hp_mem S hS) hx hxp.symm
      have hpos : 0 < (‖b₀ - a₀‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hba₀_ne)
      have heq1 : InnerProductGeometry.angle e (x - p) =
          InnerProductGeometry.angle (b₀ - a₀) (x - p) :=
        InnerProductGeometry.angle_smul_left_of_pos _ _ hpos
      have heq2 : InnerProductGeometry.angle e (-(x - p)) =
          InnerProductGeometry.angle (b₀ - a₀) (p - x) := by
        rw [neg_sub]
        exact InnerProductGeometry.angle_smul_left_of_pos _ _ hpos
      rw [heq1, heq2]
      exact h1
    rw [shadows_iff] at hsh ⊢
    intro q hq
    let t' : ℝ := φ q
    obtain ⟨t₀, ht₀_mem, ht₀_dist⟩ := hsh t' ⟨q, hq, rfl⟩
    rw [hs_eq] at ht₀_mem
    -- Clamp `t'` into `Set.Icc l r` so `|t| ≤ |t'|` and `|t' - t| ≤ |t' - t₀|`
    let t : ℝ := max l (min r t')
    have ht_mem_Icc : t ∈ Set.Icc l r := ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩
    have ht_mem : t ∈ φ '' s := hs_eq.symm ▸ ht_mem_Icc
    have ht_abs_le : |t| ≤ |t'| := by
      rw [abs_le]
      rcases le_total 0 t' with ht'0 | ht'0
      · rw [abs_of_nonneg ht'0]
        have hmin_ge0 : 0 ≤ min r t' := le_min h0_in.2 ht'0
        have ht_eq : t = min r t' := max_eq_right (h0_in.1.trans hmin_ge0)
        rw [ht_eq]
        exact ⟨by linarith [hmin_ge0], min_le_right r t'⟩
      · rw [abs_of_nonpos ht'0]
        have hmin_eq : min r t' = t' := min_eq_right (ht'0.trans h0_in.2)
        have ht_eq : t = max l t' := by dsimp only [t]; rw [hmin_eq]
        rw [ht_eq]
        exact ⟨by linarith [le_max_right l t'], by linarith [max_le h0_in.1 ht'0]⟩
    have ht_dist_le : |t' - t| ≤ |t' - t₀| := by
      rw [abs_le]
      have h1 : t₀ ∈ Set.Icc l r := ht₀_mem
      have habs := abs_le.mp (le_rfl : |t' - t₀| ≤ |t' - t₀|)
      constructor
      · -- `-|t' - t₀| ≤ t' - t`, i.e., `t - t' ≤ |t' - t₀|`
        by_cases hlt : l ≤ t'
        · have ht_le_t' : t ≤ t' := max_le hlt (min_le_right r t')
          linarith [abs_nonneg (t' - t₀)]
        · have ht_eq : t = l := by
            dsimp only [t]
            rw [min_eq_right (by linarith : t' ≤ r), max_eq_left (le_of_not_ge hlt)]
          rw [ht_eq]
          linarith [h1.1, habs.1]
      · -- `t' - t ≤ |t' - t₀|`
        by_cases hrt : t' ≤ r
        · have ht'_le_t : t' ≤ t := (min_eq_right hrt).symm.le.trans (le_max_right l _)
          linarith [abs_nonneg (t' - t₀)]
        · have ht_eq : t = r := by
            dsimp only [t]
            rw [min_eq_left (le_of_not_ge hrt), max_eq_right hlr]
          rw [ht_eq]
          linarith [h1.2, habs.2]
    obtain ⟨u, hu, hφu⟩ := ht_mem
    refine ⟨u, hu, ?_⟩
    have hq_norm_le : ‖q - p‖ ≤ Metric.diam s' := by
      obtain ⟨a', b', rfl⟩ := isSegment_iff.mp (hseg s' hs')
      have hbdd : Bornology.IsBounded (segment ℝ a' b') := by
        rw [Metric.isBounded_iff_subset_closedBall a']
        refine ⟨dist a' b', fun z hz ↦ ?_⟩
        rw [segment_eq_image'] at hz
        obtain ⟨c, hc, rfl⟩ := hz
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub' : a' + c • (b' - a') - a' = c • (b' - a') := by abel
        rw [hsub', norm_smul, Real.norm_of_nonneg hc.1, ← dist_eq_norm, dist_comm]
        nlinarith [hc.2, dist_nonneg (x := a') (y := b')]
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hbdd hq (hp_mem _ hs')
    -- Bound perpendicular distance of `q - p`
    have hq_perp : ‖(q - p) - t' • e‖ ≤ (σ / 4) * Metric.diam s' := by
      by_cases hqp : q = p
      · subst hqp
        simp only [sub_self, t', φ, inner_zero_left, zero_smul, norm_zero]
        exact mul_nonneg (by linarith) Metric.diam_nonneg
      · have hbd := (perp_and_proj_bounds_of_angle_le he_norm (sub_ne_zero.mpr hqp) hθ0 hθpi
          (hang_e s' hs' q hq hqp)).1
        calc ‖(q - p) - t' • e‖ ≤ ‖q - p‖ * Real.sin θ := hbd
          _ ≤ Metric.diam s' * (σ / 4) :=
              mul_le_mul hq_norm_le hsin
                (Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le
                  (hθpi.le.trans (by linarith [Real.pi_pos])))
                Metric.diam_nonneg
          _ = (σ / 4) * Metric.diam s' := mul_comm _ _
    -- Bound perpendicular distance of `u - p`
    have hu_perp : ‖(u - p) - t • e‖ ≤ (σ / 2) * Metric.diam s' := by
      by_cases hup : u = p
      · subst hup
        have ht0 : t = 0 := by rw [← hφu]; simp [φ]
        rw [ht0]
        simp only [sub_self, zero_smul, norm_zero]
        exact mul_nonneg (by linarith) Metric.diam_nonneg
      · have hbd := perp_and_proj_bounds_of_angle_le he_norm (sub_ne_zero.mpr hup) hθ0 hθpi
          (hang_e s hs u hu hup)
        have hup_norm : ‖u - p‖ ≤ 2 * |t| := by
          have h1 : ‖u - p‖ * (1 / 2) ≤ ‖u - p‖ * Real.cos θ :=
            mul_le_mul_of_nonneg_left hcosθ_ge (norm_nonneg _)
          have h2 : ‖u - p‖ * Real.cos θ ≤ |t| := by
            simpa [φ, hφu] using hbd.2
          linarith
        have ht'_le_diam : |t'| ≤ Metric.diam s' := by
          calc |t'| = |@inner ℝ F _ (q - p) e| := rfl
            _ ≤ ‖q - p‖ * ‖e‖ := abs_real_inner_le_norm (q - p) e
            _ = ‖q - p‖ := by rw [he_norm, mul_one]
            _ ≤ Metric.diam s' := hq_norm_le
        have hsin_nn : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (hθpi.le.trans (by linarith [Real.pi_pos]))
        calc ‖(u - p) - t • e‖ = ‖(u - p) - (@inner ℝ F _ (u - p) e) • e‖ := by
              rw [← hφu]
          _ ≤ ‖u - p‖ * Real.sin θ := hbd.1
          _ ≤ (2 * |t|) * (σ / 4) := mul_le_mul hup_norm hsin hsin_nn (by positivity)
          _ ≤ (2 * |t'|) * (σ / 4) := by nlinarith
          _ ≤ (2 * Metric.diam s') * (σ / 4) := by nlinarith
          _ = (σ / 2) * Metric.diam s' := by ring
    -- Triangle inequality (`main.tex:1787-1795`)
    have hpar_dist : |t' - t| ≤ (σ / 4) * Metric.diam s' := by
      calc |t' - t| ≤ |t' - t₀| := ht_dist_le
        _ = dist t' t₀ := (Real.dist_eq t' t₀).symm
        _ ≤ (σ / 4) * Metric.diam (φ '' s') := ht₀_dist
        _ ≤ (σ / 4) * Metric.diam s' := mul_le_mul_of_nonneg_left hdiam_le (by linarith)
    have hdecomp : q - u = (t' - t) • e + ((q - p) - t' • e) - ((u - p) - t • e) := by
      rw [sub_smul]; abel
    rw [dist_eq_norm, hdecomp]
    calc ‖(t' - t) • e + ((q - p) - t' • e) - ((u - p) - t • e)‖
        ≤ ‖(t' - t) • e + ((q - p) - t' • e)‖ + ‖(u - p) - t • e‖ := norm_sub_le _ _
      _ ≤ ‖(t' - t) • e‖ + ‖(q - p) - t' • e‖ + ‖(u - p) - t • e‖ := by
          linarith [norm_add_le ((t' - t) • e) ((q - p) - t' • e)]
      _ = |t' - t| + ‖(q - p) - t' • e‖ + ‖(u - p) - t • e‖ := by
          rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      _ ≤ (σ / 4) * Metric.diam s' + (σ / 4) * Metric.diam s' + (σ / 2) * Metric.diam s' := by
          linarith
      _ = σ * Metric.diam s' := by ring
  -- Projection `s ↦ φ '' s` is injective on `ℒ` and produces a `(σ / 4)`-exposed family
  let proj : Set F → Set ℝ := fun s ↦ φ '' s
  have hproj_inj : Set.InjOn proj ℒ := by
    intro s₁ hs₁ s₂ hs₂ hEq
    by_contra hne
    have hsh : Shadows (σ / 4) (proj s₁) (proj s₂) :=
      containing_sets_shadow (by linarith) hEq.symm.subset
    exact (isExposed_iff.mp hexp) s₁ hs₁ s₂ hs₂ hne (hlift_shadow s₁ hs₁ s₂ hs₂ hsh)
  have hproj_exp : IsExposed (σ / 4) (proj '' ℒ) := by
    rw [isExposed_iff]
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne hsh
    have hne' : s₁ ≠ s₂ := fun h ↦ hne (congrArg proj h)
    exact (isExposed_iff.mp hexp) s₁ hs₁ s₂ hs₂ hne' (hlift_shadow s₁ hs₁ s₂ hs₂ hsh)
  have hcard_eq : ℒ.encard = (proj '' ℒ).encard := (hproj_inj.encard_image).symm
  rw [hcard_eq]
  have h14 : 1 / (σ / 4) = 4 / σ := by field_simp
  simpa only [h14] using exposed_intervals_common_point_card_le (σ := σ / 4) (p := 0) (by linarith)
    (proj '' ℒ)
    (by rintro _ ⟨s, hs, rfl⟩; exact hproj_Icc s hs)
    (by rintro _ ⟨s, hs, rfl⟩; exact hproj_zero s hs)
    hproj_exp

/-- **Lemma 3.4** (`\lemlab{small:angles}`, `main.tex:1713-1803`, `O(1 / σ^2)` form): for
`σ ∈ (0, 1]` and `θ ∈ (0, π / 2)` with `sin θ ≤ σ / 4`, a `σ`-exposed set of segments through
a common point with pairwise angles `≤ θ` has cardinality at most `⌈12 / σ^2⌉₊`. -/
theorem exposed_segments_small_angles_card_le_sq {σ θ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hsin : Real.sin θ ≤ σ / 4)
    (ℒ : Set (Set F))
    (hseg : ∀ s ∈ ℒ, IsSegment s)
    (hexp : IsExposed σ ℒ)
    (hcommon : (⋂ s ∈ ℒ, s).Nonempty)
    (hangle : ∀ s₁ ∈ ℒ, ∀ s₂ ∈ ℒ, SegmentAngleLe θ s₁ s₂) :
    ℒ.encard ≤ (⌈12 / σ ^ 2⌉₊ : ℕ) := by
  refine (exposed_segments_small_angles_card_le hσ hθ0 hθpi hsin ℒ hseg hexp hcommon hangle).trans
    ?_
  have hnat : 2 * (⌈4 / σ⌉₊ + 1) ≤ ⌈12 / σ ^ 2⌉₊ := by
    have h1 : (⌈4 / σ⌉₊ : ℝ) < 4 / σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hinv : 1 ≤ 1 / σ := (one_le_div hσ).mpr hσ1
    have hsq : 1 / σ ≤ 1 / σ ^ 2 := by
      rw [div_le_div_iff₀ hσ (sq_pos_of_pos hσ)]
      nlinarith
    have h1sq : 1 ≤ 1 / σ ^ 2 := hinv.trans hsq
    have h4eq : 4 / σ = 4 * (1 / σ) := by ring
    have h12eq : 12 / σ ^ 2 = 12 * (1 / σ ^ 2) := by ring
    have h8 : 8 * (1 / σ) + 4 ≤ 12 * (1 / σ ^ 2) := by linarith
    have h2 : ((2 * (⌈4 / σ⌉₊ + 1) : ℕ) : ℝ) ≤ 12 / σ ^ 2 := by
      push_cast
      have h1' : (⌈4 / σ⌉₊ : ℝ) < 4 * (1 / σ) + 1 := by linarith
      rw [h12eq]
      linarith
    have hcast : ((2 * (⌈4 / σ⌉₊ + 1) : ℕ) : ℝ) ≤ (⌈12 / σ ^ 2⌉₊ : ℝ) :=
      h2.trans (Nat.le_ceil _)
    exact_mod_cast hcast
  exact_mod_cast hnat

end Lemma34

/-! ### Part 2: Lemmas 3.5, 3.6, and 3.7 (Segments in `ℝ^d` and Density) -/

section Lemmas35to37

/-- Angle between two unit vectors at distance `≤ σ / 4` (`σ ∈ (0, 1)`) is at most
`arcsin (σ / 4)`. -/
private theorem angle_le_arcsin_of_unit_dist_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {u₁ u₂ : F} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hdist : dist u₁ u₂ ≤ σ / 4) :
    InnerProductGeometry.angle u₁ u₂ ≤ Real.arcsin (σ / 4) := by
  set α := InnerProductGeometry.angle u₁ u₂
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg u₁ u₂
  have hαpi : α ≤ Real.pi := InnerProductGeometry.angle_le_pi u₁ u₂
  have hcos : Real.cos α = @inner ℝ F _ u₁ u₂ := by
    rw [InnerProductGeometry.cos_angle, hu₁, hu₂, mul_one, div_one]
  have hnorm_sq : ‖u₁ - u₂‖ ^ 2 = 2 - 2 * Real.cos α := by
    rw [norm_sub_sq_real, hu₁, hu₂, hcos]
    ring
  have hdist_sq : ‖u₁ - u₂‖ ^ 2 ≤ (σ / 4) ^ 2 := by
    rw [← dist_eq_norm]
    exact sq_le_sq' (by linarith [dist_nonneg (x := u₁) (y := u₂)]) hdist
  have hcos_pos : 0 < Real.cos α := by nlinarith
  have hα_lt_pi2 : α < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hcos_np : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (hαpi.trans (by linarith [Real.pi_pos]))
    linarith
  have hsin_sq : (Real.sin α) ^ 2 ≤ (σ / 4) ^ 2 := by
    have h1 : (Real.sin α) ^ 2 = (1 - Real.cos α) * (1 + Real.cos α) := by
      linarith [Real.sin_sq_add_cos_sq α]
    have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
    nlinarith
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
  have hsin_le : Real.sin α ≤ σ / 4 := by nlinarith
  have harcsin_eq : Real.arcsin (Real.sin α) = α :=
    Real.arcsin_sin (by linarith [Real.pi_pos]) hα_lt_pi2.le
  rw [← harcsin_eq]
  exact Real.arcsin_le_arcsin hsin_le

/-- Finite union bound for `Set.encard`. -/
private theorem encard_biUnion_finset_le {α β : Type*} (T : Finset α) (f : α → Set β) :
    (⋃ y ∈ (T : Set α), f y).encard ≤ ∑ y ∈ T, (f y).encard := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hy]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

/-- Every nonzero chord `y - x` along `segment ℝ a b` is a nonzero scalar multiple of
`b - a`, so its unoriented line angle with any vector `w` matches `b - a`. -/
private theorem min_angle_chord_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b x y : F} (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) (hxy : x ≠ y)
    (w : F) :
    min (InnerProductGeometry.angle (y - x) w) (InnerProductGeometry.angle (y - x) (-w)) =
      min (InnerProductGeometry.angle (b - a) w) (InnerProductGeometry.angle (b - a) (-w)) := by
  rw [segment_eq_image'] at hx hy
  obtain ⟨t₁, -, rfl⟩ := hx
  obtain ⟨t₂, -, rfl⟩ := hy
  have hdiff : (a + t₂ • (b - a)) - (a + t₁ • (b - a)) = (t₂ - t₁) • (b - a) := by
    rw [sub_smul]; abel
  have ht_ne : t₂ - t₁ ≠ 0 := by
    intro h
    have : t₂ = t₁ := sub_eq_zero.mp h
    exact hxy (by rw [this])
  rw [hdiff]
  rcases lt_or_gt_of_ne ht_ne with hneg | hpos
  · have hpos' : 0 < -(t₂ - t₁) := by linarith
    have heq : (t₂ - t₁) • (b - a) = (-(t₂ - t₁)) • (-(b - a)) := by
      rw [smul_neg, neg_smul, neg_neg]
    rw [heq, InnerProductGeometry.angle_smul_left_of_pos _ _ hpos',
      InnerProductGeometry.angle_smul_left_of_pos _ _ hpos',
      InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_neg,
      ← InnerProductGeometry.angle_neg_right, min_comm]
  · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hpos,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hpos]

/-- **Lemma 3.5** (`\lemlab{segs:through:p}`, `main.tex:1805-1821`): for `σ ∈ (0, 1)`, any
`σ`-exposed set `ℒ` of line segments in `ℝ^d` passing through a common point has cardinality at
most `⌈(24 ^ d * 12 : ℝ) / σ ^ (d + 2)⌉₊`. -/
theorem exposed_segments_through_point_card_le {d : ℕ} {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ℒ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (hseg : ∀ s ∈ ℒ, IsSegment s)
    (hexp : IsExposed σ ℒ)
    (hcommon : (⋂ s ∈ ℒ, s).Nonempty) :
    ℒ.encard ≤ (⌈((24 : ℝ) ^ d * 12) / σ ^ (d + 2)⌉₊ : ℕ) := by
  classical
  obtain ⟨p, hp⟩ := hcommon
  have hp_mem : ∀ s ∈ ℒ, p ∈ s := fun s hs ↦
    Set.mem_iInter.mp (Set.mem_iInter.mp hp s) hs
  -- Degenerate case `{p} ∈ ℒ`
  by_cases hsing : ({p} : Set (EuclideanSpace ℝ (Fin d))) ∈ ℒ
  · have hsubsing : ℒ.Subsingleton := by
      intro s₁ hs₁ s₂ hs₂
      have h1 : s₁ = {p} := by
        by_contra hne
        exact (isExposed_iff.mp hexp) s₁ hs₁ {p} hsing hne
          (containing_sets_shadow hσ0.le (Set.singleton_subset_iff.mpr (hp_mem s₁ hs₁)))
      have h2 : s₂ = {p} := by
        by_contra hne
        exact (isExposed_iff.mp hexp) s₂ hs₂ {p} hsing hne
          (containing_sets_shadow hσ0.le (Set.singleton_subset_iff.mpr (hp_mem s₂ hs₂)))
      exact h1.trans h2.symm
    have hge1 : 1 ≤ ⌈((24 : ℝ) ^ d * 12) / σ ^ (d + 2)⌉₊ := by
      have h1 : (1 : ℝ) ≤ ((24 : ℝ) ^ d * 12) / σ ^ (d + 2) := by
        rw [one_le_div (by positivity)]
        have hσpow : σ ^ (d + 2) ≤ 1 := pow_le_one₀ hσ0.le hσ1.le
        have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        nlinarith
      exact_mod_cast h1.trans (Nat.le_ceil _)
    exact (Set.encard_le_one_iff.mpr fun a b ha hb ↦ hsubsing ha hb).trans (by exact_mod_cast hge1)
  -- Cover the unit closed ball in `ℝ^d` with balls of radius `σ / 8`
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hcov_lt : Cslib.Metric.coveringNumber B₁ (σ / 8) < ⊤ :=
    (Cslib.Metric.coveringNumber_le_internalCoveringNumber B₁ (σ / 8)).trans_lt
      ((Cslib.Metric.internalCoveringNumber_le_packingNumber B₁ (by linarith)).trans_lt
        (Cslib.Metric.packingNumber_closedBall_lt_top (0 : EuclideanSpace ℝ (Fin d))
          zero_le_one (by linarith)))
  obtain ⟨T, hTcard, hTcov⟩ := Cslib.Metric.exists_cover_of_coveringNumber_lt_top hcov_lt
  have hTcard_le : (T.card : ℝ) ≤ (24 / σ) ^ d := by
    have htoNat : T.card = (Cslib.Metric.coveringNumber B₁ (σ / 8)).toNat := by
      have := congrArg ENat.toNat hTcard
      simpa using this
    rw [htoNat]
    have hbd := Cslib.Metric.coveringNumber_closedBall_toNat_le_three_pow
      (0 : EuclideanSpace ℝ (Fin d)) (R := 1) (ε := σ / 8) (by linarith) (by linarith)
    rw [finrank_euclideanSpace_fin] at hbd
    have hrew : 3 * (1 : ℝ) / (σ / 8) = 24 / σ := by field_simp; ring
    rwa [hrew] at hbd
  -- Choose endpoints `(a_s, b_s)` and unit direction `dir s ∈ B₁` for each `s ∈ ℒ`
  have hnondeg : ∀ s ∈ ℒ, ∃ a b : EuclideanSpace ℝ (Fin d), a ≠ b ∧ s = segment ℝ a b := by
    intro s hs
    obtain ⟨a, b, rfl⟩ := isSegment_iff.mp (hseg s hs)
    refine ⟨a, b, ?_, rfl⟩
    intro hab
    subst hab
    have hps : p = a := by
      have := hp_mem (segment ℝ a a) hs
      simpa [segment_same] using this
    exact hsing (by simpa [segment_same, hps] using hs)
  let dirOf : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun s ↦
    if h : ∃ a b : EuclideanSpace ℝ (Fin d), a ≠ b ∧ s = segment ℝ a b then
      (‖h.choose_spec.choose - h.choose‖)⁻¹ • (h.choose_spec.choose - h.choose)
    else 0
  have hdir_props : ∀ s ∈ ℒ, ∃ a b : EuclideanSpace ℝ (Fin d),
      a ≠ b ∧ s = segment ℝ a b ∧
      dirOf s = (‖b - a‖)⁻¹ • (b - a) ∧ ‖dirOf s‖ = 1 := by
    intro s hs
    have h := hnondeg s hs
    let a := h.choose
    let b := h.choose_spec.choose
    have hab : a ≠ b := h.choose_spec.choose_spec.1
    have hseq : s = segment ℝ a b := h.choose_spec.choose_spec.2
    have hdir : dirOf s = (‖b - a‖)⁻¹ • (b - a) := by
      dsimp only [dirOf, a, b]
      simp only [h, ↓reduceDIte]
    have hnorm : ‖dirOf s‖ = 1 := by
      rw [hdir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hab)))]
    exact ⟨a, b, hab, hseq, hdir, hnorm⟩
  -- Define angular cluster `ℒ_y := {s ∈ ℒ | dist (dirOf s) y ≤ σ / 8}` for each `y ∈ T`
  let cluster (y : EuclideanSpace ℝ (Fin d)) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {s ∈ ℒ | dist (dirOf s) y ≤ σ / 8}
  have hℒ_sub : ℒ ⊆ ⋃ y ∈ (T : Set (EuclideanSpace ℝ (Fin d))), cluster y := by
    intro s hs
    obtain ⟨_, _, _, _, _, hnorm⟩ := hdir_props s hs
    have hmemB : dirOf s ∈ B₁ := by simp [B₁, Metric.mem_closedBall, dist_eq_norm, hnorm]
    obtain ⟨y, hyT, hdist⟩ := hTcov (dirOf s) hmemB
    exact Set.mem_biUnion hyT ⟨hs, hdist⟩
  -- Bound each cluster via Lemma 3.4 with `θ = arcsin (σ / 4)`
  let θ : ℝ := Real.arcsin (σ / 4)
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (by linarith)
  have hθpi : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hsinθ : Real.sin θ = σ / 4 := Real.sin_arcsin (by linarith) (by linarith)
  have hcluster_le' : ∀ y ∈ T, (cluster y).encard ≤ (2 * (⌈4 / σ⌉₊ + 1) : ℕ) := by
    intro y _
    refine exposed_segments_small_angles_card_le hσ0 hθ0 hθpi hsinθ.le (cluster y)
      (fun s hs ↦ hseg s hs.1)
      (isExposed_iff.mpr fun s₁ hs₁ s₂ hs₂ hne ↦
        (isExposed_iff.mp hexp) s₁ hs₁.1 s₂ hs₂.1 hne)
      ⟨p, Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun hs ↦ hp_mem s hs.1⟩ ?_
    intro s₁ hs₁ s₂ hs₂
    rw [segmentAngleLe_iff]
    intro x₁ y₁ hx₁ hy₁ hxy₁ x₂ y₂ hx₂ hy₂ hxy₂
    obtain ⟨a₁, b₁, hab₁, hs₁_eq, hdir₁, hnorm₁⟩ := hdir_props s₁ hs₁.1
    obtain ⟨a₂, b₂, hab₂, hs₂_eq, hdir₂, hnorm₂⟩ := hdir_props s₂ hs₂.1
    rw [hs₁_eq] at hx₁ hy₁
    rw [hs₂_eq] at hx₂ hy₂
    have hdist12 : dist (dirOf s₁) (dirOf s₂) ≤ σ / 4 := by
      calc dist (dirOf s₁) (dirOf s₂) ≤ dist (dirOf s₁) y + dist y (dirOf s₂) :=
            dist_triangle _ y _
        _ = dist (dirOf s₁) y + dist (dirOf s₂) y := by rw [dist_comm y (dirOf s₂)]
        _ ≤ σ / 8 + σ / 8 := add_le_add hs₁.2 hs₂.2
        _ = σ / 4 := by ring
    have hang12 : InnerProductGeometry.angle (dirOf s₁) (dirOf s₂) ≤ θ :=
      angle_le_arcsin_of_unit_dist_le hσ0 hσ1 hnorm₁ hnorm₂ hdist12
    have hpos1 : 0 < (‖b₁ - a₁‖)⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab₁)))
    have hpos2 : 0 < (‖b₂ - a₂‖)⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab₂)))
    have h1 := min_angle_chord_eq hx₁ hy₁ hxy₁ (y₂ - x₂)
    have h2 : min (InnerProductGeometry.angle (b₁ - a₁) (y₂ - x₂))
        (InnerProductGeometry.angle (b₁ - a₁) (-(y₂ - x₂))) =
        min (InnerProductGeometry.angle (y₂ - x₂) (b₁ - a₁))
        (InnerProductGeometry.angle (y₂ - x₂) (-(b₁ - a₁))) := by
      rw [InnerProductGeometry.angle_comm (b₁ - a₁) (y₂ - x₂),
        InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_comm (b₁ - a₁) (y₂ - x₂),
        ← InnerProductGeometry.angle_neg_right]
    have h3 := min_angle_chord_eq hx₂ hy₂ hxy₂ (b₁ - a₁)
    have h4 : InnerProductGeometry.angle (b₂ - a₂) (b₁ - a₁) =
        InnerProductGeometry.angle (dirOf s₁) (dirOf s₂) := by
      rw [hdir₁, hdir₂, InnerProductGeometry.angle_smul_left_of_pos _ _ hpos1,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hpos2, InnerProductGeometry.angle_comm]
    have hneg_eq : x₂ - y₂ = -(y₂ - x₂) := by abel
    rw [hneg_eq, h1, h2, h3]
    exact (min_le_left _ _).trans (h4.le.trans hang12)
  -- Union bound over `y ∈ T`
  have hℒ_le_sum : ℒ.encard ≤ ∑ y ∈ T, (cluster y).encard :=
    (Set.encard_le_encard hℒ_sub).trans (encard_biUnion_finset_le T cluster)
  have hsum_le' : ∑ y ∈ T, (cluster y).encard ≤ ((T.card * (2 * (⌈4 / σ⌉₊ + 1)) : ℕ) : ℕ∞) := by
    calc ∑ y ∈ T, (cluster y).encard
        ≤ ∑ _y ∈ T, ((2 * (⌈4 / σ⌉₊ + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum hcluster_le'
      _ = ((T.card * (2 * (⌈4 / σ⌉₊ + 1)) : ℕ) : ℕ∞) := by simp
  refine (hℒ_le_sum.trans hsum_le').trans ?_
  have hnat : T.card * (2 * (⌈4 / σ⌉₊ + 1)) ≤ ⌈((24 : ℝ) ^ d * 12) / σ ^ (d + 2)⌉₊ := by
    have h1 : (⌈4 / σ⌉₊ : ℝ) < 4 / σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hinv : 1 ≤ 1 / σ := (one_le_div hσ0).mpr hσ1.le
    have hsq : 1 / σ ≤ 1 / σ ^ 2 := by
      rw [div_le_div_iff₀ hσ0 (sq_pos_of_pos hσ0)]
      nlinarith
    have h1sq : 1 ≤ 1 / σ ^ 2 := hinv.trans hsq
    have h2 : ((2 * (⌈4 / σ⌉₊ + 1) : ℕ) : ℝ) ≤ 12 / σ ^ 2 := by
      push_cast
      have h4eq : 4 / σ = 4 * (1 / σ) := by ring
      have h12eq : 12 / σ ^ 2 = 12 * (1 / σ ^ 2) := by ring
      have h8 : 8 * (1 / σ) + 4 ≤ 12 * (1 / σ ^ 2) := by linarith
      have h1' : (⌈4 / σ⌉₊ : ℝ) < 4 * (1 / σ) + 1 := by linarith
      rw [h12eq]
      linarith
    have hprod : ((T.card * (2 * (⌈4 / σ⌉₊ + 1)) : ℕ) : ℝ) ≤
        ((24 : ℝ) ^ d * 12) / σ ^ (d + 2) := by
      rw [Nat.cast_mul]
      calc (T.card : ℝ) * ((2 * (⌈4 / σ⌉₊ + 1) : ℕ) : ℝ)
          ≤ (24 / σ) ^ d * (12 / σ ^ 2) :=
            mul_le_mul hTcard_le h2 (by positivity) (by positivity)
        _ = ((24 : ℝ) ^ d * 12) / σ ^ (d + 2) := by
            rw [div_pow, pow_add]
            field_simp
    exact_mod_cast hprod.trans (Nat.le_ceil _)
  exact_mod_cast hnat

/-- **Lemma 3.6** (`\lemlab{large:segments}`, `main.tex:1825-1858`): for `σ ∈ (0, 1)`, a closed
ball `closedBall c r` (`r ≥ 0`) in `ℝ^d`, and a `σ`-exposed set `ℒ` of line segments all
intersecting `closedBall c r` with diameter `≥ r`, we have
`ℒ.encard ≤ ⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊`. -/
theorem exposed_large_segments_intersecting_ball_card_le {d : ℕ} {σ r : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hr : 0 ≤ r) (c : EuclideanSpace ℝ (Fin d))
    (ℒ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (hseg : ∀ s ∈ ℒ, IsSegment s)
    (hexp : IsExposed σ ℒ)
    (hinter : ∀ s ∈ ℒ, (s ∩ Metric.closedBall c r).Nonempty)
    (hlong : ∀ s ∈ ℒ, r ≤ Metric.diam s) :
    ℒ.encard ≤ (⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊ : ℕ) := by
  classical
  -- Case `r = 0`: every segment contains `c`; apply Lemma 3.5 directly
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hc_mem : ∀ s ∈ ℒ, c ∈ s := fun s hs ↦ by
      obtain ⟨x, hx_s, hx_b⟩ := hinter s hs
      have hxc : x = c := by simpa [Metric.mem_closedBall] using hx_b
      exact hxc ▸ hx_s
    refine (exposed_segments_through_point_card_le hσ0 hσ1 ℒ hseg hexp
      ⟨c, Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun hs ↦ hc_mem s hs⟩).trans ?_
    have hnat : ⌈((24 : ℝ) ^ d * 12) / σ ^ (d + 2)⌉₊ ≤
        ⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊ := by
      refine Nat.ceil_mono ?_
      have hσ_pow : σ ^ (2 * d + 2) ≤ σ ^ (d + 2) :=
        pow_le_pow_of_le_one hσ0.le hσ1.le (by omega)
      have h24_le : (24 : ℝ) ^ d ≤ (576 : ℝ) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have hnum : (24 : ℝ) ^ d * 12 ≤ (576 : ℝ) ^ d * 96 := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 24) d]
      exact div_le_div₀ (by positivity) hnum (by positivity) hσ_pow
    exact_mod_cast hnat
  -- Case `0 < r`: cover `closedBall c r` with balls of radius `σ * r / 4`
  let δ : ℝ := σ * r / 4
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ r := by dsimp only [δ]; nlinarith
  have hcov_lt : Cslib.Metric.coveringNumber (Metric.closedBall c r) δ < ⊤ :=
    (Cslib.Metric.coveringNumber_le_internalCoveringNumber _ δ).trans_lt
      ((Cslib.Metric.internalCoveringNumber_le_packingNumber _ hδ_pos.le).trans_lt
        (Cslib.Metric.packingNumber_closedBall_lt_top c hr hδ_pos))
  obtain ⟨T, hTcard, hTcov⟩ := Cslib.Metric.exists_cover_of_coveringNumber_lt_top hcov_lt
  have hTcard_le : (T.card : ℝ) ≤ (12 / σ) ^ d := by
    have htoNat : T.card = (Cslib.Metric.coveringNumber (Metric.closedBall c r) δ).toNat := by
      have := congrArg ENat.toNat hTcard
      simpa using this
    rw [htoNat]
    have hbd := Cslib.Metric.coveringNumber_closedBall_toNat_le_three_pow c hδ_pos hδ_le
    rw [finrank_euclideanSpace_fin] at hbd
    have hrew : 3 * r / δ = 12 / σ := by dsimp only [δ]; field_simp; ring
    rwa [hrew] at hbd
  -- For each `s ∈ ℒ`, pick `x_s ∈ s ∩ closedBall c r` and a net center `y_s ∈ T` within `δ`
  have hex_xy : ∀ s ∈ ℒ, ∃ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ T, x ∈ s ∧ dist x y ≤ δ := by
    intro s hs
    obtain ⟨x, hxs, hxb⟩ := hinter s hs
    obtain ⟨y, hyT, hdist⟩ := hTcov x hxb
    exact ⟨x, y, hyT, hxs, hdist⟩
  let xOf : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun s ↦
    if h : ∃ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ T, x ∈ s ∧ dist x y ≤ δ then h.choose else 0
  let yOf : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun s ↦
    if h : ∃ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ T, x ∈ s ∧ dist x y ≤ δ then
      h.choose_spec.choose
    else 0
  have hxy_prop : ∀ s ∈ ℒ, yOf s ∈ T ∧ xOf s ∈ s ∧ dist (xOf s) (yOf s) ≤ δ := by
    intro s hs
    have h := hex_xy s hs
    simp only [xOf, yOf, h, ↓reduceDIte]
    exact h.choose_spec.choose_spec
  let translateSeg : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (fun z ↦ z + (yOf s - xOf s)) '' s
  let bucket (y : EuclideanSpace ℝ (Fin d)) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {s ∈ ℒ | yOf s = y}
  have hℒ_sub : ℒ ⊆ ⋃ y ∈ (T : Set (EuclideanSpace ℝ (Fin d))), bucket y := by
    intro s hs
    exact Set.mem_biUnion (hxy_prop s hs).1 ⟨hs, rfl⟩
  -- For each center `y ∈ T`, `translateSeg '' bucket y` is `(σ / 2)`-exposed through `y`
  have hbucket_le : ∀ y ∈ T,
      (bucket y).encard ≤ (⌈((24 : ℝ) ^ d * 12) / (σ / 2) ^ (d + 2)⌉₊ : ℕ) := by
    intro y _
    have htrans_lift : ∀ s₁ ∈ bucket y, ∀ s₂ ∈ bucket y,
        Shadows (σ / 2) (translateSeg s₁) (translateSeg s₂) → Shadows σ s₁ s₂ := by
      intro s₁ hs₁ s₂ hs₂ hsh
      have ht₁ : ‖yOf s₁ - xOf s₁‖ ≤ δ := by
        rw [← dist_eq_norm, dist_comm]
        exact (hxy_prop s₁ hs₁.1).2.2
      have ht₂ : ‖yOf s₂ - xOf s₂‖ ≤ δ := by
        rw [← dist_eq_norm, dist_comm]
        exact (hxy_prop s₂ hs₂.1).2.2
      have h2δ : 2 * δ ≤ (σ / 2) * Metric.diam s₂ := by
        dsimp only [δ]
        have := hlong s₂ hs₂.1
        nlinarith
      exact shadows_of_translated_shadows ht₁ ht₂ h2δ hsh
    have hinj : Set.InjOn translateSeg (bucket y) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      by_contra hne
      have hsh : Shadows (σ / 2) (translateSeg s₁) (translateSeg s₂) :=
        containing_sets_shadow (by linarith) hEq.symm.subset
      exact (isExposed_iff.mp hexp) s₁ hs₁.1 s₂ hs₂.1 hne (htrans_lift s₁ hs₁ s₂ hs₂ hsh)
    have hexp' : IsExposed (σ / 2) (translateSeg '' bucket y) := by
      rw [isExposed_iff]
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne hsh
      have hne' : s₁ ≠ s₂ := fun h ↦ hne (congrArg translateSeg h)
      exact (isExposed_iff.mp hexp) s₁ hs₁.1 s₂ hs₂.1 hne' (htrans_lift s₁ hs₁ s₂ hs₂ hsh)
    have hseg' : ∀ s' ∈ translateSeg '' bucket y, IsSegment s' := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨a, b, hs_eq⟩ := isSegment_iff.mp (hseg s hs.1)
      rw [isSegment_iff]
      exact ⟨a + (yOf s - xOf s), b + (yOf s - xOf s), by
        dsimp only [translateSeg]
        rw [hs_eq]
        exact image_add_segment _ a b⟩
    have hcomm' : (⋂ s' ∈ translateSeg '' bucket y, s').Nonempty := by
      refine ⟨y, Set.mem_iInter.mpr fun s' ↦ Set.mem_iInter.mpr ?_⟩
      rintro ⟨s, hs, rfl⟩
      refine ⟨xOf s, (hxy_prop s hs.1).2.1, ?_⟩
      rw [hs.2]
      abel_nf
    rw [← hinj.encard_image]
    exact exposed_segments_through_point_card_le (σ := σ / 2) (by linarith) (by linarith)
      (translateSeg '' bucket y) hseg' hexp' hcomm'
  -- Union bound over `y ∈ T`
  have hℒ_le_sum : ℒ.encard ≤ ∑ y ∈ T, (bucket y).encard :=
    (Set.encard_le_encard hℒ_sub).trans (encard_biUnion_finset_le T bucket)
  have hsum_le : ∑ y ∈ T, (bucket y).encard ≤
      ((T.card * ⌈((24 : ℝ) ^ d * 12) / (σ / 2) ^ (d + 2)⌉₊ : ℕ) : ℕ∞) := by
    calc ∑ y ∈ T, (bucket y).encard
        ≤ ∑ _y ∈ T, ((⌈((24 : ℝ) ^ d * 12) / (σ / 2) ^ (d + 2)⌉₊ : ℕ) : ℕ∞) :=
          Finset.sum_le_sum hbucket_le
      _ = ((T.card * ⌈((24 : ℝ) ^ d * 12) / (σ / 2) ^ (d + 2)⌉₊ : ℕ) : ℕ∞) := by simp
  refine (hℒ_le_sum.trans hsum_le).trans ?_
  have hnat : T.card * ⌈((24 : ℝ) ^ d * 12) / (σ / 2) ^ (d + 2)⌉₊ ≤
      ⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊ := by
    let A : ℝ := ((24 : ℝ) ^ d * 12) / (σ / 2) ^ (d + 2)
    have hA_ge1 : 1 ≤ A := by
      dsimp only [A]
      rw [one_le_div (by positivity)]
      have h1 : (σ / 2) ^ (d + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : (1 : ℝ) ≤ (24 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    have hceil_le : (⌈A⌉₊ : ℝ) ≤ 2 * A := by
      linarith [Nat.ceil_lt_add_one (a := A) (by linarith)]
    have hprod : ((T.card * ⌈A⌉₊ : ℕ) : ℝ) ≤ ((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2) := by
      push_cast
      calc (T.card : ℝ) * (⌈A⌉₊ : ℝ) ≤ (12 / σ) ^ d * (2 * A) :=
            mul_le_mul hTcard_le hceil_le (Nat.cast_nonneg _) (by positivity)
        _ = ((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2) := by
            dsimp only [A]
            have h2d : 2 * d + 2 = d + (d + 2) := by omega
            have h576 : (576 : ℝ) ^ d = (12 : ℝ) ^ d * (24 : ℝ) ^ d * (2 : ℝ) ^ d := by
              rw [← mul_pow, ← mul_pow]; norm_num
            rw [h2d, h576, div_pow, div_pow, pow_add, pow_add]
            field_simp
            ring
    have hle_nat : T.card * ⌈A⌉₊ ≤ ⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊ := by
      exact_mod_cast hprod.trans (Nat.le_ceil _)
    exact hle_nat
  exact_mod_cast hnat

/-- **Lemma 3.7** (`main.tex:1862-1872`): for `σ ∈ (0, 1)`, any `σ`-exposed set `ℒ` of line
segments in `ℝ^d` has density at most `⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊`. -/
theorem exposed_segments_density_le {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ℒ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (hseg : ∀ s ∈ ℒ, IsSegment s)
    (hexp : IsExposed σ ℒ) :
    density ℒ ≤ (⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊ : ℕ) := by
  rw [density_le_iff]
  intro c r hr
  let ℒ' : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {s ∈ ℒ | (s ∩ Metric.closedBall c r).Nonempty ∧ 2 * r ≤ Metric.diam s}
  exact exposed_large_segments_intersecting_ball_card_le hσ0 hσ1 hr c ℒ'
    (fun s hs ↦ hseg s hs.1)
    (isExposed_iff.mpr fun s₁ hs₁ s₂ hs₂ hne ↦
      (isExposed_iff.mp hexp) s₁ hs₁.1 s₂ hs₂.1 hne)
    (fun s hs ↦ hs.2.1)
    (fun s hs ↦ by linarith [hs.2.2])

end Lemmas35to37

/-! ### Part 3: Lemma 3.8 (`(σ, k)`-Exposed Density) and Corollary 3.9 -/

section Lemma38AndCor39

/-- **Lemma 3.8** (`main.tex:1879-1899`): if every `σ`-exposed subset `𝒰 ⊆ 𝒱` has density at
most `ρ`, and `𝒱` is `(σ, k)`-exposed, then `density 𝒱 ≤ (2 * k + 1) * ρ`. -/
theorem k_exposed_density_le {E : Type*} [NormedAddCommGroup E] {σ : ℝ} {k : ℕ} {ρ : ℕ∞}
    (𝒱 : Set (Set E))
    (hsub : ∀ 𝒰 ⊆ 𝒱, IsExposed σ 𝒰 → density 𝒰 ≤ ρ)
    (hkexp : IsKExposed σ k 𝒱) :
    density 𝒱 ≤ (2 * k + 1 : ℕ) * ρ := by
  classical
  rw [density_le_iff]
  intro c r hr
  let S : Set (Set E) := {s ∈ 𝒱 | (s ∩ Metric.closedBall c r).Nonempty ∧ 2 * r ≤ Metric.diam s}
  cases hρ : ρ with
  | top =>
    have hpos : ((2 * k + 1 : ℕ) : ℕ∞) ≠ 0 := by norm_cast
    rw [ENat.mul_top hpos]
    exact le_top
  | coe m =>
    -- Show every finite subset `F ⊆ S` has `F.card ≤ (2 * k + 1) * m`
    have hfin_bound : ∀ F : Finset (Set E), (F : Set (Set E)) ⊆ S → F.card ≤ (2 * k + 1) * m := by
      intro F hFS
      -- Define the shadowing conflict graph `G` on `F`
      let G : SimpleGraph F :=
        { Adj := fun u v ↦ u ≠ v ∧ (Shadows σ u.1 v.1 ∨ Shadows σ v.1 u.1)
          symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
      -- Show `G` is `(2 * k)`-subgraph-degenerate (`main.tex:1891-1895`)
      have hdeg : G.IsSubgraphDegenerate (2 * k) := by
        rw [SimpleGraph.isSubgraphDegenerate_iff]
        intro A _ hAne
        let Af : Finset F := A.toFinset
        have hAf_ne : Af.Nonempty := by
          obtain ⟨x, hx⟩ := hAne
          exact ⟨x, Set.mem_toFinset.mpr hx⟩
        -- For each `y ∈ Af`, at most `k` elements of `Af` shadow `y`
        have hin_le : ∀ y ∈ Af, (Af.filter (fun x ↦ x ≠ y ∧ Shadows σ x.1 y.1)).card ≤ k := by
          intro y _
          have hyV : y.1 ∈ 𝒱 := (hFS y.2).1
          have hk_y := (isKExposed_iff.mp hkexp) y.1 hyV
          let img : Finset (Set E) :=
            (Af.filter (fun x ↦ x ≠ y ∧ Shadows σ x.1 y.1)).map ⟨Subtype.val, Subtype.val_injective⟩
          have himg_sub : (img : Set (Set E)) ⊆ {g ∈ 𝒱 | g ≠ y.1 ∧ Shadows σ g y.1} := by
            intro g hg
            rw [Finset.mem_coe, Finset.mem_map] at hg
            obtain ⟨x, hx, rfl⟩ := hg
            obtain ⟨-, hxy, hsh⟩ := Finset.mem_filter.mp hx
            exact ⟨(hFS x.2).1, fun h ↦ hxy (Subtype.ext h), hsh⟩
          have hcard_enat : ((Af.filter (fun x ↦ x ≠ y ∧ Shadows σ x.1 y.1)).card : ℕ∞) ≤ k := by
            calc ((Af.filter (fun x ↦ x ≠ y ∧ Shadows σ x.1 y.1)).card : ℕ∞)
                = (img.card : ℕ∞) := by simp [img]
              _ = (img : Set (Set E)).encard := (Set.encard_coe_eq_coe_finsetCard img).symm
              _ ≤ ({g ∈ 𝒱 | g ≠ y.1 ∧ Shadows σ g y.1} : Set (Set E)).encard :=
                  Set.encard_le_encard himg_sub
              _ ≤ k := hk_y
          exact_mod_cast hcard_enat
        -- Double counting: `∑ u ∈ Af, deg_Af(u) ≤ 2 * k * Af.card`
        have hsum_deg : ∑ u ∈ Af, (Af.filter (fun v ↦ G.Adj u v)).card ≤ 2 * k * Af.card := by
          have hsplit : ∀ u ∈ Af, (Af.filter (fun v ↦ G.Adj u v)).card ≤
              (Af.filter (fun v ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card +
                (Af.filter (fun v ↦ v ≠ u ∧ Shadows σ v.1 u.1)).card := by
            intro u _
            have hsub' : Af.filter (fun v ↦ G.Adj u v) ⊆
                Af.filter (fun v ↦ u ≠ v ∧ Shadows σ u.1 v.1) ∪
                  Af.filter (fun v ↦ v ≠ u ∧ Shadows σ v.1 u.1) := by
              intro v hv
              obtain ⟨hvA, hne, hsh | hsh⟩ := Finset.mem_filter.mp hv
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvA, hne, hsh⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvA, hne.symm, hsh⟩)
            exact (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
          have hsym_sum :
              ∑ u ∈ Af, (Af.filter (fun v ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card =
                ∑ v ∈ Af, (Af.filter (fun u ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card := by
            have h1 : ∀ u ∈ Af,
                (Af.filter (fun v ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card =
                  ∑ v ∈ Af, (if u ≠ v ∧ Shadows σ u.1 v.1 then 1 else 0) := fun u _ ↦ by
              rw [← Finset.card_filter]
            have h2 : ∀ v ∈ Af,
                (Af.filter (fun u ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card =
                  ∑ u ∈ Af, (if u ≠ v ∧ Shadows σ u.1 v.1 then 1 else 0) := fun v _ ↦ by
              rw [← Finset.card_filter]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            exact Finset.sum_congr rfl (fun v hv ↦ (h2 v hv).symm)
          have hin_sum :
              ∑ v ∈ Af, (Af.filter (fun u ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card ≤ k * Af.card := by
            calc ∑ v ∈ Af, (Af.filter (fun u ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card
                ≤ ∑ _v ∈ Af, k := Finset.sum_le_sum hin_le
              _ = Af.card * k := by simp
              _ = k * Af.card := mul_comm _ _
          calc ∑ u ∈ Af, (Af.filter (fun v ↦ G.Adj u v)).card
              ≤ ∑ u ∈ Af, ((Af.filter (fun v ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card +
                  (Af.filter (fun v ↦ v ≠ u ∧ Shadows σ v.1 u.1)).card) :=
                Finset.sum_le_sum hsplit
            _ = (∑ u ∈ Af, (Af.filter (fun v ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card) +
                  ∑ u ∈ Af, (Af.filter (fun v ↦ v ≠ u ∧ Shadows σ v.1 u.1)).card :=
                Finset.sum_add_distrib
            _ = 2 * ∑ v ∈ Af, (Af.filter (fun u ↦ u ≠ v ∧ Shadows σ u.1 v.1)).card := by
                rw [hsym_sum]; ring
            _ ≤ 2 * (k * Af.card) := by omega
            _ = 2 * k * Af.card := by ring
        -- Pigeonhole: some `u ∈ Af` has `deg_Af u ≤ 2 * k`
        have hex_u : ∃ u ∈ Af, (Af.filter (fun v ↦ G.Adj u v)).card ≤ 2 * k := by
          by_contra hall
          push Not at hall
          have hgt : (2 * k + 1) * Af.card ≤ ∑ u ∈ Af, (Af.filter (fun v ↦ G.Adj u v)).card := by
            calc (2 * k + 1) * Af.card = Af.card * (2 * k + 1) := mul_comm _ _
              _ = ∑ _u ∈ Af, (2 * k + 1) := by simp
              _ ≤ ∑ u ∈ Af, (Af.filter (fun v ↦ G.Adj u v)).card :=
                  Finset.sum_le_sum (fun u hu ↦ by have := hall u hu; omega)
          have hpos : 0 < Af.card := Finset.card_pos.mpr hAf_ne
          nlinarith
        obtain ⟨u, huA, hudeg⟩ := hex_u
        refine ⟨u, Set.mem_toFinset.mp huA, ?_⟩
        have heq_nc : ({w ∈ A | G.Adj u w} : Set F).ncard =
            (Af.filter (fun v ↦ G.Adj u v)).card := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext w
          simp [Af]
        rw [heq_nc]
        exact hudeg
      -- Color `G` with `2 * k + 1` colors via `PaperLib.Combinatorics.SimpleGraph.Degeneracy`
      obtain ⟨col⟩ := hdeg.colorable_of_finite
      -- Partition `F` into color classes `C_j` (`j : Fin (2 * k + 1)`)
      let C (j : Fin (2 * k + 1)) : Finset (Set E) :=
        (Finset.univ.filter (fun u : F ↦ col u = j)).map ⟨Subtype.val, Subtype.val_injective⟩
      have hC_card : ∀ j : Fin (2 * k + 1), (C j).card ≤ m := by
        intro j
        have hC_subV : (C j : Set (Set E)) ⊆ 𝒱 := by
          intro s hs
          rw [Finset.mem_coe, Finset.mem_map] at hs
          obtain ⟨u, -, rfl⟩ := hs
          exact (hFS u.2).1
        have hC_exp : IsExposed σ (C j : Set (Set E)) := by
          rw [isExposed_iff]
          intro s₁ hs₁ s₂ hs₂ hne hsh
          rw [Finset.mem_coe, Finset.mem_map] at hs₁ hs₂
          obtain ⟨u₁, hu₁, rfl⟩ := hs₁
          obtain ⟨u₂, hu₂, rfl⟩ := hs₂
          have hcol1 : col u₁ = j := (Finset.mem_filter.mp hu₁).2
          have hcol2 : col u₂ = j := (Finset.mem_filter.mp hu₂).2
          have hadj : G.Adj u₁ u₂ := ⟨fun h ↦ hne (congrArg Subtype.val h), Or.inl hsh⟩
          exact col.valid hadj (hcol1.trans hcol2.symm)
        have hdens : density (C j : Set (Set E)) ≤ m := hρ ▸ hsub (C j : Set (Set E)) hC_subV hC_exp
        have hball := (density_le_iff.mp hdens) c r hr
        have hC_eq : {s ∈ (C j : Set (Set E)) |
            (s ∩ Metric.closedBall c r).Nonempty ∧ 2 * r ≤ Metric.diam s} =
            (C j : Set (Set E)) := by
          ext s
          simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro hs
          rw [Finset.mem_coe, Finset.mem_map] at hs
          obtain ⟨u, -, rfl⟩ := hs
          exact (hFS u.2).2
        rw [hC_eq, Set.encard_coe_eq_coe_finsetCard] at hball
        exact_mod_cast hball
      have hF_card_sum : F.card = ∑ j : Fin (2 * k + 1), (C j).card := by
        have h1 : F.card = (Finset.univ : Finset F).card := by simp
        rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun u : F ↦ col u)
          (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        simp [C]
      rw [hF_card_sum]
      calc ∑ j : Fin (2 * k + 1), (C j).card ≤ ∑ _j : Fin (2 * k + 1), m :=
            Finset.sum_le_sum (fun j _ ↦ hC_card j)
        _ = (2 * k + 1) * m := by simp
    -- Deduce `S.encard ≤ (2 * k + 1) * m` whether `S` is finite or infinite
    change S.encard ≤ _
    by_cases hSfin : S.Finite
    · let F : Finset (Set E) := hSfin.toFinset
      have hFeq : (F : Set (Set E)) = S := hSfin.coe_toFinset
      rw [← hFeq, Set.encard_coe_eq_coe_finsetCard]
      have hle := hfin_bound F hFeq.subset
      exact_mod_cast hle
    · exfalso
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hSfin ((2 * k + 1) * m + 1)
      have hle := hfin_bound F hFsub
      omega

/-- Disproof of the literal dimension-independent `O(k * σ^(-4))` bound of Corollary 3.9
(`main.tex:1901-1905`): in `ℝ^6`, for every constant `C > 0` and every `k : ℕ`, there exists
`σ ∈ (0, 1)` and a `σ`-exposed (hence `(σ, k)`-exposed) finite family `ℒ` of line segments whose
density strictly exceeds `⌈C * max k 1 / σ ^ 4⌉₊`. -/
theorem not_literal_k_exposed_segments_density_pow_four (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ (σ : ℝ) (ℒ : Set (Set (EuclideanSpace ℝ (Fin 6)))),
      0 < σ ∧ σ < 1 ∧
      (∀ s ∈ ℒ, IsSegment s) ∧
      IsKExposed σ k ℒ ∧
      (⌈C * max (k : ℝ) 1 / σ ^ 4⌉₊ : ℕ∞) < density ℒ := by
  let M : ℝ := C * max (k : ℝ) 1
  have hM_pos : 0 < M := mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let m : ℕ := ⌈(18 : ℝ) ^ 4 * M⌉₊ + 2
  have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let σ : ℝ := 1 / (18 * (m : ℝ))
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := by
    dsimp only [σ]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single (0 : Fin 6) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let center : (Fin 5 → Fin m) → EuclideanSpace ℝ (Fin 6) := fun a ↦
    WithLp.toLp 2 (fun i : Fin 6 ↦
      if h : i.1 = 0 then 0 else 3 * σ * (a ⟨i.1 - 1, by have := i.isLt; omega⟩ : ℝ))
  let segOf : (Fin 5 → Fin m) → Set (EuclideanSpace ℝ (Fin 6)) := fun a ↦
    segment ℝ (center a - e₀) (center a + e₀)
  let ℒ : Set (Set (EuclideanSpace ℝ (Fin 6))) := Set.range segOf
  have hdiam_seg : ∀ a, Metric.diam (segOf a) = 2 := by
    intro a
    dsimp only [segOf]
    rw [diam_segment_eq, dist_eq_norm]
    have hsub : (center a - e₀) - (center a + e₀) = (-2 : ℝ) • e₀ := by
      rw [neg_smul, two_smul]; abel
    rw [hsub, norm_smul, he₀_norm, mul_one]
    norm_num
  have hcenter_mem_seg : ∀ a, center a ∈ segOf a := by
    intro a
    dsimp only [segOf]
    rw [segment_eq_image']
    refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    have hsub : (center a + e₀) - (center a - e₀) = (2 : ℝ) • e₀ := by
      rw [two_smul]; abel
    rw [hsub, smul_smul]
    norm_num
  have hcenter_norm : ∀ a, ‖center a‖ ≤ 1 := by
    intro a
    have hsq : ‖center a‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin 6, ‖(center a) i‖ ^ 2 ≤ 1 / 36 := by
        intro i
        dsimp only [center]
        by_cases h0 : i.1 = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte, Real.norm_eq_abs, sq_abs]
          have ha_lt : ((a ⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin m) : ℝ) < (m : ℝ) := by
            exact_mod_cast (a ⟨i.1 - 1, by have := i.isLt; omega⟩).isLt
          have hval : 3 * σ * (a ⟨i.1 - 1, by have := i.isLt; omega⟩ : ℝ) ≤ 1 / 6 := by
            dsimp only [σ]
            have h1 : 3 * (1 / (18 * (m : ℝ))) * (a ⟨i.1 - 1, by have := i.isLt; omega⟩ : ℝ) ≤
                3 * (1 / (18 * (m : ℝ))) * (m : ℝ) := by nlinarith
            have h2 : 3 * (1 / (18 * (m : ℝ))) * (m : ℝ) = 1 / 6 := by field_simp; ring
            linarith
          have hnn : 0 ≤ 3 * σ * (a ⟨i.1 - 1, by have := i.isLt; omega⟩ : ℝ) := by positivity
          nlinarith
      calc ∑ i : Fin 6, ‖(center a) i‖ ^ 2 ≤ ∑ _i : Fin 6, (1 / 36 : ℝ) :=
            Finset.sum_le_sum (fun i _ ↦ hcoord i)
        _ = 6 * (1 / 36 : ℝ) := by simp
        _ ≤ 1 := by norm_num
    nlinarith [norm_nonneg (center a)]
  -- Distinct indices `a ≠ b` give segments at pointwise distance `≥ 3 * σ > 2 * σ`
  have hsep_dist : ∀ a b : Fin 5 → Fin m, a ≠ b →
      ∀ q ∈ segOf a, ∀ u ∈ segOf b, 3 * σ ≤ dist q u := by
    intro a b hab q hq u hu
    have hex_i : ∃ j : Fin 5, a j ≠ b j := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨j, hj⟩ := hex_i
    let idx : Fin 6 := ⟨j.1 + 1, by have := j.isLt; omega⟩
    have hidx_ne : idx.1 ≠ 0 := by dsimp only [idx]; omega
    have he₀_idx : e₀ idx = 0 := by
      dsimp only [e₀]
      rw [PiLp.single_eq_of_ne]
      intro h
      have := congrArg Fin.val h
      dsimp only [idx] at this
      omega
    have hcoord_seg : ∀ (c : Fin 5 → Fin m) (z : EuclideanSpace ℝ (Fin 6)),
        z ∈ segOf c → z idx = 3 * σ * (c j : ℝ) := by
      intro c z hz
      dsimp only [segOf] at hz
      rw [segment_eq_image'] at hz
      obtain ⟨t, -, rfl⟩ := hz
      dsimp only
      have hsub : (center c + e₀) - (center c - e₀) = (2 : ℝ) • e₀ := by
        rw [two_smul]; abel
      rw [hsub, smul_smul]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_idx,
        mul_zero, sub_zero, add_zero]
      dsimp only [center]
      simp only [hidx_ne, ↓reduceDIte]
      congr 2
    have hq_idx := hcoord_seg a q hq
    have hu_idx := hcoord_seg b u hu
    have hdiff_ge1 : (1 : ℝ) ≤ |(a j : ℝ) - (b j : ℝ)| := by
      have hne_nat : (a j).1 ≠ (b j).1 := fun h ↦ hj (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hle : ((a j).1 : ℝ) + 1 ≤ ((b j).1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hle : ((b j).1 : ℝ) + 1 ≤ ((a j).1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hcoord_le : |q idx - u idx| ≤ dist q u := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q - u) idx
    have h3σ_pos : 0 < 3 * σ := mul_pos (by norm_num) hσ0
    calc 3 * σ ≤ 3 * σ * |(a j : ℝ) - (b j : ℝ)| := by nlinarith
      _ = |3 * σ * (a j : ℝ) - 3 * σ * (b j : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos h3σ_pos]
      _ = |q idx - u idx| := by rw [hq_idx, hu_idx]
      _ ≤ dist q u := hcoord_le
  have hseg_inj : Function.Injective segOf := by
    intro a b hEq
    by_contra hne
    have h3 := hsep_dist a b hne (center a) (hcenter_mem_seg a)
      (center a) (hEq ▸ hcenter_mem_seg a)
    rw [dist_self] at h3
    linarith
  have hexp_ℒ : IsExposed σ ℒ := by
    rw [isExposed_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hsh
    have hab : a ≠ b := fun h ↦ hne (congrArg segOf h)
    obtain ⟨u, hu, hdist⟩ := (shadows_iff.mp hsh) (center b) (hcenter_mem_seg b)
    rw [hdiam_seg b] at hdist
    have h3 := hsep_dist b a hab.symm (center b) (hcenter_mem_seg b) u hu
    linarith
  have hkexp_ℒ : IsKExposed σ k ℒ := by
    have h0 : IsKExposed σ 0 ℒ := isKExposed_zero_iff.mpr hexp_ℒ
    rw [isKExposed_iff] at h0 ⊢
    intro f hf
    exact (h0 f hf).trans (by exact_mod_cast Nat.zero_le k)
  refine ⟨σ, ℒ, hσ0, hσ1, ?_, hkexp_ℒ, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact isSegment_iff.mpr ⟨center a - e₀, center a + e₀, rfl⟩
  · -- Show `density ℒ ≥ m ^ 5 > ⌈M / σ ^ 4⌉₊`
    have hball_eq :
        {s ∈ ℒ | (s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1).Nonempty ∧
          2 * 1 ≤ Metric.diam s} = ℒ := by
      ext s
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      rintro ⟨a, rfl⟩
      refine ⟨⟨center a, hcenter_mem_seg a, ?_⟩, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        exact hcenter_norm a
      · rw [hdiam_seg a]
        norm_num
    have hdens_ge : ((m ^ 5 : ℕ) : ℕ∞) ≤ density ℒ := by
      have hle : ({s ∈ ℒ | (s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1).Nonempty ∧
          2 * 1 ≤ Metric.diam s} : Set (Set (EuclideanSpace ℝ (Fin 6)))).encard ≤ density ℒ :=
        (density_le_iff.mp le_rfl) (0 : EuclideanSpace ℝ (Fin 6)) 1 zero_le_one
      rw [hball_eq] at hle
      have hcard_ℒ : ℒ.encard = ((m ^ 5 : ℕ) : ℕ∞) := by
        dsimp only [ℒ]
        rw [← Set.image_univ, hseg_inj.injOn.encard_image, Set.encard_univ,
          ENat.card_eq_coe_fintype_card]
        simp
      rwa [hcard_ℒ] at hle
    have hstrict : ⌈C * max (k : ℝ) 1 / σ ^ 4⌉₊ < m ^ 5 := by
      have hceil_lt : (⌈M / σ ^ 4⌉₊ : ℝ) < M / σ ^ 4 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hM_eq : M / σ ^ 4 = ((18 : ℝ) ^ 4 * M) * (m : ℝ) ^ 4 := by
        dsimp only [σ]
        field_simp
      have hm_gt : (18 : ℝ) ^ 4 * M + 1 < (m : ℝ) := by
        have h1 : (18 : ℝ) ^ 4 * M ≤ (⌈(18 : ℝ) ^ 4 * M⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (m : ℝ) = (⌈(18 : ℝ) ^ 4 * M⌉₊ : ℝ) + 2 := by dsimp only [m]; push_cast; ring
        linarith
      have hm4_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
      have hreal : (⌈M / σ ^ 4⌉₊ : ℝ) < ((m ^ 5 : ℕ) : ℝ) := by
        push_cast
        have hpow5 : (m : ℝ) ^ 5 = (m : ℝ) * (m : ℝ) ^ 4 := by ring
        rw [hpow5]
        nlinarith
      have hnat_lt : ⌈M / σ ^ 4⌉₊ < m ^ 5 := by exact_mod_cast hreal
      exact hnat_lt
    exact lt_of_lt_of_le (by exact_mod_cast hstrict) hdens_ge

/-- **Repaired Corollary 3.9** (`main.tex:1901-1905`): for `σ ∈ (0, 1)` and `k : ℕ`, any
`(σ, k)`-exposed set `ℒ` of line segments in `ℝ^d` has density at most
`(2 * k + 1) * ⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊`. -/
theorem k_exposed_segments_density_le {d : ℕ} {σ : ℝ} {k : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ℒ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (hseg : ∀ s ∈ ℒ, IsSegment s)
    (hkexp : IsKExposed σ k ℒ) :
    density ℒ ≤ ((2 * k + 1) * ⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊ : ℕ) := by
  have h := k_exposed_density_le (σ := σ) (k := k)
    (ρ := (⌈((576 : ℝ) ^ d * 96) / σ ^ (2 * d + 2)⌉₊ : ℕ)) ℒ
    (fun 𝒰 h𝒰 hexp ↦ exposed_segments_density_le hσ0 hσ1 𝒰 (fun s hs ↦ hseg s (h𝒰 hs)) hexp)
    hkexp
  simpa only [Nat.cast_mul] using h

/-- Non-vacuity witness for Section 3 (`Lemmas 3.5–3.8` and `Corollary 3.9`): two orthogonal
length-2 segments through the origin in `ℝ^2` form a nontrivial (`encard = 2`) `(1/4)`-exposed
family of segments through a common point with density at least `2`. -/
theorem exposed_segments_nonvacuous_R2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let s₀ : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ (-e₀) e₀
    let s₁ : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ (-e₁) e₁
    let ℒ : Set (Set (EuclideanSpace ℝ (Fin 2))) := {s₀, s₁}
    s₀ ≠ s₁ ∧ ℒ.encard = 2 ∧
      (∀ s ∈ ℒ, IsSegment s) ∧
      IsExposed (1 / 4) ℒ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ s ∈ ℒ, s := by
  intro e₀ e₁ s₀ s₁ ℒ
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have h0_s₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ s₀ := by
    dsimp only [s₀]
    rw [segment_eq_image']
    refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    have : e₀ - (-e₀) = (2 : ℝ) • e₀ := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have h0_s₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ s₁ := by
    dsimp only [s₁]
    rw [segment_eq_image']
    refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    have : e₁ - (-e₁) = (2 : ℝ) • e₁ := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hdiam₀ : Metric.diam s₀ = 2 := by
    dsimp only [s₀]
    rw [diam_segment_eq, dist_eq_norm]
    have : -e₀ - e₀ = (-2 : ℝ) • e₀ := by rw [neg_smul, two_smul]; abel
    rw [this, norm_smul, he₀_norm, mul_one]; norm_num
  have hdiam₁ : Metric.diam s₁ = 2 := by
    dsimp only [s₁]
    rw [diam_segment_eq, dist_eq_norm]
    have : -e₁ - e₁ = (-2 : ℝ) • e₁ := by rw [neg_smul, two_smul]; abel
    rw [this, norm_smul, he₁_norm, mul_one]; norm_num
  have hnot_sh01 : ¬ Shadows (1 / 4) s₀ s₁ := by
    intro hsh
    obtain ⟨u, hu, hdist⟩ := (shadows_iff.mp hsh) e₁ (right_mem_segment ℝ (-e₁) e₁)
    rw [hdiam₁] at hdist
    dsimp only [s₀] at hu
    rw [segment_eq_image'] at hu
    obtain ⟨t, -, rfl⟩ := hu
    have hu1 : (-e₀ + t • (e₀ - -e₀)) (1 : Fin 2) = 0 := by simp [e₀]
    have hcoord : |e₁ (1 : Fin 2) - (-e₀ + t • (e₀ - -e₀)) (1 : Fin 2)| ≤
        dist e₁ (-e₀ + t • (e₀ - -e₀)) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e₁ - (-e₀ + t • (e₀ - -e₀))) (1 : Fin 2)
    have he₁1 : e₁ (1 : Fin 2) = 1 := by simp [e₁]
    rw [he₁1, hu1] at hcoord
    norm_num at hcoord hdist
    linarith
  have hnot_sh10 : ¬ Shadows (1 / 4) s₁ s₀ := by
    intro hsh
    obtain ⟨u, hu, hdist⟩ := (shadows_iff.mp hsh) e₀ (right_mem_segment ℝ (-e₀) e₀)
    rw [hdiam₀] at hdist
    dsimp only [s₁] at hu
    rw [segment_eq_image'] at hu
    obtain ⟨t, -, rfl⟩ := hu
    have hu0 : (-e₁ + t • (e₁ - -e₁)) (0 : Fin 2) = 0 := by simp [e₁]
    have hcoord : |e₀ (0 : Fin 2) - (-e₁ + t • (e₁ - -e₁)) (0 : Fin 2)| ≤
        dist e₀ (-e₁ + t • (e₁ - -e₁)) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e₀ - (-e₁ + t • (e₁ - -e₁))) (0 : Fin 2)
    have he₀0 : e₀ (0 : Fin 2) = 1 := by simp [e₀]
    rw [he₀0, hu0] at hcoord
    norm_num at hcoord hdist
    linarith
  have hne : s₀ ≠ s₁ := fun h ↦ hnot_sh01 (h ▸ containing_sets_shadow (by norm_num) subset_rfl)
  refine ⟨hne, by simp [ℒ, Set.encard_pair hne], ?_, ?_, ?_⟩
  · rintro s (rfl | rfl)
    · exact isSegment_iff.mpr ⟨-e₀, e₀, rfl⟩
    · exact isSegment_iff.mpr ⟨-e₁, e₁, rfl⟩
  · rw [isExposed_iff]
    rintro f (rfl | rfl) g (rfl | rfl) hfg
    · exact absurd rfl hfg
    · exact hnot_sh01
    · exact hnot_sh10
    · exact absurd rfl hfg
  · exact Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun hs ↦ by
      rcases hs with rfl | rfl
      · exact h0_s₀
      · exact h0_s₁

end Lemma38AndCor39

end Papers.arxiv_1603_03098
