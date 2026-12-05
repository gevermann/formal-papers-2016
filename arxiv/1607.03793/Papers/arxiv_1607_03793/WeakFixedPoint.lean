module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, "Emergence of the giant
   weak-component in directed random graphs with arbitrary degree distributions",
   arXiv:1607.03793, https://arxiv.org/abs/1607.03793v1, DOI:
   https://doi.org/10.1103/PhysRevE.94.012315. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_03793.WeakComponent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Fixed-Point Equations and Subcritical Left-Derivatives of Weak-Component PGFs

Formalization under standard Lean axioms of the two-type branching-process fixed-point
system (`GWC.tex`, lines 123-202, `eq:Win`, `eq:Wout`, `eq:W`, `eq:derW`, and `eq:new`
with the repaired sign `-A`) of Ivan Kryven, *Emergence of the giant weak-component in
directed random graphs with arbitrary degree distributions* (`arXiv:1607.03793v1`,
Physical Review E 94, 012315, 2016).

## Main declarations

- `Papers.arxiv_1607_03793.weakOutPGFDepth_mono_depth`, `weakInPGFDepth_mono_depth`,
  `weakOutPGF_mem_Icc`, `weakInPGF_mem_Icc`, `weakPGF_mem_Icc`, `giantWeakFraction_mem_Icc`,
  `weakOutPGF_fixedPoint`, `weakInPGF_fixedPoint`, `weakPGF_one_eq_one_iff`,
  `giantWeakFraction_pos_iff_lt_one`, `weakOutPGF_le_of_preFixedPoint`,
  `weakInPGF_le_of_preFixedPoint`: fixed-point equations and minimal pre-fixed point.
- `Papers.arxiv_1607_03793.weakOutPGF_mono_z`, `weakInPGF_mono_z`, `weakPGF_mono_z`,
  `tendsto_weakOutPGF_nhdsLT_one`, `tendsto_weakInPGF_nhdsLT_one`: monotonicity and
  left-continuity at `z = 1`.
- `Papers.arxiv_1607_03793.bivariatePGFSlopeFst`, `bivariatePGFSlopeSnd`,
  `one_sub_bivariatePGF_eq`, `tendsto_bivariatePGFSlopeFst`, `tendsto_bivariatePGFSlopeSnd`,
  `weakOutPGF_one_eq_one_of_branchingSpectralRadius_lt_one`,
  `weakInPGF_one_eq_one_of_branchingSpectralRadius_lt_one`,
  `hasDerivWithinAt_weakOutPGF_one`, `hasDerivWithinAt_weakInPGF_one`,
  `hasDerivWithinAt_weakPGF_one`: subcritical survival extinction and repaired
  left-derivatives `N₁ / (-A)`, `N₂ / (-A)`, and `1 + μ (N₁ + N₂) / (-A)` at `z = 1`.
-/

public section

namespace Papers.arxiv_1607_03793

open Filter Topology
open scoped ENNReal NNReal

/-! ### Finite-Depth Monotonicity, Fixed-Point Equations, and Pre-Fixed Points -/

private lemma biasedPGF_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    outBiasedPGF u x y ∈ Set.Icc (0 : ℝ) 1 ∧ inBiasedPGF u x y ∈ Set.Icc (0 : ℝ) 1 := by
  have ⟨h₁₀, h₀₁, _⟩ := isEdgeBalanced_iff.mp hbal
  have hpi : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  have hpo : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  rw [outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpo, inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpi]
  exact ⟨⟨bivariatePGF_nonneg _ hx.1 hy.1, bivariatePGF_le_one _ hx hy⟩,
    ⟨bivariatePGF_nonneg _ hx.1 hy.1, bivariatePGF_le_one _ hx hy⟩⟩

private lemma biasedPGF_mono {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    outBiasedPGF u x₁ y₁ ≤ outBiasedPGF u x₂ y₂ ∧
      inBiasedPGF u x₁ y₁ ≤ inBiasedPGF u x₂ y₂ := by
  have ⟨h₁₀, h₀₁, _⟩ := isEdgeBalanced_iff.mp hbal
  have hpi : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  have hpo : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  simp_rw [outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpo, inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpi]
  exact ⟨bivariatePGF_mono _ hx₁ hx hx₂ hy₁ hy hy₂, bivariatePGF_mono _ hx₁ hx hx₂ hy₁ hy hy₂⟩

private lemma weakPGFDepth_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    weakOutPGFDepth u d z ∈ Set.Icc (0 : ℝ) 1 ∧ weakInPGFDepth u d z ∈ Set.Icc (0 : ℝ) 1 := by
  induction d with
  | zero => simp [weakOutPGFDepth_zero, weakInPGFDepth_zero]
  | succ d ih =>
    have hb := biasedPGF_mem_Icc hbal hpos ih.1 ih.2
    rw [weakOutPGFDepth_succ, weakInPGFDepth_succ]
    exact ⟨⟨mul_nonneg hz.1 hb.1.1, (mul_le_of_le_one_right hz.1 hb.1.2).trans hz.2⟩,
      ⟨mul_nonneg hz.1 hb.2.1, (mul_le_of_le_one_right hz.1 hb.2.2).trans hz.2⟩⟩

/-- Finite-depth out-component generating function values lie in `[0, 1]` for `z ∈ [0, 1]`. -/
theorem weakOutPGFDepth_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    weakOutPGFDepth u d z ∈ Set.Icc (0 : ℝ) 1 := (weakPGFDepth_mem_Icc hbal hpos hz d).1

/-- Finite-depth in-component generating function values lie in `[0, 1]` for `z ∈ [0, 1]`. -/
theorem weakInPGFDepth_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    weakInPGFDepth u d z ∈ Set.Icc (0 : ℝ) 1 := (weakPGFDepth_mem_Icc hbal hpos hz d).2

private lemma weakPGFDepth_le_succ {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    weakOutPGFDepth u d z ≤ weakOutPGFDepth u (d + 1) z ∧
      weakInPGFDepth u d z ≤ weakInPGFDepth u (d + 1) z := by
  induction d with
  | zero =>
    rw [weakOutPGFDepth_zero, weakInPGFDepth_zero]
    exact ⟨(weakOutPGFDepth_mem_Icc hbal hpos hz 1).1, (weakInPGFDepth_mem_Icc hbal hpos hz 1).1⟩
  | succ d ih =>
    have hm := weakPGFDepth_mem_Icc hbal hpos hz d
    have hm' := weakPGFDepth_mem_Icc hbal hpos hz (d + 1)
    have hb := biasedPGF_mono hbal hpos hm.1.1 ih.1 hm'.1.2 hm.2.1 ih.2 hm'.2.2
    exact ⟨by rw [weakOutPGFDepth_succ, weakOutPGFDepth_succ]
              exact mul_le_mul_of_nonneg_left hb.1 hz.1,
      by rw [weakInPGFDepth_succ, weakInPGFDepth_succ]
         exact mul_le_mul_of_nonneg_left hb.2 hz.1⟩

/-- Monotonicity in depth `d` of `weakOutPGFDepth u d z` for `z ∈ [0, 1]`. -/
theorem weakOutPGFDepth_mono_depth {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun d ↦ weakOutPGFDepth u d z) :=
  monotone_nat_of_le_succ fun d ↦ (weakPGFDepth_le_succ hbal hpos hz d).1

/-- Monotonicity in depth `d` of `weakInPGFDepth u d z` for `z ∈ [0, 1]`. -/
theorem weakInPGFDepth_mono_depth {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun d ↦ weakInPGFDepth u d z) :=
  monotone_nat_of_le_succ fun d ↦ (weakPGFDepth_le_succ hbal hpos hz d).2

private lemma ciSup_mem_Icc {f : ℕ → ℝ} (hf : ∀ d, f d ∈ Set.Icc (0 : ℝ) 1) :
    (⨆ d, f d) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_trans (hf 0).1 (le_ciSup ⟨1, by rintro _ ⟨d, rfl⟩; exact (hf d).2⟩ 0),
    ciSup_le fun d ↦ (hf d).2⟩

/-- Values of `W_out(z)` lie in `[0, 1]` for `z ∈ [0, 1]`. -/
theorem weakOutPGF_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    weakOutPGF u z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weakOutPGF_apply]; exact ciSup_mem_Icc (weakOutPGFDepth_mem_Icc hbal hpos hz)

/-- Values of `W_in(z)` lie in `[0, 1]` for `z ∈ [0, 1]`. -/
theorem weakInPGF_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    weakInPGF u z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weakInPGF_apply]; exact ciSup_mem_Icc (weakInPGFDepth_mem_Icc hbal hpos hz)

/-- Values of `W(z)` lie in `[0, 1]` for `z ∈ [0, 1]`. -/
theorem weakPGF_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    weakPGF u z ∈ Set.Icc (0 : ℝ) 1 := by
  have hx := weakOutPGF_mem_Icc hbal hpos hz
  have hy := weakInPGF_mem_Icc hbal hpos hz
  rw [weakPGF_apply]
  exact ⟨mul_nonneg hz.1 (bivariatePGF_nonneg u hx.1 hy.1),
    (mul_le_of_le_one_right hz.1 (bivariatePGF_le_one u hx hy)).trans hz.2⟩

/-- The giant weak-component fraction lies in `[0, 1]`. -/
theorem giantWeakFraction_mem_Icc {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) : giantWeakFraction u ∈ Set.Icc (0 : ℝ) 1 := by
  have hw := weakPGF_mem_Icc hbal hpos ⟨zero_le_one, le_rfl⟩
  rw [giantWeakFraction_def]; exact ⟨sub_nonneg.mpr hw.2, sub_le_self 1 hw.1⟩

/-- Convergence of finite-depth truncations `weakOutPGFDepth u d z → weakOutPGF u z`. -/
theorem tendsto_weakOutPGFDepth {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun d ↦ weakOutPGFDepth u d z) atTop (𝓝 (weakOutPGF u z)) := by
  rw [weakOutPGF_apply]
  exact tendsto_atTop_ciSup (weakOutPGFDepth_mono_depth hbal hpos hz)
    ⟨1, by rintro _ ⟨d, rfl⟩; exact (weakOutPGFDepth_mem_Icc hbal hpos hz d).2⟩

/-- Convergence of finite-depth truncations `weakInPGFDepth u d z → weakInPGF u z`. -/
theorem tendsto_weakInPGFDepth {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun d ↦ weakInPGFDepth u d z) atTop (𝓝 (weakInPGF u z)) := by
  rw [weakInPGF_apply]
  exact tendsto_atTop_ciSup (weakInPGFDepth_mono_depth hbal hpos hz)
    ⟨1, by rintro _ ⟨d, rfl⟩; exact (weakInPGFDepth_mem_Icc hbal hpos hz d).2⟩

private lemma tendsto_bivariate_depth {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (v : PMF (ℕ × ℕ)) :
    Tendsto (fun d ↦ z * bivariatePGF v (weakOutPGFDepth u d z) (weakInPGFDepth u d z))
      atTop (𝓝 (z * bivariatePGF v (weakOutPGF u z) (weakInPGF u z))) :=
  tendsto_const_nhds.mul (tendsto_bivariatePGF v (tendsto_weakOutPGFDepth hbal hpos hz)
    (tendsto_weakInPGFDepth hbal hpos hz)
    (Eventually.of_forall fun d ↦ abs_le.mpr
      ⟨by linarith [(weakOutPGFDepth_mem_Icc hbal hpos hz d).1],
       (weakOutPGFDepth_mem_Icc hbal hpos hz d).2⟩)
    (Eventually.of_forall fun d ↦ abs_le.mpr
      ⟨by linarith [(weakInPGFDepth_mem_Icc hbal hpos hz d).1],
       (weakInPGFDepth_mem_Icc hbal hpos hz d).2⟩))

/-- Fixed-point equation `W_out(z) = z U_out(W_out(z), W_in(z))` on `[0, 1]` (`eq:Wout`). -/
theorem weakOutPGF_fixedPoint {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    weakOutPGF u z = z * outBiasedPGF u (weakOutPGF u z) (weakInPGF u z) := by
  have h₀₁ := (isEdgeBalanced_iff.mp hbal).2.1
  have hpos' : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  rw [outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpos']
  refine tendsto_nhds_unique ((tendsto_weakOutPGFDepth hbal hpos hz).comp (tendsto_add_atTop_nat 1))
    ((tendsto_bivariate_depth hbal hpos hz (excessOutDegreePMF u h₀₁ hpos')).congr fun d ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [weakOutPGFDepth_succ, outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpos']

/-- Fixed-point equation `W_in(z) = z U_in(W_out(z), W_in(z))` on `[0, 1]` (`eq:Win`). -/
theorem weakInPGF_fixedPoint {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    weakInPGF u z = z * inBiasedPGF u (weakOutPGF u z) (weakInPGF u z) := by
  have h₁₀ := (isEdgeBalanced_iff.mp hbal).1
  have hpos' : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  rw [inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpos']
  refine tendsto_nhds_unique ((tendsto_weakInPGFDepth hbal hpos hz).comp (tendsto_add_atTop_nat 1))
    ((tendsto_bivariate_depth hbal hpos hz (excessInDegreePMF u h₁₀ hpos')).congr fun d ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [weakInPGFDepth_succ, inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpos']

/-- `W(1) = 1` if and only if both `W_out(1) = 1` and `W_in(1) = 1`. -/
theorem weakPGF_one_eq_one_iff {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) :
    weakPGF u 1 = 1 ↔ weakOutPGF u 1 = 1 ∧ weakInPGF u 1 = 1 := by
  have h10 : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  have h01 : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  rw [weakPGF_apply, one_mul]
  exact bivariatePGF_eq_one_iff h10 h01
    (weakOutPGF_mem_Icc hbal hpos ⟨zero_le_one, le_rfl⟩)
    (weakInPGF_mem_Icc hbal hpos ⟨zero_le_one, le_rfl⟩)

/-- A giant weak component exists (`1 - W(1) > 0`) iff `W_out(1) < 1` or `W_in(1) < 1`. -/
theorem giantWeakFraction_pos_iff_lt_one {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) :
    0 < giantWeakFraction u ↔ weakOutPGF u 1 < 1 ∨ weakInPGF u 1 < 1 := by
  have hw := weakPGF_mem_Icc hbal hpos ⟨zero_le_one, le_rfl⟩
  have hx := weakOutPGF_mem_Icc hbal hpos ⟨zero_le_one, le_rfl⟩
  have hy := weakInPGF_mem_Icc hbal hpos ⟨zero_le_one, le_rfl⟩
  rw [giantWeakFraction_def, sub_pos]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ lt_of_le_of_ne hw.2 fun heq ↦ by
    have h1 := (weakPGF_one_eq_one_iff hbal hpos).mp heq; rcases hlt with h | h <;> linarith⟩
  by_contra hge; push Not at hge
  linarith [(weakPGF_one_eq_one_iff hbal hpos).mpr ⟨le_antisymm hx.2 hge.1, le_antisymm hy.2 hge.2⟩]

private lemma weakPGFDepth_le_of_preFixedPoint {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z x y : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hpre_out : z * outBiasedPGF u x y ≤ x) (hpre_in : z * inBiasedPGF u x y ≤ y) (d : ℕ) :
    weakOutPGFDepth u d z ≤ x ∧ weakInPGFDepth u d z ≤ y := by
  induction d with
  | zero => rw [weakOutPGFDepth_zero, weakInPGFDepth_zero]; exact ⟨hx.1, hy.1⟩
  | succ d ih =>
    have hm := weakPGFDepth_mem_Icc hbal hpos hz d
    have hb := biasedPGF_mono hbal hpos hm.1.1 ih.1 hx.2 hm.2.1 ih.2 hy.2
    rw [weakOutPGFDepth_succ, weakInPGFDepth_succ]
    exact ⟨le_trans (mul_le_mul_of_nonneg_left hb.1 hz.1) hpre_out,
      le_trans (mul_le_mul_of_nonneg_left hb.2 hz.1) hpre_in⟩

/-- `W_out(z)` is bounded above by every pre-fixed point in `[0, 1] × [0, 1]`. -/
theorem weakOutPGF_le_of_preFixedPoint {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z x y : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hpre_out : z * outBiasedPGF u x y ≤ x) (hpre_in : z * inBiasedPGF u x y ≤ y) :
    weakOutPGF u z ≤ x := by
  rw [weakOutPGF_apply]
  exact ciSup_le fun d ↦ (weakPGFDepth_le_of_preFixedPoint hbal hpos hz hx hy hpre_out hpre_in d).1

/-- `W_in(z)` is bounded above by every pre-fixed point in `[0, 1] × [0, 1]`. -/
theorem weakInPGF_le_of_preFixedPoint {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z x y : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hpre_out : z * outBiasedPGF u x y ≤ x) (hpre_in : z * inBiasedPGF u x y ≤ y) :
    weakInPGF u z ≤ y := by
  rw [weakInPGF_apply]
  exact ciSup_le fun d ↦ (weakPGFDepth_le_of_preFixedPoint hbal hpos hz hx hy hpre_out hpre_in d).2

/-! ### Monotonicity in `z` and Left-Continuity at `z = 1` -/

private lemma weakPGFDepth_mono_z {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1)
    (d : ℕ) :
    weakOutPGFDepth u d z₁ ≤ weakOutPGFDepth u d z₂ ∧
      weakInPGFDepth u d z₁ ≤ weakInPGFDepth u d z₂ := by
  have hz₁' : z₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₁, hz.trans hz₂⟩
  have hz₂' : z₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₁.trans hz, hz₂⟩
  induction d with
  | zero => simp_rw [weakOutPGFDepth_zero, weakInPGFDepth_zero]; exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    have hm1 := weakPGFDepth_mem_Icc hbal hpos hz₁' d
    have hm2 := weakPGFDepth_mem_Icc hbal hpos hz₂' d
    have hb1 := biasedPGF_mem_Icc hbal hpos hm1.1 hm1.2
    have hb := biasedPGF_mono hbal hpos hm1.1.1 ih.1 hm2.1.2 hm1.2.1 ih.2 hm2.2.2
    rw [weakOutPGFDepth_succ, weakOutPGFDepth_succ, weakInPGFDepth_succ, weakInPGFDepth_succ]
    exact ⟨mul_le_mul hz hb.1 hb1.1.1 hz₂'.1, mul_le_mul hz hb.2 hb1.2.1 hz₂'.1⟩

/-- Monotonicity of `W_out(z)` on `[0, 1]`. -/
theorem weakOutPGF_mono_z {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) :
    weakOutPGF u z₁ ≤ weakOutPGF u z₂ := by
  have hbdd : BddAbove (Set.range fun d ↦ weakOutPGFDepth u d z₂) :=
    ⟨1, by rintro _ ⟨d, rfl⟩; exact (weakOutPGFDepth_mem_Icc hbal hpos ⟨hz₁.trans hz, hz₂⟩ d).2⟩
  rw [weakOutPGF_apply, weakOutPGF_apply]
  exact ciSup_le fun d ↦ le_trans (weakPGFDepth_mono_z hbal hpos hz₁ hz hz₂ d).1 (le_ciSup hbdd d)

/-- Monotonicity of `W_in(z)` on `[0, 1]`. -/
theorem weakInPGF_mono_z {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) :
    weakInPGF u z₁ ≤ weakInPGF u z₂ := by
  have hbdd : BddAbove (Set.range fun d ↦ weakInPGFDepth u d z₂) :=
    ⟨1, by rintro _ ⟨d, rfl⟩; exact (weakInPGFDepth_mem_Icc hbal hpos ⟨hz₁.trans hz, hz₂⟩ d).2⟩
  rw [weakInPGF_apply, weakInPGF_apply]
  exact ciSup_le fun d ↦ le_trans (weakPGFDepth_mono_z hbal hpos hz₁ hz hz₂ d).2 (le_ciSup hbdd d)

/-- Monotonicity of `W(z)` on `[0, 1]`. -/
theorem weakPGF_mono_z {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) :
    weakPGF u z₁ ≤ weakPGF u z₂ := by
  have hz₁' : z₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₁, hz.trans hz₂⟩
  have hz₂' : z₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₁.trans hz, hz₂⟩
  have hm1 := weakOutPGF_mem_Icc hbal hpos hz₁'; have hm2 := weakOutPGF_mem_Icc hbal hpos hz₂'
  have hn1 := weakInPGF_mem_Icc hbal hpos hz₁'; have hn2 := weakInPGF_mem_Icc hbal hpos hz₂'
  rw [weakPGF_apply, weakPGF_apply]
  exact mul_le_mul hz (bivariatePGF_mono u hm1.1 (weakOutPGF_mono_z hbal hpos hz₁ hz hz₂)
    hm2.2 hn1.1 (weakInPGF_mono_z hbal hpos hz₁ hz hz₂) hn2.2)
    (bivariatePGF_nonneg u hm1.1 hn1.1) hz₂'.1

private lemma continuousOn_weakPGFDepth {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) (d : ℕ) :
    ContinuousOn (fun z ↦ weakOutPGFDepth u d z) (Set.Icc 0 1) ∧
      ContinuousOn (fun z ↦ weakInPGFDepth u d z) (Set.Icc 0 1) := by
  have ⟨h₁₀, h₀₁, _⟩ := isEdgeBalanced_iff.mp hbal
  have hpos_in : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  have hpos_out : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  induction d with
  | zero =>
    simp_rw [weakOutPGFDepth_zero, weakInPGFDepth_zero]
    exact ⟨continuousOn_const, continuousOn_const⟩
  | succ d ih =>
    simp_rw [weakOutPGFDepth_succ, weakInPGFDepth_succ,
      outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpos_out,
      inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpos_in]
    exact ⟨continuousOn_id.mul (continuousOn_bivariatePGF _ ih.1 ih.2
        (fun z hz ↦ weakOutPGFDepth_mem_Icc hbal hpos hz d)
        (fun z hz ↦ weakInPGFDepth_mem_Icc hbal hpos hz d)),
      continuousOn_id.mul (continuousOn_bivariatePGF _ ih.1 ih.2
        (fun z hz ↦ weakOutPGFDepth_mem_Icc hbal hpos hz d)
        (fun z hz ↦ weakInPGFDepth_mem_Icc hbal hpos hz d))⟩

private lemma tendsto_ciSup_nhdsLT_one {f : ℕ → ℝ → ℝ}
    (hmem : ∀ d z, z ∈ Set.Icc (0 : ℝ) 1 → f d z ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ∀ d, ContinuousOn (f d) (Set.Icc 0 1)) (h1 : (⨆ d, f d 1) = 1) :
    Tendsto (fun z ↦ ⨆ d, f d z) (𝓝[<] 1) (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hbdd : BddAbove (Set.range fun d ↦ f d 1) :=
      ⟨1, by rintro _ ⟨d, rfl⟩; exact (hmem d 1 ⟨zero_le_one, le_rfl⟩).2⟩
    rcases (lt_ciSup_iff hbdd).mp (by simpa [h1] using ha) with ⟨d, hd⟩
    have hc : Tendsto (fun z ↦ f d z) (𝓝[<] 1) (𝓝 (f d 1)) :=
      ((hcont d) 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr
        (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun z hz ↦ ⟨hz.1.le, hz.2.le⟩))
    filter_upwards [hc.eventually (lt_mem_nhds hd), Ioo_mem_nhdsLT zero_lt_one] with z hzd hz
    have hbdd_z : BddAbove (Set.range fun k ↦ f k z) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem k z ⟨hz.1.le, hz.2.le⟩).2⟩
    exact hzd.trans_le (le_ciSup hbdd_z d)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    exact (ciSup_le fun d ↦ (hmem d z ⟨hz.1.le, hz.2.le⟩).2).trans_lt hb

/-- Left-continuity `W_out(z) → 1` as `z → 1⁻` whenever `W_out(1) = 1`. -/
theorem tendsto_weakOutPGF_nhdsLT_one {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) (h1 : weakOutPGF u 1 = 1) :
    Tendsto (weakOutPGF u) (𝓝[<] 1) (𝓝 1) := by
  simpa only [weakOutPGF_def] using tendsto_ciSup_nhdsLT_one
    (fun d _ hz ↦ weakOutPGFDepth_mem_Icc hbal hpos hz d)
    (fun d ↦ (continuousOn_weakPGFDepth hbal hpos d).1) (by simpa [weakOutPGF_apply] using h1)

/-- Left-continuity `W_in(z) → 1` as `z → 1⁻` whenever `W_in(1) = 1`. -/
theorem tendsto_weakInPGF_nhdsLT_one {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) (h1 : weakInPGF u 1 = 1) :
    Tendsto (weakInPGF u) (𝓝[<] 1) (𝓝 1) := by
  simpa only [weakInPGF_def] using tendsto_ciSup_nhdsLT_one
    (fun d _ hz ↦ weakInPGFDepth_mem_Icc hbal hpos hz d)
    (fun d ↦ (continuousOn_weakPGFDepth hbal hpos d).2) (by simpa [weakInPGF_apply] using h1)

/-! ### Subcritical Regime, Bivariate Slopes, and Left-Derivatives at `z = 1` -/

/-- When `branchingSpectralRadius u < 1`, we have `μ_{1,1} < μ` and `weakCriterionParam u < 0`. -/
theorem weakCriterionParam_neg_of_branchingSpectralRadius_lt_one {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hrho : branchingSpectralRadius u < 1) :
    moment u 1 1 < meanDegree u ∧ weakCriterionParam u < 0 := by
  have h02 : 0 ≤ moment u 0 2 - meanDegree u := by
    rw [← hbal.moment_zero_one_eq]
    exact sub_nonneg.mpr (moment_zero_one_le_zero_two h2.zero_two)
  have h20 : 0 ≤ moment u 2 0 - meanDegree u := by
    rw [meanDegree_def]
    exact sub_nonneg.mpr (moment_one_zero_le_two_zero h2.two_zero)
  have hprod : 0 ≤ (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) :=
    mul_nonneg h02 h20
  rw [branchingSpectralRadius_def, div_lt_one hpos] at hrho
  have hsqrt_nn :
      0 ≤ Real.sqrt ((moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u)) := by
    rw [← Real.sqrt_zero]
    exact Real.sqrt_le_sqrt hprod
  have h11 : moment u 1 1 < meanDegree u := by linarith
  have hsq_lt : (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) <
      (meanDegree u - moment u 1 1) ^ 2 :=
    (Real.sqrt_lt' (sub_pos.mpr h11)).mp (by linarith)
  have hA : weakCriterionParam u = (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) -
      (meanDegree u - moment u 1 1) ^ 2 := by rw [weakCriterionParam_def]; ring
  exact ⟨h11, by linarith⟩

/-- Geometric-sum slope coefficient in the first argument of `1 - U(x, y)`. -/
noncomputable def bivariatePGFSlopeFst (v : PMF (ℕ × ℕ)) (x : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, (v p).toReal * ∑ j ∈ Finset.range p.1, x ^ j

/-- Geometric-sum slope coefficient in the second argument of `1 - U(x, y)`. -/
noncomputable def bivariatePGFSlopeSnd (v : PMF (ℕ × ℕ)) (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, (v p).toReal * (x ^ p.1 * ∑ j ∈ Finset.range p.2, y ^ j)

private lemma geom_sum_le_nat {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, x ^ j) ≤ n := by
  calc (∑ j ∈ Finset.range n, x ^ j)
      ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hx.1 hx.2
    _ = n := by simp

private lemma one_sub_pow_eq (x : ℝ) (n : ℕ) :
    1 - x ^ n = (1 - x) * ∑ j ∈ Finset.range n, x ^ j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih]; ring

private lemma summable_slopeFst {v : PMF (ℕ × ℕ)} (h₁ : HasMoment v 1 0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun p : ℕ × ℕ ↦ (v p).toReal * ∑ j ∈ Finset.range p.1, x ^ j := by
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg hx.1 j)) (fun p ↦ ?_)
    (by simpa only [hasMoment_iff, pow_one, pow_zero, mul_one] using h₁)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (geom_sum_le_nat hx p.1) ENNReal.toReal_nonneg

private lemma summable_slopeSnd {v : PMF (ℕ × ℕ)} (h₁ : HasMoment v 0 1) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun p : ℕ × ℕ ↦ (v p).toReal * (x ^ p.1 * ∑ j ∈ Finset.range p.2, y ^ j) := by
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (pow_nonneg hx.1 p.1) (Finset.sum_nonneg fun j _ ↦ pow_nonneg hy.1 j)))
      (fun p ↦ ?_) (by simpa only [hasMoment_iff, pow_zero, pow_one, one_mul] using h₁)
  have hle : x ^ p.1 * ∑ j ∈ Finset.range p.2, y ^ j ≤ p.2 :=
    (mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦ pow_nonneg hy.1 j)
      (pow_le_one₀ hx.1 hx.2)).trans (geom_sum_le_nat hy p.2)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg

/-- Exact bivariate slope identity for `1 - U(x, y)` on `[0, 1] × [0, 1]`. -/
theorem one_sub_bivariatePGF_eq {v : PMF (ℕ × ℕ)} (h₁₀ : HasMoment v 1 0)
    (h₀₁ : HasMoment v 0 1) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 - bivariatePGF v x y =
      (1 - x) * bivariatePGFSlopeFst v x + (1 - y) * bivariatePGFSlopeSnd v x y := by
  have hsum1 : Summable (fun p : ℕ × ℕ ↦ (v p).toReal) := by
    simpa only [probMass_apply] using summable_probMass v
  have hsum2 : Summable (fun p : ℕ × ℕ ↦ (v p).toReal * x ^ p.1 * y ^ p.2) :=
    summable_bivariatePGF (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  have hts1 : (∑' p : ℕ × ℕ, (v p).toReal) = 1 := by
    simpa only [probMass_apply] using tsum_probMass v
  conv_lhs => rw [bivariatePGF_apply, ← hts1, ← hsum1.tsum_sub hsum2]
  rw [bivariatePGFSlopeFst, bivariatePGFSlopeSnd, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_slopeFst h₁₀ hx).mul_left (1 - x)).tsum_add
      ((summable_slopeSnd h₀₁ hx hy).mul_left (1 - y))]
  refine tsum_congr fun p ↦ ?_
  calc (v p).toReal - (v p).toReal * x ^ p.1 * y ^ p.2
      = (v p).toReal * ((1 - x ^ p.1) + x ^ p.1 * (1 - y ^ p.2)) := by ring
    _ = (1 - x) * ((v p).toReal * ∑ j ∈ Finset.range p.1, x ^ j) +
        (1 - y) * ((v p).toReal * (x ^ p.1 * ∑ j ∈ Finset.range p.2, y ^ j)) := by
      rw [one_sub_pow_eq x p.1, one_sub_pow_eq y p.2]; ring

/-- Dominated convergence of `bivariatePGFSlopeFst` to `moment v 1 0`. -/
theorem tendsto_bivariatePGFSlopeFst {α : Type*} {l : Filter α} {v : PMF (ℕ × ℕ)}
    (h₁₀ : HasMoment v 1 0) {f : α → ℝ} (hf : Tendsto f l (𝓝 1))
    (hfb : ∀ᶠ a in l, f a ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun a ↦ bivariatePGFSlopeFst v (f a)) l (𝓝 (moment v 1 0)) := by
  have hbound : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (v p).toReal) := by
    simpa only [hasMoment_iff, pow_one, pow_zero, mul_one] using h₁₀
  have hcongr : moment v 1 0 =
      ∑' p : ℕ × ℕ, (v p).toReal * ∑ _j ∈ Finset.range p.1, (1 : ℝ) ^ _j := by
    rw [moment_apply]; exact tsum_congr fun p ↦ by simp [mul_comm]
  rw [hcongr]; simp_rw [bivariatePGFSlopeFst]
  refine tendsto_tsum_of_dominated_convergence hbound (fun p ↦ tendsto_const_nhds.mul
    ((by fun_prop : Continuous fun x : ℝ ↦
      ∑ j ∈ Finset.range p.1, x ^ j).continuousAt.tendsto.comp hf)) ?_
  filter_upwards [hfb] with a ha p
  rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg ha.1 j)), mul_comm]
  exact mul_le_mul_of_nonneg_right (geom_sum_le_nat ha p.1) ENNReal.toReal_nonneg

/-- Dominated convergence of `bivariatePGFSlopeSnd` to `moment v 0 1`. -/
theorem tendsto_bivariatePGFSlopeSnd {α : Type*} {l : Filter α} {v : PMF (ℕ × ℕ)}
    (h₀₁ : HasMoment v 0 1) {f g : α → ℝ} (hf : Tendsto f l (𝓝 1)) (hg : Tendsto g l (𝓝 1))
    (hfb : ∀ᶠ a in l, f a ∈ Set.Icc (0 : ℝ) 1) (hgb : ∀ᶠ a in l, g a ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun a ↦ bivariatePGFSlopeSnd v (f a) (g a)) l (𝓝 (moment v 0 1)) := by
  have hbound : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (v p).toReal) := by
    simpa only [hasMoment_iff, pow_zero, pow_one, one_mul] using h₀₁
  have hcongr : moment v 0 1 =
      ∑' p : ℕ × ℕ, (v p).toReal * ((1 : ℝ) ^ p.1 * ∑ _j ∈ Finset.range p.2, (1 : ℝ) ^ _j) := by
    rw [moment_apply]; exact tsum_congr fun p ↦ by simp [mul_comm]
  rw [hcongr]; simp_rw [bivariatePGFSlopeSnd]
  refine tendsto_tsum_of_dominated_convergence hbound (fun p ↦ tendsto_const_nhds.mul
    ((hf.pow p.1).mul ((by fun_prop : Continuous fun y : ℝ ↦
      ∑ j ∈ Finset.range p.2, y ^ j).continuousAt.tendsto.comp hg))) ?_
  filter_upwards [hfb, hgb] with a ha hb p
  have hnn : 0 ≤ (v p).toReal * ((f a) ^ p.1 * ∑ j ∈ Finset.range p.2, (g a) ^ j) :=
    mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (pow_nonneg ha.1 p.1) (Finset.sum_nonneg fun j _ ↦ pow_nonneg hb.1 j))
  have hle : (f a) ^ p.1 * ∑ j ∈ Finset.range p.2, (g a) ^ j ≤ p.2 :=
    (mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦ pow_nonneg hb.1 j)
      (pow_le_one₀ ha.1 ha.2)).trans (geom_sum_le_nat hb p.2)
  rw [Real.norm_of_nonneg hnn, mul_comm]; exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg

private lemma slope_bounds_moment {v : PMF (ℕ × ℕ)} (h₁₀ : HasMoment v 1 0)
    (h₀₁ : HasMoment v 0 1) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bivariatePGFSlopeFst v x ≤ moment v 1 0 ∧ bivariatePGFSlopeSnd v x y ≤ moment v 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [bivariatePGFSlopeFst, moment_apply]
    refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_slopeFst h₁₀ hx)
      (by simpa only [hasMoment_iff, pow_one, pow_zero, mul_one] using h₁₀)
    rw [pow_one, pow_zero, mul_one, mul_comm (p.1 : ℝ)]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_nat hx p.1) ENNReal.toReal_nonneg
  · rw [bivariatePGFSlopeSnd, moment_apply]
    refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_slopeSnd h₀₁ hx hy)
      (by simpa only [hasMoment_iff, pow_zero, pow_one, one_mul] using h₀₁)
    have hle : x ^ p.1 * ∑ j ∈ Finset.range p.2, y ^ j ≤ p.2 :=
      (mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦ pow_nonneg hy.1 j)
        (pow_le_one₀ hx.1 hx.2)).trans (geom_sum_le_nat hy p.2)
    rw [pow_zero, pow_one, one_mul, mul_comm (p.2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg

private lemma two_by_two_nonpos {a b c δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (ha1 : 0 < 1 - a)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hdet : 0 < (1 - a) ^ 2 - b * c)
    (h1 : (1 - a) * δ₁ ≤ b * δ₂) (h2 : (1 - a) * δ₂ ≤ c * δ₁) : δ₁ = 0 ∧ δ₂ = 0 := by
  have hp₁ : ((1 - a) ^ 2 - b * c) * δ₁ ≤ 0 := by
    have ha := mul_le_mul_of_nonneg_left h1 ha1.le; have hb := mul_le_mul_of_nonneg_left h2 hb0
    linarith [show ((1 - a) ^ 2 - b * c) * δ₁ = (1 - a) * ((1 - a) * δ₁) - b * (c * δ₁) by ring]
  have hp₂ : ((1 - a) ^ 2 - b * c) * δ₂ ≤ 0 := by
    have ha := mul_le_mul_of_nonneg_left h2 ha1.le; have hc := mul_le_mul_of_nonneg_left h1 hc0
    linarith [show ((1 - a) ^ 2 - b * c) * δ₂ = (1 - a) * ((1 - a) * δ₂) - c * (b * δ₂) by ring]
  exact ⟨le_antisymm (nonpos_of_mul_nonpos_right hp₁ hdet) hδ₁,
    le_antisymm (nonpos_of_mul_nonpos_right hp₂ hdet) hδ₂⟩

private lemma det_eq_neg_weakCriterionParam (u : PMF (ℕ × ℕ)) (hμ : meanDegree u ≠ 0) :
    (1 - moment u 1 1 / meanDegree u) ^ 2 -
      ((moment u 0 2 - meanDegree u) / meanDegree u) *
        ((moment u 2 0 - meanDegree u) / meanDegree u) =
      (-weakCriterionParam u) / (meanDegree u) ^ 2 := by
  rw [weakCriterionParam_def]; field_simp; ring

private lemma weakOutInPGF_one_eq_one_of_branchingSpectralRadius_lt_one {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hrho : branchingSpectralRadius u < 1) :
    weakOutPGF u 1 = 1 ∧ weakInPGF u 1 = 1 := by
  have ⟨h₁₀, h₀₁, _⟩ := isEdgeBalanced_iff.mp hbal
  have hz1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx := weakOutPGF_mem_Icc hbal hpos hz1; have hy := weakInPGF_mem_Icc hbal hpos hz1
  have hpos_in : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  have hpos_out : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  have ho_m10 := excessOutDegreePMF_moment_one_zero h2 h₀₁ hpos_out
  have ho_m01 := excessOutDegreePMF_moment_zero_one h2 h₀₁ hpos_out
  have hi_m10 := excessInDegreePMF_moment_one_zero h2 h₁₀ hpos_in
  have hi_m01 := excessInDegreePMF_moment_zero_one h2 h₁₀ hpos_in
  have ho_sl := slope_bounds_moment ho_m10.1 ho_m01.1 hx hy
  have hi_sl := slope_bounds_moment hi_m10.1 hi_m01.1 hx hy
  rw [ho_m10.2, ho_m01.2, hbal.moment_zero_one_eq] at ho_sl
  rw [hi_m10.2, hi_m01.2, ← meanDegree_def] at hi_sl
  have hfx := weakOutPGF_fixedPoint hbal hpos hz1; have hfy := weakInPGF_fixedPoint hbal hpos hz1
  rw [one_mul, outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpos_out] at hfx
  rw [one_mul, inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpos_in] at hfy
  have h1_out := one_sub_bivariatePGF_eq ho_m10.1 ho_m01.1 hx hy
  have h1_in := one_sub_bivariatePGF_eq hi_m10.1 hi_m01.1 hx hy
  rw [← hfx] at h1_out; rw [← hfy] at h1_in
  have hδ₁ : 0 ≤ 1 - weakOutPGF u 1 := sub_nonneg.mpr hx.2
  have hδ₂ : 0 ≤ 1 - weakInPGF u 1 := sub_nonneg.mpr hy.2
  have hle₁ := h1_out.trans_le (add_le_add (mul_le_mul_of_nonneg_left ho_sl.1 hδ₁)
    (mul_le_mul_of_nonneg_left ho_sl.2 hδ₂))
  have hle₂ := h1_in.trans_le (add_le_add (mul_le_mul_of_nonneg_left hi_sl.1 hδ₁)
    (mul_le_mul_of_nonneg_left hi_sl.2 hδ₂))
  have hcrit := weakCriterionParam_neg_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho
  have h02 : meanDegree u ≤ moment u 0 2 := by
    rw [← hbal.moment_zero_one_eq]; exact moment_zero_one_le_zero_two h2.zero_two
  have h20 : meanDegree u ≤ moment u 2 0 := by
    rw [meanDegree_def]; exact moment_one_zero_le_two_zero h2.two_zero
  have hdet_pos : 0 < (1 - moment u 1 1 / meanDegree u) ^ 2 -
      ((moment u 0 2 - meanDegree u) / meanDegree u) *
        ((moment u 2 0 - meanDegree u) / meanDegree u) := by
    rw [det_eq_neg_weakCriterionParam u hpos.ne']
    exact div_pos (neg_pos.mpr hcrit.2) (sq_pos_of_pos hpos)
  have hzero := two_by_two_nonpos hδ₁ hδ₂ (sub_pos.mpr ((div_lt_one hpos).mpr hcrit.1))
    (div_nonneg (sub_nonneg.mpr h02) hpos.le) (div_nonneg (sub_nonneg.mpr h20) hpos.le)
    hdet_pos (by linarith) (by linarith)
  exact ⟨by linarith [hzero.1], by linarith [hzero.2]⟩

/-- In the subcritical regime `branchingSpectralRadius u < 1`, `W_out(1) = 1`. -/
theorem weakOutPGF_one_eq_one_of_branchingSpectralRadius_lt_one {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hrho : branchingSpectralRadius u < 1) : weakOutPGF u 1 = 1 :=
  (weakOutInPGF_one_eq_one_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho).1

/-- In the subcritical regime `branchingSpectralRadius u < 1`, `W_in(1) = 1`. -/
theorem weakInPGF_one_eq_one_of_branchingSpectralRadius_lt_one {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hrho : branchingSpectralRadius u < 1) : weakInPGF u 1 = 1 :=
  (weakOutInPGF_one_eq_one_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho).2

private lemma slope_eq_sub_div {f : ℝ → ℝ} (hf1 : f 1 = 1) {z : ℝ} :
    slope f 1 z = (1 - f z) / (1 - z) := by
  rw [slope_def_field, hf1, show z - 1 = -(1 - z) by ring, div_neg, ← neg_div, neg_sub]

private lemma cramer_two_by_two {b₁₁ b₁₂ b₂₁ b₂₂ p q : ℝ}
    (h1 : (1 - b₁₁) * p - b₁₂ * q = 1) (h2 : -b₂₁ * p + (1 - b₂₂) * q = 1)
    (hΔ : (1 - b₁₁) * (1 - b₂₂) - b₁₂ * b₂₁ ≠ 0) :
    p = ((1 - b₂₂) + b₁₂) / ((1 - b₁₁) * (1 - b₂₂) - b₁₂ * b₂₁) ∧
      q = (b₂₁ + (1 - b₁₁)) / ((1 - b₁₁) * (1 - b₂₂) - b₁₂ * b₂₁) :=
  ⟨eq_div_of_mul_eq hΔ (by linear_combination (1 - b₂₂) * h1 + b₁₂ * h2),
   eq_div_of_mul_eq hΔ (by linear_combination b₂₁ * h1 + (1 - b₁₁) * h2)⟩

private lemma weakPGF_mem_Icc_nhdsLT {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u)
    (hpos : 0 < meanDegree u) :
    (∀ᶠ z in 𝓝[<] 1, weakOutPGF u z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝[<] 1, weakInPGF u z ∈ Set.Icc (0 : ℝ) 1) :=
  ⟨Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ hz ↦
      weakOutPGF_mem_Icc hbal hpos ⟨hz.1.le, hz.2.le⟩,
    Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ hz ↦
      weakInPGF_mem_Icc hbal hpos ⟨hz.1.le, hz.2.le⟩⟩

private lemma tendsto_slope_weakOutIn_one {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u) (hrho : branchingSpectralRadius u < 1) :
    Tendsto (slope (weakOutPGF u) 1) (𝓝[<] 1)
        (𝓝 (weakNumeratorOut u / (-weakCriterionParam u))) ∧
      Tendsto (slope (weakInPGF u) 1) (𝓝[<] 1)
        (𝓝 (weakNumeratorIn u / (-weakCriterionParam u))) := by
  have ⟨h₁₀, h₀₁, _⟩ := isEdgeBalanced_iff.mp hbal
  have h1 := weakOutInPGF_one_eq_one_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho
  have hcrit := weakCriterionParam_neg_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho
  have hlim_x := tendsto_weakOutPGF_nhdsLT_one hbal hpos h1.1
  have hlim_y := tendsto_weakInPGF_nhdsLT_one hbal hpos h1.2
  have ⟨hx_mem, hy_mem⟩ := weakPGF_mem_Icc_nhdsLT hbal hpos
  have hpos_in : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  have hpos_out : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  have ho_m10 := excessOutDegreePMF_moment_one_zero h2 h₀₁ hpos_out
  have ho_m01 := excessOutDegreePMF_moment_zero_one h2 h₀₁ hpos_out
  have hi_m10 := excessInDegreePMF_moment_one_zero h2 h₁₀ hpos_in
  have hi_m01 := excessInDegreePMF_moment_zero_one h2 h₁₀ hpos_in
  let b11 := fun z ↦ z * bivariatePGFSlopeFst (excessOutDegreePMF u h₀₁ hpos_out) (weakOutPGF u z)
  let b12 := fun z ↦
    z * bivariatePGFSlopeSnd (excessOutDegreePMF u h₀₁ hpos_out) (weakOutPGF u z) (weakInPGF u z)
  let b21 := fun z ↦ z * bivariatePGFSlopeFst (excessInDegreePMF u h₁₀ hpos_in) (weakOutPGF u z)
  let b22 := fun z ↦
    z * bivariatePGFSlopeSnd (excessInDegreePMF u h₁₀ hpos_in) (weakOutPGF u z) (weakInPGF u z)
  let Δ := fun z ↦ (1 - b11 z) * (1 - b22 z) - b12 z * b21 z
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1) := continuousWithinAt_id
  have hb11 : Tendsto b11 (𝓝[<] 1) (𝓝 (moment u 1 1 / meanDegree u)) := by
    have ht := tendsto_bivariatePGFSlopeFst ho_m10.1 hlim_x hx_mem
    rw [ho_m10.2, hbal.moment_zero_one_eq] at ht; simpa [b11] using hid.mul ht
  have hb12 : Tendsto b12 (𝓝[<] 1) (𝓝 ((moment u 0 2 - meanDegree u) / meanDegree u)) := by
    have ht := tendsto_bivariatePGFSlopeSnd ho_m01.1 hlim_x hlim_y hx_mem hy_mem
    rw [ho_m01.2, hbal.moment_zero_one_eq] at ht; simpa [b12] using hid.mul ht
  have hb21 : Tendsto b21 (𝓝[<] 1) (𝓝 ((moment u 2 0 - meanDegree u) / meanDegree u)) := by
    have ht := tendsto_bivariatePGFSlopeFst hi_m10.1 hlim_x hx_mem
    rw [hi_m10.2, ← meanDegree_def] at ht; simpa [b21] using hid.mul ht
  have hb22 : Tendsto b22 (𝓝[<] 1) (𝓝 (moment u 1 1 / meanDegree u)) := by
    have ht := tendsto_bivariatePGFSlopeSnd hi_m01.1 hlim_x hlim_y hx_mem hy_mem
    rw [hi_m01.2, ← meanDegree_def] at ht; simpa [b22] using hid.mul ht
  have hΔ_lim : Tendsto Δ (𝓝[<] 1) (𝓝 ((-weakCriterionParam u) / (meanDegree u) ^ 2)) := by
    rw [← det_eq_neg_weakCriterionParam u hpos.ne', sq]
    exact (((tendsto_const_nhds (x := (1 : ℝ))).sub hb11).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hb22)).sub (hb12.mul hb21)
  have hLΔ_pos : 0 < (-weakCriterionParam u) / (meanDegree u) ^ 2 :=
    div_pos (neg_pos.mpr hcrit.2) (sq_pos_of_pos hpos)
  have hslope_eq : ∀ᶠ z in 𝓝[<] 1,
      slope (weakOutPGF u) 1 z = ((1 - b22 z) + b12 z) / Δ z ∧
        slope (weakInPGF u) 1 z = (b21 z + (1 - b11 z)) / Δ z := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hΔ_lim.eventually (lt_mem_nhds hLΔ_pos)]
      with z hz hΔpos
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
    have hx := weakOutPGF_mem_Icc hbal hpos hzIcc; have hy := weakInPGF_mem_Icc hbal hpos hzIcc
    have hfx := weakOutPGF_fixedPoint hbal hpos hzIcc
    have hfy := weakInPGF_fixedPoint hbal hpos hzIcc
    rw [outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpos_out] at hfx
    rw [inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpos_in] at hfy
    have h1_out := one_sub_bivariatePGF_eq ho_m10.1 ho_m01.1 hx hy
    have h1_in := one_sub_bivariatePGF_eq hi_m10.1 hi_m01.1 hx hy
    have hsub_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
    rw [slope_eq_sub_div h1.1, slope_eq_sub_div h1.2]
    refine cramer_two_by_two ?_ ?_ hΔpos.ne'
    · rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_one_iff_eq hsub_ne]
      dsimp only [b11, b12]; linear_combination z * h1_out - hfx
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hsub_ne]
      dsimp only [b21, b22]; linear_combination z * h1_in - hfy
  have h1' := (((tendsto_const_nhds (x := (1 : ℝ))).sub hb22).add hb12).div hΔ_lim hLΔ_pos.ne'
  have h2' := (hb21.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hb11)).div hΔ_lim hLΔ_pos.ne'
  have hμ := hpos.ne'
  rw [show ((1 - moment u 1 1 / meanDegree u) + (moment u 0 2 - meanDegree u) / meanDegree u) /
      ((-weakCriterionParam u) / (meanDegree u) ^ 2) = weakNumeratorOut u / (-weakCriterionParam u)
      by rw [weakNumeratorOut_def, hbal.moment_zero_one_eq, ← meanDegree_def]; field_simp] at h1'
  rw [show ((moment u 2 0 - meanDegree u) / meanDegree u + (1 - moment u 1 1 / meanDegree u)) /
      ((-weakCriterionParam u) / (meanDegree u) ^ 2) = weakNumeratorIn u / (-weakCriterionParam u)
      by rw [weakNumeratorIn_def, hbal.moment_zero_one_eq, ← meanDegree_def]; field_simp
         ring] at h2'
  exact ⟨h1'.congr' (hslope_eq.mono fun _ h ↦ h.1.symm),
    h2'.congr' (hslope_eq.mono fun _ h ↦ h.2.symm)⟩

private lemma Iic_sdiff_singleton_eq_Iio (a : ℝ) : Set.Iic a \ {a} = Set.Iio a := by
  ext x; simp [Set.mem_Iio, lt_iff_le_and_ne]

/-- Subcritical left-derivative `W'_out(1^-) = N₁ / (-A)` (`eq:new` with repaired sign `-A`). -/
theorem hasDerivWithinAt_weakOutPGF_one {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u) (hrho : branchingSpectralRadius u < 1) :
    HasDerivWithinAt (weakOutPGF u) (weakNumeratorOut u / (-weakCriterionParam u))
      (Set.Iic 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_singleton_eq_Iio]
  exact (tendsto_slope_weakOutIn_one h2 hbal hpos hrho).1

/-- Subcritical left-derivative `W'_in(1^-) = N₂ / (-A)` (`eq:new` with repaired sign `-A`). -/
theorem hasDerivWithinAt_weakInPGF_one {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u) (hrho : branchingSpectralRadius u < 1) :
    HasDerivWithinAt (weakInPGF u) (weakNumeratorIn u / (-weakCriterionParam u))
      (Set.Iic 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_singleton_eq_Iio]
  exact (tendsto_slope_weakOutIn_one h2 hbal hpos hrho).2

/-- Subcritical left-derivative `W'(1^-) = 1 + μ (N₁ + N₂) / (-A)` (`eq:new` with repaired sign
`-A`). -/
theorem hasDerivWithinAt_weakPGF_one {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u) (hrho : branchingSpectralRadius u < 1) :
    HasDerivWithinAt (weakPGF u)
      (1 + meanDegree u * (weakNumeratorOut u + weakNumeratorIn u) / (-weakCriterionParam u))
      (Set.Iic 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_singleton_eq_Iio]
  have ⟨h₁₀, h₀₁, _⟩ := isEdgeBalanced_iff.mp hbal
  have h1 := weakOutInPGF_one_eq_one_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho
  have hw1 : weakPGF u 1 = 1 := (weakPGF_one_eq_one_iff hbal hpos).mpr h1
  have hslopes := tendsto_slope_weakOutIn_one h2 hbal hpos hrho
  have ⟨hx_mem, hy_mem⟩ := weakPGF_mem_Icc_nhdsLT hbal hpos
  have hsf := tendsto_bivariatePGFSlopeFst h₁₀ (tendsto_weakOutPGF_nhdsLT_one hbal hpos h1.1) hx_mem
  have hss := tendsto_bivariatePGFSlopeSnd h₀₁ (tendsto_weakOutPGF_nhdsLT_one hbal hpos h1.1)
    (tendsto_weakInPGF_nhdsLT_one hbal hpos h1.2) hx_mem hy_mem
  rw [← meanDegree_def] at hsf; rw [hbal.moment_zero_one_eq] at hss
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1) := continuousWithinAt_id
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
    (hid.mul ((hslopes.1.mul hsf).add (hslopes.2.mul hss)))
  rw [show 1 + 1 * (weakNumeratorOut u / (-weakCriterionParam u) * meanDegree u +
      weakNumeratorIn u / (-weakCriterionParam u) * meanDegree u) =
      1 + meanDegree u * (weakNumeratorOut u + weakNumeratorIn u) /
        (-weakCriterionParam u) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hU := one_sub_bivariatePGF_eq h₁₀ h₀₁
    (weakOutPGF_mem_Icc hbal hpos hzIcc) (weakInPGF_mem_Icc hbal hpos hzIcc)
  have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  rw [slope_eq_sub_div h1.1, slope_eq_sub_div h1.2, slope_eq_sub_div hw1, weakPGF_apply,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← hU]
  field_simp [hsub]
  ring

end Papers.arxiv_1607_03793
