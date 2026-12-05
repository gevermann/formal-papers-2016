module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang-an Zou, Bo Wang, "On the study of
   stochastic fractional-order differential equation systems", arXiv:1611.07618 (v1),
   https://arxiv.org/abs/1611.07618. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_07618.PicardOperators

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 3 (Part III): Picard Iteration and Well-Posedness (Theorem 3.1)

Formalizes the mild/Volterra solution predicate, Picard successive approximations, uniform $L^2$
boundedness (Lemma 3.3), uniform $L^2$ Cauchy convergence (Lemma 3.4), and global existence and
uniqueness (Theorem 3.1) under non-Lipschitz Osgood conditions `(A1)`–`(A2)` in a real separable
Hilbert space $H$ for Section 3 of Guang-an Zou and Bo Wang, *On the study of stochastic
fractional-order differential equation systems* (`arXiv:1611.07618v1`), under standard Lean
axioms:

1. **Mild Volterra solution (`IsStochasticFractionalVolterraSolution`)**: formalizes Eq. (2.10) on
   $[0, T]$ for $L^2$-continuous strongly progressive processes.
2. **Picard successive approximations (`picardIter`) & uniform $L^2$ bound (`picardIter_L2_bounded`,
   Lemma 3.3)**: constructs the Picard sequence $y_{n+1} = y_0 + G_1(y_n) + G_2(y_n)$
   (Eqs. (3.6)–(3.7)) in the $L^2$-progressive class and establishes a uniform bound
   $\sup_{n \ge 0}\sup_{t \in [0, T]} \mathbb{E}\|y_n(t)\|^2 < \infty$ via an iterated
   weakly-singular fractional integral estimate.
3. **Uniform $L^2$-equicontinuity (`picardIter_l2_equicontinuous`)**: prepares the uniform
   equicontinuity estimate used in `WellPosedness.lean` to prove Lemma 3.4 and Theorem 3.1.

## Main declarations

- `Papers.arxiv_1611_07618.IsStochasticFractionalVolterraSolution`
- `Papers.arxiv_1611_07618.picardIter`, `Papers.arxiv_1611_07618.picardIter_isL2ProgressiveOn`
- `Papers.arxiv_1611_07618.picardIter_L2_bounded`
- `Papers.arxiv_1611_07618.picardIter_l2_equicontinuous`

## Source correspondence

- Section 2, Eq. (2.10) (`SFOCS.tex`, lines 171–175): `IsStochasticFractionalVolterraSolution`.
- Section 3, Eqs. (3.6)–(3.7) (`SFOCS.tex`, lines 224–237): `picardIter`.
- Section 3, Lemma 3.3 (`SFOCS.tex`, lines 241–292): `picardIter_L2_bounded`,
  `picardIter_l2_equicontinuous`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

section SolutionAndPicard

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Mild Volterra solution predicate on $[0, T]$ for the Caputo stochastic fractional-order
differential equation (Eq. (2.10) of `arXiv:1611.07618v1`): an $L^2$-continuous strongly
progressive process $y$ satisfying
$$y(t) = y_0 + \frac{1}{\Gamma(\alpha)}\int_0^t (t - s)^{\alpha - 1} f(s, y(s))\,\mathrm{d}s
+ \frac{1}{\Gamma(\alpha)}\int_0^t (t - s)^{\alpha - 1} \sigma(s, y(s))\,\mathrm{d}W(s)$$
almost surely for every $t \in [0, T]$. -/
def IsStochasticFractionalVolterraSolution
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (α : ℝ) (T : ℝ≥0) (y₀ : Ω → H) (f σ : ℝ → H → H)
    (y : ℝ≥0 → Ω → H) : Prop :=
  IsL2ProgressiveOn ℱ P T y ∧
  ∃ I : ℝ≥0 → ℝ≥0 → Ω → H,
    (∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (volterraDiffusionIntegrand α σ y t s ω)) (I t)) ∧
    (∀ t ≤ T, y t =ᵐ[P] fun ω ↦ y₀ ω + driftVolterra α f y t ω + I t t ω)

/-- Bundled state of a Picard successive approximation step on $[0, T]$, pairing an
$L^2$-continuous strongly progressive iterate `proc` with its cylindrical Hilbert–Schmidt Wiener
integral `wiener` and $L^2$-continuous strongly progressive modification `noiseMod`. -/
structure PicardState (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (α : ℝ) (T : ℝ≥0) (f σ : ℝ → H → H) where
  /-- Current Picard iterate process $y_n(t, \omega)$. -/
  proc : ℝ≥0 → Ω → H
  /-- $L^2$-continuity and strong progressivity of `proc` on $[0, T]$. -/
  prog : IsL2ProgressiveOn ℱ P T proc
  /-- Two-parameter stochastic Volterra integral family $(t, r, \omega) \mapsto I_t(r, \omega)$. -/
  wiener : ℝ≥0 → ℝ≥0 → Ω → H
  /-- Cylindrical Hilbert–Schmidt Wiener integral witness for `wiener t` at each $t \le T$. -/
  isWiener : ∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
    (fun s ω ↦ scalarNoiseOp (volterraDiffusionIntegrand α σ proc t s ω)) (wiener t)
  /-- $L^2$-continuous strongly progressive modification of $t \mapsto \mathrm{wiener}(t, t)$. -/
  noiseMod : ℝ≥0 → Ω → H
  /-- $L^2$-continuity and strong progressivity of `noiseMod` on $[0, T]$. -/
  noiseModProg : IsL2ProgressiveOn ℱ P T noiseMod
  /-- Almost-sure pointwise agreement between `noiseMod t` and `wiener t t` for each $t \le T$. -/
  noiseModEq : ∀ t ≤ T, noiseMod t =ᵐ[P] fun ω ↦ wiener t t ω
  /-- Second-moment Itô isometry identity for `wiener t t` at each $t \le T$. -/
  noiseModEnergy : ∀ t ≤ T, Integrable (fun ω ↦ ‖wiener t t ω‖ ^ 2) P ∧
    ∫ ω, ‖wiener t t ω‖ ^ 2 ∂P =
      (Real.Gamma α ^ 2)⁻¹ *
        ∫ s in Ioo (0 : ℝ) t,
          ((t : ℝ) - s) ^ (2 * α - 2) * (∫ ω, ‖σ s (proc s.toNNReal ω)‖ ^ 2 ∂P)

/-- Initial Picard state at step $n = 0$ with constant-in-time process
$y_0(t, \omega) = y_0(\omega)$. -/
noncomputable def picardInitState
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u) :
    PicardState ℱ W P α T f σ := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let y_init : ℝ≥0 → Ω → H := fun _ ↦ y₀
  have hy_init : IsL2ProgressiveOn ℱ P T y_init := isL2ProgressiveOn_const T hy₀_meas hy₀_mem
  have hex := exists_noiseVolterra_props hW hα hcara hgrowth hL_bd hy_init
  exact
    { proc := y_init
      prog := hy_init
      wiener := hex.choose
      isWiener := hex.choose_spec.choose_spec.1
      noiseMod := hex.choose_spec.choose
      noiseModProg := hex.choose_spec.choose_spec.2.1
      noiseModEq := hex.choose_spec.choose_spec.2.2.1
      noiseModEnergy := hex.choose_spec.choose_spec.2.2.2 }

/-- One-step Picard update mapping a `PicardState` at step $n$ to step $n + 1$. -/
noncomputable def picardNextState
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (st : PicardState ℱ W P α T f σ) :
    PicardState ℱ W P α T f σ := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hd := driftVolterra_props hα hcara hgrowth hL_bd st.prog
  let y_next : ℝ≥0 → Ω → H := fun t ω ↦ (y₀ ω + hd.choose t ω) + st.noiseMod t ω
  have hy_next : IsL2ProgressiveOn ℱ P T y_next :=
    ((isL2ProgressiveOn_const T hy₀_meas hy₀_mem).add hd.choose_spec.1).add st.noiseModProg
  have hex := exists_noiseVolterra_props hW hα hcara hgrowth hL_bd hy_next
  exact
    { proc := y_next
      prog := hy_next
      wiener := hex.choose
      isWiener := hex.choose_spec.choose_spec.1
      noiseMod := hex.choose_spec.choose
      noiseModProg := hex.choose_spec.choose_spec.2.1
      noiseModEq := hex.choose_spec.choose_spec.2.2.1
      noiseModEnergy := hex.choose_spec.choose_spec.2.2.2 }

/-- Recursive sequence of `PicardState`s $\{ \mathrm{st}_n \}_{n \ge 0}$ generated from
`picardInitState` via `picardNextState`. -/
noncomputable def picardStateSeq
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u) :
    ℕ → PicardState ℱ W P α T f σ
  | 0 => picardInitState hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  | n + 1 => picardNextState hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
      (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n)

/-- Picard successive approximation sequence $\{y_n\}_{n \ge 0}$ on $[0, T]$ starting from
$y_0(t, \omega) = y_0(\omega)$ and satisfying $y_{n+1}(t) = y_0 + G_1(y_n)(t) + G_2(y_n)(t)$
almost surely for all $t \in [0, T]$. -/
noncomputable def picardIter
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (n : ℕ) : ℝ≥0 → Ω → H :=
  (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).proc

/-- Definitional expansion of `picardIter` as `(picardStateSeq ... n).proc`. -/
theorem picardIter_def
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (n : ℕ) :
    picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n =
      (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).proc :=
  rfl

/-- Every Picard iterate belongs to the $L^2$-continuous strongly progressive class on $[0, T]$. -/
theorem picardIter_isL2ProgressiveOn
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (n : ℕ) :
    IsL2ProgressiveOn ℱ P T
      (picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n) :=
  (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).prog

/-- Almost-sure Picard recurrence identity $y_{n+1}(t) = y_0 + G_1(y_n)(t) + G_2(y_n)(t)$ on
$[0, T]$. -/
theorem picardStateSeq_succ_ae
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1)).proc t =ᵐ[P]
      fun ω ↦ y₀ ω + driftVolterra α f
        ((picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).proc) t ω +
        (picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).wiener t t ω := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let st := picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n
  have hd := driftVolterra_props hα hcara hgrowth hL_bd st.prog
  filter_upwards [hd.choose_spec.2.1 t ht, st.noiseModEq t ht] with ω hdω hnω
  change (y₀ ω + hd.choose t ω) + st.noiseMod t ω = _
  rw [hdω, hnω]

/-! ### Lemma 3.3: Uniform $L^2$ Boundedness of Picard Iterates -/

private lemma rpow_kernel_dom {α T t s : ℝ} (htT : t ≤ T)
    (hs0 : 0 < s) (hst : s < t) :
    let β : ℝ := min 1 (2 * α - 1)
    1 ≤ (T + 1) ^ (1 - β) * (t - s) ^ (β - 1) ∧
      (t - s) ^ (2 * α - 2) ≤ (T + 1) ^ (2 * α - 1 - β) * (t - s) ^ (β - 1) := by
  intro β
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hts_le : t - s ≤ T + 1 := by linarith
  have hT1_pos : 0 < T + 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hβ1 : 0 ≤ 1 - β := sub_nonneg.mpr (min_le_left _ _)
    calc (1 : ℝ) = (t - s) ^ (1 - β) * (t - s) ^ (β - 1) := by
          rw [← Real.rpow_add hts_pos]; ring_nf; exact (Real.rpow_zero _).symm
      _ ≤ (T + 1) ^ (1 - β) * (t - s) ^ (β - 1) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hts_pos.le hts_le hβ1)
            (Real.rpow_nonneg hts_pos.le _)
  · have hexp : 0 ≤ 2 * α - 1 - β := sub_nonneg.mpr (min_le_right _ _)
    calc (t - s) ^ (2 * α - 2)
        = (t - s) ^ (2 * α - 1 - β) * (t - s) ^ (β - 1) := by
          rw [← Real.rpow_add hts_pos]; congr 1; ring
      _ ≤ (T + 1) ^ (2 * α - 1 - β) * (t - s) ^ (β - 1) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hts_pos.le hts_le hexp)
            (Real.rpow_nonneg hts_pos.le _)

private lemma setIntegral_Ioo_rpow_iter {t β : ℝ} (ht : 0 ≤ t) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (k : ℕ) :
    ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β) ≤
      ((k + 2 : ℝ) ^ (1 - β) / ((k : ℝ) * β + 1) + (k + 2 : ℝ) ^ (-β) / β) *
        t ^ (((k + 1 : ℕ) : ℝ) * β) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [Ioo_self, setIntegral_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  · let r : ℝ := 1 / (k + 2 : ℝ)
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := by
      dsimp only [r]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    let m : ℝ := t * (1 - r)
    have hm_gt : 0 < m := mul_pos ht_pos (sub_pos.mpr hr_lt)
    have hm_lt : m < t := by
      dsimp only [m]; nlinarith
    have htm_eq : t - m = t * r := by dsimp only [m]; ring
    have hsub1 : Ioo 0 m ⊆ Ioo 0 t := Ioo_subset_Ioo_right hm_lt.le
    have hsub2 : Ioo m t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hm_gt.le
    have hint_full : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) (Ioo 0 t) := by
      have h1 : IntervalIntegrable (fun s ↦ (t - s) ^ (β - 1)) volume 0 t := by
        simpa only [sub_zero, sub_self] using
          (intervalIntegral.intervalIntegrable_rpow'
            (a := t) (b := 0) (by linarith)).comp_sub_left t
      have h1_on : IntegrableOn (fun s ↦ (t - s) ^ (β - 1)) (Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp h1).mono_set
          Ioo_subset_Ioc_self
      refine ((h1_on.const_mul (t ^ ((k : ℝ) * β))).mono'
        (h1_on.aestronglyMeasurable.mul
          (((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr
            (mul_nonneg (Nat.cast_nonneg _) hβ0.le)).mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.rpow_nonneg hs.1.le _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hs.1.le hs.2.le (mul_nonneg (Nat.cast_nonneg _) hβ0.le))
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have hsplit : (∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) =
        (∫ s in Ioo 0 m, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) +
        (∫ s in Ioo m t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) := by
      have h1_ioo : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) (Ioo 0 m) :=
        hint_full.mono_set hsub1
      have h2_ioo : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) (Ioo m t) :=
        hint_full.mono_set hsub2
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (h1_ioo.congr_set_ae Ioo_ae_eq_Ioc.symm) (h2_ioo.congr_set_ae Ioo_ae_eq_Ioc.symm),
        Ioc_union_Ioc_eq_Ioc hm_gt.le hm_lt.le]
    have hpart1 : (∫ s in Ioo 0 m, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) ≤
        (k + 2 : ℝ) ^ (1 - β) / ((k : ℝ) * β + 1) * t ^ (((k + 1 : ℕ) : ℝ) * β) := by
      have hkβ_nn : 0 ≤ (k : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) hβ0.le
      have hdom : IntegrableOn (fun s ↦ (t * r) ^ (β - 1) * s ^ ((k : ℝ) * β)) (Ioo 0 m) := by
        have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ ((k : ℝ) * β)) volume 0 m :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hm_gt.le).mp hi).mono_set
          Ioo_subset_Ioc_self).const_mul _
      have hmono := setIntegral_mono_on (hint_full.mono_set hsub1) hdom measurableSet_Ioo
        fun s hs ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (mul_pos ht_pos hr_pos) (by linarith [hs.2]) (by linarith))
          (Real.rpow_nonneg hs.1.le _)
      rw [integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo (f := fun a : ℝ ↦ a ^ ((k : ℝ) * β)),
        ← intervalIntegral.integral_of_le hm_gt.le,
        integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by positivity), sub_zero] at hmono
      have hm_pow : m ^ ((k : ℝ) * β + 1) ≤ t ^ ((k : ℝ) * β + 1) :=
        Real.rpow_le_rpow hm_gt.le hm_lt.le (by positivity)
      calc ∫ s in Ioo 0 m, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)
          ≤ (t * r) ^ (β - 1) * (m ^ ((k : ℝ) * β + 1) / ((k : ℝ) * β + 1)) := hmono
        _ ≤ (t * r) ^ (β - 1) * (t ^ ((k : ℝ) * β + 1) / ((k : ℝ) * β + 1)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hm_pow (by positivity))
              (Real.rpow_nonneg (mul_pos ht_pos hr_pos).le _)
        _ = (r ^ (β - 1) / ((k : ℝ) * β + 1)) *
              (t ^ (β - 1) * t ^ ((k : ℝ) * β + 1)) := by
            rw [Real.mul_rpow ht_pos.le hr_pos.le]; ring
        _ = (k + 2 : ℝ) ^ (1 - β) / ((k : ℝ) * β + 1) * t ^ (((k + 1 : ℕ) : ℝ) * β) := by
            have hr_pow : r ^ (β - 1) = (k + 2 : ℝ) ^ (1 - β) := by
              dsimp only [r]; rw [one_div, Real.inv_rpow (by positivity),
                ← Real.rpow_neg (by positivity)]; congr 1; ring
            rw [hr_pow, ← Real.rpow_add ht_pos, Nat.cast_add_one]
            congr 2; ring
    have hpart2 : (∫ s in Ioo m t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) ≤
        (k + 2 : ℝ) ^ (-β) / β * t ^ (((k + 1 : ℕ) : ℝ) * β) := by
      have hdom : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * t ^ ((k : ℝ) * β)) (Ioo m t) := by
        have h0 := (intervalIntegral.intervalIntegrable_rpow' (r := β - 1)
          (a := 0) (b := t - m) (by linarith)).comp_sub_left t
        have h1 : IntervalIntegrable (fun s ↦ (t - s) ^ (β - 1)) volume m t := by
          simpa only [sub_sub_cancel, sub_zero] using h0.symm
        exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hm_lt.le).mp h1).mono_set
          Ioo_subset_Ioc_self).mul_const _
      have hmono := setIntegral_mono_on (hint_full.mono_set hsub2) hdom measurableSet_Ioo
        fun s hs ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hm_gt.le.trans hs.1.le) hs.2.le
            (mul_nonneg (Nat.cast_nonneg _) hβ0.le))
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      have hexp : β - 1 + 1 = β := by ring
      rw [integral_mul_const,
        ← integral_Ioc_eq_integral_Ioo (f := fun a : ℝ ↦ (t - a) ^ (β - 1)),
        ← intervalIntegral.integral_of_le hm_lt.le,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (β - 1)) t,
        sub_self, integral_rpow (Or.inl (by linarith)), hexp,
        Real.zero_rpow hβ0.ne', sub_zero,
        htm_eq, Real.mul_rpow ht_pos.le hr_pos.le] at hmono
      have hr_pow : r ^ β = (k + 2 : ℝ) ^ (-β) := by
        dsimp only [r]; rw [one_div, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity)]
      calc ∫ s in Ioo m t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)
          ≤ (t ^ β * r ^ β / β) * t ^ ((k : ℝ) * β) := hmono
        _ = (r ^ β / β) * (t ^ β * t ^ ((k : ℝ) * β)) := by ring
        _ = (k + 2 : ℝ) ^ (-β) / β * t ^ (((k + 1 : ℕ) : ℝ) * β) := by
            rw [hr_pow, ← Real.rpow_add ht_pos, Nat.cast_add_one]; congr 2; ring
    rw [hsplit, add_mul]
    exact add_le_add hpart1 hpart2

private lemma exists_uniform_picard_bound {C₀ K β T : ℝ}
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : 0 ≤ T)
    {u : ℕ → ℝ → ℝ}
    (hu_int : ∀ n, ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * u n s) (Ioo 0 t))
    (hu_zero : ∀ t ∈ Icc 0 T, u 0 t ≤ C₀)
    (hu_step : ∀ n, ∀ t ∈ Icc 0 T,
      u (n + 1) t ≤ C₀ + K * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * u n s) :
    ∃ C ≥ 0, ∀ n, ∀ t ∈ Icc 0 T, u n t ≤ C := by
  let c : ℕ → ℝ := fun k ↦ (k + 2 : ℝ) ^ (1 - β) / ((k : ℝ) * β + 1) + (k + 2 : ℝ) ^ (-β) / β
  have hc_nn (k : ℕ) : 0 ≤ c k := by dsimp only [c]; positivity
  let a : ℕ → ℝ := Nat.rec C₀ (fun k ak ↦ K * c k * ak)
  have ha_nn (k : ℕ) : 0 ≤ a k := by
    induction k with
    | zero => exact hC₀
    | succ k ih => dsimp only [a]; positivity
  have hterm_int (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
      IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) (Ioo 0 t) := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have h1 : IntervalIntegrable (fun s ↦ (t - s) ^ (β - 1)) volume 0 t := by
        simpa only [sub_zero, sub_self] using
          (intervalIntegral.intervalIntegrable_rpow'
            (a := t) (b := 0) (by linarith)).comp_sub_left t
      have h1_on : IntegrableOn (fun s ↦ (t - s) ^ (β - 1)) (Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp h1).mono_set
          Ioo_subset_Ioc_self
      refine ((h1_on.const_mul (t ^ ((k : ℝ) * β))).mono'
        (h1_on.aestronglyMeasurable.mul
          (((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr
            (mul_nonneg (Nat.cast_nonneg _) hβ0.le)).mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.rpow_nonneg hs.1.le _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hs.1.le hs.2.le (mul_nonneg (Nat.cast_nonneg _) hβ0.le))
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hu_sum (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      u n t ≤ ∑ k ∈ Finset.range (n + 1), a k * t ^ ((k : ℝ) * β) := by
    induction n generalizing t with
    | zero =>
      simpa [a] using hu_zero t ht
    | succ n ih =>
      have hsum_lin (m : ℕ) :
          IntegrableOn
            (fun s ↦ (t - s) ^ (β - 1) * ∑ k ∈ Finset.range m, a k * s ^ ((k : ℝ) * β))
            (Ioo 0 t) ∧
          (∫ s in Ioo 0 t,
            (t - s) ^ (β - 1) * ∑ k ∈ Finset.range m, a k * s ^ ((k : ℝ) * β)) =
            ∑ k ∈ Finset.range m,
              a k * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β) := by
        induction m with
        | zero => simp
        | succ m ihm =>
          have hk_int : IntegrableOn
              (fun s ↦ a m * ((t - s) ^ (β - 1) * s ^ ((m : ℝ) * β))) (Ioo 0 t) :=
            (hterm_int t ht.1 m).const_mul (a m)
          have hpt : (fun s ↦ (t - s) ^ (β - 1) *
              ∑ k ∈ Finset.range (m + 1), a k * s ^ ((k : ℝ) * β)) =
              fun s ↦ (t - s) ^ (β - 1) * ∑ k ∈ Finset.range m, a k * s ^ ((k : ℝ) * β) +
                a m * ((t - s) ^ (β - 1) * s ^ ((m : ℝ) * β)) := by
            ext s; rw [Finset.sum_range_succ]; ring
          refine ⟨by rw [hpt]; exact ihm.1.add hk_int, ?_⟩
          rw [hpt, integral_add ihm.1 hk_int, ihm.2, integral_const_mul, Finset.sum_range_succ]
      have hmono := setIntegral_mono_on (hu_int n t ht) (hsum_lin (n + 1)).1 measurableSet_Ioo
        fun s hs ↦ mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      rw [(hsum_lin (n + 1)).2] at hmono
      have hterm_le : (∑ k ∈ Finset.range (n + 1),
          a k * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) ≤
          ∑ k ∈ Finset.range (n + 1), a k * (c k * t ^ (((k + 1 : ℕ) : ℝ) * β)) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (setIntegral_Ioo_rpow_iter ht.1 hβ0 hβ1 k) (ha_nn k)
      calc u (n + 1) t
          ≤ C₀ + K * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * u n s := hu_step n t ht
        _ ≤ C₀ + K * ∑ k ∈ Finset.range (n + 1),
              a k * (c k * t ^ (((k + 1 : ℕ) : ℝ) * β)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hmono.trans hterm_le) hK) _
        _ = (∑ k ∈ Finset.range (n + 1), a (k + 1) * t ^ (((k + 1 : ℕ) : ℝ) * β)) +
              a 0 * t ^ (((0 : ℕ) : ℝ) * β) := by
            rw [Finset.mul_sum, add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [a]; ring
            · simp [a]
        _ = ∑ k ∈ Finset.range (n + 2), a k * t ^ ((k : ℝ) * β) :=
            (Finset.sum_range_succ' (fun k ↦ a k * t ^ ((k : ℝ) * β)) (n + 1)).symm
  let B : ℝ := T + 1
  have hB_pos : 0 < B := by linarith
  let term : ℕ → ℝ := fun k ↦ a k * B ^ ((k : ℝ) * β)
  have hterm_nn (k : ℕ) : 0 ≤ term k := mul_nonneg (ha_nn k) (Real.rpow_nonneg hB_pos.le _)
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ) ^ (1 - β) / ((k : ℝ) * β + 1)) atTop (𝓝 0) := by
      have hdom (k : ℕ) : ‖(k + 2 : ℝ) ^ (1 - β) / ((k : ℝ) * β + 1)‖ ≤
          (2 / β) * (k + 1 : ℝ) ^ (-β) := by
        rw [Real.norm_of_nonneg (by positivity)]
        have hk2 : (k + 2 : ℝ) ≤ 2 * (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hk1_pos : (0 : ℝ) < k + 1 := by positivity
        have hden : β * (k + 1 : ℝ) ≤ (k : ℝ) * β + 1 := by nlinarith
        calc (k + 2 : ℝ) ^ (1 - β) / ((k : ℝ) * β + 1)
            ≤ (2 * (k + 1 : ℝ)) ^ (1 - β) / (β * (k + 1 : ℝ)) :=
              div_le_div₀ (by positivity)
                (Real.rpow_le_rpow (by positivity) hk2 (sub_nonneg.mpr hβ1))
                (mul_pos hβ0 hk1_pos) hden
          _ = (2 ^ (1 - β) / β) * ((k + 1 : ℝ) ^ (1 - β) * (k + 1 : ℝ) ^ (-1 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hk1_pos.le, Real.rpow_neg_one]
              field_simp [hβ0.ne', hk1_pos.ne']
          _ ≤ (2 / β) * (k + 1 : ℝ) ^ (-β) := by
              rw [← Real.rpow_add hk1_pos, show 1 - β + -1 = -β by ring]
              refine mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right ?_ hβ0.le) (Real.rpow_nonneg hk1_pos.le _)
              calc (2 : ℝ) ^ (1 - β) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 2 := Real.rpow_one 2
      have h0 : Tendsto (fun k : ℕ ↦ (2 / β) * ((k : ℝ) + 1) ^ (-β)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hβ0).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.const_mul (2 / β)
      exact squeeze_zero_norm hdom h0
    have h2 : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ) ^ (-β) / β) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ (-β) / β) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hβ0).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).div_const β
      exact h0
    simpa [c] using h1.add h2
  have hratio_tendsto : Tendsto (fun k : ℕ ↦ K * c k * B ^ β) atTop (𝓝 0) := by
    simpa using (hc_tendsto.const_mul K).mul_const (B ^ β)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hratio_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hterm_geom (m : ℕ) : term (N + m) ≤ term N * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : term (N + m + 1) ≤ (1 / 2 : ℝ) * term (N + m) := by
        have h1 : term (N + m + 1) = (K * c (N + m) * B ^ β) * term (N + m) := by
          dsimp only [term, a]
          rw [Nat.cast_add_one, add_mul, one_mul, Real.rpow_add hB_pos]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hN (N + m) (Nat.le_add_right N m)).le (hterm_nn _)
      calc term (N + (m + 1)) = term (N + m + 1) := by ring_nf
        _ ≤ (1 / 2 : ℝ) * term (N + m) := hstep
        _ ≤ (1 / 2 : ℝ) * (term N * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = term N * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hsummable : Summable term := by
    rw [← summable_nat_add_iff N]
    have hnn' : ∀ m : ℕ, 0 ≤ term (m + N) := fun m ↦ by
      rw [Nat.add_comm]; exact hterm_nn (N + m)
    have hgeom' : ∀ m : ℕ, term (m + N) ≤ term N * (1 / 2 : ℝ) ^ m := fun m ↦ by
      rw [Nat.add_comm]; exact hterm_geom m
    exact Summable.of_nonneg_of_le hnn' hgeom'
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (term N))
  refine ⟨∑' k : ℕ, term k, tsum_nonneg hterm_nn, fun n t ht ↦ ?_⟩
  have hsum_le : (∑ k ∈ Finset.range (n + 1), a k * t ^ ((k : ℝ) * β)) ≤
      ∑ k ∈ Finset.range (n + 1), term k :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.1 (by linarith [ht.2]) (mul_nonneg (Nat.cast_nonneg _) hβ0.le))
        (ha_nn k)
  exact (hu_sum n t ht).trans (hsum_le.trans (hsummable.sum_le_tsum _ (fun k _ ↦ hterm_nn k)))

/-- **Lemma 3.3 (`arXiv:1611.07618v1`, Section 3)**: the Picard successive approximations
$\{y_n\}_{n \ge 0}$ satisfy a uniform second-moment bound
$$\sup_{n \ge 0} \sup_{t \in [0, T]} \mathbb{E}\|y_n(t)\|^2 < \infty.$$ -/
theorem picardIter_L2_bounded
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u) :
    ∃ C ≥ 0, ∀ n : ℕ, ∀ t ≤ T,
      ∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n t ω‖ ^ 2 ∂P ≤ C := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let st := picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  let u : ℕ → ℝ → ℝ := fun n t ↦ ∫ ω, ‖(st n).proc t.toNNReal ω‖ ^ 2 ∂P
  let E₀ : ℝ := ∫ ω, ‖y₀ ω‖ ^ 2 ∂P
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let a' : ℝ := max a 0
  let b' : ℝ := max b 0
  have ha'_nn : 0 ≤ a' := le_max_right _ _
  have hb'_nn : 0 ≤ b' := le_max_right _ _
  let β : ℝ := min 1 (2 * α - 1)
  have hβ0 : 0 < β := lt_min zero_lt_one (by linarith)
  have hβ1 : β ≤ 1 := min_le_left _ _
  let K₁ : ℝ := 3 * volterraKernelConst α T * (T + 1) ^ (1 - β)
  let K₂ : ℝ := 3 * (Real.Gamma α ^ 2)⁻¹ * (T + 1) ^ (2 * α - 1 - β)
  have hK₁_nn : 0 ≤ K₁ := by
    have := volterraKernelConst_nonneg hα T.coe_nonneg
    dsimp only [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let C₀ : ℝ := 3 * E₀ + (K₁ + K₂) * a' * ((T : ℝ) + 1) ^ β / β
  let K : ℝ := (K₁ + K₂) * b'
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hu_nn (n : ℕ) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) : 0 ≤ u n t :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hu_int (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * u n s) (Ioo 0 t) := by
    have h1 : IntervalIntegrable (fun s ↦ (t - s) ^ (β - 1)) volume 0 t := by
      simpa only [sub_zero, sub_self] using
        (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0) (by linarith)).comp_sub_left t
    have h1_on : IntegrableOn (fun s ↦ (t - s) ^ (β - 1)) (Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp h1).mono_set
        Ioo_subset_Ioc_self
    obtain ⟨M_u, _, hMu⟩ := (st n).prog.exists_bounded_integral_norm_sq
    refine ((h1_on.const_mul M_u).mono'
      (h1_on.aestronglyMeasurable.mul
        (((st n).prog.continuousOn_integral_norm_sq.mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
          measurableSet_Ioo))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (integral_nonneg fun _ ↦ sq_nonneg _)), mul_comm]
    have hsn_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans ht.2)
    exact mul_le_mul_of_nonneg_right (hMu s.toNNReal hsn_le)
      (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hu_zero (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) : u 0 t ≤ C₀ := by
    have h0 : u 0 t = E₀ := rfl
    rw [h0]; dsimp only [C₀]; linarith [show 0 ≤ (K₁ + K₂) * a' * ((T : ℝ) + 1) ^ β / β by
      positivity]
  have hu_step (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      u (n + 1) t ≤ C₀ + K * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * u n s := by
    let tn : ℝ≥0 := t.toNNReal
    have htn_coe : (tn : ℝ) = t := Real.coe_toNNReal t ht.1
    have htn_le : tn ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
    obtain ⟨_, _, _, _, hpt, hf_s_int, hσ_s_int⟩ :=
      caratheodory_comp_moment_props hcara hgrowth hL_bd (st n).prog
    obtain ⟨_, _, _, hd_bd⟩ := driftVolterra_props hα hcara hgrowth hL_bd (st n).prog
    have hn_bd := (st n).noiseModEnergy tn htn_le
    have hy_step_ae :=
      picardStateSeq_succ_ae hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n htn_le
    have htri_int : Integrable (fun ω ↦
        3 * ‖y₀ ω‖ ^ 2 + 3 * ‖driftVolterra α f (st n).proc tn ω‖ ^ 2 +
          3 * ‖(st n).wiener tn tn ω‖ ^ 2) P :=
      ((hy₀_mem.norm.integrable_sq.const_mul 3).add
        ((hd_bd tn htn_le).1.const_mul 3)).add (hn_bd.1.const_mul 3)
    have h3 : u (n + 1) t ≤
        3 * E₀ + 3 * ∫ ω, ‖driftVolterra α f (st n).proc tn ω‖ ^ 2 ∂P +
          3 * ∫ ω, ‖(st n).wiener tn tn ω‖ ^ 2 ∂P := by
      have hae_sq : (fun ω ↦ ‖(st (n + 1)).proc tn ω‖ ^ 2) =ᵐ[P]
          fun ω ↦ ‖y₀ ω + driftVolterra α f (st n).proc tn ω + (st n).wiener tn tn ω‖ ^ 2 := by
        filter_upwards [hy_step_ae] with ω hω; rw [hω]
      have hmono := integral_mono_ae ((st (n + 1)).prog.2.1 tn htn_le).norm.integrable_sq
        htri_int (hae_sq.mono fun ω hω ↦ by
          rw [hω]
          have hnorm := add_three_pow_le
            (norm_nonneg (y₀ ω)) (norm_nonneg (driftVolterra α f (st n).proc tn ω))
            (norm_nonneg ((st n).wiener tn tn ω)) (by norm_num : 1 ≤ 2)
          have htri := (norm_add_le (y₀ ω + driftVolterra α f (st n).proc tn ω)
            ((st n).wiener tn tn ω)).trans
            (add_le_add_left (norm_add_le (y₀ ω) (driftVolterra α f (st n).proc tn ω)) _)
          norm_num at hnorm
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by linarith))
      rw [integral_add
          (f := fun ω ↦ 3 * ‖y₀ ω‖ ^ 2 + 3 * ‖driftVolterra α f (st n).proc tn ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖(st n).wiener tn tn ω‖ ^ 2)
          ((hy₀_mem.norm.integrable_sq.const_mul 3).add ((hd_bd tn htn_le).1.const_mul 3))
          (hn_bd.1.const_mul 3),
        integral_add
          (f := fun ω ↦ 3 * ‖y₀ ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖driftVolterra α f (st n).proc tn ω‖ ^ 2)
          (hy₀_mem.norm.integrable_sq.const_mul 3) ((hd_bd tn htn_le).1.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hgr_s (s : ℝ) (hs : s ∈ Ioo 0 t) :
        ∫ ω, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P ≤ a' + b' * u n s ∧
          ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P ≤ a' + b' * u n s := by
      have hs_cc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hsn_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs_cc.2
      have hgr := hgrowth s hs_cc ((st n).proc s.toNNReal) ((st n).prog.2.1 s.toNNReal hsn_le)
      have hLb := (hL_bd s hs_cc (u n s) (integral_nonneg fun _ ↦ sq_nonneg _)).2
      have hlin : a + b * u n s ≤ a' + b' * u n s :=
        add_le_add (le_max_left _ _)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ ↦ sq_nonneg _))
      have hsum_le : ∫ ω, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P +
          ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P ≤ a' + b' * u n s :=
        hgr.2.2.trans (hLb.trans hlin)
      exact ⟨(le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)).trans hsum_le,
        (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans hsum_le⟩
    have hint_ab : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * (a' + b' * u n s)) (Ioo 0 t) := by
      have h1 : IntervalIntegrable (fun s ↦ (t - s) ^ (β - 1)) volume 0 t := by
        simpa only [sub_zero, sub_self] using
          (intervalIntegral.intervalIntegrable_rpow'
            (a := t) (b := 0) (by linarith)).comp_sub_left t
      have h1_on : IntegrableOn (fun s ↦ (t - s) ^ (β - 1)) (Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp h1).mono_set
          Ioo_subset_Ioc_self
      have hpt : (fun s ↦ (t - s) ^ (β - 1) * (a' + b' * u n s)) =
          fun s ↦ a' * (t - s) ^ (β - 1) + b' * ((t - s) ^ (β - 1) * u n s) := by
        ext s; ring
      rw [hpt]
      exact (h1_on.const_mul a').add ((hu_int n t ht).const_mul b')
    have hd_est : 3 * ∫ ω, ‖driftVolterra α f (st n).proc tn ω‖ ^ 2 ∂P ≤
        K₁ * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s) := by
      have h1 := (hd_bd tn htn_le).2
      rw [htn_coe] at h1
      have hmono := setIntegral_mono_on
        (hf_s_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
        (hint_ab.const_mul ((T + 1) ^ (1 - β))) measurableSet_Ioo fun s hs ↦ by
          have hd1 := (rpow_kernel_dom (α := α) ht.2 hs.1 hs.2).1
          calc ∫ ω, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P
              ≤ a' + b' * u n s := (hgr_s s hs).1
            _ = 1 * (a' + b' * u n s) := (one_mul _).symm
            _ ≤ ((T + 1) ^ (1 - β) * (t - s) ^ (β - 1)) * (a' + b' * u n s) :=
                mul_le_mul_of_nonneg_right hd1 (by positivity)
            _ = (T + 1) ^ (1 - β) * ((t - s) ^ (β - 1) * (a' + b' * u n s)) := by ring
      rw [integral_const_mul] at hmono
      calc 3 * ∫ ω, ‖driftVolterra α f (st n).proc tn ω‖ ^ 2 ∂P
          ≤ 3 * (volterraKernelConst α T *
              ∫ s in Ioo 0 t, ∫ ω, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 3 * (volterraKernelConst α T *
              ((T + 1) ^ (1 - β) * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmono (volterraKernelConst_nonneg hα T.coe_nonneg))
              (by norm_num)
        _ = K₁ * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s) := by
            dsimp only [K₁]; ring
    have hn_est : 3 * ∫ ω, ‖(st n).wiener tn tn ω‖ ^ 2 ∂P ≤
        K₂ * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s) := by
      have h1 := hn_bd.2
      rw [htn_coe] at h1
      have hdom_σ : IntegrableOn
          (fun s ↦ (t - s) ^ (2 * α - 2) * ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P)
          (Ioo 0 t) := by
        refine (hint_ab.const_mul ((T + 1) ^ (2 * α - 1 - β))).mono' ?_
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
        · exact ((measurable_const.sub measurable_id).pow_const
            (2 * α - 2)).aestronglyMeasurable.mul
            (hσ_s_int.mono_set (Ioo_subset_Icc_self.trans
              (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            (integral_nonneg fun _ ↦ sq_nonneg _))]
          have hab_nn : 0 ≤ a' + b' * u n s :=
            add_nonneg ha'_nn (mul_nonneg hb'_nn (hu_nn n s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
          calc (t - s) ^ (2 * α - 2) * ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P
              ≤ ((T + 1) ^ (2 * α - 1 - β) * (t - s) ^ (β - 1)) * (a' + b' * u n s) :=
                mul_le_mul (rpow_kernel_dom (α := α) ht.2 hs.1 hs.2).2 (hgr_s s hs).2
                  (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (by positivity)
                    (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
            _ = (T + 1) ^ (2 * α - 1 - β) * ((t - s) ^ (β - 1) * (a' + b' * u n s)) := by ring
      have hmono := setIntegral_mono_on hdom_σ
        (hint_ab.const_mul ((T + 1) ^ (2 * α - 1 - β))) measurableSet_Ioo fun s hs ↦ by
          have hab_nn : 0 ≤ a' + b' * u n s :=
            add_nonneg ha'_nn (mul_nonneg hb'_nn (hu_nn n s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
          calc (t - s) ^ (2 * α - 2) * ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P
              ≤ ((T + 1) ^ (2 * α - 1 - β) * (t - s) ^ (β - 1)) * (a' + b' * u n s) :=
                mul_le_mul (rpow_kernel_dom (α := α) ht.2 hs.1 hs.2).2 (hgr_s s hs).2
                  (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (by positivity)
                    (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
            _ = (T + 1) ^ (2 * α - 1 - β) * ((t - s) ^ (β - 1) * (a' + b' * u n s)) := by ring
      rw [integral_const_mul] at hmono
      calc 3 * ∫ ω, ‖(st n).wiener tn tn ω‖ ^ 2 ∂P
          = 3 * ((Real.Gamma α ^ 2)⁻¹ *
              ∫ s in Ioo 0 t,
                (t - s) ^ (2 * α - 2) * ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P) := by
            rw [h1]
        _ ≤ 3 * ((Real.Gamma α ^ 2)⁻¹ *
              ((T + 1) ^ (2 * α - 1 - β) *
                ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmono (by positivity)) (by norm_num)
        _ = K₂ * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s) := by
            dsimp only [K₂]; ring
    have hsplit_ab : (∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s)) ≤
        a' * ((T : ℝ) + 1) ^ β / β + b' * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * u n s := by
      have h1 : IntervalIntegrable (fun s ↦ (t - s) ^ (β - 1)) volume 0 t := by
        simpa only [sub_zero, sub_self] using
          (intervalIntegral.intervalIntegrable_rpow'
            (a := t) (b := 0) (by linarith)).comp_sub_left t
      have h1_on : IntegrableOn (fun s ↦ (t - s) ^ (β - 1)) (Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp h1).mono_set
          Ioo_subset_Ioc_self
      have hpt : (fun s ↦ (t - s) ^ (β - 1) * (a' + b' * u n s)) =
          fun s ↦ a' * (t - s) ^ (β - 1) + b' * ((t - s) ^ (β - 1) * u n s) := by
        ext s; ring
      rw [hpt, integral_add (h1_on.const_mul a') ((hu_int n t ht).const_mul b'),
        integral_const_mul, integral_const_mul]
      refine add_le_add_left ?_ _
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, mul_zero]; positivity
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
          intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (β - 1)) t, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_zero, sub_add_cancel,
          Real.zero_rpow hβ0.ne', sub_zero]
        have ht_pow : t ^ β ≤ ((T : ℝ) + 1) ^ β :=
          Real.rpow_le_rpow ht_pos.le (by linarith [ht.2]) hβ0.le
        calc a' * (t ^ β / β) ≤ a' * (((T : ℝ) + 1) ^ β / β) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht_pow hβ0.le) ha'_nn
          _ = a' * ((T : ℝ) + 1) ^ β / β := by ring
    calc u (n + 1) t
        ≤ 3 * E₀ + 3 * ∫ ω, ‖driftVolterra α f (st n).proc tn ω‖ ^ 2 ∂P +
            3 * ∫ ω, ‖(st n).wiener tn tn ω‖ ^ 2 ∂P := h3
      _ ≤ 3 * E₀ + (K₁ + K₂) * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (a' + b' * u n s) := by
          linarith
      _ ≤ 3 * E₀ + (K₁ + K₂) *
            (a' * ((T : ℝ) + 1) ^ β / β + b' * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * u n s) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hsplit_ab (add_nonneg hK₁_nn hK₂_nn)) _
      _ = C₀ + K * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * u n s := by
          dsimp only [C₀, K]; ring
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    exists_uniform_picard_bound hC₀_nn hK_nn hβ0 hβ1 T.coe_nonneg hu_int hu_zero hu_step
  refine ⟨C, hC_nn, fun n t ht ↦ ?_⟩
  have hmem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa only [u, picardIter, Real.toNNReal_coe] using hC_bd n (t : ℝ) hmem

/-! ### Lemma 3.4 & Theorem 3.1: Uniform $L^2$ Cauchy Convergence and Well-Posedness -/

/-- Uniform $L^2(\Omega, H)$-equicontinuity of the Picard iterates $\{y_{n+1}\}_{n \ge 0}$
controlled by the $L^2((0, T))$ modulus of the fractional Volterra kernel. -/
theorem picardIter_l2_equicontinuous
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u) :
    ∃ K_eq > 0, ∀ n : ℕ, ∀ t₁ ≤ T, ∀ t₂ ≤ T,
      ∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1) t₁ ω -
        picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1) t₂ ω‖ ^ 2 ∂P ≤
        K_eq * ∫ s in Ioo (0 : ℝ) T,
          (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let st := picardStateSeq hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    picardIter_L2_bounded hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  let M : ℝ := max a 0 + max b 0 * C + 1
  have hM_pos : 0 < M := by positivity
  let K_eq : ℝ := 4 * (Real.Gamma α ^ 2)⁻¹ * M * ((T : ℝ) + 1)
  have hK_pos : 0 < K_eq := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < α)
    dsimp only [K_eq]; positivity
  refine ⟨K_eq, hK_pos, fun n t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨_, _, hf_prog, hσ_prog, hpt, hf_s_int, hσ_s_int⟩ :=
    caratheodory_comp_moment_props hcara hgrowth hL_bd (st n).prog
  have hM_pt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      ∫ ω, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P ≤ M ∧
        ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P ≤ M := by
    have hsn_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hgr := hgrowth s hs ((st n).proc s.toNNReal) ((st n).prog.2.1 s.toNNReal hsn_le)
    have hLb := (hL_bd s hs (∫ ω, ‖(st n).proc s.toNNReal ω‖ ^ 2 ∂P)
      (integral_nonneg fun _ ↦ sq_nonneg _)).2
    have hCn : ∫ ω, ‖(st n).proc s.toNNReal ω‖ ^ 2 ∂P ≤ C := by
      dsimp only [st, picardIter]; exact hC_bd n s.toNNReal hsn_le
    have hlin : a + b * ∫ ω, ‖(st n).proc s.toNNReal ω‖ ^ 2 ∂P ≤ M := by
      have hb : b * ∫ ω, ‖(st n).proc s.toNNReal ω‖ ^ 2 ∂P ≤ max b 0 * C :=
        mul_le_mul (le_max_left _ _) hCn (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_right _ _)
      dsimp only [M]; linarith [le_max_left a 0]
    have hsum_le : ∫ ω, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P +
        ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P ≤ M :=
      hgr.2.2.trans (hLb.trans hlin)
    exact ⟨(le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)).trans hsum_le,
      (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans hsum_le⟩
  have hstep1 := picardStateSeq_succ_ae hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n ht₁
  have hstep2 := picardStateSeq_succ_ae hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n ht₂
  obtain ⟨yd, hyd_prog, hyd_ae, hd_bd⟩ := driftVolterra_props hα hcara hgrowth hL_bd (st n).prog
  have hn_bd := (st n).noiseModEnergy
  have hae_diff : (fun ω ↦ ‖(st (n + 1)).proc t₁ ω - (st (n + 1)).proc t₂ ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖(driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω) +
        ((st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω)‖ ^ 2 := by
    filter_upwards [hstep1, hstep2] with ω h1 h2
    rw [h1, h2]; congr 1; dsimp only [st]; abel_nf
  have hd_mem1 : MemLp (driftVolterra α f (st n).proc t₁) 2 P :=
    (hyd_prog.2.1 t₁ ht₁).ae_eq (hyd_ae t₁ ht₁)
  have hd_mem2 : MemLp (driftVolterra α f (st n).proc t₂) 2 P :=
    (hyd_prog.2.1 t₂ ht₂).ae_eq (hyd_ae t₂ ht₂)
  have hd_diff_int : Integrable
      (fun ω ↦ ‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ ^ 2) P :=
    (hd_mem1.sub hd_mem2).norm.integrable_sq
  have hn_diff_int : Integrable
      (fun ω ↦ ‖(st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω‖ ^ 2) P := by
    have hm1 : MemLp ((st n).wiener t₁ t₁) 2 P :=
      ((st n).isWiener t₁ ht₁).2.2.2.2.1.memLp_eval ht₁
    have hm2 : MemLp ((st n).wiener t₂ t₂) 2 P :=
      ((st n).isWiener t₂ ht₂).2.2.2.2.1.memLp_eval ht₂
    exact (hm1.sub hm2).norm.integrable_sq
  have h2_split : ∫ ω, ‖(st (n + 1)).proc t₁ ω - (st (n + 1)).proc t₂ ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ ^ 2 ∂P) +
      2 * (∫ ω, ‖(st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω‖ ^ 2 ∂P) := by
    rw [integral_congr_ae hae_diff, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hd_diff_int.const_mul 2) (hn_diff_int.const_mul 2)]
    refine integral_mono
      (by
        have hm3 : MemLp ((st n).wiener t₁ t₁) 2 P :=
          ((st n).isWiener t₁ ht₁).2.2.2.2.1.memLp_eval ht₁
        have hm4 : MemLp ((st n).wiener t₂ t₂) 2 P :=
          ((st n).isWiener t₂ ht₂).2.2.2.2.1.memLp_eval ht₂
        exact ((hd_mem1.sub hd_mem2).add (hm3.sub hm4)).norm.integrable_sq)
      ((hd_diff_int.const_mul 2).add (hn_diff_int.const_mul 2)) fun ω ↦ ?_
    dsimp only [Pi.add_apply]
    have htri := norm_add_le
      (driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω)
      ((st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω)
    have h1 : ‖(driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω) +
        ((st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω)‖ ^ 2 ≤
        (‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ +
          ‖(st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg
      (‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ -
        ‖(st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω‖)]
  let D_ker : ℝ := ∫ s in Ioo (0 : ℝ) T,
    (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2
  have hD_nn : 0 ≤ D_ker := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hd_ker_le :
      ∫ ω, ‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ ^ 2 ∂P ≤
        (Real.Gamma α ^ 2)⁻¹ * M * (T : ℝ) * D_ker := by
    let g : ℝ≥0 → Ω → H := fun s ω ↦ f (s : ℝ) ((st n).proc s ω)
    obtain ⟨hg_prod, hg_ae, hg_ω_int⟩ :=
      prod_integrable_of_stronglyProgressiveOn hf_prog
        (fun s hs ↦ by simpa only [Real.coe_toNNReal s hs.1] using (hpt s hs).1)
        (hf_s_int.congr_fun (fun s hs ↦ by dsimp only [g]; rw [Real.coe_toNNReal s hs.1])
          measurableSet_Icc)
    have hg_prod' : Integrable (fun p : ℝ × Ω ↦ ‖f p.1 ((st n).proc p.1.toNNReal p.2)‖ ^ 2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
      refine hg_prod.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
        with p hp
      rw [Real.coe_toNNReal p.1 hp.1]
    have hae_ω : ∀ᵐ ω ∂P,
        ‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ ^ 2 ≤
          (Real.Gamma α ^ 2)⁻¹ * D_ker *
            ∫ s in Ioo (0 : ℝ) T, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 := by
      have hIoo_sub : Ioo (0 : ℝ) T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
      have hmeas_slice (ω : Ω) :
          AEStronglyMeasurable (fun s : ℝ ↦ f s ((st n).proc s.toNNReal ω))
            (volume.restrict (Icc (0 : ℝ) T)) := by
        have hsm : StronglyMeasurable
            (fun s : ℝ ↦ (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) :=
          (hf_prog.stronglyMeasurable_indicator_Icc).comp_measurable measurable_prodMk_right
        exact hsm.aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
            dsimp only [g]; rw [Set.indicator_of_mem hs, Real.coe_toNNReal s hs.1])
      have hker_eq (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
          driftVolterra α f (st n).proc t ω = (Real.Gamma α)⁻¹ •
            ∫ s in Ioo (0 : ℝ) T, volterraKernel α (t : ℝ) s • f s ((st n).proc s.toNNReal ω) := by
        rw [driftVolterra_def, riemannLiouvilleIntegral_zero_base_eq]
        congr 1
        have hsub_t : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T :=
          Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht)
        have heq_ind : EqOn (fun s ↦ volterraKernel α (t : ℝ) s • f s ((st n).proc s.toNNReal ω))
            ((Ioo (0 : ℝ) t).indicator fun s ↦
              ((t : ℝ) - s) ^ (α - 1) • f s ((st n).proc s.toNNReal ω))
            (Ioo (0 : ℝ) T) := fun s hs ↦ by
          by_cases hst : s < (t : ℝ)
          · have hm : s ∈ Ioo (0 : ℝ) t := ⟨hs.1, hst⟩
            simp [volterraKernel_def, hst, Set.indicator_of_mem hm]
          · have hm : s ∉ Ioo (0 : ℝ) t := fun h ↦ hst h.2
            simp [volterraKernel_def, hst, hm]
        rw [setIntegral_congr_fun measurableSet_Ioo heq_ind,
          setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_t]
      have hint_ker : IntegrableOn
          (fun s ↦ (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2)
          (Ioo (0 : ℝ) T) := by
        refine (((integrableOn_volterraKernel_sq hα ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩).add
          (integrableOn_volterraKernel_sq hα
            ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩)).const_mul 2).mono'
          (((measurable_volterraKernel α t₁).sub (measurable_volterraKernel α t₂)).pow_const 2
            |>.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (volterraKernel α t₁ s + volterraKernel α t₂ s)]
      filter_upwards [hg_ae] with ω hω
      have hω' : IntegrableOn (fun s ↦ ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T) :=
        hω.congr_fun (fun s hs ↦ by dsimp only [g]; rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc
      rw [hker_eq t₁ ht₁ ω, hker_eq t₂ ht₂ ω, ← smul_sub]
      have hcs := integral_mul_norm_sq_le_of_integrableOn
        ((measurable_volterraKernel α t₁).sub (measurable_volterraKernel α t₂)
          |>.aestronglyMeasurable) hint_ker
        ((hmeas_slice ω).mono_set hIoo_sub) (hω'.mono_set hIoo_sub)
      have hsub_int :
          (∫ s in Ioo (0 : ℝ) T, volterraKernel α (t₁ : ℝ) s • f s ((st n).proc s.toNNReal ω)) -
          (∫ s in Ioo (0 : ℝ) T, volterraKernel α (t₂ : ℝ) s • f s ((st n).proc s.toNNReal ω)) =
          ∫ s in Ioo (0 : ℝ) T,
            (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) •
              f s ((st n).proc s.toNNReal ω) := by
        have hi1 := (integral_mul_norm_sq_le_of_integrableOn
          (measurable_volterraKernel α t₁).aestronglyMeasurable
          (integrableOn_volterraKernel_sq hα ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩)
          ((hmeas_slice ω).mono_set hIoo_sub) (hω'.mono_set hIoo_sub)).1
        have hi2 := (integral_mul_norm_sq_le_of_integrableOn
          (measurable_volterraKernel α t₂).aestronglyMeasurable
          (integrableOn_volterraKernel_sq hα ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩)
          ((hmeas_slice ω).mono_set hIoo_sub) (hω'.mono_set hIoo_sub)).1
        rw [← integral_sub hi1 hi2]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (sub_smul _ _ _).symm
      rw [hsub_int, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG_pos), mul_pow, inv_pow]
      calc (Real.Gamma α ^ 2)⁻¹ *
            ‖∫ s in Ioo (0 : ℝ) T,
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) •
                f s ((st n).proc s.toNNReal ω)‖ ^ 2
          ≤ (Real.Gamma α ^ 2)⁻¹ *
              (D_ker * ∫ s in Ioo (0 : ℝ) T, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs.2 (by positivity)
        _ = (Real.Gamma α ^ 2)⁻¹ * D_ker *
              ∫ s in Ioo (0 : ℝ) T, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 := by ring
    have hIoo_sub : Ioo (0 : ℝ) T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
    have hprod_oo : Integrable (fun p : ℝ × Ω ↦ ‖f p.1 ((st n).proc p.1.toNNReal p.2)‖ ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) T)).prod P) :=
      hg_prod'.mono_measure (Measure.prod_mono (Measure.restrict_mono hIoo_sub le_rfl) le_rfl)
    have hω_oo_int :
        Integrable (fun ω ↦ ∫ s in Ioo (0 : ℝ) T, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2) P := by
      refine ((integrable_prod_iff' hprod_oo.aestronglyMeasurable).mp hprod_oo).2.congr
        (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ Real.norm_of_nonneg (sq_nonneg _)
    have hswap_oo :=
      (integral_integral_swap (f := fun s ω ↦ ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2) hprod_oo).symm
    have h1_oo : (∫ s in Ioo (0 : ℝ) T, ∫ ω, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P) ≤
        ∫ _ in Ioo (0 : ℝ) T, M :=
      setIntegral_mono_on (hf_s_int.mono_set hIoo_sub)
        (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs ↦
          (hM_pt s (hIoo_sub hs)).1
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le T.coe_nonneg, sub_zero,
      mul_comm] at h1_oo
    have hB_le :
        (∫ ω, (∫ s in Ioo (0 : ℝ) T, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2) ∂P) ≤ M * (T : ℝ) := by
      rw [hswap_oo]; exact h1_oo
    have hm := integral_mono_ae hd_diff_int
      (hω_oo_int.const_mul ((Real.Gamma α ^ 2)⁻¹ * D_ker)) hae_ω
    rw [integral_const_mul] at hm
    calc ∫ ω, ‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ ^ 2 ∂P
        ≤ ((Real.Gamma α ^ 2)⁻¹ * D_ker) *
            (∫ ω, (∫ s in Ioo (0 : ℝ) T, ‖f s ((st n).proc s.toNNReal ω)‖ ^ 2) ∂P) := hm
      _ ≤ ((Real.Gamma α ^ 2)⁻¹ * D_ker) * (M * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = (Real.Gamma α ^ 2)⁻¹ * M * (T : ℝ) * D_ker := by ring
  have hn_ker_le :
      ∫ ω, ‖(st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω‖ ^ 2 ∂P ≤
        (Real.Gamma α ^ 2)⁻¹ * M * D_ker := by
    let v : ℝ≥0 → ℝ≥0 → Ω → H := fun t ↦ volterraDiffusionIntegrand α σ (st n).proc t
    have hv_prog (t : ℝ≥0) : IsStronglyProgressiveOn ℱ T (v t) := by
      intro r hr
      let mP : MeasurableSpace (Iic r × Ω) := Subtype.instMeasurableSpace.prod (ℱ r)
      have hfst : @Measurable (Iic r × Ω) ℝ≥0 mP _ (fun p : Iic r × Ω ↦ p.1.val) :=
        measurable_subtype_coe.comp (@measurable_fst (Iic r) Ω _ (ℱ r))
      have hsc : @Measurable (Iic r × Ω) ℝ mP _
          (fun p ↦ if (p.1.val : ℝ) < (t : ℝ)
            then ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α else 0) :=
        Measurable.ite (MeasurableSet.preimage measurableSet_Iio
          (NNReal.continuous_coe.measurable.comp hfst))
          (((measurable_const.sub (NNReal.continuous_coe.measurable.comp hfst)).pow_const
            (α - 1)).div_const _)
          measurable_const
      have heq : (fun p : Iic r × Ω ↦ v t p.1 p.2) =
          fun p : Iic r × Ω ↦
            (if (p.1.val : ℝ) < (t : ℝ) then ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α
              else 0) • σ (p.1 : ℝ) ((st n).proc p.1 p.2) := by
        ext p; simp [v, volterraDiffusionIntegrand_def]
      rw [heq]; exact hsc.stronglyMeasurable.smul (hσ_prog r hr)
    have hv_s_int {t : ℝ≥0} (ht : t ≤ T) :
        IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖v t s.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) T) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      refine (((integrableOn_volterraKernel_sq hα
        ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩).const_mul
        ((Real.Gamma α ^ 2)⁻¹ * M)).mono' ?_
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
      · have hsm : AEStronglyMeasurable (fun s : ℝ ↦ ∫ ω, ‖v t s.toNNReal ω‖ ^ 2 ∂P)
            (volume.restrict (Icc (0 : ℝ) T)) := by
          have hsp : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖v t s ω‖ ^ 2) :=
            fun r hr ↦ ((hv_prog t r hr).norm).pow 2
          have h1 : StronglyMeasurable
              (fun s : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator (fun r ↦ ‖v t r.toNNReal ω‖ ^ 2) s ∂P) :=
            hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
          exact h1.aestronglyMeasurable.restrict.congr
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs' ↦
              integral_congr_ae (Eventually.of_forall fun ω ↦ by
                dsimp only; rw [Set.indicator_of_mem hs']))
        exact hsm.mono_set Ioo_subset_Icc_self
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hs' : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
        have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs'.1
        by_cases hst : s.toNNReal < t
        · have hst' : s < (t : ℝ) := by rwa [← NNReal.coe_lt_coe, hcoe] at hst
          have heq : (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) =
              fun ω ↦ (((t : ℝ) - s) ^ (α - 1) / Real.Gamma α) ^ 2 *
                ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 := by
            ext ω; simp only [v, volterraDiffusionIntegrand_def, hst, ↓reduceIte, hcoe, norm_smul,
              Real.norm_eq_abs, mul_pow, sq_abs]
          rw [heq, integral_const_mul]
          have hker : (((t : ℝ) - s) ^ (α - 1) / Real.Gamma α) ^ 2 =
              (Real.Gamma α ^ 2)⁻¹ * (volterraKernel α (t : ℝ) s) ^ 2 := by
            have hite : (if s < (t : ℝ) then ((t : ℝ) - s) ^ (α - 1) else 0) =
                ((t : ℝ) - s) ^ (α - 1) := by simp only [hst', ↓reduceIte]
            rw [volterraKernel_def, hite]; ring
          rw [hker]
          calc ((Real.Gamma α ^ 2)⁻¹ * (volterraKernel α (t : ℝ) s) ^ 2) *
                ∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P
              ≤ ((Real.Gamma α ^ 2)⁻¹ * (volterraKernel α (t : ℝ) s) ^ 2) * M :=
                mul_le_mul_of_nonneg_left (hM_pt s hs').2 (by positivity)
            _ = (Real.Gamma α ^ 2)⁻¹ * M * (volterraKernel α (t : ℝ) s) ^ 2 := by ring
        · have heq : (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
            ext ω; simp [v, volterraDiffusionIntegrand_def, hst]
          rw [heq, integral_zero]; positivity
    have hdiag_eq {t : ℝ≥0} (ht : t ≤ T) : (st n).wiener t t =ᵐ[P] (st n).wiener t T := by
      have hinc := wienerIntegral_increment_isometry hW ht le_rfl (hv_prog t) ((st n).isWiener t ht)
        (fun s hs ↦ by
          have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
          by_cases hst : s.toNNReal < t
          · have heq : (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) =
                fun ω ↦ (((t : ℝ) - s) ^ (α - 1) / Real.Gamma α) ^ 2 *
                  ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 := by
              ext ω; simp only [v, volterraDiffusionIntegrand_def, hst, ↓reduceIte, hcoe, norm_smul,
                Real.norm_eq_abs, mul_pow, sq_abs]
            rw [heq]; exact (hpt s hs).2.1.const_mul _
          · have heq : (fun ω ↦ ‖v t s.toNNReal ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
              ext ω; simp [v, volterraDiffusionIntegrand_def, hst]
            rw [heq]; exact integrable_zero Ω ℝ P)
        (hv_s_int ht)
      rw [integral_Icc_eq_integral_Ioo] at hinc
      have hzero_int : (∫ s in Ioo (t : ℝ) T, ∫ ω, ‖v t s.toNNReal ω‖ ^ 2 ∂P) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s (t.coe_nonneg.trans hs.1.le)
        have hnot : ¬ (s.toNNReal < t) := by rw [← NNReal.coe_lt_coe, hcoe]; exact hs.1.not_gt
        simp [v, volterraDiffusionIntegrand_def, hnot]
      rw [hzero_int] at hinc
      have heq0 : ∫ ω, ‖(st n).wiener t T ω - (st n).wiener t t ω‖ ^ 2 ∂P = 0 :=
        le_antisymm hinc (integral_nonneg fun _ ↦ sq_nonneg _)
      have hint_diff : Integrable (fun ω ↦ ‖(st n).wiener t T ω - (st n).wiener t t ω‖ ^ 2) P :=
        ((((st n).isWiener t ht).2.2.2.2.1.memLp_eval le_rfl).sub
          (((st n).isWiener t ht).2.2.2.2.1.memLp_eval ht)).norm.integrable_sq
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_diff).mp heq0] with ω hω
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm
    have hae_sub : (fun ω ↦ ‖(st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖(st n).wiener t₁ T ω - (st n).wiener t₂ T ω‖ ^ 2 := by
      filter_upwards [hdiag_eq ht₁, hdiag_eq ht₂] with ω h1 h2; rw [h1, h2]
    rw [integral_congr_ae hae_sub,
      wienerIntegral_sub_isometry hW (hv_prog t₁) (hv_prog t₂)
        ((st n).isWiener t₁ ht₁) ((st n).isWiener t₂ ht₂) T le_rfl,
      integral_Icc_eq_integral_Ioo]
    have hdom_cc : IntegrableOn
        (fun s : ℝ ↦ 2 * ((∫ ω, ‖v t₁ s.toNNReal ω‖ ^ 2 ∂P) +
          (∫ ω, ‖v t₂ s.toNNReal ω‖ ^ 2 ∂P))) (Icc (0 : ℝ) T) :=
      ((hv_s_int ht₁).add (hv_s_int ht₂)).const_mul 2
    have hint_diff_s : IntegrableOn
        (fun s : ℝ ↦ ∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P) (Ioo (0 : ℝ) T) :=
      (hdom_cc.mono_set Ioo_subset_Icc_self).mono'
        (by
          have hsm : AEStronglyMeasurable
              (fun s : ℝ ↦ ∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P)
              (volume.restrict (Icc (0 : ℝ) T)) := by
            have hsp : IsStronglyProgressiveOn ℱ T
                (fun s ω ↦ ‖v t₁ s ω - v t₂ s ω‖ ^ 2) :=
              fun r hr ↦ (((hv_prog t₁ r hr).sub (hv_prog t₂ r hr)).norm).pow 2
            have h1 : StronglyMeasurable
                (fun s : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator
                  (fun r ↦ ‖v t₁ r.toNNReal ω - v t₂ r.toNNReal ω‖ ^ 2) s ∂P) :=
              hsp.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
            exact h1.aestronglyMeasurable.restrict.congr
              (ae_restrict_of_forall_mem measurableSet_Icc fun s hs' ↦
                integral_congr_ae (Eventually.of_forall fun ω ↦ by
                  dsimp only; rw [Set.indicator_of_mem hs']))
          exact hsm.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          have hs' : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
          have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs'.1
          have hmk : @Measurable Ω (Iic s.toNNReal × Ω) (ℱ s.toNNReal)
              (Subtype.instMeasurableSpace.prod (ℱ s.toNNReal))
              (fun ω ↦ (⟨s.toNNReal, le_rfl⟩, ω)) :=
            Measurable.prodMk measurable_const (@measurable_id Ω (ℱ s.toNNReal))
          have hσ_sm : StronglyMeasurable[ℱ s.toNNReal]
              (fun ω ↦ σ s ((st n).proc s.toNNReal ω)) := by
            simpa only [Function.comp_def, hcoe] using
              (hσ_prog s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs'.2)).comp_measurable hmk
          have hv_sm (t : ℝ≥0) :
              StronglyMeasurable[ℱ s.toNNReal] (fun ω ↦ v t s.toNNReal ω) := by
            have heq : (fun ω ↦ v t s.toNNReal ω) =
                fun ω ↦
                  (if s.toNNReal < t then ((t : ℝ) - s) ^ (α - 1) / Real.Gamma α else 0) •
                    σ s ((st n).proc s.toNNReal ω) := by
              ext ω; simp [v, volterraDiffusionIntegrand_def, hcoe]
            rw [heq]; exact hσ_sm.const_smul _
          have hm1 : MemLp (fun ω ↦ v t₁ s.toNNReal ω) 2 P :=
            memLp_two_iff_integrable_sq_norm
              ((hv_sm t₁).mono (ℱ.le _) |>.aestronglyMeasurable) |>.mpr
              (by
                by_cases hst : s.toNNReal < t₁
                · have heq : (fun ω ↦ ‖v t₁ s.toNNReal ω‖ ^ 2) =
                      fun ω ↦ (((t₁ : ℝ) - s) ^ (α - 1) / Real.Gamma α) ^ 2 *
                        ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 := by
                    ext ω; simp only [v, volterraDiffusionIntegrand_def, hst, ↓reduceIte, hcoe,
                      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
                  rw [heq]; exact (hpt s hs').2.1.const_mul _
                · have heq : (fun ω ↦ ‖v t₁ s.toNNReal ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
                    ext ω; simp [v, volterraDiffusionIntegrand_def, hst]
                  rw [heq]; exact integrable_zero Ω ℝ P)
          have hm2 : MemLp (fun ω ↦ v t₂ s.toNNReal ω) 2 P :=
            memLp_two_iff_integrable_sq_norm
              ((hv_sm t₂).mono (ℱ.le _) |>.aestronglyMeasurable) |>.mpr
              (by
                by_cases hst : s.toNNReal < t₂
                · have heq : (fun ω ↦ ‖v t₂ s.toNNReal ω‖ ^ 2) =
                      fun ω ↦ (((t₂ : ℝ) - s) ^ (α - 1) / Real.Gamma α) ^ 2 *
                        ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 := by
                    ext ω; simp only [v, volterraDiffusionIntegrand_def, hst, ↓reduceIte, hcoe,
                      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
                  rw [heq]; exact (hpt s hs').2.1.const_mul _
                · have heq : (fun ω ↦ ‖v t₂ s.toNNReal ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
                    ext ω; simp [v, volterraDiffusionIntegrand_def, hst]
                  rw [heq]; exact integrable_zero Ω ℝ P)
          dsimp only [Pi.add_apply]
          rw [← integral_add hm1.norm.integrable_sq hm2.norm.integrable_sq, ← integral_const_mul]
          refine integral_mono (hm1.sub hm2).norm.integrable_sq
            ((hm1.norm.integrable_sq.add hm2.norm.integrable_sq).const_mul 2) fun ω ↦ ?_
          dsimp only [Pi.add_apply]
          have hsub := norm_sub_le (v t₁ s.toNNReal ω) (v t₂ s.toNNReal ω)
          have h1 : ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ≤
              (‖v t₁ s.toNNReal ω‖ + ‖v t₂ s.toNNReal ω‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsub 2
          nlinarith [sq_nonneg (‖v t₁ s.toNNReal ω‖ - ‖v t₂ s.toNNReal ω‖)])
    have hint_rhs : IntegrableOn
        (fun s : ℝ ↦ (Real.Gamma α ^ 2)⁻¹ * M *
          (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2)
        (Ioo (0 : ℝ) T) := by
      refine (((integrableOn_volterraKernel_sq hα ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩).add
        (integrableOn_volterraKernel_sq hα
          ⟨t₂.coe_nonneg, NNReal.coe_le_coe.mpr ht₂⟩)).const_mul
        (2 * ((Real.Gamma α ^ 2)⁻¹ * M))).mono'
        (((measurable_volterraKernel α t₁).sub (measurable_volterraKernel α t₂)).pow_const 2
          |>.aestronglyMeasurable.const_mul ((Real.Gamma α ^ 2)⁻¹ * M))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      dsimp only [Pi.add_apply]
      have hsq_le : (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 ≤
          2 * ((volterraKernel α (t₁ : ℝ) s) ^ 2 + (volterraKernel α (t₂ : ℝ) s) ^ 2) := by
        nlinarith [sq_nonneg (volterraKernel α (t₁ : ℝ) s + volterraKernel α (t₂ : ℝ) s)]
      calc (Real.Gamma α ^ 2)⁻¹ * M *
            (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2
          ≤ (Real.Gamma α ^ 2)⁻¹ * M *
              (2 * ((volterraKernel α (t₁ : ℝ) s) ^ 2 + (volterraKernel α (t₂ : ℝ) s) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 2 * ((Real.Gamma α ^ 2)⁻¹ * M) *
              ((volterraKernel α (t₁ : ℝ) s) ^ 2 + (volterraKernel α (t₂ : ℝ) s) ^ 2) := by ring
    have hmono : (∫ s in Ioo (0 : ℝ) T, ∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P) ≤
        ∫ s in Ioo (0 : ℝ) T, (Real.Gamma α ^ 2)⁻¹ * M *
          (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 := by
      refine setIntegral_mono_on hint_diff_s hint_rhs measurableSet_Ioo fun s hs ↦ ?_
      have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have hdiff_pt (ω : Ω) :
          v t₁ s.toNNReal ω - v t₂ s.toNNReal ω =
            ((Real.Gamma α)⁻¹ * (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s)) •
              σ s ((st n).proc s.toNNReal ω) := by
        have h1 : v t₁ s.toNNReal ω =
            ((Real.Gamma α)⁻¹ * volterraKernel α (t₁ : ℝ) s) • σ s ((st n).proc s.toNNReal ω) := by
          by_cases hst : s < (t₁ : ℝ)
          · have hst' : s.toNNReal < t₁ := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp only [v, volterraDiffusionIntegrand_def, hst', ↓reduceIte,
              volterraKernel_def, hst, hcoe]
            ring_nf
          · have hst' : ¬ (s.toNNReal < t₁) := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp [v, volterraDiffusionIntegrand_def, hst', volterraKernel_def, hst]
        have h2 : v t₂ s.toNNReal ω =
            ((Real.Gamma α)⁻¹ * volterraKernel α (t₂ : ℝ) s) • σ s ((st n).proc s.toNNReal ω) := by
          by_cases hst : s < (t₂ : ℝ)
          · have hst' : s.toNNReal < t₂ := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp only [v, volterraDiffusionIntegrand_def, hst', ↓reduceIte,
              volterraKernel_def, hst, hcoe]
            ring_nf
          · have hst' : ¬ (s.toNNReal < t₂) := by rw [← NNReal.coe_lt_coe, hcoe]; exact hst
            simp [v, volterraDiffusionIntegrand_def, hst', volterraKernel_def, hst]
        rw [h1, h2, ← sub_smul]; congr 1; ring
      have heq_int : (∫ ω, ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2 ∂P) =
          ((Real.Gamma α ^ 2)⁻¹ *
            (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
          (∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P) := by
        have hfn : (fun ω ↦ ‖v t₁ s.toNNReal ω - v t₂ s.toNNReal ω‖ ^ 2) =
            fun ω ↦ ((Real.Gamma α ^ 2)⁻¹ *
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
              ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 := by
          ext ω
          rw [hdiff_pt ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow]
        rw [hfn, integral_const_mul]
      rw [heq_int]
      calc ((Real.Gamma α ^ 2)⁻¹ *
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) *
            (∫ ω, ‖σ s ((st n).proc s.toNNReal ω)‖ ^ 2 ∂P)
          ≤ ((Real.Gamma α ^ 2)⁻¹ *
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2) * M :=
            mul_le_mul_of_nonneg_left (hM_pt s (Ioo_subset_Icc_self hs)).2 (by positivity)
        _ = (Real.Gamma α ^ 2)⁻¹ * M *
              (volterraKernel α (t₁ : ℝ) s - volterraKernel α (t₂ : ℝ) s) ^ 2 := by ring
    rwa [integral_const_mul] at hmono
  dsimp only [picardIter, D_ker]
  calc ∫ ω, ‖(st (n + 1)).proc t₁ ω - (st (n + 1)).proc t₂ ω‖ ^ 2 ∂P
      ≤ 2 * (∫ ω,
          ‖driftVolterra α f (st n).proc t₁ ω - driftVolterra α f (st n).proc t₂ ω‖ ^ 2 ∂P) +
        2 * (∫ ω, ‖(st n).wiener t₁ t₁ ω - (st n).wiener t₂ t₂ ω‖ ^ 2 ∂P) := h2_split
    _ ≤ 2 * ((Real.Gamma α ^ 2)⁻¹ * M * (T : ℝ) * D_ker) +
        2 * ((Real.Gamma α ^ 2)⁻¹ * M * D_ker) :=
        add_le_add (mul_le_mul_of_nonneg_left hd_ker_le (by norm_num))
          (mul_le_mul_of_nonneg_left hn_ker_le (by norm_num))
    _ ≤ K_eq * D_ker := by
        dsimp only [K_eq]
        have h1 : 2 * ((Real.Gamma α ^ 2)⁻¹ * M * (T : ℝ) * D_ker) +
            2 * ((Real.Gamma α ^ 2)⁻¹ * M * D_ker) =
            (2 * (Real.Gamma α ^ 2)⁻¹ * M * ((T : ℝ) + 1)) * D_ker := by ring
        have hnonneg : 0 ≤ (Real.Gamma α ^ 2)⁻¹ * M * ((T : ℝ) + 1) := by positivity
        rw [h1]
        exact mul_le_mul_of_nonneg_right (by linarith) hD_nn

end SolutionAndPicard

end Papers.arxiv_1611_07618
