module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_01845.GaussianIntegral
public import Papers.arxiv_1610_01845.SinglePhase

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Papers.arxiv_1610_01845.PhaseTransitionEstimates

/-!
# Limiting Pressure, Subcritical Strip, and Supercritical Phase Coexistence (`arXiv:1610.01845v4`)

Formalization of the limiting grand-canonical pressure on single-phase domains, asymptotics of the
inverse chemical potential `μ̄(y)`, the subcritical single-phase strip, and supercritical phase
coexistence with disjoint single-phase domains sharing a boundary coexistence point from Sections
1 and 2.3–2.4 of Yu. V. Kozitsky, M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a
Curie-Weiss system with binary interactions* (`arXiv:1610.01845v4`).

## Main declarations

- **Limiting pressure on single-phase domains**:
  `limitingPressure_tendsto_and_contDiffOn`, `limitingPressure_tendsto_finiteVolumePressure`.
- **Asymptotics of `x̄` and `μ̄` and large-`p` counterexample**:
  `tendsto_xBar_nhdsWithin_zero`, `tendsto_xBar_atTop`, `tendsto_muBar_nhdsWithin_zero`,
  `tendsto_muBar_atTop`, `exists_arbitrarily_large_y_deriv_muBar_neg`.
- **Subcritical single-phase strip**:
  `isSinglePhasePoint_of_le_sub`, `isSinglePhaseDomain_subcriticalStrip`,
  `exists_subcritical_singlePhaseDomain`.
- **Supercritical phase coexistence and disjoint single-phase domains**:
  `exists_phaseCoexistence_and_disjoint_singlePhaseDomains`, `exists_phaseCoexistencePoint`.

## Source correspondence

- `Dobush_cor.tex` (§1, §2.3, §2.4):
  - Proposition 2.4 (lines 684–696, Eq. `(2.27)`):
    `limitingPressure_tendsto_and_contDiffOn`, `limitingPressure_tendsto_finiteVolumePressure`.
  - Unnumbered display in proof of Theorem 2.2 (lines 887–891):
    `tendsto_xBar_nhdsWithin_zero`, `tendsto_xBar_atTop`, `tendsto_muBar_nhdsWithin_zero`,
    `tendsto_muBar_atTop`.
  - Theorem 2.1 (lines 151–157 and 737–741):
    `isSinglePhasePoint_of_le_sub`, `isSinglePhaseDomain_subcriticalStrip`,
    `exists_subcritical_singlePhaseDomain` (proving both that `{(p, μ) : p ∈ (0, p₀)}` is an open
    connected single-phase domain as in §1, line 152, and that every point with `p ∈ (0, p₀]` is a
    single-phase point as in Theorem 2.1, line 740).
  - Theorem 2.2 (lines 158–165, 873–878, and 1005–1025):
    `exists_phaseCoexistence_and_disjoint_singlePhaseDomains`, `exists_phaseCoexistencePoint`.
  - Proof-route note: Eqs. `(2.40)`–`(2.41)`, `(2.45)`, and `(2.49)` fail for large `p`, as
    witnessed by `exists_arbitrarily_large_y_deriv_muBar_neg`; Theorem 2.1 is proved via the
    uniform Bochner variance bound (`FreeEnergyBochner`), and Theorem 2.2 via coercivity,
    supermodularity, and isolated zeros of `1 - p φ₂`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Nat

namespace Papers.arxiv_1610_01845

/-! ### 1. Limiting pressure on single-phase domains -/

/-- Limiting dimensionless pressure in the partition-independent model: on any single-phase domain
`R`, `(p, μ) ↦ limitingPressure a v p μ` is smooth (`C^⊤`), equals `lim_{N → ∞} P_N(p, μ)`, and
satisfies `limitingPressure a v p μ = v⁻¹ * E(ȳ(p, μ), p, μ)` for `1 < a` and `0 < v`. -/
theorem limitingPressure_tendsto_and_contDiffOn {a v : ℝ} (ha : 1 < a) (hv : 0 < v)
    {R : Set (ℝ × ℝ)} (hR : IsSinglePhaseDomain a v R) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ limitingPressure a v q.1 q.2) R ∧
      (∀ q ∈ R,
        Tendsto (fun N : ℕ ↦ modelFiniteVolumePressure N a v q.1 q.2) atTop
          (𝓝 (limitingPressure a v q.1 q.2)) ∧
        limitingPressure a v q.1 q.2 = v⁻¹ * freeEnergy a v (optimalY a v q.1 q.2) q.1 q.2) := by
  have hR_sub : R ⊆ singlePhaseSet a v := ((isSinglePhaseDomain_iff a v R).mp hR).2.2.2
  refine ⟨(contDiffOn_limitingPressure ha hv.le).mono hR_sub, fun q hq ↦ ?_⟩
  have hsp : IsSinglePhasePoint a v q.1 q.2 := mem_singlePhaseSet.mp (hR_sub hq)
  have hmax : IsMaxOn (fun y ↦ freeEnergy a v y q.1 q.2) Set.univ (optimalY a v q.1 q.2) :=
    optimalY_isMaxOn_of_isSinglePhasePoint hsp
  have htend := tendsto_modelFiniteVolumePressure ha hv hsp.1 q.2 hmax
  rw [one_div, ← limitingPressure_def] at htend
  exact ⟨htend, limitingPressure_def a v q.1 q.2⟩

/-- Limiting dimensionless pressure along a partition sequence `P : ∀ N, CellPartition d (N + 1) c`:
on any single-phase domain `R` for cell volume `c ^ d`, `(p, μ) ↦ limitingPressure a (c ^ d) p μ`
is smooth (`C^⊤`), equals `lim_{N → ∞} (P N).finiteVolumePressure a p μ`, and satisfies
`limitingPressure a (c ^ d) p μ = (c ^ d)⁻¹ * E(ȳ(p, μ), p, μ)` for `1 < a` and `d ≥ 1`. -/
theorem limitingPressure_tendsto_finiteVolumePressure {d : ℕ} [NeZero d] {c a : ℝ} (ha : 1 < a)
    (P : ∀ N : ℕ, CellPartition d (N + 1) c) {R : Set (ℝ × ℝ)}
    (hR : IsSinglePhaseDomain a (c ^ d) R) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ limitingPressure a (c ^ d) q.1 q.2) R ∧
      (∀ q ∈ R,
        Tendsto (fun N : ℕ ↦ (P N).finiteVolumePressure a q.1 q.2) atTop
          (𝓝 (limitingPressure a (c ^ d) q.1 q.2)) ∧
        limitingPressure a (c ^ d) q.1 q.2 =
          (c ^ d)⁻¹ * freeEnergy a (c ^ d) (optimalY a (c ^ d) q.1 q.2) q.1 q.2) := by
  have hv : 0 < c ^ d := pow_pos (P 0).c_pos d
  have hR_sub : R ⊆ singlePhaseSet a (c ^ d) := ((isSinglePhaseDomain_iff a (c ^ d) R).mp hR).2.2.2
  refine ⟨(contDiffOn_limitingPressure ha hv.le).mono hR_sub, fun q hq ↦ ?_⟩
  have hsp : IsSinglePhasePoint a (c ^ d) q.1 q.2 := mem_singlePhaseSet.mp (hR_sub hq)
  have hmax :
      IsMaxOn (fun y ↦ freeEnergy a (c ^ d) y q.1 q.2) Set.univ (optimalY a (c ^ d) q.1 q.2) :=
    optimalY_isMaxOn_of_isSinglePhasePoint hsp
  have htend := tendsto_finiteVolumePressure P ha hsp.1 q.2 hmax
  rw [one_div, ← limitingPressure_def] at htend
  exact ⟨htend, limitingPressure_def a (c ^ d) q.1 q.2⟩

/-! ### 2. Asymptotics of `xBar` and `muBar`, and large-`p` counterexample -/

/-- Left-endpoint divergence `xBar a v p y → -∞` as `y → 0⁺` for `0 < a`, `0 < v`, `0 < p`. -/
theorem tendsto_xBar_nhdsWithin_zero {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (xBar a v p) (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]
  intro B
  have hy₀ : 0 < p * phi₁ a v B p := mul_pos hp (pos_phi₁ hv (mul_pos ha hp).le B)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy₀)] with
    y hy_pos hy_lt
  have hlt := strictMonoOn_xBar ha hv hp hy_pos hy₀ hy_lt
  rw [xBar_mul_phi₁ ha hv hp B] at hlt
  exact hlt.le

/-- Right-tail divergence `xBar a v p y → +∞` as `y → +∞` for `0 < a`, `0 < v`, `0 < p`. -/
theorem tendsto_xBar_atTop {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (xBar a v p) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  let y₀ : ℝ := p * phi₁ a v B p
  have hy₀ : 0 < y₀ := mul_pos hp (pos_phi₁ hv (mul_pos ha hp).le B)
  filter_upwards [eventually_ge_atTop y₀] with y hy_ge
  have hy_pos : 0 < y := lt_of_lt_of_le hy₀ hy_ge
  have hle := (strictMonoOn_xBar ha hv hp).monotoneOn hy₀ hy_pos hy_ge
  rwa [xBar_mul_phi₁ ha hv hp B] at hle

/-- Left-endpoint divergence `muBar a v p y → -∞` as `y → 0⁺` for `0 < a`, `0 < v`, `0 < p`. -/
theorem tendsto_muBar_nhdsWithin_zero {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (muBar a v p) (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]
  intro B
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_xBar_nhdsWithin_zero ha hv hp).eventually (eventually_le_atBot B)] with y hy_pos hx_le
  rw [muBar_def]
  have hy0 : 0 < y := hy_pos
  linarith

/-- Right-tail divergence `muBar a v p y → +∞` as `y → +∞` for `1 < a`, `0 < v`, `0 < p`. -/
theorem tendsto_muBar_atTop {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (muBar a v p) atTop atTop := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hcomp : Tendsto (fun y ↦ xBar a v p y - p * phi₁ a v (xBar a v p y) p) atTop atTop :=
    (tendsto_sub_mul_phi₁_atTop ha hv hp).comp (tendsto_xBar_atTop ha0 hv hp)
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [muBar_def, mul_phi₁_xBar ha0 hv hp hy]

/-- Counterexample showing `deriv (muBar 2 1 10) y < 0` for arbitrarily large `y > 0`
(witnessing failure of monotonic large-`y` estimates for `muBar` at `a = 2`, `v = 1`, `p = 10`). -/
theorem exists_arbitrarily_large_y_deriv_muBar_neg :
    ∀ Y : ℝ, ∃ y ≥ Y, 0 < y ∧ deriv (muBar 2 1 10) y < 0 := by
  intro Y
  let Y₀ : ℝ := max Y 1
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hY_le : Y ≤ Y₀ := le_max_left _ _
  obtain ⟨x, hxR, hphi_gt, _⟩ :=
    exists_arbitrarily_large_x_mul_phi₂_gt_one (xBar 2 1 10 Y₀)
  let y : ℝ := 10 * phi₁ 2 1 x 10
  have hy_pos : 0 < y :=
    mul_pos (by norm_num) (pos_phi₁ (by norm_num) (by norm_num) x)
  have hmono := (strictMono_mul_phi₁ (a := 2) (v := 1) (p := 10)
    (by norm_num) (by norm_num) (by norm_num)).monotone hxR
  rw [mul_phi₁_xBar (by norm_num) (by norm_num) (by norm_num) hY₀_pos] at hmono
  have hx_eq : xBar 2 1 10 y = x :=
    xBar_mul_phi₁ (a := 2) (v := 1) (p := 10) (by norm_num) (by norm_num) (by norm_num) x
  have hd := (hasDerivAt_muBar (a := 2) (v := 1) (p := 10)
    (by norm_num) (by norm_num) (by norm_num) hy_pos).1
  have hderiv : deriv (muBar 2 1 10) y = 1 / (10 * phi₂ 2 1 x 10) - 1 := by
    rw [hd.deriv, hx_eq]
  have hdiv_lt : 1 / (10 * phi₂ 2 1 x 10) < 1 := (div_lt_one (by linarith)).mpr hphi_gt
  exact ⟨y, hY_le.trans hmono, hy_pos, by linarith⟩

/-! ### 3. Subcritical single-phase strip -/

/-- Every point `(p, μ)` with `1 < a`, `0 < v`, and `0 < p ≤ (a - 1) / a` is a single-phase
point. -/
theorem isSinglePhasePoint_of_le_sub {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (hp_le : p ≤ (a - 1) / a) (μ : ℝ) : IsSinglePhasePoint a v p μ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨y₀, hy₀⟩ := exists_isMaxOn_freeEnergy ha hv.le hp μ
  have hsub_eq : ∀ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y →
      (y + μ) - p * phi₁ a v (y + μ) p = μ := fun y hy ↦ by
    have hE1 := freeEnergyDeriv₁_eq_zero_of_isMaxOn hv.le (mul_pos ha0 hp).le hy
    rw [freeEnergyDeriv₁_eq_neg_add_phi₁] at hE1
    have hp_mul : -(y) + p * phi₁ a v (y + μ) p = 0 := by
      have hmul := congrArg (p * ·) hE1
      rw [mul_zero] at hmul
      calc -(y) + p * phi₁ a v (y + μ) p = p * (-(y / p) + phi₁ a v (y + μ) p) := by
            field_simp [hp.ne']
        _ = 0 := hmul
    linarith
  have huniq : ∀ y' : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y' → y' = y₀ := by
    intro y' hy'
    have hinj := (strictMono_sub_mul_phi₁_of_le_sub ha hv hp hp_le).injective
    have heq : y' + μ = y₀ + μ := hinj ((hsub_eq y' hy').trans (hsub_eq y₀ hy₀).symm)
    linarith
  have hphi₂_lt : p * phi₂ a v (y₀ + μ) p < 1 :=
    mul_phi₂_lt_one_of_le_sub ha hv hp hp_le (y₀ + μ)
  have hE2_lt : freeEnergyDeriv₂ a v y₀ p μ < 0 := by
    rw [freeEnergyDeriv₂_def]
    have hlt : phi₂ a v (y₀ + μ) p < 1 / p := (lt_div_iff₀' hp).mpr hphi₂_lt
    linarith
  exact (isSinglePhasePoint_iff a v p μ).mpr ⟨hp, y₀, hy₀, huniq, hE2_lt⟩

/-- For `1 < a`, `0 < v`, and `0 < p₀ ≤ (a - 1) / a`, the open vertical strip
`{(p, μ) : p ∈ (0, p₀), μ ∈ ℝ}` is a single-phase domain. -/
theorem isSinglePhaseDomain_subcriticalStrip {a v p₀ : ℝ} (ha : 1 < a) (hv : 0 < v)
    (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ (a - 1) / a) :
    IsSinglePhaseDomain a v {q : ℝ × ℝ | q.1 ∈ Set.Ioo 0 p₀} := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Set.Ioo 0 p₀}
  have hS_eq : S = Set.Ioo (0 : ℝ) p₀ ×ˢ (Set.univ : Set ℝ) := by ext q; simp [S]
  have hS_open : IsOpen S := isOpen_Ioo.preimage continuous_fst
  have hS_ne : S.Nonempty := ⟨(p₀ / 2, 0), ⟨half_pos hp₀, half_lt_self hp₀⟩⟩
  have hS_conn : IsConnected S := by
    rw [hS_eq]
    exact ((convex_Ioo (0 : ℝ) p₀).prod convex_univ).isConnected
      ⟨(p₀ / 2, 0), ⟨half_pos hp₀, half_lt_self hp₀⟩, trivial⟩
  have hS_sub : S ⊆ singlePhaseSet a v := fun q hq ↦ by
    rw [mem_singlePhaseSet]
    exact isSinglePhasePoint_of_le_sub ha hv hq.1 (hq.2.le.trans hp₀_le) q.2
  exact (isSinglePhaseDomain_iff a v S).mpr ⟨hS_open, hS_ne, hS_conn, hS_sub⟩

/-- Existence of a subcritical threshold `p₀ > 0` such that `{(p, μ) : p ∈ (0, p₀)}` is a
single-phase domain and every `(p, μ)` with `p ∈ (0, p₀]` is a single-phase point. -/
theorem exists_subcritical_singlePhaseDomain {a v : ℝ} (ha : 1 < a) (hv : 0 < v) :
    ∃ p₀ > 0, IsSinglePhaseDomain a v {q : ℝ × ℝ | q.1 ∈ Set.Ioo 0 p₀} ∧
      ∀ p ∈ Set.Ioc 0 p₀, ∀ μ : ℝ, IsSinglePhasePoint a v p μ := by
  have hp₀ : 0 < (a - 1) / a := div_pos (sub_pos.mpr ha) (lt_trans zero_lt_one ha)
  refine ⟨(a - 1) / a, hp₀, isSinglePhaseDomain_subcriticalStrip ha hv hp₀ le_rfl,
    fun p hp μ ↦ isSinglePhasePoint_of_le_sub ha hv hp.1 hp.2 μ⟩

/-! ### 4. Supercritical phase coexistence and disjoint single-phase domains -/

private lemma strictMono_phi₁ {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    StrictMono (fun x ↦ phi₁ a v x p) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_phi₁ hv.le (mul_pos ha hp).le x).deriv]
  exact pos_phi₂ ha hv hp x

private lemma lt_of_isMaxOn_of_lt {a v p μ₁ μ₂ y₁ y₂ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p)
    (hμ : μ₁ < μ₂) (hy₁ : IsMaxOn (fun t ↦ freeEnergy a v t p μ₁) Set.univ y₁)
    (hy₂ : IsMaxOn (fun t ↦ freeEnergy a v t p μ₂) Set.univ y₂) : y₁ < y₂ := by
  have hap : 0 ≤ a * p := (mul_pos ha hp).le
  have hphi1_mono := strictMono_phi₁ ha hv hp
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt_y
  · have hE1 := freeEnergyDeriv₁_eq_zero_of_isMaxOn hv.le hap hy₁
    have hE2 := freeEnergyDeriv₁_eq_zero_of_isMaxOn hv.le hap hy₂
    rw [freeEnergyDeriv₁_eq_neg_add_phi₁] at hE1 hE2
    rw [heq] at hE2
    have hphi_eq : phi₁ a v (y₁ + μ₁) p = phi₁ a v (y₁ + μ₂) p := by linarith
    exact (hphi1_mono (by linarith : y₁ + μ₁ < y₁ + μ₂)).ne hphi_eq
  · let g : ℝ → ℝ := fun y ↦ freeEnergy a v y p μ₂ - freeEnergy a v y p μ₁
    have hg_mono : StrictMono g := by
      refine strictMono_of_deriv_pos fun y ↦ ?_
      have hd : HasDerivAt g (phi₁ a v (y + μ₂) p - phi₁ a v (y + μ₁) p) y := by
        have h_eq : g = fun y ↦ phi a v (y + μ₂) p - phi a v (y + μ₁) p := funext fun y ↦ by
          dsimp only [g]
          rw [freeEnergy_eq_neg_add_phi, freeEnergy_eq_neg_add_phi]
          ring
        rw [h_eq]
        have hlin2 : HasDerivAt (fun t : ℝ ↦ t + μ₂) 1 y := by
          simpa using (hasDerivAt_id y).add_const μ₂
        have hlin1 : HasDerivAt (fun t : ℝ ↦ t + μ₁) 1 y := by
          simpa using (hasDerivAt_id y).add_const μ₁
        have hd2 : HasDerivAt (fun t ↦ phi a v (t + μ₂) p) (phi₁ a v (y + μ₂) p) y := by
          simpa [Function.comp_def] using
            HasDerivAt.comp y (hasDerivAt_phi hv.le hap (y + μ₂)) hlin2
        have hd1 : HasDerivAt (fun t ↦ phi a v (t + μ₁) p) (phi₁ a v (y + μ₁) p) y := by
          simpa [Function.comp_def] using
            HasDerivAt.comp y (hasDerivAt_phi hv.le hap (y + μ₁)) hlin1
        exact hd2.sub hd1
      rw [hd.deriv]
      exact sub_pos.mpr (hphi1_mono (by linarith))
    have hg_lt : g y₂ < g y₁ := hg_mono hlt_y
    have hmax1 : freeEnergy a v y₂ p μ₁ ≤ freeEnergy a v y₁ p μ₁ := hy₁ trivial
    have hmax2 : freeEnergy a v y₁ p μ₂ ≤ freeEnergy a v y₂ p μ₂ := hy₂ trivial
    dsimp only [g] at hg_lt
    linarith

private lemma freeEnergyDeriv₂_nonpos_of_isMaxOn {a v p y μ : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p)
    (hy : IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y) :
    freeEnergyDeriv₂ a v y p μ ≤ 0 := by
  by_contra hpos
  have hE2 : 0 < freeEnergyDeriv₂ a v y p μ := not_le.mp hpos
  have hE1 : freeEnergyDeriv₁ a v y p μ = 0 := freeEnergyDeriv₁_eq_zero_of_isMaxOn hv hap hy
  have hd1 := hasDerivAt_freeEnergyDeriv₁ hv hap y μ
  have htend : Tendsto (slope (fun t ↦ freeEnergyDeriv₁ a v t p μ) y) (𝓝[≠] y)
      (𝓝 (freeEnergyDeriv₂ a v y p μ)) := hd1.tendsto_slope
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (htend.eventually (Ioi_mem_nhds hE2))
  have hE1_pos : ∀ t ∈ Set.Ioo y (y + δ), 0 < freeEnergyDeriv₁ a v t p μ := fun t ht ↦ by
    have hmem : t ∈ Metric.ball y δ ∩ ({y} : Set ℝ)ᶜ :=
      ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]),
        ht.1.ne'⟩
    have hq : 0 < slope (fun s ↦ freeEnergyDeriv₁ a v s p μ) y t := hδ hmem
    rw [slope_def_field, hE1, sub_zero] at hq
    have hty : 0 < t - y := sub_pos.mpr ht.1
    linarith [(div_pos_iff_of_pos_right hty).mp hq]
  have hcont : ContinuousOn (fun t ↦ freeEnergy a v t p μ) (Set.Icc y (y + δ / 2)) :=
    fun t _ ↦ (hasDerivAt_freeEnergy hv hap t μ).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo y (y + δ / 2),
      HasDerivAt (fun s ↦ freeEnergy a v s p μ) (freeEnergyDeriv₁ a v t p μ) t := fun t _ ↦
    hasDerivAt_freeEnergy hv hap t μ
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_hasDerivAt_eq_slope (fun t ↦ freeEnergy a v t p μ) (fun t ↦ freeEnergyDeriv₁ a v t p μ)
      (by linarith : y < y + δ / 2) hcont hderiv
  have hξ_pos : 0 < freeEnergyDeriv₁ a v ξ p μ :=
    hE1_pos ξ ⟨hξ_mem.1, hξ_mem.2.trans (by linarith)⟩
  have hle_max : freeEnergy a v (y + δ / 2) p μ ≤ freeEnergy a v y p μ := hy trivial
  have hslope_nonpos : (freeEnergy a v (y + δ / 2) p μ - freeEnergy a v y p μ) / (y + δ / 2 - y) ≤
      0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_max) (by linarith)
  linarith

private lemma eventually_isMaxOn_mem_of_isOpen {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ₀ : ℝ) {U : Set ℝ} (hU_open : IsOpen U)
    (hsub : ∀ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ₀) Set.univ y → y ∈ U) :
    ∀ᶠ μ in 𝓝 μ₀, ∀ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y → y ∈ U := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨y₀, hy₀⟩ := exists_isMaxOn_freeEnergy ha hv hp μ₀
  let E₀ : ℝ := freeEnergy a v y₀ p μ₀
  let K : Set (ℝ × ℝ) := {p} ×ˢ Set.Icc (μ₀ - 1) (μ₀ + 1)
  have hK_compact : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hK_pos : ∀ q ∈ K, 0 < q.1 := fun q hq ↦ by simpa [K] using hq.1.symm ▸ hp
  obtain ⟨c, hc, C, hquad⟩ := exists_uniform_quadratic_bound_freeEnergy ha hv hK_compact hK_pos
  let R : ℝ := Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) + 1
  have hR_pos : 0 < R := by positivity
  have hR_quad : -c * R ^ 2 + C < E₀ - 1 := by
    have hs : Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) < R := by linarith
    have hs_nn : 0 ≤ Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) := Real.sqrt_nonneg _
    have hsq : max 0 ((C - (E₀ - 1)) / c) < R ^ 2 := by
      calc max 0 ((C - (E₀ - 1)) / c) = (Real.sqrt (max 0 ((C - (E₀ - 1)) / c))) ^ 2 :=
            (Real.sq_sqrt (le_max_left _ _)).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith) hs
    have hdiv : (C - (E₀ - 1)) / c < R ^ 2 := (le_max_right _ _).trans_lt hsq
    nlinarith [(div_lt_iff₀ hc).mp hdiv]
  let L : Set ℝ := Set.Icc (-R) R \ U
  have hL_compact : IsCompact L := isCompact_Icc.diff hU_open
  have hL_bound : ∃ η > 0, ∀ y ∈ L, freeEnergy a v y p μ₀ ≤ E₀ - 2 * η := by
    by_cases hL_ne : L.Nonempty
    · have hE_cont0 : ContinuousOn (fun y ↦ freeEnergy a v y p μ₀) L :=
        (contDiffOn_freeEnergy ha0.le hv).continuousOn.comp
          (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun _ _ ↦ ⟨trivial, hp, trivial⟩
      obtain ⟨y_star, hy_star, hmax_L⟩ := hL_compact.exists_isMaxOn hL_ne hE_cont0
      have hnot_max : ¬ IsMaxOn (fun t ↦ freeEnergy a v t p μ₀) Set.univ y_star :=
        fun hm ↦ hy_star.2 (hsub y_star hm)
      have hy_star_lt : freeEnergy a v y_star p μ₀ < E₀ := by
        refine lt_of_le_of_ne (hy₀ trivial) fun heq ↦ hnot_max fun t _ ↦ ?_
        change freeEnergy a v t p μ₀ ≤ freeEnergy a v y_star p μ₀
        rw [heq]
        exact hy₀ trivial
      refine ⟨(E₀ - freeEnergy a v y_star p μ₀) / 2, half_pos (sub_pos.mpr hy_star_lt),
        fun y hy ↦ ?_⟩
      have hle_star : freeEnergy a v y p μ₀ ≤ freeEnergy a v y_star p μ₀ := hmax_L hy
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hL_ne
      exact ⟨1, zero_lt_one, fun y hy ↦ by rw [hL_ne] at hy; exact hy.elim⟩
  obtain ⟨η, hη, hL_le⟩ := hL_bound
  let ε' : ℝ := min (1 / 2) (η / 2)
  have hε' : 0 < ε' := lt_min (by norm_num) (half_pos hη)
  let B : Set (ℝ × ℝ) := Set.Icc (μ₀ - 1) (μ₀ + 1) ×ˢ Set.Icc (-R) R
  have hB_compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hE_contB : ContinuousOn (fun q : ℝ × ℝ ↦ freeEnergy a v q.2 p q.1) B :=
    (contDiffOn_freeEnergy ha0.le hv).continuousOn.comp
      (continuous_snd.continuousOn.prodMk (continuousOn_const.prodMk continuous_fst.continuousOn))
      fun _ _ ↦ ⟨trivial, hp, trivial⟩
  obtain ⟨δ₀, hδ₀, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hB_compact.uniformContinuousOn_of_continuous hE_contB) ε' hε'
  have hE0_cont : ContinuousAt (fun μ ↦ freeEnergy a v y₀ p μ) μ₀ :=
    ((contDiffOn_freeEnergy ha0.le hv).continuousOn.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun _ _ ↦ ⟨trivial, hp, trivial⟩).continuousAt Filter.univ_mem
  have hE0_nhds : ∀ᶠ μ in 𝓝 μ₀, E₀ - ε' < freeEnergy a v y₀ p μ :=
    hE0_cont.preimage_mem_nhds (Ioi_mem_nhds (by change E₀ - ε' < E₀; linarith))
  have hball : ∀ᶠ μ in 𝓝 μ₀, μ ∈ Metric.ball μ₀ (min 1 δ₀) :=
    Metric.ball_mem_nhds μ₀ (lt_min zero_lt_one hδ₀)
  filter_upwards [hE0_nhds, hball] with μ hE0_lb hμ_ball y hy_max
  have hdist_1 : |μ - μ₀| < 1 :=
    (by simpa [Real.dist_eq] using Metric.mem_ball.mp hμ_ball : |μ - μ₀| < min 1 δ₀).trans_le
      (min_le_left _ _)
  have hdist_δ₀ : dist μ μ₀ < δ₀ :=
    (Metric.mem_ball.mp hμ_ball).trans_le (min_le_right _ _)
  have hμ_Icc : μ ∈ Set.Icc (μ₀ - 1) (μ₀ + 1) :=
    ⟨by linarith [(abs_lt.mp hdist_1).1], by linarith [(abs_lt.mp hdist_1).2]⟩
  have hy_lb : E₀ - ε' < freeEnergy a v y p μ := hE0_lb.trans_le (hy_max trivial)
  have hy_Icc : y ∈ Set.Icc (-R) R := by
    by_contra hout
    have hR_le : R < |y| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hout
      rcases hout with h | h <;> rw [lt_abs]
      · exact Or.inr (by linarith)
      · exact Or.inl h
    have hsq : R ^ 2 < y ^ 2 := by
      rw [← sq_abs y]
      exact sq_lt_sq' (by linarith [hR_pos, abs_nonneg y]) hR_le
    have hle := hquad (p, μ) ⟨rfl, hμ_Icc⟩ y
    have h1 : -c * y ^ 2 + C < -c * R ^ 2 + C := by nlinarith
    have h2 : E₀ - 1 ≤ E₀ - ε' := by linarith [min_le_left (1 / 2 : ℝ) (η / 2)]
    linarith
  by_contra hy_notU
  have hy_L : y ∈ L := ⟨hy_Icc, hy_notU⟩
  have hmem_μ : (μ, y) ∈ B := ⟨hμ_Icc, hy_Icc⟩
  have hmem_μ₀ : (μ₀, y) ∈ B := ⟨⟨by linarith, by linarith⟩, hy_Icc⟩
  have hdist_prod : dist (μ, y) (μ₀, y) < δ₀ := by
    simpa [Prod.dist_eq, dist_self, dist_nonneg] using hdist_δ₀
  have huc_lt := huc (μ, y) hmem_μ (μ₀, y) hmem_μ₀ hdist_prod
  rw [Real.dist_eq] at huc_lt
  have hE_diff : freeEnergy a v y p μ < freeEnergy a v y p μ₀ + ε' := by
    linarith [(abs_lt.mp huc_lt).2]
  have hL_y := hL_le y hy_L
  have hε'_le : ε' ≤ η / 2 := min_le_right _ _
  linarith

private lemma tendsto_add_optimalY_atBot {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (fun μ ↦ optimalY a v p μ + μ) atBot atBot := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hap : 0 ≤ a * p := (mul_pos ha0 hp).le
  let f : ℝ → ℝ := fun x ↦ x - p * phi₁ a v x p
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦
    ((hasDerivAt_id x).sub ((hasDerivAt_phi₁ hv.le hap x).const_mul p)).continuousAt
  have hf_eq : ∀ μ : ℝ, f (optimalY a v p μ + μ) = μ := fun μ ↦ by
    have hE1 := freeEnergyDeriv₁_optimalY_eq_zero ha hv.le hp μ
    rw [freeEnergyDeriv₁_eq_neg_add_phi₁] at hE1
    have hmul := congrArg (p * ·) hE1
    rw [mul_zero] at hmul
    have hy : -(optimalY a v p μ) + p * phi₁ a v (optimalY a v p μ + μ) p = 0 := by
      calc -(optimalY a v p μ) + p * phi₁ a v (optimalY a v p μ + μ) p
          = p * (-(optimalY a v p μ / p) + phi₁ a v (optimalY a v p μ + μ) p) := by
              field_simp [hp.ne']
        _ = 0 := hmul
    dsimp only [f]
    linarith
  rw [tendsto_atBot]
  intro B
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((tendsto_sub_mul_phi₁_atTop ha hv hp).eventually (eventually_ge_atTop (0 : ℝ)))
  let X' : ℝ := max B X
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨B, left_mem_Icc.mpr (le_max_left B X)⟩ hf_cont.continuousOn
  let M : ℝ := min 0 (f x_min)
  have hge_M : ∀ x ≥ B, M ≤ f x := fun x hxB ↦ by
    by_cases hxX' : x ≤ X'
    · exact (min_le_right _ _).trans (hx_min ⟨hxB, hxX'⟩)
    · have hxX : X ≤ x := (le_max_right B X).trans (not_le.mp hxX').le
      exact (min_le_left _ _).trans (hX x hxX)
  filter_upwards [eventually_le_atBot (M - 1)] with μ hμ
  by_contra hlt
  have hB_le : B ≤ optimalY a v p μ + μ := not_le.mp hlt |>.le
  have hM_le := hge_M _ hB_le
  rw [hf_eq μ] at hM_le
  linarith

private lemma exists_phaseCoexistencePoint_of_ge {a v p : ℝ} (ha : 1 < a) (hv : 0 < v)
    (hpv : v⁻¹ * Real.exp (2 * v) ≤ p) : ∃ μ : ℝ, IsPhaseCoexistencePoint a v p μ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hpv
  by_contra hno
  have huniq : ∀ μ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y →
      y = optimalY a v p μ := by
    intro μ y hy
    by_contra hne
    exact hno ⟨μ, hp, y, optimalY a v p μ, hne, hy, optimalY_isMaxOn ha hv.le hp μ⟩
  let g : ℝ → ℝ := fun μ ↦ optimalY a v p μ
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro μ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev := eventually_isMaxOn_mem_of_isOpen ha hv.le hp μ₀ Metric.isOpen_ball
      fun y hy ↦ by
        rw [huniq μ₀ y hy]
        exact Metric.mem_ball_self hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨δ, hδ, fun {μ} hμ ↦ hball hμ (g μ) (optimalY_isMaxOn ha hv.le hp μ)⟩
  let h : ℝ → ℝ := fun μ ↦ g μ + μ
  have hh_cont : Continuous h := hg_cont.add continuous_id
  have hh_atTop : Tendsto h atTop atTop :=
    tendsto_atTop_mono (fun μ ↦ (lt_add_of_pos_left μ (optimalY_pos ha hv hp μ)).le) tendsto_id
  have hh_atBot : Tendsto h atBot atBot := tendsto_add_optimalY_atBot ha hv hp
  obtain ⟨μ_star, hμ_star⟩ := hh_cont.surjective hh_atTop hh_atBot (a * p / 2)
  have hE2_nonpos : freeEnergyDeriv₂ a v (g μ_star) p μ_star ≤ 0 :=
    freeEnergyDeriv₂_nonpos_of_isMaxOn hv.le (mul_pos ha0 hp).le
      (optimalY_isMaxOn ha hv.le hp μ_star)
  rw [freeEnergyDeriv₂_def] at hE2_nonpos
  change -(1 / p) + phi₂ a v (h μ_star) p ≤ 0 at hE2_nonpos
  rw [hμ_star] at hE2_nonpos
  have hmul_le : p * phi₂ a v (a * p / 2) p ≤ 1 := by
    have h1 : phi₂ a v (a * p / 2) p ≤ 1 / p := by linarith
    exact (le_div_iff₀' hp).mp h1
  exact absurd (one_lt_mul_phi₂_half_of_ge ha0 hv hpv) (not_lt_of_ge hmul_le)

private lemma isCompact_maximizerSet {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ : ℝ) :
    IsCompact {y : ℝ | IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y} ∧
      {y : ℝ | IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y}.Nonempty := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let M : Set ℝ := {y : ℝ | IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y}
  obtain ⟨y₀, hy₀⟩ := exists_isMaxOn_freeEnergy ha hv hp μ
  have hcont : Continuous (fun y ↦ freeEnergy a v y p μ) := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_freeEnergy hv (mul_pos ha0 hp).le y μ).continuousAt
  have hM_closed : IsClosed M := by
    have hEq : M = ⋂ t : ℝ, (fun y ↦ freeEnergy a v y p μ) ⁻¹' Set.Ici (freeEnergy a v t p μ) := by
      ext y
      simp only [M, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
        IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
    rw [hEq]
    exact isClosed_iInter fun t ↦ isClosed_Ici.preimage hcont
  let c : ℝ := (a - 1) / (4 * a * p)
  let C : ℝ := |μ| ^ 2 * p / (a * (a - 1) * p ^ 2) + |μ| ^ 2 / (2 * a * p) + v
  have hc : 0 < c := div_pos (sub_pos.mpr ha) (by positivity)
  let E₀ : ℝ := freeEnergy a v y₀ p μ
  let R : ℝ := Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) + 1
  have hR_pos : 0 < R := by positivity
  have hR_quad : -c * R ^ 2 + C < E₀ - 1 := by
    have hs : Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) < R := by linarith
    have hs_nn : 0 ≤ Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) := Real.sqrt_nonneg _
    have hsq : max 0 ((C - (E₀ - 1)) / c) < R ^ 2 := by
      calc max 0 ((C - (E₀ - 1)) / c) = (Real.sqrt (max 0 ((C - (E₀ - 1)) / c))) ^ 2 :=
            (Real.sq_sqrt (le_max_left _ _)).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith) hs
    have hdiv : (C - (E₀ - 1)) / c < R ^ 2 := (le_max_right _ _).trans_lt hsq
    nlinarith [(div_lt_iff₀ hc).mp hdiv]
  have hM_sub : M ⊆ Set.Icc (-R) R := fun y hy ↦ by
    by_contra hout
    have hR_le : R < |y| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hout
      rcases hout with h | h <;> rw [lt_abs]
      · exact Or.inr (by linarith)
      · exact Or.inl h
    have hsq : R ^ 2 < y ^ 2 := by
      rw [← sq_abs y]
      exact sq_lt_sq' (by linarith [hR_pos, abs_nonneg y]) hR_le
    have hle := freeEnergy_le_of_bounds (M := |μ|) ha hv hp le_rfl le_rfl le_rfl y
    have h1 : -c * y ^ 2 + C < -c * R ^ 2 + C := by nlinarith
    have hge : E₀ ≤ freeEnergy a v y p μ := hy trivial
    linarith
  exact ⟨isCompact_Icc.of_isClosed_subset hM_closed hM_sub, ⟨y₀, hy₀⟩⟩

private lemma exists_Ioo_ne_one_sub_mul_phi₂ {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (x₀ : ℝ) :
    ∃ δ > 0, (∀ x ∈ Set.Ioo (x₀ - δ) x₀, 1 - p * phi₂ a v x p ≠ 0) ∧
      (∀ x ∈ Set.Ioo x₀ (x₀ + δ), 1 - p * phi₂ a v x p ≠ 0) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let h : ℝ → ℝ := fun x ↦ 1 - p * phi₂ a v x p
  have hh_an : AnalyticOnNhd ℝ h Set.univ := fun x _ ↦ by
    let ι : ℝ → ℝ × ℝ := fun t ↦ (t, p)
    have hpair : AnalyticAt ℝ ι x :=
      (((ContinuousLinearMap.inl ℝ ℝ ℝ).analyticAt x).add
        (analyticAt_const (v := ((0 : ℝ), p)))).congr
        (Eventually.of_forall fun t ↦ by ext <;> simp [ι])
    have hphi2 : AnalyticAt ℝ (fun t ↦ phi₂ a v t p) x :=
      (analyticOnNhd_phi₂ ha0.le hv.le (ι x) ⟨trivial, hp⟩).comp hpair
    exact analyticAt_const.sub (analyticAt_const.mul hphi2)
  let x_neg : ℝ := min 0 (-2 * v - Real.log (2 * p * v + 1) - 1)
  have hx_neg0 : x_neg ≤ 0 := min_le_left _ _
  have hx_neg_exp : Real.exp x_neg ≤ 1 := Real.exp_le_one_iff.mpr hx_neg0
  have hphi2_le := phi₂_le_mul_exp hv.le (mul_pos ha0 hp).le x_neg
  have hexp_arg : x_neg + 2 * v * Real.exp x_neg ≤ -Real.log (2 * p * v + 1) - 1 := by
    have h1 : x_neg ≤ -2 * v - Real.log (2 * p * v + 1) - 1 := min_le_right _ _
    have h2 : 2 * v * Real.exp x_neg ≤ 2 * v := by nlinarith
    linarith
  have hden_pos : 0 < 2 * p * v + 1 := by positivity
  have hphi2_lt : p * phi₂ a v x_neg p < 1 / 2 := by
    have hexp_lt : Real.exp (x_neg + 2 * v * Real.exp x_neg) < (2 * p * v + 1)⁻¹ := by
      calc Real.exp (x_neg + 2 * v * Real.exp x_neg)
          ≤ Real.exp (-Real.log (2 * p * v + 1) - 1) := Real.exp_le_exp.mpr hexp_arg
        _ < Real.exp (-Real.log (2 * p * v + 1)) := Real.exp_lt_exp.mpr (by linarith)
        _ = (2 * p * v + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log hden_pos]
    have hmul : p * phi₂ a v x_neg p ≤ p * (v * Real.exp (x_neg + 2 * v * Real.exp x_neg)) :=
      mul_le_mul_of_nonneg_left hphi2_le hp.le
    have hlt2 : p * v * Real.exp (x_neg + 2 * v * Real.exp x_neg) < p * v * (2 * p * v + 1)⁻¹ :=
      mul_lt_mul_of_pos_left hexp_lt (mul_pos hp hv)
    have hlt3 : p * v * (2 * p * v + 1)⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ hden_pos (by norm_num)]
      linarith
    linarith
  have hh_neg_ne : h x_neg ≠ 0 := by
    change 1 - p * phi₂ a v x_neg p ≠ 0
    linarith
  rcases (hh_an x₀ trivial).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · have h_all := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial
      hzero
    exact absurd (h_all trivial) hh_neg_ne
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hne
    refine ⟨δ, hδ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · refine hball ⟨Metric.mem_ball.mpr ?_, hx.2.ne⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    · refine hball ⟨Metric.mem_ball.mpr ?_, hx.1.ne'⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]

private lemma isSinglePhasePoint_of_maximizer_in_Ioo {a v p μ a₀ b₀ : ℝ} (ha : 1 < a)
    (hv : 0 ≤ v) (hp : 0 < p)
    (hmax_in : ∀ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y → y ∈ Set.Ioo a₀ b₀)
    (hnonvan : ∀ y ∈ Set.Ioo a₀ b₀, 1 - p * phi₂ a v (y + μ) p ≠ 0) :
    IsSinglePhasePoint a v p μ ∧ optimalY a v p μ ∈ Set.Ioo a₀ b₀ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hap : 0 ≤ a * p := (mul_pos ha0 hp).le
  let M : Set ℝ := {y : ℝ | IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y}
  obtain ⟨hM_comp, hM_ne⟩ := isCompact_maximizerSet ha hv hp μ
  let yMin : ℝ := sInf M
  let yMax : ℝ := sSup M
  have hyMin_mem : yMin ∈ M := hM_comp.sInf_mem hM_ne
  have hyMax_mem : yMax ∈ M := hM_comp.sSup_mem hM_ne
  have hyMin_le : yMin ≤ yMax :=
    (csInf_le hM_comp.bddBelow hyMax_mem).trans (le_csSup hM_comp.bddAbove hyMax_mem)
  have hyMin_Ioo : yMin ∈ Set.Ioo a₀ b₀ := hmax_in yMin hyMin_mem
  have hyMax_Ioo : yMax ∈ Set.Ioo a₀ b₀ := hmax_in yMax hyMax_mem
  have hy_eq : yMin = yMax := by
    by_contra hne
    have hlt : yMin < yMax := lt_of_le_of_ne hyMin_le hne
    have hE1_min : freeEnergyDeriv₁ a v yMin p μ = 0 :=
      freeEnergyDeriv₁_eq_zero_of_isMaxOn hv hap hyMin_mem
    have hE1_max : freeEnergyDeriv₁ a v yMax p μ = 0 :=
      freeEnergyDeriv₁_eq_zero_of_isMaxOn hv hap hyMax_mem
    have hcont : ContinuousOn (fun t ↦ freeEnergyDeriv₁ a v t p μ) (Set.Icc yMin yMax) :=
      fun t _ ↦ (hasDerivAt_freeEnergyDeriv₁ hv hap t μ).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo yMin yMax,
        HasDerivAt (fun s ↦ freeEnergyDeriv₁ a v s p μ) (freeEnergyDeriv₂ a v t p μ) t :=
      fun t _ ↦ hasDerivAt_freeEnergyDeriv₁ hv hap t μ
    obtain ⟨η, hη_mem, hη_eq⟩ :=
      exists_hasDerivAt_eq_zero hlt hcont (hE1_min.trans hE1_max.symm) hderiv
    have hη_Ioo : η ∈ Set.Ioo a₀ b₀ :=
      ⟨hyMin_Ioo.1.trans hη_mem.1, hη_mem.2.trans hyMax_Ioo.2⟩
    have hE2_ne : freeEnergyDeriv₂ a v η p μ ≠ 0 := by
      rw [freeEnergyDeriv₂_def]
      intro h0
      apply hnonvan η hη_Ioo
      have hmul := congrArg (p * ·) h0
      rw [mul_zero] at hmul
      calc 1 - p * phi₂ a v (η + μ) p = -(p * (-(1 / p) + phi₂ a v (η + μ) p)) := by
            field_simp [hp.ne']; ring
        _ = 0 := by rw [hmul, neg_zero]
    exact hE2_ne hη_eq
  have huniq : ∀ y' : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y' → y' = yMin :=
    fun y' hy' ↦ le_antisymm ((le_csSup hM_comp.bddAbove hy').trans_eq hy_eq.symm)
      (csInf_le hM_comp.bddBelow hy')
  have hE2_nonpos : freeEnergyDeriv₂ a v yMin p μ ≤ 0 :=
    freeEnergyDeriv₂_nonpos_of_isMaxOn hv hap hyMin_mem
  have hE2_ne : freeEnergyDeriv₂ a v yMin p μ ≠ 0 := by
    rw [freeEnergyDeriv₂_def]
    intro h0
    apply hnonvan yMin hyMin_Ioo
    have hmul := congrArg (p * ·) h0
    rw [mul_zero] at hmul
    calc 1 - p * phi₂ a v (yMin + μ) p = -(p * (-(1 / p) + phi₂ a v (yMin + μ) p)) := by
          field_simp [hp.ne']; ring
      _ = 0 := by rw [hmul, neg_zero]
  have hsp : IsSinglePhasePoint a v p μ :=
    (isSinglePhasePoint_iff a v p μ).mpr
      ⟨hp, yMin, hyMin_mem, huniq, lt_of_le_of_ne hE2_nonpos hE2_ne⟩
  have hopt_mem := hmax_in (optimalY a v p μ) (optimalY_isMaxOn ha hv hp μ)
  exact ⟨hsp, hopt_mem⟩

private lemma open_inter_optimalY_lt {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (mid : ℝ) :
    IsOpen (singlePhaseSet a v ∩ {q : ℝ × ℝ | optimalY a v q.1 q.2 < mid}) := by
  rw [isOpen_iff_mem_nhds]
  intro q ⟨hq_sp, hq_lt⟩
  have hcont : ContinuousAt (fun r : ℝ × ℝ ↦ optimalY a v r.1 r.2) q :=
    ((contDiffOn_optimalY ha hv).continuousOn.continuousWithinAt hq_sp).continuousAt
      ((isOpen_singlePhaseSet ha hv).mem_nhds hq_sp)
  exact Filter.inter_mem ((isOpen_singlePhaseSet ha hv).mem_nhds hq_sp)
    (hcont.preimage_mem_nhds (Iio_mem_nhds hq_lt))

private lemma open_inter_optimalY_gt {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (mid : ℝ) :
    IsOpen (singlePhaseSet a v ∩ {q : ℝ × ℝ | mid < optimalY a v q.1 q.2}) := by
  rw [isOpen_iff_mem_nhds]
  intro q ⟨hq_sp, hq_gt⟩
  have hcont : ContinuousAt (fun r : ℝ × ℝ ↦ optimalY a v r.1 r.2) q :=
    ((contDiffOn_optimalY ha hv).continuousOn.continuousWithinAt hq_sp).continuousAt
      ((isOpen_singlePhaseSet ha hv).mem_nhds hq_sp)
  exact Filter.inter_mem ((isOpen_singlePhaseSet ha hv).mem_nhds hq_sp)
    (hcont.preimage_mem_nhds (Ioi_mem_nhds hq_gt))

private lemma slice_Ioo_subset_connectedComponentIn {U : Set (ℝ × ℝ)} {p μ₁ μ₂ μ₀ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo μ₁ μ₂) (hsub : ∀ μ ∈ Set.Ioo μ₁ μ₂, (p, μ) ∈ U) :
    ∀ μ ∈ Set.Ioo μ₁ μ₂, (p, μ) ∈ connectedComponentIn U (p, μ₀) := by
  intro μ hμ
  let I : Set (ℝ × ℝ) := (fun t : ℝ ↦ (p, t)) '' Set.Ioo μ₁ μ₂
  have hI_conn : IsPreconnected I :=
    (isConnected_Ioo (hμ₀.1.trans hμ₀.2)).isPreconnected.image _
      (continuous_const.prodMk continuous_id).continuousOn
  have hI_sub : I ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hsub t ht
  exact hI_conn.subset_connectedComponentIn ⟨μ₀, hμ₀, rfl⟩ hI_sub ⟨μ, hμ, rfl⟩

private lemma mem_frontier_of_seq {R : Set (ℝ × ℝ)} {p μ_c : ℝ}
    (hnot : (p, μ_c) ∉ R) (htend : ∃ f : ℕ → ℝ × ℝ, (∀ n, f n ∈ R) ∧ Tendsto f atTop (𝓝 (p, μ_c))) :
    (p, μ_c) ∈ frontier R := by
  refine ⟨?_, fun hint ↦ hnot (interior_subset hint)⟩
  obtain ⟨f, hf_mem, hf_tend⟩ := htend
  exact mem_closure_of_tendsto hf_tend (Eventually.of_forall hf_mem)

/-- Full structural supercritical phase-coexistence theorem: for `1 < a`, `0 < v`, and any
`p ≥ v⁻¹ * exp (2 * v)`, there exist a phase-coexistence chemical potential `μ_c`, a radius
`ε > 0`, two distinct global maximizers `y₁ < y₂` yielding distinct infinite-product Gibbs
probability measures `prodCellGibbs`, and two disjoint single-phase domains `R₁, R₂` containing
the horizontal segments `{p} × (μ_c - ε, μ_c)` and `{p} × (μ_c, μ_c + ε)` respectively, with
`(p, μ_c) ∈ frontier R₁ ∩ frontier R₂`. -/
theorem exists_phaseCoexistence_and_disjoint_singlePhaseDomains {a v p : ℝ} (ha : 1 < a)
    (hv : 0 < v) (hpv : v⁻¹ * Real.exp (2 * v) ≤ p) :
    ∃ (μ_c : ℝ) (ε : ℝ) (y₁ y₂ : ℝ) (R₁ R₂ : Set (ℝ × ℝ)),
      0 < ε ∧
      IsPhaseCoexistencePoint a v p μ_c ∧
      y₁ < y₂ ∧
      IsMaxOn (fun t ↦ freeEnergy a v t p μ_c) Set.univ y₁ ∧
      IsMaxOn (fun t ↦ freeEnergy a v t p μ_c) Set.univ y₂ ∧
      prodCellGibbs a v y₁ p μ_c ≠ prodCellGibbs a v y₂ p μ_c ∧
      IsSinglePhaseDomain a v R₁ ∧
      IsSinglePhaseDomain a v R₂ ∧
      Disjoint R₁ R₂ ∧
      (∀ μ ∈ Set.Ioo (μ_c - ε) μ_c, (p, μ) ∈ R₁) ∧
      (∀ μ ∈ Set.Ioo μ_c (μ_c + ε), (p, μ) ∈ R₂) ∧
      (p, μ_c) ∈ frontier R₁ ∩ frontier R₂ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hpv
  obtain ⟨μ_c, hcoex⟩ := exists_phaseCoexistencePoint_of_ge ha hv hpv
  let M_c : Set ℝ := {y : ℝ | IsMaxOn (fun t ↦ freeEnergy a v t p μ_c) Set.univ y}
  obtain ⟨hMc_comp, hMc_ne⟩ := isCompact_maximizerSet ha hv.le hp μ_c
  let y₁ : ℝ := sInf M_c
  let y₂ : ℝ := sSup M_c
  have hy₁_mem : y₁ ∈ M_c := hMc_comp.sInf_mem hMc_ne
  have hy₂_mem : y₂ ∈ M_c := hMc_comp.sSup_mem hMc_ne
  have hy_lt : y₁ < y₂ := by
    rcases hcoex with ⟨_, z₁, z₂, hne, hz₁, hz₂⟩
    have hz₁_le : y₁ ≤ z₁ := csInf_le hMc_comp.bddBelow hz₁
    have hz₂_le : y₁ ≤ z₂ := csInf_le hMc_comp.bddBelow hz₂
    have hz₁_ge : z₁ ≤ y₂ := le_csSup hMc_comp.bddAbove hz₁
    have hz₂_ge : z₂ ≤ y₂ := le_csSup hMc_comp.bddAbove hz₂
    rcases lt_trichotomy z₁ z₂ with h | rfl | h
    · exact lt_of_le_of_lt hz₁_le (lt_of_lt_of_le h hz₂_ge)
    · exact absurd rfl hne
    · exact lt_of_le_of_lt hz₂_le (lt_of_lt_of_le h hz₁_ge)
  have hprod_ne : prodCellGibbs a v y₁ p μ_c ≠ prodCellGibbs a v y₂ p μ_c := fun heq ↦
    hy_lt.ne (injOn_prodCellGibbs ha0 hv hp μ_c trivial trivial heq)
  obtain ⟨δ₁, hδ₁, hnv₁, _⟩ := exists_Ioo_ne_one_sub_mul_phi₂ ha hv hp (y₁ + μ_c)
  obtain ⟨δ₂, hδ₂, _, hnv₂⟩ := exists_Ioo_ne_one_sub_mul_phi₂ ha hv hp (y₂ + μ_c)
  have hev_left := eventually_isMaxOn_mem_of_isOpen ha hv.le hp μ_c
    (isOpen_Ioi : IsOpen (Set.Ioi (y₁ - δ₁ / 2)))
    fun y hy ↦ Set.mem_Ioi.mpr (by linarith [csInf_le hMc_comp.bddBelow hy])
  have hev_right := eventually_isMaxOn_mem_of_isOpen ha hv.le hp μ_c
    (isOpen_Iio : IsOpen (Set.Iio (y₂ + δ₂ / 2)))
    fun y hy ↦ Set.mem_Iio.mpr (by linarith [le_csSup hMc_comp.bddAbove hy])
  obtain ⟨ε₁', hε₁', hball_left⟩ := Metric.mem_nhds_iff.mp hev_left
  obtain ⟨ε₂', hε₂', hball_right⟩ := Metric.mem_nhds_iff.mp hev_right
  let ε : ℝ := min (min ε₁' (δ₁ / 2)) (min ε₂' (δ₂ / 2))
  have hε : 0 < ε := lt_min (lt_min hε₁' (half_pos hδ₁)) (lt_min hε₂' (half_pos hδ₂))
  let mid : ℝ := (y₁ + y₂) / 2
  have hmid₁ : y₁ < mid := by dsimp [mid]; linarith
  have hmid₂ : mid < y₂ := by dsimp [mid]; linarith
  let U₁ : Set (ℝ × ℝ) := singlePhaseSet a v ∩ {q : ℝ × ℝ | optimalY a v q.1 q.2 < mid}
  let U₂ : Set (ℝ × ℝ) := singlePhaseSet a v ∩ {q : ℝ × ℝ | mid < optimalY a v q.1 q.2}
  have hU₁_open : IsOpen U₁ := open_inter_optimalY_lt ha hv.le mid
  have hU₂_open : IsOpen U₂ := open_inter_optimalY_gt ha hv.le mid
  have hU_disj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
    have h1 : optimalY a v q.1 q.2 < mid := hq₁.2
    have h2 : mid < optimalY a v q.1 q.2 := hq₂.2
    linarith
  have hleft_U₁ : ∀ μ ∈ Set.Ioo (μ_c - ε) μ_c, (p, μ) ∈ U₁ := fun μ hμ ↦ by
    have hdist : dist μ μ_c < ε₁' := by
      rw [Real.dist_eq, abs_lt]
      have hε1 : ε ≤ ε₁' := (min_le_left _ _).trans (min_le_left _ _)
      constructor <;> linarith [hμ.1, hμ.2]
    have hmax_in : ∀ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y →
        y ∈ Set.Ioo (y₁ - δ₁ / 2) y₁ := fun y hy ↦
      ⟨hball_left hdist y hy, lt_of_isMaxOn_of_lt ha0 hv hp hμ.2 hy hy₁_mem⟩
    have hnv : ∀ y ∈ Set.Ioo (y₁ - δ₁ / 2) y₁, 1 - p * phi₂ a v (y + μ) p ≠ 0 := fun y hy ↦ by
      have hε_δ : ε ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact hnv₁ (y + μ) ⟨by linarith [hy.1, hμ.1], by linarith [hy.2, hμ.2]⟩
    obtain ⟨hsp, hopt⟩ := isSinglePhasePoint_of_maximizer_in_Ioo ha hv.le hp hmax_in hnv
    exact ⟨mem_singlePhaseSet.mpr hsp, hopt.2.trans hmid₁⟩
  have hright_U₂ : ∀ μ ∈ Set.Ioo μ_c (μ_c + ε), (p, μ) ∈ U₂ := fun μ hμ ↦ by
    have hdist : dist μ μ_c < ε₂' := by
      rw [Real.dist_eq, abs_lt]
      have hε2 : ε ≤ ε₂' := (min_le_right _ _).trans (min_le_left _ _)
      constructor <;> linarith [hμ.1, hμ.2]
    have hmax_in : ∀ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y →
        y ∈ Set.Ioo y₂ (y₂ + δ₂ / 2) := fun y hy ↦
      ⟨lt_of_isMaxOn_of_lt ha0 hv hp hμ.1 hy₂_mem hy, hball_right hdist y hy⟩
    have hnv : ∀ y ∈ Set.Ioo y₂ (y₂ + δ₂ / 2), 1 - p * phi₂ a v (y + μ) p ≠ 0 := fun y hy ↦ by
      have hε_δ : ε ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact hnv₂ (y + μ) ⟨by linarith [hy.1, hμ.1], by linarith [hy.2, hμ.2]⟩
    obtain ⟨hsp, hopt⟩ := isSinglePhasePoint_of_maximizer_in_Ioo ha hv.le hp hmax_in hnv
    exact ⟨mem_singlePhaseSet.mpr hsp, hmid₂.trans hopt.1⟩
  let R₁ : Set (ℝ × ℝ) := connectedComponentIn U₁ (p, μ_c - ε / 2)
  let R₂ : Set (ℝ × ℝ) := connectedComponentIn U₂ (p, μ_c + ε / 2)
  have hmid1_mem : (p, μ_c - ε / 2) ∈ U₁ :=
    hleft_U₁ (μ_c - ε / 2) ⟨by linarith, by linarith⟩
  have hmid2_mem : (p, μ_c + ε / 2) ∈ U₂ :=
    hright_U₂ (μ_c + ε / 2) ⟨by linarith, by linarith⟩
  have hR₁_dom : IsSinglePhaseDomain a v R₁ :=
    (isSinglePhaseDomain_iff a v R₁).mpr ⟨hU₁_open.connectedComponentIn,
      ⟨(p, μ_c - ε / 2), mem_connectedComponentIn hmid1_mem⟩,
      isConnected_connectedComponentIn_iff.mpr hmid1_mem,
      (connectedComponentIn_subset _ _).trans Set.inter_subset_left⟩
  have hR₂_dom : IsSinglePhaseDomain a v R₂ :=
    (isSinglePhaseDomain_iff a v R₂).mpr ⟨hU₂_open.connectedComponentIn,
      ⟨(p, μ_c + ε / 2), mem_connectedComponentIn hmid2_mem⟩,
      isConnected_connectedComponentIn_iff.mpr hmid2_mem,
      (connectedComponentIn_subset _ _).trans Set.inter_subset_left⟩
  have hR_disj : Disjoint R₁ R₂ :=
    hU_disj.mono (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  have hR₁_slice : ∀ μ ∈ Set.Ioo (μ_c - ε) μ_c, (p, μ) ∈ R₁ :=
    slice_Ioo_subset_connectedComponentIn ⟨by linarith, by linarith⟩ hleft_U₁
  have hR₂_slice : ∀ μ ∈ Set.Ioo μ_c (μ_c + ε), (p, μ) ∈ R₂ :=
    slice_Ioo_subset_connectedComponentIn ⟨by linarith, by linarith⟩ hright_U₂
  have hnot_sp : ¬ IsSinglePhasePoint a v p μ_c :=
    not_isSinglePhasePoint_of_isPhaseCoexistencePoint hcoex
  have hnot_R₁ : (p, μ_c) ∉ R₁ := fun h ↦ hnot_sp (mem_singlePhaseSet.mp (hR₁_dom.2.2.2 h))
  have hnot_R₂ : (p, μ_c) ∉ R₂ := fun h ↦ hnot_sp (mem_singlePhaseSet.mp (hR₂_dom.2.2.2 h))
  have hdiv_tend : Tendsto (fun n : ℕ ↦ ε / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfr₁ : (p, μ_c) ∈ frontier R₁ := by
    refine mem_frontier_of_seq hnot_R₁ ⟨fun n ↦ (p, μ_c - ε / ((n : ℝ) + 2)), fun n ↦ ?_, ?_⟩
    · refine hR₁_slice _ ⟨?_, ?_⟩
      · have hle : ε / ((n : ℝ) + 2) ≤ ε / 2 :=
          div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      · have hpos : 0 < ε / ((n : ℝ) + 2) := div_pos hε (by positivity)
        linarith
    · simpa using
        (tendsto_const_nhds (x := p)).prodMk_nhds ((tendsto_const_nhds (x := μ_c)).sub hdiv_tend)
  have hfr₂ : (p, μ_c) ∈ frontier R₂ := by
    refine mem_frontier_of_seq hnot_R₂ ⟨fun n ↦ (p, μ_c + ε / ((n : ℝ) + 2)), fun n ↦ ?_, ?_⟩
    · refine hR₂_slice _ ⟨?_, ?_⟩
      · have hpos : 0 < ε / ((n : ℝ) + 2) := div_pos hε (by positivity)
        linarith
      · have hle : ε / ((n : ℝ) + 2) ≤ ε / 2 :=
          div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
    · simpa using
        (tendsto_const_nhds (x := p)).prodMk_nhds ((tendsto_const_nhds (x := μ_c)).add hdiv_tend)
  exact ⟨μ_c, ε, y₁, y₂, R₁, R₂, hε, hcoex, hy_lt, hy₁_mem, hy₂_mem, hprod_ne,
    hR₁_dom, hR₂_dom, hR_disj, hR₁_slice, hR₂_slice, ⟨hfr₁, hfr₂⟩⟩

/-- Existence of a supercritical threshold `p₁ > 0` such that for every `p ≥ p₁`, the line
`{(p, μ) : μ ∈ ℝ}` contains at least one phase-coexistence point. -/
theorem exists_phaseCoexistencePoint {a v : ℝ} (ha : 1 < a) (hv : 0 < v) :
    ∃ p₁ > 0, ∀ p ≥ p₁, ∃ μ : ℝ, IsPhaseCoexistencePoint a v p μ := by
  refine ⟨v⁻¹ * Real.exp (2 * v), by positivity, fun p hp ↦ ?_⟩
  obtain ⟨μ_c, _, _, _, _, _, _, hcoex, _⟩ :=
    exists_phaseCoexistence_and_disjoint_singlePhaseDomains ha hv hp
  exact ⟨μ_c, hcoex⟩

/-! ### 5. Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness on the 3D Euclidean continuum cubic cell partition
`P N = CellPartition.canonical 3 (N + 1) c` with `c = 2`, cell volume `v = 8`, attraction
`J₁ = 10`, repulsion `J₂ = 12`, and ratio `a = J₂ / J₁ = 6 / 5`: simultaneously verifying
pair-potential stability, the physical and Hubbard–Stratonovich partition-function formulas, the
subcritical single-phase strip with finite-volume pressure convergence and equation of state, and
supercritical phase coexistence at `p = 8⁻¹ * exp 16` with two distinct infinite-product Gibbs
probability measures and two disjoint single-phase domains meeting at `(p, μ_c)`. -/
private theorem intended_domain_curieWeiss_witness :
    (∀ x ∈ (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).region,
      ∫ y in (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).region,
        (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).pairPotential 10 12 x y =
          16 ∧
      0 < ∫ y in (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).region,
        (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).pairPotential 10 12 x y) ∧
    (∀ p > 0, ∀ μ : ℝ,
      (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).partitionFunction (6 / 5) p μ =
        ∫ γ in {γ | γ.pts ⊆
            (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).region},
          Real.exp (μ * (windowCount
            (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).region γ : ℝ) -
            (p / 10) *
              (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).configEnergy 10 12 γ)
          ∂(lebesguePoissonMeasure 3) ∧
      (CellPartition.canonical 3 1 (zero_lt_two : (0 : ℝ) < 2)).partitionFunction (6 / 5) p μ =
        Real.sqrt (1 / (2 * Real.pi * p)) *
          ∫ y : ℝ, Real.exp (freeEnergy (6 / 5) 8 y p μ)) ∧
    (∃ p₀ > 0,
      IsSinglePhaseDomain (6 / 5) 8 {q : ℝ × ℝ | q.1 ∈ Set.Ioo 0 p₀} ∧
      ∀ p ∈ Set.Ioo 0 p₀, ∀ μ : ℝ,
        Tendsto (fun N : ℕ ↦
          (CellPartition.canonical 3 (N + 1)
            (zero_lt_two : (0 : ℝ) < 2)).finiteVolumePressure (6 / 5) p μ)
          atTop (𝓝 (limitingPressure (6 / 5) 8 p μ)) ∧
        equationOfState (6 / 5) 8 p (meanOccupation (6 / 5) 8 p μ) =
          limitingPressure (6 / 5) 8 p μ) ∧
    (∃ (μ_c ε y₁ y₂ : ℝ) (R₁ R₂ : Set (ℝ × ℝ)),
      0 < ε ∧
      IsPhaseCoexistencePoint (6 / 5) 8 (8⁻¹ * Real.exp 16) μ_c ∧
      y₁ < y₂ ∧
      IsProbabilityMeasure (prodCellGibbs (6 / 5) 8 y₁ (8⁻¹ * Real.exp 16) μ_c) ∧
      IsProbabilityMeasure (prodCellGibbs (6 / 5) 8 y₂ (8⁻¹ * Real.exp 16) μ_c) ∧
      prodCellGibbs (6 / 5) 8 y₁ (8⁻¹ * Real.exp 16) μ_c ≠
        prodCellGibbs (6 / 5) 8 y₂ (8⁻¹ * Real.exp 16) μ_c ∧
      IsSinglePhaseDomain (6 / 5) 8 R₁ ∧
      IsSinglePhaseDomain (6 / 5) 8 R₂ ∧
      Disjoint R₁ R₂ ∧
      (∀ μ ∈ Set.Ioo (μ_c - ε) μ_c, (8⁻¹ * Real.exp 16, μ) ∈ R₁) ∧
      (∀ μ ∈ Set.Ioo μ_c (μ_c + ε), (8⁻¹ * Real.exp 16, μ) ∈ R₂) ∧
      (8⁻¹ * Real.exp 16, μ_c) ∈ frontier R₁ ∩ frontier R₂) := by
  let P : ∀ N : ℕ, CellPartition 3 (N + 1) 2 :=
    fun N ↦ CellPartition.canonical 3 (N + 1) (zero_lt_two : (0 : ℝ) < 2)
  have ha : (1 : ℝ) < 6 / 5 := by norm_num
  have ha0 : (0 : ℝ) < 6 / 5 := by norm_num
  have hv : (0 : ℝ) < 8 := by norm_num
  have hvol : (2 : ℝ) ^ 3 = 8 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hstab := (P 0).setIntegral_pairPotential_pos (J₁ := 10) (J₂ := 12) (by norm_num) hx
    have hval : ∫ y in (P 0).region, (P 0).pairPotential 10 12 x y = 16 := by
      simpa [show (12 - 10 : ℝ) * (2 : ℝ) ^ 3 = 16 by norm_num] using hstab.1
    exact ⟨hval, by rw [hval]; norm_num⟩
  · intro p hp μ
    have hphys := (P 0).partitionFunction_eq_physical (J₁ := 10) (by norm_num) 12 (p / 10) μ
    have hratio : (12 : ℝ) / 10 = 6 / 5 := by norm_num
    have hp_eq : p / 10 * 10 = p := by ring
    rw [hratio, hp_eq] at hphys
    have hint := (P 0).partitionFunction_eq_integral_freeEnergy ha hp μ
    rw [(P 0).cellVol_def, hvol] at hint
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using And.intro hphys hint
  · obtain ⟨p₀, hp₀, hR_dom, hsp_ioc⟩ := exists_subcritical_singlePhaseDomain ha hv
    have hpress := limitingPressure_tendsto_finiteVolumePressure ha P
      (R := {q | q.1 ∈ Set.Ioo 0 p₀}) (by simpa only [hvol] using hR_dom)
    refine ⟨p₀, hp₀, hR_dom, fun p hp μ ↦ ?_⟩
    have hq_lim := (hpress.2 (p, μ) hp).1
    rw [hvol] at hq_lim
    have hsp := hsp_ioc p ⟨hp.1, hp.2.le⟩ μ
    exact ⟨hq_lim, equationOfState_meanOccupation ha0 hv hsp⟩
  · have hp_sup : (0 : ℝ) < 8⁻¹ * Real.exp 16 := by positivity
    obtain ⟨μ_c, ε, y₁, y₂, R₁, R₂, hε, hcoex, hy_lt, _, _, hne,
        hR₁, hR₂, hdisj, hslice₁, hslice₂, hfr⟩ :=
      exists_phaseCoexistence_and_disjoint_singlePhaseDomains ha hv
        (show (8 : ℝ)⁻¹ * Real.exp (2 * 8) ≤ 8⁻¹ * Real.exp 16 by norm_num)
    exact ⟨μ_c, ε, y₁, y₂, R₁, R₂, hε, hcoex, hy_lt,
      isProbabilityMeasure_prodCellGibbs ha0 hv.le hp_sup y₁ μ_c,
      isProbabilityMeasure_prodCellGibbs ha0 hv.le hp_sup y₂ μ_c,
      hne, hR₁, hR₂, hdisj, hslice₁, hslice₂, hfr⟩

end Papers.arxiv_1610_01845
