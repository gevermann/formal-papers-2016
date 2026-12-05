/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Do Sang Kim, Nguyen Van
   Tuyen, "Strong Second-Order Karush--Kuhn--Tucker Optimality Conditions for Vector
   Optimization", arXiv:1612.00142, https://arxiv.org/abs/1612.00142. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_00142.Defs

/-!
# Sufficient Conditions for Second-Order Abadie Regularity in `arXiv:1612.00142`

This module formalizes the Mangasarian--Fromovitz-type strict second-order linearizing
sufficient conditions for the generalized Abadie second-order regularity condition (`GASORC`) and
the Abadie second-order regularity condition (`ASORC`) from Huy, Kim, and Tuyen
(`arXiv:1612.00142`, Section 3):

1. **Parabolic strict-descent along convex combinations**:
   for a $C^{1,1}$ function `φ`, a weak second-order linearizing direction `v` at `x⁰` along `u`,
   and a strict second-order linearizing direction `w₀` when `⟪gradient φ x⁰, u⟫_ℝ = 0`, any convex
   combination `s • w₀ + (1 - s) • v` with `0 < s ≤ 1` yields strict descent
   `φ (x⁰ + t k • u + (1 / 2 * (t k) ^ 2) • (s • w₀ + (1 - s) • v)) < φ x⁰` eventually along any
   positive step sequence `t k → 0`.
2. **Sufficient condition for `GASORC`** (`holdsGASORC_of_exists_strict_system`, Proposition 3.1):
   if for every objective index `i : ι` there exists `vi : H` solving the strict system for `f i`
   and all directionally active constraints `j ∈ dirActiveSet g x⁰ u`, then `HoldsGASORC f g x⁰ u`.
3. **Sufficient condition for `ASORC`** (`holdsASORC_of_exists_strict_system`,
   Proposition 3.2):
   if for every objective index `i : ι` there exists `wi : H` solving the strict system for all
   remaining objectives `k ≠ i` and all directionally active constraints `j ∈ dirActiveSet g x⁰ u`,
   then `HoldsASORC f g x⁰ u`.
4. **First-order specializations (`GAFORC` and `AFORC`)**:
   `holdsGAFORC_of_exists_strict_system` and `holdsAFORC_of_exists_strict_system` obtained by
   specializing Propositions 3.1 and 3.2 to `u = 0` (Definition 3.3).

## Main declarations

- `Papers.arxiv_1612_00142.holdsGASORC_of_exists_strict_system`
- `Papers.arxiv_1612_00142.holdsASORC_of_exists_strict_system`
- `Papers.arxiv_1612_00142.holdsGAFORC_of_exists_strict_system`
- `Papers.arxiv_1612_00142.holdsAFORC_of_exists_strict_system`

## Source correspondence

Anchored to Huy, Kim, and Tuyen (`arXiv:1612.00142`, Section 3):

- Proposition 3.1: `holdsGASORC_of_exists_strict_system`.
- Proposition 3.2: `holdsASORC_of_exists_strict_system`.
- Definition 3.3: `holdsGAFORC_of_exists_strict_system`, `holdsAFORC_of_exists_strict_system`.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1612_00142

section RegularitySufficient

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-! ### Private parabolic descent and curve-feasibility lemmas -/

/-- First-order strict parabolic descent: if `φ` is Fréchet differentiable at `x⁰` and
`⟪gradient φ x⁰, u⟫_ℝ < 0`, then `φ (x⁰ + t k • u + (1 / 2 * (t k) ^ 2) • w₁) < φ x⁰`
eventually along any positive step sequence `t k → 0`. -/
private lemma eventually_lt_parabolic_of_inner_gradient_lt_zero {φ : H → ℝ} (hφ : IsC11 φ)
    {x0 u : H} (hu : ⟪gradient φ x0, u⟫_ℝ < 0) (w1 : H) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht0 : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ k in atTop, φ (x0 + t k • u + (1 / 2 * (t k) ^ 2) • w1) < φ x0 := by
  let d : ℕ → H := fun k ↦ t k • u + (1 / 2 * (t k) ^ 2) • w1
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have ht2 : Tendsto (fun k ↦ 1 / 2 * (t k) ^ 2) atTop (𝓝 0) := by
      simpa using (ht0.pow 2).const_mul (1 / 2 : ℝ)
    simpa [d, zero_smul, add_zero] using (ht0.smul_const u).add (ht2.smul_const w1)
  have hgrad : HasFDerivAt φ (InnerProductSpace.toDual ℝ H (gradient φ x0)) x0 :=
    hasGradientAt_iff_hasFDerivAt.1 (hφ.1 x0).hasGradientAt
  let a : ℝ := -⟪gradient φ x0, u⟫_ℝ
  have ha : 0 < a := neg_pos.2 hu
  let B : ℝ := ‖u‖ + ‖w1‖ + 1
  have hB : 0 < B := by positivity
  let c : ℝ := a / (3 * B)
  have hc : 0 < c := by positivity
  have h1 : ∀ᶠ k in atTop, ‖φ (x0 + d k) - φ x0 - ⟪gradient φ x0, d k⟫_ℝ‖ ≤ c * ‖d k‖ := by
    have hlim_x0 : Tendsto (fun k ↦ x0 + d k) atTop (𝓝 x0) := by
      simpa using tendsto_const_nhds.add hd_lim
    have h_o := hlim_x0.eventually (Asymptotics.isLittleO_iff.1 hgrad.isLittleO hc)
    filter_upwards [h_o] with k hk
    simpa [add_sub_cancel_left, InnerProductSpace.toDual_apply_apply] using hk
  have h2 : ∀ᶠ k in atTop, t k ≤ 1 := ht0.eventually (Iic_mem_nhds zero_lt_one)
  have h3 : ∀ᶠ k in atTop, (1 / 2 * t k) * |⟪gradient φ x0, w1⟫_ℝ| ≤ a / 3 := by
    have hlim : Tendsto (fun k ↦ (1 / 2 * t k) * |⟪gradient φ x0, w1⟫_ℝ|) atTop (𝓝 0) := by
      simpa using (ht0.const_mul (1 / 2 : ℝ)).mul_const |⟪gradient φ x0, w1⟫_ℝ|
    exact hlim.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
  have htk : 0 < t k := ht_pos k
  have hd_norm : ‖d k‖ ≤ t k * B := by
    have htri : ‖d k‖ ≤ ‖t k • u‖ + ‖(1 / 2 * (t k) ^ 2) • w1‖ := norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg htk.le,
      Real.norm_of_nonneg (by positivity)] at htri
    have hsq : 1 / 2 * (t k) ^ 2 ≤ t k := by nlinarith
    have hwu : ‖u‖ + ‖w1‖ ≤ B := by dsimp [B]; linarith
    nlinarith [norm_nonneg u, norm_nonneg w1]
  have hlin : ⟪gradient φ x0, d k⟫_ℝ =
      t k * ⟪gradient φ x0, u⟫_ℝ + t k * ((1 / 2 * t k) * ⟪gradient φ x0, w1⟫_ℝ) := by
    dsimp [d]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hrem : φ (x0 + d k) - φ x0 ≤ ⟪gradient φ x0, d k⟫_ℝ + c * ‖d k‖ := by
    rw [Real.norm_eq_abs] at hk1
    linarith [le_abs_self (φ (x0 + d k) - φ x0 - ⟪gradient φ x0, d k⟫_ℝ)]
  have hcB : c * B = a / 3 := by
    dsimp [c]
    field_simp [hB.ne']
  have h_w1 : (1 / 2 * t k) * ⟪gradient φ x0, w1⟫_ℝ ≤ a / 3 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans hk3
  have h_neg : φ (x0 + d k) - φ x0 < 0 := by
    dsimp [a] at ha hcB h_w1
    nlinarith
  have hpt : x0 + t k • u + (1 / 2 * (t k) ^ 2) • w1 = x0 + d k := by
    dsimp [d]
    abel
  rw [hpt]
  linarith

/-- Parabolic strict descent for a `C^{1,1}` function under a weak lexicographic linearizing
condition at `v` and a strict second-order inequality at `w₀` when `⟪gradient φ x⁰, u⟫_ℝ = 0`. -/
private lemma eventually_parabolic_lt_of_lexLe_and_strict {φ : H → ℝ} (hφ : IsC11 φ)
    {x0 u v w0 : H} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hv : lexLe (⟪gradient φ x0, u⟫_ℝ,
      ⟪gradient φ x0, v⟫_ℝ + secondOrderSymmMax φ x0 u) (0, 0))
    (hw0 : ⟪gradient φ x0, u⟫_ℝ = 0 →
      ⟪gradient φ x0, w0⟫_ℝ + secondOrderSymmMax φ x0 u < 0)
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ k in atTop,
      φ (x0 + t k • u + (1 / 2 * (t k) ^ 2) • (s • w0 + (1 - s) • v)) < φ x0 := by
  rcases hv with hu_lt | ⟨hu_eq, hv_le⟩
  · exact eventually_lt_parabolic_of_inner_gradient_lt_zero hφ hu_lt _ ht_pos ht0
  · have hw0_lt := hw0 hu_eq
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
    have hcomb : ⟪gradient φ x0, s • w0 + (1 - s) • v⟫_ℝ + secondOrderSymmMax φ x0 u < 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      nlinarith
    exact (hφ.isC11On isOpen_univ).eventually_lt_of_parabolic_lt_zero (mem_univ x0) hu_eq ht_pos
      ht0 tendsto_const_nhds hcomb

/-- Eventual constraint feasibility `x⁰ + t k • u + (1 / 2 * (t k) ^ 2) • (s • w₀ + (1 - s) • v) ∈
feasibleSet g` along `0 < s ≤ 1` when `v` satisfies the active second-order linearizing
inequalities and `w₀` satisfies the strict directional-active inequalities. -/
private lemma eventually_mem_feasibleSet_parabolic [Finite κ] {g : κ → H → ℝ}
    (hg : ∀ j, IsC11 (g j)) {x0 u v w0 : H} (hx0 : x0 ∈ feasibleSet g)
    (hv : ∀ j ∈ activeSet g x0, lexLe (secondOrderConPair g x0 u v j) (0, 0))
    (hw0 : ∀ j ∈ dirActiveSet g x0 u,
      ⟪gradient (g j) x0, w0⟫_ℝ + secondOrderSymmMax (g j) x0 u < 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht0 : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ k in atTop,
      x0 + t k • u + (1 / 2 * (t k) ^ 2) • (s • w0 + (1 - s) • v) ∈ feasibleSet g := by
  simp only [mem_feasibleSet_iff]
  refine eventually_all.2 fun j ↦ ?_
  by_cases hj : j ∈ activeSet g x0
  · have hgj0 : g j x0 = 0 := hj
    have hlt := eventually_parabolic_lt_of_lexLe_and_strict (hg j) hs0 hs1 (hv j hj)
      (fun hgu ↦ hw0 j ⟨hj, hgu⟩) ht_pos ht0
    filter_upwards [hlt] with k hk
    linarith
  · have hgj_lt : g j x0 < 0 := lt_zero_of_notMem_activeSet hx0 hj
    have hcont : ContinuousAt (g j) x0 := ((hg j).1 x0).continuousAt
    have hpt_lim : Tendsto
        (fun k ↦ x0 + t k • u + (1 / 2 * (t k) ^ 2) • (s • w0 + (1 - s) • v))
        atTop (𝓝 x0) := by
      have ht2 : Tendsto (fun k ↦ 1 / 2 * (t k) ^ 2) atTop (𝓝 0) := by
        simpa using (ht0.pow 2).const_mul (1 / 2 : ℝ)
      simpa [zero_smul, add_zero] using
        (tendsto_const_nhds.add (ht0.smul_const u)).add
          (ht2.smul_const (s • w0 + (1 - s) • v))
    filter_upwards [(hcont.tendsto.comp hpt_lim).eventually (Iio_mem_nhds hgj_lt)] with k hk
    exact hk.le

omit [FiniteDimensional ℝ H] in
/-- Diagonal subsequence extraction: if `x⁰ + t₀ k • u + (1 / 2 * (t₀ k) ^ 2) •
(s • w₀ + (1 - s) • v) ∈ S` eventually for every `s ∈ (0, 1]` along `t₀ k = 1 / (k + 1)`, then
`v ∈ secondOrderTangentSet S x⁰ u`. -/
private lemma mem_secondOrderTangentSet_of_eventually_curve {S : Set H} {x0 u v : H} (w0 : H)
    (hcurve : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k : ℕ in atTop,
      x0 + (1 / ((k : ℝ) + 1)) • u +
        (1 / 2 * (1 / ((k : ℝ) + 1)) ^ 2) • (s • w0 + (1 - s) • v) ∈ S) :
    v ∈ secondOrderTangentSet S x0 u := by
  let s : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let t0 : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hs_pos : ∀ m, 0 < s m := fun m ↦ by dsimp [s]; positivity
  have hs_le : ∀ m, s m ≤ 1 := fun m ↦ by
    dsimp [s]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      x0 + t0 k • u + (1 / 2 * (t0 k) ^ 2) • (s m • w0 + (1 - s m) • v) ∈ S := fun m ↦
    eventually_atTop.1 (hcurve (s m) (hs_pos m) (hs_le m))
  choose N hN using hex
  let σ : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hN_le : ∀ m, N m ≤ σ m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hs_lim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0_lim : Tendsto t0 atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mem_secondOrderTangentSet_iff]
  refine ⟨fun m ↦ t0 (σ m), fun m ↦ s m • w0 + (1 - s m) • v,
    fun m ↦ by dsimp [t0]; positivity, ht0_lim.comp hσ_mono.tendsto_atTop, ?_,
    fun m ↦ hN m (σ m) (hN_le m)⟩
  have h1s_lim : Tendsto (fun m ↦ 1 - s m) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim
  simpa [zero_smul, one_smul] using (hs_lim.smul_const w0).add (h1s_lim.smul_const v)

/-! ### Propositions 3.1 and 3.2: Sufficient conditions for `GASORC` and `ASORC` -/

/-- **Proposition 3.1**: Let `x⁰ ∈ feasibleSet g` and `u : H`.
Suppose that for each `i : ι` there exists `vi : H` such that
`⟪gradient (f i) x⁰, vi⟫_ℝ + secondOrderSymmMax (f i) x⁰ u < 0` and
`⟪gradient (g j) x⁰, vi⟫_ℝ + secondOrderSymmMax (g j) x⁰ u < 0` for all `j ∈ dirActiveSet g x⁰ u`.
Then `HoldsGASORC f g x⁰ u` holds. -/
theorem holdsGASORC_of_exists_strict_system [Finite κ] {f : ι → H → ℝ}
    {g : κ → H → ℝ} {x0 u : H} (hf : ∀ i, IsC11 (f i)) (hg : ∀ j, IsC11 (g j))
    (hx0 : x0 ∈ feasibleSet g)
    (hsys : ∀ i : ι, ∃ vi : H,
      (⟪gradient (f i) x0, vi⟫_ℝ + secondOrderSymmMax (f i) x0 u < 0) ∧
      ∀ j ∈ dirActiveSet g x0 u,
        ⟪gradient (g j) x0, vi⟫_ℝ + secondOrderSymmMax (g j) x0 u < 0) :
    HoldsGASORC f g x0 u := by
  intro v hv
  rw [mem_iInter]
  intro i
  obtain ⟨vi, hvi_f, hvi_g⟩ := hsys i
  refine mem_secondOrderTangentSet_of_eventually_curve vi fun s hs0 hs1 ↦ ?_
  let t0 : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht0_pos : ∀ k, 0 < t0 k := fun k ↦ by dsimp [t0]; positivity
  have ht0_lim : Tendsto t0 atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_ev := eventually_parabolic_lt_of_lexLe_and_strict (hf i) hs0 hs1 (hv.1 i)
    (fun _ ↦ hvi_f) ht0_pos ht0_lim
  have hg_ev := eventually_mem_feasibleSet_parabolic hg hx0 hv.2 hvi_g hs0 hs1 ht0_pos ht0_lim
  filter_upwards [hf_ev, hg_ev] with k hfk hgk
  exact ⟨hgk, hfk.le⟩

/-- **Proposition 3.2**: Let `x⁰ ∈ feasibleSet g` and `u : H`. Suppose that for each `i : ι`
there exists `wi : H` such that
`⟪gradient (f k) x⁰, wi⟫_ℝ + secondOrderSymmMax (f k) x⁰ u < 0` for all `k ≠ i` and
`⟪gradient (g j) x⁰, wi⟫_ℝ + secondOrderSymmMax (g j) x⁰ u < 0` for all `j ∈ dirActiveSet g x⁰ u`.
Then `HoldsASORC f g x⁰ u` holds. -/
theorem holdsASORC_of_exists_strict_system [Finite ι] [Finite κ] {f : ι → H → ℝ}
    {g : κ → H → ℝ} {x0 u : H} (hf : ∀ i, IsC11 (f i)) (hg : ∀ j, IsC11 (g j))
    (hx0 : x0 ∈ feasibleSet g)
    (hsys : ∀ i : ι, ∃ wi : H,
      (∀ k, k ≠ i → ⟪gradient (f k) x0, wi⟫_ℝ + secondOrderSymmMax (f k) x0 u < 0) ∧
      ∀ j ∈ dirActiveSet g x0 u,
        ⟪gradient (g j) x0, wi⟫_ℝ + secondOrderSymmMax (g j) x0 u < 0) :
    HoldsASORC f g x0 u := by
  intro v hv
  rw [mem_iInter]
  intro i
  obtain ⟨wi, hwi_f, hwi_g⟩ := hsys i
  refine mem_secondOrderTangentSet_of_eventually_curve wi fun s hs0 hs1 ↦ ?_
  let t0 : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht0_pos : ∀ k, 0 < t0 k := fun k ↦ by dsimp [t0]; positivity
  have ht0_lim : Tendsto t0 atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_ev : ∀ᶠ k in atTop, ∀ r, r ≠ i →
      f r (x0 + t0 k • u + (1 / 2 * (t0 k) ^ 2) • (s • wi + (1 - s) • v)) ≤ f r x0 := by
    refine eventually_all.2 fun r ↦ ?_
    by_cases hri : r = i
    · exact Eventually.of_forall fun _ hne ↦ absurd hri hne
    · filter_upwards [eventually_parabolic_lt_of_lexLe_and_strict (hf r) hs0 hs1 (hv.1 r)
        (fun _ ↦ hwi_f r hri) ht0_pos ht0_lim] with k hfk _
      exact hfk.le
  have hg_ev := eventually_mem_feasibleSet_parabolic hg hx0 hv.2 hwi_g hs0 hs1 ht0_pos ht0_lim
  filter_upwards [hf_ev, hg_ev] with k hfk hgk
  exact ⟨hgk, hfk⟩

/-- **First-order specialization (`GAFORC`) of Proposition 3.1**: if for each `i : ι` there exists
`vi : H` with `⟪gradient (f i) x⁰, vi⟫_ℝ < 0` and `⟪gradient (g j) x⁰, vi⟫_ℝ < 0` for all
`j ∈ activeSet g x⁰`, then `HoldsGAFORC f g x⁰`. -/
theorem holdsGAFORC_of_exists_strict_system [Finite κ] {f : ι → H → ℝ}
    {g : κ → H → ℝ} {x0 : H} (hf : ∀ i, IsC11 (f i)) (hg : ∀ j, IsC11 (g j))
    (hx0 : x0 ∈ feasibleSet g)
    (hsys : ∀ i : ι, ∃ vi : H,
      ⟪gradient (f i) x0, vi⟫_ℝ < 0 ∧ ∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, vi⟫_ℝ < 0) :
    HoldsGAFORC f g x0 := by
  rw [holdsGAFORC_iff]
  refine holdsGASORC_of_exists_strict_system hf hg hx0 fun i ↦ ?_
  obtain ⟨vi, hvi_f, hvi_g⟩ := hsys i
  refine ⟨vi, by simpa using hvi_f, fun j hj ↦ ?_⟩
  rw [dirActiveSet_zero] at hj
  simpa using hvi_g j hj

/-- **First-order specialization (`AFORC`) of Proposition 3.2**: if for each `i : ι` there exists
`wi : H` with `⟪gradient (f k) x⁰, wi⟫_ℝ < 0` for all `k ≠ i` and `⟪gradient (g j) x⁰, wi⟫_ℝ < 0`
for all `j ∈ activeSet g x⁰`, then `HoldsAFORC f g x⁰`. -/
theorem holdsAFORC_of_exists_strict_system [Finite ι] [Finite κ] {f : ι → H → ℝ}
    {g : κ → H → ℝ} {x0 : H} (hf : ∀ i, IsC11 (f i)) (hg : ∀ j, IsC11 (g j))
    (hx0 : x0 ∈ feasibleSet g)
    (hsys : ∀ i : ι, ∃ wi : H,
      (∀ k, k ≠ i → ⟪gradient (f k) x0, wi⟫_ℝ < 0) ∧
      ∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, wi⟫_ℝ < 0) :
    HoldsAFORC f g x0 := by
  rw [holdsAFORC_iff]
  refine holdsASORC_of_exists_strict_system hf hg hx0 fun i ↦ ?_
  obtain ⟨wi, hwi_f, hwi_g⟩ := hsys i
  refine ⟨wi, fun k hki ↦ by simpa using hwi_f k hki, fun j hj ↦ ?_⟩
  rw [dirActiveSet_zero] at hj
  simpa using hwi_g j hj

end RegularitySufficient

end Papers.arxiv_1612_00142
