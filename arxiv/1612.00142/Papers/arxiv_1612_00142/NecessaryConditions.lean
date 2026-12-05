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

import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Necessary Optimality Conditions for Geoffrion Proper Efficiency (`arXiv:1612.00142`)

This module formalizes the first- and second-order necessary optimality conditions for
Geoffrion properly efficient solutions of inequality-constrained nonsmooth multiobjective
optimization problems `(VP)` from Huy, Kim, and Tuyen (`arXiv:1612.00142`, Section 4):

1. **First-order necessary condition under `GAFORC`**:
   `not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient` proves that at a Geoffrion
   properly efficient solution `x⁰` satisfying `GAFORC`, no direction `u` simultaneously has
   nonpositive inner product with every `gradient (f i) x⁰`, strictly negative inner product
   with at least one `gradient (f i) x⁰`, and nonpositive inner product with every active
   constraint gradient `gradient (g j) x⁰` (`j ∈ activeSet g x⁰`).
2. **Second-order lexicographic necessary condition under critical-cone `GASORC`**:
   `not_exists_secondOrder_lex_descent_of_isGeoffrionProperlyEfficient` proves that when each
   `f i` belongs to `C^{1,1}(H)` and `GASORC` holds at `x⁰` along every critical direction
   `u ∈ criticalCone f g x⁰`, no pair `(u, v)` satisfies the second-order lexicographic descent
   system `F²ᵢ(x⁰; u, v) ≤_lex (0, 0)`, `∃ i, F²ᵢ(x⁰; u, v) <_lex (0, 0)`, and
   `G²ⱼ(x⁰; u, v) ≤_lex (0, 0)` (`j ∈ activeSet g x⁰`).
3. **Strong second-order Karush--Kuhn--Tucker (`SSKKT`) necessary conditions**:
   Applying Tucker's theorem of the alternative (`TauCeti`) in `H × ℝ` to the directional slice
   of the second-order descent system yields `HoldsSSKKT f g x⁰ u` at any Geoffrion properly
   efficient solution `x⁰` and critical direction `u ∈ criticalCone f g x⁰` under
   `HoldsGASORC f g x⁰ u` together with either `HoldsGAFORC f g x⁰`
   (`holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsGAFORC`) or nonemptiness of
   `secondOrderLinearizingSet f g x⁰ u`
   (`holdsSSKKT_of_isGeoffrionProperlyEfficient_of_nonempty`).
4. **Abadie regularity specializations**:
   Corollaries replacing `GAFORC` / `GASORC` by `AFORC` / `ASORC` when `[Nontrivial ι]`.

## Main declarations

- `Papers.arxiv_1612_00142.not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient`
- `Papers.arxiv_1612_00142.not_exists_secondOrder_lex_descent_of_isGeoffrionProperlyEfficient`
- `Papers.arxiv_1612_00142.holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsGAFORC`
- `Papers.arxiv_1612_00142.holdsSSKKT_of_isGeoffrionProperlyEfficient_of_nonempty`
- Remark 4.1(ii) corollaries (`*_of_holdsAFORC`, `*_of_holdsASORC`,
  `*_of_holdsASORC_of_holdsAFORC`, and `*_of_holdsASORC_of_nonempty`).

## Source correspondence

Anchored to Huy, Kim, and Tuyen (`arXiv:1612.00142`, Section 4):

- Theorem 4.1: `not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient`.
- Theorem 4.2: `not_exists_secondOrder_lex_descent_of_isGeoffrionProperlyEfficient`.
- Theorem 4.3 (with `GAFORC` or `L²(Q; x⁰, u) ≠ ∅`):
  `holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsGAFORC` and
  `holdsSSKKT_of_isGeoffrionProperlyEfficient_of_nonempty`.
- Remark 4.1(ii) (with `[Nontrivial ι]`):
  `not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient_of_holdsAFORC`,
  `not_exists_secondOrder_lex_descent_of_isGeoffrionProperlyEfficient_of_holdsASORC`,
  `holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsASORC_of_holdsAFORC`, and
  `holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsASORC_of_nonempty`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the additional hypothesis (`GAFORC` or
`L²(Q; x⁰, u) ≠ ∅`) needed in Theorem 4.3 and Remark 4.1(ii) to rule out the degenerate Tucker
alternative `ε̄ = 0` when `L²(Q; x⁰, u) = ∅` and `GAFORC` fails (with a smooth polynomial
counterexample in `Examples.lean`), as well as the `[Nontrivial ι]` (`l ≥ 2`) hypothesis on the
`AFORC`/`ASORC` corollaries in Remark 4.1(ii).
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1612_00142

/-! ### Private Helpers -/

private lemma tendsto_sub_div_of_differentiableAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {x0 u : H}
    (hφ : DifferentiableAt ℝ φ x0) {s : ℕ → ℝ} {w : ℕ → H}
    (hs_pos : ∀ k, 0 < s k) (hs0 : Tendsto s atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 u)) :
    Tendsto (fun k ↦ (φ (x0 + s k • w k) - φ x0) / s k) atTop
      (𝓝 ⟪gradient φ x0, u⟫_ℝ) := by
  have hlin : Tendsto (fun k ↦ ⟪gradient φ x0, w k⟫_ℝ) atTop (𝓝 ⟪gradient φ x0, u⟫_ℝ) :=
    tendsto_const_nhds.inner hw
  have hrem : Tendsto (fun k ↦
      (φ (x0 + s k • w k) - φ x0 - s k * ⟪gradient φ x0, w k⟫_ℝ) / s k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := ‖u‖ + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hw.norm 1 zero_lt_one
    have hlo := (hφ.hasGradientAt.hasFDerivAt).isLittleO.def
      (div_pos hε (by positivity : (0 : ℝ) < 2 * C))
    have hx_lim : Tendsto (fun k ↦ x0 + s k • w k) atTop (𝓝 x0) := by
      simpa using tendsto_const_nhds.add (hs0.smul hw)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (hx_lim.eventually hlo)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hw_le : ‖w k‖ ≤ C := by
      have h1 := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
      rw [Real.dist_eq] at h1
      linarith [le_abs_self (‖w k‖ - ‖u‖)]
    have h2 := hK₂ k (le_trans (le_max_right K₁ K₂) hk)
    simp only [add_sub_cancel_left, InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
      Real.norm_eq_abs] at h2
    have hsk_pos : 0 < s k := hs_pos k
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsk_pos, div_lt_iff₀ hsk_pos]
    calc |φ (x0 + s k • w k) - φ x0 - s k * ⟪gradient φ x0, w k⟫_ℝ|
        ≤ ε / (2 * C) * ‖s k • w k‖ := h2
      _ = ε / (2 * C) * (s k * ‖w k‖) := by rw [norm_smul, Real.norm_of_nonneg hsk_pos.le]
      _ ≤ ε / (2 * C) * (s k * C) := by gcongr
      _ = (ε / 2) * s k := by field_simp [hC_pos.ne']
      _ < ε * s k := by nlinarith
  have hsum := hlin.add hrem
  rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  have hsk_ne : s k ≠ 0 := (hs_pos k).ne'
  field_simp [hsk_ne]
  ring

private lemma not_exists_dirSecondOrder_descent_of_isGeoffrionProperlyEfficient
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Finite ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H}
    (hf : ∀ i, IsC11 (f i))
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hu : u ∈ criticalCone f g x0)
    (hGASORC : HoldsGASORC f g x0 u) :
    ¬ ∃ v : H,
      (∀ i, ⟪gradient (f i) x0, v⟫_ℝ + secondOrderSymmMax (f i) x0 u ≤ 0) ∧
      (∃ i, ⟪gradient (f i) x0, v⟫_ℝ + secondOrderSymmMax (f i) x0 u < 0) ∧
      (∀ j ∈ dirActiveSet g x0 u,
        ⟪gradient (g j) x0, v⟫_ℝ + secondOrderSymmMax (g j) x0 u ≤ 0) := by
  rintro ⟨v, hfv_le, ⟨i0, hfv0_lt⟩, hgv_le⟩
  have hv_lin : v ∈ secondOrderLinearizingSet f g x0 u :=
    (mem_secondOrderLinearizingSet_iff_of_mem_criticalCone hu).2 ⟨hfv_le, hgv_le⟩
  have hv_tan : v ∈ secondOrderTangentSet (rnSet f g x0 i0) x0 u :=
    mem_iInter.1 (hGASORC hv_lin) i0
  obtain ⟨t, w, ht_pos, ht0, hw, hmem⟩ := mem_secondOrderTangentSet_iff.1 hv_tan
  have hfi_c11 : ∀ i, IsC11On Set.univ (f i) := fun i ↦ (hf i).isC11On isOpen_univ
  obtain ⟨σ₁, ξ0, hσ₁_mono, hξ0_mem, hlim0⟩ :=
    (hfi_c11 i0).exists_subseq_tendsto_parabolic_secondOrderSymmetricSubdiff
      (Set.mem_univ x0) (hu.1 i0) ht_pos ht0 hw
  let t₁ : ℕ → ℝ := fun k ↦ t (σ₁ k)
  let w₁ : ℕ → H := fun k ↦ w (σ₁ k)
  let x₁ : ℕ → H := fun k ↦ x0 + t₁ k • u + (1 / 2 * (t₁ k) ^ 2) • w₁ k
  have ht₁_pos : ∀ k, 0 < t₁ k := fun k ↦ ht_pos (σ₁ k)
  have ht₁0 : Tendsto t₁ atTop (𝓝 0) := ht0.comp hσ₁_mono.tendsto_atTop
  have hw₁ : Tendsto w₁ atTop (𝓝 v) := hw.comp hσ₁_mono.tendsto_atTop
  have hx₁_feas : ∀ k, x₁ k ∈ feasibleSet g := fun k ↦ (hmem (σ₁ k)).1
  have hξ0_max : ⟪ξ0, u⟫_ℝ ≤ secondOrderSymmMax (f i0) x0 u :=
    inner_le_secondOrderSymmMax_of_mem (hfi_c11 i0) (Set.mem_univ x0) hξ0_mem
  have hlim0_lt : ⟪gradient (f i0) x0, v⟫_ℝ + ⟪ξ0, u⟫_ℝ < 0 := by linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hlim0.eventually (Iio_mem_nhds hlim0_lt))
  have hfi0_lt : ∀ n : ℕ, f i0 (x₁ (n + K₀)) < f i0 x0 := fun n ↦ by
    have hdiv_lt : (f i0 (x₁ (n + K₀)) - f i0 x0) / (1 / 2 * (t₁ (n + K₀)) ^ 2) < 0 :=
      hK₀ (n + K₀) (Nat.le_add_left K₀ n)
    have hhalf_pos : 0 < 1 / 2 * (t₁ (n + K₀)) ^ 2 := by have := ht₁_pos (n + K₀); positivity
    linarith [(div_neg_iff.1 hdiv_lt).resolve_left (fun h ↦ by linarith [h.1])]
  obtain ⟨_, M, hM_pos, hM⟩ := hEff
  have hex_j : ∀ n : ℕ, ∃ j : ι,
      f j x0 < f j (x₁ (n + K₀)) ∧
      f i0 x0 - f i0 (x₁ (n + K₀)) ≤ M * (f j (x₁ (n + K₀)) - f j x0) :=
    fun n ↦ hM (x₁ (n + K₀)) (hx₁_feas (n + K₀)) i0 (hfi0_lt n)
  choose j hj_gt hj_bound using hex_j
  obtain ⟨jStar, hjStar_inf⟩ := Finite.exists_infinite_fiber j
  have hjStar_freq : ∃ᶠ n in atTop, j n = jStar :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hjStar_inf)
  obtain ⟨σ₂, hσ₂_mono, hσ₂_eq⟩ := extraction_of_frequently_atTop hjStar_freq
  let ψ : ℕ → ℕ := fun m ↦ σ₂ m + K₀
  have hψ_mono : StrictMono ψ := fun _ _ hab ↦ Nat.add_lt_add_right (hσ₂_mono hab) K₀
  obtain ⟨σ₃, ξStar, hσ₃_mono, hξStar_mem, hlimStar⟩ :=
    (hfi_c11 jStar).exists_subseq_tendsto_parabolic_secondOrderSymmetricSubdiff
      (Set.mem_univ x0) (hu.1 jStar) (fun m ↦ ht₁_pos (ψ m))
      (ht₁0.comp hψ_mono.tendsto_atTop) (hw₁.comp hψ_mono.tendsto_atTop)
  let ρ : ℕ → ℕ := fun m ↦ ψ (σ₃ m)
  have hρ_mono : StrictMono ρ := hψ_mono.comp hσ₃_mono
  have hlimStar_nn : 0 ≤ ⟪gradient (f jStar) x0, v⟫_ℝ + ⟪ξStar, u⟫_ℝ := by
    refine ge_of_tendsto' hlimStar fun m ↦ ?_
    have hgt : f jStar x0 < f jStar (x₁ (ρ m)) := by
      dsimp [ρ, ψ]
      rw [← hσ₂_eq (σ₃ m)]
      exact hj_gt (σ₂ (σ₃ m))
    have hhalf_pos : 0 < 1 / 2 * (t₁ (ρ m)) ^ 2 := by have := ht₁_pos (ρ m); positivity
    exact div_nonneg (sub_nonneg.2 hgt.le) hhalf_pos.le
  have hξStar_max : ⟪ξStar, u⟫_ℝ ≤ secondOrderSymmMax (f jStar) x0 u :=
    inner_le_secondOrderSymmMax_of_mem (hfi_c11 jStar) (Set.mem_univ x0) hξStar_mem
  have hlimStar_eq : ⟪gradient (f jStar) x0, v⟫_ℝ + ⟪ξStar, u⟫_ℝ = 0 :=
    le_antisymm (by linarith [hfv_le jStar]) hlimStar_nn
  have hlim0_neg :
      Tendsto (fun m ↦ -((f i0 (x₁ (ρ m)) - f i0 x0) / (1 / 2 * (t₁ (ρ m)) ^ 2)))
        atTop (𝓝 (-(⟪gradient (f i0) x0, v⟫_ℝ + ⟪ξ0, u⟫_ℝ))) :=
    (hlim0.comp hρ_mono.tendsto_atTop).neg
  have hlimStar_mul :
      Tendsto (fun m ↦ M * ((f jStar (x₁ (ρ m)) - f jStar x0) / (1 / 2 * (t₁ (ρ m)) ^ 2)))
        atTop (𝓝 (M * (⟪gradient (f jStar) x0, v⟫_ℝ + ⟪ξStar, u⟫_ℝ))) :=
    tendsto_const_nhds.mul hlimStar
  have hle_lim :
      -(⟪gradient (f i0) x0, v⟫_ℝ + ⟪ξ0, u⟫_ℝ) ≤
        M * (⟪gradient (f jStar) x0, v⟫_ℝ + ⟪ξStar, u⟫_ℝ) := by
    refine le_of_tendsto_of_tendsto' hlim0_neg hlimStar_mul fun m ↦ ?_
    have hbd : f i0 x0 - f i0 (x₁ (ρ m)) ≤ M * (f jStar (x₁ (ρ m)) - f jStar x0) := by
      dsimp [ρ, ψ]
      rw [← hσ₂_eq (σ₃ m)]
      exact hj_bound (σ₂ (σ₃ m))
    have h1 : -((f i0 (x₁ (ρ m)) - f i0 x0) / (1 / 2 * (t₁ (ρ m)) ^ 2)) =
        (f i0 x0 - f i0 (x₁ (ρ m))) / (1 / 2 * (t₁ (ρ m)) ^ 2) := by ring
    have h2 : M * ((f jStar (x₁ (ρ m)) - f jStar x0) / (1 / 2 * (t₁ (ρ m)) ^ 2)) =
        (M * (f jStar (x₁ (ρ m)) - f jStar x0)) / (1 / 2 * (t₁ (ρ m)) ^ 2) := by ring
    rw [h1, h2]
    have hhalf_pos : 0 < 1 / 2 * (t₁ (ρ m)) ^ 2 := by have := ht₁_pos (ρ m); positivity
    exact div_le_div_of_nonneg_right hbd hhalf_pos.le
  rw [hlimStar_eq, mul_zero] at hle_lim
  linarith

private lemma sum_subtype_smul_eq_sum_dite {H κ : Type*} [AddCommGroup H] [Module ℝ H] [Fintype κ]
    (P : κ → Prop) [DecidablePred P] (c : {j : κ // P j} → ℝ) (w : κ → H) :
    ∑ j : {j : κ // P j}, c j • w j.1 =
      ∑ j : κ, (if hj : P j then c ⟨j, hj⟩ else 0) • w j := by
  symm
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)
    (fun j _ hj ↦ by
      have hP : ¬ P j := fun hP ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hP⟩)
      simp [hP])]
  refine (Finset.sum_nbij (fun j : {j : κ // P j} ↦ j.1)
    (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j.1, j.2⟩)
    (fun _ _ _ _ hab ↦ Subtype.ext hab)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [j.2])).symm

private lemma sum_subtype_mul_eq_sum_dite {κ : Type*} [Fintype κ]
    (P : κ → Prop) [DecidablePred P] (c : {j : κ // P j} → ℝ) (w : κ → ℝ) :
    ∑ j : {j : κ // P j}, c j * w j.1 =
      ∑ j : κ, (if hj : P j then c ⟨j, hj⟩ else 0) * w j := by
  symm
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)
    (fun j _ hj ↦ by
      have hP : ¬ P j := fun hP ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hP⟩)
      simp [hP])]
  refine (Finset.sum_nbij (fun j : {j : κ // P j} ↦ j.1)
    (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j.1, j.2⟩)
    (fun _ _ _ _ hab ↦ Subtype.ext hab)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [j.2])).symm

private lemma exists_dual_dirActive_tucker {H ι κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι] [Fintype κ]
    (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) :
    ∃ (lam : ι → ℝ) (mu : κ → ℝ) (vBar : H) (εBar : ℝ),
      (∀ i, 0 ≤ lam i) ∧
      (∀ j, 0 ≤ mu j) ∧
      (∀ j, j ∉ dirActiveSet g x0 u → mu j = 0) ∧
      (∑ i, lam i • gradient (f i) x0 + ∑ j, mu j • gradient (g j) x0 = 0) ∧
      (0 ≤ ∑ i, lam i * secondOrderSymmMax (f i) x0 u +
        ∑ j, mu j * secondOrderSymmMax (g j) x0 u) ∧
      εBar ≤ 0 ∧
      (∀ i, 0 ≤ ⟪gradient (f i) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i) x0 u) ∧
      (∀ i, 0 < lam i + (⟪gradient (f i) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i) x0 u)) ∧
      (∀ j ∈ dirActiveSet g x0 u,
        0 ≤ ⟪gradient (g j) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (g j) x0 u) := by
  classical
  let a : ι ⊕ {j : κ // j ∈ dirActiveSet g x0 u} ⊕ Unit → H × ℝ
    | Sum.inl i => (gradient (f i) x0, secondOrderSymmMax (f i) x0 u)
    | Sum.inr (Sum.inl j) => (gradient (g j.1) x0, secondOrderSymmMax (g j.1) x0 u)
    | Sum.inr (Sum.inr ()) => (0, -1)
  obtain ⟨x, y, hx, hsum, hy, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := ℝ) a
  let vBar : H :=
    (InnerProductSpace.toDual ℝ H).symm (y.comp (LinearMap.inl ℝ H ℝ)).toContinuousLinearMap
  let εBar : ℝ := y (0, 1)
  have hy_eval : ∀ (z : H) (ε : ℝ), y (z, ε) = ⟪z, vBar⟫_ℝ + ε * εBar := by
    intro z ε
    have hsplit : (z, ε) = LinearMap.inl ℝ H ℝ z + ε • ((0 : H), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    have hv_eq : y (LinearMap.inl ℝ H ℝ z) = ⟪z, vBar⟫_ℝ := by
      rw [real_inner_comm]
      change (y.comp (LinearMap.inl ℝ H ℝ)).toContinuousLinearMap z =
        InnerProductSpace.toDual ℝ H vBar z
      simp [vBar]
    rw [hv_eq]
  let lam : ι → ℝ := fun i ↦ x (Sum.inl i)
  let mu : κ → ℝ := fun j ↦
    if hj : j ∈ dirActiveSet g x0 u then x (Sum.inr (Sum.inl ⟨j, hj⟩)) else 0
  refine ⟨lam, mu, vBar, εBar, fun i ↦ hx (Sum.inl i), fun j ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_,
    fun i ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · dsimp [mu]
    split_ifs with hj
    · exact hx (Sum.inr (Sum.inl ⟨j, hj⟩))
    · exact le_rfl
  · dsimp [mu]
    split_ifs
    rfl
  · have h1 := congrArg Prod.fst hsum
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Prod.fst_add, Prod.fst_sum,
      Prod.smul_fst, Prod.fst_zero, a, smul_zero, add_zero] at h1
    rw [sum_subtype_smul_eq_sum_dite (· ∈ dirActiveSet g x0 u)
      (fun j ↦ x (Sum.inr (Sum.inl j))) (fun j ↦ gradient (g j) x0)] at h1
    exact h1
  · have h2 := congrArg Prod.snd hsum
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Prod.snd_add, Prod.snd_sum,
      Prod.smul_snd, smul_eq_mul, Prod.snd_zero, a, mul_neg_one] at h2
    rw [sum_subtype_mul_eq_sum_dite (· ∈ dirActiveSet g x0 u)
      (fun j ↦ x (Sum.inr (Sum.inl j))) (fun j ↦ secondOrderSymmMax (g j) x0 u)] at h2
    have hnu : 0 ≤ x (Sum.inr (Sum.inr default)) := hx (Sum.inr (Sum.inr default))
    dsimp [lam, mu]
    linarith
  · have h0 := hy (Sum.inr (Sum.inr ()))
    simp only [a, hy_eval, inner_zero_left, zero_add] at h0
    linarith
  · have hi := hy (Sum.inl i)
    simp only [a, hy_eval] at hi
    linarith [mul_comm (secondOrderSymmMax (f i) x0 u) εBar]
  · have hi := hpos (Sum.inl i)
    simp only [a, hy_eval] at hi
    change 0 < lam i + (⟪gradient (f i) x0, vBar⟫_ℝ +
      secondOrderSymmMax (f i) x0 u * εBar) at hi
    linarith [mul_comm (secondOrderSymmMax (f i) x0 u) εBar]
  · have hj' := hy (Sum.inr (Sum.inl ⟨j, hj⟩))
    simp only [a, hy_eval] at hj'
    linarith [mul_comm (secondOrderSymmMax (g j) x0 u) εBar]

/-! ### Section 4 Main Theorems and Remark 4.1(ii) Corollaries -/

section NecessaryConditions

/-- **Theorem 4.1**: If `x⁰` is a Geoffrion properly efficient solution of `(VP)`, each `f i` is
Fréchet differentiable at `x⁰`, and `GAFORC` holds at `x⁰`, then there is no direction `u`
satisfying the strict first-order descent system. -/
theorem not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Finite ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x0)
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hGAFORC : HoldsGAFORC f g x0) :
    ¬ ∃ u : H,
      (∀ i, ⟪gradient (f i) x0, u⟫_ℝ ≤ 0) ∧
      (∃ i, ⟪gradient (f i) x0, u⟫_ℝ < 0) ∧
      (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0) := by
  rintro ⟨u, hfu_le, ⟨i0, hfu0_lt⟩, hgu_le⟩
  have hu_lin : u ∈ secondOrderLinearizingSet f g x0 0 := by
    rw [secondOrderLinearizingSet_zero_eq_linearizingCone]
    exact ⟨hfu_le, hgu_le⟩
  have hu_tan : u ∈ secondOrderTangentSet (rnSet f g x0 i0) x0 0 :=
    mem_iInter.1 (hGAFORC hu_lin) i0
  obtain ⟨t, w, ht_pos, ht0, hw, hmem⟩ := mem_secondOrderTangentSet_iff.1 hu_tan
  let s : ℕ → ℝ := fun k ↦ 1 / 2 * (t k) ^ 2
  let x : ℕ → H := fun k ↦ x0 + s k • w k
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; have := ht_pos k; positivity
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa [s] using tendsto_const_nhds.mul (ht0.pow 2)
  have hx_feas : ∀ k, x k ∈ feasibleSet g := fun k ↦ by
    have hk := hmem k
    simp only [smul_zero, add_zero] at hk
    exact hk.1
  have hlim0 : Tendsto (fun k ↦ (f i0 (x k) - f i0 x0) / s k) atTop
      (𝓝 ⟪gradient (f i0) x0, u⟫_ℝ) :=
    tendsto_sub_div_of_differentiableAt (hf i0) hs_pos hs0 hw
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hlim0.eventually (Iio_mem_nhds hfu0_lt))
  have hfi0_lt : ∀ n : ℕ, f i0 (x (n + K₀)) < f i0 x0 := fun n ↦ by
    have hdiv_lt : (f i0 (x (n + K₀)) - f i0 x0) / s (n + K₀) < 0 :=
      hK₀ (n + K₀) (Nat.le_add_left K₀ n)
    have hsk_pos : 0 < s (n + K₀) := hs_pos (n + K₀)
    linarith [(div_neg_iff.1 hdiv_lt).resolve_left (fun h ↦ by linarith [h.1])]
  obtain ⟨_, M, hM_pos, hM⟩ := hEff
  have hex_j : ∀ n : ℕ, ∃ j : ι,
      f j x0 < f j (x (n + K₀)) ∧
      f i0 x0 - f i0 (x (n + K₀)) ≤ M * (f j (x (n + K₀)) - f j x0) :=
    fun n ↦ hM (x (n + K₀)) (hx_feas (n + K₀)) i0 (hfi0_lt n)
  choose j hj_gt hj_bound using hex_j
  obtain ⟨jStar, hjStar_inf⟩ := Finite.exists_infinite_fiber j
  have hjStar_freq : ∃ᶠ n in atTop, j n = jStar :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hjStar_inf)
  obtain ⟨σ, hσ_mono, hσ_eq⟩ := extraction_of_frequently_atTop hjStar_freq
  let ψ : ℕ → ℕ := fun m ↦ σ m + K₀
  have hψ_mono : StrictMono ψ := fun _ _ hab ↦ Nat.add_lt_add_right (hσ_mono hab) K₀
  have hlimStar : Tendsto (fun m ↦ (f jStar (x (ψ m)) - f jStar x0) / s (ψ m)) atTop
      (𝓝 ⟪gradient (f jStar) x0, u⟫_ℝ) :=
    (tendsto_sub_div_of_differentiableAt (hf jStar) hs_pos hs0 hw).comp hψ_mono.tendsto_atTop
  have hlimStar_nn : 0 ≤ ⟪gradient (f jStar) x0, u⟫_ℝ := by
    refine ge_of_tendsto' hlimStar fun m ↦ ?_
    have hgt : f jStar x0 < f jStar (x (ψ m)) := by
      dsimp [ψ]
      rw [← hσ_eq m]
      exact hj_gt (σ m)
    exact div_nonneg (sub_nonneg.2 hgt.le) (hs_pos (ψ m)).le
  have hlimStar_eq : ⟪gradient (f jStar) x0, u⟫_ℝ = 0 :=
    le_antisymm (hfu_le jStar) hlimStar_nn
  have hlim0_neg :
      Tendsto (fun m ↦ -((f i0 (x (ψ m)) - f i0 x0) / s (ψ m)))
        atTop (𝓝 (-⟪gradient (f i0) x0, u⟫_ℝ)) :=
    (hlim0.comp hψ_mono.tendsto_atTop).neg
  have hlimStar_mul :
      Tendsto (fun m ↦ M * ((f jStar (x (ψ m)) - f jStar x0) / s (ψ m)))
        atTop (𝓝 (M * ⟪gradient (f jStar) x0, u⟫_ℝ)) :=
    tendsto_const_nhds.mul hlimStar
  have hle_lim : -⟪gradient (f i0) x0, u⟫_ℝ ≤ M * ⟪gradient (f jStar) x0, u⟫_ℝ := by
    refine le_of_tendsto_of_tendsto' hlim0_neg hlimStar_mul fun m ↦ ?_
    have hbd : f i0 x0 - f i0 (x (ψ m)) ≤ M * (f jStar (x (ψ m)) - f jStar x0) := by
      dsimp [ψ]
      rw [← hσ_eq m]
      exact hj_bound (σ m)
    have h1 : -((f i0 (x (ψ m)) - f i0 x0) / s (ψ m)) =
        (f i0 x0 - f i0 (x (ψ m))) / s (ψ m) := by ring
    have h2 : M * ((f jStar (x (ψ m)) - f jStar x0) / s (ψ m)) =
        (M * (f jStar (x (ψ m)) - f jStar x0)) / s (ψ m) := by ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hbd (hs_pos (ψ m)).le
  rw [hlimStar_eq, mul_zero] at hle_lim
  linarith

/-- **Theorem 4.2**: If `x⁰` is a Geoffrion properly efficient solution of `(VP)`, each `f i`
belongs to `C^{1,1}(H)`, and `GASORC` holds at `x⁰` for every critical direction
`u ∈ criticalCone f g x⁰`, then there is no pair `(u, v)` solving the second-order lexicographic
descent system. -/
theorem not_exists_secondOrder_lex_descent_of_isGeoffrionProperlyEfficient
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Finite ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H}
    (hf : ∀ i, IsC11 (f i))
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hCrit : ∀ u ∈ criticalCone f g x0, HoldsGASORC f g x0 u) :
    ¬ ∃ u v : H,
      (∀ i, lexLe (secondOrderObjPair f x0 u v i) (0, 0)) ∧
      (∃ i, lexLt (secondOrderObjPair f x0 u v i) (0, 0)) ∧
      (∀ j ∈ activeSet g x0, lexLe (secondOrderConPair g x0 u v j) (0, 0)) := by
  rintro ⟨u, v, hObjLe, ⟨i0, hObjLt⟩, hConLe⟩
  have hv_lin : v ∈ secondOrderLinearizingSet f g x0 u := ⟨hObjLe, hConLe⟩
  have hu_lin : u ∈ linearizingCone f g x0 :=
    mem_linearizingCone_of_mem_secondOrderLinearizingSet hv_lin
  have hGAFORC : HoldsGAFORC f g x0 := hCrit 0 (zero_mem_criticalCone f g x0)
  have hDiff : ∀ i, DifferentiableAt ℝ (f i) x0 := fun i ↦ (hf i).1 x0
  have hfu_zero : ∀ i, ⟪gradient (f i) x0, u⟫_ℝ = 0 := fun i ↦ by
    refine le_antisymm (hu_lin.1 i) (not_lt.1 fun hlt ↦ ?_)
    exact not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient hDiff hEff hGAFORC
      ⟨u, hu_lin.1, ⟨i, hlt⟩, hu_lin.2⟩
  have hu_crit : u ∈ criticalCone f g x0 := ⟨hfu_zero, hu_lin.2⟩
  obtain ⟨hfv_le, hgv_le⟩ :=
    (mem_secondOrderLinearizingSet_iff_of_mem_criticalCone hu_crit).1 hv_lin
  have hfv0_lt : ⟪gradient (f i0) x0, v⟫_ℝ + secondOrderSymmMax (f i0) x0 u < 0 :=
    (lexLt_zero_iff_snd_neg (hfu_zero i0)).1 hObjLt
  exact not_exists_dirSecondOrder_descent_of_isGeoffrionProperlyEfficient hf hEff hu_crit
    (hCrit u hu_crit) ⟨v, hfv_le, ⟨i0, hfv0_lt⟩, hgv_le⟩

/-- **Theorem 4.3 (`GAFORC` branch)**: At a Geoffrion properly efficient solution `x⁰` with
`∀ i, IsC11 (f i)` and a critical direction `u ∈ criticalCone f g x⁰`, if `GASORC` holds at `x⁰`
for `u` and `GAFORC` holds at `x⁰`, then `SSKKT` holds at `x⁰` for `u`. -/
theorem holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsGAFORC
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] [Fintype κ] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H}
    (hf : ∀ i, IsC11 (f i))
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hu : u ∈ criticalCone f g x0)
    (hGASORC : HoldsGASORC f g x0 u)
    (hGAFORC : HoldsGAFORC f g x0) :
    HoldsSSKKT f g x0 u := by
  classical
  obtain ⟨lam, mu, vBar, εBar, hlam_nn, hmu_nn, hmu_comp, hgrad_eq, hsec_nn,
    hε_nonpos, hy_f, hpos_f, hy_g⟩ := exists_dual_dirActive_tucker f g x0 u
  refine ⟨lam, mu, fun i0 ↦ lt_of_le_of_ne (hlam_nn i0) (fun hlam0 ↦ ?_),
    hmu_nn, hmu_comp, hgrad_eq, hsec_nn⟩
  have hstrict0 : 0 < ⟪gradient (f i0) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i0) x0 u := by
    have h := hpos_f i0
    rw [← hlam0, zero_add] at h
    exact h
  rcases lt_or_eq_of_le hε_nonpos with hε_neg | hε_zero
  · have hε_ne : εBar ≠ 0 := hε_neg.ne
    let v : H := εBar⁻¹ • vBar
    have hinv_neg : εBar⁻¹ < 0 := inv_lt_zero.2 hε_neg
    refine not_exists_dirSecondOrder_descent_of_isGeoffrionProperlyEfficient hf hEff hu hGASORC
      ⟨v, fun i ↦ ?_, ⟨i0, ?_⟩, fun j hj ↦ ?_⟩
    · have h1 : ⟪gradient (f i) x0, v⟫_ℝ + secondOrderSymmMax (f i) x0 u =
          εBar⁻¹ * (⟪gradient (f i) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i) x0 u) := by
        dsimp [v]
        rw [real_inner_smul_right]
        field_simp [hε_ne]
      rw [h1]
      exact mul_nonpos_of_nonpos_of_nonneg hinv_neg.le (hy_f i)
    · have h1 : ⟪gradient (f i0) x0, v⟫_ℝ + secondOrderSymmMax (f i0) x0 u =
          εBar⁻¹ * (⟪gradient (f i0) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i0) x0 u) := by
        dsimp [v]
        rw [real_inner_smul_right]
        field_simp [hε_ne]
      rw [h1]
      exact mul_neg_of_neg_of_pos hinv_neg hstrict0
    · have h1 : ⟪gradient (g j) x0, v⟫_ℝ + secondOrderSymmMax (g j) x0 u =
          εBar⁻¹ * (⟪gradient (g j) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (g j) x0 u) := by
        dsimp [v]
        rw [real_inner_smul_right]
        field_simp [hε_ne]
      rw [h1]
      exact mul_nonpos_of_nonpos_of_nonneg hinv_neg.le (hy_g j hj)
  · simp only [hε_zero, zero_mul, add_zero] at hy_f hstrict0 hy_g
    let S : Finset κ :=
      Finset.univ.filter (fun j : κ ↦ j ∈ activeSet g x0 ∧ j ∉ dirActiveSet g x0 u)
    let t : ℝ := 1 + ∑ j ∈ S, max 0
      (⟪gradient (g j) x0, -vBar⟫_ℝ / (-⟪gradient (g j) x0, u⟫_ℝ))
    have ht_pos : 0 < t := by
      dsimp [t]
      have hsum_nn : 0 ≤ ∑ j ∈ S, max 0
          (⟪gradient (g j) x0, -vBar⟫_ℝ / (-⟪gradient (g j) x0, u⟫_ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
      linarith
    let ut : H := -vBar + t • u
    have hDiff : ∀ i, DifferentiableAt ℝ (f i) x0 := fun i ↦ (hf i).1 x0
    refine not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient hDiff hEff hGAFORC
      ⟨ut, fun i ↦ ?_, ⟨i0, ?_⟩, fun j hj ↦ ?_⟩
    · dsimp [ut]
      rw [inner_add_right, real_inner_smul_right, hu.1 i, mul_zero, add_zero, inner_neg_right]
      linarith [hy_f i]
    · dsimp [ut]
      rw [inner_add_right, real_inner_smul_right, hu.1 i0, mul_zero, add_zero, inner_neg_right]
      linarith
    · by_cases hj_dir : j ∈ dirActiveSet g x0 u
      · dsimp [ut]
        rw [inner_add_right, real_inner_smul_right, hj_dir.2, mul_zero, add_zero, inner_neg_right]
        linarith [hy_g j hj_dir]
      · have hgu_neg : ⟪gradient (g j) x0, u⟫_ℝ < 0 :=
          lt_of_le_of_ne (hu.2 j hj) fun heq ↦ hj_dir ⟨hj, heq⟩
        have hden_pos : 0 < -⟪gradient (g j) x0, u⟫_ℝ := neg_pos.2 hgu_neg
        have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj, hj_dir⟩
        have hle_sum : max 0 (⟪gradient (g j) x0, -vBar⟫_ℝ / (-⟪gradient (g j) x0, u⟫_ℝ)) ≤
            ∑ k ∈ S, max 0 (⟪gradient (g k) x0, -vBar⟫_ℝ / (-⟪gradient (g k) x0, u⟫_ℝ)) :=
          Finset.single_le_sum
            (f := fun k ↦ max 0 (⟪gradient (g k) x0, -vBar⟫_ℝ / (-⟪gradient (g k) x0, u⟫_ℝ)))
            (fun _ _ ↦ le_max_left _ _) hjS
        have hr_le : ⟪gradient (g j) x0, -vBar⟫_ℝ / (-⟪gradient (g j) x0, u⟫_ℝ) ≤ t := by
          dsimp [t]
          linarith [le_max_right (0 : ℝ)
            (⟪gradient (g j) x0, -vBar⟫_ℝ / (-⟪gradient (g j) x0, u⟫_ℝ))]
        have hnum_le : ⟪gradient (g j) x0, -vBar⟫_ℝ ≤ t * (-⟪gradient (g j) x0, u⟫_ℝ) :=
          (div_le_iff₀ hden_pos).1 hr_le
        dsimp [ut]
        rw [inner_add_right, real_inner_smul_right]
        linarith

/-- **Theorem 4.3 (nonempty `L²(Q; x⁰, u)` branch)**: At a Geoffrion properly efficient solution
`x⁰` with `∀ i, IsC11 (f i)` and a critical direction `u ∈ criticalCone f g x⁰`, if `GASORC` holds
at `x⁰` for `u` and `secondOrderLinearizingSet f g x⁰ u` is nonempty, then `SSKKT` holds at `x⁰`
for `u`. -/
theorem holdsSSKKT_of_isGeoffrionProperlyEfficient_of_nonempty
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] [Fintype κ] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H}
    (hf : ∀ i, IsC11 (f i))
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hu : u ∈ criticalCone f g x0)
    (hGASORC : HoldsGASORC f g x0 u)
    (hne : (secondOrderLinearizingSet f g x0 u).Nonempty) :
    HoldsSSKKT f g x0 u := by
  obtain ⟨lam, mu, vBar, εBar, hlam_nn, hmu_nn, hmu_comp, hgrad_eq, hsec_nn,
    hε_nonpos, hy_f, hpos_f, hy_g⟩ := exists_dual_dirActive_tucker f g x0 u
  refine ⟨lam, mu, fun i0 ↦ lt_of_le_of_ne (hlam_nn i0) (fun hlam0 ↦ ?_),
    hmu_nn, hmu_comp, hgrad_eq, hsec_nn⟩
  have hstrict0 : 0 < ⟪gradient (f i0) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i0) x0 u := by
    have h := hpos_f i0
    rw [← hlam0, zero_add] at h
    exact h
  rcases lt_or_eq_of_le hε_nonpos with hε_neg | hε_zero
  · have hε_ne : εBar ≠ 0 := hε_neg.ne
    let v : H := εBar⁻¹ • vBar
    have hinv_neg : εBar⁻¹ < 0 := inv_lt_zero.2 hε_neg
    refine not_exists_dirSecondOrder_descent_of_isGeoffrionProperlyEfficient hf hEff hu hGASORC
      ⟨v, fun i ↦ ?_, ⟨i0, ?_⟩, fun j hj ↦ ?_⟩
    · have h1 : ⟪gradient (f i) x0, v⟫_ℝ + secondOrderSymmMax (f i) x0 u =
          εBar⁻¹ * (⟪gradient (f i) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i) x0 u) := by
        dsimp [v]
        rw [real_inner_smul_right]
        field_simp [hε_ne]
      rw [h1]
      exact mul_nonpos_of_nonpos_of_nonneg hinv_neg.le (hy_f i)
    · have h1 : ⟪gradient (f i0) x0, v⟫_ℝ + secondOrderSymmMax (f i0) x0 u =
          εBar⁻¹ * (⟪gradient (f i0) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (f i0) x0 u) := by
        dsimp [v]
        rw [real_inner_smul_right]
        field_simp [hε_ne]
      rw [h1]
      exact mul_neg_of_neg_of_pos hinv_neg hstrict0
    · have h1 : ⟪gradient (g j) x0, v⟫_ℝ + secondOrderSymmMax (g j) x0 u =
          εBar⁻¹ * (⟪gradient (g j) x0, vBar⟫_ℝ + εBar * secondOrderSymmMax (g j) x0 u) := by
        dsimp [v]
        rw [real_inner_smul_right]
        field_simp [hε_ne]
      rw [h1]
      exact mul_nonpos_of_nonpos_of_nonneg hinv_neg.le (hy_g j hj)
  · simp only [hε_zero, zero_mul, add_zero] at hy_f hstrict0 hy_g
    obtain ⟨v0, hv0⟩ := hne
    obtain ⟨hfv0_le, hgv0_le⟩ :=
      (mem_secondOrderLinearizingSet_iff_of_mem_criticalCone hu).1 hv0
    refine not_exists_dirSecondOrder_descent_of_isGeoffrionProperlyEfficient hf hEff hu hGASORC
      ⟨v0 - vBar, fun i ↦ ?_, ⟨i0, ?_⟩, fun j hj ↦ ?_⟩
    · rw [inner_sub_right]
      linarith [hfv0_le i, hy_f i]
    · rw [inner_sub_right]
      linarith [hfv0_le i0]
    · rw [inner_sub_right]
      linarith [hgv0_le j hj, hy_g j hj]

/-- **Remark 4.1(ii) (first-order `AFORC` corollary)**: When `[Nontrivial ι]`, Theorem 4.1 holds
with `HoldsAFORC f g x⁰` in place of `HoldsGAFORC f g x⁰`. -/
theorem not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient_of_holdsAFORC
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Finite ι] [Nontrivial ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x0)
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hAFORC : HoldsAFORC f g x0) :
    ¬ ∃ u : H,
      (∀ i, ⟪gradient (f i) x0, u⟫_ℝ ≤ 0) ∧
      (∃ i, ⟪gradient (f i) x0, u⟫_ℝ < 0) ∧
      (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0) :=
  not_exists_firstOrder_descent_of_isGeoffrionProperlyEfficient hf hEff hAFORC.holdsGAFORC

/-- **Remark 4.1(ii) (lexicographic `ASORC` corollary)**: When `[Nontrivial ι]`, Theorem 4.2 holds
with `HoldsASORC f g x⁰ u` in place of `HoldsGASORC f g x⁰ u`. -/
theorem not_exists_secondOrder_lex_descent_of_isGeoffrionProperlyEfficient_of_holdsASORC
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Finite ι] [Nontrivial ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H}
    (hf : ∀ i, IsC11 (f i))
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hCrit : ∀ u ∈ criticalCone f g x0, HoldsASORC f g x0 u) :
    ¬ ∃ u v : H,
      (∀ i, lexLe (secondOrderObjPair f x0 u v i) (0, 0)) ∧
      (∃ i, lexLt (secondOrderObjPair f x0 u v i) (0, 0)) ∧
      (∀ j ∈ activeSet g x0, lexLe (secondOrderConPair g x0 u v j) (0, 0)) :=
  not_exists_secondOrder_lex_descent_of_isGeoffrionProperlyEfficient hf hEff
    fun u hu ↦ (hCrit u hu).holdsGASORC

/-- **Remark 4.1(ii) (`SSKKT` corollary under `ASORC` and `AFORC`)**: When `[Nontrivial ι]`,
`SSKKT` holds at `x⁰` for `u ∈ criticalCone f g x⁰` under `HoldsASORC f g x⁰ u` and
`HoldsAFORC f g x⁰`. -/
theorem holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsASORC_of_holdsAFORC
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] [Fintype κ] [Nontrivial ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H}
    (hf : ∀ i, IsC11 (f i))
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hu : u ∈ criticalCone f g x0)
    (hASORC : HoldsASORC f g x0 u)
    (hAFORC : HoldsAFORC f g x0) :
    HoldsSSKKT f g x0 u :=
  holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsGAFORC hf hEff hu
    hASORC.holdsGASORC hAFORC.holdsGAFORC

/-- **Remark 4.1(ii) (`SSKKT` corollary under `ASORC` and nonempty `L²(Q; x⁰, u)`)**: When
`[Nontrivial ι]`, `SSKKT` holds at `x⁰` for `u ∈ criticalCone f g x⁰` under `HoldsASORC f g x⁰ u`
and `(secondOrderLinearizingSet f g x⁰ u).Nonempty`. -/
theorem holdsSSKKT_of_isGeoffrionProperlyEfficient_of_holdsASORC_of_nonempty
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] [Fintype κ] [Nontrivial ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H}
    (hf : ∀ i, IsC11 (f i))
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) (fun x i ↦ f i x) x0)
    (hu : u ∈ criticalCone f g x0)
    (hASORC : HoldsASORC f g x0 u)
    (hne : (secondOrderLinearizingSet f g x0 u).Nonempty) :
    HoldsSSKKT f g x0 u :=
  holdsSSKKT_of_isGeoffrionProperlyEfficient_of_nonempty hf hEff hu hASORC.holdsGASORC hne

end NecessaryConditions

end Papers.arxiv_1612_00142
