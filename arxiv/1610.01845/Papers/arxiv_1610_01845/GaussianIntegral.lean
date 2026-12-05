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

public import Papers.arxiv_1610_01845.ConfigurationModel
public import Papers.arxiv_1610_01845.FreeEnergyBasic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hubbard-Stratonovich Transform, Partition Integral, and Laplace Asymptotics

Formalization of the Gaussian / Hubbard-Stratonovich identity, convergence of the partition
integral, product-sum factorization of single-cell weights, exact integral representation of the
grand canonical partition function `Ξ_N(p, μ)`, finite-volume dimensionless pressure `P_N(p, μ)`,
and Laplace's method for its large-`N` asymptotics from Section 2.3 of Yu. V. Kozitsky,
M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a Curie-Weiss system with binary
interactions* (`arXiv:1610.01845v4`, `Dobush_cor.tex`,
lines 407–465 and 684–696).

## Main declarations

- **Hubbard-Stratonovich / Gaussian identity**:
  `Papers.arxiv_1610_01845.integrable_hubbard_stratonovich`,
  `Papers.arxiv_1610_01845.hubbard_stratonovich_exp_sq`.
- **Integrability and positivity of the partition integral**:
  `Papers.arxiv_1610_01845.integrable_exp_mul_freeEnergy`,
  `Papers.arxiv_1610_01845.integral_exp_mul_freeEnergy_pos`.
- **Single-cell product-sum factorization**:
  `Papers.arxiv_1610_01845.CellPartition.summable_exp_mul_prod_singleCellWeight`,
  `Papers.arxiv_1610_01845.CellPartition.tsum_exp_mul_prod_singleCellWeight`,
  `Papers.arxiv_1610_01845.singleCellZ_pow_eq_exp_mul_log`,
  `Papers.arxiv_1610_01845.CellPartition.tsum_exp_mul_prod_singleCellWeight_eq_exp`.
- **Integral representation of the partition function**:
  `Papers.arxiv_1610_01845.CellPartition.partitionFunction_eq_integral_freeEnergy`.
- **Finite-volume dimensionless pressure**:
  `Papers.arxiv_1610_01845.CellPartition.finiteVolumePressure`,
  `Papers.arxiv_1610_01845.CellPartition.finiteVolumePressure_def`,
  `Papers.arxiv_1610_01845.CellPartition.finiteVolumePressure_eq_log_integral_freeEnergy`,
  `Papers.arxiv_1610_01845.modelFiniteVolumePressure`,
  `Papers.arxiv_1610_01845.modelFiniteVolumePressure_def`,
  `Papers.arxiv_1610_01845.CellPartition.finiteVolumePressure_eq_modelFiniteVolumePressure`.
- **Laplace asymptotics for the limiting pressure**:
  `Papers.arxiv_1610_01845.tendsto_one_div_mul_log_integral_exp_freeEnergy`,
  `Papers.arxiv_1610_01845.tendsto_modelFiniteVolumePressure`,
  `Papers.arxiv_1610_01845.tendsto_finiteVolumePressure`,
  `Papers.arxiv_1610_01845.tendsto_finiteVolumePressure_of_neZero`,
  `Papers.arxiv_1610_01845.tendsto_canonical_finiteVolumePressure`.

## Source correspondence

- `Dobush_cor.tex` (§2.3, lines 407–465 and 684–696):
  - Unnumbered Hubbard-Stratonovich display (lines 409–414):
    `integrable_hubbard_stratonovich`, `hubbard_stratonovich_exp_sq`.
  - Eq. `(2.13)`: `CellPartition.partitionFunction_eq_integral_freeEnergy`.
  - Eq. `(2.16)`: `CellPartition.finiteVolumePressure`, `modelFiniteVolumePressure`.
  - Remark 2.1(a) (lines 452–460): `integrable_exp_mul_freeEnergy`.
  - Laplace asymptotics engine for Proposition 2.4 (lines 684–696, Eq. `(2.27)`):
    `tendsto_one_div_mul_log_integral_exp_freeEnergy`, `tendsto_modelFiniteVolumePressure`,
    `tendsto_finiteVolumePressure`, `tendsto_canonical_finiteVolumePressure`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_1610_01845

/-! ### 1. Hubbard-Stratonovich / Gaussian Identity -/

section HubbardStratonovich

private lemma hubbard_stratonovich_exp_eq {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p) (S y : ℝ) :
    Real.exp (-(N : ℝ) * y ^ 2 / (2 * p) + y * S) =
      Real.exp ((p / (2 * (N : ℝ))) * S ^ 2) *
        Real.exp (-((N : ℝ) / (2 * p)) * (y - (p / (N : ℝ)) * S) ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← Real.exp_add]
  congr 1
  field_simp [hN, hp.ne']
  ring

/-- Integrability of the Hubbard-Stratonovich Gaussian integrand
`y ↦ exp (-N * y^2 / (2*p) + y * S)` on `ℝ` for `N ≥ 1` and `p > 0`. -/
theorem integrable_hubbard_stratonovich {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p) (S : ℝ) :
    Integrable fun y : ℝ ↦ Real.exp (-(N : ℝ) * y ^ 2 / (2 * p) + y * S) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hb : 0 < (N : ℝ) / (2 * p) := div_pos hN (by positivity)
  have heq : (fun y : ℝ ↦ Real.exp (-(N : ℝ) * y ^ 2 / (2 * p) + y * S)) =
      fun y ↦ Real.exp ((p / (2 * (N : ℝ))) * S ^ 2) *
        Real.exp (-((N : ℝ) / (2 * p)) * (y - (p / (N : ℝ)) * S) ^ 2) :=
    funext (hubbard_stratonovich_exp_eq hp S)
  rw [heq]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right ((p / (N : ℝ)) * S)).const_mul _

/-- Hubbard-Stratonovich / Gaussian integral identity:
`exp ((p / (2*N)) * S^2) = √(N / (2πp)) * ∫ y, exp (-N * y^2 / (2*p) + y * S)`. -/
theorem hubbard_stratonovich_exp_sq {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p) (S : ℝ) :
    Real.exp ((p / (2 * (N : ℝ))) * S ^ 2) =
      Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
        ∫ y : ℝ, Real.exp (-(N : ℝ) * y ^ 2 / (2 * p) + y * S) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let b : ℝ := (N : ℝ) / (2 * p)
  let c : ℝ := (p / (N : ℝ)) * S
  have hint : ∫ y : ℝ, Real.exp (-(N : ℝ) * y ^ 2 / (2 * p) + y * S) =
      Real.exp ((p / (2 * (N : ℝ))) * S ^ 2) * Real.sqrt (Real.pi / b) := by
    simp_rw [hubbard_stratonovich_exp_eq hp S]
    rw [integral_const_mul, integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) c, integral_gaussian b]
  have hsqrt : Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) * Real.sqrt (Real.pi / b) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hid : ((N : ℝ) / (2 * Real.pi * p)) * (Real.pi / b) = 1 := by
      simp only [b]; field_simp [hN.ne', hp.ne', Real.pi_ne_zero]
    rw [hid, Real.sqrt_one]
  rw [hint, mul_left_comm, hsqrt, mul_one]

end HubbardStratonovich

/-! ### 2. Convergence and Positivity of the Partition Integral -/

section PartitionIntegral

/-- Integrability of `y ↦ exp (N * freeEnergy a v y p μ)` on `ℝ` for `a > 1`, `v ≥ 0`,
`p > 0`, and `N ≥ 1`. -/
theorem integrable_exp_mul_freeEnergy {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ : ℝ) {N : ℕ} [NeZero N] :
    Integrable fun y : ℝ ↦ Real.exp ((N : ℝ) * freeEnergy a v y p μ) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let c : ℝ := (a - 1) / (4 * a * p)
  let C : ℝ := |μ| ^ 2 * p / (a * (a - 1) * p ^ 2) + |μ| ^ 2 / (2 * a * p) + v
  have hc : 0 < c := div_pos (sub_pos.mpr ha) (by positivity)
  have hNc : 0 < (N : ℝ) * c := mul_pos hN hc
  have hcont : Continuous fun y : ℝ ↦ Real.exp ((N : ℝ) * freeEnergy a v y p μ) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_freeEnergy hv (mul_pos ha0 hp).le y μ).continuousAt))
  have hbound : ∀ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a v y p μ) ≤
      Real.exp ((N : ℝ) * C) * Real.exp (-((N : ℝ) * c) * y ^ 2) := fun y ↦ by
    have hle := freeEnergy_le_of_bounds (M := |μ|) ha hv hp le_rfl le_rfl le_rfl y
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc (N : ℝ) * freeEnergy a v y p μ
        ≤ (N : ℝ) * (-c * y ^ 2 + C) := mul_le_mul_of_nonneg_left hle hN.le
      _ = (N : ℝ) * C + -((N : ℝ) * c) * y ^ 2 := by ring
  refine ((integrable_exp_neg_mul_sq hNc).const_mul (Real.exp ((N : ℝ) * C))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hbound y

private lemma lower_bound_integral_exp_mul_Icc {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v)
    (hp : 0 < p) (μ : ℝ) {N : ℕ} [NeZero N] {a₀ b₀ L : ℝ} (hab : a₀ ≤ b₀)
    (hL : ∀ y ∈ Set.Icc a₀ b₀, L ≤ freeEnergy a v y p μ) :
    (b₀ - a₀) * Real.exp ((N : ℝ) * L) ≤ ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a v y p μ) := by
  let s : Set ℝ := Set.Icc a₀ b₀
  have hs : MeasurableSet s := measurableSet_Icc
  have hint_N := integrable_exp_mul_freeEnergy ha hv hp μ (N := N)
  have hint_ind : Integrable (s.indicator fun _ : ℝ ↦ Real.exp ((N : ℝ) * L)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator hs
  have hle : ∀ y : ℝ,
      s.indicator (fun _ : ℝ ↦ Real.exp ((N : ℝ) * L)) y ≤
        Real.exp ((N : ℝ) * freeEnergy a v y p μ) := fun y ↦ by
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hL y hy) (Nat.cast_nonneg N))
    · rw [Set.indicator_of_notMem hy]
      exact (Real.exp_pos _).le
  have hmono := integral_mono hint_ind hint_N hle
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab)] at hmono
  exact hmono

/-- Strict positivity of `∫ y, exp (N * freeEnergy a v y p μ)` for `a > 1`, `v ≥ 0`,
`p > 0`, and `N ≥ 1`. -/
theorem integral_exp_mul_freeEnergy_pos {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ : ℝ) {N : ℕ} [NeZero N] :
    0 < ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a v y p μ) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hcont : Continuous fun y : ℝ ↦ freeEnergy a v y p μ :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_freeEnergy hv (mul_pos ha0 hp).le y μ).continuousAt
  obtain ⟨y₁, _, hy₁⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  have hlow := lower_bound_integral_exp_mul_Icc ha hv hp μ (N := N) zero_le_one
    (fun y hy ↦ hy₁ hy)
  have hpos : 0 < ((1 : ℝ) - 0) * Real.exp ((N : ℝ) * freeEnergy a v y₁ p μ) := by positivity
  exact lt_of_lt_of_le hpos hlow

end PartitionIntegral

/-! ### 3. Product-Sum Factorization of Single-Cell Weights -/

section ProductSum

private lemma summable_pi_fin_prod {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    ∀ m : ℕ, Summable fun ϱ : Fin m → ℕ ↦ ∏ ℓ : Fin m, g (ϱ ℓ)
  | 0 =>
      (hasSum_single (Fin.elim0 : Fin 0 → ℕ)
        fun ϱ h ↦ (h (Subsingleton.elim _ _)).elim).summable
  | m + 1 => by
    have hg_norm : Summable fun n : ℕ ↦ ‖g n‖ :=
      hg.congr fun n ↦ (Real.norm_of_nonneg (hg_nn n)).symm
    have h_ih := summable_pi_fin_prod hg_nn hg m
    have h_ih_norm : Summable fun ϱ : Fin m → ℕ ↦ ‖∏ ℓ : Fin m, g (ϱ ℓ)‖ :=
      h_ih.congr fun ϱ ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun ℓ _ ↦ hg_nn (ϱ ℓ))).symm
    have hpair : Summable fun q : ℕ × (Fin m → ℕ) ↦ g q.1 * ∏ ℓ : Fin m, g (q.2 ℓ) :=
      summable_mul_of_summable_norm hg_norm h_ih_norm
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    refine (e.summable_iff (f := fun ϱ : Fin (m + 1) → ℕ ↦ ∏ ℓ : Fin (m + 1), g (ϱ ℓ))).mp ?_
    refine hpair.congr fun q ↦ ?_
    dsimp only [Function.comp_def, e]
    rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
    simp

private lemma tsum_pi_fin_prod {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    ∀ m : ℕ, ∑' ϱ : Fin m → ℕ, ∏ ℓ : Fin m, g (ϱ ℓ) = (∑' n : ℕ, g n) ^ m
  | 0 => by
    have h0 : ∑' ϱ : Fin 0 → ℕ, ∏ ℓ : Fin 0, g (ϱ ℓ) = 1 := by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun ϱ h ↦ (h (Subsingleton.elim _ _)).elim]
      exact Finset.prod_empty
    rw [h0, pow_zero]
  | m + 1 => by
    have hg_norm : Summable fun n : ℕ ↦ ‖g n‖ :=
      hg.congr fun n ↦ (Real.norm_of_nonneg (hg_nn n)).symm
    have h_ih := summable_pi_fin_prod hg_nn hg m
    have h_ih_norm : Summable fun ϱ : Fin m → ℕ ↦ ‖∏ ℓ : Fin m, g (ϱ ℓ)‖ :=
      h_ih.congr fun ϱ ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun ℓ _ ↦ hg_nn (ϱ ℓ))).symm
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.tsum_eq]
    have hterm : (fun q : ℕ × (Fin m → ℕ) ↦ ∏ ℓ : Fin (m + 1), g (e q ℓ)) =
        fun q ↦ g q.1 * ∏ ℓ : Fin m, g (q.2 ℓ) := by
      ext q
      dsimp only [e]
      rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
      simp
    rw [hterm, ← tsum_mul_tsum_of_summable_norm hg_norm h_ih_norm,
      tsum_pi_fin_prod hg_nn hg m, pow_succ']

private lemma exp_mul_singleCellWeight_eq {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (a p y μ : ℝ) (n : ℕ) :
    Real.exp (y * (n : ℝ)) * P.singleCellWeight a p μ n =
      (n : ℝ) ^ 0 * P.cellVol ^ n / (n.factorial : ℝ) *
        Real.exp ((y + μ) * (n : ℝ) - (a * p / 2) * (n : ℝ) ^ 2) := by
  rw [P.singleCellWeight_def, pow_zero, one_mul]
  have heq : (P.cellVol ^ n / (n.factorial : ℝ)) *
      Real.exp (μ * (n : ℝ) - (1 / 2 : ℝ) * a * p * (n : ℝ) ^ 2) =
      (P.cellVol ^ n / (n.factorial : ℝ)) *
        Real.exp (μ * (n : ℝ) - (a * p / 2) * (n : ℝ) ^ 2) := by ring_nf
  rw [heq, ← mul_assoc, mul_comm (Real.exp (y * (n : ℝ))), mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma exp_mul_sum_mul_prod_singleCellWeight {d N : ℕ} {c : ℝ}
    (P : CellPartition d N c) (a p y μ : ℝ) (ϱ : Fin N → ℕ) :
    Real.exp (y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ)) * (∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ)) =
      ∏ ℓ : Fin N, (Real.exp (y * (ϱ ℓ : ℝ)) * P.singleCellWeight a p μ (ϱ ℓ)) := by
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]

namespace CellPartition

/-- Summability over occupation vectors `ϱ : Fin N → ℕ` of
`exp (y * ∑ ℓ, ϱ ℓ) * ∏ ℓ, P.singleCellWeight a p μ (ϱ ℓ)` for `a > 0` and `p > 0`. -/
theorem summable_exp_mul_prod_singleCellWeight {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (y μ : ℝ) :
    Summable fun ϱ : Fin N → ℕ ↦
      Real.exp (y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ)) *
        (∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ)) := by
  let g : ℕ → ℝ := fun n ↦ Real.exp (y * (n : ℝ)) * P.singleCellWeight a p μ n
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦
    mul_nonneg (Real.exp_pos _).le (P.singleCellWeight_pos a p μ n).le
  have hg_sum : Summable g :=
    (summable_cellMomentSum 0 (mul_pos ha hp).le (y + μ) (v := P.cellVol)).congr
      fun n ↦ (exp_mul_singleCellWeight_eq P a p y μ n).symm
  exact (summable_pi_fin_prod hg_nn hg_sum N).congr
    fun ϱ ↦ (exp_mul_sum_mul_prod_singleCellWeight P a p y μ ϱ).symm

/-- Product-sum factorization of single-cell weights:
`∑' ϱ, exp (y * ∑ ℓ, ϱ ℓ) * ∏ ℓ, π(ϱ ℓ, μ) = K(y, p, μ)^N`. -/
theorem tsum_exp_mul_prod_singleCellWeight {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (y μ : ℝ) :
    ∑' ϱ : Fin N → ℕ, Real.exp (y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ)) *
        (∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ)) =
      (singleCellZ a P.cellVol y p μ) ^ N := by
  let g : ℕ → ℝ := fun n ↦ Real.exp (y * (n : ℝ)) * P.singleCellWeight a p μ n
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦
    mul_nonneg (Real.exp_pos _).le (P.singleCellWeight_pos a p μ n).le
  have hg_sum : Summable g :=
    (summable_cellMomentSum 0 (mul_pos ha hp).le (y + μ) (v := P.cellVol)).congr
      fun n ↦ (exp_mul_singleCellWeight_eq P a p y μ n).symm
  have hg_tsum : ∑' n : ℕ, g n = singleCellZ a P.cellVol y p μ := by
    rw [singleCellZ_def, cellMomentSum_def]
    exact tsum_congr (exp_mul_singleCellWeight_eq P a p y μ)
  calc ∑' ϱ : Fin N → ℕ, Real.exp (y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ)) *
          (∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ))
      = ∑' ϱ : Fin N → ℕ, ∏ ℓ : Fin N, g (ϱ ℓ) :=
        tsum_congr (exp_mul_sum_mul_prod_singleCellWeight P a p y μ)
    _ = (∑' n : ℕ, g n) ^ N := tsum_pi_fin_prod hg_nn hg_sum N
    _ = (singleCellZ a P.cellVol y p μ) ^ N := by rw [hg_tsum]

end CellPartition

/-- Exponential-logarithmic form `(singleCellZ a v y p μ)^N = exp (N * log (singleCellZ a v y p μ))`
for `a > 0`, `v ≥ 0`, `p > 0`. -/
theorem singleCellZ_pow_eq_exp_mul_log {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (y μ : ℝ) (N : ℕ) :
    (singleCellZ a v y p μ) ^ N = Real.exp ((N : ℝ) * Real.log (singleCellZ a v y p μ)) := by
  rw [Real.exp_nat_mul, Real.exp_log (pos_singleCellZ ha hv hp y μ)]

/-- Combined exponential factorization of single-cell weights:
`∑' ϱ, exp (y * ∑ ℓ, ϱ ℓ) * ∏ ℓ, π(ϱ ℓ, μ) = exp (N * log K(y, p, μ))`. -/
theorem CellPartition.tsum_exp_mul_prod_singleCellWeight_eq_exp {d N : ℕ} {c : ℝ}
    (P : CellPartition d N c) {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (y μ : ℝ) :
    ∑' ϱ : Fin N → ℕ, Real.exp (y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ)) *
        (∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ)) =
      Real.exp ((N : ℝ) * Real.log (singleCellZ a P.cellVol y p μ)) := by
  rw [P.tsum_exp_mul_prod_singleCellWeight ha hp y μ,
    singleCellZ_pow_eq_exp_mul_log ha P.cellVol_pos.le hp y μ N]

end ProductSum

/-! ### 4. Integral Representation of the Partition Function -/

section IntegralRepresentation

private lemma summable_exp_sq_mul_prod_singleCellWeight {d N : ℕ} {c : ℝ}
    (P : CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    Summable fun ϱ : Fin N → ℕ ↦
      Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
        ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ) := by
  let g : ℕ → ℝ := fun n ↦ (P.cellVol * Real.exp μ) ^ n / (n.factorial : ℝ)
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
    have hvol := P.cellVol_pos.le
    positivity
  have hg_sum : Summable g := Real.summable_pow_div_factorial (P.cellVol * Real.exp μ)
  refine (summable_pi_fin_prod hg_nn hg_sum N).of_nonneg_of_le (fun ϱ ↦ ?_) (fun ϱ ↦ ?_)
  · exact mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun ℓ _ ↦ (P.singleCellWeight_pos a p μ (ϱ ℓ)).le)
  · have hcs : (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 ≤ (N : ℝ) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun ℓ ↦ (ϱ ℓ : ℝ))
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr P.N_pos
    have hquad : (p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 ≤
        ∑ ℓ : Fin N, (p / 2) * (ϱ ℓ : ℝ) ^ 2 := by
      calc (p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2
          ≤ (p / (2 * (N : ℝ))) * ((N : ℝ) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2 := by field_simp [hN.ne']
        _ = ∑ ℓ : Fin N, (p / 2) * (ϱ ℓ : ℝ) ^ 2 := Finset.mul_sum _ _ _
    have h1 : Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
          ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ) ≤
        ∏ ℓ : Fin N, (Real.exp ((p / 2) * (ϱ ℓ : ℝ) ^ 2) * P.singleCellWeight a p μ (ϱ ℓ)) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hquad)
        (Finset.prod_nonneg fun ℓ _ ↦ (P.singleCellWeight_pos a p μ (ϱ ℓ)).le)
    refine h1.trans (Finset.prod_le_prod₀ (fun ℓ _ ↦ ?_) (fun ℓ _ ↦ ?_))
    · exact mul_nonneg (Real.exp_pos _).le (P.singleCellWeight_pos a p μ (ϱ ℓ)).le
    · rw [P.singleCellWeight_def]
      have hterm : Real.exp ((p / 2) * (ϱ ℓ : ℝ) ^ 2) *
          ((P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ)) *
            Real.exp (μ * (ϱ ℓ : ℝ) - (1 / 2 : ℝ) * a * p * (ϱ ℓ : ℝ) ^ 2)) =
          (P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ)) *
            Real.exp (μ * (ϱ ℓ : ℝ) - ((a - 1) * p / 2) * (ϱ ℓ : ℝ) ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hterm]
      have hexp_le : Real.exp (μ * (ϱ ℓ : ℝ) - ((a - 1) * p / 2) * (ϱ ℓ : ℝ) ^ 2) ≤
          Real.exp (μ * (ϱ ℓ : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        linarith [show 0 ≤ ((a - 1) * p / 2) * (ϱ ℓ : ℝ) ^ 2 by
          have ha1 : 0 ≤ a - 1 := sub_nonneg.mpr ha.le; positivity]
      calc (P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ)) *
            Real.exp (μ * (ϱ ℓ : ℝ) - ((a - 1) * p / 2) * (ϱ ℓ : ℝ) ^ 2)
          ≤ (P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ)) * Real.exp (μ * (ϱ ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le
              (div_nonneg (pow_nonneg P.cellVol_pos.le _) (Nat.cast_nonneg _))
        _ = g (ϱ ℓ) := by
            simp only [g, mul_pow, mul_comm μ (ϱ ℓ : ℝ), Real.exp_nat_mul]; ring

namespace CellPartition

/-- Exact integral representation of the grand canonical partition function `Ξ_N(p, μ)`:
`Ξ_N(p, μ) = √(N / (2πp)) * ∫ y, exp (N * freeEnergy a P.cellVol y p μ)`
for `d ≥ 1`, `a > 1`, and `p > 0`. -/
theorem partitionFunction_eq_integral_freeEnergy {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    P.partitionFunction a p μ =
      Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
        ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a P.cellVol y p μ) := by
  have : NeZero N := ⟨P.N_pos.ne'⟩
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let C : ℝ := Real.sqrt ((N : ℝ) / (2 * Real.pi * p))
  let F : (Fin N → ℕ) → ℝ → ℝ := fun ϱ y ↦
    Real.exp (-(N : ℝ) * y ^ 2 / (2 * p) + y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ)) *
      ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ)
  have hF_int : ∀ ϱ : Fin N → ℕ, Integrable (F ϱ) := fun ϱ ↦
    (integrable_hubbard_stratonovich hp _).mul_const _
  have hF_eval (ϱ : Fin N → ℕ) :
      ∫ y : ℝ, F ϱ y =
        (∫ y : ℝ, Real.exp (-(N : ℝ) * y ^ 2 / (2 * p) + y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ))) *
          ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ) :=
    integral_mul_const _ _
  have hF_norm_sum : Summable fun ϱ : Fin N → ℕ ↦ ∫ y : ℝ, ‖F ϱ y‖ := by
    have hnorm : (fun ϱ : Fin N → ℕ ↦ ∫ y : ℝ, ‖F ϱ y‖) =
        fun ϱ ↦ C⁻¹ * (Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
          ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ)) := by
      ext ϱ
      have hnn : ∀ y : ℝ, ‖F ϱ y‖ = F ϱ y := fun y ↦
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun ℓ _ ↦ (P.singleCellWeight_pos a p μ (ϱ ℓ)).le))
      simp_rw [hnn, hF_eval]
      have hC_pos : 0 < C := Real.sqrt_pos.mpr
        (div_pos (Nat.cast_pos.mpr P.N_pos) (by positivity))
      have hhs := hubbard_stratonovich_exp_sq (N := N) hp (∑ ℓ : Fin N, (ϱ ℓ : ℝ))
      rw [← mul_assoc]
      congr 1
      exact (eq_inv_mul_iff_mul_eq₀ hC_pos.ne').mpr hhs.symm
    rw [hnorm]
    exact (summable_exp_sq_mul_prod_singleCellWeight P ha hp μ).mul_left C⁻¹
  have htsum_int : ∑' ϱ : Fin N → ℕ, ∫ y : ℝ, F ϱ y = ∫ y : ℝ, ∑' ϱ : Fin N → ℕ, F ϱ y :=
    integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have h_inner (y : ℝ) :
      ∑' ϱ : Fin N → ℕ, F ϱ y = Real.exp ((N : ℝ) * freeEnergy a P.cellVol y p μ) := by
    have hsplit (ϱ : Fin N → ℕ) :
        F ϱ y = Real.exp (-(N : ℝ) * y ^ 2 / (2 * p)) *
          (Real.exp (y * ∑ ℓ : Fin N, (ϱ ℓ : ℝ)) *
            ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ)) := by
      simp only [F, Real.exp_add, mul_assoc]
    simp_rw [hsplit, tsum_mul_left,
      P.tsum_exp_mul_prod_singleCellWeight_eq_exp ha0 hp y μ, ← Real.exp_add]
    rw [freeEnergy_def]
    congr 1
    ring
  calc P.partitionFunction a p μ
      = ∑' ϱ : Fin N → ℕ,
          Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
            ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ) :=
        P.partitionFunction_eq_tsum_singleCellWeight ha hp μ
    _ = ∑' ϱ : Fin N → ℕ, C * ∫ y : ℝ, F ϱ y := by
        refine tsum_congr fun ϱ ↦ ?_
        rw [hubbard_stratonovich_exp_sq hp (∑ ℓ : Fin N, (ϱ ℓ : ℝ)), hF_eval, mul_assoc]
    _ = C * ∑' ϱ : Fin N → ℕ, ∫ y : ℝ, F ϱ y := tsum_mul_left
    _ = C * ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a P.cellVol y p μ) := by
        rw [htsum_int]; simp_rw [h_inner]

end CellPartition

end IntegralRepresentation

/-! ### 5. Finite-Volume Dimensionless Pressure -/

section FiniteVolumePressure

namespace CellPartition

/-- Finite-volume dimensionless pressure `P_N(p, μ) = (υ * N)⁻¹ log Ξ_N(p, μ)`. -/
@[expose]
def finiteVolumePressure {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a p μ : ℝ) : ℝ :=
  (1 / (P.cellVol * (N : ℝ))) * Real.log (P.partitionFunction a p μ)

/-- Unfolding formula for `CellPartition.finiteVolumePressure`. -/
theorem finiteVolumePressure_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a p μ : ℝ) :
    P.finiteVolumePressure a p μ =
      (1 / (P.cellVol * (N : ℝ))) * Real.log (P.partitionFunction a p μ) := rfl

/-- Exact integral-logarithmic representation of `P.finiteVolumePressure a p μ`
for `d ≥ 1`, `a > 1`, and `p > 0`. -/
theorem finiteVolumePressure_eq_log_integral_freeEnergy {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    P.finiteVolumePressure a p μ =
      (1 / (P.cellVol * (N : ℝ))) *
        Real.log (Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
          ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a P.cellVol y p μ)) := by
  rw [finiteVolumePressure_def, P.partitionFunction_eq_integral_freeEnergy ha hp μ]

end CellPartition

/-- Partition-independent expression for the finite-volume dimensionless pressure:
`(v * N)⁻¹ * log (√(N / (2πp)) * ∫ y, exp (N * freeEnergy a v y p μ))`. -/
@[expose]
def modelFiniteVolumePressure (N : ℕ) (a v p μ : ℝ) : ℝ :=
  (1 / (v * (N : ℝ))) *
    Real.log (Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
      ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a v y p μ))

/-- Unfolding formula for `modelFiniteVolumePressure`. -/
theorem modelFiniteVolumePressure_def (N : ℕ) (a v p μ : ℝ) :
    modelFiniteVolumePressure N a v p μ =
      (1 / (v * (N : ℝ))) *
        Real.log (Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
          ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a v y p μ)) := rfl

/-- Equality between the partition-based pressure `P.finiteVolumePressure a p μ` and
`modelFiniteVolumePressure N a P.cellVol p μ` for `d ≥ 1`, `a > 1`, and `p > 0`. -/
theorem CellPartition.finiteVolumePressure_eq_modelFiniteVolumePressure {d N : ℕ} [NeZero d]
    {c : ℝ} (P : CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    P.finiteVolumePressure a p μ = modelFiniteVolumePressure N a P.cellVol p μ := by
  rw [P.finiteVolumePressure_eq_log_integral_freeEnergy ha hp μ, modelFiniteVolumePressure_def]

end FiniteVolumePressure

/-! ### 6. Laplace's Method for Global Asymptotics -/

section LaplaceAsymptotics

private lemma tendsto_log_nat_div_nat :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      0 ≤ Real.log (N : ℝ) / (N : ℝ) ∧ Real.log (N : ℝ) / (N : ℝ) ≤ 2 / Real.sqrt (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    refine ⟨div_nonneg (Real.log_nonneg hN_ge1) hN_pos.le, ?_⟩
    have hlog_sq : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      calc Real.log (N : ℝ) = Real.log ((Real.sqrt (N : ℝ)) ^ 2) := by
            rw [Real.sq_sqrt hN_pos.le]
        _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (sub_le_self _ zero_le_one)
    calc Real.log (N : ℝ) / (N : ℝ)
        = (2 * Real.log (Real.sqrt (N : ℝ))) / (N : ℝ) := by rw [hlog_sq]
      _ ≤ (2 * Real.sqrt (N : ℝ)) / (N : ℝ) := by gcongr
      _ = 2 / Real.sqrt (N : ℝ) := by
          rw [show (2 * Real.sqrt (N : ℝ)) / (N : ℝ) =
            (2 * Real.sqrt (N : ℝ)) / (Real.sqrt (N : ℝ) ^ 2) by rw [Real.sq_sqrt hN_pos.le]]
          field_simp [hsqrt_pos.ne']
  have htop : Tendsto (fun N : ℕ ↦ 2 / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Global Laplace asymptotics for the partition integral: for `a > 1`, `v ≥ 0`, `p > 0`, and any
global maximizer `y₀` of `y ↦ freeEnergy a v y p μ`,
`(1 / N) * log (√(N / (2πp)) * ∫ y, exp (N * freeEnergy a v y p μ)) → freeEnergy a v y₀ p μ`. -/
theorem tendsto_one_div_mul_log_integral_exp_freeEnergy {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v)
    (hp : 0 < p) (μ : ℝ) {y₀ : ℝ}
    (hy₀ : IsMaxOn (fun y ↦ freeEnergy a v y p μ) Set.univ y₀) :
    Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) *
        Real.log (Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
          ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a v y p μ)))
      atTop (𝓝 (freeEnergy a v y₀ p μ)) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let E : ℝ → ℝ := fun y ↦ freeEnergy a v y p μ
  let M : ℝ := E y₀
  let c_p : ℝ := 1 / (2 * Real.pi * p)
  have hcp_pos : 0 < c_p := by positivity
  have hE_le : ∀ y : ℝ, E y ≤ M := fun y ↦ hy₀ (Set.mem_univ y)
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_freeEnergy hv (mul_pos ha0 hp).le y μ).continuousAt
  let I₁ : ℝ := ∫ y : ℝ, Real.exp (E y)
  have hI₁_int : Integrable fun y : ℝ ↦ Real.exp (E y) := by
    simpa using integrable_exp_mul_freeEnergy ha hv hp μ (N := 1)
  have hI₁_pos : 0 < I₁ := by
    simpa [I₁] using integral_exp_mul_freeEnergy_pos ha hv hp μ (N := 1)
  let A : ℕ → ℝ := fun N ↦ Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
    ∫ y : ℝ, Real.exp ((N : ℝ) * E y)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hE_cont.continuousAt (x := y₀)) (ε / 2) (half_pos hε)
  have hE_loc : ∀ y ∈ Set.Icc (y₀ - δ / 2) (y₀ + δ / 2), M - ε / 2 ≤ E y := fun y hy ↦ by
    have hdist : dist y y₀ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hdist)).1]
  let u : ℕ → ℝ := fun N ↦
    (1 / 2 : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) +
      ((1 / 2 : ℝ) * Real.log c_p - M + Real.log I₁) / (N : ℝ)
  let l : ℕ → ℝ := fun N ↦
    (1 / 2 : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) +
      ((1 / 2 : ℝ) * Real.log c_p + Real.log δ) / (N : ℝ)
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_log_nat_div_nat).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hl_tend : Tendsto l atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_log_nat_div_nat).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hu_ev : ∀ᶠ N : ℕ in atTop, u N < ε := hu_tend.eventually (Iio_mem_nhds hε)
  have hl_ev : ∀ᶠ N : ℕ in atTop, -(ε / 2) < l N :=
    hl_tend.eventually (Ioi_mem_nhds (show -(ε / 2) < 0 by linarith))
  filter_upwards [eventually_ge_atTop 1, hu_ev, hl_ev] with N hN hu hl
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hI_pos : 0 < ∫ y : ℝ, Real.exp ((N : ℝ) * E y) :=
    integral_exp_mul_freeEnergy_pos ha hv hp μ (N := N)
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) :=
    Real.sqrt_pos.mpr (div_pos hN_pos (by positivity))
  have hA_pos : 0 < A N := mul_pos hsqrt_pos hI_pos
  have hsqrt_log : Real.log (Real.sqrt ((N : ℝ) / (2 * Real.pi * p))) =
      (1 / 2 : ℝ) * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log c_p := by
    rw [show (N : ℝ) / (2 * Real.pi * p) = (N : ℝ) * c_p by simp only [c_p]; ring,
      Real.sqrt_mul hN_pos.le, Real.log_mul (Real.sqrt_pos.mpr hN_pos).ne'
        (Real.sqrt_pos.mpr hcp_pos).ne',
      Real.log_sqrt hN_pos.le, Real.log_sqrt hcp_pos.le]
    ring
  have hI_upper : ∫ y : ℝ, Real.exp ((N : ℝ) * E y) ≤
      Real.exp (((N : ℝ) - 1) * M) * I₁ := by
    have hpt : ∀ y : ℝ, Real.exp ((N : ℝ) * E y) ≤ Real.exp (((N : ℝ) - 1) * M) * Real.exp (E y) :=
      fun y ↦ by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmul : ((N : ℝ) - 1) * E y ≤ ((N : ℝ) - 1) * M :=
          mul_le_mul_of_nonneg_left (hE_le y) hN1
        linarith
    have hint_N := integrable_exp_mul_freeEnergy ha hv hp μ (N := N)
    calc ∫ y : ℝ, Real.exp ((N : ℝ) * E y)
        ≤ ∫ y : ℝ, Real.exp (((N : ℝ) - 1) * M) * Real.exp (E y) :=
          integral_mono hint_N (hI₁_int.const_mul _) hpt
      _ = Real.exp (((N : ℝ) - 1) * M) * I₁ := integral_const_mul _ _
  have hA_upper : (1 / (N : ℝ)) * Real.log (A N) ≤ M + u N := by
    have hmul : A N ≤ Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
        (Real.exp (((N : ℝ) - 1) * M) * I₁) :=
      mul_le_mul_of_nonneg_left hI_upper hsqrt_pos.le
    have hlog := Real.log_le_log hA_pos hmul
    rw [Real.log_mul hsqrt_pos.ne' (mul_pos (Real.exp_pos _) hI₁_pos).ne',
      Real.log_mul (Real.exp_pos _).ne' hI₁_pos.ne', Real.log_exp, hsqrt_log] at hlog
    have hscaled := mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_one hN_pos.le)
    refine hscaled.trans_eq ?_
    simp only [u]; field_simp [hN_pos.ne']; ring
  have hI_lower : δ * Real.exp ((N : ℝ) * (M - ε / 2)) ≤
      ∫ y : ℝ, Real.exp ((N : ℝ) * E y) := by
    have hlow := lower_bound_integral_exp_mul_Icc ha hv hp μ (N := N) (by linarith) hE_loc
    simpa [show y₀ + δ / 2 - (y₀ - δ / 2) = δ by ring] using hlow
  have hA_lower : M - ε / 2 + l N ≤ (1 / (N : ℝ)) * Real.log (A N) := by
    have hmul : Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
        (δ * Real.exp ((N : ℝ) * (M - ε / 2))) ≤ A N :=
      mul_le_mul_of_nonneg_left hI_lower hsqrt_pos.le
    have hrhs_pos : 0 < Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
        (δ * Real.exp ((N : ℝ) * (M - ε / 2))) := by positivity
    have hlog := Real.log_le_log hrhs_pos hmul
    rw [Real.log_mul hsqrt_pos.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hsqrt_log] at hlog
    have hscaled := mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_one hN_pos.le)
    refine le_trans (le_of_eq ?_) hscaled
    simp only [l]; field_simp [hN_pos.ne']; ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Limiting dimensionless pressure in the partition-independent model formulation:
`modelFiniteVolumePressure N a v p μ → (1 / v) * freeEnergy a v y₀ p μ` as `N → ∞`
for `a > 1`, `v > 0`, `p > 0`, and any global maximizer `y₀` of `freeEnergy a v · p μ`. -/
theorem tendsto_modelFiniteVolumePressure {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (μ : ℝ) {y₀ : ℝ} (hy₀ : IsMaxOn (fun y ↦ freeEnergy a v y p μ) Set.univ y₀) :
    Tendsto (fun N : ℕ ↦ modelFiniteVolumePressure N a v p μ) atTop
      (𝓝 ((1 / v) * freeEnergy a v y₀ p μ)) := by
  have heq : (fun N : ℕ ↦ modelFiniteVolumePressure N a v p μ) =
      fun N : ℕ ↦ (1 / v) * ((1 / (N : ℝ)) *
        Real.log (Real.sqrt ((N : ℝ) / (2 * Real.pi * p)) *
          ∫ y : ℝ, Real.exp ((N : ℝ) * freeEnergy a v y p μ))) := by
    ext N
    rw [modelFiniteVolumePressure_def, ← mul_assoc]
    congr 1
    rw [one_div, one_div, one_div, mul_inv, mul_comm (v⁻¹)]
  rw [heq]
  exact (tendsto_one_div_mul_log_integral_exp_freeEnergy ha hv.le hp μ hy₀).const_mul (1 / v)

/-- Limiting finite-volume dimensionless pressure along any sequence of partitions
`P : ∀ N, CellPartition d (N + 1) c` for `d ≥ 1`, `a > 1`, `p > 0`. -/
theorem tendsto_finiteVolumePressure {d : ℕ} [NeZero d] {c : ℝ}
    (P : ∀ N : ℕ, CellPartition d (N + 1) c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ)
    {y₀ : ℝ} (hy₀ : IsMaxOn (fun y ↦ freeEnergy a (c ^ d) y p μ) Set.univ y₀) :
    Tendsto (fun N : ℕ ↦ (P N).finiteVolumePressure a p μ) atTop
      (𝓝 ((1 / (c ^ d)) * freeEnergy a (c ^ d) y₀ p μ)) := by
  have hvol : 0 < c ^ d := pow_pos (P 0).c_pos d
  have heq : (fun N : ℕ ↦ (P N).finiteVolumePressure a p μ) =
      fun N : ℕ ↦ modelFiniteVolumePressure (N + 1) a (c ^ d) p μ := by
    ext N
    rw [(P N).finiteVolumePressure_eq_modelFiniteVolumePressure ha hp μ, (P N).cellVol_def]
  rw [heq]
  exact (tendsto_modelFiniteVolumePressure ha hvol hp μ hy₀).comp (tendsto_add_atTop_nat 1)

/-- Limiting finite-volume dimensionless pressure along any `[NeZero N]`-indexed sequence of
partitions `P : ∀ N, [NeZero N] → CellPartition d N c` evaluated at `N + 1`. -/
theorem tendsto_finiteVolumePressure_of_neZero {d : ℕ} [NeZero d] {c : ℝ}
    (P : ∀ N : ℕ, [NeZero N] → CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p)
    (μ : ℝ) {y₀ : ℝ} (hy₀ : IsMaxOn (fun y ↦ freeEnergy a (c ^ d) y p μ) Set.univ y₀) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).finiteVolumePressure a p μ) atTop
      (𝓝 ((1 / (c ^ d)) * freeEnergy a (c ^ d) y₀ p μ)) :=
  tendsto_finiteVolumePressure (fun N ↦ P (N + 1)) ha hp μ hy₀

/-- Limiting finite-volume dimensionless pressure along the canonical partition sequence
`CellPartition.canonical d (N + 1) hc`. -/
theorem tendsto_canonical_finiteVolumePressure {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 < c)
    {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) {y₀ : ℝ}
    (hy₀ : IsMaxOn (fun y ↦ freeEnergy a (c ^ d) y p μ) Set.univ y₀) :
    Tendsto (fun N : ℕ ↦ (CellPartition.canonical d (N + 1) hc).finiteVolumePressure a p μ) atTop
      (𝓝 ((1 / (c ^ d)) * freeEnergy a (c ^ d) y₀ p μ)) :=
  tendsto_finiteVolumePressure (fun N ↦ CellPartition.canonical d (N + 1) hc) ha hp μ hy₀

end LaplaceAsymptotics

end Papers.arxiv_1610_01845
