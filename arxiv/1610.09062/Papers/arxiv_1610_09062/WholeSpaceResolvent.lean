module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyuan Chen, Feng Zhou, "Isolated
   singularities of positive solutions for Choquard equations in sublinear case",
   arXiv:1610.09062, https://arxiv.org/abs/1610.09062. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1610_09062.YukawaKernelHelpers
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Whole-Space Elliptic Maximum Principle and `C²` Yukawa Resolvent Regularity

Self-contained whole-space coercive elliptic maximum principle, coordinate-trace formula for the
Laplacian on `EuclideanSpace ℝ (Fin N)`, and `C²` regularity of the Yukawa convolution
`yukawaConv 1 g` for bounded Hölder-continuous `g`, supporting `GreenPotential.lean`,
`BrezisLionsHelpers.lean`, and `BrezisLionsDirac.lean` in the formalization of Huyuan Chen and
Feng Zhou, *"Isolated singularities of positive solutions for Choquard equations in sublinear
case"*, `arXiv:1610.09062`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `laplacian_eq_sum_single`: trace of the curried Hessian on `EuclideanSpace ℝ (Fin m)`.
* `le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul`,
  `abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le`,
  `eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_bdd`: whole-space coercive elliptic maximum
  principle and global uniqueness for bounded `C²` solutions.
* `contDiff_two_yukawaConv_of_holderWith`: global `C²` regularity and pointwise PDE
  `-Δ (G_1 ⋆ g) + (G_1 ⋆ g) = g` for bounded `α`-Hölder `g` with `0 < α < 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Real Set TauCeti TauCeti.PDE
  Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

/-! ### 1. Coordinate-Trace Laplacian Formula -/

/-- Express the Laplacian on `EuclideanSpace ℝ (Fin m)` as the trace of the curried Hessian. -/
theorem laplacian_eq_sum_single {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    Δ u x = ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin m) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

/-! ### 2. Whole-Space Coercive Elliptic Maximum Principle -/

section WholeSpaceMaximumPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-sided whole-space coercive elliptic maximum principle via quadratic barrier
penalization. -/
theorem le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {γ u : EuclideanSpace ℝ ι → ℝ} {γ₀ β T F : ℝ}
    (hγ₀ : 0 < γ₀) (hF : 0 ≤ F)
    (ha_nonneg : ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x, (a x).trace ≤ T)
    (hb : ∀ x, ‖b x‖ ≤ β)
    (hγ : ∀ x, γ₀ ≤ γ x)
    (hu : ContDiff ℝ 2 u)
    (hbdd : BddAbove (range u))
    (hsub : ∀ x, -F ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ u x (b x) - γ x * u x)
    (x : EuclideanSpace ℝ ι) :
    u x ≤ F / γ₀ := by
  obtain ⟨M, hM⟩ := hbdd
  have hMu : ∀ y, u y ≤ M := fun y ↦ hM ⟨y, rfl⟩
  set K : ℝ := (2 * |T| + β ^ 2 / γ₀ + 1) / γ₀
  have hK : 0 < K := by positivity
  set ψ : EuclideanSpace ℝ ι → ℝ := fun y ↦ K + ‖y‖ ^ 2
  have hψ_pos : ∀ y, 0 < ψ y := fun y ↦ add_pos_of_pos_of_nonneg hK (sq_nonneg _)
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_const.add (contDiff_norm_sq ℝ)
  have hLψ : ∀ y, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ ψ) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ ψ y (b y) ≤
      2 * |T| + 2 * β * ‖y‖ := fun y ↦ by
    have hψ_eq : ψ = (fun _ ↦ K) + (1 : ℝ) • fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 := by
      ext z; simp [ψ]
    rw [hψ_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul contDiffAt_const
      (contDiff_norm_sq ℝ).contDiffAt, sum_mul_fderiv_fderiv_add_fderiv_norm_sq]
    simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, _root_.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, one_mul]
    have htr : (a y).trace ≤ |T| := (ha_tr y).trans (le_abs_self T)
    have hin : ⟪y, b y⟫ ≤ β * ‖y‖ := by
      calc ⟪y, b y⟫ ≤ ‖y‖ * ‖b y‖ := real_inner_le_norm y (b y)
        _ ≤ ‖y‖ * β := mul_le_mul_of_nonneg_left (hb y) (norm_nonneg y)
        _ = β * ‖y‖ := mul_comm _ _
    linarith
  have hγψ : ∀ y, 2 * |T| + 2 * β * ‖y‖ + 1 ≤ γ₀ * ψ y := fun y ↦ by
    have hsq : 0 ≤ γ₀ * (‖y‖ - β / γ₀) ^ 2 := mul_nonneg hγ₀.le (sq_nonneg _)
    have hid : γ₀ * ψ y = 2 * |T| + 2 * β * ‖y‖ + 1 + γ₀ * (‖y‖ - β / γ₀) ^ 2 := by
      simp only [ψ, K]
      field_simp
      ring
    linarith
  suffices hε_all : ∀ ε : ℝ, 0 < ε → u x ≤ F / γ₀ + ε * ψ x by
    by_contra hlt
    rw [not_le] at hlt
    have hε : 0 < (u x - F / γ₀) / (2 * ψ x) :=
      div_pos (sub_pos.mpr hlt) (by positivity [hψ_pos x])
    have h1 := hε_all _ hε
    have h2 : (u x - F / γ₀) / (2 * ψ x) * ψ x = (u x - F / γ₀) / 2 := by
      have hne : ψ x ≠ 0 := (hψ_pos x).ne'
      field_simp
    linarith
  intro ε hε
  set u₀ : EuclideanSpace ℝ ι → ℝ := fun y ↦ u y - F / γ₀
  have hu₀_cd : ContDiff ℝ 2 u₀ := hu.sub contDiff_const
  set w : EuclideanSpace ℝ ι → ℝ := u₀ + (-ε) • ψ
  have hw_apply : ∀ y, w y = u y - F / γ₀ - ε * ψ y := fun y ↦ by
    simp only [w, u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  set R : ℝ := max 1 (|M - F / γ₀ - w 0| / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hw_cd : ContDiff ℝ 2 w := hu₀_cd.add (hψ_cd.const_smul (-ε))
  obtain ⟨xStar, hxStarB, hxStarMax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_isMaxOn
      ⟨0, mem_closedBall_self hR_pos.le⟩ hw_cd.continuous.continuousOn
  have hw0_le : w 0 ≤ w xStar := isMaxOn_iff.mp hxStarMax 0 (mem_closedBall_self hR_pos.le)
  have hglobal : ∀ y, w y ≤ w xStar := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ ι) R
    · exact isMaxOn_iff.mp hxStarMax y hy
    · rw [mem_closedBall, dist_zero_right, not_le] at hy
      have hy2 : R < ‖y‖ ^ 2 := by nlinarith
      have hR_gt : |M - F / γ₀ - w 0| / ε < R := by
        have := le_max_right 1 (|M - F / γ₀ - w 0| / ε + 1)
        linarith
      have hεR : M - F / γ₀ - w 0 < ε * R := by
        have h1 : |M - F / γ₀ - w 0| < ε * R := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hR_gt
        exact (le_abs_self _).trans_lt h1
      have hεψ : ε * R < ε * ψ y := by
        refine mul_lt_mul_of_pos_left ?_ hε
        simp only [ψ]
        linarith
      have hwy : w y < w 0 := by
        rw [hw_apply y]
        linarith [hMu y]
      exact hwy.le.trans hw0_le
  have hLocMax : IsLocalMax w xStar :=
    Filter.eventually_of_mem Filter.univ_mem fun y _ ↦ hglobal y
  have hw_nonpos : w xStar ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hFγ : 0 ≤ F / γ₀ := div_nonneg hF hγ₀.le
    have hu_gt : F / γ₀ + ε * ψ xStar < u xStar := by
      have := hw_apply xStar; linarith
    have hu_pos : 0 < u xStar := by linarith [mul_pos hε (hψ_pos xStar)]
    have hγu : F + ε * (2 * |T| + 2 * β * ‖xStar‖ + 1) ≤ γ xStar * u xStar := by
      have h1 : γ₀ * (F / γ₀ + ε * ψ xStar) ≤ γ₀ * u xStar :=
        mul_le_mul_of_nonneg_left hu_gt.le hγ₀.le
      have h2 : γ₀ * u xStar ≤ γ xStar * u xStar :=
        mul_le_mul_of_nonneg_right (hγ xStar) hu_pos.le
      have h3 : γ₀ * (F / γ₀) = F := mul_div_cancel₀ F hγ₀.ne'
      nlinarith [hγψ xStar]
    have hu₀_eq : u₀ = u + (-1 : ℝ) • fun _ ↦ F / γ₀ := by ext z; simp [u₀, sub_eq_add_neg]
    have hLu₀ : ∑ i, ∑ j, a xStar i j * fderiv ℝ (fderiv ℝ u₀) xStar
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u₀ xStar (b xStar) =
        ∑ i, ∑ j, a xStar i j * fderiv ℝ (fderiv ℝ u) xStar
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ u xStar (b xStar) := by
      rw [hu₀_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul hu.contDiffAt contDiffAt_const]
      simp
    refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (ha_nonneg xStar)
      hw_cd.contDiffAt (v := b xStar) ?_ hLocMax
    rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul hu₀_cd.contDiffAt hψ_cd.contDiffAt, hLu₀]
    nlinarith [hsub xStar, hLψ xStar]
  have hwx : w x ≤ 0 := (hglobal x).trans hw_nonpos
  rw [hw_apply x] at hwx
  linarith

/-- Two-sided whole-space coercive elliptic supremum bound. -/
theorem abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {γ u : EuclideanSpace ℝ ι → ℝ} {γ₀ β T F : ℝ}
    (hγ₀ : 0 < γ₀) (hF : 0 ≤ F)
    (ha_nonneg : ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x, (a x).trace ≤ T)
    (hb : ∀ x, ‖b x‖ ≤ β)
    (hγ : ∀ x, γ₀ ≤ γ x)
    (hu : ContDiff ℝ 2 u)
    (hbdd : Bornology.IsBounded (range u))
    (hL : ∀ x, |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ u x (b x) - γ x * u x| ≤ F)
    (x : EuclideanSpace ℝ ι) :
    |u x| ≤ F / γ₀ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hMu : ∀ y, |u y| ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM (u y) ⟨y, rfl⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg := le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul (u := -u)
      hγ₀ hF ha_nonneg ha_tr hb hγ hu.neg
      ⟨M, by rintro _ ⟨y, rfl⟩; simp only [Pi.neg_apply]; linarith [(abs_le.mp (hMu y)).1]⟩
      (fun y ↦ by
        rw [sum_mul_fderiv_fderiv_add_fderiv_neg, Pi.neg_apply, mul_neg]
        linarith [(abs_le.mp (hL y)).2]) x
    rw [Pi.neg_apply] at hneg
    linarith
  · exact le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul hγ₀ hF ha_nonneg ha_tr
      hb hγ hu ⟨M, by rintro _ ⟨y, rfl⟩; exact le_of_abs_le (hMu y)⟩
      (fun y ↦ (abs_le.mp (hL y)).1) x

/-- Global uniqueness for coercive non-divergence elliptic equations on `ℝⁿ`: two `C²` solutions
whose difference is bounded coincide everywhere. -/
theorem eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_bdd
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {γ u v : EuclideanSpace ℝ ι → ℝ} {γ₀ β T : ℝ}
    (hγ₀ : 0 < γ₀)
    (ha_nonneg : ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x, (a x).trace ≤ T)
    (hb : ∀ x, ‖b x‖ ≤ β)
    (hγ : ∀ x, γ₀ ≤ γ x)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hbdd : Bornology.IsBounded (range (u - v)))
    (hL : ∀ x,
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (b x) - γ x * u x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ v x (b x) - γ x * v x) :
    u = v := by
  funext x
  have hsub_eq : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
  have hzero := abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le (u := u - v) (F := 0)
    hγ₀ le_rfl ha_nonneg ha_tr hb hγ (hu.sub hv) hbdd
    (fun y ↦ by
      rw [hsub_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul hu.contDiffAt hv.contDiffAt,
        ← hsub_eq, Pi.sub_apply]
      have hy := hL y
      have hdiff : ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u y (b y) +
          -1 * (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ v y (b y)) -
          γ y * (u y - v y) = 0 := by linarith
      rw [hdiff, abs_zero]) x
  rw [zero_div, abs_nonpos_iff, Pi.sub_apply, sub_eq_zero] at hzero
  exact hzero

end WholeSpaceMaximumPrinciple

/-! ### 3. Global `C²` Regularity and Pointwise PDE for `yukawaConv 1` -/

/-- If `g : ℝ^N → ℝ` is bounded and `α`-Hölder continuous with `0 < α < 1`, then
`yukawaConv 1 g` is globally `C²` and satisfies `-Δ (yukawaConv 1 g) x + yukawaConv 1 g x = g x`
at every point `x`. -/
theorem contDiff_two_yukawaConv_of_holderWith {N : ℕ} {α : ℝ≥0}
    (hα₀ : 0 < α) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {H : ℝ≥0} (hH : HolderWith H α g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ContDiff ℝ 2 (yukawaConv 1 g) ∧
    ∀ x : EuclideanSpace ℝ (Fin N), -Δ (yukawaConv 1 g) x + yukawaConv 1 g x = g x := by
  let E := EuclideanSpace ℝ (Fin N)
  have hg_cont : Continuous g := hH.continuous hα₀
  have hg : AEStronglyMeasurable g volume := hg_cont.aestronglyMeasurable
  have hM' : ∀ᵐ y : E, ‖g y‖ ≤ M := ae_of_all _ fun y ↦ by
    simpa [Real.norm_eq_abs] using hM y
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα₀
  obtain ⟨_, _, hC₁⟩ := exists_hasFDerivAt_yukawaConv (E := E)
  obtain ⟨hf1, _, _⟩ := hC₁ one_pos hg hM'
  have hf1_eq : fderiv ℝ (yukawaConv 1 g) = fun u ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) • fderiv ℝ (heatKernel t ⋆ g) u := by
    funext u
    have hu := (hf1 u).fderiv
    simpa [one_pow, neg_mul, one_mul] using hu
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 2 α.coe_nonneg
  set K₂ : ℝ := max C₂ 1
  set a : ℝ := ((α : ℝ) - 2) / 2
  have ha : -1 < a := by dsimp [a]; linarith
  have hD2_le : ∀ {t : ℝ}, 0 < t → ∀ u : E,
      ‖fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u‖ ≤ K₂ * t ^ a * H := fun {t} ht u ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have h1 := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith ht hM' hH two_ne_zero u
    have h2 := hC₂ t ht
    rw [show ((α : ℝ) - (2 : ℕ)) / 2 = a by simp [a]] at h2
    calc _ ≤ (H : ℝ) * (C₂ * t ^ a) := h1.trans (mul_le_mul_of_nonneg_left h2 hH0)
      _ ≤ (H : ℝ) * (K₂ * t ^ a) := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hD2_meas : ∀ u : E, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u)
      (volume.restrict (Ioi 0)) := fun u ↦ by
    have heq : ∀ t : ℝ, fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u =
        continuousMultilinearCurryFin2 ℝ E ℝ (iteratedFDeriv ℝ 2 (heatKernel t ⋆ g) u) :=
      fun t ↦ (continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) _ u).symm
    simp_rw [heq]
    exact (continuous_exp.comp continuous_neg).aestronglyMeasurable.smul
      ((continuousMultilinearCurryFin2 ℝ E ℝ).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hg M hM' 2 u))
  have hbound_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * (K₂ * t ^ a * H)) (Ioi 0) volume :=
    ((integrableOn_rpow_mul_exp_Ioi (a := a) (c := 1) ha one_pos).const_mul (K₂ * H)).congr
      (ae_of_all _ fun t ↦ by simp only [neg_mul, one_mul]; ring)
  have hD2_int : ∀ u : E, Integrable
      (fun t : ℝ ↦ Real.exp (-t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u)
      (volume.restrict (Ioi 0)) := fun u ↦
    hbound_int.mono' (hD2_meas u) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hD2_le ht u) (exp_pos _).le)
  have hf2 : ∀ x : E, HasFDerivAt (fderiv ℝ (yukawaConv 1 g))
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) •
        fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x) x := fun x ↦ by
    rw [hf1_eq]
    have hF_meas : ∀ u : E, AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t) • fderiv ℝ (heatKernel t ⋆ g) u)
        (volume.restrict (Ioi 0)) := fun u ↦
      (continuous_exp.comp continuous_neg).aestronglyMeasurable.smul
        (aestronglyMeasurable_fderiv_heatKernel_convolution hg M hM' u)
    have hF_int : Integrable
        (fun t : ℝ ↦ Real.exp (-t) • fderiv ℝ (heatKernel t ⋆ g) x)
        (volume.restrict (Ioi 0)) := by
      obtain ⟨C1', hC1'⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
      refine ((integrableOn_rpow_mul_exp_Ioi (a := -1 / 2) (c := 1) (by norm_num)
        one_pos).const_mul (max C1' 1 * M)).mono' (hF_meas x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, ← norm_iteratedFDeriv_one]
      have h1 := hC1' t ht; rw [Nat.cast_one] at h1
      have h2 : ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x‖ ≤ max C1' 1 * t ^ (-1 / 2 : ℝ) * M :=
        (norm_iteratedFDeriv_heatKernel_convolution_le ht hM' 1 x).trans
          (mul_le_mul_of_nonneg_right
            (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.le _))) hM0)
      calc Real.exp (-t) * ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x‖
          ≤ Real.exp (-t) * (max C1' 1 * t ^ (-1 / 2 : ℝ) * M) :=
            mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ = max C1' 1 * M * (t ^ (-1 / 2 : ℝ) * Real.exp (-1 * t)) := by
            simp only [neg_mul, one_mul]; ring
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      (F' := fun u t ↦ Real.exp (-t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u)
      (Eventually.of_forall hF_meas) hF_int (hD2_meas x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hD2_le ht u) (exp_pos _).le)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        exact (((contDiff_heatKernel_convolution ht hM').fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) u).hasFDerivAt.const_smul (Real.exp (-t)))
  have hf2_eq : fderiv ℝ (fderiv ℝ (yukawaConv 1 g)) = fun u ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u :=
    funext fun u ↦ (hf2 u).fderiv
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ (yukawaConv 1 g))) := by
    rw [continuous_iff_continuousAt, hf2_eq]
    intro x
    refine continuousAt_of_dominated
      (F := fun u t ↦ Real.exp (-t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u)
      (bound := fun t ↦ Real.exp (-t) * (K₂ * t ^ a * H))
      (Eventually.of_forall hD2_meas) ?_ hbound_int ?_
    · refine Eventually.of_forall fun u ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hD2_le ht u) (exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ((((contDiff_heatKernel_convolution ht hM').fderiv_right (m := ∞)
        (by simp)).fderiv_right (m := ∞) (by simp)).continuous.continuousAt).const_smul
        (Real.exp (-t))
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ (yukawaConv 1 g)) :=
    contDiff_succ_iff_fderiv.mpr ⟨fun x ↦ (hf2 x).differentiableAt, by simp,
      contDiff_zero.mpr hcont2⟩
  have hcd2 : ContDiff ℝ 2 (yukawaConv 1 g) :=
    contDiff_succ_iff_fderiv.mpr ⟨fun x ↦ (hf1 x).differentiableAt, by simp, hcd1⟩
  refine ⟨hcd2, fun x ↦ ?_⟩
  let e : Fin N → E := fun i ↦ EuclideanSpace.single i 1
  have hcomp_int : ∀ i : Fin N, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x (e i) (e i))
      (Ioi 0) volume := fun i ↦ by
    let Li : (E →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e i))
    exact (Li.integrable_comp (hD2_int x)).congr (ae_of_all _ fun t ↦ by
      simp [Li, smul_eq_mul])
  have hΔ_eq : Δ (yukawaConv 1 g) x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Δ (heatKernel t ⋆ g) x := by
    rw [laplacian_eq_sum_single, (hf2 x).fderiv]
    have heval : ∀ i : Fin N,
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x)
          (e i) (e i) =
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-t) * fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x (e i) (e i) := fun i ↦ by
      let Li : (E →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e i))
      have hcomm := (Li.integral_comp_comm (hD2_int x)).symm
      simpa [Li, smul_eq_mul] using hcomm
    simp_rw [show ∀ i : Fin N, EuclideanSpace.single i (1 : ℝ) = e i from fun _ ↦ rfl, heval]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hcomp_int i]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [laplacian_eq_sum_single, Finset.mul_sum]
  have hΔ_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * Δ (heatKernel t ⋆ g) x)
      (Ioi 0) volume := by
    have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ i : Fin N,
        Real.exp (-t) * fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x (e i) (e i)) (Ioi 0) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ hcomp_int i
    exact hsum_int.congr (ae_of_all _ fun t ↦ by
      dsimp only; rw [laplacian_eq_sum_single, Finset.mul_sum])
  have hK_eq : yukawaConv 1 g x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (heatKernel t ⋆ g) x := by
    simpa [one_pow, neg_mul, one_mul, smul_eq_mul] using
      yukawaConv_eq_integral_heatKernel_convolution one_pos hg hM' x
  have hK_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (heatKernel t ⋆ g) x)
      (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const M).mono' ?_ ?_
    · have hsm : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) * (heatKernel t ⋆ g) x) (Ioi 0) :=
        fun t ht ↦ ((continuous_exp.comp continuous_neg).continuousAt.mul
          (hasDerivAt_heatKernel_convolution ht hM' x).continuousAt).continuousWithinAt
      exact hsm.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le, neg_mul, one_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_heatKernel_convolution_le ht hM' x)
        (exp_pos _).le
  have hΔ_neg_int :
      IntegrableOn (fun t : ℝ ↦ -(Real.exp (-t) * Δ (heatKernel t ⋆ g) x)) (Ioi 0) volume :=
    hΔ_int.neg
  rw [hΔ_eq, hK_eq, ← integral_neg, ← integral_add hΔ_neg_int hK_int]
  set h₀ : ℝ → ℝ := fun t ↦ -(Real.exp (-t) * (heatKernel t ⋆ g) x)
  set h : ℝ → ℝ := fun t ↦ if t = 0 then -g x else h₀ t
  have hzero : Tendsto h₀ (𝓝[>] 0) (𝓝 (-g x)) := by
    have ht1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using ((continuous_exp.comp continuous_neg).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ (heatKernel t ⋆ g) x) (𝓝[>] 0) (𝓝 (g x)) :=
      (tendsto_heatKernel_convolution hg hM' hg_cont.continuousAt).comp
        (tendsto_id.prodMk tendsto_const_nhds)
    simpa [h₀] using (ht1.mul ht2).neg
  have hcont : ContinuousWithinAt h (Ici 0) 0 := by
    have hIci : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by ext s; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, show h 0 = -g x by simp [h], hIci, nhdsWithin_union,
      nhdsWithin_singleton]
    refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa [h] using mem_of_mem_nhds hs)
    exact hzero.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by simp [h, ht.ne'])
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt h (-(Real.exp (-t) * Δ (heatKernel t ⋆ g) x) +
        Real.exp (-t) * (heatKernel t ⋆ g) x) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ (heatKernel s ⋆ g) x) (Δ (heatKernel t ⋆ g) x) t :=
      hasDerivAt_heatKernel_convolution ht hM' x
    have heq_ev : h =ᶠ[𝓝 t] h₀ :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [h, hs.ne']
    refine ((h1.mul h2).neg.congr_of_eventuallyEq heq_ev).congr_deriv ?_
    ring
  have hinf : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp (-t) * M) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [h, ht.ne', ↓reduceIte, h₀, norm_neg, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_heatKernel_convolution_le ht hM' x)
        (exp_pos _).le
    · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hexp0.mul_const M
  simpa [h] using integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hΔ_neg_int.add hK_int) hinf

end Papers.arxiv_1610_09062
