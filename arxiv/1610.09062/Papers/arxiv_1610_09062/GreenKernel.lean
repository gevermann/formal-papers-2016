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

public import Papers.arxiv_1610_09062.Defs
public import Papers.arxiv_1610_09062.YukawaKernelHelpers
import Papers.arxiv_1610_09062.FarYukawaKernelHelpers
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Yukawa Fundamental Solution `greenKernel` (`Γ₀`) on `ℝ^N`

Fundamental solution `greenKernel` (`Γ₀`) for `-Δ + 1` on `ℝ^N` (`N ≥ 3`), including heat-kernel
and Newtonian integral representations, exponential and Newtonian upper bounds, sharp pole and
infinity asymptotics, `C^∞` smoothness away from `0`, and `-Δ Γ₀ + Γ₀ = 0` on `ℝ^N \ {0}`,
supporting Huyuan Chen and Feng Zhou, *"Isolated singularities of positive solutions for Choquard
equations in sublinear case"*, `arXiv:1610.09062`, in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `greenKernel`, `greenKernel_def`, `greenKernel_eq_integral_heatKernel`, `greenKernel_nonneg`,
  `greenKernel_neg`, `greenKernel_sub_comm`, `greenKernel_map_linearIsometryEquiv`,
  `integrable_greenKernel`, `integral_greenKernel`, `integrable_exp_mul_greenKernel`.
* `newtonianConst_eq_gamma_mul_pi`, `greenKernel_eq_newtonian_integral`,
  `greenKernel_pos_of_ne_zero`.
* `greenKernel_le_exp_mul_newtonianKernel`, `greenKernel_le_newtonianKernel`,
  `yukawaKernel_eq_greenKernel_smul`, `yukawaKernel_le_newtonianKernel`.
* `tendsto_greenKernel_div_newtonianKernel_zero`, `tendsto_greenKernel_mul_norm_rpow_zero`,
  `tendsto_exp_mul_greenKernel_cocompact`, `tendsto_greenKernel_atTop`.
* `contDiffAt_greenKernel`, `contDiffOn_greenKernel`, `laplacian_greenKernel`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eq. (1.5), Proof of Theorem 1.2): `greenKernel`,
  `tendsto_greenKernel_mul_norm_rpow_zero`, `tendsto_greenKernel_atTop`.
* Section 3.2 (Eq. (3.10), Proof of Theorem 1.3): `greenKernel_pos_of_ne_zero`,
  `contDiffAt_greenKernel`, `laplacian_greenKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal

section GreenKernel

/-! ### 1. Yukawa Fundamental Solution `greenKernel` (`Γ₀`) -/

/-- The Yukawa fundamental solution `Γ₀(x) = ∫₀^∞ e^{-t} K_t(x) dt` of `-Δ + 1` on `ℝ^N`. -/
def greenKernel {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  yukawaKernel 1 x

theorem greenKernel_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    greenKernel x = yukawaKernel 1 x := by unfold greenKernel; rfl

theorem greenKernel_eq_integral_heatKernel {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    greenKernel x = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * TauCeti.heatKernel t x := by
  rw [greenKernel_def, yukawaKernel_def]; simp only [one_pow, neg_mul, one_mul]

theorem greenKernel_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ greenKernel x :=
  yukawaKernel_nonneg 1 x

@[simp, grind =] theorem greenKernel_neg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    greenKernel (-x) = greenKernel x := yukawaKernel_neg 1 x

theorem greenKernel_sub_comm {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    greenKernel (x - y) = greenKernel (y - x) := by rw [← neg_sub y x, greenKernel_neg]

theorem greenKernel_map_linearIsometryEquiv {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : greenKernel (e x) = greenKernel x := by
  simp only [greenKernel_eq_integral_heatKernel, heatKernel_apply, e.norm_map]

theorem integrable_greenKernel {N : ℕ} : Integrable (greenKernel (N := N)) volume :=
  integrable_yukawaKernel one_pos

@[simp] theorem integral_greenKernel {N : ℕ} :
    ∫ x : EuclideanSpace ℝ (Fin N), greenKernel x = 1 := by
  rw [show (greenKernel (N := N)) = yukawaKernel 1 from funext greenKernel_def,
    integral_yukawaKernel one_pos]; norm_num

theorem integrable_exp_mul_greenKernel {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (h2κ : 2 * κ ≤ 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (κ * ‖x‖) * greenKernel x) volume :=
  integrable_exp_mul_yukawaKernel hκ one_pos h2κ

theorem newtonianConst_eq_gamma_mul_pi {N : ℕ} (hN : 3 ≤ N) :
    newtonianConst N = (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * Real.Gamma ((N : ℝ) / 2 - 1) := by
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hsub_pos : (0 : ℝ) < (N : ℝ) / 2 - 1 := by linarith
  have hvol_eq : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) =
      Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) := by
    rw [Measure.real_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, one_pow, ENNReal.ofReal_one, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le]; congr 2; ring
  have hgamma_rec : Real.Gamma ((N : ℝ) / 2 + 1) =
      ((N : ℝ) * ((N : ℝ) - 2) / 4) * Real.Gamma ((N : ℝ) / 2 - 1) := by
    have h1 := Real.Gamma_add_one hsub_pos.ne'
    have h2 := Real.Gamma_add_one (by linarith : (N : ℝ) / 2 ≠ 0)
    rw [show ((N : ℝ) / 2 - 1) + 1 = (N : ℝ) / 2 by ring] at h1; rw [h2, h1]; ring
  have hpi_neg : Real.pi ^ (-(N : ℝ) / 2) = (Real.pi ^ ((N : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg Real.pi_pos.le]; congr 1; ring
  rw [newtonianConst_def, hvol_eq, hgamma_rec, hpi_neg]
  field_simp [(by linarith : (0 : ℝ) < N).ne', (by linarith : (0 : ℝ) < N - 2).ne',
    (Real.Gamma_pos_of_pos hsub_pos).ne', (Real.rpow_pos_of_pos Real.pi_pos ((N : ℝ) / 2)).ne']

theorem greenKernel_eq_newtonian_integral {N : ℕ} (hN : 3 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    IntegrableOn (fun u : ℝ ↦
      Real.exp (-‖x‖ ^ 2 / (4 * u)) * (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))) (Ioi 0) volume ∧
    greenKernel x = (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * ‖x‖ ^ (2 - (N : ℝ)) *
      ∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) *
        (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u)) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set a : ℝ := ‖x‖ ^ 2 / 4; have ha : 0 < a := by positivity
  have hint_gamma : IntegrableOn (fun u : ℝ ↦ u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))
      (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_Ioi (a := (N : ℝ) / 2 - 2) (c := 1) (by linarith)
      one_pos).congr_fun (fun u _ ↦ by dsimp; rw [neg_mul, one_mul]) measurableSet_Ioi
  have hint_u : IntegrableOn (fun u : ℝ ↦
      Real.exp (-‖x‖ ^ 2 / (4 * u)) * (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))) (Ioi 0) volume := by
    refine hint_gamma.mono' (((Real.continuous_exp.comp_continuousOn (continuousOn_const.div
      (continuousOn_const.mul continuousOn_id) (fun u (hu : u ∈ Ioi (0 : ℝ)) ↦
        (mul_pos (by norm_num) hu).ne'))).mul
      ((continuousOn_id.rpow_const fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ Or.inl hu.ne').mul
        continuousOn_id.neg.rexp)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu; have hnn : 0 ≤ u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    exact mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have himg : (fun u : ℝ ↦ a / u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ div_pos ha hu,
      fun ht ↦ ⟨a / t, div_pos ha ht, div_div_cancel₀ ha.ne'⟩⟩
  have hinj : InjOn (fun u : ℝ ↦ a / u) (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦
    (mul_left_cancel₀ ha.ne' ((div_eq_div_iff (mem_Ioi.mp hu₁).ne' (mem_Ioi.mp hu₂).ne').mp h)).symm
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ ↦ a / y) (-a / u ^ 2) (Ioi 0) u :=
    fun u hu ↦ by simpa [div_eq_mul_inv] using
      ((hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul a).hasDerivWithinAt (s := Ioi 0)
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun t : ℝ ↦ Real.exp (-t) * TauCeti.heatKernel t x)
  rw [himg] at hchg; rw [greenKernel_eq_integral_heatKernel, hchg]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  refine ⟨hint_u, ?_⟩; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := hu
  have h4pi : 4 * Real.pi * (a / u) = Real.pi * ‖x‖ ^ 2 * u⁻¹ := by dsimp [a]; field_simp [hu0.ne']
  have hexp_t : -‖x‖ ^ 2 / (4 * (a / u)) = -u := by dsimp [a]; field_simp [hr.ne', hu0.ne']
  have hpow_pi : (Real.pi * ‖x‖ ^ 2 * u⁻¹) ^ (-(N : ℝ) / 2) =
      Real.pi ^ (-(N : ℝ) / 2) * ‖x‖ ^ (-(N : ℝ)) * u ^ ((N : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hu0.le),
      Real.mul_rpow Real.pi_pos.le (sq_nonneg _), Real.inv_rpow hu0.le,
      ← Real.rpow_neg hu0.le, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hr.le]
    congr 2 <;> [congr 1; skip] <;> ring
  have habs : |-a / u ^ 2| = ‖x‖ ^ 2 / 4 * u ^ (-(2 : ℝ)) := by
    rw [abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (sq_pos_of_pos hu0)),
      neg_div, neg_neg, show a / u ^ 2 = a * (u ^ (2 : ℕ))⁻¹ by ring,
      ← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le]
    simp only [Nat.cast_ofNat, a]
  have hrpow_x : ‖x‖ ^ 2 * ‖x‖ ^ (-(N : ℝ)) = ‖x‖ ^ (2 - (N : ℝ)) := by
    rw [show (2 : ℝ) - N = (2 : ℕ) + -(N : ℝ) by ring, Real.rpow_add hr, Real.rpow_natCast]
  have hrpow_u : u ^ (-(2 : ℝ)) * u ^ ((N : ℝ) / 2) = u ^ ((N : ℝ) / 2 - 2) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  have hexp_arg : -(a / u) = -‖x‖ ^ 2 / (4 * u) := by dsimp [a]; ring
  rw [smul_eq_mul, heatKernel_apply, hfin, h4pi, hexp_t, hexp_arg, hpow_pi, habs]
  calc (‖x‖ ^ 2 / 4 * u ^ (-(2 : ℝ))) * (Real.exp (-‖x‖ ^ 2 / (4 * u)) *
        (Real.pi ^ (-(N : ℝ) / 2) * ‖x‖ ^ (-(N : ℝ)) * u ^ ((N : ℝ) / 2) * Real.exp (-u)))
      = (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * (‖x‖ ^ 2 * ‖x‖ ^ (-(N : ℝ))) *
          (Real.exp (-‖x‖ ^ 2 / (4 * u)) *
            ((u ^ (-(2 : ℝ)) * u ^ ((N : ℝ) / 2)) * Real.exp (-u))) := by
        ring
    _ = _ := by rw [hrpow_x, hrpow_u]

theorem greenKernel_pos_of_ne_zero {N : ℕ} (hN : 3 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) : 0 < greenKernel x := by
  obtain ⟨hint_u, heq⟩ := greenKernel_eq_newtonian_integral hN hx; rw [heq]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let g : ℝ → ℝ := fun u ↦ Real.exp (-‖x‖ ^ 2 / (4 * u)) * (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))
  have hg_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < g u := fun u (hu : 0 < u) ↦ by dsimp [g]; positivity
  have hI_pos : 0 < ∫ u in Ioi (0 : ℝ), g u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ (hg_pos u hu).le) hint_u]
    exact lt_of_lt_of_le (by simp [Real.volume_Icc]) (measure_mono fun u (hu : u ∈ Icc 1 2) ↦
      ⟨Function.mem_support.mpr (hg_pos u (zero_lt_one.trans_le hu.1)).ne',
        zero_lt_one.trans_le hu.1⟩)
  positivity

private theorem greenKernel_zero {N : ℕ} (hN : 3 ≤ N) :
    greenKernel (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  rw [greenKernel_eq_integral_heatKernel]
  refine integral_undef fun (hint : IntegrableOn _ (Ioi 0) volume) ↦ ?_
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hbad : ¬IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, intervalIntegrable_inv_iff]
    norm_num [Set.mem_Icc]
  apply hbad
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  refine ((hint.mono_set Ioc_subset_Ioi_self).const_mul
    (Real.exp 1 * (4 * Real.pi) ^ ((N : ℝ) / 2))).mono'
    ((continuousOn_id.inv₀ fun _ (h : _ ∈ Ioc (0 : ℝ) 1) ↦ h.1.ne').aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), heatKernel_apply, hfin, norm_zero,
    zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    Real.mul_rpow (by positivity) ht0.le]
  have hinv_le : t⁻¹ ≤ t ^ (-(N : ℝ) / 2) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
  have hpi : (4 * Real.pi) ^ ((N : ℝ) / 2) * (4 * Real.pi) ^ (-(N : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi),
      show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hexp : 1 ≤ Real.exp 1 * Real.exp (-t) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [ht.2])
  calc t⁻¹ ≤ 1 * 1 * t ^ (-(N : ℝ) / 2) := by linarith
    _ ≤ (Real.exp 1 * Real.exp (-t)) *
          ((4 * Real.pi) ^ ((N : ℝ) / 2) * (4 * Real.pi) ^ (-(N : ℝ) / 2)) *
          t ^ (-(N : ℝ) / 2) := by rw [hpi]; gcongr
    _ = _ := by ring

theorem greenKernel_le_exp_mul_newtonianKernel {N : ℕ} (hN : 3 ≤ N) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (x : EuclideanSpace ℝ (Fin N)) :
    greenKernel x ≤ (1 - κ ^ 2) ^ (1 - (N : ℝ) / 2) *
      TauCeti.newtonianKernel N x * Real.exp (-κ * ‖x‖) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hsub_pos : (0 : ℝ) < (N : ℝ) / 2 - 1 := by linarith
  have h1κ : 0 < 1 - κ ^ 2 := by nlinarith
  rcases eq_or_ne x 0 with rfl | hx
  · simp [greenKernel_zero hN]
  · obtain ⟨_, heq⟩ := greenKernel_eq_newtonian_integral hN hx
    have hint_sc : IntegrableOn (fun u : ℝ ↦
        u ^ ((N : ℝ) / 2 - 2) * Real.exp (-(1 - κ ^ 2) * u)) (Ioi 0) volume :=
      integrableOn_rpow_mul_exp_Ioi (a := (N : ℝ) / 2 - 2) (c := 1 - κ ^ 2) (by linarith) h1κ
    have hval_sc : (∫ u in Ioi (0 : ℝ), u ^ ((N : ℝ) / 2 - 2) * Real.exp (-(1 - κ ^ 2) * u)) =
        (1 - κ ^ 2) ^ (1 - (N : ℝ) / 2) * Real.Gamma ((N : ℝ) / 2 - 1) := by
      rw [integral_rpow_mul_exp_Ioi_eq h1κ, Real.Gamma_eq_integral hsub_pos]
      have heq_γ : (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) / 2 - 2) * Real.exp (-s)) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ ((N : ℝ) / 2 - 1 - 1) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          rw [show (N : ℝ) / 2 - 1 - 1 = (N : ℝ) / 2 - 2 by ring, mul_comm]
      rw [heq_γ]; congr 2; ring
    have hmono : (∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) *
          (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))) ≤
        Real.exp (-κ * ‖x‖) *
          ∫ u in Ioi (0 : ℝ), u ^ ((N : ℝ) / 2 - 2) * Real.exp (-(1 - κ ^ 2) * u) := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity)
        (hint_sc.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hsq : 0 ≤ (‖x‖ / 2 - κ * u) ^ 2 / u := div_nonneg (sq_nonneg _) hu0.le
      have hexp_eq : -‖x‖ ^ 2 / (4 * u) + -u =
          (-κ * ‖x‖ + -(1 - κ ^ 2) * u) - (‖x‖ / 2 - κ * u) ^ 2 / u := by
        field_simp [hu0.ne']; ring
      have hexp_arg : -‖x‖ ^ 2 / (4 * u) + -u ≤ -κ * ‖x‖ + -(1 - κ ^ 2) * u := by linarith
      calc Real.exp (-‖x‖ ^ 2 / (4 * u)) * (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))
          = Real.exp (-‖x‖ ^ 2 / (4 * u) + (-u)) * u ^ ((N : ℝ) / 2 - 2) := by
            rw [Real.exp_add]; ring
        _ ≤ Real.exp (-κ * ‖x‖ + -(1 - κ ^ 2) * u) * u ^ ((N : ℝ) / 2 - 2) := by gcongr
        _ = Real.exp (-κ * ‖x‖) * (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-(1 - κ ^ 2) * u)) := by
            rw [Real.exp_add]; ring
    rw [heq, newtonianKernel_eq_newtonianConst_mul, newtonianConst_eq_gamma_mul_pi hN]
    calc (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * ‖x‖ ^ (2 - (N : ℝ)) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) *
            (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))
        ≤ (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * ‖x‖ ^ (2 - (N : ℝ)) *
            (Real.exp (-κ * ‖x‖) *
              ∫ u in Ioi (0 : ℝ), u ^ ((N : ℝ) / 2 - 2) * Real.exp (-(1 - κ ^ 2) * u)) := by gcongr
      _ = _ := by rw [hval_sc]; ring

theorem greenKernel_le_newtonianKernel {N : ℕ} (hN : 3 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) : greenKernel x ≤ TauCeti.newtonianKernel N x := by
  simpa using greenKernel_le_exp_mul_newtonianKernel hN le_rfl zero_lt_one x

theorem yukawaKernel_eq_greenKernel_smul {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) :
    yukawaKernel lam x = lam ^ ((N : ℝ) - 2) * greenKernel (lam • x) := by
  rw [yukawaKernel_def, greenKernel_eq_integral_heatKernel]
  have hsub := integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ Real.exp (-s) * TauCeti.heatKernel s (lam • x)) (0 : ℝ) (pow_pos hlam 2)
  rw [mul_zero, smul_eq_mul] at hsub
  have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * TauCeti.heatKernel t x) =
      lam ^ (N : ℝ) * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam ^ 2 * t)) *
        TauCeti.heatKernel (lam ^ 2 * t) (lam • x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
    simp only [heatKernel_apply, hfin, norm_smul, Real.norm_of_nonneg hlam.le]
    have hpi : (4 * Real.pi * (lam ^ 2 * t)) ^ (-(N : ℝ) / 2) =
        lam ^ (-(N : ℝ)) * (4 * Real.pi * t) ^ (-(N : ℝ) / 2) := by
      rw [show 4 * Real.pi * (lam ^ 2 * t) = lam ^ 2 * (4 * Real.pi * t) by ring,
        Real.mul_rpow (sq_nonneg lam) (by positivity), ← Real.rpow_natCast lam 2,
        ← Real.rpow_mul hlam.le]
      congr 2; ring
    have hexp : -(lam * ‖x‖) ^ 2 / (4 * (lam ^ 2 * t)) = -‖x‖ ^ 2 / (4 * t) := by
      field_simp [hlam.ne', ht0.ne']
    rw [hpi, hexp]
    have hl : lam ^ (N : ℝ) * lam ^ (-(N : ℝ)) = 1 := by
      rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
    calc Real.exp (-lam ^ 2 * t) *
          ((4 * Real.pi * t) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)))
        = (lam ^ (N : ℝ) * lam ^ (-(N : ℝ))) * Real.exp (-lam ^ 2 * t) *
            ((4 * Real.pi * t) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))) := by
          rw [hl, one_mul]
      _ = lam ^ (N : ℝ) * (Real.exp (-(lam ^ 2 * t)) * (lam ^ (-(N : ℝ)) *
            (4 * Real.pi * t) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)))) := by
          rw [neg_mul]; ring
  rw [heq, hsub]
  have hpow : lam ^ (N : ℝ) * (lam ^ 2)⁻¹ = lam ^ ((N : ℝ) - 2) := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam, sub_eq_add_neg]
    norm_num
  rw [← mul_assoc, hpow]

theorem yukawaKernel_le_newtonianKernel {N : ℕ} (hN : 3 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin N)} (_hx : x ≠ 0) :
    yukawaKernel lam x ≤ TauCeti.newtonianKernel N x := by
  rw [yukawaKernel_eq_greenKernel_smul hlam x]
  refine (mul_le_mul_of_nonneg_left (greenKernel_le_newtonianKernel hN (lam • x))
    (Real.rpow_nonneg hlam.le _)).trans_eq ?_
  rw [newtonianKernel_eq_newtonianConst_mul, newtonianKernel_eq_newtonianConst_mul,
    norm_smul, Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le (norm_nonneg x)]
  have h1 : lam ^ ((N : ℝ) - 2) * lam ^ (2 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hlam, show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring, Real.rpow_zero]
  calc lam ^ ((N : ℝ) - 2) * (newtonianConst N * (lam ^ (2 - (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ))))
      = (lam ^ ((N : ℝ) - 2) * lam ^ (2 - (N : ℝ))) *
          (newtonianConst N * ‖x‖ ^ (2 - (N : ℝ))) := by ring
    _ = newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) := by rw [h1, one_mul]

theorem tendsto_greenKernel_div_newtonianKernel_zero {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
        greenKernel x / TauCeti.newtonianKernel N x) (𝓝[≠] 0) (𝓝 1) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hsub_pos : (0 : ℝ) < (N : ℝ) / 2 - 1 := by linarith
  have hG_pos : 0 < Real.Gamma ((N : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos hsub_pos
  let g : ℝ → ℝ := fun u ↦ u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u)
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_Ioi (a := (N : ℝ) / 2 - 2) (c := 1) (by linarith)
      one_pos).congr_fun (fun u _ ↦ by dsimp [g]; rw [neg_mul, one_mul]) measurableSet_Ioi
  have hG_eq : ∫ u in Ioi (0 : ℝ), g u = Real.Gamma ((N : ℝ) / 2 - 1) := by
    rw [Real.Gamma_eq_integral hsub_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp [g, show (N : ℝ) / 2 - 1 - 1 = (N : ℝ) / 2 - 2 by ring, mul_comm]
  have hdom : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
        ∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) * g u)
      (𝓝[≠] 0) (𝓝 (∫ u in Ioi (0 : ℝ), g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := g)
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_) hg_int ?_
    · exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id) (fun u (hu : u ∈ Ioi (0 : ℝ)) ↦
          (mul_pos (by norm_num) hu).ne'))).mul ((continuousOn_id.rpow_const fun u
            (hu : u ∈ Ioi (0 : ℝ)) ↦ Or.inl hu.ne').mul
              continuousOn_id.neg.rexp)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu; have hgnn : 0 ≤ g u := by dsimp [g]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hgnn)]
      exact mul_le_of_le_one_left hgnn (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hx0 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) (𝓝[≠] 0) (𝓝 0) :=
        ((continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin N)))).tendsto.mono_left
          nhdsWithin_le_nhds).trans (by simp)
      have harg : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ -‖x‖ ^ 2 / (4 * u))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((hx0.pow 2).neg).div_const (4 * u)
      have hexp : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖x‖ ^ 2 / (4 * u)))
          (𝓝[≠] 0) (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp harg
      simpa using hexp.mul_const (g u)
  have hres : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
      (Real.Gamma ((N : ℝ) / 2 - 1))⁻¹ *
        ∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) * g u) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [hG_eq, inv_mul_cancel₀ hG_pos.ne'] using
      hdom.const_mul (Real.Gamma ((N : ℝ) / 2 - 1))⁻¹
  refine hres.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  obtain ⟨_, heq⟩ := greenKernel_eq_newtonian_integral hN hx
  rw [heq, newtonianKernel_eq_newtonianConst_mul, newtonianConst_eq_gamma_mul_pi hN]
  dsimp only [g]
  field_simp [hG_pos.ne', (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne',
    (Real.rpow_pos_of_pos Real.pi_pos _).ne']

theorem tendsto_greenKernel_mul_norm_rpow_zero {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ greenKernel x * ‖x‖ ^ ((N : ℝ) - 2))
      (𝓝[≠] 0) (𝓝 (newtonianConst N)) := by
  have h1 := (tendsto_greenKernel_div_newtonianKernel_zero hN).mul_const (newtonianConst N)
  rw [one_mul] at h1; refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [newtonianKernel_eq_newtonianConst_mul]; field_simp [(newtonianConst_pos hN).ne']
  rw [mul_assoc, ← Real.rpow_add hr, show (2 : ℝ) - N + ((N : ℝ) - 2) = 0 by ring,
    Real.rpow_zero, mul_one]

theorem tendsto_exp_mul_greenKernel_cocompact {N : ℕ} (hN : 3 ≤ N) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (κ * ‖x‖) * greenKernel x)
      (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp_bound : ∀ x : EuclideanSpace ℝ (Fin N),
      0 ≤ Real.exp (κ * ‖x‖) * greenKernel x ∧
      Real.exp (κ * ‖x‖) * greenKernel x ≤
        (1 - κ ^ 2) ^ (1 - (N : ℝ) / 2) * newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) := fun x ↦ by
    refine ⟨mul_nonneg (Real.exp_pos _).le (greenKernel_nonneg x), ?_⟩
    calc Real.exp (κ * ‖x‖) * greenKernel x
        ≤ Real.exp (κ * ‖x‖) * ((1 - κ ^ 2) ^ (1 - (N : ℝ) / 2) *
            TauCeti.newtonianKernel N x * Real.exp (-κ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (greenKernel_le_exp_mul_newtonianKernel hN hκ0.le hκ1 x)
            (Real.exp_pos _).le
      _ = (1 - κ ^ 2) ^ (1 - (N : ℝ) / 2) * newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) *
            (Real.exp (κ * ‖x‖) * Real.exp (-κ * ‖x‖)) := by
          rw [newtonianKernel_eq_newtonianConst_mul]; ring
      _ = _ := by rw [← Real.exp_add, show κ * ‖x‖ + -κ * ‖x‖ = 0 by ring, Real.exp_zero, mul_one]
  have hnorm_atTop : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖)
      (cocompact (EuclideanSpace ℝ (Fin N))) atTop := by
    rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) = dist 0 from
      funext fun x ↦ (dist_zero_left x).symm,
      ← comap_dist_left_atTop_eq_cocompact (0 : EuclideanSpace ℝ (Fin N))]
    exact tendsto_comap
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ (2 - (N : ℝ))) atTop (𝓝 0) := by
    simpa only [show ∀ r : ℝ, r ^ (-((N : ℝ) - 2)) = r ^ (2 - (N : ℝ)) from
      fun r ↦ by congr 1; ring] using
      tendsto_rpow_neg_atTop (by linarith : 0 < (N : ℝ) - 2)
  exact squeeze_zero (fun x ↦ (hexp_bound x).1) (fun x ↦ (hexp_bound x).2) (by
    simpa using (hrpow.comp hnorm_atTop).const_mul
      ((1 - κ ^ 2) ^ (1 - (N : ℝ) / 2) * newtonianConst N))

theorem tendsto_greenKernel_atTop {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (greenKernel (N := N)) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
  refine squeeze_zero greenKernel_nonneg (fun x ↦ ?_)
    (tendsto_exp_mul_greenKernel_cocompact hN (κ := 1 / 2) (by norm_num) (by norm_num))
  simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖x‖))
    (greenKernel_nonneg x)

private lemma farYukawaKernel_eq_yukawaKernel_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {lam δ : ℝ} (hδ : 0 < δ) {z : E}
    (hz : δ ≤ ‖z‖) : farYukawaKernel lam δ z = yukawaKernel lam z := by
  rw [farYukawaKernel_def, radialCutoff_eq_zero_of_norm_ge hδ hz, sub_zero, one_mul]

theorem contDiffAt_greenKernel {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (m : ℕ∞) : ContDiffAt ℝ m (greenKernel (N := N)) x := by
  set δ : ℝ := ‖x‖ / 2; have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hx)
  refine ((contDiff_farYukawaKernel (E := EuclideanSpace ℝ (Fin N)) one_pos hδ).of_le
    (WithTop.coe_le_coe.mpr le_top)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hδ] with y hy
  have hy_norm : δ ≤ ‖y‖ := by
    have h := mem_ball_iff_norm.mp hy; rw [norm_sub_rev] at h
    have hδ_def : δ = ‖x‖ / 2 := rfl; rw [hδ_def] at h; linarith [norm_sub_norm_le x y]
  rw [greenKernel_def, farYukawaKernel_eq_yukawaKernel_of_norm_ge hδ hy_norm]

theorem contDiffOn_greenKernel {N : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (greenKernel (N := N)) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
  fun _ hx ↦ (contDiffAt_greenKernel hx (⊤ : ℕ∞)).contDiffWithinAt

/-- `greenKernel` is Borel measurable on `ℝ^N`. -/
theorem measurable_greenKernel {N : ℕ} : Measurable (greenKernel (N := N)) :=
  measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
    (continuousOn_iff_continuous_domRestrict.mp contDiffOn_greenKernel.continuousOn).measurable

/-- Fundamental solution identity `∫ y, Γ₀(x - y) (-Δ φ(y) + φ(y)) dy = φ(x)` for
`φ ∈ C²_c(ℝ^N)`. -/
theorem greenPotential_neg_laplacian_add_aux {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∫ y : EuclideanSpace ℝ (Fin N), greenKernel (x - y) * (-Δ φ y + φ y) = φ x := by
  have h := yukawaConv_neg_laplacian_add (E := EuclideanSpace ℝ (Fin N)) one_pos hφ hφc x
  simp only [yukawaConv_def, smul_eq_mul, one_pow, one_mul, greenKernel_def] at h ⊢; exact h

theorem laplacian_greenKernel {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    Δ (greenKernel (N := N)) x = greenKernel x := by
  let Ω : Opens (EuclideanSpace ℝ (Fin N)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hcd : ContDiffOn ℝ 2 (greenKernel (N := N)) Ω :=
    contDiffOn_greenKernel.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΔ_cont : ContinuousOn (fun y ↦ greenKernel y - Δ (greenKernel (N := N)) y) Ω :=
    hcd.continuousOn.sub (hcd.continuousOn_laplacian Ω.isOpen)
  have hloc : LocallyIntegrableOn (fun y ↦ greenKernel y - Δ (greenKernel (N := N)) y) Ω volume :=
    hΔ_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hae : (fun y ↦ greenKernel y - Δ (greenKernel (N := N)) y) =ᵐ[volume.restrict Ω] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs ↦ ?_
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    have hgreen : ∫ y, Δ g y * greenKernel y = ∫ y, g y * Δ (greenKernel (N := N)) y := by
      simpa only [φ, smul_eq_mul, TestFunction.coe_mk] using
        hcd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport fun h0 ↦ (hgs h0) rfl
    have hfund : ∫ y, greenKernel y * (-Δ g y + g y) = 0 := by
      have h := greenPotential_neg_laplacian_add_aux (hg.of_le (by simp)) hgc 0
      rw [hg0] at h; simpa only [zero_sub, greenKernel_neg] using h
    have hint1 : Integrable (fun y ↦ greenKernel y * (-Δ g y)) volume := by
      obtain ⟨C, hC⟩ :=
        ((hg.of_le (by simp)).continuous_laplacian.bounded_above_of_compact_support hgc.laplacian)
      refine (integrable_greenKernel.mul_const C).mono'
        (integrable_greenKernel.aestronglyMeasurable.mul
        (hg.of_le (by simp)).continuous_laplacian.neg.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg y), norm_neg]
        exact mul_le_mul_of_nonneg_left (hC y) (greenKernel_nonneg y))
    have hint2 : Integrable (fun y ↦ greenKernel y * g y) volume := by
      obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
      refine (integrable_greenKernel.mul_const C).mono'
        (integrable_greenKernel.aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg y)]
          exact mul_le_mul_of_nonneg_left (hC y) (greenKernel_nonneg y))
    have hI2 : Integrable (fun y ↦ g y * Δ (greenKernel (N := N)) y) volume := by
      have hc : Continuous (fun y ↦ g y * Δ (greenKernel (N := N)) y) := by
        rw [← continuousOn_univ]
        have hc1 : ContinuousOn (fun y ↦ g y * Δ (greenKernel (N := N)) y) Ω :=
          hg.continuous.continuousOn.mul (hcd.continuousOn_laplacian Ω.isOpen)
        have hc2 : ContinuousOn (fun y ↦ g y * Δ (greenKernel (N := N)) y) (tsupport g)ᶜ :=
          (continuousOn_const (c := (0 : ℝ))).congr fun y hy ↦ by
            simp [image_eq_zero_of_notMem_tsupport hy]
        have hun : (Ω : Set (EuclideanSpace ℝ (Fin N))) ∪ (tsupport g)ᶜ = univ :=
          eq_univ_iff_forall.mpr fun y ↦ by
            by_cases hy : y ∈ tsupport g
            · exact Or.inl (hgs hy)
            · exact Or.inr hy
        rw [← hun]; exact hc1.union_of_isOpen hc2 Ω.isOpen (isClosed_tsupport g).isOpen_compl
      exact hc.integrable_of_hasCompactSupport hgc.mul_right
    have hsplit : ∫ y, greenKernel y * (-Δ g y + g y) =
        -(∫ y, Δ g y * greenKernel y) + ∫ y, g y * greenKernel y := by
      simp_rw [mul_add]; rw [integral_add hint1 hint2]; congr 1
      · simp_rw [mul_neg, integral_neg, mul_comm (greenKernel _)]
      · exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
    rw [hsplit, hgreen] at hfund; simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub (by simpa only [mul_comm] using hint2) hI2]; linarith
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae Ω.isOpen hΔ_cont continuousOn_const hx)
    |>.symm

end GreenKernel

end Papers.arxiv_1610_09062
