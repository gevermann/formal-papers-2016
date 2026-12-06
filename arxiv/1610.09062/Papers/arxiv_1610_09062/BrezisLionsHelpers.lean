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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1610_09062.GreenPotential
import Papers.arxiv_1610_09062.FarYukawaKernelHelpers
import Papers.arxiv_1610_09062.WholeSpaceResolvent
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Analytical Helpers for the Brezis–Lions Singularity Theorem

Kernel ball integrals, directional and coordinate derivatives of the Yukawa fundamental solution
`greenKernel` (`Γ₀`), cutoff Helmholtz distributional identity, and near-zero pole asymptotics of
`greenPotential` (`𝔾`), supporting Huyuan Chen and Feng Zhou, *"Isolated singularities of positive
solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`, in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `integral_ball_greenKernel_sub_le`, `greenKernel_lower_bound_on_closedBall`.
* `fderiv_greenKernel_eq_smul`, `fderiv_greenKernel_self_le`.
* `partialGreenKernel`, `integrable_partialGreenKernel`, `integral_partialGreenKernel_mul`.
* `fderiv_laplacian_apply`, `cutoff_helmholtz_representation`.
* `eqOn_greenPotential_add_const_mul_greenKernel_of_continuousOn`,
  `tendsto_norm_rpow_mul_greenPotential_zero_of_le_norm_rpow`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Theorem 3.1): `integral_ball_greenKernel_sub_le`, `partialGreenKernel`,
  `integral_partialGreenKernel_mul`, `cutoff_helmholtz_representation`.
* Section 3.1 (Eq. (1.5), Proof of Theorem 1.2):
  `eqOn_greenPotential_add_const_mul_greenKernel_of_continuousOn`,
  `tendsto_norm_rpow_mul_greenPotential_zero_of_le_norm_rpow`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open Gradient InnerProductSpace Laplacian MeasureTheory Metric Filter Set
  TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

section KernelDerivativeHelpers

/-! ### 1. Kernel Bounds and Directional Derivatives -/

private lemma ae_ne_zero {N : ℕ} (hN : 3 ≤ N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_iff.mpr
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, by omega⟩) h⟩
  rw [ae_iff, show {a : EuclideanSpace ℝ (Fin N) | ¬a ≠ 0} = {0} by ext a; simp]
  exact measure_singleton 0

private lemma farYukawaKernel_eq_yukawaKernel_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {lam δ : ℝ} (hδ : 0 < δ) {z : E}
    (hz : δ ≤ ‖z‖) : farYukawaKernel lam δ z = yukawaKernel lam z := by
  rw [farYukawaKernel_def, radialCutoff_eq_zero_of_norm_ge hδ hz, sub_zero, one_mul]

private lemma integrable_mul_of_loc {N : ℕ} {u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : LocallyIntegrable u volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ u x * ψ x) volume :=
  (hu.integrable_smul_right_of_hasCompactSupport hψ hψc).congr
    (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])

/-- Quadratic `O(R²)` upper bound on the integral of `greenKernel (x - y)` over `ball 0 R`,
uniformly in the shift `y ∈ ℝ^N` (`N ≥ 3`). -/
theorem integral_ball_greenKernel_sub_le {N : ℕ} (hN : 3 ≤ N)
    {R : ℝ} (hR : 0 ≤ R) (y : EuclideanSpace ℝ (Fin N)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, greenKernel (x - y) ≤
      (newtonianConst N * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / 2 +
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))) * R ^ 2 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  rcases eq_or_lt_of_le hR with rfl | hR0
  · simp
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  let A : Set (EuclideanSpace ℝ (Fin N)) := ball 0 R ∩ {x | ‖x - y‖ < R}
  let B : Set (EuclideanSpace ℝ (Fin N)) := ball 0 R \ {x | ‖x - y‖ < R}
  have hS_m : MeasurableSet {x : EuclideanSpace ℝ (Fin N) | ‖x - y‖ < R} :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hA_m : MeasurableSet A := measurableSet_ball.inter hS_m
  have hB_m : MeasurableSet B := measurableSet_ball.diff hS_m
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hunion : A ∪ B = ball 0 R := Set.inter_union_sdiff _ _
  have hint_g : IntegrableOn (fun x ↦ greenKernel (x - y)) (ball 0 R) volume :=
    (integrable_greenKernel.comp_sub_right y).integrableOn
  have hsplit := setIntegral_union hdisj hB_m (hint_g.mono_set Set.inter_subset_left)
    (hint_g.mono_set Set.sdiff_subset)
  rw [hunion] at hsplit
  have hint_rpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ (2 - (N : ℝ)))
      (ball 0 R) volume := by
    refine TauCeti.integrableOn_norm_rpow_ball ?_; rw [hfin]; linarith
  have h_I1 : ∫ x in A, greenKernel (x - y) ≤ newtonianConst N * ((N : ℝ) * V₁ / 2) * R ^ 2 := by
    let gR : EuclideanSpace ℝ (Fin N) → ℝ :=
      (ball 0 R).indicator fun z ↦ newtonianConst N * ‖z‖ ^ (2 - (N : ℝ))
    have hgR_int : Integrable gR volume :=
      IntegrableOn.integrable_indicator (hint_rpow.const_mul (newtonianConst N)) measurableSet_ball
    have hgR_nn : ∀ z, 0 ≤ gR z := fun z ↦ Set.indicator_nonneg
      (fun _ _ ↦ mul_nonneg (newtonianConst_pos hN).le (Real.rpow_nonneg (norm_nonneg _) _)) z
    have h1 : ∫ x in A, greenKernel (x - y) ≤ ∫ x, gR (x - y) := by
      rw [← integral_indicator hA_m]
      refine integral_mono_of_nonneg (ae_of_all _ fun x ↦
          Set.indicator_nonneg (fun _ _ ↦ greenKernel_nonneg _) x)
        (hgR_int.comp_sub_right y) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ A
      · have hxy : x - y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R := mem_ball_zero_iff.mpr hx.2
        rw [Set.indicator_of_mem hx]
        dsimp [gR]; rw [Set.indicator_of_mem hxy]
        exact (greenKernel_le_newtonianKernel hN (x - y)).trans_eq
          (newtonianKernel_eq_newtonianConst_mul (x - y))
      · rw [Set.indicator_of_notMem hx]; exact hgR_nn (x - y)
    have h2 : ∫ x, gR (x - y) = ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) R,
        newtonianConst N * ‖z‖ ^ (2 - (N : ℝ)) := by
      rw [integral_sub_right_eq_self gR y, integral_indicator measurableSet_ball]
    have hval := TauCeti.integral_norm_rpow_ball (mu := volume) (E := EuclideanSpace ℝ (Fin N))
      (s := 2 - (N : ℝ)) (by rw [hfin]; linarith) hR0.le
    rw [hfin, show (N : ℝ) + (2 - (N : ℝ)) = 2 by ring,
      show (R : ℝ) ^ (2 : ℝ) = R ^ 2 by norm_cast] at hval
    have h3 : ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) R,
        newtonianConst N * ‖z‖ ^ (2 - (N : ℝ)) = newtonianConst N * ((N : ℝ) * V₁ / 2) * R ^ 2 := by
      rw [integral_const_mul, hval]; dsimp [V₁]; ring
    exact h1.trans_eq (h2.trans h3)
  have h_I2 : ∫ x in B, greenKernel (x - y) ≤ newtonianConst N * V₁ * R ^ 2 := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R) = V₁ * R ^ N := by
      dsimp [V₁]; simp only [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
        ENNReal.toReal_ofReal zero_le_one]; ring
    have hB_int := hint_g.mono_set (Set.sdiff_subset (s := ball 0 R) (t := {x | ‖x - y‖ < R}))
    have hB_fin : volume B ≠ ⊤ := (measure_ball_lt_top.trans_le' (measure_mono Set.sdiff_subset)).ne
    calc ∫ x in B, greenKernel (x - y)
        ≤ ∫ _ in B, newtonianConst N * R ^ (2 - (N : ℝ)) := by
          refine setIntegral_mono_on hB_int (integrableOn_const (hs := hB_fin)) hB_m fun x hx ↦ ?_
          have hxy : R ≤ ‖x - y‖ := not_lt.mp hx.2
          refine (greenKernel_le_newtonianKernel hN (x - y)).trans ?_
          rw [newtonianKernel_eq_newtonianConst_mul]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR0 hxy (by linarith))
            (newtonianConst_pos hN).le
      _ = (newtonianConst N * R ^ (2 - (N : ℝ))) * volume.real B := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (newtonianConst N * R ^ (2 - (N : ℝ))) * (V₁ * R ^ N) := by
          rw [← hvol]
          exact mul_le_mul_of_nonneg_left
            (measureReal_mono Set.sdiff_subset
              (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin N))) (r := R)).ne)
            (mul_nonneg (newtonianConst_pos hN).le (Real.rpow_nonneg hR0.le _))
      _ = newtonianConst N * V₁ * (R ^ (2 - (N : ℝ)) * R ^ (N : ℝ)) := by
          rw [← Real.rpow_natCast R N]; ring
      _ = newtonianConst N * V₁ * R ^ 2 := by
          rw [← Real.rpow_add hR0, show 2 - (N : ℝ) + N = (2 : ℕ) by ring, Real.rpow_natCast]
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, greenKernel (x - y)
      = (∫ x in A, greenKernel (x - y)) + ∫ x in B, greenKernel (x - y) := hsplit
    _ ≤ newtonianConst N * ((N : ℝ) * V₁ / 2) * R ^ 2 + newtonianConst N * V₁ * R ^ 2 :=
        add_le_add h_I1 h_I2
    _ = _ := by dsimp [V₁]; ring

/-- Uniform lower bound `c_low * ‖x‖ ^ (2 - N) ≤ greenKernel x` on the punctured closed unit
ball `closedBall 0 1 \ {0}` for `N ≥ 3`. -/
theorem greenKernel_lower_bound_on_closedBall {N : ℕ} (hN : 3 ≤ N) :
    ∃ c_low > 0, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      x ≠ 0 → c_low * ‖x‖ ^ (2 - (N : ℝ)) ≤ greenKernel x := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have ht := tendsto_greenKernel_mul_norm_rpow_zero hN
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht
    (newtonianConst N / 2) (half_pos (newtonianConst_pos hN))
  obtain ⟨c_min, hc_min_pos, hc_min⟩ : ∃ c_min > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      δ₀ ≤ ‖x‖ → ‖x‖ ≤ 1 → c_min ≤ greenKernel x * ‖x‖ ^ ((N : ℝ) - 2) := by
    by_cases hδ1 : 1 < δ₀
    · exact ⟨1, one_pos, fun _ h1 h2 ↦ absurd (h1.trans h2) (not_le.mpr hδ1)⟩
    · have hK_cp : IsCompact {x : EuclideanSpace ℝ (Fin N) | δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
        (isCompact_closedBall 0 1).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
          (fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)
      have hK_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦
          greenKernel x * ‖x‖ ^ ((N : ℝ) - 2)) {x | δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hδ₀_pos hx.1
        have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
        exact ((contDiffAt_greenKernel hx_ne 1).continuousAt.mul
          (continuous_norm.continuousAt.rpow_const (Or.inl hx_pos.ne'))).continuousWithinAt
      rcases Set.eq_empty_or_nonempty {x : EuclideanSpace ℝ (Fin N) | δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
        with hE | hNE
      · exact ⟨1, one_pos, fun x h1 h2 ↦
          absurd (show x ∈ {x | δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} from ⟨h1, h2⟩)
            (by rw [hE]; exact notMem_empty x)⟩
      · obtain ⟨x_min, hx_min_mem, hx_min⟩ := hK_cp.exists_isMinOn hNE hK_cont
        refine ⟨greenKernel x_min * ‖x_min‖ ^ ((N : ℝ) - 2), ?_, fun x h1 h2 ↦
          hx_min ⟨h1, h2⟩⟩
        have hx_ne : x_min ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx_min_mem.1])
        exact mul_pos (greenKernel_pos_of_ne_zero hN hx_ne)
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx_ne) _)
  refine ⟨min (newtonianConst N / 2) c_min,
    lt_min (half_pos (newtonianConst_pos hN)) hc_min_pos, fun x hx hx0 ↦ ?_⟩
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hprod : min (newtonianConst N / 2) c_min ≤ greenKernel x * ‖x‖ ^ ((N : ℝ) - 2) := by
    by_cases hdx : ‖x‖ < δ₀
    · have h1 := hδ₀ (mem_compl_singleton_iff.mpr hx0) (by simpa [dist_zero_right] using hdx)
      rw [Real.dist_eq, abs_lt] at h1
      exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (hc_min x (not_lt.mp hdx) hx1)
  have hrp : 0 < ‖x‖ ^ ((N : ℝ) - 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _
  calc min (newtonianConst N / 2) c_min * ‖x‖ ^ (2 - (N : ℝ))
      ≤ (greenKernel x * ‖x‖ ^ ((N : ℝ) - 2)) * ‖x‖ ^ (2 - (N : ℝ)) := by gcongr
    _ = greenKernel x := by
        rw [mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hx0),
          show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring, Real.rpow_zero, mul_one]

/-- Radiality of `greenKernel` implies `D Γ₀(x)[v] = (⟪x, v⟫ / ‖x‖²) D Γ₀(x)[x]` for `x ≠ 0`. -/
theorem fderiv_greenKernel_eq_smul {N : ℕ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (greenKernel (N := N)) x v =
      (⟪x, v⟫_ℝ / ‖x‖ ^ 2) * fderiv ℝ (greenKernel (N := N)) x x := by
  have horth : ∀ w : EuclideanSpace ℝ (Fin N), ⟪x, w⟫_ℝ = 0 →
      fderiv ℝ (greenKernel (N := N)) x w = 0 := fun w hxw ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · let u : EuclideanSpace ℝ (Fin N) := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hw]
      have hxu : ⟪x, u⟫_ℝ = 0 := by simp [u, inner_smul_right, hxw]
      have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hu_norm, mul_one]
      let e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
        { toFun := fun z ↦ z - (2 * ⟪z, u⟫_ℝ) • u
          invFun := fun z ↦ z - (2 * ⟪z, u⟫_ℝ) • u
          map_add' := fun a b ↦ by rw [inner_add_left, mul_add, add_smul]; abel
          map_smul' := fun c a ↦ by
            simp only [RingHom.id_apply, inner_smul_left, starRingEnd_apply, star_trivial,
              smul_sub, smul_smul]
            congr 1; ring_nf
          left_inv := fun z ↦ by
            have hin : ⟪z - (2 * ⟪z, u⟫_ℝ) • u, u⟫_ℝ = -⟪z, u⟫_ℝ := by
              rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, huu]; ring
            dsimp only; rw [hin, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
          right_inv := fun z ↦ by
            have hin : ⟪z - (2 * ⟪z, u⟫_ℝ) • u, u⟫_ℝ = -⟪z, u⟫_ℝ := by
              rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, huu]; ring
            dsimp only; rw [hin, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
          norm_map' := fun z ↦ by
            have hsq : ‖z - (2 * ⟪z, u⟫_ℝ) • u‖ ^ 2 = ‖z‖ ^ 2 := by
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow,
                mul_one, inner_smul_right]; ring
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
      have hex : e x = x := by simp [e, hxu]
      have hew : e w = -w := by
        have hw_eq : ‖w‖ • u = w := smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w
        have hwu : ⟪w, u⟫_ℝ = ‖w‖ := by
          conv_lhs => rw [← hw_eq]
          rw [inner_smul_left, starRingEnd_apply, star_trivial, huu, mul_one]
        dsimp [e]
        rw [hwu]
        have h2w : (2 * ‖w‖) • u = (2 : ℝ) • w := by
          dsimp [u]; rw [smul_smul, show 2 * ‖w‖ * ‖w‖⁻¹ = 2 * (‖w‖ * ‖w‖⁻¹) by ring,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), mul_one]
        rw [h2w, two_smul ℝ w]; abel
      have hcomp : greenKernel ∘ e = greenKernel :=
        funext fun z ↦ greenKernel_map_linearIsometryEquiv e z
      have hd := ((contDiffAt_greenKernel hx 1).differentiableAt one_ne_zero).hasFDerivAt
      have hdx : HasFDerivAt (greenKernel (N := N))
          (fderiv ℝ (greenKernel (N := N)) (e x)) (e x) := by
        rw [hex]; exact hd
      have hdc : HasFDerivAt (greenKernel ∘ e)
          ((fderiv ℝ (greenKernel (N := N)) (e x)).comp e.toContinuousLinearMap) x :=
        hdx.comp x e.toContinuousLinearMap.hasFDerivAt
      rw [hcomp] at hdc
      have heq := hdc.unique hd
      have hv := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L w) heq
      simp only [ContinuousLinearMap.comp_apply,
        show (e.toContinuousLinearMap) w = e w from rfl, hew, map_neg] at hv
      rw [hex] at hv; linarith
  let c : ℝ := ⟪x, v⟫_ℝ / ‖x‖ ^ 2
  have hvw : ⟪x, v - c • x⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_mul_norm, ← sq]
    dsimp [c]; field_simp [norm_ne_zero_iff.mpr hx]; ring
  have hv_split : v = c • x + (v - c • x) := by abel
  conv_lhs => rw [hv_split]
  rw [map_add, map_smul, smul_eq_mul, horth _ hvw, add_zero]

/-- Radial monotonicity bound `D Γ₀(x)[x] ≤ (2 - N) Γ₀(x)` for `x ≠ 0` and `N ≥ 3`. -/
theorem fderiv_greenKernel_self_le {N : ℕ} (hN : 3 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    fderiv ℝ (greenKernel (N := N)) x x ≤ (2 - (N : ℝ)) * greenKernel x := by
  have hd_g : HasDerivAt (fun s : ℝ ↦ greenKernel (s • x))
      (fderiv ℝ (greenKernel (N := N)) x x) 1 := by
    have h1 := ((contDiffAt_greenKernel hx 1).differentiableAt one_ne_zero).hasFDerivAt
    have h1' : HasFDerivAt (greenKernel (N := N))
        (fderiv ℝ (greenKernel (N := N)) x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact h1
    have h2 : HasDerivAt (fun s : ℝ ↦ s • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact h1'.comp_hasDerivAt 1 h2
  have hs_le : ∀ s : ℝ, 1 < s → greenKernel (s • x) ≤ s ^ (2 - (N : ℝ)) * greenKernel x := by
    intro s hs
    have hs0 : 0 < s := by linarith
    obtain ⟨hint_sx, heq_sx⟩ := greenKernel_eq_newtonian_integral hN (smul_ne_zero hs0.ne' hx)
    obtain ⟨hint_x, heq_x⟩ := greenKernel_eq_newtonian_integral hN hx
    have hnorm : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
    have hmono : (∫ u in Ioi (0 : ℝ), Real.exp (-‖s • x‖ ^ 2 / (4 * u)) *
          (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))) ≤
        ∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) *
          (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u)) := by
      refine setIntegral_mono_on hint_sx hint_x measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      have hsq : ‖x‖ ^ 2 ≤ ‖s • x‖ ^ 2 := by
        rw [hnorm, mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    rw [hnorm] at hmono
    rw [heq_sx, heq_x, hnorm, Real.mul_rpow hs0.le (norm_nonneg x)]
    have h14 : 0 ≤ (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) *
        (s ^ (2 - (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ))) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg Real.pi_pos.le _))
        (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (norm_nonneg _) _))
    calc (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * (s ^ (2 - (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ))) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-(s * ‖x‖) ^ 2 / (4 * u)) *
            (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))
        ≤ (1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * (s ^ (2 - (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ))) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) *
            (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left hmono h14
      _ = s ^ (2 - (N : ℝ)) * ((1 / 4 : ℝ) * Real.pi ^ (-(N : ℝ) / 2) * ‖x‖ ^ (2 - (N : ℝ)) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-‖x‖ ^ 2 / (4 * u)) *
            (u ^ ((N : ℝ) / 2 - 2) * Real.exp (-u))) := by ring
  have ht1 : Tendsto (slope (fun s : ℝ ↦ greenKernel (s • x)) 1) (𝓝[>] 1)
      (𝓝 (fderiv ℝ (greenKernel (N := N)) x x)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_g).mono_left (nhdsGT_le_nhdsNE (a := (1 : ℝ)))
  have ht2 : Tendsto (fun s : ℝ ↦ slope (fun t : ℝ ↦ t ^ (2 - (N : ℝ))) 1 s * greenKernel x)
      (𝓝[>] 1) (𝓝 ((2 - (N : ℝ)) * greenKernel x)) := by
    have hd_p : HasDerivAt (fun t : ℝ ↦ t ^ (2 - (N : ℝ))) (2 - (N : ℝ)) 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := 2 - (N : ℝ)) (Or.inl one_pos.ne')
    exact ((hasDerivAt_iff_tendsto_slope.mp hd_p).mono_left
      (nhdsGT_le_nhdsNE (a := (1 : ℝ)))).mul_const _
  refine le_of_tendsto_of_tendsto ht1 ht2
    (eventually_nhdsWithin_of_forall (s := Ioi (1 : ℝ)) fun s (hs1 : 1 < s) ↦ ?_)
  simp only [slope_def_field, one_smul, Real.one_rpow]
  rw [div_mul_eq_mul_div, sub_mul, one_mul]
  exact div_le_div_of_nonneg_right (by linarith [hs_le s hs1]) (sub_pos.mpr hs1).le

/-- The `i`-th partial derivative `∂_{x_i} Γ₀(x)` of `greenKernel` on `ℝ^N`, extended by `0` at
`x = 0`. -/
def partialGreenKernel (N : ℕ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if x = 0 then 0 else fderiv ℝ (greenKernel (N := N)) x (EuclideanSpace.single i 1)

theorem partialGreenKernel_def (N : ℕ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    partialGreenKernel N i x =
      if x = 0 then 0 else fderiv ℝ (greenKernel (N := N)) x (EuclideanSpace.single i 1) := by
  rw [partialGreenKernel]

@[simp]
theorem partialGreenKernel_apply_of_ne_zero {N : ℕ} (i : Fin N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) :
    partialGreenKernel N i x = fderiv ℝ (greenKernel (N := N)) x (EuclideanSpace.single i 1) := by
  rw [partialGreenKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Global `L¹(ℝ^N)` integrability of `∂_{x_i} Γ₀` for `N ≥ 3`. -/
theorem integrable_partialGreenKernel {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    Integrable (partialGreenKernel N i) volume := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_norm_iteratedFDeriv_farYukawaKernel_shift_le (E := EuclideanSpace ℝ (Fin N)) 1
  have hmeas : AEStronglyMeasurable (partialGreenKernel N i) volume := by
    have hc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (greenKernel (N := N)) y (EuclideanSpace.single i 1)) ({0}ᶜ) := fun x hx ↦
      (((contDiffAt_greenKernel hx 2).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    have hind : AEStronglyMeasurable (({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))).indicator
        (fun y ↦ fderiv ℝ (greenKernel (N := N)) y (EuclideanSpace.single i 1))) volume :=
      (aestronglyMeasurable_indicator_iff isOpen_compl_singleton.measurableSet).mpr
        (hc.aestronglyMeasurable isOpen_compl_singleton.measurableSet)
    refine hind.congr (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y = 0 <;> simp [partialGreenKernel, hy]
  have hbd : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      |partialGreenKernel N i x| ≤ 2 * C₁ * ‖x‖⁻¹ * yukawaKernel (1 / 4) x := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let δ : ℝ := ‖x‖ / 2; have hδ : 0 < δ := half_pos hx_pos
    have hev : farYukawaKernel (1 : ℝ) δ =ᶠ[𝓝 x] greenKernel := by
      filter_upwards [ball_mem_nhds x hδ] with y hy
      have hy_ge : δ ≤ ‖y‖ := by
        have h1 : ‖x - y‖ < δ := by rw [← norm_sub_rev]; exact mem_ball_iff_norm.mp hy
        have h2 := norm_add_le (x - y) y; simp only [sub_add_cancel] at h2
        dsimp [δ] at h1 ⊢; linarith
      rw [greenKernel_def, farYukawaKernel_eq_yukawaKernel_of_norm_ge hδ hy_ge]
    have hfd_eq : fderiv ℝ (greenKernel (N := N)) x =
        fderiv ℝ (farYukawaKernel (1 : ℝ) δ) x := hev.symm.fderiv_eq
    have h1 := hC₁ (lam := 1) (δ := δ) one_pos hδ (z := x) (w := 0)
      (by rw [norm_zero]; exact div_nonneg hδ.le (by norm_num))
    rw [add_zero, pow_one, norm_iteratedFDeriv_one, ← hfd_eq] at h1
    dsimp [partialGreenKernel]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    have hsing : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp
    calc |fderiv ℝ (greenKernel (N := N)) x (EuclideanSpace.single i 1)|
        ≤ ‖fderiv ℝ (greenKernel (N := N)) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          (fderiv ℝ (greenKernel (N := N)) x).le_opNorm _
      _ ≤ (C₁ * δ⁻¹ * yukawaKernel (1 / 4) x) * 1 :=
          mul_le_mul h1 hsing (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC₁_pos.le (by positivity)) (yukawaKernel_nonneg (1 / 4) x))
      _ = 2 * C₁ * ‖x‖⁻¹ * yukawaKernel (1 / 4) x := by dsimp [δ]; field_simp
  have h_in : IntegrableOn (partialGreenKernel N i) (ball 0 1) volume := by
    have hint_r := TauCeti.integrableOn_norm_rpow_ball (mu := volume)
      (E := EuclideanSpace ℝ (Fin N)) (s := 1 - (N : ℝ)) (R := 1) (by rw [hfin]; linarith)
    refine (hint_r.const_mul (2 * C₁ * newtonianConst N)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · change |(if (0 : EuclideanSpace ℝ (Fin N)) = 0 then 0 else _)| ≤ _
      simp only [↓reduceIte, abs_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (newtonianConst_pos hN).le)
        (Real.rpow_nonneg le_rfl _)
    · have hyuk : yukawaKernel (1 / 4) x ≤ newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) :=
        (yukawaKernel_le_newtonianKernel hN (by norm_num) hx0).trans_eq
          (newtonianKernel_eq_newtonianConst_mul x)
      rw [Real.norm_eq_abs]
      calc |partialGreenKernel N i x| ≤ 2 * C₁ * ‖x‖⁻¹ * yukawaKernel (1 / 4) x := hbd x hx0
        _ ≤ 2 * C₁ * ‖x‖⁻¹ * (newtonianConst N * ‖x‖ ^ (2 - (N : ℝ))) := by gcongr
        _ = (2 * C₁ * newtonianConst N) * (‖x‖ ^ (-1 : ℝ) * ‖x‖ ^ (2 - (N : ℝ))) := by
            rw [Real.rpow_neg_one]; ring
        _ = (2 * C₁ * newtonianConst N) * ‖x‖ ^ (1 - (N : ℝ)) := by
            rw [← Real.rpow_add (norm_pos_iff.mpr hx0)]; congr 2; ring
  have h_out : IntegrableOn (partialGreenKernel N i) (ball 0 1)ᶜ volume := by
    have hyuk_int := integrable_yukawaKernel (E := EuclideanSpace ℝ (Fin N)) (lam := (1 / 4 : ℝ))
      (by norm_num)
    refine (hyuk_int.integrableOn.const_mul (2 * C₁)).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball.compl]
    filter_upwards with x hx
    have hx1 : 1 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [Real.norm_eq_abs]
    calc |partialGreenKernel N i x| ≤ 2 * C₁ * ‖x‖⁻¹ * yukawaKernel (1 / 4) x := hbd x hx0
      _ ≤ 2 * C₁ * 1 * yukawaKernel (1 / 4) x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hx1) (by linarith))
            (yukawaKernel_nonneg (1 / 4) x)
      _ = _ := by ring
  exact integrableOn_univ.mp (by
    rw [← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 1)]
    exact h_in.union h_out)

/-- Distributional integration by parts `∫ ∂_{x_i} Γ₀ · ψ = -∫ Γ₀ · ∂_{x_i} ψ` for
`ψ ∈ C¹_c(ℝ^N)` (`N ≥ 3`). -/
theorem integral_partialGreenKernel_mul {N : ℕ} (hN : 3 ≤ N) (i : Fin N)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x : EuclideanSpace ℝ (Fin N), partialGreenKernel N i x * ψ x =
      -∫ x : EuclideanSpace ℝ (Fin N),
        greenKernel x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  let e_i : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  obtain ⟨Ccut, hcut⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le
    (E := EuclideanSpace ℝ (Fin N))
  have hCcut0 : 0 ≤ Ccut := by
    obtain ⟨χ, -, -, -, -, hD, -, -⟩ := hcut 1 zero_lt_one
    simpa using (norm_nonneg (fderiv ℝ χ 0)).trans (hD 0)
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  choose χ hχ_cd hχ_supp hχ_one hχ_zero hχ_grad _ hχ_range using
    fun n : ℕ ↦ hcut (r n) (by dsimp [r]; positivity)
  have hibp_n : ∀ n : ℕ,
      ∫ x : EuclideanSpace ℝ (Fin N), partialGreenKernel N i x * ((1 - χ n x) * ψ x) =
        -∫ x : EuclideanSpace ℝ (Fin N),
          greenKernel x * fderiv ℝ (fun z ↦ (1 - χ n z) * ψ z) x e_i := fun n ↦ by
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ (1 - χ n z) * ψ z
    have hg_cd : ContDiff ℝ 1 g := (contDiff_const.sub ((hχ_cd n).of_le (by simp))).mul hψ
    have hg_supp : HasCompactSupport g := hψc.mul_left
    obtain ⟨L, hL⟩ := hg_cd.lipschitzWith_of_hasCompactSupport hg_supp one_ne_zero
    have hgs : tsupport g ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := by
      intro z hz; by_contra h0
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at h0; subst h0
      have hz0 : g =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] 0 :=
        (hχ_one n 0 (by rw [norm_zero]; dsimp [r]; positivity)).mono fun y hy ↦ by
          dsimp only at hy ⊢; simp [g, hy]
      exact absurd hz (notMem_tsupport_iff_eventuallyEq.mpr hz0)
    have hibp := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume)
      isOpen_compl_singleton (contDiffOn_greenKernel.of_le (by simp)) hL hg_supp hgs e_i
    have hlhs : ∫ x, lineDeriv ℝ g x e_i * greenKernel x =
        ∫ x, greenKernel x * fderiv ℝ g x e_i :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [(hg_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv, mul_comm])
    have hrhs : ∫ x, g x * fderiv ℝ (greenKernel (N := N)) x e_i =
        ∫ x, partialGreenKernel N i x * g x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; by_cases hx : x = 0
        · subst hx
          have h0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hgs h) rfl
          simp [h0]
        · dsimp [partialGreenKernel]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, mul_comm])
    rw [hlhs, hrhs] at hibp; linarith
  have hp_int := integrable_partialGreenKernel hN i
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨M_dψ, hM_dψ⟩ :=
    (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hψc.fderiv (𝕜 := ℝ))
  have ht_lhs : Tendsto (fun n : ℕ ↦
      ∫ x, partialGreenKernel N i x * ((1 - χ n x) * ψ x)) atTop
      (𝓝 (∫ x, partialGreenKernel N i x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ Mψ * |partialGreenKernel N i x|)
      (fun n ↦ hp_int.aestronglyMeasurable.mul
        ((continuous_const.sub (hχ_cd n).continuous).mul hψ.continuous).aestronglyMeasurable)
      (hp_int.abs.const_mul Mψ) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_range n x).2)]
      calc |partialGreenKernel N i x| * ((1 - χ n x) * |ψ x|)
          ≤ |partialGreenKernel N i x| * (1 * Mψ) := by
            gcongr
            · exact sub_le_self 1 (hχ_range n x).1
            · simpa [Real.norm_eq_abs] using hMψ x
        _ = _ := by ring
    · filter_upwards [ae_ne_zero hN] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / ‖x‖)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
      have h2r : 2 * r n < ‖x‖ := by
        dsimp [r]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) / ‖x‖ < (n : ℝ) + 1 :=
          lt_of_lt_of_le hn₀ (by exact_mod_cast Nat.le_succ_of_le hn)
        calc (2 : ℝ) = ‖x‖ * (2 / ‖x‖) := by field_simp [hx0.ne']
          _ < ‖x‖ * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left this hx0
      have hχ0 := (hχ_zero n x h2r).eq_of_nhds
      dsimp only; rw [hχ0, sub_zero, one_mul]
  have ht_rhs1 : Tendsto (fun n : ℕ ↦
      ∫ x, greenKernel x * ((1 - χ n x) * fderiv ℝ ψ x e_i)) atTop
      (𝓝 (∫ x, greenKernel x * fderiv ℝ ψ x e_i)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun x ↦ M_dψ * greenKernel x)
      (fun n ↦ integrable_greenKernel.aestronglyMeasurable.mul
        ((continuous_const.sub (hχ_cd n).continuous).mul
          ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable)
      (integrable_greenKernel.const_mul M_dψ) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (greenKernel_nonneg _),
        abs_of_nonneg (sub_nonneg.mpr (hχ_range n x).2)]
      have hfd_le : |fderiv ℝ ψ x e_i| ≤ M_dψ := by
        have h1 : ‖fderiv ℝ ψ x e_i‖ ≤ ‖fderiv ℝ ψ x‖ * ‖e_i‖ := (fderiv ℝ ψ x).le_opNorm e_i
        have he1 : ‖e_i‖ ≤ 1 := by dsimp [e_i]; rw [PiLp.norm_single 2 _, norm_one]
        calc |fderiv ℝ ψ x e_i| = ‖fderiv ℝ ψ x e_i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ ψ x‖ * ‖e_i‖ := h1
          _ ≤ M_dψ * 1 := mul_le_mul (hM_dψ x) he1 (norm_nonneg _)
              ((norm_nonneg (fderiv ℝ ψ x)).trans (hM_dψ x))
          _ = M_dψ := mul_one _
      calc greenKernel x * ((1 - χ n x) * |fderiv ℝ ψ x e_i|)
          ≤ greenKernel x * (1 * M_dψ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (sub_le_self 1 (hχ_range n x).1) hfd_le (abs_nonneg _) zero_le_one)
              (greenKernel_nonneg _)
        _ = _ := by ring
    · filter_upwards [ae_ne_zero hN] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / ‖x‖)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
      have h2r : 2 * r n < ‖x‖ := by
        dsimp [r]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) / ‖x‖ < (n : ℝ) + 1 :=
          lt_of_lt_of_le hn₀ (by exact_mod_cast Nat.le_succ_of_le hn)
        calc (2 : ℝ) = ‖x‖ * (2 / ‖x‖) := by field_simp [hx0.ne']
          _ < ‖x‖ * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left this hx0
      dsimp only; rw [(hχ_zero n x h2r).eq_of_nhds, sub_zero, one_mul]
  have ht_rhs2 : Tendsto (fun n : ℕ ↦
      ∫ x, greenKernel x * (ψ x * fderiv ℝ (χ n) x e_i)) atTop (𝓝 0) := by
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
    let K₀ : ℝ := Mψ * Ccut * newtonianConst N *
      ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / 2) * 4
    refine squeeze_zero_norm (fun n ↦ ?_) (by
      have hr0 : Tendsto r atTop (𝓝 0) := by
        simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hr0.const_mul K₀)
    have hsupp_ball : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r n) →
        greenKernel x * (ψ x * fderiv ℝ (χ n) x e_i) = 0 := fun x hx ↦ by
      have hlt : 2 * r n < ‖x‖ ∨ 2 * r n = ‖x‖ := by
        have := not_lt.mp (by simpa [mem_ball_zero_iff] using hx : ¬ ‖x‖ < 2 * r n)
        exact lt_or_eq_of_le this
      have hfd0 : fderiv ℝ (χ n) x = 0 := by
        rcases hlt with hgt | heq
        · rw [(hχ_zero n x hgt).fderiv_eq]; simp
        · have hcont : Continuous (fderiv ℝ (χ n)) :=
            ((hχ_cd n).of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv one_ne_zero
          have ht : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) • x) atTop (𝓝 x) := by
            have hsc : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
              simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            simpa using hsc.smul (tendsto_const_nhds (x := x))
          have h0 : ∀ k : ℕ, fderiv ℝ (χ n) ((1 + 1 / ((k : ℝ) + 1)) • x) = 0 := fun k ↦ by
            have hnorm : 2 * r n < ‖(1 + 1 / ((k : ℝ) + 1)) • x‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), heq]
              nlinarith [show 0 < 1 / ((k : ℝ) + 1) by positivity,
                show 0 < 2 * r n by dsimp [r]; positivity]
            rw [(hχ_zero n _ hnorm).fderiv_eq]; simp
          exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp ht)
            (tendsto_const_nhds.congr fun k ↦ (h0 k).symm)
      simp [hfd0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_ball, Real.norm_eq_abs]
    have hint_rpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (2 - (N : ℝ)))
        (ball 0 (2 * r n)) volume := by
      refine TauCeti.integrableOn_norm_rpow_ball ?_; rw [hfin]; linarith
    have hint_lhs : IntegrableOn (fun x ↦ greenKernel x * (ψ x * fderiv ℝ (χ n) x e_i))
        (ball 0 (2 * r n)) volume := by
      have hc : Continuous (fun x ↦ ψ x * fderiv ℝ (χ n) x e_i) :=
        hψ.continuous.mul (((hχ_cd n).of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          one_ne_zero |>.clm_apply continuous_const)
      obtain ⟨C', hC'⟩ := hc.bounded_above_of_compact_support hψc.mul_right
      exact (integrable_greenKernel.integrableOn.const_mul C').mono'
        (integrable_greenKernel.aestronglyMeasurable.restrict.mul hc.aestronglyMeasurable.restrict)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hC' x) (greenKernel_nonneg _))
    calc |∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r n),
          greenKernel x * (ψ x * fderiv ℝ (χ n) x e_i)|
        ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r n),
            |greenKernel x * (ψ x * fderiv ℝ (χ n) x e_i)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r n),
            (Mψ * (Ccut / r n) * newtonianConst N) * ‖x‖ ^ (2 - (N : ℝ)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hint_rpow.const_mul _) (ae_of_all _ fun x ↦ ?_)
          dsimp only
          have he1 : ‖e_i‖ ≤ 1 := by dsimp [e_i]; rw [PiLp.norm_single 2 _, norm_one]
          have hfd_bd : |fderiv ℝ (χ n) x e_i| ≤ Ccut / r n := by
            calc |fderiv ℝ (χ n) x e_i| = ‖fderiv ℝ (χ n) x e_i‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ (χ n) x‖ * ‖e_i‖ := (fderiv ℝ (χ n) x).le_opNorm e_i
              _ ≤ (Ccut / r n) * 1 := mul_le_mul (hχ_grad n x) he1 (norm_nonneg _) (by positivity)
              _ = Ccut / r n := mul_one _
          have hK_bd : greenKernel x ≤ newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) :=
            (greenKernel_le_newtonianKernel hN x).trans_eq (newtonianKernel_eq_newtonianConst_mul x)
          rw [abs_mul, abs_mul, abs_of_nonneg (greenKernel_nonneg _)]
          calc greenKernel x * (|ψ x| * |fderiv ℝ (χ n) x e_i|)
              ≤ (newtonianConst N * ‖x‖ ^ (2 - (N : ℝ))) * (Mψ * (Ccut / r n)) :=
                mul_le_mul hK_bd
                  (mul_le_mul (by simpa [Real.norm_eq_abs] using hMψ x) hfd_bd
                    (abs_nonneg _) ((norm_nonneg (ψ x)).trans (hMψ x)))
                  (by positivity)
                  (mul_nonneg (newtonianConst_pos hN).le (Real.rpow_nonneg (norm_nonneg _) _))
            _ = _ := by ring
      _ = (Mψ * (Ccut / r n) * newtonianConst N) *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r n), ‖x‖ ^ (2 - (N : ℝ)) :=
          integral_const_mul _ _
      _ = K₀ * r n := by
          have hval := TauCeti.integral_norm_rpow_ball (mu := volume)
            (E := EuclideanSpace ℝ (Fin N)) (s := 2 - (N : ℝ)) (by rw [hfin]; linarith)
            (by dsimp [r]; positivity : 0 ≤ 2 * r n)
          rw [hfin, show (N : ℝ) + (2 - (N : ℝ)) = 2 by ring,
            show (2 * r n : ℝ) ^ (2 : ℝ) = 4 * (r n) ^ 2 by norm_cast; ring] at hval
          rw [hval]; dsimp [K₀, r]; field_simp
  have heq_rhs : ∀ n : ℕ, ∫ x, greenKernel x * fderiv ℝ (fun z ↦ (1 - χ n z) * ψ z) x e_i =
      (∫ x, greenKernel x * ((1 - χ n x) * fderiv ℝ ψ x e_i)) -
        ∫ x, greenKernel x * (ψ x * fderiv ℝ (χ n) x e_i) := fun n ↦ by
    have h1 : Integrable (fun x ↦ greenKernel x * ((1 - χ n x) * fderiv ℝ ψ x e_i)) volume := by
      have hc : Continuous (fun x ↦ (1 - χ n x) * fderiv ℝ ψ x e_i) :=
        (continuous_const.sub (hχ_cd n).continuous).mul
          ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      obtain ⟨C', hC'⟩ :=
        hc.bounded_above_of_compact_support (hψc.fderiv_apply (𝕜 := ℝ) e_i).mul_left
      exact (integrable_greenKernel.const_mul C').mono'
        (integrable_greenKernel.aestronglyMeasurable.mul hc.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hC' x) (greenKernel_nonneg _))
    have h2 : Integrable (fun x ↦ greenKernel x * (ψ x * fderiv ℝ (χ n) x e_i)) volume := by
      have hc : Continuous (fun x ↦ ψ x * fderiv ℝ (χ n) x e_i) :=
        hψ.continuous.mul (((hχ_cd n).of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          one_ne_zero |>.clm_apply continuous_const)
      obtain ⟨C', hC'⟩ := hc.bounded_above_of_compact_support hψc.mul_right
      exact (integrable_greenKernel.const_mul C').mono'
        (integrable_greenKernel.aestronglyMeasurable.mul hc.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hC' x) (greenKernel_nonneg _))
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hd_cut : HasFDerivAt (fun z ↦ 1 - χ n z) (-fderiv ℝ (χ n) x) x :=
      ((hasFDerivAt_const 1 x).sub ((hχ_cd n).differentiable (by simp) x).hasFDerivAt).congr_fderiv
        (by simp)
    have hd_prod : HasFDerivAt (fun z ↦ (1 - χ n z) * ψ z)
        ((1 - χ n x) • fderiv ℝ ψ x + ψ x • -fderiv ℝ (χ n) x) x :=
      hd_cut.mul (hψ.differentiable one_ne_zero x).hasFDerivAt
    dsimp only
    rw [hd_prod.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]; ring
  have ht_rhs : Tendsto (fun n : ℕ ↦
      -∫ x, greenKernel x * fderiv ℝ (fun z ↦ (1 - χ n z) * ψ z) x e_i) atTop
      (𝓝 (-∫ x, greenKernel x * fderiv ℝ ψ x e_i)) := by
    simp_rw [heq_rhs]
    simpa only [sub_zero] using (ht_rhs1.sub ht_rhs2).neg
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun n ↦ (hibp_n n).symm)

/-- Commutation `D (Δ ξ)(x)[v] = Δ (y ↦ D ξ(y)[v])(x)` for smooth `ξ ∈ C^∞(ℝ^N)`. -/
theorem fderiv_laplacian_apply {N : ℕ} {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (x v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (Δ ξ) x v = Δ (fun y ↦ fderiv ℝ ξ y v) x := by
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun j ↦ EuclideanSpace.single j 1
  have hΔ_eq : Δ ξ = fun y ↦ ∑ j : Fin N, fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j)) y (e j) := by
    funext y; rw [laplacian_eq_sum_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : DifferentiableAt ℝ (fderiv ℝ ξ) y :=
      (((hξ.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero) y
    rw [fderiv_clm_apply hd1 (differentiableAt_const _)]; simp [e]
  have hterm : ∀ j : Fin N, ContDiff ℝ 2 (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j)) y (e j)) :=
    fun j ↦ (((((hξ.of_le (by simp : (4 : WithTop ℕ∞) ≤ _)).fderiv_right (m := 3)
      (by norm_num)).clm_apply contDiff_const).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiff_const)
  rw [hΔ_eq, fderiv_fun_sum (fun j _ ↦ (hterm j).differentiable (by decide) x), sum_apply]
  rw [laplacian_eq_sum_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg1 : ContDiff ℝ 2 (fun z ↦ fderiv ℝ ξ z (e j)) :=
    ((hξ.of_le (by simp : (3 : WithTop ℕ∞) ≤ _)).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiff_const
  have hg2 : ContDiff ℝ 2 (fun z ↦ fderiv ℝ ξ z v) :=
    ((hξ.of_le (by simp : (3 : WithTop ℕ∞) ≤ _)).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiff_const
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j)) y (e j)) x v =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j))) x v (e j) := by
    rw [fderiv_clm_apply ((hg1.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      (differentiableAt_const _)]; simp
  have h2 : fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j))) x v (e j) =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j))) x (e j) v :=
    (hg1.contDiffAt.isSymmSndFDerivAt (by simp)) v (e j)
  have h3 : fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j))) x (e j) v =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j)) y v) x (e j) := by
    rw [fderiv_clm_apply ((hg1.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      (differentiableAt_const _)]; simp
  have heq_y : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j)) y v) =
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ξ z v) y (e j) := funext fun y ↦ by
    have ha : fderiv ℝ (fun z ↦ fderiv ℝ ξ z (e j)) y v =
        fderiv ℝ (fderiv ℝ ξ) y v (e j) := by
      rw [fderiv_clm_apply (((hξ.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero y) (differentiableAt_const _)]; simp
    have hb : fderiv ℝ (fun z ↦ fderiv ℝ ξ z v) y (e j) =
        fderiv ℝ (fderiv ℝ ξ) y (e j) v := by
      rw [fderiv_clm_apply (((hξ.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero y) (differentiableAt_const _)]; simp
    rw [ha, hb]; exact (hξ.contDiffAt.isSymmSndFDerivAt (by simp)) v (e j)
  have h4 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ξ z v) y (e j)) x (e j) =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ ξ z v)) x (e j) (e j) := by
    rw [fderiv_clm_apply ((hg2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      (differentiableAt_const _)]; simp
  rw [h1, h2, h3, heq_y, h4]

/-- Cutoff Helmholtz representation: if `u ∈ C²(ℝ^N \ {0}) ∩ L¹_loc(ℝ^N)` solves `-Δ u + u = f`
on `ℝ^N \ {0}` with distributional defect `c₀ δ₀ - ∑ i b_i ∂_i δ₀` and `χ ∈ C^∞_c(ℝ^N)` equals `1`
near `ball 0 2`, then `χ u` and `f_tilde = χ f - 2 ⟪∇ χ, ∇ u⟫ - Δ χ · u` are globally integrable
and `χ u =ᵐ[volume] 𝔾[f_tilde] + c₀ Γ₀ - ∑ i b_i ∂_{x_i} Γ₀`. -/
theorem cutoff_helmholtz_representation {N : ℕ} (hN : 3 ≤ N)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u ({0}ᶜ)) (hu_loc : LocallyIntegrable u volume)
    (hf_loc : LocallyIntegrable f volume) (h_pde : ∀ x ≠ 0, -Δ u x + u x = f x)
    {c₀ : ℝ} {b : Fin N → ℝ}
    (hT_rep : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x : EuclideanSpace ℝ (Fin N), (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) =
        c₀ * ξ 0 + ∑ i : Fin N, b i * fderiv ℝ ξ 0 (EuclideanSpace.single i 1))
    {χ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_one : ∀ x, ‖x‖ < 2 → χ =ᶠ[𝓝 x] 1) :
    Integrable (fun x ↦ χ x * u x) volume ∧
    Integrable (fun x ↦ if x = 0 then (0 : ℝ) else
      χ x * f x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x) volume ∧
    (fun x ↦ χ x * u x) =ᵐ[volume] fun x ↦
      greenPotential (fun y ↦ if y = 0 then (0 : ℝ) else
        χ y * f y - 2 * ⟪∇ χ y, ∇ u y⟫_ℝ - Δ χ y * u y) x +
      c₀ * greenKernel x - ∑ i : Fin N, b i * partialGreenKernel N i x := by
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  obtain ⟨_, hcut⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le
    (E := EuclideanSpace ℝ (Fin N))
  let u_tilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ χ x * u x
  let f_tilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if x = 0 then 0 else χ x * f x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x
  have hu_t_int : Integrable u_tilde volume :=
    (integrable_mul_of_loc hu_loc hχ_cd.continuous hχ_supp).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hf_t_int : Integrable f_tilde volume := by
    have hf1 := (integrable_mul_of_loc hf_loc hχ_cd.continuous hχ_supp).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hrem_supp : HasCompactSupport (fun x ↦ if x = 0 then (0 : ℝ) else
        -2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x) := by
      refine hχ_supp.mono' fun x hx ↦ ?_
      by_contra hx'
      have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
      have hgrad0 : gradient χ x = 0 := by rw [gradient, h0.fderiv_eq]; simp
      have hΔ0 : Δ χ x = 0 := by
        rw [(laplacian_congr_nhds h0).eq_of_nhds, laplacian_eq_sum_single]; simp
      simp only [Function.mem_support, ne_eq] at hx
      split_ifs at hx with hx0
      · exact hx rfl
      · apply hx; rw [hgrad0, hΔ0, inner_zero_left]; ring
    have hrem_cont : Continuous (fun x ↦ if x = 0 then (0 : ℝ) else
        -2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x) := by
      rw [← continuousOn_univ]
      have hu_grad_cont : ContinuousOn (∇ u) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
        fun x hx ↦ ((hu_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).gradient_right
          (m := 0) (by norm_num)).continuousAt.continuousWithinAt
      have hc1 : ContinuousOn (fun x ↦ if x = 0 then (0 : ℝ) else
          -2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := by
        refine ContinuousOn.congr
          ((continuousOn_const.mul
            ((((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_gradient
              one_ne_zero).continuousOn).inner hu_grad_cont)).sub
            (((hχ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).continuous_laplacian).continuousOn.mul
              hu_cd.continuousOn))
          fun x (hx : x ≠ 0) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
      have hc2 : ContinuousOn (fun x ↦ if x = 0 then (0 : ℝ) else
          -2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x) (ball 0 2) :=
        (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
          have hev := hχ_one x (mem_ball_zero_iff.mp hx)
          have hgrad0 : gradient χ x = 0 := by rw [gradient, hev.fderiv_eq]; simp
          have hΔ0 : Δ χ x = 0 := by
            rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_eq_sum_single]; simp
          split_ifs with hx0
          · rfl
          · rw [hgrad0, hΔ0, inner_zero_left]; ring
      have hun : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∪ ball 0 2 = univ :=
        eq_univ_iff_forall.mpr fun x ↦ by
          by_cases hx : x = 0
          · subst hx; exact Or.inr (mem_ball_self (by norm_num))
          · exact Or.inl hx
      rw [← hun]; exact hc1.union_of_isOpen hc2 isOpen_compl_singleton isOpen_ball
    have hrem_int := hrem_cont.integrable_of_hasCompactSupport (μ := volume) hrem_supp
    refine (hf1.add hrem_int).congr ?_
    filter_upwards [ae_ne_zero hN] with x hx
    simp only [f_tilde, ite_eq_right_iff.mpr fun h ↦ absurd h hx, Pi.add_apply]; ring
  have hdist_t : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x : EuclideanSpace ℝ (Fin N), (u_tilde x * (-Δ ξ x + ξ x) - f_tilde x * ξ x) =
        c₀ * ξ 0 + ∑ i : Fin N, b i * fderiv ℝ ξ 0 (e i) := by
    intro ξ hξ hξc
    obtain ⟨η, hη_cd, hη_supp, hη_one, hη_zero, _, _, _⟩ := hcut (1 / 2) (by norm_num)
    have h1 : ContDiff ℝ ∞ (fun x ↦ η x * ξ x) := hη_cd.mul hξ
    have h2 : ContDiff ℝ ∞ (fun x ↦ (1 - η x) * ξ x) := (contDiff_const.sub hη_cd).mul hξ
    have h1c : HasCompactSupport (fun x ↦ η x * ξ x) := hη_supp.mul_right
    have h2c : HasCompactSupport (fun x ↦ (1 - η x) * ξ x) := hξc.mul_left
    have hpiece1 : ∫ x, (u_tilde x * (-Δ (fun z ↦ η z * ξ z) x + η x * ξ x) -
        f_tilde x * (η x * ξ x)) = c₀ * ξ 0 + ∑ i : Fin N, b i * fderiv ℝ ξ 0 (e i) := by
      have heq_in : ∀ᵐ x ∂volume, u_tilde x * (-Δ (fun z ↦ η z * ξ z) x + η x * ξ x) -
          f_tilde x * (η x * ξ x) =
          u x * (-Δ (fun z ↦ η z * ξ z) x) + u x * (η x * ξ x) - f x * (η x * ξ x) := by
        filter_upwards [ae_ne_zero hN] with x hx
        by_cases hx2 : ‖x‖ < 2
        · have hev := hχ_one x hx2
          have hgrad0 : ∇ χ x = 0 := by rw [gradient, hev.fderiv_eq]; simp
          have hΔ0 : Δ χ x = 0 := by
            rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_eq_sum_single]; simp
          simp only [u_tilde, f_tilde, ite_eq_right_iff.mpr fun h ↦ absurd h hx, hev.eq_of_nhds,
            Pi.one_apply, one_mul, hgrad0, hΔ0, inner_zero_left, mul_zero, sub_zero, zero_mul]
          ring
        · have hη0 : η x = 0 := (hη_zero x (by linarith)).eq_of_nhds
          have hη_ev : (fun z ↦ η z * ξ z) =ᶠ[𝓝 x] 0 :=
            (hη_zero x (by linarith)).mono fun y hy ↦ by simp [hy]
          have hΔ0 : Δ (fun z ↦ η z * ξ z) x = 0 := by
            rw [(laplacian_congr_nhds hη_ev).eq_of_nhds, laplacian_eq_sum_single]; simp
          simp [hη0, hΔ0]
      rw [integral_congr_ae heq_in]
      have hTη := hT_rep (fun z ↦ η z * ξ z) h1 h1c
      have hev0 : (fun z ↦ η z * ξ z) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] ξ :=
        (hη_one 0 (by simp)).mono fun y hy ↦ by simp [hy]
      rw [hev0.eq_of_nhds, hev0.fderiv_eq] at hTη; exact hTη
    have hpiece2 : ∫ x, (u_tilde x * (-Δ (fun z ↦ (1 - η z) * ξ z) x + (1 - η x) * ξ x) -
        f_tilde x * ((1 - η x) * ξ x)) = 0 := by
      let Ω : Opens (EuclideanSpace ℝ (Fin N)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
      let θ := fun x ↦ (1 - η x) * ξ x
      have hθs : tsupport θ ⊆ Ω := by
        intro z hz; by_contra h0
        simp only [Ω, Opens.coe_mk, Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at h0
        subst h0
        exact absurd hz (notMem_tsupport_iff_eventuallyEq.mpr
          ((hη_one 0 (by simp)).mono fun y hy ↦ by dsimp only at hy ⊢; simp [θ, hy]))
      let φ : 𝓓(Ω, ℝ) := ⟨θ, h2, h2c, hθs⟩
      have hut_cd : ContDiffOn ℝ 2 u_tilde Ω := (hχ_cd.of_le (by simp)).contDiffOn.mul hu_cd
      have hgreen := hut_cd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
      simp only [φ, smul_eq_mul, TestFunction.coe_mk] at hgreen
      have hI1 := integrable_mul_of_loc hu_t_int.locallyIntegrable
        (h2.of_le (by simp)).continuous_laplacian.neg h2c.laplacian.neg
      have hI2 := integrable_mul_of_loc hu_t_int.locallyIntegrable h2.continuous h2c
      have hI3 := integrable_mul_of_loc hf_t_int.locallyIntegrable h2.continuous h2c
      have hΔu_eq : ∀ᵐ x ∂volume, θ x * Δ u_tilde x = θ x * u_tilde x - f_tilde x * θ x := by
        filter_upwards [ae_ne_zero hN] with x hx
        have hleib := ((hχ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt
          (x := x)).laplacian_fun_mul (hu_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
        have hut_eq : u_tilde = fun y ↦ χ y * u y := rfl
        rw [hut_eq, hleib]
        have hpde := h_pde x hx
        simp only [f_tilde, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        dsimp only [θ, Pi.sub_apply, Pi.one_apply]
        rw [← hpde]; ring
      have hIΔu : Integrable (fun x ↦ θ x * Δ u_tilde x) volume := by
        refine (hI2.sub hI3).congr (hΔu_eq.mono fun x hx ↦ ?_)
        dsimp at hx ⊢; linarith
      have hsplit : ∫ x, (u_tilde x * (-Δ θ x + θ x) - f_tilde x * θ x) =
          -(∫ x, Δ θ x * u_tilde x) + ∫ x, (u_tilde x * θ x - f_tilde x * θ x) := by
        have hi1 : Integrable (fun x ↦ u_tilde x * (-Δ θ x)) volume := hI1
        have hi2 : Integrable (fun x ↦ u_tilde x * θ x - f_tilde x * θ x) volume := hI2.sub hI3
        rw [show (fun x ↦ u_tilde x * (-Δ θ x + θ x) - f_tilde x * θ x) =
            fun x ↦ u_tilde x * (-Δ θ x) + (u_tilde x * θ x - f_tilde x * θ x) from
            funext fun x ↦ by ring, integral_add hi1 hi2]
        congr 1; rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [hsplit, hgreen, integral_congr_ae hΔu_eq]
      have : ∫ x, (θ x * u_tilde x - f_tilde x * θ x) = ∫ x, (u_tilde x * θ x - f_tilde x * θ x) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [this]; linarith
    have hi1 : Integrable (fun x ↦ u_tilde x * (-Δ (fun z ↦ η z * ξ z) x + η x * ξ x) -
        f_tilde x * (η x * ξ x)) volume :=
      ((integrable_mul_of_loc hu_t_int.locallyIntegrable
        ((h1.of_le (by simp)).continuous_laplacian.neg.add h1.continuous)
        (h1c.laplacian.neg.add h1c)).sub
        (integrable_mul_of_loc hf_t_int.locallyIntegrable h1.continuous h1c)).congr
        (ae_of_all _ fun x ↦ by dsimp)
    have hi2 : Integrable (fun x ↦ u_tilde x * (-Δ (fun z ↦ (1 - η z) * ξ z) x + (1 - η x) * ξ x) -
        f_tilde x * ((1 - η x) * ξ x)) volume :=
      ((integrable_mul_of_loc hu_t_int.locallyIntegrable
        ((h2.of_le (by simp)).continuous_laplacian.neg.add h2.continuous)
        (h2c.laplacian.neg.add h2c)).sub
        (integrable_mul_of_loc hf_t_int.locallyIntegrable h2.continuous h2c)).congr
        (ae_of_all _ fun x ↦ by dsimp)
    have hsum_int : (fun x ↦ u_tilde x * (-Δ ξ x + ξ x) - f_tilde x * ξ x) =
        fun x ↦ (u_tilde x * (-Δ (fun z ↦ η z * ξ z) x + η x * ξ x) - f_tilde x * (η x * ξ x)) +
          (u_tilde x * (-Δ (fun z ↦ (1 - η z) * ξ z) x + (1 - η x) * ξ x) -
            f_tilde x * ((1 - η x) * ξ x)) := funext fun x ↦ by
      have hξ_sum : ξ = fun z ↦ η z * ξ z + (1 - η z) * ξ z := funext fun z ↦ by ring
      have hΔ_sum : Δ ξ x = Δ (fun z ↦ η z * ξ z) x + Δ (fun z ↦ (1 - η z) * ξ z) x := by
        conv_lhs => rw [hξ_sum]
        exact (h1.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt.laplacian_add
          ((h2.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt)
      rw [hΔ_sum]; ring
    rw [hsum_int, integral_add hi1 hi2, hpiece1, hpiece2, add_zero]
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    u_tilde x - (greenPotential f_tilde x + c₀ * greenKernel x -
      ∑ i : Fin N, b i * partialGreenKernel N i x)
  obtain ⟨_, hpot_int, _, _⟩ := greenPotential_integrable_of_integrable hf_t_int
  have hw_int : Integrable w volume :=
    hu_t_int.sub ((hpot_int.add (integrable_greenKernel.const_mul c₀)).sub
      (integrable_finsetSum Finset.univ fun i _ ↦ (integrable_partialGreenKernel hN i).const_mul _))
  have hw_zero : w =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integrable_of_integral_mul_neg_laplacian_add_eq_zero (by omega) hw_int
      fun ξ hξ hξc ↦ ?_
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -Δ ξ x + ξ x
    have hξ2 : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
    have hg_cd : ContDiff ℝ 1 g := (hξ.laplacian (by simp)).neg.add (hξ.of_le (by simp))
    have hg_supp : HasCompactSupport g := hξc.laplacian.neg.add hξc
    have hint_u := integrable_mul_of_loc hu_t_int.locallyIntegrable hg_cd.continuous hg_supp
    have hint_pot := integrable_mul_of_loc hpot_int.locallyIntegrable hg_cd.continuous hg_supp
    have hint_ker := integrable_mul_of_loc
      (integrable_greenKernel (N := N) |>.const_mul c₀).locallyIntegrable hg_cd.continuous hg_supp
    have hint_part : ∀ i : Fin N,
        Integrable (fun x ↦ b i * partialGreenKernel N i x * g x) volume := fun i ↦
      integrable_mul_of_loc ((integrable_partialGreenKernel hN i).const_mul _).locallyIntegrable
        hg_cd.continuous hg_supp
    have h1 : ∫ x, u_tilde x * g x =
        (∫ x, f_tilde x * ξ x) + c₀ * ξ 0 + ∑ i : Fin N, b i * fderiv ℝ ξ 0 (e i) := by
      have hfξ := integrable_mul_of_loc hf_t_int.locallyIntegrable hξ.continuous hξc
      have := hdist_t ξ hξ hξc
      rw [integral_sub hint_u hfξ] at this
      dsimp only [g] at this ⊢; linarith
    have h2 : ∫ x, greenPotential f_tilde x * g x = ∫ x, f_tilde x * ξ x := by
      refine integral_greenPotential_mul_neg_laplacian_add_of_split
        (f₁ := f_tilde) (f₂ := 0) (M := 0)
        (fun _ ↦ by simp) hf_t_int aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp)
        hξ2 hξc
    have h3 : ∫ x, (c₀ * greenKernel x) * g x = c₀ * ξ 0 := by
      rw [show (fun x ↦ (c₀ * greenKernel x) * g x) = fun x ↦ c₀ * (greenKernel x * g x) from
        funext fun x ↦ by ring, integral_const_mul,
        integral_greenKernel_mul_neg_laplacian_add hξ2 hξc]
    have h4 : ∀ i : Fin N, ∫ x, (b i * partialGreenKernel N i x) * g x =
        - (b i * fderiv ℝ ξ 0 (e i)) := fun i ↦ by
      rw [show (fun x ↦ (b i * partialGreenKernel N i x) * g x) =
          fun x ↦ b i * (partialGreenKernel N i x * g x) from funext fun x ↦ by ring,
        integral_const_mul, integral_partialGreenKernel_mul hN i hg_cd hg_supp]
      have hge : (fun x ↦ greenKernel x * fderiv ℝ g x (e i)) =
          fun x ↦ greenKernel x * (-Δ (fun z ↦ fderiv ℝ ξ z (e i)) x + fderiv ℝ ξ x (e i)) := by
        funext x; congr 1
        have hlap_cd : ContDiff ℝ 1 (Δ ξ) := hξ.laplacian (by simp)
        have hd1 := hlap_cd.differentiable one_ne_zero x
        have hd2 := hξ.differentiable (by simp) x
        have hfd : fderiv ℝ g x (e i) =
            -(fderiv ℝ (Δ ξ) x (e i)) + fderiv ℝ ξ x (e i) := by
          have this : fderiv ℝ g x = -(fderiv ℝ (Δ ξ) x) + fderiv ℝ ξ x :=
            ((hd1.hasFDerivAt.neg).add hd2.hasFDerivAt).fderiv
          rw [this]; simp
        rw [hfd, fderiv_laplacian_apply hξ x (e i)]
      rw [hge, integral_greenKernel_mul_neg_laplacian_add
        (((hξ.of_le (by simp : (3 : WithTop ℕ∞) ≤ _)).fderiv_right (by norm_num)).clm_apply
          contDiff_const) (hξc.fderiv_apply (𝕜 := ℝ) (e i))]; ring
    have heq_w : ∫ x, w x * g x = (∫ x, u_tilde x * g x) -
        ((∫ x, greenPotential f_tilde x * g x) + (∫ x, c₀ * greenKernel x * g x) -
          ∑ i : Fin N, ∫ x, (b i * partialGreenKernel N i x) * g x) := by
      have hint_sum : Integrable (fun x ↦ (∑ i : Fin N, b i * partialGreenKernel N i x) * g x)
          volume := by
        rw [show (fun x ↦ (∑ i : Fin N, b i * partialGreenKernel N i x) * g x) =
            fun x ↦ ∑ i : Fin N, (b i * partialGreenKernel N i x) * g x from
            funext fun x ↦ Finset.sum_mul _ _ _]
        exact integrable_finsetSum Finset.univ fun i _ ↦ hint_part i
      have hint_pk : Integrable (fun x ↦ greenPotential f_tilde x * g x +
          c₀ * greenKernel x * g x) volume := hint_pot.add hint_ker
      calc ∫ x, w x * g x
          = ∫ x, (u_tilde x * g x - (greenPotential f_tilde x * g x +
              (c₀ * greenKernel x) * g x -
              (∑ i : Fin N, b i * partialGreenKernel N i x) * g x)) :=
            integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [w]; ring)
        _ = (∫ x, u_tilde x * g x) - ∫ x, (greenPotential f_tilde x * g x +
              (c₀ * greenKernel x) * g x -
              (∑ i : Fin N, b i * partialGreenKernel N i x) * g x) :=
            integral_sub hint_u (hint_pk.sub hint_sum)
        _ = (∫ x, u_tilde x * g x) - ((∫ x, greenPotential f_tilde x * g x +
              (c₀ * greenKernel x) * g x) -
              ∫ x, (∑ i : Fin N, b i * partialGreenKernel N i x) * g x) := by
            rw [integral_sub hint_pk hint_sum]
        _ = (∫ x, u_tilde x * g x) - ((∫ x, greenPotential f_tilde x * g x) +
              (∫ x, c₀ * greenKernel x * g x) -
              ∑ i : Fin N, ∫ x, (b i * partialGreenKernel N i x) * g x) := by
            rw [integral_add hint_pot hint_ker,
              show (fun x ↦ (∑ i : Fin N, b i * partialGreenKernel N i x) * g x) =
                fun x ↦ ∑ i : Fin N, (b i * partialGreenKernel N i x) * g x from
                funext fun x ↦ Finset.sum_mul _ _ _,
              integral_finsetSum Finset.univ fun i _ ↦ hint_part i]
    rw [heq_w, h1, h2, h3]
    simp_rw [h4, Finset.sum_neg_distrib, sub_neg_eq_add]; ring
  exact ⟨hu_t_int, hf_t_int, hw_zero.mono fun _ hx ↦ sub_eq_zero.mp hx⟩

end KernelDerivativeHelpers

section LocalRegularityHelpers

/-! ### 2. Local Regularity and Near-Zero Pole Helpers -/

/-- Upgrading an `a.e.` Green-potential representation `u =ᵐ[volume] 𝔾[f] + k Γ₀` to pointwise
equality everywhere on `ℝ^N \ {0}` when both `u` and `𝔾[f]` are continuous on `ℝ^N \ {0}`. -/
theorem eqOn_greenPotential_add_const_mul_greenKernel_of_continuousOn {N : ℕ}
    {u f : EuclideanSpace ℝ (Fin N) → ℝ} {k : ℝ}
    (hu_ae : u =ᵐ[volume] fun x ↦ greenPotential f x + k * greenKernel x)
    (hu_cont : ContinuousOn u ({0}ᶜ)) (hf_cont : ContinuousOn (greenPotential f) ({0}ᶜ)) :
    ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u x = greenPotential f x + k * greenKernel x := by
  have hker_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ k * greenKernel x) ({0}ᶜ) :=
    continuousOn_const.mul contDiffOn_greenKernel.continuousOn
  exact fun x hx ↦ Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' isOpen_compl_singleton.measurableSet).mpr (hu_ae.mono fun _ hy _ ↦ hy))
    isOpen_compl_singleton hu_cont (hf_cont.add hker_cont) hx

/-- If `f ∈ L¹_loc(ℝ^N)` is bounded outside a ball and satisfies `|f(y)| ≤ C (1 + ‖y‖^{-γ})` on
`ball 0 r₀` with `0 ≤ γ < N`, then `‖x‖^{N - 2} 𝔾[f](x) → 0` as `x → 0`, `x ≠ 0`. -/
theorem tendsto_norm_rpow_mul_greenPotential_zero_of_le_norm_rpow {N : ℕ} (hN : 3 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    {r₀ C γ : ℝ} (hr₀ : 0 < r₀) (hγ0 : 0 ≤ γ) (hγ : γ < N)
    (hf_near : ∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r₀),
      |f y| ≤ C * (1 + ‖y‖ ^ (-γ))) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ ((N : ℝ) - 2) * greenPotential f x)
      (𝓝[≠] 0) (𝓝 0) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  obtain ⟨R, M, hM_far⟩ := hf_far
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have ht_ball : Tendsto (fun n : ℕ ↦
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) (r₀ / ((n : ℝ) + 1)), |f y|) atTop (𝓝 0) := by
    have hint0 : IntegrableOn (fun y ↦ |f y|) (ball 0 r₀) volume :=
      ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 r₀)).mono_set
        ball_subset_closedBall).norm
    have h_eq : ∀ n : ℕ, ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) (r₀ / ((n : ℝ) + 1)), |f y| =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) r₀,
          (ball (0 : EuclideanSpace ℝ (Fin N)) (r₀ / ((n : ℝ) + 1))).indicator (fun y ↦ |f y|) y :=
      fun n ↦ by
        rw [setIntegral_indicator measurableSet_ball,
          Set.inter_eq_right.mpr (ball_subset_ball (div_le_self hr₀.le (by linarith)))]
    simp_rw [h_eq]
    rw [← integral_zero (EuclideanSpace ℝ (Fin N)) ℝ (μ := volume.restrict (ball 0 r₀))]
    refine tendsto_integral_of_dominated_convergence (bound := fun y ↦ |f y|)
      (fun n ↦ hint0.aestronglyMeasurable.indicator measurableSet_ball) hint0
      (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) y)]
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (r₀ / ((n : ℝ) + 1)) <;> simp [hy]
    · filter_upwards [ae_restrict_of_ae (ae_ne_zero hN)] with y hy
      have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (r₀ / ‖y‖)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
      have hnot : y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) (r₀ / ((n : ℝ) + 1)) := by
        rw [mem_ball_zero_iff, not_lt, div_le_iff₀ (by positivity)]
        have : r₀ / ‖y‖ < (n : ℝ) + 1 :=
          lt_of_lt_of_le hn₀ (by exact_mod_cast Nat.le_succ_of_le hn)
        calc r₀ = ‖y‖ * (r₀ / ‖y‖) := by field_simp [hy0.ne']
          _ ≤ ‖y‖ * ((n : ℝ) + 1) := (mul_lt_mul_of_pos_left this hy0).le
      simp [hnot]
  let c₁ : ℝ := (2 : ℝ) ^ ((N : ℝ) - 2) * newtonianConst N
  have hc₁ : 0 < c₁ := by dsimp [c₁]; have := newtonianConst_pos hN; positivity
  obtain ⟨nδ, hnδ⟩ := (Metric.tendsto_atTop.mp ht_ball) (ε / (4 * c₁)) (by positivity)
  let δ : ℝ := r₀ / ((nδ : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ r₀ := div_le_self hr₀.le (by linarith)
  have hint_δ : c₁ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) δ, |f y| < ε / 4 := by
    have h1 := hnδ nδ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦
      abs_nonneg _)] at h1
    calc c₁ * ∫ y in ball 0 δ, |f y| < c₁ * (ε / (4 * c₁)) := mul_lt_mul_of_pos_left h1 hc₁
      _ = ε / 4 := by field_simp [hc₁.ne']
  let C_b : ℝ := newtonianConst N *
    ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / 2 +
      volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
  let R₀ : ℝ := max R (max δ 1)
  let M_far : ℝ := newtonianConst N * (δ / 2) ^ (2 - (N : ℝ)) *
      (∫ y in closedBall 0 R₀, |f y|) + max M 0
  have hM_far_nn : 0 ≤ M_far :=
    add_nonneg (mul_nonneg (mul_nonneg (newtonianConst_pos hN).le
      (Real.rpow_nonneg (half_pos hδ).le _)) (setIntegral_nonneg measurableSet_closedBall
      fun _ _ ↦ abs_nonneg _)) (le_max_right _ _)
  let M_mid : ℝ := 4 * (max C 0) * C_b * ((2 : ℝ) ^ γ + r₀ ^ γ)
  have hC_b_nn : 0 ≤ C_b := mul_nonneg (newtonianConst_pos hN).le (by positivity)
  have hM_mid_nn : 0 ≤ M_mid := mul_nonneg (by positivity)
    (add_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hr₀.le _))
  let η : ℝ := min (δ / 2) (min ((ε / (4 * (M_far + 1))) ^ ((1 : ℝ) / ((N : ℝ) - 2)))
    (min 1 ((ε / (4 * (M_mid + 1))) ^ ((1 : ℝ) / ((N : ℝ) - γ)))))
  have hη : 0 < η := by
    have : 0 < (N : ℝ) - 2 := by linarith
    have : 0 < (N : ℝ) - γ := by linarith
    positivity
  refine ⟨η, hη, fun x hx_ne hx_lt ↦ ?_⟩
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx_ne
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx_norm : ‖x‖ < η := by simpa [dist_zero_right] using hx_lt
  have hx_δ2 : ‖x‖ < δ / 2 := hx_norm.trans_le (min_le_left _ _)
  have hx_1 : ‖x‖ < 1 := hx_norm.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h2x_δ : 2 * ‖x‖ < δ := by linarith
  have h_mid_term : M_mid * ‖x‖ ^ ((N : ℝ) - γ) < ε / 4 := by
    have h1 : ‖x‖ < (ε / (4 * (M_mid + 1))) ^ ((1 : ℝ) / ((N : ℝ) - γ)) :=
      hx_norm.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpow : ‖x‖ ^ ((N : ℝ) - γ) < ε / (4 * (M_mid + 1)) := by
      calc ‖x‖ ^ ((N : ℝ) - γ) < ((ε / (4 * (M_mid + 1))) ^ ((1 : ℝ) / ((N : ℝ) - γ))) ^
            ((N : ℝ) - γ) := Real.rpow_lt_rpow hx_pos.le h1 (by linarith)
        _ = ε / (4 * (M_mid + 1)) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    calc M_mid * ‖x‖ ^ ((N : ℝ) - γ) ≤ (M_mid + 1) * ‖x‖ ^ ((N : ℝ) - γ) := by
          gcongr; linarith
      _ < (M_mid + 1) * (ε / (4 * (M_mid + 1))) := mul_lt_mul_of_pos_left hpow (by positivity)
      _ = ε / 4 := by field_simp [(by linarith : M_mid + 1 ≠ 0)]
  have h_far_term : M_far * ‖x‖ ^ ((N : ℝ) - 2) < ε / 4 := by
    have h1 : ‖x‖ < (ε / (4 * (M_far + 1))) ^ ((1 : ℝ) / ((N : ℝ) - 2)) :=
      hx_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpow : ‖x‖ ^ ((N : ℝ) - 2) < ε / (4 * (M_far + 1)) := by
      calc ‖x‖ ^ ((N : ℝ) - 2) < ((ε / (4 * (M_far + 1))) ^ ((1 : ℝ) / ((N : ℝ) - 2))) ^
            ((N : ℝ) - 2) := Real.rpow_lt_rpow hx_pos.le h1 (by linarith)
        _ = ε / (4 * (M_far + 1)) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    calc M_far * ‖x‖ ^ ((N : ℝ) - 2) ≤ (M_far + 1) * ‖x‖ ^ ((N : ℝ) - 2) := by
          gcongr; linarith
      _ < (M_far + 1) * (ε / (4 * (M_far + 1))) := mul_lt_mul_of_pos_left hpow (by positivity)
      _ = ε / 4 := by field_simp [(by linarith : M_far + 1 ≠ 0)]
  have hf_int_x : IsGreenIntegrableAt f x := by
    refine isGreenIntegrableAt_of_locallyIntegrable_bdd_far hN hf_loc ⟨R, M, hM_far⟩
      (U := ball 0 (δ / 2) \ {0}) (fun z hz ↦ ?_) ⟨mem_ball_zero_iff.mpr hx_δ2, hx0⟩
    have hz0 : z ≠ 0 := hz.2
    have hzr : ‖z‖ < δ / 2 := mem_ball_zero_iff.mp hz.1
    refine ⟨‖z‖ / 2, half_pos (norm_pos_iff.mpr hz0),
      (max C 0) * (1 + (‖z‖ / 2) ^ (-γ)), ?_⟩
    have hsub : ball z (‖z‖ / 2) ⊆ ball 0 r₀ := fun y hy ↦ by
      rw [mem_ball_zero_iff]
      have htri := norm_add_le (y - z) z; rw [sub_add_cancel] at htri
      have hyz : ‖y - z‖ < ‖z‖ / 2 := mem_ball_iff_norm.mp hy
      linarith
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf_near,
      ae_restrict_mem measurableSet_ball] with y hyf hyb
    have hy_gt : ‖z‖ / 2 < ‖y‖ := by
      have htri := norm_add_le (z - y) y; rw [sub_add_cancel, norm_sub_rev] at htri
      have hyz : ‖y - z‖ < ‖z‖ / 2 := mem_ball_iff_norm.mp hyb
      linarith
    have hrp : ‖y‖ ^ (-γ) ≤ (‖z‖ / 2) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (half_pos (norm_pos_iff.mpr hz0)) hy_gt.le (neg_nonpos.mpr hγ0)
    exact hyf.trans (mul_le_mul (le_max_left _ _) (by linarith) (by positivity) (le_max_right _ _))
  rw [isGreenIntegrableAt_iff] at hf_int_x
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (‖x‖ / 2)
  let S₂ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (2 * ‖x‖) \ ball 0 (‖x‖ / 2)
  let S₃ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 δ \ ball 0 (2 * ‖x‖)
  let S₄ : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R₀ \ ball 0 δ
  let S₅ : Set (EuclideanSpace ℝ (Fin N)) := (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀)ᶜ
  have hS₁_m : MeasurableSet S₁ := measurableSet_ball
  have hS₂_m : MeasurableSet S₂ := measurableSet_ball.diff measurableSet_ball
  have hS₃_m : MeasurableSet S₃ := measurableSet_ball.diff measurableSet_ball
  have hS₄_m : MeasurableSet S₄ := measurableSet_closedBall.diff measurableSet_ball
  have hS₅_m : MeasurableSet S₅ := measurableSet_closedBall.compl
  have hI_split : ∫ y, |greenKernel (x - y) * f y| =
      (∫ y in S₁, |greenKernel (x - y) * f y|) +
      (∫ y in S₂, |greenKernel (x - y) * f y|) +
      (∫ y in S₃, |greenKernel (x - y) * f y|) +
      (∫ y in S₄, |greenKernel (x - y) * f y|) +
      (∫ y in S₅, |greenKernel (x - y) * f y|) := by
    have h12 : S₁ ∪ S₂ = ball 0 (2 * ‖x‖) :=
      Set.union_sdiff_cancel (ball_subset_ball (by linarith))
    have h123 : ball 0 (2 * ‖x‖) ∪ S₃ = ball 0 δ :=
      Set.union_sdiff_cancel (ball_subset_ball h2x_δ.le)
    have h45 : S₄ ∪ S₅ = (ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ := by
      ext y; simp only [S₄, S₅, mem_union, Set.mem_sdiff, mem_compl_iff]
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀
      · simp [hy]
      · have hyδ : y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) δ := fun h ↦ hy
          (closedBall_subset_closedBall (le_trans (le_max_left δ 1) (le_max_right R _))
            (ball_subset_closedBall h))
        simp [hy, hyδ]
    have h12_d : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
    have h123_d : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [h12]; exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
    have h45_d : Disjoint S₄ S₅ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
    have htot_d : Disjoint (ball (0 : EuclideanSpace ℝ (Fin N)) δ) (ball 0 δ)ᶜ :=
      disjoint_compl_right
    rw [← setIntegral_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) δ),
      setIntegral_union htot_d measurableSet_ball.compl
        hf_int_x.abs.integrableOn hf_int_x.abs.integrableOn,
      ← h45, setIntegral_union h45_d hS₅_m hf_int_x.abs.integrableOn hf_int_x.abs.integrableOn,
      ← h123, ← h12,
      setIntegral_union h123_d hS₃_m hf_int_x.abs.integrableOn hf_int_x.abs.integrableOn,
      setIntegral_union h12_d hS₂_m hf_int_x.abs.integrableOn hf_int_x.abs.integrableOn]
    ring
  have hP₁ : ‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₁, |greenKernel (x - y) * f y| < ε / 4 := by
    have hpt : ∀ y ∈ S₁,
        ‖x‖ ^ ((N : ℝ) - 2) * |greenKernel (x - y) * f y| ≤ c₁ * |f y| := fun y hy ↦ by
      have hy_lt : ‖y‖ < ‖x‖ / 2 := mem_ball_zero_iff.mp hy
      have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
      have hk : greenKernel (x - y) ≤ newtonianConst N * (‖x‖ / 2) ^ (2 - (N : ℝ)) := by
        refine (greenKernel_le_newtonianKernel hN (x - y)).trans ?_
        rw [newtonianKernel_eq_newtonianConst_mul]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hxy
          (by linarith)) (newtonianConst_pos hN).le
      rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc ‖x‖ ^ ((N : ℝ) - 2) * greenKernel (x - y)
          ≤ ‖x‖ ^ ((N : ℝ) - 2) * (newtonianConst N * (‖x‖ / 2) ^ (2 - (N : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ ((N : ℝ) - 2) * newtonianConst N *
              (‖x‖ ^ ((N : ℝ) - 2) * ‖x‖ ^ (2 - (N : ℝ))) := by
            have h2p : (2⁻¹ : ℝ) ^ (2 - (N : ℝ)) = (2 : ℝ) ^ ((N : ℝ) - 2) := by
              rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]; congr 1; ring
            rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num), h2p]; ring
        _ = c₁ := by
            rw [← Real.rpow_add hx_pos, show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring,
              Real.rpow_zero, mul_one]
    have h1 : ‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₁, |greenKernel (x - y) * f y| ≤
        c₁ * ∫ y in S₁, |f y| := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact setIntegral_mono_on (hf_int_x.abs.integrableOn.const_mul _)
        (((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 δ)).mono_set
          ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)).norm.const_mul c₁)
        hS₁_m hpt
    have h2 : ∫ y in S₁, |f y| ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) δ, |f y| :=
      setIntegral_mono_set ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 δ)).mono_set
        ball_subset_closedBall).norm (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (ball_subset_ball (by linarith)))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hc₁.le)).trans_lt hint_δ
  have hP₂ : ‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₂, |greenKernel (x - y) * f y| < ε / 4 := by
    have hsub : S₂ ⊆ ball 0 r₀ := fun y hy ↦ ball_subset_ball (h2x_δ.le.trans hδ_le) hy.1
    have h_ae : ∀ᵐ y ∂volume.restrict S₂,
        |greenKernel (x - y) * f y| ≤
          ((max C 0) * ((2 : ℝ) ^ γ + r₀ ^ γ) * ‖x‖ ^ (-γ)) * greenKernel (x - y) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf_near,
        ae_restrict_mem hS₂_m] with y hyf hy2
      have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by simpa [S₂, mem_ball_zero_iff, not_lt] using hy2.2
      have hy_lt : ‖y‖ < r₀ := mem_ball_zero_iff.mp (hsub hy2)
      have hpow_y : ‖y‖ ^ (-γ) ≤ (‖x‖ / 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hy_ge (neg_nonpos.mpr hγ0)
      have hpow_x : (1 : ℝ) + (‖x‖ / 2) ^ (-γ) ≤ ((2 : ℝ) ^ γ + r₀ ^ γ) * ‖x‖ ^ (-γ) := by
        have h1 : (‖x‖ / 2) ^ (-γ) = (2 : ℝ) ^ γ * ‖x‖ ^ (-γ) := by
          have h2p : (2⁻¹ : ℝ) ^ (-γ) = (2 : ℝ) ^ γ := by
            rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]; congr 1; ring
          rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num), h2p, mul_comm]
        have h2 : (1 : ℝ) = ‖x‖ ^ γ * ‖x‖ ^ (-γ) := by
          rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
        have h3 : ‖x‖ ^ γ ≤ r₀ ^ γ :=
          Real.rpow_le_rpow hx_pos.le (hx_δ2.le.trans (by linarith)) hγ0
        rw [h1]; conv_lhs => rw [h2]
        nlinarith [Real.rpow_nonneg hx_pos.le (-γ)]
      have hfy : |f y| ≤ (max C 0) * ((2 : ℝ) ^ γ + r₀ ^ γ) * ‖x‖ ^ (-γ) := by
        refine hyf.trans ?_
        rw [mul_assoc (max C 0)]
        exact mul_le_mul (le_max_left C 0) ((add_le_add_right hpow_y 1).trans hpow_x)
          (by positivity) (le_max_right C 0)
      rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _), mul_comm (greenKernel _)]
      exact mul_le_mul_of_nonneg_right hfy (greenKernel_nonneg _)
    have hint_rhs : IntegrableOn (fun y ↦ greenKernel (x - y)) S₂ volume :=
      (integrable_greenKernel.comp_sub_left x).integrableOn
    have h1 : ∫ y in S₂, |greenKernel (x - y) * f y| ≤
        ((max C 0) * ((2 : ℝ) ^ γ + r₀ ^ γ) * ‖x‖ ^ (-γ)) * ∫ y in S₂, greenKernel (x - y) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_ae_restrict hf_int_x.abs.integrableOn (hint_rhs.const_mul _) h_ae
    have h2 : ∫ y in S₂, greenKernel (x - y) ≤ C_b * (2 * ‖x‖) ^ 2 := by
      have h3 : ∫ y in S₂, greenKernel (x - y) ≤ ∫ y in ball 0 (2 * ‖x‖), greenKernel (y - x) := by
        calc ∫ y in S₂, greenKernel (x - y)
            ≤ ∫ y in ball 0 (2 * ‖x‖), greenKernel (x - y) :=
              setIntegral_mono_set (integrable_greenKernel.comp_sub_left x).integrableOn
                (ae_of_all _ fun _ ↦ greenKernel_nonneg _)
                (Eventually.of_forall fun _ h ↦ h.1)
          _ = ∫ y in ball 0 (2 * ‖x‖), greenKernel (y - x) :=
              setIntegral_congr_fun measurableSet_ball fun y _ ↦ greenKernel_sub_comm x y
      exact h3.trans (integral_ball_greenKernel_sub_le hN (by positivity) x)
    have h3 : ‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₂, |greenKernel (x - y) * f y| ≤
        M_mid * ‖x‖ ^ ((N : ℝ) - γ) := by
      have hpow : ‖x‖ ^ ((N : ℝ) - 2) * (‖x‖ ^ (-γ) * (2 * ‖x‖) ^ 2) = 4 * ‖x‖ ^ ((N : ℝ) - γ) := by
        rw [mul_pow, show (‖x‖ ^ 2 : ℝ) = ‖x‖ ^ (2 : ℝ) by norm_cast]
        calc ‖x‖ ^ ((N : ℝ) - 2) * (‖x‖ ^ (-γ) * (2 ^ 2 * ‖x‖ ^ (2 : ℝ)))
            = 4 * (‖x‖ ^ ((N : ℝ) - 2) * ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-γ)) := by ring
          _ = 4 * (‖x‖ ^ ((N : ℝ) - 2 + 2 + -γ)) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          _ = 4 * ‖x‖ ^ ((N : ℝ) - γ) := by congr 2; ring
      calc ‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₂, |greenKernel (x - y) * f y|
          ≤ ‖x‖ ^ ((N : ℝ) - 2) *
              (((max C 0) * ((2 : ℝ) ^ γ + r₀ ^ γ) * ‖x‖ ^ (-γ)) * (C_b * (2 * ‖x‖) ^ 2)) := by
            gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (max C 0) * C_b * ((2 : ℝ) ^ γ + r₀ ^ γ) *
              (‖x‖ ^ ((N : ℝ) - 2) * (‖x‖ ^ (-γ) * (2 * ‖x‖) ^ 2)) := by ring
        _ = M_mid * ‖x‖ ^ ((N : ℝ) - γ) := by rw [hpow]; dsimp [M_mid]; ring
    exact h3.trans_lt h_mid_term
  have hP₃ : ‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₃, |greenKernel (x - y) * f y| < ε / 4 := by
    have hpt : ∀ y ∈ S₃,
        ‖x‖ ^ ((N : ℝ) - 2) * |greenKernel (x - y) * f y| ≤ c₁ * |f y| := fun y hy ↦ by
      have hy_ge : 2 * ‖x‖ ≤ ‖y‖ := by simpa [S₃, mem_ball_zero_iff, not_lt] using hy.2
      have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this
        rw [norm_sub_rev] at this; linarith
      have hy_pos : 0 < ‖y‖ := by linarith
      have hk : greenKernel (x - y) ≤ newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ)) := by
        refine (greenKernel_le_newtonianKernel hN (x - y)).trans ?_
        rw [newtonianKernel_eq_newtonianConst_mul]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy
          (by linarith)) (newtonianConst_pos hN).le
      have hrat : ‖x‖ ^ ((N : ℝ) - 2) * (‖y‖ / 2) ^ (2 - (N : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) - 2) := by
        have hle1 : ‖x‖ / ‖y‖ ≤ 1 := by rw [div_le_one hy_pos]; linarith
        have h2p : (2⁻¹ : ℝ) ^ (2 - (N : ℝ)) = (2 : ℝ) ^ ((N : ℝ) - 2) := by
          rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]; congr 1; ring
        calc ‖x‖ ^ ((N : ℝ) - 2) * (‖y‖ / 2) ^ (2 - (N : ℝ))
            = (2 : ℝ) ^ ((N : ℝ) - 2) * ((‖x‖ / ‖y‖) ^ ((N : ℝ) - 2)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv,
                Real.mul_rpow hx_pos.le (inv_nonneg.mpr hy_pos.le),
                Real.inv_rpow hy_pos.le, ← Real.rpow_neg hy_pos.le,
                Real.mul_rpow hy_pos.le (by norm_num), h2p,
                show -((N : ℝ) - 2) = 2 - (N : ℝ) by ring]; ring
          _ ≤ (2 : ℝ) ^ ((N : ℝ) - 2) * 1 := by
              gcongr; exact Real.rpow_le_one (div_nonneg hx_pos.le hy_pos.le) hle1 (by linarith)
          _ = (2 : ℝ) ^ ((N : ℝ) - 2) := mul_one _
      rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc ‖x‖ ^ ((N : ℝ) - 2) * greenKernel (x - y)
          ≤ ‖x‖ ^ ((N : ℝ) - 2) * (newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ))) := by gcongr
        _ = newtonianConst N * (‖x‖ ^ ((N : ℝ) - 2) * (‖y‖ / 2) ^ (2 - (N : ℝ))) := by ring
        _ ≤ newtonianConst N * (2 : ℝ) ^ ((N : ℝ) - 2) :=
            mul_le_mul_of_nonneg_left hrat (newtonianConst_pos hN).le
        _ = c₁ := by ring
    have h1 : ‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₃, |greenKernel (x - y) * f y| ≤
        c₁ * ∫ y in S₃, |f y| := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact setIntegral_mono_on (hf_int_x.abs.integrableOn.const_mul _)
        (((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 δ)).mono_set
          (Set.sdiff_subset.trans ball_subset_closedBall)).norm.const_mul c₁)
        hS₃_m hpt
    have h2 : ∫ y in S₃, |f y| ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) δ, |f y| :=
      setIntegral_mono_set ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 δ)).mono_set
        ball_subset_closedBall).norm (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall Set.sdiff_subset)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hc₁.le)).trans_lt hint_δ
  have hP₄₅ : ‖x‖ ^ ((N : ℝ) - 2) * ((∫ y in S₄, |greenKernel (x - y) * f y|) +
      ∫ y in S₅, |greenKernel (x - y) * f y|) < ε / 4 := by
    have h4 : ∫ y in S₄, |greenKernel (x - y) * f y| ≤
        newtonianConst N * (δ / 2) ^ (2 - (N : ℝ)) * ∫ y in closedBall 0 R₀, |f y| := by
      have hpt : ∀ y ∈ S₄, |greenKernel (x - y) * f y| ≤
          newtonianConst N * (δ / 2) ^ (2 - (N : ℝ)) * |f y| := fun y hy ↦ by
        have hy_ge : δ ≤ ‖y‖ := by simpa [S₄, mem_ball_zero_iff, not_lt] using hy.2
        have hxy : δ / 2 ≤ ‖x - y‖ := by
          have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this
          rw [norm_sub_rev] at this; linarith
        have hk : greenKernel (x - y) ≤ newtonianConst N * (δ / 2) ^ (2 - (N : ℝ)) := by
          refine (greenKernel_le_newtonianKernel hN (x - y)).trans ?_
          rw [newtonianKernel_eq_newtonianConst_mul]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hδ) hxy
            (by linarith)) (newtonianConst_pos hN).le
        rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _)]
        exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      calc ∫ y in S₄, |greenKernel (x - y) * f y|
          ≤ ∫ y in S₄, newtonianConst N * (δ / 2) ^ (2 - (N : ℝ)) * |f y| :=
            setIntegral_mono_on hf_int_x.abs.integrableOn
              (((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 R₀)).mono_set
                Set.sdiff_subset).norm.const_mul _) hS₄_m hpt
        _ = newtonianConst N * (δ / 2) ^ (2 - (N : ℝ)) * ∫ y in S₄, |f y| := integral_const_mul _ _
        _ ≤ newtonianConst N * (δ / 2) ^ (2 - (N : ℝ)) * ∫ y in closedBall 0 R₀, |f y| := by
            exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
              (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 R₀)).norm
              (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall Set.sdiff_subset))
              (mul_nonneg (newtonianConst_pos hN).le (Real.rpow_nonneg (half_pos hδ).le _))
    have h5 : ∫ y in S₅, |greenKernel (x - y) * f y| ≤ max M 0 := by
      have h_ae : ∀ᵐ y ∂volume.restrict S₅, |greenKernel (x - y) * f y| ≤
          (max M 0) * greenKernel (x - y) := by
        rw [ae_restrict_iff' hS₅_m]
        filter_upwards [hM_far] with y hy hy5
        have hyR : R ≤ ‖y‖ := by
          have : R₀ < ‖y‖ := by simpa [S₅, mem_closedBall_zero_iff, not_le] using hy5
          exact (le_max_left R _).trans this.le
        rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hy hyR).trans (le_max_left _ _)) (greenKernel_nonneg _)
      calc ∫ y in S₅, |greenKernel (x - y) * f y|
          ≤ ∫ y in S₅, (max M 0) * greenKernel (x - y) :=
            setIntegral_mono_ae_restrict hf_int_x.abs.integrableOn
              ((integrable_greenKernel.comp_sub_left x).const_mul _).integrableOn h_ae
        _ = (max M 0) * ∫ y in S₅, greenKernel (x - y) := integral_const_mul _ _
        _ ≤ (max M 0) * ∫ y, greenKernel (x - y) := by
            exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (s := S₅) (integrable_greenKernel.comp_sub_left x)
                (ae_of_all _ fun _ ↦ greenKernel_nonneg _)) (le_max_right _ _)
        _ = max M 0 := by
            rw [integral_sub_left_eq_self (greenKernel (N := N)) volume x, integral_greenKernel,
              mul_one]
    calc ‖x‖ ^ ((N : ℝ) - 2) * ((∫ y in S₄, |greenKernel (x - y) * f y|) +
            ∫ y in S₅, |greenKernel (x - y) * f y|)
        ≤ ‖x‖ ^ ((N : ℝ) - 2) * M_far := by
          gcongr; dsimp [M_far]; linarith
      _ < ε / 4 := by rw [mul_comm]; exact h_far_term
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hpot_le : |greenPotential f x| ≤ ∫ y, |greenKernel (x - y) * f y| := by
    rw [greenPotential_def]; exact abs_integral_le_integral_abs
  calc ‖x‖ ^ ((N : ℝ) - 2) * |greenPotential f x|
      ≤ ‖x‖ ^ ((N : ℝ) - 2) * ∫ y, |greenKernel (x - y) * f y| := by gcongr
    _ = (‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₁, |greenKernel (x - y) * f y|) +
        (‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₂, |greenKernel (x - y) * f y|) +
        (‖x‖ ^ ((N : ℝ) - 2) * ∫ y in S₃, |greenKernel (x - y) * f y|) +
        (‖x‖ ^ ((N : ℝ) - 2) * ((∫ y in S₄, |greenKernel (x - y) * f y|) +
          ∫ y in S₅, |greenKernel (x - y) * f y|)) := by
        rw [hI_split]; ring
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

end LocalRegularityHelpers

end Papers.arxiv_1610_09062
