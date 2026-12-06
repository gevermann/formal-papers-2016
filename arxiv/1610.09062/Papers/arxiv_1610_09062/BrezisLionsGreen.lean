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
public import Papers.arxiv_1610_09062.BrezisLionsDirac
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Brezis–Lions Distributional Dirac Theorem for Punctured Helmholtz Equations

Nonnegativity elimination of dipole coefficients (`b = 0`) and sign constraint (`c₀ ≥ 0`) for
nonnegative solutions `u ≥ 0` of `-Δ u + u = f` on `ℝ^N \ {0}` (`N ≥ 3`) with `u, f ∈ L¹_loc(ℝ^N)`,
yielding `-Δ u + u = f + k δ₀` in `𝓓'(ℝ^N)` with `k ≥ 0`.

## Main declarations

* `brezis_lions_dirac_of_punctured_sol`: Brezis–Lions distributional Dirac theorem for
  `-Δ u + u = f` on `ℝ^N \ {0}` (`N ≥ 3`).

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Theorem 3.1, Brezis–Lions theorem): `brezis_lions_dirac_of_punctured_sol`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open Gradient InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

section BrezisLions

private lemma ae_ne_zero_green {N : ℕ} (hN : 3 ≤ N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_iff.mpr
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, by omega⟩) h⟩
  rw [ae_iff, show {a : EuclideanSpace ℝ (Fin N) | ¬a ≠ 0} = {0} by ext a; simp]
  exact measure_singleton 0

private lemma tendsto_inv_sq_integral_abs_greenPotential {N : ℕ} (hN : 3 ≤ N)
    {f_tilde : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_t_int : Integrable f_tilde volume)
    (hpot_int : Integrable (greenPotential f_tilde) volume) :
    let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    Tendsto (fun n : ℕ ↦
      (r n)⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), |greenPotential f_tilde x|)
      atTop (𝓝 0) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  let C₁ := newtonianConst N * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / 2 +
    volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (newtonianConst_pos hN).le (by positivity)
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have h_fub : ∀ n : ℕ,
      (r n)⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n),
        |greenPotential f_tilde x| ≤
        ∫ y, |f_tilde y| * ((r n)⁻¹ ^ 2 *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), greenKernel (x - y)) := fun n ↦ by
    have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        greenKernel (p.1 - p.2) * |f_tilde p.2|)
        ((volume.restrict (ball 0 (r n))).prod volume) := by
      have hm : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            greenKernel (p.1 - p.2) * |f_tilde p.2|)
          ((volume.restrict (ball 0 (r n))).prod volume) :=
        (measurable_greenKernel.comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
            (hf_t_int.abs.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)
      refine ⟨hm, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
      have hinner : ∀ y : EuclideanSpace ℝ (Fin N),
          (∫⁻ x in ball 0 (r n), ‖greenKernel (x - y) * |f_tilde y|‖ₑ) ≤
            ‖f_tilde y‖ₑ * ∫⁻ z, ‖greenKernel (N := N) z‖ₑ := fun y ↦ by
        calc (∫⁻ x in ball 0 (r n), ‖greenKernel (x - y) * |f_tilde y|‖ₑ)
            ≤ ∫⁻ x, ‖greenKernel (x - y) * |f_tilde y|‖ₑ := setLIntegral_le_lintegral _ _
          _ = ‖f_tilde y‖ₑ * ∫⁻ z, ‖greenKernel (N := N) z‖ₑ := by
              simp_rw [eNorm_mul, show ‖|f_tilde y|‖ₑ = ‖f_tilde y‖ₑ by
                simp [Real.eNorm_eq_ofReal_abs]]
              rw [lintegral_mul_const' _ _ eNorm_ne_top,
                lintegral_sub_right_eq_self (fun z ↦ ‖greenKernel (N := N) z‖ₑ) y, mul_comm]
      refine (lintegral_mono hinner).trans_lt ?_
      rw [lintegral_mul_const'' _ hf_t_int.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top hf_t_int.2 (integrable_greenKernel (N := N)).2
    calc (r n)⁻¹ ^ 2 * ∫ x in ball 0 (r n), |greenPotential f_tilde x|
        ≤ (r n)⁻¹ ^ 2 * ∫ x in ball 0 (r n), ∫ y, greenKernel (x - y) * |f_tilde y| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_on hpot_int.abs.integrableOn hprod.integral_prod_left
            measurableSet_ball fun x _ ↦ ?_
          rw [greenPotential_def]
          calc |∫ y, greenKernel (x - y) * f_tilde y|
              ≤ ∫ y, |greenKernel (x - y) * f_tilde y| := abs_integral_le_integral_abs
            _ = ∫ y, greenKernel (x - y) * |f_tilde y| :=
                integral_congr_ae (ae_of_all _ fun y ↦ by
                  dsimp only; rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _)])
      _ = (r n)⁻¹ ^ 2 * ∫ y, ∫ x in ball 0 (r n), greenKernel (x - y) * |f_tilde y| := by
          rw [integral_integral_swap hprod]
      _ = ∫ y, (r n)⁻¹ ^ 2 * (|f_tilde y| * ∫ x in ball 0 (r n), greenKernel (x - y)) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [integral_mul_const]; ring)
      _ = _ := integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
  have ht_dom : Tendsto (fun n : ℕ ↦ ∫ y, |f_tilde y| * ((r n)⁻¹ ^ 2 *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), greenKernel (x - y))) atTop (𝓝 0) := by
    rw [← integral_zero (EuclideanSpace ℝ (Fin N)) ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (bound := fun y ↦ C₁ * |f_tilde y|)
      (fun n ↦ ?_) (hf_t_int.abs.const_mul C₁) (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · have hm_int : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), greenKernel (x - y)) := by
        have hm_prod : Measurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            greenKernel (p.2 - p.1)) :=
          measurable_greenKernel.comp (measurable_snd.sub measurable_fst)
        exact hm_prod.stronglyMeasurable.integral_prod_right.measurable
      exact (hf_t_int.abs.aestronglyMeasurable).mul
        ((hm_int.const_mul ((r n)⁻¹ ^ 2)).aestronglyMeasurable)
    · have hr : 0 < r n := by dsimp [r]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ greenKernel_nonneg _))),
        mul_comm C₁]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc (r n)⁻¹ ^ 2 * ∫ x in ball 0 (r n), greenKernel (x - y)
          ≤ (r n)⁻¹ ^ 2 * (C₁ * (r n) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (integral_ball_greenKernel_sub_le hN hr.le y) (by positivity)
        _ = C₁ := by field_simp [hr.ne']
    · filter_upwards [ae_ne_zero_green hN] with y hy
      have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let C_y : ℝ := |f_tilde y| * (newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ)) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
      have hCy_nn : 0 ≤ C_y :=
        mul_nonneg (abs_nonneg _) (mul_nonneg
          (mul_nonneg (newtonianConst_pos hN).le (by positivity)) ENNReal.toReal_nonneg)
      have hr_pow : Tendsto (fun n : ℕ ↦ C_y * (r n) ^ (N - 2)) atTop (𝓝 0) := by
        have hr0 : Tendsto r atTop (𝓝 0) := by
          simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [show N - 2 ≠ 0 by omega] using (hr0.pow (N - 2)).const_mul C_y
      refine squeeze_zero_norm' ?_ hr_pow
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / ‖y‖)
      rw [eventually_atTop]
      refine ⟨n₀, fun n hn ↦ ?_⟩
      have hr : 0 < r n := by dsimp [r]; positivity
      have h2r : 2 * r n < ‖y‖ := by
        dsimp [r]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) / ‖y‖ < (n : ℝ) + 2 :=
          lt_of_lt_of_le hn₀ (by exact_mod_cast le_trans hn (by omega))
        calc 2 = ‖y‖ * (2 / ‖y‖) := by field_simp [hy0.ne']
          _ < ‖y‖ * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left this hy0
      have hker_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (r n),
          greenKernel (x - y) ≤ newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ)) := fun x hx ↦ by
        have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
          have h1 := mem_ball_zero_iff.mp hx
          have htri := norm_add_le (y - x) x; simp only [sub_add_cancel] at htri
          rw [norm_sub_rev] at htri; linarith
        refine (greenKernel_le_newtonianKernel hN (x - y)).trans ?_
        rw [newtonianKernel_eq_newtonianConst_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith))
          (newtonianConst_pos hN).le
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      have hvol_r : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (r n)) =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (r n) ^ N := by
        rw [Measure.real_def, Measure.real_def, EuclideanSpace.volume_ball,
          EuclideanSpace.volume_ball]
        simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, ENNReal.toReal_mul,
          ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]; ring
      have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ greenKernel (x - y))
          (ball (0 : EuclideanSpace ℝ (Fin N)) (r n)) volume :=
        (integrable_greenKernel.comp_sub_right y).integrableOn
      have hint2 : IntegrableOn
          (fun _ : EuclideanSpace ℝ (Fin N) ↦ newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ)))
          (ball (0 : EuclideanSpace ℝ (Fin N)) (r n)) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne) (hC := eNorm_ne_top)
      have h_int_bd :
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), greenKernel (x - y) ≤
            ∫ _ in ball (0 : EuclideanSpace ℝ (Fin N)) (r n),
              newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ)) :=
        setIntegral_mono_on hint1 hint2 measurableSet_ball hker_bd
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ greenKernel_nonneg _)))]
      calc |f_tilde y| * ((r n)⁻¹ ^ 2 * ∫ x in ball 0 (r n), greenKernel (x - y))
          ≤ |f_tilde y| * ((r n)⁻¹ ^ 2 * ∫ _ in ball (0 : EuclideanSpace ℝ (Fin N)) (r n),
              newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_int_bd (by positivity)) (abs_nonneg _)
        _ = |f_tilde y| * ((r n)⁻¹ ^ 2 * ((newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ))) *
              (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (r n) ^ N))) := by
            rw [setIntegral_const, smul_eq_mul, hvol_r]; ring
        _ = C_y * (r n) ^ (N - 2) := by
            have hN2 : N = (N - 2) + 2 := by omega
            have hpowN : (r n)⁻¹ ^ 2 * (r n) ^ N = (r n) ^ (N - 2) := by
              calc (r n)⁻¹ ^ 2 * (r n) ^ N
                  = (r n)⁻¹ ^ 2 * ((r n) ^ (N - 2) * (r n) ^ 2) := by
                    rw [← pow_add, ← hN2]
                _ = (r n) ^ (N - 2) * ((r n)⁻¹ * r n) ^ 2 := by ring
                _ = (r n) ^ (N - 2) := by rw [inv_mul_cancel₀ hr.ne', one_pow, mul_one]
            calc |f_tilde y| * ((r n)⁻¹ ^ 2 * (newtonianConst N * (‖y‖ / 2) ^ (2 - (N : ℝ)) *
                    (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (r n) ^ N)))
                = C_y * ((r n)⁻¹ ^ 2 * (r n) ^ N) := by dsimp [C_y]; ring
              _ = C_y * (r n) ^ (N - 2) := by rw [hpowN]
  exact squeeze_zero (fun n ↦ mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _)) h_fub ht_dom

private lemma brezis_lions_dipole_eq_zero {N : ℕ} (hN : 3 ≤ N)
    {c₀ : ℝ} {b : Fin N → ℝ} {f_tilde : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_t_int : Integrable f_tilde volume)
    (hpot_int : Integrable (greenPotential f_tilde) volume)
    (hu_rep : ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
      0 ≤ greenPotential f_tilde x + c₀ * greenKernel x -
        ∑ i : Fin N, b i * partialGreenKernel N i x)
    {c_low : ℝ} (hc_low_pos : 0 < c_low)
    (hc_low : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      x ≠ 0 → c_low * ‖x‖ ^ (2 - (N : ℝ)) ≤ greenKernel x) :
    ∀ i : Fin N, b i = 0 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  let C₁ := newtonianConst N * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / 2 +
    volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (newtonianConst_pos hN).le (by positivity)
  by_contra hnb
  push Not at hnb
  let b_vec : EuclideanSpace ℝ (Fin N) := ∑ i : Fin N, b i • e i
  have hb_ne : b_vec ≠ 0 := by
    intro hb0; apply hnb.choose_spec
    have : b_vec.ofLp hnb.choose = b hnb.choose := by
      simp [b_vec, e, Finset.sum_apply, Pi.single_apply]
    rw [hb0] at this; exact this.symm
  have hgrad_dot : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      ∑ i : Fin N, b i * partialGreenKernel N i x =
        (⟪x, b_vec⟫_ℝ / ‖x‖ ^ 2) * fderiv ℝ (greenKernel (N := N)) x x := fun x hx ↦ by
    have hterm : ∀ i : Fin N, partialGreenKernel N i x =
        (⟪x, e i⟫_ℝ / ‖x‖ ^ 2) * fderiv ℝ (greenKernel (N := N)) x x := fun i ↦ by
      rw [partialGreenKernel_apply_of_ne_zero i hx]; exact fderiv_greenKernel_eq_smul hx (e i)
    simp_rw [hterm]
    have hsum_in : ∑ i : Fin N, b i * (⟪x, e i⟫_ℝ / ‖x‖ ^ 2 *
        fderiv ℝ (greenKernel (N := N)) x x) =
        (⟪x, b_vec⟫_ℝ / ‖x‖ ^ 2) * fderiv ℝ (greenKernel (N := N)) x x := by
      have hlin : ⟪x, b_vec⟫_ℝ = ∑ i : Fin N, b i * ⟪x, e i⟫_ℝ := by
        dsimp [b_vec]; rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]
      rw [hlin, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact hsum_in
  let e_b : EuclideanSpace ℝ (Fin N) := ‖b_vec‖⁻¹ • b_vec
  have heb_norm : ‖e_b‖ = 1 := by simp [e_b, norm_smul, hb_ne]
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) :=
    {x ∈ ball 0 2 | 1 < ‖x‖ ∧ ⟪x, e_b⟫_ℝ < -(1 / 2 : ℝ) * ‖x‖}
  have hS₁_open : IsOpen S₁ :=
    isOpen_ball.inter ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt (continuous_id.inner continuous_const)
        (continuous_const.mul continuous_norm)))
  have hS₁_ne : S₁.Nonempty := by
    refine ⟨-(3 / 2 : ℝ) • e_b, ?_⟩
    have hnorm : ‖-(3 / 2 : ℝ) • e_b‖ = 3 / 2 := by
      rw [norm_smul, heb_norm, mul_one, Real.norm_of_nonpos (by norm_num)]; norm_num
    refine ⟨mem_ball_zero_iff.mpr (by linarith), by linarith, ?_⟩
    rw [inner_smul_left, real_inner_self_eq_norm_mul_norm, heb_norm, hnorm]; norm_num
  have hS₁_vol : 0 < volume.real S₁ :=
    ENNReal.toReal_pos (hS₁_open.measure_pos volume hS₁_ne).ne'
      (measure_ball_lt_top.trans_le' (measure_mono (Set.sep_subset _ _))).ne
  obtain ⟨C_pot, hC_pot_pos, hC_pot⟩ : ∃ C_pot ≥ 0, ∀ r : ℝ, 0 < r →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r), |greenPotential f_tilde x| ≤
        C_pot * r ^ 2 := by
    refine ⟨4 * C₁ * ∫ y, |f_tilde y|, by positivity, fun r hr ↦ ?_⟩
    have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        greenKernel (p.1 - p.2) * |f_tilde p.2|)
        ((volume.restrict (ball 0 (2 * r))).prod volume) := by
      have hm : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            greenKernel (p.1 - p.2) * |f_tilde p.2|)
          ((volume.restrict (ball 0 (2 * r))).prod volume) :=
        (measurable_greenKernel.comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
            (hf_t_int.abs.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)
      refine ⟨hm, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
      have hinner : ∀ y : EuclideanSpace ℝ (Fin N),
          (∫⁻ x in ball 0 (2 * r), ‖greenKernel (x - y) * |f_tilde y|‖ₑ) ≤
            ‖f_tilde y‖ₑ * ∫⁻ z, ‖greenKernel (N := N) z‖ₑ := fun y ↦ by
        calc (∫⁻ x in ball 0 (2 * r), ‖greenKernel (x - y) * |f_tilde y|‖ₑ)
            ≤ ∫⁻ x, ‖greenKernel (x - y) * |f_tilde y|‖ₑ := setLIntegral_le_lintegral _ _
          _ = ‖f_tilde y‖ₑ * ∫⁻ z, ‖greenKernel (N := N) z‖ₑ := by
              simp_rw [eNorm_mul, show ‖|f_tilde y|‖ₑ = ‖f_tilde y‖ₑ by
                simp [Real.eNorm_eq_ofReal_abs]]
              rw [lintegral_mul_const' _ _ eNorm_ne_top,
                lintegral_sub_right_eq_self (fun z ↦ ‖greenKernel (N := N) z‖ₑ) y, mul_comm]
      refine (lintegral_mono hinner).trans_lt ?_
      rw [lintegral_mul_const'' _ hf_t_int.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top hf_t_int.2 (integrable_greenKernel (N := N)).2
    calc ∫ x in ball 0 (2 * r), |greenPotential f_tilde x|
        ≤ ∫ x in ball 0 (2 * r), ∫ y, greenKernel (x - y) * |f_tilde y| := by
          refine setIntegral_mono_on hpot_int.abs.integrableOn
            hprod.integral_prod_left measurableSet_ball fun x _ ↦ ?_
          rw [greenPotential_def]
          calc |∫ y, greenKernel (x - y) * f_tilde y|
              ≤ ∫ y, |greenKernel (x - y) * f_tilde y| := abs_integral_le_integral_abs
            _ = ∫ y, greenKernel (x - y) * |f_tilde y| :=
                integral_congr_ae (ae_of_all _ fun y ↦ by
                  dsimp only; rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _)])
      _ = ∫ y, ∫ x in ball 0 (2 * r), greenKernel (x - y) * |f_tilde y| :=
          integral_integral_swap hprod
      _ = ∫ y, |f_tilde y| * ∫ x in ball 0 (2 * r), greenKernel (x - y) :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [integral_mul_const, mul_comm])
      _ ≤ ∫ y, |f_tilde y| * (C₁ * (2 * r) ^ 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg (abs_nonneg _)
            (setIntegral_nonneg measurableSet_ball fun _ _ ↦ greenKernel_nonneg _))
            (hf_t_int.abs.mul_const _) (ae_of_all _ fun y ↦ ?_)
          exact mul_le_mul_of_nonneg_left (integral_ball_greenKernel_sub_le hN (by positivity) y)
            (abs_nonneg _)
      _ = (4 * C₁ * ∫ y, |f_tilde y|) * r ^ 2 := by
          rw [integral_mul_const]; ring
  have hcontra : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * volume.real S₁) * r ≤
        (C_pot + |c₀| * newtonianConst N *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (2 : ℝ) ^ N) * r ^ 2 :=
    fun r hr hr2 ↦ by
    let S_r : Set (EuclideanSpace ℝ (Fin N)) := (r • ·) '' S₁
    have hSr_sub : S_r ⊆ ball 0 (2 * r) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [mem_ball_zero_iff.mp hz.1]
    have hSr_sub1 : S_r ⊆ closedBall 0 1 := hSr_sub.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))
    have hSr_meas : MeasurableSet S_r := by
      have : S_r = (fun x : EuclideanSpace ℝ (Fin N) ↦ r⁻¹ • x) ⁻¹' S₁ := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; simpa [hr.ne'] using hz
        · intro hx; exact ⟨r⁻¹ • x, hx, smul_inv_smul₀ hr.ne' x⟩
      rw [this]
      exact hS₁_open.measurableSet.preimage (continuous_const_smul _).measurable
    have hSr_vol : volume.real S_r = r ^ N * volume.real S₁ := by
      have h1 : S_r = (fun x : EuclideanSpace ℝ (Fin N) ↦ r⁻¹ • x) ⁻¹' S₁ := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; simpa [hr.ne'] using hz
        · intro hx; exact ⟨r⁻¹ • x, hx, smul_inv_smul₀ hr.ne' x⟩
      have h2 := Measure.integral_comp_smul_of_nonneg volume
        (S₁.indicator (fun _ ↦ (1 : ℝ))) r⁻¹ (hR := inv_nonneg.mpr hr.le)
      rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
        integral_indicator hS₁_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at h2
      have h3 : (fun x ↦ S₁.indicator (fun _ ↦ (1 : ℝ)) (r⁻¹ • x)) =
          S_r.indicator (fun _ ↦ (1 : ℝ)) := by
        funext x; by_cases hx : r⁻¹ • x ∈ S₁
        · have : x ∈ S_r := by rw [h1]; exact hx
          simp [hx, this]
        · have : x ∉ S_r := by rw [h1]; exact hx
          simp [hx, this]
      rw [h3, integral_indicator hSr_meas, setIntegral_const, smul_eq_mul, mul_one] at h2
      exact h2
    have h_lhs_pt : ∀ x ∈ S_r,
        ((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ))) * r ^ (1 - (N : ℝ)) ≤
          ∑ i : Fin N, b i * partialGreenKernel N i x := by
      rintro _ ⟨z, hz, rfl⟩
      have hx_norm_gt : r < ‖r • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith [hz.2.1]
      have hx_norm_lt : ‖r • z‖ < 2 * r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith [mem_ball_zero_iff.mp hz.1]
      have hx_ne : r • z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hinner : ⟪r • z, b_vec⟫_ℝ < -(1 / 2 : ℝ) * ‖r • z‖ * ‖b_vec‖ := by
        have hb_eq : b_vec = ‖b_vec‖ • e_b :=
          (smul_inv_smul₀ (norm_ne_zero_iff.mpr hb_ne) b_vec).symm
        conv_lhs => rw [hb_eq]
        rw [real_inner_smul_right, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le]
        have hmul := mul_pos hr (norm_pos_iff.mpr hb_ne)
        have hlt := mul_lt_mul_of_pos_left hz.2.2 hmul
        linarith
      have hK_low :
          c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * r ^ (2 - (N : ℝ)) ≤ greenKernel (r • z) := by
        have := hc_low (r • z) (hSr_sub1 ⟨z, hz, rfl⟩) hx_ne
        have hpow : (2 * r) ^ (2 - (N : ℝ)) ≤ ‖r • z‖ ^ (2 - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx_ne) hx_norm_lt.le (by linarith)
        calc c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * r ^ (2 - (N : ℝ))
            = c_low * (2 * r) ^ (2 - (N : ℝ)) := by
              rw [Real.mul_rpow zero_le_two hr.le]; ring
          _ ≤ c_low * ‖r • z‖ ^ (2 - (N : ℝ)) := by gcongr
          _ ≤ greenKernel (r • z) := this
      have hfd_self : fderiv ℝ (greenKernel (N := N)) (r • z) (r • z) ≤
          -(N - 2 : ℝ) * greenKernel (r • z) := by
        linarith [fderiv_greenKernel_self_le hN hx_ne]
      rw [hgrad_dot (r • z) hx_ne]
      have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
      have hpos_prod : ((N - 2 : ℝ) / 2 * ‖b_vec‖ / ‖r • z‖) * greenKernel (r • z) ≤
          (⟪r • z, b_vec⟫_ℝ / ‖r • z‖ ^ 2) *
            fderiv ℝ (greenKernel (N := N)) (r • z) (r • z) := by
        have hx_pos : 0 < ‖r • z‖ := norm_pos_iff.mpr hx_ne
        have h1 : (1 / 2 : ℝ) * ‖b_vec‖ / ‖r • z‖ ≤ -(⟪r • z, b_vec⟫_ℝ / ‖r • z‖ ^ 2) := by
          rw [← neg_div, le_div_iff₀ (sq_pos_of_pos hx_pos), div_mul_eq_mul_div,
            div_le_iff₀ hx_pos]
          nlinarith
        have h2 : (N - 2 : ℝ) * greenKernel (r • z) ≤
            -(fderiv ℝ (greenKernel (N := N)) (r • z) (r • z)) := by linarith
        calc ((N - 2 : ℝ) / 2 * ‖b_vec‖ / ‖r • z‖) * greenKernel (r • z)
            = ((1 / 2 : ℝ) * ‖b_vec‖ / ‖r • z‖) * ((N - 2 : ℝ) * greenKernel (r • z)) := by ring
          _ ≤ (-(⟪r • z, b_vec⟫_ℝ / ‖r • z‖ ^ 2)) *
                (-(fderiv ℝ (greenKernel (N := N)) (r • z) (r • z))) :=
              mul_le_mul h1 h2 (mul_nonneg hN2_pos.le (greenKernel_nonneg _))
                ((by positivity : 0 ≤ (1 / 2 : ℝ) * ‖b_vec‖ / ‖r • z‖).trans h1)
          _ = (⟪r • z, b_vec⟫_ℝ / ‖r • z‖ ^ 2) *
                fderiv ℝ (greenKernel (N := N)) (r • z) (r • z) := by ring
      refine le_trans ?_ hpos_prod
      have hinv : (2 * r)⁻¹ ≤ ‖r • z‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr hx_ne) hx_norm_lt.le
      have hdiv : ((N - 2 : ℝ) / 2 * ‖b_vec‖ / (2 * r)) *
          (c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * r ^ (2 - (N : ℝ))) ≤
          ((N - 2 : ℝ) / 2 * ‖b_vec‖ / ‖r • z‖) * greenKernel (r • z) := by
        refine mul_le_mul ?_ hK_low (by positivity) (by positivity)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      refine le_trans (le_of_eq ?_) hdiv
      calc ((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ))) * r ^ (1 - (N : ℝ))
          = ((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ))) *
              (r ^ (-1 : ℝ) * r ^ (2 - (N : ℝ))) := by
            rw [← Real.rpow_add hr, show (-1 : ℝ) + (2 - (N : ℝ)) = 1 - (N : ℝ) by ring]
        _ = ((N - 2 : ℝ) / 2 * ‖b_vec‖ / (2 * r)) *
              (c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * r ^ (2 - (N : ℝ))) := by
            rw [Real.rpow_neg_one]; field_simp [hr.ne']; ring
    have hint_lhs :
        IntegrableOn (fun x ↦ ∑ i : Fin N, b i * partialGreenKernel N i x) S_r volume :=
      (integrable_finsetSum Finset.univ
        fun i _ ↦ (integrable_partialGreenKernel hN i).const_mul _).integrableOn
    have hint_rhs : IntegrableOn (fun x ↦ |greenPotential f_tilde x| + |c₀| * greenKernel x)
        S_r volume :=
      (hpot_int.abs.add (integrable_greenKernel.const_mul |c₀|)).integrableOn
    have h_ineq : ∫ x in S_r, (∑ i : Fin N, b i * partialGreenKernel N i x) ≤
        ∫ x in S_r, (|greenPotential f_tilde x| + |c₀| * greenKernel x) := by
      refine setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_
      exact (ae_restrict_iff' hSr_meas).mpr (hu_rep.mono fun x hx hxs ↦ by
        have hbx : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 :=
          ball_subset_ball (by linarith) (hSr_sub hxs)
        have h0 := hx hbx
        linarith [le_abs_self (greenPotential f_tilde x),
          mul_le_mul_of_nonneg_right (le_abs_self c₀) (greenKernel_nonneg x)])
    have h_low :
        ((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * volume.real S₁) * r ≤
          ∫ x in S_r, (∑ i : Fin N, b i * partialGreenKernel N i x) := by
      have hconst := setIntegral_mono_on
        (integrableOn_const (hs := (measure_ball_lt_top.trans_le' (measure_mono hSr_sub)).ne)
          (hC := eNorm_ne_top))
        hint_lhs hSr_meas h_lhs_pt
      rw [setIntegral_const, smul_eq_mul, hSr_vol] at hconst
      calc ((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * volume.real S₁) * r
          = (r ^ (1 - (N : ℝ)) * r ^ (N : ℝ)) *
              ((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ))) * volume.real S₁ := by
            rw [← Real.rpow_add hr, show 1 - (N : ℝ) + N = 1 by ring, Real.rpow_one]; ring
        _ = (r ^ N * volume.real S₁) *
              (((N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ))) *
                r ^ (1 - (N : ℝ))) := by
            rw [← Real.rpow_natCast r N]; ring
        _ ≤ _ := hconst
    have h_up : ∫ x in S_r, (|greenPotential f_tilde x| + |c₀| * greenKernel x) ≤
        (C_pot + |c₀| * newtonianConst N *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (2 : ℝ) ^ N) * r ^ 2 := by
      rw [integral_add hpot_int.abs.integrableOn
        (integrable_greenKernel.const_mul |c₀|).integrableOn, integral_const_mul]
      have hp1 : ∫ x in S_r, |greenPotential f_tilde x| ≤ C_pot * r ^ 2 :=
        (setIntegral_mono_set hpot_int.abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall hSr_sub)).trans (hC_pot r hr)
      have hp2 : ∫ x in S_r, greenKernel x ≤
          (newtonianConst N * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (2 : ℝ) ^ N) *
            r ^ 2 := by
        have hvol_S :
            volume.real S_r ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r)) :=
          ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hSr_sub)
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        have hvol_B : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r)) =
            volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (2 * r) ^ N := by
          rw [Measure.real_def, Measure.real_def, EuclideanSpace.volume_ball,
            EuclideanSpace.volume_ball]
          simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, ENNReal.toReal_mul,
            ENNReal.toReal_one, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]; ring
        calc ∫ x in S_r, greenKernel x ≤ ∫ _ in S_r, newtonianConst N * r ^ (2 - (N : ℝ)) := by
              refine setIntegral_mono_on integrable_greenKernel.integrableOn
                (integrableOn_const
                  (hs := (measure_ball_lt_top.trans_le' (measure_mono hSr_sub)).ne)
                  (hC := eNorm_ne_top))
                hSr_meas ?_
              rintro _ ⟨z, hz, rfl⟩
              refine (greenKernel_le_newtonianKernel hN (r • z)).trans ?_
              rw [newtonianKernel_eq_newtonianConst_mul]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (by
                rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith [hz.2.1]) (by linarith))
                (newtonianConst_pos hN).le
          _ = newtonianConst N * r ^ (2 - (N : ℝ)) * volume.real S_r := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ newtonianConst N * r ^ (2 - (N : ℝ)) *
                (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (2 * r) ^ N) := by
              exact mul_le_mul_of_nonneg_left (hvol_S.trans_eq hvol_B)
                (mul_nonneg (newtonianConst_pos hN).le (by positivity))
          _ = (newtonianConst N * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
                (2 : ℝ) ^ N) * (r ^ (2 - (N : ℝ)) * r ^ (N : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast r N]; ring
          _ = _ := by
              rw [← Real.rpow_add hr, show 2 - (N : ℝ) + N = (2 : ℕ) by ring, Real.rpow_natCast]
      calc (∫ x in S_r, |greenPotential f_tilde x|) + |c₀| * ∫ x in S_r, greenKernel x
          ≤ C_pot * r ^ 2 + |c₀| * ((newtonianConst N *
              volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (2 : ℝ) ^ N) * r ^ 2) :=
            add_le_add hp1 (mul_le_mul_of_nonneg_left hp2 (abs_nonneg _))
        _ = _ := by ring
    exact h_low.trans (h_ineq.trans h_up)
  let A : ℝ := (N - 2 : ℝ) / 4 * ‖b_vec‖ * c_low * (2 : ℝ) ^ (2 - (N : ℝ)) * volume.real S₁
  let B : ℝ := C_pot + |c₀| * newtonianConst N *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (2 : ℝ) ^ N
  have hA : 0 < A := by
    have : 0 < (N - 2 : ℝ) / 4 := by linarith
    have : 0 < ‖b_vec‖ := norm_pos_iff.mpr hb_ne
    positivity
  have := (newtonianConst_pos hN).le
  have hB : 0 ≤ B := by positivity
  let r : ℝ := min (1 / 2) (A / (2 * (B + 1)))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hA (by positivity))
  have hle := hcontra r hr (min_le_left _ _)
  have hB_le : B * r ≤ A / 2 := by
    have hr2 : r ≤ A / (2 * (B + 1)) := min_le_right _ _
    calc B * r ≤ B * (A / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hr2 hB
      _ ≤ (B + 1) * (A / (2 * (B + 1))) := by gcongr; linarith
      _ = A / 2 := by field_simp [(by linarith : B + 1 ≠ 0)]
  have : A * r ≤ (A / 2) * r := hle.trans (by
    calc B * r ^ 2 = (B * r) * r := by ring
      _ ≤ (A / 2) * r := mul_le_mul_of_nonneg_right hB_le hr.le)
  nlinarith

/-- Brezis–Lions distributional Dirac theorem: if `u ∈ C²(ℝ^N \ {0}) ∩ L¹_loc(ℝ^N)` is nonnegative
on `ℝ^N \ {0}`, `f ∈ L¹_loc(ℝ^N)`, and `-Δ u + u = f` on `ℝ^N \ {0}` (`N ≥ 3`), then there exists
`k ≥ 0` such that `-Δ u + u = f + k δ₀` in `𝓓'(ℝ^N)`. -/
theorem brezis_lions_dirac_of_punctured_sol {N : ℕ} (hN : 3 ≤ N)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u ({0}ᶜ)) (hu_loc : LocallyIntegrable u volume)
    (hu_nn : ∀ x ≠ 0, 0 ≤ u x) (hf_loc : LocallyIntegrable f volume)
    (h_pde : ∀ x ≠ 0, -Δ u x + u x = f x) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
        ∫ x : EuclideanSpace ℝ (Fin N), (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) = k * ξ 0 := by
  let T : (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ :=
    fun ξ ↦ ∫ x, (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x)
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  have hT_int : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      Integrable (fun x ↦ u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) volume := fun ξ hξ hξc ↦
    (((hu_loc.integrable_smul_right_of_hasCompactSupport
        (hξ.of_le (by simp)).continuous_laplacian.neg hξc.laplacian.neg).congr
        (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])).add
      ((hu_loc.integrable_smul_right_of_hasCompactSupport hξ.continuous hξc).congr
        (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]))).sub
      ((hf_loc.integrable_smul_right_of_hasCompactSupport hξ.continuous hξc).congr
        (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]))
  have hT_lin : ∀ a b : ℝ, ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ ξ₁ → HasCompactSupport ξ₁ → ContDiff ℝ ∞ ξ₂ → HasCompactSupport ξ₂ →
      T (fun x ↦ a * ξ₁ x + b * ξ₂ x) = a * T ξ₁ + b * T ξ₂ := by
    intro a b ξ₁ ξ₂ hξ₁ hξ₁c hξ₂ hξ₂c
    have hΔ_lin : ∀ x, Δ (fun y ↦ a * ξ₁ y + b * ξ₂ y) x = a * Δ ξ₁ x + b * Δ ξ₂ x := fun x ↦ by
      have h1 := (((hξ₁.of_le (by simp)).contDiffAt (x := x)).const_smul a).laplacian_add
        (((hξ₂.of_le (by simp)).contDiffAt (x := x)).const_smul b)
      have ha : Δ (fun y ↦ a • ξ₁ y) x = a * Δ ξ₁ x :=
        laplacian_smul a ((hξ₁.of_le (by simp)).contDiffAt (x := x))
      have hb : Δ (fun y ↦ b • ξ₂ y) x = b * Δ ξ₂ x :=
        laplacian_smul b ((hξ₂.of_le (by simp)).contDiffAt (x := x))
      rw [ha, hb] at h1
      exact h1
    rw [show T (fun x ↦ a * ξ₁ x + b * ξ₂ x) =
        ∫ x, (a * (u x * (-Δ ξ₁ x) + u x * ξ₁ x - f x * ξ₁ x) +
          b * (u x * (-Δ ξ₂ x) + u x * ξ₂ x - f x * ξ₂ x)) from
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hΔ_lin x]; ring)]
    rw [integral_add ((hT_int ξ₁ hξ₁ hξ₁c).const_mul a) ((hT_int ξ₂ hξ₂ hξ₂c).const_mul b),
      integral_const_mul, integral_const_mul]
  have hT_away : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) → T ξ = 0 := by
    intro ξ hξ hξc hξs
    let Ω : Opens (EuclideanSpace ℝ (Fin N)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    let φ : 𝓓(Ω, ℝ) := ⟨ξ, hξ, hξc, hξs⟩
    have hgreen : ∫ x, Δ ξ x * u x = ∫ x, ξ x * Δ u x := by
      simpa only [φ, smul_eq_mul, TestFunction.coe_mk] using
        hu_cd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    have hI1 : Integrable (fun x ↦ u x * (-Δ ξ x)) volume :=
      (hu_loc.integrable_smul_right_of_hasCompactSupport
        (hξ.of_le (by simp)).continuous_laplacian.neg hξc.laplacian.neg).congr
        (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])
    have hI2 : Integrable (fun x ↦ u x * ξ x) volume :=
      (hu_loc.integrable_smul_right_of_hasCompactSupport hξ.continuous hξc).congr
        (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])
    have hI3 : Integrable (fun x ↦ f x * ξ x) volume :=
      (hf_loc.integrable_smul_right_of_hasCompactSupport hξ.continuous hξc).congr
        (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])
    have hIΔu : Integrable (fun x ↦ ξ x * Δ u x) volume := by
      have hc : Continuous (fun x ↦ ξ x * Δ u x) := by
        rw [← continuousOn_univ]
        have hc1 : ContinuousOn (fun x ↦ ξ x * Δ u x) Ω :=
          hξ.continuous.continuousOn.mul (hu_cd.continuousOn_laplacian Ω.isOpen)
        have hc2 : ContinuousOn (fun x ↦ ξ x * Δ u x) (tsupport ξ)ᶜ :=
          (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport hx]
        have hun : (Ω : Set (EuclideanSpace ℝ (Fin N))) ∪ (tsupport ξ)ᶜ = univ :=
          eq_univ_iff_forall.mpr fun x ↦ by
            by_cases hx : x ∈ tsupport ξ
            · exact Or.inl (hξs hx)
            · exact Or.inr hx
        rw [← hun]; exact hc1.union_of_isOpen hc2 Ω.isOpen (isClosed_tsupport ξ).isOpen_compl
      exact hc.integrable_of_hasCompactSupport hξc.mul_right
    have hf_eq : ∫ x, f x * ξ x = ∫ x, (-Δ u x + u x) * ξ x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x = 0
      · subst hx; simp [image_eq_zero_of_notMem_tsupport fun h0 ↦ (hξs h0) rfl]
      · dsimp only; rw [← h_pde x hx]
    have hadd_f : ∫ x, (-Δ u x + u x) * ξ x = -(∫ x, ξ x * Δ u x) + ∫ x, u x * ξ x := by
      have heq : (fun x ↦ (-Δ u x + u x) * ξ x) = fun x ↦ -(ξ x * Δ u x) + u x * ξ x :=
        funext fun x ↦ by ring
      rw [heq]; exact (integral_add hIΔu.neg hI2).trans (by simp [integral_neg])
    dsimp [T]
    have hsplit_u : ∫ x, (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) =
        ((∫ x, u x * (-Δ ξ x)) + ∫ x, u x * ξ x) - ∫ x, f x * ξ x :=
      (integral_sub (hI1.add hI2) hI3).trans (by congr 1; exact integral_add hI1 hI2)
    rw [hsplit_u,
      show ∫ x, u x * (-Δ ξ x) = -(∫ x, Δ ξ x * u x) by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring),
      hgreen, hf_eq, hadd_f]; ring
  obtain ⟨c₀, b, hT_rep⟩ := exists_dirac_dipole_of_punctured_sol hN hu_cd hu_loc hf_loc h_pde
  obtain ⟨_, hcut⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le
    (E := EuclideanSpace ℝ (Fin N))
  obtain ⟨χ, hχ_cd, hχ_supp, hχ_one, _, _, _, _⟩ := hcut 2 (by norm_num)
  let u_tilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ χ x * u x
  let f_tilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if x = 0 then 0 else χ x * f x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x
  obtain ⟨hu_t_int, hf_t_int, hw_zero⟩ := cutoff_helmholtz_representation hN hu_cd hu_loc
    hf_loc h_pde hT_rep hχ_cd hχ_supp (fun x hx ↦ hχ_one x hx)
  obtain ⟨_, hpot_int, _, _⟩ := greenPotential_integrable_of_integrable hf_t_int
  have hu_rep : ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
      0 ≤ greenPotential f_tilde x + c₀ * greenKernel x -
        ∑ i : Fin N, b i * partialGreenKernel N i x := by
    filter_upwards [hw_zero, ae_ne_zero_green hN] with x hx hx0 hbx
    have hu_eq : u_tilde x = greenPotential f_tilde x + c₀ * greenKernel x -
        ∑ i : Fin N, b i * partialGreenKernel N i x := hx
    have hχ1 : χ x = 1 := (hχ_one x (mem_ball_zero_iff.mp hbx)).eq_of_nhds
    simp only [u_tilde, hχ1, one_mul] at hu_eq
    rw [← hu_eq]; exact hu_nn x hx0
  obtain ⟨c_low, hc_low_pos, hc_low⟩ : ∃ c_low > 0,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
        x ≠ 0 → c_low * ‖x‖ ^ (2 - (N : ℝ)) ≤ greenKernel x := by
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
            greenKernel x * ‖x‖ ^ ((N : ℝ) - 2)) {x | δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := fun x hx ↦ by
          have hx' := Set.mem_ofPred_eq.mp hx
          have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx'.1])
          exact ((contDiffAt_greenKernel hx_ne 1).continuousAt.mul
            (continuous_norm.continuousAt.rpow_const
              (Or.inl (by linarith [hx'.1])))).continuousWithinAt
        rcases Set.eq_empty_or_nonempty {x : EuclideanSpace ℝ (Fin N) | δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
          with hE | hNE
        · exact ⟨1, one_pos, fun x h1 h2 ↦
            absurd (show x ∈ {x : EuclideanSpace ℝ (Fin N) | δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} from ⟨h1, h2⟩)
              (by rw [hE]; exact notMem_empty x)⟩
        · obtain ⟨x_min, hx_min_mem, hx_min⟩ := hK_cp.exists_isMinOn hNE hK_cont
          refine ⟨greenKernel x_min * ‖x_min‖ ^ ((N : ℝ) - 2), ?_, fun x h1 h2 ↦
            hx_min ⟨h1, h2⟩⟩
          have hx_ne : x_min ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx_min_mem.1])
          exact mul_pos (greenKernel_pos_of_ne_zero hN hx_ne)
            (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx_ne) _)
    refine ⟨min (newtonianConst N / 2) c_min, lt_min (half_pos (newtonianConst_pos hN)) hc_min_pos,
      fun x hx hx0 ↦ ?_⟩
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hprod : min (newtonianConst N / 2) c_min ≤ greenKernel x * ‖x‖ ^ ((N : ℝ) - 2) := by
      by_cases hdx : ‖x‖ < δ₀
      · have h1 := hδ₀ (mem_compl_singleton_iff.mpr hx0) (by simpa [dist_zero_right] using hdx)
        rw [Real.dist_eq, abs_lt] at h1
        exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (hc_min x (not_lt.mp hdx) hx1)
    calc min (newtonianConst N / 2) c_min * ‖x‖ ^ (2 - (N : ℝ))
        ≤ (greenKernel x * ‖x‖ ^ ((N : ℝ) - 2)) * ‖x‖ ^ (2 - (N : ℝ)) := by gcongr
      _ = greenKernel x := by
          rw [mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hx0),
            show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring, Real.rpow_zero, mul_one]
  have hb_zero : ∀ i : Fin N, b i = 0 :=
    brezis_lions_dipole_eq_zero hN hf_t_int hpot_int hu_rep hc_low_pos hc_low
  have hw_zero' : ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
      0 ≤ greenPotential f_tilde x + c₀ * greenKernel x := by
    filter_upwards [hu_rep] with x hx hbx
    have := hx hbx
    simp_rw [hb_zero, zero_mul, Finset.sum_const_zero, sub_zero] at this
    exact this
  have hc₀_nonneg : 0 ≤ c₀ := by
    by_contra hc0_neg
    push Not at hc0_neg
    let A₁ : Set (EuclideanSpace ℝ (Fin N)) :=
      ball 0 1 \ closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)
    have hA₁_open : IsOpen A₁ := isOpen_ball.sdiff isClosed_closedBall
    have hA₁_ne : A₁.Nonempty := by
      let i0 : Fin N := ⟨0, by omega⟩
      refine ⟨(3 / 4 : ℝ) • e i0, ?_⟩
      have hn : ‖(3 / 4 : ℝ) • e i0‖ = 3 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), show ‖e i0‖ = 1 by
          dsimp [e]; rw [PiLp.norm_single 2 _, norm_one], mul_one]
      refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_⟩
      rw [mem_closedBall_zero_iff, not_le]; linarith
    have hA₁_vol : 0 < volume.real A₁ :=
      ENNReal.toReal_pos (hA₁_open.measure_pos volume hA₁_ne).ne'
        (measure_ball_lt_top.trans_le' (measure_mono Set.sdiff_subset)).ne
    let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hlow_n : ∀ n : ℕ, (-c₀) * c_low * volume.real A₁ ≤
        (r n)⁻¹ ^ 2 *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), |greenPotential f_tilde x| :=
      fun n ↦ by
        have hr : 0 < r n := by dsimp [r]; positivity
        have hr1 : r n ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity)]; linarith
        let A_r : Set (EuclideanSpace ℝ (Fin N)) := (r n • ·) '' A₁
        have hAr_sub : A_r ⊆ ball 0 (r n) := by
          rintro _ ⟨z, hz, rfl⟩
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
          nlinarith [mem_ball_zero_iff.mp hz.1]
        have hAr_meas : MeasurableSet A_r := by
          have : A_r = (fun x : EuclideanSpace ℝ (Fin N) ↦ (r n)⁻¹ • x) ⁻¹' A₁ := by
            ext x; constructor
            · rintro ⟨z, hz, rfl⟩; simpa [inv_smul_smul₀ hr.ne'] using hz
            · intro hx; exact ⟨(r n)⁻¹ • x, hx, smul_inv_smul₀ hr.ne' x⟩
          rw [this]
          exact hA₁_open.measurableSet.preimage (continuous_const_smul _).measurable
        have hAr_vol : volume.real A_r = (r n) ^ N * volume.real A₁ := by
          have h1 : A_r = (fun x : EuclideanSpace ℝ (Fin N) ↦ (r n)⁻¹ • x) ⁻¹' A₁ := by
            ext x; constructor
            · rintro ⟨z, hz, rfl⟩; simpa [inv_smul_smul₀ hr.ne'] using hz
            · intro hx; exact ⟨(r n)⁻¹ • x, hx, smul_inv_smul₀ hr.ne' x⟩
          have h2 := Measure.integral_comp_smul_of_nonneg volume
            (A₁.indicator (fun _ ↦ (1 : ℝ))) (r n)⁻¹ (hR := inv_nonneg.mpr hr.le)
          rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
            integral_indicator hA₁_open.measurableSet, setIntegral_const, smul_eq_mul,
            mul_one] at h2
          have h3 : (fun x ↦ A₁.indicator (fun _ ↦ (1 : ℝ)) ((r n)⁻¹ • x)) =
              A_r.indicator (fun _ ↦ (1 : ℝ)) := by
            funext x; by_cases hx : (r n)⁻¹ • x ∈ A₁
            · have hmem : x ∈ A_r := by rw [h1]; exact hx
              simp [hx, hmem]
            · have hmem : x ∉ A_r := by rw [h1]; exact hx
              simp [hx, hmem]
          rw [h3, integral_indicator hAr_meas, setIntegral_const, smul_eq_mul, mul_one] at h2
          exact h2
        have hpt_low : ∀ x ∈ A_r,
            (-c₀) * c_low * (r n) ^ (2 - (N : ℝ)) ≤ (-c₀) * greenKernel x := by
          rintro _ ⟨z, hz, rfl⟩
          have hz_ne : r n • z ≠ 0 := by
            have hz_gt : 1 / 2 < ‖z‖ := by simpa [A₁, mem_closedBall_zero_iff, not_le] using hz.2
            exact norm_ne_zero_iff.mp (by rw [norm_smul, Real.norm_of_nonneg hr.le]; positivity)
          have hz1 : r n • z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
            ball_subset_closedBall (ball_subset_ball hr1 (hAr_sub ⟨z, hz, rfl⟩))
          have hk := hc_low (r n • z) hz1 hz_ne
          have hpow : (r n) ^ (2 - (N : ℝ)) ≤ ‖r n • z‖ ^ (2 - (N : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz_ne)
              (by rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith [mem_ball_zero_iff.mp hz.1])
              (by have hN3 : (3 : ℝ) ≤ N := (by exact_mod_cast hN); linarith)
          have h1 : c_low * (r n) ^ (2 - (N : ℝ)) ≤ greenKernel (r n • z) :=
            (mul_le_mul_of_nonneg_left hpow hc_low_pos.le).trans hk
          have hneg : 0 < -c₀ := neg_pos.mpr hc0_neg
          nlinarith
        have h_int_ineq : (-c₀) * c_low * volume.real A₁ * (r n) ^ 2 ≤
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), |greenPotential f_tilde x| := by
          have h1 : (-c₀) * c_low * volume.real A₁ * (r n) ^ 2 ≤
              ∫ x in A_r, (-c₀) * greenKernel x := by
            have hconst := setIntegral_mono_on
              (integrableOn_const
                (hs := (measure_ball_lt_top.trans_le' (measure_mono hAr_sub)).ne)
                (hC := eNorm_ne_top))
              (integrable_greenKernel.const_mul (-c₀)).integrableOn hAr_meas hpt_low
            rw [setIntegral_const, smul_eq_mul, hAr_vol] at hconst
            calc (-c₀) * c_low * volume.real A₁ * (r n) ^ 2
                = ((r n) ^ (2 - (N : ℝ)) * (r n) ^ (N : ℝ)) * ((-c₀) * c_low) * volume.real A₁ := by
                  rw [← Real.rpow_add hr, show 2 - (N : ℝ) + N = (2 : ℕ) by ring,
                    Real.rpow_natCast]; ring
              _ = ((r n) ^ N * volume.real A₁) * ((-c₀) * c_low * (r n) ^ (2 - (N : ℝ))) := by
                  rw [← Real.rpow_natCast (r n) N]; ring
              _ ≤ ∫ x in A_r, (-c₀) * greenKernel x := hconst
          have h2 : ∫ x in A_r, (-c₀) * greenKernel x ≤
              ∫ x in A_r, |greenPotential f_tilde x| := by
            refine setIntegral_mono_ae_restrict
              (integrable_greenKernel.const_mul (-c₀)).integrableOn
              (hpot_int.abs.integrableOn (s := A_r)) ?_
            filter_upwards [ae_restrict_mem hAr_meas, ae_restrict_of_ae hw_zero'] with x hxs hx
            have h0 := hx (ball_subset_ball (by linarith) (hAr_sub hxs))
            linarith [le_abs_self (greenPotential f_tilde x)]
          have h3 : ∫ x in A_r, |greenPotential f_tilde x| ≤
              ∫ x in ball 0 (r n), |greenPotential f_tilde x| :=
            setIntegral_mono_set hpot_int.abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall hAr_sub)
          exact h1.trans (h2.trans h3)
        calc (-c₀) * c_low * volume.real A₁
            = (r n)⁻¹ ^ 2 * ((-c₀) * c_low * volume.real A₁ * (r n) ^ 2) := by
              field_simp [hr.ne']
          _ ≤ (r n)⁻¹ ^ 2 * ∫ x in ball 0 (r n), |greenPotential f_tilde x| := by gcongr
    have ht_pot : Tendsto (fun n : ℕ ↦
        (r n)⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (r n), |greenPotential f_tilde x|)
        atTop (𝓝 0) := tendsto_inv_sq_integral_abs_greenPotential hN hf_t_int hpot_int
    have hcontra_lim : (-c₀) * c_low * volume.real A₁ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds ht_pot hlow_n
    have hpos : 0 < (-c₀) * c_low * volume.real A₁ :=
      mul_pos (mul_pos (neg_pos.mpr hc0_neg) hc_low_pos) hA₁_vol
    linarith
  refine ⟨c₀, hc₀_nonneg, fun ξ hξ hξc ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_supp, hη_one, _, _, _, _⟩ := hcut 1 zero_lt_one
  have h1 : ContDiff ℝ ∞ (fun x ↦ η x * ξ x) := hη_cd.mul hξ
  have h2 : ContDiff ℝ ∞ (fun x ↦ (1 - η x) * ξ x) := (contDiff_const.sub hη_cd).mul hξ
  have h1c : HasCompactSupport (fun x ↦ η x * ξ x) := hη_supp.mul_right
  have h2c : HasCompactSupport (fun x ↦ (1 - η x) * ξ x) := hξc.mul_left
  have hT2 : T (fun x ↦ (1 - η x) * ξ x) = 0 := by
    refine hT_away _ h2 h2c fun z hz h0 ↦ ?_; subst h0
    have hev0 : (fun x ↦ (1 - η x) * ξ x) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] 0 :=
      (hη_one 0 (by simp)).mono fun y hy ↦ by simp [hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev0) hz
  have hT1 : T (fun x ↦ η x * ξ x) = c₀ * ξ 0 := by
    have h := hT_rep (fun x ↦ η x * ξ x) h1 h1c
    have hev0 : (fun x ↦ η x * ξ x) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] ξ :=
      (hη_one 0 (by simp)).mono fun y hy ↦ by simp [hy]
    rw [show η 0 * ξ 0 = ξ 0 from hev0.eq_of_nhds] at h
    simp_rw [hb_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
    exact h
  have hsum : (fun x ↦ (1 : ℝ) * (η x * ξ x) + 1 * ((1 - η x) * ξ x)) = ξ :=
    funext fun x ↦ by ring
  have hlin := hT_lin 1 1 (fun x ↦ η x * ξ x) (fun x ↦ (1 - η x) * ξ x) h1 h1c h2 h2c
  rw [hsum, one_mul, one_mul, hT1, hT2, add_zero] at hlin
  exact hlin

end BrezisLions

end Papers.arxiv_1610_09062
