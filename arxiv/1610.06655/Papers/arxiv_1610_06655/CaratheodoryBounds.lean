module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouassim Bara, Seddik Djouadi, Judy Day,
   Suzanne Lenhart, "Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$
   Type Objectives", arXiv:1610.06655, https://arxiv.org/abs/1610.06655. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_06655.L1PmpRegularity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Carathéodory Positive-Octant and Box Invariance (`Assumptions 1–2`)

A priori non-negativity and forward-time box invariance for Carathéodory integral solutions of the
four-state immune response ODE system and its smooth cutoff-augmented Bolza extension.

## Main declarations

- `Papers.arxiv_1610_06655.integrableOn_mul_bdd_ae`: integrability of continuous-times-bounded
  measurable functions on compact intervals.
- `Papers.arxiv_1610_06655.caratheodory_cutoff_mem_bounds`: unified Carathéodory box invariance
  under any continuous cutoff `0 ≤ χ ≤ 1`.
- `Papers.arxiv_1610_06655.caratheodory_positiveOctant_mem_bounds`: automatic non-negativity and
  upper bounds (`Assumptions 1–2`) for Carathéodory solutions of `immuneVectorField` starting at
  `x₀ ≥ 0`.
- `Papers.arxiv_1610_06655.caratheodory_aug_proj_mem_bounds`: automatic positivity and box
  invariance for projections of trajectories of `augImmuneField`.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 3.1 and Section 4 (`Assumptions 1–2`, lines 280–283 and 363–366):
  Carathéodory positive-octant and a priori box invariance under admissible controls.
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1610_06655

/-! ### Carathéodory non-negativity and a priori box invariance -/

lemma integrableOn_mul_bdd_ae {a b C : ℝ} {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_bd : ∀ s ∈ Icc a b, ‖u s‖ ≤ C) :
    IntegrableOn (fun s ↦ f s * u s) (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨Kf, hKf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine (integrableOn_const (C := max Kf 0 * max C 0) (hs := measure_Icc_lt_top.ne)).mono'
      ((hf.aestronglyMeasurable measurableSet_Icc).mul hu_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul ((hKf s hs).trans (le_max_left Kf 0)) ((hu_bd s hs).trans (le_max_left C 0))
      (norm_nonneg _) (le_max_right Kf 0)
  · rw [Icc_eq_empty (not_le.mp hab).not_ge]; exact integrableOn_empty

private lemma caratheodory_nonneg_of_add_mul_nonneg {a b c : ℝ} (hab : a ≤ b) {y g : ℝ → ℝ}
    (hya : 0 ≤ y a) (hg_int : IntegrableOn g (Icc a b))
    (hy_sol : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, g s)
    (hge : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ g s + c * y s) :
    ∀ t ∈ Icc a b, 0 ≤ y t := by
  intro t ht
  obtain ⟨hy_ac, hy_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hg_int).mpr hy_sol
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s :=
    fun s ↦ by simpa using ((hasDerivAt_id s).const_mul c).exp
  let w : ℝ → ℝ := fun s ↦ y s * Real.exp (c * s)
  let dw : ℝ → ℝ := fun s ↦ (g s + c * y s) * Real.exp (c * s)
  have hdw_int : IntegrableOn dw (Icc a b) := by
    have heq : dw = fun s ↦ Real.exp (c * s) * g s + (c * Real.exp (c * s)) * y s := by
      ext s; dsimp [dw]; ring
    have hexp_c : Continuous fun s ↦ Real.exp (c * s) := by fun_prop
    have hy_c : ContinuousOn y (Icc a b) := hy_ac.continuousOn.mono (by rw [uIcc_of_le hab])
    rw [heq]
    exact (hg_int.continuousOn_mul hexp_c.continuousOn isCompact_Icc).add
      (((hexp_c.continuousOn.const_mul c).mul hy_c).integrableOn_Icc)
  have hw_deriv : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt w (dw s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_deriv] with s hds hs
    convert (hds hs).mul (hexp_d s) using 1; dsimp [dw]; ring
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    hy_ac.mul ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval)
  have hw_eq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hdw_int).mp ⟨hw_ac, hw_deriv⟩) t ht
  have hint_nn : 0 ≤ ∫ s in a..t, dw s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hge]
      with s hgs
    exact mul_nonneg hgs (Real.exp_nonneg _)
  have hwt_nn : 0 ≤ w t := by linarith [mul_nonneg hya (Real.exp_nonneg (c * a))]
  exact nonneg_of_mul_nonneg_left hwt_nn (Real.exp_pos _)

private lemma exit_time_zero {a t₁ : ℝ} (hat₁ : a ≤ t₁) {y : ℝ → ℝ}
    (hya : 0 ≤ y a) (hy_cont : ContinuousOn y (Icc a t₁)) (hy₁ : y t₁ < 0) :
    ∃ t₀ ∈ Ico a t₁, y t₀ = 0 ∧ ∀ s ∈ Ioc t₀ t₁, y s < 0 := by
  let S : Set ℝ := {s ∈ Icc a t₁ | 0 ≤ y s}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hat₁⟩, hya⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_Icc : t₀ ∈ Icc a t₁ :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hat₁⟩, hya⟩, csSup_le hS_ne fun _ hs ↦ hs.1.2⟩
  have ht₀_S : t₀ ∈ S :=
    (hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_Icc.2 fun h_eq ↦ by
    rw [h_eq] at ht₀_S; linarith [ht₀_S.2]
  have hy_neg_on : ∀ s ∈ Ioc t₀ t₁, y s < 0 := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₀_Icc.1.trans hs.1.le, hs.2⟩, hge⟩) hs.1
  have hy_t₀ : y t₀ = 0 := by
    refine le_antisymm ?_ ht₀_S.2
    have hlim : Tendsto y (𝓝[Ioc t₀ t₁] t₀) (𝓝 (y t₀)) :=
      (hy_cont t₀ ht₀_Icc).tendsto.mono_left
        (nhdsWithin_mono t₀ fun _ hs ↦ ⟨ht₀_Icc.1.trans hs.1.le, hs.2⟩)
    have hne : NeBot (𝓝[Ioc t₀ t₁] t₀) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioc ht₀_lt.ne]; exact left_mem_Icc.mpr ht₀_lt.le)
    exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun s hs ↦ (hy_neg_on s hs).le)
  exact ⟨t₀, ⟨ht₀_Icc.1, ht₀_lt⟩, hy_t₀, hy_neg_on⟩

private lemma caratheodory_nonneg_of_mul {a b C : ℝ} (_hab : a ≤ b) {y g : ℝ → ℝ}
    (hya : 0 ≤ y a) (hy_cont : ContinuousOn y (Icc a b))
    (hg_int : IntegrableOn g (Icc a b)) (hg_bd : ∀ s ∈ Icc a b, g s ≤ C)
    (hy_sol : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y s * g s) :
    ∀ t ∈ Icc a b, 0 ≤ y t := by
  by_contra hnot; push Not at hnot
  obtain ⟨t₁, ht₁, hy₁⟩ := hnot
  obtain ⟨t₀, ht₀, hy_t₀, hy_neg_on⟩ :=
    exit_time_zero ht₁.1 hya (hy_cont.mono (Icc_subset_Icc_right ht₁.2)) hy₁
  have hy_prod_int : IntegrableOn (fun s ↦ y s * g s) (Icc a b) := by
    obtain ⟨Ky, hKy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
    refine (hg_int.norm.const_mul (max Ky 0)).mono'
      ((hy_cont.aestronglyMeasurable measurableSet_Icc).mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (y s), ← Real.norm_eq_abs (g s)]
    exact mul_le_mul_of_nonneg_right ((hKy s hs).trans (le_max_left Ky 0)) (norm_nonneg (g s))
  have hy_sol_t₀ : ∀ t ∈ Icc t₀ t₁, y t = y t₀ + ∫ s in t₀..t, y s * g s := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
    have ht₀_ab : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩
    rw [hy_sol t ht_ab, hy_sol t₀ ht₀_ab, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1).mpr
          (hy_prod_int.mono_set (Icc_subset_Icc_right ht₀_ab.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hy_prod_int.mono_set (Icc_subset_Icc ht₀_ab.1 ht_ab.2)))]
  have hy_ge_t₁ : 0 ≤ y t₁ := by
    refine caratheodory_nonneg_of_add_mul_nonneg (c := -C) ht₀.2.le (by rw [hy_t₀])
      (hy_prod_int.mono_set (Icc_subset_Icc ht₀.1 ht₁.2)) hy_sol_t₀ ?_ t₁
      (right_mem_Icc.mpr ht₀.2.le)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with s hs
    have hs_ab : s ∈ Icc a b := ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
    have hy_nonpos : y s ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [hy_t₀]
      · exact (hy_neg_on s ⟨hgt, hs.2⟩).le
    have : 0 ≤ y s * (g s - C) :=
      mul_nonneg_of_nonpos_of_nonpos hy_nonpos (sub_nonpos.mpr (hg_bd s hs_ab))
    linarith
  exact not_lt_of_ge hy_ge_t₁ hy₁

private lemma caratheodory_nonneg_exit {a b : ℝ} {y f : ℝ → ℝ}
    (_hya : 0 ≤ y a) (hf_int : IntegrableOn f (Icc a b))
    (hy_sol : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, f s)
    (hf_nn : ∀ t₁ ∈ Icc a b, y t₁ < 0 → ∃ t₀ ∈ Ico a t₁, y t₀ = 0 ∧
      (∀ s ∈ Ioc t₀ t₁, y s < 0) ∧ ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), 0 ≤ f s) :
    ∀ t ∈ Icc a b, 0 ≤ y t := by
  by_contra hnot; push Not at hnot
  obtain ⟨t₁, ht₁, hy₁⟩ := hnot
  obtain ⟨t₀, ht₀, hy_t₀, _, hge⟩ := hf_nn t₁ ht₁ hy₁
  have ht₁_eq : y t₁ = y t₀ + ∫ s in t₀..t₁, f s := by
    have ht₀_ab : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩
    rw [hy_sol t₁ ht₁, hy_sol t₀ ht₀_ab, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1).mpr
          (hf_int.mono_set (Icc_subset_Icc_right ht₀_ab.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2.le).mpr
          (hf_int.mono_set (Icc_subset_Icc ht₀.1 ht₁.2)))]
  have hint_nn : 0 ≤ ∫ s in t₀..t₁, f s :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht₀.2.le hge
  linarith

private lemma hill_div_le_one (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

private lemma immune_traj_mem_bounds_of_safe (θ : ImmuneParams) {t_f N_max C_a_max : ℝ}
    (htf : 0 < t_f) (hN : 0 < N_max) (hCa : 0 < C_a_max)
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i)
    (u : Dynamics.EkelandControl 0 t_f (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max))
    {χ : (Fin 4 → ℝ) → ℝ} (hχ_cont : Continuous χ)
    (hχ_nn : ∀ y, 0 ≤ χ y) (hχ_le : ∀ y, χ y ≤ 1)
    {y : ℝ → Fin 4 → ℝ} (hy_cont : ContinuousOn y (Icc 0 t_f))
    (hsafe_y : ∀ s ∈ Icc (0 : ℝ) t_f, IsSafeImmuneState θ (y s))
    (hy_sol : ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      y t i = x₀ i +
        ∫ s in (0 : ℝ)..t, χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) i) :
    ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      y t i ∈ Icc 0 (stateUpperBounds θ x₀ t_f N_max C_a_max i) := by
  have hy0 : ∀ i : Fin 4, y 0 i = x₀ i := fun i ↦ by
    simpa using hy_sol 0 (left_mem_Icc.mpr htf.le) i
  have hyc : ∀ i : Fin 4, ContinuousOn (fun s ↦ y s i) (Icc 0 t_f) := fun i ↦
    (continuous_apply i).comp_continuousOn hy_cont
  have hχy_cont : ContinuousOn (fun s ↦ χ (y s)) (Icc 0 t_f) := hχ_cont.comp_continuousOn hy_cont
  have hF_ca_cont : ContinuousOn (fun s ↦ hillInhibition θ.c_inf (y s 3) (y s 1)) (Icc 0 t_f) := by
    have heq : (fun s ↦ hillInhibition θ.c_inf (y s 3) (y s 1)) =
        fun s ↦ y s 1 / (1 + (y s 3 / θ.c_inf) ^ 2) := funext fun s ↦ by rw [hillInhibition_apply]
    rw [heq]
    exact (hyc 1).div (continuousOn_const.add (((hyc 3).div_const θ.c_inf).pow 2))
      fun s _ ↦ by positivity
  have hP_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ y t 0 := by
    let gP : ℝ → ℝ := fun s ↦ χ (y s) *
      (θ.k_pg * (1 - y s 0 / θ.p_inf) - θ.k_pm * θ.s_m / (θ.mu_m + θ.k_mp * y s 0) -
        θ.k_pn * hillInhibition θ.c_inf (y s 3) (y s 1))
    have hgP_cont : ContinuousOn gP (Icc 0 t_f) := by
      have hc0 := hyc 0
      refine hχy_cont.mul (((((continuousOn_const.sub (hc0.div_const θ.p_inf)).const_mul
        θ.k_pg).sub (continuousOn_const.div (continuousOn_const.add (hc0.const_mul θ.k_mp))
          fun s hs ↦ ((isSafeImmuneState_iff _ _).mp (hsafe_y s hs)).1)).sub
        (hF_ca_cont.const_mul θ.k_pn)))
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgP_cont
    refine caratheodory_nonneg_of_mul htf.le (hy0 0 ▸ hx₀ 0) (hyc 0)
      hgP_cont.integrableOn_Icc (fun s hs ↦ (le_abs_self _).trans (hCg s hs)) fun t ht ↦ ?_
    rw [hy_sol t ht 0, hy0 0]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [immuneVectorField_zero_eq]; dsimp only [gP]; ring
  have hD_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ y t 2 := by
    let fD : ℝ → ℝ := fun s ↦ χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 2
    have hfD_eq : fD = fun s ↦ χ (y s) * (θ.k_dn * (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6 /
        (θ.x_dn ^ 6 + (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6) - θ.mu_d * y s 2) :=
      funext fun s ↦ by dsimp only [fD]; rw [immuneVectorField_two_eq]
    have hfD_cont : ContinuousOn fD (Icc 0 t_f) := by
      rw [hfD_eq]; have hc2 := hyc 2
      have hden : ∀ s ∈ Icc (0 : ℝ) t_f,
          θ.x_dn ^ 6 + hillInhibition θ.c_inf (y s 3) (y s 1) ^ 6 ≠ 0 := fun s _ ↦ by
        have hxdn : 0 < θ.x_dn ^ 6 := pow_pos θ.x_dn_pos 6
        have h6 : 0 ≤ hillInhibition θ.c_inf (y s 3) (y s 1) ^ 6 :=
          Even.pow_nonneg (by decide : Even 6) _
        linarith
      exact hχy_cont.mul ((((hF_ca_cont.pow 6).const_mul θ.k_dn).div
        (continuousOn_const.add (hF_ca_cont.pow 6)) hden).sub (hc2.const_mul θ.mu_d))
    refine caratheodory_nonneg_exit (hy0 2 ▸ hx₀ 2)
      hfD_cont.integrableOn_Icc (fun t ht ↦ by rw [hy0 2]; exact hy_sol t ht 2) ?_
    intro t₁ ht₁ hy₁
    obtain ⟨t₀, ht₀, hy_t₀, hy_neg_on⟩ :=
      exit_time_zero ht₁.1 (hy0 2 ▸ hx₀ 2) ((hyc 2).mono (Icc_subset_Icc_right ht₁.2)) hy₁
    refine ⟨t₀, ht₀, hy_t₀, hy_neg_on, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with s hs
    have hy_nonpos : y s 2 ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [hy_t₀]
      · exact (hy_neg_on s ⟨hgt, hs.2⟩).le
    dsimp only [fD]; rw [immuneVectorField_two_eq]
    have hχ0 := hχ_nn (y s)
    have hkdn := θ.k_dn_pos.le; have hxdn := θ.x_dn_pos.le; have hmud := θ.mu_d_pos.le
    have h6 : 0 ≤ (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6 :=
      Even.pow_nonneg (by decide : Even 6) _
    have hterm_nn : 0 ≤ θ.k_dn * (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6 /
        (θ.x_dn ^ 6 + (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6) := by positivity
    have hmu_nonneg : 0 ≤ -(θ.mu_d * y s 2) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hmud hy_nonpos)
    exact mul_nonneg hχ0 (by linarith)
  let denomN : ℝ → ℝ := fun s ↦ θ.mu_nr + immuneR θ (y s 0) (y s 1) (y s 2) (y s 3)
  have hR_cont : ContinuousOn (fun s ↦ immuneR θ (y s 0) (y s 1) (y s 2) (y s 3)) (Icc 0 t_f) := by
    have heq : (fun s ↦ immuneR θ (y s 0) (y s 1) (y s 2) (y s 3)) =
        fun s ↦ (θ.k_np * y s 0 + θ.k_nn * y s 1 + θ.k_nd * y s 2) /
          (1 + (y s 3 / θ.c_inf) ^ 2) := funext fun s ↦ by
      rw [immuneR_apply, hillInhibition_apply]
    rw [heq]
    exact ((((hyc 0).const_mul θ.k_np).add ((hyc 1).const_mul θ.k_nn)).add
      ((hyc 2).const_mul θ.k_nd)).div
      (continuousOn_const.add (((hyc 3).div_const θ.c_inf).pow 2))
      fun s _ ↦ by positivity
  have hdenomN_cont : ContinuousOn denomN (Icc 0 t_f) := continuousOn_const.add hR_cont
  have hfN_int : IntegrableOn
      (fun s ↦ χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 1) (Icc 0 t_f) := by
    have hdenomN_ne : ∀ s ∈ Icc (0 : ℝ) t_f, denomN s ≠ 0 := fun s hs h0 ↦ by
      have hs' := ((isSafeImmuneState_iff _ _).mp (hsafe_y s hs)).2.1
      dsimp only [denomN] at h0; rw [immuneR_apply, hillInhibition_apply] at h0
      rw [θ.toReducedParams_k, θ.toReducedParams_l, θ.toReducedParams_m, θ.toReducedParams_n,
        θ.toReducedParams_o] at hs'
      have hc0 : θ.c_inf ≠ 0 := θ.c_inf_pos.ne'
      have hca : θ.c_inf ^ 2 + y s 3 ^ 2 ≠ 0 := by positivity
      have hmul := congrArg (fun r ↦ r * (θ.c_inf ^ 2 + y s 3 ^ 2)) h0
      field_simp [hc0, hca] at hmul; apply hs'; linarith
    have h1 : IntegrableOn (fun s ↦ χ (y s) * (θ.s_nr * immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) /
        denomN s - θ.mu_n * y s 1)) (Icc 0 t_f) :=
      (hχy_cont.mul (((hR_cont.const_mul θ.s_nr).div hdenomN_cont hdenomN_ne).sub
        ((hyc 1).const_mul θ.mu_n))).integrableOn_Icc
    have h2 := integrableOn_mul_bdd_ae hχy_cont
      ((continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
        u.aestronglyMeasurable_rep) fun s _ ↦ by
      change ‖(u.rep s).1.1‖ ≤ N_max
      rw [Real.norm_of_nonneg (u.rep s).1.2.1]; exact (u.rep s).1.2.2
    have heq : (fun s ↦ χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 1) =
        fun s ↦ χ (y s) * (θ.s_nr * immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) /
          denomN s - θ.mu_n * y s 1) + χ (y s) * (Subtype.val ∘ Prod.fst) (u.rep s) :=
      funext fun s ↦ by
        rw [immuneVectorField_one_eq, controlOfPair_zero]
        change χ (y s) * (_ + (u.rep s).1.1) = _ + χ (y s) * (u.rep s).1.1
        dsimp only [denomN]; ring
    rw [heq]; exact h1.add h2
  have hN_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ y t 1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hN₁⟩ := hnot
    obtain ⟨t₀, ht₀, hN_t₀, hN_neg_on⟩ :=
      exit_time_zero ht₁.1 (hy0 1 ▸ hx₀ 1) ((hyc 1).mono (Icc_subset_Icc_right ht₁.2)) hN₁
    have hdenomN_t₀ : θ.mu_nr / 2 < denomN t₀ := by
      have hR0 : 0 ≤ immuneR θ (y t₀ 0) (y t₀ 1) (y t₀ 2) (y t₀ 3) := by
        rw [immuneR_apply]
        apply hillInhibition_nonneg
        have hp0 := hP_nonneg t₀ ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩
        have hd0 := hD_nonneg t₀ ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩
        have hknp := θ.k_np_pos.le; have hknd := θ.k_nd_pos.le
        rw [hN_t₀]; nlinarith
      have hmunr := θ.mu_nr_pos; dsimp only [denomN]; linarith
    have hev : ∀ᶠ s in 𝓝[Icc t₀ t₁] t₀, θ.mu_nr / 2 < denomN s := by
      have hsub : Icc t₀ t₁ ⊆ Icc 0 t_f :=
        fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
      exact ((hdenomN_cont t₀ ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩).mono hsub)
        (Ioi_mem_nhds hdenomN_t₀)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev
    let t₂ : ℝ := min t₁ (t₀ + δ / 2)
    have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀.2 (by linarith)
    have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
    let L_N : ℝ := 2 * θ.s_nr * θ.k_nn / θ.mu_nr + θ.mu_n
    have hfN_sol_t₀ : ∀ t ∈ Icc t₀ t₂, y t 1 = y t₀ 1 +
        ∫ s in t₀..t, χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 1 := by
      intro t ht
      have ht_ab : t ∈ Icc 0 t_f := ⟨ht₀.1.trans ht.1, (ht.2.trans ht₂_le_t₁).trans ht₁.2⟩
      have ht₀_ab : t₀ ∈ Icc 0 t_f := ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩
      rw [hy_sol t ht_ab 1, hy_sol t₀ ht₀_ab 1, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1).mpr
            (hfN_int.mono_set (Icc_subset_Icc_right ht₀_ab.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hfN_int.mono_set (Icc_subset_Icc ht₀_ab.1 ht_ab.2)))]
    have hN_ge_t₂ : 0 ≤ y t₂ 1 := by
      refine caratheodory_nonneg_of_add_mul_nonneg (c := -L_N) ht₀_lt_t₂.le (by rw [hN_t₀])
        (hfN_int.mono_set (Icc_subset_Icc ht₀.1 (ht₂_le_t₁.trans ht₁.2)))
        hfN_sol_t₀ ?_ t₂ (right_mem_Icc.mpr ht₀_lt_t₂.le)
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with s hs
      have hs_Icc : s ∈ Icc 0 t_f := ⟨ht₀.1.trans hs.1, (hs.2.trans ht₂_le_t₁).trans ht₁.2⟩
      have hs_N_nonpos : y s 1 ≤ 0 := by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · rw [hN_t₀]
        · exact (hN_neg_on s ⟨hgt, hs.2.trans ht₂_le_t₁⟩).le
      have hs_denom : θ.mu_nr / 2 < denomN s := by
        refine hδ_ball ⟨?_, ⟨hs.1, hs.2.trans ht₂_le_t₁⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2.trans (min_le_right t₁ (t₀ + δ / 2))]
      have hR_ge : θ.k_nn * y s 1 ≤ immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) := by
        rw [immuneR_apply, hillInhibition_apply]
        have hlin : θ.k_nn * y s 1 ≤ θ.k_np * y s 0 + θ.k_nn * y s 1 + θ.k_nd * y s 2 := by
          have := mul_nonneg θ.k_np_pos.le (hP_nonneg s hs_Icc)
          have := mul_nonneg θ.k_nd_pos.le (hD_nonneg s hs_Icc); linarith
        have hden1 : (1 : ℝ) ≤ 1 + (y s 3 / θ.c_inf) ^ 2 := by
          have : 0 ≤ (y s 3 / θ.c_inf) ^ 2 := sq_nonneg _; linarith
        have hmul : θ.k_nn * y s 1 * (1 + (y s 3 / θ.c_inf) ^ 2) ≤ θ.k_nn * y s 1 := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos θ.k_nn_pos.le hs_N_nonpos]
        rw [le_div_iff₀ (by positivity)]; linarith
      have hfrac_ge : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * y s 1 ≤
          θ.s_nr * immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) / denomN s := by
        have hden_pos : 0 < denomN s := lt_trans (by have := θ.mu_nr_pos; positivity) hs_denom
        rw [le_div_iff₀ hden_pos]
        have hnum_nonpos : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * y s 1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (by have := θ.s_nr_pos; have := θ.k_nn_pos; have := θ.mu_nr_pos; positivity)
            hs_N_nonpos
        have h1 : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * y s 1 * denomN s ≤
            2 * θ.s_nr * θ.k_nn / θ.mu_nr * y s 1 * (θ.mu_nr / 2) :=
          mul_le_mul_of_nonpos_left hs_denom.le hnum_nonpos
        have h2 : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * y s 1 * (θ.mu_nr / 2) =
            θ.s_nr * (θ.k_nn * y s 1) := by field_simp [θ.mu_nr_pos.ne']
        have h3 : θ.s_nr * (θ.k_nn * y s 1) ≤
            θ.s_nr * immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) :=
          mul_le_mul_of_nonneg_left hR_ge θ.s_nr_pos.le
        linarith
      rw [immuneVectorField_one_eq]; dsimp only [denomN] at hfrac_ge
      have hup : 0 ≤ controlOfPair (u.rep s) 0 := by
        rw [controlOfPair_zero]; exact (u.rep s).1.2.1
      have hχ0 := hχ_nn (y s); have hχ1 := hχ_le (y s)
      have hLN_nonpos : L_N * y s 1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (by have := θ.s_nr_pos; have := θ.k_nn_pos; have := θ.mu_nr_pos
              have := θ.mu_n_pos; positivity) hs_N_nonpos
      have hdrift_ge : L_N * y s 1 ≤
          θ.s_nr * immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) /
            (θ.mu_nr + immuneR θ (y s 0) (y s 1) (y s 2) (y s 3)) - θ.mu_n * y s 1 := by
        have hmu_le : 0 ≤ -θ.mu_n * y s 1 :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr θ.mu_n_pos.le) hs_N_nonpos
        have h_eq : (2 * θ.s_nr * θ.k_nn / θ.mu_nr + θ.mu_n) * y s 1 =
            2 * θ.s_nr * θ.k_nn / θ.mu_nr * y s 1 + θ.mu_n * y s 1 := by ring
        dsimp only [L_N]; rw [h_eq]; linarith
      have h_ineq : χ (y s) * (L_N * y s 1) ≤
          χ (y s) * (θ.s_nr * immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) /
            (θ.mu_nr + immuneR θ (y s 0) (y s 1) (y s 2) (y s 3)) - θ.mu_n * y s 1) :=
        mul_le_mul_of_nonneg_left hdrift_ge hχ0
      have h_scale : L_N * y s 1 ≤ χ (y s) * (L_N * y s 1) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hχ1) hLN_nonpos]
      nlinarith [mul_nonneg hχ0 hup]
    exact not_lt_of_ge hN_ge_t₂ (hN_neg_on t₂ ⟨ht₀_lt_t₂, ht₂_le_t₁⟩)
  have hfCa_int : IntegrableOn
      (fun s ↦ χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 3) (Icc 0 t_f) := by
    have hF_cont : ContinuousOn (fun s ↦
        hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2)) (Icc 0 t_f) := by
      have heq : (fun s ↦ hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2)) =
          fun s ↦ (y s 1 + θ.k_cnd * y s 2) / (1 + (y s 3 / θ.c_inf) ^ 2) :=
        funext fun s ↦ by rw [hillInhibition_apply]
      rw [heq]
      exact ((hyc 1).add ((hyc 2).const_mul θ.k_cnd)).div
        (continuousOn_const.add (((hyc 3).div_const θ.c_inf).pow 2))
        fun s _ ↦ by positivity
    have hF_den : ∀ s ∈ Icc (0 : ℝ) t_f,
        1 + hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2) ≠ 0 := fun s hs ↦ by
      have hF : 0 ≤ hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2) :=
        hillInhibition_nonneg
          (add_nonneg (hN_nonneg s hs) (mul_nonneg θ.k_cnd_pos.le (hD_nonneg s hs)))
      linarith
    have h1 : IntegrableOn (fun s ↦ χ (y s) * (θ.s_c +
        θ.k_cn * hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2) /
          (1 + hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2)) - θ.mu_c * y s 3))
        (Icc 0 t_f) :=
      (hχy_cont.mul (((continuousOn_const.add (((hF_cont.const_mul θ.k_cn).div
        (continuousOn_const.add hF_cont) hF_den))).sub
        ((hyc 3).const_mul θ.mu_c)))).integrableOn_Icc
    have h2 := integrableOn_mul_bdd_ae hχy_cont
      ((continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
        u.aestronglyMeasurable_rep) fun s _ ↦ by
      change ‖(u.rep s).2.1‖ ≤ C_a_max
      rw [Real.norm_of_nonneg (u.rep s).2.2.1]; exact (u.rep s).2.2.2
    have heq : (fun s ↦ χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 3) =
        fun s ↦ χ (y s) * (θ.s_c +
          θ.k_cn * hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2) /
            (1 + hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2)) - θ.mu_c * y s 3) +
          χ (y s) * (Subtype.val ∘ Prod.snd) (u.rep s) :=
      funext fun s ↦ by
        rw [immuneVectorField_three_eq, controlOfPair_one]
        change χ (y s) * (_ + (u.rep s).2.1) = _ + χ (y s) * (u.rep s).2.1
        ring
    rw [heq]; exact h1.add h2
  have hCa_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ y t 3 := by
    refine caratheodory_nonneg_exit (hy0 3 ▸ hx₀ 3) hfCa_int
      (fun t ht ↦ by rw [hy0 3]; exact hy_sol t ht 3) ?_
    intro t₁ ht₁ hy₁
    obtain ⟨t₀, ht₀, hy_t₀, hy_neg_on⟩ :=
      exit_time_zero ht₁.1 (hy0 3 ▸ hx₀ 3) ((hyc 3).mono (Icc_subset_Icc_right ht₁.2)) hy₁
    refine ⟨t₀, ht₀, hy_t₀, hy_neg_on, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with s hs
    have hs_Icc : s ∈ Icc 0 t_f := ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
    have hy_nonpos : y s 3 ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [hy_t₀]
      · exact (hy_neg_on s ⟨hgt, hs.2⟩).le
    rw [immuneVectorField_three_eq]
    have hχ0 := hχ_nn (y s)
    have hlin : 0 ≤ y s 1 + θ.k_cnd * y s 2 := by
      have := hN_nonneg s hs_Icc; have := hD_nonneg s hs_Icc; have := θ.k_cnd_pos.le; positivity
    have hF := hillInhibition_nonneg (c_inf := θ.c_inf) (C_a := y s 3) hlin
    have hua : 0 ≤ controlOfPair (u.rep s) 1 := by
      rw [controlOfPair_one]; exact (u.rep s).2.2.1
    have hsc := θ.s_c_pos.le; have hkcn := θ.k_cn_pos.le; have hmuc := θ.mu_c_pos.le
    have hterm_nn : 0 ≤ θ.s_c + θ.k_cn * hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2) /
        (1 + hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2)) +
        controlOfPair (u.rep s) 1 := by positivity
    have hmu_nonneg : 0 ≤ -(θ.mu_c * y s 3) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hmuc hy_nonpos)
    exact mul_nonneg hχ0 (by linarith)
  have hP_le : ∀ t ∈ Icc (0 : ℝ) t_f, y t 0 ≤ stateUpperBounds θ x₀ t_f N_max C_a_max 0 := by
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun s ↦ y s 0) (k := fun _ ↦ θ.k_pg) (C := x₀ 0 + 1)
      (hyc 0) (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ θ.k_pg_pos.le) ?_
    · intro t ht
      refine (hgr t ht).trans ?_; rw [stateUpperBounds_zero]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 θ.k_pg_pos.le)) (by linarith [hx₀ 0])
    · intro t ht; rw [hy_sol t ht 0]
      have hle : (∫ s in (0 : ℝ)..t,
            χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 0) ≤
          ∫ s in (0 : ℝ)..t, θ.k_pg * y s 0 := by
        refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ ?_
        · have hfn : (fun s ↦ χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 0) =
              fun s ↦ χ (y s) * (θ.k_pg * y s 0 * (1 - y s 0 / θ.p_inf) -
                θ.k_pm * θ.s_m * y s 0 / (θ.mu_m + θ.k_mp * y s 0) -
                θ.k_pn * hillInhibition θ.c_inf (y s 3) (y s 1) * y s 0) :=
            funext fun s ↦ by rw [immuneVectorField_zero_eq]
          rw [hfn]
          have hP_rhs_cont : ContinuousOn (fun s ↦ χ (y s) *
              (θ.k_pg * y s 0 * (1 - y s 0 / θ.p_inf) -
                θ.k_pm * θ.s_m * y s 0 / (θ.mu_m + θ.k_mp * y s 0) -
                θ.k_pn * hillInhibition θ.c_inf (y s 3) (y s 1) * y s 0)) (Icc 0 t_f) :=
            hχy_cont.mul (((((hyc 0).const_mul θ.k_pg).mul
              (continuousOn_const.sub ((hyc 0).div_const θ.p_inf))).sub
              (((hyc 0).const_mul (θ.k_pm * θ.s_m)).div
                (continuousOn_const.add ((hyc 0).const_mul θ.k_mp))
                fun s hs ↦ ((isSafeImmuneState_iff _ _).mp (hsafe_y s hs)).1)).sub
              ((hF_ca_cont.const_mul θ.k_pn).mul (hyc 0)))
          have hsub := hP_rhs_cont.mono (Icc_subset_Icc_right ht.2)
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
          exact hsub.integrableOn_Icc
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
          exact (((hyc 0).const_mul θ.k_pg).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
        · intro s hs
          have hs' : s ∈ Icc 0 t_f := ⟨hs.1, hs.2.trans ht.2⟩
          rw [immuneVectorField_zero_eq]
          have hP0 := hP_nonneg s hs'; have hN0 := hN_nonneg s hs'
          have hkpg := θ.k_pg_pos.le; have hpinf := θ.p_inf_pos
          have hkpm := θ.k_pm_pos.le; have hsm := θ.s_m_pos.le
          have hmum := θ.mu_m_pos; have hkmp := θ.k_mp_pos.le; have hkpn := θ.k_pn_pos.le
          have hF := hillInhibition_nonneg (c_inf := θ.c_inf) (C_a := y s 3) hN0
          have h1 : 0 ≤ θ.k_pg * y s 0 ^ 2 / θ.p_inf := by positivity
          have h2 : 0 ≤ θ.k_pm * θ.s_m * y s 0 / (θ.mu_m + θ.k_mp * y s 0) := by positivity
          have h3 : 0 ≤ θ.k_pn * hillInhibition θ.c_inf (y s 3) (y s 1) * y s 0 := by positivity
          have hvf_le : θ.k_pg * y s 0 * (1 - y s 0 / θ.p_inf) -
              θ.k_pm * θ.s_m * y s 0 / (θ.mu_m + θ.k_mp * y s 0) -
              θ.k_pn * hillInhibition θ.c_inf (y s 3) (y s 1) * y s 0 ≤ θ.k_pg * y s 0 := by
            have hlin : θ.k_pg * y s 0 * (1 - y s 0 / θ.p_inf) =
                θ.k_pg * y s 0 - θ.k_pg * y s 0 ^ 2 / θ.p_inf := by ring
            linarith
          have hχ0 := hχ_nn (y s); have hχ1 := hχ_le (y s)
          nlinarith [mul_nonneg hkpg hP0]
      linarith
  have hN_le : ∀ t ∈ Icc (0 : ℝ) t_f, y t 1 ≤ stateUpperBounds θ x₀ t_f N_max C_a_max 1 := by
    intro t ht; rw [hy_sol t ht 1]
    have hint : (∫ s in (0 : ℝ)..t,
          χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 1) ≤
        ∫ _ in (0 : ℝ)..t, (θ.s_nr + N_max) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1
        ((hfN_int.mono_set
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable)
        intervalIntegrable_const ?_
      change ∀ᵐ s ∂volume.restrict (Icc 0 t),
        χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 1 ≤ θ.s_nr + N_max
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with s hs
      have hs' : s ∈ Icc 0 t_f := ⟨hs.1, hs.2.trans ht.2⟩
      rw [immuneVectorField_one_eq]
      have hR : 0 ≤ immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) := by
        rw [immuneR_apply]
        refine hillInhibition_nonneg ?_
        have := hP_nonneg s hs'; have := hN_nonneg s hs'; have := hD_nonneg s hs'
        have := θ.k_np_pos.le; have := θ.k_nn_pos.le; have := θ.k_nd_pos.le; positivity
      have hmunr := θ.mu_nr_pos; have hsnr := θ.s_nr_pos.le
      have hquot : θ.s_nr * immuneR θ (y s 0) (y s 1) (y s 2) (y s 3) /
          (θ.mu_nr + immuneR θ (y s 0) (y s 1) (y s 2) (y s 3)) ≤ θ.s_nr := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hmun_y : 0 ≤ θ.mu_n * y s 1 := mul_nonneg θ.mu_n_pos.le (hN_nonneg s hs')
      have hup : controlOfPair (u.rep s) 0 ≤ N_max := by
        rw [controlOfPair_zero]; exact (u.rep s).1.2.2
      have hχ0 := hχ_nn (y s); have hχ1 := hχ_le (y s)
      nlinarith [hN.le]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    rw [stateUpperBounds_one]; nlinarith [ht.2, θ.s_nr_pos.le, hN.le]
  have hD_le : ∀ t ∈ Icc (0 : ℝ) t_f, y t 2 ≤ stateUpperBounds θ x₀ t_f N_max C_a_max 2 := by
    intro t ht; rw [hy_sol t ht 2]
    have hint : (∫ s in (0 : ℝ)..t,
          χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 2) ≤
        ∫ _ in (0 : ℝ)..t, θ.k_dn := by
      refine intervalIntegral.integral_mono_on ht.1 ?_ intervalIntegrable_const ?_
      · have hfn : (fun s ↦ χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 2) =
            fun s ↦ χ (y s) * (θ.k_dn * (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6 /
              (θ.x_dn ^ 6 + (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6) - θ.mu_d * y s 2) :=
          funext fun s ↦ by rw [immuneVectorField_two_eq]
        rw [hfn, intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        have hden : ∀ s ∈ Icc (0 : ℝ) t_f,
            θ.x_dn ^ 6 + hillInhibition θ.c_inf (y s 3) (y s 1) ^ 6 ≠ 0 := fun s _ ↦ by
          have hxdn : 0 < θ.x_dn ^ 6 := pow_pos θ.x_dn_pos 6
          have h6 : 0 ≤ hillInhibition θ.c_inf (y s 3) (y s 1) ^ 6 :=
            Even.pow_nonneg (by decide : Even 6) _
          linarith
        exact ((hχy_cont.mul ((((hF_ca_cont.pow 6).const_mul θ.k_dn).div
          (continuousOn_const.add (hF_ca_cont.pow 6)) hden).sub
          ((hyc 2).const_mul θ.mu_d))).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
      · intro s hs
        have hs' : s ∈ Icc 0 t_f := ⟨hs.1, hs.2.trans ht.2⟩
        rw [immuneVectorField_two_eq]
        have h6 : 0 ≤ (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6 :=
          Even.pow_nonneg (by decide : Even 6) _
        have hxdn : 0 < θ.x_dn ^ 6 := pow_pos θ.x_dn_pos 6
        have hkdn := θ.k_dn_pos.le
        have hquot : θ.k_dn * (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6 /
            (θ.x_dn ^ 6 + (hillInhibition θ.c_inf (y s 3) (y s 1)) ^ 6) ≤ θ.k_dn := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hmud_y : 0 ≤ θ.mu_d * y s 2 := mul_nonneg θ.mu_d_pos.le (hD_nonneg s hs')
        have hχ0 := hχ_nn (y s); have hχ1 := hχ_le (y s)
        nlinarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    rw [stateUpperBounds_two]; nlinarith [ht.2, θ.k_dn_pos.le]
  have hCa_le : ∀ t ∈ Icc (0 : ℝ) t_f, y t 3 ≤ stateUpperBounds θ x₀ t_f N_max C_a_max 3 := by
    intro t ht; rw [hy_sol t ht 3]
    have hint : (∫ s in (0 : ℝ)..t,
          χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 3) ≤
        ∫ _ in (0 : ℝ)..t, (θ.s_c + θ.k_cn + C_a_max) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1
        ((hfCa_int.mono_set
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable)
        intervalIntegrable_const ?_
      change ∀ᵐ s ∂volume.restrict (Icc 0 t),
        χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) 3 ≤
          θ.s_c + θ.k_cn + C_a_max
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with s hs
      have hs' : s ∈ Icc 0 t_f := ⟨hs.1, hs.2.trans ht.2⟩
      rw [immuneVectorField_three_eq]
      have hlin : 0 ≤ y s 1 + θ.k_cnd * y s 2 := by
        have := hN_nonneg s hs'; have := hD_nonneg s hs'; have := θ.k_cnd_pos.le; positivity
      have hF := hillInhibition_nonneg (c_inf := θ.c_inf) (C_a := y s 3) hlin
      have hquot : θ.k_cn * hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2) /
          (1 + hillInhibition θ.c_inf (y s 3) (y s 1 + θ.k_cnd * y s 2)) ≤ θ.k_cn := by
        have hkcn := θ.k_cn_pos.le
        calc _ ≤ θ.k_cn * 1 := by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hill_div_le_one _ hF) hkcn
          _ = θ.k_cn := mul_one _
      have hmuc_y : 0 ≤ θ.mu_c * y s 3 := mul_nonneg θ.mu_c_pos.le (hCa_nonneg s hs')
      have hua : controlOfPair (u.rep s) 1 ≤ C_a_max := by
        rw [controlOfPair_one]; exact (u.rep s).2.2.2
      have hχ0 := hχ_nn (y s); have hχ1 := hχ_le (y s)
      nlinarith [θ.s_c_pos.le, θ.k_cn_pos.le, hCa.le]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    rw [stateUpperBounds_three]; nlinarith [ht.2, θ.s_c_pos.le, θ.k_cn_pos.le, hCa.le]
  intro t ht i
  match i with
  | 0 => exact ⟨hP_nonneg t ht, hP_le t ht⟩
  | 1 => exact ⟨hN_nonneg t ht, hN_le t ht⟩
  | 2 => exact ⟨hD_nonneg t ht, hD_le t ht⟩
  | 3 => exact ⟨hCa_nonneg t ht, hCa_le t ht⟩

/-- Unified Carathéodory box-invariance theorem for any continuous cutoff `χ : (Fin 4 → ℝ) → ℝ`
with `0 ≤ χ ≤ 1`: every continuous integral solution starting at `x₀ ≥ 0` automatically remains
non-negative and bounded by `stateUpperBounds θ x₀ t_f N_max C_a_max`. -/
theorem caratheodory_cutoff_mem_bounds (θ : ImmuneParams) {t_f N_max C_a_max : ℝ}
    (htf : 0 < t_f) (hN : 0 < N_max) (hCa : 0 < C_a_max)
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i)
    (u : Dynamics.EkelandControl 0 t_f (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max))
    {χ : (Fin 4 → ℝ) → ℝ} (hχ_cont : Continuous χ)
    (hχ_nn : ∀ y, 0 ≤ χ y) (hχ_le : ∀ y, χ y ≤ 1)
    {y : ℝ → Fin 4 → ℝ} (hy_cont : ContinuousOn y (Icc 0 t_f))
    (hy_sol : ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      y t i = x₀ i +
        ∫ s in (0 : ℝ)..t, χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) i) :
    ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      y t i ∈ Icc 0 (stateUpperBounds θ x₀ t_f N_max C_a_max i) := by
  let M_vec := stateUpperBounds θ x₀ t_f N_max C_a_max
  let δ := safeMargin θ
  have hδ := safeMargin_pos θ
  have hbox_safe : ∀ z : Fin 4 → ℝ, z ∈ safeBox M_vec δ → IsSafeImmuneState θ z :=
    fun z hz ↦ isSafeImmuneState_of_neg_margin_le θ fun i ↦ ((mem_safeBox_iff M_vec δ z).mp hz i).1
  have hy0_mem : ∀ i : Fin 4, y 0 i ∈ Icc 0 (M_vec i) := fun i ↦ by
    have hy0i : y 0 i = x₀ i := by simpa using hy_sol 0 (left_mem_Icc.mpr htf.le) i
    rw [hy0i]; refine ⟨hx₀ i, ?_⟩
    have h0le := stateUpperBounds_mono θ hx₀ htf.le hN.le hCa.le i
    have h0x : x₀ i ≤ stateUpperBounds θ x₀ 0 N_max C_a_max i := by
      match i with
      | 0 => rw [stateUpperBounds_zero, mul_zero, Real.exp_zero, mul_one]; linarith
      | 1 => rw [stateUpperBounds_one, mul_zero, add_zero]; linarith
      | 2 => rw [stateUpperBounds_two, mul_zero, add_zero]; linarith
      | 3 => rw [stateUpperBounds_three, mul_zero, add_zero]; linarith
    exact h0x.trans h0le
  have hy_in_safeBox : ∀ t ∈ Icc 0 t_f, y t ∈ safeBox M_vec δ := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hy₁_not⟩ := hnot
    let T : Set ℝ := {s ∈ Icc 0 t_f | y s ∉ safeBox M_vec δ}
    have hT_ne : T.Nonempty := ⟨t₁, ht₁, hy₁_not⟩
    have hT_bdd : BddBelow T := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t_star : ℝ := sInf T
    have ht_star_Icc : t_star ∈ Icc 0 t_f :=
      ⟨le_csInf hT_ne fun _ hs ↦ hs.1.1, (csInf_le hT_bdd ⟨ht₁, hy₁_not⟩).trans ht₁.2⟩
    have hy_before : ∀ s ∈ Ico 0 t_star, y s ∈ safeBox M_vec δ := fun s hs ↦ by
      by_contra hns
      exact not_lt_of_ge (csInf_le hT_bdd ⟨⟨hs.1, hs.2.le.trans ht_star_Icc.2⟩, hns⟩) hs.2
    have hy_t_star_box : y t_star ∈ safeBox M_vec δ := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, mem_safeBox_iff]; intro i
        exact ⟨by linarith [(hy0_mem i).1], by linarith [(hy0_mem i).2]⟩
      · have hlim : Tendsto y (𝓝[Ico 0 t_star] t_star) (𝓝 (y t_star)) :=
          ((hy_cont t_star ht_star_Icc).tendsto).mono_left
            (nhdsWithin_mono t_star fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht_star_Icc.2⟩)
        have hne : NeBot (𝓝[Ico 0 t_star] t_star) := mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico hpos.ne]; exact right_mem_Icc.mpr hpos.le)
        exact (isCompact_safeBox M_vec δ).isClosed.mem_of_tendsto hlim
          (eventually_mem_nhdsWithin.mono hy_before)
    have hy_t_star_bounds : ∀ i : Fin 4, y t_star i ∈ Icc 0 (M_vec i) := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0]; exact hy0_mem
      · have hu_sub : AEStronglyMeasurable (fun s ↦ u.rep s) (volume.restrict (Icc 0 t_star)) :=
          u.aestronglyMeasurable_rep.mono_measure
            (Measure.restrict_mono (Icc_subset_Icc_right ht_star_Icc.2) le_rfl)
        have hsub := immune_traj_mem_bounds_of_safe θ hpos hN hCa hx₀
          (Dynamics.EkelandControl.mk (fun s ↦ u.rep s) hu_sub)
          hχ_cont hχ_nn hχ_le (hy_cont.mono (Icc_subset_Icc_right ht_star_Icc.2))
          (fun s hs ↦ hbox_safe (y s) (by
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · exact hy_t_star_box
            · exact hy_before s ⟨hs.1, hlt⟩))
          (fun t ht i ↦ by
            have hsol_t := hy_sol t ⟨ht.1, ht.2.trans ht_star_Icc.2⟩ i
            rw [hsol_t]; congr 1
            refine intervalIntegral.integral_congr_ae ?_
            have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t_star),
                (Dynamics.EkelandControl.mk (fun s ↦ u.rep s) hu_sub).rep s = u.rep s :=
              Dynamics.EkelandControl.rep_mk_ae (fun s ↦ u.rep s) hu_sub
            rw [ae_restrict_iff' measurableSet_Icc] at hae
            filter_upwards [hae] with s hs hst
            rw [uIoc_of_le ht.1] at hst; rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩])
          t_star (right_mem_Icc.mpr hpos.le)
        intro i
        exact ⟨(hsub i).1, (hsub i).2.trans
          (stateUpperBounds_mono θ hx₀ ht_star_Icc.2 hN.le hCa.le i)⟩
    let U_open : Set (Fin 4 → ℝ) := Set.univ.pi fun i : Fin 4 ↦ Ioo (-δ) (M_vec i + δ)
    have hev_U : ∀ᶠ s in 𝓝[Icc 0 t_f] t_star, y s ∈ U_open :=
      (hy_cont t_star ht_star_Icc) ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
        fun i _ ↦ ⟨by linarith [(hy_t_star_bounds i).1], by linarith [(hy_t_star_bounds i).2]⟩)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev_U
    obtain ⟨η, hη_pos, hη_ball⟩ := hev_U
    have hlow : ∀ s ∈ T, t_star + η / 2 ≤ s := fun s hsT ↦ by
      by_contra hlt; push Not at hlt
      have hmem_ball : s ∈ Metric.ball t_star η := by
        rw [Metric.mem_ball, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (csInf_le hT_bdd hsT))]; linarith
      exact hsT.2 ((mem_safeBox_iff M_vec δ _).mpr fun i ↦
        Ioo_subset_Icc_self ((hη_ball ⟨hmem_ball, hsT.1⟩) i trivial))
    linarith [le_csInf hT_ne hlow]
  exact immune_traj_mem_bounds_of_safe θ htf hN hCa hx₀ u hχ_cont hχ_nn hχ_le hy_cont
    (fun s hs ↦ hbox_safe (y s) (hy_in_safeBox s hs)) hy_sol

/-- **A priori positive-octant and box invariance (Assumptions 1–2)** for any Carathéodory solution
of `immuneVectorField` starting at `x₀ ≥ 0` under controls in `[0, N_max] × [0, C_a_max]`. -/
theorem caratheodory_positiveOctant_mem_bounds (θ : ImmuneParams) {t_f N_max C_a_max : ℝ}
    (htf : 0 < t_f) (hN : 0 < N_max) (hCa : 0 < C_a_max)
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i)
    (u : Dynamics.EkelandControl 0 t_f (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max))
    {x : ℝ → Fin 4 → ℝ} (hx_cont : ContinuousOn x (Icc 0 t_f))
    (hx_sol : ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      x t i = x₀ i +
        ∫ s in (0 : ℝ)..t, immuneVectorField θ (x s) (controlOfPair (u.rep s)) i) :
    ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      x t i ∈ Icc 0 (stateUpperBounds θ x₀ t_f N_max C_a_max i) := by
  refine caratheodory_cutoff_mem_bounds θ htf hN hCa hx₀ u
    (χ := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hx_cont ?_
  intro t ht i; simpa only [one_mul] using hx_sol t ht i

/-- Along any trajectory of the cutoff-augmented system `augImmuneField` starting at `(x₀, 0)` with
`x₀ ≥ 0`, its four-state projection remains inside `[0, M_vec 0] × ⋯ × [0, M_vec 3]`. -/
theorem caratheodory_aug_proj_mem_bounds (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {t_f N_max C_a_max : ℝ} (htf : 0 < t_f) (hN : 0 < N_max) (hCa : 0 < C_a_max)
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i)
    {M_reg L_reg : ℝ}
    (hf_reg : Dynamics.IsRegularControlField
      (@augImmuneField θ w (stateUpperBounds θ x₀ t_f N_max C_a_max)
        (stateUpperBounds_pos θ hx₀ htf hN hCa) N_max C_a_max) M_reg L_reg)
    (u : Dynamics.EkelandControl 0 t_f (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max)) :
    ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      state4OfAugCLM (Dynamics.controlTraj hf_reg htf.le
        (WithLp.toLp 2 (Fin.lastCases 0 x₀)) u t) i ∈
        Icc 0 (stateUpperBounds θ x₀ t_f N_max C_a_max i) := by
  let Y₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (Fin.lastCases 0 x₀)
  let Y := Dynamics.controlTraj hf_reg htf.le Y₀ u
  let y : ℝ → Fin 4 → ℝ := fun t ↦ state4OfAugCLM (Y t)
  have hy_cont : ContinuousOn y (Icc 0 t_f) :=
    state4OfAugCLM.continuous.comp_continuousOn
      (Dynamics.continuousOn_controlTraj hf_reg htf.le Y₀ u)
  have hy_sol : ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      y t i = x₀ i + ∫ s in (0 : ℝ)..t,
        boxCutoff (stateUpperBounds θ x₀ t_f N_max C_a_max) (safeMargin θ)
          (stateUpperBounds_pos θ hx₀ htf hN hCa) (safeMargin_pos θ) (y s) *
          immuneVectorField θ (y s) (controlOfPair (u.rep s)) i := by
    intro t ht i
    have hcoord := congrArg (fun Z : EuclideanSpace ℝ (Fin 5) ↦ state4OfAugCLM Z i)
      (Dynamics.controlTraj_eq_add_intervalIntegral hf_reg htf.le Y₀ u t ht)
    let L_i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp state4OfAugCLM
    have hint_eq : ∫ s in (0 : ℝ)..t, L_i (augImmuneField θ w
          (stateUpperBounds θ x₀ t_f N_max C_a_max)
          (stateUpperBounds_pos θ hx₀ htf hN hCa) (Y s, u.rep s)) =
        L_i (∫ s in (0 : ℝ)..t, augImmuneField θ w
          (stateUpperBounds θ x₀ t_f N_max C_a_max)
          (stateUpperBounds_pos θ hx₀ htf hN hCa) (Y s, u.rep s)) := by
      refine L_i.intervalIntegral_comp_comm ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact ((hf_reg.isCaratheodoryLipschitzOn_control htf.le
        u.aestronglyMeasurable_rep).integrableOn_comp
        (Dynamics.continuousOn_controlTraj hf_reg htf.le Y₀ u)).mono_set
        (Icc_subset_Icc_right ht.2)
    have hL_eval : L_i (∫ s in (0 : ℝ)..t, augImmuneField θ w
          (stateUpperBounds θ x₀ t_f N_max C_a_max)
          (stateUpperBounds_pos θ hx₀ htf hN hCa) (Y s, u.rep s)) =
        state4OfAugCLM (∫ s in (0 : ℝ)..t, augImmuneField θ w
          (stateUpperBounds θ x₀ t_f N_max C_a_max)
          (stateUpperBounds_pos θ hx₀ htf hN hCa) (Y s, u.rep s)) i := by rfl
    have hL_pt : ∀ s : ℝ, L_i (augImmuneField θ w
          (stateUpperBounds θ x₀ t_f N_max C_a_max)
          (stateUpperBounds_pos θ hx₀ htf hN hCa) (Y s, u.rep s)) =
        boxCutoff (stateUpperBounds θ x₀ t_f N_max C_a_max) (safeMargin θ)
          (stateUpperBounds_pos θ hx₀ htf hN hCa) (safeMargin_pos θ) (y s) *
          immuneVectorField θ (y s) (controlOfPair (u.rep s)) i := fun s ↦ by
      dsimp only [L_i]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, state4OfAugCLM_apply,
        augImmuneField_castSucc]
    have hy0_eq : state4OfAugCLM Y₀ i = x₀ i := by
      rw [state4OfAugCLM_apply]; dsimp only [Y₀]
      change Fin.lastCases 0 x₀ i.castSucc = x₀ i
      rw [Fin.lastCases_castSucc]
    change state4OfAugCLM (Y t) i = _
    rw [hcoord, map_add, Pi.add_apply, hy0_eq, ← hL_eval, ← hint_eq]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ hL_pt s
  exact caratheodory_cutoff_mem_bounds θ htf hN hCa hx₀ u
    (contDiff_boxCutoff _ _ _ _).continuous
    (boxCutoff_nonneg _ _ _ _) (boxCutoff_le_one _ _ _ _) hy_cont hy_sol

end Papers.arxiv_1610_06655
