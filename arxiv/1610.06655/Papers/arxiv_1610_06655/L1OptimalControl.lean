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

public import Papers.arxiv_1610_06655.CaratheodoryBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `L¹` Optimal Control Characterization (`Theorem 1`)

Proof of **Theorem 1** (`optimalControl_characterization`) for the linear (`L¹`-type) immune
optimal control problem on `[0, t_f]`, deriving the backward costate differential and integral
equations, terminal transversality `λ(t_f) = (1, 1, 1, 1)`, and almost-everywhere bang-bang
switching law from `Dynamics.pontryagin_maximum_principle_fixedHorizon` and
`caratheodory_positiveOctant_mem_bounds` (`Assumptions 1–2`).

## Main declarations

- `Papers.arxiv_1610_06655.optimalControl_characterization`: **Theorem 1** (existence of an
  absolutely continuous costate trajectory `λ` satisfying `λ(t_f) = (1, 1, 1, 1)`,
  `λ̇(t) = -∇_x H(x*(t), u*(t), λ(t))` on `(0, t_f)` and `Icc 0 t_f`, and the almost-everywhere
  bang-bang control law in terms of `φ₁ = b₁ + λ₂` and `φ₂ = b₂ + λ₄`).

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 4.1, **Theorem 1** (equations `(11)`–`(22)`, lines 389–462):
  `optimalControl_characterization`.

## Formalization notes

In Section 4.1, the unnumbered `λ̇₂` display between equations `(11)` and `(12)` (lines 394–397),
equation `(12)` (lines 400–404), and equation `(13)` (lines 406–409) contain minor sign and factor
slips when differentiating rational terms by hand; `l1AdjointRhs` matches `-∇_x H` via
`l1AdjointRhs_eq_neg_fderiv_hamiltonian`. See `README.md` (`## Formalization Notes`).
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1610_06655

/-- **Theorem 1 (`\label{Eq:adj1}`–`\label{Eq:adj4}`, `(11)`–`(22)`): Characterization of the `L¹`
optimal control.**
Given an admissible control `uStar` on `[0, t_f]` (`0 < t_f`) with continuous state trajectory
`xStar` solving the immune ODEs from `x₀ ≥ 0` that minimizes `l1BolzaCost` over all admissible
controls with non-negative trajectories starting at `x₀`, non-negativity and a priori box bounds
hold automatically by `caratheodory_positiveOctant_mem_bounds`, and there exists an absolutely
continuous costate trajectory `λ : ℝ → Fin 4 → ℝ` satisfying:
1. terminal transversality `λ(t_f) = (1, 1, 1, 1)` (`(14)`),
2. backward integral equation `λ(t) = (1, 1, 1, 1) - ∫_t^{t_f} l1AdjointRhs θ w (x*(s)) (λ(s)) ds`,
3. classical costate ODE `λ̇(t) = -∇_x H(x*(t), u*(t), λ(t))` within `[0, t_f]` and on `(0, t_f)`,
4. almost-everywhere bang-bang switching law (`(15)`–`(22)`) in `φ₁ = b₁ + λ₂` and
   `φ₂ = b₂ + λ₄`. -/
theorem optimalControl_characterization (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {t_f N_max C_a_max : ℝ} (htf : 0 < t_f) (hN : 0 < N_max) (hCa : 0 < C_a_max)
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i)
    (uStar : Dynamics.EkelandControl 0 t_f (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max))
    (xStar : ℝ → Fin 4 → ℝ)
    (hxStar_cont : ContinuousOn xStar (Icc 0 t_f))
    (hxStar_sol : ∀ t ∈ Icc 0 t_f, ∀ i : Fin 4,
      xStar t i = x₀ i +
        ∫ s in (0 : ℝ)..t, immuneVectorField θ (xStar s) (controlOfPair (uStar.rep s)) i)
    (h_min : ∀ (u : Dynamics.EkelandControl 0 t_f (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max))
      (x : ℝ → Fin 4 → ℝ),
      ContinuousOn x (Icc 0 t_f) →
      x 0 = x₀ →
      (∀ t ∈ Icc 0 t_f, ∀ i : Fin 4,
        x t i = x₀ i +
          ∫ s in (0 : ℝ)..t, immuneVectorField θ (x s) (controlOfPair (u.rep s)) i) →
      (∀ t ∈ Icc 0 t_f, ∀ i : Fin 4, 0 ≤ x t i) →
      l1BolzaCost w t_f xStar (fun t ↦ controlOfPair (uStar.rep t)) ≤
        l1BolzaCost w t_f x (fun t ↦ controlOfPair (u.rep t))) :
    ∃ lam : ℝ → Fin 4 → ℝ,
      AbsolutelyContinuousOnInterval lam 0 t_f ∧
      lam t_f = (fun _ : Fin 4 ↦ (1 : ℝ)) ∧
      (∀ t ∈ Icc 0 t_f,
        lam t = (fun _ : Fin 4 ↦ (1 : ℝ)) -
          ∫ s in t..t_f, l1AdjointRhs θ w (xStar s) (lam s)) ∧
      (∀ t ∈ Icc 0 t_f,
        HasDerivWithinAt lam (l1AdjointRhs θ w (xStar t) (lam t)) (Icc 0 t_f) t) ∧
      (∀ t ∈ Ioo 0 t_f, HasDerivAt lam (l1AdjointRhs θ w (xStar t) (lam t)) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 t_f),
        (0 < switchingFunction1 w (lam t) → (uStar.rep t).1.1 = 0) ∧
        (switchingFunction1 w (lam t) < 0 → (uStar.rep t).1.1 = N_max) ∧
        (0 < switchingFunction2 w (lam t) → (uStar.rep t).2.1 = 0) ∧
        (switchingFunction2 w (lam t) < 0 → (uStar.rep t).2.1 = C_a_max) := by
  let U := Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max
  let E := EuclideanSpace ℝ (Fin 5)
  let M_vec := stateUpperBounds θ x₀ t_f N_max C_a_max
  have hM : ∀ i : Fin 4, 0 < M_vec i := stateUpperBounds_pos θ hx₀ htf hN hCa
  let δ := safeMargin θ
  have hδ := safeMargin_pos θ
  let χ : (Fin 4 → ℝ) → ℝ := boxCutoff M_vec δ hM hδ
  obtain ⟨M_reg, L_reg, hf_reg⟩ := isRegularControlField_augImmuneField θ w M_vec hM
    (N_max := N_max) (C_a_max := C_a_max)
  have hxStar_bounds : ∀ t ∈ Icc 0 t_f, ∀ i : Fin 4, xStar t i ∈ Icc 0 (M_vec i) :=
    caratheodory_positiveOctant_mem_bounds θ htf hN hCa hx₀ uStar hxStar_cont hxStar_sol
  have hxStar_nonneg : ∀ t ∈ Icc 0 t_f, ∀ i : Fin 4, 0 ≤ xStar t i :=
    fun t ht i ↦ (hxStar_bounds t ht i).1
  have hχ_xStar : ∀ t ∈ Icc 0 t_f, χ (xStar t) = 1 := fun t ht ↦
    (boxCutoff_eventuallyEq_one M_vec δ hM hδ (hxStar_bounds t ht)).eq_of_nhds
  let Y₀ : E := WithLp.toLp 2 (Fin.lastCases 0 x₀)
  let φ_term : E → ℝ := fun Y ↦ Y 0 + Y 1 + Y 2 + Y 3 + Y 4
  have hφ_grad : ∀ Y : E, HasGradientAt φ_term (WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ))) Y := by
    intro Y; rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : (fun Z : E ↦ inner ℝ (WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ))) Z) = φ_term := by
      ext Z; simp [φ_term, PiLp.inner_apply, Fin.sum_univ_five]
    rw [← hlin]; exact (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ)))).hasFDerivAt
  have hφ_cd : ContDiff ℝ 1 φ_term := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun Y ↦ (hφ_grad Y).differentiableAt, ?_⟩
    have heq : fderiv ℝ φ_term =
        fun _ : E ↦ (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ))) : E →L[ℝ] ℝ) := by
      ext Y v
      exact congrArg (fun T : E →L[ℝ] ℝ ↦ T v) (HasFDerivAt.fderiv (hφ_grad Y))
    rw [heq]; exact continuous_const
  let C_end : Set (WithLp 2 (E × E)) := WithLp.ofLp ⁻¹' (({Y₀} : Set E) ×ˢ (Set.univ : Set E))
  have hC_closed : IsClosed C_end :=
    (isClosed_singleton.prod isClosed_univ).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous
  let Y_bar_cand : ℝ → E := fun t ↦ WithLp.toLp 2 (Fin.lastCases
    (∫ s in (0 : ℝ)..t, l1RunningCost w (xStar s) (controlOfPair (uStar.rep s))) (xStar t))
  have hrun_star_int : IntegrableOn
      (fun s ↦ l1RunningCost w (xStar s) (controlOfPair (uStar.rep s))) (Icc 0 t_f) := by
    have h0 : IntegrableOn (fun s ↦ w.a₁ * xStar s 0) (Icc 0 t_f) :=
      (((continuous_apply 0).comp_continuousOn hxStar_cont).const_mul w.a₁).integrableOn_Icc
    have h1 : IntegrableOn (fun s ↦ w.a₂ * xStar s 1) (Icc 0 t_f) :=
      (((continuous_apply 1).comp_continuousOn hxStar_cont).const_mul w.a₂).integrableOn_Icc
    have h2 : IntegrableOn (fun s ↦ w.a₃ * xStar s 2) (Icc 0 t_f) :=
      (((continuous_apply 2).comp_continuousOn hxStar_cont).const_mul w.a₃).integrableOn_Icc
    have h3 : IntegrableOn (fun s ↦ w.a₄ * xStar s 3) (Icc 0 t_f) :=
      (((continuous_apply 3).comp_continuousOn hxStar_cont).const_mul w.a₄).integrableOn_Icc
    have hu0 := integrableOn_mul_bdd_ae (continuousOn_const (c := w.b₁))
      ((continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
        uStar.aestronglyMeasurable_rep) fun s _ ↦ by
      change ‖(uStar.rep s).1.1‖ ≤ N_max
      rw [Real.norm_of_nonneg (uStar.rep s).1.2.1]; exact (uStar.rep s).1.2.2
    have hu1 := integrableOn_mul_bdd_ae (continuousOn_const (c := w.b₂))
      ((continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
        uStar.aestronglyMeasurable_rep) fun s _ ↦ by
      change ‖(uStar.rep s).2.1‖ ≤ C_a_max
      rw [Real.norm_of_nonneg (uStar.rep s).2.2.1]; exact (uStar.rep s).2.2.2
    have heq : (fun s ↦ l1RunningCost w (xStar s) (controlOfPair (uStar.rep s))) =
        fun s ↦ w.a₁ * xStar s 0 + w.a₂ * xStar s 1 + w.a₃ * xStar s 2 + w.a₄ * xStar s 3 +
          w.b₁ * (Subtype.val ∘ Prod.fst) (uStar.rep s) +
          w.b₂ * (Subtype.val ∘ Prod.snd) (uStar.rep s) := by
      ext s; rw [l1RunningCost_apply, controlOfPair_zero, controlOfPair_one]; rfl
    rw [heq]; exact ((((h0.add h1).add h2).add h3).add hu0).add hu1
  have hY_cand_cont : ContinuousOn Y_bar_cand (Icc 0 t_f) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]; refine Fin.lastCases ?_ ?_
    · simp only [Fin.lastCases_last]
      have hprim :=
        ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          (x := fun t ↦ ∫ s in (0 : ℝ)..t,
            l1RunningCost w (xStar s) (controlOfPair (uStar.rep s)))
          htf.le hrun_star_int).mpr (fun _ _ ↦ by simp)).1.continuousOn
      rwa [uIcc_of_le htf.le] at hprim
    · intro i; simp only [Fin.lastCases_castSucc]
      exact (continuous_apply i).comp_continuousOn hxStar_cont
  have h4_cand : ∀ s : ℝ, state4OfAugCLM (Y_bar_cand s) = xStar s := fun s ↦ by
    ext i; simp [state4OfAugCLM_apply, Y_bar_cand]
  have hY_bar_eq : EqOn Y_bar_cand (Dynamics.controlTraj hf_reg htf.le Y₀ uStar) (Icc 0 t_f) := by
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_reg htf.le hY_cand_cont ?_
    intro t ht; ext k
    have hint_k : ∀ k : Fin 5,
        (∫ s in (0 : ℝ)..t, augImmuneField θ w M_vec hM (Y_bar_cand s, uStar.rep s)) k =
          ∫ s in (0 : ℝ)..t, (augImmuneField θ w M_vec hM (Y_bar_cand s, uStar.rep s)) k := by
      intro k
      let projK : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).toContinuousLinearMap
      refine (projK.intervalIntegral_comp_comm ?_).symm
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact ((hf_reg.isCaratheodoryLipschitzOn_control htf.le
        uStar.aestronglyMeasurable_rep).integrableOn_comp
        hY_cand_cont).mono_set (Icc_subset_Icc_right ht.2)
    rw [PiLp.add_apply, hint_k k]
    refine Fin.lastCases ?_ ?_ k
    · have hcand4 : Y_bar_cand t (Fin.last 4) =
          ∫ s in (0 : ℝ)..t, l1RunningCost w (xStar s) (controlOfPair (uStar.rep s)) := by
        dsimp only [Y_bar_cand]; exact Fin.lastCases_last
      have hY04 : Y₀ (Fin.last 4) = 0 := by
        dsimp only [Y₀]; exact Fin.lastCases_last
      rw [hcand4, hY04, zero_add]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [augImmuneField_last, h4_cand]
      dsimp only
      change _ = χ (xStar s) * l1RunningCost w (xStar s) (controlOfPair (uStar.rep s))
      rw [hχ_xStar s ⟨hs.1, hs.2.trans ht.2⟩, one_mul]
    · intro i
      have hcandi : Y_bar_cand t i.castSucc = xStar t i := by simp [Y_bar_cand]
      have hY0i : Y₀ i.castSucc = x₀ i := by simp [Y₀]
      rw [hcandi, hY0i, hxStar_sol t ht i]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [augImmuneField_castSucc, h4_cand]
      dsimp only
      change _ = χ (xStar s) * immuneVectorField θ (xStar s) (controlOfPair (uStar.rep s)) i
      rw [hχ_xStar s ⟨hs.1, hs.2.trans ht.2⟩, one_mul]
  have hY_bar_tf : Dynamics.controlTraj hf_reg htf.le Y₀ uStar t_f = Y_bar_cand t_f :=
    (hY_bar_eq (right_mem_Icc.mpr htf.le)).symm
  have hφ_bar : φ_term (Dynamics.controlTraj hf_reg htf.le Y₀ uStar t_f) =
      l1BolzaCost w t_f xStar (fun t ↦ controlOfPair (uStar.rep t)) := by
    rw [hY_bar_tf, l1BolzaCost_apply, l1TerminalCost_apply]
    simp only [φ_term, Y_bar_cand]
    change xStar t_f 0 + xStar t_f 1 + xStar t_f 2 + xStar t_f 3 +
      (∫ s in (0 : ℝ)..t_f, l1RunningCost w (xStar s) (controlOfPair (uStar.rep s))) = _
    ring
  have h_feas : WithLp.toLp 2 (Dynamics.controlTraj hf_reg htf.le Y₀ uStar 0,
      Dynamics.controlTraj hf_reg htf.le Y₀ uStar t_f) ∈ C_end := by
    simp [C_end, Dynamics.controlTraj_initial]
  have h_opt : ∀ (Y_init : E) (u : Dynamics.EkelandControl 0 t_f U),
      WithLp.toLp 2 (Y_init, Dynamics.controlTraj hf_reg htf.le Y_init u t_f) ∈ C_end →
        φ_term (Dynamics.controlTraj hf_reg htf.le Y₀ uStar t_f) ≤
          φ_term (Dynamics.controlTraj hf_reg htf.le Y_init u t_f) := by
    intro Y_init u hmem
    have hinit : Y_init = Y₀ := by simpa [C_end] using hmem
    subst hinit; rw [hφ_bar]
    let Y := Dynamics.controlTraj hf_reg htf.le Y₀ u
    let y : ℝ → Fin 4 → ℝ := fun t ↦ state4OfAugCLM (Y t)
    have hy_bounds := caratheodory_aug_proj_mem_bounds θ w htf hN hCa hx₀ hf_reg u
    have hχ_y : ∀ t ∈ Icc 0 t_f, χ (y t) = 1 := fun t ht ↦
      (boxCutoff_eventuallyEq_one M_vec δ hM hδ (hy_bounds t ht)).eq_of_nhds
    have hy_cont : ContinuousOn y (Icc 0 t_f) :=
      state4OfAugCLM.continuous.comp_continuousOn
        (Dynamics.continuousOn_controlTraj hf_reg htf.le Y₀ u)
    have hy_init : y 0 = x₀ := by
      ext i; simp [y, Y, Dynamics.controlTraj_initial, state4OfAugCLM_apply, Y₀]
    have hy_int : ∀ t ∈ Icc 0 t_f,
        IntervalIntegrable (fun s ↦ augImmuneField θ w M_vec hM (Y s, u.rep s)) volume 0 t := by
      intro t ht; rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact ((hf_reg.isCaratheodoryLipschitzOn_control htf.le
        u.aestronglyMeasurable_rep).integrableOn_comp
        (Dynamics.continuousOn_controlTraj hf_reg htf.le Y₀ u)).mono_set
        (Icc_subset_Icc_right ht.2)
    have hy_sol_true : ∀ t ∈ Icc 0 t_f, ∀ i : Fin 4,
        y t i = x₀ i +
          ∫ s in (0 : ℝ)..t, immuneVectorField θ (y s) (controlOfPair (u.rep s)) i := by
      intro t ht i
      have hcoord := congrArg (fun Z : E ↦ state4OfAugCLM Z i)
        (Dynamics.controlTraj_eq_add_intervalIntegral hf_reg htf.le Y₀ u t ht)
      let L_i : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp state4OfAugCLM
      have hint_eq := L_i.intervalIntegral_comp_comm (hy_int t ht)
      have hL_eval : L_i (∫ s in (0 : ℝ)..t, augImmuneField θ w M_vec hM (Y s, u.rep s)) =
          state4OfAugCLM (∫ s in (0 : ℝ)..t, augImmuneField θ w M_vec hM (Y s, u.rep s)) i := rfl
      have hy0_eq : state4OfAugCLM Y₀ i = x₀ i := by
        simp [state4OfAugCLM_apply, Y₀]
      change state4OfAugCLM (Y t) i = _
      rw [hcoord, map_add, Pi.add_apply, hy0_eq, ← hL_eval, ← hint_eq]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      dsimp only [L_i]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, state4OfAugCLM_apply]
      change (augImmuneField θ w M_vec hM (Y s, u.rep s)) i.castSucc = _
      rw [augImmuneField_castSucc]
      dsimp only
      change χ (y s) * immuneVectorField θ (y s) (controlOfPair (u.rep s)) i = _
      rw [hχ_y s ⟨hs.1, hs.2.trans ht.2⟩, one_mul]
    have hy_last : Y t_f 4 =
        ∫ s in (0 : ℝ)..t_f, l1RunningCost w (y s) (controlOfPair (u.rep s)) := by
      have hcoord := congrArg (fun Z : E ↦ Z (Fin.last 4))
        (Dynamics.controlTraj_eq_add_intervalIntegral hf_reg htf.le Y₀ u t_f
          (right_mem_Icc.mpr htf.le))
      let L_4 : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) (Fin.last 4)).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).toContinuousLinearMap
      have hint_eq := L_4.intervalIntegral_comp_comm (hy_int t_f (right_mem_Icc.mpr htf.le))
      have hL4_val : L_4 (∫ s in (0 : ℝ)..t_f, augImmuneField θ w M_vec hM (Y s, u.rep s)) =
          (∫ s in (0 : ℝ)..t_f, augImmuneField θ w M_vec hM (Y s, u.rep s)) (Fin.last 4) := rfl
      change Y t_f (Fin.last 4) = _
      rw [hcoord, PiLp.add_apply, ← hL4_val, ← hint_eq]
      simp only [Y₀, Fin.lastCases_last, zero_add]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le htf.le] at hs
      dsimp only [L_4]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      change (augImmuneField θ w M_vec hM (Y s, u.rep s)) (Fin.last 4) = _
      rw [augImmuneField_last]
      dsimp only
      change χ (y s) * l1RunningCost w (y s) (controlOfPair (u.rep s)) = _
      rw [hχ_y s hs, one_mul]
    have hbolza_y : l1BolzaCost w t_f y (fun t ↦ controlOfPair (u.rep t)) = φ_term (Y t_f) := by
      rw [l1BolzaCost_apply, l1TerminalCost_apply]
      simp only [φ_term, y, state4OfAugCLM_apply]
      rw [hy_last]
      change Y t_f 0 + Y t_f 1 + Y t_f 2 + Y t_f 3 + _ = Y t_f 0 + Y t_f 1 + Y t_f 2 + Y t_f 3 + _
      ring
    rw [← hbolza_y]; exact h_min u y hy_cont hy_init hy_sol_true (fun t ht i ↦ (hy_bounds t ht i).1)
  obtain ⟨lam₀, p, hlam₀_nn, hnontriv, hp_ac, hp_sol, htrans, hmax⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon htf hf_reg hφ_cd hC_closed
      Y₀ uStar h_feas h_opt
  have hptf_eq : p t_f = -lam₀ • WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ)) := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have h2 := htrans.2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    change -(p t_f) - lam₀ • gradient φ_term _ = 0 at h2
    rw [(hφ_grad _).gradient, sub_eq_zero] at h2
    calc p t_f = -(-(p t_f)) := (neg_neg _).symm
      _ = -(lam₀ • WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ))) := congrArg Neg.neg h2
      _ = -lam₀ • WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ)) := (neg_smul _ _).symm
  have hlam₀_pos : 0 < lam₀ := lt_of_le_of_ne hlam₀_nn fun h0 ↦ hnontriv
    (by rw [← h0, hptf_eq, ← h0, neg_zero, zero_smul, norm_zero, add_zero])
  have hp_int_all : ∀ t ∈ Icc 0 t_f,
      IntervalIntegrable
        (fun s ↦ (Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s))
        volume t t_f := by
    intro t ht; rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
    have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint htf.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf_reg htf.le Y₀ uStar)
      (Dynamics.integrableOn_norm_controlJacobian hf_reg htf.le Y₀ uStar)
      (integrableOn_zero (μ := volume))
    have hint_all := (hcar.integrableOn_comp (hp_ac.continuousOn.mono
      (by rw [uIcc_of_le htf.le]))).mono_set (Icc_subset_Icc_left ht.1)
    have hint_simp : IntegrableOn
        (fun s ↦ -(Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s))
        (Icc t t_f) := by
      simpa only [Pi.zero_apply, sub_zero] using hint_all
    convert hint_simp.neg using 2; simp
  have hdχ_xStar : ∀ s ∈ Icc 0 t_f,
      fderiv ℝ (fun Z ↦ boxCutoff M_vec δ hM hδ (state4OfAugCLM Z))
        (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s) = 0 := fun s hs ↦ by
    have h4s : state4OfAugCLM (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s) = xStar s := by
      rw [← hY_bar_eq hs, h4_cand s]
    exact ((hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq
      ((boxCutoff_eventuallyEq_one M_vec δ hM hδ (h4s ▸ hxStar_bounds s hs)).comp_tendsto
        (state4OfAugCLM.continuous.tendsto _))).fderiv
  have hp4_eq : ∀ t ∈ Icc 0 t_f, p t (Fin.last 4) = -lam₀ := by
    intro t ht
    have hcoord := congrArg (fun Z : E ↦ Z (Fin.last 4)) (hp_sol t ht)
    let L_4 : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) (Fin.last 4)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).toContinuousLinearMap
    have hint_zero :
        ∫ s in t..t_f,
          L_4 ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards with s hs; rw [uIoc_of_le ht.2] at hs
      have hs_Icc : s ∈ Icc 0 t_f := ⟨ht.1.trans hs.1.le, hs.2⟩
      have hsafe_s : IsSafeImmuneState θ
          (state4OfAugCLM (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s)) := by
        rw [← hY_bar_eq hs_Icc, h4_cand s]
        exact isSafeImmuneState_of_nonneg θ (hxStar_nonneg s hs_Icc)
      have hfd_s := (hasFDerivAt_augImmuneField_safe θ w M_vec hM hsafe_s (uStar.rep s)).fderiv
      have h4_0 : state4OfAugCLM (EuclideanSpace.single (Fin.last 4) (1 : ℝ)) = 0 := by
        ext i
        simp only [Fin.reduceLast, Fin.isValue, state4OfAugCLM_apply, PiLp.single_apply,
          Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        exact Fin.castSucc_ne_last i
      have hsingle4 : fderiv ℝ (fun Z ↦ augImmuneField θ w M_vec hM (Z, uStar.rep s))
          (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s)
          (EuclideanSpace.single (Fin.last 4) 1) = 0 := by
        rw [hfd_s]; ext k
        have hdχ0 := hdχ_xStar s hs_Icc
        refine Fin.lastCases ?_ ?_ k
        · rw [augImmuneFieldFDeriv_apply_last, hdχ0, zero_apply, h4_0,
            map_zero, mul_zero, mul_zero, add_zero]; rfl
        · intro i
          rw [augImmuneFieldFDeriv_apply_castSucc, hdχ0, zero_apply, h4_0,
            map_zero, mul_zero, mul_zero, add_zero]; rfl
      change ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) (Fin.last 4) = 0
      have hinner :
          ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) (Fin.last 4) =
          inner ℝ ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s))
            (EuclideanSpace.single (Fin.last 4) 1) := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hinner, ContinuousLinearMap.adjoint_inner_left, Dynamics.controlJacobian_def,
        hsingle4, inner_zero_right]
    have hL4_int : L_4 (∫ s in t..t_f,
          (Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) =
        (∫ s in t..t_f,
          (Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) (Fin.last 4) := rfl
    rw [hcoord, PiLp.add_apply, ← hL4_int, ← L_4.intervalIntegral_comp_comm (hp_int_all t ht),
      hint_zero, add_zero, hptf_eq]
    simp [PiLp.smul_apply]
  let lam : ℝ → Fin 4 → ℝ := fun t i ↦ -(lam₀⁻¹ * p t i.castSucc)
  let projTo4 : E →L[ℝ] (Fin 4 → ℝ) := -(lam₀⁻¹) • state4OfAugCLM
  have hlam_eq_comp : lam = projTo4 ∘ p := by
    ext t i
    simp only [Function.comp_apply, lam, projTo4, smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [state4OfAugCLM_apply]; ring
  have hlam_ac : AbsolutelyContinuousOnInterval lam 0 t_f := by
    rw [hlam_eq_comp]
    exact projTo4.lipschitzWith.comp_absolutelyContinuousOnInterval hp_ac
  have hlam_cont : ContinuousOn lam (Icc 0 t_f) :=
    hlam_ac.continuousOn.mono (by rw [uIcc_of_le htf.le])
  have hadj_cont : ContinuousOn (fun s ↦ l1AdjointRhs θ w (xStar s) (lam s)) (Icc 0 t_f) := by
    rw [continuousOn_pi]; intro j
    have heq_j : (fun s ↦ l1AdjointRhs θ w (xStar s) (lam s) j) =
        fun s ↦ -(l1HamiltonianStateFDeriv θ w (xStar s) (lam s) (Pi.single j 1)) :=
      funext fun s ↦ by rw [l1HamiltonianStateFDeriv_apply_single, neg_neg]
    rw [heq_j]; refine ContinuousOn.neg ?_
    have heq_sum : (fun s ↦ l1HamiltonianStateFDeriv θ w (xStar s) (lam s) (Pi.single j 1)) =
        fun s ↦ l1RunningCostStateFDeriv w (Pi.single j 1) +
          ((lam s 0 * reducedDriftFDeriv θ (xStar s) 0 (Pi.single j 1) +
            lam s 1 * reducedDriftFDeriv θ (xStar s) 1 (Pi.single j 1)) +
            (lam s 2 * reducedDriftFDeriv θ (xStar s) 2 (Pi.single j 1) +
            lam s 3 * reducedDriftFDeriv θ (xStar s) 3 (Pi.single j 1))) :=
      funext fun s ↦ by
        rw [l1HamiltonianStateFDeriv_apply, Fin.sum_univ_four]; ring
    rw [heq_sum]
    have hlin_eval : Continuous (fun A : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ A (Pi.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous
    have hterm : ∀ k : Fin 4, ContinuousOn
        (fun s ↦ lam s k * reducedDriftFDeriv θ (xStar s) k (Pi.single j 1)) (Icc 0 t_f) :=
      fun k ↦ ((continuous_apply k).comp_continuousOn hlam_cont).mul
        (hlin_eval.comp_continuousOn ((continuousOn_reducedDriftFDeriv_safe θ k).comp hxStar_cont
          fun s hs ↦ isSafeImmuneState_of_nonneg θ (hxStar_nonneg s hs)))
    exact continuousOn_const.add (((hterm 0).add (hterm 1)).add ((hterm 2).add (hterm 3)))
  have hlam_int_eq : ∀ t ∈ Icc 0 t_f,
      lam t = (fun _ : Fin 4 ↦ (1 : ℝ)) - ∫ s in t..t_f, l1AdjointRhs θ w (xStar s) (lam s) := by
    intro t ht; ext i
    have hcoord := congrArg (fun Z : E ↦ Z i.castSucc) (hp_sol t ht)
    let L_i : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp state4OfAugCLM
    let ev_i : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
    have hadj_ii :
        IntervalIntegrable (fun s ↦ l1AdjointRhs θ w (xStar s) (lam s)) volume t t_f := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
      exact (hadj_cont.mono (Icc_subset_Icc_left ht.1)).integrableOn_Icc
    have hint_lam :
        (∫ s in t..t_f, l1AdjointRhs θ w (xStar s) (lam s)) i =
          ∫ s in t..t_f, l1AdjointRhs θ w (xStar s) (lam s) i :=
      (ev_i.intervalIntegral_comp_comm hadj_ii).symm
    have hadj_ae : ∀ s ∈ Icc t t_f,
        L_i ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) =
          lam₀ * l1AdjointRhs θ w (xStar s) (lam s) i := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 t_f := ⟨ht.1.trans hs.1, hs.2⟩
      have h4s : state4OfAugCLM (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s) = xStar s := by
        rw [← hY_bar_eq hs_Icc, h4_cand s]
      have hsafe_s : IsSafeImmuneState θ
          (state4OfAugCLM (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s)) := by
        rw [h4s]; exact isSafeImmuneState_of_nonneg θ (hxStar_nonneg s hs_Icc)
      have hfd_s := (hasFDerivAt_augImmuneField_safe θ w M_vec hM hsafe_s (uStar.rep s)).fderiv
      have h4_single :
          state4OfAugCLM (EuclideanSpace.single i.castSucc (1 : ℝ)) = Pi.single i 1 := by
        ext j; simp [state4OfAugCLM_apply, PiLp.single_apply, Pi.single_apply]
      have hsingle_i : fderiv ℝ (fun Z ↦ augImmuneField θ w M_vec hM (Z, uStar.rep s))
          (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s)
          (EuclideanSpace.single i.castSucc 1) =
          WithLp.toLp 2 (Fin.lastCases
            (l1RunningCostStateFDeriv w (Pi.single i 1))
            (fun j ↦ reducedDriftFDeriv θ (xStar s) j (Pi.single i 1))) := by
        rw [hfd_s]; ext k
        have hχs : boxCutoff M_vec δ hM hδ (state4OfAugCLM
            (Dynamics.controlTraj hf_reg htf.le Y₀ uStar s)) = 1 := by
          rw [h4s]; exact hχ_xStar s hs_Icc
        have hdχ0 := hdχ_xStar s hs_Icc
        refine Fin.lastCases ?_ ?_ k
        · rw [augImmuneFieldFDeriv_apply_last, hdχ0, zero_apply, hχs,
            h4_single, mul_zero, one_mul, zero_add]
          simp only [Fin.lastCases_last]
        · intro j
          rw [augImmuneFieldFDeriv_apply_castSucc, hdχ0, zero_apply, hχs,
            h4_single, h4s, mul_zero, one_mul, zero_add]
          simp only [Fin.lastCases_castSucc]
      dsimp only [L_i]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, state4OfAugCLM_apply]
      change ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) i.castSucc = _
      have hinner : ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) i.castSucc =
          inner ℝ ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s))
            (EuclideanSpace.single i.castSucc 1) := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hinner, ContinuousLinearMap.adjoint_inner_left, Dynamics.controlJacobian_def, hsingle_i]
      simp only [PiLp.inner_apply, Fin.sum_univ_five]
      have hp_eq : ∀ j : Fin 4, p s j.castSucc = -lam₀ * lam s j := fun j ↦ by
        dsimp only [lam]; field_simp [hlam₀_pos.ne']
      have h0 : (0 : Fin 5) = (0 : Fin 4).castSucc := rfl
      have h1 : (1 : Fin 5) = (1 : Fin 4).castSucc := rfl
      have h2 : (2 : Fin 5) = (2 : Fin 4).castSucc := rfl
      have h3 : (3 : Fin 5) = (3 : Fin 4).castSucc := rfl
      have h4 : (4 : Fin 5) = Fin.last 4 := rfl
      rw [h0, h1, h2, h3, h4, hp_eq 0, hp_eq 1, hp_eq 2, hp_eq 3, hp4_eq s hs_Icc]
      have hham := l1HamiltonianStateFDeriv_apply_single θ w (xStar s) (lam s) i
      rw [l1HamiltonianStateFDeriv_apply, Fin.sum_univ_four] at hham
      calc Fin.lastCases (l1RunningCostStateFDeriv w (Pi.single i 1))
            (fun j ↦ reducedDriftFDeriv θ (xStar s) j (Pi.single i 1)) (Fin.castSucc 0) *
              (-lam₀ * lam s 0) +
          Fin.lastCases (l1RunningCostStateFDeriv w (Pi.single i 1))
            (fun j ↦ reducedDriftFDeriv θ (xStar s) j (Pi.single i 1)) (Fin.castSucc 1) *
              (-lam₀ * lam s 1) +
          Fin.lastCases (l1RunningCostStateFDeriv w (Pi.single i 1))
            (fun j ↦ reducedDriftFDeriv θ (xStar s) j (Pi.single i 1)) (Fin.castSucc 2) *
              (-lam₀ * lam s 2) +
          Fin.lastCases (l1RunningCostStateFDeriv w (Pi.single i 1))
            (fun j ↦ reducedDriftFDeriv θ (xStar s) j (Pi.single i 1)) (Fin.castSucc 3) *
              (-lam₀ * lam s 3) +
          Fin.lastCases (l1RunningCostStateFDeriv w (Pi.single i 1))
            (fun j ↦ reducedDriftFDeriv θ (xStar s) j (Pi.single i 1)) (Fin.last 4) * (-lam₀)
        _ = -lam₀ * (l1RunningCostStateFDeriv w (Pi.single i 1) +
              (lam s 0 * reducedDriftFDeriv θ (xStar s) 0 (Pi.single i 1) +
                lam s 1 * reducedDriftFDeriv θ (xStar s) 1 (Pi.single i 1) +
                lam s 2 * reducedDriftFDeriv θ (xStar s) 2 (Pi.single i 1) +
                lam s 3 * reducedDriftFDeriv θ (xStar s) 3 (Pi.single i 1))) := by
              simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; ring
        _ = -lam₀ * (-l1AdjointRhs θ w (xStar s) (lam s) i) := by rw [hham]
        _ = lam₀ * l1AdjointRhs θ w (xStar s) (lam s) i := by ring
    have hint_eq_p :
        ∫ s in t..t_f, L_i ((Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) =
          lam₀ * ∫ s in t..t_f, l1AdjointRhs θ w (xStar s) (lam s) i := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.2] at hs; exact hadj_ae s hs
    have hLi_int : L_i (∫ s in t..t_f,
          (Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) =
        (∫ s in t..t_f,
          (Dynamics.controlJacobian hf_reg htf.le Y₀ uStar s).adjoint (p s)) i.castSucc := by
      dsimp only [L_i]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, state4OfAugCLM_apply]
    rw [Pi.sub_apply, hint_lam]
    change -(lam₀⁻¹ * p t i.castSucc) = _
    rw [hcoord, PiLp.add_apply, ← hLi_int, ← L_i.intervalIntegral_comp_comm (hp_int_all t ht),
      hint_eq_p, hptf_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_one]
    field_simp [hlam₀_pos.ne']; ring
  have hlam_tf : lam t_f = (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    rw [hlam_int_eq t_f (right_mem_Icc.mpr htf.le), intervalIntegral.integral_same, sub_zero]
  have hlam_derivWithin : ∀ t ∈ Icc 0 t_f,
      HasDerivWithinAt lam (l1AdjointRhs θ w (xStar t) (lam t)) (Icc 0 t_f) t := by
    let g_ext : ℝ → Fin 4 → ℝ :=
      fun s ↦ l1AdjointRhs θ w (xStar (Set.projIcc 0 t_f htf.le s))
        (lam (Set.projIcc 0 t_f htf.le s))
    have hg_cont : Continuous g_ext :=
      hadj_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (Set.projIcc 0 t_f htf.le s).2
    have hg_eq : ∀ s ∈ Icc 0 t_f, g_ext s = l1AdjointRhs θ w (xStar s) (lam s) := fun s hs ↦ by
      dsimp only [g_ext]; rw [Set.projIcc_of_mem htf.le hs]
    let c₀ : Fin 4 → ℝ := (fun _ : Fin 4 ↦ (1 : ℝ)) - ∫ s in (0 : ℝ)..t_f, g_ext s
    have hlam_eq_ext : ∀ t ∈ Icc 0 t_f, lam t = c₀ + ∫ s in (0 : ℝ)..t, g_ext s := by
      intro t ht
      have hi0t : IntervalIntegrable g_ext volume 0 t := hg_cont.intervalIntegrable 0 t
      have hittf : IntervalIntegrable g_ext volume t t_f := hg_cont.intervalIntegrable t t_f
      have heq_t : (∫ s in t..t_f, l1AdjointRhs θ w (xStar s) (lam s)) =
          ∫ s in t..t_f, g_ext s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.2] at hs
        exact (hg_eq s ⟨ht.1.trans hs.1, hs.2⟩).symm
      dsimp only [c₀]
      rw [hlam_int_eq t ht, heq_t, ← intervalIntegral.integral_add_adjacent_intervals hi0t hittf]
      abel
    intro t ht
    have hftc := (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_cont.continuousAt).hasDerivWithinAt (s := Icc 0 t_f)
    have hshift := hftc.const_add c₀
    rw [hg_eq t ht] at hshift
    exact hshift.congr hlam_eq_ext (hlam_eq_ext t ht)
  have hlam_deriv : ∀ t ∈ Ioo 0 t_f, HasDerivAt lam (l1AdjointRhs θ w (xStar t) (lam t)) t :=
    fun t ht ↦ (hlam_derivWithin t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨lam, hlam_ac, hlam_tf, hlam_int_eq, hlam_derivWithin, hlam_deriv, ?_⟩
  filter_upwards [hmax, ae_restrict_mem measurableSet_Icc] with t hmax_t ht
  have h4t : state4OfAugCLM (Dynamics.controlTraj hf_reg htf.le Y₀ uStar t) = xStar t := by
    rw [← hY_bar_eq ht, h4_cand t]
  have hχt : boxCutoff M_vec δ hM hδ
      (state4OfAugCLM (Dynamics.controlTraj hf_reg htf.le Y₀ uStar t)) = 1 := by
    rw [h4t]; exact hχ_xStar t ht
  have hin : ∀ w_u : U,
      inner ℝ (p t) (augImmuneField θ w M_vec hM
        (Dynamics.controlTraj hf_reg htf.le Y₀ uStar t, w_u)) =
        -lam₀ * l1Hamiltonian θ w (xStar t) (controlOfPair w_u) (lam t) := by
    intro w_u
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    have h0 : (0 : Fin 5) = (0 : Fin 4).castSucc := rfl
    have h1 : (1 : Fin 5) = (1 : Fin 4).castSucc := rfl
    have h2 : (2 : Fin 5) = (2 : Fin 4).castSucc := rfl
    have h3 : (3 : Fin 5) = (3 : Fin 4).castSucc := rfl
    have h4 : (4 : Fin 5) = Fin.last 4 := rfl
    have hp_eq : ∀ j : Fin 4, p t j.castSucc = -lam₀ * lam t j := fun j ↦ by
      dsimp only [lam]; field_simp [hlam₀_pos.ne']
    rw [h0, h1, h2, h3, h4, augImmuneField_castSucc, augImmuneField_castSucc,
      augImmuneField_castSucc, augImmuneField_castSucc, augImmuneField_last,
      hχt, one_mul, h4t, hp_eq 0, hp_eq 1, hp_eq 2, hp_eq 3, hp4_eq t ht,
      l1Hamiltonian_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  have hmem0 : controlOfPair (uStar.rep t) 0 ∈ Icc 0 N_max := by
    rw [controlOfPair_zero]; exact (uStar.rep t).1.2
  have hmem1 : controlOfPair (uStar.rep t) 1 ∈ Icc 0 C_a_max := by
    rw [controlOfPair_one]; exact (uStar.rep t).2.2
  have hbb := (l1Hamiltonian_min_iff_bangBang θ w (xStar t) (lam t) hN hCa
    (uStar := controlOfPair (uStar.rep t)) hmem0 hmem1).mp fun u hu0 hu1 ↦ by
    let v : U := (⟨u 0, hu0⟩, ⟨u 1, hu1⟩)
    have hv_eq : controlOfPair v = u := by
      ext j; match j with
      | 0 => exact controlOfPair_zero v
      | 1 => exact controlOfPair_one v
    have hle := hmax_t v
    rw [hin v, hin (uStar.rep t), hv_eq] at hle
    nlinarith
  simpa only [controlOfPair_zero, controlOfPair_one] using hbb

end Papers.arxiv_1610_06655
